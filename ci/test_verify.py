"""External-only regression checks for the evidence parser; no Lean subprocesses."""
import unittest

import verify


def record(body, name="Example.target"):
    return f"AXIOM_BEGIN|{name}\n{body}\nAXIOM_END|{name}\n"


class EvidenceParser(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        verify.guard()

    def test_standard_axioms(self):
        text = record("'Example.target' depends on axioms: [propext, Classical.choice, Quot.sound]")
        self.assertEqual(verify.parse_axioms(text, ["Example.target"])["Example.target"],
                         ["propext", "Classical.choice", "Quot.sound"])

    def test_empty_axioms(self):
        text = record("'Example.target' does not depend on any axioms")
        self.assertEqual(verify.parse_axioms(text, ["Example.target"]), {"Example.target": []})

    def test_unproved_or_extra_axiom_rejected(self):
        for axiom in ("sorryAx", "Lean.trustCompiler", "Example.assumption"):
            with self.subTest(axiom=axiom), self.assertRaises(RuntimeError):
                verify.parse_axioms(record(f"'Example.target' depends on axioms: [{axiom}]"),
                                    ["Example.target"])

    def test_missing_duplicated_reversed_markers_rejected(self):
        good = record("'Example.target' depends on axioms: [propext]")
        invalid = [good.replace("AXIOM_END|Example.target", ""), good + good,
                   "AXIOM_END|Example.target\nAXIOM_BEGIN|Example.target\n"
                   "'Example.target' depends on axioms: [propext]\n"]
        for text in invalid:
            with self.subTest(text=text), self.assertRaises(RuntimeError):
                verify.parse_axioms(text, ["Example.target"])

    def test_exact_delimiters_with_prefix_related_names(self):
        # Two declarations with prefix-related names must be separate records.
        one = "Example.target"
        two = "Example.target_extra"
        output = (record(f"'{one}' depends on axioms: [propext]", one)
                  + record(f"'{two}' does not depend on any axioms", two))
        self.assertEqual(
            verify.parse_axioms(output, [one, two]),
            {one: ["propext"], two: []})
        # A longer marker must not satisfy a missing shorter target.
        with self.assertRaises(RuntimeError):
            verify.parse_axioms(record(f"'{two}' depends on axioms: [propext]", two),
                                [one])

    def test_wrong_declaration_and_duplicate_records_rejected(self):
        invalid = [record("'Other.target' depends on axioms: [propext]"),
                   record("'Example.target' depends on axioms: [propext]\n"
                          "'Example.target' depends on axioms: [sorryAx]")]
        for text in invalid:
            with self.subTest(text=text), self.assertRaises(RuntimeError):
                verify.parse_axioms(text, ["Example.target"])

    def test_nested_comments_and_strings_are_not_code(self):
        code = verify.lean_code('import Safe.Module\n/- sorry /- axiom -/ admit -/\n'
                                '#eval "sorry axiom \\"admit\\""\n-- sorry\n'
                                'theorem valid : True := True.intro\n')
        self.assertIn("import Safe.Module", code)
        self.assertIn("theorem valid", code)
        self.assertNotIn("sorry", code)
        self.assertNotIn("axiom", code)


if __name__ == "__main__":
    unittest.main()
