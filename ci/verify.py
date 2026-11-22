#!/usr/bin/env python3
"""External-only, fail-closed Lean witness caller.

Local Lean/Lake execution is forbidden. All execution phases require the
dedicated GitHub Actions job. Mathematical dependency objects must already
exist in the official cache; this script never asks Lake to build them.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "ci-results"
CACHE = ROOT / ".smoll-cache"
OBJECTS = CACHE / "lib" / "lean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TOOLCHAIN = "leanprover/lean4:v4.33.0"
MATHLIB_REV = "db584cd6d46c92f209a44c0f1c829460d327499d"
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean")
FLAGS = ["-j", "2"]
TARGET = re.compile(r"^\s*#print\s+axioms\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*$", re.M)
IMPORT = re.compile(r"^\s*import\s+([A-Za-z0-9_'. \t]+)\s*$", re.M)
MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")


def fail(message):
    raise RuntimeError(message)


def guard():
    if (os.environ.get("GITHUB_ACTIONS") != "true"
            or os.environ.get("RUNNER_OS") != "Linux"
            or os.environ.get("SMOLL_EXTERNAL_CI") != "1"):
        fail("Execution is restricted to the authorized external GitHub CI job")


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def object_digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True,
                                    separators=(",", ":")).encode()).hexdigest()


def read_json(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def write_json(path, value):
    Path(path).parent.mkdir(parents=True, exist_ok=True)
    Path(path).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n",
                          encoding="utf-8")


def run(command, *, log=None, environment=None):
    result = subprocess.run([str(x) for x in command], cwd=ROOT,
                            env=environment, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    if log is not None:
        Path(log).parent.mkdir(parents=True, exist_ok=True)
        Path(log).write_text(result.stdout, encoding="utf-8")
    if result.returncode:
        print(result.stdout, flush=True)
        fail(f"Command failed ({result.returncode}): {' '.join(map(str, command))}")
    return result.stdout


def identity():
    return {"source_sha": os.environ["GITHUB_SHA"],
            "run_id": os.environ["GITHUB_RUN_ID"],
            "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT", "1")}


def lean_code(text):
    """Strip nested comments and string contents, retaining lines/import tokens."""
    out, index, depth = [], 0, 0
    while index < len(text):
        pair = text[index:index + 2]
        char = text[index]
        if depth:
            if pair == "/-":
                depth += 1
                out.extend("  ")
                index += 2
            elif pair == "-/":
                depth -= 1
                out.extend("  ")
                index += 2
            else:
                out.append("\n" if char == "\n" else " ")
                index += 1
        elif pair == "/-":
            depth = 1
            out.extend("  ")
            index += 2
        elif pair == "--":
            end = text.find("\n", index)
            if end == -1:
                end = len(text)
            out.extend(" " * (end - index))
            index = end
        elif char == '"':
            out.append(" ")
            index += 1
            while index < len(text):
                char = text[index]
                out.append("\n" if char == "\n" else " ")
                index += 1
                if char == "\\" and index < len(text):
                    out.append("\n" if text[index] == "\n" else " ")
                    index += 1
                elif char == '"':
                    break
        else:
            out.append(char)
            index += 1
    if depth:
        fail("Unclosed Lean block comment")
    return "".join(out)


def imports(path):
    code = lean_code(Path(path).read_text(encoding="utf-8"))
    declarations = []
    for line in code.splitlines():
        if re.match(r"^\s*import\b", line):
            match = IMPORT.fullmatch(line)
            if not match:
                fail(f"Unsupported import syntax: {path}: {line}")
            declarations.extend(match.group(1).split())
    for name in declarations:
        if not MODULE.fullmatch(name):
            fail(f"Unsupported module name: {name}")
    return declarations


def source_inventory():
    inventory = {}
    for path in sorted(ROOT.rglob("*.lean")):
        relative = path.relative_to(ROOT)
        if any(part.startswith(".") for part in relative.parts):
            continue
        if relative.parts[0] in {"ci", "candidates", "ci-results"}:
            continue
        if path.is_symlink():
            fail(f"Lean source symlink is not admitted: {relative}")
        inventory[relative.as_posix()] = digest(path)
    if not inventory:
        fail("No Lean proof sources found")
    return inventory


def check_sources():
    if (ROOT / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        fail("Unexpected Lean toolchain")
    manifest = read_json(ROOT / "lake-manifest.json")
    mathlib = [p for p in manifest["packages"] if p["name"] == "mathlib"]
    if len(mathlib) != 1 or mathlib[0]["rev"] != MATHLIB_REV:
        fail("Unexpected Mathlib revision")
    inventory = source_inventory()
    provenance = read_json(ROOT / "source-manifest.json")
    if "files" in provenance:
        provenance = provenance["files"]
    for relative, expected in provenance.items():
        path = ROOT / relative
        if relative not in inventory:
            fail(f"Manifest source is missing or outside proof inventory: {relative}")
        raw = path.read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        if inventory[relative] != expected["sha256"] or blob != expected["git_blob_sha1"]:
            fail(f"Vendored source differs from its pinned original: {relative}")
        for field in ("source_repository", "source_commit", "source_path"):
            if not expected.get(field):
                fail(f"Missing provenance {field}: {relative}")
    for relative in inventory:
        if (relative not in provenance and relative != "SmollReemanian.lean"
                and not relative.startswith("SmollReemanian/")):
            fail(f"Unattributed vendored source: {relative}")
    for relative in list(inventory) + ["ci/EndpointTypes.lean", "ci/Audit.lean",
                                        "ci/FoundationTypes.lean", "ci/FoundationAudit.lean"]:
        code = lean_code((ROOT / relative).read_text(encoding="utf-8"))
        if re.search(r"\b(sorry|admit|axiom)\b", code):
            fail(f"Unproved declaration or placeholder in source: {relative}")
    for path in (ROOT / "ci/EndpointTypes.lean", ROOT / "ci/Audit.lean"):
        if not path.is_file():
            fail(f"Missing exact audit source: {path}")
    return inventory


def dependency_revisions():
    result = {}
    for package in read_json(ROOT / "lake-manifest.json")["packages"]:
        if package["type"] != "git":
            fail("Only pinned Git dependencies are admitted")
        directory = ROOT / ".lake/packages" / package["name"]
        head = run(["git", "-C", directory, "rev-parse", "HEAD"]).strip()
        if head != package["rev"]:
            fail(f"Dependency revision mismatch: {package['name']}")
        result[package["name"]] = head
    return result


def compiler_context():
    revisions = dependency_revisions()
    prefix = Path(run(["lean", "--print-prefix"]).strip()).resolve()
    executable = prefix / "bin/lean"
    version = run([executable, "--version"]).strip()
    if not re.search(r"\b4\.33\.0\b", version):
        fail(f"Unexpected actual compiler: {version}")
    paths = [OBJECTS.resolve()]
    for name in sorted(revisions):
        path = ROOT / ".lake/packages" / name / ".lake/build/lib/lean"
        if path.is_dir():
            paths.append(path.resolve())
    paths.append(prefix / "lib/lean")
    environment = os.environ.copy()
    environment["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    context = {"schema": 1, "compiler_sha256": digest(executable),
               "compiler_version": version, "dependencies": revisions,
               "manifest_sha256": digest(ROOT / "lake-manifest.json"),
               "toolchain_sha256": digest(ROOT / "lean-toolchain"),
               "flags": FLAGS, "runner_os": os.environ["RUNNER_OS"],
               "runner_arch": os.environ.get("RUNNER_ARCH")}
    return executable, environment, paths, context


def plan(inventory):
    modules = {p[:-5].replace("/", "."): p for p in inventory}
    dependencies = {m: set(imports(ROOT / p)) & set(modules) for m, p in modules.items()}
    ordered, pending = [], set(modules)
    while pending:
        ready = sorted(m for m in pending if dependencies[m] <= set(ordered))
        if not ready:
            fail("Cycle in proof import graph")
        ordered.extend(ready)
        pending.difference_update(ready)
    return [(module, modules[module]) for module in ordered]


def family(base, *, compiled=False):
    result = {}
    for suffix in SUFFIXES:
        path = Path(str(base) + suffix)
        if path.is_file():
            result[suffix] = digest(path)
    if ".olean" not in result or (compiled and ".ilean" not in result):
        fail(f"Missing cached binary family: {base}")
    return result


def resolved_imports(executable, environment, roots, source):
    output = run([executable, "--deps", source], environment=environment)
    result = {}
    for line in output.splitlines():
        if not line.strip():
            continue
        path = Path(line.strip())
        if not path.is_absolute():
            path = ROOT / path
        path = path.resolve()
        if path.suffix != ".olean" or not path.is_file():
            fail(f"Missing precompiled import; source fallback is forbidden: {line}")
        if not any(path.is_relative_to(root) for root in roots):
            fail(f"Import resolved outside admitted binary roots: {path}")
        result[str(path)] = family(path.with_suffix(""))
    return result


def compile_module(executable, environment, roots, module, source):
    dependencies = resolved_imports(executable, environment, roots, source)
    destination = OBJECTS / module.replace(".", "/")
    destination.parent.mkdir(parents=True, exist_ok=True)
    log = CACHE / "logs" / (module + ".log")
    print(f"COMPILE|{module}", flush=True)
    run([executable, *FLAGS, "-o", str(destination) + ".olean",
         "-i", str(destination) + ".ilean", source], log=log, environment=environment)
    return {"source_sha256": digest(ROOT / source), "imports": dependencies,
            "outputs": family(destination, compiled=True), "log_sha256": digest(log)}


def validate_records(records):
    for module, record in records.items():
        if family(OBJECTS / module.replace(".", "/"), compiled=True) != record["outputs"]:
            fail(f"Compiled object changed during verification: {module}")
        if digest(CACHE / "logs" / (module + ".log")) != record["log_sha256"]:
            fail(f"Compiler log changed during verification: {module}")
        for name, expected in record["imports"].items():
            if family(Path(name).with_suffix("")) != expected:
                fail(f"Imported binary changed during verification: {name}")


def parse_axioms(text, targets):
    records = {}
    for target in targets:
        start = f"AXIOM_BEGIN|{target}"
        end = f"AXIOM_END|{target}"
        # Delimiters must match whole output lines.  The old substring count
        # wrongly identified declaration-name prefixes as duplicate markers,
        # e.g. coneMomentEnclosure and coneMomentEnclosure_error.
        lines = text.splitlines()
        starts = [i for i, line in enumerate(lines) if line.strip() == start]
        ends = [i for i, line in enumerate(lines) if line.strip() == end]
        if len(starts) != 1 or len(ends) != 1:
            fail(f"Missing/duplicated axiom delimiters: {target}")
        start_index, end_index = starts[0], ends[0]
        if end_index <= start_index:
            fail(f"Reversed axiom delimiters: {target}")
        block = "\n".join(lines[start_index + 1:end_index])
        quoted = re.escape(target)
        matches = re.findall(r"'" + quoted + r"'\s+depends on axioms:\s*\[([^\]]*)\]", block, re.S)
        empty = re.findall(r"'" + quoted + r"'\s+does not depend on any axioms", block)
        if len(matches) + len(empty) != 1:
            fail(f"Malformed or ambiguous axiom record: {target}")
        axioms = [] if empty else [x.strip() for x in matches[0].split(",") if x.strip()]
        unexpected = set(axioms) - ALLOWED_AXIOMS
        if unexpected:
            fail(f"Unapproved transitive axioms for {target}: {sorted(unexpected)}")
        records[target] = axioms
    return records


def audit(executable, environment, targets, import_names, label):
    if not targets or len(targets) != len(set(targets)):
        fail(f"Missing or duplicate audit targets: {label}")
    lines = [f"import {name}" for name in import_names] + [""]
    for name in targets:
        if not MODULE.fullmatch(name):
            fail(f"Invalid audit declaration: {name}")
        lines += [f'#eval IO.println "AXIOM_BEGIN|{name}"', f"#print axioms {name}",
                  f'#eval IO.println "AXIOM_END|{name}"', ""]
    generated = RESULTS / f"{label}-audit.lean"
    generated.write_text("\n".join(lines), encoding="utf-8")
    log = RESULTS / f"{label}-axioms.log"
    output = run([executable, *FLAGS, generated], log=log, environment=environment)
    records = parse_axioms(output, targets)
    write_json(RESULTS / f"{label}-axioms.json", {
        **identity(), "status": "PASS", "execution": "FRESH",
        "allowed_axioms": sorted(ALLOWED_AXIOMS), "records": records,
        "audit_source_sha256": digest(generated), "log_sha256": digest(log)})
    return records


def support(*, foundation=False):
    full_inventory = check_sources()
    if foundation:
        provenance = read_json(ROOT / "source-manifest.json")
        if "files" in provenance:
            provenance = provenance["files"]
        inventory = {name: full_inventory[name] for name in provenance}
        label = "foundation"
        exact_source = "ci/FoundationTypes.lean"
        audit_source = "ci/FoundationAudit.lean"
    else:
        inventory = full_inventory
        label = "support"
        exact_source = "ci/EndpointTypes.lean"
        audit_source = "ci/Audit.lean"
    executable, environment, roots, context = compiler_context()
    prior = None
    receipt_path = CACHE / "receipt.json"
    try:
        previous = read_json(receipt_path)
        if previous.get("status") == "PASS" and previous.get("context") == context:
            prior = previous
    except (OSError, ValueError):
        pass
    wanted = {module for module, _ in plan(inventory)}
    # Remove every unplanned object, preventing stale-module import shadowing.
    if OBJECTS.is_dir():
        allowed = {module.replace(".", "/") + suffix for module in wanted for suffix in SUFFIXES}
        for path in OBJECTS.rglob("*"):
            if path.is_file() and path.relative_to(OBJECTS).as_posix() not in allowed:
                path.unlink()
    records, reused = {}, 0
    for module, source in plan(inventory):
        old = (prior or {}).get("modules", {}).get(module)
        try:
            if not old or old["source_sha256"] != inventory[source]:
                raise ValueError("Source changed or not previously verified")
            if old["outputs"] != family(OBJECTS / module.replace(".", "/"), compiled=True):
                raise ValueError("Cached output changed")
            if old["log_sha256"] != digest(CACHE / "logs" / (module + ".log")):
                raise ValueError("Prior compiler evidence changed")
            if old["imports"] != resolved_imports(executable, environment, roots, source):
                raise ValueError("Resolved dependency binaries changed")
            records[module] = old
            reused += 1
            print(f"REUSE_PRIOR_PASS|{module}", flush=True)
        except (OSError, KeyError, ValueError, RuntimeError):
            records[module] = compile_module(executable, environment, roots, module, source)
    run([executable, *FLAGS, exact_source],
        log=RESULTS / f"{label}-exact-types.log", environment=environment)
    run([executable, *FLAGS, audit_source],
        log=RESULTS / f"{label}-declared-audit.log", environment=environment)
    targets = TARGET.findall(lean_code((ROOT / audit_source).read_text(encoding="utf-8")))
    axiom_records = audit(executable, environment, targets, imports(ROOT / audit_source), label)
    if source_inventory() != full_inventory:
        fail("Proof sources changed during external verification")
    if compiler_context()[3] != context:
        fail("Compiler or dependency context changed during verification")
    validate_records(records)
    receipt = {"status": "PASS", "phase": label, "context": context, "modules": records,
               "axiom_audit": axiom_records, "audit_log_sha256": digest(RESULTS / f"{label}-axioms.log"),
               "exact_types_sha256": digest(ROOT / exact_source),
               "audit_source_sha256": digest(ROOT / audit_source), **identity()}
    write_json(receipt_path, receipt)
    write_json(RESULTS / f"{label}-result.json", {
        **identity(), "status": "PASS", "compiled_modules": len(records) - reused,
        "reused_modules": reused, "exact_types": "PASS", "fresh_axiom_audit": "PASS",
        "receipt_sha256": digest(receipt_path), "WITNESS_ADMISSION": "OPEN", "RH_PROVED": False})
    print(f"{label.upper()}_PASS|COMPILED={len(records)-reused}|REUSED={reused}|RH_PROVED=false", flush=True)


def candidate():
    passed = read_json(RESULTS / "support-result.json")
    if passed.get("status") != "PASS" or any(passed.get(k) != v for k, v in identity().items()):
        fail("No successful support audit for this exact invocation")
    if passed["receipt_sha256"] != digest(CACHE / "receipt.json"):
        fail("Support receipt changed before candidate admission")
    path = ROOT / "candidates/Accepted.lean"
    if not path.exists():
        write_json(RESULTS / "result.json", {**identity(), "SUPPORT": "PASS",
            "WITNESS_ADMISSION": "OPEN", "RH_PROVED": False,
            "reason": "No candidates/Accepted.lean proof has been supplied"})
        print("WITNESS_ADMISSION=OPEN|RH_PROVED=false", flush=True)
        return
    if path.is_symlink():
        fail("Candidate symlinks are not admitted")
    if re.search(r"\b(sorry|admit|axiom)\b", lean_code(path.read_text(encoding="utf-8"))):
        fail("Candidate contains an unproved declaration or placeholder")
    candidate_sha = digest(path)
    executable, environment, roots, context = compiler_context()
    receipt = read_json(CACHE / "receipt.json")
    if receipt["context"] != context:
        fail("Compiler or dependency context changed before candidate admission")
    validate_records(receipt["modules"])
    candidate_record = compile_module(executable, environment, roots, "candidates.Accepted", "candidates/Accepted.lean")
    exact = RESULTS / "candidate-exact-type.lean"
    exact.write_text("import candidates.Accepted\n\n"
                     "example : _root_.RiemannHypothesis := SmollReemanian.Accepted.nativeRH\n",
                     encoding="utf-8")
    run([executable, *FLAGS, exact], log=RESULTS / "candidate-exact-type.log", environment=environment)
    records = audit(executable, environment, ["SmollReemanian.Accepted.nativeRH"],
                    ["candidates.Accepted"], "candidate")
    if digest(path) != candidate_sha or compiler_context()[3] != context:
        fail("Candidate or compiler context changed during admission")
    validate_records(receipt["modules"])
    validate_records({"candidates.Accepted": candidate_record})
    write_json(RESULTS / "result.json", {
        **identity(), "SUPPORT": "PASS", "WITNESS_ADMISSION": "ACCEPTED",
        "RH_PROVED": True, "candidate_sha256": candidate_sha,
        "declaration": "SmollReemanian.Accepted.nativeRH",
        "expected_type": "_root_.RiemannHypothesis", "axioms": records,
        "exact_type_log_sha256": digest(RESULTS / "candidate-exact-type.log"),
        "axiom_log_sha256": digest(RESULTS / "candidate-axioms.log"),
        "axiom_record_sha256": digest(RESULTS / "candidate-axioms.json")})
    print("WITNESS_ADMISSION=ACCEPTED|NATIVE_RH_PROVED=true", flush=True)
    print("!=!=!=!=!=!=!=!", flush=True)


def summary():
    result_path = RESULTS / "result.json"
    result = read_json(result_path) if result_path.is_file() else {}
    lines = ["## Smoll-Reemanian witness caller", "", f"Source: `{os.environ['GITHUB_SHA']}`", ""]
    accepted = (os.environ.get("SMOLL_CANDIDATE_OUTCOME") == "success"
                and result.get("RH_PROVED") is True
                and result.get("WITNESS_ADMISSION") == "ACCEPTED"
                and all(result.get(k) == v for k, v in identity().items()))
    if accepted:
        accepted = (result.get("candidate_sha256") == digest(ROOT / "candidates/Accepted.lean")
                    and result.get("exact_type_log_sha256") == digest(RESULTS / "candidate-exact-type.log")
                    and result.get("axiom_log_sha256") == digest(RESULTS / "candidate-axioms.log")
                    and result.get("axiom_record_sha256") == digest(RESULTS / "candidate-axioms.json"))
    if accepted:
        lines += ["Accepted witness: exact native RH type and fresh standard-only axiom audit passed.",
                  "", "!=!=!=!=!=!=!=!"]
    elif result.get("SUPPORT") == "PASS":
        lines += ["Support compilation, exact endpoint types and fresh axiom audit passed.",
                  "", "**Global witness admission remains OPEN. RH has not been established.**"]
    else:
        lines += ["Verification is incomplete or failed. Inspect the retained evidence.",
                  "", "**No native RH closure is reported.**"]
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as stream:
        stream.write("\n".join(lines) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("sources", "dependencies", "foundation", "support", "candidate", "summary"))
    args = parser.parse_args()
    guard()
    RESULTS.mkdir(parents=True, exist_ok=True)
    if args.phase == "sources":
        inventory = check_sources()
        write_json(RESULTS / "source-inventory.json", {**identity(), "files": inventory,
                                                     "LOCAL_LEAN_EXECUTION": "FORBIDDEN"})
        cache_identity = {"files": inventory,
                          "types": digest(ROOT / "ci/EndpointTypes.lean"),
                          "audit": digest(ROOT / "ci/Audit.lean"),
                          "verifier": digest(Path(__file__))}
        foundation_identity = {"manifest": digest(ROOT / "source-manifest.json"),
                               "types": digest(ROOT / "ci/FoundationTypes.lean"),
                               "audit": digest(ROOT / "ci/FoundationAudit.lean"),
                               "verifier": digest(Path(__file__))}
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
            output.write(f"source_key={object_digest(cache_identity)}\n")
            output.write(f"foundation_key={object_digest(foundation_identity)}\n")
        print(f"SOURCE_INVENTORY=PASS|MODULES={len(inventory)}")
    elif args.phase == "dependencies":
        check_sources()
        write_json(RESULTS / "dependency-revisions.json", dependency_revisions())
        print("DEPENDENCY_PINS=PASS")
    elif args.phase == "foundation":
        support(foundation=True)
    elif args.phase == "support":
        support()
    elif args.phase == "candidate":
        candidate()
    else:
        summary()


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, RuntimeError) as error:
        print(f"SMOLL_EXTERNAL_VERIFICATION=FAIL|{error}", file=sys.stderr, flush=True)
        sys.exit(1)
