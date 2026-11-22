#!/usr/bin/env python3
"""Fail-closed external audit for the stable batched strong-theorem surface."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "ci-results"
CACHE = ROOT / ".smoll-cache"
OBJECTS = CACHE / "lib" / "lean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TARGET_RE = re.compile(
    r"^\s*#print\s+axioms\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*$", re.M
)
EXPECTED_TARGETS = [
    "SmollReemanian.StrongTheorems.nativeRH_of_semanticStrongPNT",
    "SmollReemanian.StrongTheorems.nativeRH_of_telescopingStrongPNT",
    "SmollReemanian.StrongTheorems.directSpectralRow",
    "SmollReemanian.StrongTheorems.primeArchimedeanDerivative",
    "SmollReemanian.StrongTheorems.shiftedTaylorRemainder",
    "SmollReemanian.StrongTheorems.rationalMassPacketVariation",
    "SmollReemanian.StrongTheorems.cofinalActualVariation_of_discretePackets",
    "SmollReemanian.StrongTheorems.nativeRH_of_threeStageCertificate",
    "SmollReemanian.StrongTheorems.nativeRH_of_actualPositiveRealization",
    "SmollReemanian.StrongTheorems.nativeRH_of_actualFluxInterface",
] + [
    f"SmollReemanian.StrongTheorems.Finite.{name}"
    for name in (
        "factorialCalibration",
        "gridNineSecondMoment",
        "degreeTenPerturbationPreservesPrefix",
        "degreeTenKernelCoarsening",
        "hypergeomNineRowsNonnegative",
        "hypergeomNineVariationOne",
        "hypergeomNineNoPositiveRealization",
        "finitePrefixDoesNotImplyPositiveRealization",
        "w9FiniteSeedAccepted",
        "noAcceptedLegacyForwardWitness",
    )
] + [
    f"SmollReemanian.StrongTheorems.Energy.{name}"
    for name in (
        "uniformEnergyImpliesRH",
        "uniformEnergyIffRH",
        "w9EnergyWindowsThroughNine",
        "postW9EnergyWindowsIffRH",
        "energyStepFromNineIffRH",
        "strongPNTFitGivesEnergyWindow",
        "strongPNTContractionGivesEnergyStep",
        "allStrongPNTFitsGiveRH",
        "checkedTailPacketGivesRH",
    )
] + [
    f"SmollReemanian.StrongTheorems.Spectral.{name}"
    for name in (
        "exactFinitePlusTail",
        "exactTailRealError",
        "geometricTailNormBound",
        "spectralMomentEnclosure",
        "spectralTailTelescopingGivesRH",
        "conePrefixMomentError",
        "conePrefixTelescopingGivesRH",
        "dualLowerBoundsActual",
        "actualBoundsDualUpper",
        "dualLowerMonotone",
        "dualUpperMonotone",
        "dualEnvelopesDoNotCross",
        "dualEnvelope",
        "dualEnvelopeFitsGiveRH",
        "dualEndpointFitGivesEnergyWindow",
        "allDualEndpointFitsGiveRH",
        "cofinalOnLineMassGivesRH",
    )
] + [
    f"SmollReemanian.StrongTheorems.Packets.{name}"
    for name in (
        "rowPacketCheckArithmetic",
        "rowPacketNominalVariation",
        "rowPacketVariation",
        "cofinalRowPacketsGiveRH",
        "massPacketCheckNumeric",
        "massPacketTrueTail",
        "massPacketVariation",
        "discretePrecisionIndex",
        "discretePacketsGiveCofinalVariation",
        "discretePacketsGiveRH",
    )
] + [
    f"SmollReemanian.StrongTheorems.Analytic.{name}"
    for name in (
        "zeroScaleOutsideW9Radius",
        "inverseZeroScaleBound",
        "cauchyDerivativeEnvelope",
        "exactCenterTaylorTransport",
        "squareCoordinateLogDerivative",
        "thetaPrimeCoordinateAtOne",
        "zetaOneZeroFreeOnRadiusThree",
        "radiusThreeCauchyDerivativeEnvelope",
    )
]
MODULES = [
    "SmollReemanian.StrongPNTZeroScaleHeight",
    "SmollReemanian.StrongPNTCauchyEnvelope",
    "SmollReemanian.StrongPNTRegularizedCenterTransport",
    "SmollReemanian.StrongPNTDualWindowFit",
    "SmollReemanian.StrongPNTOnLineMassSaturation",
    "SmollReemanian.StrongPNTSquareLogDerivativeBridge",
    "SmollReemanian.StrongPNTThetaPrimeCoordinate",
    "SmollReemanian.StrongPNTRadiusThreeDisk",
    "SmollReemanian.StrongTheoremsFinite",
    "SmollReemanian.StrongTheoremsEnergy",
    "SmollReemanian.StrongTheoremsSpectral",
    "SmollReemanian.StrongTheoremsPackets",
    "SmollReemanian.StrongTheoremsAnalytic",
    "SmollReemanian.StrongTheorems",
    "SmollReemanian.StrongTheoremsTypes",
    "SmollReemanian.StrongTheoremsAnalyticTypes",
    "SmollReemanian.StrongTheoremsRemainingTypes",
    "SmollReemanian.StrongTheoremsAudit",
]


def fail(message: str) -> None:
    raise RuntimeError(message)


def guard() -> None:
    if (
        os.environ.get("GITHUB_ACTIONS") != "true"
        or os.environ.get("RUNNER_OS") != "Linux"
        or os.environ.get("SMOLL_EXTERNAL_CI") != "1"
    ):
        fail("Execution is restricted to the authorized external GitHub CI job")


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def identity() -> dict[str, str]:
    return {
        "source_sha": os.environ["GITHUB_SHA"],
        "run_id": os.environ["GITHUB_RUN_ID"],
        "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT", "1"),
    }


def read_json(path: Path) -> object:
    return json.loads(path.read_text(encoding="utf-8"))


def parse_axioms(text: str, target: str) -> list[str]:
    quoted = re.escape(target)
    populated = re.findall(
        r"'" + quoted + r"'\s+depends on axioms:\s*\[([^\]]*)\]",
        text,
        re.S,
    )
    empty = re.findall(
        r"'" + quoted + r"'\s+does not depend on any axioms", text
    )
    if len(populated) + len(empty) != 1:
        fail(f"Malformed, missing, or duplicated axiom output: {target}")
    axioms = [] if empty else [
        item.strip() for item in populated[0].split(",") if item.strip()
    ]
    unexpected = set(axioms) - ALLOWED_AXIOMS
    if unexpected:
        fail(f"Unapproved transitive axioms for {target}: {sorted(unexpected)}")
    return axioms


def main() -> None:
    guard()
    support_path = RESULTS / "support-result.json"
    if not support_path.is_file():
        fail("The exact-head support audit has not completed")
    support = read_json(support_path)
    if not isinstance(support, dict) or support.get("status") != "PASS":
        fail("The exact-head support audit did not pass")
    if any(support.get(key) != value for key, value in identity().items()):
        fail("Support evidence belongs to another invocation")

    source = ROOT / "SmollReemanian/StrongTheoremsAudit.lean"
    targets = TARGET_RE.findall(source.read_text(encoding="utf-8"))
    if targets != EXPECTED_TARGETS:
        fail("Strong-theorem audit target register changed or is incomplete")

    module_evidence: dict[str, dict[str, str]] = {}
    for module in MODULES:
        base = OBJECTS / module.replace(".", "/")
        olean = Path(str(base) + ".olean")
        ilean = Path(str(base) + ".ilean")
        log = CACHE / "logs" / f"{module}.log"
        for path in (olean, ilean, log):
            if not path.is_file():
                fail(f"Missing externally compiled strong-theorem evidence: {path}")
        module_evidence[module] = {
            "olean_sha256": digest(olean),
            "ilean_sha256": digest(ilean),
            "log_sha256": digest(log),
        }

    audit_log = CACHE / "logs/SmollReemanian.StrongTheoremsAudit.log"
    output = audit_log.read_text(encoding="utf-8")
    records = {target: parse_axioms(output, target) for target in targets}
    result = {
        **identity(),
        "status": "PASS",
        "targets": targets,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "records": records,
        "modules": module_evidence,
        "audit_source_sha256": digest(source),
        "exact_types_source_sha256": digest(
            ROOT / "SmollReemanian/StrongTheoremsTypes.lean"
        ),
        "analytic_exact_types_source_sha256": digest(
            ROOT / "SmollReemanian/StrongTheoremsAnalyticTypes.lean"
        ),
        "remaining_exact_types_source_sha256": digest(
            ROOT / "SmollReemanian/StrongTheoremsRemainingTypes.lean"
        ),
        "RH_PROVED": False,
        "WITNESS_ADMISSION": "OPEN",
    }
    result_path = RESULTS / "strong-theorems-result.json"
    result_path.write_text(
        json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(
        f"STRONG_THEOREMS_AUDIT=PASS|TARGETS={len(targets)}|"
        "STANDARD_ONLY=true|RH_PROVED=false",
        flush=True,
    )


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, RuntimeError) as error:
        print(f"STRONG_THEOREMS_AUDIT=FAIL|{error}", file=sys.stderr, flush=True)
        sys.exit(1)
