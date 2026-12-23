# Verification and reproducibility

## Recorded environment

| Component | Version or revision |
|---|---|
| Lean | `leanprover/lean4:v4.37.0-rc1` |
| Lean commit (Fisher baseline) | `0b77e12952ad39077d80d8bd6b66d601f225c321` |
| Lake (Fisher baseline) | `5.0.0-src+0b77e12` |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |

Both projects have their own `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`. Reproduce with the recorded versions; do not update dependencies or normalize frozen source line endings.

## Source integrity

From the repository root:

```sh
shasum -a 256 -c docs/SOURCE_SHA256.txt
```

On systems with GNU coreutils, `sha256sum -c docs/SOURCE_SHA256.txt` is equivalent. All 17 entries should pass. The manifest covers the frozen Lean sources and project configuration files, including empty placeholders, not the new publication documentation or generated build files.

## Build and explicit axiom checks

Install elan and Git. Allow sufficient disk space for Mathlib and build artifacts. From the repository root:

```sh
(
  set -e
  cd ComparativeAdvantage
  lean --version
  lake --version
  lake build
  lake env lean ComparativeAdvantage/Ricardian.lean
  lake env lean ComparativeAdvantage.lean
)
(
  set -e
  cd MonetaryTheory
  lean --version
  lake --version
  lake build
  lake env lean MonetaryTheory/QuantityTheory.lean
  lake env lean MonetaryTheory/QuantityTheoryAggregation.lean
  lake env lean MonetaryTheory.lean
)
```

Run each module check separately when counting `#print axioms` output; root-module and build output may repeat diagnostics. A clean environment may require dependency downloads. The build job count can vary with caching and environment.

## Recorded results

The internal Fisher freeze on 2026-12-01 recorded successful module and root checks and a successful Lake build. The publication preparation on 2026-12-23 recorded successful local builds for both projects and matching SHA-256 hashes for all 17 frozen files.

| Research module | Audited theorem declarations | Recorded result |
|---|---:|---|
| Ricardian.lean | 7 | PASS |
| QuantityTheory.lean | 46 | PASS |
| QuantityTheoryAggregation.lean | 31 | PASS |
| Total | 84 | PASS |

The recorded axiom output for these declarations contains only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` was reported. These are standard Lean foundational axioms. The 84 count excludes a preliminary build-test theorem. Axiom checks are evidence about the listed declarations, not an audit of every declaration in Mathlib.

Known nonblocking warnings include module-system recommendations, module documentation, copyright header length and empty lines in proofs. Frozen sources were retained rather than changed solely to eliminate style warnings.

## Evidence and limitations

This document summarizes local execution records. The publication documentation itself does not constitute an independent third-party Lean replay or a new source-text audit. Raw internal logs and private local paths are not included. Independent reproduction can use the commands and source manifest above.

A successful Lean proof establishes a proposition relative to its formal definitions, assumptions and foundational axioms. It does not by itself establish economic relevance, faithful interpretation of a historical source, causal validity, empirical adequacy or scholarly novelty.
