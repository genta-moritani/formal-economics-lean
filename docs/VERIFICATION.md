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

On systems with GNU coreutils, `sha256sum -c docs/SOURCE_SHA256.txt` is equivalent. All 29 entries in the updated manifest should pass. The manifest covers the frozen Lean sources and project configuration files, including empty placeholders, not the new publication documentation or generated build files.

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

## Historical verification results: v0.1.0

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


## Ricardian extension: v0.2.0 release candidate

The Ricardian extension was locally developed and
verified on 2026-12-30 using the pinned toolchain.

| Verification item | Recorded result |
|---|---:|
| Original Ricardian theorems | 7 |
| Additional Ricardian theorems | 191 |
| Total Ricardian theorem declarations | 198 |
| Axiom records | 198/198 |
| Regression examples | 183 |
| Required compiled module artifacts | 13/13 |
| Build errors | 0 |
| Unknown warnings | 0 |

The accepted foundational axioms are:

- `propext`
- `Classical.choice`
- `Quot.sound`

No additional axiom dependencies were reported
for the 198 audited Ricardian declarations.

### Known warnings

The modular release-candidate build retained the
following classified diagnostic occurrences:

| Category | Occurrences |
|---|---:|
| Module-system migration advisories | 208490 |
| Legacy copyright header formatting | 2 |
| Module docstring placement | 9 |
| Empty lines within commands | 24 |
| Typeclass generalization advisories | 3 |
| Total | 208528 |

These are diagnostic occurrences, including repeated
messages, not counts of independent proof defects.

The acceptance status is `PASS_WITH_KNOWN_WARNINGS`,
not a warning-free build.

### Reproduction

From the repository root:

```sh
(
    set -e
    cd ComparativeAdvantage
    lean --version
    lake --version
    lake build ComparativeAdvantage
)
```

For explicit module-level checks, after building:

```sh
(
    set -e
    cd ComparativeAdvantage
    lake env lean ComparativeAdvantage/Ricardian.lean

    for file in ComparativeAdvantage/Ricardian/*.lean
    do
        lake env lean "$file"
    done
)
```

Diagnostic output may vary by platform, caching and
build configuration.

The current Ricardian audit and historical monetary
audit together cover 275 research declarations.

A separate public-source snapshot was successfully
rebuilt and audited on 2026-12-30. The results are
recorded below.


## Public-source reproduction audit

Date: 2026-12-30.

Both projects were rebuilt from a separate snapshot
containing the 41 files intended for publication.

Previously compiled research modules were excluded.
Pinned dependency caches were reused.

| Verification item | ComparativeAdvantage | MonetaryTheory |
|---|---:|---:|
| Audited research declarations | 198 | 77 |
| Axiom records | 198/198 | 77/77 |
| Build exit code | 0 | 0 |
| Nonstandard axiom dependencies | 0 | 0 |
| Build errors | 0 | 0 |
| Classified warning occurrences | 208528 | 27 |
| Unclassified warnings | 0 | 0 |

Total audited research declarations: 275/275.

The recorded status is PASS_WITH_KNOWN_WARNINGS.

The source snapshot was verified against SHA-256
hashes before and after the rebuild.

### Recorded environment

- Platform: macOS, ARM64.
- Lean: 4.37.0-rc1.
- Lean commit: 0b77e12952ad39077d80d8bd6b66d601f225c321.
- Mathlib commit: 31ce06eaadf4a200c0e1407c5f10953cf606b8f8.

### Reproducibility limitations

This audit demonstrates a fresh build of the research
modules using cached pinned dependencies on the
author's machine.

It does not establish independent third-party
reproduction, a dependency-cache-free installation,
or cross-platform compatibility.

The final documentation was updated after the rebuild.
The mathematical source files and build configuration
were not changed by that documentation update.
