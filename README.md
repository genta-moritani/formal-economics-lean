# Formal Economics in Lean 4

Formalization, verification, and extension of economic theory in Lean 4, with an emphasis on monetary theory, assumptions, and information preservation.

**Author:** Genta Moritani  
**Status:** Research software; initial release candidate (v0.1.0)

## Research objectives

This repository uses formal proof to examine economic theories: to reconstruct selected propositions, make assumptions explicit, characterize their conditions of validity, identify limits of representation and inference, and develop mathematically justified extensions. Formal verification is a research instrument, not a substitute for economic interpretation or empirical evidence.

## Current research assets

| Project | Scope | Audited theorem declarations |
|---|---|---:|
| [ComparativeAdvantage](ComparativeAdvantage/) | Two-country, two-good Ricardian comparative advantage | 7 |
| [MonetaryTheory](MonetaryTheory/) | Fisher's static equation of exchange, quantity theory, aggregation and assumption audits | 77 |
| **Total** | | **84** |

Counts refer to the research declarations with explicit axiom checks, excluding a preliminary build-test theorem. They do not count independent discoveries.

### Ricardian comparative advantage

The model establishes an equivalence between strict comparative advantage and the existence of an interior relative price, and shows conditional gains in importable quantities per unit of labor. It does not establish equilibrium prices, actual trade, or welfare improvements.

See [Ricardo: model, theorems and limitations](docs/RICARDO.md).

### Fisher's quantity theory

Selected results include:

- A transaction-level construction of the equation of exchange using a specified reference-price aggregation rule.
- An exact characterization of proportionality: in positive states satisfying `MV = PT`, `P₂/P₁ = M₂/M₁` if and only if `V₂/T₂ = V₁/T₁`.
- An explicit example of distinct transaction quantity distributions with identical aggregate states.
- A distinction between net and gross signed payments, including the absence of a finite upper bound on gross payments from net payments alone.
- Scale transformations, reference-relative purchasing power, and the effect of the composition of money and deposits in the extended equation.
- Algebraic non-identification of price responses by the equation of exchange alone.

These results distinguish identities, assumptions, mathematical consequences and modern extensions. They do not refute Fisher's conditional causal arguments or establish empirical novelty.

See [Fisher: findings, source correspondence and limitations](docs/FISHER.md).

## Build and verify

Install [elan](https://github.com/leanprover/elan) and Git. The two directories are independent Lake projects, each with a pinned toolchain and dependency manifest. Both use Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

From the repository root, in a POSIX shell:

```sh
(cd ComparativeAdvantage && lake build)
(cd MonetaryTheory && lake build)
```

A first build may download substantial dependencies. If available for the pinned revision, `lake exe cache get` inside each project can reduce compilation time. Do not run `lake update` when reproducing the frozen baseline.

See [verification instructions](docs/VERIFICATION.md) for explicit module and axiom checks and the [source SHA-256 manifest](docs/SOURCE_SHA256.txt).

## Research status and scope

The Fisher baseline was frozen on 2026-12-01. Both projects were locally rebuilt and audited on 2026-12-23. The recorded dependencies of the 84 audited declarations are limited to Lean's standard foundational axioms; no `sorryAx` was reported. The repository retains the frozen research source bytes, including four empty monetary-theory placeholders that are not implemented research modules.

The work is AI-assisted. The author is responsible for the research claims, interpretation and released artifacts. Formal correctness is relative to the encoded definitions and assumptions; it is not independent peer review, a proof of empirical validity, or a guarantee of novelty.

## Citation and licensing

See [CITATION.cff](CITATION.cff) for citation metadata. This repository is licensed under the [Apache License 2.0](LICENSE). Copyright (c) 2026 Genta Moritani. The Fisher source PDF is not included; bibliographic information is in the Fisher documentation.
