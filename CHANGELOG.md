# Changelog

## v0.2.0 - 2026-12-30

### Added

- 191 Ricardian research theorem declarations.
- 183 regression examples.
- Eleven extension modules and an aggregate import.
- Strict and weak exchange-gain characterizations.
- Labor-constrained production and feasible trade.
- Price, wage and production-value support results.
- Conditional welfare and compensation results.
- Finite-country and finite-good production models.
- Formal correspondence with selected two-good
  constructions.
- Theorem inventory and assumption documentation.

### Preserved

- The original seven Ricardian research theorems.
- The original monetary-theory source files and
  77 audited monetary research declarations.
- The pinned Lean and Mathlib revisions.

### Technical notes

One regression fixture was made visible across modules
during modularization. Its mathematical content and
the theorem proofs were not changed by that adjustment.

The modular build passed with known migration,
formatting and typeclass generalization advisories.

### Reproduction audit

The v0.2.0 release candidate was rebuilt from a separate
public-source snapshot on 2026-12-30.

All 275 research theorem declarations passed the axiom
audit. Both projects built successfully with known
warnings and no unclassified warnings.

Pinned dependency caches were reused.
Previously compiled research modules were excluded.

## v0.1.0

Initial release containing seven Ricardian and
77 monetary-theory research theorem declarations.
