# Ricardian trade theory

## Research objective

This project reconstructs and extends the mathematical
structure of Ricardian trade theory in Lean 4.

Its purpose is to provide a cumulative and verifiable
research foundation rather than merely reproduce
standard textbook propositions.

## Baseline model

Countries A and B produce goods X and Y using strictly
positive real unit labor requirements aX, aY, bX and bY.

The relative price p denotes units of Y per unit of X.

Strict comparative advantage of A in X is expressed as:

    aX / aY < bX / bY

Strictly mutually beneficial terms of trade satisfy:

    aX / aY < p < bX / bY

The original seven theorems establish the relevant
order-theoretic equivalences and conditional physical
gains from exchange.

## Extended research program

| Module | Research scope | Theorems |
|---|---|---:|
| Ricardian | Baseline comparative advantage | 7 |
| ExchangeGains | Converse and equivalence results | 3 |
| BoundaryConditions | Weak gains and boundary cases | 18 |
| Production | Labor constraints and production frontiers | 18 |
| TradeAllocation | Feasible production and consumption | 32 |
| PricesAndWages | Cost support and value maximization | 32 |
| Welfare | Dominance, budgets and conditional efficiency | 32 |
| Compensation | Finite households and balanced transfers | 24 |
| FiniteEconomy | Finite countries and goods | 8 |
| InternationalCosts | Pairwise cost and wage conditions | 8 |
| ProductionOptimization | Finite production maximization | 8 |
| TwoCountryReduction | Correspondence with the baseline model | 8 |
| Total | | 198 |

## Principal mathematical results

### Exchange and production

Strict comparative advantage is equivalent to the
existence of an admissible relative price yielding
strict physical import gains for both countries.

Weak gains, equality cases and endpoint behavior are
also characterized.

Labor-constrained production sets are constructed and
their geometric and efficiency properties established
under the stated assumptions.

### Trade allocations

Production and net imports determine consumption.
Physical conservation is distinguished from value balance.

Under appropriate labor endowments and admissible
relative prices, feasible specialized trade allocations
can be constructed explicitly.

Consumption outside domestic production possibilities
is distinguished from preference-based welfare gains.

### Prices and wages

Admissible relative prices are connected to unit labor
costs, relative wages and specialization incentives.

At suitable prices, specialized production maximizes
production value under the encoded labor constraints.

These are conditional support results, not a general
equilibrium existence theorem.

### Welfare and compensation

Preference assumptions are introduced explicitly.

Conditional improvements are established through
componentwise bundle dominance.

The project also formalizes budget constraints,
consumer optimality and conditional weak Pareto
efficiency.

Finite-household compensation results distinguish
domestically balanced transfers from global balance.

Aggregate income coverage provides conditions for
balanced compensation. Welfare conclusions require
the stated affordability and optimization assumptions.

### Finite-country, finite-good models

The generalized model uses finite sets of countries
and goods with positive labor coefficients and
nonnegative labor endowments.

Pairwise comparative advantage is connected to
relative wage intervals and cost advantages.

Production-value maximizers are constructed under
the stated finite-model assumptions.

Selected production and valuation constructions are
formally related to the baseline two-good model.

## Historical and theoretical interpretation

The project is a modern mathematical reconstruction
and extension of Ricardian trade theory.

It does not assert that all formalized propositions
were explicitly stated by David Ricardo.

The formal framework provides a basis for distinguishing
logical consequences of existing assumptions from
extensions requiring additional assumptions or
model structure.

No new historical attribution or priority claim
is established by the formal proofs.

## Limitations

The project does not establish:

- General equilibrium existence.
- Endogenous determination of international prices.
- Simultaneous global specialization from pairwise
  comparative advantage alone.
- Unconditional welfare improvements for all households.
- Complete formalizations of general gains-from-trade
  theorems.
- Empirical validity or historical novelty.

## Verification and further documentation

- [Theorem inventory](RICARDO_THEOREMS.md)
- [Assumptions and scope](RICARDO_ASSUMPTIONS.md)
- [Verification and reproducibility](VERIFICATION.md)

The original Ricardian theorem source files are retained.
