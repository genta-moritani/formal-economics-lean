# Ricardian comparative advantage

## Model and research question

In a two-country (A, B), two-good (X, Y) Ricardian model, what is the logical relationship between strict comparative advantage and mutually beneficial terms of trade?

Let `aX`, `aY`, `bX`, `bY` be strictly positive real unit labor requirements. Let `p` denote the quantity of Y exchanged for one unit of X. The opportunity costs of X are `aX/aY` and `bX/bY`. Absolute advantage compares labor requirements for the same good; comparative advantage compares opportunity costs.

The model defines mutually beneficial terms of trade as `aX/aY < p < bX/bY`. At such a price, each country can obtain more of its import good per unit of labor through the stipulated exchange than through direct production.

## Theorem inventory

The declarations are in [Ricardian.lean](../ComparativeAdvantage/ComparativeAdvantage/Ricardian.lean), using the definitions in [Basic.lean](../ComparativeAdvantage/ComparativeAdvantage/Basic.lean).

| ID | Declaration | Result |
|---|---|---|
| T01 | `comparativeAdvantage_equiv` | The ratio inequality is equivalent to the cross-product inequality under positive denominators. |
| T02 | `reciprocalComparativeAdvantage` | A's strict comparative advantage in X implies B's strict comparative advantage in Y. |
| T03 | `existsMutuallyBeneficialTermsOfTrade` | An interior relative price exists; the arithmetic mean is an explicit witness. |
| T04 | `comparativeAdvantage_of_exists_termsOfTrade` | Existence of an interior price implies strict comparative advantage. |
| T05 | `comparativeAdvantage_iff_exists_termsOfTrade` | Strict comparative advantage is equivalent to existence of an interior price. |
| T06 | `countryLevelGainsFromExchange` | At an admissible price, `p/aX > 1/aY` and `1/(bY*p) > 1/bX`. |
| T07 | `noMutuallyBeneficialTermsOfTrade_of_equalOpportunityCosts` | Equal opportunity costs exclude an interior price satisfying both strict inequalities. |

## Assumptions and dependencies

T01 uses positive denominators. T02 additionally uses positivity of the reciprocal-ratio denominators. T03 and T04 rely on order properties; T05 combines them. T06 uses the four positive labor requirements and the price inequalities, deriving positivity of the price from its lower bound. T07 follows from equality of opportunity costs and strict order. The model's positive-coefficient domain is stronger than the mathematical requirements of some individual order-theoretic arguments.

## Interpretation and limitations

The result is a conditional comparison of physical quantities per unit of labor at an exogenous relative price. The model does not include labor endowments, demand, preferences, full employment, market clearing, endogenous price formation, transportation costs, monetary settlement, actual trade, complete specialization, distributional effects or aggregate welfare.

This is a modern formal reconstruction of the classical Ricardian model, not a line-by-line formalization of a specified edition of Ricardo's text. No claim of priority or novelty is made for the standard propositions.

Potential extensions include weak comparative advantage, labor endowments, production possibilities, consumption and utility, and conditions for equilibrium. These are not implemented claims.

## Verification

Seven research theorem declarations were checked with `#print axioms`. See [VERIFICATION.md](VERIFICATION.md). The separate preliminary theorem in the library entry point is not counted among the seven.
