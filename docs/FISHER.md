# Fisher's quantity theory: formalization and structural audit

## Research question and source

Which propositions follow from definitions and accounting consistency, and which require additional economic assumptions?

Primary source: Irving Fisher, assisted by Harry G. Brown, *The Purchasing Power of Money, its Determination and Relation to Credit, Interest and Crises*, New and Revised Edition, Macmillan, 1922. The research used the Online Library of Liberty reflow PDF (330 pages). Its recorded SHA-256 is `bc4429663aba98678f924e712752cee9adc7bf42d9c71a112145950ebd8ea7d4`. The PDF is not redistributed here. Printed pagination and reflow-PDF pagination do not have a constant offset.

The source correspondences below summarize the project's prior source audit; they have not been independently rechecked against the original book for this publication package. Modern constructions and extensions are distinguished from source reproduction.

## Implementation

- [QuantityTheory.lean](../MonetaryTheory/MonetaryTheory/QuantityTheory.lean): 46 theorem declarations, 22 definitions and 4 structures.
- [QuantityTheoryAggregation.lean](../MonetaryTheory/MonetaryTheory/QuantityTheoryAggregation.lean): 31 theorem declarations and 11 definitions.

The internal baseline `FISHER-QT-D4-v1.0.0` was frozen on 2026-12-01. Its scope is the static equation of exchange, conditional proportionality, comparative statics, selected index constructions and scale transformations, a limited deposit-money extension, and algebraic identification limits. It is not a complete formalization of Fisher's book.

| Classification | QuantityTheory | Aggregation | Total |
|---|---:|---:|---:|
| Primary-source reproduction (R) | 5 | 4 | 9 |
| Assumption audit (A) | 16 | 17 | 33 |
| Technical lemmas (L) | 17 | 9 | 26 |
| Extension (E) | 8 | 1 | 9 |
| Total | 46 | 31 | 77 |

The categories are inherited from the internal theorem ledger. Extensions are not necessarily novel in the literature. Algebraic restatements, aliases and overlapping invariants are not separate economic discoveries.

## 1. Transaction-level construction of the exchange equation

For a finite family of transactions, let `qᵢ`, `pᵢ`, and `eᵢ` be quantities, prices, and payments. Assume `eᵢ = pᵢqᵢ`. Let `E = Σ eᵢ`. Then `E = Σ pᵢqᵢ`. Define velocity `V = E/M` for a nonzero money stock `M`. This yields `MV = E`.

For external reference prices `rᵢ`, define `T = Σ rᵢqᵢ` and `P = E/T`. With `T ≠ 0`, `PT = E`. The constructor `MonetaryState.fromTransactionsAtReferencePrices` establishes the exchange equation for positive `M`, `E`, and `T` from these identities. A general `MonetaryState` instead carries the exchange equation as a structure condition.

Key declarations: `aggregateExchange`, `equationOfExchange`, `equationOfExchange_nonzero`, `equationOfExchange_iff`, `priceLevel_mul_tradeVolume_eq_totalTradeValue`, `fromTransactionsAtReferencePrices_exchange_eq`.

This is a value-preserving construction, not a causal theory. The correspondence of reference prices to commodities, qualities and units is a semantic assumption. The model does not construct empirical period-average money stocks. Lean's totalized division permits zero cases without the intended economic interpretation.

## 2. Exact proportionality and comparative statics

For two positive states satisfying the exchange equation,

$$
\frac{P_2}{P_1}=\frac{M_2}{M_1}\frac{V_2}{V_1}\frac{T_1}{T_2}.
$$

Consequently,

$$
\frac{P_2}{P_1}=\frac{M_2}{M_1}\quad\Longleftrightarrow\quad\frac{V_2}{T_2}=\frac{V_1}{T_1}.
$$

Separate constancy of velocity and trade volume is sufficient but not necessary. Proportional changes in both can preserve their ratio. A money increase can also coexist with a price decrease in admissible numerical states.

Key declarations: `fisher_proportionality`, `fisher_proportionality_iff`, `fisher_proportionality_without_constancy`, `money_increase_price_decrease_possible`, `priceLevel_increase_iff` (QT-021, QT-023–026).

These are comparisons of states, not a description of adjustment paths or a causal intervention.

## 3. Aggregation, non-uniqueness and information loss

For positive total value `E`, every `k > 0` gives a factorization `P = k`, `T = E/k`. Total value alone does not select a unique price index and trade volume. Fixing one nonzero factor identifies the other.

A concrete non-injectivity witness uses two transactions with current and reference prices all equal to 1:

| Transaction | Family A quantity | Family B quantity |
|---|---:|---:|
| 1 | 1 | 0.5 |
| 2 | 1 | 1.5 |

For any common positive money stock `M`, both produce the same aggregate `(M, 2/M, 1, 2)`, ordered as `(M,V,P,T)`. The represented quantity distributions differ, not merely their order. Thus the aggregate state does not identify the original quantity distribution.

Key declarations: `aggregate_factorization_not_unique`, `priceLevel_unique_given_tradeVolume`, `tradeVolume_unique_given_priceLevel`, `priceLevel_eq_iff_referenceTradeVolume_eq`, `informationLoss_transactions_distinct`, `informationLoss_same_aggregate_state` (QT-054–059).

The example does not establish loss of attributes absent from the input type, such as buyer and seller identity, commodity identity or transaction time. It also does not establish the empirical superiority of a history-preserving model.

## 4. Signed payments: net versus gross

In a separate signed-payment model, `N = Σ eᵢ` and `G = Σ |eᵢ|`. Then `|N| ≤ G`, with equality when the positive or negative payment part is zero. For fixed net payments, gross payments have no finite upper bound, even with two constructed transactions. The corresponding velocity inequality uses a positive money stock.

Key declarations: `absNetPayments_eq_grossPayments_iff`, `absNetVelocity_le_grossVelocity`, `grossPayments_unbounded_given_netPayments` (QT-013, QT-014, QT-019).

This is a modern mathematical extension. The signed representation is not Fisher's ordinary nonnegative expenditure model, and algebraic witnesses do not establish institutional feasibility.

## 5. Scale transformations and purchasing power

For `k > 0`, distinguish three numerical transformations:

| Variable | Current prices and M scaled | Current/reference prices and M scaled | Reference prices only scaled |
|---|---|---|---|
| M | kM | kM | M |
| E | kE | kE | E |
| V | V | V | V |
| T | T | kT | kT |
| P | kP | P | P/k |
| 1/P | 1/(kP) | 1/P | k/P |

Purchasing power per unit is defined as `1/P`, and the reference-relative balance measure is `B/P`. Under the first convention, scaling `B` as well preserves `B/P`. The other conventions change the numerical reference units; their numerical effects must not be interpreted as changes in physical purchasing power without additional assumptions.

The theorem `rescaleUnit_eq_fromMVT` shows equality of aggregate states produced by two numerical construction paths. It does not identify actual monetary operations or establish causal equivalence between redenomination and monetary expansion.

Key declarations: `priceLevel_scaleCurrentPrices`, `priceLevel_scaleReferencePrices`, `priceLevel_scaleCurrentAndReferencePrices`, `purchasingPowerPerUnit_anti`, `rescaleUnit_purchasingPowerOfBalance_invariant`, `rescaleUnit_eq_fromMVT` (QT-063, QT-066–067, QT-070, QT-076–077).

## 6. Deposit money

The extended structure assumes `MV + DW = PT`, where `D` and `W` are deposit stock and velocity. When `D = 0`, the ordinary equation is recovered. Define `S = M + D` and `U = (MV + DW)/S` on the positive-value domain. Then `SU = PT`.

With fixed component velocities and trade volume, equal total stocks can coexist with different prices when their composition differs. Proportionality of total stock and price is characterized by invariance of `U/T`.

Key declarations: `extendedExchange_without_deposits`, `extendedExchange_aggregate`, `extended_fisher_proportionality`, `extended_fisher_proportionality_iff`, `sameTotalMoney_differentPrice_possible` (QT-034–036, QT-038–039).

The extended equation is assumed in the structure, not derived from media-specific transactions. Bank balance sheets, credit creation, settlement and behavioral determination of deposit shares are not modeled.

## 7. Limits of causal identification

For any positive money stock `m`, positive price level `p`, and fixed positive trade volume `t`, setting `V = pt/m` yields an algebraically compatible state. An arbitrary positive price-response function can therefore be made compatible with the exchange equation by choosing velocity accordingly. A money increase can coexist with a price increase, no change, or a decrease.

Key declarations: `arbitrary_money_price_compatible`, `arbitrary_price_response_compatible`, `arbitrary_price_at_fixed_trade`, `money_increase_price_response_nonidentified` (QT-043–046).

Compatibility is not economic realizability. The result concerns what the identity alone identifies; it does not refute Fisher's supplementary causal assumptions.

## Source correspondence and scope

| Topic | Source locations in the prior audit | Nature of implementation |
|---|---|---|
| Exchange equation and velocity | Ch. II §4; App. II §6 | Formula reconstruction and transaction bridge; average stock supplied externally |
| Reference-price aggregation | Chs. IX–X, especially printed pp. 199–201 | One source-supported index construction, not complete index theory |
| Conditional proportionality | Ch. II §§2, 4–5 | Reproduction and assumption audit |
| Scale and purchasing power | Ch. II §§1, 5; Ch. X | Core reciprocal relation and modern transformation taxonomy |
| Deposits | Ch. III §§4–5 | Limited extended equation and conditional comparative statics |
| Identity and causal premises | Ch. VIII §§2–4 | Modern algebraic identification audit |
| Index factorization | App. X §1 | Mathematical audit motivated by correlative index pairs |

## Research limitations

The current scope excludes complete monetary and commodity ontologies, empirical average-money construction, full index-number theory, behavioral mechanisms, banking and settlement, credit creation, transition dynamics, and positive causal identification. The four empty modules named CreditCreation, DebtAndSettlement, MonetaryFunctions and MonetaryOntology are retained placeholders, not implemented results.

The results motivate further study of economic representations and the preservation of transaction and operation information. They do not establish a general theory of information preservation, empirical effectiveness, or priority in the literature.

See [VERIFICATION.md](VERIFICATION.md) for reproducibility and the recorded local verification status.
