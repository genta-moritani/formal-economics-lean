import Mathlib
import ComparativeAdvantage.Ricardian

/-!
# Ricardian Phase 01: relative prices and physical import gains

This additive module uses the definitions and T01–T07 of RICARDO-P00.
The comparisons are conditional quantities per unit of labor, not an
equilibrium allocation or a welfare theorem.
-/

namespace ComparativeAdvantage

/-- T08: Strict physical import gains in the stipulated trade direction
imply the interior relative-price condition. The price's positivity
follows from A's gain and is not an additional hypothesis. -/
theorem termsOfTrade_of_countryLevelGainsFromExchange
    (e : RicardianEconomy) (p : ℝ)
    (h : 1 / e.aY < p / e.aX ∧ 1 / e.bX < 1 / (e.bY * p)) :
    MutuallyBeneficialTermsOfTrade e p := by
  rcases h with ⟨hA, hB⟩
  have hAx : e.aX < p * e.aY := by
    simpa only [one_mul] using
      (div_lt_div_iff₀ e.aY_pos e.aX_pos).mp hA
  have hAp : e.aX / e.aY < p :=
    (div_lt_iff₀ e.aY_pos).mpr hAx
  have hp : 0 < p := lt_trans (div_pos e.aX_pos e.aY_pos) hAp
  have hBx : p * e.bY < e.bX := by
    have h' := (div_lt_div_iff₀ e.bX_pos (mul_pos e.bY_pos hp)).mp hB
    simpa only [one_mul, mul_comm e.bY p] using h'
  have hpB : p < e.bX / e.bY :=
    (lt_div_iff₀ e.bY_pos).mpr hBx
  exact ⟨hAp, hpB⟩

/-- T09: At a given relative price, the interior-price condition is
equivalent to both strict physical import gains. -/
theorem termsOfTrade_iff_countryLevelGainsFromExchange
    (e : RicardianEconomy) (p : ℝ) :
    MutuallyBeneficialTermsOfTrade e p ↔
      (1 / e.aY < p / e.aX ∧ 1 / e.bX < 1 / (e.bY * p)) := by
  exact ⟨countryLevelGainsFromExchange e p,
    termsOfTrade_of_countryLevelGainsFromExchange e p⟩

/-- T10: Strict comparative advantage in the stipulated direction is
necessary and sufficient for the existence of strict physical import gains
for both countries at some relative price. -/
theorem comparativeAdvantage_iff_exists_countryLevelGainsFromExchange
    (e : RicardianEconomy) :
    StrictComparativeAdvantageX e ↔
      ∃ p : ℝ, 1 / e.aY < p / e.aX ∧ 1 / e.bX < 1 / (e.bY * p) := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := (comparativeAdvantage_iff_exists_termsOfTrade e).mp h
    exact ⟨p, (termsOfTrade_iff_countryLevelGainsFromExchange e p).mp hp⟩
  · rintro ⟨p, hp⟩
    exact (comparativeAdvantage_iff_exists_termsOfTrade e).mpr
      ⟨p, (termsOfTrade_iff_countryLevelGainsFromExchange e p).mpr hp⟩

#print axioms termsOfTrade_of_countryLevelGainsFromExchange
#print axioms termsOfTrade_iff_countryLevelGainsFromExchange
#print axioms comparativeAdvantage_iff_exists_countryLevelGainsFromExchange

section Examples

private def phase01Ordered : RicardianEconomy where
  aX := 1
  aY := 2
  bX := 6
  bY := 3
  aX_pos := by norm_num
  aY_pos := by norm_num
  bX_pos := by norm_num
  bY_pos := by norm_num

private def phase01Equal : RicardianEconomy where
  aX := 1
  aY := 2
  bX := 2
  bY := 4
  aX_pos := by norm_num
  aY_pos := by norm_num
  bX_pos := by norm_num
  bY_pos := by norm_num

private def phase01Reversed : RicardianEconomy where
  aX := 6
  aY := 3
  bX := 1
  bY := 2
  aX_pos := by norm_num
  aY_pos := by norm_num
  bX_pos := by norm_num
  bY_pos := by norm_num

-- E01: A has an absolute advantage in both goods.
example : AbsoluteAdvantageX phase01Ordered ∧ AbsoluteAdvantageY phase01Ordered := by
  norm_num [AbsoluteAdvantageX, AbsoluteAdvantageY, phase01Ordered]

-- E02: A concrete admissible price gives both gains (application of T09).
example :
    1 / phase01Ordered.aY < (1 : ℝ) / phase01Ordered.aX ∧
      1 / phase01Ordered.bX < 1 / (phase01Ordered.bY * (1 : ℝ)) := by
  apply (termsOfTrade_iff_countryLevelGainsFromExchange phase01Ordered 1).mp
  norm_num [MutuallyBeneficialTermsOfTrade, OpportunityCostAX,
    OpportunityCostBX, phase01Ordered]

-- E03: Strict comparative advantage gives an existential gain witness (T10).
example : ∃ p : ℝ,
    1 / phase01Ordered.aY < p / phase01Ordered.aX ∧
      1 / phase01Ordered.bX < 1 / (phase01Ordered.bY * p) := by
  apply (comparativeAdvantage_iff_exists_countryLevelGainsFromExchange phase01Ordered).mp
  norm_num [StrictComparativeAdvantageX, OpportunityCostAX,
    OpportunityCostBX, phase01Ordered]

-- E04: Equal opportunity costs give no price satisfying both strict gains.
example : ¬ ∃ p : ℝ,
    1 / phase01Equal.aY < p / phase01Equal.aX ∧
      1 / phase01Equal.bX < 1 / (phase01Equal.bY * p) := by
  intro h
  have h' := (comparativeAdvantage_iff_exists_countryLevelGainsFromExchange phase01Equal).mpr h
  norm_num [StrictComparativeAdvantageX, OpportunityCostAX,
    OpportunityCostBX, phase01Equal] at h'

-- E05: Reverse comparative advantage rules out the stipulated direction.
example : ¬ ∃ p : ℝ,
    1 / phase01Reversed.aY < p / phase01Reversed.aX ∧
      1 / phase01Reversed.bX < 1 / (phase01Reversed.bY * p) := by
  intro h
  have h' :=
    (comparativeAdvantage_iff_exists_countryLevelGainsFromExchange phase01Reversed).mpr h
  norm_num [StrictComparativeAdvantageX, OpportunityCostAX,
    OpportunityCostBX, phase01Reversed] at h'

-- E06: Lower endpoint gives no strict mutual gains.
example : ¬ (1 / phase01Ordered.aY < (1 / 2 : ℝ) / phase01Ordered.aX ∧
    1 / phase01Ordered.bX < 1 / (phase01Ordered.bY * (1 / 2 : ℝ))) := by
  intro h
  have h' :=
    (termsOfTrade_of_countryLevelGainsFromExchange phase01Ordered (1 / 2) h).1
  norm_num [OpportunityCostAX, phase01Ordered] at h'

-- E07: Upper endpoint gives no strict mutual gains.
example : ¬ (1 / phase01Ordered.aY < (2 : ℝ) / phase01Ordered.aX ∧
    1 / phase01Ordered.bX < 1 / (phase01Ordered.bY * (2 : ℝ))) := by
  intro h
  have h' := (termsOfTrade_of_countryLevelGainsFromExchange phase01Ordered 2 h).2
  norm_num [OpportunityCostBX, phase01Ordered] at h'

-- E08: Totalized division at a zero price cannot manufacture strict gains.
example : ¬ (1 / phase01Ordered.aY < (0 : ℝ) / phase01Ordered.aX ∧
    1 / phase01Ordered.bX < 1 / (phase01Ordered.bY * (0 : ℝ))) := by
  intro h
  have h' := (termsOfTrade_of_countryLevelGainsFromExchange phase01Ordered 0 h).1
  norm_num [OpportunityCostAX, phase01Ordered] at h'

-- E09: A negative price cannot satisfy the strictly beneficial interval.
example : ¬ (1 / phase01Ordered.aY < (-1 : ℝ) / phase01Ordered.aX ∧
    1 / phase01Ordered.bX < 1 / (phase01Ordered.bY * (-1 : ℝ))) := by
  intro h
  have h' := (termsOfTrade_of_countryLevelGainsFromExchange phase01Ordered (-1) h).1
  norm_num [OpportunityCostAX, phase01Ordered] at h'

end Examples
end ComparativeAdvantage
