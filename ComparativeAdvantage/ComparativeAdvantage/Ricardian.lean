import ComparativeAdvantage.Basic

/-!
# Verified results for the two-country, two-good Ricardian model
-/

namespace ComparativeAdvantage

/-- T01: Ratio and cross-product formulations of strict comparative advantage agree. -/
theorem comparativeAdvantage_equiv (e : RicardianEconomy) :
    e.aX / e.aY < e.bX / e.bY ↔ e.aX * e.bY < e.bX * e.aY := by
  exact div_lt_div_iff₀ e.aY_pos e.bY_pos

/-- T02: A's strict comparative advantage in X is B's in Y. -/
theorem reciprocalComparativeAdvantage (e : RicardianEconomy)
    (h : StrictComparativeAdvantageX e) : StrictComparativeAdvantageBY e := by
  rw [StrictComparativeAdvantageX, OpportunityCostAX, OpportunityCostBX] at h
  rw [StrictComparativeAdvantageBY, OpportunityCostBY, OpportunityCostAY]
  have hcross : e.aX * e.bY < e.bX * e.aY :=
    (comparativeAdvantage_equiv e).mp h
  rw [div_lt_div_iff₀ e.bX_pos e.aX_pos]
  simpa [mul_comm] using hcross

/-- T03: Strictly different opportunity costs admit an interior price. -/
theorem existsMutuallyBeneficialTermsOfTrade (e : RicardianEconomy)
    (h : e.aX / e.aY < e.bX / e.bY) :
    ∃ p : ℝ, MutuallyBeneficialTermsOfTrade e p := by
  let p := (e.aX / e.aY + e.bX / e.bY) / 2
  refine ⟨p, ?_, ?_⟩
  · dsimp [p, OpportunityCostAX]
    linarith
  · dsimp [p, OpportunityCostBX]
    linarith

/-- T04: An interior price implies strict comparative advantage. -/
theorem comparativeAdvantage_of_exists_termsOfTrade (e : RicardianEconomy)
    (h : ∃ p : ℝ, MutuallyBeneficialTermsOfTrade e p) :
    StrictComparativeAdvantageX e := by
  obtain ⟨p, hAp, hpB⟩ := h
  exact lt_trans hAp hpB

/-- T05: Strict comparative advantage is necessary and sufficient for such a price. -/
theorem comparativeAdvantage_iff_exists_termsOfTrade (e : RicardianEconomy) :
    StrictComparativeAdvantageX e ↔
      ∃ p : ℝ, MutuallyBeneficialTermsOfTrade e p := by
  constructor
  · intro h
    exact existsMutuallyBeneficialTermsOfTrade e h
  · exact comparativeAdvantage_of_exists_termsOfTrade e

/-- T06: At an admissible price, specialization and exchange raises physical
consumption per unit of labour for each country in its imported good. -/
theorem countryLevelGainsFromExchange (e : RicardianEconomy) (p : ℝ)
    (h : MutuallyBeneficialTermsOfTrade e p) :
    1 / e.aY < p / e.aX ∧ 1 / e.bX < 1 / (e.bY * p) := by
  rcases h with ⟨hAp, hpB⟩
  have hp : 0 < p := lt_trans (div_pos e.aX_pos e.aY_pos) hAp
  constructor
  · rw [div_lt_div_iff₀ e.aY_pos e.aX_pos]
    have := (div_lt_iff₀ e.aY_pos).mp hAp
    simpa [mul_comm] using this
  · rw [div_lt_div_iff₀ e.bX_pos (mul_pos e.bY_pos hp)]
    have := (lt_div_iff₀ e.bY_pos).mp hpB
    simpa [mul_comm] using this

/-- T07: Equal opportunity costs rule out a price satisfying both strict gains. -/
theorem noMutuallyBeneficialTermsOfTrade_of_equalOpportunityCosts
    (e : RicardianEconomy)
    (hEq : OpportunityCostAX e = OpportunityCostBX e) :
    ¬ ∃ p : ℝ, MutuallyBeneficialTermsOfTrade e p := by
  intro h
  obtain ⟨p, hAp, hpB⟩ := h
  rw [hEq] at hAp
  exact (not_lt_of_ge (le_of_lt hpB)) hAp

#print axioms comparativeAdvantage_equiv
#print axioms reciprocalComparativeAdvantage
#print axioms existsMutuallyBeneficialTermsOfTrade
#print axioms comparativeAdvantage_of_exists_termsOfTrade
#print axioms comparativeAdvantage_iff_exists_termsOfTrade
#print axioms countryLevelGainsFromExchange
#print axioms noMutuallyBeneficialTermsOfTrade_of_equalOpportunityCosts

end ComparativeAdvantage
