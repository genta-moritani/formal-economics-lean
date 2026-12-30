import Mathlib
import ComparativeAdvantage.Ricardian.ExchangeGains

/-!
# Ricardian Phase 02A

Individual physical import gains.
Strict and weak inequalities.
Explicit assumption audit.
-/

namespace ComparativeAdvantage

/-- T11: Strict physical import gain for country A. -/
theorem strictImportGainA_iff
    (aX aY p : ℝ)
    (haX : 0 < aX)
    (haY : 0 < aY) :
    1 / aY < p / aX ↔ aX / aY < p := by
  rw [div_lt_div_iff₀ haY haX,
      div_lt_iff₀ haY]
  simp only [one_mul]

/-- T12: Strict physical import gain for country B.
Price positivity is derived rather than assumed. -/
theorem strictImportGainB_iff
    (bX bY p : ℝ)
    (hbX : 0 < bX)
    (hbY : 0 < bY) :
    1 / bX < 1 / (bY * p) ↔
      0 < p ∧ p < bX / bY := by
  constructor
  · intro h
    have hp : 0 < p := by
      by_contra hn
      have hnp : p ≤ 0 := le_of_not_gt hn
      have hd : bY * p ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (le_of_lt hbY) hnp
      have hq : 1 / (bY * p) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos
          (by norm_num) hd
      have hr : 0 < 1 / bX := by positivity
      linarith
    refine ⟨hp, ?_⟩
    apply (lt_div_iff₀ hbY).mpr
    have hx :=
      (div_lt_div_iff₀ hbX
        (mul_pos hbY hp)).mp h
    simpa only [one_mul, mul_comm bY p] using hx
  · rintro ⟨hp, h⟩
    apply (div_lt_div_iff₀ hbX
      (mul_pos hbY hp)).mpr
    have hx := (lt_div_iff₀ hbY).mp h
    simpa only [one_mul, mul_comm bY p] using hx

/-- T13: Weak physical import gain for country A. -/
theorem weakImportGainA_iff
    (aX aY p : ℝ)
    (haX : 0 < aX)
    (haY : 0 < aY) :
    1 / aY ≤ p / aX ↔ aX / aY ≤ p := by
  rw [div_le_div_iff₀ haY haX,
      div_le_iff₀ haY]
  simp only [one_mul]

/-- T14: Weak physical import gain for country B.
Price positivity remains necessary. -/
theorem weakImportGainB_iff
    (bX bY p : ℝ)
    (hbX : 0 < bX)
    (hbY : 0 < bY) :
    1 / bX ≤ 1 / (bY * p) ↔
      0 < p ∧ p ≤ bX / bY := by
  constructor
  · intro h
    have hp : 0 < p := by
      by_contra hn
      have hnp : p ≤ 0 := le_of_not_gt hn
      have hd : bY * p ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (le_of_lt hbY) hnp
      have hq : 1 / (bY * p) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos
          (by norm_num) hd
      have hr : 0 < 1 / bX := by positivity
      linarith
    refine ⟨hp, ?_⟩
    apply (le_div_iff₀ hbY).mpr
    have hx :=
      (div_le_div_iff₀ hbX
        (mul_pos hbY hp)).mp h
    simpa only [one_mul, mul_comm bY p] using hx
  · rintro ⟨hp, h⟩
    apply (div_le_div_iff₀ hbX
      (mul_pos hbY hp)).mpr
    have hx := (le_div_iff₀ hbY).mp h
    simpa only [one_mul, mul_comm bY p] using hx

#print axioms strictImportGainA_iff
#print axioms strictImportGainB_iff
#print axioms weakImportGainA_iff
#print axioms weakImportGainB_iff

end ComparativeAdvantage


/-!
# Ricardian Phase 02B

Assumption minimization and counterexamples.
The algebraic domain is distinguished from
the economically admissible domain.
-/

namespace ComparativeAdvantage

/-- T11a: Positivity of aY is not required. -/
theorem strictImportGainA_iff_minimal
    (aX aY p : ℝ)
    (haX : 0 < aX) :
    1 / aY < p / aX ↔ aX / aY < p := by
  rw [lt_div_iff₀ haX]
  rw [div_mul_eq_mul_div, one_mul]

/-- T13a: Weak inequality also needs only aX > 0. -/
theorem weakImportGainA_iff_minimal
    (aX aY p : ℝ)
    (haX : 0 < aX) :
    1 / aY ≤ p / aX ↔ aX / aY ≤ p := by
  rw [le_div_iff₀ haX]
  rw [div_mul_eq_mul_div, one_mul]

section Counterexamples

-- C01: Negative aX invalidates the strict equivalence.
example : ¬ (
    (1 : ℝ) / 1 < 0 / (-1) ↔
    (-1 : ℝ) / 1 < 0) := by
  norm_num

-- C02: Negative aX invalidates the weak equivalence.
example : ¬ (
    (1 : ℝ) / 1 ≤ 0 / (-1) ↔
    (-1 : ℝ) / 1 ≤ 0) := by
  norm_num

-- C03: Strict B gain requires the price-sign condition.
example : ¬ (
    (1 : ℝ) / 1 < 1 / (1 * (-1)) ↔
    (-1 : ℝ) < 1 / 1) := by
  norm_num

-- C04: Weak B gain requires the price-sign condition.
example : ¬ (
    (1 : ℝ) / 1 ≤ 1 / (1 * 0) ↔
    (0 : ℝ) ≤ 1 / 1) := by
  norm_num

-- C05: Strict B gain without bX positivity.
example : ¬ (
    (1 : ℝ) / (-1) < 1 / (1 * 1) ↔
    (0 : ℝ) < 1 ∧ (1 : ℝ) < (-1) / 1) := by
  norm_num

-- C06: Strict B gain without bY positivity.
example : ¬ (
    (1 : ℝ) / 1 < 1 / ((-1) * (-1 / 2)) ↔
    (0 : ℝ) < (-1 / 2) ∧
    (-1 / 2 : ℝ) < 1 / (-1)) := by
  norm_num

-- C07: Weak B gain without bX positivity.
example : ¬ (
    (1 : ℝ) / (-1) ≤ 1 / (1 * 1) ↔
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ (-1) / 1) := by
  norm_num

-- C08: Weak B gain without bY positivity.
example : ¬ (
    (1 : ℝ) / 1 ≤ 1 / ((-1) * (-1 / 2)) ↔
    (0 : ℝ) < (-1 / 2) ∧
    (-1 / 2 : ℝ) ≤ 1 / (-1)) := by
  norm_num

end Counterexamples

section DegenerateCases

-- D01: Zero aY, strict equivalence.
example (p : ℝ) :
    1 / (0 : ℝ) < p / 2 ↔
    (2 : ℝ) / 0 < p := by
  exact strictImportGainA_iff_minimal
    2 0 p (by norm_num)

-- D02: Zero aY, weak equivalence.
example (p : ℝ) :
    1 / (0 : ℝ) ≤ p / 2 ↔
    (2 : ℝ) / 0 ≤ p := by
  exact weakImportGainA_iff_minimal
    2 0 p (by norm_num)

end DegenerateCases

#print axioms strictImportGainA_iff_minimal
#print axioms weakImportGainA_iff_minimal

end ComparativeAdvantage


namespace ComparativeAdvantage

/-- Weak mutual physical import gains. -/
def WeakMutualImportGains
    (e : RicardianEconomy) (p : ℝ) : Prop :=
  1 / e.aY ≤ p / e.aX ∧
  1 / e.bX ≤ 1 / (e.bY * p)

/-- T15: Weak mutual gains characterize the closed
interval of opportunity costs. -/
theorem weakMutualImportGains_iff
    (e : RicardianEconomy) (p : ℝ) :
    WeakMutualImportGains e p ↔
      OpportunityCostAX e ≤ p ∧
      p ≤ OpportunityCostBX e := by
  change
    (1 / e.aY ≤ p / e.aX ∧
      1 / e.bX ≤ 1 / (e.bY * p)) ↔
    (e.aX / e.aY ≤ p ∧
      p ≤ e.bX / e.bY)
  rw [weakImportGainA_iff_minimal
        e.aX e.aY p e.aX_pos,
      weakImportGainB_iff
        e.bX e.bY p e.bX_pos e.bY_pos]
  constructor
  · rintro ⟨hA, _, hB⟩
    exact ⟨hA, hB⟩
  · rintro ⟨hA, hB⟩
    have hp : 0 < p :=
      lt_of_lt_of_le
        (div_pos e.aX_pos e.aY_pos) hA
    exact ⟨hA, hp, hB⟩

/-- T16: Weak comparative advantage is equivalent
to the existence of weak mutual import gains. -/
theorem weakComparativeAdvantage_iff_exists_gains
    (e : RicardianEconomy) :
    OpportunityCostAX e ≤ OpportunityCostBX e ↔
      ∃ p : ℝ, WeakMutualImportGains e p := by
  constructor
  · intro h
    refine ⟨OpportunityCostAX e, ?_⟩
    exact (weakMutualImportGains_iff e _).mpr
      ⟨le_rfl, h⟩
  · rintro ⟨p, hp⟩
    obtain ⟨hA, hB⟩ :=
      (weakMutualImportGains_iff e p).mp hp
    exact le_trans hA hB

/-- T17: Equal opportunity costs admit exactly
one price yielding weak mutual import gains. -/
theorem weakMutualImportGains_iff_eq_of_equalCosts
    (e : RicardianEconomy)
    (hEq : OpportunityCostAX e =
      OpportunityCostBX e)
    (p : ℝ) :
    WeakMutualImportGains e p ↔
      p = OpportunityCostAX e := by
  rw [weakMutualImportGains_iff]
  rw [← hEq]
  constructor
  · rintro ⟨hA, hB⟩
    exact le_antisymm hB hA
  · intro h
    rw [h]
    exact ⟨le_rfl, le_rfl⟩

/-- T18: Reverse comparative advantage rules out
weak mutual gains in the specified trade direction. -/
theorem noWeakMutualImportGains_of_reverseCosts
    (e : RicardianEconomy)
    (h : OpportunityCostBX e <
      OpportunityCostAX e) :
    ¬ ∃ p : ℝ, WeakMutualImportGains e p := by
  intro hex
  have hle :=
    (weakComparativeAdvantage_iff_exists_gains e).mpr hex
  exact (not_le_of_gt h) hle

#print axioms weakMutualImportGains_iff
#print axioms weakComparativeAdvantage_iff_exists_gains
#print axioms weakMutualImportGains_iff_eq_of_equalCosts
#print axioms noWeakMutualImportGains_of_reverseCosts

end ComparativeAdvantage


namespace ComparativeAdvantage

/-- T23: Country A is indifferent at exactly its
opportunity-cost price. -/
theorem importIndifferenceA_iff
    (aX aY p : ℝ)
    (haX : 0 < aX) :
    1 / aY = p / aX ↔ aX / aY = p := by
  rw [eq_div_iff (ne_of_gt haX)]
  rw [div_mul_eq_mul_div, one_mul]

/-- T24: Country B is indifferent at exactly its
opportunity-cost price. -/
theorem importIndifferenceB_iff
    (bX bY p : ℝ)
    (hbX : 0 < bX)
    (hbY : 0 < bY) :
    1 / bX = 1 / (bY * p) ↔
      p = bX / bY := by
  constructor
  · intro h
    have hw : 1 / bX ≤ 1 / (bY * p) :=
      le_of_eq h
    have hp :=
      ((weakImportGainB_iff
        bX bY p hbX hbY).mp hw).1
    have hd : bY * p ≠ 0 :=
      ne_of_gt (mul_pos hbY hp)
    have hx :=
      (div_eq_div_iff
        (ne_of_gt hbX) hd).mp h
    simp only [one_mul] at hx
    apply (eq_div_iff (ne_of_gt hbY)).mpr
    simpa only [mul_comm p bY] using hx
  · intro h
    have hp : 0 < p := by
      rw [h]
      exact div_pos hbX hbY
    apply (div_eq_div_iff
      (ne_of_gt hbX)
      (ne_of_gt (mul_pos hbY hp))).mpr
    simp only [one_mul]
    have hx :=
      (eq_div_iff (ne_of_gt hbY)).mp h
    simpa only [mul_comm p bY] using hx

/-- T19: At the lower endpoint, country A is
indifferent and country B strictly gains. -/
theorem lowerEndpoint_importGains
    (e : RicardianEconomy)
    (h : StrictComparativeAdvantageX e) :
    1 / e.aY = OpportunityCostAX e / e.aX ∧
    1 / e.bX <
      1 / (e.bY * OpportunityCostAX e) := by
  constructor
  · exact (importIndifferenceA_iff
      e.aX e.aY (OpportunityCostAX e)
      e.aX_pos).mpr rfl
  · apply (strictImportGainB_iff
      e.bX e.bY (OpportunityCostAX e)
      e.bX_pos e.bY_pos).mpr
    exact ⟨div_pos e.aX_pos e.aY_pos, h⟩

/-- T20: At the upper endpoint, country A
strictly gains and country B is indifferent. -/
theorem upperEndpoint_importGains
    (e : RicardianEconomy)
    (h : StrictComparativeAdvantageX e) :
    1 / e.aY < OpportunityCostBX e / e.aX ∧
    1 / e.bX =
      1 / (e.bY * OpportunityCostBX e) := by
  constructor
  · exact (strictImportGainA_iff_minimal
      e.aX e.aY (OpportunityCostBX e)
      e.aX_pos).mpr h
  · exact (importIndifferenceB_iff
      e.bX e.bY (OpportunityCostBX e)
      e.bX_pos e.bY_pos).mpr rfl

/-- T21: The strict mutual gain price set is
the open interval of opportunity costs. -/
theorem strictMutualImportGains_priceSet
    (e : RicardianEconomy) :
    {p : ℝ |
      1 / e.aY < p / e.aX ∧
      1 / e.bX < 1 / (e.bY * p)} =
    Set.Ioo (OpportunityCostAX e)
      (OpportunityCostBX e) := by
  ext p
  change
    (1 / e.aY < p / e.aX ∧
      1 / e.bX < 1 / (e.bY * p)) ↔
    (OpportunityCostAX e < p ∧
      p < OpportunityCostBX e)
  exact
    (termsOfTrade_iff_countryLevelGainsFromExchange
      e p).symm

/-- T22: The weak mutual gain price set is
the closed interval of opportunity costs. -/
theorem weakMutualImportGains_priceSet
    (e : RicardianEconomy) :
    {p : ℝ | WeakMutualImportGains e p} =
    Set.Icc (OpportunityCostAX e)
      (OpportunityCostBX e) := by
  ext p
  exact weakMutualImportGains_iff e p

/-- T25: Country A's strict import loss. -/
theorem strictImportLossA_iff
    (aX aY p : ℝ)
    (haX : 0 < aX) :
    p / aX < 1 / aY ↔
      p < aX / aY := by
  rw [← not_le, weakImportGainA_iff_minimal
    aX aY p haX, not_le]

/-- T26: Country B's strict import loss.
Nonpositive prices are included under
Lean's totalized division convention. -/
theorem strictImportLossB_iff
    (bX bY p : ℝ)
    (hbX : 0 < bX)
    (hbY : 0 < bY) :
    1 / (bY * p) < 1 / bX ↔
      p ≤ 0 ∨ bX / bY < p := by
  rw [← not_le,
    weakImportGainB_iff bX bY p hbX hbY,
    not_and_or, not_lt, not_le]

#print axioms lowerEndpoint_importGains
#print axioms upperEndpoint_importGains
#print axioms strictMutualImportGains_priceSet
#print axioms weakMutualImportGains_priceSet
#print axioms importIndifferenceA_iff
#print axioms importIndifferenceB_iff
#print axioms strictImportLossA_iff
#print axioms strictImportLossB_iff

end ComparativeAdvantage
