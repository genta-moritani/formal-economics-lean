import Mathlib
import ComparativeAdvantage.Ricardian.FiniteEconomy

namespace ComparativeAdvantage

/-!
# P08B: International unit labor costs

The country and good index types are arbitrary.
The pairwise results do not require finiteness.

Wages and prices are expressed in a common unit.
No equilibrium existence or market clearing is assumed.
-/

def internationalUnitLaborCost {C G : Type*}
    (a : C → G → ℝ) (w : C → ℝ)
    (i : C) (g : G) : ℝ :=
  w i * a i g

def internationalUnitProfit {C G : Type*}
    (a : C → G → ℝ) (w : C → ℝ)
    (p : G → ℝ) (i : C) (g : G) : ℝ :=
  p g - internationalUnitLaborCost a w i g

def PairwiseStrictComparativeAdvantage {C G : Type*}
    (a : C → G → ℝ)
    (i j : C) (g h : G) : Prop :=
  a i g / a i h < a j g / a j h

def PairwiseStrictCostAdvantage {C G : Type*}
    (a : C → G → ℝ) (w : C → ℝ)
    (i j : C) (g h : G) : Prop :=
  internationalUnitLaborCost a w i g <
      internationalUnitLaborCost a w j g ∧
  internationalUnitLaborCost a w j h <
      internationalUnitLaborCost a w i h

def PairwiseRelativeWageSupport {C G : Type*}
    (a : C → G → ℝ)
    (i j : C) (g h : G) (r : ℝ) : Prop :=
  a j h / a i h < r ∧
  r < a j g / a i g

-- T173
theorem internationalUnitLaborCost_pos {C G : Type*}
    (a : C → G → ℝ) (w : C → ℝ)
    (i : C) (g : G)
    (ha : 0 < a i g) (hw : 0 < w i) :
    0 < internationalUnitLaborCost a w i g := by
  exact mul_pos hw ha

-- T174
theorem internationalUnitProfit_neg_iff {C G : Type*}
    (a : C → G → ℝ) (w : C → ℝ)
    (p : G → ℝ) (i : C) (g : G) :
    internationalUnitProfit a w p i g < 0 ↔
      p g < internationalUnitLaborCost a w i g := by
  unfold internationalUnitProfit
  exact sub_neg

-- T175
theorem internationalCostAdvantage_iff_relativeWageUpper
    {C G : Type*}
    (a : C → G → ℝ) (w : C → ℝ)
    (i j : C) (g : G)
    (ha : 0 < a i g) (hw : 0 < w j) :
    internationalUnitLaborCost a w i g <
      internationalUnitLaborCost a w j g ↔
    w i / w j < a j g / a i g := by
  unfold internationalUnitLaborCost
  rw [lt_div_iff₀ ha]
  rw [div_mul_eq_mul_div]
  rw [div_lt_iff₀ hw]
  rw [mul_comm (a j g) (w j)]

-- T176
theorem internationalCostAdvantage_iff_relativeWageLower
    {C G : Type*}
    (a : C → G → ℝ) (w : C → ℝ)
    (i j : C) (h : G)
    (ha : 0 < a i h) (hw : 0 < w j) :
    internationalUnitLaborCost a w j h <
      internationalUnitLaborCost a w i h ↔
    a j h / a i h < w i / w j := by
  unfold internationalUnitLaborCost
  rw [div_lt_iff₀ ha]
  rw [div_mul_eq_mul_div]
  rw [lt_div_iff₀ hw]
  rw [mul_comm (a j h) (w j)]

-- T177
theorem pairwiseComparativeAdvantage_iff_wageInterval
    {C G : Type*}
    (a : C → G → ℝ)
    (i j : C) (g h : G)
    (hig : 0 < a i g)
    (hih : 0 < a i h)
    (hjh : 0 < a j h) :
    PairwiseStrictComparativeAdvantage a i j g h ↔
      ∃ r : ℝ, PairwiseRelativeWageSupport a i j g h r := by
  unfold PairwiseStrictComparativeAdvantage
  have heq :
      a i g / a i h < a j g / a j h ↔
        a j h / a i h < a j g / a i g := by
    rw [div_lt_div_iff₀ hih hjh]
    rw [div_lt_div_iff₀ hih hig]
    rw [mul_comm (a j h) (a i g)]
  rw [heq]
  constructor
  · intro h
    obtain ⟨r, hl, hu⟩ := exists_between h
    exact ⟨r, hl, hu⟩
  · rintro ⟨r, hl, hu⟩
    exact lt_trans hl hu

-- T178
theorem pairwiseCostAdvantage_iff_relativeWageSupport
    {C G : Type*}
    (a : C → G → ℝ) (w : C → ℝ)
    (i j : C) (g h : G)
    (hig : 0 < a i g)
    (hih : 0 < a i h)
    (hwj : 0 < w j) :
    PairwiseStrictCostAdvantage a w i j g h ↔
      PairwiseRelativeWageSupport a i j g h
        (w i / w j) := by
  unfold PairwiseStrictCostAdvantage
    PairwiseRelativeWageSupport
  rw [internationalCostAdvantage_iff_relativeWageUpper
    a w i j g hig hwj]
  rw [internationalCostAdvantage_iff_relativeWageLower
    a w i j h hih hwj]
  exact and_comm

-- T179
theorem equalOpportunityCosts_no_pairwiseCostAdvantage
    {C G : Type*}
    (a : C → G → ℝ) (w : C → ℝ)
    (i j : C) (g h : G)
    (hig : 0 < a i g)
    (hih : 0 < a i h)
    (hjh : 0 < a j h)
    (hwj : 0 < w j)
    (heq : a i g / a i h = a j g / a j h) :
    ¬ PairwiseStrictCostAdvantage a w i j g h := by
  intro hc
  have hr :=
    (pairwiseCostAdvantage_iff_relativeWageSupport
      a w i j g h hig hih hwj).mp hc
  have hca :=
    (pairwiseComparativeAdvantage_iff_wageInterval
      a i j g h hig hih hjh).mpr
      ⟨w i / w j, hr⟩
  unfold PairwiseStrictComparativeAdvantage at hca
  exact (ne_of_lt hca) heq

-- T180
theorem pairwiseComparativeAdvantage_iff_exists_positiveWages
    {C G : Type*}
    (a : C → G → ℝ)
    (i j : C) (g h : G)
    (hig : 0 < a i g)
    (hih : 0 < a i h)
    (hjh : 0 < a j h) :
    PairwiseStrictComparativeAdvantage a i j g h ↔
      ∃ w : C → ℝ,
        (∀ k, 0 < w k) ∧
        PairwiseStrictCostAdvantage a w i j g h := by
  classical
  constructor
  · intro hc
    have hij : i ≠ j := by
      intro heq
      subst j
      exact (lt_irrefl _) hc
    obtain ⟨r, hr⟩ :=
      (pairwiseComparativeAdvantage_iff_wageInterval
        a i j g h hig hih hjh).mp hc
    have hrpos : 0 < r :=
      lt_trans (div_pos hjh hih) hr.1
    let w : C → ℝ :=
      fun k => if k = i then r else 1
    have hwi : w i = r := by
      simp [w]
    have hwj : w j = 1 := by
      simp [w, Ne.symm hij]
    have hwpos : ∀ k, 0 < w k := by
      intro k
      by_cases hk : k = i
      · simp [w, hk, hrpos]
      · simp [w, hk]
    refine ⟨w, hwpos, ?_⟩
    apply
      (pairwiseCostAdvantage_iff_relativeWageSupport
        a w i j g h hig hih (hwpos j)).mpr
    rw [hwi, hwj, div_one]
    exact hr
  · rintro ⟨w, hwpos, hc⟩
    have hr :=
      (pairwiseCostAdvantage_iff_relativeWageSupport
        a w i j g h hig hih (hwpos j)).mp hc
    exact
      (pairwiseComparativeAdvantage_iff_wageInterval
        a i j g h hig hih hjh).mpr
        ⟨w i / w j, hr⟩

/-! Regression examples E160-E167. -/

private def phase08BCoefficients
    (i g : Fin 3) : ℝ :=
  if i.val = 0 then
    if g.val = 0 then 1
    else if g.val = 1 then 2 else 4
  else if i.val = 1 then
    if g.val = 0 then 6
    else if g.val = 1 then 3 else 2
  else
    if g.val = 0 then 4
    else if g.val = 1 then 4 else 1

private def phase08BWages (i : Fin 3) : ℝ :=
  if i.val = 0 then 2 else 1

-- E160
example :
    internationalUnitLaborCost
      phase08BCoefficients phase08BWages 0 0 = 2 := by
  norm_num [internationalUnitLaborCost,
    phase08BCoefficients, phase08BWages]

-- E161
example :
    internationalUnitLaborCost
      phase08BCoefficients phase08BWages 1 0 = 6 := by
  norm_num [internationalUnitLaborCost,
    phase08BCoefficients, phase08BWages]

-- E162
example :
    internationalUnitProfit
      phase08BCoefficients phase08BWages
      (fun _ => 3) 1 0 = -3 := by
  norm_num [internationalUnitProfit,
    internationalUnitLaborCost,
    phase08BCoefficients, phase08BWages]

-- E163
example :
    PairwiseStrictComparativeAdvantage
      phase08BCoefficients 0 1 0 1 := by
  norm_num [PairwiseStrictComparativeAdvantage,
    phase08BCoefficients]

-- E164
example :
    PairwiseRelativeWageSupport
      phase08BCoefficients 0 1 0 1 2 := by
  norm_num [PairwiseRelativeWageSupport,
    phase08BCoefficients]

-- E165
example :
    PairwiseStrictCostAdvantage
      phase08BCoefficients phase08BWages 0 1 0 1 := by
  norm_num [PairwiseStrictCostAdvantage,
    internationalUnitLaborCost,
    phase08BCoefficients, phase08BWages]

-- E166
example :
    ¬ PairwiseRelativeWageSupport
      phase08BCoefficients 0 1 0 1 (3 / 2) := by
  norm_num [PairwiseRelativeWageSupport,
    phase08BCoefficients]

-- E167
example :
    PairwiseStrictCostAdvantage
      phase08BCoefficients phase08BWages 0 2 0 2 := by
  norm_num [PairwiseStrictCostAdvantage,
    internationalUnitLaborCost,
    phase08BCoefficients, phase08BWages]

end ComparativeAdvantage

#print axioms ComparativeAdvantage.internationalUnitLaborCost_pos
#print axioms ComparativeAdvantage.internationalUnitProfit_neg_iff
#print axioms ComparativeAdvantage.internationalCostAdvantage_iff_relativeWageUpper
#print axioms ComparativeAdvantage.internationalCostAdvantage_iff_relativeWageLower
#print axioms ComparativeAdvantage.pairwiseComparativeAdvantage_iff_wageInterval
#print axioms ComparativeAdvantage.pairwiseCostAdvantage_iff_relativeWageSupport
#print axioms ComparativeAdvantage.equalOpportunityCosts_no_pairwiseCostAdvantage
#print axioms ComparativeAdvantage.pairwiseComparativeAdvantage_iff_exists_positiveWages
