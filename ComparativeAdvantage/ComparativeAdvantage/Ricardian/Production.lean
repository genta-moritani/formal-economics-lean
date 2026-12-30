import Mathlib
import ComparativeAdvantage.Ricardian.BoundaryConditions

namespace ComparativeAdvantage

/-- The nonnegative output possibility set of a
two-good Ricardian production technology, conditional
on a given labor endowment.

Positivity assumptions are imposed by individual
theorems rather than embedded in the definition. -/
def productionPossibilitySet
    (aX aY L : ℝ) : Set (ℝ × ℝ) :=
  {q |
    0 ≤ q.1 ∧
    0 ≤ q.2 ∧
    aX * q.1 + aY * q.2 ≤ L}

/-- T27: Zero production is feasible whenever
the labor endowment is nonnegative. -/
theorem origin_mem_productionPossibilitySet
    (aX aY L : ℝ)
    (hL : 0 ≤ L) :
    (0, 0) ∈ productionPossibilitySet aX aY L := by
  change
    (0 : ℝ) ≤ 0 ∧
    (0 : ℝ) ≤ 0 ∧
    aX * 0 + aY * 0 ≤ L
  simpa using hL

/-- T28: The production possibility set is nonempty
under a nonnegative labor endowment. -/
theorem productionPossibilitySet_nonempty
    (aX aY L : ℝ)
    (hL : 0 ≤ L) :
    (productionPossibilitySet aX aY L).Nonempty := by
  exact ⟨(0, 0),
    origin_mem_productionPossibilitySet
      aX aY L hL⟩

/-- T29: Full specialization in good X is feasible. -/
theorem specializeX_mem_productionPossibilitySet
    (aX aY L : ℝ)
    (haX : 0 < aX)
    (hL : 0 ≤ L) :
    (L / aX, 0) ∈
      productionPossibilitySet aX aY L := by
  change
    0 ≤ L / aX ∧
    (0 : ℝ) ≤ 0 ∧
    aX * (L / aX) + aY * 0 ≤ L
  refine ⟨div_nonneg hL (le_of_lt haX), le_rfl, ?_⟩
  have hx : aX * (L / aX) = L := by
    field_simp [ne_of_gt haX]
  rw [hx, mul_zero, add_zero]

/-- T30: Full specialization in good Y is feasible. -/
theorem specializeY_mem_productionPossibilitySet
    (aX aY L : ℝ)
    (haY : 0 < aY)
    (hL : 0 ≤ L) :
    (0, L / aY) ∈
      productionPossibilitySet aX aY L := by
  change
    (0 : ℝ) ≤ 0 ∧
    0 ≤ L / aY ∧
    aX * 0 + aY * (L / aY) ≤ L
  refine ⟨le_rfl, div_nonneg hL (le_of_lt haY), ?_⟩
  have hy : aY * (L / aY) = L := by
    field_simp [ne_of_gt haY]
  rw [hy, mul_zero, zero_add]

/-- T31: Feasible production of good X is bounded
above by labor endowment divided by its unit
labor requirement. -/
theorem productionX_le_capacity
    (aX aY L : ℝ)
    (haX : 0 < aX)
    (haY : 0 ≤ aY)
    (q : ℝ × ℝ)
    (hq : q ∈ productionPossibilitySet aX aY L) :
    q.1 ≤ L / aX := by
  change
    0 ≤ q.1 ∧
    0 ≤ q.2 ∧
    aX * q.1 + aY * q.2 ≤ L at hq
  rcases hq with ⟨_, hy, hresource⟩
  have hycost : 0 ≤ aY * q.2 :=
    mul_nonneg haY hy
  apply (le_div_iff₀ haX).mpr
  rw [mul_comm q.1 aX]
  linarith

/-- T32: Feasible production of good Y is bounded
above by labor endowment divided by its unit
labor requirement. -/
theorem productionY_le_capacity
    (aX aY L : ℝ)
    (haX : 0 ≤ aX)
    (haY : 0 < aY)
    (q : ℝ × ℝ)
    (hq : q ∈ productionPossibilitySet aX aY L) :
    q.2 ≤ L / aY := by
  change
    0 ≤ q.1 ∧
    0 ≤ q.2 ∧
    aX * q.1 + aY * q.2 ≤ L at hq
  rcases hq with ⟨hx, _, hresource⟩
  have hxcost : 0 ≤ aX * q.1 :=
    mul_nonneg haX hx
  apply (le_div_iff₀ haY).mpr
  rw [mul_comm q.2 aY]
  linarith

/-- T33: Increasing labor endowment weakly expands
the production possibility set. -/
theorem productionPossibilitySet_mono_labor
    (aX aY L1 L2 : ℝ)
    (hL : L1 ≤ L2) :
    productionPossibilitySet aX aY L1 ⊆
      productionPossibilitySet aX aY L2 := by
  intro q hq
  change
    0 ≤ q.1 ∧
    0 ≤ q.2 ∧
    aX * q.1 + aY * q.2 ≤ L1 at hq
  change
    0 ≤ q.1 ∧
    0 ≤ q.2 ∧
    aX * q.1 + aY * q.2 ≤ L2
  exact ⟨hq.1, hq.2.1, le_trans hq.2.2 hL⟩

/-- T34: With positive unit labor requirements,
zero labor permits only zero production. -/
theorem productionPossibilitySet_zero_labor
    (aX aY : ℝ)
    (haX : 0 < aX)
    (haY : 0 < aY) :
    productionPossibilitySet aX aY 0 =
      ({(0, 0)} : Set (ℝ × ℝ)) := by
  ext q
  constructor
  · intro hq
    have hxUpper :=
      productionX_le_capacity aX aY 0
        haX (le_of_lt haY) q hq
    have hyUpper :=
      productionY_le_capacity aX aY 0
        (le_of_lt haX) haY q hq
    change
      0 ≤ q.1 ∧
      0 ≤ q.2 ∧
      aX * q.1 + aY * q.2 ≤ 0 at hq
    rw [zero_div] at hxUpper hyUpper
    have hx : q.1 = 0 :=
      le_antisymm hxUpper hq.1
    have hy : q.2 = 0 :=
      le_antisymm hyUpper hq.2.1
    apply Set.mem_singleton_iff.mpr
    exact Prod.ext hx hy
  · intro hq
    have heq : q = (0, 0) :=
      Set.mem_singleton_iff.mp hq
    rw [heq]
    exact origin_mem_productionPossibilitySet
      aX aY 0 le_rfl

section RegressionExamples

/-- E20: An interior feasible output bundle. -/
example :
    ((4, 2) : ℝ × ℝ) ∈
      productionPossibilitySet 1 2 10 := by
  norm_num [productionPossibilitySet]

/-- E21: An infeasible output bundle. -/
example :
    ((8, 2) : ℝ × ℝ) ∉
      productionPossibilitySet 1 2 10 := by
  norm_num [productionPossibilitySet]

/-- E22: Negative output is excluded. -/
example :
    ((-1, 0) : ℝ × ℝ) ∉
      productionPossibilitySet 1 2 10 := by
  norm_num [productionPossibilitySet]

/-- E23: Full specialization in X. -/
example :
    ((10, 0) : ℝ × ℝ) ∈
      productionPossibilitySet 1 2 10 := by
  norm_num [productionPossibilitySet]

/-- E24: Full specialization in Y. -/
example :
    ((0, 5) : ℝ × ℝ) ∈
      productionPossibilitySet 1 2 10 := by
  norm_num [productionPossibilitySet]

/-- E25: Zero labor with positive requirements. -/
example :
    productionPossibilitySet 1 2 0 =
      ({(0, 0)} : Set (ℝ × ℝ)) := by
  exact productionPossibilitySet_zero_labor
    1 2 (by norm_num) (by norm_num)

end RegressionExamples

#print axioms origin_mem_productionPossibilitySet
#print axioms productionPossibilitySet_nonempty
#print axioms specializeX_mem_productionPossibilitySet
#print axioms specializeY_mem_productionPossibilitySet
#print axioms productionX_le_capacity
#print axioms productionY_le_capacity
#print axioms productionPossibilitySet_mono_labor
#print axioms productionPossibilitySet_zero_labor

end ComparativeAdvantage


namespace ComparativeAdvantage

/-- T35: Free disposal of nonnegative outputs. -/
theorem productionPossibilitySet_freeDisposal
    (aX aY L : ℝ)
    (haX : 0 ≤ aX)
    (haY : 0 ≤ aY)
    (q r : ℝ × ℝ)
    (hq : q ∈ productionPossibilitySet aX aY L)
    (hrX : 0 ≤ r.1)
    (hrY : 0 ≤ r.2)
    (hX : r.1 ≤ q.1)
    (hY : r.2 ≤ q.2) :
    r ∈ productionPossibilitySet aX aY L := by
  change
    0 ≤ q.1 ∧
    0 ≤ q.2 ∧
    aX * q.1 + aY * q.2 ≤ L at hq
  change
    0 ≤ r.1 ∧
    0 ≤ r.2 ∧
    aX * r.1 + aY * r.2 ≤ L
  refine ⟨hrX, hrY, ?_⟩
  exact le_trans
    (add_le_add
      (mul_le_mul_of_nonneg_left hX haX)
      (mul_le_mul_of_nonneg_left hY haY))
    hq.2.2

/-- T36: Convexity requires no sign assumptions
on technology coefficients or labor endowment. -/
theorem productionPossibilitySet_convex
    (aX aY L : ℝ) :
    Convex ℝ (productionPossibilitySet aX aY L) := by
  intro q hq r hr u v hu hv huv
  change
    0 ≤ q.1 ∧
    0 ≤ q.2 ∧
    aX * q.1 + aY * q.2 ≤ L at hq
  change
    0 ≤ r.1 ∧
    0 ≤ r.2 ∧
    aX * r.1 + aY * r.2 ≤ L at hr
  change
    0 ≤ u * q.1 + v * r.1 ∧
    0 ≤ u * q.2 + v * r.2 ∧
    aX * (u * q.1 + v * r.1) +
      aY * (u * q.2 + v * r.2) ≤ L
  refine ⟨?_, ?_, ?_⟩
  · exact add_nonneg
      (mul_nonneg hu hq.1)
      (mul_nonneg hv hr.1)
  · exact add_nonneg
      (mul_nonneg hu hq.2.1)
      (mul_nonneg hv hr.2.1)
  · calc
      aX * (u * q.1 + v * r.1) +
          aY * (u * q.2 + v * r.2) =
        u * (aX * q.1 + aY * q.2) +
          v * (aX * r.1 + aY * r.2) := by ring
      _ ≤ u * L + v * L :=
        add_le_add
          (mul_le_mul_of_nonneg_left hq.2.2 hu)
          (mul_le_mul_of_nonneg_left hr.2.2 hv)
      _ = L := by
        rw [← add_mul, huv, one_mul]

/-- T37: The output possibility set is closed. -/
theorem productionPossibilitySet_isClosed
    (aX aY L : ℝ) :
    IsClosed (productionPossibilitySet aX aY L) := by
  have hX :
      IsClosed {q : ℝ × ℝ | 0 ≤ q.1} :=
    isClosed_le continuous_const continuous_fst
  have hY :
      IsClosed {q : ℝ × ℝ | 0 ≤ q.2} :=
    isClosed_le continuous_const continuous_snd
  have hCost :
      Continuous
        (fun q : ℝ × ℝ =>
          aX * q.1 + aY * q.2) :=
    (continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd)
  have hL :
      IsClosed
        {q : ℝ × ℝ |
          aX * q.1 + aY * q.2 ≤ L} :=
    isClosed_le hCost continuous_const
  change IsClosed
    ({q : ℝ × ℝ | 0 ≤ q.1} ∩
      ({q : ℝ × ℝ | 0 ≤ q.2} ∩
        {q : ℝ × ℝ |
          aX * q.1 + aY * q.2 ≤ L}))
  exact hX.inter (hY.inter hL)

/-- Auxiliary containment in a compact rectangle.
This is an implementation lemma, not an additional
economic result. -/
private theorem production_subset_capacityRectangle
    (aX aY L : ℝ)
    (haX : 0 < aX)
    (haY : 0 < aY) :
    productionPossibilitySet aX aY L ⊆
      Set.Icc 0 (L / aX) ×ˢ
        Set.Icc 0 (L / aY) := by
  intro q hq
  have hx :=
    productionX_le_capacity aX aY L
      haX (le_of_lt haY) q hq
  have hy :=
    productionY_le_capacity aX aY L
      (le_of_lt haX) haY q hq
  change
    0 ≤ q.1 ∧
    0 ≤ q.2 ∧
    aX * q.1 + aY * q.2 ≤ L at hq
  change
    (0 ≤ q.1 ∧ q.1 ≤ L / aX) ∧
    (0 ≤ q.2 ∧ q.2 ≤ L / aY)
  exact ⟨⟨hq.1, hx⟩, ⟨hq.2.1, hy⟩⟩

/-- T38: Positive unit labor requirements imply
bounded output possibilities. -/
theorem productionPossibilitySet_isBounded
    (aX aY L : ℝ)
    (haX : 0 < aX)
    (haY : 0 < aY) :
    Bornology.IsBounded
      (productionPossibilitySet aX aY L) := by
  have hRect :
      IsCompact
        (Set.Icc (0 : ℝ) (L / aX) ×ˢ
          Set.Icc (0 : ℝ) (L / aY)) :=
    isCompact_Icc.prod isCompact_Icc
  exact hRect.isBounded.subset
    (production_subset_capacityRectangle
      aX aY L haX haY)

/-- T39: The Ricardian output possibility set
is compact under positive labor requirements. -/
theorem productionPossibilitySet_isCompact
    (aX aY L : ℝ)
    (haX : 0 < aX)
    (haY : 0 < aY) :
    IsCompact (productionPossibilitySet aX aY L) := by
  have hRect :
      IsCompact
        (Set.Icc (0 : ℝ) (L / aX) ×ˢ
          Set.Icc (0 : ℝ) (L / aY)) :=
    isCompact_Icc.prod isCompact_Icc
  exact hRect.of_isClosed_subset
    (productionPossibilitySet_isClosed aX aY L)
    (production_subset_capacityRectangle
      aX aY L haX haY)

section RegressionExamples

/-- E26: Free disposal from an interior bundle. -/
example :
    ((2, 1) : ℝ × ℝ) ∈
      productionPossibilitySet 1 2 10 := by
  apply productionPossibilitySet_freeDisposal
    1 2 10 (by norm_num) (by norm_num) (4, 2)
  all_goals norm_num [productionPossibilitySet]

/-- E27: Convexity with a negative coefficient. -/
example :
    Convex ℝ
      (productionPossibilitySet (-1) 2 10) :=
  productionPossibilitySet_convex (-1) 2 10

/-- E28: Closedness with zero coefficients. -/
example :
    IsClosed (productionPossibilitySet 0 0 10) :=
  productionPossibilitySet_isClosed 0 0 10

/-- E29: Compactness at zero labor endowment. -/
example :
    IsCompact (productionPossibilitySet 1 2 0) :=
  productionPossibilitySet_isCompact
    1 2 0 (by norm_num) (by norm_num)

/-- E30: Compactness with a negative endowment,
where the feasible set is empty. -/
example :
    IsCompact (productionPossibilitySet 1 2 (-1)) :=
  productionPossibilitySet_isCompact
    1 2 (-1) (by norm_num) (by norm_num)

/-- E31: Negative labor endowment gives an empty
set when both labor requirements are positive. -/
example :
    productionPossibilitySet 1 2 (-1) = ∅ := by
  ext q
  constructor
  · intro hq
    change
      0 ≤ q.1 ∧
      0 ≤ q.2 ∧
      1 * q.1 + 2 * q.2 ≤ -1 at hq
    rcases hq with ⟨hx, hy, hc⟩
    exfalso
    linarith
  · intro hq
    exact False.elim (Set.notMem_empty q hq)

end RegressionExamples

#print axioms productionPossibilitySet_freeDisposal
#print axioms productionPossibilitySet_convex
#print axioms productionPossibilitySet_isClosed
#print axioms productionPossibilitySet_isBounded
#print axioms productionPossibilitySet_isCompact

end ComparativeAdvantage


namespace ComparativeAdvantage

/-- A feasible output bundle is production-efficient
if no feasible bundle weakly increases both outputs
and strictly increases at least one output. -/
def ProductionEfficient
    (aX aY L : ℝ) (q : ℝ × ℝ) : Prop :=
  q ∈ productionPossibilitySet aX aY L ∧
  ∀ r ∈ productionPossibilitySet aX aY L,
    q.1 ≤ r.1 →
    q.2 ≤ r.2 →
    r = q

/-- T40: Full labor utilization is equivalent
to the affine frontier equation. -/
theorem fullLabor_iff_frontierEquation
    (aX aY L : ℝ)
    (haY : aY ≠ 0)
    (q : ℝ × ℝ) :
    aX * q.1 + aY * q.2 = L ↔
      q.2 = L / aY - (aX / aY) * q.1 := by
  have hform :
      L / aY - (aX / aY) * q.1 =
        (L - aX * q.1) / aY := by
    field_simp [haY]
  rw [hform, eq_div_iff haY]
  constructor <;> intro h <;> linarith

/-- T41: Output changes along the full-employment
frontier satisfy the labor trade-off equation. -/
theorem frontier_outputTradeoff
    (aX aY L : ℝ)
    (q r : ℝ × ℝ)
    (hq : aX * q.1 + aY * q.2 = L)
    (hr : aX * r.1 + aY * r.2 = L) :
    aX * (r.1 - q.1) +
      aY * (r.2 - q.2) = 0 := by
  calc
    aX * (r.1 - q.1) +
        aY * (r.2 - q.2) =
      (aX * r.1 + aY * r.2) -
        (aX * q.1 + aY * q.2) := by ring
    _ = 0 := by rw [hq, hr, sub_self]

/-- T42: The secant slope of the frontier equals
the negative opportunity cost of good X. -/
theorem frontier_secantSlope
    (aX aY L : ℝ)
    (haY : aY ≠ 0)
    (q r : ℝ × ℝ)
    (hq : aX * q.1 + aY * q.2 = L)
    (hr : aX * r.1 + aY * r.2 = L)
    (hx : r.1 ≠ q.1) :
    (r.2 - q.2) / (r.1 - q.1) =
      -(aX / aY) := by
  have ht :=
    frontier_outputTradeoff aX aY L q r hq hr
  have hd : r.1 - q.1 ≠ 0 :=
    sub_ne_zero.mpr hx
  have hy :
      r.2 - q.2 =
        (-(aX * (r.1 - q.1))) / aY := by
    apply (eq_div_iff haY).mpr
    linarith
  rw [hy]
  field_simp [haY, hd]

/-- T43: Under positive labor requirements,
production efficiency is equivalent to feasibility
and full utilization of labor. -/
theorem productionEfficient_iff_fullLabor
    (aX aY L : ℝ)
    (haX : 0 < aX)
    (haY : 0 < aY)
    (q : ℝ × ℝ) :
    ProductionEfficient aX aY L q ↔
      q ∈ productionPossibilitySet aX aY L ∧
      aX * q.1 + aY * q.2 = L := by
  constructor
  · rintro ⟨hq, heff⟩
    refine ⟨hq, ?_⟩
    have hq' :
        0 ≤ q.1 ∧
        0 ≤ q.2 ∧
        aX * q.1 + aY * q.2 ≤ L := hq
    by_contra hn
    have hs :
        aX * q.1 + aY * q.2 < L :=
      lt_of_le_of_ne hq'.2.2 hn
    let d : ℝ :=
      (L - (aX * q.1 + aY * q.2)) / aX
    have hd : 0 < d := by
      dsimp [d]
      exact div_pos (sub_pos.mpr hs) haX
    have hdc :
        aX * d =
          L - (aX * q.1 + aY * q.2) := by
      dsimp [d]
      field_simp [ne_of_gt haX]
    let r : ℝ × ℝ := (q.1 + d, q.2)
    have hr :
        r ∈ productionPossibilitySet aX aY L := by
      change
        0 ≤ q.1 + d ∧
        0 ≤ q.2 ∧
        aX * (q.1 + d) + aY * q.2 ≤ L
      refine ⟨add_nonneg hq'.1 (le_of_lt hd),
        hq'.2.1, ?_⟩
      rw [mul_add]
      linarith
    have hrX : q.1 ≤ r.1 := by
      change q.1 ≤ q.1 + d
      linarith
    have hrY : q.2 ≤ r.2 := by
      change q.2 ≤ q.2
      exact le_rfl
    have heq : r = q :=
      heff r hr hrX hrY
    have hx := congrArg Prod.fst heq
    change q.1 + d = q.1 at hx
    linarith
  · rintro ⟨hq, hfull⟩
    refine ⟨hq, ?_⟩
    intro r hr hx hy
    have hr' :
        0 ≤ r.1 ∧
        0 ≤ r.2 ∧
        aX * r.1 + aY * r.2 ≤ L := hr
    have hxCost :
        aX * q.1 ≤ aX * r.1 :=
      mul_le_mul_of_nonneg_left hx (le_of_lt haX)
    have hyCost :
        aY * q.2 ≤ aY * r.2 :=
      mul_le_mul_of_nonneg_left hy (le_of_lt haY)
    have hxEq : r.1 = q.1 := by
      by_contra hn
      have hs : q.1 < r.1 :=
        lt_of_le_of_ne hx (Ne.symm hn)
      have hc : aX * q.1 < aX * r.1 :=
        mul_lt_mul_of_pos_left hs haX
      linarith [hr'.2.2]
    have hyEq : r.2 = q.2 := by
      by_contra hn
      have hs : q.2 < r.2 :=
        lt_of_le_of_ne hy (Ne.symm hn)
      have hc : aY * q.2 < aY * r.2 :=
        mul_lt_mul_of_pos_left hs haY
      linarith [hr'.2.2]
    exact Prod.ext hxEq hyEq

/-- T44: Comparative advantage in good X is
equivalent to the ordering of the two countries'
frontier secant slopes.

The theorem concerns distinct full-labor points.
Feasibility of the points can be established
separately using the production possibility set. -/
theorem comparativeAdvantage_iff_frontierSlopes
    (e : RicardianEconomy)
    (LA LB : ℝ)
    (qA rA qB rB : ℝ × ℝ)
    (hqA : e.aX * qA.1 + e.aY * qA.2 = LA)
    (hrA : e.aX * rA.1 + e.aY * rA.2 = LA)
    (hqB : e.bX * qB.1 + e.bY * qB.2 = LB)
    (hrB : e.bX * rB.1 + e.bY * rB.2 = LB)
    (hxA : rA.1 ≠ qA.1)
    (hxB : rB.1 ≠ qB.1) :
    StrictComparativeAdvantageX e ↔
      (rB.2 - qB.2) / (rB.1 - qB.1) <
      (rA.2 - qA.2) / (rA.1 - qA.1) := by
  rw [frontier_secantSlope
    e.aX e.aY LA (ne_of_gt e.aY_pos)
    qA rA hqA hrA hxA]
  rw [frontier_secantSlope
    e.bX e.bY LB (ne_of_gt e.bY_pos)
    qB rB hqB hrB hxB]
  change
    e.aX / e.aY < e.bX / e.bY ↔
      -(e.bX / e.bY) < -(e.aX / e.aY)
  constructor <;> intro h <;> linarith

section RegressionExamples

/-- E32: A full-employment point. -/
example :
    (3 : ℝ) = 10 / 2 - (1 / 2) * 4 := by
  norm_num

/-- E33: The slope of a concrete frontier. -/
example :
    ((0 : ℝ) - 5) / (10 - 0) = -(1 / 2) := by
  norm_num

/-- E34: Full specialization is efficient. -/
example :
    ProductionEfficient 1 2 10 (10, 0) := by
  apply (productionEfficient_iff_fullLabor
    1 2 10 (by norm_num) (by norm_num) (10, 0)).mpr
  constructor
  · norm_num [productionPossibilitySet]
  · norm_num

/-- E35: An interior feasible point is inefficient. -/
example :
    ¬ ProductionEfficient 1 2 10 (2, 1) := by
  intro h
  have hh :=
    (productionEfficient_iff_fullLabor
      1 2 10 (by norm_num) (by norm_num) (2, 1)).mp h
  norm_num at hh

/-- E36: Zero labor has an efficient zero bundle. -/
example :
    ProductionEfficient 1 2 0 (0, 0) := by
  apply (productionEfficient_iff_fullLabor
    1 2 0 (by norm_num) (by norm_num) (0, 0)).mpr
  constructor
  · exact origin_mem_productionPossibilitySet
      1 2 0 le_rfl
  · norm_num

/-- E37: With a zero labor requirement, full labor
utilization need not imply production efficiency. -/
example :
    ¬ ProductionEfficient 0 1 1 (0, 1) := by
  intro h
  have hr :
      ((1, 1) : ℝ × ℝ) ∈
        productionPossibilitySet 0 1 1 := by
    norm_num [productionPossibilitySet]
  have heq :=
    h.2 (1, 1) hr (by norm_num) (by norm_num)
  have hx := congrArg Prod.fst heq
  norm_num at hx

end RegressionExamples

#print axioms fullLabor_iff_frontierEquation
#print axioms frontier_outputTradeoff
#print axioms frontier_secantSlope
#print axioms productionEfficient_iff_fullLabor
#print axioms comparativeAdvantage_iff_frontierSlopes

end ComparativeAdvantage
