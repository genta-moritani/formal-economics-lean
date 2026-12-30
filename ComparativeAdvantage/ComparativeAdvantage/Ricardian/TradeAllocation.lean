import Mathlib
import ComparativeAdvantage.Ricardian.Production

namespace ComparativeAdvantage

/-- Consumption obtained from domestic production
and a signed net-import vector.

Positive components represent imports and
negative components represent exports. -/
def postTradeConsumption
    (q t : ℝ × ℝ) : ℝ × ℝ :=
  q + t

/-- Bilateral trade is balanced in physical units
when the two net-import vectors sum to zero.

This condition does not impose value balance
at any particular price vector. -/
def BilateralTradeBalanced
    (tA tB : ℝ × ℝ) : Prop :=
  tA + tB = 0

/-- T45: Componentwise consumption accounting. -/
theorem postTradeConsumption_components
    (q t : ℝ × ℝ) :
    (postTradeConsumption q t).1 = q.1 + t.1 ∧
    (postTradeConsumption q t).2 = q.2 + t.2 := by
  exact ⟨rfl, rfl⟩

/-- T46: Net imports are recovered from
consumption and production. -/
theorem netImports_recovered
    (q t : ℝ × ℝ) :
    postTradeConsumption q t - q = t := by
  unfold postTradeConsumption
  abel

/-- T47: Without trade, consumption equals
domestic production. -/
theorem postTradeConsumption_zero_trade
    (q : ℝ × ℝ) :
    postTradeConsumption q 0 = q := by
  simp [postTradeConsumption]

/-- T48: Bilateral physical balance is equivalent
to opposite net-import vectors. -/
theorem bilateralTradeBalanced_iff_neg
    (tA tB : ℝ × ℝ) :
    BilateralTradeBalanced tA tB ↔
      tB = -tA := by
  unfold BilateralTradeBalanced
  constructor
  · intro h
    calc
      tB = (tA + tB) - tA := by abel
      _ = -tA := by rw [h, zero_sub]
  · intro h
    rw [h, add_neg_cancel]

/-- T49: Balanced bilateral trade conserves
aggregate physical output. -/
theorem aggregateConsumption_eq_production
    (qA qB tA tB : ℝ × ℝ)
    (h : BilateralTradeBalanced tA tB) :
    postTradeConsumption qA tA +
      postTradeConsumption qB tB =
      qA + qB := by
  unfold BilateralTradeBalanced at h
  unfold postTradeConsumption
  calc
    (qA + tA) + (qB + tB) =
      (qA + qB) + (tA + tB) := by abel
    _ = qA + qB := by rw [h, add_zero]

/-- T50: Aggregate physical conservation implies
balanced bilateral trade. -/
theorem bilateralTradeBalanced_of_conservation
    (qA qB tA tB : ℝ × ℝ)
    (h :
      postTradeConsumption qA tA +
        postTradeConsumption qB tB =
        qA + qB) :
    BilateralTradeBalanced tA tB := by
  unfold BilateralTradeBalanced
  unfold postTradeConsumption at h
  calc
    tA + tB =
      ((qA + tA) + (qB + tB)) -
        (qA + qB) := by abel
    _ = 0 := by rw [h, sub_self]

/-- T51: Physical conservation is equivalent
to bilateral trade balance. -/
theorem bilateralTradeBalanced_iff_conservation
    (qA qB tA tB : ℝ × ℝ) :
    BilateralTradeBalanced tA tB ↔
      postTradeConsumption qA tA +
        postTradeConsumption qB tB =
        qA + qB := by
  exact ⟨
    aggregateConsumption_eq_production
      qA qB tA tB,
    bilateralTradeBalanced_of_conservation
      qA qB tA tB⟩

/-- T52: Each good is conserved separately
under balanced bilateral trade. -/
theorem individualGoods_conserved
    (qA qB tA tB : ℝ × ℝ)
    (h : BilateralTradeBalanced tA tB) :
    (postTradeConsumption qA tA).1 +
      (postTradeConsumption qB tB).1 =
        qA.1 + qB.1 ∧
    (postTradeConsumption qA tA).2 +
      (postTradeConsumption qB tB).2 =
        qA.2 + qB.2 := by
  have heq :=
    aggregateConsumption_eq_production
      qA qB tA tB h
  exact ⟨congrArg Prod.fst heq,
    congrArg Prod.snd heq⟩

section RegressionExamples

/-- E38: Consumption following an export
of X and an import of Y. -/
example :
    postTradeConsumption (10, 0) (-2, 3) =
      (8, 3) := by
  apply Prod.ext <;>
    norm_num [postTradeConsumption]

/-- E39: The counterpart's consumption. -/
example :
    postTradeConsumption (0, 10) (2, -3) =
      (2, 7) := by
  apply Prod.ext <;>
    norm_num [postTradeConsumption]

/-- E40: The two trade vectors balance. -/
example :
    BilateralTradeBalanced (-2, 3) (2, -3) := by
  unfold BilateralTradeBalanced
  apply Prod.ext <;> norm_num

/-- E41: Aggregate consumption equals
aggregate production. -/
example :
    postTradeConsumption (10, 0) (-2, 3) +
      postTradeConsumption (0, 10) (2, -3) =
      ((10, 0) : ℝ × ℝ) + (0, 10) := by
  apply aggregateConsumption_eq_production
  unfold BilateralTradeBalanced
  apply Prod.ext <;> norm_num

/-- E42: An unmatched trade flow violates
bilateral physical balance. -/
example :
    ¬ BilateralTradeBalanced (-2, 3) (2, -2) := by
  intro h
  have hy := congrArg Prod.snd h
  change (3 : ℝ) + (-2) = 0 at hy
  norm_num at hy

/-- E43: Physical balance alone does not
guarantee nonnegative consumption. -/
example :
    BilateralTradeBalanced (-12, 3) (12, -3) ∧
      (postTradeConsumption (10, 0) (-12, 3)).1 < 0 := by
  constructor
  · unfold BilateralTradeBalanced
    apply Prod.ext <;> norm_num
  · norm_num [postTradeConsumption]

end RegressionExamples

#print axioms postTradeConsumption_components
#print axioms netImports_recovered
#print axioms postTradeConsumption_zero_trade
#print axioms bilateralTradeBalanced_iff_neg
#print axioms aggregateConsumption_eq_production
#print axioms bilateralTradeBalanced_of_conservation
#print axioms bilateralTradeBalanced_iff_conservation
#print axioms individualGoods_conserved

end ComparativeAdvantage


namespace ComparativeAdvantage

/-- Componentwise nonnegativity of a two-good
physical consumption bundle. -/
def NonnegativeBundle (c : ℝ × ℝ) : Prop :=
  0 ≤ c.1 ∧ 0 ≤ c.2

/-- Feasibility of a bilateral trade allocation.

Production must satisfy domestic labor constraints.
Consumption must be nonnegative.
Net imports must cancel in physical units.

No utility, prices, income, or value-balance
condition is imposed. -/
def FeasibleTradeAllocation
    (e : RicardianEconomy)
    (LA LB : ℝ)
    (qA qB tA tB : ℝ × ℝ) : Prop :=
  qA ∈ productionPossibilitySet e.aX e.aY LA ∧
  qB ∈ productionPossibilitySet e.bX e.bY LB ∧
  NonnegativeBundle (postTradeConsumption qA tA) ∧
  NonnegativeBundle (postTradeConsumption qB tB) ∧
  BilateralTradeBalanced tA tB

/-- T53: Feasible domestic production can always
be consumed domestically without trade. -/
theorem autarky_feasibleTradeAllocation
    (e : RicardianEconomy)
    (LA LB : ℝ)
    (qA qB : ℝ × ℝ)
    (hA : qA ∈
      productionPossibilitySet e.aX e.aY LA)
    (hB : qB ∈
      productionPossibilitySet e.bX e.bY LB) :
    FeasibleTradeAllocation e LA LB qA qB 0 0 := by
  have hAn : NonnegativeBundle qA :=
    ⟨hA.1, hA.2.1⟩
  have hBn : NonnegativeBundle qB :=
    ⟨hB.1, hB.2.1⟩
  refine ⟨hA, hB, ?_, ?_, ?_⟩
  · simpa only [postTradeConsumption_zero_trade]
      using hAn
  · simpa only [postTradeConsumption_zero_trade]
      using hBn
  · simp [BilateralTradeBalanced]

/-- T54: Nonnegative labor endowments guarantee
the existence of a feasible trade allocation. -/
theorem exists_feasibleTradeAllocation
    (e : RicardianEconomy)
    (LA LB : ℝ)
    (hLA : 0 ≤ LA)
    (hLB : 0 ≤ LB) :
    ∃ qA qB tA tB : ℝ × ℝ,
      FeasibleTradeAllocation e LA LB qA qB tA tB := by
  refine ⟨0, 0, 0, 0, ?_⟩
  apply autarky_feasibleTradeAllocation
  · exact origin_mem_productionPossibilitySet
      e.aX e.aY LA hLA
  · exact origin_mem_productionPossibilitySet
      e.bX e.bY LB hLB

/-- T55: Every feasible trade allocation conserves
aggregate physical output. -/
theorem feasibleTradeAllocation_conservation
    (e : RicardianEconomy)
    (LA LB : ℝ)
    (qA qB tA tB : ℝ × ℝ)
    (h : FeasibleTradeAllocation
      e LA LB qA qB tA tB) :
    postTradeConsumption qA tA +
      postTradeConsumption qB tB = qA + qB := by
  exact aggregateConsumption_eq_production
    qA qB tA tB h.2.2.2.2

/-- T56: Neither country's consumption can exceed
aggregate production in either good. -/
theorem feasibleTradeAllocation_consumptionBounds
    (e : RicardianEconomy)
    (LA LB : ℝ)
    (qA qB tA tB : ℝ × ℝ)
    (h : FeasibleTradeAllocation
      e LA LB qA qB tA tB) :
    (postTradeConsumption qA tA).1 ≤ qA.1 + qB.1 ∧
    (postTradeConsumption qA tA).2 ≤ qA.2 + qB.2 ∧
    (postTradeConsumption qB tB).1 ≤ qA.1 + qB.1 ∧
    (postTradeConsumption qB tB).2 ≤ qA.2 + qB.2 := by
  obtain ⟨hx, hy⟩ :=
    individualGoods_conserved
      qA qB tA tB h.2.2.2.2
  have hA := h.2.2.1
  have hB := h.2.2.2.1
  change
    0 ≤ (postTradeConsumption qA tA).1 ∧
    0 ≤ (postTradeConsumption qA tA).2 at hA
  change
    0 ≤ (postTradeConsumption qB tB).1 ∧
    0 ≤ (postTradeConsumption qB tB).2 at hB
  exact ⟨by linarith [hB.1],
    by linarith [hB.2],
    by linarith [hA.1],
    by linarith [hA.2]⟩

/-- T57: Nonnegative consumption imposes lower
bounds on signed net imports. -/
theorem netImports_lowerBounds
    (q t : ℝ × ℝ)
    (h : NonnegativeBundle
      (postTradeConsumption q t)) :
    -q.1 ≤ t.1 ∧ -q.2 ≤ t.2 := by
  change
    0 ≤ q.1 + t.1 ∧
    0 ≤ q.2 + t.2 at h
  exact ⟨by linarith [h.1],
    by linarith [h.2]⟩

/-- T58: The counterpart's nonnegative consumption
imposes upper bounds on domestic net imports. -/
theorem netImports_upperBounds
    (qB tA tB : ℝ × ℝ)
    (hb : BilateralTradeBalanced tA tB)
    (hc : NonnegativeBundle
      (postTradeConsumption qB tB)) :
    tA.1 ≤ qB.1 ∧ tA.2 ≤ qB.2 := by
  have ht :=
    (bilateralTradeBalanced_iff_neg tA tB).mp hb
  rw [ht] at hc
  change
    0 ≤ qB.1 + -tA.1 ∧
    0 ≤ qB.2 + -tA.2 at hc
  exact ⟨by linarith [hc.1],
    by linarith [hc.2]⟩

/-- T59: Conditional on domestic production
feasibility, bilateral allocation feasibility
is exactly the componentwise net-import interval.

The counterpart's net imports are fixed at -t. -/
theorem feasibleTradeAllocation_iff_tradeBounds
    (e : RicardianEconomy)
    (LA LB : ℝ)
    (qA qB t : ℝ × ℝ)
    (hA : qA ∈
      productionPossibilitySet e.aX e.aY LA)
    (hB : qB ∈
      productionPossibilitySet e.bX e.bY LB) :
    FeasibleTradeAllocation e LA LB qA qB t (-t) ↔
      (-qA.1 ≤ t.1 ∧ t.1 ≤ qB.1) ∧
      (-qA.2 ≤ t.2 ∧ t.2 ≤ qB.2) := by
  constructor
  · intro h
    obtain ⟨hlX, hlY⟩ :=
      netImports_lowerBounds qA t h.2.2.1
    obtain ⟨huX, huY⟩ :=
      netImports_upperBounds qB t (-t)
        h.2.2.2.2 h.2.2.2.1
    exact ⟨⟨hlX, huX⟩, ⟨hlY, huY⟩⟩
  · rintro ⟨⟨hlX, huX⟩, ⟨hlY, huY⟩⟩
    refine ⟨hA, hB, ?_, ?_, ?_⟩
    · change
        0 ≤ qA.1 + t.1 ∧
        0 ≤ qA.2 + t.2
      exact ⟨by linarith, by linarith⟩
    · change
        0 ≤ qB.1 + -t.1 ∧
        0 ≤ qB.2 + -t.2
      exact ⟨by linarith, by linarith⟩
    · simp [BilateralTradeBalanced]

/-- T60: Any nonnegative consumption allocation
that conserves aggregate production can be
implemented by bilateral net imports.

Domestic production is held fixed. -/
theorem consumptionAllocation_iff_implementable
    (e : RicardianEconomy)
    (LA LB : ℝ)
    (qA qB cA cB : ℝ × ℝ)
    (hA : qA ∈
      productionPossibilitySet e.aX e.aY LA)
    (hB : qB ∈
      productionPossibilitySet e.bX e.bY LB) :
    (NonnegativeBundle cA ∧
      NonnegativeBundle cB ∧
      cA + cB = qA + qB) ↔
    ∃ tA tB : ℝ × ℝ,
      FeasibleTradeAllocation e LA LB qA qB tA tB ∧
      postTradeConsumption qA tA = cA ∧
      postTradeConsumption qB tB = cB := by
  constructor
  · rintro ⟨hcA, hcB, hsum⟩
    let tA := cA - qA
    let tB := cB - qB
    have heA :
        postTradeConsumption qA tA = cA := by
      dsimp [postTradeConsumption, tA]
      abel
    have heB :
        postTradeConsumption qB tB = cB := by
      dsimp [postTradeConsumption, tB]
      abel
    have hb : BilateralTradeBalanced tA tB := by
      apply bilateralTradeBalanced_of_conservation
        qA qB tA tB
      rw [heA, heB]
      exact hsum
    refine ⟨tA, tB, ?_, heA, heB⟩
    refine ⟨hA, hB, ?_, ?_, hb⟩
    · rw [heA]
      exact hcA
    · rw [heB]
      exact hcB
  · rintro ⟨tA, tB, hf, heA, heB⟩
    have hcA := hf.2.2.1
    have hcB := hf.2.2.2.1
    have hs :=
      feasibleTradeAllocation_conservation
        e LA LB qA qB tA tB hf
    rw [heA] at hcA
    rw [heB] at hcB
    rw [heA, heB] at hs
    exact ⟨hcA, hcB, hs⟩

section RegressionExamples

def phase04Economy : RicardianEconomy where
  aX := 1
  aY := 2
  bX := 6
  bY := 3
  aX_pos := by norm_num
  aY_pos := by norm_num
  bX_pos := by norm_num
  bY_pos := by norm_num

/-- E44: Feasible autarky. -/
example :
    FeasibleTradeAllocation phase04Economy
      10 30 (10, 0) (0, 10) 0 0 := by
  apply autarky_feasibleTradeAllocation
  all_goals
    norm_num [phase04Economy, productionPossibilitySet]

/-- E45: Feasible nonzero bilateral trade. -/
example :
    FeasibleTradeAllocation phase04Economy
      10 30 (10, 0) (0, 10) (-2, 3) (2, -3) := by
  norm_num [FeasibleTradeAllocation, phase04Economy,
    productionPossibilitySet, NonnegativeBundle,
    postTradeConsumption, BilateralTradeBalanced,
    Prod.ext_iff]

/-- E46: A balanced but excessive export is
not a feasible allocation. -/
example :
    ¬ FeasibleTradeAllocation phase04Economy
      10 30 (10, 0) (0, 10) (-12, 3) (12, -3) := by
  intro h
  have hx := h.2.2.1.1
  change (0 : ℝ) ≤ 10 + (-12) at hx
  norm_num at hx

/-- E47: The entire production of both countries
may be exchanged at the physical boundary. -/
example :
    FeasibleTradeAllocation phase04Economy
      10 30 (10, 0) (0, 10) (-10, 10) (10, -10) := by
  norm_num [FeasibleTradeAllocation, phase04Economy,
    productionPossibilitySet, NonnegativeBundle,
    postTradeConsumption, BilateralTradeBalanced,
    Prod.ext_iff]

/-- E48: Zero endowments allow a feasible
zero allocation. -/
example :
    ∃ qA qB tA tB : ℝ × ℝ,
      FeasibleTradeAllocation phase04Economy
        0 0 qA qB tA tB :=
  exists_feasibleTradeAllocation
    phase04Economy 0 0 le_rfl le_rfl

/-- E49: A concrete consumption allocation can
be implemented by physical trade. -/
example :
    ∃ tA tB : ℝ × ℝ,
      FeasibleTradeAllocation phase04Economy
        10 30 (10, 0) (0, 10) tA tB ∧
      postTradeConsumption (10, 0) tA = (8, 3) ∧
      postTradeConsumption (0, 10) tB = (2, 7) := by
  refine ⟨(-2, 3), (2, -3), ?_, ?_, ?_⟩
  · norm_num [FeasibleTradeAllocation, phase04Economy,
      productionPossibilitySet, NonnegativeBundle,
      postTradeConsumption, BilateralTradeBalanced,
      Prod.ext_iff]
  · apply Prod.ext <;> norm_num [postTradeConsumption]
  · apply Prod.ext <;> norm_num [postTradeConsumption]

end RegressionExamples

#print axioms autarky_feasibleTradeAllocation
#print axioms exists_feasibleTradeAllocation
#print axioms feasibleTradeAllocation_conservation
#print axioms feasibleTradeAllocation_consumptionBounds
#print axioms netImports_lowerBounds
#print axioms netImports_upperBounds
#print axioms feasibleTradeAllocation_iff_tradeBounds
#print axioms consumptionAllocation_iff_implementable

end ComparativeAdvantage


namespace ComparativeAdvantage

/-- A country's complete specialization in X. -/
noncomputable def specializedProductionA
    (e : RicardianEconomy) (LA : ℝ) : ℝ × ℝ :=
  (LA / e.aX, 0)

/-- B country's complete specialization in Y. -/
noncomputable def specializedProductionB
    (e : RicardianEconomy) (LB : ℝ) : ℝ × ℝ :=
  (0, LB / e.bY)

/-- A constructive interior trade quantity.

The quantity is half the smaller of the two
export capacities, expressed in units of X. -/
noncomputable def interiorTradeQuantity
    (e : RicardianEconomy)
    (LA LB p : ℝ) : ℝ :=
  min (LA / e.aX) ((LB / e.bY) / p) / 2

/-- A exports s units of X and imports p*s of Y. -/
def ricardianTradeVector
    (p s : ℝ) : ℝ × ℝ :=
  (-s, p * s)

/-- T61: Complete specialization satisfies
both domestic production constraints. -/
theorem specializedProduction_feasible
    (e : RicardianEconomy)
    (LA LB : ℝ)
    (hLA : 0 ≤ LA)
    (hLB : 0 ≤ LB) :
    specializedProductionA e LA ∈
      productionPossibilitySet e.aX e.aY LA ∧
    specializedProductionB e LB ∈
      productionPossibilitySet e.bX e.bY LB := by
  exact ⟨
    specializeX_mem_productionPossibilitySet
      e.aX e.aY LA e.aX_pos hLA,
    specializeY_mem_productionPossibilitySet
      e.bX e.bY LB e.bY_pos hLB⟩

/-- T62: The constructed trade quantity is
strictly positive under positive endowments
and a positive relative price. -/
theorem interiorTradeQuantity_pos
    (e : RicardianEconomy)
    (LA LB p : ℝ)
    (hLA : 0 < LA)
    (hLB : 0 < LB)
    (hp : 0 < p) :
    0 < interiorTradeQuantity e LA LB p := by
  unfold interiorTradeQuantity
  apply div_pos
  · exact lt_min
      (div_pos hLA e.aX_pos)
      (div_pos (div_pos hLB e.bY_pos) hp)
  · norm_num

/-- T63: A exports strictly less than its
complete-specialization output. -/
theorem interiorTradeQuantity_lt_A_capacity
    (e : RicardianEconomy)
    (LA LB p : ℝ)
    (hLA : 0 < LA) :
    interiorTradeQuantity e LA LB p <
      LA / e.aX := by
  unfold interiorTradeQuantity
  have hA : 0 < LA / e.aX :=
    div_pos hLA e.aX_pos
  have hm :
      min (LA / e.aX) ((LB / e.bY) / p) ≤
        LA / e.aX :=
    min_le_left _ _
  linarith

/-- T64: B exports strictly less than its
complete-specialization output. -/
theorem interiorTradeQuantity_lt_B_capacity
    (e : RicardianEconomy)
    (LA LB p : ℝ)
    (hLB : 0 < LB)
    (hp : 0 < p) :
    p * interiorTradeQuantity e LA LB p <
      LB / e.bY := by
  have hB : 0 < (LB / e.bY) / p :=
    div_pos (div_pos hLB e.bY_pos) hp
  have hm :
      min (LA / e.aX) ((LB / e.bY) / p) ≤
        (LB / e.bY) / p :=
    min_le_right _ _
  have hs :
      interiorTradeQuantity e LA LB p <
        (LB / e.bY) / p := by
    unfold interiorTradeQuantity
    linarith
  have hh := (lt_div_iff₀ hp).mp hs
  simpa only [mul_comm p] using hh

/-- T65: Any nonnegative trade quantity within
both export capacities gives a feasible allocation. -/
theorem specializedTrade_feasible
    (e : RicardianEconomy)
    (LA LB p s : ℝ)
    (hLA : 0 ≤ LA)
    (hLB : 0 ≤ LB)
    (hp : 0 ≤ p)
    (hs : 0 ≤ s)
    (hA : s ≤ LA / e.aX)
    (hB : p * s ≤ LB / e.bY) :
    FeasibleTradeAllocation e LA LB
      (specializedProductionA e LA)
      (specializedProductionB e LB)
      (ricardianTradeVector p s)
      (-ricardianTradeVector p s) := by
  obtain ⟨hqA, hqB⟩ :=
    specializedProduction_feasible
      e LA LB hLA hLB
  apply (feasibleTradeAllocation_iff_tradeBounds
    e LA LB
    (specializedProductionA e LA)
    (specializedProductionB e LB)
    (ricardianTradeVector p s)
    hqA hqB).mpr
  change
    (-(LA / e.aX) ≤ -s ∧ -s ≤ 0) ∧
    (-(0 : ℝ) ≤ p * s ∧ p * s ≤ LB / e.bY)
  exact ⟨
    ⟨by linarith, by linarith⟩,
    ⟨by simpa using mul_nonneg hp hs, hB⟩⟩

/-- T66: Strictly interior positive trade gives
strictly positive consumption of both goods
in both countries. -/
theorem specializedTrade_positiveConsumption
    (e : RicardianEconomy)
    (LA LB p s : ℝ)
    (hp : 0 < p)
    (hs : 0 < s)
    (hA : s < LA / e.aX)
    (hB : p * s < LB / e.bY) :
    0 < (postTradeConsumption
      (specializedProductionA e LA)
      (ricardianTradeVector p s)).1 ∧
    0 < (postTradeConsumption
      (specializedProductionA e LA)
      (ricardianTradeVector p s)).2 ∧
    0 < (postTradeConsumption
      (specializedProductionB e LB)
      (-ricardianTradeVector p s)).1 ∧
    0 < (postTradeConsumption
      (specializedProductionB e LB)
      (-ricardianTradeVector p s)).2 := by
  change
    0 < LA / e.aX + -s ∧
    0 < (0 : ℝ) + p * s ∧
    0 < (0 : ℝ) + -(-s) ∧
    0 < LB / e.bY + -(p * s)
  have hps : 0 < p * s := mul_pos hp hs
  exact ⟨by linarith, by linarith,
    by linarith, by linarith⟩

/-- T67: The trade vector has zero value when
X has relative price p and Y is the numeraire.

This is a price-accounting identity, not an
equilibrium price determination result. -/
theorem ricardianTradeVector_valueBalanced
    (p s : ℝ) :
    p * (ricardianTradeVector p s).1 +
      (ricardianTradeVector p s).2 = 0 := by
  change p * (-s) + p * s = 0
  ring

/-- T68: Strict comparative advantage and
positive labor endowments imply the existence
of a feasible, strictly interior, value-balanced
trade allocation at mutually beneficial terms.

The gain inequalities compare physical import
returns per unit of labor with domestic production. -/
theorem comparativeAdvantage_exists_specializedTrade
    (e : RicardianEconomy)
    (LA LB : ℝ)
    (hLA : 0 < LA)
    (hLB : 0 < LB)
    (hCA : StrictComparativeAdvantageX e) :
    ∃ p s : ℝ,
      0 < p ∧
      0 < s ∧
      MutuallyBeneficialTermsOfTrade e p ∧
      FeasibleTradeAllocation e LA LB
        (specializedProductionA e LA)
        (specializedProductionB e LB)
        (ricardianTradeVector p s)
        (-ricardianTradeVector p s) ∧
      0 < (postTradeConsumption
        (specializedProductionA e LA)
        (ricardianTradeVector p s)).1 ∧
      0 < (postTradeConsumption
        (specializedProductionA e LA)
        (ricardianTradeVector p s)).2 ∧
      0 < (postTradeConsumption
        (specializedProductionB e LB)
        (-ricardianTradeVector p s)).1 ∧
      0 < (postTradeConsumption
        (specializedProductionB e LB)
        (-ricardianTradeVector p s)).2 ∧
      p * (ricardianTradeVector p s).1 +
        (ricardianTradeVector p s).2 = 0 ∧
      1 / e.aY < p / e.aX ∧
      1 / e.bX < 1 / (e.bY * p) := by
  obtain ⟨p, ht⟩ :=
    (comparativeAdvantage_iff_exists_termsOfTrade
      e).mp hCA
  have hl : e.aX / e.aY < p := ht.1
  have hp : 0 < p :=
    lt_trans (div_pos e.aX_pos e.aY_pos) hl
  let s := interiorTradeQuantity e LA LB p
  have hs : 0 < s :=
    interiorTradeQuantity_pos
      e LA LB p hLA hLB hp
  have hA : s < LA / e.aX :=
    interiorTradeQuantity_lt_A_capacity
      e LA LB p hLA
  have hB : p * s < LB / e.bY :=
    interiorTradeQuantity_lt_B_capacity
      e LA LB p hLB hp
  have hf :=
    specializedTrade_feasible
      e LA LB p s
      (le_of_lt hLA) (le_of_lt hLB)
      (le_of_lt hp) (le_of_lt hs)
      (le_of_lt hA) (le_of_lt hB)
  obtain ⟨hcAX, hcAY, hcBX, hcBY⟩ :=
    specializedTrade_positiveConsumption
      e LA LB p s hp hs hA hB
  have hv :=
    ricardianTradeVector_valueBalanced p s
  obtain ⟨hgA, hgB⟩ :=
    countryLevelGainsFromExchange e p ht
  exact ⟨p, s, hp, hs, ht, hf,
    hcAX, hcAY, hcBX, hcBY, hv, hgA, hgB⟩

section RegressionExamples

/-- E50: Concrete specialized output of A. -/
example :
    specializedProductionA phase04Economy 10 =
      (10, 0) := by
  apply Prod.ext <;>
    norm_num [specializedProductionA, phase04Economy]

/-- E51: Concrete specialized output of B. -/
example :
    specializedProductionB phase04Economy 30 =
      (0, 10) := by
  apply Prod.ext <;>
    norm_num [specializedProductionB, phase04Economy]

/-- E52: Equal export capacities. -/
example :
    interiorTradeQuantity phase04Economy 10 30 1 =
      5 := by
  norm_num [interiorTradeQuantity, phase04Economy]

/-- E53: A's export capacity is binding. -/
example :
    interiorTradeQuantity phase04Economy 4 30 1 =
      2 := by
  norm_num [interiorTradeQuantity, phase04Economy]

/-- E54: B's export capacity is binding. -/
example :
    interiorTradeQuantity phase04Economy 10 12 1 =
      2 := by
  norm_num [interiorTradeQuantity, phase04Economy]

/-- E55: Zero labor in A yields zero trade
under positive relative prices. -/
example :
    interiorTradeQuantity phase04Economy 0 30 1 =
      0 := by
  norm_num [interiorTradeQuantity, phase04Economy]

/-- E56: Concrete positive bilateral trade. -/
example :
    FeasibleTradeAllocation phase04Economy
      10 30
      (specializedProductionA phase04Economy 10)
      (specializedProductionB phase04Economy 30)
      (ricardianTradeVector 1 5)
      (-ricardianTradeVector 1 5) := by
  apply specializedTrade_feasible
  all_goals norm_num [phase04Economy]

/-- E57: Value balance holds at a nonunit price. -/
example :
    (3 / 2 : ℝ) *
      (ricardianTradeVector (3 / 2) 2).1 +
      (ricardianTradeVector (3 / 2) 2).2 = 0 :=
  ricardianTradeVector_valueBalanced (3 / 2) 2

end RegressionExamples

#print axioms specializedProduction_feasible
#print axioms interiorTradeQuantity_pos
#print axioms interiorTradeQuantity_lt_A_capacity
#print axioms interiorTradeQuantity_lt_B_capacity
#print axioms specializedTrade_feasible
#print axioms specializedTrade_positiveConsumption
#print axioms ricardianTradeVector_valueBalanced
#print axioms comparativeAdvantage_exists_specializedTrade

end ComparativeAdvantage


namespace ComparativeAdvantage

/-- T69: Domestic labor required to reproduce
A's post-trade consumption bundle. -/
theorem specializedTrade_laborRequirementA
    (e : RicardianEconomy)
    (LA p s : ℝ) :
    e.aX * (postTradeConsumption
      (specializedProductionA e LA)
      (ricardianTradeVector p s)).1 +
    e.aY * (postTradeConsumption
      (specializedProductionA e LA)
      (ricardianTradeVector p s)).2 =
      LA + s * (e.aY * p - e.aX) := by
  change
    e.aX * (LA / e.aX + -s) +
      e.aY * (0 + p * s) =
        LA + s * (e.aY * p - e.aX)
  have h :
      e.aX * (LA / e.aX) = LA := by
    field_simp [ne_of_gt e.aX_pos]
  rw [mul_add, h]
  ring

/-- T70: Domestic labor required to reproduce
B's post-trade consumption bundle. -/
theorem specializedTrade_laborRequirementB
    (e : RicardianEconomy)
    (LB p s : ℝ) :
    e.bX * (postTradeConsumption
      (specializedProductionB e LB)
      (-ricardianTradeVector p s)).1 +
    e.bY * (postTradeConsumption
      (specializedProductionB e LB)
      (-ricardianTradeVector p s)).2 =
      LB + s * (e.bX - e.bY * p) := by
  change
    e.bX * (0 + -(-s)) +
      e.bY * (LB / e.bY + -(p * s)) =
        LB + s * (e.bX - e.bY * p)
  have h :
      e.bY * (LB / e.bY) = LB := by
    field_simp [ne_of_gt e.bY_pos]
  simp only [mul_add, h]
  ring

/-- T71: A's excess domestic labor requirement
is equivalent to a favorable relative price
when the export quantity is positive. -/
theorem specializedTrade_excessLaborA_iff
    (e : RicardianEconomy)
    (LA p s : ℝ)
    (hs : 0 < s) :
    LA <
      e.aX * (postTradeConsumption
        (specializedProductionA e LA)
        (ricardianTradeVector p s)).1 +
      e.aY * (postTradeConsumption
        (specializedProductionA e LA)
        (ricardianTradeVector p s)).2 ↔
      OpportunityCostAX e < p := by
  rw [specializedTrade_laborRequirementA]
  change
    LA < LA + s * (e.aY * p - e.aX) ↔
      e.aX / e.aY < p
  rw [div_lt_iff₀ e.aY_pos]
  constructor
  · intro h
    have hh : 0 < s * (e.aY * p - e.aX) := by
      linarith
    have hz : 0 < e.aY * p - e.aX :=
      pos_of_mul_pos_right hh (le_of_lt hs)
    linarith
  · intro h
    have hz : 0 < e.aY * p - e.aX := by
      linarith
    have hh := mul_pos hs hz
    linarith

/-- T72: B's excess domestic labor requirement
is equivalent to a favorable relative price
when the export quantity is positive. -/
theorem specializedTrade_excessLaborB_iff
    (e : RicardianEconomy)
    (LB p s : ℝ)
    (hs : 0 < s) :
    LB <
      e.bX * (postTradeConsumption
        (specializedProductionB e LB)
        (-ricardianTradeVector p s)).1 +
      e.bY * (postTradeConsumption
        (specializedProductionB e LB)
        (-ricardianTradeVector p s)).2 ↔
      p < OpportunityCostBX e := by
  rw [specializedTrade_laborRequirementB]
  change
    LB < LB + s * (e.bX - e.bY * p) ↔
      p < e.bX / e.bY
  rw [lt_div_iff₀ e.bY_pos]
  constructor
  · intro h
    have hh : 0 < s * (e.bX - e.bY * p) := by
      linarith
    have hz : 0 < e.bX - e.bY * p :=
      pos_of_mul_pos_right hh (le_of_lt hs)
    linarith
  · intro h
    have hz : 0 < e.bX - e.bY * p := by
      linarith
    have hh := mul_pos hs hz
    linarith

/-- T73: For a nonnegative consumption bundle,
being outside A's domestic production set is
equivalent to a favorable relative price. -/
theorem specializedTrade_outsideDomesticA_iff
    (e : RicardianEconomy)
    (LA p s : ℝ)
    (hs : 0 < s)
    (hx : 0 ≤ (postTradeConsumption
      (specializedProductionA e LA)
      (ricardianTradeVector p s)).1)
    (hy : 0 ≤ (postTradeConsumption
      (specializedProductionA e LA)
      (ricardianTradeVector p s)).2) :
    postTradeConsumption
      (specializedProductionA e LA)
      (ricardianTradeVector p s) ∉
      productionPossibilitySet e.aX e.aY LA ↔
      OpportunityCostAX e < p := by
  change
    ¬ (0 ≤ (postTradeConsumption
      (specializedProductionA e LA)
      (ricardianTradeVector p s)).1 ∧
    0 ≤ (postTradeConsumption
      (specializedProductionA e LA)
      (ricardianTradeVector p s)).2 ∧
    e.aX * (postTradeConsumption
      (specializedProductionA e LA)
      (ricardianTradeVector p s)).1 +
    e.aY * (postTradeConsumption
      (specializedProductionA e LA)
      (ricardianTradeVector p s)).2 ≤ LA) ↔
      OpportunityCostAX e < p
  rw [and_iff_right hx, and_iff_right hy, not_le]
  exact specializedTrade_excessLaborA_iff
    e LA p s hs

/-- T74: The corresponding characterization
for B's domestic production set. -/
theorem specializedTrade_outsideDomesticB_iff
    (e : RicardianEconomy)
    (LB p s : ℝ)
    (hs : 0 < s)
    (hx : 0 ≤ (postTradeConsumption
      (specializedProductionB e LB)
      (-ricardianTradeVector p s)).1)
    (hy : 0 ≤ (postTradeConsumption
      (specializedProductionB e LB)
      (-ricardianTradeVector p s)).2) :
    postTradeConsumption
      (specializedProductionB e LB)
      (-ricardianTradeVector p s) ∉
      productionPossibilitySet e.bX e.bY LB ↔
      p < OpportunityCostBX e := by
  change
    ¬ (0 ≤ (postTradeConsumption
      (specializedProductionB e LB)
      (-ricardianTradeVector p s)).1 ∧
    0 ≤ (postTradeConsumption
      (specializedProductionB e LB)
      (-ricardianTradeVector p s)).2 ∧
    e.bX * (postTradeConsumption
      (specializedProductionB e LB)
      (-ricardianTradeVector p s)).1 +
    e.bY * (postTradeConsumption
      (specializedProductionB e LB)
      (-ricardianTradeVector p s)).2 ≤ LB) ↔
      p < OpportunityCostBX e
  rw [and_iff_right hx, and_iff_right hy, not_le]
  exact specializedTrade_excessLaborB_iff
    e LB p s hs

/-- T75: Under strictly interior positive trade,
mutually beneficial terms are equivalent to
both consumption bundles being outside their
respective domestic production sets. -/
theorem mutuallyBeneficialTerms_iff_outsideDomestic
    (e : RicardianEconomy)
    (LA LB p s : ℝ)
    (hp : 0 < p)
    (hs : 0 < s)
    (hA : s < LA / e.aX)
    (hB : p * s < LB / e.bY) :
    MutuallyBeneficialTermsOfTrade e p ↔
      postTradeConsumption
        (specializedProductionA e LA)
        (ricardianTradeVector p s) ∉
        productionPossibilitySet e.aX e.aY LA ∧
      postTradeConsumption
        (specializedProductionB e LB)
        (-ricardianTradeVector p s) ∉
        productionPossibilitySet e.bX e.bY LB := by
  obtain ⟨hAX, hAY, hBX, hBY⟩ :=
    specializedTrade_positiveConsumption
      e LA LB p s hp hs hA hB
  rw [specializedTrade_outsideDomesticA_iff
    e LA p s hs (le_of_lt hAX) (le_of_lt hAY)]
  rw [specializedTrade_outsideDomesticB_iff
    e LB p s hs (le_of_lt hBX) (le_of_lt hBY)]
  rfl

/-- T76: Strict comparative advantage implies
the existence of a feasible trade allocation
whose consumption bundles are unattainable
through domestic production alone in both
countries.

No preference or welfare comparison is asserted. -/
theorem comparativeAdvantage_exists_consumptionExpansion
    (e : RicardianEconomy)
    (LA LB : ℝ)
    (hLA : 0 < LA)
    (hLB : 0 < LB)
    (hCA : StrictComparativeAdvantageX e) :
    ∃ p s : ℝ,
      0 < p ∧
      0 < s ∧
      MutuallyBeneficialTermsOfTrade e p ∧
      FeasibleTradeAllocation e LA LB
        (specializedProductionA e LA)
        (specializedProductionB e LB)
        (ricardianTradeVector p s)
        (-ricardianTradeVector p s) ∧
      postTradeConsumption
        (specializedProductionA e LA)
        (ricardianTradeVector p s) ∉
        productionPossibilitySet e.aX e.aY LA ∧
      postTradeConsumption
        (specializedProductionB e LB)
        (-ricardianTradeVector p s) ∉
        productionPossibilitySet e.bX e.bY LB := by
  obtain ⟨p, s, hp, hs, ht, hf,
    hAX, hAY, hBX, hBY, _, _, _⟩ :=
    comparativeAdvantage_exists_specializedTrade
      e LA LB hLA hLB hCA
  have ha :=
    (specializedTrade_outsideDomesticA_iff
      e LA p s hs
      (le_of_lt hAX) (le_of_lt hAY)).mpr ht.1
  have hb :=
    (specializedTrade_outsideDomesticB_iff
      e LB p s hs
      (le_of_lt hBX) (le_of_lt hBY)).mpr ht.2
  exact ⟨p, s, hp, hs, ht, hf, ha, hb⟩

section RegressionExamples

/-- E58: Concrete expansion in A. -/
example :
    postTradeConsumption
      (specializedProductionA phase04Economy 10)
      (ricardianTradeVector 1 5) ∉
      productionPossibilitySet 1 2 10 := by
  norm_num [postTradeConsumption,
    specializedProductionA, ricardianTradeVector,
    productionPossibilitySet, phase04Economy]

/-- E59: Concrete expansion in B. -/
example :
    postTradeConsumption
      (specializedProductionB phase04Economy 30)
      (-ricardianTradeVector 1 5) ∉
      productionPossibilitySet 6 3 30 := by
  norm_num [postTradeConsumption,
    specializedProductionB, ricardianTradeVector,
    productionPossibilitySet, phase04Economy]

/-- E60: At the lower price endpoint, A's
consumption remains domestically attainable. -/
example :
    postTradeConsumption
      (specializedProductionA phase04Economy 10)
      (ricardianTradeVector (1 / 2) 4) ∈
      productionPossibilitySet 1 2 10 := by
  norm_num [postTradeConsumption,
    specializedProductionA, ricardianTradeVector,
    productionPossibilitySet, phase04Economy]

/-- E61: At the upper price endpoint, B's
consumption remains domestically attainable. -/
example :
    postTradeConsumption
      (specializedProductionB phase04Economy 30)
      (-ricardianTradeVector 2 4) ∈
      productionPossibilitySet 6 3 30 := by
  norm_num [postTradeConsumption,
    specializedProductionB, ricardianTradeVector,
    productionPossibilitySet, phase04Economy]

/-- E62: Zero trade does not expand A's
consumption beyond its domestic production set. -/
example :
    postTradeConsumption
      (specializedProductionA phase04Economy 10)
      (ricardianTradeVector 1 0) ∈
      productionPossibilitySet 1 2 10 := by
  norm_num [postTradeConsumption,
    specializedProductionA, ricardianTradeVector,
    productionPossibilitySet, phase04Economy]

/-- E63: Zero trade does not expand B's
consumption beyond its domestic production set. -/
example :
    postTradeConsumption
      (specializedProductionB phase04Economy 30)
      (-ricardianTradeVector 1 0) ∈
      productionPossibilitySet 6 3 30 := by
  norm_num [postTradeConsumption,
    specializedProductionB, ricardianTradeVector,
    productionPossibilitySet, phase04Economy]

end RegressionExamples

#print axioms specializedTrade_laborRequirementA
#print axioms specializedTrade_laborRequirementB
#print axioms specializedTrade_excessLaborA_iff
#print axioms specializedTrade_excessLaborB_iff
#print axioms specializedTrade_outsideDomesticA_iff
#print axioms specializedTrade_outsideDomesticB_iff
#print axioms mutuallyBeneficialTerms_iff_outsideDomestic
#print axioms comparativeAdvantage_exists_consumptionExpansion

end ComparativeAdvantage
