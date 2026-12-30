import Mathlib
import ComparativeAdvantage.Ricardian.TradeAllocation

namespace ComparativeAdvantage

/-!
# Prices, wages, and unit production costs

The price of good Y is normalized to one.

Candidate wages support zero unit profit
in the designated specialization sectors.

No market equilibrium or endogenous wage
determination is asserted in this section.
-/

/-- Unit production cost under labor-only
constant-returns technology. -/
def unitLaborCost (w a : ℝ) : ℝ :=
  w * a

/-- Candidate wage in country A when
good X is the specialization sector. -/
noncomputable def specializationWageA
    (e : RicardianEconomy) (p : ℝ) : ℝ :=
  p / e.aX

/-- Candidate wage in country B when
good Y is the specialization sector. -/
noncomputable def specializationWageB
    (e : RicardianEconomy) : ℝ :=
  1 / e.bY

/-- T77: A's candidate wage is positive
at a positive relative price. -/
theorem specializationWageA_pos
    (e : RicardianEconomy)
    (p : ℝ)
    (hp : 0 < p) :
    0 < specializationWageA e p := by
  unfold specializationWageA
  exact div_pos hp e.aX_pos

/-- T78: B's candidate wage is positive. -/
theorem specializationWageB_pos
    (e : RicardianEconomy) :
    0 < specializationWageB e := by
  unfold specializationWageB
  exact div_pos (by norm_num) e.bY_pos

/-- T79: Positive wages and labor
requirements imply positive unit costs. -/
theorem unitLaborCost_pos
    (w a : ℝ)
    (hw : 0 < w)
    (ha : 0 < a) :
    0 < unitLaborCost w a := by
  unfold unitLaborCost
  exact mul_pos hw ha

/-- T80: A's candidate wage equates
the unit cost of X with its price. -/
theorem specializationWageA_unitCost
    (e : RicardianEconomy)
    (p : ℝ) :
    unitLaborCost
      (specializationWageA e p)
      e.aX = p := by
  unfold unitLaborCost specializationWageA
  field_simp [ne_of_gt e.aX_pos]

/-- T81: B's candidate wage equates
the unit cost of Y with its normalized price. -/
theorem specializationWageB_unitCost
    (e : RicardianEconomy) :
    unitLaborCost
      (specializationWageB e)
      e.bY = 1 := by
  unfold unitLaborCost specializationWageB
  field_simp [ne_of_gt e.bY_pos]

/-- T82: A's candidate wage is uniquely
characterized by zero unit profit in X. -/
theorem specializationWageA_unique
    (e : RicardianEconomy)
    (p w : ℝ) :
    unitLaborCost w e.aX = p ↔
      w = specializationWageA e p := by
  unfold unitLaborCost specializationWageA
  exact eq_div_iff (ne_of_gt e.aX_pos) |>.symm

/-- T83: B's candidate wage is uniquely
characterized by zero unit profit in Y. -/
theorem specializationWageB_unique
    (e : RicardianEconomy)
    (w : ℝ) :
    unitLaborCost w e.bY = 1 ↔
      w = specializationWageB e := by
  unfold unitLaborCost specializationWageB
  exact eq_div_iff (ne_of_gt e.bY_pos) |>.symm

/-- T84: Relative candidate wages are
determined by the relative goods price
and specialization-sector technologies. -/
theorem specializationWage_ratio
    (e : RicardianEconomy)
    (p : ℝ) :
    specializationWageA e p /
      specializationWageB e =
      p * e.bY / e.aX := by
  unfold specializationWageA specializationWageB
  field_simp [ne_of_gt e.aX_pos, ne_of_gt e.bY_pos]

section RegressionExamples

/-- E64: A's candidate wage at p = 1. -/
example :
    specializationWageA phase04Economy 1 = 1 := by
  norm_num [specializationWageA, phase04Economy]

/-- E65: B's candidate wage. -/
example :
    specializationWageB phase04Economy = 1 / 3 := by
  norm_num [specializationWageB, phase04Economy]

/-- E66: Relative candidate wages. -/
example :
    specializationWageA phase04Economy 1 /
      specializationWageB phase04Economy = 3 := by
  norm_num [specializationWageA,
    specializationWageB, phase04Economy]

/-- E67: A's specialization-sector unit cost. -/
example :
    unitLaborCost
      (specializationWageA phase04Economy 1)
      phase04Economy.aX = 1 := by
  norm_num [unitLaborCost,
    specializationWageA, phase04Economy]

/-- E68: B's specialization-sector unit cost. -/
example :
    unitLaborCost
      (specializationWageB phase04Economy)
      phase04Economy.bY = 1 := by
  norm_num [unitLaborCost,
    specializationWageB, phase04Economy]

/-- E69: Zero relative price implies
zero candidate wage in A. -/
example :
    specializationWageA phase04Economy 0 = 0 := by
  norm_num [specializationWageA, phase04Economy]

/-- E70: Zero wage implies zero unit cost. -/
example (a : ℝ) :
    unitLaborCost 0 a = 0 := by
  simp [unitLaborCost]

/-- E71: A negative price does not imply
a positive candidate wage. -/
example :
    ¬ (0 < specializationWageA phase04Economy (-1)) := by
  norm_num [specializationWageA, phase04Economy]

end RegressionExamples

#print axioms specializationWageA_pos
#print axioms specializationWageB_pos
#print axioms unitLaborCost_pos
#print axioms specializationWageA_unitCost
#print axioms specializationWageB_unitCost
#print axioms specializationWageA_unique
#print axioms specializationWageB_unique
#print axioms specializationWage_ratio

end ComparativeAdvantage


namespace ComparativeAdvantage

/-!
# Unit profits and specialization support

The price of good Y is normalized to one.
Candidate wages are inherited from Phase 05A.

Unit-profit conditions are distinguished from
production optimization and market equilibrium.
-/

/-- Unit revenue minus unit labor cost. -/
def unitProfit (price w a : ℝ) : ℝ :=
  price - unitLaborCost w a

/-- Both designated specialization sectors
have zero unit profit, and both alternative
sectors have strictly negative unit profit. -/
def StrictSpecializationSupport
    (e : RicardianEconomy) (p : ℝ) : Prop :=
  unitProfit p
    (specializationWageA e p) e.aX = 0 ∧
  unitProfit 1
    (specializationWageB e) e.bY = 0 ∧
  unitProfit 1
    (specializationWageA e p) e.aY < 0 ∧
  unitProfit p
    (specializationWageB e) e.bX < 0

/-- Weak specialization support allows
zero unit profit in alternative sectors. -/
def WeakSpecializationSupport
    (e : RicardianEconomy) (p : ℝ) : Prop :=
  unitProfit p
    (specializationWageA e p) e.aX = 0 ∧
  unitProfit 1
    (specializationWageB e) e.bY = 0 ∧
  unitProfit 1
    (specializationWageA e p) e.aY ≤ 0 ∧
  unitProfit p
    (specializationWageB e) e.bX ≤ 0

/-- T85: Zero unit profit in A's
designated specialization sector. -/
theorem specializationProfitA_zero
    (e : RicardianEconomy) (p : ℝ) :
    unitProfit p
      (specializationWageA e p) e.aX = 0 := by
  unfold unitProfit
  rw [specializationWageA_unitCost]
  exact sub_self p

/-- T86: Zero unit profit in B's
designated specialization sector. -/
theorem specializationProfitB_zero
    (e : RicardianEconomy) :
    unitProfit 1
      (specializationWageB e) e.bY = 0 := by
  unfold unitProfit
  rw [specializationWageB_unitCost]
  exact sub_self 1

/-- T87: A's alternative sector has
negative unit profit exactly when the
relative price exceeds A's opportunity cost. -/
theorem alternativeProfitA_neg_iff
    (e : RicardianEconomy) (p : ℝ) :
    unitProfit 1
      (specializationWageA e p) e.aY < 0 ↔
      OpportunityCostAX e < p := by
  change
    1 - (p / e.aX) * e.aY < 0 ↔
      e.aX / e.aY < p
  rw [div_lt_iff₀ e.aY_pos]
  have h :
      (p / e.aX) * e.aY =
        (p * e.aY) / e.aX := by
    ring
  rw [h]
  constructor
  · intro hp
    have hh : 1 < (p * e.aY) / e.aX := by
      linarith
    have hk := (lt_div_iff₀ e.aX_pos).mp hh
    linarith
  · intro hp
    have hh : 1 * e.aX < p * e.aY := by
      linarith
    have hk := (lt_div_iff₀ e.aX_pos).mpr hh
    linarith

/-- T88: B's alternative sector has
negative unit profit exactly when the
relative price is below B's opportunity cost. -/
theorem alternativeProfitB_neg_iff
    (e : RicardianEconomy) (p : ℝ) :
    unitProfit p
      (specializationWageB e) e.bX < 0 ↔
      p < OpportunityCostBX e := by
  change
    p - (1 / e.bY) * e.bX < 0 ↔
      p < e.bX / e.bY
  have h :
      (1 / e.bY) * e.bX = e.bX / e.bY := by
    ring
  rw [h]
  constructor <;> intro hp <;> linarith

/-- T89: Weak alternative-sector
profit condition in country A. -/
theorem alternativeProfitA_nonpos_iff
    (e : RicardianEconomy) (p : ℝ) :
    unitProfit 1
      (specializationWageA e p) e.aY ≤ 0 ↔
      OpportunityCostAX e ≤ p := by
  change
    1 - (p / e.aX) * e.aY ≤ 0 ↔
      e.aX / e.aY ≤ p
  rw [div_le_iff₀ e.aY_pos]
  have h :
      (p / e.aX) * e.aY =
        (p * e.aY) / e.aX := by
    ring
  rw [h]
  constructor
  · intro hp
    have hh : 1 ≤ (p * e.aY) / e.aX := by
      linarith
    have hk := (le_div_iff₀ e.aX_pos).mp hh
    linarith
  · intro hp
    have hh : 1 * e.aX ≤ p * e.aY := by
      linarith
    have hk := (le_div_iff₀ e.aX_pos).mpr hh
    linarith

/-- T90: Weak alternative-sector
profit condition in country B. -/
theorem alternativeProfitB_nonpos_iff
    (e : RicardianEconomy) (p : ℝ) :
    unitProfit p
      (specializationWageB e) e.bX ≤ 0 ↔
      p ≤ OpportunityCostBX e := by
  change
    p - (1 / e.bY) * e.bX ≤ 0 ↔
      p ≤ e.bX / e.bY
  have h :
      (1 / e.bY) * e.bX = e.bX / e.bY := by
    ring
  rw [h]
  constructor <;> intro hp <;> linarith

/-- T91: Strict mutually beneficial terms
of trade are equivalent to strict
specialization support at candidate wages. -/
theorem mutuallyBeneficialTerms_iff_strictSupport
    (e : RicardianEconomy) (p : ℝ) :
    MutuallyBeneficialTermsOfTrade e p ↔
      StrictSpecializationSupport e p := by
  constructor
  · intro h
    exact ⟨
      specializationProfitA_zero e p,
      specializationProfitB_zero e,
      (alternativeProfitA_neg_iff e p).mpr h.1,
      (alternativeProfitB_neg_iff e p).mpr h.2
    ⟩
  · intro h
    obtain ⟨_, _, hA, hB⟩ := h
    exact ⟨
      (alternativeProfitA_neg_iff e p).mp hA,
      (alternativeProfitB_neg_iff e p).mp hB
    ⟩

/-- T92: Weak mutual import gains are
equivalent to weak specialization support
at candidate wages. -/
theorem weakMutualImportGains_iff_weakSupport
    (e : RicardianEconomy) (p : ℝ) :
    WeakMutualImportGains e p ↔
      WeakSpecializationSupport e p := by
  rw [weakMutualImportGains_iff]
  constructor
  · intro h
    exact ⟨
      specializationProfitA_zero e p,
      specializationProfitB_zero e,
      (alternativeProfitA_nonpos_iff e p).mpr h.1,
      (alternativeProfitB_nonpos_iff e p).mpr h.2
    ⟩
  · intro h
    obtain ⟨_, _, hA, hB⟩ := h
    exact ⟨
      (alternativeProfitA_nonpos_iff e p).mp hA,
      (alternativeProfitB_nonpos_iff e p).mp hB
    ⟩

section RegressionExamples

/-- E72: Strict specialization support
at an interior relative price. -/
example :
    StrictSpecializationSupport phase04Economy 1 := by
  norm_num [StrictSpecializationSupport,
    unitProfit, unitLaborCost,
    specializationWageA, specializationWageB,
    phase04Economy]

/-- E73: Weak specialization support
at the lower price endpoint. -/
example :
    WeakSpecializationSupport
      phase04Economy (1 / 2) := by
  norm_num [WeakSpecializationSupport,
    unitProfit, unitLaborCost,
    specializationWageA, specializationWageB,
    phase04Economy]

/-- E74: Weak specialization support
at the upper price endpoint. -/
example :
    WeakSpecializationSupport phase04Economy 2 := by
  norm_num [WeakSpecializationSupport,
    unitProfit, unitLaborCost,
    specializationWageA, specializationWageB,
    phase04Economy]

/-- E75: Strict support fails
at the lower endpoint. -/
example :
    ¬ StrictSpecializationSupport
      phase04Economy (1 / 2) := by
  norm_num [StrictSpecializationSupport,
    unitProfit, unitLaborCost,
    specializationWageA, specializationWageB,
    phase04Economy]

/-- E76: Strict support fails
at the upper endpoint. -/
example :
    ¬ StrictSpecializationSupport
      phase04Economy 2 := by
  norm_num [StrictSpecializationSupport,
    unitProfit, unitLaborCost,
    specializationWageA, specializationWageB,
    phase04Economy]

/-- E77: Weak support fails
below the lower price endpoint. -/
example :
    ¬ WeakSpecializationSupport
      phase04Economy (1 / 4) := by
  norm_num [WeakSpecializationSupport,
    unitProfit, unitLaborCost,
    specializationWageA, specializationWageB,
    phase04Economy]

/-- E78: Weak support fails
above the upper price endpoint. -/
example :
    ¬ WeakSpecializationSupport
      phase04Economy 3 := by
  norm_num [WeakSpecializationSupport,
    unitProfit, unitLaborCost,
    specializationWageA, specializationWageB,
    phase04Economy]

/-- E79: Zero relative price
cannot support the designated specialization. -/
example :
    ¬ WeakSpecializationSupport
      phase04Economy 0 := by
  norm_num [WeakSpecializationSupport,
    unitProfit, unitLaborCost,
    specializationWageA, specializationWageB,
    phase04Economy]

end RegressionExamples

#print axioms specializationProfitA_zero
#print axioms specializationProfitB_zero
#print axioms alternativeProfitA_neg_iff
#print axioms alternativeProfitB_neg_iff
#print axioms alternativeProfitA_nonpos_iff
#print axioms alternativeProfitB_nonpos_iff
#print axioms mutuallyBeneficialTerms_iff_strictSupport
#print axioms weakMutualImportGains_iff_weakSupport

end ComparativeAdvantage


namespace ComparativeAdvantage

/-!
# Production value maximization

Production value is measured in units of good Y.

Weak specialization support implies optimality.
Strict specialization support implies uniqueness.

These results concern domestic production
optimization, not market equilibrium.
-/

/-- Gross production value at normalized prices. -/
noncomputable def productionValue
    (p : ℝ) (q : ℝ × ℝ) : ℝ :=
  p * q.1 + q.2

/-- A feasible production bundle maximizes
production value over its domestic technology. -/
def ProductionValueMaximizer
    (aX aY L p : ℝ)
    (q : ℝ × ℝ) : Prop :=
  q ∈ productionPossibilitySet aX aY L ∧
  ∀ r ∈ productionPossibilitySet aX aY L,
    productionValue p r ≤ productionValue p q

/-- T93: Production value in A decomposes
into labor cost and alternative-sector profit. -/
theorem productionValue_decompositionA
    (e : RicardianEconomy)
    (p : ℝ) (q : ℝ × ℝ) :
    productionValue p q =
      specializationWageA e p *
        (e.aX * q.1 + e.aY * q.2) +
      unitProfit 1
        (specializationWageA e p) e.aY * q.2 := by
  have h := specializationWageA_unitCost e p
  change specializationWageA e p * e.aX = p at h
  unfold productionValue unitProfit unitLaborCost
  calc
    p * q.1 + q.2 =
        (specializationWageA e p * e.aX) *
          q.1 + q.2 := by rw [h]
    _ = _ := by ring

/-- T94: Production value in B decomposes
into labor cost and alternative-sector profit. -/
theorem productionValue_decompositionB
    (e : RicardianEconomy)
    (p : ℝ) (q : ℝ × ℝ) :
    productionValue p q =
      specializationWageB e *
        (e.bX * q.1 + e.bY * q.2) +
      unitProfit p
        (specializationWageB e) e.bX * q.1 := by
  have h := specializationWageB_unitCost e
  change specializationWageB e * e.bY = 1 at h
  unfold productionValue unitProfit unitLaborCost
  calc
    p * q.1 + q.2 =
        p * q.1 +
          (specializationWageB e * e.bY) *
            q.2 := by rw [h, one_mul]
    _ = _ := by ring

/-- T95: Under weak support, A's production
value is bounded by its labor income. -/
theorem productionValue_le_laborIncomeA
    (e : RicardianEconomy)
    (L p : ℝ) (q : ℝ × ℝ)
    (hs : WeakSpecializationSupport e p)
    (hq : q ∈ productionPossibilitySet
      e.aX e.aY L) :
    productionValue p q ≤
      specializationWageA e p * L := by
  obtain ⟨_, _, hA, _⟩ := hs
  have hp : 0 < p :=
    lt_of_lt_of_le
      (div_pos e.aX_pos e.aY_pos)
      ((alternativeProfitA_nonpos_iff e p).mp hA)
  have hw := specializationWageA_pos e p hp
  change
    0 ≤ q.1 ∧ 0 ≤ q.2 ∧
      e.aX * q.1 + e.aY * q.2 ≤ L at hq
  have hc := mul_le_mul_of_nonneg_left
    hq.2.2 (le_of_lt hw)
  have hprofit := mul_nonpos_of_nonpos_of_nonneg
    hA hq.2.1
  rw [productionValue_decompositionA]
  linarith

/-- T96: Under weak support, B's production
value is bounded by its labor income. -/
theorem productionValue_le_laborIncomeB
    (e : RicardianEconomy)
    (L p : ℝ) (q : ℝ × ℝ)
    (hs : WeakSpecializationSupport e p)
    (hq : q ∈ productionPossibilitySet
      e.bX e.bY L) :
    productionValue p q ≤
      specializationWageB e * L := by
  obtain ⟨_, _, _, hB⟩ := hs
  have hw := specializationWageB_pos e
  change
    0 ≤ q.1 ∧ 0 ≤ q.2 ∧
      e.bX * q.1 + e.bY * q.2 ≤ L at hq
  have hc := mul_le_mul_of_nonneg_left
    hq.2.2 (le_of_lt hw)
  have hprofit := mul_nonpos_of_nonpos_of_nonneg
    hB hq.1
  rw [productionValue_decompositionB]
  linarith

/-- T97: Complete specialization in X
maximizes A's production value. -/
theorem specializedProductionA_maximizes
    (e : RicardianEconomy)
    (L p : ℝ)
    (hL : 0 ≤ L)
    (hs : WeakSpecializationSupport e p) :
    ProductionValueMaximizer
      e.aX e.aY L p
      (specializedProductionA e L) := by
  constructor
  · exact specializeX_mem_productionPossibilitySet
      e.aX e.aY L e.aX_pos hL
  · intro r hr
    have h := productionValue_le_laborIncomeA
      e L p r hs hr
    have hv :
        productionValue p
          (specializedProductionA e L) =
          specializationWageA e p * L := by
      unfold productionValue
        specializedProductionA specializationWageA
      simp only [add_zero]
      ring
    rw [hv]
    exact h

/-- T98: Complete specialization in Y
maximizes B's production value. -/
theorem specializedProductionB_maximizes
    (e : RicardianEconomy)
    (L p : ℝ)
    (hL : 0 ≤ L)
    (hs : WeakSpecializationSupport e p) :
    ProductionValueMaximizer
      e.bX e.bY L p
      (specializedProductionB e L) := by
  constructor
  · exact specializeY_mem_productionPossibilitySet
      e.bX e.bY L e.bY_pos hL
  · intro r hr
    have h := productionValue_le_laborIncomeB
      e L p r hs hr
    have hv :
        productionValue p
          (specializedProductionB e L) =
          specializationWageB e * L := by
      unfold productionValue
        specializedProductionB specializationWageB
      simp only [mul_zero, zero_add]
      ring
    rw [hv]
    exact h

/-- T99: Under strict support, complete
specialization is A's unique maximizer. -/
theorem specializedProductionA_unique
    (e : RicardianEconomy)
    (L p : ℝ)
    (hL : 0 ≤ L)
    (hs : StrictSpecializationSupport e p)
    (q : ℝ × ℝ) :
    ProductionValueMaximizer
      e.aX e.aY L p q ↔
      q = specializedProductionA e L := by
  obtain ⟨hzA, hzB, hA, hB⟩ := hs
  have hwk : WeakSpecializationSupport e p :=
    ⟨hzA, hzB, le_of_lt hA, le_of_lt hB⟩
  have hm := specializedProductionA_maximizes
    e L p hL hwk
  have hp : 0 < p :=
    lt_trans (div_pos e.aX_pos e.aY_pos)
      ((alternativeProfitA_neg_iff e p).mp hA)
  have hw := specializationWageA_pos e p hp
  constructor
  · intro hq
    have hvalue :
        productionValue p q =
          specializationWageA e p * L := by
      have hupper := productionValue_le_laborIncomeA
        e L p q hwk hq.1
      have hlower := hq.2
        (specializedProductionA e L) hm.1
      have hv :
          productionValue p
            (specializedProductionA e L) =
            specializationWageA e p * L := by
        unfold productionValue
          specializedProductionA specializationWageA
        simp only [add_zero]
        ring
      rw [hv] at hlower
      exact le_antisymm hupper hlower
    have hf := hq.1
    change
      0 ≤ q.1 ∧ 0 ≤ q.2 ∧
        e.aX * q.1 + e.aY * q.2 ≤ L at hf
    have hc := mul_le_mul_of_nonneg_left
      hf.2.2 (le_of_lt hw)
    have hdecomp := productionValue_decompositionA
      e p q
    have hy : q.2 = 0 := by
      by_contra hn
      have hypos : 0 < q.2 :=
        lt_of_le_of_ne hf.2.1 (Ne.symm hn)
      have hneg := mul_neg_of_neg_of_pos hA hypos
      linarith
    have hx : q.1 = L / e.aX := by
      have heq :
          productionValue p q =
            p * (L / e.aX) := by
        rw [hvalue]
        unfold specializationWageA
        ring
      change p * q.1 + q.2 =
        p * (L / e.aX) at heq
      rw [hy, add_zero] at heq
      exact mul_left_cancel₀ (ne_of_gt hp) heq
    apply Prod.ext
    · exact hx
    · exact hy
  · intro hq
    rw [hq]
    exact hm

/-- T100: Under strict support, complete
specialization is B's unique maximizer. -/
theorem specializedProductionB_unique
    (e : RicardianEconomy)
    (L p : ℝ)
    (hL : 0 ≤ L)
    (hs : StrictSpecializationSupport e p)
    (q : ℝ × ℝ) :
    ProductionValueMaximizer
      e.bX e.bY L p q ↔
      q = specializedProductionB e L := by
  obtain ⟨hzA, hzB, hA, hB⟩ := hs
  have hwk : WeakSpecializationSupport e p :=
    ⟨hzA, hzB, le_of_lt hA, le_of_lt hB⟩
  have hm := specializedProductionB_maximizes
    e L p hL hwk
  have hw := specializationWageB_pos e
  constructor
  · intro hq
    have hvalue :
        productionValue p q =
          specializationWageB e * L := by
      have hupper := productionValue_le_laborIncomeB
        e L p q hwk hq.1
      have hlower := hq.2
        (specializedProductionB e L) hm.1
      have hv :
          productionValue p
            (specializedProductionB e L) =
            specializationWageB e * L := by
        unfold productionValue
          specializedProductionB specializationWageB
        simp only [mul_zero, zero_add]
        ring
      rw [hv] at hlower
      exact le_antisymm hupper hlower
    have hf := hq.1
    change
      0 ≤ q.1 ∧ 0 ≤ q.2 ∧
        e.bX * q.1 + e.bY * q.2 ≤ L at hf
    have hc := mul_le_mul_of_nonneg_left
      hf.2.2 (le_of_lt hw)
    have hdecomp := productionValue_decompositionB
      e p q
    have hx : q.1 = 0 := by
      by_contra hn
      have hxpos : 0 < q.1 :=
        lt_of_le_of_ne hf.1 (Ne.symm hn)
      have hneg := mul_neg_of_neg_of_pos hB hxpos
      linarith
    have hy : q.2 = L / e.bY := by
      change p * q.1 + q.2 =
        specializationWageB e * L at hvalue
      rw [hx, mul_zero, zero_add] at hvalue
      calc
        q.2 = specializationWageB e * L := hvalue
        _ = L / e.bY := by
          unfold specializationWageB
          ring
    apply Prod.ext
    · exact hx
    · exact hy
  · intro hq
    rw [hq]
    exact hm

section RegressionExamples

private theorem phase05C_strictSupport :
    StrictSpecializationSupport phase04Economy 1 := by
  norm_num [StrictSpecializationSupport,
    unitProfit, unitLaborCost,
    specializationWageA, specializationWageB,
    phase04Economy]

private theorem phase05C_weakSupport :
    WeakSpecializationSupport phase04Economy 1 := by
  norm_num [WeakSpecializationSupport,
    unitProfit, unitLaborCost,
    specializationWageA, specializationWageB,
    phase04Economy]

/-- E80: Production value of a concrete bundle. -/
example : productionValue 2 (3, 4) = 10 := by
  norm_num [productionValue]

/-- E81: A's specialization is optimal. -/
example :
    ProductionValueMaximizer 1 2 10 1
      (specializedProductionA phase04Economy 10) := by
  exact specializedProductionA_maximizes
    phase04Economy 10 1 (by norm_num)
    phase05C_weakSupport

/-- E82: B's specialization is optimal. -/
example :
    ProductionValueMaximizer 6 3 30 1
      (specializedProductionB phase04Economy 30) := by
  exact specializedProductionB_maximizes
    phase04Economy 30 1 (by norm_num)
    phase05C_weakSupport

/-- E83: A's mixed bundle is not optimal
at an interior price. -/
example :
    ¬ ProductionValueMaximizer 1 2 10 1 (6, 2) := by
  intro h
  have he :=
    (specializedProductionA_unique
      phase04Economy 10 1 (by norm_num)
      phase05C_strictSupport (6, 2)).mp h
  have hx := congrArg Prod.fst he
  norm_num [specializedProductionA,
    phase04Economy] at hx

/-- E84: B's mixed bundle is not optimal
at an interior price. -/
example :
    ¬ ProductionValueMaximizer 6 3 30 1 (2, 6) := by
  intro h
  have he :=
    (specializedProductionB_unique
      phase04Economy 30 1 (by norm_num)
      phase05C_strictSupport (2, 6)).mp h
  have hx := congrArg Prod.fst he
  norm_num [specializedProductionB,
    phase04Economy] at hx

/-- E85: Zero labor endowment is allowed. -/
example :
    ProductionValueMaximizer 1 2 0 1
      (specializedProductionA phase04Economy 0) := by
  exact specializedProductionA_maximizes
    phase04Economy 0 1 (by norm_num)
    phase05C_weakSupport

/-- E86: At the lower endpoint,
a mixed bundle can maximize production value. -/
example :
    ProductionValueMaximizer 1 2 10 (1 / 2)
      (6, 2) := by
  constructor
  · norm_num [productionPossibilitySet]
  · intro r hr
    change
      0 ≤ r.1 ∧ 0 ≤ r.2 ∧
        1 * r.1 + 2 * r.2 ≤ 10 at hr
    change (1 / 2 : ℝ) * r.1 + r.2 ≤
      (1 / 2 : ℝ) * 6 + 2
    linarith [hr.2.2]

/-- E87: At the upper endpoint,
B can also maximize with a mixed bundle. -/
example :
    ProductionValueMaximizer 6 3 30 2
      (2, 6) := by
  constructor
  · norm_num [productionPossibilitySet]
  · intro r hr
    change
      0 ≤ r.1 ∧ 0 ≤ r.2 ∧
        6 * r.1 + 3 * r.2 ≤ 30 at hr
    change (2 : ℝ) * r.1 + r.2 ≤ 2 * 2 + 6
    linarith [hr.2.2]

end RegressionExamples

#print axioms productionValue_decompositionA
#print axioms productionValue_decompositionB
#print axioms productionValue_le_laborIncomeA
#print axioms productionValue_le_laborIncomeB
#print axioms specializedProductionA_maximizes
#print axioms specializedProductionB_maximizes
#print axioms specializedProductionA_unique
#print axioms specializedProductionB_unique

end ComparativeAdvantage


namespace ComparativeAdvantage

/-!
# Relative wages and integrated specialization

Relative wages are candidate wages conditional
on the designated specialization pattern.

The results integrate exchange gains,
unit-profit support, and production optimization.

No household optimization or general equilibrium
existence is asserted.
-/

noncomputable def specializationRelativeWage
    (e : RicardianEconomy) (p : ℝ) : ℝ :=
  specializationWageA e p /
    specializationWageB e

def StrictRelativeWageSupport
    (e : RicardianEconomy) (w : ℝ) : Prop :=
  e.bY / e.aY < w ∧ w < e.bX / e.aX

def WeakRelativeWageSupport
    (e : RicardianEconomy) (w : ℝ) : Prop :=
  e.bY / e.aY ≤ w ∧ w ≤ e.bX / e.aX

/-- T101: Candidate relative wages are positive
at positive relative prices. -/
theorem specializationRelativeWage_pos
    (e : RicardianEconomy)
    (p : ℝ)
    (hp : 0 < p) :
    0 < specializationRelativeWage e p := by
  unfold specializationRelativeWage
  exact div_pos
    (specializationWageA_pos e p hp)
    (specializationWageB_pos e)

/-- T102: Lower relative-wage condition. -/
theorem relativeWage_lower_iff
    (e : RicardianEconomy) (p : ℝ) :
    e.bY / e.aY <
      specializationRelativeWage e p ↔
    OpportunityCostAX e < p := by
  unfold specializationRelativeWage
  rw [specializationWage_ratio]
  change
    e.bY / e.aY < p * e.bY / e.aX ↔
    e.aX / e.aY < p
  rw [div_lt_div_iff₀ e.aY_pos e.aX_pos]
  rw [div_lt_iff₀ e.aY_pos]
  constructor
  · intro h
    have hh :
        e.bY * e.aX <
          e.bY * (p * e.aY) := by
      calc
        e.bY * e.aX < p * e.bY * e.aY := h
        _ = _ := by ring
    by_contra hn
    have hle : p * e.aY ≤ e.aX := le_of_not_gt hn
    have hc := mul_le_mul_of_nonneg_left
      hle (le_of_lt e.bY_pos)
    exact (not_lt_of_ge hc) hh
  · intro h
    have hh := mul_lt_mul_of_pos_left h e.bY_pos
    calc
      e.bY * e.aX <
        e.bY * (p * e.aY) := hh
      _ = _ := by ring

/-- T103: Upper relative-wage condition. -/
theorem relativeWage_upper_iff
    (e : RicardianEconomy) (p : ℝ) :
    specializationRelativeWage e p <
      e.bX / e.aX ↔
    p < OpportunityCostBX e := by
  unfold specializationRelativeWage
  rw [specializationWage_ratio]
  change
    p * e.bY / e.aX < e.bX / e.aX ↔
    p < e.bX / e.bY
  rw [div_lt_div_iff_of_pos_right e.aX_pos]
  rw [lt_div_iff₀ e.bY_pos]

/-- T104: Strict exchange-gain prices correspond
exactly to strict relative-wage support. -/
theorem mutuallyBeneficialTerms_iff_relativeWage
    (e : RicardianEconomy) (p : ℝ) :
    MutuallyBeneficialTermsOfTrade e p ↔
      StrictRelativeWageSupport e
        (specializationRelativeWage e p) := by
  unfold MutuallyBeneficialTermsOfTrade
    StrictRelativeWageSupport
  rw [relativeWage_lower_iff,
    relativeWage_upper_iff]

/-- T105: Weak exchange-gain prices correspond
exactly to weak relative-wage support. -/
theorem weakMutualImportGains_iff_relativeWage
    (e : RicardianEconomy) (p : ℝ) :
    WeakMutualImportGains e p ↔
      WeakRelativeWageSupport e
        (specializationRelativeWage e p) := by
  rw [weakMutualImportGains_iff]
  unfold WeakRelativeWageSupport
    specializationRelativeWage
  rw [specializationWage_ratio]
  change
    (e.aX / e.aY ≤ p ∧ p ≤ e.bX / e.bY) ↔
    (e.bY / e.aY ≤ p * e.bY / e.aX ∧
      p * e.bY / e.aX ≤ e.bX / e.aX)
  rw [div_le_iff₀ e.aY_pos,
    le_div_iff₀ e.bY_pos,
    div_le_div_iff₀ e.aY_pos e.aX_pos,
    div_le_div_iff_of_pos_right e.aX_pos]
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨?_, hB⟩
    have h := mul_le_mul_of_nonneg_left
      hA (le_of_lt e.bY_pos)
    calc
      e.bY * e.aX ≤
        e.bY * (p * e.aY) := h
      _ = _ := by ring
  · rintro ⟨hA, hB⟩
    refine ⟨?_, hB⟩
    have hh :
        e.bY * e.aX ≤
          e.bY * (p * e.aY) := by
      calc
        e.bY * e.aX ≤ p * e.bY * e.aY := hA
        _ = _ := by ring
    by_contra hn
    have hlt : p * e.aY < e.aX := lt_of_not_ge hn
    have hc := mul_lt_mul_of_pos_left hlt e.bY_pos
    exact (not_lt_of_ge hh) hc

/-- T106: A nonempty strict relative-wage
interval is equivalent to strict comparative
advantage in the designated direction. -/
theorem comparativeAdvantage_iff_exists_relativeWage
    (e : RicardianEconomy) :
    StrictComparativeAdvantageX e ↔
      ∃ w : ℝ, StrictRelativeWageSupport e w := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ :=
      (comparativeAdvantage_iff_exists_termsOfTrade e).mp h
    exact ⟨specializationRelativeWage e p,
      (mutuallyBeneficialTerms_iff_relativeWage e p).mp hp⟩
  · rintro ⟨w, hw⟩
    have h :
        e.bY / e.aY < e.bX / e.aX :=
      lt_trans hw.1 hw.2
    have hh :=
      (div_lt_div_iff₀ e.aY_pos e.aX_pos).mp h
    change e.aX / e.aY < e.bX / e.bY
    apply (div_lt_div_iff₀ e.aY_pos e.bY_pos).mpr
    linarith

/-- T107: Strict mutually beneficial terms
imply unique production-value maximizers
in both countries. -/
theorem mutuallyBeneficialTerms_uniqueProduction
    (e : RicardianEconomy)
    (LA LB p : ℝ)
    (hLA : 0 ≤ LA)
    (hLB : 0 ≤ LB)
    (ht : MutuallyBeneficialTermsOfTrade e p)
    (qA qB : ℝ × ℝ) :
    (ProductionValueMaximizer
        e.aX e.aY LA p qA ∧
      ProductionValueMaximizer
        e.bX e.bY LB p qB) ↔
    (qA = specializedProductionA e LA ∧
      qB = specializedProductionB e LB) := by
  have hs :=
    (mutuallyBeneficialTerms_iff_strictSupport e p).mp ht
  exact and_congr
    (specializedProductionA_unique e LA p hLA hs qA)
    (specializedProductionB_unique e LB p hLB hs qB)

/-- T108: Integrated existence of exchange gains,
strict specialization support, relative-wage
support, feasible trade, domestic consumption
expansion, and unique production maximizers. -/
theorem comparativeAdvantage_exists_integratedSpecialization
    (e : RicardianEconomy)
    (LA LB : ℝ)
    (hLA : 0 < LA)
    (hLB : 0 < LB) :
    StrictComparativeAdvantageX e ↔
    ∃ p s : ℝ,
      0 < p ∧
      0 < s ∧
      MutuallyBeneficialTermsOfTrade e p ∧
      StrictSpecializationSupport e p ∧
      StrictRelativeWageSupport e
        (specializationRelativeWage e p) ∧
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
          productionPossibilitySet e.bX e.bY LB ∧
      (∀ q : ℝ × ℝ,
        ProductionValueMaximizer
          e.aX e.aY LA p q ↔
        q = specializedProductionA e LA) ∧
      (∀ q : ℝ × ℝ,
        ProductionValueMaximizer
          e.bX e.bY LB p q ↔
        q = specializedProductionB e LB) := by
  constructor
  · intro hCA
    obtain ⟨p, s, hp, hs, ht, hf, hA, hB⟩ :=
      comparativeAdvantage_exists_consumptionExpansion
        e LA LB hLA hLB hCA
    have hsup :=
      (mutuallyBeneficialTerms_iff_strictSupport e p).mp ht
    have hw :=
      (mutuallyBeneficialTerms_iff_relativeWage e p).mp ht
    exact ⟨p, s, hp, hs, ht, hsup, hw,
      hf, hA, hB,
      fun q => specializedProductionA_unique
        e LA p (le_of_lt hLA) hsup q,
      fun q => specializedProductionB_unique
        e LB p (le_of_lt hLB) hsup q⟩
  · rintro ⟨p, _, _, _, ht, _⟩
    exact
      (comparativeAdvantage_iff_exists_termsOfTrade e).mpr
        ⟨p, ht⟩

section RegressionExamples

/-- E88: Relative wage at an interior price. -/
example :
    specializationRelativeWage phase04Economy 1 = 3 := by
  norm_num [specializationRelativeWage,
    specializationWageA, specializationWageB,
    phase04Economy]

/-- E89: Interior relative wage supports
strict specialization. -/
example :
    StrictRelativeWageSupport phase04Economy 3 := by
  norm_num [StrictRelativeWageSupport, phase04Economy]

/-- E90: Lower relative-wage endpoint. -/
example :
    WeakRelativeWageSupport phase04Economy (3 / 2) := by
  norm_num [WeakRelativeWageSupport, phase04Economy]

/-- E91: Upper relative-wage endpoint. -/
example :
    WeakRelativeWageSupport phase04Economy 6 := by
  norm_num [WeakRelativeWageSupport, phase04Economy]

/-- E92: Lower endpoint is not strict. -/
example :
    ¬ StrictRelativeWageSupport phase04Economy (3 / 2) := by
  norm_num [StrictRelativeWageSupport, phase04Economy]

/-- E93: Upper endpoint is not strict. -/
example :
    ¬ StrictRelativeWageSupport phase04Economy 6 := by
  norm_num [StrictRelativeWageSupport, phase04Economy]

/-- E94: Relative wage below the interval. -/
example :
    ¬ WeakRelativeWageSupport phase04Economy 1 := by
  norm_num [WeakRelativeWageSupport, phase04Economy]

/-- E95: Relative wage above the interval. -/
example :
    ¬ WeakRelativeWageSupport phase04Economy 7 := by
  norm_num [WeakRelativeWageSupport, phase04Economy]

end RegressionExamples

#print axioms specializationRelativeWage_pos
#print axioms relativeWage_lower_iff
#print axioms relativeWage_upper_iff
#print axioms mutuallyBeneficialTerms_iff_relativeWage
#print axioms weakMutualImportGains_iff_relativeWage
#print axioms comparativeAdvantage_iff_exists_relativeWage
#print axioms mutuallyBeneficialTerms_uniqueProduction
#print axioms comparativeAdvantage_exists_integratedSpecialization

end ComparativeAdvantage
