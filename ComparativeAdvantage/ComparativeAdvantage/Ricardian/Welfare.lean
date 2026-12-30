import Mathlib
import ComparativeAdvantage.Ricardian.PricesAndWages

namespace ComparativeAdvantage

/-!
# Consumption dominance and monotone preferences

Physical dominance is distinguished from
preference-based welfare improvement.

Preference relations are abstract binary relations.

Monotonicity is imposed only on nonnegative
consumption bundles.

No particular utility representation is required.
-/

/-- Componentwise weak dominance.
The first argument is the dominating bundle. -/
def BundleWeakDominance
    (cNew cOld : ℝ × ℝ) : Prop :=
  cOld.1 ≤ cNew.1 ∧
  cOld.2 ≤ cNew.2

/-- Componentwise strict dominance:
neither component decreases and at least
one component strictly increases. -/
def BundleStrictDominance
    (cNew cOld : ℝ × ℝ) : Prop :=
  BundleWeakDominance cNew cOld ∧
    (cOld.1 < cNew.1 ∨
      cOld.2 < cNew.2)

/-- Strict monotonicity on the nonnegative
consumption domain. -/
def StrictlyMonotonePreference
    (pref : (ℝ × ℝ) → (ℝ × ℝ) → Prop) : Prop :=
  ∀ cNew cOld : ℝ × ℝ,
    NonnegativeBundle cNew →
    NonnegativeBundle cOld →
    BundleStrictDominance cNew cOld →
    pref cNew cOld

/-- T109: Weak dominance is reflexive. -/
theorem bundleWeakDominance_refl
    (c : ℝ × ℝ) :
    BundleWeakDominance c c := by
  exact ⟨le_rfl, le_rfl⟩

/-- T110: Weak dominance is transitive. -/
theorem bundleWeakDominance_trans
    (a b c : ℝ × ℝ)
    (hab : BundleWeakDominance a b)
    (hbc : BundleWeakDominance b c) :
    BundleWeakDominance a c := by
  exact ⟨
    le_trans hbc.1 hab.1,
    le_trans hbc.2 hab.2⟩

/-- T111: Weak dominance is antisymmetric. -/
theorem bundleWeakDominance_antisymm
    (a b : ℝ × ℝ)
    (hab : BundleWeakDominance a b)
    (hba : BundleWeakDominance b a) :
    a = b := by
  apply Prod.ext
  · exact le_antisymm hba.1 hab.1
  · exact le_antisymm hba.2 hab.2

/-- T112: Strict dominance is irreflexive. -/
theorem bundleStrictDominance_irrefl
    (c : ℝ × ℝ) :
    ¬ BundleStrictDominance c c := by
  intro h
  rcases h.2 with hx | hy
  · exact (lt_irrefl c.1) hx
  · exact (lt_irrefl c.2) hy

/-- T113: Strict dominance is equivalent to
weak dominance between distinct bundles. -/
theorem bundleStrictDominance_iff_weak_ne
    (a b : ℝ × ℝ) :
    BundleStrictDominance a b ↔
      BundleWeakDominance a b ∧ a ≠ b := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro heq
    subst a
    exact bundleStrictDominance_irrefl b h
  · rintro ⟨hw, hne⟩
    refine ⟨hw, ?_⟩
    by_contra hn
    have hx : a.1 ≤ b.1 := by
      apply le_of_not_gt
      intro h
      exact hn (Or.inl h)
    have hy : a.2 ≤ b.2 := by
      apply le_of_not_gt
      intro h
      exact hn (Or.inr h)
    apply hne
    exact bundleWeakDominance_antisymm
      a b hw ⟨hx, hy⟩

/-- T114: Strict dominance is transitive. -/
theorem bundleStrictDominance_trans
    (a b c : ℝ × ℝ)
    (hab : BundleStrictDominance a b)
    (hbc : BundleStrictDominance b c) :
    BundleStrictDominance a c := by
  refine ⟨
    bundleWeakDominance_trans a b c hab.1 hbc.1,
    ?_⟩
  rcases hab.2 with hx | hy
  · exact Or.inl (lt_of_le_of_lt hbc.1.1 hx)
  · exact Or.inr (lt_of_le_of_lt hbc.1.2 hy)

/-- T115: Weak dominance preserves
nonnegative consumption. -/
theorem nonnegativeBundle_of_weakDominance
    (a b : ℝ × ℝ)
    (hb : NonnegativeBundle b)
    (h : BundleWeakDominance a b) :
    NonnegativeBundle a := by
  exact ⟨
    le_trans hb.1 h.1,
    le_trans hb.2 h.2⟩

/-- T116: Physical dominance implies strict
preference under strict monotonicity. -/
theorem strictPreference_of_bundleDominance
    (pref : (ℝ × ℝ) → (ℝ × ℝ) → Prop)
    (hm : StrictlyMonotonePreference pref)
    (cNew cOld : ℝ × ℝ)
    (hc : NonnegativeBundle cOld)
    (hd : BundleStrictDominance cNew cOld) :
    pref cNew cOld := by
  exact hm cNew cOld
    (nonnegativeBundle_of_weakDominance
      cNew cOld hc hd.1)
    hc hd

section RegressionExamples

/-- E96: Equal bundles weakly dominate. -/
example :
    BundleWeakDominance
      ((2 : ℝ), 3) (2, 3) := by
  exact bundleWeakDominance_refl _

/-- E97: Equal bundles do not strictly dominate. -/
example :
    ¬ BundleStrictDominance
      ((2 : ℝ), 3) (2, 3) := by
  exact bundleStrictDominance_irrefl _

/-- E98: An increase in X alone is sufficient. -/
example :
    BundleStrictDominance
      ((3 : ℝ), 2) (2, 2) := by
  norm_num [BundleStrictDominance,
    BundleWeakDominance]

/-- E99: An increase in Y alone is sufficient. -/
example :
    BundleStrictDominance
      ((2 : ℝ), 3) (2, 2) := by
  norm_num [BundleStrictDominance,
    BundleWeakDominance]

/-- E100: Both components increase. -/
example :
    BundleStrictDominance
      ((3 : ℝ), 3) (2, 2) := by
  norm_num [BundleStrictDominance,
    BundleWeakDominance]

/-- E101: A tradeoff is not physical dominance. -/
example :
    ¬ BundleWeakDominance
      ((3 : ℝ), 1) (2, 2) := by
  norm_num [BundleWeakDominance]

/-- E102: Strict dominance does not by itself
imply improvement under an arbitrary relation. -/
example :
    BundleStrictDominance
      ((3 : ℝ), 2) (2, 2) ∧
    ¬ ((fun _ _ : ℝ × ℝ => False)
      (3, 2) (2, 2)) := by
  norm_num [BundleStrictDominance,
    BundleWeakDominance]

/-- E103: A positive weighted sum with equal
weights provides a strictly monotone relation. -/
example :
    StrictlyMonotonePreference
      (fun a b : ℝ × ℝ =>
        b.1 + b.2 < a.1 + a.2) := by
  intro a b _ _ h
  have hx := h.1.1
  have hy := h.1.2
  rcases h.2 with hs | hs
  · linarith
  · linarith

end RegressionExamples

#print axioms bundleWeakDominance_refl
#print axioms bundleWeakDominance_trans
#print axioms bundleWeakDominance_antisymm
#print axioms bundleStrictDominance_irrefl
#print axioms bundleStrictDominance_iff_weak_ne
#print axioms bundleStrictDominance_trans
#print axioms nonnegativeBundle_of_weakDominance
#print axioms strictPreference_of_bundleDominance

end ComparativeAdvantage


namespace ComparativeAdvantage

/-!
# Constructive bilateral consumption improvement

Partial production reallocation preserves domestic
labor requirements.

Trade is physically balanced and value balanced.

The reference allocation need not maximize utility
or exhaust the domestic labor endowment.
-/

noncomputable def partialProductionA
    (e : RicardianEconomy)
    (q : ℝ × ℝ) (s : ℝ) : ℝ × ℝ :=
  (q.1 + s,
    q.2 - (e.aX / e.aY) * s)

noncomputable def partialProductionB
    (e : RicardianEconomy)
    (q : ℝ × ℝ) (p s : ℝ) : ℝ × ℝ :=
  (q.1 - (p * s * e.bY / e.bX),
    q.2 + p * s)

/-- T117: A's labor requirement is preserved. -/
theorem partialProductionA_labor
    (e : RicardianEconomy)
    (q : ℝ × ℝ) (s : ℝ) :
    e.aX * (partialProductionA e q s).1 +
      e.aY * (partialProductionA e q s).2 =
    e.aX * q.1 + e.aY * q.2 := by
  unfold partialProductionA
  dsimp
  field_simp [ne_of_gt e.aY_pos]
  ring

/-- T118: B's labor requirement is preserved. -/
theorem partialProductionB_labor
    (e : RicardianEconomy)
    (q : ℝ × ℝ) (p s : ℝ) :
    e.bX * (partialProductionB e q p s).1 +
      e.bY * (partialProductionB e q p s).2 =
    e.bX * q.1 + e.bY * q.2 := by
  unfold partialProductionB
  dsimp
  field_simp [ne_of_gt e.bX_pos]
  ring

/-- T119: A's consumption change. -/
theorem partialTrade_consumptionA
    (e : RicardianEconomy)
    (q : ℝ × ℝ) (p s : ℝ) :
    postTradeConsumption
      (partialProductionA e q s)
      (ricardianTradeVector p s) =
    (q.1,
      q.2 + (p - e.aX / e.aY) * s) := by
  apply Prod.ext
  · change q.1 + s + (-s) = q.1
    ring
  · change
      q.2 - (e.aX / e.aY) * s + p * s =
        q.2 + (p - e.aX / e.aY) * s
    ring

/-- T120: B's consumption change. -/
theorem partialTrade_consumptionB
    (e : RicardianEconomy)
    (q : ℝ × ℝ) (p s : ℝ) :
    postTradeConsumption
      (partialProductionB e q p s)
      (-ricardianTradeVector p s) =
    (q.1 + (1 - p * e.bY / e.bX) * s,
      q.2) := by
  apply Prod.ext
  · change
      q.1 - p * s * e.bY / e.bX + -(-s) =
        q.1 + (1 - p * e.bY / e.bX) * s
    ring
  · change q.2 + p * s + -(p * s) = q.2
    ring

/-- T121: A's consumption strictly dominates
its reference bundle. -/
theorem partialTrade_strictDominanceA
    (e : RicardianEconomy)
    (q : ℝ × ℝ) (p s : ℝ)
    (hp : OpportunityCostAX e < p)
    (hs : 0 < s) :
    BundleStrictDominance
      (postTradeConsumption
        (partialProductionA e q s)
        (ricardianTradeVector p s)) q := by
  rw [partialTrade_consumptionA]
  change e.aX / e.aY < p at hp
  have hg :
      0 < (p - e.aX / e.aY) * s :=
    mul_pos (sub_pos.mpr hp) hs
  exact ⟨
    ⟨le_rfl, by dsimp; linarith⟩,
    Or.inr (by dsimp; linarith)⟩

/-- T122: B's consumption strictly dominates
its reference bundle. -/
theorem partialTrade_strictDominanceB
    (e : RicardianEconomy)
    (q : ℝ × ℝ) (p s : ℝ)
    (hp : p < OpportunityCostBX e)
    (hs : 0 < s) :
    BundleStrictDominance
      (postTradeConsumption
        (partialProductionB e q p s)
        (-ricardianTradeVector p s)) q := by
  rw [partialTrade_consumptionB]
  change p < e.bX / e.bY at hp
  have h1 :=
    (lt_div_iff₀ e.bY_pos).mp hp
  have h2 :
      p * e.bY / e.bX < 1 := by
    apply (div_lt_iff₀ e.bX_pos).mpr
    linarith
  have hg :
      0 < (1 - p * e.bY / e.bX) * s :=
    mul_pos (sub_pos.mpr h2) hs
  exact ⟨
    ⟨by dsimp; linarith, le_rfl⟩,
    Or.inl (by dsimp; linarith)⟩

/-- T123: A strictly positive trade quantity
can be chosen within both production bounds. -/
theorem exists_partialTradeQuantity
    (e : RicardianEconomy)
    (qA qB : ℝ × ℝ) (p : ℝ)
    (hAy : 0 < qA.2)
    (hBx : 0 < qB.1)
    (hp : 0 < p) :
    ∃ s : ℝ, 0 < s ∧
      (e.aX / e.aY) * s ≤ qA.2 ∧
      p * s * e.bY / e.bX ≤ qB.1 := by
  let alpha : ℝ := e.aX / e.aY
  let k : ℝ := p * e.bY / e.bX

  have ha : 0 < alpha := by
    dsimp [alpha]
    exact div_pos e.aX_pos e.aY_pos

  have hk : 0 < k := by
    dsimp [k]
    exact div_pos
      (mul_pos hp e.bY_pos) e.bX_pos

  let s : ℝ :=
    min (qA.2 / alpha) (qB.1 / k) / 2

  have hm :
      0 < min (qA.2 / alpha) (qB.1 / k) :=
    lt_min
      (div_pos hAy ha)
      (div_pos hBx hk)

  have hs : 0 < s := by
    dsimp [s]
    exact div_pos hm (by norm_num)

  have hsA : s ≤ qA.2 / alpha := by
    dsimp [s]
    have h := min_le_left
      (qA.2 / alpha) (qB.1 / k)
    linarith

  have hsB : s ≤ qB.1 / k := by
    dsimp [s]
    have h := min_le_right
      (qA.2 / alpha) (qB.1 / k)
    linarith

  refine ⟨s, hs, ?_, ?_⟩

  · have h := (le_div_iff₀ ha).mp hsA
    change alpha * s ≤ qA.2
    calc
      alpha * s = s * alpha := mul_comm _ _
      _ ≤ qA.2 := h

  · have h := (le_div_iff₀ hk).mp hsB
    calc
      p * s * e.bY / e.bX = s * k := by
        dsimp [k]
        ring
      _ ≤ qB.1 := h

/-- T124: Strict comparative advantage permits
a feasible bilateral trade allocation strictly
dominating both reference consumption bundles,
provided the reference production includes
positive quantities of the respective import goods.
-/
theorem comparativeAdvantage_exists_partialTradeImprovement
    (e : RicardianEconomy)
    (LA LB : ℝ)
    (qA qB : ℝ × ℝ)
    (hA : qA ∈
      productionPossibilitySet e.aX e.aY LA)
    (hB : qB ∈
      productionPossibilitySet e.bX e.bY LB)
    (hAy : 0 < qA.2)
    (hBx : 0 < qB.1)
    (hCA : StrictComparativeAdvantageX e) :
    ∃ p s : ℝ,
      0 < p ∧ 0 < s ∧
      MutuallyBeneficialTermsOfTrade e p ∧
      FeasibleTradeAllocation e LA LB
        (partialProductionA e qA s)
        (partialProductionB e qB p s)
        (ricardianTradeVector p s)
        (-ricardianTradeVector p s) ∧
      BundleStrictDominance
        (postTradeConsumption
          (partialProductionA e qA s)
          (ricardianTradeVector p s)) qA ∧
      BundleStrictDominance
        (postTradeConsumption
          (partialProductionB e qB p s)
          (-ricardianTradeVector p s)) qB ∧
      p * (ricardianTradeVector p s).1 +
        (ricardianTradeVector p s).2 = 0 := by

  obtain ⟨p, hp⟩ :=
    (comparativeAdvantage_iff_exists_termsOfTrade e).mp
      hCA

  have hp0 : 0 < p := by
    have ha : 0 < OpportunityCostAX e := by
      change 0 < e.aX / e.aY
      exact div_pos e.aX_pos e.aY_pos
    exact lt_trans ha hp.1

  obtain ⟨s, hs, hsA, hsB⟩ :=
    exists_partialTradeQuantity
      e qA qB p hAy hBx hp0

  have hqA :
      partialProductionA e qA s ∈
        productionPossibilitySet e.aX e.aY LA := by
    refine ⟨?_, ?_, ?_⟩
    · change 0 ≤ qA.1 + s
      have hx : 0 ≤ qA.1 := hA.1
      linarith
    · change
        0 ≤ qA.2 - (e.aX / e.aY) * s
      linarith
    · rw [partialProductionA_labor]
      exact hA.2.2

  have hqB :
      partialProductionB e qB p s ∈
        productionPossibilitySet e.bX e.bY LB := by
    refine ⟨?_, ?_, ?_⟩
    · change
        0 ≤ qB.1 - p * s * e.bY / e.bX
      linarith
    · change 0 ≤ qB.2 + p * s
      have hy : 0 ≤ qB.2 := hB.2.1
      have hps := mul_pos hp0 hs
      linarith
    · rw [partialProductionB_labor]
      exact hB.2.2

  have hdA :=
    partialTrade_strictDominanceA
      e qA p s hp.1 hs

  have hdB :=
    partialTrade_strictDominanceB
      e qB p s hp.2 hs

  have hnA : NonnegativeBundle qA :=
    ⟨hA.1, hA.2.1⟩

  have hnB : NonnegativeBundle qB :=
    ⟨hB.1, hB.2.1⟩

  have hcA :=
    nonnegativeBundle_of_weakDominance
      _ qA hnA hdA.1

  have hcB :=
    nonnegativeBundle_of_weakDominance
      _ qB hnB hdB.1

  have ht :
      BilateralTradeBalanced
        (ricardianTradeVector p s)
        (-ricardianTradeVector p s) := by
    unfold BilateralTradeBalanced
    exact add_neg_cancel _

  have hf :
      FeasibleTradeAllocation e LA LB
        (partialProductionA e qA s)
        (partialProductionB e qB p s)
        (ricardianTradeVector p s)
        (-ricardianTradeVector p s) :=
    ⟨hqA, hqB, hcA, hcB, ht⟩

  exact ⟨p, s, hp0, hs, hp, hf, hdA, hdB,
    ricardianTradeVector_valueBalanced p s⟩

section RegressionExamples

/-- E104: A's production change. -/
example :
    partialProductionA phase04Economy
      (6, 2) 2 = (8, 1) := by
  norm_num [partialProductionA, phase04Economy]

/-- E105: B's production change. -/
example :
    partialProductionB phase04Economy
      (2, 6) 1 2 = (1, 8) := by
  norm_num [partialProductionB, phase04Economy]

/-- E106: A's consumption improvement. -/
example :
    postTradeConsumption
      (partialProductionA phase04Economy (6, 2) 2)
      (ricardianTradeVector 1 2) = (6, 3) := by
  norm_num [postTradeConsumption,
    partialProductionA, ricardianTradeVector,
    phase04Economy]

/-- E107: B's consumption improvement. -/
example :
    postTradeConsumption
      (partialProductionB phase04Economy (2, 6) 1 2)
      (-ricardianTradeVector 1 2) = (3, 6) := by
  norm_num [postTradeConsumption,
    partialProductionB, ricardianTradeVector,
    phase04Economy]

/-- E108: The concrete trade allocation is feasible. -/
example :
    FeasibleTradeAllocation phase04Economy 10 30
      (partialProductionA phase04Economy (6, 2) 2)
      (partialProductionB phase04Economy (2, 6) 1 2)
      (ricardianTradeVector 1 2)
      (-ricardianTradeVector 1 2) := by
  norm_num [FeasibleTradeAllocation,
    productionPossibilitySet, NonnegativeBundle,
    BilateralTradeBalanced, postTradeConsumption,
    partialProductionA, partialProductionB,
    ricardianTradeVector, phase04Economy]

/-- E109: A's consumption strictly improves. -/
example :
    BundleStrictDominance
      (postTradeConsumption
        (partialProductionA phase04Economy (6, 2) 2)
        (ricardianTradeVector 1 2))
      (6, 2) := by
  rw [partialTrade_consumptionA]
  norm_num [BundleStrictDominance,
    BundleWeakDominance, phase04Economy]

/-- E110: B's consumption strictly improves. -/
example :
    BundleStrictDominance
      (postTradeConsumption
        (partialProductionB phase04Economy (2, 6) 1 2)
        (-ricardianTradeVector 1 2))
      (2, 6) := by
  rw [partialTrade_consumptionB]
  norm_num [BundleStrictDominance,
    BundleWeakDominance, phase04Economy]

/-- E111: At the lower price endpoint,
A's consumption remains unchanged. -/
example :
    postTradeConsumption
      (partialProductionA phase04Economy (6, 2) 2)
      (ricardianTradeVector (1 / 2) 2) =
      (6, 2) := by
  rw [partialTrade_consumptionA]
  norm_num [phase04Economy]

end RegressionExamples

#print axioms partialProductionA_labor
#print axioms partialProductionB_labor
#print axioms partialTrade_consumptionA
#print axioms partialTrade_consumptionB
#print axioms partialTrade_strictDominanceA
#print axioms partialTrade_strictDominanceB
#print axioms exists_partialTradeQuantity
#print axioms comparativeAdvantage_exists_partialTradeImprovement

end ComparativeAdvantage


namespace ComparativeAdvantage

/-!
P06C: Production value, consumption budgets,
and balanced income transfers.

A transfer is an accounting redistribution of
purchasing power, not a monetary institution.
-/

def ConsumptionBudget (p I : ℝ) : Set (ℝ × ℝ) :=
  {c | NonnegativeBundle c ∧ productionValue p c ≤ I}

def BalancedIncomeTransfer (τA τB : ℝ) : Prop :=
  τA + τB = 0

/-- T125: Budget sets expand with income. -/
theorem consumptionBudget_mono
    (p I J : ℝ) (h : I ≤ J) :
    ConsumptionBudget p I ⊆ ConsumptionBudget p J := by
  intro c hc
  exact ⟨hc.1, le_trans hc.2 h⟩

/-- T126: Production value is additive. -/
theorem productionValue_add
    (p : ℝ) (q r : ℝ × ℝ) :
    productionValue p (q + r) =
      productionValue p q + productionValue p r := by
  unfold productionValue
  change p * (q.1 + r.1) + (q.2 + r.2) =
    p * q.1 + q.2 + (p * r.1 + r.2)
  ring

/-- T127: A's domestic production set is affordable
at supporting prices and specialization income. -/
theorem domesticProduction_subset_budgetA
    (e : RicardianEconomy) (L p : ℝ)
    (hs : WeakSpecializationSupport e p) :
    productionPossibilitySet e.aX e.aY L ⊆
      ConsumptionBudget p (specializationWageA e p * L) := by
  intro q hq
  exact ⟨⟨hq.1, hq.2.1⟩,
    productionValue_le_laborIncomeA e L p q hs hq⟩

/-- T128: Corresponding budget inclusion for B. -/
theorem domesticProduction_subset_budgetB
    (e : RicardianEconomy) (L p : ℝ)
    (hs : WeakSpecializationSupport e p) :
    productionPossibilitySet e.bX e.bY L ⊆
      ConsumptionBudget p (specializationWageB e * L) := by
  intro q hq
  exact ⟨⟨hq.1, hq.2.1⟩,
    productionValue_le_laborIncomeB e L p q hs hq⟩

/-- T129: Value-balanced trade preserves
the value of an individual country's bundle. -/
theorem valueBalancedTrade_preservesValue
    (p : ℝ) (q t : ℝ × ℝ)
    (ht : productionValue p t = 0) :
    productionValue p (postTradeConsumption q t) =
      productionValue p q := by
  unfold postTradeConsumption
  rw [productionValue_add, ht, add_zero]

/-- T130: Balanced transfers preserve total income. -/
theorem balancedTransfer_preservesIncome
    (IA IB τA τB : ℝ)
    (h : BalancedIncomeTransfer τA τB) :
    (IA + τA) + (IB + τB) = IA + IB := by
  unfold BalancedIncomeTransfer at h
  linarith

/-- T131: Individual budget constraints imply
an aggregate budget constraint. -/
theorem individualBudgets_imply_aggregateBudget
    (p IA IB τA τB : ℝ)
    (cA cB : ℝ × ℝ)
    (hA : cA ∈ ConsumptionBudget p (IA + τA))
    (hB : cB ∈ ConsumptionBudget p (IB + τB))
    (ht : BalancedIncomeTransfer τA τB) :
    cA + cB ∈ ConsumptionBudget p (IA + IB) := by
  change NonnegativeBundle cA ∧
    productionValue p cA ≤ IA + τA at hA
  change NonnegativeBundle cB ∧
    productionValue p cB ≤ IB + τB at hB
  change NonnegativeBundle (cA + cB) ∧
    productionValue p (cA + cB) ≤ IA + IB
  constructor
  · change 0 ≤ cA.1 + cB.1 ∧
      0 ≤ cA.2 + cB.2
    exact ⟨add_nonneg hA.1.1 hB.1.1,
      add_nonneg hA.1.2 hB.1.2⟩
  · rw [productionValue_add]
    have hsum := add_le_add hA.2 hB.2
    rw [balancedTransfer_preservesIncome
      IA IB τA τB ht] at hsum
    exact hsum

/-- T132: Physical conservation permits balanced
transfers supporting the consumption allocation
as exact budget expenditures. -/
theorem conservation_exists_balancedTransfer
    (p : ℝ) (qA qB cA cB : ℝ × ℝ)
    (hcA : NonnegativeBundle cA)
    (hcB : NonnegativeBundle cB)
    (h : cA + cB = qA + qB) :
    ∃ τA τB : ℝ,
      BalancedIncomeTransfer τA τB ∧
      productionValue p cA =
        productionValue p qA + τA ∧
      productionValue p cB =
        productionValue p qB + τB ∧
      cA ∈ ConsumptionBudget p
        (productionValue p qA + τA) ∧
      cB ∈ ConsumptionBudget p
        (productionValue p qB + τB) := by
  have hv := congrArg (productionValue p) h
  rw [productionValue_add, productionValue_add] at hv
  refine ⟨productionValue p cA - productionValue p qA,
    productionValue p cB - productionValue p qB,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold BalancedIncomeTransfer
    linarith
  · ring
  · ring
  · change NonnegativeBundle cA ∧
      productionValue p cA ≤
        productionValue p qA +
          (productionValue p cA - productionValue p qA)
    exact ⟨hcA, by linarith⟩
  · change NonnegativeBundle cB ∧
      productionValue p cB ≤
        productionValue p qB +
          (productionValue p cB - productionValue p qB)
    exact ⟨hcB, by linarith⟩

-- E112: Affordable bundle.
example : ((2, 3) : ℝ × ℝ) ∈ ConsumptionBudget 2 7 := by
  norm_num [ConsumptionBudget, NonnegativeBundle,
    productionValue]

-- E113: Unaffordable bundle.
example : ((2, 3) : ℝ × ℝ) ∉ ConsumptionBudget 2 6 := by
  norm_num [ConsumptionBudget, NonnegativeBundle,
    productionValue]

-- E114: Negative consumption is excluded.
example : ((-1, 3) : ℝ × ℝ) ∉ ConsumptionBudget 2 10 := by
  norm_num [ConsumptionBudget, NonnegativeBundle,
    productionValue]

-- E115: A balanced transfer.
example : BalancedIncomeTransfer 3 (-3) := by
  norm_num [BalancedIncomeTransfer]

-- E116: An unbalanced transfer.
example : ¬ BalancedIncomeTransfer 3 (-2) := by
  norm_num [BalancedIncomeTransfer]

-- E117: Value of a net trade vector.
example :
    productionValue 2 (ricardianTradeVector 2 3) = 0 := by
  norm_num [productionValue, ricardianTradeVector]

-- E118: Value-preserving exchange.
example :
    productionValue 2
      (postTradeConsumption (5, 0) (-2, 4)) = 10 := by
  norm_num [productionValue, postTradeConsumption]

-- E119: Exact expenditure after redistribution.
example :
    ((3, 4) : ℝ × ℝ) ∈ ConsumptionBudget 2 (8 + 2) := by
  norm_num [ConsumptionBudget, NonnegativeBundle,
    productionValue]

end ComparativeAdvantage

#print axioms ComparativeAdvantage.consumptionBudget_mono
#print axioms ComparativeAdvantage.productionValue_add
#print axioms ComparativeAdvantage.domesticProduction_subset_budgetA
#print axioms ComparativeAdvantage.domesticProduction_subset_budgetB
#print axioms ComparativeAdvantage.valueBalancedTrade_preservesValue
#print axioms ComparativeAdvantage.balancedTransfer_preservesIncome
#print axioms ComparativeAdvantage.individualBudgets_imply_aggregateBudget
#print axioms ComparativeAdvantage.conservation_exists_balancedTransfer


namespace ComparativeAdvantage

/-!
P06D: Consumer optimization and conditional welfare.

The results concern a two-country, two-good economy.
Existence of consumer optima and equilibrium is not
asserted here.
-/

def ConsumerOptimal
    (u : (ℝ × ℝ) → ℝ)
    (p I : ℝ) (c : ℝ × ℝ) : Prop :=
  c ∈ ConsumptionBudget p I ∧
    ∀ d ∈ ConsumptionBudget p I, u d ≤ u c

def WeakParetoEfficientTrade
    (e : RicardianEconomy) (LA LB : ℝ)
    (uA uB : (ℝ × ℝ) → ℝ)
    (cA cB : ℝ × ℝ) : Prop :=
  ¬ ∃ qA qB tA tB : ℝ × ℝ,
    FeasibleTradeAllocation e LA LB qA qB tA tB ∧
    uA cA < uA (postTradeConsumption qA tA) ∧
    uB cB < uB (postTradeConsumption qB tB)

/-- T133: An affordable bundle cannot strictly
improve upon a consumer optimum. -/
theorem consumerOptimal_no_strictImprovement
    (u : (ℝ × ℝ) → ℝ)
    (p I : ℝ) (c d : ℝ × ℝ)
    (hc : ConsumerOptimal u p I c)
    (hd : d ∈ ConsumptionBudget p I) :
    ¬ u c < u d := by
  exact not_lt_of_ge (hc.2 d hd)

/-- T134: A strictly preferred nonnegative bundle
must exceed the consumer's budget. -/
theorem strictlyPreferred_exceedsBudget
    (u : (ℝ × ℝ) → ℝ)
    (p I : ℝ) (c d : ℝ × ℝ)
    (hc : ConsumerOptimal u p I c)
    (hd : NonnegativeBundle d)
    (hu : u c < u d) :
    I < productionValue p d := by
  by_contra hn
  have hv : productionValue p d ≤ I :=
    le_of_not_gt hn
  have hb : d ∈ ConsumptionBudget p I :=
    ⟨hd, hv⟩
  exact (consumerOptimal_no_strictImprovement
    u p I c d hc hb) hu

/-- T135: Optimality is preserved when the budget
shrinks but the original optimum remains affordable. -/
theorem consumerOptimal_of_smallerBudget
    (u : (ℝ × ℝ) → ℝ)
    (p I J : ℝ) (c : ℝ × ℝ)
    (hc : ConsumerOptimal u p I c)
    (hJI : J ≤ I)
    (hJ : c ∈ ConsumptionBudget p J) :
    ConsumerOptimal u p J c := by
  refine ⟨hJ, ?_⟩
  intro d hd
  exact hc.2 d
    (consumptionBudget_mono p J I hJI hd)

/-- T136: Individual production maximizers bound
the aggregate production value of any alternative. -/
theorem productionMaximizers_bound_aggregateValue
    (e : RicardianEconomy) (LA LB p : ℝ)
    (qA qB rA rB : ℝ × ℝ)
    (hmA : ProductionValueMaximizer
      e.aX e.aY LA p qA)
    (hmB : ProductionValueMaximizer
      e.bX e.bY LB p qB)
    (hrA : rA ∈ productionPossibilitySet
      e.aX e.aY LA)
    (hrB : rB ∈ productionPossibilitySet
      e.bX e.bY LB) :
    productionValue p (rA + rB) ≤
      productionValue p (qA + qB) := by
  rw [productionValue_add, productionValue_add]
  exact add_le_add (hmA.2 rA hrA) (hmB.2 rB hrB)

/-- T137: Physical conservation implies
aggregate value conservation. -/
theorem physicalConservation_implies_valueConservation
    (p : ℝ) (qA qB cA cB : ℝ × ℝ)
    (h : cA + cB = qA + qB) :
    productionValue p cA + productionValue p cB =
      productionValue p qA + productionValue p qB := by
  have hv := congrArg (productionValue p) h
  rw [productionValue_add, productionValue_add] at hv
  exact hv

/-- T138: Two consumer optima cannot both be
strictly improved within their combined income. -/
theorem consumerOptima_no_jointStrictImprovement
    (uA uB : (ℝ × ℝ) → ℝ)
    (p IA IB : ℝ)
    (cA cB dA dB : ℝ × ℝ)
    (hcA : ConsumerOptimal uA p IA cA)
    (hcB : ConsumerOptimal uB p IB cB)
    (hdA : NonnegativeBundle dA)
    (hdB : NonnegativeBundle dB)
    (hv : productionValue p dA +
      productionValue p dB ≤ IA + IB) :
    ¬ (uA cA < uA dA ∧ uB cB < uB dB) := by
  rintro ⟨huA, huB⟩
  have hA := strictlyPreferred_exceedsBudget
    uA p IA cA dA hcA hdA huA
  have hB := strictlyPreferred_exceedsBudget
    uB p IB cB dB hcB hdB huB
  linarith

/-- T139: Exact expenditure determines the
individual income transfer uniquely. -/
theorem exactExpenditure_transfer_unique
    (p I τ : ℝ) (c : ℝ × ℝ) :
    productionValue p c = I + τ ↔
      τ = productionValue p c - I := by
  constructor <;> intro h <;> linarith

/-- T140: Production maximization, consumer
optimization, physical feasibility, and balanced
income transfers imply weak Pareto efficiency. -/
theorem optimizedTrade_weakParetoEfficient
    (e : RicardianEconomy) (LA LB p : ℝ)
    (uA uB : (ℝ × ℝ) → ℝ)
    (qA qB tA tB : ℝ × ℝ)
    (τA τB : ℝ)
    (hf : FeasibleTradeAllocation
      e LA LB qA qB tA tB)
    (hmA : ProductionValueMaximizer
      e.aX e.aY LA p qA)
    (hmB : ProductionValueMaximizer
      e.bX e.bY LB p qB)
    (ht : BalancedIncomeTransfer τA τB)
    (hcA : ConsumerOptimal uA p
      (productionValue p qA + τA)
      (postTradeConsumption qA tA))
    (hcB : ConsumerOptimal uB p
      (productionValue p qB + τB)
      (postTradeConsumption qB tB)) :
    WeakParetoEfficientTrade e LA LB uA uB
      (postTradeConsumption qA tA)
      (postTradeConsumption qB tB) := by
  have hcurrent :
      postTradeConsumption qA tA +
        postTradeConsumption qB tB = qA + qB :=
    aggregateConsumption_eq_production
      qA qB tA tB hf.2.2.2.2
  have _hcurrentValue :=
    physicalConservation_implies_valueConservation
      p qA qB
      (postTradeConsumption qA tA)
      (postTradeConsumption qB tB) hcurrent
  unfold WeakParetoEfficientTrade
  rintro ⟨rA, rB, sA, sB, hr, huA, huB⟩
  have hmax :=
    productionMaximizers_bound_aggregateValue
      e LA LB p qA qB rA rB
      hmA hmB hr.1 hr.2.1
  have hcon :
      postTradeConsumption rA sA +
        postTradeConsumption rB sB = rA + rB :=
    aggregateConsumption_eq_production
      rA rB sA sB hr.2.2.2.2
  have hv :=
    physicalConservation_implies_valueConservation
      p rA rB
      (postTradeConsumption rA sA)
      (postTradeConsumption rB sB) hcon
  rw [productionValue_add, productionValue_add] at hmax
  have htotal :=
    balancedTransfer_preservesIncome
      (productionValue p qA)
      (productionValue p qB)
      τA τB ht
  have hbudget :
      productionValue p (postTradeConsumption rA sA) +
        productionValue p (postTradeConsumption rB sB) ≤
      (productionValue p qA + τA) +
        (productionValue p qB + τB) := by
    linarith
  exact (consumerOptima_no_jointStrictImprovement
    uA uB p
    (productionValue p qA + τA)
    (productionValue p qB + τB)
    (postTradeConsumption qA tA)
    (postTradeConsumption qB tB)
    (postTradeConsumption rA sA)
    (postTradeConsumption rB sB)
    hcA hcB hr.2.2.1 hr.2.2.2.1 hbudget)
    ⟨huA, huB⟩

-- E120: A constant utility function has an optimum
-- at every affordable bundle.
example :
    ConsumerOptimal (fun _ => 0) 1 2 (1, 1) := by
  constructor
  · norm_num [ConsumptionBudget, NonnegativeBundle,
      productionValue]
  · intro d hd
    exact le_rfl

-- E121: An unaffordable bundle cannot be optimal.
example :
    ¬ ConsumerOptimal (fun _ => 0) 1 1 (1, 1) := by
  intro h
  have hb := h.1
  norm_num [ConsumptionBudget, NonnegativeBundle,
    productionValue] at hb

-- E122: Linear utility and a budget-exhausting optimum.
example :
    ConsumerOptimal (fun c => c.1 + c.2) 1 2 (1, 1) := by
  constructor
  · norm_num [ConsumptionBudget, NonnegativeBundle,
      productionValue]
  · intro d hd
    have hv := hd.2
    unfold productionValue at hv
    dsimp
    linarith

-- E123: A strictly inferior affordable bundle
-- is not a consumer optimum.
example :
    ¬ ConsumerOptimal (fun c => c.1 + c.2) 1 2 (0, 0) := by
  intro h
  have hb : ((1, 1) : ℝ × ℝ) ∈
      ConsumptionBudget 1 2 := by
    norm_num [ConsumptionBudget, NonnegativeBundle,
      productionValue]
  have hh := h.2 (1, 1) hb
  norm_num at hh

-- E124: Positive transfer.
example :
    productionValue 2 (3, 4) = 8 + 2 := by
  norm_num [productionValue]

-- E125: Negative transfer.
example :
    productionValue 2 (1, 2) = 6 + (-2) := by
  norm_num [productionValue]

-- E126: Aggregate expenditure after transfers.
example :
    productionValue 2 (3, 4) +
      productionValue 2 (1, 2) = 8 + 6 := by
  norm_num [productionValue]

-- E127: Transfer uniqueness in a concrete case.
example (τ : ℝ)
    (h : productionValue 2 (3, 4) = 8 + τ) :
    τ = 2 := by
  norm_num [productionValue] at h
  linarith

end ComparativeAdvantage

#print axioms ComparativeAdvantage.consumerOptimal_no_strictImprovement
#print axioms ComparativeAdvantage.strictlyPreferred_exceedsBudget
#print axioms ComparativeAdvantage.consumerOptimal_of_smallerBudget
#print axioms ComparativeAdvantage.productionMaximizers_bound_aggregateValue
#print axioms ComparativeAdvantage.physicalConservation_implies_valueConservation
#print axioms ComparativeAdvantage.consumerOptima_no_jointStrictImprovement
#print axioms ComparativeAdvantage.exactExpenditure_transfer_unique
#print axioms ComparativeAdvantage.optimizedTrade_weakParetoEfficient
