import Mathlib
import ComparativeAdvantage.Ricardian.Welfare

namespace ComparativeAdvantage

open scoped BigOperators

/-!
# P07B: Finite households, goods, and countries

This layer provides finite-dimensional accounting
foundations for trade and domestic redistribution.

No equilibrium existence theorem is assumed
or established in this section.
-/

noncomputable def finiteBundleValue
    {G : Type*} [Fintype G]
    (p x : G → ℝ) : ℝ :=
  ∑ g, p g * x g

def FiniteNonnegativeBundle
    {G : Type*} (x : G → ℝ) : Prop :=
  ∀ g, 0 ≤ x g

noncomputable def aggregateFiniteBundle
    {I G : Type*} [Fintype I]
    (x : I → G → ℝ) : G → ℝ :=
  fun g => ∑ i, x i g

noncomputable def countryTotal
    {I C : Type*} [Fintype I]
    [DecidableEq C]
    (country : I → C)
    (v : I → ℝ) (c : C) : ℝ :=
  ∑ i, if country i = c then v i else 0

def DomesticBalancedTransfers
    {I C : Type*} [Fintype I]
    [DecidableEq C]
    (country : I → C)
    (transfer : I → ℝ) : Prop :=
  ∀ c, countryTotal country transfer c = 0

def GlobalBalancedTransfers
    {I : Type*} [Fintype I]
    (transfer : I → ℝ) : Prop :=
  ∑ i, transfer i = 0

/-- T141: Value is additive over finite bundles. -/
theorem finiteBundleValue_add
    {G : Type*} [Fintype G]
    (p x y : G → ℝ) :
    finiteBundleValue p (fun g => x g + y g) =
      finiteBundleValue p x +
        finiteBundleValue p y := by
  unfold finiteBundleValue
  simp only [mul_add, Finset.sum_add_distrib]

/-- T142: Nonnegative prices and quantities
imply nonnegative bundle value. -/
theorem finiteBundleValue_nonnegative
    {G : Type*} [Fintype G]
    (p x : G → ℝ)
    (hp : FiniteNonnegativeBundle p)
    (hx : FiniteNonnegativeBundle x) :
    0 ≤ finiteBundleValue p x := by
  unfold finiteBundleValue
  exact Finset.sum_nonneg
    (fun g _ => mul_nonneg (hp g) (hx g))

/-- T143: Bundle value is monotone under
nonnegative prices. -/
theorem finiteBundleValue_mono
    {G : Type*} [Fintype G]
    (p x y : G → ℝ)
    (hp : FiniteNonnegativeBundle p)
    (hxy : ∀ g, x g ≤ y g) :
    finiteBundleValue p x ≤
      finiteBundleValue p y := by
  unfold finiteBundleValue
  exact Finset.sum_le_sum
    (fun g _ =>
      mul_le_mul_of_nonneg_left
        (hxy g) (hp g))

/-- T144: Aggregate bundle value equals the sum
of individual bundle values. -/
theorem finiteBundleValue_aggregate
    {I G : Type*}
    [Fintype I] [Fintype G]
    (p : G → ℝ)
    (x : I → G → ℝ) :
    finiteBundleValue p (aggregateFiniteBundle x) =
      ∑ i, finiteBundleValue p (x i) := by
  unfold finiteBundleValue aggregateFiniteBundle
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- T145: Partitioning households by country
preserves the aggregate value. -/
theorem countryTotals_sum
    {I C : Type*}
    [Fintype I] [Fintype C]
    [DecidableEq C]
    (country : I → C)
    (v : I → ℝ) :
    ∑ c, countryTotal country v c =
      ∑ i, v i := by
  unfold countryTotal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp

/-- T146: Domestic balance implies global balance. -/
theorem domesticBalance_implies_globalBalance
    {I C : Type*}
    [Fintype I] [Fintype C]
    [DecidableEq C]
    (country : I → C)
    (transfer : I → ℝ)
    (h : DomesticBalancedTransfers
      country transfer) :
    GlobalBalancedTransfers transfer := by
  unfold GlobalBalancedTransfers
  rw [← countryTotals_sum country transfer]
  exact Finset.sum_eq_zero (fun c _ => h c)

/-- T147: Domestic transfers preserve the total
income of every country. -/
theorem domesticBalance_preserves_countryIncome
    {I C : Type*}
    [Fintype I] [DecidableEq C]
    (country : I → C)
    (income transfer : I → ℝ)
    (h : DomesticBalancedTransfers
      country transfer)
    (c : C) :
    countryTotal country
      (fun i => income i + transfer i) c =
        countryTotal country income c := by
  have hc := h c
  unfold countryTotal at hc ⊢
  calc
    (∑ i, if country i = c
      then income i + transfer i else 0) =
      ∑ i,
        ((if country i = c then income i else 0) +
         (if country i = c then transfer i else 0)) := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases he : country i = c
          · simp [he]
          · simp [he]
    _ = (∑ i, if country i = c
          then income i else 0) +
        (∑ i, if country i = c
          then transfer i else 0) := by
            rw [Finset.sum_add_distrib]
    _ = _ := by rw [hc, add_zero]

/-- T148: Domestic transfers preserve total
world income. -/
theorem domesticBalance_preserves_worldIncome
    {I C : Type*}
    [Fintype I] [Fintype C]
    [DecidableEq C]
    (country : I → C)
    (income transfer : I → ℝ)
    (h : DomesticBalancedTransfers
      country transfer) :
    (∑ i, (income i + transfer i)) =
      ∑ i, income i := by
  have hg :=
    domesticBalance_implies_globalBalance
      country transfer h
  unfold GlobalBalancedTransfers at hg
  rw [Finset.sum_add_distrib, hg, add_zero]

section RegressionExamples

private def phase07Country
    (i : Fin 4) : Fin 2 :=
  if i.val < 2 then 0 else 1

private def phase07DomesticTransfer
    (i : Fin 4) : ℝ :=
  if i.val = 0 then 3
  else if i.val = 1 then -3
  else if i.val = 2 then 2
  else -2

private def phase07CrossBorderTransfer
    (i : Fin 4) : ℝ :=
  if i.val = 0 then 3
  else if i.val = 2 then -3
  else 0

-- E128: Value of a two-good bundle.
example :
    finiteBundleValue
      (fun g : Fin 2 =>
        if g.val = 0 then 2 else 1)
      (fun g : Fin 2 =>
        if g.val = 0 then 3 else 4) = 10 := by
  norm_num [finiteBundleValue, Fin.sum_univ_succ]

-- E129: Value of a three-good bundle.
example :
    finiteBundleValue
      (fun _ : Fin 3 => 2)
      (fun _ : Fin 3 => 4) = 24 := by
  norm_num [finiteBundleValue, Fin.sum_univ_succ]

-- E130: Aggregate quantities across three households.
example :
    aggregateFiniteBundle
      (fun (_ : Fin 3) (_ : Fin 2) => 2) 0 = 6 := by
  norm_num [aggregateFiniteBundle, Fin.sum_univ_succ]

-- E131: Country A's net transfer is zero.
example :
    countryTotal phase07Country
      phase07DomesticTransfer 0 = 0 := by
  norm_num [countryTotal, phase07Country,
    phase07DomesticTransfer, Fin.sum_univ_succ]

-- E132: Country B's net transfer is zero.
example :
    countryTotal phase07Country
      phase07DomesticTransfer 1 = 0 := by
  norm_num [countryTotal, phase07Country,
    phase07DomesticTransfer, Fin.sum_univ_succ]

-- E133: Domestic balance holds for both countries.
example :
    DomesticBalancedTransfers
      phase07Country phase07DomesticTransfer := by
  intro c
  fin_cases c <;>
    norm_num [countryTotal, phase07Country,
      phase07DomesticTransfer, Fin.sum_univ_succ]

-- E134: Cross-border transfers can be globally balanced.
example :
    GlobalBalancedTransfers
      phase07CrossBorderTransfer := by
  norm_num [GlobalBalancedTransfers,
    phase07CrossBorderTransfer, Fin.sum_univ_succ]

-- E135: Global balance does not imply domestic balance.
example :
    ¬ DomesticBalancedTransfers
      phase07Country phase07CrossBorderTransfer := by
  intro h
  have hc := h 0
  norm_num [countryTotal, phase07Country,
    phase07CrossBorderTransfer,
    Fin.sum_univ_succ] at hc

end RegressionExamples

end ComparativeAdvantage

#print axioms ComparativeAdvantage.finiteBundleValue_add
#print axioms ComparativeAdvantage.finiteBundleValue_nonnegative
#print axioms ComparativeAdvantage.finiteBundleValue_mono
#print axioms ComparativeAdvantage.finiteBundleValue_aggregate
#print axioms ComparativeAdvantage.countryTotals_sum
#print axioms ComparativeAdvantage.domesticBalance_implies_globalBalance
#print axioms ComparativeAdvantage.domesticBalance_preserves_countryIncome
#print axioms ComparativeAdvantage.domesticBalance_preserves_worldIncome


namespace ComparativeAdvantage

open scoped BigOperators

/-!
# P07C: Constructive compensation in a small open economy

The compensation mechanism is conditional on
aggregate income covering the reference expenditure.

Household utility maximization is treated separately.
Existence of household optima is not established here.
-/

noncomputable def finiteIncomeSurplus
    {I : Type*} [Fintype I]
    (income expenditure : I → ℝ) : ℝ :=
  (∑ i, income i) - ∑ i, expenditure i

noncomputable def equalSurplusTransfer
    {I : Type*} [Fintype I]
    (income expenditure : I → ℝ)
    (i : I) : ℝ :=
  expenditure i - income i +
    finiteIncomeSurplus income expenditure /
      (Fintype.card I : ℝ)

def FiniteConsumptionBudget
    {G : Type*} [Fintype G]
    (p : G → ℝ) (income : ℝ)
    (x : G → ℝ) : Prop :=
  FiniteNonnegativeBundle x ∧
    finiteBundleValue p x ≤ income

def FiniteUtilityMaximizer
    {G : Type*} [Fintype G]
    (u : (G → ℝ) → ℝ)
    (p : G → ℝ) (income : ℝ)
    (x : G → ℝ) : Prop :=
  FiniteConsumptionBudget p income x ∧
    ∀ y, FiniteConsumptionBudget p income y →
      u y ≤ u x

/-- T149: Aggregate expenditure coverage implies
nonnegative aggregate surplus. -/
theorem finiteIncomeSurplus_nonnegative
    {I : Type*} [Fintype I]
    (income expenditure : I → ℝ)
    (h : (∑ i, expenditure i) ≤
      ∑ i, income i) :
    0 ≤ finiteIncomeSurplus income expenditure := by
  unfold finiteIncomeSurplus
  exact sub_nonneg.mpr h

/-- T150: The constructive transfer is balanced. -/
theorem equalSurplusTransfer_balanced
    {I : Type*} [Fintype I] [Nonempty I]
    (income expenditure : I → ℝ) :
    GlobalBalancedTransfers
      (equalSurplusTransfer income expenditure) := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast
      (ne_of_gt (Fintype.card_pos (α := I)))
  unfold GlobalBalancedTransfers equalSurplusTransfer
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  unfold finiteIncomeSurplus
  field_simp [hn]
  ring

/-- T151: Post-transfer income equals reference
expenditure plus the equal share of surplus. -/
theorem equalSurplusTransfer_income
    {I : Type*} [Fintype I]
    (income expenditure : I → ℝ)
    (i : I) :
    income i +
      equalSurplusTransfer income expenditure i =
        expenditure i +
          finiteIncomeSurplus income expenditure /
            (Fintype.card I : ℝ) := by
  unfold equalSurplusTransfer
  ring

/-- T152: Aggregate coverage is necessary and
sufficient for balanced compensation. -/
theorem aggregateCoverage_iff_balancedCompensation
    {I : Type*} [Fintype I] [Nonempty I]
    (income expenditure : I → ℝ) :
    ((∑ i, expenditure i) ≤ ∑ i, income i) ↔
      ∃ transfer : I → ℝ,
        GlobalBalancedTransfers transfer ∧
        ∀ i, expenditure i ≤
          income i + transfer i := by
  constructor
  · intro h
    refine ⟨equalSurplusTransfer income expenditure,
      equalSurplusTransfer_balanced income expenditure,
      ?_⟩
    intro i
    rw [equalSurplusTransfer_income]
    have hs :=
      finiteIncomeSurplus_nonnegative
        income expenditure h
    have hn : 0 ≤ (Fintype.card I : ℝ) := by
      positivity
    have hd := div_nonneg hs hn
    linarith
  · rintro ⟨transfer, hb, hc⟩
    have hsum :
        (∑ i, expenditure i) ≤
          ∑ i, (income i + transfer i) :=
      Finset.sum_le_sum (fun i _ => hc i)
    unfold GlobalBalancedTransfers at hb
    rw [Finset.sum_add_distrib, hb, add_zero] at hsum
    exact hsum

/-- T153: Strict aggregate surplus permits
strict budget expansion for every household. -/
theorem strictAggregateSurplus_exists_compensation
    {I : Type*} [Fintype I] [Nonempty I]
    (income expenditure : I → ℝ)
    (h : (∑ i, expenditure i) <
      ∑ i, income i) :
    ∃ transfer : I → ℝ,
      GlobalBalancedTransfers transfer ∧
      ∀ i, expenditure i <
        income i + transfer i := by
  refine ⟨equalSurplusTransfer income expenditure,
    equalSurplusTransfer_balanced income expenditure,
    ?_⟩
  intro i
  rw [equalSurplusTransfer_income]
  have hs : 0 <
      finiteIncomeSurplus income expenditure := by
    unfold finiteIncomeSurplus
    exact sub_pos.mpr h
  have hn : 0 < (Fintype.card I : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := I))
  have hd := div_pos hs hn
  linarith

/-- T154: Increasing income expands the budget set. -/
theorem finiteConsumptionBudget_mono
    {G : Type*} [Fintype G]
    (p : G → ℝ) (m n : ℝ)
    (h : m ≤ n)
    (x : G → ℝ)
    (hx : FiniteConsumptionBudget p m x) :
    FiniteConsumptionBudget p n x := by
  exact ⟨hx.1, le_trans hx.2 h⟩

/-- T155: An affordable reference bundle cannot
yield greater utility than a utility maximizer. -/
theorem finiteUtilityMaximizer_reference
    {G : Type*} [Fintype G]
    (u : (G → ℝ) → ℝ)
    (p : G → ℝ) (income : ℝ)
    (reference optimum : G → ℝ)
    (hr : FiniteConsumptionBudget
      p income reference)
    (ho : FiniteUtilityMaximizer
      u p income optimum) :
    u reference ≤ u optimum := by
  exact ho.2 reference hr

/-- T156: Conditional small-open-economy
compensation and welfare theorem.

The aggregate resource-value inequality and
existence of household optima are explicit
hypotheses, not implicit existence axioms.
-/
theorem smallOpenEconomy_exists_welfareCompensation
    {I G : Type*}
    [Fintype I] [Nonempty I] [Fintype G]
    (p : G → ℝ)
    (income : I → ℝ)
    (reference : I → G → ℝ)
    (u : I → (G → ℝ) → ℝ)
    (hr : ∀ i, FiniteNonnegativeBundle
      (reference i))
    (hcoverage :
      (∑ i, finiteBundleValue p (reference i)) ≤
        ∑ i, income i)
    (hopt : ∀ i m,
      FiniteConsumptionBudget p m (reference i) →
        ∃ x, FiniteUtilityMaximizer
          (u i) p m x) :
    ∃ (transfer : I → ℝ) (x : I → G → ℝ),
      GlobalBalancedTransfers transfer ∧
      (∀ i, FiniteUtilityMaximizer
        (u i) p (income i + transfer i) (x i)) ∧
      (∀ i, u i (reference i) ≤ u i (x i)) := by
  obtain ⟨transfer, hb, hc⟩ :=
    (aggregateCoverage_iff_balancedCompensation
      income
      (fun i => finiteBundleValue p (reference i))).mp
        hcoverage
  have href : ∀ i,
      FiniteConsumptionBudget p
        (income i + transfer i) (reference i) :=
    fun i => ⟨hr i, hc i⟩
  have hex : ∀ i, ∃ x,
      FiniteUtilityMaximizer (u i) p
        (income i + transfer i) x :=
    fun i => hopt i _ (href i)
  choose x hx using hex
  refine ⟨transfer, x, hb, hx, ?_⟩
  intro i
  exact finiteUtilityMaximizer_reference
    (u i) p (income i + transfer i)
    (reference i) (x i) (href i) (hx i)

section P07CRegression

private def phase07CIncome
    (i : Fin 2) : ℝ :=
  if i.val = 0 then 2 else 10

private def phase07CExpenditure
    (_ : Fin 2) : ℝ := 5

private def phase07CDeficitIncome
    (_ : Fin 2) : ℝ := 4

-- E136: Aggregate surplus equals two.
example :
    finiteIncomeSurplus
      phase07CIncome phase07CExpenditure = 2 := by
  norm_num [finiteIncomeSurplus,
    phase07CIncome, phase07CExpenditure,
    Fin.sum_univ_succ]

-- E137: First household receives four.
example :
    equalSurplusTransfer
      phase07CIncome phase07CExpenditure 0 = 4 := by
  norm_num [equalSurplusTransfer,
    finiteIncomeSurplus, phase07CIncome,
    phase07CExpenditure, Fin.sum_univ_succ]

-- E138: Second household pays four.
example :
    equalSurplusTransfer
      phase07CIncome phase07CExpenditure 1 = -4 := by
  norm_num [equalSurplusTransfer,
    finiteIncomeSurplus, phase07CIncome,
    phase07CExpenditure, Fin.sum_univ_succ]

-- E139: The constructed transfer is balanced.
example :
    GlobalBalancedTransfers
      (equalSurplusTransfer
        phase07CIncome phase07CExpenditure) := by
  exact equalSurplusTransfer_balanced _ _

-- E140: Both households receive income six.
example :
    ∀ i : Fin 2,
      phase07CIncome i +
        equalSurplusTransfer phase07CIncome
          phase07CExpenditure i = 6 := by
  intro i
  rw [equalSurplusTransfer_income]
  norm_num [finiteIncomeSurplus,
    phase07CIncome, phase07CExpenditure,
    Fin.sum_univ_succ]

-- E141: A deficit rules out balanced compensation.
example :
    ¬ ∃ transfer : Fin 2 → ℝ,
      GlobalBalancedTransfers transfer ∧
      ∀ i, phase07CExpenditure i ≤
        phase07CDeficitIncome i + transfer i := by
  intro h
  have hc :=
    (aggregateCoverage_iff_balancedCompensation
      phase07CDeficitIncome phase07CExpenditure).mpr h
  norm_num [phase07CDeficitIncome,
    phase07CExpenditure, Fin.sum_univ_succ] at hc

-- E142: Zero aggregate surplus gives exact coverage.
example :
    ∀ i : Fin 2,
      phase07CExpenditure i +
        equalSurplusTransfer phase07CExpenditure
          phase07CExpenditure i =
            phase07CExpenditure i := by
  intro i
  rw [equalSurplusTransfer_income]
  simp [finiteIncomeSurplus]

-- E143: A concrete reference bundle is affordable.
example :
    FiniteConsumptionBudget
      (fun _ : Fin 2 => 1) 6
      (fun _ : Fin 2 => 3) := by
  constructor
  · intro g
    norm_num
  · norm_num [finiteBundleValue, Fin.sum_univ_succ]

end P07CRegression

end ComparativeAdvantage

#print axioms ComparativeAdvantage.finiteIncomeSurplus_nonnegative
#print axioms ComparativeAdvantage.equalSurplusTransfer_balanced
#print axioms ComparativeAdvantage.equalSurplusTransfer_income
#print axioms ComparativeAdvantage.aggregateCoverage_iff_balancedCompensation
#print axioms ComparativeAdvantage.strictAggregateSurplus_exists_compensation
#print axioms ComparativeAdvantage.finiteConsumptionBudget_mono
#print axioms ComparativeAdvantage.finiteUtilityMaximizer_reference
#print axioms ComparativeAdvantage.smallOpenEconomy_exists_welfareCompensation


namespace ComparativeAdvantage

open scoped BigOperators

/-!
# Phase 07D: Production value and compensation resources

The results connect feasible reference production,
value-maximizing production, and balanced compensation.

These are conditional results in a standalone model.
They do not establish general-equilibrium existence.
-/

/-- A finite collection of household reference
expenditures can be covered by production income. -/
def ProductionIncomeCoverage
    {H : Type*} [Fintype H]
    (income expenditure : H → ℝ)
    (outputValue : ℝ) : Prop :=
  (∑ h, income h) = outputValue ∧
  (∑ h, expenditure h) ≤ outputValue

/-- T157: A production value maximizer covers
the value of any feasible reference output. -/
theorem productionMaximizer_covers_reference
    (aX aY L p : ℝ)
    (q r : ℝ × ℝ)
    (hm : ProductionValueMaximizer aX aY L p q)
    (hr : r ∈ productionPossibilitySet aX aY L) :
    productionValue p r ≤ productionValue p q := by
  exact hm.2 r hr

/-- T158: Under weak specialization support,
country A can cover any feasible reference output. -/
theorem specializedIncome_covers_referenceA
    (e : RicardianEconomy)
    (L p : ℝ)
    (r : ℝ × ℝ)
    (hs : WeakSpecializationSupport e p)
    (hr : r ∈ productionPossibilitySet e.aX e.aY L) :
    productionValue p r ≤ specializationWageA e p * L := by
  exact productionValue_le_laborIncomeA e L p r hs hr

/-- T159: The corresponding result for country B. -/
theorem specializedIncome_covers_referenceB
    (e : RicardianEconomy)
    (L p : ℝ)
    (r : ℝ × ℝ)
    (hs : WeakSpecializationSupport e p)
    (hr : r ∈ productionPossibilitySet e.bX e.bY L) :
    productionValue p r ≤ specializationWageB e * L := by
  exact productionValue_le_laborIncomeB e L p r hs hr

/-- T160: Finite household expenditure is covered
when reference expenditure equals reference output
value and income equals maximized output value. -/
theorem productionMaximizer_implies_incomeCoverage
    {H : Type*} [Fintype H]
    (aX aY L p : ℝ)
    (q r : ℝ × ℝ)
    (income expenditure : H → ℝ)
    (hm : ProductionValueMaximizer aX aY L p q)
    (hr : r ∈ productionPossibilitySet aX aY L)
    (hi : (∑ h, income h) = productionValue p q)
    (he : (∑ h, expenditure h) = productionValue p r) :
    ProductionIncomeCoverage income expenditure
      (productionValue p q) := by
  refine ⟨hi, ?_⟩
  rw [he]
  exact hm.2 r hr

/-- T161: Production income coverage implies
aggregate household expenditure coverage. -/
theorem productionIncomeCoverage_aggregate
    {H : Type*} [Fintype H]
    (income expenditure : H → ℝ)
    (v : ℝ)
    (hc : ProductionIncomeCoverage income expenditure v) :
    (∑ h, expenditure h) ≤ (∑ h, income h) := by
  rw [hc.1]
  exact hc.2

/-- T162: Construct balanced compensation directly
from production income coverage. -/
theorem productionIncomeCoverage_exists_compensation
    {H : Type*} [Fintype H] [Nonempty H]
    (income expenditure : H → ℝ)
    (v : ℝ)
    (hc : ProductionIncomeCoverage income expenditure v) :
    ∃ transfer : H → ℝ,
      (∑ h, transfer h) = 0 ∧
      ∀ h, expenditure h ≤ income h + transfer h := by
  classical
  let surplus : ℝ :=
    (∑ h, income h) - (∑ h, expenditure h)
  have hs : 0 ≤ surplus := by
    dsimp [surplus]
    exact sub_nonneg.mpr
      (productionIncomeCoverage_aggregate
        income expenditure v hc)
  have hn : (Fintype.card H : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  let transfer : H → ℝ :=
    fun h => expenditure h - income h +
      surplus / (Fintype.card H : ℝ)
  refine ⟨transfer, ?_, ?_⟩
  · dsimp [transfer]
    rw [Finset.sum_add_distrib,
      Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    dsimp [surplus]
    field_simp [hn]
    ring
  · intro h
    have hd : 0 ≤ surplus / (Fintype.card H : ℝ) :=
      div_nonneg hs (by positivity)
    dsimp [transfer]
    linarith

/-- T163: The production maximization condition
provides sufficient resources for balanced
household compensation. -/
theorem productionMaximizer_exists_compensation
    {H : Type*} [Fintype H] [Nonempty H]
    (aX aY L p : ℝ)
    (q r : ℝ × ℝ)
    (income expenditure : H → ℝ)
    (hm : ProductionValueMaximizer aX aY L p q)
    (hr : r ∈ productionPossibilitySet aX aY L)
    (hi : (∑ h, income h) = productionValue p q)
    (he : (∑ h, expenditure h) = productionValue p r) :
    ∃ transfer : H → ℝ,
      (∑ h, transfer h) = 0 ∧
      ∀ h, expenditure h ≤ income h + transfer h := by
  exact productionIncomeCoverage_exists_compensation
    income expenditure (productionValue p q)
    (productionMaximizer_implies_incomeCoverage
      aX aY L p q r income expenditure hm hr hi he)

/-- T164: Both Ricardian countries can independently
cover their feasible reference production values
at mutually beneficial terms of trade. -/
theorem mutuallyBeneficialTerms_covers_bothReferences
    (e : RicardianEconomy)
    (LA LB p : ℝ)
    (rA rB : ℝ × ℝ)
    (ht : MutuallyBeneficialTermsOfTrade e p)
    (hrA : rA ∈ productionPossibilitySet e.aX e.aY LA)
    (hrB : rB ∈ productionPossibilitySet e.bX e.bY LB) :
    productionValue p rA ≤ specializationWageA e p * LA ∧
    productionValue p rB ≤ specializationWageB e * LB := by
  have hstrict :=
    (mutuallyBeneficialTerms_iff_strictSupport e p).mp ht
  have hweak : WeakSpecializationSupport e p :=
    ⟨hstrict.1, hstrict.2.1,
      le_of_lt hstrict.2.2.1,
      le_of_lt hstrict.2.2.2⟩
  exact ⟨
    specializedIncome_covers_referenceA e LA p rA hweak hrA,
    specializedIncome_covers_referenceB e LB p rB hweak hrB
  ⟩

/-! ## Regression examples -/

/-- E144: Aggregate income covers expenditure. -/
example :
    ProductionIncomeCoverage
      (fun _ : Fin 2 => (5 : ℝ))
      (fun _ : Fin 2 => (4 : ℝ)) 10 := by
  norm_num [ProductionIncomeCoverage, Fin.sum_univ_two]

/-- E145: Exact coverage is sufficient. -/
example :
    ProductionIncomeCoverage
      (fun _ : Fin 2 => (5 : ℝ))
      (fun _ : Fin 2 => (5 : ℝ)) 10 := by
  norm_num [ProductionIncomeCoverage, Fin.sum_univ_two]

/-- E146: Insufficient income fails coverage. -/
example :
    ¬ ProductionIncomeCoverage
      (fun _ : Fin 2 => (4 : ℝ))
      (fun _ : Fin 2 => (5 : ℝ)) 8 := by
  norm_num [ProductionIncomeCoverage, Fin.sum_univ_two]

/-- E147: Income must equal the output value. -/
example :
    ¬ ProductionIncomeCoverage
      (fun _ : Fin 2 => (5 : ℝ))
      (fun _ : Fin 2 => (4 : ℝ)) 11 := by
  norm_num [ProductionIncomeCoverage, Fin.sum_univ_two]

/-- E148: Zero income and zero expenditure. -/
example :
    ProductionIncomeCoverage
      (fun _ : Fin 2 => (0 : ℝ))
      (fun _ : Fin 2 => (0 : ℝ)) 0 := by
  norm_num [ProductionIncomeCoverage, Fin.sum_univ_two]

/-- E149: Positive aggregate surplus permits
balanced compensation. -/
example :
    ∃ transfer : Fin 2 → ℝ,
      (∑ h, transfer h) = 0 ∧
      ∀ h, (4 : ℝ) ≤ 5 + transfer h := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · simp
  · intro h
    norm_num

/-- E150: Unequal incomes can be compensated. -/
example :
    ∃ transfer : Fin 2 → ℝ,
      (∑ h, transfer h) = 0 ∧
      ∀ h, (5 : ℝ) ≤
        (if h = 0 then 2 else 8) + transfer h := by
  refine ⟨fun h => if h = 0 then 3 else -3, ?_, ?_⟩
  · norm_num [Fin.sum_univ_two]
  · intro h
    by_cases hh : h = 0 <;> norm_num [hh]

/-- E151: A single household needs no transfer
when its income covers reference expenditure. -/
example :
    ∃ transfer : Fin 1 → ℝ,
      (∑ h, transfer h) = 0 ∧
      ∀ h, (4 : ℝ) ≤ 5 + transfer h := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · simp
  · intro h
    norm_num

#print axioms productionMaximizer_covers_reference
#print axioms specializedIncome_covers_referenceA
#print axioms specializedIncome_covers_referenceB
#print axioms productionMaximizer_implies_incomeCoverage
#print axioms productionIncomeCoverage_aggregate
#print axioms productionIncomeCoverage_exists_compensation
#print axioms productionMaximizer_exists_compensation
#print axioms mutuallyBeneficialTerms_covers_bothReferences

end ComparativeAdvantage
