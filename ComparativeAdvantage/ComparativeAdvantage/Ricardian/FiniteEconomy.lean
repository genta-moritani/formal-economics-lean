import Mathlib
import ComparativeAdvantage.Ricardian.Compensation

namespace ComparativeAdvantage

open scoped BigOperators

/-!
# Phase 08A: Finite-country finite-good Ricardian production

The technology is linear in labor requirements.
Output bundles are gross outputs, not net production vectors.
-/

structure FiniteRicardianEconomy
    (C G : Type*) where
  laborCoefficient : C → G → ℝ
  laborEndowment : C → ℝ
  coefficient_pos :
    ∀ c g, 0 < laborCoefficient c g
  endowment_nonnegative :
    ∀ c, 0 ≤ laborEndowment c

noncomputable def finiteLaborRequirement
    {G : Type*} [Fintype G]
    (a q : G → ℝ) : ℝ :=
  ∑ g, a g * q g

def finiteProductionPossibilitySet
    {G : Type*} [Fintype G]
    (a : G → ℝ) (L : ℝ) : Set (G → ℝ) :=
  {q | FiniteNonnegativeBundle q ∧
       finiteLaborRequirement a q ≤ L}

def countryProductionSet
    {C G : Type*} [Fintype G]
    (e : FiniteRicardianEconomy C G)
    (c : C) : Set (G → ℝ) :=
  finiteProductionPossibilitySet
    (e.laborCoefficient c)
    (e.laborEndowment c)

noncomputable def finiteSpecializedProduction
    {G : Type*} [DecidableEq G]
    (a : G → ℝ) (L : ℝ) (g : G) :
    G → ℝ :=
  fun j => if j = g then L / a g else 0

/-- T165: Zero output is feasible. -/
theorem finiteProduction_origin
    {G : Type*} [Fintype G]
    (a : G → ℝ) (L : ℝ)
    (hL : 0 ≤ L) :
    (fun _ : G => (0 : ℝ)) ∈
      finiteProductionPossibilitySet a L := by
  change
    FiniteNonnegativeBundle
      (fun _ : G => (0 : ℝ)) ∧
    finiteLaborRequirement a
      (fun _ : G => (0 : ℝ)) ≤ L
  constructor
  · intro g
    exact le_rfl
  · simpa [finiteLaborRequirement] using hL

/-- T166: Nonnegative labor guarantees nonemptiness. -/
theorem finiteProduction_nonempty
    {G : Type*} [Fintype G]
    (a : G → ℝ) (L : ℝ)
    (hL : 0 ≤ L) :
    (finiteProductionPossibilitySet a L).Nonempty := by
  exact ⟨fun _ => 0,
    finiteProduction_origin a L hL⟩

/-- T167: Increasing labor expands feasible production. -/
theorem finiteProduction_mono_labor
    {G : Type*} [Fintype G]
    (a : G → ℝ) (L M : ℝ)
    (hLM : L ≤ M) :
    finiteProductionPossibilitySet a L ⊆
      finiteProductionPossibilitySet a M := by
  intro q hq
  exact ⟨hq.1, le_trans hq.2 hLM⟩

/-- T168: Free disposal under nonnegative coefficients. -/
theorem finiteProduction_freeDisposal
    {G : Type*} [Fintype G]
    (a q r : G → ℝ) (L : ℝ)
    (ha : ∀ g, 0 ≤ a g)
    (hq : q ∈ finiteProductionPossibilitySet a L)
    (hr : FiniteNonnegativeBundle r)
    (hle : ∀ g, r g ≤ q g) :
    r ∈ finiteProductionPossibilitySet a L := by
  refine ⟨hr, le_trans ?_ hq.2⟩
  unfold finiteLaborRequirement
  exact Finset.sum_le_sum
    (fun g _ =>
      mul_le_mul_of_nonneg_left (hle g) (ha g))

/-- T169: Capacity bound for an individual good. -/
theorem finiteProduction_goodCapacity
    {G : Type*} [Fintype G]
    (a q : G → ℝ) (L : ℝ)
    (ha : ∀ g, 0 < a g)
    (hq : q ∈ finiteProductionPossibilitySet a L)
    (g : G) :
    q g ≤ L / a g := by
  classical
  have hsingle :
      a g * q g ≤ finiteLaborRequirement a q := by
    unfold finiteLaborRequirement
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg (ha j).le (hq.1 j))
      (Finset.mem_univ g)
  apply (le_div_iff₀ (ha g)).2
  calc
    q g * a g = a g * q g := mul_comm _ _
    _ ≤ finiteLaborRequirement a q := hsingle
    _ ≤ L := hq.2

/-- T170: Complete specialization is feasible. -/
theorem finiteSpecializedProduction_feasible
    {G : Type*} [Fintype G] [DecidableEq G]
    (a : G → ℝ) (L : ℝ) (g : G)
    (ha : 0 < a g) (hL : 0 ≤ L) :
    finiteSpecializedProduction a L g ∈
      finiteProductionPossibilitySet a L := by
  constructor
  · intro j
    by_cases h : j = g
    · simp [finiteSpecializedProduction, h,
        div_nonneg hL ha.le]
    · simp [finiteSpecializedProduction, h]
  · have heq :
        finiteLaborRequirement a
          (finiteSpecializedProduction a L g) =
        a g * (L / a g) := by
      unfold finiteLaborRequirement
      simp [finiteSpecializedProduction, mul_ite]
    rw [heq]
    calc
      a g * (L / a g) =
          (L / a g) * a g := mul_comm _ _
      _ = L := div_mul_cancel₀ L ha.ne'
      _ ≤ L := le_rfl

/-- T171: Complete specialization uses all labor. -/
theorem finiteSpecializedProduction_fullLabor
    {G : Type*} [Fintype G] [DecidableEq G]
    (a : G → ℝ) (L : ℝ) (g : G)
    (ha : 0 < a g) :
    finiteLaborRequirement a
      (finiteSpecializedProduction a L g) = L := by
  have heq :
      finiteLaborRequirement a
        (finiteSpecializedProduction a L g) =
      a g * (L / a g) := by
    unfold finiteLaborRequirement
    simp [finiteSpecializedProduction, mul_ite]
  rw [heq, mul_comm]
  exact div_mul_cancel₀ L ha.ne'

/-- T172: Zero labor implies zero output. -/
theorem finiteProduction_zeroLabor
    {G : Type*} [Fintype G]
    (a q : G → ℝ)
    (ha : ∀ g, 0 < a g)
    (hq : q ∈ finiteProductionPossibilitySet a 0) :
    q = fun _ => 0 := by
  funext g
  have hu :=
    finiteProduction_goodCapacity a q 0 ha hq g
  have hl := hq.1 g
  simp only [zero_div] at hu
  exact le_antisymm hu hl

/-! ## Regression examples -/

/-- E152: Zero output with three goods. -/
example :
    (fun _ : Fin 3 => (0 : ℝ)) ∈
      finiteProductionPossibilitySet
        (fun _ => 2) 10 := by
  apply finiteProduction_origin
  norm_num

/-- E153: Nonempty four-good production set. -/
example :
    (finiteProductionPossibilitySet
      (fun _ : Fin 4 => (3 : ℝ)) 12).Nonempty := by
  apply finiteProduction_nonempty
  norm_num

/-- E154: Labor expansion. -/
example :
    finiteProductionPossibilitySet
      (fun _ : Fin 3 => (2 : ℝ)) 10 ⊆
    finiteProductionPossibilitySet
      (fun _ : Fin 3 => (2 : ℝ)) 20 := by
  apply finiteProduction_mono_labor
  norm_num

/-- E155: Specialization with three goods. -/
example :
    finiteSpecializedProduction
      (fun _ : Fin 3 => (2 : ℝ)) 12 0 ∈
    finiteProductionPossibilitySet
      (fun _ : Fin 3 => (2 : ℝ)) 12 := by
  apply finiteSpecializedProduction_feasible
  · norm_num
  · norm_num

/-- E156: Specialized output quantity. -/
example :
    finiteSpecializedProduction
      (fun _ : Fin 3 => (2 : ℝ)) 12 0 0 = 6 := by
  norm_num [finiteSpecializedProduction]

/-- E157: Nonspecialized output is zero. -/
example :
    finiteSpecializedProduction
      (fun _ : Fin 3 => (2 : ℝ)) 12 0 1 = 0 := by
  norm_num [finiteSpecializedProduction]

/-- E158: Full labor use. -/
example :
    finiteLaborRequirement
      (fun _ : Fin 3 => (2 : ℝ))
      (finiteSpecializedProduction
        (fun _ : Fin 3 => (2 : ℝ)) 12 0) = 12 := by
  apply finiteSpecializedProduction_fullLabor
  norm_num

/-- E159: Zero labor excludes positive production. -/
example
    (q : Fin 3 → ℝ)
    (hq : q ∈ finiteProductionPossibilitySet
      (fun _ => 2) 0) :
    q = fun _ => 0 := by
  apply finiteProduction_zeroLabor
    (fun _ => 2) q
  · intro g
    norm_num
  · exact hq

end ComparativeAdvantage

#print axioms ComparativeAdvantage.finiteProduction_origin
#print axioms ComparativeAdvantage.finiteProduction_nonempty
#print axioms ComparativeAdvantage.finiteProduction_mono_labor
#print axioms ComparativeAdvantage.finiteProduction_freeDisposal
#print axioms ComparativeAdvantage.finiteProduction_goodCapacity
#print axioms ComparativeAdvantage.finiteSpecializedProduction_feasible
#print axioms ComparativeAdvantage.finiteSpecializedProduction_fullLabor
#print axioms ComparativeAdvantage.finiteProduction_zeroLabor
