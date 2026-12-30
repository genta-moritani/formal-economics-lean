import Mathlib
import ComparativeAdvantage.Ricardian.InternationalCosts

namespace ComparativeAdvantage

open scoped BigOperators

/-!
# P08C: Finite-good production value maximization

Prices are given.
Labor is the sole productive input.
The existence results concern production optimization,
not general equilibrium or international market clearing.
-/

noncomputable def finiteLaborReturn
    {G : Type*}
    (a p : G → ℝ) (g : G) : ℝ :=
  p g / a g

def FiniteProductionValueMaximizer
    {G : Type*} [Fintype G]
    (a p : G → ℝ) (L : ℝ)
    (q : G → ℝ) : Prop :=
  q ∈ finiteProductionPossibilitySet a L ∧
  ∀ r ∈ finiteProductionPossibilitySet a L,
    finiteBundleValue p r ≤ finiteBundleValue p q

-- T181
theorem finiteLaborReturn_pos
    {G : Type*}
    (a p : G → ℝ) (g : G)
    (ha : 0 < a g) (hp : 0 < p g) :
    0 < finiteLaborReturn a p g := by
  exact div_pos hp ha

-- T182
theorem finiteLaborReturn_le_iff
    {G : Type*}
    (a p : G → ℝ) (g : G)
    (w : ℝ) (ha : 0 < a g) :
    finiteLaborReturn a p g ≤ w ↔
      p g ≤ w * a g := by
  unfold finiteLaborReturn
  exact div_le_iff₀ ha

-- T183
theorem finiteProductionValue_le_laborReturn
    {G : Type*} [Fintype G]
    (a p q : G → ℝ) (L w : ℝ)
    (hw : 0 ≤ w)
    (hs : ∀ g, p g ≤ w * a g)
    (hq : q ∈ finiteProductionPossibilitySet a L) :
    finiteBundleValue p q ≤ w * L := by
  calc
    finiteBundleValue p q
        ≤ ∑ g, (w * a g) * q g := by
          unfold finiteBundleValue
          exact Finset.sum_le_sum
            (fun g _ =>
              mul_le_mul_of_nonneg_right
                (hs g) (hq.1 g))
    _ = w * finiteLaborRequirement a q := by
          unfold finiteLaborRequirement
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro g _
          ring
    _ ≤ w * L :=
          mul_le_mul_of_nonneg_left hq.2 hw

-- T184
theorem finiteSpecializedProduction_value
    {G : Type*} [Fintype G] [DecidableEq G]
    (a p : G → ℝ) (L : ℝ) (g : G) :
    finiteBundleValue p
      (finiteSpecializedProduction a L g) =
      finiteLaborReturn a p g * L := by
  have heq :
      finiteBundleValue p
        (finiteSpecializedProduction a L g) =
        p g * (L / a g) := by
    unfold finiteBundleValue
    simp [finiteSpecializedProduction, mul_ite]
  rw [heq]
  unfold finiteLaborReturn
  ring

-- T185
theorem finiteSpecializedProduction_maximizes
    {G : Type*} [Fintype G] [DecidableEq G]
    (a p : G → ℝ) (L : ℝ) (g : G)
    (ha : ∀ j, 0 < a j)
    (hp : 0 ≤ p g)
    (hL : 0 ≤ L)
    (hmax : ∀ j,
      finiteLaborReturn a p j ≤
        finiteLaborReturn a p g) :
    FiniteProductionValueMaximizer a p L
      (finiteSpecializedProduction a L g) := by
  refine ⟨
    finiteSpecializedProduction_feasible
      a L g (ha g) hL, ?_⟩
  intro q hq
  have hw : 0 ≤ finiteLaborReturn a p g :=
    div_nonneg hp (ha g).le
  have hs : ∀ j,
      p j ≤ finiteLaborReturn a p g * a j := by
    intro j
    exact
      (finiteLaborReturn_le_iff
        a p j (finiteLaborReturn a p g)
        (ha j)).mp (hmax j)
  rw [finiteSpecializedProduction_value]
  exact finiteProductionValue_le_laborReturn
    a p q L (finiteLaborReturn a p g)
    hw hs hq

-- T186
theorem exists_maximalFiniteLaborReturn
    {G : Type*} [Fintype G] [Nonempty G]
    (a p : G → ℝ) :
    ∃ g : G, ∀ j : G,
      finiteLaborReturn a p j ≤
        finiteLaborReturn a p g := by
  classical
  obtain ⟨g, _, hg⟩ :=
    Finset.exists_max_image
      (Finset.univ : Finset G)
      (finiteLaborReturn a p)
      Finset.univ_nonempty
  exact ⟨g, fun j => hg j (Finset.mem_univ j)⟩

-- T187
theorem exists_finiteProductionValueMaximizer
    {G : Type*} [Fintype G] [Nonempty G]
    (a p : G → ℝ) (L : ℝ)
    (ha : ∀ g, 0 < a g)
    (hp : ∀ g, 0 ≤ p g)
    (hL : 0 ≤ L) :
    ∃ q : G → ℝ,
      FiniteProductionValueMaximizer a p L q := by
  classical
  obtain ⟨g, hg⟩ :=
    exists_maximalFiniteLaborReturn a p
  exact ⟨finiteSpecializedProduction a L g,
    finiteSpecializedProduction_maximizes
      a p L g ha (hp g) hL hg⟩

-- T188
theorem exists_countryProductionValueMaximizers
    {C G : Type*} [Fintype G] [Nonempty G]
    (e : FiniteRicardianEconomy C G)
    (p : G → ℝ)
    (hp : ∀ g, 0 ≤ p g) :
    ∃ q : C → G → ℝ,
      ∀ c,
        FiniteProductionValueMaximizer
          (e.laborCoefficient c) p
          (e.laborEndowment c) (q c) := by
  classical
  have h : ∀ c : C, ∃ q : G → ℝ,
      FiniteProductionValueMaximizer
        (e.laborCoefficient c) p
        (e.laborEndowment c) q := by
    intro c
    exact exists_finiteProductionValueMaximizer
      (e.laborCoefficient c) p
      (e.laborEndowment c)
      (e.coefficient_pos c) hp
      (e.endowment_nonnegative c)
  choose q hq using h
  exact ⟨q, hq⟩

/-! ## Regression examples E168-E175 -/

private def phase08CA (g : Fin 3) : ℝ :=
  if g.val = 0 then 2
  else if g.val = 1 then 3 else 4

private def phase08CP (g : Fin 3) : ℝ :=
  if g.val = 0 then 6
  else if g.val = 1 then 3 else 8

-- E168
example :
    finiteLaborReturn phase08CA phase08CP 0 = 3 := by
  norm_num [finiteLaborReturn, phase08CA, phase08CP]

-- E169
example :
    finiteLaborReturn phase08CA phase08CP 1 = 1 := by
  norm_num [finiteLaborReturn, phase08CA, phase08CP]

-- E170
example :
    finiteLaborReturn phase08CA phase08CP 2 = 2 := by
  norm_num [finiteLaborReturn, phase08CA, phase08CP]

-- E171
example :
    finiteBundleValue phase08CP
      (finiteSpecializedProduction phase08CA 12 0) =
      36 := by
  rw [finiteSpecializedProduction_value]
  norm_num [finiteLaborReturn, phase08CA, phase08CP]

-- E172
example :
    finiteBundleValue phase08CP
      (finiteSpecializedProduction phase08CA 12 1) =
      12 := by
  rw [finiteSpecializedProduction_value]
  norm_num [finiteLaborReturn, phase08CA, phase08CP]

-- E173
example :
    finiteBundleValue phase08CP
      (finiteSpecializedProduction phase08CA 12 2) =
      24 := by
  rw [finiteSpecializedProduction_value]
  norm_num [finiteLaborReturn, phase08CA, phase08CP]

-- E174
example :
    FiniteProductionValueMaximizer
      phase08CA phase08CP 12
      (finiteSpecializedProduction phase08CA 12 0) := by
  apply finiteSpecializedProduction_maximizes
  · intro g
    fin_cases g <;> norm_num [phase08CA]
  · norm_num [phase08CP]
  · norm_num
  · intro g
    fin_cases g <;>
      norm_num [finiteLaborReturn, phase08CA, phase08CP]

-- E175
example :
    ∃ q : Fin 3 → ℝ,
      FiniteProductionValueMaximizer
        phase08CA phase08CP 12 q := by
  apply exists_finiteProductionValueMaximizer
  · intro g
    fin_cases g <;> norm_num [phase08CA]
  · intro g
    fin_cases g <;> norm_num [phase08CP]
  · norm_num

end ComparativeAdvantage

#print axioms ComparativeAdvantage.finiteLaborReturn_pos
#print axioms ComparativeAdvantage.finiteLaborReturn_le_iff
#print axioms ComparativeAdvantage.finiteProductionValue_le_laborReturn
#print axioms ComparativeAdvantage.finiteSpecializedProduction_value
#print axioms ComparativeAdvantage.finiteSpecializedProduction_maximizes
#print axioms ComparativeAdvantage.exists_maximalFiniteLaborReturn
#print axioms ComparativeAdvantage.exists_finiteProductionValueMaximizer
#print axioms ComparativeAdvantage.exists_countryProductionValueMaximizers
