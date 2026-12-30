import Mathlib
import ComparativeAdvantage.Ricardian.ProductionOptimization

namespace ComparativeAdvantage

open scoped BigOperators

/-!
# P08D: Reduction to the original two-country,
two-good Ricardian model.

Country 0 = A, country 1 = B.
Good 0 = X, good 1 = Y.

The bridge preserves physical production,
labor requirements, valuation and production
optimization. It does not assert equivalence
of general equilibrium models.
-/

def pairToFiniteBundle
    (q : ℝ × ℝ) : Fin 2 → ℝ :=
  fun g => if g = 0 then q.1 else q.2

def finiteBundleToPair
    (q : Fin 2 → ℝ) : ℝ × ℝ :=
  (q 0, q 1)

def twoCountryLaborCoefficients
    (e : RicardianEconomy)
    (c : Fin 2) : Fin 2 → ℝ :=
  if c = 0 then
    pairToFiniteBundle (e.aX, e.aY)
  else
    pairToFiniteBundle (e.bX, e.bY)

def twoCountryLaborEndowment
    (LA LB : ℝ) (c : Fin 2) : ℝ :=
  if c = 0 then LA else LB

def embedRicardianEconomy
    (e : RicardianEconomy)
    (LA LB : ℝ)
    (hLA : 0 ≤ LA) (hLB : 0 ≤ LB) :
    FiniteRicardianEconomy (Fin 2) (Fin 2) where
  laborCoefficient := twoCountryLaborCoefficients e
  laborEndowment := twoCountryLaborEndowment LA LB
  coefficient_pos := by
    intro c g
    fin_cases c <;> fin_cases g <;>
      simp [twoCountryLaborCoefficients,
        pairToFiniteBundle,
        e.aX_pos, e.aY_pos,
        e.bX_pos, e.bY_pos]
  endowment_nonnegative := by
    intro c
    fin_cases c <;>
      simp [twoCountryLaborEndowment, hLA, hLB]

-- T189
theorem embeddedRicardian_coefficients
    (e : RicardianEconomy)
    (LA LB : ℝ)
    (hLA : 0 ≤ LA) (hLB : 0 ≤ LB) :
    let E := embedRicardianEconomy e LA LB hLA hLB
    E.laborCoefficient 0 0 = e.aX ∧
    E.laborCoefficient 0 1 = e.aY ∧
    E.laborCoefficient 1 0 = e.bX ∧
    E.laborCoefficient 1 1 = e.bY := by
  simp [embedRicardianEconomy,
    twoCountryLaborCoefficients,
    pairToFiniteBundle]

-- T190
theorem embeddedRicardian_endowments
    (e : RicardianEconomy)
    (LA LB : ℝ)
    (hLA : 0 ≤ LA) (hLB : 0 ≤ LB) :
    let E := embedRicardianEconomy e LA LB hLA hLB
    E.laborEndowment 0 = LA ∧
    E.laborEndowment 1 = LB := by
  simp [embedRicardianEconomy,
    twoCountryLaborEndowment]

-- T191
theorem pairFiniteBundle_roundtrip :
    (∀ q : ℝ × ℝ,
      finiteBundleToPair (pairToFiniteBundle q) = q) ∧
    (∀ q : Fin 2 → ℝ,
      pairToFiniteBundle (finiteBundleToPair q) = q) := by
  constructor
  · intro q
    rcases q with ⟨x, y⟩
    simp [finiteBundleToPair, pairToFiniteBundle]
  · intro q
    funext g
    fin_cases g <;>
      simp [finiteBundleToPair, pairToFiniteBundle]

-- T192
theorem finiteLaborRequirement_pair
    (aX aY : ℝ) (q : ℝ × ℝ) :
    finiteLaborRequirement
      (pairToFiniteBundle (aX, aY))
      (pairToFiniteBundle q) =
      aX * q.1 + aY * q.2 := by
  simp [finiteLaborRequirement,
    Fin.sum_univ_two, pairToFiniteBundle]

-- T193
theorem finiteProductionPossibilitySet_pair_iff
    (aX aY L : ℝ) (q : ℝ × ℝ) :
    pairToFiniteBundle q ∈
      finiteProductionPossibilitySet
        (pairToFiniteBundle (aX, aY)) L ↔
    q ∈ productionPossibilitySet aX aY L := by
  change
    (FiniteNonnegativeBundle (pairToFiniteBundle q) ∧
      finiteLaborRequirement
        (pairToFiniteBundle (aX, aY))
        (pairToFiniteBundle q) ≤ L) ↔
    (0 ≤ q.1 ∧ 0 ≤ q.2 ∧
      aX * q.1 + aY * q.2 ≤ L)
  rw [finiteLaborRequirement_pair]
  constructor
  · rintro ⟨hn, hl⟩
    exact ⟨
      by simpa [pairToFiniteBundle] using hn 0,
      by simpa [pairToFiniteBundle] using hn 1,
      hl⟩
  · rintro ⟨hx, hy, hl⟩
    refine ⟨?_, hl⟩
    intro g
    fin_cases g <;>
      simp [pairToFiniteBundle, hx, hy]

-- T194
theorem finiteBundleValue_pair
    (p : ℝ) (q : ℝ × ℝ) :
    finiteBundleValue
      (pairToFiniteBundle (p, 1))
      (pairToFiniteBundle q) =
      productionValue p q := by
  simp [finiteBundleValue, productionValue,
    Fin.sum_univ_two, pairToFiniteBundle]

-- T195
theorem finiteSpecializedProduction_pair
    (aX aY L : ℝ) :
    finiteSpecializedProduction
      (pairToFiniteBundle (aX, aY)) L 0 =
        pairToFiniteBundle (L / aX, 0) ∧
    finiteSpecializedProduction
      (pairToFiniteBundle (aX, aY)) L 1 =
        pairToFiniteBundle (0, L / aY) := by
  constructor
  · funext g
    fin_cases g <;>
      simp [finiteSpecializedProduction,
        pairToFiniteBundle]
  · funext g
    fin_cases g <;>
      simp [finiteSpecializedProduction,
        pairToFiniteBundle]

-- T196
theorem finiteProductionValueMaximizer_pair_iff
    (aX aY L p : ℝ) (q : ℝ × ℝ) :
    FiniteProductionValueMaximizer
      (pairToFiniteBundle (aX, aY))
      (pairToFiniteBundle (p, 1))
      L (pairToFiniteBundle q) ↔
    ProductionValueMaximizer aX aY L p q := by
  constructor
  · intro h
    refine ⟨
      (finiteProductionPossibilitySet_pair_iff
        aX aY L q).mp h.1, ?_⟩
    intro r hr
    have hrf :=
      (finiteProductionPossibilitySet_pair_iff
        aX aY L r).mpr hr
    have hv := h.2 (pairToFiniteBundle r) hrf
    rw [finiteBundleValue_pair,
      finiteBundleValue_pair] at hv
    exact hv
  · intro h
    refine ⟨
      (finiteProductionPossibilitySet_pair_iff
        aX aY L q).mpr h.1, ?_⟩
    intro r hr
    have heq :
        pairToFiniteBundle (finiteBundleToPair r) = r :=
      pairFiniteBundle_roundtrip.2 r
    have hrf :
        pairToFiniteBundle (finiteBundleToPair r) ∈
          finiteProductionPossibilitySet
            (pairToFiniteBundle (aX, aY)) L := by
      rw [heq]
      exact hr
    have hrp :=
      (finiteProductionPossibilitySet_pair_iff
        aX aY L (finiteBundleToPair r)).mp hrf
    have hv := h.2 (finiteBundleToPair r) hrp
    rw [← heq]
    rw [finiteBundleValue_pair,
      finiteBundleValue_pair]
    exact hv

/-! ## Regression examples E176-E183 -/

-- E176
example :
    pairToFiniteBundle (3, 7) 0 = 3 := by
  simp [pairToFiniteBundle]

-- E177
example :
    pairToFiniteBundle (3, 7) 1 = 7 := by
  simp [pairToFiniteBundle]

-- E178
example :
    finiteBundleToPair
      (pairToFiniteBundle (3, 7)) = (3, 7) := by
  exact pairFiniteBundle_roundtrip.1 (3, 7)

-- E179
example :
    finiteLaborRequirement
      (pairToFiniteBundle (2, 3))
      (pairToFiniteBundle (4, 5)) = 23 := by
  rw [finiteLaborRequirement_pair]
  norm_num

-- E180
example :
    pairToFiniteBundle (3, 2) ∈
      finiteProductionPossibilitySet
        (pairToFiniteBundle (2, 3)) 12 := by
  apply (finiteProductionPossibilitySet_pair_iff
    2 3 12 (3, 2)).mpr
  norm_num [productionPossibilitySet]

-- E181
example :
    pairToFiniteBundle (4, 2) ∉
      finiteProductionPossibilitySet
        (pairToFiniteBundle (2, 3)) 12 := by
  intro h
  have hh :=
    (finiteProductionPossibilitySet_pair_iff
      2 3 12 (4, 2)).mp h
  norm_num [productionPossibilitySet] at hh

-- E182
example :
    finiteBundleValue
      (pairToFiniteBundle (3, 1))
      (pairToFiniteBundle (4, 5)) = 17 := by
  rw [finiteBundleValue_pair]
  norm_num [productionValue]

-- E183
example :
    finiteSpecializedProduction
      (pairToFiniteBundle (2, 3)) 12 0 =
      pairToFiniteBundle (6, 0) := by
  rw [(finiteSpecializedProduction_pair 2 3 12).1]
  norm_num

end ComparativeAdvantage

#print axioms ComparativeAdvantage.embeddedRicardian_coefficients
#print axioms ComparativeAdvantage.embeddedRicardian_endowments
#print axioms ComparativeAdvantage.pairFiniteBundle_roundtrip
#print axioms ComparativeAdvantage.finiteLaborRequirement_pair
#print axioms ComparativeAdvantage.finiteProductionPossibilitySet_pair_iff
#print axioms ComparativeAdvantage.finiteBundleValue_pair
#print axioms ComparativeAdvantage.finiteSpecializedProduction_pair
#print axioms ComparativeAdvantage.finiteProductionValueMaximizer_pair_iff
