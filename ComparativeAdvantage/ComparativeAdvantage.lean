import ComparativeAdvantage.Basic
import ComparativeAdvantage.Ricardian
import Mathlib
import ComparativeAdvantage.RicardianExtended

theorem test_mathlib (a b : ℝ) (h : a < b) :
    a + 1 < b + 1 := by
  linarith
