import Mathlib

/-!
# Basic definitions for a two-country, two-good Ricardian economy

The relative price is measured in units of good Y per unit of good X.
-/

-- Preserved from the initial project template.
def hello := "world"

namespace ComparativeAdvantage

noncomputable section

/-- Unit labour requirements for countries A and B, with strict positivity. -/
structure RicardianEconomy where
  aX : ℝ
  aY : ℝ
  bX : ℝ
  bY : ℝ
  aX_pos : 0 < aX
  aY_pos : 0 < aY
  bX_pos : 0 < bX
  bY_pos : 0 < bY

/-- Country A has absolute advantage in X when it uses less labour per unit. -/
def AbsoluteAdvantageX (e : RicardianEconomy) : Prop := e.aX < e.bX

/-- Country A has absolute advantage in Y when it uses less labour per unit. -/
def AbsoluteAdvantageY (e : RicardianEconomy) : Prop := e.aY < e.bY

/-- A's opportunity cost of one unit of X, measured in units of Y. -/
def OpportunityCostAX (e : RicardianEconomy) : ℝ := e.aX / e.aY

/-- B's opportunity cost of one unit of X, measured in units of Y. -/
def OpportunityCostBX (e : RicardianEconomy) : ℝ := e.bX / e.bY

/-- A's opportunity cost of one unit of Y, measured in units of X. -/
def OpportunityCostAY (e : RicardianEconomy) : ℝ := e.aY / e.aX

/-- B's opportunity cost of one unit of Y, measured in units of X. -/
def OpportunityCostBY (e : RicardianEconomy) : ℝ := e.bY / e.bX

/-- Weak comparative advantage of A in X. -/
def ComparativeAdvantageX (e : RicardianEconomy) : Prop :=
  OpportunityCostAX e ≤ OpportunityCostBX e

/-- Strict comparative advantage of A in X. -/
def StrictComparativeAdvantageX (e : RicardianEconomy) : Prop :=
  OpportunityCostAX e < OpportunityCostBX e

/-- Strict comparative advantage of B in Y. -/
def StrictComparativeAdvantageBY (e : RicardianEconomy) : Prop :=
  OpportunityCostBY e < OpportunityCostAY e

/-- A price strictly between the two opportunity costs. -/
def MutuallyBeneficialTermsOfTrade (e : RicardianEconomy) (p : ℝ) : Prop :=
  OpportunityCostAX e < p ∧ p < OpportunityCostBX e

end

end ComparativeAdvantage
