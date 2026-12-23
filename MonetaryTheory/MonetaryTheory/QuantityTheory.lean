import MonetaryTheory.Basic

import Mathlib

namespace MonetaryTheory

noncomputable section

/-- An individual monetary exchange. -/
structure Transaction where
  quantity : ℝ
  price : ℝ
  payment : ℝ
  quantity_nonneg : 0 ≤ quantity
  price_nonneg : 0 ≤ price
  payment_eq : payment = price * quantity

/-- Total monetary payments. -/
def TotalPayments {n : ℕ}
    (transactions : Fin n → Transaction) : ℝ :=
  ∑ i, (transactions i).payment

/-- Total value of exchanged goods. -/
def TotalTradeValue {n : ℕ}
    (transactions : Fin n → Transaction) : ℝ :=
  ∑ i, (transactions i).price *
       (transactions i).quantity

/-- Velocity of monetary circulation. -/
def Velocity {n : ℕ}
    (transactions : Fin n → Transaction)
    (M : ℝ) : ℝ :=
  TotalPayments transactions / M

/-- Aggregation of individual exchanges. -/
theorem aggregateExchange {n : ℕ}
    (transactions : Fin n → Transaction) :
    TotalPayments transactions =
      TotalTradeValue transactions := by
  unfold TotalPayments TotalTradeValue
  apply Finset.sum_congr rfl
  intro i _
  exact (transactions i).payment_eq

/-- Fisher's equation of exchange. -/
theorem equationOfExchange {n : ℕ}
    (transactions : Fin n → Transaction)
    (M : ℝ)
    (hM : 0 < M) :
    M * Velocity transactions M =
      TotalTradeValue transactions := by
  unfold Velocity
  rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hM)]
  exact aggregateExchange transactions

#print axioms aggregateExchange
#print axioms equationOfExchange


/-- The equation of exchange requires only nonzero money stock. -/
theorem equationOfExchange_nonzero {n : ℕ}
    (transactions : Fin n → Transaction)
    (M : ℝ)
    (hM : M ≠ 0) :
    M * Velocity transactions M =
      TotalTradeValue transactions := by
  unfold Velocity
  rw [mul_comm, div_mul_cancel₀ _ hM]
  exact aggregateExchange transactions

#print axioms equationOfExchange_nonzero


/-- Necessary and sufficient conditions for the equation of exchange
    under Lean's totalized division. -/
theorem equationOfExchange_iff {n : ℕ}
    (transactions : Fin n → Transaction)
    (M : ℝ) :
    M * Velocity transactions M =
      TotalTradeValue transactions ↔
    M ≠ 0 ∨ TotalTradeValue transactions = 0 := by
  constructor
  · intro h
    by_cases hM : M = 0
    · right
      simpa [hM] using h.symm
    · exact Or.inl hM
  · intro h
    rcases h with hM | hT
    · exact equationOfExchange_nonzero transactions M hM
    · by_cases hM : M = 0
      · simp [hM, hT]
      · exact equationOfExchange_nonzero transactions M hM

#print axioms equationOfExchange_iff


/-- An exchange without sign restrictions on price or quantity. -/
structure UnrestrictedTransaction where
  quantity : ℝ
  price : ℝ
  payment : ℝ
  payment_eq : payment = price * quantity

/-- Total payments without sign restrictions. -/
def UnrestrictedTotalPayments {n : ℕ}
    (transactions : Fin n → UnrestrictedTransaction) : ℝ :=
  ∑ i, (transactions i).payment

/-- Total trade value without sign restrictions. -/
def UnrestrictedTotalTradeValue {n : ℕ}
    (transactions : Fin n → UnrestrictedTransaction) : ℝ :=
  ∑ i, (transactions i).price *
       (transactions i).quantity

/-- Velocity without sign restrictions. -/
def UnrestrictedVelocity {n : ℕ}
    (transactions : Fin n → UnrestrictedTransaction)
    (M : ℝ) : ℝ :=
  UnrestrictedTotalPayments transactions / M

/-- Aggregation does not require nonnegative prices or quantities. -/
theorem aggregateExchange_unrestricted {n : ℕ}
    (transactions : Fin n → UnrestrictedTransaction) :
    UnrestrictedTotalPayments transactions =
      UnrestrictedTotalTradeValue transactions := by
  unfold UnrestrictedTotalPayments UnrestrictedTotalTradeValue
  apply Finset.sum_congr rfl
  intro i _
  exact (transactions i).payment_eq

/-- The equation of exchange without sign restrictions. -/
theorem equationOfExchange_unrestricted {n : ℕ}
    (transactions : Fin n → UnrestrictedTransaction)
    (M : ℝ)
    (hM : M ≠ 0) :
    M * UnrestrictedVelocity transactions M =
      UnrestrictedTotalTradeValue transactions := by
  unfold UnrestrictedVelocity
  rw [mul_comm, div_mul_cancel₀ _ hM]
  exact aggregateExchange_unrestricted transactions

#print axioms aggregateExchange_unrestricted
#print axioms equationOfExchange_unrestricted


/-- Gross monetary payments, irrespective of their direction. -/
def GrossPayments {n : ℕ}
    (transactions : Fin n → UnrestrictedTransaction) : ℝ :=
  ∑ i, |(transactions i).payment|

/-- Gross velocity of monetary circulation. -/
def GrossVelocity {n : ℕ}
    (transactions : Fin n → UnrestrictedTransaction)
    (M : ℝ) : ℝ :=
  GrossPayments transactions / M

/-- Absolute net payments cannot exceed gross payments. -/
theorem absNetPayments_le_grossPayments {n : ℕ}
    (transactions : Fin n → UnrestrictedTransaction) :
    |UnrestrictedTotalPayments transactions| ≤
      GrossPayments transactions := by
  unfold UnrestrictedTotalPayments GrossPayments
  exact Finset.abs_sum_le_sum_abs _ _

/-- Gross payments equal the sum of absolute transaction values. -/
theorem grossPayments_eq_grossTradeValue {n : ℕ}
    (transactions : Fin n → UnrestrictedTransaction) :
    GrossPayments transactions =
      ∑ i, |(transactions i).price *
             (transactions i).quantity| := by
  unfold GrossPayments
  apply Finset.sum_congr rfl
  intro i _
  rw [(transactions i).payment_eq]

#print axioms absNetPayments_le_grossPayments
#print axioms grossPayments_eq_grossTradeValue


/-- Payments in the positive direction. -/
def PositivePayments {n : ℕ}
    (transactions : Fin n → UnrestrictedTransaction) : ℝ :=
  ∑ i, max (transactions i).payment 0

/-- Payments in the negative direction, expressed as magnitudes. -/
def NegativePayments {n : ℕ}
    (transactions : Fin n → UnrestrictedTransaction) : ℝ :=
  ∑ i, max (-(transactions i).payment) 0

/-- Decomposition of signed net payments. -/
theorem netPayments_decomposition {n : ℕ}
    (transactions : Fin n → UnrestrictedTransaction) :
    UnrestrictedTotalPayments transactions =
      PositivePayments transactions -
      NegativePayments transactions := by
  unfold UnrestrictedTotalPayments
    PositivePayments NegativePayments
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0 ≤ (transactions i).payment
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · have hn : (transactions i).payment ≤ 0 := by
      linarith
    rw [max_eq_right hn, max_eq_left (by linarith)]
    ring

/-- Decomposition of gross payments. -/
theorem grossPayments_decomposition {n : ℕ}
    (transactions : Fin n → UnrestrictedTransaction) :
    GrossPayments transactions =
      PositivePayments transactions +
      NegativePayments transactions := by
  unfold GrossPayments PositivePayments NegativePayments
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0 ≤ (transactions i).payment
  · rw [abs_of_nonneg h, max_eq_left h,
        max_eq_right (by linarith)]
    ring
  · have hn : (transactions i).payment ≤ 0 := by
      linarith
    rw [abs_of_nonpos hn, max_eq_right hn,
        max_eq_left (by linarith)]
    ring

/-- Positive payments are nonnegative. -/
theorem positivePayments_nonneg {n : ℕ}
    (transactions : Fin n → UnrestrictedTransaction) :
    0 ≤ PositivePayments transactions := by
  unfold PositivePayments
  apply Finset.sum_nonneg
  intro i _
  exact le_max_right _ _

/-- Negative payment magnitudes are nonnegative. -/
theorem negativePayments_nonneg {n : ℕ}
    (transactions : Fin n → UnrestrictedTransaction) :
    0 ≤ NegativePayments transactions := by
  unfold NegativePayments
  apply Finset.sum_nonneg
  intro i _
  exact le_max_right _ _

/-- Absolute net payments equal gross payments exactly
    when payments occur in only one direction. -/
theorem absNetPayments_eq_grossPayments_iff {n : ℕ}
    (transactions : Fin n → UnrestrictedTransaction) :
    |UnrestrictedTotalPayments transactions| =
      GrossPayments transactions ↔
    PositivePayments transactions = 0 ∨
      NegativePayments transactions = 0 := by
  rw [netPayments_decomposition,
      grossPayments_decomposition]
  have hp := positivePayments_nonneg transactions
  have hn := negativePayments_nonneg transactions
  constructor
  · intro h
    by_cases hc :
        0 ≤ PositivePayments transactions -
          NegativePayments transactions
    · rw [abs_of_nonneg hc] at h
      right
      linarith
    · rw [abs_of_nonpos (by linarith)] at h
      left
      linarith
  · intro h
    rcases h with h | h
    · rw [h]
      simp [abs_of_nonneg hn]
    · rw [h]
      simp [abs_of_nonneg hp]

#print axioms netPayments_decomposition
#print axioms grossPayments_decomposition
#print axioms positivePayments_nonneg
#print axioms negativePayments_nonneg
#print axioms absNetPayments_eq_grossPayments_iff



/-- Absolute net velocity cannot exceed gross velocity
    when money stock is positive. -/
theorem absNetVelocity_le_grossVelocity {n : ℕ}
    (transactions : Fin n → UnrestrictedTransaction)
    (M : ℝ)
    (hM : 0 < M) :
    |UnrestrictedVelocity transactions M| ≤
      GrossVelocity transactions M := by
  unfold UnrestrictedVelocity GrossVelocity
  rw [abs_div, abs_of_pos hM]
  exact div_le_div_of_nonneg_right
    (absNetPayments_le_grossPayments transactions)
    (le_of_lt hM)

/-- Equality of absolute net velocity and gross velocity. -/
theorem absNetVelocity_eq_grossVelocity_iff {n : ℕ}
    (transactions : Fin n → UnrestrictedTransaction)
    (M : ℝ)
    (hM : 0 < M) :
    |UnrestrictedVelocity transactions M| =
      GrossVelocity transactions M ↔
    PositivePayments transactions = 0 ∨
      NegativePayments transactions = 0 := by
  unfold UnrestrictedVelocity GrossVelocity
  rw [abs_div, abs_of_pos hM]
  rw [div_left_inj₀ (ne_of_gt hM)]
  exact absNetPayments_eq_grossPayments_iff transactions

#print axioms absNetVelocity_le_grossVelocity
#print axioms absNetVelocity_eq_grossVelocity_iff


/-- Any signed net payment is compatible with arbitrarily
    large gross payments. -/
theorem netPayment_does_not_bound_grossPayment
    (N B : ℝ) :
    ∃ x y : ℝ,
      x + y = N ∧
      B < |x| + |y| := by
  let K : ℝ := |B| + 1
  have hK : 0 ≤ K := by
    dsimp [K]
    linarith [abs_nonneg B]
  have hx : 0 ≤ max N 0 + K :=
    add_nonneg (le_max_right N 0) hK
  have hy : -max (-N) 0 - K ≤ 0 := by
    linarith [le_max_right (-N) 0]
  refine ⟨max N 0 + K, -max (-N) 0 - K, ?_, ?_⟩
  · by_cases hN : 0 ≤ N
    · rw [max_eq_left hN, max_eq_right (by linarith)]
      ring
    · have hn : N ≤ 0 := by linarith
      rw [max_eq_right hn, max_eq_left (by linarith)]
      ring
  · rw [abs_of_nonneg hx, abs_of_nonpos hy]
    dsimp [K]
    linarith [le_abs_self B, abs_nonneg B,
      le_max_right N 0, le_max_right (-N) 0]

#print axioms netPayment_does_not_bound_grossPayment



/-- Construct a transaction with a prescribed signed payment. -/
def TransactionFromPayment
    (m : ℝ) : UnrestrictedTransaction where
  quantity := 1
  price := m
  payment := m
  payment_eq := by ring

/-- Construct two transactions with prescribed payments. -/
def TwoTransactions
    (x y : ℝ) : Fin 2 → UnrestrictedTransaction :=
  ![TransactionFromPayment x, TransactionFromPayment y]

/-- Net payments of the two-transaction economy. -/
theorem twoTransactions_netPayments
    (x y : ℝ) :
    UnrestrictedTotalPayments (TwoTransactions x y) =
      x + y := by
  simp [UnrestrictedTotalPayments, TwoTransactions,
    TransactionFromPayment, Fin.sum_univ_two]

/-- Gross payments of the two-transaction economy. -/
theorem twoTransactions_grossPayments
    (x y : ℝ) :
    GrossPayments (TwoTransactions x y) =
      |x| + |y| := by
  simp [GrossPayments, TwoTransactions,
    TransactionFromPayment, Fin.sum_univ_two]

/-- Net payments do not identify any finite upper bound
    on gross payments, even with only two transactions. -/
theorem grossPayments_unbounded_given_netPayments
    (N B : ℝ) :
    ∃ transactions : Fin 2 → UnrestrictedTransaction,
      UnrestrictedTotalPayments transactions = N ∧
      B < GrossPayments transactions := by
  obtain ⟨x, y, hN, hB⟩ :=
    netPayment_does_not_bound_grossPayment N B
  refine ⟨TwoTransactions x y, ?_, ?_⟩
  · rw [twoTransactions_netPayments]
    exact hN
  · rw [twoTransactions_grossPayments]
    exact hB

#print axioms twoTransactions_netPayments
#print axioms twoTransactions_grossPayments
#print axioms grossPayments_unbounded_given_netPayments


/-!
## Aggregate quantity theory

Formal reconstruction of the proportional relationship
between money stock and the price level.
-/

/-- An aggregate monetary economy satisfying
    the equation of exchange. -/
structure MonetaryState where
  moneyStock : ℝ
  velocity : ℝ
  priceLevel : ℝ
  tradeVolume : ℝ
  moneyStock_pos : 0 < moneyStock
  velocity_pos : 0 < velocity
  priceLevel_pos : 0 < priceLevel
  tradeVolume_pos : 0 < tradeVolume
  exchange_eq :
    moneyStock * velocity =
      priceLevel * tradeVolume


/-- The price level implied by the equation of exchange. -/
theorem priceLevel_eq_money_velocity_div_trade
    (s : MonetaryState) :
    s.priceLevel =
      s.moneyStock * s.velocity / s.tradeVolume := by
  apply (eq_div_iff (ne_of_gt s.tradeVolume_pos)).2
  exact s.exchange_eq.symm

#print axioms priceLevel_eq_money_velocity_div_trade


/-- Fisher's proportionality proposition:
    with constant velocity and trade volume,
    the price level is proportional to money stock. -/
theorem fisher_proportionality
    (s₁ s₂ : MonetaryState)
    (hV : s₁.velocity = s₂.velocity)
    (hT : s₁.tradeVolume = s₂.tradeVolume) :
    s₂.priceLevel / s₁.priceLevel =
      s₂.moneyStock / s₁.moneyStock := by
  have h₁ := s₁.exchange_eq
  have h₂ := s₂.exchange_eq
  rw [← hV, ← hT] at h₂
  apply (div_eq_div_iff
    (ne_of_gt s₁.priceLevel_pos)
    (ne_of_gt s₁.moneyStock_pos)).2
  apply mul_right_cancel₀
    (ne_of_gt s₁.tradeVolume_pos)
  calc
    (s₂.priceLevel * s₁.moneyStock) *
        s₁.tradeVolume =
      (s₂.priceLevel * s₁.tradeVolume) *
        s₁.moneyStock := by ring
    _ = (s₂.moneyStock * s₁.velocity) *
        s₁.moneyStock := by rw [← h₂]
    _ = s₂.moneyStock *
        (s₁.moneyStock * s₁.velocity) := by ring
    _ = s₂.moneyStock *
        (s₁.priceLevel * s₁.tradeVolume) := by rw [h₁]
    _ = (s₂.moneyStock * s₁.priceLevel) *
        s₁.tradeVolume := by ring

#print axioms fisher_proportionality



/-- The price level per unit of money stock equals
    velocity per unit of trade volume. -/
theorem priceLevel_div_money_eq_velocity_div_trade
    (s : MonetaryState) :
    s.priceLevel / s.moneyStock =
      s.velocity / s.tradeVolume := by
  apply (div_eq_div_iff
    (ne_of_gt s.moneyStock_pos)
    (ne_of_gt s.tradeVolume_pos)).2
  calc
    s.priceLevel * s.tradeVolume =
        s.moneyStock * s.velocity :=
      s.exchange_eq.symm
    _ = s.velocity * s.moneyStock := by ring

#print axioms priceLevel_div_money_eq_velocity_div_trade


/-- Necessary and sufficient condition for Fisher's
    proportionality proposition. -/
theorem fisher_proportionality_iff
    (s₁ s₂ : MonetaryState) :
    s₂.priceLevel / s₁.priceLevel =
      s₂.moneyStock / s₁.moneyStock ↔
    s₂.velocity / s₂.tradeVolume =
      s₁.velocity / s₁.tradeVolume := by
  rw [← priceLevel_div_money_eq_velocity_div_trade s₂,
      ← priceLevel_div_money_eq_velocity_div_trade s₁]
  constructor
  · intro h
    have h' := (div_eq_div_iff
      (ne_of_gt s₁.priceLevel_pos)
      (ne_of_gt s₁.moneyStock_pos)).1 h
    apply (div_eq_div_iff
      (ne_of_gt s₂.moneyStock_pos)
      (ne_of_gt s₁.moneyStock_pos)).2
    calc
      s₂.priceLevel * s₁.moneyStock =
          s₂.moneyStock * s₁.priceLevel := h'
      _ = s₁.priceLevel * s₂.moneyStock := by ring
  · intro h
    have h' := (div_eq_div_iff
      (ne_of_gt s₂.moneyStock_pos)
      (ne_of_gt s₁.moneyStock_pos)).1 h
    apply (div_eq_div_iff
      (ne_of_gt s₁.priceLevel_pos)
      (ne_of_gt s₁.moneyStock_pos)).2
    calc
      s₂.priceLevel * s₁.moneyStock =
          s₁.priceLevel * s₂.moneyStock := h'
      _ = s₂.moneyStock * s₁.priceLevel := by ring

#print axioms fisher_proportionality_iff


/-- Construct a monetary state from positive money stock,
    velocity and trade volume. -/
def MonetaryState.fromMVT
    (M V T : ℝ)
    (hM : 0 < M)
    (hV : 0 < V)
    (hT : 0 < T) : MonetaryState where
  moneyStock := M
  velocity := V
  priceLevel := M * V / T
  tradeVolume := T
  moneyStock_pos := hM
  velocity_pos := hV
  priceLevel_pos := div_pos (mul_pos hM hV) hT
  tradeVolume_pos := hT
  exchange_eq := by
    rw [div_mul_cancel₀ _ (ne_of_gt hT)]


/-- Constant velocity and constant trade volume
    are not individually necessary for proportionality. -/
theorem fisher_proportionality_without_constancy :
    ∃ s₁ s₂ : MonetaryState,
      s₁.moneyStock < s₂.moneyStock ∧
      s₁.velocity ≠ s₂.velocity ∧
      s₁.tradeVolume ≠ s₂.tradeVolume ∧
      s₂.priceLevel / s₁.priceLevel =
        s₂.moneyStock / s₁.moneyStock := by
  refine ⟨
    MonetaryState.fromMVT 100 5 100
      (by norm_num) (by norm_num) (by norm_num),
    MonetaryState.fromMVT 200 10 200
      (by norm_num) (by norm_num) (by norm_num),
    ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [MonetaryState.fromMVT]

#print axioms fisher_proportionality_without_constancy


/-- An increase in money stock does not necessarily
    imply an increase in the price level,
    even when velocity remains constant. -/
theorem money_increase_price_decrease_possible :
    ∃ s₁ s₂ : MonetaryState,
      s₁.moneyStock < s₂.moneyStock ∧
      s₁.velocity = s₂.velocity ∧
      s₁.tradeVolume < s₂.tradeVolume ∧
      s₂.priceLevel < s₁.priceLevel := by
  refine ⟨
    MonetaryState.fromMVT 100 5 100
      (by norm_num) (by norm_num) (by norm_num),
    MonetaryState.fromMVT 200 5 400
      (by norm_num) (by norm_num) (by norm_num),
    ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [MonetaryState.fromMVT]

#print axioms money_increase_price_decrease_possible


/-- Necessary and sufficient condition for an
    increase in the aggregate price level. -/
theorem priceLevel_increase_iff
    (s₁ s₂ : MonetaryState) :
    s₁.priceLevel < s₂.priceLevel ↔
    s₁.moneyStock * s₁.velocity * s₂.tradeVolume <
      s₂.moneyStock * s₂.velocity * s₁.tradeVolume := by
  rw [priceLevel_eq_money_velocity_div_trade s₁,
      priceLevel_eq_money_velocity_div_trade s₂]
  exact (div_lt_div_iff₀
    s₁.tradeVolume_pos
    s₂.tradeVolume_pos)

#print axioms priceLevel_increase_iff


/-!
## Monetary unit invariance

A change in the monetary unit rescales nominal
magnitudes without changing real magnitudes.
-/

/-- Rescale the monetary unit by a positive factor. -/
def MonetaryState.rescaleUnit
    (s : MonetaryState)
    (k : ℝ)
    (hk : 0 < k) : MonetaryState where
  moneyStock := k * s.moneyStock
  velocity := s.velocity
  priceLevel := k * s.priceLevel
  tradeVolume := s.tradeVolume
  moneyStock_pos := mul_pos hk s.moneyStock_pos
  velocity_pos := s.velocity_pos
  priceLevel_pos := mul_pos hk s.priceLevel_pos
  tradeVolume_pos := s.tradeVolume_pos
  exchange_eq := by
    calc
      (k * s.moneyStock) * s.velocity =
          k * (s.moneyStock * s.velocity) := by ring
      _ = k * (s.priceLevel * s.tradeVolume) := by
        rw [s.exchange_eq]
      _ = (k * s.priceLevel) * s.tradeVolume := by ring


/-- Velocity is invariant under monetary unit rescaling. -/
theorem rescaleUnit_velocity_invariant
    (s : MonetaryState)
    (k : ℝ)
    (hk : 0 < k) :
    (s.rescaleUnit k hk).velocity =
      s.velocity := by
  rfl

/-- Trade volume is invariant under monetary unit rescaling. -/
theorem rescaleUnit_tradeVolume_invariant
    (s : MonetaryState)
    (k : ℝ)
    (hk : 0 < k) :
    (s.rescaleUnit k hk).tradeVolume =
      s.tradeVolume := by
  rfl

#print axioms rescaleUnit_velocity_invariant
#print axioms rescaleUnit_tradeVolume_invariant


/-- Real money balances measured relative
    to the aggregate price level. -/
def RealMoneyBalance
    (s : MonetaryState) : ℝ :=
  s.moneyStock / s.priceLevel

/-- Real money balances are invariant
    under monetary unit rescaling. -/
theorem rescaleUnit_realMoneyBalance_invariant
    (s : MonetaryState)
    (k : ℝ)
    (hk : 0 < k) :
    RealMoneyBalance (s.rescaleUnit k hk) =
      RealMoneyBalance s := by
  change
    (k * s.moneyStock) / (k * s.priceLevel) =
      s.moneyStock / s.priceLevel
  apply (div_eq_div_iff
    (ne_of_gt (mul_pos hk s.priceLevel_pos))
    (ne_of_gt s.priceLevel_pos)).2
  ring

#print axioms rescaleUnit_realMoneyBalance_invariant



/-- A monetary state is determined by its four
    aggregate economic variables. -/
theorem monetaryState_eq_of_components
    (s₁ s₂ : MonetaryState)
    (hM : s₁.moneyStock = s₂.moneyStock)
    (hV : s₁.velocity = s₂.velocity)
    (hP : s₁.priceLevel = s₂.priceLevel)
    (hT : s₁.tradeVolume = s₂.tradeVolume) :
    s₁ = s₂ := by
  cases s₁
  cases s₂
  simp_all

#print axioms monetaryState_eq_of_components



/-- Monetary unit rescaling is reversible. -/
theorem rescaleUnit_inverse
    (s : MonetaryState)
    (k : ℝ)
    (hk : 0 < k) :
    (s.rescaleUnit k hk).rescaleUnit
      k⁻¹ (inv_pos.mpr hk) = s := by
  apply monetaryState_eq_of_components
  · change k⁻¹ * (k * s.moneyStock) = s.moneyStock
    field_simp [ne_of_gt hk]
  · rfl
  · change k⁻¹ * (k * s.priceLevel) = s.priceLevel
    field_simp [ne_of_gt hk]
  · rfl

#print axioms rescaleUnit_inverse


/-- Two monetary states are unit-equivalent if one
    is obtained from the other by positive rescaling. -/
def MonetaryUnitEquivalent
    (s₁ s₂ : MonetaryState) : Prop :=
  ∃ (k : ℝ) (hk : 0 < k),
    s₁.rescaleUnit k hk = s₂


/-- Necessary and sufficient condition for two
    monetary states to be unit-equivalent. -/
theorem monetaryUnitEquivalent_iff
    (s₁ s₂ : MonetaryState) :
    MonetaryUnitEquivalent s₁ s₂ ↔
      s₁.velocity = s₂.velocity ∧
      s₁.tradeVolume = s₂.tradeVolume := by
  constructor
  · intro h
    obtain ⟨k, hk, heq⟩ := h
    constructor
    · calc
        s₁.velocity =
            (s₁.rescaleUnit k hk).velocity := rfl
        _ = s₂.velocity := by rw [heq]
    · calc
        s₁.tradeVolume =
            (s₁.rescaleUnit k hk).tradeVolume := rfl
        _ = s₂.tradeVolume := by rw [heq]
  · intro h
    obtain ⟨hV, hT⟩ := h
    let k : ℝ := s₂.moneyStock / s₁.moneyStock
    have hk : 0 < k :=
      div_pos s₂.moneyStock_pos s₁.moneyStock_pos
    refine ⟨k, hk, ?_⟩
    apply monetaryState_eq_of_components
    · change k * s₁.moneyStock = s₂.moneyStock
      dsimp [k]
      exact div_mul_cancel₀ _
        (ne_of_gt s₁.moneyStock_pos)
    · exact hV
    · change k * s₁.priceLevel = s₂.priceLevel
      have hp := fisher_proportionality s₁ s₂ hV hT
      have hp' : s₂.priceLevel / s₁.priceLevel = k := hp
      rw [← hp']
      exact div_mul_cancel₀ _
        (ne_of_gt s₁.priceLevel_pos)
    · exact hT

#print axioms monetaryUnitEquivalent_iff



/-!
## Extended equation of exchange

Money and deposit currency are distinguished
by their stocks and velocities.
-/

/-- An aggregate monetary economy with money
    and deposit currency. -/
structure ExtendedMonetaryState where
  moneyStock : ℝ
  moneyVelocity : ℝ
  depositStock : ℝ
  depositVelocity : ℝ
  priceLevel : ℝ
  tradeVolume : ℝ
  moneyStock_nonneg : 0 ≤ moneyStock
  moneyVelocity_nonneg : 0 ≤ moneyVelocity
  depositStock_nonneg : 0 ≤ depositStock
  depositVelocity_nonneg : 0 ≤ depositVelocity
  priceLevel_pos : 0 < priceLevel
  tradeVolume_pos : 0 < tradeVolume
  exchange_eq :
    moneyStock * moneyVelocity +
      depositStock * depositVelocity =
        priceLevel * tradeVolume



/-- The price level implied by the extended
    equation of exchange. -/
theorem extended_priceLevel_eq
    (s : ExtendedMonetaryState) :
    s.priceLevel =
      (s.moneyStock * s.moneyVelocity +
        s.depositStock * s.depositVelocity) /
          s.tradeVolume := by
  apply (eq_div_iff
    (ne_of_gt s.tradeVolume_pos)).2
  exact s.exchange_eq.symm

#print axioms extended_priceLevel_eq


/-- The extended equation reduces to the ordinary
    equation when deposit currency is absent. -/
theorem extendedExchange_without_deposits
    (s : ExtendedMonetaryState)
    (hD : s.depositStock = 0) :
    s.moneyStock * s.moneyVelocity =
      s.priceLevel * s.tradeVolume := by
  have h := s.exchange_eq
  simpa [hD] using h

#print axioms extendedExchange_without_deposits



/-- Embed an ordinary monetary state into the
    extended model without deposit currency. -/
def MonetaryState.toExtended
    (s : MonetaryState) : ExtendedMonetaryState where
  moneyStock := s.moneyStock
  moneyVelocity := s.velocity
  depositStock := 0
  depositVelocity := 0
  priceLevel := s.priceLevel
  tradeVolume := s.tradeVolume
  moneyStock_nonneg := le_of_lt s.moneyStock_pos
  moneyVelocity_nonneg := le_of_lt s.velocity_pos
  depositStock_nonneg := le_refl 0
  depositVelocity_nonneg := le_refl 0
  priceLevel_pos := s.priceLevel_pos
  tradeVolume_pos := s.tradeVolume_pos
  exchange_eq := by
    simpa using s.exchange_eq


/-- Combined stock of money and deposit currency. -/
def ExtendedMonetaryState.totalMoneyStock
    (s : ExtendedMonetaryState) : ℝ :=
  s.moneyStock + s.depositStock

/-- Total monetary expenditure. -/
def ExtendedMonetaryState.totalExpenditure
    (s : ExtendedMonetaryState) : ℝ :=
  s.moneyStock * s.moneyVelocity +
    s.depositStock * s.depositVelocity

/-- Stock-weighted aggregate velocity. -/
def ExtendedMonetaryState.aggregateVelocity
    (s : ExtendedMonetaryState) : ℝ :=
  s.totalExpenditure / s.totalMoneyStock

/-- The extended equation can be expressed
    using total money stock and aggregate velocity. -/
theorem extendedExchange_aggregate
    (s : ExtendedMonetaryState)
    (hM : 0 < s.totalMoneyStock) :
    s.totalMoneyStock * s.aggregateVelocity =
      s.priceLevel * s.tradeVolume := by
  unfold ExtendedMonetaryState.aggregateVelocity
  rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hM)]
  exact s.exchange_eq

#print axioms extendedExchange_aggregate


/-- Extended proportionality under common scaling
    of money and deposit stocks, with constant
    velocities and trade volume. -/
theorem extended_fisher_proportionality
    (s₁ s₂ : ExtendedMonetaryState)
    (k : ℝ)
    (hM : s₂.moneyStock = k * s₁.moneyStock)
    (hD : s₂.depositStock = k * s₁.depositStock)
    (hV : s₂.moneyVelocity = s₁.moneyVelocity)
    (hDV : s₂.depositVelocity = s₁.depositVelocity)
    (hT : s₂.tradeVolume = s₁.tradeVolume) :
    s₂.priceLevel = k * s₁.priceLevel := by
  have h₁ := s₁.exchange_eq
  have h₂ := s₂.exchange_eq
  rw [hM, hD, hV, hDV, hT] at h₂
  apply mul_right_cancel₀
    (ne_of_gt s₁.tradeVolume_pos)
  calc
    s₂.priceLevel * s₁.tradeVolume =
        (k * s₁.moneyStock) * s₁.moneyVelocity +
          (k * s₁.depositStock) *
            s₁.depositVelocity := h₂.symm
    _ = k * (s₁.moneyStock * s₁.moneyVelocity +
          s₁.depositStock * s₁.depositVelocity) := by
        ring
    _ = k * (s₁.priceLevel * s₁.tradeVolume) := by
        rw [h₁]
    _ = (k * s₁.priceLevel) *
          s₁.tradeVolume := by ring

#print axioms extended_fisher_proportionality


/-- Positive trade value implies a positive
    combined monetary stock. -/
theorem extended_totalMoneyStock_pos
    (s : ExtendedMonetaryState) :
    0 < s.totalMoneyStock := by
  unfold ExtendedMonetaryState.totalMoneyStock
  by_contra h
  have hsum :
      s.moneyStock + s.depositStock ≤ 0 :=
    le_of_not_gt h
  have hM : s.moneyStock = 0 := by
    linarith [s.moneyStock_nonneg,
      s.depositStock_nonneg]
  have hD : s.depositStock = 0 := by
    linarith [s.moneyStock_nonneg,
      s.depositStock_nonneg]
  have he := s.exchange_eq
  rw [hM, hD, zero_mul, zero_mul, add_zero] at he
  exact (ne_of_gt
    (mul_pos s.priceLevel_pos s.tradeVolume_pos))
      he.symm

#print axioms extended_totalMoneyStock_pos



/-- Aggregate an extended monetary state into
    an ordinary monetary state. -/
def ExtendedMonetaryState.toAggregate
    (s : ExtendedMonetaryState) : MonetaryState where
  moneyStock := s.totalMoneyStock
  velocity := s.aggregateVelocity
  priceLevel := s.priceLevel
  tradeVolume := s.tradeVolume
  moneyStock_pos := extended_totalMoneyStock_pos s
  velocity_pos := by
    unfold ExtendedMonetaryState.aggregateVelocity
    apply div_pos
    · unfold ExtendedMonetaryState.totalExpenditure
      rw [s.exchange_eq]
      exact mul_pos s.priceLevel_pos s.tradeVolume_pos
    · exact extended_totalMoneyStock_pos s
  priceLevel_pos := s.priceLevel_pos
  tradeVolume_pos := s.tradeVolume_pos
  exchange_eq :=
    extendedExchange_aggregate s
      (extended_totalMoneyStock_pos s)


/-- Necessary and sufficient condition for
    proportionality between total monetary stock
    and the aggregate price level. -/
theorem extended_fisher_proportionality_iff
    (s₁ s₂ : ExtendedMonetaryState) :
    s₂.priceLevel / s₁.priceLevel =
      s₂.totalMoneyStock / s₁.totalMoneyStock ↔
    s₂.aggregateVelocity / s₂.tradeVolume =
      s₁.aggregateVelocity / s₁.tradeVolume := by
  exact fisher_proportionality_iff
    s₁.toAggregate s₂.toAggregate

#print axioms extended_fisher_proportionality_iff


/-- Construct an extended monetary state from
    stocks, velocities and trade volume. -/
def ExtendedMonetaryState.fromStocks
    (M V D W T : ℝ)
    (hM : 0 ≤ M)
    (hV : 0 ≤ V)
    (hD : 0 ≤ D)
    (hW : 0 ≤ W)
    (hT : 0 < T)
    (hE : 0 < M * V + D * W) :
    ExtendedMonetaryState where
  moneyStock := M
  moneyVelocity := V
  depositStock := D
  depositVelocity := W
  priceLevel := (M * V + D * W) / T
  tradeVolume := T
  moneyStock_nonneg := hM
  moneyVelocity_nonneg := hV
  depositStock_nonneg := hD
  depositVelocity_nonneg := hW
  priceLevel_pos := div_pos hE hT
  tradeVolume_pos := hT
  exchange_eq := by
    rw [div_mul_cancel₀ _ (ne_of_gt hT)]


/-- Equal total monetary stocks do not imply
    equal price levels, even with equal individual
    velocities and equal trade volume. -/
theorem sameTotalMoney_differentPrice_possible :
    ∃ s₁ s₂ : ExtendedMonetaryState,
      s₁.totalMoneyStock = s₂.totalMoneyStock ∧
      s₁.moneyVelocity = s₂.moneyVelocity ∧
      s₁.depositVelocity = s₂.depositVelocity ∧
      s₁.tradeVolume = s₂.tradeVolume ∧
      s₁.moneyStock ≠ s₂.moneyStock ∧
      s₁.priceLevel < s₂.priceLevel := by
  refine ⟨
    ExtendedMonetaryState.fromStocks
      80 2 20 8 100
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    ExtendedMonetaryState.fromStocks
      20 2 80 8 100
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [ExtendedMonetaryState.fromStocks,
      ExtendedMonetaryState.totalMoneyStock]

#print axioms sameTotalMoney_differentPrice_possible


/-!
## Algebraic identity and causal identification

The equation of exchange constrains monetary
variables without specifying a causal direction.
-/

/-- Money stock expressed in terms of the
    other three aggregate variables. -/
theorem moneyStock_eq_price_trade_div_velocity
    (s : MonetaryState) :
    s.moneyStock =
      s.priceLevel * s.tradeVolume / s.velocity := by
  apply (eq_div_iff
    (ne_of_gt s.velocity_pos)).2
  exact s.exchange_eq

/-- Velocity expressed in terms of the
    other three aggregate variables. -/
theorem velocity_eq_price_trade_div_money
    (s : MonetaryState) :
    s.velocity =
      s.priceLevel * s.tradeVolume / s.moneyStock := by
  apply (eq_div_iff
    (ne_of_gt s.moneyStock_pos)).2
  calc
    s.velocity * s.moneyStock =
        s.moneyStock * s.velocity := by ring
    _ = s.priceLevel * s.tradeVolume :=
        s.exchange_eq

/-- Trade volume expressed in terms of the
    other three aggregate variables. -/
theorem tradeVolume_eq_money_velocity_div_price
    (s : MonetaryState) :
    s.tradeVolume =
      s.moneyStock * s.velocity / s.priceLevel := by
  apply (eq_div_iff
    (ne_of_gt s.priceLevel_pos)).2
  calc
    s.tradeVolume * s.priceLevel =
        s.priceLevel * s.tradeVolume := by ring
    _ = s.moneyStock * s.velocity :=
        s.exchange_eq.symm

#print axioms moneyStock_eq_price_trade_div_velocity
#print axioms velocity_eq_price_trade_div_money
#print axioms tradeVolume_eq_money_velocity_div_price


/-- Any positive combination of money stock
    and price level is compatible with the
    equation of exchange. -/
theorem arbitrary_money_price_compatible
    (m p : ℝ)
    (hm : 0 < m)
    (hp : 0 < p) :
    ∃ s : MonetaryState,
      s.moneyStock = m ∧
      s.priceLevel = p := by
  let s : MonetaryState :=
    { moneyStock := m
      velocity := p
      priceLevel := p
      tradeVolume := m
      moneyStock_pos := hm
      velocity_pos := hp
      priceLevel_pos := hp
      tradeVolume_pos := hm
      exchange_eq := by ring }
  exact ⟨s, rfl, rfl⟩

#print axioms arbitrary_money_price_compatible


/-- Every positive price response function
    is compatible with the equation of exchange
    when velocity and trade volume are unrestricted
    apart from positivity. -/
theorem arbitrary_price_response_compatible
    (f : ℝ → ℝ)
    (hf : ∀ m : ℝ, 0 < m → 0 < f m) :
    ∃ response :
        (m : ℝ) → 0 < m → MonetaryState,
      ∀ (m : ℝ) (hm : 0 < m),
        (response m hm).moneyStock = m ∧
        (response m hm).priceLevel = f m := by
  let response :
      (m : ℝ) → 0 < m → MonetaryState :=
    fun m hm =>
      { moneyStock := m
        velocity := f m
        priceLevel := f m
        tradeVolume := m
        moneyStock_pos := hm
        velocity_pos := hf m hm
        priceLevel_pos := hf m hm
        tradeVolume_pos := hm
        exchange_eq := by ring }
  refine ⟨response, ?_⟩
  intro m hm
  exact ⟨rfl, rfl⟩

#print axioms arbitrary_price_response_compatible

/-- Any positive target money stock and price
    level are compatible with the equation of
    exchange, even when trade volume is fixed
    at its initial level. -/
theorem arbitrary_price_at_fixed_trade
    (s₀ : MonetaryState)
    (m p : ℝ)
    (hm : 0 < m)
    (hp : 0 < p) :
    ∃ s : MonetaryState,
      s.moneyStock = m ∧
      s.tradeVolume = s₀.tradeVolume ∧
      s.priceLevel = p := by
  let s : MonetaryState :=
    { moneyStock := m
      velocity := p * s₀.tradeVolume / m
      priceLevel := p
      tradeVolume := s₀.tradeVolume
      moneyStock_pos := hm
      velocity_pos :=
        div_pos (mul_pos hp s₀.tradeVolume_pos) hm
      priceLevel_pos := hp
      tradeVolume_pos := s₀.tradeVolume_pos
      exchange_eq := by
        calc
          m * (p * s₀.tradeVolume / m) =
              (p * s₀.tradeVolume / m) * m := by
                ring
          _ = p * s₀.tradeVolume :=
            div_mul_cancel₀ _ (ne_of_gt hm) }
  exact ⟨s, rfl, rfl, rfl⟩

#print axioms arbitrary_price_at_fixed_trade


/-- For any increase in money stock, rising,
    constant and falling price levels are all
    compatible with the equation of exchange,
    even at fixed trade volume. -/
theorem money_increase_price_response_nonidentified
    (s₀ : MonetaryState)
    (m : ℝ)
    (hm : s₀.moneyStock < m) :
    ∃ sUp sSame sDown : MonetaryState,
      sUp.moneyStock = m ∧
      sSame.moneyStock = m ∧
      sDown.moneyStock = m ∧
      sUp.tradeVolume = s₀.tradeVolume ∧
      sSame.tradeVolume = s₀.tradeVolume ∧
      sDown.tradeVolume = s₀.tradeVolume ∧
      s₀.priceLevel < sUp.priceLevel ∧
      sSame.priceLevel = s₀.priceLevel ∧
      sDown.priceLevel < s₀.priceLevel := by
  have hm_pos : 0 < m :=
    lt_trans s₀.moneyStock_pos hm

  have hpUp : 0 < 2 * s₀.priceLevel := by
    linarith [s₀.priceLevel_pos]

  have hpDown : 0 < s₀.priceLevel / 2 := by
    linarith [s₀.priceLevel_pos]

  obtain ⟨sUp, hUM, hUT, hUP⟩ :=
    arbitrary_price_at_fixed_trade
      s₀ m (2 * s₀.priceLevel) hm_pos hpUp

  obtain ⟨sSame, hSM, hST, hSP⟩ :=
    arbitrary_price_at_fixed_trade
      s₀ m s₀.priceLevel hm_pos s₀.priceLevel_pos

  obtain ⟨sDown, hDM, hDT, hDP⟩ :=
    arbitrary_price_at_fixed_trade
      s₀ m (s₀.priceLevel / 2) hm_pos hpDown

  refine ⟨sUp, sSame, sDown,
    hUM, hSM, hDM,
    hUT, hST, hDT,
    ?_, hSP, ?_⟩
  · rw [hUP]
    linarith [s₀.priceLevel_pos]
  · rw [hDP]
    linarith [s₀.priceLevel_pos]

#print axioms money_increase_price_response_nonidentified

end

end MonetaryTheory
