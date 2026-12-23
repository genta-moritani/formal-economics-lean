import MonetaryTheory.QuantityTheory

/-!
# Transaction-to-aggregate bridge for Fisher's equation of exchange

This module uses a supplied reference price for each transaction.  Economically,
each reference price must refer to the same commodity, quality, and quantity unit
as the current transaction price.  No commodity ontology is introduced here.

`averageMoneyStock` denotes the average stock over the same period as the
transactions.  Its empirical construction is external to this model; the parameter
name alone does not verify that a valid averaging procedure was used.
-/

namespace MonetaryTheory

noncomputable section

/-- Current quantities valued at supplied reference prices. -/
def TradeVolumeAtReferencePrices {n : ℕ}
    (transactions : Fin n → Transaction)
    (referencePrice : Fin n → ℝ) : ℝ :=
  ∑ i, referencePrice i * (transactions i).quantity

/-- Current transaction value relative to its reference-price value. -/
def PriceLevelAtReferencePrices {n : ℕ}
    (transactions : Fin n → Transaction)
    (referencePrice : Fin n → ℝ) : ℝ :=
  TotalTradeValue transactions /
    TradeVolumeAtReferencePrices transactions referencePrice

/-- The base-price decomposition preserves current transaction value. -/
theorem priceLevel_mul_tradeVolume_eq_totalTradeValue {n : ℕ}
    (transactions : Fin n → Transaction)
    (referencePrice : Fin n → ℝ)
    (hT : TradeVolumeAtReferencePrices
      transactions referencePrice ≠ 0) :
    PriceLevelAtReferencePrices transactions referencePrice *
        TradeVolumeAtReferencePrices transactions referencePrice =
      TotalTradeValue transactions := by
  unfold PriceLevelAtReferencePrices
  exact div_mul_cancel₀ _ hT

/-- Positive reference prices and at least one positive quantity suffice for
positive reference-price trade volume. -/
theorem tradeVolumeAtReferencePrices_pos {n : ℕ}
    (transactions : Fin n → Transaction)
    (referencePrice : Fin n → ℝ)
    (hR : ∀ i, 0 < referencePrice i)
    (hQ : ∃ i, 0 < (transactions i).quantity) :
    0 < TradeVolumeAtReferencePrices transactions referencePrice := by
  unfold TradeVolumeAtReferencePrices
  obtain ⟨i, hi⟩ := hQ
  apply Finset.sum_pos'
  · intro j _
    exact mul_nonneg (le_of_lt (hR j)) (transactions j).quantity_nonneg
  · exact ⟨i, Finset.mem_univ i, mul_pos (hR i) hi⟩

/-- Positive current value and positive reference trade volume imply a positive
price index. -/
theorem priceLevelAtReferencePrices_pos {n : ℕ}
    (transactions : Fin n → Transaction)
    (referencePrice : Fin n → ℝ)
    (hE : 0 < TotalTradeValue transactions)
    (hT : 0 < TradeVolumeAtReferencePrices
      transactions referencePrice) :
    0 < PriceLevelAtReferencePrices transactions referencePrice := by
  exact div_pos hE hT

/-- Positive current value and positive period-average money imply positive
transaction velocity. -/
theorem velocity_pos_of_totalTradeValue_pos {n : ℕ}
    (transactions : Fin n → Transaction)
    (averageMoneyStock : ℝ)
    (hM : 0 < averageMoneyStock)
    (hE : 0 < TotalTradeValue transactions) :
    0 < Velocity transactions averageMoneyStock := by
  unfold Velocity
  apply div_pos
  · rw [aggregateExchange transactions]
    exact hE
  · exact hM

/-- Construct an aggregate monetary state from transactions and a base-price
aggregation rule.  The exchange equation is derived, not supplied independently. -/
def MonetaryState.fromTransactionsAtReferencePrices {n : ℕ}
    (transactions : Fin n → Transaction)
    (referencePrice : Fin n → ℝ)
    (averageMoneyStock : ℝ)
    (hM : 0 < averageMoneyStock)
    (hE : 0 < TotalTradeValue transactions)
    (hT : 0 < TradeVolumeAtReferencePrices
      transactions referencePrice) : MonetaryState where
  moneyStock := averageMoneyStock
  velocity := Velocity transactions averageMoneyStock
  priceLevel := PriceLevelAtReferencePrices transactions referencePrice
  tradeVolume := TradeVolumeAtReferencePrices transactions referencePrice
  moneyStock_pos := hM
  velocity_pos := velocity_pos_of_totalTradeValue_pos
    transactions averageMoneyStock hM hE
  priceLevel_pos := priceLevelAtReferencePrices_pos
    transactions referencePrice hE hT
  tradeVolume_pos := hT
  exchange_eq := by
    calc
      averageMoneyStock * Velocity transactions averageMoneyStock =
          TotalTradeValue transactions :=
        equationOfExchange transactions averageMoneyStock hM
      _ = PriceLevelAtReferencePrices transactions referencePrice *
          TradeVolumeAtReferencePrices transactions referencePrice :=
        (priceLevel_mul_tradeVolume_eq_totalTradeValue
          transactions referencePrice (ne_of_gt hT)).symm

/-- Restatement exposing that the constructed aggregate equation follows from
the transaction-level equation and value preservation. -/
theorem fromTransactionsAtReferencePrices_exchange_eq {n : ℕ}
    (transactions : Fin n → Transaction)
    (referencePrice : Fin n → ℝ)
    (averageMoneyStock : ℝ)
    (hM : 0 < averageMoneyStock)
    (hE : 0 < TotalTradeValue transactions)
    (hT : 0 < TradeVolumeAtReferencePrices
      transactions referencePrice) :
    let s := MonetaryState.fromTransactionsAtReferencePrices
      transactions referencePrice averageMoneyStock hM hE hT
    s.moneyStock * s.velocity = s.priceLevel * s.tradeVolume := by
  exact (MonetaryState.fromTransactionsAtReferencePrices
    transactions referencePrice averageMoneyStock hM hE hT).exchange_eq

/-! ## Aggregation assumption audit -/

theorem positive_value_has_positive_factorization
    (X : ℝ) (hX : 0 < X) :
    ∃ P T : ℝ, 0 < P ∧ 0 < T ∧ X = P * T := by
  exact ⟨1, X, by norm_num, hX, by ring⟩

theorem positive_value_factorization_family
    (X k : ℝ) (hX : 0 < X) (hk : 0 < k) :
    0 < X / k ∧ X = k * (X / k) := by
  constructor
  · exact div_pos hX hk
  · field_simp [ne_of_gt hk]

theorem aggregate_factorization_not_unique
    (X : ℝ) (hX : 0 < X) :
    ∃ P₁ T₁ P₂ T₂ : ℝ,
      0 < P₁ ∧ 0 < T₁ ∧ 0 < P₂ ∧ 0 < T₂ ∧
      X = P₁ * T₁ ∧ X = P₂ * T₂ ∧
      P₁ ≠ P₂ ∧ T₁ ≠ T₂ := by
  refine ⟨1, X, 2, X / 2, by norm_num, hX, by norm_num,
    div_pos hX (by norm_num), ?_, ?_, by norm_num, ?_⟩
  · ring
  · field_simp
  · have h : X / 2 < X := by linarith
    exact ne_of_gt h

theorem priceLevel_unique_given_tradeVolume
    (X P₁ P₂ T : ℝ) (hT : T ≠ 0)
    (h₁ : X = P₁ * T) (h₂ : X = P₂ * T) :
    P₁ = P₂ := by
  apply mul_right_cancel₀ hT
  rw [← h₁, ← h₂]

theorem tradeVolume_unique_given_priceLevel
    (X P T₁ T₂ : ℝ) (hP : P ≠ 0)
    (h₁ : X = P * T₁) (h₂ : X = P * T₂) :
    T₁ = T₂ := by
  apply mul_left_cancel₀ hP
  rw [← h₁, ← h₂]

theorem priceLevel_eq_iff_referenceTradeVolume_eq {n : ℕ}
    (transactions : Fin n → Transaction)
    (r₁ r₂ : Fin n → ℝ)
    (hE : TotalTradeValue transactions ≠ 0)
    (hT₁ : TradeVolumeAtReferencePrices transactions r₁ ≠ 0)
    (hT₂ : TradeVolumeAtReferencePrices transactions r₂ ≠ 0) :
    PriceLevelAtReferencePrices transactions r₁ =
        PriceLevelAtReferencePrices transactions r₂ ↔
      TradeVolumeAtReferencePrices transactions r₁ =
        TradeVolumeAtReferencePrices transactions r₂ := by
  unfold PriceLevelAtReferencePrices
  constructor
  · intro h
    field_simp [hT₁, hT₂] at h
    exact h.symm
  · intro h
    rw [h]

/-- A transaction with prescribed nonnegative quantity and price. -/
def TransactionFromPriceQuantity
    (q p : ℝ) (hq : 0 ≤ q) (hp : 0 ≤ p) : Transaction where
  quantity := q
  price := p
  payment := p * q
  quantity_nonneg := hq
  price_nonneg := hp
  payment_eq := rfl

def InformationLossTransactions₁ : Fin 2 → Transaction :=
  ![TransactionFromPriceQuantity 1 1 (by norm_num) (by norm_num),
    TransactionFromPriceQuantity 1 1 (by norm_num) (by norm_num)]

def InformationLossTransactions₂ : Fin 2 → Transaction :=
  ![TransactionFromPriceQuantity (1 / 2) 1 (by norm_num) (by norm_num),
    TransactionFromPriceQuantity (3 / 2) 1 (by norm_num) (by norm_num)]

def InformationLossReferencePrice : Fin 2 → ℝ := fun _ => 1

theorem informationLoss_transactions_distinct :
    InformationLossTransactions₁ ≠ InformationLossTransactions₂ := by
  intro h
  have h0 := congrFun h 0
  have hq := congrArg Transaction.quantity h0
  norm_num [InformationLossTransactions₁, InformationLossTransactions₂,
    TransactionFromPriceQuantity] at hq

theorem informationLoss_same_aggregate_state
    (averageMoneyStock : ℝ) (hM : 0 < averageMoneyStock) :
    MonetaryState.fromTransactionsAtReferencePrices
      InformationLossTransactions₁ InformationLossReferencePrice
      averageMoneyStock hM (by norm_num [TotalTradeValue,
        InformationLossTransactions₁, TransactionFromPriceQuantity,
        Fin.sum_univ_two])
      (by norm_num [TradeVolumeAtReferencePrices,
        InformationLossTransactions₁, InformationLossReferencePrice,
        TransactionFromPriceQuantity, Fin.sum_univ_two]) =
    MonetaryState.fromTransactionsAtReferencePrices
      InformationLossTransactions₂ InformationLossReferencePrice
      averageMoneyStock hM (by norm_num [TotalTradeValue,
        InformationLossTransactions₂, TransactionFromPriceQuantity,
        Fin.sum_univ_two])
      (by norm_num [TradeVolumeAtReferencePrices,
        InformationLossTransactions₂, InformationLossReferencePrice,
        TransactionFromPriceQuantity, Fin.sum_univ_two]) := by
  apply monetaryState_eq_of_components
  · rfl
  · change Velocity InformationLossTransactions₁ averageMoneyStock =
      Velocity InformationLossTransactions₂ averageMoneyStock
    simp [Velocity, TotalPayments, InformationLossTransactions₁,
      InformationLossTransactions₂, TransactionFromPriceQuantity,
      Fin.sum_univ_two]
    ring_nf
  · change PriceLevelAtReferencePrices
        InformationLossTransactions₁ InformationLossReferencePrice =
      PriceLevelAtReferencePrices
        InformationLossTransactions₂ InformationLossReferencePrice
    norm_num [PriceLevelAtReferencePrices, TotalTradeValue,
      TradeVolumeAtReferencePrices, InformationLossTransactions₁,
      InformationLossTransactions₂, InformationLossReferencePrice,
      TransactionFromPriceQuantity, Fin.sum_univ_two]
  · change TradeVolumeAtReferencePrices
        InformationLossTransactions₁ InformationLossReferencePrice =
      TradeVolumeAtReferencePrices
        InformationLossTransactions₂ InformationLossReferencePrice
    norm_num [TradeVolumeAtReferencePrices, InformationLossTransactions₁,
      InformationLossTransactions₂, InformationLossReferencePrice,
      TransactionFromPriceQuantity, Fin.sum_univ_two]

/-! ## Scale transformations -/

/-- Scale current prices and payments, leaving quantities unchanged. -/
def Transaction.scaleCurrentPrice
    (t : Transaction) (k : ℝ) (hk : 0 ≤ k) : Transaction where
  quantity := t.quantity
  price := k * t.price
  payment := k * t.payment
  quantity_nonneg := t.quantity_nonneg
  price_nonneg := mul_nonneg hk t.price_nonneg
  payment_eq := by rw [t.payment_eq]; ring

def ScaleCurrentPrices {n : ℕ}
    (transactions : Fin n → Transaction)
    (k : ℝ) (hk : 0 ≤ k) : Fin n → Transaction :=
  fun i => (transactions i).scaleCurrentPrice k hk

theorem totalTradeValue_scaleCurrentPrices {n : ℕ}
    (transactions : Fin n → Transaction)
    (k : ℝ) (hk : 0 ≤ k) :
    TotalTradeValue (ScaleCurrentPrices transactions k hk) =
      k * TotalTradeValue transactions := by
  unfold TotalTradeValue ScaleCurrentPrices Transaction.scaleCurrentPrice
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem totalPayments_scaleCurrentPrices {n : ℕ}
    (transactions : Fin n → Transaction)
    (k : ℝ) (hk : 0 ≤ k) :
    TotalPayments (ScaleCurrentPrices transactions k hk) =
      k * TotalPayments transactions := by
  unfold TotalPayments ScaleCurrentPrices Transaction.scaleCurrentPrice
  rw [Finset.mul_sum]

theorem tradeVolume_scaleCurrentPrices {n : ℕ}
    (transactions : Fin n → Transaction)
    (referencePrice : Fin n → ℝ)
    (k : ℝ) (hk : 0 ≤ k) :
    TradeVolumeAtReferencePrices
      (ScaleCurrentPrices transactions k hk) referencePrice =
    TradeVolumeAtReferencePrices transactions referencePrice := by
  rfl

theorem priceLevel_scaleCurrentPrices {n : ℕ}
    (transactions : Fin n → Transaction)
    (referencePrice : Fin n → ℝ)
    (k : ℝ) (hk : 0 ≤ k) :
    PriceLevelAtReferencePrices
      (ScaleCurrentPrices transactions k hk) referencePrice =
    k * PriceLevelAtReferencePrices transactions referencePrice := by
  rw [PriceLevelAtReferencePrices, PriceLevelAtReferencePrices,
    totalTradeValue_scaleCurrentPrices, tradeVolume_scaleCurrentPrices]
  ring

theorem velocity_scaleCurrentPrices_and_money {n : ℕ}
    (transactions : Fin n → Transaction)
    (averageMoneyStock k : ℝ)
    (hM : averageMoneyStock ≠ 0)
    (hk : 0 < k) :
    Velocity (ScaleCurrentPrices transactions k (le_of_lt hk))
        (k * averageMoneyStock) =
      Velocity transactions averageMoneyStock := by
  unfold Velocity
  rw [totalPayments_scaleCurrentPrices]
  field_simp [ne_of_gt hk, hM]

theorem tradeVolume_scaleReferencePrices {n : ℕ}
    (transactions : Fin n → Transaction)
    (referencePrice : Fin n → ℝ)
    (k : ℝ) :
    TradeVolumeAtReferencePrices transactions
        (fun i => k * referencePrice i) =
      k * TradeVolumeAtReferencePrices transactions referencePrice := by
  unfold TradeVolumeAtReferencePrices
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem priceLevel_scaleReferencePrices {n : ℕ}
    (transactions : Fin n → Transaction)
    (referencePrice : Fin n → ℝ)
    (k : ℝ) (hk : k ≠ 0) :
    PriceLevelAtReferencePrices transactions
        (fun i => k * referencePrice i) =
      k⁻¹ * PriceLevelAtReferencePrices transactions referencePrice := by
  unfold PriceLevelAtReferencePrices
  rw [tradeVolume_scaleReferencePrices]
  field_simp

theorem priceLevel_scaleCurrentAndReferencePrices {n : ℕ}
    (transactions : Fin n → Transaction)
    (referencePrice : Fin n → ℝ)
    (k : ℝ) (hk : 0 < k) :
    PriceLevelAtReferencePrices
      (ScaleCurrentPrices transactions k (le_of_lt hk))
      (fun i => k * referencePrice i) =
    PriceLevelAtReferencePrices transactions referencePrice := by
  unfold PriceLevelAtReferencePrices
  rw [totalTradeValue_scaleCurrentPrices, tradeVolume_scaleReferencePrices]
  exact mul_div_mul_left _ _ (ne_of_gt hk)

/-! ## Purchasing power -/

/-- Purchasing power of one monetary unit relative to a specified price index. -/
def PurchasingPowerPerUnit (priceLevel : ℝ) : ℝ := priceLevel⁻¹

/-- Purchasing power of a nominal balance at a specified price level. -/
def PurchasingPowerOfBalance
    (nominalBalance priceLevel : ℝ) : ℝ :=
  nominalBalance / priceLevel

theorem purchasingPowerPerUnit_eq_one_div
    (P : ℝ) : PurchasingPowerPerUnit P = 1 / P := by
  simp [PurchasingPowerPerUnit]

theorem purchasingPowerPerUnit_pos
    (P : ℝ) (hP : 0 < P) :
    0 < PurchasingPowerPerUnit P := by
  exact inv_pos.mpr hP

theorem purchasingPowerPerUnit_anti
    {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (h : P₁ < P₂) :
    PurchasingPowerPerUnit P₂ < PurchasingPowerPerUnit P₁ := by
  unfold PurchasingPowerPerUnit
  simpa only [one_div] using one_div_lt_one_div_of_lt hP₁ h

theorem purchasingPowerOfBalance_eq_balance_mul_perUnit
    (B P : ℝ) :
    PurchasingPowerOfBalance B P =
      B * PurchasingPowerPerUnit P := by
  rfl

theorem purchasingPower_currentPriceScale {n : ℕ}
    (transactions : Fin n → Transaction)
    (referencePrice : Fin n → ℝ)
    (k : ℝ) (hk : 0 < k) :
    PurchasingPowerPerUnit
      (PriceLevelAtReferencePrices
        (ScaleCurrentPrices transactions k (le_of_lt hk)) referencePrice) =
    k⁻¹ * PurchasingPowerPerUnit
      (PriceLevelAtReferencePrices transactions referencePrice) := by
  rw [priceLevel_scaleCurrentPrices]
  simp [PurchasingPowerPerUnit, mul_inv_rev]
  ring

theorem purchasingPower_jointPriceScale {n : ℕ}
    (transactions : Fin n → Transaction)
    (referencePrice : Fin n → ℝ)
    (k : ℝ) (hk : 0 < k) :
    PurchasingPowerPerUnit
      (PriceLevelAtReferencePrices
        (ScaleCurrentPrices transactions k (le_of_lt hk))
        (fun i => k * referencePrice i)) =
    PurchasingPowerPerUnit
      (PriceLevelAtReferencePrices transactions referencePrice) := by
  rw [priceLevel_scaleCurrentAndReferencePrices transactions referencePrice k hk]

theorem purchasingPower_referencePriceScale {n : ℕ}
    (transactions : Fin n → Transaction)
    (referencePrice : Fin n → ℝ)
    (k : ℝ) (hk : 0 < k)
    (hP : PriceLevelAtReferencePrices transactions referencePrice ≠ 0) :
    PurchasingPowerPerUnit
      (PriceLevelAtReferencePrices transactions
        (fun i => k * referencePrice i)) =
    k * PurchasingPowerPerUnit
      (PriceLevelAtReferencePrices transactions referencePrice) := by
  rw [priceLevel_scaleReferencePrices transactions referencePrice k
    (ne_of_gt hk)]
  unfold PurchasingPowerPerUnit
  field_simp [ne_of_gt hk, hP]

theorem rescaleUnit_purchasingPowerPerUnit
    (s : MonetaryState) (k : ℝ) (hk : 0 < k) :
    PurchasingPowerPerUnit (s.rescaleUnit k hk).priceLevel =
      k⁻¹ * PurchasingPowerPerUnit s.priceLevel := by
  change (k * s.priceLevel)⁻¹ = k⁻¹ * s.priceLevel⁻¹
  rw [mul_inv_rev]
  ring

theorem rescaleUnit_purchasingPowerOfBalance_invariant
    (s : MonetaryState) (k : ℝ) (hk : 0 < k) :
    PurchasingPowerOfBalance
      (s.rescaleUnit k hk).moneyStock
      (s.rescaleUnit k hk).priceLevel =
    PurchasingPowerOfBalance s.moneyStock s.priceLevel := by
  change (k * s.moneyStock) / (k * s.priceLevel) =
    s.moneyStock / s.priceLevel
  exact mul_div_mul_left _ _ (ne_of_gt hk)

/-! ## Equality of aggregate construction paths -/

theorem rescaleUnit_eq_fromMVT
    (s : MonetaryState) (k : ℝ) (hk : 0 < k) :
    s.rescaleUnit k hk =
      MonetaryState.fromMVT
        (k * s.moneyStock) s.velocity s.tradeVolume
        (mul_pos hk s.moneyStock_pos)
        s.velocity_pos s.tradeVolume_pos := by
  apply monetaryState_eq_of_components
  · rfl
  · rfl
  · change k * s.priceLevel =
      (k * s.moneyStock) * s.velocity / s.tradeVolume
    rw [priceLevel_eq_money_velocity_div_trade s]
    ring
  · rfl

#print axioms priceLevel_mul_tradeVolume_eq_totalTradeValue
#print axioms tradeVolumeAtReferencePrices_pos
#print axioms priceLevelAtReferencePrices_pos
#print axioms velocity_pos_of_totalTradeValue_pos
#print axioms fromTransactionsAtReferencePrices_exchange_eq
#print axioms positive_value_has_positive_factorization
#print axioms positive_value_factorization_family
#print axioms aggregate_factorization_not_unique
#print axioms priceLevel_unique_given_tradeVolume
#print axioms tradeVolume_unique_given_priceLevel
#print axioms priceLevel_eq_iff_referenceTradeVolume_eq
#print axioms informationLoss_transactions_distinct
#print axioms informationLoss_same_aggregate_state
#print axioms totalTradeValue_scaleCurrentPrices
#print axioms totalPayments_scaleCurrentPrices
#print axioms tradeVolume_scaleCurrentPrices
#print axioms priceLevel_scaleCurrentPrices
#print axioms velocity_scaleCurrentPrices_and_money
#print axioms tradeVolume_scaleReferencePrices
#print axioms priceLevel_scaleReferencePrices
#print axioms priceLevel_scaleCurrentAndReferencePrices
#print axioms purchasingPowerPerUnit_eq_one_div
#print axioms purchasingPowerPerUnit_pos
#print axioms purchasingPowerPerUnit_anti
#print axioms purchasingPowerOfBalance_eq_balance_mul_perUnit
#print axioms purchasingPower_currentPriceScale
#print axioms purchasingPower_jointPriceScale
#print axioms purchasingPower_referencePriceScale
#print axioms rescaleUnit_purchasingPowerPerUnit
#print axioms rescaleUnit_purchasingPowerOfBalance_invariant
#print axioms rescaleUnit_eq_fromMVT

end

end MonetaryTheory
