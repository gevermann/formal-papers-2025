module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huimin Hu, Ruihong Jiang, Yanqing Xu,
Jiarui Ma, Fang Fang, "Average AoI in Pinching Antenna-assisted WPCNs with Probabilistic
LoS Blockage", arXiv:2511.05947 (v1), https://arxiv.org/abs/2511.05947.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2511_05947.ChannelModel
public import Papers.arxiv_2511_05947.RenewalMoments
public import Papers.arxiv_2511_05947.StoppingTimeLaw
public import Papers.arxiv_2511_05947.AoIRenewalLimit
import TauCeti.Probability.Independence.InfinitePi

/-!
# Closed-Form Average AoI and Multi-Cycle Renewal Limit in PA-Assisted WPCNs

Connects `ChannelModel`, `StoppingTimeLaw`, `RenewalMoments`, and `AoIRenewalLimit` to formalize
the PA-assisted WPCN charging and transmission laws, closed-form inter-reception moments,
steady-state average AoI, errata separations, and end-to-end renewal-reward convergence for
`arXiv:2511.05947v1` (§III, Eqs. (12)–(17), and Appendix A) under standard Lean axioms.

## Main declarations

* `paChargingSlotsMeasure`, `integral_id_map_cast_paChargingSlotsMeasure`,
  `variance_id_map_cast_paChargingSlotsMeasure`, `integral_sq_map_cast_paChargingSlotsMeasure`,
  `hasLaw_firstFullChargeSlot_paChargingSlotsMeasure`: charging-slot law, moments, and bridge.
* `txSuccessProbUnitInterval`, `paTxAttemptsMeasure`, `integral_id_map_cast_paTxAttemptsMeasure`,
  `integral_sq_map_cast_paTxAttemptsMeasure`, `hasLaw_firstTxSuccessSlot_paTxAttemptsMeasure`:
  transmission-attempt law, moments, and stopping-time bridge.
* `paCycleSampleMeasure`, `expectedInterArrivalSlots`, `secondMomentInterArrivalSlots`,
  `printedSecondMomentInterArrivalSlots`, `integral_paCycleSlots_eq_expectedInterArrivalSlots`,
  `integral_sq_paCycleSlots_eq_secondMomentInterArrivalSlots`: single-cycle moments and Eq. (16).
* `averageAoI`, `prop1QuotientAverageAoI`, `printedBraceTypoAverageAoI`, `extendedAverageAoI`,
  `extendedProp1QuotientAverageAoI`, `averageAoIFromMoments_eq_averageAoI`,
  `averageAoI_lt_prop1QuotientAverageAoI`, `printedBraceTypoAverageAoI_lt_prop1QuotientAverageAoI`,
  `averageAoI_lt_printedBraceTypoAverageAoI`: closed-form average AoI, extended-real objectives,
  and Eq. (17) separations.
* `paRenewalSampleMeasure`, `paCycleSlotsSeq`, `ae_tendsto_paRenewalRate`,
  `ae_tendsto_paIntervalIntegral_staircaseAoI_div`,
  `tendsto_integral_paIntervalIntegral_staircaseAoI_div`: multi-cycle renewal limits in
  `namespace Papers.arxiv_2511_05947`.

## Source correspondence

* Appendix A, Eqs. (A.1)–(A.2), (A.5) (`AoI_PA_WPCN.tex:450-470,498-503`):
  `paChargingSlotsMeasure`, `paTxAttemptsMeasure`, stopping-time bridges, and moments.
* §III Proposition 1, Eqs. (15)–(16), and Appendix A, Eqs. (A.4), (A.6)
  (`AoI_PA_WPCN.tex:340-356,487-514`): `expectedInterArrivalSlots`,
  `secondMomentInterArrivalSlots`, `printedSecondMomentInterArrivalSlots`, and Bochner integral
  identities.
* §III, Eqs. (12)–(17) and Theorem 2 (`AoI_PA_WPCN.tex:295-311,362-373`): `averageAoI`,
  `extendedAverageAoI`, `prop1QuotientAverageAoI`, `extendedProp1QuotientAverageAoI`,
  `printedBraceTypoAverageAoI`, separations, and renewal limits.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_05947

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

/-! ### 1. PA-Assisted WPCN Specialization of Charging Slots $T$ and Transmission Attempts $M$ -/

/-- Charging duration law $T$ at PA position $x_p$, specializing `chargingSlotsMeasure`. -/
@[nolint defsWithUnderscore]
def paChargingSlotsMeasure (β B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) : Measure ℕ :=
  chargingSlotsMeasure (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w)
    (losProb β x_p x_u y_u h_w)

/-- Unfolding definition of `paChargingSlotsMeasure`. -/
theorem paChargingSlotsMeasure_def (β B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) :
    paChargingSlotsMeasure β B_max η_eh P_w η Δ_T x_p x_u y_u h_w =
      chargingSlotsMeasure (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w)
        (losProb β x_p x_u y_u h_w) := by rfl

/-- For $\beta \ge 0$, `paChargingSlotsMeasure` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_paChargingSlotsMeasure {β : ℝ} (hβ : 0 ≤ β)
    (B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) :
    IsProbabilityMeasure (paChargingSlotsMeasure β B_max η_eh P_w η Δ_T x_p x_u y_u h_w) := by
  rw [paChargingSlotsMeasure_def]
  exact isProbabilityMeasure_chargingSlotsMeasure _
    (losProb_pos β x_p x_u y_u h_w) (losProb_le_one hβ x_p x_u y_u h_w)

/-- Expected charging slots $\mathbb{E}[T] = K(x_p) / e^{-\beta d(x_p)^2}$ for $\beta \ge 0$. -/
theorem integral_id_map_cast_paChargingSlotsMeasure {β : ℝ} (hβ : 0 ≤ β)
    (B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) :
    ∫ x, x ∂((paChargingSlotsMeasure β B_max η_eh P_w η Δ_T x_p x_u y_u h_w).map
      (Nat.cast : ℕ → ℝ)) =
      (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) /
        losProb β x_p x_u y_u h_w := by
  rw [paChargingSlotsMeasure_def]
  exact integral_id_map_cast_chargingSlotsMeasure _
    (losProb_pos β x_p x_u y_u h_w) (losProb_le_one hβ x_p x_u y_u h_w)

/-- Exponential form $\mathbb{E}[T] = K(x_p) e^{\beta d(x_p)^2}$ for $\beta \ge 0$. -/
theorem integral_id_map_cast_paChargingSlotsMeasure_eq_mul_exp {β : ℝ} (hβ : 0 ≤ β)
    (B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) :
    ∫ x, x ∂((paChargingSlotsMeasure β B_max η_eh P_w η Δ_T x_p x_u y_u h_w).map
      (Nat.cast : ℕ → ℝ)) =
      (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) *
        Real.exp (β * paIotDist x_p x_u y_u h_w ^ 2) := by
  rw [integral_id_map_cast_paChargingSlotsMeasure hβ, losProb_def, neg_mul, Real.exp_neg,
    div_inv_eq_mul]

/-- Variance $\mathrm{Var}(T) = K(x_p)(1 - p(x_p)) / p(x_p)^2$ for $\beta \ge 0$. -/
theorem variance_id_map_cast_paChargingSlotsMeasure {β : ℝ} (hβ : 0 ≤ β)
    (B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) :
    variance id ((paChargingSlotsMeasure β B_max η_eh P_w η Δ_T x_p x_u y_u h_w).map
      (Nat.cast : ℕ → ℝ)) =
      (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) *
        (1 - losProb β x_p x_u y_u h_w) / losProb β x_p x_u y_u h_w ^ 2 := by
  rw [paChargingSlotsMeasure_def]
  exact variance_id_map_cast_chargingSlotsMeasure _
    (losProb_pos β x_p x_u y_u h_w) (losProb_le_one hβ x_p x_u y_u h_w)

/-- Second raw moment $\mathbb{E}[T^2] = K(x_p)(1 - p(x_p) + K(x_p)) / p(x_p)^2$. -/
theorem integral_sq_map_cast_paChargingSlotsMeasure {β : ℝ} (hβ : 0 ≤ β)
    (B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) :
    ∫ x, x ^ 2 ∂((paChargingSlotsMeasure β B_max η_eh P_w η Δ_T x_p x_u y_u h_w).map
      (Nat.cast : ℕ → ℝ)) =
      (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) *
        (1 - losProb β x_p x_u y_u h_w +
          (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ)) /
        losProb β x_p x_u y_u h_w ^ 2 := by
  rw [paChargingSlotsMeasure_def]
  exact integral_sq_map_cast_chargingSlotsMeasure _
    (losProb_pos β x_p x_u y_u h_w) (losProb_le_one hβ x_p x_u y_u h_w)

/-- Bridge from `firstFullChargeSlot` to `paChargingSlotsMeasure` under i.i.d. Bernoulli LoS. -/
theorem hasLaw_firstFullChargeSlot_paChargingSlotsMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℕ → Ω → ℝ} (h_meas : ∀ i, Measurable (γ i))
    (h_val : ∀ i ω, γ i ω = 0 ∨ γ i ω = 1) (h_indep : iIndepFun γ P)
    {β B_max η_eh P_w η Δ_T h_w : ℝ} (hβ : 0 ≤ β) (hB : 0 < B_max) (hη_eh : 0 < η_eh)
    (hP : 0 < P_w) (hη : 0 < η) (hΔ : 0 < Δ_T) (hh : h_w ≠ 0) (x_p x_u y_u : ℝ)
    (h_prob : ∀ i, P {ω | γ i ω = 1} = ENNReal.ofReal (losProb β x_p x_u y_u h_w)) :
    HasLaw (firstFullChargeSlot
        (fun i ω ↦ harvestedEnergy η_eh P_w Δ_T (γ i ω) η x_p x_u y_u h_w) B_max)
      (paChargingSlotsMeasure β B_max η_eh P_w η Δ_T x_p x_u y_u h_w) P := by
  rw [paChargingSlotsMeasure_def]
  exact hasLaw_firstFullChargeSlot_pa h_meas h_val h_indep hβ hB hη_eh hP hη hΔ hh x_p x_u y_u
    h_prob

/-- Single-slot transmission success probability bundled in `unitInterval` for $\beta \ge 0$. -/
@[nolint defsWithUnderscore]
def txSuccessProbUnitInterval {β : ℝ} (hβ : 0 ≤ β)
    (B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) : unitInterval :=
  ⟨txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w,
    ⟨txSuccessProb_nonneg β B_max η D B Δ_T σ_sq x_p x_u y_u h_w,
      txSuccessProb_le_one hβ B_max η D B Δ_T σ_sq x_p x_u y_u h_w⟩⟩

/-- Coercion of `txSuccessProbUnitInterval` to `ℝ` recovers `txSuccessProb`. -/
@[simp, grind =]
theorem coe_txSuccessProbUnitInterval {β : ℝ} (hβ : 0 ≤ β)
    (B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    ((txSuccessProbUnitInterval hβ B_max η D B Δ_T σ_sq x_p x_u y_u h_w : unitInterval) : ℝ) =
      txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w := by rfl

/-- Inside $d(x_p) \le d_{\max}$, `txSuccessProb` equals `losProb`. -/
theorem txSuccessProb_eq_losProb_of_dist_le
    {B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ} (β : ℝ)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w = losProb β x_p x_u y_u h_w := by
  rw [txSuccessProb_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hd h

/-- Inside $d(x_p) \le d_{\max}$, `txSuccessProb` is nonzero. -/
theorem paTxSuccessProb_ne_zero
    {B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ} (β : ℝ)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w ≠ 0 :=
  ((txSuccessProb_pos_iff β B_max η D B Δ_T σ_sq x_p x_u y_u h_w).mpr hd).ne'

/-- Inside $d(x_p) \le d_{\max}$, `txSuccessProbUnitInterval` is nonzero in `unitInterval`. -/
theorem txSuccessProbUnitInterval_ne_zero {β : ℝ} (hβ : 0 ≤ β)
    {B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ}
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    txSuccessProbUnitInterval hβ B_max η D B Δ_T σ_sq x_p x_u y_u h_w ≠ 0 := by
  intro h
  exact paTxSuccessProb_ne_zero β hd
    (by simpa [coe_txSuccessProbUnitInterval] using congrArg Subtype.val h)

/-- Transmission attempt count law $M$ at PA position $x_p$, specializing `txAttemptsMeasure`. -/
@[nolint defsWithUnderscore]
def paTxAttemptsMeasure {β : ℝ} (hβ : 0 ≤ β)
    (B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) : Measure ℕ :=
  txAttemptsMeasure (txSuccessProbUnitInterval hβ B_max η D B Δ_T σ_sq x_p x_u y_u h_w)

/-- Unfolding definition of `paTxAttemptsMeasure`. -/
theorem paTxAttemptsMeasure_def {β : ℝ} (hβ : 0 ≤ β)
    (B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    paTxAttemptsMeasure hβ B_max η D B Δ_T σ_sq x_p x_u y_u h_w =
      txAttemptsMeasure (txSuccessProbUnitInterval hβ B_max η D B Δ_T σ_sq x_p x_u y_u h_w) := by
  rfl

/-- For $\beta \ge 0$, `paTxAttemptsMeasure` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_paTxAttemptsMeasure {β : ℝ} (hβ : 0 ≤ β)
    (B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    IsProbabilityMeasure (paTxAttemptsMeasure hβ B_max η D B Δ_T σ_sq x_p x_u y_u h_w) := by
  rw [paTxAttemptsMeasure_def]; exact isProbabilityMeasure_txAttemptsMeasure _

/-- Expected transmission attempts $\mathbb{E}[M] = 1 / p_{\mathrm{s}}(x_p)$ for $d \le d_{\max}$.
-/
theorem integral_id_map_cast_paTxAttemptsMeasure {β : ℝ} (hβ : 0 ≤ β)
    {B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ}
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    ∫ x, x ∂((paTxAttemptsMeasure hβ B_max η D B Δ_T σ_sq x_p x_u y_u h_w).map
      (Nat.cast : ℕ → ℝ)) =
      1 / txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w := by
  rw [paTxAttemptsMeasure_def]
  simpa only [coe_txSuccessProbUnitInterval] using
    integral_id_map_cast_txAttemptsMeasure (txSuccessProbUnitInterval_ne_zero hβ hd)

/-- Second raw moment $\mathbb{E}[M^2] = (2 - p_{\mathrm{s}}(x_p)) / p_{\mathrm{s}}(x_p)^2$. -/
theorem integral_sq_map_cast_paTxAttemptsMeasure {β : ℝ} (hβ : 0 ≤ β)
    {B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ}
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    ∫ x, x ^ 2 ∂((paTxAttemptsMeasure hβ B_max η D B Δ_T σ_sq x_p x_u y_u h_w).map
      (Nat.cast : ℕ → ℝ)) =
      (2 - txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w) /
        txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w ^ 2 := by
  rw [paTxAttemptsMeasure_def]
  simpa only [coe_txSuccessProbUnitInterval] using
    integral_sq_map_cast_txAttemptsMeasure (txSuccessProbUnitInterval_ne_zero hβ hd)

/-- Bridge from `firstTxSuccessSlot` to `paTxAttemptsMeasure` inside $d(x_p) \le d_{\max}$. -/
theorem hasLaw_firstTxSuccessSlot_paTxAttemptsMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℕ → Ω → ℝ} (h_meas : ∀ i, Measurable (γ i))
    (h_val : ∀ i ω, γ i ω = 0 ∨ γ i ω = 1) (h_indep : iIndepFun γ P)
    {β B Δ_T D B_max η σ_sq h_w : ℝ} (hβ : 0 ≤ β) (hB : 0 < B) (hΔ : 0 < Δ_T)
    (hD : 0 < D) (hBmax : 0 < B_max) (hη : 0 < η) (hσ : 0 < σ_sq) (hh : h_w ≠ 0)
    (x_p x_u y_u : ℝ)
    (hdist : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq)
    (h_prob : ∀ i, P {ω | γ i ω = 1} = ENNReal.ofReal (losProb β x_p x_u y_u h_w)) :
    HasLaw (firstTxSuccessSlot (fun i ω ↦
        if D ≤ achievableThroughput B Δ_T B_max σ_sq (γ i ω) η x_p x_u y_u h_w
        then (1 : ℝ) else 0))
      (paTxAttemptsMeasure hβ B_max η D B Δ_T σ_sq x_p x_u y_u h_w) P := by
  rw [paTxAttemptsMeasure_def, txSuccessProbUnitInterval]
  exact hasLaw_firstTxSuccessSlot_pa h_meas h_val h_indep hβ hB hΔ hD hBmax hη hσ hh
    x_p x_u y_u hdist h_prob

/-! ### 2. First and Second Moments of Inter-Reception Slots $S$ -/

/-- Canonical joint probability measure on `(ℕ → ℕ) × ℕ` for one inter-reception cycle at $x_p$. -/
@[nolint defsWithUnderscore]
def paCycleSampleMeasure {β : ℝ} (hβ : 0 ≤ β)
    (B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) : Measure ((ℕ → ℕ) × ℕ) :=
  chargingCycleSampleMeasure (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w)
    (losProb β x_p x_u y_u h_w)
    (txSuccessProbUnitInterval hβ B_max η D B Δ_T σ_sq x_p x_u y_u h_w)

/-- Unfolding definition of `paCycleSampleMeasure`. -/
theorem paCycleSampleMeasure_def {β : ℝ} (hβ : 0 ≤ β)
    (B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    paCycleSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w =
      chargingCycleSampleMeasure (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w)
        (losProb β x_p x_u y_u h_w)
        (txSuccessProbUnitInterval hβ B_max η D B Δ_T σ_sq x_p x_u y_u h_w) := by rfl

/-- For $\beta \ge 0$, `paCycleSampleMeasure` is a probability measure on `(ℕ → ℕ) × ℕ`. -/
theorem isProbabilityMeasure_paCycleSampleMeasure {β : ℝ} (hβ : 0 ≤ β)
    (B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    IsProbabilityMeasure
      (paCycleSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) := by
  rw [paCycleSampleMeasure_def]
  exact isProbabilityMeasure_chargingCycleSampleMeasure _
    (losProb_pos β x_p x_u y_u h_w) (losProb_le_one hβ x_p x_u y_u h_w) _

/-- Closed-form expected inter-reception slot count $\mathbb{E}[S] = (p + K) / (p p_{\mathrm{s}})$.
-/
@[nolint defsWithUnderscore]
def expectedInterArrivalSlots (β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) : ℝ :=
  (losProb β x_p x_u y_u h_w + (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ)) /
    (losProb β x_p x_u y_u h_w * txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w)

/-- Unfolding definition of `expectedInterArrivalSlots`. -/
theorem expectedInterArrivalSlots_def
    (β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    expectedInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w =
      (losProb β x_p x_u y_u h_w +
        (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ)) /
        (losProb β x_p x_u y_u h_w * txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w) := by
  rfl

/-- Inside $d(x_p) \le d_{\max}$, `expectedInterArrivalSlots` is strictly positive. -/
theorem expectedInterArrivalSlots_pos
    {B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ} (β η_eh P_w : ℝ)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    0 < expectedInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w := by
  rw [expectedInterArrivalSlots_def]
  have hp := losProb_pos β x_p x_u y_u h_w
  have hps := (txSuccessProb_pos_iff β B_max η D B Δ_T σ_sq x_p x_u y_u h_w).mpr hd
  have hK : 0 ≤ (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) := Nat.cast_nonneg _
  positivity

/-- Inside $d(x_p) \le d_{\max}$, `expectedInterArrivalSlots` is nonzero. -/
theorem expectedInterArrivalSlots_ne_zero
    {B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ} (β η_eh P_w : ℝ)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    expectedInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w ≠ 0 :=
  (expectedInterArrivalSlots_pos β η_eh P_w hd).ne'

/-- Expectation of the compound slot count $S = \sum_{i=1}^M (T_i + 1)$ on `paCycleSampleMeasure`.
-/
theorem integral_paCycleSlots_eq_expectedInterArrivalSlots {β : ℝ} (hβ : 0 ≤ β)
    {B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ}
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    ∫ z, cycleSlotsGivenAttempts canonicalChargingSeq z.2 z.1
        ∂(paCycleSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) =
      expectedInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w := by
  rw [paCycleSampleMeasure_def, expectedInterArrivalSlots_def]
  simpa only [coe_txSuccessProbUnitInterval] using
    integral_cycleSlotsGivenAttempts_chargingCycleSampleMeasure
      (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w)
      (losProb_pos β x_p x_u y_u h_w) (losProb_le_one hβ x_p x_u y_u h_w)
      (txSuccessProbUnitInterval_ne_zero hβ hd)

/-- True closed-form second raw moment $\mathbb{E}[S^2]$ of the inter-reception slot count. -/
@[nolint defsWithUnderscore]
def secondMomentInterArrivalSlots (β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) : ℝ :=
  let p := losProb β x_p x_u y_u h_w
  let K : ℝ := requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w
  let ps := txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w
  K * (1 - p) / (p ^ 2 * ps) + (p + K) ^ 2 * (2 - ps) / (p ^ 2 * ps ^ 2)

/-- Unfolding definition of `secondMomentInterArrivalSlots`. -/
theorem secondMomentInterArrivalSlots_def
    (β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    secondMomentInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w =
      (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) * (1 - losProb β x_p x_u y_u h_w)
        / (losProb β x_p x_u y_u h_w ^ 2 * txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w) +
      (losProb β x_p x_u y_u h_w + (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ)) ^ 2
        * (2 - txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w) /
        (losProb β x_p x_u y_u h_w ^ 2 *
          txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w ^ 2) := by rfl

/-- Second raw moment of the compound slot count $S$ on `paCycleSampleMeasure`. -/
theorem integral_sq_paCycleSlots_eq_secondMomentInterArrivalSlots {β : ℝ} (hβ : 0 ≤ β)
    {B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ}
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    ∫ z, (cycleSlotsGivenAttempts canonicalChargingSeq z.2 z.1) ^ 2
        ∂(paCycleSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) =
      secondMomentInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w := by
  rw [paCycleSampleMeasure_def, secondMomentInterArrivalSlots_def]
  simpa only [coe_txSuccessProbUnitInterval] using
    integral_sq_cycleSlotsGivenAttempts_chargingCycleSampleMeasure
      (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w)
      (losProb_pos β x_p x_u y_u h_w) (losProb_le_one hβ x_p x_u y_u h_w)
      (txSuccessProbUnitInterval_ne_zero hβ hd)

/-- Printed second-moment expression using $\mathbb{E}[T^2]$ in place of $\mathrm{Var}(T)$. -/
@[nolint defsWithUnderscore]
def printedSecondMomentInterArrivalSlots
    (β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) : ℝ :=
  let p := losProb β x_p x_u y_u h_w
  let K : ℝ := requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w
  let ps := txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w
  K * (1 - p + K) / (p ^ 2 * ps) + (p + K) ^ 2 * (2 - ps) / (p ^ 2 * ps ^ 2)

/-- Unfolding definition of `printedSecondMomentInterArrivalSlots`. -/
theorem printedSecondMomentInterArrivalSlots_def
    (β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    printedSecondMomentInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w =
      (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) *
        (1 - losProb β x_p x_u y_u h_w +
          (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ)) /
        (losProb β x_p x_u y_u h_w ^ 2 *
          txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w) +
      (losProb β x_p x_u y_u h_w + (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ)) ^ 2
        * (2 - txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w) /
        (losProb β x_p x_u y_u h_w ^ 2 *
          txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w ^ 2) := by rfl

/-- Exact excess $K(x_p)^2 / (p(x_p)^2 p_{\mathrm{s}}(x_p))$ of the printed second moment. -/
theorem printedSecondMomentInterArrivalSlots_sub_secondMomentInterArrivalSlots
    (β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    printedSecondMomentInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w -
        secondMomentInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w =
      (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) ^ 2 /
        (losProb β x_p x_u y_u h_w ^ 2 *
          txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w) := by
  rw [printedSecondMomentInterArrivalSlots_def, secondMomentInterArrivalSlots_def]; ring

/-- Under positive EH parameters, $h_w \ne 0$, and $d \le d_{\max}$, the printed second moment
strictly exceeds `secondMomentInterArrivalSlots`. -/
theorem secondMomentInterArrivalSlots_lt_printedSecondMomentInterArrivalSlots
    {B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ} (β : ℝ)
    (hBmax : 0 < B_max) (hη_eh : 0 < η_eh) (hP : 0 < P_w) (hη : 0 < η) (hΔ : 0 < Δ_T)
    (hh : h_w ≠ 0)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    secondMomentInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w <
      printedSecondMomentInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w := by
  rw [← sub_pos, printedSecondMomentInterArrivalSlots_sub_secondMomentInterArrivalSlots]
  have hK : 0 < (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) :=
    Nat.cast_pos.mpr (requiredLosSlots_pos hBmax hη_eh hP hη hΔ hh x_p x_u y_u)
  have hp := losProb_pos β x_p x_u y_u h_w
  have hps := (txSuccessProb_pos_iff β B_max η D B Δ_T σ_sq x_p x_u y_u h_w).mpr hd
  positivity

/-! ### 3. Closed-Form Steady-State Average AoI and Errata Separations -/

/-- True closed-form steady-state average AoI $\bar{A}(x_p)$ from the compound moments. -/
@[nolint defsWithUnderscore]
def averageAoI (β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) : ℝ :=
  let p := losProb β x_p x_u y_u h_w
  let K : ℝ := requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w
  let ps := txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w
  (Δ_T / 2) * (K * (1 - p) / (p * (p + K)) + (p + K) * (2 - ps) / (p * ps) + 1)

/-- Unfolding definition of `averageAoI`. -/
theorem averageAoI_def (β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w =
      (Δ_T / 2) * ((requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) *
          (1 - losProb β x_p x_u y_u h_w) / (losProb β x_p x_u y_u h_w *
            (losProb β x_p x_u y_u h_w +
              (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ))) +
        (losProb β x_p x_u y_u h_w + (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ))
          * (2 - txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w) /
          (losProb β x_p x_u y_u h_w * txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w) +
        1) := by rfl

/-- Ratio `secondMomentInterArrivalSlots / expectedInterArrivalSlots` for $d(x_p) \le d_{\max}$. -/
theorem secondMomentInterArrivalSlots_div_expectedInterArrivalSlots
    {B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ} (β η_eh P_w : ℝ)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    secondMomentInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w /
        expectedInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w =
      (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) *
        (1 - losProb β x_p x_u y_u h_w) / (losProb β x_p x_u y_u h_w *
          (losProb β x_p x_u y_u h_w +
            (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ))) +
      (losProb β x_p x_u y_u h_w + (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ)) *
        (2 - txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w) /
        (losProb β x_p x_u y_u h_w * txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w) := by
  rw [secondMomentInterArrivalSlots_def, expectedInterArrivalSlots_def]
  have hp : losProb β x_p x_u y_u h_w ≠ 0 := (losProb_pos β x_p x_u y_u h_w).ne'
  have hps := paTxSuccessProb_ne_zero β hd
  have hpK : losProb β x_p x_u y_u h_w +
      (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (losProb_pos β x_p x_u y_u h_w) (Nat.cast_nonneg _)).ne'
  field_simp [hp, hps, hpK]

/-- `averageAoIFromMoments` evaluated at the true closed-form moments equals `averageAoI`. -/
theorem averageAoIFromMoments_eq_averageAoI
    {B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ} (β η_eh P_w : ℝ) (hΔ : Δ_T ≠ 0)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    averageAoIFromMoments
        (expectedInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w)
        (secondMomentInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) Δ_T =
      averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w := by
  rw [averageAoIFromMoments_eq hΔ (expectedInterArrivalSlots_ne_zero β η_eh P_w hd),
    secondMomentInterArrivalSlots_div_expectedInterArrivalSlots β η_eh P_w hd, averageAoI_def]

/-- `averageAoIFromMoments` evaluated at Bochner integrals of $S$ and $S^2$ equals `averageAoI`. -/
theorem averageAoIFromMoments_integrals_eq_averageAoI {β : ℝ} (hβ : 0 ≤ β)
    {B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ} (hΔ : Δ_T ≠ 0)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    averageAoIFromMoments
        (∫ z, cycleSlotsGivenAttempts canonicalChargingSeq z.2 z.1
          ∂(paCycleSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w))
        (∫ z, (cycleSlotsGivenAttempts canonicalChargingSeq z.2 z.1) ^ 2
          ∂(paCycleSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w)) Δ_T =
      averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w := by
  rw [integral_paCycleSlots_eq_expectedInterArrivalSlots hβ hd,
    integral_sq_paCycleSlots_eq_secondMomentInterArrivalSlots hβ hd,
    averageAoIFromMoments_eq_averageAoI β η_eh P_w hΔ hd]

/-- Algebraic average AoI quotient obtained from `printedSecondMomentInterArrivalSlots`. -/
@[nolint defsWithUnderscore]
def prop1QuotientAverageAoI (β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) : ℝ :=
  let p := losProb β x_p x_u y_u h_w
  let K : ℝ := requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w
  let ps := txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w
  (Δ_T / 2) * (K * (1 - p + K) / (p * (p + K)) + (p + K) * (2 - ps) / (p * ps) + 1)

/-- Unfolding definition of `prop1QuotientAverageAoI`. -/
theorem prop1QuotientAverageAoI_def
    (β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    prop1QuotientAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w =
      (Δ_T / 2) * ((requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) *
          (1 - losProb β x_p x_u y_u h_w +
            (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ)) /
          (losProb β x_p x_u y_u h_w * (losProb β x_p x_u y_u h_w +
            (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ))) +
        (losProb β x_p x_u y_u h_w + (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ))
          * (2 - txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w) /
          (losProb β x_p x_u y_u h_w * txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w) +
        1) := by rfl

/-- `averageAoIFromMoments` applied to the printed second moment yields `prop1QuotientAverageAoI`.
-/
theorem averageAoIFromMoments_printed_eq_prop1QuotientAverageAoI
    {B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ} (β η_eh P_w : ℝ) (hΔ : Δ_T ≠ 0)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    averageAoIFromMoments
        (expectedInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w)
        (printedSecondMomentInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w)
        Δ_T =
      prop1QuotientAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w := by
  rw [averageAoIFromMoments_eq hΔ (expectedInterArrivalSlots_ne_zero β η_eh P_w hd),
    printedSecondMomentInterArrivalSlots_def, expectedInterArrivalSlots_def,
    prop1QuotientAverageAoI_def]
  have hp : losProb β x_p x_u y_u h_w ≠ 0 := (losProb_pos β x_p x_u y_u h_w).ne'
  have hps := paTxSuccessProb_ne_zero β hd
  have hpK : losProb β x_p x_u y_u h_w +
      (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (losProb_pos β x_p x_u y_u h_w) (Nat.cast_nonneg _)).ne'
  congr 1; field_simp [hp, hps, hpK]

/-- Exact excess $\frac{\Delta_T}{2} \frac{K^2}{p(p + K)}$ of `prop1QuotientAverageAoI`. -/
theorem prop1QuotientAverageAoI_sub_averageAoI
    (β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    prop1QuotientAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w -
        averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w =
      (Δ_T / 2) *
        ((requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) ^ 2 /
          (losProb β x_p x_u y_u h_w *
            (losProb β x_p x_u y_u h_w +
              (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ)))) := by
  rw [prop1QuotientAverageAoI_def, averageAoI_def]; ring

/-- Under positive EH parameters and $h_w \ne 0$, `averageAoI < prop1QuotientAverageAoI`. -/
theorem averageAoI_lt_prop1QuotientAverageAoI
    {B_max η_eh P_w η Δ_T h_w : ℝ} (β D B σ_sq x_p x_u y_u : ℝ)
    (hBmax : 0 < B_max) (hη_eh : 0 < η_eh) (hP : 0 < P_w) (hη : 0 < η) (hΔ : 0 < Δ_T)
    (hh : h_w ≠ 0) :
    averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w <
      prop1QuotientAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w := by
  rw [← sub_pos, prop1QuotientAverageAoI_sub_averageAoI]
  have hK : 0 < (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) :=
    Nat.cast_pos.mpr (requiredLosSlots_pos hBmax hη_eh hP hη hΔ hh x_p x_u y_u)
  have hp := losProb_pos β x_p x_u y_u h_w
  positivity

/-- Literally typeset Eq. (17) expression with $p_{\mathrm{s}}(x_p)$ inside the exponential brace.
-/
@[nolint defsWithUnderscore]
def printedBraceTypoAverageAoI (β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) : ℝ :=
  let p := losProb β x_p x_u y_u h_w
  let K : ℝ := requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w
  let ps := txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w
  (Δ_T / 2) * (K * (1 - p + K) / (p * (p + K)) +
    (p + K) * (2 - ps) / Real.exp (-β * paIotDist x_p x_u y_u h_w ^ 2 * ps) + 1)

/-- Unfolding definition of `printedBraceTypoAverageAoI`. -/
theorem printedBraceTypoAverageAoI_def
    (β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    printedBraceTypoAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w =
      (Δ_T / 2) * ((requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) *
          (1 - losProb β x_p x_u y_u h_w +
            (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ)) /
          (losProb β x_p x_u y_u h_w * (losProb β x_p x_u y_u h_w +
            (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ))) +
        (losProb β x_p x_u y_u h_w + (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ))
          * (2 - txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w) /
          Real.exp (-β * paIotDist x_p x_u y_u h_w ^ 2 *
            txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w) + 1) := by rfl

/-- For $\beta > 0$, $\Delta_T > 0$, $h_w \ne 0$, and $d \le d_{\max}$,
`printedBraceTypoAverageAoI < prop1QuotientAverageAoI`. -/
theorem printedBraceTypoAverageAoI_lt_prop1QuotientAverageAoI
    {β B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ} (η_eh P_w : ℝ)
    (hβ : 0 < β) (hΔ : 0 < Δ_T) (hh : h_w ≠ 0)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    printedBraceTypoAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w <
      prop1QuotientAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w := by
  rw [printedBraceTypoAverageAoI_def, prop1QuotientAverageAoI_def,
    txSuccessProb_eq_losProb_of_dist_le β hd]
  have hp_pos := losProb_pos β x_p x_u y_u h_w
  have hp_lt_one := losProb_lt_one hβ hh x_p x_u y_u
  have hK : 0 ≤ (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ) := Nat.cast_nonneg _
  have hnum_pos : 0 < (losProb β x_p x_u y_u h_w +
      (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ)) *
      (2 - losProb β x_p x_u y_u h_w) := mul_pos (by linarith) (by linarith)
  have hden_lt : losProb β x_p x_u y_u h_w * losProb β x_p x_u y_u h_w <
      Real.exp (-β * paIotDist x_p x_u y_u h_w ^ 2 * losProb β x_p x_u y_u h_w) := by
    rw [losProb_def, ← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    have hbd := mul_pos hβ (paIotDist_sq_pos_of_height_ne_zero hh x_p x_u y_u)
    have hp2 : Real.exp (-β * paIotDist x_p x_u y_u h_w ^ 2) < 2 := by rw [← losProb_def]; linarith
    nlinarith
  have hfrac := div_lt_div_of_pos_left hnum_pos (mul_pos hp_pos hp_pos) hden_lt
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- Direct strict separation `averageAoI < printedBraceTypoAverageAoI` in the high-LoS regime
$p(x_p) \ge 9 / 10$ with $K(x_p) \ge 1$ inside $d(x_p) \le d_{\max}$. -/
theorem averageAoI_lt_printedBraceTypoAverageAoI
    {β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ}
    (hβ : 0 ≤ β) (hΔ : 0 < Δ_T)
    (hK : 1 ≤ requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w)
    (hp9 : (9 / 10 : ℝ) ≤ losProb β x_p x_u y_u h_w)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w <
      printedBraceTypoAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w := by
  rw [averageAoI_def, printedBraceTypoAverageAoI_def, txSuccessProb_eq_losProb_of_dist_le β hd]
  set p : ℝ := losProb β x_p x_u y_u h_w
  set K : ℝ := (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w : ℝ)
  set q : ℝ := Real.exp (-β * paIotDist x_p x_u y_u h_w ^ 2 * p)
  have hp_pos : 0 < p := by linarith
  have hp1 : p ≤ 1 := losProb_le_one hβ x_p x_u y_u h_w
  have hKR : 1 ≤ K := Nat.one_le_cast.mpr hK
  have hq_pos : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ β * paIotDist x_p x_u y_u h_w ^ 2 * p := by positivity
    linarith
  have hinv_q : (p + K) * (2 - p) ≤ (p + K) * (2 - p) / q := by
    have hnum_nonneg : 0 ≤ (p + K) * (2 - p) := mul_nonneg (by linarith) (by linarith)
    rw [le_div_iff₀ hq_pos]
    nlinarith
  have hdiff_le : (p + K) * (2 - p) / (p * p) - (p + K) * (2 - p) / q ≤
      (p + K) * (2 - p) * (1 - p ^ 2) / p ^ 2 := by
    have h1 : (p + K) * (2 - p) / (p * p) - (p + K) * (2 - p) =
        (p + K) * (2 - p) * (1 - p ^ 2) / p ^ 2 := by field_simp [hp_pos.ne']
    linarith
  have hprod_lt : (p + K) ^ 2 * (2 - p) * (1 - p ^ 2) < K ^ 2 * p := by
    have hmul : (2 - p) * (1 - p ^ 2) ≤ (11 / 10) * (19 / 100) :=
      mul_le_mul (by linarith) (by nlinarith) (by nlinarith) (by norm_num)
    have hstep1 : (p + K) ^ 2 * ((2 - p) * (1 - p ^ 2)) ≤
        4 * K ^ 2 * ((2 - p) * (1 - p ^ 2)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg (by linarith) (by nlinarith))
    have hstep2 := mul_lt_mul_of_pos_left (show 4 * ((2 - p) * (1 - p ^ 2)) < p by linarith)
      (show 0 < K ^ 2 by positivity)
    linarith
  have hmain_lt : (p + K) * (2 - p) * (1 - p ^ 2) / p ^ 2 < K ^ 2 / (p * (p + K)) := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hp_pos) (mul_pos hp_pos (by linarith))]; nlinarith
  have hfirst_eq : K * (1 - p + K) / (p * (p + K)) - K * (1 - p) / (p * (p + K)) =
      K ^ 2 / (p * (p + K)) := by ring
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- Extended-real steady-state average AoI $\bar{A}(x_p) \in \overline{\mathbb{R}}$, equal to
`(averageAoI ... : EReal)` inside the effective transmission region $d(x_p) \le d_{\max}$ and
`⊤` ($+\infty$) outside where $p_{\mathrm{s}}(x_p) = 0$. -/
@[nolint defsWithUnderscore]
def extendedAverageAoI (β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) : EReal :=
  if paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq then
    (averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : EReal)
  else ⊤

/-- Unfolding definition of `extendedAverageAoI`. -/
theorem extendedAverageAoI_def (β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    extendedAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w =
      if paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq then
        (averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : EReal)
      else ⊤ := by rfl

/-- Inside $d(x_p) \le d_{\max}$, `extendedAverageAoI` equals `(averageAoI ... : EReal)`. -/
theorem extendedAverageAoI_eq_coe {B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ}
    (β η_eh P_w : ℝ)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    extendedAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w =
      (averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : EReal) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hd h

/-- Outside $d(x_p) \le d_{\max}$ (where $p_{\mathrm{s}}(x_p) = 0$), `extendedAverageAoI` equals
`⊤`. -/
theorem extendedAverageAoI_eq_top {B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ}
    (β η_eh P_w : ℝ)
    (hd : maxEffectiveDist B_max η D B Δ_T σ_sq < paIotDist x_p x_u y_u h_w) :
    extendedAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w = ⊤ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hd.not_ge

/-- Extended-real Proposition 1 quotient average AoI in $\overline{\mathbb{R}}$, equal to
`(prop1QuotientAverageAoI ... : EReal)` inside $d(x_p) \le d_{\max}$ and `⊤` outside where
$p_{\mathrm{s}}(x_p) = 0$. -/
@[nolint defsWithUnderscore]
def extendedProp1QuotientAverageAoI
    (β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) : EReal :=
  if paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq then
    (prop1QuotientAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : EReal)
  else ⊤

/-- Unfolding definition of `extendedProp1QuotientAverageAoI`. -/
theorem extendedProp1QuotientAverageAoI_def
    (β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    extendedProp1QuotientAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w =
      if paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq then
        (prop1QuotientAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : EReal)
      else ⊤ := by rfl

/-- Inside $d(x_p) \le d_{\max}$, `extendedProp1QuotientAverageAoI` equals
`(prop1QuotientAverageAoI ... : EReal)`. -/
theorem extendedProp1QuotientAverageAoI_eq_coe
    {B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ} (β η_eh P_w : ℝ)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    extendedProp1QuotientAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w =
      (prop1QuotientAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : EReal) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hd h

/-- Outside $d(x_p) \le d_{\max}$ (where $p_{\mathrm{s}}(x_p) = 0$),
`extendedProp1QuotientAverageAoI` equals `⊤`. -/
theorem extendedProp1QuotientAverageAoI_eq_top
    {B_max η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ} (β η_eh P_w : ℝ)
    (hd : maxEffectiveDist B_max η D B Δ_T σ_sq < paIotDist x_p x_u y_u h_w) :
    extendedProp1QuotientAverageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w = ⊤ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hd.not_ge

/-! ### 4. Multi-Cycle PA-WPCN Renewal Process and End-to-End Convergence -/

/-- Canonical i.i.d. multi-cycle probability measure `Measure.infinitePi` of `paCycleSampleMeasure`.
-/
@[nolint defsWithUnderscore]
def paRenewalSampleMeasure {β : ℝ} (hβ : 0 ≤ β)
    (B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) : Measure (ℕ → (ℕ → ℕ) × ℕ) :=
  Measure.infinitePi fun _ : ℕ ↦
    paCycleSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w

/-- Unfolding definition of `paRenewalSampleMeasure`. -/
theorem paRenewalSampleMeasure_def {β : ℝ} (hβ : 0 ≤ β)
    (B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w =
      Measure.infinitePi fun _ : ℕ ↦
        paCycleSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w := by rfl

/-- For $\beta \ge 0$, `paRenewalSampleMeasure` is a probability measure. -/
theorem isProbabilityMeasure_paRenewalSampleMeasure {β : ℝ} (hβ : 0 ≤ β)
    (B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ) :
    IsProbabilityMeasure
      (paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) := by
  have := isProbabilityMeasure_paCycleSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w
  rw [paRenewalSampleMeasure_def]; infer_instance

/-- Sequence of natural-valued inter-reception slot counts $S_n(\omega)$ across renewal cycles. -/
@[nolint defsWithUnderscore]
def paCycleSlotsSeq (n : ℕ) (ω : ℕ → (ℕ → ℕ) × ℕ) : ℕ :=
  canonicalCycleSlotsNat (ω n)

/-- Unfolding definition of `paCycleSlotsSeq`. -/
theorem paCycleSlotsSeq_def (n : ℕ) (ω : ℕ → (ℕ → ℕ) × ℕ) :
    paCycleSlotsSeq n ω = canonicalCycleSlotsNat (ω n) := by rfl

section RenewalHelpers

variable {β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ}

private lemma measurable_paCycleSlotsSeq (n : ℕ) : Measurable (paCycleSlotsSeq n) :=
  measurable_canonicalCycleSlotsNat.comp (measurable_pi_apply n)

private lemma iIndepFun_paCycleSlotsSeq (hβ : 0 ≤ β) :
    iIndepFun paCycleSlotsSeq
      (paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) := by
  have := isProbabilityMeasure_paCycleSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w
  rw [paRenewalSampleMeasure_def]
  exact (TauCeti.Probability.iIndepFun_eval_infinitePi _).comp
    (fun _ ↦ canonicalCycleSlotsNat) (fun _ ↦ measurable_canonicalCycleSlotsNat)

private lemma measurePreserving_eval_paRenewalSampleMeasure (hβ : 0 ≤ β) (n : ℕ) :
    MeasurePreserving (fun ω : ℕ → (ℕ → ℕ) × ℕ ↦ ω n)
      (paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w)
      (paCycleSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) := by
  have := isProbabilityMeasure_paCycleSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w
  rw [paRenewalSampleMeasure_def]
  exact ⟨measurable_pi_apply n, Measure.infinitePi_map_eval _ n⟩

private lemma identDistrib_paCycleSlotsSeq (hβ : 0 ≤ β) (n : ℕ) :
    IdentDistrib (paCycleSlotsSeq n) (paCycleSlotsSeq 0)
      (paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w)
      (paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) := by
  refine ⟨(measurable_paCycleSlotsSeq n).aemeasurable,
    (measurable_paCycleSlotsSeq 0).aemeasurable, ?_⟩
  have hn := (measurePreserving_eval_paRenewalSampleMeasure
    (B_max := B_max) (η_eh := η_eh) (P_w := P_w) (η := η) (D := D) (B := B) (Δ_T := Δ_T)
    (σ_sq := σ_sq) (x_p := x_p) (x_u := x_u) (y_u := y_u) (h_w := h_w) hβ n).map_eq
  have h0 := (measurePreserving_eval_paRenewalSampleMeasure
    (B_max := B_max) (η_eh := η_eh) (P_w := P_w) (η := η) (D := D) (B := B) (Δ_T := Δ_T)
    (σ_sq := σ_sq) (x_p := x_p) (x_u := x_u) (y_u := y_u) (h_w := h_w) hβ 0).map_eq
  change Measure.map (canonicalCycleSlotsNat ∘ fun ω : ℕ → (ℕ → ℕ) × ℕ ↦ ω n) _ =
    Measure.map (canonicalCycleSlotsNat ∘ fun ω : ℕ → (ℕ → ℕ) × ℕ ↦ ω 0) _
  rw [← Measure.map_map measurable_canonicalCycleSlotsNat (measurable_pi_apply n),
    ← Measure.map_map measurable_canonicalCycleSlotsNat (measurable_pi_apply 0), hn, h0]

private lemma paRenewalSampleMeasure_paCycleSlotsSeq_zero_eq_zero (hβ : 0 ≤ β) :
    paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w
      {ω | paCycleSlotsSeq 0 ω = 0} = 0 := by
  have hmp := measurePreserving_eval_paRenewalSampleMeasure
    (B_max := B_max) (η_eh := η_eh) (P_w := P_w) (η := η) (D := D) (B := B) (Δ_T := Δ_T)
    (σ_sq := σ_sq) (x_p := x_p) (x_u := x_u) (y_u := y_u) (h_w := h_w) hβ 0
  have hmeas : MeasurableSet {z : (ℕ → ℕ) × ℕ | canonicalCycleSlotsNat z = 0} :=
    measurable_canonicalCycleSlotsNat (MeasurableSet.singleton 0)
  change paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w
    ((fun ω : ℕ → (ℕ → ℕ) × ℕ ↦ ω 0) ⁻¹' {z | canonicalCycleSlotsNat z = 0}) = 0
  rw [hmp.measure_preimage hmeas.nullMeasurableSet, paCycleSampleMeasure_def]
  exact chargingCycleSampleMeasure_canonicalCycleSlotsNat_eq_zero _
    (losProb_pos β x_p x_u y_u h_w) (losProb_le_one hβ x_p x_u y_u h_w) _

private lemma integrable_paCycleSlotsSeq_zero (hβ : 0 ≤ β)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    Integrable (fun ω ↦ (paCycleSlotsSeq 0 ω : ℝ))
      (paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) := by
  have hmp := measurePreserving_eval_paRenewalSampleMeasure
    (B_max := B_max) (η_eh := η_eh) (P_w := P_w) (η := η) (D := D) (B := B) (Δ_T := Δ_T)
    (σ_sq := σ_sq) (x_p := x_p) (x_u := x_u) (y_u := y_u) (h_w := h_w) hβ 0
  refine hmp.integrable_comp_of_integrable
    (g := fun z : (ℕ → ℕ) × ℕ ↦ (canonicalCycleSlotsNat z : ℝ)) ?_
  rw [paCycleSampleMeasure_def]
  exact integrable_canonicalCycleSlotsNat_chargingCycleSampleMeasure _
    (losProb_pos β x_p x_u y_u h_w) (losProb_le_one hβ x_p x_u y_u h_w)
    (txSuccessProbUnitInterval_ne_zero hβ hd)

private lemma integrable_sq_paCycleSlotsSeq_zero (hβ : 0 ≤ β)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    Integrable (fun ω ↦ (paCycleSlotsSeq 0 ω : ℝ) ^ 2)
      (paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) := by
  have hmp := measurePreserving_eval_paRenewalSampleMeasure
    (B_max := B_max) (η_eh := η_eh) (P_w := P_w) (η := η) (D := D) (B := B) (Δ_T := Δ_T)
    (σ_sq := σ_sq) (x_p := x_p) (x_u := x_u) (y_u := y_u) (h_w := h_w) hβ 0
  refine hmp.integrable_comp_of_integrable
    (g := fun z : (ℕ → ℕ) × ℕ ↦ (canonicalCycleSlotsNat z : ℝ) ^ 2) ?_
  rw [paCycleSampleMeasure_def]
  exact integrable_sq_canonicalCycleSlotsNat_chargingCycleSampleMeasure _
    (losProb_pos β x_p x_u y_u h_w) (losProb_le_one hβ x_p x_u y_u h_w)
    (txSuccessProbUnitInterval_ne_zero hβ hd)

private lemma integral_paCycleSlotsSeq_zero (hβ : 0 ≤ β)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    ∫ ω, (paCycleSlotsSeq 0 ω : ℝ)
        ∂(paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) =
      expectedInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w := by
  have hmp := measurePreserving_eval_paRenewalSampleMeasure
    (B_max := B_max) (η_eh := η_eh) (P_w := P_w) (η := η) (D := D) (B := B) (Δ_T := Δ_T)
    (σ_sq := σ_sq) (x_p := x_p) (x_u := x_u) (y_u := y_u) (h_w := h_w) hβ 0
  have hmeas : Measurable (fun z : (ℕ → ℕ) × ℕ ↦ (canonicalCycleSlotsNat z : ℝ)) :=
    Measurable.of_discrete.comp measurable_canonicalCycleSlotsNat
  have hcomp : ∫ ω, (paCycleSlotsSeq 0 ω : ℝ)
        ∂(paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) =
      ∫ z, (canonicalCycleSlotsNat z : ℝ)
        ∂(paCycleSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply 0).aemeasurable hmeas.aestronglyMeasurable]
    rfl
  rw [hcomp]
  simpa only [natCast_canonicalCycleSlotsNat] using
    integral_paCycleSlots_eq_expectedInterArrivalSlots hβ hd

private lemma integral_sq_paCycleSlotsSeq_zero (hβ : 0 ≤ β)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    ∫ ω, (paCycleSlotsSeq 0 ω : ℝ) ^ 2
        ∂(paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) =
      secondMomentInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w := by
  have hmp := measurePreserving_eval_paRenewalSampleMeasure
    (B_max := B_max) (η_eh := η_eh) (P_w := P_w) (η := η) (D := D) (B := B) (Δ_T := Δ_T)
    (σ_sq := σ_sq) (x_p := x_p) (x_u := x_u) (y_u := y_u) (h_w := h_w) hβ 0
  have hmeas : Measurable (fun z : (ℕ → ℕ) × ℕ ↦ (canonicalCycleSlotsNat z : ℝ) ^ 2) :=
    (Measurable.of_discrete.comp measurable_canonicalCycleSlotsNat).pow_const 2
  have hcomp : ∫ ω, (paCycleSlotsSeq 0 ω : ℝ) ^ 2
        ∂(paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) =
      ∫ z, (canonicalCycleSlotsNat z : ℝ) ^ 2
        ∂(paCycleSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply 0).aemeasurable hmeas.aestronglyMeasurable]
    rfl
  rw [hcomp]
  simpa only [natCast_canonicalCycleSlotsNat] using
    integral_sq_paCycleSlots_eq_secondMomentInterArrivalSlots hβ hd

end RenewalHelpers

/-- **End-to-end almost-sure packet reception rate**: for $\beta \ge 0$, $\Delta_T > 0$, and
$d(x_p) \le d_{\max}$, $M(t) / t \to 1 / (\Delta_T \mathbb{E}[S])$ almost surely. -/
theorem ae_tendsto_paRenewalRate
    {β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ}
    (hβ : 0 ≤ β) (hΔ : 0 < Δ_T)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    ∀ᵐ ω ∂(paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w),
      Tendsto (fun t : ℝ≥0 ↦ (TauCeti.Probability.renewalCountNat
          (cycleDuration paCycleSlotsSeq Δ_T hΔ.le) t ω : ℝ) / (t : ℝ)) atTop
        (𝓝 (1 / (Δ_T *
          expectedInterArrivalSlots β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w))) := by
  have := isProbabilityMeasure_paRenewalSampleMeasure hβ
    B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w
  have hlim := ae_tendsto_renewalCountNat_div_cycleDuration
    (P := paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) hΔ
    (fun i j hij ↦ (iIndepFun_paCycleSlotsSeq hβ).indepFun hij)
    (identDistrib_paCycleSlotsSeq hβ)
    (by rw [paRenewalSampleMeasure_paCycleSlotsSeq_zero_eq_zero hβ]; exact zero_lt_one)
    (integrable_paCycleSlotsSeq_zero hβ hd)
  rwa [integral_paCycleSlotsSeq_zero hβ hd] at hlim

/-- **End-to-end almost-sure time-average AoI convergence**: for $\beta \ge 0$, $\Delta_T > 0$,
and $d(x_p) \le d_{\max}$, $\frac{1}{t}\int_0^t \Delta(\tau, \omega)\,d\tau \to \bar{A}(x_p)$
almost surely. -/
theorem ae_tendsto_paIntervalIntegral_staircaseAoI_div
    {β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ}
    (hβ : 0 ≤ β) (hΔ : 0 < Δ_T)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    ∀ᵐ ω ∂(paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w),
      Tendsto (fun t : ℝ≥0 ↦
          (∫ τ in (0 : ℝ)..(t : ℝ), staircaseAoI paCycleSlotsSeq Δ_T hΔ τ ω) / (t : ℝ)) atTop
        (𝓝 (averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w)) := by
  have := isProbabilityMeasure_paRenewalSampleMeasure hβ
    B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w
  have hlim := ae_tendsto_intervalIntegral_staircaseAoI_div
    (P := paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) hΔ
    (fun i j hij ↦ (iIndepFun_paCycleSlotsSeq hβ).indepFun hij)
    (identDistrib_paCycleSlotsSeq hβ)
    (by rw [paRenewalSampleMeasure_paCycleSlotsSeq_zero_eq_zero hβ]; exact zero_lt_one)
    (integrable_paCycleSlotsSeq_zero hβ hd) (integrable_sq_paCycleSlotsSeq_zero hβ hd)
  rwa [integral_paCycleSlotsSeq_zero hβ hd, integral_sq_paCycleSlotsSeq_zero hβ hd,
    averageAoIFromMoments_eq_averageAoI β η_eh P_w hΔ.ne' hd] at hlim

/-- **End-to-end expected time-average AoI convergence**: for $\beta \ge 0$, $\Delta_T > 0$, and
$d(x_p) \le d_{\max}$, $\frac{1}{t}\mathbb{E}[\int_0^t \Delta(\tau, \omega)\,d\tau] \to
\bar{A}(x_p)$. -/
theorem tendsto_integral_paIntervalIntegral_staircaseAoI_div
    {β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w : ℝ}
    (hβ : 0 ≤ β) (hΔ : 0 < Δ_T)
    (hd : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq) :
    Tendsto (fun t : ℝ≥0 ↦
        (∫ ω, (∫ τ in (0 : ℝ)..(t : ℝ), staircaseAoI paCycleSlotsSeq Δ_T hΔ τ ω)
          ∂(paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w)) / (t : ℝ))
      atTop (𝓝 (averageAoI β B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w)) := by
  have hlim := tendsto_integral_intervalIntegral_staircaseAoI_div
    (P := paRenewalSampleMeasure hβ B_max η_eh P_w η D B Δ_T σ_sq x_p x_u y_u h_w) hΔ
    measurable_paCycleSlotsSeq (iIndepFun_paCycleSlotsSeq hβ) (identDistrib_paCycleSlotsSeq hβ)
    (by rw [paRenewalSampleMeasure_paCycleSlotsSeq_zero_eq_zero hβ]; exact zero_lt_one)
    (integrable_paCycleSlotsSeq_zero hβ hd) (integrable_sq_paCycleSlotsSeq_zero hβ hd)
  rwa [integral_paCycleSlotsSeq_zero hβ hd, integral_sq_paCycleSlotsSeq_zero hβ hd,
    averageAoIFromMoments_eq_averageAoI β η_eh P_w hΔ.ne' hd] at hlim

end Papers.arxiv_2511_05947

end
