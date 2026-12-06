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

public import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
public import TauCeti.Probability.Independence.InfinitePi

/-!
# Compound Random Sum Moments for Inter-Reception Slot Counts

This module formalizes the trial-count negative-binomial charging duration distribution $T$, the
trial-count geometric transmission-attempt distribution $M$, and the compound random sum moments
for the inter-reception slot count $S = \sum_{i=1}^M (T_i + 1)$ from `arXiv:2511.05947v1`
(§III and Appendix A).

## Main declarations

* `Papers.arxiv_2511_05947.chargingSlotsMeasure`: distribution of the total number of charging
  slots $T = k + K$ required to complete $K$ successful energy-harvesting slots when failures $k$
  follow a negative-binomial law with shape $K$ and slot success probability $p$.
* `Papers.arxiv_2511_05947.integral_id_map_cast_chargingSlotsMeasure`,
  `Papers.arxiv_2511_05947.variance_id_map_cast_chargingSlotsMeasure`, and
  `Papers.arxiv_2511_05947.integral_sq_map_cast_chargingSlotsMeasure`: mean $K / p$, variance
  $K(1 - p) / p^2$, and second moment $K(1 - p + K) / p^2$ of $T$.
* `Papers.arxiv_2511_05947.txAttemptsMeasure`: distribution of the total number of transmission
  attempts $M = m + 1$ until the first successful reception when failures $m$ follow a geometric
  law with success probability $p_{\mathrm{s}}$.
* `Papers.arxiv_2511_05947.integral_id_map_cast_txAttemptsMeasure`,
  `Papers.arxiv_2511_05947.variance_id_map_cast_txAttemptsMeasure`, and
  `Papers.arxiv_2511_05947.integral_sq_map_cast_txAttemptsMeasure`: mean $1 / p_{\mathrm{s}}$,
  variance $(1 - p_{\mathrm{s}}) / p_{\mathrm{s}}^2$, and second moment
  $(2 - p_{\mathrm{s}}) / p_{\mathrm{s}}^2$ of $M$.
* `Papers.arxiv_2511_05947.cycleSlotsGivenAttempts`: the $m$-attempt inter-reception slot count
  $\sum_{i=0}^{m-1} (T_i + 1)$, together with its conditional expectation, conditional variance,
  and conditional second moment.
* `Papers.arxiv_2511_05947.integral_compound_first_moment`,
  `Papers.arxiv_2511_05947.integral_compound_second_moment`,
  `Papers.arxiv_2511_05947.integral_cycleSlotsGivenAttempts_prod`,
  `Papers.arxiv_2511_05947.integral_sq_cycleSlotsGivenAttempts_prod`, and
  `Papers.arxiv_2511_05947.chargingCycleSampleMeasure`: unconditionally integrated first and
  second moments of the compound sum $S = \sum_{i=1}^M (T_i + 1)$ on product spaces and on the
  canonical infinite-product sample space.

## Source correspondence

* Appendix A, Eq. (A.1) (`AoI_PA_WPCN.tex:450-460`): `chargingSlotsMeasure`,
  `integral_id_map_cast_chargingSlotsMeasure`.
* Appendix A, Eq. (A.2) (`AoI_PA_WPCN.tex:462-470`): `variance_id_map_cast_chargingSlotsMeasure`,
  `integral_sq_map_cast_chargingSlotsMeasure`.
* Appendix A, Eq. (A.3) (`AoI_PA_WPCN.tex:477-484`): `cycleSlotsGivenAttempts`,
  `integral_cycleSlotsGivenAttempts`.
* Appendix A, Eq. (A.4) (`AoI_PA_WPCN.tex:487-494`): `integral_compound_first_moment`,
  `integral_compound_first_moment_chargingSlots`, `integral_cycleSlotsGivenAttempts_prod`,
  `integral_cycleSlotsGivenAttempts_chargingCycleSampleMeasure`.
* Appendix A, Eq. (A.5) (`AoI_PA_WPCN.tex:498-503`): `txAttemptsMeasure`,
  `integral_id_map_cast_txAttemptsMeasure`, `integral_sq_map_cast_txAttemptsMeasure`.
* Appendix A, Eq. (A.6) (`AoI_PA_WPCN.tex:506-514`): `integral_sq_cycleSlotsGivenAttempts`,
  `integral_compound_second_moment`, `integral_compound_second_moment_chargingSlots`,
  `integral_sq_cycleSlotsGivenAttempts_prod`,
  `integral_sq_cycleSlotsGivenAttempts_chargingCycleSampleMeasure`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_05947

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Trial-Count Negative-Binomial Charging Distribution $T$ -/

/-- Distribution of the total number of charging time slots $T = k + K$ required to complete $K$
successful energy-harvesting slots when the number of failed slots $k$ follows a negative-binomial
distribution with shape $K$ and per-slot success probability $p$. -/
@[nolint defsWithUnderscore]
def chargingSlotsMeasure (K : ℕ) (p : ℝ) : Measure ℕ :=
  (TauCeti.Probability.negativeBinomialMeasure (K : ℝ) p).map (fun k ↦ k + K)

/-- Unfolding definition of `chargingSlotsMeasure`. -/
theorem chargingSlotsMeasure_def (K : ℕ) (p : ℝ) :
    chargingSlotsMeasure K p =
      (TauCeti.Probability.negativeBinomialMeasure (K : ℝ) p).map (fun k ↦ k + K) := by
  rfl

/-- The real-cast pushforward of `chargingSlotsMeasure K p` is the translation by `(K : ℝ)` of the
real-cast pushforward of `negativeBinomialMeasure (K : ℝ) p`. -/
theorem map_cast_chargingSlotsMeasure (K : ℕ) (p : ℝ) :
    (chargingSlotsMeasure K p).map (Nat.cast : ℕ → ℝ) =
      ((TauCeti.Probability.negativeBinomialMeasure (K : ℝ) p).map (Nat.cast : ℕ → ℝ)).map
        (fun x : ℝ ↦ x + (K : ℝ)) := by
  rw [chargingSlotsMeasure, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext k
  simp [Nat.cast_add]

/-- For a valid per-slot energy-harvesting success probability `0 < p ≤ 1`,
`chargingSlotsMeasure K p` is a probability measure. -/
theorem isProbabilityMeasure_chargingSlotsMeasure (K : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (chargingSlotsMeasure K p) := by
  have : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (K : ℝ) p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg K) hp hp1
  rw [chargingSlotsMeasure]
  infer_instance

/-- The real cast of `chargingSlotsMeasure K p` has finite moments of every order `q` for
`0 < p ≤ 1`. -/
theorem memLp_id_map_cast_chargingSlotsMeasure (K : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (q : ℝ≥0) :
    MemLp id q ((chargingSlotsMeasure K p).map (Nat.cast : ℕ → ℝ)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (K : ℝ) p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg K) hp hp1
  rw [map_cast_chargingSlotsMeasure]
  have h_id : MemLp id q
      ((TauCeti.Probability.negativeBinomialMeasure (K : ℝ) p).map (Nat.cast : ℕ → ℝ)) :=
    TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure q
  have h_add : MemLp (fun x : ℝ ↦ x + (K : ℝ)) q
      ((TauCeti.Probability.negativeBinomialMeasure (K : ℝ) p).map (Nat.cast : ℕ → ℝ)) :=
    h_id.add (memLp_const (K : ℝ))
  exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr h_add

/-- The identity map on `ℝ` is integrable under the real-cast pushforward of
`chargingSlotsMeasure K p` for `0 < p ≤ 1`. -/
theorem integrable_id_map_cast_chargingSlotsMeasure (K : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    Integrable id ((chargingSlotsMeasure K p).map (Nat.cast : ℕ → ℝ)) := by
  have := isProbabilityMeasure_chargingSlotsMeasure K hp hp1
  exact (memLp_id_map_cast_chargingSlotsMeasure K hp hp1 1).integrable le_rfl

/-- The natural-to-real cast is integrable under `chargingSlotsMeasure K p` for `0 < p ≤ 1`. -/
theorem integrable_cast_chargingSlotsMeasure (K : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    Integrable (Nat.cast : ℕ → ℝ) (chargingSlotsMeasure K p) :=
  (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).mp
    (integrable_id_map_cast_chargingSlotsMeasure K hp hp1)

/-- The square of the natural-to-real cast is integrable under `chargingSlotsMeasure K p` for
`0 < p ≤ 1`. -/
theorem integrable_sq_cast_chargingSlotsMeasure (K : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (chargingSlotsMeasure K p) := by
  have h_sq : Integrable (fun x : ℝ ↦ x ^ 2)
      ((chargingSlotsMeasure K p).map (Nat.cast : ℕ → ℝ)) :=
    (memLp_id_map_cast_chargingSlotsMeasure K hp hp1 2).integrable_sq
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp h_sq

/-- The expected number of charging slots required to accumulate $K$ energy packets with per-slot
success probability $0 < p \le 1$ is $K / p$. -/
theorem integral_id_map_cast_chargingSlotsMeasure (K : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∫ x, x ∂((chargingSlotsMeasure K p).map (Nat.cast : ℕ → ℝ)) = (K : ℝ) / p := by
  have : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (K : ℝ) p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg K) hp hp1
  have h_mem : MemLp id 1
      ((TauCeti.Probability.negativeBinomialMeasure (K : ℝ) p).map (Nat.cast : ℕ → ℝ)) :=
    TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 1
  have h_int : Integrable id
      ((TauCeti.Probability.negativeBinomialMeasure (K : ℝ) p).map (Nat.cast : ℕ → ℝ)) :=
    h_mem.integrable le_rfl
  rw [map_cast_chargingSlotsMeasure, integral_map (by fun_prop) (by fun_prop)]
  change ∫ x, (id x + (K : ℝ))
    ∂((TauCeti.Probability.negativeBinomialMeasure (K : ℝ) p).map (Nat.cast : ℕ → ℝ)) = (K : ℝ) / p
  rw [integral_add h_int (integrable_const (K : ℝ)), integral_const]
  simp only [id_eq, probReal_univ, smul_eq_mul, one_mul]
  rw [TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure (Nat.cast_nonneg K) hp hp1]
  have hp_ne : p ≠ 0 := hp.ne'
  field_simp [hp_ne]
  ring

/-- The variance of the number of charging slots required to accumulate $K$ energy packets with
per-slot success probability $0 < p \le 1$ is $K(1 - p) / p^2$. -/
theorem variance_id_map_cast_chargingSlotsMeasure (K : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    variance id ((chargingSlotsMeasure K p).map (Nat.cast : ℕ → ℝ)) =
      (K : ℝ) * (1 - p) / p ^ 2 := by
  have : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (K : ℝ) p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg K) hp hp1
  rw [map_cast_chargingSlotsMeasure, variance_id_map (by fun_prop),
    variance_add_const (X := fun x : ℝ ↦ x) aestronglyMeasurable_id (K : ℝ)]
  exact TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure
    (Nat.cast_nonneg K) hp hp1

/-- The second raw moment of the number of charging slots required to accumulate $K$ energy packets
with per-slot success probability $0 < p \le 1$ is $K(1 - p + K) / p^2$. -/
theorem integral_sq_map_cast_chargingSlotsMeasure (K : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∫ x, x ^ 2 ∂((chargingSlotsMeasure K p).map (Nat.cast : ℕ → ℝ)) =
      (K : ℝ) * (1 - p + (K : ℝ)) / p ^ 2 := by
  have : IsProbabilityMeasure (chargingSlotsMeasure K p) :=
    isProbabilityMeasure_chargingSlotsMeasure K hp hp1
  have hvar := variance_id_map_cast_chargingSlotsMeasure K hp hp1
  rw [variance_eq_sub (memLp_id_map_cast_chargingSlotsMeasure K hp hp1 2)] at hvar
  simp only [Pi.pow_apply, id_eq, integral_id_map_cast_chargingSlotsMeasure K hp hp1] at hvar
  rw [sub_eq_iff_eq_add.mp hvar]
  have hp_ne : p ≠ 0 := hp.ne'
  field_simp [hp_ne]

/-! ### 2. Trial-Count Geometric Transmission-Attempt Distribution $M$ -/

/-- Distribution of the total number of packet transmission attempts $M = m + 1$ until the first
successful reception when the number of failed attempts $m$ follows a geometric distribution with
success probability $p_{\mathrm{s}} \in [0, 1]$. -/
@[nolint defsWithUnderscore]
def txAttemptsMeasure (p_s : unitInterval) : Measure ℕ :=
  (geometricMeasure p_s).map (fun m ↦ m + 1)

/-- Unfolding definition of `txAttemptsMeasure`. -/
theorem txAttemptsMeasure_def (p_s : unitInterval) :
    txAttemptsMeasure p_s = (geometricMeasure p_s).map (fun m ↦ m + 1) := by
  rfl

/-- For nonzero success probability `p_s ≠ 0`, the trial-count geometric law
`txAttemptsMeasure p_s` coincides with the shape-$1$ trial-count negative-binomial law
`chargingSlotsMeasure 1 (p_s : ℝ)`. -/
theorem txAttemptsMeasure_eq_chargingSlotsMeasure_one {p_s : unitInterval} (hp_s : p_s ≠ 0) :
    txAttemptsMeasure p_s = chargingSlotsMeasure 1 (p_s : ℝ) := by
  rw [txAttemptsMeasure, chargingSlotsMeasure,
    TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one p_s hp_s, Nat.cast_one]

/-- For every parameter `p_s : unitInterval`, `txAttemptsMeasure p_s` is a probability measure. -/
theorem isProbabilityMeasure_txAttemptsMeasure (p_s : unitInterval) :
    IsProbabilityMeasure (txAttemptsMeasure p_s) := by
  rw [txAttemptsMeasure]
  infer_instance

/-- For nonzero success probability `p_s ≠ 0`, the real cast of `txAttemptsMeasure p_s` has finite
moments of every order `q`. -/
theorem memLp_id_map_cast_txAttemptsMeasure {p_s : unitInterval} (hp_s : p_s ≠ 0) (q : ℝ≥0) :
    MemLp id q ((txAttemptsMeasure p_s).map (Nat.cast : ℕ → ℝ)) := by
  have hp0 : 0 < (p_s : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp_s)
  rw [txAttemptsMeasure_eq_chargingSlotsMeasure_one hp_s]
  exact memLp_id_map_cast_chargingSlotsMeasure 1 hp0 p_s.2.2 q

/-- For nonzero success probability `p_s ≠ 0`, the identity map on `ℝ` is integrable under the
real-cast pushforward of `txAttemptsMeasure p_s`. -/
theorem integrable_id_map_cast_txAttemptsMeasure {p_s : unitInterval} (hp_s : p_s ≠ 0) :
    Integrable id ((txAttemptsMeasure p_s).map (Nat.cast : ℕ → ℝ)) := by
  have hp0 : 0 < (p_s : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp_s)
  rw [txAttemptsMeasure_eq_chargingSlotsMeasure_one hp_s]
  exact integrable_id_map_cast_chargingSlotsMeasure 1 hp0 p_s.2.2

/-- For nonzero success probability `p_s ≠ 0`, the square map `x ↦ x ^ 2` is integrable under the
real-cast pushforward of `txAttemptsMeasure p_s`. -/
theorem integrable_sq_map_cast_txAttemptsMeasure {p_s : unitInterval} (hp_s : p_s ≠ 0) :
    Integrable (fun x : ℝ ↦ x ^ 2) ((txAttemptsMeasure p_s).map (Nat.cast : ℕ → ℝ)) :=
  (memLp_id_map_cast_txAttemptsMeasure hp_s 2).integrable_sq

/-- For nonzero success probability `p_s ≠ 0`, the expected number of transmission attempts until
the first successful reception is $1 / p_{\mathrm{s}}$. -/
theorem integral_id_map_cast_txAttemptsMeasure {p_s : unitInterval} (hp_s : p_s ≠ 0) :
    ∫ x, x ∂((txAttemptsMeasure p_s).map (Nat.cast : ℕ → ℝ)) = 1 / (p_s : ℝ) := by
  have hp0 : 0 < (p_s : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp_s)
  rw [txAttemptsMeasure_eq_chargingSlotsMeasure_one hp_s,
    integral_id_map_cast_chargingSlotsMeasure 1 hp0 p_s.2.2, Nat.cast_one]

/-- For nonzero success probability `p_s ≠ 0`, the variance of the number of transmission attempts
until the first successful reception is $(1 - p_{\mathrm{s}}) / p_{\mathrm{s}}^2$. -/
theorem variance_id_map_cast_txAttemptsMeasure {p_s : unitInterval} (hp_s : p_s ≠ 0) :
    variance id ((txAttemptsMeasure p_s).map (Nat.cast : ℕ → ℝ)) =
      (1 - (p_s : ℝ)) / (p_s : ℝ) ^ 2 := by
  have hp0 : 0 < (p_s : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp_s)
  rw [txAttemptsMeasure_eq_chargingSlotsMeasure_one hp_s,
    variance_id_map_cast_chargingSlotsMeasure 1 hp0 p_s.2.2, Nat.cast_one, one_mul]

/-- For nonzero success probability `p_s ≠ 0`, the second raw moment of the number of transmission
attempts until the first successful reception is $(2 - p_{\mathrm{s}}) / p_{\mathrm{s}}^2$. -/
theorem integral_sq_map_cast_txAttemptsMeasure {p_s : unitInterval} (hp_s : p_s ≠ 0) :
    ∫ x, x ^ 2 ∂((txAttemptsMeasure p_s).map (Nat.cast : ℕ → ℝ)) =
      (2 - (p_s : ℝ)) / (p_s : ℝ) ^ 2 := by
  have hp0 : 0 < (p_s : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp_s)
  rw [txAttemptsMeasure_eq_chargingSlotsMeasure_one hp_s,
    integral_sq_map_cast_chargingSlotsMeasure 1 hp0 p_s.2.2, Nat.cast_one]
  ring

/-! ### 3. Compound Random Sum Moments for $S = \sum_{i=1}^M (T_i + 1)$ -/

/-- Total number of time slots elapsed across `m` charging-and-transmission attempts, where the
$i$-th attempt consumes `T i ω` charging slots followed by $1$ transmission slot. -/
@[nolint defsWithUnderscore]
def cycleSlotsGivenAttempts {Ω : Type*} (T : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range m, (T i ω + 1)

/-- Unfolding definition of `cycleSlotsGivenAttempts`. -/
theorem cycleSlotsGivenAttempts_def {Ω : Type*} (T : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    cycleSlotsGivenAttempts T m ω = ∑ i ∈ Finset.range m, (T i ω + 1) := by
  rfl

@[simp, grind =]
theorem cycleSlotsGivenAttempts_zero {Ω : Type*} (T : ℕ → Ω → ℝ) (ω : Ω) :
    cycleSlotsGivenAttempts T 0 ω = 0 := by
  simp [cycleSlotsGivenAttempts]

theorem cycleSlotsGivenAttempts_succ {Ω : Type*} (T : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    cycleSlotsGivenAttempts T (m + 1) ω = cycleSlotsGivenAttempts T m ω + (T m ω + 1) := by
  simp [cycleSlotsGivenAttempts, Finset.sum_range_succ]

/-- Decomposition of `cycleSlotsGivenAttempts T m ω` into the sum of charging durations plus the
`m` transmission slots. -/
theorem cycleSlotsGivenAttempts_eq_sum_add {Ω : Type*} (T : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    cycleSlotsGivenAttempts T m ω = (∑ i ∈ Finset.range m, T i ω) + (m : ℝ) := by
  rw [cycleSlotsGivenAttempts, Finset.sum_add_distrib]
  simp

/-- If `T i` is non-negative for all `i < m`, then `cycleSlotsGivenAttempts T m ω` is
non-negative. -/
theorem cycleSlotsGivenAttempts_nonneg {Ω : Type*} {T : ℕ → Ω → ℝ} {m : ℕ} {ω : Ω}
    (hT : ∀ i ∈ Finset.range m, 0 ≤ T i ω) :
    0 ≤ cycleSlotsGivenAttempts T m ω := by
  rw [cycleSlotsGivenAttempts]
  exact Finset.sum_nonneg fun i hi ↦ add_nonneg (hT i hi) zero_le_one

/-- For a fixed number of attempts `m`, if each charging duration `T i` (`i < m`) is integrable
under a probability measure `P`, then `cycleSlotsGivenAttempts T m` is integrable under `P`. -/
theorem integrable_cycleSlotsGivenAttempts {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} {m : ℕ}
    (h_int : ∀ i ∈ Finset.range m, Integrable (T i) P) :
    Integrable (cycleSlotsGivenAttempts T m) P := by
  unfold cycleSlotsGivenAttempts
  exact integrable_finsetSum (Finset.range m) fun i hi ↦ (h_int i hi).add (integrable_const 1)

/-- For a fixed number of attempts `m`, if each charging duration `T i` (`i < m`) belongs to
`MemLp _ q P` under a probability measure `P`, then `cycleSlotsGivenAttempts T m` belongs to
`MemLp _ q P`. -/
theorem memLp_cycleSlotsGivenAttempts {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} {m : ℕ} {q : ℝ≥0}
    (h_lp : ∀ i ∈ Finset.range m, MemLp (T i) q P) :
    MemLp (cycleSlotsGivenAttempts T m) q P := by
  have h_eq : cycleSlotsGivenAttempts T m =
      (fun ω ↦ ∑ i ∈ Finset.range m, T i ω) + (fun _ ↦ (m : ℝ)) := by
    ext ω
    exact cycleSlotsGivenAttempts_eq_sum_add T m ω
  rw [h_eq]
  exact (memLp_finsetSum (Finset.range m) h_lp).add (memLp_const (m : ℝ))

/-- Conditional expectation of the total cycle slots given $M = m$ attempts: if each charging
duration $T_i$ ($i < m$) is integrable with mean $\mu_T$, then
$\mathbb{E}[\sum_{i=0}^{m-1} (T_i + 1)] = m(1 + \mu_T)$. -/
theorem integral_cycleSlotsGivenAttempts {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} {m : ℕ} {μ_T : ℝ}
    (h_int : ∀ i ∈ Finset.range m, Integrable (T i) P)
    (h_mean : ∀ i ∈ Finset.range m, ∫ ω, T i ω ∂P = μ_T) :
    ∫ ω, cycleSlotsGivenAttempts T m ω ∂P = (m : ℝ) * (1 + μ_T) := by
  have h_eq : (fun ω ↦ cycleSlotsGivenAttempts T m ω) =
      fun ω ↦ (∑ i ∈ Finset.range m, T i ω) + (m : ℝ) := by
    ext ω
    exact cycleSlotsGivenAttempts_eq_sum_add T m ω
  rw [h_eq, integral_add (integrable_finsetSum (Finset.range m) h_int) (integrable_const (m : ℝ)),
    integral_finsetSum (Finset.range m) h_int, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  rw [Finset.sum_congr rfl h_mean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Conditional variance of the total cycle slots given $M = m$ attempts: if the charging durations
$T_i$ ($i < m$) are square-integrable, pairwise independent, and have variance $\sigma_T^2$, then
$\mathrm{Var}(\sum_{i=0}^{m-1} (T_i + 1)) = m \sigma_T^2$. -/
theorem variance_cycleSlotsGivenAttempts {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} {m : ℕ} {σ_T_sq : ℝ}
    (h_lp : ∀ i ∈ Finset.range m, MemLp (T i) 2 P)
    (h_indep : Pairwise (fun i j ↦ IndepFun (T i) (T j) P))
    (h_var : ∀ i ∈ Finset.range m, variance (T i) P = σ_T_sq) :
    variance (cycleSlotsGivenAttempts T m) P = (m : ℝ) * σ_T_sq := by
  have h_eq : cycleSlotsGivenAttempts T m =
      fun ω ↦ (∑ i ∈ Finset.range m, T i) ω + (m : ℝ) := by
    ext ω
    rw [cycleSlotsGivenAttempts_eq_sum_add, Finset.sum_apply]
  have h_sum_lp : MemLp (∑ i ∈ Finset.range m, T i) 2 P :=
    memLp_finsetSum' (Finset.range m) h_lp
  rw [h_eq, variance_add_const h_sum_lp.aestronglyMeasurable (m : ℝ),
    IndepFun.variance_sum h_lp (fun i _ j _ hij ↦ h_indep hij),
    Finset.sum_congr rfl h_var, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Conditional second moment of the total cycle slots given $M = m$ attempts: if the charging
durations $T_i$ ($i < m$) are square-integrable, pairwise independent, and have mean $\mu_T$ and
variance $\sigma_T^2$, then
$\mathbb{E}[(\sum_{i=0}^{m-1} (T_i + 1))^2] = m \sigma_T^2 + m^2 (1 + \mu_T)^2$. -/
theorem integral_sq_cycleSlotsGivenAttempts {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} {m : ℕ} {μ_T σ_T_sq : ℝ}
    (h_lp : ∀ i ∈ Finset.range m, MemLp (T i) 2 P)
    (h_indep : Pairwise (fun i j ↦ IndepFun (T i) (T j) P))
    (h_mean : ∀ i ∈ Finset.range m, ∫ ω, T i ω ∂P = μ_T)
    (h_var : ∀ i ∈ Finset.range m, variance (T i) P = σ_T_sq) :
    ∫ ω, (cycleSlotsGivenAttempts T m ω) ^ 2 ∂P =
      (m : ℝ) * σ_T_sq + (m : ℝ) ^ 2 * (1 + μ_T) ^ 2 := by
  have h_int : ∀ i ∈ Finset.range m, Integrable (T i) P :=
    fun i hi ↦ (h_lp i hi).integrable one_le_two
  have h_var_eq := variance_cycleSlotsGivenAttempts h_lp h_indep h_var
  rw [variance_eq_sub (memLp_cycleSlotsGivenAttempts h_lp)] at h_var_eq
  simp only [Pi.pow_apply, integral_cycleSlotsGivenAttempts h_int h_mean] at h_var_eq
  rw [sub_eq_iff_eq_add.mp h_var_eq]
  ring

/-- Law of total expectation for the first moment of the compound sum $S = \sum_{i=1}^M (T_i + 1)$
when integrating the conditional mean $m(1 + \mu_T)$ against `txAttemptsMeasure p_s`. -/
theorem integral_compound_first_moment {p_s : unitInterval} (hp_s : p_s ≠ 0) (μ_T : ℝ) :
    ∫ m, m * (1 + μ_T) ∂((txAttemptsMeasure p_s).map (Nat.cast : ℕ → ℝ)) =
      (1 + μ_T) * (1 / (p_s : ℝ)) := by
  rw [integral_mul_const, integral_id_map_cast_txAttemptsMeasure hp_s, mul_comm]

/-- Specialization of `integral_compound_first_moment` to the charging-slot mean $\mu_T = K / p$,
yielding $\mathbb{E}[S] = (p + K) / (p \, p_{\mathrm{s}})$. -/
theorem integral_compound_first_moment_chargingSlots (K : ℕ) {p : ℝ} (hp : p ≠ 0)
    {p_s : unitInterval} (hp_s : p_s ≠ 0) :
    ∫ m, m * (1 + (K : ℝ) / p) ∂((txAttemptsMeasure p_s).map (Nat.cast : ℕ → ℝ)) =
      (p + (K : ℝ)) / (p * (p_s : ℝ)) := by
  rw [integral_compound_first_moment hp_s]
  have hps : (p_s : ℝ) ≠ 0 :=
    (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp_s)).ne'
  field_simp [hp, hps]

/-- Law of total expectation for the second moment of the compound sum $S = \sum_{i=1}^M (T_i + 1)$
when integrating the conditional second moment $m \sigma_T^2 + m^2 (1 + \mu_T)^2$ against
`txAttemptsMeasure p_s`. -/
theorem integral_compound_second_moment {p_s : unitInterval} (hp_s : p_s ≠ 0)
    (μ_T σ_T_sq : ℝ) :
    ∫ m, (m * σ_T_sq + m ^ 2 * (1 + μ_T) ^ 2)
        ∂((txAttemptsMeasure p_s).map (Nat.cast : ℕ → ℝ)) =
      σ_T_sq * (1 / (p_s : ℝ)) + (1 + μ_T) ^ 2 * ((2 - (p_s : ℝ)) / (p_s : ℝ) ^ 2) := by
  let μ := (txAttemptsMeasure p_s).map (Nat.cast : ℕ → ℝ)
  have h1 : Integrable (fun m : ℝ ↦ m * σ_T_sq) μ :=
    (integrable_id_map_cast_txAttemptsMeasure hp_s).mul_const σ_T_sq
  have h2 : Integrable (fun m : ℝ ↦ m ^ 2 * (1 + μ_T) ^ 2) μ :=
    (integrable_sq_map_cast_txAttemptsMeasure hp_s).mul_const ((1 + μ_T) ^ 2)
  rw [integral_add h1 h2, integral_mul_const, integral_mul_const,
    integral_id_map_cast_txAttemptsMeasure hp_s, integral_sq_map_cast_txAttemptsMeasure hp_s]
  ring

/-- Specialization of `integral_compound_second_moment` to the charging-slot mean $\mu_T = K / p$
and variance $\sigma_T^2 = K(1 - p) / p^2$, giving the true second moment of the inter-reception
slot count $S = \sum_{i=1}^M (T_i + 1)$:
$\mathbb{E}[S^2] = \frac{K(1 - p)}{p^2 p_{\mathrm{s}}} +
\frac{(p + K)^2(2 - p_{\mathrm{s}})}{p^2 p_{\mathrm{s}}^2}$. -/
theorem integral_compound_second_moment_chargingSlots (K : ℕ) {p : ℝ} (hp : p ≠ 0)
    {p_s : unitInterval} (hp_s : p_s ≠ 0) :
    ∫ m, (m * ((K : ℝ) * (1 - p) / p ^ 2) + m ^ 2 * (1 + (K : ℝ) / p) ^ 2)
        ∂((txAttemptsMeasure p_s).map (Nat.cast : ℕ → ℝ)) =
      (K : ℝ) * (1 - p) / (p ^ 2 * (p_s : ℝ)) +
        (p + (K : ℝ)) ^ 2 * (2 - (p_s : ℝ)) / (p ^ 2 * (p_s : ℝ) ^ 2) := by
  rw [integral_compound_second_moment hp_s]
  have hps : (p_s : ℝ) ≠ 0 :=
    (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp_s)).ne'
  field_simp [hp, hps]

/-- Evaluating the linear-plus-quadratic integral with the raw second moment
$\mathbb{E}[T^2] = K(1 - p + K) / p^2$ in place of $\mathrm{Var}(T) = K(1 - p) / p^2$ yields the
printed expression in Appendix A, Eq. (A.6), which exceeds the true compound second moment by
$K^2 / (p^2 p_{\mathrm{s}})$. -/
theorem integral_compound_second_moment_with_raw_second_moment (K : ℕ) {p : ℝ} (hp : p ≠ 0)
    {p_s : unitInterval} (hp_s : p_s ≠ 0) :
    ∫ m, (m * ((K : ℝ) * (1 - p + (K : ℝ)) / p ^ 2) + m ^ 2 * (1 + (K : ℝ) / p) ^ 2)
        ∂((txAttemptsMeasure p_s).map (Nat.cast : ℕ → ℝ)) =
      (K : ℝ) * (1 - p + (K : ℝ)) / (p ^ 2 * (p_s : ℝ)) +
        (p + (K : ℝ)) ^ 2 * (2 - (p_s : ℝ)) / (p ^ 2 * (p_s : ℝ) ^ 2) := by
  rw [integral_compound_second_moment hp_s]
  have hps : (p_s : ℝ) ≠ 0 :=
    (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp_s)).ne'
  field_simp [hp, hps]

/-! #### Joint Product-Space Realization of the Compound Random Sum -/

private lemma measurable_uncurry_of_countable {Ω : Type*} [MeasurableSpace Ω]
    {g : ℕ → Ω → ℝ} (hg : ∀ m, Measurable (g m)) :
    Measurable (fun z : Ω × ℕ ↦ g z.2 z.1) := by
  intro s hs
  have hpre : (fun z : Ω × ℕ ↦ g z.2 z.1) ⁻¹' s =
      ⋃ m : ℕ, ((g m ⁻¹' s) ×ˢ ({m} : Set ℕ)) := by
    ext ⟨ω, m⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦ (hg m hs).prod (MeasurableSet.singleton m)

private lemma measurable_cycleSlotsGivenAttempts_prod {Ω : Type*} [MeasurableSpace Ω]
    {T : ℕ → Ω → ℝ} (hT : ∀ i, Measurable (T i)) :
    Measurable (fun z : Ω × ℕ ↦ cycleSlotsGivenAttempts T z.2 z.1) := by
  refine measurable_uncurry_of_countable fun m ↦ ?_
  unfold cycleSlotsGivenAttempts
  exact Finset.measurable_sum (Finset.range m) fun i _ ↦ (hT i).add measurable_const

/-- On the product probability space `P.prod (txAttemptsMeasure p_s)`, a sequence of measurable,
non-negative, integrable charging durations `T i` with common mean `μ_T` makes the compound sum
`(ω, m) ↦ cycleSlotsGivenAttempts T m ω` integrable. -/
theorem integrable_cycleSlotsGivenAttempts_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} {μ_T : ℝ}
    {p_s : unitInterval} (hp_s : p_s ≠ 0)
    (h_meas : ∀ i, Measurable (T i))
    (h_nonneg : ∀ i ω, 0 ≤ T i ω)
    (h_int : ∀ i, Integrable (T i) P)
    (h_mean : ∀ i, ∫ ω, T i ω ∂P = μ_T) :
    Integrable (fun z : Ω × ℕ ↦ cycleSlotsGivenAttempts T z.2 z.1)
      (P.prod (txAttemptsMeasure p_s)) := by
  have : IsProbabilityMeasure (txAttemptsMeasure p_s) :=
    isProbabilityMeasure_txAttemptsMeasure p_s
  rw [integrable_prod_iff' (measurable_cycleSlotsGivenAttempts_prod h_meas).aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun m ↦
    integrable_cycleSlotsGivenAttempts (fun i _ ↦ h_int i), ?_⟩
  have h_norm : (fun m : ℕ ↦ ∫ ω, ‖cycleSlotsGivenAttempts T m ω‖ ∂P) =
      fun m : ℕ ↦ (m : ℝ) * (1 + μ_T) := by
    ext m
    have h_eq : (fun ω ↦ ‖cycleSlotsGivenAttempts T m ω‖) =
        fun ω ↦ cycleSlotsGivenAttempts T m ω := by
      ext ω
      exact Real.norm_of_nonneg (cycleSlotsGivenAttempts_nonneg fun i _ ↦ h_nonneg i ω)
    rw [h_eq, integral_cycleSlotsGivenAttempts (fun i _ ↦ h_int i) (fun i _ ↦ h_mean i)]
  rw [h_norm]
  have h_map : Integrable (fun x : ℝ ↦ x * (1 + μ_T))
      ((txAttemptsMeasure p_s).map (Nat.cast : ℕ → ℝ)) :=
    (integrable_id_map_cast_txAttemptsMeasure hp_s).mul_const (1 + μ_T)
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp h_map

/-- Fubini realization of the compound random sum expectation on `P.prod (txAttemptsMeasure p_s)`:
for measurable, non-negative, integrable charging durations `T i` with mean `μ_T`,
$\mathbb{E}[S] = (1 + \mu_T) / p_{\mathrm{s}}$. -/
theorem integral_cycleSlotsGivenAttempts_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} {μ_T : ℝ}
    {p_s : unitInterval} (hp_s : p_s ≠ 0)
    (h_meas : ∀ i, Measurable (T i))
    (h_nonneg : ∀ i ω, 0 ≤ T i ω)
    (h_int : ∀ i, Integrable (T i) P)
    (h_mean : ∀ i, ∫ ω, T i ω ∂P = μ_T) :
    ∫ z, cycleSlotsGivenAttempts T z.2 z.1 ∂(P.prod (txAttemptsMeasure p_s)) =
      (1 + μ_T) * (1 / (p_s : ℝ)) := by
  have : IsProbabilityMeasure (txAttemptsMeasure p_s) :=
    isProbabilityMeasure_txAttemptsMeasure p_s
  have hf := integrable_cycleSlotsGivenAttempts_prod hp_s h_meas h_nonneg h_int h_mean
  rw [integral_prod_symm _ hf]
  have h_inner : (fun m : ℕ ↦ ∫ ω, cycleSlotsGivenAttempts T m ω ∂P) =
      fun m : ℕ ↦ (m : ℝ) * (1 + μ_T) := by
    ext m
    exact integral_cycleSlotsGivenAttempts (fun i _ ↦ h_int i) (fun i _ ↦ h_mean i)
  rw [h_inner, ← integral_compound_first_moment hp_s,
    integral_map (by fun_prop) (by fun_prop)]

/-- Joint product-space expectation of the compound random sum $S = \sum_{i=1}^M (T_i + 1)$ when
each charging duration has mean $\mu_T = K / p$, yielding $(p + K) / (p \, p_{\mathrm{s}})$. -/
theorem integral_cycleSlotsGivenAttempts_prod_chargingSlots {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} (K : ℕ) {p : ℝ} (hp : p ≠ 0)
    {p_s : unitInterval} (hp_s : p_s ≠ 0)
    (h_meas : ∀ i, Measurable (T i))
    (h_nonneg : ∀ i ω, 0 ≤ T i ω)
    (h_int : ∀ i, Integrable (T i) P)
    (h_mean : ∀ i, ∫ ω, T i ω ∂P = (K : ℝ) / p) :
    ∫ z, cycleSlotsGivenAttempts T z.2 z.1 ∂(P.prod (txAttemptsMeasure p_s)) =
      (p + (K : ℝ)) / (p * (p_s : ℝ)) := by
  rw [integral_cycleSlotsGivenAttempts_prod hp_s h_meas h_nonneg h_int h_mean]
  have hps : (p_s : ℝ) ≠ 0 :=
    (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp_s)).ne'
  field_simp [hp, hps]

/-- On the product probability space `P.prod (txAttemptsMeasure p_s)`, a sequence of measurable,
square-integrable, pairwise independent charging durations `T i` with mean `μ_T` and variance
`σ_T_sq` makes the squared compound sum `(ω, m) ↦ (cycleSlotsGivenAttempts T m ω) ^ 2`
integrable. -/
theorem integrable_sq_cycleSlotsGivenAttempts_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} {μ_T σ_T_sq : ℝ}
    {p_s : unitInterval} (hp_s : p_s ≠ 0)
    (h_meas : ∀ i, Measurable (T i))
    (h_lp : ∀ i, MemLp (T i) 2 P)
    (h_indep : Pairwise (fun i j ↦ IndepFun (T i) (T j) P))
    (h_mean : ∀ i, ∫ ω, T i ω ∂P = μ_T)
    (h_var : ∀ i, variance (T i) P = σ_T_sq) :
    Integrable (fun z : Ω × ℕ ↦ (cycleSlotsGivenAttempts T z.2 z.1) ^ 2)
      (P.prod (txAttemptsMeasure p_s)) := by
  have : IsProbabilityMeasure (txAttemptsMeasure p_s) :=
    isProbabilityMeasure_txAttemptsMeasure p_s
  have h_meas_sq : Measurable (fun z : Ω × ℕ ↦ (cycleSlotsGivenAttempts T z.2 z.1) ^ 2) :=
    (measurable_cycleSlotsGivenAttempts_prod h_meas).pow_const 2
  rw [integrable_prod_iff' h_meas_sq.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun m ↦
    (memLp_cycleSlotsGivenAttempts fun i _ ↦ h_lp i).integrable_sq, ?_⟩
  have h_norm : (fun m : ℕ ↦ ∫ ω, ‖(cycleSlotsGivenAttempts T m ω) ^ 2‖ ∂P) =
      fun m : ℕ ↦ (m : ℝ) * σ_T_sq + (m : ℝ) ^ 2 * (1 + μ_T) ^ 2 := by
    ext m
    have h_eq : (fun ω ↦ ‖(cycleSlotsGivenAttempts T m ω) ^ 2‖) =
        fun ω ↦ (cycleSlotsGivenAttempts T m ω) ^ 2 := by
      ext ω
      exact Real.norm_of_nonneg (sq_nonneg _)
    rw [h_eq, integral_sq_cycleSlotsGivenAttempts (fun i _ ↦ h_lp i) h_indep
      (fun i _ ↦ h_mean i) (fun i _ ↦ h_var i)]
  rw [h_norm]
  let μ := (txAttemptsMeasure p_s).map (Nat.cast : ℕ → ℝ)
  have h_map : Integrable (fun x : ℝ ↦ x * σ_T_sq + x ^ 2 * (1 + μ_T) ^ 2) μ :=
    ((integrable_id_map_cast_txAttemptsMeasure hp_s).mul_const σ_T_sq).add
      ((integrable_sq_map_cast_txAttemptsMeasure hp_s).mul_const ((1 + μ_T) ^ 2))
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp h_map

/-- Fubini realization of the compound random sum second moment on
`P.prod (txAttemptsMeasure p_s)`: for measurable, square-integrable, pairwise independent charging
durations `T i` with mean `μ_T` and variance `σ_T_sq`,
$\mathbb{E}[S^2] = \sigma_T^2 / p_{\mathrm{s}} +
(1 + \mu_T)^2 (2 - p_{\mathrm{s}}) / p_{\mathrm{s}}^2$. -/
theorem integral_sq_cycleSlotsGivenAttempts_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} {μ_T σ_T_sq : ℝ}
    {p_s : unitInterval} (hp_s : p_s ≠ 0)
    (h_meas : ∀ i, Measurable (T i))
    (h_lp : ∀ i, MemLp (T i) 2 P)
    (h_indep : Pairwise (fun i j ↦ IndepFun (T i) (T j) P))
    (h_mean : ∀ i, ∫ ω, T i ω ∂P = μ_T)
    (h_var : ∀ i, variance (T i) P = σ_T_sq) :
    ∫ z, (cycleSlotsGivenAttempts T z.2 z.1) ^ 2 ∂(P.prod (txAttemptsMeasure p_s)) =
      σ_T_sq * (1 / (p_s : ℝ)) + (1 + μ_T) ^ 2 * ((2 - (p_s : ℝ)) / (p_s : ℝ) ^ 2) := by
  have : IsProbabilityMeasure (txAttemptsMeasure p_s) :=
    isProbabilityMeasure_txAttemptsMeasure p_s
  have hf := integrable_sq_cycleSlotsGivenAttempts_prod hp_s h_meas h_lp h_indep h_mean h_var
  rw [integral_prod_symm _ hf]
  have h_inner : (fun m : ℕ ↦ ∫ ω, (cycleSlotsGivenAttempts T m ω) ^ 2 ∂P) =
      fun m : ℕ ↦ (m : ℝ) * σ_T_sq + (m : ℝ) ^ 2 * (1 + μ_T) ^ 2 := by
    ext m
    exact integral_sq_cycleSlotsGivenAttempts (fun i _ ↦ h_lp i) h_indep
      (fun i _ ↦ h_mean i) (fun i _ ↦ h_var i)
  rw [h_inner, ← integral_compound_second_moment hp_s,
    integral_map (by fun_prop) (by fun_prop)]

/-- Joint product-space second moment of the compound random sum $S = \sum_{i=1}^M (T_i + 1)$ when
each charging duration has mean $\mu_T = K / p$ and variance $\sigma_T^2 = K(1 - p) / p^2$. -/
theorem integral_sq_cycleSlotsGivenAttempts_prod_chargingSlots {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℕ → Ω → ℝ} (K : ℕ) {p : ℝ} (hp : p ≠ 0)
    {p_s : unitInterval} (hp_s : p_s ≠ 0)
    (h_meas : ∀ i, Measurable (T i))
    (h_lp : ∀ i, MemLp (T i) 2 P)
    (h_indep : Pairwise (fun i j ↦ IndepFun (T i) (T j) P))
    (h_mean : ∀ i, ∫ ω, T i ω ∂P = (K : ℝ) / p)
    (h_var : ∀ i, variance (T i) P = (K : ℝ) * (1 - p) / p ^ 2) :
    ∫ z, (cycleSlotsGivenAttempts T z.2 z.1) ^ 2 ∂(P.prod (txAttemptsMeasure p_s)) =
      (K : ℝ) * (1 - p) / (p ^ 2 * (p_s : ℝ)) +
        (p + (K : ℝ)) ^ 2 * (2 - (p_s : ℝ)) / (p ^ 2 * (p_s : ℝ) ^ 2) := by
  rw [integral_sq_cycleSlotsGivenAttempts_prod hp_s h_meas h_lp h_indep h_mean h_var]
  have hps : (p_s : ℝ) ≠ 0 :=
    (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp_s)).ne'
  field_simp [hp, hps]

/-! #### Canonical Infinite-Product Sample Space Realization -/

/-- Canonical joint probability measure on `(ℕ → ℕ) × ℕ` whose first coordinate is an i.i.d.
sequence of charging durations distributed according to `chargingSlotsMeasure K p` and whose second
coordinate is an independent transmission-attempt count distributed according to
`txAttemptsMeasure p_s`. -/
@[nolint defsWithUnderscore]
def chargingCycleSampleMeasure (K : ℕ) (p : ℝ) (p_s : unitInterval) :
    Measure ((ℕ → ℕ) × ℕ) :=
  (Measure.infinitePi (fun _ : ℕ ↦ chargingSlotsMeasure K p)).prod (txAttemptsMeasure p_s)

/-- Unfolding definition of `chargingCycleSampleMeasure`. -/
theorem chargingCycleSampleMeasure_def (K : ℕ) (p : ℝ) (p_s : unitInterval) :
    chargingCycleSampleMeasure K p p_s =
      (Measure.infinitePi (fun _ : ℕ ↦ chargingSlotsMeasure K p)).prod (txAttemptsMeasure p_s) := by
  rfl

/-- Coordinate random variables `T_i(ω) = (ω i : ℝ)` on the canonical sequence space `ℕ → ℕ`. -/
@[nolint defsWithUnderscore]
def canonicalChargingSeq (i : ℕ) (ω : ℕ → ℕ) : ℝ :=
  (ω i : ℝ)

/-- Unfolding definition of `canonicalChargingSeq`. -/
@[simp, grind =]
theorem canonicalChargingSeq_apply (i : ℕ) (ω : ℕ → ℕ) :
    canonicalChargingSeq i ω = (ω i : ℝ) := by
  rfl

/-- For `0 < p ≤ 1` and any `p_s : unitInterval`, `chargingCycleSampleMeasure K p p_s` is a
probability measure on `(ℕ → ℕ) × ℕ`. -/
theorem isProbabilityMeasure_chargingCycleSampleMeasure (K : ℕ) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) (p_s : unitInterval) :
    IsProbabilityMeasure (chargingCycleSampleMeasure K p p_s) := by
  have : IsProbabilityMeasure (chargingSlotsMeasure K p) :=
    isProbabilityMeasure_chargingSlotsMeasure K hp hp1
  have : IsProbabilityMeasure (txAttemptsMeasure p_s) :=
    isProbabilityMeasure_txAttemptsMeasure p_s
  rw [chargingCycleSampleMeasure]
  infer_instance

private lemma map_canonicalChargingSeq_infinitePi (K : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (i : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ chargingSlotsMeasure K p)).map (canonicalChargingSeq i) =
      (chargingSlotsMeasure K p).map (Nat.cast : ℕ → ℝ) := by
  have : IsProbabilityMeasure (chargingSlotsMeasure K p) :=
    isProbabilityMeasure_chargingSlotsMeasure K hp hp1
  calc
    (Measure.infinitePi (fun _ : ℕ ↦ chargingSlotsMeasure K p)).map (canonicalChargingSeq i)
      = ((Measure.infinitePi (fun _ : ℕ ↦ chargingSlotsMeasure K p)).map
          (fun ω : ℕ → ℕ ↦ ω i)).map (Nat.cast : ℕ → ℝ) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
    _ = (chargingSlotsMeasure K p).map (Nat.cast : ℕ → ℝ) := by
        rw [Measure.infinitePi_map_eval]

private lemma memLp_canonicalChargingSeq_infinitePi (K : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (i : ℕ) (q : ℝ≥0) :
    MemLp (canonicalChargingSeq i) q
      (Measure.infinitePi (fun _ : ℕ ↦ chargingSlotsMeasure K p)) := by
  have h_lp := memLp_id_map_cast_chargingSlotsMeasure K hp hp1 q
  rw [← map_canonicalChargingSeq_infinitePi K hp hp1 i] at h_lp
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    ((Measurable.of_discrete.comp (measurable_pi_apply i)).aemeasurable)).mp h_lp

private lemma integral_canonicalChargingSeq_infinitePi (K : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (i : ℕ) :
    ∫ ω, canonicalChargingSeq i ω
        ∂(Measure.infinitePi (fun _ : ℕ ↦ chargingSlotsMeasure K p)) =
      (K : ℝ) / p := by
  rw [← integral_id_map_cast_chargingSlotsMeasure K hp hp1,
    ← map_canonicalChargingSeq_infinitePi K hp hp1 i]
  exact (integral_map ((Measurable.of_discrete.comp (measurable_pi_apply i)).aemeasurable)
    aestronglyMeasurable_id).symm

private lemma variance_canonicalChargingSeq_infinitePi (K : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (i : ℕ) :
    variance (canonicalChargingSeq i)
        (Measure.infinitePi (fun _ : ℕ ↦ chargingSlotsMeasure K p)) =
      (K : ℝ) * (1 - p) / p ^ 2 := by
  rw [← variance_id_map_cast_chargingSlotsMeasure K hp hp1,
    ← map_canonicalChargingSeq_infinitePi K hp hp1 i]
  exact (variance_id_map
    ((Measurable.of_discrete.comp (measurable_pi_apply i)).aemeasurable)).symm

private lemma pairwise_indepFun_canonicalChargingSeq_infinitePi (K : ℕ) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) :
    Pairwise (fun i j ↦ IndepFun (canonicalChargingSeq i) (canonicalChargingSeq j)
      (Measure.infinitePi (fun _ : ℕ ↦ chargingSlotsMeasure K p))) := by
  have : IsProbabilityMeasure (chargingSlotsMeasure K p) :=
    isProbabilityMeasure_chargingSlotsMeasure K hp hp1
  have h_iindep :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ chargingSlotsMeasure K p)
  intro i j hij
  exact (h_iindep.indepFun hij).comp Measurable.of_discrete Measurable.of_discrete

/-- On the canonical infinite-product sample space `chargingCycleSampleMeasure K p p_s`, the first
moment of the compound inter-reception slot count $S = \sum_{i=1}^M (T_i + 1)$ is
$(p + K) / (p \, p_{\mathrm{s}})$. -/
theorem integral_cycleSlotsGivenAttempts_chargingCycleSampleMeasure (K : ℕ) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) {p_s : unitInterval} (hp_s : p_s ≠ 0) :
    ∫ z, cycleSlotsGivenAttempts canonicalChargingSeq z.2 z.1
        ∂(chargingCycleSampleMeasure K p p_s) =
      (p + (K : ℝ)) / (p * (p_s : ℝ)) := by
  have : IsProbabilityMeasure (chargingSlotsMeasure K p) :=
    isProbabilityMeasure_chargingSlotsMeasure K hp hp1
  exact integral_cycleSlotsGivenAttempts_prod_chargingSlots K hp.ne' hp_s
    (fun i ↦ Measurable.of_discrete.comp (measurable_pi_apply i))
    (fun _ _ ↦ Nat.cast_nonneg _)
    (fun i ↦ (memLp_canonicalChargingSeq_infinitePi K hp hp1 i 1).integrable le_rfl)
    (integral_canonicalChargingSeq_infinitePi K hp hp1)

/-- On the canonical infinite-product sample space `chargingCycleSampleMeasure K p p_s`, the second
moment of the compound inter-reception slot count $S = \sum_{i=1}^M (T_i + 1)$ is
$\frac{K(1 - p)}{p^2 p_{\mathrm{s}}} +
\frac{(p + K)^2(2 - p_{\mathrm{s}})}{p^2 p_{\mathrm{s}}^2}$. -/
theorem integral_sq_cycleSlotsGivenAttempts_chargingCycleSampleMeasure (K : ℕ) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) {p_s : unitInterval} (hp_s : p_s ≠ 0) :
    ∫ z, (cycleSlotsGivenAttempts canonicalChargingSeq z.2 z.1) ^ 2
        ∂(chargingCycleSampleMeasure K p p_s) =
      (K : ℝ) * (1 - p) / (p ^ 2 * (p_s : ℝ)) +
        (p + (K : ℝ)) ^ 2 * (2 - (p_s : ℝ)) / (p ^ 2 * (p_s : ℝ) ^ 2) := by
  have : IsProbabilityMeasure (chargingSlotsMeasure K p) :=
    isProbabilityMeasure_chargingSlotsMeasure K hp hp1
  exact integral_sq_cycleSlotsGivenAttempts_prod_chargingSlots K hp.ne' hp_s
    (fun i ↦ Measurable.of_discrete.comp (measurable_pi_apply i))
    (fun i ↦ memLp_canonicalChargingSeq_infinitePi K hp hp1 i 2)
    (pairwise_indepFun_canonicalChargingSeq_infinitePi K hp hp1)
    (integral_canonicalChargingSeq_infinitePi K hp hp1)
    (variance_canonicalChargingSeq_infinitePi K hp hp1)

/-- Natural-valued inter-reception slot count $S = \sum_{i=0}^{m-1} (T_i + 1)$ on the canonical
sample space `(ℕ → ℕ) × ℕ`. -/
@[nolint defsWithUnderscore]
def canonicalCycleSlotsNat (z : (ℕ → ℕ) × ℕ) : ℕ :=
  ∑ i ∈ Finset.range z.2, (z.1 i + 1)

/-- Unfolding definition of `canonicalCycleSlotsNat`. -/
theorem canonicalCycleSlotsNat_def (z : (ℕ → ℕ) × ℕ) :
    canonicalCycleSlotsNat z = ∑ i ∈ Finset.range z.2, (z.1 i + 1) := by
  rfl

/-- Casting `canonicalCycleSlotsNat` to `ℝ` agrees with `cycleSlotsGivenAttempts` on
`canonicalChargingSeq`. -/
theorem natCast_canonicalCycleSlotsNat (z : (ℕ → ℕ) × ℕ) :
    (canonicalCycleSlotsNat z : ℝ) = cycleSlotsGivenAttempts canonicalChargingSeq z.2 z.1 := by
  unfold canonicalCycleSlotsNat cycleSlotsGivenAttempts canonicalChargingSeq
  push_cast
  rfl

/-- `canonicalCycleSlotsNat` is measurable on `(ℕ → ℕ) × ℕ`. -/
theorem measurable_canonicalCycleSlotsNat : Measurable canonicalCycleSlotsNat := by
  have hcur : ∀ m : ℕ, Measurable (fun ω : ℕ → ℕ ↦ ∑ i ∈ Finset.range m, (ω i + 1)) := fun m ↦
    Finset.measurable_sum (Finset.range m) fun i _ ↦ (measurable_pi_apply i).add_const 1
  intro s hs
  have hpre : canonicalCycleSlotsNat ⁻¹' s =
      ⋃ m : ℕ, (((fun ω : ℕ → ℕ ↦ ∑ i ∈ Finset.range m, (ω i + 1)) ⁻¹' s) ×ˢ ({m} : Set ℕ)) := by
    ext ⟨ω, m⟩
    simp [canonicalCycleSlotsNat]
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦ (hcur m hs).prod (MeasurableSet.singleton m)

/-- Whenever `z.2 ≥ 1`, `canonicalCycleSlotsNat z ≥ 1`. -/
theorem canonicalCycleSlotsNat_pos_of_pos {z : (ℕ → ℕ) × ℕ} (hz : 0 < z.2) :
    0 < canonicalCycleSlotsNat z := by
  unfold canonicalCycleSlotsNat
  have h0 : 0 ∈ Finset.range z.2 := Finset.mem_range.mpr hz
  have hge := Finset.single_le_sum (f := fun i ↦ z.1 i + 1) (fun _ _ ↦ Nat.zero_le _) h0
  omega

/-- Under `chargingCycleSampleMeasure K p p_s`, `canonicalCycleSlotsNat` is nonzero almost surely
(in fact, `chargingCycleSampleMeasure K p p_s {z | canonicalCycleSlotsNat z = 0} = 0`). -/
theorem chargingCycleSampleMeasure_canonicalCycleSlotsNat_eq_zero (K : ℕ) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) (p_s : unitInterval) :
    chargingCycleSampleMeasure K p p_s {z | canonicalCycleSlotsNat z = 0} = 0 := by
  have : IsProbabilityMeasure (chargingSlotsMeasure K p) :=
    isProbabilityMeasure_chargingSlotsMeasure K hp hp1
  have : IsProbabilityMeasure (txAttemptsMeasure p_s) :=
    isProbabilityMeasure_txAttemptsMeasure p_s
  have hsub : {z : (ℕ → ℕ) × ℕ | canonicalCycleSlotsNat z = 0} ⊆ Set.univ ×ˢ ({0} : Set ℕ) := by
    intro z hz
    refine ⟨Set.mem_univ _, ?_⟩
    simp only [Set.mem_singleton_iff]
    by_contra hne
    exact Nat.ne_of_gt (canonicalCycleSlotsNat_pos_of_pos (Nat.pos_of_ne_zero hne)) hz
  have hzero_tx : txAttemptsMeasure p_s {0} = 0 := by
    rw [txAttemptsMeasure, Measure.map_apply (by fun_prop) (MeasurableSet.singleton 0)]
    have hempty : (fun m : ℕ ↦ m + 1) ⁻¹' {0} = ∅ := by ext m; simp
    rw [hempty, measure_empty]
  refine nonpos_iff_eq_zero.mp ?_
  calc
    chargingCycleSampleMeasure K p p_s {z | canonicalCycleSlotsNat z = 0}
        ≤ chargingCycleSampleMeasure K p p_s (Set.univ ×ˢ ({0} : Set ℕ)) :=
          measure_mono hsub
    _ = (Measure.infinitePi (fun _ : ℕ ↦ chargingSlotsMeasure K p)) Set.univ *
          txAttemptsMeasure p_s {0} := by
          rw [chargingCycleSampleMeasure, Measure.prod_prod]
    _ = 0 := by simp [hzero_tx]

/-- On `chargingCycleSampleMeasure K p p_s`, the real-cast inter-reception slot count is integrable
for `0 < p ≤ 1` and `p_s ≠ 0`. -/
theorem integrable_canonicalCycleSlotsNat_chargingCycleSampleMeasure (K : ℕ) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) {p_s : unitInterval} (hp_s : p_s ≠ 0) :
    Integrable (fun z ↦ (canonicalCycleSlotsNat z : ℝ)) (chargingCycleSampleMeasure K p p_s) := by
  have : IsProbabilityMeasure (chargingSlotsMeasure K p) :=
    isProbabilityMeasure_chargingSlotsMeasure K hp hp1
  rw [chargingCycleSampleMeasure_def]
  simpa only [natCast_canonicalCycleSlotsNat] using
    integrable_cycleSlotsGivenAttempts_prod hp_s
      (P := Measure.infinitePi (fun _ : ℕ ↦ chargingSlotsMeasure K p))
      (T := canonicalChargingSeq) (μ_T := (K : ℝ) / p)
      (fun i ↦ Measurable.of_discrete.comp (measurable_pi_apply i))
      (fun _ _ ↦ Nat.cast_nonneg _)
      (fun i ↦ (memLp_canonicalChargingSeq_infinitePi K hp hp1 i 1).integrable le_rfl)
      (integral_canonicalChargingSeq_infinitePi K hp hp1)

/-- On `chargingCycleSampleMeasure K p p_s`, the square of the real-cast inter-reception slot count
is integrable for `0 < p ≤ 1` and `p_s ≠ 0`. -/
theorem integrable_sq_canonicalCycleSlotsNat_chargingCycleSampleMeasure (K : ℕ) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) {p_s : unitInterval} (hp_s : p_s ≠ 0) :
    Integrable (fun z ↦ (canonicalCycleSlotsNat z : ℝ) ^ 2)
      (chargingCycleSampleMeasure K p p_s) := by
  have : IsProbabilityMeasure (chargingSlotsMeasure K p) :=
    isProbabilityMeasure_chargingSlotsMeasure K hp hp1
  rw [chargingCycleSampleMeasure_def]
  simpa only [natCast_canonicalCycleSlotsNat] using
    integrable_sq_cycleSlotsGivenAttempts_prod hp_s
      (P := Measure.infinitePi (fun _ : ℕ ↦ chargingSlotsMeasure K p))
      (T := canonicalChargingSeq) (μ_T := (K : ℝ) / p) (σ_T_sq := (K : ℝ) * (1 - p) / p ^ 2)
      (fun i ↦ Measurable.of_discrete.comp (measurable_pi_apply i))
      (fun i ↦ memLp_canonicalChargingSeq_infinitePi K hp hp1 i 2)
      (pairwise_indepFun_canonicalChargingSeq_infinitePi K hp hp1)
      (integral_canonicalChargingSeq_infinitePi K hp hp1)
      (variance_canonicalChargingSeq_infinitePi K hp hp1)

end Papers.arxiv_2511_05947

end
