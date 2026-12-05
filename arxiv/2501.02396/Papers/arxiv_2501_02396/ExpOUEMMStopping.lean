module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Mikhail A. Sonin, "On the
   entropy minimal martingale measure in the exponential Ornstein-Uhlenbeck stochastic
   volatility model", arXiv:2501.02396, https://arxiv.org/abs/2501.02396. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02396.ExpOUContinuousMod
public import Papers.arxiv_2501_02396.ExpOUModel

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Stopped-Horizon Martingale Localization for Obligation B

This module implements the localization and dyadic Riemann-sum approximation steps of Obligation B
for Yuri Kabanov and Mikhail A. Sonin, *"On the entropy-minimal martingale measure in the
exponential Ornstein--Uhlenbeck stochastic volatility model"* (`arXiv:2501.02396v1`):

1. Passing to `nullCompletedFiltration ℱ P` and an everywhere-continuous log-price `L0` with
   `L0 0 = 0`, we stop `(V, L0)` at hitting times of `[n + 1, ∞)` (`expOUStopTime`) to keep
   `S0 * Y` bounded above and bounded away from `0` before the stopping time.
2. Using `Martingale.stoppedProcess_of_continuous`, bounded dyadic Riemann sums `R_{n,m}` have
   zero `Q`-expectation for every finite-entropy EMM `Q ∈ ℳ^e`, and converge in `L²(P)` with
   uniform exponential moments to `B^o_{u ∧ σ_n}`, yielding `𝔼^Q[B^o_{u ∧ σ_n}] = 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2501_02396

/-! ### 1. Dyadic Partitions, Clamping, Cauchy–Schwarz, and Martingale Sum Helpers -/

private noncomputable def dyadicGrid (u : ℝ≥0) (m j : ℕ) : ℝ≥0 :=
  ((j : ℝ≥0) * u) / ((2 ^ m : ℕ) : ℝ≥0)

private lemma dyadicGrid_zero (u : ℝ≥0) (m : ℕ) : dyadicGrid u m 0 = 0 := by
  simp [dyadicGrid]

private lemma dyadicGrid_self (u : ℝ≥0) (m : ℕ) : dyadicGrid u m (2 ^ m) = u := by
  have hm : ((2 ^ m : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero m two_ne_zero)
  simp only [dyadicGrid]; rw [mul_comm, mul_div_cancel_right₀ _ hm]

private lemma dyadicGrid_mono (u : ℝ≥0) (m : ℕ) : Monotone (dyadicGrid u m) := fun _ _ hij ↦
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le) zero_le

private lemma dyadicGrid_le_self (u : ℝ≥0) (m : ℕ) {j : ℕ} (hj : j ≤ 2 ^ m) :
    dyadicGrid u m j ≤ u := by
  conv_rhs => rw [← dyadicGrid_self u m]
  exact dyadicGrid_mono u m hj

private lemma existsUnique_dyadicGrid_Ioc {u : ℝ≥0} (m : ℕ) {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 u) :
    ∃ j < 2 ^ m, s ∈ Set.Ioc (dyadicGrid u m j) (dyadicGrid u m (j + 1)) ∧
      ∀ k < 2 ^ m, s ∈ Set.Ioc (dyadicGrid u m k) (dyadicGrid u m (k + 1)) → k = j := by
  have hex : ∃ j < 2 ^ m, s ∈ Set.Ioc (dyadicGrid u m j) (dyadicGrid u m (j + 1)) := by
    by_contra hnone; push Not at hnone
    have hlt (k : ℕ) (hk : k ≤ 2 ^ m) : dyadicGrid u m k < s := by
      induction k with
      | zero => rw [dyadicGrid_zero]; exact hs.1
      | succ r ih => exact lt_of_not_ge fun hge ↦ hnone r hk ⟨ih (Nat.le_of_succ_le hk), hge⟩
    exact not_lt_of_ge hs.2 (dyadicGrid_self u m ▸ hlt (2 ^ m) le_rfl)
  obtain ⟨j, hj, hsj⟩ := hex
  refine ⟨j, hj, hsj, fun k hk hsk ↦ ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge (hsk.2.trans (dyadicGrid_mono u m (Nat.succ_le_of_lt hlt))) hsj.1
  · exact not_lt_of_ge (hsj.2.trans (dyadicGrid_mono u m (Nat.succ_le_of_lt hgt))) hsk.1

private lemma tendsto_dyadicGrid_left {u s : ℝ≥0} {j : ℕ → ℕ}
    (hj : ∀ m, s ∈ Set.Ioc (dyadicGrid u m (j m)) (dyadicGrid u m (j m + 1))) :
    Tendsto (fun m ↦ dyadicGrid u m (j m)) atTop (𝓝 s) := by
  rw [← NNReal.tendsto_coe]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((tendsto_const_nhds (x := (u : ℝ))).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)))
  rw [Real.norm_eq_abs]
  have h1 : (dyadicGrid u m (j m) : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr (hj m).1.le
  have h2 : (s : ℝ) ≤ (dyadicGrid u m (j m + 1) : ℝ) := NNReal.coe_le_coe.mpr (hj m).2
  have hstep : (dyadicGrid u m (j m + 1) : ℝ) - (dyadicGrid u m (j m) : ℝ) =
      (u : ℝ) / (2 : ℝ) ^ m := by
    simp only [dyadicGrid, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
    push_cast; ring
  rw [abs_le]; constructor <;> linarith

private noncomputable def clampR (M x : ℝ) : ℝ :=
  max (-M) (min M x)

private lemma continuous_clampR (M : ℝ) : Continuous (clampR M) := by
  unfold clampR; fun_prop

private lemma abs_clampR_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clampR M x| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampR_eq_of_abs_le {M x : ℝ} (hx : |x| ≤ M) : clampR M x = x := by
  rw [abs_le] at hx; simp [clampR, min_eq_right hx.2, max_eq_right hx.1]

private lemma sq_setIntegral_Ioc_le {u : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf1 : IntegrableOn f (Set.Ioc 0 u) nnvolume)
    (hf2 : IntegrableOn (fun s ↦ f s ^ 2) (Set.Ioc 0 u) nnvolume) :
    (∫ s in Set.Ioc 0 u, f s ∂nnvolume) ^ 2 ≤
      (u : ℝ) * ∫ s in Set.Ioc 0 u, f s ^ 2 ∂nnvolume := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hu_pos : (0 : ℝ) < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
  let c : ℝ := ∫ s in Set.Ioc 0 u, f s ∂nnvolume
  have hint_const : IntegrableOn (fun _ : ℝ≥0 ↦ c ^ 2) (Set.Ioc 0 u) nnvolume :=
    integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
  have hint_expand : IntegrableOn
      (fun s : ℝ≥0 ↦ (u : ℝ) ^ 2 * f s ^ 2 - 2 * (u : ℝ) * c * f s + c ^ 2)
      (Set.Ioc 0 u) nnvolume :=
    ((hf2.const_mul ((u : ℝ) ^ 2)).sub (hf1.const_mul (2 * (u : ℝ) * c))).add hint_const
  have hnonneg : 0 ≤ ∫ s in Set.Ioc 0 u,
      ((u : ℝ) ^ 2 * f s ^ 2 - 2 * (u : ℝ) * c * f s + c ^ 2) ∂nnvolume :=
    setIntegral_nonneg measurableSet_Ioc fun s _ ↦ by
      have hsq : 0 ≤ ((u : ℝ) * f s - c) ^ 2 := sq_nonneg _
      linarith
  have heval : ∫ s in Set.Ioc 0 u,
      ((u : ℝ) ^ 2 * f s ^ 2 - 2 * (u : ℝ) * c * f s + c ^ 2) ∂nnvolume =
      (u : ℝ) ^ 2 * (∫ s in Set.Ioc 0 u, f s ^ 2 ∂nnvolume) -
        2 * (u : ℝ) * c ^ 2 + c ^ 2 * (u : ℝ) := by
    have hsub : IntegrableOn (fun s : ℝ≥0 ↦ (u : ℝ) ^ 2 * f s ^ 2 - 2 * (u : ℝ) * c * f s)
        (Set.Ioc 0 u) nnvolume :=
      (hf2.const_mul _).sub (hf1.const_mul _)
    rw [integral_add (f := fun s ↦ (u : ℝ) ^ 2 * f s ^ 2 - 2 * (u : ℝ) * c * f s)
        (g := fun _ ↦ c ^ 2) hsub hint_const,
      integral_sub (f := fun s ↦ (u : ℝ) ^ 2 * f s ^ 2) (g := fun s ↦ 2 * (u : ℝ) * c * f s)
        (hf2.const_mul _) (hf1.const_mul _),
      integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul,
      Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, mul_comm (u : ℝ)]
    change (u : ℝ) ^ 2 * _ - 2 * (u : ℝ) * c * c + c ^ 2 * (u : ℝ) = _
    ring
  rw [heval] at hnonneg
  nlinarith

private lemma itoIntegral_finset_sum_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    {ι : Type*} (s : Finset ι) (H : ι → ℝ≥0 → Ω → ℝ)
    (hH : ∀ i ∈ s, BrownianIntegrable 𝒢 P (H i)) :
    hB.itoIntegral (∑ i ∈ s, H i) ≡ᵐ[P] ∑ i ∈ s, hB.itoIntegral (H i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB.itoIntegral_zero_indist hc
  | insert a s ha ih =>
    have hH_a : BrownianIntegrable 𝒢 P (H a) := hH a (Finset.mem_insert_self a s)
    have hH_s : ∀ i ∈ s, BrownianIntegrable 𝒢 P (H i) := fun i hi ↦
      hH i (Finset.mem_insert_of_mem hi)
    have hsum_bi : BrownianIntegrable 𝒢 P (∑ i ∈ s, H i) := by
      refine Finset.sum_induction (p := BrownianIntegrable 𝒢 P) H (fun _ _ ha hb ↦ ha.add hb)
        ⟨stronglyMeasurable_const, fun _ ↦ MemLp.zero⟩ hH_s
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (hB.itoIntegral_add_indist hc hH_a hsum_bi).trans ?_
    filter_upwards [ih hH_s] with ω hω t
    simp only [Pi.add_apply, hω t]

private lemma martingale_integral_mul_sub_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {Q : Measure Ω} [IsFiniteMeasure Q]
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝒢 Q)
    {s r : ℝ≥0} (hsr : s ≤ r) {φ : Ω → ℝ} (hφ : StronglyMeasurable[𝒢 s] φ)
    {C : ℝ} (hφb : ∀ ω, |φ ω| ≤ C) :
    Integrable (fun ω ↦ φ ω * (M r ω - M s ω)) Q ∧
      ∫ ω, φ ω * (M r ω - M s ω) ∂Q = 0 := by
  have hint_diff : Integrable (M r - M s) Q := (hM.integrable r).sub (hM.integrable s)
  have hφ_m : AEStronglyMeasurable φ Q := (hφ.mono (𝒢.le s)).aestronglyMeasurable
  have hint_prod : Integrable (fun ω ↦ φ ω * (M r ω - M s ω)) Q :=
    hint_diff.bdd_mul hφ_m (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hφb ω)
  refine ⟨hint_prod, ?_⟩
  have hD0 : Q[M r - M s | 𝒢 s] =ᵐ[Q] 0 := by
    filter_upwards [MeasureTheory.condExp_sub (m := 𝒢 s) (hM.integrable r) (hM.integrable s),
      hM.condExp_ae_eq hsr] with ω h1 h2
    rw [condExp_of_stronglyMeasurable (𝒢.le s) (hM.stronglyAdapted s) (hM.integrable s)] at h1
    simp only [Pi.sub_apply, Pi.zero_apply] at h1 ⊢
    linarith
  have hce0 : Q[fun ω ↦ φ ω * (M r ω - M s ω) | 𝒢 s] =ᵐ[Q] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := 𝒢 s) hφ
      hint_prod hint_diff, hD0] with ω hp hz
    change Q[φ * fun ω ↦ M r ω - M s ω | 𝒢 s] ω = (0 : Ω → ℝ) ω
    rw [hp, Pi.mul_apply]
    change φ ω * Q[M r - M s | 𝒢 s] ω = (0 : Ω → ℝ) ω
    rw [hz, Pi.zero_apply, mul_zero]
  calc ∫ ω, φ ω * (M r ω - M s ω) ∂Q
      = ∫ ω, Q[fun ω ↦ φ ω * (M r ω - M s ω) | 𝒢 s] ω ∂Q :=
        (integral_condExp (𝒢.le s)).symm
    _ = ∫ _ : Ω, (0 : ℝ) ∂Q := integral_congr_ae hce0
    _ = 0 := integral_zero Ω ℝ

/-! ### 2. Hitting-Time Bounds and Stopped-Horizon Zero Expectation -/

/-- Bounds and finite-horizon exhaustion for hitting times of `[n + 1, ∞)` by a continuous process
vanishing at `0`. -/
theorem expOU_hitting_bounds {Ω : Type*} (Z_bd : ℝ≥0 → Ω → ℝ)
    (hcZ : ∀ ω, Continuous (fun t ↦ Z_bd t ω)) (hZ0 : ∀ ω, Z_bd 0 ω = 0) :
    let τ (n : ℕ) (ω : Ω) : WithTop ℝ≥0 := hittingAfter Z_bd (Set.Ici ((n : ℝ) + 1)) 0 ω
    (∀ {n : ℕ} {s : ℝ≥0} {ω : Ω}, (s : WithTop ℝ≥0) ≤ τ n ω → Z_bd s ω ≤ (n : ℝ) + 1) ∧
    (∀ (T : ℝ≥0) (ω : Ω), ∃ N : ℕ, ∀ n ≥ N, (T : WithTop ℝ≥0) < τ n ω) := by
  intro τ
  refine ⟨fun {n s ω} hs ↦ ?_, fun T ω ↦ ?_⟩
  · by_contra hgt
    push Not at hgt
    have h0_lt : Z_bd 0 ω < (n : ℝ) + 1 := by rw [hZ0]; positivity
    have hcont_r : Continuous (fun x : ℝ ↦ Z_bd x.toNNReal ω) :=
      (hcZ ω).comp continuous_real_toNNReal
    have him := intermediate_value_Icc s.coe_nonneg hcont_r.continuousOn
    have hmem : ((n : ℝ) + 1) ∈ Set.Icc (Z_bd (0 : ℝ).toNNReal ω) (Z_bd (s : ℝ).toNNReal ω) := by
      simp only [Real.toNNReal_zero, Real.toNNReal_coe]; exact ⟨h0_lt.le, hgt.le⟩
    obtain ⟨u, hu, hu_eq⟩ := him hmem
    let u₀ : ℝ≥0 := u.toNNReal
    have hu₀_coe : (u₀ : ℝ) = u := Real.coe_toNNReal u hu.1
    have hu₀_eq : Z_bd u₀ ω = (n : ℝ) + 1 := hu_eq
    have hu₀_lt : u₀ < s := by
      refine lt_of_le_of_ne (NNReal.coe_le_coe.mp (hu₀_coe ▸ hu.2)) ?_
      intro heq; rw [heq] at hu₀_eq; linarith
    have hhit : τ n ω ≤ (u₀ : WithTop ℝ≥0) :=
      hittingAfter_le_of_mem zero_le (show Z_bd u₀ ω ∈ Set.Ici ((n : ℝ) + 1) from hu₀_eq.ge)
    exact hs.not_gt (hhit.trans_lt (WithTop.coe_lt_coe.mpr hu₀_lt))
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      (hcZ ω).continuousOn
    obtain ⟨N, hN⟩ := exists_nat_gt C
    refine ⟨N, fun n hn ↦ ?_⟩
    by_contra hle
    push Not at hle
    obtain ⟨t, ht, ht_ge⟩ := (isClosed_Ici.hittingAfter_le_iff (hcZ ω)).mp hle
    have hbt : Z_bd t ω ≤ C := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC t ht)
    have hn_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith [mem_Ici.mp ht_ge]

/-- The truncated hitting time `σ_n = τ_n ∧ T` for `max |V - v| |L0|` reaching `n + 1`, coerced
to `ℝ≥0`. -/
noncomputable def expOUStopTime {Ω : Type*} (p : ExpOUParams) (W L0 : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  let Z : ℝ≥0 → Ω → ℝ := fun t ω' ↦ max |expOUVolatilityLog p W t ω' - p.v| |L0 t ω'|
  let σn : WithTop ℝ≥0 := min (hittingAfter Z (Set.Ici ((n : ℝ) + 1)) 0 ω) (T : WithTop ℝ≥0)
  σn.untop (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _))

theorem expOUStopTime_coe {Ω : Type*} (p : ExpOUParams) (W L0 : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    ((expOUStopTime p W L0 T n ω : ℝ≥0) : WithTop ℝ≥0) =
      min (hittingAfter (fun t ω' ↦ max |expOUVolatilityLog p W t ω' - p.v| |L0 t ω'|)
        (Set.Ici ((n : ℝ) + 1)) 0 ω) (T : WithTop ℝ≥0) :=
  WithTop.coe_untop _ _

theorem expOUStopTime_le {Ω : Type*} (p : ExpOUParams) (W L0 : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    expOUStopTime p W L0 T n ω ≤ T := by
  rw [← WithTop.coe_le_coe, expOUStopTime_coe]; exact min_le_right _ _

/-- For every `n : ℕ` and `u ≤ T`, `B^o_{u ∧ expOUStopTime p W L0 T n}` is `Q`-integrable with
`Q`-expectation `0`. -/
theorem expOU_stopped_girsanovBrownian_zero_expectation {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (p : ExpOUParams) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB_all : ∀ ω, Continuous (fun t ↦ B t ω))
    (hW_adp : StronglyAdapted ℱ W) (hcW_all : ∀ ω, Continuous (fun t ↦ W t ω))
    (T : ℝ≥0) (Q : Measure Ω)
    (hQ : IsEquivMartingaleMeasure ℱ P T {expOUAssetPrice p s₀ hB W} Q)
    (hkl : InformationTheory.klDiv Q P ≠ ⊤)
    (L0 : ℝ≥0 → Ω → ℝ)
    (hL0_adp : StronglyAdapted (nullCompletedFiltration ℱ P) L0)
    (hL0_cont : ∀ ω, Continuous (fun t ↦ L0 t ω))
    (hL0_0 : ∀ ω, L0 0 ω = 0)
    (hL0_ae : L0 ≡ᵐ[P] fun t ω ↦
      (∫ s in Set.Ioc 0 t,
        ((p.μ + p.κ * (s : ℝ)) * Real.exp (expOUVolatilityLog p W s ω) -
          (1 / 2 : ℝ) * (expOUStochasticVol p W s ω) ^ 2) ∂nnvolume) +
      hB.localItoIntegral (expOUStochasticVol p W) t ω) :
    ∀ (n : ℕ) (u : ℝ≥0), u ≤ T →
      Integrable (fun ω ↦ B (min u (expOUStopTime p W L0 T n ω)) ω +
        ∫ s in Set.Ioc 0 (min u (expOUStopTime p W L0 T n ω)),
          expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) Q ∧
      ∫ ω, (B (min u (expOUStopTime p W L0 T n ω)) ω +
        ∫ s in Set.Ioc 0 (min u (expOUStopTime p W L0 T n ω)),
          expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) ∂Q = 0 := by
  intro n u huT
  have hP_prob : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hQ_prob : IsProbabilityMeasure Q := hQ.1.1
  have hQP : Q ≪ P := hQ.1.2.1
  let 𝒢 := nullCompletedFiltration ℱ P
  let hBG : IsFilteredPreBrownianReal 𝒢 B P := isFilteredPreBrownianReal_nullCompletedFiltration hB
  have hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) := .of_forall hcB_all
  let V : ℝ≥0 → Ω → ℝ := expOUVolatilityLog p W
  let Y : ℝ≥0 → Ω → ℝ := expOUStochasticVol p W
  let S : ℝ≥0 → Ω → ℝ := expOUAssetPrice p s₀ hB W
  let μL : ℝ≥0 → Ω → ℝ := fun s ω ↦
    (p.μ + p.κ * (s : ℝ)) * Real.exp (V s ω) - (1 / 2 : ℝ) * (Y s ω) ^ 2
  have hV_adpF : StronglyAdapted ℱ V := stronglyAdapted_expOUVolatilityLog p hW_adp hcW_all
  have hV_adp : StronglyAdapted 𝒢 V := fun t ↦ (hV_adpF t).mono (le_nullCompletedFiltration ℱ P t)
  have hV_cont : ∀ ω, Continuous (fun t ↦ V t ω) :=
    fun ω ↦ continuous_expOUVolatilityLog p (hcW_all ω)
  have hV_pred : IsStronglyPredictable 𝒢 V :=
    hV_adp.isStronglyPredictable_of_continuous hV_cont
  have hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω) :=
    fun ω ↦ continuous_expOUStochasticVol p (hcW_all ω)
  have hY_predF : IsStronglyPredictable ℱ Y :=
    (Real.continuous_exp.comp_stronglyMeasurable
      (isStronglyPredictable_expOUVolatilityLog p hW_adp hcW_all)).const_mul p.σ
  have hY_pred : IsStronglyPredictable 𝒢 Y :=
    hY_predF.mono (predictable_le_nullCompletedFiltration ℱ P)
  have hY_locF : LocallyBrownianIntegrable ℱ P Y :=
    locallyBrownianIntegrable_of_stronglyPredictable_continuous hY_predF hY_cont
  have hY_loc : LocallyBrownianIntegrable 𝒢 P Y :=
    locallyBrownianIntegrable_of_stronglyPredictable_continuous hY_pred hY_cont
  have hL0_pred : IsStronglyPredictable 𝒢 L0 := hL0_adp.isStronglyPredictable_of_continuous hL0_cont
  have hμL_pred : IsStronglyPredictable 𝒢 μL := by
    have hcoeff : IsStronglyPredictable 𝒢 (fun (s : ℝ≥0) (_ : Ω) ↦ p.μ + p.κ * (s : ℝ)) :=
      (brownianIntegrable_det_continuous (ℱ := 𝒢) (P := P)
        (continuous_const.add (continuous_const.mul continuous_id'))).isStronglyPredictable
    have hexp_pred : IsStronglyPredictable 𝒢 (fun s ω ↦ Real.exp (V s ω)) :=
      Real.continuous_exp.comp_stronglyMeasurable hV_pred
    exact (hcoeff.mul hexp_pred).sub
      ((hY_pred.pow 2).const_mul (1 / 2 : ℝ))
  have hμL_cont (ω : Ω) : Continuous (fun s : ℝ≥0 ↦ μL s ω) :=
    ((continuous_const.add (continuous_const.mul NNReal.continuous_coe)).mul
      (Real.continuous_exp.comp (hV_cont ω))).sub
      (continuous_const.mul ((hY_cont ω).pow 2))
  have hL0_ito : IsItoProcess 𝒢 B P L0 μL Y := by
    refine ⟨hBG, hcB, hL0_pred, .of_forall hL0_cont, hμL_pred,
      .of_forall fun ω R ↦ integrableOn_nnvolume_of_continuous (hμL_cont ω) R, hY_loc, ?_⟩
    filter_upwards [hL0_ae, localItoIntegral_nullCompletedFiltration_indist hB hcB hY_locF]
      with ω hLω hlocω t
    rw [hL0_0, zero_add, hLω t, hlocω t]
  let S0 : ℝ≥0 → Ω → ℝ := fun t ω ↦ s₀ * Real.exp (L0 t ω)
  have hS0_cont (ω : Ω) : Continuous (fun t ↦ S0 t ω) :=
    continuous_const.mul (Real.continuous_exp.comp (hL0_cont ω))
  have hS0_adp : StronglyAdapted 𝒢 S0 := fun t ↦
    (Real.continuous_exp.comp_stronglyMeasurable (hL0_adp t)).const_mul s₀
  have hS0_ae_S : S0 ≡ᵐ[P] S := by
    filter_upwards [hL0_ae] with ω hω t
    simp only [S0, S, expOUAssetPrice_apply, expOUStochasticVol_def] at hω ⊢
    rw [hω t]
  have hS0_ito : IsItoProcess 𝒢 B P S0
      (fun t ω ↦ (S0 t ω * Y t ω) * expOUMarketPriceOfRisk p (t : ℝ))
      (fun t ω ↦ S0 t ω * Y t ω) := by
    have hcomp := hL0_ito.comp_contDiff (contDiff_const_mul_exp s₀)
    have hdrift_eq : (fun t ω ↦
        deriv (fun x : ℝ ↦ s₀ * Real.exp x) (L0 t ω) * μL t ω +
        (1 / 2) * deriv (deriv (fun x : ℝ ↦ s₀ * Real.exp x)) (L0 t ω) * (Y t ω) ^ 2) =
        fun t ω ↦ (S0 t ω * Y t ω) * expOUMarketPriceOfRisk p (t : ℝ) := by
      ext t ω; rw [deriv2_const_mul_exp, deriv_const_mul_exp]
      dsimp only [S0, μL, Y, expOUMarketPriceOfRisk_apply, expOUStochasticVol_apply]
      have hσ := p.sigma_ne_zero; field_simp; ring
    have hdiff_eq : (fun t ω ↦
        deriv (fun x : ℝ ↦ s₀ * Real.exp x) (L0 t ω) * Y t ω) =
        fun t ω ↦ S0 t ω * Y t ω := by
      ext t ω; rw [deriv_const_mul_exp]
    rwa [hdrift_eq, hdiff_eq] at hcomp
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ S0 (min t T) ω
  have hM_cont (ω : Ω) : Continuous (fun t ↦ M t ω) :=
    (hS0_cont ω).comp (continuous_id.min continuous_const)
  have hM_adp : StronglyAdapted 𝒢 M := fun t ↦
    (hS0_adp (min t T)).mono (𝒢.mono (min_le_left t T))
  have hS_mart_F : Martingale (fun t ω ↦ S (min t T) ω) ℱ Q :=
    hQ.1.2.2 S (Set.mem_singleton S)
  have hM_mart : Martingale M 𝒢 Q :=
    (martingale_nullCompletedFiltration hQP hS_mart_F).congr hM_adp fun t ↦
      (hQP.ae_eq (hS0_ae_S.ae_eq_eval (min t T))).symm
  let Z_bd : ℝ≥0 → Ω → ℝ := fun t ω ↦ max |V t ω - p.v| |L0 t ω|
  have hZ_cont (ω : Ω) : Continuous (fun t ↦ Z_bd t ω) :=
    ((hV_cont ω).sub continuous_const).abs.max (hL0_cont ω).abs
  have hZ_0 (ω : Ω) : Z_bd 0 ω = 0 := by
    simp [Z_bd, V, hL0_0 ω]
  have hZ_adp : Adapted 𝒢 Z_bd := fun t ↦
    (continuous_abs.measurable.comp
      ((hV_adp t).measurable.sub (@measurable_const ℝ Ω _ (𝒢 t) p.v))).max
      (continuous_abs.measurable.comp (hL0_adp t).measurable)
  let τ : Ω → WithTop ℝ≥0 := hittingAfter Z_bd (Set.Ici ((n : ℝ) + 1)) 0
  have hτ : IsStoppingTime 𝒢 τ :=
    Adapted.isStoppingTime_hittingAfter_of_isClosed hZ_adp hZ_cont isClosed_Ici 0
  let σ : Ω → WithTop ℝ≥0 := fun ω ↦ min (τ ω) (T : WithTop ℝ≥0)
  have hσ : IsStoppingTime 𝒢 σ := hτ.min (isStoppingTime_const 𝒢 T)
  have hσ_eq (ω : Ω) : σ ω = (expOUStopTime p W L0 T n ω : WithTop ℝ≥0) :=
    (expOUStopTime_coe p W L0 T n ω).symm
  have hZ_bd_le {s : ℝ≥0} {ω : Ω} (hs : (s : WithTop ℝ≥0) ≤ σ ω) :
      Z_bd s ω ≤ (n : ℝ) + 1 :=
    (expOU_hitting_bounds Z_bd hZ_cont hZ_0).1 (hs.trans (min_le_left _ _))
  let An : ℝ := s₀ * Real.exp (-((n : ℝ) + 1)) * (p.σ * Real.exp (-(|p.v| + (n : ℝ) + 1)))
  let Cn : ℝ := s₀ * Real.exp ((n : ℝ) + 1) * (p.σ * Real.exp (|p.v| + (n : ℝ) + 1))
  let Bn : ℝ := An⁻¹
  have hAn_pos : 0 < An := mul_pos (mul_pos hs₀ (Real.exp_pos _)) (mul_pos p.hσ (Real.exp_pos _))
  have hCn_pos : 0 < Cn := mul_pos (mul_pos hs₀ (Real.exp_pos _)) (mul_pos p.hσ (Real.exp_pos _))
  have hBn_pos : 0 < Bn := inv_pos.mpr hAn_pos
  have hSY_bounds {s : ℝ≥0} {ω : Ω} (hs : (s : WithTop ℝ≥0) ≤ σ ω) :
      An ≤ S0 s ω * Y s ω ∧ S0 s ω * Y s ω ≤ Cn := by
    have hbd := hZ_bd_le hs
    have hV_abs : |V s ω - p.v| ≤ (n : ℝ) + 1 := (le_max_left _ _).trans hbd
    have hL_abs : |L0 s ω| ≤ (n : ℝ) + 1 := (le_max_right _ _).trans hbd
    have hL_pair := abs_le.mp hL_abs
    have hV_le : |V s ω| ≤ |p.v| + (n : ℝ) + 1 := by
      have h1 := abs_sub_le (V s ω) p.v 0
      simp only [sub_zero] at h1
      linarith [abs_sub_comm p.v (V s ω)]
    have hV_pair := abs_le.mp hV_le
    have hS0_lo : s₀ * Real.exp (-((n : ℝ) + 1)) ≤ S0 s ω :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL_pair.1) hs₀.le
    have hS0_hi : S0 s ω ≤ s₀ * Real.exp ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL_pair.2) hs₀.le
    have hY_lo : p.σ * Real.exp (-(|p.v| + (n : ℝ) + 1)) ≤ Y s ω :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hV_pair.1])) p.hσ.le
    have hY_hi : Y s ω ≤ p.σ * Real.exp (|p.v| + (n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hV_pair.2])) p.hσ.le
    exact ⟨mul_le_mul hS0_lo hY_lo (mul_pos p.hσ (Real.exp_pos _)).le
        (mul_pos hs₀ (Real.exp_pos _)).le,
      mul_le_mul hS0_hi hY_hi (expOUStochasticVol_pos p W s ω).le
        (mul_pos hs₀ (Real.exp_pos _)).le⟩
  let Mn : ℝ≥0 → Ω → ℝ := stoppedProcess S0 σ
  have hMn_eq : Mn = stoppedProcess M τ := by
    ext t ω
    change stoppedProcess S0 σ t ω = stoppedProcess M τ t ω
    by_cases htτ : (t : WithTop ℝ≥0) ≤ τ ω
    · by_cases htT : t ≤ T
      · have htle : (t : WithTop ℝ≥0) ≤ σ ω := le_min htτ (WithTop.coe_le_coe.mpr htT)
        rw [stoppedProcess_eq_of_le htle, stoppedProcess_eq_of_le htτ]
        dsimp only [M]; rw [min_eq_left htT]
      · have hTt : T < t := lt_of_not_ge htT
        have hσT : σ ω = (T : WithTop ℝ≥0) :=
          min_eq_right ((WithTop.coe_le_coe.mpr hTt.le).trans htτ)
        rw [stoppedProcess_eq_of_ge (hσT ▸ WithTop.coe_le_coe.mpr hTt.le),
          stoppedProcess_eq_of_le htτ, hσT, WithTop.untopA, WithTop.untopD_coe]
        dsimp only [M]; rw [min_eq_right hTt.le]
    · have hτt : τ ω < (t : WithTop ℝ≥0) := lt_of_not_ge htτ
      have hτ_ne : τ ω ≠ ⊤ := hτt.ne_top
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hτ_ne
      have hr_lt : r < t := by rw [← hr, WithTop.coe_lt_coe] at hτt; exact hτt
      by_cases hrT : r ≤ T
      · have hσr : σ ω = (r : WithTop ℝ≥0) :=
          (min_eq_left (hr ▸ WithTop.coe_le_coe.mpr hrT)).trans hr.symm
        rw [stoppedProcess_eq_of_ge (hσr ▸ WithTop.coe_le_coe.mpr hr_lt.le),
          stoppedProcess_eq_of_ge (hr ▸ WithTop.coe_le_coe.mpr hr_lt.le),
          hσr, ← hr, WithTop.untopA, WithTop.untopD_coe]
        dsimp only [M]; rw [min_eq_left hrT]
      · have hTr : T < r := lt_of_not_ge hrT
        have hσT : σ ω = (T : WithTop ℝ≥0) :=
          min_eq_right (hr ▸ WithTop.coe_le_coe.mpr hTr.le)
        rw [stoppedProcess_eq_of_ge (hσT ▸ WithTop.coe_le_coe.mpr (hTr.trans hr_lt).le),
          stoppedProcess_eq_of_ge (hr ▸ WithTop.coe_le_coe.mpr hr_lt.le), hσT, ← hr]
        simp only [WithTop.untopA, WithTop.untopD_coe, M, min_eq_right hTr.le]
  have hMn_mart : Martingale Mn 𝒢 Q := by
    rw [hMn_eq]; exact hM_mart.stoppedProcess_of_continuous hM_cont hτ
  let μSn : ℝ≥0 → Ω → ℝ := fun s ω ↦
    if (s : WithTop ℝ≥0) ≤ σ ω then (S0 s ω * Y s ω) * expOUMarketPriceOfRisk p (s : ℝ) else 0
  let σSn : ℝ≥0 → Ω → ℝ := fun s ω ↦
    if (s : WithTop ℝ≥0) ≤ σ ω then S0 s ω * Y s ω else 0
  have hMn_ito : IsItoProcess 𝒢 B P Mn μSn σSn := hS0_ito.stoppedProcess hσ
  have hσSn_bdd (s : ℝ≥0) (ω : Ω) : |σSn s ω| ≤ Cn := by
    dsimp only [σSn]; split_ifs with hs
    · have hbd := hSY_bounds hs
      rw [abs_of_pos (lt_of_lt_of_le hAn_pos hbd.1)]; exact hbd.2
    · rw [abs_zero]; exact hCn_pos.le
  have hσSn_bi : BrownianIntegrable 𝒢 P σSn :=
    ⟨hMn_ito.locallyBrownianIntegrable_diff.isStronglyPredictable, fun _ ↦
      MemLp.of_bound
        (hMn_ito.locallyBrownianIntegrable_diff.isStronglyPredictable.mono
          𝒢.predictable_le_prod).aestronglyMeasurable Cn
        (.of_forall fun p ↦ by
          simpa [Real.norm_eq_abs, Function.uncurry] using hσSn_bdd p.1 p.2)⟩
  have hlam_cont : Continuous (expOUMarketPriceOfRisk p) :=
    (continuous_const.add (continuous_const.mul continuous_id')).div_const p.σ
  obtain ⟨Mlam₀, hMlam₀⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := u)).exists_bound_of_continuousOn
    (hlam_cont.comp NNReal.continuous_coe).continuousOn
  let Mlam : ℝ := max Mlam₀ 0
  have hMlam_nn : 0 ≤ Mlam := le_max_right _ _
  have hlam_bdd {s : ℝ≥0} (hs : s ≤ u) : |expOUMarketPriceOfRisk p (s : ℝ)| ≤ Mlam := by
    have h1 := hMlam₀ s ⟨zero_le, hs⟩
    rw [Function.comp_apply, Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  let t (m j : ℕ) : ℝ≥0 := dyadicGrid u m j
  let a (m j : ℕ) (ω : Ω) : ℝ := clampR Bn (1 / (S0 (t m j) ω * Y (t m j) ω))
  have ha_sm (m j : ℕ) : StronglyMeasurable[𝒢 (t m j)] (a m j) := by
    have hSY_m : Measurable[𝒢 (t m j)] (fun ω ↦ S0 (t m j) ω * Y (t m j) ω) :=
      (hS0_adp (t m j)).measurable.mul
        ((Real.measurable_exp.comp (hV_adp (t m j)).measurable).const_mul p.σ)
    exact ((continuous_clampR Bn).measurable.comp (measurable_const.div hSY_m)).stronglyMeasurable
  have ha_bdd (m j : ℕ) (ω : Ω) : |a m j ω| ≤ Bn := abs_clampR_le hBn_pos.le _
  let K_step (m j : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if s ∈ Set.Ioc (t m j) (t m (j + 1)) then a m j ω * σSn s ω else 0
  let K (m : ℕ) : ℝ≥0 → Ω → ℝ := ∑ j ∈ Finset.range (2 ^ m), K_step m j
  have hK_step_bi (m j : ℕ) : BrownianIntegrable 𝒢 P (K_step m j) :=
    brownianIntegrable_ite_Ioc_mul (ha_sm m j) (ha_bdd m j) hσSn_bi
  have hK_bi (m : ℕ) : BrownianIntegrable 𝒢 P (K m) :=
    Finset.sum_induction (p := BrownianIntegrable 𝒢 P) (K_step m)
      (fun _ _ ha hb ↦ ha.add hb) ⟨stronglyMeasurable_const, fun _ ↦ MemLp.zero⟩
      (fun j _ ↦ hK_step_bi m j)
  let K_lim : ℝ≥0 → Ω → ℝ := fun s ω ↦
    if s ∈ Set.Ioc 0 u then (if (s : WithTop ℝ≥0) ≤ σ ω then (1 : ℝ) else 0) else 0
  have h1_bi : BrownianIntegrable 𝒢 P (1 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have h1σ_bi : BrownianIntegrable 𝒢 P
      (fun (s : ℝ≥0) (ω : Ω) ↦ if (s : WithTop ℝ≥0) ≤ σ ω then (1 : ℝ) else 0) :=
    h1_bi.ite_le hσ
  have hK_lim_bi : BrownianIntegrable 𝒢 P K_lim := by
    have heq : K_lim = fun s ω ↦
        if s ∈ Set.Ioc 0 u then
          (fun _ ↦ (1 : ℝ)) ω * (if (s : WithTop ℝ≥0) ≤ σ ω then (1 : ℝ) else 0)
        else 0 := by ext s ω; simp [K_lim]
    rw [heq]
    exact brownianIntegrable_ite_Ioc_mul (stronglyMeasurable_const (b := (1 : ℝ)))
      (C := 1) (fun _ ↦ by norm_num) h1σ_bi
  let R (m : ℕ) (ω : Ω) : ℝ :=
    ∑ j ∈ Finset.range (2 ^ m), a m j ω * (Mn (t m (j + 1)) ω - Mn (t m j) ω)
  have hR_int_zero (m : ℕ) : Integrable (R m) Q ∧ ∫ ω, R m ω ∂Q = 0 := by
    have hterm (j : ℕ) :
        Integrable (fun ω ↦ a m j ω * (Mn (t m (j + 1)) ω - Mn (t m j) ω)) Q ∧
        ∫ ω, a m j ω * (Mn (t m (j + 1)) ω - Mn (t m j) ω) ∂Q = 0 :=
      martingale_integral_mul_sub_eq_zero hMn_mart (dyadicGrid_mono u m (Nat.le_succ j))
        (ha_sm m j) (ha_bdd m j)
    refine ⟨integrable_finsetSum _ fun j _ ↦ (hterm j).1, ?_⟩
    rw [integral_finsetSum _ fun j _ ↦ (hterm j).1]
    exact Finset.sum_eq_zero fun j _ ↦ (hterm j).2
  have hK_eval (m : ℕ) (s : ℝ≥0) (ω : Ω) :
      K m s ω = if hs : s ∈ Set.Ioc 0 u then
        let j := Classical.choose (existsUnique_dyadicGrid_Ioc m hs)
        a m j ω * σSn s ω else 0 := by
    simp only [K, Finset.sum_apply, K_step]
    split_ifs with hs
    · set j := Classical.choose (existsUnique_dyadicGrid_Ioc m hs)
      obtain ⟨hj_lt, hj_mem, hj_uniq⟩ := Classical.choose_spec (existsUnique_dyadicGrid_Ioc m hs)
      rw [Finset.sum_eq_single j
        (fun k hk hne ↦ ite_eq_right_iff.mpr fun hsk ↦
          absurd (hj_uniq k (Finset.mem_range.mp hk) hsk) hne)
        (fun hm' ↦ absurd (Finset.mem_range.mpr hj_lt) hm')]
      exact ite_eq_left hj_mem
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      refine ite_eq_right_iff.mpr fun hsj ↦ absurd ?_ hs
      exact ⟨(dyadicGrid_zero u m ▸ dyadicGrid_mono u m (Nat.zero_le j)).trans_lt hsj.1,
        hsj.2.trans (dyadicGrid_le_self u m (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))⟩
  have hK_bdd (m : ℕ) (s : ℝ≥0) (ω : Ω) : |K m s ω| ≤ Bn * Cn := by
    rw [hK_eval m s ω]; split_ifs with hs
    · rw [abs_mul]
      exact mul_le_mul (ha_bdd m _ ω) (hσSn_bdd s ω) (abs_nonneg _) hBn_pos.le
    · rw [abs_zero]; exact mul_nonneg hBn_pos.le hCn_pos.le
  have hK_diff_bdd (m : ℕ) (s : ℝ≥0) (ω : Ω) : |K m s ω - K_lim s ω| ≤ Bn * Cn + 1 := by
    have hK_lim_b : |K_lim s ω| ≤ 1 := by
      dsimp only [K_lim]; split_ifs <;> simp
    exact (abs_sub _ _).trans (add_le_add (hK_bdd m s ω) hK_lim_b)
  have hK_tendsto (s : ℝ≥0) (ω : Ω) : Tendsto (fun m ↦ K m s ω) atTop (𝓝 (K_lim s ω)) := by
    by_cases hs : s ∈ Set.Ioc 0 u
    · let j (m : ℕ) : ℕ := Classical.choose (existsUnique_dyadicGrid_Ioc m hs)
      have hj_mem (m : ℕ) : s ∈ Set.Ioc (t m (j m)) (t m (j m + 1)) :=
        (Classical.choose_spec (existsUnique_dyadicGrid_Ioc m hs)).2.1
      have hj_lim : Tendsto (fun m ↦ t m (j m)) atTop (𝓝 s) := tendsto_dyadicGrid_left hj_mem
      by_cases hσs : (s : WithTop ℝ≥0) ≤ σ ω
      · have hσ_lim : Tendsto (fun m ↦ a m (j m) ω * (S0 s ω * Y s ω)) atTop (𝓝 1) := by
          have ha_eq (m : ℕ) : a m (j m) ω = 1 / (S0 (t m (j m)) ω * Y (t m (j m)) ω) := by
            have htj_lt : (t m (j m) : WithTop ℝ≥0) ≤ σ ω :=
              (WithTop.coe_le_coe.mpr (hj_mem m).1.le).trans hσs
            have hsy := hSY_bounds htj_lt
            have hpos : 0 < S0 (t m (j m)) ω * Y (t m (j m)) ω := lt_of_lt_of_le hAn_pos hsy.1
            refine clampR_eq_of_abs_le ?_
            rw [abs_of_pos (one_div_pos.mpr hpos), one_div]
            exact inv_anti₀ hAn_pos hsy.1
          have hsy_cont : Continuous (fun r : ℝ≥0 ↦ S0 r ω * Y r ω) :=
            (hS0_cont ω).mul (hY_cont ω)
          have hsy_pos : S0 s ω * Y s ω ≠ 0 :=
            (lt_of_lt_of_le hAn_pos (hSY_bounds hσs).1).ne'
          have hlim_div : Tendsto (fun m ↦ (S0 s ω * Y s ω) /
              (S0 (t m (j m)) ω * Y (t m (j m)) ω)) atTop
              (𝓝 ((S0 s ω * Y s ω) / (S0 s ω * Y s ω))) :=
            tendsto_const_nhds.div (hsy_cont.continuousAt.tendsto.comp hj_lim) hsy_pos
          rw [div_self hsy_pos] at hlim_div
          refine hlim_div.congr fun m ↦ ?_
          rw [ha_eq m]; ring
        have hkl : K_lim s ω = 1 := by
          dsimp only [K_lim]; rw [ite_eq_left hs, ite_eq_left hσs]
        refine hkl ▸ hσ_lim.congr fun m ↦ ?_
        rw [hK_eval m s ω, dite_eq_left hs]
        dsimp only [σSn]; rw [ite_eq_left hσs]
      · have hkl : K_lim s ω = 0 := by
          dsimp only [K_lim]; rw [ite_eq_left hs, ite_eq_right hσs]
        refine hkl ▸ tendsto_const_nhds.congr fun m ↦ ?_
        rw [hK_eval m s ω, dite_eq_left hs]
        dsimp only [σSn]; rw [ite_eq_right hσs, mul_zero]
    · have hkl : K_lim s ω = 0 := by dsimp only [K_lim]; rw [ite_eq_right hs]
      refine hkl ▸ tendsto_const_nhds.congr fun m ↦ ?_
      rw [hK_eval m s ω, dite_eq_right hs]
  have hR_ae_eq (m : ℕ) : R m =ᵐ[P] fun ω ↦
      (∫ s in Set.Ioc 0 u, K m s ω * expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) +
        hBG.itoIntegral (K m) u ω := by
    have hito_step (j : ℕ) (hj : j < 2 ^ m) :
        hBG.itoIntegral (K_step m j) u =ᵐ[P] fun ω ↦
          a m j ω * (hBG.itoIntegral σSn (t m (j + 1)) ω - hBG.itoIntegral σSn (t m j) ω) := by
      have h1 := itoIntegral_mul_stronglyMeasurable_Ioc_ae_eq hBG hcB
        (dyadicGrid_mono u m (Nat.le_succ j)) (ha_sm m j) (ha_bdd m j) hσSn_bi u
      refine h1.mono fun ω hω ↦ ?_
      rw [hω, min_eq_right (dyadicGrid_le_self u m (Nat.succ_le_of_lt hj)),
        min_eq_right (dyadicGrid_le_self u m hj.le)]
    have hito_sum : hBG.itoIntegral (K m) u =ᵐ[P] fun ω ↦
        ∑ j ∈ Finset.range (2 ^ m), a m j ω *
          (hBG.itoIntegral σSn (t m (j + 1)) ω - hBG.itoIntegral σSn (t m j) ω) := by
      have hall : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range (2 ^ m), hBG.itoIntegral (K_step m j) u ω =
          a m j ω * (hBG.itoIntegral σSn (t m (j + 1)) ω - hBG.itoIntegral σSn (t m j) ω) :=
        (ae_ball_iff (Finset.countable_toSet (Finset.range (2 ^ m)))).mpr
          fun j hj ↦ hito_step j (Finset.mem_range.mp hj)
      filter_upwards [(itoIntegral_finset_sum_indist hBG hcB (Finset.range (2 ^ m))
          (K_step m) (fun j _ ↦ hK_step_bi m j)).ae_eq_eval u, hall] with ω hsum hterms
      rw [hsum, Finset.sum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j hj ↦ hterms j hj
    have hdrift_sum (ω : Ω) :
        (∫ s in Set.Ioc 0 u, K m s ω * expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) =
        ∑ j ∈ Finset.range (2 ^ m), a m j ω *
          ∫ s in Set.Ioc (t m j) (t m (j + 1)), μSn s ω ∂nnvolume := by
      have hμ_meas : Measurable (fun s : ℝ≥0 ↦ μSn s ω) :=
        ((hMn_ito.stronglyPredictable_drift.mono 𝒢.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const))
      have hμ_int : IntegrableOn (fun s : ℝ≥0 ↦ μSn s ω) (Set.Ioc 0 u) nnvolume := by
        refine (integrableOn_const (C := Cn * Mlam)
          (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).mono'
          hμ_meas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
        have hμ_eq : μSn s ω = σSn s ω * expOUMarketPriceOfRisk p (s : ℝ) := by
          dsimp only [μSn, σSn]; split_ifs <;> simp
        rw [hμ_eq, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hσSn_bdd s ω) (hlam_bdd hs.2) (abs_nonneg _) hCn_pos.le
      have hfun_eq : (fun s : ℝ≥0 ↦ K m s ω * expOUMarketPriceOfRisk p (s : ℝ)) =
          fun s : ℝ≥0 ↦ ∑ j ∈ Finset.range (2 ^ m),
            (Set.Ioc (t m j) (t m (j + 1))).indicator (fun r ↦ a m j ω * μSn r ω) s := by
        ext s
        simp only [K, Finset.sum_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [K_step, μSn, σSn]
        by_cases hs : s ∈ Set.Ioc (t m j) (t m (j + 1))
        · rw [Set.indicator_of_mem hs, ite_eq_left hs]
          split_ifs <;> ring
        · rw [Set.indicator_of_notMem hs, ite_eq_right hs, zero_mul]
      have hint_ind (j : ℕ) (_ : j ∈ Finset.range (2 ^ m)) :
          IntegrableOn ((Set.Ioc (t m j) (t m (j + 1))).indicator (fun r ↦ a m j ω * μSn r ω))
            (Set.Ioc 0 u) nnvolume :=
        (hμ_int.const_mul (a m j ω)).indicator measurableSet_Ioc
      rw [hfun_eq, integral_finsetSum _ hint_ind]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hsub : Set.Ioc (t m j) (t m (j + 1)) ⊆ Set.Ioc 0 u := Set.Ioc_subset_Ioc
        (dyadicGrid_zero u m ▸ dyadicGrid_mono u m (Nat.zero_le j))
        (dyadicGrid_le_self u m (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub,
        integral_const_mul]
    filter_upwards [hMn_ito.eq_indist, hBG.localItoIntegral_eq_itoIntegral_indist hcB hσSn_bi,
      hito_sum, hMn_ito.ae_integrableOn_drift] with ω hMn_ω hloc_ω hito_ω hdrift_ω
    rw [hito_ω, hdrift_sum ω, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0j : 0 ≤ t m j := zero_le
    have hjj : t m j ≤ t m (j + 1) := dyadicGrid_mono u m (Nat.le_succ j)
    have hdiff_M : Mn (t m (j + 1)) ω - Mn (t m j) ω =
        (∫ s in Set.Ioc (t m j) (t m (j + 1)), μSn s ω ∂nnvolume) +
          (hBG.itoIntegral σSn (t m (j + 1)) ω - hBG.itoIntegral σSn (t m j) ω) := by
      have h1 := hMn_ω (t m (j + 1))
      have h0 := hMn_ω (t m j)
      rw [hloc_ω (t m (j + 1))] at h1
      rw [hloc_ω (t m j)] at h0
      have hint_part : (∫ s in Set.Ioc 0 (t m (j + 1)), μSn s ω ∂nnvolume) =
          (∫ s in Set.Ioc 0 (t m j), μSn s ω ∂nnvolume) +
            ∫ s in Set.Ioc (t m j) (t m (j + 1)), μSn s ω ∂nnvolume := by
        rw [← Set.Ioc_union_Ioc_eq_Ioc h0j hjj]
        exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((hdrift_ω (t m (j + 1))).mono_set (Set.Ioc_subset_Ioc_right hjj))
          ((hdrift_ω (t m (j + 1))).mono_set (Set.Ioc_subset_Ioc_left h0j))
      linarith
    rw [hdiff_M, mul_add]
  let B0_stop (ω : Ω) : ℝ :=
    B (min u (expOUStopTime p W L0 T n ω)) ω +
      ∫ s in Set.Ioc 0 (min u (expOUStopTime p W L0 T n ω)),
        expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume
  let X_n (ω : Ω) : ℝ :=
    (∫ s in Set.Ioc 0 u, K_lim s ω * expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) +
      hBG.itoIntegral K_lim u ω
  have hXn_ae : X_n =ᵐ[P] B0_stop := by
    have hito_lim : hBG.itoIntegral K_lim u =ᵐ[P] fun ω ↦
        B (min u (expOUStopTime p W L0 T n ω)) ω := by
      have hK_eq : K_lim = fun s ω ↦ if s ∈ Set.Ioc 0 u then
          (fun _ ↦ (1 : ℝ)) ω * (if (s : WithTop ℝ≥0) ≤ σ ω then (1 : ℝ) else 0) else 0 := by
        ext s ω; simp [K_lim]
      have h1 := itoIntegral_mul_stronglyMeasurable_Ioc_ae_eq hBG hcB (zero_le : (0 : ℝ≥0) ≤ u)
        (stronglyMeasurable_const (b := (1 : ℝ))) (C := 1) (fun _ ↦ by norm_num) h1σ_bi u
      rw [← hK_eq] at h1
      filter_upwards [h1, hBG.itoIntegral_zero_ae_eq hcB h1σ_bi,
        (hBG.stoppedProcess_itoIntegral_indist hcB h1_bi hσ).ae_eq_eval u,
        hBG.itoIntegral_one_indist hcB] with ω hω1 hω0 hstop hone
      dsimp only [Pi.one_apply] at hstop
      rw [hω1, min_self, min_eq_right zero_le, show hBG.itoIntegral _ 0 ω = 0 from hω0,
        sub_zero, one_mul, ← hstop]
      have hs_n : σ ω = (expOUStopTime p W L0 T n ω : WithTop ℝ≥0) := hσ_eq ω
      by_cases hu : u ≤ expOUStopTime p W L0 T n ω
      · rw [stoppedProcess_eq_of_le (hs_n ▸ WithTop.coe_le_coe.mpr hu), min_eq_left hu, hone u]
      · have hlt : expOUStopTime p W L0 T n ω < u := lt_of_not_ge hu
        rw [stoppedProcess_eq_of_ge (hs_n ▸ WithTop.coe_le_coe.mpr hlt.le), hs_n,
          WithTop.untopA, WithTop.untopD_coe, min_eq_right hlt.le, hone _]
    have hdrift_lim (ω : Ω) :
        (∫ s in Set.Ioc 0 u, K_lim s ω * expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) =
        ∫ s in Set.Ioc 0 (min u (expOUStopTime p W L0 T n ω)),
          expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume := by
      have hsub : Set.Ioc 0 (min u (expOUStopTime p W L0 T n ω)) ⊆ Set.Ioc 0 u :=
        Set.Ioc_subset_Ioc_right (min_le_left _ _)
      have hfun : (fun s : ℝ≥0 ↦ K_lim s ω * expOUMarketPriceOfRisk p (s : ℝ)) =
          (Set.Ioc 0 (min u (expOUStopTime p W L0 T n ω))).indicator
            (fun s ↦ expOUMarketPriceOfRisk p (s : ℝ)) := by
        ext s; dsimp only [K_lim]; rw [Set.indicator_apply]
        by_cases h0 : 0 < s
        · by_cases hsu : s ≤ u
          · have hσ_iff : (s : WithTop ℝ≥0) ≤ σ ω ↔ s ≤ expOUStopTime p W L0 T n ω := by
              rw [hσ_eq ω, WithTop.coe_le_coe]
            by_cases hsn : s ≤ expOUStopTime p W L0 T n ω
            · rw [ite_eq_left ⟨h0, hsu⟩, ite_eq_left (hσ_iff.mpr hsn),
                ite_eq_left ⟨h0, le_min hsu hsn⟩, one_mul]
            · rw [ite_eq_left ⟨h0, hsu⟩, ite_eq_right (mt hσ_iff.mp hsn),
                ite_eq_right (fun h ↦ hsn (le_min_iff.mp h.2).2), zero_mul]
          · rw [ite_eq_right (fun h ↦ hsu h.2),
              ite_eq_right (fun h ↦ hsu (le_min_iff.mp h.2).1), zero_mul]
        · rw [ite_eq_right (fun h ↦ h0 h.1), ite_eq_right (fun h ↦ h0 h.1), zero_mul]
      rw [hfun, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub]
    filter_upwards [hito_lim] with ω hω
    dsimp only [X_n, B0_stop]; rw [hω, hdrift_lim ω]; ring
  have hK_lim_prod_int : Integrable (fun q : ℝ≥0 × Ω ↦
      K_lim q.1 q.2 * expOUMarketPriceOfRisk p (q.1 : ℝ))
      ((nnvolume.restrict (Set.Ioc 0 u)).prod P) := by
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 u)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    refine Integrable.of_bound ?_ (1 * Mlam) ?_
    · have hlam_p : IsStronglyPredictable 𝒢
          (fun (s : ℝ≥0) (_ : Ω) ↦ expOUMarketPriceOfRisk p (s : ℝ)) :=
        (brownianIntegrable_det_continuous (ℱ := 𝒢) (P := P) hlam_cont).isStronglyPredictable
      exact ((hK_lim_bi.isStronglyPredictable.mul hlam_p).mono
        𝒢.predictable_le_prod).aestronglyMeasurable
    · rw [← Measure.restrict_univ (μ := P), Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with ⟨s, ω⟩ hs
      rw [Real.norm_eq_abs, abs_mul]
      have hK1 : |K_lim s ω| ≤ 1 := by dsimp only [K_lim]; split_ifs <;> simp
      exact mul_le_mul hK1 (hlam_bdd hs.1.2) (abs_nonneg _) zero_le_one
  have hB0_aem_P : AEStronglyMeasurable B0_stop P := by
    have hXn_aem : AEStronglyMeasurable X_n P :=
      hK_lim_prod_int.integral_prod_right.aestronglyMeasurable.add
        (hBG.memLp_itoIntegral hcB hK_lim_bi u).aestronglyMeasurable
    exact hXn_aem.congr hXn_ae
  have hR_sm (m : ℕ) : StronglyMeasurable[mΩ] (R m) := by
    refine Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ ?_
    exact ((ha_sm m j).mono (𝒢.le (t m j))).mul
      (((hMn_mart.stronglyAdapted (t m (j + 1))).mono (𝒢.le _)).sub
        ((hMn_mart.stronglyAdapted (t m j)).mono (𝒢.le _)))
  let y (m : ℕ) (ω : Ω) : ℝ := |R m ω - B0_stop ω|
  have hy_meas (m : ℕ) : AEStronglyMeasurable (y m) P :=
    ((hR_sm m).aestronglyMeasurable.sub hB0_aem_P).norm
  have hdiff_ae (m : ℕ) : ∀ᵐ ω ∂P, R m ω - B0_stop ω =
      (∫ s in Set.Ioc 0 u, (K m s ω - K_lim s ω) * expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) +
        hBG.itoIntegral (K m - K_lim) u ω := by
    filter_upwards [hR_ae_eq m, hXn_ae,
      (hBG.itoIntegral_sub_indist hcB (hK_bi m) hK_lim_bi).ae_eq_eval u] with ω hRω hXω hsub
    have hK_m_int : IntegrableOn (fun s ↦ K m s ω * expOUMarketPriceOfRisk p (s : ℝ))
        (Set.Ioc 0 u) nnvolume := by
      have hm_K : Measurable (fun s : ℝ≥0 ↦ K m s ω) :=
        (((hK_bi m).isStronglyPredictable.mono 𝒢.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const))
      refine integrableOn_nnvolume_of_measurable_bdd
        (hm_K.mul (hlam_cont.comp NNReal.continuous_coe).measurable)
        (C := (Bn * Cn) * Mlam) (fun s ↦ ?_) u
      dsimp only [Pi.mul_apply, Function.comp_apply]
      by_cases hs : s ≤ u
      · rw [abs_mul]
        exact mul_le_mul (hK_bdd m s ω) (hlam_bdd hs) (abs_nonneg _)
          (mul_nonneg hBn_pos.le hCn_pos.le)
      · have hK0 : K m s ω = 0 := by rw [hK_eval m s ω, dite_eq_right (fun h ↦ hs h.2)]
        rw [hK0, zero_mul, abs_zero]
        positivity
    have hK_lim_int : IntegrableOn (fun s ↦ K_lim s ω * expOUMarketPriceOfRisk p (s : ℝ))
        (Set.Ioc 0 u) nnvolume := by
      have hm_Kl : Measurable (fun s : ℝ≥0 ↦ K_lim s ω) :=
        ((hK_lim_bi.isStronglyPredictable.mono 𝒢.predictable_le_prod).measurable.comp
          (measurable_id.prodMk measurable_const))
      refine integrableOn_nnvolume_of_measurable_bdd
        (hm_Kl.mul (hlam_cont.comp NNReal.continuous_coe).measurable)
        (C := Mlam) (fun s ↦ ?_) u
      dsimp only [Pi.mul_apply, Function.comp_apply]
      have hK1 : |K_lim s ω| ≤ 1 := by dsimp only [K_lim]; split_ifs <;> simp
      by_cases hs : s ≤ u
      · rw [abs_mul]
        simpa only [one_mul] using mul_le_mul hK1 (hlam_bdd hs) (abs_nonneg _) zero_le_one
      · have hKl0 : K_lim s ω = 0 := by dsimp only [K_lim]; rw [ite_eq_right (fun h ↦ hs h.2)]
        rw [hKl0, zero_mul, abs_zero]; exact hMlam_nn
    have hsub_int :
        (∫ s in Set.Ioc 0 u, K m s ω * expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) -
          (∫ s in Set.Ioc 0 u, K_lim s ω * expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) =
        ∫ s in Set.Ioc 0 u, (K m s ω - K_lim s ω) * expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume := by
      rw [← integral_sub hK_m_int hK_lim_int]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
    change hBG.itoIntegral (K m - K_lim) u ω = hBG.itoIntegral (K m) u ω - hBG.itoIntegral K_lim u ω
      at hsub
    dsimp only [X_n] at hXω
    linarith
  have htime_eq : timeMeasure u = nnvolume.restrict (Set.Ioc 0 u) := by
    rw [timeMeasure_def, ← nnvolume_def]
  let MK : ℝ := Bn * Cn + 1
  have hMK_nn : 0 ≤ MK := by dsimp only [MK]; positivity
  have hdiff_intOn (m : ℕ) (ω : Ω) :
      IntegrableOn (fun s ↦ (K m s ω - K_lim s ω) * expOUMarketPriceOfRisk p (s : ℝ))
        (Set.Ioc 0 u) nnvolume := by
    have hm_diff : Measurable (fun s : ℝ≥0 ↦ K m s ω - K_lim s ω) :=
      ((((hK_bi m).isStronglyPredictable.sub hK_lim_bi.isStronglyPredictable).mono
        𝒢.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const))
    refine integrableOn_nnvolume_of_measurable_bdd
      (hm_diff.mul (hlam_cont.comp NNReal.continuous_coe).measurable)
      (C := MK * Mlam) (fun s ↦ ?_) u
    dsimp only [Pi.mul_apply, Function.comp_apply]
    by_cases hs : s ≤ u
    · rw [abs_mul]; exact mul_le_mul (hK_diff_bdd m s ω) (hlam_bdd hs) (abs_nonneg _) hMK_nn
    · have hK0 : K m s ω = 0 := by rw [hK_eval m s ω, dite_eq_right (fun h ↦ hs h.2)]
      have hKl0 : K_lim s ω = 0 := by dsimp only [K_lim]; rw [ite_eq_right (fun h ↦ hs h.2)]
      rw [hK0, hKl0, sub_zero, zero_mul, abs_zero]
      positivity
  have hcs_drift (m : ℕ) (ω : Ω) :
      (∫ s in Set.Ioc 0 u,
        (K m s ω - K_lim s ω) * expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) ^ 2 ≤
        (u : ℝ) * Mlam ^ 2 * ∫ s in Set.Ioc 0 u, (K m s ω - K_lim s ω) ^ 2 ∂nnvolume := by
    have hm_diff : Measurable (fun s : ℝ≥0 ↦ K m s ω - K_lim s ω) :=
      ((((hK_bi m).isStronglyPredictable.sub hK_lim_bi.isStronglyPredictable).mono
        𝒢.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const))
    have hf2 : IntegrableOn (fun s ↦ ((K m s ω - K_lim s ω) * expOUMarketPriceOfRisk p (s : ℝ)) ^ 2)
        (Set.Ioc 0 u) nnvolume := by
      refine (integrableOn_const (C := (MK * Mlam) ^ 2)
        (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).mono'
        (((hm_diff.mul (hlam_cont.comp NNReal.continuous_coe).measurable).pow_const
          2).aestronglyMeasurable) ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        ← sq_abs ((K m s ω - K_lim s ω) * expOUMarketPriceOfRisk p (s : ℝ)), abs_mul]
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul (hK_diff_bdd m s ω) (hlam_bdd hs.2) (abs_nonneg _) hMK_nn) 2
    have hfun_le : (∫ s in Set.Ioc 0 u,
        ((K m s ω - K_lim s ω) * expOUMarketPriceOfRisk p (s : ℝ)) ^ 2 ∂nnvolume) ≤
        Mlam ^ 2 * ∫ s in Set.Ioc 0 u, (K m s ω - K_lim s ω) ^ 2 ∂nnvolume := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hf2 ((integrableOn_const (C := Mlam ^ 2 * MK ^ 2)
        (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).mono'
        (((hm_diff.pow_const 2).const_mul (Mlam ^ 2)).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)) measurableSet_Ioc
        fun s hs ↦ ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← sq_abs (K m s ω - K_lim s ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hK_diff_bdd m s ω) 2
      · rw [mul_pow, mul_comm ((K m s ω - K_lim s ω) ^ 2)]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs (expOUMarketPriceOfRisk p (s : ℝ))]
        exact pow_le_pow_left₀ (abs_nonneg _) (hlam_bdd hs.2) 2
    calc (∫ s in Set.Ioc 0 u,
          (K m s ω - K_lim s ω) * expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) ^ 2
        ≤ (u : ℝ) * ∫ s in Set.Ioc 0 u,
            ((K m s ω - K_lim s ω) * expOUMarketPriceOfRisk p (s : ℝ)) ^ 2 ∂nnvolume :=
          sq_setIntegral_Ioc_le (hdiff_intOn m ω) hf2
      _ ≤ (u : ℝ) * (Mlam ^ 2 * ∫ s in Set.Ioc 0 u, (K m s ω - K_lim s ω) ^ 2 ∂nnvolume) :=
          mul_le_mul_of_nonneg_left hfun_le u.coe_nonneg
      _ = (u : ℝ) * Mlam ^ 2 * ∫ s in Set.Ioc 0 u, (K m s ω - K_lim s ω) ^ 2 ∂nnvolume := by ring
  have hsq_prod_int (m : ℕ) : Integrable (fun q : ℝ≥0 × Ω ↦ (K m q.1 q.2 - K_lim q.1 q.2) ^ 2)
      ((timeMeasure u).prod P) := by
    refine Integrable.of_bound ?_ (MK ^ 2) (.of_forall fun ⟨s, ω⟩ ↦ ?_)
    · exact ((((hK_bi m).isStronglyPredictable.sub hK_lim_bi.isStronglyPredictable).mono
        𝒢.predictable_le_prod).aestronglyMeasurable.pow 2)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK_diff_bdd m s ω) 2
  have hsq_ito_int (m : ℕ) : Integrable (fun ω ↦ hBG.itoIntegral (K m - K_lim) u ω ^ 2) P :=
    (hBG.memLp_itoIntegral hcB ((hK_bi m).sub hK_lim_bi) u).integrable_sq
  have hsq_time_int (m : ℕ) : Integrable
      (fun ω ↦ ∫ s in Set.Ioc 0 u, (K m s ω - K_lim s ω) ^ 2 ∂nnvolume) P := by
    have h1 := (hsq_prod_int m).integral_prod_right
    simpa only [htime_eq] using h1
  have hy_sq_dom (m : ℕ) : ∀ᵐ ω ∂P, y m ω ^ 2 ≤
      2 * ((u : ℝ) * Mlam ^ 2) * (∫ s in Set.Ioc 0 u, (K m s ω - K_lim s ω) ^ 2 ∂nnvolume) +
        2 * hBG.itoIntegral (K m - K_lim) u ω ^ 2 := by
    filter_upwards [hdiff_ae m] with ω hω
    dsimp only [y]; rw [sq_abs, hω]
    have hcs := hcs_drift m ω
    nlinarith [sq_nonneg ((∫ s in Set.Ioc 0 u,
      (K m s ω - K_lim s ω) * expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume) -
      hBG.itoIntegral (K m - K_lim) u ω)]
  have hy_sq_int (m : ℕ) : Integrable (fun ω ↦ y m ω ^ 2) P :=
    (((hsq_time_int m).const_mul _).add ((hsq_ito_int m).const_mul 2)).mono'
      ((hy_meas m).pow 2) ((hy_sq_dom m).mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω)
  have hy_sq_tendsto : Tendsto (fun m ↦ ∫ ω, y m ω ^ 2 ∂P) atTop (𝓝 0) := by
    let I_prod (m : ℕ) : ℝ :=
      ∫ q : ℝ≥0 × Ω, (K m q.1 q.2 - K_lim q.1 q.2) ^ 2 ∂((timeMeasure u).prod P)
    have hI_tendsto : Tendsto I_prod atTop (𝓝 0) := by
      rw [← integral_zero (μ := (timeMeasure u).prod P) (ℝ≥0 × Ω) ℝ]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ MK ^ 2)
        (fun m ↦ (hsq_prod_int m).aestronglyMeasurable) (integrable_const _)
        (fun m ↦ .of_forall fun ⟨s, ω⟩ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hK_diff_bdd m s ω) 2)
        (.of_forall fun ⟨s, ω⟩ ↦ by
          simpa using ((hK_tendsto s ω).sub_const (K_lim s ω)).pow 2)
    have hconst_tendsto : Tendsto (fun m ↦ (2 * ((u : ℝ) * Mlam ^ 2) + 2) * I_prod m)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hI_tendsto.const_mul (2 * ((u : ℝ) * Mlam ^ 2) + 2)
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hconst_tendsto
    have h1 : ∫ ω, hBG.itoIntegral (K m - K_lim) u ω ^ 2 ∂P = I_prod m :=
      hBG.integral_sq_itoIntegral hcB ((hK_bi m).sub hK_lim_bi) u
    have h2 : ∫ ω, (∫ s in Set.Ioc 0 u, (K m s ω - K_lim s ω) ^ 2 ∂nnvolume) ∂P = I_prod m := by
      dsimp only [I_prod]; rw [htime_eq]
      exact (integral_prod_symm _ (htime_eq ▸ hsq_prod_int m)).symm
    have hdom_int : ∫ ω, (2 * ((u : ℝ) * Mlam ^ 2) *
        (∫ s in Set.Ioc 0 u, (K m s ω - K_lim s ω) ^ 2 ∂nnvolume) +
        2 * hBG.itoIntegral (K m - K_lim) u ω ^ 2) ∂P =
        (2 * ((u : ℝ) * Mlam ^ 2) + 2) * I_prod m := by
      rw [integral_add ((hsq_time_int m).const_mul _) ((hsq_ito_int m).const_mul 2),
        integral_const_mul, integral_const_mul, h1, h2]
      ring
    rw [← hdom_int]
    exact integral_mono_ae (hy_sq_int m)
      (((hsq_time_int m).const_mul _).add ((hsq_ito_int m).const_mul 2)) (hy_sq_dom m)
  have hy_exp (α : ℝ) (hα : 0 < α) : ∃ C : ℝ, ∀ m,
      Integrable (fun ω ↦ Real.exp (2 * y m ω / α)) P ∧
        ∫ ω, Real.exp (2 * y m ω / α) ∂P ≤ C := by
    let D_drift : ℝ := MK * Mlam * (u : ℝ)
    let c_exp : ℝ := 2 / α
    let C_exp : ℝ := Real.exp (2 * D_drift / α) *
      (2 * Real.exp ((1 / 2 : ℝ) * c_exp ^ 2 * MK ^ 2 * (u : ℝ)))
    refine ⟨C_exp, fun m ↦ ?_⟩
    obtain ⟨hito_int, hito_le⟩ := integrable_exp_const_mul_abs_itoIntegral_of_bdd hBG hcB
      ((hK_bi m).sub hK_lim_bi).isStronglyPredictable hMK_nn (hK_diff_bdd m) u c_exp
    have haesm : AEStronglyMeasurable (fun ω ↦ Real.exp (2 * y m ω / α)) P :=
      (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).div_const α)).comp_aestronglyMeasurable
        (hy_meas m)
    have hae_dom : ∀ᵐ ω ∂P, Real.exp (2 * y m ω / α) ≤
        Real.exp (2 * D_drift / α) * Real.exp (c_exp * |hBG.itoIntegral (K m - K_lim) u ω|) := by
      filter_upwards [hdiff_ae m] with ω hω
      have hdrift_b : |∫ s in Set.Ioc 0 u,
          (K m s ω - K_lim s ω) * expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume| ≤ D_drift := by
        calc |∫ s in Set.Ioc 0 u,
              (K m s ω - K_lim s ω) * expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume|
            ≤ ∫ s in Set.Ioc 0 u,
                |(K m s ω - K_lim s ω) * expOUMarketPriceOfRisk p (s : ℝ)| ∂nnvolume :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ in Set.Ioc 0 u, (MK * Mlam) ∂nnvolume :=
              setIntegral_mono_on (hdiff_intOn m ω).abs
                (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
                measurableSet_Ioc fun s hs ↦ by
                  rw [abs_mul]
                  exact mul_le_mul (hK_diff_bdd m s ω) (hlam_bdd hs.2) (abs_nonneg _) hMK_nn
          _ = D_drift := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
                ENNReal.coe_toReal, mul_comm]
      have hy_le : y m ω ≤ D_drift + |hBG.itoIntegral (K m - K_lim) u ω| := by
        dsimp only [y]; rw [hω]
        have htri := abs_add_le
          (∫ s in Set.Ioc 0 u, (K m s ω - K_lim s ω) * expOUMarketPriceOfRisk p (s : ℝ) ∂nnvolume)
          (hBG.itoIntegral (K m - K_lim) u ω)
        linarith
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 : 2 * y m ω / α ≤ 2 * (D_drift + |hBG.itoIntegral (K m - K_lim) u ω|) / α :=
        div_le_div_of_nonneg_right (by linarith) hα.le
      refine h1.trans_eq ?_; dsimp only [c_exp]; ring
    have hint : Integrable (fun ω ↦ Real.exp (2 * y m ω / α)) P :=
      (hito_int.const_mul (Real.exp (2 * D_drift / α))).mono' haesm
        (hae_dom.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hω)
    refine ⟨hint, ?_⟩
    calc ∫ ω, Real.exp (2 * y m ω / α) ∂P
        ≤ ∫ ω, Real.exp (2 * D_drift / α) *
            Real.exp (c_exp * |hBG.itoIntegral (K m - K_lim) u ω|) ∂P :=
          integral_mono_ae hint (hito_int.const_mul _) hae_dom
      _ = Real.exp (2 * D_drift / α) *
            ∫ ω, Real.exp (c_exp * |hBG.itoIntegral (K m - K_lim) u ω|) ∂P :=
          integral_const_mul _ _
      _ ≤ C_exp := mul_le_mul_of_nonneg_left hito_le (Real.exp_pos _).le
  obtain ⟨hy_Q, hy_tendsto⟩ := tendsto_integral_mul_of_klDiv_ne_top hkl hy_meas
    (fun _ _ ↦ abs_nonneg _) hy_sq_int hy_sq_tendsto hy_exp
  have hB0_int_Q : Integrable B0_stop Q := by
    refine ((hR_int_zero 0).1.norm.add (hy_Q 0)).mono' (hB0_aem_P.mono_ac hQP)
      (.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply, y]; rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := abs_sub_le (B0_stop ω) (R 0 ω) 0; simp only [sub_zero] at h1
    linarith [abs_sub_comm (R 0 ω) (B0_stop ω)]
  refine ⟨hB0_int_Q, abs_nonpos_iff.mp (ge_of_tendsto hy_tendsto (.of_forall fun m ↦ ?_))⟩
  have hdiff_Q : ∫ ω, B0_stop ω ∂Q = ∫ ω, (B0_stop ω - R m ω) ∂Q := by
    rw [integral_sub hB0_int_Q (hR_int_zero m).1, (hR_int_zero m).2, sub_zero]
  rw [hdiff_Q]
  refine (abs_integral_le_integral_abs).trans_eq (integral_congr_ae (.of_forall fun ω ↦ ?_))
  dsimp only [y]; rw [abs_sub_comm]

end Papers.arxiv_2501_02396
end
