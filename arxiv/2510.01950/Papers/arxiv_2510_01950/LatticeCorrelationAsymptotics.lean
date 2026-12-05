module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiyuan Cui, Fuzhou Gong, "The log-Sobolev
   inequality and correlation functions for the renormalization of 1D Ising model",
   arXiv:2510.01950, https://arxiv.org/abs/2510.01950. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01950.PartitionAndCovarianceDisproof

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Moments.Covariance

/-!
# Lattice Correlation Asymptotics under Renormalization (Section 5.2, Corollary 5.3)

This module formalizes the renormalized lattice observables and proves Corollary 5.3
(`\label{eq:renrela}`, `tex:1469-1482`) of Kaiyuan Cui and Fuzhou Gong (`arXiv:2510.01950v1`)
directly under standard Lean axioms, without invoking the refuted covariance bound of Theorem 5.2:

1. **Renormalized SPDE Lattice Observable (`\hat{Y}(k, T)`, `tex:1471-1476, 1488`)**:
   `spdeLatticeRenorm`, evaluating the renormalized SPDE trajectory at lattice site `k ∈ ℤ` under
   scaling relation `(5.6)` (`K(T) = T^{-κ}`, `ρ(T) = 1/T`, `γ*(T) = T`, `ε(T) = 1/T`,
   `δ(T) = 1/T`, `M(T) = T^{1/3}`).
2. **Direct Proof of Corollary 5.3 (`\label{eq:renrela}`, `tex:1469-1482`)**:
   `tendsto_cov_spdeLatticeRenorm_zero`, proving `Cov(\hat{Y}(l, T), \hat{Y}(k, T)) → 0` as
   `T → +∞` for all `l, k ∈ ℤ` and any `u ∈ C_c^∞((0, 1))`, via Ornstein–Uhlenbeck mode
   comparison, 50th-moment Gaussian tail control outside the linear potential core `|r| ≤ 1 - δ`,
   Duhamel splitting on `[0, T - 1] ∪ [T - 1, T]`, and Agmon `H¹` interpolation.
-/

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped BigOperators InnerProductSpace Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2510_01950

public section

/-! ### 1. Renormalized Lattice Observable and Corollary 5.3 -/

/-- Renormalized SPDE observable `\hat{Y}(k, T) = \hat{X}((k + M(T))/(2 M(T)), T)` at lattice site
`k ∈ ℤ` under the scaling `(5.6)` (`\label{eq:renrela}`, `tex:1471-1476, 1488`). -/
@[expose]
noncomputable def spdeLatticeRenorm {Ω : Type*} (n : ℕ) (κ : ℝ) (u : ℝ → ℝ)
    (hu : IsCompactlySupportedSmooth01 u) (B : ℕ → ℝ≥0 → Ω → ℝ) (k : ℤ) (T : ℝ≥0) (ω : Ω) :
    ℝ :=
  spdePointwise (1 / (T : ℝ)) (1 / (T : ℝ)) ((n : ℝ) ^ 2 * (T : ℝ)) ((T : ℝ) ^ (-κ))
    ((T : ℝ) ^ (1 / 3 : ℝ)) (1 / (T : ℝ))
    (toStateSpaceOfCont u hu.contDiff.continuous) B T ω
    (((k : ℝ) + (T : ℝ) ^ (1 / 3 : ℝ)) / (2 * (T : ℝ) ^ (1 / 3 : ℝ)))

private lemma abs_cov_le_add_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |cov[X, Y; P]| ≤ (∫ ω, (X ω) ^ 2 ∂P) + ∫ ω, (Y ω) ^ 2 ∂P := by
  rw [covariance_eq_sub hX hY]
  have hX2_int : Integrable (fun ω ↦ (X ω) ^ 2) P := hX.integrable_sq
  have hY2_int : Integrable (fun ω ↦ (Y ω) ^ 2) P := hY.integrable_sq
  have hXY_int : Integrable (fun ω ↦ X ω * Y ω) P := hX.integrable_mul hY
  have habs_XY : |∫ ω, X ω * Y ω ∂P| ≤
      (1 / 2) * ((∫ ω, (X ω) ^ 2 ∂P) + ∫ ω, (Y ω) ^ 2 ∂P) := by
    calc |∫ ω, X ω * Y ω ∂P|
        ≤ ∫ ω, |X ω * Y ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (1 / 2) * ((X ω) ^ 2 + (Y ω) ^ 2) ∂P :=
          integral_mono hXY_int.abs ((hX2_int.add hY2_int).const_mul (1 / 2)) fun ω ↦ by
            rw [abs_mul, ← sq_abs (X ω), ← sq_abs (Y ω)]
            nlinarith [sq_nonneg (|X ω| - |Y ω|)]
      _ = (1 / 2) * ((∫ ω, (X ω) ^ 2 ∂P) + ∫ ω, (Y ω) ^ 2 ∂P) := by
          rw [integral_const_mul, integral_add hX2_int hY2_int]
  have hmean_sq : ∀ {Z : Ω → ℝ}, MemLp Z 2 P → (∫ ω, Z ω ∂P) ^ 2 ≤ ∫ ω, (Z ω) ^ 2 ∂P :=
    fun {Z} hZ ↦ by
      let mZ : ℝ := ∫ ω, Z ω ∂P
      have hZ1 : Integrable Z P := hZ.integrable one_le_two
      have hZ2 : Integrable (fun ω ↦ (Z ω) ^ 2) P := hZ.integrable_sq
      have hnn : 0 ≤ ∫ ω, (Z ω - mZ) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∫ ω, (Z ω - mZ) ^ 2 ∂P = (∫ ω, (Z ω) ^ 2 ∂P) - mZ ^ 2 := by
        have hfn : (fun ω ↦ (Z ω - mZ) ^ 2) =
            fun ω ↦ ((Z ω) ^ 2 - (2 * mZ) * Z ω) + mZ ^ 2 := by ext ω; ring
        have hi12 : Integrable (fun ω ↦ (Z ω) ^ 2 - (2 * mZ) * Z ω) P :=
          hZ2.sub (hZ1.const_mul (2 * mZ))
        rw [hfn, integral_add hi12 (integrable_const (mZ ^ 2)),
          integral_sub hZ2 (hZ1.const_mul (2 * mZ)), integral_const_mul, integral_const,
          probReal_univ, smul_eq_mul]
        dsimp [mZ]; ring
      linarith
  have habs_mXmY : |(∫ ω, X ω ∂P) * ∫ ω, Y ω ∂P| ≤
      (1 / 2) * ((∫ ω, (X ω) ^ 2 ∂P) + ∫ ω, (Y ω) ^ 2 ∂P) := by
    have h1 : |(∫ ω, X ω ∂P) * ∫ ω, Y ω ∂P| ≤
        (1 / 2) * ((∫ ω, X ω ∂P) ^ 2 + (∫ ω, Y ω ∂P) ^ 2) := by
      rw [abs_mul, ← sq_abs (∫ ω, X ω ∂P), ← sq_abs (∫ ω, Y ω ∂P)]
      nlinarith [sq_nonneg (|∫ ω, X ω ∂P| - |∫ ω, Y ω ∂P|)]
    linarith [hmean_sq hX, hmean_sq hY]
  have htri := abs_sub (∫ ω, X ω * Y ω ∂P) ((∫ ω, X ω ∂P) * ∫ ω, Y ω ∂P)
  change |∫ ω, X ω * Y ω ∂P - (∫ ω, X ω ∂P) * ∫ ω, Y ω ∂P| ≤ _
  linarith

private lemma integrable_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ :=
  hf.add hg

private lemma intervalIntegrable_fun_add {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun x ↦ f x + g x) volume a b :=
  hf.add hg

private lemma integrable_and_integral_finset_sum' {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {ι : Type*} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, hi2⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum := integrable_fun_add h1 h2
    have hfn : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfn, integral_add h1 h2, hi2, Finset.sum_insert ha]
    exact ⟨hsum, rfl⟩

private lemma integral_intervalIntegral_le_of_forall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b B : ℝ} (hab : a ≤ b)
    {F : ℝ → Ω → ℝ}
    (hF_nn : ∀ s ∈ Icc a b, ∀ ω, 0 ≤ F s ω)
    (hF_cont : ∀ᵐ ω ∂P, ContinuousOn (fun s ↦ F s ω) (Icc a b))
    (hF_int : ∀ s ∈ Icc a b, Integrable (F s) P ∧ ∫ ω, F s ω ∂P ≤ B) :
    Integrable (fun ω ↦ ∫ s in a..b, F s ω) P ∧
      ∫ ω, (∫ s in a..b, F s ω) ∂P ≤ (b - a) * B := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same, sub_self, zero_mul]
    exact ⟨integrable_zero _ _ _, by simp⟩
  have hlen : 0 < b - a := sub_pos.mpr hlt
  let R : ℕ → Ω → ℝ := fun m ω ↦
    (b - a) * (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 1),
      F (a + ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) * (b - a)) ω)
  have hgrid_mem : ∀ m : ℕ, ∀ j ∈ Finset.range (m + 1),
      a + ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) * (b - a) ∈ Icc a b := fun m j hj ↦ by
    have hj_le : (j : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Finset.mem_range.mp hj).le
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have h01 : 0 ≤ (j : ℝ) / ((m + 1 : ℕ) : ℝ) ∧ (j : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 :=
      ⟨div_nonneg (Nat.cast_nonneg j) hm_pos.le, (div_le_one hm_pos).mpr hj_le⟩
    exact ⟨by nlinarith, by nlinarith⟩
  have hR_nn : ∀ m ω, 0 ≤ R m ω := fun m ω ↦
    mul_nonneg hlen.le (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j hj ↦ hF_nn _ (hgrid_mem m j hj) ω))
  have hR_int : ∀ m, Integrable (R m) P := fun m ↦
    (((integrable_and_integral_finset_sum' _ fun j hj ↦
      (hF_int _ (hgrid_mem m j hj)).1).1).const_mul _).const_mul _
  have hR_le : ∀ m, ∫ ω, R m ω ∂P ≤ (b - a) * B := fun m ↦ by
    dsimp [R]
    rw [integral_const_mul, integral_const_mul,
      (integrable_and_integral_finset_sum' _ fun j hj ↦ (hF_int _ (hgrid_mem m j hj)).1).2]
    have hsum_le : (∑ j ∈ Finset.range (m + 1),
        ∫ ω, F (a + ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) * (b - a)) ω ∂P) ≤
        ((m + 1 : ℕ) : ℝ) * B := by
      calc (∑ j ∈ Finset.range (m + 1),
            ∫ ω, F (a + ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) * (b - a)) ω ∂P)
          ≤ ∑ _j ∈ Finset.range (m + 1), B :=
            Finset.sum_le_sum fun j hj ↦ (hF_int _ (hgrid_mem m j hj)).2
        _ = ((m + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    calc (b - a) * (((m + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (m + 1),
            ∫ ω, F (a + ((j : ℝ) / ((m + 1 : ℕ) : ℝ)) * (b - a)) ω ∂P)
        ≤ (b - a) * (((m + 1 : ℕ) : ℝ)⁻¹ * (((m + 1 : ℕ) : ℝ) * B)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity)) hlen.le
      _ = (b - a) * B := by field_simp [hm_pos.ne']
  let g_lim : Ω → ℝ := fun ω ↦ max 0 (∫ s in a..b, F s ω)
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ R m ω) atTop (𝓝 (g_lim ω)) := by
    filter_upwards [hF_cont] with ω hcont
    have hg_eq : g_lim ω = ∫ s in a..b, F s ω :=
      max_eq_right (intervalIntegral.integral_nonneg hab fun s hs ↦ hF_nn s hs ω)
    rw [hg_eq]
    let H : ℝ → ℝ := fun u ↦ F (a + u * (b - a)) ω
    have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1) :=
      hcont.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
        fun u hu ↦ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    have hriem := ((TauCeti.PDE.tendsto_riemannSum_range_zero_one hH_cont).comp
      (tendsto_add_atTop_nat 1)).const_mul (b - a)
    have hint_eq : (b - a) * (∫ u in (0 : ℝ)..1, H u) = ∫ s in a..b, F s ω := by
      have hmul_add : ∫ u in (0 : ℝ)..1, F ((b - a) * u + a) ω =
          (b - a)⁻¹ * ∫ s in a..b, F s ω := by
        have hcomp := intervalIntegral.integral_comp_mul_add
          (fun s : ℝ ↦ F s ω) hlen.ne' a (a := (0 : ℝ)) (b := 1)
        simpa [zero_mul, one_mul, add_comm a (b - a), sub_add_cancel] using hcomp
      have hcomm : (∫ u in (0 : ℝ)..1, H u) = ∫ u in (0 : ℝ)..1, F ((b - a) * u + a) ω :=
        intervalIntegral.integral_congr fun u _ ↦ by
          dsimp [H]
          have harg : a + u * (b - a) = (b - a) * u + a := by ring
          rw [harg]
      rw [hcomm, hmul_add, ← mul_assoc, mul_inv_cancel₀ hlen.ne', one_mul]
    rw [← hint_eq]
    exact hriem
  have hg_meas : AEStronglyMeasurable g_lim P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hR_int m).aestronglyMeasurable) hlim_ae
  obtain ⟨hg_int, hg_bd⟩ := integrable_and_integral_le_of_ae_tendsto hR_nn
    (fun _ ↦ le_max_left 0 _) hR_int hg_meas hR_le tendsto_const_nhds hlim_ae
  have hae_eq : g_lim =ᵐ[P] fun ω ↦ ∫ s in a..b, F s ω :=
    hF_cont.mono fun ω _ ↦
      max_eq_right (intervalIntegral.integral_nonneg hab fun s hs ↦ hF_nn s hs ω)
  exact ⟨hg_int.congr hae_eq, (integral_congr_ae hae_eq).symm.trans_le hg_bd⟩

private lemma memLp_spdePointwise_two {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (γ : ℝ) {K M ρ : ℝ} (hK : 0 < K) (hM : M ≠ 0) (hρ : 0 < ρ)
    (hc2 : c2Const ε γ K ≤ 0) {u : ℝ → ℝ} (hu : IsCompactlySupportedSmooth01 u)
    (t : ℝ≥0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    MemLp (fun ω ↦ spdePointwise ε δ γ K M ρ
      (toStateSpaceOfCont u hu.contDiff.continuous) B t ω x) 2 P := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let u₀ : StateSpace := toStateSpaceOfCont u hu.contDiff.continuous
  let F_rv : Ω → ℝ := fun ω ↦ spdePointwise ε δ γ K M ρ u₀ B t ω x
  have hD_int := (integral_deriv_spdePointwise_sq_and_pow_four_le hB hε hε1 hδ γ hK hM hρ hc2
    hu t).1
  have hZ_lp := (memLp_and_integral_norm_sq_spdeMildSol_le_c2 hB hε hε1 hδ γ hK.le M hρ u₀ t).1
  have hF_meas : AEStronglyMeasurable F_rv P := by
    let fn_N : ℕ → Ω → ℝ := fun M_cut ω ↦
      ∑ k ∈ Finset.range M_cut,
        sineBasis.repr (spdeMildSol ε δ γ K M ρ u₀ B t ω) k * sineModeIterDeriv 0 k x
    have hfn_sm : ∀ M_cut : ℕ, AEStronglyMeasurable (fn_N M_cut) P := fun M_cut ↦ by
      refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
      have hk : AEStronglyMeasurable
          (fun ω ↦ sineBasis.repr (spdeMildSol ε δ γ K M ρ u₀ B t ω) k) P := by
        simpa only [Function.comp_def, sineBasis.repr_apply_apply] using
          (continuous_const.inner continuous_id : Continuous fun v : StateSpace ↦
            ⟪sineBasis k, v⟫_ℝ).comp_aestronglyMeasurable hZ_lp.aestronglyMeasurable
      exact hk.mul_const _
    refine aestronglyMeasurable_of_tendsto_ae atTop hfn_sm ?_
    filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
    have hsm_ω := isSmoothDirichletState_spdeMildSol hε hε1 hδ γ hK hM hρ
      (isSmoothDirichletState_toStateSpaceOfCont hu) hω t
    have h0_eval := (contDiff_and_iterate_deriv_sineSeriesEval hsm_ω).2 0 x
    simp only [Function.iterate_zero, id_eq] at h0_eval
    have hs0 := (summable_and_tsum_abs_repr_mul_pow_le 0 (hsm_ω 1)).1
    simp only [pow_zero, mul_one] at hs0
    have hs : Summable fun k : ℕ ↦
        sineBasis.repr (spdeMildSol ε δ γ K M ρ u₀ B t ω) k * sineModeIterDeriv 0 k x := by
      refine Summable.of_norm_bounded (hs0.mul_left (Real.sqrt 2)) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      calc |sineBasis.repr _ k| * |sineModeIterDeriv 0 k x|
          ≤ |sineBasis.repr _ k| * (Real.sqrt 2 * 1) :=
            mul_le_mul_of_nonneg_left (by simpa using abs_sineModeIterDeriv_le 0 k x)
              (abs_nonneg _)
        _ = _ := by ring
    change Tendsto _ atTop (𝓝 (sineSeriesEval _ x)); rw [h0_eval]; exact hs.hasSum.tendsto_sum_nat
  have hF_sq_ae : ∀ᵐ ω ∂P, (F_rv ω) ^ 2 ≤
      ∫ y in (0 : ℝ)..1, (deriv (spdePointwise ε δ γ K M ρ u₀ B t ω) y) ^ 2 := by
    filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
    have hsm_ω := isSmoothDirichletState_spdeMildSol hε hε1 hδ γ hK hM hρ
      (isSmoothDirichletState_toStateSpaceOfCont hu) hω t
    have hcd := (contDiff_and_iterate_deriv_sineSeriesEval hsm_ω).1
    have h0 : sineSeriesEval (spdeMildSol ε δ γ K M ρ u₀ B t ω) 0 = 0 := by
      have h0_eval := (contDiff_and_iterate_deriv_sineSeriesEval hsm_ω).2 0 0
      simp only [Function.iterate_zero, id_eq, sineModeIterDeriv_zero, mul_zero, Real.sin_zero,
        tsum_zero] at h0_eval
      exact h0_eval
    exact sq_le_integral_deriv_sq_of_apply_zero (hcd.of_le (by exact_mod_cast le_top)) h0 hx
  refine (memLp_two_iff_integrable_sq hF_meas).mpr ?_
  refine hD_int.mono' (hF_meas.pow 2) (hF_sq_ae.mono fun ω hω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hω

private lemma ouModeDamping_zero_le {K : ℝ} (hK : 0 < K) (M γ_lin : ℝ) (k : ℕ) :
    ouModeDamping K M γ_lin 0 ≤ ouModeDamping K M γ_lin k := by
  rw [ouModeDamping_apply, ouModeDamping_apply, spdeEigenvalue_apply, spdeEigenvalue_apply]
  have hc : 0 ≤ K / (4 * M ^ 2) := div_nonneg hK.le (by positivity)
  have hle : dirichletEig 0 ≤ dirichletEig k := by
    rw [dirichletEig_apply, Nat.cast_zero, zero_add, one_mul]
    exact pi_sq_le_dirichletEig k
  linarith [mul_le_mul_of_nonneg_left hle hc]

private lemma spdePointwise_one_decomp_of_good {Ω : Type*} {δ : ℝ} (hδ : 0 < δ)
    (γ_lin : ℝ) {K M ρ : ℝ} (hK : 0 < K) (hM : M ≠ 0) (hρ : 0 < ρ)
    {u₀ : StateSpace} (hu₀ : IsSmoothDirichletState u₀)
    {B : ℕ → ℝ≥0 → Ω → ℝ} {ω : Ω} (hω : ω ∈ goodBrownianEvent B) (s : ℝ≥0) (y : ℝ) :
    spdePointwise 1 δ γ_lin K M ρ u₀ B s ω y =
      (∑' k : ℕ, Real.exp (-ouModeDamping K M γ_lin k * (s : ℝ)) * sineBasis.repr u₀ k *
        sineModeIterDeriv 0 k y) +
      spdePointwise 1 δ γ_lin K M ρ 0 B s ω y := by
  have hsm_u := isSmoothDirichletState_spdeMildSol zero_lt_one le_rfl hδ γ_lin hK hM hρ hu₀ hω s
  have hsm_0 := isSmoothDirichletState_spdeMildSol zero_lt_one le_rfl hδ γ_lin hK hM hρ
    isSmoothDirichletState_zero hω s
  have hev_u := (contDiff_and_iterate_deriv_sineSeriesEval hsm_u).2 0 y
  have hev_0 := (contDiff_and_iterate_deriv_sineSeriesEval hsm_0).2 0 y
  simp only [Function.iterate_zero, id_eq] at hev_u hev_0
  have hs_0 : Summable fun k : ℕ ↦
      sineBasis.repr (spdeMildSol 1 δ γ_lin K M ρ 0 B s ω) k * sineModeIterDeriv 0 k y := by
    have hs0 := (summable_and_tsum_abs_repr_mul_pow_le 0 (hsm_0 1)).1
    simp only [pow_zero, mul_one] at hs0
    refine Summable.of_norm_bounded (hs0.mul_left (Real.sqrt 2)) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |sineBasis.repr _ k| * |sineModeIterDeriv 0 k y|
        ≤ |sineBasis.repr _ k| * (Real.sqrt 2 * 1) :=
          mul_le_mul_of_nonneg_left (by simpa using abs_sineModeIterDeriv_le 0 k y) (abs_nonneg _)
      _ = _ := by ring
  have hs_m : Summable fun k : ℕ ↦
      Real.exp (-ouModeDamping K M γ_lin k * (s : ℝ)) * sineBasis.repr u₀ k *
        sineModeIterDeriv 0 k y := by
    have hs_u0 := (summable_and_tsum_abs_repr_mul_pow_le 0 (hu₀ 1)).1
    simp only [pow_zero, mul_one] at hs_u0
    let C_exp : ℝ := max 1 (Real.exp (-ouModeDamping K M γ_lin 0 * (s : ℝ)))
    refine Summable.of_norm_bounded (hs_u0.mul_left (C_exp * Real.sqrt 2)) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hd_ge := ouModeDamping_zero_le hK M γ_lin k
    have hexp_le : Real.exp (-ouModeDamping K M γ_lin k * (s : ℝ)) ≤ C_exp := by
      refine (Real.exp_le_exp.mpr ?_).trans (le_max_right 1 _)
      nlinarith [s.coe_nonneg]
    have hC_nn : 0 ≤ C_exp := (zero_le_one.trans (le_max_left 1 _))
    calc Real.exp (-ouModeDamping K M γ_lin k * (s : ℝ)) * |sineBasis.repr u₀ k| *
          |sineModeIterDeriv 0 k y|
        ≤ (C_exp * |sineBasis.repr u₀ k|) * (Real.sqrt 2 * 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _))
            (by simpa using abs_sineModeIterDeriv_le 0 k y)
            (abs_nonneg _) (mul_nonneg hC_nn (abs_nonneg _))
      _ = _ := by ring
  change sineSeriesEval (spdeMildSol 1 δ γ_lin K M ρ u₀ B s ω) y =
    _ + sineSeriesEval (spdeMildSol 1 δ γ_lin K M ρ 0 B s ω) y
  rw [hev_u, hev_0, ← hs_m.tsum_add hs_0]
  refine tsum_congr fun k ↦ ?_
  rw [repr_spdeMildSol_one hδ γ_lin hK.le M hρ u₀ hω s k,
    repr_spdeMildSol_one hδ γ_lin hK.le M hρ 0 hω s k,
    ornsteinUhlenbeckPathwise_apply, ornsteinUhlenbeckPathwise_apply]
  simp only [map_zero, lp.coeFn_zero, Pi.zero_apply, zero_add]
  ring

private lemma abs_det_mean_le {K : ℝ} (hK : 0 < K) (M γ_lin : ℝ) {u₀ : StateSpace}
    (hu₀ : IsSmoothDirichletState u₀) (s : ℝ≥0) (y : ℝ) :
    |∑' k : ℕ, Real.exp (-ouModeDamping K M γ_lin k * (s : ℝ)) * sineBasis.repr u₀ k *
      sineModeIterDeriv 0 k y| ≤
      Real.exp (-ouModeDamping K M γ_lin 0 * (s : ℝ)) *
        (Real.sqrt 2 * ∑' k : ℕ, |sineBasis.repr u₀ k|) := by
  have hs_u0 := (summable_and_tsum_abs_repr_mul_pow_le 0 (hu₀ 1)).1
  simp only [pow_zero, mul_one] at hs_u0
  let dom : ℕ → ℝ := fun k ↦ Real.exp (-ouModeDamping K M γ_lin 0 * (s : ℝ)) *
    (Real.sqrt 2 * |sineBasis.repr u₀ k|)
  have hs_dom : Summable dom := (hs_u0.mul_left (Real.sqrt 2)).mul_left _
  have hterm_le : ∀ k : ℕ,
      ‖Real.exp (-ouModeDamping K M γ_lin k * (s : ℝ)) * sineBasis.repr u₀ k *
        sineModeIterDeriv 0 k y‖ ≤ dom k := fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hd_ge := ouModeDamping_zero_le hK M γ_lin k
    have hexp_le : Real.exp (-ouModeDamping K M γ_lin k * (s : ℝ)) ≤
        Real.exp (-ouModeDamping K M γ_lin 0 * (s : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [s.coe_nonneg])
    calc Real.exp (-ouModeDamping K M γ_lin k * (s : ℝ)) * |sineBasis.repr u₀ k| *
          |sineModeIterDeriv 0 k y|
        ≤ (Real.exp (-ouModeDamping K M γ_lin 0 * (s : ℝ)) * |sineBasis.repr u₀ k|) *
            (Real.sqrt 2 * 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _))
            (by simpa using abs_sineModeIterDeriv_le 0 k y)
            (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      _ = dom k := by dsimp [dom]; ring
  have hs_f := Summable.of_norm_bounded hs_dom hterm_le
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs_f.norm).trans
    ((hs_f.norm.tsum_le_tsum hterm_le hs_dom).trans_eq ?_)
  dsimp [dom]; rw [tsum_mul_left, tsum_mul_left]

private lemma tsum_sineMode_sq_mul_ouModeVar_le {K M γ_lin ρ : ℝ} (hK : 0 < K) (hM : M ≠ 0)
    (hρ : 0 < ρ) (hdamp0 : 0 < ouModeDamping K M γ_lin 0) (s : ℝ≥0) (y : ℝ) :
    (∑' k : ℕ, (sineModeIterDeriv 0 k y) ^ 2 * (ouModeVar K M γ_lin ρ (s : ℝ) k : ℝ)) ≤
      trQ ρ / ouModeDamping K M γ_lin 0 := by
  have hs_tr : Summable fun k : ℕ ↦ Real.exp (-2 * dirichletEig k * ρ) := by
    refine (summable_exp_neg_dirichletEig (by positivity : 0 < 2 * ρ)).congr fun k ↦ ?_
    congr 1; ring
  have hpt : ∀ k : ℕ,
      (sineModeIterDeriv 0 k y) ^ 2 * (ouModeVar K M γ_lin ρ (s : ℝ) k : ℝ) ≤
        (1 / ouModeDamping K M γ_lin 0) * Real.exp (-2 * dirichletEig k * ρ) := fun k ↦ by
    have hsin_sq : (sineModeIterDeriv 0 k y) ^ 2 ≤ 2 := by
      have habs : |sineModeIterDeriv 0 k y| ≤ Real.sqrt 2 := by
        simpa using abs_sineModeIterDeriv_le 0 k y
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs, Real.sq_sqrt zero_le_two] at hsq
    have hd_k := ouModeDamping_pos_of_zero_pos hK hM hdamp0 k
    have hd_ge := ouModeDamping_zero_le hK M γ_lin k
    have hv_le : (ouModeVar K M γ_lin ρ (s : ℝ) k : ℝ) ≤
        Real.exp (-2 * dirichletEig k * ρ) / (2 * ouModeDamping K M γ_lin 0) := by
      rw [ouModeVar_apply, coe_ornsteinUhlenbeckVar hd_k s.coe_nonneg, ouModeSigma_apply]
      have hexp_sq : (Real.exp (-dirichletEig k * ρ)) ^ 2 =
          Real.exp (-2 * dirichletEig k * ρ) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h1m : 1 - Real.exp (-2 * ouModeDamping K M γ_lin k * (s : ℝ)) ≤ 1 := by
        linarith [Real.exp_pos (-2 * ouModeDamping K M γ_lin k * (s : ℝ))]
      rw [hexp_sq]
      exact (mul_le_of_le_one_right (div_nonneg (Real.exp_pos _).le (by positivity)) h1m).trans
        (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith))
    calc (sineModeIterDeriv 0 k y) ^ 2 * (ouModeVar K M γ_lin ρ (s : ℝ) k : ℝ)
        ≤ 2 * (Real.exp (-2 * dirichletEig k * ρ) / (2 * ouModeDamping K M γ_lin 0)) :=
          mul_le_mul hsin_sq hv_le (ouModeVar K M γ_lin ρ (s : ℝ) k).coe_nonneg zero_le_two
      _ = (1 / ouModeDamping K M γ_lin 0) * Real.exp (-2 * dirichletEig k * ρ) := by
          field_simp [hdamp0.ne']
  have hs_lhs := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt (hs_tr.mul_left _)
  refine (hs_lhs.tsum_le_tsum hpt (hs_tr.mul_left _)).trans_eq ?_
  rw [tsum_mul_left, trQ_def]; ring

private lemma integral_pow_50_spdePointwise_one_zero_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) {δ : ℝ} (hδ : 0 < δ) {γ_lin K M ρ : ℝ}
    (hK : 0 < K) (hM : M ≠ 0) (hρ : 0 < ρ) (hdamp0 : 0 < ouModeDamping K M γ_lin 0)
    (s : ℝ≥0) (y : ℝ) :
    let X₀ : Ω → ℝ := fun ω ↦ spdePointwise 1 δ γ_lin K M ρ 0 B s ω y
    let M₅₀ : ℝ := ∫ r : ℝ, r ^ 50 ∂(gaussianReal 0 1)
    Integrable (fun ω ↦ (X₀ ω) ^ 50) P ∧
      ∫ ω, (X₀ ω) ^ 50 ∂P ≤ (trQ ρ / ouModeDamping K M γ_lin 0) ^ 25 * M₅₀ := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  intro X₀ M₅₀
  have hlaw := hasLaw_spdePointwise_one_zero hB hδ hK hM hρ s hdamp0 y
  let v_term : ℕ → ℝ≥0 := fun k ↦
    NNReal.mk ((sineModeIterDeriv 0 k y) ^ 2) (sq_nonneg _) * ouModeVar K M γ_lin ρ (s : ℝ) k
  let v_tot : ℝ≥0 := NNReal.mk (∑' k : ℕ, (v_term k : ℝ))
    (tsum_nonneg fun k ↦ (v_term k).coe_nonneg)
  have hM50_nn : 0 ≤ M₅₀ := integral_nonneg fun r ↦ Even.pow_nonneg (by decide) r
  have hp50_v : Integrable (fun r : ℝ ↦ r ^ 50) (gaussianReal 0 v_tot) := by
    have hm := memLp_id_gaussianReal' 50 ENNReal.ofNat_ne_top (μ := (0 : ℝ)) (v := v_tot)
    have h := hm.integrable_norm_rpow (by norm_num : (50 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat] at h
    refine h.congr (Eventually.of_forall fun r ↦ ?_)
    dsimp only [id_eq]
    rw [Real.norm_eq_abs, show (50 : ℝ) = ((50 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc |r| ^ (50 : ℕ) = (|r| ^ 2) ^ 25 := by ring
      _ = (r ^ 2) ^ 25 := by rw [sq_abs]
      _ = r ^ 50 := by ring
  have hX50_int : Integrable (fun ω ↦ (X₀ ω) ^ 50) P := by
    have hmap : Integrable (fun r : ℝ ↦ r ^ 50) (P.map X₀) := by
      rw [hlaw.map_eq]; exact hp50_v
    exact hmap.comp_aemeasurable hlaw.aemeasurable
  refine ⟨hX50_int, ?_⟩
  have hscale : (gaussianReal 0 1).map (fun r : ℝ ↦ Real.sqrt (v_tot : ℝ) * r) =
      gaussianReal 0 v_tot := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1; apply NNReal.eq; simp [Real.sq_sqrt v_tot.coe_nonneg]
  have hint_eq : ∫ ω, (X₀ ω) ^ 50 ∂P = (v_tot : ℝ) ^ 25 * M₅₀ := by
    have h1 : ∫ ω, (X₀ ω) ^ 50 ∂P = ∫ r, r ^ 50 ∂(gaussianReal 0 v_tot) := by
      rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (continuous_pow 50).aestronglyMeasurable]
    rw [h1, ← hscale,
      integral_map (by fun_prop : Continuous fun r : ℝ ↦
        Real.sqrt (v_tot : ℝ) * r).measurable.aemeasurable
        (continuous_pow 50).aestronglyMeasurable]
    have hfn : (fun r : ℝ ↦ (Real.sqrt (v_tot : ℝ) * r) ^ 50) =
        fun r ↦ (v_tot : ℝ) ^ 25 * r ^ 50 := by
      ext r
      calc (Real.sqrt (v_tot : ℝ) * r) ^ 50
          = ((Real.sqrt (v_tot : ℝ)) ^ 2) ^ 25 * r ^ 50 := by ring
        _ = (v_tot : ℝ) ^ 25 * r ^ 50 := by rw [Real.sq_sqrt v_tot.coe_nonneg]
    rw [hfn, integral_const_mul]
  rw [hint_eq]
  have hv_le : (v_tot : ℝ) ≤ trQ ρ / ouModeDamping K M γ_lin 0 :=
    tsum_sineMode_sq_mul_ouModeVar_le hK hM hρ hdamp0 s y
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v_tot.coe_nonneg hv_le 25) hM50_nn

private noncomputable def driftTailConst50 : ℝ := 16 * (4 : ℝ) ^ 48

private lemma driftTailConst50_nonneg : 0 ≤ driftTailConst50 := by
  unfold driftTailConst50; positivity

private noncomputable def trQThreeFourthsConst : ℝ :=
  (3 / (8 * π ^ 2)) ^ (3 / 4 : ℝ) * ∑' k : ℕ, ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))

private lemma trQThreeFourthsConst_nonneg : 0 ≤ trQThreeFourthsConst := by
  unfold trQThreeFourthsConst
  exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)

private noncomputable def lateTailConst : ℝ :=
  driftTailConst50 * (∫ r : ℝ, r ^ 50 ∂(gaussianReal 0 1)) * (2 * trQThreeFourthsConst) ^ 25

private lemma lateTailConst_nonneg : 0 ≤ lateTailConst := by
  unfold lateTailConst
  have hM : 0 ≤ ∫ r : ℝ, r ^ 50 ∂(gaussianReal 0 1) :=
    integral_nonneg fun r ↦ Even.pow_nonneg (by decide) r
  have hC := trQThreeFourthsConst_nonneg
  have hD := driftTailConst50_nonneg
  positivity

private lemma spdeDriftFun_sub_linear_sq_le_pow_50 {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (γ K : ℝ) {m : ℝ} (hm : |m| ≤ 1 / 4) (z : ℝ) :
    (spdeDriftFun ε δ γ K (m + z) - spdeDriftFun 1 δ (γ + ε - 1) K (m + z)) ^ 2 ≤
      driftTailConst50 * ε⁻¹ ^ 2 * z ^ 50 := by
  have hD_nn := driftTailConst50_nonneg
  have hrhs_nn : 0 ≤ driftTailConst50 * ε⁻¹ ^ 2 * z ^ 50 :=
    mul_nonneg (by positivity) (Even.pow_nonneg (by decide) z)
  rcases le_or_gt |z| (1 / 4) with hz | hz
  · have hsum_le : |m + z| ≤ 1 - δ := by
      have htri := abs_add_le m z
      linarith
    have heq : spdeDriftFun ε δ γ K (m + z) - spdeDriftFun 1 δ (γ + ε - 1) K (m + z) = 0 := by
      rw [spdeDriftFun_eq_linear_of_abs_le hε hδ (by linarith) hsum_le, spdeDriftFun_apply,
        drift_one δ (γ + ε - 1) hδ]; ring
    rw [heq, zero_pow two_ne_zero]; exact hrhs_nn
  · have hdiff_eq : spdeDriftFun ε δ γ K (m + z) - spdeDriftFun 1 δ (γ + ε - 1) K (m + z) =
        uPotential ε δ (m + z) + ε * (m + z) := by
      rw [spdeDriftFun_apply, spdeDriftFun_apply, drift_apply, drift_one δ (γ + ε - 1) hδ]
      ring
    have hu0 : uPotential ε δ 0 = 0 := by
      have h := spdeDriftFun_zero ε δ γ K
      rw [spdeDriftFun_apply, drift_apply] at h; linarith
    have habs_u := abs_uPotential_sub_le hε hε1 hδ (m + z) 0
    rw [hu0, sub_zero, sub_zero] at habs_u
    have h1_le_inv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
    have habs_mz : |m + z| ≤ 2 * |z| := by linarith [abs_add_le m z]
    have habs_diff : |uPotential ε δ (m + z) + ε * (m + z)| ≤ 4 * ε⁻¹ * |z| := by
      calc |uPotential ε δ (m + z) + ε * (m + z)|
          ≤ |uPotential ε δ (m + z)| + |ε * (m + z)| := abs_add_le _ _
        _ ≤ ε⁻¹ * |m + z| + ε * |m + z| := by
            rw [abs_mul, abs_of_pos hε]; linarith
        _ = (ε⁻¹ + ε) * |m + z| := by ring
        _ ≤ (ε⁻¹ + 1) * (2 * |z|) :=
            mul_le_mul (by linarith : ε⁻¹ + ε ≤ ε⁻¹ + 1) habs_mz (abs_nonneg _) (by positivity)
        _ ≤ (2 * ε⁻¹) * (2 * |z|) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 4 * ε⁻¹ * |z| := by ring
    have hsq_diff : (uPotential ε δ (m + z) + ε * (m + z)) ^ 2 ≤ 16 * ε⁻¹ ^ 2 * z ^ 2 := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) habs_diff 2
      rw [sq_abs] at hp
      calc (uPotential ε δ (m + z) + ε * (m + z)) ^ 2
          ≤ (4 * ε⁻¹ * |z|) ^ 2 := hp
        _ = 16 * ε⁻¹ ^ 2 * |z| ^ 2 := by ring
        _ = 16 * ε⁻¹ ^ 2 * z ^ 2 := by rw [sq_abs]
    have h1_le_4z : 1 ≤ (4 * |z|) ^ 48 :=
      one_le_pow₀ (by linarith : (1 : ℝ) ≤ 4 * |z|)
    have hz48 : (4 * |z|) ^ 48 = (4 : ℝ) ^ 48 * z ^ 48 := by
      calc (4 * |z|) ^ 48 = (4 : ℝ) ^ 48 * (|z| ^ 2) ^ 24 := by ring
        _ = (4 : ℝ) ^ 48 * (z ^ 2) ^ 24 := by rw [sq_abs]
        _ = (4 : ℝ) ^ 48 * z ^ 48 := by ring
    rw [hdiff_eq]
    calc (uPotential ε δ (m + z) + ε * (m + z)) ^ 2
        ≤ (16 * ε⁻¹ ^ 2 * z ^ 2) * 1 := by linarith
      _ ≤ (16 * ε⁻¹ ^ 2 * z ^ 2) * (4 * |z|) ^ 48 :=
          mul_le_mul_of_nonneg_left h1_le_4z (by positivity)
      _ = driftTailConst50 * ε⁻¹ ^ 2 * z ^ 50 := by
          unfold driftTailConst50; rw [hz48]; ring

private lemma sineSeriesEval_sub_of_smooth {u v : StateSpace} (hu : IsSmoothDirichletState u)
    (hv : IsSmoothDirichletState v) :
    IsSmoothDirichletState (u - v) ∧
      ∀ x, sineSeriesEval (u - v) x = sineSeriesEval u x - sineSeriesEval v x := by
  have huv : IsSmoothDirichletState (u - v) := fun m ↦ by
    rw [sineBasis.inSpectralSpace_iff]
    have hu_m := (sineBasis.inSpectralSpace_iff dirichletEig (m : ℝ) u).mp (hu m)
    have hv_m := (sineBasis.inSpectralSpace_iff dirichletEig (m : ℝ) v).mp (hv m)
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (dirichletEig_nonneg k) _) (sq_nonneg _))
      (fun k ↦ ?_) ((hu_m.mul_left 2).add (hv_m.mul_left 2))
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply]
    have hsq : (sineBasis.repr u k - sineBasis.repr v k) ^ 2 ≤
        2 * (sineBasis.repr u k) ^ 2 + 2 * (sineBasis.repr v k) ^ 2 := by
      nlinarith [sq_nonneg (sineBasis.repr u k + sineBasis.repr v k)]
    calc (dirichletEig k) ^ (m : ℝ) * (sineBasis.repr u k - sineBasis.repr v k) ^ 2
        ≤ (dirichletEig k) ^ (m : ℝ) *
            (2 * (sineBasis.repr u k) ^ 2 + 2 * (sineBasis.repr v k) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (dirichletEig_nonneg k) _)
      _ = 2 * ((dirichletEig k) ^ (m : ℝ) * (sineBasis.repr u k) ^ 2) +
            2 * ((dirichletEig k) ^ (m : ℝ) * (sineBasis.repr v k) ^ 2) := by ring
  refine ⟨huv, fun x ↦ ?_⟩
  have he_uv := (contDiff_and_iterate_deriv_sineSeriesEval huv).2 0 x
  have he_u := (contDiff_and_iterate_deriv_sineSeriesEval hu).2 0 x
  have he_v := (contDiff_and_iterate_deriv_sineSeriesEval hv).2 0 x
  simp only [Function.iterate_zero, id_eq] at he_uv he_u he_v
  have hs_u : Summable fun k : ℕ ↦ sineBasis.repr u k * sineModeIterDeriv 0 k x := by
    have hs0 := (summable_and_tsum_abs_repr_mul_pow_le 0 (hu 1)).1
    simp only [pow_zero, mul_one] at hs0
    refine Summable.of_norm_bounded (hs0.mul_left (Real.sqrt 2)) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |sineBasis.repr u k| * |sineModeIterDeriv 0 k x|
        ≤ |sineBasis.repr u k| * (Real.sqrt 2 * 1) :=
          mul_le_mul_of_nonneg_left (by simpa using abs_sineModeIterDeriv_le 0 k x) (abs_nonneg _)
      _ = _ := by ring
  have hs_v : Summable fun k : ℕ ↦ sineBasis.repr v k * sineModeIterDeriv 0 k x := by
    have hs0 := (summable_and_tsum_abs_repr_mul_pow_le 0 (hv 1)).1
    simp only [pow_zero, mul_one] at hs0
    refine Summable.of_norm_bounded (hs0.mul_left (Real.sqrt 2)) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |sineBasis.repr v k| * |sineModeIterDeriv 0 k x|
        ≤ |sineBasis.repr v k| * (Real.sqrt 2 * 1) :=
          mul_le_mul_of_nonneg_left (by simpa using abs_sineModeIterDeriv_le 0 k x) (abs_nonneg _)
      _ = _ := by ring
  rw [he_uv, he_u, he_v, ← hs_u.tsum_sub hs_v]
  refine tsum_congr fun k ↦ ?_
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, sub_mul]

private lemma add_sq_le_two_sq_add_two_sq (a b : ℝ) :
    (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma sub_sq_le_two_sq_add_two_sq (a b : ℝ) :
    (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a + b)]

private lemma sq_le_two_sq_add_two_sub_sq (a b : ℝ) :
    a ^ 2 ≤ 2 * b ^ 2 + 2 * (a - b) ^ 2 := by
  nlinarith [sq_nonneg (2 * b - a)]

private lemma sineSeriesEval_sub_sq_le_agmon {u v : StateSpace}
    (hu : IsSmoothDirichletState u) (hv : IsSmoothDirichletState v)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) {α : ℝ} (hα : 0 < α) :
    (sineSeriesEval u x - sineSeriesEval v x) ^ 2 ≤
      α * ‖u - v‖ ^ 2 +
        α⁻¹ * (2 * (∫ y in (0 : ℝ)..1, (deriv (sineSeriesEval u) y) ^ 2) +
          2 * ∫ y in (0 : ℝ)..1, (deriv (sineSeriesEval v) y) ^ 2) := by
  obtain ⟨hsm_W, hw_eq⟩ := sineSeriesEval_sub_of_smooth hu hv
  have hw_cd : ContDiff ℝ 1 (sineSeriesEval (u - v)) :=
    (contDiff_and_iterate_deriv_sineSeriesEval hsm_W).1.of_le (by exact_mod_cast le_top)
  have hw0 : sineSeriesEval (u - v) 0 = 0 := by
    have h0_eval := (contDiff_and_iterate_deriv_sineSeriesEval hsm_W).2 0 0
    simp only [Function.iterate_zero, id_eq, sineModeIterDeriv_zero, mul_zero, Real.sin_zero,
      tsum_zero] at h0_eval
    exact h0_eval
  have hagmon := sq_le_two_mul_sqrt_integral_sq_mul_sqrt_integral_deriv_sq hw_cd hw0 hx
  rw [integral_sineSeriesEval_sq_eq_norm_sq hsm_W] at hagmon
  have hDw_le : ∫ y in (0 : ℝ)..1, (deriv (sineSeriesEval (u - v)) y) ^ 2 ≤
      2 * (∫ y in (0 : ℝ)..1, (deriv (sineSeriesEval u) y) ^ 2) +
        2 * ∫ y in (0 : ℝ)..1, (deriv (sineSeriesEval v) y) ^ 2 := by
    have hw_fun : sineSeriesEval (u - v) = fun y ↦ sineSeriesEval u y - sineSeriesEval v y :=
      funext hw_eq
    have hcd_u : ContDiff ℝ 1 (sineSeriesEval u) :=
      (contDiff_and_iterate_deriv_sineSeriesEval hu).1.of_le (by exact_mod_cast le_top)
    have hcd_v : ContDiff ℝ 1 (sineSeriesEval v) :=
      (contDiff_and_iterate_deriv_sineSeriesEval hv).1.of_le (by exact_mod_cast le_top)
    have hd_sub : ∀ y : ℝ, deriv (sineSeriesEval (u - v)) y =
        deriv (sineSeriesEval u) y - deriv (sineSeriesEval v) y := fun y ↦ by
      rw [hw_fun]
      exact ((hcd_u.differentiable one_ne_zero y).hasDerivAt.sub
        (hcd_v.differentiable one_ne_zero y).hasDerivAt).deriv
    have hiu : IntervalIntegrable (fun y ↦ 2 * (deriv (sineSeriesEval u) y) ^ 2) volume 0 1 :=
      (continuous_const.mul ((hcd_u.continuous_deriv le_rfl).pow 2)).intervalIntegrable 0 1
    have hiv : IntervalIntegrable (fun y ↦ 2 * (deriv (sineSeriesEval v) y) ^ 2) volume 0 1 :=
      (continuous_const.mul ((hcd_v.continuous_deriv le_rfl).pow 2)).intervalIntegrable 0 1
    calc ∫ y in (0 : ℝ)..1, (deriv (sineSeriesEval (u - v)) y) ^ 2
        ≤ ∫ y in (0 : ℝ)..1,
            (2 * (deriv (sineSeriesEval u) y) ^ 2 + 2 * (deriv (sineSeriesEval v) y) ^ 2) :=
          intervalIntegral.integral_mono_on zero_le_one
            (((hw_cd.continuous_deriv le_rfl).pow 2).intervalIntegrable (μ := volume) 0 1)
            (intervalIntegrable_fun_add hiu hiv) fun y _ ↦ by
              rw [hd_sub y]
              exact sub_sq_le_two_sq_add_two_sq _ _
      _ = 2 * (∫ y in (0 : ℝ)..1, (deriv (sineSeriesEval u) y) ^ 2) +
            2 * ∫ y in (0 : ℝ)..1, (deriv (sineSeriesEval v) y) ^ 2 := by
          rw [intervalIntegral.integral_add hiu hiv, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
  obtain ⟨B_val, hB_def⟩ : ∃ b : ℝ,
      (∫ y in (0 : ℝ)..1, (deriv (sineSeriesEval (u - v)) y) ^ 2) = b := ⟨_, rfl⟩
  rw [hB_def] at hagmon hDw_le
  have hB_nn : 0 ≤ B_val := by
    rw [← hB_def]; exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hyoung : 2 * Real.sqrt (‖u - v‖ ^ 2) * Real.sqrt B_val ≤ α * ‖u - v‖ ^ 2 + α⁻¹ * B_val := by
    have hsq : 0 ≤ (Real.sqrt α * Real.sqrt (‖u - v‖ ^ 2) -
        (Real.sqrt α)⁻¹ * Real.sqrt B_val) ^ 2 := sq_nonneg _
    have hs1 : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hα.le
    have hsA : (Real.sqrt (‖u - v‖ ^ 2)) ^ 2 = ‖u - v‖ ^ 2 := Real.sq_sqrt (sq_nonneg _)
    have hsB : (Real.sqrt B_val) ^ 2 = B_val := Real.sq_sqrt hB_nn
    have hsinv : ((Real.sqrt α)⁻¹) ^ 2 = α⁻¹ := by rw [inv_pow, hs1]
    have hmul1 : Real.sqrt α * (Real.sqrt α)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hα).ne'
    have hexp : (Real.sqrt α * Real.sqrt (‖u - v‖ ^ 2) -
        (Real.sqrt α)⁻¹ * Real.sqrt B_val) ^ 2 =
        α * ‖u - v‖ ^ 2 + α⁻¹ * B_val - 2 * Real.sqrt (‖u - v‖ ^ 2) * Real.sqrt B_val := by
      calc (Real.sqrt α * Real.sqrt (‖u - v‖ ^ 2) - (Real.sqrt α)⁻¹ * Real.sqrt B_val) ^ 2
          = (Real.sqrt α) ^ 2 * (Real.sqrt (‖u - v‖ ^ 2)) ^ 2 +
              ((Real.sqrt α)⁻¹) ^ 2 * (Real.sqrt B_val) ^ 2 -
              2 * (Real.sqrt α * (Real.sqrt α)⁻¹) *
                Real.sqrt (‖u - v‖ ^ 2) * Real.sqrt B_val := by ring
        _ = _ := by rw [hs1, hsA, hsinv, hsB, hmul1]; ring
    linarith only [hsq, hexp]
  rw [← hw_eq x]
  exact (hagmon.trans hyoung).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hDw_le (inv_nonneg.mpr hα.le)))

private lemma tendsto_pow_seven_mul_exp_neg_atTop :
    Tendsto (fun t : ℝ ↦ t ^ 7 * Real.exp (-t)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (8 : ℝ) ^ 8)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : t / 8 ≤ Real.exp (t / 8) := by linarith [Real.add_one_le_exp (t / 8)]
  have h8 : (t / 8) ^ 8 ≤ Real.exp t := by
    calc (t / 8) ^ 8 ≤ (Real.exp (t / 8)) ^ 8 := pow_le_pow_left₀ (by positivity) h1 8
      _ = Real.exp t := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_right h8 (Real.exp_pos (-t)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have heq : t ^ 7 * Real.exp (-t) = ((8 : ℝ) ^ 8 / t) * ((t / 8) ^ 8 * Real.exp (-t)) := by
    field_simp [ht.ne']
  rw [heq]
  exact mul_le_of_le_one_right (by positivity) hmul

private lemma norm_spdeDriftOp_le_explicit {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (γ K : ℝ) (u : StateSpace) :
    ‖spdeDriftOp ε δ γ K u‖ ≤ (2 * |K| + ε⁻¹ + |1 - γ|) * ‖u‖ := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let C : ℝ := 2 * |K| + ε⁻¹ + |1 - γ|
  have hC : 0 ≤ C := by positivity
  let w : StateSpace := spdeDriftOp ε δ γ K u
  let z : StateSpace := C • u
  have hw_sq : ‖w‖ ^ 2 = ∫ x, inner ℝ (w x) (w x) ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def w w]
  have hz_sq : ‖z‖ ^ 2 = ∫ x, inner ℝ (z x) (z x) ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def z z]
  have hsq_le : ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [hw_sq, hz_sq]
    refine integral_mono_ae (L2.integrable_inner w w) (L2.integrable_inner z z) ?_
    filter_upwards [spdeDriftOp_ae_eq hε hε1 hδ γ K u, Lp.coeFn_smul C u] with x hx1 hx2
    simp only [RCLike.inner_apply, conj_trivial]
    change w x * w x ≤ z x * z x
    rw [hx1, hx2, Pi.smul_apply, smul_eq_mul]
    have hpt : |spdeDriftFun ε δ γ K (u x)| ≤ C * |u x| := by
      rw [spdeDriftFun_apply]
      have h1 : |2 * K * u x| = 2 * |K| * |u x| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
      have h2 := abs_drift_sub_le (γ := γ) hε hε1 hδ (u x) 0
      rw [drift_zero, sub_zero, sub_zero] at h2
      calc |2 * K * u x + drift ε δ γ (u x)|
          ≤ |2 * K * u x| + |drift ε δ γ (u x)| := abs_add_le _ _
        _ ≤ 2 * |K| * |u x| + (ε⁻¹ + |1 - γ|) * |u x| := add_le_add h1.le h2
        _ = C * |u x| := by dsimp [C]; ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hpt 2
    rw [sq_abs, mul_pow, sq_abs] at hsq
    nlinarith
  have hle_norm : ‖w‖ ≤ ‖z‖ := le_of_sq_le_sq hsq_le (norm_nonneg z)
  simpa only [w, z, norm_smul, Real.norm_of_nonneg hC] using hle_norm

private lemma integral_norm_spdeMildSol_renorm_sub_linear_sq_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) (n : ℕ) [NeZero n]
    {u : ℝ → ℝ} (hu : IsCompactlySupportedSmooth01 u)
    {T : ℝ≥0} (h16 : (16 : ℝ) ≤ (T : ℝ))
    (hCu_T : 8 * (Real.sqrt 2 * ∑' k : ℕ,
      |sineBasis.repr (toStateSpaceOfCont u hu.contDiff.continuous) k|) + 4 ≤ (T : ℝ))
    {ε_T γ_T γ_lin K_T M_T : ℝ}
    (hε_eq : ε_T = 1 / (T : ℝ)) (hγ_eq : γ_T = (n : ℝ) ^ 2 * (T : ℝ))
    (hγ_lin_eq : γ_lin = γ_T + ε_T - 1)
    (hK_pos : 0 < K_T) (hK_le : K_T ≤ 1 / 8) (hM_pos : 0 < M_T)
    (hc2_X : c2Const ε_T γ_T K_T + 1 ≤ -(T : ℝ))
    (hc2_Z : c2Const 1 γ_lin K_T ≤ -(T : ℝ))
    (hdamp0_ge : (T : ℝ) / 2 ≤ ouModeDamping K_T M_T γ_lin 0)
    (htr_div : trQ ε_T / ouModeDamping K_T M_T γ_lin 0 ≤
      (2 * trQThreeFourthsConst) * (T : ℝ) ^ (-(1 / 4 : ℝ))) :
    let u₀ : StateSpace := toStateSpaceOfCont u hu.contDiff.continuous
    MemLp (fun ω ↦ spdeMildSol ε_T ε_T γ_T K_T M_T ε_T u₀ B T ω -
        spdeMildSol 1 ε_T γ_lin K_T M_T ε_T u₀ B T ω) 2 P ∧
      ∫ ω, ‖spdeMildSol ε_T ε_T γ_T K_T M_T ε_T u₀ B T ω -
          spdeMildSol 1 ε_T γ_lin K_T M_T ε_T u₀ B T ω‖ ^ 2 ∂P ≤
        (T : ℝ) * Real.exp (-(T : ℝ)) * (64 * (n : ℝ) ^ 4 * (T : ℝ) ^ 2 * (‖u₀‖ ^ 2 + 1)) +
          lateTailConst * (T : ℝ) ^ (-(17 / 4 : ℝ)) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  intro u₀
  have hu₀_sm : IsSmoothDirichletState u₀ := isSmoothDirichletState_toStateSpaceOfCont hu
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith only [h16]
  have hε_pos : 0 < ε_T := by rw [hε_eq]; exact div_pos one_pos hT_pos
  have hε_le2 : ε_T ≤ 1 / 2 := by
    rw [hε_eq, div_le_div_iff₀ hT_pos two_pos]; linarith only [h16]
  have hε_le1 : ε_T ≤ 1 := hε_le2.trans (by norm_num)
  have hc2_Z_nonpos : c2Const 1 γ_lin K_T ≤ 0 := by linarith only [hc2_Z, h16]
  have hdamp0_pos : 0 < ouModeDamping K_T M_T γ_lin 0 := by linarith only [hdamp0_ge, h16]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith
  obtain ⟨C_u, hCu_def⟩ : ∃ c : ℝ,
      Real.sqrt 2 * (∑' k : ℕ, |sineBasis.repr u₀ k|) = c := ⟨_, rfl⟩
  rw [hCu_def] at hCu_T
  have hCu_nn : 0 ≤ C_u := by
    rw [← hCu_def]; exact mul_nonneg (Real.sqrt_nonneg 2) (tsum_nonneg fun _ ↦ abs_nonneg _)
  let Z_sol : ℝ≥0 → Ω → StateSpace := fun s ω ↦ spdeMildSol 1 ε_T γ_lin K_T M_T ε_T u₀ B s ω
  let X_sol : Ω → StateSpace := spdeMildSol ε_T ε_T γ_T K_T M_T ε_T u₀ B T
  let F_s : ℝ → Ω → ℝ := fun s ω ↦
    Real.exp ((c2Const ε_T γ_T K_T + 1) * ((T : ℝ) - s)) *
      ‖spdeDriftOp ε_T ε_T γ_T K_T (Z_sol s.toNNReal ω) -
        spdeDriftOp 1 ε_T γ_lin K_T (Z_sol s.toNNReal ω)‖ ^ 2
  have hFs_cont : ∀ ω : Ω, Continuous fun s : ℝ ↦ F_s s ω := fun ω ↦ by
    have hZc :=
      (isMildSemilinearSolution_spdeMildSol 1 ε_T γ_lin hK_pos.le M_T ε_T u₀ B ω).continuous
    have hc1 := ((continuous_spdeDriftOp ε_T ε_T γ_T K_T).comp
      ((continuous_const (y := (0 : ℝ≥0))).prodMk continuous_id)).comp
        (hZc.comp continuous_real_toNNReal)
    have hc2 := ((continuous_spdeDriftOp 1 ε_T γ_lin K_T).comp
      ((continuous_const (y := (0 : ℝ≥0))).prodMk continuous_id)).comp
        (hZc.comp continuous_real_toNNReal)
    exact (by fun_prop : Continuous fun s : ℝ ↦
      Real.exp ((c2Const ε_T γ_T K_T + 1) * ((T : ℝ) - s))).mul ((hc1.sub hc2).norm.pow 2)
  have hearly_bd : ∀ s ∈ Icc (0 : ℝ) ((T : ℝ) - 1),
      Integrable (F_s s) P ∧
        ∫ ω, F_s s ω ∂P ≤
          Real.exp (-(T : ℝ)) * (64 * (n : ℝ) ^ 4 * (T : ℝ) ^ 2 * (‖u₀‖ ^ 2 + 1)) := by
    intro s hs
    have hexp_s :
        Real.exp ((c2Const ε_T γ_T K_T + 1) * ((T : ℝ) - s)) ≤ Real.exp (-(T : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hts : 1 ≤ (T : ℝ) - s := by linarith only [hs.2]
      nlinarith [hc2_X, h16, hts]
    obtain ⟨L_sum, hL_def⟩ : ∃ L : ℝ,
      (2 * |K_T| + ε_T⁻¹ + |1 - γ_T|) + (2 * |K_T| + 1⁻¹ + |1 - γ_lin|) = L := ⟨_, rfl⟩
    have hL_le : L_sum ≤ 8 * (n : ℝ) ^ 2 * (T : ℝ) := by
      rw [← hL_def, hγ_lin_eq, hε_eq, hγ_eq]
      have hinv_eq : (1 / (T : ℝ))⁻¹ = (T : ℝ) := by rw [one_div, inv_inv]
      have hnT : (T : ℝ) ≤ (n : ℝ) ^ 2 * (T : ℝ) := le_mul_of_one_le_left hT_pos.le hn_sq
      rw [hinv_eq, inv_one, abs_of_pos hK_pos,
        abs_of_nonpos (by linarith only [h16, hnT] : 1 - (n : ℝ) ^ 2 * (T : ℝ) ≤ 0),
        abs_of_nonpos (by linarith only [h16, hnT, hε_pos, hε_eq] :
          1 - ((n : ℝ) ^ 2 * (T : ℝ) + 1 / (T : ℝ) - 1) ≤ 0)]
      nlinarith [hK_le, h16, hn_sq]
    have hZs_bd := memLp_and_integral_norm_sq_spdeMildSol_le_c2 hB zero_lt_one le_rfl hε_pos
      γ_lin hK_pos.le M_T hε_pos u₀ s.toNNReal
    have hEZs : ∫ ω, ‖Z_sol s.toNNReal ω‖ ^ 2 ∂P ≤ ‖u₀‖ ^ 2 + 1 := by
      refine hZs_bd.2.trans ?_
      have he1 : Real.exp (c2Const 1 γ_lin K_T * (s.toNNReal : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc2_Z_nonpos s.toNNReal.coe_nonneg)
      have hint_exp : ∫ τ in (0 : ℝ)..(s.toNNReal : ℝ),
          Real.exp (c2Const 1 γ_lin K_T * ((s.toNNReal : ℝ) - τ)) ≤ 1 / (T : ℝ) := by
        obtain ⟨C_z, hCz_def⟩ : ∃ c : ℝ, c2Const 1 γ_lin K_T = c := ⟨_, rfl⟩
        rw [hCz_def]
        have hCz_neg : C_z < 0 := by linarith only [hc2_Z, hCz_def, h16]
        have hGd : ∀ τ ∈ uIcc (0 : ℝ) (s.toNNReal : ℝ),
            HasDerivAt (fun r : ℝ ↦ -C_z⁻¹ * Real.exp (C_z * ((s.toNNReal : ℝ) - r)))
              (Real.exp (C_z * ((s.toNNReal : ℝ) - τ))) τ := fun τ _ ↦ by
          have hd := ((((hasDerivAt_id τ).const_sub (s.toNNReal : ℝ)).const_mul C_z).exp).const_mul
            (-C_z⁻¹)
          dsimp only [id] at hd
          exact hd.congr_deriv (by
            have hcancel : -C_z⁻¹ * (C_z * -1) = 1 := by
              rw [mul_neg_one, mul_neg, neg_mul, neg_neg, inv_mul_cancel₀ hCz_neg.ne]
            calc -C_z⁻¹ * (Real.exp (C_z * ((s.toNNReal : ℝ) - τ)) * (C_z * -1))
                = (-C_z⁻¹ * (C_z * -1)) * Real.exp (C_z * ((s.toNNReal : ℝ) - τ)) := by ring
              _ = Real.exp (C_z * ((s.toNNReal : ℝ) - τ)) := by rw [hcancel, one_mul])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd
          ((by fun_prop : Continuous fun τ : ℝ ↦
            Real.exp (C_z * ((s.toNNReal : ℝ) - τ))).intervalIntegrable _ _)]
        rw [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
        have hpos_e : 0 < Real.exp (C_z * (s.toNNReal : ℝ)) := Real.exp_pos _
        have hle_inv : -C_z⁻¹ ≤ 1 / (T : ℝ) := by
          rw [neg_inv, ← one_div]
          exact one_div_le_one_div_of_le hT_pos (by linarith only [hc2_Z, hCz_def])
        have h1 : -C_z⁻¹ - -C_z⁻¹ * Real.exp (C_z * (s.toNNReal : ℝ)) ≤ -C_z⁻¹ := by
          have hnn_inv : 0 ≤ -C_z⁻¹ := neg_nonneg.mpr (inv_nonpos.mpr hCz_neg.le)
          nlinarith
        linarith only [hle_inv, h1]
      have htr_prod : trQ ε_T * (1 / (T : ℝ)) ≤ 1 := by
        have hbd12 := trQ_le hε_pos
        have heq12 : (1 / (12 * ε_T)) * (1 / (T : ℝ)) = 1 / 12 := by
          rw [hε_eq]; field_simp [hT_pos.ne']
        calc trQ ε_T * (1 / (T : ℝ)) ≤ (1 / (12 * ε_T)) * (1 / (T : ℝ)) :=
              mul_le_mul_of_nonneg_right hbd12 (by positivity)
          _ ≤ 1 := by rw [heq12]; norm_num
      have htr_nn : 0 ≤ trQ ε_T := by rw [trQ_def]; exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le
      calc ‖u₀‖ ^ 2 * Real.exp (c2Const 1 γ_lin K_T * (s.toNNReal : ℝ)) +
            trQ ε_T * ∫ τ in (0 : ℝ)..(s.toNNReal : ℝ),
              Real.exp (c2Const 1 γ_lin K_T * ((s.toNNReal : ℝ) - τ))
          ≤ ‖u₀‖ ^ 2 * 1 + trQ ε_T * (1 / (T : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left he1 (sq_nonneg _))
              (mul_le_mul_of_nonneg_left hint_exp htr_nn)
        _ ≤ ‖u₀‖ ^ 2 + 1 := by linarith only [htr_prod]
    have hpt_ω : ∀ ω : Ω, F_s s ω ≤
        Real.exp (-(T : ℝ)) * (64 * (n : ℝ) ^ 4 * (T : ℝ) ^ 2 * ‖Z_sol s.toNNReal ω‖ ^ 2) :=
      fun ω ↦ by
        dsimp only [F_s]
        have hd1 := norm_spdeDriftOp_le_explicit hε_pos hε_le1 hε_pos γ_T K_T
          (Z_sol s.toNNReal ω)
        have hd2 := norm_spdeDriftOp_le_explicit zero_lt_one le_rfl hε_pos γ_lin K_T
          (Z_sol s.toNNReal ω)
        have hnorm_le : ‖spdeDriftOp ε_T ε_T γ_T K_T (Z_sol s.toNNReal ω) -
            spdeDriftOp 1 ε_T γ_lin K_T (Z_sol s.toNNReal ω)‖ ≤
            (8 * (n : ℝ) ^ 2 * (T : ℝ)) * ‖Z_sol s.toNNReal ω‖ := by
          calc ‖spdeDriftOp ε_T ε_T γ_T K_T (Z_sol s.toNNReal ω) -
                spdeDriftOp 1 ε_T γ_lin K_T (Z_sol s.toNNReal ω)‖
              ≤ ‖spdeDriftOp ε_T ε_T γ_T K_T (Z_sol s.toNNReal ω)‖ +
                  ‖spdeDriftOp 1 ε_T γ_lin K_T (Z_sol s.toNNReal ω)‖ := norm_sub_le _ _
            _ ≤ ((2 * |K_T| + ε_T⁻¹ + |1 - γ_T|) + (2 * |K_T| + 1⁻¹ + |1 - γ_lin|)) *
                  ‖Z_sol s.toNNReal ω‖ := by
                rw [add_mul]; exact add_le_add hd1 hd2
            _ = L_sum * ‖Z_sol s.toNNReal ω‖ := by rw [hL_def]
            _ ≤ (8 * (n : ℝ) ^ 2 * (T : ℝ)) * ‖Z_sol s.toNNReal ω‖ :=
                mul_le_mul_of_nonneg_right hL_le (norm_nonneg _)
        have hsq_le : ‖spdeDriftOp ε_T ε_T γ_T K_T (Z_sol s.toNNReal ω) -
            spdeDriftOp 1 ε_T γ_lin K_T (Z_sol s.toNNReal ω)‖ ^ 2 ≤
            64 * (n : ℝ) ^ 4 * (T : ℝ) ^ 2 * ‖Z_sol s.toNNReal ω‖ ^ 2 := by
          calc _ ≤ ((8 * (n : ℝ) ^ 2 * (T : ℝ)) * ‖Z_sol s.toNNReal ω‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
            _ = _ := by ring
        exact mul_le_mul hexp_s hsq_le (sq_nonneg _) (Real.exp_pos _).le
    have hFs_meas : AEStronglyMeasurable (F_s s) P := by
      have hc1 := (continuous_spdeDriftOp ε_T ε_T γ_T K_T).comp
        ((continuous_const (y := (0 : ℝ≥0))).prodMk continuous_id)
      have hc2 := (continuous_spdeDriftOp 1 ε_T γ_lin K_T).comp
        ((continuous_const (y := (0 : ℝ≥0))).prodMk continuous_id)
      exact (((hc1.sub hc2).norm.pow 2).comp_aestronglyMeasurable
        hZs_bd.1.aestronglyMeasurable).const_mul _
    have hdom_int := (hZs_bd.1.norm.integrable_sq.const_mul
      (64 * (n : ℝ) ^ 4 * (T : ℝ) ^ 2)).const_mul (Real.exp (-(T : ℝ)))
    have hFs_int : Integrable (F_s s) P :=
      hdom_int.mono' hFs_meas (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
        exact hpt_ω ω)
    refine ⟨hFs_int, (integral_mono hFs_int hdom_int hpt_ω).trans ?_⟩
    rw [integral_const_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hEZs (by positivity)) (Real.exp_pos _).le
  have hlate_bd : ∀ s ∈ Icc ((T : ℝ) - 1) (T : ℝ),
      Integrable (F_s s) P ∧
        ∫ ω, F_s s ω ∂P ≤ lateTailConst * (T : ℝ) ^ (-(17 / 4 : ℝ)) := by
    intro s hs
    have hs_pos : (0 : ℝ) < s := by linarith only [hs.1, h16]
    have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs_pos.le
    have hexp_s1 : Real.exp ((c2Const ε_T γ_T K_T + 1) * ((T : ℝ) - s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (by linarith only [hc2_X, h16]) (sub_nonneg.mpr hs.2))
    let g_diff : ℝ → ℝ := fun r ↦
      spdeDriftFun ε_T ε_T γ_T K_T r - spdeDriftFun 1 ε_T γ_lin K_T r
    have hg_cont : Continuous g_diff := by
      have hg_eq : g_diff = fun r ↦
          (2 * K_T * r + drift ε_T ε_T γ_T r) - (2 * K_T * r + drift 1 ε_T γ_lin r) :=
        funext fun r ↦ by dsimp only [g_diff]; rw [spdeDriftFun_apply, spdeDriftFun_apply]
      rw [hg_eq]
      exact (((continuous_const.mul continuous_id).add
        (contDiff_drift (n := 1) hε_pos.ne' hε_pos).continuous).sub
        ((continuous_const.mul continuous_id).add
          (contDiff_drift (n := 1) one_ne_zero hε_pos).continuous))
    let G_y : ℝ → Ω → ℝ := fun y ω ↦
      (g_diff (spdePointwise 1 ε_T γ_lin K_T M_T ε_T u₀ B s.toNNReal ω y)) ^ 2
    have hGy_cont : ∀ᵐ ω ∂P, ContinuousOn (fun y ↦ G_y y ω) (Icc (0 : ℝ) 1) := by
      filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
      have hsm := isSmoothDirichletState_spdeMildSol zero_lt_one le_rfl hε_pos γ_lin hK_pos
        hM_pos.ne' hε_pos hu₀_sm hω s.toNNReal
      exact ((hg_cont.comp (contDiff_and_iterate_deriv_sineSeriesEval hsm).1.continuous).pow
        2).continuousOn
    have hGy_bd : ∀ y ∈ Icc (0 : ℝ) 1,
        Integrable (G_y y) P ∧
          ∫ ω, G_y y ω ∂P ≤ lateTailConst * (T : ℝ) ^ (-(17 / 4 : ℝ)) := by
      intro y hy
      obtain ⟨h50_int, h50_le⟩ := integral_pow_50_spdePointwise_one_zero_le hB hε_pos hK_pos
        hM_pos.ne' hε_pos hdamp0_pos s.toNNReal y
      let m_sy : ℝ := ∑' k : ℕ,
        Real.exp (-ouModeDamping K_T M_T γ_lin k * (s.toNNReal : ℝ)) * sineBasis.repr u₀ k *
          sineModeIterDeriv 0 k y
      have hm_sy_le : |m_sy| ≤ 1 / 4 := by
        have habs : |m_sy| ≤ Real.exp (-ouModeDamping K_T M_T γ_lin 0 * s) * C_u := by
          have h0 := abs_det_mean_le hK_pos M_T γ_lin hu₀_sm s.toNNReal y
          change |m_sy| ≤ Real.exp (-ouModeDamping K_T M_T γ_lin 0 * (s.toNNReal : ℝ)) *
            (Real.sqrt 2 * ∑' k : ℕ, |sineBasis.repr u₀ k|) at h0
          rwa [hs_coe, hCu_def] at h0
        have hprod_ge : (T : ℝ) ≤ ouModeDamping K_T M_T γ_lin 0 * s := by
          have hs_ge : (T : ℝ) / 2 ≤ s := by linarith only [hs.1, h16]
          have hm := mul_le_mul hdamp0_ge hs_ge (by positivity) hdamp0_pos.le
          nlinarith [h16]
        have hexp_inv : Real.exp (-ouModeDamping K_T M_T γ_lin 0 * s) * C_u ≤ 1 / 4 := by
          have he1 : Real.exp (-ouModeDamping K_T M_T γ_lin 0 * s) ≤ Real.exp (-(T : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith only [hprod_ge])
          have he2 : Real.exp (-(T : ℝ)) ≤ 1 / (T : ℝ) := by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ hT_pos (by linarith [Real.add_one_le_exp (T : ℝ)])
          calc Real.exp (-ouModeDamping K_T M_T γ_lin 0 * s) * C_u
              ≤ (1 / (T : ℝ)) * C_u := mul_le_mul_of_nonneg_right (he1.trans he2) hCu_nn
            _ = C_u / (T : ℝ) := one_div_mul_eq_div _ _
            _ ≤ 1 / 4 := (div_le_div_iff₀ hT_pos (by norm_num)).mpr
                (by linarith only [hCu_T, hCu_nn])
        exact habs.trans hexp_inv
      have hGy_meas : AEStronglyMeasurable (G_y y) P := by
        have hZ_y := memLp_spdePointwise_two hB zero_lt_one le_rfl hε_pos γ_lin hK_pos
          hM_pos.ne' hε_pos hc2_Z_nonpos hu s.toNNReal hy
        exact ((hg_cont.pow 2).comp_aestronglyMeasurable hZ_y.aestronglyMeasurable)
      have hae_pt : ∀ᵐ ω ∂P, G_y y ω ≤
          (driftTailConst50 * (T : ℝ) ^ 2) *
            (spdePointwise 1 ε_T γ_lin K_T M_T ε_T 0 B s.toNNReal ω y) ^ 50 := by
        filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
        have hd := spdePointwise_one_decomp_of_good hε_pos γ_lin hK_pos hM_pos.ne' hε_pos
          hu₀_sm hω s.toNNReal y
        dsimp only [G_y, g_diff]
        rw [hd]
        change (spdeDriftFun ε_T ε_T γ_T K_T
            (m_sy + spdePointwise 1 ε_T γ_lin K_T M_T ε_T 0 B s.toNNReal ω y) -
          spdeDriftFun 1 ε_T γ_lin K_T
            (m_sy + spdePointwise 1 ε_T γ_lin K_T M_T ε_T 0 B s.toNNReal ω y)) ^ 2 ≤ _
        rw [hγ_lin_eq]
        have hbd := spdeDriftFun_sub_linear_sq_le_pow_50 hε_pos hε_le1 hε_pos hε_le2
          γ_T K_T hm_sy_le (spdePointwise 1 ε_T γ_lin K_T M_T ε_T 0 B s.toNNReal ω y)
        rw [← hγ_lin_eq] at hbd ⊢
        have hinv_T : ε_T⁻¹ = (T : ℝ) := by rw [hε_eq, one_div, inv_inv]
        rw [hinv_T] at hbd
        exact hbd
      have hdom_int := h50_int.const_mul (driftTailConst50 * (T : ℝ) ^ 2)
      have hGy_int : Integrable (G_y y) P :=
        hdom_int.mono' hGy_meas (hae_pt.mono fun ω hω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hω)
      refine ⟨hGy_int, (integral_mono_ae hGy_int hdom_int hae_pt).trans ?_⟩
      rw [integral_const_mul]
      have hpow25 : (trQ ε_T / ouModeDamping K_T M_T γ_lin 0) ^ 25 ≤
          (2 * trQThreeFourthsConst) ^ 25 * (T : ℝ) ^ (-(25 / 4 : ℝ)) := by
        have hnn : 0 ≤ trQ ε_T / ouModeDamping K_T M_T γ_lin 0 :=
          div_nonneg (by rw [trQ_def]; exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le) hdamp0_pos.le
        calc (trQ ε_T / ouModeDamping K_T M_T γ_lin 0) ^ 25
            ≤ ((2 * trQThreeFourthsConst) * (T : ℝ) ^ (-(1 / 4 : ℝ))) ^ 25 :=
              pow_le_pow_left₀ hnn htr_div 25
          _ = (2 * trQThreeFourthsConst) ^ 25 * ((T : ℝ) ^ (-(1 / 4 : ℝ))) ^ (25 : ℕ) := by ring
          _ = (2 * trQThreeFourthsConst) ^ 25 * (T : ℝ) ^ (-(25 / 4 : ℝ)) := by
              rw [← Real.rpow_mul_natCast hT_pos.le]; norm_num
      have hrpow_comb :
          (T : ℝ) ^ 2 * (T : ℝ) ^ (-(25 / 4 : ℝ)) = (T : ℝ) ^ (-(17 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast (T : ℝ) 2, ← Real.rpow_add hT_pos]; norm_num
      have hM50_nn : 0 ≤ ∫ r : ℝ, r ^ 50 ∂(gaussianReal 0 1) :=
        integral_nonneg fun r ↦ Even.pow_nonneg (by decide) r
      have hD_nn := driftTailConst50_nonneg
      calc (driftTailConst50 * (T : ℝ) ^ 2) *
            ∫ ω, (spdePointwise 1 ε_T γ_lin K_T M_T ε_T 0 B s.toNNReal ω y) ^ 50 ∂P
          ≤ (driftTailConst50 * (T : ℝ) ^ 2) *
              (((2 * trQThreeFourthsConst) ^ 25 * (T : ℝ) ^ (-(25 / 4 : ℝ))) *
                ∫ r : ℝ, r ^ 50 ∂(gaussianReal 0 1)) :=
            mul_le_mul_of_nonneg_left
              (h50_le.trans (mul_le_mul_of_nonneg_right hpow25 hM50_nn)) (by positivity)
        _ = lateTailConst * ((T : ℝ) ^ 2 * (T : ℝ) ^ (-(25 / 4 : ℝ))) := by
            unfold lateTailConst; ring
        _ = lateTailConst * (T : ℝ) ^ (-(17 / 4 : ℝ)) := by rw [hrpow_comb]
    obtain ⟨hint_Gy, hbd_Gy⟩ := integral_intervalIntegral_le_of_forall zero_le_one
      (fun _ _ _ ↦ sq_nonneg _) hGy_cont hGy_bd
    rw [sub_zero, one_mul] at hbd_Gy
    have hae_norm_eq : ∀ᵐ ω ∂P,
        ‖spdeDriftOp ε_T ε_T γ_T K_T (Z_sol s.toNNReal ω) -
          spdeDriftOp 1 ε_T γ_lin K_T (Z_sol s.toNNReal ω)‖ ^ 2 =
          ∫ y in (0 : ℝ)..1, G_y y ω := by
      filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
      have hsm := isSmoothDirichletState_spdeMildSol zero_lt_one le_rfl hε_pos γ_lin hK_pos
        hM_pos.ne' hε_pos hu₀_sm hω s.toNNReal
      let w_op : StateSpace := spdeDriftOp ε_T ε_T γ_T K_T (Z_sol s.toNNReal ω) -
        spdeDriftOp 1 ε_T γ_lin K_T (Z_sol s.toNNReal ω)
      rw [← real_inner_self_eq_norm_sq, L2.inner_def w_op w_op,
        intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (spdeDriftOp ε_T ε_T γ_T K_T (Z_sol s.toNNReal ω))
        (spdeDriftOp 1 ε_T γ_lin K_T (Z_sol s.toNNReal ω)),
        spdeDriftOp_ae_eq hε_pos hε_le1 hε_pos γ_T K_T (Z_sol s.toNNReal ω),
        spdeDriftOp_ae_eq zero_lt_one le_rfl hε_pos γ_lin K_T (Z_sol s.toNNReal ω),
        sineSeriesEval_ae_eq (hsm 1)] with y hsub h1 h2 hsine
      simp only [RCLike.inner_apply, conj_trivial]
      change w_op y * w_op y = _
      rw [hsub, Pi.sub_apply, h1, h2, ← hsine, ← sq]
    have hFs_meas : AEStronglyMeasurable (F_s s) P := by
      have hZs_lp := (memLp_and_integral_norm_sq_spdeMildSol_le_c2 hB zero_lt_one le_rfl hε_pos
        γ_lin hK_pos.le M_T hε_pos u₀ s.toNNReal).1
      have hc1 := (continuous_spdeDriftOp ε_T ε_T γ_T K_T).comp
        ((continuous_const (y := (0 : ℝ≥0))).prodMk continuous_id)
      have hc2 := (continuous_spdeDriftOp 1 ε_T γ_lin K_T).comp
        ((continuous_const (y := (0 : ℝ≥0))).prodMk continuous_id)
      exact (((hc1.sub hc2).norm.pow 2).comp_aestronglyMeasurable
        hZs_lp.aestronglyMeasurable).const_mul _
    have hae_Fs_le : ∀ᵐ ω ∂P, F_s s ω ≤ ∫ y in (0 : ℝ)..1, G_y y ω := by
      filter_upwards [hae_norm_eq] with ω hω
      dsimp only [F_s]; rw [hω]
      exact mul_le_of_le_one_left
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _) hexp_s1
    have hFs_int : Integrable (F_s s) P :=
      hint_Gy.mono' hFs_meas (hae_Fs_le.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
        exact hω)
    exact ⟨hFs_int, (integral_mono_ae hFs_int hint_Gy hae_Fs_le).trans hbd_Gy⟩
  obtain ⟨hint_early, hbd_early⟩ := integral_intervalIntegral_le_of_forall (by linarith only [h16])
    (fun _ _ _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (Eventually.of_forall fun ω ↦ (hFs_cont ω).continuousOn) hearly_bd
  obtain ⟨hint_late, hbd_late⟩ := integral_intervalIntegral_le_of_forall (by linarith)
    (fun _ _ _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (Eventually.of_forall fun ω ↦ (hFs_cont ω).continuousOn) hlate_bd
  have hXZ_lp : MemLp (fun ω ↦ X_sol ω - Z_sol T ω) 2 P :=
    (memLp_and_integral_norm_sq_spdeMildSol_le_c2 hB hε_pos hε_le1 hε_pos γ_T hK_pos.le M_T
      hε_pos u₀ T).1.sub
      (memLp_and_integral_norm_sq_spdeMildSol_le_c2 hB zero_lt_one le_rfl hε_pos γ_lin hK_pos.le
        M_T hε_pos u₀ T).1
  refine ⟨hXZ_lp, ?_⟩
  have hpt_duhamel : ∀ ω : Ω, ‖X_sol ω - Z_sol T ω‖ ^ 2 ≤
      (∫ s in (0 : ℝ)..((T : ℝ) - 1), F_s s ω) +
        ∫ s in ((T : ℝ) - 1)..(T : ℝ), F_s s ω :=
    fun ω ↦ by
      have h1 := norm_spdeMildSol_sub_linear_sq_le hε_pos hε_le1 hε_pos γ_T hK_pos.le
        M_T ε_T u₀ B ω T
      dsimp only at h1
      rw [← hγ_lin_eq] at h1
      change ‖X_sol ω - Z_sol T ω‖ ^ 2 ≤ ∫ s in (0 : ℝ)..(T : ℝ), F_s s ω at h1
      have hadj := (intervalIntegral.integral_add_adjacent_intervals
        ((hFs_cont ω).intervalIntegrable (μ := volume) 0 ((T : ℝ) - 1))
        ((hFs_cont ω).intervalIntegrable (μ := volume) ((T : ℝ) - 1) (T : ℝ))).symm
      exact h1.trans_eq hadj
  refine (integral_mono hXZ_lp.norm.integrable_sq (integrable_fun_add hint_early hint_late)
    hpt_duhamel).trans ?_
  rw [integral_add hint_early hint_late]
  have hsub1 : (T : ℝ) - 1 - 0 ≤ (T : ℝ) := by linarith
  have hearly' : ((T : ℝ) - 1 - 0) *
      (Real.exp (-(T : ℝ)) * (64 * (n : ℝ) ^ 4 * (T : ℝ) ^ 2 * (‖u₀‖ ^ 2 + 1))) ≤
      (T : ℝ) * Real.exp (-(T : ℝ)) *
        (64 * (n : ℝ) ^ 4 * (T : ℝ) ^ 2 * (‖u₀‖ ^ 2 + 1)) := by
    calc _ ≤ (T : ℝ) *
          (Real.exp (-(T : ℝ)) * (64 * (n : ℝ) ^ 4 * (T : ℝ) ^ 2 * (‖u₀‖ ^ 2 + 1))) :=
          mul_le_mul_of_nonneg_right hsub1 (by positivity)
      _ = _ := by ring
  have hlate' : ((T : ℝ) - ((T : ℝ) - 1)) * (lateTailConst * (T : ℝ) ^ (-(17 / 4 : ℝ))) =
      lateTailConst * (T : ℝ) ^ (-(17 / 4 : ℝ)) := by ring
  exact add_le_add (hbd_early.trans hearly') (hbd_late.trans_eq hlate')

private lemma tendsto_integral_spdeLatticeRenorm_sq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) (n : ℕ) [NeZero n] {κ : ℝ} (hκ : 0 < κ)
    {u : ℝ → ℝ} (hu : IsCompactlySupportedSmooth01 u) (l : ℤ) :
    (∃ T₀ : ℝ≥0, ∀ T ≥ T₀, MemLp (spdeLatticeRenorm n κ u hu B l T) 2 P) ∧
      Tendsto (fun T : ℝ≥0 ↦ ∫ ω, (spdeLatticeRenorm n κ u hu B l T ω) ^ 2 ∂P) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let u₀ : StateSpace := toStateSpaceOfCont u hu.contDiff.continuous
  have hu₀_sm : IsSmoothDirichletState u₀ := isSmoothDirichletState_toStateSpaceOfCont hu
  obtain ⟨C_u, hCu_def⟩ : ∃ c : ℝ,
      Real.sqrt 2 * (∑' k : ℕ, |sineBasis.repr u₀ k|) = c := ⟨_, rfl⟩
  have hCu_nn : 0 ≤ C_u := by
    rw [← hCu_def]; exact mul_nonneg (Real.sqrt_nonneg 2) (tsum_nonneg fun _ ↦ abs_nonneg _)
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith
  have ht_rpow : Tendsto (fun t : ℝ ↦ t ^ (-κ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hκ
  obtain ⟨R_k, hR_k⟩ := eventually_atTop.mp
    (ht_rpow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  let R_all : ℝ := max (max 16 R_k) (max (((|(l : ℝ)| + 1) ^ 3)) (8 * C_u + 4))
  let T₀ : ℝ≥0 := R_all.toNNReal + 1
  have hT_props : ∀ T : ℝ≥0, T₀ ≤ T →
      (16 : ℝ) ≤ (T : ℝ) ∧ (T : ℝ) ^ (-κ) ≤ 1 / 8 ∧
      (((l : ℝ) + (T : ℝ) ^ (1 / 3 : ℝ)) / (2 * (T : ℝ) ^ (1 / 3 : ℝ))) ∈ Icc (0 : ℝ) 1 ∧
      8 * C_u + 4 ≤ (T : ℝ) := fun T hT ↦ by
    have hR_pos : 0 ≤ R_all :=
      (le_trans (by norm_num : (0 : ℝ) ≤ 16) (le_max_left 16 R_k)).trans (le_max_left _ _)
    have hTR : R_all < (T : ℝ) := by
      have h1 : (T₀ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      dsimp only [T₀] at h1
      rw [NNReal.coe_add, Real.coe_toNNReal R_all hR_pos, NNReal.coe_one] at h1
      linarith
    have h16 : (16 : ℝ) ≤ (T : ℝ) :=
      ((le_max_left 16 R_k).trans (le_max_left _ _)).trans hTR.le
    have hRk : R_k ≤ (T : ℝ) :=
      ((le_max_right 16 R_k).trans (le_max_left _ _)).trans hTR.le
    have hpow_le : (T : ℝ) ^ (-κ) ≤ 1 / 8 := (hR_k (T : ℝ) hRk).le
    have hCu_T : 8 * C_u + 4 ≤ (T : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hTR.le
    have hl_cube : (|(l : ℝ)| + 1) ^ 3 ≤ (T : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hTR.le
    have hl_rpow : |(l : ℝ)| + 1 ≤ (T : ℝ) ^ (1 / 3 : ℝ) := by
      have habs_nn : 0 ≤ |(l : ℝ)| + 1 := by positivity
      have h3 : (((|(l : ℝ)| + 1) ^ (3 : ℕ) : ℝ)) ^ (1 / 3 : ℝ) = |(l : ℝ)| + 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul habs_nn]
        norm_num
      rw [← h3]
      exact Real.rpow_le_rpow (by positivity) hl_cube (by positivity)
    have hM_pos : 0 < (T : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith only [h16]) _
    have hl_abs : -(T : ℝ) ^ (1 / 3 : ℝ) ≤ (l : ℝ) ∧ (l : ℝ) ≤ (T : ℝ) ^ (1 / 3 : ℝ) :=
      ⟨by linarith [neg_le_abs (l : ℝ)], by linarith [le_abs_self (l : ℝ)]⟩
    refine ⟨h16, hpow_le, ⟨div_nonneg (by linarith only [hl_abs.1]) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith only [hl_abs.2])⟩, hCu_T⟩
  have hmem_ev : ∀ T ≥ T₀, MemLp (spdeLatticeRenorm n κ u hu B l T) 2 P := fun T hT ↦ by
    obtain ⟨h16, hK_le, hx_mem, _⟩ := hT_props T hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith only [h16]
    have hinv_pos : 0 < 1 / (T : ℝ) := div_pos one_pos hT_pos
    have hinv_le : 1 / (T : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith only [h16]) hT_pos.le
    have hK_pos : 0 < (T : ℝ) ^ (-κ) := Real.rpow_pos_of_pos hT_pos _
    have hM_pos : 0 < (T : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hT_pos _
    have hc2 : c2Const (1 / (T : ℝ)) ((n : ℝ) ^ 2 * (T : ℝ)) ((T : ℝ) ^ (-κ)) ≤ 0 := by
      rw [c2Const_def]
      have hnT : (T : ℝ) ≤ (n : ℝ) ^ 2 * (T : ℝ) := le_mul_of_one_le_left hT_pos.le hn_sq
      linarith only [h16, hK_le, hnT, hinv_pos]
    exact memLp_spdePointwise_two hB hinv_pos hinv_le hinv_pos ((n : ℝ) ^ 2 * (T : ℝ))
      hK_pos hM_pos.ne' hinv_pos hc2 hu T hx_mem
  refine ⟨⟨T₀, hmem_ev⟩, ?_⟩
  obtain ⟨Du, hDu_def⟩ : ∃ d : ℝ, (∫ x in (0 : ℝ)..1, (deriv u x) ^ 2) = d := ⟨_, rfl⟩
  have hDu_nn : 0 ≤ Du := by
    rw [← hDu_def]; exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  obtain ⟨C_exp_coef, hCexp_def⟩ : ∃ c : ℝ, 128 * (n : ℝ) ^ 4 * (‖u₀‖ ^ 2 + 1) = c := ⟨_, rfl⟩
  obtain ⟨C_alg_coef, hCalg_def⟩ : ∃ c : ℝ,
      8 * trQThreeFourthsConst + 2 * lateTailConst + 8 * Du + 8 = c := ⟨_, rfl⟩
  have hB_tend : Tendsto (fun T : ℝ≥0 ↦
      4 * C_u ^ 2 * Real.exp (-(T : ℝ)) + C_exp_coef * ((T : ℝ) ^ 7 * Real.exp (-(T : ℝ))) +
        C_alg_coef * (T : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦
        4 * C_u ^ 2 * Real.exp (-t) + C_exp_coef * (t ^ 7 * Real.exp (-t)) +
          C_alg_coef * t ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have hrpow0 : Tendsto (fun t : ℝ ↦ t ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)
      simpa using ((hexp0.const_mul (4 * C_u ^ 2)).add
        (tendsto_pow_seven_mul_exp_neg_atTop.const_mul C_exp_coef)).add
        (hrpow0.const_mul C_alg_coef)
    exact h1.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  refine squeeze_zero_norm' ?_ hB_tend
  filter_upwards [eventually_ge_atTop T₀] with T hT
  obtain ⟨h16, hK_le, hx_mem, hCu_T⟩ := hT_props T hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith only [h16]
  obtain ⟨ε_T, hε_def⟩ : ∃ e : ℝ, 1 / (T : ℝ) = e := ⟨_, rfl⟩
  obtain ⟨γ_T, hγ_def⟩ : ∃ g : ℝ, (n : ℝ) ^ 2 * (T : ℝ) = g := ⟨_, rfl⟩
  obtain ⟨γ_lin, hγ_lin_def⟩ : ∃ gl : ℝ, γ_T + ε_T - 1 = gl := ⟨_, rfl⟩
  obtain ⟨K_T, hK_def⟩ : ∃ k : ℝ, (T : ℝ) ^ (-κ) = k := ⟨_, rfl⟩
  obtain ⟨M_T, hM_def⟩ : ∃ m : ℝ, (T : ℝ) ^ (1 / 3 : ℝ) = m := ⟨_, rfl⟩
  obtain ⟨x_T, hx_def⟩ : ∃ x : ℝ, ((l : ℝ) + M_T) / (2 * M_T) = x := ⟨_, rfl⟩
  rw [hK_def] at hK_le
  rw [hM_def, hx_def] at hx_mem
  have hε_pos : 0 < ε_T := by rw [← hε_def]; exact div_pos one_pos hT_pos
  have hε_le2 : ε_T ≤ 1 / 2 := by
    rw [← hε_def, div_le_div_iff₀ hT_pos two_pos]; linarith only [h16]
  have hε_le1 : ε_T ≤ 1 := hε_le2.trans (by norm_num)
  have hK_pos : 0 < K_T := by rw [← hK_def]; exact Real.rpow_pos_of_pos hT_pos _
  have hM_pos : 0 < M_T := by rw [← hM_def]; exact Real.rpow_pos_of_pos hT_pos _
  have hnT : (T : ℝ) ≤ γ_T := by rw [← hγ_def]; exact le_mul_of_one_le_left hT_pos.le hn_sq
  have hc2_X : c2Const ε_T γ_T K_T + 1 ≤ -(T : ℝ) := by
    rw [c2Const_def]; linarith only [h16, hK_le, hnT, hε_pos]
  have hc2_X_nonpos : c2Const ε_T γ_T K_T ≤ 0 := by linarith only [hc2_X, h16]
  have hc2_Z : c2Const 1 γ_lin K_T ≤ -(T : ℝ) := by
    rw [c2Const_def, ← hγ_lin_def]; linarith only [h16, hK_le, hnT, hε_pos]
  have hc2_Z_nonpos : c2Const 1 γ_lin K_T ≤ 0 := by linarith only [hc2_Z, h16]
  have hdamp0_ge : (T : ℝ) / 2 ≤ ouModeDamping K_T M_T γ_lin 0 := by
    rw [ouModeDamping_apply, ← hγ_lin_def]
    have hnn := spdeEigenvalue_nonneg hK_pos.le M_T 0
    linarith only [h16, hnT, hε_pos, hnn, hK_le]
  have hdamp0_pos : 0 < ouModeDamping K_T M_T γ_lin 0 := by linarith only [hdamp0_ge, h16]
  have htrQ_le : trQ ε_T ≤ trQThreeFourthsConst * (T : ℝ) ^ (3 / 4 : ℝ) := by
    have hbd := trQ_le_rpow_three_fourths hε_pos
    have hr : ε_T ^ (-(3 / 4 : ℝ)) = (T : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← hε_def, one_div, Real.inv_rpow hT_pos.le, ← Real.rpow_neg hT_pos.le]; norm_num
    rw [hr] at hbd
    simpa only [trQThreeFourthsConst, mul_assoc] using hbd
  have hqP_le : qPartialHalfNormSq ε_T ≤ (T : ℝ) ^ 2 := by
    have hbd := qPartialHalfNormSq_le hε_pos
    have hr : 1 / (48 * ε_T ^ 2) = (T : ℝ) ^ 2 / 48 := by
      rw [← hε_def]; field_simp [hT_pos.ne']
    have hT2_nn : 0 ≤ (T : ℝ) ^ 2 := sq_nonneg (T : ℝ)
    rw [hr] at hbd; linarith only [hbd, hT2_nn]
  have htr_div : trQ ε_T / ouModeDamping K_T M_T γ_lin 0 ≤
      (2 * trQThreeFourthsConst) * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hCtr_nn := trQThreeFourthsConst_nonneg
    calc trQ ε_T / ouModeDamping K_T M_T γ_lin 0
        ≤ (trQThreeFourthsConst * (T : ℝ) ^ (3 / 4 : ℝ)) / ((T : ℝ) / 2) :=
          (div_le_div_of_nonneg_right htrQ_le hdamp0_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hdamp0_ge)
      _ = (2 * trQThreeFourthsConst) * ((T : ℝ) ^ (3 / 4 : ℝ) * (T : ℝ) ^ (-(1 : ℝ))) := by
          rw [Real.rpow_neg_one]; field_simp [hT_pos.ne']
      _ = (2 * trQThreeFourthsConst) * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_add hT_pos]; norm_num
  -- 1. Linear expectation `E[(Z(T, x_T))²]`
  let Z_pt : Ω → ℝ := fun ω ↦ spdePointwise 1 ε_T γ_lin K_T M_T ε_T u₀ B T ω x_T
  have hZ_lp : MemLp Z_pt 2 P :=
    memLp_spdePointwise_two hB zero_lt_one le_rfl hε_pos γ_lin hK_pos hM_pos.ne' hε_pos
      hc2_Z_nonpos hu T hx_mem
  have hZ_sq_le : ∫ ω, (Z_pt ω) ^ 2 ∂P ≤
      2 * C_u ^ 2 * Real.exp (-(T : ℝ)) +
        4 * trQThreeFourthsConst * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
    let Z₀_pt : Ω → ℝ := fun ω ↦ spdePointwise 1 ε_T γ_lin K_T M_T ε_T 0 B T ω x_T
    have hlaw0 := hasLaw_spdePointwise_one_zero hB hε_pos hK_pos hM_pos.ne' hε_pos T
      hdamp0_pos x_T
    have hZ0_int : Integrable (fun ω ↦ (Z₀_pt ω) ^ 2) P := by
      have hg : MemLp (id : ℝ → ℝ) 2 (P.map Z₀_pt) := by
        rw [hlaw0.map_eq]; exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
      exact (hg.comp_of_map hlaw0.aemeasurable).integrable_sq
    have hZ0_eq : ∫ ω, (Z₀_pt ω) ^ 2 ∂P =
        ∑' k : ℕ,
          (sineModeIterDeriv 0 k x_T) ^ 2 * (ouModeVar K_T M_T γ_lin ε_T (T : ℝ) k : ℝ) := by
      have hm := variance_id_map hlaw0.aemeasurable
      change Var[id; P.map Z₀_pt] = Var[Z₀_pt; P] at hm
      rw [hlaw0.map_eq, variance_id_gaussianReal] at hm
      have hmean0 : ∫ ω, Z₀_pt ω ∂P = 0 :=
        hlaw0.integral_eq.trans integral_id_gaussianReal
      have hvar_eq : Var[Z₀_pt; P] = ∫ ω, (Z₀_pt ω) ^ 2 ∂P := by
        have hZ0_lp : MemLp Z₀_pt 2 P := by
          have hg : MemLp (id : ℝ → ℝ) 2 (P.map Z₀_pt) := by
            rw [hlaw0.map_eq]; exact memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
          exact hg.comp_of_map hlaw0.aemeasurable
        have hc := covariance_self hZ0_lp.aemeasurable
        rw [covariance_eq_sub hZ0_lp hZ0_lp, hmean0, mul_zero, sub_zero] at hc
        exact hc.symm.trans (integral_congr_ae (Eventually.of_forall fun ω ↦ (sq (Z₀_pt ω)).symm))
      exact hvar_eq.symm.trans hm.symm
    let m_det : ℝ := ∑' k : ℕ, Real.exp (-ouModeDamping K_T M_T γ_lin k * (T : ℝ)) *
      sineBasis.repr u₀ k * sineModeIterDeriv 0 k x_T
    have hm_le : m_det ^ 2 ≤ C_u ^ 2 * Real.exp (-(T : ℝ)) := by
      have habs := abs_det_mean_le hK_pos M_T γ_lin hu₀_sm T x_T
      rw [hCu_def] at habs
      have hexp_le : Real.exp (-ouModeDamping K_T M_T γ_lin 0 * (T : ℝ)) ≤
          Real.exp (-(T : ℝ) / 2) := by
        have hm := mul_le_mul_of_nonneg_right hdamp0_ge T.coe_nonneg
        have hT2 : (T : ℝ) / 2 ≤ (T : ℝ) / 2 * (T : ℝ) :=
          le_mul_of_one_le_right (by linarith only [h16]) (by linarith only [h16])
        exact Real.exp_le_exp.mpr (by linarith only [hm, hT2])
      have hm_abs : |m_det| ≤ Real.exp (-(T : ℝ) / 2) * C_u :=
        habs.trans (mul_le_mul_of_nonneg_right hexp_le hCu_nn)
      have hp := pow_le_pow_left₀ (abs_nonneg _) hm_abs 2
      rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at hp
      exact hp.trans_eq
        (by rw [show (2 : ℕ) * (-(T : ℝ) / 2) = -(T : ℝ) by push_cast; ring]; ring)
    have hae_le : ∀ᵐ ω ∂P, (Z_pt ω) ^ 2 ≤ 2 * m_det ^ 2 + 2 * (Z₀_pt ω) ^ 2 := by
      filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
      have hd := spdePointwise_one_decomp_of_good hε_pos γ_lin hK_pos hM_pos.ne' hε_pos
        hu₀_sm hω T x_T
      change (spdePointwise 1 ε_T γ_lin K_T M_T ε_T u₀ B T ω x_T) ^ 2 ≤ _
      rw [hd]; exact add_sq_le_two_sq_add_two_sq m_det (Z₀_pt ω)
    have hv := (tsum_sineMode_sq_mul_ouModeVar_le hK_pos hM_pos.ne' hε_pos hdamp0_pos
      T x_T).trans htr_div
    calc ∫ ω, (Z_pt ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * m_det ^ 2 + 2 * (Z₀_pt ω) ^ 2) ∂P :=
          integral_mono_ae hZ_lp.integrable_sq
            (integrable_fun_add (integrable_const _) (hZ0_int.const_mul 2)) hae_le
      _ = 2 * m_det ^ 2 + 2 * ∫ ω, (Z₀_pt ω) ^ 2 ∂P := by
          rw [integral_add (integrable_const _) (hZ0_int.const_mul 2), integral_const,
            probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
      _ ≤ 2 * (C_u ^ 2 * Real.exp (-(T : ℝ))) +
            2 * ((2 * trQThreeFourthsConst) * (T : ℝ) ^ (-(1 / 4 : ℝ))) := by
          rw [hZ0_eq]
          exact add_le_add (mul_le_mul_of_nonneg_left hm_le zero_le_two)
            (mul_le_mul_of_nonneg_left hv zero_le_two)
      _ = 2 * C_u ^ 2 * Real.exp (-(T : ℝ)) +
            4 * trQThreeFourthsConst * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
  -- 2. Expected `L²` discrepancy `E[‖X̂(T) - Z(T)‖²]`
  obtain ⟨hXZ_lp, hEXZ_le⟩ := integral_norm_spdeMildSol_renorm_sub_linear_sq_le hB n hu h16
    (by rw [hCu_def]; exact hCu_T) hε_def.symm hγ_def.symm hγ_lin_def.symm hK_pos hK_le hM_pos
    hc2_X hc2_Z hdamp0_ge htr_div
  -- 3. Agmon + Young interpolation on `X̂(T, x_T) - Z(T, x_T)`
  let X_sol : Ω → StateSpace := spdeMildSol ε_T ε_T γ_T K_T M_T ε_T u₀ B T
  let Z_sol_T : Ω → StateSpace := spdeMildSol 1 ε_T γ_lin K_T M_T ε_T u₀ B T
  let X_pt : Ω → ℝ := fun ω ↦ spdePointwise ε_T ε_T γ_T K_T M_T ε_T u₀ B T ω x_T
  have hX_pt_eq : spdeLatticeRenorm n κ u hu B l T = X_pt := by
    ext ω; unfold spdeLatticeRenorm
    simp only [hε_def, hγ_def, hK_def, hM_def, hx_def, u₀, X_pt]
  have hX_lp : MemLp X_pt 2 P := by rw [← hX_pt_eq]; exact hmem_ev T hT
  have hDX := integral_deriv_spdePointwise_sq_and_pow_four_le hB hε_pos hε_le1 hε_pos γ_T
    hK_pos hM_pos.ne' hε_pos hc2_X_nonpos hu T
  have hDZ := integral_deriv_spdePointwise_sq_and_pow_four_le hB zero_lt_one le_rfl hε_pos γ_lin
    hK_pos hM_pos.ne' hε_pos hc2_Z_nonpos hu T
  let DX_rv : Ω → ℝ := fun ω ↦ ∫ y in (0 : ℝ)..1,
    (deriv (spdePointwise ε_T ε_T γ_T K_T M_T ε_T u₀ B T ω) y) ^ 2
  let DZ_rv : Ω → ℝ := fun ω ↦ ∫ y in (0 : ℝ)..1,
    (deriv (spdePointwise 1 ε_T γ_lin K_T M_T ε_T u₀ B T ω) y) ^ 2
  have hae_diff_pt : ∀ᵐ ω ∂P, (X_pt ω - Z_pt ω) ^ 2 ≤
      (T : ℝ) ^ 4 * ‖X_sol ω - Z_sol_T ω‖ ^ 2 +
        ((T : ℝ) ^ 4)⁻¹ * (2 * DX_rv ω + 2 * DZ_rv ω) := by
    filter_upwards [ae_mem_goodBrownianEvent hB] with ω hω
    exact sineSeriesEval_sub_sq_le_agmon
      (isSmoothDirichletState_spdeMildSol hε_pos hε_le1 hε_pos γ_T hK_pos hM_pos.ne' hε_pos
        hu₀_sm hω T)
      (isSmoothDirichletState_spdeMildSol zero_lt_one le_rfl hε_pos γ_lin hK_pos hM_pos.ne' hε_pos
        hu₀_sm hω T)
      hx_mem (by positivity : (0 : ℝ) < (T : ℝ) ^ 4)
  have hdiff_int_bd : ∫ ω, (X_pt ω - Z_pt ω) ^ 2 ∂P ≤
      ((T : ℝ) ^ 7 * Real.exp (-(T : ℝ))) * (64 * (n : ℝ) ^ 4 * (‖u₀‖ ^ 2 + 1)) +
        (lateTailConst + 4 * Du + 4) * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hi_XZ : Integrable (fun ω ↦ (T : ℝ) ^ 4 * ‖X_sol ω - Z_sol_T ω‖ ^ 2) P :=
      hXZ_lp.norm.integrable_sq.const_mul ((T : ℝ) ^ 4)
    have hi_DX : Integrable (fun ω ↦ 2 * DX_rv ω) P := hDX.1.const_mul 2
    have hi_DZ : Integrable (fun ω ↦ 2 * DZ_rv ω) P := hDZ.1.const_mul 2
    have hi_Dsum : Integrable (fun ω ↦ 2 * DX_rv ω + 2 * DZ_rv ω) P :=
      integrable_fun_add hi_DX hi_DZ
    have hi_Dscaled : Integrable (fun ω ↦ ((T : ℝ) ^ 4)⁻¹ * (2 * DX_rv ω + 2 * DZ_rv ω)) P :=
      hi_Dsum.const_mul (((T : ℝ) ^ 4)⁻¹)
    have hrhs_int := integrable_fun_add hi_XZ hi_Dscaled
    refine (integral_mono_ae (hX_lp.sub hZ_lp).integrable_sq hrhs_int hae_diff_pt).trans ?_
    rw [integral_add hi_XZ hi_Dscaled, integral_const_mul, integral_const_mul,
      integral_add hi_DX hi_DZ, integral_const_mul, integral_const_mul]
    have hterm1 : (T : ℝ) ^ 4 * ∫ ω, ‖X_sol ω - Z_sol_T ω‖ ^ 2 ∂P ≤
        ((T : ℝ) ^ 7 * Real.exp (-(T : ℝ))) * (64 * (n : ℝ) ^ 4 * (‖u₀‖ ^ 2 + 1)) +
          lateTailConst * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hr : (T : ℝ) ^ 4 * (T : ℝ) ^ (-(17 / 4 : ℝ)) = (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast (T : ℝ) 4, ← Real.rpow_add hT_pos]; norm_num
      calc (T : ℝ) ^ 4 * ∫ ω, ‖X_sol ω - Z_sol_T ω‖ ^ 2 ∂P
          ≤ (T : ℝ) ^ 4 * ((T : ℝ) * Real.exp (-(T : ℝ)) *
              (64 * (n : ℝ) ^ 4 * (T : ℝ) ^ 2 * (‖u₀‖ ^ 2 + 1)) +
              lateTailConst * (T : ℝ) ^ (-(17 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hEXZ_le (by positivity)
        _ = ((T : ℝ) ^ 7 * Real.exp (-(T : ℝ))) * (64 * (n : ℝ) ^ 4 * (‖u₀‖ ^ 2 + 1)) +
              lateTailConst * ((T : ℝ) ^ 4 * (T : ℝ) ^ (-(17 / 4 : ℝ))) := by ring
        _ = _ := by rw [hr]
    have hterm2 : ((T : ℝ) ^ 4)⁻¹ * (2 * ∫ ω, DX_rv ω ∂P + 2 * ∫ ω, DZ_rv ω ∂P) ≤
        (4 * Du + 4) * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hqT_le : qPartialHalfNormSq ε_T * (T : ℝ) ≤ (T : ℝ) ^ 3 := by
        calc qPartialHalfNormSq ε_T * (T : ℝ)
            ≤ (T : ℝ) ^ 2 * (T : ℝ) := mul_le_mul_of_nonneg_right hqP_le hT_pos.le
          _ = (T : ℝ) ^ 3 := by ring
      have hDX_bd : ∫ ω, DX_rv ω ∂P ≤ Du + qPartialHalfNormSq ε_T * (T : ℝ) := by
        rw [← hDu_def]; exact hDX.2.1
      have hDZ_bd : ∫ ω, DZ_rv ω ∂P ≤ Du + qPartialHalfNormSq ε_T * (T : ℝ) := by
        rw [← hDu_def]; exact hDZ.2.1
      have hsum_D : 2 * ∫ ω, DX_rv ω ∂P + 2 * ∫ ω, DZ_rv ω ∂P ≤
          4 * Du + 4 * (T : ℝ) ^ 3 := by
        linarith only [hDX_bd, hDZ_bd, hqT_le]
      have hinv4_le : ((T : ℝ) ^ 4)⁻¹ ≤ (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast (T : ℝ) 4, ← Real.rpow_neg hT_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [h16]) (by norm_num)
      have hinv4_3 : ((T : ℝ) ^ 4)⁻¹ * (T : ℝ) ^ 3 ≤ (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
        have heq : ((T : ℝ) ^ 4)⁻¹ * (T : ℝ) ^ 3 = (T : ℝ) ^ (-(1 : ℝ)) := by
          rw [Real.rpow_neg_one]; field_simp [hT_pos.ne']
        rw [heq]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [h16]) (by norm_num)
      calc ((T : ℝ) ^ 4)⁻¹ * (2 * ∫ ω, DX_rv ω ∂P + 2 * ∫ ω, DZ_rv ω ∂P)
          ≤ ((T : ℝ) ^ 4)⁻¹ * (4 * Du + 4 * (T : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hsum_D (by positivity)
        _ = 4 * Du * ((T : ℝ) ^ 4)⁻¹ + 4 * (((T : ℝ) ^ 4)⁻¹ * (T : ℝ) ^ 3) := by ring
        _ ≤ 4 * Du * (T : ℝ) ^ (-(1 / 4 : ℝ)) + 4 * (T : ℝ) ^ (-(1 / 4 : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hinv4_le (by positivity))
              (mul_le_mul_of_nonneg_left hinv4_3 zero_le_four)
        _ = (4 * Du + 4) * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
    exact (add_le_add hterm1 hterm2).trans_eq (by ring)
  -- 4. Combine `(X_pt)² ≤ 2 (Z_pt)² + 2 (X_pt - Z_pt)²`
  rw [hX_pt_eq, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hcomb : ∫ ω, (X_pt ω) ^ 2 ∂P ≤
      2 * (∫ ω, (Z_pt ω) ^ 2 ∂P) + 2 * ∫ ω, (X_pt ω - Z_pt ω) ^ 2 ∂P := by
    have hiZ2 : Integrable (fun ω ↦ 2 * (Z_pt ω) ^ 2) P := hZ_lp.integrable_sq.const_mul 2
    have hiW2 : Integrable (fun ω ↦ 2 * (X_pt ω - Z_pt ω) ^ 2) P :=
      (hX_lp.sub hZ_lp).integrable_sq.const_mul 2
    calc ∫ ω, (X_pt ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * (Z_pt ω) ^ 2 + 2 * (X_pt ω - Z_pt ω) ^ 2) ∂P :=
          integral_mono hX_lp.integrable_sq (integrable_fun_add hiZ2 hiW2) fun ω ↦
            sq_le_two_sq_add_two_sub_sq (X_pt ω) (Z_pt ω)
      _ = 2 * (∫ ω, (Z_pt ω) ^ 2 ∂P) + 2 * ∫ ω, (X_pt ω - Z_pt ω) ^ 2 ∂P := by
          rw [integral_add hiZ2 hiW2, integral_const_mul, integral_const_mul]
  calc ∫ ω, (X_pt ω) ^ 2 ∂P
      ≤ 2 * (2 * C_u ^ 2 * Real.exp (-(T : ℝ)) +
            4 * trQThreeFourthsConst * (T : ℝ) ^ (-(1 / 4 : ℝ))) +
          2 * (((T : ℝ) ^ 7 * Real.exp (-(T : ℝ))) * (64 * (n : ℝ) ^ 4 * (‖u₀‖ ^ 2 + 1)) +
            (lateTailConst + 4 * Du + 4) * (T : ℝ) ^ (-(1 / 4 : ℝ))) :=
        hcomb.trans (add_le_add (mul_le_mul_of_nonneg_left hZ_sq_le zero_le_two)
          (mul_le_mul_of_nonneg_left hdiff_int_bd zero_le_two))
    _ = 4 * C_u ^ 2 * Real.exp (-(T : ℝ)) +
          C_exp_coef * ((T : ℝ) ^ 7 * Real.exp (-(T : ℝ))) +
          C_alg_coef * (T : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← hCexp_def, ← hCalg_def]; ring

/-- Renormalized two-point correlation decay (`\label{eq:renrela}`, `tex:1469-1482`):
under the renormalization relation `(5.6)` (`K(T) = T^{-κ}`, `ρ(T) = 1/T`, `γ*(T) = T`,
`ε(T) = 1/T`, `δ(T) = 1/T`, `M(T) = T^{1/3}`), for all lattice sites `l, k ∈ ℤ` (in particular
all `l < k`) and any compactly supported smooth initial condition `u ∈ C_c^∞((0, 1))`, the
two-point correlation function satisfies `Cov(\hat{Y}(l, T), \hat{Y}(k, T)) → 0` as `T → +∞`. -/
theorem tendsto_cov_spdeLatticeRenorm_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ℕ → ℝ≥0 → Ω → ℝ}
    (hB : IsNormalCylindricalBrownian ℱ B P) (n : ℕ) [NeZero n] {κ : ℝ} (hκ : 0 < κ)
    {u : ℝ → ℝ} (hu : IsCompactlySupportedSmooth01 u) (l k : ℤ) :
    Tendsto (fun T : ℝ≥0 ↦
      cov[spdeLatticeRenorm n κ u hu B l T, spdeLatticeRenorm n κ u hu B k T; P])
      atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨⟨T₁, hmem_l⟩, htend_l⟩ := tendsto_integral_spdeLatticeRenorm_sq_zero hB n hκ hu l
  obtain ⟨⟨T₂, hmem_k⟩, htend_k⟩ := tendsto_integral_spdeLatticeRenorm_sq_zero hB n hκ hu k
  refine squeeze_zero_norm' ?_ (by simpa using htend_l.add htend_k)
  filter_upwards [eventually_ge_atTop (max T₁ T₂)] with T hT
  rw [Real.norm_eq_abs]
  exact abs_cov_le_add_integral_sq
    (hmem_l T ((le_max_left T₁ T₂).trans hT))
    (hmem_k T ((le_max_right T₁ T₂).trans hT))

end

end Papers.arxiv_2510_01950
