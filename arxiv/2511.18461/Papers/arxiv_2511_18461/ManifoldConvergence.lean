module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyu Wu, Ji Shu, "Limiting behavior of
   inertial manifolds for stochastic differential equations driven by non-Gaussian Levy noise",
   arXiv:2511.18461 (v1), https://arxiv.org/abs/2511.18461. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2511_18461.InertialManifoldExistence
public import Papers.arxiv_2511_18461.ManifoldPerturbation
public import Papers.arxiv_2511_18461.OUTailTightness

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Convergence of Random Inertial Manifolds as $\alpha \to 2^-$ (Theorems 4.3–4.4)

Establishes the convergence in probability as $\alpha \to 2^-$ of the Lyapunov–Perron fixed
points (Eqs. `(3-4.16)` and `(3-4.26)`), the transformed inertial manifold graph maps and their
Fréchet derivatives (Theorem 4.3, `\label{th:3-4.3}`), and the conjugated inertial manifold graph
maps and their Fréchet derivatives (Theorem 4.4, `\label{th: 3-4.4}`).

## Source correspondence

- `inertial_manifolds251010.tex` (`arXiv:2511.18461v1`):
  - Eq. `(3-4.16)` (Theorem 4.3, Step 1, lines 849–995):
    `tendstoInMeasure_weightedSup_lpFixedPointLevy_sub_brownian`.
  - Eq. `(3-4.26)` (Theorem 4.3, Step 2, lines 996–1114):
    `tendstoInMeasure_weightedSup_fderiv_lpFixedPointLevy_sub_brownian`.
  - `\label{th:3-4.3}` (lines 836–1125): `tendstoInMeasure_psiLevy`,
    `tendstoInMeasure_fderiv_psiLevy`.
  - `\label{th: 3-4.4}` (lines 1129–1160): `tendstoInMeasure_conjPsiLevy`,
    `tendstoInMeasure_fderiv_conjPsiLevy`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2511_18461

/-! ### 1. Probabilistic Assembly and Continuity-Event Helpers -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Event-based criterion for `TendstoInMeasure` as $\alpha \to 2^-$. -/
private lemma tendstoInMeasure_of_goodEvent {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → LevySampleSpace → E} {g : LevySampleSpace → E}
    (hgood : ∀ ε > 0, ∀ η > 0, ∃ α₀ ∈ Set.Ico ((7 : ℝ) / 4) 2, ∃ G : ℝ → Set LevySampleSpace,
      ∀ α ∈ Set.Ioo α₀ 2, levyProbMeasure (G α)ᶜ ≤ ENNReal.ofReal η ∧
        ∀ ωπ ∈ G α, ‖f α ωπ - g ωπ‖ < ε) :
    TendstoInMeasure levyProbMeasure f (𝓝[<] 2) g := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro r hr
  obtain ⟨η, hη_pos, hη_le⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ r := by
    rcases eq_or_ne r ⊤ with rfl | htop
    · exact ⟨1, one_pos, le_top⟩
    · refine ⟨r.toReal / 2, half_pos (ENNReal.toReal_pos hr.ne' htop), ?_⟩
      calc ENNReal.ofReal (r.toReal / 2) ≤ ENNReal.ofReal r.toReal :=
            ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)
        _ = r := ENNReal.ofReal_toReal htop
  obtain ⟨α₀, hα₀, G, hG⟩ := hgood ε hε η hη_pos
  filter_upwards [Ioo_mem_nhdsLT hα₀.2] with α hα
  obtain ⟨hmeas, hbd⟩ := hG α hα
  have hsub : {ωπ : LevySampleSpace | ε ≤ ‖f α ωπ - g ωπ‖} ⊆ (G α)ᶜ := fun ωπ hω hmem ↦
    not_lt_of_ge hω (hbd ωπ hmem)
  exact (measure_mono hsub).trans (hmeas.trans hη_le)

/-- Threshold `α₀ ∈ [7/4, 2)` making `ℙ(ouDiffSup α R ≥ ρ) < η`. -/
private lemma exists_alpha0_ouDiffSup {R ρ η : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ α₀ ∈ Set.Ico ((7 : ℝ) / 4) 2, ∀ α ∈ Set.Ioo α₀ 2,
      levyProbMeasure {ωπ | ρ ≤ ouDiffSup α R ωπ} < ENNReal.ofReal η := by
  have hev := (tendsto_prob_sup_ouLevy_sub_ouBrownian_ge hR hρ).eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  obtain ⟨a, ha2, ha⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
  let α₀ : ℝ := max ((7 : ℝ) / 4) a
  refine ⟨α₀, ⟨le_max_left _ _, max_lt (by norm_num) ha2⟩, fun α hα ↦ ?_⟩
  have hmem : α ∈ Set.Ioo a 2 := ⟨lt_of_le_of_lt (le_max_right _ _) hα.1, hα.2⟩
  simpa only [ouDiffSup_def, Set.mem_ofPred_eq] using ha hmem

/-- Norm bound `‖projQSub A σ N x‖ ≤ ‖x‖`. -/
private lemma norm_projQSub_le (A : DiscretePositiveOperator H) (σ : ℝ) (N : ℕ)
    (x : FractionalPowerSpace A σ) : ‖projQSub A σ N x‖ ≤ ‖x‖ := by
  have h1 : ‖projQSub A σ N x‖ = ‖(projQSub A σ N x : FractionalPowerSpace A σ)‖ := rfl
  rw [h1, coe_projQSub]
  exact (ContinuousLinearMap.le_opNorm (projQ A σ N) x).trans
    (mul_le_of_le_one_left (norm_nonneg x) (norm_projQ_le_one A σ N))

/-- Exponential difference estimate: `|e^a - e^b| ≤ e^(M + 1) * ρ` when `|b| ≤ M` and
`|a - b| ≤ ρ ≤ 1`. -/
private lemma abs_exp_sub_exp_le_of_bound {a b M ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hb : |b| ≤ M) (hab : |a - b| ≤ ρ) :
    |Real.exp a - Real.exp b| ≤ Real.exp (M + 1) * ρ := by
  have h1 : |Real.exp a - Real.exp b| = Real.exp b * |Real.exp (a - b) - 1| := by
    conv_rhs => rw [← abs_of_pos (Real.exp_pos b)]
    rw [← abs_mul, mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
  rw [h1]
  have h2 : Real.exp b ≤ Real.exp M := Real.exp_le_exp.mpr ((le_abs_self _).trans hb)
  have h3 : |Real.exp (a - b) - 1| ≤ ρ * Real.exp 1 :=
    (abs_exp_sub_one_le _).trans (mul_le_mul hab
      (Real.exp_le_exp.mpr (hab.trans hρ1)) (Real.exp_nonneg _) hρ0)
  calc Real.exp b * |Real.exp (a - b) - 1|
      ≤ Real.exp M * (ρ * Real.exp 1) := mul_le_mul h2 h3 (abs_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (M + 1) * ρ := by rw [Real.exp_add]; ring

/-- Uniform norm bound `‖lpFixedPointWeighted ... ξ‖ ≤ (1 - μ')⁻¹ * ‖ξ‖`. -/
private lemma norm_lpFixedPointWeighted_le_inv_mul {A : DiscretePositiveOperator H}
    {σ L μ' β : ℝ} {N : ℕ} {F : FractionalPowerSpace A σ → H} (hN : 1 ≤ N)
    (hF : IsNonlinearDrift A σ F L) {z : ℝ → ℝ} (hz : LocallyIntegrable z volume)
    (hβ : β ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hcontr : lpContractionConst A σ L N β < 1)
    (hle : lpContractionConst A σ L N β ≤ μ') (hμ'1 : μ' < 1) (ξ : FractionalPowerSpace A σ) :
    ‖lpFixedPointWeighted A hN hF hz hβ hcontr ξ‖ ≤ (1 - μ')⁻¹ * ‖ξ‖ := by
  have h0 : lpFixedPointWeighted A hN hF hz hβ hcontr 0 = 0 :=
    (lpFixedPointWeighted_unique A hN hF hz hβ hcontr 0 (by
      ext ⟨r, _⟩ : 1
      simp only [lpOperator_apply, map_zero, smul_zero, zero_add, FunLike.coe_zero, Pi.zero_apply]
      have hg0 : backWeightedDrift β z F 0 = 0 := by
        ext q; simp [backWeightedDrift_def, weightedDrift_def, conjDrift_def, hF.map_zero]
      rw [hg0, lowModeBackIntegral_def, highModeIntegral_def]; simp)).symm
  simpa [h0] using norm_lpFixedPointWeighted_sub_le A hN hF hz hβ hcontr hle hμ'1 ξ 0

/-- Exponential decay threshold: for `a > 0` and `c > 0`, there exists `R ≥ max R₀ 1` with
`Real.exp (-a * R) ≤ c`. -/
private lemma exists_ge_exp_neg_mul_le {a c : ℝ} (R₀ : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ R ≥ max R₀ 1, Real.exp (-a * R) ≤ c := by
  let R := max (max R₀ 1) ((1 - Real.log c) / a)
  refine ⟨R, le_max_left _ _, ?_⟩
  have h1 : (1 - Real.log c) / a ≤ R := le_max_right _ _
  have h2 : 1 - Real.log c ≤ a * R := by
    have := mul_le_mul_of_nonneg_left h1 ha.le
    rwa [mul_div_cancel₀ _ ha.ne'] at this
  exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hc)

/-- Compact-image uniform continuity of `fderiv ℝ F` along a continuous path on `[-R, 0]`. -/
private lemma exists_uniform_fderiv_delta {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F : E₁ → E₂} (hFC1 : ContDiff ℝ 1 F) {γ : ℝ → E₁} {R κ : ℝ} (hR : 0 ≤ R) (hκ : 0 < κ)
    (hγ : ContinuousOn γ (Set.Icc (-R) 0)) :
    ∃ r > 0, ∀ s ∈ Set.Icc (-R) 0, ∀ v : E₁, ‖v - γ s‖ < r →
      ‖fderiv ℝ F v - fderiv ℝ F (γ s)‖ ≤ κ := by
  have hcont : Continuous (fderiv ℝ F) := hFC1.continuous_fderiv one_ne_zero
  have hcomp : IsCompact (γ '' Set.Icc (-R) 0) := isCompact_Icc.image_of_continuousOn hγ
  have hcov : ∀ x : E₁, ∃ ρ > 0,
      ∀ y : E₁, ‖y - x‖ < ρ → ‖fderiv ℝ F y - fderiv ℝ F x‖ < κ / 2 := fun x ↦ by
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (κ / 2) (half_pos hκ)
    exact ⟨ρ, hρ_pos, fun y hy ↦ by
      simpa only [dist_eq_norm] using hρ (by simpa only [dist_eq_norm] using hy)⟩
  choose ρ hρ_pos hρ using hcov
  obtain ⟨t, ht_cov⟩ := hcomp.elim_finite_subcover
    (fun x : E₁ ↦ Metric.ball x (ρ x / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, by
      simp only [Metric.mem_ball, dist_self]; exact half_pos (hρ_pos x)⟩)
  have ht_ne : t.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hmem := ht_cov ⟨0, ⟨neg_nonpos.mpr hR, le_rfl⟩, rfl⟩
    simp [hempty] at hmem
  let r : ℝ := t.inf' ht_ne fun x ↦ ρ x / 2
  have hr_pos : 0 < r := (Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ half_pos (hρ_pos x)
  refine ⟨r, hr_pos, fun s hs v hv ↦ ?_⟩
  have hmem := ht_cov ⟨s, hs, rfl⟩
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨x, hxt, hball⟩ := hmem
  rw [Metric.mem_ball, dist_eq_norm] at hball
  have hr_le : r ≤ ρ x / 2 := Finset.inf'_le (f := fun y ↦ ρ y / 2) hxt
  have h1 := hρ x (γ s) (hball.trans (half_lt_self (hρ_pos x)))
  have h2 : ‖fderiv ℝ F v - fderiv ℝ F x‖ < κ / 2 := by
    refine hρ x v ?_
    calc ‖v - x‖ = ‖(v - γ s) + (γ s - x)‖ := by abel_nf
      _ ≤ ‖v - γ s‖ + ‖γ s - x‖ := norm_add_le _ _
      _ < r + ρ x / 2 := add_lt_add hv hball
      _ ≤ ρ x / 2 + ρ x / 2 := add_le_add hr_le le_rfl
      _ = ρ x := add_halves _
  calc ‖fderiv ℝ F v - fderiv ℝ F (γ s)‖
      = ‖(fderiv ℝ F v - fderiv ℝ F x) - (fderiv ℝ F (γ s) - fderiv ℝ F x)‖ := by abel_nf
    _ ≤ ‖fderiv ℝ F v - fderiv ℝ F x‖ + ‖fderiv ℝ F (γ s) - fderiv ℝ F x‖ := norm_sub_le _ _
    _ ≤ κ := by linarith

/-- High-probability measurable event on which `fderiv ℝ F` is uniformly `κ`-close on a
`δ_F`-tube around the Brownian trajectory `s ↦ e^{z(s)} u(s)` for `s ∈ [-R, 0]`. -/
private lemma exists_good_fderiv_event {A : DiscretePositiveOperator H} {σ L μ R κ η : ℝ} {N : ℕ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (hFC1 : ContDiff ℝ 1 F)
    (hgap : HasSpectralGap A σ L μ N) (hR : 0 < R) (hκ : 0 < κ) (hη : 0 < η)
    {ξ₀ : LevySampleSpace → lowModeSubspace A σ N} (hξ₀_m : Measurable ξ₀) :
    ∃ δ_F > 0, ∃ B : Set LevySampleSpace, MeasurableSet B ∧
      levyProbMeasure Bᶜ < ENNReal.ofReal η ∧
      ∀ ωπ ∈ B, ∀ s ∈ Set.Icc (-R) 0, ∀ v : FractionalPowerSpace A σ,
        ‖v - Real.exp (ouBrownianPath ωπ s) •
          lpFixedPointBrownian A hF hgap ωπ (ξ₀ ωπ).1 s‖ < δ_F →
        ‖fderiv ℝ F v - fderiv ℝ F (Real.exp (ouBrownianPath ωπ s) •
          lpFixedPointBrownian A hF hgap ωπ (ξ₀ ωπ).1 s)‖ ≤ κ := by
  let β₀ := spectralBeta A σ L μ N
  let γ : LevySampleSpace → ℝ → FractionalPowerSpace A σ := fun ωπ s ↦
    Real.exp (ouBrownianPath ωπ s) • lpFixedPointBrownian A hF hgap ωπ (ξ₀ ωπ).1 s
  have hγ_cont : ∀ ωπ, ContinuousOn (γ ωπ) (Set.Icc (-R) 0) := fun ωπ ↦ by
    have h1 : ContinuousOn (fun s ↦ Real.exp (ouBrownianPath ωπ s)) (Set.Icc (-R) 0) :=
      (Real.continuous_exp.comp (continuous_ouBrownianPath ωπ)).continuousOn
    have h2 : ContinuousOn (lpFixedPointBrownian A hF hgap ωπ (ξ₀ ωπ).1) (Set.Icc (-R) 0) :=
      ((continuousOn_fromWeightedBack β₀ (locallyIntegrable_ouBrownianPath ωπ) _).congr
        fun s _ ↦ (lpFixedPointBrownian_def ..).trans (lpFixedPoint_def ..)).mono fun _ hs ↦ hs.2
    exact h1.smul h2
  have hγ_meas : ∀ s ≤ 0, Measurable (fun ωπ ↦ γ ωπ s) := fun s hs ↦ by
    have hz_s : Measurable (fun ωπ ↦ ouBrownianPath ωπ s) :=
      measurable_uncurry_ouBrownianPath.comp (measurable_id.prodMk measurable_const)
    have hfp_w : Measurable (fun ωπ ↦ lpFixedPointWeightedBrownian A hF hgap ωπ (ξ₀ ωπ).1
        ⟨s, hs⟩) := by
      have hm := measurable_lpFixedPointWeighted_eval A hgap.N_pos hF
        measurable_uncurry_ouBrownianPath locallyIntegrable_ouBrownianPath
        (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap)
      have hcomp := hm.comp ((measurable_id.prodMk hξ₀_m).prodMk (measurable_const (a := s)))
      simpa only [Function.comp_def, min_eq_left hs, lpFixedPointWeightedBrownian_def] using hcomp
    have hw_s : Measurable (fun ωπ ↦ lpWeight β₀ (ouBrownianPath ωπ) s) :=
      (measurable_lpWeight β₀ measurable_uncurry_ouBrownianPath).comp
        (measurable_id.prodMk measurable_const)
    have hu_s : Measurable (fun ωπ ↦ lpFixedPointBrownian A hF hgap ωπ (ξ₀ ωπ).1 s) := by
      have heq : (fun ωπ ↦ lpFixedPointBrownian A hF hgap ωπ (ξ₀ ωπ).1 s) =
          fun ωπ ↦ (lpWeight β₀ (ouBrownianPath ωπ) s)⁻¹ •
            lpFixedPointWeightedBrownian A hF hgap ωπ (ξ₀ ωπ).1 ⟨s, hs⟩ := by
        ext ωπ
        rw [lpFixedPointBrownian_def, lpFixedPoint_def, fromWeightedBack_of_nonpos _ _ _ hs,
          lpFixedPointWeightedBrownian_def]
      rw [heq]; exact hw_s.inv.smul hfp_w
    exact (Real.continuous_exp.measurable.comp hz_s).smul hu_s
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (FractionalPowerSpace A σ)
  let Qset : Set ℝ := (Set.range ((↑) : ℚ → ℝ)) ∩ Set.Icc (-R) 0
  have hQ_cnt : Qset.Countable := (Set.countable_range _).mono Set.inter_subset_left
  let B : ℕ → Set LevySampleSpace := fun m ↦
    ⋂ q ∈ Qset, ⋂ v ∈ D,
      {ωπ : LevySampleSpace | ‖v - γ ωπ q‖ < 1 / ((m : ℝ) + 1) →
        ‖fderiv ℝ F v - fderiv ℝ F (γ ωπ q)‖ ≤ κ}
  have hB_meas : ∀ m, MeasurableSet (B m) := fun m ↦ by
    refine MeasurableSet.biInter hQ_cnt fun q hq ↦ MeasurableSet.biInter hD_cnt fun v _ ↦ ?_
    have heq : {ωπ : LevySampleSpace | ‖v - γ ωπ q‖ < 1 / ((m : ℝ) + 1) →
          ‖fderiv ℝ F v - fderiv ℝ F (γ ωπ q)‖ ≤ κ} =
        {ωπ | 1 / ((m : ℝ) + 1) ≤ ‖v - γ ωπ q‖} ∪
          {ωπ | ‖fderiv ℝ F v - fderiv ℝ F (γ ωπ q)‖ ≤ κ} := by
      ext ωπ; simp [imp_iff_not_or, not_lt]
    rw [heq]
    have hm1 : Measurable (fun ωπ ↦ ‖v - γ ωπ q‖) :=
      (continuous_const.sub continuous_id).norm.measurable.comp (hγ_meas q hq.2.2)
    have hm2 : Measurable (fun ωπ ↦ ‖fderiv ℝ F v - fderiv ℝ F (γ ωπ q)‖) :=
      ((continuous_const.sub (hFC1.continuous_fderiv one_ne_zero)).norm.measurable).comp
        (hγ_meas q hq.2.2)
    exact (measurableSet_le measurable_const hm1).union (measurableSet_le hm2 measurable_const)
  have hB_mono : Monotone B := fun m n hmn ωπ hω ↦ by
    simp only [B, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
    intro q hq v hv hlt
    exact hω q hq v hv (hlt.trans_le (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)))
  have hB_univ : ⋃ m : ℕ, B m = Set.univ := by
    refine Set.eq_univ_of_forall fun ωπ ↦ ?_
    obtain ⟨r, hr_pos, hr⟩ := exists_uniform_fderiv_delta hFC1 hR.le hκ (hγ_cont ωπ)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr_pos
    refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    simp only [B, Set.mem_iInter, Set.mem_ofPred_eq]
    intro q hq v _ hlt; exact hr q hq.2 v (hlt.trans hm)
  have htend : Tendsto (fun m ↦ levyProbMeasure (B m)ᶜ) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := levyProbMeasure) hB_mono
    rw [hB_univ, measure_univ] at h1
    have h2 : Tendsto (fun m ↦ (1 : ℝ≥0∞) - levyProbMeasure (B m)) atTop (𝓝 ((1 : ℝ≥0∞) - 1)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds h1 (Or.inr ENNReal.one_ne_top)
    rw [tsub_self] at h2
    exact h2.congr fun m ↦ by rw [measure_compl (hB_meas m) (measure_ne_top _ _), measure_univ]
  obtain ⟨m, hm⟩ := (htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
  refine ⟨1 / ((m : ℝ) + 1), by positivity, B m, hB_meas m, hm, fun ωπ hω s hs v hv ↦ ?_⟩
  have hq_seq : ∃ q : ℕ → ℝ, (∀ n, q n ∈ Qset) ∧ Tendsto q atTop (𝓝 s) := by
    have hdense_Q : ∀ n : ℕ, ∃ r ∈ Qset, |r - s| < 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      let a := max (-R) (s - 1 / ((n : ℝ) + 1))
      let b := min (0 : ℝ) (s + 1 / ((n : ℝ) + 1))
      have hab : a < b := by
        simp only [a, b, lt_min_iff, max_lt_iff]
        exact ⟨⟨by linarith, by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith⟩⟩
      obtain ⟨r, hra, hrb⟩ := exists_rat_btwn hab
      refine ⟨(r : ℝ), ⟨⟨r, rfl⟩, (le_max_left _ _).trans hra.le,
        hrb.le.trans (min_le_left _ _)⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
      · have := (le_max_right (-R) (s - 1 / ((n : ℝ) + 1))).trans_lt hra; linarith
      · have := hrb.trans_le (min_le_right (0 : ℝ) (s + 1 / ((n : ℝ) + 1))); linarith
    choose q hq_mem hq_dist using hdense_Q
    refine ⟨q, hq_mem, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact (hq_dist n).trans ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN₀)
  obtain ⟨q, hq_mem, hq_lim⟩ := hq_seq
  have hv_seq : ∃ u : ℕ → FractionalPowerSpace A σ, (∀ n, u n ∈ D) ∧ Tendsto u atTop (𝓝 v) := by
    have hdense_D : ∀ n : ℕ, ∃ y ∈ D, ‖y - v‖ < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨y, hy, hyD⟩ := Metric.dense_iff.mp hD_dense v (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨y, hyD, by simpa only [Metric.mem_ball, dist_eq_norm] using hy⟩
    choose u hu_mem hu_dist using hdense_D
    refine ⟨u, hu_mem, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact (hu_dist n).trans ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN₀)
  obtain ⟨u, hu_mem, hu_lim⟩ := hv_seq
  have hγ_lim : Tendsto (fun n ↦ γ ωπ (q n)) atTop (𝓝 (γ ωπ s)) :=
    (hγ_cont ωπ s hs).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
        (Eventually.of_forall fun n ↦ (hq_mem n).2))
  have hnorm_lim : Tendsto (fun n ↦ ‖u n - γ ωπ (q n)‖) atTop (𝓝 ‖v - γ ωπ s‖) :=
    (hu_lim.sub hγ_lim).norm
  have hdf_lim : Tendsto (fun n ↦ ‖fderiv ℝ F (u n) - fderiv ℝ F (γ ωπ (q n))‖) atTop
      (𝓝 ‖fderiv ℝ F v - fderiv ℝ F (γ ωπ s)‖) :=
    (((hFC1.continuous_fderiv one_ne_zero).tendsto v).comp hu_lim |>.sub
      (((hFC1.continuous_fderiv one_ne_zero).tendsto (γ ωπ s)).comp hγ_lim)).norm
  refine le_of_tendsto hdf_lim ?_
  filter_upwards [hnorm_lim.eventually (Iio_mem_nhds hv)] with n hn
  simp only [B, Set.mem_iInter, Set.mem_ofPred_eq] at hω
  exact hω (q n) (hq_mem n) (u n) (hu_mem n) hn

/-- From `ωπ ∈ E α` and `ouDiffSup α R ωπ < ρ`, extract `HasBackwardEnvelope` and
uniform `ρ`-closeness on `[-R, 0]`. -/
private lemma envelope_and_close_of_mem {α C R ρ : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hR : 0 ≤ R) {ωπ : LevySampleSpace}
    (hL : ωπ ∈ levyTemperedSet α) (hBm : ωπ ∈ brownianTemperedSet)
    (hEnvRaw : ∀ s : ℝ, s ≤ 0 →
      |ouLevy α (levyShift α s ωπ)| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)) ∧
      |ouBrownian (brownianShift s ωπ)| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)) ∧
      |∫ r in s..(0 : ℝ), ouLevy α (levyShift α r ωπ)| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)) ∧
      |∫ r in s..(0 : ℝ), ouBrownian (brownianShift r ωπ)| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)))
    (hsup : ouDiffSup α R ωπ < ρ) :
    HasBackwardEnvelope (ouLevyPath α ωπ) (ouBrownianPath ωπ) C ∧
    ∀ s ∈ Set.Icc (-R) 0, |ouLevyPath α ωπ s - ouBrownianPath ωπ s| ≤ ρ := by
  have h1 : ouLevyPath α ωπ = fun s ↦ ouLevy α (levyShift α s ωπ) :=
    funext fun s ↦ ouLevyPath_eq_of_mem hL s
  have h2 : ouBrownianPath ωπ = fun s ↦ ouBrownian (brownianShift s ωπ) :=
    funext fun s ↦ ouBrownianPath_eq_of_mem hBm s
  refine ⟨(hasBackwardEnvelope_iff _ _ _).mpr fun s hs ↦ by simpa only [h1, h2] using hEnvRaw s hs,
    fun s hs ↦ ?_⟩
  have hcad : IsCadlag
      (fun t : ℝ ↦ ouLevy α (levyShift α t ωπ) - ouBrownian (brownianShift t ωπ)) :=
    (isCadlag_ouLevy_shift hα1 hα2 hL).continuous_comp₂
      (continuous_ouBrownian_shift hBm).isCadlag continuous_sub
  rw [h1, h2]
  rw [ouDiffSup_def] at hsup
  exact (le_csSup (bddAbove_abs_image_of_isCadlag hcad (a := -R) (b := R))
    ⟨s, ⟨hs.1, hs.2.trans hR⟩, rfl⟩).trans hsup.le

/-- Clean linear-in-`R*ρ` upper bound on `pathPerturbErr γ C R ρ` when `1 ≤ R`, `0 ≤ ρ ≤ 1`,
`R * ρ ≤ 1`. -/
private lemma pathPerturbErr_le {γ C R ρ : ℝ} (hR1 : 1 ≤ R) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hRρ : R * ρ ≤ 1) :
    pathPerturbErr γ C R ρ ≤
      (1 + 2 * envExpConst γ C) * Real.exp (-(γ / 2) * R) + (2 * Real.exp 3) * (R * ρ) := by
  rw [pathPerturbErr_def]
  refine add_le_add le_rfl ?_
  have h1 : R * ρ + ρ ≤ 2 * (R * ρ) := by nlinarith
  have h2 : Real.exp ((2 * R + 1) * ρ) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by nlinarith)
  calc (R * ρ + ρ) * Real.exp ((2 * R + 1) * ρ)
      ≤ (2 * (R * ρ)) * Real.exp 3 := mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)
    _ = (2 * Real.exp 3) * (R * ρ) := by ring

/-- Algebraic tail+small-`ρ` domination helper. -/
private lemma exists_R_rho_bound {γ ε : ℝ} (R₀ ρ₀ a₁ a₂ b₁ b₂ : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hρ₀ : 0 < ρ₀)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    ∃ R ≥ max R₀ 1, ∃ ρ > 0, ρ ≤ min ρ₀ (min 1 (1 / R)) ∧
      a₁ * (R * ρ) + a₂ * ((ρ * Real.exp ρ) * Real.exp (R * ρ)) +
        b₁ * ρ + b₂ * Real.exp (-(γ / 2) * R) < ε := by
  have hden1 : 0 < b₂ + 1 := by linarith
  obtain ⟨R, hR, hexpR⟩ := exists_ge_exp_neg_mul_le R₀ (half_pos hγ)
    (show 0 < ε / (2 * (b₂ + 1)) by positivity)
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos ((le_max_right R₀ 1).trans hR)
  have htail : b₂ * Real.exp (-(γ / 2) * R) < ε / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hexpR hb₂
    have hlt : b₂ * (ε / (2 * (b₂ + 1))) < ε / 2 := by
      have : b₂ / (b₂ + 1) < 1 := (div_lt_one hden1).mpr (by linarith)
      calc b₂ * (ε / (2 * (b₂ + 1))) = (b₂ / (b₂ + 1)) * (ε / 2) := by
            field_simp [hden1.ne']
        _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right this (half_pos hε)
        _ = ε / 2 := one_mul _
    exact lt_of_le_of_lt (by simpa only [neg_mul] using hmul) hlt
  let M : ℝ := a₁ * R + a₂ * Real.exp 1 * Real.exp 1 + b₁ + 1
  have hM_pos : 0 < M := by positivity
  let ρ : ℝ := min (min ρ₀ (min 1 (1 / R))) (ε / (4 * M))
  have hρ_pos : 0 < ρ :=
    lt_min (lt_min hρ₀ (lt_min one_pos (one_div_pos.mpr hR_pos))) (by positivity)
  have hρ_le_1 : ρ ≤ 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ_le_invR : ρ ≤ 1 / R :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hRρ_le_1 : R * ρ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hρ_le_invR hR_pos.le).trans_eq (mul_one_div_cancel hR_pos.ne')
  have h2 : a₂ * ((ρ * Real.exp ρ) * Real.exp (R * ρ)) ≤ (a₂ * Real.exp 1 * Real.exp 1) * ρ := by
    calc a₂ * ((ρ * Real.exp ρ) * Real.exp (R * ρ))
        ≤ a₂ * ((ρ * Real.exp 1) * Real.exp 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hρ_le_1) hρ_pos.le)
              (Real.exp_le_exp.mpr hRρ_le_1) (Real.exp_nonneg _) (by positivity)) ha₂
      _ = (a₂ * Real.exp 1 * Real.exp 1) * ρ := by ring
  have h3 : a₁ * (R * ρ) + (a₂ * Real.exp 1 * Real.exp 1) * ρ + b₁ * ρ ≤ M * ρ := by
    have : (a₁ * R + a₂ * Real.exp 1 * Real.exp 1 + b₁) ≤ M := by dsimp only [M]; linarith
    nlinarith
  have h4 : M * ρ ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le).trans_eq (by field_simp [hM_pos.ne'])
  exact ⟨R, hR, ρ, hρ_pos, min_le_left _ _, by linarith⟩

/-- Step 1 deterministic radius/tolerance selection for fixed `(C, B_ξ, K_ξ)`. -/
private lemma exists_R_rho_step1 {A : DiscretePositiveOperator H} {σ L μ' β₁ β₂ C B_ξ K_ξ ε : ℝ}
    {N : ℕ} {F : FractionalPowerSpace A σ → H} (hN : 1 ≤ N) (hF : IsNonlinearDrift A σ F L)
    (hβ₁ : β₁ ∈ Set.Ioo (A.eig (N - 1)) (A.eig N))
    (hβ₂ : β₂ ∈ Set.Ioo (A.eig (N - 1)) (A.eig N)) (hβ_lt : β₂ < β₁)
    (hcontr₁ : lpContractionConst A σ L N β₁ < 1) (hcontr₂ : lpContractionConst A σ L N β₂ < 1)
    (hle₁ : lpContractionConst A σ L N β₁ ≤ μ') (hle₂ : lpContractionConst A σ L N β₂ ≤ μ')
    (hμ'1 : μ' < 1) (hC : 0 < C) (hB : 0 ≤ B_ξ) (hK : 0 ≤ K_ξ) (hε : 0 < ε)
    (R₀ ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) :
    ∃ R ≥ max R₀ 1, ∃ ρ > 0, ρ ≤ min ρ₀ (min 1 (1 / R)) ∧
      ∀ {z₁ z₂ : ℝ → ℝ} (hz₁ : LocallyIntegrable z₁ volume) (hz₂ : LocallyIntegrable z₂ volume)
        (_ : HasBackwardEnvelope z₁ z₂ C) (_ : ∀ s ∈ Set.Icc (-R) 0, |z₁ s - z₂ s| ≤ ρ)
        {ξ₁ ξ₂ : FractionalPowerSpace A σ} (_ : ‖ξ₂‖ ≤ B_ξ) (_ : ‖ξ₁ - ξ₂‖ ≤ K_ξ * ρ)
        {t : ℝ}, t ≤ 0 →
          lpWeight β₁ z₁ t *
            ‖lpFixedPoint A hN hF hz₁ hβ₁ hcontr₁ ξ₁ t -
              lpFixedPoint A hN hF hz₂ hβ₂ hcontr₂ ξ₂ t‖ < ε := by
  let γ := min (β₁ - β₂) ((β₁ - A.eig (N - 1)) / 2)
  have hγ : 0 < γ := lt_min (sub_pos.mpr hβ_lt) (half_pos (sub_pos.mpr hβ₁.1))
  have h1μ : 0 < 1 - μ' := sub_pos.mpr hμ'1
  let K_ker := (A.eig (N - 1)) ^ σ / (β₁ - A.eig (N - 1)) +
    (σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β₁) ^ (1 - σ) + (A.eig N) ^ σ / (A.eig N - β₁))
  let K_err := 2 * L * (A.eig (N - 1)) ^ σ / (β₁ - A.eig (N - 1)) + lpHighConst A σ L N β₁
  have hKk_nn : 0 ≤ K_ker := by
    have h1 := Real.rpow_pos_of_pos (A.eig_pos (N - 1)) σ
    have h2 := Real.rpow_pos_of_pos (A.eig_pos N) σ
    have h3 := Real.Gamma_pos_of_pos (sub_pos.mpr hF.σ_lt_one)
    have h4 := Real.rpow_pos_of_pos (sub_pos.mpr hβ₁.2) (1 - σ)
    have h5 : 0 ≤ σ ^ σ := Real.rpow_nonneg hF.σ_nonneg σ
    have h6 := sub_pos.mpr hβ₁.2; have h7 := sub_pos.mpr hβ₁.1; positivity
  have hKe_nn : 0 ≤ K_err := add_nonneg
    (by have h1 := Real.rpow_nonneg (A.eig_nonneg (N - 1)) σ
        have h2 := sub_pos.mpr hβ₁.1; have h3 := hF.L_pos; positivity)
    (lpHighConst_nonneg A hF.σ_nonneg hF.σ_lt_one hF.L_pos N hβ₁.2)
  let c_E := (1 - μ')⁻¹ * (B_ξ + K_err * ((1 - μ')⁻¹ * B_ξ))
  let c₁ := c_E * (2 * Real.exp 3)
  let c₂ := (1 - μ')⁻¹ * (K_ker * (2 * L) * ((1 - μ')⁻¹ * B_ξ))
  let b₁ := (1 - μ')⁻¹ * K_ξ
  let b₂ := c_E * (1 + 2 * envExpConst γ C) + c₂ * envExpConst γ C
  have hL_nn : 0 ≤ L := hF.L_pos.le
  have hE_pos := (envExpConst_pos γ C).le
  have hcE_nn : 0 ≤ c_E := by positivity
  obtain ⟨R, hR, ρ, hρ_pos, hρ_le, hbd⟩ := exists_R_rho_bound (γ := γ) (ε := ε) R₀ ρ₀
    c₁ c₂ b₁ b₂ hγ hε hρ₀ (by positivity) (by positivity) (by positivity) (by positivity)
  refine ⟨R, hR, ρ, hρ_pos, hρ_le, fun {z₁ z₂} hz₁ hz₂ hEnv hClose {ξ₁ ξ₂} hξ₂ hξd {t} ht ↦ ?_⟩
  have hR1 : 1 ≤ R := (le_max_right R₀ 1).trans hR
  have hR_nn : 0 ≤ R := zero_le_one.trans hR1
  have hρ1 : ρ ≤ 1 := (hρ_le.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hRρ : R * ρ ≤ 1 :=
    (mul_le_mul_of_nonneg_left ((hρ_le.trans (min_le_right _ _)).trans (min_le_right _ _))
      hR_nn).trans_eq (mul_one_div_cancel (lt_of_lt_of_le one_pos hR1).ne')
  have hstep := norm_weightedDiff_lpFixedPoint_le hN hF hz₁ hz₂ hβ₁ hβ₂ hβ_lt hcontr₁ hcontr₂
    hle₁ hle₂ hμ'1 hC hR_nn hρ_pos.le hEnv hClose ξ₁ ξ₂ t ht
  have hE_nn : 0 ≤ pathPerturbErr γ C R ρ := pathPerturbErr_nonneg hR_nn hρ_pos.le
  have hE_le := pathPerturbErr_le (γ := γ) (C := C) hR1 hρ_pos.le hρ1 hRρ
  have hKd_nn : 0 ≤ (2 * L * (ρ * Real.exp ρ)) * Real.exp (R * ρ) +
      2 * L * envExpConst γ C * Real.exp (-(γ / 2) * R) :=
    add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) hE_pos) (Real.exp_nonneg _))
  have hmono : (1 - μ')⁻¹ * (‖ξ₁ - ξ₂‖ + pathPerturbErr γ C R ρ * ‖ξ₂‖ +
        (K_ker * ((2 * L * (ρ * Real.exp ρ)) * Real.exp (R * ρ) +
            2 * L * envExpConst γ C * Real.exp (-(γ / 2) * R)) +
          K_err * pathPerturbErr γ C R ρ) * ((1 - μ')⁻¹ * ‖ξ₂‖)) ≤
      c₁ * (R * ρ) + c₂ * ((ρ * Real.exp ρ) * Real.exp (R * ρ)) +
        b₁ * ρ + b₂ * Real.exp (-(γ / 2) * R) := by
    have h2 : pathPerturbErr γ C R ρ * ‖ξ₂‖ ≤ pathPerturbErr γ C R ρ * B_ξ :=
      mul_le_mul_of_nonneg_left hξ₂ hE_nn
    have h3 : (K_ker * ((2 * L * (ρ * Real.exp ρ)) * Real.exp (R * ρ) +
            2 * L * envExpConst γ C * Real.exp (-(γ / 2) * R)) +
          K_err * pathPerturbErr γ C R ρ) * ((1 - μ')⁻¹ * ‖ξ₂‖) ≤
        (K_ker * ((2 * L * (ρ * Real.exp ρ)) * Real.exp (R * ρ) +
            2 * L * envExpConst γ C * Real.exp (-(γ / 2) * R)) +
          K_err * pathPerturbErr γ C R ρ) * ((1 - μ')⁻¹ * B_ξ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ₂ (inv_nonneg.mpr h1μ.le))
        (add_nonneg (mul_nonneg hKk_nn hKd_nn) (mul_nonneg hKe_nn hE_nn))
    have h4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hξd h2) h3)
      (inv_nonneg.mpr h1μ.le)
    have h5 : (1 - μ')⁻¹ * (K_ξ * ρ + pathPerturbErr γ C R ρ * B_ξ +
          (K_ker * ((2 * L * (ρ * Real.exp ρ)) * Real.exp (R * ρ) +
              2 * L * envExpConst γ C * Real.exp (-(γ / 2) * R)) +
            K_err * pathPerturbErr γ C R ρ) * ((1 - μ')⁻¹ * B_ξ)) =
        c_E * pathPerturbErr γ C R ρ + c₂ * ((ρ * Real.exp ρ) * Real.exp (R * ρ)) +
          b₁ * ρ + (c₂ * envExpConst γ C) * Real.exp (-(γ / 2) * R) := by
      dsimp only [c_E, c₂, b₁]; ring
    rw [h5] at h4
    exact h4.trans (by
      have h6 := mul_le_mul_of_nonneg_left hE_le hcE_nn
      dsimp only [c₁, b₂]; linarith)
  exact lt_of_le_of_lt (hstep.trans hmono) hbd

/-- Inverse-weight bound on `[-R, 0]` under `|z r| ≤ Mz`. -/
private lemma inv_lpWeight_le_on_Icc {z : ℝ → ℝ} {β R Mz s : ℝ} (hz : LocallyIntegrable z volume)
    (hR : 0 ≤ R) (hMz : 0 ≤ Mz) (hs : s ∈ Set.Icc (-R) 0)
    (hbd : ∀ r ∈ Set.Icc (-R) 0, |z r| ≤ Mz) :
    (lpWeight β z s)⁻¹ ≤ Real.exp ((|β| + Mz) * R) := by
  have habs_s : |s| ≤ R := abs_le.mpr ⟨hs.1, hs.2.trans hR⟩
  have hint : |∫ r in (0 : ℝ)..s, z r| ≤ R * Mz := by
    rw [intervalIntegral.integral_symm, abs_neg]
    calc |∫ r in s..(0 : ℝ), z r|
        ≤ ∫ r in s..(0 : ℝ), |z r| := intervalIntegral.abs_integral_le_integral_abs hs.2
      _ ≤ ∫ _ in s..(0 : ℝ), Mz :=
          intervalIntegral.integral_mono_on hs.2
            (intervalIntegrable_of_locallyIntegrable hz s 0).abs intervalIntegrable_const
            fun r hr ↦ hbd r ⟨hs.1.trans hr.1, hr.2⟩
      _ = (0 - s) * Mz := by simp
      _ ≤ R * Mz := mul_le_mul_of_nonneg_right (by linarith [hs.1]) hMz
  rw [lpWeight_def, ← Real.exp_neg]
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(β * s) ≤ |β| * R := by
    calc -(β * s) ≤ |β * s| := neg_le_abs _
      _ = |β| * |s| := abs_mul _ _
      _ ≤ |β| * R := mul_le_mul_of_nonneg_left habs_s (abs_nonneg _)
  have h2 : ∫ r in (0 : ℝ)..s, z r ≤ R * Mz := (le_abs_self _).trans hint
  linarith

/-- Deterministic tube-closeness bound: if `|z₁ s|, |z₂ s| ≤ Mz`, `|z₁ s - z₂ s| ≤ ρ ≤ 1`,
`lpWeight β₁ z₁ s * ‖u₁ - u₂‖ < ε₁`, `‖u₂‖ ≤ U₂_bd`, and `(ε₁, ρ)` satisfy the tolerance caps,
then `‖e^{z₁ s} u₁ - e^{z₂ s} u₂‖ < δ_F`. -/
private lemma step2_tube_norm_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z₁ z₂ : ℝ → ℝ} {β₁ Mz W_inv U₂_bd ε₁ ρ δ_F s : ℝ} {u₁ u₂ : E}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hε₁ : 0 < ε₁) (hU₂_nn : 0 ≤ U₂_bd)
    (hz₁_le : |z₁ s| ≤ Mz) (hz₂_le : |z₂ s| ≤ Mz) (hclose : |z₁ s - z₂ s| ≤ ρ)
    (hw₁_pos : 0 < lpWeight β₁ z₁ s) (hw₁_inv : (lpWeight β₁ z₁ s)⁻¹ ≤ W_inv)
    (hstep1 : lpWeight β₁ z₁ s * ‖u₁ - u₂‖ < ε₁) (hu₂_norm : ‖u₂‖ ≤ U₂_bd)
    (hε₁_le : ε₁ ≤ δ_F / (2 * Real.exp Mz * W_inv))
    (hρ_le : ρ ≤ δ_F / (2 * Real.exp (Mz + 1) * (U₂_bd + 1))) (hW_pos : 0 < W_inv) :
    ‖Real.exp (z₁ s) • u₁ - Real.exp (z₂ s) • u₂‖ < δ_F := by
  have hu_diff : ‖u₁ - u₂‖ < W_inv * ε₁ := by
    calc ‖u₁ - u₂‖ = (lpWeight β₁ z₁ s)⁻¹ * (lpWeight β₁ z₁ s * ‖u₁ - u₂‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hw₁_pos.ne', one_mul]
      _ < (lpWeight β₁ z₁ s)⁻¹ * ε₁ := mul_lt_mul_of_pos_left hstep1 (inv_pos.mpr hw₁_pos)
      _ ≤ W_inv * ε₁ := mul_le_mul_of_nonneg_right hw₁_inv hε₁.le
  have hexp_diff : |Real.exp (z₁ s) - Real.exp (z₂ s)| ≤ Real.exp (Mz + 1) * ρ :=
    abs_exp_sub_exp_le_of_bound hρ0 hρ1 hz₂_le hclose
  have hrew : Real.exp (z₁ s) • u₁ - Real.exp (z₂ s) • u₂ =
      Real.exp (z₁ s) • (u₁ - u₂) + (Real.exp (z₁ s) - Real.exp (z₂ s)) • u₂ := by
    rw [smul_sub, sub_smul]; abel
  rw [hrew]
  have ht1 : ‖Real.exp (z₁ s) • (u₁ - u₂)‖ < δ_F / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hlt : Real.exp (z₁ s) * ‖u₁ - u₂‖ < Real.exp Mz * (W_inv * ε₁) :=
      lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans hz₁_le))
          (norm_nonneg _))
        (mul_lt_mul_of_pos_left hu_diff (Real.exp_pos _))
    exact hlt.trans_le ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hε₁_le hW_pos.le) (Real.exp_nonneg _)).trans_eq
      (by field_simp [(Real.exp_pos Mz).ne', hW_pos.ne']))
  have ht2 : ‖(Real.exp (z₁ s) - Real.exp (z₂ s)) • u₂‖ ≤ δ_F / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    have hU₂_ne : U₂_bd + 1 ≠ 0 := by linarith
    calc |Real.exp (z₁ s) - Real.exp (z₂ s)| * ‖u₂‖
        ≤ (Real.exp (Mz + 1) * ρ) * U₂_bd :=
          mul_le_mul hexp_diff hu₂_norm (norm_nonneg _) (by positivity)
      _ ≤ (Real.exp (Mz + 1) * (δ_F / (2 * Real.exp (Mz + 1) * (U₂_bd + 1)))) * (U₂_bd + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hρ_le (Real.exp_nonneg _))
            (by linarith) hU₂_nn (mul_nonneg (Real.exp_nonneg _) (hρ0.trans hρ_le))
      _ = δ_F / 2 := by field_simp [(Real.exp_pos (Mz + 1)).ne', hU₂_ne]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

/-- Pure arithmetic assembly for the Step 2 perturbation constant bound `≤ ε / 2`. -/
private lemma step2_perturbation_const_le {γ C R₂ ρ μ' L K_ker K_err κ ε : ℝ}
    (h1μ : 0 < 1 - μ') (hKk_nn : 0 ≤ K_ker) (hKe_nn : 0 ≤ K_err) (hR₂_ge_1 : 1 ≤ R₂)
    (hρ_pos : 0 < ρ) (hρ_le_1 : ρ ≤ 1) (hR₂ρ_le_1 : R₂ * ρ ≤ 1) (hκ_pos : 0 < κ)
    (hR₂_tail : (((1 - μ')⁻¹ * (1 + K_err * (1 - μ')⁻¹)) * (1 + 2 * envExpConst γ C) +
      (1 - μ')⁻¹ * (K_ker * (2 * L) * (1 - μ')⁻¹) * envExpConst γ C) *
      Real.exp (-(γ / 2) * R₂) < ε / 6)
    (hκ_eq : κ = ε / (6 * ((1 - μ')⁻¹ * (K_ker * Real.exp 1 * (1 - μ')⁻¹) + 1)))
    (hρ_e : ρ ≤ ε / (6 * (((1 - μ')⁻¹ * (1 + K_err * (1 - μ')⁻¹)) * (2 * Real.exp 3) * R₂ + 1))) :
    (1 - μ')⁻¹ * (pathPerturbErr γ C R₂ ρ +
      (K_ker * (κ * Real.exp (R₂ * ρ) + 2 * L * envExpConst γ C * Real.exp (-(γ / 2) * R₂)) +
        K_err * pathPerturbErr γ C R₂ ρ) * (1 - μ')⁻¹) ≤ ε / 2 := by
  set c₂_E := (1 - μ')⁻¹ * (1 + K_err * (1 - μ')⁻¹)
  set c_κ := (1 - μ')⁻¹ * (K_ker * Real.exp 1 * (1 - μ')⁻¹) + 1
  set c₂_rho := c₂_E * (2 * Real.exp 3) * R₂ + 1
  have hc₂E_nn : 0 ≤ c₂_E := by positivity
  have hcκ_pos : 0 < c_κ := by positivity
  have hc₂r_pos : 0 < c₂_rho := by positivity
  have hterm1 : c₂_E * ((2 * Real.exp 3) * (R₂ * ρ)) ≤ ε / 6 := by
    calc c₂_E * ((2 * Real.exp 3) * (R₂ * ρ)) = (c₂_E * (2 * Real.exp 3) * R₂) * ρ := by ring
      _ ≤ c₂_rho * (ε / (6 * c₂_rho)) :=
          mul_le_mul (by linarith) hρ_e hρ_pos.le hc₂r_pos.le
      _ = ε / 6 := by field_simp [hc₂r_pos.ne']
  have hterm2 : (1 - μ')⁻¹ * (K_ker * (κ * Real.exp (R₂ * ρ)) * (1 - μ')⁻¹) ≤ ε / 6 := by
    calc (1 - μ')⁻¹ * (K_ker * (κ * Real.exp (R₂ * ρ)) * (1 - μ')⁻¹)
        ≤ (1 - μ')⁻¹ * (K_ker * (κ * Real.exp 1) * (1 - μ')⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hR₂ρ_le_1) hκ_pos.le) hKk_nn)
            (inv_nonneg.mpr h1μ.le)) (inv_nonneg.mpr h1μ.le)
      _ = ((1 - μ')⁻¹ * (K_ker * Real.exp 1 * (1 - μ')⁻¹)) * κ := by ring
      _ ≤ c_κ * (ε / (6 * c_κ)) :=
          mul_le_mul (by linarith) (le_of_eq hκ_eq) hκ_pos.le hcκ_pos.le
      _ = ε / 6 := by field_simp [hcκ_pos.ne']
  have hE₂ := mul_le_mul_of_nonneg_left
    (pathPerturbErr_le (γ := γ) (C := C) hR₂_ge_1 hρ_pos.le hρ_le_1 hR₂ρ_le_1) hc₂E_nn
  have hsplit : (1 - μ')⁻¹ * (pathPerturbErr γ C R₂ ρ +
        (K_ker * (κ * Real.exp (R₂ * ρ) + 2 * L * envExpConst γ C * Real.exp (-(γ / 2) * R₂)) +
          K_err * pathPerturbErr γ C R₂ ρ) * (1 - μ')⁻¹) =
      c₂_E * pathPerturbErr γ C R₂ ρ +
      (1 - μ')⁻¹ * (K_ker * (κ * Real.exp (R₂ * ρ)) * (1 - μ')⁻¹) +
      ((1 - μ')⁻¹ * (K_ker * (2 * L) * (1 - μ')⁻¹) * envExpConst γ C) *
        Real.exp (-(γ / 2) * R₂) := by
    dsimp only [c₂_E]; ring
  rw [hsplit]
  have htail_eq : c₂_E * ((1 + 2 * envExpConst γ C) * Real.exp (-(γ / 2) * R₂)) +
      ((1 - μ')⁻¹ * (K_ker * (2 * L) * (1 - μ')⁻¹) * envExpConst γ C) *
        Real.exp (-(γ / 2) * R₂) =
      (c₂_E * (1 + 2 * envExpConst γ C) +
        (1 - μ')⁻¹ * (K_ker * (2 * L) * (1 - μ')⁻¹) * envExpConst γ C) *
        Real.exp (-(γ / 2) * R₂) := by ring
  linarith

/-- Unified Step 1 + Step 2 probabilistic convergence for random inputs `(ξ₁, ξ₀)` via the
two-radius DAG (`R₂ ≤ R₁`). -/
private lemma exists_goodEvent_step1_step2 {A : DiscretePositiveOperator H} {σ L μ : ℝ} {N : ℕ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (hFC1 : ContDiff ℝ 1 F)
    (hgap : HasSpectralGap A σ L μ N)
    (ξ₁ : ℝ → LevySampleSpace → lowModeSubspace A σ N)
    (ξ₀ : LevySampleSpace → lowModeSubspace A σ N) (hξ₀_m : Measurable ξ₀)
    (hξ_bd : ∀ C > 0, ∃ B_ξ ≥ 0, ∃ K_ξ ≥ 0,
      ∀ α ∈ Set.Ioo ((7 : ℝ) / 4) 2, ∀ ωπ ∈ levyTemperedSet α ∩ brownianTemperedSet,
        |ouLevyPath α ωπ 0| ≤ C → |ouBrownianPath ωπ 0| ≤ C →
        ‖(ξ₀ ωπ : FractionalPowerSpace A σ)‖ ≤ B_ξ ∧
        ∀ ρ ∈ Set.Icc (0 : ℝ) 1, |ouLevyPath α ωπ 0 - ouBrownianPath ωπ 0| ≤ ρ →
          ‖(ξ₁ α ωπ : FractionalPowerSpace A σ) - (ξ₀ ωπ : FractionalPowerSpace A σ)‖ ≤ K_ξ * ρ) :
    ∀ ε > 0, ∀ η > 0, ∃ α₀ ∈ Set.Ico ((7 : ℝ) / 4) 2, ∃ G : ℝ → Set LevySampleSpace,
      ∀ α ∈ Set.Ioo α₀ 2, levyProbMeasure (G α)ᶜ ≤ ENNReal.ofReal η ∧
        ∀ ωπ ∈ G α, ∀ hα : 1 < α ∧ α < 2,
          (∀ t ≤ 0, lpWeight (spectralBeta A σ L μ N) (ouLevyPath α ωπ) t *
            ‖lpFixedPointLevy A hF hgap hα.1 hα.2 ωπ (ξ₁ α ωπ).1 t -
              lpFixedPointBrownian A hF hgap ωπ (ξ₀ ωπ).1 t‖ < ε) ∧
          (∀ (h : FractionalPowerSpace A σ) {t : ℝ}, t ≤ 0 →
            lpWeight (spectralBeta A σ L μ N) (ouLevyPath α ωπ) t *
              ‖fderiv ℝ (fun ξ' ↦ lpFixedPointLevy A hF hgap hα.1 hα.2 ωπ ξ' t)
                  (ξ₁ α ωπ).1 h -
                fderiv ℝ (fun ξ' ↦ lpFixedPointBrownian A hF hgap ωπ ξ' t)
                  (ξ₀ ωπ).1 h‖ ≤ (ε / 2) * ‖h‖) := by
  intro ε hε η hη
  obtain ⟨δ, hδ_pos, μ', hμ'_mem, _, hθ⟩ :=
    exists_delta_spectralGap hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap
  let β₀ := spectralBeta A σ L μ N
  let β₁ := β₀ - δ; let β₂ := β₀ - 2 * δ; let β₃ := β₀ - 3 * δ
  have hβ₁_mem := (hθ δ ⟨hδ_pos.le, by linarith⟩).1
  have hβ₂_mem := (hθ (2 * δ) ⟨by linarith, by linarith⟩).1
  have hβ₃_mem := (hθ (3 * δ) ⟨by linarith, le_rfl⟩).1
  have hle₁ := (hθ δ ⟨hδ_pos.le, by linarith⟩).2
  have hle₂ := (hθ (2 * δ) ⟨by linarith, by linarith⟩).2
  have hle₃ := (hθ (3 * δ) ⟨by linarith, le_rfl⟩).2
  have hμ'1 : μ' < 1 := hμ'_mem.2
  have h1μ : 0 < 1 - μ' := sub_pos.mpr hμ'1
  have hcontr₁ : lpContractionConst A σ L N β₁ < 1 := lt_of_le_of_lt hle₁ hμ'1
  have hcontr₂ : lpContractionConst A σ L N β₂ < 1 := lt_of_le_of_lt hle₂ hμ'1
  have hβ₁_lt₀ : β₁ < β₀ := by dsimp only [β₁]; linarith
  have hβ₂_lt₁ : β₂ < β₁ := by dsimp only [β₁, β₂]; linarith
  have hβ₃_lt₂ : β₃ < β₂ := by dsimp only [β₂, β₃]; linarith
  have hβ₂_lt₀ : β₂ < β₀ := hβ₂_lt₁.trans hβ₁_lt₀
  -- Step A: uniform backward envelope `(C, E)` for `η / 3`.
  obtain ⟨C, hC, E, hE⟩ := exists_uniform_backward_envelope (η := η / 3) (by positivity)
  obtain ⟨B_ξ, hB_ξ, K_ξ, hK_ξ, hξ_props⟩ := hξ_bd C hC
  -- Step B: Step 2 radius `R₂ ≥ 1` and local derivative tolerance `κ > 0`.
  let γ := min (β₁ - β₂) ((β₁ - A.eig (N - 1)) / 2)
  have hγ : 0 < γ := lt_min (sub_pos.mpr hβ₂_lt₁) (half_pos (sub_pos.mpr hβ₁_mem.1))
  let K_ker := (A.eig (N - 1)) ^ σ / (β₁ - A.eig (N - 1)) +
    (σ ^ σ * Real.Gamma (1 - σ) / (A.eig N - β₁) ^ (1 - σ) + (A.eig N) ^ σ / (A.eig N - β₁))
  let K_err := 2 * L * (A.eig (N - 1)) ^ σ / (β₁ - A.eig (N - 1)) + lpHighConst A σ L N β₁
  have hKk_nn : 0 ≤ K_ker := by
    have h1 := Real.rpow_pos_of_pos (A.eig_pos (N - 1)) σ
    have h2 := Real.rpow_pos_of_pos (A.eig_pos N) σ
    have h3 := Real.Gamma_pos_of_pos (sub_pos.mpr hF.σ_lt_one)
    have h4 := Real.rpow_pos_of_pos (sub_pos.mpr hβ₁_mem.2) (1 - σ)
    have h5 : 0 ≤ σ ^ σ := Real.rpow_nonneg hF.σ_nonneg σ
    have h6 := sub_pos.mpr hβ₁_mem.2; have h7 := sub_pos.mpr hβ₁_mem.1; positivity
  have hKe_nn : 0 ≤ K_err := add_nonneg
    (by have h1 := Real.rpow_nonneg (A.eig_nonneg (N - 1)) σ
        have h2 := sub_pos.mpr hβ₁_mem.1; have h3 := hF.L_pos; positivity)
    (lpHighConst_nonneg A hF.σ_nonneg hF.σ_lt_one hF.L_pos N hβ₁_mem.2)
  let c₂_E := (1 - μ')⁻¹ * (1 + K_err * (1 - μ')⁻¹)
  let c₂_tail := c₂_E * (1 + 2 * envExpConst γ C) +
    (1 - μ')⁻¹ * (K_ker * (2 * L) * (1 - μ')⁻¹) * envExpConst γ C
  have hL_nn : 0 ≤ L := hF.L_pos.le
  have hE_pos := (envExpConst_pos γ C).le
  have hc₂E_nn : 0 ≤ c₂_E := by positivity
  have hc₂_tail_nn : 0 ≤ c₂_tail := by positivity
  obtain ⟨R₂, hR₂, hexpR₂⟩ := exists_ge_exp_neg_mul_le 1 (half_pos hγ)
    (show 0 < ε / (6 * (c₂_tail + 1)) by positivity)
  have hR₂_ge_1 : 1 ≤ R₂ := (le_max_right 1 1).trans hR₂
  have hR₂_pos : 0 < R₂ := lt_of_lt_of_le one_pos hR₂_ge_1
  have hR₂_tail : c₂_tail * Real.exp (-(γ / 2) * R₂) < ε / 6 := by
    have hmul := mul_le_mul_of_nonneg_left hexpR₂ hc₂_tail_nn
    have hden : 0 < c₂_tail + 1 := by linarith
    have hlt : c₂_tail * (ε / (6 * (c₂_tail + 1))) < ε / 6 := by
      have : c₂_tail / (c₂_tail + 1) < 1 := (div_lt_one hden).mpr (by linarith)
      calc c₂_tail * (ε / (6 * (c₂_tail + 1))) = (c₂_tail / (c₂_tail + 1)) * (ε / 6) := by
            field_simp [hden.ne']
        _ < 1 * (ε / 6) := mul_lt_mul_of_pos_right this (by positivity)
        _ = ε / 6 := one_mul _
    exact lt_of_le_of_lt (by simpa only [neg_mul] using hmul) hlt
  let c_κ := (1 - μ')⁻¹ * (K_ker * Real.exp 1 * (1 - μ')⁻¹) + 1
  have hcκ_pos : 0 < c_κ := by positivity
  let κ : ℝ := ε / (6 * c_κ)
  have hκ_pos : 0 < κ := by positivity
  -- Step C: Brownian derivative-continuity event `B` for `(R₂, κ, η / 3)`.
  obtain ⟨δ_F, hδF_pos, B, _, hB_prob, hB_prop⟩ :=
    exists_good_fderiv_event hF hFC1 hgap hR₂_pos hκ_pos (by positivity : 0 < η / 3) hξ₀_m
  -- Step D: deterministic bounds on `[-R₂, 0]` to pick Step 1 accuracy `ε₁` and `ρ_cap`.
  let Mz : ℝ := C * (1 + R₂ ^ ((3 : ℝ) / 4))
  have hMz_nn : 0 ≤ Mz := by positivity
  let W_inv : ℝ := Real.exp ((|β₁| + Mz) * R₂)
  let W₂_inv : ℝ := Real.exp ((|β₂| + Mz) * R₂)
  let U₂_bd : ℝ := W₂_inv * ((1 - μ')⁻¹ * B_ξ)
  let ε₁ : ℝ := min ε (δ_F / (2 * Real.exp Mz * W_inv))
  have hε₁_pos : 0 < ε₁ := lt_min hε (by positivity)
  let c₂_rho : ℝ := c₂_E * (2 * Real.exp 3) * R₂ + 1
  have hc₂r_pos : 0 < c₂_rho := by positivity
  let ρ_cap : ℝ := min (min 1 (1 / R₂))
    (min (ε / (6 * c₂_rho)) (δ_F / (2 * Real.exp (Mz + 1) * (U₂_bd + 1))))
  have hρ_cap_pos : 0 < ρ_cap :=
    lt_min (lt_min one_pos (one_div_pos.mpr hR₂_pos)) (lt_min (by positivity) (by positivity))
  -- Step E: Step 1 radius `R₁ ≥ R₂` and `ρ ≤ ρ_cap`.
  obtain ⟨R₁, hR₁, ρ, hρ_pos, hρ_le, hstep1_bd⟩ := exists_R_rho_step1 hgap.N_pos hF hβ₁_mem hβ₂_mem
    hβ₂_lt₁ hcontr₁ hcontr₂ hle₁ hle₂ hμ'1 hC hB_ξ hK_ξ hε₁_pos R₂ ρ_cap hρ_cap_pos
  have hR₂_le_R₁ : R₂ ≤ R₁ := (le_max_left R₂ 1).trans hR₁
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hR₂_pos hR₂_le_R₁
  have hρ_le_cap : ρ ≤ ρ_cap := hρ_le.trans (min_le_left _ _)
  have hρ_le_1 : ρ ≤ 1 := hρ_le_cap.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hR₂ρ_le_1 : R₂ * ρ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hρ_le_cap.trans ((min_le_left _ _).trans (min_le_right _ _)))
      hR₂_pos.le).trans_eq (mul_one_div_cancel hR₂_pos.ne')
  have hstep2_const : (1 - μ')⁻¹ * (pathPerturbErr γ C R₂ ρ +
      (K_ker * (κ * Real.exp (R₂ * ρ) + 2 * L * envExpConst γ C * Real.exp (-(γ / 2) * R₂)) +
        K_err * pathPerturbErr γ C R₂ ρ) * (1 - μ')⁻¹) ≤ ε / 2 :=
    step2_perturbation_const_le h1μ hKk_nn hKe_nn hR₂_ge_1 hρ_pos hρ_le_1 hR₂ρ_le_1 hκ_pos
      hR₂_tail rfl (hρ_le_cap.trans ((min_le_right _ _).trans (min_le_left _ _)))
  -- Step F: threshold `α₀ ∈ [7/4, 2)` for `ouDiffSup α R₁ < ρ`.
  obtain ⟨α₀, hα₀_mem, hOU_prob⟩ :=
    exists_alpha0_ouDiffSup hR₁_pos hρ_pos (by positivity : 0 < η / 3)
  let G : ℝ → Set LevySampleSpace := fun α ↦
    E α ∩ B ∩ {ωπ : LevySampleSpace | ouDiffSup α R₁ ωπ < ρ}
  refine ⟨α₀, hα₀_mem, G, fun α hα ↦ ?_⟩
  have hα_74 : α ∈ Set.Ico ((7 : ℝ) / 4) 2 := ⟨hα₀_mem.1.trans hα.1.le, hα.2⟩
  have hα_Ioo : α ∈ Set.Ioo ((7 : ℝ) / 4) 2 := ⟨lt_of_le_of_lt hα₀_mem.1 hα.1, hα.2⟩
  obtain ⟨_, hE_sub, hE_prob, hE_env⟩ := hE α hα_74
  refine ⟨?_, fun ωπ hω hα_int ↦ ?_⟩
  · have hcompl : (G α)ᶜ ⊆ (E α)ᶜ ∪ Bᶜ ∪ {ωπ | ρ ≤ ouDiffSup α R₁ ωπ} := fun ωπ h ↦ by
      simp only [G, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, not_lt,
        Set.mem_union] at h ⊢
      by_cases h1 : ωπ ∈ E α
      · by_cases h2 : ωπ ∈ B
        · exact Or.inr (h ⟨h1, h2⟩)
        · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
    calc levyProbMeasure (G α)ᶜ
        ≤ levyProbMeasure ((E α)ᶜ ∪ Bᶜ ∪ {ωπ | ρ ≤ ouDiffSup α R₁ ωπ}) := measure_mono hcompl
      _ ≤ levyProbMeasure (E α)ᶜ + levyProbMeasure Bᶜ +
            levyProbMeasure {ωπ | ρ ≤ ouDiffSup α R₁ ωπ} :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) :=
          add_le_add (add_le_add hE_prob.le hB_prob.le) (hOU_prob α hα).le
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  · obtain ⟨⟨hωE, hωB⟩, hωSup⟩ := hω
    obtain ⟨hL_mem, hBm_mem⟩ := hE_sub hωE
    obtain ⟨hEnv, hClose₁⟩ :=
      envelope_and_close_of_mem hα_int.1 hα_int.2 hR₁_pos.le hL_mem hBm_mem (hE_env ωπ hωE) hωSup
    have hEnv' := (hasBackwardEnvelope_iff _ _ _).mp hEnv
    have hClose₂ : ∀ s ∈ Set.Icc (-R₂) 0, |ouLevyPath α ωπ s - ouBrownianPath ωπ s| ≤ ρ :=
      fun s hs ↦ hClose₁ s ⟨by linarith [hs.1], hs.2⟩
    have hz0 := hEnv' 0 le_rfl
    have hz1_0 : |ouLevyPath α ωπ 0| ≤ C := by
      simpa [abs_zero, Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0)] using hz0.1
    have hz2_0 : |ouBrownianPath ωπ 0| ≤ C := by
      simpa [abs_zero, Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0)] using hz0.2.1
    obtain ⟨hξ₀_n, hξ₁_d⟩ := hξ_props α hα_Ioo ωπ ⟨hL_mem, hBm_mem⟩ hz1_0 hz2_0
    have hξ_diff := hξ₁_d ρ ⟨hρ_pos.le, hρ_le_1⟩ (hClose₁ 0 ⟨neg_nonpos.mpr hR₁_pos.le, le_rfl⟩)
    let z₁ := ouLevyPath α ωπ; let z₂ := ouBrownianPath ωπ
    have hz₁ := locallyIntegrable_ouLevyPath hα_int.1 hα_int.2 ωπ
    have hz₂ := locallyIntegrable_ouBrownianPath ωπ
    have hstep1_β₁ : ∀ t ≤ 0, lpWeight β₁ z₁ t *
        ‖lpFixedPoint A hgap.N_pos hF hz₁ hβ₁_mem hcontr₁ (ξ₁ α ωπ).1 t -
          lpFixedPoint A hgap.N_pos hF hz₂ hβ₂_mem hcontr₂ (ξ₀ ωπ).1 t‖ < ε₁ :=
      fun t ht ↦ hstep1_bd hz₁ hz₂ hEnv hClose₁ hξ₀_n hξ_diff ht
    have hfp1_eq : ∀ {t : ℝ}, t ≤ 0 →
        lpFixedPointLevy A hF hgap hα_int.1 hα_int.2 ωπ (ξ₁ α ωπ).1 t =
          lpFixedPoint A hgap.N_pos hF hz₁ hβ₁_mem hcontr₁ (ξ₁ α ωπ).1 t := fun ht ↦ by
      rw [lpFixedPointLevy_def]
      exact (lpFixedPoint_eq_of_le_beta A hgap.N_pos hF hz₁ hβ₁_mem (spectralBeta_mem A hF hgap)
        hcontr₁ (spectralBeta_contr A hF hgap) hβ₁_lt₀.le _ ht).symm
    have hfp2_eq : ∀ {t : ℝ}, t ≤ 0 →
        lpFixedPointBrownian A hF hgap ωπ (ξ₀ ωπ).1 t =
          lpFixedPoint A hgap.N_pos hF hz₂ hβ₂_mem hcontr₂ (ξ₀ ωπ).1 t := fun ht ↦ by
      rw [lpFixedPointBrownian_def]
      exact (lpFixedPoint_eq_of_le_beta A hgap.N_pos hF hz₂ hβ₂_mem (spectralBeta_mem A hF hgap)
        hcontr₂ (spectralBeta_contr A hF hgap) hβ₂_lt₀.le _ ht).symm
    have hweight_le : ∀ {t : ℝ}, t ≤ 0 → lpWeight β₀ z₁ t ≤ lpWeight β₁ z₁ t := fun {t} ht ↦ by
      rw [lpWeight_def, lpWeight_def]
      exact Real.exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonpos_right hβ₁_lt₀.le ht) _)
    have hPart1 : ∀ t ≤ 0, lpWeight β₀ z₁ t *
        ‖lpFixedPointLevy A hF hgap hα_int.1 hα_int.2 ωπ (ξ₁ α ωπ).1 t -
          lpFixedPointBrownian A hF hgap ωπ (ξ₀ ωπ).1 t‖ < ε := fun t ht ↦ by
      rw [hfp1_eq ht, hfp2_eq ht]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hweight_le ht) (norm_nonneg _))
        ((hstep1_β₁ t ht).trans_le (min_le_left _ _))
    -- Verify `hDF_close` on `[-R₂, 0]` via `hωB` and `step2_tube_norm_lt`.
    have h34 : (0 : ℝ) ≤ (3 : ℝ) / 4 := by norm_num
    have hz₁_Icc : ∀ r ∈ Set.Icc (-R₂) 0, |z₁ r| ≤ Mz := fun r hr ↦
      (hEnv' r hr.2).1.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (Real.rpow_le_rpow (abs_nonneg _)
          (abs_le.mpr ⟨hr.1, hr.2.trans hR₂_pos.le⟩) h34)) hC.le)
    have hz₂_Icc : ∀ r ∈ Set.Icc (-R₂) 0, |z₂ r| ≤ Mz := fun r hr ↦
      (hEnv' r hr.2).2.1.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (Real.rpow_le_rpow (abs_nonneg _)
          (abs_le.mpr ⟨hr.1, hr.2.trans hR₂_pos.le⟩) h34)) hC.le)
    have hDF_close : ∀ s ∈ Set.Icc (-R₂) 0,
        ‖fderiv ℝ F (Real.exp (z₁ s) •
            lpFixedPoint A hgap.N_pos hF hz₁ hβ₁_mem hcontr₁ (ξ₁ α ωπ).1 s) -
          fderiv ℝ F (Real.exp (z₂ s) •
            lpFixedPoint A hgap.N_pos hF hz₂ hβ₂_mem hcontr₂ (ξ₀ ωπ).1 s)‖ ≤ κ := fun s hs ↦ by
      rw [← hfp2_eq hs.2]; refine hB_prop ωπ hωB s hs _ ?_; rw [hfp2_eq hs.2]
      have hu₂_norm : ‖lpFixedPoint A hgap.N_pos hF hz₂ hβ₂_mem hcontr₂ (ξ₀ ωπ).1 s‖ ≤ U₂_bd := by
        have hψ₂ := (norm_lpFixedPointWeighted_le_inv_mul hgap.N_pos hF hz₂ hβ₂_mem hcontr₂ hle₂
          hμ'1 (ξ₀ ωπ).1).trans (mul_le_mul_of_nonneg_left hξ₀_n (inv_nonneg.mpr h1μ.le))
        rw [lpFixedPoint_def]
        exact (norm_fromWeightedBack_le β₂ z₂ _ hs.2).trans
          (mul_le_mul (inv_lpWeight_le_on_Icc hz₂ hR₂_pos.le hMz_nn hs hz₂_Icc) hψ₂
            (norm_nonneg _) (Real.exp_nonneg _))
      exact step2_tube_norm_lt hρ_pos.le hρ_le_1 hε₁_pos (by positivity)
        (hz₁_Icc s hs) (hz₂_Icc s hs) (hClose₂ s hs) (lpWeight_pos β₁ z₁ s)
        (inv_lpWeight_le_on_Icc hz₁ hR₂_pos.le hMz_nn hs hz₁_Icc) (hstep1_β₁ s hs.2) hu₂_norm
        (min_le_right _ _) (hρ_le_cap.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (Real.exp_pos _)
    have hz₁_bdd : ∀ T ≥ 0, BddAbove ((fun t ↦ |z₁ t|) '' Set.Icc (-T) 0) :=
      fun T _ ↦ (locallyBoundedMeasurable_ouLevyPath hα_int.1 hα_int.2 ωπ).bddAbove_abs_Icc (-T) 0
    have hz₂_bdd : ∀ T ≥ 0, BddAbove ((fun t ↦ |z₂ t|) '' Set.Icc (-T) 0) :=
      fun T _ ↦ (locallyBoundedMeasurable_ouBrownianPath ωπ).bddAbove_abs_Icc (-T) 0
    refine ⟨hPart1, fun h {t} ht ↦ ?_⟩
    have hfun1 : (fun ξ' ↦ lpFixedPointLevy A hF hgap hα_int.1 hα_int.2 ωπ ξ' t) =
        fun ξ' ↦ lpFixedPoint A hgap.N_pos hF hz₁ hβ₁_mem hcontr₁ ξ' t := funext fun ξ' ↦ by
      rw [lpFixedPointLevy_def]
      exact (lpFixedPoint_eq_of_le_beta A hgap.N_pos hF hz₁ hβ₁_mem (spectralBeta_mem A hF hgap)
        hcontr₁ (spectralBeta_contr A hF hgap) hβ₁_lt₀.le ξ' ht).symm
    have hfun2 : (fun ξ' ↦ lpFixedPointBrownian A hF hgap ωπ ξ' t) =
        fun ξ' ↦ lpFixedPoint A hgap.N_pos hF hz₂ hβ₂_mem hcontr₂ ξ' t := funext fun ξ' ↦ by
      rw [lpFixedPointBrownian_def]
      exact (lpFixedPoint_eq_of_le_beta A hgap.N_pos hF hz₂ hβ₂_mem (spectralBeta_mem A hF hgap)
        hcontr₂ (spectralBeta_contr A hF hgap) hβ₂_lt₀.le ξ' ht).symm
    rw [hfun1, hfun2]
    have hst := norm_weightedDiff_fderiv_lpFixedPoint_le hgap.N_pos hF hFC1 hz₁ hz₂ hz₁_bdd hz₂_bdd
      hβ₁_mem hβ₂_mem hβ₃_mem hβ₂_lt₁ hβ₃_lt₂ hcontr₁ hcontr₂ hle₁ hle₂ hle₃ hμ'1 hC hR₂_pos.le
      hρ_pos.le hκ_pos.le hEnv hClose₂ (ξ₁ α ωπ).1 (ξ₀ ωπ).1 hDF_close h ht
    exact (mul_le_mul_of_nonneg_right (hweight_le ht) (norm_nonneg _)).trans
      (hst.trans (mul_le_mul_of_nonneg_right hstep2_const (norm_nonneg h)))

/-- Shared helper relating `fderiv ℝ (lpGraphMap ...)` at `spectralBeta` to `projQSub` composed
with `fderiv` of `lpFixedPoint` evaluated at `t = 0`. -/
private lemma fderiv_lpGraphMap_apply_eq_eval_zero {A : DiscretePositiveOperator H} {σ L μ : ℝ}
    {N : ℕ} {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (hFC1 : ContDiff ℝ 1 F) (hgap : HasSpectralGap A σ L μ N) {z : ℝ → ℝ}
    (hz : LocallyIntegrable z volume)
    (hz_bdd : ∀ T ≥ 0, BddAbove ((fun t ↦ |z t|) '' Set.Icc (-T) 0))
    (ξ h : lowModeSubspace A σ N) :
    fderiv ℝ (lpGraphMap A hgap.N_pos hF hz (spectralBeta_mem A hF hgap)
        (spectralBeta_contr A hF hgap)) ξ h =
      projQSub A σ N (fderiv ℝ (fun ξ' ↦ lpFixedPoint A hgap.N_pos hF hz
        (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) ξ' 0) ξ.1 h.1) := by
  obtain ⟨δ, hδ_pos, μ', hμ'_mem, _, hθ⟩ :=
    exists_delta_spectralGap hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap
  let β₀ := spectralBeta A σ L μ N
  let β₁ := β₀ - δ
  have hβ₁_mem := (hθ δ ⟨hδ_pos.le, by linarith⟩).1
  have hβ_lt : β₁ < β₀ := by dsimp only [β₁]; linarith
  have hle₀ : lpContractionConst A σ L N β₀ ≤ μ' :=
    (lpContractionConst_le_mu hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap).trans hμ'_mem.1.le
  have hle₁ := (hθ δ ⟨hδ_pos.le, by linarith⟩).2
  have h1 := fderiv_lpGraphMap_apply A hgap.N_pos hF hFC1 hz hz_bdd (spectralBeta_mem A hF hgap)
    hβ₁_mem hβ_lt (spectralBeta_contr A hF hgap) hle₀ hle₁ hμ'_mem.2 ξ h
  have h2 := fderiv_lpFixedPoint_eval_eq_fromWeightedBack A hgap.N_pos hF hFC1 hz hz_bdd
    (spectralBeta_mem A hF hgap) hβ₁_mem hβ_lt (spectralBeta_contr A hF hgap)
    hle₀ hle₁ hμ'_mem.2 ξ.1 h.1 (t := 0) le_rfl
  rw [fromWeightedBack_zero] at h2
  rw [h1, h2]

/-- Auxiliary equality relating `fderiv ℝ (psiLevy ...)` to `projQSub` composed with `fderiv` of
`lpFixedPointLevy` at `t = 0`. -/
private lemma fderiv_psiLevy_apply_eq {A : DiscretePositiveOperator H} {σ L μ α : ℝ} {N : ℕ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (hFC1 : ContDiff ℝ 1 F)
    (hgap : HasSpectralGap A σ L μ N) (hα1 : 1 < α) (hα2 : α < 2) (ωπ : LevySampleSpace)
    (ξ h : lowModeSubspace A σ N) :
    fderiv ℝ (psiLevy A hF hgap hα1 hα2 ωπ) ξ h =
      projQSub A σ N (fderiv ℝ (fun ξ' ↦ lpFixedPointLevy A hF hgap hα1 hα2 ωπ ξ' 0) ξ.1 h.1) := by
  have hz := locallyIntegrable_ouLevyPath hα1 hα2 ωπ
  have hz_bdd : ∀ T ≥ 0, BddAbove ((fun t ↦ |ouLevyPath α ωπ t|) '' Set.Icc (-T) 0) :=
    fun T _ ↦ (locallyBoundedMeasurable_ouLevyPath hα1 hα2 ωπ).bddAbove_abs_Icc (-T) 0
  rw [show psiLevy A hF hgap hα1 hα2 ωπ = lpGraphMap A hgap.N_pos hF hz
    (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) from
    funext fun ξ' ↦ psiLevy_def A hF hgap hα1 hα2 ωπ ξ']
  rw [show (fun ξ' ↦ lpFixedPointLevy A hF hgap hα1 hα2 ωπ ξ' 0) =
    fun ξ' ↦ lpFixedPoint A hgap.N_pos hF hz (spectralBeta_mem A hF hgap)
      (spectralBeta_contr A hF hgap) ξ' 0 from funext fun _ ↦ lpFixedPointLevy_def ..]
  exact fderiv_lpGraphMap_apply_eq_eval_zero hF hFC1 hgap hz hz_bdd ξ h

/-- Auxiliary equality relating `fderiv ℝ (psiBrownian ...)` to `projQSub` composed with `fderiv`
of `lpFixedPointBrownian` at `t = 0`. -/
private lemma fderiv_psiBrownian_apply_eq {A : DiscretePositiveOperator H} {σ L μ : ℝ} {N : ℕ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (hFC1 : ContDiff ℝ 1 F)
    (hgap : HasSpectralGap A σ L μ N) (ωπ : LevySampleSpace) (ξ h : lowModeSubspace A σ N) :
    fderiv ℝ (psiBrownian A hF hgap ωπ) ξ h =
      projQSub A σ N (fderiv ℝ (fun ξ' ↦ lpFixedPointBrownian A hF hgap ωπ ξ' 0) ξ.1 h.1) := by
  have hz := locallyIntegrable_ouBrownianPath ωπ
  have hz_bdd : ∀ T ≥ 0, BddAbove ((fun t ↦ |ouBrownianPath ωπ t|) '' Set.Icc (-T) 0) :=
    fun T _ ↦ (locallyBoundedMeasurable_ouBrownianPath ωπ).bddAbove_abs_Icc (-T) 0
  rw [show psiBrownian A hF hgap ωπ = lpGraphMap A hgap.N_pos hF hz
    (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) from
    funext fun ξ' ↦ psiBrownian_def A hF hgap ωπ ξ']
  rw [show (fun ξ' ↦ lpFixedPointBrownian A hF hgap ωπ ξ' 0) =
    fun ξ' ↦ lpFixedPoint A hgap.N_pos hF hz (spectralBeta_mem A hF hgap)
      (spectralBeta_contr A hF hgap) ξ' 0 from funext fun _ ↦ lpFixedPointBrownian_def ..]
  exact fderiv_lpGraphMap_apply_eq_eval_zero hF hFC1 hgap hz hz_bdd ξ h

/-- Constant-input hypothesis verifier for Theorem 4.3. -/
private lemma const_input_bd {A : DiscretePositiveOperator H} {σ : ℝ} {N : ℕ}
    (ξ : lowModeSubspace A σ N) :
    ∀ C > 0, ∃ B_ξ ≥ 0, ∃ K_ξ ≥ 0,
      ∀ α ∈ Set.Ioo ((7 : ℝ) / 4) 2, ∀ ωπ ∈ levyTemperedSet α ∩ brownianTemperedSet,
        |ouLevyPath α ωπ 0| ≤ C → |ouBrownianPath ωπ 0| ≤ C →
        ‖(ξ : FractionalPowerSpace A σ)‖ ≤ B_ξ ∧
        ∀ ρ ∈ Set.Icc (0 : ℝ) 1, |ouLevyPath α ωπ 0 - ouBrownianPath ωπ 0| ≤ ρ →
          ‖(ξ : FractionalPowerSpace A σ) - (ξ : FractionalPowerSpace A σ)‖ ≤ K_ξ * ρ :=
  fun _ _ ↦ ⟨‖(ξ : FractionalPowerSpace A σ)‖, norm_nonneg _, 0, le_rfl,
    fun _ _ _ _ _ _ ↦ ⟨le_rfl, fun _ _ _ ↦ by simp⟩⟩

/-- Conjugated-input hypothesis verifier for Theorem 4.4. -/
private lemma conj_input_bd {A : DiscretePositiveOperator H} {σ : ℝ} {N : ℕ}
    (ξ : lowModeSubspace A σ N) :
    ∀ C > 0, ∃ B_ξ ≥ 0, ∃ K_ξ ≥ 0,
      ∀ α ∈ Set.Ioo ((7 : ℝ) / 4) 2, ∀ ωπ ∈ levyTemperedSet α ∩ brownianTemperedSet,
        |ouLevyPath α ωπ 0| ≤ C → |ouBrownianPath ωπ 0| ≤ C →
        ‖((Real.exp (-ouBrownianPath ωπ 0) • ξ : lowModeSubspace A σ N) :
            FractionalPowerSpace A σ)‖ ≤ B_ξ ∧
        ∀ ρ ∈ Set.Icc (0 : ℝ) 1, |ouLevyPath α ωπ 0 - ouBrownianPath ωπ 0| ≤ ρ →
          ‖((Real.exp (-ouLevyPath α ωπ 0) • ξ : lowModeSubspace A σ N) :
              FractionalPowerSpace A σ) -
            ((Real.exp (-ouBrownianPath ωπ 0) • ξ : lowModeSubspace A σ N) :
              FractionalPowerSpace A σ)‖ ≤ K_ξ * ρ := fun C _ ↦ by
  refine ⟨Real.exp C * ‖(ξ : FractionalPowerSpace A σ)‖, by positivity,
    Real.exp (C + 1) * ‖(ξ : FractionalPowerSpace A σ)‖, by positivity,
    fun α _ ωπ _ _ hz2 ↦ ⟨?_, fun ρ hρ hdiff ↦ ?_⟩⟩
  · change ‖Real.exp (-ouBrownianPath ωπ 0) • (ξ : FractionalPowerSpace A σ)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ((neg_le_abs _).trans hz2)) (norm_nonneg _)
  · change ‖Real.exp (-ouLevyPath α ωπ 0) • (ξ : FractionalPowerSpace A σ) -
        Real.exp (-ouBrownianPath ωπ 0) • (ξ : FractionalPowerSpace A σ)‖ ≤ _
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hexp : |Real.exp (-ouLevyPath α ωπ 0) - Real.exp (-ouBrownianPath ωπ 0)| ≤
        Real.exp (C + 1) * ρ := by
      refine abs_exp_sub_exp_le_of_bound hρ.1 hρ.2 (by rwa [abs_neg]) ?_
      rw [show -ouLevyPath α ωπ 0 - -ouBrownianPath ωπ 0 =
        -(ouLevyPath α ωπ 0 - ouBrownianPath ωπ 0) by ring, abs_neg]
      exact hdiff
    calc |Real.exp (-ouLevyPath α ωπ 0) - Real.exp (-ouBrownianPath ωπ 0)| *
          ‖(ξ : FractionalPowerSpace A σ)‖
        ≤ (Real.exp (C + 1) * ρ) * ‖(ξ : FractionalPowerSpace A σ)‖ :=
          mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ = Real.exp (C + 1) * ‖(ξ : FractionalPowerSpace A σ)‖ * ρ := by ring

end Helpers

/-! ### 2. Theorem 4.3 (`\label{th:3-4.3}`): Convergence of $\psi^\alpha$ and $D_\xi \psi^\alpha$ -/

section Theorem43

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Step 1 good-event helper for a fixed `ξ : lowModeSubspace A σ N` (no `C¹` hypothesis). -/
private lemma exists_goodEvent_step1_const {A : DiscretePositiveOperator H} {σ L μ : ℝ} {N : ℕ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (hgap : HasSpectralGap A σ L μ N) (ξ : lowModeSubspace A σ N) :
    ∀ ε > 0, ∀ η > 0, ∃ α₀ ∈ Set.Ico ((7 : ℝ) / 4) 2, ∃ G : ℝ → Set LevySampleSpace,
      ∀ α ∈ Set.Ioo α₀ 2, levyProbMeasure (G α)ᶜ ≤ ENNReal.ofReal η ∧
        ∀ ωπ ∈ G α, ∀ hα : 1 < α ∧ α < 2, ∀ t ≤ 0,
          lpWeight (spectralBeta A σ L μ N) (ouLevyPath α ωπ) t *
            ‖lpFixedPointLevy A hF hgap hα.1 hα.2 ωπ ξ.1 t -
              lpFixedPointBrownian A hF hgap ωπ ξ.1 t‖ ≤ ε / 2 := by
  intro ε hε η hη
  obtain ⟨δ, hδ_pos, μ', hμ'_mem, _, hθ⟩ :=
    exists_delta_spectralGap hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap
  let β₀ := spectralBeta A σ L μ N
  let β₁ := β₀ - δ; let β₂ := β₀ - 2 * δ
  have hβ₁_mem := (hθ δ ⟨hδ_pos.le, by linarith⟩).1
  have hβ₂_mem := (hθ (2 * δ) ⟨by linarith, by linarith⟩).1
  have hle₁ := (hθ δ ⟨hδ_pos.le, by linarith⟩).2
  have hle₂ := (hθ (2 * δ) ⟨by linarith, by linarith⟩).2
  have hcontr₁ : lpContractionConst A σ L N β₁ < 1 := lt_of_le_of_lt hle₁ hμ'_mem.2
  have hcontr₂ : lpContractionConst A σ L N β₂ < 1 := lt_of_le_of_lt hle₂ hμ'_mem.2
  have hβ₁_lt₀ : β₁ < β₀ := by dsimp only [β₁]; linarith
  have hβ₂_lt₁ : β₂ < β₁ := by dsimp only [β₁, β₂]; linarith
  obtain ⟨C, hC, E, hE⟩ := exists_uniform_backward_envelope (η := η / 2) (half_pos hη)
  obtain ⟨R, hR, ρ, hρ_pos, _, hstep1_bd⟩ := exists_R_rho_step1 hgap.N_pos hF hβ₁_mem hβ₂_mem
    hβ₂_lt₁ hcontr₁ hcontr₂ hle₁ hle₂ hμ'_mem.2 hC (norm_nonneg ξ.1) le_rfl (half_pos hε) 1 1
    one_pos
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos ((le_max_right 1 1).trans hR)
  obtain ⟨α₀, hα₀_mem, hOU_prob⟩ := exists_alpha0_ouDiffSup hR_pos hρ_pos (half_pos hη)
  refine ⟨α₀, hα₀_mem, fun α ↦ E α ∩ {ωπ | ouDiffSup α R ωπ < ρ}, fun α hα ↦ ?_⟩
  have hα_74 : α ∈ Set.Ico ((7 : ℝ) / 4) 2 := ⟨hα₀_mem.1.trans hα.1.le, hα.2⟩
  obtain ⟨_, hE_sub, hE_prob, hE_env⟩ := hE α hα_74
  refine ⟨?_, fun ωπ hω hα_int t ht ↦ ?_⟩
  · have hsub : (E α ∩ {ωπ | ouDiffSup α R ωπ < ρ})ᶜ ⊆ (E α)ᶜ ∪ {ωπ | ρ ≤ ouDiffSup α R ωπ} := by
      intro ωπ h; simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and,
        not_lt, Set.mem_union] at h ⊢
      exact (em (ωπ ∈ E α)).elim (fun h1 ↦ Or.inr (h h1)) Or.inl
    calc levyProbMeasure (E α ∩ {ωπ | ouDiffSup α R ωπ < ρ})ᶜ
        ≤ levyProbMeasure ((E α)ᶜ ∪ {ωπ | ρ ≤ ouDiffSup α R ωπ}) := measure_mono hsub
      _ ≤ levyProbMeasure (E α)ᶜ + levyProbMeasure {ωπ | ρ ≤ ouDiffSup α R ωπ} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
          add_le_add hE_prob.le (hOU_prob α hα).le
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]
  · obtain ⟨hL_mem, hBm_mem⟩ := hE_sub hω.1
    obtain ⟨hEnv, hClose⟩ :=
      envelope_and_close_of_mem hα_int.1 hα_int.2 hR_pos.le hL_mem hBm_mem (hE_env ωπ hω.1) hω.2
    have hz₁ := locallyIntegrable_ouLevyPath hα_int.1 hα_int.2 ωπ
    have hz₂ := locallyIntegrable_ouBrownianPath ωπ
    have hw : lpWeight β₀ (ouLevyPath α ωπ) t ≤ lpWeight β₁ (ouLevyPath α ωπ) t := by
      rw [lpWeight_def, lpWeight_def]; exact Real.exp_le_exp.mpr (by nlinarith [hβ₁_lt₀])
    have hfp1 : lpFixedPointLevy A hF hgap hα_int.1 hα_int.2 ωπ ξ.1 t =
        lpFixedPoint A hgap.N_pos hF hz₁ hβ₁_mem hcontr₁ ξ.1 t := by
      rw [lpFixedPointLevy_def]
      exact (lpFixedPoint_eq_of_le_beta A hgap.N_pos hF hz₁ hβ₁_mem (spectralBeta_mem A hF hgap)
        hcontr₁ (spectralBeta_contr A hF hgap) hβ₁_lt₀.le ξ.1 ht).symm
    have hfp2 : lpFixedPointBrownian A hF hgap ωπ ξ.1 t =
        lpFixedPoint A hgap.N_pos hF hz₂ hβ₂_mem hcontr₂ ξ.1 t := by
      rw [lpFixedPointBrownian_def]
      exact (lpFixedPoint_eq_of_le_beta A hgap.N_pos hF hz₂ hβ₂_mem (spectralBeta_mem A hF hgap)
        hcontr₂ (spectralBeta_contr A hF hgap) (hβ₂_lt₁.trans hβ₁_lt₀).le ξ.1 ht).symm
    rw [hfp1, hfp2]
    exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
      (hstep1_bd hz₁ hz₂ hEnv hClose le_rfl (by simp) ht).le

/-- Theorem 4.3, Step 1 (Eq. `(3-4.16)`):
$\|\bar{u}^\alpha(\cdot, \omega_{\ell^\alpha}, \xi) - \bar{u}(\cdot, \omega, \xi)
\|_{\mathcal{C}_\beta^{\alpha,-}} \to 0$ in probability as $\alpha \to 2^-$. -/
theorem tendstoInMeasure_weightedSup_lpFixedPointLevy_sub_brownian
    {A : DiscretePositiveOperator H} {σ L μ : ℝ} {N : ℕ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (hgap : HasSpectralGap A σ L μ N) (ξ : lowModeSubspace A σ N) :
    TendstoInMeasure levyProbMeasure
      (fun α ωπ ↦ if hα : 1 < α ∧ α < 2 then
        sSup ((fun t : ℝ ↦ lpWeight (spectralBeta A σ L μ N) (ouLevyPath α ωπ) t *
          ‖lpFixedPointLevy A hF hgap hα.1 hα.2 ωπ ξ.1 t -
            lpFixedPointBrownian A hF hgap ωπ ξ.1 t‖) '' Set.Iic 0) else 0)
      (𝓝[<] 2) (0 : LevySampleSpace → ℝ) := by
  refine tendstoInMeasure_of_goodEvent fun ε hε η hη ↦ ?_
  obtain ⟨α₀, hα₀, G, hG⟩ := exists_goodEvent_step1_const hF hgap ξ ε hε η hη
  refine ⟨α₀, hα₀, G, fun α hα ↦ ⟨(hG α hα).1, fun ωπ hω ↦ ?_⟩⟩
  have hα_int : 1 < α ∧ α < 2 := ⟨by linarith [hα₀.1, hα.1], hα.2⟩
  simp only [Pi.zero_apply, sub_zero, dite_eq_left hα_int]
  have hpt := (hG α hα).2 ωπ hω hα_int
  have hS_nn : 0 ≤ sSup ((fun t : ℝ ↦ lpWeight (spectralBeta A σ L μ N) (ouLevyPath α ωπ) t *
      ‖lpFixedPointLevy A hF hgap hα_int.1 hα_int.2 ωπ ξ.1 t -
        lpFixedPointBrownian A hF hgap ωπ ξ.1 t‖) '' Set.Iic 0) :=
    (mul_nonneg (lpWeight_nonneg _ _ 0) (norm_nonneg _)).trans
      (le_csSup ⟨ε / 2, by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht⟩ ⟨0, le_rfl, rfl⟩)
  rw [Real.norm_of_nonneg hS_nn]
  exact lt_of_le_of_lt (csSup_le ⟨_, ⟨0, le_rfl, rfl⟩⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht))
    (half_lt_self hε)

/-- Theorem 4.3, Step 2 (Eq. `(3-4.26)`):
$\|D_\xi \bar{u}^\alpha(\cdot, \omega_{\ell^\alpha}, \xi) - D_\xi \bar{u}(\cdot, \omega, \xi)
\|_{\mathcal{L}(P D(A^\sigma), \mathcal{C}_\beta^{\alpha,-})} \to 0$ in probability as
$\alpha \to 2^-$. -/
theorem tendstoInMeasure_weightedSup_fderiv_lpFixedPointLevy_sub_brownian
    {A : DiscretePositiveOperator H} {σ L μ : ℝ} {N : ℕ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (hFC1 : ContDiff ℝ 1 F)
    (hgap : HasSpectralGap A σ L μ N) (ξ : lowModeSubspace A σ N) :
    TendstoInMeasure levyProbMeasure
      (fun α ωπ ↦ if hα : 1 < α ∧ α < 2 then
        sSup ((fun t : ℝ ↦ lpWeight (spectralBeta A σ L μ N) (ouLevyPath α ωπ) t *
          ‖fderiv ℝ (fun ξ' : lowModeSubspace A σ N ↦
              lpFixedPointLevy A hF hgap hα.1 hα.2 ωπ ξ'.1 t) ξ -
            fderiv ℝ (fun ξ' : lowModeSubspace A σ N ↦
              lpFixedPointBrownian A hF hgap ωπ ξ'.1 t) ξ‖) '' Set.Iic 0) else 0)
      (𝓝[<] 2) (0 : LevySampleSpace → ℝ) := by
  refine tendstoInMeasure_of_goodEvent fun ε hε η hη ↦ ?_
  obtain ⟨α₀, hα₀, G, hG⟩ := exists_goodEvent_step1_step2 hF hFC1 hgap
    (fun _ _ ↦ ξ) (fun _ ↦ ξ) measurable_const (const_input_bd ξ) ε hε η hη
  refine ⟨α₀, hα₀, G, fun α hα ↦ ⟨(hG α hα).1, fun ωπ hω ↦ ?_⟩⟩
  have hα_int : 1 < α ∧ α < 2 := ⟨by linarith [hα₀.1, hα.1], hα.2⟩
  simp only [Pi.zero_apply, sub_zero, dite_eq_left hα_int]
  have hpt : ∀ t ≤ 0, lpWeight (spectralBeta A σ L μ N) (ouLevyPath α ωπ) t *
      ‖fderiv ℝ (fun ξ' : lowModeSubspace A σ N ↦
          lpFixedPointLevy A hF hgap hα_int.1 hα_int.2 ωπ ξ'.1 t) ξ -
        fderiv ℝ (fun ξ' : lowModeSubspace A σ N ↦
          lpFixedPointBrownian A hF hgap ωπ ξ'.1 t) ξ‖ ≤ ε / 2 := fun t ht ↦ by
    obtain ⟨δ, hδ_pos, μ', hμ'_mem, _, hθ⟩ :=
      exists_delta_spectralGap hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap
    let β₀ := spectralBeta A σ L μ N
    let β₁ := β₀ - δ
    have hβ₁_mem := (hθ δ ⟨hδ_pos.le, by linarith⟩).1
    have hβ_lt : β₁ < β₀ := by dsimp only [β₁]; linarith
    have hle₀ : lpContractionConst A σ L N β₀ ≤ μ' :=
      (lpContractionConst_le_mu hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap).trans hμ'_mem.1.le
    have hle₁ := (hθ δ ⟨hδ_pos.le, by linarith⟩).2
    have hsub1 : fderiv ℝ (fun ξ' : lowModeSubspace A σ N ↦
          lpFixedPointLevy A hF hgap hα_int.1 hα_int.2 ωπ ξ'.1 t) ξ =
        (fderiv ℝ (fun ξ' ↦ lpFixedPointLevy A hF hgap hα_int.1 hα_int.2 ωπ ξ' t) ξ.1).comp
          (lowModeSubspace A σ N).subtypeL := by
      have hfun : (fun ξ' ↦ lpFixedPointLevy A hF hgap hα_int.1 hα_int.2 ωπ ξ' t) =
          fun ξ' ↦ lpFixedPoint A hgap.N_pos hF
            (locallyIntegrable_ouLevyPath hα_int.1 hα_int.2 ωπ)
            (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) ξ' t :=
        funext fun _ ↦ lpFixedPointLevy_def ..
      have hd : DifferentiableAt ℝ
          (fun ξ' ↦ lpFixedPointLevy A hF hgap hα_int.1 hα_int.2 ωπ ξ' t) ξ.1 := by
        rw [hfun]
        exact (hasFDerivAt_lpFixedPoint_eval A hgap.N_pos hF hFC1
          (locallyIntegrable_ouLevyPath hα_int.1 hα_int.2 ωπ)
          (fun T _ ↦ (locallyBoundedMeasurable_ouLevyPath hα_int.1 hα_int.2 ωπ).bddAbove_abs_Icc
            (-T) 0)
          (spectralBeta_mem A hF hgap) hβ₁_mem hβ_lt
          (spectralBeta_contr A hF hgap) hle₀ hle₁ hμ'_mem.2 ξ.1 ht).differentiableAt
      exact (hd.hasFDerivAt.comp ξ (lowModeSubspace A σ N).subtypeL.hasFDerivAt).fderiv
    have hsub2 : fderiv ℝ (fun ξ' : lowModeSubspace A σ N ↦
          lpFixedPointBrownian A hF hgap ωπ ξ'.1 t) ξ =
        (fderiv ℝ (fun ξ' ↦ lpFixedPointBrownian A hF hgap ωπ ξ' t) ξ.1).comp
          (lowModeSubspace A σ N).subtypeL := by
      have hfun : (fun ξ' ↦ lpFixedPointBrownian A hF hgap ωπ ξ' t) =
          fun ξ' ↦ lpFixedPoint A hgap.N_pos hF (locallyIntegrable_ouBrownianPath ωπ)
            (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) ξ' t :=
        funext fun _ ↦ lpFixedPointBrownian_def ..
      have hd : DifferentiableAt ℝ
          (fun ξ' ↦ lpFixedPointBrownian A hF hgap ωπ ξ' t) ξ.1 := by
        rw [hfun]
        exact (hasFDerivAt_lpFixedPoint_eval A hgap.N_pos hF hFC1
          (locallyIntegrable_ouBrownianPath ωπ)
          (fun T _ ↦ (locallyBoundedMeasurable_ouBrownianPath ωπ).bddAbove_abs_Icc (-T) 0)
          (spectralBeta_mem A hF hgap) hβ₁_mem hβ_lt
          (spectralBeta_contr A hF hgap) hle₀ hle₁ hμ'_mem.2 ξ.1 ht).differentiableAt
      exact (hd.hasFDerivAt.comp ξ (lowModeSubspace A σ N).subtypeL.hasFDerivAt).fderiv
    rw [hsub1, hsub2]
    have hpos := lpWeight_pos β₀ (ouLevyPath α ωπ) t
    have hop : ‖(fderiv ℝ (fun ξ' ↦ lpFixedPointLevy A hF hgap hα_int.1 hα_int.2 ωπ ξ' t) ξ.1).comp
          (lowModeSubspace A σ N).subtypeL -
        (fderiv ℝ (fun ξ' ↦ lpFixedPointBrownian A hF hgap ωπ ξ' t) ξ.1).comp
          (lowModeSubspace A σ N).subtypeL‖ ≤ (lpWeight β₀ (ouLevyPath α ωπ) t)⁻¹ * (ε / 2) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
      have h2 := ((hG α hα).2 ωπ hω hα_int).2 h.1 ht
      have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
      have hnh : ‖(h : FractionalPowerSpace A σ)‖ = ‖h‖ := rfl
      simpa only [sub_apply, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
        Submodule.coe_subtype, hnh, mul_assoc] using hmul
    exact (mul_le_mul_of_nonneg_left hop hpos.le).trans_eq
      (by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul])
  have hS_nn : 0 ≤ sSup ((fun t : ℝ ↦ lpWeight (spectralBeta A σ L μ N) (ouLevyPath α ωπ) t *
      ‖fderiv ℝ (fun ξ' : lowModeSubspace A σ N ↦
          lpFixedPointLevy A hF hgap hα_int.1 hα_int.2 ωπ ξ'.1 t) ξ -
        fderiv ℝ (fun ξ' : lowModeSubspace A σ N ↦
          lpFixedPointBrownian A hF hgap ωπ ξ'.1 t) ξ‖) '' Set.Iic 0) :=
    (mul_nonneg (lpWeight_nonneg _ _ 0) (norm_nonneg _)).trans
      (le_csSup ⟨ε / 2, by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht⟩ ⟨0, le_rfl, rfl⟩)
  rw [Real.norm_of_nonneg hS_nn]
  exact lt_of_le_of_lt (csSup_le ⟨_, ⟨0, le_rfl, rfl⟩⟩ (by rintro _ ⟨t, ht, rfl⟩; exact hpt t ht))
    (half_lt_self hε)

/-- Theorem 4.3 (`\label{th:3-4.3}`), Part 1:
$\|\psi^\alpha(\omega_{\ell^\alpha}, \xi) - \psi(\omega, \xi)\|_\sigma \to 0$ in probability as
$\alpha \to 2^-$. -/
theorem tendstoInMeasure_psiLevy {A : DiscretePositiveOperator H} {σ L μ : ℝ} {N : ℕ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (hgap : HasSpectralGap A σ L μ N) (ξ : lowModeSubspace A σ N) :
    TendstoInMeasure levyProbMeasure
      (fun α ωπ ↦ if hα : 1 < α ∧ α < 2 then psiLevy A hF hgap hα.1 hα.2 ωπ ξ else 0)
      (𝓝[<] 2) (fun ωπ ↦ psiBrownian A hF hgap ωπ ξ) := by
  refine tendstoInMeasure_of_goodEvent fun ε hε η hη ↦ ?_
  obtain ⟨α₀, hα₀, G, hG⟩ := exists_goodEvent_step1_const hF hgap ξ ε hε η hη
  refine ⟨α₀, hα₀, G, fun α hα ↦ ⟨(hG α hα).1, fun ωπ hω ↦ ?_⟩⟩
  have hα_int : 1 < α ∧ α < 2 := ⟨by linarith [hα₀.1, hα.1], hα.2⟩
  rw [dite_eq_left hα_int]
  have hpsi1 : psiLevy A hF hgap hα_int.1 hα_int.2 ωπ ξ =
      projQSub A σ N (lpFixedPointLevy A hF hgap hα_int.1 hα_int.2 ωπ ξ.1 0) := by
    rw [psiLevy_def, lpGraphMap_def, lpFixedPointLevy_def, lpFixedPoint_def, fromWeightedBack_zero]
  have hpsi2 : psiBrownian A hF hgap ωπ ξ =
      projQSub A σ N (lpFixedPointBrownian A hF hgap ωπ ξ.1 0) := by
    rw [psiBrownian_def, lpGraphMap_def, lpFixedPointBrownian_def, lpFixedPoint_def,
      fromWeightedBack_zero]
  rw [hpsi1, hpsi2, ← map_sub]
  have h0 := (hG α hα).2 ωπ hω hα_int 0 le_rfl
  rw [lpWeight_zero, one_mul] at h0
  exact lt_of_le_of_lt ((norm_projQSub_le A σ N _).trans h0) (half_lt_self hε)

/-- Theorem 4.3 (`\label{th:3-4.3}`), Part 2:
$\|D_\xi \psi^\alpha(\omega_{\ell^\alpha}, \xi) - D_\xi \psi(\omega, \xi)\| \to 0$ in
probability as $\alpha \to 2^-$. -/
theorem tendstoInMeasure_fderiv_psiLevy {A : DiscretePositiveOperator H} {σ L μ : ℝ} {N : ℕ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (hFC1 : ContDiff ℝ 1 F)
    (hgap : HasSpectralGap A σ L μ N) (ξ : lowModeSubspace A σ N) :
    TendstoInMeasure levyProbMeasure
      (fun α ωπ ↦ if hα : 1 < α ∧ α < 2 then fderiv ℝ (psiLevy A hF hgap hα.1 hα.2 ωπ) ξ else 0)
      (𝓝[<] 2) (fun ωπ ↦ fderiv ℝ (psiBrownian A hF hgap ωπ) ξ) := by
  refine tendstoInMeasure_of_goodEvent fun ε hε η hη ↦ ?_
  obtain ⟨α₀, hα₀, G, hG⟩ := exists_goodEvent_step1_step2 hF hFC1 hgap
    (fun _ _ ↦ ξ) (fun _ ↦ ξ) measurable_const (const_input_bd ξ) ε hε η hη
  refine ⟨α₀, hα₀, G, fun α hα ↦ ⟨(hG α hα).1, fun ωπ hω ↦ ?_⟩⟩
  have hα_int : 1 < α ∧ α < 2 := ⟨by linarith [hα₀.1, hα.1], hα.2⟩
  rw [dite_eq_left hα_int]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun h ↦ ?_)
    (half_lt_self hε)
  rw [sub_apply, fderiv_psiLevy_apply_eq hF hFC1 hgap hα_int.1 hα_int.2 ωπ ξ h,
    fderiv_psiBrownian_apply_eq hF hFC1 hgap ωπ ξ h, ← map_sub]
  have h0 := ((hG α hα).2 ωπ hω hα_int).2 h.1 (t := 0) le_rfl
  rw [lpWeight_zero, one_mul] at h0
  have hnh : ‖(h : FractionalPowerSpace A σ)‖ = ‖h‖ := rfl
  exact (norm_projQSub_le A σ N _).trans (by rwa [hnh] at h0)

end Theorem43

/-! ### 3. Theorem 4.4 (`\label{th: 3-4.4}`): Convergence of $\tilde{\psi}^\alpha$ and
$D_\xi \tilde{\psi}^\alpha$ -/

section Theorem44

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Theorem 4.4 (`\label{th: 3-4.4}`), Part 1:
$\|e^{z(\omega_{\ell^\alpha})} \psi^\alpha(\omega_{\ell^\alpha}, e^{-z(\omega_{\ell^\alpha})} \xi)
- e^{z(\omega)} \psi(\omega, e^{-z(\omega)} \xi)\|_\sigma \to 0$ in probability as
$\alpha \to 2^-$. -/
theorem tendstoInMeasure_conjPsiLevy {A : DiscretePositiveOperator H} {σ L μ : ℝ} {N : ℕ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L)
    (hgap : HasSpectralGap A σ L μ N) (ξ : lowModeSubspace A σ N) :
    TendstoInMeasure levyProbMeasure
      (fun α ωπ ↦ if hα : 1 < α ∧ α < 2 then conjPsiLevy A hF hgap hα.1 hα.2 ωπ ξ else 0)
      (𝓝[<] 2) (fun ωπ ↦ conjPsiBrownian A hF hgap ωπ ξ) := by
  refine tendstoInMeasure_of_goodEvent fun ε hε η hη ↦ ?_
  obtain ⟨δ, hδ_pos, μ', hμ'_mem, _, hθ⟩ :=
    exists_delta_spectralGap hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap
  let β₀ := spectralBeta A σ L μ N
  let β₁ := β₀ - δ; let β₂ := β₀ - 2 * δ
  have hβ₁_mem := (hθ δ ⟨hδ_pos.le, by linarith⟩).1
  have hβ₂_mem := (hθ (2 * δ) ⟨by linarith, by linarith⟩).1
  have hle₁ := (hθ δ ⟨hδ_pos.le, by linarith⟩).2
  have hle₂ := (hθ (2 * δ) ⟨by linarith, by linarith⟩).2
  have hcontr₁ : lpContractionConst A σ L N β₁ < 1 := lt_of_le_of_lt hle₁ hμ'_mem.2
  have hcontr₂ : lpContractionConst A σ L N β₂ < 1 := lt_of_le_of_lt hle₂ hμ'_mem.2
  have hβ₁_lt₀ : β₁ < β₀ := by dsimp only [β₁]; linarith
  have hβ₂_lt₁ : β₂ < β₁ := by dsimp only [β₁, β₂]; linarith
  obtain ⟨C, hC, E, hE⟩ := exists_uniform_backward_envelope (η := η / 2) (half_pos hη)
  obtain ⟨B_ξ, hB_ξ, K_ξ, hK_ξ, hξ_props⟩ := conj_input_bd ξ C hC
  have h1μ : 0 < 1 - μ' := sub_pos.mpr hμ'_mem.2
  let M_psi : ℝ := (1 - μ')⁻¹ * B_ξ + 1
  have hMpsi_pos : 0 < M_psi := by positivity
  let ε₁ : ℝ := ε / (2 * Real.exp C)
  let ρ_cap : ℝ := min 1 (ε / (2 * Real.exp (C + 1) * M_psi))
  obtain ⟨R, hR, ρ, hρ_pos, hρ_le, hstep1_bd⟩ := exists_R_rho_step1 hgap.N_pos hF hβ₁_mem hβ₂_mem
    hβ₂_lt₁ hcontr₁ hcontr₂ hle₁ hle₂ hμ'_mem.2 hC hB_ξ hK_ξ (by positivity : 0 < ε₁) 1 ρ_cap
    (lt_min one_pos (by positivity))
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos ((le_max_right 1 1).trans hR)
  have hρ_le_cap : ρ ≤ ρ_cap := hρ_le.trans (min_le_left _ _)
  have hρ_le_1 : ρ ≤ 1 := hρ_le_cap.trans (min_le_left _ _)
  obtain ⟨α₀, hα₀_mem, hOU_prob⟩ := exists_alpha0_ouDiffSup hR_pos hρ_pos (half_pos hη)
  refine ⟨α₀, hα₀_mem, fun α ↦ E α ∩ {ωπ | ouDiffSup α R ωπ < ρ}, fun α hα ↦ ?_⟩
  have hα_74 : α ∈ Set.Ico ((7 : ℝ) / 4) 2 := ⟨hα₀_mem.1.trans hα.1.le, hα.2⟩
  have hα_Ioo : α ∈ Set.Ioo ((7 : ℝ) / 4) 2 := ⟨lt_of_le_of_lt hα₀_mem.1 hα.1, hα.2⟩
  obtain ⟨_, hE_sub, hE_prob, hE_env⟩ := hE α hα_74
  refine ⟨?_, fun ωπ hω ↦ ?_⟩
  · have hsub : (E α ∩ {ωπ | ouDiffSup α R ωπ < ρ})ᶜ ⊆ (E α)ᶜ ∪ {ωπ | ρ ≤ ouDiffSup α R ωπ} := by
      intro ωπ h; simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and,
        not_lt, Set.mem_union] at h ⊢
      exact (em (ωπ ∈ E α)).elim (fun h1 ↦ Or.inr (h h1)) Or.inl
    calc levyProbMeasure (E α ∩ {ωπ | ouDiffSup α R ωπ < ρ})ᶜ
        ≤ levyProbMeasure ((E α)ᶜ ∪ {ωπ | ρ ≤ ouDiffSup α R ωπ}) := measure_mono hsub
      _ ≤ levyProbMeasure (E α)ᶜ + levyProbMeasure {ωπ | ρ ≤ ouDiffSup α R ωπ} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
          add_le_add hE_prob.le (hOU_prob α hα).le
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]
  · have hα_int : 1 < α ∧ α < 2 := ⟨by linarith [hα_74.1], hα.2⟩
    rw [dite_eq_left hα_int, conjPsiLevy_def, conjPsiBrownian_def]
    obtain ⟨hL_mem, hBm_mem⟩ := hE_sub hω.1
    obtain ⟨hEnv, hClose⟩ :=
      envelope_and_close_of_mem hα_int.1 hα_int.2 hR_pos.le hL_mem hBm_mem (hE_env ωπ hω.1) hω.2
    have hz0 := (hasBackwardEnvelope_iff _ _ _).mp hEnv 0 le_rfl
    have hz1_0 : |ouLevyPath α ωπ 0| ≤ C := by
      simpa [abs_zero, Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0)] using hz0.1
    have hz2_0 : |ouBrownianPath ωπ 0| ≤ C := by
      simpa [abs_zero, Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0)] using hz0.2.1
    obtain ⟨hξ₀_n, hξ₁_d⟩ := hξ_props α hα_Ioo ωπ ⟨hL_mem, hBm_mem⟩ hz1_0 hz2_0
    have h0_diff : |ouLevyPath α ωπ 0 - ouBrownianPath ωπ 0| ≤ ρ :=
      hClose 0 ⟨neg_nonpos.mpr hR_pos.le, le_rfl⟩
    have hξ_diff := hξ₁_d ρ ⟨hρ_pos.le, hρ_le_1⟩ h0_diff
    let ξ₁_v : lowModeSubspace A σ N := Real.exp (-ouLevyPath α ωπ 0) • ξ
    let ξ₂_v : lowModeSubspace A σ N := Real.exp (-ouBrownianPath ωπ 0) • ξ
    have hz₁ := locallyIntegrable_ouLevyPath hα_int.1 hα_int.2 ωπ
    have hz₂ := locallyIntegrable_ouBrownianPath ωπ
    have hpsi_diff : ‖psiLevy A hF hgap hα_int.1 hα_int.2 ωπ ξ₁_v -
        psiBrownian A hF hgap ωπ ξ₂_v‖ < ε₁ := by
      have hpsi1 : psiLevy A hF hgap hα_int.1 hα_int.2 ωπ ξ₁_v =
          projQSub A σ N (lpFixedPoint A hgap.N_pos hF hz₁ hβ₁_mem hcontr₁ ξ₁_v.1 0) := by
        rw [psiLevy_def, lpGraphMap_def]
        exact congrArg (projQSub A σ N)
          (lpFixedPoint_eq_of_le_beta A hgap.N_pos hF hz₁ hβ₁_mem (spectralBeta_mem A hF hgap)
            hcontr₁ (spectralBeta_contr A hF hgap) hβ₁_lt₀.le ξ₁_v.1 le_rfl).symm
      have hpsi2 : psiBrownian A hF hgap ωπ ξ₂_v =
          projQSub A σ N (lpFixedPoint A hgap.N_pos hF hz₂ hβ₂_mem hcontr₂ ξ₂_v.1 0) := by
        rw [psiBrownian_def, lpGraphMap_def]
        exact congrArg (projQSub A σ N)
          (lpFixedPoint_eq_of_le_beta A hgap.N_pos hF hz₂ hβ₂_mem (spectralBeta_mem A hF hgap)
            hcontr₂ (spectralBeta_contr A hF hgap) (hβ₂_lt₁.trans hβ₁_lt₀).le ξ₂_v.1 le_rfl).symm
      rw [hpsi1, hpsi2, ← map_sub]
      have hst := hstep1_bd hz₁ hz₂ hEnv hClose hξ₀_n hξ_diff (t := 0) le_rfl
      rw [lpWeight_zero, one_mul] at hst
      exact (norm_projQSub_le A σ N _).trans_lt hst
    have hpsi₂_norm : ‖psiBrownian A hF hgap ωπ ξ₂_v‖ ≤ (1 - μ')⁻¹ * B_ξ := by
      have hle₀ : lpContractionConst A σ L N β₀ ≤ μ' :=
        (lpContractionConst_le_mu hF.σ_nonneg hF.σ_lt_one hF.L_pos hgap).trans hμ'_mem.1.le
      have hfp := (norm_lpFixedPointWeighted_le_inv_mul hgap.N_pos hF hz₂
        (spectralBeta_mem A hF hgap) (spectralBeta_contr A hF hgap) hle₀ hμ'_mem.2 ξ₂_v.1).trans
        (mul_le_mul_of_nonneg_left hξ₀_n (inv_nonneg.mpr h1μ.le))
      rw [psiBrownian_def, lpGraphMap_def, lpFixedPoint_def, fromWeightedBack_zero]
      exact (norm_projQSub_le A σ N _).trans
        ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans hfp)
    have hrew : Real.exp (ouLevyPath α ωπ 0) • psiLevy A hF hgap hα_int.1 hα_int.2 ωπ ξ₁_v -
        Real.exp (ouBrownianPath ωπ 0) • psiBrownian A hF hgap ωπ ξ₂_v =
        Real.exp (ouLevyPath α ωπ 0) •
          (psiLevy A hF hgap hα_int.1 hα_int.2 ωπ ξ₁_v - psiBrownian A hF hgap ωπ ξ₂_v) +
        (Real.exp (ouLevyPath α ωπ 0) - Real.exp (ouBrownianPath ωπ 0)) •
          psiBrownian A hF hgap ωπ ξ₂_v := by
      rw [smul_sub, sub_smul]; abel
    change ‖Real.exp (ouLevyPath α ωπ 0) • psiLevy A hF hgap hα_int.1 hα_int.2 ωπ ξ₁_v -
      Real.exp (ouBrownianPath ωπ 0) • psiBrownian A hF hgap ωπ ξ₂_v‖ < ε
    rw [hrew]
    have ht1 : ‖Real.exp (ouLevyPath α ωπ 0) •
          (psiLevy A hF hgap hα_int.1 hα_int.2 ωπ ξ₁_v - psiBrownian A hF hgap ωπ ξ₂_v)‖ <
        ε / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc Real.exp (ouLevyPath α ωπ 0) *
            ‖psiLevy A hF hgap hα_int.1 hα_int.2 ωπ ξ₁_v - psiBrownian A hF hgap ωπ ξ₂_v‖
          < Real.exp C * ε₁ :=
            lt_of_le_of_lt (mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr ((le_abs_self _).trans hz1_0)) (norm_nonneg _))
              (mul_lt_mul_of_pos_left hpsi_diff (Real.exp_pos C))
        _ = ε / 2 := by dsimp only [ε₁]; field_simp [(Real.exp_pos C).ne']
    have ht2 : ‖(Real.exp (ouLevyPath α ωπ 0) - Real.exp (ouBrownianPath ωπ 0)) •
          psiBrownian A hF hgap ωπ ξ₂_v‖ ≤ ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hexp := abs_exp_sub_exp_le_of_bound hρ_pos.le hρ_le_1 hz2_0 h0_diff
      have hρ_e := hρ_le_cap.trans (min_le_right _ _)
      calc |Real.exp (ouLevyPath α ωπ 0) - Real.exp (ouBrownianPath ωπ 0)| *
            ‖psiBrownian A hF hgap ωπ ξ₂_v‖
          ≤ (Real.exp (C + 1) * ρ) * ((1 - μ')⁻¹ * B_ξ) :=
            mul_le_mul hexp hpsi₂_norm (norm_nonneg _) (by positivity)
        _ ≤ (Real.exp (C + 1) * (ε / (2 * Real.exp (C + 1) * M_psi))) * M_psi :=
            mul_le_mul (mul_le_mul_of_nonneg_left hρ_e (Real.exp_nonneg _))
              (by dsimp only [M_psi]; linarith) (by positivity) (by positivity)
        _ = ε / 2 := by field_simp [(Real.exp_pos (C + 1)).ne', hMpsi_pos.ne']
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

/-- Theorem 4.4 (`\label{th: 3-4.4}`), Part 2:
$\|D_\xi(e^{z(\omega_{\ell^\alpha})} \psi^\alpha(\omega_{\ell^\alpha},
e^{-z(\omega_{\ell^\alpha})} \xi)) - D_\xi(e^{z(\omega)} \psi(\omega,
e^{-z(\omega)} \xi))\| \to 0$ in probability as $\alpha \to 2^-$. -/
theorem tendstoInMeasure_fderiv_conjPsiLevy {A : DiscretePositiveOperator H} {σ L μ : ℝ} {N : ℕ}
    {F : FractionalPowerSpace A σ → H} (hF : IsNonlinearDrift A σ F L) (hFC1 : ContDiff ℝ 1 F)
    (hgap : HasSpectralGap A σ L μ N) (ξ : lowModeSubspace A σ N) :
    TendstoInMeasure levyProbMeasure
      (fun α ωπ ↦ if hα : 1 < α ∧ α < 2 then fderiv ℝ (conjPsiLevy A hF hgap hα.1 hα.2 ωπ) ξ else 0)
      (𝓝[<] 2) (fun ωπ ↦ fderiv ℝ (conjPsiBrownian A hF hgap ωπ) ξ) := by
  refine tendstoInMeasure_of_goodEvent fun ε hε η hη ↦ ?_
  have hξ₀_m : Measurable (fun ωπ : LevySampleSpace ↦
      Real.exp (-ouBrownianPath ωπ 0) • ξ) :=
    (Real.continuous_exp.measurable.comp measurable_ouBrownianPath_zero.neg).smul measurable_const
  obtain ⟨α₀, hα₀, G, hG⟩ := exists_goodEvent_step1_step2 hF hFC1 hgap
    (fun α ωπ ↦ Real.exp (-ouLevyPath α ωπ 0) • ξ)
    (fun ωπ ↦ Real.exp (-ouBrownianPath ωπ 0) • ξ) hξ₀_m (conj_input_bd ξ) ε hε η hη
  refine ⟨α₀, hα₀, G, fun α hα ↦ ⟨(hG α hα).1, fun ωπ hω ↦ ?_⟩⟩
  have hα_int : 1 < α ∧ α < 2 := ⟨by linarith [hα₀.1, hα.1], hα.2⟩
  rw [dite_eq_left hα_int]
  have hd1 : DifferentiableAt ℝ (psiLevy A hF hgap hα_int.1 hα_int.2 ωπ)
      (Real.exp (-ouLevyPath α ωπ 0) • ξ) :=
    ((contDiff_psiLevy A hF hgap hFC1 hα_int.1 hα_int.2 ωπ).differentiable
      one_ne_zero).differentiableAt
  have hd2 : DifferentiableAt ℝ (psiBrownian A hF hgap ωπ)
      (Real.exp (-ouBrownianPath ωπ 0) • ξ) :=
    ((contDiff_psiBrownian A hF hgap hFC1 ωπ).differentiable one_ne_zero).differentiableAt
  have hconj1 : conjPsiLevy A hF hgap hα_int.1 hα_int.2 ωπ =
      conjGraphMap (ouLevyPath α ωπ 0) (psiLevy A hF hgap hα_int.1 hα_int.2 ωπ) :=
    funext fun ζ ↦ by rw [conjPsiLevy_def, conjGraphMap_def]
  have hconj2 : conjPsiBrownian A hF hgap ωπ =
      conjGraphMap (ouBrownianPath ωπ 0) (psiBrownian A hF hgap ωπ) :=
    funext fun ζ ↦ by rw [conjPsiBrownian_def, conjGraphMap_def]
  rw [hconj1, hconj2, fderiv_conjGraphMap_eq (ouLevyPath α ωπ 0) hd1,
    fderiv_conjGraphMap_eq (ouBrownianPath ωπ 0) hd2]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun h ↦ ?_)
    (half_lt_self hε)
  rw [sub_apply, fderiv_psiLevy_apply_eq hF hFC1 hgap hα_int.1 hα_int.2 ωπ _ h,
    fderiv_psiBrownian_apply_eq hF hFC1 hgap ωπ _ h, ← map_sub]
  have h0 := ((hG α hα).2 ωπ hω hα_int).2 h.1 (t := 0) le_rfl
  rw [lpWeight_zero, one_mul] at h0
  have hnh : ‖(h : FractionalPowerSpace A σ)‖ = ‖h‖ := rfl
  exact (norm_projQSub_le A σ N _).trans (by rwa [hnh] at h0)

end Theorem44

end Papers.arxiv_2511_18461
