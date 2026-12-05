module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "A Smooth Analytical
   Approximation of the Prime Characteristic Function", arXiv:2504.14414 (v1),
   https://arxiv.org/abs/2504.14414v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14414.Defs
public import Papers.arxiv_2504_14414.Kernels

import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Smoothness and `n = 2` Scaling Behavior of `P(n)`

This module establishes the `C^∞` regularity of Semenov's smooth prime indicator `P(n)` on
`(0, ∞)` (Section 2.4, `main.tex:499-505`) and analyzes the `δ → 0⁺` limit at `n = 2` related
to the Section 2.1 scaling claim (`main.tex:457-460`), including an explicit refutation of
`1 - P(2) = O(ε + δ)`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_14414.smoothPrimeIndicator_contDiffOn`: `C^∞` smoothness of
  `smoothPrimeIndicator φ K δ ε p` on `Ioi 0` for any continuous density on `[0, 1]^3`, `δ > 0`,
  and smooth kernel `K ε p`.
- `Papers.arxiv_2504_14414.smoothPrimeIndicator_contDiffOn_of_admissible`,
  `Papers.arxiv_2504_14414.smoothPrimeIndicator_sine_contDiffOn`,
  `Papers.arxiv_2504_14414.smoothPrimeIndicator_gaussian_contDiffOn`: smoothness corollaries
  for admissible kernels, the sine kernel, and the modified Gaussian kernel.
- `Papers.arxiv_2504_14414.smoothPrimeIndicator_two_tendsto`,
  `Papers.arxiv_2504_14414.one_sub_smoothPrimeIndicator_two_tendsto_one`,
  `Papers.arxiv_2504_14414.one_sub_smoothPrimeIndicator_sine_two_tendsto_one`,
  `Papers.arxiv_2504_14414.one_sub_smoothPrimeIndicator_gaussian_two_tendsto_one`: `δ → 0⁺`
  limiting behavior of `P(2)` and `1 - P(2)` for fixed `ε > 0`.
- `Papers.arxiv_2504_14414.one_sub_smoothPrimeIndicator_two_not_O_add`: explicit refutation of
  the Section 2.1 `1 - P(2) = O(ε + δ)` claim (`main.tex:457-460`).

## Source correspondence

- `main.tex:499-505` (Section 2.4): `smoothPrimeIndicator_contDiffOn` and its corollaries.
- `main.tex:457-460` (Section 2.1): `one_sub_smoothPrimeIndicator_two_tendsto_one`,
  `one_sub_smoothPrimeIndicator_sine_two_tendsto_one`,
  `one_sub_smoothPrimeIndicator_gaussian_two_tendsto_one`, and
  `one_sub_smoothPrimeIndicator_two_not_O_add` at the prime `n = 2`.
-/

namespace Papers.arxiv_2504_14414

open Filter MeasureTheory Set Topology

public section

/-- The smooth prime characteristic approximation `P(x)` is `C^∞` on `(0, ∞)` whenever `φ` is
continuous on `[0, 1]^3`, `δ > 0`, and `K ε p` is `C^∞` on `ℝ`. -/
theorem smoothPrimeIndicator_contDiffOn {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    {δ ε : ℝ} {p : ℕ} (hφ : ContinuousOn φ unitCube)
    (hK : ContDiff ℝ (⊤ : ℕ∞) (K ε p)) (hδ : 0 < δ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (smoothPrimeIndicator φ K δ ε p) (Ioi (0 : ℝ)) := by
  let _ : CompactSpace ↥unitCube := isCompact_iff_compactSpace.mp isCompact_unitCube
  let μSub : Measure ↥unitCube := Measure.comap Subtype.val cubeMeasure
  have hm_cube : MeasurableSet unitCube :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hg_sub : Integrable (fun y : ↥unitCube ↦ φ y.1) μSub :=
    (integrableOn_iff_comap_subtypeVal hm_cube).mp
      (integrable_cubeMeasure_of_continuousOn hφ).integrableOn
  let W : Set (ℝ × (ℝ × ℝ × ℝ)) :=
    {w | 0 < w.1 ∧ 0 < yPerturb w.1 δ w.2.2.1 w.2.2.2}
  have hx_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ × (ℝ × ℝ × ℝ) ↦ xPerturb w.1 δ w.2.1) := by
    simp_rw [xPerturb_eq]
    exact contDiff_fst.add
      (contDiff_const.mul (contDiff_bumpPsi.comp (contDiff_fst.comp contDiff_snd)))
  have hy_cd :
      ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝ × (ℝ × ℝ × ℝ) ↦ yPerturb w.1 δ w.2.2.1 w.2.2.2) := by
    simp_rw [yPerturb_eq]
    exact (contDiff_const.add ((contDiff_fst.sub contDiff_const).mul
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).add
      (contDiff_const.mul
        (contDiff_bumpPsi.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
  have hW : IsOpen W :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const hy_cd.continuous)
  have hz_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : ℝ × (ℝ × ℝ × ℝ) ↦ zRatio w.1 δ w.2.1 w.2.2.1 w.2.2.2) W := by
    simp_rw [zRatio_eq]
    exact hx_cd.contDiffOn.div hy_cd.contDiffOn (fun w hw ↦ hw.2.ne')
  let F : ℝ × (ℝ × ℝ × ℝ) → ℝ := fun w ↦ K ε p (zRatio w.1 δ w.2.1 w.2.2.1 w.2.2.2)
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F W := hK.comp_contDiffOn hz_cd
  have hUW : ∀ x ∈ Ioi (0 : ℝ), ∀ y : ↥unitCube, (x, y.1) ∈ W :=
    fun _ hx y ↦ ⟨hx, yPerturb_pos hx hδ.le (mem_unitCube_iff.mp y.2).2.1⟩
  have h_int_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : ℝ ↦ ∫ y : ↥unitCube, φ y.1 • F (x, y.1) ∂μSub) (Ioi (0 : ℝ)) :=
    TauCeti.contDiffOn_integral_smul_of_contDiffOn hg_sub continuous_subtype_val hW hF_cd hUW
  refine h_int_cd.congr fun x hx ↦ ?_
  rw [smoothPrimeIndicator_eq_cubeMeasure hφ hK.continuous hx hδ.le]
  have hrest : cubeMeasure.restrict unitCube = cubeMeasure :=
    Measure.restrict_eq_self_of_ae_mem ae_mem_cubeMeasure
  rw [← hrest]
  symm
  simpa [F, smul_eq_mul] using
    (integral_subtype_comap hm_cube
      (fun q : ℝ × ℝ × ℝ ↦ φ q * K ε p (zRatio x δ q.1 q.2.1 q.2.2)))

/-- Smoothness of `P(x)` on `(0, ∞)` for any admissible density and kernel. -/
theorem smoothPrimeIndicator_contDiffOn_of_admissible {φ : ℝ × ℝ × ℝ → ℝ}
    {K : ℝ → ℕ → ℝ → ℝ} (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) :
    ContDiffOn ℝ (⊤ : ℕ∞) (smoothPrimeIndicator φ K δ ε p) (Ioi (0 : ℝ)) :=
  smoothPrimeIndicator_contDiffOn hφ.continuousOn (hK.contDiff hε hp) hδ

/-- Smoothness of `P(x)` on `(0, ∞)` for the sine kernel `sineKernel`. -/
theorem smoothPrimeIndicator_sine_contDiffOn {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (p : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (smoothPrimeIndicator φ sineKernel δ ε p) (Ioi (0 : ℝ)) :=
  smoothPrimeIndicator_contDiffOn hφ.continuousOn (contDiff_sineKernel hε p) hδ

/-- Smoothness of `P(x)` on `(0, ∞)` for the modified Gaussian kernel; holds for all `ε : ℝ`, in
particular `ε > 0`. -/
theorem smoothPrimeIndicator_gaussian_contDiffOn {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) {δ : ℝ} (hδ : 0 < δ) (ε : ℝ) (p : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (smoothPrimeIndicator φ modifiedGaussianKernel δ ε p) (Ioi (0 : ℝ)) :=
  smoothPrimeIndicator_contDiffOn hφ.continuousOn (contDiff_modifiedGaussianKernel ε p) hδ

/-- As `δ → 0⁺` for fixed `ε > 0` and `p ≥ 1`, `P(2)` converges to `K ε p 1`. -/
theorem smoothPrimeIndicator_two_tendsto {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K)
    {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun δ ↦ smoothPrimeIndicator φ K δ ε p 2) (𝓝[>] 0) (𝓝 (K ε p 1)) := by
  let F : ℝ → (ℝ × ℝ × ℝ) → ℝ := fun δ q ↦ φ q * K ε p (zRatio 2 δ q.1 q.2.1 q.2.2)
  let f : (ℝ × ℝ × ℝ) → ℝ := fun q ↦ φ q * K ε p 1
  have hF_meas : ∀ᶠ δ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F δ) cubeMeasure := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hcont : ContinuousOn (F δ) unitCube :=
      hφ.continuousOn.mul
        ((hK.continuous hε hp).comp_continuousOn (continuousOn_zRatio_cube (by norm_num) hδ.le))
    exact (integrable_cubeMeasure_of_continuousOn hcont).aestronglyMeasurable
  have h_bound : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᵐ q ∂cubeMeasure, ‖F δ q‖ ≤ ‖φ q‖ := by
    filter_upwards [self_mem_nhdsWithin] with δ _
    filter_upwards [ae_mem_cubeMeasure] with q _
    have hK_norm : ‖K ε p (zRatio 2 δ q.1 q.2.1 q.2.2)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (hK.nonneg hε hp _)]
      exact hK.le_one hε hp _
    calc
      ‖F δ q‖ = ‖φ q‖ * ‖K ε p (zRatio 2 δ q.1 q.2.1 q.2.2)‖ := norm_mul _ _
      _ ≤ ‖φ q‖ * 1 := mul_le_mul_of_nonneg_left hK_norm (norm_nonneg _)
      _ = ‖φ q‖ := mul_one _
  have h_lim : ∀ᵐ q ∂cubeMeasure, Tendsto (fun δ ↦ F δ q) (𝓝[>] 0) (𝓝 (f q)) := by
    refine Filter.Eventually.of_forall fun q ↦ ?_
    have h_id : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
      continuousWithinAt_id.tendsto
    have hx_lim : Tendsto (fun δ ↦ xPerturb 2 δ q.1) (𝓝[>] 0) (𝓝 2) := by
      have h : Tendsto (fun δ : ℝ ↦ 2 + δ * bumpPsi q.1) (𝓝[>] 0)
          (𝓝 (2 + 0 * bumpPsi q.1)) :=
        tendsto_const_nhds.add (h_id.mul_const (bumpPsi q.1))
      simpa [xPerturb_eq] using h
    have hy_lim : Tendsto (fun δ ↦ yPerturb 2 δ q.2.1 q.2.2) (𝓝[>] 0) (𝓝 2) := by
      have h : Tendsto (fun δ : ℝ ↦ 2 + δ * bumpPsi q.2.2) (𝓝[>] 0)
          (𝓝 (2 + 0 * bumpPsi q.2.2)) :=
        tendsto_const_nhds.add (h_id.mul_const (bumpPsi q.2.2))
      simpa [yPerturb_eq] using h
    have hz_lim : Tendsto (fun δ ↦ zRatio 2 δ q.1 q.2.1 q.2.2) (𝓝[>] 0) (𝓝 1) := by
      have hdiv : Tendsto (fun δ ↦ xPerturb 2 δ q.1 / yPerturb 2 δ q.2.1 q.2.2)
          (𝓝[>] 0) (𝓝 (2 / 2)) := hx_lim.div hy_lim two_ne_zero
      simpa [zRatio_eq] using hdiv
    exact tendsto_const_nhds.mul ((hK.continuous hε hp).continuousAt.tendsto.comp hz_lim)
  have hint_lim : Tendsto (fun δ ↦ ∫ q, F δ q ∂cubeMeasure) (𝓝[>] 0)
      (𝓝 (∫ q, f q ∂cubeMeasure)) :=
    tendsto_integral_filter_of_dominated_convergence (fun q ↦ ‖φ q‖) hF_meas h_bound
      hφ.integrable_cubeMeasure.norm h_lim
  have hf_int : (∫ q, f q ∂cubeMeasure) = K ε p 1 := by
    dsimp [f]
    rw [integral_mul_const, hφ.cubeMeasure_integral_eq_one, one_mul]
  rw [hf_int] at hint_lim
  refine hint_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (smoothPrimeIndicator_eq_cubeMeasure hφ.continuousOn (hK.continuous hε hp)
    (by norm_num) hδ.le).symm

/-- At `n = 2`, as `δ → 0⁺` with fixed `ε > 0` and `p ≥ 1`, the error `1 - P(2)` converges to
`1 - K ε p 1`. -/
theorem one_sub_smoothPrimeIndicator_two_tendsto_one {φ : ℝ × ℝ × ℝ → ℝ}
    {K : ℝ → ℕ → ℝ → ℝ} (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K)
    {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun δ ↦ 1 - smoothPrimeIndicator φ K δ ε p 2) (𝓝[>] 0) (𝓝 (1 - K ε p 1)) :=
  tendsto_const_nhds.sub (smoothPrimeIndicator_two_tendsto hφ hK hε hp)

/-- At the prime `n = 2`, for `sineKernel` and any `ε > 0`, `p ≥ 1`, `1 - P(2) → 1` as
`δ → 0⁺`, showing that `1 - P(2)` does not vanish as `O(ε + δ)`. -/
theorem one_sub_smoothPrimeIndicator_sine_two_tendsto_one {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun δ ↦ 1 - smoothPrimeIndicator φ sineKernel δ ε p 2) (𝓝[>] 0) (𝓝 1) := by
  have h := one_sub_smoothPrimeIndicator_two_tendsto_one hφ isAdmissibleKernel_sine hε hp
  have h0 : sineKernel ε p 1 = 0 := by
    simpa using sineKernel_at_int ε 1 hp
  simpa [h0] using h

/-- At the prime `n = 2`, for `modifiedGaussianKernel` and any `ε > 0`, `p ≥ 1`,
`1 - P(2) → 1` as `δ → 0⁺`. -/
theorem one_sub_smoothPrimeIndicator_gaussian_two_tendsto_one {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : 1 ≤ p) :
    Tendsto (fun δ ↦ 1 - smoothPrimeIndicator φ modifiedGaussianKernel δ ε p 2)
      (𝓝[>] 0) (𝓝 1) := by
  have h := one_sub_smoothPrimeIndicator_two_tendsto_one hφ isAdmissibleKernel_gaussian hε hp
  have h0 : modifiedGaussianKernel ε p 1 = 0 := by
    simpa using modifiedGaussianKernel_at_int ε p 1
  simpa [h0] using h

/-- Explicit refutation of the Section 2.1 `1 - P(2) = O(ε + δ)` claim (`main.tex:457-460`):
for any admissible density `φ`, admissible kernel `K`, `p ≥ 1`, and constant `C`, arbitrarily small
`ε, δ ∈ (0, r)` satisfy `C * (ε + δ) < 1 - P(2)`. -/
theorem one_sub_smoothPrimeIndicator_two_not_O_add {φ : ℝ × ℝ × ℝ → ℝ} {K : ℝ → ℕ → ℝ → ℝ}
    (hφ : IsAdmissibleDensity φ) (hK : IsAdmissibleKernel K) {p : ℕ} (hp : 1 ≤ p) (C : ℝ) :
    ∀ r > 0, ∃ ε ∈ Ioo (0 : ℝ) r, ∃ δ ∈ Ioo (0 : ℝ) r,
      C * (ε + δ) < 1 - smoothPrimeIndicator φ K δ ε p 2 := by
  intro r hr
  have hK1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), K ε p 1 < 1 / 4 := by
    have ht : Tendsto (fun ε ↦ K ε p ((1 : ℤ) : ℝ)) (𝓝[>] 0) (𝓝 0) := hK.tendsto_int 1 hp
    simpa only [Int.cast_one] using ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hC : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |C| * (2 * ε) < 1 / 4 := by
    have ht : Tendsto (fun ε : ℝ ↦ |C| * (2 * ε)) (𝓝[>] 0) (𝓝 (|C| * (2 * 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul continuousWithinAt_id.tendsto)
    rw [mul_zero, mul_zero] at ht
    exact ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have h_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ε ∧ ε < r ∧ K ε p 1 < 1 / 4 ∧ |C| * (2 * ε) < 1 / 4 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr), hK1, hC]
      with ε hε0 hεr hKε hCε
    exact ⟨hε0, hεr, hKε, hCε⟩
  obtain ⟨ε, hε0, hεr, hKε, hCε⟩ := h_eps.exists
  have h_lim := one_sub_smoothPrimeIndicator_two_tendsto_one hφ hK hε0 hp
  have h_half : (1 / 2 : ℝ) < 1 - K ε p 1 := by linarith
  have h_delta : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < δ ∧ δ < ε ∧ (1 / 2 : ℝ) < 1 - smoothPrimeIndicator φ K δ ε p 2 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε0),
      h_lim.eventually (lt_mem_nhds h_half)] with δ hδ0 hδε hPδ
    exact ⟨hδ0, hδε, hPδ⟩
  obtain ⟨δ, hδ0, hδε, hPδ⟩ := h_delta.exists
  refine ⟨ε, ⟨hε0, hεr⟩, δ, ⟨hδ0, hδε.trans hεr⟩, ?_⟩
  have hbd : C * (ε + δ) ≤ |C| * (2 * ε) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C))
  linarith

end

end Papers.arxiv_2504_14414
