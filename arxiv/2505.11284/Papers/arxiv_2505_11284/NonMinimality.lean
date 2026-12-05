module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Paddeu, Alessandro Socionovo,
   "Strictly Abnormal Geodesics with a Degeneracy Point in the Interior of Their Domain",
   arXiv:2505.11284v1, https://arxiv.org/abs/2505.11284v1, DOI: https://doi.org/10.1137/25m1793997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11284.CutCorrection

/-!
# Section 4 Length Estimates and Non-Minimality (`thm:non-minimality`)

Formalizes the length estimates and **Theorem 1.2** (`\label{thm:non-minimality}`,
`main.tex:122–125, 133–137, 753–806`) of `arXiv:2505.11284`, proving that when `4 * a + 4 < b` and
`α ≡ 1` on `(-1, 1)`, the abnormal curve `γ(t) = (0, t, 0)` admits strictly shorter `L²`-competing
curves on `[0, ε]` for every `ε ∈ (0, 1)` and is therefore not locally a sub-Riemannian geodesic:

1. **Erratum counterexample (`main.tex:772`)**:
   `Papers.«arxiv-2505.11284».not_cut_integrand_le_three_fourths_at_zero` refutes the literal
   `3 / 4` integrand upper bound on `t ∈ (1, 3 / 2)` at `a = 0`, `α ≡ 1`, `h = 1 / 4`, `ρ = 1 / 8`
   (evaluated at `t = 11 / 8`).
2. **Sharp length bounds (`\label{eq:lenk}`, `\label{eq:stima_L_k}`, `\label{eq:lengamma}`,
   `\label{eq:square}`)**:
   `Papers.«arxiv-2505.11284».subRiemannianLengthOn_cutRectHorizCurve_cut_le` (valid for all
   `a : ℕ`, using `(2 - t) * t ^ a ≥ 1 / 2` and `√(1 + x) ≤ 1 + x / 2` for `x ≥ -1`),
   `Papers.«arxiv-2505.11284».subRiemannianLengthOn_cutRectHorizCurve_mid_eq`,
   `Papers.«arxiv-2505.11284».subRiemannianLengthOn_cutRectHorizCurve_rect_le`,
   `Papers.«arxiv-2505.11284».subRiemannianLengthOn_cutRectHorizCurve_total_le`, and
   `Papers.«arxiv-2505.11284».subRiemannianLengthOn_reparam_unit`.
3. **Theorem 1.2 (`\label{thm:non-minimality}`)**:
   `Papers.«arxiv-2505.11284».exists_shorter_competingCurve_modelGamma`,
   `Papers.«arxiv-2505.11284».not_isLocallySubRiemannianGeodesicOn_modelGamma`, and the
   `(b = 10, a = 1)` specialization
   `Papers.«arxiv-2505.11284».not_isLocallySubRiemannianGeodesicOn_modelGamma_ten_one`.

## Main declarations

- `Papers.«arxiv-2505.11284».not_cut_integrand_le_three_fourths_at_zero`.
- `Papers.«arxiv-2505.11284».subRiemannianLengthOn_cutRectHorizCurve_cut_le`,
  `Papers.«arxiv-2505.11284».subRiemannianLengthOn_cutRectHorizCurve_mid_eq`,
  `Papers.«arxiv-2505.11284».subRiemannianLengthOn_cutRectHorizCurve_rect_le`,
  `Papers.«arxiv-2505.11284».subRiemannianLengthOn_cutRectHorizCurve_total_le`,
  `Papers.«arxiv-2505.11284».subRiemannianLengthOn_reparam_unit`.
- `Papers.«arxiv-2505.11284».exists_shorter_competingCurve_modelGamma`,
  `Papers.«arxiv-2505.11284».not_isLocallySubRiemannianGeodesicOn_modelGamma`,
  `Papers.«arxiv-2505.11284».not_isLocallySubRiemannianGeodesicOn_modelGamma_ten_one`.

## Source correspondence

- `main.tex`: Section 1 (`\label{thm:non-minimality}`,
  `main.tex:122–125, 133–137`) and Section 4 (`\label{eq:lenk}`, `\label{eq:stima_L_k}`,
  `\label{eq:lengamma}`, `\label{eq:square}`, `\label{eq:first_estimates_total_length}`,
  `main.tex:753–806`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval NNReal Topology

namespace Papers.arxiv_2505_11284

/-! ### Section 1: Cut-Integrand Erratum Counterexample and Speed Helpers -/

private lemma ae_not_mem_finite {S : Set ℝ} (hS : S.Finite) : ∀ᵐ t ∂volume, t ∉ S := by
  rw [ae_iff, show {a | ¬a ∉ S} = S by ext; simp]; exact hS.measure_zero volume

private lemma sqrt_one_add_le_one_add_half {x : ℝ} (hx : -1 ≤ x) :
    Real.sqrt (1 + x) ≤ 1 + x / 2 := by
  rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg x]

private lemma horizSpeed_cutRect_piece_formula {a b : ℕ} {α : ℝ → ℝ} {ε ρ h δ t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 7) (hne : t ∉ ({0, 1, 2, 3, 4, 5, 6, 7} : Set ℝ)) :
    horizSpeed (modelMetric a α) (cutRectHorizCurve b ε ρ h δ) t =
      Real.sqrt ((cutRectSlope ε ρ h δ t).1 ^ 2 +
        (1 - α (cutRectPlanarCurve ε ρ h δ t).2 * (cutRectPlanarCurve ε ρ h δ t).1 *
          (cutRectPlanarCurve ε ρ h δ t).2 ^ a) * (cutRectSlope ε ρ h δ t).2 ^ 2) := by
  have hd := (hasDerivAt_cutRectHorizCurve_Ioo (b := b) (ε := ε) (ρ := ρ) (h := h) (δ := δ)
    ht hne).deriv
  rw [horizSpeed_apply, horizMetricEval_apply, hd, modelMetric_apply, modelPhi_apply,
    cutRectHorizCurve_fst, cutRectHorizCurve_snd_fst]; ring_nf

/-- Counterexample refuting the pointwise `3 / 4` cut-integrand upper bound on `(1, 3 / 2)` at
`a = 0`: for `α ≡ 1`, `h = 1 / 4`, `ρ = 1 / 8`, and `t = 11 / 8 ∈ (1, 3 / 2)`, the horizontal speed
of `cutRectHorizCurve` for `modelMetric 0 (fun _ ↦ 1)` strictly exceeds
`√(h ^ 2 + (1 - (3 / 4) * h * ρ ^ 0) * ρ ^ 2)`. -/
theorem not_cut_integrand_le_three_fourths_at_zero (b : ℕ) (ε δ : ℝ) :
    ¬ ∀ t ∈ Ioo (1 : ℝ) (3 / 2),
      horizSpeed (modelMetric 0 (fun _ ↦ 1)) (cutRectHorizCurve b ε (1 / 8) (1 / 4) δ) t ≤
        Real.sqrt ((1 / 4 : ℝ) ^ 2 + (1 - (3 / 4 : ℝ) * (1 / 4) * (1 / 8 : ℝ) ^ 0) *
          (1 / 8 : ℝ) ^ 2) := by
  intro hbd
  have ht_ioo : (11 / 8 : ℝ) ∈ Ioo (1 : ℝ) (3 / 2) := ⟨by norm_num, by norm_num⟩
  have ht_icc : (11 / 8 : ℝ) ∈ Icc (0 : ℝ) 7 := ⟨by norm_num, by norm_num⟩
  have ht_ne : (11 / 8 : ℝ) ∉ ({0, 1, 2, 3, 4, 5, 6, 7} : Set ℝ) := by
    simp only [mem_insert_iff, mem_singleton_iff, not_or]; norm_num
  have hle := hbd (11 / 8) ht_ioo
  rw [horizSpeed_cutRect_piece_formula ht_icc ht_ne,
    cutRectPlanarCurve_eq_piece1 (by norm_num) (by norm_num),
    cutRectSlope_eq_piece1 (by norm_num) (by norm_num)] at hle
  have hrad : (1 / 4 : ℝ) ^ 2 + (1 - (3 / 4 : ℝ) * (1 / 4) * (1 / 8 : ℝ) ^ 0) * (1 / 8 : ℝ) ^ 2 <
      (-(1 / 4 : ℝ)) ^ 2 + (1 - 1 * ((2 - 11 / 8 : ℝ) * (1 / 4)) * (11 / 8 * (1 / 8 : ℝ)) ^ 0) *
        (1 / 8 : ℝ) ^ 2 := by norm_num
  have hlt := Real.sqrt_lt_sqrt (by norm_num) hrad
  linarith

private lemma intervalIntegrable_horizSpeed_cutRect {a b : ℕ} {α : ℝ → ℝ}
    (hα : IsSmoothAlpha α) {ε ρ h δ : ℝ}
    (hmem : ∀ t ∈ Icc (0 : ℝ) 7, (cutRectPlanarCurve ε ρ h δ t).2 ∈ Ioo (-1 : ℝ) 1) :
    IntervalIntegrable (horizSpeed (modelMetric a α) (cutRectHorizCurve b ε ρ h δ)) volume 0 7 := by
  have hcont_p := cutRectPlanarCurve_continuousOn_Icc ε ρ h δ
  have hp : ∀ k : ℕ, k < 7 → IntervalIntegrable
      (horizSpeed (modelMetric a α) (cutRectHorizCurve b ε ρ h δ))
      volume (k : ℝ) ((k : ℝ) + 1) := by
    intro k hk
    have hk_sub : Icc (k : ℝ) ((k : ℝ) + 1) ⊆ Icc (0 : ℝ) 7 :=
      Icc_subset_Icc (by positivity) (by exact_mod_cast hk)
    let v := cutRectSlope ε ρ h δ ((k : ℝ) + 1 / 2)
    refine intervalIntegrable_of_eqOn_Ioo (fun t ↦ Real.sqrt (v.1 ^ 2 +
        (1 - α (cutRectPlanarCurve ε ρ h δ t).2 * (cutRectPlanarCurve ε ρ h δ t).1 *
          (cutRectPlanarCurve ε ρ h δ t).2 ^ a) * v.2 ^ 2)) (by linarith) ?_ fun t ht ↦ ?_
    · have hcont_sub := hcont_p.mono hk_sub
      have hα_cont : ContinuousOn (fun t ↦ α (cutRectPlanarCurve ε ρ h δ t).2)
          (Icc (k : ℝ) ((k : ℝ) + 1)) :=
        (isSmoothAlpha_iff.mp hα).1.continuousOn.comp (continuous_snd.comp_continuousOn hcont_sub)
          fun t ht ↦ hmem t (hk_sub ht)
      exact ContinuousOn.sqrt (continuousOn_const.add ((continuousOn_const.sub
        ((hα_cont.mul (continuous_fst.comp_continuousOn hcont_sub)).mul
          ((continuous_snd.comp_continuousOn hcont_sub).pow a))).mul continuousOn_const))
    · rw [horizSpeed_cutRect_piece_formula (hk_sub ⟨ht.1.le, ht.2.le⟩)
        (not_mem_cutRectNodes_of_sub_Ioo ht), cutRectSlope_eq_mid hk ht]
  simpa using IntervalIntegrable.trans_iterate (a := fun k : ℕ ↦ (k : ℝ)) (n := 7)
    fun k hk ↦ by simpa [Nat.cast_add, Nat.cast_one] using hp k hk

private lemma subRiemannianLengthOn_cutRect_subinterval_le {a b : ℕ} {α : ℝ → ℝ}
    (hα : IsSmoothAlpha α) {ε ρ h δ : ℝ}
    (hmem : ∀ t ∈ Icc (0 : ℝ) 7, (cutRectPlanarCurve ε ρ h δ t).2 ∈ Ioo (-1 : ℝ) 1)
    {u v C : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv7 : v ≤ 7)
    (hbd : ∀ t ∈ Ioo u v, t ∉ ({0, 1, 2, 3, 4, 5, 6, 7} : Set ℝ) →
      horizSpeed (modelMetric a α) (cutRectHorizCurve b ε ρ h δ) t ≤ C) :
    subRiemannianLengthOn (modelMetric a α) (cutRectHorizCurve b ε ρ h δ) u v ≤ C * (v - u) := by
  rw [subRiemannianLengthOn_apply]
  have hint := intervalIntegrable_mono_Icc u v
    (intervalIntegrable_horizSpeed_cutRect (a := a) (b := b) hα hmem) hu0 huv hv7
  have hae : ∀ᵐ t ∂volume.restrict (Icc u v),
      horizSpeed (modelMetric a α) (cutRectHorizCurve b ε ρ h δ) t ≤ C := by
    have hfin : ({0, 1, 2, 3, 4, 5, 6, 7, u, v} : Set ℝ).Finite := by simp
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (ae_not_mem_finite hfin)] with t ht hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    have hne8 : t ∉ ({0, 1, 2, 3, 4, 5, 6, 7} : Set ℝ) := by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1⟩
    exact hbd t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.2.2.2.2.2.2.2.2.1),
      lt_of_le_of_ne ht.2 hne.2.2.2.2.2.2.2.2.2⟩ hne8
  have hle := intervalIntegral.integral_mono_ae_restrict huv hint intervalIntegrable_const hae
  simpa [mul_comm] using hle

private lemma subRiemannianLengthOn_add_adjacent
    {g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    {w : ℝ → ℝ × ℝ × ℝ} {u m v : ℝ}
    (hum : IntervalIntegrable (horizSpeed g w) volume u m)
    (hmv : IntervalIntegrable (horizSpeed g w) volume m v) :
    subRiemannianLengthOn g w u v =
      subRiemannianLengthOn g w u m + subRiemannianLengthOn g w m v := by
  simp only [subRiemannianLengthOn_apply]
  exact (intervalIntegral.integral_add_adjacent_intervals hum hmv).symm

private lemma cutRectPlanarCurve_snd_mem_Ioo {ε ρ h δ : ℝ}
    (hε : 0 < ε) (hρ : 0 ≤ ρ) (h2ρ : 2 * ρ ≤ ε) (hh0 : 0 ≤ h) (hh : h < 1 / 2)
    (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (htop : ε * (1 + δ) < 1) :
    ∀ t ∈ Icc (0 : ℝ) 7, (cutRectPlanarCurve ε ρ h δ t).2 ∈ Ioo (-1 : ℝ) 1 := fun _ ht ↦
  (mem_modelBaseOpens_iff.mp
    (cutRectPlanarCurve_mem_modelBaseOpens hε hρ h2ρ hh0 hh hδ0 hδ htop ht)).2

private lemma horizSpeed_cutRect_le_hypot {a b : ℕ} {α : ℝ → ℝ} (hα : IsSmoothAlpha α)
    {ε ρ h δ : ℝ} (hmem : ∀ t ∈ Icc (0 : ℝ) 7, (cutRectPlanarCurve ε ρ h δ t).2 ∈ Ioo (-1 : ℝ) 1)
    (hρ : 0 < ρ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 7)
    (hne : t ∉ ({0, 1, 2, 3, 4, 5, 6, 7} : Set ℝ))
    (hx1 : 0 ≤ (cutRectPlanarCurve ε ρ h δ t).1) (hx2 : 0 ≤ (cutRectPlanarCurve ε ρ h δ t).2)
    (hs1 : (cutRectSlope ε ρ h δ t).1 ^ 2 = h ^ 2) (hs2 : (cutRectSlope ε ρ h δ t).2 = ρ) :
    horizSpeed (modelMetric a α) (cutRectHorizCurve b ε ρ h δ) t ≤
      ρ * Real.sqrt (1 + (h / ρ) ^ 2) := by
  rw [horizSpeed_cutRect_piece_formula ht hne, hs1, hs2]
  have hα0 := ((isSmoothAlpha_iff.mp hα).2 _ (hmem t ht)).1
  have hrhs : ρ * Real.sqrt (1 + (h / ρ) ^ 2) = Real.sqrt (h ^ 2 + ρ ^ 2) := by
    have hsq : h ^ 2 + ρ ^ 2 = ρ ^ 2 * (1 + (h / ρ) ^ 2) := by field_simp [hρ.ne']; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le]
  rw [hrhs]; exact Real.sqrt_le_sqrt
    (by nlinarith [mul_nonneg (mul_nonneg hα0 hx1) (pow_nonneg hx2 a), sq_nonneg ρ])

/-! ### Section 2: Piecewise and Total Length Bounds -/

/-- Sharp cut-curve length bound valid for all `a : ℕ`:
`L(κ) ≤ 2 * ρ - (1 / 16) * h * ρ ^ (a + 1)` whenever `(h / ρ) ^ 2 ≤ (1 / 16) * h * ρ ^ a`. -/
theorem subRiemannianLengthOn_cutRectHorizCurve_cut_le {a b : ℕ} {α : ℝ → ℝ}
    (hα : IsSmoothAlpha α) (hα_one : ∀ t ∈ Ioo (-1 : ℝ) 1, α t = 1) {ε ρ h δ : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (h2ρ : 2 * ρ ≤ ε) (hε1 : ε < 1) (hh0 : 0 ≤ h) (hh : h < 1 / 2)
    (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (htop : ε * (1 + δ) < 1)
    (hhr : (h / ρ) ^ 2 ≤ (1 / 16 : ℝ) * h * ρ ^ a) :
    subRiemannianLengthOn (modelMetric a α) (cutRectHorizCurve b ε ρ h δ) 0 2 ≤
      2 * ρ - (1 / 16 : ℝ) * h * ρ ^ (a + 1) := by
  have hmem := cutRectPlanarCurve_snd_mem_Ioo hε hρ.le h2ρ hh0 hh hδ0 hδ htop
  have hint := intervalIntegrable_horizSpeed_cutRect (a := a) (b := b) hα hmem
  have h01_i := intervalIntegrable_mono_Icc 0 1 hint le_rfl zero_le_one (by norm_num)
  have h1m_i := intervalIntegrable_mono_Icc 1 (3 / 2) hint zero_le_one (by norm_num) (by norm_num)
  have hm2_i := intervalIntegrable_mono_Icc (3 / 2) 2 hint (by norm_num) (by norm_num) (by norm_num)
  rw [subRiemannianLengthOn_add_adjacent h01_i (h1m_i.trans hm2_i),
    subRiemannianLengthOn_add_adjacent h1m_i hm2_i]
  let C1 : ℝ := ρ * Real.sqrt (1 + (h / ρ) ^ 2)
  let C2 : ℝ := ρ * Real.sqrt (1 + (h / ρ) ^ 2 - (1 / 2 : ℝ) * h * ρ ^ a)
  have h_piece01 : subRiemannianLengthOn (modelMetric a α)
      (cutRectHorizCurve b ε ρ h δ) 0 1 ≤ C1 * (1 - 0) :=
    subRiemannianLengthOn_cutRect_subinterval_le hα hmem (by norm_num) (by norm_num) (by norm_num)
      fun t ht hne ↦ horizSpeed_cutRect_le_hypot hα hmem hρ ⟨ht.1.le, by linarith [ht.2]⟩ hne
        (by rw [cutRectPlanarCurve_eq_piece0 ht.2.le]; exact mul_nonneg ht.1.le hh0)
        (by rw [cutRectPlanarCurve_eq_piece0 ht.2.le]; exact mul_nonneg ht.1.le hρ.le)
        (by rw [cutRectSlope_eq_piece0 ht.2.le]) (by rw [cutRectSlope_eq_piece0 ht.2.le])
  have h_piece1m : subRiemannianLengthOn (modelMetric a α)
      (cutRectHorizCurve b ε ρ h δ) 1 (3 / 2) ≤ C2 * (3 / 2 - 1) := by
    refine subRiemannianLengthOn_cutRect_subinterval_le hα hmem (by norm_num) (by norm_num)
      (by norm_num) fun t ht hne ↦ ?_
    have h07 : t ∈ Icc (0 : ℝ) 7 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [horizSpeed_cutRect_piece_formula h07 hne, hα_one _ (hmem t h07),
      cutRectPlanarCurve_eq_piece1 ht.1.le (by linarith [ht.2]),
      cutRectSlope_eq_piece1 ht.1 (by linarith [ht.2])]
    have hC2_eq : Real.sqrt (h ^ 2 + (1 - (1 / 2 : ℝ) * h * ρ ^ a) * ρ ^ 2) = C2 := by
      have hsq : h ^ 2 + (1 - (1 / 2 : ℝ) * h * ρ ^ a) * ρ ^ 2 =
          ρ ^ 2 * (1 + (h / ρ) ^ 2 - (1 / 2 : ℝ) * h * ρ ^ a) := by field_simp [hρ.ne']; ring
      rw [hsq, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le]
    rw [← hC2_eq]; refine Real.sqrt_le_sqrt ?_
    have h2t : (1 / 2 : ℝ) ≤ 2 - t := by linarith [ht.2]
    have hta : 1 ≤ t ^ a := one_le_pow₀ ht.1.le
    have hta0 : 0 ≤ t ^ a := by positivity
    have hprod_ge : (1 / 2 : ℝ) ≤ (2 - t) * t ^ a := by nlinarith
    have hcoeff : (1 / 2 : ℝ) * h * ρ ^ a ≤ 1 * ((2 - t) * h) * (t * ρ) ^ a := by
      rw [one_mul, mul_pow]
      calc (1 / 2 : ℝ) * h * ρ ^ a = (1 / 2 : ℝ) * (h * ρ ^ a) := by ring
        _ ≤ ((2 - t) * t ^ a) * (h * ρ ^ a) :=
            mul_le_mul_of_nonneg_right hprod_ge (mul_nonneg hh0 (pow_nonneg hρ.le a))
        _ = ((2 - t) * h) * (t ^ a * ρ ^ a) := by ring
    nlinarith [sq_nonneg ρ]
  have h_piecem2 : subRiemannianLengthOn (modelMetric a α)
      (cutRectHorizCurve b ε ρ h δ) (3 / 2) 2 ≤ C1 * (2 - 3 / 2) :=
    subRiemannianLengthOn_cutRect_subinterval_le hα hmem (by norm_num) (by norm_num) (by norm_num)
      fun t ht hne ↦ horizSpeed_cutRect_le_hypot hα hmem hρ ⟨by linarith [ht.1], by linarith [ht.2]⟩
        hne (by rw [cutRectPlanarCurve_eq_piece1 (by linarith [ht.1]) ht.2.le]
                exact mul_nonneg (by linarith [ht.2]) hh0)
        (by rw [cutRectPlanarCurve_eq_piece1 (by linarith [ht.1]) ht.2.le]
            exact mul_nonneg (by linarith [ht.1]) hρ.le)
        (by rw [cutRectSlope_eq_piece1 (by linarith [ht.1]) ht.2.le]; ring)
        (by rw [cutRectSlope_eq_piece1 (by linarith [ht.1]) ht.2.le])
  have hC1_bd : C1 ≤ ρ * (1 + (1 / 2 : ℝ) * (h / ρ) ^ 2) := by
    dsimp [C1]; nlinarith [sqrt_one_add_le_one_add_half (by linarith [sq_nonneg (h / ρ)] :
      -1 ≤ (h / ρ) ^ 2)]
  have hC2_bd : C2 ≤ ρ * (1 + (1 / 2 : ℝ) * ((h / ρ) ^ 2 - (1 / 2 : ℝ) * h * ρ ^ a)) := by
    dsimp [C2]
    have h1 : h * ρ ^ a ≤ (1 / 2 : ℝ) * 1 :=
      mul_le_mul hh.le (pow_le_one₀ hρ.le (by linarith)) (pow_nonneg hρ.le a) (by norm_num)
    have hsq := sqrt_one_add_le_one_add_half (x := (h / ρ) ^ 2 - (1 / 2 : ℝ) * h * ρ ^ a)
      (by linarith [sq_nonneg (h / ρ)])
    rw [add_sub_assoc]; nlinarith
  calc subRiemannianLengthOn (modelMetric a α) (cutRectHorizCurve b ε ρ h δ) 0 1 +
        (subRiemannianLengthOn (modelMetric a α) (cutRectHorizCurve b ε ρ h δ) 1 (3 / 2) +
          subRiemannianLengthOn (modelMetric a α) (cutRectHorizCurve b ε ρ h δ) (3 / 2) 2)
      ≤ C1 * (1 - 0) + (C2 * (3 / 2 - 1) + C1 * (2 - 3 / 2)) :=
          add_le_add h_piece01 (add_le_add h_piece1m h_piecem2)
    _ ≤ (3 / 2 : ℝ) * (ρ * (1 + (1 / 2 : ℝ) * (h / ρ) ^ 2)) +
          (1 / 2 : ℝ) * (ρ * (1 + (1 / 2 : ℝ) * ((h / ρ) ^ 2 - (1 / 2 : ℝ) * h * ρ ^ a))) := by
          linarith
    _ = 2 * ρ + ρ * ((h / ρ) ^ 2 - (1 / 8 : ℝ) * h * ρ ^ a) := by ring
    _ ≤ 2 * ρ + ρ * ((1 / 16 : ℝ) * h * ρ ^ a - (1 / 8 : ℝ) * h * ρ ^ a) := by gcongr
    _ = 2 * ρ - (1 / 16 : ℝ) * h * ρ ^ (a + 1) := by rw [pow_succ]; ring

/-- Middle-segment length along `[2, 3]`: `L(γ|_{[2ρ, ε]}) = ε - 2 * ρ`. -/
theorem subRiemannianLengthOn_cutRectHorizCurve_mid_eq {a b : ℕ} (α : ℝ → ℝ) (ε ρ h δ : ℝ)
    (h2ρ : 2 * ρ ≤ ε) :
    subRiemannianLengthOn (modelMetric a α) (cutRectHorizCurve b ε ρ h δ) 2 3 = ε - 2 * ρ := by
  rw [subRiemannianLengthOn_apply]
  have heq : ∀ t ∈ Ioo (2 : ℝ) 3,
      horizSpeed (modelMetric a α) (cutRectHorizCurve b ε ρ h δ) t = ε - 2 * ρ := fun t ht ↦ by
    have hne := not_mem_cutRectNodes_of_sub_Ioo (k := 2) (by norm_num; exact ht)
    rw [horizSpeed_cutRect_piece_formula ⟨by linarith [ht.1], by linarith [ht.2]⟩ hne,
      cutRectPlanarCurve_eq_piece2 ht.1.le ht.2.le, cutRectSlope_eq_piece2 ht.1 ht.2.le]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, sub_zero, one_mul, zero_add]
    exact Real.sqrt_sq (by linarith)
  rw [integral_eq_of_eqOn_Ioo (by norm_num) heq]; simp; ring

/-- Rectangle-boundary length bound over `[3, 7]`: `L(σ) ≤ 4 * δ`. -/
theorem subRiemannianLengthOn_cutRectHorizCurve_rect_le {a b : ℕ} {α : ℝ → ℝ}
    (hα : IsSmoothAlpha α) {ε ρ h δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 ≤ ρ)
    (h2ρ : 2 * ρ ≤ ε) (hh0 : 0 ≤ h) (hh : h < 1 / 2) (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2)
    (htop : ε * (1 + δ) < 1) :
    subRiemannianLengthOn (modelMetric a α) (cutRectHorizCurve b ε ρ h δ) 3 7 ≤ 4 * δ := by
  have hmem := cutRectPlanarCurve_snd_mem_Ioo hε hρ h2ρ hh0 hh hδ0 hδ htop
  have hint := intervalIntegrable_horizSpeed_cutRect (a := a) (b := b) hα hmem
  have h34_i := intervalIntegrable_mono_Icc 3 4 hint (by norm_num) (by norm_num) (by norm_num)
  have h45_i := intervalIntegrable_mono_Icc 4 5 hint (by norm_num) (by norm_num) (by norm_num)
  have h56_i := intervalIntegrable_mono_Icc 5 6 hint (by norm_num) (by norm_num) (by norm_num)
  have h67_i := intervalIntegrable_mono_Icc 6 7 hint (by norm_num) (by norm_num) le_rfl
  rw [subRiemannianLengthOn_add_adjacent h34_i (h45_i.trans (h56_i.trans h67_i)),
    subRiemannianLengthOn_add_adjacent h45_i (h56_i.trans h67_i),
    subRiemannianLengthOn_add_adjacent h56_i h67_i]
  have h_horiz : ∀ {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 7)
      (hsl : ∀ t ∈ Ioo u v,
        (cutRectSlope ε ρ h δ t).1 ^ 2 = δ ^ 2 ∧ (cutRectSlope ε ρ h δ t).2 = 0),
      subRiemannianLengthOn (modelMetric a α) (cutRectHorizCurve b ε ρ h δ) u v ≤
        δ * (v - u) := fun hu huv hv hsl ↦
    subRiemannianLengthOn_cutRect_subinterval_le hα hmem hu huv hv fun t ht hne ↦ by
      rw [horizSpeed_cutRect_piece_formula ⟨hu.trans ht.1.le, ht.2.le.trans hv⟩ hne,
        (hsl t ht).1, (hsl t ht).2]
      simp [Real.sqrt_sq hδ0]
  have h34 : subRiemannianLengthOn (modelMetric a α) (cutRectHorizCurve b ε ρ h δ) 3 4 ≤
      δ * (4 - 3) := by
    refine subRiemannianLengthOn_cutRect_subinterval_le hα hmem (by norm_num) (by norm_num)
      (by norm_num) fun t ht hne ↦ ?_
    rw [horizSpeed_cutRect_piece_formula ⟨by linarith [ht.1], by linarith [ht.2]⟩ hne,
      cutRectPlanarCurve_eq_piece3 ht.1.le ht.2.le, cutRectSlope_eq_piece3 ht.1 ht.2.le]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, sub_zero, one_mul, zero_add, Real.sqrt_sq (mul_nonneg hε.le hδ0)]; nlinarith
  have h45 := h_horiz (by norm_num) (by norm_num) (by norm_num) (u := 4) (v := 5) fun t ht ↦ by
    rw [cutRectSlope_eq_piece4 ht.1 ht.2.le]; exact ⟨rfl, rfl⟩
  have h56 : subRiemannianLengthOn (modelMetric a α) (cutRectHorizCurve b ε ρ h δ) 5 6 ≤
      δ * (6 - 5) := by
    refine subRiemannianLengthOn_cutRect_subinterval_le hα hmem (by norm_num) (by norm_num)
      (by norm_num) fun t ht hne ↦ ?_
    have h07 : t ∈ Icc (0 : ℝ) 7 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hα0 := ((isSmoothAlpha_iff.mp hα).2 _ (hmem t h07)).1
    rw [cutRectPlanarCurve_eq_piece5 ht.1.le ht.2.le] at hα0
    rw [horizSpeed_cutRect_piece_formula h07 hne, cutRectPlanarCurve_eq_piece5 ht.1.le ht.2.le,
      cutRectSlope_eq_piece5 ht.1 ht.2.le]
    have hx2_nn : 0 ≤ ε * (1 + δ) - (t - 5) * (ε * δ) := by
      have h1t : 0 ≤ (1 - (t - 5)) * (ε * δ) :=
        mul_nonneg (by linarith [ht.2]) (mul_nonneg hε.le hδ0)
      linarith
    have hle1 : 1 - α (ε * (1 + δ) - (t - 5) * (ε * δ)) * δ *
        (ε * (1 + δ) - (t - 5) * (ε * δ)) ^ a ≤ 1 := by
      linarith [mul_nonneg (mul_nonneg hα0 hδ0) (pow_nonneg hx2_nn a)]
    calc Real.sqrt (0 ^ 2 + (1 - α (ε * (1 + δ) - (t - 5) * (ε * δ)) * δ *
            (ε * (1 + δ) - (t - 5) * (ε * δ)) ^ a) * (-(ε * δ)) ^ 2)
        ≤ Real.sqrt (1 * (-(ε * δ)) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_; rw [zero_pow (by norm_num), zero_add]
          exact mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
      _ = ε * δ := by rw [one_mul, neg_sq, Real.sqrt_sq (mul_nonneg hε.le hδ0)]
      _ ≤ δ := by nlinarith
  have h67 := h_horiz (by norm_num) (by norm_num) (by norm_num) (u := 6) (v := 7) fun t ht ↦ by
    rw [cutRectSlope_eq_piece6 ht.1]; exact ⟨neg_sq δ, rfl⟩
  linarith

/-- Total length bound for `cutRectHorizCurve` on `[0, 7]`. -/
theorem subRiemannianLengthOn_cutRectHorizCurve_total_le {a b : ℕ} {α : ℝ → ℝ}
    (hα : IsSmoothAlpha α) (hα_one : ∀ t ∈ Ioo (-1 : ℝ) 1, α t = 1) {ε ρ h δ : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (h2ρ : 2 * ρ ≤ ε) (hh0 : 0 ≤ h) (hh : h < 1 / 2)
    (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (htop : ε * (1 + δ) < 1)
    (hhr : (h / ρ) ^ 2 ≤ (1 / 16 : ℝ) * h * ρ ^ a) :
    subRiemannianLengthOn (modelMetric a α) (cutRectHorizCurve b ε ρ h δ) 0 7 ≤
      ε + 4 * δ - (1 / 16 : ℝ) * h * ρ ^ (a + 1) := by
  have hint := intervalIntegrable_horizSpeed_cutRect (a := a) (b := b) hα
    (cutRectPlanarCurve_snd_mem_Ioo hε hρ.le h2ρ hh0 hh hδ0 hδ htop)
  rw [subRiemannianLengthOn_add_adjacent
      (intervalIntegrable_mono_Icc 0 2 hint le_rfl (by norm_num) (by norm_num))
      ((intervalIntegrable_mono_Icc 2 3 hint (by norm_num) (by norm_num) (by norm_num)).trans
        (intervalIntegrable_mono_Icc 3 7 hint (by norm_num) (by norm_num) le_rfl)),
    subRiemannianLengthOn_add_adjacent
      (intervalIntegrable_mono_Icc 2 3 hint (by norm_num) (by norm_num) (by norm_num))
      (intervalIntegrable_mono_Icc 3 7 hint (by norm_num) (by norm_num) le_rfl)]
  linarith [subRiemannianLengthOn_cutRectHorizCurve_cut_le (b := b) hα hα_one hε hρ h2ρ hε1 hh0 hh
      hδ0 hδ htop hhr,
    subRiemannianLengthOn_cutRectHorizCurve_mid_eq (a := a) (b := b) α ε ρ h δ h2ρ,
    subRiemannianLengthOn_cutRectHorizCurve_rect_le (a := a) (b := b) hα hε hε1 hρ.le
      h2ρ hh0 hh hδ0 hδ htop]

/-- Affine time-rescaling invariance of `subRiemannianLengthOn` from `[0, τ]` to `[0, 1]`. -/
theorem subRiemannianLengthOn_reparam_unit
    (g : (ℝ × ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
    (w : ℝ → ℝ × ℝ × ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    subRiemannianLengthOn g (fun t ↦ w (τ * t)) 0 1 = subRiemannianLengthOn g w 0 τ := by
  simp only [subRiemannianLengthOn_apply, horizSpeed_apply, horizMetricEval_apply]
  have hderiv : ∀ t : ℝ,
      Real.sqrt (g (w (τ * t)) ((deriv (fun s ↦ w (τ * s)) t).1,
          (deriv (fun s ↦ w (τ * s)) t).2.1)
        ((deriv (fun s ↦ w (τ * s)) t).1, (deriv (fun s ↦ w (τ * s)) t).2.1)) =
      τ * Real.sqrt (g (w (τ * t)) ((deriv w (τ * t)).1, (deriv w (τ * t)).2.1)
        ((deriv w (τ * t)).1, (deriv w (τ * t)).2.1)) := fun t ↦ by
    have hd : deriv (fun s ↦ w (τ * s)) t = τ • deriv w (τ * t) := deriv_comp_mul_left τ w t
    have hsm : ((τ • deriv w (τ * t)).1, (τ • deriv w (τ * t)).2.1) =
        τ • ((deriv w (τ * t)).1, (deriv w (τ * t)).2.1) := by ext <;> simp [smul_eq_mul]
    rw [hd, hsm]; simp only [map_smul, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply]
    rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hτ]
  simp_rw [hderiv, intervalIntegral.integral_const_mul]
  simpa [smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_left
      (fun s ↦ Real.sqrt (g (w s) ((deriv w s).1, (deriv w s).2.1)
        ((deriv w s).1, (deriv w s).2.1))) τ (a := 0) (b := 1))

/-! ### Section 3: Non-Minimality Main Theorems -/

private lemma isHorizontalACCurveOn_cutRectHorizCurve_reparam {b : ℕ} {ε ρ h δ : ℝ}
    (hε : 0 < ε) (hρ : 0 ≤ ρ) (h2ρ : 2 * ρ ≤ ε) (hh0 : 0 ≤ h) (hh : h < 1 / 2)
    (hδ0 : 0 ≤ δ) (hδ : δ < 1 / 2) (htop : ε * (1 + δ) < 1) :
    IsHorizontalACCurveOn modelBaseOpens (modelPsi b)
      (fun t ↦ cutRectHorizCurve b ε ρ h δ (7 * t)) 0 1 := by
  rw [isHorizontalACCurveOn_iff]
  refine ⟨zero_le_one, fun t ht ↦ cutRectHorizCurve_mem_modelManifoldOpens hε hρ h2ρ hh0 hh hδ0 hδ
    htop ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_⟩
  · obtain ⟨K, hK⟩ := lipschitzOnWith_cutRectHorizCurve b ε ρ h δ
    have hmul : LipschitzWith 7 (fun t : ℝ ↦ (7 : ℝ) * t) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, Real.dist_eq, show (7 : ℝ) * x - 7 * y = 7 * (x - y) by ring, abs_mul]
        norm_num
    have hcomp : LipschitzOnWith (K * 7) (fun t ↦ cutRectHorizCurve b ε ρ h δ (7 * t))
        (Icc (0 : ℝ) 1) :=
      hK.comp hmul.lipschitzOnWith fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [← uIcc_of_le zero_le_one] at hcomp; exact hcomp.absolutelyContinuousOnInterval
  · let S : Set ℝ := (fun m : ℕ ↦ (m : ℝ) / 7) '' (Finset.range 8 : Set ℕ)
    have hS : S.Finite := (Finset.finite_toSet _).image _
    have hae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ∈ Icc (0 : ℝ) 1 ∧ t ∉ S := by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae (ae_not_mem_finite hS)] with t ht htS using ⟨ht, htS⟩
    filter_upwards [hae] with t ⟨ht, htS⟩
    have hne_nat : ∀ m : ℕ, m < 8 → 7 * t ≠ (m : ℝ) := fun m hm heq ↦
      htS ⟨m, by simpa using hm, by linarith⟩
    have hne : 7 * t ∉ ({0, 1, 2, 3, 4, 5, 6, 7} : Set ℝ) := by
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨by simpa using hne_nat 0 (by omega), by simpa using hne_nat 1 (by omega),
        by simpa using hne_nat 2 (by omega), by simpa using hne_nat 3 (by omega),
        by simpa using hne_nat 4 (by omega), by simpa using hne_nat 5 (by omega),
        by simpa using hne_nat 6 (by omega), by simpa using hne_nat 7 (by omega)⟩
    rw [deriv_comp_mul_left 7 (cutRectHorizCurve b ε ρ h δ) t,
      (hasDerivAt_cutRectHorizCurve_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩ hne).deriv,
      mem_frameDistribution_horizFrame_iff]
    simp [modelPsi_apply, cutRectHorizCurve_fst, cutRectHorizCurve_snd_fst]; ring

/-- Existence of a shorter `L²`-competing curve for `modelGamma|_{[0, ε]}`: when `4 * a + 4 < b`,
`IsSmoothAlpha α`, and `α ≡ 1` on `(-1, 1)`, for every `ε ∈ (0, 1)` there exist `(ρ, h, δ)` making
`cutRectHorizCurve b ε ρ h δ` an `L²`-competing curve inside `modelManifoldOpens` for
`modelGamma|_{[0, ε]}` with length `< ε`, giving `subRiemannianEDist ... < ENNReal.ofReal ε`. -/
theorem exists_shorter_competingCurve_modelGamma {a b : ℕ} (hb : 4 * a + 4 < b)
    {α : ℝ → ℝ} (hα : IsSmoothAlpha α) (hα_one : ∀ t ∈ Ioo (-1 : ℝ) 1, α t = 1)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ ρ h δ : ℝ,
      IsL2CompetingCurveFor modelBaseOpens (modelPsi b) modelGamma 0 ε
        (cutRectHorizCurve b ε ρ h δ) 7 ∧
      subRiemannianLengthOn (modelMetric a α) (cutRectHorizCurve b ε ρ h δ) 0 7 < ε ∧
      subRiemannianEDist modelBaseOpens (modelPsi b) (modelMetric a α)
        (modelGamma 0) (modelGamma ε) < ENNReal.ofReal ε ∧
      subRiemannianDist modelBaseOpens (modelPsi b) (modelMetric a α)
        (modelGamma 0) (modelGamma ε) < ε := by
  obtain ⟨C, hC, h_corr⟩ := existsUnique_correction_delta_modelManifoldOpens b
  obtain ⟨ξ, hξ, h_rh⟩ := h_corr hε; have hε0 : 0 < ε := hε.1
  let t0 : ℝ := min (1 / 16 : ℝ) (ε ^ (b + 1) / (524288 * C))
  have ht0_pos : 0 < t0 := lt_min (by norm_num) (by positivity)
  let ρ : ℝ := min (min (ξ / 2) (ε / 2)) (min (1 / 2) (t0 ^ 8))
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le_t0 : ρ ≤ t0 ^ 8 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hρ_lt_ξ : ρ < ξ := by
    have h1 : min (ξ / 2) (ε / 2) ≤ ξ / 2 := min_le_left _ _
    have h2 : ρ ≤ min (ξ / 2) (ε / 2) := min_le_left _ _; linarith
  have hρ_lt_ε : ρ < ε := by
    have h1 : min (ξ / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
    have h2 : ρ ≤ min (ξ / 2) (ε / 2) := min_le_left _ _; linarith
  have hρ_lt_half : ρ < 1 / 2 := by
    have h1 : min (ξ / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
    have h2 : ρ ≤ min (ξ / 2) (ε / 2) := min_le_left _ _; linarith [hε.2]
  have hρ_lt_one : ρ < 1 := by linarith
  have hρ_mem : ρ ∈ Ioo 0 (min ξ ε) := ⟨hρ_pos, lt_min hρ_lt_ξ hρ_lt_ε⟩
  let h : ℝ := ρ ^ ((a : ℝ) + 2 + 1 / 8); have hh_pos : 0 < h := Real.rpow_pos_of_pos hρ_pos _
  have hh_le_ρ : h ≤ ρ := by
    have h1 : (1 : ℝ) ≤ (a : ℝ) + 2 + 1 / 8 := by linarith [show (0 : ℝ) ≤ a by positivity]
    dsimp [h]; simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_lt_one.le h1
  obtain ⟨h2ρ, ⟨δ, ⟨hδ_pos, hδ_comp⟩, _⟩, hδ_prop⟩ :=
    h_rh hρ_mem ⟨hh_pos, lt_of_le_of_lt hh_le_ρ hρ_mem.2⟩
  obtain ⟨_, hδ_half, hδ_top, _, hδ_cube⟩ := hδ_prop hδ_pos hδ_comp
  have hρ_eighth : ρ ^ (1 / 8 : ℝ) ≤ t0 := by
    have h1 : ρ ^ (1 / 8 : ℝ) ≤ (t0 ^ (8 : ℕ)) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow hρ_pos.le hρ_le_t0 (by norm_num)
    conv_rhs at h1 => rw [show (1 / 8 : ℝ) = ((8 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast ht0_pos.le (by norm_num)]
    exact h1
  have hh_split : h = ρ ^ (a + 2) * ρ ^ (1 / 8 : ℝ) := by
    dsimp [h]; rw [show (a : ℝ) + 2 + 1 / 8 = ((a + 2 : ℕ) : ℝ) + 1 / 8 by push_cast; ring,
      Real.rpow_add hρ_pos, Real.rpow_natCast]
  have hhr_cond : (h / ρ) ^ 2 ≤ (1 / 16 : ℝ) * h * ρ ^ a := by
    have h_le_a2 : h ≤ (1 / 16 : ℝ) * ρ ^ (a + 2) := by
      rw [hh_split, mul_comm (ρ ^ (a + 2)) _]
      exact mul_le_mul_of_nonneg_right (hρ_eighth.trans (min_le_left _ _)) (pow_nonneg hρ_pos.le _)
    rw [div_pow, div_le_iff₀ (pow_pos hρ_pos 2)]
    calc h ^ 2 = h * h := sq h
      _ ≤ h * ((1 / 16 : ℝ) * ρ ^ (a + 2)) := mul_le_mul_of_nonneg_left h_le_a2 hh_pos.le
      _ = (1 / 16 : ℝ) * h * ρ ^ a * ρ ^ 2 := by rw [pow_add]; ring
  have hlen_le := subRiemannianLengthOn_cutRectHorizCurve_total_le (b := b) hα hα_one hε0 hε.2
    hρ_pos h2ρ.le hh_pos.le (lt_of_le_of_lt hh_le_ρ hρ_lt_half) hδ_pos.le hδ_half hδ_top hhr_cond
  let P : ℝ := h * ρ ^ (a + 1); have hP_pos : 0 < P := mul_pos hh_pos (pow_pos hρ_pos _)
  have hP_eq : P = ρ ^ (2 * (a : ℝ) + 3 + 1 / 8) := by
    dsimp [P, h]
    rw [← Real.rpow_natCast ρ (a + 1), ← Real.rpow_add hρ_pos]
    congr 1; push_cast; ring
  have hP_cube : P ^ 3 = ρ ^ (6 * (a : ℝ) + 9 + 3 / 8) := by
    rw [hP_eq, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hρ_pos.le]; congr 1; ring
  have h_exp_ineq : h ^ 2 * ρ ^ (b + 1) ≤ P ^ 3 * ρ ^ (7 / 8 : ℝ) := by
    have hhb : h ^ 2 * ρ ^ (b + 1) = ρ ^ (2 * (a : ℝ) + (b : ℝ) + 5 + 1 / 4) := by
      dsimp [h]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hρ_pos.le,
        ← Real.rpow_natCast ρ (b + 1), ← Real.rpow_add hρ_pos]; congr 1; push_cast; ring
    have hPr : P ^ 3 * ρ ^ (7 / 8 : ℝ) = ρ ^ (6 * (a : ℝ) + 10 + 1 / 4) := by
      rw [hP_cube, ← Real.rpow_add hρ_pos]; congr 1; ring
    rw [hhb, hPr]
    have hb_ge : (4 * a + 5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 4 * a + 5 ≤ b)
    exact Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_lt_one.le (by linarith)
  have hρ_78_le : ρ ^ (7 / 8 : ℝ) ≤ ε ^ (b + 1) / (524288 * C) :=
    (Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_lt_one.le (by norm_num)).trans
      (hρ_eighth.trans (min_le_right _ _))
  have h4δ_cube : (4 * δ) ^ 3 < ((1 / 16 : ℝ) * P) ^ 3 := by
    have hC_pos : 0 < C / ε ^ (b + 1) := div_pos hC (pow_pos hε0 _)
    have hεp0 : ε ^ (b + 1) ≠ 0 := pow_ne_zero (b + 1) hε0.ne'
    calc (4 * δ) ^ 3 = 64 * δ ^ 3 := by ring
      _ ≤ 64 * (C / ε ^ (b + 1)) * (h ^ 2 * ρ ^ (b + 1)) := by nlinarith
      _ ≤ 64 * (C / ε ^ (b + 1)) * (P ^ 3 * ρ ^ (7 / 8 : ℝ)) := by gcongr
      _ ≤ 64 * (C / ε ^ (b + 1)) * (P ^ 3 * (ε ^ (b + 1) / (524288 * C))) := by gcongr
      _ = (1 / 8192 : ℝ) * P ^ 3 := by field_simp [hC.ne', hεp0]; norm_num
      _ < ((1 / 16 : ℝ) * P) ^ 3 := by nlinarith [pow_pos hP_pos 3]
  have h4δ_lt : 4 * δ < (1 / 16 : ℝ) * P := lt_of_pow_lt_pow_left₀ 3 (by positivity) h4δ_cube
  have hlen_lt : subRiemannianLengthOn (modelMetric a α) (cutRectHorizCurve b ε ρ h δ) 0 7 < ε := by
    have hp_eq : (1 / 16 : ℝ) * h * ρ ^ (a + 1) = (1 / 16 : ℝ) * P := by dsimp [P]; ring
    linarith
  have h_end0 : cutRectHorizCurve b ε ρ h δ (7 * 0) = modelGamma 0 := by
    rw [mul_zero, cutRectHorizCurve_zero_eq_modelGamma]
  have h_end1 : cutRectHorizCurve b ε ρ h δ (7 * 1) = modelGamma ε := by
    rw [mul_one]; exact (isL2CompetingCurveFor_iff.mp hδ_comp).2.2.2
  have hed_le := subRiemannianEDist_le_length (g := modelMetric a α)
    (isHorizontalACCurveOn_cutRectHorizCurve_reparam (b := b) hε0 hρ_pos.le h2ρ.le hh_pos.le
      (lt_of_le_of_lt hh_le_ρ hρ_lt_half) hδ_pos.le hδ_half hδ_top) h_end0 h_end1
  rw [subRiemannianLengthOn_reparam_unit (modelMetric a α) (cutRectHorizCurve b ε ρ h δ)
    (by norm_num)] at hed_le
  have hed_lt : subRiemannianEDist modelBaseOpens (modelPsi b) (modelMetric a α)
      (modelGamma 0) (modelGamma ε) < ENNReal.ofReal ε :=
    lt_of_le_of_lt hed_le ((ENNReal.ofReal_lt_ofReal_iff hε0).mpr hlen_lt)
  exact ⟨ρ, h, δ, hδ_comp, hlen_lt, hed_lt, by
    rw [subRiemannianDist_apply]; exact ENNReal.toReal_lt_of_lt_ofReal hed_lt⟩

/-- Non-minimality of `modelGamma`: whenever `4 * a + 4 < b`, `IsSmoothAlpha α`, and `α ≡ 1` on
`(-1, 1)`, the abnormal curve `modelGamma(t) = (0, t, 0)` is not locally a sub-Riemannian geodesic
on `(-1, 1)`. -/
theorem not_isLocallySubRiemannianGeodesicOn_modelGamma {a b : ℕ} (hb : 4 * a + 4 < b)
    {α : ℝ → ℝ} (hα : IsSmoothAlpha α) (hα_one : ∀ t ∈ Ioo (-1 : ℝ) 1, α t = 1) :
    ¬ IsLocallySubRiemannianGeodesicOn modelBaseOpens (modelPsi b) (modelMetric a α)
        modelGamma (Ioo (-1 : ℝ) 1) := by
  rw [isLocallySubRiemannianGeodesicOn_iff]; rintro ⟨_, hloc⟩
  obtain ⟨δ, hδ, hgeo⟩ := hloc 0 ⟨by norm_num, by norm_num⟩
  let ε : ℝ := min (δ / 2) (1 / 2); have hε0 : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h0_mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∩ Icc (0 - δ) (0 + δ) :=
    ⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩
  have hε_mem : ε ∈ Ioo (-1 : ℝ) 1 ∩ Icc (0 - δ) (0 + δ) :=
    ⟨⟨by linarith, hε1⟩, by linarith [min_le_left (δ / 2) (1 / 2 : ℝ)],
      by linarith [min_le_left (δ / 2) (1 / 2 : ℝ)]⟩
  rw [isSubRiemannianGeodesicOn_iff] at hgeo
  have heq := hgeo.2 0 h0_mem ε hε_mem; rw [zero_sub, abs_neg, abs_of_pos hε0] at heq
  obtain ⟨_, _, _, _, _, hed_lt, _⟩ :=
    exists_shorter_competingCurve_modelGamma hb hα hα_one ⟨hε0, hε1⟩
  rw [heq] at hed_lt; exact lt_irrefl _ hed_lt

/-- Concrete `(b = 10, a = 1)` non-minimality witness: for `b = 10`, `a = 1`, and `α ≡ 1`,
`modelGamma` is not locally a sub-Riemannian geodesic on `(-1, 1)`. -/
theorem not_isLocallySubRiemannianGeodesicOn_modelGamma_ten_one :
    ¬ IsLocallySubRiemannianGeodesicOn modelBaseOpens (modelPsi 10)
        (modelMetric 1 (fun _ ↦ 1)) modelGamma (Ioo (-1 : ℝ) 1) :=
  not_isLocallySubRiemannianGeodesicOn_modelGamma (by norm_num)
    (isSmoothAlpha_iff.mpr ⟨contDiffOn_const, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩⟩) (fun _ _ ↦ rfl)

end Papers.arxiv_2505_11284
