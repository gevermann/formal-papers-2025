module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asena Çetinkaya and Şahsene Altınkaya,
   "Briot-Bouquet differential subordinations of analytic functions involving the Mittag-Leffler
   function defined in Cardioid domain", arXiv:2510.23560 (v1), https://arxiv.org/abs/2510.23560.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic

import PaperLib.Analysis.UnivalentFunctions.Convexity

/-!
# Ma–Minda Classes, Janowski Kernels, and Cardioid Domain Geometry

Formalizes the Ma–Minda and Janowski starlike classes, the Sharma–Jain–Ravichandran cardioid map
$h_c(z) = 1 + \frac{4}{3} z + \frac{2}{3} z^2$, its domain geometry (univalence, starlikeness
with respect to $1$, non-convexity on $\mathbb{D}$, radial bounds, and open exterior), and the
half-disc rescaling $h_c(z / 2)$ (convexity on $\mathbb{D}$ and real-part bound $> 1 / 2$) from
Sections 1–2 of Asena Çetinkaya and Şahsene Altınkaya, *"Briot-Bouquet differential subordinations
of analytic functions involving the Mittag-Leffler function defined in Cardioid domain"*
(`arXiv:2510.23560v1`).

## Main declarations

- `logDerivNormalized_id`, `IsMaMindaStarlike`, `janowskiKernel`, `IsJanowskiStarlike`,
  `isJanowskiStarlike_iff_isStarlikeOfOrder`: Ma–Minda and Janowski starlike classes.
- `cardioidMap`, `IsCardioidStarlike`, `injOn_cardioidMap_ball`, `re_cardioidMap_pos`,
  `sInf_re_cardioidMap_ball`, `mem_image_cardioidMap_ball_iff`,
  `ball_one_two_thirds_subset_image_cardioidMap`, `starConvex_one_image_cardioidMap_ball`,
  `cardioidMap_boundary_eq`, `not_convex_image_cardioidMap_ball`, `re_cardioidMap_ge_of_norm_le`,
  `re_cardioidMap_lt_at_half_circle`, `isCardioidStarlike_add_quarter_sq`: cardioid map & geometry.
- `cardioidHalfMap`, `re_one_add_mul_deriv_div_cardioidHalfMap_pos`,
  `convex_image_cardioidHalfMap_ball`, `re_cardioidHalfMap_gt_half`,
  `isSubordinate_half_of_isSubordinate_cardioid`,
  `not_mem_closure_image_cardioidMap_of_cardioidMargin_neg`: half-disc convexity and exterior.

## Source correspondence

In `arXiv:2510.23560v1`:
- Section 1 (`\label{aa}`, Ma–Minda and Janowski classes): `forall_dslope_ne_zero_iff`,
  `IsMaMindaStarlike`, `janowskiKernel`, `IsJanowskiStarlike`,
  `isJanowskiStarlike_iff_isStarlikeOfOrder`.
- Sections 1–2 (cardioid map $h_c$, boundary equation, radial bounds): `cardioidMap`,
  `IsCardioidStarlike`, `injOn_cardioidMap_ball`, `re_cardioidMap_pos`, `sInf_re_cardioidMap_ball`,
  `cardioidMap_conj`, `re_mul_deriv_cardioidMap_div_sub_one_pos`,
  `starConvex_one_image_cardioidMap_ball`, `cardioidMap_boundary_eq`,
  `not_convex_image_cardioidMap_ball`, `re_cardioidMap_ge_of_norm_le`,
  `norm_cardioidMap_ge_of_norm_le`, `re_cardioidMap_lt_at_half_circle`, `cardioidHalfMap`,
  `convex_image_cardioidHalfMap_ball`, `re_cardioidHalfMap_gt_half`,
  `isSubordinate_half_of_isSubordinate_cardioid`.
-/

public section

namespace Papers.arxiv_2510_23560

open Complex Filter Metric Set Topology

private lemma dslope_id_zero : dslope (id : ℂ → ℂ) 0 = fun _ ↦ 1 := funext fun z ↦ by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [dslope_of_ne _ hz, slope_def_field]; simp [div_self hz]

/-- Congruence of `dslope · 0` on `Metric.ball (0 : ℂ) 1`. -/
theorem dslope_congr_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (dslope f₁ 0) (dslope f₂ 0) (Metric.ball 0 1) := fun z hz ↦ by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, dslope_same, (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq]
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, heq hz, heq h0]

/-- Congruence of `Complex.logDerivNormalized` on `Metric.ball (0 : ℂ) 1`. -/
theorem logDerivNormalized_congr_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (logDerivNormalized f₁) (logDerivNormalized f₂) (Metric.ball 0 1) := fun z hz ↦ by
  have hd := dslope_congr_ball heq
  rw [logDerivNormalized_def, logDerivNormalized_def, hd hz,
    (hd.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]

private lemma one_add_mul_ne_zero_of_norm_le_one {N z : ℂ} (hN : ‖N‖ ≤ 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 + N * z ≠ 0 := by
  have hlt : ‖-N * z‖ < 1 := by
    rw [norm_mul, norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg z) hN).trans_lt (mem_ball_zero_iff.mp hz)
  simpa [sub_eq_add_neg] using (isUnit_one_sub_of_norm_lt_one hlt).ne_zero

/-! ### Part 1: Ma–Minda and Janowski starlike classes -/

section MaMindaAndJanowski

/-- For `IsNormalizedAnalytic f`, `dslope f 0` is nowhere vanishing on `Metric.ball (0 : ℂ) 1` iff
`f` has no nonzero zeros in `Metric.ball (0 : ℂ) 1`. -/
theorem forall_dslope_ne_zero_iff {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 := by
  refine ⟨fun hd z hz hne ↦ ?_, fun h z hz ↦ ?_⟩
  · rw [hf.eq_mul_dslope z]; exact mul_ne_zero hne (hd z hz)
  · by_cases hz0 : z = 0
    · subst hz0; rw [hf.dslope_zero]; exact one_ne_zero
    · rw [hf.dslope_eq_div hz0]; exact div_ne_zero (h z hz hz0) hz0
/-- The normalized logarithmic derivative of `id` is identically `1`. -/
theorem logDerivNormalized_id (z : ℂ) : logDerivNormalized id z = 1 := by
  rw [logDerivNormalized_def, dslope_id_zero, deriv_const, mul_zero, zero_div, add_zero]
/-- The Ma–Minda starlike class $\mathcal{S}^*(h)$ on `Metric.ball (0 : ℂ) 1`. -/
def IsMaMindaStarlike (h f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    IsSubordinate (logDerivNormalized f) h
theorem isMaMindaStarlike_def (h f : ℂ → ℂ) :
    IsMaMindaStarlike h f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧ IsSubordinate (logDerivNormalized f) h := by
  rfl
@[simp, grind =] theorem isMaMindaStarlike_iff {h f : ℂ → ℂ} :
    IsMaMindaStarlike h f ↔ IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧ IsSubordinate (logDerivNormalized f) h := by
  rfl
/-- Every function in `IsMaMindaStarlike h` is nonzero on `Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem IsMaMindaStarlike.ne_zero {h f : ℂ → ℂ} (hf : IsMaMindaStarlike h f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) : f z ≠ 0 :=
  (forall_dslope_ne_zero_iff hf.1).mp hf.2.1 z hz hz0
/-- For `IsMaMindaStarlike h f`, `logDerivNormalized f` is holomorphic on `Metric.ball 0 1`. -/
theorem IsMaMindaStarlike.differentiableOn_logDerivNormalized {h f : ℂ → ℂ}
    (hf : IsMaMindaStarlike h f) : DifferentiableOn ℂ (logDerivNormalized f) (Metric.ball 0 1) :=
  Complex.differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
    hf.1.differentiableOn hf.2.1
/-- If `IsMaMindaStarlike h f` holds for some `f`, then `h 0 = 1`. -/
theorem IsMaMindaStarlike.map_zero_eq_one {h f : ℂ → ℂ} (hf : IsMaMindaStarlike h f) :
    h 0 = 1 := by simpa using hf.2.2.map_zero_eq.symm
/-- Left congruence of `IsMaMindaStarlike` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaStarlike.congr_left {h₁ h₂ f : ℂ → ℂ} (hf : IsMaMindaStarlike h₁ f)
    (heq : Set.EqOn h₁ h₂ (Metric.ball 0 1)) : IsMaMindaStarlike h₂ f :=
  ⟨hf.1, hf.2.1, hf.2.2.congr_right heq⟩
/-- Right congruence of `IsMaMindaStarlike` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsMaMindaStarlike.congr_right {h f₁ f₂ : ℂ → ℂ} (hf : IsMaMindaStarlike h f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsMaMindaStarlike h f₂ :=
  ⟨hf.1.congr heq, fun z hz ↦ dslope_congr_ball heq hz ▸ hf.2.1 z hz,
    hf.2.2.congr_left (logDerivNormalized_congr_ball heq)⟩
/-- Whenever `h 0 = 1`, the identity map belongs to `IsMaMindaStarlike h`. -/
theorem isMaMindaStarlike_id {h : ℂ → ℂ} (hh0 : h 0 = 1) : IsMaMindaStarlike h id :=
  ⟨isNormalizedAnalytic_id, fun _ _ ↦ by rw [dslope_id_zero]; exact one_ne_zero,
    isSubordinate_iff.mpr ⟨fun _ ↦ 0, isSchwarzMap_zero, fun z _ ↦ by
      rw [logDerivNormalized_id, Function.comp_apply, hh0]⟩⟩
/-- The Janowski linear fractional kernel $h_{M, N}(z) = \frac{1 + M z}{1 + N z}$. -/
noncomputable def janowskiKernel (M N z : ℂ) : ℂ := (1 + M * z) / (1 + N * z)
theorem janowskiKernel_def (M N : ℂ) :
    janowskiKernel M N = fun z ↦ (1 + M * z) / (1 + N * z) := by rfl
@[grind =] theorem janowskiKernel_apply (M N z : ℂ) :
    janowskiKernel M N z = (1 + M * z) / (1 + N * z) := by rfl
@[simp] theorem janowskiKernel_zero (M N : ℂ) : janowskiKernel M N 0 = 1 := by
  simp [janowskiKernel_apply]
/-- For `‖N‖ ≤ 1`, `janowskiKernel M N` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_janowskiKernel_ball (M : ℂ) {N : ℂ} (hN : ‖N‖ ≤ 1) :
    DifferentiableOn ℂ (janowskiKernel M N) (Metric.ball 0 1) := by
  rw [janowskiKernel_def]
  exact ((differentiableOn_const 1).add (differentiableOn_id.const_mul M)).div
    ((differentiableOn_const 1).add (differentiableOn_id.const_mul N))
    fun _ hz ↦ one_add_mul_ne_zero_of_norm_le_one hN hz
/-- For `‖N‖ ≤ 1` and `M ≠ N`, `janowskiKernel M N` is injective on `Metric.ball 0 1`. -/
theorem injOn_janowskiKernel_ball {M N : ℂ} (hN : ‖N‖ ≤ 1) (hMN : M ≠ N) :
    Set.InjOn (janowskiKernel M N) (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
  rw [janowskiKernel_apply, janowskiKernel_apply, div_eq_div_iff
    (one_add_mul_ne_zero_of_norm_le_one hN hz₁) (one_add_mul_ne_zero_of_norm_le_one hN hz₂)] at heq
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (M - N) * (z₁ - z₂) = 0 by
    linear_combination heq)).resolve_left (sub_ne_zero.mpr hMN))
/-- The Janowski starlike class $\mathcal{S}^*[M, N] = \mathcal{S}^*((1 + M z) / (1 + N z))$. -/
def IsJanowskiStarlike (M N : ℝ) (f : ℂ → ℂ) : Prop := IsMaMindaStarlike (janowskiKernel M N) f
theorem isJanowskiStarlike_def (M N : ℝ) (f : ℂ → ℂ) :
    IsJanowskiStarlike M N f ↔ IsMaMindaStarlike (janowskiKernel M N) f := by rfl
@[simp, grind =] theorem isJanowskiStarlike_iff {M N : ℝ} {f : ℂ → ℂ} :
    IsJanowskiStarlike M N f ↔ IsMaMindaStarlike (janowskiKernel M N) f := by rfl
/-- The identity map belongs to `IsJanowskiStarlike M N` for all `M, N : ℝ`. -/
theorem isJanowskiStarlike_id (M N : ℝ) : IsJanowskiStarlike M N id :=
  isMaMindaStarlike_id (janowskiKernel_zero M N)
/-- For `δ < 1`, `janowskiKernel (1 - 2 * δ) (-1)` maps `Metric.ball 0 1` onto `{u | δ < u.re}`. -/
theorem image_janowskiKernel_ball_of_lt_one {δ : ℝ} (hδ : δ < 1) :
    janowskiKernel ((1 - 2 * δ : ℝ) : ℂ) (-1) '' Metric.ball (0 : ℂ) 1 = {u : ℂ | δ < u.re} := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  ext u; simp only [mem_image, Set.mem_ofPred_eq]; refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨w, hw, rfl⟩
    have h1w : 1 - w ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hw)).ne_zero
    rw [show janowskiKernel ((1 - 2 * δ : ℝ) : ℂ) (-1) w =
        (δ : ℂ) + ((1 - δ : ℝ) : ℂ) * cayleyCaratheodoryKernel w by
      rw [janowskiKernel_apply, cayleyCaratheodoryKernel_apply,
        show (1 : ℂ) + (-1 : ℂ) * w = 1 - w by ring]
      push_cast; field_simp [h1w]; ring, add_re, ofReal_re, re_ofReal_mul]
    nlinarith [isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hw]
  · set v : ℂ := (u - (δ : ℂ)) / ((1 - δ : ℝ) : ℂ)
    have hvre : 0 < v.re := by
      rw [div_ofReal_re, sub_re, ofReal_re]; exact div_pos (by linarith) h1δ
    have hv1_ne : v + 1 ≠ 0 := fun h0 ↦ by
      have hre := congrArg re h0; simp only [add_re, one_re, zero_re] at hre; linarith
    set w : ℂ := (v - 1) / (v + 1)
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr hv1_ne)]
      have hsq : ‖v + 1‖ ^ 2 - ‖v - 1‖ ^ 2 = 4 * v.re := by
        simp only [← normSq_eq_norm_sq, normSq_apply, add_re, sub_re, one_re, add_im, sub_im,
          one_im]; ring
      nlinarith [norm_nonneg (v - 1), norm_pos_iff.mpr hv1_ne]
    refine ⟨w, hw_ball, ?_⟩
    have hden : 1 + (-1 : ℂ) * w = 2 / (v + 1) := by dsimp only [w]; field_simp [hv1_ne]; ring
    have hnum : 1 + ((1 - 2 * δ : ℝ) : ℂ) * w =
        2 * (((1 - δ : ℝ) : ℂ) * v + (δ : ℂ)) / (v + 1) := by
      dsimp only [w]; push_cast; field_simp [hv1_ne]; ring
    have hv_eq : ((1 - δ : ℝ) : ℂ) * v + (δ : ℂ) = u := by
      dsimp only [v]; rw [mul_div_cancel₀ _ (ofReal_ne_zero.mpr h1δ.ne'), sub_add_cancel]
    rw [janowskiKernel_apply, hden, hnum, hv_eq]; field_simp [hv1_ne]
/-- **Janowski bridge to starlike functions of order `δ`.** For every `δ < 1`,
`IsJanowskiStarlike (1 - 2 * δ) (-1) f ↔ IsStarlikeOfOrder δ f`. -/
theorem isJanowskiStarlike_iff_isStarlikeOfOrder {δ : ℝ} (hδ : δ < 1) {f : ℂ → ℂ} :
    IsJanowskiStarlike (1 - 2 * δ) (-1) f ↔ IsStarlikeOfOrder δ f := by
  rw [isJanowskiStarlike_iff, isMaMindaStarlike_iff, isStarlikeOfOrder_iff,
    isNormalizedHolomorphicOn_ball_iff]
  refine and_congr_right fun hf ↦ and_congr_right fun hne ↦ ?_
  have hlog_diff := Complex.differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
    hf.differentiableOn hne
  have hN : ‖((-1 : ℝ) : ℂ)‖ ≤ 1 := by simp
  have hMN : ((1 - 2 * δ : ℝ) : ℂ) ≠ ((-1 : ℝ) : ℂ) := fun heq ↦ by
    have hre := congrArg re heq; simp only [ofReal_re] at hre; linarith
  rw [isSubordinate_iff_of_injOn hlog_diff (differentiableOn_janowskiKernel_ball _ hN)
    (injOn_janowskiKernel_ball hN hMN), logDerivNormalized_zero, janowskiKernel_zero,
    ofReal_neg, ofReal_one, image_janowskiKernel_ball_of_lt_one hδ]
  refine ⟨fun ⟨_, hsub⟩ z hz ↦ hsub ⟨z, hz, rfl⟩, fun hre ↦ ⟨rfl, ?_⟩⟩
  rintro _ ⟨z, hz, rfl⟩; exact hre z hz

end MaMindaAndJanowski

/-! ### Part 2: Sharma–Jain–Ravichandran cardioid function $h_c$ and class $\mathcal{S}^*_c$ -/

section CardioidMap

/-- The cardioid function $h_c(z) = 1 + \frac{4 z}{3} + \frac{2 z^2}{3}$ of Sharma et al. -/
noncomputable def cardioidMap (z : ℂ) : ℂ := 1 + 4 * z / 3 + 2 * z ^ 2 / 3
theorem cardioidMap_def : cardioidMap = fun z ↦ 1 + 4 * z / 3 + 2 * z ^ 2 / 3 := by rfl
@[grind =] theorem cardioidMap_apply (z : ℂ) :
    cardioidMap z = 1 + 4 * z / 3 + 2 * z ^ 2 / 3 := by rfl
@[simp] theorem cardioidMap_zero : cardioidMap 0 = 1 := by simp [cardioidMap_apply]
/-- Completed-square decomposition `cardioidMap z = 1 / 3 + (2 / 3) * (1 + z) ^ 2`. -/
theorem cardioidMap_eq_one_third_add (z : ℂ) :
    cardioidMap z = 1 / 3 + (2 / 3 : ℂ) * (1 + z) ^ 2 := by rw [cardioidMap_apply]; ring
/-- Complex derivative `HasDerivAt cardioidMap (4 / 3 + 4 * z / 3) z` at every `z : ℂ`. -/
theorem hasDerivAt_cardioidMap (z : ℂ) : HasDerivAt cardioidMap (4 / 3 + 4 * z / 3) z := by
  rw [cardioidMap_def]
  have hd1 : HasDerivAt (fun w : ℂ ↦ 1 + 4 * w / 3) (4 / 3) z := by
    simpa [div_eq_mul_inv] using
      (((hasDerivAt_id' z).const_mul (4 : ℂ)).div_const (3 : ℂ)).const_add (1 : ℂ)
  exact hd1.add ((((hasDerivAt_pow 2 z).const_mul (2 : ℂ)).div_const (3 : ℂ)).congr_deriv
    (by push_cast; ring))
/-- Derivative formula `deriv cardioidMap z = 4 / 3 + 4 * z / 3`. -/
theorem deriv_cardioidMap (z : ℂ) : deriv cardioidMap z = 4 / 3 + 4 * z / 3 :=
  (hasDerivAt_cardioidMap z).deriv
/-- `cardioidMap` is entire on `ℂ`. -/
theorem differentiable_cardioidMap : Differentiable ℂ cardioidMap :=
  fun z ↦ (hasDerivAt_cardioidMap z).differentiableAt
/-- `cardioidMap` is complex differentiable on every subset of `ℂ`. -/
theorem differentiableOn_cardioidMap {s : Set ℂ} : DifferentiableOn ℂ cardioidMap s :=
  differentiable_cardioidMap.differentiableOn
/-- Conjugate symmetry `cardioidMap (conj z) = conj (cardioidMap z)`. -/
theorem cardioidMap_conj (z : ℂ) :
    cardioidMap (starRingEnd ℂ z) = starRingEnd ℂ (cardioidMap z) := by
  rw [cardioidMap_apply, cardioidMap_apply]; simp [map_ofNat]
/-- Univalence of `cardioidMap` on `{z : ℂ | -1 < z.re}`. -/
theorem injOn_cardioidMap_of_re_gt_neg_one : Set.InjOn cardioidMap {z : ℂ | -1 < z.re} :=
  fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hfac : (2 / 3 : ℂ) * (z₁ - z₂) * (2 + z₁ + z₂) = 0 := by
      have hsub := sub_eq_zero.mpr heq; rw [cardioidMap_apply, cardioidMap_apply] at hsub
      linear_combination hsub
    have hsum_ne : (2 : ℂ) + z₁ + z₂ ≠ 0 := fun h0 ↦ by
      have hre := congrArg re h0; simp only [add_re, re_ofNat, zero_re] at hre
      rw [Set.mem_ofPred_eq] at hz₁ hz₂; linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))
    · exact absurd h2 hsum_ne
/-- Univalence of `cardioidMap` on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_cardioidMap_ball : Set.InjOn cardioidMap (Metric.ball 0 1) :=
  injOn_cardioidMap_of_re_gt_neg_one.mono fun z hz ↦ by
    rw [Set.mem_ofPred_eq]; linarith [neg_le_of_abs_le (abs_re_le_norm z), mem_ball_zero_iff.mp hz]
/-- Sum-of-squares decomposition `(cardioidMap z).re = (2 / 3) * (1 - ‖z‖ ^ 2) +
(4 / 3) * (z.re + 1 / 2) ^ 2`. -/
theorem re_cardioidMap_eq (z : ℂ) :
    (cardioidMap z).re = (2 / 3 : ℝ) * (1 - ‖z‖ ^ 2) + (4 / 3 : ℝ) * (z.re + 1 / 2) ^ 2 := by
  rw [cardioidMap_eq_one_third_add, show ‖z‖ ^ 2 = z.re * z.re + z.im * z.im by
    rw [← normSq_eq_norm_sq, normSq_apply]]
  simp only [sq, add_re, mul_re, div_ofNat_re, one_re, add_im, mul_im, div_ofNat_im, one_im,
    re_ofNat, im_ofNat]; ring
/-- Imaginary-part formula `(cardioidMap z).im = (4 / 3) * z.im * (1 + z.re)`. -/
theorem im_cardioidMap_eq (z : ℂ) : (cardioidMap z).im = (4 / 3 : ℝ) * z.im * (1 + z.re) := by
  rw [cardioidMap_eq_one_third_add]
  simp only [sq, add_im, mul_im, div_ofNat_re, div_ofNat_im, one_re, one_im, add_re, re_ofNat,
    im_ofNat]; ring
/-- Every point `z ∈ Metric.ball (0 : ℂ) 1` satisfies `0 < (cardioidMap z).re`. -/
theorem re_cardioidMap_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 0 < (cardioidMap z).re := by
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [re_cardioidMap_eq]; nlinarith [sq_nonneg (z.re + 1 / 2)]
/-- `cardioidMap` belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_cardioidMap : IsNormalizedCaratheodory cardioidMap :=
  isNormalizedCaratheodory_iff.mpr
    ⟨isCaratheodoryOnDisc_iff.mpr
      ⟨differentiableOn_cardioidMap, fun _ hz ↦ (re_cardioidMap_pos hz).le⟩, cardioidMap_zero⟩
/-- **Failure of `cardioidMap (-r)` as radial minimum for `1 / 2 < r`:** at
`z = -1 / 2 + √(r ^ 2 - 1 / 4) * I`, `‖z‖ = r` and
`(cardioidMap z).re = (2 / 3) * (1 - r ^ 2) < 1 - 4 * r / 3 + 2 * r ^ 2 / 3`. -/
theorem re_cardioidMap_lt_at_half_circle {r : ℝ} (hr : 1 / 2 < r) :
    let z : ℂ := ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt (r ^ 2 - 1 / 4) : ℝ) : ℂ) * I
    ‖z‖ = r ∧ (cardioidMap z).re = (2 / 3 : ℝ) * (1 - r ^ 2) ∧
      (cardioidMap z).re < 1 - 4 * r / 3 + 2 * r ^ 2 / 3 := by
  intro z
  have hrad_pos : 0 < r ^ 2 - 1 / 4 := by nlinarith
  have hnorm_sq : ‖z‖ ^ 2 = r ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero, add_im, mul_im, zero_add]
    nlinarith [Real.sq_sqrt hrad_pos.le]
  have hnorm : ‖z‖ = r := by nlinarith [norm_nonneg z]
  have hval : (cardioidMap z).re = (2 / 3 : ℝ) * (1 - r ^ 2) := by
    rw [re_cardioidMap_eq, hnorm_sq, show z.re = -1 / 2 by simp [z]]; ring
  exact ⟨hnorm, hval, by rw [hval]; nlinarith [sq_pos_of_pos (by linarith : 0 < r - 1 / 2)]⟩
/-- Sharp infimum `sInf ((cardioidMap ·).re '' Metric.ball 0 1) = 0`. -/
theorem sInf_re_cardioidMap_ball :
    sInf ((fun z : ℂ ↦ (cardioidMap z).re) '' Metric.ball (0 : ℂ) 1) = 0 := by
  have hbdd : BddBelow ((fun z : ℂ ↦ (cardioidMap z).re) '' Metric.ball (0 : ℂ) 1) :=
    ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact (re_cardioidMap_pos hz).le⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_csInf ⟨_, 0, mem_ball_self one_pos, rfl⟩ fun _ ⟨z, hz, hy⟩ ↦
      hy ▸ (re_cardioidMap_pos hz).le)
  set r : ℝ := max (3 / 4) (1 - min (1 / 4) (ε / 2))
  have hr_gt : 1 / 2 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hm_pos : (0 : ℝ) < min (1 / 4) (ε / 2) := lt_min (by norm_num) (half_pos hε)
  have hr_lt : r < 1 := max_lt (by norm_num) (by linarith)
  obtain ⟨hnorm, hval, -⟩ := re_cardioidMap_lt_at_half_circle hr_gt
  refine (csInf_le hbdd ⟨_, mem_ball_zero_iff.mpr (hnorm.trans_lt hr_lt), rfl⟩).trans ?_
  dsimp only; rw [hval, zero_add]
  have h1r : 1 - r ≤ ε / 2 := by
    linarith [le_max_right (3 / 4 : ℝ) (1 - min (1 / 4) (ε / 2)), min_le_right (1 / 4 : ℝ) (ε / 2)]
  nlinarith [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
/-- Analytic starlikeness of `cardioidMap` with respect to `1`: `2 * (1 + z) / (2 + z)`
has strictly positive real part throughout `Metric.ball (0 : ℂ) 1`. -/
theorem re_two_mul_one_add_div_two_add_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (2 * (1 + z) / (2 + z)).re := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h2z_norm : 2 - ‖z‖ ≤ ‖(2 : ℂ) + z‖ := by
    simpa [sub_neg_eq_add] using norm_sub_norm_le (2 : ℂ) (-z)
  have h2z_pos : 0 < ‖(2 : ℂ) + z‖ := by linarith
  have hquot_lt : ‖z / (2 + z)‖ < 1 := by rw [norm_div, div_lt_one h2z_pos]; linarith
  rw [show 2 * (1 + z) / (2 + z) = 1 + z / (2 + z) by
    field_simp [norm_pos_iff.mp h2z_pos]; ring, add_re, one_re]
  linarith [neg_le_of_abs_le (abs_re_le_norm (z / (2 + z)))]
/-- Pointwise starlikeness with respect to `1` on `Metric.ball (0 : ℂ) 1 \ {0}`. -/
theorem re_mul_deriv_cardioidMap_div_sub_one_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) : 0 < (z * deriv cardioidMap z / (cardioidMap z - 1)).re := by
  rw [deriv_cardioidMap, cardioidMap_apply,
    show 1 + 4 * z / 3 + 2 * z ^ 2 / 3 - 1 = (2 / 3 : ℂ) * z * (2 + z) by ring,
    show z * (4 / 3 + 4 * z / 3) = (2 / 3 : ℂ) * z * (2 * (1 + z)) by ring,
    mul_div_mul_left _ _ (mul_ne_zero (by norm_num) hz0)]
  exact re_two_mul_one_add_div_two_add_pos hz
private lemma mem_sq_image_ball_one_iff (W : ℂ) :
    (∃ z ∈ Metric.ball (0 : ℂ) 1, (1 + z) ^ 2 = W) ↔ ‖W‖ ^ 2 < 2 * (‖W‖ + W.re) := by
  refine ⟨?_, fun hW ↦ ?_⟩
  · rintro ⟨z, hz, rfl⟩
    set ζ : ℂ := 1 + z
    have hζ1 : ‖ζ - 1‖ ^ 2 < 1 := by
      have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [show ζ - 1 = z by simp [ζ]]; nlinarith [norm_nonneg z]
    have hnsq : ‖ζ - 1‖ ^ 2 = ‖ζ‖ ^ 2 - 2 * ζ.re + 1 := by
      simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, one_re, sub_im, one_im]; ring
    have hW_sum : ‖ζ ^ 2‖ + (ζ ^ 2).re = 2 * ζ.re ^ 2 := by
      rw [norm_pow ζ 2, ← normSq_eq_norm_sq, normSq_apply]; simp only [sq, mul_re]; ring
    rw [hW_sum, norm_pow ζ 2]; nlinarith [sq_nonneg ‖ζ‖]
  · have hsum_pos : 0 < ‖W‖ + W.re := by nlinarith [sq_nonneg ‖W‖]
    set a : ℝ := Real.sqrt ((‖W‖ + W.re) / 2)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
    have ha_sq : a ^ 2 = (‖W‖ + W.re) / 2 := Real.sq_sqrt (by linarith)
    set b : ℝ := W.im / (2 * a)
    have hb_sq : b ^ 2 = (‖W‖ - W.re) / 2 := by
      have hW_nsq : W.re ^ 2 + W.im ^ 2 = ‖W‖ ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
      dsimp only [b]; rw [div_pow, mul_pow, ha_sq]; field_simp [hsum_pos.ne']; linarith
    set ζ : ℂ := (a : ℂ) + (b : ℂ) * I
    have hζ_re : ζ.re = a := by simp [ζ]
    have hζ_im : ζ.im = b := by simp [ζ]
    have hζ_sq : ζ ^ 2 = W := Complex.ext (by rw [sq, mul_re, hζ_re, hζ_im]; nlinarith)
      (by rw [sq, mul_im, hζ_re, hζ_im]; dsimp only [b]; field_simp [ha_pos.ne']; ring)
    have hζ_norm_sq : ‖ζ‖ ^ 2 = ‖W‖ := by
      rw [← normSq_eq_norm_sq, normSq_apply, hζ_re, hζ_im]; nlinarith [ha_sq, hb_sq]
    have hW_lt_2a : ‖W‖ < 2 * a := by
      nlinarith [show ‖W‖ ^ 2 < (2 * a) ^ 2 by nlinarith [ha_sq], norm_nonneg W]
    refine ⟨ζ - 1, mem_ball_zero_iff.mpr ?_, by rw [add_sub_cancel]; exact hζ_sq⟩
    have hnsq : ‖ζ - 1‖ ^ 2 = ‖ζ‖ ^ 2 - 2 * a + 1 := by
      rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re, one_im, hζ_re, hζ_im,
        ← normSq_eq_norm_sq, normSq_apply, hζ_re, hζ_im]; ring
    nlinarith [norm_nonneg (ζ - 1)]
/-- **Exact algebraic characterization of the cardioid domain.** A point `w : ℂ` lies in
`cardioidMap '' Metric.ball 0 1` iff `‖3 * w - 1‖ ^ 2 < 4 * (‖3 * w - 1‖ + 3 * w.re - 1)`. -/
theorem mem_image_cardioidMap_ball_iff (w : ℂ) :
    w ∈ cardioidMap '' Metric.ball (0 : ℂ) 1 ↔
      ‖3 * w - 1‖ ^ 2 < 4 * (‖3 * w - 1‖ + 3 * w.re - 1) := by
  set W : ℂ := (3 * w - 1) / 2
  have hequiv : (∃ z ∈ Metric.ball (0 : ℂ) 1, cardioidMap z = w) ↔
      ∃ z ∈ Metric.ball (0 : ℂ) 1, (1 + z) ^ 2 = W :=
    exists_congr fun _ ↦ and_congr_right fun _ ↦ by
      rw [cardioidMap_eq_one_third_add]; dsimp only [W]
      exact ⟨fun h ↦ by linear_combination (3 / 2 : ℂ) * h,
        fun h ↦ by linear_combination (2 / 3 : ℂ) * h⟩
  rw [mem_image, hequiv, mem_sq_image_ball_one_iff, show ‖W‖ = ‖3 * w - 1‖ / 2 by simp [W],
    show W.re = (3 * w.re - 1) / 2 by
      simp only [W, div_ofNat_re, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re]]
  constructor <;> intro h <;> linarith
/-- **Inscribed open disc:** `Metric.ball 1 (2 / 3) ⊆ cardioidMap '' Metric.ball 0 1`. -/
theorem ball_one_two_thirds_subset_image_cardioidMap :
    Metric.ball (1 : ℂ) (2 / 3) ⊆ cardioidMap '' Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
  rw [mem_image_cardioidMap_ball_iff]
  have hw1 : ‖w - 1‖ < 2 / 3 := by simpa [dist_eq_norm] using mem_ball.mp hw
  have h3w : ‖3 * (w - 1)‖ < 2 := by rw [norm_mul, norm_ofNat]; linarith
  have hexp : ‖3 * (w - 1)‖ ^ 2 = ‖3 * w - 1‖ ^ 2 - 4 * (3 * w.re - 1) + 4 := by
    simp only [← normSq_eq_norm_sq, normSq_apply, mul_re, sub_re, re_ofNat, im_ofNat, one_re,
      mul_im, sub_im, one_im]; ring
  nlinarith [norm_nonneg (3 * (w - 1)), norm_nonneg (3 * w - 1)]
/-- **Geometric starlikeness:** `cardioidMap '' Metric.ball 0 1` is star-convex wrt `1`. -/
theorem starConvex_one_image_cardioidMap_ball :
    StarConvex ℝ (1 : ℂ) (cardioidMap '' Metric.ball (0 : ℂ) 1) := by
  intro w hw a t ha ht hat; obtain rfl : a = 1 - t := by linarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact ⟨0, mem_ball_self one_pos, cardioidMap_zero⟩
  rw [mem_image_cardioidMap_ball_iff] at hw ⊢
  set u : ℂ := 3 * w - 1; set r : ℝ := ‖u‖
  have hu_ineq : r ^ 2 - 4 * u.re < 4 * r := by
    have hu_re : u.re = 3 * w.re - 1 := by
      simp only [u, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re]
    rw [hu_re]; linarith
  set ut : ℂ := 3 * ((1 - t) • (1 : ℂ) + t • w) - 1
  have hut_eq : ut = ((2 * (1 - t) : ℝ) : ℂ) + (t : ℂ) * u := by
    simp only [ut, u, Complex.real_smul]; push_cast; ring
  set R : ℝ := ‖ut‖
  have hR_sq : R ^ 2 = 4 * (1 - t) ^ 2 + 4 * t * (1 - t) * u.re + t ^ 2 * r ^ 2 := by
    have hu_sq : u.re * u.re + u.im * u.im = r ^ 2 := by
      dsimp only [r]; rw [← normSq_eq_norm_sq, normSq_apply]
    dsimp only [R]; rw [hut_eq, ← normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero, add_im, mul_im, zero_add]
    nlinarith [hu_sq]
  have hdiff_lt : R ^ 2 - 4 * ut.re < 4 * t ^ 2 * r - 4 * (1 - t ^ 2) := by
    have hut_re : ut.re = 2 * (1 - t) + t * u.re := by
      rw [hut_eq]; simp only [add_re, ofReal_re, re_ofReal_mul]
    rw [show R ^ 2 - 4 * ut.re = t ^ 2 * (r ^ 2 - 4 * u.re) - 4 * (1 - t ^ 2) by
      rw [hR_sq, hut_re]; ring]
    nlinarith [mul_lt_mul_of_pos_left hu_ineq (sq_pos_of_pos ht_pos)]
  have hR_sq_ge : 4 * (1 - t) ^ 2 - 4 * t * (1 - t) * r + t * r ^ 2 ≤ R ^ 2 := by
    rw [hR_sq]; nlinarith [mul_le_mul_of_nonneg_left hu_ineq.le (mul_nonneg ht ha)]
  have hsos : (1 + t + t ^ 2) *
      (16 * (4 * (1 - t) ^ 2 - 4 * t * (1 - t) * r + t * r ^ 2) -
        (4 * t ^ 2 * r - 4 * (1 - t ^ 2)) ^ 2) =
      16 * (1 - t) * (t * ((1 + t + t ^ 2) * r - (1 - t) * (2 + t)) ^ 2 +
        3 * (1 - t) ^ 2) := by ring
  have hrhs_nn : 0 ≤ 16 * (1 - t) * (t * ((1 + t + t ^ 2) * r - (1 - t) * (2 + t)) ^ 2 +
      3 * (1 - t) ^ 2) := by positivity
  have hsq_le : (4 * t ^ 2 * r - 4 * (1 - t ^ 2)) ^ 2 ≤ (4 * R) ^ 2 := by
    nlinarith [hR_sq_ge, show 0 < 1 + t + t ^ 2 by nlinarith]
  have hle_4R : 4 * t ^ 2 * r - 4 * (1 - t ^ 2) ≤ 4 * R := by nlinarith [norm_nonneg ut]
  have hre_ut : ut.re = 3 * ((1 - t) • (1 : ℂ) + t • w).re - 1 := by
    simp only [ut, sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re]
  dsimp only [R, ut] at hdiff_lt hle_4R; rw [hre_ut] at hdiff_lt; linarith
/-- **Boundary cardioid algebraic equation** on the unit circle `z = exp (θ * I)`. -/
theorem cardioidMap_boundary_eq (θ : ℝ) :
    let u := (cardioidMap (Complex.exp ((θ : ℂ) * I))).re
    let v := (cardioidMap (Complex.exp ((θ : ℂ) * I))).im
    (9 * u ^ 2 + 9 * v ^ 2 - 18 * u + 5) ^ 2 -
      16 * (9 * u ^ 2 + 9 * v ^ 2 - 6 * u + 1) = 0 := by
  intro u v
  have hu : 3 * u - 1 = 4 * Real.cos θ * (1 + Real.cos θ) := by
    dsimp only [u]; rw [re_cardioidMap_eq, norm_exp_ofReal_mul_I, exp_ofReal_mul_I_re]; ring
  have hv : 3 * v = 4 * Real.sin θ * (1 + Real.cos θ) := by
    dsimp only [v]; rw [im_cardioidMap_eq, exp_ofReal_mul_I_im, exp_ofReal_mul_I_re]; ring
  have hq : 9 * u ^ 2 + 9 * v ^ 2 - 6 * u + 1 = 16 * (1 + Real.cos θ) ^ 2 := by
    calc 9 * u ^ 2 + 9 * v ^ 2 - 6 * u + 1 = (3 * u - 1) ^ 2 + (3 * v) ^ 2 := by ring
      _ = 16 * (1 + Real.cos θ) ^ 2 * ((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2) := by rw [hu, hv]; ring
      _ = 16 * (1 + Real.cos θ) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [show 9 * u ^ 2 + 9 * v ^ 2 - 18 * u + 5 = 16 * (1 + Real.cos θ) by
    linear_combination hq - 4 * hu, hq]; ring
/-- Every real value in `cardioidMap '' Metric.ball 0 1` strictly exceeds `1 / 3`. -/
theorem one_third_lt_re_cardioidMap_of_im_eq_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (him : (cardioidMap z).im = 0) : (1 / 3 : ℝ) < (cardioidMap z).re := by
  have hz_re : -1 < z.re := by
    linarith [neg_le_of_abs_le (abs_re_le_norm z), mem_ball_zero_iff.mp hz]
  rw [im_cardioidMap_eq] at him
  have him0 : z.im = 0 := by nlinarith
  have hnsq : ‖z‖ ^ 2 = z.re ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply, him0]; ring
  rw [re_cardioidMap_eq, hnsq]; nlinarith [sq_pos_of_pos (by linarith : 0 < 1 + z.re)]
/-- **Non-convexity of the cardioid domain:** `cardioidMap '' Metric.ball 0 1` is not convex. -/
theorem not_convex_image_cardioidMap_ball :
    ¬ Convex ℝ (cardioidMap '' Metric.ball (0 : ℂ) 1) := by
  intro hconv
  set z₁ : ℂ := ((-1 / 2 : ℝ) : ℂ) + ((4 / 5 : ℝ) : ℂ) * I
  set z₂ : ℂ := ((-1 / 2 : ℝ) : ℂ) - ((4 / 5 : ℝ) : ℂ) * I
  have hball : ∀ w : ℂ, normSq w < 1 → w ∈ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
    rwa [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg w) zero_le_one, one_pow, ← normSq_eq_norm_sq]
  obtain ⟨z, hz, hfz⟩ := hconv
    (mem_image_of_mem _ (hball z₁ (by simp [z₁, normSq_apply]; norm_num)))
    (mem_image_of_mem _ (hball z₂ (by simp [z₂, normSq_apply]; norm_num)))
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) • cardioidMap z₁ + (1 / 2 : ℝ) • cardioidMap z₂ = ((11 / 150 : ℝ) : ℂ) by
    apply Complex.ext <;> simp [z₁, z₂, cardioidMap_apply, sq, Complex.real_smul] <;> norm_num]
    at hfz
  have hlt := one_third_lt_re_cardioidMap_of_im_eq_zero hz (by rw [hfz, ofReal_im])
  rw [hfz, ofReal_re] at hlt; norm_num at hlt
/-- **Sharma–Jain–Ravichandran radial real-part minimum on `‖z‖ ≤ r` for `r ≤ 1 / 2`.** -/
theorem re_cardioidMap_ge_of_norm_le {r : ℝ} {z : ℂ} (hr : r ≤ 1 / 2) (hz : ‖z‖ ≤ r) :
    1 - 4 * r / 3 + 2 * r ^ 2 / 3 ≤ (cardioidMap z).re := by
  set ρ : ℝ := ‖z‖
  have hρ0 : 0 ≤ ρ := norm_nonneg z
  have hre_ge : -ρ ≤ z.re := neg_le_of_abs_le (abs_re_le_norm z)
  have hcircle : 1 - 4 * ρ / 3 + 2 * ρ ^ 2 / 3 ≤ (cardioidMap z).re := by
    have hrew : (cardioidMap z).re - (1 - 4 * ρ / 3 + 2 * ρ ^ 2 / 3) =
        (4 / 3 : ℝ) * (z.re + ρ) * (1 + z.re - ρ) := by rw [re_cardioidMap_eq]; dsimp only [ρ]; ring
    nlinarith [mul_nonneg (show 0 ≤ z.re + ρ by linarith) (show 0 ≤ 1 + z.re - ρ by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 2 - ρ - r by linarith)]
/-- **Sharma–Jain–Ravichandran radial real-part minimum on `‖z‖ = r` for `r ≤ 1 / 2`.** -/
theorem re_cardioidMap_ge_of_norm_eq {r : ℝ} {z : ℂ} (hr : r ≤ 1 / 2) (hz : ‖z‖ = r) :
    1 - 4 * r / 3 + 2 * r ^ 2 / 3 ≤ (cardioidMap z).re := re_cardioidMap_ge_of_norm_le hr hz.le
/-- **Sharma–Jain–Ravichandran radial modulus minimum on `‖z‖ ≤ r` for `r ≤ 1 / 2`.** -/
theorem norm_cardioidMap_ge_of_norm_le {r : ℝ} {z : ℂ} (hr : r ≤ 1 / 2) (hz : ‖z‖ ≤ r) :
    1 - 4 * r / 3 + 2 * r ^ 2 / 3 ≤ ‖cardioidMap z‖ :=
  (re_cardioidMap_ge_of_norm_le hr hz).trans (re_le_norm _)
/-- Evaluation `cardioidMap (-r) = 1 - 4 * r / 3 + 2 * r ^ 2 / 3` for `r : ℝ`. -/
theorem cardioidMap_neg_ofReal (r : ℝ) :
    cardioidMap (-(r : ℂ)) = ((1 - 4 * r / 3 + 2 * r ^ 2 / 3 : ℝ) : ℂ) := by
  rw [cardioidMap_apply]; push_cast; ring
/-- Global radial lower bound `(2 / 3) * (1 - r ^ 2) ≤ (cardioidMap z).re` for `‖z‖ ≤ r`. -/
theorem re_cardioidMap_ge_two_thirds_one_sub_sq {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r) :
    (2 / 3 : ℝ) * (1 - r ^ 2) ≤ (cardioidMap z).re := by
  rw [re_cardioidMap_eq]; nlinarith [show ‖z‖ ^ 2 ≤ r ^ 2 by nlinarith [norm_nonneg z],
    sq_nonneg (z.re + 1 / 2)]
/-- The Sharma–Jain–Ravichandran cardioid starlike class $\mathcal{S}^*_c = \mathcal{S}^*(h_c)$. -/
def IsCardioidStarlike (f : ℂ → ℂ) : Prop := IsMaMindaStarlike cardioidMap f
theorem isCardioidStarlike_def (f : ℂ → ℂ) :
    IsCardioidStarlike f ↔ IsMaMindaStarlike cardioidMap f := by rfl
@[simp, grind =] theorem isCardioidStarlike_iff {f : ℂ → ℂ} :
    IsCardioidStarlike f ↔ IsMaMindaStarlike cardioidMap f := by rfl
/-- Right congruence of `IsCardioidStarlike` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsCardioidStarlike.congr_right {f₁ f₂ : ℂ → ℂ} (hf : IsCardioidStarlike f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsCardioidStarlike f₂ :=
  (isCardioidStarlike_iff.mp hf).congr_right heq
/-- The identity map belongs to `IsCardioidStarlike`. -/
theorem isCardioidStarlike_id : IsCardioidStarlike id := isMaMindaStarlike_id cardioidMap_zero
/-- Every function in `IsCardioidStarlike` is starlike of order `0`. -/
theorem IsCardioidStarlike.isStarlikeOfOrder_zero {f : ℂ → ℂ} (hf : IsCardioidStarlike f) :
    IsStarlikeOfOrder 0 f := by
  rw [isStarlikeOfOrder_iff, isNormalizedHolomorphicOn_ball_iff]
  refine ⟨hf.1, hf.2.1, fun z hz ↦ ?_⟩
  obtain ⟨w, hw, hw_eq⟩ := hf.2.2.image_subset ⟨z, hz, rfl⟩
  rw [← hw_eq]; exact re_cardioidMap_pos hw
/-- Non-trivial quadratic witness `z ↦ z + z ^ 2 / 4` in `IsCardioidStarlike`. -/
theorem isCardioidStarlike_add_quarter_sq :
    IsCardioidStarlike (fun z : ℂ ↦ z + (1 / 4 : ℂ) * z ^ 2) := by
  set g : ℂ → ℂ := fun z ↦ z + (1 / 4 : ℂ) * z ^ 2
  have hg_norm : IsNormalizedAnalytic g := by
    rw [isNormalizedAnalytic_iff]
    refine ⟨(differentiable_id.add ((differentiable_pow 2).const_mul (1 / 4))).differentiableOn,
      by simp [g], ?_⟩
    have hd := ((hasDerivAt_id' (0 : ℂ)).fun_add
      ((hasDerivAt_pow 2 (0 : ℂ)).const_mul (1 / 4 : ℂ))).deriv
    simpa [g] using hd
  have hdslope : dslope g 0 = fun z ↦ 1 + (1 / 4 : ℂ) * z := funext fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hg_norm.dslope_zero]; simp
    · rw [hg_norm.dslope_eq_div hz0]; dsimp only [g]; field_simp [hz0]
  have hdslope_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope g 0 z ≠ 0 := fun z hz ↦ by
    rw [hdslope]; exact one_add_mul_ne_zero_of_norm_le_one (by norm_num) hz
  rw [isCardioidStarlike_iff, isMaMindaStarlike_iff]; refine ⟨hg_norm, hdslope_ne, ?_⟩
  refine isSubordinate_of_injOn (Complex.differentiableOn_logDerivNormalized isOpen_ball
    (mem_ball_self one_pos) hg_norm.differentiableOn hdslope_ne) differentiableOn_cardioidMap
    injOn_cardioidMap_ball (by simp) ?_
  rintro _ ⟨z, hz, rfl⟩; refine ball_one_two_thirds_subset_image_cardioidMap ?_
  rw [mem_ball, logDerivNormalized_def, hdslope,
    show deriv (fun w : ℂ ↦ 1 + (1 / 4 : ℂ) * w) z = (1 / 4 : ℂ) by simp, dist_eq_norm,
    add_sub_cancel_left, norm_div, norm_mul]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden_ge : 3 / 4 < ‖(1 : ℂ) + (1 / 4 : ℂ) * z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-(1 / 4 : ℂ) * z)
    have hnz : ‖-(1 / 4 : ℂ) * z‖ < 1 / 4 := by
      rw [norm_mul, norm_neg, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]; linarith
    rw [norm_one, show (1 : ℂ) - -(1 / 4 : ℂ) * z = 1 + (1 / 4 : ℂ) * z by ring] at htri; linarith
  rw [show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num, div_lt_iff₀ (by linarith)]; linarith

end CardioidMap

/-! ### Part 3: Half-disc cardioid convexity (`r = 1 / 2`) and cardioid exterior -/

section CardioidHalfMapAndExterior

/-- Half-disc rescaling $h_c(z / 2) = 1 + \frac{2 z}{3} + \frac{z^2}{6}$ of the cardioid map,
which is convex univalent on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def cardioidHalfMap (z : ℂ) : ℂ := cardioidMap (z / 2)
theorem cardioidHalfMap_def : cardioidHalfMap = fun z ↦ cardioidMap (z / 2) := by rfl
@[grind =] theorem cardioidHalfMap_apply (z : ℂ) : cardioidHalfMap z = cardioidMap (z / 2) := by rfl
@[simp] theorem cardioidHalfMap_zero : cardioidHalfMap 0 = 1 := by simp [cardioidHalfMap_apply]
/-- Expanded polynomial form `cardioidHalfMap z = 1 + 2 * z / 3 + z ^ 2 / 6`. -/
theorem cardioidHalfMap_eq_poly (z : ℂ) : cardioidHalfMap z = 1 + 2 * z / 3 + z ^ 2 / 6 := by
  rw [cardioidHalfMap_apply, cardioidMap_apply]; ring
/-- Complex derivative `HasDerivAt cardioidHalfMap (2 / 3 + z / 3) z` at every `z : ℂ`. -/
theorem hasDerivAt_cardioidHalfMap (z : ℂ) : HasDerivAt cardioidHalfMap (2 / 3 + z / 3) z := by
  rw [cardioidHalfMap_def]
  have hd := (hasDerivAt_cardioidMap (z / 2)).comp z ((hasDerivAt_id' z).div_const (2 : ℂ))
  exact hd.congr_deriv (by ring)
/-- First derivative formula `deriv cardioidHalfMap z = 2 / 3 + z / 3`. -/
theorem deriv_cardioidHalfMap (z : ℂ) : deriv cardioidHalfMap z = 2 / 3 + z / 3 :=
  (hasDerivAt_cardioidHalfMap z).deriv
/-- Second derivative formula `deriv (deriv cardioidHalfMap) z = 1 / 3`. -/
theorem deriv_deriv_cardioidHalfMap (z : ℂ) : deriv (deriv cardioidHalfMap) z = 1 / 3 := by
  rw [show deriv cardioidHalfMap = fun w ↦ (2 / 3 : ℂ) + w / 3 from funext deriv_cardioidHalfMap]
  simp
/-- `cardioidHalfMap` is entire on `ℂ`. -/
theorem differentiable_cardioidHalfMap : Differentiable ℂ cardioidHalfMap :=
  fun z ↦ (hasDerivAt_cardioidHalfMap z).differentiableAt
/-- `cardioidHalfMap` is complex differentiable on every subset of `ℂ`. -/
theorem differentiableOn_cardioidHalfMap {s : Set ℂ} : DifferentiableOn ℂ cardioidHalfMap s :=
  differentiable_cardioidHalfMap.differentiableOn
/-- Univalence of `cardioidHalfMap` on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_cardioidHalfMap_ball : Set.InjOn cardioidHalfMap (Metric.ball 0 1) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hhalf : ∀ w ∈ Metric.ball (0 : ℂ) 1, w / 2 ∈ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_div, norm_ofNat]; linarith [mem_ball_zero_iff.mp hw]
  linear_combination 2 * injOn_cardioidMap_ball (hhalf z₁ hz₁) (hhalf z₂ hz₂) heq
/-- Analytic convexity criterion `0 < Re(1 + z * h''(z) / h'(z))` for `cardioidHalfMap` on `𝔻`. -/
theorem re_one_add_mul_deriv_div_cardioidHalfMap_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (1 + z * deriv (deriv cardioidHalfMap) z / deriv cardioidHalfMap z).re := by
  have h2z_ne : (2 : ℂ) + z ≠ 0 := by
    have hnorm : 2 - ‖z‖ ≤ ‖(2 : ℂ) + z‖ := by
      simpa [sub_neg_eq_add] using norm_sub_norm_le (2 : ℂ) (-z)
    exact norm_pos_iff.mp (by linarith [mem_ball_zero_iff.mp hz])
  have hden : (2 / 3 : ℂ) + z / 3 ≠ 0 := by
    rw [show (2 / 3 : ℂ) + z / 3 = (2 + z) / 3 by ring]; exact div_ne_zero h2z_ne (by norm_num)
  rw [deriv_deriv_cardioidHalfMap, deriv_cardioidHalfMap,
    show 1 + z * (1 / 3 : ℂ) / (2 / 3 + z / 3) = 2 * (1 + z) / (2 + z) by
      field_simp [hden, h2z_ne]; ring]
  exact re_two_mul_one_add_div_two_add_pos hz
/-- **Convexity on the half-disc:** `cardioidHalfMap '' Metric.ball (0 : ℂ) 1` is convex. -/
theorem convex_image_cardioidHalfMap_ball :
    Convex ℝ (cardioidHalfMap '' Metric.ball (0 : ℂ) 1) :=
  convex_image_ball_of_re_one_add_mul_deriv_div_pos differentiableOn_cardioidHalfMap
    injOn_cardioidHalfMap_ball fun _ hz ↦ re_one_add_mul_deriv_div_cardioidHalfMap_pos hz
/-- Strict real-part lower bound `(1 / 2 : ℝ) < (cardioidHalfMap z).re` for `z ∈ ball 0 1`. -/
theorem re_cardioidHalfMap_gt_half {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 / 2 : ℝ) < (cardioidHalfMap z).re := by
  set r : ℝ := ‖z / 2‖
  have hr_lt : r < 1 / 2 := by
    dsimp only [r]; rw [norm_div, norm_ofNat]; linarith [mem_ball_zero_iff.mp hz]
  have hge := re_cardioidMap_ge_of_norm_le (r := r) hr_lt.le le_rfl
  rw [cardioidHalfMap_apply]
  have hdiff : (1 - 4 * r / 3 + 2 * r ^ 2 / 3) - 1 / 2 = (2 / 3 : ℝ) * (1 / 2 - r) * (3 / 2 - r) :=
    by ring
  have hpos : 0 < (2 / 3 : ℝ) * (1 / 2 - r) * (3 / 2 - r) := by nlinarith [norm_nonneg (z / 2)]
  linarith
/-- Half-disc subordination pullback: if `ψ ≺ cardioidMap`, then `z ↦ ψ (z / 2)` is subordinate
to `cardioidHalfMap`. -/
theorem isSubordinate_half_of_isSubordinate_cardioid {ψ : ℂ → ℂ}
    (hψ : IsSubordinate ψ cardioidMap) :
    IsSubordinate (fun z ↦ ψ (z / 2)) cardioidHalfMap := by
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp hψ
  have hhalf : Set.MapsTo (fun z : ℂ ↦ z / 2) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_div, norm_ofNat]; linarith [mem_ball_zero_iff.mp hz]
  refine isSubordinate_iff.mpr ⟨fun z ↦ 2 * ω (z / 2), isSchwarzMap_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (hω.differentiableOn.comp (differentiableOn_id.div_const (2 : ℂ)) hhalf).const_mul 2
  · intro z hz
    rw [mem_ball_zero_iff, norm_mul, norm_ofNat]
    have hle := hω.norm_le_norm (hhalf hz)
    rw [norm_div, norm_ofNat] at hle; linarith [mem_ball_zero_iff.mp hz]
  · simp [hω.map_zero]
  · intro z hz
    have h := heq (hhalf hz)
    simp only [Function.comp_apply, cardioidHalfMap_apply] at h ⊢
    rw [h, mul_div_cancel_left₀ _ (by norm_num)]
/-- No real point with `w.re ≤ 1 / 3` belongs to `cardioidMap '' Metric.ball (0 : ℂ) 1`. -/
theorem not_mem_image_cardioidMap_of_re_le_one_third_of_im_eq_zero {w : ℂ}
    (hre : w.re ≤ 1 / 3) (him : w.im = 0) : w ∉ cardioidMap '' Metric.ball (0 : ℂ) 1 := by
  rintro ⟨z, hz, rfl⟩; linarith [one_third_lt_re_cardioidMap_of_im_eq_zero hz him]
/-- The strict algebraic exterior of the cardioid domain is open in `ℂ`. -/
theorem isOpen_cardioidExterior :
    IsOpen {w : ℂ | 4 * (‖3 * w - 1‖ + 3 * w.re - 1) < ‖3 * w - 1‖ ^ 2} := by
  have hlin : Continuous (fun w : ℂ ↦ 3 * w - 1) :=
    (continuous_const.mul continuous_id).sub continuous_const
  have hlhs : Continuous (fun w : ℂ ↦ 4 * (‖3 * w - 1‖ + 3 * w.re - 1)) :=
    continuous_const.mul ((hlin.norm.add (continuous_const.mul continuous_re)).sub continuous_const)
  exact isOpen_lt hlhs (hlin.norm.pow 2)
/-- The strict algebraic exterior is disjoint from `cardioidMap '' Metric.ball (0 : ℂ) 1`. -/
theorem disjoint_cardioidExterior_image_cardioidMap :
    Disjoint {w : ℂ | 4 * (‖3 * w - 1‖ + 3 * w.re - 1) < ‖3 * w - 1‖ ^ 2}
      (cardioidMap '' Metric.ball (0 : ℂ) 1) :=
  Set.disjoint_left.mpr fun w hw hmem ↦
    lt_asymm hw ((mem_image_cardioidMap_ball_iff w).mp hmem)
/-- Any point in the strict algebraic exterior lies outside `closure (cardioidMap '' ball 0 1)`. -/
theorem not_mem_closure_image_cardioidMap_of_cardioidMargin_neg {w : ℂ}
    (hw : 4 * (‖3 * w - 1‖ + 3 * w.re - 1) < ‖3 * w - 1‖ ^ 2) :
    w ∉ closure (cardioidMap '' Metric.ball (0 : ℂ) 1) := fun hmem ↦ by
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hmem _ isOpen_cardioidExterior hw
  exact Set.disjoint_left.mp disjoint_cardioidExterior_image_cardioidMap hy1 hy2

end CardioidHalfMapAndExterior

end Papers.arxiv_2510_23560
