module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Gerasimov, Dmitry R. Lebedev,
   and Sergey V. Oblezin, "Global $GL_2$ Hecke-Baxter operator", arXiv:2507.09979 (v2),
   https://arxiv.org/abs/2507.09979. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09979.GL2ZDistFourierODE

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Modular

/-!
# Fourier Decay, Green's Identity, and Vanishing of Zero-Leading Invariant Distributions

This module establishes the spectral uniqueness step for Lemma 3.1 (Part 2, `\label{SphVect2}`)
from Section 3 of Anton A. Gerasimov, Dmitry R. Lebedev, and Sergey V. Oblezin,
*Global $\mathrm{GL}_2$ Hecke-Baxter operator* (`arXiv:2507.09979v2`):

- Exponential cusp decay of non-zero Fourier modes `uhpFourierCoeff ν γ₁ γ₂ n y` (`n ≠ 0`) and
  their `y`-derivatives via a maximum-principle convexity barrier on `‖c_n(y)‖²`.
- Uniform exponential convergence of `uhpPairFun ν γ₁ γ₂ x y` and `uhpPairY ν γ₁ γ₂ x y` to
  their zero modes `c_0(y)` and `c'_0(y)`.
- Two-dimensional Green's identity on the truncated modular fundamental domain
  `𝒟_Y = { (x, y) | |x| ≤ 1/2, √(1 - x²) ≤ y ≤ Y }` combining horizontal 1-periodicity and the
  unit-circle normal condition `x v_x + y v_y = 0`.
- Vanishing theorem `nu_eq_zero_of_zero_leading`: if `1 < (γ₁ - γ₂).im` and a finite-order
  `GL₂(ℤ)`-invariant linear functional `ν` on `IsSmoothPrincipalSeries γ₁ γ₂` has zero leading
  Eisenstein term `A = 0` (`c_0(y) = B y^{1 - s_E}`), then `ν F = 0` for all
  `F ∈ IsSmoothPrincipalSeries γ₁ γ₂`.

All declarations are verified under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open Matrix Filter Real Complex MeasureTheory
open scoped Topology ModularGroup

/-! ### 1. Convexity barrier decay and Fourier remainder bounds -/

private lemma exp_decay_of_ode {c c' c'' : ℝ → ℂ} {μ Y₀ C' : ℝ} {M : ℕ}
    (hμ : 0 < μ) (hY₀ : 1 ≤ Y₀)
    (hc' : ∀ {t : ℝ}, 1 ≤ t → HasDerivAt c (c' t) t)
    (hc'' : ∀ {t : ℝ}, 1 ≤ t → HasDerivAt c' (c'' t) t)
    (hbd : ∀ {t : ℝ}, 1 ≤ t → ‖c t‖ ≤ C' * t ^ M)
    (hode : ∀ {t : ℝ}, Y₀ ≤ t → ∃ α : ℂ, c'' t = α * c t ∧ μ ^ 2 ≤ α.re) :
    ∀ {y : ℝ}, Y₀ ≤ y → ‖c y‖ ≤ ‖c Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀)) := by
  have hC'0 : 0 ≤ C' := by
    have h1 := hbd (le_rfl : (1 : ℝ) ≤ 1)
    simp only [one_pow, mul_one] at h1
    exact (norm_nonneg (c 1)).trans h1
  let E : ℝ → ℝ := fun t ↦ (c t).re ^ 2 + (c t).im ^ 2
  let E' : ℝ → ℝ := fun t ↦ 2 * ((c t).re * (c' t).re + (c t).im * (c' t).im)
  let E'' : ℝ → ℝ := fun t ↦
    2 * ((c' t).re ^ 2 + (c' t).im ^ 2 + (c t).re * (c'' t).re + (c t).im * (c'' t).im)
  have hE_eq : ∀ t : ℝ, E t = ‖c t‖ ^ 2 := fun t ↦ by
    have hns : (c t).re ^ 2 + (c t).im ^ 2 = Complex.normSq (c t) := by
      rw [Complex.normSq_apply]; ring
    dsimp [E]; rw [hns, Complex.normSq_eq_norm_sq]
  have hE_deriv : ∀ {t : ℝ}, 1 ≤ t → HasDerivAt E (E' t) t := fun {t} ht ↦ by
    have hre : HasDerivAt (fun x : ℝ ↦ (c x).re) (c' t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hc' ht)
    have him : HasDerivAt (fun x : ℝ ↦ (c x).im) (c' t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hc' ht)
    refine ((hre.pow 2).add (him.pow 2)).congr_deriv ?_
    dsimp [E']; ring
  have hE'_deriv : ∀ {t : ℝ}, 1 ≤ t → HasDerivAt E' (E'' t) t := fun {t} ht ↦ by
    have hre : HasDerivAt (fun x : ℝ ↦ (c x).re) (c' t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hc' ht)
    have him : HasDerivAt (fun x : ℝ ↦ (c x).im) (c' t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hc' ht)
    have hre' : HasDerivAt (fun x : ℝ ↦ (c' x).re) (c'' t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hc'' ht)
    have him' : HasDerivAt (fun x : ℝ ↦ (c' x).im) (c'' t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hc'' ht)
    refine (((hre.mul hre').add (him.mul him')).const_mul 2).congr_deriv ?_
    dsimp [E'']; ring
  have hE_ineq : ∀ {t : ℝ}, Y₀ ≤ t → μ ^ 2 * E t ≤ E'' t := fun {t} ht ↦ by
    obtain ⟨α, hα, hα_re⟩ := hode ht
    have hre_id : (c t).re * (c'' t).re + (c t).im * (c'' t).im = α.re * E t := by
      rw [hα]; simp only [E, Complex.mul_re, Complex.mul_im]; ring
    have hE0 : 0 ≤ E t := by dsimp [E]; positivity
    have hc'0 : 0 ≤ (c' t).re ^ 2 + (c' t).im ^ 2 := by positivity
    have hE''_eq : E'' t = 2 * ((c' t).re ^ 2 + (c' t).im ^ 2) + 2 * (α.re * E t) := by
      dsimp [E'']; rw [← hre_id]; ring
    rw [hE''_eq]
    nlinarith [mul_le_mul_of_nonneg_right hα_re hE0, sq_nonneg μ]
  have hbar : ∀ {ε y : ℝ}, 0 < ε → Y₀ ≤ y →
      E y ≤ E Y₀ * Real.exp (-μ * (y - Y₀)) + ε * Real.exp (μ * (y - Y₀)) := by
    intro ε y hε hy
    let g : ℝ → ℝ := fun t ↦
      E t - E Y₀ * Real.exp (-μ * (t - Y₀)) - ε * Real.exp (μ * (t - Y₀))
    let g' : ℝ → ℝ := fun t ↦
      E' t + μ * E Y₀ * Real.exp (-μ * (t - Y₀)) - ε * μ * Real.exp (μ * (t - Y₀))
    let g'' : ℝ → ℝ := fun t ↦
      E'' t - μ ^ 2 * E Y₀ * Real.exp (-μ * (t - Y₀)) - ε * μ ^ 2 * Real.exp (μ * (t - Y₀))
    have hexp1 : ∀ t : ℝ, HasDerivAt (fun x ↦ Real.exp (-μ * (x - Y₀)))
        (-μ * Real.exp (-μ * (t - Y₀))) t := fun t ↦ by
      simpa [mul_comm] using (((hasDerivAt_id t).sub_const Y₀).const_mul (-μ)).exp
    have hexp2 : ∀ t : ℝ, HasDerivAt (fun x ↦ Real.exp (μ * (x - Y₀)))
        (μ * Real.exp (μ * (t - Y₀))) t := fun t ↦ by
      simpa [mul_comm] using (((hasDerivAt_id t).sub_const Y₀).const_mul μ).exp
    have hg_deriv : ∀ {t : ℝ}, 1 ≤ t → HasDerivAt g (g' t) t := fun {t} ht ↦ by
      refine (((hE_deriv ht).sub ((hexp1 t).const_mul (E Y₀))).sub
        ((hexp2 t).const_mul ε)).congr_deriv ?_
      dsimp [g']; ring
    have hg'_deriv : ∀ {t : ℝ}, 1 ≤ t → HasDerivAt g' (g'' t) t := fun {t} ht ↦ by
      refine (((hE'_deriv ht).add ((hexp1 t).const_mul (μ * E Y₀))).sub
        ((hexp2 t).const_mul (ε * μ))).congr_deriv ?_
      dsimp [g'']; ring
    have htend : Tendsto (fun T : ℝ ↦
        C' ^ 2 * Real.exp (μ * Y₀) * (T ^ (2 * M) * Real.exp (-μ * T))) atTop (nhds 0) := by
      have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * M)).comp
        (tendsto_id.const_mul_atTop hμ)
      have heq : (fun T : ℝ ↦ C' ^ 2 * Real.exp (μ * Y₀) * (T ^ (2 * M) * Real.exp (-μ * T))) =
          fun T : ℝ ↦ (C' ^ 2 * Real.exp (μ * Y₀) * μ⁻¹ ^ (2 * M)) *
            ((μ * T) ^ (2 * M) * Real.exp (-(μ * T))) := by
        ext T
        have hT : T ^ (2 * M) = μ⁻¹ ^ (2 * M) * (μ * T) ^ (2 * M) := by
          rw [← mul_pow, inv_mul_cancel_left₀ hμ.ne']
        rw [hT]; ring_nf
      rw [heq]
      simpa using (tendsto_const_nhds (x := C' ^ 2 * Real.exp (μ * Y₀) * μ⁻¹ ^ (2 * M))).mul hbase
    obtain ⟨T, hT_lt, hT_gt⟩ := ((htend.eventually (gt_mem_nhds hε)).and
      (eventually_gt_atTop (max y Y₀))).exists
    have hyT : y < T := lt_of_le_of_lt (le_max_left _ _) hT_gt
    have hY₀T : Y₀ < T := lt_of_le_of_lt (le_max_right _ _) hT_gt
    have hT1 : 1 ≤ T := by linarith
    have hgY₀ : g Y₀ < 0 := by dsimp [g]; simp; linarith
    have hgT : g T ≤ 0 := by
      have hT0 : 0 ≤ T := by linarith
      have hCT : 0 ≤ C' * T ^ M := mul_nonneg hC'0 (pow_nonneg hT0 M)
      have hE_le : E T ≤ C' ^ 2 * T ^ (2 * M) := by
        rw [hE_eq T]
        calc ‖c T‖ ^ 2 ≤ (C' * T ^ M) ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg (c T)]) (hbd hT1)
          _ = C' ^ 2 * T ^ (2 * M) := by rw [mul_pow, ← pow_mul, mul_comm M 2]
      have hC_lt : C' ^ 2 * T ^ (2 * M) < ε * Real.exp (μ * (T - Y₀)) := by
        have hpos : 0 < Real.exp (μ * (T - Y₀)) := Real.exp_pos _
        have hmul := mul_lt_mul_of_pos_right hT_lt hpos
        have hexp_eq : Real.exp (μ * Y₀) * Real.exp (-μ * T) * Real.exp (μ * (T - Y₀)) = 1 := by
          rw [← Real.exp_add, ← Real.exp_add]
          convert Real.exp_zero using 2; ring
        calc C' ^ 2 * T ^ (2 * M)
            = C' ^ 2 * T ^ (2 * M) * 1 := (mul_one _).symm
          _ = C' ^ 2 * T ^ (2 * M) *
                (Real.exp (μ * Y₀) * Real.exp (-μ * T) * Real.exp (μ * (T - Y₀))) := by
              rw [hexp_eq]
          _ = (C' ^ 2 * Real.exp (μ * Y₀) * (T ^ (2 * M) * Real.exp (-μ * T))) *
                Real.exp (μ * (T - Y₀)) := by ring
          _ < ε * Real.exp (μ * (T - Y₀)) := hmul
      have hEY₀_nn : 0 ≤ E Y₀ * Real.exp (-μ * (T - Y₀)) := by dsimp [E]; positivity
      dsimp [g]; linarith
    by_contra hnot
    have hgy : 0 < g y := by dsimp [g]; linarith
    have hg_cont : ContinuousOn g (Set.Icc Y₀ T) := fun t ht ↦
      (hg_deriv (hY₀.trans ht.1)).continuousAt.continuousWithinAt
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨y, hy, hyT.le⟩ hg_cont
    have hgt₀ : 0 < g t₀ := lt_of_lt_of_le hgy (ht₀_max ⟨hy, hyT.le⟩)
    have ht₀_ne_Y₀ : t₀ ≠ Y₀ := fun h ↦ by rw [h] at hgt₀; linarith
    have ht₀_ne_T : t₀ ≠ T := fun h ↦ by rw [h] at hgt₀; linarith
    have ht₀_Ioo : t₀ ∈ Set.Ioo Y₀ T :=
      ⟨lt_of_le_of_ne ht₀_mem.1 ht₀_ne_Y₀.symm, lt_of_le_of_ne ht₀_mem.2 ht₀_ne_T⟩
    have ht₀_1 : 1 ≤ t₀ := hY₀.trans ht₀_Ioo.1.le
    have hloc : IsLocalMax g t₀ :=
      ht₀_max.isLocalMax (mem_nhds_iff.mpr ⟨Set.Ioo Y₀ T, Set.Ioo_subset_Icc_self, isOpen_Ioo,
        ht₀_Ioo⟩)
    have hg'0 : g' t₀ = 0 := hloc.hasDerivAt_eq_zero (hg_deriv ht₀_1)
    have hg''_pos : 0 < g'' t₀ := by
      have h2 := hE_ineq ht₀_Ioo.1.le
      have hmu2 : 0 < μ ^ 2 := sq_pos_of_pos hμ
      nlinarith [show g t₀ =
          E t₀ - E Y₀ * Real.exp (-μ * (t₀ - Y₀)) - ε * Real.exp (μ * (t₀ - Y₀)) from rfl,
        show g'' t₀ =
          E'' t₀ - μ ^ 2 * E Y₀ * Real.exp (-μ * (t₀ - Y₀)) -
            ε * μ ^ 2 * Real.exp (μ * (t₀ - Y₀)) from rfl]
    have hsl : ∀ᶠ x in 𝓝 t₀, x ≠ t₀ → 0 < slope g' t₀ x := by
      have h0 : ∀ᶠ x in 𝓝[≠] t₀, 0 < slope g' t₀ x :=
        (hasDerivAt_iff_tendsto_slope.mp (hg'_deriv ht₀_1)).eventually (Ioi_mem_nhds hg''_pos)
      rwa [eventually_nhdsWithin_iff] at h0
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp hsl
    let t₁ : ℝ := min (t₀ + δ / 2) ((t₀ + T) / 2)
    have ht₀_lt_t₁ : t₀ < t₁ := lt_min (by linarith) (by linarith [ht₀_Ioo.2])
    have ht₁_lt_T : t₁ < T := (min_le_right _ _).trans_lt (by linarith [ht₀_Ioo.2])
    have hg'_pos : ∀ x ∈ Set.Ioo t₀ t₁, 0 < g' x := fun x hx ↦ by
      have hdist : dist x t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
        have hx_le : x < t₀ + δ / 2 := hx.2.trans_le (min_le_left _ _)
        linarith
      have hsx := hδ_spec hdist hx.1.ne'
      rw [slope_def_field, hg'0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hx.1)] at hsx
      exact hsx
    have hg_cont1 : ContinuousOn g (Set.Icc t₀ t₁) :=
      hg_cont.mono fun x hx ↦ ⟨ht₀_Ioo.1.le.trans hx.1, hx.2.trans ht₁_lt_T.le⟩
    have hg_diff1 : ∀ x ∈ Set.Ioo t₀ t₁, HasDerivAt g (g' x) x := fun x hx ↦
      hg_deriv (ht₀_1.trans hx.1.le)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g' ht₀_lt_t₁ hg_cont1 hg_diff1
    have hgt₁ : g t₀ < g t₁ := by
      have h0 : 0 < (g t₁ - g t₀) / (t₁ - t₀) := by rw [← hξ_eq]; exact hg'_pos ξ hξ_mem
      have hd : 0 < t₁ - t₀ := sub_pos.mpr ht₀_lt_t₁
      nlinarith [(div_pos_iff_of_pos_right hd).mp h0]
    have ht₁_Icc : t₁ ∈ Set.Icc Y₀ T := ⟨ht₀_Ioo.1.le.trans ht₀_lt_t₁.le, ht₁_lt_T.le⟩
    exact absurd hgt₁ (not_lt_of_ge (ht₀_max ht₁_Icc))
  intro y hy
  have hE_le : E y ≤ E Y₀ * Real.exp (-μ * (y - Y₀)) := by
    by_contra hgt
    have hpos : 0 < E y - E Y₀ * Real.exp (-μ * (y - Y₀)) := by linarith
    let ε : ℝ := (E y - E Y₀ * Real.exp (-μ * (y - Y₀))) / (2 * Real.exp (μ * (y - Y₀)))
    have hε : 0 < ε := by positivity
    have hb := hbar hε hy
    have hmul : ε * Real.exp (μ * (y - Y₀)) =
        (E y - E Y₀ * Real.exp (-μ * (y - Y₀))) / 2 := by
      dsimp [ε]; field_simp [(Real.exp_pos _).ne']
    linarith
  rw [hE_eq y, hE_eq Y₀] at hE_le
  have hsqrt := Real.sqrt_le_sqrt hE_le
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    at hsqrt
  have hexp_sq : Real.sqrt (Real.exp (-μ * (y - Y₀))) = Real.exp (-(μ / 2) * (y - Y₀)) := by
    rw [show -μ * (y - Y₀) = (-(μ / 2) * (y - Y₀)) + (-(μ / 2) * (y - Y₀)) by ring,
      Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]
  rwa [hexp_sq] at hsqrt

private lemma deriv_exp_decay_of_ode {c c' c'' : ℝ → ℂ} {μ Y₀ C' : ℝ} {M : ℕ}
    (hμ : 0 < μ) (hY₀ : 1 ≤ Y₀)
    (hc' : ∀ {t : ℝ}, 1 ≤ t → HasDerivAt c (c' t) t)
    (hc'' : ∀ {t : ℝ}, 1 ≤ t → HasDerivAt c' (c'' t) t)
    (hc''_cont : ContinuousOn c'' (Set.Ici Y₀))
    (hbd : ∀ {t : ℝ}, 1 ≤ t → ‖c t‖ ≤ C' * t ^ M)
    (hode : ∀ {t : ℝ}, Y₀ ≤ t → ∃ α : ℂ, c'' t = α * c t ∧ μ ^ 2 ≤ α.re)
    {K : ℝ} (hK : 0 ≤ K) (hode_ub : ∀ {t : ℝ}, Y₀ ≤ t → ‖c'' t‖ ≤ K * ‖c t‖) :
    ∀ {y : ℝ}, Y₀ ≤ y →
      ‖c' y‖ ≤ (2 + K) * ‖c Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀)) := by
  intro y hy
  have hc_dec : ∀ {t : ℝ}, Y₀ ≤ t → ‖c t‖ ≤ ‖c Y₀‖ * Real.exp (-(μ / 2) * (t - Y₀)) :=
    exp_decay_of_ode hμ hY₀ hc' hc'' hbd hode
  have hc_y : ‖c y‖ ≤ ‖c Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀)) := hc_dec hy
  have hcy1 : ‖c (y + 1)‖ ≤ ‖c Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀)) := by
    refine (hc_dec (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
  have hc''_bd : ∀ t ∈ Set.Icc y (y + 1),
      ‖c'' t‖ ≤ K * ‖c Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀)) := fun t ht ↦ by
    have hct := hc_dec (hy.trans ht.1)
    have hexp_le : Real.exp (-(μ / 2) * (t - Y₀)) ≤ Real.exp (-(μ / 2) * (y - Y₀)) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.1])
    calc ‖c'' t‖ ≤ K * ‖c t‖ := hode_ub (hy.trans ht.1)
      _ ≤ K * (‖c Y₀‖ * Real.exp (-(μ / 2) * (t - Y₀))) := mul_le_mul_of_nonneg_left hct hK
      _ ≤ K * (‖c Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)) hK
      _ = K * ‖c Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀)) := by ring
  have hdiff_u : ∀ u ∈ Set.Icc y (y + 1),
      ‖c' u - c' y‖ ≤ K * ‖c Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀)) := fun u hu ↦ by
    have hsub : Set.uIcc y u ⊆ Set.Icc y (y + 1) := by
      rw [Set.uIcc_of_le hu.1]; exact Set.Icc_subset_Icc_right hu.2
    have hsub_ci : Set.uIcc y u ⊆ Set.Ici Y₀ := fun t ht ↦ hy.trans (hsub ht).1
    have hint : IntervalIntegrable c'' volume y u :=
      (hc''_cont.mono hsub_ci).intervalIntegrable
    have hftc : ∫ t in y..u, c'' t = c' u - c' y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hc'' (hY₀.trans (hsub_ci ht))) hint
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := u) (f := c'')
      (C := K * ‖c Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀))) fun t ht ↦
        hc''_bd t (hsub (Set.uIoc_subset_uIcc ht))
    rw [hftc, abs_of_nonneg (sub_nonneg.mpr hu.1)] at hnorm
    have hmul : K * ‖c Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀)) * (u - y) ≤
        K * ‖c Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀)) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [hu.2]) (by positivity)
    linarith
  have hc'_cont : ContinuousOn c' (Set.uIcc y (y + 1)) := fun t ht ↦ by
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact (hc'' (hY₀.trans (hy.trans ht.1))).continuousAt.continuousWithinAt
  have hc'_int : IntervalIntegrable c' volume y (y + 1) := hc'_cont.intervalIntegrable
  have hftc_c : ∫ u in y..(y + 1), c' u = c (y + 1) - c y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact hc' (hY₀.trans (hy.trans ht.1))) hc'_int
  have hconst_int : ∫ _ in y..(y + 1), c' y = c' y := by
    simp [intervalIntegral.integral_const]
  have hrep : c' y = c (y + 1) - c y - ∫ u in y..(y + 1), (c' u - c' y) := by
    rw [intervalIntegral.integral_sub hc'_int intervalIntegrable_const, hftc_c, hconst_int]
    abel
  have hrem : ‖∫ u in y..(y + 1), (c' u - c' y)‖ ≤
      K * ‖c Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀)) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := y + 1)
      (f := fun u ↦ c' u - c' y)
      (C := K * ‖c Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀))) fun u hu ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hu
        exact hdiff_u u (Set.Ioc_subset_Icc_self hu)
    simpa [abs_of_pos (zero_lt_one' ℝ)] using hnorm
  calc ‖c' y‖ = ‖(c (y + 1) - c y) - ∫ u in y..(y + 1), (c' u - c' y)‖ := by
        conv_lhs => rw [hrep]
    _ ≤ ‖c (y + 1) - c y‖ + ‖∫ u in y..(y + 1), (c' u - c' y)‖ := norm_sub_le _ _
    _ ≤ (‖c (y + 1)‖ + ‖c y‖) + K * ‖c Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀)) :=
        add_le_add (norm_sub_le _ _) hrem
    _ ≤ (‖c Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀)) +
          ‖c Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀))) +
          K * ‖c Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀)) := by linarith
    _ = (2 + K) * ‖c Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀)) := by ring

private lemma summable_nat_sq_mul_exp_neg {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Summable (fun n : ℤ ↦ (A * (n.natAbs : ℝ) ^ 2 + B) * Real.exp (-(n.natAbs : ℝ))) := by
  have hr : Real.exp (-1 / 2 : ℝ) < 1 := by
    rw [Real.exp_lt_one_iff]; norm_num
  have hgeom : Summable (fun k : ℕ ↦ (8 * A + B) * Real.exp (-1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left (8 * A + B)
  have hnat : Summable (fun k : ℕ ↦ (A * (k : ℝ) ^ 2 + B) * Real.exp (-(k : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hgeom
    have hk_le : (k : ℝ) ^ 2 ≤ 8 * Real.exp ((k : ℝ) / 2) := by
      have hfac := Real.pow_div_factorial_le_exp (x := (k : ℝ) / 2) (by positivity) 2
      have heq : ((k : ℝ) / 2) ^ 2 / ((2 : ℕ).factorial : ℝ) = (k : ℝ) ^ 2 / 8 := by
        simp [Nat.factorial]; ring
      rw [heq] at hfac
      linarith
    have hexp_split : Real.exp (-(k : ℝ)) =
        Real.exp (-((k : ℝ) / 2)) * Real.exp (-((k : ℝ) / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_inv : Real.exp ((k : ℝ) / 2) * Real.exp (-((k : ℝ) / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have h1 : (k : ℝ) ^ 2 * Real.exp (-(k : ℝ)) ≤ 8 * Real.exp (-((k : ℝ) / 2)) := by
      calc (k : ℝ) ^ 2 * Real.exp (-(k : ℝ))
          = ((k : ℝ) ^ 2 * Real.exp (-((k : ℝ) / 2))) * Real.exp (-((k : ℝ) / 2)) := by
            rw [hexp_split]; ring
        _ ≤ (8 * Real.exp ((k : ℝ) / 2) * Real.exp (-((k : ℝ) / 2))) *
              Real.exp (-((k : ℝ) / 2)) := by
            gcongr
        _ = 8 * (Real.exp ((k : ℝ) / 2) * Real.exp (-((k : ℝ) / 2))) *
              Real.exp (-((k : ℝ) / 2)) := by ring
        _ = 8 * Real.exp (-((k : ℝ) / 2)) := by rw [hexp_inv, mul_one]
    have h2 : Real.exp (-(k : ℝ)) ≤ Real.exp (-((k : ℝ) / 2)) :=
      Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hexp_pow : Real.exp (-((k : ℝ) / 2)) = Real.exp (-1 / 2 : ℝ) ^ k := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [← hexp_pow]
    calc (A * (k : ℝ) ^ 2 + B) * Real.exp (-(k : ℝ))
        = A * ((k : ℝ) ^ 2 * Real.exp (-(k : ℝ))) + B * Real.exp (-(k : ℝ)) := by ring
      _ ≤ A * (8 * Real.exp (-((k : ℝ) / 2))) + B * Real.exp (-((k : ℝ) / 2)) := by gcongr
      _ = (8 * A + B) * Real.exp (-((k : ℝ) / 2)) := by ring
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨hnat.congr fun k ↦ ?_, hnat.congr fun k ↦ ?_⟩
  · simp
  · simp

private lemma fourier_remainder_bound {g : ℝ → ℂ} {d : ℤ → ℂ} {B : ℤ → ℝ} {r : ℝ}
    (hg_cont : Continuous g) (hg_per : ∀ x : ℝ, g (x + 1) = g x)
    (hcoeff : ∀ n : ℤ, fourierCoeffOn zero_lt_one g n = d n) (hB_sum : Summable B)
    (hd_bd : ∀ n : ℤ, n ≠ 0 → ‖d n‖ ≤ B n * r) :
    ∀ x : ℝ, ‖g x - d 0‖ ≤ (∑' n : ℤ, if n = 0 then 0 else B n) * r := by
  have : Fact (0 < (1 - 0 : ℝ)) := ⟨by norm_num⟩
  have hd_norm_sum : Summable (fun n : ℤ ↦ ‖d n‖) := by
    let B₀ : ℤ → ℝ := fun n ↦ if n = 0 then ‖d 0‖ else B n * r
    have hB₀ : Summable B₀ := by
      have h1 : Summable (fun n : ℤ ↦ B n * r) := hB_sum.mul_right r
      have hdiff : Summable (fun n : ℤ ↦ (Pi.single 0 (‖d 0‖ - B 0 * r) : ℤ → ℝ) n) :=
        summable_of_ne_finset_zero (s := {0}) fun n hn ↦
          Pi.single_eq_of_ne (Finset.notMem_singleton.mp hn) _
      refine (h1.add hdiff).congr fun n ↦ ?_
      by_cases hn : n = 0 <;> simp [B₀, hn]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hB₀
    by_cases hn : n = 0
    · subst hn; simp [B₀]
    · simp only [B₀, hn, ↓reduceIte]; exact hd_bd n hn
  let S : AddCircle (1 - 0 : ℝ) → ℂ := fun z ↦ ∑' n : ℤ, fourier n z • d n
  have hS_cont : Continuous S := by
    refine continuous_tsum (fun n ↦ (fourier n).continuous.smul continuous_const) hd_norm_sum
      fun n z ↦ ?_
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
  have hS_coeff : ∀ n : ℤ, fourierCoeffOn zero_lt_one
      (fun x : ℝ ↦ S (x : AddCircle (1 - 0 : ℝ))) n = d n := fun n ↦ by
    have h1 := TauCeti.fourierCoeff_eq_fourierCoeffOn (T := 1 - 0) 0 S n
    simp only [sub_zero, zero_add] at h1
    rw [← h1, fourierCoeff_tsum_fourier_smul hd_norm_sum]
  have hS_eq_Icc : Set.EqOn g (fun x : ℝ ↦ S (x : AddCircle (1 - 0 : ℝ))) (Set.Icc 0 1) := by
    refine TauCeti.eqOn_Icc_of_fourierCoeffOn_eq zero_lt_one hg_cont.continuousOn
      (hS_cont.comp (AddCircle.continuous_mk' _)).continuousOn fun n ↦ ?_
    rw [hcoeff n, hS_coeff n]
  have hS_rem : ∀ z : AddCircle (1 - 0 : ℝ),
      ‖S z - d 0‖ ≤ (∑' n : ℤ, if n = 0 then 0 else B n) * r := fun z ↦ by
    have hsum_term : Summable (fun n : ℤ ↦ fourier n z • d n) := by
      refine Summable.of_norm_bounded hd_norm_sum fun n ↦ ?_
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    have h0_sum : Summable (Pi.single 0 (d 0) : ℤ → ℂ) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦
        Pi.single_eq_of_ne (Finset.notMem_singleton.mp hn) _
    have hsplit : S z - d 0 = ∑' n : ℤ, if n = 0 then (0 : ℂ) else fourier n z • d n := by
      have heq_f : (fun n : ℤ ↦ if n = 0 then (0 : ℂ) else fourier n z • d n) =
          fun n ↦ fourier n z • d n - (Pi.single 0 (d 0) : ℤ → ℂ) n := by
        ext n; by_cases hn : n = 0 <;> simp [hn]
      rw [heq_f, hsum_term.tsum_sub h0_sum, tsum_pi_single]
    have hB_nz : Summable (fun n : ℤ ↦ if n = 0 then (0 : ℝ) else B n) := by
      have h0_sum_r : Summable (Pi.single 0 (-B 0) : ℤ → ℝ) :=
        summable_of_ne_finset_zero (s := {0}) fun n hn ↦
          Pi.single_eq_of_ne (Finset.notMem_singleton.mp hn) _
      refine (hB_sum.add h0_sum_r).congr fun n ↦ ?_
      by_cases hn : n = 0 <;> simp [hn]
    have hnorm_sum : Summable (fun n : ℤ ↦
        ‖if n = 0 then (0 : ℂ) else fourier n z • d n‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hB_nz.mul_right r)
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte, norm_smul, fourier_apply, Circle.norm_coe, one_mul]
        exact hd_bd n hn
    calc ‖S z - d 0‖
        = ‖∑' n : ℤ, if n = 0 then (0 : ℂ) else fourier n z • d n‖ := by rw [hsplit]
      _ ≤ ∑' n : ℤ, ‖if n = 0 then (0 : ℂ) else fourier n z • d n‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℤ, (if n = 0 then (0 : ℝ) else B n) * r := by
          refine hnorm_sum.tsum_le_tsum (fun n ↦ ?_) (hB_nz.mul_right r)
          by_cases hn : n = 0
          · simp [hn]
          · simp only [hn, ↓reduceIte, norm_smul, fourier_apply, Circle.norm_coe, one_mul]
            exact hd_bd n hn
      _ = (∑' n : ℤ, if n = 0 then (0 : ℝ) else B n) * r := tsum_mul_right
  have hg_per_z : ∀ (m : ℤ) (x : ℝ), g (x + (m : ℝ)) = g x := by
    have hper : Function.Periodic g 1 := hg_per
    intro m x
    simpa [zsmul_eq_mul] using hper.zsmul m x
  intro x
  let m : ℤ := Int.floor x
  let x' : ℝ := x - (m : ℝ)
  have hx'_mem : x' ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le x),
    by linarith [Int.lt_floor_add_one x]⟩
  have hgx : g x = g x' := by
    have := hg_per_z m x'
    rwa [show x' + (m : ℝ) = x by dsimp [x']; ring] at this
  rw [hgx, hS_eq_Icc hx'_mem]
  exact hS_rem _

/-! ### 2. Uniform cusp bounds for `uhpPairFun` and `uhpPairY` -/

private lemma uhpPairY_add_one {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν)
    (hν_inv : ∀ {F : GL (Fin 2) ℝ → ℂ}, IsSmoothPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
      ν (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = ν F)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    uhpPairY ν γ₁ γ₂ (x + 1) y = uhpPairY ν γ₁ γ₂ x y := by
  have h1 := uhpPair_hasDerivAt_y hν_add hν_smul hν_bd (x + 1) hy
  have h2 := uhpPair_hasDerivAt_y hν_add hν_smul hν_bd x hy
  have hev : (fun t : ℝ ↦ uhpPairFun ν γ₁ γ₂ (x + 1) t) =ᶠ[𝓝 y]
      fun t : ℝ ↦ uhpPairFun ν γ₁ γ₂ x t := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact uhpPairFun_add_one hν_inv x ht
  exact (h1.congr_of_eventuallyEq hev.symm).unique h2

private lemma continuous_slice_y {v : ℝ → ℝ → ℂ}
    (hv : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) ((Set.univ : Set ℝ) ×ˢ Set.Ioi 0))
    {y : ℝ} (hy : 0 < y) : Continuous (fun x : ℝ ↦ v x y) :=
  hv.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, hy⟩

private lemma uhpPair_mode_decay {γ₁ γ₂ : ℂ} {k : ℕ} {C C' Y₀ : ℝ} {M : ℕ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν)
    (hν_inv : ∀ {F : GL (Fin 2) ℝ → ℂ}, IsSmoothPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
      ν (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = ν F)
    (hY₀ : 1 ≤ Y₀)
    (hY₀_sq : ‖(sEisenstein γ₁ γ₂ * (1 - sEisenstein γ₁ γ₂)).re‖ + 1 ≤ Y₀ ^ 2)
    (hc_bd : ∀ (n : ℤ) {t : ℝ}, 1 ≤ t → ‖uhpFourierCoeff ν γ₁ γ₂ n t‖ ≤ C' * t ^ M)
    {n : ℤ} (hn : n ≠ 0) {y : ℝ} (hy : Y₀ + 1 ≤ y) :
    let lam : ℂ := sEisenstein γ₁ γ₂ * (1 - sEisenstein γ₁ γ₂)
    ‖uhpFourierCoeff ν γ₁ γ₂ n y‖ ≤
        ((C' * Y₀ ^ M) * Real.exp (-(n.natAbs : ℝ))) * Real.exp (-(y - Y₀)) ∧
      ‖uhpFourierCoeffY ν γ₁ γ₂ n y‖ ≤
        (((2 + (4 * Real.pi ^ 2 * (n.natAbs : ℝ) ^ 2 + ‖lam‖)) * (C' * Y₀ ^ M)) *
          Real.exp (-(n.natAbs : ℝ))) * Real.exp (-(y - Y₀)) := by
  intro lam
  let μ : ℝ := 4 * (n.natAbs : ℝ)
  have hn_pos : (1 : ℝ) ≤ (n.natAbs : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn)
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have h_n_sq_eq : (n : ℝ) ^ 2 = (n.natAbs : ℝ) ^ 2 := by
    have hn_abs : (n.natAbs : ℝ) = |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact congrArg Int.cast (Int.natCast_natAbs n)
    rw [hn_abs, sq_abs]
  have hode : ∀ {t : ℝ}, Y₀ ≤ t →
      ∃ α : ℂ, uhpFourierCoeffYY ν γ₁ γ₂ n t = α * uhpFourierCoeff ν γ₁ γ₂ n t ∧ μ ^ 2 ≤ α.re :=
    fun {t} ht ↦ by
    have ht1 : 1 ≤ t := hY₀.trans ht
    have ht_pos : 0 < t := by linarith
    refine ⟨((2 * Real.pi * (n : ℂ)) ^ 2) - lam / (t : ℂ) ^ 2,
      uhpFourierCoeffYY_eq hν_add hν_smul hν_bd hν_inv n ht_pos, ?_⟩
    have hre : (((2 * Real.pi * (n : ℂ)) ^ 2) - lam / (t : ℂ) ^ 2).re =
        (2 * Real.pi * (n : ℝ)) ^ 2 - lam.re / t ^ 2 := by
      have hsq : ((t : ℂ) ^ 2) = ((t ^ 2 : ℝ) : ℂ) := by push_cast; ring
      have h1 : (2 * (Real.pi : ℂ) * (n : ℂ)) ^ 2 =
          (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [Complex.sub_re, hsq, Complex.div_ofReal_re, h1, Complex.ofReal_re]
    have hdiv : lam.re / t ^ 2 ≤ 1 := by
      have htsq : Y₀ ^ 2 ≤ t ^ 2 := by nlinarith
      have h1 : lam.re ≤ ‖lam.re‖ := Real.le_norm_self _
      rw [div_le_one (by positivity)]
      linarith
    have hpi2 : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hna_sq : 1 ≤ (n.natAbs : ℝ) ^ 2 := by nlinarith
    have h1 : 36 * (n.natAbs : ℝ) ^ 2 ≤ 4 * Real.pi ^ 2 * (n.natAbs : ℝ) ^ 2 := by nlinarith
    have hmu_sq : μ ^ 2 = 16 * (n.natAbs : ℝ) ^ 2 := by dsimp [μ]; ring
    have h2pin : (2 * Real.pi * (n : ℝ)) ^ 2 = 4 * Real.pi ^ 2 * (n.natAbs : ℝ) ^ 2 := by
      rw [mul_pow, h_n_sq_eq]; ring
    rw [hre, h2pin]; linarith
  have hc''_cont : ContinuousOn (uhpFourierCoeffYY ν γ₁ γ₂ n) (Set.Ici Y₀) := by
    have heq : Set.EqOn (uhpFourierCoeffYY ν γ₁ γ₂ n)
        (fun t : ℝ ↦ (((2 * Real.pi * (n : ℂ)) ^ 2) - lam / (t : ℂ) ^ 2) *
          uhpFourierCoeff ν γ₁ γ₂ n t) (Set.Ici Y₀) := fun t ht ↦
      uhpFourierCoeffYY_eq hν_add hν_smul hν_bd hν_inv n (by linarith [Set.mem_Ici.mp ht])
    refine ContinuousOn.congr ?_ heq
    have hc_cont : ContinuousOn (uhpFourierCoeff ν γ₁ γ₂ n) (Set.Ici Y₀) := fun t ht ↦
      (uhpFourierCoeff_hasDerivAt hν_add hν_smul hν_bd n
        (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
    have hdiv_cont : ContinuousOn (fun t : ℝ ↦ lam / (t : ℂ) ^ 2) (Set.Ici Y₀) :=
      continuousOn_const.div (Complex.continuous_ofReal.continuousOn.pow 2) fun t ht ↦ by
        have ht0 : 0 < t := by linarith [Set.mem_Ici.mp ht]
        exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht0.ne')
    exact (continuousOn_const.sub hdiv_cont).mul hc_cont
  have hK_ub : ∀ {t : ℝ}, Y₀ ≤ t →
      ‖uhpFourierCoeffYY ν γ₁ γ₂ n t‖ ≤
        (4 * Real.pi ^ 2 * (n.natAbs : ℝ) ^ 2 + ‖lam‖) * ‖uhpFourierCoeff ν γ₁ γ₂ n t‖ :=
    fun {t} ht ↦ by
    have ht1 : 1 ≤ t := hY₀.trans ht
    have ht_pos : 0 < t := by linarith
    rw [uhpFourierCoeffYY_eq hν_add hν_smul hν_bd hν_inv n ht_pos, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 : ‖(2 * (Real.pi : ℂ) * (n : ℂ)) ^ 2‖ = 4 * Real.pi ^ 2 * (n.natAbs : ℝ) ^ 2 := by
      have hreal : (2 * (Real.pi : ℂ) * (n : ℂ)) ^ 2 =
          ((4 * Real.pi ^ 2 * (n.natAbs : ℝ) ^ 2 : ℝ) : ℂ) := by
        calc (2 * (Real.pi : ℂ) * (n : ℂ)) ^ 2
            = ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) ^ 2 := by push_cast; ring
          _ = (((2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ) := by push_cast; ring
          _ = ((4 * Real.pi ^ 2 * (n.natAbs : ℝ) ^ 2 : ℝ) : ℂ) := by
              congr 1; rw [mul_pow, h_n_sq_eq]; ring
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 : ‖lam / (t : ℂ) ^ 2‖ ≤ ‖lam‖ := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact div_le_self (norm_nonneg _) (by nlinarith)
    calc ‖(2 * (Real.pi : ℂ) * (n : ℂ)) ^ 2 - lam / (t : ℂ) ^ 2‖
        ≤ ‖(2 * (Real.pi : ℂ) * (n : ℂ)) ^ 2‖ + ‖lam / (t : ℂ) ^ 2‖ := norm_sub_le _ _
      _ ≤ 4 * Real.pi ^ 2 * (n.natAbs : ℝ) ^ 2 + ‖lam‖ := by linarith
  have hexp_split : Real.exp (-(μ / 2) * (y - Y₀)) ≤
      Real.exp (-(n.natAbs : ℝ)) * Real.exp (-(y - Y₀)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hdy : 1 ≤ y - Y₀ := by linarith
    have hmu2 : μ / 2 = 2 * (n.natAbs : ℝ) := by dsimp [μ]; ring
    rw [hmu2]
    nlinarith
  have hy₀ : Y₀ ≤ y := by linarith
  have hc_dec := exp_decay_of_ode (c := uhpFourierCoeff ν γ₁ γ₂ n)
    (c' := uhpFourierCoeffY ν γ₁ γ₂ n) (c'' := uhpFourierCoeffYY ν γ₁ γ₂ n)
    hμ hY₀ (fun ht ↦ uhpFourierCoeff_hasDerivAt hν_add hν_smul hν_bd n (by linarith))
    (fun ht ↦ uhpFourierCoeffY_hasDerivAt hν_add hν_smul hν_bd n (by linarith))
    (fun ht ↦ hc_bd n ht) hode hy₀
  have hc'_dec := deriv_exp_decay_of_ode (c := uhpFourierCoeff ν γ₁ γ₂ n)
    (c' := uhpFourierCoeffY ν γ₁ γ₂ n) (c'' := uhpFourierCoeffYY ν γ₁ γ₂ n)
    hμ hY₀ (fun ht ↦ uhpFourierCoeff_hasDerivAt hν_add hν_smul hν_bd n (by linarith))
    (fun ht ↦ uhpFourierCoeffY_hasDerivAt hν_add hν_smul hν_bd n (by linarith))
    hc''_cont (fun ht ↦ hc_bd n ht) hode (by positivity) hK_ub hy₀
  have h_y0 : ‖uhpFourierCoeff ν γ₁ γ₂ n Y₀‖ ≤ C' * Y₀ ^ M := hc_bd n hY₀
  have hC'0 : 0 ≤ C' := by
    have h1 := hc_bd n (le_rfl : (1 : ℝ) ≤ 1)
    simp only [one_pow, mul_one] at h1
    exact (norm_nonneg _).trans h1
  constructor
  · calc ‖uhpFourierCoeff ν γ₁ γ₂ n y‖
        ≤ ‖uhpFourierCoeff ν γ₁ γ₂ n Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀)) := hc_dec
      _ ≤ (C' * Y₀ ^ M) * (Real.exp (-(n.natAbs : ℝ)) * Real.exp (-(y - Y₀))) :=
          mul_le_mul h_y0 hexp_split (Real.exp_pos _).le (by positivity)
      _ = ((C' * Y₀ ^ M) * Real.exp (-(n.natAbs : ℝ))) * Real.exp (-(y - Y₀)) := by ring
  · calc ‖uhpFourierCoeffY ν γ₁ γ₂ n y‖
        ≤ (2 + (4 * Real.pi ^ 2 * (n.natAbs : ℝ) ^ 2 + ‖lam‖)) *
            ‖uhpFourierCoeff ν γ₁ γ₂ n Y₀‖ * Real.exp (-(μ / 2) * (y - Y₀)) := hc'_dec
      _ ≤ (2 + (4 * Real.pi ^ 2 * (n.natAbs : ℝ) ^ 2 + ‖lam‖)) * (C' * Y₀ ^ M) *
            (Real.exp (-(n.natAbs : ℝ)) * Real.exp (-(y - Y₀))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h_y0 (by positivity)) hexp_split
            (Real.exp_pos _).le (by positivity)
      _ = (((2 + (4 * Real.pi ^ 2 * (n.natAbs : ℝ) ^ 2 + ‖lam‖)) * (C' * Y₀ ^ M)) *
            Real.exp (-(n.natAbs : ℝ))) * Real.exp (-(y - Y₀)) := by ring

private lemma uhpPair_cusp_remainders {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν)
    (hν_inv : ∀ {F : GL (Fin 2) ℝ → ℂ}, IsSmoothPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
      ν (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = ν F) :
    ∃ (Y₀ C₁ C₂ : ℝ), 1 ≤ Y₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {y : ℝ}, Y₀ + 1 ≤ y → ∀ x : ℝ,
        ‖uhpPairFun ν γ₁ γ₂ x y - uhpFourierCoeff ν γ₁ γ₂ 0 y‖ ≤ C₁ * Real.exp (-(y - Y₀)) ∧
        ‖uhpPairY ν γ₁ γ₂ x y - uhpFourierCoeffY ν γ₁ γ₂ 0 y‖ ≤ C₂ * Real.exp (-(y - Y₀)) := by
  obtain ⟨C', M, hC'0, hpoly⟩ := smoothPS_uhpGL_poly_bound hν_bd
  let lam : ℂ := sEisenstein γ₁ γ₂ * (1 - sEisenstein γ₁ γ₂)
  let Y₀ : ℝ := max 1 (Real.sqrt (‖lam.re‖ + 1))
  have hY₀ : 1 ≤ Y₀ := le_max_left _ _
  have hY₀_sq : ‖lam.re‖ + 1 ≤ Y₀ ^ 2 := by
    have h1 : Real.sqrt (‖lam.re‖ + 1) ≤ Y₀ := le_max_right _ _
    have h2 : Real.sqrt (‖lam.re‖ + 1) ^ 2 = ‖lam.re‖ + 1 := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (‖lam.re‖ + 1)]
  have hc_bd : ∀ (n : ℤ) {t : ℝ}, 1 ≤ t → ‖uhpFourierCoeff ν γ₁ γ₂ n t‖ ≤ C' * t ^ M := by
    intro n t ht
    rw [uhpFourierCoeff_def]
    refine TauCeti.norm_fourierCoeffOn_le zero_lt_one (fun x hx ↦ ?_) n
    rw [uhpPairFun_def]
    exact hpoly (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩) ht
  let B₀ : ℤ → ℝ := fun n ↦ (C' * Y₀ ^ M) * Real.exp (-(n.natAbs : ℝ))
  let B₁ : ℤ → ℝ := fun n ↦
    ((2 + (4 * Real.pi ^ 2 * (n.natAbs : ℝ) ^ 2 + ‖lam‖)) * (C' * Y₀ ^ M)) *
      Real.exp (-(n.natAbs : ℝ))
  have hB₀_nn : ∀ n, 0 ≤ B₀ n := fun n ↦ by dsimp [B₀]; positivity
  have hB₁_nn : ∀ n, 0 ≤ B₁ n := fun n ↦ by dsimp [B₁]; positivity
  have hB₀_sum : Summable B₀ := by
    simpa [B₀] using summable_nat_sq_mul_exp_neg (A := 0) (B := C' * Y₀ ^ M) le_rfl (by positivity)
  have hB₁_sum : Summable B₁ := by
    have hsum := summable_nat_sq_mul_exp_neg
      (A := 4 * Real.pi ^ 2 * (C' * Y₀ ^ M)) (B := (2 + ‖lam‖) * (C' * Y₀ ^ M))
      (by positivity) (by positivity)
    exact hsum.congr fun n ↦ by dsimp [B₁]; ring
  let C₁ : ℝ := ∑' n : ℤ, if n = 0 then 0 else B₀ n
  let C₂ : ℝ := ∑' n : ℤ, if n = 0 then 0 else B₁ n
  have hC₁ : 0 ≤ C₁ := tsum_nonneg fun n ↦ by split_ifs <;> [exact le_rfl; exact hB₀_nn n]
  have hC₂ : 0 ≤ C₂ := tsum_nonneg fun n ↦ by split_ifs <;> [exact le_rfl; exact hB₁_nn n]
  refine ⟨Y₀, C₁, C₂, hY₀, hC₁, hC₂, fun {y} hy x ↦ ?_⟩
  have hy_pos : 0 < y := by linarith
  have hmode : ∀ n : ℤ, n ≠ 0 →
      ‖uhpFourierCoeff ν γ₁ γ₂ n y‖ ≤ B₀ n * Real.exp (-(y - Y₀)) ∧
      ‖uhpFourierCoeffY ν γ₁ γ₂ n y‖ ≤ B₁ n * Real.exp (-(y - Y₀)) := fun n hn ↦
    uhpPair_mode_decay hν_add hν_smul hν_bd hν_inv hY₀ hY₀_sq hc_bd hn hy
  have hv_cont : Continuous (fun t : ℝ ↦ uhpPairFun ν γ₁ γ₂ t y) :=
    continuous_slice_y (uhpPairFun_continuousOn hν_add hν_smul hν_bd) hy_pos
  have hvy_cont : Continuous (fun t : ℝ ↦ uhpPairY ν γ₁ γ₂ t y) :=
    continuous_slice_y (uhpPairY_continuousOn hν_add hν_smul hν_bd) hy_pos
  refine ⟨?_, ?_⟩
  · exact fourier_remainder_bound hv_cont (fun t ↦ uhpPairFun_add_one hν_inv t hy_pos)
      (fun n ↦ (uhpFourierCoeff_def ν γ₁ γ₂ n y).symm) hB₀_sum
      (fun n hn ↦ (hmode n hn).1) x
  · exact fourier_remainder_bound hvy_cont
      (fun t ↦ uhpPairY_add_one hν_add hν_smul hν_bd hν_inv t hy_pos)
      (fun n ↦ (uhpFourierCoeffY_def ν γ₁ γ₂ n y).symm) hB₁_sum
      (fun n hn ↦ (hmode n hn).2) x

/-! ### 3. Green's identity on the truncated modular fundamental domain -/

private def arcH (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

private lemma arcH_bounds {x : ℝ} (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    Real.sqrt 3 / 2 ≤ arcH x ∧ arcH x ≤ 1 := by
  have hx_abs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hx_sq : x ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have hsqrt34 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
    rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_⟩
  · rw [← hsqrt34, arcH]; exact Real.sqrt_le_sqrt (by linarith)
  · exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith [sq_nonneg x]⟩

private lemma arcH_pos {x : ℝ} (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) : 0 < arcH x :=
  lt_of_lt_of_le (by positivity) (arcH_bounds hx).1

private lemma arcH_sq {x : ℝ} (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    x ^ 2 + arcH x ^ 2 = 1 := by
  have hx_abs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hx_sq : x ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  rw [arcH, Real.sq_sqrt (by linarith)]; ring

private lemma arcH_hasDerivAt {x : ℝ} (hx : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    HasDerivAt arcH (-x / arcH x) x := by
  have hx_icc : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := Set.Ioo_subset_Icc_self hx
  have h1x : 0 < 1 - x ^ 2 := by
    have := arcH_sq hx_icc; have := arcH_pos hx_icc; nlinarith [sq_pos_of_pos this]
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).const_sub (1 : ℝ)
  refine (hsub.sqrt h1x.ne').congr_deriv ?_
  change (-2 * x) / (2 * arcH x) = -x / arcH x
  have hpos := arcH_pos hx_icc
  field_simp [hpos.ne']

private lemma continuous_arcH : Continuous arcH :=
  (continuous_const.sub (continuous_id.pow 2)).sqrt

private def domFD (Y : ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | p.1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ arcH p.1 ≤ p.2 ∧ p.2 ≤ Y }

private lemma measurableSet_domFD (Y : ℝ) : MeasurableSet (domFD Y) := by
  have heq : domFD Y = (Prod.fst ⁻¹' Set.Icc (-1 / 2 : ℝ) (1 / 2)) ∩
      { p : ℝ × ℝ | (arcH ∘ Prod.fst) p ≤ p.2 } ∩ { p : ℝ × ℝ | p.2 ≤ Y } := by
    ext p; simp [domFD, and_assoc]
  rw [heq]
  exact (((isClosed_Icc.preimage continuous_fst).inter
    (isClosed_le (continuous_arcH.comp continuous_fst) continuous_snd)).inter
    (isClosed_le continuous_snd continuous_const)).measurableSet

private lemma greens_identity_domain {v vx vxx vy vyy : ℝ → ℝ → ℂ} {lam : ℂ} {Y : ℝ} (hY : 1 < Y)
    (hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) ((Set.univ : Set ℝ) ×ˢ Set.Ioi 0))
    (hvx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ vx p.1 p.2) ((Set.univ : Set ℝ) ×ˢ Set.Ioi 0))
    (hvxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ vxx p.1 p.2) ((Set.univ : Set ℝ) ×ˢ Set.Ioi 0))
    (hvy_cont : ContinuousOn (fun p : ℝ × ℝ ↦ vy p.1 p.2) ((Set.univ : Set ℝ) ×ˢ Set.Ioi 0))
    (hvyy_cont : ContinuousOn (fun p : ℝ × ℝ ↦ vyy p.1 p.2) ((Set.univ : Set ℝ) ×ˢ Set.Ioi 0))
    (hv_dx : ∀ x : ℝ, ∀ {y : ℝ}, 0 < y → HasDerivAt (fun t ↦ v t y) (vx x y) x)
    (hvx_dx : ∀ x : ℝ, ∀ {y : ℝ}, 0 < y → HasDerivAt (fun t ↦ vx t y) (vxx x y) x)
    (hv_dy : ∀ x : ℝ, ∀ {y : ℝ}, 0 < y → HasDerivAt (fun t ↦ v x t) (vy x y) y)
    (hvy_dy : ∀ x : ℝ, ∀ {y : ℝ}, 0 < y → HasDerivAt (fun t ↦ vy x t) (vyy x y) y)
    (hv_per : ∀ x : ℝ, ∀ {y : ℝ}, 0 < y → v (x + 1) y = v x y)
    (hvx_per : ∀ x : ℝ, ∀ {y : ℝ}, 0 < y → vx (x + 1) y = vx x y)
    (hnorm : ∀ {x y : ℝ}, 0 < y → x ^ 2 + y ^ 2 = 1 →
      (x : ℂ) * vx x y + (y : ℂ) * vy x y = 0)
    (hlap : ∀ x : ℝ, ∀ {y : ℝ}, 0 < y →
      -((y : ℂ) ^ 2) * (vxx x y + vyy x y) = lam * v x y) :
    ∫ p in domFD Y,
        (((‖vx p.1 p.2‖ ^ 2 + ‖vy p.1 p.2‖ ^ 2 : ℝ) : ℂ) -
          (lam / (p.2 : ℂ) ^ 2) * ((‖v p.1 p.2‖ ^ 2 : ℝ) : ℂ)) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2), star (v x Y) * vy x Y := by
  let s₀ : ℝ := Real.sqrt 3 / 2
  have hs₀ : 0 < s₀ := by positivity
  let I_x : Set ℝ := Set.Icc (-1 / 2 : ℝ) (1 / 2)
  let I_y : Set ℝ := Set.Icc s₀ Y
  let Fx : ℝ × ℝ → ℂ := fun p ↦ ((‖vx p.1 p.2‖ ^ 2 : ℝ) : ℂ) + star (v p.1 p.2) * vxx p.1 p.2
  let Fy : ℝ × ℝ → ℂ := fun p ↦ ((‖vy p.1 p.2‖ ^ 2 : ℝ) : ℂ) + star (v p.1 p.2) * vyy p.1 p.2
  have hFx_cont : ContinuousOn Fx ((Set.univ : Set ℝ) ×ˢ Set.Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn (hvx_cont.norm.pow 2)).add
      ((continuous_star.comp_continuousOn hv_cont).mul hvxx_cont)
  have hFy_cont : ContinuousOn Fy ((Set.univ : Set ℝ) ×ˢ Set.Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn (hvy_cont.norm.pow 2)).add
      ((continuous_star.comp_continuousOn hv_cont).mul hvyy_cont)
  have hsub_upper : ∀ {y₀ : ℝ}, 0 < y₀ → I_x ×ˢ Set.Icc y₀ Y ⊆ (Set.univ : Set ℝ) ×ˢ Set.Ioi 0 :=
    fun hy₀ _ hp ↦ ⟨trivial, lt_of_lt_of_le hy₀ hp.2.1⟩
  have hdom_sub : domFD Y ⊆ I_x ×ˢ I_y := fun _ hp ↦
    ⟨hp.1, (arcH_bounds hp.1).1.trans hp.2.1, hp.2.2⟩
  have hdom_meas : MeasurableSet (domFD Y) := measurableSet_domFD Y
  have hK : IsCompact (I_x ×ˢ I_y) := isCompact_Icc.prod isCompact_Icc
  have hFx_int : IntegrableOn Fx (domFD Y) :=
    ((hFx_cont.mono (hsub_upper hs₀)).integrableOn_compact hK).mono_set hdom_sub
  have hFy_int : IntegrableOn Fy (domFD Y) :=
    ((hFy_cont.mono (hsub_upper hs₀)).integrableOn_compact hK).mono_set hdom_sub
  have hsum_eq : Set.EqOn
      (fun p : ℝ × ℝ ↦ (((‖vx p.1 p.2‖ ^ 2 + ‖vy p.1 p.2‖ ^ 2 : ℝ) : ℂ) -
        (lam / (p.2 : ℂ) ^ 2) * ((‖v p.1 p.2‖ ^ 2 : ℝ) : ℂ)))
      (fun p : ℝ × ℝ ↦ Fx p + Fy p) (domFD Y) := fun p hp ↦ by
    have hy0 : 0 < p.2 := lt_of_lt_of_le hs₀ ((hdom_sub hp).2.1)
    have hyc : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
    have hlap_p : vxx p.1 p.2 + vyy p.1 p.2 = -(lam / (p.2 : ℂ) ^ 2) * v p.1 p.2 := by
      have h1 := hlap p.1 hy0
      apply mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 hyc))
      rw [h1]; field_simp [hyc]
    have hstar : star (v p.1 p.2) * v p.1 p.2 = ((‖v p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
      simpa [mul_comm] using Complex.mul_conj' (v p.1 p.2)
    dsimp only [Fx, Fy]
    calc (((‖vx p.1 p.2‖ ^ 2 + ‖vy p.1 p.2‖ ^ 2 : ℝ) : ℂ) -
          (lam / (p.2 : ℂ) ^ 2) * ((‖v p.1 p.2‖ ^ 2 : ℝ) : ℂ))
        = ((‖vx p.1 p.2‖ ^ 2 : ℝ) : ℂ) + ((‖vy p.1 p.2‖ ^ 2 : ℝ) : ℂ) +
            star (v p.1 p.2) * (-(lam / (p.2 : ℂ) ^ 2) * v p.1 p.2) := by
          rw [← hstar]; push_cast; ring
      _ = ((‖vx p.1 p.2‖ ^ 2 : ℝ) : ℂ) + ((‖vy p.1 p.2‖ ^ 2 : ℝ) : ℂ) +
            star (v p.1 p.2) * (vxx p.1 p.2 + vyy p.1 p.2) := by rw [hlap_p]
      _ = _ := by ring
  have hLHS_split : ∫ p in domFD Y,
      (((‖vx p.1 p.2‖ ^ 2 + ‖vy p.1 p.2‖ ^ 2 : ℝ) : ℂ) -
        (lam / (p.2 : ℂ) ^ 2) * ((‖v p.1 p.2‖ ^ 2 : ℝ) : ℂ)) =
      (∫ p in domFD Y, Fx p) + ∫ p in domFD Y, Fy p := by
    rw [setIntegral_congr_fun hdom_meas hsum_eq, integral_add hFx_int hFy_int]
  have hFy_eval : ∫ p in domFD Y, Fy p =
      ∫ x in I_x, (star (v x Y) * vy x Y - star (v x (arcH x)) * vy x (arcH x)) := by
    have hind : Integrable ((domFD Y).indicator Fy)
        ((volume.restrict I_x).prod (volume.restrict I_y)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ((hFy_cont.mono (hsub_upper hs₀)).integrableOn_compact hK).indicator hdom_meas
    have hprod := integral_prod ((domFD Y).indicator Fy) hind
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, setIntegral_indicator hdom_meas,
      Set.inter_eq_right.mpr hdom_sub] at hprod
    rw [hprod]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    have hsub_y : Set.Icc (arcH x) Y ⊆ I_y := Set.Icc_subset_Icc_left (arcH_bounds hx).1
    have hind_x : Set.EqOn (fun y ↦ (domFD Y).indicator Fy (x, y))
        (fun y ↦ (Set.Icc (arcH x) Y).indicator (fun t ↦ Fy (x, t)) y) I_y := fun y hy ↦ by
      by_cases hyh : arcH x ≤ y
      · have hp1 : (x, y) ∈ domFD Y := ⟨hx, hyh, hy.2⟩
        have hp2 : y ∈ Set.Icc (arcH x) Y := ⟨hyh, hy.2⟩
        simp [hp1, hp2]
      · have hp1 : (x, y) ∉ domFD Y := fun h ↦ hyh h.2.1
        have hp2 : y ∉ Set.Icc (arcH x) Y := fun h ↦ hyh h.1
        simp [hp1, hp2]
    rw [setIntegral_congr_fun measurableSet_Icc hind_x, setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr hsub_y, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ((arcH_bounds hx).2.trans hY.le)]
    have hderiv_y : ∀ t ∈ Set.uIcc (arcH x) Y,
        HasDerivAt (fun s ↦ star (v x s) * vy x s) (Fy (x, t)) t := fun t ht ↦ by
      rw [Set.uIcc_of_le ((arcH_bounds hx).2.trans hY.le)] at ht
      have ht0 : 0 < t := lt_of_lt_of_le (arcH_pos hx) ht.1
      refine ((hv_dy x ht0).star.mul (hvy_dy x ht0)).congr_deriv ?_
      have hstar_vy : star (vy x t) * vy x t = ((‖vy x t‖ ^ 2 : ℝ) : ℂ) := by
        simpa [mul_comm] using Complex.mul_conj' (vy x t)
      dsimp only [Fy]; rw [← hstar_vy]
    have hFy_x_cont : ContinuousOn (fun t ↦ Fy (x, t)) (Set.uIcc (arcH x) Y) := by
      rw [Set.uIcc_of_le ((arcH_bounds hx).2.trans hY.le)]
      exact hFy_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨trivial, lt_of_lt_of_le (arcH_pos hx) ht.1⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_y hFy_x_cont.intervalIntegrable
  let R₀ : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 ∈ I_x ∧ arcH p.1 ≤ p.2 ∧ p.2 < 1 }
  let R₁ : Set (ℝ × ℝ) := I_x ×ˢ Set.Icc 1 Y
  have hR₀_sub : R₀ ⊆ I_x ×ˢ Set.Icc s₀ 1 := fun _ hp ↦
    ⟨hp.1, (arcH_bounds hp.1).1.trans hp.2.1, hp.2.2.le⟩
  have hR₁_sub : R₁ ⊆ domFD Y := fun _ hp ↦
    ⟨hp.1, (arcH_bounds hp.1).2.trans hp.2.1, hp.2.2⟩
  have hR₀_sub_dom : R₀ ⊆ domFD Y := fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.le.trans hY.le⟩
  have hR_union : R₀ ∪ R₁ = domFD Y := by
    ext p; constructor
    · rintro (hp | hp)
      · exact hR₀_sub_dom hp
      · exact hR₁_sub hp
    · intro hp
      by_cases hlt : p.2 < 1
      · exact Or.inl ⟨hp.1, hp.2.1, hlt⟩
      · exact Or.inr ⟨hp.1, not_lt.mp hlt, hp.2.2⟩
  have hR_disj : Disjoint R₀ R₁ := Set.disjoint_left.mpr fun _ hp0 hp1 ↦
    not_lt_of_ge hp1.2.1 hp0.2.2
  have hR₁_meas : MeasurableSet R₁ := measurableSet_Icc.prod measurableSet_Icc
  have hFx_R₁ : ∫ p in R₁, Fx p = 0 := by
    have hR₁_int : IntegrableOn Fx R₁ := hFx_int.mono_set hR₁_sub
    rw [Measure.volume_eq_prod] at hR₁_int
    have hprod : Integrable Fx ((volume.restrict I_x).prod (volume.restrict (Set.Icc 1 Y))) := by
      rwa [Measure.prod_restrict]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm Fx hprod]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy.1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hderiv_x : ∀ t ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun s ↦ star (v s y) * vx s y) (Fx (t, y)) t := fun t _ ↦ by
      refine ((hv_dx t hy0).star.mul (hvx_dx t hy0)).congr_deriv ?_
      have hstar_vx : star (vx t y) * vx t y = ((‖vx t y‖ ^ 2 : ℝ) : ℂ) := by
        simpa [mul_comm] using Complex.mul_conj' (vx t y)
      dsimp only [Fx]; rw [← hstar_vx]
    have hFx_y_cont : ContinuousOn (fun t ↦ Fx (t, y)) (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) :=
      hFx_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ ⟨trivial, hy0⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_x hFx_y_cont.intervalIntegrable]
    have hv_half : v (1 / 2) y = v (-1 / 2) y := by
      simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hv_per (-1 / 2) hy0
    have hvx_half : vx (1 / 2) y = vx (-1 / 2) y := by
      simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hvx_per (-1 / 2) hy0
    rw [hv_half, hvx_half, sub_self]
  have hR₀_meas : MeasurableSet R₀ := by
    have hR₀_eq : R₀ = (Prod.fst ⁻¹' I_x) ∩
        { p : ℝ × ℝ | (arcH ∘ Prod.fst) p ≤ p.2 } ∩ (Prod.snd ⁻¹' Set.Iio 1) := by
      ext p; simp [R₀, and_assoc]
    rw [hR₀_eq]
    exact (((isClosed_Icc.preimage continuous_fst).inter
      (isClosed_le (continuous_arcH.comp continuous_fst) continuous_snd)).measurableSet).inter
      (isOpen_Iio.preimage continuous_snd).measurableSet
  let B : ℝ → ℂ := fun x ↦ (-x / arcH x) • (star (v x (arcH x)) * vx x (arcH x))
  have hFx_R₀ : ∫ p in R₀, Fx p = ∫ x in I_x, B x := by
    let I_y₀ : Set ℝ := Set.Icc s₀ 1
    have hK₀ : IsCompact (I_x ×ˢ I_y₀) := isCompact_Icc.prod isCompact_Icc
    have hsub_y0 : I_x ×ˢ I_y₀ ⊆ (Set.univ : Set ℝ) ×ˢ Set.Ioi 0 :=
      fun _ hp ↦ ⟨trivial, lt_of_lt_of_le hs₀ hp.2.1⟩
    have hind : Integrable (R₀.indicator Fx)
        ((volume.restrict I_x).prod (volume.restrict I_y₀)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ((hFx_cont.mono hsub_y0).integrableOn_compact hK₀).indicator hR₀_meas
    have hprod := integral_prod_symm (R₀.indicator Fx) hind
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, setIntegral_indicator hR₀_meas,
      Set.inter_eq_right.mpr hR₀_sub] at hprod
    rw [hprod, integral_Icc_eq_integral_Ioo]
    let a : ℝ → ℝ := fun y ↦ Real.sqrt (1 - y ^ 2)
    let G_minus : ℝ → ℂ := fun y ↦ star (v (-a y) y) * vx (-a y) y
    let G_plus : ℝ → ℂ := fun y ↦ star (v (a y) y) * vx (a y) y
    have hstep : Set.EqOn (fun y ↦ ∫ x in I_x, R₀.indicator Fx (x, y))
        (fun y ↦ G_minus y - G_plus y) (Set.Ioo s₀ 1) := fun y hy ↦ by
      have hy0 : 0 < y := lt_trans hs₀ hy.1
      have ha_pos : 0 < a y := Real.sqrt_pos.mpr (by nlinarith [hy.1, hy.2])
      have ha_lt : a y < 1 / 2 := by
        have hs0_sq : s₀ ^ 2 = 3 / 4 := by
          dsimp [s₀]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        have hlt : 1 - y ^ 2 < 1 / 4 := by nlinarith [hy.1, hs0_sq]
        exact (Real.sqrt_lt_sqrt (by nlinarith [hy.2]) hlt).trans_eq <| by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsec_eq : I_x ∩ { x : ℝ | (x, y) ∈ R₀ } =
          Set.Icc (-1 / 2 : ℝ) (-a y) ∪ Set.Icc (a y) (1 / 2) := by
        ext x; constructor
        · rintro ⟨hx, _, hhx, _⟩
          have h1mx : 0 ≤ 1 - x ^ 2 := by
            have := arcH_sq hx; have := arcH_pos hx; nlinarith [sq_pos_of_pos this]
          have hsq_le : x ^ 2 ≥ 1 - y ^ 2 := by
            have h1 := Real.sq_sqrt h1mx; rw [arcH] at hhx
            nlinarith [Real.sqrt_nonneg (1 - x ^ 2)]
          have habs : a y ≤ |x| := by
            rw [← Real.sqrt_sq (abs_nonneg x), sq_abs]; exact Real.sqrt_le_sqrt hsq_le
          rcases le_abs.mp habs with hpos | hneg
          · exact Or.inr ⟨hpos, hx.2⟩
          · exact Or.inl ⟨hx.1, by linarith⟩
        · rintro (h | h)
          · have hsq : 1 - x ^ 2 ≤ y ^ 2 := by
              have hax : a y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith [hy.2])
              nlinarith [h.2, ha_pos]
            exact ⟨⟨h.1, by linarith [h.2, ha_pos]⟩, ⟨h.1, by linarith [h.2, ha_pos]⟩,
              Real.sqrt_le_iff.mpr ⟨hy0.le, hsq⟩, hy.2⟩
          · have hsq : 1 - x ^ 2 ≤ y ^ 2 := by
              have hax : a y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith [hy.2])
              nlinarith [h.1, ha_pos]
            exact ⟨⟨by linarith [h.1, ha_pos], h.2⟩, ⟨by linarith [h.1, ha_pos], h.2⟩,
              Real.sqrt_le_iff.mpr ⟨hy0.le, hsq⟩, hy.2⟩
      have hsec_meas : MeasurableSet { x : ℝ | (x, y) ∈ R₀ } :=
        hR₀_meas.preimage (measurable_id.prodMk measurable_const)
      have hsec_disj : Disjoint (Set.Icc (-1 / 2 : ℝ) (-a y)) (Set.Icc (a y) (1 / 2)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1, ha_pos]
      have hint_L : IntegrableOn (fun x ↦ Fx (x, y)) (Set.Icc (-1 / 2 : ℝ) (-a y)) :=
        (hFx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ _ ↦ ⟨trivial, hy0⟩).integrableOn_Icc
      have hint_R : IntegrableOn (fun x ↦ Fx (x, y)) (Set.Icc (a y) (1 / 2)) :=
        (hFx_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ _ ↦ ⟨trivial, hy0⟩).integrableOn_Icc
      have hind_y : (fun x ↦ R₀.indicator Fx (x, y)) =
          { x : ℝ | (x, y) ∈ R₀ }.indicator (fun x ↦ Fx (x, y)) := by
        ext x; simp [Set.indicator]
      dsimp only
      rw [hind_y, setIntegral_indicator hsec_meas, hsec_eq,
        setIntegral_union hsec_disj measurableSet_Icc hint_L hint_R,
        integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_of_le (by linarith)]
      have hderiv_x : ∀ t : ℝ, HasDerivAt (fun s ↦ star (v s y) * vx s y) (Fx (t, y)) t :=
        fun t ↦ by
        refine ((hv_dx t hy0).star.mul (hvx_dx t hy0)).congr_deriv ?_
        have hstar_vx : star (vx t y) * vx t y = ((‖vx t y‖ ^ 2 : ℝ) : ℂ) := by
          simpa [mul_comm] using Complex.mul_conj' (vx t y)
        dsimp only [Fx]; rw [← hstar_vx]
      have hcont_x : Continuous (fun t ↦ Fx (t, y)) :=
        hFx_cont.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, hy0⟩
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_x t)
          (hcont_x.intervalIntegrable (-1 / 2) (-a y)),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_x t)
          (hcont_x.intervalIntegrable (a y) (1 / 2))]
      have hv_half : v (1 / 2) y = v (-1 / 2) y := by
        simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hv_per (-1 / 2) hy0
      have hvx_half : vx (1 / 2) y = vx (-1 / 2) y := by
        simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hvx_per (-1 / 2) hy0
      rw [hv_half, hvx_half]; dsimp only [G_minus, G_plus]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hstep, ← integral_Icc_eq_integral_Ioo]
    have ha_cont : Continuous a := (continuous_const.sub (continuous_id.pow 2)).sqrt
    have hGm_cont : ContinuousOn G_minus I_y₀ :=
      ((continuous_star.comp_continuousOn hv_cont).mul hvx_cont).comp
        ((ha_cont.neg).prodMk continuous_id).continuousOn fun _ hy ↦
        ⟨trivial, lt_of_lt_of_le hs₀ hy.1⟩
    have hGp_cont : ContinuousOn G_plus I_y₀ :=
      ((continuous_star.comp_continuousOn hv_cont).mul hvx_cont).comp
        (ha_cont.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨trivial, lt_of_lt_of_le hs₀ hy.1⟩
    rw [integral_sub (hGm_cont.integrableOn_Icc) (hGp_cont.integrableOn_Icc)]
    have ha_arc : ∀ x ∈ I_x, a (arcH x) = |x| := fun x hx ↦ by
      have hsq := arcH_sq hx
      dsimp only [a]; rw [show 1 - arcH x ^ 2 = x ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    have h_s0_eq : Real.sqrt (3 / 4 : ℝ) = s₀ := by
      rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have harc0 : arcH 0 = 1 := by simp [arcH]
    have hL_ch : ∫ y in I_y₀, G_minus y = ∫ x in Set.Icc (-1 / 2 : ℝ) 0, B x := by
      have hch := integral_Icc_deriv_smul_of_deriv_nonneg (a := -1 / 2) (b := 0) (g := G_minus)
        continuous_arcH.continuousOn
        (fun _ hx ↦ arcH_hasDerivAt ⟨hx.1, hx.2.trans (by norm_num)⟩)
        (fun x hx ↦ div_nonneg (by linarith [hx.2])
          (arcH_pos ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩).le) (by norm_num)
      have hneg12 : arcH (-1 / 2 : ℝ) = s₀ := by
        rw [arcH, show (1 - (-1 / 2 : ℝ) ^ 2) = 3 / 4 by norm_num, h_s0_eq]
      rw [hneg12, harc0] at hch; rw [← hch]
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      have hx_ix : x ∈ I_x := ⟨hx.1, hx.2.trans (by norm_num)⟩
      have hneg_abs : -a (arcH x) = x := by rw [ha_arc x hx_ix, abs_of_nonpos hx.2]; ring
      dsimp only [B, G_minus]; rw [hneg_abs]
    have hR_ch : -(∫ y in I_y₀, G_plus y) = ∫ x in Set.Icc (0 : ℝ) (1 / 2), B x := by
      have hch := integral_Icc_deriv_smul_of_deriv_nonpos (a := 0) (b := 1 / 2) (g := G_plus)
        continuous_arcH.continuousOn
        (fun _ hx ↦ arcH_hasDerivAt ⟨(by norm_num : (-1 / 2 : ℝ) < 0).trans hx.1, hx.2⟩)
        (fun x hx ↦ div_nonpos_of_nonpos_of_nonneg (by linarith [hx.1])
          (arcH_pos ⟨(by norm_num : (-1 / 2 : ℝ) ≤ 0).trans hx.1.le, hx.2.le⟩).le) (by norm_num)
      have h12 : arcH (1 / 2 : ℝ) = s₀ := by
        rw [arcH, show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 by norm_num, h_s0_eq]
      rw [h12, harc0] at hch; rw [← hch]
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      have hx_ix : x ∈ I_x := ⟨(by norm_num : (-1 / 2 : ℝ) ≤ 0).trans hx.1, hx.2⟩
      dsimp only [B, G_plus]; rw [ha_arc x hx_ix, abs_of_nonneg hx.1]
    have hB_cont : ContinuousOn B I_x := by
      have hdiv : ContinuousOn (fun x : ℝ ↦ -x / arcH x) I_x :=
        continuous_neg.continuousOn.div continuous_arcH.continuousOn fun x hx ↦ (arcH_pos hx).ne'
      have hmul : ContinuousOn (fun x : ℝ ↦ star (v x (arcH x)) * vx x (arcH x)) I_x :=
        ((continuous_star.comp_continuousOn hv_cont).mul hvx_cont).comp
          (continuous_id.prodMk continuous_arcH).continuousOn fun x hx ↦ ⟨trivial, arcH_pos hx⟩
      exact hdiv.smul hmul
    have hint_l : IntegrableOn B (Set.Ioc (-1 / 2 : ℝ) 0) :=
      hB_cont.integrableOn_Icc.mono_set
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by norm_num)))
    have hint_r : IntegrableOn B (Set.Ioc (0 : ℝ) (1 / 2)) :=
      hB_cont.integrableOn_Icc.mono_set
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by norm_num)))
    have hdisj_lr : Disjoint (Set.Ioc (-1 / 2 : ℝ) 0) (Set.Ioc 0 (1 / 2)) :=
      Set.Ioc_disjoint_Ioc_of_le (by norm_num)
    rw [sub_eq_add_neg, hL_ch, hR_ch, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← setIntegral_union hdisj_lr measurableSet_Ioc hint_l hint_r,
      Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num), ← integral_Icc_eq_integral_Ioc]
  have hFx_eval : ∫ p in domFD Y, Fx p = ∫ x in I_x, B x := by
    rw [← hR_union, setIntegral_union hR_disj hR₁_meas (hFx_int.mono_set hR₀_sub_dom)
      (hFx_int.mono_set hR₁_sub), hFx_R₁, add_zero, hFx_R₀]
  have h_bot_int1 : IntegrableOn (fun x : ℝ ↦ star (v x Y) * vy x Y -
      star (v x (arcH x)) * vy x (arcH x)) I_x := by
    have hc1 : ContinuousOn (fun x : ℝ ↦ star (v x Y) * vy x Y) I_x :=
      ((continuous_star.comp_continuousOn hv_cont).mul hvy_cont).comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun _ _ ↦ ⟨trivial, zero_lt_one.trans hY⟩
    have hc2 : ContinuousOn (fun x : ℝ ↦ star (v x (arcH x)) * vy x (arcH x)) I_x :=
      ((continuous_star.comp_continuousOn hv_cont).mul hvy_cont).comp
        (continuous_id.prodMk continuous_arcH).continuousOn fun x hx ↦ ⟨trivial, arcH_pos hx⟩
    exact (hc1.sub hc2).integrableOn_Icc
  have h_bot_int2 : IntegrableOn B I_x := by
    have hdiv : ContinuousOn (fun x : ℝ ↦ -x / arcH x) I_x :=
      continuous_neg.continuousOn.div continuous_arcH.continuousOn fun x hx ↦ (arcH_pos hx).ne'
    have hmul : ContinuousOn (fun x : ℝ ↦ star (v x (arcH x)) * vx x (arcH x)) I_x :=
      ((continuous_star.comp_continuousOn hv_cont).mul hvx_cont).comp
        (continuous_id.prodMk continuous_arcH).continuousOn fun x hx ↦ ⟨trivial, arcH_pos hx⟩
    exact (hdiv.smul hmul).integrableOn_Icc
  rw [hLHS_split, hFx_eval, hFy_eval, ← integral_add h_bot_int2 h_bot_int1]
  have h_cancel : Set.EqOn
      (fun x : ℝ ↦ B x + (star (v x Y) * vy x Y - star (v x (arcH x)) * vy x (arcH x)))
      (fun x : ℝ ↦ star (v x Y) * vy x Y) I_x := fun x hx ↦ by
    have hpos := arcH_pos hx
    have hne : (arcH x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hnc := hnorm hpos (arcH_sq hx)
    dsimp only [B]; rw [Complex.real_smul]
    calc (((-x / arcH x : ℝ) : ℂ) * (star (v x (arcH x)) * vx x (arcH x))) +
          (star (v x Y) * vy x Y - star (v x (arcH x)) * vy x (arcH x))
        = star (v x Y) * vy x Y -
            (star (v x (arcH x)) / (arcH x : ℂ)) *
              ((x : ℂ) * vx x (arcH x) + (arcH x : ℂ) * vy x (arcH x)) := by
          push_cast; field_simp [hne]; ring
      _ = star (v x Y) * vy x Y := by rw [hnc, mul_zero, sub_zero]
  rw [setIntegral_congr_fun measurableSet_Icc h_cancel, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]

/-! ### 4. Vanishing theorem for zero-leading invariant distributions -/

private lemma top_boundary_tendsto_zero {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im) {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν)
    (hν_inv : ∀ {F : GL (Fin 2) ℝ → ℂ}, IsSmoothPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
      ν (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = ν F)
    (B : ℂ) (hzero : ∀ {y : ℝ}, 0 < y →
      uhpFourierCoeff ν γ₁ γ₂ 0 y = B * (y : ℂ) ^ (1 - sEisenstein γ₁ γ₂)) :
    Tendsto (fun Y : ℝ ↦ ∫ x in (-1 / 2 : ℝ)..(1 / 2),
      star (uhpPairFun ν γ₁ γ₂ x Y) * uhpPairY ν γ₁ γ₂ x Y) atTop (nhds 0) := by
  set s : ℂ := sEisenstein γ₁ γ₂
  set σ : ℝ := (γ₁ - γ₂).im
  have hσ_pos : 0 < σ := lt_trans zero_lt_one hγ
  have hs_re : s.re = (1 + σ) / 2 := sEisenstein_re γ₁ γ₂
  have hc'0 : ∀ {y : ℝ}, 0 < y →
      uhpFourierCoeffY ν γ₁ γ₂ 0 y = B * (1 - s) * (y : ℂ) ^ (-s) := fun {y} hy ↦ by
    have h1 := uhpFourierCoeff_hasDerivAt hν_add hν_smul hν_bd 0 hy
    have heq : uhpFourierCoeff ν γ₁ γ₂ 0 =ᶠ[𝓝 y] fun t : ℝ ↦ B * (t : ℂ) ^ (1 - s) := by
      filter_upwards [Ioi_mem_nhds hy] with t ht
      exact hzero ht
    have h2 : HasDerivAt (fun t : ℝ ↦ B * (t : ℂ) ^ (1 - s))
        (B * (1 - s) * (y : ℂ) ^ (-s)) y := by
      by_cases h1s : 1 - s = 0
      · have hconst : (fun t : ℝ ↦ B * (t : ℂ) ^ (1 - s)) =ᶠ[𝓝 y] fun _ ↦ B := by
          filter_upwards [Ioi_mem_nhds hy] with t _; simp [h1s]
        have hzero_d : B * (1 - s) * (y : ℂ) ^ (-s) = 0 := by simp [h1s]
        rw [hzero_d]
        exact (hasDerivAt_const y B).congr_of_eventuallyEq hconst
      · have hpow := hasDerivAt_ofReal_cpow_const hy.ne' (r := 1 - s) h1s
        refine (hpow.const_mul B).congr_deriv ?_
        rw [show 1 - s - 1 = -s by ring]; ring
    exact (h1.congr_of_eventuallyEq heq.symm).unique h2
  obtain ⟨Y₀, C₁, C₂, _, _, _, hrem⟩ :=
    uhpPair_cusp_remainders hν_add hν_smul hν_bd hν_inv
  let err : ℝ → ℝ := fun Y ↦
    C₁ * Real.exp (-(Y - Y₀)) * (‖B * (1 - s)‖ + C₂ * Real.exp (-(Y - Y₀))) +
    ‖B‖ * C₂ * Real.exp (-(Y - Y₀)) +
    ‖B‖ * ‖B * (1 - s)‖ * Y ^ (-σ)
  have herr_tend : Tendsto err atTop (nhds 0) := by
    have hexp : Tendsto (fun Y : ℝ ↦ Real.exp (-(Y - Y₀))) atTop (nhds 0) := by
      have hlin : Tendsto (fun Y : ℝ ↦ -(Y - Y₀)) atTop atBot :=
        tendsto_atBot.mpr fun b ↦ eventually_atTop.mpr ⟨Y₀ - b, fun Y hY ↦ by linarith⟩
      exact Real.tendsto_exp_atBot.comp hlin
    have hpow : Tendsto (fun Y : ℝ ↦ Y ^ (-σ)) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hσ_pos
    have h1 : Tendsto (fun Y : ℝ ↦ C₁ * Real.exp (-(Y - Y₀)) *
        (‖B * (1 - s)‖ + C₂ * Real.exp (-(Y - Y₀)))) atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds.mul hexp).mul
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)))
    have h2 : Tendsto (fun Y : ℝ ↦ ‖B‖ * C₂ * Real.exp (-(Y - Y₀))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hexp
    have h3 : Tendsto (fun Y : ℝ ↦ ‖B‖ * ‖B * (1 - s)‖ * Y ^ (-σ)) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hpow
    simpa [err] using (h1.add h2).add h3
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_tend
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (max (Y₀ + 1) 1)] with Y hY
  have hY_add : Y₀ + 1 ≤ Y := (le_max_left _ _).trans hY
  have hY1 : 1 ≤ Y := (le_max_right _ _).trans hY
  have hY0 : 0 < Y := by linarith
  have hc0_le : ‖uhpFourierCoeff ν γ₁ γ₂ 0 Y‖ ≤ ‖B‖ := by
    rw [hzero hY0, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY0,
      show (1 - s).re = (1 - σ) / 2 by simp [hs_re]; ring]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos hY1 (by linarith))
  have hc0'_le : ‖uhpFourierCoeffY ν γ₁ γ₂ 0 Y‖ ≤ ‖B * (1 - s)‖ := by
    rw [hc'0 hY0, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY0, Complex.neg_re, hs_re]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos hY1 (by linarith))
  have hc_prod_le : ‖star (uhpFourierCoeff ν γ₁ γ₂ 0 Y) * uhpFourierCoeffY ν γ₁ γ₂ 0 Y‖ ≤
      ‖B‖ * ‖B * (1 - s)‖ * Y ^ (-σ) := by
    rw [norm_mul, norm_star, hzero hY0, hc'0 hY0, norm_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hY0, Complex.norm_cpow_eq_rpow_re_of_pos hY0,
      show (1 - s).re = (1 - σ) / 2 by simp [hs_re]; ring, Complex.neg_re, hs_re]
    refine le_of_eq ?_
    calc (‖B‖ * Y ^ ((1 - σ) / 2)) * (‖B * (1 - s)‖ * Y ^ (-((1 + σ) / 2)))
        = ‖B‖ * ‖B * (1 - s)‖ * (Y ^ ((1 - σ) / 2) * Y ^ (-((1 + σ) / 2))) := by ring
      _ = ‖B‖ * ‖B * (1 - s)‖ * Y ^ (-σ) := by rw [← Real.rpow_add hY0]; congr 2; ring
  have hpt : ∀ x ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2),
      ‖star (uhpPairFun ν γ₁ γ₂ x Y) * uhpPairY ν γ₁ γ₂ x Y‖ ≤ err Y := fun x _ ↦ by
    obtain ⟨hr0, hr1⟩ := hrem hY_add x
    let r₀ : ℂ := uhpPairFun ν γ₁ γ₂ x Y - uhpFourierCoeff ν γ₁ γ₂ 0 Y
    let r₁ : ℂ := uhpPairY ν γ₁ γ₂ x Y - uhpFourierCoeffY ν γ₁ γ₂ 0 Y
    have hid : star (uhpPairFun ν γ₁ γ₂ x Y) * uhpPairY ν γ₁ γ₂ x Y =
        star r₀ * uhpPairY ν γ₁ γ₂ x Y +
          star (uhpFourierCoeff ν γ₁ γ₂ 0 Y) * r₁ +
          star (uhpFourierCoeff ν γ₁ γ₂ 0 Y) * uhpFourierCoeffY ν γ₁ γ₂ 0 Y := by
      dsimp only [r₀, r₁]; simp only [star_sub]; ring
    have hvy_le : ‖uhpPairY ν γ₁ γ₂ x Y‖ ≤ ‖B * (1 - s)‖ + C₂ * Real.exp (-(Y - Y₀)) := by
      calc ‖uhpPairY ν γ₁ γ₂ x Y‖
          = ‖r₁ + uhpFourierCoeffY ν γ₁ γ₂ 0 Y‖ := by dsimp [r₁]; ring_nf
        _ ≤ ‖r₁‖ + ‖uhpFourierCoeffY ν γ₁ γ₂ 0 Y‖ := norm_add_le _ _
        _ ≤ C₂ * Real.exp (-(Y - Y₀)) + ‖B * (1 - s)‖ := add_le_add hr1 hc0'_le
        _ = ‖B * (1 - s)‖ + C₂ * Real.exp (-(Y - Y₀)) := add_comm _ _
    have hterm1 : ‖star r₀ * uhpPairY ν γ₁ γ₂ x Y‖ ≤
        C₁ * Real.exp (-(Y - Y₀)) * (‖B * (1 - s)‖ + C₂ * Real.exp (-(Y - Y₀))) := by
      rw [norm_mul, norm_star]
      exact mul_le_mul hr0 hvy_le (norm_nonneg _) (by positivity)
    have hterm2 : ‖star (uhpFourierCoeff ν γ₁ γ₂ 0 Y) * r₁‖ ≤
        ‖B‖ * C₂ * Real.exp (-(Y - Y₀)) := by
      rw [norm_mul, norm_star]
      exact (mul_le_mul hc0_le hr1 (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    calc ‖star (uhpPairFun ν γ₁ γ₂ x Y) * uhpPairY ν γ₁ γ₂ x Y‖
        ≤ ‖star r₀ * uhpPairY ν γ₁ γ₂ x Y + star (uhpFourierCoeff ν γ₁ γ₂ 0 Y) * r₁‖ +
            ‖star (uhpFourierCoeff ν γ₁ γ₂ 0 Y) * uhpFourierCoeffY ν γ₁ γ₂ 0 Y‖ := by
          rw [hid]; exact norm_add_le _ _
      _ ≤ (‖star r₀ * uhpPairY ν γ₁ γ₂ x Y‖ + ‖star (uhpFourierCoeff ν γ₁ γ₂ 0 Y) * r₁‖) +
            ‖B‖ * ‖B * (1 - s)‖ * Y ^ (-σ) := add_le_add (norm_add_le _ _) hc_prod_le
      _ ≤ err Y := add_le_add (add_le_add hterm1 hterm2) le_rfl
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rwa [show |(1 / 2 : ℝ) - (-1 / 2 : ℝ)| = 1 by norm_num, mul_one] at hnorm

private lemma domFD_normSq_eq_zero {v vx vy : ℝ → ℝ → ℂ} {lam : ℂ}
    (hlam : lam.re < 0 ∨ lam.im ≠ 0)
    (hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) ((Set.univ : Set ℝ) ×ˢ Set.Ioi 0))
    (hvx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ vx p.1 p.2) ((Set.univ : Set ℝ) ×ˢ Set.Ioi 0))
    (hvy_cont : ContinuousOn (fun p : ℝ × ℝ ↦ vy p.1 p.2) ((Set.univ : Set ℝ) ×ˢ Set.Ioi 0))
    (hgreen : ∀ {Y : ℝ}, 1 < Y →
      ∫ p in domFD Y,
          (((‖vx p.1 p.2‖ ^ 2 + ‖vy p.1 p.2‖ ^ 2 : ℝ) : ℂ) -
            (lam / (p.2 : ℂ) ^ 2) * ((‖v p.1 p.2‖ ^ 2 : ℝ) : ℂ)) =
        ∫ x in (-1 / 2 : ℝ)..(1 / 2), star (v x Y) * vy x Y)
    (htop_tend : Tendsto (fun Y : ℝ ↦ ∫ x in (-1 / 2 : ℝ)..(1 / 2), star (v x Y) * vy x Y)
      atTop (nhds 0)) :
    ∀ {Y₁ : ℝ}, 1 < Y₁ → ∫ p in domFD Y₁, ‖v p.1 p.2‖ ^ 2 / p.2 ^ 2 = 0 := by
  intro Y₁ hY₁
  let f_real : ℝ × ℝ → ℝ := fun p ↦ ‖v p.1 p.2‖ ^ 2 / p.2 ^ 2
  let s₀ : ℝ := Real.sqrt 3 / 2
  have hs₀ : 0 < s₀ := by positivity
  let box : ℝ → Set (ℝ × ℝ) := fun Y ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc s₀ Y
  have hsub_box : ∀ Y : ℝ, domFD Y ⊆ box Y := fun Y _ hp ↦
    ⟨hp.1, (arcH_bounds hp.1).1.trans hp.2.1, hp.2.2⟩
  have hbox_sub : ∀ Y : ℝ, box Y ⊆ (Set.univ : Set ℝ) ×ˢ Set.Ioi 0 := fun Y _ hp ↦
    ⟨trivial, lt_of_lt_of_le hs₀ hp.2.1⟩
  have hdom_int : ∀ {Y : ℝ}, 1 < Y → IntegrableOn f_real (domFD Y) := fun {Y} _ ↦ by
    have hf_cont : ContinuousOn f_real ((Set.univ : Set ℝ) ×ˢ Set.Ioi 0) :=
      (hv_cont.norm.pow 2).div (continuous_snd.continuousOn.pow 2)
        fun p hp ↦ pow_ne_zero 2 (Set.mem_Ioi.mp hp.2).ne'
    exact ((hf_cont.mono (hbox_sub Y)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (hsub_box Y)
  have hgrad_int : ∀ {Y : ℝ}, 1 < Y →
      IntegrableOn (fun p : ℝ × ℝ ↦ ‖vx p.1 p.2‖ ^ 2 + ‖vy p.1 p.2‖ ^ 2) (domFD Y) :=
    fun {Y} _ ↦ by
    have hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ‖vx p.1 p.2‖ ^ 2 + ‖vy p.1 p.2‖ ^ 2)
        ((Set.univ : Set ℝ) ×ˢ Set.Ioi 0) := (hvx_cont.norm.pow 2).add (hvy_cont.norm.pow 2)
    exact ((hg_cont.mono (hbox_sub Y)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (hsub_box Y)
  have hfull_int : ∀ {Y : ℝ}, 1 < Y → IntegrableOn (fun p : ℝ × ℝ ↦
      (((‖vx p.1 p.2‖ ^ 2 + ‖vy p.1 p.2‖ ^ 2 : ℝ) : ℂ) -
        (lam / (p.2 : ℂ) ^ 2) * ((‖v p.1 p.2‖ ^ 2 : ℝ) : ℂ))) (domFD Y) := fun {Y} hY ↦ by
    have h1 := Complex.ofRealCLM.integrable_comp (hgrad_int hY)
    have h2 : IntegrableOn (fun p : ℝ × ℝ ↦ lam * ((f_real p : ℝ) : ℂ)) (domFD Y) :=
      (Complex.ofRealCLM.integrable_comp (hdom_int hY)).const_mul lam
    have heq : (fun p : ℝ × ℝ ↦ lam * ((f_real p : ℝ) : ℂ)) =
        fun p : ℝ × ℝ ↦ (lam / (p.2 : ℂ) ^ 2) * ((‖v p.1 p.2‖ ^ 2 : ℝ) : ℂ) := by
      ext p; dsimp [f_real]; push_cast; ring
    rw [heq] at h2
    exact h1.sub h2
  have hmono : ∀ {Y : ℝ}, Y₁ ≤ Y → 1 < Y →
      ∫ p in domFD Y₁, f_real p ≤ ∫ p in domFD Y, f_real p := fun hY₁Y hY ↦
    setIntegral_mono_set (hdom_int hY) (Eventually.of_forall fun p ↦ by dsimp [f_real]; positivity)
      (Eventually.of_forall fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.trans hY₁Y⟩)
  have hnn : 0 ≤ ∫ p in domFD Y₁, f_real p :=
    setIntegral_nonneg (measurableSet_domFD Y₁) fun _ _ ↦ by dsimp [f_real]; positivity
  rcases hlam with hre_neg | him_ne
  · have hlam_neg : 0 < -lam.re := neg_pos.mpr hre_neg
    have hre_tend : Tendsto (fun Y : ℝ ↦ (-lam.re) * ∫ p in domFD Y, f_real p) atTop (nhds 0) := by
      have htop_re : Tendsto (fun Y : ℝ ↦
          (∫ x in (-1 / 2 : ℝ)..(1 / 2), star (v x Y) * vy x Y).re) atTop (nhds 0) := by
        simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp htop_tend
      have hle_ev : ∀ᶠ Y in atTop,
          (-lam.re) * ∫ p in domFD Y, f_real p ≤
            (∫ x in (-1 / 2 : ℝ)..(1 / 2), star (v x Y) * vy x Y).re := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
        rw [← hgreen hY]
        have hcomm := (Complex.reCLM.integral_comp_comm (hfull_int hY)).symm
        change _ ≤ Complex.reCLM _
        rw [hcomm]
        have h_eq_re : (fun p : ℝ × ℝ ↦ Complex.reCLM
            (((‖vx p.1 p.2‖ ^ 2 + ‖vy p.1 p.2‖ ^ 2 : ℝ) : ℂ) -
              (lam / (p.2 : ℂ) ^ 2) * ((‖v p.1 p.2‖ ^ 2 : ℝ) : ℂ))) =
            fun p : ℝ × ℝ ↦
              ‖vx p.1 p.2‖ ^ 2 + ‖vy p.1 p.2‖ ^ 2 + (-lam.re) * f_real p := by
          ext p
          have hsq : ((p.2 : ℂ) ^ 2) = ((p.2 ^ 2 : ℝ) : ℂ) := by push_cast; ring
          simp only [Complex.reCLM_apply, Complex.sub_re, Complex.ofReal_re, hsq,
            Complex.mul_re, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_im,
            mul_zero, sub_zero, f_real]
          ring
        rw [h_eq_re, integral_add (hgrad_int hY) ((hdom_int hY).const_mul (-lam.re)),
          integral_const_mul]
        have hg0 : 0 ≤ ∫ p in domFD Y, ‖vx p.1 p.2‖ ^ 2 + ‖vy p.1 p.2‖ ^ 2 :=
          setIntegral_nonneg (measurableSet_domFD Y) fun _ _ ↦ by positivity
        linarith
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop_re ?_ hle_ev
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
      exact mul_nonneg hlam_neg.le
        (setIntegral_nonneg (measurableSet_domFD Y) fun _ _ ↦ by dsimp [f_real]; positivity)
    have hle_const : (-lam.re) * ∫ p in domFD Y₁, f_real p ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hre_tend ?_
      filter_upwards [eventually_ge_atTop (max Y₁ 2)] with Y hY
      exact mul_le_mul_of_nonneg_left
        (hmono ((le_max_left _ _).trans hY) (by linarith [le_max_right Y₁ 2])) hlam_neg.le
    nlinarith
  · have hpos_im : 0 < |lam.im| := abs_pos.mpr him_ne
    have him_tend : Tendsto (fun Y : ℝ ↦ |lam.im| * ∫ p in domFD Y, f_real p) atTop (nhds 0) := by
      have htop_im : Tendsto (fun Y : ℝ ↦
          ‖(∫ x in (-1 / 2 : ℝ)..(1 / 2), star (v x Y) * vy x Y).im‖) atTop (nhds 0) := by
        simpa [Function.comp_def] using
          (continuous_norm.comp Complex.continuous_im).continuousAt.tendsto.comp htop_tend
      have heq_ev : ∀ᶠ Y in atTop,
          |lam.im| * ∫ p in domFD Y, f_real p =
            ‖(∫ x in (-1 / 2 : ℝ)..(1 / 2), star (v x Y) * vy x Y).im‖ := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
        rw [← hgreen hY]
        have hcomm := (Complex.imCLM.integral_comp_comm (hfull_int hY)).symm
        change _ = ‖Complex.imCLM _‖
        rw [hcomm]
        have h_eq_im : (fun p : ℝ × ℝ ↦ Complex.imCLM
            (((‖vx p.1 p.2‖ ^ 2 + ‖vy p.1 p.2‖ ^ 2 : ℝ) : ℂ) -
              (lam / (p.2 : ℂ) ^ 2) * ((‖v p.1 p.2‖ ^ 2 : ℝ) : ℂ))) =
            fun p : ℝ × ℝ ↦ (-lam.im) * f_real p := by
          ext p
          have hsq : ((p.2 : ℂ) ^ 2) = ((p.2 ^ 2 : ℝ) : ℂ) := by push_cast; ring
          simp only [Complex.imCLM_apply, Complex.sub_im, Complex.ofReal_im, zero_sub, hsq,
            Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re,
            mul_zero, f_real]
          ring
        rw [h_eq_im, integral_const_mul, Real.norm_eq_abs, abs_mul, abs_neg]
        have hY0 : 0 ≤ ∫ p in domFD Y, f_real p :=
          setIntegral_nonneg (measurableSet_domFD Y) fun _ _ ↦ by dsimp [f_real]; positivity
        rw [abs_of_nonneg hY0]
      exact htop_im.congr' (EventuallyEq.symm heq_ev)
    have hle_const : |lam.im| * ∫ p in domFD Y₁, f_real p ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds him_tend ?_
      filter_upwards [eventually_ge_atTop (max Y₁ 2)] with Y hY
      exact mul_le_mul_of_nonneg_left
        (hmono ((le_max_left _ _).trans hY) (by linarith [le_max_right Y₁ 2])) hpos_im.le
    nlinarith

private lemma fd_vanishes_of_domFD_zero {v : ℝ → ℝ → ℂ}
    (hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) ((Set.univ : Set ℝ) ×ˢ Set.Ioi 0))
    (hdom_zero : ∀ {Y₁ : ℝ}, 1 < Y₁ → ∫ p in domFD Y₁, ‖v p.1 p.2‖ ^ 2 / p.2 ^ 2 = 0) :
    ∀ τ ∈ (ModularGroup.fd : Set UpperHalfPlane), v τ.re τ.im = 0 := by
  have hfdo_zero : ∀ τ ∈ (ModularGroup.fdo : Set UpperHalfPlane), v τ.re τ.im = 0 := by
    intro τ hτ
    let Y₁ : ℝ := max τ.im 2 + 1
    have hY₁ : 1 < Y₁ := by linarith [le_max_right τ.im 2]
    have hτ_im : 0 < τ.im := τ.im_pos
    have hτ_norm : 1 < τ.re ^ 2 + τ.im ^ 2 := by
      simpa [Complex.normSq_apply, ← sq] using hτ.1
    have hτ_re : |τ.re| < 1 / 2 := hτ.2
    let V : Set (ℝ × ℝ) :=
      { p : ℝ × ℝ | 0 < p.2 ∧ 1 < p.1 ^ 2 + p.2 ^ 2 ∧ |p.1| < 1 / 2 ∧ p.2 < Y₁ }
    have hV_open : IsOpen V := by
      have hV_eq : V = { p : ℝ × ℝ | 0 < p.2 } ∩ { p : ℝ × ℝ | 1 < p.1 ^ 2 + p.2 ^ 2 } ∩
          { p : ℝ × ℝ | |p.1| < 1 / 2 } ∩ { p : ℝ × ℝ | p.2 < Y₁ } := by
        ext p; simp [V, and_assoc]
      rw [hV_eq]
      exact (((isOpen_Ioi.preimage continuous_snd).inter
        (isOpen_Ioi.preimage ((continuous_fst.pow 2).add (continuous_snd.pow 2)))).inter
        (isOpen_Iio.preimage (continuous_abs.comp continuous_fst))).inter
        (isOpen_Iio.preimage continuous_snd)
    have hV_sub : V ⊆ domFD Y₁ := fun p hp ↦ by
      have hx : p.1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
        ⟨by linarith [(abs_lt.mp hp.2.2.1).1], by linarith [(abs_lt.mp hp.2.2.1).2]⟩
      refine ⟨hx, Real.sqrt_le_iff.mpr ⟨hp.1.le, by linarith [hp.2.1]⟩, hp.2.2.2.le⟩
    have hτ_mem : (τ.re, τ.im) ∈ V :=
      ⟨hτ_im, hτ_norm, hτ_re, by linarith [le_max_left τ.im 2]⟩
    by_contra hne
    let f_real : ℝ × ℝ → ℝ := fun p ↦ ‖v p.1 p.2‖ ^ 2 / p.2 ^ 2
    have hf_cont : ContinuousOn f_real ((Set.univ : Set ℝ) ×ˢ Set.Ioi 0) :=
      (hv_cont.norm.pow 2).div (continuous_snd.continuousOn.pow 2)
        fun p hp ↦ pow_ne_zero 2 (Set.mem_Ioi.mp hp.2).ne'
    have hpos_val : 0 < f_real (τ.re, τ.im) :=
      div_pos (sq_pos_of_pos (norm_pos_iff.mpr hne)) (sq_pos_of_pos hτ_im)
    let c₀ : ℝ := f_real (τ.re, τ.im) / 2
    have hc₀ : 0 < c₀ := half_pos hpos_val
    have hV_uv : V ⊆ (Set.univ : Set ℝ) ×ˢ Set.Ioi 0 := fun _ hp ↦ ⟨trivial, hp.1⟩
    have hcont_at : ContinuousAt f_real (τ.re, τ.im) :=
      (hf_cont.mono hV_uv).continuousAt (hV_open.mem_nhds hτ_mem)
    obtain ⟨U, hU_sub_V, hU_open, hU_mem, hU_gt⟩ :
        ∃ U : Set (ℝ × ℝ), U ⊆ V ∧ IsOpen U ∧ (τ.re, τ.im) ∈ U ∧ ∀ p ∈ U, c₀ < f_real p := by
      have hev : ∀ᶠ p in 𝓝 (τ.re, τ.im), c₀ < f_real p :=
        hcont_at.eventually (Ioi_mem_nhds (by dsimp [c₀]; linarith))
      rw [Filter.eventually_iff_exists_mem] at hev
      obtain ⟨W, hW_nhds, hW_gt⟩ := hev
      rw [mem_nhds_iff] at hW_nhds
      obtain ⟨U₀, hU₀_W, hU₀_open, hU₀_mem⟩ := hW_nhds
      exact ⟨U₀ ∩ V, Set.inter_subset_right, hU₀_open.inter hV_open, ⟨hU₀_mem, hτ_mem⟩,
        fun p hp ↦ hW_gt p (hU₀_W hp.1)⟩
    let s₀ : ℝ := Real.sqrt 3 / 2
    have hs₀ : 0 < s₀ := by positivity
    let box : Set (ℝ × ℝ) := Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc s₀ Y₁
    have hbox : domFD Y₁ ⊆ box := fun _ hp ↦ ⟨hp.1, (arcH_bounds hp.1).1.trans hp.2.1, hp.2.2⟩
    have hbox_sub : box ⊆ (Set.univ : Set ℝ) ×ˢ Set.Ioi 0 :=
      fun _ hp ↦ ⟨trivial, lt_of_lt_of_le hs₀ hp.2.1⟩
    have hdom_int : IntegrableOn f_real (domFD Y₁) :=
      ((hf_cont.mono hbox_sub).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set hbox
    have hU_sub_dom : U ⊆ domFD Y₁ := hU_sub_V.trans hV_sub
    have hU_int : IntegrableOn f_real U := hdom_int.mono_set hU_sub_dom
    have hlt_top : volume U < ⊤ :=
      lt_of_le_of_lt (measure_mono (hU_sub_dom.trans hbox))
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    have hU_meas_pos : 0 < (volume U).toReal :=
      ENNReal.toReal_pos (hU_open.measure_pos volume ⟨_, hU_mem⟩).ne' hlt_top.ne
    have hcU_int : IntegrableOn (fun _ : ℝ × ℝ ↦ c₀) U := integrableOn_const (hs := hlt_top.ne)
    have hlow : c₀ * (volume U).toReal ≤ ∫ p in U, f_real p := by
      calc c₀ * (volume U).toReal
          = ∫ _ in U, c₀ := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
        _ ≤ ∫ p in U, f_real p :=
            setIntegral_mono_on hcU_int hU_int hU_open.measurableSet fun p hp ↦ (hU_gt p hp).le
    have hmid : ∫ p in U, f_real p ≤ ∫ p in domFD Y₁, f_real p :=
      setIntegral_mono_set hdom_int (Eventually.of_forall fun p ↦ by dsimp [f_real]; positivity)
        (Eventually.of_forall fun _ hp ↦ hU_sub_dom hp)
    have h0 := hdom_zero hY₁
    linarith [mul_pos hc₀ hU_meas_pos]
  let φ : UpperHalfPlane → ℂ := fun τ ↦ v τ.re τ.im
  have hφ_cont : Continuous φ :=
    hv_cont.comp_continuous
      ((Complex.continuous_re.comp UpperHalfPlane.continuous_coe).prodMk
        (Complex.continuous_im.comp UpperHalfPlane.continuous_coe))
      fun τ ↦ ⟨trivial, τ.im_pos⟩
  have hclosed : IsClosed (φ ⁻¹' {0}) := isClosed_singleton.preimage hφ_cont
  have hsub : (ModularGroup.fd : Set UpperHalfPlane) ⊆ φ ⁻¹' {0} := by
    rw [ModularGroup.fd_eq_closure_fdo]
    exact hclosed.closure_subset_iff.mpr fun τ hτ ↦ by simpa [φ] using hfdo_zero τ hτ
  intro τ hτ
  exact Set.mem_singleton_iff.mp (hsub hτ)

/-- **Zero-leading spectral uniqueness step (`HBGL2Qv2.tex:1119-1142`)**: if `1 < (γ₁ - γ₂).im`
and a finite-order `GL₂(ℤ)`-invariant linear functional `ν` on `IsSmoothPrincipalSeries γ₁ γ₂`
has zero leading Eisenstein term (`A = 0`, so `uhpFourierCoeff ν γ₁ γ₂ 0 y = B * y ^ (1 - s_E)`),
then `ν F = 0` for all `F ∈ IsSmoothPrincipalSeries γ₁ γ₂`. -/
theorem nu_eq_zero_of_zero_leading {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im) {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν)
    (hν_inv : ∀ {F : GL (Fin 2) ℝ → ℂ}, IsSmoothPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
      ν (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = ν F)
    (B : ℂ) (hzero : ∀ {y : ℝ}, 0 < y →
      uhpFourierCoeff ν γ₁ γ₂ 0 y = B * (y : ℂ) ^ (1 - sEisenstein γ₁ γ₂)) :
    ∀ {F : GL (Fin 2) ℝ → ℂ}, IsSmoothPrincipalSeries γ₁ γ₂ F → ν F = 0 := by
  set s : ℂ := sEisenstein γ₁ γ₂
  set lam : ℂ := s * (1 - s)
  set α : ℝ := (γ₁ - γ₂).re
  set σ : ℝ := (γ₁ - γ₂).im
  have hσ_pos : 0 < σ := lt_trans zero_lt_one hγ
  have hs_re : s.re = (1 + σ) / 2 := sEisenstein_re γ₁ γ₂
  have hs_im : s.im = -α / 2 := by
    have : γ₂ - γ₁ = -((α : ℂ) + (σ : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp [α, σ]
    change ((Complex.I * (γ₂ - γ₁) + 1) / 2).im = -α / 2
    rw [this]; simp
  have h1s_re : (1 - s).re = (1 - σ) / 2 := by simp [hs_re]; ring
  have h1s_im : (1 - s).im = α / 2 := by simp [hs_im]; ring
  have hlam_re : lam.re = (1 - σ ^ 2 + α ^ 2) / 4 := by
    dsimp [lam]; rw [Complex.mul_re, hs_re, hs_im, h1s_re, h1s_im]; ring
  have hlam_im : lam.im = α * σ / 2 := by
    dsimp [lam]; rw [Complex.mul_im, hs_re, hs_im, h1s_re, h1s_im]; ring
  have hlam_sign : lam.re < 0 ∨ lam.im ≠ 0 := by
    by_cases hα : α = 0
    · left; rw [hlam_re, hα]; nlinarith
    · right; rw [hlam_im]; exact div_ne_zero (mul_ne_zero hα hσ_pos.ne') two_ne_zero
  have hgreen : ∀ {Y : ℝ}, 1 < Y →
      ∫ p in domFD Y,
          (((‖uhpPairX ν γ₁ γ₂ p.1 p.2‖ ^ 2 + ‖uhpPairY ν γ₁ γ₂ p.1 p.2‖ ^ 2 : ℝ) : ℂ) -
            (lam / (p.2 : ℂ) ^ 2) * ((‖uhpPairFun ν γ₁ γ₂ p.1 p.2‖ ^ 2 : ℝ) : ℂ)) =
        ∫ x in (-1 / 2 : ℝ)..(1 / 2),
          star (uhpPairFun ν γ₁ γ₂ x Y) * uhpPairY ν γ₁ γ₂ x Y := fun {Y} hY ↦
    greens_identity_domain hY (uhpPairFun_continuousOn hν_add hν_smul hν_bd)
      (uhpPairX_continuousOn hν_add hν_smul hν_bd)
      (uhpPairXX_continuousOn hν_add hν_smul hν_bd)
      (uhpPairY_continuousOn hν_add hν_smul hν_bd)
      (uhpPairYY_continuousOn hν_add hν_smul hν_bd)
      (fun x _ hy ↦ uhpPair_hasDerivAt_x hν_add hν_smul hν_bd x hy)
      (fun x _ hy ↦ uhpPairX_hasDerivAt_x hν_add hν_smul hν_bd x hy)
      (fun x _ hy ↦ uhpPair_hasDerivAt_y hν_add hν_smul hν_bd x hy)
      (fun x _ hy ↦ uhpPairY_hasDerivAt_y hν_add hν_smul hν_bd x hy)
      (fun x _ hy ↦ uhpPairFun_add_one hν_inv x hy)
      (fun x _ hy ↦ uhpPairX_add_one hν_add hν_smul hν_bd hν_inv x hy)
      (fun {_ _} hy hcirc ↦ uhpPair_unitCircle_normal hν_add hν_smul hν_bd hν_inv hy hcirc)
      (fun x _ hy ↦ uhpPair_laplacian hν_add hν_smul x hy)
  have hdom_zero : ∀ {Y₁ : ℝ}, 1 < Y₁ →
      ∫ p in domFD Y₁, ‖uhpPairFun ν γ₁ γ₂ p.1 p.2‖ ^ 2 / p.2 ^ 2 = 0 :=
    domFD_normSq_eq_zero hlam_sign (uhpPairFun_continuousOn hν_add hν_smul hν_bd)
      (uhpPairX_continuousOn hν_add hν_smul hν_bd)
      (uhpPairY_continuousOn hν_add hν_smul hν_bd) hgreen
      (top_boundary_tendsto_zero hγ hν_add hν_smul hν_bd hν_inv B hzero)
  have hfd_zero : ∀ τ ∈ (ModularGroup.fd : Set UpperHalfPlane),
      uhpPairFun ν γ₁ γ₂ τ.re τ.im = 0 :=
    fd_vanishes_of_domFD_zero (uhpPairFun_continuousOn hν_add hν_smul hν_bd) hdom_zero
  have huhp_zero : ∀ x : ℝ, ∀ {y : ℝ}, 0 < y → uhpPairFun ν γ₁ γ₂ x y = 0 := by
    intro x y hy
    let τ : UpperHalfPlane := ⟨⟨x, y⟩, hy⟩
    obtain ⟨γ, hγ_fd⟩ := ModularGroup.exists_smul_mem_fd τ
    rw [← uhpPairFun_sl2Z_mul hν_inv γ hy]
    exact hfd_zero (γ • τ) hγ_fd
  have hsph_zero : ∀ h : GL (Fin 2) ℝ, ν (fun g ↦ sphericalInduced γ₁ γ₂ (g * h)) = 0 := fun h ↦ by
    obtain ⟨a, x, y, hy, heq⟩ := sphericalInduced_right_eq_scalar_mul_uhpGL γ₁ γ₂ h
    rw [heq]; change ν (a • uhpSpherical γ₁ γ₂ x y) = 0
    have hv0 : ν (uhpSpherical γ₁ γ₂ x y) = 0 := by
      change uhpPairFun ν γ₁ γ₂ x y = 0; exact huhp_zero x hy
    rw [hν_smul a (isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ x y), hv0, mul_zero]
  exact fun {F} hF ↦ smoothPS_eq_zero_of_orthogonal_translates hγ hν_add hν_smul hν_bd hsph_zero hF

end HeckeBaxter
end Papers.arxiv_2507_09979
