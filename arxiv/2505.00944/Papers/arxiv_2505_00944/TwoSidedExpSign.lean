/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Melbourne, Michael Roysdon, Colin
   Tang, Tomasz Tkocz, "From simplex slicing to sharp reverse Hölder inequalities",
   arXiv:2505.00944v2, https://arxiv.org/abs/2505.00944v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SignRegularity.CrossingInequalities
public import PaperLib.Probability.Distributions.TwoSidedExponential.HalfLine
public import Papers.arxiv_2505_00944.LogConcaveMoments
public import Papers.arxiv_2505_00944.TwoSidedExpParams
import PaperLib.InformationTheory.Renyi.LogConcave
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Half-Line Convex Comparison and Sign-Pattern Reduction (`lm:reduction`)

This module proves the sign-change analysis of `twoSidedExpPDFReal a b - f` on `[-(a - b), ∞)`
and `(-∞, 0)` and establishes Lemma `lm:reduction` (`\eqref{eq:sup-two-slopes}`): for every
centered log-concave random variable `X` matched with `X_{a,b}` and every `ψ : ℝ → ℝ` convex on
`(0, ∞)` (or `(-∞, 0)`) and vanishing outside, `E[ψ(X / E|X|)] ≤ E[ψ(X_{a,b} / E|X_{a,b}|)]`.

## Main declarations

- **Log-concavity sign-crossing infrastructure**: `twoSidedExp_signPattern_of_ge`,
  `integral_convex_Ioi_nonneg_of_twoSignChanges`.
- **Half-line convex reduction (`lm:reduction`, `\eqref{eq:sup-two-slopes}`)**:
  `integral_convex_Ioi_le_twoSidedExp_density`, `integral_convex_Ioi_le_twoSidedExp`,
  `integral_convex_Iio_le_twoSidedExp`.

## Source correspondence

- `simplex-slicing.tex`, Section 2.3 (Lemma `\label{lm:reduction}`,
  `\eqref{eq:sup-two-slopes}`, Figure `\label{fig:f-g}` at lines 396–432).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_00944

private lemma measurable_abs_real_red : Measurable (abs : ℝ → ℝ) := by fun_prop

/-! ### Section 1: Convexity Crossing and Sign-Pattern Analysis of `g_{a,b} - f` -/

/-- If `ψ : ℝ → ℝ` is convex on `Ioi 0` and `h : ℝ → ℝ` has vanishing zeroth and first moments on
`Ioi 0` with sign pattern `(0+, 0-, 0+)` at `0 < x₁ < x₂`, then `0 ≤ ∫_{Ioi 0} ψ x * h x dx`. -/
theorem integral_convex_Ioi_nonneg_of_twoSignChanges {ψ h : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ioi 0) ψ) (hInt0 : IntegrableOn h (Ioi 0))
    (hInt1 : IntegrableOn (fun x ↦ x * h x) (Ioi 0))
    (hIntψ : IntegrableOn (fun x ↦ ψ x * h x) (Ioi 0))
    (hz0 : ∫ x in Ioi 0, h x = 0) (hz1 : ∫ x in Ioi 0, x * h x = 0)
    {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    (hpos1 : ∀ x ∈ Ioo 0 x₁, 0 ≤ h x)
    (hneg : ∀ x ∈ Ioo x₁ x₂, h x ≤ 0)
    (hpos2 : ∀ x ∈ Ioi x₂, 0 ≤ h x) :
    0 ≤ ∫ x in Ioi 0, ψ x * h x := by
  have hdx_pos : 0 < x₂ - x₁ := sub_pos.mpr hx₁₂
  let lam : ℝ := (ψ x₂ - ψ x₁) / (x₂ - x₁)
  let mu : ℝ := ψ x₁ - lam * x₁
  have hx₁_mem : x₁ ∈ Ioi (0 : ℝ) := hx₁
  have hx₂_mem : x₂ ∈ Ioi (0 : ℝ) := hx₁.trans hx₁₂
  have hpt : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ (ψ x - (lam * x + mu)) * h x := by
    intro x hx
    have hlin : (x₂ - x₁) * (ψ x - (lam * x + mu)) =
        (x₂ - x₁) * ψ x - (x₂ - x) * ψ x₁ - (x - x₁) * ψ x₂ := by
      simp only [lam, mu]
      field_simp [hdx_pos.ne']
      ring
    rcases lt_trichotomy x x₁ with ht1 | rfl | ht1
    · have hdt_pos : 0 < x₂ - x := by linarith
      have ha_nn : 0 ≤ (x₂ - x₁) / (x₂ - x) := div_nonneg hdx_pos.le hdt_pos.le
      have hb_nn : 0 ≤ (x₁ - x) / (x₂ - x) := div_nonneg (sub_pos.mpr ht1).le hdt_pos.le
      have hab : (x₂ - x₁) / (x₂ - x) + (x₁ - x) / (x₂ - x) = 1 := by
        field_simp [hdt_pos.ne']; ring
      have hcomb : ((x₂ - x₁) / (x₂ - x)) • x + ((x₁ - x) / (x₂ - x)) • x₂ = x₁ := by
        simp only [smul_eq_mul]; field_simp [hdt_pos.ne']; ring
      have hc := hconv.2 hx hx₂_mem ha_nn hb_nn hab
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
      have hmul := mul_le_mul_of_nonneg_left hc hdt_pos.le
      have hmul_eq :
          (x₂ - x) * (((x₂ - x₁) / (x₂ - x)) * ψ x + ((x₁ - x) / (x₂ - x)) * ψ x₂) =
            (x₂ - x₁) * ψ x + (x₁ - x) * ψ x₂ := by
        field_simp [hdt_pos.ne']
      rw [hmul_eq] at hmul
      have hdiff_nn : 0 ≤ ψ x - (lam * x + mu) := by nlinarith
      exact mul_nonneg hdiff_nn (hpos1 x ⟨hx, ht1⟩)
    · have hzero : ψ x - (lam * x + mu) = 0 := by simp [mu]
      rw [hzero, zero_mul]
    · rcases lt_trichotomy x x₂ with ht2 | ht2 | ht2
      · have ha_nn : 0 ≤ (x₂ - x) / (x₂ - x₁) := div_nonneg (sub_pos.mpr ht2).le hdx_pos.le
        have hb_nn : 0 ≤ (x - x₁) / (x₂ - x₁) := div_nonneg (sub_pos.mpr ht1).le hdx_pos.le
        have hab : (x₂ - x) / (x₂ - x₁) + (x - x₁) / (x₂ - x₁) = 1 := by
          field_simp [hdx_pos.ne']; ring
        have hcomb : ((x₂ - x) / (x₂ - x₁)) • x₁ + ((x - x₁) / (x₂ - x₁)) • x₂ = x := by
          simp only [smul_eq_mul]; field_simp [hdx_pos.ne']; ring
        have hc := hconv.2 hx₁_mem hx₂_mem ha_nn hb_nn hab
        rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
        have hmul := mul_le_mul_of_nonneg_left hc hdx_pos.le
        have hmul_eq :
            (x₂ - x₁) * (((x₂ - x) / (x₂ - x₁)) * ψ x₁ + ((x - x₁) / (x₂ - x₁)) * ψ x₂) =
              (x₂ - x) * ψ x₁ + (x - x₁) * ψ x₂ := by
          field_simp [hdx_pos.ne']
        rw [hmul_eq] at hmul
        have hdiff_np : ψ x - (lam * x + mu) ≤ 0 := by nlinarith
        exact mul_nonneg_of_nonpos_of_nonpos hdiff_np (hneg x ⟨ht1, ht2⟩)
      · subst ht2
        have hzero : ψ x - (lam * x + mu) = 0 := by
          simp only [lam, mu]; field_simp [hdx_pos.ne']; ring
        rw [hzero, zero_mul]
      · have hdt_pos : 0 < x - x₁ := by linarith
        have ha_nn : 0 ≤ (x - x₂) / (x - x₁) := div_nonneg (sub_pos.mpr ht2).le hdt_pos.le
        have hb_nn : 0 ≤ (x₂ - x₁) / (x - x₁) := div_nonneg hdx_pos.le hdt_pos.le
        have hab : (x - x₂) / (x - x₁) + (x₂ - x₁) / (x - x₁) = 1 := by
          field_simp [hdt_pos.ne']; ring
        have hcomb : ((x - x₂) / (x - x₁)) • x₁ + ((x₂ - x₁) / (x - x₁)) • x = x₂ := by
          simp only [smul_eq_mul]; field_simp [hdt_pos.ne']; ring
        have hc := hconv.2 hx₁_mem hx ha_nn hb_nn hab
        rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
        have hmul := mul_le_mul_of_nonneg_left hc hdt_pos.le
        have hmul_eq :
            (x - x₁) * (((x - x₂) / (x - x₁)) * ψ x₁ + ((x₂ - x₁) / (x - x₁)) * ψ x) =
              (x - x₂) * ψ x₁ + (x₂ - x₁) * ψ x := by
          field_simp [hdt_pos.ne']
        rw [hmul_eq] at hmul
        have hdiff_nn : 0 ≤ ψ x - (lam * x + mu) := by nlinarith
        exact mul_nonneg hdiff_nn (hpos2 x ht2)
  have heq_fun : (fun x ↦ (ψ x - (lam * x + mu)) * h x) =
      fun x ↦ ψ x * h x - (lam * (x * h x) + mu * h x) := by ext x; ring
  have hInt_lin : IntegrableOn (fun x ↦ lam * (x * h x) + mu * h x) (Ioi 0) :=
    (hInt1.const_mul lam).fun_add (hInt0.const_mul mu)
  have hnn : 0 ≤ ∫ x in Ioi 0, (ψ x - (lam * x + mu)) * h x :=
    setIntegral_nonneg measurableSet_Ioi hpt
  rw [heq_fun, integral_sub hIntψ hInt_lin,
    integral_add (hInt1.const_mul lam) (hInt0.const_mul mu),
    integral_const_mul, integral_const_mul, hz1, hz0] at hnn
  linarith

private lemma concave_pos_on_Ioo_of_nonneg_ends {φ : ℝ → ℝ} {S : Set ℝ} {u v : ℝ}
    (hconc : ConcaveOn ℝ S φ) (hu : u ∈ S) (hv : v ∈ S) (huv : u < v)
    (hφu : 0 ≤ φ u) (hφv : 0 ≤ φ v) : ∀ x ∈ Ioo u v, 0 ≤ φ x := by
  intro x hx
  have hdu : 0 < v - u := sub_pos.mpr huv
  have ha : 0 ≤ (v - x) / (v - u) := div_nonneg (sub_pos.mpr hx.2).le hdu.le
  have hb : 0 ≤ (x - u) / (v - u) := div_nonneg (sub_pos.mpr hx.1).le hdu.le
  have hab : (v - x) / (v - u) + (x - u) / (v - u) = 1 := by field_simp [hdu.ne']; ring
  have hcomb : ((v - x) / (v - u)) • u + ((x - u) / (v - u)) • v = x := by
    simp only [smul_eq_mul]; field_simp [hdu.ne']; ring
  have hc := hconc.2 hu hv ha hb hab
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
  linarith [mul_nonneg ha hφu, mul_nonneg hb hφv]

private lemma concave_sub_positive_ray_of_pos_neg {φ : ℝ → ℝ} {S : Set ℝ}
    (hconc : ConcaveOn ℝ S φ) {u v : ℝ} (hu : u ∈ S) (_hv : v ∈ S) (huv : u < v)
    (hφu : 0 ≤ φ u) (hφv : φ v < 0) : ∀ x ∈ S, v < x → φ x < 0 := by
  intro x hx hvx
  have hdx : 0 < x - u := by linarith
  have ha : 0 < (x - v) / (x - u) := div_pos (sub_pos.mpr hvx) hdx
  have hb : 0 < (v - u) / (x - u) := div_pos (sub_pos.mpr huv) hdx
  have hab : (x - v) / (x - u) + (v - u) / (x - u) = 1 := by field_simp [hdx.ne']; ring
  have hcomb : ((x - v) / (x - u)) • u + ((v - u) / (x - u)) • x = v := by
    simp only [smul_eq_mul]; field_simp [hdx.ne']; ring
  have hc := hconc.2 hu hx ha.le hb.le hab
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
  have hterm : ((v - u) / (x - u)) * φ x < 0 := by nlinarith [mul_nonneg ha.le hφu]
  exact neg_of_mul_neg_right hterm hb.le

private lemma concave_sub_negative_ray_of_neg_pos {φ : ℝ → ℝ} {S : Set ℝ}
    (hconc : ConcaveOn ℝ S φ) {u v : ℝ} (_hu : u ∈ S) (hv : v ∈ S) (huv : u < v)
    (hφu : φ u < 0) (hφv : 0 ≤ φ v) : ∀ x ∈ S, x < u → φ x < 0 := by
  intro x hx hxu
  have hdx : 0 < v - x := by linarith
  have ha : 0 < (v - u) / (v - x) := div_pos (sub_pos.mpr huv) hdx
  have hb : 0 < (u - x) / (v - x) := div_pos (sub_pos.mpr hxu) hdx
  have hab : (v - u) / (v - x) + (u - x) / (v - x) = 1 := by field_simp [hdx.ne']; ring
  have hcomb : ((v - u) / (v - x)) • x + ((u - x) / (v - x)) • v = u := by
    simp only [smul_eq_mul]; field_simp [hdx.ne']; ring
  have hc := hconc.2 hx hv ha.le hb.le hab
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
  have hterm : ((v - u) / (v - x)) * φ x < 0 := by nlinarith [mul_nonneg hb.le hφv]
  exact neg_of_mul_neg_right hterm ha.le

private lemma concave_pos_on_Ioo_of_pos_nonneg {φ : ℝ → ℝ} {S : Set ℝ} {u v : ℝ}
    (hconc : ConcaveOn ℝ S φ) (hu : u ∈ S) (hv : v ∈ S) (huv : u < v)
    (hφu : 0 < φ u) (hφv : 0 ≤ φ v) : ∀ x ∈ Ioo u v, 0 < φ x := by
  intro x hx
  have hdu : 0 < v - u := sub_pos.mpr huv
  have ha : 0 < (v - x) / (v - u) := div_pos (sub_pos.mpr hx.2) hdu
  have hb : 0 ≤ (x - u) / (v - u) := div_nonneg (sub_pos.mpr hx.1).le hdu.le
  have hab : (v - x) / (v - u) + (x - u) / (v - u) = 1 := by field_simp [hdu.ne']; ring
  have hcomb : ((v - x) / (v - u)) • u + ((x - u) / (v - u)) • v = x := by
    simp only [smul_eq_mul]; field_simp [hdu.ne']; ring
  have hc := hconc.2 hu hv ha.le hb hab
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
  linarith [mul_pos ha hφu, mul_nonneg hb hφv]

private lemma concave_pos_on_Ioo_of_nonneg_pos {φ : ℝ → ℝ} {S : Set ℝ} {u v : ℝ}
    (hconc : ConcaveOn ℝ S φ) (hu : u ∈ S) (hv : v ∈ S) (huv : u < v)
    (hφu : 0 ≤ φ u) (hφv : 0 < φ v) : ∀ x ∈ Ioo u v, 0 < φ x := by
  intro x hx
  have hdu : 0 < v - u := sub_pos.mpr huv
  have ha : 0 ≤ (v - x) / (v - u) := div_nonneg (sub_pos.mpr hx.2).le hdu.le
  have hb : 0 < (x - u) / (v - u) := div_pos (sub_pos.mpr hx.1) hdu
  have hab : (v - x) / (v - u) + (x - u) / (v - u) = 1 := by field_simp [hdu.ne']; ring
  have hcomb : ((v - x) / (v - u)) • u + ((x - u) / (v - u)) • v = x := by
    simp only [smul_eq_mul]; field_simp [hdu.ne']; ring
  have hc := hconc.2 hu hv ha hb.le hab
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hc
  linarith [mul_nonneg ha hφu, mul_pos hb hφv]

private lemma support_convex_ray_disjoint {S : Set ℝ} (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S) :
    (∀ y ∈ Ioi (0 : ℝ), y ∉ S → ∀ z > y, z ∉ S) ∧
    (∀ y ∈ Iio (0 : ℝ), y ∉ S → ∀ z < y, z ∉ S) := by
  refine ⟨fun y hy hyS z hyz hzS ↦ hyS ?_, fun y hy hyS z hzy hzS ↦ hyS ?_⟩
  · have hz0 : 0 < z := lt_trans (mem_Ioi.mp hy) hyz
    have ha : 0 ≤ (z - y) / z := div_nonneg (by linarith) hz0.le
    have hb : 0 ≤ y / z := div_nonneg (mem_Ioi.mp hy).le hz0.le
    have hab : (z - y) / z + y / z = 1 := by field_simp [hz0.ne']; ring
    have hcomb : ((z - y) / z) • (0 : ℝ) + (y / z) • z = y := by
      simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hz0.ne']
    exact hcomb ▸ hS h0 hzS ha hb hab
  · have hz0 : z < 0 := lt_trans hzy (mem_Iio.mp hy)
    have ha : 0 ≤ (y - z) / (-z) := div_nonneg (by linarith) (neg_pos.mpr hz0).le
    have hb : 0 ≤ (-y) / (-z) := div_nonneg (neg_nonneg.mpr (mem_Iio.mp hy).le) (neg_pos.mpr hz0).le
    have hab : (y - z) / (-z) + (-y) / (-z) = 1 := by field_simp [hz0.ne]; ring
    have hcomb : ((y - z) / (-z)) • (0 : ℝ) + ((-y) / (-z)) • z = y := by
      simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hz0.ne]
    exact hcomb ▸ hS h0 hzS ha hb hab

private lemma hasWeakSignChanges_one_of_sign {h : ℝ → ℝ} (s₀ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1)
    {c : ℝ} (hc : 0 < c)
    (h1 : ∀ x ∈ Ioo 0 c, 0 ≤ s₀ * h x)
    (h2 : ∀ x ∈ Ioi c, 0 ≤ -s₀ * h x) :
    Real.HasWeakSignChangesOnIoi h 1 s₀ := by
  refine ⟨![c], hs₀, fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij,
    fun i ↦ by fin_cases i; exact hc, fun j x hx ↦ ?_⟩
  fin_cases j
  · have hj0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    rw [hj0, Real.signChangeInterval_succ_zero] at hx
    simpa using h1 x hx
  · have hj1 : (⟨1, by omega⟩ : Fin 2) = Fin.last 1 := rfl
    rw [hj1, Real.signChangeInterval_succ_last] at hx
    have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [hlast] at hx
    simpa [Fin.last] using h2 x hx

private lemma twoSignChanges_on_Ioi_of_concave_from {f : ℝ → ℝ} {c a₀ b₀ : ℝ}
    (hc0 : 0 ≤ c) (hsupp : Function.support f = interior (Function.support f))
    (hf_conv : Convex ℝ (Function.support f)) (h0_mem : (0 : ℝ) ∈ Function.support f)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_cont : ContinuousOn f (Function.support f))
    (hlog_f : ConcaveOn ℝ (Function.support f) (Real.log ∘ f))
    {g : ℝ → ℝ} (hg_eq : ∀ x ≥ c, g x = a₀ * Real.exp (b₀ * x)) (ha₀ : 0 < a₀)
    (h_init : ∀ x ∈ Icc (0 : ℝ) c, f x ≤ g x)
    (hInt0 : IntegrableOn (fun x ↦ g x - f x) (Ioi 0))
    (hInt1 : IntegrableOn (fun x ↦ (g x - f x) * x) (Ioi 0))
    (hz0 : ∫ x in Ioi 0, (g x - f x) = 0) (hz1 : ∫ x in Ioi 0, (g x - f x) * x = 0) :
    (f c ≤ g c) ∧
    ((∀ᵐ x ∂volume.restrict (Ioi 0), g x = f x) ∨
      ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
        (∀ x ∈ Ioo 0 x₁, 0 ≤ g x - f x) ∧
        (∀ x ∈ Ioo x₁ x₂, g x - f x ≤ 0) ∧
        (∀ x ∈ Ioi x₂, 0 ≤ g x - f x)) := by
  let S := Function.support f
  let h : ℝ → ℝ := fun x ↦ g x - f x
  let φ : ℝ → ℝ := fun x ↦ Real.log (f x) - (Real.log a₀ + b₀ * x)
  have hfc_le_gc : f c ≤ g c := h_init c ⟨hc0, le_rfl⟩
  have hS_open : IsOpen S := by
    change IsOpen (Function.support f); rw [hsupp]; exact isOpen_interior
  have hf_pos : ∀ x ∈ S, 0 < f x :=
    fun x hx ↦ lt_of_le_of_ne (hf_nn x) (Ne.symm (Function.mem_support.mp hx))
  have hg_pos : ∀ x ≥ c, 0 < g x := fun x hx ↦ by
    rw [hg_eq x hx]; positivity
  have hlog_g : ∀ x ≥ c, Real.log (g x) = Real.log a₀ + b₀ * x := fun x hx ↦ by
    rw [hg_eq x hx, Real.log_mul ha₀.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hφ_conc : ConcaveOn ℝ S φ := by
    have haff : ConvexOn ℝ univ (fun x : ℝ ↦ Real.log a₀ + b₀ * x) :=
      (convexOn_const _ convex_univ).add ((LinearMap.mul ℝ ℝ b₀).convexOn convex_univ)
    exact hlog_f.sub (haff.subset (subset_univ S) hf_conv)
  have hφ_pos_iff : ∀ x ∈ S, x ≥ c → (0 < φ x ↔ g x < f x) := fun x hxS hxc ↦ by
    have hlog := Real.log_lt_log_iff (hg_pos x hxc) (hf_pos x hxS)
    rw [hlog_g x hxc] at hlog
    simp only [φ]; constructor <;> intro h
    · exact hlog.mp (by linarith)
    · have := hlog.mpr h; linarith
  have hφ_neg_iff : ∀ x ∈ S, x ≥ c → (φ x < 0 ↔ f x < g x) := fun x hxS hxc ↦ by
    have hlog := Real.log_lt_log_iff (hf_pos x hxS) (hg_pos x hxc)
    rw [hlog_g x hxc] at hlog
    simp only [φ]; constructor <;> intro h
    · exact hlog.mp (by linarith)
    · have := hlog.mpr h; linarith
  have hφ_nonneg_iff : ∀ x ∈ S, x ≥ c → (0 ≤ φ x ↔ g x ≤ f x) := fun x hxS hxc ↦ by
    have hlog := Real.log_le_log_iff (hg_pos x hxc) (hf_pos x hxS)
    rw [hlog_g x hxc] at hlog
    simp only [φ]; constructor <;> intro h
    · exact hlog.mp (by linarith)
    · have := hlog.mpr h; linarith
  have hφ_nonpos_iff : ∀ x ∈ S, x ≥ c → (φ x ≤ 0 ↔ f x ≤ g x) := fun x hxS hxc ↦ by
    have hlog := Real.log_le_log_iff (hf_pos x hxS) (hg_pos x hxc)
    rw [hlog_g x hxc] at hlog
    simp only [φ]; constructor <;> intro h
    · exact hlog.mp (by linarith)
    · have := hlog.mpr h; linarith
  have h_nn_of_notMem : ∀ x ≥ c, x ∉ S → 0 ≤ h x := fun x hxc hxS ↦ by
    dsimp only [h]; rw [Function.notMem_support.mp hxS, sub_zero]; exact (hg_pos x hxc).le
  have hno1 : ∀ {k : ℕ} {s₀ : ℝ}, k ≤ 1 → ¬ (h =ᵐ[volume.restrict (Ioi 0)] 0) →
      ¬ Real.HasWeakSignChangesOnIoi h k s₀ := fun hk hne ↦
    Real.not_hasWeakSignChangesOnIoi_le_one_of_integral_eq_zero hInt0 hInt1 hz0 hz1 hne hk _
  by_cases hae : h =ᵐ[volume.restrict (Ioi 0)] 0
  · exact ⟨hfc_le_gc, Or.inl (hae.mono fun y hy ↦ sub_eq_zero.mp hy)⟩
  · have hex_pos : ∃ y ∈ Ioi c ∩ S, 0 < φ y := by
      by_contra hno; push Not at hno
      have hle : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ h x := fun x hx ↦ by
        rcases le_or_gt x c with hxc | hxc
        · linarith [h_init x ⟨hx.le, hxc⟩]
        · by_cases hxS : x ∈ S
          · have hle0 := (hφ_nonpos_iff x hxS hxc.le).mp (hno x ⟨hxc, hxS⟩)
            dsimp only [h]; linarith
          · exact h_nn_of_notMem x hxc.le hxS
      have hh0 : Real.HasWeakSignChangesOnIoi h 0 1 := by
        refine ⟨![], Or.inl rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j t ht ↦ ?_⟩
        rw [Real.signChangeInterval_zero_dim] at ht; simpa using hle t ht
      exact hno1 (k := 0) (s₀ := 1) (Nat.zero_le 1) hae hh0
    obtain ⟨y, ⟨hyc, hyS⟩, hφy⟩ := hex_pos
    have hy0 : 0 < y := hc0.trans_lt hyc
    have hIcc_y_sub : Icc (0 : ℝ) y ⊆ S := by
      have hseg := convex_iff_segment_subset.mp hf_conv h0_mem hyS
      rwa [segment_eq_Icc hy0.le] at hseg
    have hcS : c ∈ S := hIcc_y_sub ⟨hc0, hyc.le⟩
    have hφc_np : φ c ≤ 0 := (hφ_nonpos_iff c hcS le_rfl).mpr hfc_le_gc
    let E₁ : Set ℝ := {x ∈ Ioo c y | x ∈ S ∧ 0 ≤ φ x}
    have hE₁_ne : E₁.Nonempty := by
      let z : ℝ := (c + y) / 2
      have hcz : c < z := by change c < (c + y) / 2; linarith [mem_Ioi.mp hyc]
      have hzy : z < y := by change (c + y) / 2 < y; linarith [mem_Ioi.mp hyc]
      have hzS : z ∈ S := hIcc_y_sub ⟨(hc0.trans_lt hcz).le, hzy.le⟩
      by_cases hφz : 0 ≤ φ z
      · exact ⟨z, ⟨⟨hcz, hzy⟩, hzS, hφz⟩⟩
      · have hIcc_cy : Icc c y ⊆ S := fun t ht ↦ hIcc_y_sub ⟨hc0.trans ht.1, ht.2⟩
        have hφ_cont_Icc : ContinuousOn φ (Icc c y) := by
          have hlog_c : ContinuousOn (Real.log ∘ f) (Icc c y) :=
            ContinuousOn.comp Real.continuousOn_log (hf_cont.mono hIcc_cy)
              (fun t ht ↦ (hf_pos t (hIcc_cy ht)).ne')
          exact hlog_c.sub (by fun_prop)
        obtain ⟨z', hz', hz'0⟩ := intermediate_value_Icc hyc.le hφ_cont_Icc ⟨hφc_np, hφy.le⟩
        by_cases hz'c : z' = c
        · rw [hz'c] at hz'0
          have hz'_mid : (c + y) / 2 ∈ Ioo c y := ⟨hcz, hzy⟩
          have hconc_mid := concave_pos_on_Ioo_of_nonneg_pos hφ_conc hcS hyS hyc
            (by linarith) hφy z hz'_mid
          exact ⟨z, ⟨⟨hcz, hzy⟩, hzS, hconc_mid.le⟩⟩
        · have hcz' : c < z' := lt_of_le_of_ne hz'.1 (Ne.symm hz'c)
          by_cases hz'y : z' = y
          · rw [hz'y] at hz'0; linarith
          · exact ⟨z', ⟨⟨hcz', lt_of_le_of_ne hz'.2 hz'y⟩, hIcc_cy hz', hz'0.ge⟩⟩
    let x₁ : ℝ := sInf E₁
    have hc_le_x₁ : c ≤ x₁ := le_csInf hE₁_ne fun x hx ↦ hx.1.1.le
    have hx₁_lt_y : x₁ < y := by
      have hm := hE₁_ne.some_mem
      exact lt_of_le_of_lt (csInf_le ⟨c, fun x hx ↦ hx.1.1.le⟩ hm) hm.1.2
    have hx₁_pos : 0 < x₁ := by
      by_cases hx₁_eq : x₁ = 0
      · have hc0_eq : c = 0 := le_antisymm (hx₁_eq ▸ hc_le_x₁) hc0
        subst hc0_eq
        exfalso
        have hpos_all : ∀ x ∈ Ioo (0 : ℝ) y, 0 < φ x := fun x hx ↦ by
          obtain ⟨w, hwE, hwx⟩ := exists_lt_of_csInf_lt hE₁_ne (by linarith [hx.1] : x₁ < x)
          exact concave_pos_on_Ioo_of_nonneg_pos hφ_conc hwE.2.1 hyS hwE.1.2 hwE.2.2 hφy
            x ⟨hwx, hx.2⟩
        have hdrop2 : ∃ v ∈ Ioi y ∩ S, φ v < 0 := by
          by_contra! hno
          have h_zero : ∀ x ∈ Ioo 0 y, h x ≤ 0 := fun x hx ↦ by
            have hlt := (hφ_pos_iff x (hIcc_y_sub ⟨hx.1.le, hx.2.le⟩) hx.1.le).mp (hpos_all x hx)
            dsimp only [h]; linarith
          let E' : Set ℝ := {v ∈ Ioi y | v ∉ S}
          by_cases hE' : E'.Nonempty
          · let d : ℝ := sInf E'
            have hd_pos : 0 < d := hy0.trans_le (le_csInf hE' fun v hv ↦ hv.1.le)
            refine hno1 le_rfl hae (hasWeakSignChanges_one_of_sign (-1) (Or.inr rfl) hd_pos ?_ ?_)
            · intro x hx
              rcases lt_trichotomy x y with hxy | hxy | hxy
              · linarith [h_zero x ⟨hx.1, hxy⟩]
              · subst hxy
                have hlt := (hφ_pos_iff x hyS hx.1.le).mp hφy
                dsimp only [h]; linarith
              · have hxS : x ∈ S := by
                  by_contra hn
                  exact notMem_of_lt_csInf hx.2 ⟨y, fun v hv ↦ hv.1.le⟩ ⟨hxy, hn⟩
                have hle := (hφ_nonneg_iff x hxS hx.1.le).mp (hno x ⟨hxy, hxS⟩)
                dsimp only [h]; linarith
            · intro x hx
              have hxS : x ∉ S := fun hxS ↦ by
                obtain ⟨w, hwE, hwx⟩ := exists_lt_of_csInf_lt hE' hx
                exact (support_convex_ray_disjoint hf_conv h0_mem).1 w (hy0.trans hwE.1)
                  hwE.2 x hwx hxS
              have hnn := h_nn_of_notMem x (hd_pos.trans hx).le hxS
              dsimp only [h] at hnn ⊢; linarith
          · push Not at hE'
            have hle_all : ∀ x ∈ Ioi (0 : ℝ), h x ≤ 0 := fun x hx ↦ by
              rcases lt_trichotomy x y with hxy | hxy | hxy
              · linarith [h_zero x ⟨hx, hxy⟩]
              · subst hxy
                have hlt := (hφ_pos_iff x hyS hx.le).mp hφy
                dsimp only [h]; linarith
              · have hxS : x ∈ S := by
                  by_contra hn
                  have hxE : x ∈ E' := ⟨hxy, hn⟩
                  rw [hE'] at hxE
                  exact hxE
                have hle := (hφ_nonneg_iff x hxS hx.le).mp (hno x ⟨hxy, hxS⟩)
                dsimp only [h]; linarith
            exact hno1 (Nat.zero_le 1) hae ⟨![], Or.inr rfl, fun i ↦ Fin.elim0 i,
              fun i ↦ Fin.elim0 i, fun j t ht ↦ by
                rw [Real.signChangeInterval_zero_dim] at ht
                simpa using hle_all t ht⟩
        obtain ⟨v, ⟨hvy, _⟩, hφv⟩ := hdrop2
        let E₂ : Set ℝ := {v ∈ Ioi y | v ∉ S ∨ φ v ≤ 0}
        have hE₂_ne : E₂.Nonempty := ⟨v, ⟨hvy, Or.inr hφv.le⟩⟩
        let d : ℝ := sInf E₂
        have hd_ge : y ≤ d := le_csInf hE₂_ne fun w hw ↦ hw.1.le
        have hd_pos : 0 < d := hy0.trans_le hd_ge
        refine hno1 le_rfl hae (hasWeakSignChanges_one_of_sign (-1) (Or.inr rfl) hd_pos ?_ ?_)
        · intro x hx
          rcases lt_trichotomy x y with hxy | hxy | hxy
          · linarith [((hφ_pos_iff x (hIcc_y_sub ⟨hx.1.le, hxy.le⟩) hx.1.le).mp
              (hpos_all x ⟨hx.1, hxy⟩))]
          · subst hxy
            linarith [((hφ_pos_iff x hyS hx.1.le).mp hφy)]
          · have hx_E : x ∉ E₂ := notMem_of_lt_csInf hx.2 ⟨y, fun w hw ↦ hw.1.le⟩
            simp only [E₂, mem_ofPred_eq] at hx_E
            push Not at hx_E
            linarith [((hφ_pos_iff x (hx_E hxy).1 hx.1.le).mp (hx_E hxy).2)]
        · intro x hx
          by_cases hxS : x ∈ S
          · obtain ⟨w, hwE, hwx⟩ := exists_lt_of_csInf_lt hE₂_ne hx
            have hw0 : 0 < w := hy0.trans hwE.1
            rcases hwE.2 with hwS | hwφ
            · exact absurd ((support_convex_ray_disjoint hf_conv h0_mem).1 w hw0 hwS x hwx hxS) id
            · have hle : φ x ≤ 0 := by
                by_contra! hφx
                have hmid := concave_pos_on_Ioo_of_nonneg_pos hφ_conc hyS hxS
                  (lt_trans hwE.1 hwx) hφy.le hφx w ⟨hwE.1, hwx⟩
                linarith
              have hgx : f x ≤ g x := (hφ_nonpos_iff x hxS (hd_pos.trans hx).le).mp hle
              dsimp only [h]; linarith
          · have hnn := h_nn_of_notMem x (hd_pos.trans hx).le hxS
            dsimp only [h] at hnn ⊢; linarith
      · exact lt_of_le_of_ne (hc0.trans hc_le_x₁) (Ne.symm hx₁_eq)
    have hpos1 : ∀ x ∈ Ioo 0 x₁, 0 ≤ h x := fun x hx ↦ by
      rcases le_or_gt x c with hxc | hxc
      · linarith [h_init x ⟨hx.1.le, hxc⟩]
      · have hxS : x ∈ S := hIcc_y_sub ⟨hx.1.le, hx.2.le.trans hx₁_lt_y.le⟩
        have hx_not : x ∉ E₁ := notMem_of_lt_csInf hx.2 ⟨c, fun w hw ↦ hw.1.1.le⟩
        simp only [E₁, mem_ofPred_eq, mem_Ioo, hxc, true_and, hx.2.trans hx₁_lt_y, hxS,
          not_le] at hx_not
        have hlt := (hφ_neg_iff x hxS hxc.le).mp hx_not
        dsimp only [h]; linarith
    have h_above_y_pos : ∀ x ∈ Ioo x₁ y, 0 < φ x := fun x hx ↦ by
      obtain ⟨w, hwE, hwx⟩ := exists_lt_of_csInf_lt hE₁_ne hx.1
      exact concave_pos_on_Ioo_of_nonneg_pos hφ_conc hwE.2.1 hyS hwE.1.2 hwE.2.2 hφy x ⟨hwx, hx.2⟩
    let E₂ : Set ℝ := {v ∈ Ioi y | v ∉ S ∨ φ v ≤ 0}
    have hE₂_ne : E₂.Nonempty := by
      by_contra! hE₂
      have hle_all : ∀ x ∈ Ioi x₁, h x ≤ 0 := fun x hx ↦ by
        rcases lt_trichotomy x y with hxy | hxy | hxy
        · have hxS : x ∈ S := hIcc_y_sub ⟨(hx₁_pos.trans hx).le, hxy.le⟩
          have hlt := (hφ_pos_iff x hxS (hc_le_x₁.trans hx.le)).mp (h_above_y_pos x ⟨hx, hxy⟩)
          dsimp only [h]; linarith
        · subst hxy
          have hlt := (hφ_pos_iff x hyS hyc.le).mp hφy
          dsimp only [h]; linarith
        · have hx_not : x ∉ E₂ := by rw [hE₂]; exact notMem_empty x
          simp only [E₂, mem_ofPred_eq] at hx_not
          push Not at hx_not
          have hlt := (hφ_pos_iff x (hx_not hxy).1 (hc_le_x₁.trans hx.le)).mp (hx_not hxy).2
          dsimp only [h]; linarith
      exact hno1 le_rfl hae (hasWeakSignChanges_one_of_sign 1 (Or.inl rfl) hx₁_pos
        (fun x hx ↦ by simpa using hpos1 x hx) (fun x hx ↦ by simpa using hle_all x hx))
    let x₂ : ℝ := sInf E₂
    have hy_le_x₂ : y ≤ x₂ := le_csInf hE₂_ne fun v hv ↦ hv.1.le
    have hx₁₂ : x₁ < x₂ := hx₁_lt_y.trans_le hy_le_x₂
    have hneg : ∀ x ∈ Ioo x₁ x₂, h x ≤ 0 := fun x hx ↦ by
      rcases lt_trichotomy x y with hxy | hxy | hxy
      · have hxS : x ∈ S := hIcc_y_sub ⟨(hx₁_pos.trans hx.1).le, hxy.le⟩
        have hlt := (hφ_pos_iff x hxS (hc_le_x₁.trans hx.1.le)).mp (h_above_y_pos x ⟨hx.1, hxy⟩)
        dsimp only [h]; linarith
      · subst hxy
        have hlt := (hφ_pos_iff x hyS hyc.le).mp hφy
        dsimp only [h]; linarith
      · have hx_E : x ∉ E₂ := notMem_of_lt_csInf hx.2 ⟨y, fun w hw ↦ hw.1.le⟩
        simp only [E₂, mem_ofPred_eq] at hx_E
        push Not at hx_E
        have hlt := (hφ_pos_iff x (hx_E hxy).1 (hc_le_x₁.trans hx.1.le)).mp (hx_E hxy).2
        dsimp only [h]; linarith
    have hpos2 : ∀ x ∈ Ioi x₂, 0 ≤ h x := fun x hx ↦ by
      by_cases hxS : x ∈ S
      · obtain ⟨w, hwE, hwx⟩ := exists_lt_of_csInf_lt hE₂_ne hx
        have hw0 : 0 < w := hy0.trans hwE.1
        rcases hwE.2 with hwS | hwφ
        · exact absurd ((support_convex_ray_disjoint hf_conv h0_mem).1 w hw0 hwS x hwx hxS) id
        · have hle : φ x ≤ 0 := by
            by_contra! hφx
            have hmid := concave_pos_on_Ioo_of_nonneg_pos hφ_conc hyS hxS
              (lt_trans hwE.1 hwx) hφy.le hφx w ⟨hwE.1, hwx⟩
            linarith
          have hgx : f x ≤ g x :=
            (hφ_nonpos_iff x hxS (hc_le_x₁.trans (hx₁₂.trans hx).le)).mp hle
          dsimp only [h]; linarith
      · exact h_nn_of_notMem x (hc_le_x₁.trans (hx₁₂.trans hx).le) hxS
    exact ⟨hfc_le_gc, Or.inr ⟨x₁, x₂, hx₁_pos, hx₁₂, hpos1, hneg, hpos2⟩⟩

private lemma twoSignChanges_on_Ioi_of_concave {f : ℝ → ℝ} {a₀ b₀ : ℝ}
    (hsupp : Function.support f = interior (Function.support f))
    (hf_conv : Convex ℝ (Function.support f)) (h0_mem : (0 : ℝ) ∈ Function.support f)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_cont : ContinuousOn f (Function.support f))
    (hlog_f : ConcaveOn ℝ (Function.support f) (Real.log ∘ f))
    {g : ℝ → ℝ} (hg_eq : ∀ x ≥ (0 : ℝ), g x = a₀ * Real.exp (b₀ * x)) (ha₀ : 0 < a₀)
    (hInt0 : IntegrableOn (fun x ↦ g x - f x) (Ioi 0))
    (hInt1 : IntegrableOn (fun x ↦ (g x - f x) * x) (Ioi 0))
    (hz0 : ∫ x in Ioi 0, (g x - f x) = 0) (hz1 : ∫ x in Ioi 0, (g x - f x) * x = 0) :
    (f 0 ≤ g 0) ∧
    ((∀ᵐ x ∂volume.restrict (Ioi 0), g x = f x) ∨
      ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
        (∀ x ∈ Ioo 0 x₁, 0 ≤ g x - f x) ∧
        (∀ x ∈ Ioo x₁ x₂, g x - f x ≤ 0) ∧
        (∀ x ∈ Ioi x₂, 0 ≤ g x - f x)) := by
  let S := Function.support f
  let h : ℝ → ℝ := fun x ↦ g x - f x
  let φ : ℝ → ℝ := fun x ↦ Real.log (f x) - (Real.log a₀ + b₀ * x)
  have hS_open : IsOpen S := by
    change IsOpen (Function.support f); rw [hsupp]; exact isOpen_interior
  have hf_pos : ∀ x ∈ S, 0 < f x :=
    fun x hx ↦ lt_of_le_of_ne (hf_nn x) (Ne.symm (Function.mem_support.mp hx))
  have hg_pos : ∀ x ≥ (0 : ℝ), 0 < g x := fun x hx ↦ by
    rw [hg_eq x hx]; positivity
  have hg_cont : ContinuousOn g (Ici 0) :=
    ContinuousOn.congr (by fun_prop : ContinuousOn (fun y ↦ a₀ * Real.exp (b₀ * y)) (Ici 0))
      (fun y hy ↦ hg_eq y hy)
  have hlog_g : ∀ x ≥ (0 : ℝ), Real.log (g x) = Real.log a₀ + b₀ * x := fun x hx ↦ by
    rw [hg_eq x hx, Real.log_mul ha₀.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hφ_conc : ConcaveOn ℝ S φ := by
    have haff : ConvexOn ℝ univ (fun x : ℝ ↦ Real.log a₀ + b₀ * x) :=
      (convexOn_const _ convex_univ).add ((LinearMap.mul ℝ ℝ b₀).convexOn convex_univ)
    exact hlog_f.sub (haff.subset (subset_univ S) hf_conv)
  have hφ_pos_iff : ∀ x ∈ S, x ≥ (0 : ℝ) → (0 < φ x ↔ g x < f x) := fun x hxS hx0 ↦ by
    have hlog := Real.log_lt_log_iff (hg_pos x hx0) (hf_pos x hxS)
    rw [hlog_g x hx0] at hlog
    simp only [φ]
    constructor
    · intro h; exact hlog.mp (by linarith)
    · intro h; have := hlog.mpr h; linarith
  have hφ_nonneg_iff : ∀ x ∈ S, x ≥ (0 : ℝ) → (0 ≤ φ x ↔ g x ≤ f x) := fun x hxS hx0 ↦ by
    have hlog := Real.log_le_log_iff (hg_pos x hx0) (hf_pos x hxS)
    rw [hlog_g x hx0] at hlog
    simp only [φ]
    constructor
    · intro h; exact hlog.mp (by linarith)
    · intro h; have := hlog.mpr h; linarith
  have hφ_nonpos_iff : ∀ x ∈ S, x ≥ (0 : ℝ) → (φ x ≤ 0 ↔ f x ≤ g x) := fun x hxS hx0 ↦ by
    have hlog := Real.log_le_log_iff (hf_pos x hxS) (hg_pos x hx0)
    rw [hlog_g x hx0] at hlog
    simp only [φ]
    constructor
    · intro h; exact hlog.mp (by linarith)
    · intro h; have := hlog.mpr h; linarith
  have h_nn_of_notMem : ∀ x ≥ (0 : ℝ), x ∉ S → 0 ≤ h x := fun x hx0 hxS ↦ by
    dsimp only [h]
    rw [Function.notMem_support.mp hxS, sub_zero]
    exact (hg_pos x hx0).le
  have h_pos_of_notMem : ∀ x ≥ (0 : ℝ), x ∉ S → 0 < h x := fun x hx0 hxS ↦ by
    dsimp only [h]
    rw [Function.notMem_support.mp hxS, sub_zero]
    exact hg_pos x hx0
  have hno1 : ∀ {k : ℕ} {s₀ : ℝ}, k ≤ 1 →
      ¬ (h =ᵐ[volume.restrict (Ioi 0)] 0) → ¬ Real.HasWeakSignChangesOnIoi h k s₀ := by
    intro k s₀ hk hne
    exact Real.not_hasWeakSignChangesOnIoi_le_one_of_integral_eq_zero hInt0 hInt1 hz0 hz1 hne hk s₀
  by_cases hae : h =ᵐ[volume.restrict (Ioi 0)] 0
  · refine ⟨?_, Or.inl (hae.mono fun y hy ↦ sub_eq_zero.mp hy)⟩
    have hIoi_sub : Ioi (0 : ℝ) ⊆ S := by
      intro y hy
      by_contra hyS
      have hdisj : Ioi y ⊆ Sᶜ := fun z hz hzS ↦
        (support_convex_ray_disjoint hf_conv h0_mem).1 y hy hyS z hz hzS
      have hopen_pos : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioi y) := by
        rw [Measure.restrict_apply measurableSet_Ioi, Ioi_inter_Ioi,
          max_eq_left (mem_Ioi.mp hy).le, Real.volume_Ioi]
        simp
      have hnull : (volume.restrict (Ioi (0 : ℝ))) (Ioi y) = 0 := by
        refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp hae)
        exact (h_pos_of_notMem z (lt_trans (mem_Ioi.mp hy) hz).le (hdisj hz)).ne'
      exact hopen_pos.ne' hnull
    have hcont_at0 : ContinuousWithinAt h (Ici 0) 0 := by
      have hg0 : ContinuousWithinAt g (Ici 0) 0 := hg_cont.continuousWithinAt le_rfl
      have hf0 : ContinuousWithinAt f (Ici 0) 0 :=
        (hf_cont.continuousAt (hS_open.mem_nhds h0_mem)).continuousWithinAt
      exact hg0.sub hf0
    have hy_eq : ∀ y ∈ Ioi (0 : ℝ), h y = 0 := by
      intro y hy
      by_contra hy_ne
      have hcont_y : ContinuousAt h y :=
        (hg_cont.continuousAt (Filter.mem_of_superset (Ioi_mem_nhds hy) fun _ hx ↦ le_of_lt hx)).sub
          (hf_cont.continuousAt (hS_open.mem_nhds (hIoi_sub hy)))
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hcont_y.eventually_ne hy_ne)
      let B := Metric.ball y r ∩ Ioi (0 : ℝ)
      have hB_open : IsOpen B := Metric.isOpen_ball.inter isOpen_Ioi
      have hB_pos : 0 < (volume.restrict (Ioi (0 : ℝ))) B := by
        rw [Measure.restrict_apply hB_open.measurableSet]
        exact (hB_open.inter isOpen_Ioi).measure_pos volume
          ⟨y, ⟨Metric.mem_ball_self hr_pos, hy⟩, hy⟩
      have hB_null : (volume.restrict (Ioi (0 : ℝ))) B = 0 :=
        measure_mono_null (fun z hz ↦ hr hz.1) (ae_iff.mp hae)
      exact hB_pos.ne' hB_null
    have htend : Tendsto h (𝓝[>] 0) (𝓝 (h 0)) := hcont_at0.mono Ioi_subset_Ici_self
    have hz_eq : h 0 = 0 := tendsto_nhds_unique htend
      (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun y hy ↦ (hy_eq y hy).symm))
    dsimp only [h] at hz_eq
    linarith
  · have hex_pos : ∃ y ∈ Ioi (0 : ℝ) ∩ S, 0 < φ y := by
      by_contra hno
      push Not at hno
      have hle : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ h x := fun x hx ↦ by
        by_cases hxS : x ∈ S
        · have hle0 := (hφ_nonpos_iff x hxS hx.le).mp (hno x ⟨hx, hxS⟩)
          dsimp only [h]; linarith
        · exact h_nn_of_notMem x hx.le hxS
      have hh0 : Real.HasWeakSignChangesOnIoi h 0 1 := by
        refine ⟨![], Or.inl rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j t ht ↦ ?_⟩
        rw [Real.signChangeInterval_zero_dim] at ht
        simpa using hle t ht
      exact hno1 (k := 0) (s₀ := 1) (Nat.zero_le 1) hae hh0
    obtain ⟨y, ⟨hy0, hyS⟩, hφy⟩ := hex_pos
    have hIcc_y_sub : Icc (0 : ℝ) y ⊆ S := by
      have hseg := convex_iff_segment_subset.mp hf_conv h0_mem hyS
      rwa [segment_eq_Icc hy0.le] at hseg
    have hφ0_np : φ 0 ≤ 0 := by
      by_contra! hφ0_pos
      have hφ_Icc : ∀ x ∈ Icc (0 : ℝ) y, 0 < φ x := by
        intro x hx
        rcases hx.1.eq_or_lt with rfl | hx0
        · exact hφ0_pos
        · rcases hx.2.eq_or_lt with rfl | hxy
          · exact hφy
          · exact concave_pos_on_Ioo_of_nonneg_pos hφ_conc h0_mem hyS hy0 hφ0_pos.le hφy
              x ⟨hx0, hxy⟩
      have h_one : Real.HasWeakSignChangesOnIoi h 1 (-1) := by
        by_cases hdrop : ∃ v ∈ Ioi y ∩ S, φ v < 0
        · let E : Set ℝ := {v ∈ Ioi y | v ∉ S ∨ φ v ≤ 0}
          have hE_ne : E.Nonempty := by
            obtain ⟨v, ⟨hvy, _⟩, hφv⟩ := hdrop
            exact ⟨v, ⟨hvy, Or.inr hφv.le⟩⟩
          let c : ℝ := sInf E
          have hc_ge : y ≤ c := le_csInf hE_ne fun v hv ↦ hv.1.le
          have hc_pos : 0 < c := hy0.trans_le hc_ge
          refine hasWeakSignChanges_one_of_sign (-1) (Or.inr rfl) hc_pos ?_ ?_
          · intro x hx
            rcases le_or_gt x y with hxy | hxy
            · have hxS : x ∈ S := hIcc_y_sub ⟨hx.1.le, hxy⟩
              have hlt := (hφ_pos_iff x hxS hx.1.le).mp (hφ_Icc x ⟨hx.1.le, hxy⟩)
              dsimp only [h]; linarith
            · have hx_E : x ∉ E := notMem_of_lt_csInf hx.2 ⟨y, fun v hv ↦ hv.1.le⟩
              simp only [E, mem_ofPred_eq] at hx_E
              push Not at hx_E
              have hlt := (hφ_pos_iff x (hx_E hxy).1 hx.1.le).mp (hx_E hxy).2
              dsimp only [h]; linarith
          · intro x hx
            by_cases hxS : x ∈ S
            · obtain ⟨w, hwE, hwx⟩ := exists_lt_of_csInf_lt hE_ne hx
              have hw0 : 0 < w := hy0.trans hwE.1
              rcases hwE.2 with hwS | hwφ
              · exact absurd ((support_convex_ray_disjoint hf_conv h0_mem).1 w hw0 hwS x hwx hxS)
                  id
              · rcases lt_or_ge w y with hwy | _
                · linarith [hφ_Icc w ⟨hw0.le, hwy.le⟩]
                · have hle : φ x ≤ 0 := by
                    by_contra! hφx
                    have hlt := concave_pos_on_Ioo_of_nonneg_pos hφ_conc h0_mem hxS
                      (hc_pos.trans hx) hφ0_pos.le hφx w ⟨hw0, hwx⟩
                    linarith
                  have hgx : f x ≤ g x := (hφ_nonpos_iff x hxS (hc_pos.trans hx).le).mp hle
                  dsimp only [h]; linarith
            · have hnn := h_nn_of_notMem x (hc_pos.trans hx).le hxS
              dsimp only [h] at hnn ⊢; linarith
        · push Not at hdrop
          let E : Set ℝ := {v ∈ Ioi y | v ∉ S}
          by_cases hE_ne : E.Nonempty
          · let c : ℝ := sInf E
            have hc_ge : y ≤ c := le_csInf hE_ne fun v hv ↦ hv.1.le
            have hc_pos : 0 < c := hy0.trans_le hc_ge
            refine hasWeakSignChanges_one_of_sign (-1) (Or.inr rfl) hc_pos ?_ ?_
            · intro x hx
              rcases le_or_gt x y with hxy | hxy
              · have hxS : x ∈ S := hIcc_y_sub ⟨hx.1.le, hxy⟩
                have hlt := (hφ_pos_iff x hxS hx.1.le).mp (hφ_Icc x ⟨hx.1.le, hxy⟩)
                dsimp only [h]; linarith
              · have hxS : x ∈ S := by
                  by_contra hxS
                  exact notMem_of_lt_csInf hx.2 ⟨y, fun v hv ↦ hv.1.le⟩ ⟨hxy, hxS⟩
                have hle : g x ≤ f x := (hφ_nonneg_iff x hxS hx.1.le).mp (hdrop x ⟨hxy, hxS⟩)
                dsimp only [h]; linarith
            · intro x hx
              have hxS : x ∉ S := fun hxS ↦ by
                obtain ⟨w, hwE, hwx⟩ := exists_lt_of_csInf_lt hE_ne hx
                exact (support_convex_ray_disjoint hf_conv h0_mem).1 w (hy0.trans hwE.1)
                  hwE.2 x hwx hxS
              have hnn := h_nn_of_notMem x (hc_pos.trans hx).le hxS
              dsimp only [h] at hnn ⊢; linarith
          · push Not at hE_ne
            have hle_all : ∀ x ∈ Ioi (0 : ℝ), h x ≤ 0 := fun x hx ↦ by
              rcases le_or_gt x y with hxy | hxy
              · have hxS : x ∈ S := hIcc_y_sub ⟨hx.le, hxy⟩
                have hlt := (hφ_pos_iff x hxS hx.le).mp (hφ_Icc x ⟨hx.le, hxy⟩)
                dsimp only [h]; linarith
              · have hxS : x ∈ S := by
                  by_contra hn
                  have hxE : x ∈ E := ⟨hxy, hn⟩
                  rw [hE_ne] at hxE
                  exact hxE
                have hle := (hφ_nonneg_iff x hxS hx.le).mp (hdrop x ⟨hxy, hxS⟩)
                dsimp only [h]; linarith
            exact absurd (⟨![], Or.inr rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
              fun j t ht ↦ by
                rw [Real.signChangeInterval_zero_dim] at ht
                simpa using hle_all t ht⟩ : Real.HasWeakSignChangesOnIoi h 0 (-1))
              (hno1 (Nat.zero_le 1) hae)
      exact hno1 le_rfl hae h_one
    have hf_le_g0 : f 0 ≤ g 0 := (hφ_nonpos_iff 0 h0_mem le_rfl).mp hφ0_np
    exact twoSignChanges_on_Ioi_of_concave_from le_rfl hsupp hf_conv h0_mem hf_nn hf_cont hlog_f
      hg_eq ha₀ (fun x hx ↦ by
        have hx0 : x = 0 := le_antisymm hx.2 hx.1
        subst hx0; exact hf_le_g0) hInt0 hInt1 hz0 hz1

/-- Sign-change characterization for matched `g_{a,b} - f` on `(0, ∞)` and `(∞⁻, 0)` together with
nonnegativity on the core interval between `-(a - b)` and `0` (`simplex-slicing.tex`,
`\label{lm:reduction}` proof and Figure `\label{fig:f-g}`). -/
theorem twoSidedExp_signPattern_of_ge {f : ℝ → ℝ} {a b : ℝ}
    (hsupp : Function.support f = interior (Function.support f))
    (hf_conv : Convex ℝ (Function.support f)) (h0_mem : (0 : ℝ) ∈ Function.support f)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_cont : ContinuousOn f (Function.support f))
    (hlog_f : ConcaveOn ℝ (Function.support f) (Real.log ∘ f))
    (hcent : IsCenteredDensity f) (hlc : IsLogConcaveDensity f)
    (hb : 0 ≤ b) (hba : b ≤ a) (ha : 0 < a)
    (hIoi : (twoSidedExpMeasure a b).real (Ioi 0) = ∫ x in Ioi 0, f x)
    (habs : ∫ x, |x| ∂twoSidedExpMeasure a b = ∫ x, |x| * f x) :
    let g := twoSidedExpPDFReal a b
    let m := -(a - b)
    (∀ x ∈ Icc m 0, f x ≤ g x) ∧
    ((∀ᵐ x ∂volume.restrict (Ioi 0), g x = f x) ∨
      ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
        (∀ x ∈ Ioo 0 x₁, 0 ≤ g x - f x) ∧
        (∀ x ∈ Ioo x₁ x₂, g x - f x ≤ 0) ∧
        (∀ x ∈ Ioi x₂, 0 ≤ g x - f x)) ∧
    ((∀ᵐ x ∂volume.restrict (Iio 0), g x = f x) ∨
      ∃ y₁ y₂ : ℝ, y₂ < y₁ ∧ y₁ < 0 ∧
        (∀ x ∈ Ioo y₁ 0, 0 ≤ g x - f x) ∧
        (∀ x ∈ Ioo y₂ y₁, g x - f x ≤ 0) ∧
        (∀ x ∈ Iio y₂, 0 ≤ g x - f x)) := by
  have hab_pos : 0 < a + b := by linarith
  let g := twoSidedExpPDFReal a b
  let m : ℝ := -(a - b)
  have hm_np : m ≤ 0 := by dsimp only [m]; linarith
  have hg_lc : IsLogConcaveDensity g := isLogConcaveDensity_twoSidedExpPDFReal ha.le hb hab_pos
  obtain ⟨h0_pos, h1_pos, h0_neg, h1_neg⟩ :=
    twoSidedExp_halfLine_integrals_eq hcent hlc ha.le hb hIoi habs
  have hg_int : Integrable g volume := hg_lc.isProbabilityDensity.integrable
  have hf_int : Integrable f volume := hlc.isProbabilityDensity.integrable
  have hg_x_int : Integrable (fun x : ℝ ↦ x * g x) volume :=
    (isCenteredDensity_twoSidedExpPDFReal ha.le hb hab_pos).integrable_smul.congr
      (ae_of_all volume fun x ↦ by simp [g, smul_eq_mul, mul_comm])
  have hf_x_int : Integrable (fun x : ℝ ↦ x * f x) volume :=
    hcent.integrable_smul.congr (ae_of_all volume fun x ↦ by simp [smul_eq_mul, mul_comm])
  have hInt0_pos : IntegrableOn (fun x ↦ g x - f x) (Ioi 0) :=
    (hg_int.sub hf_int).integrableOn
  have hInt1_pos : IntegrableOn (fun x ↦ (g x - f x) * x) (Ioi 0) := by
    have hrew : (fun x : ℝ ↦ (g x - f x) * x) = fun x ↦ x * g x - x * f x := by ext x; ring
    rw [hrew]; exact (hg_x_int.sub hf_x_int).integrableOn
  have hz0_pos : ∫ x in Ioi 0, (g x - f x) = 0 := by
    rw [integral_sub hg_int.integrableOn hf_int.integrableOn, h0_pos, sub_self]
  have hz1_pos : ∫ x in Ioi 0, (g x - f x) * x = 0 := by
    have hrew : (fun x : ℝ ↦ (g x - f x) * x) = fun x ↦ x * g x - x * f x := by ext x; ring
    rw [hrew, integral_sub hg_x_int.integrableOn hf_x_int.integrableOn, h1_pos, sub_self]
  have hg_eq_ge_m : ∀ x ≥ m,
      g x = ((a + b)⁻¹ * Real.exp (-(a - b) / a)) * Real.exp ((-a⁻¹) * x) := by
    intro x hx
    rw [show g x = twoSidedExpPDFReal a b x from rfl, twoSidedExpPDFReal_of_le ha hb hx, mul_assoc]
    have ha0 : a ≠ 0 := ha.ne'
    congr 1
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have h_pos_side : f 0 ≤ g 0 ∧
      ((∀ᵐ x ∂volume.restrict (Ioi 0), g x = f x) ∨
        ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
          (∀ x ∈ Ioo 0 x₁, 0 ≤ g x - f x) ∧
          (∀ x ∈ Ioo x₁ x₂, g x - f x ≤ 0) ∧
          (∀ x ∈ Ioi x₂, 0 ≤ g x - f x)) :=
    twoSignChanges_on_Ioi_of_concave hsupp hf_conv h0_mem hf_nn hf_cont hlog_f
      (fun x hx ↦ hg_eq_ge_m x (hm_np.trans hx))
      (mul_pos (inv_pos.mpr hab_pos) (Real.exp_pos _))
      hInt0_pos hInt1_pos hz0_pos hz1_pos
  have hlog_ge_m_le : ∀ x ∈ Icc m 0, f x ≤ g x := by
    intro x hx
    let S := Function.support f
    by_cases hxS : x ∈ S
    · have hf_pos : ∀ z ∈ S, 0 < f z :=
        fun z hz ↦ lt_of_le_of_ne (hf_nn z) (Ne.symm (Function.mem_support.mp hz))
      have hg_pos : ∀ z ≥ m, 0 < g z := fun z hz ↦ by
        rw [hg_eq_ge_m z hz]; positivity
      let φ : ℝ → ℝ := fun z ↦ Real.log (f z) - (Real.log ((a + b)⁻¹ * Real.exp (-(a - b) / a)) +
        (-a⁻¹) * z)
      have hφ_conc : ConcaveOn ℝ S φ := by
        have haff : ConvexOn ℝ univ (fun z : ℝ ↦
            Real.log ((a + b)⁻¹ * Real.exp (-(a - b) / a)) + (-a⁻¹) * z) :=
          (convexOn_const _ convex_univ).add ((LinearMap.mul ℝ ℝ (-a⁻¹)).convexOn convex_univ)
        exact hlog_f.sub (haff.subset (subset_univ S) hf_conv)
      have hφ_eq : ∀ z ∈ S, z ≥ m → (φ z ≤ 0 ↔ f z ≤ g z) := fun z hzS hzm ↦ by
        have hlog_g : Real.log (g z) =
            Real.log ((a + b)⁻¹ * Real.exp (-(a - b) / a)) + (-a⁻¹) * z := by
          rw [hg_eq_ge_m z hzm, Real.log_mul (mul_pos (inv_pos.mpr hab_pos) (Real.exp_pos _)).ne'
            (Real.exp_pos _).ne', Real.log_exp]
        have hlog := Real.log_le_log_iff (hf_pos z hzS) (hg_pos z hzm)
        rw [hlog_g] at hlog
        simp only [φ]
        constructor
        · intro h; exact hlog.mp (by linarith)
        · intro h; have := hlog.mpr h; linarith
      have hφ0_np : φ 0 ≤ 0 := (hφ_eq 0 h0_mem hm_np).mpr h_pos_side.1
      have h_no_pos : ¬ 0 < φ x := by
        intro hφx
        have hx0 : x < 0 := lt_of_le_of_ne hx.2 fun h0 ↦ by
          subst h0; exact (not_lt.mpr hφ0_np) hφx
        have hφ_pos_of_pos : ∀ z ∈ Ioi (0 : ℝ) ∩ S, φ z < 0 := by
          intro z hz
          by_contra! hφz
          have hcontra := concave_pos_on_Ioo_of_pos_nonneg hφ_conc hxS hz.2 (hx0.trans hz.1)
            hφx hφz 0 ⟨hx0, hz.1⟩
          linarith [hφ0_np]
        rcases h_pos_side.2 with hae | ⟨x₁, x₂, hx₁, _, _, hneg, _⟩
        · have hf_lt_g : ∀ z ∈ Ioo (0 : ℝ) 1, 0 < g z - f z := fun z hz ↦ by
            by_cases hzS : z ∈ S
            · have hφz := hφ_pos_of_pos z ⟨hz.1, hzS⟩
              have hlog_g : Real.log (g z) =
                  Real.log ((a + b)⁻¹ * Real.exp (-(a - b) / a)) + (-a⁻¹) * z := by
                rw [hg_eq_ge_m z (hm_np.trans hz.1.le),
                  Real.log_mul (mul_pos (inv_pos.mpr hab_pos) (Real.exp_pos _)).ne'
                  (Real.exp_pos _).ne', Real.log_exp]
              have hlog := Real.log_lt_log_iff (hf_pos z hzS) (hg_pos z (hm_np.trans hz.1.le))
              rw [hlog_g] at hlog
              simp only [φ] at hφz
              linarith [hlog.mp (by linarith)]
            · rw [Function.notMem_support.mp hzS, sub_zero]
              exact hg_pos z (hm_np.trans hz.1.le)
          have hpos_open : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioo (0 : ℝ) 1) := by
            rw [Measure.restrict_apply measurableSet_Ioo, Ioo_inter_Ioi, max_eq_right le_rfl]
            exact isOpen_Ioo.measure_pos volume ⟨1 / 2, by norm_num, by norm_num⟩
          have hnull : (volume.restrict (Ioi (0 : ℝ))) (Ioo (0 : ℝ) 1) = 0 :=
            measure_mono_null (fun z hz ↦ sub_ne_zero.mp (hf_lt_g z hz).ne') (ae_iff.mp hae)
          exact hpos_open.ne' hnull
        · have hf_lt_g : ∀ z ∈ Ioo x₁ x₂, 0 < g z - f z := fun z hz ↦ by
            by_cases hzS : z ∈ S
            · have hφz := hφ_pos_of_pos z ⟨hx₁.trans hz.1, hzS⟩
              have hlog_g : Real.log (g z) =
                  Real.log ((a + b)⁻¹ * Real.exp (-(a - b) / a)) + (-a⁻¹) * z := by
                rw [hg_eq_ge_m z (hm_np.trans (hx₁.trans hz.1).le),
                  Real.log_mul (mul_pos (inv_pos.mpr hab_pos) (Real.exp_pos _)).ne'
                  (Real.exp_pos _).ne', Real.log_exp]
              have hlog := Real.log_lt_log_iff (hf_pos z hzS)
                (hg_pos z (hm_np.trans (hx₁.trans hz.1).le))
              rw [hlog_g] at hlog
              simp only [φ] at hφz
              linarith [hlog.mp (by linarith)]
            · rw [Function.notMem_support.mp hzS, sub_zero]
              exact hg_pos z (hm_np.trans (hx₁.trans hz.1).le)
          let w := (x₁ + x₂) / 2
          have hw_mem : w ∈ Ioo x₁ x₂ := ⟨by dsimp only [w]; linarith, by dsimp only [w]; linarith⟩
          linarith [hf_lt_g w hw_mem, hneg w hw_mem]
      exact (hφ_eq x hxS hx.1).mp (not_lt.mp h_no_pos)
    · rw [Function.notMem_support.mp hxS]
      exact hg_lc.isProbabilityDensity.nonneg x
  refine ⟨hlog_ge_m_le, h_pos_side.2, ?_⟩
  let fR : ℝ → ℝ := fun y ↦ f (-y)
  let gR : ℝ → ℝ := fun y ↦ g (-y)
  have hfR_supp : Function.support fR = interior (Function.support fR) := by
    have hmap : Function.support fR = Homeomorph.neg ℝ ⁻¹' Function.support f := rfl
    rw [hmap, ← (Homeomorph.neg ℝ).preimage_interior]
    congr 1
  have hfR_conv : Convex ℝ (Function.support fR) :=
    hf_conv.linear_preimage (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have hfR_0 : (0 : ℝ) ∈ Function.support fR := by simpa [fR] using h0_mem
  have hfR_nn : ∀ y, 0 ≤ fR y := fun y ↦ hf_nn (-y)
  have hfR_cont : ContinuousOn fR (Function.support fR) :=
    hf_cont.comp continuous_neg.continuousOn fun _ hx ↦ hx
  have hfR_log : ConcaveOn ℝ (Function.support fR) (Real.log ∘ fR) := by
    have h1 : Function.support fR = (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) ⁻¹' Function.support f := by
      ext x; simp [fR]
    have h2 : Real.log ∘ fR = (Real.log ∘ f) ∘ (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by ext x; simp [fR]
    rw [h1, h2]
    exact hlog_f.comp_linearMap _
  have hInt0_neg : IntegrableOn (fun y ↦ gR y - fR y) (Ioi 0) := by
    have himg : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext x; simp
    have hmp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun x ↦ g x - f x) (s := Iio 0)
    change IntegrableOn (fun y ↦ gR y - fR y) (Neg.neg ⁻¹' Iio 0) volume ↔ _ at hmp
    rw [himg] at hmp
    exact hmp.mpr (hg_int.sub hf_int).integrableOn
  have hInt1_neg : IntegrableOn (fun y ↦ (gR y - fR y) * y) (Ioi 0) := by
    have himg : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext x; simp
    have hmp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun x ↦ (g x - f x) * x) (s := Iio 0)
    change IntegrableOn (fun y ↦ (gR y - fR y) * (-y)) (Neg.neg ⁻¹' Iio 0) volume ↔ _ at hmp
    rw [himg] at hmp
    have hrew1 : (fun y ↦ (gR y - fR y) * y) = fun y ↦ -((gR y - fR y) * (-y)) := by
      ext y; ring
    have hrew2 : (fun x ↦ (g x - f x) * x) = fun x ↦ x * g x - x * f x := by ext x; ring
    rw [hrew1]
    exact (hmp.mpr (hrew2 ▸ (hg_x_int.sub hf_x_int).integrableOn)).neg
  have hz0_neg : ∫ y in Ioi 0, (gR y - fR y) = 0 := by
    have h := integral_comp_neg_Ioi (c := (0 : ℝ)) (fun x ↦ g x - f x)
    simp only [neg_zero] at h
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm] at h
    exact h.trans (by rw [integral_sub hg_int.integrableOn hf_int.integrableOn, h0_neg, sub_self])
  have hz1_neg : ∫ y in Ioi 0, (gR y - fR y) * y = 0 := by
    have h_eq : ∫ y in Ioi (0 : ℝ), -((gR y - fR y) * y) = 0 := by
      have h0 := integral_comp_neg_Ioi (c := (0 : ℝ)) (fun x ↦ (g x - f x) * x)
      simp only [neg_zero, mul_neg] at h0
      rw [setIntegral_congr_set Iio_ae_eq_Iic.symm] at h0
      have hrew2 : (fun x ↦ (g x - f x) * x) = fun x ↦ x * g x - x * f x := by ext x; ring
      exact h0.trans (by
        rw [hrew2, integral_sub hg_x_int.integrableOn hf_x_int.integrableOn, h1_neg, sub_self])
    rw [integral_neg, neg_eq_zero] at h_eq
    exact h_eq
  by_cases hb0 : b = 0
  · subst hb0
    have h_ge0 : ∀ x ∈ Iio (0 : ℝ), f x ≤ g x := fun x hx ↦ by
      rcases le_or_gt (-a) x with hax | hax
      · exact hlog_ge_m_le x ⟨by dsimp only [m]; linarith, hx.le⟩
      · have hgx : g x = 0 := twoSidedExpPDFReal_zero_right_of_lt ha hax
        by_contra! hfx_pos
        have hae : (fun y ↦ gR y - fR y) =ᵐ[volume.restrict (Ioi 0)] 0 := by
          by_contra hne
          have h1 : Real.HasWeakSignChangesOnIoi (fun y ↦ gR y - fR y) 1 1 := by
            refine hasWeakSignChanges_one_of_sign 1 (Or.inl rfl) ha ?_ ?_
            · intro y hy
              have hy1 : 0 < y := hy.1
              have hy2 : y < a := hy.2
              have hy_neg : -y ∈ Icc m 0 := ⟨by dsimp only [m]; linarith, by linarith⟩
              have hle := hlog_ge_m_le (-y) hy_neg
              dsimp only [gR, fR]; linarith
            · intro y hy
              have hg0 : twoSidedExpPDFReal a 0 (-y) = 0 :=
                twoSidedExpPDFReal_zero_right_of_lt ha (by linarith [show a < y from hy])
              have hnn := hf_nn (-y)
              dsimp only [gR, fR]; rw [show g (-y) = twoSidedExpPDFReal a 0 (-y) from rfl, hg0]
              linarith
          exact Real.not_hasWeakSignChangesOnIoi_le_one_of_integral_eq_zero hInt0_neg hInt1_neg
            hz0_neg hz1_neg hne le_rfl 1 h1
        have hf_ae0 : f =ᵐ[volume.restrict (Iio (-a))] 0 := by
          have hae' := (ae_restrict_iff' measurableSet_Ioi).mp hae
          have hqmp := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hae'
          refine (ae_restrict_iff' measurableSet_Iio).mpr ?_
          filter_upwards [hqmp] with z hz hz_lt
          have hzn : -z ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith [show z < -a from hz_lt])
          have hdiff := hz hzn
          dsimp only [gR, fR] at hdiff
          rw [neg_neg, Pi.zero_apply] at hdiff
          have hgz : g z = 0 :=
            (twoSidedExpPDFReal_zero_right_of_lt ha hz_lt : twoSidedExpPDFReal a 0 z = 0)
          have hfnn := hf_nn z
          change f z = 0
          linarith
        exfalso
        have hopen : IsOpen (Iio (-a) ∩ Function.support f) := isOpen_Iio.inter
          (by rw [hsupp]; exact isOpen_interior)
        have hpos : 0 < (volume.restrict (Iio (-a))) (Iio (-a) ∩ Function.support f) := by
          rw [Measure.restrict_apply hopen.measurableSet, inter_right_comm, inter_self]
          exact hopen.measure_pos volume ⟨x, hax, Function.mem_support.mpr (by linarith)⟩
        have hnull : (volume.restrict (Iio (-a))) (Iio (-a) ∩ Function.support f) = 0 :=
          measure_mono_null (fun z hz ↦ hz.2) (ae_iff.mp hf_ae0)
        exact hpos.ne' hnull
    have hnn : 0 ≤ᵐ[volume.restrict (Iio 0)] fun x ↦ g x - f x :=
      (ae_restrict_iff' measurableSet_Iio).mpr (ae_of_all _ fun x hx ↦ sub_nonneg.mpr (h_ge0 x hx))
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn (hg_int.sub hf_int).integrableOn).mp
      (by rw [integral_sub hg_int.integrableOn hf_int.integrableOn, h0_neg, sub_self])
    exact Or.inl (hae0.mono fun x hx ↦ sub_eq_zero.mp hx)
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have h_neg_init : ∀ y ∈ Icc (0 : ℝ) (-m), fR y ≤ gR y := fun y hy ↦ by
      refine hlog_ge_m_le (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hgR_eq : ∀ y ≥ (-m),
        gR y = ((a + b)⁻¹ * Real.exp ((a - b) / b)) * Real.exp ((-b⁻¹) * y) := by
      intro y hy
      rcases eq_or_lt_of_le hy with rfl | hgt
      · have heqm : -(-m) = -(a - b) := by dsimp only [m]; ring
        rw [show gR (-m) = twoSidedExpPDFReal a b (-(-m)) from rfl, heqm,
          twoSidedExpPDFReal_of_le ha hb_pos.le le_rfl, mul_assoc]
        have hb0' : b ≠ 0 := hb_pos.ne'
        congr 1
        rw [← Real.exp_add]
        congr 1
        dsimp only [m]
        field_simp
        ring
      · have hlt : -y < -(a - b) := by dsimp only [m] at hgt; linarith
        rw [show gR y = twoSidedExpPDFReal a b (-y) from rfl,
          twoSidedExpPDFReal_of_lt ha.le hb_pos hlt, mul_assoc]
        have hb0' : b ≠ 0 := hb_pos.ne'
        congr 1
        rw [← Real.exp_add]
        congr 1
        field_simp
        ring
    have hR := twoSignChanges_on_Ioi_of_concave_from (by dsimp only [m]; linarith) hfR_supp hfR_conv
      hfR_0 hfR_nn hfR_cont hfR_log hgR_eq (mul_pos (inv_pos.mpr hab_pos) (Real.exp_pos _))
      h_neg_init hInt0_neg hInt1_neg hz0_neg hz1_neg
    rcases hR.2 with hae | ⟨z₁, z₂, hz₁, hz₁₂, hpos1, hneg, hpos2⟩
    · refine Or.inl ?_
      have hae' := (ae_restrict_iff' measurableSet_Ioi).mp hae
      have hqmp := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hae'
      refine (ae_restrict_iff' measurableSet_Iio).mpr ?_
      filter_upwards [hqmp] with x hx hx_lt
      have heq := hx (mem_Ioi.mpr (neg_pos.mpr (mem_Iio.mp hx_lt)))
      dsimp only [gR, fR] at heq; simp only [neg_neg] at heq; exact heq
    · dsimp only [gR, fR] at hpos1 hneg hpos2
      refine Or.inr ⟨-z₁, -z₂, by linarith, by linarith,
        fun x hx ↦ by
          have h1 := hpos1 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
          rw [neg_neg] at h1; exact h1,
        fun x hx ↦ by
          have h2 := hneg (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
          rw [neg_neg] at h2; exact h2,
        fun x hx ↦ by
          have h3 := hpos2 (-x) (mem_Ioi.mpr (by linarith [mem_Iio.mp hx]))
          rw [neg_neg] at h3; exact h3⟩

/-! ### Section 2: Half-Line Convex Moment Reduction (`lm:reduction`) -/

/-- Lemma `lm:reduction` (`\eqref{eq:sup-two-slopes}`, positive half-line) on densities:
if `f` is a centered log-concave density matched with `twoSidedExpPDFReal a b`, then for every
`ψ : ℝ → ℝ` convex on `Ioi 0` and vanishing on `Iic 0`, `∫ ψ(x) f(x) ≤ ∫ ψ(x) g_{a,b}(x)`. -/
theorem integral_convex_Ioi_le_twoSidedExp_density {f : ℝ → ℝ} {a b : ℝ} {ψ : ℝ → ℝ}
    (hcent : IsCenteredDensity f) (hlc : IsLogConcaveDensity f) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hIoi : (twoSidedExpMeasure a b).real (Ioi 0) = ∫ x in Ioi 0, f x)
    (habs : ∫ x, |x| ∂twoSidedExpMeasure a b = ∫ x, |x| * f x)
    (hψ_conv : ConvexOn ℝ (Ioi 0) ψ) (hψ_zero : ∀ x ≤ 0, ψ x = 0)
    (hIntψ_f : Integrable (fun x ↦ ψ x * f x))
    (hIntψ_g : Integrable (fun x ↦ ψ x * twoSidedExpPDFReal a b x)) :
    ∫ x, ψ x * f x ≤ ∫ x, ψ x * twoSidedExpPDFReal a b x := by
  have hM_pos : 0 < ∫ x, |x| * f x := density_firstMoment_pos hcent hlc
  have hab_pos : 0 < a + b := twoSidedExpMeasure_pos_sum ha hb hM_pos habs
  let g := twoSidedExpPDFReal a b
  have hg_lc := isLogConcaveDensity_twoSidedExpPDFReal ha hb hab_pos
  have hg_cent := isCenteredDensity_twoSidedExpPDFReal ha hb hab_pos
  have hsplit_ψ : ∀ {φ : ℝ → ℝ}, Integrable (fun x ↦ ψ x * φ x) →
      ∫ x, ψ x * φ x = ∫ x in Ioi 0, ψ x * φ x := by
    intro φ hInt
    rw [← integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hInt, compl_Iic]
    have hIic : ∫ x in Iic (0 : ℝ), ψ x * φ x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hψ_zero x (mem_Iic.mp hx), zero_mul]
    rw [hIic, zero_add]
  rw [hsplit_ψ hIntψ_f, hsplit_ψ hIntψ_g]
  suffices h0 : 0 ≤ ∫ x in Ioi 0, ψ x * (g x - f x) by
    have hsub : (fun x ↦ ψ x * (g x - f x)) = fun x ↦ ψ x * g x - ψ x * f x := by ext x; ring
    rw [hsub, integral_sub hIntψ_g.integrableOn hIntψ_f.integrableOn] at h0
    linarith
  obtain ⟨h0_pos, h1_pos, h0_neg, h1_neg⟩ :=
    twoSidedExp_halfLine_integrals_eq hcent hlc ha hb hIoi habs
  have hf_os_cent := isCenteredDensity_openSupportDensity hcent hlc
  have hf_os_lc := isLogConcaveDensity_openSupportDensity hlc
  have hf_os_ae : openSupportDensity f =ᵐ[volume] f := openSupportDensity_ae_eq hlc
  let f₀ := openSupportDensity f
  have hIoi₀ : (twoSidedExpMeasure a b).real (Ioi 0) = ∫ x in Ioi 0, f₀ x := by
    rw [hIoi]
    exact (setIntegral_congr_ae measurableSet_Ioi (hf_os_ae.mono fun x hx _ ↦ hx)).symm
  have habs₀ : ∫ x, |x| ∂twoSidedExpMeasure a b = ∫ x, |x| * f₀ x := by
    rw [habs]
    exact (integral_congr_ae (hf_os_ae.mono fun x hx ↦ by dsimp only [f₀]; rw [hx])).symm
  have hint_eq : ∫ x in Ioi 0, ψ x * (g x - f x) = ∫ x in Ioi 0, ψ x * (g x - f₀ x) :=
    setIntegral_congr_ae measurableSet_Ioi (hf_os_ae.mono fun x hx _ ↦ by dsimp only [f₀]; rw [hx])
  rw [hint_eq]
  have hf₀_int : Integrable f₀ volume := hf_os_lc.isProbabilityDensity.integrable
  have hg_int : Integrable g volume := hg_lc.isProbabilityDensity.integrable
  have hf₀_x_int : Integrable (fun x : ℝ ↦ x * f₀ x) volume :=
    hf_os_cent.integrable_smul.congr
      (ae_of_all volume fun x ↦ by dsimp only [f₀]; simp [smul_eq_mul, mul_comm])
  have hg_x_int : Integrable (fun x : ℝ ↦ x * g x) volume :=
    hg_cent.integrable_smul.congr (ae_of_all volume fun x ↦ by simp [g, smul_eq_mul, mul_comm])
  have hIntψ_f₀ : Integrable (fun x ↦ ψ x * f₀ x) volume :=
    hIntψ_f.congr (hf_os_ae.symm.mono fun x hx ↦ by dsimp only [f₀]; rw [hx])
  have hInt0_pos : IntegrableOn (fun x ↦ g x - f₀ x) (Ioi 0) :=
    (hg_int.sub hf₀_int).integrableOn
  have hInt1_pos : IntegrableOn (fun x ↦ x * (g x - f₀ x)) (Ioi 0) := by
    have hrew : (fun x : ℝ ↦ x * (g x - f₀ x)) = fun x ↦ x * g x - x * f₀ x := by ext x; ring
    rw [hrew]; exact (hg_x_int.sub hf₀_x_int).integrableOn
  have hIntψ_pos : IntegrableOn (fun x ↦ ψ x * (g x - f₀ x)) (Ioi 0) := by
    have hrew : (fun x : ℝ ↦ ψ x * (g x - f₀ x)) = fun x ↦ ψ x * g x - ψ x * f₀ x := by
      ext x; ring
    rw [hrew]; exact (hIntψ_g.sub hIntψ_f₀).integrableOn
  have hz0_pos : ∫ x in Ioi 0, (g x - f₀ x) = 0 := by
    rw [integral_sub hg_int.integrableOn hf₀_int.integrableOn]
    have h := (twoSidedExp_halfLine_integrals_eq hf_os_cent hf_os_lc ha hb hIoi₀ habs₀).1
    dsimp only [g, f₀] at h ⊢; linarith
  have hz1_pos : ∫ x in Ioi 0, x * (g x - f₀ x) = 0 := by
    have hrew : (fun x : ℝ ↦ x * (g x - f₀ x)) = fun x ↦ x * g x - x * f₀ x := by ext x; ring
    rw [hrew, integral_sub hg_x_int.integrableOn hf₀_x_int.integrableOn,
      (twoSidedExp_halfLine_integrals_eq hf_os_cent hf_os_lc ha hb hIoi₀ habs₀).2.1, sub_self]
  rcases le_or_gt b a with hba | hab_lt
  · have ha_pos : 0 < a := by linarith
    have hpat := (twoSidedExp_signPattern_of_ge
      (by rw [support_openSupportDensity_eq f, interior_interior])
      (convex_support_openSupportDensity hlc) (zero_mem_support_openSupportDensity hcent hlc)
      (openSupportDensity_nonneg hlc)
      ((continuousOn_openSupportDensity hlc).mono (by rw [support_openSupportDensity_eq f]))
      (concaveOn_log_openSupportDensity hlc) hf_os_cent hf_os_lc hb hba ha_pos hIoi₀ habs₀).2.1
    rcases hpat with hae | ⟨x₁, x₂, hx₁, hx₁₂, hpos1, hneg, hpos2⟩
    · have hae' := (ae_restrict_iff' measurableSet_Ioi).mp hae
      have h0 : ∫ x in Ioi (0 : ℝ), ψ x * (g x - f₀ x) = ∫ x in Ioi (0 : ℝ), (0 : ℝ) :=
        setIntegral_congr_ae measurableSet_Ioi (hae'.mono fun x hx hx_mem ↦ by
          change ψ x * (twoSidedExpPDFReal a b x - openSupportDensity f x) = 0
          rw [hx hx_mem, sub_self, mul_zero])
      simp only [integral_zero] at h0
      exact le_of_eq h0.symm
    · exact integral_convex_Ioi_nonneg_of_twoSignChanges hψ_conv hInt0_pos hInt1_pos hIntψ_pos
        hz0_pos hz1_pos hx₁ hx₁₂ hpos1 hneg hpos2
  · have hb_pos : 0 < b := by linarith
    let fR : ℝ → ℝ := fun x ↦ f₀ (-x)
    let gR : ℝ → ℝ := twoSidedExpPDFReal b a
    have hfR_supp : Function.support fR = interior (Function.support fR) := by
      have hmap : Function.support fR = Homeomorph.neg ℝ ⁻¹' Function.support f₀ := rfl
      rw [hmap, support_openSupportDensity_eq f, ← (Homeomorph.neg ℝ).preimage_interior,
        interior_interior]
    have hfR_conv : Convex ℝ (Function.support fR) :=
      (convex_support_openSupportDensity hlc).linear_preimage (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    have hfR_0 : (0 : ℝ) ∈ Function.support fR := by
      simpa [fR] using zero_mem_support_openSupportDensity hcent hlc
    have hfR_nn : ∀ x, 0 ≤ fR x := fun x ↦ openSupportDensity_nonneg hlc (-x)
    have hfR_cont : ContinuousOn fR (Function.support fR) :=
      (continuousOn_openSupportDensity hlc).comp continuous_neg.continuousOn fun x hx ↦ by
        rw [← support_openSupportDensity_eq f]; exact hx
    have hfR_log : ConcaveOn ℝ (Function.support fR) (Real.log ∘ fR) := by
      have h1 : Function.support fR = (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) ⁻¹' Function.support f₀ := by
        ext x; simp [fR]
      have h2 : Real.log ∘ fR = (Real.log ∘ f₀) ∘ (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by ext x; simp [fR]
      rw [h1, h2]
      exact (concaveOn_log_openSupportDensity hlc).comp_linearMap _
    have hfR_cent : IsCenteredDensity fR := isCenteredDensity_comp_neg hf_os_cent
    have hfR_lc : IsLogConcaveDensity fR := isLogConcaveDensity_comp_neg hf_os_lc
    have hIoiR : (twoSidedExpMeasure b a).real (Ioi 0) = ∫ x in Ioi 0, fR x := by
      rw [twoSidedExpMeasure_real_Ioi_swap b a]
      have hsum_g := twoSidedExpMeasure_real_Iio_add_Ioi a b (ha := ha) (hb := hb) (hab := hab_pos)
      have hsum_f := density_Iio_add_Ioi_eq_one hf_os_lc
      have h0 := integral_comp_neg_Ioi (c := (0 : ℝ)) f₀
      simp only [neg_zero] at h0
      rw [setIntegral_congr_set Iio_ae_eq_Iic.symm] at h0
      have hIio : ∫ x in Iio 0, f₀ x = (twoSidedExpMeasure a b).real (Iio 0) := by
        linarith [hIoi₀]
      rw [show ∫ x in Ioi 0, fR x = ∫ x in Iio 0, f₀ x from h0, hIio]
    have habsR : ∫ x, |x| ∂twoSidedExpMeasure b a = ∫ x, |x| * fR x := by
      have h1 : ∫ x, |x| ∂twoSidedExpMeasure b a = ∫ x, |x| ∂twoSidedExpMeasure a b := by
        rw [← map_neg_twoSidedExpMeasure a b,
          integral_map measurable_neg.aemeasurable measurable_abs_real_red.aestronglyMeasurable]
        simp_rw [abs_neg]
      have h2 : ∫ x, |x| * fR x = ∫ x, |x| * f₀ x := by
        have h := (Measure.measurePreserving_neg volume).integral_comp
          (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x ↦ |x| * f₀ x)
        simpa [fR, abs_neg] using h
      rw [h1, h2, habs₀]
    have hpatR := (twoSidedExp_signPattern_of_ge hfR_supp hfR_conv hfR_0 hfR_nn hfR_cont hfR_log
      hfR_cent hfR_lc ha hab_lt.le hb_pos hIoiR habsR).2.2
    have hg_eq_gR : (fun x : ℝ ↦ gR (-x)) =ᵐ[volume] g := by
      simpa [gR, g] using twoSidedExpPDFReal_neg_ae b a
    rcases hpatR with haeR | ⟨y₁, y₂, hy₂₁, hy₁, hpos1, hneg, hpos2⟩
    · have hae_pos : (fun x ↦ g x - f₀ x) =ᵐ[volume.restrict (Ioi 0)] 0 := by
        have h1 : (fun x ↦ gR (-x) - f₀ x) =ᵐ[volume.restrict (Ioi 0)] 0 := by
          have haeR' := (ae_restrict_iff' measurableSet_Iio).mp haeR
          have hqmp := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae haeR'
          refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
          filter_upwards [hqmp] with x hx hx_pos
          have h := hx (mem_Iio.mpr (neg_lt_zero.mpr (mem_Ioi.mp hx_pos)))
          dsimp only [gR, fR] at h
          rw [neg_neg] at h
          exact sub_eq_zero.mpr h
        have h2 := ae_restrict_of_ae hg_eq_gR (s := Ioi (0 : ℝ))
        filter_upwards [h1, h2] with x hx1 hx2
        rw [← hx2]
        exact hx1
      have h0 : ∫ x in Ioi 0, ψ x * (g x - f₀ x) = ∫ _ in Ioi (0 : ℝ), (0 : ℝ) :=
        setIntegral_congr_ae measurableSet_Ioi
          (((ae_restrict_iff' measurableSet_Ioi).mp hae_pos).mono fun x hx x_mem ↦ by
            have h := hx x_mem; dsimp only [Pi.zero_apply] at h; rw [h, mul_zero])
      rw [h0, integral_zero]
    · rcases ha.eq_or_lt with rfl | ha_pos
      · have hy₁_pos : 0 < -y₁ := neg_pos.mpr hy₁
        have hgw_ne : ∀ {w : ℝ}, w ≠ b → twoSidedExpPDFReal b 0 (-w) = g w := fun hw ↦ by
          rcases lt_or_gt_of_ne hw with hwb | hwb
          · rw [show g _ = twoSidedExpPDFReal 0 b _ from rfl,
              twoSidedExpPDFReal_of_le hb_pos le_rfl (by linarith),
              twoSidedExpPDFReal_of_lt le_rfl hb_pos (by linarith)]
            have hb0' : b ≠ 0 := hb_pos.ne'
            congr 1; · ring
            congr 1; field_simp; ring
          · rw [show g _ = twoSidedExpPDFReal 0 b _ from rfl,
              twoSidedExpPDFReal_zero_right_of_lt hb_pos (by linarith),
              twoSidedExpPDFReal_zero_left_of_le hb_pos hwb.le]
        have hpos_z : ∀ w ∈ Ioo (0 : ℝ) (-y₁) \ {b}, 0 ≤ g w - f₀ w := fun w hw ↦ by
          have hle := hpos1 (-w) ⟨by linarith [hw.1.2], by linarith [hw.1.1]⟩
          dsimp only [fR] at hle; rwa [neg_neg, hgw_ne hw.2] at hle
        have hneg_w : ∀ w ∈ Ioo (-y₁) (-y₂) \ {b}, g w - f₀ w ≤ 0 := fun w hw ↦ by
          have hle := hneg (-w) ⟨by linarith [hw.1.2], by linarith [hw.1.1]⟩
          dsimp only [fR] at hle; rwa [neg_neg, hgw_ne hw.2] at hle
        have hpos2_w : ∀ w ∈ Ioi (-y₂) \ {b}, 0 ≤ g w - f₀ w := fun w hw ↦ by
          have hle := hpos2 (-w) (mem_Iio.mpr (by linarith [mem_Ioi.mp hw.1]))
          dsimp only [fR] at hle; rwa [neg_neg, hgw_ne hw.2] at hle
        have hpos1_all : ∀ w ∈ Ioo 0 (-y₁), 0 ≤ g w - f₀ w := fun w hw ↦ by
          by_cases hwb : w = b
          · subst hwb
            by_cases hbS : w ∈ Function.support f₀
            · exfalso
              have hopenS : IsOpen (Function.support f₀) := by
                rw [support_openSupportDensity_eq f]; exact isOpen_interior
              have hnhds := (hopenS.inter isOpen_Ioo).mem_nhds ⟨hbS, hw⟩
              obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hnhds
              let w' := w + r / 2
              have hw'_mem : w' ∈ Metric.ball w r := by
                rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by dsimp only [w']; linarith)]
                dsimp only [w']; linarith
              obtain ⟨hw'S, hw'Ioo⟩ := hr hw'_mem
              have hw'_gt : w < w' := by dsimp only [w']; linarith
              have h0 := hpos_z w' ⟨hw'Ioo, hw'_gt.ne'⟩
              have hgw' : g w' = 0 := twoSidedExpPDFReal_zero_left_of_le hb_pos hw'_gt.le
              have hfw'_pos : 0 < f₀ w' := lt_of_le_of_ne (openSupportDensity_nonneg hlc w')
                (Ne.symm (Function.mem_support.mp hw'S))
              linarith
            · rw [Function.notMem_support.mp hbS, sub_zero]
              exact (isLogConcaveDensity_twoSidedExpPDFReal
                le_rfl hb_pos.le hab_pos).isProbabilityDensity.nonneg w
          · exact hpos_z w ⟨hw, hwb⟩
        have hneg_all : ∀ w ∈ Ioo (-y₁) (-y₂), g w - f₀ w ≤ 0 := fun w hw ↦ by
          by_cases hwb : w = b
          · subst hwb
            have hgb : g w = 0 := twoSidedExpPDFReal_zero_left_of_le hb_pos le_rfl
            have hfnn := openSupportDensity_nonneg hlc w
            linarith
          · exact hneg_w w ⟨hw, hwb⟩
        have hpos2_all : ∀ w ∈ Ioi (-y₂), 0 ≤ g w - f₀ w := fun w hw ↦ by
          by_cases hwb : w = b
          · subst hwb
            by_cases hbS : w ∈ Function.support f₀
            · exfalso
              have hopenS : IsOpen (Function.support f₀) := by
                rw [support_openSupportDensity_eq f]; exact isOpen_interior
              have hnhds := (hopenS.inter isOpen_Ioi).mem_nhds ⟨hbS, hw⟩
              obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hnhds
              let w' := w + r / 2
              have hw'_mem : w' ∈ Metric.ball w r := by
                rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by dsimp only [w']; linarith)]
                dsimp only [w']; linarith
              obtain ⟨hw'S, hw'Ioi⟩ := hr hw'_mem
              have hw'_gt : w < w' := by dsimp only [w']; linarith
              have h0 := hpos2_w w' ⟨hw'Ioi, hw'_gt.ne'⟩
              have hgw' : g w' = 0 := twoSidedExpPDFReal_zero_left_of_le hb_pos hw'_gt.le
              have hfw'_pos : 0 < f₀ w' := lt_of_le_of_ne (openSupportDensity_nonneg hlc w')
                (Ne.symm (Function.mem_support.mp hw'S))
              linarith
            · rw [Function.notMem_support.mp hbS, sub_zero]
              exact (isLogConcaveDensity_twoSidedExpPDFReal
                le_rfl hb_pos.le hab_pos).isProbabilityDensity.nonneg w
          · exact hpos2_w w ⟨hw, hwb⟩
        exact integral_convex_Ioi_nonneg_of_twoSignChanges hψ_conv hInt0_pos hInt1_pos
          hIntψ_pos hz0_pos hz1_pos hy₁_pos (by linarith) hpos1_all hneg_all hpos2_all
      · have hg_pt : ∀ x : ℝ, twoSidedExpPDFReal b a (-x) = g x := fun x ↦
          twoSidedExpPDFReal_neg_of_pos hb_pos ha_pos x
        have hpos1' : ∀ x ∈ Ioo 0 (-y₁), 0 ≤ g x - f₀ x := fun x hx ↦ by
          have h := hpos1 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
          dsimp only [fR] at h; rwa [neg_neg, hg_pt x] at h
        have hneg' : ∀ x ∈ Ioo (-y₁) (-y₂), g x - f₀ x ≤ 0 := fun x hx ↦ by
          have h := hneg (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
          dsimp only [fR] at h; rwa [neg_neg, hg_pt x] at h
        have hpos2' : ∀ x ∈ Ioi (-y₂), 0 ≤ g x - f₀ x := fun x hx ↦ by
          have h := hpos2 (-x) (mem_Iio.mpr (by linarith [mem_Ioi.mp hx]))
          dsimp only [fR] at h; rwa [neg_neg, hg_pt x] at h
        exact integral_convex_Ioi_nonneg_of_twoSignChanges hψ_conv hInt0_pos hInt1_pos hIntψ_pos
          hz0_pos hz1_pos (by linarith) (by linarith) hpos1' hneg' hpos2'

private lemma measurable_of_convexOn_Ioi_zero {ψ : ℝ → ℝ}
    (hψ_conv : ConvexOn ℝ (Ioi 0) ψ) (hψ_zero : ∀ x ≤ 0, ψ x = 0) :
    Measurable ψ := by
  have hcont : ContinuousOn ψ (Ioi 0) := hψ_conv.continuousOn isOpen_Ioi
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hsplit : ψ ⁻¹' U = (Ioi (0 : ℝ) ∩ ψ ⁻¹' U) ∪ (Iic (0 : ℝ) ∩ ψ ⁻¹' U) := by
    rw [← union_inter_distrib_right, Ioi_union_Iic, univ_inter]
  rw [hsplit]
  refine (hcont.isOpen_inter_preimage isOpen_Ioi hU).measurableSet.union ?_
  by_cases h0 : (0 : ℝ) ∈ U
  · convert measurableSet_Iic (a := (0 : ℝ)) using 1
    ext x; simp only [mem_inter_iff, mem_Iic, mem_preimage, and_iff_left_iff_imp]
    exact fun hx ↦ hψ_zero x hx ▸ h0
  · convert MeasurableSet.empty using 1
    ext x; simp only [mem_inter_iff, mem_Iic, mem_preimage, mem_empty_iff_false, iff_false, not_and]
    exact fun hx hU' ↦ h0 (hψ_zero x hx ▸ hU')

/-- Lemma `lm:reduction` (`\eqref{eq:sup-two-slopes}`, positive half-line): for any centered
log-concave random variable `X` with matched `(a, b)` and `ψ : ℝ → ℝ` convex on `(0, ∞)` and zero
outside, `E[ψ(X / E|X|)] ≤ E[ψ(X_{a,b} / E|X_{a,b}|)]`. -/
theorem integral_convex_Ioi_le_twoSidedExp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b : ℝ} {ψ : ℝ → ℝ}
    (hXm : AEMeasurable X P) (hX : IsLogConcaveMeasure (P.map X)) (hmean : ∫ ω, X ω ∂P = 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hIoi : (twoSidedExpMeasure a b).real (Ioi 0) = (P.map X).real (Ioi 0))
    (habs : ∫ x, |x| ∂twoSidedExpMeasure a b = ∫ ω, |X ω| ∂P)
    (hψ_conv : ConvexOn ℝ (Ioi 0) ψ) (hψ_zero : ∀ x ≤ 0, ψ x = 0)
    (hIntψ_X : Integrable (fun ω ↦ ψ (X ω / ∫ ω', |X ω'| ∂P)) P)
    (hIntψ_g : Integrable (fun x ↦ ψ (x / ∫ y, |y| ∂twoSidedExpMeasure a b))
      (twoSidedExpMeasure a b)) :
    ∫ ω, ψ (X ω / ∫ ω', |X ω'| ∂P) ∂P ≤
      ∫ x, ψ (x / ∫ y, |y| ∂twoSidedExpMeasure a b) ∂twoSidedExpMeasure a b := by
  have hψ_meas : Measurable ψ := measurable_of_convexOn_Ioi_zero hψ_conv hψ_zero
  obtain ⟨f, hf_cent, hf_lc, _, hmap⟩ := exists_openSupportDensity_of_isLogConcave hXm hX hmean
  have hf_aem : AEMeasurable f volume := hf_lc.isProbabilityDensity.integrable.aemeasurable
  have hf_nn : ∀ x, 0 ≤ f x := hf_lc.isProbabilityDensity.nonneg
  have hIoi_f : (twoSidedExpMeasure a b).real (Ioi 0) = ∫ x in Ioi 0, f x := by
    rw [hIoi, hmap, measureReal_def, withDensity_apply _ measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal hf_lc.isProbabilityDensity.integrable.integrableOn
        (ae_of_all _ hf_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hf_nn x)]
  have habs_f : ∫ x, |x| ∂twoSidedExpMeasure a b = ∫ x, |x| * f x := by
    rw [habs, ← integral_map hXm measurable_abs_real_red.aestronglyMeasurable, hmap,
      integral_withDensity_ofReal hf_aem (ae_of_all volume hf_nn)]
    exact integral_congr_ae (ae_of_all volume fun x ↦ by simp [smul_eq_mul, mul_comm])
  set M : ℝ := ∫ x, |x| * f x
  have hM_pos : 0 < M := density_firstMoment_pos hf_cent hf_lc
  have hab_pos : 0 < a + b := twoSidedExpMeasure_pos_sum ha hb hM_pos habs_f
  have hMX : ∫ ω', |X ω'| ∂P = M := by
    rw [← integral_map hXm measurable_abs_real_red.aestronglyMeasurable, hmap,
      integral_withDensity_ofReal hf_aem (ae_of_all volume hf_nn)]
    exact integral_congr_ae (ae_of_all volume fun x ↦ by simp [smul_eq_mul, mul_comm])
  let ψM : ℝ → ℝ := fun x ↦ ψ (x / M)
  have hψM_conv : ConvexOn ℝ (Ioi 0) ψM := by
    refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
    dsimp only [ψM]
    rw [show (u • x + v • y) / M = u • (x / M) + v • (y / M) by simp only [smul_eq_mul]; ring]
    exact hψ_conv.2 (div_pos hx hM_pos) (div_pos hy hM_pos) hu hv huv
  have hψM_zero : ∀ x ≤ 0, ψM x = 0 := fun x hx ↦
    hψ_zero (x / M) (div_nonpos_of_nonpos_of_nonneg hx hM_pos.le)
  have hψM_meas : Measurable ψM := hψ_meas.comp (measurable_id.div_const M)
  have hInt_f : Integrable (fun x ↦ ψM x * f x) volume := by
    have h1 : Integrable ψM (P.map X) :=
      (integrable_map_measure hψM_meas.aestronglyMeasurable hXm).2
        (show Integrable (fun ω ↦ ψ (X ω / M)) P by rwa [← hMX])
    rw [hmap, integrable_withDensity_ofReal_iff hf_aem (ae_of_all volume hf_nn)] at h1
    exact h1.congr (ae_of_all volume fun x ↦ by simp [smul_eq_mul, mul_comm])
  have hInt_g : Integrable (fun x ↦ ψM x * twoSidedExpPDFReal a b x) volume := by
    have h1 : Integrable ψM (twoSidedExpMeasure a b) := by simpa [habs_f, ψM] using hIntψ_g
    rw [twoSidedExpMeasure_eq_withDensity ha hb hab_pos, funext (twoSidedExpPDF_eq_ofReal a b),
      integrable_withDensity_ofReal_iff (measurable_twoSidedExpPDFReal a b).aemeasurable
        (ae_of_all volume (twoSidedExpPDFReal_nonneg a b))] at h1
    exact h1.congr (ae_of_all volume fun x ↦ by simp [smul_eq_mul, mul_comm])
  have hLHS : ∫ ω, ψ (X ω / ∫ ω', |X ω'| ∂P) ∂P = ∫ x, ψM x * f x := by
    rw [hMX]
    change ∫ ω, ψM (X ω) ∂P = ∫ x, ψM x * f x
    rw [(integral_map hXm hψM_meas.aestronglyMeasurable).symm, hmap,
      integral_withDensity_ofReal hf_aem (ae_of_all volume hf_nn)]
    exact integral_congr_ae (ae_of_all volume fun x ↦ by simp [smul_eq_mul, mul_comm])
  have hRHS : ∫ x, ψ (x / ∫ y, |y| ∂twoSidedExpMeasure a b) ∂twoSidedExpMeasure a b =
      ∫ x, ψM x * twoSidedExpPDFReal a b x := by
    rw [habs_f, twoSidedExpMeasure_eq_withDensity ha hb hab_pos,
      funext (twoSidedExpPDF_eq_ofReal a b),
      integral_withDensity_ofReal (measurable_twoSidedExpPDFReal a b).aemeasurable
        (ae_of_all volume (twoSidedExpPDFReal_nonneg a b))]
    exact integral_congr_ae (ae_of_all volume fun x ↦ by simp [ψM, smul_eq_mul, mul_comm])
  rw [hLHS, hRHS]
  exact integral_convex_Ioi_le_twoSidedExp_density hf_cent hf_lc ha hb hIoi_f habs_f
    hψM_conv hψM_zero hInt_f hInt_g

/-- Lemma `lm:reduction` (`\eqref{eq:sup-two-slopes}`, negative half-line): for any centered
log-concave random variable `X` with matched `(a, b)` and `ψ : ℝ → ℝ` convex on `(-∞, 0)` and zero
outside, `E[ψ(X / E|X|)] ≤ E[ψ(X_{a,b} / E|X_{a,b}|)]`. -/
theorem integral_convex_Iio_le_twoSidedExp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b : ℝ} {ψ : ℝ → ℝ}
    (hXm : AEMeasurable X P) (hX : IsLogConcaveMeasure (P.map X)) (hmean : ∫ ω, X ω ∂P = 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hIoi : (twoSidedExpMeasure a b).real (Ioi 0) = (P.map X).real (Ioi 0))
    (habs : ∫ x, |x| ∂twoSidedExpMeasure a b = ∫ ω, |X ω| ∂P)
    (hψ_conv : ConvexOn ℝ (Iio 0) ψ) (hψ_zero : ∀ x ≥ 0, ψ x = 0)
    (hIntψ_X : Integrable (fun ω ↦ ψ (X ω / ∫ ω', |X ω'| ∂P)) P)
    (hIntψ_g : Integrable (fun x ↦ ψ (x / ∫ y, |y| ∂twoSidedExpMeasure a b))
      (twoSidedExpMeasure a b)) :
    ∫ ω, ψ (X ω / ∫ ω', |X ω'| ∂P) ∂P ≤
      ∫ x, ψ (x / ∫ y, |y| ∂twoSidedExpMeasure a b) ∂twoSidedExpMeasure a b := by
  let Y : Ω → ℝ := fun ω ↦ -X ω
  let ψR : ℝ → ℝ := fun x ↦ ψ (-x)
  have hYm : AEMeasurable Y P := measurable_neg.comp_aemeasurable hXm
  have hmapY : P.map Y = (P.map X).map Neg.neg := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs, Measure.map_apply_of_aemeasurable hYm hs,
      Measure.map_apply_of_aemeasurable hXm (measurable_neg hs)]; rfl
  have hY : IsLogConcaveMeasure (P.map Y) := hmapY ▸ hX.map_linearEquiv (LinearEquiv.neg ℝ)
  have hmeanY : ∫ ω, Y ω ∂P = 0 := by dsimp only [Y]; rw [integral_neg, hmean, neg_zero]
  have habsY : ∫ ω', |Y ω'| ∂P = ∫ ω', |X ω'| ∂P := by dsimp only [Y]; simp_rw [abs_neg]
  have habs_g_swap : ∫ x, |x| ∂twoSidedExpMeasure b a = ∫ y, |y| ∂twoSidedExpMeasure a b := by
    rw [← map_neg_twoSidedExpMeasure a b,
      integral_map measurable_neg.aemeasurable measurable_abs_real_red.aestronglyMeasurable]
    simp_rw [abs_neg]
  have hIoiY : (twoSidedExpMeasure b a).real (Ioi 0) = (P.map Y).real (Ioi 0) := by
    rw [twoSidedExpMeasure_real_Ioi_swap b a, hmapY]
    have himg : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
    have hunion : Iio (0 : ℝ) ∪ Ioi 0 = ({0} : Set ℝ)ᶜ := by
      ext x; simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
      exact ne_iff_lt_or_gt.symm
    obtain ⟨f, hf_cent, hf_lc, _, hmap⟩ := exists_openSupportDensity_of_isLogConcave hXm hX hmean
    have habs_f : ∫ x, |x| ∂twoSidedExpMeasure a b = ∫ x, |x| * f x := by
      rw [habs, ← integral_map hXm measurable_abs_real_red.aestronglyMeasurable, hmap,
        integral_withDensity_ofReal hf_lc.isProbabilityDensity.integrable.aemeasurable
          (ae_of_all volume hf_lc.isProbabilityDensity.nonneg)]
      exact integral_congr_ae (ae_of_all volume fun x ↦ by simp [smul_eq_mul, mul_comm])
    have hab_pos : 0 < a + b :=
      twoSidedExpMeasure_pos_sum ha hb (density_firstMoment_pos hf_cent hf_lc) habs_f
    have h0_X : (P.map X) {0} = 0 := by
      rw [hmap, withDensity_apply _ (measurableSet_singleton (0 : ℝ))]; simp
    have _ : IsProbabilityMeasure (P.map X) := hX.isProbabilityMeasure
    have _ : IsProbabilityMeasure (twoSidedExpMeasure a b) :=
      isProbabilityMeasure_twoSidedExpMeasure a b
    have hsum_ab := twoSidedExpMeasure_real_Iio_add_Ioi a b (ha := ha) (hb := hb) (hab := hab_pos)
    have hsum_X : (P.map X).real (Iio 0) + (P.map X).real (Ioi 0) = 1 := by
      rw [← measureReal_union Ioi_disjoint_Iio_same.symm measurableSet_Ioi, hunion,
        measureReal_compl (measurableSet_singleton (0 : ℝ))]
      simp [measureReal_def, h0_X]
    have hneg_eq : ((P.map X).map Neg.neg).real (Ioi 0) = (P.map X).real (Iio 0) := by
      simp only [measureReal_def]
      rw [Measure.map_apply measurable_neg measurableSet_Ioi, himg]
    rw [hneg_eq]; linarith
  have hψR_conv : ConvexOn ℝ (Ioi 0) ψR := by
    have h1 : Ioi (0 : ℝ) = (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) ⁻¹' Iio 0 := by ext x; simp
    have h2 : ψR = ψ ∘ (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by ext x; simp [ψR]
    rw [h1, h2]; exact hψ_conv.comp_linearMap _
  have hψR_zero : ∀ x ≤ 0, ψR x = 0 := fun x hx ↦ hψ_zero (-x) (by linarith)
  have hψR_meas : Measurable ψR := measurable_of_convexOn_Ioi_zero hψR_conv hψR_zero
  have hIntY : Integrable (fun ω ↦ ψR (Y ω / ∫ ω', |Y ω'| ∂P)) P := by
    have heq : (fun ω ↦ ψR (Y ω / ∫ ω', |Y ω'| ∂P)) = fun ω ↦ ψ (X ω / ∫ ω', |X ω'| ∂P) := by
      ext ω; dsimp only [ψR, Y]; rw [habsY, neg_div, neg_neg]
    rwa [heq]
  let φg : ℝ → ℝ := fun x ↦ ψR (x / ∫ y, |y| ∂twoSidedExpMeasure b a)
  have hφg_meas : Measurable φg := hψR_meas.comp (measurable_id.div_const _)
  have hIntgR : Integrable φg (twoSidedExpMeasure b a) := by
    rw [← map_neg_twoSidedExpMeasure a b,
      integrable_map_measure hφg_meas.aestronglyMeasurable measurable_neg.aemeasurable]
    have heq : φg ∘ Neg.neg = fun x ↦ ψ (x / ∫ y, |y| ∂twoSidedExpMeasure a b) := by
      ext x; dsimp only [φg, ψR, Function.comp_apply]; rw [habs_g_swap, neg_div, neg_neg]
    rwa [heq]
  have hmain := integral_convex_Ioi_le_twoSidedExp hYm hY hmeanY hb ha hIoiY
    (habs_g_swap.trans (habs.trans habsY.symm)) hψR_conv hψR_zero hIntY hIntgR
  have hLHS_eq : ∫ ω, ψR (Y ω / ∫ ω', |Y ω'| ∂P) ∂P = ∫ ω, ψ (X ω / ∫ ω', |X ω'| ∂P) ∂P :=
    integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only [ψR, Y]; rw [habsY, neg_div, neg_neg])
  have hRHS_eq : ∫ x, φg x ∂twoSidedExpMeasure b a =
      ∫ x, ψ (x / ∫ y, |y| ∂twoSidedExpMeasure a b) ∂twoSidedExpMeasure a b := by
    rw [← map_neg_twoSidedExpMeasure a b,
      integral_map measurable_neg.aemeasurable hφg_meas.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only [φg, ψR]; rw [habs_g_swap, neg_div, neg_neg])
  rwa [hLHS_eq, hRHS_eq] at hmain

end Papers.arxiv_2505_00944
