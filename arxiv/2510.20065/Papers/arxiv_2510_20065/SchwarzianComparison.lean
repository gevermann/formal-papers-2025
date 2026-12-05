module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Arbelaez, Martin Chuaqui, Rodrigo
   Hernandez, Willy Sierra, "On the localization of the poles of the best Mobius approximations
   of f", arXiv:2510.20065, https://arxiv.org/abs/2510.20065. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20065.Basic
public import PaperLib.Analysis.Complex.SchwarzianZero
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.Conformal.PreSchwarzian

/-!
# Nehari Classes and Schwarzian Pre-Schwarzian Comparison

Formalizes the Nehari classes $N$ and $N_0$ and Lemma 5.1 of Section 5 of Hugo Arbeláez,
Martin Chuaqui, Rodrigo Hernández, and Willy Sierra, *On the localization of the poles of the best
Möbius approximations of $f$* (`arXiv:2510.20065`, `BMA-Polos_1.tex`, lines 597–610).

## Main declarations

* `Papers.«arxiv-2510.20065».IsInNehariClass`,
  `Papers.«arxiv-2510.20065».IsInNehariNormalizedClass`,
  `Papers.«arxiv-2510.20065».id_isInNehariNormalizedClass`: Nehari classes $N$, $N_0$, `id ∈ N₀`.
* `Papers.«arxiv-2510.20065».deriv_real_im_zero`,
  `Papers.«arxiv-2510.20065».iteratedDeriv_real_im_zero`,
  `Papers.«arxiv-2510.20065».preSchwarzian_real_im_zero`,
  `Papers.«arxiv-2510.20065».schwarzian_real_im_zero`: real-axis reality on `(-1, 1)`.
* `Papers.«arxiv-2510.20065».lemma_5_1_ineq`, `Papers.«arxiv-2510.20065».lemma_5_1`: Riccati
  comparison `‖(f'' / f')(z)‖ ≤ ((F'' / F')(|z|)).re` under `‖S f z‖ ≤ (S F |z|).re`.
* `Papers.«arxiv-2510.20065».lemma_5_1_eq_iff`,
  `Papers.«arxiv-2510.20065».lemma_5_1_counterexample`: equality iff `f z = u⁻¹ * F (u * z)`
  (`u = |z₀| / z₀`) and counterexample to the literal equality claim `f = F`.
-/

@[expose] public section

namespace Papers.arxiv_2510_20065

open Complex Metric Set Topology Filter

/-! ### Nehari classes `N` and `N₀` -/

section NehariDefs

/-- A locally univalent holomorphic function `f : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1` belongs to the
Nehari class `N` if `‖TauCeti.schwarzian f z‖ ≤ 2 / (1 - ‖z‖ ^ 2) ^ 2` on `Metric.ball 0 1`. -/
def IsInNehariClass (f : ℂ → ℂ) : Prop :=
  IsLocallyUnivalentOnDisc f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖TauCeti.schwarzian f z‖ ≤ 2 / (1 - ‖z‖ ^ 2) ^ 2

/-- Definitional formula for `IsInNehariClass`. -/
theorem isInNehariClass_def : IsInNehariClass = fun f ↦ IsLocallyUnivalentOnDisc f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖TauCeti.schwarzian f z‖ ≤ 2 / (1 - ‖z‖ ^ 2) ^ 2 := rfl

/-- Definitional characterization of `IsInNehariClass`. -/
@[simp, grind =]
theorem isInNehariClass_iff {f : ℂ → ℂ} : IsInNehariClass f ↔ IsLocallyUnivalentOnDisc f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖TauCeti.schwarzian f z‖ ≤ 2 / (1 - ‖z‖ ^ 2) ^ 2 := Iff.rfl

/-- A function `f : ℂ → ℂ` belongs to the normalized Nehari class `N₀` if it lies in
`IsInNehariClass` and satisfies `f 0 = 0`, `deriv f 0 = 1`, and `iteratedDeriv 2 f 0 = 0`. -/
def IsInNehariNormalizedClass (f : ℂ → ℂ) : Prop :=
  IsInNehariClass f ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧ iteratedDeriv 2 f 0 = 0

/-- Definitional formula for `IsInNehariNormalizedClass`. -/
theorem isInNehariNormalizedClass_def : IsInNehariNormalizedClass = fun f ↦
    IsInNehariClass f ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧ iteratedDeriv 2 f 0 = 0 := rfl

/-- Definitional characterization of `IsInNehariNormalizedClass`. -/
@[simp, grind =]
theorem isInNehariNormalizedClass_iff {f : ℂ → ℂ} : IsInNehariNormalizedClass f ↔
    IsInNehariClass f ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧ iteratedDeriv 2 f 0 = 0 := Iff.rfl

/-- The identity function `id : ℂ → ℂ` belongs to the normalized Nehari class `N₀`. -/
theorem id_isInNehariNormalizedClass : IsInNehariNormalizedClass id := by
  refine ⟨⟨⟨differentiableOn_id, fun z _ ↦ by simp⟩, fun z _ ↦ ?_⟩, rfl, by simp,
    by simp [iteratedDeriv_succ']⟩
  have hid : (id : ℂ → ℂ) = fun y ↦ 1 * y + 0 := by ext y; simp
  rw [hid, TauCeti.schwarzian_affine, norm_zero]; positivity

end NehariDefs

/-! ### Reality along the real axis -/

section RealAxisHelpers

private lemma ofReal_mem_ball_iff {x : ℝ} :
    (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 ↔ x ∈ Set.Ioo (-1 : ℝ) 1 := by simp [Metric.mem_ball, abs_lt]

private lemma ofReal_mem_ball_of_Icc {r₀ t : ℝ} (hr₀ : r₀ < 1) (ht : t ∈ Set.Icc 0 r₀) :
    (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
  ofReal_mem_ball_iff.mpr ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hr₀⟩

private lemma eq_ofReal_re_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : z = (z.re : ℂ) :=
  Complex.ext rfl (by simp [hz])

private lemma mul_mem_ball {u z : ℂ} (hu : ‖u‖ = 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    u * z ∈ Metric.ball (0 : ℂ) 1 := by
  simpa [mem_ball_zero_iff, norm_mul, hu] using mem_ball_zero_iff.mp hz

private lemma norm_ofReal_mul_unit {t : ℝ} {w : ℂ} (ht : 0 ≤ t) (hw : ‖w‖ = 1) :
    ‖(t : ℂ) * w‖ = t := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, hw, mul_one]

/-- If `g : ℂ → ℂ` is holomorphic on `Metric.ball 0 1` and takes real values on `(-1, 1)`,
then `deriv g` also takes real values on `(-1, 1)`. -/
theorem deriv_real_im_zero {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (g (x : ℂ)).im = 0)
    {x : ℝ} (hx : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1) : (deriv g (x : ℂ)).im = 0 := by
  have hdg := (hg.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
  have him : HasDerivAt (fun t : ℝ ↦ (g (t : ℂ)).im) (deriv g (x : ℂ)).im x := by
    simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hdg.comp_ofReal
  have hev : (fun t : ℝ ↦ (g (t : ℂ)).im) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds (ofReal_mem_ball_iff.mp hx)] with t ht
    exact hreal t (ofReal_mem_ball_iff.mpr ht)
  exact him.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev)

/-- If `g : ℂ → ℂ` is holomorphic on `Metric.ball 0 1` and takes real values on `(-1, 1)`, then
every iterated derivative `iteratedDeriv n g` takes real values on `(-1, 1)`. -/
theorem iteratedDeriv_real_im_zero (n : ℕ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (g (x : ℂ)).im = 0)
    {x : ℝ} (hx : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1) : (iteratedDeriv n g (x : ℂ)).im = 0 := by
  induction n generalizing g x with
  | zero => simpa using hreal x hx
  | succ n ih =>
      rw [iteratedDeriv_succ']
      exact ih (hg.analyticOnNhd isOpen_ball).deriv.differentiableOn
        (fun y hy ↦ deriv_real_im_zero hg hreal hy) hx

/-- If `F : ℂ → ℂ` is holomorphic on `Metric.ball 0 1` and takes real values on `(-1, 1)`, then
`preSchwarzian F` takes real values on `(-1, 1)`. -/
theorem preSchwarzian_real_im_zero {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1))
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (F (x : ℂ)).im = 0)
    {x : ℝ} (hx : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1) : (preSchwarzian F (x : ℂ)).im = 0 := by
  rw [preSchwarzian_apply, eq_ofReal_re_of_im_eq_zero (deriv_real_im_zero hF hreal hx),
    eq_ofReal_re_of_im_eq_zero (iteratedDeriv_real_im_zero 2 hF hreal hx), ← Complex.ofReal_div,
    Complex.ofReal_im]

/-- If `F : ℂ → ℂ` is holomorphic on `Metric.ball 0 1` and takes real values on `(-1, 1)`, then
`TauCeti.schwarzian F` takes real values on `(-1, 1)`. -/
theorem schwarzian_real_im_zero {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1))
    (hreal : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (F (x : ℂ)).im = 0)
    {x : ℝ} (hx : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1) :
    (TauCeti.schwarzian F (x : ℂ)).im = 0 := by
  rw [TauCeti.schwarzian_def, eq_ofReal_re_of_im_eq_zero (deriv_real_im_zero hF hreal hx),
    eq_ofReal_re_of_im_eq_zero (iteratedDeriv_real_im_zero 2 hF hreal hx),
    eq_ofReal_re_of_im_eq_zero (iteratedDeriv_real_im_zero 3 hF hreal hx)]; norm_cast

end RealAxisHelpers

/-! ### Riccati ODE, analyticity, and rotation invariance helpers -/

section Helpers

private lemma norm_unit_dir {z : ℂ} (hz : z ≠ 0) : ‖(‖z‖ : ℂ) / z‖ = 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz)]

private lemma hasDerivAt_preSchwarzian {g : ℂ → ℂ} (hg : IsLocallyUnivalentOnDisc g)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (preSchwarzian g)
      (TauCeti.schwarzian g u + (1 / 2 : ℂ) * preSchwarzian g u ^ 2) u := by
  have han := hg.analyticAt hu; have hne := hg.deriv_ne_zero hu
  have hP : preSchwarzian g = logDeriv (deriv g) := funext (preSchwarzian_eq_logDeriv_deriv g)
  have hdiff : DifferentiableAt ℂ (preSchwarzian g) u := by
    rw [hP, logDeriv]; exact han.deriv.deriv.differentiableAt.div han.deriv.differentiableAt hne
  have hS := TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub han hne; rw [← hP] at hS
  exact (by rw [hS]; ring : deriv (preSchwarzian g) u =
    TauCeti.schwarzian g u + (1 / 2 : ℂ) * preSchwarzian g u ^ 2) ▸ hdiff.hasDerivAt

private lemma analyticOnNhd_preSchwarzian {g : ℂ → ℂ} (hg : IsLocallyUnivalentOnDisc g) :
    AnalyticOnNhd ℂ (preSchwarzian g) (Metric.ball (0 : ℂ) 1) := by
  rw [show preSchwarzian g = fun z ↦ deriv (deriv g) z / deriv g z by
    ext z; rw [preSchwarzian_apply, iteratedDeriv_succ, iteratedDeriv_one]]
  exact hg.analyticOnNhd.deriv.deriv.div hg.analyticOnNhd.deriv fun _ hz ↦ hg.deriv_ne_zero hz

private lemma analyticOnNhd_schwarzian {g : ℂ → ℂ} (hg : IsLocallyUnivalentOnDisc g) :
    AnalyticOnNhd ℂ (TauCeti.schwarzian g) (Metric.ball (0 : ℂ) 1) := by
  rw [show TauCeti.schwarzian g = fun z ↦
      (2 * deriv (deriv (deriv g)) z * deriv g z - 3 * deriv (deriv g) z ^ 2) /
        (2 * deriv g z ^ 2) by
    ext z; simp only [TauCeti.schwarzian_def, iteratedDeriv_succ, iteratedDeriv_zero]]
  have hd1 := hg.analyticOnNhd.deriv
  exact ((analyticOnNhd_const.mul hd1.deriv.deriv |>.mul hd1).sub
    (analyticOnNhd_const.mul (hd1.deriv.pow 2))).div (analyticOnNhd_const.mul (hd1.pow 2))
    fun z hz ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hg.deriv_ne_zero hz))

private lemma hasDerivAt_rotPreSchwarzian {f : ℂ → ℂ} (hf : IsLocallyUnivalentOnDisc f)
    {w : ℂ} (hw : ‖w‖ = 1) {t : ℝ} (ht : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun s : ℝ ↦ w * preSchwarzian f ((s : ℂ) * w))
      (w ^ 2 * TauCeti.schwarzian f ((t : ℂ) * w) +
        (1 / 2 : ℂ) * (w * preSchwarzian f ((t : ℂ) * w)) ^ 2) t := by
  have hP := (hasDerivAt_preSchwarzian hf (mul_comm (t : ℂ) w ▸ mul_mem_ball hw ht)).hasFDerivAt
    |>.restrictScalars ℝ
  have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
    simpa using Complex.ofRealCLM.hasDerivAt.mul_const w
  refine ((hasDerivAt_const t w).mul (hP.comp_hasDerivAt t hline)).congr_deriv ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    zero_mul, zero_add, smul_eq_mul]; ring

private lemma hasDerivAt_rePreSchwarzian {F : ℂ → ℂ} (hF : IsLocallyUnivalentOnDisc F)
    (hF_real : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (F (x : ℂ)).im = 0)
    {t : ℝ} (ht : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun s : ℝ ↦ (preSchwarzian F (s : ℂ)).re)
      ((TauCeti.schwarzian F (t : ℂ)).re + (1 / 2 : ℝ) * (preSchwarzian F (t : ℂ)).re ^ 2) t := by
  have hP_real := eq_ofReal_re_of_im_eq_zero (preSchwarzian_real_im_zero hF.1 hF_real ht)
  refine (hasDerivAt_preSchwarzian hF ht).real_of_complex.congr_deriv ?_
  conv_lhs => rw [hP_real, add_re, show (1 / 2 : ℂ) * ((preSchwarzian F (t : ℂ)).re : ℂ) ^ 2 =
    (((1 / 2 : ℝ) * (preSchwarzian F (t : ℂ)).re ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

private lemma nonneg_on_Icc_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} {a b : ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b)) (hg_deriv : ∀ t ∈ Set.Ico a b, HasDerivAt g (g' t) t)
    (hnonneg : ∀ t ∈ Set.Ico a b, 0 ≤ g' t) : ∀ t ∈ Set.Icc a b, g a ≤ g t :=
  image_le_of_deriv_right_le_deriv_boundary (f := fun _ ↦ g a) (f' := fun _ ↦ 0) (B := g)
    (B' := g') continuousOn_const (fun t _ ↦ (hasDerivAt_const t (g a)).hasDerivWithinAt) le_rfl
    hg_cont (fun t ht ↦ (hg_deriv t ht).hasDerivWithinAt) hnonneg

private lemma eq_zero_and_deriv_on_Icc_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hg_deriv : ∀ t ∈ Set.Icc 0 r₀, HasDerivAt g (g' t) t)
    (hnonneg : ∀ t ∈ Set.Icc 0 r₀, 0 ≤ g' t) (hg0 : g 0 = 0) (hgr : g r₀ = 0) :
    (∀ t ∈ Set.Icc 0 r₀, g t = 0) ∧ (∀ t ∈ Set.Icc 0 r₀, g' t = 0) := by
  have hg_cont : ContinuousOn g (Set.Icc 0 r₀) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hzero : ∀ t ∈ Set.Icc 0 r₀, g t = 0 := fun t ht ↦ by
    have hlo := nonneg_on_Icc_of_hasDerivAt_nonneg hg_cont
      (fun s hs ↦ hg_deriv s (Ico_subset_Icc_self hs))
      (fun s hs ↦ hnonneg s (Ico_subset_Icc_self hs)) t ht
    have hhi := nonneg_on_Icc_of_hasDerivAt_nonneg (hg_cont.mono (Icc_subset_Icc_left ht.1))
      (fun s hs ↦ hg_deriv s ⟨ht.1.trans hs.1, hs.2.le⟩)
      (fun s hs ↦ hnonneg s ⟨ht.1.trans hs.1, hs.2.le⟩) r₀ ⟨ht.2, le_rfl⟩
    linarith
  exact ⟨hzero, fun t ht ↦ ((hg_deriv t ht).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hr₀ t ht)).symm.trans (((hasDerivWithinAt_const t (Set.Icc 0 r₀) 0).congr
    hzero (hzero t ht)).derivWithin (uniqueDiffOn_Icc hr₀ t ht))⟩

private lemma eqOn_ball_of_eqOn_Icc {F G : ℂ → ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ < 1)
    (hF : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) 1))
    (hG : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) 1))
    (heq : ∀ t ∈ Set.Icc 0 r₀, F (t : ℂ) = G (t : ℂ)) :
    Set.EqOn F G (Metric.ball (0 : ℂ) 1) := by
  refine hF.eqOn_of_preconnected_of_mem_closure (z₀ := (r₀ : ℂ)) hG
    (convex_ball (0 : ℂ) 1).isPreconnected (ofReal_mem_ball_iff.mpr ⟨by linarith, hr₀1⟩) ?_
  rw [Metric.mem_closure_iff]; intro ε hε
  let d : ℝ := min (r₀ / 2) (ε / 2); have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
  refine ⟨((r₀ - d : ℝ) : ℂ), ⟨heq _ ⟨by linarith [min_le_left (r₀ / 2) (ε / 2)],
    by linarith⟩, fun h ↦ by have := Complex.ofReal_injective h; linarith⟩, ?_⟩
  rw [dist_comm, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    show r₀ - d - r₀ = -d by ring, norm_neg, Real.norm_of_nonneg hd_pos.le]
  exact (min_le_right (r₀ / 2) (ε / 2)).trans_lt (by linarith)

private lemma hasDerivAt_rot {g : ℂ → ℂ} (hg : IsLocallyUnivalentOnDisc g)
    {u : ℂ} (hu : ‖u‖ = 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun w ↦ u⁻¹ * g (u * w)) (deriv g (u * z)) z := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by linarith)
  exact (((hg.analyticAt (mul_mem_ball hu hz)).differentiableAt.hasDerivAt.comp z
    ((hasDerivAt_id z).const_mul u)).const_mul u⁻¹).congr_deriv (by simp [field])

private lemma isLocallyUnivalentOnDisc_rot {g : ℂ → ℂ} (hg : IsLocallyUnivalentOnDisc g)
    {u : ℂ} (hu : ‖u‖ = 1) : IsLocallyUnivalentOnDisc (fun z ↦ u⁻¹ * g (u * z)) :=
  ⟨(hg.1.comp (differentiableOn_id.const_mul u) fun _ hz ↦ mul_mem_ball hu hz).const_mul u⁻¹,
    fun z hz ↦ by rw [(hasDerivAt_rot hg hu hz).deriv]; exact hg.deriv_ne_zero (mul_mem_ball hu hz)⟩

private lemma preSchwarzian_rot {g : ℂ → ℂ} (hg : IsLocallyUnivalentOnDisc g)
    {u : ℂ} (hu : ‖u‖ = 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    preSchwarzian (fun w ↦ u⁻¹ * g (u * w)) z = u * preSchwarzian g (u * z) := by
  have hev : deriv (fun v ↦ u⁻¹ * g (u * v)) =ᶠ[𝓝 z] fun w ↦ deriv g (u * w) :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (hasDerivAt_rot hg hu hw).deriv
  have hd2 : iteratedDeriv 2 (fun v ↦ u⁻¹ * g (u * v)) z = u * iteratedDeriv 2 g (u * z) := by
    have hcomp := (hg.analyticAt (mul_mem_ball hu hz)).deriv.differentiableAt.hasDerivAt.comp z
      ((hasDerivAt_id z).const_mul u)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      show (fun w ↦ deriv g (u * w)) = (deriv g ∘ fun w ↦ u * w) from rfl, hcomp.deriv,
      iteratedDeriv_succ, iteratedDeriv_one]; ring
  rw [preSchwarzian_apply, hd2, (hasDerivAt_rot hg hu hz).deriv, preSchwarzian_apply]; ring

private lemma schwarzian_rot {g : ℂ → ℂ} (hg : IsLocallyUnivalentOnDisc g)
    {u : ℂ} (hu : ‖u‖ = 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.schwarzian (fun w ↦ u⁻¹ * g (u * w)) z = u ^ 2 * TauCeti.schwarzian g (u * z) := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by linarith); have huz := mul_mem_ball hu hz
  have h1 := TauCeti.schwarzian_const_mul_add (f := fun w ↦ g (u * w)) (x := z)
    (inv_ne_zero hu0) 0
  have hcomp := TauCeti.schwarzian_comp (f := g) (g := fun w : ℂ ↦ u * w) (x := z)
    (hg.analyticAt huz) (analyticAt_const.mul analyticAt_id) (hg.deriv_ne_zero huz)
  have haff : TauCeti.schwarzian (fun w : ℂ ↦ u * w) z = 0 := by
    simpa using TauCeti.schwarzian_affine u 0 z
  simp only [add_zero] at h1; rw [h1]
  change TauCeti.schwarzian (g ∘ fun w : ℂ ↦ u * w) z = _
  rw [hcomp, haff, show deriv (fun w : ℂ ↦ u * w) z = u by simp, add_zero, mul_comm]

end Helpers

/-! ### Lemma 5.1: Riccati comparison, $N_0$ specialization, and equality characterization -/

section Lemma51

/-- **Lemma 5.1 (general pre-Schwarzian comparison)**: if `f` and `F` are locally univalent on
`Metric.ball (0 : ℂ) 1` with `f''(0) = F''(0) = 0`, `F` is real-valued on `(-1, 1)`, and
`‖S f z‖ ≤ (S F |z|).re` on `Metric.ball 0 1`, then `‖(f'' / f')(z)‖ ≤ ((F'' / F')(|z|)).re` for
all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem lemma_5_1_ineq {f F : ℂ → ℂ}
    (hf : IsLocallyUnivalentOnDisc f) (hf2 : iteratedDeriv 2 f 0 = 0)
    (hF : IsLocallyUnivalentOnDisc F) (hF2 : iteratedDeriv 2 F 0 = 0)
    (hF_real : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (F (x : ℂ)).im = 0)
    (hS : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖TauCeti.schwarzian f z‖ ≤ (TauCeti.schwarzian F (‖z‖ : ℂ)).re) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖preSchwarzian f z‖ ≤ (preSchwarzian F (‖z‖ : ℂ)).re := by
  intro z₀ hz₀
  by_cases hz₀0 : z₀ = 0
  · subst hz₀0; simp [preSchwarzian_apply, hf2, hF2]
  have hr₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀0
  have hr₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  set r₀ : ℝ := ‖z₀‖; set w : ℂ := z₀ / (r₀ : ℂ)
  have hw_norm : ‖w‖ = 1 := by simp only [w]; rw [← inv_div, norm_inv, norm_unit_dir hz₀0, inv_one]
  have hr₀w : (r₀ : ℂ) * w = z₀ := by
    simp [w, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr₀_pos.ne')]
  let y : ℝ → ℂ := fun t ↦ w * preSchwarzian f ((t : ℂ) * w)
  let Q : ℝ → ℝ := fun t ↦ (preSchwarzian F (t : ℂ)).re
  let y' : ℝ → ℂ := fun t ↦ w ^ 2 * TauCeti.schwarzian f ((t : ℂ) * w) + (1 / 2 : ℂ) * y t ^ 2
  let Q' : ℝ → ℝ := fun t ↦ (TauCeti.schwarzian F (t : ℂ)).re + (1 / 2 : ℝ) * Q t ^ 2
  have htw_ball : ∀ t ∈ Set.Icc 0 r₀, (t : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦
    mul_comm (t : ℂ) w ▸ mul_mem_ball hw_norm (ofReal_mem_ball_of_Icc hr₀_lt ht)
  have hy_deriv : ∀ t ∈ Set.Icc 0 r₀, HasDerivAt y (y' t) t := fun t ht ↦
    hasDerivAt_rotPreSchwarzian hf hw_norm (ofReal_mem_ball_of_Icc hr₀_lt ht)
  have hQ_deriv : ∀ t ∈ Set.Icc 0 r₀, HasDerivAt Q (Q' t) t := fun t ht ↦
    hasDerivAt_rePreSchwarzian hF hF_real (ofReal_mem_ball_of_Icc hr₀_lt ht)
  have hQ_cont : ContinuousOn Q (Set.Icc 0 r₀) :=
    fun t ht ↦ (hQ_deriv t ht).continuousAt.continuousWithinAt
  have hQ'_nonneg : ∀ t ∈ Set.Icc 0 r₀, 0 ≤ Q' t := fun t ht ↦ by
    have hSt := hS ((t : ℂ) * w) (htw_ball t ht)
    rw [norm_ofReal_mul_unit ht.1 hw_norm] at hSt
    have hS_nonneg : 0 ≤ (TauCeti.schwarzian F (t : ℂ)).re := (norm_nonneg _).trans hSt
    dsimp [Q']; positivity
  have hQ_nonneg : ∀ t ∈ Set.Icc 0 r₀, 0 ≤ Q t := fun t ht ↦
    (show Q 0 = 0 by simp [Q, preSchwarzian_apply, hF2]) ▸
      nonneg_on_Icc_of_hasDerivAt_nonneg hQ_cont (fun s hs ↦ hQ_deriv s (Ico_subset_Icc_self hs))
        (fun s hs ↦ hQ'_nonneg s (Ico_subset_Icc_self hs)) t ht
  obtain ⟨t_max, ht_max_mem, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr₀_pos.le) hQ_cont
  set M : ℝ := Q t_max; have hM_pos : 0 < M + 1 := by linarith [hQ_nonneg t_max ht_max_mem]
  have hy_bound : ∀ δ > 0, ‖y r₀‖ ≤ Q r₀ + δ := fun δ hδ ↦ by
    set E : ℝ := Real.exp ((M + 1) * r₀); have hE_pos : 0 < E := Real.exp_pos _
    set ε : ℝ := min (δ / E) (1 / (2 * E))
    have hε_pos : 0 < ε := lt_min (div_pos hδ hE_pos) (div_pos one_pos (by positivity))
    have hεE_le_δ : ε * E ≤ δ :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hE_pos.le).trans_eq
        (div_mul_cancel₀ _ hE_pos.ne')
    have hεE_lt_one : ε * E < 1 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hE_pos.le).trans_lt <| by
        field_simp [hE_pos.ne']; norm_num
    let φ : ℝ → ℝ := fun t ↦ Q t + ε * Real.exp ((M + 1) * t)
    let φ' : ℝ → ℝ := fun t ↦ Q' t + ε * ((M + 1) * Real.exp ((M + 1) * t))
    have hφ_deriv : ∀ t ∈ Set.Icc 0 r₀, HasDerivAt φ (φ' t) t := fun t ht ↦
      (hQ_deriv t ht).add <| by
        simpa [mul_comm (Real.exp _)] using
          ((hasDerivAt_id t).const_mul (M + 1) |>.congr_deriv (by simp)).exp.const_mul ε
    have hfence : ∀ t ∈ Set.Ico 0 r₀, ‖y t‖ = φ t → ‖y' t‖ < φ' t := fun t ht hyt ↦ by
      have ht_icc := Ico_subset_Icc_self ht
      have hSt := hS ((t : ℂ) * w) (htw_ball t ht_icc)
      rw [norm_ofReal_mul_unit ht.1 hw_norm] at hSt
      have hy'_norm : ‖y' t‖ ≤ (TauCeti.schwarzian F (t : ℂ)).re + (1 / 2 : ℝ) * φ t ^ 2 :=
        (norm_add_le _ _).trans <| by
          simpa [norm_pow, hw_norm, hyt] using add_le_add_right hSt ((1 / 2 : ℝ) * φ t ^ 2)
      have hexp_pos : 0 < ε * Real.exp ((M + 1) * t) := mul_pos hε_pos (Real.exp_pos _)
      have hexp_lt : ε * Real.exp ((M + 1) * t) < 1 :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ht.2.le hM_pos.le)) hε_pos.le).trans_lt hεE_lt_one
      have hQ_le : Q t ≤ M := ht_max ht_icc
      have hmul_lt := mul_lt_mul_of_pos_left
        (show Q t + (1 / 2 : ℝ) * (ε * Real.exp ((M + 1) * t)) < M + 1 by linarith) hexp_pos
      have hsq : (1 / 2 : ℝ) * φ t ^ 2 = (1 / 2 : ℝ) * Q t ^ 2 +
          (ε * Real.exp ((M + 1) * t)) * (Q t + (1 / 2 : ℝ) * (ε * Real.exp ((M + 1) * t))) := by
        dsimp [φ]; ring
      rw [hsq] at hy'_norm; dsimp only [Q', φ'] at *; linarith
    have hle := image_norm_le_of_norm_deriv_right_lt_deriv_boundary'
      (fun t ht ↦ (hy_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hy_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp [y, φ, preSchwarzian_apply, hf2, Q, hF2, hε_pos.le])
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      hfence (right_mem_Icc.mpr hr₀_pos.le)
    exact (by simpa [φ, E] using hle : ‖y r₀‖ ≤ Q r₀ + ε * E).trans (by gcongr)
  simpa [y, Q, r₀, hr₀w, hw_norm] using le_of_forall_pos_le_add hy_bound

/-- **Lemma 5.1 (Nehari class `N₀` form)**: if `f, F ∈ N₀`, `F` is real-valued on `(-1, 1)`, and
`‖S f z‖ ≤ (S F |z|).re` on `Metric.ball 0 1`, then `‖(f'' / f')(z)‖ ≤ ((F'' / F')(|z|)).re` for
all `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem lemma_5_1 {f F : ℂ → ℂ}
    (hf : IsInNehariNormalizedClass f) (hF : IsInNehariNormalizedClass F)
    (hF_real : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (F (x : ℂ)).im = 0)
    (hS : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖TauCeti.schwarzian f z‖ ≤ (TauCeti.schwarzian F (‖z‖ : ℂ)).re) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖preSchwarzian f z‖ ≤ (preSchwarzian F (‖z‖ : ℂ)).re :=
  lemma_5_1_ineq hf.1.1 hf.2.2.2 hF.1.1 hF.2.2.2 hF_real hS

private lemma eqOn_id_of_schwarzian_eq_zero {g : ℂ → ℂ} (hg : IsLocallyUnivalentOnDisc g)
    (hg0 : g 0 = 0) (hg1 : deriv g 0 = 1) (hg2 : iteratedDeriv 2 g 0 = 0)
    (hS : ∀ z ∈ Metric.ball (0 : ℂ) 1, TauCeti.schwarzian g z = 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = z := by
  obtain ⟨a, b, c, d, _, hM⟩ := Complex.eqOn_moebius_of_schwarzian_eq_zero isOpen_ball
    ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩ hg.1 hg.2 hS
  have hz0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hd0 : d ≠ 0 := by simpa using (hM 0 hz0).1
  have hb0 : b = 0 := by
    have h0 := (hM 0 hz0).2; rw [hg0, mul_zero, zero_add, mul_zero, zero_add] at h0
    exact (div_eq_zero_iff.mp h0.symm).resolve_right hd0
  have hev : g =ᶠ[𝓝 0] fun w : ℂ ↦ (a * w) / (c * w + d) :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds hz0) fun w hw ↦ by simpa [hb0] using (hM w hw).2
  have hM_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w : ℂ ↦ (a * w) / (c * w + d)) (a * d / (c * z + d) ^ 2) z := fun z hz ↦
    (((hasDerivAt_id' z).const_mul a).fun_div
      (((hasDerivAt_id' z).const_mul c).add_const d) (hM z hz).1).congr_deriv (by ring)
  have had : a = d := by
    have hd_eq : deriv g 0 = a * d / d ^ 2 := by
      rw [hev.deriv_eq]; simpa using (hM_deriv 0 hz0).deriv
    rw [hg1] at hd_eq
    exact mul_right_cancel₀ hd0 (by
      linear_combination -(by simpa using (eq_div_iff (pow_ne_zero 2 hd0)).mp hd_eq :
        d ^ 2 = a * d))
  have hc0 : c = 0 := by
    have hev_d : deriv g =ᶠ[𝓝 0] fun w : ℂ ↦ d ^ 2 / (c * w + d) ^ 2 :=
      hev.deriv.trans <| eventuallyEq_of_mem (isOpen_ball.mem_nhds hz0) fun w hw ↦ by
        rw [(hM_deriv w hw).deriv, had]; ring
    have hden_sq : HasDerivAt (fun w : ℂ ↦ (c * w + d) ^ 2) (2 * d * c) 0 :=
      ((((hasDerivAt_id' (0 : ℂ)).const_mul c).add_const d).fun_pow 2).congr_deriv (by simp)
    have hquo : HasDerivAt (fun w : ℂ ↦ d ^ 2 / (c * w + d) ^ 2)
        (-(d ^ 2 * (2 * d * c)) / (d ^ 2) ^ 2) 0 :=
      ((hasDerivAt_const (0 : ℂ) (d ^ 2)).fun_div hden_sq (by simp [hd0])).congr_deriv (by simp)
    have hd2_eq : iteratedDeriv 2 g 0 = -(d ^ 2 * (2 * d * c)) / (d ^ 2) ^ 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev_d.deriv_eq, hquo.deriv]
    rw [hg2, eq_comm, div_eq_zero_iff] at hd2_eq
    exact hd2_eq.elim (fun hnum ↦ (mul_eq_zero.mp
      (by linear_combination -(1 / 2 : ℂ) * hnum)).resolve_left (pow_ne_zero 3 hd0))
      fun hden ↦ absurd hden (pow_ne_zero 2 (pow_ne_zero 2 hd0))
  intro z hz; have hgz := (hM z hz).2; rw [hb0, had, hc0] at hgz; simpa [hd0] using hgz

private lemma lemma_5_1_eq_pos_case {f F : ℂ → ℂ}
    (hf : IsInNehariNormalizedClass f) (hF : IsInNehariNormalizedClass F)
    (hF_real : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (F (x : ℂ)).im = 0)
    (hS : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖TauCeti.schwarzian f z‖ ≤ (TauCeti.schwarzian F (‖z‖ : ℂ)).re)
    {z₀ : ℂ} (hz₀0 : z₀ ≠ 0) (hr₀_lt : ‖z₀‖ < 1)
    (heq : ‖preSchwarzian f z₀‖ = (preSchwarzian F (‖z₀‖ : ℂ)).re)
    (hQr_pos : 0 < (preSchwarzian F (‖z₀‖ : ℂ)).re) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      f z = ((‖z₀‖ : ℂ) / z₀)⁻¹ * F (((‖z₀‖ : ℂ) / z₀) * z) := by
  set r₀ : ℝ := ‖z₀‖; have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr hz₀0
  set u : ℂ := (r₀ : ℂ) / z₀; have hu_norm : ‖u‖ = 1 := norm_unit_dir hz₀0
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by linarith)
  set w : ℂ := u⁻¹; have hw_norm : ‖w‖ = 1 := by simp [w, hu_norm]
  have hr₀w : (r₀ : ℂ) * w = z₀ := by
    dsimp [w, u]; rw [inv_div, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr₀_pos.ne')]
  have hwu : w * u = 1 := inv_mul_cancel₀ hu0
  let y : ℝ → ℂ := fun t ↦ w * preSchwarzian f ((t : ℂ) * w)
  let Q : ℝ → ℝ := fun t ↦ (preSchwarzian F (t : ℂ)).re
  let y' : ℝ → ℂ := fun t ↦ w ^ 2 * TauCeti.schwarzian f ((t : ℂ) * w) + (1 / 2 : ℂ) * y t ^ 2
  have htw_ball : ∀ t ∈ Set.Icc 0 r₀, (t : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦
    mul_comm (t : ℂ) w ▸ mul_mem_ball hw_norm (ofReal_mem_ball_of_Icc hr₀_lt ht)
  have hS_Icc : ∀ t ∈ Set.Icc 0 r₀,
      ‖TauCeti.schwarzian f ((t : ℂ) * w)‖ ≤ (TauCeti.schwarzian F (t : ℂ)).re := fun t ht ↦ by
    have hSt := hS ((t : ℂ) * w) (htw_ball t ht); rwa [norm_ofReal_mul_unit ht.1 hw_norm] at hSt
  have hy_le_Q : ∀ t ∈ Set.Icc 0 r₀, ‖y t‖ ≤ Q t := fun t ht ↦ by
    have hle := lemma_5_1 hf hF hF_real hS ((t : ℂ) * w) (htw_ball t ht)
    rw [norm_ofReal_mul_unit ht.1 hw_norm] at hle; simpa [y, Q, hw_norm] using hle
  set ζ : ℂ := y r₀ / (Q r₀ : ℂ)
  have hy_r₀_norm : ‖y r₀‖ = Q r₀ := by simpa [y, Q, r₀, hr₀w, hw_norm] using heq
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hQr_pos.le, hy_r₀_norm,
      div_self hQr_pos.ne']
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
  let g : ℝ → ℝ := fun t ↦ Q t - (ζ⁻¹ * y t).re
  let g' : ℝ → ℝ := fun t ↦
    ((TauCeti.schwarzian F (t : ℂ)).re -
      (ζ⁻¹ * w ^ 2 * TauCeti.schwarzian f ((t : ℂ) * w)).re) +
    (1 / 2 : ℝ) * (Q t ^ 2 - (ζ⁻¹ * y t ^ 2).re)
  have hg_deriv : ∀ t ∈ Set.Icc 0 r₀, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hre : HasDerivAt (fun s : ℝ ↦ (ζ⁻¹ * y s).re) (ζ⁻¹ * y' t).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_rotPreSchwarzian hf.1.1 hw_norm
        (ofReal_mem_ball_of_Icc hr₀_lt ht)).const_mul ζ⁻¹)
    refine ((hasDerivAt_rePreSchwarzian hF.1.1 hF_real
      (ofReal_mem_ball_of_Icc hr₀_lt ht)).sub hre).congr_deriv ?_
    have hhalf : (ζ⁻¹ * ((1 / 2 : ℂ) * y t ^ 2)).re = (1 / 2 : ℝ) * (ζ⁻¹ * y t ^ 2).re := by
      rw [mul_left_comm, show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by norm_num, mul_re, ofReal_re,
        ofReal_im, zero_mul, sub_zero]
    dsimp only [y', g', Q]; simp only [mul_add, add_re, hhalf]; rw [← mul_assoc]; ring
  have h_st_re : ∀ t ∈ Set.Icc 0 r₀,
      (ζ⁻¹ * w ^ 2 * TauCeti.schwarzian f ((t : ℂ) * w)).re ≤
        (TauCeti.schwarzian F (t : ℂ)).re := fun t ht ↦
    ((Complex.abs_re_le_norm _).trans' (le_abs_self _)).trans <| by
      simpa [norm_pow, hζ_norm, hw_norm] using hS_Icc t ht
  have h_qt_re : ∀ t ∈ Set.Icc 0 r₀, (ζ⁻¹ * y t ^ 2).re ≤ Q t ^ 2 := fun t ht ↦
    ((Complex.abs_re_le_norm _).trans' (le_abs_self _)).trans <| by
      simpa [norm_pow, hζ_norm] using pow_le_pow_left₀ (norm_nonneg _) (hy_le_Q t ht) 2
  have hgr : g r₀ = 0 := by
    have hzy : ζ⁻¹ * y r₀ = (Q r₀ : ℂ) := by
      dsimp [ζ]; rw [inv_div, div_mul_cancel₀ _ (norm_pos_iff.mp (by linarith))]
    dsimp [g]; rw [hzy, Complex.ofReal_re, sub_self]
  obtain ⟨hg_zero, hg'_zero⟩ := eq_zero_and_deriv_on_Icc_of_hasDerivAt_nonneg hr₀_pos hg_deriv
    (fun t ht ↦ by dsimp [g']; linarith [h_st_re t ht, h_qt_re t ht])
    (by simp [g, Q, y, preSchwarzian_apply, hf.2.2.2, hF.2.2.2]) hgr
  have hy_eq_ζQ : ∀ t ∈ Set.Icc 0 r₀, y t = ζ * (Q t : ℂ) := fun t ht ↦ by
    have hv_re : (ζ⁻¹ * y t).re = Q t := by have := hg_zero t ht; dsimp [g] at this; linarith
    have hv_norm : ‖ζ⁻¹ * y t‖ ≤ (ζ⁻¹ * y t).re := by
      rw [hv_re]; simpa [hζ_norm] using hy_le_Q t ht
    have hns : (ζ⁻¹ * y t).re ^ 2 + (ζ⁻¹ * y t).im ^ 2 = ‖ζ⁻¹ * y t‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hv_eq : ζ⁻¹ * y t = (Q t : ℂ) := Complex.ext hv_re
      (by simp only [Complex.ofReal_im]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) hv_norm 2])
    rw [← hv_eq, ← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]
  have hζ_one : ζ = 1 := by
    have hr_mem : r₀ ∈ Set.Icc 0 r₀ := right_mem_Icc.mpr hr₀_pos.le
    have h0 := hg'_zero r₀ hr_mem; dsimp [g'] at h0
    have hsec_zero : Q r₀ ^ 2 - (ζ⁻¹ * y r₀ ^ 2).re = 0 := by
      linarith [h_st_re r₀ hr_mem, h_qt_re r₀ hr_mem]
    rw [show ζ⁻¹ * y r₀ ^ 2 = ζ * ((Q r₀ ^ 2 : ℝ) : ℂ) by
      rw [hy_eq_ζQ r₀ hr_mem]; push_cast; field_simp [hζ0], Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hsec_zero
    have hζ_re : ζ.re = 1 := by
      linarith [(mul_eq_zero.mp (by linear_combination hsec_zero :
        (1 - ζ.re) * Q r₀ ^ 2 = 0)).resolve_right (pow_ne_zero 2 hQr_pos.ne')]
    have hns : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hζ_norm]; norm_num
    exact Complex.ext hζ_re (by simp only [Complex.one_im]; nlinarith)
  let h : ℂ → ℂ := fun z ↦ w⁻¹ * f (w * z)
  have hh_lu : IsLocallyUnivalentOnDisc h := isLocallyUnivalentOnDisc_rot hf.1.1 hw_norm
  have hP_ball := eqOn_ball_of_eqOn_Icc hr₀_pos hr₀_lt (analyticOnNhd_preSchwarzian hh_lu)
    (analyticOnNhd_preSchwarzian hF.1.1) fun t ht ↦ by
      rw [preSchwarzian_rot hf.1.1 hw_norm (ofReal_mem_ball_of_Icc hr₀_lt ht), mul_comm w (t : ℂ)]
      change y t = preSchwarzian F (t : ℂ); rw [hy_eq_ζQ t ht, hζ_one, one_mul]
      exact (eq_ofReal_re_of_im_eq_zero
        (preSchwarzian_real_im_zero hF.1.1.1 hF_real (ofReal_mem_ball_of_Icc hr₀_lt ht))).symm
  obtain ⟨a, _, b, hab⟩ := (TauCeti.exists_eqOn_const_mul_add_iff_logDeriv_deriv_eqOn isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected hh_lu.2 hF.1.1.2).mpr fun z hz ↦ by
      rw [← preSchwarzian_eq_logDeriv_deriv, ← preSchwarzian_eq_logDeriv_deriv]; exact hP_ball hz
  have hz0' : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hb0 : b = 0 := by
    have h0 := hab hz0'; dsimp only at h0
    rw [show h 0 = 0 by simp [h, hf.2.1], hF.2.1, mul_zero, zero_add] at h0; exact h0.symm
  have ha1 : a = 1 := by
    have hh_deriv0 : deriv h 0 = 1 := by
      simpa [h, mul_zero, hf.2.2.1] using (hasDerivAt_rot hf.1.1 hw_norm hz0').deriv
    have hd_eq : deriv h 0 = deriv (fun z ↦ a * F z + b) 0 :=
      (eventuallyEq_of_mem (isOpen_ball.mem_nhds hz0') hab).deriv_eq
    simp only [hh_deriv0, deriv_add_const, deriv_const_mul_field', hF.2.2.1, mul_one] at hd_eq
    exact hd_eq.symm
  intro z hz
  have heq_uz := hab (mul_mem_ball hu_norm hz); dsimp only at heq_uz
  rw [ha1, hb0, one_mul, add_zero] at heq_uz
  have heq_uz' : u * f z = F (u * z) := by
    simpa [h, w, show w * (u * z) = z by rw [← mul_assoc, hwu, one_mul]] using heq_uz
  rw [← one_mul (f z), ← inv_mul_cancel₀ hu0, mul_assoc, heq_uz']

/-- **Lemma 5.1 (equality characterization)**: for `f, F ∈ N₀` with `F` real-valued on `(-1, 1)`,
`‖S f z‖ ≤ (S F |z|).re` on `Metric.ball 0 1`, and a nonzero point `z₀ ∈ Metric.ball 0 1`,
equality `‖(f'' / f')(z₀)‖ = ((F'' / F')(|z₀|)).re` holds if and only if
`f z = u⁻¹ * F (u * z)` on `Metric.ball (0 : ℂ) 1`, where `u = |z₀| / z₀`. -/
theorem lemma_5_1_eq_iff {f F : ℂ → ℂ}
    (hf : IsInNehariNormalizedClass f) (hF : IsInNehariNormalizedClass F)
    (hF_real : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (F (x : ℂ)).im = 0)
    (hS : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖TauCeti.schwarzian f z‖ ≤ (TauCeti.schwarzian F (‖z‖ : ℂ)).re)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) (hz₀0 : z₀ ≠ 0) :
    ‖preSchwarzian f z₀‖ = (preSchwarzian F (‖z₀‖ : ℂ)).re ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = ((‖z₀‖ : ℂ) / z₀)⁻¹ * F (((‖z₀‖ : ℂ) / z₀) * z) := by
  set r₀ : ℝ := ‖z₀‖; have hr₀_pos : 0 < r₀ := norm_pos_iff.mpr hz₀0
  have hr₀_lt : r₀ < 1 := mem_ball_zero_iff.mp hz₀
  set u : ℂ := (r₀ : ℂ) / z₀; have hu_norm : ‖u‖ = 1 := norm_unit_dir hz₀0
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by linarith)
  constructor
  · intro heq
    have hQr_nonneg : 0 ≤ (preSchwarzian F (r₀ : ℂ)).re :=
      (norm_nonneg _).trans (lemma_5_1 hf hF hF_real hS z₀ hz₀)
    rcases hQr_nonneg.eq_or_lt with hQr_zero | hQr_pos
    · obtain ⟨hQ_zero, hQ'_zero⟩ := eq_zero_and_deriv_on_Icc_of_hasDerivAt_nonneg hr₀_pos
        (fun t ht ↦ hasDerivAt_rePreSchwarzian hF.1.1 hF_real (ofReal_mem_ball_of_Icc hr₀_lt ht))
        (fun t ht ↦ by
          have hSt := hS (t : ℂ) (ofReal_mem_ball_of_Icc hr₀_lt ht)
          rw [Complex.norm_real, Real.norm_of_nonneg ht.1] at hSt
          have hS_nonneg : 0 ≤ (TauCeti.schwarzian F (t : ℂ)).re := (norm_nonneg _).trans hSt
          positivity)
        (by simp [preSchwarzian_apply, hF.2.2.2]) hQr_zero.symm
      have hSF_zero := eqOn_ball_of_eqOn_Icc hr₀_pos hr₀_lt (analyticOnNhd_schwarzian hF.1.1)
        (analyticOnNhd_const (v := (0 : ℂ))) fun t ht ↦ Complex.ext
          (by have h0 := hQ'_zero t ht; rw [hQ_zero t ht] at h0; simp only [zero_re]; linarith)
          (by simp [schwarzian_real_im_zero hF.1.1.1 hF_real (ofReal_mem_ball_of_Icc hr₀_lt ht)])
      have hSf_zero : ∀ z ∈ Metric.ball (0 : ℂ) 1, TauCeti.schwarzian f z = 0 := fun z hz ↦ by
        have hle := hS z hz
        rw [hSF_zero (ofReal_mem_ball_iff.mpr
          ⟨by linarith [norm_nonneg z], mem_ball_zero_iff.mp hz⟩), zero_re] at hle
        exact norm_le_zero_iff.mp hle
      have hf_id := eqOn_id_of_schwarzian_eq_zero hf.1.1 hf.2.1 hf.2.2.1 hf.2.2.2 hSf_zero
      have hF_id := eqOn_id_of_schwarzian_eq_zero hF.1.1 hF.2.1 hF.2.2.1 hF.2.2.2 hSF_zero
      intro z hz; rw [hf_id z hz, hF_id (u * z) (mul_mem_ball hu_norm hz), ← mul_assoc,
        inv_mul_cancel₀ hu0, one_mul]
    · exact lemma_5_1_eq_pos_case hf hF hF_real hS hz₀0 hr₀_lt heq hQr_pos
  · intro hf_eq
    have hev : f =ᶠ[𝓝 z₀] fun z ↦ u⁻¹ * F (u * z) :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hz₀) hf_eq
    rw [show preSchwarzian f z₀ = preSchwarzian (fun z ↦ u⁻¹ * F (u * z)) z₀ by
        rw [preSchwarzian_apply, preSchwarzian_apply, hev.deriv_eq, hev.iteratedDeriv_eq],
      preSchwarzian_rot hF.1.1 hu_norm hz₀, norm_mul, hu_norm, one_mul,
      show u * z₀ = (r₀ : ℂ) by simp [u, div_mul_cancel₀ _ hz₀0]]
    have him := preSchwarzian_real_im_zero hF.1.1.1 hF_real
      (ofReal_mem_ball_iff.mpr ⟨by linarith, hr₀_lt⟩)
    have hnonneg : 0 ≤ (preSchwarzian F (r₀ : ℂ)).re :=
      (norm_nonneg _).trans (lemma_5_1 hf hF hF_real hS z₀ hz₀)
    rw [eq_ofReal_re_of_im_eq_zero him, Complex.norm_real, Real.norm_of_nonneg hnonneg,
      Complex.ofReal_re]

end Lemma51

/-! ### Erratum counterexample for Lemma 5.1 equality -/

section Counterexample

private lemma cayley_mem_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + z) / (1 - z) ∈ Complex.slitPlane := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 1 - z ≠ 0 := fun h0 ↦ by simp [(sub_eq_zero.mp h0).symm] at hz_lt
  rw [Complex.mem_slitPlane_iff, show ((1 + z) / (1 - z)).re =
      ((1 + z) * starRingEnd ℂ (1 - z)).re / Complex.normSq (1 - z) by
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.ofReal_inv, ← div_eq_mul_inv,
      Complex.div_ofReal_re],
    show ((1 + z) * starRingEnd ℂ (1 - z)).re = 1 - ‖z‖ ^ 2 by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, add_im, sub_re, sub_im,
        one_re, one_im, mul_re, Complex.conj_re, Complex.conj_im]; ring]
  exact Or.inl <| div_pos (by nlinarith [norm_nonneg z]) (Complex.normSq_pos.mpr h1z)

private lemma one_sub_sq_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - z ^ 2 ≠ 0 :=
  fun h0 ↦ by
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hsq : ‖z ^ 2‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_pow] at hsq; nlinarith [norm_nonneg z]

private lemma hasDerivAt_one_sub_sq (z : ℂ) : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-2 * z) z :=
  ((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_pow 2 z)).congr_deriv (by simp)

private lemma hasDerivAt_nehariExtremal {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun w : ℂ ↦ (1 / 2 : ℂ) * Complex.log ((1 + w) / (1 - w)))
      (1 / (1 - z ^ 2)) z := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 1 - z ≠ 0 := fun h0 ↦ by simp [(sub_eq_zero.mp h0).symm] at hz_lt
  have h1pz : 1 + z ≠ 0 := fun h0 ↦ by simp [eq_neg_of_add_eq_zero_right h0] at hz_lt
  have hcay := (((hasDerivAt_id' z).const_add (1 : ℂ)).fun_div
    ((hasDerivAt_id' z).const_sub (1 : ℂ)) h1z).congr_deriv (by ring :
      (1 * (1 - z) - (1 + z) * -1) / (1 - z) ^ 2 = 2 / (1 - z) ^ 2)
  refine ((hcay.clog (cayley_mem_slitPlane hz)).const_mul (1 / 2 : ℂ)).congr_deriv ?_
  rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring]; field_simp [h1z, h1pz]

/-- **Counterexample to the literal equality claim of Lemma 5.1**: for
`F z = (1 / 2) * log ((1 + z) / (1 - z))` and `f z = (-I) * F (I * z)`, both `f` and `F` lie in
`N₀`, `F` is real on `(-1, 1)`, `‖S f z‖ ≤ (S F |z|).re = 2 / (1 - |z|^2)^2` throughout
`Metric.ball 0 1`, and equality `‖(f'' / f')(I / 2)‖ = ((F'' / F')(|I / 2|)).re` holds at
`I / 2 ≠ 0`, yet `(f'' / f')(1 / 2) ≠ (F'' / F')(1 / 2)` and hence `f` and `F` do not agree on
`Metric.ball 0 1`. -/
theorem lemma_5_1_counterexample :
    let F : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z))
    let f : ℂ → ℂ := fun z ↦ (-Complex.I) * F (Complex.I * z)
    IsInNehariNormalizedClass F ∧ IsInNehariNormalizedClass f ∧
      (∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (F (x : ℂ)).im = 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖TauCeti.schwarzian f z‖ ≤ (TauCeti.schwarzian F (‖z‖ : ℂ)).re) ∧
      Complex.I / 2 ∈ Metric.ball (0 : ℂ) 1 ∧ (Complex.I / 2 : ℂ) ≠ 0 ∧
      ‖preSchwarzian f (Complex.I / 2)‖ = (preSchwarzian F (‖Complex.I / 2‖ : ℂ)).re ∧
      preSchwarzian f (1 / 2) ≠ preSchwarzian F (1 / 2) ∧
      ¬ Set.EqOn f F (Metric.ball (0 : ℂ) 1) := by
  intro F f
  have hF_d1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv F z = 1 / (1 - z ^ 2) :=
    fun z hz ↦ (hasDerivAt_nehariExtremal hz).deriv
  have hF_lu : IsLocallyUnivalentOnDisc F :=
    ⟨fun z hz ↦ (hasDerivAt_nehariExtremal hz).differentiableAt.differentiableWithinAt,
      fun z hz ↦ by rw [hF_d1 z hz]; exact div_ne_zero one_ne_zero (one_sub_sq_ne_zero hz)⟩
  have hF_d2 : ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv 2 F z = 2 * z / (1 - z ^ 2) ^ 2 :=
    fun z hz ↦ by
      have hq := ((hasDerivAt_const z (1 : ℂ)).fun_div (hasDerivAt_one_sub_sq z)
        (one_sub_sq_ne_zero hz)).congr_deriv (by ring :
          (0 * (1 - z ^ 2) - 1 * (-2 * z)) / (1 - z ^ 2) ^ 2 = 2 * z / (1 - z ^ 2) ^ 2)
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        (eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hF_d1).deriv_eq, hq.deriv]
  have hF_pre : ∀ z ∈ Metric.ball (0 : ℂ) 1, preSchwarzian F z = 2 * z / (1 - z ^ 2) := fun z hz ↦
    by rw [preSchwarzian_apply, hF_d2 z hz, hF_d1 z hz]; field_simp [one_sub_sq_ne_zero hz]
  have hF_S : ∀ z ∈ Metric.ball (0 : ℂ) 1, TauCeti.schwarzian F z = 2 / (1 - z ^ 2) ^ 2 :=
    fun z hz ↦ by
      have hq := ((hasDerivAt_id' z).const_mul (2 : ℂ)).fun_div (hasDerivAt_one_sub_sq z)
        (one_sub_sq_ne_zero hz)
      have hS_eq := TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub (hF_lu.analyticAt hz)
        (hF_lu.deriv_ne_zero hz)
      rw [show logDeriv (deriv F) = preSchwarzian F from
        funext fun w ↦ (preSchwarzian_eq_logDeriv_deriv F w).symm,
        (eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hF_pre).deriv_eq, hq.deriv, hF_pre z hz]
        at hS_eq
      rw [hS_eq]; field_simp [one_sub_sq_ne_zero hz]; ring
  have hz0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hF_N0 : IsInNehariNormalizedClass F := by
    refine ⟨⟨hF_lu, fun z hz ↦ ?_⟩, by simp [F], by simp [hF_d1 0 hz0], by simp [hF_d2 0 hz0]⟩
    rw [hF_S z hz, norm_div, Complex.norm_ofNat, norm_pow]
    have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have htri : 1 - ‖z‖ ^ 2 ≤ ‖1 - z ^ 2‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (z ^ 2); rw [norm_one, norm_pow] at h; linarith
    gcongr
  have hI_norm : ‖Complex.I‖ = 1 := Complex.norm_I
  have hf_eq_rot : f = fun z ↦ Complex.I⁻¹ * F (Complex.I * z) := by ext z; simp [f]
  have hf_lu : IsLocallyUnivalentOnDisc f := hf_eq_rot ▸ isLocallyUnivalentOnDisc_rot hF_lu hI_norm
  have hf_N0 : IsInNehariNormalizedClass f := by
    refine ⟨⟨hf_lu, fun z hz ↦ ?_⟩, by simp [f, hF_N0.2.1], ?_, ?_⟩
    · rw [hf_eq_rot, schwarzian_rot hF_lu hI_norm hz, norm_mul, norm_pow, hI_norm, one_pow, one_mul]
      simpa [norm_mul, hI_norm] using hF_N0.1.2 (Complex.I * z) (mul_mem_ball hI_norm hz)
    · simpa [hf_eq_rot, mul_zero, hF_N0.2.2.1] using (hasDerivAt_rot hF_lu hI_norm hz0).deriv
    · have hP0 : preSchwarzian f 0 = 0 := by
        rw [hf_eq_rot, preSchwarzian_rot hF_lu hI_norm hz0]; simp [preSchwarzian_apply, hF_N0.2.2.2]
      rw [preSchwarzian_apply] at hP0
      exact (div_eq_zero_iff.mp hP0).resolve_right (hf_lu.deriv_ne_zero hz0)
  have hF_real : ∀ x : ℝ, (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 → (F (x : ℂ)).im = 0 := fun x hx ↦ by
    rw [ofReal_mem_ball_iff] at hx
    have hpos : 0 ≤ (1 + x) / (1 - x) := div_nonneg (by linarith [hx.1]) (by linarith [hx.2])
    rw [show F (x : ℂ) = (((1 / 2 * Real.log ((1 + x) / (1 - x)) : ℝ) : ℂ)) by
      dsimp [F]; rw [show (1 + (x : ℂ)) / (1 - (x : ℂ)) = (((1 + x) / (1 - x) : ℝ) : ℂ) by
        push_cast; rfl, ← Complex.ofReal_log hpos]; push_cast; rfl, Complex.ofReal_im]
  have hS_bound : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖TauCeti.schwarzian f z‖ ≤ (TauCeti.schwarzian F (‖z‖ : ℂ)).re := fun z hz ↦ by
    have hnz := ofReal_mem_ball_iff.mpr ⟨by linarith [norm_nonneg z], mem_ball_zero_iff.mp hz⟩
    rw [show (TauCeti.schwarzian F (‖z‖ : ℂ)).re = 2 / (1 - ‖z‖ ^ 2) ^ 2 by
      rw [hF_S (‖z‖ : ℂ) hnz]; norm_cast]
    exact hf_N0.1.2 z hz
  have hI2_ball : Complex.I / 2 ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_I, Complex.norm_ofNat]; norm_num
  have hhalf_ball : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hI2_eq : ‖preSchwarzian f (Complex.I / 2)‖ = (preSchwarzian F (‖Complex.I / 2‖ : ℂ)).re := by
    rw [hf_eq_rot, preSchwarzian_rot hF_lu hI_norm hI2_ball, norm_mul, hI_norm, one_mul,
      show Complex.I * (Complex.I / 2) = (-1 / 2 : ℂ) by
        linear_combination (1 / 2 : ℂ) * Complex.I_sq,
      show (‖Complex.I / 2‖ : ℂ) = (1 / 2 : ℂ) by
        rw [norm_div, Complex.norm_I, Complex.norm_ofNat]; norm_num,
      hF_pre (-1 / 2) (by rw [mem_ball_zero_iff]; norm_num), hF_pre (1 / 2) hhalf_ball]; norm_num
  have hpre_ne : preSchwarzian f (1 / 2) ≠ preSchwarzian F (1 / 2) := by
    rw [hf_eq_rot, preSchwarzian_rot hF_lu hI_norm hhalf_ball,
      hF_pre (Complex.I * (1 / 2)) (mul_mem_ball hI_norm hhalf_ball), hF_pre (1 / 2) hhalf_ball]
    intro heq; have hsim := congrArg Complex.re heq
    rw [show 1 - (Complex.I * (1 / 2 : ℂ)) ^ 2 = (5 / 4 : ℂ) by
        linear_combination -(1 / 4 : ℂ) * Complex.I_sq,
      show Complex.I * (2 * (Complex.I * (1 / 2 : ℂ)) / (5 / 4 : ℂ)) = (-4 / 5 : ℂ) by
        linear_combination (4 / 5 : ℂ) * Complex.I_sq] at hsim
    norm_num at hsim
  have hnot_eq : ¬ Set.EqOn f F (Metric.ball (0 : ℂ) 1) := fun heq ↦ by
    have hev := eventuallyEq_of_mem (isOpen_ball.mem_nhds hhalf_ball) heq
    exact hpre_ne (by rw [preSchwarzian_apply, preSchwarzian_apply, hev.deriv_eq,
      hev.iteratedDeriv_eq])
  exact ⟨hF_N0, hf_N0, hF_real, hS_bound, hI2_ball, div_ne_zero Complex.I_ne_zero two_ne_zero,
    hI2_eq, hpre_ne, hnot_eq⟩

end Counterexample

end Papers.arxiv_2510_20065
