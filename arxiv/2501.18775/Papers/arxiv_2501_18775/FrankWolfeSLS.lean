module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deborah Hendrych, Sebastian Pokutta,
   Mathieu Besançon, and David Martínez-Rubio, "Secant Line Search for Frank-Wolfe Algorithms",
   arXiv:2501.18775, https://arxiv.org/abs/2501.18775. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SelfConcordant
public import PaperLib.Optimization.FirstOrder.SecantConvergence
public import Papers.arxiv_2501_18775.InexactLineSearch

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Convex.Strong

/-!
# Secant Line Search for Frank–Wolfe Algorithms

Formalization of Section 3 (*The Secant Method for Line Search in Frank-Wolfe Algorithms*) of
Deborah Hendrych, Sebastian Pokutta, Mathieu Besançon, and David Martínez-Rubio, *Secant Line
Search for Frank-Wolfe Algorithms* (`arXiv:2501.18775`), on a general real inner product space `E`.

## Main declarations

* **Line-search derivative, SLS operators, and short-step comparison**:
  `Papers.«arxiv_2501_18775».slsDeriv`, `Papers.«arxiv_2501_18775».slsDeriv_def`,
  `Papers.«arxiv_2501_18775».slsDeriv_zero`, `Papers.«arxiv_2501_18775».slsDeriv_zero_dir`,
  `Papers.«arxiv_2501_18775».hasDerivAt_descentLineObj_eq_neg_slsDeriv`,
  `Papers.«arxiv_2501_18775».slsStep`, `Papers.«arxiv_2501_18775».slsStep_def`,
  `Papers.«arxiv_2501_18775».slsStep_mem_Icc`,
  `Papers.«arxiv_2501_18775».slsStep_eq_clampedSecantStep_neg`,
  `Papers.«arxiv_2501_18775».slsIter`, `Papers.«arxiv_2501_18775».slsIter_def`,
  `Papers.«arxiv_2501_18775».slsIter_zero`, `Papers.«arxiv_2501_18775».slsIter_one`,
  `Papers.«arxiv_2501_18775».slsIter_add_two`,
  `Papers.«arxiv_2501_18775».slsIter_mem_Icc`,
  `Papers.«arxiv_2501_18775».slsIter_eq_clampedSecantIter_neg`,
  `Papers.«arxiv_2501_18775».strictConvexOn_descentLineObj`,
  `Papers.«arxiv_2501_18775».strictAntiOn_slsDeriv`,
  `Papers.«arxiv_2501_18775».slsDeriv_zero_pos_of_not_isMinOn`,
  `Papers.«arxiv_2501_18775».existsUnique_lineMin_of_strictConvexOn`,
  `Papers.«arxiv_2501_18775».lineMin_interior_and_root_of_sign_change`,
  `Papers.«arxiv_2501_18775».lineMin_eq_one_of_slsDeriv_one_nonneg`,
  `Papers.«arxiv_2501_18775».shortStep`, `Papers.«arxiv_2501_18775».shortStep_def`,
  `Papers.«arxiv_2501_18775».shortStep_mem_Icc`,
  `Papers.«arxiv_2501_18775».descentLineObj_shortStep_le`,
  `Papers.«arxiv_2501_18775».descentLineObj_lineMin_le_shortStep`.
* **Counterexamples to the unguarded global SLS convergence claim and boundary termination**:
  `Papers.«arxiv_2501_18775».slsCounterexampleObj`,
  `Papers.«arxiv_2501_18775».slsCounterexampleObj_def`,
  `Papers.«arxiv_2501_18775».sls_strictly_convex_smooth_divergence_counterexample`,
  `Papers.«arxiv_2501_18775».sls_boundary_optimum_nontermination`.
* **Repaired SLS call and outer Frank–Wolfe convergence theorems**:
  `Papers.«arxiv_2501_18775».thm_sls_call_convergence`,
  `Papers.«arxiv_2501_18775».exists_slsIter_eps_minimizer`,
  `Papers.«arxiv_2501_18775».sls_call_convergence_of_third_deriv_mul_pos`,
  `Papers.«arxiv_2501_18775».thm_fw_with_sls_convergence`.
* **Self-concordant superlinear golden-ratio convergence**:
  `Papers.«arxiv_2501_18775».rem_self_concordant_simple_root_and_superlinear`.
* **Convex quadratics and one-step SLS exactness**:
  `Papers.«arxiv_2501_18775».quadObj`, `Papers.«arxiv_2501_18775».quadObj_def`,
  `Papers.«arxiv_2501_18775».quadGrad`, `Papers.«arxiv_2501_18775».quadGrad_def`,
  `Papers.«arxiv_2501_18775».hasFDerivAt_quadObj`,
  `Papers.«arxiv_2501_18775».convexOn_quadObj`,
  `Papers.«arxiv_2501_18775».hasLipschitzGrad_quadObj`,
  `Papers.«arxiv_2501_18775».slsDeriv_quadObj`,
  `Papers.«arxiv_2501_18775».descentLineObj_quadObj`,
  `Papers.«arxiv_2501_18775».rem_sls_quadratic_one_step`.
* **Positive intended-domain non-vacuity witness**:
  `Papers.«arxiv_2501_18775».slsLogBarrierWitnessObj`,
  `Papers.«arxiv_2501_18775».slsLogBarrierWitnessObj_def`,
  `Papers.«arxiv_2501_18775».sls_log_barrier_global_and_superlinear_witness`.

## Source correspondence

Read against `secant_linesearch.tex` (`arXiv:2501.18775`),
Section 3 (lines 407–537):

* Equation (3.3), Equation (3.4), Algorithm 2:
  `slsDeriv`, `hasDerivAt_descentLineObj_eq_neg_slsDeriv`, `slsStep`, `slsIter`,
  `slsIter_eq_clampedSecantIter_neg`, `strictConvexOn_descentLineObj`, `strictAntiOn_slsDeriv`,
  `slsDeriv_zero_pos_of_not_isMinOn`, `existsUnique_lineMin_of_strictConvexOn`,
  `lineMin_interior_and_root_of_sign_change`, `lineMin_eq_one_of_slsDeriv_one_nonneg`,
  `shortStep`, `descentLineObj_shortStep_le`, `descentLineObj_lineMin_le_shortStep`.
* Theorem 3.1:
  `sls_strictly_convex_smooth_divergence_counterexample`, `sls_boundary_optimum_nontermination`,
  `thm_sls_call_convergence`, `exists_slsIter_eps_minimizer`,
  `sls_call_convergence_of_third_deriv_mul_pos`, `thm_fw_with_sls_convergence`.
* Remark 3.2:
  `rem_self_concordant_simple_root_and_superlinear`.
* Remark 3.4:
  `quadObj`, `quadGrad`, `hasFDerivAt_quadObj`, `convexOn_quadObj`, `hasLipschitzGrad_quadObj`,
  `slsDeriv_quadObj`, `descentLineObj_quadObj`, `rem_sls_quadratic_one_step`.

## Formalization notes

* Line 448 prints `φ(γ) = ⟪f(x_t - γ d_t), d_t⟫` missing `∇`, whereas the intended formula
  `⟪∇f(x_t - γ d_t), d_t⟫` appears in lines 451–452 and Algorithm 2 (lines 466–473). Moreover,
  `∂/∂γ f(x - γ d) = -φ(γ)`, and `slsIter` is invariant under `φ ↦ -φ`
  (`slsIter_eq_clampedSecantIter_neg`).
* See `README.md` (`## Formalization Notes`) for details on the Theorem 3.1 and Algorithm 2
  counterexamples and repairs (`sls_strictly_convex_smooth_divergence_counterexample`,
  `sls_boundary_optimum_nontermination`).
-/

@[expose] public section

noncomputable section

open Filter Set BigOperators
open scoped RealInnerProductSpace Topology

namespace Papers.«arxiv_2501_18775»

/-! ### 1. Line-search subproblem, SLS operators, strict convexity, and short-step comparison -/

section SLSOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sub_smul_sub_eq_convexCombo (x v : E) (γ : ℝ) :
    x - γ • (x - v) = (1 - γ) • x + γ • v := by module

private lemma add_inner_le_of_convexOn_set {X : Set E} {f : E → ℝ} {g : E → E}
    (hf : ConvexOn ℝ X f) (hd : ∀ y ∈ X, HasFDerivAt f (innerSL ℝ (g y)) y) :
    ∀ y ∈ X, ∀ w ∈ X, f y + ⟪g y, w - y⟫ ≤ f w := fun y hy w hw ↦ by
  simpa using (strongConvexOn_zero.2 hf).add_add_le_of_hasFDerivWithinAt hy hw
    (hd y hy).hasFDerivWithinAt

/-- Line-search directional derivative `φ(γ) = ⟪g (x - γ • d), d⟫` used by the Secant Line Search
recursion (equal to `-∂/∂γ f(x - γ • d)`). -/
def slsDeriv (g : E → E) (x d : E) (γ : ℝ) : ℝ := ⟪g (x - γ • d), d⟫

/-- Definitional unfolding of `slsDeriv`. -/
theorem slsDeriv_def (g : E → E) (x d : E) (γ : ℝ) :
    slsDeriv g x d γ = ⟪g (x - γ • d), d⟫ := rfl

@[simp, grind =]
theorem slsDeriv_zero (g : E → E) (x d : E) : slsDeriv g x d 0 = ⟪g x, d⟫ := by
  simp [slsDeriv_def]

@[simp, grind =]
theorem slsDeriv_zero_dir (g : E → E) (x : E) (γ : ℝ) : slsDeriv g x 0 γ = 0 := by
  simp [slsDeriv_def]

/-- Differentiating `Optimization.descentLineObj f x d` at `γ` gives `-slsDeriv g x d γ` whenever
`f` has Fréchet gradient `g (x - γ • d)` at `x - γ • d`. -/
theorem hasDerivAt_descentLineObj_eq_neg_slsDeriv {f : E → ℝ} {g : E → E} {x d : E} {γ : ℝ}
    (hf : HasFDerivAt f (innerSL ℝ (g (x - γ • d))) (x - γ • d)) :
    HasDerivAt (Optimization.descentLineObj f x d) (-slsDeriv g x d γ) γ := by
  have hline : HasDerivAt (fun t : ℝ ↦ x - t • d) (-d) γ := by
    simpa [one_smul] using (hasDerivAt_const γ x).fun_sub ((hasDerivAt_id γ).smul_const d)
  have hcomp : HasDerivAt (f ∘ fun t : ℝ ↦ x - t • d) (innerSL ℝ (g (x - γ • d)) (-d)) γ :=
    hf.comp_hasDerivAt γ hline
  have hval : innerSL ℝ (g (x - γ • d)) (-d) = -slsDeriv g x d γ := by
    simp [slsDeriv_def, inner_neg_right]
  rw [hval] at hcomp
  exact hcomp

/-- One clipped Secant Line Search step on `[0, γmax]` applied to `slsDeriv g x d`. -/
def slsStep (g : E → E) (x d : E) (γmax γ₀ γ₁ : ℝ) : ℝ :=
  Optimization.clampedSecantStep (slsDeriv g x d) 0 γmax γ₀ γ₁

/-- Definitional unfolding of `slsStep`. -/
theorem slsStep_def (g : E → E) (x d : E) (γmax γ₀ γ₁ : ℝ) :
    slsStep g x d γmax γ₀ γ₁ = Optimization.clampedSecantStep (slsDeriv g x d) 0 γmax γ₀ γ₁ := rfl

/-- Whenever `0 ≤ γmax`, every `slsStep` output lies in `[0, γmax]`. -/
theorem slsStep_mem_Icc {g : E → E} {x d : E} {γmax γ₀ γ₁ : ℝ} (hγmax : 0 ≤ γmax) :
    slsStep g x d γmax γ₀ γ₁ ∈ Icc (0 : ℝ) γmax :=
  Optimization.clampedSecantStep_mem_Icc hγmax

/-- Sign invariance of `slsStep`: applying the clamped secant step to `slsDeriv` equals applying
it to `-slsDeriv` (the exact derivative of `Optimization.descentLineObj`). -/
theorem slsStep_eq_clampedSecantStep_neg (g : E → E) (x d : E) (γmax γ₀ γ₁ : ℝ) :
    slsStep g x d γmax γ₀ γ₁ =
      Optimization.clampedSecantStep (fun γ ↦ -slsDeriv g x d γ) 0 γmax γ₀ γ₁ := by
  rw [slsStep_def, Optimization.clampedSecantStep_def, Optimization.clampedSecantStep_def,
    Optimization.secantStep_neg]

/-- Clipped Secant Line Search iteration on `[0, γmax]` initialized at `(γ₀, γ₁)`. -/
def slsIter (g : E → E) (x d : E) (γmax γ₀ γ₁ : ℝ) : ℕ → ℝ :=
  Optimization.clampedSecantIter (slsDeriv g x d) 0 γmax γ₀ γ₁

/-- Definitional unfolding of `slsIter`. -/
theorem slsIter_def (g : E → E) (x d : E) (γmax γ₀ γ₁ : ℝ) :
    slsIter g x d γmax γ₀ γ₁ = Optimization.clampedSecantIter (slsDeriv g x d) 0 γmax γ₀ γ₁ := rfl

@[simp, grind =]
theorem slsIter_zero (g : E → E) (x d : E) (γmax γ₀ γ₁ : ℝ) :
    slsIter g x d γmax γ₀ γ₁ 0 = γ₀ := rfl

@[simp, grind =]
theorem slsIter_one (g : E → E) (x d : E) (γmax γ₀ γ₁ : ℝ) :
    slsIter g x d γmax γ₀ γ₁ 1 = γ₁ := rfl

@[simp, grind =]
theorem slsIter_add_two (g : E → E) (x d : E) (γmax γ₀ γ₁ : ℝ) (n : ℕ) :
    slsIter g x d γmax γ₀ γ₁ (n + 2) =
      slsStep g x d γmax (slsIter g x d γmax γ₀ γ₁ n) (slsIter g x d γmax γ₀ γ₁ (n + 1)) := rfl

/-- If `0 ≤ γmax` and `γ₀, γ₁ ∈ [0, γmax]`, every iterate of `slsIter` remains in `[0, γmax]`. -/
theorem slsIter_mem_Icc {g : E → E} {x d : E} {γmax γ₀ γ₁ : ℝ}
    (hγmax : 0 ≤ γmax) (h₀ : γ₀ ∈ Icc (0 : ℝ) γmax) (h₁ : γ₁ ∈ Icc (0 : ℝ) γmax) :
    ∀ n : ℕ, slsIter g x d γmax γ₀ γ₁ n ∈ Icc (0 : ℝ) γmax :=
  Optimization.clampedSecantIter_mem_Icc hγmax h₀ h₁

/-- Sign invariance of the entire `slsIter` trajectory under `slsDeriv ↦ -slsDeriv`. -/
theorem slsIter_eq_clampedSecantIter_neg (g : E → E) (x d : E) (γmax γ₀ γ₁ : ℝ) :
    ∀ n : ℕ, slsIter g x d γmax γ₀ γ₁ n =
      Optimization.clampedSecantIter (fun γ ↦ -slsDeriv g x d γ) 0 γmax γ₀ γ₁ n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      rw [slsIter_add_two, Optimization.clampedSecantIter_add_two,
        slsIter_eq_clampedSecantIter_neg g x d γmax γ₀ γ₁ n,
        slsIter_eq_clampedSecantIter_neg g x d γmax γ₀ γ₁ (n + 1),
        slsStep_eq_clampedSecantStep_neg]

/-- Restricting a strictly convex function `f` on `X` to the segment `[x, v]` (`v ≠ x`) yields a
strictly convex line-search objective on `[0, 1]`. -/
theorem strictConvexOn_descentLineObj {X : Set E} {f : E → ℝ} {x v : E}
    (hf : StrictConvexOn ℝ X f) (hx : x ∈ X) (hv : v ∈ X) (hvx : v ≠ x) :
    StrictConvexOn ℝ (Icc (0 : ℝ) 1) (Optimization.descentLineObj f x (x - v)) := by
  refine ⟨convex_Icc 0 1, fun s hs t ht hst a b ha hb hab ↦ ?_⟩
  have hys : x - s • (x - v) ∈ X := by
    rw [sub_smul_sub_eq_convexCombo]
    exact hf.1 hx hv (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  have hyt : x - t • (x - v) ∈ X := by
    rw [sub_smul_sub_eq_convexCombo]
    exact hf.1 hx hv (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hne : x - s • (x - v) ≠ x - t • (x - v) := fun heq ↦ by
    have hdiff : (t - s) • (x - v) = 0 :=
      (show (t - s) • (x - v) = (x - s • (x - v)) - (x - t • (x - v)) by module).trans
        (sub_eq_zero.2 heq)
    rcases smul_eq_zero.1 hdiff with hts | hxv
    · exact hst (sub_eq_zero.1 hts).symm
    · exact hvx (sub_eq_zero.1 hxv).symm
  have hcomb : x - (a • s + b • t) • (x - v) = a • (x - s • (x - v)) + b • (x - t • (x - v)) := by
    simp only [smul_eq_mul]
    calc x - (a * s + b * t) • (x - v)
        = (a + b) • x - (a * s + b * t) • (x - v) := by rw [hab, one_smul]
      _ = a • (x - s • (x - v)) + b • (x - t • (x - v)) := by module
  simpa only [Optimization.descentLineObj_def, hcomb] using hf.2 hys hyt hne ha hb hab

/-- For a differentiable strictly convex function `f` on `X` and `v ≠ x` in `X`, the line-search
directional derivative `slsDeriv g x (x - v)` is strictly decreasing on `[0, 1]` (equivalently,
the derivative of `Optimization.descentLineObj f x (x - v)` is strictly increasing on `[0, 1]`). -/
theorem strictAntiOn_slsDeriv {X : Set E} {f : E → ℝ} {g : E → E} {x v : E}
    (hf : StrictConvexOn ℝ X f) (hd : ∀ y ∈ X, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hx : x ∈ X) (hv : v ∈ X) (hvx : v ≠ x) :
    StrictAntiOn (slsDeriv g x (x - v)) (Icc (0 : ℝ) 1) := by
  intro s hs t ht hst
  set ys : E := x - s • (x - v)
  set yt : E := x - t • (x - v)
  set ym : E := (1 / 2 : ℝ) • ys + (1 / 2 : ℝ) • yt
  have hys : ys ∈ X := by
    rw [show ys = (1 - s) • x + s • v from sub_smul_sub_eq_convexCombo x v s]
    exact hf.1 hx hv (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  have hyt : yt ∈ X := by
    rw [show yt = (1 - t) • x + t • v from sub_smul_sub_eq_convexCombo x v t]
    exact hf.1 hx hv (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hym : ym ∈ X := hf.1 hys hyt (by norm_num) (by norm_num) (by norm_num)
  have hne : ys ≠ yt := fun heq ↦ by
    have hdiff : (t - s) • (x - v) = 0 :=
      (show (t - s) • (x - v) = ys - yt by dsimp only [ys, yt]; module).trans (sub_eq_zero.2 heq)
    rcases smul_eq_zero.1 hdiff with hts | hxv
    · exact hst.ne' (sub_eq_zero.1 hts)
    · exact hvx (sub_eq_zero.1 hxv).symm
  have hstrict := hf.2 hys hyt hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hsupp := add_inner_le_of_convexOn_set hf.convexOn hd
  have h1 := hsupp ys hys ym hym
  have h2 := hsupp yt hyt ym hym
  rw [show ym - ys = ((s - t) / 2) • (x - v) by dsimp only [ym, ys, yt]; module,
    real_inner_smul_right] at h1
  rw [show ym - yt = ((t - s) / 2) • (x - v) by dsimp only [ym, ys, yt]; module,
    real_inner_smul_right] at h2
  simp only [smul_eq_mul] at hstrict
  have hfac : ((t - s) / 2) * (⟪g yt, x - v⟫ - ⟪g ys, x - v⟫) < 0 := by linarith
  have hpos : 0 < (t - s) / 2 := half_pos (sub_pos.2 hst)
  have hlt : ⟪g yt, x - v⟫ - ⟪g ys, x - v⟫ < 0 := by nlinarith
  simpa [slsDeriv_def, ys, yt] using sub_neg.1 hlt

/-- At any non-optimal point `x ∈ X` of a differentiable convex function `f` on `X`, any linear
minimization oracle vertex `v ∈ X` gives a strictly positive Frank–Wolfe gap
`0 < slsDeriv g x (x - v) 0`, so `x - v` is a strict descent direction. -/
theorem slsDeriv_zero_pos_of_not_isMinOn {X : Set E} {f : E → ℝ} {g : E → E} {x v : E}
    (hf : ConvexOn ℝ X f) (hd : ∀ y ∈ X, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hx : x ∈ X) (hv : ∀ w ∈ X, ⟪g x, v⟫ ≤ ⟪g x, w⟫) (hnot : ¬ IsMinOn f X x) :
    0 < slsDeriv g x (x - v) 0 := by
  have hex : ∃ w ∈ X, f w < f x := by
    by_contra h; push Not at h; exact hnot fun w hw ↦ h w hw
  obtain ⟨w, hw, hfw⟩ := hex
  have hneg : ⟪g x, w - x⟫ < 0 := by linarith [add_inner_le_of_convexOn_set hf hd x hx w hw]
  rw [inner_sub_right] at hneg
  rw [slsDeriv_zero, inner_sub_right]
  linarith [hv w hw]

/-- On `[0, 1]`, a continuous strictly convex function `f` on `X` attains a unique minimizer along
the segment from `x` to `v` (`v ≠ x`). -/
theorem existsUnique_lineMin_of_strictConvexOn {X : Set E} {f : E → ℝ} {x v : E}
    (hf : StrictConvexOn ℝ X f) (hcont : ContinuousOn f X) (hx : x ∈ X) (hv : v ∈ X)
    (hvx : v ≠ x) :
    ∃! γa : ℝ, γa ∈ Icc (0 : ℝ) 1 ∧
      IsMinOn (Optimization.descentLineObj f x (x - v)) (Icc (0 : ℝ) 1) γa := by
  have hseg_cont : Continuous (fun γ : ℝ ↦ x - γ • (x - v)) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hseg_maps : MapsTo (fun γ : ℝ ↦ x - γ • (x - v)) (Icc (0 : ℝ) 1) X := fun γ hγ ↦ by
    change x - γ • (x - v) ∈ X
    rw [sub_smul_sub_eq_convexCombo]
    exact hf.1 hx hv (sub_nonneg.2 hγ.2) hγ.1 (sub_add_cancel 1 γ)
  have hline_cont : ContinuousOn (Optimization.descentLineObj f x (x - v)) (Icc (0 : ℝ) 1) :=
    hcont.comp hseg_cont.continuousOn hseg_maps
  obtain ⟨γa, hγa, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hline_cont
  refine ⟨γa, ⟨hγa, hmin⟩, fun γb ⟨hγb, hminb⟩ ↦ ?_⟩
  by_contra hne
  have hmid : (1 / 2 : ℝ) * γa + (1 / 2 : ℝ) * γb ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hγa.1, hγb.1], by linarith [hγa.2, hγb.2]⟩
  have hlt := (strictConvexOn_descentLineObj hf hx hv hvx).2 hγa hγb (Ne.symm hne)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have hle_a : Optimization.descentLineObj f x (x - v) γa ≤
      Optimization.descentLineObj f x (x - v) ((1 / 2 : ℝ) * γa + (1 / 2 : ℝ) * γb) := hmin hmid
  have hle_b : Optimization.descentLineObj f x (x - v) γb ≤
      Optimization.descentLineObj f x (x - v) ((1 / 2 : ℝ) * γa + (1 / 2 : ℝ) * γb) := hminb hmid
  linarith

/-- If `slsDeriv g x (x - v)` is strictly positive at `0` and strictly negative at `1`, then any
constrained minimizer `γa ∈ [0, 1]` of `Optimization.descentLineObj f x (x - v)` lies strictly in
`(0, 1)` and satisfies the optimality equation `slsDeriv g x (x - v) γa = 0`. -/
theorem lineMin_interior_and_root_of_sign_change {X : Set E} {f : E → ℝ} {g : E → E} {x v : E}
    {γa : ℝ} (hX : Convex ℝ X) (hd : ∀ y ∈ X, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hx : x ∈ X) (hv : v ∈ X) (h0 : 0 < slsDeriv g x (x - v) 0)
    (h1 : slsDeriv g x (x - v) 1 < 0) (hγa : γa ∈ Icc (0 : ℝ) 1)
    (hmin : IsMinOn (Optimization.descentLineObj f x (x - v)) (Icc (0 : ℝ) 1) γa) :
    γa ∈ Ioo (0 : ℝ) 1 ∧ slsDeriv g x (x - v) γa = 0 := by
  have hderiv : ∀ γ ∈ Icc (0 : ℝ) 1,
      HasDerivAt (Optimization.descentLineObj f x (x - v)) (-slsDeriv g x (x - v) γ) γ :=
    fun γ hγ ↦ hasDerivAt_descentLineObj_eq_neg_slsDeriv <| hd _ <| by
      rw [sub_smul_sub_eq_convexCombo]
      exact hX hx hv (sub_nonneg.2 hγ.2) hγ.1 (sub_add_cancel 1 γ)
  have hne0 : γa ≠ 0 := by
    rintro rfl
    have hev := ((hasDerivAt_iff_tendsto_slope.1 (hderiv 0 ⟨le_rfl, zero_le_one⟩)).mono_left
      (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ne_of_gt ht))).eventually
      (gt_mem_nhds (neg_neg_of_pos h0))
    obtain ⟨t, ht_slope, ht_ioo⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    rw [slope_def_field, sub_zero, div_lt_iff₀ ht_ioo.1, zero_mul, sub_lt_zero] at ht_slope
    exact ht_slope.not_ge (hmin ⟨ht_ioo.1.le, ht_ioo.2.le⟩)
  have hne1 : γa ≠ 1 := by
    rintro rfl
    have hev := ((hasDerivAt_iff_tendsto_slope.1 (hderiv 1 ⟨zero_le_one, le_rfl⟩)).mono_left
      (nhdsWithin_mono 1 (fun t (ht : t ∈ Iio (1 : ℝ)) ↦ ne_of_lt ht))).eventually
      (lt_mem_nhds (neg_pos.2 h1))
    obtain ⟨t, ht_slope, ht_ioo⟩ := (hev.and (Ioo_mem_nhdsLT zero_lt_one)).exists
    rw [slope_def_field] at ht_slope
    have hlt_f : Optimization.descentLineObj f x (x - v) t <
        Optimization.descentLineObj f x (x - v) 1 := by
      have hmul := mul_neg_of_pos_of_neg ht_slope (sub_neg.2 ht_ioo.2)
      rw [div_mul_cancel₀ _ (sub_ne_zero.2 ht_ioo.2.ne)] at hmul
      linarith
    exact hlt_f.not_ge (hmin ⟨ht_ioo.1.le, ht_ioo.2.le⟩)
  have hioo : γa ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hγa.1 hne0.symm, lt_of_le_of_ne hγa.2 hne1⟩
  exact ⟨hioo, neg_eq_zero.1 ((hmin.isLocalMin (Icc_mem_nhds hioo.1 hioo.2)).hasDerivAt_eq_zero
    (hderiv γa hγa))⟩

/-- Boundary optimality on `[0, 1]`: for a differentiable convex function `f` on `X`, if
`0 ≤ slsDeriv g x (x - v) 1`, then the clipped boundary step `γ = 1` minimizes
`Optimization.descentLineObj f x (x - v)` over `[0, 1]`. -/
theorem lineMin_eq_one_of_slsDeriv_one_nonneg {X : Set E} {f : E → ℝ} {g : E → E} {x v : E}
    (hf : ConvexOn ℝ X f) (hd : ∀ y ∈ X, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hx : x ∈ X) (hv : v ∈ X) (h1 : 0 ≤ slsDeriv g x (x - v) 1) :
    IsMinOn (Optimization.descentLineObj f x (x - v)) (Icc (0 : ℝ) 1) 1 := by
  intro γ hγ
  have h1_eq : x - (1 : ℝ) • (x - v) = v := by module
  have hγ_mem : x - γ • (x - v) ∈ X := by
    rw [sub_smul_sub_eq_convexCombo]
    exact hf.1 hx hv (sub_nonneg.2 hγ.2) hγ.1 (sub_add_cancel 1 γ)
  have hsupp := add_inner_le_of_convexOn_set hf hd v hv (x - γ • (x - v)) hγ_mem
  rw [show x - γ • (x - v) - v = (1 - γ) • (x - v) by module, real_inner_smul_right] at hsupp
  rw [slsDeriv_def, h1_eq] at h1
  have hnn : 0 ≤ (1 - γ) * ⟪g v, x - v⟫ := mul_nonneg (sub_nonneg.2 hγ.2) h1
  change f (x - (1 : ℝ) • (x - v)) ≤ f (x - γ • (x - v))
  rw [h1_eq]; linarith

/-- Frank–Wolfe short-step size `max 0 (min (⟪g x, d⟫ / (L * ‖d‖²)) 1)`. -/
def shortStep (g : E → E) (L : ℝ) (x d : E) : ℝ :=
  max 0 (min (⟪g x, d⟫ / (L * ‖d‖ ^ 2)) 1)

/-- Definitional unfolding of `shortStep`. -/
theorem shortStep_def (g : E → E) (L : ℝ) (x d : E) :
    shortStep g L x d = max 0 (min (⟪g x, d⟫ / (L * ‖d‖ ^ 2)) 1) := rfl

/-- Every short-step size lies in `[0, 1]`. -/
theorem shortStep_mem_Icc (g : E → E) (L : ℝ) (x d : E) :
    shortStep g L x d ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- Explicit Frank–Wolfe short-step decrease bound under `L`-smoothness along `[0, 1]`:
if `0 < L`, `d ≠ 0`, and `0 ≤ ⟪g x, d⟫`, then `shortStep g L x d` guarantees decrease at least
`min (⟪g x, d⟫² / (2 L ‖d‖²)) (⟪g x, d⟫ / 2)`. -/
theorem descentLineObj_shortStep_le {f : E → ℝ} {g : E → E} {L : ℝ} {x d : E}
    (hL : 0 < L) (hd0 : d ≠ 0) (hgap : 0 ≤ ⟪g x, d⟫)
    (hsmooth : ∀ γ ∈ Icc (0 : ℝ) 1,
      Optimization.descentLineObj f x d γ ≤ f x - γ * ⟪g x, d⟫ + L / 2 * γ ^ 2 * ‖d‖ ^ 2) :
    Optimization.descentLineObj f x d (shortStep g L x d) ≤
      f x - min (⟪g x, d⟫ ^ 2 / (2 * L * ‖d‖ ^ 2)) (⟪g x, d⟫ / 2) := by
  have hd2 : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hd0)
  have hLd2 : 0 < L * ‖d‖ ^ 2 := mul_pos hL hd2
  set γs := shortStep g L x d
  have hsm := hsmooth γs (shortStep_mem_Icc g L x d)
  by_cases hle : ⟪g x, d⟫ ≤ L * ‖d‖ ^ 2
  · have hγs : γs = ⟪g x, d⟫ / (L * ‖d‖ ^ 2) := by
      simp [γs, shortStep_def, min_eq_left ((div_le_one hLd2).2 hle),
        max_eq_right (div_nonneg hgap hLd2.le)]
    have hval : γs * ⟪g x, d⟫ - L / 2 * γs ^ 2 * ‖d‖ ^ 2 = ⟪g x, d⟫ ^ 2 / (2 * L * ‖d‖ ^ 2) := by
      rw [hγs]; field_simp [hL.ne', hd2.ne']; ring
    linarith [min_le_left (⟪g x, d⟫ ^ 2 / (2 * L * ‖d‖ ^ 2)) (⟪g x, d⟫ / 2)]
  · push Not at hle
    have hγs : γs = 1 := by
      simp [γs, shortStep_def, min_eq_right ((one_lt_div hLd2).2 hle).le]
    rw [hγs] at hsm ⊢
    linarith [min_le_right (⟪g x, d⟫ ^ 2 / (2 * L * ‖d‖ ^ 2)) (⟪g x, d⟫ / 2)]

/-- Any exact line-search minimizer `γa ∈ [0, 1]` achieves objective value at least as small as
the short step `shortStep g L x d` (and therefore inherits the full short-step decrease bound). -/
theorem descentLineObj_lineMin_le_shortStep {f : E → ℝ} {g : E → E} {L : ℝ} {x d : E} {γa : ℝ}
    (hmin : IsMinOn (Optimization.descentLineObj f x d) (Icc (0 : ℝ) 1) γa) :
    Optimization.descentLineObj f x d γa ≤
      Optimization.descentLineObj f x d (shortStep g L x d) :=
  hmin (shortStep_mem_Icc g L x d)

end SLSOperator

/-! ### 2. Counterexamples to unguarded global SLS convergence and boundary termination -/

section Counterexamples

/-- Smooth, strictly convex, `100`-smooth objective
`f(t) = (1 / 100) √(1 + (100 (t - 2 / 5))²)` on `ℝ`, whose unique minimizer is `t = 2 / 5`, used
to refute unguarded global SLS convergence from `γ₀ = 0`, `γ₁ = ρ ∈ (0, 7 / 20]`. -/
def slsCounterexampleObj (t : ℝ) : ℝ :=
  (1 / 100 : ℝ) * Real.sqrt (1 + (100 * (t - 2 / 5)) ^ 2)

/-- Definitional unfolding of `slsCounterexampleObj`. -/
theorem slsCounterexampleObj_def (t : ℝ) :
    slsCounterexampleObj t = (1 / 100 : ℝ) * Real.sqrt (1 + (100 * (t - 2 / 5)) ^ 2) := rfl

private def cePsi (t : ℝ) : ℝ :=
  100 * (t - 2 / 5) / Real.sqrt (1 + (100 * (t - 2 / 5)) ^ 2)

private def cePsi' (t : ℝ) : ℝ :=
  100 / ((1 + (100 * (t - 2 / 5)) ^ 2) * Real.sqrt (1 + (100 * (t - 2 / 5)) ^ 2))

private lemma ce_rad_pos (t : ℝ) : 0 < 1 + (100 * (t - 2 / 5)) ^ 2 := by positivity

private lemma hasDerivAt_slsCounterexampleObj (t : ℝ) :
    HasDerivAt slsCounterexampleObj (cePsi t) t := by
  have hu : HasDerivAt (fun x : ℝ ↦ 100 * (x - 2 / 5)) 100 t := by
    simpa using ((hasDerivAt_id t).sub_const (2 / 5 : ℝ)).const_mul 100
  have hrad : HasDerivAt (fun x : ℝ ↦ 1 + (100 * (x - 2 / 5)) ^ 2)
      (2 * (100 * (t - 2 / 5)) * 100) t := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (hasDerivAt_const t (1 : ℝ)).fun_add (hu.fun_pow 2)
  have hsqrt := (hrad.sqrt (ce_rad_pos t).ne').const_mul (1 / 100 : ℝ)
  have hs : Real.sqrt (1 + (100 * (t - 2 / 5)) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (ce_rad_pos t)).ne'
  have hval : (1 / 100 : ℝ) * (2 * (100 * (t - 2 / 5)) * 100 /
      (2 * Real.sqrt (1 + (100 * (t - 2 / 5)) ^ 2))) = cePsi t := by
    dsimp only [cePsi]; field_simp [hs]
  rw [hval] at hsqrt
  exact hsqrt

private lemma hasDerivAt_cePsi (t : ℝ) : HasDerivAt cePsi (cePsi' t) t := by
  have hu : HasDerivAt (fun x : ℝ ↦ 100 * (x - 2 / 5)) 100 t := by
    simpa using ((hasDerivAt_id t).sub_const (2 / 5 : ℝ)).const_mul 100
  have hrad : HasDerivAt (fun x : ℝ ↦ 1 + (100 * (x - 2 / 5)) ^ 2)
      (2 * (100 * (t - 2 / 5)) * 100) t := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (hasDerivAt_const t (1 : ℝ)).fun_add (hu.fun_pow 2)
  have hs_pos : 0 < Real.sqrt (1 + (100 * (t - 2 / 5)) ^ 2) := Real.sqrt_pos.2 (ce_rad_pos t)
  have hdiv := hu.fun_div (hrad.sqrt (ce_rad_pos t).ne') hs_pos.ne'
  set u := 100 * (t - 2 / 5)
  set r := 1 + u ^ 2
  set s := Real.sqrt r
  have hr : 0 < r := ce_rad_pos t
  have hsq : s ^ 2 = r := Real.sq_sqrt hr.le
  have hval : (100 * s - u * (2 * u * 100 / (2 * s))) / s ^ 2 = 100 / (r * s) := by
    field_simp [hs_pos.ne', hr.ne']; rw [hsq]; dsimp only [r]; ring
  change HasDerivAt (fun y : ℝ ↦ 100 * (y - 2 / 5) / Real.sqrt (1 + (100 * (y - 2 / 5)) ^ 2))
    (100 / (r * s)) t
  rw [← hval]
  exact hdiv

private lemma cePsi_strictMono : StrictMono cePsi :=
  strictMono_of_deriv_pos fun t ↦ by
    rw [(hasDerivAt_cePsi t).deriv]; dsimp only [cePsi']; have := ce_rad_pos t; positivity

private lemma cePsi_abs_lt_one (t : ℝ) : |cePsi t| < 1 := by
  dsimp only [cePsi]
  have hs : 0 < Real.sqrt (1 + (100 * (t - 2 / 5)) ^ 2) := Real.sqrt_pos.2 (ce_rad_pos t)
  rw [abs_div, abs_of_pos hs, div_lt_one hs]
  have hsq : |100 * (t - 2 / 5)| ^ 2 < Real.sqrt (1 + (100 * (t - 2 / 5)) ^ 2) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt (ce_rad_pos t).le]; linarith
  nlinarith [abs_nonneg (100 * (t - 2 / 5)), hs]

private lemma cePsi_bound {u c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hu : 0 ≤ u)
    (hsq : c ^ 2 / (1 - c ^ 2) ≤ u ^ 2) : c ≤ u / Real.sqrt (1 + u ^ 2) := by
  have h1c : 0 < 1 - c ^ 2 := by nlinarith
  have hle' : c ^ 2 * (1 + u ^ 2) ≤ u ^ 2 := by nlinarith [(div_le_iff₀ h1c).1 hsq]
  have hs : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [le_div_iff₀ hs]
  have hsq_le : (c * Real.sqrt (1 + u ^ 2)) ^ 2 ≤ u ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hle'
  nlinarith [mul_nonneg hc.le hs.le]

private lemma cePsi_neg_ge_of_le {t c : ℝ} (hc : 0 < c)
    (hsq : c ^ 2 / (1 - c ^ 2) ≤ (100 * (2 / 5 - t)) ^ 2) (ht : t ≤ 2 / 5) (hc1 : c < 1) :
    c ≤ -cePsi t := by
  have heq : -cePsi t = 100 * (2 / 5 - t) / Real.sqrt (1 + (100 * (2 / 5 - t)) ^ 2) := by
    dsimp only [cePsi]
    rw [show 100 * (t - 2 / 5) = -(100 * (2 / 5 - t)) by ring, neg_div, neg_neg,
      show (-(100 * (2 / 5 - t))) ^ 2 = (100 * (2 / 5 - t)) ^ 2 by ring]
  rw [heq]; exact cePsi_bound hc hc1 (by linarith) hsq

private lemma cePsi_ge_of_ge {t c : ℝ} (hc : 0 < c)
    (hsq : c ^ 2 / (1 - c ^ 2) ≤ (100 * (t - 2 / 5)) ^ 2) (ht : 2 / 5 ≤ t) (hc1 : c < 1) :
    c ≤ cePsi t :=
  cePsi_bound hc hc1 (by linarith) hsq

private lemma cePsi_zero_le : 99 / 100 ≤ -cePsi 0 :=
  cePsi_neg_ge_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma cePsi_one_ge : 99 / 100 ≤ cePsi 1 :=
  cePsi_ge_of_ge (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma ce_stepA {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) (7 / 20)) :
    Optimization.clampedSecantStep cePsi 0 1 0 v = 1 := by
  have hlt : 0 < v := hv.1
  have hne : cePsi v ≠ cePsi 0 := (cePsi_strictMono hlt).ne'
  obtain ⟨ξ, hξ, hξeq⟩ := Optimization.exists_hasDerivAt_eq_dividedDiff hlt.ne'
    (fun t _ ↦ (hasDerivAt_cePsi t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hasDerivAt_cePsi t)
  rw [min_eq_right hlt.le, max_eq_left hlt.le] at hξ
  have hu5 : 5 ≤ 100 * (2 / 5 - ξ) := by linarith [hξ.2.le.trans hv.2]
  have hrad25 : 25 < 1 + (100 * (ξ - 2 / 5)) ^ 2 := by nlinarith
  have hs5 : 5 < Real.sqrt (1 + (100 * (ξ - 2 / 5)) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hdd_pos : 0 < Optimization.dividedDiff cePsi v 0 := by
    rw [← hξeq]; dsimp only [cePsi']; have := ce_rad_pos ξ; positivity
  have hdd_lt : Optimization.dividedDiff cePsi v 0 < 4 / 5 := by
    rw [← hξeq]; dsimp only [cePsi']
    rw [div_lt_iff₀ (mul_pos (ce_rad_pos ξ) (Real.sqrt_pos.2 (ce_rad_pos ξ)))]; nlinarith
  have hsec : 1 < Optimization.secantStep cePsi 0 v := by
    rw [Optimization.secantStep_symm hne,
      Optimization.secantStep_eq_sub_div_dividedDiff hlt.ne hne.symm,
      Optimization.dividedDiff_symm, zero_sub, ← neg_div, lt_div_iff₀ hdd_pos]
    linarith [cePsi_zero_le]
  rw [Optimization.clampedSecantStep_def, min_eq_right hsec.le, max_eq_right zero_le_one]

private lemma ce_stepB {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) (7 / 20)) :
    Optimization.clampedSecantStep cePsi 0 1 v 1 ∈ Icc (12 / 25 : ℝ) (17 / 25) := by
  set p := -cePsi v; set q := cePsi 1
  have hp_ge : 98 / 100 ≤ p :=
    cePsi_neg_ge_of_le (by norm_num) (by nlinarith [hv.2]) (by linarith [hv.2]) (by norm_num)
  have hp_lt : p < 1 := by linarith [(abs_lt.1 (cePsi_abs_lt_one v)).1]
  have hq_ge : 99 / 100 ≤ q := cePsi_one_ge
  have hq_lt : q < 1 := (abs_lt.1 (cePsi_abs_lt_one 1)).2
  have hden : 0 < q + p := by linarith
  have hne : cePsi 1 ≠ cePsi v := fun h ↦ by dsimp only [p, q] at hden; linarith
  have hstep : Optimization.secantStep cePsi v 1 = (v * q + p) / (q + p) := by
    rw [Optimization.secantStep_eq_weighted_avg hne]
    rw [show v * cePsi 1 - 1 * cePsi v = v * q + p by dsimp only [p, q]; ring,
      show cePsi 1 - cePsi v = q + p by dsimp only [p, q]; ring]
  have hlo : 12 / 25 ≤ Optimization.secantStep cePsi v 1 := by
    rw [hstep, le_div_iff₀ hden]; nlinarith [hv.1]
  have hhi : Optimization.secantStep cePsi v 1 ≤ 17 / 25 := by
    rw [hstep, div_le_iff₀ hden]; nlinarith [hv.2]
  rw [Optimization.clampedSecantStep_eq_secantStep ⟨by linarith, by linarith⟩]
  exact ⟨hlo, hhi⟩

private lemma ce_stepC {w : ℝ} (hw : w ∈ Icc (12 / 25 : ℝ) (17 / 25)) :
    Optimization.clampedSecantStep cePsi 0 1 1 w = 0 := by
  have hlt : w < 1 := by linarith [hw.2]
  have hne : cePsi w ≠ cePsi 1 := (cePsi_strictMono hlt).ne
  obtain ⟨ξ, hξ, hξeq⟩ := Optimization.exists_hasDerivAt_eq_dividedDiff hlt.ne'
    (fun t _ ↦ (hasDerivAt_cePsi t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hasDerivAt_cePsi t)
  rw [min_eq_right hlt.le, max_eq_left hlt.le] at hξ
  have hu8 : 8 ≤ 100 * (ξ - 2 / 5) := by linarith [hw.1.trans hξ.1.le]
  have hrad64 : 64 < 1 + (100 * (ξ - 2 / 5)) ^ 2 := by nlinarith
  have hs8 : 8 < Real.sqrt (1 + (100 * (ξ - 2 / 5)) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hdd_pos : 0 < Optimization.dividedDiff cePsi 1 w := by
    rw [← hξeq]; dsimp only [cePsi']; have := ce_rad_pos ξ; positivity
  have hdd_lt : Optimization.dividedDiff cePsi 1 w < 1 / 5 := by
    rw [← hξeq]; dsimp only [cePsi']
    rw [div_lt_iff₀ (mul_pos (ce_rad_pos ξ) (Real.sqrt_pos.2 (ce_rad_pos ξ)))]; nlinarith
  have hsec : Optimization.secantStep cePsi 1 w < 0 := by
    rw [Optimization.secantStep_symm hne,
      Optimization.secantStep_eq_sub_div_dividedDiff hlt.ne' hne.symm]
    have hgt : 1 < cePsi 1 / Optimization.dividedDiff cePsi 1 w := by
      rw [lt_div_iff₀ hdd_pos]; linarith [cePsi_one_ge]
    linarith
  rw [Optimization.clampedSecantStep_def, min_eq_left (by linarith), max_eq_left hsec.le]

private lemma ce_stepD {w : ℝ} (hw : w ∈ Icc (12 / 25 : ℝ) (17 / 25)) :
    Optimization.clampedSecantStep cePsi 0 1 w 0 ∈ Ioc (0 : ℝ) (7 / 20) := by
  set r := cePsi w; set s := -cePsi 0
  have hr_ge : 99 / 100 ≤ r :=
    cePsi_ge_of_ge (by norm_num) (by nlinarith [hw.1]) (by linarith [hw.1]) (by norm_num)
  have hs_ge : 99 / 100 ≤ s := cePsi_zero_le
  have hs_lt : s < 1 := by linarith [(abs_lt.1 (cePsi_abs_lt_one 0)).1]
  have hden : 0 < r + s := by linarith
  have hne : cePsi 0 ≠ cePsi w := fun h ↦ by dsimp only [r, s] at hden; linarith
  have hstep : Optimization.secantStep cePsi w 0 = w * s / (r + s) := by
    rw [Optimization.secantStep_eq_weighted_avg hne]
    rw [show w * cePsi 0 - 0 * cePsi w = -(w * s) by dsimp only [s]; ring,
      show cePsi 0 - cePsi w = -(r + s) by dsimp only [r, s]; ring, neg_div_neg_eq]
  have hpos : 0 < Optimization.secantStep cePsi w 0 := by
    rw [hstep]; exact div_pos (mul_pos (by linarith [hw.1]) (by linarith)) hden
  have hhi : Optimization.secantStep cePsi w 0 ≤ 7 / 20 := by
    rw [hstep, div_le_iff₀ hden]; nlinarith [hw.2]
  rw [Optimization.clampedSecantStep_eq_secantStep ⟨hpos.le, by linarith⟩]
  exact ⟨hpos, hhi⟩

/-- **Counterexample to unguarded global SLS convergence.** The objective
`slsCounterexampleObj(t) = (1 / 100) √(1 + (100 (t - 2 / 5))²)` on the compact convex set
`X = [0, 1]` is `C^∞`, strictly convex on all of `ℝ`, and `100`-smooth, with unique minimizer
`2 / 5 ∈ (0, 1)` and unique linear-minimization vertex `v₀ = 1` at `x₀ = 0` (`d₀ = -1`). Yet for
every `ρ ∈ (0, 7 / 20]`, the SLS iterates `γ n = slsIter (deriv f) 0 (-1) 1 0 ρ n` satisfy a
4-phase persistent oscillation (`γ (4k) = 0`, `γ (4k + 1) ∈ (0, 7 / 20]`, `γ (4k + 2) = 1`,
`γ (4k + 3) ∈ [12 / 25, 17 / 25]`), never approach `2 / 5` closer than `1 / 20`, fail to converge
to any limit, and maintain `9 / 10 < |slsDeriv (deriv f) 0 (-1) (γ n)|` for every `n`. -/
theorem sls_strictly_convex_smooth_divergence_counterexample :
    let f := slsCounterexampleObj
    let X : Set ℝ := Icc (0 : ℝ) 1
    ContDiff ℝ ⊤ f ∧
      StrictConvexOn ℝ univ f ∧
      IsCompact X ∧
      Convex ℝ X ∧
      TauCeti.HasLipschitzGrad 100 f (deriv f) ∧
      IsMinOn f X (2 / 5) ∧
      (∀ w ∈ X, ⟪deriv f 0, (1 : ℝ)⟫ ≤ ⟪deriv f 0, w⟫) ∧
      ∀ ρ ∈ Ioc (0 : ℝ) (7 / 20),
        let γ := slsIter (deriv f) 0 (-1) 1 0 ρ
        (∀ k : ℕ, γ (4 * k) = 0 ∧ γ (4 * k + 1) ∈ Ioc (0 : ℝ) (7 / 20) ∧
          γ (4 * k + 2) = 1 ∧ γ (4 * k + 3) ∈ Icc (12 / 25 : ℝ) (17 / 25)) ∧
        (∀ n : ℕ, 1 / 20 ≤ |γ n - 2 / 5|) ∧
        (¬ ∃ L : ℝ, Tendsto γ atTop (𝓝 L)) ∧
        (∀ n : ℕ, 9 / 10 < |slsDeriv (deriv f) 0 (-1) (γ n)|) := by
  intro f X
  have hderiv_eq : deriv f = cePsi := funext fun t ↦ (hasDerivAt_slsCounterexampleObj t).deriv
  have hcontdiff : ContDiff ℝ ⊤ f := by
    have hpoly : ContDiff ℝ ⊤ (fun t : ℝ ↦ 1 + (100 * (t - 2 / 5)) ^ 2) := by fun_prop
    have hsqrt := hpoly.sqrt fun t ↦ (ce_rad_pos t).ne'
    exact contDiff_const.mul hsqrt
  have hstrict : StrictConvexOn ℝ univ f :=
    (by rw [interior_univ, hderiv_eq]; exact cePsi_strictMono.strictMonoOn univ :
      StrictMonoOn (deriv f) (interior univ)).strictConvexOn_of_deriv convex_univ
      hcontdiff.continuous.continuousOn
  have hlip : TauCeti.HasLipschitzGrad 100 f (deriv f) := by
    refine ⟨by norm_num, fun t ↦ ?_, fun x y ↦ ?_⟩
    · have hfd := (hderiv_eq ▸ hasDerivAt_slsCounterexampleObj t).hasFDerivAt
      convert hfd using 1; ext; simp [innerSL_apply_apply, mul_comm]
    · rw [hderiv_eq]
      by_cases hxy : x = y
      · simp [hxy]
      · obtain ⟨ξ, _, hξeq⟩ := Optimization.exists_hasDerivAt_eq_dividedDiff hxy
          (fun t _ ↦ (hasDerivAt_cePsi t).continuousAt.continuousWithinAt)
          (fun t _ ↦ hasDerivAt_cePsi t)
        have hce_le : |cePsi' ξ| ≤ 100 := by
          dsimp only [cePsi']
          have h1 : 1 ≤ 1 + (100 * (ξ - 2 / 5)) ^ 2 := by nlinarith
          have hs1 : 1 ≤ Real.sqrt (1 + (100 * (ξ - 2 / 5)) ^ 2) := by
            simpa using Real.sqrt_le_sqrt h1
          have hden : 1 ≤ (1 + (100 * (ξ - 2 / 5)) ^ 2) *
              Real.sqrt (1 + (100 * (ξ - 2 / 5)) ^ 2) := by nlinarith
          rw [abs_of_pos (by positivity)]
          exact (div_le_iff₀ (by positivity)).2 (by linarith)
        have hmul : cePsi x - cePsi y = cePsi' ξ * (x - y) := by
          rw [hξeq, Optimization.dividedDiff_def, div_mul_cancel₀ _ (sub_ne_zero.2 hxy)]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, hmul, abs_mul]
        exact mul_le_mul_of_nonneg_right hce_le (abs_nonneg _)
  have hmin : IsMinOn f X (2 / 5) := fun t _ ↦ by
    have hsupp := hstrict.convexOn.add_inner_le_of_hasFDerivAt (hlip.hasFDerivAt (2 / 5)) t
    rw [hderiv_eq, show cePsi (2 / 5) = 0 by simp [cePsi], inner_zero_left, add_zero] at hsupp
    exact hsupp
  have hlmo : ∀ w ∈ X, ⟪deriv f 0, (1 : ℝ)⟫ ≤ ⟪deriv f 0, w⟫ := fun w hw ↦ by
    rw [hderiv_eq]; simp only [RCLike.inner_apply, conj_trivial]; nlinarith [cePsi_zero_le, hw.2]
  refine ⟨hcontdiff, hstrict, isCompact_Icc, convex_Icc 0 1, hlip, hmin, hlmo, fun ρ hρ ↦ ?_⟩
  intro γ
  have hsls_eq : slsDeriv (deriv f) 0 (-1) = fun t ↦ -cePsi t := by
    funext t; rw [slsDeriv_def, hderiv_eq, smul_eq_mul]; simp
  have hγ_eq : ∀ n, γ n = Optimization.clampedSecantIter cePsi 0 1 0 ρ n := fun n ↦ by
    have h1 := slsIter_eq_clampedSecantIter_neg (deriv f) 0 (-1) 1 0 ρ n
    have hneg : (fun t ↦ -slsDeriv (deriv f) 0 (-1) t) = cePsi := by
      funext t; rw [hsls_eq]; ring
    simpa [γ, hneg] using h1
  have hcycle : ∀ k : ℕ, γ (4 * k) = 0 ∧ γ (4 * k + 1) ∈ Ioc (0 : ℝ) (7 / 20) ∧
      γ (4 * k + 2) = 1 ∧ γ (4 * k + 3) ∈ Icc (12 / 25 : ℝ) (17 / 25) := fun k ↦ by
    induction k with
    | zero =>
      have h2 : γ 2 = 1 := by
        rw [hγ_eq 2, Optimization.clampedSecantIter_add_two, Optimization.clampedSecantIter_zero,
          Optimization.clampedSecantIter_one]
        exact ce_stepA hρ
      have h3 : γ 3 ∈ Icc (12 / 25 : ℝ) (17 / 25) := by
        rw [hγ_eq 3, Optimization.clampedSecantIter_add_two, Optimization.clampedSecantIter_one,
          ← hγ_eq 2, h2]
        exact ce_stepB hρ
      exact ⟨rfl, hρ, h2, h3⟩
    | succ k ih =>
      obtain ⟨_, _, hk2, hk3⟩ := ih
      have h4 : γ (4 * (k + 1)) = 0 := by
        rw [show 4 * (k + 1) = (4 * k + 2) + 2 by omega, hγ_eq,
          Optimization.clampedSecantIter_add_two, ← hγ_eq (4 * k + 2), ← hγ_eq (4 * k + 3), hk2]
        exact ce_stepC hk3
      have h5 : γ (4 * (k + 1) + 1) ∈ Ioc (0 : ℝ) (7 / 20) := by
        rw [show 4 * (k + 1) + 1 = (4 * k + 3) + 2 by omega, hγ_eq,
          Optimization.clampedSecantIter_add_two, ← hγ_eq (4 * k + 3),
          show 4 * k + 3 + 1 = 4 * (k + 1) by omega, ← hγ_eq (4 * (k + 1)), h4]
        exact ce_stepD hk3
      have h6 : γ (4 * (k + 1) + 2) = 1 := by
        rw [hγ_eq, Optimization.clampedSecantIter_add_two, ← hγ_eq (4 * (k + 1)),
          ← hγ_eq (4 * (k + 1) + 1), h4]
        exact ce_stepA h5
      have h7 : γ (4 * (k + 1) + 3) ∈ Icc (12 / 25 : ℝ) (17 / 25) := by
        rw [show 4 * (k + 1) + 3 = (4 * (k + 1) + 1) + 2 by omega, hγ_eq,
          Optimization.clampedSecantIter_add_two, ← hγ_eq (4 * (k + 1) + 1),
          show 4 * (k + 1) + 1 + 1 = 4 * (k + 1) + 2 by omega, ← hγ_eq (4 * (k + 1) + 2), h6]
        exact ce_stepB h5
      exact ⟨h4, h5, h6, h7⟩
  have hdist : ∀ n : ℕ, 1 / 20 ≤ |γ n - 2 / 5| := fun n ↦ by
    obtain ⟨h0, h1, h2, h3⟩ := hcycle (n / 4)
    have hmod : n = 4 * (n / 4) ∨ n = 4 * (n / 4) + 1 ∨
        n = 4 * (n / 4) + 2 ∨ n = 4 * (n / 4) + 3 := by omega
    rcases hmod with h | h | h | h
    · rw [h, h0]; norm_num
    · rw [h, abs_of_neg (by linarith [h1.2])]; linarith [h1.2]
    · rw [h, h2]; norm_num
    · rw [h, abs_of_pos (by linarith [h3.1])]; linarith [h3.1]
  have hdiv : ¬ ∃ L : ℝ, Tendsto γ atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hL0 : L = 0 := tendsto_nhds_unique
      (hL.comp (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ by omega⟩ :
        Tendsto (fun k : ℕ ↦ 4 * k) atTop atTop))
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦ (hcycle k).1.symm)
    have hL1 : L = 1 := tendsto_nhds_unique
      (hL.comp (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun k hk ↦ by omega⟩ :
        Tendsto (fun k : ℕ ↦ 4 * k + 2) atTop atTop))
      ((tendsto_const_nhds (x := (1 : ℝ))).congr fun k ↦ (hcycle k).2.2.1.symm)
    linarith
  have hphi : ∀ n : ℕ, 9 / 10 < |slsDeriv (deriv f) 0 (-1) (γ n)| := fun n ↦ by
    rw [hsls_eq, abs_neg]
    have hd := hdist n
    rcases le_or_gt (γ n) (2 / 5) with hle | hgt
    · have hle' : γ n ≤ 7 / 20 := by rw [abs_of_nonpos (sub_nonpos.2 hle)] at hd; linarith
      have h98 := cePsi_neg_ge_of_le (c := 98 / 100) (by norm_num) (by nlinarith) hle (by norm_num)
      rw [abs_of_neg (by linarith)]; linarith
    · have hge' : 9 / 20 ≤ γ n := by rw [abs_of_pos (sub_pos.2 hgt)] at hd; linarith
      have h98 := cePsi_ge_of_ge (c := 98 / 100) (by norm_num) (by nlinarith) hgt.le (by norm_num)
      rw [abs_of_pos (by linarith)]; linarith
  exact ⟨hcycle, hdist, hdiv, hphi⟩

/-- **Boundary-optimum non-termination of the unguarded stopping criterion.** For
`f(t) = (t - 2)² / 2` on `[0, 1]` with `x₀ = 0`, `v₀ = 1` (`d₀ = -1`), the unique constrained
minimizer is the boundary point `γ_a = 1` with `slsDeriv = 1 > 0`. For every `ρ ∈ (0, 1)`,
`slsIter` clips to `1` from step `2` onward, keeps `|slsDeriv (deriv f) 0 (-1) (γ n)| ≥ 1` for
all `n` (never triggering `|φ| < ε` for `ε ≤ 1`), and has zero secant denominator for all `n ≥ 2`.
-/
theorem sls_boundary_optimum_nontermination :
    let f : ℝ → ℝ := fun t ↦ (t - 2) ^ 2 / 2
    StrictConvexOn ℝ univ f ∧
      IsMinOn f (Icc (0 : ℝ) 1) 1 ∧
      ∀ ρ ∈ Ioo (0 : ℝ) 1,
        let γ := slsIter (deriv f) 0 (-1) 1 0 ρ
        (∀ n ≥ 2, γ n = 1) ∧
        (∀ n : ℕ, 1 ≤ |slsDeriv (deriv f) 0 (-1) (γ n)|) ∧
        (∀ n ≥ 2, slsDeriv (deriv f) 0 (-1) (γ (n + 1)) -
          slsDeriv (deriv f) 0 (-1) (γ n) = 0) := by
  intro f
  have hderiv : ∀ t : ℝ, HasDerivAt f (t - 2) t := fun t ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ (x - 2) ^ 2) (2 * (t - 2)) t := by
      simpa using ((hasDerivAt_id t).sub_const (2 : ℝ)).fun_pow 2
    simpa [f] using hsq.div_const 2
  have hderiv_eq : deriv f = fun t ↦ t - 2 := funext fun t ↦ (hderiv t).deriv
  have hstrict : StrictConvexOn ℝ univ f :=
    (by rw [interior_univ, hderiv_eq]; exact fun _ _ _ _ hab ↦ by linarith :
      StrictMonoOn (deriv f) (interior univ)).strictConvexOn_of_deriv convex_univ
      (by fun_prop : Continuous f).continuousOn
  have hmin : IsMinOn f (Icc (0 : ℝ) 1) 1 := fun t ht ↦ by
    change (1 - 2 : ℝ) ^ 2 / 2 ≤ (t - 2) ^ 2 / 2; nlinarith [ht.1, ht.2]
  refine ⟨hstrict, hmin, fun ρ hρ ↦ ?_⟩
  intro γ
  have hsls_eq : slsDeriv (deriv f) 0 (-1) = fun t : ℝ ↦ (-1 : ℝ) * t + 2 := by
    funext t; rw [slsDeriv_def, hderiv_eq, smul_eq_mul]; simp; ring
  have hγ2 : γ 2 = 1 := by
    rw [show γ 2 = slsStep (deriv f) 0 (-1) 1 0 ρ from rfl, slsStep_def,
      Optimization.clampedSecantStep_def, hsls_eq,
      Optimization.secantStep_affine (by norm_num) hρ.1.ne']
    norm_num
  have hγ3 : γ 3 = 1 := by
    rw [show γ 3 = slsStep (deriv f) 0 (-1) 1 ρ (γ 2) from rfl, hγ2, slsStep_def,
      Optimization.clampedSecantStep_def, hsls_eq,
      Optimization.secantStep_affine (by norm_num) hρ.2.ne']
    norm_num
  have hge2 : ∀ n ≥ 2, γ n = 1 := fun n hn ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 | 1 => omega
      | 2 => exact hγ2
      | 3 => exact hγ3
      | k + 4 =>
        rw [show γ (k + 4) = slsStep (deriv f) 0 (-1) 1 (γ (k + 2)) (γ (k + 3)) from rfl,
          ih (k + 2) (by omega) (by omega), ih (k + 3) (by omega) (by omega),
          slsStep_def, Optimization.clampedSecantStep_def, Optimization.secantStep_self]
        norm_num
  have hphi : ∀ n : ℕ, 1 ≤ |slsDeriv (deriv f) 0 (-1) (γ n)| := fun n ↦ by
    rw [hsls_eq]
    match n with
    | 0 => change 1 ≤ |(-1 : ℝ) * 0 + 2|; norm_num
    | 1 => change 1 ≤ |(-1 : ℝ) * ρ + 2|; rw [abs_of_pos (by linarith [hρ.2])]; linarith [hρ.2]
    | k + 2 => rw [hge2 (k + 2) (by omega)]; norm_num
  refine ⟨hge2, hphi, fun n hn ↦ ?_⟩
  rw [hge2 (n + 1) (by omega), hge2 n hn, sub_self]

end Counterexamples

/-! ### 3. Repaired SLS call convergence and outer Frank–Wolfe convergence theorems -/

section RepairedConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Repaired global convergence of each SLS call.** Let `γa ∈ (0, γmax]` be a root of
`slsDeriv g x d` on `[0, γa]` whose derivative `φ'` satisfies the one-sided monotonicity condition
`|s - γa| < |t - γa| → |φ' s| < |φ' t|` on `[0, γa]`. Then for every initial perturbation
`ρ ∈ (0, γa)`, clipping never triggers (`slsIter` remains in `[0, γa) ⊆ [0, γmax]` and agrees
with unclipped `Optimization.secantIter`), the iterates are strictly increasing and converge to
`γa`, the directional derivatives tend to `0`, and any positive tolerance `ε > 0` is met in
finitely many steps. -/
theorem thm_sls_call_convergence {g : E → E} {φ' : ℝ → ℝ} {x d : E} {γmax γa ρ : ℝ}
    (hγa : γa ∈ Ioc (0 : ℝ) γmax) (hroot : slsDeriv g x d γa = 0)
    (hderiv : ∀ γ ∈ Icc (0 : ℝ) γa, HasDerivAt (slsDeriv g x d) (φ' γ) γ)
    (hmono : ∀ s ∈ Icc (0 : ℝ) γa, ∀ t ∈ Icc (0 : ℝ) γa, |s - γa| < |t - γa| → |φ' s| < |φ' t|)
    (hρ : ρ ∈ Ioo (0 : ℝ) γa) :
    (∀ n : ℕ, slsIter g x d γmax 0 ρ n ∈ Ico (0 : ℝ) γa) ∧
      (∀ n : ℕ, slsIter g x d γmax 0 ρ n = Optimization.secantIter (slsDeriv g x d) 0 ρ n) ∧
      StrictMono (slsIter g x d γmax 0 ρ) ∧
      Tendsto (slsIter g x d γmax 0 ρ) atTop (𝓝 γa) ∧
      Tendsto (fun n ↦ slsDeriv g x d (slsIter g x d γmax 0 ρ n)) atTop (𝓝 0) ∧
      ∀ ε > 0, ∃ N : ℕ, |slsDeriv g x d (slsIter g x d γmax 0 ρ N)| < ε := by
  obtain ⟨hmem, hcontract, _, _, hφ_zero, htend⟩ :=
    Optimization.secantIter_global_convergence_of_oneSided_abs_deriv_strictMono
      (convex_Icc 0 γa) ⟨hγa.1.le, le_rfl⟩ (Or.inr fun _ ht ↦ ht.2)
      hroot hderiv hmono ⟨le_rfl, hγa.1.le⟩ ⟨hρ.1.le, hρ.2.le⟩ hγa.1.ne hρ.2.ne hρ.1.ne
  have hagree : ∀ n : ℕ, slsIter g x d γmax 0 ρ n =
      Optimization.secantIter (slsDeriv g x d) 0 ρ n :=
    Optimization.clampedSecantIter_eq_secantIter fun n ↦ ⟨(hmem n).1.1, (hmem n).1.2.trans hγa.2⟩
  have hico : ∀ n : ℕ, slsIter g x d γmax 0 ρ n ∈ Ico (0 : ℝ) γa := fun n ↦ by
    rw [hagree n]; exact ⟨(hmem n).1.1, lt_of_le_of_ne (hmem n).1.2 (hmem n).2⟩
  have hstrict : StrictMono (slsIter g x d γmax 0 ρ) := strictMono_nat_of_lt_succ fun n ↦ by
    match n with
    | 0 => simpa using hρ.1
    | k + 1 =>
      have hc := hcontract k
      rw [← hagree k, ← hagree (k + 1), ← hagree (k + 2)] at hc
      have hlt : |slsIter g x d γmax 0 ρ (k + 2) - γa| <
          |slsIter g x d γmax 0 ρ (k + 1) - γa| := lt_of_lt_of_le hc (min_le_left _ _)
      rw [abs_of_neg (sub_neg.2 (hico (k + 2)).2), abs_of_neg (sub_neg.2 (hico (k + 1)).2)] at hlt
      linarith
  have hφ_zero' : Tendsto (fun n ↦ slsDeriv g x d (slsIter g x d γmax 0 ρ n)) atTop (𝓝 0) :=
    hφ_zero.congr fun n ↦ by rw [hagree n]
  exact ⟨hico, hagree, hstrict, htend.congr fun n ↦ (hagree n).symm, hφ_zero', fun ε hε ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hφ_zero') ε hε
    exact ⟨N, by simpa [Real.dist_eq] using hN N le_rfl⟩⟩

/-- Under convexity on `X` and the repaired SLS call hypotheses on `[0, γa] ⊆ [0, 1]`, for every
`ε > 0` there exists an iterate `N` of `slsIter` that satisfies both `|slsDeriv| < ε` and the
`ε`-approximate line-search minimization inequality on `[0, 1]`. -/
theorem exists_slsIter_eps_minimizer {X : Set E} {f : E → ℝ} {g : E → E} {φ' : ℝ → ℝ}
    {x v : E} {γa ρ ε : ℝ} (hf : ConvexOn ℝ X f)
    (hd : ∀ y ∈ X, HasFDerivAt f (innerSL ℝ (g y)) y) (hx : x ∈ X) (hv : v ∈ X)
    (hγa : γa ∈ Ioc (0 : ℝ) 1) (hroot : slsDeriv g x (x - v) γa = 0)
    (hderiv : ∀ γ ∈ Icc (0 : ℝ) γa, HasDerivAt (slsDeriv g x (x - v)) (φ' γ) γ)
    (hmono : ∀ s ∈ Icc (0 : ℝ) γa, ∀ t ∈ Icc (0 : ℝ) γa, |s - γa| < |t - γa| → |φ' s| < |φ' t|)
    (hρ : ρ ∈ Ioo (0 : ℝ) γa) (hε : 0 < ε) :
    ∃ N : ℕ,
      let γN := slsIter g x (x - v) 1 0 ρ N
      γN ∈ Ico (0 : ℝ) γa ∧
        |slsDeriv g x (x - v) γN| < ε ∧
        ∀ γ' ∈ Icc (0 : ℝ) 1,
          Optimization.descentLineObj f x (x - v) γN ≤
            Optimization.descentLineObj f x (x - v) γ' + ε := by
  obtain ⟨hico, _, _, _, _, hterm⟩ := thm_sls_call_convergence hγa hroot hderiv hmono hρ
  obtain ⟨N, hN⟩ := hterm ε hε
  refine ⟨N, hico N, hN, fun γ' hγ' ↦ ?_⟩
  have hle := le_segment_add_of_abs_inner_le_or_boundary hf hd hx hv
    ⟨(hico N).1, (hico N).2.le.trans hγa.2⟩ hε.le (Or.inl hN.le) γ' hγ'
  simpa only [Optimization.descentLineObj_def, sub_smul_sub_eq_convexCombo] using hle

/-- Third-directional-derivative corollary of `thm_sls_call_convergence`: if
`0 < φ'' γ * slsDeriv g x d γ` on `[0, γa)` (equivalently `0 < h''' γ * h' γ` for
`h = Optimization.descentLineObj f x d`), then every SLS call initialized with `ρ ∈ (0, γa)`
converges monotonically to `γa` without triggering clipping. -/
theorem sls_call_convergence_of_third_deriv_mul_pos {g : E → E} {φ' φ'' : ℝ → ℝ} {x d : E}
    {γmax γa ρ : ℝ} (hγa : γa ∈ Ioc (0 : ℝ) γmax) (hroot : slsDeriv g x d γa = 0)
    (hderiv1 : ∀ γ ∈ Icc (0 : ℝ) γa, HasDerivAt (slsDeriv g x d) (φ' γ) γ)
    (hderiv2 : ∀ γ ∈ Icc (0 : ℝ) γa, HasDerivAt φ' (φ'' γ) γ)
    (hpos : ∀ γ ∈ Ico (0 : ℝ) γa, 0 < φ'' γ * slsDeriv g x d γ)
    (hρ : ρ ∈ Ioo (0 : ℝ) γa) :
    (∀ n : ℕ, slsIter g x d γmax 0 ρ n ∈ Ico (0 : ℝ) γa) ∧
      (∀ n : ℕ, slsIter g x d γmax 0 ρ n = Optimization.secantIter (slsDeriv g x d) 0 ρ n) ∧
      StrictMono (slsIter g x d γmax 0 ρ) ∧
      Tendsto (slsIter g x d γmax 0 ρ) atTop (𝓝 γa) ∧
      Tendsto (fun n ↦ slsDeriv g x d (slsIter g x d γmax 0 ρ n)) atTop (𝓝 0) ∧
      ∀ ε > 0, ∃ N : ℕ, |slsDeriv g x d (slsIter g x d γmax 0 ρ N)| < ε :=
  thm_sls_call_convergence hγa hroot hderiv1
    (Optimization.oneSided_abs_deriv_strictMono_of_second_deriv_mul_pos
      (convex_Icc 0 γa) ⟨hγa.1.le, le_rfl⟩ (Or.inr fun _ ht ↦ ht.2) hroot hderiv1 hderiv2
      fun γ hγ hne ↦ hpos γ ⟨hγ.1, lt_of_le_of_ne hγ.2 hne⟩)
    hρ

/-- **Outer Frank–Wolfe convergence with Secant Line Search.** On a convex set `X` of diameter at
most `D` with convex `L`-smooth objective `f`, if at every iteration `t` the SLS stopping rule
returns `γ ∈ [0, 1]` satisfying either `|slsDeriv g (x t) (x t - v t) γ| ≤ δ t` or boundary
optimality (`γ = 1` with `0 ≤ slsDeriv ... 1`, or `γ = 0` with `slsDeriv ... 0 ≤ 0`), then the
Frank–Wolfe iterates achieve the `O(1 / t)` convergence rate with weighted line-search error
accumulation (and uniform `2 L D² / (t + 2) + ε / 2` bound under `δ i ≤ ε / (i + 2)`). -/
theorem thm_fw_with_sls_convergence {X : Set E} {L D : ℝ} {f : E → ℝ} {g : E → E}
    {δ : ℕ → ℝ} {x v : ℕ → E} (hf : ConvexOn ℝ X f)
    (hd : ∀ y ∈ X, HasFDerivAt f (innerSL ℝ (g y)) y) (hL : 0 ≤ L)
    (hdiam : ∀ y ∈ X, ∀ z ∈ X, ‖y - z‖ ≤ D)
    (hsmooth : ∀ y ∈ X, ∀ z ∈ X, f z ≤ f y + ⟪g y, z - y⟫ + L / 2 * ‖z - y‖ ^ 2)
    (hx0 : x 0 ∈ X) (hδ : ∀ t, 0 ≤ δ t)
    (horacle : ∀ t, v t ∈ X ∧ ∀ w ∈ X, ⟪g (x t), v t⟫ ≤ ⟪g (x t), w⟫)
    (hstep : ∀ t, ∃ γ ∈ Icc (0 : ℝ) 1,
      x (t + 1) = x t - γ • (x t - v t) ∧
      (|slsDeriv g (x t) (x t - v t) γ| ≤ δ t ∨
        (γ = 1 ∧ 0 ≤ slsDeriv g (x t) (x t - v t) 1) ∨
        (γ = 0 ∧ slsDeriv g (x t) (x t - v t) 0 ≤ 0))) :
    IsInexactLineSearchFW X f g δ x v ∧
      (∀ xStar ∈ X, ∀ t : ℕ,
        f (x (t + 1)) - f xStar ≤
          2 * L * D ^ 2 / ((t : ℝ) + 2) +
            (1 / (((t : ℝ) + 1) * ((t : ℝ) + 2))) *
              ∑ i ∈ Finset.range (t + 1), (((i : ℝ) + 1) * ((i : ℝ) + 2)) * δ i) ∧
      (∀ ε : ℝ, (∀ i, δ i ≤ ε / ((i : ℝ) + 2)) → ∀ xStar ∈ X, ∀ t : ℕ,
        f (x (t + 1)) - f xStar ≤ 2 * L * D ^ 2 / ((t : ℝ) + 2) + ε / 2) := by
  have hfw : IsInexactLineSearchFW X f g δ x v :=
    isInexactLineSearchFW_of_directional_deriv hf hd hx0 hδ horacle fun t ↦ by
      obtain ⟨γ, hγ, hx, hterm⟩ := hstep t
      refine ⟨γ, hγ, by rw [hx, sub_smul_sub_eq_convexCombo], ?_⟩
      rcases hterm with h1 | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨rfl, by simpa [slsDeriv_def, sub_smul_sub_eq_convexCombo] using h2⟩)
      · exact Or.inr (Or.inr ⟨rfl, by simpa [slsDeriv_def] using h3⟩)
  have hsupp := add_inner_le_of_convexOn_set hf hd
  refine ⟨hfw, fun xStar hxStar t ↦ ?_, fun ε hε xStar hxStar t ↦ ?_⟩
  · simpa only [cumWeight_fwWeight] using
      sub_le_of_fwWeight hf.1 hL hdiam hsupp hsmooth hfw hxStar t
  · exact sub_le_of_adaptive_error hf.1 hL hdiam hsupp hsmooth hfw hε hxStar t

end RepairedConvergence

/-! ### 4. Self-concordant functions and superlinear golden-ratio convergence -/

section SelfConcordantSLS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Self-concordance implies simple roots and local golden-ratio superlinear convergence.**
If `h = Optimization.descentLineObj f x d` is 1D standard self-concordant on an open set
`s ⊇ [0, 1]`, `f` has Fréchet gradient `g` along `s`, `h''' τ ≠ 0` on `[0, 1]`, and
`γa ∈ [0, 1]` is a root of `slsDeriv g x d`, then:
1. `|h''' τ| ≤ 2 (h'' τ) ^ (3 / 2)` and `0 < h'' τ` for all `τ ∈ [0, 1]` (so `γa` is a simple
   root),
2. `h''' γa ≠ 0`,
3. local superlinear convergence of order `Real.goldenRatio` holds for
   `Optimization.secantIter (slsDeriv g x d)` near `γa` with exact asymptotic constant
   `M = h''' γa / (2 * h'' γa)`. -/
theorem rem_self_concordant_simple_root_and_superlinear {f : E → ℝ} {g : E → E} {x d : E}
    {s : Set ℝ} {γa : ℝ}
    (hsc : Conic.IsSelfConcordant1DOn (Optimization.descentLineObj f x d) s)
    (hs : Icc (0 : ℝ) 1 ⊆ s)
    (hgrad : ∀ τ ∈ s, HasFDerivAt f (innerSL ℝ (g (x - τ • d))) (x - τ • d))
    (h3ne : ∀ τ ∈ Icc (0 : ℝ) 1,
      deriv (deriv (deriv (Optimization.descentLineObj f x d))) τ ≠ 0)
    (hγa : γa ∈ Icc (0 : ℝ) 1) (hroot : slsDeriv g x d γa = 0) :
    let h := Optimization.descentLineObj f x d
    (∀ τ ∈ Icc (0 : ℝ) 1,
      |deriv (deriv (deriv h)) τ| ≤ 2 * deriv (deriv h) τ ^ ((3 : ℝ) / 2) ∧
        0 < deriv (deriv h) τ) ∧
      deriv (deriv h) γa ≠ 0 ∧
      deriv (deriv (deriv h)) γa ≠ 0 ∧
      ∃ δ > 0, ∀ γ₀ ∈ Metric.ball γa δ, ∀ γ₁ ∈ Metric.ball γa δ, γ₀ ≠ γ₁ →
        (∀ n, Optimization.secantIter (slsDeriv g x d) γ₀ γ₁ n ∈ Metric.ball γa δ) ∧
        Tendsto (Optimization.secantIter (slsDeriv g x d) γ₀ γ₁) atTop (𝓝 γa) ∧
        ((∀ n, Optimization.secantIter (slsDeriv g x d) γ₀ γ₁ n ≠ γa) →
          Tendsto (fun n ↦ (Optimization.secantIter (slsDeriv g x d) γ₀ γ₁ (n + 2) - γa) /
              ((Optimization.secantIter (slsDeriv g x d) γ₀ γ₁ (n + 1) - γa) *
                (Optimization.secantIter (slsDeriv g x d) γ₀ γ₁ n - γa)))
            atTop (𝓝 (deriv (deriv (deriv h)) γa / (2 * deriv (deriv h) γa))) ∧
          Tendsto (fun n ↦ |Optimization.secantIter (slsDeriv g x d) γ₀ γ₁ (n + 1) - γa| /
              |Optimization.secantIter (slsDeriv g x d) γ₀ γ₁ n - γa| ^ Real.goldenRatio)
            atTop (𝓝 (|deriv (deriv (deriv h)) γa / (2 * deriv (deriv h) γa)| ^
              (Real.goldenRatio - 1)))) := by
  intro h
  have habs_sc := (Conic.isSelfConcordant1DOn_iff_abs_le.1 hsc).2.2
  have hpos_all : ∀ τ ∈ Icc (0 : ℝ) 1,
      |deriv (deriv (deriv h)) τ| ≤ 2 * deriv (deriv h) τ ^ ((3 : ℝ) / 2) ∧
        0 < deriv (deriv h) τ := fun τ hτ ↦ by
    obtain ⟨h2nn, hsq⟩ := hsc.2.2 τ (hs hτ)
    have h2pos : 0 < deriv (deriv h) τ := lt_of_le_of_ne h2nn fun h0 ↦ h3ne τ hτ <| by
      rw [← h0] at hsq
      exact sq_eq_zero_iff.1 (le_antisymm (by simpa using hsq) (sq_nonneg _))
    exact ⟨(habs_sc τ (hs hτ)).2, h2pos⟩
  have h2ne : deriv (deriv h) γa ≠ 0 := (hpos_all γa hγa).2.ne'
  have h3a_ne : deriv (deriv (deriv h)) γa ≠ 0 := h3ne γa hγa
  have hc1 : ContDiffOn ℝ 2 (deriv h) s := hsc.2.1.deriv_of_isOpen hsc.1 (by decide)
  have hc2 : ContDiffOn ℝ 1 (deriv (deriv h)) s := hc1.deriv_of_isOpen hsc.1 (by decide)
  have hd1 : DifferentiableOn ℝ (deriv h) s := hc1.differentiableOn (by decide)
  have hd2 : DifferentiableOn ℝ (deriv (deriv h)) s := hc2.differentiableOn (by decide)
  have hφ_eq : ∀ τ ∈ s, slsDeriv g x d τ = -deriv h τ := fun τ hτ ↦ by
    rw [(hasDerivAt_descentLineObj_eq_neg_slsDeriv (hgrad τ hτ)).deriv, neg_neg]
  have hderiv_φ : ∀ᶠ τ in 𝓝 γa, HasDerivAt (slsDeriv g x d) (-deriv (deriv h) τ) τ := by
    filter_upwards [hsc.1.mem_nhds (hs hγa)] with τ hτ
    have hdh := (hd1.differentiableAt (hsc.1.mem_nhds hτ)).hasDerivAt.neg
    have heq : (fun u ↦ -deriv h u) =ᶠ[𝓝 τ] slsDeriv g x d :=
      Filter.eventually_of_mem (hsc.1.mem_nhds hτ) fun u hu ↦ (hφ_eq u hu).symm
    exact hdh.congr_of_eventuallyEq heq.symm
  have hderiv_φ' : HasDerivAt (fun τ ↦ -deriv (deriv h) τ) (-deriv (deriv (deriv h)) γa) γa :=
    (hd2.differentiableAt (hsc.1.mem_nhds (hs hγa))).hasDerivAt.neg
  have hM_eq : -deriv (deriv (deriv h)) γa / (2 * -deriv (deriv h) γa) =
      deriv (deriv (deriv h)) γa / (2 * deriv (deriv h) γa) := by field_simp [h2ne]
  obtain ⟨δ, hδ, hball⟩ := Optimization.exists_ball_secantIter_tendsto_and_goldenRatio
    (φ := slsDeriv g x d) (φ' := fun τ ↦ -deriv (deriv h) τ)
    (a := γa) (M₂ := -deriv (deriv (deriv h)) γa)
    hroot (neg_ne_zero.2 h2ne) hderiv_φ hderiv_φ'
  refine ⟨hpos_all, h2ne, h3a_ne, δ, hδ, fun γ₀ hγ₀ γ₁ hγ₁ hne ↦ ?_⟩
  obtain ⟨hmem, htend, hsup⟩ := hball γ₀ hγ₀ γ₁ hγ₁ hne
  refine ⟨hmem, htend, fun havoid ↦ ?_⟩
  obtain ⟨hq, hgr⟩ := hsup havoid
  rw [hM_eq] at hq hgr
  exact ⟨hq, hgr (neg_ne_zero.2 h3a_ne)⟩

end SelfConcordantSLS

/-! ### 5. Convex quadratics and one-step exactness of Secant Line Search -/

section ConvexQuadratics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex quadratic objective `(1 / 2) ⟪A x, x⟫ + ⟪b, x⟫ + c` on a real inner product space `E`.
-/
def quadObj (A : E →L[ℝ] E) (b : E) (c : ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪A x, x⟫ + ⟪b, x⟫ + c

/-- Definitional unfolding of `quadObj`. -/
theorem quadObj_def (A : E →L[ℝ] E) (b : E) (c : ℝ) (x : E) :
    quadObj A b c x = (1 / 2 : ℝ) * ⟪A x, x⟫ + ⟪b, x⟫ + c := rfl

/-- Gradient map `x ↦ A x + b` of `quadObj A b c` for symmetric `A`. -/
def quadGrad (A : E →L[ℝ] E) (b : E) (x : E) : E := A x + b

/-- Definitional unfolding of `quadGrad`. -/
theorem quadGrad_def (A : E →L[ℝ] E) (b : E) (x : E) : quadGrad A b x = A x + b := rfl

/-- Fréchet derivative of `quadObj A b c` for symmetric `A : E →L[ℝ] E` is
`innerSL ℝ (quadGrad A b x)`. -/
theorem hasFDerivAt_quadObj {A : E →L[ℝ] E} (hsym : ∀ u v : E, ⟪A u, v⟫ = ⟪u, A v⟫)
    (b : E) (c : ℝ) (x : E) :
    HasFDerivAt (quadObj A b c) (innerSL ℝ (quadGrad A b x)) x := by
  have h1 := (A.hasFDerivAt (x := x)).inner ℝ (hasFDerivAt_id x)
  have h2 := ((h1.const_mul (1 / 2 : ℝ)).fun_add (innerSL ℝ b).hasFDerivAt).add_const c
  have hder : (1 / 2 : ℝ) • ((fderivInnerCLM ℝ (A x, x)).comp (A.prod (ContinuousLinearMap.id ℝ E)))
      + innerSL ℝ b = innerSL ℝ (quadGrad A b x) := by
    ext v
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      fderivInnerCLM_apply, innerSL_apply_apply, quadGrad_def, smul_eq_mul, inner_add_left]
    rw [hsym v x, real_inner_comm v (A x)]
    ring
  rw [← hder]
  exact h2

/-- Every symmetric positive-semidefinite quadratic `quadObj A b c` is convex on `Set.univ`. -/
theorem convexOn_quadObj {A : E →L[ℝ] E} (hsym : ∀ u v : E, ⟪A u, v⟫ = ⟪u, A v⟫)
    (hpsd : ∀ u : E, 0 ≤ ⟪A u, u⟫) (b : E) (c : ℝ) :
    ConvexOn ℝ univ (quadObj A b c) := by
  refine ⟨convex_univ, fun x _ y _ a s ha hs hab ↦ ?_⟩
  have hdiff : a * quadObj A b c x + s * quadObj A b c y - quadObj A b c (a • x + s • y) =
      (1 / 2 : ℝ) * a * s * ⟪A (x - y), x - y⟫ := by
    simp only [quadObj_def, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [show ⟪A y, x⟫ = ⟪A x, y⟫ by rw [hsym y x, real_inner_comm], show a = 1 - s by linarith]
    ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * a * s * ⟪A (x - y), x - y⟫ :=
    mul_nonneg (by positivity) (hpsd (x - y))
  simp only [smul_eq_mul]; linarith

/-- Symmetric PSD operator bound `∀ u, ⟪A u, u⟫ ≤ L * ‖u‖²` (`0 ≤ L`) implies global
`L`-smoothness (`TauCeti.HasLipschitzGrad L (quadObj A b c) (quadGrad A b)`) on any real inner
product space `E`. -/
theorem hasLipschitzGrad_quadObj {A : E →L[ℝ] E} {L : ℝ}
    (hsym : ∀ u v : E, ⟪A u, v⟫ = ⟪u, A v⟫) (hpsd : ∀ u : E, 0 ≤ ⟪A u, u⟫)
    (hL : 0 ≤ L) (hbound : ∀ u : E, ⟪A u, u⟫ ≤ L * ‖u‖ ^ 2) (b : E) (c : ℝ) :
    TauCeti.HasLipschitzGrad L (quadObj A b c) (quadGrad A b) := by
  refine ⟨hL, hasFDerivAt_quadObj hsym b c, fun x y ↦ ?_⟩
  rw [show quadGrad A b x - quadGrad A b y = A (x - y) by simp [quadGrad_def, map_sub]]
  set u := x - y
  by_cases hAu : ‖A u‖ = 0
  · rw [hAu]; positivity
  · have hAu_pos : 0 < ‖A u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hAu)
    have hcs : ⟪A u, A u⟫ ^ 2 ≤ ⟪A u, u⟫ * ⟪A (A u), A u⟫ := by
      have hquad : ∀ t : ℝ, 0 ≤ ⟪A u, u⟫ + 2 * t * ⟪A u, A u⟫ + t ^ 2 * ⟪A (A u), A u⟫ :=
        fun t ↦ by
          have h := hpsd (u + t • A u)
          simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
            real_inner_smul_right] at h
          rw [show ⟪A (A u), u⟫ = ⟪A u, A u⟫ by rw [hsym (A u) u, real_inner_comm]] at h
          linarith
      by_cases h2 : ⟪A (A u), A u⟫ = 0
      · have hzero : ⟪A u, A u⟫ = 0 := by
          by_contra hne
          have hlin := hquad (-(⟪A u, u⟫ + 1) / (2 * ⟪A u, A u⟫))
          rw [h2, mul_zero, add_zero,
            show 2 * (-(⟪A u, u⟫ + 1) / (2 * ⟪A u, A u⟫)) * ⟪A u, A u⟫ = -(⟪A u, u⟫ + 1) by
              field_simp [hne]] at hlin
          linarith
        rw [hzero, zero_pow two_ne_zero, h2, mul_zero]
      · have h2pos : 0 < ⟪A (A u), A u⟫ := lt_of_le_of_ne (hpsd (A u)) (Ne.symm h2)
        have hmul := mul_nonneg (hquad (-⟪A u, A u⟫ / ⟪A (A u), A u⟫)) h2pos.le
        have hid : (⟪A u, u⟫ + 2 * (-⟪A u, A u⟫ / ⟪A (A u), A u⟫) * ⟪A u, A u⟫ +
            (-⟪A u, A u⟫ / ⟪A (A u), A u⟫) ^ 2 * ⟪A (A u), A u⟫) * ⟪A (A u), A u⟫ =
            ⟪A u, u⟫ * ⟪A (A u), A u⟫ - ⟪A u, A u⟫ ^ 2 := by field_simp [h2pos.ne']; ring
        linarith
    have hnorm4 : ‖A u‖ ^ 4 ≤ (L * ‖u‖ ^ 2) * (L * ‖A u‖ ^ 2) := by
      rw [real_inner_self_eq_norm_sq (A u), show (‖A u‖ ^ 2) ^ 2 = ‖A u‖ ^ 4 by ring] at hcs
      exact hcs.trans (mul_le_mul (hbound u) (hbound (A u)) (hpsd (A u)) (by positivity))
    have hsq : ‖A u‖ ^ 2 ≤ (L * ‖u‖) ^ 2 := by nlinarith [sq_pos_of_pos hAu_pos]
    nlinarith [mul_nonneg hL (norm_nonneg u)]

/-- For a quadratic objective, `slsDeriv (quadGrad A b) x d` is the affine-linear function
`γ ↦ ⟪A x + b, d⟫ - γ * ⟪A d, d⟫`. -/
theorem slsDeriv_quadObj (A : E →L[ℝ] E) (b x d : E) (γ : ℝ) :
    slsDeriv (quadGrad A b) x d γ = ⟪A x + b, d⟫ - γ * ⟪A d, d⟫ := by
  simp only [slsDeriv_def, quadGrad_def, map_sub, map_smul, inner_sub_left, inner_add_left,
    real_inner_smul_left]
  ring

/-- Along any line `x - γ • d`, a symmetric quadratic objective expands exactly as
`quadObj A b c x - γ * ⟪A x + b, d⟫ + (1 / 2) * γ² * ⟪A d, d⟫`. -/
theorem descentLineObj_quadObj {A : E →L[ℝ] E} (hsym : ∀ u v : E, ⟪A u, v⟫ = ⟪u, A v⟫)
    (b : E) (c : ℝ) (x d : E) (γ : ℝ) :
    Optimization.descentLineObj (quadObj A b c) x d γ =
      quadObj A b c x - γ * ⟪A x + b, d⟫ + (1 / 2 : ℝ) * γ ^ 2 * ⟪A d, d⟫ := by
  simp only [Optimization.descentLineObj_def, quadObj_def, map_sub, map_smul, inner_sub_left,
    inner_sub_right, inner_add_left, real_inner_smul_left, real_inner_smul_right]
  rw [hsym d x, real_inner_comm d (A x)]
  ring

/-- **One-step exactness of Secant Line Search for convex quadratics.** For symmetric
`A : E →L[ℝ] E` and any direction `d` with `0 < ⟪A d, d⟫` and distinct initial guesses `γ₀ ≠ γ₁`:
1. One unclipped secant step finds the exact global line minimizer `⟪A x + b, d⟫ / ⟪A d, d⟫`.
2. One clipped SLS step on `[0, 1]` equals `max 0 (min (⟪A x + b, d⟫ / ⟪A d, d⟫) 1)` and
   minimizes `Optimization.descentLineObj (quadObj A b c) x d` over all `γ ∈ [0, 1]`.
3. Under `∀ u, 0 ≤ ⟪A u, u⟫` and `∀ u, ⟪A u, u⟫ ≤ L * ‖u‖²` (`0 < L`), `quadObj A b c` is
   `L`-smooth, the one-step SLS step achieves objective value at most the short step
   `shortStep (quadGrad A b) L x d`, and equals the short step evaluated with the local directional
   curvature `⟪A d, d⟫ / ‖d‖² ≤ L`. -/
theorem rem_sls_quadratic_one_step {A : E →L[ℝ] E} (hsym : ∀ u v : E, ⟪A u, v⟫ = ⟪u, A v⟫)
    (b : E) (c : ℝ) {x d : E} {γ₀ γ₁ : ℝ} (hcurv : 0 < ⟪A d, d⟫) (hγ : γ₀ ≠ γ₁) :
    let γu := Optimization.secantStep (slsDeriv (quadGrad A b) x d) γ₀ γ₁
    let γc := slsStep (quadGrad A b) x d 1 γ₀ γ₁
    γu = ⟪A x + b, d⟫ / ⟪A d, d⟫ ∧
      Optimization.IsExactLineSearchStep (Optimization.descentLineObj (quadObj A b c) x d) γu ∧
      γc = max 0 (min (⟪A x + b, d⟫ / ⟪A d, d⟫) 1) ∧
      IsMinOn (Optimization.descentLineObj (quadObj A b c) x d) (Icc (0 : ℝ) 1) γc ∧
      ∀ {L : ℝ}, 0 < L → (∀ u : E, 0 ≤ ⟪A u, u⟫) → (∀ u : E, ⟪A u, u⟫ ≤ L * ‖u‖ ^ 2) →
        TauCeti.HasLipschitzGrad L (quadObj A b c) (quadGrad A b) ∧
          Optimization.descentLineObj (quadObj A b c) x d γc ≤
            Optimization.descentLineObj (quadObj A b c) x d (shortStep (quadGrad A b) L x d) ∧
          ⟪A d, d⟫ / ‖d‖ ^ 2 ≤ L ∧
          γc = shortStep (quadGrad A b) (⟪A d, d⟫ / ‖d‖ ^ 2) x d := by
  intro γu γc
  have haff : slsDeriv (quadGrad A b) x d = fun γ ↦ (-⟪A d, d⟫) * γ + ⟪A x + b, d⟫ := by
    funext γ; rw [slsDeriv_quadObj]; ring
  have hγu : γu = ⟪A x + b, d⟫ / ⟪A d, d⟫ := by
    dsimp only [γu]
    rw [haff, Optimization.secantStep_affine (neg_ne_zero.2 hcurv.ne') hγ.symm, neg_div_neg_eq]
  have hγc : γc = max 0 (min (⟪A x + b, d⟫ / ⟪A d, d⟫) 1) := by
    change max 0 (min γu 1) = _; rw [hγu]
  set s := ⟪A x + b, d⟫ / ⟪A d, d⟫
  have hident : ∀ t : ℝ,
      Optimization.descentLineObj (quadObj A b c) x d t =
        quadObj A b c x - (1 / 2 : ℝ) * ⟪A d, d⟫ * s ^ 2 +
          (1 / 2 : ℝ) * ⟪A d, d⟫ * (t - s) ^ 2 := fun t ↦ by
    rw [descentLineObj_quadObj hsym]; dsimp only [s]; field_simp [hcurv.ne']; ring
  have hexact :
      Optimization.IsExactLineSearchStep (Optimization.descentLineObj (quadObj A b c) x d) γu := by
    rw [Optimization.isExactLineSearchStep_iff]; intro γ
    rw [hident γu, hident γ, hγu]
    nlinarith [sq_nonneg (γ - s)]
  have hmin_icc :
      IsMinOn (Optimization.descentLineObj (quadObj A b c) x d) (Icc (0 : ℝ) 1) γc :=
    fun γ hγIcc ↦ by
      change Optimization.descentLineObj (quadObj A b c) x d γc ≤
        Optimization.descentLineObj (quadObj A b c) x d γ
      rw [hident γc, hident γ]
      have hsq_le : (γc - s) ^ 2 ≤ (γ - s) ^ 2 := by
        rw [hγc]
        rcases le_total s 0 with hs0 | hs0
        · rw [min_eq_left (hs0.trans zero_le_one), max_eq_left hs0]; nlinarith [hγIcc.1]
        · rcases le_total s 1 with hs1 | hs1
          · rw [min_eq_left hs1, max_eq_right hs0, sub_self, zero_pow two_ne_zero]
            exact sq_nonneg _
          · rw [min_eq_right hs1, max_eq_right zero_le_one]; nlinarith [hγIcc.2]
      nlinarith
  refine ⟨hγu, hexact, hγc, hmin_icc, fun {L} hL hpsd hbound ↦ ?_⟩
  have hd_ne : d ≠ 0 := by rintro rfl; simp at hcurv
  have hd2_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hd_ne)
  exact ⟨hasLipschitzGrad_quadObj hsym hpsd hL.le hbound b c,
    descentLineObj_lineMin_le_shortStep hmin_icc, (div_le_iff₀ hd2_pos).2 (hbound d),
    by rw [hγc, shortStep_def, quadGrad_def, div_mul_cancel₀ _ hd2_pos.ne']⟩

end ConvexQuadratics

/-! ### 6. Positive intended-domain non-vacuity witness -/

section PositiveWitness

/-- Self-concordant intended-domain witness objective `f(t) = -log(1 + t) + (2 / 3) t` on
`t > -1`, with unique minimizer `t = 1 / 2 ∈ (0, 1)`. -/
def slsLogBarrierWitnessObj (t : ℝ) : ℝ := -Real.log (1 + t) + (2 / 3 : ℝ) * t

/-- Definitional unfolding of `slsLogBarrierWitnessObj`. -/
theorem slsLogBarrierWitnessObj_def (t : ℝ) :
    slsLogBarrierWitnessObj t = -Real.log (1 + t) + (2 / 3 : ℝ) * t := rfl

private lemma hasDerivAt_witness1 {t : ℝ} (ht : -1 < t) :
    HasDerivAt slsLogBarrierWitnessObj (-(1 + t)⁻¹ + 2 / 3) t := by
  have h1t : 1 + t ≠ 0 := by linarith
  have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + t)) t := by
    simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log h1t
  have hlin : HasDerivAt (fun u : ℝ ↦ (2 / 3 : ℝ) * u) (2 / 3) t := by
    simpa using (hasDerivAt_id t).const_mul (2 / 3 : ℝ)
  have hsum := hlog.fun_neg.fun_add hlin
  rw [show -(1 / (1 + t)) + 2 / 3 = -(1 + t)⁻¹ + 2 / 3 by simp [one_div]] at hsum
  exact hsum

private lemma hasDerivAt_witness2 {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun u : ℝ ↦ -(1 + u)⁻¹ + 2 / 3) ((1 + t) ^ 2)⁻¹ t := by
  have h1t : 1 + t ≠ 0 := by linarith
  have hinv : HasDerivAt (fun u : ℝ ↦ (1 + u)⁻¹) (-1 / (1 + t) ^ 2) t := by
    have h := ((hasDerivAt_id t).const_add (1 : ℝ)).inv h1t
    exact h
  have hneg := hinv.fun_neg.add_const (2 / 3 : ℝ)
  rw [show -(-1 / (1 + t) ^ 2) = ((1 + t) ^ 2)⁻¹ by field_simp [h1t]] at hneg
  exact hneg

private lemma hasDerivAt_witness3 {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun u : ℝ ↦ ((1 + u) ^ 2)⁻¹) (-2 / (1 + t) ^ 3) t := by
  have h1t : 1 + t ≠ 0 := by linarith
  have hsq : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ 2) (2 * (1 + t)) t := by
    simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).fun_pow 2
  convert hsq.inv (pow_ne_zero 2 h1t) using 1; field_simp [h1t]

/-- **Simultaneous global and golden-ratio superlinear SLS witness.** For
`f(t) = -log(1 + t) + (2 / 3) t` on `[0, 1]` with `x₀ = 0`, `v₀ = 1` (`d₀ = -1`), and interior
minimizer `γa = 1 / 2 ∈ (0, 1)`:
1. `f` is standard 1D self-concordant on `Ioi (-1) ⊇ [0, 1]` with `f''' ≠ 0` on `[0, 1]`,
2. the third-derivative condition `0 < φ'' * φ` holds on `[0, 1 / 2)`,
3. for every initial perturbation `ρ ∈ (0, 1 / 2)`, `slsIter (deriv f) 0 (-1) 1 0 ρ` never clips,
   strictly increases to `1 / 2`, and achieves asymptotic superlinear convergence of order
   `Real.goldenRatio` with exact constant `M = -(2 / 3)`. -/
theorem sls_log_barrier_global_and_superlinear_witness :
    let f := slsLogBarrierWitnessObj
    Conic.IsSelfConcordant1DOn (Optimization.descentLineObj f 0 (-1)) (Ioi (-1 : ℝ)) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        deriv (deriv (deriv (Optimization.descentLineObj f 0 (-1)))) τ ≠ 0) ∧
      slsDeriv (deriv f) 0 (-1) (1 / 2) = 0 ∧
      deriv (deriv (deriv (Optimization.descentLineObj f 0 (-1)))) (1 / 2) /
          (2 * deriv (deriv (Optimization.descentLineObj f 0 (-1))) (1 / 2)) = -(2 / 3) ∧
      ∀ ρ ∈ Ioo (0 : ℝ) (1 / 2),
        let γ := slsIter (deriv f) 0 (-1) 1 0 ρ
        (∀ n : ℕ, γ n ∈ Ico (0 : ℝ) (1 / 2)) ∧
        StrictMono γ ∧
        Tendsto γ atTop (𝓝 (1 / 2)) ∧
        Tendsto (fun n ↦ (γ (n + 2) - 1 / 2) / ((γ (n + 1) - 1 / 2) * (γ n - 1 / 2)))
          atTop (𝓝 (-(2 / 3))) ∧
        Tendsto (fun n ↦ |γ (n + 1) - 1 / 2| / |γ n - 1 / 2| ^ Real.goldenRatio)
          atTop (𝓝 ((2 / 3 : ℝ) ^ (Real.goldenRatio - 1))) := by
  intro f
  have hline : Optimization.descentLineObj f 0 (-1) = f := by
    funext t; simp [Optimization.descentLineObj_def]
  have hd1_eq : ∀ t ∈ Ioi (-1 : ℝ), deriv f t = -(1 + t)⁻¹ + 2 / 3 :=
    fun t ht ↦ (hasDerivAt_witness1 ht).deriv
  have hd2_eq : ∀ t ∈ Ioi (-1 : ℝ), deriv (deriv f) t = ((1 + t) ^ 2)⁻¹ := fun t ht ↦ by
    have hev : deriv f =ᶠ[𝓝 t] fun u : ℝ ↦ -(1 + u)⁻¹ + 2 / 3 :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun u hu ↦ hd1_eq u hu
    rw [hev.deriv_eq]; exact (hasDerivAt_witness2 ht).deriv
  have hd3_eq : ∀ t ∈ Ioi (-1 : ℝ), deriv (deriv (deriv f)) t = -2 / (1 + t) ^ 3 := fun t ht ↦ by
    have hev : deriv (deriv f) =ᶠ[𝓝 t] fun u : ℝ ↦ ((1 + u) ^ 2)⁻¹ :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun u hu ↦ hd2_eq u hu
    rw [hev.deriv_eq]; exact (hasDerivAt_witness3 ht).deriv
  have hcontdiff : ContDiffOn ℝ 3 f (Ioi (-1 : ℝ)) := by
    have h1 : ContDiffOn ℝ 3 (fun t : ℝ ↦ 1 + t) (Ioi (-1 : ℝ)) := by fun_prop
    have hlog : ContDiffOn ℝ 3 (fun t : ℝ ↦ -Real.log (1 + t)) (Ioi (-1 : ℝ)) :=
      (h1.log fun t ht ↦ by linarith [mem_Ioi.1 ht]).neg
    have hlin : ContDiffOn ℝ 3 (fun t : ℝ ↦ (2 / 3 : ℝ) * t) (Ioi (-1 : ℝ)) := by fun_prop
    exact hlog.add hlin
  have hsc : Conic.IsSelfConcordant1DOn f (Ioi (-1 : ℝ)) := by
    refine ⟨isOpen_Ioi, hcontdiff, fun t ht ↦ ?_⟩
    rw [hd2_eq t ht, hd3_eq t ht]
    have h1t : 0 < 1 + t := by linarith [mem_Ioi.1 ht]
    refine ⟨by positivity, ?_⟩
    rw [show (-2 / (1 + t) ^ 3) ^ 2 = 4 * (((1 + t) ^ 2)⁻¹) ^ 3 by field_simp [h1t.ne']; ring]
  have h3ne : ∀ τ ∈ Icc (0 : ℝ) 1, deriv (deriv (deriv f)) τ ≠ 0 := fun τ hτ ↦ by
    rw [hd3_eq τ (mem_Ioi.2 (by linarith [hτ.1]))]
    have h1t : 0 < 1 + τ := by linarith [hτ.1]
    exact div_ne_zero (by norm_num) (pow_ne_zero 3 h1t.ne')
  have hsls_eq : ∀ t ∈ Ioi (-1 : ℝ), slsDeriv (deriv f) 0 (-1) t = (1 + t)⁻¹ - 2 / 3 :=
    fun t ht ↦ by
      rw [slsDeriv_def, smul_eq_mul, show (0 : ℝ) - t * (-1) = t by ring]
      simp only [RCLike.inner_apply, conj_trivial]; rw [hd1_eq t ht]; ring
  have hroot : slsDeriv (deriv f) 0 (-1) (1 / 2) = 0 := by
    rw [hsls_eq (1 / 2) (by norm_num)]; norm_num
  have hM : deriv (deriv (deriv f)) (1 / 2) / (2 * deriv (deriv f) (1 / 2)) = -(2 / 3) := by
    rw [hd3_eq (1 / 2) (by norm_num), hd2_eq (1 / 2) (by norm_num)]; norm_num
  have hφ_deriv1 : ∀ t ∈ Ioi (-1 : ℝ),
      HasDerivAt (slsDeriv (deriv f) 0 (-1)) (-((1 + t) ^ 2)⁻¹) t := fun t ht ↦ by
    have hev : (fun u : ℝ ↦ -(-(1 + u)⁻¹ + 2 / 3)) =ᶠ[𝓝 t] slsDeriv (deriv f) 0 (-1) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun u hu ↦ by rw [hsls_eq u hu]; ring
    exact (hasDerivAt_witness2 ht).fun_neg.congr_of_eventuallyEq hev.symm
  have hφ_deriv2 : ∀ t ∈ Ioi (-1 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -((1 + u) ^ 2)⁻¹) (2 / (1 + t) ^ 3) t := fun t ht ↦ by
    simpa [neg_div] using (hasDerivAt_witness3 ht).fun_neg
  rw [hline]
  refine ⟨hsc, h3ne, hroot, hM, fun ρ hρ ↦ ?_⟩
  intro γ
  have hcall := sls_call_convergence_of_third_deriv_mul_pos
    (g := deriv f) (x := (0 : ℝ)) (d := (-1 : ℝ)) (γmax := 1) (γa := 1 / 2) (ρ := ρ)
    (φ' := fun u ↦ -((1 + u) ^ 2)⁻¹) (φ'' := fun u ↦ 2 / (1 + u) ^ 3)
    ⟨by norm_num, by norm_num⟩ hroot
    (fun t ht ↦ hφ_deriv1 t (mem_Ioi.2 (by linarith [ht.1])))
    (fun t ht ↦ hφ_deriv2 t (mem_Ioi.2 (by linarith [ht.1])))
    (fun t ht ↦ by
      have h1t : 0 < 1 + t := by linarith [ht.1]
      rw [hsls_eq t (mem_Ioi.2 (by linarith [ht.1]))]
      have hpos2 : 0 < (1 + t)⁻¹ - 2 / 3 := by
        rw [sub_pos, lt_inv_comm₀ (by norm_num) h1t]; linarith [ht.2]
      exact mul_pos (by positivity) hpos2)
    hρ
  obtain ⟨hico, hagree, hstrict, htend, _, _⟩ := hcall
  have hgold := Optimization.tendsto_secantIter_goldenRatio_of_tendsto
    (φ := slsDeriv (deriv f) 0 (-1)) (φ' := fun u ↦ -((1 + u) ^ 2)⁻¹)
    (a := 1 / 2) (M₂ := 2 / (1 + (1 / 2 : ℝ)) ^ 3) (x₀ := 0) (x₁ := ρ)
    hroot (by norm_num)
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 1 / 2)) hφ_deriv1)
    (hφ_deriv2 (1 / 2) (by norm_num))
    (htend.congr hagree)
    (fun n ↦ by rw [← hagree n]; exact (hico n).2.ne)
    (fun n ↦ by rw [← hagree (n + 1), ← hagree n]; exact (hstrict (Nat.lt_succ_self n)).ne')
  have hM_val : 2 / (1 + (1 / 2 : ℝ)) ^ 3 / (2 * -((1 + (1 / 2 : ℝ)) ^ 2)⁻¹) = -(2 / 3) := by
    norm_num
  have hq : Tendsto (fun n ↦ (γ (n + 2) - 1 / 2) / ((γ (n + 1) - 1 / 2) * (γ n - 1 / 2)))
      atTop (𝓝 (-(2 / 3))) := by
    rw [hM_val] at hgold
    exact hgold.1.congr fun n ↦ by simp only [γ, hagree]
  have hgr : Tendsto (fun n ↦ |γ (n + 1) - 1 / 2| / |γ n - 1 / 2| ^ Real.goldenRatio)
      atTop (𝓝 ((2 / 3 : ℝ) ^ (Real.goldenRatio - 1))) := by
    have h2 := hgold.2 (by norm_num)
    rw [hM_val, show |-(2 / 3 : ℝ)| = 2 / 3 by norm_num] at h2
    exact h2.congr fun n ↦ by simp only [γ, hagree]
  exact ⟨hico, hstrict, htend, hq, hgr⟩

end PositiveWitness

end Papers.«arxiv_2501_18775»

end
