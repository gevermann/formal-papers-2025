module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushen Huang, Yifan Sun, "Proximal Flow
   Inspired Multi-Step Methods", arXiv:2501.08146v1, https://arxiv.org/abs/2501.08146v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GradientFlow.EVIFunctional.Basic
public import PaperLib.Analysis.GradientFlow.EVIGeneration.Semigroup
public import PaperLib.Analysis.GradientFlow.HilbertSubdifferential
public import PaperLib.Analysis.ODE.FilippovSignum
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2501_08146.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.Gronwall

/-!
# Proximal Flow Dynamical System, Well-Posedness, and Benchmark Flows

Formalization of Section 2 (`dynsystem.tex`) of Yushen Huang and Yifan Sun, *Proximal Flow Inspired
Multi-Step Methods* (`arXiv:2501.08146v1`), in Lean under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence (`dynsystem.tex`)
- Sec. 2.1 (lines 8--38): `IsSmooth`, `IsLSmooth`, `IsMuConvexAt`, `IsMuConvex`,
  `IsMuConvex.convexOn`, `isMuConvex_iff_isWeaklyConvex`, `IsLSmooth.isMuConvex_neg`,
  `quarticNonconvexFun`.
- Sec. 2.2 (lines 42--85): `proxOp`, `clarkeMinGrad`, `proxFlowRHS`,
  `tendsto_proxOp_sub_div_proxFlowRHS`, `proposition2_1_proxflow_well_defined`.
- Sec. 2.2--2.3 & 2.5 smooth+nonsmooth (lines 200--213, 443--458): `proxGradStep`,
  `tendsto_proxGradStep_proxFlowRHS`, `hasGradientAt_moreauEnvelope_of_composite`,
  `tendsto_neg_gradient_moreauEnvelope_proxFlowRHS`.
- Sec. 2.4 (lines 241--424): `lemma2_2_proxFlowRHS_exists_mem_neg_clarkeGradSet`,
  `lemma2_3_clarkeGradSet_properties`, `proxFlowTraj`, `IsProxFlowRightSol`, `IsProxFlowAESol`,
  `proximalFlow_existsUnique`, `theorem2_5_stationary`, `proximalFlow_stationary_iff`.
- Sec. 2.5 (lines 428--486, plus Sec. 4.2 `quadratic.tex:52--57` and Sec. 6.1
  `numerical.tex:28--33`): `example1_smooth`, `example2_quadratic`, `example3_l1`,
  `example3_l1_trajectory`, `example4_lasso` (LSP lines 490--522 in `ProximalFlow.LspExample`).

## Formalization Notes
1. **Moreau envelope range (`dynsystem.tex`, line 208)**: claims `\nabla F_\beta(x) = \beta^{-1}(x -
   \mathrm{prox}_{\beta F}(x))` for `0 < \beta < L / 2` (typo for `0 < \beta < 1 / L`). For `L = 4`,
   `F(x) = 2 \sin^2(x_0)`, `\beta = 1`, `F_\beta` is non-differentiable at `\pi / 2`
   (`moreauEnvelope_half_L_counterexample`); repaired for `L * \beta < 1`
   (`hasGradientAt_moreauEnvelope_of_composite`).
2. **Lemma 2.3 (`dynsystem.tex`, line 338)**: `\partial F(u) \subseteq \partial F(x)` on
   `\|u - x\| \le \varepsilon` fails for `F(x) = \frac{1}{2}\|x\|_2^2` (`n \ge 1`,
   `lemma2_3_strict_inclusion_counterexample`); repaired via `\delta`-thickening upper
   hemicontinuity (`lemma2_3_clarkeGradSet_properties`).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open NonsmoothOptimization (clarkeGradSet)
open scoped ENNReal NNReal RealInnerProductSpace Interval Gradient Pointwise

namespace Papers.arxiv_2501_08146

private abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

private lemma hasStrictFDerivAt_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (x : E) : HasStrictFDerivAt
      (fun w : E ↦ (c / 2) * ‖w‖ ^ 2) (InnerProductSpace.toDual ℝ E (c • x)) x := by
  convert (hasStrictFDerivAt_norm_sq x).const_mul (c / 2) using 1
  ext u; simp [InnerProductSpace.toDual_apply_apply]; ring

private lemma hasGradientAt_coord0 {g : ℝ → ℝ} {g' : ℝ} {x : Eucl 1} (hg : HasDerivAt g g' (x 0)) :
    HasGradientAt (fun z : Eucl 1 ↦ g (z 0)) (g' • EuclideanSpace.single 0 (1 : ℝ)) x := by
  let c0 : Eucl 1 →L[ℝ] ℝ := EuclideanSpace.proj 0; rw [hasGradientAt_iff_hasFDerivAt]
  refine (hg.hasFDerivAt.comp x c0.hasFDerivAt).congr_fderiv ?_; ext v
  simp [c0, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, EuclideanSpace.single]; ring

private lemma norm_euclidean_single {n : ℕ} (i : Fin n) (a : ℝ) :
    ‖EuclideanSpace.single i a‖ = |a| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i
    (fun _ _ hj ↦ by simp [EuclideanSpace.single, hj.symm])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp [EuclideanSpace.single, Real.norm_eq_abs, sq_abs]

private lemma tendsto_of_eventually_norm_le_of_subseq_eq {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {q : ℝ → E} {target : E} {M : ℝ}
    (hbd : ∀ᶠ s in 𝓝[>] 0, ‖q s‖ ≤ M) (huniq : ∀ (ss : ℕ → ℝ) (q_star : E),
      Tendsto ss atTop (𝓝[>] 0) → Tendsto (fun k ↦ q (ss k)) atTop (𝓝 q_star) → q_star = target) :
    Tendsto q (𝓝[>] 0) (𝓝 target) := by
  rw [Filter.tendsto_iff_seq_tendsto]; intro ss hss; by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot; obtain ⟨ε, hε, hfreq⟩ := hnot
  choose m hm using hfreq; let φ : ℕ → ℕ := fun k ↦ Nat.recOn k (m 0) fun _ p ↦ m (p + 1)
  have hφ : Tendsto (fun k ↦ ss (φ k)) atTop (𝓝[>] 0) :=
    hss.comp (strictMono_nat_of_lt_succ fun k ↦ (hm _).1).tendsto_atTop
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hφ.eventually hbd)
  obtain ⟨q_star, _, r, hr, hq_sub⟩ := (isCompact_closedBall (0 : E) M).tendsto_subseq fun k ↦ by
    rw [mem_closedBall, dist_zero_right]; exact hK₀ (k + K₀) (Nat.le_add_left K₀ k)
  have hd := hq_sub.dist (tendsto_const_nhds (x := target))
  rw [huniq _ q_star (hφ.comp ((tendsto_add_atTop_nat K₀).comp hr.tendsto_atTop)) hq_sub,
    dist_self] at hd; linarith [ge_of_tendsto hd (Eventually.of_forall fun k ↦ (Nat.casesOn
      (r k + K₀) (hm 0).2 fun j ↦ (hm (φ j + 1)).2 : ε ≤ dist (q (ss (φ (r k + K₀)))) target))]

private lemma lt_of_lt_inv_add_one {L₀ β : ℝ} (hL₀ : 0 ≤ L₀) (hβ : 0 < β) (h : β < (L₀ + 1)⁻¹) :
    L₀ * β < 1 := by rw [← one_div, lt_div_iff₀ (by positivity)] at h; nlinarith

private lemma half_le_one_sub_of_lt_inv {L₀ β : ℝ} (hL₀ : 0 ≤ L₀) (hβ : 0 < β)
    (h : β < (2 * L₀ + 1)⁻¹) : 1 / 2 ≤ 1 - L₀ * β := by
  rw [← one_div, lt_div_iff₀ (by positivity)] at h; nlinarith

private lemma tendsto_evi_kernel_limits {L₀ : ℝ} {ss : ℕ → ℝ} (hss : Tendsto ss atTop (𝓝[>] 0)) :
    Tendsto (fun k ↦ Real.exp (-L₀ * ss k)) atTop (𝓝 1) ∧
      Tendsto (fun k ↦ (Real.exp (-L₀ * ss k) - 1) / ss k) atTop (𝓝 (-L₀)) ∧
      Tendsto (fun k ↦ (∫ r in (0 : ℝ)..(ss k), Real.exp (-L₀ * r)) / ss k) atTop (𝓝 1) := by
  have hexp : Tendsto (fun k ↦ Real.exp (-L₀ * ss k)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, mul_zero, Real.exp_zero] using ((by fun_prop :
      Continuous fun s : ℝ ↦ Real.exp (-L₀ * s)).tendsto 0).comp (tendsto_nhdsWithin_iff.1 hss).1
  have hI : ∀ {f : ℝ → ℝ} {d : ℝ}, HasDerivAt f d 0 → Tendsto (fun s ↦ (f s - f 0) / s) (𝓝[>] 0)
      (𝓝 d) := fun h ↦ ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (fun h : (0 : ℝ) ∈
    Ioi 0 ↦ lt_irrefl 0 h)).1 h.hasDerivWithinAt).congr fun s ↦ by simp [slope_def_field]
  refine ⟨hexp, ((hI (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-L₀)).exp)).comp
    hss).congr fun k ↦ by simp, ((hI (TauCeti.hasDerivAt_integral_exp_mul_sub (-L₀) 0)).comp
      hss).congr fun k ↦ by simp [div_eq_inv_mul]⟩

private lemma nonempty_strongSubdiff_of_weaklyConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {F : E → ℝ}
    (hF : NonsmoothOptimization.IsWeaklyConvex L F) (hcont : Continuous F) (x : E) :
    (TauCeti.strongSubdifferential (-L) (fun z ↦ (F z : EReal)) x).Nonempty := by
  rw [← NonsmoothOptimization.clarkeGradSet_eq_strongSubdifferential_of_isWeaklyConvex hF hcont x]
  exact NonsmoothOptimization.nonempty_clarkeGradSet_of_isLocallyLipschitzAt
    (hF.isLocallyLipschitzAt hcont x)

/-! ### Section 2.1: Smoothness, \mu-Convexity, and Composite Weak Convexity -/

/-- A function `F : EuclideanSpace ℝ (Fin n) → ℝ` is smooth if its gradient exists everywhere. -/
@[expose] def IsSmooth (F : EuclideanSpace ℝ (Fin n) → ℝ) : Prop := Differentiable ℝ F

/-- Definitional unfolding of `IsSmooth`. -/
theorem isSmooth_def (F : EuclideanSpace ℝ (Fin n) → ℝ) : IsSmooth F ↔ Differentiable ℝ F := Iff.rfl

/-- Characterization of `IsSmooth` via existence of Fréchet gradients everywhere. -/
@[simp, grind =] theorem isSmooth_iff {F : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsSmooth F ↔ ∀ x, ∃ g, HasGradientAt F g x :=
  ⟨fun h x ↦ ⟨∇ F x, (h x).hasGradientAt⟩, fun h x ↦ (h x).choose_spec.differentiableAt⟩

/-- A function `F` is `L`-smooth if it is smooth with `L`-Lipschitz gradient. -/
@[expose] def IsLSmooth (L : ℝ) (F : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsSmooth F ∧ ∀ x y, ‖∇ F x - ∇ F y‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of `IsLSmooth`. -/
theorem isLSmooth_def (L : ℝ) (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLSmooth L F ↔ IsSmooth F ∧ ∀ x y, ‖∇ F x - ∇ F y‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- Logical characterization of `IsLSmooth`. -/
@[simp, grind =] theorem isLSmooth_iff {L : ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsLSmooth L F ↔ Differentiable ℝ F ∧ ∀ x y, ‖∇ F x - ∇ F y‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- An `L`-smooth function is continuous. -/
theorem IsLSmooth.continuous {L : ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsLSmooth L F) :
    Continuous F := hF.1.continuous

/-- Monotonicity of `IsLSmooth` in `L`. -/
theorem IsLSmooth.mono {L L' : ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsLSmooth L F) (hLL' : L ≤ L') : IsLSmooth L' F :=
  ⟨hF.1, fun x y ↦ (hF.2 x y).trans (mul_le_mul_of_nonneg_right hLL' (norm_nonneg _))⟩

/-- An `L`-smooth function has strict Fréchet derivative at every point. -/
theorem IsLSmooth.hasStrictFDerivAt {L : ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsLSmooth L F) (x : EuclideanSpace ℝ (Fin n)) :
    HasStrictFDerivAt F (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (∇ F x)) x := by
  refine (hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt (Eventually.of_forall fun y ↦
    (hF.1 y).hasFDerivAt) (Continuous.continuousAt (by
      rw [show fderiv ℝ F = fun y ↦ InnerProductSpace.toDual ℝ (Eucl n) (∇ F y) by (ext y v; simp)]
      exact (InnerProductSpace.toDual ℝ (Eucl n)).continuous.comp (continuous_iff_continuousAt.2
        fun y ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ⟨ε / (max L 0 + 1), div_pos hε (by positivity),
          fun z hz ↦ by
            rw [dist_eq_norm] at hz ⊢
            have h1 := (hF.2 z y).trans
              (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
            nlinarith [norm_nonneg (z - y), show (0 : ℝ) < max L 0 + 1 by positivity,
              mul_div_cancel₀ ε (by positivity : (0 : ℝ) < max L 0 + 1).ne']⟩)))).congr_fderiv
    (by simp)

/-- `\mu`-convexity at `x`. -/
@[expose] def IsMuConvexAt (μ : ℝ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  DifferentiableAt ℝ F x ∧ ∀ y, F x + ⟪∇ F x, y - x⟫ + (μ / 2) * ‖y - x‖ ^ 2 ≤ F y

/-- Logical characterization of `IsMuConvexAt`. -/
@[simp, grind =] theorem isMuConvexAt_iff {μ : ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} : IsMuConvexAt μ F x ↔
      DifferentiableAt ℝ F x ∧ ∀ y, F x + ⟪∇ F x, y - x⟫ + (μ / 2) * ‖y - x‖ ^ 2 ≤ F y := Iff.rfl

/-- Global `\mu`-convexity on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def IsMuConvex (μ : ℝ) (F : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x, IsMuConvexAt μ F x

/-- Logical characterization of `IsMuConvex`. -/
@[simp, grind =] theorem isMuConvex_iff {μ : ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsMuConvex μ F ↔ ∀ x, IsMuConvexAt μ F x := Iff.rfl

private lemma convex_combo_inner_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v x y : E) {a b : ℝ} (hab : a + b = 1) :
    a * ⟪v, x - (a • x + b • y)⟫ + b * ⟪v, y - (a • x + b • y)⟫ = 0 := by
  rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
    show a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) =
      (a • x + b • y) - (a + b) • (a • x + b • y) by module, hab, one_smul, sub_self,
    inner_zero_right]

/-- For `\mu \ge 0`, `\mu`-convexity implies global convexity on `EuclideanSpace ℝ (Fin n)`. -/
theorem IsMuConvex.convexOn {μ : ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ : 0 ≤ μ) (hF : IsMuConvex μ F) : ConvexOn ℝ Set.univ F := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y; have hlin := convex_combo_inner_zero (∇ F z) x y hab
  simp only [smul_eq_mul]; nlinarith [mul_le_mul_of_nonneg_left ((hF z).2 x) ha,
    mul_le_mul_of_nonneg_left ((hF z).2 y) hb, show (a + b) * F z = F z by rw [hab, one_mul],
    show 0 ≤ (μ / 2) * ‖x - z‖ ^ 2 by positivity, show 0 ≤ (μ / 2) * ‖y - z‖ ^ 2 by positivity]

/-- For smooth functions, `\mu`-convexity is equivalent to `(-\mu)`-weak convexity. -/
theorem isMuConvex_iff_isWeaklyConvex {μ : ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsm : IsSmooth F) : IsMuConvex μ F ↔ NonsmoothOptimization.IsWeaklyConvex (-μ) F := by
  constructor
  · intro hF; rw [NonsmoothOptimization.isWeaklyConvex_iff_secant]; intro x y a b ha hb hab
    set z := a • x + b • y; have hlin := convex_combo_inner_zero (∇ F z) x y hab
    have hxz : ‖x - z‖ = b * ‖x - y‖ := by
      rw [show x - z = b • (x - y) by (dsimp only [z]; rw [show b = 1 - a by linarith]; module),
        norm_smul, Real.norm_of_nonneg hb]
    have hyz : ‖y - z‖ = a * ‖x - y‖ := by
      rw [show y - z = (-a) • (x - y) by (dsimp only [z]; rw [show a = 1 - b by linarith]; module),
        neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg ha]
    have h1 := (hF z).2 x; have h2 := (hF z).2 y; rw [hxz] at h1; rw [hyz] at h2
    linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb,
      show (a + b) * F z = F z by rw [hab, one_mul], congrArg (fun t ↦ (μ / 2) * t * ‖x - y‖ ^ 2)
        (show a * b ^ 2 + b * a ^ 2 = a * b by rw [← mul_one (a * b), ← hab]; ring)]
  · intro hwc x; refine ⟨hsm x, fun y ↦ ?_⟩
    let g : Eucl n → ℝ := fun z ↦ F z - (μ / 2) * ‖z‖ ^ 2
    have hg_conv : ConvexOn ℝ Set.univ g := by
      convert NonsmoothOptimization.isWeaklyConvex_iff.1 hwc using 1; ext z; ring
    have hg_grad : HasGradientAt g (∇ F x - μ • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]; exact ((hsm x).hasGradientAt.hasFDerivAt.sub
        (hasStrictFDerivAt_half_norm_sq μ x).hasFDerivAt).congr_fderiv
        (by ext v; simp [InnerProductSpace.toDual_apply_apply])
    have hline : ∀ t ∈ Ioo (0 : ℝ) 1, (g (x + t • (y - x)) - g x) / t ≤ g y - g x := fun t ht ↦
      (div_le_iff₀ ht.1).2 (by
        have hsub := hg_conv.2 (mem_univ x) (mem_univ y) (sub_nonneg.2 ht.2.le) ht.1.le
          (sub_add_cancel 1 t)
        rw [show (1 - t) • x + t • y = x + t • (y - x) by module, smul_eq_mul, smul_eq_mul] at hsub
        linarith)
    have hfx : HasFDerivAt g (InnerProductSpace.toDual ℝ (Eucl n) (∇ F x - μ • x))
        (x + (0 : ℝ) • (y - x)) := by simpa only [zero_smul, add_zero] using hg_grad.hasFDerivAt
    have hline0 : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hderiv_line : HasDerivAt (fun t : ℝ ↦ g (x + t • (y - x))) ⟪∇ F x - μ • x, y - x⟫ 0 := by
      change HasDerivAt (g ∘ fun t : ℝ ↦ x + t • (y - x)) _ 0
      exact (hfx.comp_hasDerivAt (0 : ℝ) hline0).congr_deriv
        (by rw [InnerProductSpace.toDual_apply_apply, real_inner_comm])
    have hg_ineq := le_of_tendsto (((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ))
      (fun h : (0 : ℝ) ∈ Ioi 0 ↦ lt_irrefl (0 : ℝ) h)).1 hderiv_line.hasDerivWithinAt).congr'
      (eventually_nhdsWithin_of_forall fun t _ ↦ by simp [slope_def_field]))
      (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hline)
    rw [inner_sub_left, real_inner_smul_left] at hg_ineq; dsimp only [g] at hg_ineq
    linarith [congrArg (fun t ↦ (μ / 2) * t) (show ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫ +
      ‖y - x‖ ^ 2 by simpa [add_sub_cancel] using norm_add_sq_real x (y - x))]

/-- An `L`-smooth function is `L`-weakly convex. -/
theorem IsLSmooth.isWeaklyConvex {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) : NonsmoothOptimization.IsWeaklyConvex L f :=
  NonsmoothOptimization.isWeaklyConvex_of_lipschitz_grad (fun x ↦ (hf.1 x).hasGradientAt) hf.2

/-- An `L`-smooth function is `(-L)`-convex. -/
theorem IsLSmooth.isMuConvex_neg {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) : IsMuConvex (-L) f :=
  (isMuConvex_iff_isWeaklyConvex hf.1).2 (by simpa [neg_neg] using hf.isWeaklyConvex)

/-- A globally convex real-valued function on `EuclideanSpace ℝ (Fin n)` is continuous. -/
theorem continuous_of_convexOn_euclid {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ConvexOn ℝ Set.univ h) : Continuous h := by
  have hc := hh.continuousOn_interior; rwa [interior_univ, continuousOn_univ] at hc

/-- Adding a global convex function to an `L`-smooth function preserves `L`-weak convexity. -/
theorem composite_isWeaklyConvex {L : ℝ} {f h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) (hh : ConvexOn ℝ Set.univ h) :
    NonsmoothOptimization.IsWeaklyConvex L (f + h) := by
  rw [show L = L + 0 from (add_zero L).symm]
  exact (hf.isWeaklyConvex : NonsmoothOptimization.IsWeaklyConvexOn L univ f).add
    (hh.isWeaklyConvexOn le_rfl)

/-- The extended-real lifting of `f + h` is `(-L)`-geodesically convex. -/
theorem composite_geodesicallyConvex {L : ℝ} {f h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) (hh : ConvexOn ℝ Set.univ h) :
    TauCeti.GeodesicallyConvex (-L) (fun z ↦ ((f + h) z : EReal)) :=
  (composite_isWeaklyConvex hf hh).geodesicallyConvex

private lemma composite_wc_cont {L : ℝ} {f h : Eucl n → ℝ} (hf : IsLSmooth L f)
    (hh : ConvexOn ℝ Set.univ h) : IsLSmooth (max L 0) f ∧
      NonsmoothOptimization.IsWeaklyConvex (max L 0) (f + h) ∧ Continuous (f + h) :=
  let hf₀ := hf.mono (le_max_left L 0)
  ⟨hf₀, composite_isWeaklyConvex hf₀ hh, hf.continuous.add (continuous_of_convexOn_euclid hh)⟩

/-- For `F = f + h` with `f` `L`-smooth, `\partial_C F(x) = \nabla f(x) + \partial_C h(x)`. -/
theorem composite_clarkeGradSet_eq {L : ℝ} {f h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) (x : EuclideanSpace ℝ (Fin n)) :
    clarkeGradSet (f + h) x = (fun v ↦ ∇ f x + v) '' clarkeGradSet h x := by
  have hfs := hf.hasStrictFDerivAt x; obtain ⟨K, U, hU, hK⟩ := hfs.exists_lipschitzOnWith
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt f x := ⟨(K : ℝ),
    VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2 ⟨U, hU, hK⟩⟩
  have hdir : ∀ d : Eucl n, VariationalAnalysis.clarkeDirDeriv (f + h) x d =
      VariationalAnalysis.clarkeDirDeriv h x d + (⟪∇ f x, d⟫ : EReal) := fun d ↦ by
    have h1 := VariationalAnalysis.clarkeDirDeriv_add_le (f := f) (g := h) (Or.inl hlip) d
    rw [hfs.clarkeDirDeriv_eq d, InnerProductSpace.toDual_apply_apply,
      add_comm (⟪∇ f x, d⟫ : EReal)] at h1
    have h2 := VariationalAnalysis.clarkeDirDeriv_add_le (f := f + h) (g := -f) (Or.inr hlip.neg) d
    rw [show (f + h) + (-f) = h by (ext z; simp), hfs.neg.clarkeDirDeriv_eq d, neg_apply,
      InnerProductSpace.toDual_apply_apply] at h2
    refine le_antisymm h1 ?_; have hadd := add_le_add h2 (le_refl (⟪∇ f x, d⟫ : EReal))
    rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at hadd
  ext v; simp only [mem_image, NonsmoothOptimization.mem_clarkeGradSet_iff_forall_inner_le]
  refine ⟨fun hv ↦ ⟨v - ∇ f x, fun d ↦ ?_, add_sub_cancel _ _⟩, ?_⟩
  · have hle := (hv d).trans_eq (hdir d); rw [inner_sub_left, EReal.coe_sub]
    exact (EReal.sub_le_sub hle (le_refl _)).trans_eq EReal.add_sub_cancel_right
  · rintro ⟨w, hw, rfl⟩ d; rw [hdir d, inner_add_left, EReal.coe_add, add_comm (⟪∇ f x, d⟫ : EReal)]
    exact add_le_add (hw d) le_rfl

/-- Benchmark weakly convex function `F(x) = x_0^4 - x_0^2` on `\mathbb{R}^1`. -/
@[expose] def quarticNonconvexFun (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (x 0) ^ 4 - (x 0) ^ 2

private lemma hasGradientAt_quarticNonconvexFun (x : Eucl 1) : HasGradientAt
    quarticNonconvexFun ((4 * (x 0) ^ 3 - 2 * x 0) • EuclideanSpace.single 0 1) x :=
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 4 - t ^ 2) (4 * (x 0) ^ 3 - 2 * x 0) (x 0) := by
    convert ((hasDerivAt_pow 4 (x 0)).sub (hasDerivAt_pow 2 (x 0))) using 1; ring
  hasGradientAt_coord0 hd

/-- `quarticNonconvexFun` is `(-2)`-convex everywhere. -/
theorem isMuConvex_quarticNonconvexFun : IsMuConvex (-2) quarticNonconvexFun := fun x ↦ by
  have hd := hasGradientAt_quarticNonconvexFun x; refine ⟨hd.differentiableAt, fun y ↦ ?_⟩
  rw [hd.gradient, show ⟪(4 * x 0 ^ 3 - 2 * x 0) • EuclideanSpace.single 0 (1 : ℝ), y - x⟫ =
      (4 * x 0 ^ 3 - 2 * x 0) * (y 0 - x 0) by
    (simp [EuclideanSpace.single, PiLp.inner_apply, mul_comm]),
    show ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 by (rw [EuclideanSpace.norm_sq_eq]; simp [sq_abs])]
  dsimp only [quarticNonconvexFun]; nlinarith [mul_nonneg (sq_nonneg (y 0 - x 0))
    (add_nonneg (sq_nonneg (y 0 + x 0)) (mul_nonneg zero_le_two (sq_nonneg (x 0))))]

/-- `quarticNonconvexFun` is not convex on `Set.univ`. -/
theorem not_convexOn_quarticNonconvexFun : ¬ ConvexOn ℝ Set.univ quarticNonconvexFun := fun hc ↦ by
  have h := hc.2 (mem_univ (EuclideanSpace.single (0 : Fin 1) (-1 / 2 : ℝ)))
    (mem_univ (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [quarticNonconvexFun, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply,
    EuclideanSpace.single] at h; norm_num at h

/-- `quarticNonconvexFun` is not `L`-smooth for any `L : ℝ`. -/
theorem not_isLSmooth_quarticNonconvexFun : ∀ L : ℝ, ¬ IsLSmooth L quarticNonconvexFun := by
  intro L hL; set r : ℝ := max L 0 + 2; have hbd := hL.2 (EuclideanSpace.single 0 r) 0
  rw [(hasGradientAt_quarticNonconvexFun _).gradient,
    (hasGradientAt_quarticNonconvexFun _).gradient, ← sub_smul, sub_zero, norm_smul,
    norm_euclidean_single, norm_euclidean_single, abs_one, mul_one, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < r)] at hbd
  have hbd' : |4 * r ^ 3 - 2 * r| ≤ L * r := by simpa [EuclideanSpace.single] using hbd
  nlinarith [show 4 ≤ r ^ 2 by nlinarith [le_max_right L 0], le_abs_self (4 * r ^ 3 - 2 * r),
    le_max_left L 0, show (0 : ℝ) < r by positivity]

/-! ### Section 2.2--2.3: Proximal Operator, Proximal Flow, Discretizations, and Moreau Envelope -/

/-- The minimal-norm Clarke subgradient `\partial_C^\circ F(x)` of `F` at `x`. -/
@[expose] def clarkeMinGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E → ℝ) (x : E) : E :=
  @dite E (∃ w ∈ clarkeGradSet F x, ∀ v ∈ clarkeGradSet F x, ‖w‖ ≤ ‖v‖)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `clarkeMinGrad`. -/
theorem clarkeMinGrad_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E → ℝ) (x : E) : clarkeMinGrad F x =
      @dite E (∃ w ∈ clarkeGradSet F x, ∀ v ∈ clarkeGradSet F x, ‖w‖ ≤ ‖v‖)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- For continuous `L`-weakly convex `F`, `clarkeMinGrad F x` equals
`TauCeti.minimalSubgradient (-L) (fun z ↦ (F z : EReal)) x`. -/
theorem clarkeMinGrad_eq_minimalSubgradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {F : E → ℝ}
    (hF : NonsmoothOptimization.IsWeaklyConvex L F) (hcont : Continuous F) (x : E) :
    clarkeMinGrad F x = TauCeti.minimalSubgradient (-L) (fun z ↦ (F z : EReal)) x := by
  have heq :=
    NonsmoothOptimization.clarkeGradSet_eq_strongSubdifferential_of_isWeaklyConvex hF hcont x
  obtain ⟨w, hw, hw_uniq⟩ := TauCeti.existsUnique_minimal_norm_strongSubdifferential
    (nonempty_strongSubdiff_of_weaklyConvex hF hcont x)
  have hex_c : ∃ u ∈ clarkeGradSet F x, ∀ v ∈ clarkeGradSet F x, ‖u‖ ≤ ‖v‖ := heq ▸ ⟨w, hw⟩
  have hex_s : ∃ u ∈ TauCeti.strongSubdifferential (-L) (fun z ↦ (F z : EReal)) x,
      ∀ v ∈ TauCeti.strongSubdifferential (-L) (fun z ↦ (F z : EReal)) x, ‖u‖ ≤ ‖v‖ := ⟨w, hw⟩
  rw [clarkeMinGrad_def, dite_eq_left_of_eq_true (eq_true hex_c), TauCeti.minimalSubgradient_def,
    dite_eq_left_of_eq_true (eq_true hex_s)]
  exact (hw_uniq _ (by simpa only [← heq] using hex_c.choose_spec)).trans
    (hw_uniq _ hex_s.choose_spec).symm

/-- For continuous `L`-weakly convex `F`, `clarkeMinGrad F x ∈ clarkeGradSet F x`. -/
theorem clarkeMinGrad_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {F : E → ℝ} (hF : NonsmoothOptimization.IsWeaklyConvex L F)
    (hcont : Continuous F) (x : E) : clarkeMinGrad F x ∈ clarkeGradSet F x := by
  rw [clarkeMinGrad_eq_minimalSubgradient hF hcont x,
    NonsmoothOptimization.clarkeGradSet_eq_strongSubdifferential_of_isWeaklyConvex hF hcont x]
  exact TauCeti.minimalSubgradient_mem (nonempty_strongSubdiff_of_weaklyConvex hF hcont x)

/-- For continuous `L`-weakly convex `F`, `clarkeMinGrad F x` has minimal norm in
`clarkeGradSet F x`. -/
theorem norm_clarkeMinGrad_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {F : E → ℝ} (hF : NonsmoothOptimization.IsWeaklyConvex L F)
    (hcont : Continuous F) {x v : E} (hv : v ∈ clarkeGradSet F x) : ‖clarkeMinGrad F x‖ ≤ ‖v‖ := by
  rw [clarkeMinGrad_eq_minimalSubgradient hF hcont x,
    NonsmoothOptimization.clarkeGradSet_eq_strongSubdifferential_of_isWeaklyConvex hF hcont x] at *
  exact TauCeti.norm_minimalSubgradient_le hv

/-- Variational characterization of `clarkeMinGrad F x` for continuous `L`-weakly convex `F`. -/
theorem eq_clarkeMinGrad_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : ℝ} {F : E → ℝ} (hF : NonsmoothOptimization.IsWeaklyConvex L F)
    (hcont : Continuous F) {x w : E} : w = clarkeMinGrad F x ↔
      w ∈ clarkeGradSet F x ∧ ∀ v ∈ clarkeGradSet F x, ‖w‖ ≤ ‖v‖ := by
  refine ⟨by rintro rfl; exact ⟨clarkeMinGrad_mem hF hcont x,
    fun _ ↦ norm_clarkeMinGrad_le hF hcont⟩, fun ⟨hwC, hw_min⟩ ↦ ?_⟩
  have heq :=
    NonsmoothOptimization.clarkeGradSet_eq_strongSubdifferential_of_isWeaklyConvex hF hcont x
  have hne := nonempty_strongSubdiff_of_weaklyConvex hF hcont x
  obtain ⟨_, _, hu_uniq⟩ := TauCeti.existsUnique_minimal_norm_strongSubdifferential hne
  rw [clarkeMinGrad_eq_minimalSubgradient hF hcont x]
  exact (hu_uniq w ⟨heq ▸ hwC, fun v hv ↦ hw_min v (heq ▸ hv)⟩).trans (hu_uniq _
    ⟨TauCeti.minimalSubgradient_mem hne, fun _ hv ↦ TauCeti.norm_minimalSubgradient_le hv⟩).symm

/-- The right-hand side of the proximal flow ODE `\dot x = -\partial_C^\circ F(x)`. -/
@[expose] def proxFlowRHS (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := -clarkeMinGrad F x

/-- Definitional unfolding of `proxFlowRHS`. -/
theorem proxFlowRHS_def (F : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    proxFlowRHS F x = -clarkeMinGrad F x := rfl

/-- For `F = f + h` with `f` `L`-smooth and `h` convex, `proxFlowRHS F x ∈ -clarkeGradSet F x`. -/
theorem proxFlowRHS_mem_neg_clarkeGradSet {L : ℝ} {f h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) (hh : ConvexOn ℝ Set.univ h) (x : EuclideanSpace ℝ (Fin n)) :
    proxFlowRHS (f + h) x ∈ -clarkeGradSet (f + h) x := by
  rw [proxFlowRHS_def, Set.mem_neg, neg_neg]
  exact clarkeMinGrad_mem (composite_isWeaklyConvex hf hh)
    (hf.continuous.add (continuous_of_convexOn_euclid hh)) x

/-- The proximal-gradient finite-difference step
`\beta^{-1} (\mathrm{prox}_{\beta h}(x - \beta \nabla f(x)) - x)`. -/
@[expose] def proxGradStep (f h : EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  β⁻¹ • (proxOp h β (x - β • ∇ f x) - x)

/-- Definitional unfolding of `proxGradStep`. -/
theorem proxGradStep_def (f h : EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    proxGradStep f h β x = β⁻¹ • (proxOp h β (x - β • ∇ f x) - x) := rfl

/-- Closed-graph property of `clarkeGradSet F` for continuous weakly convex `F`. -/
theorem hasClosedGraph_clarkeGradSet_of_isWeaklyConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {F : E → ℝ}
    (hF : NonsmoothOptimization.IsWeaklyConvex L F) (hcont : Continuous F) :
    ODE.HasClosedGraphSetValued (clarkeGradSet F) := by
  rw [ODE.hasClosedGraphSetValued_iff, ← isSeqClosed_iff_isClosed]; intro ps p hps hlim
  rw [mem_ofPred_eq, NonsmoothOptimization.clarkeGradSet_eq_strongSubdifferential_of_isWeaklyConvex
    hF hcont p.1, TauCeti.mem_strongSubdifferential_iff]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have h1 := continuous_fst.continuousAt.tendsto.comp hlim
  have hLHS : Tendsto (fun k ↦ F (ps k).1 + ⟪(ps k).2, y - (ps k).1⟫ - (L / 2) * ‖y - (ps k).1‖ ^ 2)
      atTop (𝓝 (F p.1 + ⟪p.2, y - p.1⟫ - (L / 2) * ‖p.1 - y‖ ^ 2)) := by
    rw [norm_sub_rev p.1 y]
    exact ((hcont.continuousAt.tendsto.comp h1).add ((continuous_snd.continuousAt.tendsto.comp
      hlim).inner (tendsto_const_nhds.sub h1))).sub ((((continuous_const.sub
        continuous_id).norm.pow 2).const_mul (L / 2)).continuousAt.tendsto.comp h1)
  rw [norm_sub_rev p.1 y] at hLHS
  linarith [le_of_tendsto hLHS (Eventually.of_forall fun k ↦ hF.subgradient_le hcont (hps k) y)]

/-- Local boundedness of `clarkeGradSet F` for continuous weakly convex `F`. -/
theorem isLocallyBounded_clarkeGradSet_of_isWeaklyConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {L : ℝ} {F : E → ℝ}
    (hF : NonsmoothOptimization.IsWeaklyConvex L F) (hcont : Continuous F) :
    ODE.IsLocallyBoundedSetValued (clarkeGradSet F) := by
  intro x; obtain ⟨K, hK0, U, hU, hlip⟩ := hF.isLocallyLipschitzAt hcont x
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ball x (r / 2), ball_mem_nhds x (half_pos hr), K, fun y hy v hv ↦ ?_⟩
  have hy_lip : VariationalAnalysis.IsLocallyLipschitzWithAt K F y :=
    ⟨hK0, ball x r, isOpen_ball.mem_nhds ((mem_ball.mp hy).trans (half_lt_self hr)),
      fun a ha b hb ↦ hlip a (hrU ha) b (hrU hb)⟩
  rw [NonsmoothOptimization.mem_clarkeGradSet_iff] at hv
  simpa using hy_lip.norm_le_of_mem_clarkeSubdiff hv

private lemma subdiff_convex_mono {h : Eucl n → ℝ} (hh : ConvexOn ℝ Set.univ h)
    {x y vx vy : Eucl n} (hvx : vx ∈ clarkeGradSet h x) (hvy : vy ∈ clarkeGradSet h y) :
    0 ≤ ⟪vx - vy, x - y⟫ := by
  rw [NonsmoothOptimization.clarkeGradSet_eq_subdifferential_of_convexOn hh
    (continuous_of_convexOn_euclid hh).continuousAt] at hvx hvy
  have hm := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ _) hvx hvy
  rw [innerₗ_apply_apply, innerₗ_apply_apply, show y - x = -(x - y) by abel, inner_neg_left,
    inner_neg_left, real_inner_comm vx, real_inner_comm vy] at hm; rw [inner_sub_left]; linarith

private lemma mem_clarkeGradSet_sub_grad_of_composite {L₀ : ℝ} {f h : Eucl n → ℝ}
    (hf₀ : IsLSmooth L₀ f) {x v : Eucl n} (hv : v ∈ clarkeGradSet (f + h) x) :
    v - ∇ f x ∈ clarkeGradSet h x := by
  rw [composite_clarkeGradSet_eq hf₀ x] at hv; rcases hv with ⟨w, hw, rfl⟩; simpa using hw

private lemma tendsto_prox_limit_of_key {LF LG : ℝ} (c : ℝ) {δ : ℝ} {F G : Eucl n → ℝ}
    (hF_wc : NonsmoothOptimization.IsWeaklyConvex LF F) (hcont_F : Continuous F)
    (hG_wc : NonsmoothOptimization.IsWeaklyConvex LG G) (hcont_G : Continuous G)
    {x : Eucl n} (err : Eucl n) {g : ℝ → Eucl n} (p : ℝ → Eucl n) (hδ : 0 < δ)
    (hhalf : ∀ β ∈ Ioo 0 δ, (1 / 2 : ℝ) ≤ 1 - c * β)
    (hkey : ∀ β ∈ Ioo 0 δ, (1 - c * β) * ‖g β‖ ^ 2 ≤ ⟪clarkeMinGrad F x, g β⟫ ∧
      p β = x - β • g β ∧ g β - err ∈ clarkeGradSet G (p β))
    (hshift : ∀ u, u - err ∈ clarkeGradSet G x → u ∈ clarkeGradSet F x) :
    Tendsto (fun β : ℝ ↦ -(g β)) (𝓝[>] 0) (𝓝 (proxFlowRHS F x)) := by
  set w₀ := clarkeMinGrad F x; rw [proxFlowRHS_def]; refine Tendsto.neg ?_
  have hbd_ev : ∀ᶠ β in 𝓝[>] 0, ‖g β‖ ≤ 2 * ‖w₀‖ := eventually_of_mem (Ioo_mem_nhdsGT hδ)
    fun β hβ ↦ by
      have hq' : (1 / 2 : ℝ) * ‖g β‖ ^ 2 ≤ ‖w₀‖ * ‖g β‖ := by
        nlinarith [(hkey β hβ).1, hhalf β hβ, real_inner_le_norm w₀ (g β), sq_nonneg ‖g β‖]
      rcases eq_or_lt_of_le (norm_nonneg (g β)) with hg0 | hg_pos
      · rw [← hg0]; positivity
      · exact le_of_mul_le_mul_right (by nlinarith) hg_pos
  refine tendsto_of_eventually_norm_le_of_subseq_eq hbd_ev fun ss g_star hss hg_lim ↦ ?_
  have hss_mem := hss.eventually (Ioo_mem_nhdsGT hδ); have hss0 := (tendsto_nhdsWithin_iff.1 hss).1
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hss_mem
  have hg_mem := hshift g_star <| (hasClosedGraph_clarkeGradSet_of_isWeaklyConvex hG_wc
    hcont_G).mem_of_tendsto ((((by simpa using tendsto_const_nhds.sub (hss0.smul hg_lim) :
      Tendsto (fun k ↦ x - ss k • g (ss k)) atTop (𝓝 x)).congr'
      (hss_mem.mono fun k hk ↦ (hkey _ hk).2.1.symm))).comp (tendsto_add_atTop_nat K₀))
    ((hg_lim.sub tendsto_const_nhds).comp (tendsto_add_atTop_nat K₀))
    fun k ↦ (hkey _ (hK₀ (k + K₀) (Nat.le_add_left K₀ k))).2.2
  have hquad_lim : ‖g_star‖ ^ 2 ≤ ⟪w₀, g_star⟫ := le_of_tendsto_of_tendsto (by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.mul hss0)).mul
      (hg_lim.norm.pow 2) :
    Tendsto (fun k ↦ (1 - c * ss k) * ‖g (ss k)‖ ^ 2) atTop (𝓝 (‖g_star‖ ^ 2)))
    (tendsto_const_nhds.inner hg_lim) (hss_mem.mono fun k hk ↦ (hkey _ hk).1)
  exact (eq_clarkeMinGrad_iff hF_wc hcont_F).2 ⟨hg_mem, fun v hv ↦ by
    rcases eq_or_lt_of_le (norm_nonneg g_star) with h0 | hp
    · rw [← h0]; exact norm_nonneg v
    · exact (le_of_mul_le_mul_right ((sq (‖g_star‖) ▸ hquad_lim).trans
        (real_inner_le_norm _ _)) hp).trans (norm_clarkeMinGrad_le hF_wc hcont_F hv)⟩

/-- Well-definedness of the proximal flow limit: for `F = f + h` with `f` `L`-smooth and `h`
convex, `\beta^{-1} (\mathrm{prox}_{\beta F}(x) - x) \to proxFlowRHS F x` as `\beta \to 0^+`. -/
theorem tendsto_proxOp_sub_div_proxFlowRHS {L : ℝ} {f h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) (hh : ConvexOn ℝ Set.univ h) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun β : ℝ ↦ β⁻¹ • (proxOp (f + h) β x - x)) (𝓝[>] 0) (𝓝 (proxFlowRHS (f + h) x)) := by
  set F := f + h; set L₀ : ℝ := max L 0; obtain ⟨hf₀, hF_wc, hcont_F⟩ := composite_wc_cont hf hh
  set w₀ := clarkeMinGrad F x; set g : ℝ → Eucl n := fun β ↦ β⁻¹ • (x - proxOp F β x)
  rw [show (fun β : ℝ ↦ β⁻¹ • (proxOp F β x - x)) = fun β : ℝ ↦ -(g β) from
    funext fun β ↦ (by simp [g, ← smul_neg])]
  refine tendsto_prox_limit_of_key L₀ hF_wc hcont_F hF_wc hcont_F 0 (fun β ↦ proxOp F β x)
    (by positivity : 0 < (2 * L₀ + 1)⁻¹) (fun _ hβ ↦ half_le_one_sub_of_lt_inv (le_max_right L 0)
      hβ.1 hβ.2) (fun β hβ ↦ ?_) (fun u hu ↦ by simpa using hu)
  have hγ_coe : (Real.toNNReal β : ℝ) = β := Real.coe_toNNReal β hβ.1.le
  have hhalf := half_le_one_sub_of_lt_inv (le_max_right L 0) hβ.1 hβ.2
  have hg_mem : g β ∈ clarkeGradSet F (proxOp F β x) := by
    simpa only [g, proxOp_def, hγ_coe] using
      NonsmoothOptimization.smul_sub_proximalMap_mem_clarkeGradSet hF_wc hcont_F
        (Real.toNNReal_pos.2 hβ.1) (by rw [hγ_coe]; linarith) x
  have hxp : x - proxOp F β x = β • g β := by simp only [g, smul_inv_smul₀ hβ.1.ne']
  refine ⟨?_, by rw [← hxp]; abel, by simpa using hg_mem⟩
  have hmono' := nonneg_of_mul_nonneg_right (by
    simpa [hxp, real_inner_smul_right] using subdiff_convex_mono hh
      (mem_clarkeGradSet_sub_grad_of_composite hf₀ (clarkeMinGrad_mem hF_wc hcont_F x))
      (mem_clarkeGradSet_sub_grad_of_composite hf₀ hg_mem)) hβ.1
  have hsplit : ⟪w₀ - ∇ f x - (g β - ∇ f (proxOp F β x)), g β⟫ =
      ⟪w₀, g β⟫ - ‖g β‖ ^ 2 + ⟪∇ f (proxOp F β x) - ∇ f x, g β⟫ := by
    rw [show w₀ - ∇ f x - (g β - ∇ f (proxOp F β x)) = w₀ - g β + (∇ f (proxOp F β x) - ∇ f x)
      by abel, inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq]
  have hlip : ⟪∇ f (proxOp F β x) - ∇ f x, g β⟫ ≤ L₀ * β * ‖g β‖ ^ 2 := by
    have hnxp : ‖proxOp F β x - x‖ = β * ‖g β‖ := by rw [show proxOp F β x - x = -(β • g β) by
      rw [← hxp, neg_sub], norm_neg, norm_smul, Real.norm_of_nonneg hβ.1.le]
    exact (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right ((hf₀.2 (proxOp F β x)
      x).trans_eq (by rw [hnxp])) (norm_nonneg _)).trans_eq (by ring))
  linarith

/-- Existence of the proximal flow right-hand-side limit at every point `x`. -/
theorem proposition2_1_proxflow_well_defined {L : ℝ} {f h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) (hh : ConvexOn ℝ Set.univ h) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ v : EuclideanSpace ℝ (Fin n),
      Tendsto (fun β : ℝ ↦ β⁻¹ • (proxOp (f + h) β x - x)) (𝓝[>] 0) (𝓝 v) :=
  ⟨proxFlowRHS (f + h) x, tendsto_proxOp_sub_div_proxFlowRHS hf hh x⟩

/-- The proximal flow limit exists and belongs to `-\partial_C F(x)`. -/
theorem lemma2_2_proxFlowRHS_exists_mem_neg_clarkeGradSet {L : ℝ}
    {f h : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsLSmooth L f) (hh : ConvexOn ℝ Set.univ h)
    (x : EuclideanSpace ℝ (Fin n)) : Tendsto (fun β : ℝ ↦ β⁻¹ • (proxOp (f + h) β x - x))
      (𝓝[>] 0) (𝓝 (proxFlowRHS (f + h) x)) ∧ proxFlowRHS (f + h) x ∈ -clarkeGradSet (f + h) x :=
  ⟨tendsto_proxOp_sub_div_proxFlowRHS hf hh x, proxFlowRHS_mem_neg_clarkeGradSet hf hh x⟩

/-- Proximal-gradient finite-difference consistency: `proxGradStep f h \beta x \to proxFlowRHS F x`
as `\beta \to 0^+`. -/
theorem tendsto_proxGradStep_proxFlowRHS {L : ℝ} {f h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) (hh : ConvexOn ℝ Set.univ h) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun β : ℝ ↦ proxGradStep f h β x) (𝓝[>] 0) (𝓝 (proxFlowRHS (f + h) x)) := by
  set F := f + h; set L₀ : ℝ := max L 0; obtain ⟨hf₀, hF_wc, hcont_F⟩ := composite_wc_cont hf hh
  have hcont_h := continuous_of_convexOn_euclid hh; set w₀ := clarkeMinGrad F x
  set d : ℝ → Eucl n := fun β ↦ β⁻¹ • (x - proxOp h β (x - β • ∇ f x))
  rw [show (fun β : ℝ ↦ proxGradStep f h β x) = fun β : ℝ ↦ -(d β) from
    funext fun β ↦ (by simp [proxGradStep_def, d, ← smul_neg])]
  refine tendsto_prox_limit_of_key 0 hF_wc hcont_F (hh.isWeaklyConvexOn le_rfl) hcont_h
    (∇ f x) (fun β ↦ proxOp h β (x - β • ∇ f x)) zero_lt_one (fun _ _ ↦ by norm_num)
    (fun β hβ ↦ ?_) fun u hu ↦ by
      rw [composite_clarkeGradSet_eq hf₀ x]; exact ⟨u - ∇ f x, hu, add_sub_cancel _ _⟩
  set q := x - β • ∇ f x; have hγ_coe : (Real.toNNReal β : ℝ) = β := Real.coe_toNNReal β hβ.1.le
  have hsub : d β - ∇ f x ∈ clarkeGradSet h (proxOp h β q) := by
    have hres := NonsmoothOptimization.smul_sub_proximalMap_mem_clarkeGradSet
      (hh.isWeaklyConvexOn le_rfl) hcont_h (Real.toNNReal_pos.2 hβ.1) (by simp) q
    rwa [show (Real.toNNReal β : ℝ)⁻¹ • (q - TauCeti.proximalMap (fun z ↦ (h z : EReal))
        (Real.toNNReal β) q) = d β - ∇ f x by
      (dsimp only [d]; rw [proxOp_def, hγ_coe, show q - TauCeti.proximalMap (fun z ↦ (h z : EReal))
        (Real.toNNReal β) q = (x - TauCeti.proximalMap (fun z ↦ (h z : EReal)) (Real.toNNReal β)
        q) - (β • ∇ f x) by (dsimp only [q]; abel), smul_sub, inv_smul_smul₀ hβ.1.ne'])] at hres
  have hxq : x - proxOp h β q = β • d β := by simp only [d, q, smul_inv_smul₀ hβ.1.ne']
  refine ⟨?_, by rw [← hxq]; abel, hsub⟩
  have hmono' := nonneg_of_mul_nonneg_right (by
    simpa [hxq, real_inner_smul_right] using subdiff_convex_mono hh
      (mem_clarkeGradSet_sub_grad_of_composite hf₀ (clarkeMinGrad_mem hF_wc hcont_F x)) hsub) hβ.1
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hmono'; linarith

/-- Repaired Moreau envelope gradient formula: whenever `0 < \beta` and `L * \beta < 1`,
`\nabla F_\beta(x) = \beta^{-1}(x - \mathrm{prox}_{\beta F}(x))`. -/
theorem hasGradientAt_moreauEnvelope_of_composite {L : ℝ} {f h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) (hh : ConvexOn ℝ Set.univ h) {β : ℝ} (hβ : 0 < β) (hLβ : L * β < 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (TauCeti.moreauEnvelope (fun z ↦ ((f + h) z : EReal)) (Real.toNNReal β))
      (β⁻¹ • (x - proxOp (f + h) β x)) x := by
  simpa only [proxOp_def, Real.coe_toNNReal β hβ.le] using
    NonsmoothOptimization.hasGradientAt_moreauEnvelope_of_isWeaklyConvex
      (composite_isWeaklyConvex hf hh) (hf.continuous.add (continuous_of_convexOn_euclid hh))
      (Real.toNNReal_pos.2 hβ) (by rw [Real.coe_toNNReal β hβ.le]; linarith) x

/-- As `\beta \to 0^+`, `-\nabla F_\beta(x) \to proxFlowRHS (f + h) x`. -/
theorem tendsto_neg_gradient_moreauEnvelope_proxFlowRHS {L : ℝ}
    {f h : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsLSmooth L f) (hh : ConvexOn ℝ Set.univ h)
    (x : EuclideanSpace ℝ (Fin n)) : Tendsto (fun β : ℝ ↦
      -∇ (TauCeti.moreauEnvelope (fun z ↦ ((f + h) z : EReal)) (Real.toNNReal β)) x)
      (𝓝[>] 0) (𝓝 (proxFlowRHS (f + h) x)) := by
  refine (tendsto_proxOp_sub_div_proxFlowRHS hf hh x).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (max L 0 + 1)⁻¹)] with β (hβ : 0 < β) hβ_lt
  have hLβ := lt_of_lt_inv_add_one (le_max_right L 0) hβ hβ_lt.2
  rw [(hasGradientAt_moreauEnvelope_of_composite hf hh hβ (by nlinarith [le_max_left L 0])
    x).gradient, ← smul_neg, neg_sub]

/-- Counterexample showing the Moreau envelope gradient range `0 < \beta < L / 2` fails: for
`L = 4`, `F(x) = 2 \sin^2(x_0)`, and `\beta = 1 \in (0, L/2)`, the resolvent at `\pi / 2` is
multi-valued and `F_\beta` is not differentiable at `\pi / 2`. -/
theorem moreauEnvelope_half_L_counterexample :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ 2 * Real.sin (z 0) ^ 2
    IsLSmooth 4 F ∧ (∀ z, 0 ≤ F z) ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 4 / 2 ∧
      (∃ z₁ z₂ : EuclideanSpace ℝ (Fin 1), z₁ ≠ z₂ ∧
        z₁ ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (F z : EReal)) 1
          (EuclideanSpace.single 0 (Real.pi / 2)) ∧
        z₂ ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (F z : EReal)) 1
          (EuclideanSpace.single 0 (Real.pi / 2))) ∧
      ¬ DifferentiableAt ℝ (TauCeti.moreauEnvelope (fun z ↦ (F z : EReal)) 1)
        (EuclideanSpace.single 0 (Real.pi / 2)) := by
  let F : Eucl 1 → ℝ := fun z ↦ 2 * Real.sin (z 0) ^ 2
  let x₀ : Eucl 1 := EuclideanSpace.single 0 (Real.pi / 2)
  have hgradF : ∀ z : Eucl 1, HasGradientAt F
      ((2 * Real.sin (2 * z 0)) • EuclideanSpace.single 0 1) z := fun z ↦
    have hd : HasDerivAt (fun t : ℝ ↦ 2 * Real.sin t ^ 2) (2 * Real.sin (2 * z 0)) (z 0) := by
      convert (((Real.hasDerivAt_sin (z 0)).fun_pow 2).const_mul 2) using 1
      rw [Real.sin_two_mul]; ring
    hasGradientAt_coord0 hd
  have hsm : IsLSmooth 4 F := ⟨fun z ↦ (hgradF z).differentiableAt, fun z₁ z₂ ↦ by
    have hz : |z₁ 0 - z₂ 0| ≤ ‖z₁ - z₂‖ := by
      rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]; simp
    have hlip := Real.lipschitzWith_sin.dist_le_mul (2 * z₁ 0) (2 * z₂ 0)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul, abs_two] at hlip
    rw [(hgradF z₁).gradient, (hgradF z₂).gradient, ← sub_smul, norm_smul, norm_euclidean_single,
      abs_one, mul_one, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_two]; linarith⟩
  have hnonneg : ∀ z, 0 ≤ F z := fun z ↦ by positivity
  let obj : Eucl 1 → ℝ := fun z ↦ F z + ‖x₀ - z‖ ^ 2 / 2
  obtain ⟨z₁, _, hz₁_ball⟩ := (isCompact_closedBall x₀ 3).exists_isMinOn
    ⟨x₀, mem_closedBall_self (by norm_num)⟩ ((hsm.continuous.add
      (((continuous_const.sub continuous_id).norm.pow 2).div_const 2)).continuousOn)
  have hz₁_min : ∀ z, obj z₁ ≤ obj z := fun z ↦ by
    by_cases hz : z ∈ closedBall x₀ 3; · exact hz₁_ball hz
    have hgt : 3 < ‖x₀ - z‖ := by
      simpa [dist_eq_norm, norm_sub_rev] using not_le.1 (mt mem_closedBall.2 hz)
    have h0 : obj z₁ ≤ obj x₀ := hz₁_ball (mem_closedBall_self (by norm_num)); dsimp only [obj] at *
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero,
      show F x₀ = 2 by (simp [F, x₀])] at h0; nlinarith [hnonneg z]
  let φ : Eucl 1 → EReal := fun z ↦ (F z : EReal)
  have hmem_res : ∀ z, (∀ w, obj z ≤ obj w) → z ∈ TauCeti.moreauYosidaResolvent φ 1 x₀ :=
    fun z hm ↦ TauCeti.mem_moreauYosidaResolvent_iff_isMinOn.2 (isMinOn_univ_iff.2 fun w ↦ by
      rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one,
        TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, dist_eq_norm, dist_eq_norm]
      simp only [φ, NNReal.coe_one, mul_one, ← EReal.coe_add, EReal.coe_le_coe_iff]; exact hm w)
  have hz₁ := hmem_res z₁ hz₁_min; let z₂ : Eucl 1 := (2 : ℝ) • x₀ - z₁
  have hz₂ := hmem_res z₂ fun w ↦ by
    rw [show obj z₂ = obj z₁ by (dsimp only [obj]; rw [show F z₂ = F z₁ by
        simp [F, show z₂ 0 = Real.pi - z₁ 0 by simp [z₂, x₀, EuclideanSpace.single]; ring],
        show x₀ - z₂ = -(x₀ - z₁) by simp [z₂]; module, norm_neg])]; exact hz₁_min w
  have hz₁_ne_z₂ : z₁ ≠ z₂ := fun heq ↦ by
    have h : z₁ = x₀ := smul_right_injective (Eucl 1) (by norm_num : (2 : ℝ) ≠ 0) <| by
      have : z₁ + z₁ = z₁ + z₂ := by rw [← heq]
      rw [← two_smul ℝ z₁] at this; simpa [z₂] using this
    have hcmp := hz₁_min 0; rw [h] at hcmp; have hn0 : ‖x₀ - 0‖ ^ 2 = (Real.pi / 2) ^ 2 := by
      rw [sub_zero, norm_euclidean_single, abs_of_pos (by positivity)]
    simp only [obj, sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero, show F x₀ = 2 by
      (simp [F, x₀]), show F 0 = 0 by simp [F], zero_add, hn0] at hcmp
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hnot_diff : ¬ DifferentiableAt ℝ (TauCeti.moreauEnvelope φ 1) x₀ := fun hdiff ↦ by
    have hgrad_eq : ∀ z ∈ TauCeti.moreauYosidaResolvent φ 1 x₀,
        ∇ (TauCeti.moreauEnvelope φ 1) x₀ = x₀ - z := fun z hz ↦ by
      have hM_le : ∀ y, TauCeti.moreauEnvelope φ 1 y ≤ F z + ‖y - z‖ ^ 2 / 2 := fun y ↦ by
        have hle := TauCeti.moreauYosida_le φ 1 (edist_ne_top y z)
        rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, dist_eq_norm, NNReal.coe_one,
          mul_one, ← EReal.coe_add, ← EReal.coe_toReal (TauCeti.moreauYosida_ne_top_of_isProper
            (TauCeti.isProper_coe F) zero_lt_one y) (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0)
            (TauCeti.le_moreauYosida_iff.2 fun w _ ↦ add_nonneg (EReal.coe_nonneg.2 (hnonneg w))
              (EReal.coe_ennreal_nonneg _))), EReal.coe_le_coe_iff] at hle
        rwa [TauCeti.moreauEnvelope_def]
      have hM_eq : TauCeti.moreauEnvelope φ 1 x₀ = F z + ‖x₀ - z‖ ^ 2 / 2 := by
        have hp := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hz).2
        rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one, dist_eq_norm, NNReal.coe_one,
          mul_one, ← EReal.coe_add] at hp
        rw [TauCeti.moreauEnvelope_def, ← hp, EReal.toReal_coe]
      have hquad : HasFDerivAt (fun y ↦ F z + ‖y - z‖ ^ 2 / 2)
          (InnerProductSpace.toDual ℝ (Eucl 1) (x₀ - z)) x₀ := by
        convert (((hasFDerivAt_id x₀).sub_const z).norm_sq.const_mul (1 / 2 : ℝ)).const_add (F z)
          using 1; · (ext v; dsimp; ring)
        · ext w; simp [InnerProductSpace.toDual_apply_apply, two_smul]; ring
      have hf0 : IsLocalMin (fun y ↦ F z + ‖y - z‖ ^ 2 / 2 - TauCeti.moreauEnvelope φ 1 y) x₀ :=
        Eventually.of_forall fun y ↦ by dsimp; linarith [hM_le y, hM_eq]
      have hdz := hf0.fderiv_eq_zero
      rw [show (fun y ↦ F z + ‖y - z‖ ^ 2 / 2 - TauCeti.moreauEnvelope φ 1 y) = (fun y ↦ F z +
        ‖y - z‖ ^ 2 / 2) - TauCeti.moreauEnvelope φ 1 from rfl, (hquad.sub
        hdiff.hasGradientAt.hasFDerivAt).fderiv] at hdz
      exact (sub_eq_zero.1 ((InnerProductSpace.toDual ℝ (Eucl 1)).injective (by
        simpa using hdz))).symm
    exact hz₁_ne_z₂ (sub_right_injective ((hgrad_eq z₁ hz₁).symm.trans (hgrad_eq z₂ hz₂)))
  exact ⟨hsm, hnonneg, zero_lt_one, by norm_num, ⟨z₁, z₂, hz₁_ne_z₂, hz₁, hz₂⟩, hnot_diff⟩

/-! ### Section 2.4: Subdifferential Regularity, Existence & Uniqueness, and Stationarity -/

/-- For `F = f + h` with `f` `L`-smooth and `h` convex, `-\partial_C F(x)` is nonempty, closed,
convex, a Marchaud map with `\delta`-thickening upper hemicontinuity, and one-sided Lipschitz
`\langle g_x - g_y, x - y \rangle \le L \|x - y\|^2`. -/
theorem lemma2_3_clarkeGradSet_properties {L : ℝ} {f h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) (hh : ConvexOn ℝ Set.univ h) : (∀ x, (-clarkeGradSet (f + h) x).Nonempty ∧
        IsClosed (-clarkeGradSet (f + h) x) ∧ Convex ℝ (-clarkeGradSet (f + h) x)) ∧
      ODE.IsMarchaudMap (clarkeGradSet (f + h)) ∧
      ODE.IsMarchaudMap (fun x ↦ -clarkeGradSet (f + h) x) ∧
      (∀ x, ∀ δ > 0, ∃ ε > 0, ∀ u, ‖u - x‖ ≤ ε →
        (-clarkeGradSet (f + h) u) ⊆ Metric.thickening δ (-clarkeGradSet (f + h) x)) ∧
      (∀ x y, ∀ gx ∈ -clarkeGradSet (f + h) x, ∀ gy ∈ -clarkeGradSet (f + h) y,
          ⟪gx - gy, x - y⟫ ≤ L * ‖x - y‖ ^ 2) := by
  set F := f + h; obtain ⟨_, hF_wc, hcont_F⟩ := composite_wc_cont hf hh
  have hM : ODE.IsMarchaudMap (clarkeGradSet F) := ⟨fun x ↦
    NonsmoothOptimization.nonempty_clarkeGradSet_of_isLocallyLipschitzAt
      (hF_wc.isLocallyLipschitzAt hcont_F x),
    fun x ↦ NonsmoothOptimization.convex_clarkeGradSet F x,
    hasClosedGraph_clarkeGradSet_of_isWeaklyConvex hF_wc hcont_F,
    isLocallyBounded_clarkeGradSet_of_isWeaklyConvex hF_wc hcont_F⟩
  have hcl_neg : ODE.HasClosedGraphSetValued (fun x ↦ -clarkeGradSet F x) := by
    rw [ODE.hasClosedGraphSetValued_iff]
    convert (ODE.hasClosedGraphSetValued_iff.1 hM.hasClosedGraph).preimage
      (continuous_fst.prodMk continuous_snd.neg) using 1; ext p; simp [Set.mem_neg]
  have hM_neg : ODE.IsMarchaudMap (fun x ↦ -clarkeGradSet F x) := ⟨fun x ↦ (hM.nonempty x).neg,
    fun x ↦ (hM.convex x).neg, hcl_neg, fun x ↦ let ⟨U, hU, M, hUM⟩ := hM.isLocallyBounded x
      ⟨U, hU, M, fun y hy v hv ↦ by simpa using hUM y hy (-v) hv⟩⟩
  refine ⟨fun x ↦ ⟨hM_neg.nonempty x, hM_neg.isClosed_apply x, hM_neg.convex x⟩, hM, hM_neg,
    fun x δ hδ ↦ let ⟨r, hr, hsub⟩ := hM_neg.exists_delta_subset_thickening x hδ
      ⟨r / 2, half_pos hr, fun u hu ↦
        hsub u (by rw [dist_eq_norm]; exact hu.trans_lt (half_lt_self hr))⟩,
    fun x y gx hgx gy hgy ↦ ?_⟩
  rw [Set.mem_neg] at hgx hgy
  have hm := subdiff_convex_mono hh (mem_clarkeGradSet_sub_grad_of_composite hf hgx)
    (mem_clarkeGradSet_sub_grad_of_composite hf hgy)
  rw [show gx - gy = (∇ f y - ∇ f x) - ((-gx - ∇ f x) - (-gy - ∇ f y)) by abel, inner_sub_left]
  have hlip := hf.2 y x; rw [norm_sub_rev y x] at hlip
  nlinarith [real_inner_le_norm (∇ f y - ∇ f x) (x - y), norm_nonneg (x - y)]

/-- Counterexample showing un-thickened `\partial_C F(u) \subseteq \partial_C F(0)` fails for
`F(x) = \frac{1}{2} \|x\|_2^2` when `n \ge 1` (`[NeZero n]`). -/
theorem lemma2_3_strict_inclusion_counterexample [NeZero n] :
    let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    IsLSmooth 1 F ∧ ConvexOn ℝ Set.univ F ∧ (∀ z, 0 ≤ F z) ∧ ∀ ε > 0,
      ∃ u : EuclideanSpace ℝ (Fin n), ‖u - 0‖ ≤ ε ∧ ¬ (clarkeGradSet F u ⊆ clarkeGradSet F 0) := by
  let F : Eucl n → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  have hs : ∀ z, HasStrictFDerivAt F (InnerProductSpace.toDual ℝ (Eucl n) z) z := fun z ↦ by
    convert hasStrictFDerivAt_half_norm_sq 1 z using 1; ext w; simp
  have hg : ∀ z, ∇ F z = z := fun z ↦ by simpa using (hs z).hasFDerivAt.hasGradientAt.gradient
  have hsm : IsLSmooth 1 F :=
    ⟨fun z ↦ (hs z).differentiableAt, fun x y ↦ by rw [hg x, hg y, one_mul]⟩
  have hconv : ConvexOn ℝ Set.univ F := IsMuConvex.convexOn le_rfl fun x ↦ ⟨hsm.1 x, fun y ↦ by
    rw [hg x, zero_div, zero_mul, add_zero]; dsimp [F]
    nlinarith [show ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫ + ‖y - x‖ ^ 2 by
      (simpa [add_sub_cancel] using norm_add_sq_real x (y - x)), sq_nonneg ‖y - x‖]⟩
  refine ⟨hsm, hconv, fun z ↦ by positivity, fun ε hε ↦ ⟨EuclideanSpace.single 0 ε,
    by rw [sub_zero, norm_euclidean_single, abs_of_pos hε], fun hsub ↦ ?_⟩⟩
  have hm := hsub (by rw [(hs _).clarkeGradSet_eq_singleton]; exact mem_singleton _)
  rw [(hs 0).clarkeGradSet_eq_singleton, mem_singleton_iff] at hm
  have h00 := congrArg (fun z : Eucl n ↦ z 0) hm; simp [EuclideanSpace.single] at h00; linarith

/-- Canonical proximal flow trajectory started at `x₀`. -/
@[expose] def proxFlowTraj (L : ℝ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  TauCeti.eviFlow (-max L 0) (fun z ↦ (F z : EReal)) t.toNNReal x₀

/-- Definitional unfolding of `proxFlowTraj`. -/
theorem proxFlowTraj_def (L : ℝ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    proxFlowTraj L F x₀ t = TauCeti.eviFlow (-max L 0) (fun z ↦ (F z : EReal)) t.toNNReal x₀ := rfl

/-- At `t = 0`, `proxFlowTraj L F x₀ 0 = x₀`. -/
@[simp, grind =] theorem proxFlowTraj_zero (L : ℝ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : proxFlowTraj L F x₀ 0 = x₀ := by simp [proxFlowTraj_def]

/-- Right-derivative ODE solution concept for `\dot u(t) = proxFlowRHS F (u t)` on `[0, ∞)`. -/
@[expose] def IsProxFlowRightSol (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn u (Ici 0) ∧ ∀ t ≥ (0 : ℝ), HasDerivWithinAt u (proxFlowRHS F (u t)) (Ici t) t

/-- Characterization of `IsProxFlowRightSol`. -/
@[simp, grind =] theorem isProxFlowRightSol_iff {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} : IsProxFlowRightSol F u ↔
      ContinuousOn u (Ici 0) ∧ ∀ t ≥ (0 : ℝ), HasDerivWithinAt u (proxFlowRHS F (u t)) (Ici t) t :=
  Iff.rfl

/-- Carathéodory / AC a.e. solution concept for `\dot u(t) = proxFlowRHS F (u t)` on `[0, ∞)`. -/
@[expose] def IsProxFlowAESol (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn u (Ici 0) ∧ (∀ T > (0 : ℝ), ODE.IsAbsolutelyContinuousOn u 0 T) ∧
    (∀ T > (0 : ℝ), ∀ᵐ t ∂(volume.restrict (Icc 0 T)), HasDerivAt u (proxFlowRHS F (u t)) t)

/-- Characterization of `IsProxFlowAESol`. -/
@[simp, grind =] theorem isProxFlowAESol_iff {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} : IsProxFlowAESol F u ↔
      ContinuousOn u (Ici 0) ∧ (∀ T > (0 : ℝ), ODE.IsAbsolutelyContinuousOn u 0 T) ∧
        (∀ T > (0 : ℝ), ∀ᵐ t ∂(volume.restrict (Icc 0 T)), HasDerivAt u (proxFlowRHS F (u t)) t) :=
  Iff.rfl

private lemma right_deriv_norm_sq_half_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v u : ℝ → E} {gv gu : E} {t : ℝ} (hv : HasDerivWithinAt v gv (Ici t) t)
    (hu : HasDerivWithinAt u gu (Ici t) t) :
    HasDerivWithinAt (fun s ↦ ‖v s - u s‖ ^ 2 / 2) ⟪v t - u t, gv - gu⟫ (Ici t) t := by
  have hsq : HasDerivWithinAt (fun s ↦ ‖v s - u s‖ ^ 2) (2 * ⟪v t - u t, gv - gu⟫) (Ici t) t := by
    have h := (hv.sub hu).inner ℝ (hv.sub hu)
    convert h using 1; · ext s; simp
    · simp [real_inner_comm, two_mul]
  simpa using (hsq.div_const 2).congr_deriv (by ring)

private lemma composite_descendingSlope_eq_norm {L : ℝ} {f h : Eucl n → ℝ}
    (hf : IsLSmooth L f) (hh : ConvexOn ℝ Set.univ h) (x : Eucl n) :
    TauCeti.descendingSlope (fun z ↦ ((f + h) z : EReal)) x =
      ENNReal.ofReal ‖clarkeMinGrad (f + h) x‖ := by
  set L₀ := max L 0; obtain ⟨_, hF_wc, hcont_F⟩ := composite_wc_cont hf hh
  rw [TauCeti.descendingSlope_eq_ofReal_norm_minimalSubgradient (lam := -L₀)
    (TauCeti.isProper_coe (f + h)) (continuous_coe_real_ereal.comp hcont_F).lowerSemicontinuous
    hF_wc.geodesicallyConvex (nonempty_strongSubdiff_of_weaklyConvex hF_wc hcont_F x),
    ← clarkeMinGrad_eq_minimalSubgradient hF_wc hcont_F x]

private lemma proxFlowTraj_rightSol {L : ℝ} {f h : Eucl n → ℝ}
    (hf : IsLSmooth L f) (hh : ConvexOn ℝ Set.univ h) (x₀ : Eucl n) :
    let F := f + h; let u := proxFlowTraj L F x₀
    TauCeti.IsEVISolution (-max L 0) (fun z ↦ (F z : EReal)) u ∧ IsProxFlowRightSol F u := by
  set F := f + h; set L₀ := max L 0; have hL₀_nn : 0 ≤ L₀ := le_max_right L 0
  obtain ⟨_, hF_wc, hcont_F⟩ := composite_wc_cont hf hh
  set φ : Eucl n → EReal := fun z ↦ (F z : EReal); set u := proxFlowTraj L F x₀
  have hlsc : LowerSemicontinuous φ := (continuous_coe_real_ereal.comp hcont_F).lowerSemicontinuous
  have hupr : TauCeti.HasUniformPenalizedResolvent (-L₀) ⟨(L₀ + 1)⁻¹, by positivity⟩ φ :=
    hF_wc.geodesicallyConvex.hasUniformPenalizedResolvent
      (show (0 : ℝ≥0) < ⟨(L₀ + 1)⁻¹, by positivity⟩ by change (0 : ℝ) < (L₀ + 1)⁻¹; positivity)
      (TauCeti.isProper_coe F) hlsc fun τ hτ x _ ↦ ⟨TauCeti.proximalMap φ τ x,
        NonsmoothOptimization.proximalMap_mem_moreauYosidaResolvent_of_isWeaklyConvex hF_wc hcont_F
          hτ.1 (sub_pos.2 (lt_of_lt_inv_add_one hL₀_nn hτ.1 hτ.2)) x⟩
  have hu_sol : TauCeti.IsEVISolution (-L₀) φ u := TauCeti.isEVISolution_eviFlow
    (hupr.eviDomain_eq_closure ▸ subset_closure (EReal.coe_ne_top _))
  refine ⟨hu_sol, hu_sol.continuousOn, fun t ht ↦ ?_⟩
  set x := u t; set w₀ := clarkeMinGrad F x; have hS_eq := composite_descendingSlope_eq_norm hf hh x
  set q : ℝ → Eucl n := fun s ↦ s⁻¹ • (u (t + s) - x)
  have hq_bd : ∀ s ∈ Ioo (0 : ℝ) ((L₀ + 1)⁻¹), ‖q s‖ ≤ ‖w₀‖ / (1 + (-L₀) * s / 2) := fun s hs ↦ by
    have hd := hF_wc.geodesicallyConvex.dist_add_le_of_isEVISolution hlsc hu_sol ht hs.1
      (EReal.coe_ne_top _) (by rw [hS_eq]; exact ENNReal.ofReal_ne_top)
      (by have := lt_of_lt_inv_add_one hL₀_nn hs.1 hs.2; linarith)
    rw [hS_eq, ENNReal.toReal_ofReal (norm_nonneg _), dist_eq_norm, norm_sub_rev] at hd
    simp only [q, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.1.le)]
    rwa [← mul_le_mul_iff_right₀ hs.1, ← mul_assoc, mul_inv_cancel₀ hs.1.ne', one_mul, mul_comm]
  have hbd_ev : ∀ᶠ s in 𝓝[>] 0, ‖q s‖ ≤ 2 * ‖w₀‖ := eventually_of_mem
    (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (L₀ + 1)⁻¹)) fun s hs ↦ by
      have hs1 := lt_of_lt_inv_add_one hL₀_nn hs.1 hs.2
      exact (hq_bd s hs).trans ((div_le_iff₀ (by linarith)).2 (by nlinarith [norm_nonneg w₀]))
  have hq_lim : Tendsto q (𝓝[>] 0) (𝓝 (-w₀)) := by
    refine tendsto_of_eventually_norm_le_of_subseq_eq hbd_ev fun ss q_star hss hq_sub ↦ ?_
    have hss0 := (tendsto_nhdsWithin_iff.1 hss).1
    have hss_mem := hss.eventually (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < (L₀ + 1)⁻¹))
    have hnorm_qstar : ‖-q_star‖ ≤ ‖w₀‖ := by
      have hlim : Tendsto (fun k ↦ ‖w₀‖ / (1 + (-L₀) * ss k / 2)) atTop
          (𝓝 (‖w₀‖ / (1 + (-L₀) * 0 / 2))) := (tendsto_const_nhds.div (tendsto_const_nhds.add
        ((tendsto_const_nhds.mul hss0).div_const 2)) (by norm_num))
      rw [norm_neg]; exact le_of_tendsto_of_tendsto hq_sub.norm (by simpa using hlim)
        (hss_mem.mono fun _ hk ↦ hq_bd _ hk)
    have hmem_qstar : -q_star ∈ clarkeGradSet F x := by
      rw [NonsmoothOptimization.clarkeGradSet_eq_strongSubdifferential_of_isWeaklyConvex
        hF_wc hcont_F x, TauCeti.mem_strongSubdifferential_iff]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      let lhs : ℝ → ℝ := fun k ↦ Real.exp (-L₀ * k) * (⟪x - y, q k⟫ + (k / 2) * ‖q k‖ ^ 2) +
        ((Real.exp (-L₀ * k) - 1) / k) * (‖x - y‖ ^ 2 / 2)
      have hevi_step : ∀ᶠ k in atTop, lhs (ss k) ≤
          ((∫ r in (0 : ℝ)..(ss k), Real.exp (-L₀ * r)) / ss k) * (F y - F (u (t + ss k))) := by
        filter_upwards [hss_mem] with k hk; set s := ss k
        have hint := hu_sol.exp_mul_dist_sq_sub_le hlsc (y := y) ht (le_add_of_nonneg_right hk.1.le)
          (c := F y - F (u (t + s))) (by simp only [φ, EReal.coe_sub, le_refl])
        have hsq : dist (u (t + s)) y ^ 2 =
            ‖x - y‖ ^ 2 + 2 * s * ⟪x - y, q s⟫ + s ^ 2 * ‖q s‖ ^ 2 := by
          rw [dist_eq_norm, show u (t + s) - y = (x - y) + s • q s by
            simp only [q, smul_inv_smul₀ hk.1.ne']; abel, norm_add_sq_real, real_inner_smul_right,
            norm_smul, Real.norm_of_nonneg hk.1.le]; ring
        rw [add_sub_cancel_left, show Real.exp (-L₀ * s) * (dist (u (t + s)) y ^ 2 / 2) -
            dist x y ^ 2 / 2 = s * lhs s by
          dsimp only [lhs]; rw [hsq, dist_eq_norm]; field_simp [hk.1.ne']; ring] at hint
        have hd := div_le_div_of_nonneg_right hint hk.1.le
        rwa [mul_div_cancel_left₀ _ hk.1.ne', mul_div_right_comm] at hd
      obtain ⟨h_exp, h_slope_exp, h_int⟩ := tendsto_evi_kernel_limits hss
      have hu_t : Tendsto (fun k ↦ u (t + ss k)) atTop (𝓝 x) := (hu_sol.continuousOn t
        ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          (fun k ↦ t + ss k) (by simpa using tendsto_const_nhds.add hss0)
          (hss_mem.mono fun k hk ↦ mem_Ici.2 (add_nonneg ht hk.1.le)))
      have hLHS_lim : Tendsto (fun k ↦ lhs (ss k)) atTop
          (𝓝 (⟪x - y, q_star⟫ + (-L₀) * (‖x - y‖ ^ 2 / 2))) := by
        simpa [lhs] using (h_exp.mul (((tendsto_const_nhds (x := x - y)).inner hq_sub).add
          ((hss0.div_const 2).mul (hq_sub.norm.pow 2)))).add (h_slope_exp.mul tendsto_const_nhds)
      have hRHS_lim : Tendsto (fun k ↦ ((∫ r in (0 : ℝ)..(ss k), Real.exp (-L₀ * r)) / ss k) *
          (F y - F (u (t + ss k)))) atTop (𝓝 (F y - F x)) := by
        simpa [F] using h_int.mul (tendsto_const_nhds.sub (hcont_F.continuousAt.tendsto.comp hu_t))
      have hlim_le := le_of_tendsto_of_tendsto hLHS_lim hRHS_lim hevi_step
      rw [show ⟪x - y, q_star⟫ = ⟪-q_star, y - x⟫ by (rw [inner_neg_left, real_inner_comm,
        show y - x = -(x - y) by abel, inner_neg_right, neg_neg]), norm_sub_rev x y] at hlim_le
      linarith
    rw [← neg_neg q_star, (eq_clarkeMinGrad_iff hF_wc hcont_F).2
      ⟨hmem_qstar, fun v hv ↦ hnorm_qstar.trans (norm_clarkeMinGrad_le hF_wc hcont_F hv)⟩]
  rw [hasDerivWithinAt_iff_tendsto_slope, show Ici t \ {t} = Ioi t from (by
    ext s; simp [lt_iff_le_and_ne])]
  refine (hq_lim.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
    simpa [sub_self] using ((continuous_sub_right t).tendsto t).mono_left nhdsWithin_le_nhds)
    (eventually_of_mem self_mem_nhdsWithin fun s (hs : t < s) ↦ sub_pos.2 hs))).congr'
    (eventually_nhdsWithin_of_forall fun s _ ↦ by
      simp [q, u, x, slope_def_module, show ∀ z : ℝ, t + (z - t) = z from fun z ↦ by ring])

private lemma eq_of_half_norm_sq_le_zero {E : Type*} [NormedAddCommGroup E] {x y : E}
    (h : (1 / 2 : ℝ) * ‖x - y‖ ^ 2 ≤ 0) : x = y :=
  sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg (x - y)]) (norm_nonneg _)))

private lemma proxFlowTraj_lipschitzOn {L : ℝ} {f h : Eucl n → ℝ}
    (hf : IsLSmooth L f) (hh : ConvexOn ℝ Set.univ h) (x₀ : Eucl n) (T : ℝ) :
    ∃ M : ℝ≥0, LipschitzOnWith M (proxFlowTraj L (f + h) x₀) (Icc 0 T) := by
  set F := f + h; set L₀ := max L 0; have hL₀_nn : 0 ≤ L₀ := le_max_right L 0
  obtain ⟨_, hF_wc, hcont_F⟩ := composite_wc_cont hf hh
  set φ : Eucl n → EReal := fun z ↦ (F z : EReal); set u := proxFlowTraj L F x₀
  have hlsc : LowerSemicontinuous φ := (continuous_coe_real_ereal.comp hcont_F).lowerSemicontinuous
  have hu_sol := (proxFlowTraj_rightSol hf hh x₀).1
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn
    (hu_sol.continuousOn.mono Icc_subset_Ici_self)).isBounded.exists_norm_le
  set S₀ := (TauCeti.descendingSlope φ (u 0)).toReal; set δ := (L₀ + 1)⁻¹
  set M : ℝ := max (2 * Real.exp (L₀ * T) * S₀) (2 * max C 0 / δ)
  have hle : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → dist (u a) (u b) ≤ M * (b - a) := by
    intro a ha b hb hab; rcases eq_or_lt_of_le hab with rfl | hlt; · simp
    by_cases hsmall : b - a < δ
    · have hlt_inv := lt_of_lt_inv_add_one hL₀_nn (sub_pos.2 hlt) hsmall
      have h1 := hF_wc.geodesicallyConvex.dist_add_le_of_isEVISolution hlsc hu_sol le_rfl
        (sub_pos.2 hlt) (EReal.coe_ne_top _) (by
          rw [composite_descendingSlope_eq_norm hf hh (u 0)]; exact ENNReal.ofReal_ne_top)
        (by linarith)
      rw [zero_add] at h1
      have hdiv : S₀ / (1 + (-L₀) * (b - a) / 2) ≤ 2 * S₀ := (div_le_iff₀ (by linarith)).2
        (by nlinarith [ENNReal.toReal_nonneg (a := TauCeti.descendingSlope φ (u 0))])
      have hcontr := hu_sol.dist_le (hu_sol.comp_add_const (sub_nonneg.2 hab)) hlsc ha.1
      simp only [zero_add, neg_mul, neg_neg, show a + (b - a) = b by ring] at hcontr
      refine (hcontr.trans (mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ha.2 hL₀_nn))
        (h1.trans (mul_le_mul_of_nonneg_right hdiv (sub_nonneg.2 hab))) dist_nonneg
        (Real.exp_pos _).le)).trans ?_
      simpa [M, L₀, mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_right
        (le_max_left (2 * Real.exp (L₀ * T) * S₀) (2 * max C 0 / δ)) (sub_nonneg.2 hab)
    · push Not at hsmall
      have hd : dist (u a) (u b) ≤ (2 * max C 0 / δ) * δ := by
        rw [show (2 * max C 0 / δ) * δ = 2 * max C 0 by field_simp [(by positivity : 0 < δ).ne'],
          dist_eq_norm]
        exact (norm_sub_le (u a) (u b)).trans (by
          linarith [(hC (u a) (mem_image_of_mem u ha)).trans (le_max_left C 0),
            (hC (u b) (mem_image_of_mem u hb)).trans (le_max_left C 0)])
      exact hd.trans ((mul_le_mul_of_nonneg_left hsmall (by positivity)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.2 hab)))
  refine ⟨⟨M, le_trans (by positivity) (le_max_right _ _)⟩,
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  change dist (u a) (u b) ≤ M * dist a b; rcases le_total a b with hab | hba
  · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]; exact hle a ha b hb hab
  · rw [dist_comm (u a) (u b), Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hba)]
    exact hle b hb a ha hba

/-- Existence and uniqueness of global proximal flow solutions: for `F = f + h` with `f` `L`-smooth
and `h` convex, `proxFlowTraj L F x₀` is an `EVI_{-max L 0}` solution, global differential
inclusion solution, strong subdifferential gradient curve, global right-derivative solution, and
global AC/Carathéodory solution, and is unique in both senses. -/
theorem proximalFlow_existsUnique {L : ℝ} {f h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) (hh : ConvexOn ℝ Set.univ h) (x₀ : EuclideanSpace ℝ (Fin n)) :
    let F := f + h; let u := proxFlowTraj L F x₀
    u 0 = x₀ ∧ TauCeti.IsEVISolution (-max L 0) (fun z ↦ (F z : EReal)) u ∧
      IsProxFlowRightSol F u ∧ IsProxFlowAESol F u ∧ ODE.IsDiffInclusionSol (clarkeGradSet F) u ∧
      TauCeti.IsSubdifferentialGradientCurve (-max L 0) (fun z ↦ (F z : EReal)) u ∧
      (∀ v : ℝ → EuclideanSpace ℝ (Fin n), v 0 = x₀ →
        ODE.IsDiffInclusionSol (clarkeGradSet F) v → ∀ t ≥ 0, v t = u t) ∧
      (∀ v : ℝ → EuclideanSpace ℝ (Fin n), v 0 = x₀ → IsProxFlowRightSol F v →
        ∀ t ≥ 0, v t = u t) := by
  set F := f + h; set L₀ := max L 0; obtain ⟨hf₀, hF_wc, hcont_F⟩ := composite_wc_cont hf hh
  set φ : Eucl n → EReal := fun z ↦ (F z : EReal); set u := proxFlowTraj L F x₀
  obtain ⟨hu_sol, hu_right⟩ := proxFlowTraj_rightSol hf hh x₀; have hu_0 : u 0 = x₀ := by simp [u]
  have hu_ac_ae : ∀ T > (0 : ℝ), ∃ v : ℝ → Eucl n, IntervalIntegrable v volume 0 T ∧
      (∀ t ∈ Icc 0 T, u t = u 0 + ∫ s in (0 : ℝ)..t, v s) ∧ (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        HasDerivAt u (proxFlowRHS F (u t)) t ∧ v t = proxFlowRHS F (u t)) := fun T hT ↦ by
    obtain ⟨M, hM⟩ := proxFlowTraj_lipschitzOn hf hh x₀ T
    obtain ⟨v, hv_int, hrep, hae⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn hT.le hM
    refine ⟨v, hv_int, hrep, ?_⟩
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
    have hv := (uniqueDiffWithinAt_Ici t).eq_deriv (Ici t) ht.1.hasDerivWithinAt
      (hu_right.2 t htmem.1); exact ⟨hv ▸ ht.1, hv⟩
  have hu_ae : IsProxFlowAESol F u := ⟨hu_sol.continuousOn, fun T hT ↦
    (hu_ac_ae T hT).imp fun _ h ↦ ⟨h.1, h.2.1⟩, fun T hT ↦
      (hu_ac_ae T hT).choose_spec.2.2.mono fun _ h ↦ h.1⟩
  have hu_di : ODE.IsDiffInclusionSol (clarkeGradSet F) u := ⟨hu_sol.continuousOn, fun T hT ↦
    (hu_ac_ae T hT).imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2.mono fun t ht ↦ by
      have hm := proxFlowRHS_mem_neg_clarkeGradSet hf hh (u t); rwa [Set.mem_neg, ← ht.2] at hm⟩⟩
  have hu_subdiff : TauCeti.IsSubdifferentialGradientCurve (-L₀) φ u := by
    rw [TauCeti.isSubdifferentialGradientCurve_def]
    refine ⟨hu_sol.continuousOn, fun a b ha hab ↦ ((proxFlowTraj_lipschitzOn hf hh x₀
      b).choose_spec.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc_left ha.le)
      ).absolutelyContinuousOnInterval, fun t _ ↦ ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ?_⟩
    have hae_int : ∀ k : ℕ, ∀ᵐ t, t ∈ Icc (0 : ℝ) ((k : ℝ) + 1) → ∃ v, HasDerivAt u v t ∧
        -v ∈ TauCeti.strongSubdifferential (-L₀) φ (u t) := fun k ↦
      ((ae_restrict_iff' measurableSet_Icc).mp (hu_ae.2.2 ((k : ℝ) + 1) (by positivity))).mono
        fun t ht hm ↦ ⟨proxFlowRHS F (u t), ht hm, by
          rw [← NonsmoothOptimization.clarkeGradSet_eq_strongSubdifferential_of_isWeaklyConvex
            hF_wc hcont_F]; exact Set.mem_neg.1 (proxFlowRHS_mem_neg_clarkeGradSet hf hh (u t))⟩
    filter_upwards [ae_all_iff.2 hae_int] with t ht ht_pos
    obtain ⟨k, _⟩ := exists_nat_ge t; exact ht k ⟨ht_pos.le, by linarith⟩
  have hmono := (lemma2_3_clarkeGradSet_properties hf₀ hh).2.2.2.2
  have huniq_di : ∀ v : ℝ → Eucl n, v 0 = x₀ → ODE.IsDiffInclusionSol (clarkeGradSet F) v →
      ∀ t ≥ 0, v t = u t := fun v hv0 hv_di t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos; · rw [hv0, hu_0]
    obtain ⟨wv, hwv_int, hrep_v, hae_v⟩ := hv_di.2 t ht_pos
    obtain ⟨wu, hwu_int, hrep_u, hae_u⟩ := hu_di.2 t ht_pos
    have hdiff_rep : ∀ s ∈ Icc (0 : ℝ) t, v s - u s = (v 0 - u 0) + ∫ r in (0 : ℝ)..s,
        (wv r - wu r) := fun s hs ↦ by
      have hs_sub : uIcc 0 s ⊆ uIcc 0 t := by
        rw [uIcc_of_le hs.1, uIcc_of_le ht_pos.le]; exact Icc_subset_Icc_right hs.2
      rw [hrep_v s hs, hrep_u s hs, intervalIntegral.integral_sub (hwv_int.mono_set hs_sub)
        (hwu_int.mono_set hs_sub)]; abel
    have hderiv_le : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), deriv (fun r ↦ (1 / 2 : ℝ) *
        ‖v r - u r‖ ^ 2) s ≤ (2 * L₀) * ((1 / 2 : ℝ) * ‖v s - u s‖ ^ 2) := by
      filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt ht_pos.le (hwv_int.sub hwu_int)
        hdiff_rep, hae_v, hae_u] with s hs_d hvs hus
      have hsq : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * ‖v r - u r‖ ^ 2) ⟪v s - u s, wv s - wu s⟫ s :=
        by convert (hs_d.inner ℝ hs_d).const_mul (1 / 2 : ℝ) using 1; · ext r; simp
           · rw [real_inner_comm (wv s - wu s)]; ring
      rw [hsq.deriv]; linarith [hmono (v s) (u s) (wv s) (by simpa [Set.mem_neg] using hvs)
        (wu s) (by simpa [Set.mem_neg] using hus), real_inner_comm (v s - u s) (wv s - wu s)]
    have hgron := ODE.le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le (ρ := -(2 * L₀))
      ht_pos.le (ODE.norm_sq_sub_eq_intervalIntegral ht_pos.le (hwv_int.sub hwu_int) hdiff_rep).1
      (by simpa only [neg_neg] using hderiv_le)
    rw [hv0, hu_0, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul] at hgron
    exact eq_of_half_norm_sq_le_zero hgron
  have huniq_right : ∀ v : ℝ → Eucl n, v 0 = x₀ → IsProxFlowRightSol F v → ∀ t ≥ 0, v t = u t :=
    fun v hv0 hv_right t ht ↦ by
      set φd : ℝ → ℝ := fun s ↦ ‖v s - u s‖ ^ 2 / 2
      have hgron := le_gronwallBound_of_liminf_deriv_right_le (f := φd)
        (f' := fun s ↦ (2 * L₀) * φd s) (δ := 0) (K := 2 * L₀) (ε := 0)
        ((((hv_right.1.sub hu_right.1).mono Icc_subset_Ici_self).norm.pow 2).div_const 2)
        (fun s hs r hr ↦ by
          have htend := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi s) (fun h : s ∈ Ioi s ↦
            lt_irrefl s h)).1 ((right_deriv_norm_sq_half_le (hv_right.2 s hs.1)
              (hu_right.2 s hs.1)).mono Ioi_subset_Ici_self)
          refine (htend.eventually (gt_mem_nhds ?_)).frequently.mono fun z hz ↦ by
            rwa [slope_def_field, div_eq_inv_mul] at hz
          dsimp only [φd] at hr; linarith [hmono (v s) (u s) (proxFlowRHS F (v s))
            (proxFlowRHS_mem_neg_clarkeGradSet hf₀ hh (v s)) (proxFlowRHS F (u s))
            (proxFlowRHS_mem_neg_clarkeGradSet hf₀ hh (u s)), real_inner_comm (v s - u s)
            (proxFlowRHS F (v s) - proxFlowRHS F (u s))])
        (by simp [φd, hv0, hu_0]) (fun _ _ ↦ by rw [add_zero]) t ⟨ht, le_rfl⟩
      rw [gronwallBound_ε0, zero_mul] at hgron
      exact eq_of_half_norm_sq_le_zero (by dsimp only [φd] at hgron; linarith)
  exact ⟨hu_0, hu_sol, hu_right, hu_ae, hu_di, hu_subdiff, huniq_di, huniq_right⟩

/-- A stationary point of the proximal flow ODE is Clarke stationary for `F`. -/
theorem theorem2_5_stationary {L : ℝ} {f h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) (hh : ConvexOn ℝ Set.univ h) {x_star : EuclideanSpace ℝ (Fin n)}
    (hstat : proxFlowRHS (f + h) x_star = 0) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ clarkeGradSet (f + h) x_star := by
  have hm := proxFlowRHS_mem_neg_clarkeGradSet hf hh x_star
  rwa [hstat, Set.mem_neg, neg_zero] at hm

/-- Complete stationarity equivalence: `proxFlowRHS F x_star = 0`, `0 ∈ ∂_C F(x_star)`,
constant trajectory `t ↦ x_star`, and `proxOp F β x_star = x_star` (`L * β < 1`) are equivalent. -/
theorem proximalFlow_stationary_iff {L : ℝ} {f h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) (hh : ConvexOn ℝ Set.univ h) (x_star : EuclideanSpace ℝ (Fin n)) :
    (proxFlowRHS (f + h) x_star = 0 ↔
      (0 : EuclideanSpace ℝ (Fin n)) ∈ clarkeGradSet (f + h) x_star) ∧
    (proxFlowRHS (f + h) x_star = 0 ↔ ∀ t ≥ (0 : ℝ), proxFlowTraj L (f + h) x_star t = x_star) ∧
    (∀ β : ℝ, 0 < β → L * β < 1 →
      (proxOp (f + h) β x_star = x_star ↔ proxFlowRHS (f + h) x_star = 0)) := by
  set F := f + h; obtain ⟨_, hF_wc, hcont_F⟩ := composite_wc_cont hf hh
  have h1 : proxFlowRHS F x_star = 0 ↔ (0 : Eucl n) ∈ clarkeGradSet F x_star :=
    ⟨theorem2_5_stationary hf hh, fun h0 ↦ (by
      rw [proxFlowRHS_def, neg_eq_zero]
      exact norm_eq_zero.1 (le_antisymm (by simpa using norm_clarkeMinGrad_le hF_wc hcont_F h0)
        (norm_nonneg _)))⟩
  refine ⟨h1, ⟨fun hstat t ht ↦ ((proximalFlow_existsUnique hf hh x_star).2.2.2.2.2.2.2
      (fun _ ↦ x_star) rfl ⟨continuousOn_const, fun _ _ ↦ by
        rw [hstat]; exact hasDerivWithinAt_const _ _ _⟩ t ht).symm,
    fun hfix ↦ (uniqueDiffWithinAt_Ici 0).eq_deriv (Ici 0) (by
      simpa using (proximalFlow_existsUnique hf hh x_star).2.2.1.2 0 le_rfl)
      ((hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) x_star).congr
        (fun t (ht : 0 ≤ t) ↦ hfix t ht) (by simp))⟩, fun β hβ hLβ ↦ by
      rw [proxOp_def, NonsmoothOptimization.proximalMap_eq_self_iff_zero_mem_clarkeGradSet
        (composite_isWeaklyConvex hf hh) hcont_F (Real.toNNReal_pos.2 hβ)
        (by rw [Real.coe_toNNReal β hβ.le]; linarith), h1]⟩

/-! ### Benchmark Examples -/

private lemma proxOp_eq_of_isMin {F : Eucl n → ℝ}
    (hwc : NonsmoothOptimization.IsWeaklyConvex 0 F) (hcont : Continuous F)
    {β : ℝ} (hβ : 0 < β) {x p : Eucl n}
    (hm : ∀ z, F p + ‖x - p‖ ^ 2 / (2 * β) ≤ F z + ‖x - z‖ ^ 2 / (2 * β)) : proxOp F β x = p := by
  have hγ := Real.toNNReal_pos.2 hβ; rw [proxOp_def, eq_comm]
  refine (NonsmoothOptimization.existsUnique_mem_moreauYosidaResolvent_of_isWeaklyConvex hwc hcont
    hγ (by simp) x).unique (TauCeti.mem_moreauYosidaResolvent_iff_isMinOn.2
      (isMinOn_univ_iff.2 fun z ↦ ?_))
    (NonsmoothOptimization.proximalMap_mem_moreauYosidaResolvent_of_isWeaklyConvex hwc hcont hγ
      (by simp) x)
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div
    hγ, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal β hβ.le, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]; exact hm z

/-- Smooth minimization: for `L`-smooth `F`, `proxFlowRHS F x = -∇ F x` and
`proxOp F \beta x = x - \beta \nabla F(x) + o(\beta)` as `\beta \to 0^+`. -/
theorem example1_smooth {L : ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsLSmooth L F)
    (x : EuclideanSpace ℝ (Fin n)) : proxFlowRHS F x = -∇ F x ∧
      Tendsto (fun β : ℝ ↦ β⁻¹ • (proxOp F β x - x)) (𝓝[>] 0) (𝓝 (-∇ F x)) ∧
      (fun β : ℝ ↦ proxOp F β x - (x - β • ∇ F x)) =o[𝓝[>] 0] fun β : ℝ ↦ β := by
  have hcl := (hF.hasStrictFDerivAt x).clarkeGradSet_eq_singleton
  have hrhs : proxFlowRHS F x = -∇ F x := by rw [proxFlowRHS_def, ← ((eq_clarkeMinGrad_iff
    hF.isWeaklyConvex hF.continuous).2 ⟨hcl ▸ mem_singleton _,
      fun v hv ↦ by rw [hcl, mem_singleton_iff] at hv; rw [hv]⟩)]
  have htend : Tendsto (fun β : ℝ ↦ β⁻¹ • (proxOp F β x - x)) (𝓝[>] 0) (𝓝 (-∇ F x)) := by
    have h0 := tendsto_proxOp_sub_div_proxFlowRHS hF (convexOn_const 0 convex_univ) x
    change Tendsto (fun β : ℝ ↦ β⁻¹ • (proxOp (F + (0 : Eucl n → ℝ)) β x - x)) (𝓝[>] 0)
      (𝓝 (proxFlowRHS (F + (0 : Eucl n → ℝ)) x)) at h0
    rwa [← show F = F + (0 : Eucl n → ℝ) from (by ext z; simp), hrhs] at h0
  refine ⟨hrhs, htend, Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_⟩
  filter_upwards [self_mem_nhdsWithin, (by simpa using (htend.add (tendsto_const_nhds
    (x := ∇ F x))).norm : Tendsto (fun β : ℝ ↦ ‖β⁻¹ • (proxOp F β x - x) + ∇ F x‖)
      (𝓝[>] 0) (𝓝 0)).eventually (gt_mem_nhds hc)] with β (hβ : 0 < β) hlt
  rw [show proxOp F β x - (x - β • ∇ F x) = β • (β⁻¹ • (proxOp F β x - x) + ∇ F x) by
    (rw [smul_add, smul_inv_smul₀ hβ.ne']; abel), norm_smul, Real.norm_of_nonneg hβ.le]
  exact (mul_le_mul_of_nonneg_left hlt.le hβ.le).trans_eq (mul_comm _ _)

/-- Continuous linear equivalence inverting `I + \beta Q` for PSD `Q` and `\beta \ge 0`. -/
@[expose] def quadResolventEquiv (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ_psd : ∀ x, 0 ≤ ⟪x, Q x⟫) {β : ℝ} (hβ : 0 ≤ β) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let T := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + β • Q
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun x hx ↦ by
    have hge : ‖x‖ ^ 2 ≤ ⟪x, T x⟫ := by
      simp only [T, add_apply, ContinuousLinearMap.id_apply, smul_apply, inner_add_right,
        real_inner_self_eq_norm_sq, real_inner_smul_right]; linarith [mul_nonneg hβ (hQ_psd x)]
    rw [hx, inner_zero_right] at hge
    exact norm_eq_zero.1 (le_antisymm (by nlinarith) (norm_nonneg _))
  (LinearEquiv.ofBijective T.toLinearMap
    ⟨hinj, T.toLinearMap.surjective_of_injective hinj⟩).toContinuousLinearEquiv

/-- Quadratic objective `F(x) = \frac{1}{2} \langle x, Q x \rangle + \langle q, x \rangle + c`
(`Q` symmetric PSD): explicit proximal resolvent and gradient-flow limit. -/
theorem example2_quadratic (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ_symm : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q v⟫) (hQ_psd : ∀ x, 0 ≤ ⟪x, Q x⟫)
    (q : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    let F : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 / 2 : ℝ) * ⟪x, Q x⟫ + ⟪q, x⟫ + c
    IsLSmooth ‖Q‖ F ∧ (∀ x, ∇ F x = Q x + q) ∧
      (∀ (β : ℝ) (hβ : 0 < β) (x : EuclideanSpace ℝ (Fin n)),
        proxOp F β x = (quadResolventEquiv Q hQ_psd hβ.le).symm (x - β • q)) ∧
      (∀ x, proxFlowRHS F x = -(Q x + q)) ∧
      (∀ x, Tendsto (fun β : ℝ ↦ β⁻¹ • (proxOp F β x - x)) (𝓝[>] 0) (𝓝 (-(Q x + q)))) := by
  let F : Eucl n → ℝ := fun x ↦ (1 / 2 : ℝ) * ⟪x, Q x⟫ + ⟪q, x⟫ + c
  have hgrad : ∀ x, HasGradientAt F (Q x + q) x := fun x ↦ by
    have hin : HasFDerivAt (fun z ↦ ⟪z, Q z⟫) (InnerProductSpace.toDual ℝ (Eucl n) (2 • Q x)) x :=
      ((hasFDerivAt_id x).inner ℝ Q.hasFDerivAt).congr_fderiv (by
        ext v; simp only [two_smul, InnerProductSpace.toDual_apply_apply, fderivInnerCLM_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, id_eq, inner_add_left]
        change ⟪x, Q v⟫ + ⟪v, Q x⟫ = ⟪Q x, v⟫ + ⟪Q x, v⟫; rw [← hQ_symm x v, real_inner_comm v])
    rw [hasGradientAt_iff_hasFDerivAt]; exact (((hin.const_mul (1 / 2 : ℝ)).add
      (innerSL ℝ q).hasFDerivAt).add (hasFDerivAt_const c x)).congr_fderiv
      (by ext v; simp [InnerProductSpace.toDual_apply_apply, two_smul]; ring)
  have hsm : IsLSmooth ‖Q‖ F := ⟨fun x ↦ (hgrad x).differentiableAt, fun x y ↦ by
    rw [(hgrad x).gradient, (hgrad y).gradient, add_sub_add_right_eq_sub, ← map_sub]
    exact Q.le_opNorm (x - y)⟩
  have hF_diff : ∀ a b, F b - F a - ⟪Q a + q, b - a⟫ = (1 / 2 : ℝ) * ⟪b - a, Q (b - a)⟫ :=
    fun a b ↦ by dsimp only [F]; simp only [map_sub, inner_add_left, inner_sub_left,
      inner_sub_right]; rw [real_inner_comm b (Q a), ← hQ_symm a b, hQ_symm a a,
      real_inner_comm (Q a) b]; ring
  have hconv : ConvexOn ℝ Set.univ F := (IsMuConvex.convexOn le_rfl) fun x ↦ ⟨hsm.1 x, fun y ↦ by
    rw [(hgrad x).gradient, zero_div, zero_mul, add_zero]; linarith [hF_diff x y, hQ_psd (y - x)]⟩
  refine ⟨hsm, fun x ↦ (hgrad x).gradient, fun β hβ x ↦ proxOp_eq_of_isMin
    (hconv.isWeaklyConvexOn le_rfl) hsm.continuous hβ fun z ↦ ?_,
    fun x ↦ by rw [(example1_smooth hsm x).1, (hgrad x).gradient],
    fun x ↦ by rw [← (hgrad x).gradient]; exact (example1_smooth hsm x).2.1⟩
  set p := (quadResolventEquiv Q hQ_psd hβ.le).symm (x - β • q)
  have hp : p + β • Q p = x - β • q := (quadResolventEquiv Q hQ_psd hβ.le).apply_symm_apply _
  have hxp : x - p = β • (Q p + q) := by
    rw [show x - p = (p + β • Q p + β • q) - p by rw [hp, sub_add_cancel], smul_add]; abel
  have hn : ‖x - z‖ ^ 2 - ‖x - p‖ ^ 2 = -2 * β * ⟪Q p + q, z - p⟫ + ‖z - p‖ ^ 2 := by
    rw [show x - z = (x - p) + (p - z) by abel, norm_add_sq_real, norm_sub_rev z p, hxp,
      real_inner_smul_left, show p - z = -(z - p) by abel, inner_neg_right]; ring
  have h2β : 0 < 2 * β := by positivity
  rw [← mul_le_mul_iff_right₀ h2β]
  nlinarith [hF_diff p z, hQ_psd (z - p), sq_nonneg ‖z - p‖,
    mul_div_cancel₀ (‖x - p‖ ^ 2) h2β.ne', mul_div_cancel₀ (‖x - z‖ ^ 2) h2β.ne']

/-- Characterization of `clarkeGradSet l1Norm x` via `ODE.setValuedSgn`. -/
theorem mem_clarkeGradSet_l1Norm_iff (x g : EuclideanSpace ℝ (Fin n)) :
    g ∈ clarkeGradSet l1Norm x ↔ ∀ i : Fin n, g i ∈ ODE.setValuedSgn (x i) := by
  rw [NonsmoothOptimization.clarkeGradSet_eq_subdifferential_of_convexOn convexOn_l1Norm
    (continuous_of_convexOn_euclid convexOn_l1Norm).continuousAt,
    TauCeti.mem_subdifferential_coe_iff]
  refine ⟨fun hg i ↦ ?_, fun hg z ↦ ?_⟩
  · have ht : ∀ t : ℝ, |x i| + g i * t ≤ |x i + t| := fun t ↦ by
      have hle := hg (x + EuclideanSpace.single i t)
      rw [innerₗ_apply_apply, real_inner_comm] at hle
      have hid : ⟪g, x + EuclideanSpace.single i t - x⟫ = g i * t := by
        rw [add_sub_cancel_left, PiLp.inner_apply, Finset.sum_eq_single i (fun _ _ hj ↦ by
          simp [EuclideanSpace.single, hj.symm]) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
        simp [EuclideanSpace.single, mul_comm]
      have hs : l1Norm (x + EuclideanSpace.single i t) - l1Norm x = |x i + t| - |x i| := by
        simp only [l1Norm_def, ← Finset.sum_sub_distrib]
        exact (Finset.sum_eq_single i (fun _ _ hj ↦ by simp [EuclideanSpace.single, hj.symm])
          (fun hi ↦ (hi (Finset.mem_univ i)).elim)).trans (by simp [EuclideanSpace.single])
      linarith
    have h1 : g i ≤ 1 := by have := ht 1; have := abs_add_le (x i) 1; rw [abs_one] at *; linarith
    have hm1 : -1 ≤ g i := by
      have h := ht (-1); have hab := abs_sub_le (x i) 0 (1 : ℝ)
      simp only [sub_zero, zero_sub, abs_neg, abs_one] at hab
      rw [show x i + -1 = x i - 1 by ring] at h; linarith
    rcases lt_trichotomy (x i) 0 with hlt | heq | hgt
    · rw [ODE.setValuedSgn_of_neg hlt, mem_singleton_iff]
      have h0 := ht (-x i); rw [add_neg_cancel, abs_zero, abs_of_neg hlt] at h0; nlinarith
    · rw [heq, ODE.setValuedSgn_zero]; exact ⟨hm1, h1⟩
    · rw [ODE.setValuedSgn_of_pos hgt, mem_singleton_iff]
      have h0 := ht (-x i); rw [add_neg_cancel, abs_zero, abs_of_pos hgt] at h0; nlinarith
  · rw [innerₗ_apply_apply, real_inner_comm, PiLp.inner_apply]; simp only [l1Norm_def]
    have hle : ∑ i : Fin n, (|x i| + (z i - x i) * g i) ≤ ∑ i : Fin n, |z i| := Finset.sum_le_sum
      fun i _ ↦ by
        obtain ⟨ha, _⟩ := ODE.mem_setValuedSgn_iff.1 (hg i)
        linarith [(le_abs_self (z i * g i)).trans ((abs_mul (z i) (g i)).le.trans
          (mul_le_of_le_one_right (abs_nonneg (z i)) ha))]
    rw [Finset.sum_add_distrib] at hle
    simpa [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hle

private lemma isLSmooth_zero {n : ℕ} : IsLSmooth 0 (0 : Eucl n → ℝ) :=
  ⟨differentiable_const 0, fun x y ↦ by
    have hg0 : ∀ z, ∇ (0 : Eucl n → ℝ) z = 0 := fun z ↦ (hasGradientAt_const z (0 : ℝ)).gradient
    rw [hg0 x, hg0 y]; simp⟩

private lemma proxFlowRHS_eq_neg_toLp_of_coord_sq {L : ℝ} {F : Eucl n → ℝ}
    (hwc : NonsmoothOptimization.IsWeaklyConvex L F) (hc : Continuous F) {x : Eucl n}
    (w : Fin n → ℝ) (hm : WithLp.toLp 2 w ∈ clarkeGradSet F x)
    (hmin : ∀ v ∈ clarkeGradSet F x, ∀ i, (w i) ^ 2 ≤ (v i) ^ 2) :
    proxFlowRHS F x = WithLp.toLp 2 (fun i ↦ -w i) := by
  have hcm := (eq_clarkeMinGrad_iff hwc hc).2 ⟨hm, fun v hv ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using Finset.sum_le_sum fun i _ ↦ hmin v hv i⟩
  rw [proxFlowRHS_def, ← hcm]; ext i; simp

/-- Shrinkage minimization: for `F(x) = \|x\|_1`, `\mathrm{prox}_{\beta F}(x) = S_\beta(x)` and
`proxFlowRHS F x i = -\mathrm{sign}(x_i)`. -/
theorem example3_l1 :
    (∀ (β : ℝ), 0 < β → ∀ x : EuclideanSpace ℝ (Fin n),
      proxOp l1Norm β x = EuclideanSpace.softThreshold β x) ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin n),
        proxFlowRHS l1Norm x i = -ODE.scalarSgn (x i)) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        Tendsto (fun β : ℝ ↦ β⁻¹ • (proxOp l1Norm β x - x)) (𝓝[>] 0)
          (𝓝 (proxFlowRHS l1Norm x))) := by
  have hcont := continuous_of_convexOn_euclid (convexOn_l1Norm (n := n))
  have hL1 : ∀ x : Eucl n, proxFlowRHS l1Norm x = WithLp.toLp 2 (fun i ↦ -ODE.scalarSgn (x i)) :=
    fun x ↦ proxFlowRHS_eq_neg_toLp_of_coord_sq (convexOn_l1Norm.isWeaklyConvexOn le_rfl) hcont
      (fun i ↦ ODE.scalarSgn (x i)) ((mem_clarkeGradSet_l1Norm_iff x _).2 fun i ↦
        ODE.scalarSgn_mem_setValuedSgn (x i)) fun v hv i ↦ by
      have hvi := (mem_clarkeGradSet_l1Norm_iff x v).1 hv i
      rcases lt_trichotomy (x i) 0 with hlt | heq | hgt
      · rw [ODE.setValuedSgn_of_neg hlt, mem_singleton_iff] at hvi; simp [ODE.scalarSgn_of_neg hlt,
          hvi]
      · simp [heq, sq_nonneg]
      · rw [ODE.setValuedSgn_of_pos hgt, mem_singleton_iff] at hvi; simp [ODE.scalarSgn_of_pos hgt,
          hvi]
  refine ⟨fun β hβ x ↦ proxOp_eq_of_isMin (convexOn_l1Norm.isWeaklyConvexOn le_rfl) hcont hβ
    fun z ↦ ?_, fun x i ↦ by rw [hL1 x], fun x ↦ (by
      simpa only [← show l1Norm = (0 : Eucl n → ℝ) + l1Norm from (by ext z; simp)] using
        tendsto_proxOp_sub_div_proxFlowRHS isLSmooth_zero convexOn_l1Norm x)⟩
  have hgap := EuclideanSpace.proximal_gap_softThreshold hβ.le x z
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖z - EuclideanSpace.softThreshold β x‖ ^ 2 := by positivity
  have hmul : β * l1Norm (EuclideanSpace.softThreshold β x) +
      (1 / 2 : ℝ) * ‖x - EuclideanSpace.softThreshold β x‖ ^ 2 ≤
      β * l1Norm z + (1 / 2 : ℝ) * ‖x - z‖ ^ 2 := by
    simp only [l1Norm_def]; linarith
  have hdiv := div_le_div_of_nonneg_right hmul hβ.le
  simpa only [add_div, mul_div_cancel_left₀ _ hβ.ne',
    show ∀ u : ℝ, ((1 / 2 : ℝ) * u) / β = u / (2 * β) from fun u ↦ by ring] using hdiv

/-- Closed-form `\ell_1` proximal flow trajectory
`t \mapsto (\mathrm{sign}(x_{0,i}) \max(|x_{0,i}| - t, 0))_i`. -/
@[expose] def l1ProxFlowSol (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ ODE.scalarSgn (x₀ i) * max (|x₀ i| - t) 0)

/-- `l1ProxFlowSol x₀` solves `IsProxFlowRightSol l1Norm` from `x₀` and coincides with
`proxFlowTraj 0 l1Norm x₀` on `[0, ∞)`. -/
theorem example3_l1_trajectory (x₀ : EuclideanSpace ℝ (Fin n)) : l1ProxFlowSol x₀ 0 = x₀ ∧
      IsProxFlowRightSol l1Norm (l1ProxFlowSol x₀) ∧
      ∀ t ≥ (0 : ℝ), l1ProxFlowSol x₀ t = proxFlowTraj 0 l1Norm x₀ t := by
  have h0 : l1ProxFlowSol x₀ 0 = x₀ := by
    ext i; simp only [l1ProxFlowSol, sub_zero, max_eq_left (abs_nonneg (x₀ i))]
    rcases lt_trichotomy (x₀ i) 0 with hlt | heq | hgt
    · rw [ODE.scalarSgn_of_neg hlt, abs_of_neg hlt]; ring
    · simp [heq]
    · rw [ODE.scalarSgn_of_pos hgt, abs_of_pos hgt, one_mul]
  let e : (Fin n → ℝ) ≃L[ℝ] Eucl n := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  let g : ℝ → (Fin n → ℝ) := fun s i ↦ ODE.scalarSgn (x₀ i) * max (|x₀ i| - s) 0
  have hcoord : ∀ (t : ℝ) (_ : 0 ≤ t) (i : Fin n), HasDerivWithinAt (fun s ↦ g s i)
      (proxFlowRHS l1Norm (l1ProxFlowSol x₀ t) i) (Ici t) t := fun t _ i ↦ by
    rw [example3_l1.2.1]; dsimp only [g]; rcases lt_or_ge t |x₀ i| with hlt | hge
    · have hsgn : ODE.scalarSgn (ODE.scalarSgn (x₀ i) * max (|x₀ i| - t) 0) =
          ODE.scalarSgn (x₀ i) := by
        rw [max_eq_left (sub_nonneg.2 hlt.le)]; rcases lt_trichotomy (x₀ i) 0 with hx | hx | hx
        · rw [ODE.scalarSgn_of_neg hx, ODE.scalarSgn_of_neg (by linarith)]
        · rw [hx, abs_zero] at hlt; linarith
        · rw [ODE.scalarSgn_of_pos hx, ODE.scalarSgn_of_pos (by linarith)]
      change HasDerivWithinAt _ (-ODE.scalarSgn (ODE.scalarSgn (x₀ i) * max (|x₀ i| - t) 0)) _ _
      have hlin : HasDerivAt (fun s : ℝ ↦ ODE.scalarSgn (x₀ i) * (|x₀ i| - s))
          (-ODE.scalarSgn (x₀ i)) t := by
        simpa using ((hasDerivAt_const t |x₀ i|).sub (hasDerivAt_id t)).const_mul _
      rw [hsgn]; exact (hlin.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hlt)
        fun s (hs : s < |x₀ i|) ↦ by dsimp; rw [max_eq_left (sub_nonneg.2 hs.le)])).hasDerivWithinAt
    · have hmx : ∀ s ≥ t, ODE.scalarSgn (x₀ i) * max (|x₀ i| - s) 0 = 0 := fun s hs ↦ by
        rw [max_eq_right (sub_nonpos.2 (hge.trans hs)), mul_zero]
      change HasDerivWithinAt _ (-ODE.scalarSgn (ODE.scalarSgn (x₀ i) * max (|x₀ i| - t) 0)) _ _
      rw [hmx t le_rfl, ODE.scalarSgn_zero, neg_zero]
      exact (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hmx s hs) (hmx t le_rfl)
  have hsol : IsProxFlowRightSol l1Norm (l1ProxFlowSol x₀) :=
    ⟨(e.continuous.comp (continuous_pi fun i ↦ by dsimp only [g]; fun_prop)).continuousOn,
      fun t ht ↦ (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
        (hasDerivWithinAt_pi.2 fun i ↦ hcoord t ht i)).congr_deriv (by ext i; rfl)⟩
  have heq0 : l1Norm = (0 : Eucl n → ℝ) + l1Norm := by ext z; simp
  refine ⟨h0, hsol, fun t ht ↦ ?_⟩; simpa only [← heq0] using (proximalFlow_existsUnique
    isLSmooth_zero convexOn_l1Norm x₀).2.2.2.2.2.2.2 (l1ProxFlowSol x₀) h0 (by simpa only
      [← heq0] using hsol) t ht

/-- Metric projection onto `[-1, 1]`. -/
@[expose] def projUnitInterval (t : ℝ) : ℝ := max (-1) (min 1 t)

/-- Definitional unfolding of `projUnitInterval`. -/
theorem projUnitInterval_def (t : ℝ) : projUnitInterval t = max (-1) (min 1 t) := rfl

private lemma abs_sub_mul_projUnitInterval_le {lam q s : ℝ} (hlam : 0 < lam)
    (hs : s ∈ Icc (-1 : ℝ) 1) : |q - lam * projUnitInterval (q / lam)| ≤ |q + lam * s| := by
  rw [show q - lam * projUnitInterval (q / lam) = lam * (q / lam - projUnitInterval (q / lam)) by
      field_simp [hlam.ne'], show q + lam * s = lam * (q / lam - (-s)) by
      (field_simp [hlam.ne']; ring), abs_mul, abs_mul, abs_of_pos hlam]
  refine mul_le_mul_of_nonneg_left ?_ hlam.le; dsimp only [projUnitInterval]; set t := q / lam
  rcases lt_or_ge t (-1) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1.le, abs_of_neg (sub_neg.2 h1),
      abs_of_neg (by linarith [hs.2])]; linarith [hs.2]
  · rcases le_or_gt t 1 with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left h2.le, max_eq_right (by norm_num), abs_of_pos (sub_pos.2 h2),
        abs_of_pos (by linarith [hs.1])]; linarith [hs.1]

/-- Piecewise proximal flow vector field of the LASSO objective
`\frac{1}{2} \|A x - b\|_2^2 + \lambda \|x\|_1`. -/
theorem example4_lasso {m : ℕ} (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {lam : ℝ} (hlam : 0 < lam) :
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖A x - b‖ ^ 2
    let h : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ lam * l1Norm x; let F := f + h
    IsLSmooth (‖A‖ ^ 2) f ∧ ConvexOn ℝ Set.univ h ∧
      (∀ x, ∇ f x = ContinuousLinearMap.adjoint A (A x - b)) ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin n),
        let r := ContinuousLinearMap.adjoint A (A x - b) i
        (0 < x i → proxFlowRHS F x i = -r - lam) ∧ (x i < 0 → proxFlowRHS F x i = -r + lam) ∧
        (x i = 0 → proxFlowRHS F x i = -r + lam * projUnitInterval (r / lam))) := by
  let f : Eucl n → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖A x - b‖ ^ 2
  let h : Eucl n → ℝ := fun x ↦ lam * l1Norm x; let F := f + h
  have hgrad : ∀ x, HasGradientAt f (ContinuousLinearMap.adjoint A (A x - b)) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]; exact (((A.hasFDerivAt (x := x)).sub_const b).norm_sq
      |>.const_mul (1 / 2 : ℝ)).congr_fderiv (by ext v; simp [two_smul,
        InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]; ring)
  have hsm : IsLSmooth (‖A‖ ^ 2) f := ⟨fun x ↦ (hgrad x).differentiableAt, fun x y ↦ by
    rw [(hgrad x).gradient, (hgrad y).gradient, ← map_sub,
      show (A x - b) - (A y - b) = A (x - y) by rw [map_sub]; abel]
    nlinarith [(ContinuousLinearMap.le_opNorm (ContinuousLinearMap.adjoint A) (A (x - y))).trans_eq
      (by rw [LinearIsometryEquiv.norm_map]), A.le_opNorm (x - y), norm_nonneg A]⟩
  have hconv : ConvexOn ℝ Set.univ h := convexOn_l1Norm.smul hlam.le
  refine ⟨hsm, hconv, fun x ↦ (hgrad x).gradient, fun x i ↦ ?_⟩
  set gf := ContinuousLinearMap.adjoint A (A x - b); set r := gf i
  have hcF : ∀ v : Eucl n, v ∈ clarkeGradSet F x ↔
      ∀ j : Fin n, ∃ s ∈ ODE.setValuedSgn (x j), v j = gf j + lam * s := fun v ↦ by
    rw [composite_clarkeGradSet_eq hsm x, (hgrad x).gradient, show h = lam • l1Norm from rfl,
      NonsmoothOptimization.clarkeGradSet_smul
        (VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt
          (convexOn_l1Norm (n := n))
          (continuous_of_convexOn_euclid convexOn_l1Norm).continuousAt (x := x)) lam]
    refine ⟨fun ⟨_, ⟨w, hw, rfl⟩, huv⟩ j ↦ ⟨w j, (mem_clarkeGradSet_l1Norm_iff x w).1 hw j,
      by rw [← huv, PiLp.add_apply]; rfl⟩, fun hj ↦ by choose s hm he using hj; exact ⟨lam •
        WithLp.toLp 2 s, ⟨WithLp.toLp 2 s, (mem_clarkeGradSet_l1Norm_iff x _).2 hm, rfl⟩,
        by ext j; simp [gf, he j]⟩⟩
  let wc : Fin n → ℝ := fun j ↦ if 0 < x j then gf j + lam else if x j < 0 then gf j - lam
    else gf j - lam * projUnitInterval (gf j / lam)
  have hrhs : proxFlowRHS F x i = -wc i := by
    change proxFlowRHS (f + h) x i = _
    refine (congrArg (fun z : Eucl n ↦ z i) (proxFlowRHS_eq_neg_toLp_of_coord_sq
      (composite_isWeaklyConvex hsm hconv)
      (hsm.continuous.add (continuous_of_convexOn_euclid hconv)) wc ?_ ?_)).trans rfl
    · exact (hcF _).2 fun j ↦ by
        rcases lt_trichotomy (x j) 0 with hlt | heq | hgt
        · exact ⟨-1, (by rw [ODE.setValuedSgn_of_neg hlt]; rfl),
            by simp [wc, not_lt.2 hlt.le, hlt, sub_eq_add_neg]⟩
        · have hp : projUnitInterval (gf j / lam) ∈ Icc (-1 : ℝ) 1 :=
            ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
          exact ⟨-projUnitInterval (gf j / lam), (by
            rw [heq, ODE.setValuedSgn_zero, mem_Icc]
            exact ⟨by linarith [hp.2], by linarith [hp.1]⟩), by simp [wc, heq, sub_eq_add_neg]⟩
        · exact ⟨1, (by rw [ODE.setValuedSgn_of_pos hgt]; rfl), by simp [wc, hgt]⟩
    · intro v hv j; obtain ⟨s, hs, hvs⟩ := (hcF v).1 hv j; simp only [hvs]
      rcases lt_trichotomy (x j) 0 with hlt | heq | hgt
      · rw [ODE.setValuedSgn_of_neg hlt, mem_singleton_iff] at hs
        simp [wc, not_lt.2 hlt.le, hlt, hs, sub_eq_add_neg]
      · rw [heq, ODE.setValuedSgn_zero, mem_Icc] at hs; simp only [wc, heq, lt_irrefl, ↓reduceIte]
        exact sq_le_sq.2 (abs_sub_mul_projUnitInterval_le hlam hs)
      · rw [ODE.setValuedSgn_of_pos hgt, mem_singleton_iff] at hs; simp [wc, hgt, hs]
  exact ⟨fun hgt ↦ by rw [hrhs]; simp [wc, hgt, r]; ring, fun hlt ↦ by
      rw [hrhs]; simp [wc, not_lt.2 hlt.le, hlt, r]; ring,
    fun heq ↦ by rw [hrhs]; simp [wc, heq, r]; ring⟩

end Papers.arxiv_2501_08146
