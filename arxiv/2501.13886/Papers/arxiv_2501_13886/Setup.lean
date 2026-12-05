module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taha El Bakkali El Kadi, Omar Saadi, "On
   the Almost Sure Convergence of the Stochastic Three Points Algorithm", arXiv:2501.13886,
   https://arxiv.org/abs/2501.13886. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Analysis.Calculus.Gradient

import TauCeti.Probability.Independence.CondExp

/-!
# Problem Setup, Search Distributions, and Single-Step Descent for Stochastic Three Points

Formalizes the optimization problem setup, objective smoothness and convexity assumptions,
search-distribution norm assumptions, the Stochastic Three Points (STP) algorithm with its natural
past filtration and adaptive directional-derivative step sizes, and the conditional one-step
expected decrease inequality under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_13886.IsLSmooth`, `Papers.arxiv_2501_13886.HasGlobalMinimizer`,
  `Papers.arxiv_2501_13886.sublevelSet`, `Papers.arxiv_2501_13886.IsConvexWithBoundedSublevel`,
  `Papers.arxiv_2501_13886.IsStronglyConvex`: objective assumptions on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2501_13886.IsVectorNorm`, `Papers.arxiv_2501_13886.dualNorm`,
  `Papers.arxiv_2501_13886.secondMoment`, `Papers.arxiv_2501_13886.IsSearchDistribution`,
  `Papers.arxiv_2501_13886.IsUnitBallSupported`,
  `Papers.arxiv_2501_13886.IsEuclideanSearchDistribution`: vector norms, dual norms, and search
  distributions.
* `Papers.arxiv_2501_13886.IsIIDSample`, `Papers.arxiv_2501_13886.stpFiltration`,
  `Papers.arxiv_2501_13886.stpStep`, `Papers.arxiv_2501_13886.stpIterate`,
  `Papers.arxiv_2501_13886.IsSTPTrajectory`, `Papers.arxiv_2501_13886.directionalStepSize`,
  `Papers.arxiv_2501_13886.stpAdaptiveIterate`,
  `Papers.arxiv_2501_13886.IsAdaptiveSTPTrajectory`: i.i.d. directions, filtration, trajectories.
* `Papers.arxiv_2501_13886.condExp_stp_filtration_le`,
  `Papers.arxiv_2501_13886.condExp_stp_theta_le`,
  `Papers.arxiv_2501_13886.integral_stp_succ_le`: one-step expected decrease.

## Source correspondence

Read against `iclr2025_conference.tex`:

* `\label{Alg1}`: `stpStep`, `stpIterate`, `IsSTPTrajectory`, `directionalStepSize`,
  `stpAdaptiveIterate`, `IsAdaptiveSTPTrajectory`.
* `\label{sec2}`, `\label{ineq-smooth}`: `IsLSmooth`,
  `IsLSmooth.abs_sub_sub_inner_le`, `IsLSmooth.apply_le_add_inner_add_div_norm_sq`.
* `\label{Ass2}`, `\label{Ass4}`: `HasGlobalMinimizer`, `isMinOn_univ_iff_eq_ciInf`,
  `sublevelSet`, `IsConvexWithBoundedSublevel`, `dualNorm`, `IsStronglyConvex`.
* `\label{Ass5}`, `\label{Rem1}`: `IsVectorNorm`, `secondMoment`,
  `IsSearchDistribution`, `IsUnitBallSupported`, `IsEuclideanSearchDistribution`.
* `\label{Lemma1}`: `condExp_stp_filtration_le`, `condExp_stp_theta_le`, `integral_stp_succ_le`.

## Formalization Notes

None in the setup, assumptions, or one-step expected decrease lemma formalized in this module.
-/

public section

namespace Papers.arxiv_2501_13886

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Section 1: Objective smoothness, convexity, sublevel compactness, and strong convexity -/

section ObjectiveAssumptions

variable {d : ℕ}

/-- Global `L`-smoothness on `EuclideanSpace ℝ (Fin d)`: `f` is differentiable over `ℝ` and its
gradient satisfies `‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖` for all `x, y`. -/
def IsLSmooth (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ x y, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖

theorem isLSmooth_def (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLSmooth L f = (Differentiable ℝ f ∧ ∀ x y, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖) := by rfl

@[simp, grind =] theorem isLSmooth_iff {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsLSmooth L f ↔ Differentiable ℝ f ∧ ∀ x y, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖ := by rfl

private lemma hasFDerivAt_innerSL_grad {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt f (innerSL ℝ (∇ f x)) x :=
  (hf x).hasGradientAt.hasFDerivAt.congr_fderiv (by ext v; simp)

theorem IsLSmooth.differentiable {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLSmooth L f) : Differentiable ℝ f := hf.1

theorem IsLSmooth.lipschitz_grad {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLSmooth L f) (x y : EuclideanSpace ℝ (Fin d)) : ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖ :=
  hf.2 x y

theorem IsLSmooth.continuous {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLSmooth L f) :
    Continuous f := hf.differentiable.continuous

theorem IsLSmooth.continuous_grad {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLSmooth L f) : Continuous (∇ f) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (max L 0)) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right L 0)]
    exact (hf.lipschitz_grad x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))).continuous

/-- In positive dimension (`[NeZero d]`), the smoothness constant `L` is nonnegative. -/
theorem IsLSmooth.nonneg [NeZero d] {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLSmooth L f) : 0 ≤ L := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have hle := hf.lipschitz_grad e₀ 0
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  rw [sub_zero, he₀, mul_one] at hle; exact (norm_nonneg _).trans hle

/-- Bridge from `IsLSmooth` with `0 ≤ L` to `TauCeti.HasLipschitzGrad`. -/
theorem IsLSmooth.hasLipschitzGrad_of_nonneg {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLSmooth L f) (hL : 0 ≤ L) : TauCeti.HasLipschitzGrad L f (∇ f) :=
  ⟨hL, hasFDerivAt_innerSL_grad hf.differentiable, hf.lipschitz_grad⟩

/-- Bridge from `IsLSmooth` in positive dimension (`[NeZero d]`) to `TauCeti.HasLipschitzGrad`. -/
theorem IsLSmooth.hasLipschitzGrad [NeZero d] {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLSmooth L f) : TauCeti.HasLipschitzGrad L f (∇ f) :=
  hf.hasLipschitzGrad_of_nonneg hf.nonneg

/-- Quadratic smoothness sandwich `|f y - f x - ⟪∇ f x, y - x⟫| ≤ L / 2 * ‖y - x‖ ^ 2` when
`0 ≤ L`. -/
theorem IsLSmooth.abs_sub_sub_inner_le_of_nonneg {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLSmooth L f) (hL : 0 ≤ L) (x y : EuclideanSpace ℝ (Fin d)) :
    |f y - f x - ⟪∇ f x, y - x⟫| ≤ L / 2 * ‖y - x‖ ^ 2 :=
  (hf.hasLipschitzGrad_of_nonneg hL).abs_sub_sub_inner_le x y

/-- Quadratic smoothness sandwich `|f y - f x - ⟪∇ f x, y - x⟫| ≤ L / 2 * ‖y - x‖ ^ 2` in positive
dimension (`[NeZero d]`). -/
theorem IsLSmooth.abs_sub_sub_inner_le [NeZero d] {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLSmooth L f) (x y : EuclideanSpace ℝ (Fin d)) :
    |f y - f x - ⟪∇ f x, y - x⟫| ≤ L / 2 * ‖y - x‖ ^ 2 :=
  hf.hasLipschitzGrad.abs_sub_sub_inner_le x y

/-- Quadratic descent upper bound `f y ≤ f x + ⟪∇ f x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2` when
`0 ≤ L`. -/
theorem IsLSmooth.apply_le_add_inner_add_div_norm_sq_of_nonneg {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLSmooth L f) (hL : 0 ≤ L)
    (x y : EuclideanSpace ℝ (Fin d)) :
    f y ≤ f x + ⟪∇ f x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 :=
  (hf.hasLipschitzGrad_of_nonneg hL).apply_le_add_inner_add_div_norm_sq x y

/-- Quadratic descent upper bound `f y ≤ f x + ⟪∇ f x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2` in positive
dimension (`[NeZero d]`). -/
theorem IsLSmooth.apply_le_add_inner_add_div_norm_sq [NeZero d] {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLSmooth L f) (x y : EuclideanSpace ℝ (Fin d)) :
    f y ≤ f x + ⟪∇ f x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 :=
  hf.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq x y

/-- Existence of a global minimizer `θStar` of `f` on `EuclideanSpace ℝ (Fin d)`. -/
def HasGlobalMinimizer (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ θStar, IsMinOn f univ θStar

theorem hasGlobalMinimizer_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasGlobalMinimizer f = ∃ θStar, IsMinOn f univ θStar := by rfl

@[simp, grind =] theorem hasGlobalMinimizer_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    HasGlobalMinimizer f ↔ ∃ θStar, IsMinOn f univ θStar := by rfl

/-- For a lower-bounded function `f`, `θStar` is a global minimizer on `Set.univ` if and only if
`f θStar = ⨅ θ, f θ`. -/
theorem isMinOn_univ_iff_eq_ciInf {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θStar : EuclideanSpace ℝ (Fin d)} (hbdd : BddBelow (range f)) :
    IsMinOn f univ θStar ↔ f θStar = ⨅ θ, f θ := by
  rw [isMinOn_univ_iff]
  exact ⟨fun h ↦ le_antisymm (le_ciInf h) (ciInf_le hbdd θStar),
    fun h x ↦ h.trans_le (ciInf_le hbdd x)⟩

/-- Sublevel set `L(c) = {x | f x ≤ f c}` determined by a reference point `c`. -/
def sublevelSet (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | f x ≤ f c}

theorem sublevelSet_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    sublevelSet f c = {x | f x ≤ f c} := by rfl

@[simp, grind =] theorem mem_sublevelSet_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {c x : EuclideanSpace ℝ (Fin d)} : x ∈ sublevelSet f c ↔ f x ≤ f c := by rfl

theorem self_mem_sublevelSet (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) : c ∈ sublevelSet f c := by rw [mem_sublevelSet_iff]

/-- Differentiable convexity of `f` together with boundedness of at least one sublevel set
`sublevelSet f c`. -/
def IsConvexWithBoundedSublevel (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Differentiable ℝ f ∧ (∀ x y, f x + ⟪∇ f x, y - x⟫ ≤ f y) ∧
    ∃ c, Bornology.IsBounded (sublevelSet f c)

theorem isConvexWithBoundedSublevel_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsConvexWithBoundedSublevel f =
      (Differentiable ℝ f ∧ (∀ x y, f x + ⟪∇ f x, y - x⟫ ≤ f y) ∧
        ∃ c, Bornology.IsBounded (sublevelSet f c)) := by rfl

@[simp, grind =] theorem isConvexWithBoundedSublevel_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsConvexWithBoundedSublevel f ↔
      Differentiable ℝ f ∧ (∀ x y, f x + ⟪∇ f x, y - x⟫ ≤ f y) ∧
        ∃ c, Bornology.IsBounded (sublevelSet f c) := by rfl

/-- For a differentiable function `f : EuclideanSpace ℝ (Fin d) → ℝ`, convexity on `Set.univ` is
equivalent to the first-order supporting-hyperplane inequality `f x + ⟪∇ f x, y - x⟫ ≤ f y`. -/
theorem convexOn_univ_iff_forall_add_inner_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Differentiable ℝ f) :
    ConvexOn ℝ univ f ↔ ∀ x y, f x + ⟪∇ f x, y - x⟫ ≤ f y := by
  refine ⟨fun hconv x y ↦ hconv.add_inner_le_of_hasFDerivAt (hasFDerivAt_innerSL_grad hf x) y,
    fun hsupp ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  set z := a • x + b • y
  have hzx : x - z = b • (x - y) := by
    have ha' : a = 1 - b := by linarith
    dsimp only [z]; rw [ha']; module
  have hzy : y - z = -(a • (x - y)) := by
    have hb' : b = 1 - a := by linarith
    dsimp only [z]; rw [hb']; module
  have hx := hsupp z x; have hy := hsupp z y
  rw [hzx, real_inner_smul_right] at hx; rw [hzy, inner_neg_right, real_inner_smul_right] at hy
  have hax := mul_le_mul_of_nonneg_left hx ha; have hby := mul_le_mul_of_nonneg_left hy hb
  have hsum : a * (f z + b * ⟪∇ f z, x - y⟫) + b * (f z + -(a * ⟪∇ f z, x - y⟫)) = f z := by
    calc a * (f z + b * ⟪∇ f z, x - y⟫) + b * (f z + -(a * ⟪∇ f z, x - y⟫))
        = (a + b) * f z := by ring
      _ = f z := by rw [hab, one_mul]
  simp only [smul_eq_mul]; linarith

theorem IsConvexWithBoundedSublevel.convexOn {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsConvexWithBoundedSublevel f) : ConvexOn ℝ univ f :=
  (convexOn_univ_iff_forall_add_inner_le hf.1).2 hf.2.1

/-- If `f` is convex and has one bounded sublevel set `sublevelSet f c`, then every sublevel set
`sublevelSet f x₀` is bounded. -/
theorem IsConvexWithBoundedSublevel.isBounded_sublevelSet {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsConvexWithBoundedSublevel f) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Bornology.IsBounded (sublevelSet f x₀) := by
  rcases eq_or_ne d 0 with rfl | hd
  · have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    exact (Set.toFinite _).isBounded
  · have : NeZero d := ⟨hd⟩
    obtain ⟨c, hc_bdd⟩ := hf.2.2; obtain ⟨B₀, hB₀⟩ := hc_bdd.subset_closedBall c
    set B := max B₀ 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
    have hsub_c : sublevelSet f c ⊆ closedBall c B :=
      hB₀.trans (closedBall_subset_closedBall (le_max_left B₀ 1))
    set R := B + 1; have hR_pos : 0 < R := by linarith
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
    have he₀ : R • e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) R := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hR_pos.le]; simp [e₀]
    have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ f (c + u) - f c) :=
      (hf.1.continuous.comp (continuous_const.add continuous_id)).sub continuous_const
    obtain ⟨uMin, huMin_mem, huMin⟩ := (isCompact_sphere 0 R).exists_isMinOn ⟨R • e₀, he₀⟩
      hcont.continuousOn
    set δ := f (c + uMin) - f c
    have hδ_pos : 0 < δ := by
      by_contra! hle
      have hmem_c : c + uMin ∈ sublevelSet f c := by
        rw [mem_sublevelSet_iff]; dsimp only [δ] at hle; linarith
      have hball : ‖(c + uMin) - c‖ ≤ B := mem_closedBall_iff_norm.1 (hsub_c hmem_c)
      rw [add_sub_cancel_left, mem_sphere_zero_iff_norm.1 huMin_mem] at hball; linarith
    refine isBounded_iff_subset_closedBall c |>.2
      ⟨max R (R * (max (f x₀ - f c) 0 / δ + 1)), fun x hx ↦ ?_⟩
    rw [mem_sublevelSet_iff] at hx; rw [mem_closedBall_iff_norm]
    by_cases hxc : ‖x - c‖ ≤ R
    · exact hxc.trans (le_max_left _ _)
    · have hgt : R < ‖x - c‖ := not_le.1 hxc
      have hnorm_pos : 0 < ‖x - c‖ := hR_pos.trans hgt
      set lam := R / ‖x - c‖
      have hlam_pos : 0 < lam := div_pos hR_pos hnorm_pos
      have hlam_lt : lam < 1 := (div_lt_one hnorm_pos).2 hgt
      set u := lam • (x - c)
      have hu_sphere : u ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) R := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hlam_pos.le]
        exact div_mul_cancel₀ R hnorm_pos.ne'
      have hδ_le : δ ≤ f (c + u) - f c := huMin hu_sphere
      have hcomb : (1 - lam) • c + lam • x = c + u := by dsimp only [u]; module
      have hcvx := hf.convexOn.2 (mem_univ c) (mem_univ x) (sub_nonneg.2 hlam_lt.le) hlam_pos.le
        (sub_add_cancel 1 lam)
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hcvx
      have hgap' : δ ≤ lam * max (f x₀ - f c) 0 :=
        (by linarith : δ ≤ lam * (f x - f c)).trans
          (mul_le_mul_of_nonneg_left
            ((by linarith : f x - f c ≤ f x₀ - f c).trans (le_max_left _ _)) hlam_pos.le)
      have hmul : ‖x - c‖ * δ ≤ R * max (f x₀ - f c) 0 := by
        have := mul_le_mul_of_nonneg_left hgap' hnorm_pos.le
        have hrw : ‖x - c‖ * (lam * max (f x₀ - f c) 0) = R * max (f x₀ - f c) 0 := by
          dsimp only [lam]; field_simp [hnorm_pos.ne']
        linarith
      have hbound : ‖x - c‖ ≤ R * (max (f x₀ - f c) 0 / δ + 1) := by
        rw [← le_div_iff₀ hδ_pos] at hmul; linarith [mul_div_assoc R (max (f x₀ - f c) 0) δ]
      exact hbound.trans (le_max_right _ _)

/-- Every sublevel set `sublevelSet f x₀` of `f` satisfying `IsConvexWithBoundedSublevel f` is
compact. -/
theorem IsConvexWithBoundedSublevel.isCompact_sublevelSet {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsConvexWithBoundedSublevel f) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsCompact (sublevelSet f x₀) :=
  isCompact_of_isClosed_isBounded (isClosed_le hf.1.continuous continuous_const)
    (hf.isBounded_sublevelSet x₀)

/-- Every function satisfying `IsConvexWithBoundedSublevel` attains a global minimum on
`Set.univ`. -/
theorem IsConvexWithBoundedSublevel.hasGlobalMinimizer {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsConvexWithBoundedSublevel f) : HasGlobalMinimizer f := by
  obtain ⟨θStar, _, hmin⟩ := (hf.isCompact_sublevelSet 0).exists_isMinOn
    ⟨0, self_mem_sublevelSet f 0⟩ hf.1.continuous.continuousOn
  refine ⟨θStar, fun x _ ↦ ?_⟩
  by_cases hx : f x ≤ f 0
  · exact hmin (mem_sublevelSet_iff.2 hx)
  · exact (hmin (self_mem_sublevelSet f 0)).trans (not_le.1 hx).le

/-- Every function satisfying `IsConvexWithBoundedSublevel` is bounded below on `Set.univ`. -/
theorem IsConvexWithBoundedSublevel.bddBelow {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsConvexWithBoundedSublevel f) : BddBelow (range f) := by
  obtain ⟨θStar, hmin⟩ := hf.hasGlobalMinimizer
  exact ⟨f θStar, forall_mem_range.2 fun x ↦ hmin (mem_univ x)⟩

/-- Differentiable `μ`-strong convexity on `EuclideanSpace ℝ (Fin d)` (`0 < μ`). -/
def IsStronglyConvex (μ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < μ ∧ Differentiable ℝ f ∧ ∀ x y, f x + ⟪∇ f x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y

theorem isStronglyConvex_def (μ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStronglyConvex μ f =
      (0 < μ ∧ Differentiable ℝ f ∧
        ∀ x y, f x + ⟪∇ f x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y) := by rfl

@[simp, grind =] theorem isStronglyConvex_iff {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStronglyConvex μ f ↔
      0 < μ ∧ Differentiable ℝ f ∧
        ∀ x y, f x + ⟪∇ f x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by rfl

/-- Equivalence between `StrongConvexOn Set.univ μ f` and the first-order tangent-paraboloid
inequality for differentiable functions on `EuclideanSpace ℝ (Fin d)`. -/
theorem strongConvexOn_univ_iff_forall_add_inner_add_half_le {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Differentiable ℝ f) :
    StrongConvexOn univ μ f ↔
      ∀ x y, f x + ⟪∇ f x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ μ / 2 * ‖x‖ ^ 2
  have hq_diff : Differentiable ℝ q :=
    fun x ↦ (TauCeti.hasGradientAt_mul_norm_sq_add μ 0 x).differentiableAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp [q])
  have hg_diff : Differentiable ℝ (f - q) := hf.sub hq_diff
  have hgrad_g : ∀ x, ∇ (f - q) x = ∇ f x - μ • x := fun x ↦ by
    rw [TauCeti.gradient_sub (hf x) (hq_diff x)]
    have hq_grad : ∇ q x = μ • x := by simpa [q] using TauCeti.gradient_mul_norm_sq_add μ 0 x
    rw [hq_grad]
  have hfn : (fun x ↦ f x - μ / 2 * ‖x‖ ^ 2) = f - q := rfl
  rw [strongConvexOn_iff_convex, hfn, convexOn_univ_iff_forall_add_inner_le hg_diff]
  refine forall₂_congr fun x y ↦ ?_
  have halg : -⟪μ • x, y - x⟫ + (μ / 2 * ‖y‖ ^ 2 - μ / 2 * ‖x‖ ^ 2) = μ / 2 * ‖y - x‖ ^ 2 := by
    rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      real_inner_comm y x]; ring
  simp only [Pi.sub_apply, hgrad_g, inner_sub_left, q]
  constructor <;> intro h <;> linarith

theorem IsStronglyConvex.strongConvexOn {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsStronglyConvex μ f) : StrongConvexOn univ μ f :=
  (strongConvexOn_univ_iff_forall_add_inner_add_half_le hf.2.1).2 hf.2.2

private lemma paraboloid_lower_bound {μ : ℝ} (hμ : 0 < μ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpar : ∀ x y, f x + ⟪∇ f x, y - x⟫ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y)
    (x y : EuclideanSpace ℝ (Fin d)) : f x - 1 / (2 * μ) * ‖∇ f x‖ ^ 2 ≤ f y := by
  have hp := hpar x y
  have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (∇ f x) (y - x))
  have hsq : 0 ≤ (Real.sqrt μ * ‖y - x‖ - ‖∇ f x‖ / Real.sqrt μ) ^ 2 := sq_nonneg _
  have hsq_μ : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hrt_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.2 hμ).ne'
  have hexp : (Real.sqrt μ * ‖y - x‖ - ‖∇ f x‖ / Real.sqrt μ) ^ 2 =
      μ * ‖y - x‖ ^ 2 - 2 * ‖∇ f x‖ * ‖y - x‖ + ‖∇ f x‖ ^ 2 / μ := by
    calc (Real.sqrt μ * ‖y - x‖ - ‖∇ f x‖ / Real.sqrt μ) ^ 2
        = Real.sqrt μ ^ 2 * ‖y - x‖ ^ 2 -
            2 * (Real.sqrt μ * (‖∇ f x‖ / Real.sqrt μ)) * ‖y - x‖ +
            ‖∇ f x‖ ^ 2 / Real.sqrt μ ^ 2 := by ring
      _ = μ * ‖y - x‖ ^ 2 - 2 * ‖∇ f x‖ * ‖y - x‖ + ‖∇ f x‖ ^ 2 / μ := by
          rw [hsq_μ, mul_div_cancel₀ _ hrt_ne]
  have hdiv : (‖∇ f x‖ ^ 2 / μ) / 2 = 1 / (2 * μ) * ‖∇ f x‖ ^ 2 := by ring
  linarith

/-- Every `μ`-strongly convex function is bounded below on `EuclideanSpace ℝ (Fin d)`. -/
theorem IsStronglyConvex.bddBelow {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsStronglyConvex μ f) : BddBelow (range f) :=
  ⟨f 0 - 1 / (2 * μ) * ‖∇ f 0‖ ^ 2,
    forall_mem_range.2 fun y ↦ paraboloid_lower_bound hf.1 hf.2.2 0 y⟩

/-- Polyak–Łojasiewicz gradient-dominance inequality for `μ`-strongly convex functions:
`f x - ⨅ y, f y ≤ 1 / (2 * μ) * ‖∇ f x‖ ^ 2`. -/
theorem IsStronglyConvex.sub_ciInf_le_norm_grad_sq {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsStronglyConvex μ f) (x : EuclideanSpace ℝ (Fin d)) :
    f x - ⨅ y, f y ≤ 1 / (2 * μ) * ‖∇ f x‖ ^ 2 := by
  linarith [le_ciInf (paraboloid_lower_bound hf.1 hf.2.2 x)]

/-- Polyak–Łojasiewicz inequality relative to any global minimizer `θStar`:
`2 * μ * (f x - f θStar) ≤ ‖∇ f x‖ ^ 2`. -/
theorem IsStronglyConvex.two_mul_sub_le_norm_grad_sq_of_isMinOn {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsStronglyConvex μ f)
    {θStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn f univ θStar)
    (x : EuclideanSpace ℝ (Fin d)) : 2 * μ * (f x - f θStar) ≤ ‖∇ f x‖ ^ 2 := by
  have heq : f θStar = ⨅ y, f y := (isMinOn_univ_iff_eq_ciInf hf.bddBelow).1 hmin
  have hpl := hf.sub_ciInf_le_norm_grad_sq x; rw [← heq] at hpl
  have hμ_ne : μ ≠ 0 := hf.1.ne'
  have hmul := mul_le_mul_of_nonneg_left hpl (mul_pos two_pos hf.1).le
  have hrw : 2 * μ * (1 / (2 * μ) * ‖∇ f x‖ ^ 2) = ‖∇ f x‖ ^ 2 := by field_simp [hμ_ne]
  linarith

/-- Every `μ`-strongly convex function satisfies `IsConvexWithBoundedSublevel`. -/
theorem IsStronglyConvex.isConvexWithBoundedSublevel {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsStronglyConvex μ f) : IsConvexWithBoundedSublevel f := by
  have hμ : 0 < μ := hf.1
  refine ⟨hf.2.1, fun x y ↦ ?_, ⟨0, ?_⟩⟩
  · linarith [hf.2.2 x y, mul_nonneg (div_nonneg hμ.le zero_le_two) (sq_nonneg ‖y - x‖)]
  · refine isBounded_iff_forall_norm_le.2 ⟨2 * ‖∇ f 0‖ / μ + 1, fun x hx ↦ ?_⟩
    rw [mem_sublevelSet_iff] at hx
    have hpar := hf.2.2 0 x; rw [sub_zero] at hpar
    have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (∇ f 0) x)
    have hquad : μ / 2 * ‖x‖ ^ 2 ≤ ‖∇ f 0‖ * ‖x‖ := by linarith
    by_cases hx0 : ‖x‖ = 0
    · rw [hx0]; positivity
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have hdiv : μ / 2 * ‖x‖ ≤ ‖∇ f 0‖ :=
        le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hquad) hx_pos
      have hle : ‖x‖ ≤ 2 * ‖∇ f 0‖ / μ := by rw [le_div_iff₀ hμ]; linarith
      linarith

/-- Every `μ`-strongly convex function on `EuclideanSpace ℝ (Fin d)` has a unique global
minimizer. -/
theorem IsStronglyConvex.existsUnique_isMinOn {μ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsStronglyConvex μ f) : ∃! θStar, IsMinOn f univ θStar := by
  obtain ⟨θStar, hmin⟩ := hf.isConvexWithBoundedSublevel.hasGlobalMinimizer
  refine ⟨θStar, hmin, fun y hy ↦ ?_⟩
  have hgrow := hf.strongConvexOn.half_mul_norm_sub_sq_le_of_isMin hmin y
  have hle : f y ≤ f θStar := hy (mem_univ θStar)
  have hsq0 : ‖y - θStar‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) (half_pos hf.1)
  have hnorm0 : ‖y - θStar‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (y - θStar)]) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)

/-- In positive dimension (`[NeZero d]`), if `f` is both `μ`-strongly convex and `L`-smooth, then
`μ ≤ L`. -/
theorem IsStronglyConvex.le_of_isLSmooth [NeZero d] {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hconv : IsStronglyConvex μ f) (hsmooth : IsLSmooth L f) :
    μ ≤ L := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨0, EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, fun h ↦ by simpa using congrArg norm h⟩
  exact hconv.strongConvexOn.le_of_hasLipschitzGrad hsmooth.hasLipschitzGrad

/-- In positive dimension (`[NeZero d]`), if `f` is both `μ`-strongly convex and `L`-smooth, then
`0 < L`. -/
theorem IsStronglyConvex.pos_of_isLSmooth [NeZero d] {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hconv : IsStronglyConvex μ f) (hsmooth : IsLSmooth L f) :
    0 < L := hconv.1.trans_le (hconv.le_of_isLSmooth hsmooth)

end ObjectiveAssumptions

/-! ### Section 2: Vector norms, dual norms, and search-distribution assumptions -/

section SearchDistributions

variable {d : ℕ}

/-- A seminorm `normD` on `EuclideanSpace ℝ (Fin d)` is a genuine vector norm when it separates
zero (`normD v = 0 → v = 0`). -/
def IsVectorNorm (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ v, normD v = 0 → v = 0

theorem isVectorNorm_def (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) :
    IsVectorNorm normD = ∀ v, normD v = 0 → v = 0 := by rfl

@[simp, grind =] theorem isVectorNorm_iff {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} :
    IsVectorNorm normD ↔ ∀ v, normD v = 0 → v = 0 := by rfl

theorem IsVectorNorm.eq_zero_iff {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))}
    (hN : IsVectorNorm normD) {v : EuclideanSpace ℝ (Fin d)} : normD v = 0 ↔ v = 0 :=
  ⟨hN v, fun hv ↦ by simp [hv]⟩

theorem IsVectorNorm.pos_of_ne_zero {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))}
    (hN : IsVectorNorm normD) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) : 0 < normD v :=
  lt_of_le_of_ne (apply_nonneg normD v) fun h ↦ hv (hN v h.symm)

/-- The standard Euclidean norm `normSeminorm ℝ (EuclideanSpace ℝ (Fin d))` is a vector norm. -/
theorem isVectorNorm_normSeminorm (d : ℕ) :
    IsVectorNorm (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) := fun _ hv ↦ by
  rwa [coe_normSeminorm, norm_eq_zero] at hv

private lemma seminorm_finset_sum_le {ι : Type*}
    (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin d)) : normD (∑ i ∈ s, g i) ≤ ∑ i ∈ s, normD (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add normD _ _).trans (add_le_add_right ih _)

/-- Every seminorm on `EuclideanSpace ℝ (Fin d)` is bounded above by a positive multiple of the
Euclidean norm. -/
theorem exists_pos_seminorm_le_mul_norm (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) :
    ∃ C > 0, ∀ v : EuclideanSpace ℝ (Fin d), normD v ≤ C * ‖v‖ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  set C := (∑ i : Fin d, normD (b i)) + 1
  have hC_pos : 0 < C :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ apply_nonneg normD (b i)) zero_lt_one
  refine ⟨C, hC_pos, fun v ↦ ?_⟩
  have hv_eq : v = ∑ i : Fin d, v i • b i := by simpa [b] using (b.sum_repr v).symm
  calc normD v
      = normD (∑ i : Fin d, v i • b i) := by rw [← hv_eq]
    _ ≤ ∑ i : Fin d, normD (v i • b i) := seminorm_finset_sum_le normD Finset.univ _
    _ = ∑ i : Fin d, |v i| * normD (b i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, ‖v‖ * normD (b i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i) (apply_nonneg normD _)
    _ = (∑ i : Fin d, normD (b i)) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg v)

private lemma continuous_seminorm (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) :
    Continuous normD := by
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_seminorm_le_mul_norm normD
  exact (LipschitzWith.of_dist_le_mul (K := Real.toNNReal C) fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC_pos.le]
    exact (normD.norm_sub_map_le_sub x y).trans (hC (x - y))).continuous

private lemma measurable_seminorm (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) :
    Measurable normD := (continuous_seminorm normD).measurable

/-- Equivalence of norms on `EuclideanSpace ℝ (Fin d)`: every vector norm bounds the Euclidean
norm from above up to a positive constant `c > 0` (`c * ‖v‖ ≤ normD v`). -/
theorem IsVectorNorm.exists_pos_mul_norm_le {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))}
    (hN : IsVectorNorm normD) : ∃ c > 0, ∀ v : EuclideanSpace ℝ (Fin d), c * ‖v‖ ≤ normD v := by
  rcases eq_or_ne d 0 with rfl | hd
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    rw [Subsingleton.elim v 0]; simp
  · have : NeZero d := ⟨hd⟩
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
    obtain ⟨uMin, huMin_mem, huMin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      |>.exists_isMinOn ⟨e₀, by simp [e₀]⟩ (continuous_seminorm normD).continuousOn
    have huMin_ne : uMin ≠ 0 := fun h0 ↦ by simpa [h0] using mem_sphere_zero_iff_norm.1 huMin_mem
    refine ⟨normD uMin, hN.pos_of_ne_zero huMin_ne, fun v ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hu_mem : (‖v‖⁻¹) • v ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnv.le),
          inv_mul_cancel₀ hnv.ne']
      have hle := isMinOn_iff.1 huMin _ hu_mem
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hnv.le)] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hnv.le
      rwa [mul_comm (‖v‖⁻¹), mul_assoc, inv_mul_cancel₀ hnv.ne', mul_one] at hmul

/-- Dual norm `‖θ‖_{normD}^* = sup_{v ≠ 0} ⟪v, θ⟫ / normD v` associated to a seminorm `normD` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def dualNorm (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, θ⟫ / normD v) '' {v | v ≠ 0})

theorem dualNorm_def (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (θ : EuclideanSpace ℝ (Fin d)) :
    dualNorm normD θ =
      sSup ((fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, θ⟫ / normD v) '' {v | v ≠ 0}) := by rfl

private lemma unit_vec_ne_zero [NeZero d] :
    (EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) ≠ 0 :=
  fun h ↦ by simpa using congrArg norm h

private lemma bddAbove_dualNorm_set {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))}
    (hN : IsVectorNorm normD) (θ : EuclideanSpace ℝ (Fin d)) :
    BddAbove ((fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, θ⟫ / normD v) '' {v | v ≠ 0}) := by
  obtain ⟨c, hc_pos, hc⟩ := hN.exists_pos_mul_norm_le
  refine ⟨‖θ‖ / c, ?_⟩; rintro _ ⟨v, hv, rfl⟩
  rw [div_le_div_iff₀ (hN.pos_of_ne_zero hv) hc_pos]
  nlinarith [real_inner_le_norm v θ, hc v, norm_nonneg θ]

/-- Generalized Cauchy–Schwarz inequality `⟪v, θ⟫ ≤ normD v * dualNorm normD θ`. -/
theorem IsVectorNorm.inner_le_mul_dualNorm
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} (hN : IsVectorNorm normD)
    (v θ : EuclideanSpace ℝ (Fin d)) : ⟪v, θ⟫ ≤ normD v * dualNorm normD θ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [mul_comm]; exact (div_le_iff₀ (hN.pos_of_ne_zero hv)).1
      (le_csSup (bddAbove_dualNorm_set hN θ) ⟨v, hv, rfl⟩)

theorem IsVectorNorm.dualNorm_nonneg [NeZero d]
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} (hN : IsVectorNorm normD)
    (θ : EuclideanSpace ℝ (Fin d)) : 0 ≤ dualNorm normD θ := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have hnd : 0 < normD e₀ := hN.pos_of_ne_zero unit_vec_ne_zero
  have h1 := hN.inner_le_mul_dualNorm e₀ θ; have h2 := hN.inner_le_mul_dualNorm (-e₀) θ
  rw [inner_neg_left, map_neg_eq_map] at h2; nlinarith

/-- Upper bound `dualNorm normD θ ≤ C * ‖θ‖` for a positive constant `C > 0` in positive
dimension (`[NeZero d]`). -/
theorem IsVectorNorm.exists_pos_dualNorm_le_mul_norm [NeZero d]
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} (hN : IsVectorNorm normD) :
    ∃ C > 0, ∀ θ : EuclideanSpace ℝ (Fin d), dualNorm normD θ ≤ C * ‖θ‖ := by
  obtain ⟨c, hc_pos, hc⟩ := hN.exists_pos_mul_norm_le
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  refine ⟨c⁻¹, inv_pos.2 hc_pos, fun θ ↦ csSup_le ⟨_, ⟨e₀, unit_vec_ne_zero, rfl⟩⟩ ?_⟩
  rintro _ ⟨v, hv, rfl⟩; rw [div_le_iff₀ (hN.pos_of_ne_zero hv)]
  calc ⟪v, θ⟫
      ≤ ‖v‖ * ‖θ‖ := real_inner_le_norm v θ
    _ = c⁻¹ * ‖θ‖ * (c * ‖v‖) := by field_simp [hc_pos.ne']
    _ ≤ c⁻¹ * ‖θ‖ * normD v :=
        mul_le_mul_of_nonneg_left (hc v) (mul_nonneg (inv_nonneg.2 hc_pos.le) (norm_nonneg θ))

theorem IsVectorNorm.continuous_dualNorm [NeZero d]
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} (hN : IsVectorNorm normD) :
    Continuous (dualNorm normD) := by
  obtain ⟨C, hC_pos, hC⟩ := hN.exists_pos_dualNorm_le_mul_norm
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have hsubadd : ∀ x y, dualNorm normD (x + y) ≤ dualNorm normD x + dualNorm normD y :=
    fun x y ↦ by
      refine csSup_le ⟨_, ⟨e₀, unit_vec_ne_zero, rfl⟩⟩ ?_; rintro _ ⟨v, hv, rfl⟩
      rw [div_le_iff₀ (hN.pos_of_ne_zero hv), inner_add_right]
      linarith [hN.inner_le_mul_dualNorm v x, hN.inner_le_mul_dualNorm v y]
  have hsymm : ∀ x, dualNorm normD (-x) = dualNorm normD x := fun x ↦ by
    have hle : ∀ z, dualNorm normD (-z) ≤ dualNorm normD z := fun z ↦ by
      refine csSup_le ⟨_, ⟨e₀, unit_vec_ne_zero, rfl⟩⟩ ?_; rintro _ ⟨v, hv, rfl⟩
      rw [div_le_iff₀ (hN.pos_of_ne_zero hv), inner_neg_right]
      have h := hN.inner_le_mul_dualNorm (-v) z
      rw [inner_neg_left, map_neg_eq_map] at h; linarith
    exact le_antisymm (hle x) (by simpa using hle (-x))
  exact (LipschitzWith.of_dist_le_mul (K := Real.toNNReal C) fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC_pos.le, abs_le]
    have h1 : dualNorm normD x ≤ dualNorm normD (x - y) + dualNorm normD y := by
      simpa [sub_add_cancel] using hsubadd (x - y) y
    have h2 : dualNorm normD y ≤ dualNorm normD (y - x) + dualNorm normD x := by
      simpa [sub_add_cancel] using hsubadd (y - x) x
    have h3 : dualNorm normD (y - x) = dualNorm normD (x - y) := by
      rw [show y - x = -(x - y) by abel, hsymm]
    constructor <;> linarith [hC (x - y)]).continuous

/-- In positive dimension (`[NeZero d]`), `dualNorm normD θ = 0` if and only if `θ = 0`. -/
theorem IsVectorNorm.dualNorm_eq_zero_iff [NeZero d]
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} (hN : IsVectorNorm normD)
    {θ : EuclideanSpace ℝ (Fin d)} : dualNorm normD θ = 0 ↔ θ = 0 := by
  obtain ⟨C, _, hC⟩ := hN.exists_pos_dualNorm_le_mul_norm
  refine ⟨fun h0 ↦ ?_, fun hθ ↦ ?_⟩
  · by_contra hne; have hle := hN.inner_le_mul_dualNorm θ θ
    rw [h0, mul_zero, real_inner_self_eq_norm_sq] at hle
    linarith [sq_pos_of_pos (norm_pos_iff.2 hne)]
  · subst hθ; exact le_antisymm (by simpa using hC 0) (hN.dualNorm_nonneg 0)

/-- The dual norm of the standard Euclidean norm `normSeminorm ℝ (EuclideanSpace ℝ (Fin d))`
equals the Euclidean norm `‖θ‖` in positive dimension (`[NeZero d]`). -/
theorem dualNorm_normSeminorm [NeZero d] (θ : EuclideanSpace ℝ (Fin d)) :
    dualNorm (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) θ = ‖θ‖ := by
  have hN := isVectorNorm_normSeminorm d
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  refine le_antisymm (csSup_le ⟨_, ⟨e₀, unit_vec_ne_zero, rfl⟩⟩ ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    rw [coe_normSeminorm, div_le_iff₀ (norm_pos_iff.2 hv), mul_comm]
    exact real_inner_le_norm v θ
  · rcases eq_or_ne θ 0 with rfl | hθ
    · simpa using hN.dualNorm_nonneg 0
    · have hle := hN.inner_le_mul_dualNorm θ θ
      rw [coe_normSeminorm, real_inner_self_eq_norm_sq, sq] at hle
      exact le_of_mul_le_mul_left hle (norm_pos_iff.2 hθ)

/-- Second moment `γ_D = ∫ s, ‖s‖ ^ 2 ∂D` of a search-direction measure `D` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def secondMoment (D : Measure (EuclideanSpace ℝ (Fin d))) : ℝ := ∫ s, ‖s‖ ^ 2 ∂D

theorem secondMoment_def (D : Measure (EuclideanSpace ℝ (Fin d))) :
    secondMoment D = ∫ s, ‖s‖ ^ 2 ∂D := by rfl

/-- Search-distribution assumption for `D` on `EuclideanSpace ℝ (Fin d)`: `D` is a probability
measure with finite second moment, `normD` is a vector norm, `0 < μD`, and
`μD * normD v ≤ ∫ s, |⟪v, s⟫| ∂D` for every `v`. -/
def IsSearchDistribution (D : Measure (EuclideanSpace ℝ (Fin d)))
    (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (μD : ℝ) : Prop :=
  IsProbabilityMeasure D ∧ Integrable (fun s ↦ ‖s‖ ^ 2) D ∧
    IsVectorNorm normD ∧ 0 < μD ∧ ∀ v, μD * normD v ≤ ∫ s, |⟪v, s⟫| ∂D

theorem isSearchDistribution_def (D : Measure (EuclideanSpace ℝ (Fin d)))
    (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (μD : ℝ) :
    IsSearchDistribution D normD μD =
      (IsProbabilityMeasure D ∧ Integrable (fun s ↦ ‖s‖ ^ 2) D ∧
        IsVectorNorm normD ∧ 0 < μD ∧ ∀ v, μD * normD v ≤ ∫ s, |⟪v, s⟫| ∂D) := by rfl

@[simp, grind =] theorem isSearchDistribution_iff {D : Measure (EuclideanSpace ℝ (Fin d))}
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {μD : ℝ} :
    IsSearchDistribution D normD μD ↔
      IsProbabilityMeasure D ∧ Integrable (fun s ↦ ‖s‖ ^ 2) D ∧
        IsVectorNorm normD ∧ 0 < μD ∧ ∀ v, μD * normD v ≤ ∫ s, |⟪v, s⟫| ∂D := by rfl

theorem IsSearchDistribution.isProbabilityMeasure {D : Measure (EuclideanSpace ℝ (Fin d))}
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {μD : ℝ}
    (hD : IsSearchDistribution D normD μD) : IsProbabilityMeasure D := hD.1

theorem IsSearchDistribution.integrable_norm_sq {D : Measure (EuclideanSpace ℝ (Fin d))}
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {μD : ℝ}
    (hD : IsSearchDistribution D normD μD) : Integrable (fun s ↦ ‖s‖ ^ 2) D := hD.2.1

theorem IsSearchDistribution.isVectorNorm {D : Measure (EuclideanSpace ℝ (Fin d))}
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {μD : ℝ}
    (hD : IsSearchDistribution D normD μD) : IsVectorNorm normD := hD.2.2.1

theorem IsSearchDistribution.pos {D : Measure (EuclideanSpace ℝ (Fin d))}
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {μD : ℝ}
    (hD : IsSearchDistribution D normD μD) : 0 < μD := hD.2.2.2.1

theorem IsSearchDistribution.mul_norm_le_integral_abs_inner
    {D : Measure (EuclideanSpace ℝ (Fin d))} {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))}
    {μD : ℝ} (hD : IsSearchDistribution D normD μD) (v : EuclideanSpace ℝ (Fin d)) :
    μD * normD v ≤ ∫ s, |⟪v, s⟫| ∂D := hD.2.2.2.2 v

/-- Integrability of `s ↦ |⟪v, s⟫|` under `IsSearchDistribution`. -/
theorem IsSearchDistribution.integrable_abs_inner {D : Measure (EuclideanSpace ℝ (Fin d))}
    {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {μD : ℝ}
    (hD : IsSearchDistribution D normD μD) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun s ↦ |⟪v, s⟫|) D := by
  have : IsProbabilityMeasure D := hD.isProbabilityMeasure
  have hdom : Integrable (fun s : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ * (‖s‖ ^ 2 + 1)) D :=
    (hD.integrable_norm_sq.add (integrable_const 1)).const_mul ‖v‖
  have hmeas : Continuous (fun s : EuclideanSpace ℝ (Fin d) ↦ |⟪v, s⟫|) :=
    continuous_abs.comp ((innerSL ℝ v).continuous)
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  have h1 : ‖s‖ ≤ ‖s‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖s‖ - 1 / 2)]
  exact (abs_real_inner_le_norm v s).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg v))

/-- Almost-sure support of `D` in the closed unit Euclidean ball (`‖s‖ ≤ 1` `D`-a.e.). -/
def IsUnitBallSupported (D : Measure (EuclideanSpace ℝ (Fin d))) : Prop := ∀ᵐ s ∂D, ‖s‖ ≤ 1

theorem isUnitBallSupported_def (D : Measure (EuclideanSpace ℝ (Fin d))) :
    IsUnitBallSupported D = ∀ᵐ s ∂D, ‖s‖ ≤ 1 := by rfl

@[simp, grind =] theorem isUnitBallSupported_iff {D : Measure (EuclideanSpace ℝ (Fin d))} :
    IsUnitBallSupported D ↔ ∀ᵐ s ∂D, ‖s‖ ≤ 1 := by rfl

/-- Any unit-ball-supported probability measure has integrable squared norm. -/
theorem integrable_norm_sq_of_isUnitBallSupported {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] (hB : IsUnitBallSupported D) : Integrable (fun s ↦ ‖s‖ ^ 2) D := by
  refine (integrable_const (1 : ℝ)).mono' ((continuous_norm.pow 2).aestronglyMeasurable) ?_
  filter_upwards [hB] with s hs; rw [Real.norm_of_nonneg (sq_nonneg ‖s‖)]; nlinarith [norm_nonneg s]

/-- Under `IsUnitBallSupported D`, the second moment `secondMoment D` is at most `1`. -/
theorem secondMoment_le_one_of_isUnitBallSupported {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] (hB : IsUnitBallSupported D) : secondMoment D ≤ 1 := by
  rw [secondMoment_def]
  have hle : (fun s : EuclideanSpace ℝ (Fin d) ↦ ‖s‖ ^ 2) ≤ᵐ[D] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hB] with s hs; nlinarith [norm_nonneg s]
  exact (integral_mono_ae (integrable_norm_sq_of_isUnitBallSupported hB)
    (integrable_const 1) hle).trans_eq (by simp)

/-- Search-distribution assumption specialized to the Euclidean norm `‖·‖_2`. -/
def IsEuclideanSearchDistribution (D : Measure (EuclideanSpace ℝ (Fin d))) (μD : ℝ) : Prop :=
  IsSearchDistribution D (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) μD

theorem isEuclideanSearchDistribution_def (D : Measure (EuclideanSpace ℝ (Fin d))) (μD : ℝ) :
    IsEuclideanSearchDistribution D μD =
      IsSearchDistribution D (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) μD := by rfl

@[simp, grind =]
theorem isEuclideanSearchDistribution_iff {D : Measure (EuclideanSpace ℝ (Fin d))} {μD : ℝ} :
    IsEuclideanSearchDistribution D μD ↔
      IsSearchDistribution D (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) μD := by rfl

/-- By equivalence of norms on `EuclideanSpace ℝ (Fin d)`, `D` is a search distribution with
respect to some vector norm `normD` if and only if it is a Euclidean search distribution. -/
theorem exists_isSearchDistribution_iff_exists_isEuclideanSearchDistribution
    (D : Measure (EuclideanSpace ℝ (Fin d))) :
    (∃ normD μD, IsSearchDistribution D normD μD) ↔
      ∃ μD, IsEuclideanSearchDistribution D μD := by
  refine ⟨?_, fun ⟨μD, hD⟩ ↦ ⟨normSeminorm ℝ _, μD, hD⟩⟩
  rintro ⟨normD, μD, hD⟩
  obtain ⟨c, hc_pos, hc⟩ := hD.isVectorNorm.exists_pos_mul_norm_le
  refine ⟨μD * c, hD.isProbabilityMeasure, hD.integrable_norm_sq, isVectorNorm_normSeminorm d,
    mul_pos hD.pos hc_pos, fun v ↦ ?_⟩
  rw [coe_normSeminorm, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hc v) hD.pos.le).trans (hD.mul_norm_le_integral_abs_inner v)

end SearchDistributions

/-! ### Section 3: Independent direction samples, STP filtration, and STP trajectories -/

section STPProcess

section CanonicalSample

variable {d : ℕ}

/-- Canonical infinite product probability measure `Measure.infinitePi (fun _ : ℕ ↦ D)` realizing
i.i.d. search directions from `D`. -/
noncomputable def canonicalMeasure (D : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (ℕ → EuclideanSpace ℝ (Fin d)) := Measure.infinitePi (fun _ : ℕ ↦ D)

/-- Canonical coordinate direction sequence `canonicalDirections t ω = ω t`. -/
def canonicalDirections (t : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := ω t

/-- `canonicalMeasure D` is a probability measure whenever `D` is a probability measure. -/
instance instIsProbabilityMeasureCanonicalMeasure
    (D : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure D] :
    IsProbabilityMeasure (canonicalMeasure D) := by unfold canonicalMeasure; infer_instance

/-- Deterministic tie-breaking three-point selection rule choosing a minimizer of `f` among
`{θ, θ + α • s, θ - α • s}` (retaining `θ` first on ties, then `θ + α • s`, else `θ - α • s`). -/
noncomputable def stpStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (α : ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact if f θ ≤ f (θ + α • s) ∧ f θ ≤ f (θ - α • s) then θ
    else if f (θ + α • s) ≤ f (θ - α • s) then θ + α • s else θ - α • s

/-- `stpStep f θ α s` always belongs to `{θ, θ + α • s, θ - α • s}`. -/
theorem stpStep_mem_trialSet (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (α : ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    stpStep f θ α s ∈ ({θ, θ + α • s, θ - α • s} : Set (EuclideanSpace ℝ (Fin d))) := by
  classical unfold stpStep; split_ifs <;> simp

/-- `stpStep f θ α s` minimizes `f` over `{θ, θ + α • s, θ - α • s}`. -/
theorem isMinOn_trialSet_stpStep (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (α : ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    IsMinOn f {θ, θ + α • s, θ - α • s} (stpStep f θ α s) := by
  classical
  rw [isMinOn_iff]; unfold stpStep; intro y hy
  simp only [mem_insert_iff, mem_singleton_iff] at hy
  split_ifs with h1 h2
  · rcases hy with rfl | rfl | rfl
    · exact le_rfl
    · exact h1.1
    · exact h1.2
  · rcases hy with rfl | rfl | rfl
    · by_contra! hlt; exact h1 ⟨hlt.le, hlt.le.trans h2⟩
    · exact le_rfl
    · exact h2
  · rcases hy with rfl | rfl | rfl
    · by_contra! hlt; exact h1 ⟨by linarith [not_le.1 h2], hlt.le⟩
    · exact (not_le.1 h2).le
    · exact le_rfl

/-- Exact minimum value identity for `f (stpStep f θ α s)`. -/
theorem apply_stpStep_eq_min (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (α : ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    f (stpStep f θ α s) = min (f θ) (min (f (θ + α • s)) (f (θ - α • s))) := by
  have hmem := stpStep_mem_trialSet f θ α s
  have hmin := isMinOn_iff.1 (isMinOn_trialSet_stpStep f θ α s)
  refine le_antisymm
    (le_min (hmin _ (by simp)) (le_min (hmin _ (by simp)) (hmin _ (by simp)))) ?_
  simp only [mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with h | h | h <;> rw [h]
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- Joint Borel measurability of `(θ, α, s) ↦ stpStep f θ α s` for any continuous `f`. -/
theorem measurable_stpStep {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      stpStep f p.1 p.2.1 p.2.2) := by
  classical
  have hcp : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      p.1 + p.2.1 • p.2.2) :=
    continuous_fst.add ((continuous_fst.comp continuous_snd).smul
      (continuous_snd.comp continuous_snd))
  have hcm : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
      p.1 - p.2.1 • p.2.2) :=
    continuous_fst.sub ((continuous_fst.comp continuous_snd).smul
      (continuous_snd.comp continuous_snd))
  have hs1 : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) |
      f p.1 ≤ f (p.1 + p.2.1 • p.2.2) ∧ f p.1 ≤ f (p.1 - p.2.1 • p.2.2)} :=
    ((isClosed_le (hf.comp continuous_fst) (hf.comp hcp)).inter
      (isClosed_le (hf.comp continuous_fst) (hf.comp hcm))).measurableSet
  have hs2 : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) |
      f (p.1 + p.2.1 • p.2.2) ≤ f (p.1 - p.2.1 • p.2.2)} :=
    (isClosed_le (hf.comp hcp) (hf.comp hcm)).measurableSet
  simpa only [stpStep] using Measurable.ite hs1 measurable_fst
    (Measurable.ite hs2 hcp.measurable hcm.measurable)

/-- Adaptive directional-derivative step-size rule
`|f (θ + (h ^ (-(t : ℝ))) • s) - f θ| / (L * h ^ (-(t : ℝ)))`. -/
noncomputable def directionalStepSize (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (L h : ℝ) (t : ℕ) (θ s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |f (θ + (h ^ (-(t : ℝ))) • s) - f θ| / (L * h ^ (-(t : ℝ)))

theorem directionalStepSize_def (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (L h : ℝ) (t : ℕ) (θ s : EuclideanSpace ℝ (Fin d)) :
    directionalStepSize f L h t θ s =
      |f (θ + (h ^ (-(t : ℝ))) • s) - f θ| / (L * h ^ (-(t : ℝ))) := by rfl

private lemma continuous_directionalStepSize {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (L h : ℝ) (t : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      directionalStepSize f L h t p.1 p.2) := by
  let c : ℝ := h ^ (-(t : ℝ))
  have hshift : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.1 + c • p.2) := continuous_fst.add (continuous_snd.const_smul c)
  exact (continuous_abs.comp ((hf.comp hshift).sub (hf.comp continuous_fst))).div_const (L * c)

end CanonicalSample

section Iterates

variable {d : ℕ} {Ω : Type*}

/-- Canonical 1-indexed Stochastic Three Points iterate sequence initialized at `θ₁`. -/
noncomputable def stpIterate (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₁ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ) (s : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ ↦ θ₁
  | 1 => fun _ ↦ θ₁
  | k + 2 => fun ω ↦ stpStep f (stpIterate f θ₁ α s (k + 1) ω) (α (k + 1)) (s (k + 1) ω)

@[simp, grind =] theorem stpIterate_zero (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₁ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ) (s : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    stpIterate f θ₁ α s 0 ω = θ₁ := by rfl

@[simp, grind =] theorem stpIterate_one (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₁ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ) (s : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    stpIterate f θ₁ α s 1 ω = θ₁ := by rfl

private lemma stpIterate_succ_of_one_le (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₁ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ) (s : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    stpIterate f θ₁ α s (t + 1) ω = stpStep f (stpIterate f θ₁ α s t ω) (α t) (s t ω) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; rfl

/-- Canonical 1-indexed adaptive STP iterate sequence using `directionalStepSize f L h t`. -/
noncomputable def stpAdaptiveIterate (f : EuclideanSpace ℝ (Fin d) → ℝ) (L h : ℝ)
    (θ₁ : EuclideanSpace ℝ (Fin d)) (s : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ ↦ θ₁
  | 1 => fun _ ↦ θ₁
  | k + 2 => fun ω ↦
      let θk := stpAdaptiveIterate f L h θ₁ s (k + 1) ω
      stpStep f θk (directionalStepSize f L h (k + 1) θk (s (k + 1) ω)) (s (k + 1) ω)

@[simp, grind =] theorem stpAdaptiveIterate_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) (L h : ℝ)
    (θ₁ : EuclideanSpace ℝ (Fin d)) (s : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    stpAdaptiveIterate f L h θ₁ s 0 ω = θ₁ := by rfl

@[simp, grind =] theorem stpAdaptiveIterate_one (f : EuclideanSpace ℝ (Fin d) → ℝ) (L h : ℝ)
    (θ₁ : EuclideanSpace ℝ (Fin d)) (s : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    stpAdaptiveIterate f L h θ₁ s 1 ω = θ₁ := by rfl

private lemma stpAdaptiveIterate_succ_of_one_le (f : EuclideanSpace ℝ (Fin d) → ℝ) (L h : ℝ)
    (θ₁ : EuclideanSpace ℝ (Fin d)) (s : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    stpAdaptiveIterate f L h θ₁ s (t + 1) ω =
      stpStep f (stpAdaptiveIterate f L h θ₁ s t ω)
        (directionalStepSize f L h t (stpAdaptiveIterate f L h θ₁ s t ω) (s t ω)) (s t ω) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; rfl

end Iterates

section Trajectories

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A 1-indexed sequence `s : ℕ → Ω → EuclideanSpace ℝ (Fin d)` is an i.i.d. sample from `D` on
`(Ω, P)`. -/
def IsIIDSample (P : Measure Ω) (D : Measure (EuclideanSpace ℝ (Fin d)))
    (s : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsProbabilityMeasure P ∧ IsProbabilityMeasure D ∧ (∀ t ≥ 1, Measurable (s t)) ∧
    iIndepFun (fun k : ℕ ↦ s (k + 1)) P ∧ ∀ t ≥ 1, HasLaw (s t) D P

theorem isIIDSample_def (P : Measure Ω) (D : Measure (EuclideanSpace ℝ (Fin d)))
    (s : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsIIDSample P D s =
      (IsProbabilityMeasure P ∧ IsProbabilityMeasure D ∧ (∀ t ≥ 1, Measurable (s t)) ∧
        iIndepFun (fun k : ℕ ↦ s (k + 1)) P ∧ ∀ t ≥ 1, HasLaw (s t) D P) := by rfl

@[simp, grind =] theorem isIIDSample_iff {P : Measure Ω} {D : Measure (EuclideanSpace ℝ (Fin d))}
    {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsIIDSample P D s ↔
      IsProbabilityMeasure P ∧ IsProbabilityMeasure D ∧ (∀ t ≥ 1, Measurable (s t)) ∧
        iIndepFun (fun k : ℕ ↦ s (k + 1)) P ∧ ∀ t ≥ 1, HasLaw (s t) D P := by rfl

private lemma ae_norm_le_one_of_isIIDSample {P : Measure Ω}
    {D : Measure (EuclideanSpace ℝ (Fin d))} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hS : IsIIDSample P D s) (hB : IsUnitBallSupported D) {t : ℕ} (ht : 1 ≤ t) :
    ∀ᵐ ω ∂P, ‖s t ω‖ ≤ 1 := by
  have hm : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | ‖u‖ ≤ 1} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  change P ((s t) ⁻¹' {u | ‖u‖ ≤ 1}ᶜ) = 0
  rw [← Measure.map_apply (hS.2.2.1 t ht) hm.compl, (hS.2.2.2.2 t ht).map_eq]; exact hB

/-- `(canonicalMeasure D, canonicalDirections)` realizes `IsIIDSample` for any probability measure
`D`. -/
theorem isIIDSample_canonical (D : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure D] :
    IsIIDSample (canonicalMeasure D) D canonicalDirections := by
  refine ⟨inferInstance, inferInstance, fun t _ ↦ measurable_pi_apply t, ?_, fun t _ ↦ ?_⟩
  · unfold canonicalMeasure canonicalDirections
    exact (iIndepFun_infinitePi (P := fun _ : ℕ ↦ D)
      (X := fun _ : ℕ ↦ (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
      (fun _ ↦ measurable_id)).precomp (fun _ _ hij ↦ Nat.succ.inj hij)
  · exact ⟨(measurable_pi_apply t).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ D) t⟩

/-- Natural 1-indexed past filtration `ℱ_t = σ(s_1, …, s_{t-1})`. -/
def stpFiltration (s : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hs : ∀ t ≥ 1, Measurable (s t)) :
    Filtration ℕ mΩ where
  seq t := ⨆ (j : ℕ) (_ : 1 ≤ j ∧ j < t), MeasurableSpace.comap (s j) inferInstance
  mono' _ _ ht := biSup_mono fun _ hj ↦ ⟨hj.1, hj.2.trans_le ht⟩
  le' _ := iSup₂_le fun j hj ↦ (hs j hj.1).comap_le

theorem stpFiltration_apply (s : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hs : ∀ t ≥ 1, Measurable (s t)) (t : ℕ) :
    stpFiltration s hs t =
      ⨆ (j : ℕ) (_ : 1 ≤ j ∧ j < t), MeasurableSpace.comap (s j) inferInstance := by rfl

@[simp, grind =] theorem stpFiltration_one (s : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hs : ∀ t ≥ 1, Measurable (s t)) : stpFiltration s hs 1 = ⊥ := by
  simp only [stpFiltration_apply, iSup_eq_bot]; intro j hj; omega

private lemma measurable_stpFiltration_succ {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hs : ∀ t ≥ 1, Measurable (s t)) {t : ℕ} (ht : 1 ≤ t) :
    Measurable[stpFiltration s hs (t + 1)] (s t) :=
  (Measurable.of_comap_le le_rfl).mono
    (by rw [stpFiltration_apply]; exact le_iSup₂_of_le t ⟨ht, Nat.lt_succ_self t⟩ le_rfl) le_rfl

/-- Under `IsIIDSample P D s`, `s t` is independent of `stpFiltration s hs t`. -/
theorem IsIIDSample.indep_stpFiltration {P : Measure Ω}
    {D : Measure (EuclideanSpace ℝ (Fin d))} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hS : IsIIDSample P D s) (hs : ∀ t ≥ 1, Measurable (s t)) {t : ℕ} (ht : 1 ≤ t) :
    Indep (MeasurableSpace.comap (s t) inferInstance) (stpFiltration s hs t) P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hind : Indep
      (⨆ i ∈ ({k} : Set ℕ), MeasurableSpace.comap (s (i + 1)) inferInstance)
      (⨆ i ∈ {i : ℕ | i < k}, MeasurableSpace.comap (s (i + 1)) inferInstance) P :=
    indep_iSup_of_disjoint (fun i ↦ (hs (i + 1) (by omega)).comap_le) hS.2.2.2.1 (by simp)
  rw [iSup_singleton] at hind
  have heq : stpFiltration s hs (k + 1) =
      ⨆ i ∈ {i : ℕ | i < k}, MeasurableSpace.comap (s (i + 1)) inferInstance := by
    rw [stpFiltration_apply]
    refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (iSup₂_le fun i (hi : i < k) ↦ ?_)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj.1
      exact le_iSup₂_of_le i (by simpa using Nat.succ_lt_succ_iff.1 hj.2) le_rfl
    · exact le_iSup₂_of_le (i + 1) ⟨by omega, by omega⟩ le_rfl
  rwa [heq]

/-- General trajectory predicate for any adapted sequence `θ` generated by the STP algorithm with
deterministic step-size sequence `α` and search directions `s`. -/
def IsSTPTrajectory (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (s : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hs : ∀ t ≥ 1, Measurable (s t)) (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  θ 1 = (fun _ ↦ θ₁) ∧ (∀ t ≥ 1, Measurable[stpFiltration s hs t] (θ t)) ∧
    (∀ t ≥ 1, ∀ ω, θ (t + 1) ω ∈ ({θ t ω, θ t ω + α t • s t ω, θ t ω - α t • s t ω} :
      Set (EuclideanSpace ℝ (Fin d)))) ∧
    ∀ t ≥ 1, ∀ ω, IsMinOn f {θ t ω, θ t ω + α t • s t ω, θ t ω - α t • s t ω} (θ (t + 1) ω)

theorem isSTPTrajectory_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))
    (α : ℕ → ℝ) (s : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hs : ∀ t ≥ 1, Measurable (s t)) (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsSTPTrajectory f θ₁ α s hs θ =
      (θ 1 = (fun _ ↦ θ₁) ∧ (∀ t ≥ 1, Measurable[stpFiltration s hs t] (θ t)) ∧
        (∀ t ≥ 1, ∀ ω, θ (t + 1) ω ∈ ({θ t ω, θ t ω + α t • s t ω, θ t ω - α t • s t ω} :
          Set (EuclideanSpace ℝ (Fin d)))) ∧
        ∀ t ≥ 1, ∀ ω,
          IsMinOn f {θ t ω, θ t ω + α t • s t ω, θ t ω - α t • s t ω} (θ (t + 1) ω)) := by rfl

@[simp, grind =] theorem isSTPTrajectory_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ₁ : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {hs : ∀ t ≥ 1, Measurable (s t)} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsSTPTrajectory f θ₁ α s hs θ ↔
      θ 1 = (fun _ ↦ θ₁) ∧ (∀ t ≥ 1, Measurable[stpFiltration s hs t] (θ t)) ∧
        (∀ t ≥ 1, ∀ ω, θ (t + 1) ω ∈ ({θ t ω, θ t ω + α t • s t ω, θ t ω - α t • s t ω} :
          Set (EuclideanSpace ℝ (Fin d)))) ∧
        ∀ t ≥ 1, ∀ ω,
          IsMinOn f {θ t ω, θ t ω + α t • s t ω, θ t ω - α t • s t ω} (θ (t + 1) ω) := by rfl

/-- For any continuous `f`, `stpIterate f θ₁ α s` satisfies `IsSTPTrajectory f θ₁ α s hs`. -/
theorem isSTPTrajectory_stpIterate {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (θ₁ : EuclideanSpace ℝ (Fin d)) (α : ℕ → ℝ)
    (s : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hs : ∀ t ≥ 1, Measurable (s t)) :
    IsSTPTrajectory f θ₁ α s hs (stpIterate f θ₁ α s) := by
  refine ⟨rfl, ?_, fun t ht ω ↦ ?_, fun t ht ω ↦ ?_⟩
  · intro t ht; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hθ := (ih hk1).mono ((stpFiltration s hs).mono (Nat.le_succ _)) le_rfl
      have hs_k := measurable_stpFiltration_succ hs hk1
      have hprod : @Measurable Ω (EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d))
          (stpFiltration s hs (k + 1 + 1)) inferInstance
          (fun ω ↦ (stpIterate f θ₁ α s (k + 1) ω, (α (k + 1), s (k + 1) ω))) :=
        hθ.prodMk (measurable_const.prodMk hs_k)
      have heq : stpIterate f θ₁ α s (k + 1 + 1) =
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
            stpStep f p.1 p.2.1 p.2.2) ∘
            (fun ω ↦ (stpIterate f θ₁ α s (k + 1) ω, (α (k + 1), s (k + 1) ω))) :=
        funext fun ω ↦ stpIterate_succ_of_one_le f θ₁ α s hk1 ω
      rw [heq]; exact (measurable_stpStep hf).comp hprod
  · rw [stpIterate_succ_of_one_le f θ₁ α s ht]; exact stpStep_mem_trialSet f _ _ _
  · rw [stpIterate_succ_of_one_le f θ₁ α s ht]; exact isMinOn_trialSet_stpStep f _ _ _

private lemma integrable_bounded_trajectory {P : Measure Ω} [IsFiniteMeasure P]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (hbdd : BddBelow (range f))
    {θ₁ : EuclideanSpace ℝ (Fin d)} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X) (hle : ∀ ω, f (X ω) ≤ f θ₁) : Integrable (fun ω ↦ f (X ω)) P := by
  obtain ⟨m, hm⟩ := hbdd; set M := max |m| |f θ₁|
  refine (integrable_const M).mono' (hf.measurable.comp hX).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hlow : m ≤ f (X ω) := hm ⟨X ω, rfl⟩; have hupp : f (X ω) ≤ f θ₁ := hle ω
  have hm_abs : -M ≤ m := by linarith [neg_abs_le m, le_max_left |m| |f θ₁|]
  have hf1_abs : f θ₁ ≤ M := (le_abs_self _).trans (le_max_right _ _)
  exact ⟨by linarith, by linarith⟩

/-- General trajectory predicate for the adaptive STP algorithm with `directionalStepSize`. -/
def IsAdaptiveSTPTrajectory (f : EuclideanSpace ℝ (Fin d) → ℝ) (L h : ℝ)
    (θ₁ : EuclideanSpace ℝ (Fin d)) (s : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hs : ∀ t ≥ 1, Measurable (s t)) (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  θ 1 = (fun _ ↦ θ₁) ∧ (∀ t ≥ 1, Measurable[stpFiltration s hs t] (θ t)) ∧
    (∀ t ≥ 1, ∀ ω, let αt := directionalStepSize f L h t (θ t ω) (s t ω)
      θ (t + 1) ω ∈ ({θ t ω, θ t ω + αt • s t ω, θ t ω - αt • s t ω} :
        Set (EuclideanSpace ℝ (Fin d)))) ∧
    ∀ t ≥ 1, ∀ ω, let αt := directionalStepSize f L h t (θ t ω) (s t ω)
      IsMinOn f {θ t ω, θ t ω + αt • s t ω, θ t ω - αt • s t ω} (θ (t + 1) ω)

theorem isAdaptiveSTPTrajectory_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (L h : ℝ)
    (θ₁ : EuclideanSpace ℝ (Fin d)) (s : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hs : ∀ t ≥ 1, Measurable (s t)) (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsAdaptiveSTPTrajectory f L h θ₁ s hs θ =
      (θ 1 = (fun _ ↦ θ₁) ∧ (∀ t ≥ 1, Measurable[stpFiltration s hs t] (θ t)) ∧
        (∀ t ≥ 1, ∀ ω, let αt := directionalStepSize f L h t (θ t ω) (s t ω)
          θ (t + 1) ω ∈ ({θ t ω, θ t ω + αt • s t ω, θ t ω - αt • s t ω} :
            Set (EuclideanSpace ℝ (Fin d)))) ∧
        ∀ t ≥ 1, ∀ ω, let αt := directionalStepSize f L h t (θ t ω) (s t ω)
          IsMinOn f {θ t ω, θ t ω + αt • s t ω, θ t ω - αt • s t ω} (θ (t + 1) ω)) := by rfl

@[simp, grind =] theorem isAdaptiveSTPTrajectory_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {L h : ℝ}
    {θ₁ : EuclideanSpace ℝ (Fin d)} {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {hs : ∀ t ≥ 1, Measurable (s t)} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsAdaptiveSTPTrajectory f L h θ₁ s hs θ ↔
      θ 1 = (fun _ ↦ θ₁) ∧ (∀ t ≥ 1, Measurable[stpFiltration s hs t] (θ t)) ∧
        (∀ t ≥ 1, ∀ ω, let αt := directionalStepSize f L h t (θ t ω) (s t ω)
          θ (t + 1) ω ∈ ({θ t ω, θ t ω + αt • s t ω, θ t ω - αt • s t ω} :
            Set (EuclideanSpace ℝ (Fin d)))) ∧
        ∀ t ≥ 1, ∀ ω, let αt := directionalStepSize f L h t (θ t ω) (s t ω)
          IsMinOn f {θ t ω, θ t ω + αt • s t ω, θ t ω - αt • s t ω} (θ (t + 1) ω) := by rfl

private lemma measurable_adaptiveStep {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (L h : ℝ) (t : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      stpStep f p.1 (directionalStepSize f L h t p.1 p.2) p.2) :=
  (measurable_stpStep hf).comp
    (measurable_fst.prodMk ((continuous_directionalStepSize hf L h t).measurable.prodMk
      measurable_snd))

/-- For any continuous `f`, `stpAdaptiveIterate f L h θ₁ s` satisfies
`IsAdaptiveSTPTrajectory f L h θ₁ s hs`. -/
theorem isAdaptiveSTPTrajectory_stpAdaptiveIterate {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (L h : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d))
    (s : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hs : ∀ t ≥ 1, Measurable (s t)) :
    IsAdaptiveSTPTrajectory f L h θ₁ s hs (stpAdaptiveIterate f L h θ₁ s) := by
  refine ⟨rfl, ?_, fun t ht ω ↦ ?_, fun t ht ω ↦ ?_⟩
  · intro t ht; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hθ := (ih hk1).mono ((stpFiltration s hs).mono (Nat.le_succ _)) le_rfl
      have hs_k := measurable_stpFiltration_succ hs hk1
      have heq : stpAdaptiveIterate f L h θ₁ s (k + 1 + 1) =
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            stpStep f p.1 (directionalStepSize f L h (k + 1) p.1 p.2) p.2) ∘
            (fun ω ↦ (stpAdaptiveIterate f L h θ₁ s (k + 1) ω, s (k + 1) ω)) :=
        funext fun ω ↦ stpAdaptiveIterate_succ_of_one_le f L h θ₁ s hk1 ω
      rw [heq]; exact (measurable_adaptiveStep hf L h (k + 1)).comp (hθ.prodMk hs_k)
  · rw [stpAdaptiveIterate_succ_of_one_le f L h θ₁ s ht]; exact stpStep_mem_trialSet f _ _ _
  · rw [stpAdaptiveIterate_succ_of_one_le f L h θ₁ s ht]; exact isMinOn_trialSet_stpStep f _ _ _

end Trajectories

namespace IsSTPTrajectory

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ}
  {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {hs : ∀ t ≥ 1, Measurable (s t)}
  {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

theorem measurable (hθ : IsSTPTrajectory f θ₁ α s hs θ) {t : ℕ} (ht : 1 ≤ t) :
    Measurable (θ t) := (hθ.2.1 t ht).mono ((stpFiltration s hs).le t) le_rfl

theorem init_eq (hθ : IsSTPTrajectory f θ₁ α s hs θ) (ω : Ω) : θ 1 ω = θ₁ := congrFun hθ.1 ω

theorem apply_succ_le (hθ : IsSTPTrajectory f θ₁ α s hs θ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    f (θ (t + 1) ω) ≤ f (θ t ω) := isMinOn_iff.1 (hθ.2.2.2 t ht ω) _ (by simp)

theorem apply_succ_le_add (hθ : IsSTPTrajectory f θ₁ α s hs θ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    f (θ (t + 1) ω) ≤ f (θ t ω + α t • s t ω) := isMinOn_iff.1 (hθ.2.2.2 t ht ω) _ (by simp)

theorem apply_succ_le_sub (hθ : IsSTPTrajectory f θ₁ α s hs θ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    f (θ (t + 1) ω) ≤ f (θ t ω - α t • s t ω) := isMinOn_iff.1 (hθ.2.2.2 t ht ω) _ (by simp)

/-- Pointwise objective bound `f (θ t ω) ≤ f θ₁` for all `t ≥ 1`. -/
theorem apply_le_init (hθ : IsSTPTrajectory f θ₁ α s hs θ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    f (θ t ω) ≤ f θ₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction k with
  | zero => exact (congrArg f (hθ.init_eq ω)).le
  | succ k ih => exact (hθ.apply_succ_le (by omega) ω).trans (ih (by omega))

theorem mem_sublevelSet_init (hθ : IsSTPTrajectory f θ₁ α s hs θ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    θ t ω ∈ sublevelSet f θ₁ := mem_sublevelSet_iff.2 (hθ.apply_le_init ht ω)

/-- Single-step displacement bound `‖θ (t + 1) ω - θ t ω‖ ≤ |α t| * ‖s t ω‖`. -/
theorem norm_sub_succ_le (hθ : IsSTPTrajectory f θ₁ α s hs θ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ‖θ (t + 1) ω - θ t ω‖ ≤ |α t| * ‖s t ω‖ := by
  have hmem := hθ.2.2.1 t ht ω; simp only [mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with h | h | h
  · rw [h, sub_self, norm_zero]; positivity
  · rw [h, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  · rw [h, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]

/-- Under unit-ball support, `‖θ t ω - θ₁‖ ≤ ∑ j ∈ Finset.Ico 1 t, |α j|` almost surely. -/
theorem ae_norm_sub_init_le {P : Measure Ω} {D : Measure (EuclideanSpace ℝ (Fin d))}
    (hS : IsIIDSample P D s) (hB : IsUnitBallSupported D)
    (hθ : IsSTPTrajectory f θ₁ α s hs θ) {t : ℕ} (ht : 1 ≤ t) :
    ∀ᵐ ω ∂P, ‖θ t ω - θ₁‖ ≤ ∑ j ∈ Finset.Ico 1 t, |α j| := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction k with
  | zero => filter_upwards with ω; simp [show θ (0 + 1) ω = θ₁ from hθ.init_eq ω]
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    filter_upwards [ih hk1, ae_norm_le_one_of_isIIDSample hS hB hk1] with ω hω_prev hω_s
    rw [Finset.sum_Ico_succ_top hk1]
    have htri : ‖θ (k + 1 + 1) ω - θ₁‖ ≤
        ‖θ (k + 1) ω - θ₁‖ + ‖θ (k + 1 + 1) ω - θ (k + 1) ω‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (θ (k + 1) ω - θ₁) (θ (k + 1 + 1) ω - θ (k + 1) ω)
    have hstep := (hθ.norm_sub_succ_le hk1 ω).trans
      (by simpa using mul_le_mul_of_nonneg_left hω_s (abs_nonneg _))
    linarith

/-- Integrability of `ω ↦ f (θ t ω)` for any finite measure `P`, continuous `f`, and lower-bounded
`f` (`t ≥ 1`). -/
theorem integrable_apply {P : Measure Ω} [IsFiniteMeasure P] (hf : Continuous f)
    (hbdd : BddBelow (range f)) (hθ : IsSTPTrajectory f θ₁ α s hs θ) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ f (θ t ω)) P :=
  integrable_bounded_trajectory hf hbdd (hθ.measurable ht) (hθ.apply_le_init ht)

/-- Integrability of `ω ↦ normD (∇ f (θ t ω))` under `IsLSmooth L f`, `IsIIDSample P D s`, and
`IsUnitBallSupported D` for any seminorm `normD`. -/
theorem integrable_seminorm_grad {P : Measure Ω} {D : Measure (EuclideanSpace ℝ (Fin d))} {L : ℝ}
    (hf : IsLSmooth L f) (hS : IsIIDSample P D s) (hB : IsUnitBallSupported D)
    (hθ : IsSTPTrajectory f θ₁ α s hs θ) (normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    {t : ℕ} (ht : 1 ≤ t) : Integrable (fun ω ↦ normD (∇ f (θ t ω))) P := by
  have : IsProbabilityMeasure P := hS.1
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_seminorm_le_mul_norm normD
  set K := C * (‖∇ f θ₁‖ + max L 0 * ∑ j ∈ Finset.Ico 1 t, |α j|)
  have hm := (measurable_seminorm normD).comp
    ((TauCeti.measurable_gradient f).comp (hθ.measurable ht))
  refine (integrable_const K).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hθ.ae_norm_sub_init_le hS hB ht] with ω hω
  rw [Real.norm_of_nonneg (apply_nonneg normD _)]
  calc normD (∇ f (θ t ω))
      ≤ C * ‖∇ f (θ t ω)‖ := hC _
    _ ≤ C * (‖∇ f θ₁‖ + ‖∇ f (θ t ω) - ∇ f θ₁‖) :=
        mul_le_mul_of_nonneg_left
          (by simpa [add_sub_cancel] using norm_add_le (∇ f θ₁) (∇ f (θ t ω) - ∇ f θ₁)) hC_pos.le
    _ ≤ C * (‖∇ f θ₁‖ + max L 0 * ‖θ t ω - θ₁‖) :=
        mul_le_mul_of_nonneg_left (add_le_add_right ((hf.lipschitz_grad _ _).trans
          (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))) _) hC_pos.le
    _ ≤ K := mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hω (le_max_right L 0)) _) hC_pos.le

end IsSTPTrajectory

namespace IsAdaptiveSTPTrajectory

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {L h : ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)}
  {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {hs : ∀ t ≥ 1, Measurable (s t)}
  {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

theorem measurable (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) {t : ℕ} (ht : 1 ≤ t) :
    Measurable (θ t) := (hθ.2.1 t ht).mono ((stpFiltration s hs).le t) le_rfl

theorem init_eq (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) (ω : Ω) : θ 1 ω = θ₁ :=
  congrFun hθ.1 ω

theorem apply_succ_le (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) {t : ℕ} (ht : 1 ≤ t)
    (ω : Ω) : f (θ (t + 1) ω) ≤ f (θ t ω) := isMinOn_iff.1 (hθ.2.2.2 t ht ω) _ (by simp)

theorem apply_succ_le_add (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) {t : ℕ} (ht : 1 ≤ t)
    (ω : Ω) : f (θ (t + 1) ω) ≤ f (θ t ω + directionalStepSize f L h t (θ t ω) (s t ω) • s t ω) :=
  isMinOn_iff.1 (hθ.2.2.2 t ht ω) _ (by simp)

theorem apply_succ_le_sub (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) {t : ℕ} (ht : 1 ≤ t)
    (ω : Ω) : f (θ (t + 1) ω) ≤ f (θ t ω - directionalStepSize f L h t (θ t ω) (s t ω) • s t ω) :=
  isMinOn_iff.1 (hθ.2.2.2 t ht ω) _ (by simp)

/-- Pointwise objective bound `f (θ t ω) ≤ f θ₁` for all `t ≥ 1`. -/
theorem apply_le_init (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) {t : ℕ} (ht : 1 ≤ t)
    (ω : Ω) : f (θ t ω) ≤ f θ₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction k with
  | zero => exact (congrArg f (hθ.init_eq ω)).le
  | succ k ih => exact (hθ.apply_succ_le (by omega) ω).trans (ih (by omega))

theorem mem_sublevelSet_init (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) {t : ℕ} (ht : 1 ≤ t)
    (ω : Ω) : θ t ω ∈ sublevelSet f θ₁ := mem_sublevelSet_iff.2 (hθ.apply_le_init ht ω)

theorem integrable_apply {P : Measure Ω} [IsFiniteMeasure P] (hf : Continuous f)
    (hbdd : BddBelow (range f)) (hθ : IsAdaptiveSTPTrajectory f L h θ₁ s hs θ) {t : ℕ}
    (ht : 1 ≤ t) : Integrable (fun ω ↦ f (θ t ω)) P :=
  integrable_bounded_trajectory hf hbdd (hθ.measurable ht) (hθ.apply_le_init ht)

end IsAdaptiveSTPTrajectory

end STPProcess

/-! ### Section 4: Conditional and unconditional single-step expected decrease -/

section OneStepDecrease

variable {d : ℕ} [NeZero d] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {D : Measure (EuclideanSpace ℝ (Fin d))}
  {normD : Seminorm ℝ (EuclideanSpace ℝ (Fin d))} {L μD : ℝ}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ}
  {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {hs : ∀ t ≥ 1, Measurable (s t)}
  {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma pointwise_stp_decrease (hf : IsLSmooth L f) (x u : EuclideanSpace ℝ (Fin d))
    {α₀ : ℝ} (hα : 0 ≤ α₀) {y : EuclideanSpace ℝ (Fin d)}
    (hy_add : f y ≤ f (x + α₀ • u)) (hy_sub : f y ≤ f (x - α₀ • u)) :
    f y ≤ f x - α₀ * |⟪∇ f x, u⟫| + L / 2 * α₀ ^ 2 * ‖u‖ ^ 2 := by
  have h1 := hf.apply_le_add_inner_add_div_norm_sq x (x + α₀ • u)
  have h2 := hf.apply_le_add_inner_add_div_norm_sq x (x - α₀ • u)
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα, mul_pow] at h1
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg hα, mul_pow] at h2
  rcases le_total 0 ⟪∇ f x, u⟫ with hpos | hneg
  · rw [abs_of_nonneg hpos]; linarith
  · rw [abs_of_nonpos hneg]; linarith

/-- Conditional one-step expected decrease of the STP algorithm with respect to the past
filtration `stpFiltration s hs t`:
`P[f (θ^{t+1}) | ℱ_t] ≤ᵐ[P] f (θ^t) - μ_D α_t ‖∇ f (θ^t)‖_D + L α_t^2 / 2`. -/
theorem condExp_stp_filtration_le (hbdd : BddBelow (range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    {t : ℕ} (ht : 1 ≤ t) (hα : 0 ≤ α t) :
    P[fun ω ↦ f (θ (t + 1) ω) | stpFiltration s hs t] ≤ᵐ[P]
      fun ω ↦ f (θ t ω) - μD * α t * normD (∇ f (θ t ω)) + L * (α t) ^ 2 / 2 := by
  have : IsProbabilityMeasure P := hS.1; have : IsProbabilityMeasure D := hS.2.1
  have hL : 0 ≤ L := hf.nonneg
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ f p.1 - α t * |⟪∇ f p.1, p.2⟫| + L / 2 * (α t) ^ 2 * min (‖p.2‖ ^ 2) 1
  have hg_meas : StronglyMeasurable g := by
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f p.1) := hf.continuous.measurable.comp measurable_fst
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        α t * |⟪∇ f p.1, p.2⟫|) :=
      measurable_const.mul ((continuous_abs.comp continuous_inner).measurable.comp
        (((TauCeti.measurable_gradient f).comp measurable_fst).prodMk measurable_snd))
    have hm3 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        L / 2 * (α t) ^ 2 * min (‖p.2‖ ^ 2) 1) :=
      measurable_const.mul ((((continuous_norm.pow 2).comp continuous_snd).min
        continuous_const).measurable)
    exact ((hm1.sub hm2).add hm3).stronglyMeasurable
  have hae_s : ∀ᵐ ω ∂P, ‖s t ω‖ ≤ 1 := ae_norm_le_one_of_isIIDSample hS hB ht
  have hae_le : (fun ω ↦ f (θ (t + 1) ω)) ≤ᵐ[P] fun ω ↦ g (θ t ω, s t ω) := by
    filter_upwards [hae_s] with ω hω
    have hdec := pointwise_stp_decrease hf (θ t ω) (s t ω) hα
      (hθ.apply_succ_le_add ht ω) (hθ.apply_succ_le_sub ht ω)
    have hsq1 : ‖s t ω‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (s t ω)]
    dsimp only [g]; rwa [min_eq_left hsq1]
  have hint_succ : Integrable (fun ω ↦ f (θ (t + 1) ω)) P :=
    hθ.integrable_apply hf.continuous hbdd (by omega)
  have hint_curr : Integrable (fun ω ↦ f (θ t ω)) P := hθ.integrable_apply hf.continuous hbdd ht
  obtain ⟨cN, hcN_pos, hcN⟩ := hD.isVectorNorm.exists_pos_mul_norm_le
  have hint_grad : Integrable (fun ω ↦ ‖∇ f (θ t ω)‖) P := by
    refine ((hθ.integrable_seminorm_grad hf hS hB normD ht).const_mul cN⁻¹).mono'
      (continuous_norm.measurable.comp
        ((TauCeti.measurable_gradient f).comp (hθ.measurable ht))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact ((le_div_iff₀ hcN_pos).2 (by linarith [hcN (∇ f (θ t ω))])).trans_eq (div_eq_inv_mul _ _)
  have hint_inner : Integrable (fun ω ↦ α t * |⟪∇ f (θ t ω), s t ω⟫|) P := by
    have hm : Measurable (fun ω ↦ α t * |⟪∇ f (θ t ω), s t ω⟫|) :=
      measurable_const.mul ((continuous_abs.comp continuous_inner).measurable.comp
        (((TauCeti.measurable_gradient f).comp (hθ.measurable ht)).prodMk (hs t ht)))
    refine (hint_grad.const_mul (α t)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hae_s] with ω hω
    rw [Real.norm_of_nonneg (mul_nonneg hα (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_left hω (norm_nonneg _))) hα
  have hint_quad : Integrable (fun ω ↦ L / 2 * (α t) ^ 2 * min (‖s t ω‖ ^ 2) 1) P := by
    have hm : Measurable (fun ω ↦ L / 2 * (α t) ^ 2 * min (‖s t ω‖ ^ 2) 1) :=
      measurable_const.mul ((((continuous_norm.pow 2).measurable.comp (hs t ht)).min
        measurable_const))
    refine (integrable_const (L / 2 * (α t) ^ 2)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hcoef : 0 ≤ L / 2 * (α t) ^ 2 := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg hcoef (le_min (sq_nonneg _) zero_le_one))]
    exact mul_le_of_le_one_right hcoef (min_le_right _ _)
  have hint_g : Integrable (fun ω ↦ g (θ t ω, s t ω)) P := (hint_curr.sub hint_inner).add hint_quad
  have hmono := condExp_mono (m := stpFiltration s hs t) hint_succ hint_g hae_le
  have hfreeze := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    ((stpFiltration s hs).le t) (hθ.2.1 t ht) (hs t ht)
    (hS.indep_stpFiltration hs ht) hg_meas hint_g
  refine hmono.trans (hfreeze.trans_le (Eventually.of_forall fun ω ↦ ?_))
  change ∫ u, g (θ t ω, u) ∂P.map (s t) ≤
    f (θ t ω) - μD * α t * normD (∇ f (θ t ω)) + L * (α t) ^ 2 / 2
  rw [(hS.2.2.2.2 t ht).map_eq]; set x := θ t ω
  have hi1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ f x) D := integrable_const (f x)
  have hi2 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ α t * |⟪∇ f x, u⟫|) D :=
    (hD.integrable_abs_inner (∇ f x)).const_mul (α t)
  have hi3 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      L / 2 * (α t) ^ 2 * min (‖u‖ ^ 2) 1) D := by
    have hm : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ min (‖u‖ ^ 2) 1) :=
      (continuous_norm.pow 2).measurable.min measurable_const
    refine ((integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)).const_mul (L / 2 * (α t) ^ 2)
    rw [Real.norm_of_nonneg (le_min (sq_nonneg _) zero_le_one)]; exact min_le_right _ _
  have hint_split : ∫ u, g (x, u) ∂D = (∫ _, f x ∂D) - (∫ u, α t * |⟪∇ f x, u⟫| ∂D) +
      ∫ u, L / 2 * (α t) ^ 2 * min (‖u‖ ^ 2) 1 ∂D := by
    have h1 := integral_add (μ := D) (hi1.sub hi2) hi3
    simpa only [g, Pi.add_apply, Pi.sub_apply, integral_sub (μ := D) hi1 hi2] using h1
  rw [hint_split]
  have hterm1 : (∫ _, f x ∂D) = f x := by simp
  have hterm2 : μD * α t * normD (∇ f x) ≤ ∫ u, α t * |⟪∇ f x, u⟫| ∂D := by
    rw [integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left (hD.mul_norm_le_integral_abs_inner (∇ f x)) hα]
  have hterm3 : ∫ u, L / 2 * (α t) ^ 2 * min (‖u‖ ^ 2) 1 ∂D ≤ L * (α t) ^ 2 / 2 := by
    have hle : (fun u : EuclideanSpace ℝ (Fin d) ↦ L / 2 * (α t) ^ 2 * min (‖u‖ ^ 2) 1) ≤
        fun _ ↦ L / 2 * (α t) ^ 2 := fun u ↦
      mul_le_of_le_one_right (by positivity) (min_le_right _ _)
    exact (integral_mono hi3 (integrable_const _) hle).trans_eq (by simp; ring)
  linarith

/-- Conditional one-step expected decrease of the STP algorithm conditioned directly on the
current iterate σ-algebra `MeasurableSpace.comap (θ t) inferInstance`. -/
theorem condExp_stp_theta_le (hbdd : BddBelow (range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    {t : ℕ} (ht : 1 ≤ t) (hα : 0 ≤ α t) :
    P[fun ω ↦ f (θ (t + 1) ω) | MeasurableSpace.comap (θ t) inferInstance] ≤ᵐ[P]
      fun ω ↦ f (θ t ω) - μD * α t * normD (∇ f (θ t ω)) + L * (α t) ^ 2 / 2 := by
  have : IsProbabilityMeasure P := hS.1
  let mθ : MeasurableSpace Ω := MeasurableSpace.comap (θ t) inferInstance
  have hmθ_le_filt : mθ ≤ stpFiltration s hs t := (hθ.2.1 t ht).comap_le
  have hm_filt : stpFiltration s hs t ≤ mΩ := (stpFiltration s hs).le t
  have hfilt := condExp_stp_filtration_le hbdd hf hD hB hS hθ ht hα
  let rhs : Ω → ℝ := fun ω ↦ f (θ t ω) - μD * α t * normD (∇ f (θ t ω)) + L * (α t) ^ 2 / 2
  have hi_curr : Integrable (fun ω ↦ f (θ t ω)) P := hθ.integrable_apply hf.continuous hbdd ht
  have hrhs_int : Integrable rhs P :=
    (hi_curr.sub ((hθ.integrable_seminorm_grad hf hS hB normD ht).const_mul (μD * α t))).add
      (integrable_const _)
  have hrhs_meas : StronglyMeasurable[mθ] rhs := by
    let φ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ f x - μD * α t * normD (∇ f x) + L * (α t) ^ 2 / 2
    have hφ : Measurable φ := ((hf.continuous.measurable.sub (measurable_const.mul
      ((measurable_seminorm normD).comp (TauCeti.measurable_gradient f)))).add measurable_const)
    exact (hφ.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have htower := condExp_condExp_of_le (μ := P) (f := fun ω ↦ f (θ (t + 1) ω)) hmθ_le_filt hm_filt
  have hmono := condExp_mono (m := mθ) integrable_condExp hrhs_int hfilt
  have hid : P[rhs | mθ] = rhs :=
    condExp_of_stronglyMeasurable (hmθ_le_filt.trans hm_filt) hrhs_meas hrhs_int
  exact htower.symm.trans_le (hmono.trans_eq (EventuallyEq.of_eq hid))

/-- Unconditional one-step expected decrease of the STP algorithm. -/
theorem integral_stp_succ_le (hbdd : BddBelow (range f)) (hf : IsLSmooth L f)
    (hD : IsSearchDistribution D normD μD) (hB : IsUnitBallSupported D)
    (hS : IsIIDSample P D s) (hθ : IsSTPTrajectory f θ₁ α s hs θ)
    {t : ℕ} (ht : 1 ≤ t) (hα : 0 ≤ α t) :
    ∫ ω, f (θ (t + 1) ω) ∂P ≤
      ∫ ω, f (θ t ω) ∂P - μD * α t * ∫ ω, normD (∇ f (θ t ω)) ∂P + L * (α t) ^ 2 / 2 := by
  have : IsProbabilityMeasure P := hS.1
  have hfilt := condExp_stp_filtration_le hbdd hf hD hB hS hθ ht hα
  have hi_curr : Integrable (fun ω ↦ f (θ t ω)) P := hθ.integrable_apply hf.continuous hbdd ht
  have hi_grad : Integrable (fun ω ↦ normD (∇ f (θ t ω))) P :=
    hθ.integrable_seminorm_grad hf hS hB normD ht
  have hi_rhs : Integrable
      (fun ω ↦ f (θ t ω) - μD * α t * normD (∇ f (θ t ω)) + L * (α t) ^ 2 / 2) P :=
    (hi_curr.sub (hi_grad.const_mul (μD * α t))).add (integrable_const _)
  have hint_le := integral_mono_ae integrable_condExp hi_rhs hfilt
  rw [integral_condExp ((stpFiltration s hs).le t)] at hint_le
  have hsplit : ∫ ω, (f (θ t ω) - μD * α t * normD (∇ f (θ t ω)) + L * (α t) ^ 2 / 2) ∂P =
      ∫ ω, f (θ t ω) ∂P - μD * α t * ∫ ω, normD (∇ f (θ t ω)) ∂P + L * (α t) ^ 2 / 2 := by
    have h1 := integral_add (μ := P) (hi_curr.sub (hi_grad.const_mul (μD * α t)))
      (integrable_const (L * (α t) ^ 2 / 2))
    simpa [Pi.add_apply, Pi.sub_apply, integral_sub (μ := P) hi_curr
      (hi_grad.const_mul (μD * α t)), integral_const_mul] using h1
  linarith

end OneStepDecrease

end Papers.arxiv_2501_13886
