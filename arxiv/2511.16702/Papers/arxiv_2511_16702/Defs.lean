module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Rajesh Hossain,
   Xiaoyuan Wang, "Pre-Schwarzian and Schwarzian norm Estimates for Robertson class",
   arXiv:2511.16702, https://arxiv.org/abs/2511.16702. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PreSchwarzian.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import TauCeti.Analysis.Complex.Conformal.Schwarzian

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Robertson Class, Schwarzian Norm, and Associated Schur Map

Defines the paper's core function classes and analytic quantities on `Metric.ball (0 : ℂ) 1` on
top of canonical `PaperLib` and `TauCeti` carriers (`Complex.IsNormalizedAnalytic`,
`Complex.IsLocallyUnivalent`, `Complex.IsConvexAnalytic`, `Complex.preSchwarzian`,
`Complex.preSchwarzianNorm`, and `TauCeti.schwarzian`), together with the associated Schur map
`robertsonSchurMap`.

## Main declarations

- `Papers.arxiv_2511_16702.IsSpirallike`, `Papers.arxiv_2511_16702.IsRobertson`,
  `Papers.arxiv_2511_16702.isRobertson_zero_iff_isConvexAnalytic`,
  `Papers.arxiv_2511_16702.isRobertson_iff_isSpirallike_mul_deriv`: spirallike class
  $\mathcal{SP}(\alpha)$ and Robertson class $\mathcal{S}_\alpha$.
- `Papers.arxiv_2511_16702.IsSchurClass`, `Papers.arxiv_2511_16702.IsSchurZero`:
  Schur class $\mathbb{S} = \mathbb{B}$ and normalized Schur class $\mathbb{B}_0$.
- `Papers.arxiv_2511_16702.schwarzianNorm`, `Papers.arxiv_2511_16702.HasFiniteSchwarzianNorm`,
  `Papers.arxiv_2511_16702.IsSchwarzianBoundedBy`: Schwarzian norm $\|S_f\|$ on $\mathbb{D}$.
- `Papers.arxiv_2511_16702.robertsonSchurMap`: the associated Schur function $\phi$ of
  $f \in \mathcal{S}_\alpha$, with holomorphicity, $|\phi(z)| \le 1$, and pre-Schwarzian
  representation.
-/

public section

namespace Papers.arxiv_2511_16702

open Complex PaperLib Filter Metric Set Topology
open scoped Real

/-! ### Spirallike, Robertson, and Schur classes -/

/-- The $\alpha$-spirallike class $\mathcal{SP}(\alpha)$ on the unit disc `Metric.ball (0 : ℂ) 1`:
normalized analytic functions $f \in \mathcal{A}$ with $f(z)/z \neq 0$ (expressed via
`dslope f 0 z ≠ 0`) and $\mathrm{Re}(e^{i\alpha} z f'(z) / f(z)) > 0$ on $\mathbb{D}$. -/
def IsSpirallike (α : ℝ) (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      0 < (Complex.exp (Complex.I * α) * (deriv f z / dslope f 0 z)).re

/-- Definitional characterization of `IsSpirallike`. -/
@[simp, grind =]
theorem isSpirallike_iff {α : ℝ} {f : ℂ → ℂ} :
    IsSpirallike α f ↔
      Complex.IsNormalizedAnalytic f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        0 < (Complex.exp (Complex.I * α) * (deriv f z / dslope f 0 z)).re := by
  rfl

/-- The Robertson class $\mathcal{S}_\alpha$ on the unit disc `Metric.ball (0 : ℂ) 1`: normalized
locally univalent analytic functions $f \in \mathcal{A}$ satisfying
$\mathrm{Re}(e^{i\alpha}(1 + z f''(z)/f'(z))) > 0$ for all $z \in \mathbb{D}$. -/
def IsRobertson (α : ℝ) (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧
    Complex.IsLocallyUnivalent f ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      0 < (Complex.exp (Complex.I * α) * (1 + z * Complex.preSchwarzian f z)).re

/-- Definitional characterization of `IsRobertson`. -/
@[simp, grind =]
theorem isRobertson_iff {α : ℝ} {f : ℂ → ℂ} :
    IsRobertson α f ↔
      Complex.IsNormalizedAnalytic f ∧
      Complex.IsLocallyUnivalent f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        0 < (Complex.exp (Complex.I * α) * (1 + z * Complex.preSchwarzian f z)).re := by
  rfl

/-- Every function in `IsRobertson α` is normalized analytic. -/
theorem IsRobertson.isNormalizedAnalytic {α : ℝ} {f : ℂ → ℂ} (hf : IsRobertson α f) :
    Complex.IsNormalizedAnalytic f := hf.1

/-- Every function in `IsRobertson α` is locally univalent on `Metric.ball (0 : ℂ) 1`. -/
theorem IsRobertson.isLocallyUnivalent {α : ℝ} {f : ℂ → ℂ} (hf : IsRobertson α f) :
    Complex.IsLocallyUnivalent f := hf.2.1

/-- Every function in `IsRobertson α` satisfies the Robertson positivity inequality on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsRobertson.re_pos {α : ℝ} {f : ℂ → ℂ} (hf : IsRobertson α f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (Complex.exp (Complex.I * α) * (1 + z * Complex.preSchwarzian f z)).re := hf.2.2 z hz

/-- Membership in `IsRobertson α` is invariant under agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsRobertson.congr {α : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsRobertson α f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsRobertson α f₂ := by
  refine ⟨hf.1.congr heq, hf.2.1.congr heq, fun z hz ↦ ?_⟩
  rw [← Complex.preSchwarzian_congr_ball heq hz]
  exact hf.2.2 z hz

/-- For $\alpha = 0$, the Robertson class $\mathcal{S}_0$ coincides with the classical convex
analytic class $\mathcal{C}$ (`Complex.IsConvexAnalytic`). -/
theorem isRobertson_zero_iff_isConvexAnalytic {f : ℂ → ℂ} :
    IsRobertson 0 f ↔ Complex.IsConvexAnalytic f := by
  rw [isRobertson_iff, Complex.isConvexAnalytic_iff, Complex.isLocallyUnivalent_iff]
  constructor
  · rintro ⟨hA, ⟨_, hne⟩, hre⟩
    refine ⟨hA, hne, fun z hz ↦ ?_⟩
    have h := hre z hz
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      Complex.preSchwarzian_apply, mul_div_assoc'] at h
    exact h
  · rintro ⟨hA, hne, hre⟩
    refine ⟨hA, ⟨hA.differentiableOn, hne⟩, fun z hz ↦ ?_⟩
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      Complex.preSchwarzian_apply, mul_div_assoc']
    exact hre z hz

/-- For $f \in \mathcal{A}$, $f \in \mathcal{S}_\alpha$ if and only if
$z f'(z) \in \mathcal{SP}(\alpha)$. -/
theorem isRobertson_iff_isSpirallike_mul_deriv {α : ℝ} {f : ℂ → ℂ}
    (hA : Complex.IsNormalizedAnalytic f) :
    IsRobertson α f ↔ IsSpirallike α (fun z ↦ z * deriv f z) := by
  have hd_f' : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hA.differentiableOn.deriv isOpen_ball
  have hd_g : DifferentiableOn ℂ (fun z ↦ z * deriv f z) (Metric.ball 0 1) :=
    differentiableOn_id.mul hd_f'
  have hderiv_g : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (fun w ↦ w * deriv f w) z = deriv f z + z * deriv (deriv f) z := by
    intro z hz
    have h1 : HasDerivAt (fun w ↦ w * deriv f w) (1 * deriv f z + z * deriv (deriv f) z) z :=
      (hasDerivAt_id z).fun_mul (hd_f'.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    simpa using h1.deriv
  have hdslope_g : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (fun w ↦ w * deriv f w) 0 z = deriv f z := by
    intro z hz
    by_cases h0 : z = 0
    · subst h0
      rw [dslope_same, hderiv_g 0 hz]
      simp
    · rw [dslope_of_ne _ h0]
      simp [slope, h0]
  have hA_g : Complex.IsNormalizedAnalytic (fun z ↦ z * deriv f z) := by
    rw [Complex.isNormalizedAnalytic_iff]
    refine ⟨hd_g, by simp, ?_⟩
    rw [hderiv_g 0 (mem_ball_self one_pos)]
    simp [hA.deriv_zero]
  rw [isRobertson_iff, isSpirallike_iff, Complex.isLocallyUnivalent_iff]
  constructor
  · rintro ⟨_, ⟨_, hne⟩, hre⟩
    refine ⟨hA_g, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [hdslope_g z hz]; exact hne z hz
    · rw [hderiv_g z hz, hdslope_g z hz]
      have hne_z := hne z hz
      have heq : (deriv f z + z * deriv (deriv f) z) / deriv f z =
          1 + z * Complex.preSchwarzian f z := by
        rw [Complex.preSchwarzian_apply]
        field_simp [hne_z]
      rw [heq]
      exact hre z hz
  · rintro ⟨_, hne, hre⟩
    have hne' : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 := by
      intro z hz
      have h := hne z hz
      rwa [hdslope_g z hz] at h
    refine ⟨hA, ⟨hA.differentiableOn, hne'⟩, fun z hz ↦ ?_⟩
    have h := hre z hz
    rw [hderiv_g z hz, hdslope_g z hz] at h
    have hne_z := hne' z hz
    have heq : (deriv f z + z * deriv (deriv f) z) / deriv f z =
        1 + z * Complex.preSchwarzian f z := by
      rw [Complex.preSchwarzian_apply]
      field_simp [hne_z]
    rwa [heq] at h

/-- The identity map belongs to `IsRobertson α` for every $\alpha \in (-\pi/2, \pi/2)$. -/
theorem isRobertson_id {α : ℝ} (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    IsRobertson α id := by
  refine ⟨Complex.isNormalizedAnalytic_id, Complex.isLocallyUnivalent_id, fun z _ ↦ ?_⟩
  rw [Complex.preSchwarzian_id]
  simp only [mul_zero, add_zero, mul_one, mul_comm Complex.I (α : ℂ), Complex.exp_mul_I,
    Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re,
    mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  exact Real.cos_pos_of_mem_Ioo hα

/-- The Schur class $\mathbb{S} = \mathbb{B}$: functions analytic on `Metric.ball (0 : ℂ) 1`
with modulus at most `1` throughout `Metric.ball (0 : ℂ) 1`. -/
def IsSchurClass (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1

/-- Definitional characterization of `IsSchurClass`. -/
@[simp, grind =]
theorem isSchurClass_iff {f : ℂ → ℂ} :
    IsSchurClass f ↔
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1 := by
  rfl

/-- The normalized Schur subclass $\mathbb{B}_0 = \{\omega \in \mathbb{B} : \omega(0) = 0\}$. -/
def IsSchurZero (ω : ℂ → ℂ) : Prop :=
  IsSchurClass ω ∧ ω 0 = 0

/-- Definitional characterization of `IsSchurZero`. -/
@[simp, grind =]
theorem isSchurZero_iff {ω : ℂ → ℂ} :
    IsSchurZero ω ↔ IsSchurClass ω ∧ ω 0 = 0 := by
  rfl

/-- Every `Complex.IsSchwarzMap` belongs to `IsSchurZero`. -/
theorem isSchurZero_of_isSchwarzMap {ω : ℂ → ℂ} (hω : Complex.IsSchwarzMap ω) :
    IsSchurZero ω :=
  ⟨⟨hω.differentiableOn, fun _ hz ↦ (mem_ball_zero_iff.mp (hω.mapsTo hz)).le⟩, hω.map_zero⟩

/-! ### Schwarzian norm on the unit disc -/

/-- The hyperbolic Schwarzian norm
$\|S_f\| = \sup_{z \in \mathbb{D}} (1 - |z|^2)^2 |S_f(z)|$ on `Metric.ball (0 : ℂ) 1`,
built directly on `TauCeti.schwarzian`. -/
noncomputable def schwarzianNorm (f : ℂ → ℂ) : ℝ :=
  sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖) '' Metric.ball 0 1)

/-- Definitional formula for `schwarzianNorm`. -/
theorem schwarzianNorm_def (f : ℂ → ℂ) :
    schwarzianNorm f =
      sSup ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖) '' Metric.ball 0 1) := by
  rfl

/-- Finiteness guard for the real supremum in `schwarzianNorm`. -/
def HasFiniteSchwarzianNorm (f : ℂ → ℂ) : Prop :=
  BddAbove ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖) '' Metric.ball 0 1)

/-- Definitional characterization of `HasFiniteSchwarzianNorm`. -/
theorem hasFiniteSchwarzianNorm_def (f : ℂ → ℂ) :
    HasFiniteSchwarzianNorm f ↔
      BddAbove ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖) '' Metric.ball 0 1) := by
  rfl

/-- Pointwise Schwarzian norm bound `(1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ A` on
`Metric.ball (0 : ℂ) 1`. -/
def IsSchwarzianBoundedBy (f : ℂ → ℂ) (A : ℝ) : Prop :=
  ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ A

/-- Definitional characterization of `IsSchwarzianBoundedBy`. -/
@[simp, grind =]
theorem isSchwarzianBoundedBy_iff {f : ℂ → ℂ} {A : ℝ} :
    IsSchwarzianBoundedBy f A ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ A := by
  rfl

/-- `IsSchwarzianBoundedBy f A` is equivalent to `HasFiniteSchwarzianNorm f ∧ schwarzianNorm f ≤ A`.
-/
theorem isSchwarzianBoundedBy_iff_hasFiniteSchwarzianNorm_and_le {f : ℂ → ℂ} {A : ℝ} :
    IsSchwarzianBoundedBy f A ↔ HasFiniteSchwarzianNorm f ∧ schwarzianNorm f ≤ A := by
  have hne :
      ((fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖) '' Metric.ball 0 1).Nonempty :=
    ⟨_, 0, mem_ball_self one_pos, rfl⟩
  rw [isSchwarzianBoundedBy_iff, hasFiniteSchwarzianNorm_def, schwarzianNorm_def]
  exact ⟨fun hA ↦
      let hb : BddAbove _ := ⟨A, by rintro _ ⟨z, hz, rfl⟩; exact hA z hz⟩
      ⟨hb, csSup_le hne (by rintro _ ⟨z, hz, rfl⟩; exact hA z hz)⟩,
    fun ⟨hb, hle⟩ z hz ↦ (le_csSup hb ⟨z, hz, rfl⟩).trans hle⟩

/-- A pointwise Schwarzian bound implies `HasFiniteSchwarzianNorm`. -/
theorem IsSchwarzianBoundedBy.hasFiniteSchwarzianNorm {f : ℂ → ℂ} {A : ℝ}
    (hA : IsSchwarzianBoundedBy f A) : HasFiniteSchwarzianNorm f :=
  (isSchwarzianBoundedBy_iff_hasFiniteSchwarzianNorm_and_le.mp hA).1

/-- A pointwise Schwarzian bound implies `schwarzianNorm f ≤ A`. -/
theorem IsSchwarzianBoundedBy.schwarzianNorm_le {f : ℂ → ℂ} {A : ℝ}
    (hA : IsSchwarzianBoundedBy f A) : schwarzianNorm f ≤ A :=
  (isSchwarzianBoundedBy_iff_hasFiniteSchwarzianNorm_and_le.mp hA).2

/-- If `f` has finite Schwarzian norm, every point in `Metric.ball (0 : ℂ) 1` bounds
`schwarzianNorm f` from below. -/
theorem le_schwarzianNorm_of_mem_ball {f : ℂ → ℂ} (hfin : HasFiniteSchwarzianNorm f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) ^ 2 * ‖TauCeti.schwarzian f z‖ ≤ schwarzianNorm f :=
  le_csSup hfin ⟨z, hz, rfl⟩

/-- Agreement on `Metric.ball (0 : ℂ) 1` preserves `schwarzianNorm`. -/
theorem schwarzianNorm_congr_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    schwarzianNorm f₁ = schwarzianNorm f₂ := by
  rw [schwarzianNorm_def, schwarzianNorm_def]
  congr 1
  ext y
  constructor <;> rintro ⟨z, hz, rfl⟩ <;> refine ⟨z, hz, ?_⟩
  · dsimp only
    rw [(heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).schwarzian_eq]
  · dsimp only
    rw [(heq.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).schwarzian_eq]

/-! ### Associated Schur map $\phi$ of a Robertson function -/

/-- The auxiliary Schur function $\phi(z) = \frac{P_f(z)}{2 e^{-i\alpha} \cos\alpha + z P_f(z)}$
associated to a Robertson function $f \in \mathcal{S}_\alpha$. -/
noncomputable def robertsonSchurMap (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.preSchwarzian f z /
    (2 * Complex.exp (-(Complex.I * α)) * Real.cos α + z * Complex.preSchwarzian f z)

/-- Function-level unfolding of `robertsonSchurMap`. -/
theorem robertsonSchurMap_def (α : ℝ) (f : ℂ → ℂ) :
    robertsonSchurMap α f = fun z ↦
      Complex.preSchwarzian f z /
        (2 * Complex.exp (-(Complex.I * α)) * Real.cos α + z * Complex.preSchwarzian f z) := by
  rfl

/-- Pointwise evaluation of `robertsonSchurMap`. -/
@[simp, grind =]
theorem robertsonSchurMap_apply (α : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    robertsonSchurMap α f z =
      Complex.preSchwarzian f z /
        (2 * Complex.exp (-(Complex.I * α)) * Real.cos α + z * Complex.preSchwarzian f z) := by
  rfl

private lemma exp_I_mul_add_exp_neg_I_mul (α : ℝ) :
    Complex.exp (Complex.I * α) + Complex.exp (-(Complex.I * α)) = 2 * (Real.cos α : ℂ) := by
  have h1 : Complex.exp (Complex.I * α) = Complex.cos α + Complex.sin α * Complex.I := by
    rw [mul_comm]; exact Complex.exp_mul_I α
  have h2 : Complex.exp (-(Complex.I * α)) = Complex.cos α - Complex.sin α * Complex.I := by
    rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [sub_eq_add_neg]
  rw [h1, h2]
  push_cast
  ring

private lemma exp_I_mul_re (α : ℝ) : (Complex.exp (Complex.I * α)).re = Real.cos α := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re]

private lemma norm_exp_neg_I_mul (α : ℝ) : ‖Complex.exp (-(Complex.I * α))‖ = 1 := by
  rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-α)

/-- Value of `robertsonSchurMap α f` at `0` for any normalized analytic function. -/
theorem robertsonSchurMap_zero {α : ℝ} {f : ℂ → ℂ} (hA : Complex.IsNormalizedAnalytic f) :
    robertsonSchurMap α f 0 =
      deriv (deriv f) 0 / (2 * Complex.exp (-(Complex.I * α)) * Real.cos α) := by
  simp [robertsonSchurMap_apply, Complex.preSchwarzian_apply, hA.deriv_zero]

/-- Modulus of `robertsonSchurMap α f 0` equals `‖f''(0)‖ / (2 * cos α)` for
$-\pi/2 < \alpha < \pi/2$. -/
theorem norm_robertsonSchurMap_zero {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ}
    (hA : Complex.IsNormalizedAnalytic f) :
    ‖robertsonSchurMap α f 0‖ = ‖deriv (deriv f) 0‖ / (2 * Real.cos α) := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  rw [robertsonSchurMap_zero hA, norm_div, norm_mul, norm_mul, norm_exp_neg_I_mul,
    Complex.norm_real, Real.norm_of_nonneg hcos.le, Complex.norm_ofNat]
  ring

private lemma norm_sq_sub_norm_sq_cayley {α : ℝ} {q : ℂ} :
    ‖q + Complex.exp (-(Complex.I * α))‖ ^ 2 - ‖q - Complex.exp (Complex.I * α)‖ ^ 2 =
      4 * Real.cos α * q.re := by
  rw [Complex.sq_norm, Complex.sq_norm]
  have he1 : (Complex.exp (Complex.I * α)).re = Real.cos α := exp_I_mul_re α
  have he2 : (Complex.exp (Complex.I * α)).im = Real.sin α := by
    rw [mul_comm, Complex.exp_mul_I]; simp [Complex.sin_ofReal_re, Complex.cos_ofReal_im]
  have he3 : (Complex.exp (-(Complex.I * α))).re = Real.cos α := by
    rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have he4 : (Complex.exp (-(Complex.I * α))).im = -Real.sin α := by
    rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [Complex.sin_ofReal_re, Complex.cos_ofReal_im]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    he1, he2, he3, he4]
  ring

/-- The denominator `2 * exp (-I * α) * cos α + z * preSchwarzian f z` does not vanish on
`Metric.ball (0 : ℂ) 1` for $f \in \mathcal{S}_\alpha$. -/
theorem robertsonSchurMap_denom_ne_zero {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ} (hf : IsRobertson α f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    2 * Complex.exp (-(Complex.I * α)) * Real.cos α + z * Complex.preSchwarzian f z ≠ 0 := by
  set q : ℂ := Complex.exp (Complex.I * α) * (1 + z * Complex.preSchwarzian f z)
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  have hqre : 0 < q.re := hf.re_pos hz
  have hdiff : 0 < ‖q + Complex.exp (-(Complex.I * α))‖ ^ 2 -
      ‖q - Complex.exp (Complex.I * α)‖ ^ 2 := by
    rw [norm_sq_sub_norm_sq_cayley]
    positivity
  have hqne : q + Complex.exp (-(Complex.I * α)) ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hdiff
    linarith [sq_nonneg ‖q - Complex.exp (Complex.I * α)‖]
  have hmul : Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * α)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hfac : q + Complex.exp (-(Complex.I * α)) =
      Complex.exp (Complex.I * α) *
        (2 * Complex.exp (-(Complex.I * α)) * Real.cos α + z * Complex.preSchwarzian f z) := by
    dsimp only [q]
    have hsum := exp_I_mul_add_exp_neg_I_mul α
    linear_combination hsum - 2 * (Real.cos α : ℂ) * hmul
  rw [hfac] at hqne
  exact right_ne_zero_of_mul hqne

/-- The auxiliary Schwarz function $\omega(z) = z \phi(z)$ associated to $f \in \mathcal{S}_\alpha$
is a `Complex.IsSchwarzMap`. -/
theorem isSchwarzMap_mul_robertsonSchurMap {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ} (hf : IsRobertson α f) :
    Complex.IsSchwarzMap (fun z ↦ z * robertsonSchurMap α f z) := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  have hdiff_P : DifferentiableOn ℂ (Complex.preSchwarzian f) (Metric.ball 0 1) :=
    hf.isLocallyUnivalent.differentiableOn_preSchwarzian
  have hdiff_phi : DifferentiableOn ℂ (robertsonSchurMap α f) (Metric.ball 0 1) := by
    refine hdiff_P.div ?_ (fun z hz ↦ robertsonSchurMap_denom_ne_zero hα hf hz)
    exact (differentiableOn_const _).add (differentiableOn_id.mul hdiff_P)
  rw [Complex.isSchwarzMap_iff]
  refine ⟨differentiableOn_id.mul hdiff_phi, fun z hz ↦ ?_, by simp⟩
  rw [mem_ball_zero_iff]
  dsimp only
  set q : ℂ := Complex.exp (Complex.I * α) * (1 + z * Complex.preSchwarzian f z)
  have hmul : Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * α)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hnum : q - Complex.exp (Complex.I * α) =
      Complex.exp (Complex.I * α) * (z * Complex.preSchwarzian f z) := by
    dsimp only [q]; ring
  have hden : q + Complex.exp (-(Complex.I * α)) =
      Complex.exp (Complex.I * α) *
        (2 * Complex.exp (-(Complex.I * α)) * Real.cos α + z * Complex.preSchwarzian f z) := by
    dsimp only [q]
    have hsum := exp_I_mul_add_exp_neg_I_mul α
    linear_combination hsum - 2 * (Real.cos α : ℂ) * hmul
  have hωeq : z * robertsonSchurMap α f z =
      (q - Complex.exp (Complex.I * α)) / (q + Complex.exp (-(Complex.I * α))) := by
    rw [hnum, hden, mul_div_mul_left _ _ (Complex.exp_ne_zero _), robertsonSchurMap_apply,
      mul_div_assoc]
  rw [hωeq, norm_div]
  have hqre : 0 < q.re := hf.re_pos hz
  have hlt_sq : ‖q - Complex.exp (Complex.I * α)‖ ^ 2 <
      ‖q + Complex.exp (-(Complex.I * α))‖ ^ 2 := by
    have hdiff := norm_sq_sub_norm_sq_cayley (α := α) (q := q)
    nlinarith
  have hlt : ‖q - Complex.exp (Complex.I * α)‖ < ‖q + Complex.exp (-(Complex.I * α))‖ := by
    nlinarith [norm_nonneg (q - Complex.exp (Complex.I * α)),
      norm_nonneg (q + Complex.exp (-(Complex.I * α)))]
  have hpos : 0 < ‖q + Complex.exp (-(Complex.I * α))‖ :=
    lt_of_le_of_lt (norm_nonneg _) hlt
  exact (div_lt_one hpos).mpr hlt

/-- For $f \in \mathcal{S}_\alpha$, `robertsonSchurMap α f` belongs to `IsSchurClass`. -/
theorem isSchurClass_robertsonSchurMap {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ} (hf : IsRobertson α f) :
    IsSchurClass (robertsonSchurMap α f) := by
  have hω := isSchwarzMap_mul_robertsonSchurMap hα hf
  have hdiff_P : DifferentiableOn ℂ (Complex.preSchwarzian f) (Metric.ball 0 1) :=
    hf.isLocallyUnivalent.differentiableOn_preSchwarzian
  have hdiff_phi : DifferentiableOn ℂ (robertsonSchurMap α f) (Metric.ball 0 1) := by
    refine hdiff_P.div ?_ (fun z hz ↦ robertsonSchurMap_denom_ne_zero hα hf hz)
    exact (differentiableOn_const _).add (differentiableOn_id.mul hdiff_P)
  refine ⟨hdiff_phi, fun z hz ↦ ?_⟩
  have hdslope : dslope (fun w ↦ w * robertsonSchurMap α f w) 0 z = robertsonSchurMap α f z := by
    by_cases h0 : z = 0
    · subst h0
      rw [dslope_same]
      have hd : HasDerivAt (fun w ↦ w * robertsonSchurMap α f w)
          (1 * robertsonSchurMap α f 0 + 0 * deriv (robertsonSchurMap α f) 0) 0 :=
        (hasDerivAt_id 0).fun_mul
          (hdiff_phi.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      simpa using hd.deriv
    · rw [dslope_of_ne _ h0]
      simp [slope, h0]
  rw [← hdslope]
  exact hω.norm_dslope_le_one hz

/-- For $f \in \mathcal{S}_\alpha$, `1 - z * robertsonSchurMap α f z ≠ 0` on
`Metric.ball (0 : ℂ) 1`. -/
theorem one_sub_mul_robertsonSchurMap_ne_zero {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ} (hf : IsRobertson α f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z * robertsonSchurMap α f z ≠ 0 := by
  have hlt : ‖z * robertsonSchurMap α f z‖ < 1 :=
    mem_ball_zero_iff.mp ((isSchwarzMap_mul_robertsonSchurMap hα hf).mapsTo hz)
  intro h0
  have heq : z * robertsonSchurMap α f z = 1 := (sub_eq_zero.mp h0).symm
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Exact representation of `Complex.preSchwarzian f` in terms of `robertsonSchurMap α f` on
`Metric.ball (0 : ℂ) 1`. -/
theorem preSchwarzian_eq_robertsonSchurMap {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ} (hf : IsRobertson α f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.preSchwarzian f z =
      2 * Complex.exp (-(Complex.I * α)) * Real.cos α * robertsonSchurMap α f z /
        (1 - z * robertsonSchurMap α f z) := by
  have hden := robertsonSchurMap_denom_ne_zero hα hf hz
  have hcos : (Real.cos α : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo hα).ne'
  set c : ℂ := 2 * Complex.exp (-(Complex.I * α)) * Real.cos α
  set P : ℂ := Complex.preSchwarzian f z
  have hcne : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) hcos
  rw [robertsonSchurMap_apply]
  change P = c * (P / (c + z * P)) / (1 - z * (P / (c + z * P)))
  have hsub : 1 - z * (P / (c + z * P)) = c / (c + z * P) := by
    field_simp [hden]
    ring
  rw [hsub]
  have hdiv : c / (c + z * P) ≠ 0 := div_ne_zero hcne hden
  rw [eq_div_iff hdiv]
  field_simp [hden]

/-- If `‖robertsonSchurMap α f 0‖ < 1`, then `‖robertsonSchurMap α f z‖ < 1` throughout
`Metric.ball (0 : ℂ) 1` (by the maximum modulus principle). -/
theorem norm_robertsonSchurMap_lt_one_of_zero {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ} (hf : IsRobertson α f)
    (h0 : ‖robertsonSchurMap α f 0‖ < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖robertsonSchurMap α f z‖ < 1 := by
  have hS := isSchurClass_robertsonSchurMap hα hf
  refine lt_of_le_of_ne (hS.2 z hz) fun heq ↦ ?_
  have hmax : IsMaxOn (norm ∘ robertsonSchurMap α f) (Metric.ball 0 1) z := by
    intro w hw
    change ‖robertsonSchurMap α f w‖ ≤ ‖robertsonSchurMap α f z‖
    rw [heq]
    exact hS.2 w hw
  have hconst : Set.EqOn (robertsonSchurMap α f) (fun _ ↦ robertsonSchurMap α f z)
      (Metric.ball 0 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
      isOpen_ball hS.1 hz hmax
  have h0eq := hconst (mem_ball_self one_pos)
  rw [h0eq, heq] at h0
  exact lt_irrefl 1 h0

end Papers.arxiv_2511_16702
