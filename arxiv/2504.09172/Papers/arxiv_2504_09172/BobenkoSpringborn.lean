module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwen Xiong, Xu Xu, "Generalized circle
   patterns on surfaces with cusps", arXiv:2504.09172 (v1), https://arxiv.org/abs/2504.09172.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DiscreteConformal.HyperbolicJacobian
public import Papers.arxiv_2504_09172.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Single-Triangle Geometry and Potential for Type `(1, 1, 1)` Hyperbolic Circle Patterns

Single-triangle hyperbolic trigonometry, Bobenko–Springborn conformal reparameterization
$u_f = \log \tanh(r_f / 2) \in (-\infty, 0)$, boundary angle limits on $(-\infty, 0)^2$,
symmetric negative-definite $2 \times 2$ angle-variation Jacobians, Glickenstein–Thomas
proportionality, and the single-edge Bobenko–Springborn variational potential for type $(1, 1, 1)$
hyperbolic triangles.

## Main declarations

- `GeneralizedCirclePattern.hypPosOrthant`, `GeneralizedCirclePattern.hypUVecOfRadius`,
  `GeneralizedCirclePattern.hypRadiusVecOfU`: positive radius orthant $(0, +\infty)^F$ and its
  smooth coordinate diffeomorphism with `GeneralizedCirclePattern.negOrthant F`, together with
  exponential-decay transfer from $u$-coordinates to $r$-coordinates.
- `GeneralizedCirclePattern.hypTriCoshLen`, `GeneralizedCirclePattern.hypTriLen`,
  `GeneralizedCirclePattern.hypTriCoshLenU`, `GeneralizedCirclePattern.hypTriLenU`: opposite side
  lengths in radius and conformal coordinates for a type $(1, 1, 1)$ hyperbolic triangle.
- `GeneralizedCirclePattern.hypTriHalfAngleU`, `GeneralizedCirclePattern.hypTriBetaLeftU`,
  `GeneralizedCirclePattern.hypTriBetaRightU`, `GeneralizedCirclePattern.hypTriBetaLeft`,
  `GeneralizedCirclePattern.hypTriBetaRight`: inner corner angles $\beta_1, \beta_2 \in (0, \pi)$,
  Gauss–Bonnet bound $\beta_1 + \beta_2 < \pi - \theta$, hyperbolic sine/cosine/cotangent laws, and
  boundary limits on $(-\infty, 0)^2$.
- `GeneralizedCirclePattern.hypTriWeightU`, `GeneralizedCirclePattern.hypTriDiagU`,
  `GeneralizedCirclePattern.hypTriJacobianU`, `GeneralizedCirclePattern.hypTriPotentialU`:
  off-diagonal derivative weight, Glickenstein–Thomas proportionality
  $\partial \beta_1 / \partial u_1 = -\cosh l_{12} \cdot \partial \beta_1 / \partial u_2$,
  symmetric negative-definite $2 \times 2$ Jacobian, and single-edge variational potential.

## Source correspondence

Corresponds to the single-triangle foundation of `20250412.tex`,
Section 1.1–1.2 and Section 2 (type $(1, 1, 1)$ hyperbolic circle-pattern triangle geometry,
Bobenko–Springborn functional building blocks, and Glickenstein–Thomas edge-variation identity).

-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2504_09172

namespace GeneralizedCirclePattern

/-! ### 1. Positive Radius Orthant and Smooth Reparameterization `(0, ∞) ≃ (-∞, 0)` -/

/-- Open positive radius orthant `(0, +∞)^F = {r : F → ℝ | ∀ f, 0 < r f}` for type `(1, 1, 1)`
hyperbolic circle-pattern radii. -/
def hypPosOrthant (F : Type*) : Set (F → ℝ) := {r | ∀ f, 0 < r f}

theorem hypPosOrthant_def (F : Type*) : hypPosOrthant F = {r : F → ℝ | ∀ f, 0 < r f} := rfl

@[simp, grind =]
theorem mem_hypPosOrthant_iff {F : Type*} {r : F → ℝ} :
    r ∈ hypPosOrthant F ↔ ∀ f, 0 < r f := Iff.rfl

/-- `hypPosOrthant F` is nonempty (`fun _ ↦ 1` has strictly positive coordinates). -/
theorem nonempty_hypPosOrthant (F : Type*) : (hypPosOrthant F).Nonempty :=
  ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩

/-- When `F` is nonempty, `0 ∉ hypPosOrthant F`. -/
theorem notMem_hypPosOrthant_zero {F : Type*} [Nonempty F] : (0 : F → ℝ) ∉ hypPosOrthant F :=
  fun h ↦ (lt_irrefl (0 : ℝ)) (h (Classical.arbitrary F))

/-- `hypPosOrthant F` is convex in `F → ℝ`. -/
theorem convex_hypPosOrthant (F : Type*) : Convex ℝ (hypPosOrthant F) := by
  intro x hx y hy a b ha hb hab f
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy f
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx f)) (mul_nonneg hb (hy f).le)

/-- For finite `F`, `hypPosOrthant F` is open in `F → ℝ`. -/
theorem isOpen_hypPosOrthant (F : Type*) [Finite F] : IsOpen (hypPosOrthant F) := by
  rw [show hypPosOrthant F = ⋂ f : F, {r : F → ℝ | 0 < r f} by ext r; simp]
  exact isOpen_iInter_of_finite fun f ↦ isOpen_lt continuous_const (continuous_apply f)

/-- Coordinatewise Bobenko–Springborn conformal map `u_f = log (tanh (r_f / 2))` on `F → ℝ`. -/
noncomputable def hypUVecOfRadius {F : Type*} (r : F → ℝ) (f : F) : ℝ :=
  DiscreteConformal.hyperUOfRadius (r f)

theorem hypUVecOfRadius_def {F : Type*} (r : F → ℝ) :
    hypUVecOfRadius r = fun f ↦ DiscreteConformal.hyperUOfRadius (r f) := rfl

@[simp, grind =]
theorem hypUVecOfRadius_apply {F : Type*} (r : F → ℝ) (f : F) :
    hypUVecOfRadius r f = DiscreteConformal.hyperUOfRadius (r f) := rfl

/-- Coordinatewise inverse radius map `r_f = arsinh (2 e^{u_f} / (1 - e^{2 u_f}))` on `F → ℝ`. -/
noncomputable def hypRadiusVecOfU {F : Type*} (u : F → ℝ) (f : F) : ℝ :=
  DiscreteConformal.hyperRadiusOfU (u f)

theorem hypRadiusVecOfU_def {F : Type*} (u : F → ℝ) :
    hypRadiusVecOfU u = fun f ↦ DiscreteConformal.hyperRadiusOfU (u f) := rfl

@[simp, grind =]
theorem hypRadiusVecOfU_apply {F : Type*} (u : F → ℝ) (f : F) :
    hypRadiusVecOfU u f = DiscreteConformal.hyperRadiusOfU (u f) := rfl

/-- `hypUVecOfRadius` maps `hypPosOrthant F` into `negOrthant F`. -/
theorem hypUVecOfRadius_mem_negOrthant {F : Type*} {r : F → ℝ} (hr : r ∈ hypPosOrthant F) :
    hypUVecOfRadius r ∈ negOrthant F := by
  rw [mem_negOrthant_iff]
  exact fun f ↦ DiscreteConformal.hyperUOfRadius_neg (hr f)

/-- `hypRadiusVecOfU` maps `negOrthant F` into `hypPosOrthant F`. -/
theorem hypRadiusVecOfU_mem_hypPosOrthant {F : Type*} {u : F → ℝ} (hu : u ∈ negOrthant F) :
    hypRadiusVecOfU u ∈ hypPosOrthant F := fun f ↦
  DiscreteConformal.hyperRadiusOfU_pos (mem_negOrthant_iff.mp hu f)

@[simp, grind =]
theorem hypRadiusVecOfU_hypUVecOfRadius {F : Type*} {r : F → ℝ} (hr : r ∈ hypPosOrthant F) :
    hypRadiusVecOfU (hypUVecOfRadius r) = r :=
  funext fun f ↦ DiscreteConformal.hyperRadiusOfU_hyperUOfRadius (hr f)

@[simp, grind =]
theorem hypUVecOfRadius_hypRadiusVecOfU {F : Type*} {u : F → ℝ} (hu : u ∈ negOrthant F) :
    hypUVecOfRadius (hypRadiusVecOfU u) = u :=
  funext fun f ↦ DiscreteConformal.hyperUOfRadius_hyperRadiusOfU (mem_negOrthant_iff.mp hu f)

/-- `hypUVecOfRadius` is injective on `hypPosOrthant F`. -/
theorem injOn_hypUVecOfRadius (F : Type*) :
    Set.InjOn (hypUVecOfRadius (F := F)) (hypPosOrthant F) :=
  fun _ hr₁ _ hr₂ heq ↦
    (hypRadiusVecOfU_hypUVecOfRadius hr₁).symm.trans
      ((congrArg hypRadiusVecOfU heq).trans (hypRadiusVecOfU_hypUVecOfRadius hr₂))

/-- `hypRadiusVecOfU` is injective on `negOrthant F`. -/
theorem injOn_hypRadiusVecOfU (F : Type*) : Set.InjOn (hypRadiusVecOfU (F := F)) (negOrthant F) :=
  fun _ hu₁ _ hu₂ heq ↦
    (hypUVecOfRadius_hypRadiusVecOfU hu₁).symm.trans
      ((congrArg hypUVecOfRadius heq).trans (hypUVecOfRadius_hypRadiusVecOfU hu₂))

/-- `hypUVecOfRadius` restricts to a bijection from `hypPosOrthant F` onto `negOrthant F`. -/
theorem bijOn_hypUVecOfRadius (F : Type*) :
    Set.BijOn (hypUVecOfRadius (F := F)) (hypPosOrthant F) (negOrthant F) :=
  ⟨fun _ hr ↦ hypUVecOfRadius_mem_negOrthant hr, injOn_hypUVecOfRadius F,
    fun u hu ↦ ⟨hypRadiusVecOfU u, hypRadiusVecOfU_mem_hypPosOrthant hu,
      hypUVecOfRadius_hypRadiusVecOfU hu⟩⟩

/-- `hypRadiusVecOfU` restricts to a bijection from `negOrthant F` onto `hypPosOrthant F`. -/
theorem bijOn_hypRadiusVecOfU (F : Type*) :
    Set.BijOn (hypRadiusVecOfU (F := F)) (negOrthant F) (hypPosOrthant F) :=
  ⟨fun _ hu ↦ hypRadiusVecOfU_mem_hypPosOrthant hu, injOn_hypRadiusVecOfU F,
    fun r hr ↦ ⟨hypUVecOfRadius r, hypUVecOfRadius_mem_negOrthant hr,
      hypRadiusVecOfU_hypUVecOfRadius hr⟩⟩

/-- Unique existence transfer between `r ∈ hypPosOrthant F` and `u ∈ negOrthant F`. -/
theorem existsUnique_hypPosOrthant_iff_negOrthant {F : Type*} {P : (F → ℝ) → Prop} :
    (∃! r : F → ℝ, r ∈ hypPosOrthant F ∧ P (hypUVecOfRadius r)) ↔
      ∃! u : F → ℝ, u ∈ negOrthant F ∧ P u := by
  constructor
  · rintro ⟨r, ⟨hr, hPr⟩, huniq⟩
    refine ⟨hypUVecOfRadius r, ⟨hypUVecOfRadius_mem_negOrthant hr, hPr⟩, fun u ⟨hu, hPu⟩ ↦ ?_⟩
    have hr' := huniq (hypRadiusVecOfU u)
      ⟨hypRadiusVecOfU_mem_hypPosOrthant hu, (hypUVecOfRadius_hypRadiusVecOfU hu).symm ▸ hPu⟩
    exact (hypUVecOfRadius_hypRadiusVecOfU hu).symm.trans (congrArg hypUVecOfRadius hr')
  · rintro ⟨u, ⟨hu, hPu⟩, huniq⟩
    refine ⟨hypRadiusVecOfU u,
      ⟨hypRadiusVecOfU_mem_hypPosOrthant hu, (hypUVecOfRadius_hypRadiusVecOfU hu).symm ▸ hPu⟩,
      fun r ⟨hr, hPr⟩ ↦ ?_⟩
    have hu' := huniq (hypUVecOfRadius r) ⟨hypUVecOfRadius_mem_negOrthant hr, hPr⟩
    exact (hypRadiusVecOfU_hypUVecOfRadius hr).symm.trans (congrArg hypRadiusVecOfU hu')

private lemma tanh_half_pos_of_pos {r : ℝ} (hr : 0 < r) : 0 < Real.tanh (r / 2) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr (half_pos hr)) (Real.cosh_pos (r / 2))

private lemma hasDerivAt_tanh_half (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.tanh (s / 2)) (1 / (2 * Real.cosh (x / 2) ^ 2)) x := by
  have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) x :=
    (hasDerivAt_id x).div_const 2
  have hs : HasDerivAt (fun s : ℝ ↦ Real.sinh (s / 2)) (Real.cosh (x / 2) * (1 / 2)) x :=
    ((Real.hasDerivAt_sinh (x / 2)).comp x hhalf).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hc : HasDerivAt (fun s : ℝ ↦ Real.cosh (s / 2)) (Real.sinh (x / 2) * (1 / 2)) x :=
    ((Real.hasDerivAt_cosh (x / 2)).comp x hhalf).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hdiv := (hs.div hc (Real.cosh_pos (x / 2)).ne').congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ Real.tanh_eq_sinh_div_cosh (s / 2))
  refine hdiv.congr_deriv ?_
  have hc_ne : Real.cosh (x / 2) ≠ 0 := (Real.cosh_pos (x / 2)).ne'
  have hsq : Real.cosh (x / 2) ^ 2 - Real.sinh (x / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (x / 2)
  field_simp
  linarith

/-- Derivative of `DiscreteConformal.hyperUOfRadius` on `(0, +∞)`:
$\frac{\mathrm{d}}{\mathrm{d}r} \log \tanh(r / 2) = \frac{1}{\sinh r}$. -/
theorem hasDerivAt_hyp_hyperUOfRadius {r : ℝ} (hr : 0 < r) :
    HasDerivAt DiscreteConformal.hyperUOfRadius (1 / Real.sinh r) r := by
  rw [funext DiscreteConformal.hyperUOfRadius_def]
  have ht_pos := tanh_half_pos_of_pos hr
  refine (((Real.hasDerivAt_log ht_pos.ne').comp r (hasDerivAt_tanh_half r)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  have hs_ne : Real.sinh (r / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (half_pos hr)).ne'
  have hc_ne : Real.cosh (r / 2) ≠ 0 := (Real.cosh_pos (r / 2)).ne'
  have h2 : Real.sinh r = 2 * Real.sinh (r / 2) * Real.cosh (r / 2) := by
    conv_lhs => rw [show r = 2 * (r / 2) by ring, Real.sinh_two_mul]
  rw [h2]; field_simp

/-- Derivative of `DiscreteConformal.hyperRadiusOfU` on `(-∞, 0)`:
$\frac{\mathrm{d}r}{\mathrm{d}u} = \sinh r(u)$. -/
theorem hasDerivAt_hyp_hyperRadiusOfU {u : ℝ} (hu : u < 0) :
    HasDerivAt DiscreteConformal.hyperRadiusOfU
      (Real.sinh (DiscreteConformal.hyperRadiusOfU u)) u := by
  have hd : 1 - (1 : ℝ) * Real.exp (2 * u) ≠ 0 :=
    (DiscreteConformal.one_sub_mul_exp_two_pos (Or.inr rfl) fun _ ↦ hu).ne'
  have hcomp : HasDerivAt DiscreteConformal.hyperRadiusOfU _ u :=
    ((Real.hasDerivAt_arsinh (DiscreteConformal.hyperVertexSinh 1 u)).comp u
      (DiscreteConformal.hasDerivAt_hyperVertexSinh hd)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ DiscreteConformal.hyperRadiusOfU_def t)
  refine hcomp.congr_deriv ?_
  have hc_pos := DiscreteConformal.hyperVertexCosh_pos (Or.inr rfl) (fun _ ↦ hu)
  have hsq : 1 + DiscreteConformal.hyperVertexSinh 1 u ^ 2 =
      DiscreteConformal.hyperVertexCosh 1 u ^ 2 := by
    linarith [DiscreteConformal.hyperVertexCosh_sq_sub_mul_sinh_sq (Or.inr rfl) hd]
  rw [hsq, Real.sqrt_sq hc_pos.le, DiscreteConformal.sinh_hyperRadiusOfU]
  have hc_ne := hc_pos.ne'
  field_simp

/-- `DiscreteConformal.hyperUOfRadius` is `C^∞` at every `r > 0`. -/
theorem contDiffAt_hyp_hyperUOfRadius {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ ⊤ DiscreteConformal.hyperUOfRadius r := by
  rw [funext DiscreteConformal.hyperUOfRadius_def]
  have hhalf : ContDiff ℝ ⊤ (fun s : ℝ ↦ s / 2) := contDiff_id.div_const 2
  have htanh : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ Real.tanh (s / 2)) r := by
    rw [funext fun s ↦ Real.tanh_eq_sinh_div_cosh (s / 2)]
    exact (Real.contDiff_sinh.comp hhalf).contDiffAt.div
      (Real.contDiff_cosh.comp hhalf).contDiffAt (Real.cosh_pos (r / 2)).ne'
  exact htanh.log (tanh_half_pos_of_pos hr).ne'

/-- `DiscreteConformal.hyperUOfRadius` is `ContDiffOn ℝ ⊤` on `Set.Ioi 0`. -/
theorem contDiffOn_hyp_hyperUOfRadius :
    ContDiffOn ℝ ⊤ DiscreteConformal.hyperUOfRadius (Ioi 0) :=
  fun _ hr ↦ (contDiffAt_hyp_hyperUOfRadius hr).contDiffWithinAt

/-- `DiscreteConformal.hyperRadiusOfU` is `C^∞` at every `u < 0`. -/
theorem contDiffAt_hyp_hyperRadiusOfU {u : ℝ} (hu : u < 0) :
    ContDiffAt ℝ ⊤ DiscreteConformal.hyperRadiusOfU u := by
  have heq : DiscreteConformal.hyperRadiusOfU =
      fun t : ℝ ↦ Real.arsinh (2 * Real.exp t / (1 - Real.exp (2 * t))) := by
    ext t; rw [DiscreteConformal.hyperRadiusOfU_def, DiscreteConformal.hyperVertexSinh_one]
  rw [heq]
  have hd_pos : 0 < 1 - Real.exp (2 * u) := by
    simpa using DiscreteConformal.one_sub_mul_exp_two_pos (Or.inr rfl) fun _ ↦ hu
  have hrat : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ 2 * Real.exp t / (1 - Real.exp (2 * t))) u :=
    (contDiff_const.mul Real.contDiff_exp).contDiffAt.div
      (contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt
      hd_pos.ne'
  exact Real.contDiff_arsinh.contDiffAt.comp u hrat

/-- `DiscreteConformal.hyperRadiusOfU` is `ContDiffOn ℝ ⊤` on `Set.Iio 0`. -/
theorem contDiffOn_hyp_hyperRadiusOfU :
    ContDiffOn ℝ ⊤ DiscreteConformal.hyperRadiusOfU (Iio 0) :=
  fun _ hu ↦ (contDiffAt_hyp_hyperRadiusOfU hu).contDiffWithinAt

/-- `hypUVecOfRadius` is `ContDiffOn ℝ ⊤` on `hypPosOrthant F`. -/
theorem contDiffOn_hypUVecOfRadius (F : Type*) [Fintype F] :
    ContDiffOn ℝ ⊤ (hypUVecOfRadius (F := F)) (hypPosOrthant F) :=
  contDiffOn_pi.mpr fun f ↦ contDiffOn_hyp_hyperUOfRadius.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) f).contDiff.contDiffOn
    fun _ hr ↦ hr f

/-- `hypRadiusVecOfU` is `ContDiffOn ℝ ⊤` on `negOrthant F`. -/
theorem contDiffOn_hypRadiusVecOfU (F : Type*) [Fintype F] :
    ContDiffOn ℝ ⊤ (hypRadiusVecOfU (F := F)) (negOrthant F) :=
  contDiffOn_pi.mpr fun f ↦ contDiffOn_hyp_hyperRadiusOfU.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) f).contDiff.contDiffOn
    fun _ hu ↦ mem_negOrthant_iff.mp hu f

/-- Radius ODE vector field $r_f' = \sinh(r_f) \, w_f(\mathrm{hypUVecOfRadius}(r))$ for type
`(1, 1, 1)` hyperbolic circle-pattern flows. -/
noncomputable def hypRadiusFlowField {F : Type*} (w : (F → ℝ) → (F → ℝ)) (r : F → ℝ) (f : F) : ℝ :=
  Real.sinh (r f) * w (hypUVecOfRadius r) f

theorem hypRadiusFlowField_def {F : Type*} (w : (F → ℝ) → (F → ℝ)) (r : F → ℝ) :
    hypRadiusFlowField w r = fun f ↦ Real.sinh (r f) * w (hypUVecOfRadius r) f := rfl

@[simp, grind =]
theorem hypRadiusFlowField_apply {F : Type*} (w : (F → ℝ) → (F → ℝ)) (r : F → ℝ) (f : F) :
    hypRadiusFlowField w r f = Real.sinh (r f) * w (hypUVecOfRadius r) f := rfl

@[grind =]
theorem hypRadiusFlowField_eq_genRadiusFlowFactor {F : Type*} (w : (F → ℝ) → (F → ℝ))
    (r : F → ℝ) (f : F) :
    hypRadiusFlowField w r f = w (hypUVecOfRadius r) f * genRadiusFlowFactor 1 1 (r f) := by
  rw [hypRadiusFlowField_apply, genRadiusFlowFactor_def, Real.sinh_eq]; push_cast; ring

/-- Pushing a global forward ODE solution `r` of `hypRadiusFlowField w` on `hypPosOrthant F`
through `hypUVecOfRadius` yields a global forward solution of `w` on `negOrthant F`. -/
theorem hypUVecOfRadius_isGlobalForwardODESol {F : Type*} [Fintype F]
    {w : (F → ℝ) → (F → ℝ)} {r₀ : F → ℝ} {r : ℝ → F → ℝ}
    (hr : ODE.IsGlobalForwardODESol (hypRadiusFlowField w) (hypPosOrthant F) r₀ r) :
    ODE.IsGlobalForwardODESol w (negOrthant F) (hypUVecOfRadius r₀)
      (fun t ↦ hypUVecOfRadius (r t)) := by
  refine ⟨congrArg hypUVecOfRadius hr.apply_zero,
    fun t ht ↦ hypUVecOfRadius_mem_negOrthant (hr.mem_domain ht), fun t ht ↦ ?_⟩
  rw [hasDerivWithinAt_pi]; intro f
  have hcomp := (hasDerivAt_hyp_hyperUOfRadius (hr.mem_domain ht f)).comp_hasDerivWithinAt t
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) f).hasFDerivAt.comp_hasDerivWithinAt
      t (hr.hasDerivWithinAt ht))
  refine hcomp.congr_deriv ?_
  simp only [hypRadiusFlowField_apply, ContinuousLinearMap.proj_apply]
  have hs_ne : Real.sinh (r t f) ≠ 0 := (Real.sinh_pos_iff.mpr (hr.mem_domain ht f)).ne'
  field_simp

/-- Pushing a global forward ODE solution `u` on `negOrthant F` through `hypRadiusVecOfU` yields a
global forward solution of `hypRadiusFlowField w` on `hypPosOrthant F`. -/
theorem isGlobalForwardODESol_hypRadiusVecOfU {F : Type*} [Fintype F] {w : (F → ℝ) → (F → ℝ)}
    {u₀ : F → ℝ} {u : ℝ → F → ℝ} (hu : ODE.IsGlobalForwardODESol w (negOrthant F) u₀ u) :
    ODE.IsGlobalForwardODESol (hypRadiusFlowField w) (hypPosOrthant F) (hypRadiusVecOfU u₀)
      (fun t ↦ hypRadiusVecOfU (u t)) := by
  refine ⟨congrArg hypRadiusVecOfU hu.apply_zero,
    fun t ht ↦ hypRadiusVecOfU_mem_hypPosOrthant (hu.mem_domain ht), fun t ht ↦ ?_⟩
  rw [hasDerivWithinAt_pi]; intro f
  have hcomp := (hasDerivAt_hyp_hyperRadiusOfU (hu.mem_domain ht f)).comp_hasDerivWithinAt t
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) f).hasFDerivAt.comp_hasDerivWithinAt
      t (hu.hasDerivWithinAt ht))
  refine hcomp.congr_deriv ?_
  simp only [hypRadiusFlowField_apply, hypRadiusVecOfU_apply, ContinuousLinearMap.proj_apply,
    hypUVecOfRadius_hypRadiusVecOfU (hu.mem_domain ht)]

private lemma abs_hyperRadiusOfU_sub_le {δ : ℝ} (hδ : 0 < δ) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ≤ -δ) (hu₂ : u₂ ≤ -δ) :
    |DiscreteConformal.hyperRadiusOfU u₁ - DiscreteConformal.hyperRadiusOfU u₂| ≤
      (-1 / Real.sinh (-δ)) * |u₁ - u₂| := by
  have hsinh_neg : Real.sinh (-δ) < 0 := Real.sinh_neg_iff.mpr (neg_lt_zero.mpr hδ)
  have hderiv_le : ∀ x ≤ -δ,
      |Real.sinh (DiscreteConformal.hyperRadiusOfU x)| ≤ -1 / Real.sinh (-δ) := fun x hx ↦ by
    have hx_neg : x < 0 := hx.trans_lt (neg_lt_zero.mpr hδ)
    have hpos : 0 < Real.sinh (DiscreteConformal.hyperRadiusOfU x) :=
      Real.sinh_pos_iff.mpr (DiscreteConformal.hyperRadiusOfU_pos hx_neg)
    rw [abs_of_pos hpos, DiscreteConformal.sinh_hyperRadiusOfU]
    have h1 : DiscreteConformal.hyperVertexSinh 1 x = -1 / Real.sinh x := by
      have hsu : Real.sinh x ≠ 0 := Real.sinh_ne_zero.mpr hx_neg.ne
      have hexp2 : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [two_mul, Real.exp_add, sq]
      have hd : 1 - Real.exp x ^ 2 ≠ 0 := by
        intro h0
        have h1' : Real.exp (2 * x) = Real.exp 0 := by rw [Real.exp_zero]; linarith
        exact hx_neg.ne (by linarith [Real.exp_injective h1'])
      rw [DiscreteConformal.hyperVertexSinh_one, hexp2, div_eq_div_iff hd hsu,
        Real.sinh_eq, Real.exp_neg]
      have := Real.exp_ne_zero x; field_simp; ring
    rw [h1, neg_div, neg_div, neg_le_neg_iff, one_div, one_div, ← neg_le_neg_iff, ← inv_neg,
      ← inv_neg]
    exact inv_anti₀ (neg_pos.mpr hsinh_neg) (neg_le_neg (Real.sinh_le_sinh.mpr hx))
  wlog hle : u₁ ≤ u₂ generalizing u₁ u₂
  · rw [abs_sub_comm, abs_sub_comm u₁ u₂]; exact this hu₂ hu₁ (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hcont : ContinuousOn DiscreteConformal.hyperRadiusOfU (Icc u₁ u₂) :=
      contDiffOn_hyp_hyperRadiusOfU.continuousOn.mono fun x hx ↦
        (hx.2.trans hu₂).trans_lt (neg_lt_zero.mpr hδ)
    have hder : ∀ x ∈ Ioo u₁ u₂, HasDerivAt DiscreteConformal.hyperRadiusOfU
        (Real.sinh (DiscreteConformal.hyperRadiusOfU x)) x :=
      fun x hx ↦ hasDerivAt_hyp_hyperRadiusOfU ((hx.2.le.trans hu₂).trans_lt (neg_lt_zero.mpr hδ))
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope DiscreteConformal.hyperRadiusOfU
      (fun x ↦ Real.sinh (DiscreteConformal.hyperRadiusOfU x)) hlt hcont hder
    have hpos_diff : 0 < u₂ - u₁ := sub_pos.mpr hlt
    have habs_slope : |DiscreteConformal.hyperRadiusOfU u₂ - DiscreteConformal.hyperRadiusOfU u₁| =
        |Real.sinh (DiscreteConformal.hyperRadiusOfU ξ)| * (u₂ - u₁) := by
      have heq : DiscreteConformal.hyperRadiusOfU u₂ - DiscreteConformal.hyperRadiusOfU u₁ =
          Real.sinh (DiscreteConformal.hyperRadiusOfU ξ) * (u₂ - u₁) :=
        ((eq_div_iff hpos_diff.ne').mp hslope).symm
      rw [heq, abs_mul, abs_of_pos hpos_diff]
    rw [abs_sub_comm, habs_slope, abs_sub_comm, abs_of_pos hpos_diff]
    exact mul_le_mul_of_nonneg_right (hderiv_le ξ (hξ.2.le.trans hu₂)) hpos_diff.le

/-- **Exponential convergence transfer from conformal coordinates `u` to geodesic radii
`r ∈ hypPosOrthant F`**. -/
theorem exists_hypRadius_exp_decay_of_uVec_exp_decay {F : Type*} [Fintype F] {u : ℝ → F → ℝ}
    {rStar : F → ℝ} (hrStar : rStar ∈ hypPosOrthant F) {C α : ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_mem : ∀ t ≥ (0 : ℝ), u t ∈ negOrthant F)
    (hC : 0 < C) (hα : 0 < α)
    (hdec : ∀ t ≥ (0 : ℝ), ‖u t - hypUVecOfRadius rStar‖ ≤ C * Real.exp (-α * t)) :
    ∃ C' > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖hypRadiusVecOfU (u t) - rStar‖ ≤ C' * Real.exp (-α * t) := by
  by_cases hF : Nonempty F
  · have : Nonempty F := hF
    let uStar : F → ℝ := hypUVecOfRadius rStar
    have huStar_neg : uStar ∈ negOrthant F := hypUVecOfRadius_mem_negOrthant hrStar
    let δ₀ : ℝ := (Finset.univ.inf' Finset.univ_nonempty fun f ↦ -uStar f) / 2
    have hδ₀_pos : 0 < δ₀ := half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun f _ ↦
      neg_pos.mpr (huStar_neg f))
    have huStar_le : ∀ f : F, uStar f ≤ -2 * δ₀ := fun f ↦ by
      have hle : 2 * δ₀ ≤ -uStar f := by
        dsimp [δ₀]; linarith [Finset.inf'_le (fun g ↦ -uStar g) (Finset.mem_univ f)]
      linarith
    let Llip : ℝ := -1 / Real.sinh (-δ₀)
    have hLlip_pos : 0 < Llip :=
      div_pos_of_neg_of_neg (by norm_num) (Real.sinh_neg_iff.mpr (neg_lt_zero.mpr hδ₀_pos))
    let T₁ : ℝ := max 0 (Real.log (C / δ₀) / α)
    have htail : ∀ t ≥ T₁, ‖hypRadiusVecOfU (u t) - rStar‖ ≤ (Llip * C) * Real.exp (-α * t) := by
      intro t ht
      have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
      have hexp_le : C * Real.exp (-α * t) ≤ δ₀ := by
        have hmul : Real.log (C / δ₀) ≤ α * t := by
          rw [mul_comm]; exact (div_le_iff₀ hα).mp ((le_max_right _ _).trans ht)
        have hexp : C / δ₀ ≤ Real.exp (α * t) := by
          rw [← Real.exp_log (div_pos hC hδ₀_pos)]; exact Real.exp_le_exp.mpr hmul
        have hC_le : C ≤ δ₀ * Real.exp (α * t) := by
          rw [mul_comm]; exact (div_le_iff₀ hδ₀_pos).mp hexp
        calc C * Real.exp (-α * t)
            ≤ (δ₀ * Real.exp (α * t)) * Real.exp (-α * t) :=
              mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
          _ = δ₀ * (Real.exp (α * t) * Real.exp (-α * t)) := by ring
          _ = δ₀ := by
              rw [← Real.exp_add, show α * t + -α * t = 0 by ring, Real.exp_zero, mul_one]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun f ↦ ?_
      have hcoord : |u t f - uStar f| ≤ C * Real.exp (-α * t) :=
        (norm_le_pi_norm (u t - uStar) f).trans (hdec t ht0)
      have hutf_le : u t f ≤ -δ₀ := by
        linarith [(le_abs_self (u t f - uStar f)).trans (hcoord.trans hexp_le), huStar_le f]
      have hlip : |DiscreteConformal.hyperRadiusOfU (u t f) -
            DiscreteConformal.hyperRadiusOfU (uStar f)| ≤ Llip * |u t f - uStar f| :=
        abs_hyperRadiusOfU_sub_le hδ₀_pos hutf_le (by linarith [huStar_le f])
      have hrStar_f : DiscreteConformal.hyperRadiusOfU (uStar f) = rStar f :=
        congrFun (hypRadiusVecOfU_hypUVecOfRadius hrStar) f
      calc ‖(hypRadiusVecOfU (u t) - rStar) f‖
          = |DiscreteConformal.hyperRadiusOfU (u t f) -
              DiscreteConformal.hyperRadiusOfU (uStar f)| := by
            rw [Pi.sub_apply, Real.norm_eq_abs, hypRadiusVecOfU_apply, hrStar_f]
        _ ≤ Llip * |u t f - uStar f| := hlip
        _ ≤ Llip * (C * Real.exp (-α * t)) := mul_le_mul_of_nonneg_left hcoord hLlip_pos.le
        _ = (Llip * C) * Real.exp (-α * t) := by ring
    have hr_cont : ContinuousOn (fun t : ℝ ↦ ‖hypRadiusVecOfU (u t) - rStar‖) (Icc 0 T₁) := by
      refine continuous_norm.comp_continuousOn ((continuousOn_pi.mpr fun f ↦ ?_).sub
        continuousOn_const)
      exact contDiffOn_hyp_hyperRadiusOfU.continuousOn.comp
        ((continuous_apply f).comp_continuousOn (hu_cont.mono fun _ ht ↦ mem_Ici.mpr ht.1))
        fun t ht ↦ hu_mem t ht.1 f
    obtain ⟨t_max, ht_mem, ht_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, le_max_left 0 _⟩ hr_cont
    let gmax : ℝ := ‖hypRadiusVecOfU (u t_max) - rStar‖
    let C' : ℝ := max 1 (max (gmax * Real.exp (α * T₁)) (Llip * C))
    refine ⟨C', zero_lt_one.trans_le (le_max_left _ _), fun t ht ↦ ?_⟩
    rcases le_or_gt t T₁ with hle | hgt
    · have hexp1 : 1 ≤ Real.exp (α * T₁) * Real.exp (-α * t) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
      calc ‖hypRadiusVecOfU (u t) - rStar‖ ≤ gmax := ht_max ⟨ht, hle⟩
        _ = gmax * 1 := (mul_one _).symm
        _ ≤ gmax * (Real.exp (α * T₁) * Real.exp (-α * t)) :=
            mul_le_mul_of_nonneg_left hexp1 (norm_nonneg _)
        _ = (gmax * Real.exp (α * T₁)) * Real.exp (-α * t) := by ring
        _ ≤ C' * Real.exp (-α * t) := mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
    · exact (htail t hgt.le).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
  · have : IsEmpty F := not_nonempty_iff.mp hF
    refine ⟨C, hC, fun t _ ↦ ?_⟩
    rw [Subsingleton.elim (hypRadiusVecOfU (u t) - rStar) 0, norm_zero]; positivity

/-! ### 2. Type `(1, 1, 1)` Hyperbolic Triangle Geometry, Laws, and Boundary Limits -/

private lemma cos_lt_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : Real.cos θ < 1 := by
  have h := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  rwa [Real.cos_zero] at h

private lemma neg_one_lt_cos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : -1 < Real.cos θ := by
  have h := Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ (right_mem_Icc.mpr Real.pi_pos.le) hθ.2
  rwa [Real.cos_pi] at h

private lemma sin_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2

private lemma sin_half_pos_of_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (half_pos hθ.1) (by linarith [hθ.2, Real.pi_pos])

private lemma cos_half_pos_of_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.cos (θ / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩

private lemma cot_half_pos_of_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.cot (θ / 2) := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (cos_half_pos_of_Ioo hθ) (sin_half_pos_of_Ioo hθ)

private lemma arctan_cot_half_of_Ioo {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    Real.arctan (Real.cot (θ / 2)) = (Real.pi - θ) / 2 := by
  have htan : Real.cot (θ / 2) = Real.tan ((Real.pi - θ) / 2) := by
    rw [show (Real.pi - θ) / 2 = Real.pi / 2 - θ / 2 by ring, Real.tan_eq_sin_div_cos,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, ← Real.cot_eq_cos_div_sin]
  rw [htan]
  exact Real.arctan_tan (by linarith [hθ.2, Real.pi_pos]) (by linarith [hθ.1])

/-- Hyperbolic cosine of the opposite side $l_{12}$ in a type `(1, 1, 1)` hyperbolic triangle with
side lengths $r_1, r_2 > 0$ and included angle $\theta \in (0, \pi)$:
$\cosh l_{12} = \cosh r_1 \cosh r_2 - \sinh r_1 \sinh r_2 \cos \theta$. -/
noncomputable def hypTriCoshLen (θ r₁ r₂ : ℝ) : ℝ :=
  Real.cosh r₁ * Real.cosh r₂ - Real.sinh r₁ * Real.sinh r₂ * Real.cos θ
lemma hypTriCoshLen_def (θ r₁ r₂ : ℝ) :
    hypTriCoshLen θ r₁ r₂ =
      Real.cosh r₁ * Real.cosh r₂ - Real.sinh r₁ * Real.sinh r₂ * Real.cos θ := rfl

/-- Opposite side length $l_{12} = \mathrm{arcosh}(\mathrm{hypTriCoshLen}\,\theta\,r_1\,r_2)$
in a type `(1, 1, 1)` hyperbolic triangle. -/
noncomputable def hypTriLen (θ r₁ r₂ : ℝ) : ℝ := Real.arcosh (hypTriCoshLen θ r₁ r₂)
lemma hypTriLen_def (θ r₁ r₂ : ℝ) : hypTriLen θ r₁ r₂ = Real.arcosh (hypTriCoshLen θ r₁ r₂) := rfl

/-- Symmetry of `hypTriCoshLen` in `r₁` and `r₂`. -/
lemma hypTriCoshLen_comm (θ r₁ r₂ : ℝ) : hypTriCoshLen θ r₁ r₂ = hypTriCoshLen θ r₂ r₁ := by
  rw [hypTriCoshLen_def, hypTriCoshLen_def]; ring

/-- Symmetry of `hypTriLen` in `r₁` and `r₂`. -/
lemma hypTriLen_comm (θ r₁ r₂ : ℝ) : hypTriLen θ r₁ r₂ = hypTriLen θ r₂ r₁ := by
  rw [hypTriLen_def, hypTriLen_def, hypTriCoshLen_comm]

/-- Hyperbolic Pythagorean identity $\cosh l_{12} = \cosh r_1 \cosh r_2$ at $\theta = \pi / 2$. -/
@[simp, grind =]
theorem hypTriCoshLen_pi_div_two (r₁ r₂ : ℝ) :
    hypTriCoshLen (Real.pi / 2) r₁ r₂ = Real.cosh r₁ * Real.cosh r₂ := by
  rw [hypTriCoshLen_def, Real.cos_pi_div_two, mul_zero, sub_zero]

private lemma hypTriCoshLen_eq_cosh_sub_add (θ r₁ r₂ : ℝ) :
    hypTriCoshLen θ r₁ r₂ =
      Real.cosh (r₁ - r₂) + Real.sinh r₁ * Real.sinh r₂ * (1 - Real.cos θ) := by
  rw [hypTriCoshLen_def, Real.cosh_sub]; ring

/-- For $\theta \in (0, \pi)$ and $r_1, r_2 > 0$, `1 < hypTriCoshLen θ r₁ r₂`. -/
theorem one_lt_hypTriCoshLen {θ r₁ r₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) : 1 < hypTriCoshLen θ r₁ r₂ := by
  rw [hypTriCoshLen_eq_cosh_sub_add]
  have hpos : 0 < Real.sinh r₁ * Real.sinh r₂ * (1 - Real.cos θ) :=
    mul_pos (mul_pos (Real.sinh_pos_iff.mpr hr₁) (Real.sinh_pos_iff.mpr hr₂))
      (sub_pos.mpr (cos_lt_one_of_mem_Ioo hθ))
  linarith [Real.one_le_cosh (r₁ - r₂)]

/-- Strict positivity of `hypTriLen θ r₁ r₂` for $\theta \in (0, \pi)$ and $r_1, r_2 > 0$. -/
theorem hypTriLen_pos {θ r₁ r₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    0 < hypTriLen θ r₁ r₂ :=
  Real.arcosh_pos (one_lt_hypTriCoshLen hθ hr₁ hr₂)

@[simp, grind =]
theorem cosh_hypTriLen {θ r₁ r₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Real.cosh (hypTriLen θ r₁ r₂) = hypTriCoshLen θ r₁ r₂ :=
  Real.cosh_arcosh (one_lt_hypTriCoshLen hθ hr₁ hr₂).le

/-- Strict positivity of `sinh (hypTriLen θ r₁ r₂)` for $\theta \in (0, \pi)$ and $r_1, r_2 > 0$. -/
theorem sinh_hypTriLen_pos {θ r₁ r₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    0 < Real.sinh (hypTriLen θ r₁ r₂) :=
  Real.sinh_pos_iff.mpr (hypTriLen_pos hθ hr₁ hr₂)

/-- Hyperbolic cosine of $l_{12}$ in Bobenko–Springborn conformal coordinates $u_1, u_2 < 0$:
$\cosh l_{12} = C_1 C_2 - S_1 S_2 \cos \theta$ where $C_i = \frac{1 + e^{2 u_i}}{1 - e^{2 u_i}}$ and
$S_i = \frac{2 e^{u_i}}{1 - e^{2 u_i}}$. -/
noncomputable def hypTriCoshLenU (θ u₁ u₂ : ℝ) : ℝ :=
  DiscreteConformal.hyperVertexCosh 1 u₁ * DiscreteConformal.hyperVertexCosh 1 u₂ -
    DiscreteConformal.hyperVertexSinh 1 u₁ * DiscreteConformal.hyperVertexSinh 1 u₂ * Real.cos θ
lemma hypTriCoshLenU_def (θ u₁ u₂ : ℝ) :
    hypTriCoshLenU θ u₁ u₂ =
      DiscreteConformal.hyperVertexCosh 1 u₁ * DiscreteConformal.hyperVertexCosh 1 u₂ -
        DiscreteConformal.hyperVertexSinh 1 u₁ * DiscreteConformal.hyperVertexSinh 1 u₂ *
          Real.cos θ := rfl

/-- Symmetry of `hypTriCoshLenU` in `u₁` and `u₂`. -/
lemma hypTriCoshLenU_comm (θ u₁ u₂ : ℝ) : hypTriCoshLenU θ u₁ u₂ = hypTriCoshLenU θ u₂ u₁ := by
  rw [hypTriCoshLenU_def, hypTriCoshLenU_def]; ring

@[simp, grind =]
theorem hypTriCoshLenU_hyperUOfRadius {θ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    hypTriCoshLenU θ (DiscreteConformal.hyperUOfRadius r₁)
        (DiscreteConformal.hyperUOfRadius r₂) = hypTriCoshLen θ r₁ r₂ := by
  rw [hypTriCoshLenU_def, hypTriCoshLen_def,
    DiscreteConformal.hyperVertexCosh_one_hyperUOfRadius hr₁,
    DiscreteConformal.hyperVertexCosh_one_hyperUOfRadius hr₂,
    DiscreteConformal.hyperVertexSinh_one_hyperUOfRadius hr₁,
    DiscreteConformal.hyperVertexSinh_one_hyperUOfRadius hr₂]

@[simp, grind =]
theorem hypTriCoshLen_hyperRadiusOfU {θ u₁ u₂ : ℝ} (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    hypTriCoshLen θ (DiscreteConformal.hyperRadiusOfU u₁)
        (DiscreteConformal.hyperRadiusOfU u₂) = hypTriCoshLenU θ u₁ u₂ := by
  rw [hypTriCoshLen_def, hypTriCoshLenU_def,
    DiscreteConformal.cosh_hyperRadiusOfU hu₁, DiscreteConformal.cosh_hyperRadiusOfU hu₂,
    DiscreteConformal.sinh_hyperRadiusOfU, DiscreteConformal.sinh_hyperRadiusOfU]

/-- Compact hyperbolic identity $\cosh l_{12} = \frac{\cosh u_1 \cosh u_2 - \cos \theta}
{\sinh u_1 \sinh u_2}$ for $u_1, u_2 \ne 0$. -/
theorem hypTriCoshLenU_eq_cosh_div_sinh (θ : ℝ) {u₁ u₂ : ℝ} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) :
    hypTriCoshLenU θ u₁ u₂ =
      (Real.cosh u₁ * Real.cosh u₂ - Real.cos θ) / (Real.sinh u₁ * Real.sinh u₂) := by
  have hs₁ : Real.sinh u₁ ≠ 0 := Real.sinh_ne_zero.mpr hu₁
  have hs₂ : Real.sinh u₂ ≠ 0 := Real.sinh_ne_zero.mpr hu₂
  have hc : ∀ u : ℝ, u ≠ 0 →
      DiscreteConformal.hyperVertexCosh 1 u = -Real.cosh u / Real.sinh u := fun u hu ↦ by
    have hsu : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu
    have hexp2 : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
    have hd : 1 - Real.exp u ^ 2 ≠ 0 := by
      intro h0
      have h1 : Real.exp (2 * u) = Real.exp 0 := by rw [Real.exp_zero]; linarith
      exact hu (by linarith [Real.exp_injective h1])
    rw [DiscreteConformal.hyperVertexCosh_one, hexp2, div_eq_div_iff hd hsu,
      Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    have := Real.exp_ne_zero u; field_simp; ring
  have hs : ∀ u : ℝ, u ≠ 0 →
      DiscreteConformal.hyperVertexSinh 1 u = -1 / Real.sinh u := fun u hu ↦ by
    have hsu : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu
    have hexp2 : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
    have hd : 1 - Real.exp u ^ 2 ≠ 0 := by
      intro h0
      have h1 : Real.exp (2 * u) = Real.exp 0 := by rw [Real.exp_zero]; linarith
      exact hu (by linarith [Real.exp_injective h1])
    rw [DiscreteConformal.hyperVertexSinh_one, hexp2, div_eq_div_iff hd hsu,
      Real.sinh_eq, Real.exp_neg]
    have := Real.exp_ne_zero u; field_simp; ring
  rw [hypTriCoshLenU_def, hc u₁ hu₁, hc u₂ hu₂, hs u₁ hu₁, hs u₂ hu₂]
  field_simp

/-- For $\theta \in (0, \pi)$ and $u_1, u_2 < 0$, `1 < hypTriCoshLenU θ u₁ u₂`. -/
theorem one_lt_hypTriCoshLenU {θ u₁ u₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) : 1 < hypTriCoshLenU θ u₁ u₂ := by
  rw [← hypTriCoshLen_hyperRadiusOfU hu₁ hu₂]
  exact one_lt_hypTriCoshLen hθ (DiscreteConformal.hyperRadiusOfU_pos hu₁)
    (DiscreteConformal.hyperRadiusOfU_pos hu₂)

/-- Lower bound $\cosh l_{12} \ge \frac{1 - \cos \theta}{\sinh u_1 \sinh u_2}$ for
$u_1, u_2 < 0$: as $u_1 \to 0^-$ with $u_2 \ge L$, $\cosh l_{12} \to +\infty$. -/
theorem hypTriCoshLenU_ge_one_sub_cos_div {θ u₁ u₂ : ℝ}
    (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    (1 - Real.cos θ) / (Real.sinh u₁ * Real.sinh u₂) ≤ hypTriCoshLenU θ u₁ u₂ := by
  rw [hypTriCoshLenU_eq_cosh_div_sinh θ hu₁.ne hu₂.ne]
  have hs₁ : Real.sinh u₁ < 0 := Real.sinh_neg_iff.mpr hu₁
  have hs₂ : Real.sinh u₂ < 0 := Real.sinh_neg_iff.mpr hu₂
  refine div_le_div_of_nonneg_right ?_ (mul_pos_of_neg_of_neg hs₁ hs₂).le
  linarith [mul_le_mul (Real.one_le_cosh u₁) (Real.one_le_cosh u₂) zero_le_one
    (Real.cosh_pos u₁).le]

/-- Opposite side length $l_{12}$ in conformal coordinates $u_1, u_2$. -/
noncomputable def hypTriLenU (θ u₁ u₂ : ℝ) : ℝ :=
  Real.arcosh (hypTriCoshLenU θ u₁ u₂)

lemma hypTriLenU_def (θ u₁ u₂ : ℝ) :
    hypTriLenU θ u₁ u₂ = Real.arcosh (hypTriCoshLenU θ u₁ u₂) := rfl

@[simp, grind =]
theorem cosh_hypTriLenU {θ u₁ u₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    Real.cosh (hypTriLenU θ u₁ u₂) = hypTriCoshLenU θ u₁ u₂ :=
  Real.cosh_arcosh (one_lt_hypTriCoshLenU hθ hu₁ hu₂).le

/-- Bobenko–Springborn single-variable half-angle building block
$f_\theta(x) = \arctan(\cot(\theta / 2) \tanh(x / 2))$. -/
noncomputable def hypTriHalfAngleU (θ x : ℝ) : ℝ :=
  Real.arctan (Real.cot (θ / 2) * Real.tanh (x / 2))

lemma hypTriHalfAngleU_def (θ x : ℝ) :
    hypTriHalfAngleU θ x = Real.arctan (Real.cot (θ / 2) * Real.tanh (x / 2)) := rfl

@[simp, grind =]
lemma hypTriHalfAngleU_zero (θ : ℝ) : hypTriHalfAngleU θ 0 = 0 := by
  simp [hypTriHalfAngleU_def]

@[simp, grind =]
lemma hypTriHalfAngleU_neg (θ x : ℝ) : hypTriHalfAngleU θ (-x) = -hypTriHalfAngleU θ x := by
  rw [hypTriHalfAngleU_def, hypTriHalfAngleU_def, neg_div, Real.tanh_neg, mul_neg, Real.arctan_neg]

private lemma strictMono_tanh : StrictMono Real.tanh := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  have hd : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
    have h2 : HasDerivAt Real.tanh _ x := ((hasDerivAt_tanh_half (2 * x)).comp x
      ((hasDerivAt_id x).const_mul 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp; rw [mul_div_cancel_left₀ s two_ne_zero])
    refine h2.congr_deriv ?_
    rw [mul_div_cancel_left₀ x two_ne_zero]; ring
  rw [hd.deriv]
  exact div_pos zero_lt_one (sq_pos_of_pos (Real.cosh_pos x))

private lemma tanh_lt_one (x : ℝ) : Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos x)]
  exact Real.sinh_lt_cosh x

private lemma strictMono_arctan : StrictMono Real.arctan :=
  strictMono_of_deriv_pos fun x ↦ by rw [(Real.hasDerivAt_arctan x).deriv]; positivity

private lemma strictMono_hypTriHalfAngleU {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    StrictMono (hypTriHalfAngleU θ) := fun _ _ hxy ↦
  strictMono_arctan (mul_lt_mul_of_pos_left
    (strictMono_tanh (div_lt_div_of_pos_right hxy zero_lt_two)) (cot_half_pos_of_Ioo hθ))

private lemma hypTriHalfAngleU_lt_pi_sub_div_two {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (x : ℝ) :
    hypTriHalfAngleU θ x < (Real.pi - θ) / 2 := by
  rw [hypTriHalfAngleU_def, ← arctan_cot_half_of_Ioo hθ]
  exact strictMono_arctan
    (by nlinarith [cot_half_pos_of_Ioo hθ, tanh_lt_one (x / 2)])

/-- Left inner corner angle $\beta_1(\theta, u_1, u_2) = f_\theta(-(u_1 + u_2)) +
f_\theta(u_2 - u_1)$ of a type `(1, 1, 1)` hyperbolic triangle in conformal coordinates. -/
noncomputable def hypTriBetaLeftU (θ u₁ u₂ : ℝ) : ℝ :=
  hypTriHalfAngleU θ (-(u₁ + u₂)) + hypTriHalfAngleU θ (u₂ - u₁)

lemma hypTriBetaLeftU_def (θ u₁ u₂ : ℝ) :
    hypTriBetaLeftU θ u₁ u₂ =
      hypTriHalfAngleU θ (-(u₁ + u₂)) + hypTriHalfAngleU θ (u₂ - u₁) := rfl

/-- Right inner corner angle $\beta_2(\theta, u_1, u_2) = \beta_1(\theta, u_2, u_1)$ in conformal
coordinates. -/
noncomputable def hypTriBetaRightU (θ u₁ u₂ : ℝ) : ℝ :=
  hypTriBetaLeftU θ u₂ u₁

lemma hypTriBetaRightU_def (θ u₁ u₂ : ℝ) :
    hypTriBetaRightU θ u₁ u₂ = hypTriBetaLeftU θ u₂ u₁ := rfl

/-- Coordinate-swap identity relating `hypTriBetaRightU` and `hypTriBetaLeftU`. -/
lemma hypTriBetaRightU_eq_leftU_swap (θ u₁ u₂ : ℝ) :
    hypTriBetaRightU θ u₁ u₂ = hypTriBetaLeftU θ u₂ u₁ := rfl

private lemma hypTriBetaRightU_eq_sub_halfAngleU (θ u₁ u₂ : ℝ) :
    hypTriBetaRightU θ u₁ u₂ =
      hypTriHalfAngleU θ (-(u₁ + u₂)) - hypTriHalfAngleU θ (u₂ - u₁) := by
  rw [hypTriBetaRightU_def, hypTriBetaLeftU_def, add_comm u₂ u₁,
    show u₁ - u₂ = -(u₂ - u₁) by ring]
  simp only [hypTriHalfAngleU_neg]; ring

@[simp, grind =]
lemma hypTriBetaLeftU_zero_left (θ u₂ : ℝ) : hypTriBetaLeftU θ 0 u₂ = 0 := by
  rw [hypTriBetaLeftU_def, zero_add, sub_zero, hypTriHalfAngleU_neg, neg_add_cancel]

@[simp, grind =]
lemma hypTriBetaRightU_zero_right (θ u₁ : ℝ) : hypTriBetaRightU θ u₁ 0 = 0 :=
  hypTriBetaLeftU_zero_left θ u₁

/-- Exact Napier sum identity $\beta_1 + \beta_2 = 2 f_\theta(-(u_1 + u_2))$. -/
theorem hypTriBetaLeftU_add_rightU_eq (θ u₁ u₂ : ℝ) :
    hypTriBetaLeftU θ u₁ u₂ + hypTriBetaRightU θ u₁ u₂ =
      2 * hypTriHalfAngleU θ (-(u₁ + u₂)) := by
  rw [hypTriBetaLeftU_def, hypTriBetaRightU_eq_sub_halfAngleU]; ring

/-- Strict positivity `0 < hypTriBetaLeftU θ u₁ u₂` for $\theta \in (0, \pi)$ and $u_1 < 0$. -/
theorem hypTriBetaLeftU_pos {θ u₁ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (hu₁ : u₁ < 0) (u₂ : ℝ) :
    0 < hypTriBetaLeftU θ u₁ u₂ := by
  rw [hypTriBetaLeftU_def]
  have hlt := strictMono_hypTriHalfAngleU hθ (show u₁ + u₂ < u₂ - u₁ by linarith)
  have hneg : hypTriHalfAngleU θ (-(u₁ + u₂)) = -hypTriHalfAngleU θ (u₁ + u₂) :=
    hypTriHalfAngleU_neg θ (u₁ + u₂)
  linarith

/-- Strict positivity `0 < hypTriBetaRightU θ u₁ u₂` for $\theta \in (0, \pi)$ and $u_2 < 0$. -/
theorem hypTriBetaRightU_pos {θ u₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (u₁ : ℝ) (hu₂ : u₂ < 0) :
    0 < hypTriBetaRightU θ u₁ u₂ :=
  hypTriBetaLeftU_pos hθ hu₂ u₁

/-- Hyperbolic Gauss–Bonnet angle-sum bound $\beta_1 + \beta_2 < \pi - \theta$. -/
theorem hypTriBetaLeftU_add_rightU_lt {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (u₁ u₂ : ℝ) :
    hypTriBetaLeftU θ u₁ u₂ + hypTriBetaRightU θ u₁ u₂ < Real.pi - θ := by
  rw [hypTriBetaLeftU_add_rightU_eq]
  linarith [hypTriHalfAngleU_lt_pi_sub_div_two hθ (-(u₁ + u₂))]

/-- For $\theta \in (0, \pi)$ and $u_1, u_2 < 0$, $\beta_1 \in (0, \pi - \theta)$. -/
theorem hypTriBetaLeftU_mem_Ioo {θ u₁ u₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    hypTriBetaLeftU θ u₁ u₂ ∈ Ioo 0 (Real.pi - θ) :=
  ⟨hypTriBetaLeftU_pos hθ hu₁ u₂,
    by linarith [hypTriBetaRightU_pos hθ u₁ hu₂, hypTriBetaLeftU_add_rightU_lt hθ u₁ u₂]⟩

/-- For $\theta \in (0, \pi)$ and $u_1, u_2 < 0$, $\beta_2 \in (0, \pi - \theta)$. -/
theorem hypTriBetaRightU_mem_Ioo {θ u₁ u₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    hypTriBetaRightU θ u₁ u₂ ∈ Ioo 0 (Real.pi - θ) :=
  hypTriBetaLeftU_mem_Ioo hθ hu₂ hu₁

/-- Left inner corner angle $\beta_1(\theta, r_1, r_2)$ in geodesic side-length coordinates. -/
noncomputable def hypTriBetaLeft (θ r₁ r₂ : ℝ) : ℝ :=
  hypTriBetaLeftU θ (DiscreteConformal.hyperUOfRadius r₁) (DiscreteConformal.hyperUOfRadius r₂)

lemma hypTriBetaLeft_def (θ r₁ r₂ : ℝ) :
    hypTriBetaLeft θ r₁ r₂ =
      hypTriBetaLeftU θ (DiscreteConformal.hyperUOfRadius r₁)
        (DiscreteConformal.hyperUOfRadius r₂) := rfl

/-- Right inner corner angle $\beta_2(\theta, r_1, r_2)$ in geodesic side-length coordinates. -/
noncomputable def hypTriBetaRight (θ r₁ r₂ : ℝ) : ℝ :=
  hypTriBetaRightU θ (DiscreteConformal.hyperUOfRadius r₁) (DiscreteConformal.hyperUOfRadius r₂)

lemma hypTriBetaRight_def (θ r₁ r₂ : ℝ) :
    hypTriBetaRight θ r₁ r₂ =
      hypTriBetaRightU θ (DiscreteConformal.hyperUOfRadius r₁)
        (DiscreteConformal.hyperUOfRadius r₂) := rfl

@[simp, grind =]
lemma hypTriBetaRight_eq_left_swap (θ r₁ r₂ : ℝ) :
    hypTriBetaRight θ r₁ r₂ = hypTriBetaLeft θ r₂ r₁ := rfl

/-- For $\theta \in (0, \pi)$ and $r_1, r_2 > 0$, `hypTriBetaLeft θ r₁ r₂ ∈ (0, π - θ)`. -/
theorem hypTriBetaLeft_mem_Ioo {θ r₁ r₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    hypTriBetaLeft θ r₁ r₂ ∈ Ioo 0 (Real.pi - θ) :=
  hypTriBetaLeftU_mem_Ioo hθ (DiscreteConformal.hyperUOfRadius_neg hr₁)
    (DiscreteConformal.hyperUOfRadius_neg hr₂)

/-- For $\theta \in (0, \pi)$ and $r_1, r_2 > 0$, `hypTriBetaRight θ r₁ r₂ ∈ (0, π - θ)`. -/
theorem hypTriBetaRight_mem_Ioo {θ r₁ r₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    hypTriBetaRight θ r₁ r₂ ∈ Ioo 0 (Real.pi - θ) :=
  hypTriBetaLeft_mem_Ioo hθ hr₂ hr₁

/-- Hyperbolic Gauss–Bonnet inequality $\beta_1 + \beta_2 < \pi - \theta$ in side lengths. -/
theorem hypTriBetaLeft_add_right_lt {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (r₁ r₂ : ℝ) :
    hypTriBetaLeft θ r₁ r₂ + hypTriBetaRight θ r₁ r₂ < Real.pi - θ :=
  hypTriBetaLeftU_add_rightU_lt hθ _ _

private lemma tanh_sub_half_exp {u₁ u₂ : ℝ} :
    Real.tanh ((u₂ - u₁) / 2) = (Real.exp u₂ - Real.exp u₁) / (Real.exp u₂ + Real.exp u₁) := by
  set a := Real.exp (u₁ / 2); set b := Real.exp (u₂ / 2)
  have ha : a ≠ 0 := Real.exp_ne_zero _; have hb : b ≠ 0 := Real.exp_ne_zero _
  have hab : b / a + a / b ≠ 0 := by dsimp [a, b]; positivity
  have hab2 : b ^ 2 + a ^ 2 ≠ 0 := by dsimp [a, b]; positivity
  have he1 : Real.exp u₁ = a ^ 2 := by dsimp [a]; rw [sq, ← Real.exp_add, add_halves]
  have he2 : Real.exp u₂ = b ^ 2 := by dsimp [b]; rw [sq, ← Real.exp_add, add_halves]
  have hp : Real.exp ((u₂ - u₁) / 2) = b / a := by
    dsimp [a, b]; rw [← Real.exp_sub]; ring_nf
  have hm : Real.exp (-((u₂ - u₁) / 2)) = a / b := by
    dsimp [a, b]; rw [← Real.exp_sub]; ring_nf
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hp, hm, he1, he2]
  field_simp

private lemma tanh_neg_add_half_exp {u₁ u₂ : ℝ} :
    Real.tanh (-(u₁ + u₂) / 2) =
      (1 - Real.exp u₁ * Real.exp u₂) / (1 + Real.exp u₁ * Real.exp u₂) := by
  have h := tanh_sub_half_exp (u₁ := u₁ + u₂) (u₂ := 0)
  rw [zero_sub, Real.exp_zero, Real.exp_add] at h
  exact h

private lemma cot_half_identities {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    2 * Real.cot (θ / 2) = (1 + Real.cot (θ / 2) ^ 2) * Real.sin θ ∧
      1 - Real.cot (θ / 2) ^ 2 = -(1 + Real.cot (θ / 2) ^ 2) * Real.cos θ := by
  have hs : Real.sin (θ / 2) ≠ 0 := (sin_half_pos_of_Ioo hθ).ne'
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul]
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul']
  have hsc := Real.sin_sq_add_cos_sq (θ / 2)
  rw [Real.cot_eq_cos_div_sin, hsin, hcos]
  refine ⟨?_, ?_⟩
  · field_simp; linear_combination -Real.cos (θ / 2) * hsc
  · field_simp; linear_combination (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) * hsc

private lemma hypTri_rational_identities {x₁ x₂ c sθ cθ : ℝ}
    (hx₁_pos : 0 < x₁) (hx₂_pos : 0 < x₂) (hx₁_lt : x₁ < 1) (hx₂_lt : x₂ < 1)
    (hc_sin : 2 * c = (1 + c ^ 2) * sθ) (hc_cos : 1 - c ^ 2 = -(1 + c ^ 2) * cθ) :
    ∃ K > 0,
      K * (c * ((1 - x₁ * x₂) / (1 + x₁ * x₂)) + c * ((x₂ - x₁) / (x₂ + x₁))) =
          (2 * x₂ / (1 - x₂ ^ 2)) * sθ ∧
        K * (1 - c * ((1 - x₁ * x₂) / (1 + x₁ * x₂)) * (c * ((x₂ - x₁) / (x₂ + x₁)))) =
          (2 * x₁ / (1 - x₁ ^ 2)) * ((1 + x₂ ^ 2) / (1 - x₂ ^ 2)) -
            ((1 + x₁ ^ 2) / (1 - x₁ ^ 2)) * (2 * x₂ / (1 - x₂ ^ 2)) * cθ := by
  have hx1_pos : 0 < 1 - x₁ ^ 2 := by nlinarith
  have hx2_pos : 0 < 1 - x₂ ^ 2 := by nlinarith
  have hd1 : 1 + x₁ * x₂ ≠ 0 := by positivity
  have hd2 : x₂ + x₁ ≠ 0 := by positivity
  have hc2 : 1 + c ^ 2 ≠ 0 := by positivity
  have hx1_ne := hx1_pos.ne'
  have hx2_ne := hx2_pos.ne'
  refine ⟨2 * (1 + x₁ * x₂) * (x₂ + x₁) / ((1 + c ^ 2) * (1 - x₁ ^ 2) * (1 - x₂ ^ 2)),
    by positivity, ?_, ?_⟩
  · field_simp; linear_combination x₂ * (1 - x₁ ^ 2) * hc_sin
  · field_simp; linear_combination x₂ * (1 + x₁ ^ 2) * hc_cos

private lemma sin_cos_add_arctan (tA tB : ℝ) :
    Real.sin (Real.arctan tA + Real.arctan tB) =
        (tA + tB) / (Real.sqrt (1 + tA ^ 2) * Real.sqrt (1 + tB ^ 2)) ∧
      Real.cos (Real.arctan tA + Real.arctan tB) =
        (1 - tA * tB) / (Real.sqrt (1 + tA ^ 2) * Real.sqrt (1 + tB ^ 2)) := by
  have hA : Real.sqrt (1 + tA ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hB : Real.sqrt (1 + tB ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨?_, ?_⟩
  · rw [Real.sin_add, Real.sin_arctan, Real.cos_arctan, Real.sin_arctan, Real.cos_arctan]
    field_simp
  · rw [Real.cos_add, Real.sin_arctan, Real.cos_arctan, Real.sin_arctan, Real.cos_arctan]
    field_simp

/-- Hyperbolic sine and cosine laws for `hypTriBetaLeft θ r₁ r₂` in a type `(1, 1, 1)` hyperbolic
triangle ($\theta \in (0, \pi)$, $r_1, r_2 > 0$). -/
theorem sin_and_cos_hypTriBetaLeft {θ r₁ r₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Real.sin (hypTriBetaLeft θ r₁ r₂) =
        Real.sinh r₂ * Real.sin θ / Real.sinh (hypTriLen θ r₁ r₂) ∧
      Real.cos (hypTriBetaLeft θ r₁ r₂) =
        (Real.sinh r₁ * Real.cosh r₂ - Real.cosh r₁ * Real.sinh r₂ * Real.cos θ) /
          Real.sinh (hypTriLen θ r₁ r₂) := by
  obtain ⟨u₁, hu₁_eq⟩ : ∃ u₁, DiscreteConformal.hyperUOfRadius r₁ = u₁ := ⟨_, rfl⟩
  obtain ⟨u₂, hu₂_eq⟩ : ∃ u₂, DiscreteConformal.hyperUOfRadius r₂ = u₂ := ⟨_, rfl⟩
  have hu₁ : u₁ < 0 := hu₁_eq ▸ DiscreteConformal.hyperUOfRadius_neg hr₁
  have hu₂ : u₂ < 0 := hu₂_eq ▸ DiscreteConformal.hyperUOfRadius_neg hr₂
  obtain ⟨x₁, hx₁_eq⟩ : ∃ x₁, Real.exp u₁ = x₁ := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂_eq⟩ : ∃ x₂, Real.exp u₂ = x₂ := ⟨_, rfl⟩
  have hx₁_pos : 0 < x₁ := hx₁_eq ▸ Real.exp_pos u₁
  have hx₂_pos : 0 < x₂ := hx₂_eq ▸ Real.exp_pos u₂
  have hx₁_lt : x₁ < 1 := hx₁_eq ▸ Real.exp_lt_one_iff.mpr hu₁
  have hx₂_lt : x₂ < 1 := hx₂_eq ▸ Real.exp_lt_one_iff.mpr hu₂
  have he2_1 : Real.exp (2 * u₁) = x₁ ^ 2 := by rw [two_mul, Real.exp_add, hx₁_eq, sq]
  have he2_2 : Real.exp (2 * u₂) = x₂ ^ 2 := by rw [two_mul, Real.exp_add, hx₂_eq, sq]
  have hS₁ : Real.sinh r₁ = 2 * x₁ / (1 - x₁ ^ 2) := by
    rw [← DiscreteConformal.hyperVertexSinh_one_hyperUOfRadius hr₁, hu₁_eq,
      DiscreteConformal.hyperVertexSinh_one, he2_1, hx₁_eq]
  have hS₂ : Real.sinh r₂ = 2 * x₂ / (1 - x₂ ^ 2) := by
    rw [← DiscreteConformal.hyperVertexSinh_one_hyperUOfRadius hr₂, hu₂_eq,
      DiscreteConformal.hyperVertexSinh_one, he2_2, hx₂_eq]
  have hC₁ : Real.cosh r₁ = (1 + x₁ ^ 2) / (1 - x₁ ^ 2) := by
    rw [← DiscreteConformal.hyperVertexCosh_one_hyperUOfRadius hr₁, hu₁_eq,
      DiscreteConformal.hyperVertexCosh_one, he2_1]
  have hC₂ : Real.cosh r₂ = (1 + x₂ ^ 2) / (1 - x₂ ^ 2) := by
    rw [← DiscreteConformal.hyperVertexCosh_one_hyperUOfRadius hr₂, hu₂_eq,
      DiscreteConformal.hyperVertexCosh_one, he2_2]
  obtain ⟨hc_sin, hc_cos⟩ := cot_half_identities hθ
  obtain ⟨K, hK_pos, hnum_sin, hnum_cos⟩ :=
    hypTri_rational_identities hx₁_pos hx₂_pos hx₁_lt hx₂_lt hc_sin hc_cos
  rw [← hS₂] at hnum_sin
  rw [← hS₁, ← hC₂, ← hC₁, ← hS₂] at hnum_cos
  obtain ⟨tA, htA_eq⟩ : ∃ tA, Real.cot (θ / 2) * ((1 - x₁ * x₂) / (1 + x₁ * x₂)) = tA := ⟨_, rfl⟩
  obtain ⟨tB, htB_eq⟩ : ∃ tB, Real.cot (θ / 2) * ((x₂ - x₁) / (x₂ + x₁)) = tB := ⟨_, rfl⟩
  rw [htA_eq, htB_eq] at hnum_sin hnum_cos
  have hbeta : hypTriBetaLeft θ r₁ r₂ = Real.arctan tA + Real.arctan tB := by
    rw [hypTriBetaLeft_def, hu₁_eq, hu₂_eq, hypTriBetaLeftU_def, hypTriHalfAngleU_def,
      hypTriHalfAngleU_def, tanh_neg_add_half_exp, tanh_sub_half_exp, hx₁_eq, hx₂_eq,
      htA_eq, htB_eq]
  obtain ⟨hsin_eq, hcos_eq⟩ := sin_cos_add_arctan tA tB
  rw [← hbeta] at hsin_eq hcos_eq
  have hpyth : (Real.sinh r₂ * Real.sin θ) ^ 2 +
      (Real.sinh r₁ * Real.cosh r₂ - Real.cosh r₁ * Real.sinh r₂ * Real.cos θ) ^ 2 =
      Real.sinh (hypTriLen θ r₁ r₂) ^ 2 := by
    have hcs_l := Real.cosh_sq_sub_sinh_sq (hypTriLen θ r₁ r₂)
    rw [cosh_hypTriLen hθ hr₁ hr₂, hypTriCoshLen_def] at hcs_l
    linear_combination Real.sinh r₂ ^ 2 * Real.sin_sq_add_cos_sq θ -
      (Real.cosh r₂ ^ 2 - Real.sinh r₂ ^ 2 * Real.cos θ ^ 2) * Real.cosh_sq_sub_sinh_sq r₁ -
      Real.cosh_sq_sub_sinh_sq r₂ + hcs_l
  obtain ⟨D, hD_eq⟩ : ∃ D, Real.sqrt (1 + tA ^ 2) * Real.sqrt (1 + tB ^ 2) = D := ⟨_, rfl⟩
  rw [hD_eq] at hsin_eq hcos_eq
  have hD_pos : 0 < D := by
    rw [← hD_eq]
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
  have hKD_sq : (K * D) ^ 2 = Real.sinh (hypTriLen θ r₁ r₂) ^ 2 := by
    have hD_sq : D ^ 2 = (tA + tB) ^ 2 + (1 - tA * tB) ^ 2 := by
      rw [← hD_eq, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    calc (K * D) ^ 2 = K ^ 2 * D ^ 2 := mul_pow K D 2
      _ = (K * (tA + tB)) ^ 2 + (K * (1 - tA * tB)) ^ 2 := by rw [hD_sq]; ring
      _ = Real.sinh (hypTriLen θ r₁ r₂) ^ 2 := by rw [hnum_sin, hnum_cos, hpyth]
  have hKD : K * D = Real.sinh (hypTriLen θ r₁ r₂) :=
    (sq_eq_sq₀ (mul_pos hK_pos hD_pos).le (sinh_hypTriLen_pos hθ hr₁ hr₂).le).mp hKD_sq
  have hK_ne := hK_pos.ne'; have hD_ne := hD_pos.ne'
  have hsinh_ne := (sinh_hypTriLen_pos hθ hr₁ hr₂).ne'
  refine ⟨?_, ?_⟩
  · rw [hsin_eq, ← hKD, ← hnum_sin]; field_simp
  · rw [hcos_eq, ← hKD, ← hnum_cos]; field_simp

/-- Hyperbolic sine law $\sin \beta_1 = \frac{\sinh r_2 \sin \theta}{\sinh l_{12}}$. -/
theorem sin_hypTriBetaLeft {θ r₁ r₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Real.sin (hypTriBetaLeft θ r₁ r₂) =
      Real.sinh r₂ * Real.sin θ / Real.sinh (hypTriLen θ r₁ r₂) :=
  (sin_and_cos_hypTriBetaLeft hθ hr₁ hr₂).1

/-- Hyperbolic sine law $\sin \beta_2 = \frac{\sinh r_1 \sin \theta}{\sinh l_{12}}$. -/
theorem sin_hypTriBetaRight {θ r₁ r₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Real.sin (hypTriBetaRight θ r₁ r₂) =
      Real.sinh r₁ * Real.sin θ / Real.sinh (hypTriLen θ r₁ r₂) := by
  rw [hypTriBetaRight_eq_left_swap, sin_hypTriBetaLeft hθ hr₂ hr₁, hypTriLen_comm]

/-- Hyperbolic cosine law $\cos \beta_1 = \frac{\cosh r_1 \cosh l_{12} - \cosh r_2}
{\sinh r_1 \sinh l_{12}}$. -/
theorem cos_hypTriBetaLeft {θ r₁ r₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Real.cos (hypTriBetaLeft θ r₁ r₂) =
      (Real.cosh r₁ * Real.cosh (hypTriLen θ r₁ r₂) - Real.cosh r₂) /
        (Real.sinh r₁ * Real.sinh (hypTriLen θ r₁ r₂)) := by
  rw [(sin_and_cos_hypTriBetaLeft hθ hr₁ hr₂).2, cosh_hypTriLen hθ hr₁ hr₂, hypTriCoshLen_def]
  have hs₁ : Real.sinh r₁ ≠ 0 := (Real.sinh_pos_iff.mpr hr₁).ne'
  have hsl : Real.sinh (hypTriLen θ r₁ r₂) ≠ 0 := (sinh_hypTriLen_pos hθ hr₁ hr₂).ne'
  have hcs := congr_arg (Real.cosh r₂ * ·) (Real.cosh_sq_sub_sinh_sq r₁)
  field_simp; linarith

/-- Hyperbolic cosine law $\cos \beta_2 = \frac{\cosh r_2 \cosh l_{12} - \cosh r_1}
{\sinh r_2 \sinh l_{12}}$. -/
theorem cos_hypTriBetaRight {θ r₁ r₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Real.cos (hypTriBetaRight θ r₁ r₂) =
      (Real.cosh r₂ * Real.cosh (hypTriLen θ r₁ r₂) - Real.cosh r₁) /
        (Real.sinh r₂ * Real.sinh (hypTriLen θ r₁ r₂)) := by
  rw [hypTriBetaRight_eq_left_swap, cos_hypTriBetaLeft hθ hr₂ hr₁, hypTriLen_comm]

/-- Four-parts cotangent law $\cot \beta_1 = \frac{\sinh r_1 \cosh r_2 - \cosh r_1 \sinh r_2
\cos \theta}{\sinh r_2 \sin \theta}$. -/
theorem cot_hypTriBetaLeft {θ r₁ r₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Real.cot (hypTriBetaLeft θ r₁ r₂) =
      (Real.sinh r₁ * Real.cosh r₂ - Real.cosh r₁ * Real.sinh r₂ * Real.cos θ) /
        (Real.sinh r₂ * Real.sin θ) := by
  rw [Real.cot_eq_cos_div_sin, (sin_and_cos_hypTriBetaLeft hθ hr₁ hr₂).1,
    (sin_and_cos_hypTriBetaLeft hθ hr₁ hr₂).2]
  have hsl : Real.sinh (hypTriLen θ r₁ r₂) ≠ 0 := (sinh_hypTriLen_pos hθ hr₁ hr₂).ne'
  have hs₂ : Real.sinh r₂ ≠ 0 := (Real.sinh_pos_iff.mpr hr₂).ne'
  have hsθ : Real.sin θ ≠ 0 := (sin_pos_of_mem_Ioo hθ).ne'
  field_simp

/-! ### 2B. Boundary Limit Behaviors on `(-∞, 0)²` -/

private lemma hasDerivAt_hypTriHalfAngleU (θ x : ℝ) :
    HasDerivAt (hypTriHalfAngleU θ)
      (Real.cot (θ / 2) /
        (2 * (Real.cosh (x / 2) ^ 2 + Real.cot (θ / 2) ^ 2 * Real.sinh (x / 2) ^ 2))) x := by
  have hd := ((Real.hasDerivAt_arctan (Real.cot (θ / 2) * Real.tanh (x / 2))).comp x
    ((hasDerivAt_tanh_half x).const_mul (Real.cot (θ / 2)))).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  refine hd.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc_ne : Real.cosh (x / 2) ≠ 0 := (Real.cosh_pos (x / 2)).ne'
  have hd_pos : 0 < Real.cosh (x / 2) ^ 2 + Real.cot (θ / 2) ^ 2 * Real.sinh (x / 2) ^ 2 := by
    positivity
  field_simp

/-- Global linear barrier `hypTriBetaLeftU θ u₁ u₂ ≤ cot(θ / 2) * (-u₁)` for $\theta \in (0, \pi)$
and $u_1 \le 0$, uniformly in $u_2 \in \mathbb{R}$. -/
theorem hypTriBetaLeftU_le_cot_mul_neg {θ u₁ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (hu₁ : u₁ ≤ 0)
    (u₂ : ℝ) : hypTriBetaLeftU θ u₁ u₂ ≤ Real.cot (θ / 2) * (-u₁) := by
  have hc_pos := cot_half_pos_of_Ioo hθ
  have hderiv_le : ∀ x : ℝ,
      Real.cot (θ / 2) /
          (2 * (Real.cosh (x / 2) ^ 2 + Real.cot (θ / 2) ^ 2 * Real.sinh (x / 2) ^ 2)) ≤
        Real.cot (θ / 2) / 2 := fun x ↦ by
    have hden :
        2 ≤ 2 * (Real.cosh (x / 2) ^ 2 + Real.cot (θ / 2) ^ 2 * Real.sinh (x / 2) ^ 2) := by
      have hc1 : 1 ≤ Real.cosh (x / 2) ^ 2 := by
        nlinarith [Real.one_le_cosh (x / 2)]
      nlinarith [sq_nonneg (Real.cot (θ / 2) * Real.sinh (x / 2))]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ zero_lt_two hden) hc_pos.le
  let g : ℝ → ℝ := fun s ↦ -hypTriBetaLeftU θ s u₂
  have hg_deriv : ∀ s : ℝ, ∃ d : ℝ, HasDerivAt g d s ∧ d ≤ Real.cot (θ / 2) := fun s ↦ by
    have h1 := ((hasDerivAt_hypTriHalfAngleU θ (-(s + u₂))).comp s
      (((hasDerivAt_id s).add_const u₂).neg)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    have h2 := ((hasDerivAt_hypTriHalfAngleU θ (u₂ - s)).comp s
      ((hasDerivAt_const s u₂).sub (hasDerivAt_id s))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    refine ⟨_, (h1.add h2).neg, ?_⟩
    linarith [hderiv_le (-(s + u₂)), hderiv_le (u₂ - s)]
  choose d hd hle using hg_deriv
  rcases eq_or_lt_of_le hu₁ with rfl | hu₁_lt
  · simp
  · obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope g d hu₁_lt
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ hd s)
    dsimp only [g] at hslope
    rw [hypTriBetaLeftU_zero_left, neg_zero, zero_sub, zero_sub] at hslope
    have hle_ξ := hle ξ
    rw [hslope, div_le_iff₀ (neg_pos.mpr hu₁_lt)] at hle_ξ
    linarith

/-- Boundary limit at $u_1 \to 0^-$: $\beta_1(\theta, u_1, u_2) \to 0$ along any filter with
$u_1 \to 0$ and eventually $u_1 < 0$, uniformly in $u_2$. -/
theorem tendsto_hypTriBetaLeftU_zero_of_left {α : Type*} {l : Filter α} {θ : ℝ}
    (hθ : θ ∈ Ioo 0 Real.pi) {u₁ u₂ : α → ℝ} (hu₁ : Tendsto u₁ l (𝓝 0))
    (hu₁_neg : ∀ᶠ n in l, u₁ n < 0) :
    Tendsto (fun n ↦ hypTriBetaLeftU θ (u₁ n) (u₂ n)) l (𝓝 0) := by
  have htop : Tendsto (fun n ↦ Real.cot (θ / 2) * -u₁ n) l (𝓝 0) := by
    rw [show (0 : ℝ) = Real.cot (θ / 2) * -0 by ring]
    exact tendsto_const_nhds.mul hu₁.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [hu₁_neg] with n hn using (hypTriBetaLeftU_pos hθ hn (u₂ n)).le
  · filter_upwards [hu₁_neg] with n hn using hypTriBetaLeftU_le_cot_mul_neg hθ hn.le (u₂ n)

/-- Boundary limit at $u_2 \to 0^-$: $\beta_2(\theta, u_1, u_2) \to 0$ uniformly in $u_1$. -/
theorem tendsto_hypTriBetaRightU_zero_of_right {α : Type*} {l : Filter α} {θ : ℝ}
    (hθ : θ ∈ Ioo 0 Real.pi) {u₁ u₂ : α → ℝ} (hu₂ : Tendsto u₂ l (𝓝 0))
    (hu₂_neg : ∀ᶠ n in l, u₂ n < 0) :
    Tendsto (fun n ↦ hypTriBetaRightU θ (u₁ n) (u₂ n)) l (𝓝 0) :=
  tendsto_hypTriBetaLeftU_zero_of_left hθ hu₂ hu₂_neg

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have heq : Real.tanh = fun x : ℝ ↦ (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) := by
    ext x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp : Real.exp (-x) = Real.exp x * Real.exp (-(2 * x)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp]; have := Real.exp_ne_zero x; field_simp
  rw [heq]
  have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-(2 * x))) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop zero_lt_two tendsto_id))).congr fun _ ↦ rfl
  have hlim := (tendsto_const_nhds (x := (1 : ℝ)).sub hexp0).div
    (tendsto_const_nhds (x := (1 : ℝ)).add hexp0) (by norm_num : (1 : ℝ) + 0 ≠ 0)
  rw [show (1 - (0 : ℝ)) / (1 + 0) = 1 by norm_num] at hlim
  exact hlim.congr fun _ ↦ rfl

private lemma tendsto_hypTriHalfAngleU_atTop {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    Tendsto (hypTriHalfAngleU θ) atTop (𝓝 ((Real.pi - θ) / 2)) := by
  rw [funext (hypTriHalfAngleU_def θ), ← arctan_cot_half_of_Ioo hθ]
  have ht : Tendsto (fun x : ℝ ↦ Real.cot (θ / 2) * Real.tanh (x / 2)) atTop
      (𝓝 (Real.cot (θ / 2))) := by
    simpa using (tendsto_tanh_atTop.comp (tendsto_id.atTop_div_const zero_lt_two)).const_mul
      (Real.cot (θ / 2))
  exact (Real.continuous_arctan.tendsto _).comp ht

/-- Boundary limit as $u_1 \to -\infty$ and $u_2 \to c \in \mathbb{R}$:
$\beta_1(\theta, u_1, u_2) \to \pi - \theta$. -/
theorem tendsto_hypTriBetaLeftU_pi_sub_of_atBot {α : Type*} {l : Filter α} {θ c : ℝ}
    (hθ : θ ∈ Ioo 0 Real.pi) {u₁ u₂ : α → ℝ} (hu₁ : Tendsto u₁ l atBot)
    (hu₂ : Tendsto u₂ l (𝓝 c)) :
    Tendsto (fun n ↦ hypTriBetaLeftU θ (u₁ n) (u₂ n)) l (𝓝 (Real.pi - θ)) := by
  have h1 : Tendsto (fun n ↦ -(u₁ n + u₂ n)) l atTop :=
    tendsto_neg_atBot_atTop.comp (hu₁.atBot_add hu₂)
  have h2 : Tendsto (fun n ↦ u₂ n - u₁ n) l atTop :=
    (hu₂.add_atTop (tendsto_neg_atBot_atTop.comp hu₁)).congr fun n ↦ (sub_eq_add_neg _ _).symm
  simpa [hypTriBetaLeftU_def, add_halves] using
    ((tendsto_hypTriHalfAngleU_atTop hθ).comp h1).add ((tendsto_hypTriHalfAngleU_atTop hθ).comp h2)

/-- Boundary limit as $u_1 \to -\infty$ and $u_2 \to c \in \mathbb{R}$:
$\beta_2(\theta, u_1, u_2) \to 0$. -/
theorem tendsto_hypTriBetaRightU_zero_of_atBot {α : Type*} {l : Filter α} {θ c : ℝ}
    (hθ : θ ∈ Ioo 0 Real.pi) {u₁ u₂ : α → ℝ} (hu₁ : Tendsto u₁ l atBot)
    (hu₂ : Tendsto u₂ l (𝓝 c)) :
    Tendsto (fun n ↦ hypTriBetaRightU θ (u₁ n) (u₂ n)) l (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ -(u₁ n + u₂ n)) l atTop :=
    tendsto_neg_atBot_atTop.comp (hu₁.atBot_add hu₂)
  have h2 : Tendsto (fun n ↦ u₂ n - u₁ n) l atTop :=
    (hu₂.add_atTop (tendsto_neg_atBot_atTop.comp hu₁)).congr fun n ↦ (sub_eq_add_neg _ _).symm
  simpa [hypTriBetaRightU_eq_sub_halfAngleU] using
    ((tendsto_hypTriHalfAngleU_atTop hθ).comp h1).sub ((tendsto_hypTriHalfAngleU_atTop hθ).comp h2)

/-- Symmetric boundary limit as $u_1 \to c \in \mathbb{R}$ and $u_2 \to -\infty$:
$\beta_2(\theta, u_1, u_2) \to \pi - \theta$. -/
theorem tendsto_hypTriBetaRightU_pi_sub_of_atBot {α : Type*} {l : Filter α} {θ c : ℝ}
    (hθ : θ ∈ Ioo 0 Real.pi) {u₁ u₂ : α → ℝ} (hu₁ : Tendsto u₁ l (𝓝 c))
    (hu₂ : Tendsto u₂ l atBot) :
    Tendsto (fun n ↦ hypTriBetaRightU θ (u₁ n) (u₂ n)) l (𝓝 (Real.pi - θ)) :=
  tendsto_hypTriBetaLeftU_pi_sub_of_atBot hθ hu₂ hu₁

/-- Symmetric boundary limit as $u_1 \to c \in \mathbb{R}$ and $u_2 \to -\infty$:
$\beta_1(\theta, u_1, u_2) \to 0$. -/
theorem tendsto_hypTriBetaLeftU_zero_of_atBot {α : Type*} {l : Filter α} {θ c : ℝ}
    (hθ : θ ∈ Ioo 0 Real.pi) {u₁ u₂ : α → ℝ} (hu₁ : Tendsto u₁ l (𝓝 c))
    (hu₂ : Tendsto u₂ l atBot) :
    Tendsto (fun n ↦ hypTriBetaLeftU θ (u₁ n) (u₂ n)) l (𝓝 0) :=
  tendsto_hypTriBetaRightU_zero_of_atBot hθ hu₂ hu₁

/-- Joint boundary limit as $u_1 \to -\infty$ and $u_2 \to -\infty$:
$\beta_1(\theta, u_1, u_2) + \beta_2(\theta, u_1, u_2) \to \pi - \theta$. -/
theorem tendsto_hypTriBetaU_add_pi_sub_of_atBot {α : Type*} {l : Filter α} {θ : ℝ}
    (hθ : θ ∈ Ioo 0 Real.pi) {u₁ u₂ : α → ℝ} (hu₁ : Tendsto u₁ l atBot)
    (hu₂ : Tendsto u₂ l atBot) :
    Tendsto (fun n ↦ hypTriBetaLeftU θ (u₁ n) (u₂ n) + hypTriBetaRightU θ (u₁ n) (u₂ n))
      l (𝓝 (Real.pi - θ)) := by
  have hsum : Tendsto (fun n ↦ -(u₁ n + u₂ n)) l atTop :=
    tendsto_neg_atBot_atTop.comp (hu₁.atBot_add_atBot hu₂)
  simpa [hypTriBetaLeftU_add_rightU_eq, mul_div_cancel₀ _ (two_ne_zero' ℝ)] using
    ((tendsto_hypTriHalfAngleU_atTop hθ).comp hsum).const_mul 2

/-! ### 3. Single-Triangle Weight, `2 × 2` Jacobian, and Variational Potential -/

/-- Auxiliary half-angle derivative kernel $f_\theta'(x) =
\frac{\cot(\theta/2)}{2(\cosh^2(x/2) + \cot^2(\theta/2)\sinh^2(x/2))}$. -/
noncomputable def hypTriHalfDerivU (θ x : ℝ) : ℝ :=
  Real.cot (θ / 2) / (2 * (Real.cosh (x / 2) ^ 2 + Real.cot (θ / 2) ^ 2 * Real.sinh (x / 2) ^ 2))

lemma hypTriHalfDerivU_def (θ x : ℝ) :
    hypTriHalfDerivU θ x = Real.cot (θ / 2) /
      (2 * (Real.cosh (x / 2) ^ 2 + Real.cot (θ / 2) ^ 2 * Real.sinh (x / 2) ^ 2)) := rfl

private lemma hypTriHalfDerivU_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (x : ℝ) :
    0 < hypTriHalfDerivU θ x := by
  have hc := cot_half_pos_of_Ioo hθ; rw [hypTriHalfDerivU_def]; positivity

private lemma hypTriHalfDerivU_neg (θ x : ℝ) :
    hypTriHalfDerivU θ (-x) = hypTriHalfDerivU θ x := by
  simp only [hypTriHalfDerivU_def, neg_div, Real.cosh_neg, Real.sinh_neg, neg_sq]

private lemma hypTriHalfDerivU_eq_sin_div {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (x : ℝ) :
    hypTriHalfDerivU θ x = Real.sin θ / (2 * (Real.cosh x - Real.cos θ)) := by
  obtain ⟨hc_sin, hc_cos⟩ := cot_half_identities hθ
  have hden1 : 0 < Real.cosh (x / 2) ^ 2 + Real.cot (θ / 2) ^ 2 * Real.sinh (x / 2) ^ 2 := by
    positivity
  have hden2 : 0 < Real.cosh x - Real.cos θ := by
    linarith [Real.one_le_cosh x, cos_lt_one_of_mem_Ioo hθ]
  have hc2 : Real.cosh x = Real.cosh (x / 2) ^ 2 + Real.sinh (x / 2) ^ 2 := by
    have h := Real.cosh_add (x / 2) (x / 2)
    rw [add_halves] at h; linear_combination h
  have hsc := Real.cosh_sq_sub_sinh_sq (x / 2)
  rw [hypTriHalfDerivU_def,
    div_eq_div_iff (mul_pos zero_lt_two hden1).ne' (mul_pos zero_lt_two hden2).ne', hc2]
  linear_combination (Real.cosh (x / 2) ^ 2 + Real.sinh (x / 2) ^ 2 - Real.cos θ) * hc_sin -
    Real.sin θ * hc_cos -
    Real.sin θ * (1 - Real.cot (θ / 2) ^ 2) * hsc

/-- Off-diagonal angle-variation weight $w_{12} = \frac{\partial \beta_1}{\partial u_2} =
\frac{\partial \beta_2}{\partial u_1}$ of a type `(1, 1, 1)` hyperbolic triangle. -/
noncomputable def hypTriWeightU (θ u₁ u₂ : ℝ) : ℝ :=
  hypTriHalfDerivU θ (u₂ - u₁) - hypTriHalfDerivU θ (-(u₁ + u₂))

lemma hypTriWeightU_def (θ u₁ u₂ : ℝ) :
    hypTriWeightU θ u₁ u₂ = hypTriHalfDerivU θ (u₂ - u₁) - hypTriHalfDerivU θ (-(u₁ + u₂)) := rfl

private lemma hypTriWeightU_comm (θ u₁ u₂ : ℝ) :
    hypTriWeightU θ u₁ u₂ = hypTriWeightU θ u₂ u₁ := by
  rw [hypTriWeightU_def, hypTriWeightU_def, add_comm u₁ u₂,
    show u₁ - u₂ = -(u₂ - u₁) by ring]
  simp only [hypTriHalfDerivU_neg]

/-- Diagonal angle-variation entry $\frac{\partial \beta_1}{\partial u_1} =
\frac{\partial \beta_2}{\partial u_2}$ of a type `(1, 1, 1)` hyperbolic triangle. -/
noncomputable def hypTriDiagU (θ u₁ u₂ : ℝ) : ℝ :=
  -hypTriHalfDerivU θ (-(u₁ + u₂)) - hypTriHalfDerivU θ (u₂ - u₁)

lemma hypTriDiagU_def (θ u₁ u₂ : ℝ) :
    hypTriDiagU θ u₁ u₂ = -hypTriHalfDerivU θ (-(u₁ + u₂)) - hypTriHalfDerivU θ (u₂ - u₁) := rfl

private lemma hypTriDiagU_comm (θ u₁ u₂ : ℝ) :
    hypTriDiagU θ u₁ u₂ = hypTriDiagU θ u₂ u₁ := by
  rw [hypTriDiagU_def, hypTriDiagU_def, add_comm u₁ u₂,
    show u₁ - u₂ = -(u₂ - u₁) by ring]
  simp only [hypTriHalfDerivU_neg]

private lemma hyperVertexSinh_one_eq_neg_inv_sinh {u : ℝ} (hu : u ≠ 0) :
    DiscreteConformal.hyperVertexSinh 1 u = -1 / Real.sinh u := by
  have hsu : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu
  have hexp2 : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hd : 1 - Real.exp u ^ 2 ≠ 0 := by
    intro h0
    have h1 : Real.exp (2 * u) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    exact hu (by linarith [Real.exp_injective h1])
  rw [DiscreteConformal.hyperVertexSinh_one, hexp2, div_eq_div_iff hd hsu,
    Real.sinh_eq, Real.exp_neg]
  have := Real.exp_ne_zero u; field_simp; ring

/-- Geometric hyperbolic sine/length formula for `hypTriWeightU`:
$w_{12} = \frac{\sinh r_1 \sinh r_2 \sin \theta}{\cosh^2 l_{12} - 1}$. -/
theorem hypTriWeightU_eq_sinh_div {θ u₁ u₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    hypTriWeightU θ u₁ u₂ =
      DiscreteConformal.hyperVertexSinh 1 u₁ * DiscreteConformal.hyperVertexSinh 1 u₂ *
        Real.sin θ / (hypTriCoshLenU θ u₁ u₂ ^ 2 - 1) := by
  have hd_sub : 0 < Real.cosh (u₂ - u₁) - Real.cos θ := by
    linarith [Real.one_le_cosh (u₂ - u₁), cos_lt_one_of_mem_Ioo hθ]
  have hd_add : 0 < Real.cosh (u₁ + u₂) - Real.cos θ := by
    linarith [Real.one_le_cosh (u₁ + u₂), cos_lt_one_of_mem_Ioo hθ]
  have hc_len : 0 < hypTriCoshLenU θ u₁ u₂ ^ 2 - 1 := by
    nlinarith [one_lt_hypTriCoshLenU hθ hu₁ hu₂]
  have hs₁ : Real.sinh u₁ ≠ 0 := Real.sinh_ne_zero.mpr hu₁.ne
  have hs₂ : Real.sinh u₂ ≠ 0 := Real.sinh_ne_zero.mpr hu₂.ne
  rw [hypTriWeightU_def, hypTriHalfDerivU_eq_sin_div hθ, hypTriHalfDerivU_eq_sin_div hθ,
    Real.cosh_neg, hyperVertexSinh_one_eq_neg_inv_sinh hu₁.ne,
    hyperVertexSinh_one_eq_neg_inv_sinh hu₂.ne]
  have hc_len' : ((Real.cosh u₁ * Real.cosh u₂ - Real.cos θ) /
      (Real.sinh u₁ * Real.sinh u₂)) ^ 2 - 1 ≠ 0 := by
    rw [← hypTriCoshLenU_eq_cosh_div_sinh θ hu₁.ne hu₂.ne]; exact hc_len.ne'
  rw [hypTriCoshLenU_eq_cosh_div_sinh θ hu₁.ne hu₂.ne]
  have hc_add := Real.cosh_add u₁ u₂
  have hc_sub : Real.cosh (u₂ - u₁) =
      Real.cosh u₁ * Real.cosh u₂ - Real.sinh u₁ * Real.sinh u₂ := by
    rw [Real.cosh_sub]; ring
  have hd_sub' := hd_sub.ne'; have hd_add' := hd_add.ne'
  have hrew : ((Real.cosh u₁ * Real.cosh u₂ - Real.cos θ) / (Real.sinh u₁ * Real.sinh u₂)) ^ 2 - 1 =
      ((Real.cosh u₁ * Real.cosh u₂ - Real.cos θ) ^ 2 - (Real.sinh u₁ * Real.sinh u₂) ^ 2) /
        (Real.sinh u₁ * Real.sinh u₂) ^ 2 := by field_simp
  have hdiff_ne : (Real.cosh u₁ * Real.cosh u₂ - Real.cos θ) ^ 2 -
      (Real.sinh u₁ * Real.sinh u₂) ^ 2 ≠ 0 := by
    intro h0; apply hc_len'; rw [hrew, h0, zero_div]
  rw [hrew, div_sub_div _ _ (mul_ne_zero two_ne_zero hd_sub') (mul_ne_zero two_ne_zero hd_add'),
    eq_div_iff (div_ne_zero hdiff_ne (pow_ne_zero 2 (mul_ne_zero hs₁ hs₂)))]
  rw [hc_add] at hd_add' ⊢; rw [hc_sub] at hd_sub' ⊢
  field_simp; ring

/-- Strict positivity `0 < hypTriWeightU θ u₁ u₂` on `(-∞, 0)²` for $\theta \in (0, \pi)$. -/
theorem hypTriWeightU_pos {θ u₁ u₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) : 0 < hypTriWeightU θ u₁ u₂ := by
  rw [hypTriWeightU_eq_sinh_div hθ hu₁ hu₂]
  have hS₁ : 0 < DiscreteConformal.hyperVertexSinh 1 u₁ := by
    rw [hyperVertexSinh_one_eq_neg_inv_sinh hu₁.ne]
    exact div_pos_of_neg_of_neg (by norm_num) (Real.sinh_neg_iff.mpr hu₁)
  have hS₂ : 0 < DiscreteConformal.hyperVertexSinh 1 u₂ := by
    rw [hyperVertexSinh_one_eq_neg_inv_sinh hu₂.ne]
    exact div_pos_of_neg_of_neg (by norm_num) (Real.sinh_neg_iff.mpr hu₂)
  have hsθ := sin_pos_of_mem_Ioo hθ
  have hlen : 0 < hypTriCoshLenU θ u₁ u₂ ^ 2 - 1 := by
    nlinarith [one_lt_hypTriCoshLenU hθ hu₁ hu₂]
  positivity

/-- Glickenstein–Thomas proportionality identity $\frac{\partial \beta_1}{\partial u_1} =
-\cosh l_{12} \cdot \frac{\partial \beta_1}{\partial u_2}$ on `(-∞, 0)²`. -/
theorem hypTriDiagU_eq_neg_cosh_mul_weight {θ u₁ u₂ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi)
    (hu₁ : u₁ < 0) (hu₂ : u₂ < 0) :
    hypTriDiagU θ u₁ u₂ = -hypTriCoshLenU θ u₁ u₂ * hypTriWeightU θ u₁ u₂ := by
  have hd_sub : 0 < Real.cosh (u₂ - u₁) - Real.cos θ := by
    linarith [Real.one_le_cosh (u₂ - u₁), cos_lt_one_of_mem_Ioo hθ]
  have hd_add : 0 < Real.cosh (u₁ + u₂) - Real.cos θ := by
    linarith [Real.one_le_cosh (u₁ + u₂), cos_lt_one_of_mem_Ioo hθ]
  have hs₁ : Real.sinh u₁ ≠ 0 := Real.sinh_ne_zero.mpr hu₁.ne
  have hs₂ : Real.sinh u₂ ≠ 0 := Real.sinh_ne_zero.mpr hu₂.ne
  rw [hypTriDiagU_def, hypTriWeightU_def, hypTriHalfDerivU_eq_sin_div hθ,
    hypTriHalfDerivU_eq_sin_div hθ, Real.cosh_neg,
    hypTriCoshLenU_eq_cosh_div_sinh θ hu₁.ne hu₂.ne]
  have hc_add := Real.cosh_add u₁ u₂
  have hc_sub : Real.cosh (u₂ - u₁) =
      Real.cosh u₁ * Real.cosh u₂ - Real.sinh u₁ * Real.sinh u₂ := by
    rw [Real.cosh_sub]; ring
  have hd_sub' := hd_sub.ne'; have hd_add' := hd_add.ne'
  rw [hc_add] at hd_add' ⊢; rw [hc_sub] at hd_sub' ⊢
  field_simp; ring

/-- Symmetric $2 \times 2$ angle-variation Jacobian $\frac{\partial(\beta_1, \beta_2)}
{\partial(u_1, u_2)}$ of a type `(1, 1, 1)` hyperbolic triangle. -/
noncomputable def hypTriJacobianU (θ u₁ u₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then hypTriDiagU θ u₁ u₂ else hypTriWeightU θ u₁ u₂

lemma hypTriJacobianU_def (θ u₁ u₂ : ℝ) :
    hypTriJacobianU θ u₁ u₂ =
      Matrix.of fun i j ↦ if i = j then hypTriDiagU θ u₁ u₂ else hypTriWeightU θ u₁ u₂ := rfl

@[simp, grind =] lemma hypTriJacobianU_zero_zero (θ u₁ u₂ : ℝ) :
    hypTriJacobianU θ u₁ u₂ 0 0 = hypTriDiagU θ u₁ u₂ := rfl

@[simp, grind =] lemma hypTriJacobianU_zero_one (θ u₁ u₂ : ℝ) :
    hypTriJacobianU θ u₁ u₂ 0 1 = hypTriWeightU θ u₁ u₂ := rfl

@[simp, grind =] lemma hypTriJacobianU_one_zero (θ u₁ u₂ : ℝ) :
    hypTriJacobianU θ u₁ u₂ 1 0 = hypTriWeightU θ u₁ u₂ := rfl

@[simp, grind =] lemma hypTriJacobianU_one_one (θ u₁ u₂ : ℝ) :
    hypTriJacobianU θ u₁ u₂ 1 1 = hypTriDiagU θ u₁ u₂ := rfl

/-- Symmetry of `hypTriJacobianU θ u₁ u₂`. -/
theorem hypTriJacobianU_isSymm (θ u₁ u₂ : ℝ) : (hypTriJacobianU θ u₁ u₂).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Strict negative definiteness of `hypTriJacobianU θ u₁ u₂` for $\theta \in (0, \pi)$. -/
theorem hypTriJacobianU_negDef {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (u₁ u₂ : ℝ)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    dotProduct v ((hypTriJacobianU θ u₁ u₂).mulVec v) < 0 := by
  have hquad : dotProduct v ((hypTriJacobianU θ u₁ u₂).mulVec v) =
      -(hypTriHalfDerivU θ (-(u₁ + u₂)) * (v 0 + v 1) ^ 2 +
        hypTriHalfDerivU θ (u₂ - u₁) * (v 0 - v 1) ^ 2) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, hypTriJacobianU_zero_zero,
      hypTriJacobianU_zero_one, hypTriJacobianU_one_zero, hypTriJacobianU_one_one,
      hypTriDiagU_def, hypTriWeightU_def]; ring
  rw [hquad, Left.neg_neg_iff]
  have ha := hypTriHalfDerivU_pos hθ (-(u₁ + u₂))
  have hb := hypTriHalfDerivU_pos hθ (u₂ - u₁)
  have hne : v 0 + v 1 ≠ 0 ∨ v 0 - v 1 ≠ 0 := by
    by_contra h; push Not at h
    have hv0 : v 0 = 0 := by linarith [h.1, h.2]
    have hv1 : v 1 = 0 := by linarith [h.1, h.2]
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  rcases hne with h1 | h2
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_ne_zero h1)) (by positivity)
  · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hb (sq_pos_of_ne_zero h2))

/-- Joint Fréchet derivative of `p ↦ hypTriBetaLeftU θ p.1 p.2` on `ℝ × ℝ`. -/
theorem hasFDerivAt_hypTriBetaLeftU (θ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ hypTriBetaLeftU θ q.1 q.2)
      (hypTriDiagU θ p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        hypTriWeightU θ p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  let L₁ : ℝ × ℝ →L[ℝ] ℝ := -(ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  let L₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ
  have hd1 : HasDerivAt (hypTriHalfAngleU θ) (hypTriHalfDerivU θ (-(p.1 + p.2))) (L₁ p) :=
    hasDerivAt_hypTriHalfAngleU θ (-(p.1 + p.2))
  have hd2 : HasDerivAt (hypTriHalfAngleU θ) (hypTriHalfDerivU θ (p.2 - p.1)) (L₂ p) :=
    hasDerivAt_hypTriHalfAngleU θ (p.2 - p.1)
  have h1 := hd1.hasFDerivAt.comp p L₁.hasFDerivAt
  have h2 := hd2.hasFDerivAt.comp p L₂.hasFDerivAt
  refine ((h1.add h2).congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ hypTriBetaLeftU_def θ q.1 q.2)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [L₁, L₂, hypTriDiagU_def, hypTriWeightU_def, add_apply, sub_apply, neg_apply,
    ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring

/-- Joint Fréchet derivative of `p ↦ hypTriBetaRightU θ p.1 p.2` on `ℝ × ℝ`. -/
theorem hasFDerivAt_hypTriBetaRightU (θ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ hypTriBetaRightU θ q.1 q.2)
      (hypTriWeightU θ p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        hypTriDiagU θ p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  let swap : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have h := ((hasFDerivAt_hypTriBetaLeftU θ (swap p)).comp p swap.hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [swap, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    hypTriWeightU_comm θ p.2 p.1, hypTriDiagU_comm θ p.2 p.1, smul_eq_mul]; ring

private lemma contDiff_hypTriHalfAngleU (θ : ℝ) : ContDiff ℝ ⊤ (hypTriHalfAngleU θ) := by
  rw [funext (hypTriHalfAngleU_def θ)]
  have hhalf : ContDiff ℝ ⊤ (fun x : ℝ ↦ x / 2) := contDiff_id.div_const 2
  have htanh : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.tanh (x / 2)) := by
    rw [funext fun x ↦ Real.tanh_eq_sinh_div_cosh (x / 2)]
    exact (Real.contDiff_sinh.comp hhalf).div (Real.contDiff_cosh.comp hhalf)
      fun x ↦ (Real.cosh_pos (x / 2)).ne'
  exact Real.contDiff_arctan.comp (contDiff_const.mul htanh)

private lemma contDiff_hypTriHalfDerivU (θ : ℝ) : ContDiff ℝ ⊤ (hypTriHalfDerivU θ) := by
  have hhalf : ContDiff ℝ ⊤ (fun x : ℝ ↦ x / 2) := contDiff_id.div_const 2
  have hden : ContDiff ℝ ⊤ (fun x : ℝ ↦
      2 * (Real.cosh (x / 2) ^ 2 + Real.cot (θ / 2) ^ 2 * Real.sinh (x / 2) ^ 2)) :=
    contDiff_const.mul (((Real.contDiff_cosh.comp hhalf).pow 2).add
      (contDiff_const.mul ((Real.contDiff_sinh.comp hhalf).pow 2)))
  exact contDiff_const.div hden fun x ↦ by positivity

/-- `p ↦ hypTriBetaLeftU θ p.1 p.2` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_hypTriBetaLeftU (θ : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ hypTriBetaLeftU θ p.1 p.2) := by
  rw [funext fun p : ℝ × ℝ ↦ hypTriBetaLeftU_def θ p.1 p.2]
  exact ((contDiff_hypTriHalfAngleU θ).comp (contDiff_fst.add contDiff_snd).neg).add
    ((contDiff_hypTriHalfAngleU θ).comp (contDiff_snd.sub contDiff_fst))

/-- `p ↦ hypTriWeightU θ p.1 p.2` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_hypTriWeightU (θ : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ hypTriWeightU θ p.1 p.2) := by
  rw [funext fun p : ℝ × ℝ ↦ hypTriWeightU_def θ p.1 p.2]
  exact ((contDiff_hypTriHalfDerivU θ).comp (contDiff_snd.sub contDiff_fst)).sub
    ((contDiff_hypTriHalfDerivU θ).comp (contDiff_fst.add contDiff_snd).neg)

/-- `p ↦ hypTriDiagU θ p.1 p.2` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_hypTriDiagU (θ : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ hypTriDiagU θ p.1 p.2) := by
  rw [funext fun p : ℝ × ℝ ↦ hypTriDiagU_def θ p.1 p.2]
  exact ((contDiff_hypTriHalfDerivU θ).comp (contDiff_fst.add contDiff_snd).neg).neg.sub
    ((contDiff_hypTriHalfDerivU θ).comp (contDiff_snd.sub contDiff_fst))

/-- Single-edge Bobenko–Springborn potential $\mathcal{E}_\theta(u_1, u_2) =
\int_0^{-(u_1 + u_2)} f_\theta(t)\,\mathrm{d}t + \int_0^{u_2 - u_1} f_\theta(t)\,\mathrm{d}t$. -/
noncomputable def hypTriPotentialU (θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..(-(p.1 + p.2)), hypTriHalfAngleU θ t) +
    ∫ t in (0 : ℝ)..(p.2 - p.1), hypTriHalfAngleU θ t

lemma hypTriPotentialU_def (θ : ℝ) (p : ℝ × ℝ) :
    hypTriPotentialU θ p =
      (∫ t in (0 : ℝ)..(-(p.1 + p.2)), hypTriHalfAngleU θ t) +
        ∫ t in (0 : ℝ)..(p.2 - p.1), hypTriHalfAngleU θ t := rfl

/-- Fréchet derivative of `hypTriPotentialU θ` on `ℝ × ℝ`:
$\mathrm{d}\mathcal{E}_\theta = -\beta_1\,\mathrm{d}u_1 - \beta_2\,\mathrm{d}u_2$. -/
theorem hasFDerivAt_hypTriPotentialU (θ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (hypTriPotentialU θ)
      ((-hypTriBetaLeftU θ p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-hypTriBetaRightU θ p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hc : Continuous (hypTriHalfAngleU θ) := (contDiff_hypTriHalfAngleU θ).continuous
  have hFTC : ∀ x : ℝ,
      HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, hypTriHalfAngleU θ t) (hypTriHalfAngleU θ x) x :=
    fun x ↦ intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt
  let L₁ : ℝ × ℝ →L[ℝ] ℝ := -(ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  let L₂ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ
  have hd1 : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, hypTriHalfAngleU θ t)
      (hypTriHalfAngleU θ (-(p.1 + p.2))) (L₁ p) := hFTC (-(p.1 + p.2))
  have hd2 : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, hypTriHalfAngleU θ t)
      (hypTriHalfAngleU θ (p.2 - p.1)) (L₂ p) := hFTC (p.2 - p.1)
  have h1 := hd1.hasFDerivAt.comp p L₁.hasFDerivAt
  have h2 := hd2.hasFDerivAt.comp p L₂.hasFDerivAt
  refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [L₁, L₂, hypTriBetaLeftU_def, hypTriBetaRightU_eq_sub_halfAngleU,
    add_apply, sub_apply, neg_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring

/-- At the origin `(0, 0)`, the single-edge potential `hypTriPotentialU θ` vanishes. -/
@[simp, grind =]
theorem hypTriPotentialU_zero (θ : ℝ) : hypTriPotentialU θ (0, 0) = 0 := by
  simp [hypTriPotentialU_def]

/-- Concrete evaluation of `hypTriBetaLeftU` on a symmetric right-angled `(1, 1, 1)` hyperbolic
triangle ($\theta = \pi / 2$, $u_1 = u_2 = u$). -/
@[simp, grind =]
theorem hypTriBetaLeftU_pi_div_two_diag (u : ℝ) :
    hypTriBetaLeftU (Real.pi / 2) u u = Real.arctan (Real.tanh (-u)) := by
  have hcot : Real.cot ((Real.pi / 2) / 2) = 1 := by
    rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.cot_eq_cos_div_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity)]
  rw [hypTriBetaLeftU_def, sub_self, hypTriHalfAngleU_zero, add_zero, hypTriHalfAngleU_def, hcot,
    one_mul, show -(u + u) / 2 = -u by ring]

end GeneralizedCirclePattern

end Papers.arxiv_2504_09172
