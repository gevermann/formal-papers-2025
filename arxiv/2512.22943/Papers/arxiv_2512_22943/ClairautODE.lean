module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Remizov, "A Note on the Legendre
   Transformation", arXiv:2512.22943 (v3), https://arxiv.org/abs/2512.22943v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2512_22943.ContactJet
public import Papers.arxiv_2512_22943.Curves

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Dual Implicit First-Order ODEs and the Clairaut Differential Equation

Formalization of Section 2.3 of Alexey Remizov, *A Note on the Legendre Transformation*
(`arXiv:2512.22943v3`, `Legendre.tex`, lines 391–517), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22943.dualODE`, `Papers.arxiv_2512_22943.IsJetIntegralCurveAt`,
  `Papers.arxiv_2512_22943.isJetIntegralCurveAt_legendreTransformJ1_iff`: dual first-order
  implicit ODEs and invariance of Legendrian integral curves.
- `Papers.arxiv_2512_22943.clairautODE`, `Papers.arxiv_2512_22943.IsClairautSolutionOn`,
  `Papers.arxiv_2512_22943.clairautDiscriminant`, `Papers.arxiv_2512_22943.clairautLine`,
  `Papers.arxiv_2512_22943.clairaut_c2_const_or_discriminant`: classical Clairaut equation,
  discriminant envelope, tangent-line family, and `C²` solution classification.
- `Papers.arxiv_2512_22943.genClairautODE`,
  `Papers.arxiv_2512_22943.genClairaut_discriminant_integralCurve`,
  `Papers.arxiv_2512_22943.example_genClairaut_paramLine_solution_and_tangent`: generalized
  Clairaut equation `F(p, xp - y) = 0` and cubic-cusp duality `p³ = (xp - y)²`.

## Source correspondence

- `arXiv:2512.22943v3` (`Legendre.tex`, Section 2.3, lines 391–517):
  - Eq. `\eqref{E-diffur}`–`\eqref{E-diffur2}` (lines 395–420): `dualODE`, `dualODE_involutive`,
    `IsJetIntegralCurveAt`, `isJetIntegralCurveAt_legendreTransformJ1_iff`.
  - Eq. `\eqref{E16}`, `\eqref{E17}`, `\eqref{E17-}` (lines 422–448): `clairautODE`,
    `dualODE_clairautODE`, `clairautDiscriminant`, `clairautLine`,
    `clairautLine_isClairautSolution`, `clairautLine_tangent_to_discriminant`,
    `clairaut_c2_const_or_discriminant`.
  - Example 5, Eq. `\eqref{semic}` & Fig. 6 `\label{ris06-6}` (lines 449–475):
    `clairautDiscriminant_cube`, `isSemicubicCuspAt_clairautDiscriminant_cube`.
  - Eq. `\eqref{E16001}` (lines 478–492): `genClairautODE`, `dualODE_genClairautODE`,
    `genClairaut_line_iff`, `genClairaut_discriminant_integralCurve`.
  - Example 6, Eq. `\eqref{E16002}` & `\eqref{Wright}` (lines 494–516):
    `example_genClairaut_singularSolution`, `example_genClairaut_dual_from_cusp`,
    `example_genClairaut_line_iff`, `example_genClairaut_paramLine_solution_and_tangent`.

## Formalization notes

None in Section 2.3.
-/

public section

noncomputable section

open Filter Topology
open scoped Asymptotics ContDiff Manifold

namespace Papers.arxiv_2512_22943

/-! ### Dual First-Order Implicit ODEs (`\eqref{E-diffur}`–`\eqref{E-diffur2}`) -/

/-- The dual first-order implicit ODE function `q ↦ F (legendreTransformJ1 q)` on `J¹`. -/
def dualODE (F : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  F (legendreTransformJ1 q)

/-- Unapplied definition of `dualODE`. -/
theorem dualODE_def (F : ℝ × ℝ × ℝ → ℝ) :
    dualODE F = fun q ↦ F (legendreTransformJ1 q) := by rfl

/-- Coordinate evaluation of `dualODE` at `(X, Y, P)`. -/
@[simp, grind =]
theorem dualODE_apply (F : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    dualODE F q = F (q.2.2, q.1 * q.2.2 - q.2.1, q.1) := by
  rw [dualODE_def]
  simp only [legendreTransformJ1_apply]

/-- Taking the dual implicit ODE twice recovers the original ODE function. -/
@[simp]
theorem dualODE_involutive (F : ℝ × ℝ × ℝ → ℝ) : dualODE (dualODE F) = F := by
  funext q
  rw [dualODE_def, dualODE_def]
  dsimp only
  rw [legendreTransformJ1_involutive]

/-- A curve `γ` in `J¹ = ℝ × ℝ × ℝ` is a jet integral curve of `F(x, y, p) = 0` at parameter `t`
if `γ` is differentiable at `t`, lies on `{F = 0}` at `t`, and its velocity at `t` belongs to the
contact hyperplane `ker (dy - p dx)`. -/
def IsJetIntegralCurveAt (F : ℝ × ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : Prop :=
  DifferentiableAt ℝ γ t ∧ F (γ t) = 0 ∧
    (deriv γ t : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)) ∈ jetContactForm.kerDistribution (γ t)

/-- Unapplied definition of `IsJetIntegralCurveAt`. -/
theorem isJetIntegralCurveAt_def (F : ℝ × ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    IsJetIntegralCurveAt F γ t =
      (DifferentiableAt ℝ γ t ∧ F (γ t) = 0 ∧
        (deriv γ t : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)) ∈
          jetContactForm.kerDistribution (γ t)) := by rfl

/-- Pointwise characterization of `IsJetIntegralCurveAt`. -/
@[simp, grind =]
theorem isJetIntegralCurveAt_iff (F : ℝ × ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    IsJetIntegralCurveAt F γ t ↔
      DifferentiableAt ℝ γ t ∧ F (γ t) = 0 ∧
        (deriv γ t : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)) ∈
          jetContactForm.kerDistribution (γ t) := by rfl

/-- Coordinate characterization of `IsJetIntegralCurveAt` via `y'(t) = p(t) * x'(t)`. -/
theorem isJetIntegralCurveAt_iff_coord (F : ℝ × ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    IsJetIntegralCurveAt F γ t ↔
      DifferentiableAt ℝ γ t ∧ F (γ t) = 0 ∧
        deriv (fun s ↦ (γ s).2.1) t = (γ t).2.2 * deriv (fun s ↦ (γ s).1) t := by
  rw [isJetIntegralCurveAt_iff]
  refine and_congr_right fun hγ ↦ and_congr_right fun _ ↦ ?_
  exact deriv_mem_kerDistribution_jetContactForm_iff hγ

private lemma differentiable_legendreTransformJ1 :
    Differentiable ℝ (legendreTransformJ1 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) := by
  rw [legendreTransformJ1_def]
  exact differentiable_snd.snd.prodMk
    (((differentiable_fst.mul differentiable_snd.snd).sub differentiable_snd.fst).prodMk
      differentiable_fst)

private lemma isJetIntegralCurveAt_legendreTransformJ1 {F : ℝ × ℝ × ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (h : IsJetIntegralCurveAt F γ t) :
    IsJetIntegralCurveAt (dualODE F) (legendreTransformJ1 ∘ γ) t := by
  obtain ⟨hγ, hF, hker⟩ := (isJetIntegralCurveAt_iff F γ t).mp h
  have hleg := differentiable_legendreTransformJ1 (γ t)
  refine (isJetIntegralCurveAt_iff (dualODE F) (legendreTransformJ1 ∘ γ) t).mpr ⟨?_, ?_, ?_⟩
  · exact hleg.comp t hγ
  · rw [Function.comp_apply, dualODE_def]
    dsimp only
    rw [legendreTransformJ1_involutive, hF]
  · have hcomp : deriv (legendreTransformJ1 ∘ γ) t =
        fderiv ℝ legendreTransformJ1 (γ t) (deriv γ t) :=
      (hleg.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv
    have hmf : (deriv (legendreTransformJ1 ∘ γ) t :
          TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) ((legendreTransformJ1 ∘ γ) t)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) legendreTransformJ1 (γ t)
          (deriv γ t : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)) := by
      rw [mfderiv_eq_fderiv]
      exact hcomp
    exact hmf.symm ▸ (Diffeomorph.isContactomorphism_iff.mp isContactomorphism_legendreTransformJ1
      (γ t) (deriv γ t)).mpr hker

/-- The Legendre transformation on `J¹` maps jet integral curves of `F` bijectively to jet
integral curves of `dualODE F`. -/
theorem isJetIntegralCurveAt_legendreTransformJ1_iff (F : ℝ × ℝ × ℝ → ℝ)
    (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    IsJetIntegralCurveAt (dualODE F) (legendreTransformJ1 ∘ γ) t ↔
      IsJetIntegralCurveAt F γ t := by
  refine ⟨fun h ↦ ?_, isJetIntegralCurveAt_legendreTransformJ1⟩
  have h' := isJetIntegralCurveAt_legendreTransformJ1 h
  have hcomp : legendreTransformJ1 ∘ (legendreTransformJ1 ∘ γ) = γ := by
    funext s
    exact legendreTransformJ1_involutive (γ s)
  rw [dualODE_involutive, hcomp] at h'
  exact h'

/-- Legendrian lift of a function graph `x ↦ (x, y x)` evaluates to `(x, y x, deriv y x)`. -/
@[simp, grind =]
theorem legendrianLift_id (y : ℝ → ℝ) (x : ℝ) :
    legendrianLift id y x = (x, y x, deriv y x) := by
  rw [legendrianLift_apply, deriv_id, div_one]
  rfl

/-- If `y` is `C²` at `x` and solves `F(x, y(x), y'(x)) = 0`, then its graph Legendrian lift
is a jet integral curve of `F` at `x`. -/
theorem isJetIntegralCurveAt_graph {F : ℝ × ℝ × ℝ → ℝ} {y : ℝ → ℝ} {x : ℝ}
    (hy : ContDiffAt ℝ 2 y x) (hF : F (x, y x, deriv y x) = 0) :
    IsJetIntegralCurveAt F (legendrianLift id y) x := by
  have hdy : DifferentiableAt ℝ (deriv y) x :=
    (hy.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdiff : DifferentiableAt ℝ (legendrianLift id y) x := by
    have hfun : legendrianLift id y = fun s ↦ (s, y s, deriv y s) :=
      funext (legendrianLift_id y)
    rw [hfun]
    exact differentiableAt_id.prodMk ((hy.differentiableAt (by norm_num)).prodMk hdy)
  rw [isJetIntegralCurveAt_iff]
  refine ⟨hdiff, ?_, legendrianLift_horizontal contDiffAt_id hy (by simp)⟩
  rw [legendrianLift_id]
  exact hF

/-! ### Classical Clairaut Differential Equation (`\eqref{E16}`–`\eqref{E17-}`) -/

/-- The implicit ODE function `q ↦ x * p - y - f(p)` defining the Clairaut differential equation
`x y' - y = f(y')`. -/
def clairautODE (f : ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  q.1 * q.2.2 - q.2.1 - f q.2.2

/-- Unapplied definition of `clairautODE`. -/
theorem clairautODE_def (f : ℝ → ℝ) :
    clairautODE f = fun q ↦ q.1 * q.2.2 - q.2.1 - f q.2.2 := by rfl

/-- Evaluation of `clairautODE` at `(x, y, p)`. -/
@[simp, grind =]
theorem clairautODE_apply (f : ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    clairautODE f q = q.1 * q.2.2 - q.2.1 - f q.2.2 := by rfl

/-- Under `dualODE`, the Clairaut differential equation transforms into the algebraic graph
relation `Y - f(X)` independent of the derivative coordinate `P`. -/
theorem dualODE_clairautODE (f : ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    dualODE (clairautODE f) q = q.2.1 - f q.1 := by
  rw [dualODE_apply, clairautODE_apply]
  ring

/-- Vanishing of `dualODE (clairautODE f)` at `(X, Y, P)` is equivalent to `Y = f(X)`. -/
theorem dualODE_clairautODE_eq_zero_iff (f : ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    dualODE (clairautODE f) q = 0 ↔ q.2.1 = f q.1 := by
  rw [dualODE_clairautODE, sub_eq_zero]

/-- Any jet integral curve of `clairautODE f` maps under `legendreTransformJ1` into the graph
`Y = f(X)` at parameter `t`. -/
theorem legendreTransformJ1_mem_graph_of_clairautIntegralCurve {f : ℝ → ℝ}
    {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (h : IsJetIntegralCurveAt (clairautODE f) γ t) :
    (legendreTransformJ1 (γ t)).2.1 = f (legendreTransformJ1 (γ t)).1 := by
  have hdual := (isJetIntegralCurveAt_legendreTransformJ1_iff (clairautODE f) γ t).mpr h
  exact (dualODE_clairautODE_eq_zero_iff f (legendreTransformJ1 (γ t))).mp
    ((isJetIntegralCurveAt_iff _ _ _).mp hdual).2.1

/-- Classical scalar solution predicate for `x y'(x) - y(x) = f(y'(x))` on a set `s ⊆ ℝ`. -/
def IsClairautSolutionOn (f y : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, DifferentiableAt ℝ y x ∧ x * deriv y x - y x = f (deriv y x)

/-- Unapplied definition of `IsClairautSolutionOn`. -/
theorem isClairautSolutionOn_def (f y : ℝ → ℝ) (s : Set ℝ) :
    IsClairautSolutionOn f y s =
      (∀ x ∈ s, DifferentiableAt ℝ y x ∧ x * deriv y x - y x = f (deriv y x)) := by rfl

/-- Unfolding equivalence for `IsClairautSolutionOn`. -/
@[simp, grind =]
theorem isClairautSolutionOn_iff (f y : ℝ → ℝ) (s : Set ℝ) :
    IsClairautSolutionOn f y s ↔
      ∀ x ∈ s, DifferentiableAt ℝ y x ∧ x * deriv y x - y x = f (deriv y x) := by rfl

/-- The discriminant (envelope) curve `p ↦ (f'(p), p f'(p) - f(p))` of the Clairaut equation. -/
def clairautDiscriminant (f : ℝ → ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) :=
  planarCurve (deriv f) (fun p ↦ p * deriv f p - f p)

/-- Unapplied definition of `clairautDiscriminant`. -/
theorem clairautDiscriminant_def (f : ℝ → ℝ) :
    clairautDiscriminant f = planarCurve (deriv f) (fun p ↦ p * deriv f p - f p) := by rfl

/-- First coordinate `(clairautDiscriminant f p) 0 = deriv f p`. -/
@[simp, grind =]
theorem clairautDiscriminant_apply_zero (f : ℝ → ℝ) (p : ℝ) :
    clairautDiscriminant f p 0 = deriv f p := by
  rw [clairautDiscriminant_def, planarCurve_apply_zero]

/-- Second coordinate `(clairautDiscriminant f p) 1 = p * deriv f p - f p`. -/
@[simp, grind =]
theorem clairautDiscriminant_apply_one (f : ℝ → ℝ) (p : ℝ) :
    clairautDiscriminant f p 1 = p * deriv f p - f p := by
  rw [clairautDiscriminant_def, planarCurve_apply_one]

/-- The Legendre image of the Legendrian lift of the graph `Y = f(X)` projects to
`clairautDiscriminant f`. -/
theorem legendreTransformJ1_legendrianLift_id (f : ℝ → ℝ) (p : ℝ) :
    legendreTransformJ1 (legendrianLift id f p) =
      (clairautDiscriminant f p 0, clairautDiscriminant f p 1, p) := by
  simp

/-- The straight-line family `y(x) = c x - f(c)` of Clairaut solutions indexed by slope `c`. -/
def clairautLine (f : ℝ → ℝ) (c x : ℝ) : ℝ :=
  c * x - f c

/-- Unapplied definition of `clairautLine`. -/
theorem clairautLine_def (f : ℝ → ℝ) (c : ℝ) :
    clairautLine f c = fun x ↦ c * x - f c := by rfl

/-- Evaluation of `clairautLine`. -/
@[simp, grind =]
theorem clairautLine_apply (f : ℝ → ℝ) (c x : ℝ) :
    clairautLine f c x = c * x - f c := by rfl

/-- Derivative of `clairautLine f c` at every point `x` equals the constant slope `c`. -/
@[simp]
theorem deriv_clairautLine (f : ℝ → ℝ) (c x : ℝ) :
    deriv (clairautLine f c) x = c := by
  rw [clairautLine_def]
  have hd : HasDerivAt (fun t : ℝ ↦ c * t - f c) c x := by
    simpa using ((hasDerivAt_id x).const_mul c).sub_const (f c)
  exact hd.deriv

/-- Every straight line `y(x) = c x - f(c)` is a global solution of the Clairaut equation
on `ℝ`. -/
theorem clairautLine_isClairautSolution (f : ℝ → ℝ) (c : ℝ) :
    IsClairautSolutionOn f (clairautLine f c) Set.univ := by
  rw [isClairautSolutionOn_iff]
  intro x _
  have hd : HasDerivAt (clairautLine f c) c x := by
    rw [clairautLine_def]
    simpa using ((hasDerivAt_id x).const_mul c).sub_const (f c)
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv, clairautLine_apply]
  ring

/-- The Legendre transform of the Legendrian lift of `clairautLine f c` has constant `(X, Y)`
projection `(c, f c)` on the dual graph `Y = f(X)`. -/
theorem legendreTransformJ1_legendrianLift_clairautLine (f : ℝ → ℝ) (c x : ℝ) :
    legendreTransformJ1 (legendrianLift id (clairautLine f c) x) = (c, f c, x) := by
  simp only [legendrianLift_id, deriv_clairautLine, clairautLine_apply, legendreTransformJ1_apply]
  refine Prod.ext rfl (Prod.ext (by ring) rfl)

private lemma deriv_deriv_eq_iteratedDeriv_two (f : ℝ → ℝ) (p : ℝ) :
    deriv (deriv f) p = iteratedDeriv 2 f p := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma hasDerivAt_mul_deriv_sub {f : ℝ → ℝ} {p : ℝ} (hf : ContDiffAt ℝ 2 f p) :
    HasDerivAt (fun t ↦ t * deriv f t - f t) (p * iteratedDeriv 2 f p) p := by
  have hf_d : HasDerivAt f (deriv f p) p := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hf'_d : HasDerivAt (deriv f) (iteratedDeriv 2 f p) p := by
    rw [← deriv_deriv_eq_iteratedDeriv_two]
    exact ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  exact (((hasDerivAt_id' p).mul hf'_d).sub hf_d).congr_deriv (by ring)

/-- For `f` of class `C²` at `p`, the lifted discriminant curve
`t ↦ (f'(t), t f'(t) - f(t), t)` is a jet integral curve of `clairautODE f` at `p`. -/
theorem clairautDiscriminant_isJetIntegralCurveAt {f : ℝ → ℝ} {p : ℝ}
    (hf : ContDiffAt ℝ 2 f p) :
    IsJetIntegralCurveAt (clairautODE f) (fun t ↦ (deriv f t, t * deriv f t - f t, t)) p := by
  have hdual : IsJetIntegralCurveAt (dualODE (clairautODE f)) (legendrianLift id f) p :=
    isJetIntegralCurveAt_graph hf (by rw [dualODE_clairautODE]; ring)
  have himg := (isJetIntegralCurveAt_legendreTransformJ1_iff
    (dualODE (clairautODE f)) (legendrianLift id f) p).mpr hdual
  rw [dualODE_involutive] at himg
  have hcomp : legendreTransformJ1 ∘ legendrianLift id f =
      fun t ↦ (deriv f t, t * deriv f t - f t, t) := by
    funext t
    simp
  rwa [hcomp] at himg

/-- At any non-inflection point `f''(p) ≠ 0`, the planar Legendrian lift of the discriminant
curve `t ↦ (f'(t), t f'(t) - f(t))` coincides with `(f'(p), p f'(p) - f(p), p)`. -/
theorem legendrianLift_clairautDiscriminant {f : ℝ → ℝ} {p : ℝ}
    (hf : ContDiffAt ℝ 2 f p) (hf'' : iteratedDeriv 2 f p ≠ 0) :
    legendrianLift (deriv f) (fun t ↦ t * deriv f t - f t) p =
      (deriv f p, p * deriv f p - f p, p) := by
  have hφ : deriv (deriv f) p = iteratedDeriv 2 f p := deriv_deriv_eq_iteratedDeriv_two f p
  have hψ : deriv (fun t ↦ t * deriv f t - f t) p = p * iteratedDeriv 2 f p :=
    (hasDerivAt_mul_deriv_sub hf).deriv
  rw [legendrianLift_apply, hφ, hψ, mul_div_cancel_right₀ p hf'']

/-- Every line `clairautLine f c` passes through `clairautDiscriminant f c`, and at points where
`f` is `C²` with `f''(c) ≠ 0` the discriminant curve has slope `c`, matching the line's slope. -/
theorem clairautLine_tangent_to_discriminant {f : ℝ → ℝ} {c : ℝ}
    (hf : ContDiffAt ℝ 2 f c) (hf'' : iteratedDeriv 2 f c ≠ 0) :
    clairautLine f c (clairautDiscriminant f c 0) = clairautDiscriminant f c 1 ∧
      deriv (fun p ↦ clairautDiscriminant f p 1) c /
          deriv (fun p ↦ clairautDiscriminant f p 0) c =
        deriv (clairautLine f c) (clairautDiscriminant f c 0) := by
  refine ⟨by simp, ?_⟩
  simp only [clairautDiscriminant_apply_zero, clairautDiscriminant_apply_one, deriv_clairautLine]
  rw [(hasDerivAt_mul_deriv_sub hf).deriv, deriv_deriv_eq_iteratedDeriv_two,
    mul_div_cancel_right₀ c hf'']

/-- Differentiating the Clairaut ODE along a `C²` solution `y` on `(a, b)` yields the factored
necessary condition `(x - f'(y'(x))) * y''(x) = 0`. -/
theorem clairaut_c2_factorization {f y : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f (deriv y x))
    (hy : ContDiffOn ℝ 2 y (Set.Ioo a b))
    (hsol : IsClairautSolutionOn f y (Set.Ioo a b)) :
    ∀ x ∈ Set.Ioo a b, (x - deriv f (deriv y x)) * deriv (deriv y) x = 0 := by
  intro x hx
  have hyx : ContDiffAt ℝ 2 y x := hy.contDiffAt (isOpen_Ioo.mem_nhds hx)
  have hy_d : HasDerivAt y (deriv y x) x := (hyx.differentiableAt (by norm_num)).hasDerivAt
  have hy'_d : HasDerivAt (deriv y) (deriv (deriv y) x) x :=
    ((hyx.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hlhs : HasDerivAt (fun s ↦ s * deriv y s - y s) (x * deriv (deriv y) x) x :=
    (((hasDerivAt_id' x).mul hy'_d).sub hy_d).congr_deriv (by ring)
  have hrhs : HasDerivAt (fun s ↦ f (deriv y s))
      (deriv f (deriv y x) * deriv (deriv y) x) x :=
    (hf x hx).hasDerivAt.comp x hy'_d
  have hev : (fun s ↦ s * deriv y s - y s) =ᶠ[𝓝 x] (fun s ↦ f (deriv y s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
    exact ((isClairautSolutionOn_iff f y (Set.Ioo a b)).mp hsol s hs).2
  have heq : x * deriv (deriv y) x = deriv f (deriv y x) * deriv (deriv y) x :=
    (hlhs.congr_of_eventuallyEq hev.symm).unique hrhs
  linarith

/-- A `C²` Clairaut solution on `(a, b)` whose second derivative vanishes identically belongs to
the straight-line family `clairautLine f c`. -/
theorem clairaut_c2_eq_clairautLine_of_deriv_deriv_eq_zero {f y : ℝ → ℝ} {a b : ℝ}
    (hy : ContDiffOn ℝ 2 y (Set.Ioo a b))
    (hsol : IsClairautSolutionOn f y (Set.Ioo a b))
    (hzero : ∀ x ∈ Set.Ioo a b, deriv (deriv y) x = 0) :
    ∃ c : ℝ, ∀ x ∈ Set.Ioo a b, y x = clairautLine f c x := by
  have hdy_diff : DifferentiableOn ℝ (deriv y) (Set.Ioo a b) :=
    (hy.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).differentiableOn (by norm_num)
  obtain ⟨c, hc⟩ :=
    isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hdy_diff hzero
  refine ⟨c, fun x hx ↦ ?_⟩
  have hxy := ((isClairautSolutionOn_iff f y (Set.Ioo a b)).mp hsol x hx).2
  rw [hc x hx] at hxy
  rw [clairautLine_apply]
  linarith

/-- At any point `x ∈ (a, b)` of a `C²` Clairaut solution where `y''(x) ≠ 0`, the graph point
`(x, y(x))` lies on `clairautDiscriminant f` at parameter `p = y'(x)`. -/
theorem clairaut_c2_mem_discriminant_of_deriv_deriv_ne_zero {f y : ℝ → ℝ} {a b x : ℝ}
    (hf : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ f (deriv y s))
    (hy : ContDiffOn ℝ 2 y (Set.Ioo a b))
    (hsol : IsClairautSolutionOn f y (Set.Ioo a b))
    (hx : x ∈ Set.Ioo a b) (hne : deriv (deriv y) x ≠ 0) :
    !₂[x, y x] = clairautDiscriminant f (deriv y x) := by
  have hfac := clairaut_c2_factorization hf hy hsol x hx
  have hx_eq : x = deriv f (deriv y x) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)
  have hy_eq : x * deriv y x - y x = f (deriv y x) :=
    ((isClairautSolutionOn_iff f y (Set.Ioo a b)).mp hsol x hx).2
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, clairautDiscriminant_apply_zero]
    exact hx_eq
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      clairautDiscriminant_apply_one]
    rw [← hx_eq]
    linarith

/-- Classification of `C²` Clairaut solutions on `(a, b)`: if `y'' = 0` throughout `(a, b)`,
then `y` is one of the straight lines `clairautLine f c`; at every point `x ∈ (a, b)` where
`y''(x) ≠ 0`, the point `(x, y(x))` lies on the discriminant envelope `clairautDiscriminant f`. -/
theorem clairaut_c2_const_or_discriminant {f y : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f (deriv y x))
    (hy : ContDiffOn ℝ 2 y (Set.Ioo a b))
    (hsol : IsClairautSolutionOn f y (Set.Ioo a b)) :
    ((∀ x ∈ Set.Ioo a b, deriv (deriv y) x = 0) →
        ∃ c : ℝ, ∀ x ∈ Set.Ioo a b, y x = clairautLine f c x) ∧
      ∀ x ∈ Set.Ioo a b, deriv (deriv y) x ≠ 0 →
        !₂[x, y x] = clairautDiscriminant f (deriv y x) :=
  ⟨clairaut_c2_eq_clairautLine_of_deriv_deriv_eq_zero hy hsol,
    fun _ hx hne ↦ clairaut_c2_mem_discriminant_of_deriv_deriv_ne_zero hf hy hsol hx hne⟩

/-! ### Semicubic Caustic Discriminant (`\label{semic}`, Example 5) -/

/-- For `f(p) = p³`, the Clairaut discriminant curve is the semicubic parabola
`p ↦ (3p², 2p³)`. -/
theorem clairautDiscriminant_cube (p : ℝ) :
    clairautDiscriminant (· ^ 3) p = !₂[3 * p ^ 2, 2 * p ^ 3] := by
  have hd : deriv (fun x : ℝ ↦ x ^ 3) p = 3 * p ^ 2 := by simp
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · simp [hd]
  · simp only [Fin.mk_one, Fin.isValue, clairautDiscriminant_apply_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    change p * deriv (fun x : ℝ ↦ x ^ 3) p - p ^ 3 = 2 * p ^ 3
    rw [hd]
    ring

/-- The discriminant curve of `x y' - y = (y')³` has a semicubic cusp at `p = 0`. -/
theorem isSemicubicCuspAt_clairautDiscriminant_cube :
    IsSemicubicCuspAt (clairautDiscriminant (· ^ 3)) 0 := by
  rw [isSemicubicCuspAt_iff, hasCuspOrderAt_iff]
  refine ⟨3, 2, by norm_num, ?_, ?_⟩
  · refine (Asymptotics.isLittleO_zero _ _).congr' (Filter.Eventually.of_forall fun s ↦ ?_)
      (EventuallyEq.refl _ _)
    simp [clairautDiscriminant_cube]
  · refine (Asymptotics.isLittleO_zero _ _).congr' (Filter.Eventually.of_forall fun s ↦ ?_)
      (EventuallyEq.refl _ _)
    simp [clairautDiscriminant_cube]

/-! ### Generalized Clairaut Differential Equation (`\eqref{E16001}`) -/

/-- The implicit ODE function `q ↦ F p (x p - y)` for the generalized Clairaut equation
`F(y', x y' - y) = 0`. -/
def genClairautODE (F : ℝ → ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  F q.2.2 (q.1 * q.2.2 - q.2.1)

/-- Unapplied definition of `genClairautODE`. -/
theorem genClairautODE_def (F : ℝ → ℝ → ℝ) :
    genClairautODE F = fun q ↦ F q.2.2 (q.1 * q.2.2 - q.2.1) := by rfl

/-- Evaluation of `genClairautODE` at `(x, y, p)`. -/
@[simp, grind =]
theorem genClairautODE_apply (F : ℝ → ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    genClairautODE F q = F q.2.2 (q.1 * q.2.2 - q.2.1) := by rfl

/-- Specializing `genClairautODE` to `F(u, v) = v - f(u)` recovers `clairautODE f`. -/
theorem genClairautODE_sub_eq_clairautODE (f : ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    genClairautODE (fun u v ↦ v - f u) q = clairautODE f q := by rfl

/-- Under `dualODE`, the generalized Clairaut ODE `F(p, x p - y) = 0` transforms into the
derivative-free planar equation `F(X, Y) = 0`. -/
theorem dualODE_genClairautODE (F : ℝ → ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    dualODE (genClairautODE F) q = F q.1 q.2.1 := by
  rw [dualODE_apply, genClairautODE_apply]
  congr 1
  ring

/-- An affine line `y(x) = a x + b` satisfies `genClairautODE F` everywhere iff `F a (-b) = 0`. -/
theorem genClairaut_line_iff (F : ℝ → ℝ → ℝ) (a b : ℝ) :
    (∀ x : ℝ, genClairautODE F (x, a * x + b, deriv (fun t ↦ a * t + b) x) = 0) ↔
      F a (-b) = 0 := by
  have hd : ∀ x : ℝ, deriv (fun t : ℝ ↦ a * t + b) x = a := fun x ↦ by
    have h : HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
      simpa using ((hasDerivAt_id x).const_mul a).add_const b
    exact h.deriv
  have heq : ∀ x : ℝ,
      genClairautODE F (x, a * x + b, deriv (fun t ↦ a * t + b) x) = F a (-b) := fun x ↦ by
    rw [genClairautODE_apply, hd x]
    congr 1
    ring
  refine ⟨fun h ↦ (heq 0).symm.trans (h 0), fun h x ↦ (heq x).trans h⟩

/-- If a regular `C²` curve `(X, Y)` lies on `F(X, Y) = 0` at `t` with `X'(t) ≠ 0`, then its
Legendre-dual Legendrian curve `s ↦ legendreTransformJ1 (legendrianLift X Y s)` is a jet integral
curve of `genClairautODE F` at `t`. -/
theorem genClairaut_discriminant_integralCurve {F : ℝ → ℝ → ℝ} {X Y : ℝ → ℝ} {t : ℝ}
    (hX : ContDiffAt ℝ 2 X t) (hY : ContDiffAt ℝ 2 Y t)
    (hX' : deriv X t ≠ 0) (hF : F (X t) (Y t) = 0) :
    IsJetIntegralCurveAt (genClairautODE F)
      (fun s ↦ legendreTransformJ1 (legendrianLift X Y s)) t := by
  have hdX : DifferentiableAt ℝ (deriv X) t :=
    (hX.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdY : DifferentiableAt ℝ (deriv Y) t :=
    (hY.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hlift_diff : DifferentiableAt ℝ (legendrianLift X Y) t := by
    rw [legendrianLift_def]
    exact (hX.differentiableAt (by norm_num)).prodMk
      ((hY.differentiableAt (by norm_num)).prodMk (hdY.div hdX hX'))
  have hdual : IsJetIntegralCurveAt (dualODE (genClairautODE F)) (legendrianLift X Y) t := by
    rw [isJetIntegralCurveAt_iff]
    refine ⟨hlift_diff, ?_, legendrianLift_horizontal hX hY hX'⟩
    rw [dualODE_genClairautODE, legendrianLift_fst, legendrianLift_snd_fst]
    exact hF
  have himg := (isJetIntegralCurveAt_legendreTransformJ1_iff
    (dualODE (genClairautODE F)) (legendrianLift X Y) t).mpr hdual
  rwa [dualODE_involutive] at himg

/-- At a regular non-vertical point `(X t, Y t)` on `F(X, Y) = 0` where `X` and `Y` are
differentiable at `t` with `X'(t) ≠ 0`, the affine line `y(x) = X(t) x - Y(t)` solves
`genClairautODE F` everywhere, passes through the dual point
`q = legendreTransformJ1 (legendrianLift X Y t)` evaluated at that regular non-vertical point with
slope `q.2.2 = X t`, and satisfies the envelope contact condition `(X s * q.1 - Y s)'(t) = 0`. -/
theorem genClairaut_line_tangent_to_dualCurve {F : ℝ → ℝ → ℝ} (X Y : ℝ → ℝ) {t : ℝ}
    (hX : DifferentiableAt ℝ X t) (hY : DifferentiableAt ℝ Y t) (hX' : deriv X t ≠ 0)
    (hF : F (X t) (Y t) = 0) :
    (∀ x : ℝ,
      genClairautODE F (x, X t * x - Y t, deriv (fun s ↦ X t * s - Y t) x) = 0) ∧
      (let q := legendreTransformJ1 (legendrianLift X Y t);
        X t * q.1 - Y t = q.2.1 ∧ deriv (fun s ↦ X t * s - Y t) q.1 = q.2.2 ∧
          HasDerivAt (fun s ↦ X s * q.1 - Y s) 0 t) := by
  have hsub : (fun s : ℝ ↦ X t * s - Y t) = fun s ↦ X t * s + (-Y t) :=
    funext fun _ ↦ sub_eq_add_neg _ _
  refine ⟨?_, ?_⟩
  · simp only [hsub]
    exact (genClairaut_line_iff F (X t) (-Y t)).mpr (by simpa using hF)
  · dsimp only
    rw [legendrianLift_apply, legendreTransformJ1_apply]
    dsimp only
    refine ⟨by ring, ?_, ?_⟩
    · have hd : HasDerivAt (fun s : ℝ ↦ X t * s - Y t) (X t) (deriv Y t / deriv X t) := by
        simpa using ((hasDerivAt_id (deriv Y t / deriv X t)).const_mul (X t)).sub_const (Y t)
      exact hd.deriv
    · exact ((hX.hasDerivAt.mul_const (deriv Y t / deriv X t)).sub hY.hasDerivAt).congr_deriv
        (by rw [mul_div_cancel₀ (deriv Y t) hX', sub_self])

/-! ### Worked Cubic-Cusp Duality (`\eqref{E16002}`, `\eqref{Wright}`, Example 6) -/

/-- The cubic parabola `y(x) = (4 / 27) x³` is a singular solution of `(y')³ = (x y' - y)²`. -/
theorem example_genClairaut_singularSolution (x : ℝ) :
    let y := fun t : ℝ ↦ (4 / 27 : ℝ) * t ^ 3
    (deriv y x) ^ 3 = (x * deriv y x - y x) ^ 2 := by
  dsimp only
  have hd : deriv (fun t : ℝ ↦ (4 / 27 : ℝ) * t ^ 3) x = (4 / 9 : ℝ) * x ^ 2 := by
    have h : HasDerivAt (fun t : ℝ ↦ (4 / 27 : ℝ) * t ^ 3)
        ((4 / 27 : ℝ) * (3 * x ^ 2)) x := (hasDerivAt_pow 3 x).const_mul (4 / 27 : ℝ)
    rw [h.deriv]
    ring
  rw [hd]
  ring

/-- For `t ≠ 0`, the Legendre transform of the Legendrian lift of the semicubic parabola
`t ↦ (t², t³)` lies on the cubic parabola `y = (4 / 27) x³`. -/
theorem example_genClairaut_dual_from_cusp {t : ℝ} (ht : t ≠ 0) :
    let q := legendreTransformJ1 (legendrianLift (· ^ 2) (· ^ 3) t)
    q.2.1 = (4 / 27 : ℝ) * q.1 ^ 3 := by
  dsimp only
  rw [semicubicParabola_lift_eq.1 t ht, legendreTransformJ1_apply]
  dsimp only
  ring

/-- An affine line `y(x) = a x + b` solves `(y')³ = (x y' - y)²` everywhere iff `a³ = b²`. -/
theorem example_genClairaut_line_iff (a b : ℝ) :
    (∀ x : ℝ,
      (deriv (fun t ↦ a * t + b) x) ^ 3 =
        (x * deriv (fun t ↦ a * t + b) x - (a * x + b)) ^ 2) ↔
      a ^ 3 = b ^ 2 := by
  have hiff := genClairaut_line_iff (fun u v ↦ u ^ 3 - v ^ 2) a b
  simp only [genClairautODE_apply, sub_eq_zero, even_two.neg_pow] at hiff
  exact hiff

/-- Along any affine line `y(x) = a x + b`, the constant-replacement equation `a³ = (a x - y(x))²`
holds iff `a³ = b²`. -/
theorem example_genClairaut_wright_form_iff (a b : ℝ) :
    (∀ x : ℝ, a ^ 3 = (a * x - (a * x + b)) ^ 2) ↔ a ^ 3 = b ^ 2 := by
  have heq : ∀ x : ℝ, (a * x - (a * x + b)) ^ 2 = b ^ 2 := fun x ↦ by ring
  refine ⟨fun h ↦ (h 0).trans (heq 0), fun h x ↦ h.trans (heq x).symm⟩

/-- Rational parametrization of the semicubic relation `a³ = b²` via `(a, b) = (c², c³)`. -/
theorem example_genClairaut_cusp_param_iff (a b : ℝ) :
    a ^ 3 = b ^ 2 ↔ ∃ c : ℝ, a = c ^ 2 ∧ b = c ^ 3 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · refine ⟨0, by simp [ha], ?_⟩
      have hb2 : b ^ 2 = 0 := by
        rw [← h, ha]
        ring
      simpa using sq_eq_zero_iff.mp hb2
    · refine ⟨b / a, ?_, ?_⟩
      · symm
        field_simp [ha]
        exact h.symm
      · symm
        field_simp [ha]
        rw [h]
        ring
  · rintro ⟨c, rfl, rfl⟩
    ring

/-- Every line `y(x) = c² x + c³` solves `(y')³ = (x y' - y)²` globally and is tangent to the
singular cubic parabola `y(x) = (4 / 27) x³` at `x₀ = -(3 / 2) c`. -/
theorem example_genClairaut_paramLine_solution_and_tangent (c : ℝ) :
    (∀ x : ℝ,
      (deriv (fun t ↦ c ^ 2 * t + c ^ 3) x) ^ 3 =
        (x * deriv (fun t ↦ c ^ 2 * t + c ^ 3) x - (c ^ 2 * x + c ^ 3)) ^ 2) ∧
      (let x₀ := -(3 / 2 : ℝ) * c;
        c ^ 2 * x₀ + c ^ 3 = (4 / 27 : ℝ) * x₀ ^ 3 ∧
          deriv (fun t : ℝ ↦ (4 / 27 : ℝ) * t ^ 3) x₀ = c ^ 2) := by
  refine ⟨(example_genClairaut_line_iff (c ^ 2) (c ^ 3)).mpr (by ring), ?_⟩
  dsimp only
  refine ⟨by ring, ?_⟩
  have h : HasDerivAt (fun t : ℝ ↦ (4 / 27 : ℝ) * t ^ 3)
      ((4 / 27 : ℝ) * (3 * (-(3 / 2 : ℝ) * c) ^ 2)) (-(3 / 2 : ℝ) * c) :=
    (hasDerivAt_pow 3 (-(3 / 2 : ℝ) * c)).const_mul (4 / 27 : ℝ)
  rw [h.deriv]
  ring

end Papers.arxiv_2512_22943

end
