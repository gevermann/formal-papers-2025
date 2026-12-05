module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Adela Mihai, Cihan
   Özgür, "Torqued and Anti-Torqued Vector Fields on Hyperbolic Spaces", arXiv:2504.13514,
   https://arxiv.org/abs/2504.13514. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_13514.TorseForming
public import Papers.arxiv_2504_13514.UpperHalfSpace
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature expansions and conformal-scalar gradients

This module formalizes the Riemannian curvature identities and gradient formulas for
torse-forming, torqued, and anti-torqued vector fields under standard Lean axioms, following
Section 4 of Aydin, Mihai, and Özgür (`arXiv:2504.13514`).

## Main declarations

* `Papers.«arxiv-2504.13514».curvatureTensor_isTorseForming`,
  `Papers.«arxiv-2504.13514».curvatureTensor_isTorqued`,
  `Papers.«arxiv-2504.13514».mextDeriv_vectorFieldFlatForm_isAntiTorqued`, and
  `Papers.«arxiv-2504.13514».curvatureTensor_isAntiTorqued`: general Levi-Civita curvature
  expansions and closedness of the dual 1-form of an anti-torqued vector field on any smooth
  Riemannian manifold.
* `Papers.«arxiv-2504.13514».mextDeriv_eq_zero_of_isTorqued_of_three_le_finrank`,
  `Papers.«arxiv-2504.13514».mgradient_eq_of_isTorqued_of_three_le_finrank`, and
  `Papers.«arxiv-2504.13514».mgradient_eq_of_isAntiTorqued_of_three_le_finrank`: local
  constant-curvature `-1` consequences in dimension at least three.
* `Papers.«arxiv-2504.13514».isCompleteVectorField_of_norm_le_upperHalfSpace` and
  `Papers.«arxiv-2504.13514».eq_one_or_eq_neg_one_of_hasDerivAt_one_sub_sq`: completeness of
  bounded-norm smooth vector fields on `UpperHalfSpace E` and classification of nowhere-zero
  global solutions to the Riccati equation `h' = 1 - h²`.
* `Papers.«arxiv-2504.13514».scalar_sq_eq_norm_sq_of_isTorqued_upperHalfSpace`,
  `Papers.«arxiv-2504.13514».mgradient_eq_of_isTorqued_upperHalfSpace`,
  `Papers.«arxiv-2504.13514».mgradient_ne_zero_of_isTorqued_upperHalfSpace`,
  `Papers.«arxiv-2504.13514».mextDeriv_eq_zero_of_isTorqued_upperHalfSpace`,
  `Papers.«arxiv-2504.13514».norm_ne_one_of_isAntiTorqued_upperHalfSpace`,
  `Papers.«arxiv-2504.13514».mgradient_eq_of_isAntiTorqued_upperHalfSpace`, and
  `Papers.«arxiv-2504.13514».mgradient_ne_zero_of_isAntiTorqued_upperHalfSpace`: global gradient
  and closedness identities on `UpperHalfSpace E` in all dimensions at least two
  (`[Nontrivial E]`), including the hyperbolic plane `ℍ²` where triples of linearly independent
  tangent vectors do not exist.

## Source correspondence

* Section 4 (`Manuscript-Aydin-Mihai-Ozgur.tex`, equations `torq-hyp-curv1`–`torq-hyp-curv3` and
  lines 368–407): curvature expansion, closedness of the generating 1-form, and gradient formula
  `∇f = V + f W` (plus non-vanishing of `∇f`) for torqued vector fields.
* Section 4 (`Manuscript-Aydin-Mihai-Ozgur.tex`, unnumbered display labeled `anti-hyp` and lines
  452–476): closedness `dν = 0` of the dual 1-form, curvature expansion, and gradient formula
  `∇f = (1 - f²) V` (plus non-vanishing of `∇f`) for anti-torqued vector fields.

## Formalization notes

See `README.md#formalization-notes`:
* In the unnumbered curvature display labeled `anti-hyp` (`Manuscript-Aydin-Mihai-Ozgur.tex`,
  line 455), expanding `R(X, Y) V` from `ω = -f ν` produces `-f dν(X, Y) V` rather than
  `+dν(X, Y) V`; because `dν = 0` holds unconditionally
  (`mextDeriv_vectorFieldFlatForm_isAntiTorqued`), this term vanishes identically and yields the
  repaired formula `curvatureTensor_isAntiTorqued`.
* In lines 391–404 and 464–473, choosing a linearly independent triple `{X, Y, V}` requires
  dimension `n ≥ 3`; on `UpperHalfSpace E` we also establish the same identities for `n = 2`
  (and all `n ≥ 2`, `[Nontrivial E]`) via global flow completeness and the Riccati ODE along
  unit-speed integral curves of `V / ‖V‖`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace VectorField
open scoped Manifold TauCeti Topology

namespace Papers.arxiv_2504_13514

open CovariantDerivative TauCeti TauCeti.Manifold

section CurvatureExpansions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
private lemma contMDiff_apply_oneForm (ω : SmoothForm I M ℝ 1)
    {X : Π y : M, TangentSpace I y} (hX : CMDiff (⊤ : ℕ∞) (T% X)) :
    ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (fun y ↦ ω.1 y ![X y]) := by
  have heq : (fun y ↦ ω.1 y ![X y]) = fun y ↦ inner ℝ (generative ω y) (X y) :=
    funext fun y ↦ (inner_generative ω y (X y)).symm
  rw [heq]
  exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun z : M ↦ TangentSpace I z) (b := id)
    (contMDiff_generative ω) hX

/-- For any torse-forming vector field `(V, f, ω)` on a smooth Riemannian manifold, the
Levi-Civita curvature tensor applied to `V` expands in terms of `df`, `ω`, and `dω`. -/
theorem curvatureTensor_isTorseForming {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsTorseForming V f ω) (x : M)
    (u w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u w (V x) =
      (-mvfderiv I f x w + f x * ω.1 x ![w]) • u +
        (mvfderiv I f x u - f x * ω.1 x ![u]) • w +
        (mextDeriv ω.1 x ![u, w]) • V x := by
  let cov := leviCivitaConnection I M
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E (⊤ : ℕ∞) u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E (⊤ : ℕ∞) w
  have hXd : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have hVd : MDiffAt (T% V) x := (h.contMDiff_field x).mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt I 𝓘(ℝ) f x := (h.contMDiff_scalar x).mdifferentiableAt (by simp)
  have hωX : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ω.1 y ![X y]) x :=
    ((contMDiff_apply_oneForm ω hX) x).mdifferentiableAt (by simp)
  have hωY : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ω.1 y ![Y y]) x :=
    ((contMDiff_apply_oneForm ω hY) x).mdifferentiableAt (by simp)
  rw [cov.curvatureTensor_apply x hX hY h.contMDiff_field, cov.curvatureOperator_apply]
  have hcovY : (fun y ↦ cov V y (Y y)) = f • Y + (fun y ↦ ω.1 y ![Y y]) • V :=
    funext fun y ↦ h.covariantDerivative_eq y (Y y)
  have hcovX : (fun y ↦ cov V y (X y)) = f • X + (fun y ↦ ω.1 y ![X y]) • V :=
    funext fun y ↦ h.covariantDerivative_eq y (X y)
  have hfYd : MDiffAt (T% (f • Y)) x :=
    ((h.contMDiff_scalar.smul_section hY) x).mdifferentiableAt (by simp)
  have hfXd : MDiffAt (T% (f • X)) x :=
    ((h.contMDiff_scalar.smul_section hX) x).mdifferentiableAt (by simp)
  have hωYVd : MDiffAt (T% ((fun y ↦ ω.1 y ![Y y]) • V)) x :=
    (((contMDiff_apply_oneForm ω hY).smul_section h.contMDiff_field) x).mdifferentiableAt
      (by simp)
  have hωXVd : MDiffAt (T% ((fun y ↦ ω.1 y ![X y]) • V)) x :=
    (((contMDiff_apply_oneForm ω hX).smul_section h.contMDiff_field) x).mdifferentiableAt
      (by simp)
  rw [hcovY, hcovX,
    cov.isCovariantDerivativeOnUniv.add hfYd hωYVd (Set.mem_univ x),
    cov.isCovariantDerivativeOnUniv.add hfXd hωXVd (Set.mem_univ x),
    add_apply, add_apply,
    cov.isCovariantDerivativeOnUniv.leibniz hYd hfd,
    cov.isCovariantDerivativeOnUniv.leibniz hXd hfd,
    cov.isCovariantDerivativeOnUniv.leibniz hVd hωY,
    cov.isCovariantDerivativeOnUniv.leibniz hVd hωX]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [h.covariantDerivative_eq x (X x), h.covariantDerivative_eq x (Y x),
    h.covariantDerivative_eq x (mlieBracket I X Y x)]
  have htor : cov Y x (X x) - cov X x (Y x) = mlieBracket I X Y x :=
    (cov.isTorsionFree_iff.mp
      (cov.isTorsionFree_iff_torsion_eq_zero.mpr
        (torsion_leviCivitaConnection_eq_zero (I := I) (M := M)))) hXd hYd
  rw [SmoothForm.mextDeriv_apply_one (φ := ω) hXd hYd, ← htor]
  simp only [smul_add, smul_sub, smul_smul]
  module

/-- Specialization of `curvatureTensor_isTorseForming` to a torqued vector field. -/
theorem curvatureTensor_isTorqued {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {ω : SmoothForm I M ℝ 1} (h : IsTorqued V f ω) (x : M)
    (u w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u w (V x) =
      (-mvfderiv I f x w + f x * ω.1 x ![w]) • u +
        (mvfderiv I f x u - f x * ω.1 x ![u]) • w +
        (mextDeriv ω.1 x ![u, w]) • V x :=
  curvatureTensor_isTorseForming h.isTorseForming x u w

/-- The dual 1-form `vectorFieldFlatForm` of any anti-torqued vector field on a smooth Riemannian
manifold is closed (`dν = 0`). -/
theorem mextDeriv_vectorFieldFlatForm_isAntiTorqued {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (h : IsAntiTorqued V f) (x : M) :
    mextDeriv (vectorFieldFlatForm V h.contMDiff_field).1 x = 0 := by
  let cov := leviCivitaConnection I M
  let ν := vectorFieldFlatForm V h.contMDiff_field
  have hlc := isLeviCivitaConnection_leviCivitaConnection (I := I) (M := M)
  have hVd : MDiffAt (T% V) x := (h.contMDiff_field x).mdifferentiableAt (by simp)
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  obtain ⟨X, hX, hx0⟩ := FiberBundle.exists_contMDiff_section_eq I E (⊤ : ℕ∞) (v 0)
  obtain ⟨Y, hY, hy1⟩ := FiberBundle.exists_contMDiff_section_eq I E (⊤ : ℕ∞) (v 1)
  rw [← hx0, ← hy1]
  have hXd : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  rw [SmoothForm.mextDeriv_apply_one (φ := ν) hXd hYd]
  have hνY : (fun y ↦ ν.1 y ![Y y]) = fun y ↦ inner ℝ (V y) (Y y) :=
    funext fun y ↦ vectorFieldFlatForm_apply V h.contMDiff_field y (Y y)
  have hνX : (fun y ↦ ν.1 y ![X y]) = fun y ↦ inner ℝ (V y) (X y) :=
    funext fun y ↦ vectorFieldFlatForm_apply V h.contMDiff_field y (X y)
  rw [hνY, hνX, vectorFieldFlatForm_apply]
  have hd1 := hlc.isMetricCompatible.mvfderiv_inner_eq X hVd hYd
  have hd2 := hlc.isMetricCompatible.mvfderiv_inner_eq Y hVd hXd
  dsimp only at hd1 hd2
  have htor : cov Y x (X x) - cov X x (Y x) = mlieBracket I X Y x :=
    (cov.isTorsionFree_iff.mp
      (cov.isTorsionFree_iff_torsion_eq_zero.mpr
        (torsion_leviCivitaConnection_eq_zero (I := I) (M := M)))) hXd hYd
  dsimp only [cov] at htor
  rw [hd1, hd2, ← htor, inner_sub_right, h.covariantDerivative_eq x (X x),
    h.covariantDerivative_eq x (Y x)]
  simp only [real_inner_smul_left, inner_sub_left]
  rw [real_inner_comm (Y x) (X x)]
  change _ = (0 : ℝ)
  ring

/-- For any anti-torqued vector field `(V, f)` on a smooth Riemannian manifold, the Levi-Civita
curvature tensor applied to `V` expands solely in terms of `df`, `f²`, and metric pairings with
`V` (since `dν = 0`). -/
theorem curvatureTensor_isAntiTorqued {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (h : IsAntiTorqued V f) (x : M) (u w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u w (V x) =
      -(mvfderiv I f x w + f x ^ 2 * inner ℝ (V x) w) • u +
        (mvfderiv I f x u + f x ^ 2 * inner ℝ (V x) u) • w +
        (-mvfderiv I f x u * inner ℝ (V x) w + mvfderiv I f x w * inner ℝ (V x) u) • V x := by
  let g : C^((⊤ : ℕ∞) : WithTop ℕ∞)⟮I, M; ℝ⟯ := ⟨f, h.contMDiff_scalar⟩
  let ν := vectorFieldFlatForm V h.contMDiff_field
  let ω : SmoothForm I M ℝ 1 := -SmoothForm.funSMulₗ g ν
  have hω_apply (y : M) (z : TangentSpace I y) :
      ω.1 y ![z] = -(f y * inner ℝ (V y) z) := by
    rw [SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
      SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, vectorFieldFlatForm_apply,
      smul_eq_mul]
    rfl
  have htf : IsTorseForming V f ω := by
    refine ⟨h.contMDiff_field, h.contMDiff_scalar, h.ne_zero, fun y z ↦ ?_⟩
    rw [h.covariantDerivative_eq, hω_apply, smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
  rw [curvatureTensor_isTorseForming htf x u w, hω_apply x w, hω_apply x u]
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E (⊤ : ℕ∞) u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E (⊤ : ℕ∞) w
  have hXd : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt I 𝓘(ℝ) f x := (h.contMDiff_scalar x).mdifferentiableAt (by simp)
  have hνYd : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ν.1 y ![Y y]) x :=
    ((contMDiff_apply_oneForm ν hY) x).mdifferentiableAt (by simp)
  have hνXd : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ν.1 y ![X y]) x :=
    ((contMDiff_apply_oneForm ν hX) x).mdifferentiableAt (by simp)
  have hωY_eq : (fun y ↦ ω.1 y ![Y y]) = -(f * fun y ↦ ν.1 y ![Y y]) := by
    funext y; simp only [Pi.neg_apply, Pi.mul_apply, hω_apply, ν, vectorFieldFlatForm_apply]
  have hωX_eq : (fun y ↦ ω.1 y ![X y]) = -(f * fun y ↦ ν.1 y ![X y]) := by
    funext y; simp only [Pi.neg_apply, Pi.mul_apply, hω_apply, ν, vectorFieldFlatForm_apply]
  have hdν0 : mextDeriv ν.1 x ![X x, Y x] = 0 := by
    rw [mextDeriv_vectorFieldFlatForm_isAntiTorqued h x]; rfl
  have hdν := SmoothForm.mextDeriv_apply_one (φ := ν) hXd hYd
  rw [hdν0] at hdν
  have hdω : mextDeriv ω.1 x ![X x, Y x] =
      -mvfderiv I f x (X x) * inner ℝ (V x) (Y x) +
        mvfderiv I f x (Y x) * inner ℝ (V x) (X x) := by
    rw [SmoothForm.mextDeriv_apply_one (φ := ω) hXd hYd, hωY_eq, hωX_eq,
      hω_apply x (mlieBracket I X Y x), mvfderiv_neg, mvfderiv_neg,
      neg_apply, neg_apply, mvfderiv_mul hfd hνYd, mvfderiv_mul hfd hνXd]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [vectorFieldFlatForm_apply V h.contMDiff_field x (X x),
      vectorFieldFlatForm_apply V h.contMDiff_field x (Y x)]
    rw [vectorFieldFlatForm_apply V h.contMDiff_field x (mlieBracket I X Y x)] at hdν
    linear_combination f x * hdν
  rw [hdω]
  module

/-- Pointwise closedness of `ω` whenever `∇f x = V x + f x • generative ω x` holds at a point `x`
where `R(u, w)(V x) = ⟪u, V x⟫ w - ⟪w, V x⟫ u`. -/
private lemma mextDeriv_eq_zero_of_mgradient_eq
    {V : Π x : M, TangentSpace I x} {f : M → ℝ} {ω : SmoothForm I M ℝ 1}
    (h : IsTorseForming V f ω) {x : M}
    (hcurv_x : ∀ u w : TangentSpace I x,
      (leviCivitaConnection I M).curvatureTensor x u w (V x) =
        inner ℝ u (V x) • w - inner ℝ w (V x) • u)
    (hgrad : mgradient I f x = V x + f x • generative ω x) :
    mextDeriv ω.1 x = 0 := by
  have hrel (z : TangentSpace I x) :
      mvfderiv I f x z - f x * ω.1 x ![z] = inner ℝ z (V x) := by
    rw [← inner_mgradient z, hgrad, inner_add_left, real_inner_smul_left, inner_generative,
      real_inner_comm (V x) z]
    ring
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  have hR := (hcurv_x (v 0) (v 1)).symm.trans (curvatureTensor_isTorseForming h x (v 0) (v 1))
  have h0 := hrel (v 0)
  have h1 := hrel (v 1)
  have hneg : -mvfderiv I f x (v 1) + f x * ω.1 x ![v 1] = -inner ℝ (v 1) (V x) := by linarith
  have hsmul : (mextDeriv ω.1 x ![v 0, v 1]) • V x = 0 := by
    calc (mextDeriv ω.1 x ![v 0, v 1]) • V x
      _ = ((-mvfderiv I f x (v 1) + f x * ω.1 x ![v 1]) • v 0 +
            (mvfderiv I f x (v 0) - f x * ω.1 x ![v 0]) • v 1 +
            (mextDeriv ω.1 x ![v 0, v 1]) • V x) -
          ((-inner ℝ (v 1) (V x)) • v 0 + inner ℝ (v 0) (V x) • v 1) := by
          rw [hneg, h0]; module
      _ = (inner ℝ (v 0) (V x) • v 1 - inner ℝ (v 1) (V x) • v 0) -
          ((-inner ℝ (v 1) (V x)) • v 0 + inner ℝ (v 0) (V x) • v 1) := by
          rw [← hR]
      _ = 0 := by module
  exact (smul_eq_zero.mp hsmul).resolve_right (h.ne_zero x)

end CurvatureExpansions

section ThreeLeFinrank

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]

private lemma exists_ne_zero_orthogonal_pair {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (hdim : 3 ≤ Module.finrank ℝ F)
    (v u : F) :
    ∃ w : F, w ≠ 0 ∧ inner ℝ v w = 0 ∧ inner ℝ u w = 0 := by
  have hfv : Module.finrank ℝ (ℝ ∙ v) ≤ 1 := finrank_span_le_card ({v} : Set F)
  have hfu : Module.finrank ℝ (ℝ ∙ u) ≤ 1 := finrank_span_le_card ({u} : Set F)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ v) (ℝ ∙ u)
  have horth := Submodule.finrank_add_finrank_orthogonal ((ℝ ∙ v) ⊔ (ℝ ∙ u))
  have hpos : 0 < Module.finrank ℝ (((ℝ ∙ v) ⊔ (ℝ ∙ u))ᗮ) := by omega
  have : Nontrivial (((ℝ ∙ v) ⊔ (ℝ ∙ u))ᗮ) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨w, hw⟩, hw0⟩ := exists_ne (0 : ((ℝ ∙ v) ⊔ (ℝ ∙ u))ᗮ)
  refine ⟨w, fun h ↦ hw0 (Subtype.ext h), ?_, ?_⟩
  · exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)) hw
  · exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)) hw

/-- On a Riemannian manifold of dimension at least three whose curvature tensor has the constant
sectional curvature `-1` form, any torse-forming vector field `(V, f, ω)` satisfies
`∇f = V + f • generative ω`. -/
theorem mgradient_eq_of_isTorseForming_of_three_le_finrank
    {V : Π x : M, TangentSpace I x} {f : M → ℝ} {ω : SmoothForm I M ℝ 1}
    (h : IsTorseForming V f ω)
    (hcurv : ∀ x (u w z : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u w z =
        inner ℝ u z • w - inner ℝ w z • u)
    (hdim : 3 ≤ Module.finrank ℝ E) (x : M) :
    mgradient I f x = V x + f x • generative ω x := by
  symm
  rw [eq_mgradient_iff]
  intro u
  have hdim_x : 3 ≤ Module.finrank ℝ (TangentSpace I x) := by
    rwa [TauCeti.finrank_tangentSpace]
  obtain ⟨w, hw_ne, hVw, huw⟩ := exists_ne_zero_orthogonal_pair hdim_x (V x) u
  have hR := (hcurv x u w (V x)).symm.trans (curvatureTensor_isTorseForming h x u w)
  have hwV : inner ℝ w (V x) = 0 := by rw [real_inner_comm, hVw]
  have hip := congrArg (fun z ↦ inner ℝ z w) hR
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, huw, hVw, hwV,
    mul_zero, sub_zero, zero_add, add_zero] at hip
  have hww : inner ℝ w w ≠ 0 := inner_self_ne_zero.mpr hw_ne
  have hlin : mvfderiv I f x u - f x * ω.1 x ![u] = inner ℝ u (V x) :=
    mul_right_cancel₀ hww (by linarith)
  rw [inner_add_left, real_inner_smul_left, inner_generative, real_inner_comm u (V x)]
  linarith

/-- On a Riemannian manifold of dimension at least three whose curvature tensor has the constant
sectional curvature `-1` form, the generating 1-form of any torse-forming vector field is closed
(`dω = 0`). -/
theorem mextDeriv_eq_zero_of_isTorseForming_of_three_le_finrank
    {V : Π x : M, TangentSpace I x} {f : M → ℝ} {ω : SmoothForm I M ℝ 1}
    (h : IsTorseForming V f ω)
    (hcurv : ∀ x (u w z : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u w z =
        inner ℝ u z • w - inner ℝ w z • u)
    (hdim : 3 ≤ Module.finrank ℝ E) (x : M) :
    mextDeriv ω.1 x = 0 :=
  mextDeriv_eq_zero_of_mgradient_eq h (fun u w ↦ hcurv x u w (V x))
    (mgradient_eq_of_isTorseForming_of_three_le_finrank h hcurv hdim x)

/-- On a Riemannian manifold of dimension at least three with curvature `-1`, the generating
1-form of any torqued vector field is closed (`dω = 0`). -/
theorem mextDeriv_eq_zero_of_isTorqued_of_three_le_finrank
    {V : Π x : M, TangentSpace I x} {f : M → ℝ} {ω : SmoothForm I M ℝ 1}
    (h : IsTorqued V f ω)
    (hcurv : ∀ x (u w z : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u w z =
        inner ℝ u z • w - inner ℝ w z • u)
    (hdim : 3 ≤ Module.finrank ℝ E) (x : M) :
    mextDeriv ω.1 x = 0 :=
  mextDeriv_eq_zero_of_isTorseForming_of_three_le_finrank h.isTorseForming hcurv hdim x

/-- On a Riemannian manifold of dimension at least three with curvature `-1`, the conformal scalar
of any torqued vector field `(V, f, ω)` has gradient `∇f = V + f • generative ω`. -/
theorem mgradient_eq_of_isTorqued_of_three_le_finrank
    {V : Π x : M, TangentSpace I x} {f : M → ℝ} {ω : SmoothForm I M ℝ 1}
    (h : IsTorqued V f ω)
    (hcurv : ∀ x (u w z : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u w z =
        inner ℝ u z • w - inner ℝ w z • u)
    (hdim : 3 ≤ Module.finrank ℝ E) (x : M) :
    mgradient I f x = V x + f x • generative ω x :=
  mgradient_eq_of_isTorseForming_of_three_le_finrank h.isTorseForming hcurv hdim x

/-- On a Riemannian manifold of dimension at least three with curvature `-1`, the conformal scalar
of any torqued vector field has nowhere-vanishing gradient. -/
theorem mgradient_ne_zero_of_isTorqued_of_three_le_finrank
    {V : Π x : M, TangentSpace I x} {f : M → ℝ} {ω : SmoothForm I M ℝ 1}
    (h : IsTorqued V f ω)
    (hcurv : ∀ x (u w z : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u w z =
        inner ℝ u z • w - inner ℝ w z • u)
    (hdim : 3 ≤ Module.finrank ℝ E) (x : M) :
    mgradient I f x ≠ 0 := by
  intro h0
  have hip : inner ℝ (mgradient I f x) (V x) = 0 := by rw [h0, inner_zero_left]
  rw [mgradient_eq_of_isTorqued_of_three_le_finrank h hcurv hdim x, inner_add_left,
    real_inner_smul_left, inner_generative, h.orth x, mul_zero, add_zero] at hip
  exact h.isTorseForming.ne_zero x (inner_self_eq_zero.mp hip)

/-- On a Riemannian manifold of dimension at least three with curvature `-1`, the conformal scalar
of any anti-torqued vector field `(V, f)` has gradient `∇f = (1 - f²) • V`. -/
theorem mgradient_eq_of_isAntiTorqued_of_three_le_finrank
    {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (h : IsAntiTorqued V f)
    (hcurv : ∀ x (u w z : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u w z =
        inner ℝ u z • w - inner ℝ w z • u)
    (hdim : 3 ≤ Module.finrank ℝ E) (x : M) :
    mgradient I f x = (1 - f x ^ 2) • V x := by
  obtain ⟨ω, hprop, hgen⟩ := h.isProperTorseForming
  rw [mgradient_eq_of_isTorseForming_of_three_le_finrank hprop.isTorseForming hcurv hdim x, hgen]
  change V x + f x • ((-f x) • V x) = (1 - f x ^ 2) • V x
  module

/-- On a Riemannian manifold of dimension at least three with curvature `-1`, if the conformal
scalar of an anti-torqued vector field avoids `1` and `-1`, its gradient is nowhere zero. -/
theorem mgradient_ne_zero_of_isAntiTorqued_of_three_le_finrank
    {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (h : IsAntiTorqued V f) (hf₁ : ∀ x, f x ≠ 1) (hf_neg₁ : ∀ x, f x ≠ -1)
    (hcurv : ∀ x (u w z : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u w z =
        inner ℝ u z • w - inner ℝ w z • u)
    (hdim : 3 ≤ Module.finrank ℝ E) (x : M) :
    mgradient I f x ≠ 0 := by
  rw [mgradient_eq_of_isAntiTorqued_of_three_le_finrank h hcurv hdim x]
  refine smul_ne_zero ?_ (h.ne_zero x)
  intro hsq
  have hfac : (f x - 1) * (f x + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact hf₁ x (sub_eq_zero.mp h1)
  · exact hf_neg₁ x (by linarith)

end ThreeLeFinrank

section BoundedNormCompleteness

open TauCeti.UpperHalfSpace

private lemma norm_fst_le_of_withLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : WithLp 2 (E × ℝ)) :
    ‖p.fst‖ ≤ ‖p‖ ∧ |p.snd| ≤ ‖p‖ := by
  have hsq : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + |p.snd| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, Real.norm_eq_abs]
    rfl
  refine ⟨?_, ?_⟩ <;> nlinarith [norm_nonneg p, norm_nonneg p.fst, abs_nonneg p.snd,
    sq_nonneg ‖p.fst‖, sq_nonneg |p.snd|]

private lemma isCompact_upperHalfSpace_box {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (p₀ : E) (M₁ : ℝ) {m₁ : ℝ} (hm₁ : 0 < m₁) (M₂ : ℝ) :
    ∃ K : Set (UpperHalfSpace E), IsCompact K ∧
      ∀ y : UpperHalfSpace E,
        (y : WithLp 2 (E × ℝ)).fst ∈ Metric.closedBall p₀ M₁ →
        height y ∈ Set.Icc m₁ M₂ → y ∈ K := by
  let P := WithLp 2 (E × ℝ)
  let B : Set (E × ℝ) := Metric.closedBall p₀ M₁ ×ˢ Set.Icc m₁ M₂
  have hB : IsCompact B := (isCompact_closedBall p₀ M₁).prod isCompact_Icc
  have hpos (q : E × ℝ) : 0 < (WithLp.toLp 2 (q.1, max q.2 (m₁ / 2))).snd :=
    lt_of_lt_of_le (half_pos hm₁) (le_max_right q.2 (m₁ / 2))
  let Φ : E × ℝ → UpperHalfSpace E := fun q ↦ mk (WithLp.toLp 2 (q.1, max q.2 (m₁ / 2))) (hpos q)
  have hΦ_cont : Continuous Φ := by
    let L := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap
    have hcoe : (UpperHalfSpace.coe : UpperHalfSpace E → P) ∘ Φ =
        L ∘ fun q : E × ℝ ↦ (q.1, max q.2 (m₁ / 2)) := by
      funext q
      simp [Φ, L]
    have hmd : ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, P) 0
        ((UpperHalfSpace.coe : UpperHalfSpace E → P) ∘ Φ) := by
      rw [hcoe]
      exact contMDiff_zero_iff.mpr
        (L.continuous.comp (continuous_fst.prodMk (continuous_snd.max continuous_const)))
    exact (contMDiff_coe_comp_iff.mp hmd).continuous
  refine ⟨Φ '' B, hB.image hΦ_cont, fun y hy1 hy2 ↦ ?_⟩
  refine ⟨((y : P).fst, height y), ⟨hy1, hy2⟩, ?_⟩
  apply ext_fst_height
  · simp [Φ]
  · simp only [Φ, height_mk, WithLp.toLp_snd, max_eq_left_iff]
    linarith [hy2.1]

/-- Every smooth vector field of uniformly bounded hyperbolic norm on `UpperHalfSpace E` is
complete. -/
theorem isCompleteVectorField_of_norm_le_upperHalfSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Π x : UpperHalfSpace E, TangentSpace 𝓘(ℝ, WithLp 2 (E × ℝ)) x}
    (hU : ContMDiff 𝓘(ℝ, WithLp 2 (E × ℝ)) (𝓘(ℝ, WithLp 2 (E × ℝ))).tangent (⊤ : ℕ∞) (T% U))
    {C : ℝ} (hnorm : ∀ x, ‖U x‖ ≤ C) :
    IsCompleteVectorField U := by
  let P := WithLp 2 (E × ℝ)
  let J := 𝓘(ℝ, P)
  have hU1 : ContMDiff J J.tangent 1 (T% U) := hU.of_le (by simp)
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]
  intro x₀
  have hC0 : 0 ≤ C := (norm_nonneg (U x₀)).trans (hnorm x₀)
  let I₀ := maximalIntegralCurveInterval U x₀
  let γ := maximalIntegralCurve U x₀
  have hγ0 : γ 0 = x₀ := maximalIntegralCurve_zero
  have h0 : (0 : ℝ) ∈ I₀ := zero_mem_maximalIntegralCurveInterval (hU1 x₀)
  have hγ_int : IsMIntegralCurveOn γ U I₀ := isMIntegralCurveOn_maximalIntegralCurve hU1
  have hγ_at {s : ℝ} (hs : s ∈ I₀) :
      HasMFDerivAt 𝓘(ℝ, ℝ) J γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (U (γ s))) :=
    (hγ_int s hs).hasMFDerivAt (isOpen_maximalIntegralCurveInterval.mem_nhds hs)
  have hcoe_top : ContMDiff J J (⊤ : ℕ∞) (UpperHalfSpace.coe : UpperHalfSpace E → P) :=
    contMDiff_coe.of_le le_top
  let fstMap : UpperHalfSpace E → E := (WithLp.fstL 2 ℝ E ℝ) ∘ UpperHalfSpace.coe
  have hfst_md (z : UpperHalfSpace E) : MDifferentiableAt J 𝓘(ℝ, E) fstMap z :=
    (((WithLp.fstL 2 ℝ E ℝ).contDiff.contMDiff.comp hcoe_top) z).mdifferentiableAt (by simp)
  have hmvf_fst (z : UpperHalfSpace E) (v : TangentSpace J z) :
      mvfderiv J fstMap z v = (tangentSpaceCastModel J z v).fst := by
    have hcoe_md : MDifferentiableAt J J (UpperHalfSpace.coe : UpperHalfSpace E → P) z :=
      (hcoe_top z).mdifferentiableAt (by simp)
    have hmvf_coe : mvfderiv J (UpperHalfSpace.coe : UpperHalfSpace E → P) z v =
        tangentSpaceCastModel J z v := by
      have h := hcoe_md.tangentSpaceCastModel_mfderiv_apply v
      have hmem : (extChartAt J z).target ∈ 𝓝 (extChartAt J z z) := by
        have hm := extChartAt_target_mem_nhdsWithin (I := J) z
        rwa [(J).range_eq_univ, nhdsWithin_univ] at hm
      have hwritten :
          writtenInExtChartAt J J z (UpperHalfSpace.coe : UpperHalfSpace E → P) =ᶠ[
            𝓝 (extChartAt J z z)] id := by
        filter_upwards [hmem] with p hp
        calc
          writtenInExtChartAt J J z (UpperHalfSpace.coe : UpperHalfSpace E → P) p
              = extChartAt J (UpperHalfSpace.coe z)
                  (UpperHalfSpace.coe ((extChartAt J z).symm p)) := rfl
          _ = (UpperHalfSpace.coe ((extChartAt J z).symm p) : P) := by simp [J]
          _ = chartAt P z ((extChartAt J z).symm p) := (chartAt_apply z _).symm
          _ = extChartAt J z ((extChartAt J z).symm p) := by simp [J, extChartAt]
          _ = p := (extChartAt J z).right_inv hp
      rw [hwritten.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply] at h
      rw [mvfderiv_apply_eq_mfderiv_apply]
      exact h
    rw [(WithLp.fstL 2 ℝ E ℝ).mvfderiv_comp_apply hcoe_md v, hmvf_coe, WithLp.fstL_apply]
  have hbox {R : ℝ} (hR : 0 ≤ R) :
      ∃ K : Set (UpperHalfSpace E), IsCompact K ∧
        ∀ t ∈ I₀, |t| ≤ R → γ t ∈ K := by
    let m₁ := height x₀ * Real.exp (-(C * R))
    let M₂ := height x₀ * Real.exp (C * R)
    let M₁ := C * M₂ * R
    have hm₁_pos : 0 < m₁ := mul_pos (height_pos x₀) (Real.exp_pos _)
    obtain ⟨K, hK, hK_mem⟩ := isCompact_upperHalfSpace_box (x₀ : P).fst M₁ hm₁_pos M₂
    refine ⟨K, hK, fun t ht htR ↦ ?_⟩
    have hseg_sub : Set.uIcc 0 t ⊆ I₀ :=
      ordConnected_maximalIntegralCurveInterval.uIcc_subset h0 ht
    have hheight_seg {s : ℝ} (hs : s ∈ Set.uIcc 0 t) : height (γ s) ∈ Set.Icc m₁ M₂ := by
      have hsI : s ∈ I₀ := hseg_sub hs
      have hs_abs : |s| ≤ R := by
        rw [Set.mem_uIcc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact abs_le.mpr ⟨by linarith [abs_le.mp htR], by linarith [abs_le.mp htR]⟩
      have hsub_s : Set.uIcc 0 s ⊆ I₀ :=
        ordConnected_maximalIntegralCurveInterval.uIcc_subset h0 hsI
      have hlog_deriv {r : ℝ} (hr : r ∈ Set.uIcc 0 s) :
          HasDerivWithinAt (fun q ↦ Real.log (height (γ q)))
            ((tangentSpaceCastModel J (γ r) (U (γ r))).snd / height (γ r))
            (Set.uIcc 0 s) r := by
        have hd_h : HasDerivAt (fun q ↦ height (γ q))
            (mvfderiv J (height (E := E)) (γ r) (U (γ r))) r :=
          hasDerivAt_comp_curve ((contMDiff_height (γ r)).mdifferentiableAt (by simp))
            (hγ_at (hsub_s hr))
        rw [mvfderiv_height_apply] at hd_h
        exact (hd_h.log (height_pos (γ r)).ne').hasDerivWithinAt
      have hlog_bound {r : ℝ} (_hr : r ∈ Set.uIcc 0 s) :
          ‖(tangentSpaceCastModel J (γ r) (U (γ r))).snd / height (γ r)‖ ≤ C := by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (height_pos (γ r))]
        have hle := (norm_fst_le_of_withLp (tangentSpaceCastModel J (γ r) (U (γ r)))).2
        have hdiv := div_le_div_of_nonneg_right hle (height_pos (γ r)).le
        rw [← TauCeti.UpperHalfSpace.norm_def] at hdiv
        exact hdiv.trans (hnorm (γ r))
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr ↦ hlog_deriv hr) (fun r hr ↦ hlog_bound hr)
        (convex_uIcc 0 s) Set.left_mem_uIcc Set.right_mem_uIcc
      rw [hγ0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmvt
      have habs : |Real.log (height (γ s)) - Real.log (height x₀)| ≤ C * R :=
        hmvt.trans (mul_le_mul_of_nonneg_left hs_abs hC0)
      have hbounds := abs_sub_le_iff.mp habs
      refine ⟨?_, ?_⟩
      · have hexp := Real.exp_le_exp.mpr (by linarith :
          Real.log (height x₀) - C * R ≤ Real.log (height (γ s)))
        rwa [sub_eq_add_neg, Real.exp_add, Real.exp_log (height_pos x₀),
          Real.exp_log (height_pos (γ s))] at hexp
      · have hexp := Real.exp_le_exp.mpr (by linarith :
          Real.log (height (γ s)) ≤ Real.log (height x₀) + C * R)
        rwa [Real.exp_add, Real.exp_log (height_pos (γ s)),
          Real.exp_log (height_pos x₀)] at hexp
    have hfst_deriv {s : ℝ} (hs : s ∈ Set.uIcc 0 t) :
        HasDerivWithinAt (fun q ↦ (γ q : P).fst)
          ((tangentSpaceCastModel J (γ s) (U (γ s))).fst) (Set.uIcc 0 t) s := by
      have hd := hasDerivAt_comp_curve (hfst_md (γ s)) (hγ_at (hseg_sub hs))
      rw [hmvf_fst] at hd
      exact hd.hasDerivWithinAt
    have hfst_bound {s : ℝ} (hs : s ∈ Set.uIcc 0 t) :
        ‖(tangentSpaceCastModel J (γ s) (U (γ s))).fst‖ ≤ C * M₂ := by
      have hle := (norm_fst_le_of_withLp (tangentSpaceCastModel J (γ s) (U (γ s)))).1
      have hnorm_U := hnorm (γ s)
      rw [TauCeti.UpperHalfSpace.norm_def, div_le_iff₀ (height_pos (γ s))] at hnorm_U
      exact hle.trans (hnorm_U.trans (mul_le_mul_of_nonneg_left (hheight_seg hs).2 hC0))
    have hmvt_fst := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ hfst_deriv hs) (fun s hs ↦ hfst_bound hs)
      (convex_uIcc 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
    rw [hγ0, Real.norm_eq_abs, sub_zero] at hmvt_fst
    have hM₂_nonneg : 0 ≤ C * M₂ := mul_nonneg hC0 (mul_pos (height_pos x₀) (Real.exp_pos _)).le
    have hball : (γ t : P).fst ∈ Metric.closedBall (x₀ : P).fst M₁ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hmvt_fst.trans (mul_le_mul_of_nonneg_left htR hM₂_nonneg)
    exact hK_mem (γ t) hball (hheight_seg Set.right_mem_uIcc)
  have hup : ¬ BddAbove I₀ := fun hbdd ↦ by
    have hlub := isLUB_csSup ⟨0, h0⟩ hbdd
    obtain ⟨a, ha, hb0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hlub
    obtain ⟨K, hK, hK_mem⟩ := hbox hb0.le
    obtain ⟨t, ht, htK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hb0)
      (eventually_notMem_nhdsLT_maximalIntegralCurve hU1 hlub hK)).exists
    exact htK (hK_mem t (hsub ⟨ha.trans ht.1, ht.2⟩)
      (abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩))
  have hlow : ¬ BddBelow I₀ := fun hbdd ↦ by
    have hglb := isGLB_csInf ⟨0, h0⟩ hbdd
    obtain ⟨b, hb, ha0, hsub⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB hglb
    obtain ⟨K, hK, hK_mem⟩ := hbox (by linarith : 0 ≤ -sInf I₀)
    obtain ⟨t, ht, htK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT ha0)
      (eventually_notMem_nhdsGT_maximalIntegralCurve hU1 hglb hK)).exists
    exact htK (hK_mem t (hsub ⟨ht.1, ht.2.trans hb⟩)
      (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  exact maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow hup hlow

private lemma eq_of_hasDerivAt_zero {z : ℝ → ℝ} (hz : ∀ t, HasDerivAt z 0 t) (t : ℝ) :
    z t = z 0 := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (C := 0) (fun s _ ↦ (hz s).hasDerivWithinAt) (fun _ _ ↦ by simp)
    convex_univ (Set.mem_univ 0) (Set.mem_univ t)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
  exact hmvt

private lemma eq_mul_exp_of_hasDerivAt_mul {y c : ℝ → ℝ} (hc : Continuous c)
    (hy : ∀ t, HasDerivAt y (c t * y t) t) (t : ℝ) :
    y t = y 0 * Real.exp (∫ s in (0 : ℝ)..t, c s) := by
  let C : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, c s
  have hC (r : ℝ) : HasDerivAt C (c r) r :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
      (hc.stronglyMeasurableAtFilter volume (𝓝 r)) hc.continuousAt
  let z : ℝ → ℝ := fun r ↦ y r * Real.exp (-C r)
  have hz (r : ℝ) : HasDerivAt z 0 r := by
    convert (hy r).mul ((hC r).neg.exp) using 1
    ring
  have hz_eq := eq_of_hasDerivAt_zero hz t
  have hC0 : C 0 = 0 := intervalIntegral.integral_same
  simp only [z, hC0, neg_zero, Real.exp_zero, mul_one] at hz_eq
  calc
    y t = (y t * Real.exp (-C t)) * Real.exp (C t) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = y 0 * Real.exp (C t) := by rw [hz_eq]

/-- Any nowhere-zero global solution `h : ℝ → ℝ` to the Riccati equation `h' = 1 - h²` is
identically `1` or identically `-1`. -/
theorem eq_one_or_eq_neg_one_of_hasDerivAt_one_sub_sq {h : ℝ → ℝ}
    (hh : ∀ t, HasDerivAt h (1 - h t ^ 2) t) (hne : ∀ t, h t ≠ 0) :
    (∀ t, h t = 1) ∨ (∀ t, h t = -1) := by
  have hh_cont : Continuous h :=
    (show Differentiable ℝ h from fun t ↦ (hh t).differentiableAt).continuous
  have hy₁ (t : ℝ) : HasDerivAt (fun r ↦ 1 - h r) ((-(1 + h t)) * (1 - h t)) t := by
    convert (hh t).const_sub 1 using 1
    ring
  have hy₂ (t : ℝ) : HasDerivAt (fun r ↦ 1 + h r) ((1 - h t) * (1 + h t)) t := by
    convert (hh t).const_add 1 using 1
    ring
  have hsol₁ := eq_mul_exp_of_hasDerivAt_mul (continuous_const.add hh_cont).neg hy₁
  have hsol₂ := eq_mul_exp_of_hasDerivAt_mul (continuous_const.sub hh_cont) hy₂
  by_cases hh1 : h 0 = 1
  · left
    intro t
    have ht := hsol₁ t
    rw [hh1, sub_self, zero_mul] at ht
    linarith
  · by_cases hhn1 : h 0 = -1
    · right
      intro t
      have ht := hsol₂ t
      rw [hhn1, add_neg_cancel, zero_mul] at ht
      linarith
    · exfalso
      have h1_ne (t : ℝ) : 1 - h t ≠ 0 := by
        rw [hsol₁ t]
        exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hh1)) (Real.exp_ne_zero _)
      let u : ℝ → ℝ := fun r ↦ (1 + h r) / (1 - h r)
      have hu0_ne : u 0 ≠ 0 :=
        div_ne_zero (by intro h0; apply hhn1; linarith) (h1_ne 0)
      have hu_deriv (t : ℝ) : HasDerivAt u (2 * u t) t := by
        have hnum : HasDerivAt (fun r ↦ 1 + h r) (1 - h t ^ 2) t := (hh t).const_add 1
        have hden : HasDerivAt (fun r ↦ 1 - h r) (-(1 - h t ^ 2)) t := (hh t).const_sub 1
        convert hnum.div hden (h1_ne t) using 1
        dsimp only [u]
        have hne_t := h1_ne t
        field_simp
        ring
      have hu_sol (t : ℝ) : u t = u 0 * Real.exp (2 * t) := by
        have hsol := eq_mul_exp_of_hasDerivAt_mul continuous_const hu_deriv t
        have hint : (∫ _ in (0 : ℝ)..t, (2 : ℝ)) = 2 * t := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
        rwa [hint] at hsol
      rcases lt_or_gt_of_ne hu0_ne with hu_neg | hu_pos
      · let t₀ := -Real.log (-u 0) / 2
        have hut₀ := hu_sol t₀
        have hexp : Real.exp (2 * t₀) = (-u 0)⁻¹ := by
          have h2 : 2 * t₀ = -Real.log (-u 0) := by ring
          rw [h2, Real.exp_neg, Real.exp_log (neg_pos.mpr hu_neg)]
        rw [hexp, inv_neg, mul_neg, mul_inv_cancel₀ hu0_ne] at hut₀
        have hdiv : 1 + h t₀ = -(1 - h t₀) := by
          have hne_t := h1_ne t₀
          simpa [u, div_eq_iff hne_t] using hut₀
        linarith
      · let t₀ := -Real.log (u 0) / 2
        have hut₀ := hu_sol t₀
        have hexp : Real.exp (2 * t₀) = (u 0)⁻¹ := by
          have h2 : 2 * t₀ = -Real.log (u 0) := by ring
          rw [h2, Real.exp_neg, Real.exp_log hu_pos]
        rw [hexp, mul_inv_cancel₀ hu0_ne] at hut₀
        have hdiv : 1 + h t₀ = 1 - h t₀ := by
          have hne_t := h1_ne t₀
          simpa [u, div_eq_iff hne_t] using hut₀
        exact hne t₀ (by linarith)

end BoundedNormCompleteness

section UpperHalfSpaceGradients

open TauCeti.UpperHalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "P" => WithLp 2 (E × ℝ)
local notation "J" => 𝓘(ℝ, P)

private lemma exists_ne_zero_orthogonal_upperHalfSpace [Nontrivial E]
    (x : UpperHalfSpace E) (v : TangentSpace J x) :
    ∃ u : TangentSpace J x, u ≠ 0 ∧ inner ℝ v u = 0 := by
  have hE_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hdim : Module.finrank ℝ (TangentSpace J x) = Module.finrank ℝ E + 1 := by
    rw [TauCeti.finrank_tangentSpace, (WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq,
      Module.finrank_prod, Module.finrank_self]
  let S : Submodule ℝ (TangentSpace J x) := ℝ ∙ v
  have hfS : Module.finrank ℝ S ≤ 1 := finrank_span_le_card ({v} : Set (TangentSpace J x))
  have horth := Submodule.finrank_add_finrank_orthogonal S
  have hpos : 0 < Module.finrank ℝ (Sᗮ) := by omega
  have : Nontrivial (Sᗮ) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨u, hu⟩, hu0⟩ := exists_ne (0 : Sᗮ)
  exact ⟨u, fun h ↦ hu0 (Subtype.ext h),
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self v) hu⟩

omit [FiniteDimensional ℝ E] in
private lemma contMDiff_norm_field {V : Π x : UpperHalfSpace E, TangentSpace J x}
    (hV : ContMDiff J (J).tangent (⊤ : ℕ∞) (T% V)) (hne : ∀ x, V x ≠ 0) :
    ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) (fun x ↦ ‖V x‖) := by
  have hsq : ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) (fun x ↦ inner ℝ (V x) (V x)) :=
    ContMDiff.inner_bundle (IB := J) (F := P) (E := fun z : UpperHalfSpace E ↦ TangentSpace J z)
      (b := id) hV hV
  have heq : (fun x ↦ ‖V x‖) = fun x ↦ Real.sqrt (inner ℝ (V x) (V x)) :=
    funext fun x ↦ norm_eq_sqrt_real_inner (V x)
  rw [heq]
  exact fun x ↦ (Real.contDiffAt_sqrt (inner_self_ne_zero.mpr (hne x))).contMDiffAt.comp x (hsq x)

private lemma exists_unit_integralCurve_upperHalfSpace
    {V : Π x : UpperHalfSpace E, TangentSpace J x}
    (hV : ContMDiff J (J).tangent (⊤ : ℕ∞) (T% V)) (hne : ∀ x, V x ≠ 0)
    (x₀ : UpperHalfSpace E) :
    ∃ γ : ℝ → UpperHalfSpace E, γ 0 = x₀ ∧
      IsMIntegralCurve γ (fun x ↦ (‖V x‖)⁻¹ • V x) := by
  let U : Π x : UpperHalfSpace E, TangentSpace J x := fun x ↦ (‖V x‖)⁻¹ • V x
  have hU_smooth : ContMDiff J (J).tangent (⊤ : ℕ∞) (T% U) :=
    ((contMDiff_norm_field hV hne).inv₀ (fun x ↦ norm_ne_zero_iff.mpr (hne x))).smul_section hV
  have hU_norm (x : UpperHalfSpace E) : ‖U x‖ ≤ 1 := by
    have hpos : 0 < ‖V x‖ := norm_pos_iff.mpr (hne x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hU_comp : IsCompleteVectorField U :=
    isCompleteVectorField_of_norm_le_upperHalfSpace hU_smooth hU_norm
  have hU1 : ContMDiff J (J).tangent 1 (T% U) := hU_smooth.of_le (by simp)
  exact ⟨fun t ↦ globalFlow U hU1 hU_comp t x₀, Flow.map_zero_apply _ x₀,
    isMIntegralCurve_globalFlow hU1 hU_comp x₀⟩

private lemma mvfderiv_norm_sq_field {V : Π x : UpperHalfSpace E, TangentSpace J x}
    (hV : ContMDiff J (J).tangent (⊤ : ℕ∞) (T% V)) (x : UpperHalfSpace E) (v : TangentSpace J x) :
    mvfderiv J (fun y ↦ ‖V y‖ ^ 2) x v =
      2 * inner ℝ (leviCivitaConnection J (UpperHalfSpace E) V x v) (V x) := by
  have heq : (fun y : UpperHalfSpace E ↦ ‖V y‖ ^ 2) = fun y ↦ inner ℝ (V y) (V y) :=
    funext fun y ↦ (real_inner_self_eq_norm_sq (V y)).symm
  have hVd : MDifferentiableAt J (J).tangent (T% V) x := (hV x).mdifferentiableAt (by simp)
  have hmet := (isLeviCivitaConnection_leviCivitaConnection (I := J)
    (M := UpperHalfSpace E)).isMetricCompatible
  have hd := hmet.mvfderiv_inner_eq (FiberBundle.extend P v) hVd hVd
  dsimp only at hd
  rw [FiberBundle.extend_apply_self, real_inner_comm _ (V x)] at hd
  rw [heq, hd]
  ring

private lemma mvfderiv_norm_field {V : Π x : UpperHalfSpace E, TangentSpace J x}
    (hV : ContMDiff J (J).tangent (⊤ : ℕ∞) (T% V)) (hne : ∀ x, V x ≠ 0)
    (x : UpperHalfSpace E) (v : TangentSpace J x) :
    mvfderiv J (fun y ↦ ‖V y‖) x v =
      inner ℝ (leviCivitaConnection J (UpperHalfSpace E) V x v) (V x) / ‖V x‖ := by
  have hnd : MDifferentiableAt J 𝓘(ℝ) (fun y ↦ ‖V y‖) x :=
    ((contMDiff_norm_field hV hne) x).mdifferentiableAt (by simp)
  have hsq_eq : (fun y : UpperHalfSpace E ↦ ‖V y‖ ^ 2) =
      (fun y ↦ ‖V y‖) * (fun y ↦ ‖V y‖) :=
    funext fun y ↦ sq ‖V y‖
  have heval := congrArg (fun L ↦ L v) (mvfderiv_mul hnd hnd)
  simp only [add_apply, smul_apply, smul_eq_mul, ← hsq_eq, mvfderiv_norm_sq_field hV x v] at heval
  rw [eq_div_iff (norm_ne_zero_iff.mpr (hne x))]
  linarith

/-- On `UpperHalfSpace E` (`[Nontrivial E]`), any torqued vector field `(V, f, ω)` whose conformal
scalar `f` is nowhere zero satisfies `f² = ‖V‖²` everywhere. -/
theorem scalar_sq_eq_norm_sq_of_isTorqued_upperHalfSpace [Nontrivial E]
    {V : Π x : UpperHalfSpace E, TangentSpace J x} {f : UpperHalfSpace E → ℝ}
    {ω : SmoothForm J (UpperHalfSpace E) ℝ 1} (h : IsTorqued V f ω) (hf : ∀ x, f x ≠ 0)
    (x₀ : UpperHalfSpace E) :
    f x₀ ^ 2 = ‖V x₀‖ ^ 2 := by
  have htf := h.isTorseForming
  have hdf_V (x : UpperHalfSpace E) : mvfderiv J f x (V x) = ‖V x‖ ^ 2 := by
    obtain ⟨u, hu_ne, hVu⟩ := exists_ne_zero_orthogonal_upperHalfSpace x (V x)
    have huV : inner ℝ u (V x) = 0 := by rw [real_inner_comm, hVu]
    have hR := (TauCeti.UpperHalfSpace.curvatureTensor_eq x u (V x) (V x)).symm.trans
      (curvatureTensor_isTorqued h x u (V x))
    rw [huV, zero_smul, sub_zero, neg_one_smul, real_inner_self_eq_norm_sq, h.orth x,
      mul_zero, add_zero] at hR
    have hip := congrArg (fun z ↦ inner ℝ z u) hR
    simp only [inner_add_left, inner_neg_left, real_inner_smul_left, hVu, mul_zero,
      add_zero] at hip
    have huu : inner ℝ u u ≠ 0 := inner_self_ne_zero.mpr hu_ne
    have hlin := mul_right_cancel₀ huu (by linarith : (-mvfderiv J f x (V x)) * inner ℝ u u =
      (-(‖V x‖ ^ 2)) * inner ℝ u u)
    linarith
  have hdnorm_V (x : UpperHalfSpace E) :
      mvfderiv J (fun y ↦ ‖V y‖) x (V x) = f x * ‖V x‖ := by
    rw [mvfderiv_norm_field htf.contMDiff_field htf.ne_zero, htf.covariantDerivative_eq,
      h.orth x, zero_smul, add_zero, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hne : ‖V x‖ ≠ 0 := norm_ne_zero_iff.mpr (htf.ne_zero x)
    field_simp
  obtain ⟨γ, hγ0, hγ_int⟩ :=
    exists_unit_integralCurve_upperHalfSpace htf.contMDiff_field htf.ne_zero x₀
  let U : Π x : UpperHalfSpace E, TangentSpace J x := fun x ↦ (‖V x‖)⁻¹ • V x
  let hc : ℝ → ℝ := fun t ↦ f (γ t) / ‖V (γ t)‖
  have hhc_deriv (t : ℝ) : HasDerivAt hc (1 - hc t ^ 2) t := by
    have hdf_t : HasDerivAt (fun s ↦ f (γ s)) (mvfderiv J f (γ t) (U (γ t))) t :=
      hasDerivAt_comp_curve ((htf.contMDiff_scalar (γ t)).mdifferentiableAt (by simp)) (hγ_int t)
    have hdn_t : HasDerivAt (fun s ↦ ‖V (γ s)‖)
        (mvfderiv J (fun y ↦ ‖V y‖) (γ t) (U (γ t))) t :=
      hasDerivAt_comp_curve
        (((contMDiff_norm_field htf.contMDiff_field htf.ne_zero) (γ t)).mdifferentiableAt
          (by simp))
        (hγ_int t)
    have hne_t : ‖V (γ t)‖ ≠ 0 := norm_ne_zero_iff.mpr (htf.ne_zero (γ t))
    have hdf_val : mvfderiv J f (γ t) (U (γ t)) = ‖V (γ t)‖ := by
      simp only [U, map_smul, hdf_V (γ t), smul_eq_mul]; field_simp
    have hdn_val : mvfderiv J (fun y ↦ ‖V y‖) (γ t) (U (γ t)) = f (γ t) := by
      simp only [U, map_smul, hdnorm_V (γ t), smul_eq_mul]; field_simp
    rw [hdf_val] at hdf_t
    rw [hdn_val] at hdn_t
    convert hdf_t.div hdn_t hne_t using 1
    simp only [hc]
    field_simp
  have hhc_ne (t : ℝ) : hc t ≠ 0 :=
    div_ne_zero (hf (γ t)) (norm_ne_zero_iff.mpr (htf.ne_zero (γ t)))
  have hne0 : ‖V x₀‖ ≠ 0 := norm_ne_zero_iff.mpr (htf.ne_zero x₀)
  rcases eq_one_or_eq_neg_one_of_hasDerivAt_one_sub_sq hhc_deriv hhc_ne with h1 | h2
  · have h0 := h1 0
    dsimp only [hc] at h0
    rw [hγ0, div_eq_iff hne0, one_mul] at h0
    rw [h0]
  · have h0 := h2 0
    dsimp only [hc] at h0
    rw [hγ0, div_eq_iff hne0, neg_one_mul] at h0
    rw [h0, neg_sq]

/-- On `UpperHalfSpace E` (`[Nontrivial E]`), any torqued vector field `(V, f, ω)` whose conformal
scalar `f` is nowhere zero satisfies `∇f = V + f • generative ω` in all dimensions at least
two. -/
theorem mgradient_eq_of_isTorqued_upperHalfSpace [Nontrivial E]
    {V : Π x : UpperHalfSpace E, TangentSpace J x} {f : UpperHalfSpace E → ℝ}
    {ω : SmoothForm J (UpperHalfSpace E) ℝ 1} (h : IsTorqued V f ω) (hf : ∀ x, f x ≠ 0)
    (x : UpperHalfSpace E) :
    mgradient J f x = V x + f x • generative ω x := by
  have htf := h.isTorseForming
  have hsq_eq : (f * f : UpperHalfSpace E → ℝ) = fun y ↦ ‖V y‖ ^ 2 := by
    funext y
    simp only [Pi.mul_apply, ← sq, scalar_sq_eq_norm_sq_of_isTorqued_upperHalfSpace h hf y]
  have hfd : MDifferentiableAt J 𝓘(ℝ) f x := (htf.contMDiff_scalar x).mdifferentiableAt (by simp)
  symm
  rw [eq_mgradient_iff]
  intro v
  have hd_lhs := congrArg (fun L ↦ L v) (mvfderiv_mul hfd hfd)
  simp only [add_apply, smul_apply, smul_eq_mul,
    hsq_eq, mvfderiv_norm_sq_field htf.contMDiff_field x v, htf.covariantDerivative_eq,
    inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    ← scalar_sq_eq_norm_sq_of_isTorqued_upperHalfSpace h hf x] at hd_lhs
  have h2f : 2 * f x ≠ 0 := mul_ne_zero two_ne_zero (hf x)
  rw [inner_add_left, real_inner_smul_left, inner_generative, real_inner_comm v (V x)]
  exact mul_left_cancel₀ h2f (by linarith)

/-- On `UpperHalfSpace E` (`[Nontrivial E]`), any torqued vector field `(V, f, ω)` with
nowhere-zero conformal scalar `f` has nowhere-vanishing gradient `∇f`. -/
theorem mgradient_ne_zero_of_isTorqued_upperHalfSpace [Nontrivial E]
    {V : Π x : UpperHalfSpace E, TangentSpace J x} {f : UpperHalfSpace E → ℝ}
    {ω : SmoothForm J (UpperHalfSpace E) ℝ 1} (h : IsTorqued V f ω) (hf : ∀ x, f x ≠ 0)
    (x : UpperHalfSpace E) :
    mgradient J f x ≠ 0 := by
  intro h0
  have hip : inner ℝ (mgradient J f x) (V x) = 0 := by rw [h0, inner_zero_left]
  rw [mgradient_eq_of_isTorqued_upperHalfSpace h hf x, inner_add_left, real_inner_smul_left,
    inner_generative, h.orth x, mul_zero, add_zero] at hip
  exact h.isTorseForming.ne_zero x (inner_self_eq_zero.mp hip)

/-- On `UpperHalfSpace E` (`[Nontrivial E]`), the generating 1-form `ω` of any torqued vector
field `(V, f, ω)` with nowhere-zero conformal scalar `f` is closed (`dω = 0`) in all dimensions
at least two. -/
theorem mextDeriv_eq_zero_of_isTorqued_upperHalfSpace [Nontrivial E]
    {V : Π x : UpperHalfSpace E, TangentSpace J x} {f : UpperHalfSpace E → ℝ}
    {ω : SmoothForm J (UpperHalfSpace E) ℝ 1} (h : IsTorqued V f ω) (hf : ∀ x, f x ≠ 0)
    (x : UpperHalfSpace E) :
    mextDeriv ω.1 x = 0 := by
  refine mextDeriv_eq_zero_of_mgradient_eq h.isTorseForming (fun u w ↦ ?_)
    (mgradient_eq_of_isTorqued_upperHalfSpace h hf x)
  rw [TauCeti.UpperHalfSpace.curvatureTensor_eq]
  module

private lemma mvfderiv_antiTorqued_along_and_orth [Nontrivial E]
    {V : Π x : UpperHalfSpace E, TangentSpace J x} {f : UpperHalfSpace E → ℝ}
    (h : IsAntiTorqued V f) (x : UpperHalfSpace E) :
    mvfderiv J f x (V x) = (1 - f x ^ 2) * ‖V x‖ ^ 2 ∧
      ∀ u : TangentSpace J x, inner ℝ (V x) u = 0 →
        (1 - ‖V x‖ ^ 2) * mvfderiv J f x u = 0 := by
  have horth_eq {u : TangentSpace J x} (hVu : inner ℝ (V x) u = 0) :
      (‖V x‖ ^ 2 - mvfderiv J f x (V x) - f x ^ 2 * ‖V x‖ ^ 2) • u +
        ((1 - ‖V x‖ ^ 2) * mvfderiv J f x u) • V x = 0 := by
    have huV : inner ℝ u (V x) = 0 := by rw [real_inner_comm, hVu]
    have hR := (TauCeti.UpperHalfSpace.curvatureTensor_eq x u (V x) (V x)).symm.trans
      (curvatureTensor_isAntiTorqued h x u (V x))
    rw [huV, hVu, zero_smul, sub_zero, neg_one_smul, real_inner_self_eq_norm_sq,
      mul_zero, add_zero] at hR
    convert sub_eq_zero.mpr hR.symm using 1
    module
  refine ⟨?_, fun u hVu ↦ ?_⟩
  · obtain ⟨u, hu_ne, hVu⟩ := exists_ne_zero_orthogonal_upperHalfSpace x (V x)
    have hip := congrArg (fun z ↦ inner ℝ z u) (horth_eq hVu)
    simp only [inner_add_left, real_inner_smul_left, hVu, mul_zero, add_zero,
      inner_zero_left] at hip
    have huu : inner ℝ u u ≠ 0 := inner_self_ne_zero.mpr hu_ne
    have h0 := (mul_eq_zero.mp hip).resolve_right huu
    linarith
  · have hip := congrArg (fun z ↦ inner ℝ z (V x)) (horth_eq hVu)
    have huV : inner ℝ u (V x) = 0 := by rw [real_inner_comm, hVu]
    simp only [inner_add_left, real_inner_smul_left, huV, mul_zero, zero_add,
      inner_zero_left] at hip
    have hVV : inner ℝ (V x) (V x) ≠ 0 := inner_self_ne_zero.mpr (h.ne_zero x)
    exact (mul_eq_zero.mp hip).resolve_right hVV

/-- On `UpperHalfSpace E` (`[Nontrivial E]`), any anti-torqued vector field `(V, f)` whose
conformal scalar avoids `1` and `-1` satisfies `‖V x‖ ≠ 1` at every point. -/
theorem norm_ne_one_of_isAntiTorqued_upperHalfSpace [Nontrivial E]
    {V : Π x : UpperHalfSpace E, TangentSpace J x} {f : UpperHalfSpace E → ℝ}
    (h : IsAntiTorqued V f) (hf₁ : ∀ x, f x ≠ 1) (hf_neg₁ : ∀ x, f x ≠ -1)
    (x₀ : UpperHalfSpace E) :
    ‖V x₀‖ ≠ 1 := by
  intro hx₀
  obtain ⟨γ, hγ0, hγ_int⟩ :=
    exists_unit_integralCurve_upperHalfSpace h.contMDiff_field h.ne_zero x₀
  let U : Π x : UpperHalfSpace E, TangentSpace J x := fun x ↦ (‖V x‖)⁻¹ • V x
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hγ_int t).mdifferentiableAt.continuousAt
  let y : ℝ → ℝ := fun t ↦ ‖V (γ t)‖ ^ 2 - 1
  let c : ℝ → ℝ := fun t ↦ -2 * f (γ t) * ‖V (γ t)‖
  have hc_cont : Continuous c :=
    (continuous_const.mul (h.contMDiff_scalar.continuous.comp hγ_cont)).mul
      ((contMDiff_norm_field h.contMDiff_field h.ne_zero).continuous.comp hγ_cont)
  have hy_deriv (t : ℝ) : HasDerivAt y (c t * y t) t := by
    have hsq_md : MDifferentiableAt J 𝓘(ℝ) (fun z : UpperHalfSpace E ↦ ‖V z‖ ^ 2) (γ t) :=
      (((contMDiff_norm_field h.contMDiff_field h.ne_zero).pow 2) (γ t)).mdifferentiableAt
        (by simp)
    have hd := (hasDerivAt_comp_curve hsq_md (hγ_int t)).sub (hasDerivAt_const t (1 : ℝ))
    have hval : mvfderiv J (fun z ↦ ‖V z‖ ^ 2) (γ t) (U (γ t)) - 0 = c t * y t := by
      dsimp only [U, c, y]
      rw [mvfderiv_norm_sq_field h.contMDiff_field, h.covariantDerivative_eq]
      simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left,
        real_inner_self_eq_norm_sq]
      have hne_t : ‖V (γ t)‖ ≠ 0 := norm_ne_zero_iff.mpr (h.ne_zero (γ t))
      field_simp
      ring
    rwa [hval] at hd
  have hy_zero (t : ℝ) : ‖V (γ t)‖ = 1 := by
    have hsol := eq_mul_exp_of_hasDerivAt_mul hc_cont hy_deriv t
    have hy0 : y 0 = 0 := by
      dsimp only [y]
      rw [hγ0, hx₀]
      norm_num
    rw [hy0, zero_mul] at hsol
    have hsq1 : ‖V (γ t)‖ ^ 2 = 1 := by simp only [y] at hsol; linarith
    nlinarith [norm_nonneg (V (γ t))]
  have hf_deriv (t : ℝ) : HasDerivAt (fun s ↦ f (γ s)) (1 - f (γ t) ^ 2) t := by
    have hd := hasDerivAt_comp_curve
      ((h.contMDiff_scalar (γ t)).mdifferentiableAt (by simp)) (hγ_int t)
    have hval : mvfderiv J f (γ t) (U (γ t)) = 1 - f (γ t) ^ 2 := by
      simp only [U, map_smul, smul_eq_mul, (mvfderiv_antiTorqued_along_and_orth h (γ t)).1,
        hy_zero t, inv_one, one_pow, mul_one, one_mul]
    rwa [hval] at hd
  rcases eq_one_or_eq_neg_one_of_hasDerivAt_one_sub_sq hf_deriv (fun t ↦ h.scalar_ne_zero (γ t))
    with h1 | h2
  · exact hf₁ x₀ (by simpa [hγ0] using h1 0)
  · exact hf_neg₁ x₀ (by simpa [hγ0] using h2 0)

/-- On `UpperHalfSpace E` (`[Nontrivial E]`), any anti-torqued vector field `(V, f)` whose
conformal scalar avoids `1` and `-1` satisfies `∇f = (1 - f²) • V` in all dimensions at least
two. -/
theorem mgradient_eq_of_isAntiTorqued_upperHalfSpace [Nontrivial E]
    {V : Π x : UpperHalfSpace E, TangentSpace J x} {f : UpperHalfSpace E → ℝ}
    (h : IsAntiTorqued V f) (hf₁ : ∀ x, f x ≠ 1) (hf_neg₁ : ∀ x, f x ≠ -1)
    (x : UpperHalfSpace E) :
    mgradient J f x = (1 - f x ^ 2) • V x := by
  obtain ⟨halong, horth⟩ := mvfderiv_antiTorqued_along_and_orth h x
  have hnorm_ne1 : ‖V x‖ ≠ 1 := norm_ne_one_of_isAntiTorqued_upperHalfSpace h hf₁ hf_neg₁ x
  have h1_sub_sq_ne : 1 - ‖V x‖ ^ 2 ≠ 0 := by
    intro h0
    have hsq1 : ‖V x‖ ^ 2 = 1 := by linarith
    exact hnorm_ne1 (by nlinarith [norm_nonneg (V x)])
  have hnorm_ne0 : ‖V x‖ ≠ 0 := norm_ne_zero_iff.mpr (h.ne_zero x)
  symm
  rw [eq_mgradient_iff]
  intro w
  let a : ℝ := inner ℝ (V x) w / ‖V x‖ ^ 2
  let u : TangentSpace J x := w - a • V x
  have hVu : inner ℝ (V x) u = 0 := by
    simp only [u, a, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hdf_u : mvfderiv J f x u = 0 := (mul_eq_zero.mp (horth u hVu)).resolve_left h1_sub_sq_ne
  have hw_decomp : w = a • V x + u := by simp [u]
  rw [hw_decomp, map_add, map_smul, smul_eq_mul, halong, hdf_u, add_zero,
    ← hw_decomp, real_inner_smul_left]
  simp only [a]
  field_simp

/-- On `UpperHalfSpace E` (`[Nontrivial E]`), any anti-torqued vector field `(V, f)` whose
conformal scalar avoids `1` and `-1` has nowhere-vanishing gradient `∇f`. -/
theorem mgradient_ne_zero_of_isAntiTorqued_upperHalfSpace [Nontrivial E]
    {V : Π x : UpperHalfSpace E, TangentSpace J x} {f : UpperHalfSpace E → ℝ}
    (h : IsAntiTorqued V f) (hf₁ : ∀ x, f x ≠ 1) (hf_neg₁ : ∀ x, f x ≠ -1)
    (x : UpperHalfSpace E) :
    mgradient J f x ≠ 0 := by
  rw [mgradient_eq_of_isAntiTorqued_upperHalfSpace h hf₁ hf_neg₁ x]
  refine smul_ne_zero ?_ (h.ne_zero x)
  intro hsq
  have hfac : (f x - 1) * (f x + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact hf₁ x (sub_eq_zero.mp h1)
  · exact hf_neg₁ x (by linarith)

end UpperHalfSpaceGradients

end Papers.arxiv_2504_13514

end
