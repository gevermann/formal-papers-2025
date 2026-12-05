module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bruno, Sebastiano Segreto,
   "Generalized Uncertainty Principle theory with a single constraint", arXiv:2511.20440,
   https://arxiv.org/abs/2511.20440, DOI: https://doi.org/10.1142/S021988782650115X. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle
public import Papers.arxiv_2511_20440.SymplecticQuotient3D
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Cosmological 2D Yang–Mills and BF Theory and GUP Symplectic Reduction

Appendix B (`\label{App:B}`, `main.tex` lines 562–735) of Bruno & Segreto (`arXiv:2511.20440`),
under standard Lean axioms.

## Formalization Notes

1. With the paper's explicit $\mathfrak{so}(3)$ matrices $T_1, T_2, T_3$ (`main.tex` L586–600),
   $\mathrm{tr}(T_i T_j) = -2\delta_{ij}$ and $[T_i, T_j] = -\epsilon_{ijk} T_k$. Thus eqs.
   `(B.4)`–`(B.5)` require $-\frac{1}{2}\mathrm{tr}(B F_{01}) = \sum_i B^i F^i_{01}$, and in
   `(B.14)`–`(B.15)` with $\star F = -F_{01}^i T_i$,
   $-\frac{1}{4}\mathrm{tr}(F_{01}(\star F)) = -\frac{1}{2}\sum_i (F^i_{01})^2$ whereas
   $\frac{1}{2}\sum_i (F^i_{01})^2 = -\frac{1}{2}(-\frac{1}{2}\mathrm{tr}(F_{01}(\star F)))$.
2. In homogeneous Hamiltonians `(B.12)` (`L673`) and `(B.21)` (`L729`), the Legendre transform
   $p_i \dot{q}^i + \lambda^i \Pi_i - L$ gives $-\Lambda^i \epsilon_{ijk} q^j p_k$ rather than
   printed $+\Lambda^i \epsilon_{ijk} q^j p^k$; both enforce $\epsilon_{ijk} q^j p_k = 0$.
-/

public section

open MeasureTheory Set
open TauCeti (SmoothForm SmoothBundleForm SmoothTwoForm mpullback)
open TauCeti.Manifold (mfderiv_subtype_val tangentSpaceOpenEquiv tangentSpaceOpenEquiv_apply
  tangentSpaceProdEquiv_apply)
open NormedSpace (fromTangentSpace fromTangentSpace_apply)
open ContinuousLinearEquiv (coe_coe)
open scoped ContDiff Interval Manifold Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2511_20440

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
attribute [local instance] instSO3ChartedSpace instSO3LieGroup instSO3CompactSpace
  instSO3MulActionVec3 instSO3ContMDiffSMulVec3 instSO3ContMDiffSMulPhaseProd
  instSO3MulActionConfigSpace3D instSO3ContMDiffSMulConfigSpace3D instSO3MulActionPhaseSpace3D
  instSO3ContMDiffSMulPhaseSpace3D instSO3ProperSMulPhaseSpace3D Matrix.linftyOpTopologicalSpace
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "S¹" => AddCircle (2 * Real.pi)
local notation "I₁" => 𝓘(ℝ)
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₆" => 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ))
local notation "IM" => ModelWithCorners.prod 𝓘(ℝ) 𝓘(ℝ)
local notation "V₃" => Fin 3 → ℝ
local notation "P₃" => (Fin 3 → ℝ) × (Fin 3 → ℝ)

private noncomputable def projQ3 (k : Fin 3) : P₃ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k).comp (.fst ℝ V₃ V₃)
private noncomputable def projP3 (k : Fin 3) : P₃ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k).comp (.snd ℝ V₃ V₃)
@[simp] private lemma projQ3_apply (k : Fin 3) (v : P₃) : projQ3 k v = v.1 k := rfl
@[simp] private lemma projP3_apply (k : Fin 3) (v : P₃) : projP3 k v = v.2 k := rfl

/-! ### 1. Spacetime $M = \mathbb{R} \times S^1$, Lorentzian metric, and $U(1)$ symmetry -/

/-- Two-dimensional cylindrical spacetime $M = \mathbb{R} \times S^1$ (`main.tex` L566). -/
abbrev spacetime2D : Type := ℝ × AddCircle (2 * Real.pi)
/-- Flat Lorentzian metric $ds^2_M = -dt^2 + d\theta^2$ on `spacetime2D` (`main.tex` L568). -/
noncomputable def lorentzianMetric2D (x : spacetime2D) :
    LinearMap.BilinForm ℝ (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x) :=
  LinearMap.mk₂ ℝ (fun v w ↦ -((v.1 : ℝ) * (w.1 : ℝ)) + (v.2 : ℝ) * (w.2 : ℝ))
    (fun v₁ v₂ w ↦ by change -(((v₁.1 : ℝ) + v₂.1) * w.1) + ((v₁.2 : ℝ) + v₂.2) * w.2 = _; ring)
    (fun c v w ↦ by change -((c * (v.1 : ℝ)) * w.1) + (c * (v.2 : ℝ)) * w.2 = _; ring)
    (fun v w₁ w₂ ↦ by
      change -((v.1 : ℝ) * ((w₁.1 : ℝ) + w₂.1)) + (v.2 : ℝ) * ((w₁.2 : ℝ) + w₂.2) = _; ring)
    (fun c v w ↦ by change -((v.1 : ℝ) * (c * w.1)) + (v.2 : ℝ) * (c * w.2) = _; ring)
@[simp] lemma lorentzianMetric2D_apply (x : spacetime2D)
    (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x) :
    lorentzianMetric2D x v w = -((v.1 : ℝ) * (w.1 : ℝ)) + (v.2 : ℝ) * (w.2 : ℝ) := by rfl
/-- Symmetry of the Lorentzian metric `lorentzianMetric2D`. -/
theorem lorentzianMetric2D_symm (x : spacetime2D)
    (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x) :
    lorentzianMetric2D x v w = lorentzianMetric2D x w v := by simp [lorentzianMetric2D_apply]; ring
/-- Nondegeneracy and signature $(-1, +1)$ of `lorentzianMetric2D`. -/
theorem lorentzianMetric2D_nondegenerate (x : spacetime2D) :
    (lorentzianMetric2D x).Nondegenerate := by
  refine ⟨fun v hv ↦ Prod.ext ?_ ?_, fun w hw ↦ Prod.ext ?_ ?_⟩
  · have h1 : -((v.1 : ℝ) * 1) + (v.2 : ℝ) * 0 = 0 := hv ((1, 0) : TangentSpace IM x)
    change (v.1 : ℝ) = 0; linarith
  · have h2 : -((v.1 : ℝ) * 0) + (v.2 : ℝ) * 1 = 0 := hv ((0, 1) : TangentSpace IM x)
    change (v.2 : ℝ) = 0; linarith
  · have h1 : -(1 * (w.1 : ℝ)) + 0 * (w.2 : ℝ) = 0 := hw ((1, 0) : TangentSpace IM x)
    change (w.1 : ℝ) = 0; linarith
  · have h2 : -(0 * (w.1 : ℝ)) + 1 * (w.2 : ℝ) = 0 := hw ((0, 1) : TangentSpace IM x)
    change (w.2 : ℝ) = 0; linarith
/-- Verification that $(dt, d\theta)$ has Lorentzian signature $(-1, +1)$. -/
theorem lorentzianMetric2D_signature (x : spacetime2D) :
    let dt : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x := ((1 : ℝ), (0 : ℝ))
    let dθ : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x := ((0 : ℝ), (1 : ℝ))
    lorentzianMetric2D x dt dt = -1 ∧ lorentzianMetric2D x dθ dθ = 1 := by
  intro dt dθ; rw [lorentzianMetric2D_apply, lorentzianMetric2D_apply]; dsimp [dt, dθ]; norm_num
/-- Spatial $U(1)$ translation `(t, θ) ↦ (t, θ + φ)` on `spacetime2D` (`main.tex` L572). -/
noncomputable def u1Shift2D (φ : AddCircle (2 * Real.pi)) (x : spacetime2D) : spacetime2D :=
  (x.1, x.2 + φ)
@[simp] lemma u1Shift2D_apply (φ : AddCircle (2 * Real.pi)) (x : spacetime2D) :
    u1Shift2D φ x = (x.1, x.2 + φ) := by rfl
/-- Additive $U(1)$ action on `spacetime2D` (`main.tex` L572). -/
@[instance_reducible] noncomputable def u1AddActionSpacetime2D :
    AddAction (AddCircle (2 * Real.pi)) spacetime2D where
  vadd := u1Shift2D; zero_vadd x := Prod.ext rfl (add_zero x.2)
  add_vadd φ ψ x := Prod.ext rfl (by change x.2 + (φ + ψ) = x.2 + ψ + φ; abel)
attribute [local instance] u1AddActionSpacetime2D
/-- Smoothness of the spatial $U(1)$ translation action on `spacetime2D`. -/
theorem u1ContMDiffVAddSpacetime2D :
    ContMDiffVAdd 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (AddCircle (2 * Real.pi)) spacetime2D :=
  ⟨(contMDiff_snd.fst).prodMk ((contMDiff_snd.snd).add contMDiff_fst)⟩
/-- Smoothness of spatial translation `u1Shift2D φ` for fixed $\varphi \in S^1$. -/
theorem u1Shift2D_contMDiff (φ : AddCircle (2 * Real.pi)) :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (u1Shift2D φ) :=
  contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)
/-- Transitivity of `u1Shift2D` on each fixed-time spatial slice $\{t\} \times S^1$. -/
theorem u1Shift2D_transitive_slice (t : ℝ) (θ₁ θ₂ : AddCircle (2 * Real.pi)) :
    ∃ φ : AddCircle (2 * Real.pi), u1Shift2D φ (t, θ₁) = (t, θ₂) :=
  ⟨θ₂ - θ₁, Prod.ext rfl (add_sub_cancel θ₁ θ₂)⟩
/-- Time coordinate $1$-form $dt$ on `spacetime2D`. -/
noncomputable def spacetimeTimeForm2D : SmoothForm (𝓘(ℝ).prod 𝓘(ℝ)) spacetime2D ℝ 1 :=
  SmoothForm.mpullback Prod.fst contMDiff_fst SmoothForm.realLineCoordForm
@[simp] lemma spacetimeTimeForm2D_apply (x : spacetime2D)
    (v : Fin 1 → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x) : spacetimeTimeForm2D.1 x v = (v 0).1 := by
  rw [spacetimeTimeForm2D, SmoothForm.mpullback_fst_apply, SmoothForm.realLineCoordForm_apply,
    tangentSpaceProdEquiv_apply]
/-- Spatial angle $1$-form $d\theta$ on `spacetime2D`. -/
noncomputable def spacetimeAngleForm2D : SmoothForm (𝓘(ℝ).prod 𝓘(ℝ)) spacetime2D ℝ 1 :=
  SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm (2 * Real.pi))
@[simp] lemma spacetimeAngleForm2D_apply (x : spacetime2D)
    (v : Fin 1 → TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x) : spacetimeAngleForm2D.1 x v = (v 0).2 := by
  rw [spacetimeAngleForm2D, SmoothForm.mpullback_snd_apply, AddCircle.timeForm_apply,
    tangentSpaceProdEquiv_apply]
private lemma hasMFDerivAt_addRight (φ θ : S¹) :
    HasMFDerivAt I₁ I₁ (· + φ) θ (ContinuousLinearMap.id ℝ (TangentSpace I₁ θ)) := by
  have ha : HasMFDerivAt I₁ I₁ (fun x : S¹ ↦ x + φ) θ (mfderiv I₁ I₁ (fun x : S¹ ↦ x + φ) θ) :=
    ((contMDiff_id (I := I₁) (n := ∞)).add contMDiff_const).mdifferentiableAt (by simp)
      |>.hasMFDerivAt
  rwa [AddCircle.mfderiv_add_right] at ha
/-- Differential of spatial translation `u1Shift2D φ` is the identity in global coordinates. -/
theorem mfderiv_u1Shift2D (φ : AddCircle (2 * Real.pi)) (x : spacetime2D)
    (v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x) :
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) (u1Shift2D φ) x v = v := by
  have h1 := (hasMFDerivAt_fst (I := I₁) (I' := I₁) (x := x)).prodMk
    ((hasMFDerivAt_addRight φ x.2).comp x (hasMFDerivAt_snd (I := I₁) (I' := I₁) (x := x)))
  rw [show u1Shift2D φ = fun y : spacetime2D ↦ (y.1, ((· + φ) ∘ Prod.snd) y) from rfl,
    h1.mfderiv]; exact Prod.ext rfl rfl
/-- Spatial translations `u1Shift2D φ` are isometries of `lorentzianMetric2D`. -/
theorem u1Shift2D_isometry (φ : AddCircle (2 * Real.pi)) (x : spacetime2D)
    (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x) : lorentzianMetric2D (u1Shift2D φ x)
      (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) (u1Shift2D φ) x v)
      (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ).prod 𝓘(ℝ)) (u1Shift2D φ) x w) =
      lorentzianMetric2D x v w := by rw [mfderiv_u1Shift2D, mfderiv_u1Shift2D]; rfl
/-- Invariance of the spatial $1$-form $d\theta$ under `u1Shift2D φ` (`main.tex` L572). -/
theorem u1Shift2D_mpullback_spacetimeAngleForm2D (φ : AddCircle (2 * Real.pi)) :
    SmoothForm.mpullback (u1Shift2D φ) (u1Shift2D_contMDiff φ) spacetimeAngleForm2D =
      spacetimeAngleForm2D := by
  ext x v; simp only [SmoothForm.coe_mpullback, TauCeti.mpullback_apply, mfderiv_u1Shift2D]
  exact (spacetimeAngleForm2D_apply (u1Shift2D φ x) v).trans (spacetimeAngleForm2D_apply x v).symm
/-- Shift invariance of `AddCircle.timeForm (2 * Real.pi)` on $S^1$. -/
theorem addCircle_timeForm_shift_invariant (φ : AddCircle (2 * Real.pi)) :
    mpullback 𝓘(ℝ) 𝓘(ℝ) (· + φ) (AddCircle.timeForm (2 * Real.pi)).1 =
      (AddCircle.timeForm (2 * Real.pi)).1 := AddCircle.mpullback_add_right_timeForm _ φ
/-- Dual spatial tangent vector field $\partial_\theta$ generating $\mathfrak{u}(1)$. -/
def spatialGeneratorVec (x : spacetime2D) : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) x := ((0 : ℝ), (1 : ℝ))
@[simp] lemma spatialGeneratorVec_apply (x : spacetime2D) :
    spatialGeneratorVec x = ((0 : ℝ), (1 : ℝ)) := by rfl
/-- Pairing of $\partial_\theta$ with $dt$ and $d\theta$: $dt(\partial_\theta) = 0$ and
$d\theta(\partial_\theta) = 1$. -/
theorem spatialGeneratorVec_pairing (x : spacetime2D) :
    spacetimeTimeForm2D.1 x ![spatialGeneratorVec x] = 0 ∧
      spacetimeAngleForm2D.1 x ![spatialGeneratorVec x] = 1 := by simp
/-- Orbit derivative of `u1Shift2D` at $0$ equals `spatialGeneratorVec`. -/
theorem mfderiv_u1Orbit_zero (x : spacetime2D) :
    mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) (fun φ : AddCircle (2 * Real.pi) ↦ u1Shift2D φ x) 0
      ((1 : ℝ) : TangentSpace 𝓘(ℝ) (0 : AddCircle (2 * Real.pi))) = spatialGeneratorVec x := by
  rw [show (fun φ : S¹ ↦ u1Shift2D φ x) = fun φ ↦ (x.1, x.2 + φ) from rfl,
    ((hasMFDerivAt_const x.1 0).prodMk ((hasMFDerivAt_addRight x.2 0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ add_comm _ _))).mfderiv]; rfl

/-! ### 2. Maurer–Cartan form and Wang classification on $S^1$ -/

/-- Maurer–Cartan $1$-form $\vartheta_{MC} = d\theta$ on $U(1) = \mathrm{AddCircle}(2\pi)$. -/
noncomputable def maurerCartanU1 : SmoothForm 𝓘(ℝ) (AddCircle (2 * Real.pi)) ℝ 1 :=
  AddCircle.timeForm (2 * Real.pi)
@[simp] lemma maurerCartanU1_apply (θ : AddCircle (2 * Real.pi)) (v : Fin 1 → TangentSpace 𝓘(ℝ) θ) :
    maurerCartanU1.1 θ v = v 0 := AddCircle.timeForm_apply (2 * Real.pi) θ v
/-- Left-translation pullback characterization of `maurerCartanU1`. -/
theorem maurerCartanU1_eq_leftTranslation_pullback (θ : AddCircle (2 * Real.pi))
    (v : TangentSpace 𝓘(ℝ) θ) : maurerCartanU1.1 θ ![v] =
      mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun y : AddCircle (2 * Real.pi) ↦ y + (-θ)) θ v := by
  simp [AddCircle.mfderiv_add_right]; rfl
/-- Submodule underlying the Lie algebra $\mathfrak{so}(3)$. -/
abbrev SO3LieAlgebra : Type := (LieAlgebra.Orthogonal.so (Fin 3) ℝ).toSubmodule
/-- **Wang's classification theorem on $S^1$** (`main.tex` L574–577). -/
theorem wangClassification_circle_so3
    (A : SmoothForm 𝓘(ℝ) (AddCircle (2 * Real.pi)) SO3LieAlgebra 1) :
    (∀ φ : AddCircle (2 * Real.pi), mpullback 𝓘(ℝ) 𝓘(ℝ) (· + φ) A.1 = A.1) ↔
      ∃! φ : ℝ →ₗ[ℝ] SO3LieAlgebra, ∀ (x : AddCircle (2 * Real.pi))
        (v : Fin 1 → TangentSpace 𝓘(ℝ) x), A.1 x v = φ (maurerCartanU1.1 x v) := by
  refine ⟨fun hinv ↦ ⟨(SmoothForm.degreeOneEquiv A (0 : S¹)).toLinearMap, fun x v ↦ ?_,
      fun ψ hψ ↦ LinearMap.ext fun t ↦ ?_⟩, fun ⟨φ, hφ, _⟩ ψ ↦ ?_⟩
  · let v₀ : Fin 1 → TangentSpace I₁ (0 : S¹) := fun _ ↦ (v 0 : ℝ)
    have hpx : mpullback I₁ I₁ (· + x) A.1 (0 : S¹) v₀ = A.1 (0 : S¹) v₀ := by rw [hinv x]
    rw [TauCeti.mpullback_apply, AddCircle.mfderiv_add_right] at hpx
    have hv : A.1 x (fun _ ↦ v 0) = A.1 x v :=
      congrArg (A.1 x) (funext fun i ↦ by fin_cases i; rfl)
    have he : ∀ (y : S¹) (_ : y = x), A.1 y (fun _ ↦ ((v 0 : ℝ) : TangentSpace I₁ y)) =
        A.1 x (fun _ ↦ v 0) := by rintro y rfl; rfl
    rw [maurerCartanU1_apply, ← hv, ← he (0 + x) (zero_add x)]
    exact hpx.trans (SmoothForm.degreeOneEquiv_apply_apply A (0 : S¹) _).symm
  · let v₀ : Fin 1 → TangentSpace I₁ (0 : S¹) := fun _ ↦ t
    have ht := hψ (0 : S¹) v₀; rw [maurerCartanU1_apply] at ht
    exact ht.symm.trans (SmoothForm.degreeOneEquiv_apply_apply A (0 : S¹) _).symm
  · funext x; apply ContinuousAlternatingMap.ext; intro v
    simp only [TauCeti.mpullback_apply, AddCircle.mfderiv_add_right]
    let v' : Fin 1 → TangentSpace I₁ (x + ψ) := fun i ↦ (v i : ℝ)
    have h1 := hφ (x + ψ) v'; have h2 := hφ x v
    rw [maurerCartanU1_apply] at h1
    rw [maurerCartanU1_apply] at h2
    exact h1.trans h2.symm
/-- Homogeneous $SO(3)$ gauge potential $\phi \circ \vartheta_{MC}$ (`main.tex` (B.1)). -/
noncomputable def wangConnectionFromLinearMap (φ : ℝ →ₗ[ℝ] SO3LieAlgebra) :
    SmoothForm 𝓘(ℝ) (AddCircle (2 * Real.pi)) SO3LieAlgebra 1 :=
  SmoothForm.mapCoeff φ.toContinuousLinearMap maurerCartanU1
@[simp] lemma wangConnectionFromLinearMap_apply (φ : ℝ →ₗ[ℝ] SO3LieAlgebra)
    (x : AddCircle (2 * Real.pi)) (v : Fin 1 → TangentSpace 𝓘(ℝ) x) :
    (wangConnectionFromLinearMap φ).1 x v = φ (maurerCartanU1.1 x v) := by
  rw [wangConnectionFromLinearMap, SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply]; rfl
/-- Shift invariance of `wangConnectionFromLinearMap φ` on $S^1$. -/
theorem wangConnectionFromLinearMap_invariant (φ : ℝ →ₗ[ℝ] SO3LieAlgebra)
    (ψ : AddCircle (2 * Real.pi)) : mpullback 𝓘(ℝ) 𝓘(ℝ) (· + ψ)
      (wangConnectionFromLinearMap φ).1 = (wangConnectionFromLinearMap φ).1 := by
  funext x; apply ContinuousAlternatingMap.ext; intro v
  simp [TauCeti.mpullback_apply, AddCircle.mfderiv_add_right]; rfl
/-- Adjoint action $X \mapsto g X g^\top$ of $SO(3)$ on `SO3LieAlgebra`. -/
def so3AdjointAction (g : SO3) (X : SO3LieAlgebra) : SO3LieAlgebra :=
  ⟨g.1 * X.1 * g.1ᵀ, (LieAlgebra.Orthogonal.mem_so (Fin 3) ℝ _).mpr <| by
    have hX : X.1ᵀ = -X.1 := (LieAlgebra.Orthogonal.mem_so (Fin 3) ℝ _).1 X.2
    simp [Matrix.transpose_mul, hX, Matrix.mul_assoc]⟩
@[simp] lemma coe_so3AdjointAction (g : SO3) (X : SO3LieAlgebra) :
    (so3AdjointAction g X : Matrix (Fin 3) (Fin 3) ℝ) = g.1 * X.1 * g.1ᵀ := by rfl
/-- Continuous linear map of the $SO(3)$ adjoint action on `SO3LieAlgebra`. -/
noncomputable def so3AdjointCLM (g : SO3) : SO3LieAlgebra →L[ℝ] SO3LieAlgebra :=
  LinearMap.toContinuousLinearMap
    { toFun := so3AdjointAction g
      map_add' := fun _ _ ↦ Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
@[simp] lemma so3AdjointCLM_apply (g : SO3) (X : SO3LieAlgebra) :
    so3AdjointCLM g X = so3AdjointAction g X := by rfl
/-- Global $SO(3)$ gauge covariance of `wangConnectionFromLinearMap`. -/
theorem wangConnection_so3_gauge_covariance (g : SO3) (φ : ℝ →ₗ[ℝ] SO3LieAlgebra) :
    SmoothForm.mapCoeff (so3AdjointCLM g) (wangConnectionFromLinearMap φ) =
      wangConnectionFromLinearMap ((so3AdjointCLM g).toLinearMap.comp φ) := by
  ext x v; simp [SmoothForm.coe_mapCoeff, TauCeti.RoughForm.mapCoeff_apply]; rfl

/-! ### 3. Explicit $\mathfrak{so}(3)$ basis $\{T_1, T_2, T_3\}$ and coordinate expansion -/

/-- Explicit $\mathfrak{so}(3)$ generators $T_1, T_2, T_3$ (`(T_i)_{jk} = \epsilon_{ijk}`). -/
noncomputable def so3BasisT (i : Fin 3) : LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  so3VecEquivSo (Pi.single i 1)
/-- Sign relation `so3BasisT i = -TauCeti.soThreeEquiv ℝ (Pi.single i 1)`. -/
theorem so3BasisT_eq_neg_soThreeEquiv (i : Fin 3) :
    so3BasisT i = -TauCeti.soThreeEquiv ℝ (Pi.single i 1) :=
  Subtype.ext (by simp [so3BasisT, TauCeti.coe_soThreeEquiv])
/-- Compatibility between `so3BasisT i` and `so3Gen i`. -/
theorem so3BasisT_eq_so3Gen (i : Fin 3) :
    so3BasisT i = so3GroupLieAlgebraEquivSo (so3Gen i) := by simp [so3BasisT]
/-- Matrix entry formula `(T_i)_{jk} = \epsilon_{ijk}`. -/
theorem so3BasisT_entry (i j k : Fin 3) : (so3BasisT i : Matrix (Fin 3) (Fin 3) ℝ) j k =
    leviCivita3 i j k := by simp [so3BasisT, so3VecEquivSo_entry, Pi.single_apply]
/-- Explicit $3 \times 3$ matrices $T_1, T_2, T_3$ (`main.tex` L586–600). -/
theorem so3BasisT_matrices :
    (so3BasisT 0 : Matrix (Fin 3) (Fin 3) ℝ) = !![0, 0, 0; 0, 0, 1; 0, -1, 0] ∧
      (so3BasisT 1 : Matrix (Fin 3) (Fin 3) ℝ) = !![0, 0, -1; 0, 0, 0; 1, 0, 0] ∧
      (so3BasisT 2 : Matrix (Fin 3) (Fin 3) ℝ) = !![0, 1, 0; -1, 0, 0; 0, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [so3BasisT_entry, leviCivita3_def]
/-- Linear independence of the basis $\{T_0, T_1, T_2\}$ of $\mathfrak{so}(3)$. -/
theorem so3BasisT_linearIndependent : LinearIndependent ℝ so3BasisT := by
  have hpi : LinearIndependent ℝ (fun i : Fin 3 ↦ (Pi.single i 1 : V₃)) := by
    convert (Pi.basisFun ℝ (Fin 3)).linearIndependent using 1; ext i j; simp [Pi.basisFun_apply]
  exact hpi.map' so3VecEquivSo.toLinearMap (LinearMap.ker_eq_bot.mpr so3VecEquivSo.injective)
/-- Spanning property of `{so3BasisT 0, so3BasisT 1, so3BasisT 2}` in $\mathfrak{so}(3)$. -/
theorem so3BasisT_span : Submodule.span ℝ (Set.range so3BasisT) = ⊤ := by
  rw [eq_top_iff]; intro A _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp <| show so3VecEquivSo.symm A ∈
      Submodule.span ℝ (Set.range (Pi.basisFun ℝ (Fin 3))) from
    (Pi.basisFun ℝ (Fin 3)).span_eq.symm ▸ trivial
  exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
    ⟨c, by simpa [so3BasisT, Pi.basisFun_apply, map_sum, map_smul] using congrArg so3VecEquivSo hc⟩
/-- Basis $\{T_1, T_2, T_3\}$ of $\mathfrak{so}(3)$. -/
noncomputable def so3Basis : Module.Basis (Fin 3) ℝ (LieAlgebra.Orthogonal.so (Fin 3) ℝ) :=
  Module.Basis.mk so3BasisT_linearIndependent so3BasisT_span.ge
@[simp] lemma so3Basis_apply (i : Fin 3) : so3Basis i = so3BasisT i := by
  rw [so3Basis, Module.Basis.coe_mk]
/-- Lie bracket $[T_i, T_j] = -\sum_k \epsilon_{ijk} T_k$ and trace pairings. -/
theorem so3BasisT_bracket (i j : Fin 3) :
    ⁅so3BasisT i, so3BasisT j⁆ = -∑ k : Fin 3, leviCivita3 i j k • so3BasisT k := by
  simp only [so3BasisT, so3VecEquivSo_bracket, ← map_smul, ← map_sum, ← map_neg]; congr 1; ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [crossProduct, leviCivita3_def]
/-- Trace pairing $\mathrm{tr}(T_i T_j) = -2\delta_{ij}$. -/
theorem trace_so3BasisT_mul (i j : Fin 3) : Matrix.trace ((so3BasisT i : Matrix (Fin 3)
    (Fin 3) ℝ) * (so3BasisT j : Matrix (Fin 3) (Fin 3) ℝ)) = if i = j then -2 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace, Matrix.diag, Matrix.mul_apply,
    so3BasisT_entry, leviCivita3_def, Fin.sum_univ_three] <;> norm_num
/-- Normalized trace pairing $-\frac{1}{2}\mathrm{tr}(T_i T_j) = \delta_{ij}$. -/
theorem normTrace_so3BasisT_mul (i j : Fin 3) : -(1 / 2 : ℝ) * Matrix.trace
    ((so3BasisT i : Matrix (Fin 3) (Fin 3) ℝ) * (so3BasisT j : Matrix (Fin 3) (Fin 3) ℝ)) =
      if i = j then 1 else 0 := by rw [trace_so3BasisT_mul]; split_ifs <;> norm_num
/-- Coordinate expansion $\sum_{i=1}^3 q_i T_i \in \mathfrak{so}(3)$ (`main.tex` (B.3)). -/
noncomputable def so3FromVec (q : Fin 3 → ℝ) : LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  ∑ i : Fin 3, q i • so3BasisT i
/-- Identification `so3FromVec q = so3VecEquivSo q`. -/
theorem so3FromVec_eq_so3VecEquivSo (q : Fin 3 → ℝ) : so3FromVec q = so3VecEquivSo q := by
  rw [so3FromVec]; simp only [so3BasisT, ← map_smul, ← map_sum]; congr 1
  ext j; fin_cases j <;> simp [Fin.sum_univ_three]
/-- Explicit antisymmetric $3 \times 3$ matrix of `so3FromVec q` (`main.tex` eq. `(B.3)`). -/
theorem coe_so3FromVec (q : Fin 3 → ℝ) : (so3FromVec q : Matrix (Fin 3) (Fin 3) ℝ) =
    !![0, q 2, -q 1; -q 2, 0, q 0; q 1, -q 0, 0] := by
  rw [so3FromVec_eq_so3VecEquivSo]; ext j k; fin_cases j <;> fin_cases k <;>
    simp [so3VecEquivSo_entry, leviCivita3_def]
/-- Adjoint action equivariance $\mathrm{Ad}_g(\sum q_i T_i) = \sum (g q)_i T_i$. -/
theorem so3FromVec_adjoint (g : SO3) (q : Fin 3 → ℝ) :
    so3AdjointAction g ⟨(so3FromVec q : Matrix (Fin 3) (Fin 3) ℝ), (so3FromVec q).2⟩ =
      ⟨(so3FromVec (g.1 *ᵥ q) : Matrix (Fin 3) (Fin 3) ℝ), (so3FromVec (g.1 *ᵥ q)).2⟩ := by
  apply Subtype.ext; rw [so3FromVec_eq_so3VecEquivSo, so3FromVec_eq_so3VecEquivSo,
    coe_so3AdjointAction]; refine Matrix.ext_of_mulVec_single fun j ↦ ?_
  simp only [coe_so3VecEquivSo, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec]
  rw [← so3_crossProduct_mulVec g, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 g.2.1, Matrix.one_mulVec]

/-! ### 4. 2D periodic BF and Yang–Mills field theory on $\mathbb{R} \times S^1$ -/

private lemma hasDerivAt_half_sq_sum_update (f g : V₃) (i : Fin 3) :
    HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * ∑ j : Fin 3, (Function.update f i v j + g j) ^ 2)
      (f i + g i) (f i) := by
  let r := (1 / 2 : ℝ) * ∑ l : Fin 3, if l = i then 0 else (f l + g l) ^ 2
  rw [show (fun v : ℝ ↦ (1 / 2 : ℝ) * ∑ j : Fin 3, (Function.update f i v j + g j) ^ 2) = fun v ↦
      (1 / 2 : ℝ) * (v + g i) ^ 2 + r from funext fun v ↦ by
    fin_cases i <;> simp [r, Fin.sum_univ_three, Function.update] <;> ring]
  exact (((((hasDerivAt_id (f i)).add_const (g i)).pow 2).const_mul (1 / 2 : ℝ)).add_const r
    ).congr_deriv (by simp)
/-- Field-strength components $F_{01}^i = \dot{A}_1^i - A_0'^i + \epsilon_{ijk} A_0^j A_1^k$. -/
def curvature2D (A₀ A₁ A₁_dot dA₀_dθ : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  A₁_dot i - dA₀_dθ i + ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * A₀ j * A₁ k
/-- Unfolding lemma for `curvature2D`. -/
lemma curvature2D_def (A₀ A₁ A₁_dot dA₀_dθ : Fin 3 → ℝ) (i : Fin 3) : curvature2D A₀ A₁ A₁_dot
    dA₀_dθ i = A₁_dot i - dA₀_dθ i + ∑ j, ∑ k, leviCivita3 i j k * A₀ j * A₁ k := by rfl
/-- Field curvature $F_{01}^i(t, \theta)$ of time-dependent periodic potentials `(A₀, A₁)`. -/
noncomputable def fieldCurvature2D (A₀ A₁ : ℝ → AddCircle (2 * Real.pi) → Fin 3 → ℝ)
    (t : ℝ) (θ : AddCircle (2 * Real.pi)) (i : Fin 3) : ℝ :=
  curvature2D (A₀ t θ) (A₁ t θ) (fun j ↦ deriv (fun s ↦ A₁ s θ j) t)
    (fun j ↦ mvfderiv 𝓘(ℝ) (fun φ ↦ A₀ t φ j) θ (1 : ℝ)) i
/-- Unfolding lemma for `fieldCurvature2D`. -/
lemma fieldCurvature2D_def (A₀ A₁ : ℝ → AddCircle (2 * Real.pi) → Fin 3 → ℝ) (t : ℝ)
    (θ : AddCircle (2 * Real.pi)) (i : Fin 3) : fieldCurvature2D A₀ A₁ t θ i = curvature2D
      (A₀ t θ) (A₁ t θ) (fun j ↦ deriv (fun s ↦ A₁ s θ j) t)
      (fun j ↦ mvfderiv 𝓘(ℝ) (fun φ ↦ A₀ t φ j) θ (1 : ℝ)) i := by rfl
/-- Lie-algebra expression of curvature: $\sum_i F_{01}^i T_i = \dot{A}_1 - A_0' - [A_0, A_1]$.
-/
theorem so3FromVec_curvature2D (A₀ A₁ A₁_dot dA₀_dθ : Fin 3 → ℝ) : so3FromVec (curvature2D A₀ A₁
    A₁_dot dA₀_dθ) = so3FromVec A₁_dot - so3FromVec dA₀_dθ - ⁅so3FromVec A₀, so3FromVec A₁⁆ := by
  apply Subtype.ext; ext j k; fin_cases j <;> fin_cases k <;> simp [so3FromVec_eq_so3VecEquivSo,
    so3VecEquivSo_bracket, coe_so3VecEquivSo, TauCeti.crossProductMatrix_apply, curvature2D,
    Fin.sum_univ_three, leviCivita3_def, crossProduct] <;> ring
/-- 2D BF Lagrangian density $\mathcal{L}_{\mathrm{BF}} = \sum_i B_i F_{01}^i$ (`(B.5)`). -/
def bfLagrangianDensity (B A₀ A₁ A₁_dot dA₀_dθ : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, B i * curvature2D A₀ A₁ A₁_dot dA₀_dθ i
/-- Unfolding lemma for `bfLagrangianDensity`. -/
lemma bfLagrangianDensity_def (B A₀ A₁ A₁_dot dA₀_dθ : Fin 3 → ℝ) : bfLagrangianDensity B A₀ A₁
    A₁_dot dA₀_dθ = ∑ i : Fin 3, B i * curvature2D A₀ A₁ A₁_dot dA₀_dθ i := by rfl
/-- Trace normalization comparison for the BF pairing (`main.tex` eqs. `(B.4)`–`(B.5)`). -/
theorem trace_so3FromVec_bf_eq (B F₀₁ : Fin 3 → ℝ) :
    Matrix.trace ((so3FromVec B : Matrix (Fin 3) (Fin 3) ℝ) *
        (so3FromVec F₀₁ : Matrix (Fin 3) (Fin 3) ℝ)) = -2 * ∑ i : Fin 3, B i * F₀₁ i ∧
      -(1 / 2 : ℝ) * Matrix.trace ((so3FromVec B : Matrix (Fin 3) (Fin 3) ℝ) *
        (so3FromVec F₀₁ : Matrix (Fin 3) (Fin 3) ℝ)) = ∑ i : Fin 3, B i * F₀₁ i := by
  have htr : Matrix.trace ((so3FromVec B : Matrix (Fin 3) (Fin 3) ℝ) *
      (so3FromVec F₀₁ : Matrix (Fin 3) (Fin 3) ℝ)) = -2 * ∑ i : Fin 3, B i * F₀₁ i := by
    simp [coe_so3FromVec, Matrix.trace, Fin.sum_univ_three]; ring
  exact ⟨htr, by rw [htr]; ring⟩
/-- Vanishing conjugate momentum $\Pi_i = \partial \mathcal{L}_{\mathrm{BF}} / \partial \dot{A}_0^i
= 0$ (`main.tex` eq. `(B.6)`). -/
theorem bfLagrangianDensity_hasDerivAt_A₀_dot (B A₀ A₁ A₁_dot dA₀_dθ : Fin 3 → ℝ) (x : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ bfLagrangianDensity B A₀ A₁ A₁_dot dA₀_dθ) 0 x := hasDerivAt_const x _
/-- Conjugate momentum $B_i = \partial \mathcal{L}_{\mathrm{BF}} / \partial \dot{A}_1^i$
(`main.tex` eq. `(B.6)`). -/
theorem bfLagrangianDensity_hasDerivAt_A₁_dot (B A₀ A₁ A₁_dot dA₀_dθ : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun v : ℝ ↦ bfLagrangianDensity B A₀ A₁ (Function.update A₁_dot i v) dA₀_dθ)
      (B i) (A₁_dot i) := by
  let c := bfLagrangianDensity B A₀ A₁ A₁_dot dA₀_dθ - B i * A₁_dot i
  rw [show (fun v : ℝ ↦ bfLagrangianDensity B A₀ A₁ (Function.update A₁_dot i v) dA₀_dθ) =
      fun v ↦ B i * v + c from funext fun v ↦ by fin_cases i <;>
        simp [bfLagrangianDensity, curvature2D, c, Fin.sum_univ_three, Function.update] <;> ring]
  simpa using ((hasDerivAt_id (A₁_dot i)).const_mul (B i)).add_const c
/-- Periodic spatial integral of `bfLagrangianDensity` over $S^1 = \mathrm{AddCircle}(2\pi)$. -/
noncomputable def bfLagrangian2D (B A₀ A₁ A₁_dot : AddCircle (2 * Real.pi) → Fin 3 → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), bfLagrangianDensity (B ↑θ) (A₀ ↑θ) (A₁ ↑θ) (A₁_dot ↑θ)
    (fun j ↦ mvfderiv 𝓘(ℝ) (fun φ ↦ A₀ φ j) ↑θ (1 : ℝ))
/-- Unfolding lemma for `bfLagrangian2D`. -/
lemma bfLagrangian2D_def (B A₀ A₁ A₁_dot : AddCircle (2 * Real.pi) → Fin 3 → ℝ) :
    bfLagrangian2D B A₀ A₁ A₁_dot = ∫ θ in (0 : ℝ)..(2 * Real.pi), bfLagrangianDensity (B ↑θ)
      (A₀ ↑θ) (A₁ ↑θ) (A₁_dot ↑θ) (fun j ↦ mvfderiv 𝓘(ℝ) (fun φ ↦ A₀ φ j) ↑θ (1 : ℝ)) := by rfl
/-- Spatial Gauss constraint $G^i(B, A_1) = \partial_\theta B^i + \epsilon_{ijk} A_1^j B^k$. -/
noncomputable def gaussConstraint2D (B A₁ : AddCircle (2 * Real.pi) → Fin 3 → ℝ)
    (θ : AddCircle (2 * Real.pi)) (i : Fin 3) : ℝ :=
  mvfderiv 𝓘(ℝ) (fun φ ↦ B φ i) θ (1 : ℝ) +
    ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * A₁ θ j * B θ k
/-- Unfolding lemma for `gaussConstraint2D`. -/
lemma gaussConstraint2D_def (B A₁ : AddCircle (2 * Real.pi) → Fin 3 → ℝ)
    (θ : AddCircle (2 * Real.pi)) (i : Fin 3) : gaussConstraint2D B A₁ θ i = mvfderiv 𝓘(ℝ)
      (fun φ ↦ B φ i) θ (1 : ℝ) + ∑ j, ∑ k, leviCivita3 i j k * A₁ θ j * B θ k := by rfl
/-- 2D periodic BF Hamiltonian (`main.tex` eq. `(B.7)`). -/
noncomputable def bfHamiltonian2D (lam Pi B A₀ A₁ : AddCircle (2 * Real.pi) → Fin 3 → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (∑ i : Fin 3, lam ↑θ i * Pi ↑θ i) - ∑ i : Fin 3, A₀ ↑θ i * gaussConstraint2D B A₁ ↑θ i
/-- Unfolding lemma for `bfHamiltonian2D`. -/
lemma bfHamiltonian2D_def (lam Pi B A₀ A₁ : AddCircle (2 * Real.pi) → Fin 3 → ℝ) :
    bfHamiltonian2D lam Pi B A₀ A₁ = ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∑ i : Fin 3, lam ↑θ i * Pi ↑θ i) - ∑ i, A₀ ↑θ i * gaussConstraint2D B A₁ ↑θ i := by rfl
private lemma continuous_sum3 {f : Fin 3 → ℝ → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun θ ↦ ∑ i : Fin 3, f i θ) := by
  simp_rw [Fin.sum_univ_three]; exact ((hf 0).add (hf 1)).add (hf 2)
private lemma integrable_sum3 {f : Fin 3 → ℝ → ℝ} (hf : ∀ i, Continuous (f i)) :
    IntervalIntegrable (fun θ ↦ ∑ i : Fin 3, f i θ) volume 0 (2 * Real.pi) :=
  (continuous_sum3 hf).intervalIntegrable 0 (2 * Real.pi)
private lemma integrable_mul_sum3 {A B : ℝ → V₃} (hA : ∀ i, Continuous (fun θ ↦ A θ i))
    (hB : ∀ i, Continuous (fun θ ↦ B θ i)) :
    IntervalIntegrable (fun θ ↦ ∑ i : Fin 3, A θ i * B θ i) volume 0 (2 * Real.pi) :=
  integrable_sum3 fun i ↦ (hA i).mul (hB i)
private lemma cont_addCircle_coe {f : S¹ → V₃} (hf : ∀ i, ContMDiff I₁ I₁ 1 (fun θ ↦ f θ i))
    (i : Fin 3) : Continuous (fun θ : ℝ ↦ f ↑θ i) :=
  (hf i).continuous.comp (AddCircle.contMDiff_coe (2 * Real.pi) 1).continuous
private lemma continuous_cross3 {A B : ℝ → V₃} (hA : ∀ i, Continuous (fun θ ↦ A θ i))
    (hB : ∀ i, Continuous (fun θ ↦ B θ i)) (i : Fin 3) :
    Continuous (fun θ ↦ ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * A θ j * B θ k) :=
  continuous_sum3 fun j ↦ continuous_sum3 fun k ↦ (continuous_const.mul (hA j)).mul (hB k)
private lemma hasDerivAt_addCircle {f : S¹ → ℝ} (hf : ContMDiff I₁ I₁ 1 f) (θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ f ↑x) (mvfderiv I₁ f ↑θ (1 : ℝ)) θ := by
  have hc : ContDiff ℝ 1 (fun x : ℝ ↦ f ↑x) :=
    contMDiff_iff_contDiff.mp (hf.comp (AddCircle.contMDiff_coe (2 * Real.pi) 1))
  have hd := (hc.differentiable (by simp) θ).hasDerivAt
  have hm : mvfderiv I₁ (fun x : ℝ ↦ f ↑x) θ (1 : ℝ) = mvfderiv I₁ f ↑θ (1 : ℝ) := by
    change mfderiv I₁ I₁ (f ∘ ((↑) : ℝ → S¹)) θ (1 : ℝ) = mfderiv I₁ I₁ f ↑θ (1 : ℝ)
    rw [mfderiv_comp θ (hf.mdifferentiableAt (by simp))
      ((AddCircle.contMDiff_coe (2 * Real.pi) 1).mdifferentiableAt (by simp)),
      AddCircle.mfderiv_coe]; rfl
  have hm2 : mvfderiv I₁ (fun x : ℝ ↦ f ↑x) θ (1 : ℝ) = deriv (fun x : ℝ ↦ f ↑x) θ :=
    (TauCeti.mvfderiv_eq_fderiv_apply (fun x : ℝ ↦ f ↑x) θ ((1 : ℝ) : TangentSpace I₁ θ)).trans
      (by rw [hd.hasFDerivAt.fderiv]; simp)
  exact (hm.symm.trans hm2) ▸ hd
private lemma continuous_mvfderiv_addCircle {f : S¹ → ℝ} (hf : ContMDiff I₁ I₁ 1 f) :
    Continuous (fun θ : ℝ ↦ mvfderiv I₁ f ↑θ (1 : ℝ)) := by
  simp_rw [fun θ ↦ (hasDerivAt_addCircle hf θ).deriv.symm]
  exact (contMDiff_iff_contDiff.mp
    (hf.comp (AddCircle.contMDiff_coe (2 * Real.pi) 1))).continuous_deriv (by simp)
private lemma continuous_gaussConstraint2D {E A₁ : S¹ → V₃}
    (hE : ∀ i, ContMDiff I₁ I₁ 1 (fun θ ↦ E θ i)) (hA₁ : ∀ i, Continuous (fun θ : ℝ ↦ A₁ ↑θ i))
    (i : Fin 3) : Continuous (fun θ : ℝ ↦ gaussConstraint2D E A₁ ↑θ i) :=
  (continuous_mvfderiv_addCircle (hE i)).add (continuous_cross3 hA₁ (cont_addCircle_coe hE) i)
private lemma integral_add_curlRem_eq_sub_gauss {c : ℝ → ℝ}
    (hc : IntervalIntegrable c volume 0 (2 * Real.pi)) {E A₀ A₁ : S¹ → V₃}
    (hE : ∀ i, ContMDiff I₁ I₁ 1 (fun θ ↦ E θ i)) (hA₀ : ∀ i, ContMDiff I₁ I₁ 1 (fun θ ↦ A₀ θ i))
    (hA₁ : ∀ i, Continuous (fun θ : ℝ ↦ A₁ ↑θ i)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), c θ + ∑ i : Fin 3, E ↑θ i * (mvfderiv I₁
      (fun φ ↦ A₀ φ i) ↑θ (1 : ℝ) - ∑ j : Fin 3, ∑ k : Fin 3,
      leviCivita3 i j k * A₀ ↑θ j * A₁ ↑θ k)) = ∫ θ in (0 : ℝ)..(2 * Real.pi),
      c θ - ∑ i : Fin 3, A₀ ↑θ i * gaussConstraint2D E A₁ ↑θ i := by
  have hEc := cont_addCircle_coe hE; have hA₀c := cont_addCircle_coe hA₀
  let F : ℝ → ℝ := fun θ ↦ c θ + ∑ i : Fin 3, E ↑θ i * (mvfderiv I₁ (fun φ ↦ A₀ φ i) ↑θ (1 : ℝ) -
    ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * A₀ ↑θ j * A₁ ↑θ k)
  let G : ℝ → ℝ := fun θ ↦ c θ - ∑ i : Fin 3, A₀ ↑θ i * gaussConstraint2D E A₁ ↑θ i
  let D : ℝ → ℝ := fun θ ↦ ∑ i : Fin 3, (mvfderiv I₁ (fun φ ↦ E φ i) ↑θ (1 : ℝ) * A₀ ↑θ i +
    E ↑θ i * mvfderiv I₁ (fun φ ↦ A₀ φ i) ↑θ (1 : ℝ))
  have hiF : IntervalIntegrable F volume 0 (2 * Real.pi) := hc.add <| integrable_mul_sum3 hEc
    fun i ↦ (continuous_mvfderiv_addCircle (hA₀ i)).sub (continuous_cross3 hA₀c hA₁ i)
  have hiG : IntervalIntegrable G volume 0 (2 * Real.pi) :=
    hc.sub <| integrable_mul_sum3 hA₀c (continuous_gaussConstraint2D hE hA₁)
  have hder (θ : ℝ) : HasDerivAt (fun x : ℝ ↦ ∑ i : Fin 3, E ↑x i * A₀ ↑x i) (D θ) θ := by
    have ht (i) := (hasDerivAt_addCircle (hE i) θ).fun_mul (hasDerivAt_addCircle (hA₀ i) θ)
    simpa [D, Fin.sum_univ_three] using ((ht 0).fun_add (ht 1)).fun_add (ht 2)
  have h0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), F θ - G θ) = 0 := by
    simp_rw [show ∀ θ, F θ - G θ = D θ from fun θ ↦ by
      dsimp [F, G, D, gaussConstraint2D]; simp [Fin.sum_univ_three, leviCivita3_def]; ring]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hder θ) (integrable_sum3 fun i ↦
      ((continuous_mvfderiv_addCircle (hE i)).mul (hA₀c i)).add
        ((hEc i).mul (continuous_mvfderiv_addCircle (hA₀ i))))]
    have hb : ((0 : ℝ) : S¹) = ↑(2 * Real.pi) := by simp [AddCircle.coe_period]
    simp [hb]
  exact sub_eq_zero.mp <| (intervalIntegral.integral_sub hiF hiG).symm.trans h0
private lemma addCircle_linear_variation {c : ℝ → ℝ}
    (hc : IntervalIntegrable c volume 0 (2 * Real.pi)) {A₀ δA₀ G : S¹ → V₃}
    (hA₀ : ∀ i, Continuous (fun θ : ℝ ↦ A₀ ↑θ i)) (hδ : ∀ i, Continuous (fun θ : ℝ ↦ δA₀ ↑θ i))
    (hG : ∀ i, Continuous (fun θ : ℝ ↦ G ↑θ i)) :
    HasDerivAt (fun s : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        c θ - ∑ i : Fin 3, (A₀ ↑θ i + s * δA₀ ↑θ i) * G ↑θ i)
      (-∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ i : Fin 3, δA₀ ↑θ i * G ↑θ i) 0 := by
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ c θ - ∑ i : Fin 3, A₀ ↑θ i * G ↑θ i) volume 0
      (2 * Real.pi) := hc.sub (integrable_mul_sum3 hA₀ hG)
  have hi2 : IntervalIntegrable (fun θ : ℝ ↦ ∑ i : Fin 3, δA₀ ↑θ i * G ↑θ i) volume 0
      (2 * Real.pi) := integrable_mul_sum3 hδ hG
  rw [show (fun s : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        c θ - ∑ i : Fin 3, (A₀ ↑θ i + s * δA₀ ↑θ i) * G ↑θ i) =
      fun s ↦ (∫ θ in (0 : ℝ)..(2 * Real.pi), c θ - ∑ i : Fin 3, A₀ ↑θ i * G ↑θ i) -
        s * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ i : Fin 3, δA₀ ↑θ i * G ↑θ i from funext fun s ↦ by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi1 (hi2.const_mul s)]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; ring]
  simpa using (hasDerivAt_const (0 : ℝ) _).fun_sub ((hasDerivAt_id (0 : ℝ)).mul_const _)
/-- Legendre transform identity for the 2D periodic BF theory (`main.tex` eq. `(B.7)`). -/
theorem bfHamiltonian2D_eq_legendre {lam Pi B A₀ A₁ A₁_dot : AddCircle (2 * Real.pi) → Fin 3 → ℝ}
    (hB : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (fun θ ↦ B θ i))
    (hA₀ : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (fun θ ↦ A₀ θ i))
    (hA₁ : ∀ i, Continuous (fun θ : ℝ ↦ A₁ ↑θ i)) (hA₁_dot : ∀ i, Continuous (fun θ : ℝ ↦
      A₁_dot ↑θ i)) (hlam : ∀ i, Continuous (fun θ : ℝ ↦ lam ↑θ i))
    (hPi : ∀ i, Continuous (fun θ : ℝ ↦ Pi ↑θ i)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (∑ i : Fin 3, B ↑θ i * A₁_dot ↑θ i +
      ∑ i : Fin 3, lam ↑θ i * Pi ↑θ i)) - bfLagrangian2D B A₀ A₁ A₁_dot =
      bfHamiltonian2D lam Pi B A₀ A₁ := by
  have hi_lam := integrable_mul_sum3 hlam hPi
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ ∑ i : Fin 3, B ↑θ i * A₁_dot ↑θ i +
      ∑ i : Fin 3, lam ↑θ i * Pi ↑θ i) volume 0 (2 * Real.pi) :=
    (integrable_mul_sum3 (cont_addCircle_coe hB) hA₁_dot).add hi_lam
  have hi2 : IntervalIntegrable (fun θ : ℝ ↦ ∑ i : Fin 3, B ↑θ i * (A₁_dot ↑θ i - mvfderiv I₁
      (fun φ ↦ A₀ φ i) ↑θ (1 : ℝ) + ∑ j : Fin 3, ∑ k : Fin 3,
      leviCivita3 i j k * A₀ ↑θ j * A₁ ↑θ k)) volume 0 (2 * Real.pi) :=
    integrable_sum3 fun i ↦ (cont_addCircle_coe hB i).mul (((hA₁_dot i).sub
      (continuous_mvfderiv_addCircle (hA₀ i))).add
      (continuous_cross3 (cont_addCircle_coe hA₀) hA₁ i))
  refine Eq.trans ?_ (integral_add_curlRem_eq_sub_gauss hi_lam hB hA₀ hA₁)
  rw [bfLagrangian2D_def]; simp_rw [bfLagrangianDensity_def, curvature2D_def]
  rw [← intervalIntegral.integral_sub hi1 hi2]
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
/-- Variational derivative of `bfHamiltonian2D` with respect to $A_0$ yields `-gaussConstraint2D`.
-/
theorem bfHamiltonian2D_gauss_variation {lam Pi B A₀ δA₀ A₁ : AddCircle (2 * Real.pi) → Fin 3 → ℝ}
    (hB : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (fun θ ↦ B θ i))
    (hlam : ∀ i, Continuous (fun θ : ℝ ↦ lam ↑θ i)) (hPi : ∀ i, Continuous (fun θ : ℝ ↦ Pi ↑θ i))
    (hA₀ : ∀ i, Continuous (fun θ : ℝ ↦ A₀ ↑θ i)) (hδ : ∀ i, Continuous (fun θ : ℝ ↦ δA₀ ↑θ i))
    (hA₁ : ∀ i, Continuous (fun θ : ℝ ↦ A₁ ↑θ i)) :
    HasDerivAt (fun s : ℝ ↦ bfHamiltonian2D lam Pi B (fun φ j ↦ A₀ φ j + s * δA₀ φ j) A₁)
      (-∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ i : Fin 3, δA₀ ↑θ i * gaussConstraint2D B A₁ ↑θ i) 0 :=
  addCircle_linear_variation (integrable_mul_sum3 hlam hPi) hA₀ hδ
    (continuous_gaussConstraint2D hB hA₁)
/-- 2D Yang–Mills Lagrangian density $\mathcal{L}_{\mathrm{YM}} = \frac{1}{2}\sum_i (F_{01}^i)^2$
(`(B.15)`). -/
noncomputable def ymLagrangianDensity (A₀ A₁ A₁_dot dA₀_dθ : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 3, curvature2D A₀ A₁ A₁_dot dA₀_dθ i ^ 2
/-- Unfolding lemma for `ymLagrangianDensity`. -/
lemma ymLagrangianDensity_def (A₀ A₁ A₁_dot dA₀_dθ : Fin 3 → ℝ) : ymLagrangianDensity A₀ A₁ A₁_dot
    dA₀_dθ = (1 / 2 : ℝ) * ∑ i : Fin 3, curvature2D A₀ A₁ A₁_dot dA₀_dθ i ^ 2 := by rfl
/-- Hodge dual $\star F = -F_{01}$ on $\mathfrak{so}(3)$ (`main.tex` L689). -/
def hodgeStar2D_curvature (F₀₁ : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    LieAlgebra.Orthogonal.so (Fin 3) ℝ := -F₀₁
@[simp] lemma hodgeStar2D_curvature_apply (F₀₁ : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    hodgeStar2D_curvature F₀₁ = -F₀₁ := by rfl
/-- Trace normalization comparison for the 2D Yang–Mills action (`main.tex` (B.14)–(B.15)). -/
theorem ym_action_trace_comparison (F₀₁ : Fin 3 → ℝ) :
    (-(1 / 4 : ℝ) * Matrix.trace ((so3FromVec F₀₁ : Matrix (Fin 3) (Fin 3) ℝ) *
        (hodgeStar2D_curvature (so3FromVec F₀₁) : Matrix (Fin 3) (Fin 3) ℝ)) =
      -(1 / 2 : ℝ) * ∑ i : Fin 3, F₀₁ i ^ 2) ∧
    (-(1 / 2 : ℝ) * (-(1 / 2 : ℝ) * Matrix.trace ((so3FromVec F₀₁ : Matrix (Fin 3) (Fin 3) ℝ) *
        (hodgeStar2D_curvature (so3FromVec F₀₁) : Matrix (Fin 3) (Fin 3) ℝ))) =
      (1 / 2 : ℝ) * ∑ i : Fin 3, F₀₁ i ^ 2) := by
  have h := (trace_so3FromVec_bf_eq F₀₁ F₀₁).1
  have htr : Matrix.trace ((so3FromVec F₀₁ : Matrix (Fin 3) (Fin 3) ℝ) *
      (hodgeStar2D_curvature (so3FromVec F₀₁) : Matrix (Fin 3) (Fin 3) ℝ)) =
      2 * ∑ i : Fin 3, F₀₁ i ^ 2 := by
    simp [hodgeStar2D_curvature, Fin.sum_univ_three] at h ⊢; linarith
  rw [htr]; constructor <;> ring
/-- Vanishing conjugate momentum $\Pi_i = \partial \mathcal{L}_{\mathrm{YM}} / \partial \dot{A}_0^i
= 0$ (`main.tex` eq. `(B.16)`). -/
theorem ymLagrangianDensity_hasDerivAt_A₀_dot (A₀ A₁ A₁_dot dA₀_dθ : Fin 3 → ℝ) (x : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ ymLagrangianDensity A₀ A₁ A₁_dot dA₀_dθ) 0 x := hasDerivAt_const x _
/-- Conjugate momentum $E^i = \partial \mathcal{L}_{\mathrm{YM}} / \partial \dot{A}_1^i = F_{01}^i$
(`main.tex` eq. `(B.16)`). -/
theorem ymLagrangianDensity_hasDerivAt_A₁_dot (A₀ A₁ A₁_dot dA₀_dθ : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun v : ℝ ↦ ymLagrangianDensity A₀ A₁ (Function.update A₁_dot i v) dA₀_dθ)
      (curvature2D A₀ A₁ A₁_dot dA₀_dθ i) (A₁_dot i) := by
  rw [show (fun v : ℝ ↦ ymLagrangianDensity A₀ A₁ (Function.update A₁_dot i v) dA₀_dθ) = fun v ↦
      (1 / 2 : ℝ) * ∑ j : Fin 3, (Function.update A₁_dot i v j + (-dA₀_dθ j +
        ∑ a : Fin 3, ∑ b : Fin 3, leviCivita3 j a b * A₀ a * A₁ b)) ^ 2 from funext fun v ↦ by
    simp only [ymLagrangianDensity, curvature2D]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by
      ring]
  exact (hasDerivAt_half_sq_sum_update A₁_dot (fun j ↦ -dA₀_dθ j +
    ∑ a : Fin 3, ∑ b : Fin 3, leviCivita3 j a b * A₀ a * A₁ b) i).congr_deriv
    (by simp [curvature2D]; ring)
/-- Periodic spatial integral of `ymLagrangianDensity` over $S^1$. -/
noncomputable def ymLagrangian2D (A₀ A₁ A₁_dot : AddCircle (2 * Real.pi) → Fin 3 → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), ymLagrangianDensity (A₀ ↑θ) (A₁ ↑θ) (A₁_dot ↑θ)
    (fun j ↦ mvfderiv 𝓘(ℝ) (fun φ ↦ A₀ φ j) ↑θ (1 : ℝ))
/-- Unfolding lemma for `ymLagrangian2D`. -/
lemma ymLagrangian2D_def (A₀ A₁ A₁_dot : AddCircle (2 * Real.pi) → Fin 3 → ℝ) :
    ymLagrangian2D A₀ A₁ A₁_dot = ∫ θ in (0 : ℝ)..(2 * Real.pi), ymLagrangianDensity (A₀ ↑θ)
      (A₁ ↑θ) (A₁_dot ↑θ) (fun j ↦ mvfderiv 𝓘(ℝ) (fun φ ↦ A₀ φ j) ↑θ (1 : ℝ)) := by rfl
/-- 2D Yang–Mills Hamiltonian integrand (`main.tex` eq. `(B.17)`). -/
noncomputable def ymHamiltonianIntegrand (lam Pi E A₀ A₁ dA₀_dθ : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, lam i * Pi i) + (∑ i : Fin 3, E i * (dA₀_dθ i -
    ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * A₀ j * A₁ k)) + (1 / 2 : ℝ) * ∑ i, E i ^ 2
/-- Unfolding lemma for `ymHamiltonianIntegrand`. -/
lemma ymHamiltonianIntegrand_def (lam Pi E A₀ A₁ dA₀_dθ : Fin 3 → ℝ) : ymHamiltonianIntegrand
    lam Pi E A₀ A₁ dA₀_dθ = (∑ i, lam i * Pi i) + (∑ i, E i * (dA₀_dθ i -
      ∑ j, ∑ k, leviCivita3 i j k * A₀ j * A₁ k)) + (1 / 2 : ℝ) * ∑ i, E i ^ 2 := by rfl
/-- Pointwise Legendre transform identity for the 2D Yang–Mills integrand (`main.tex` `(B.17)`). -/
theorem ymHamiltonianIntegrand_eq_legendre (lam Pi A₀ A₁ A₁_dot dA₀_dθ : Fin 3 → ℝ) :
    let E := curvature2D A₀ A₁ A₁_dot dA₀_dθ
    (∑ i : Fin 3, E i * A₁_dot i + ∑ i : Fin 3, lam i * Pi i) -
        ymLagrangianDensity A₀ A₁ A₁_dot dA₀_dθ = ymHamiltonianIntegrand lam Pi E A₀ A₁ dA₀_dθ := by
  dsimp [ymHamiltonianIntegrand, ymLagrangianDensity, curvature2D]
  simp [Fin.sum_univ_three]; ring
/-- 2D periodic Yang–Mills Hamiltonian (`main.tex` eq. `(B.17)`). -/
noncomputable def ymHamiltonian2D (lam Pi E A₀ A₁ : AddCircle (2 * Real.pi) → Fin 3 → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), ymHamiltonianIntegrand (lam ↑θ) (Pi ↑θ) (E ↑θ) (A₀ ↑θ) (A₁ ↑θ)
    (fun j ↦ mvfderiv 𝓘(ℝ) (fun φ ↦ A₀ φ j) ↑θ (1 : ℝ))
/-- Unfolding lemma for `ymHamiltonian2D`. -/
lemma ymHamiltonian2D_def (lam Pi E A₀ A₁ : AddCircle (2 * Real.pi) → Fin 3 → ℝ) :
    ymHamiltonian2D lam Pi E A₀ A₁ = ∫ θ in (0 : ℝ)..(2 * Real.pi), ymHamiltonianIntegrand
      (lam ↑θ) (Pi ↑θ) (E ↑θ) (A₀ ↑θ) (A₁ ↑θ)
      (fun j ↦ mvfderiv 𝓘(ℝ) (fun φ ↦ A₀ φ j) ↑θ (1 : ℝ)) := by rfl
private lemma integrable_ym_const {lam Pi E : S¹ → V₃}
    (hE : ∀ i, ContMDiff I₁ I₁ 1 (fun θ ↦ E θ i)) (hlam : ∀ i, Continuous (fun θ : ℝ ↦ lam ↑θ i))
    (hPi : ∀ i, Continuous (fun θ : ℝ ↦ Pi ↑θ i)) : IntervalIntegrable (fun θ : ℝ ↦
      ∑ i : Fin 3, lam ↑θ i * Pi ↑θ i + (1 / 2 : ℝ) * ∑ i : Fin 3, E ↑θ i ^ 2)
      volume 0 (2 * Real.pi) :=
  (integrable_mul_sum3 hlam hPi).add ((continuous_const.mul
    (continuous_sum3 fun i ↦ (cont_addCircle_coe hE i).pow 2)).intervalIntegrable 0 (2 * Real.pi))
/-- Periodic integration by parts rewriting `ymHamiltonian2D` in Gauss-multiplier form. -/
theorem ymHamiltonian2D_eq_ibp {lam Pi E A₀ A₁ : AddCircle (2 * Real.pi) → Fin 3 → ℝ}
    (hE : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (fun θ ↦ E θ i))
    (hA₀ : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (fun θ ↦ A₀ θ i))
    (hA₁ : ∀ i, Continuous (fun θ : ℝ ↦ A₁ ↑θ i))
    (hlam : ∀ i, Continuous (fun θ : ℝ ↦ lam ↑θ i)) (hPi : ∀ i, Continuous (fun θ : ℝ ↦ Pi ↑θ i)) :
    ymHamiltonian2D lam Pi E A₀ A₁ = ∫ θ in (0 : ℝ)..(2 * Real.pi), (∑ i : Fin 3, lam ↑θ i *
      Pi ↑θ i + (1 / 2 : ℝ) * ∑ i : Fin 3, E ↑θ i ^ 2) -
        ∑ i : Fin 3, A₀ ↑θ i * gaussConstraint2D E A₁ ↑θ i := by
  refine Eq.trans ?_
    (integral_add_curlRem_eq_sub_gauss (integrable_ym_const hE hlam hPi) hE hA₀ hA₁)
  rw [ymHamiltonian2D]; exact intervalIntegral.integral_congr fun θ _ ↦ by
    simp only [ymHamiltonianIntegrand]; ring
/-- Variational derivative of `ymHamiltonian2D` with respect to $A_0$ yields `-gaussConstraint2D`.
-/
theorem ymHamiltonian2D_gauss_variation {lam Pi E A₀ δA₀ A₁ : AddCircle (2 * Real.pi) → Fin 3 → ℝ}
    (hE : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (fun θ ↦ E θ i))
    (hlam : ∀ i, Continuous (fun θ : ℝ ↦ lam ↑θ i)) (hPi : ∀ i, Continuous (fun θ : ℝ ↦ Pi ↑θ i))
    (hA₀ : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (fun θ ↦ A₀ θ i))
    (hδ : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (fun θ ↦ δA₀ θ i))
    (hA₁ : ∀ i, Continuous (fun θ : ℝ ↦ A₁ ↑θ i)) :
    HasDerivAt (fun s : ℝ ↦ ymHamiltonian2D lam Pi E (fun φ j ↦ A₀ φ j + s * δA₀ φ j) A₁)
      (-∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ i : Fin 3, δA₀ ↑θ i * gaussConstraint2D E A₁ ↑θ i) 0 := by
  rw [show (fun s : ℝ ↦ ymHamiltonian2D lam Pi E (fun φ j ↦ A₀ φ j + s * δA₀ φ j) A₁) = fun s ↦
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (∑ i : Fin 3, lam ↑θ i * Pi ↑θ i + (1 / 2 : ℝ) *
        ∑ i : Fin 3, E ↑θ i ^ 2) - ∑ i : Fin 3, (A₀ ↑θ i + s * δA₀ ↑θ i) *
        gaussConstraint2D E A₁ ↑θ i from funext fun s ↦
    ymHamiltonian2D_eq_ibp hE (fun i ↦ (hA₀ i).add (contMDiff_const.mul (hδ i))) hA₁ hlam hPi]
  exact addCircle_linear_variation (integrable_ym_const hE hlam hPi)
    (cont_addCircle_coe hA₀) (cont_addCircle_coe hδ) (continuous_gaussConstraint2D hE hA₁)

/-! ### 5. Homogeneous BF and Yang–Mills reductions and sign checks on `(B.12)`/`(B.21)` -/

/-- Homogeneous 3D Gauss constraint $(q \times p)_i = \sum_{j,k} \epsilon_{ijk} q_j p_k$. -/
def gaussConstraint3D (q p : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * q j * p k
/-- Unfolding lemma for `gaussConstraint3D`. -/
lemma gaussConstraint3D_def (q p : Fin 3 → ℝ) (i : Fin 3) :
    gaussConstraint3D q p i = ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * q j * p k := by rfl
/-- Homogeneous BF Lagrangian $L_{\mathrm{BF}}^{\mathrm{hom}}$ (`main.tex` eq. `(B.10)`). -/
def bfHomLagrangian (q q_dot Λ p : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, p i * (q_dot i + ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * Λ j * q k)
/-- Unfolding lemma for `bfHomLagrangian`. -/
lemma bfHomLagrangian_def (q q_dot Λ p : Fin 3 → ℝ) : bfHomLagrangian q q_dot Λ p =
    ∑ i, p i * (q_dot i + ∑ j, ∑ k, leviCivita3 i j k * Λ j * q k) := by rfl
/-- Exact Legendre-transform homogeneous BF Hamiltonian (`-Λ^i \epsilon_{ijk} q^j p_k`). -/
def bfHomHamiltonianExact (lam Pi Λ q p : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, lam i * Pi i) - ∑ i : Fin 3, Λ i * gaussConstraint3D q p i
/-- Unfolding lemma for `bfHomHamiltonianExact`. -/
lemma bfHomHamiltonianExact_def (lam Pi Λ q p : Fin 3 → ℝ) : bfHomHamiltonianExact lam Pi Λ q p =
    (∑ i : Fin 3, lam i * Pi i) - ∑ i : Fin 3, Λ i * gaussConstraint3D q p i := by rfl
/-- Printed homogeneous BF Hamiltonian in eq. `(B.12)` (`+\Lambda^i \epsilon_{ijk} q^j p^k`). -/
def bfHomHamiltonianPrinted (lam Pi Λ q p : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, lam i * Pi i) + ∑ i : Fin 3, Λ i * gaussConstraint3D q p i
/-- Unfolding lemma for `bfHomHamiltonianPrinted`. -/
lemma bfHomHamiltonianPrinted_def (lam Pi Λ q p : Fin 3 → ℝ) : bfHomHamiltonianPrinted lam Pi Λ
    q p = (∑ i : Fin 3, lam i * Pi i) + ∑ i : Fin 3, Λ i * gaussConstraint3D q p i := by rfl
private lemma dot_cross_eq_gauss (p Λ q : V₃) : (∑ i : Fin 3, p i * ∑ j : Fin 3, ∑ k : Fin 3,
    leviCivita3 i j k * Λ j * q k) = ∑ j : Fin 3, Λ j * gaussConstraint3D q p j := by
  simp [gaussConstraint3D, Fin.sum_univ_three, leviCivita3_def]; ring
private lemma mvfderiv_addCircle_const (c : ℝ) (θ : S¹) :
    mvfderiv I₁ (fun _ : S¹ ↦ c) θ (1 : ℝ) = 0 := by rw [mvfderiv_const]; rfl
/-- Canonical Poisson brackets $\{\Lambda^i, \Pi_j\} = \delta^i_j$ (`main.tex` eq. `(B.11)`). -/
theorem homPhaseSpace_canonical_brackets (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (i j : Fin 3) :
    gupPoissonBracket (fun _ ↦ 1) 0 (fun y ↦ y.1 i) (fun y ↦ y.2 j) x = (if i = j then 1 else 0) ∧
      gupPoissonBracket (fun _ ↦ 1) 0 (fun y ↦ y.1 i) (fun y ↦ y.1 j) x = 0 ∧
      gupPoissonBracket (fun _ ↦ 1) 0 (fun y ↦ y.2 i) (fun y ↦ y.2 j) x = 0 :=
  ⟨gupPoissonBracket_q_p _ _ i j x, by simp [gupPoissonBracket_q_q],
    gupPoissonBracket_p_p _ _ i j x⟩
/-- Legendre transform identity for the homogeneous 2D BF theory (`main.tex` eq. `(B.12)`). -/
theorem bfHomHamiltonianExact_eq_legendre (lam Pi q q_dot Λ p : Fin 3 → ℝ) :
    (∑ i : Fin 3, p i * q_dot i + ∑ i : Fin 3, lam i * Pi i) -
        bfHomLagrangian q q_dot Λ p = bfHomHamiltonianExact lam Pi Λ q p := by
  simp only [bfHomLagrangian, bfHomHamiltonianExact, mul_add, Finset.sum_add_distrib]
  rw [dot_cross_eq_gauss]; ring
/-- Evaluation of `bfLagrangian2D` on spatially constant homogeneous fields. -/
theorem bfLagrangian2D_const (p Λ q q_dot : Fin 3 → ℝ) : bfLagrangian2D (fun _ ↦ p) (fun _ ↦ Λ)
    (fun _ ↦ q) (fun _ ↦ q_dot) = (2 * Real.pi) * bfHomLagrangian q q_dot Λ p := by
  simp [bfLagrangian2D, bfLagrangianDensity, mvfderiv_addCircle_const, curvature2D,
    bfHomLagrangian, mul_comm]
/-- Evaluation of `bfHamiltonian2D` on spatially constant homogeneous fields. -/
theorem bfHamiltonian2D_const (lam Pi Λ q p : Fin 3 → ℝ) : bfHamiltonian2D (fun _ ↦ lam)
    (fun _ ↦ Pi) (fun _ ↦ p) (fun _ ↦ Λ) (fun _ ↦ q) =
      (2 * Real.pi) * bfHomHamiltonianExact lam Pi Λ q p := by
  simp [bfHamiltonian2D, gaussConstraint2D, mvfderiv_addCircle_const, bfHomHamiltonianExact,
    gaussConstraint3D]; ring
/-- Sign discrepancy between printed eq. `(B.12)` and `bfHomHamiltonianExact`. -/
theorem bfHomHamiltonianPrinted_discrepancy :
    let q : Fin 3 → ℝ := ![0, 1, 0]; let p : Fin 3 → ℝ := ![0, 0, 1]
    let Λ : Fin 3 → ℝ := ![1, 0, 0]
    ((∑ i : Fin 3, p i * (0 : Fin 3 → ℝ) i) - bfHomLagrangian q 0 Λ p = -1) ∧
      bfHomHamiltonianExact 0 0 Λ q p = -1 ∧ bfHomHamiltonianPrinted 0 0 Λ q p = 1 ∧
      (∀ lam Pi Λ' q' p', bfHomHamiltonianExact lam Pi Λ' q' p' -
          bfHomHamiltonianPrinted lam Pi Λ' q' p' =
        -2 * ∑ i : Fin 3, Λ' i * gaussConstraint3D q' p' i) := by
  dsimp only; refine ⟨?_, ?_, ?_, fun _ _ _ _ _ ↦ ?_⟩
  · simp [bfHomLagrangian, Fin.sum_univ_three, leviCivita3_def]
  · simp [bfHomHamiltonianExact, gaussConstraint3D, Fin.sum_univ_three, leviCivita3_def]
  · simp [bfHomHamiltonianPrinted, gaussConstraint3D, Fin.sum_univ_three, leviCivita3_def]
  · simp only [bfHomHamiltonianExact, bfHomHamiltonianPrinted]; ring
private lemma gupPoissonBracket_Pi_linear_Lambda (c : ℝ) (g Λ Pi₀ : V₃) (s : ℝ) (i : Fin 3) :
    gupPoissonBracket (fun _ ↦ 1) 0 (fun y ↦ y.2 i) (fun y ↦ c + s * ∑ k : Fin 3, y.1 k * g k)
      (Λ, Pi₀) = -(s * g i) := by
  have hd : HasFDerivAt (fun y : P₃ ↦ c + s * ∑ k : Fin 3, y.1 k * g k)
      (s • ∑ k : Fin 3, g k • projQ3 k) (Λ, Pi₀) :=
    ((hasFDerivAt_const c (Λ, Pi₀)).fun_add ((HasFDerivAt.fun_sum fun k _ ↦
      ((projQ3 k).hasFDerivAt (x := (Λ, Pi₀))).mul_const (g k)).const_mul s)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [Fin.sum_univ_three, smul_eq_mul])
  have hp (w : P₃) : fderiv ℝ (fun y : P₃ ↦ y.2 i) (Λ, Pi₀) w = w.2 i :=
    congrArg (· w) (projP3 i).fderiv
  rw [gupPoissonBracket_def]; simp only [Fintype.sum_sum_type, gupPoissonMatrix_inl_inl,
    gupPoissonMatrix_inr_inl, Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add, hp, hd.fderiv, gupCoordVec_inl, gupCoordVec_inr, Pi.zero_apply,
    Pi.single_apply, mul_ite, ite_mul, one_mul]
  fin_cases i <;> simp [Fin.sum_univ_three]
private lemma gupPoissonBracket_Pi_pm_gauss (c d : ℝ) (g Λ Pi₀ : V₃) (i : Fin 3) :
    gupPoissonBracket (fun _ ↦ 1) 0 (fun y ↦ y.2 i) (fun y ↦ c - ∑ k, y.1 k * g k + d) (Λ, Pi₀) =
        g i ∧ gupPoissonBracket (fun _ ↦ 1) 0 (fun y ↦ y.2 i) (fun y ↦ c + ∑ k, y.1 k * g k + d)
        (Λ, Pi₀) = -g i := by
  rw [show (fun y : P₃ ↦ c - ∑ k, y.1 k * g k + d) = fun y ↦ (c + d) + (-1) * ∑ k, y.1 k * g k
      from funext fun _ ↦ by ring, show (fun y : P₃ ↦ c + ∑ k, y.1 k * g k + d) =
      fun y ↦ (c + d) + 1 * ∑ k, y.1 k * g k from funext fun _ ↦ by ring,
    gupPoissonBracket_Pi_linear_Lambda, gupPoissonBracket_Pi_linear_Lambda]
  exact ⟨by ring, by ring⟩
/-- Consistency bracket $\{\Pi_i, H_{\mathrm{BF}}^{\mathrm{hom}}\} = \pm\epsilon_{ijk}q^jp^k$. -/
theorem bfHomHamiltonian_gaussConstraint_bracket (lam Pi Λ Pi₀ q p : Fin 3 → ℝ) (i : Fin 3) :
    gupPoissonBracket (fun _ ↦ 1) 0 (fun y ↦ y.2 i)
        (fun y ↦ bfHomHamiltonianExact lam Pi y.1 q p) (Λ, Pi₀) = gaussConstraint3D q p i ∧
      gupPoissonBracket (fun _ ↦ 1) 0 (fun y ↦ y.2 i)
        (fun y ↦ bfHomHamiltonianPrinted lam Pi y.1 q p) (Λ, Pi₀) = -gaussConstraint3D q p i := by
  simpa [bfHomHamiltonianExact, bfHomHamiltonianPrinted] using
    gupPoissonBracket_Pi_pm_gauss (∑ k, lam k * Pi k) 0 (gaussConstraint3D q p) Λ Pi₀ i
/-- Vanishing of both exact and printed homogeneous BF Hamiltonians on the constraint locus. -/
theorem bfHomHamiltonian_vanishes_on_constraints {lam Λ q p : Fin 3 → ℝ}
    (hg : ∀ i : Fin 3, gaussConstraint3D q p i = 0) :
    bfHomHamiltonianExact lam 0 Λ q p = 0 ∧ bfHomHamiltonianPrinted lam 0 Λ q p = 0 := by
  simp [bfHomHamiltonianExact, bfHomHamiltonianPrinted, hg]
/-- Homogeneous Yang–Mills Lagrangian $L_{\mathrm{YM}}^{\mathrm{hom}}$ (`main.tex` (B.19)). -/
noncomputable def ymHomLagrangian (q q_dot Λ : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 3, (q_dot i + ∑ j, ∑ k, leviCivita3 i j k * Λ j * q k) ^ 2
/-- Unfolding lemma for `ymHomLagrangian`. -/
lemma ymHomLagrangian_def (q q_dot Λ : Fin 3 → ℝ) : ymHomLagrangian q q_dot Λ =
    (1 / 2 : ℝ) * ∑ i, (q_dot i + ∑ j, ∑ k, leviCivita3 i j k * Λ j * q k) ^ 2 := by rfl
/-- Conjugate momentum $p_i = \dot{q}^i + \epsilon_{ijk} \Lambda^j q^k$ (`main.tex` (B.20)). -/
def ymHomMomentum (q q_dot Λ : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  q_dot i + ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * Λ j * q k
/-- Unfolding lemma for `ymHomMomentum`. -/
lemma ymHomMomentum_def (q q_dot Λ : Fin 3 → ℝ) (i : Fin 3) : ymHomMomentum q q_dot Λ i =
    q_dot i + ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * Λ j * q k := by rfl
/-- Vanishing conjugate momentum $\Pi_i = \partial L_{\mathrm{YM}}^{\mathrm{hom}} /
\partial \dot{\Lambda}^i = 0$ (`main.tex` (B.20)). -/
theorem ymHomLagrangian_hasDerivAt_Λ_dot (q q_dot Λ : Fin 3 → ℝ) (x : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ ymHomLagrangian q q_dot Λ) 0 x := hasDerivAt_const x _
/-- Conjugate momentum $p_i = \partial L_{\mathrm{YM}}^{\mathrm{hom}} / \partial \dot{q}^i$
(`main.tex` (B.20)). -/
theorem ymHomLagrangian_hasDerivAt_q_dot (q q_dot Λ : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun v : ℝ ↦ ymHomLagrangian q (Function.update q_dot i v) Λ)
      (ymHomMomentum q q_dot Λ i) (q_dot i) :=
  hasDerivAt_half_sq_sum_update q_dot (fun j ↦ ∑ a, ∑ b, leviCivita3 j a b * Λ a * q b) i
/-- Exact Legendre-transform homogeneous Yang–Mills Hamiltonian. -/
noncomputable def ymHomHamiltonianExact (lam Pi Λ q p : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, lam i * Pi i) - (∑ i : Fin 3, Λ i * gaussConstraint3D q p i) +
    (1 / 2 : ℝ) * ∑ i : Fin 3, p i ^ 2
/-- Unfolding lemma for `ymHomHamiltonianExact`. -/
lemma ymHomHamiltonianExact_def (lam Pi Λ q p : Fin 3 → ℝ) : ymHomHamiltonianExact lam Pi Λ q p =
    (∑ i, lam i * Pi i) - (∑ i, Λ i * gaussConstraint3D q p i) +
      (1 / 2 : ℝ) * ∑ i, p i ^ 2 := by rfl
/-- Printed homogeneous Yang–Mills Hamiltonian in eq. `(B.21)`. -/
noncomputable def ymHomHamiltonianPrinted (lam Pi Λ q p : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, lam i * Pi i) + (∑ i : Fin 3, Λ i * gaussConstraint3D q p i) +
    (1 / 2 : ℝ) * ∑ i : Fin 3, p i ^ 2
/-- Unfolding lemma for `ymHomHamiltonianPrinted`. -/
lemma ymHomHamiltonianPrinted_def (lam Pi Λ q p : Fin 3 → ℝ) : ymHomHamiltonianPrinted lam Pi Λ q
    p = (∑ i, lam i * Pi i) + (∑ i, Λ i * gaussConstraint3D q p i) +
      (1 / 2 : ℝ) * ∑ i, p i ^ 2 := by rfl
/-- Legendre transform identity for the homogeneous Yang–Mills theory (`main.tex` (B.21)). -/
theorem ymHomHamiltonianExact_eq_legendre (lam Pi q q_dot Λ : Fin 3 → ℝ) :
    let p := ymHomMomentum q q_dot Λ
    (∑ i : Fin 3, p i * q_dot i + ∑ i : Fin 3, lam i * Pi i) - ymHomLagrangian q q_dot Λ =
      ymHomHamiltonianExact lam Pi Λ q p := by
  dsimp only; set p := ymHomMomentum q q_dot Λ
  have h2 : (∑ i : Fin 3, p i * q_dot i) = (∑ i : Fin 3, p i ^ 2) -
      ∑ i : Fin 3, p i * ∑ j : Fin 3, ∑ k : Fin 3, leviCivita3 i j k * Λ j * q k := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp [p, ymHomMomentum]; ring
  rw [show ymHomLagrangian q q_dot Λ = (1 / 2 : ℝ) * ∑ i : Fin 3, p i ^ 2 from rfl, h2,
    dot_cross_eq_gauss, ymHomHamiltonianExact]; ring
/-- Evaluation of `ymLagrangian2D` on spatially constant homogeneous fields. -/
theorem ymLagrangian2D_const (Λ q q_dot : Fin 3 → ℝ) : ymLagrangian2D (fun _ ↦ Λ) (fun _ ↦ q)
    (fun _ ↦ q_dot) = (2 * Real.pi) * ymHomLagrangian q q_dot Λ := by
  simp [ymLagrangian2D, ymLagrangianDensity, mvfderiv_addCircle_const, curvature2D,
    ymHomLagrangian]; ring
/-- Evaluation of `ymHamiltonian2D` on spatially constant homogeneous fields. -/
theorem ymHamiltonian2D_const (lam Pi Λ q p : Fin 3 → ℝ) : ymHamiltonian2D (fun _ ↦ lam)
    (fun _ ↦ Pi) (fun _ ↦ p) (fun _ ↦ Λ) (fun _ ↦ q) =
      (2 * Real.pi) * ymHomHamiltonianExact lam Pi Λ q p := by
  simp only [ymHamiltonian2D, ymHamiltonianIntegrand, mvfderiv_addCircle_const, zero_sub,
    mul_neg, Finset.sum_neg_distrib, dot_cross_eq_gauss, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, ymHomHamiltonianExact]; ring
/-- Sign discrepancy between printed eq. `(B.21)` and `ymHomHamiltonianExact`. -/
theorem ymHomHamiltonianPrinted_discrepancy :
    let q : Fin 3 → ℝ := ![0, 1, 0]; let Λ : Fin 3 → ℝ := ![1, 0, 0]
    let p := ymHomMomentum q 0 Λ
    ((∑ i : Fin 3, p i * (0 : Fin 3 → ℝ) i) - ymHomLagrangian q 0 Λ = -(1 / 2)) ∧
      ymHomHamiltonianExact 0 0 Λ q p = -(1 / 2) ∧ ymHomHamiltonianPrinted 0 0 Λ q p = 3 / 2 ∧
      (∀ lam Pi Λ' q' p', ymHomHamiltonianExact lam Pi Λ' q' p' -
          ymHomHamiltonianPrinted lam Pi Λ' q' p' =
        -2 * ∑ i : Fin 3, Λ' i * gaussConstraint3D q' p' i) := by
  dsimp only; refine ⟨?_, ?_, ?_, fun _ _ _ _ _ ↦ ?_⟩
  · simp [ymHomMomentum, ymHomLagrangian, Fin.sum_univ_three, leviCivita3_def]
  · simp [ymHomMomentum, ymHomHamiltonianExact, gaussConstraint3D, Fin.sum_univ_three,
      leviCivita3_def]; norm_num
  · simp [ymHomMomentum, ymHomHamiltonianPrinted, gaussConstraint3D, Fin.sum_univ_three,
      leviCivita3_def]; norm_num
  · simp only [ymHomHamiltonianExact, ymHomHamiltonianPrinted]; ring
/-- Consistency bracket $\{\Pi_i, H_{\mathrm{YM}}^{\mathrm{hom}}\} = \pm\epsilon_{ijk}q^jp^k$. -/
theorem ymHomHamiltonian_gaussConstraint_bracket (lam Pi Λ Pi₀ q p : Fin 3 → ℝ) (i : Fin 3) :
    gupPoissonBracket (fun _ ↦ 1) 0 (fun y ↦ y.2 i)
        (fun y ↦ ymHomHamiltonianExact lam Pi y.1 q p) (Λ, Pi₀) = gaussConstraint3D q p i ∧
      gupPoissonBracket (fun _ ↦ 1) 0 (fun y ↦ y.2 i)
        (fun y ↦ ymHomHamiltonianPrinted lam Pi y.1 q p) (Λ, Pi₀) = -gaussConstraint3D q p i := by
  simpa [ymHomHamiltonianExact, ymHomHamiltonianPrinted] using gupPoissonBracket_Pi_pm_gauss
    (∑ k, lam k * Pi k) ((1 / 2 : ℝ) * ∑ k, p k ^ 2) (gaussConstraint3D q p) Λ Pi₀ i
/-- Exact and printed homogeneous Yang–Mills Hamiltonians agree on the Gauss constraint locus. -/
theorem ymHomHamiltonian_eq_on_gauss {lam Pi Λ q p : Fin 3 → ℝ}
    (hg : ∀ i : Fin 3, gaussConstraint3D q p i = 0) :
    ymHomHamiltonianExact lam Pi Λ q p = ymHomHamiltonianPrinted lam Pi Λ q p := by
  simp [ymHomHamiltonianExact, ymHomHamiltonianPrinted, hg]

/-! ### 6. GUP symplectic reduction descent of $H_{\mathrm{YM}} = \frac{1}{2} \|p\|^2$ -/

/-- Genuine Yang–Mills Hamiltonian $H_{\mathrm{YM}} = \frac{1}{2}\sum_{i=1}^3 p_i^2$
(`main.tex` L733). -/
noncomputable def yangMillsHamiltonian (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 3, x.2 i ^ 2
@[simp] lemma yangMillsHamiltonian_apply (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    yangMillsHamiltonian x = (1 / 2 : ℝ) * ∑ i : Fin 3, x.2 i ^ 2 := by rfl
/-- Reduced Yang–Mills Hamiltonian $\tilde{H}_{\mathrm{YM}}(r, \rho) = \frac{1}{2}\rho^2$
on `reducedPhaseSpace3D`. -/
noncomputable def reducedYangMillsHamiltonian (y : reducedPhaseSpace3D) : ℝ :=
  (1 / 2 : ℝ) * y.1.2 ^ 2
@[simp] lemma reducedYangMillsHamiltonian_apply (y : reducedPhaseSpace3D) :
    reducedYangMillsHamiltonian y = (1 / 2 : ℝ) * y.1.2 ^ 2 := by rfl
/-- Component identity $\mu(x)(T_i) = f(p)^{-1} G^{\mathrm{3D}}_i(q, p)$. -/
lemma maggioreMomentMap3D_so3Gen_eq_gaussConstraint (f_mom : (Fin 3 → ℝ) → ℝ)
    (x : phaseSpace3D) (i : Fin 3) : maggioreMomentMap3D f_mom x (so3Gen i) =
      (f_mom x.1.2)⁻¹ * gaussConstraint3D x.1.1 x.1.2 i := by
  rw [maggioreMomentMap3D_so3Gen, maggioreJ3D_def, gaussConstraint3D]
/-- Constraint surface $\mu^{-1}(0)$ agrees with the Gauss constraint `gaussConstraint3D = 0`. -/
theorem mem_constraintSurface3D_iff_gaussConstraint {f_mom : (Fin 3 → ℝ) → ℝ}
    (hf0 : ∀ p, f_mom p ≠ 0) (x : phaseSpace3D) :
    x ∈ constraintSurface3D f_mom ↔ ∀ i : Fin 3, gaussConstraint3D x.1.1 x.1.2 i = 0 := by
  rw [mem_constraintSurface3D_iff, maggioreMomentMap3D_eq_zero_iff]
  refine ⟨fun h i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · have hi := congr_fun h i; rw [maggioreJ3D_def, Pi.zero_apply, mul_eq_zero] at hi
    exact hi.resolve_left (inv_ne_zero (hf0 x.1.2))
  · rw [maggioreJ3D_def, ← gaussConstraint3D, h i, mul_zero, Pi.zero_apply]
/-- $SO(3)$ gauge invariance of `yangMillsHamiltonian` on `phaseSpace3D`. -/
theorem yangMillsHamiltonian_so3_invariant (g : SO3) (x : phaseSpace3D) :
    yangMillsHamiltonian (g • x).1 = yangMillsHamiltonian x.1 := by
  simp only [yangMillsHamiltonian_apply, coe_so3_smul_phaseSpace3D, so3_sum_sq_mulVec]
/-- Fiber constancy of `yangMillsHamiltonian` along `reducedProj3D`. -/
theorem yangMillsHamiltonian_eq_of_reducedProj3D_eq {f_mom : (Fin 3 → ℝ) → ℝ}
    (hf0 : ∀ p, f_mom p ≠ 0) (hf_inv : ∀ (g : SO3) (p : Fin 3 → ℝ), f_mom (g.1 *ᵥ p) = f_mom p)
    {x₁ x₂ : constraintSurface3D f_mom} (h : reducedProj3D f_mom x₁ = reducedProj3D f_mom x₂) :
    yangMillsHamiltonian x₁.1.1 = yangMillsHamiltonian x₂.1.1 := by
  obtain ⟨g₁, hg₁⟩ := exists_smul_eq_reducedSection3D hf0 hf_inv x₁
  obtain ⟨g₂, hg₂⟩ := exists_smul_eq_reducedSection3D hf0 hf_inv x₂
  have hx : (g₁ • x₁.1 : phaseSpace3D) = g₂ • x₂.1 := by
    simpa [smulConstraintSurface3D_val] using congrArg (fun z : constraintSurface3D f_mom ↦ z.1)
      (hg₁.trans (congrArg (reducedSection3D f_mom hf0) h) |>.trans hg₂.symm)
  rw [← yangMillsHamiltonian_so3_invariant g₁ x₁.1, ← yangMillsHamiltonian_so3_invariant g₂ x₂.1,
    hx]
/-- Unique descent of `yangMillsHamiltonian` along `reducedProj3D` to `reducedPhaseSpace3D`. -/
theorem yangMillsHamiltonian_descends_exists_unique {f_mom : (Fin 3 → ℝ) → ℝ}
    (hf0 : ∀ p, f_mom p ≠ 0) (hf_inv : ∀ (g : SO3) (p : Fin 3 → ℝ), f_mom (g.1 *ᵥ p) = f_mom p) :
    ∃! H_red : reducedPhaseSpace3D → ℝ, ∀ x : constraintSurface3D f_mom,
      H_red (reducedProj3D f_mom x) = yangMillsHamiltonian x.1.1 :=
  ⟨fun y ↦ yangMillsHamiltonian (reducedSection3D f_mom hf0 y).1.1, fun x ↦
    yangMillsHamiltonian_eq_of_reducedProj3D_eq hf0 hf_inv
      (reducedProj3D_reducedSection3D f_mom hf0 _), fun _ h' ↦ funext fun y ↦ by
    have hy := h' (reducedSection3D f_mom hf0 y); rwa [reducedProj3D_reducedSection3D] at hy⟩
/-- Reduced-coordinate evaluation of `yangMillsHamiltonian` on `constraintSurface3D`. -/
theorem yangMillsHamiltonian_eq_on_constraintSurface3D {f_mom : (Fin 3 → ℝ) → ℝ}
    (hf0 : ∀ p, f_mom p ≠ 0) (x : constraintSurface3D f_mom) : yangMillsHamiltonian x.1.1 =
      (1 / 2 : ℝ) * ((x.1.1.1 ⬝ᵥ x.1.1.2) / euclidNorm3 x.1.1.1) ^ 2 := by
  have hr := ((euclidNorm3_pos_iff _).mpr ((mem_phaseSpace3D_iff _).mp x.1.2)).ne'
  obtain ⟨α, hp⟩ := (mem_constraintSurface3D_iff_exists_smul hf0 x.1).mp x.2
  have hd : x.1.1.1 ⬝ᵥ x.1.1.2 = α * euclidNorm3 x.1.1.1 ^ 2 := by
    simp [hp, dotProduct, euclidNorm3_sq, Fin.sum_univ_three]; ring
  have hs : ∑ i : Fin 3, (α * x.1.1.1 i) ^ 2 = α ^ 2 * euclidNorm3 x.1.1.1 ^ 2 := by
    simp [euclidNorm3_sq, Fin.sum_univ_three]; ring
  rw [hd]; simp only [yangMillsHamiltonian_apply, hp, Pi.smul_apply, smul_eq_mul, hs]
  field_simp [hr]
private lemma hasFDerivAt_yangMillsHamiltonian (x : P₃) :
    HasFDerivAt yangMillsHamiltonian (∑ j : Fin 3, x.2 j • projP3 j) x :=
  ((HasFDerivAt.fun_sum fun j _ ↦ (projP3 j).hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)
    ).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp [Fin.sum_univ_three, smul_apply, smul_eq_mul]; ring)
private lemma fderiv_yangMillsHamiltonian_apply (x v : P₃) :
    fderiv ℝ yangMillsHamiltonian x v = ∑ j : Fin 3, x.2 j * v.2 j := by
  rw [(hasFDerivAt_yangMillsHamiltonian x).fderiv]
  simp [Fin.sum_univ_three, smul_apply, smul_eq_mul]
/-- Poisson-bracket gauge invariance $\{J_i, H_{\mathrm{YM}}\}_{\mathrm{GUP}} = 0$. -/
theorem yangMillsHamiltonian_poisson_commutes_J {f_mom a_mom : (Fin 3 → ℝ) → ℝ}
    {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hf_diff : DifferentiableAt ℝ f_mom x.2)
    (hf0 : f_mom x.2 ≠ 0) (i : Fin 3) : gupPoissonBracket (maggioreF3D f_mom)
      (maggioreL3D f_mom a_mom) (fun y ↦ maggioreJ3D f_mom y i) yangMillsHamiltonian x = 0 := by
  have hder (v : P₃) : fderiv ℝ yangMillsHamiltonian x v =
      ∑ j : Fin 3, x.2 j * fderiv ℝ (fun y : P₃ ↦ y.2 j) x v := by
    rw [fderiv_yangMillsHamiltonian_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show (fun y : P₃ ↦ y.2 j) = projP3 j from rfl, (projP3 j).hasFDerivAt.fderiv]; rfl
  have hlin : gupPoissonBracket (maggioreF3D f_mom) (maggioreL3D f_mom a_mom)
      (fun y ↦ maggioreJ3D f_mom y i) yangMillsHamiltonian x = ∑ j : Fin 3, x.2 j *
        gupPoissonBracket (maggioreF3D f_mom) (maggioreL3D f_mom a_mom)
          (fun y ↦ maggioreJ3D f_mom y i) (fun y ↦ y.2 j) x := by
    simp_rw [gupPoissonBracket_def, hder, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin]; simp_rw [maggiore3D_poissonBracket_J_p hf_diff hf0 i]
  fin_cases i <;> simp [Fin.sum_univ_three, leviCivita3_def] <;> ring
/-- Smoothness of `yangMillsHamiltonian` on `phaseSpace3D`. -/
theorem contMDiff_yangMillsHamiltonian : ContMDiff 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) 𝓘(ℝ) ∞
    (fun x : phaseSpace3D ↦ yangMillsHamiltonian x.1) :=
  (contDiff_const.mul (ContDiff.sum fun i _ ↦ (projP3 i).contDiff.pow 2)).contMDiff.comp
    contMDiff_subtype_val
/-- Smoothness of `reducedYangMillsHamiltonian` on `reducedPhaseSpace3D`. -/
theorem contMDiff_reducedYangMillsHamiltonian :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ reducedYangMillsHamiltonian :=
  (contDiff_const.mul (contDiff_snd.pow 2)).contMDiff.comp contMDiff_subtype_val
private lemma mvfderiv_opens_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : TopologicalSpace.Opens E} {f : E → ℝ} {df : E →L[ℝ] ℝ} (x : U)
    (hf : HasFDerivAt f df x.1) (w : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun z : U ↦ f z.1) x w = df (w : E) := by
  have hw : fromTangentSpace x.1 (tangentSpaceOpenEquiv x w) = (w : E) :=
    (fromTangentSpace_apply x.1 _).trans (tangentSpaceOpenEquiv_apply x w)
  rw [show (fun z : U ↦ f z.1) = f ∘ Subtype.val from rfl, mvfderiv_comp_apply x
      hf.differentiableAt.mdifferentiableAt ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt
      (by simp)) w, mfderiv_subtype_val, coe_coe, mvfderiv_eq_fderiv, hf.fderiv,
    ContinuousLinearMap.coe_comp, Function.comp_apply, coe_coe, hw]
/-- Hamiltonian vector field of `yangMillsHamiltonian` on `phaseSpace3D` for `maggioreTwoForm3D`:
$X_{H_{\mathrm{YM}}}(q, p) = (-f(p)p, 0)$ (TauCeti sign $\iota_X \omega = dH$). -/
noncomputable def yangMillsHamiltonianVec (f_mom : (Fin 3 → ℝ) → ℝ) (x : phaseSpace3D) :
    TangentSpace 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) x := (-(f_mom x.1.2 • x.1.2), 0)
@[simp] lemma yangMillsHamiltonianVec_apply (f_mom : (Fin 3 → ℝ) → ℝ) (x : phaseSpace3D) :
    yangMillsHamiltonianVec f_mom x = (-(f_mom x.1.2 • x.1.2), 0) := by rfl
/-- `yangMillsHamiltonianVec` is the Hamiltonian vector field of `yangMillsHamiltonian` for
`maggioreTwoForm3D`. -/
theorem yangMillsHamiltonian_isHamiltonianVectorField {a_mom f_mom : (Fin 3 → ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a_mom) (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0) :
    (maggioreTwoForm3D a_mom f_mom ha hf hf0).IsHamiltonianVectorField
      (fun x : phaseSpace3D ↦ yangMillsHamiltonian x.1) (yangMillsHamiltonianVec f_mom) := by
  rw [SmoothTwoForm.isHamiltonianVectorField_iff]; intro x w
  have hmv : mvfderiv I₆ (fun z : phaseSpace3D ↦ yangMillsHamiltonian z.1) x w =
      ∑ j : Fin 3, x.1.2 j * (w : P₃).2 j := by
    rw [mvfderiv_opens_comp x (hasFDerivAt_yangMillsHamiltonian x.1) w,
      ← (hasFDerivAt_yangMillsHamiltonian x.1).fderiv]
    exact fderiv_yangMillsHamiltonian_apply x.1 (w : P₃)
  have h1 : fromTangentSpace x.1 (tangentSpaceOpenEquiv x (yangMillsHamiltonianVec f_mom x)) =
      (-(f_mom x.1.2 • x.1.2), 0) :=
    (fromTangentSpace_apply x.1 _).trans (tangentSpaceOpenEquiv_apply x _)
  have h2 : fromTangentSpace x.1 (tangentSpaceOpenEquiv x w) = (w : P₃) :=
    (fromTangentSpace_apply x.1 _).trans (tangentSpaceOpenEquiv_apply x w)
  rw [maggioreTwoForm3D_eval₂, hmv, gupBilinForm_apply, h1, h2]
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, mul_zero, add_zero, mul_neg, neg_mul, Finset.sum_neg_distrib]
  field_simp [hf0 x.1.2]; simp [Finset.mul_sum, mul_assoc]
/-- Reduced Hamiltonian vector field $X_{\tilde{H}_{\mathrm{YM}}} = -f(\rho)\rho\,\partial_r$
satisfying $\iota_X \tilde{\omega}_3 = d\tilde{H}_{\mathrm{YM}}$ for $\tilde{\omega}_3 =
f(\rho)^{-1}\, d\rho \wedge dr$. -/
noncomputable def reducedYangMillsHamiltonianVec (f_mom : (Fin 3 → ℝ) → ℝ)
    (y : reducedPhaseSpace3D) : TangentSpace 𝓘(ℝ, ℝ × ℝ) y := (-f_mom ![0, 0, y.1.2] * y.1.2, 0)
@[simp] lemma reducedYangMillsHamiltonianVec_apply (f_mom : (Fin 3 → ℝ) → ℝ)
    (y : reducedPhaseSpace3D) :
    reducedYangMillsHamiltonianVec f_mom y = (-f_mom ![0, 0, y.1.2] * y.1.2, 0) := by rfl
/-- `reducedYangMillsHamiltonianVec` is the Hamiltonian vector field of
`reducedYangMillsHamiltonian` for `reducedMaggioreTwoForm3D`. -/
theorem reducedYangMillsHamiltonian_isHamiltonianVectorField
    {f_mom : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0) :
    (reducedMaggioreTwoForm3D f_mom hf hf0).IsHamiltonianVectorField
      reducedYangMillsHamiltonian (reducedYangMillsHamiltonianVec f_mom) := by
  rw [SmoothTwoForm.isHamiltonianVectorField_iff]; intro y w
  have hd_amb : HasFDerivAt (fun z : ℝ × ℝ ↦ (1 / 2 : ℝ) * z.2 ^ 2)
      (y.1.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) y.1 :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := y.1)).pow 2).const_mul (1 / 2 : ℝ)
      |>.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [smul_apply, smul_eq_mul]; ring)
  rw [reducedMaggioreTwoForm3D_eval₂, show reducedYangMillsHamiltonian =
      fun z : reducedPhaseSpace3D ↦ (1 / 2 : ℝ) * z.1.2 ^ 2 from rfl,
    mvfderiv_opens_comp y hd_amb w, reducedYangMillsHamiltonianVec_apply]
  change (f_mom ![0, 0, y.1.2])⁻¹ * (0 * (w : ℝ × ℝ).1 -
    (-f_mom ![0, 0, y.1.2] * y.1.2) * (w : ℝ × ℝ).2) = y.1.2 * (w : ℝ × ℝ).2
  field_simp [hf0 ![0, 0, y.1.2] ]; ring
/-- Explicit evaluation of `hamiltonianVectorField` for `reducedYangMillsHamiltonian`. -/
theorem reducedMaggioreTwoForm3D_hamiltonianVectorField_ym
    {f_mom : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0) :
    (reducedMaggioreTwoForm3D f_mom hf hf0).hamiltonianVectorField
      reducedYangMillsHamiltonian = reducedYangMillsHamiltonianVec f_mom :=
  ((reducedMaggioreTwoForm3D_isSymplectic f_mom hf
    hf0).isNondegenerate.isHamiltonianVectorField_iff_eq.mp
    (reducedYangMillsHamiltonian_isHamiltonianVectorField hf hf0)).symm
/-- Reduced GUP Poisson brackets (`poissonBracket r \tilde{H} = -f(\rho)\rho`, physics bracket
`poissonBracket \tilde{H} r = f(\rho)\rho`, and `poissonBracket \rho \tilde{H} = 0`). -/
theorem reducedYangMills_poissonBrackets
    {f_mom : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f_mom) (hf0 : ∀ p, f_mom p ≠ 0)
    (y : reducedPhaseSpace3D) :
    (reducedMaggioreTwoForm3D f_mom hf hf0).poissonBracket
        (fun z : reducedPhaseSpace3D ↦ z.1.1) reducedYangMillsHamiltonian y =
      -f_mom ![0, 0, y.1.2] * y.1.2 ∧
    (reducedMaggioreTwoForm3D f_mom hf hf0).poissonBracket
        reducedYangMillsHamiltonian (fun z : reducedPhaseSpace3D ↦ z.1.1) y =
      f_mom ![0, 0, y.1.2] * y.1.2 ∧
    (reducedMaggioreTwoForm3D f_mom hf hf0).poissonBracket
        (fun z : reducedPhaseSpace3D ↦ z.1.2) reducedYangMillsHamiltonian y = 0 := by
  have hnd := (reducedMaggioreTwoForm3D_isSymplectic f_mom hf hf0).isNondegenerate
  have h1 : (reducedMaggioreTwoForm3D f_mom hf hf0).poissonBracket
      (fun z ↦ z.1.1) reducedYangMillsHamiltonian y = -f_mom ![0, 0, y.1.2] * y.1.2 := by
    rw [hnd.poissonBracket_eq_mvfderiv, reducedMaggioreTwoForm3D_hamiltonianVectorField_ym hf hf0]
    exact mvfderiv_opens_comp y (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt _
  refine ⟨h1, by rw [← SmoothTwoForm.neg_poissonBracket, h1]; ring, ?_⟩
  rw [hnd.poissonBracket_eq_mvfderiv, reducedMaggioreTwoForm3D_hamiltonianVectorField_ym hf hf0]
  exact mvfderiv_opens_comp y (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt _

end Papers.arxiv_2511_20440

end
