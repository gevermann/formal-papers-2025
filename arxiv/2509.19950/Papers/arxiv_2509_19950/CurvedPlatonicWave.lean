module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Kubů, Piergiulio Tempesta,
   "Stäckel and Eisenhart lifts, Haantjes geometry and Gravitation", arXiv:2509.19950,
   https://arxiv.org/abs/2509.19950, DOI: https://doi.org/10.1098/rspa.2025.1103. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19950.PlatonicWaves

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Curved Integrable Platonic Wave with Flat Wave Fronts (Subsection 6.1)

Formalizes Subsection 6.1 of Kubů and Tempesta (`V₁(x¹) = 0`, `V₂(x²) = (x²)⁻²`, `W₁ = W₂ = 0`),
constructing `ds² = (dx¹)² + (dx²)² + 2 (x²)² dt du - (x²)² dt²` on `{q ∈ ℝ⁴ | q¹ ≠ 0}` under
standard Lean axioms.

## Main declarations

* `flatWavefrontV₂`, `flatWavefrontDomain`, `flatWavefrontMetricMatrix`,
  `flatWavefrontPlatonicMetric`, `signature_flatWavefront`, `flatWavefrontSlice`,
  `flatWavefrontSlice_pullback_eq_euclidean`: potential, domain, metric, signature `(+,+,+,-)`,
  and flat Euclidean wave-front slices.
* `leviCivitaConnection_flatWavefront_const`, `curvatureTensor_flatWavefront_const`,
  `ricciTensor_flatWavefront_const`, `scalarCurvature_flatWavefront`,
  `not_isEinstein_flatWavefront`, `kundt_flatWavefront_du`: Levi-Civita connection, Riemann/Ricci
  curvature, Ricci scalar `-2 / (x²)²`, non-Einstein proof, Kundt properties of `∂_u`, and
  Bargmann–Eisenhart conformal equivalence.
* `flatWavefrontHamiltonians`, `poissonBracket_flatWavefrontHamiltonians_eq_zero`,
  `hamiltonJacobi_flatWavefront_iff_separation`, `flatWavefrontReducedHamiltonian`,
  `flatWavefrontHamiltonianProjection`, `flatWavefrontGeodesicProjection`: integrable
  Hamiltonians, HJ separation, and projection to 2D inverse-square motion.

## Source correspondence

* Kubů and Tempesta (`arXiv:2509.19950v4`): Subsection 6.1.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold Set TopologicalSpace VectorField
open scoped ContDiff Gradient InnerProductSpace Manifold Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_2509_19950

/-! ### 1. Subsection 6.1 metric, Lorentzian signature `(+,+,+,-)`, and flat wave fronts -/

/-- The inverse-square potential `V₂(z) = z⁻²` of Subsection 6.1. -/
def flatWavefrontV₂ (x : ℝ) : ℝ := (x ^ 2)⁻¹
/-- Unfolding lemma for `flatWavefrontV₂`. -/
private theorem flatWavefrontV₂_def : flatWavefrontV₂ = fun x : ℝ ↦ (x ^ 2)⁻¹ := by rfl
/-- Pointwise evaluation of `flatWavefrontV₂`. -/
@[simp] theorem flatWavefrontV₂_apply (x : ℝ) : flatWavefrontV₂ x = (x ^ 2)⁻¹ := by rfl
/-- Smoothness of `flatWavefrontV₂` away from `0`. -/
theorem contDiffAt_flatWavefrontV₂ {x : ℝ} (hx : x ≠ 0) : ContDiffAt ℝ ∞ flatWavefrontV₂ x :=
  (contDiffAt_id.pow 2).inv (pow_ne_zero 2 hx)

/-- The open Lorentzian domain `{q ∈ ℝ⁴ | q 1 ≠ 0}` for the flat-wavefront Platonic wave. -/
def flatWavefrontDomain : Opens (EuclideanSpace ℝ (Fin 4)) where
  carrier := {q | q 1 ≠ 0}
  is_open' := isOpen_ne_fun (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous continuous_const
/-- Membership characterization for `flatWavefrontDomain`. -/
@[simp] theorem mem_flatWavefrontDomain_iff (q : EuclideanSpace ℝ (Fin 4)) :
    q ∈ flatWavefrontDomain ↔ q 1 ≠ 0 := Iff.rfl
/-- Positivity of `Ω(q) = (q 1)⁻² > 0` on `flatWavefrontDomain`. -/
theorem platonicConformalFactor_flatWavefront_pos {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∈ flatWavefrontDomain) :
    0 < platonicConformalFactor (fun _ ↦ 0) flatWavefrontV₂ q := by
  rw [platonicConformalFactor_apply, zero_add, flatWavefrontV₂_apply]
  exact inv_pos.mpr (sq_pos_of_ne_zero hq)

/-- Explicit covariant metric matrix in `(x¹, x², u, t)`. -/
def flatWavefrontMetricMatrix (q : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, (q 1) ^ 2; 0, 0, (q 1) ^ 2, -((q 1) ^ 2)]
/-- Unfolding lemma for `flatWavefrontMetricMatrix`. -/
theorem flatWavefrontMetricMatrix_def (q : EuclideanSpace ℝ (Fin 4)) :
    flatWavefrontMetricMatrix q =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, (q 1) ^ 2; 0, 0, (q 1) ^ 2, -((q 1) ^ 2)] := by rfl
/-- On `flatWavefrontDomain`, `platonicCovMetric` simplifies to `flatWavefrontMetricMatrix`. -/
theorem platonicCovMetric_flatWavefront {q : EuclideanSpace ℝ (Fin 4)}
    (_ : q ∈ flatWavefrontDomain) :
    platonicCovMetric (fun _ ↦ 0) flatWavefrontV₂ (fun _ ↦ 0) (fun _ ↦ 0) q =
      flatWavefrontMetricMatrix q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [platonicCovMetric_def,
    flatWavefrontMetricMatrix_def, platonicDelta_apply, platonicConformalFactor_apply,
    flatWavefrontV₂_apply]
/-- Quadratic line element `ds² = (dx¹)² + (dx²)² + 2 (x²)² dt du - (x²)² dt²`. -/
theorem flatWavefrontMetricMatrix_quadraticForm_eq (q dx : EuclideanSpace ℝ (Fin 4)) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, flatWavefrontMetricMatrix q μ ν * (dx μ * dx ν)) =
      dx 0 ^ 2 + dx 1 ^ 2 + 2 * (q 1) ^ 2 * dx 2 * dx 3 - (q 1) ^ 2 * dx 3 ^ 2 := by
  simp only [Fin.sum_univ_four, flatWavefrontMetricMatrix_def, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]; ring

/-- The smooth nondegenerate Lorentzian metric of Subsection 6.1 on `flatWavefrontDomain`. -/
def flatWavefrontPlatonicMetric : TauCeti.Manifold.ContMDiffNondegenerateMetric
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := flatWavefrontDomain) :=
  platonicMetricOn flatWavefrontDomain (fun _ ↦ 0) flatWavefrontV₂ (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ _ ↦ contDiffAt_const) (fun _ hq ↦ contDiffAt_flatWavefrontV₂ hq)
    (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ contDiffAt_const)
    (fun _ hq ↦ platonicConformalFactor_flatWavefront_pos hq)

private def fwModelEquiv (x : flatWavefrontDomain) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv x).trans (NormedSpace.fromTangentSpace x.1)
private theorem fwModelEquiv_apply (x : flatWavefrontDomain) (v) : fwModelEquiv x v =
    NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x v) := by rfl
private theorem fwSub_md {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Opens E}
    (x : U) : MDiffAt (Subtype.val : U → E) x :=
  (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (n := ω) x).mdifferentiableAt (by simp)

/-- Expanded coordinate formula for `flatWavefrontPlatonicMetric x u v`. -/
theorem flatWavefrontPlatonicMetric_eval (x : flatWavefrontDomain)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    let a := NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x u)
    let b := NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x v)
    flatWavefrontPlatonicMetric x u v =
      a 0 * b 0 + a 1 * b 1 + (x.1 1) ^ 2 * (a 2 * b 3 + a 3 * b 2 - a 3 * b 3) := by
  simp only [flatWavefrontPlatonicMetric, platonicMetricOn_apply,
    platonicCovMetric_flatWavefront x.2, flatWavefrontMetricMatrix_def, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring

/-- **Lorentzian signature `(+, +, +, -)`** of `flatWavefrontMetricMatrix` on
`flatWavefrontDomain`: signature `2`, positive index `3`, and negative index `1`. -/
theorem signature_flatWavefront {q : EuclideanSpace ℝ (Fin 4)} (hq : q ∈ flatWavefrontDomain) :
    Matrix.signature (flatWavefrontMetricMatrix q) = 2 ∧
      _root_.sigPos (flatWavefrontMetricMatrix q).toQuadraticForm' = 3 ∧
      _root_.sigNeg (flatWavefrontMetricMatrix q).toQuadraticForm' = 1 := by
  have hz : q 1 ≠ 0 := hq; let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let P : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, (q 1)⁻¹, (q 1)⁻¹; 0, 0, 0, (q 1)⁻¹]
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![(q 1)⁻¹, (q 1)⁻¹; 0, (q 1)⁻¹]
  have hsub : P.submatrix e e = Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 D := by
    ext a b; rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;> rfl
  have hPdet : P.det = ((q 1) ^ 2)⁻¹ := by
    rw [← Matrix.det_submatrix_equiv_self e P, hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
      one_mul, Matrix.det_fin_two]
    simp only [D, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hPunit : IsUnit P.det := hPdet ▸ (inv_ne_zero (pow_ne_zero 2 hz)).isUnit
  let d : Fin 4 → ℝ := ![1, 1, 1, -1]
  have hdiag : P * flatWavefrontMetricMatrix q * Pᵀ = Matrix.diagonal d := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, d, flatWavefrontMetricMatrix_def,
      Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp [hz]
  have heq : (P * flatWavefrontMetricMatrix q * Pᵀ).toQuadraticForm'.Equivalent
      (flatWavefrontMetricMatrix q).toQuadraticForm' :=
    ⟨Matrix.isometryEquivCongr hPunit (flatWavefrontMetricMatrix q)⟩
  refine ⟨by rw [Matrix.signature_eq_of_congr_diagonal hPunit hdiag, Fin.sum_univ_four]
             norm_num [d], ?_, ?_⟩
  · rw [← heq.sigPos_eq, hdiag, Matrix.toQuadraticForm'_diagonal,
      QuadraticForm.sigPos_weightedSumSquares, show {i : Fin 4 | 0 < d i} =
        (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) from
        Set.ext fun i ↦ by fin_cases i <;> simp [d], Set.ncard_coe_finset]; decide
  · rw [← heq.sigNeg_eq, hdiag, Matrix.toQuadraticForm'_diagonal,
      QuadraticForm.sigNeg_weightedSumSquares, show {i : Fin 4 | d i < 0} =
        (({3} : Finset (Fin 4)) : Set (Fin 4)) from
        Set.ext fun i ↦ by fin_cases i <;> simp [d], Set.ncard_coe_finset]; decide

/-- The open parameter plane `{(y, z) ∈ ℝ² | z ≠ 0}` for each constant-`(u, t)` wave front. -/
def flatWavefrontSliceDomain : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | p 1 ≠ 0}
  is_open' := isOpen_ne_fun (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const
/-- Embedding of the wave front `(x¹, x²) ↦ (x¹, x², u₀, t₀)` into `flatWavefrontDomain`. -/
def flatWavefrontSlice (u₀ t₀ : ℝ) (p : flatWavefrontSliceDomain) : flatWavefrontDomain :=
  ⟨WithLp.toLp 2 ![p.1 0, p.1 1, u₀, t₀], p.2⟩
/-- Unfolding lemma for `flatWavefrontSlice`. -/
theorem flatWavefrontSlice_val (u₀ t₀ : ℝ) (p : flatWavefrontSliceDomain) :
    (flatWavefrontSlice u₀ t₀ p).1 = WithLp.toLp 2 ![p.1 0, p.1 1, u₀, t₀] := by rfl

private def fwSliceLin : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p ↦ WithLp.toLp 2 ![p 0, p 1, 0, 0]
    map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
    map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
private theorem fwSlice_comp (u₀ t₀ : ℝ) : (Subtype.val ∘ flatWavefrontSlice u₀ t₀) = fun p ↦
    fwSliceLin p.1 + (WithLp.toLp 2 ![0, 0, u₀, t₀] : EuclideanSpace ℝ (Fin 4)) := by
  ext p i; fin_cases i <;> simp [fwSliceLin, flatWavefrontSlice_val]

/-- Each constant-`(u₀, t₀)` wave-front embedding is `C^∞`. -/
theorem contMDiff_flatWavefrontSlice (u₀ t₀ : ℝ) : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (flatWavefrontSlice u₀ t₀) := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff, fwSlice_comp]
  exact ((fwSliceLin.contDiff.contMDiff.of_le le_top).comp
    (contMDiff_subtype_val.of_le le_top)).add contMDiff_const

/-- **Flat wave fronts**: pulling `flatWavefrontPlatonicMetric` back along the slice
`(y, z) ↦ (y, z, u₀, t₀)` recovers the flat Euclidean metric `(dy)² + (dz)²`. -/
theorem flatWavefrontSlice_pullback_eq_euclidean (u₀ t₀ : ℝ) (x : flatWavefrontSliceDomain)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
    flatWavefrontPlatonicMetric (flatWavefrontSlice u₀ t₀ x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (flatWavefrontSlice u₀ t₀) x v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (flatWavefrontSlice u₀ t₀) x w) =
      inner ℝ (NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x v))
        (NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x w)) := by
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4) :=
    fun p ↦ fwSliceLin p + WithLp.toLp 2 ![0, 0, u₀, t₀]
  have hval (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :
      fwModelEquiv (flatWavefrontSlice u₀ t₀ x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (flatWavefrontSlice u₀ t₀) x u) = fwSliceLin
        (NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x u)) := by
    calc fwModelEquiv (flatWavefrontSlice u₀ t₀ x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (flatWavefrontSlice u₀ t₀) x u)
        = (d% (Subtype.val ∘ flatWavefrontSlice u₀ t₀) x) u := by
          rw [mvfderiv_comp_apply x (fwSub_md (U := flatWavefrontDomain) _)
              (((contMDiff_flatWavefrontSlice u₀ t₀) x).mdifferentiableAt (by simp)),
            mvfderiv_apply_eq_mfderiv_apply, TauCeti.Manifold.mfderiv_subtype_val,
            ContinuousLinearEquiv.coe_coe, fwModelEquiv_apply, NormedSpace.fromTangentSpace_apply]
      _ = (d% (g ∘ (Subtype.val : flatWavefrontSliceDomain → EuclideanSpace ℝ (Fin 2))) x) u := by
          rw [show (Subtype.val ∘ flatWavefrontSlice u₀ t₀) = g ∘ Subtype.val from
            fwSlice_comp u₀ t₀]
      _ = fwSliceLin (NormedSpace.fromTangentSpace x.1
            (TauCeti.Manifold.tangentSpaceOpenEquiv x u)) := by
          rw [mvfderiv_comp_apply x
              (fwSliceLin.hasFDerivAt.add_const _).differentiableAt.mdifferentiableAt
              (fwSub_md (U := flatWavefrontSliceDomain) x), mvfderiv_eq_fderiv,
            ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
            (fwSliceLin.hasFDerivAt.add_const _).fderiv]
  rw [flatWavefrontPlatonicMetric_eval]
  simp only [← fwModelEquiv_apply, hval, fwSliceLin, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]; ring

/-! ### 2. Levi-Civita connection, Riemann/Ricci curvature, non-Einstein & Kundt properties -/

private def fwConstField (v : EuclideanSpace ℝ (Fin 4)) (x : flatWavefrontDomain) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x := (fwModelEquiv x).symm v
/-- The `i`-th coordinate vector field `∂_{q^i}` on `flatWavefrontDomain`. -/
def fwCoordField (i : Fin 4) :
    Π x : flatWavefrontDomain, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  fwConstField (EuclideanSpace.single i (1 : ℝ))
private theorem fwCoordField_apply (i : Fin 4) (x : flatWavefrontDomain) :
    fwModelEquiv x (fwCoordField i x) = EuclideanSpace.single i (1 : ℝ) :=
  (fwModelEquiv x).apply_symm_apply _
/-- `fwCoordField 2` coincides with `platonicDu flatWavefrontDomain`. -/
theorem fwCoordField_two_eq : fwCoordField 2 = platonicDu flatWavefrontDomain := by
  funext x; apply (fwModelEquiv x).injective; rw [fwCoordField_apply, fwModelEquiv_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply, fromTangentSpace_platonicDu]
/-- `fwCoordField 3` coincides with `platonicDt flatWavefrontDomain`. -/
theorem fwCoordField_three_eq : fwCoordField 3 = platonicDt flatWavefrontDomain := by
  funext x; apply (fwModelEquiv x).injective; rw [fwCoordField_apply, fwModelEquiv_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply, fromTangentSpace_platonicDt]

private def fwBasis (x : flatWavefrontDomain) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :=
  (PiLp.basisFun 2 ℝ (Fin 4)).map (fwModelEquiv x).symm.toLinearEquiv
private theorem fwBasis_apply (x : flatWavefrontDomain) (i : Fin 4) :
    fwBasis x i = fwCoordField i x := by
  apply (fwModelEquiv x).injective; rw [fwCoordField_apply, fwBasis, Module.Basis.map_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, (fwModelEquiv x).apply_symm_apply]
  ext m; simp [PiLp.basisFun_apply, PiLp.single_apply]
private theorem fwBasis_repr (x : flatWavefrontDomain)
    (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) (i : Fin 4) :
    (fwBasis x).repr w i = fwModelEquiv x w i := by rfl
private theorem fwTangent_expand (x : flatWavefrontDomain)
    (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    w = ∑ k : Fin 4, fwModelEquiv x w k • fwCoordField k x := by
  apply (fwModelEquiv x).injective; rw [map_sum]; ext m
  simp [map_smul, fwCoordField_apply, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]

private theorem mpullback_fwConstField (v : EuclideanSpace ℝ (Fin 4)) :
    mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : flatWavefrontDomain → EuclideanSpace ℝ (Fin 4))
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ (NormedSpace.fromTangentSpace y).symm v) =
        fwConstField v := by
  funext x; rw [mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val,
    ContinuousLinearMap.inverse_equiv]; rfl
private theorem contMDiff_fwCoordField (i : Fin 4) : CMDiff ∞ (T% (fwCoordField i)) := by
  rw [fwCoordField, ← mpullback_fwConstField]
  exact ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const).mpullback_vectorField
    (contMDiff_subtype_val.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top))
    (fun x ↦ ⟨TauCeti.Manifold.tangentSpaceOpenEquiv x,
      (TauCeti.Manifold.mfderiv_subtype_val x).symm⟩) (by simp)
private theorem mlieBracket_fwCoordField (i j : Fin 4) (x : flatWavefrontDomain) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fwCoordField i) (fwCoordField j) x = 0 := by
  rw [fwCoordField, fwCoordField, ← mpullback_fwConstField, ← mpullback_fwConstField]
  let u := EuclideanSpace.single i (1 : ℝ); let v := EuclideanSpace.single j (1 : ℝ)
  have hm := mpullback_mlieBracket (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
    (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
    (f := (Subtype.val : flatWavefrontDomain → EuclideanSpace ℝ (Fin 4)))
    (V := fun y : EuclideanSpace ℝ (Fin 4) ↦ (NormedSpace.fromTangentSpace y).symm u)
    (W := fun y : EuclideanSpace ℝ (Fin 4) ↦ (NormedSpace.fromTangentSpace y).symm v)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2 contDiffAt_const).mdifferentiableAt
      one_ne_zero)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2 contDiffAt_const).mdifferentiableAt
      one_ne_zero)
    (contMDiff_subtype_val.of_le (show (2 : ℕ∞ω) ≤ ω from le_top) x) (by simp)
  rw [← hm, mpullback_apply,
    show (fun y : EuclideanSpace ℝ (Fin 4) ↦ (NormedSpace.fromTangentSpace y).symm u) =
      fun _ ↦ u from funext fun y ↦ NormedSpace.fromTangentSpace_symm_apply y u,
    show (fun y : EuclideanSpace ℝ (Fin 4) ↦ (NormedSpace.fromTangentSpace y).symm v) =
      fun _ ↦ v from funext fun y ↦ NormedSpace.fromTangentSpace_symm_apply y v,
    mlieBracket_const_model_space, map_zero]

private theorem flatWavefrontMetric_pair (x : flatWavefrontDomain) (a b : Fin 4) :
    flatWavefrontPlatonicMetric x (fwCoordField a x) (fwCoordField b x) =
      flatWavefrontMetricMatrix x.1 a b := by
  simp only [flatWavefrontPlatonicMetric, platonicMetricOn_apply,
    platonicCovMetric_flatWavefront x.2, ← fwModelEquiv_apply, fwCoordField_apply]
  fin_cases a <;> fin_cases b <;> simp
private theorem flatWavefrontMetricMatrix_fun (a b : Fin 4) :
    (fun q : EuclideanSpace ℝ (Fin 4) ↦ flatWavefrontMetricMatrix q a b) =
      if (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) then fun _ ↦ 1
      else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then fun q ↦ (q 1) ^ 2
      else if a = 3 ∧ b = 3 then fun q ↦ -((q 1) ^ 2) else fun _ ↦ 0 := by
  fin_cases a <;> fin_cases b <;> ext q <;> simp [flatWavefrontMetricMatrix_def]
private theorem fderiv_coord1_apply (f : ℝ → ℝ) (df : ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) (hdf : HasDerivAt f df (q 1)) (c : Fin 4) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ f (y 1)) q
      (EuclideanSpace.single c (1 : ℝ)) = if c = 1 then df else 0 := by
  let p := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ f (y 1)) (df • p) q :=
    hdf.comp_hasFDerivAt q p.hasFDerivAt
  rw [hfd.fderiv, smul_apply, smul_eq_mul]; simp [p, PiLp.single_apply, eq_comm]
private theorem mvfderiv_flatWavefront_pair (x : flatWavefrontDomain) (a b c : Fin 4) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y : flatWavefrontDomain ↦
        flatWavefrontPlatonicMetric y (fwCoordField a y) (fwCoordField b y))
      x (fwCoordField c x) =
      (if c = 1 then if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 2 * x.1 1
        else if a = 3 ∧ b = 3 then -2 * x.1 1 else 0 else 0) := by
  have hq1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 4) ↦ (q 1) ^ 2) x.1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).differentiableAt.pow 2
  have hfd : DifferentiableAt ℝ (fun q ↦ flatWavefrontMetricMatrix q a b) x.1 := by
    rw [flatWavefrontMetricMatrix_fun]
    split_ifs <;> first | exact differentiableAt_const _ | exact hq1 | exact hq1.neg
  rw [show (fun y : flatWavefrontDomain ↦
        flatWavefrontPlatonicMetric y (fwCoordField a y) (fwCoordField b y)) =
      (fun q ↦ flatWavefrontMetricMatrix q a b) ∘ Subtype.val from
      funext fun y ↦ flatWavefrontMetric_pair y a b,
    mvfderiv_comp_apply x hfd.mdifferentiableAt (fwSub_md (U := flatWavefrontDomain) x),
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, mvfderiv_eq_fderiv]
  change fderiv ℝ (fun q ↦ flatWavefrontMetricMatrix q a b) x.1
    (fwModelEquiv x (fwCoordField c x)) = _
  rw [fwCoordField_apply, flatWavefrontMetricMatrix_fun]
  have h2 : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1 ^ 2) x.1
      (EuclideanSpace.single c 1) = if c = 1 then 2 * x.1 1 else 0 := by
    simpa using fderiv_coord1_apply (fun z : ℝ ↦ z ^ 2) (2 * x.1 1) x.1
      (by simpa using hasDerivAt_pow 2 (x.1 1)) c
  by_cases h1 : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1)
  · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  by_cases h2m : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2); · simp [h1, h2m, h2]
  by_cases h3 : a = 3 ∧ b = 3
  · rw [show (if (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) then fun _ ↦ (1 : ℝ)
        else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then fun q : EuclideanSpace ℝ (Fin 4) ↦ (q 1) ^ 2
        else if a = 3 ∧ b = 3 then fun q : EuclideanSpace ℝ (Fin 4) ↦ -((q 1) ^ 2) else fun _ ↦ 0) =
        -(fun q : EuclideanSpace ℝ (Fin 4) ↦ (q 1) ^ 2) from by ext q; simp [h3]]
    rw [fderiv_neg, neg_apply, h2]; by_cases hc : c = 1 <;> simp [hc, h3]
  simp [h1, h2m, h3]

/-- Explicit coordinate Levi-Civita connection expression `∇_{e_i} e_j` of Subsection 6.1. -/
def fwChristoffel (x : flatWavefrontDomain) (i j : Fin 4) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (x.1 1)⁻¹ • fwCoordField 2 x
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then (x.1 1)⁻¹ • fwCoordField 3 x
  else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -(x.1 1) • fwCoordField 1 x
  else if i = 3 ∧ j = 3 then (x.1 1) • fwCoordField 1 x else 0

/-- **Exact Levi-Civita connection** `∇_{e_i} e_j` on `flatWavefrontDomain`. -/
theorem leviCivitaConnection_flatWavefront_const (x : flatWavefrontDomain) (i j : Fin 4) :
    flatWavefrontPlatonicMetric.leviCivitaConnection (fwCoordField j) x (fwCoordField i x) =
      fwChristoffel x i j := by
  set g := flatWavefrontPlatonicMetric
  refine sub_eq_zero.mp ((g.nondegenerate x).1 _ fun w ↦ ?_)
  rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply]; refine sub_eq_zero.mpr ?_
  conv_lhs => rw [fwTangent_expand x w]
  conv_rhs => rw [fwTangent_expand x w]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (fwModelEquiv x w k * ·) ?_
  refine (mul_left_cancel₀ (two_ne_zero (α := ℝ))) ?_
  have hk := g.two_apply_leviCivitaConnection_eq_koszul
    ((contMDiff_fwCoordField i x).mdifferentiableAt (by simp))
    ((contMDiff_fwCoordField j x).mdifferentiableAt (by simp))
    ((contMDiff_fwCoordField k x).mdifferentiableAt (by simp)) (x := x)
  rw [g.koszul_apply, mlieBracket_fwCoordField, mlieBracket_fwCoordField,
    mlieBracket_fwCoordField, mvfderiv_flatWavefront_pair, mvfderiv_flatWavefront_pair,
    mvfderiv_flatWavefront_pair] at hk
  simp only [map_zero] at hk
  rw [hk]; have hz : x.1 1 ≠ 0 := x.2; dsimp [g, fwChristoffel]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [flatWavefrontMetric_pair, flatWavefrontMetricMatrix_def] <;> field_simp [hz]

private theorem cov_coord1_fun_smul {f : ℝ → ℝ} {df : ℝ} (m : Fin 4)
    (x : flatWavefrontDomain) (i : Fin 4) (hcd : ContDiffAt ℝ ∞ f (x.1 1))
    (hdf : HasDerivAt f df (x.1 1)) : flatWavefrontPlatonicMetric.leviCivitaConnection
      (fun y : flatWavefrontDomain ↦ f (y.1 1) • fwCoordField m y) x (fwCoordField i x) =
      (if i = 1 then df else 0) • fwCoordField m x + f (x.1 1) • fwChristoffel x i m := by
  have hsub := (contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (n := ω) x).of_le
    (show (∞ : ℕ∞ω) ≤ ω from le_top)
  have hf_cd : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 4) ↦ f (q 1)) x.1 :=
    hcd.comp x.1 (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffAt
  have hf_md : MDiffAt (fun y : flatWavefrontDomain ↦ f (y.1 1)) x :=
    (hf_cd.contMDiffAt.comp x hsub).mdifferentiableAt (by simp)
  have hleib :=
    flatWavefrontPlatonicMetric.leviCivitaConnection.covariantDerivative_smul_section_apply
      hf_md ((contMDiff_fwCoordField m x).mdifferentiableAt (by simp)) (fwCoordField i x)
  rw [leviCivitaConnection_flatWavefront_const] at hleib
  have hderiv : d% (fun y : flatWavefrontDomain ↦ f (y.1 1)) x (fwCoordField i x) =
      if i = 1 then df else 0 := by
    rw [show (fun y : flatWavefrontDomain ↦ f (y.1 1)) =
        (fun q : EuclideanSpace ℝ (Fin 4) ↦ f (q 1)) ∘ Subtype.val from rfl,
      mvfderiv_comp_apply x (hf_cd.differentiableAt (by simp)).mdifferentiableAt
        (fwSub_md (U := flatWavefrontDomain) x), TauCeti.Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe, mvfderiv_eq_fderiv]
    change fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 4) ↦ f (q 1)) x.1
      (fwModelEquiv x (fwCoordField i x)) = _
    rw [fwCoordField_apply, fderiv_coord1_apply f df x.1 hdf i]
  rw [hderiv, add_comm] at hleib; exact hleib

private theorem cov_fwChristoffel_coord (x : flatWavefrontDomain) (i j k : Fin 4) :
    flatWavefrontPlatonicMetric.leviCivitaConnection (fun y ↦ fwChristoffel y j k) x
        (fwCoordField i x) = match j, k with
      | 1, 2 | 2, 1 => (if i = 1 then -((x.1 1) ^ 2)⁻¹ else 0) • fwCoordField 2 x +
          (x.1 1)⁻¹ • fwChristoffel x i 2
      | 1, 3 | 3, 1 => (if i = 1 then -((x.1 1) ^ 2)⁻¹ else 0) • fwCoordField 3 x +
          (x.1 1)⁻¹ • fwChristoffel x i 3
      | 2, 3 | 3, 2 => (if i = 1 then (-1 : ℝ) else 0) • fwCoordField 1 x +
          (-x.1 1) • fwChristoffel x i 1
      | 3, 3 => (if i = 1 then (1 : ℝ) else 0) • fwCoordField 1 x +
          (x.1 1) • fwChristoffel x i 1
      | _, _ => 0 := by
  have hinv_cd : ContDiffAt ℝ ∞ (fun z : ℝ ↦ z⁻¹) (x.1 1) := contDiffAt_id.inv x.2
  have hz (a b : Fin 4) (h0 : ∀ y : flatWavefrontDomain, fwChristoffel y a b = 0) :
      flatWavefrontPlatonicMetric.leviCivitaConnection (fun y ↦ fwChristoffel y a b) x
        (fwCoordField i x) = 0 := by
    rw [show (fun y ↦ fwChristoffel y a b) = 0 from funext h0, CovariantDerivative.zero,
      Pi.zero_apply, zero_apply]
  have hc (a b m : Fin 4) (f : ℝ → ℝ) (df : ℝ)
      (h : ∀ y : flatWavefrontDomain, fwChristoffel y a b = f (y.1 1) • fwCoordField m y)
      (hcd : ContDiffAt ℝ ∞ f (x.1 1)) (hdf : HasDerivAt f df (x.1 1)) :
      flatWavefrontPlatonicMetric.leviCivitaConnection (fun y ↦ fwChristoffel y a b) x
          (fwCoordField i x) =
        (if i = 1 then df else 0) • fwCoordField m x + f (x.1 1) • fwChristoffel x i m := by
    rw [show (fun y ↦ fwChristoffel y a b) = fun y ↦ f (y.1 1) • fwCoordField m y from
      funext h]
    exact cov_coord1_fun_smul m x i hcd hdf
  fin_cases j <;> fin_cases k <;> dsimp only
  all_goals first
    | exact hz _ _ (by simp [fwChristoffel])
    | exact hc _ _ 2 _ _ (fun _ ↦ by simp [fwChristoffel]) hinv_cd (hasDerivAt_inv x.2)
    | exact hc _ _ 3 _ _ (fun _ ↦ by simp [fwChristoffel]) hinv_cd (hasDerivAt_inv x.2)
    | exact hc _ _ 1 _ _ (fun _ ↦ by simp [fwChristoffel]) contDiffAt_id.neg
        (hasDerivAt_id _).neg
    | exact hc _ _ 1 _ _ (fun _ ↦ by simp [fwChristoffel]) contDiffAt_id (hasDerivAt_id _)

private theorem fwModelEquiv_fwChristoffel (x : flatWavefrontDomain) (i j k : Fin 4) :
    fwModelEquiv x (fwChristoffel x i j) k =
      if ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) ∧ k = 2 then (x.1 1)⁻¹
      else if ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) ∧ k = 3 then (x.1 1)⁻¹
      else if ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) ∧ k = 1 then -x.1 1
      else if (i = 3 ∧ j = 3) ∧ k = 1 then x.1 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [fwChristoffel, fwCoordField_apply]

/-- Explicit Riemann curvature tensor `R(e_i, e_j) e_k` on `flatWavefrontDomain`. -/
def fwCurvature (x : flatWavefrontDomain) (i j k : Fin 4) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  if i = 2 ∧ j = 3 ∧ k = 2 then -(fwCoordField 2 x)
  else if i = 2 ∧ j = 3 ∧ k = 3 then fwCoordField 2 x + fwCoordField 3 x
  else if i = 3 ∧ j = 2 ∧ k = 2 then fwCoordField 2 x
  else if i = 3 ∧ j = 2 ∧ k = 3 then -(fwCoordField 2 x + fwCoordField 3 x) else 0

/-- **Exact Riemann curvature tensor** `R(e_i, e_j) e_k` on `flatWavefrontDomain`. -/
theorem curvatureTensor_flatWavefront_const (x : flatWavefrontDomain) (i j k : Fin 4) :
    flatWavefrontPlatonicMetric.leviCivitaConnection.curvatureTensor x
        (fwCoordField i x) (fwCoordField j x) (fwCoordField k x) = fwCurvature x i j k := by
  let cov := flatWavefrontPlatonicMetric.leviCivitaConnection
  rw [cov.curvatureTensor_apply x (contMDiff_fwCoordField i) (contMDiff_fwCoordField j)
      (contMDiff_fwCoordField k), cov.curvatureOperator_apply, mlieBracket_fwCoordField,
    map_zero, sub_zero,
    show (fun y ↦ cov (fwCoordField k) y (fwCoordField j y)) = fun y ↦ fwChristoffel y j k from
      funext fun y ↦ leviCivitaConnection_flatWavefront_const y j k,
    show (fun y ↦ cov (fwCoordField k) y (fwCoordField i y)) = fun y ↦ fwChristoffel y i k from
      funext fun y ↦ leviCivitaConnection_flatWavefront_const y i k,
    cov_fwChristoffel_coord, cov_fwChristoffel_coord]
  have hz : x.1 1 ≠ 0 := x.2; apply (fwModelEquiv x).injective; ext m
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.reduceFinMk, map_sub, map_add, map_smul, map_neg, map_zero, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul,
      fwCoordField_apply, fwModelEquiv_fwChristoffel, fwCurvature, Fin.reduceEq, ite_false,
      ite_true, false_and, true_and, and_self, and_false, and_true, or_self, or_false, or_true,
      sub_zero, zero_sub, zero_mul, zero_add, sub_self] <;>
    fin_cases m <;> simp <;> field_simp [hz] <;> ring

/-- **Exact Ricci tensor** `Ric(e_j, e_k)` on `flatWavefrontDomain`. -/
theorem ricciTensor_flatWavefront_const (x : flatWavefrontDomain) (j k : Fin 4) :
    flatWavefrontPlatonicMetric.leviCivitaConnection.ricciTensor x
        (fwCoordField j x) (fwCoordField k x) =
      if (j = 2 ∧ k = 3) ∨ (j = 3 ∧ k = 2) then -1 else if j = 3 ∧ k = 3 then 1 else 0 := by
  rw [flatWavefrontPlatonicMetric.leviCivitaConnection.ricciTensor_eq_sum x (fwBasis x),
    Fin.sum_univ_four]
  simp_rw [fwBasis_apply, curvatureTensor_flatWavefront_const, fwBasis_repr]
  fin_cases j <;> fin_cases k <;> simp [fwCurvature, fwCoordField_apply, map_add, map_neg]

/-- **Ricci scalar** `R(x) = -2 / (x²)²` of the Subsection 6.1 spacetime. -/
theorem scalarCurvature_flatWavefront (x : flatWavefrontDomain) :
    flatWavefrontPlatonicMetric.scalarCurvature
        flatWavefrontPlatonicMetric.leviCivitaConnection x = -2 / (x.1 1) ^ 2 := by
  let g := flatWavefrontPlatonicMetric; let z2 := (x.1 1) ^ 2
  have hz2 : z2 ≠ 0 := pow_ne_zero 2 x.2
  let d : Fin 4 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
    ![fwCoordField 0 x, fwCoordField 1 x, z2⁻¹ • (fwCoordField 2 x + fwCoordField 3 x),
      z2⁻¹ • fwCoordField 2 x]
  have hd (i j : Fin 4) : (g x).toBilinForm (fwBasis x i) (d j) = if i = j then 1 else 0 := by
    rw [ContinuousLinearMap.toBilinForm_apply, fwBasis_apply]
    fin_cases i <;> fin_cases j <;> simp [g, d, map_add, map_smul, flatWavefrontMetric_pair,
      flatWavefrontMetricMatrix_def, z2, hz2]
  rw [g.scalarCurvature_def, LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm x)
    (g.nondegenerate x) _ (fwBasis x) d hd, Fin.sum_univ_four]
  simp only [fwBasis_apply, d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, map_smul, map_add, smul_eq_mul,
    ricciTensor_flatWavefront_const]
  dsimp [z2]; norm_num; field_simp [x.2]; ring

/-- Non-constancy of the Ricci scalar on `flatWavefrontDomain`. -/
theorem scalarCurvature_flatWavefront_nonconstant :
    ∃ x₁ x₂ : flatWavefrontDomain,
      flatWavefrontPlatonicMetric.scalarCurvature
          flatWavefrontPlatonicMetric.leviCivitaConnection x₁ ≠
        flatWavefrontPlatonicMetric.scalarCurvature
          flatWavefrontPlatonicMetric.leviCivitaConnection x₂ := by
  refine ⟨⟨EuclideanSpace.single 1 1, by simp⟩, ⟨EuclideanSpace.single 1 2, by simp⟩, ?_⟩
  rw [scalarCurvature_flatWavefront, scalarCurvature_flatWavefront]; simp; norm_num

/-- **Non-Einstein theorem**: `flatWavefrontPlatonicMetric` is not an Einstein manifold. -/
theorem not_isEinstein_flatWavefront : ¬flatWavefrontPlatonicMetric.IsEinstein := by
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.isEinstein_iff]; rintro ⟨c, hc⟩
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.isEinsteinWith_iff] at hc
  let x₀ : flatWavefrontDomain := ⟨EuclideanSpace.single 1 1, by simp⟩
  have h00 := congrArg (fun B : LinearMap.BilinForm ℝ _ ↦
    B (fwCoordField 0 x₀) (fwCoordField 0 x₀)) (hc x₀)
  simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul,
    ricciTensor_flatWavefront_const, flatWavefrontMetric_pair, flatWavefrontMetricMatrix_def,
    Matrix.of_apply, Matrix.cons_val_zero, mul_one] at h00
  norm_num at h00
  have h33 := congrArg (fun B : LinearMap.BilinForm ℝ _ ↦
    B (fwCoordField 3 x₀) (fwCoordField 3 x₀)) (hc x₀)
  simp only [← h00, zero_smul, LinearMap.zero_apply, ricciTensor_flatWavefront_const] at h33
  norm_num at h33

/-- **Kundt-class and Bargmann–Eisenhart conformal properties** of `∂_u` on
`flatWavefrontDomain`: null, Killing, geodesic, expansion-free, shear/twist-free orthogonal
optical tensor, non-parallel (`∇ ∂_u ≠ 0`), and conformally related to `platonicBargmannMetricOn`.
-/
theorem kundt_flatWavefront_du :
    let g := flatWavefrontPlatonicMetric; let cov := g.leviCivitaConnection
    let du := platonicDu flatWavefrontDomain
    (∀ x, g x (du x) (du x) = 0) ∧ g.IsKillingField cov du ∧ (∀ x, cov du x (du x) = 0) ∧
    (∀ x, TauCeti.Manifold.divVec cov du x = 0) ∧
    (∀ x u v, g x u (du x) = 0 → g x v (du x) = 0 → g x (cov du x u) v = 0) ∧
    (∀ x, cov du x ≠ 0) ∧
    TauCeti.Manifold.ContMDiffNondegenerateMetric.AreConformallyRelated g
      (platonicBargmannMetricOn flatWavefrontDomain (fun _ ↦ 0) flatWavefrontV₂
        (fun _ _ ↦ contDiffAt_const)
        (fun _ hq ↦ contDiffAt_flatWavefrontV₂ ((mem_flatWavefrontDomain_iff _).1 hq))
        (fun _ hq ↦ platonicConformalFactor_flatWavefront_pos hq)) := by
  let g := flatWavefrontPlatonicMetric
  let cov := g.leviCivitaConnection; let du := platonicDu flatWavefrontDomain
  have hkill : g.IsKillingField cov du := isKillingField_platonicDu flatWavefrontDomain
    (fun _ ↦ 0) flatWavefrontV₂ (fun _ ↦ 0) (fun _ ↦ 0) _ _ _ _ _
  have hgeod (x : flatWavefrontDomain) : cov du x (du x) = 0 := by
    dsimp [du, cov, g]; rw [← fwCoordField_two_eq, leviCivitaConnection_flatWavefront_const]
    simp [fwChristoffel]
  have hopt (x) (u v) (hu : g x u (du x) = 0) (hv : g x v (du x) = 0) :
      g x (cov du x u) v = 0 := by
    have hu3 : fwModelEquiv x u 3 = 0 := by
      have hgu : g x u (du x) = (x.1 1) ^ 2 * fwModelEquiv x u 3 := by
        dsimp [du]; rw [← fwCoordField_two_eq]
        simp only [g, flatWavefrontPlatonicMetric_eval, ← fwModelEquiv_apply, fwCoordField_apply,
          PiLp.single_apply, Fin.reduceEq, ite_false, ite_true]; ring
      rw [hgu] at hu; exact (mul_eq_zero.mp hu).resolve_left (pow_ne_zero 2 x.2)
    have hcov_u : cov du x u = (fwModelEquiv x u 1 * (x.1 1)⁻¹) • fwCoordField 2 x := by
      dsimp [du, cov, g]; conv_lhs => rw [fwTangent_expand x u]
      rw [map_sum, Fin.sum_univ_four, ← fwCoordField_two_eq]
      simp only [map_smul, leviCivitaConnection_flatWavefront_const]
      simp [fwChristoffel, hu3, smul_smul]
    rw [hcov_u, map_smul, smul_apply, smul_eq_mul, g.apply_comm, fwCoordField_two_eq, hv,
      mul_zero]
  have hnonpar (x) : cov du x ≠ 0 := fun hzero ↦ by
    have h1 := congrArg (fun L ↦ fwModelEquiv x (L (fwCoordField 1 x)) 2) hzero
    rw [zero_apply, map_zero, PiLp.zero_apply] at h1
    have hval : cov du x (fwCoordField 1 x) = (x.1 1)⁻¹ • fwCoordField 2 x := by
      dsimp [du, cov, g]; rw [← fwCoordField_two_eq, leviCivitaConnection_flatWavefront_const]
      simp [fwChristoffel]
    rw [hval, map_smul, fwCoordField_apply, PiLp.smul_apply, PiLp.single_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), smul_eq_mul, mul_one] at h1
    exact inv_ne_zero x.2 h1
  exact ⟨fun x ↦ (isNullAt_platonicDu_iff flatWavefrontDomain (fun _ ↦ 0) flatWavefrontV₂
      (fun _ ↦ 0) (fun _ ↦ 0) _ _ _ _ _ x).2 ⟨rfl, rfl⟩,
    hkill, hgeod, fun x ↦ hkill.divVec_eq_zero x, hopt, hnonpar,
    areConformallyRelated_platonicMetric_bargmann flatWavefrontDomain
      (fun _ ↦ 0) flatWavefrontV₂ (fun _ _ ↦ contDiffAt_const)
      (fun _ hq ↦ contDiffAt_flatWavefrontV₂ ((mem_flatWavefrontDomain_iff _).1 hq))
      (fun _ hq ↦ platonicConformalFactor_flatWavefront_pos hq)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ contDiffAt_const)
      (fun _ _ ↦ ⟨rfl, rfl⟩)⟩

/-! ### 3. Integrable Hamiltonians, HJ separation, and nonrelativistic projection -/

/-- The four commuting Hamiltonians `H₁, H₂, H₃, H₄` of Subsection 6.1. -/
def flatWavefrontHamiltonians (x : PhaseSpace 4) : Fin 4 → ℝ :=
  platonicHamiltonians (fun _ ↦ 0) flatWavefrontV₂ (fun _ ↦ 0) (fun _ ↦ 0) x
/-- Unfolding lemma for `flatWavefrontHamiltonians`. -/
theorem flatWavefrontHamiltonians_def : flatWavefrontHamiltonians =
    platonicHamiltonians (fun _ ↦ 0) flatWavefrontV₂ (fun _ ↦ 0) (fun _ ↦ 0) := by rfl
/-- Explicit formula for `H₁ = (1/2)(p₁² + p₂²) + (x²)⁻² ((1/2) p_u² + p_t p_u)`. -/
theorem flatWavefrontHamiltonians_zero (x : PhaseSpace 4) : flatWavefrontHamiltonians x 0 =
    (1 / 2 : ℝ) * ((x.2 0) ^ 2 + (x.2 1) ^ 2) +
      ((x.1 1) ^ 2)⁻¹ * ((1 / 2 : ℝ) * (x.2 2) ^ 2 + x.2 3 * x.2 2) := by
  simp [flatWavefrontHamiltonians_def, platonicHamiltonians_zero, flatWavefrontV₂_apply]
/-- Explicit formula for `H₂ = (1/2) p₁²`. -/
theorem flatWavefrontHamiltonians_one (x : PhaseSpace 4) :
    flatWavefrontHamiltonians x 1 = (1 / 2 : ℝ) * (x.2 0) ^ 2 := by
  simp [flatWavefrontHamiltonians_def, platonicHamiltonians_one]
/-- Explicit formula for `H₃ = (1/2) p_u² + p_t p_u`. -/
theorem flatWavefrontHamiltonians_two (x : PhaseSpace 4) :
    flatWavefrontHamiltonians x 2 = (1 / 2 : ℝ) * (x.2 2) ^ 2 + x.2 3 * x.2 2 :=
  platonicHamiltonians_two _ _ _ _ x
/-- Explicit formula for `H₄ = (1/2) p_t²`. -/
theorem flatWavefrontHamiltonians_three (x : PhaseSpace 4) :
    flatWavefrontHamiltonians x 3 = (1 / 2 : ℝ) * (x.2 3) ^ 2 :=
  platonicHamiltonians_three _ _ _ _ x

/-- Mutual involution `{H_a, H_b} = 0` of `flatWavefrontHamiltonians` on `x.1 1 ≠ 0`. -/
theorem poissonBracket_flatWavefrontHamiltonians_eq_zero {x : PhaseSpace 4}
    (hx : x.1 ∈ flatWavefrontDomain) (a b : Fin 4) :
    (stdOmega 4).poissonBracket (fun y ↦ flatWavefrontHamiltonians y a)
        (fun y ↦ flatWavefrontHamiltonians y b) x = 0 ∧
      (paperOmega 4).poissonBracket (fun y ↦ flatWavefrontHamiltonians y a)
        (fun y ↦ flatWavefrontHamiltonians y b) x = 0 :=
  poissonBracket_platonicHamiltonians_eq_zero (differentiableAt_const (0 : ℝ))
    ((contDiffAt_flatWavefrontV₂ hx).differentiableAt (by simp))
    (differentiableAt_const (0 : ℝ)) (differentiableAt_const (0 : ℝ)) a b

/-- Hamilton–Jacobi separation equivalence for `flatWavefrontHamiltonians`. -/
theorem hamiltonJacobi_flatWavefront_iff_separation
    (W : EuclideanSpace ℝ (Fin 4) → ℝ) (q : EuclideanSpace ℝ (Fin 4)) (h : Fin 4 → ℝ) :
    flatWavefrontHamiltonians (q, gradient W q) = h ↔
      ((1 / 2 : ℝ) * (gradient W q 0) ^ 2 - h 1 = 0) ∧
      ((1 / 2 : ℝ) * (gradient W q 1) ^ 2 - h 0 + h 1 + ((q 1) ^ 2)⁻¹ * h 2 = 0) ∧
      ((1 / 2 : ℝ) * (gradient W q 2) ^ 2 + gradient W q 2 * gradient W q 3 - h 2 = 0) ∧
      ((1 / 2 : ℝ) * (gradient W q 3) ^ 2 - h 3 = 0) := by
  simpa [flatWavefrontHamiltonians_def, flatWavefrontV₂_apply] using
    hamiltonJacobi_platonic_iff_separation (fun _ ↦ 0) flatWavefrontV₂ (fun _ ↦ 0)
      (fun _ ↦ 0) W q h

/-- The reduced 2D nonrelativistic Hamiltonian on `PhaseSpace 2` with potential
`((1/2) m² + E m) (x²)⁻²`. -/
def flatWavefrontReducedHamiltonian (m E : ℝ) (y : PhaseSpace 2) : ℝ :=
  (1 / 2 : ℝ) * ((y.2 0) ^ 2 + (y.2 1) ^ 2) + ((1 / 2 : ℝ) * m ^ 2 + E * m) * ((y.1 1) ^ 2)⁻¹
/-- Unfolding lemma for `flatWavefrontReducedHamiltonian`. -/
theorem flatWavefrontReducedHamiltonian_def (m E : ℝ) :
    flatWavefrontReducedHamiltonian m E = fun y : PhaseSpace 2 ↦
      (1 / 2 : ℝ) * ((y.2 0) ^ 2 + (y.2 1) ^ 2) +
        ((1 / 2 : ℝ) * m ^ 2 + E * m) * ((y.1 1) ^ 2)⁻¹ := by rfl
/-- Pointwise evaluation of `flatWavefrontReducedHamiltonian`. -/
@[simp] theorem flatWavefrontReducedHamiltonian_apply (m E : ℝ) (y : PhaseSpace 2) :
    flatWavefrontReducedHamiltonian m E y = (1 / 2 : ℝ) * ((y.2 0) ^ 2 + (y.2 1) ^ 2) +
      ((1 / 2 : ℝ) * m ^ 2 + E * m) * ((y.1 1) ^ 2)⁻¹ := by rfl

private theorem hamiltonianVectorField_stdOmega_apply' {n : ℕ} {F : PhaseSpace n → ℝ}
    {x : PhaseSpace n} (hF : DifferentiableAt ℝ F x) : (stdOmega n).hamiltonianVectorField F x =
      (WithLp.toLp 2 fun μ : Fin n ↦ pderivP μ F x,
        -WithLp.toLp 2 fun μ : Fin n ↦ pderivQ μ F x) := by
  have hcop : HasFDerivAt F ((innerSL ℝ (WithLp.toLp 2 fun μ : Fin n ↦ pderivQ μ F x)).coprod
        (innerSL ℝ (WithLp.toLp 2 fun μ : Fin n ↦ pderivP μ F x))) x := by
    convert hF.hasFDerivAt using 1; refine ContinuousLinearMap.ext fun v ↦ ?_
    conv_rhs => rw [phaseSpace_eq_sum_basis v]
    rw [map_sum]; simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, map_add, map_smul, smul_eq_mul,
      Finset.sum_add_distrib, pderivQ_def, pderivP_def]
  rw [stdOmega_def, TauCeti.SymplecticForm.hamiltonianVectorField_constSmooth]
  exact TauCeti.stdSymplecticForm_hamiltonianVectorField hcop

private theorem lorSpatialIdx_two_eq (i : Fin 2) :
    lorSpatialIdx (n := 2) i = i.castSucc.castSucc := by
  have hsw : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have hc0 : (0 : Fin 4) = (0 : Fin 2).castSucc.castSucc := rfl
  fin_cases i
  · let q : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (lorSpatialIdx (n := 2) 0) 1
    have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 0)
      (platonicBargmannMatrix_submatrix_swap_eq id (fun _ ↦ 0) q)
    rw [Matrix.submatrix_apply, platonicBargmannMatrix_def, bargmannEisenhartMatrix_def, hsw]
      at h0
    conv_rhs at h0 => rw [hc0]
    simp only [Fin.lastCases_castSucc, platonicConformalFactor_apply, Matrix.of_apply,
      Matrix.cons_val_zero, lorBaseQ_apply, id_eq, add_zero, q, PiLp.single_apply, ite_true,
      one_smul, Matrix.one_apply_eq] at h0
    dsimp only; split_ifs at h0 with he <;> [exact he.symm; norm_num at h0]
  · let q : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (lorSpatialIdx (n := 2) 1) 1
    have h1 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M 0 0)
      (platonicBargmannMatrix_submatrix_swap_eq (fun _ ↦ 0) id q)
    rw [Matrix.submatrix_apply, platonicBargmannMatrix_def, bargmannEisenhartMatrix_def, hsw]
      at h1
    conv_rhs at h1 => rw [hc0]
    simp only [Fin.lastCases_castSucc, platonicConformalFactor_apply, Matrix.of_apply,
      Matrix.cons_val_zero, lorBaseQ_apply, id_eq, zero_add, q, PiLp.single_apply, ite_true,
      one_smul, Matrix.one_apply_eq] at h1
    dsimp only; split_ifs at h1 with he <;> [exact he.symm; norm_num at h1]

private theorem fderiv_phaseSpace_H1 (y : PhaseSpace 4) (hy : y.1 1 ≠ 0) :
    let H₁ : PhaseSpace 4 → ℝ := fun z ↦ flatWavefrontHamiltonians z 0
    let Lq1 : PhaseSpace 4 →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).comp (ContinuousLinearMap.fst ℝ _ _)
    let Lp : Fin 4 → PhaseSpace 4 →L[ℝ] ℝ := fun μ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) μ).comp (ContinuousLinearMap.snd ℝ _ _)
    let α := (1 / 2 : ℝ) * (y.2 2) ^ 2 + y.2 3 * y.2 2
    HasFDerivAt H₁ ((y.2 0) • Lp 0 + (y.2 1) • Lp 1 + (-2 * α / (y.1 1) ^ 3) • Lq1 +
      (((y.1 1) ^ 2)⁻¹ * (y.2 2 + y.2 3)) • Lp 2 + (((y.1 1) ^ 2)⁻¹ * y.2 2) • Lp 3) y := by
  intro H₁ Lq1 Lp α
  rw [show H₁ = fun z ↦ (1 / 2 : ℝ) * ((Lp 0 z) ^ 2 + (Lp 1 z) ^ 2) +
      ((Lq1 z) ^ 2)⁻¹ * ((1 / 2 : ℝ) * (Lp 2 z) ^ 2 + Lp 3 z * Lp 2 z) from
    funext flatWavefrontHamiltonians_zero]
  have hq1 : HasFDerivAt (fun z ↦ ((Lq1 z) ^ 2)⁻¹) ((-2 / (y.1 1) ^ 3) • Lq1) y :=
    ((hasDerivAt_inv (pow_ne_zero 2 hy)).comp_hasFDerivAt y (Lq1.hasFDerivAt.pow 2)).congr_fderiv
      (by refine ContinuousLinearMap.ext fun v ↦ ?_; simp [Lq1]; field_simp [hy])
  have hk : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ((Lp 0 z) ^ 2 + (Lp 1 z) ^ 2))
      ((y.2 0) • Lp 0 + (y.2 1) • Lp 1) y :=
    (((((Lp 0).hasFDerivAt.pow 2).add ((Lp 1).hasFDerivAt.pow 2)).const_mul
      (1 / 2 : ℝ))).congr_fderiv (by refine ContinuousLinearMap.ext fun v ↦ ?_; simp [Lp]; ring)
  have hc : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * (Lp 2 z) ^ 2 + Lp 3 z * Lp 2 z)
      ((y.2 2 + y.2 3) • Lp 2 + (y.2 2) • Lp 3) y :=
    ((((Lp 2).hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).add
      ((Lp 3).hasFDerivAt.mul (Lp 2).hasFDerivAt)).congr_fderiv
      (by refine ContinuousLinearMap.ext fun v ↦ ?_; simp [Lp]; ring)
  exact (hk.add (hq1.mul hc)).congr_fderiv
    (by refine ContinuousLinearMap.ext fun v ↦ ?_; simp [α, Lq1, Lp]; ring)

private theorem fderiv_phaseSpace_Hred (m E : ℝ) (y : PhaseSpace 2) (hy : y.1 1 ≠ 0) :
    let Lq1 : PhaseSpace 2 →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
    let Lp : Fin 2 → PhaseSpace 2 →L[ℝ] ℝ := fun k ↦
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp (ContinuousLinearMap.snd ℝ _ _)
    HasFDerivAt (flatWavefrontReducedHamiltonian m E) ((y.2 0) • Lp 0 + (y.2 1) • Lp 1 +
      (-2 * ((1 / 2 : ℝ) * m ^ 2 + E * m) / (y.1 1) ^ 3) • Lq1) y := by
  intro Lq1 Lp
  rw [show flatWavefrontReducedHamiltonian m E = fun z ↦
      (1 / 2 : ℝ) * ((Lp 0 z) ^ 2 + (Lp 1 z) ^ 2) +
        ((1 / 2 : ℝ) * m ^ 2 + E * m) * ((Lq1 z) ^ 2)⁻¹ from funext fun _ ↦ rfl]
  exact ((((((Lp 0).hasFDerivAt.pow 2).add ((Lp 1).hasFDerivAt.pow 2)).const_mul
    (1 / 2 : ℝ))).add (((hasDerivAt_inv (pow_ne_zero 2 hy)).comp_hasFDerivAt y
      (Lq1.hasFDerivAt.pow 2)).const_mul ((1 / 2 : ℝ) * m ^ 2 + E * m))).congr_fderiv
    (by refine ContinuousLinearMap.ext fun v ↦ ?_; simp [Lq1, Lp]; field_simp [hy])

/-- **Nonrelativistic Hamiltonian projection** (Subsection 6.1(ii)): along any Hamiltonian
integral curve `γ` of `H₁` remaining in `flatWavefrontDomain`, `p_u ≡ m` and `p_t ≡ E` are
constant and `lorBasePhase (γ s)` solves Hamilton's equations for
`flatWavefrontReducedHamiltonian m E`. -/
theorem flatWavefrontHamiltonianProjection {γ : ℝ → PhaseSpace 4}
    (hγ : IsMIntegralCurve γ
      ((stdOmega 4).hamiltonianVectorField (fun y ↦ flatWavefrontHamiltonians y 0)))
    (hdom : ∀ s, (γ s).1 ∈ flatWavefrontDomain) :
    let m := (γ 0).2 2; let E := (γ 0).2 3
    (∀ s, (γ s).2 2 = m) ∧ (∀ s, (γ s).2 3 = E) ∧ (∀ s (i : Fin 2),
      HasDerivAt (fun τ ↦ (lorBasePhase (γ τ)).1 i)
        (pderivP i (flatWavefrontReducedHamiltonian m E) (lorBasePhase (γ s))) s ∧
      HasDerivAt (fun τ ↦ (lorBasePhase (γ τ)).2 i)
        (-pderivQ i (flatWavefrontReducedHamiltonian m E) (lorBasePhase (γ s))) s) := by
  let H₁ : PhaseSpace 4 → ℝ := fun y ↦ flatWavefrontHamiltonians y 0
  have hH₁_fd (s) := fderiv_phaseSpace_H1 (γ s) (hdom s)
  have hode (s) : HasDerivAt γ ((stdOmega 4).hamiltonianVectorField H₁ (γ s)) s :=
    hasDerivWithinAt_univ.mp ((TauCeti.isMIntegralCurveOn_iff_isIntegralCurveOn.mp
      (hγ.isMIntegralCurveOn Set.univ)) s (Set.mem_univ s))
  have hQ (s μ) : HasDerivAt (fun τ ↦ (γ τ).1 μ) (pderivP μ H₁ (γ s)) s := by
    have hd := ((EuclideanSpace.proj (𝕜 := ℝ) μ).comp
      (ContinuousLinearMap.fst ℝ _ _)).hasFDerivAt.comp_hasDerivAt s (hode s)
    rwa [hamiltonianVectorField_stdOmega_apply' (hH₁_fd s).differentiableAt] at hd
  have hP (s μ) : HasDerivAt (fun τ ↦ (γ τ).2 μ) (-pderivQ μ H₁ (γ s)) s := by
    have hd := ((EuclideanSpace.proj (𝕜 := ℝ) μ).comp
      (ContinuousLinearMap.snd ℝ _ _)).hasFDerivAt.comp_hasDerivAt s (hode s)
    rwa [hamiltonianVectorField_stdOmega_apply' (hH₁_fd s).differentiableAt] at hd
  have hPc (μ : Fin 4) (hμ : μ ≠ 1) (s) : (γ s).2 μ = (γ 0).2 μ := by
    have hd (τ) : HasDerivAt (fun r ↦ (γ r).2 μ) 0 τ := by
      have hQ0 : pderivQ μ H₁ (γ τ) = 0 := by
        rw [pderivQ_def, (hH₁_fd τ).fderiv]; simp [qBasisVec_def, Ne.symm hμ]
      simpa [hQ0] using hP τ μ
    exact is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt) (fun τ ↦ (hd τ).deriv) s 0
  have hpu := hPc 2 (by decide); have hpt := hPc 3 (by decide)
  refine ⟨hpu, hpt, fun s i ↦ ?_⟩
  set m := (γ 0).2 2; set E := (γ 0).2 3
  have hred_fd := fderiv_phaseSpace_Hred m E (lorBasePhase (γ s))
    (by simpa [lorSpatialIdx_two_eq] using hdom s)
  refine ⟨?_, ?_⟩
  · rw [show (fun τ ↦ (lorBasePhase (γ τ)).1 i) = fun τ ↦ (γ τ).1 i.castSucc.castSucc from
        funext fun τ ↦ by simp [lorSpatialIdx_two_eq], pderivP_def, hred_fd.fderiv]
    have hqs := hQ s i.castSucc.castSucc; rw [pderivP_def, (hH₁_fd s).fderiv] at hqs
    fin_cases i <;> simpa [pBasisVec_def, lorSpatialIdx_two_eq, PiLp.single_apply] using hqs
  · rw [show (fun τ ↦ (lorBasePhase (γ τ)).2 i) = fun τ ↦ (γ τ).2 i.castSucc.castSucc from
        funext fun τ ↦ by simp [lorSpatialIdx_two_eq], pderivQ_def, hred_fd.fderiv]
    have hps := hP s i.castSucc.castSucc; rw [pderivQ_def, (hH₁_fd s).fderiv] at hps
    fin_cases i <;>
      simpa [qBasisVec_def, hpu s, hpt s, lorSpatialIdx_two_eq, PiLp.single_apply] using hps

/-- **Geodesic projection onto 2D inverse-square dynamics** (Subsection 6.1(ii)): along any
pseudo-Riemannian geodesic `γ` of `flatWavefrontPlatonicMetric` on a connected open set `s`
(`t₀ ∈ s`), `p_u(r) = (x²(r))² t'(r) ≡ m` and `p_t(r) = (x²(r))² (u'(r) - t'(r)) ≡ E` are
conserved, and `(x¹)'' = 0`, `(x²)'' = (m² + 2 E m) / (x²)³`. -/
theorem flatWavefrontGeodesicProjection {γ : ℝ → flatWavefrontDomain} {s : Set ℝ}
    (hs : IsOpen s) (hconn : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hγ : flatWavefrontPlatonicMetric.IsPseudoGeodesicCurveOn γ s) :
    let q : Fin 4 → ℝ → ℝ := fun i r ↦ (γ r).1 i
    let v : Fin 4 → ℝ → ℝ := fun i r ↦ deriv (q i) r
    let m := (q 1 t₀) ^ 2 * v 3 t₀; let E := (q 1 t₀) ^ 2 * (v 2 t₀ - v 3 t₀)
    (∀ r ∈ s, (q 1 r) ^ 2 * v 3 r = m) ∧ (∀ r ∈ s, (q 1 r) ^ 2 * (v 2 r - v 3 r) = E) ∧
    (∀ r ∈ s, HasDerivAt (v 0) 0 r ∧
      HasDerivAt (v 1) ((m ^ 2 + 2 * E * m) / (q 1 r) ^ 3) r) := by
  let g := flatWavefrontPlatonicMetric; let cov := g.leviCivitaConnection
  let V := TauCeti.Manifold.curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ
  let q : Fin 4 → ℝ → ℝ := fun i r ↦ (γ r).1 i; let v : Fin 4 → ℝ → ℝ := fun i r ↦ deriv (q i) r
  have hq_cd (r) (hr : r ∈ s) : ContDiffAt ℝ 2 (fun τ ↦ (γ τ).1) r :=
    ((TauCeti.ContMDiffWithinAt.subtypeVal_comp_iff flatWavefrontDomain γ s r).mpr
      (hγ.contMDiffOn r hr)).contDiffWithinAt.contDiffAt (hs.mem_nhds hr)
  have hvi_diff (i : Fin 4) (r) (hr : r ∈ s) : DifferentiableAt ℝ (v i) r :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp r (hq_cd r hr)).derivWithin
      (m := 1) le_rfl).differentiableAt one_ne_zero
  have hγ_md (r) (hr : r ∈ s) : MDiffAt γ r :=
    (hγ.mdifferentiableOn r hr).mdifferentiableAt (hs.mem_nhds hr)
  have hvel_eq (r) (hr : r ∈ s) : V r = ∑ i : Fin 4, v i r • fwCoordField i (γ r) := by
    have hder := TauCeti.Manifold.hasDerivAt_comp_curve
      (fwSub_md (U := flatWavefrontDomain) (γ r))
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγ_md r hr))
    have hval_d : HasDerivAt (Subtype.val ∘ γ) (deriv (fun τ ↦ (γ τ).1) r) r :=
      ((hq_cd r hr).differentiableAt (by norm_num)).hasDerivAt
    have h1 : fwModelEquiv (γ r) (V r) = deriv (fun τ ↦ (γ τ).1) r := by
      have hder' := hder.unique hval_d
      rw [mvfderiv_apply_eq_mfderiv_apply, TauCeti.Manifold.mfderiv_subtype_val,
        ContinuousLinearEquiv.coe_coe] at hder'
      rw [fwModelEquiv_apply, NormedSpace.fromTangentSpace_apply]; exact hder'
    apply (fwModelEquiv (γ r)).injective; rw [h1, map_sum]; ext k
    have hc : (deriv (fun τ ↦ (γ τ).1) r) k = v k r :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt r hval_d).unique
        (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp r (hq_cd r hr)
          |>.differentiableAt (by norm_num)).hasDerivAt)
    simp [map_smul, fwCoordField_apply, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply, hc]
  have hacc0 (r) (hr : r ∈ s) : acceleration cov γ r = 0 :=
    ((g.isPseudoGeodesicCurveOn_iff_of_isOpen hs).1 hγ).2 r hr
  have hkill_c (X : Π y : flatWavefrontDomain,
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y)
      (hX_cd : CMDiff ∞ (T% X)) (hX_k : g.IsKillingField cov X) (r) (hr : r ∈ s) :
      g (γ r) (V r) (X (γ r)) = g (γ t₀) (V t₀) (X (γ t₀)) := by
    refine IsPreconnected.eq_of_hasDerivWithinAt_zero (f := fun τ ↦ g (γ τ) (V τ) (X (γ τ)))
      hconn (fun τ hτ ↦ ?_) hr ht₀
    have hprod := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
      |>.hasDerivAt_apply_alongCurve (hγ_md τ hτ)
      (TauCeti.Manifold.differentiableAt_sectionCoord_curveVelocity γ hγ.contMDiffOn hs hτ)
      (TauCeti.Manifold.differentiableAt_sectionCoord γ (fun ρ ↦ X (γ ρ))
        (((hX_cd (γ τ)).mdifferentiableAt (by simp)).comp τ (hγ_md τ hτ))
        (FiberBundle.mem_baseSet_trivializationAt _ _ (γ τ)))
    rw [← acceleration_def, hacc0 τ hτ, map_zero, zero_apply, zero_add,
      alongCurve_pullback cov γ X (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγ_md τ hτ))
        ((hX_cd (γ τ)).mdifferentiableAt (by simp))] at hprod
    have hk := (TauCeti.Manifold.ContMDiffNondegenerateMetric.isKillingField_iff_apply g cov X).1
      hX_k (γ τ) (V τ) (V τ)
    rw [g.apply_comm (γ τ)] at hk
    rw [show g (γ τ) (V τ) (cov X (γ τ) (V τ)) = 0 by linarith] at hprod
    exact hprod.hasDerivWithinAt
  have hvp (r) (hr : r ∈ s) (k : Fin 4) : g (γ r) (V r) (fwCoordField k (γ r)) =
      ∑ i : Fin 4, v i r * flatWavefrontMetricMatrix (γ r).1 i k := by
    rw [hvel_eq r hr, g.apply_comm, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, g.apply_comm, flatWavefrontMetric_pair]
  have hpu (r) (hr : r ∈ s) : (q 1 r) ^ 2 * v 3 r = (q 1 t₀) ^ 2 * v 3 t₀ := by
    have hp (τ) (hτ : τ ∈ s) : g (γ τ) (V τ) (fwCoordField 2 (γ τ)) = (q 1 τ) ^ 2 * v 3 τ := by
      rw [hvp τ hτ 2, Fin.sum_univ_four]; simp [flatWavefrontMetricMatrix_def, q]; ring
    rw [← hp r hr, ← hp t₀ ht₀]
    refine hkill_c (fwCoordField 2) (contMDiff_fwCoordField 2) ?_ r hr
    rw [fwCoordField_two_eq]
    exact isKillingField_platonicDu flatWavefrontDomain _ _ _ _ _ _ _ _ _
  have hpt (r) (hr : r ∈ s) :
      (q 1 r) ^ 2 * (v 2 r - v 3 r) = (q 1 t₀) ^ 2 * (v 2 t₀ - v 3 t₀) := by
    have hp (τ) (hτ : τ ∈ s) :
        g (γ τ) (V τ) (fwCoordField 3 (γ τ)) = (q 1 τ) ^ 2 * (v 2 τ - v 3 τ) := by
      rw [hvp τ hτ 3, Fin.sum_univ_four]; simp [flatWavefrontMetricMatrix_def, q]; ring
    rw [← hp r hr, ← hp t₀ ht₀]
    refine hkill_c (fwCoordField 3) (contMDiff_fwCoordField 3) ?_ r hr
    rw [fwCoordField_three_eq]
    exact isKillingField_platonicDt flatWavefrontDomain _ _ _ _ _ _ _ _ _
  refine ⟨hpu, hpt, fun r hr ↦ ?_⟩
  have hacc_eq : acceleration cov γ r = ∑ i : Fin 4, (deriv (v i) r • fwCoordField i (γ r) +
      v i r • ∑ j : Fin 4, v j r • fwChristoffel (γ r) j i) := by
    rw [acceleration_def, alongCurve_congr cov γ _
      (Filter.eventually_of_mem (hs.mem_nhds hr) fun τ hτ ↦ hvel_eq τ hτ)]
    have hsc (i : Fin 4) :=
      TauCeti.Manifold.differentiableAt_sectionCoord γ (fun τ ↦ fwCoordField i (γ τ))
        (((contMDiff_fwCoordField i (γ r)).mdifferentiableAt (by simp)).comp r (hγ_md r hr))
        (FiberBundle.mem_baseSet_trivializationAt _ _ (γ r))
    rw [alongCurve_sum cov γ Finset.univ _ (fun i _ ↦ by
      change DifferentiableAt ℝ (TauCeti.Manifold.sectionCoord ℝ γ
        (v i • fun τ ↦ fwCoordField i (γ τ)) (γ r)) r
      rw [TauCeti.Manifold.sectionCoord_smul]; exact (hvi_diff i r hr).smul (hsc i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [alongCurve_smul cov γ _ (v i) (hvi_diff i r hr) (hsc i),
      alongCurve_pullback cov γ (fwCoordField i)
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity (hγ_md r hr))
        ((contMDiff_fwCoordField i (γ r)).mdifferentiableAt (by simp)),
      show TauCeti.Manifold.curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) γ r = V r from rfl,
      hvel_eq r hr, map_sum]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, leviCivitaConnection_flatWavefront_const]
  have hacc_c (k : Fin 4) : deriv (v k) r + ∑ i : Fin 4, ∑ j : Fin 4,
      v i r * v j r * fwModelEquiv (γ r) (fwChristoffel (γ r) j i) k = 0 := by
    have hz := congrArg (fun u ↦ fwModelEquiv (γ r) u k) (hacc_eq.symm.trans (hacc0 r hr))
    rw [map_zero, map_sum, PiLp.zero_apply] at hz
    simp only [WithLp.ofLp_sum, Finset.sum_apply, map_add, map_sum, map_smul, PiLp.add_apply,
      PiLp.smul_apply, fwCoordField_apply, PiLp.single_apply, smul_eq_mul, Finset.sum_add_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      at hz
    simpa only [← mul_assoc] using hz
  have hd0 : deriv (v 0) r = 0 := by
    have h0 := hacc_c 0; simp only [fwModelEquiv_fwChristoffel, Fin.sum_univ_four] at h0
    simpa using h0
  have hd1 : deriv (v 1) r = ((q 1 t₀ ^ 2 * v 3 t₀) ^ 2 +
      2 * (q 1 t₀ ^ 2 * (v 2 t₀ - v 3 t₀)) * (q 1 t₀ ^ 2 * v 3 t₀)) / (q 1 r) ^ 3 := by
    have h1 := hacc_c 1; simp only [fwModelEquiv_fwChristoffel, Fin.sum_univ_four] at h1
    have h1' : deriv (v 1) r = q 1 r * v 3 r * (2 * v 2 r - v 3 r) := by dsimp [q] at *; linarith
    have hz : q 1 r ≠ 0 := (γ r).2; rw [h1', ← hpu r hr, ← hpt r hr]; field_simp [hz]; ring
  exact ⟨by simpa only [hd0] using (hvi_diff 0 r hr).hasDerivAt,
    by simpa only [hd1] using (hvi_diff 1 r hr).hasDerivAt⟩

end Papers.arxiv_2509_19950
