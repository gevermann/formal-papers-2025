module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvester G. A. Borsboom, Hessel B.
   Posthuma, "Global Gauge Symmetries and Spatial Asymptotic Boundary Conditions in Yang-Mills
   Theory", arXiv:2502.16151, https://arxiv.org/abs/2502.16151v4, DOI:
   https://doi.org/10.21468/SciPostPhys.20.6.185. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_16151.HiggsPotentialAndPhase
public import Papers.arxiv_2502_16151.ConnectionAffineWitnesses
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.Algebra.Quaternion.ComplexMatrix
import TauCeti.Geometry.Lie.Exponential.Circle
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic

/-!
# Concrete Higgs Phases (`U(1)`, `SU(2)`) and Electroweak `U(1) × SU(2)` Counterexample

Formalization of the concrete broken-phase specializations and electroweak counterexample in
Section 5 (`SciPostversion2__1_.tex:550, 568-570`) of Borsboom and Posthuma
(`arXiv:2502.16151v4`):

* Abelian `Circle` (`U(1)`) on `ℂ`: trivial stabilizer (`circle_stabilizer_eq_bot`),
  `𝒢^I_{φ₀} = 𝒢^∞`, and subsingleton broken-phase quotient.
* Non-abelian `TauCeti.SU2` on `ℂ²`: smooth fundamental representation, trivial stabilizer of any
  nonzero vector (`su2_stabilizer_eq_bot`), `𝒢^I_{φ₀} = 𝒢^∞`, and subsingleton quotient.
* Electroweak `Circle × TauCeti.SU2` counterexample on `ℂ²`: nonzero vacuum
  `electroweakHiggsVacuum r`, unbroken electromagnetic subgroup `electroweakEmHom`, stabilizer
  isomorphism `≃* Circle`, infinite broken-phase quotient `𝒢^I_{φ₀} ⧸ 𝒢^∞ ≃* Circle`, and
  `electroweak_brokenHiggsPreservingSubgroup_ne_trivial`.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric MulOpposite Set TauCeti
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold Matrix.Norms.Operator
  Quaternion RealInnerProductSpace

namespace Papers.arxiv_2502_16151

/-! ### Concrete Specializations (`U(1)`, `SU(2)`) and `U(1) × SU(2)` Counterexample -/

section ConcreteHiggsPhases

open scoped Papers.arxiv_2502_16151

/-! #### 1. Abelian `G = Circle` (`U(1)`) on `V = ℂ` -/

/-- Local smooth action instance for `Circle` acting on `ℂ`. -/
local instance instContMDiffSMulCircleComplexHiggs :
    ContMDiffSMul (𝓡 1) 𝓘(ℝ, ℂ) ∞ Circle ℂ where
  contMDiff_smul := by
    let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) :=
      (contMDiff_coe_sphere (E := ℂ) (n := 1)).of_le le_top
    have h1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : Circle × ℂ ↦ (p.1 : ℂ)) :=
      hcoe.comp contMDiff_fst
    exact (contDiff_smul.contMDiff.comp (h1.prodMk_space contMDiff_snd)).congr fun _ ↦ rfl

theorem circle_stabilizer_eq_bot {φ₀ : ℂ} (hφ : φ₀ ≠ 0) :
    MulAction.stabilizer Circle φ₀ = ⊥ := by
  ext z
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot, Circle.smul_def, smul_eq_mul,
    mul_eq_right₀ hφ, ← Circle.coe_inj, Circle.coe_one]

theorem circle_brokenHiggsPreservingSubgroup_eq_trivial {φ₀ : ℂ} (hφ : φ₀ ≠ 0) :
    brokenHiggsPreservingSubgroup (𝓡 1) Circle φ₀ = boundaryTrivialGaugeSubgroup (𝓡 1) Circle :=
  (brokenHiggsPreservingSubgroup_eq_boundaryTrivial_iff (𝓡 1) Circle φ₀).mpr
    (circle_stabilizer_eq_bot hφ)

theorem subsingleton_circle_brokenHiggsQuotient {φ₀ : ℂ} (hφ : φ₀ ≠ 0) :
    Subsingleton (brokenHiggsPreservingSubgroup (𝓡 1) Circle φ₀ ⧸
      boundaryTrivialInBroken (𝓡 1) Circle φ₀) := by
  have _ : Subsingleton (MulAction.stabilizer Circle φ₀) := by
    rw [circle_stabilizer_eq_bot hφ]; infer_instance
  exact (brokenHiggsQuotientEquivStabilizer (𝓡 1) Circle φ₀).toEquiv.subsingleton

/-! #### 2. `G = TauCeti.SU2` on `V = EuclideanSpace ℂ (Fin 2)` -/

private noncomputable def su2Iso (U : TauCeti.SU2) :
    EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) :=
  let e := Matrix.UnitaryGroup.toLinearIsometryEquiv
    (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup U)
  { e.toLinearMap.restrictScalars ℝ with
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    norm_map' := e.norm_map }

private theorem su2Iso_apply (U : TauCeti.SU2) (v : EuclideanSpace ℂ (Fin 2)) :
    su2Iso U v = Matrix.UnitaryGroup.toLinearIsometryEquiv
      (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup U) v := rfl

private theorem su2Iso_one (v : EuclideanSpace ℂ (Fin 2)) : su2Iso 1 v = v := by
  rw [su2Iso_apply, map_one, map_one]; rfl

private theorem su2Iso_mul (U₁ U₂ : TauCeti.SU2) (v : EuclideanSpace ℂ (Fin 2)) :
    su2Iso (U₁ * U₂) v = su2Iso U₁ (su2Iso U₂ v) := by
  simp only [su2Iso_apply, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]

/-- Standard fundamental `SU(2)` representation on `ℂ²` via `WithLp.toLp 2 (U *ᵥ v.ofLp)`
(using the canonical `Submonoid` action on `EuclideanSpace ℂ (Fin 2)` already in Mathlib). -/
private theorem su2_smul_eq_su2Iso (U : TauCeti.SU2) (v : EuclideanSpace ℂ (Fin 2)) :
    U • v = su2Iso U v := by
  apply PiLp.ext; intro i
  change (((U : Matrix (Fin 2) (Fin 2) ℂ) • v.ofLp)) i = (su2Iso U v) i
  rw [Matrix.smul_eq_mulVec, su2Iso_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  rfl

private local instance instIsIsometricSMulSU2Euclidean :
    IsIsometricSMul TauCeti.SU2 (EuclideanSpace ℂ (Fin 2)) where
  isometry_smul U := by
    refine Isometry.of_dist_eq fun u v ↦ ?_
    simp only [su2_smul_eq_su2Iso]
    exact (su2Iso U).isometry.dist_eq u v

private theorem contMDiff_su2_to_quaternion :
    ContMDiff su2Model 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun U : TauCeti.SU2 ↦
        ((Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm U :
          unitary ℍ[ℝ]) : ℍ[ℝ])) := by
  let e : TauCeti.SU2 ≃ₜ unitary ℍ[ℝ] :=
    Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm.toHomeomorph
  let φ := e.pullbackDiffeomorph su2Model ∞
  have h1 : ContMDiff su2Model 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun U : TauCeti.SU2 ↦ ((φ U : unitary ℍ[ℝ]) : ℍ[ℝ])) :=
    ((Units.contMDiff_val (𝕜 := ℝ) (R := ℍ[ℝ])).comp Unitary.contMDiff_toUnits).comp φ.contMDiff
  refine h1.congr fun U ↦ ?_
  have hφ : φ U = e U := by
    rw [Homeomorph.coe_pullbackDiffeomorph (I := su2Model) (n := ∞) e]
  exact congrArg (fun x : unitary ℍ[ℝ] ↦ (x : ℍ[ℝ])) hφ.symm

private def quatToEuclideanRealCLM :
    ℍ[ℝ] →L[ℝ] (EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2)) :=
  have _ : FiniteDimensional ℝ ℍ[ℝ] :=
    Module.Basis.finiteDimensional_of_finite (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
  let toEuclid : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ]
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    (Matrix.toEuclideanCLM (n := Fin 2)
      (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap.restrictScalars ℝ
  let toCLM : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ]
      (EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2)) :=
    (ContinuousLinearMap.restrictScalarsL ℂ
        (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) ℝ ℝ).toLinearMap.comp toEuclid
  (toCLM.comp Quaternion.toComplexMatrix.toAlgHom.toLinearMap).toContinuousLinearMap

private theorem quatToEuclideanRealCLM_coe (q : ℍ[ℝ]) (v : EuclideanSpace ℂ (Fin 2)) :
    quatToEuclideanRealCLM q v =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Quaternion.toComplexMatrix q) v :=
  rfl

private local instance instContMDiffSMulSU2Euclidean :
    ContMDiffSMul su2Model 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞
      TauCeti.SU2 (EuclideanSpace ℂ (Fin 2)) where
  contMDiff_smul := by
    have hop : ContMDiff (su2Model.prod 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)))
        𝓘(ℝ, EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2)) ∞
        (fun p : TauCeti.SU2 × EuclideanSpace ℂ (Fin 2) ↦
          quatToEuclideanRealCLM
            ((Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm p.1 :
              unitary ℍ[ℝ]) : ℍ[ℝ])) :=
      quatToEuclideanRealCLM.contDiff.contMDiff.comp
        (contMDiff_su2_to_quaternion.comp contMDiff_fst)
    refine (hop.clm_apply contMDiff_snd).congr fun p ↦ ?_
    rw [quatToEuclideanRealCLM_coe,
      Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup_symm_apply,
      Quaternion.coe_unitaryEquivSpecialUnitaryGroup_symm_apply, su2_smul_eq_su2Iso, su2Iso_apply,
      Matrix.toEuclideanCLM_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    rfl

private theorem su2_smul_apply (U : TauCeti.SU2) (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (U • v) i = ∑ j : Fin 2, (U : Matrix (Fin 2) (Fin 2) ℂ) i j * v j := by
  rw [su2_smul_eq_su2Iso, su2Iso_apply, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  simp [Matrix.mulVec, dotProduct]

private theorem su2_conjTranspose_entries (U : TauCeti.SU2) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ∧
      (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := U
  have hstar : star M = M.adjugate := Matrix.specialUnitaryGroup.star_eq_adjugate U
  rw [Matrix.adjugate_fin_two] at hstar
  refine ⟨?_, ?_⟩
  · simpa using (congrFun (congrFun hstar 0) 0).symm
  · exact neg_eq_iff_eq_neg.mp (by simpa using (congrFun (congrFun hstar 1) 0).symm)

private theorem su2_eq_one_of_smul_eq {U : TauCeti.SU2} {v : EuclideanSpace ℂ (Fin 2)}
    (hv : v ≠ 0) (hUv : U • v = v) : U = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := U
  obtain ⟨h11, h10⟩ := su2_conjTranspose_entries U
  have h11' : M 1 1 = star (M 0 0) := h11
  have h10' : M 1 0 = -star (M 0 1) := h10
  have hunit : Matrix.conjTranspose M * M = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)
  have hrow0 : M 0 0 * v 0 + M 0 1 * v 1 = v 0 := by
    have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hUv
    simpa [su2_smul_apply, Fin.sum_univ_two] using h0
  have hrow1 : (-star (M 0 1)) * v 0 + star (M 0 0) * v 1 = v 1 := by
    have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hUv
    rw [su2_smul_apply, Fin.sum_univ_two] at h1
    change M 1 0 * v 0 + M 1 1 * v 1 = v 1 at h1
    rw [h10', h11'] at h1; exact h1
  have hinv_v : U⁻¹ • v = v := by
    calc U⁻¹ • v = U⁻¹ • (U • v) := by rw [hUv]
      _ = v := inv_smul_smul U v
  have hcoe_inv : ((U⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) = star M := by
    rw [← Matrix.star_eq_inv U, Matrix.specialUnitaryGroup.coe_star]
  have hstar_row0 : star (M 0 0) * v 0 + (-M 0 1) * v 1 = v 0 := by
    have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hinv_v
    rw [su2_smul_apply, Fin.sum_univ_two, hcoe_inv] at h0
    simpa only [Matrix.star_apply, h10', star_neg, star_star] using h0
  have hstar_row1 : star (M 0 1) * v 0 + M 0 0 * v 1 = v 1 := by
    have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hinv_v
    rw [su2_smul_apply, Fin.sum_univ_two, hcoe_inv] at h1
    simpa only [Matrix.star_apply, h11', star_star] using h1
  have hsum0 : (M 0 0 + star (M 0 0)) * v 0 = 2 * v 0 := by linear_combination hrow0 + hstar_row0
  have hsum1 : (M 0 0 + star (M 0 0)) * v 1 = 2 * v 1 := by linear_combination hrow1 + hstar_row1
  have hsum_re : M 0 0 + star (M 0 0) = ((2 * (M 0 0).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp; ring
  have hre : (M 0 0).re = 1 := by
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hcon; push Not at hcon; apply hv
      ext i; fin_cases i <;> simp [hcon]
    rcases hv01 with hv0 | hv1
    · have h := mul_right_cancel₀ hv0 hsum0
      rw [hsum_re] at h
      have hr := congrArg Complex.re h; simp at hr; linarith
    · have h := mul_right_cancel₀ hv1 hsum1
      rw [hsum_re] at h
      have hr := congrArg Complex.re h; simp at hr; linarith
  have h00_norm : ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 = 1 := by
    have hdet : (M 0 0 * star (M 0 0) + M 1 0 * star (M 1 0) : ℂ) = 1 := by
      have h00' := congrFun (congrFun hunit 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h00'
      simpa [Matrix.conjTranspose_apply, Matrix.one_apply_eq, mul_comm] using h00'
    have hdet_re := congrArg Complex.re hdet
    have hc1 : (M 0 0 * star (M 0 0)).re = ‖M 0 0‖ ^ 2 := by
      have hmc := congrArg Complex.re (Complex.mul_conj (M 0 0))
      rw [Complex.normSq_eq_norm_sq, Complex.ofReal_re] at hmc
      exact hmc
    have hc2 : (M 1 0 * star (M 1 0)).re = ‖M 0 1‖ ^ 2 := by
      rw [h10', neg_mul, star_neg, mul_neg, neg_neg]
      have hmc := congrArg Complex.re (Complex.mul_conj (star (M 0 1)))
      rw [Complex.normSq_eq_norm_sq, norm_star, Complex.ofReal_re] at hmc
      exact hmc
    simp only [Complex.add_re, Complex.one_re, hc1, hc2] at hdet_re
    exact hdet_re
  have hsq : ‖M 0 0‖ ^ 2 = (M 0 0).re ^ 2 + (M 0 0).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have him0 : (M 0 0).im = 0 := by
    nlinarith [hsq, hre, sq_nonneg (M 0 0).im, sq_nonneg ‖M 0 1‖]
  have hn01 : ‖M 0 1‖ = 0 := by
    have : ‖M 0 1‖ ^ 2 = 0 := by nlinarith [hsq, hre, him0]
    exact sq_eq_zero_iff.mp this
  have hM00 : M 0 0 = 1 := Complex.ext hre him0
  have hM01 : M 0 1 = 0 := norm_eq_zero.mp hn01
  apply Subtype.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [M, h10', h11', hM00, hM01]

/-- For `G = TauCeti.SU2` acting on `V = EuclideanSpace ℂ (Fin 2)`, every nonzero vector has
trivial stabilizer (`SciPostversion2__1_.tex:550, 568`). -/
theorem su2_stabilizer_eq_bot {φ₀ : EuclideanSpace ℂ (Fin 2)} (hφ : φ₀ ≠ 0) :
    MulAction.stabilizer TauCeti.SU2 φ₀ = ⊥ := by
  ext U
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  exact ⟨su2_eq_one_of_smul_eq hφ, fun h ↦ by rw [h, one_smul]⟩

theorem su2_brokenHiggsPreservingSubgroup_eq_trivial {φ₀ : EuclideanSpace ℂ (Fin 2)}
    (hφ : φ₀ ≠ 0) :
    brokenHiggsPreservingSubgroup su2Model TauCeti.SU2 φ₀ =
      boundaryTrivialGaugeSubgroup su2Model TauCeti.SU2 :=
  (brokenHiggsPreservingSubgroup_eq_boundaryTrivial_iff su2Model TauCeti.SU2 φ₀).mpr
    (su2_stabilizer_eq_bot hφ)

theorem subsingleton_su2_brokenHiggsQuotient {φ₀ : EuclideanSpace ℂ (Fin 2)} (hφ : φ₀ ≠ 0) :
    Subsingleton (brokenHiggsPreservingSubgroup su2Model TauCeti.SU2 φ₀ ⧸
      boundaryTrivialInBroken su2Model TauCeti.SU2 φ₀) := by
  have _ : Subsingleton (MulAction.stabilizer TauCeti.SU2 φ₀) := by
    rw [su2_stabilizer_eq_bot hφ]; infer_instance
  exact (brokenHiggsQuotientEquivStabilizer su2Model TauCeti.SU2 φ₀).toEquiv.subsingleton

/-! #### 3. Electroweak Counterexample (`G = Circle × TauCeti.SU2` on `ℂ²`,
`SciPostversion2__1_.tex:568-570`) -/

section ElectroweakCounterexample

/-- Standard electroweak action of `U(1) × SU(2)` on `ℂ²`: `(z, U) • v = z • (U • v)`. -/
local instance instSMulCircleSU2Euclidean :
    SMul (Circle × TauCeti.SU2) (EuclideanSpace ℂ (Fin 2)) where
  smul g v := (g.1 : ℂ) • (g.2 • v)

private theorem smul_eq_ewSmul (g : Circle × TauCeti.SU2) (v : EuclideanSpace ℂ (Fin 2)) :
    g • v = (g.1 : ℂ) • (g.2 • v) := rfl

/-- `MulAction` instance for the electroweak action of `U(1) × SU(2)` on `ℂ²`. -/
local instance instMulActionCircleSU2Euclidean :
    MulAction (Circle × TauCeti.SU2) (EuclideanSpace ℂ (Fin 2)) where
  one_smul v := by
    rw [smul_eq_ewSmul, Prod.fst_one, Prod.snd_one, Circle.coe_one, one_smul, one_smul]
  mul_smul g h v := by
    rw [smul_eq_ewSmul, smul_eq_ewSmul, smul_eq_ewSmul]
    simp only [Prod.fst_mul, Prod.snd_mul]
    rw [Circle.coe_mul, mul_smul, mul_smul, smul_comm (h.1 : ℂ) g.2 (h.2 • v)]

/-- `DistribMulAction` instance for the electroweak action of `U(1) × SU(2)` on `ℂ²`. -/
local instance instDistribMulActionCircleSU2Euclidean :
    DistribMulAction (Circle × TauCeti.SU2) (EuclideanSpace ℂ (Fin 2)) where
  smul_zero g := by
    rw [smul_eq_ewSmul, smul_zero, smul_zero]
  smul_add g v w := by
    rw [smul_eq_ewSmul, smul_add, smul_add]; rfl

/-- Scalar-action commutation for the electroweak representation of `U(1) × SU(2)` on `ℂ²`. -/
local instance instSMulCommClassCircleSU2RealEuclidean :
    SMulCommClass (Circle × TauCeti.SU2) ℝ (EuclideanSpace ℂ (Fin 2)) where
  smul_comm g r v := by
    simp only [smul_eq_ewSmul]
    rw [smul_comm g.2 r v, smul_comm (g.1 : ℂ) r (g.2 • v)]

private local instance instIsIsometricSMulCircleSU2Euclidean :
    IsIsometricSMul (Circle × TauCeti.SU2) (EuclideanSpace ℂ (Fin 2)) where
  isometry_smul g := by
    refine Isometry.of_dist_eq fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
    rw [smul_eq_ewSmul, norm_smul, Circle.norm_coe, one_mul,
      norm_smul_eq_of_isIsometricSMul g.2]

private local instance instContMDiffSMulCircleSU2Euclidean :
    ContMDiffSMul ((𝓡 1).prod su2Model) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞
      (Circle × TauCeti.SU2) (EuclideanSpace ℂ (Fin 2)) where
  contMDiff_smul := by
    have hact : ContMDiff (((𝓡 1).prod su2Model).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)))
        𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞
        (fun p : (Circle × TauCeti.SU2) × EuclideanSpace ℂ (Fin 2) ↦ p.1.2 • p.2) :=
      (ContMDiffSMul.contMDiff_smul (I := su2Model)
        (I' := 𝓘(ℝ, EuclideanSpace ℂ (Fin 2))) (n := ∞)).comp
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
    let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    have hcirc : ContMDiff (((𝓡 1).prod su2Model).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)))
        𝓘(ℝ, ℂ) ∞
        (fun p : (Circle × TauCeti.SU2) × EuclideanSpace ℂ (Fin 2) ↦ (p.1.1 : ℂ)) :=
      ((contMDiff_coe_sphere (E := ℂ) (n := 1)).of_le le_top).comp
        (contMDiff_fst.comp contMDiff_fst)
    have hsm : ContMDiff (((𝓡 1).prod su2Model).prod 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)))
        𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ∞
        (fun p : (Circle × TauCeti.SU2) × EuclideanSpace ℂ (Fin 2) ↦
          (p.1.1 : ℂ) • (p.1.2 • p.2)) :=
      contDiff_smul.contMDiff.comp (hcirc.prodMk_space hact)
    exact hsm.congr fun p ↦ (smul_eq_ewSmul p.1 p.2).symm

/-- Electroweak Higgs vacuum vector `φ₀ = (0, r) ∈ ℂ²` (`0 < r`). -/
def electroweakHiggsVacuum (r : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![0, (r : ℂ)]

@[simp]
theorem electroweakHiggsVacuum_zero (r : ℝ) : electroweakHiggsVacuum r 0 = 0 := by
  simp [electroweakHiggsVacuum]

@[simp]
theorem electroweakHiggsVacuum_one (r : ℝ) : electroweakHiggsVacuum r 1 = (r : ℂ) := by
  simp [electroweakHiggsVacuum]

theorem norm_electroweakHiggsVacuum {r : ℝ} (hr : 0 ≤ r) :
    ‖electroweakHiggsVacuum r‖ = r := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hr, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [electroweakHiggsVacuum_zero, electroweakHiggsVacuum_one, Real.norm_of_nonneg hr]

theorem isMinOn_higgsPotential_electroweakHiggsVacuum {μ lam r : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hr : 0 < r) (hrsq : r ^ 2 = μ / (2 * lam)) :
    ∀ w : EuclideanSpace ℂ (Fin 2),
      higgsPotential μ lam (electroweakHiggsVacuum r) ≤ higgsPotential μ lam w :=
  (higgsPotential_isMinOn_sphere hμ hlam (electroweakHiggsVacuum r)).mpr <| by
    rw [norm_electroweakHiggsVacuum hr.le, hrsq]

/-- Electromagnetic `U(1)_em` diagonal embedding `z ↦ (z, diag(z, z⁻¹))` in
`Circle × TauCeti.SU2`. -/
def electroweakEmHom : Circle →* Circle × TauCeti.SU2 where
  toFun z := (z, TauCeti.SU2.torusHom z)
  map_one' := by simp
  map_mul' z w := by simp

@[simp]
theorem electroweakEmHom_apply (z : Circle) :
    electroweakEmHom z = (z, TauCeti.SU2.torusHom z) := (rfl)

private theorem electroweak_smul_apply (g : Circle × TauCeti.SU2)
    (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (g • v) i = (g.1 : ℂ) * ∑ j : Fin 2, (g.2 : Matrix (Fin 2) (Fin 2) ℂ) i j * v j := by
  rw [smul_eq_ewSmul, PiLp.smul_apply, smul_eq_mul, su2_smul_apply]

private theorem electroweak_mem_stabilizer_iff {r : ℝ} (hr : r ≠ 0) (g : Circle × TauCeti.SU2) :
    g ∈ MulAction.stabilizer (Circle × TauCeti.SU2) (electroweakHiggsVacuum r) ↔
      g.2 = TauCeti.SU2.torusHom g.1 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := g.2
  obtain ⟨h11, h10⟩ := su2_conjTranspose_entries g.2
  have h11' : M 1 1 = star (M 0 0) := h11
  have h10' : M 1 0 = -star (M 0 1) := h10
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro hstab
    have h0 : (g • electroweakHiggsVacuum r) 0 = electroweakHiggsVacuum r 0 :=
      congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hstab
    have h1 : (g • electroweakHiggsVacuum r) 1 = electroweakHiggsVacuum r 1 :=
      congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hstab
    rw [electroweak_smul_apply, Fin.sum_univ_two, electroweakHiggsVacuum_zero,
      electroweakHiggsVacuum_one] at h0 h1
    change (g.1 : ℂ) * (M 0 0 * 0 + M 0 1 * (r : ℂ)) = 0 at h0
    change (g.1 : ℂ) * (M 1 0 * 0 + M 1 1 * (r : ℂ)) = (r : ℂ) at h1
    simp only [mul_zero, zero_add] at h0 h1
    have hM01 : M 0 1 = 0 := by
      have hm := (mul_eq_zero.mp h0).resolve_left g.1.coe_ne_zero
      exact (mul_eq_zero.mp hm).resolve_right hrc
    have hM11 : (g.1 : ℂ) * M 1 1 = 1 := by
      rw [← mul_assoc] at h1
      exact mul_right_cancel₀ hrc (by simpa using h1)
    have hstar_g : star (g.1 : ℂ) = ((g.1 : ℂ))⁻¹ := by
      simpa using (Circle.coe_inv_eq_conj g.1).symm
    have hM00 : M 0 0 = (g.1 : ℂ) := by
      have hconj : star (M 0 0) = star (g.1 : ℂ) := by
        rw [← h11', hstar_g]
        exact eq_inv_of_mul_eq_one_right hM11
      simpa using congrArg star hconj
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, h10', h11', hM00, hM01, hstar_g]
  · intro htor
    ext i; fin_cases i
    · change (g • electroweakHiggsVacuum r) 0 = electroweakHiggsVacuum r 0
      rw [electroweak_smul_apply, Fin.sum_univ_two, htor, TauCeti.SU2.coe_torusHom,
        TauCeti.SU2.torusMatrix_apply_zero_zero, TauCeti.SU2.torusMatrix_apply_zero_one]
      simp
    · change (g • electroweakHiggsVacuum r) 1 = electroweakHiggsVacuum r 1
      rw [electroweak_smul_apply, Fin.sum_univ_two, htor, TauCeti.SU2.coe_torusHom,
        TauCeti.SU2.torusMatrix_apply_one_zero, TauCeti.SU2.torusMatrix_apply_one_one]
      simp [Circle.coe_ne_zero]

/-- For the electroweak representation `Circle × TauCeti.SU2` on `ℂ²`, the stabilizer of any
nonzero vacuum `φ₀ = (0, r)` is isomorphic to `Circle` (`U(1)_em`), NOT trivial or discrete! -/
def electroweak_stabilizer_mulEquiv_circle {r : ℝ} (hr : r ≠ 0) :
    MulAction.stabilizer (Circle × TauCeti.SU2) (electroweakHiggsVacuum r) ≃* Circle where
  toFun g := g.1.1
  invFun z := ⟨electroweakEmHom z, (electroweak_mem_stabilizer_iff hr _).mpr rfl⟩
  left_inv g := by
    ext : 1
    exact Prod.ext rfl ((electroweak_mem_stabilizer_iff hr g.1).mp g.2).symm
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- **Counterexample to the broken-phase quotient claim (`SciPostversion2__1_.tex:568-570`)**:
for `G = U(1) × SU(2)` acting on `V = ℂ²` with vacuum `φ₀ = (0, r)` (`r ≠ 0`), the broken-phase
quotient `𝒢^I_{φ₀} ⧸ 𝒢^∞` is isomorphic to `Circle` (`U(1)_em`) rather than trivial/discrete. -/
def electroweak_brokenHiggsQuotient_mulEquiv_circle {r : ℝ} (hr : r ≠ 0) :
    (brokenHiggsPreservingSubgroup ((𝓡 1).prod su2Model) (Circle × TauCeti.SU2)
        (electroweakHiggsVacuum r) ⧸
      boundaryTrivialInBroken ((𝓡 1).prod su2Model) (Circle × TauCeti.SU2)
        (electroweakHiggsVacuum r)) ≃* Circle :=
  (brokenHiggsQuotientEquivStabilizer ((𝓡 1).prod su2Model) (Circle × TauCeti.SU2)
    (electroweakHiggsVacuum r)).trans (electroweak_stabilizer_mulEquiv_circle hr)

theorem infinite_electroweak_brokenHiggsQuotient {r : ℝ} (hr : r ≠ 0) :
    Infinite (brokenHiggsPreservingSubgroup ((𝓡 1).prod su2Model) (Circle × TauCeti.SU2)
        (electroweakHiggsVacuum r) ⧸
      boundaryTrivialInBroken ((𝓡 1).prod su2Model) (Circle × TauCeti.SU2)
        (electroweakHiggsVacuum r)) := by
  have hinf_circle : Infinite Circle :=
    Infinite.of_injective (fun n : ℕ ↦ Circle.exp ((n + 1 : ℝ)⁻¹)) fun a b hab ↦ by
      have ha : (a + 1 : ℝ)⁻¹ ∈ Ioc (-Real.pi) Real.pi := by
        refine ⟨by linarith [Real.pi_pos, inv_pos.mpr (by positivity : (0 : ℝ) < a + 1)], ?_⟩
        calc (a + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          _ ≤ Real.pi := by linarith [Real.two_le_pi]
      have hb : (b + 1 : ℝ)⁻¹ ∈ Ioc (-Real.pi) Real.pi := by
        refine ⟨by linarith [Real.pi_pos, inv_pos.mpr (by positivity : (0 : ℝ) < b + 1)], ?_⟩
        calc (b + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          _ ≤ Real.pi := by linarith [Real.two_le_pi]
      have heq := Circle.exp_injOn_Ioc (a := -Real.pi) (b := Real.pi) (by linarith) ha hb hab
      have hnat : (a : ℝ) = b := by
        have := inv_inj.mp heq
        linarith
      exact Nat.cast_injective hnat
  exact Equiv.infinite_iff
    (electroweak_brokenHiggsQuotient_mulEquiv_circle hr).toEquiv |>.mpr hinf_circle

theorem electroweak_brokenHiggsPreservingSubgroup_ne_trivial {r : ℝ} (hr : r ≠ 0) :
    brokenHiggsPreservingSubgroup ((𝓡 1).prod su2Model) (Circle × TauCeti.SU2)
      (electroweakHiggsVacuum r) ≠
    boundaryTrivialGaugeSubgroup ((𝓡 1).prod su2Model) (Circle × TauCeti.SU2) := by
  rw [ne_eq, brokenHiggsPreservingSubgroup_eq_boundaryTrivial_iff]
  intro hbot
  have hmem : electroweakEmHom (-1 : Circle) ∈
      MulAction.stabilizer (Circle × TauCeti.SU2) (electroweakHiggsVacuum r) :=
    (electroweak_mem_stabilizer_iff hr _).mpr rfl
  rw [hbot, Subgroup.mem_bot] at hmem
  have h1 : (-1 : Circle) = 1 := congrArg Prod.fst hmem
  have h1c : (-1 : ℂ) = 1 := congrArg Subtype.val h1
  norm_num at h1c

end ElectroweakCounterexample

end ConcreteHiggsPhases

end Papers.arxiv_2502_16151
