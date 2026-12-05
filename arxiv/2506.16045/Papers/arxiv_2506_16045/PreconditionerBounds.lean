module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linwan Feng, David Shirokoff, Wooyoung
   Choi, "Preconditioning and Linearly Implicit Time Integration for the Serre-Green-Naghdi
   Equations", arXiv:2506.16045v1, https://arxiv.org/abs/2506.16045v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16045.Defs
public import PaperLib.Analysis.Sobolev.ZeroNormalDiv
public import PaperLib.Analysis.Sobolev.PeriodicHDiv
public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSubspaceCorrection.PreconditionedCG
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

/-!
# Weak Bilinear Forms, Lax–Milgram Preconditioners, and Spectral Conditioning Bounds

Weak bilinear forms, strong-to-weak Green identities, Lax–Milgram Riesz preconditioner
operators, generalized eigenvalues, Rayleigh-quotient conditioning bounds, and discrete Galerkin
PCG convergence rates for the 2D SGN elliptic constraint operator (`arXiv:2506.16045v1`, standard
Lean axioms).

## Main declarations

* `jetVec`, `bilinAVal`, `bilinA`, `bilinBVal`, `bilinB`, `bilinAZeroNormalDiv`,
  `bilinBZeroNormalDiv`, `bilinAPeriodic`, `bilinBPeriodic`,
  `bilinAVal_eq_integral_precondBlockMatrix`, `bilinBVal_eq_integral_sgnBlockMatrix`,
  `integral_inner_precondPeriodicStrongOp_eq_bilinAVal`,
  `integral_inner_sgnPeriodicStrongOp_eq_bilinBVal`,
  `integral_inner_precondStrongOp_testFunction_eq_bilinAVal`,
  `integral_inner_sgnPlanarStrongOp_testFunction_eq_bilinBVal`,
  `variational_sandwich_sigmaStar`, `isCoercive_bilinA`, `isCoercive_bilinB`, `weakInvAG`,
  `weakInvGA`, `IsWeakGenEigenpair`, `condNum_bound_abstract`, `condNum_bound_zeroNormalDiv`,
  `genEigenvalue_mem_Icc_zeroNormalDiv`, `condNum_bound_periodicHDiv`,
  `genEigenvalue_mem_Icc_periodicHDiv`, `galerkinMat`, `posDef_galerkinMat_bilinA`,
  `posDef_galerkinMat_bilinB`, `l2CondNumber_pcgPrecondMatrix_galerkin_le`,
  `energyNorm_pcgIterate_galerkin_le_kappaUb`, `opCondNum_le_of_pos_coeffs`,
  `condNum_bound_sigmaStarStar`.

## Source correspondence

* Section 2.1 `(Def:G)`: `sgnPeriodicStrongOp`, `sgnPlanarStrongOp`.
* Section 3.1 `(3.1)`–`(3.2)`, `(Eq:Weakform)`, `(Eq:WeakformInvG)`, `(Eq:WeakGenEV)`:
  `bilinAVal`, `bilinA`, `bilinBVal`, `bilinB`, `precondPeriodicStrongOp`, strong-to-weak
  identities, coercivity, `weakInvAG`, `weakInvGA`, `IsWeakGenEigenpair`,
  `im_eq_zero_of_complexWeakGenEigenpair`.
* Section 3.2 `(eq:CGRate)`, `(Def:PCG_cond_num)`, `(Exp:RayleighQuotients)`, Remark 2
  (`rmk:meshInd`), Section 6.2 `(Eq:pcg_upperbound)`: `rayleighSet`, `rayleighMin`, `rayleighMax`,
  `opCondNum`, `galerkinMat`, `posDef_galerkinMat_bilinA`, `posDef_galerkinMat_bilinB`,
  `galerkin_genEigenvalue_mem_Icc`, `galerkin_complexGenEigenvalue_mem_Icc`,
  `l2CondNumber_pcgPrecondMatrix_galerkin_le`, `energyNorm_pcgIterate_galerkin_le_kappaUb`,
  `energyNorm_pcgIterate_zero_galerkin_le_kappaUb`.
* Section 4 Theorem 4.1 (`Thm:CondNumBnd`), Remarks 3–5 (`rmk:replacementcoeff`,
  `rmk:Rieszpreconditioner`): `bilinDualOp`, `solutionOfFunctional_comp_bilinDualOp_eq_weakInvAG`,
  `condNum_bound_abstract`, `genEigenvalue_mem_Icc_abstract`, `condNum_bound_zeroNormalDiv`,
  `genEigenvalue_mem_Icc_zeroNormalDiv`, `condNum_bound_periodicHDiv`,
  `genEigenvalue_mem_Icc_periodicHDiv`, `rayleighMin_pos_of_pos_coeffs`,
  `opCondNum_le_of_pos_coeffs`, `condNum_bound_sigmaStarStar`,
  `genEigenvalue_mem_Icc_sigmaStarStar`.
* Appendix A `(Eq:A_Blockform)`–`(Eq:B_Blockform)`, `(Eq:VarIneq)`, `(Eq:Ineq1)`: `jetVec`,
  `bilinAVal_eq_integral_precondBlockMatrix`, `bilinBVal_eq_integral_sgnBlockMatrix`,
  `integral_jetVec_le_of_ae_posSemidef`, `variational_sandwich_sigmaStar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16045

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix ComplexOrder Matrix.Norms.L2Operator Distributions
  Gradient

/-! ## Section 1: Weak Bilinear Forms and Block-Matrix Representations -/
section BilinearForms
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
variable (valL : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin 2)) 2 ν) (divL : H →L[ℝ] Lp ℝ 2 ν)
/-- Three-component value-divergence jet `(u₁(x), u₂(x), (∇ · u)(x))` at `x : X`. -/
noncomputable def jetVec (u : H) (x : X) : Fin 3 → ℝ :=
  ![(valL u x).ofLp 0, (valL u x).ofLp 1, divL u x]
/-- Definitional equation for `jetVec`. -/
theorem jetVec_def (u : H) (x : X) :
    jetVec valL divL u x = ![(valL u x).ofLp 0, (valL u x).ofLp 1, divL u x] := by rfl
/-- Zeroth coordinate of `jetVec`. -/
@[simp] theorem jetVec_0 (u : H) (x : X) : jetVec valL divL u x 0 = (valL u x).ofLp 0 := by rfl
/-- First coordinate of `jetVec`. -/
@[simp] theorem jetVec_1 (u : H) (x : X) : jetVec valL divL u x 1 = (valL u x).ofLp 1 := by rfl
/-- Divergence coordinate of `jetVec`. -/
@[simp] theorem jetVec_2 (u : H) (x : X) : jetVec valL divL u x 2 = divL u x := by rfl

/-- Integral value of the constant-coefficient preconditioner bilinear form `A[u, v]`. -/
noncomputable def bilinAVal (σ α : ℝ) (u v : H) : ℝ :=
  ∫ x, (σ * ⟪valL u x, valL v x⟫_ℝ + α * (divL v x * divL u x)) ∂ν
/-- Definitional equation for `bilinAVal`. -/
theorem bilinAVal_def (σ α : ℝ) (u v : H) : bilinAVal valL divL σ α u v =
    ∫ x, (σ * ⟪valL u x, valL v x⟫_ℝ + α * (divL v x * divL u x)) ∂ν := by rfl
/-- Decomposition of `bilinAVal` into weighted `L²` inner products of `valL` and `divL`. -/
theorem bilinAVal_eq_inner (σ α : ℝ) (u v : H) :
    bilinAVal valL divL σ α u v = σ * ⟪valL u, valL v⟫_ℝ + α * ⟪divL u, divL v⟫_ℝ := by
  have h2 : Integrable (fun x ↦ α * (divL v x * divL u x)) ν :=
    ((L2.integrable_inner (𝕜 := ℝ) (divL u) (divL v)).const_mul α).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial])
  rw [bilinAVal_def, integral_add ((L2.integrable_inner (valL u) (valL v)).const_mul σ) h2,
    integral_const_mul, integral_const_mul, L2.inner_def (valL u) (valL v),
    L2.inner_def (divL u) (divL v)]; rfl
/-- Continuous bilinear form `A[·, ·]` associated with the constant-coefficient preconditioner. -/
noncomputable def bilinA (σ α : ℝ) : H →L[ℝ] H →L[ℝ] ℝ := LinearMap.mkContinuous₂
  { toFun := fun u ↦ { toFun := fun v ↦ bilinAVal valL divL σ α u v
                       map_add' := fun _ _ ↦ by
                         simp only [bilinAVal_eq_inner, map_add, inner_add_right]; ring
                       map_smul' := fun _ _ ↦ by simp only [bilinAVal_eq_inner, map_smul,
                         inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring }
    map_add' := fun _ _ ↦ by ext; simp only [LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, bilinAVal_eq_inner, map_add, inner_add_left]; ring
    map_smul' := fun _ _ ↦ by ext; simp only [LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, bilinAVal_eq_inner, map_smul, inner_smul_left, conj_trivial,
      RingHom.id_apply, smul_eq_mul]; ring }
  (|σ| * ‖valL‖ ^ 2 + |α| * ‖divL‖ ^ 2) (fun u v ↦ by
    have h1 : |⟪valL u, valL v⟫_ℝ| ≤ ‖valL‖ ^ 2 * ‖u‖ * ‖v‖ := (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (valL.le_opNorm u) (valL.le_opNorm v) (norm_nonneg _) (by positivity)).trans_eq
        (by ring))
    have h2 : |⟪divL u, divL v⟫_ℝ| ≤ ‖divL‖ ^ 2 * ‖u‖ * ‖v‖ := (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (divL.le_opNorm u) (divL.le_opNorm v) (norm_nonneg _) (by positivity)).trans_eq
        (by ring))
    simp only [LinearMap.coe_mk, AddHom.coe_mk, bilinAVal_eq_inner, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    calc |σ| * |⟪valL u, valL v⟫_ℝ| + |α| * |⟪divL u, divL v⟫_ℝ|
        ≤ |σ| * (‖valL‖ ^ 2 * ‖u‖ * ‖v‖) + |α| * (‖divL‖ ^ 2 * ‖u‖ * ‖v‖) := add_le_add
          (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ = (|σ| * ‖valL‖ ^ 2 + |α| * ‖divL‖ ^ 2) * ‖u‖ * ‖v‖ := by ring)
/-- Evaluation of `bilinA` equals `bilinAVal`. -/
@[simp] theorem bilinA_apply (σ α : ℝ) (u v : H) :
    bilinA valL divL σ α u v = bilinAVal valL divL σ α u v := by rfl
/-- Integral value of the variable-coefficient Serre-Green-Naghdi bilinear form `B[u, v]`. -/
noncomputable def bilinBVal (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2)) (u v : H) : ℝ :=
  ∫ x, (η x * ⟪valL u x, valL v x⟫_ℝ + (1 / 3) * η x ^ 3 * (divL u x * divL v x) +
    (1 / 2) * η x ^ 2 * (divL v x * ⟪gradH x, valL u x⟫_ℝ) +
    (1 / 2) * η x ^ 2 * (divL u x * ⟪gradH x, valL v x⟫_ℝ) +
    η x * (⟪gradH x, valL u x⟫_ℝ * ⟪gradH x, valL v x⟫_ℝ)) ∂ν
/-- Definitional equation for `bilinBVal`. -/
theorem bilinBVal_def (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2)) (u v : H) :
    bilinBVal valL divL η gradH u v =
      ∫ x, (η x * ⟪valL u x, valL v x⟫_ℝ + (1 / 3) * η x ^ 3 * (divL u x * divL v x) +
        (1 / 2) * η x ^ 2 * (divL v x * ⟪gradH x, valL u x⟫_ℝ) +
        (1 / 2) * η x ^ 2 * (divL u x * ⟪gradH x, valL v x⟫_ℝ) +
        η x * (⟪gradH x, valL u x⟫_ℝ * ⟪gradH x, valL v x⟫_ℝ)) ∂ν := by rfl
/-- Pointwise $3 \times 3$ block-matrix representation of `bilinAVal`. -/
theorem bilinAVal_eq_integral_precondBlockMatrix (σ α : ℝ) (u v : H) :
    bilinAVal valL divL σ α u v = ∫ x, dotProduct (jetVec valL divL u x)
      ((precondBlockMatrix σ α).mulVec (jetVec valL divL v x)) ∂ν := by
  rw [bilinAVal_def]; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hne := fun {i j : Fin 3} (h : i ≠ j) ↦ precondBlockMatrix_apply_of_ne σ α h
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, Pi.star_apply,
    star_trivial, jetVec_0, jetVec_1, jetVec_2, Fin.isValue, precondBlockMatrix_00,
    precondBlockMatrix_11, precondBlockMatrix_22, hne (by decide : (0 : Fin 3) ≠ 1),
    hne (by decide : (0 : Fin 3) ≠ 2), hne (by decide : (1 : Fin 3) ≠ 0),
    hne (by decide : (1 : Fin 3) ≠ 2), hne (by decide : (2 : Fin 3) ≠ 0),
    hne (by decide : (2 : Fin 3) ≠ 1)]; ring
/-- Pointwise $3 \times 3$ block-matrix representation of `bilinBVal`. -/
theorem bilinBVal_eq_integral_sgnBlockMatrix (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2))
    (u v : H) : bilinBVal valL divL η gradH u v = ∫ x, dotProduct (jetVec valL divL u x)
      ((sgnBlockMatrix (η x) (gradH x)).mulVec (jetVec valL divL v x)) ∂ν := by
  rw [bilinBVal_def]; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec,
    Fin.sum_univ_three, Fin.sum_univ_two, Pi.star_apply, star_trivial, jetVec_0, jetVec_1,
    jetVec_2, Fin.isValue, sgnBlockMatrix_00, sgnBlockMatrix_01, sgnBlockMatrix_02,
    sgnBlockMatrix_10, sgnBlockMatrix_11, sgnBlockMatrix_12, sgnBlockMatrix_20,
    sgnBlockMatrix_21, sgnBlockMatrix_22]; ring
private theorem integrable_and_bound_jetVec_matrix (M : X → Matrix (Fin 3) (Fin 3) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hMm : ∀ i j, AEStronglyMeasurable (fun x ↦ M x i j) ν)
    (hMb : ∀ᵐ x ∂ν, ∀ i j, |M x i j| ≤ C) (u v : H) :
    Integrable (fun x ↦ dotProduct (jetVec valL divL u x) (M x *ᵥ jetVec valL divL v x)) ν ∧
      |∫ x, dotProduct (jetVec valL divL u x) (M x *ᵥ jetVec valL divL v x) ∂ν| ≤
        9 * C * (‖valL‖ + ‖divL‖) ^ 2 * ‖u‖ * ‖v‖ := by
  have hm (w : H) := (Lp.memLp (valL w)).norm.add (Lp.memLp (divL w)).norm
  let J (w : H) : Lp ℝ 2 ν := (hm w).toLp ((fun x ↦ ‖valL w x‖) + fun x ↦ ‖divL w x‖)
  have hJn (w : H) : ‖J w‖ ≤ (‖valL‖ + ‖divL‖) * ‖w‖ := by
    rw [Lp.norm_toLp]
    have hv := (Lp.memLp (valL w)).eLpNorm_lt_top; have hd := (Lp.memLp (divL w)).eLpNorm_lt_top
    have he1 := (eLpNorm_add_le (f := fun x ↦ ‖valL w x‖) (g := fun x ↦ ‖divL w x‖) (p := 2)
      (μ := ν) (by norm_num)).trans_eq (by rw [eLpNorm_norm _ (Lp.aestronglyMeasurable _),
        eLpNorm_norm _ (Lp.aestronglyMeasurable _)])
    have hto := (ENNReal.toReal_le_toReal (hm w).eLpNorm_lt_top.ne
      (ENNReal.add_lt_top.mpr ⟨hv, hd⟩).ne).mpr he1
    rw [ENNReal.toReal_add hv.ne hd.ne, ← Lp.norm_def, ← Lp.norm_def] at hto
    exact hto.trans ((add_le_add (valL.le_opNorm w) (divL.le_opNorm w)).trans_eq (by ring))
  have hae : (fun x ↦ ⟪J v x, J u x⟫_ℝ) =ᵐ[ν]
      fun x ↦ (‖valL u x‖ + ‖divL u x‖) * (‖valL v x‖ + ‖divL v x‖) :=
    ((hm u).coeFn_toLp).and ((hm v).coeFn_toLp) |>.mono fun _ ⟨hu, hv⟩ ↦ by
      simp only [J, RCLike.inner_apply, conj_trivial]; rw [hu, hv, Pi.add_apply, Pi.add_apply]
  have hdom := (L2.integrable_inner (J v) (J u)).congr hae
  have hjm (w : H) (i : Fin 3) : AEStronglyMeasurable (fun x ↦ jetVec valL divL w x i) ν := by
    have hp (k : Fin 2) := (EuclideanSpace.proj k : _ →L[ℝ] ℝ).continuous
      |>.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (valL w))
    fin_cases i <;> [exact hp 0; exact hp 1; exact Lp.aestronglyMeasurable (divL w)]
  have hjb (w : H) (x : X) (i : Fin 3) : |jetVec valL divL w x i| ≤ ‖valL w x‖ + ‖divL w x‖ := by
    have hc (j : Fin 2) : |(valL w x).ofLp j| ≤ ‖valL w x‖ + ‖divL w x‖ := ((Real.norm_eq_abs _
      ).symm.trans_le (PiLp.norm_apply_le (valL w x) j)).trans (le_add_of_nonneg_right
      (norm_nonneg _))
    fin_cases i <;> [exact hc 0; exact hc 1; simp [jetVec_2, Real.norm_eq_abs]]
  have hpt : ∀ᵐ x ∂ν, ‖dotProduct (jetVec valL divL u x) (M x *ᵥ jetVec valL divL v x)‖ ≤
      9 * C * ((‖valL u x‖ + ‖divL u x‖) * (‖valL v x‖ + ‖divL v x‖)) := hMb.mono fun x hx ↦ by
    rw [Real.norm_eq_abs, show dotProduct (jetVec valL divL u x) (M x *ᵥ jetVec valL divL v x) =
        ∑ i : Fin 3, ∑ j : Fin 3, jetVec valL divL u x i * (M x i j * jetVec valL divL v x j)
      by simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
      Finset.abs_sum_le_sum_abs _ _)).trans ?_
    calc ∑ i : Fin 3, ∑ j : Fin 3, |jetVec valL divL u x i * (M x i j * jetVec valL divL v x j)|
        ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, C * ((‖valL u x‖ + ‖divL u x‖) *
            (‖valL v x‖ + ‖divL v x‖)) := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum
          fun j _ ↦ by rw [abs_mul, abs_mul]; exact (mul_le_mul (hjb u x i) (mul_le_mul (hx i j)
            (hjb v x j) (abs_nonneg _) hC) (by positivity) (by positivity)).trans_eq (by ring)
      _ = 9 * C * ((‖valL u x‖ + ‖divL u x‖) * (‖valL v x‖ + ‖divL v x‖)) := by simp; ring
  have hint := (hdom.const_mul (9 * C)).mono' (by
    simp only [dotProduct, Matrix.mulVec]; exact Finset.aestronglyMeasurable_sum Finset.univ
      fun i _ ↦ (hjm u i).mul (Finset.aestronglyMeasurable_sum Finset.univ
        fun j _ ↦ (hMm i j).mul (hjm v j))) hpt
  refine ⟨hint, (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans <|
    (integral_mono_ae hint.norm (hdom.const_mul (9 * C)) hpt).trans ?_⟩
  rw [integral_const_mul, ← integral_congr_ae hae, ← L2.inner_def (J v) (J u)]
  exact ((mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (hJn v) (hJn u) (norm_nonneg _) (by positivity))
      (by positivity))).trans_eq (by ring)
private theorem sgnBlockMatrix_meas_and_bdd {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) : ∃ C : ℝ, 0 ≤ C ∧
      (∀ i j : Fin 3, AEStronglyMeasurable (fun x ↦ sgnBlockMatrix (η x) (gradH x) i j) ν) ∧
      (∀ᵐ x ∂ν, ∀ i j : Fin 3, |sgnBlockMatrix (η x) (gradH x) i j| ≤ C) := by
  let Mη := max |etaMax η ν| |etaMin η ν|; let Mg := max 0 (gradHMax gradH ν)
  have hMη0 : 0 ≤ Mη := le_max_of_le_left (abs_nonneg _); have hMg0 : 0 ≤ Mg := le_max_left 0 _
  let C := Mη * (1 + Mg ^ 2) + Mη ^ 2 * Mg + Mη ^ 3
  refine ⟨C, by positivity, fun i j ↦ ?_, ?_⟩
  · have hηm := hη.aestronglyMeasurable; have hgm (k : Fin 2) :=
      (EuclideanSpace.proj k : _ →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
        hgrad.aestronglyMeasurable
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Fin.reduceFinMk, sgnBlockMatrix_00, sgnBlockMatrix_01, sgnBlockMatrix_02, sgnBlockMatrix_10,
      sgnBlockMatrix_11, sgnBlockMatrix_12, sgnBlockMatrix_20, sgnBlockMatrix_21,
      sgnBlockMatrix_22] <;> first
      | exact hηm.mul ((aestronglyMeasurable_const (b := (1 : ℝ))).add ((hgm _).mul (hgm _)))
      | exact hηm.mul ((hgm _).mul (hgm _)) | exact (hηm.pow 3).const_mul (1 / 3 : ℝ)
      | exact ((hηm.pow 2).const_mul (1 / 2 : ℝ)).mul (hgm _)
  · refine ((etaMin_le_ae hη).and (ae_norm_le_gradHMax hgrad) |>.and (ae_le_etaMax hη)).mono
      fun x ⟨⟨h1, hxg⟩, h2⟩ i j ↦ ?_
    have hxη : |η x| ≤ Mη := abs_le.mpr
      ⟨(neg_le_neg (le_max_right |etaMax η ν| |etaMin η ν|)).trans ((neg_abs_le _).trans h1),
       h2.trans ((le_abs_self _).trans (le_max_left _ _))⟩
    have hgc (k : Fin 2) : |(gradH x).ofLp k| ≤ Mg := ((Real.norm_eq_abs _).symm.trans_le
      (PiLp.norm_apply_le (gradH x) k)).trans (hxg.trans (le_max_right 0 _))
    have hdiag (k : Fin 2) : |η x * (1 + (gradH x).ofLp k * (gradH x).ofLp k)| ≤ C := by
      rw [abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ 1 + (gradH x).ofLp k * (gradH x).ofLp k)]
      nlinarith [mul_le_mul hxη (by nlinarith [abs_le.mp (hgc k)] :
        1 + (gradH x).ofLp k * (gradH x).ofLp k ≤ 1 + Mg ^ 2) (by nlinarith) hMη0,
        mul_nonneg (sq_nonneg Mη) hMg0, pow_nonneg hMη0 3]
    have hoff : |η x * ((gradH x).ofLp 0 * (gradH x).ofLp 1)| ≤ C := by
      have hp : |(gradH x).ofLp 0| * |(gradH x).ofLp 1| ≤ Mg ^ 2 := by
        simpa [sq] using mul_le_mul (hgc 0) (hgc 1) (abs_nonneg _) hMg0
      rw [abs_mul, abs_mul]; nlinarith [mul_le_mul hxη hp (by positivity) hMη0,
        mul_nonneg (sq_nonneg Mη) hMg0, pow_nonneg hMη0 3]
    have hdiv (k : Fin 2) : |(1 / 2 : ℝ) * η x ^ 2 * (gradH x).ofLp k| ≤ C := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_pow]
      nlinarith [mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hxη 2) (hgc k) (abs_nonneg _)
        (sq_nonneg Mη), mul_nonneg hMη0 (by positivity : 0 ≤ 1 + Mg ^ 2), pow_nonneg hMη0 3]
    have h22 : |(1 / 3 : ℝ) * η x ^ 3| ≤ C := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 3), abs_pow]
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) hxη 3,
        mul_nonneg hMη0 (by positivity : 0 ≤ 1 + Mg ^ 2), mul_nonneg (sq_nonneg Mη) hMg0]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Fin.reduceFinMk, sgnBlockMatrix_00, sgnBlockMatrix_01, sgnBlockMatrix_02, sgnBlockMatrix_10,
      sgnBlockMatrix_11, sgnBlockMatrix_12, sgnBlockMatrix_20, sgnBlockMatrix_21,
      sgnBlockMatrix_22] <;> [exact hdiag 0; exact hoff; exact hdiv 0;
        (rw [mul_comm ((gradH x).ofLp 1)]; exact hoff); exact hdiag 1; exact hdiv 1;
        exact hdiv 0; exact hdiv 1; exact h22]
/-- Integrability of the pointwise quadratic/bilinear integrand of `precondBlockMatrix`. -/
theorem integrable_jetVec_precondBlockMatrix (σ α : ℝ) (u v : H) :
    Integrable (fun x ↦ dotProduct (jetVec valL divL u x)
      ((precondBlockMatrix σ α).mulVec (jetVec valL divL v x))) ν :=
  (integrable_and_bound_jetVec_matrix valL divL (fun _ ↦ precondBlockMatrix σ α)
    (C := max |σ| |α|) (by positivity) (fun _ _ ↦ aestronglyMeasurable_const)
    (Filter.Eventually.of_forall fun _ i j ↦ by fin_cases i <;> fin_cases j <;> simp) u v).1
/-- Integrability of the pointwise quadratic/bilinear integrand of `sgnBlockMatrix`. -/
theorem integrable_jetVec_sgnBlockMatrix {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (u v : H) :
    Integrable (fun x ↦ dotProduct (jetVec valL divL u x)
      ((sgnBlockMatrix (η x) (gradH x)).mulVec (jetVec valL divL v x))) ν :=
  let ⟨_, hC, hm, hb⟩ := sgnBlockMatrix_meas_and_bdd hη hgrad
  (integrable_and_bound_jetVec_matrix valL divL (fun x ↦ sgnBlockMatrix (η x) (gradH x))
    hC hm hb u v).1
/-- Symmetry of `bilinBVal`. -/
theorem bilinBVal_symm (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2)) (u v : H) :
    bilinBVal valL divL η gradH u v = bilinBVal valL divL η gradH v u := by
  simp only [bilinBVal_def]; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [real_inner_comm (valL u x) (valL v x)]; ring
private theorem bilinBVal_add_right {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (u v₁ v₂ : H) :
    bilinBVal valL divL η gradH u (v₁ + v₂) =
      bilinBVal valL divL η gradH u v₁ + bilinBVal valL divL η gradH u v₂ := by
  simp only [bilinBVal_eq_integral_sgnBlockMatrix]
  rw [← integral_add (integrable_jetVec_sgnBlockMatrix valL divL hη hgrad u v₁)
    (integrable_jetVec_sgnBlockMatrix valL divL hη hgrad u v₂)]
  refine integral_congr_ae (((Lp.coeFn_add (valL v₁) (valL v₂)).and
    (Lp.coeFn_add (divL v₁) (divL v₂))).mono fun x ⟨hv, hd⟩ ↦ ?_)
  dsimp only; rw [show jetVec valL divL (v₁ + v₂) x =
      jetVec valL divL v₁ x + jetVec valL divL v₂ x by
    simp only [jetVec_def, map_add]; rw [hv.trans rfl, hd.trans rfl]
    ext i; fin_cases i <;> rfl, Matrix.mulVec_add, dotProduct_add]
private theorem bilinBVal_smul_right (η : X → ℝ) (gradH : X → EuclideanSpace ℝ (Fin 2))
    (c : ℝ) (u v : H) :
    bilinBVal valL divL η gradH u (c • v) = c * bilinBVal valL divL η gradH u v := by
  simp only [bilinBVal_eq_integral_sgnBlockMatrix, ← integral_const_mul]
  refine integral_congr_ae (((Lp.coeFn_smul c (valL v)).and
    (Lp.coeFn_smul c (divL v))).mono fun x ⟨hv, hd⟩ ↦ ?_)
  dsimp only; rw [show jetVec valL divL (c • v) x = c • jetVec valL divL v x by
    simp only [jetVec_def, map_smul]; rw [hv.trans rfl, hd.trans rfl]
    ext i; fin_cases i <;> rfl, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
/-- Continuous bilinear form `B[·, ·]` associated with the variable-coefficient SGN operator. -/
noncomputable def bilinB {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) : H →L[ℝ] H →L[ℝ] ℝ := LinearMap.mkContinuous₂
  { toFun := fun u ↦ { toFun := fun v ↦ bilinBVal valL divL η gradH u v
                       map_add' := bilinBVal_add_right valL divL hη hgrad u
                       map_smul' := fun c v ↦ bilinBVal_smul_right valL divL η gradH c u v }
    map_add' := fun u₁ u₂ ↦ by ext v; simp [bilinBVal_symm _ _ _ _ (u₁ + u₂),
      bilinBVal_symm _ _ _ _ u₁, bilinBVal_symm _ _ _ _ u₂, bilinBVal_add_right valL divL hη hgrad]
    map_smul' := fun c u ↦ by ext v; simp [bilinBVal_symm _ _ _ _ (c • u),
      bilinBVal_symm _ _ _ _ u, bilinBVal_smul_right valL divL] }
  (9 * (Classical.choose (sgnBlockMatrix_meas_and_bdd hη hgrad)) * (‖valL‖ + ‖divL‖) ^ 2)
  (fun u v ↦ by
    have hs := Classical.choose_spec (sgnBlockMatrix_meas_and_bdd hη hgrad)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, bilinBVal_eq_integral_sgnBlockMatrix,
      Real.norm_eq_abs]
    exact (integrable_and_bound_jetVec_matrix valL divL (fun x ↦ sgnBlockMatrix (η x) (gradH x))
      hs.1 hs.2.1 hs.2.2 u v).2)
/-- Evaluation of `bilinB` equals `bilinBVal`. -/
@[simp] theorem bilinB_apply {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (u v : H) :
    bilinB valL divL hη hgrad u v = bilinBVal valL divL η gradH u v := by rfl
/-- Symmetry of the constant-coefficient preconditioner bilinear form `bilinA`. -/
theorem bilinA_symm (σ α : ℝ) (u v : H) :
    bilinA valL divL σ α u v = bilinA valL divL σ α v u := by
  simp only [bilinA_apply, bilinAVal_eq_inner, real_inner_comm]
/-- Symmetry of the Serre-Green-Naghdi continuous bilinear form `bilinB`. -/
theorem bilinB_symm {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (u v : H) :
    bilinB valL divL hη hgrad u v = bilinB valL divL hη hgrad v u :=
  bilinBVal_symm valL divL η gradH u v
/-- Loewner-to-variational comparison: `M₁ ≤ᵐ M₂` implies the integral inequality on jet forms. -/
theorem integral_jetVec_le_of_ae_posSemidef {M₁ M₂ : X → Matrix (Fin 3) (Fin 3) ℝ} (u : H)
    (h₁ : Integrable (fun x ↦ dotProduct (jetVec valL divL u x) (M₁ x *ᵥ jetVec valL divL u x)) ν)
    (h₂ : Integrable (fun x ↦ dotProduct (jetVec valL divL u x) (M₂ x *ᵥ jetVec valL divL u x)) ν)
    (hpsd : ∀ᵐ x ∂ν, (M₂ x - M₁ x).PosSemidef) :
    ∫ x, dotProduct (jetVec valL divL u x) (M₁ x *ᵥ jetVec valL divL u x) ∂ν ≤
      ∫ x, dotProduct (jetVec valL divL u x) (M₂ x *ᵥ jetVec valL divL u x) ∂ν :=
  integral_mono_ae h₁ h₂ (hpsd.mono fun x hx ↦ by
    have hnn := hx.dotProduct_mulVec_nonneg (jetVec valL divL u x)
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hnn; exact sub_nonneg.mp hnn)
/-- Variational sandwich inequality for any `(σ, α, γ) ∈ feasibleSetS η gradH ν` with `0 < γ`. -/
theorem variational_sandwich_of_mem_feasibleSetS
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) {σ α γ : ℝ} (hγ : 0 < γ)
    (hmem : (σ, α, γ) ∈ feasibleSetS η gradH ν) (u : H) :
    γ⁻¹ * bilinAVal valL divL σ α u u ≤ bilinBVal valL divL η gradH u u ∧
      bilinBVal valL divL η gradH u u ≤ bilinAVal valL divL σ α u u := by
  rw [mem_feasibleSetS_iff] at hmem
  have hB := integrable_jetVec_sgnBlockMatrix valL divL hη hgrad u u
  have hA := integrable_jetVec_precondBlockMatrix valL divL σ α u u
  refine ⟨?_, ?_⟩
  · have hcmp := integral_jetVec_le_of_ae_posSemidef valL divL u
      (by simpa only [← smul_precondBlockMatrix] using
        integrable_jetVec_precondBlockMatrix valL divL (γ⁻¹ * σ) (γ⁻¹ * α) u u) hB
      (hmem.mono fun _ ⟨_, h2⟩ ↦ by
        have hs := h2.smul (inv_nonneg.mpr hγ.le)
        rwa [smul_sub, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul] at hs)
    rw [← bilinBVal_eq_integral_sgnBlockMatrix] at hcmp
    rwa [show ∫ x, dotProduct (jetVec valL divL u x)
        ((γ⁻¹ • precondBlockMatrix σ α) *ᵥ jetVec valL divL u x) ∂ν =
        γ⁻¹ * bilinAVal valL divL σ α u u by
      rw [bilinAVal_eq_integral_precondBlockMatrix, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
        simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul])] at hcmp
  · rw [bilinBVal_eq_integral_sgnBlockMatrix, bilinAVal_eq_integral_precondBlockMatrix]
    exact integral_jetVec_le_of_ae_posSemidef valL divL u hB hA (hmem.mono fun _ h ↦ h.1)
/-- Variational sandwich `(kappaUb)⁻¹ A*[u, u] ≤ B[u, u] ≤ A*[u, u]` for `(sigmaStar, alphaStar)`.
-/
theorem variational_sandwich_sigmaStar [NeZero ν]
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) (u : H) :
    (kappaUb η gradH ν)⁻¹ *
        bilinAVal valL divL (sigmaStar η gradH ν) (alphaStar η gradH ν) u u ≤
      bilinBVal valL divL η gradH u u ∧ bilinBVal valL divL η gradH u u ≤
      bilinAVal valL divL (sigmaStar η gradH ν) (alphaStar η gradH ν) u u :=
  variational_sandwich_of_mem_feasibleSetS valL divL hη hgrad (kappaUb_pos hη hgrad hmin)
    (mem_feasibleSetS_sigmaStar hη hgrad hmin) u
/-- Diagonal formula for `bilinAVal` in terms of `L²` norms of `valL u` and `divL u`. -/
theorem bilinAVal_self_eq (σ α : ℝ) (u : H) :
    bilinAVal valL divL σ α u u = σ * ‖valL u‖ ^ 2 + α * ‖divL u‖ ^ 2 := by
  rw [bilinAVal_eq_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
/-- Lower and upper graph-norm bounds `min σ α * ‖u‖² ≤ A[u, u] ≤ max σ α * ‖u‖²`. -/
theorem bilinAVal_self_bounds_of_norm_sq (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    (σ α : ℝ) (u : H) : min σ α * ‖u‖ ^ 2 ≤ bilinAVal valL divL σ α u u ∧
      bilinAVal valL divL σ α u u ≤ max σ α * ‖u‖ ^ 2 := by
  rw [bilinAVal_self_eq, hnorm u]
  exact ⟨by nlinarith [min_le_left σ α, min_le_right σ α, sq_nonneg ‖valL u‖, sq_nonneg ‖divL u‖],
    by nlinarith [le_max_left σ α, le_max_right σ α, sq_nonneg ‖valL u‖, sq_nonneg ‖divL u‖]⟩
/-- Coercivity of `bilinA` whenever `σ > 0`, `α > 0`, and `H` carries the graph norm. -/
theorem isCoercive_bilinA (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) : IsCoercive (bilinA valL divL σ α) :=
  ⟨min σ α, lt_min hσ hα, fun u ↦ by rw [bilinA_apply, mul_assoc, ← sq]; exact
    (bilinAVal_self_bounds_of_norm_sq valL divL hnorm σ α u).1⟩
/-- Strict positive definiteness of `bilinA` for `σ > 0` and `α > 0` on nonzero vectors. -/
theorem bilinA_pos_of_ne_zero (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) {u : H} (hu : u ≠ 0) : 0 < bilinA valL divL σ α u u :=
  (mul_pos (lt_min hσ hα) (pow_pos (norm_pos_iff.mpr hu) 2)).trans_le
    (bilinAVal_self_bounds_of_norm_sq valL divL hnorm σ α u).1
/-- Coercivity of `bilinB` under `L^∞` depth/gradient bounds and `0 < etaMin η ν`. -/
theorem isCoercive_bilinB [NeZero ν] (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) :
    IsCoercive (bilinB valL divL hη hgrad) := by
  refine ⟨(kappaUb η gradH ν)⁻¹ * min (sigmaStar η gradH ν) (alphaStar η gradH ν),
    mul_pos (inv_pos.mpr (kappaUb_pos hη hgrad hmin))
      (lt_min (sigmaStar_pos hη hgrad hmin) (alphaStar_pos hη hmin)), fun u ↦ ?_⟩
  rw [bilinB_apply, mul_assoc, mul_assoc, ← sq]
  exact (mul_le_mul_of_nonneg_left (bilinAVal_self_bounds_of_norm_sq valL divL hnorm
    (sigmaStar η gradH ν) (alphaStar η gradH ν) u).1
    (inv_nonneg.mpr (kappaUb_pos hη hgrad hmin).le)).trans
    (variational_sandwich_sigmaStar valL divL hη hgrad hmin u).1
/-- Strict positive definiteness of `bilinB` on nonzero vectors when `0 < etaMin η ν`. -/
theorem bilinB_pos_of_ne_zero [NeZero ν] (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) {u : H} (hu : u ≠ 0) :
    0 < bilinB valL divL hη hgrad u u :=
  let ⟨_, hc, hle⟩ := isCoercive_bilinB valL divL hnorm hη hgrad hmin
  (mul_pos (mul_pos hc (norm_pos_iff.mpr hu)) (norm_pos_iff.mpr hu)).trans_le (hle u)
end BilinearForms

/-! ### Concrete Specializations and Strong-to-Weak Integration by Parts -/
section ConcreteAndStrongToWeak
/-- Constant-coefficient preconditioner bilinear form on `SobolevH0Div.Space volume Ω`. -/
noncomputable def bilinAZeroNormalDiv (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (σ α : ℝ) :
    SobolevH0Div.Space volume Ω →L[ℝ] SobolevH0Div.Space volume Ω →L[ℝ] ℝ :=
  bilinA (SobolevH0Div.valueL (μ := volume) (Ω := Ω))
    (SobolevH0Div.divL (μ := volume) (Ω := Ω)) σ α
/-- Evaluation of `bilinAZeroNormalDiv` in terms of `bilinAVal`. -/
@[simp] theorem bilinAZeroNormalDiv_apply (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (σ α : ℝ)
    (u v : SobolevH0Div.Space volume Ω) : bilinAZeroNormalDiv Ω σ α u v = bilinAVal
      (SobolevH0Div.valueL (μ := volume) (Ω := Ω)) (SobolevH0Div.divL (μ := volume) (Ω := Ω))
      σ α u v := by rfl
/-- Variable-coefficient Serre-Green-Naghdi bilinear form on `SobolevH0Div.Space volume Ω`. -/
noncomputable def bilinBZeroNormalDiv (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    {gradH : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ (volume.restrict Ω)) (hgrad : MemLp gradH ∞ (volume.restrict Ω)) :
    SobolevH0Div.Space volume Ω →L[ℝ] SobolevH0Div.Space volume Ω →L[ℝ] ℝ :=
  bilinB (SobolevH0Div.valueL (μ := volume) (Ω := Ω))
    (SobolevH0Div.divL (μ := volume) (Ω := Ω)) hη hgrad
/-- Evaluation of `bilinBZeroNormalDiv` in terms of `bilinBVal`. -/
@[simp] theorem bilinBZeroNormalDiv_apply (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    {gradH : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ (volume.restrict Ω)) (hgrad : MemLp gradH ∞ (volume.restrict Ω))
    (u v : SobolevH0Div.Space volume Ω) : bilinBZeroNormalDiv Ω hη hgrad u v = bilinBVal
      (SobolevH0Div.valueL (μ := volume) (Ω := Ω)) (SobolevH0Div.divL (μ := volume) (Ω := Ω))
      η gradH u v := by rfl
/-- Constant-coefficient preconditioner bilinear form on `PeriodicHDiv.Space 2 L`. -/
noncomputable def bilinAPeriodic (L : Fin 2 → ℝ) [∀ i, Fact (0 < L i)] (σ α : ℝ) :
    PeriodicHDiv.Space 2 L →L[ℝ] PeriodicHDiv.Space 2 L →L[ℝ] ℝ :=
  bilinA (PeriodicHDiv.valueL (d := 2) (L := L)) (PeriodicHDiv.divL (d := 2) (L := L)) σ α
/-- Evaluation of `bilinAPeriodic` in terms of `bilinAVal`. -/
@[simp] theorem bilinAPeriodic_apply (L : Fin 2 → ℝ) [∀ i, Fact (0 < L i)] (σ α : ℝ)
    (u v : PeriodicHDiv.Space 2 L) : bilinAPeriodic L σ α u v = bilinAVal
      (PeriodicHDiv.valueL (d := 2) (L := L)) (PeriodicHDiv.divL (d := 2) (L := L))
      σ α u v := by rfl
/-- Variable-coefficient Serre-Green-Naghdi bilinear form on `PeriodicHDiv.Space 2 L`. -/
noncomputable def bilinBPeriodic (L : Fin 2 → ℝ) [∀ i, Fact (0 < L i)]
    {η : PeriodicHDiv.RectTorus 2 L → ℝ}
    {gradH : PeriodicHDiv.RectTorus 2 L → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ volume) (hgrad : MemLp gradH ∞ volume) :
    PeriodicHDiv.Space 2 L →L[ℝ] PeriodicHDiv.Space 2 L →L[ℝ] ℝ :=
  bilinB (PeriodicHDiv.valueL (d := 2) (L := L)) (PeriodicHDiv.divL (d := 2) (L := L)) hη hgrad
/-- Evaluation of `bilinBPeriodic` in terms of `bilinBVal`. -/
@[simp] theorem bilinBPeriodic_apply (L : Fin 2 → ℝ) [∀ i, Fact (0 < L i)]
    {η : PeriodicHDiv.RectTorus 2 L → ℝ}
    {gradH : PeriodicHDiv.RectTorus 2 L → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ volume) (hgrad : MemLp gradH ∞ volume) (u v : PeriodicHDiv.Space 2 L) :
    bilinBPeriodic L hη hgrad u v = bilinBVal (PeriodicHDiv.valueL (d := 2) (L := L))
      (PeriodicHDiv.divL (d := 2) (L := L)) η gradH u v := by rfl
/-- Classical strong constant-coefficient operator `σ v - α ∇_per (∇_per · v)` on the torus. -/
noncomputable def precondPeriodicStrongOp (L : Fin 2 → ℝ) (σ α : ℝ)
    (v : PeriodicHDiv.RectTorus 2 L → EuclideanSpace ℝ (Fin 2))
    (z : PeriodicHDiv.RectTorus 2 L) : EuclideanSpace ℝ (Fin 2) :=
  σ • v z - α • PeriodicHDiv.periodicGrad L (PeriodicHDiv.periodicDiv L v) z
/-- Definitional equation for `precondPeriodicStrongOp`. -/
theorem precondPeriodicStrongOp_def (L : Fin 2 → ℝ) (σ α : ℝ)
    (v : PeriodicHDiv.RectTorus 2 L → EuclideanSpace ℝ (Fin 2)) (z : PeriodicHDiv.RectTorus 2 L) :
    precondPeriodicStrongOp L σ α v z =
      σ • v z - α • PeriodicHDiv.periodicGrad L (PeriodicHDiv.periodicDiv L v) z := by rfl
/-- Classical strong variable-coefficient SGN elliptic operator on the rectangular torus. -/
noncomputable def sgnPeriodicStrongOp (L : Fin 2 → ℝ) (η h : PeriodicHDiv.RectTorus 2 L → ℝ)
    (v : PeriodicHDiv.RectTorus 2 L → EuclideanSpace ℝ (Fin 2))
    (z : PeriodicHDiv.RectTorus 2 L) : EuclideanSpace ℝ (Fin 2) := η z • v z -
  PeriodicHDiv.periodicGrad L (fun w ↦ (1 / 3) * η w ^ 3 * PeriodicHDiv.periodicDiv L v w) z -
  PeriodicHDiv.periodicGrad L
    (fun w ↦ (1 / 2) * η w ^ 2 * ⟪PeriodicHDiv.periodicGrad L h w, v w⟫_ℝ) z +
  ((1 / 2) * η z ^ 2 * PeriodicHDiv.periodicDiv L v z) • PeriodicHDiv.periodicGrad L h z +
  (η z * ⟪PeriodicHDiv.periodicGrad L h z, v z⟫_ℝ) • PeriodicHDiv.periodicGrad L h z
/-- Definitional equation for `sgnPeriodicStrongOp`. -/
theorem sgnPeriodicStrongOp_def (L : Fin 2 → ℝ) (η h : PeriodicHDiv.RectTorus 2 L → ℝ)
    (v : PeriodicHDiv.RectTorus 2 L → EuclideanSpace ℝ (Fin 2)) (z : PeriodicHDiv.RectTorus 2 L) :
    sgnPeriodicStrongOp L η h v z = η z • v z - PeriodicHDiv.periodicGrad L
        (fun w ↦ (1 / 3) * η w ^ 3 * PeriodicHDiv.periodicDiv L v w) z -
      PeriodicHDiv.periodicGrad L
        (fun w ↦ (1 / 2) * η w ^ 2 * ⟪PeriodicHDiv.periodicGrad L h w, v w⟫_ℝ) z +
      ((1 / 2) * η z ^ 2 * PeriodicHDiv.periodicDiv L v z) • PeriodicHDiv.periodicGrad L h z +
      (η z * ⟪PeriodicHDiv.periodicGrad L h z, v z⟫_ℝ) • PeriodicHDiv.periodicGrad L h z := by rfl
private theorem contDiff_inner_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EuclideanSpace ℝ (Fin 2)} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ⟪f x, g x⟫_ℝ) := by
  have hc (F : E → EuclideanSpace ℝ (Fin 2)) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (i : Fin 2) :=
    (EuclideanSpace.proj i : _ →L[ℝ] ℝ).contDiff.comp hF
  rw [show (fun x ↦ ⟪f x, g x⟫_ℝ) = (fun x ↦ (f x).ofLp 0 * (g x).ofLp 0) +
      fun x ↦ (f x).ofLp 1 * (g x).ofLp 1 by ext x; rw [real_inner_comm,
        EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two]]
  exact ((hc f hf 0).mul (hc g hg 0)).add ((hc f hf 1).mul (hc g hg 1))
private theorem isSmoothPeriodic_inner_two {L : Fin 2 → ℝ}
    {f g : PeriodicHDiv.RectTorus 2 L → EuclideanSpace ℝ (Fin 2)}
    (hf : PeriodicHDiv.IsSmoothPeriodic L f) (hg : PeriodicHDiv.IsSmoothPeriodic L g) :
    PeriodicHDiv.IsSmoothPeriodic L (fun z ↦ ⟪f z, g z⟫_ℝ) :=
  PeriodicHDiv.isSmoothPeriodic_iff.mpr <| contDiff_inner_two
    (PeriodicHDiv.isSmoothPeriodic_iff.mp hf) (PeriodicHDiv.isSmoothPeriodic_iff.mp hg)
private theorem isSmoothPeriodic_smul_fun {L : Fin 2 → ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : PeriodicHDiv.RectTorus 2 L → ℝ}
    {f : PeriodicHDiv.RectTorus 2 L → F} (hc : PeriodicHDiv.IsSmoothPeriodic L c)
    (hf : PeriodicHDiv.IsSmoothPeriodic L f) :
    PeriodicHDiv.IsSmoothPeriodic L (fun z ↦ c z • f z) :=
  PeriodicHDiv.isSmoothPeriodic_iff.mpr <|
    (PeriodicHDiv.isSmoothPeriodic_iff.mp hc).smul (PeriodicHDiv.isSmoothPeriodic_iff.mp hf)
private theorem integral_periodic_ibp_zero {L : Fin 2 → ℝ} [∀ i, Fact (0 < L i)]
    {u : PeriodicHDiv.RectTorus 2 L → EuclideanSpace ℝ (Fin 2)}
    (hu : PeriodicHDiv.IsSmoothPeriodic L u) {φ : PeriodicHDiv.RectTorus 2 L → ℝ}
    (hφ : PeriodicHDiv.IsSmoothPeriodic L φ) :
    ∫ z, (⟪u z, PeriodicHDiv.periodicGrad L φ z⟫_ℝ + PeriodicHDiv.periodicDiv L u z * φ z) = 0 :=
  PeriodicHDiv.integral_inner_periodicGrad_add_periodicDiv_mul_eq_zero
    ((PeriodicHDiv.isSmoothPeriodic_iff.mp hu).of_le (WithTop.coe_le_coe.mpr le_top)) hφ
private theorem integral_periodic_eq_of_ibp {L : Fin 2 → ℝ} [∀ i, Fact (0 < L i)]
    {F_L F_R : PeriodicHDiv.RectTorus 2 L → ℝ} (hL : PeriodicHDiv.IsSmoothPeriodic L F_L)
    (hR : PeriodicHDiv.IsSmoothPeriodic L F_R) (hdiff : ∫ z, (F_L z - F_R z) = 0) :
    ∫ z, F_L z = ∫ z, F_R z := by rw [← sub_eq_zero,
  ← integral_sub ((hL.memLp 1).integrable le_rfl) ((hR.memLp 1).integrable le_rfl), hdiff]
/-- Periodic strong-to-weak Green identity for the constant-coefficient preconditioner. -/
theorem integral_inner_precondPeriodicStrongOp_eq_bilinAVal
    {L : Fin 2 → ℝ} [∀ i, Fact (0 < L i)] (σ α : ℝ)
    {u v : PeriodicHDiv.RectTorus 2 L → EuclideanSpace ℝ (Fin 2)}
    (hu : PeriodicHDiv.IsSmoothPeriodic L u) (hv : PeriodicHDiv.IsSmoothPeriodic L v) :
    ∫ z, ⟪u z, precondPeriodicStrongOp L σ α v z⟫_ℝ =
      bilinAVal (PeriodicHDiv.valueL (d := 2) (L := L)) (PeriodicHDiv.divL (d := 2) (L := L)) σ α
        (PeriodicHDiv.ofSmoothPeriodic u hu) (PeriodicHDiv.ofSmoothPeriodic v hv) := by
  let R : PeriodicHDiv.RectTorus 2 L → ℝ := fun z ↦
    σ * ⟪u z, v z⟫_ℝ + α * (PeriodicHDiv.periodicDiv L v z * PeriodicHDiv.periodicDiv L u z)
  have hL : PeriodicHDiv.IsSmoothPeriodic L fun z ↦ ⟪u z, precondPeriodicStrongOp L σ α v z⟫_ℝ :=
    isSmoothPeriodic_inner_two hu
      ((hv.smul (c := σ)).sub (hv.periodicDiv.periodicGrad.smul (c := α)))
  have hR : PeriodicHDiv.IsSmoothPeriodic L R := ((isSmoothPeriodic_inner_two hu hv).smul
    (c := σ)).add ((hv.periodicDiv.mul hu.periodicDiv).smul (c := α))
  rw [integral_periodic_eq_of_ibp hL hR (by
    rw [show (fun z ↦ ⟪u z, precondPeriodicStrongOp L σ α v z⟫_ℝ - R z) = fun z ↦ (-α) *
        (⟪u z, PeriodicHDiv.periodicGrad L (PeriodicHDiv.periodicDiv L v) z⟫_ℝ +
          PeriodicHDiv.periodicDiv L u z * PeriodicHDiv.periodicDiv L v z) by
        ext z; simp only [precondPeriodicStrongOp_def, R, inner_sub_right, inner_smul_right]
        ring]
    rw [integral_const_mul, integral_periodic_ibp_zero hu hv.periodicDiv, mul_zero]),
    bilinAVal_def]
  refine integral_congr_ae ?_
  filter_upwards [PeriodicHDiv.value_ofSmoothPeriodic_ae u hu,
    PeriodicHDiv.value_ofSmoothPeriodic_ae v hv, PeriodicHDiv.div_ofSmoothPeriodic_ae u hu,
    PeriodicHDiv.div_ofSmoothPeriodic_ae v hv] with z hvu hvv hdu hdv
  simp only [PeriodicHDiv.valueL_apply, PeriodicHDiv.divL_apply, hvu, hvv, hdu, hdv, R]
/-- Periodic strong-to-weak Green identity for the variable-coefficient SGN operator. -/
theorem integral_inner_sgnPeriodicStrongOp_eq_bilinBVal
    {L : Fin 2 → ℝ} [∀ i, Fact (0 < L i)] {η h : PeriodicHDiv.RectTorus 2 L → ℝ}
    {u v : PeriodicHDiv.RectTorus 2 L → EuclideanSpace ℝ (Fin 2)}
    (hη : PeriodicHDiv.IsSmoothPeriodic L η) (hh : PeriodicHDiv.IsSmoothPeriodic L h)
    (hu : PeriodicHDiv.IsSmoothPeriodic L u) (hv : PeriodicHDiv.IsSmoothPeriodic L v) :
    ∫ z, ⟪u z, sgnPeriodicStrongOp L η h v z⟫_ℝ =
      bilinBVal (PeriodicHDiv.valueL (d := 2) (L := L))
        (PeriodicHDiv.divL (d := 2) (L := L)) η (PeriodicHDiv.periodicGrad L h)
        (PeriodicHDiv.ofSmoothPeriodic u hu) (PeriodicHDiv.ofSmoothPeriodic v hv) := by
  let gh := PeriodicHDiv.periodicGrad L h; let du := PeriodicHDiv.periodicDiv L u
  let dv := PeriodicHDiv.periodicDiv L v
  have hghv := isSmoothPeriodic_inner_two hh.periodicGrad hv
  have hghu := isSmoothPeriodic_inner_two hh.periodicGrad hu
  have hη2 : PeriodicHDiv.IsSmoothPeriodic L (fun w ↦ (1 / 2) * η w ^ 2) := by
    convert (hη.mul hη).smul (c := (1 / 2 : ℝ)) using 1; ext w; simp [sq]
  have hη3 : PeriodicHDiv.IsSmoothPeriodic L (fun w ↦ (1 / 3) * η w ^ 3) := by
    convert ((hη.mul hη).mul hη).smul (c := (1 / 3 : ℝ)) using 1; ext w; simp [pow_succ]
  let φ₁ := fun w ↦ (1 / 3) * η w ^ 3 * dv w; let φ₂ := fun w ↦ (1 / 2) * η w ^ 2 * ⟪gh w, v w⟫_ℝ
  have hφ₁ : PeriodicHDiv.IsSmoothPeriodic L φ₁ := hη3.mul hv.periodicDiv
  have hφ₂ : PeriodicHDiv.IsSmoothPeriodic L φ₂ := hη2.mul hghv
  have hL : PeriodicHDiv.IsSmoothPeriodic L fun z ↦ ⟪u z, sgnPeriodicStrongOp L η h v z⟫_ℝ :=
    isSmoothPeriodic_inner_two hu <| ((((isSmoothPeriodic_smul_fun hη hv).sub
      hφ₁.periodicGrad).sub hφ₂.periodicGrad).add
      (isSmoothPeriodic_smul_fun (hη2.mul hv.periodicDiv) hh.periodicGrad)).add
      (isSmoothPeriodic_smul_fun (hη.mul hghv) hh.periodicGrad)
  let R : PeriodicHDiv.RectTorus 2 L → ℝ := fun z ↦ η z * ⟪u z, v z⟫_ℝ +
    (1 / 3) * η z ^ 3 * (du z * dv z) + (1 / 2) * η z ^ 2 * (dv z * ⟪gh z, u z⟫_ℝ) +
    (1 / 2) * η z ^ 2 * (du z * ⟪gh z, v z⟫_ℝ) + η z * (⟪gh z, u z⟫_ℝ * ⟪gh z, v z⟫_ℝ)
  have hR : PeriodicHDiv.IsSmoothPeriodic L R :=
    ((((hη.mul (isSmoothPeriodic_inner_two hu hv)).add
      (hη3.mul (hu.periodicDiv.mul hv.periodicDiv))).add (hη2.mul (hv.periodicDiv.mul hghu))).add
      (hη2.mul (hu.periodicDiv.mul hghv))).add (hη.mul (hghu.mul hghv))
  have hI (φ : _ → ℝ) (hφ : PeriodicHDiv.IsSmoothPeriodic L φ) :
      Integrable (fun z ↦ ⟪u z, PeriodicHDiv.periodicGrad L φ z⟫_ℝ + du z * φ z) volume :=
    (((isSmoothPeriodic_inner_two hu hφ.periodicGrad).add
      (hu.periodicDiv.mul hφ)).memLp 1).integrable le_rfl
  rw [integral_periodic_eq_of_ibp hL hR (by
    rw [show (fun z ↦ ⟪u z, sgnPeriodicStrongOp L η h v z⟫_ℝ - R z) = fun z ↦
        -((⟪u z, PeriodicHDiv.periodicGrad L φ₁ z⟫_ℝ + du z * φ₁ z) +
          (⟪u z, PeriodicHDiv.periodicGrad L φ₂ z⟫_ℝ + du z * φ₂ z)) by
        ext z; simp only [sgnPeriodicStrongOp_def, R, φ₁, φ₂, gh, du, dv, inner_add_right,
          inner_sub_right, inner_smul_right,
          real_inner_comm (u z) (PeriodicHDiv.periodicGrad L h z)]; ring]
    rw [integral_neg, integral_add (hI φ₁ hφ₁) (hI φ₂ hφ₂), integral_periodic_ibp_zero hu hφ₁,
      integral_periodic_ibp_zero hu hφ₂, add_zero, neg_zero]), bilinBVal_def]
  refine integral_congr_ae ?_
  filter_upwards [PeriodicHDiv.value_ofSmoothPeriodic_ae u hu,
    PeriodicHDiv.value_ofSmoothPeriodic_ae v hv, PeriodicHDiv.div_ofSmoothPeriodic_ae u hu,
    PeriodicHDiv.div_ofSmoothPeriodic_ae v hv] with z hvu hvv hdu hdv
  simp only [PeriodicHDiv.valueL_apply, PeriodicHDiv.divL_apply,
    hvu, hvv, hdu, hdv, R, gh, du, dv]
/-- Classical Euclidean divergence `tr(Df(x))` of a planar vector field. -/
noncomputable def planarDiv (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
  (fderiv ℝ v x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
/-- Definitional equation for `planarDiv`. -/
theorem planarDiv_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : planarDiv v x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (fderiv ℝ v x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by rfl
/-- Classical strong constant-coefficient preconditioner operator `σ v - α ∇(∇ · v)` on `ℝ²`. -/
noncomputable def precondStrongOp (σ α : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  σ • v x - α • gradient (planarDiv v) x
/-- Definitional equation for `precondStrongOp`. -/
theorem precondStrongOp_def (σ α : ℝ) (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    precondStrongOp σ α v x = σ • v x - α • gradient (planarDiv v) x := by rfl
/-- Classical strong variable-coefficient Serre-Green-Naghdi elliptic operator on `ℝ²`. -/
noncomputable def sgnPlanarStrongOp (η h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  η x • v x - gradient (fun y ↦ (1 / 3) * η y ^ 3 * planarDiv v y) x -
    gradient (fun y ↦ (1 / 2) * η y ^ 2 * ⟪gradient h y, v y⟫_ℝ) x +
    ((1 / 2) * η x ^ 2 * planarDiv v x) • gradient h x +
    (η x * ⟪gradient h x, v x⟫_ℝ) • gradient h x
/-- Definitional equation for `sgnPlanarStrongOp`. -/
theorem sgnPlanarStrongOp_def (η h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    sgnPlanarStrongOp η h v x =
      η x • v x - gradient (fun y ↦ (1 / 3) * η y ^ 3 * planarDiv v y) x -
        gradient (fun y ↦ (1 / 2) * η y ^ 2 * ⟪gradient h y, v y⟫_ℝ) x +
        ((1 / 2) * η x ^ 2 * planarDiv v x) • gradient h x +
        (η x * ⟪gradient h x, v x⟫_ℝ) • gradient h x := by rfl
private theorem contDiff_gradient_top {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) : ContDiff ℝ (⊤ : ℕ∞) (gradient h) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp
    (hh.fderiv_right (m := (⊤ : ℕ∞)) le_rfl)
private theorem integrable_inner_testFunction {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (Φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2)))
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hF : Continuous F) :
    Integrable (fun x ↦ ⟪(Φ : EuclideanSpace ℝ (Fin 2) → _) x, F x⟫_ℝ) volume :=
  (Φ.continuous.inner hF).integrable_of_hasCompactSupport
    (Φ.hasCompactSupport.mono fun _ hx h0 ↦ hx (by simp [h0]))
private theorem integrable_div_mul_testFunction {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (Φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : Continuous ψ) :
    Integrable (fun x ↦ TestFunction.divergenceCLM Φ x * ψ x) volume :=
  ((TestFunction.divergenceCLM Φ).continuous.mul hψ).integrable_of_hasCompactSupport
    ((TestFunction.divergenceCLM Φ).hasCompactSupport.mono fun _ hx h0 ↦ hx (by simp [h0]))
private theorem integral_inner_gradient_add_div_mul_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (Φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) : ∫ x, (⟪(Φ : EuclideanSpace ℝ (Fin 2) → _) x, gradient ψ x⟫_ℝ +
      TestFunction.divergenceCLM Φ x * ψ x) = 0 := by
  have hw := TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := Ω)
    ((hψ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn)
  rw [integral_add (integrable_inner_testFunction Φ (contDiff_gradient_top hψ).continuous)
    (integrable_div_mul_testFunction Φ hψ.continuous),
    show (fun x ↦ ⟪(Φ : _ → _) x, gradient ψ x⟫_ℝ) = fun x ↦ (innerSL ℝ (gradient ψ x)) (Φ x) by
      ext x; rw [innerSL_apply_apply, real_inner_comm],
    show (∫ x, TestFunction.divergenceCLM Φ x * ψ x) = -∫ x, (innerSL ℝ (gradient ψ x)) (Φ x) by
      simpa only [smul_eq_mul] using hw.integral_divergenceCLM_smul_eq_neg_integral Φ,
    add_neg_cancel]
private theorem setIntegral_eq_of_ibp {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (Φ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))) {F_L F_R : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hFL : Integrable F_L volume) (hFR : Integrable F_R volume) (hzL : ∀ x, Φ x = 0 → F_L x = 0)
    (hzR : ∀ x, Φ x = 0 → TestFunction.divergenceCLM Φ x = 0 → F_R x = 0)
    (hdiff : ∫ x, (F_L x - F_R x) = 0) : (∫ x in Ω, F_L x) = ∫ x in Ω, F_R x := by
  have hcompl {F : _ → ℝ} (hz : ∀ x, Φ x = 0 → TestFunction.divergenceCLM Φ x = 0 → F x = 0) :
      (∫ x in Ω, F x) = ∫ x, F x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hz x
      (image_eq_zero_of_notMem_tsupport fun hs ↦ hx (Φ.tsupport_subset hs))
      (image_eq_zero_of_notMem_tsupport fun hs ↦
        hx ((TestFunction.divergenceCLM Φ).tsupport_subset hs))
  rw [hcompl (fun x hΦ _ ↦ hzL x hΦ), hcompl hzR, ← sub_eq_zero, ← integral_sub hFL hFR, hdiff]
/-- Strong-to-weak Green identity on `SobolevH0Div.Space volume Ω` for test vector fields under
`precondStrongOp`. -/
theorem integral_inner_precondStrongOp_testFunction_eq_bilinAVal
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (σ α : ℝ) (Φ Ψ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))) :
    ∫ x in Ω, ⟪(Φ : EuclideanSpace ℝ (Fin 2) → _) x, precondStrongOp σ α Ψ x⟫_ℝ =
      bilinAVal (SobolevH0Div.valueL (μ := volume) (Ω := Ω))
        (SobolevH0Div.divL (μ := volume) (Ω := Ω)) σ α
        (SobolevH0Div.ofTestFunction Φ) (SobolevH0Div.ofTestFunction Ψ) := by
  have hdivΨ : planarDiv (Ψ : _ → _) = TestFunction.divergenceCLM Ψ :=
    funext fun x ↦ (TestFunction.divergenceCLM_apply Ψ x).symm
  let F_R := fun x ↦ σ * ⟪(Φ : _ → _) x, Ψ x⟫_ℝ +
    α * (TestFunction.divergenceCLM Ψ x * TestFunction.divergenceCLM Φ x)
  have hFL : Integrable (fun x ↦ ⟪(Φ : _ → _) x, precondStrongOp σ α Ψ x⟫_ℝ) volume :=
    integrable_inner_testFunction Φ <| by
      have := (contDiff_gradient_top (TestFunction.divergenceCLM Ψ).contDiff).continuous
      convert (by fun_prop : Continuous fun x ↦
        σ • Ψ x - α • gradient (TestFunction.divergenceCLM Ψ) x) using 1
      ext x; simp only [precondStrongOp_def, hdivΨ]
  have hFR : Integrable F_R volume := ((integrable_inner_testFunction Φ Ψ.continuous).const_mul
    σ).add (((integrable_div_mul_testFunction Φ (TestFunction.divergenceCLM Ψ).continuous).congr
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)).const_mul α)
  rw [setIntegral_eq_of_ibp Φ hFL hFR (fun _ h0 ↦ by simp [h0])
      (fun _ h0 hd ↦ by dsimp only [F_R]; rw [h0, hd]; simp)
      (by rw [show (fun x ↦ ⟪(Φ : _ → _) x, precondStrongOp σ α Ψ x⟫_ℝ - F_R x) = fun x ↦ (-α) *
              (⟪(Φ : _ → _) x, gradient (TestFunction.divergenceCLM Ψ) x⟫_ℝ +
                TestFunction.divergenceCLM Φ x * TestFunction.divergenceCLM Ψ x) by
            ext x; simp only [F_R, precondStrongOp_def, hdivΨ, inner_sub_right, inner_smul_right]
            ring, integral_const_mul,
          integral_inner_gradient_add_div_mul_eq_zero Φ (TestFunction.divergenceCLM Ψ).contDiff,
          mul_zero]), bilinAVal_def]
  refine integral_congr_ae ?_
  filter_upwards [SobolevH0Div.value_ofTestFunction_ae (μ := volume) Φ,
    SobolevH0Div.value_ofTestFunction_ae (μ := volume) Ψ,
    SobolevH0Div.div_ofTestFunction_ae (μ := volume) Φ,
    SobolevH0Div.div_ofTestFunction_ae (μ := volume) Ψ] with x hvΦ hvΨ hdΦ hdΨ
  simp only [SobolevH0Div.valueL_apply, SobolevH0Div.divL_apply, hvΦ, hvΨ, hdΦ, hdΨ, F_R]
/-- Strong-to-weak Green identity on `SobolevH0Div.Space volume Ω` for test vector fields under
`sgnPlanarStrongOp`. -/
theorem integral_inner_sgnPlanarStrongOp_testFunction_eq_bilinBVal
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {η h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (Φ Ψ : 𝓓(Ω, EuclideanSpace ℝ (Fin 2))) :
    ∫ x in Ω, ⟪(Φ : EuclideanSpace ℝ (Fin 2) → _) x, sgnPlanarStrongOp η h Ψ x⟫_ℝ =
      bilinBVal (SobolevH0Div.valueL (μ := volume) (Ω := Ω))
        (SobolevH0Div.divL (μ := volume) (Ω := Ω)) η (gradient h)
        (SobolevH0Div.ofTestFunction Φ) (SobolevH0Div.ofTestFunction Ψ) := by
  have hdivΨ : planarDiv (Ψ : _ → _) = TestFunction.divergenceCLM Ψ :=
    funext fun x ↦ (TestFunction.divergenceCLM_apply Ψ x).symm
  have hgh := contDiff_gradient_top hh
  let ψ₁ := fun y ↦ (1 / 3) * η y ^ 3 * TestFunction.divergenceCLM Ψ y
  let ψ₂ := fun y ↦ (1 / 2) * η y ^ 2 * ⟪gradient h y, Ψ y⟫_ℝ
  have hψ₁ : ContDiff ℝ (⊤ : ℕ∞) ψ₁ :=
    (contDiff_const.mul (hη.pow 3)).mul (TestFunction.divergenceCLM Ψ).contDiff
  have hψ₂ : ContDiff ℝ (⊤ : ℕ∞) ψ₂ :=
    (contDiff_const.mul (hη.pow 2)).mul (contDiff_inner_two hgh Ψ.contDiff)
  let F_R := fun x ↦ η x * ⟪(Φ : _ → _) x, Ψ x⟫_ℝ +
    (1 / 3) * η x ^ 3 * (TestFunction.divergenceCLM Φ x * TestFunction.divergenceCLM Ψ x) +
    (1 / 2) * η x ^ 2 * (TestFunction.divergenceCLM Ψ x * ⟪gradient h x, Φ x⟫_ℝ) +
    (1 / 2) * η x ^ 2 * (TestFunction.divergenceCLM Φ x * ⟪gradient h x, Ψ x⟫_ℝ) +
    η x * (⟪gradient h x, Φ x⟫_ℝ * ⟪gradient h x, Ψ x⟫_ℝ)
  have hFL : Integrable (fun x ↦ ⟪(Φ : _ → _) x, sgnPlanarStrongOp η h Ψ x⟫_ℝ) volume :=
    integrable_inner_testFunction Φ <| by
      have := hη.continuous; have := hgh.continuous
      have := (contDiff_gradient_top hψ₁).continuous
      have := (contDiff_gradient_top hψ₂).continuous
      convert (by fun_prop : Continuous fun x ↦ η x • Ψ x - gradient ψ₁ x - gradient ψ₂ x +
          ((1 / 2) * η x ^ 2 * TestFunction.divergenceCLM Ψ x) • gradient h x +
          (η x * ⟪gradient h x, Ψ x⟫_ℝ) • gradient h x) using 1
      ext x; simp only [sgnPlanarStrongOp_def, hdivΨ, ψ₁, ψ₂]
  have hFR : Integrable F_R volume := by
    have := hη.continuous; have := hgh.continuous
    refine ((integrable_inner_testFunction Φ (by fun_prop : Continuous fun x ↦ η x • Ψ x +
      ((1 / 2) * η x ^ 2 * TestFunction.divergenceCLM Ψ x + η x * ⟪gradient h x, Ψ x⟫_ℝ) •
        gradient h x)).add (integrable_div_mul_testFunction Φ
      (by fun_prop : Continuous fun x ↦ ψ₁ x + ψ₂ x))).congr (Filter.Eventually.of_forall
      fun x ↦ ?_)
    dsimp only [ψ₁, ψ₂, F_R]; simp only [Pi.add_apply, inner_add_right, inner_smul_right,
      real_inner_comm (Φ x) (gradient h x)]; ring
  have hI {ψ : _ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
      Integrable (fun x ↦ ⟪(Φ : _ → _) x, gradient ψ x⟫_ℝ +
        TestFunction.divergenceCLM Φ x * ψ x) volume :=
    (integrable_inner_testFunction Φ (contDiff_gradient_top hψ).continuous).add
      (integrable_div_mul_testFunction Φ hψ.continuous)
  rw [setIntegral_eq_of_ibp Φ hFL hFR (fun _ h0 ↦ by simp [h0])
      (fun _ h0 hd ↦ by dsimp only [F_R]; rw [h0, hd]; simp)
      (by rw [show (fun x ↦ ⟪(Φ : _ → _) x, sgnPlanarStrongOp η h Ψ x⟫_ℝ - F_R x) = fun x ↦
              -((⟪(Φ : _ → _) x, gradient ψ₁ x⟫_ℝ + TestFunction.divergenceCLM Φ x * ψ₁ x) +
                (⟪(Φ : _ → _) x, gradient ψ₂ x⟫_ℝ + TestFunction.divergenceCLM Φ x * ψ₂ x)) by
            ext x; have hp1 : (fun y ↦ (1 / 3) * η y ^ 3 * planarDiv (Ψ : _ → _) y) = ψ₁ := by
              rw [hdivΨ]
            have hp2 := congr_fun hdivΨ x; simp only [F_R, sgnPlanarStrongOp_def, hp1, hp2,
              ψ₁, ψ₂, inner_add_right, inner_sub_right, inner_smul_right,
              real_inner_comm (Φ x) (gradient h x)]; ring,
          integral_neg, integral_add (hI hψ₁) (hI hψ₂),
          integral_inner_gradient_add_div_mul_eq_zero Φ hψ₁,
          integral_inner_gradient_add_div_mul_eq_zero Φ hψ₂, add_zero, neg_zero]), bilinBVal_def]
  refine integral_congr_ae ?_
  filter_upwards [SobolevH0Div.value_ofTestFunction_ae (μ := volume) Φ,
    SobolevH0Div.value_ofTestFunction_ae (μ := volume) Ψ,
    SobolevH0Div.div_ofTestFunction_ae (μ := volume) Φ,
    SobolevH0Div.div_ofTestFunction_ae (μ := volume) Ψ] with x hvΦ hvΨ hdΦ hdΨ
  simp only [SobolevH0Div.valueL_apply, SobolevH0Div.divL_apply, hvΦ, hvΨ, hdΦ, hdΨ, F_R]
end ConcreteAndStrongToWeak

/-! ## Section 2: Lax–Milgram Weak Operators, Riesz Preconditioner, and Generalized Eigenvalues -/

section LaxMilgramAndEigenvalues
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
variable (valL : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin 2)) 2 ν) (divL : H →L[ℝ] Lp ℝ 2 ν)
/-- Continuous linear map into the strong dual induced by a continuous bilinear form. -/
def bilinDualOp (B : H →L[ℝ] H →L[ℝ] ℝ) : H →L[ℝ] StrongDual ℝ H := B
/-- Definitional equation for `bilinDualOp`. -/
theorem bilinDualOp_def (B : H →L[ℝ] H →L[ℝ] ℝ) : bilinDualOp B = B := by rfl
/-- Evaluation of `bilinDualOp`. -/
@[simp] theorem bilinDualOp_apply (B : H →L[ℝ] H →L[ℝ] ℝ) (u v : H) :
    bilinDualOp B u v = B u v := by rfl
/-- Lax–Milgram weak preconditioned operator `A⁻¹ G_{η,h} : H →L[ℝ] H`. -/
noncomputable def weakInvAG [CompleteSpace H]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) : H →L[ℝ] H :=
  (isCoercive_bilinA valL divL hnorm hσ hα).solutionOfFunctional.comp
    (bilinDualOp (bilinB valL divL hη hgrad))
/-- Definitional equation for `weakInvAG`. -/
theorem weakInvAG_def [CompleteSpace H] (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) : weakInvAG valL divL hnorm hσ hα hη hgrad =
      (isCoercive_bilinA valL divL hnorm hσ hα).solutionOfFunctional.comp
        (bilinDualOp (bilinB valL divL hη hgrad)) := by rfl
/-- Riesz-preconditioner factorization of `weakInvAG` via `solutionOfFunctional`. -/
theorem solutionOfFunctional_comp_bilinDualOp_eq_weakInvAG [CompleteSpace H]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) :
    (isCoercive_bilinA valL divL hnorm hσ hα).solutionOfFunctional.comp
        (bilinDualOp (bilinB valL divL hη hgrad)) =
      weakInvAG valL divL hnorm hσ hα hη hgrad := by rfl
/-- Defining variational identity `A[weakInvAG f, v] = B[f, v]` for all `f, v : H`. -/
theorem bilinA_weakInvAG [CompleteSpace H]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (f v : H) :
    bilinA valL divL σ α (weakInvAG valL divL hnorm hσ hα hη hgrad f) v =
      bilinB valL divL hη hgrad f v := by
  rw [weakInvAG_def, ContinuousLinearMap.comp_apply,
    IsCoercive.apply_solutionOfFunctional_eq, bilinDualOp_apply]
/-- Uniqueness characterization of `weakInvAG f` via `A[w, v] = B[f, v]`. -/
theorem eq_weakInvAG_iff [CompleteSpace H]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) {w f : H} :
    w = weakInvAG valL divL hnorm hσ hα hη hgrad f ↔
      ∀ v : H, bilinA valL divL σ α w v = bilinB valL divL hη hgrad f v :=
  ⟨fun h v ↦ by rw [h, bilinA_weakInvAG],
    fun h ↦ (isCoercive_bilinA valL divL hnorm hσ hα).eq_solutionOfFunctional h⟩
/-- Lax–Milgram weak inverse operator `G_{η,h}⁻¹ A : H →L[ℝ] H`. -/
noncomputable def weakInvGA [CompleteSpace H] [NeZero ν]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2) (σ α : ℝ)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) : H →L[ℝ] H :=
  (isCoercive_bilinB valL divL hnorm hη hgrad hmin).solutionOfFunctional.comp
    (bilinDualOp (bilinA valL divL σ α))
/-- Definitional equation for `weakInvGA`. -/
theorem weakInvGA_def [CompleteSpace H] [NeZero ν]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2) (σ α : ℝ)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) :
    weakInvGA valL divL hnorm σ α hη hgrad hmin =
      (isCoercive_bilinB valL divL hnorm hη hgrad hmin).solutionOfFunctional.comp
        (bilinDualOp (bilinA valL divL σ α)) := by rfl
/-- Defining variational identity `B[weakInvGA f, v] = A[f, v]` for all `f, v : H`. -/
theorem bilinB_weakInvGA [CompleteSpace H] [NeZero ν]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2) (σ α : ℝ)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) (f v : H) :
    bilinB valL divL hη hgrad (weakInvGA valL divL hnorm σ α hη hgrad hmin f) v =
      bilinA valL divL σ α f v := by
  rw [weakInvGA_def, ContinuousLinearMap.comp_apply,
    IsCoercive.apply_solutionOfFunctional_eq, bilinDualOp_apply]
/-- Uniqueness characterization of `weakInvGA f` via `B[w, v] = A[f, v]`. -/
theorem eq_weakInvGA_iff [CompleteSpace H] [NeZero ν]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2) (σ α : ℝ)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) {w f : H} :
    w = weakInvGA valL divL hnorm σ α hη hgrad hmin f ↔
      ∀ v : H, bilinB valL divL hη hgrad w v = bilinA valL divL σ α f v :=
  ⟨fun h v ↦ by rw [h, bilinB_weakInvGA],
    fun h ↦ (isCoercive_bilinB valL divL hnorm hη hgrad hmin).eq_solutionOfFunctional h⟩
/-- Right-inverse identity `(A⁻¹ G_{η,h}) ∘ (G_{η,h}⁻¹ A) = id`. -/
@[simp] theorem weakInvAG_comp_weakInvGA [CompleteSpace H] [NeZero ν]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) :
    (weakInvAG valL divL hnorm hσ hα hη hgrad).comp
      (weakInvGA valL divL hnorm σ α hη hgrad hmin) = ContinuousLinearMap.id ℝ H := by
  ext f; symm; rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, eq_weakInvAG_iff]
  intro v; rw [bilinB_weakInvGA]
/-- Left-inverse identity `(G_{η,h}⁻¹ A) ∘ (A⁻¹ G_{η,h}) = id`. -/
@[simp] theorem weakInvGA_comp_weakInvAG [CompleteSpace H] [NeZero ν]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) :
    (weakInvGA valL divL hnorm σ α hη hgrad hmin).comp
      (weakInvAG valL divL hnorm hσ hα hη hgrad) = ContinuousLinearMap.id ℝ H := by
  ext f; symm; rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, eq_weakInvGA_iff]
  intro v; rw [bilinA_weakInvAG]
/-- Weak generalized eigenpair `(u, eigVal)` for bilinear forms `(B_A, B_G)`. -/
def IsWeakGenEigenpair (B_A B_G : H →L[ℝ] H →L[ℝ] ℝ) (u : H) (eigVal : ℝ) : Prop :=
  u ≠ 0 ∧ ∀ v : H, eigVal * B_A u v = B_G u v
/-- Definitional equation for `IsWeakGenEigenpair`. -/
theorem isWeakGenEigenpair_def (B_A B_G : H →L[ℝ] H →L[ℝ] ℝ) (u : H) (eigVal : ℝ) :
    IsWeakGenEigenpair B_A B_G u eigVal = (u ≠ 0 ∧ ∀ v : H, eigVal * B_A u v = B_G u v) := by rfl
/-- Characterization of `IsWeakGenEigenpair`. -/
@[simp] theorem isWeakGenEigenpair_iff (B_A B_G : H →L[ℝ] H →L[ℝ] ℝ) (u : H) (eigVal : ℝ) :
    IsWeakGenEigenpair B_A B_G u eigVal ↔ u ≠ 0 ∧ ∀ v : H, eigVal * B_A u v = B_G u v := by rfl
/-- Equivalence between `λ A[u, v] = B[u, v]` and `weakInvAG u = λ • u`. -/
theorem isWeakGenEigenpair_iff_weakInvAG [CompleteSpace H]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (u : H) (eigVal : ℝ) :
    IsWeakGenEigenpair (bilinA valL divL σ α) (bilinB valL divL hη hgrad) u eigVal ↔
      u ≠ 0 ∧ weakInvAG valL divL hnorm hσ hα hη hgrad u = eigVal • u := by
  rw [isWeakGenEigenpair_iff, eq_comm (a := weakInvAG valL divL hnorm hσ hα hη hgrad u),
    eq_weakInvAG_iff]
  exact and_congr_right' (forall_congr' fun _ ↦ by rw [map_smul, smul_apply, smul_eq_mul])
private theorem im_eq_zero_of_complex_mul_real_eq_real {z : ℂ} {a b : ℝ} (ha : a ≠ 0)
    (h : z * (a : ℂ) = (b : ℂ)) : z.im = 0 :=
  (mul_eq_zero.mp (by simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_add] using congr_arg Complex.im h)).resolve_right ha
/-- Reality of complexified weak generalized eigenpairs for symmetric positive-definite forms. -/
theorem im_eq_zero_of_complexWeakGenEigenpair (B_A B_G : H →L[ℝ] H →L[ℝ] ℝ)
    (hA_symm : ∀ u v : H, B_A u v = B_A v u) (hG_symm : ∀ u v : H, B_G u v = B_G v u)
    (hA_pos : ∀ u : H, u ≠ 0 → 0 < B_A u u) {u_re u_im : H} (hu : (u_re, u_im) ≠ (0, 0))
    {eigVal : ℂ} (heig : ∀ v : H, eigVal * ((B_A u_re v : ℂ) + Complex.I * (B_A u_im v : ℂ)) =
      (B_G u_re v : ℂ) + Complex.I * (B_G u_im v : ℂ)) :
    eigVal.im = 0 ∧ eigVal = (eigVal.re : ℂ) ∧ (IsWeakGenEigenpair B_A B_G u_re eigVal.re ∨
      IsWeakGenEigenpair B_A B_G u_im eigVal.re) := by classical
  have hne : u_re ≠ 0 ∨ u_im ≠ 0 := by by_contra h0; push Not at h0; exact hu (Prod.ext h0.1 h0.2)
  have hAnn (w : H) : 0 ≤ B_A w w := if hw : w = 0 then by simp [hw] else (hA_pos w hw).le
  have hden : 0 < B_A u_re u_re + B_A u_im u_im :=
    hne.elim (fun h ↦ by linarith [hA_pos u_re h, hAnn u_im])
      (fun h ↦ by linarith [hAnn u_re, hA_pos u_im h])
  have hsum : eigVal * ((B_A u_re u_re + B_A u_im u_im : ℝ) : ℂ) =
      ((B_G u_re u_re + B_G u_im u_im : ℝ) : ℂ) := by
    have h1 := heig u_re; rw [hA_symm u_im u_re, hG_symm u_im u_re] at h1; push_cast
    linear_combination h1 + congr_arg (fun z : ℂ ↦ -Complex.I * z) (heig u_im) +
      (eigVal * (B_A u_im u_im : ℂ) - (B_G u_im u_im : ℂ)) * Complex.I_sq
  have him := im_eq_zero_of_complex_mul_real_eq_real hden.ne' hsum
  have hr : eigVal = (eigVal.re : ℂ) := Complex.ext rfl him
  refine ⟨him, hr, hne.elim
    (fun h ↦ Or.inl ⟨h, fun v ↦ by
      have hv := heig v; rw [hr] at hv; simpa using congr_arg Complex.re hv⟩)
    (fun h ↦ Or.inr ⟨h, fun v ↦ by
      have hv := heig v; rw [hr] at hv; simpa using congr_arg Complex.im hv⟩)⟩
end LaxMilgramAndEigenvalues

/-! ## Section 3: Rayleigh Quotients, Operator Condition Number, and Conditioning Bounds -/
section RayleighAndCondNum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
variable (valL : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin 2)) 2 ν) (divL : H →L[ℝ] Lp ℝ 2 ν)
/-- Generalized Rayleigh quotient set `{B_G u u / B_A u u | u ≠ 0}`. -/
def rayleighSet (B_A B_G : H →L[ℝ] H →L[ℝ] ℝ) : Set ℝ :=
  {q : ℝ | ∃ u : H, u ≠ 0 ∧ q = B_G u u / B_A u u}
/-- Definitional equation for `rayleighSet`. -/
theorem rayleighSet_def (B_A B_G : H →L[ℝ] H →L[ℝ] ℝ) :
    rayleighSet B_A B_G = {q : ℝ | ∃ u : H, u ≠ 0 ∧ q = B_G u u / B_A u u} := by rfl
/-- Membership characterization for `rayleighSet`. -/
@[simp] theorem mem_rayleighSet_iff (B_A B_G : H →L[ℝ] H →L[ℝ] ℝ) (q : ℝ) :
    q ∈ rayleighSet B_A B_G ↔ ∃ u : H, u ≠ 0 ∧ q = B_G u u / B_A u u := by rfl
/-- Infimum of generalized Rayleigh quotients `μ_min = inf_{u ≠ 0} B_G[u, u] / B_A[u, u]`. -/
noncomputable def rayleighMin (B_A B_G : H →L[ℝ] H →L[ℝ] ℝ) : ℝ := sInf (rayleighSet B_A B_G)
/-- Definitional equation for `rayleighMin`. -/
theorem rayleighMin_def (B_A B_G : H →L[ℝ] H →L[ℝ] ℝ) :
    rayleighMin B_A B_G = sInf (rayleighSet B_A B_G) := by rfl
/-- Supremum of generalized Rayleigh quotients `μ_max = sup_{u ≠ 0} B_G[u, u] / B_A[u, u]`. -/
noncomputable def rayleighMax (B_A B_G : H →L[ℝ] H →L[ℝ] ℝ) : ℝ := sSup (rayleighSet B_A B_G)
/-- Definitional equation for `rayleighMax`. -/
theorem rayleighMax_def (B_A B_G : H →L[ℝ] H →L[ℝ] ℝ) :
    rayleighMax B_A B_G = sSup (rayleighSet B_A B_G) := by rfl
/-- Operator conditioning number `κ_A(G) = μ_max / μ_min` defined via Rayleigh extrema. -/
noncomputable def opCondNum (B_A B_G : H →L[ℝ] H →L[ℝ] ℝ) : ℝ :=
  rayleighMax B_A B_G / rayleighMin B_A B_G
/-- Definitional equation for `opCondNum`. -/
theorem opCondNum_def (B_A B_G : H →L[ℝ] H →L[ℝ] ℝ) :
    opCondNum B_A B_G = rayleighMax B_A B_G / rayleighMin B_A B_G := by rfl
private theorem rayleigh_bounds_of_sandwich [Nontrivial H] (B_A B_G : H →L[ℝ] H →L[ℝ] ℝ)
    (hA_pos : ∀ u : H, u ≠ 0 → 0 < B_A u u) {μ L : ℝ} (hμ : 0 < μ)
    (hsand : ∀ u : H, μ * B_A u u ≤ B_G u u ∧ B_G u u ≤ L * B_A u u) :
    μ ≤ rayleighMin B_A B_G ∧ rayleighMin B_A B_G ≤ rayleighMax B_A B_G ∧
      rayleighMax B_A B_G ≤ L ∧ 1 ≤ opCondNum B_A B_G ∧ opCondNum B_A B_G ≤ L / μ ∧
      (∀ w : H, rayleighMin B_A B_G * B_A w w ≤ B_G w w ∧
        B_G w w ≤ rayleighMax B_A B_G * B_A w w) ∧
      (∀ u : H, ∀ eigVal : ℝ, IsWeakGenEigenpair B_A B_G u eigVal →
        μ ≤ eigVal ∧ eigVal ≤ L) := by classical
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H)
  have hne : (rayleighSet B_A B_G).Nonempty := ⟨B_G u₀ u₀ / B_A u₀ u₀, u₀, hu₀, rfl⟩
  have hIcc : ∀ q ∈ rayleighSet B_A B_G, μ ≤ q ∧ q ≤ L := fun q ⟨u, hu, hq⟩ ↦ hq ▸
    ⟨(le_div_iff₀ (hA_pos u hu)).mpr (hsand u).1, (div_le_iff₀ (hA_pos u hu)).mpr (hsand u).2⟩
  have hbddL : BddBelow (rayleighSet B_A B_G) := ⟨μ, fun q hq ↦ (hIcc q hq).1⟩
  have hbddU : BddAbove (rayleighSet B_A B_G) := ⟨L, fun q hq ↦ (hIcc q hq).2⟩
  have hmin_ge : μ ≤ rayleighMin B_A B_G := le_csInf hne fun q hq ↦ (hIcc q hq).1
  have hmax_le : rayleighMax B_A B_G ≤ L := csSup_le hne fun q hq ↦ (hIcc q hq).2
  have hle : rayleighMin B_A B_G ≤ rayleighMax B_A B_G :=
    (csInf_le hbddL hne.some_mem).trans (le_csSup hbddU hne.some_mem)
  refine ⟨hmin_ge, hle, hmax_le,
    by rw [opCondNum_def, one_le_div (hμ.trans_le hmin_ge)]; exact hle,
    by rw [opCondNum_def, div_le_div_iff₀ (hμ.trans_le hmin_ge) hμ]
       exact mul_le_mul hmax_le hmin_ge hμ.le (hμ.le.trans (hmin_ge.trans hle |>.trans hmax_le)),
    fun w ↦ if hw : w = 0 then by simp [hw] else
      ⟨(le_div_iff₀ (hA_pos w hw)).mp (csInf_le hbddL ⟨w, hw, rfl⟩),
       (div_le_iff₀ (hA_pos w hw)).mp (le_csSup hbddU ⟨w, hw, rfl⟩)⟩,
    fun u eigVal ⟨hu, heig⟩ ↦ hIcc eigVal ⟨u, hu, (eq_div_iff (hA_pos u hu).ne').mpr (heig u)⟩⟩
private theorem variational_sandwich_bilin_of_mem {η : X → ℝ}
    {gradH : X → EuclideanSpace ℝ (Fin 2)} (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν)
    {σ α γ : ℝ} (hγ : 0 < γ) (hmem : (σ, α, γ) ∈ feasibleSetS η gradH ν) (u : H) :
    γ⁻¹ * bilinA valL divL σ α u u ≤ bilinB valL divL hη hgrad u u ∧
      bilinB valL divL hη hgrad u u ≤ 1 * bilinA valL divL σ α u u := by
  have hs := variational_sandwich_of_mem_feasibleSetS valL divL hη hgrad hγ hmem u
  rw [bilinA_apply, bilinB_apply, one_mul]; exact hs
private theorem condNum_and_eig_of_mem_feasibleSetS [Nontrivial H]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2) {η : X → ℝ}
    {gradH : X → EuclideanSpace ℝ (Fin 2)} (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν)
    {σ α γ : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hγ : 0 < γ)
    (hmem : (σ, α, γ) ∈ feasibleSetS η gradH ν) :
    let B_A := bilinA valL divL σ α; let B_G := bilinB valL divL hη hgrad
    (γ⁻¹ ≤ rayleighMin B_A B_G ∧ rayleighMin B_A B_G ≤ rayleighMax B_A B_G ∧
      rayleighMax B_A B_G ≤ 1 ∧ 1 ≤ opCondNum B_A B_G ∧ opCondNum B_A B_G ≤ γ) ∧
      (∀ u eigVal, IsWeakGenEigenpair B_A B_G u eigVal → γ⁻¹ ≤ eigVal ∧ eigVal ≤ 1) := by
  have hR := rayleigh_bounds_of_sandwich (bilinA valL divL σ α) (bilinB valL divL hη hgrad)
    (fun _ hu ↦ bilinA_pos_of_ne_zero valL divL hnorm hσ hα hu) (inv_pos.mpr hγ)
    (fun u ↦ variational_sandwich_bilin_of_mem valL divL hη hgrad hγ hmem u)
  exact ⟨⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1,
    by simpa only [one_div, inv_inv] using hR.2.2.2.2.1⟩, hR.2.2.2.2.2.2⟩
/-- Abstract Hilbert-space conditioning bound for `(sigmaStar, alphaStar)`. -/
theorem condNum_bound_abstract [Nontrivial H] [NeZero ν]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) :
    let B_A := bilinA valL divL (sigmaStar η gradH ν) (alphaStar η gradH ν)
    let B_G := bilinB valL divL hη hgrad
    (kappaUb η gradH ν)⁻¹ ≤ rayleighMin B_A B_G ∧
      rayleighMin B_A B_G ≤ rayleighMax B_A B_G ∧ rayleighMax B_A B_G ≤ 1 ∧
      1 ≤ opCondNum B_A B_G ∧ opCondNum B_A B_G ≤ kappaUb η gradH ν :=
  (condNum_and_eig_of_mem_feasibleSetS valL divL hnorm hη hgrad (sigmaStar_pos hη hgrad hmin)
    (alphaStar_pos hη hmin) (kappaUb_pos hη hgrad hmin)
    (mem_feasibleSetS_sigmaStar hη hgrad hmin)).1
/-- Abstract generalized eigenvalue interval bound `kappaUb⁻¹ ≤ eigVal ≤ 1`. -/
theorem genEigenvalue_mem_Icc_abstract [Nontrivial H] [NeZero ν]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) {u : H} {eigVal : ℝ}
    (heig : IsWeakGenEigenpair (bilinA valL divL (sigmaStar η gradH ν) (alphaStar η gradH ν))
      (bilinB valL divL hη hgrad) u eigVal) :
    (kappaUb η gradH ν)⁻¹ ≤ eigVal ∧ eigVal ≤ 1 :=
  (condNum_and_eig_of_mem_feasibleSetS valL divL hnorm hη hgrad (sigmaStar_pos hη hgrad hmin)
    (alphaStar_pos hη hmin) (kappaUb_pos hη hgrad hmin)
    (mem_feasibleSetS_sigmaStar hη hgrad hmin)).2 u eigVal heig
private theorem neZero_volume_rectTorus_two (L : Fin 2 → ℝ) [∀ i, Fact (0 < L i)] :
    NeZero (volume : Measure (PeriodicHDiv.RectTorus 2 L)) := by
  refine ⟨fun h0 ↦ ?_⟩; have h := PeriodicHDiv.volume_rectTorus_univ 2 L; rw [h0] at h
  simp only [FunLike.coe_zero, Pi.zero_apply, Fin.prod_univ_two, zero_eq_mul] at h
  exact h.elim (ENNReal.ofReal_pos.mpr (Fact.out : 0 < L 0)).ne'
    (ENNReal.ofReal_pos.mpr (Fact.out : 0 < L 1)).ne'
/-- Concrete conditioning bound on `SobolevH0Div.Space volume Ω` for nonempty open `Ω ⊆ ℝ²`. -/
theorem condNum_bound_zeroNormalDiv (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    {gradH : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ (volume.restrict Ω)) (hgrad : MemLp gradH ∞ (volume.restrict Ω))
    (hmin : 0 < etaMin η (volume.restrict Ω)) :
    let ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    let B_A := bilinAZeroNormalDiv Ω (sigmaStar η gradH ν) (alphaStar η gradH ν)
    let B_G := bilinBZeroNormalDiv Ω hη hgrad
    (kappaUb η gradH ν)⁻¹ ≤ rayleighMin B_A B_G ∧ rayleighMax B_A B_G ≤ 1 ∧
      1 ≤ opCondNum B_A B_G ∧ opCondNum B_A B_G ≤ kappaUb η gradH ν :=
  have _i1 : NeZero (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨mt Measure.restrict_eq_zero.mp (Ω.isOpen.measure_ne_zero volume hΩ)⟩
  have _i2 := SobolevH0Div.nontrivial_of_nonempty (μ := volume) hΩ
  have h := condNum_bound_abstract _ _ (fun u ↦ by
    simpa [SobolevH0Div.valueL_apply, SobolevH0Div.divL_apply] using SobolevH0Div.norm_sq_eq u)
    hη hgrad hmin
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
/-- Concrete generalized eigenvalue interval bound on `SobolevH0Div.Space volume Ω`. -/
theorem genEigenvalue_mem_Icc_zeroNormalDiv (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {η : EuclideanSpace ℝ (Fin 2) → ℝ}
    {gradH : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ (volume.restrict Ω)) (hgrad : MemLp gradH ∞ (volume.restrict Ω))
    (hmin : 0 < etaMin η (volume.restrict Ω)) {u : SobolevH0Div.Space volume Ω} {eigVal : ℝ}
    (heig : IsWeakGenEigenpair (bilinAZeroNormalDiv Ω (sigmaStar η gradH (volume.restrict Ω))
        (alphaStar η gradH (volume.restrict Ω))) (bilinBZeroNormalDiv Ω hη hgrad) u eigVal) :
    (kappaUb η gradH (volume.restrict Ω))⁻¹ ≤ eigVal ∧ eigVal ≤ 1 :=
  have _i1 : NeZero (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨mt Measure.restrict_eq_zero.mp (Ω.isOpen.measure_ne_zero volume hΩ)⟩
  have _i2 := SobolevH0Div.nontrivial_of_nonempty (μ := volume) hΩ
  genEigenvalue_mem_Icc_abstract _ _ (fun u ↦ by
    simpa [SobolevH0Div.valueL_apply, SobolevH0Div.divL_apply] using SobolevH0Div.norm_sq_eq u)
    hη hgrad hmin heig
/-- Concrete conditioning bound on the periodic space `PeriodicHDiv.Space 2 L`. -/
theorem condNum_bound_periodicHDiv (L : Fin 2 → ℝ) [∀ i, Fact (0 < L i)]
    {η : PeriodicHDiv.RectTorus 2 L → ℝ}
    {gradH : PeriodicHDiv.RectTorus 2 L → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ volume) (hgrad : MemLp gradH ∞ volume) (hmin : 0 < etaMin η volume) :
    let B_A := bilinAPeriodic L (sigmaStar η gradH volume) (alphaStar η gradH volume)
    let B_G := bilinBPeriodic L hη hgrad
    (kappaUb η gradH volume)⁻¹ ≤ rayleighMin B_A B_G ∧ rayleighMax B_A B_G ≤ 1 ∧
      1 ≤ opCondNum B_A B_G ∧ opCondNum B_A B_G ≤ kappaUb η gradH volume :=
  have _i1 := neZero_volume_rectTorus_two L
  have h := condNum_bound_abstract _ _ (fun u ↦ by
    simpa [PeriodicHDiv.valueL_apply, PeriodicHDiv.divL_apply] using PeriodicHDiv.norm_sq_eq u)
    hη hgrad hmin
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
/-- Concrete generalized eigenvalue interval bound on `PeriodicHDiv.Space 2 L`. -/
theorem genEigenvalue_mem_Icc_periodicHDiv (L : Fin 2 → ℝ) [∀ i, Fact (0 < L i)]
    {η : PeriodicHDiv.RectTorus 2 L → ℝ}
    {gradH : PeriodicHDiv.RectTorus 2 L → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ volume) (hgrad : MemLp gradH ∞ volume) (hmin : 0 < etaMin η volume)
    {u : PeriodicHDiv.Space 2 L} {eigVal : ℝ}
    (heig : IsWeakGenEigenpair (bilinAPeriodic L (sigmaStar η gradH volume)
        (alphaStar η gradH volume)) (bilinBPeriodic L hη hgrad) u eigVal) :
    (kappaUb η gradH volume)⁻¹ ≤ eigVal ∧ eigVal ≤ 1 :=
  have _i1 := neZero_volume_rectTorus_two L
  genEigenvalue_mem_Icc_abstract _ _ (fun u ↦ by
    simpa [PeriodicHDiv.valueL_apply, PeriodicHDiv.divL_apply] using PeriodicHDiv.norm_sq_eq u)
    hη hgrad hmin heig
end RayleighAndCondNum

/-! ## Section 4: Discrete Galerkin Matrices, Mesh-Independent PCG, and Coefficient Remarks -/
section GalerkinAndRemarks
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
variable (valL : H →L[ℝ] Lp (EuclideanSpace ℝ (Fin 2)) 2 ν) (divL : H →L[ℝ] Lp ℝ 2 ν)
/-- Finite-dimensional Galerkin matrix `M_{ij} = B(v_i, v_j)` of `B` relative to `v`. -/
def galerkinMat {n : ℕ} (B : H →L[ℝ] H →L[ℝ] ℝ) (v : Fin n → H) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ B (v i) (v j)
/-- Definitional equation for `galerkinMat`. -/
theorem galerkinMat_def {n : ℕ} (B : H →L[ℝ] H →L[ℝ] ℝ) (v : Fin n → H) :
    galerkinMat B v = Matrix.of fun i j ↦ B (v i) (v j) := by rfl
/-- Entry evaluation of `galerkinMat`. -/
@[simp] theorem galerkinMat_apply {n : ℕ} (B : H →L[ℝ] H →L[ℝ] ℝ) (v : Fin n → H) (i j : Fin n) :
    galerkinMat B v i j = B (v i) (v j) := by rfl
/-- Bilinear evaluation identity `c₁ᵀ (galerkinMat B v) c₂ = B (∑ c₁ᵢ vᵢ) (∑ c₂ⱼ vⱼ)`. -/
theorem dotProduct_galerkinMat_mulVec_two {n : ℕ} (B : H →L[ℝ] H →L[ℝ] ℝ) (v : Fin n → H)
    (c₁ c₂ : Fin n → ℝ) :
    c₁ ⬝ᵥ (galerkinMat B v *ᵥ c₂) = B (∑ i, c₁ i • v i) (∑ j, c₂ j • v j) := by
  simp only [dotProduct, Matrix.mulVec, galerkinMat_apply, map_sum, map_smul, FunLike.coe_sum,
    FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Quadratic form identity `cᵀ (galerkinMat B v) c = B (∑ i, c_i v_i) (∑ j, c_j v_j)`. -/
theorem dotProduct_galerkinMat_mulVec {n : ℕ} (B : H →L[ℝ] H →L[ℝ] ℝ) (v : Fin n → H)
    (c : Fin n → ℝ) :
    star c ⬝ᵥ (galerkinMat B v *ᵥ c) = B (∑ i, c i • v i) (∑ j, c j • v j) := by
  simpa only [star_trivial] using dotProduct_galerkinMat_mulVec_two B v c c
/-- Positive definiteness of `galerkinMat B v` for symmetric positive-definite `B` and `v`. -/
theorem posDef_galerkinMat {n : ℕ} (B : H →L[ℝ] H →L[ℝ] ℝ)
    (hB_symm : ∀ u w : H, B u w = B w u) (hB_pos : ∀ u : H, u ≠ 0 → 0 < B u u)
    {v : Fin n → H} (hv : LinearIndependent ℝ v) : (galerkinMat B v).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun c hc ↦ ?_⟩
  · ext i j; simp only [Matrix.conjTranspose_apply, galerkinMat_apply, star_trivial, hB_symm]
  · rw [dotProduct_galerkinMat_mulVec]
    exact hB_pos _ fun h0 ↦ hc (funext ((Fintype.linearIndependent_iff.mp hv) c h0))
/-- Positive definiteness of the Galerkin matrix for `bilinA` with `σ > 0` and `α > 0`. -/
theorem posDef_galerkinMat_bilinA {n : ℕ}
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) {v : Fin n → H} (hv : LinearIndependent ℝ v) :
    (galerkinMat (bilinA valL divL σ α) v).PosDef :=
  posDef_galerkinMat _ (bilinA_symm valL divL σ α)
    (fun _ hu ↦ bilinA_pos_of_ne_zero valL divL hnorm hσ hα hu) hv
/-- Positive definiteness of the Galerkin matrix for `bilinB` under positive depth floor. -/
theorem posDef_galerkinMat_bilinB {n : ℕ} [NeZero ν]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)}
    (hη : MemLp η ∞ ν) (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν)
    {v : Fin n → H} (hv : LinearIndependent ℝ v) :
    (galerkinMat (bilinB valL divL hη hgrad) v).PosDef :=
  posDef_galerkinMat _ (bilinB_symm valL divL hη hgrad)
    (fun _ hu ↦ bilinB_pos_of_ne_zero valL divL hnorm hη hgrad hmin hu) hv
private theorem inner_toEuclideanLin_eq_dotProduct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ⟪w, M.toEuclideanLin w⟫_ℝ = w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (M.toEuclideanLin w).ofLp ⬝ᵥ star w.ofLp = _
  rw [show M.toEuclideanLin w = Matrix.toLpLin 2 2 M w from rfl, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, star_trivial, dotProduct_comm]
private theorem galerkin_sandwich_re {n : ℕ} {B_A B_G : H →L[ℝ] H →L[ℝ] ℝ} {v : Fin n → H}
    (hA_pd : (galerkinMat B_A v).PosDef) {μ L : ℝ}
    (hsand : ∀ w : H, μ * B_A w w ≤ B_G w w ∧ B_G w w ≤ L * B_A w w)
    (w : EuclideanSpace ℝ (Fin n)) :
    μ * RCLike.re ⟪w, ((galerkinMat B_A v)⁻¹)⁻¹.toEuclideanLin w⟫_ℝ ≤
        RCLike.re ⟪w, (galerkinMat B_G v).toEuclideanLin w⟫_ℝ ∧
      RCLike.re ⟪w, (galerkinMat B_G v).toEuclideanLin w⟫_ℝ ≤
        L * RCLike.re ⟪w, ((galerkinMat B_A v)⁻¹)⁻¹.toEuclideanLin w⟫_ℝ := by
  rw [Matrix.nonsing_inv_nonsing_inv _
      ((galerkinMat B_A v).isUnit_iff_isUnit_det.mp hA_pd.isUnit), RCLike.re_to_real,
    RCLike.re_to_real, inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
    dotProduct_galerkinMat_mulVec_two, dotProduct_galerkinMat_mulVec_two]
  exact hsand (∑ i, w.ofLp i • v i)
/-- Every real discrete Galerkin generalized eigenvalue `G_mat c = λ A_mat c` (`c ≠ 0`) lies in
`[(kappaUb)⁻¹, 1]`. -/
theorem galerkin_genEigenvalue_mem_Icc {n : ℕ} [NeZero ν]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)} (hη : MemLp η ∞ ν)
    (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) {v : Fin n → H} (hv : LinearIndependent ℝ v)
    {c : Fin n → ℝ} (hc : c ≠ 0) {eigVal : ℝ}
    (heig : galerkinMat (bilinB valL divL hη hgrad) v *ᵥ c = eigVal •
      (galerkinMat (bilinA valL divL (sigmaStar η gradH ν) (alphaStar η gradH ν)) v *ᵥ c)) :
    (kappaUb η gradH ν)⁻¹ ≤ eigVal ∧ eigVal ≤ 1 := by
  let u := ∑ i, c i • v i
  have hAp := bilinA_pos_of_ne_zero valL divL hnorm (sigmaStar_pos hη hgrad hmin)
    (alphaStar_pos (gradH := gradH) hη hmin)
    (fun h0 ↦ hc (funext ((Fintype.linearIndependent_iff.mp hv) c h0)) : u ≠ 0)
  have hdot : bilinB valL divL hη hgrad u u =
      eigVal * bilinA valL divL (sigmaStar η gradH ν) (alphaStar η gradH ν) u u := by
    rw [← dotProduct_galerkinMat_mulVec_two, ← dotProduct_galerkinMat_mulVec_two, heig,
      dotProduct_smul, smul_eq_mul]
  have hs := variational_sandwich_bilin_of_mem valL divL hη hgrad (kappaUb_pos hη hgrad hmin)
    (mem_feasibleSetS_sigmaStar hη hgrad hmin) u
  exact ⟨le_of_mul_le_mul_right (hdot ▸ hs.1) hAp, le_of_mul_le_mul_right (hdot ▸ hs.2) hAp⟩
private theorem complex_hermitian_quad_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hMs : ∀ i j, M i j = M j i) (c : Fin n → ℂ) :
    star c ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ c) =
      (((fun i ↦ (c i).re) ⬝ᵥ (M *ᵥ fun i ↦ (c i).re) +
        (fun i ↦ (c i).im) ⬝ᵥ (M *ᵥ fun i ↦ (c i).im) : ℝ) : ℂ) := by
  let S := ∑ i : Fin n, ∑ j : Fin n,
    Complex.I * (M i j : ℂ) * ((c i).re * (c j).im - (c i).im * (c j).re)
  have hsplit : star c ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ c) =
      (((fun i ↦ (c i).re) ⬝ᵥ (M *ᵥ fun i ↦ (c i).re) +
        (fun i ↦ (c i).im) ⬝ᵥ (M *ᵥ fun i ↦ (c i).im) : ℝ) : ℂ) + S := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Matrix.map_apply,
      Complex.coe_algebraMap, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_add, S, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      apply Complex.ext <;> simp; ring
  have hswap : -S = S := by
    dsimp only [S]; rw [← Finset.sum_neg_distrib]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hMs j i]; ring
  rw [hsplit, (mul_eq_zero.mp (by linear_combination -hswap : (2 : ℂ) * S = 0)).resolve_left
    (by norm_num), add_zero]
/-- Every complex discrete Galerkin generalized eigenpair `λ A_ℂ c = G_ℂ c` with `A_ℂ c ≠ 0` has
real eigenvalue (`eigVal.im = 0`) lying in `[(kappaUb)⁻¹, 1]`. -/
theorem galerkin_complexGenEigenvalue_mem_Icc {n : ℕ} [NeZero ν]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)} (hη : MemLp η ∞ ν)
    (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) {v : Fin n → H} (hv : LinearIndependent ℝ v)
    {c : Fin n → ℂ} {eigVal : ℂ}
    (hcA : (galerkinMat (bilinA valL divL (sigmaStar η gradH ν) (alphaStar η gradH ν)) v).map
      (algebraMap ℝ ℂ) *ᵥ c ≠ 0)
    (heig : eigVal • ((galerkinMat (bilinA valL divL (sigmaStar η gradH ν)
        (alphaStar η gradH ν)) v).map (algebraMap ℝ ℂ) *ᵥ c) =
      (galerkinMat (bilinB valL divL hη hgrad) v).map (algebraMap ℝ ℂ) *ᵥ c) :
    eigVal.im = 0 ∧ (kappaUb η gradH ν)⁻¹ ≤ eigVal.re ∧ eigVal.re ≤ 1 := by
  let A_mat := galerkinMat (bilinA valL divL (sigmaStar η gradH ν) (alphaStar η gradH ν)) v
  let G_mat := galerkinMat (bilinB valL divL hη hgrad) v
  let c_re : Fin n → ℝ := fun i ↦ (c i).re; let c_im : Fin n → ℝ := fun i ↦ (c i).im
  have hc_ne : c_re ≠ 0 ∨ c_im ≠ 0 := by
    by_contra h0; push Not at h0
    exact hcA (by simp [show c = 0 from funext fun i ↦ Complex.ext (congr_fun h0.1 i)
      (congr_fun h0.2 i)])
  have hA_pos := posDef_galerkinMat_bilinA valL divL hnorm (sigmaStar_pos hη hgrad hmin)
    (alphaStar_pos (gradH := gradH) hη hmin) hv
  have hq (x : Fin n → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (A_mat *ᵥ x) := by
    simpa only [star_trivial] using hA_pos.dotProduct_mulVec_pos hx
  have hden : 0 < c_re ⬝ᵥ (A_mat *ᵥ c_re) + c_im ⬝ᵥ (A_mat *ᵥ c_im) :=
    have hnn (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (A_mat *ᵥ x) :=
      if hx : x = 0 then by simp [hx] else (hq x hx).le
    hc_ne.elim (fun h ↦ add_pos_of_pos_of_nonneg (hq c_re h) (hnn c_im))
      (fun h ↦ add_pos_of_nonneg_of_pos (hnn c_re) (hq c_im h))
  have him := im_eq_zero_of_complex_mul_real_eq_real hden.ne' (by
    have hdot := congr_arg (fun y : Fin n → ℂ ↦ star c ⬝ᵥ y) heig
    rwa [dotProduct_smul, smul_eq_mul, complex_hermitian_quad_eq A_mat
        (fun i j ↦ bilinA_symm valL divL _ _ (v i) (v j)) c, complex_hermitian_quad_eq G_mat
        (fun i j ↦ bilinB_symm valL divL hη hgrad (v i) (v j)) c] at hdot)
  have hreal_ev : eigVal = (eigVal.re : ℂ) := Complex.ext rfl him
  have hmv (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : (M.map (algebraMap ℝ ℂ) *ᵥ c) i =
      ((M *ᵥ c_re) i : ℂ) + Complex.I * ((M *ᵥ c_im) i : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, c_re, c_im,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by apply Complex.ext <;> simp
  refine ⟨him, hc_ne.elim
    (fun h1 ↦ galerkin_genEigenvalue_mem_Icc valL divL hnorm hη hgrad hmin hv h1 (by
      ext i; have hi := congr_arg Complex.re (congr_fun heig i)
      rw [Pi.smul_apply, smul_eq_mul, hreal_ev, hmv A_mat i, hmv G_mat i] at hi
      simpa [Complex.mul_re, Complex.add_re] using hi.symm))
    (fun h2 ↦ galerkin_genEigenvalue_mem_Icc valL divL hnorm hη hgrad hmin hv h2 (by
      ext i; have hi := congr_arg Complex.im (congr_fun heig i)
      rw [Pi.smul_apply, smul_eq_mul, hreal_ev, hmv A_mat i, hmv G_mat i] at hi
      simpa [Complex.mul_im, Complex.add_im] using hi.symm))⟩
private theorem l2_opNorm_inv_le_of_posDef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {μ : ℝ} (hμ : 0 < μ) (hlo : ∀ i : Fin n, μ ≤ hP.isHermitian.eigenvalues i) :
    ‖P⁻¹‖ ≤ μ⁻¹ := by
  let U := hP.isHermitian.eigenvectorUnitary; let lam := hP.isHermitian.eigenvalues
  have hPinv : P⁻¹ = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i ↦ (lam i)⁻¹) *
      ((star U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    have hdiag : Matrix.diagonal lam * Matrix.diagonal (fun i ↦ (lam i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; exact mul_inv_cancel₀ (hP.eigenvalues_pos i).ne'
    have hspec : P = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal lam *
        ((star U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) :=
      hP.isHermitian.spectral_theorem.trans
        (by simp [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, U, lam])
    calc P * ((U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i ↦ (lam i)⁻¹) *
          ((star U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))
        = (U : Matrix (Fin n) (Fin n) ℝ) * (Matrix.diagonal lam *
            (((star U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
              (U : Matrix (Fin n) (Fin n) ℝ)) * Matrix.diagonal (fun i ↦ (lam i)⁻¹)) *
            ((star U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
          conv_lhs => rw [hspec]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Unitary.coe_star, Unitary.coe_star_mul_self U, Matrix.mul_one, hdiag,
          Matrix.mul_one]; exact Unitary.coe_mul_star_self U
  rw [hPinv, CStarRing.norm_mul_coe_unitary _ (star U), CStarRing.norm_coe_unitary_mul U,
    Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hμ.le)]
  exact fun i ↦ by rw [Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (hP.posSemidef.eigenvalues_nonneg i)]; exact inv_anti₀ hμ (hlo i)
/-- Mesh-independent bound on the $L^2$ condition number of `A_mat⁻¹/² G_mat A_mat⁻¹/²`. -/
theorem l2CondNumber_pcgPrecondMatrix_galerkin_le {n : ℕ} [NeZero n] [NeZero ν]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)} (hη : MemLp η ∞ ν)
    (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν)
    {v : Fin n → H} (hv : LinearIndependent ℝ v) :
    let B_A := bilinA valL divL (sigmaStar η gradH ν) (alphaStar η gradH ν)
    let B_G := bilinB valL divL hη hgrad
    let A_mat := galerkinMat B_A v; let G_mat := galerkinMat B_G v
    have : Nontrivial H := ⟨⟨v 0, 0, hv.ne_zero 0⟩⟩
    (G_mat.pcgPrecondMatrix A_mat⁻¹).l2CondNumber ≤ opCondNum B_A B_G ∧
      (G_mat.pcgPrecondMatrix A_mat⁻¹).l2CondNumber ≤ kappaUb η gradH ν := by
  intro B_A B_G A_mat G_mat; have _inst : Nontrivial H := ⟨⟨v 0, 0, hv.ne_zero 0⟩⟩
  have hA_pd := posDef_galerkinMat_bilinA valL divL hnorm (sigmaStar_pos hη hgrad hmin)
    (alphaStar_pos (gradH := gradH) hη hmin) hv
  have hG_pd := posDef_galerkinMat_bilinB valL divL hnorm hη hgrad hmin hv
  have hP := Matrix.posDef_pcgPrecondMatrix hG_pd hA_pd.inv
  have hR := rayleigh_bounds_of_sandwich B_A B_G
    (fun _ hu ↦ bilinA_pos_of_ne_zero valL divL hnorm (sigmaStar_pos hη hgrad hmin)
      (alphaStar_pos (gradH := gradH) hη hmin) hu) (inv_pos.mpr (kappaUb_pos hη hgrad hmin))
    (fun u ↦ variational_sandwich_bilin_of_mem valL divL hη hgrad (kappaUb_pos hη hgrad hmin)
      (mem_feasibleSetS_sigmaStar hη hgrad hmin) u)
  have hμ_pos : 0 < rayleighMin B_A B_G := (inv_pos.mpr (kappaUb_pos hη hgrad hmin)).trans_le hR.1
  have heig := Matrix.eigenvalues_pcgPrecondMatrix_mem_Icc hG_pd hA_pd.inv
    (galerkin_sandwich_re hA_pd hR.2.2.2.2.2.1)
  have hnormP : ‖G_mat.pcgPrecondMatrix A_mat⁻¹‖ ≤ rayleighMax B_A B_G := by
    rw [hP.isHermitian.l2_opNorm_eq_norm_eigenvalues,
      pi_norm_le_iff_of_nonneg (hμ_pos.le.trans hR.2.1)]
    exact fun i ↦ (Real.norm_of_nonneg (hP.posSemidef.eigenvalues_nonneg i)).trans_le (heig i).2
  have hcond : (G_mat.pcgPrecondMatrix A_mat⁻¹).l2CondNumber ≤ opCondNum B_A B_G := by
    rw [Matrix.l2CondNumber_def, opCondNum_def, div_eq_mul_inv]
    exact mul_le_mul hnormP (l2_opNorm_inv_le_of_posDef hP hμ_pos fun i ↦ (heig i).1)
      (norm_nonneg _) (hμ_pos.le.trans hR.2.1)
  exact ⟨hcond, hcond.trans (by simpa only [one_div, inv_inv] using hR.2.2.2.2.1)⟩
/-- Mesh-independent Chebyshev convergence bound for PCG applied to `G_mat u = b`. -/
theorem energyNorm_pcgIterate_galerkin_le_kappaUb {n : ℕ} [NeZero ν]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)} (hη : MemLp η ∞ ν)
    (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) {v : Fin n → H} (hv : LinearIndependent ℝ v)
    (b u₀ : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    let B_A := bilinA valL divL (sigmaStar η gradH ν) (alphaStar η gradH ν)
    let B_G := bilinB valL divL hη hgrad
    let A_mat := galerkinMat B_A v; let G_mat := galerkinMat B_G v
    let u_star := G_mat⁻¹.toEuclideanLin b
    let q := (Real.sqrt (kappaUb η gradH ν) - 1) / (Real.sqrt (kappaUb η gradH ν) + 1)
    G_mat.energyNorm (G_mat.pcgIterate A_mat⁻¹ b u₀ j - u_star) ≤
      2 * q ^ j * G_mat.energyNorm (u₀ - u_star) := by
  intro B_A B_G A_mat G_mat u_star q
  have hA_pd := posDef_galerkinMat_bilinA valL divL hnorm (sigmaStar_pos hη hgrad hmin)
    (alphaStar_pos (gradH := gradH) hη hmin) hv
  simpa only [one_div, inv_inv] using Matrix.energyNorm_pcgIterate_sub_le_chebyshev
    (posDef_galerkinMat_bilinB valL divL hnorm hη hgrad hmin hv) hA_pd.inv
    (inv_pos.mpr (kappaUb_pos hη hgrad hmin))
    (inv_le_one_of_one_le₀ (one_le_kappaUb hη hgrad hmin))
    (galerkin_sandwich_re hA_pd fun w ↦ variational_sandwich_bilin_of_mem valL divL hη hgrad
      (kappaUb_pos hη hgrad hmin) (mem_feasibleSetS_sigmaStar hη hgrad hmin) w) b u₀ j
/-- Zero-initial-guess Chebyshev PCG convergence bound `‖u_j - u_*‖_G ≤ 2 q^j ‖0 - u_*‖_G`. -/
theorem energyNorm_pcgIterate_zero_galerkin_le_kappaUb {n : ℕ} [NeZero ν]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)} (hη : MemLp η ∞ ν)
    (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) {v : Fin n → H} (hv : LinearIndependent ℝ v)
    (b : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
    let B_A := bilinA valL divL (sigmaStar η gradH ν) (alphaStar η gradH ν)
    let B_G := bilinB valL divL hη hgrad
    let A_mat := galerkinMat B_A v; let G_mat := galerkinMat B_G v
    let u_star := G_mat⁻¹.toEuclideanLin b
    let q := (Real.sqrt (kappaUb η gradH ν) - 1) / (Real.sqrt (kappaUb η gradH ν) + 1)
    G_mat.energyNorm (G_mat.pcgIterate A_mat⁻¹ b 0 j - u_star) ≤
      2 * q ^ j * G_mat.energyNorm (0 - u_star) :=
  energyNorm_pcgIterate_galerkin_le_kappaUb valL divL hnorm hη hgrad hmin hv b 0 j
/-- Robustness for arbitrary `σ, α > 0`: positive `rayleighMin` and finite `opCondNum` bound. -/
theorem rayleighMin_pos_of_pos_coeffs_and_opCondNum_le [Nontrivial H] [NeZero ν]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)} (hη : MemLp η ∞ ν)
    (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    let B_A := bilinA valL divL σ α; let B_G := bilinB valL divL hη hgrad
    let cMin := min (sigmaStar η gradH ν / σ) (alphaStar η gradH ν / α)
    let cMax := max (sigmaStar η gradH ν / σ) (alphaStar η gradH ν / α)
    0 < rayleighMin B_A B_G ∧ opCondNum B_A B_G ≤ (cMax / cMin) * kappaUb η gradH ν := by
  intro B_A B_G cMin cMax
  have hcMin := lt_min (div_pos (sigmaStar_pos hη hgrad hmin) hσ)
    (div_pos (alphaStar_pos (gradH := gradH) hη hmin) hα)
  have hκ_pos := kappaUb_pos hη hgrad hmin
  have hsand (u : H) : ((kappaUb η gradH ν)⁻¹ * cMin) * B_A u u ≤ B_G u u ∧
      B_G u u ≤ cMax * B_A u u := by
    have hv := variational_sandwich_sigmaStar valL divL hη hgrad hmin u
    have hAl : cMin * B_A u u ≤ bilinAVal valL divL (sigmaStar η gradH ν)
        (alphaStar η gradH ν) u u := by
      rw [bilinA_apply, bilinAVal_self_eq, bilinAVal_self_eq]
      nlinarith [((mul_le_mul_of_nonneg_right (min_le_left _ _) hσ.le).trans_eq
          (div_mul_cancel₀ _ hσ.ne') : cMin * σ ≤ sigmaStar η gradH ν),
        ((mul_le_mul_of_nonneg_right (min_le_right _ _) hα.le).trans_eq
          (div_mul_cancel₀ _ hα.ne') : cMin * α ≤ alphaStar η gradH ν),
        sq_nonneg ‖valL u‖, sq_nonneg ‖divL u‖]
    have hAh : bilinAVal valL divL (sigmaStar η gradH ν)
        (alphaStar η gradH ν) u u ≤ cMax * B_A u u := by
      rw [bilinA_apply, bilinAVal_self_eq, bilinAVal_self_eq]
      nlinarith [((div_mul_cancel₀ _ hσ.ne').symm.le.trans (mul_le_mul_of_nonneg_right
          (le_max_left _ _) hσ.le) : sigmaStar η gradH ν ≤ cMax * σ),
        ((div_mul_cancel₀ _ hα.ne').symm.le.trans (mul_le_mul_of_nonneg_right
          (le_max_right _ _) hα.le) : alphaStar η gradH ν ≤ cMax * α),
        sq_nonneg ‖valL u‖, sq_nonneg ‖divL u‖]
    rw [bilinB_apply]; refine ⟨?_, hv.2.trans hAh⟩; rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hAl (inv_nonneg.mpr hκ_pos.le)).trans hv.1
  have hμ_pos := mul_pos (inv_pos.mpr hκ_pos) hcMin
  have hR := rayleigh_bounds_of_sandwich B_A B_G
    (fun _ hu ↦ bilinA_pos_of_ne_zero valL divL hnorm hσ hα hu) hμ_pos hsand
  exact ⟨hμ_pos.trans_le hR.1,
    hR.2.2.2.2.1.trans_eq (by dsimp only [cMin]; field_simp [hκ_pos.ne', hcMin.ne'])⟩
/-- Strict positivity of `rayleighMin` for any positive coefficients `σ > 0` and `α > 0`. -/
theorem rayleighMin_pos_of_pos_coeffs [Nontrivial H] [NeZero ν]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)} (hη : MemLp η ∞ ν)
    (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    0 < rayleighMin (bilinA valL divL σ α) (bilinB valL divL hη hgrad) :=
  (rayleighMin_pos_of_pos_coeffs_and_opCondNum_le valL divL hnorm hη hgrad hmin hσ hα).1
/-- Explicit finite condition-number bound for arbitrary positive coefficients `σ > 0`, `α > 0`.
-/
theorem opCondNum_le_of_pos_coeffs [Nontrivial H] [NeZero ν]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)} (hη : MemLp η ∞ ν)
    (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    opCondNum (bilinA valL divL σ α) (bilinB valL divL hη hgrad) ≤
      (max (sigmaStar η gradH ν / σ) (alphaStar η gradH ν / α) /
        min (sigmaStar η gradH ν / σ) (alphaStar η gradH ν / α)) * kappaUb η gradH ν :=
  (rayleighMin_pos_of_pos_coeffs_and_opCondNum_le valL divL hnorm hη hgrad hmin hσ hα).2
/-- Conditioning bound for decoupled replacement coefficients `(sigmaStarStar, alphaStarStar)`. -/
theorem condNum_bound_sigmaStarStar [Nontrivial H] [NeZero ν]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)} (hη : MemLp η ∞ ν)
    (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) :
    let B_A := bilinA valL divL (sigmaStarStar η gradH ν) (alphaStarStar η ν)
    let B_G := bilinB valL divL hη hgrad
    (kappaUbStarStar η gradH ν)⁻¹ ≤ rayleighMin B_A B_G ∧
      rayleighMin B_A B_G ≤ rayleighMax B_A B_G ∧ rayleighMax B_A B_G ≤ 1 ∧
      1 ≤ opCondNum B_A B_G ∧ opCondNum B_A B_G ≤ kappaUbStarStar η gradH ν :=
  (condNum_and_eig_of_mem_feasibleSetS valL divL hnorm hη hgrad (sigmaStarStar_pos hη hgrad hmin)
    (alphaStarStar_pos hη hmin) (kappaUbStarStar_pos hη hgrad hmin)
    (mem_feasibleSetS_sigmaStarStar hη hgrad hmin)).1
/-- Generalized eigenvalue interval bound for `(sigmaStarStar, alphaStarStar)`. -/
theorem genEigenvalue_mem_Icc_sigmaStarStar [Nontrivial H] [NeZero ν]
    (hnorm : ∀ u : H, ‖u‖ ^ 2 = ‖valL u‖ ^ 2 + ‖divL u‖ ^ 2)
    {η : X → ℝ} {gradH : X → EuclideanSpace ℝ (Fin 2)} (hη : MemLp η ∞ ν)
    (hgrad : MemLp gradH ∞ ν) (hmin : 0 < etaMin η ν) {u : H} {eigVal : ℝ}
    (heig : IsWeakGenEigenpair (bilinA valL divL (sigmaStarStar η gradH ν) (alphaStarStar η ν))
      (bilinB valL divL hη hgrad) u eigVal) :
    (kappaUbStarStar η gradH ν)⁻¹ ≤ eigVal ∧ eigVal ≤ 1 :=
  (condNum_and_eig_of_mem_feasibleSetS valL divL hnorm hη hgrad (sigmaStarStar_pos hη hgrad hmin)
    (alphaStarStar_pos hη hmin) (kappaUbStarStar_pos hη hgrad hmin)
    (mem_feasibleSetS_sigmaStarStar hη hgrad hmin)).2 u eigVal heig
end GalerkinAndRemarks
end Papers.arxiv_2506_16045
