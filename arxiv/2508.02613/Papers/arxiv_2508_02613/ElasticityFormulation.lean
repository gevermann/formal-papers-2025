module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Ladecký, Ivana Pultarová, François
   Bignonnet, Indre Jödicke, Jan Zeman, Lars Pastewka, "Jacobi-accelerated FFT-based solver for
   smooth high-contrast data", arXiv:2508.02613, https://arxiv.org/abs/2508.02613. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Matrix.SymmVec
public import PaperLib.Analysis.Sobolev.PeriodicBox.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small-Strain Micromechanics, Mandel Notation, FEM Discretization, and Material Models

Formalization of the continuum micromechanical problem, finite element discretization, Newton
linearization (Section 2), and material/density models (Section 4) from Ladecký et al.,
arXiv:2508.02613 (`Ladecky_et_al_arxiv.tex`), using standard Lean axioms.

## Main declarations

- **Mandel notation & fourth-order correspondence**: `mandelDim`, `MandelVec`, `strainToMandel`,
  `mandelIdentity`, `deviatoricMandel`, `eqStrainMandel`, `tensorToMandelMatrix`, and their
  Frobenius/SPD equivalences.
- **Periodic Sobolev cell & continuum weak form**: `cellDomain`, `cellVol`, `periodicPartial`,
  `RealZeroMeanPeriodicH1`, `gradField`, `symGradField`, `integrableOn_symGradField`,
  `symGradField_memLp`, `integral_gradField_eq_zero`, `integral_symGradField_eq_zero`,
  `IsWeakEquilibrium`, `isWeakEquilibrium_of_memLp`, `isWeakEquilibrium_const_stress`,
  `not_isWeakEquilibrium_of_not_integrableOn`.
- **FEM discretization & Newton linearization**: `gradMat`, `constTranslation`, `quadWeightMat`,
  `tangentBlockMat`, `stiffnessMat`, `discWeakForm_iff_equilibrium`, `newtonTangentK`, `newtonRhs`,
  `newtonStep`, `linearElasticStiffness`, `linearElasticRhs`, with kernel, symmetry, and PSD
  theorems.
- **Section 4 models & joint non-vacuity**: `lameTensor`, `paperRefElasticity`,
  `paperRefElasticity3D`, `rhoLaminate`, `rhoCos`, `rhoCosVoid`, `rhoSharp`,
  `topOptStressMisfit`, `phaseFieldReg`, `powerLawDeviatoricStress`, `gaussianFilterKernel`, and
  `exists_nontrivial_fem_elasticity_witness`.
-/

public section

namespace Papers.arxiv_2508_02613

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Mandel Notation and Fourth-Order Tensor Correspondence -/

section MandelNotation

/-- Number of independent symmetric tensor components `d * (d + 1) / 2` in Mandel notation. -/
def mandelDim (d : ℕ) : ℕ := Elasticity.dimSymm d

theorem mandelDim_def (d : ℕ) : mandelDim d = Elasticity.dimSymm d := by rfl

/-- `mandelDim d` equals the cardinality of `TauCeti.upperTriangle d`. -/
theorem mandelDim_eq_card_upperTriangle (d : ℕ) :
    mandelDim d = Fintype.card (TauCeti.upperTriangle d) := by
  rw [mandelDim_def, Elasticity.dimSymm_def, TauCeti.card_upperTriangle]

/-- Closed-form Mandel dimension `d * (d + 1) / 2`. -/
theorem mandelDim_eq_div_two (d : ℕ) : mandelDim d = d * (d + 1) / 2 := by
  rw [mandelDim_def, Elasticity.dimSymm_def]

/-- Euclidean space `ℝ^{d_*}` representing symmetric second-order tensors in Mandel notation. -/
abbrev MandelVec (d : ℕ) := EuclideanSpace ℝ (TauCeti.upperTriangle d)

private lemma frobenius_inner_smul_right_real {ι : Type*} [Fintype ι] (r : ℝ)
    (A B : Matrix ι ι ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]

private lemma frobenius_inner_one_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ⟪A, (1 : Matrix ι ι ℝ)⟫_ℝ = A.trace := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  calc ∑ i : ι, ∑ j : ι, A i j * (1 : Matrix ι ι ℝ) i j
      = ∑ i : ι, A i i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    _ = A.trace := rfl

/-- Mandel vector representation `∂u = svec(sym(ε))` of a `d × d` strain matrix `ε`. -/
noncomputable def strainToMandel {d : ℕ} (ε : Matrix (Fin d) (Fin d) ℝ) : MandelVec d :=
  Matrix.svecEquiv ⟨Matrix.infinitesimalStrain ε,
    Matrix.isHermitian_iff_isSelfAdjoint.1
      (Matrix.isHermitian_iff_isSymm.2 (Matrix.isSymm_infinitesimalStrain ε))⟩

theorem strainToMandel_def {d : ℕ} (ε : Matrix (Fin d) (Fin d) ℝ) :
    strainToMandel ε = Matrix.svecEquiv ⟨Matrix.infinitesimalStrain ε,
      Matrix.isHermitian_iff_isSelfAdjoint.1
        (Matrix.isHermitian_iff_isSymm.2 (Matrix.isSymm_infinitesimalStrain ε))⟩ := by rfl

@[simp, grind =]
theorem strainToMandel_apply {d : ℕ} (ε : Matrix (Fin d) (Fin d) ℝ)
    (ij : TauCeti.upperTriangle d) :
    strainToMandel ε ij =
      if ij.1.1 = ij.1.2 then ε ij.1.1 ij.1.2
      else (√2)⁻¹ * (ε ij.1.1 ij.1.2 + ε ij.1.2 ij.1.1) := by
  rw [strainToMandel_def, Matrix.svecEquiv_apply]
  simp only [Matrix.infinitesimalStrain_apply]
  split_ifs with h
  · rw [h]; ring
  · have hrt : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
    field_simp [hrt]
    rw [Real.sq_sqrt zero_le_two]

@[simp, grind =]
theorem strainToMandel_zero {d : ℕ} :
    strainToMandel (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by ext ij; simp

theorem strainToMandel_add {d : ℕ} (ε₁ ε₂ : Matrix (Fin d) (Fin d) ℝ) :
    strainToMandel (ε₁ + ε₂) = strainToMandel ε₁ + strainToMandel ε₂ := by
  ext ij; simp only [strainToMandel_apply, Matrix.add_apply, PiLp.add_apply]
  split_ifs <;> ring

theorem strainToMandel_sub {d : ℕ} (ε₁ ε₂ : Matrix (Fin d) (Fin d) ℝ) :
    strainToMandel (ε₁ - ε₂) = strainToMandel ε₁ - strainToMandel ε₂ := by
  ext ij; simp only [strainToMandel_apply, Matrix.sub_apply, PiLp.sub_apply]
  split_ifs <;> ring

theorem strainToMandel_smul {d : ℕ} (c : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) :
    strainToMandel (c • ε) = c • strainToMandel ε := by
  ext ij; simp only [strainToMandel_apply, Matrix.smul_apply, smul_eq_mul, PiLp.smul_apply]
  split_ifs <;> ring

@[simp, grind =]
theorem strainToMandel_transpose {d : ℕ} (ε : Matrix (Fin d) (Fin d) ℝ) :
    strainToMandel εᵀ = strainToMandel ε := by
  ext ij; simp only [strainToMandel_apply, Matrix.transpose_apply]
  split_ifs with h <;> [rw [h]; ring]

theorem strainToMandel_of_isSymm {d : ℕ} {ε : Matrix (Fin d) (Fin d) ℝ} (hε : ε.IsSymm) :
    strainToMandel ε = Matrix.svecEquiv ⟨ε, Matrix.isHermitian_iff_isSelfAdjoint.1
      (Matrix.isHermitian_iff_isSymm.2 hε)⟩ := by
  rw [strainToMandel_def]
  congr 1; exact Subtype.ext (Matrix.infinitesimalStrain_eq_self_of_isSymm hε)

/-- Second-order identity tensor `I_M` in Mandel notation. -/
noncomputable def mandelIdentity (d : ℕ) : MandelVec d :=
  Matrix.svecEquiv ⟨(1 : Matrix (Fin d) (Fin d) ℝ),
    Matrix.isHermitian_iff_isSelfAdjoint.1 Matrix.isHermitian_one⟩

theorem mandelIdentity_def (d : ℕ) :
    mandelIdentity d = Matrix.svecEquiv ⟨(1 : Matrix (Fin d) (Fin d) ℝ),
      Matrix.isHermitian_iff_isSelfAdjoint.1 Matrix.isHermitian_one⟩ := by rfl

@[simp, grind =]
theorem mandelIdentity_apply (d : ℕ) (ij : TauCeti.upperTriangle d) :
    mandelIdentity d ij = if ij.1.1 = ij.1.2 then 1 else 0 := by
  rw [mandelIdentity_def, Matrix.svecEquiv_apply]
  split_ifs with h <;> simp [Matrix.one_apply, h]

theorem inner_mandelIdentity_self (d : ℕ) :
    ⟪mandelIdentity d, mandelIdentity d⟫_ℝ = (d : ℝ) := by
  rw [mandelIdentity_def, Matrix.inner_svec, selfAdjoint.coe_inner, frobenius_inner_one_right,
    Matrix.trace_one, Fintype.card_fin]

/-- `⟪I_M, strainToMandel ε⟫ = tr(ε)`. -/
theorem inner_mandelIdentity_strainToMandel {d : ℕ} (ε : Matrix (Fin d) (Fin d) ℝ) :
    ⟪mandelIdentity d, strainToMandel ε⟫_ℝ = ε.trace := by
  rw [mandelIdentity_def, strainToMandel_def, Matrix.inner_svec, selfAdjoint.coe_inner,
    real_inner_comm, frobenius_inner_one_right, Matrix.trace_infinitesimalStrain]

/-- Deviatoric part `ε_dev = svec(deviatoric(svec⁻¹ ε))` of a Mandel vector. -/
noncomputable def deviatoricMandel (d : ℕ) (e : MandelVec d) : MandelVec d :=
  Matrix.svecEquiv ⟨Elasticity.deviatoric
    (Matrix.svecEquiv.symm e : Matrix (Fin d) (Fin d) ℝ),
    Matrix.isHermitian_iff_isSelfAdjoint.1 (Matrix.isHermitian_iff_isSymm.2
      (Elasticity.isSymm_deviatoric (Matrix.isHermitian_iff_isSymm.1
        (selfAdjoint.isHermitian_coe (Matrix.svecEquiv.symm e)))))⟩

theorem deviatoricMandel_def (d : ℕ) (e : MandelVec d) :
    deviatoricMandel d e = Matrix.svecEquiv ⟨Elasticity.deviatoric
      (Matrix.svecEquiv.symm e : Matrix (Fin d) (Fin d) ℝ),
      Matrix.isHermitian_iff_isSelfAdjoint.1 (Matrix.isHermitian_iff_isSymm.2
        (Elasticity.isSymm_deviatoric (Matrix.isHermitian_iff_isSymm.1
          (selfAdjoint.isHermitian_coe (Matrix.svecEquiv.symm e)))))⟩ := by rfl

theorem deviatoricMandel_eq (d : ℕ) (e : MandelVec d) :
    deviatoricMandel d e = e - ((d : ℝ)⁻¹ * ⟪mandelIdentity d, e⟫_ℝ) • mandelIdentity d := by
  apply Matrix.svecEquiv.symm.injective
  rw [deviatoricMandel_def, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.map_sub, LinearIsometryEquiv.map_smul, mandelIdentity_def,
    LinearIsometryEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [Submodule.coe_sub, Submodule.coe_smul_of_tower]
  dsimp only
  rw [Elasticity.deviatoric_def, Fintype.card_fin, smul_smul]
  congr 2
  have htr : ((Matrix.svecEquiv.symm e : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
      Matrix (Fin d) (Fin d) ℝ).trace = ⟪mandelIdentity d, e⟫_ℝ := by
    have he : e = strainToMandel (Matrix.svecEquiv.symm e : Matrix (Fin d) (Fin d) ℝ) := by
      rw [strainToMandel_of_isSymm (Matrix.isHermitian_iff_isSymm.1
        (selfAdjoint.isHermitian_coe (Matrix.svecEquiv.symm e))),
        Matrix.svecEquiv.apply_symm_apply]
    conv_rhs => rw [he]
    exact (inner_mandelIdentity_strainToMandel _).symm
  rw [htr, mandelIdentity_def]

@[simp, grind =]
theorem deviatoricMandel_apply (d : ℕ) (e : MandelVec d) (ij : TauCeti.upperTriangle d) :
    deviatoricMandel d e ij =
      e ij - if ij.1.1 = ij.1.2 then (d : ℝ)⁻¹ * ⟪mandelIdentity d, e⟫_ℝ else 0 := by
  rw [deviatoricMandel_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mandelIdentity_apply]
  split_ifs <;> simp

@[simp, grind =]
theorem deviatoricMandel_zero (d : ℕ) : deviatoricMandel d 0 = 0 := by ext ij; simp

theorem deviatoricMandel_strainToMandel {d : ℕ} (ε : Matrix (Fin d) (Fin d) ℝ) :
    deviatoricMandel d (strainToMandel ε) = strainToMandel (Elasticity.deviatoric ε) := by
  ext ij
  rw [deviatoricMandel_apply, inner_mandelIdentity_strainToMandel,
    strainToMandel_apply, strainToMandel_apply]
  split_ifs with h
  · rw [h, Elasticity.deviatoric_apply, Fintype.card_fin, Matrix.one_apply_eq, mul_one]
  · rw [Elasticity.deviatoric_apply, Elasticity.deviatoric_apply, Fintype.card_fin,
      Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h)]; ring

theorem inner_mandelIdentity_deviatoricMandel (d : ℕ) (e : MandelVec d) :
    ⟪mandelIdentity d, deviatoricMandel d e⟫_ℝ = 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · have he : deviatoricMandel 0 e = 0 := by ext ij; exact Fin.elim0 ij.1.1
    rw [he, inner_zero_right]
  · rw [deviatoricMandel_eq, inner_sub_right, inner_smul_right, inner_mandelIdentity_self]
    have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
    field_simp [hd']; ring

/-- Von Mises equivalent strain `ε_eq = √((2 / 3) * ‖ε_dev‖²)` in 3D Mandel notation. -/
noncomputable def eqStrainMandel (e : MandelVec 3) : ℝ :=
  Real.sqrt ((2 / 3 : ℝ) * ‖deviatoricMandel 3 e‖ ^ 2)

theorem eqStrainMandel_def (e : MandelVec 3) :
    eqStrainMandel e = Real.sqrt ((2 / 3 : ℝ) * ‖deviatoricMandel 3 e‖ ^ 2) := by rfl

theorem eqStrainMandel_nonneg (e : MandelVec 3) : 0 ≤ eqStrainMandel e := Real.sqrt_nonneg _

theorem eqStrainMandel_sq (e : MandelVec 3) :
    eqStrainMandel e ^ 2 = (2 / 3 : ℝ) * ‖deviatoricMandel 3 e‖ ^ 2 :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (sq_nonneg _))

theorem eqStrainMandel_eq_zero_iff (e : MandelVec 3) :
    eqStrainMandel e = 0 ↔ deviatoricMandel 3 e = 0 := by
  rw [eqStrainMandel_def, Real.sqrt_eq_zero (mul_nonneg (by norm_num) (sq_nonneg _)),
    mul_eq_zero, or_iff_right (by norm_num), sq_eq_zero_iff, norm_eq_zero]

/-- `eqStrainMandel e` coincides with `Elasticity.vonMisesStrain` of the underlying symmetric
`3 × 3` matrix. -/
theorem eqStrainMandel_eq_vonMisesStrain (e : MandelVec 3) :
    eqStrainMandel e = Elasticity.vonMisesStrain
      ((Matrix.svecEquiv.symm e : selfAdjoint.submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ)) :
        Matrix (Fin 3) (Fin 3) ℝ) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := (Matrix.svecEquiv.symm e : Matrix (Fin 3) (Fin 3) ℝ)
  rw [eqStrainMandel_def, Elasticity.vonMisesStrain_def, Fintype.card_fin, deviatoricMandel_def,
    Matrix.norm_svec]
  exact congrArg Real.sqrt (congrArg (· * ‖Elasticity.deviatoric A‖ ^ 2) (by norm_num))

private noncomputable def symmBasis {d : ℕ} (ij : TauCeti.upperTriangle d) :
    selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  Matrix.svecEquiv.symm (EuclideanSpace.basisFun (TauCeti.upperTriangle d) ℝ ij)

/-- Mandel matrix representation of a fourth-order elasticity tensor `C`. -/
noncomputable def tensorToMandelMatrix {d : ℕ} (C : Elasticity.FourthOrderTensor (Fin d)) :
    Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ :=
  Matrix.of fun ij kl ↦
    ⟪(symmBasis ij : Matrix (Fin d) (Fin d) ℝ),
      Elasticity.applyMatrix C (symmBasis kl : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ

theorem tensorToMandelMatrix_def {d : ℕ} (C : Elasticity.FourthOrderTensor (Fin d)) :
    tensorToMandelMatrix C = Matrix.of fun ij kl ↦
      ⟪(Matrix.svecEquiv.symm (EuclideanSpace.basisFun (TauCeti.upperTriangle d) ℝ ij) :
          Matrix (Fin d) (Fin d) ℝ),
        Elasticity.applyMatrix C
          (Matrix.svecEquiv.symm (EuclideanSpace.basisFun (TauCeti.upperTriangle d) ℝ kl) :
            Matrix (Fin d) (Fin d) ℝ)⟫_ℝ := by rfl

theorem tensorToMandelMatrix_apply {d : ℕ} (C : Elasticity.FourthOrderTensor (Fin d))
    (ij kl : TauCeti.upperTriangle d) :
    tensorToMandelMatrix C ij kl =
      ⟪(Matrix.svecEquiv.symm (EuclideanSpace.basisFun (TauCeti.upperTriangle d) ℝ ij) :
          Matrix (Fin d) (Fin d) ℝ),
        Elasticity.applyMatrix C
          (Matrix.svecEquiv.symm (EuclideanSpace.basisFun (TauCeti.upperTriangle d) ℝ kl) :
            Matrix (Fin d) (Fin d) ℝ)⟫_ℝ := by rfl

private lemma applyMatrix_sum_right {ι κ : Type*} [Fintype ι] (C : Elasticity.FourthOrderTensor ι)
    (s : Finset κ) (f : κ → Matrix ι ι ℝ) :
    Elasticity.applyMatrix C (∑ k ∈ s, f k) = ∑ k ∈ s, Elasticity.applyMatrix C (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Elasticity.applyMatrix_add_right, ih, Finset.sum_insert ha]

private lemma sum_svec_smul_symmBasis {d : ℕ}
    (A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
    ∑ kl : TauCeti.upperTriangle d,
      ((Matrix.svecEquiv A).ofLp kl : ℝ) • (symmBasis kl : Matrix (Fin d) (Fin d) ℝ) =
      (A : Matrix (Fin d) (Fin d) ℝ) := by
  have hb := (EuclideanSpace.basisFun (TauCeti.upperTriangle d) ℝ).sum_repr (Matrix.svecEquiv A)
  have hsum : ∑ kl : TauCeti.upperTriangle d,
      ((Matrix.svecEquiv A).ofLp kl : ℝ) • symmBasis kl = A := by
    have h0 := congrArg Matrix.svecEquiv.symm.toLinearEquiv hb
    rw [map_sum] at h0
    simp only [map_smul, EuclideanSpace.basisFun_repr] at h0
    change ∑ kl, ((Matrix.svecEquiv A).ofLp kl : ℝ) • symmBasis kl =
      Matrix.svecEquiv.symm (Matrix.svecEquiv A) at h0
    rwa [LinearIsometryEquiv.symm_apply_apply] at h0
  calc ∑ kl : TauCeti.upperTriangle d,
        ((Matrix.svecEquiv A).ofLp kl : ℝ) • (symmBasis kl : Matrix (Fin d) (Fin d) ℝ)
      = ((∑ kl : TauCeti.upperTriangle d,
          ((Matrix.svecEquiv A).ofLp kl : ℝ) • symmBasis kl :
            selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
          Matrix (Fin d) (Fin d) ℝ) := by rw [Submodule.coe_sum]; rfl
    _ = (A : Matrix (Fin d) (Fin d) ℝ) := by rw [hsum]

private lemma tensorToMandelMatrix_mulVec_svec_entry {d : ℕ}
    (C : Elasticity.FourthOrderTensor (Fin d))
    (A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    (ij : TauCeti.upperTriangle d) :
    (tensorToMandelMatrix C *ᵥ (Matrix.svecEquiv A).ofLp) ij =
      ⟪(symmBasis ij : Matrix (Fin d) (Fin d) ℝ),
        Elasticity.applyMatrix C (A : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ := by
  rw [Matrix.mulVec, dotProduct]
  calc ∑ kl : TauCeti.upperTriangle d,
        tensorToMandelMatrix C ij kl * (Matrix.svecEquiv A).ofLp kl
      = ∑ kl : TauCeti.upperTriangle d,
          ⟪(symmBasis ij : Matrix (Fin d) (Fin d) ℝ),
            ((Matrix.svecEquiv A).ofLp kl : ℝ) •
              Elasticity.applyMatrix C (symmBasis kl : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ := by
          refine Finset.sum_congr rfl fun kl _ ↦ ?_
          rw [tensorToMandelMatrix_apply, mul_comm, frobenius_inner_smul_right_real]; rfl
    _ = ⟪(symmBasis ij : Matrix (Fin d) (Fin d) ℝ),
          ∑ kl : TauCeti.upperTriangle d,
            ((Matrix.svecEquiv A).ofLp kl : ℝ) •
              Elasticity.applyMatrix C (symmBasis kl : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ :=
          (inner_sum _ _ _).symm
    _ = ⟪(symmBasis ij : Matrix (Fin d) (Fin d) ℝ),
          Elasticity.applyMatrix C (A : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ := by
          rw [← sum_svec_smul_symmBasis A, applyMatrix_sum_right]
          congr 1
          exact Finset.sum_congr rfl fun kl _ ↦ (Elasticity.applyMatrix_smul_right _ _ _).symm

/-- Applying `tensorToMandelMatrix C` to `svec(A)` represents `svec(C : A)` when `C` has minor
symmetries. -/
theorem tensorToMandelMatrix_mulVec_svec {d : ℕ} {C : Elasticity.FourthOrderTensor (Fin d)}
    (hC : Elasticity.HasMinorSymm C)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
    tensorToMandelMatrix C *ᵥ (Matrix.svecEquiv A).ofLp =
      (Matrix.svecEquiv ⟨Elasticity.applyMatrix C (A : Matrix (Fin d) (Fin d) ℝ),
        Matrix.isHermitian_iff_isSelfAdjoint.1 (Matrix.isHermitian_iff_isSymm.2
          (Elasticity.isSymm_applyMatrix_of_hasMinorSymm hC
            (A : Matrix (Fin d) (Fin d) ℝ)))⟩).ofLp := by
  ext ij
  rw [tensorToMandelMatrix_mulVec_svec_entry]
  let B : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    ⟨Elasticity.applyMatrix C (A : Matrix (Fin d) (Fin d) ℝ),
      Matrix.isHermitian_iff_isSelfAdjoint.1 (Matrix.isHermitian_iff_isSymm.2
        (Elasticity.isSymm_applyMatrix_of_hasMinorSymm hC
          (A : Matrix (Fin d) (Fin d) ℝ)))⟩
  change ⟪(symmBasis ij : Matrix (Fin d) (Fin d) ℝ), (B : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ =
    (Matrix.svecEquiv B).ofLp ij
  rw [← selfAdjoint.coe_inner, ← Matrix.inner_svec, symmBasis,
    LinearIsometryEquiv.apply_symm_apply, EuclideanSpace.basisFun_inner]

/-- Frobenius quadratic pairing identity `svec(A)ᵀ C_M svec(B) = ⟪A, C : B⟫_F`. -/
theorem dotProduct_tensorToMandelMatrix_mulVec {d : ℕ}
    (C : Elasticity.FourthOrderTensor (Fin d))
    (A B : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
    (Matrix.svecEquiv A).ofLp ⬝ᵥ (tensorToMandelMatrix C *ᵥ (Matrix.svecEquiv B).ofLp) =
      ⟪(A : Matrix (Fin d) (Fin d) ℝ),
        Elasticity.applyMatrix C (B : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ := by
  rw [dotProduct]
  calc ∑ ij, (Matrix.svecEquiv A).ofLp ij * (tensorToMandelMatrix C *ᵥ (Matrix.svecEquiv B).ofLp) ij
      = ∑ ij, ⟪((Matrix.svecEquiv A).ofLp ij : ℝ) • (symmBasis ij : Matrix (Fin d) (Fin d) ℝ),
          Elasticity.applyMatrix C (B : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ := by
          refine Finset.sum_congr rfl fun ij _ ↦ ?_
          rw [tensorToMandelMatrix_mulVec_svec_entry, Matrix.frobenius_inner_smul_left,
            RCLike.conj_to_real]
    _ = ⟪∑ ij, ((Matrix.svecEquiv A).ofLp ij : ℝ) • (symmBasis ij : Matrix (Fin d) (Fin d) ℝ),
          Elasticity.applyMatrix C (B : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ := (sum_inner _ _ _).symm
    _ = ⟪(A : Matrix (Fin d) (Fin d) ℝ),
          Elasticity.applyMatrix C (B : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ := by
          rw [sum_svec_smul_symmBasis A]

/-- Diagonal Frobenius quadratic form identity for `tensorToMandelMatrix C`. -/
theorem dotProduct_tensorToMandelMatrix_mulVec_self {d : ℕ}
    (C : Elasticity.FourthOrderTensor (Fin d)) (x : MandelVec d) :
    x.ofLp ⬝ᵥ (tensorToMandelMatrix C *ᵥ x.ofLp) =
      ⟪(Matrix.svecEquiv.symm x : Matrix (Fin d) (Fin d) ℝ),
        Elasticity.applyMatrix C (Matrix.svecEquiv.symm x : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ := by
  have hx := dotProduct_tensorToMandelMatrix_mulVec C (Matrix.svecEquiv.symm x)
    (Matrix.svecEquiv.symm x)
  rwa [Matrix.svecEquiv.apply_symm_apply] at hx

/-- Major symmetry of `C` implies symmetry of `tensorToMandelMatrix C`. -/
theorem isSymm_tensorToMandelMatrix_of_hasMajorSymm {d : ℕ}
    {C : Elasticity.FourthOrderTensor (Fin d)} (hC : Elasticity.HasMajorSymm C) :
    (tensorToMandelMatrix C).IsSymm := by
  ext ij kl
  rw [Matrix.transpose_apply, tensorToMandelMatrix_apply, tensorToMandelMatrix_apply]
  change ⟪(symmBasis kl : Matrix (Fin d) (Fin d) ℝ),
      Elasticity.applyMatrix C (symmBasis ij : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ =
    ⟪(symmBasis ij : Matrix (Fin d) (Fin d) ℝ),
      Elasticity.applyMatrix C (symmBasis kl : Matrix (Fin d) (Fin d) ℝ)⟫_ℝ
  rw [Elasticity.frobenius_inner_applyMatrix_of_hasMajorSymm hC, real_inner_comm]

/-- Positive definiteness of `tensorToMandelMatrix C` is equivalent to strict positivity of
`⟪A, C : A⟫_F` on nonzero symmetric `d × d` matrices (under major symmetry). -/
theorem posDef_tensorToMandelMatrix_iff {d : ℕ} {C : Elasticity.FourthOrderTensor (Fin d)}
    (hMaj : Elasticity.HasMajorSymm C) :
    (tensorToMandelMatrix C).PosDef ↔
      ∀ A : Matrix (Fin d) (Fin d) ℝ, A.IsSymm → A ≠ 0 →
        0 < ⟪A, Elasticity.applyMatrix C A⟫_ℝ := by
  have hSymm : (tensorToMandelMatrix C).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.2 (isSymm_tensorToMandelMatrix_of_hasMajorSymm hMaj)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, hpos⟩ A hA hAne
    let Asub : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
      ⟨A, Matrix.isHermitian_iff_isSelfAdjoint.1 (Matrix.isHermitian_iff_isSymm.2 hA)⟩
    have hv : (Matrix.svecEquiv Asub).ofLp ≠ 0 := by
      intro hv0
      apply hAne
      have hsub0 : Matrix.svecEquiv Asub = 0 := by ext ij; exact congrFun hv0 ij
      have hAsub0 : Asub = 0 :=
        Matrix.svecEquiv.injective (by rw [LinearIsometryEquiv.map_zero]; exact hsub0)
      exact congrArg Subtype.val hAsub0
    have hdot := hpos hv
    simp only [star_trivial] at hdot
    rwa [dotProduct_tensorToMandelMatrix_mulVec] at hdot
  · intro hApos
    refine ⟨hSymm, fun x hx ↦ ?_⟩
    simp only [star_trivial]
    let xLp : MandelVec d := WithLp.toLp 2 x
    let A : Matrix (Fin d) (Fin d) ℝ :=
      (Matrix.svecEquiv.symm xLp : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))
    have hAsymm : A.IsSymm :=
      Matrix.isHermitian_iff_isSymm.1 (selfAdjoint.isHermitian_coe (Matrix.svecEquiv.symm xLp))
    have hAne : A ≠ 0 := by
      intro hA0
      apply hx
      have hsub0 : Matrix.svecEquiv.symm xLp = 0 := Subtype.ext hA0
      have hxLp0 : xLp = 0 := by
        have h0 := congrArg Matrix.svecEquiv hsub0
        rwa [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.map_zero] at h0
      ext ij; exact congrArg (fun z : MandelVec d ↦ z ij) hxLp0
    exact dotProduct_tensorToMandelMatrix_mulVec_self C xLp ▸ hApos A hAsymm hAne

end MandelNotation

/-! ### 2. Rectangular Periodic Cell and Continuum Weak Form -/

section PeriodicWeakForm

/-- Rectangular periodic unit cell `Y = ∏ α, (0, l α)`. -/
def cellDomain {d : ℕ} (l : Fin d → ℝ) : Set (Fin d → ℝ) := PeriodicBox.boxDomain 0 l

theorem cellDomain_def {d : ℕ} (l : Fin d → ℝ) :
    cellDomain l = PeriodicBox.boxDomain 0 l := by rfl

@[simp, grind =]
theorem mem_cellDomain {d : ℕ} {l x : Fin d → ℝ} :
    x ∈ cellDomain l ↔ ∀ α, 0 < x α ∧ x α < l α := by simp [cellDomain_def]

/-- Volume `|Y| = ∏ α, safeLen (l α)` of the periodic cell. -/
noncomputable def cellVol {d : ℕ} (l : Fin d → ℝ) : ℝ := PeriodicBox.boxVol l

theorem cellVol_def {d : ℕ} (l : Fin d → ℝ) : cellVol l = PeriodicBox.boxVol l := by rfl

theorem cellVol_pos {d : ℕ} (l : Fin d → ℝ) : 0 < cellVol l := PeriodicBox.boxVol_pos l

theorem cellVol_eq_prod {d : ℕ} {l : Fin d → ℝ} (hl : ∀ α, 0 < l α) :
    cellVol l = ∏ α, l α := PeriodicBox.boxVol_eq_prod hl

private lemma freq_abs_le_sobolevWeight_one {d : ℕ} (l : Fin d → ℝ) (k : Fin d → ℤ)
    (j : Fin d) : |PeriodicBox.freq l k j| ≤ PeriodicBox.sobolevWeight l 1 k := by
  have hsq : PeriodicBox.freq l k j ^ 2 ≤ 1 + PeriodicBox.freqSq l k := by
    have hle : PeriodicBox.freq l k j ^ 2 ≤ ∑ i : Fin d, PeriodicBox.freq l k i ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
    rw [PeriodicBox.freqSq_def]; linarith
  calc |PeriodicBox.freq l k j|
      = Real.sqrt (PeriodicBox.freq l k j ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (1 + PeriodicBox.freqSq l k) := Real.sqrt_le_sqrt hsq
    _ = PeriodicBox.sobolevWeight l 1 k := by rw [PeriodicBox.sobolevWeight_def, Real.sqrt_eq_rpow]

private lemma memℓp_periodicPartial {d : ℕ} (l : Fin d → ℝ) (j : Fin d)
    (u : PeriodicBox.PeriodicBoxSobolev l 1) :
    Memℓp (fun k ↦ PeriodicBox.normWeight l 0 k •
      (Complex.I * (PeriodicBox.freq l k j : ℂ) * u.coeff k)) 2 := by
  refine u.memℓp.mono' fun k ↦ ?_
  simp only [norm_smul, Real.norm_of_nonneg (PeriodicBox.normWeight_nonneg _ _ _), norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real]
  rw [PeriodicBox.normWeight_def, PeriodicBox.normWeight_def,
    PeriodicBox.sobolevWeight_zero_left, mul_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (freq_abs_le_sobolevWeight_one l k j) (norm_nonneg _))
    (Real.sqrt_nonneg _)

/-- Partial derivative `∂_j : H¹(Y) →L[ℂ] L²(Y)` acting in Fourier space by multiplication with
`i * ξ_j(k)`. -/
noncomputable def periodicPartial {d : ℕ} (l : Fin d → ℝ) (j : Fin d) :
    PeriodicBox.PeriodicBoxSobolev l 1 →L[ℂ] PeriodicBox.PeriodicBoxSobolev l 0 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨fun k ↦ Complex.I * (PeriodicBox.freq l k j : ℂ) * u.coeff k,
          memℓp_periodicPartial l j u⟩
      map_add' := fun u v ↦ by ext k; simp [mul_add]
      map_smul' := fun c u ↦ by ext k; simp; ring }
    1 fun u ↦ by
      rw [one_mul]
      let v : PeriodicBox.PeriodicBoxSobolev l 0 :=
        ⟨fun k ↦ Complex.I * (PeriodicBox.freq l k j : ℂ) * u.coeff k,
          memℓp_periodicPartial l j u⟩
      have hsq : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        refine hasSum_le (fun k ↦ ?_) (PeriodicBox.hasSum_norm_sq v)
          (PeriodicBox.hasSum_norm_sq u)
        simp only [v, Real.rpow_zero, mul_one, Real.rpow_one, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
        have hle : PeriodicBox.freq l k j ^ 2 ≤ 1 + PeriodicBox.freqSq l k := by
          have h1 : PeriodicBox.freq l k j ^ 2 ≤ ∑ i : Fin d, PeriodicBox.freq l k i ^ 2 :=
            Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
          rw [PeriodicBox.freqSq_def]; linarith
        rw [mul_assoc, mul_pow, sq_abs]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (PeriodicBox.boxVol_pos l).le
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

theorem periodicPartial_def {d : ℕ} (l : Fin d → ℝ) (j : Fin d)
    (u : PeriodicBox.PeriodicBoxSobolev l 1) :
    (periodicPartial l j u).coeff =
      fun k ↦ Complex.I * (PeriodicBox.freq l k j : ℂ) * u.coeff k := by rfl

@[simp, grind =]
theorem periodicPartial_coeff {d : ℕ} (l : Fin d → ℝ) (j : Fin d)
    (u : PeriodicBox.PeriodicBoxSobolev l 1) (k : Fin d → ℤ) :
    (periodicPartial l j u).coeff k =
      Complex.I * (PeriodicBox.freq l k j : ℂ) * u.coeff k := by rfl

theorem norm_periodicPartial_le {d : ℕ} (l : Fin d → ℝ) (j : Fin d)
    (u : PeriodicBox.PeriodicBoxSobolev l 1) : ‖periodicPartial l j u‖ ≤ ‖u‖ := by
  have h1 := (periodicPartial l j).le_opNorm u
  have h2 : ‖periodicPartial l j‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  nlinarith [norm_nonneg u]

/-- Real-valuedness (`conj u = u`) is preserved by `periodicPartial`. -/
theorem periodicPartial_conj {d : ℕ} (l : Fin d → ℝ) (j : Fin d)
    (u : PeriodicBox.PeriodicBoxSobolev l 1) (hu : PeriodicBox.conj u = u) :
    PeriodicBox.conj (periodicPartial l j u) = periodicPartial l j u := by
  ext k
  have hk : starRingEnd ℂ (u.coeff (-k)) = u.coeff k := by
    simpa [PeriodicBox.conj_coeff] using
      congrArg (fun w : PeriodicBox.PeriodicBoxSobolev l 1 ↦ w.coeff k) hu
  simp only [PeriodicBox.conj_coeff, periodicPartial_coeff, map_mul, Complex.conj_I,
    PeriodicBox.freq_neg, Complex.ofReal_neg, map_neg, Complex.conj_ofReal, hk]
  ring

theorem periodicPartial_coeff_zero {d : ℕ} (l : Fin d → ℝ) (j : Fin d)
    (u : PeriodicBox.PeriodicBoxSobolev l 1) : (periodicPartial l j u).coeff 0 = 0 := by
  simp [periodicPartial_coeff]

/-- Space `V` of real-valued zero-mean periodic `H¹` displacement fluctuations on the cell. -/
def RealZeroMeanPeriodicH1 {d : ℕ} (l : Fin d → ℝ) :
    Submodule ℝ (Fin d → PeriodicBox.PeriodicBoxSobolev l 1) where
  carrier := {v | ∀ α, PeriodicBox.conj (v α) = v α ∧ (v α).coeff 0 = 0}
  zero_mem' α := ⟨by ext k; simp, by simp⟩
  add_mem' ha hb α := ⟨by rw [Pi.add_apply, PeriodicBox.conj_add, (ha α).1, (hb α).1],
    by simp [(ha α).2, (hb α).2]⟩
  smul_mem' r v hv α := ⟨by
    have hr : (r • v α) = (r : ℂ) • v α := rfl
    rw [Pi.smul_apply, hr, PeriodicBox.conj_smul, Complex.conj_ofReal, (hv α).1],
    by simp [(hv α).2]⟩

theorem realZeroMeanPeriodicH1_def {d : ℕ} (l : Fin d → ℝ) :
    (RealZeroMeanPeriodicH1 l : Set (Fin d → PeriodicBox.PeriodicBoxSobolev l 1)) =
      {v | ∀ α, PeriodicBox.conj (v α) = v α ∧ (v α).coeff 0 = 0} := by rfl

@[simp, grind =]
theorem mem_realZeroMeanPeriodicH1_iff {d : ℕ} {l : Fin d → ℝ}
    {v : Fin d → PeriodicBox.PeriodicBoxSobolev l 1} :
    v ∈ RealZeroMeanPeriodicH1 l ↔
      ∀ α, PeriodicBox.conj (v α) = v α ∧ (v α).coeff 0 = 0 := by rfl

/-- Spatial displacement gradient `(∇v(x))_{α β} = ∂_β v_α(x)` as an `L²` representative. -/
noncomputable def gradField {d : ℕ} {l : Fin d → ℝ} (hl : ∀ α, 0 < l α)
    (v : Fin d → PeriodicBox.PeriodicBoxSobolev l 1) (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun α β ↦
    (PeriodicBox.toL2 0 l hl
      ⟨(periodicPartial l β (v α)).coeff,
        (funext fun j ↦ (sub_zero (l j)).symm : l = fun j ↦ l j - 0) ▸
          (periodicPartial l β (v α)).memℓp⟩ x).re

theorem gradField_def {d : ℕ} {l : Fin d → ℝ} (hl : ∀ α, 0 < l α)
    (v : Fin d → PeriodicBox.PeriodicBoxSobolev l 1) (x : Fin d → ℝ) :
    gradField hl v x = Matrix.of fun α β ↦
      (PeriodicBox.toL2 0 l hl
        ⟨(periodicPartial l β (v α)).coeff,
          (funext fun j ↦ (sub_zero (l j)).symm : l = fun j ↦ l j - 0) ▸
            (periodicPartial l β (v α)).memℓp⟩ x).re := by rfl

@[simp, grind =]
theorem gradField_apply {d : ℕ} {l : Fin d → ℝ} (hl : ∀ α, 0 < l α)
    (v : Fin d → PeriodicBox.PeriodicBoxSobolev l 1) (x : Fin d → ℝ) (α β : Fin d) :
    gradField hl v x α β =
      (PeriodicBox.toL2 0 l hl
        ⟨(periodicPartial l β (v α)).coeff,
          (funext fun j ↦ (sub_zero (l j)).symm : l = fun j ↦ l j - 0) ▸
            (periodicPartial l β (v α)).memℓp⟩ x).re := by rfl

/-- Mandel symmetrized gradient field `∂v(x) = strainToMandel (gradField hl v x)`. -/
noncomputable def symGradField {d : ℕ} {l : Fin d → ℝ} (hl : ∀ α, 0 < l α)
    (v : Fin d → PeriodicBox.PeriodicBoxSobolev l 1) (x : Fin d → ℝ) : MandelVec d :=
  strainToMandel (gradField hl v x)

theorem symGradField_def {d : ℕ} {l : Fin d → ℝ} (hl : ∀ α, 0 < l α)
    (v : Fin d → PeriodicBox.PeriodicBoxSobolev l 1) (x : Fin d → ℝ) :
    symGradField hl v x = strainToMandel (gradField hl v x) := by rfl

private lemma isFiniteMeasure_boxDomain {d : ℕ} {l : Fin d → ℝ} (hl : ∀ α, 0 < l α) :
    MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (PeriodicBox.boxDomain 0 l)) :=
  ⟨by
    rw [MeasureTheory.Measure.restrict_apply_univ,
      PeriodicBox.volume_boxDomain (fun j ↦ by simpa using hl j)]
    exact ENNReal.ofReal_lt_top⟩

private lemma memLp_gradField_entry {d : ℕ} {l : Fin d → ℝ} (hl : ∀ α, 0 < l α)
    (v : Fin d → PeriodicBox.PeriodicBoxSobolev l 1) (α β : Fin d) :
    MeasureTheory.MemLp (fun x ↦ gradField hl v x α β) 2
      (MeasureTheory.volume.restrict (cellDomain l)) := by
  let u₀ : PeriodicBox.PeriodicBoxSobolev (fun j ↦ l j - 0) 0 :=
    ⟨(periodicPartial l β (v α)).coeff,
      (funext fun j ↦ (sub_zero (l j)).symm : l = fun j ↦ l j - 0) ▸
        (periodicPartial l β (v α)).memℓp⟩
  let f := PeriodicBox.toL2 0 l hl u₀
  have hf : MeasureTheory.MemLp (f : (Fin d → ℝ) → ℂ) 2
      (MeasureTheory.volume.restrict (PeriodicBox.boxDomain 0 l)) := MeasureTheory.Lp.memLp f
  rw [cellDomain_def]
  change MeasureTheory.MemLp (fun x ↦ (f x).re) 2
    (MeasureTheory.volume.restrict (PeriodicBox.boxDomain 0 l))
  exact hf.of_le (Complex.continuous_re.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm (f x))

private lemma integrableOn_gradField_entry {d : ℕ} {l : Fin d → ℝ} (hl : ∀ α, 0 < l α)
    (v : Fin d → PeriodicBox.PeriodicBoxSobolev l 1) (α β : Fin d) :
    MeasureTheory.IntegrableOn (fun x ↦ gradField hl v x α β) (cellDomain l) := by
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (cellDomain l)) := by
    rw [cellDomain_def]; exact isFiniteMeasure_boxDomain hl
  exact (memLp_gradField_entry hl v α β).integrable one_le_two

/-- Every component of `gradField hl v` has zero mean over `cellDomain l`. -/
theorem integral_gradField_eq_zero {d : ℕ} {l : Fin d → ℝ} (hl : ∀ α, 0 < l α)
    (v : Fin d → PeriodicBox.PeriodicBoxSobolev l 1) (α β : Fin d) :
    ∫ x in cellDomain l, gradField hl v x α β = 0 := by
  have : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.volume.restrict (PeriodicBox.boxDomain 0 l)) :=
    isFiniteMeasure_boxDomain hl
  let u₀ : PeriodicBox.PeriodicBoxSobolev (fun j ↦ l j - 0) 0 :=
    ⟨(periodicPartial l β (v α)).coeff,
      (funext fun j ↦ (sub_zero (l j)).symm : l = fun j ↦ l j - 0) ▸
        (periodicPartial l β (v α)).memℓp⟩
  let f := PeriodicBox.toL2 0 l hl u₀
  have hf : MeasureTheory.Integrable (f : (Fin d → ℝ) → ℂ)
      (MeasureTheory.volume.restrict (PeriodicBox.boxDomain 0 l)) :=
    (MeasureTheory.Lp.memLp f).integrable one_le_two
  have hfc : PeriodicBox.boxFourierCoeff 0 l (f : (Fin d → ℝ) → ℂ) 0 = 0 := by
    rw [PeriodicBox.boxFourierCoeff_toL2]; exact periodicPartial_coeff_zero l β (v α)
  rw [PeriodicBox.boxFourierCoeff_def] at hfc
  have hchar : ∀ x : Fin d → ℝ, starRingEnd ℂ (PeriodicBox.boxChar 0 l 0 x) = 1 :=
    fun x ↦ by simp [PeriodicBox.boxChar_def]
  have hvol : ((PeriodicBox.boxVol (fun i ↦ l i - 0) : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.2 (PeriodicBox.boxVol_pos _).ne')
  have hint : ∫ x in PeriodicBox.boxDomain 0 l, (f : (Fin d → ℝ) → ℂ) x = 0 := by
    have h0 := mul_eq_zero.1 hfc |>.resolve_left hvol
    simpa only [hchar, mul_one] using h0
  rw [cellDomain_def]
  have hre : ∫ x in PeriodicBox.boxDomain 0 l, gradField hl v x α β =
      (∫ x in PeriodicBox.boxDomain 0 l, (f : (Fin d → ℝ) → ℂ) x).re :=
    Complex.reCLM.integral_comp_comm hf
  rw [hre, hint, Complex.zero_re]

/-- The Mandel symmetrized gradient `symGradField hl v` belongs to `L²(cellDomain l)`. -/
theorem symGradField_memLp {d : ℕ} {l : Fin d → ℝ} (hl : ∀ α, 0 < l α)
    (v : Fin d → PeriodicBox.PeriodicBoxSobolev l 1) :
    MeasureTheory.MemLp (symGradField hl v) 2
      (MeasureTheory.volume.restrict (cellDomain l)) := by
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (cellDomain l)) := by
    rw [cellDomain_def]; exact isFiniteMeasure_boxDomain hl
  have hcoord : ∀ ij : TauCeti.upperTriangle d,
      MeasureTheory.MemLp (fun x ↦ symGradField hl v x ij) 2
        (MeasureTheory.volume.restrict (cellDomain l)) := fun ij ↦ by
    simp only [symGradField_def, strainToMandel_apply]
    split_ifs
    · exact memLp_gradField_entry hl v ij.1.1 ij.1.2
    · exact ((memLp_gradField_entry hl v ij.1.1 ij.1.2).add
        (memLp_gradField_entry hl v ij.1.2 ij.1.1)).const_mul _
  have hsum : symGradField hl v = fun x ↦ ∑ ij : TauCeti.upperTriangle d,
      symGradField hl v x ij • EuclideanSpace.basisFun (TauCeti.upperTriangle d) ℝ ij := by
    ext x ij
    have hb := (EuclideanSpace.basisFun (TauCeti.upperTriangle d) ℝ).sum_repr
      (symGradField hl v x)
    exact (congrArg (fun z : MandelVec d ↦ z ij) hb).symm
  rw [hsum]
  have hfin : ∀ s : Finset (TauCeti.upperTriangle d), MeasureTheory.MemLp
      (fun x ↦ ∑ ij ∈ s, symGradField hl v x ij •
        EuclideanSpace.basisFun (TauCeti.upperTriangle d) ℝ ij) 2
      (MeasureTheory.volume.restrict (cellDomain l)) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact MeasureTheory.memLp_const (0 : MandelVec d)
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha' : MeasureTheory.MemLp
          (fun x ↦ symGradField hl v x a •
            EuclideanSpace.basisFun (TauCeti.upperTriangle d) ℝ a) 2
          (MeasureTheory.volume.restrict (cellDomain l)) :=
        (hcoord a).of_le_mul
          ((continuous_id.smul continuous_const).comp_aestronglyMeasurable
            (hcoord a).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ by rw [norm_smul, mul_comm])
      exact ha'.add ih
  exact hfin Finset.univ

/-- The Mandel symmetrized gradient `symGradField hl v` is integrable on `cellDomain l`. -/
theorem integrableOn_symGradField {d : ℕ} {l : Fin d → ℝ} (hl : ∀ α, 0 < l α)
    (v : Fin d → PeriodicBox.PeriodicBoxSobolev l 1) :
    MeasureTheory.IntegrableOn (symGradField hl v) (cellDomain l) := by
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (cellDomain l)) := by
    rw [cellDomain_def]; exact isFiniteMeasure_boxDomain hl
  exact (symGradField_memLp hl v).integrable one_le_two

/-- The Mandel symmetrized gradient `symGradField hl v` has zero mean over `cellDomain l`. -/
theorem integral_symGradField_eq_zero {d : ℕ} {l : Fin d → ℝ} (hl : ∀ α, 0 < l α)
    (v : Fin d → PeriodicBox.PeriodicBoxSobolev l 1) :
    ∫ x in cellDomain l, symGradField hl v x = 0 := by
  have hint := integrableOn_symGradField hl v
  ext ij
  have hproj := (EuclideanSpace.proj ij : StrongDual ℝ (MandelVec d)).integral_comp_comm hint
  change (EuclideanSpace.proj ij) (∫ x in cellDomain l, symGradField hl v x) = 0
  rw [← hproj]
  simp only [EuclideanSpace.coe_proj, symGradField_def, strainToMandel_apply]
  split_ifs
  · exact integral_gradField_eq_zero hl v ij.1.1 ij.1.2
  · rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add
        (integrableOn_gradField_entry hl v ij.1.1 ij.1.2)
        (integrableOn_gradField_entry hl v ij.1.2 ij.1.1),
      integral_gradField_eq_zero, integral_gradField_eq_zero, add_zero, mul_zero]

/-- Weak form (`eq:weak_form`) of periodic small-strain mechanical equilibrium, requiring
Bochner integrability of the virtual-work pairing against every test field
`v ∈ RealZeroMeanPeriodicH1 l`. -/
def IsWeakEquilibrium {d : ℕ} {l : Fin d → ℝ} (hl : ∀ α, 0 < l α)
    (σ : (Fin d → ℝ) → MandelVec d → MandelVec d) (εBar : MandelVec d)
    (u : Fin d → PeriodicBox.PeriodicBoxSobolev l 1) : Prop :=
  u ∈ RealZeroMeanPeriodicH1 l ∧
    ∀ v ∈ RealZeroMeanPeriodicH1 l,
      MeasureTheory.IntegrableOn
        (fun x ↦ ⟪symGradField hl v x, σ x (εBar + symGradField hl u x)⟫_ℝ) (cellDomain l) ∧
      ∫ x in cellDomain l, ⟪symGradField hl v x, σ x (εBar + symGradField hl u x)⟫_ℝ = 0

theorem isWeakEquilibrium_def {d : ℕ} {l : Fin d → ℝ} (hl : ∀ α, 0 < l α)
    (σ : (Fin d → ℝ) → MandelVec d → MandelVec d) (εBar : MandelVec d)
    (u : Fin d → PeriodicBox.PeriodicBoxSobolev l 1) :
    IsWeakEquilibrium hl σ εBar u = (u ∈ RealZeroMeanPeriodicH1 l ∧
      ∀ v ∈ RealZeroMeanPeriodicH1 l,
        MeasureTheory.IntegrableOn
          (fun x ↦ ⟪symGradField hl v x, σ x (εBar + symGradField hl u x)⟫_ℝ) (cellDomain l) ∧
        ∫ x in cellDomain l, ⟪symGradField hl v x, σ x (εBar + symGradField hl u x)⟫_ℝ = 0) := by
  rfl

theorem isWeakEquilibrium_iff {d : ℕ} {l : Fin d → ℝ} (hl : ∀ α, 0 < l α)
    {σ : (Fin d → ℝ) → MandelVec d → MandelVec d} {εBar : MandelVec d}
    {u : Fin d → PeriodicBox.PeriodicBoxSobolev l 1} :
    IsWeakEquilibrium hl σ εBar u ↔ u ∈ RealZeroMeanPeriodicH1 l ∧
      ∀ v ∈ RealZeroMeanPeriodicH1 l,
        MeasureTheory.IntegrableOn
          (fun x ↦ ⟪symGradField hl v x, σ x (εBar + symGradField hl u x)⟫_ℝ) (cellDomain l) ∧
        ∫ x in cellDomain l, ⟪symGradField hl v x, σ x (εBar + symGradField hl u x)⟫_ℝ = 0 :=
  Iff.rfl

/-- An `L²(cellDomain l)` stress field automatically makes every weak-form pairing integrable,
so vanishing of the weak-form integrals suffices for `IsWeakEquilibrium`. -/
theorem isWeakEquilibrium_of_memLp {d : ℕ} {l : Fin d → ℝ} (hl : ∀ α, 0 < l α)
    {σ : (Fin d → ℝ) → MandelVec d → MandelVec d} {εBar : MandelVec d}
    {u : Fin d → PeriodicBox.PeriodicBoxSobolev l 1}
    (hu : u ∈ RealZeroMeanPeriodicH1 l)
    (hL2 : MeasureTheory.MemLp (fun x ↦ σ x (εBar + symGradField hl u x)) 2
      (MeasureTheory.volume.restrict (cellDomain l)))
    (hint0 : ∀ v ∈ RealZeroMeanPeriodicH1 l,
      ∫ x in cellDomain l, ⟪symGradField hl v x, σ x (εBar + symGradField hl u x)⟫_ℝ = 0) :
    IsWeakEquilibrium hl σ εBar u := by
  refine ⟨hu, fun v hv ↦ ⟨?_, hint0 v hv⟩⟩
  have hvv : MeasureTheory.MemLp (symGradField hl v) 2
      (MeasureTheory.volume.restrict (cellDomain l)) := symGradField_memLp hl v
  exact (MeasureTheory.MemLp.integrable_mul hvv.norm hL2.norm).mono'
    (hvv.aestronglyMeasurable.inner hL2.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _)

/-- Any admissible fluctuation `u ∈ RealZeroMeanPeriodicH1 l` is a weak equilibrium for any
spatially constant stress `σ₀` (non-vacuity of `IsWeakEquilibrium`). -/
theorem isWeakEquilibrium_const_stress {d : ℕ} {l : Fin d → ℝ} (hl : ∀ α, 0 < l α)
    (σ₀ εBar : MandelVec d) {u : Fin d → PeriodicBox.PeriodicBoxSobolev l 1}
    (hu : u ∈ RealZeroMeanPeriodicH1 l) :
    IsWeakEquilibrium hl (fun _ _ ↦ σ₀) εBar u := by
  refine ⟨hu, fun v _ ↦ ?_⟩
  let f : StrongDual ℝ (MandelVec d) := innerSL ℝ σ₀
  have hint_v : MeasureTheory.IntegrableOn (symGradField hl v) (cellDomain l) :=
    integrableOn_symGradField hl v
  have heq : (fun x ↦ ⟪symGradField hl v x, σ₀⟫_ℝ) = fun x ↦ f (symGradField hl v x) := by
    ext x; exact real_inner_comm _ _
  rw [heq]
  refine ⟨f.integrable_comp hint_v, ?_⟩
  rw [f.integral_comp_comm hint_v, integral_symGradField_eq_zero hl v, map_zero]

/-- If a test field `v ∈ RealZeroMeanPeriodicH1 l` produces a non-integrable pairing, then
`IsWeakEquilibrium` fails even if the Mathlib Bochner integral defaults to `0`. -/
theorem not_isWeakEquilibrium_of_not_integrableOn {d : ℕ} {l : Fin d → ℝ} (hl : ∀ α, 0 < l α)
    {σ : (Fin d → ℝ) → MandelVec d → MandelVec d} {εBar : MandelVec d}
    {u v : Fin d → PeriodicBox.PeriodicBoxSobolev l 1}
    (hv : v ∈ RealZeroMeanPeriodicH1 l)
    (hni : ¬ MeasureTheory.IntegrableOn
      (fun x ↦ ⟪symGradField hl v x, σ x (εBar + symGradField hl u x)⟫_ℝ) (cellDomain l)) :
    ¬ IsWeakEquilibrium hl σ εBar u :=
  fun h ↦ hni (h.2 v hv).1

end PeriodicWeakForm

/-! ### 3. Discrete FEM System, Linearization, and Positive Semidefiniteness -/

section DiscreteFEM

/-- Discrete symmetrized gradient operator `B` mapping nodal displacements `(β, I)` to Mandel
strains at quadrature points `(ij, q)`. -/
noncomputable def gradMat {d : ℕ} {Q N : Type*} (BComp : Fin d → Q → N → ℝ) :
    Matrix (TauCeti.upperTriangle d × Q) (Fin d × N) ℝ :=
  Matrix.of fun pq j ↦
    if pq.1.1.1 = pq.1.1.2 then
      if j.1 = pq.1.1.1 then BComp pq.1.1.1 pq.2 j.2 else 0
    else (√2)⁻¹ * (if j.1 = pq.1.1.1 then BComp pq.1.1.2 pq.2 j.2
      else if j.1 = pq.1.1.2 then BComp pq.1.1.1 pq.2 j.2 else 0)

theorem gradMat_def {d : ℕ} {Q N : Type*} (BComp : Fin d → Q → N → ℝ) :
    gradMat BComp = Matrix.of fun pq j ↦
      if pq.1.1.1 = pq.1.1.2 then
        if j.1 = pq.1.1.1 then BComp pq.1.1.1 pq.2 j.2 else 0
      else (√2)⁻¹ * (if j.1 = pq.1.1.1 then BComp pq.1.1.2 pq.2 j.2
        else if j.1 = pq.1.1.2 then BComp pq.1.1.1 pq.2 j.2 else 0) := by rfl

@[simp, grind =]
theorem gradMat_apply {d : ℕ} {Q N : Type*} (BComp : Fin d → Q → N → ℝ)
    (pq : TauCeti.upperTriangle d × Q) (j : Fin d × N) :
    gradMat BComp pq j =
      if pq.1.1.1 = pq.1.1.2 then
        if j.1 = pq.1.1.1 then BComp pq.1.1.1 pq.2 j.2 else 0
      else (√2)⁻¹ * (if j.1 = pq.1.1.1 then BComp pq.1.1.2 pq.2 j.2
        else if j.1 = pq.1.1.2 then BComp pq.1.1.1 pq.2 j.2 else 0) := by rfl

/-- Applying `gradMat BComp` to nodal displacements `u` yields `strainToMandel (∇_q u)` at every
quadrature point `q`. -/
theorem gradMat_mulVec_eq_strainToMandel {d : ℕ} {Q N : Type*} [Fintype N]
    (BComp : Fin d → Q → N → ℝ) (u : Fin d × N → ℝ) (ij : TauCeti.upperTriangle d) (q : Q) :
    (gradMat BComp *ᵥ u) (ij, q) =
      strainToMandel (Matrix.of fun α β ↦ ∑ I : N, BComp β q I * u (α, I)) ij := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, strainToMandel_apply]
  rcases eq_or_lt_of_le ij.2 with heq | hlt
  · simp only [gradMat_apply, heq, ↓reduceIte, Matrix.of_apply]
    rw [Finset.sum_eq_single ij.1.2]
    · simp
    · intro β _ hβ; simp [hβ]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [gradMat_apply, hlt.ne, ↓reduceIte, Matrix.of_apply]
    have hsum : ∀ β : Fin d, ∑ I : N, (√2)⁻¹ * (if β = ij.1.1 then BComp ij.1.2 q I
        else if β = ij.1.2 then BComp ij.1.1 q I else 0) * u (β, I) =
        (√2)⁻¹ * (if β = ij.1.1 then ∑ I : N, BComp ij.1.2 q I * u (ij.1.1, I)
          else if β = ij.1.2 then ∑ I : N, BComp ij.1.1 q I * u (ij.1.2, I) else 0) := by
      intro β; split_ifs with h1 h2
      · subst h1; simp only [mul_assoc, ← Finset.mul_sum]
      · subst h2; simp only [mul_assoc, ← Finset.mul_sum]
      · simp
    simp_rw [hsum, ← Finset.mul_sum]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ij.1.1)]
    have hmem2 : ij.1.2 ∈ Finset.univ.erase ij.1.1 :=
      Finset.mem_erase.2 ⟨hlt.ne', Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem2]
    have hrest : ∑ x ∈ (Finset.univ.erase ij.1.1).erase ij.1.2,
        (if x = ij.1.1 then ∑ I : N, BComp ij.1.2 q I * u (ij.1.1, I)
          else if x = ij.1.2 then ∑ I : N, BComp ij.1.1 q I * u (ij.1.2, I) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx2 := Finset.mem_erase.1 hx; have hx1 := Finset.mem_erase.1 hx2.2
      simp [hx1.1, hx2.1]
    simp [hlt.ne', hrest]

/-- Constant rigid-body translation vector `c` repeated across all FE nodes `I`. -/
def constTranslation {d : ℕ} {N : Type*} (c : Fin d → ℝ) : Fin d × N → ℝ := fun p ↦ c p.1

theorem constTranslation_def {d : ℕ} {N : Type*} (c : Fin d → ℝ) :
    constTranslation (N := N) c = fun p ↦ c p.1 := by rfl

@[simp, grind =]
theorem constTranslation_apply {d : ℕ} {N : Type*} (c : Fin d → ℝ) (p : Fin d × N) :
    constTranslation c p = c p.1 := by rfl

/-- Under `∑_I ∂_β φ_I(x_q) = 0`, rigid-body translations lie in `ker(B)`. -/
theorem gradMat_mulVec_constTranslation_eq_zero {d : ℕ} {Q N : Type*} [Fintype N]
    {BComp : Fin d → Q → N → ℝ} (hB : ∀ β q, ∑ I : N, BComp β q I = 0) (c : Fin d → ℝ) :
    gradMat BComp *ᵥ constTranslation c = 0 := by
  ext ⟨ij, q⟩
  rw [gradMat_mulVec_eq_strainToMandel, Pi.zero_apply]
  have hzero : (Matrix.of fun α β ↦ ∑ I : N, BComp β q I * constTranslation c (α, I)) = 0 := by
    ext α β
    simp only [Matrix.of_apply, constTranslation_apply, ← Finset.sum_mul, hB β q, zero_mul,
      Matrix.zero_apply]
  rw [hzero, strainToMandel_zero]; rfl

/-- Diagonal quadrature weight matrix `W` storing `w q` on each `(ij, q)` block. -/
def quadWeightMat (d : ℕ) {Q : Type*} [DecidableEq Q] (w : Q → ℝ) :
    Matrix (TauCeti.upperTriangle d × Q) (TauCeti.upperTriangle d × Q) ℝ :=
  Matrix.diagonal fun pq ↦ w pq.2

theorem quadWeightMat_def (d : ℕ) {Q : Type*} [DecidableEq Q] (w : Q → ℝ) :
    quadWeightMat d w = Matrix.diagonal fun pq ↦ w pq.2 := by rfl

@[simp, grind =]
theorem quadWeightMat_apply (d : ℕ) {Q : Type*} [DecidableEq Q] (w : Q → ℝ)
    (pq₁ pq₂ : TauCeti.upperTriangle d × Q) :
    quadWeightMat d w pq₁ pq₂ = if pq₁ = pq₂ then w pq₁.2 else 0 := by
  rw [quadWeightMat_def, Matrix.diagonal_apply]

/-- Block-diagonal constitutive tangent matrix `C` at quadrature points `q`. -/
def tangentBlockMat {d : ℕ} {Q : Type*} [DecidableEq Q]
    (C : Q → Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ) :
    Matrix (TauCeti.upperTriangle d × Q) (TauCeti.upperTriangle d × Q) ℝ :=
  Matrix.of fun pq₁ pq₂ ↦ if pq₁.2 = pq₂.2 then C pq₁.2 pq₁.1 pq₂.1 else 0

theorem tangentBlockMat_def {d : ℕ} {Q : Type*} [DecidableEq Q]
    (C : Q → Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ) :
    tangentBlockMat C = Matrix.of fun pq₁ pq₂ ↦
      if pq₁.2 = pq₂.2 then C pq₁.2 pq₁.1 pq₂.1 else 0 := by rfl

@[simp, grind =]
theorem tangentBlockMat_apply {d : ℕ} {Q : Type*} [DecidableEq Q]
    (C : Q → Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ)
    (pq₁ pq₂ : TauCeti.upperTriangle d × Q) :
    tangentBlockMat C pq₁ pq₂ = if pq₁.2 = pq₂.2 then C pq₁.2 pq₁.1 pq₂.1 else 0 := by rfl

/-- `W` and the block-diagonal constitutive tangent `C` commute (`W * C = C * W`). -/
theorem quadWeightMat_mul_tangentBlockMat_comm {d : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
    (w : Q → ℝ) (C : Q → Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ) :
    quadWeightMat d w * tangentBlockMat C = tangentBlockMat C * quadWeightMat d w := by
  ext ⟨i, q₁⟩ ⟨j, q₂⟩
  simp only [Matrix.mul_apply, quadWeightMat_apply, tangentBlockMat_apply, Fintype.sum_prod_type]
  have hl : (∑ x : TauCeti.upperTriangle d, ∑ y : Q,
      (if (i, q₁) = (x, y) then w q₁ else 0) * (if y = q₂ then C y x j else 0)) =
      if q₁ = q₂ then w q₁ * C q₁ i j else 0 := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single q₁]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ q₁) h
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by
        simp [show (i, q₁) ≠ (x, y) from fun h ↦ hx (congrArg Prod.fst h).symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hr : (∑ x : TauCeti.upperTriangle d, ∑ y : Q,
      (if q₁ = y then C q₁ i x else 0) * (if (x, y) = (j, q₂) then w y else 0)) =
      if q₁ = q₂ then w q₁ * C q₁ i j else 0 := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single q₂]
      · simp only [↓reduceIte]; split_ifs with h <;> [rw [h, mul_comm]; simp]
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ q₂) h
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦ by
        simp [show (x, y) ≠ (j, q₂) from fun h ↦ hx (congrArg Prod.fst h)]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hl, hr]

/-- Global FEM stiffness matrix `K = Bᵀ W C B`. -/
noncomputable def stiffnessMat {d : ℕ} {Q N : Type*} [Fintype Q] [DecidableEq Q]
    (BComp : Fin d → Q → N → ℝ) (w : Q → ℝ)
    (C : Q → Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ) :
    Matrix (Fin d × N) (Fin d × N) ℝ :=
  (gradMat BComp)ᵀ * quadWeightMat d w * tangentBlockMat C * gradMat BComp

theorem stiffnessMat_def {d : ℕ} {Q N : Type*} [Fintype Q] [DecidableEq Q]
    (BComp : Fin d → Q → N → ℝ) (w : Q → ℝ)
    (C : Q → Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ) :
    stiffnessMat BComp w C =
      (gradMat BComp)ᵀ * quadWeightMat d w * tangentBlockMat C * gradMat BComp := by rfl

/-- Rigid-body translations lie in `ker(K)` whenever `∑_I ∂_β φ_I(x_q) = 0`. -/
theorem stiffnessMat_mulVec_constTranslation_eq_zero {d : ℕ} {Q N : Type*} [Fintype Q]
    [Fintype N] [DecidableEq Q] {BComp : Fin d → Q → N → ℝ}
    (hB : ∀ β q, ∑ I : N, BComp β q I = 0) (w : Q → ℝ)
    (C : Q → Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ) (c : Fin d → ℝ) :
    stiffnessMat BComp w C *ᵥ constTranslation c = 0 := by
  rw [stiffnessMat_def, ← Matrix.mulVec_mulVec, gradMat_mulVec_constTranslation_eq_zero hB c,
    Matrix.mulVec_zero]

/-- If every local constitutive tangent `C q` is symmetric, then `stiffnessMat BComp w C` is
symmetric. -/
theorem isSymm_stiffnessMat {d : ℕ} {Q N : Type*} [Fintype Q] [DecidableEq Q]
    (BComp : Fin d → Q → N → ℝ) (w : Q → ℝ)
    {C : Q → Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ}
    (hC : ∀ q, (C q).IsSymm) : (stiffnessMat BComp w C).IsSymm := by
  have hW : (quadWeightMat d w).IsSymm := Matrix.isSymm_diagonal _
  have hCB : (tangentBlockMat C).IsSymm := by
    ext ⟨i, q₁⟩ ⟨j, q₂⟩
    by_cases hq : q₁ = q₂ <;> simp [hq, eq_comm, (hC _).apply]
  rw [Matrix.IsSymm, stiffnessMat_def, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hCB.eq, hW.eq]
  simp only [Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc (tangentBlockMat C) (quadWeightMat d w),
    ← quadWeightMat_mul_tangentBlockMat_comm w C, Matrix.mul_assoc]

/-- Quadratic elastic energy pairing `uᵀ K v = ∑_q w_q (B_q u)ᵀ C_q (B_q v)`. -/
theorem dotProduct_stiffnessMat_mulVec {d : ℕ} {Q N : Type*} [Fintype Q] [Fintype N]
    [DecidableEq Q] (BComp : Fin d → Q → N → ℝ) (w : Q → ℝ)
    (C : Q → Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ)
    (u v : Fin d × N → ℝ) :
    u ⬝ᵥ (stiffnessMat BComp w C *ᵥ v) =
      ∑ q : Q, w q *
        ((fun ij ↦ (gradMat BComp *ᵥ u) (ij, q)) ⬝ᵥ
          (C q *ᵥ (fun ij ↦ (gradMat BComp *ᵥ v) (ij, q)))) := by
  rw [stiffnessMat_def, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    ← Matrix.mulVec_mulVec]
  let bu := gradMat BComp *ᵥ u; let bv := gradMat BComp *ᵥ v
  change bu ⬝ᵥ (quadWeightMat d w *ᵥ (tangentBlockMat C *ᵥ bv)) = _
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  have hw : (quadWeightMat d w *ᵥ (tangentBlockMat C *ᵥ bv)) (ij, q) =
      w q * (tangentBlockMat C *ᵥ bv) (ij, q) := by
    rw [quadWeightMat_def, Matrix.mulVec_diagonal]
  have hcb : (tangentBlockMat C *ᵥ bv) (ij, q) = (C q *ᵥ (fun kl ↦ bv (kl, q))) ij := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm, Matrix.mulVec,
      dotProduct, Finset.sum_eq_single q]
    · simp [tangentBlockMat_apply]
    · intro q' _ hq'; simp [tangentBlockMat_apply, Ne.symm hq']
    · intro hq; exact absurd (Finset.mem_univ q) hq
  rw [hw, hcb]; ring

/-- If all quadrature weights `w q ≥ 0` and local tangents `C q` are PSD, then `K` is PSD. -/
theorem posSemidef_stiffnessMat {d : ℕ} {Q N : Type*} [Fintype Q] [Finite N] [DecidableEq Q]
    (BComp : Fin d → Q → N → ℝ) {w : Q → ℝ} (hw : ∀ q, 0 ≤ w q)
    {C : Q → Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ}
    (hC : ∀ q, (C q).PosSemidef) : (stiffnessMat BComp w C).PosSemidef := by
  let _ := Fintype.ofFinite N
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact isSymm_stiffnessMat BComp w fun q ↦ Matrix.isHermitian_iff_isSymm.1 (hC q).isHermitian
  · simp only [star_trivial, dotProduct_stiffnessMat_mulVec]
    refine Finset.sum_nonneg fun q _ ↦ mul_nonneg (hw q) ?_
    simpa only [star_trivial] using (hC q).dotProduct_mulVec_nonneg _

/-- Equivalence between discrete weak form (`eq:disc_wf`) and nonlinear algebraic equilibrium
(`eq:non_lin_system`). -/
theorem discWeakForm_iff_equilibrium {d : ℕ} {Q N : Type*} [Fintype Q] [Fintype N] [DecidableEq Q]
    (BComp : Fin d → Q → N → ℝ) (w : Q → ℝ) (r : TauCeti.upperTriangle d × Q → ℝ) :
    (∀ v : Fin d × N → ℝ, v ⬝ᵥ ((gradMat BComp)ᵀ *ᵥ (quadWeightMat d w *ᵥ r)) = 0) ↔
      (gradMat BComp)ᵀ *ᵥ (quadWeightMat d w *ᵥ r) = 0 := by
  classical
  constructor
  · intro hv; ext j
    simpa only [single_dotProduct, one_mul, Pi.zero_apply] using hv (Pi.single j 1)
  · intro hr v; rw [hr, dotProduct_zero]

/-- Discrete tangent matrix `K^{(i)}` in Newton's method (`eq:lin_system`). -/
noncomputable def newtonTangentK {d : ℕ} {Q N : Type*} [Fintype Q] [DecidableEq Q]
    (BComp : Fin d → Q → N → ℝ) (w : Q → ℝ)
    (C : Q → Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ) :
    Matrix (Fin d × N) (Fin d × N) ℝ := stiffnessMat BComp w C

theorem newtonTangentK_def {d : ℕ} {Q N : Type*} [Fintype Q] [DecidableEq Q]
    (BComp : Fin d → Q → N → ℝ) (w : Q → ℝ)
    (C : Q → Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ) :
    newtonTangentK BComp w C = stiffnessMat BComp w C := by rfl

/-- Discrete Newton right-hand side `f^{(i)} = -Bᵀ W σ(E + B u^{(i)})` (`eq:lin_system`). -/
noncomputable def newtonRhs {d : ℕ} {Q N : Type*} [Fintype Q] [Fintype N] [DecidableEq Q]
    (BComp : Fin d → Q → N → ℝ) (w : Q → ℝ)
    (σ : (TauCeti.upperTriangle d × Q → ℝ) → (TauCeti.upperTriangle d × Q → ℝ))
    (E : TauCeti.upperTriangle d × Q → ℝ) (u : Fin d × N → ℝ) : Fin d × N → ℝ :=
  -((gradMat BComp)ᵀ *ᵥ (quadWeightMat d w *ᵥ σ (E + gradMat BComp *ᵥ u)))

theorem newtonRhs_def {d : ℕ} {Q N : Type*} [Fintype Q] [Fintype N] [DecidableEq Q]
    (BComp : Fin d → Q → N → ℝ) (w : Q → ℝ)
    (σ : (TauCeti.upperTriangle d × Q → ℝ) → (TauCeti.upperTriangle d × Q → ℝ))
    (E : TauCeti.upperTriangle d × Q → ℝ) (u : Fin d × N → ℝ) :
    newtonRhs BComp w σ E u =
      -((gradMat BComp)ᵀ *ᵥ (quadWeightMat d w *ᵥ σ (E + gradMat BComp *ᵥ u))) := by rfl

/-- Newton displacement update `u^{(i+1)} = u^{(i)} + δu^{(i+1)}`. -/
def newtonStep {d : ℕ} {N : Type*} (u δu : Fin d × N → ℝ) : Fin d × N → ℝ := u + δu

theorem newtonStep_def {d : ℕ} {N : Type*} (u δu : Fin d × N → ℝ) :
    newtonStep u δu = u + δu := by rfl

@[simp, grind =]
theorem newtonStep_apply {d : ℕ} {N : Type*} (u δu : Fin d × N → ℝ) (p : Fin d × N) :
    newtonStep u δu p = u p + δu p := by rfl

/-- Stiffness matrix `K(ρ) = Bᵀ W C(ρ) B` for linear elasticity (`eq:lin_system_exp`). -/
noncomputable def linearElasticStiffness {d : ℕ} {Q N : Type*} [Fintype Q] [DecidableEq Q]
    (BComp : Fin d → Q → N → ℝ) (w : Q → ℝ)
    (C : Q → Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ) :
    Matrix (Fin d × N) (Fin d × N) ℝ := stiffnessMat BComp w C

theorem linearElasticStiffness_def {d : ℕ} {Q N : Type*} [Fintype Q] [DecidableEq Q]
    (BComp : Fin d → Q → N → ℝ) (w : Q → ℝ)
    (C : Q → Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ) :
    linearElasticStiffness BComp w C = stiffnessMat BComp w C := by rfl

/-- Linear elastic load vector `f(ρ) = -Bᵀ W C(ρ) E` (`eq:lin_system_exp`). -/
noncomputable def linearElasticRhs {d : ℕ} {Q N : Type*} [Fintype Q] [DecidableEq Q]
    (BComp : Fin d → Q → N → ℝ) (w : Q → ℝ)
    (C : Q → Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ)
    (E : TauCeti.upperTriangle d × Q → ℝ) : Fin d × N → ℝ :=
  -((gradMat BComp)ᵀ *ᵥ (quadWeightMat d w *ᵥ (tangentBlockMat C *ᵥ E)))

theorem linearElasticRhs_def {d : ℕ} {Q N : Type*} [Fintype Q] [DecidableEq Q]
    (BComp : Fin d → Q → N → ℝ) (w : Q → ℝ)
    (C : Q → Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ)
    (E : TauCeti.upperTriangle d × Q → ℝ) :
    linearElasticRhs BComp w C E =
      -((gradMat BComp)ᵀ *ᵥ (quadWeightMat d w *ᵥ (tangentBlockMat C *ᵥ E))) := by rfl

/-- One Newton step from `u` on a linear elastic law solves `K(ρ) u^{(i+1)} = f(ρ)`. -/
theorem linearElastic_newtonStep_eq {d : ℕ} {Q N : Type*} [Fintype Q] [Fintype N] [DecidableEq Q]
    (BComp : Fin d → Q → N → ℝ) (w : Q → ℝ)
    (C : Q → Matrix (TauCeti.upperTriangle d) (TauCeti.upperTriangle d) ℝ)
    (E : TauCeti.upperTriangle d × Q → ℝ) (u δu : Fin d × N → ℝ)
    (hδu : newtonTangentK BComp w C *ᵥ δu =
      newtonRhs BComp w (fun ε ↦ tangentBlockMat C *ᵥ ε) E u) :
    linearElasticStiffness BComp w C *ᵥ newtonStep u δu = linearElasticRhs BComp w C E := by
  rw [newtonStep_def, linearElasticStiffness_def, Matrix.mulVec_add, ← newtonTangentK_def, hδu,
    newtonRhs_def, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, neg_add,
    newtonTangentK_def, stiffnessMat_def, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← linearElasticRhs_def]
  abel

end DiscreteFEM

/-! ### 4. Section 4 Material & Density Models and Joint Non-Vacuity Witness -/

section MaterialModels

/-- Fourth-order isotropic Lamé stiffness tensor
`C_{ijkl} = λ δ_{ij} δ_{kl} + μ (δ_{ik} δ_{jl} + δ_{il} δ_{jk})`. -/
def lameTensor (d : ℕ) (lam mu : ℝ) : Elasticity.FourthOrderTensor (Fin d) :=
  fun i j k l ↦
    lam * ((1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) k l) +
      mu * ((1 : Matrix (Fin d) (Fin d) ℝ) i k * (1 : Matrix (Fin d) (Fin d) ℝ) j l +
        (1 : Matrix (Fin d) (Fin d) ℝ) i l * (1 : Matrix (Fin d) (Fin d) ℝ) j k)

theorem lameTensor_def (d : ℕ) (lam mu : ℝ) :
    lameTensor d lam mu = fun i j k l ↦
      lam * ((1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) k l) +
        mu * ((1 : Matrix (Fin d) (Fin d) ℝ) i k * (1 : Matrix (Fin d) (Fin d) ℝ) j l +
          (1 : Matrix (Fin d) (Fin d) ℝ) i l * (1 : Matrix (Fin d) (Fin d) ℝ) j k) := by rfl

@[simp, grind =]
theorem lameTensor_apply (d : ℕ) (lam mu : ℝ) (i j k l : Fin d) :
    lameTensor d lam mu i j k l =
      lam * ((1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) k l) +
        mu * ((1 : Matrix (Fin d) (Fin d) ℝ) i k * (1 : Matrix (Fin d) (Fin d) ℝ) j l +
          (1 : Matrix (Fin d) (Fin d) ℝ) i l * (1 : Matrix (Fin d) (Fin d) ℝ) j k) := by rfl

theorem hasMinorSymm_lameTensor (d : ℕ) (lam mu : ℝ) :
    Elasticity.HasMinorSymm (lameTensor d lam mu) := by
  rw [Elasticity.hasMinorSymm_iff]; intro i j k l
  simp only [lameTensor_apply, Matrix.one_apply, eq_comm]; constructor <;> ring

theorem hasMajorSymm_lameTensor (d : ℕ) (lam mu : ℝ) :
    Elasticity.HasMajorSymm (lameTensor d lam mu) := by
  rw [Elasticity.hasMajorSymm_iff]; intro i j k l
  simp only [lameTensor_apply, Matrix.one_apply, eq_comm]; ring

/-- For `d ≥ 1`, `lameTensor d lam mu = Elasticity.isotropicElasticity (lam + 2 * mu / d) mu`. -/
theorem lameTensor_eq_isotropicElasticity {d : ℕ} (hd : 1 ≤ d) (lam mu : ℝ) :
    lameTensor d lam mu = Elasticity.isotropicElasticity (lam + 2 * mu / (d : ℝ)) mu := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  funext i j k l
  rw [Elasticity.isotropicElasticity_def, Elasticity.isotropicTensor_apply,
    Elasticity.sphericalProjector_apply, Elasticity.deviatoricProjector_apply,
    Elasticity.symmIdentity_apply, Elasticity.sphericalProjector_apply, lameTensor_apply,
    Fintype.card_fin]
  field_simp [hd0]; ring

/-- `tensorToMandelMatrix (lameTensor d lam mu)` is SPD when `1 ≤ d`, `0 < mu`, `0 < K`. -/
theorem posDef_tensorToMandelMatrix_lameTensor {d : ℕ} (hd : 1 ≤ d) {lam mu : ℝ}
    (hmu : 0 < mu) (hbulk : 0 < lam + 2 * mu / (d : ℝ)) :
    (tensorToMandelMatrix (lameTensor d lam mu)).PosDef := by
  have : NeZero d := ⟨by omega⟩
  rw [posDef_tensorToMandelMatrix_iff (hasMajorSymm_lameTensor d lam mu)]
  intro A hA hAne
  rw [lameTensor_eq_isotropicElasticity hd lam mu, Elasticity.isotropicElasticity_def,
    Elasticity.applyMatrix_isotropicTensor_of_isSymm _ _ hA, Fintype.card_fin, inner_add_right,
    frobenius_inner_smul_right_real, frobenius_inner_smul_right_real, frobenius_inner_one_right,
    Elasticity.frobenius_inner_deviatoric_right, real_inner_self_eq_norm_sq]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hdecomp : ‖A‖ ^ 2 = (d : ℝ)⁻¹ * A.trace ^ 2 + ‖Elasticity.deviatoric A‖ ^ 2 := by
    simpa [Fintype.card_fin] using Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric A
  have hnorm_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hAne)
  have hterm : ((d : ℝ) * (lam + 2 * mu / (d : ℝ)) * (d : ℝ)⁻¹ * A.trace) * A.trace +
      (2 * mu) * ‖Elasticity.deviatoric A‖ ^ 2 =
      (lam + 2 * mu / (d : ℝ)) * A.trace ^ 2 + 2 * mu * ‖Elasticity.deviatoric A‖ ^ 2 := by
    field_simp [hd0]
  rw [hterm]
  rcases eq_or_ne A.trace 0 with htr | htr
  · have hdev : 0 < ‖Elasticity.deviatoric A‖ ^ 2 := by
      rw [htr, show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, zero_add] at hdecomp; linarith
    rw [htr]; nlinarith
  · have htr2 : 0 < A.trace ^ 2 := sq_pos_of_ne_zero htr
    have hdev_nn : 0 ≤ ‖Elasticity.deviatoric A‖ ^ 2 := sq_nonneg _
    nlinarith

/-- Reference Lamé stiffness tensor with `λ⁰ = 2 / 3` and `μ⁰ = 1 / 2`. -/
noncomputable def paperRefElasticity (d : ℕ) : Elasticity.FourthOrderTensor (Fin d) :=
  lameTensor d (2 / 3) (1 / 2)

theorem paperRefElasticity_def (d : ℕ) :
    paperRefElasticity d = lameTensor d (2 / 3) (1 / 2) := by rfl

/-- Three-dimensional reference tensor `C⁰` from Section 4 (`λ⁰ = 2 / 3`, `μ⁰ = 1 / 2`). -/
noncomputable def paperRefElasticity3D : Elasticity.FourthOrderTensor (Fin 3) :=
  paperRefElasticity 3

theorem paperRefElasticity3D_def : paperRefElasticity3D = paperRefElasticity 3 := by rfl

theorem paperRefElasticity3D_eq_isotropicElasticity :
    paperRefElasticity3D = Elasticity.isotropicElasticity 1 (1 / 2) := by
  rw [paperRefElasticity3D_def, paperRefElasticity_def,
    lameTensor_eq_isotropicElasticity (by omega)]
  norm_num

theorem posDef_tensorToMandelMatrix_paperRefElasticity {d : ℕ} (hd : 1 ≤ d) :
    (tensorToMandelMatrix (paperRefElasticity d)).PosDef :=
  posDef_tensorToMandelMatrix_lameTensor hd (by norm_num) (by positivity)

/-- Laminate material density `ρ_laminate(x) = χ^tot + ((1 - χ^tot) / (1 - Δx₁)) x₁`. -/
noncomputable def rhoLaminate {d : ℕ} [NeZero d] (chiTot dx1 : ℝ) (x : Fin d → ℝ) : ℝ :=
  chiTot + ((1 - chiTot) / (1 - dx1)) * x 0

theorem rhoLaminate_def {d : ℕ} [NeZero d] (chiTot dx1 : ℝ) (x : Fin d → ℝ) :
    rhoLaminate chiTot dx1 x = chiTot + ((1 - chiTot) / (1 - dx1)) * x 0 := by rfl

/-- Smooth 2D cosine material density with finite total phase contrast `χ^tot`. -/
noncomputable def rhoCos (chiTot : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) + (1 / 4 : ℝ) *
    (Real.cos (2 * Real.pi * (x 0 - x 1)) + Real.cos (2 * Real.pi * (x 1 + x 0))) + 1 / chiTot

theorem rhoCos_def (chiTot : ℝ) (x : Fin 2 → ℝ) :
    rhoCos chiTot x = (1 / 2 : ℝ) + (1 / 4 : ℝ) *
      (Real.cos (2 * Real.pi * (x 0 - x 1)) + Real.cos (2 * Real.pi * (x 1 + x 0))) +
      1 / chiTot := by rfl

/-- Void-limit (`χ^tot = ∞`) smooth 2D cosine density vanishing at `(1 / 2, 0)`. -/
noncomputable def rhoCosVoid (x : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) + (1 / 4 : ℝ) *
    (Real.cos (2 * Real.pi * (x 0 - x 1)) + Real.cos (2 * Real.pi * (x 1 + x 0)))

theorem rhoCosVoid_def (x : Fin 2 → ℝ) :
    rhoCosVoid x = (1 / 2 : ℝ) + (1 / 4 : ℝ) *
      (Real.cos (2 * Real.pi * (x 0 - x 1)) + Real.cos (2 * Real.pi * (x 1 + x 0))) := by rfl

theorem rhoCosVoid_nonneg (x : Fin 2 → ℝ) : 0 ≤ rhoCosVoid x := by
  rw [rhoCosVoid_def]
  linarith [Real.neg_one_le_cos (2 * Real.pi * (x 0 - x 1)),
    Real.neg_one_le_cos (2 * Real.pi * (x 1 + x 0))]

theorem rhoCos_pos {chiTot : ℝ} (hchi : 0 < chiTot) (x : Fin 2 → ℝ) : 0 < rhoCos chiTot x := by
  rw [rhoCos_def]
  have h1 : 0 ≤ rhoCosVoid x := rhoCosVoid_nonneg x
  rw [rhoCosVoid_def] at h1
  linarith [one_div_pos.2 hchi]

theorem rhoCosVoid_void_point : rhoCosVoid ![1 / 2, 0] = 0 := by
  rw [rhoCosVoid_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, zero_add]
  rw [show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]; norm_num

/-- Sharp two-phase thresholded density field (`1` when `ρ_smooth ≥ 0.5`, else `1 / χ^tot`). -/
noncomputable def rhoSharp {X : Type*} (rhoSmooth : X → ℝ) (chiTot : ℝ) (x : X) : ℝ :=
  if (1 / 2 : ℝ) ≤ rhoSmooth x then 1 else 1 / chiTot

theorem rhoSharp_def {X : Type*} (rhoSmooth : X → ℝ) (chiTot : ℝ) (x : X) :
    rhoSharp rhoSmooth chiTot x = if (1 / 2 : ℝ) ≤ rhoSmooth x then 1 else 1 / chiTot := by rfl

@[simp, grind =]
theorem rhoSharp_apply {X : Type*} (rhoSmooth : X → ℝ) (chiTot : ℝ) (x : X) :
    rhoSharp rhoSmooth chiTot x = if (1 / 2 : ℝ) ≤ rhoSmooth x then 1 else 1 / chiTot := by rfl

/-- Stress-misfit topology optimization objective `f^σ(ρ)`: sum over load
cases `γ` of `‖|Y|⁻¹ ∫_Y σ(x, ε̄_γ + ∂u_γ, ρ) dx - σ̄_target,γ‖²`. -/
noncomputable def topOptStressMisfit {d : ℕ} {l : Fin d → ℝ} {Γ : Type*} [Fintype Γ]
    (hl : ∀ α, 0 < l α)
    (σ : (Fin d → ℝ) → MandelVec d → ℝ → MandelVec d)
    (εBar σTarget : Γ → MandelVec d)
    (u : Γ → Fin d → PeriodicBox.PeriodicBoxSobolev l 1)
    (ρ : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ γ : Γ, ‖(cellVol l)⁻¹ • (∫ x in cellDomain l,
    σ x (εBar γ + symGradField hl (u γ) x) (ρ x)) - σTarget γ‖ ^ 2

theorem topOptStressMisfit_def {d : ℕ} {l : Fin d → ℝ} {Γ : Type*} [Fintype Γ]
    (hl : ∀ α, 0 < l α)
    (σ : (Fin d → ℝ) → MandelVec d → ℝ → MandelVec d)
    (εBar σTarget : Γ → MandelVec d)
    (u : Γ → Fin d → PeriodicBox.PeriodicBoxSobolev l 1)
    (ρ : (Fin d → ℝ) → ℝ) :
    topOptStressMisfit hl σ εBar σTarget u ρ =
      ∑ γ : Γ, ‖(cellVol l)⁻¹ • (∫ x in cellDomain l,
        σ x (εBar γ + symGradField hl (u γ) x) (ρ x)) - σTarget γ‖ ^ 2 := by
  rfl

theorem topOptStressMisfit_nonneg {d : ℕ} {l : Fin d → ℝ} {Γ : Type*} [Fintype Γ]
    (hl : ∀ α, 0 < l α)
    (σ : (Fin d → ℝ) → MandelVec d → ℝ → MandelVec d)
    (εBar σTarget : Γ → MandelVec d)
    (u : Γ → Fin d → PeriodicBox.PeriodicBoxSobolev l 1)
    (ρ : (Fin d → ℝ) → ℝ) :
    0 ≤ topOptStressMisfit hl σ εBar σTarget u ρ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Phase-field topology optimization regularization functional `f^pf(ρ, η)`. -/
noncomputable def phaseFieldReg {d : ℕ} (l : Fin d → ℝ) (rho : (Fin d → ℝ) → ℝ)
    (eta : ℝ) : ℝ :=
  eta * (∫ x in cellDomain l, ∑ α : Fin d, (fderiv ℝ rho x (Pi.single α 1)) ^ 2) +
    (1 / eta) * (∫ x in cellDomain l, rho x ^ 2 * (1 - rho x) ^ 2)

theorem phaseFieldReg_def {d : ℕ} (l : Fin d → ℝ) (rho : (Fin d → ℝ) → ℝ) (eta : ℝ) :
    phaseFieldReg l rho eta =
      eta * (∫ x in cellDomain l, ∑ α : Fin d, (fderiv ℝ rho x (Pi.single α 1)) ^ 2) +
        (1 / eta) * (∫ x in cellDomain l, rho x ^ 2 * (1 - rho x) ^ 2) := by rfl

theorem phaseFieldReg_nonneg {d : ℕ} (l : Fin d → ℝ) (rho : (Fin d → ℝ) → ℝ) {eta : ℝ}
    (heta : 0 < eta) : 0 ≤ phaseFieldReg l rho eta := by
  rw [phaseFieldReg_def]
  have h1 : 0 ≤ ∫ x in cellDomain l,
      ∑ α : Fin d, (fderiv ℝ rho x (Pi.single α 1)) ^ 2 :=
    MeasureTheory.integral_nonneg fun x ↦
      Finset.sum_nonneg (s := Finset.univ) fun α _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ x in cellDomain l, rho x ^ 2 * (1 - rho x) ^ 2 :=
    MeasureTheory.integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  exact add_nonneg (mul_nonneg heta.le h1) (mul_nonneg (one_div_pos.2 heta).le h2)

theorem phaseFieldReg_const_one {d : ℕ} (l : Fin d → ℝ) (eta : ℝ) :
    phaseFieldReg l (fun _ ↦ 1) eta = 0 := by simp [phaseFieldReg_def]

/-- Nonlinear power-law elastic constitutive stress in 3D Mandel notation (Section 4.5). -/
noncomputable def powerLawDeviatoricStress (K sigma0 eps0 n : ℝ) (eps : MandelVec 3) :
    MandelVec 3 :=
  (K * ⟪mandelIdentity 3, eps⟫_ℝ) • mandelIdentity 3 +
    if eqStrainMandel eps = 0 then 0
    else (sigma0 * (2 / 3 : ℝ) * (eqStrainMandel eps / eps0) ^ n / eqStrainMandel eps) •
      deviatoricMandel 3 eps

theorem powerLawDeviatoricStress_def (K sigma0 eps0 n : ℝ) (eps : MandelVec 3) :
    powerLawDeviatoricStress K sigma0 eps0 n eps =
      (K * ⟪mandelIdentity 3, eps⟫_ℝ) • mandelIdentity 3 +
        if eqStrainMandel eps = 0 then 0
        else (sigma0 * (2 / 3 : ℝ) * (eqStrainMandel eps / eps0) ^ n / eqStrainMandel eps) •
          deviatoricMandel 3 eps := by rfl

theorem powerLawDeviatoricStress_eq_of_deviatoric_eq_zero (K sigma0 eps0 n : ℝ)
    {eps : MandelVec 3} (hdev : deviatoricMandel 3 eps = 0) :
    powerLawDeviatoricStress K sigma0 eps0 n eps =
      (K * ⟪mandelIdentity 3, eps⟫_ℝ) • mandelIdentity 3 := by
  simp [powerLawDeviatoricStress_def, (eqStrainMandel_eq_zero_iff eps).2 hdev]

theorem inner_deviatoric_powerLawDeviatoricStress (K sigma0 eps0 n : ℝ)
    {eps : MandelVec 3} (hdev : deviatoricMandel 3 eps ≠ 0) :
    ⟪deviatoricMandel 3 eps, powerLawDeviatoricStress K sigma0 eps0 n eps⟫_ℝ =
      sigma0 * eqStrainMandel eps * (eqStrainMandel eps / eps0) ^ n := by
  have heq : eqStrainMandel eps ≠ 0 := mt (eqStrainMandel_eq_zero_iff eps).1 hdev
  have horth : ⟪deviatoricMandel 3 eps, mandelIdentity 3⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_mandelIdentity_deviatoricMandel]
  rw [powerLawDeviatoricStress_def, ite_eq_right_iff.mpr fun h ↦ absurd h heq, inner_add_right,
    inner_smul_right, horth, mul_zero, zero_add, inner_smul_right, real_inner_self_eq_norm_sq]
  have hsq : (2 / 3 : ℝ) * ‖deviatoricMandel 3 eps‖ ^ 2 = eqStrainMandel eps ^ 2 :=
    (eqStrainMandel_sq eps).symm
  calc (sigma0 * (2 / 3 : ℝ) * (eqStrainMandel eps / eps0) ^ n / eqStrainMandel eps) *
        ‖deviatoricMandel 3 eps‖ ^ 2
      = sigma0 * (eqStrainMandel eps / eps0) ^ n / eqStrainMandel eps *
          ((2 / 3 : ℝ) * ‖deviatoricMandel 3 eps‖ ^ 2) := by ring
    _ = sigma0 * eqStrainMandel eps * (eqStrainMandel eps / eps0) ^ n := by
          rw [hsq]; field_simp [heq]

/-- Discrete 3×3 Gaussian smoothing filter kernel `(1 / 16) * [1, 2, 1]ᵀ [1, 2, 1]` (L239). -/
noncomputable def gaussianFilterKernel : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 16 : ℝ) • Matrix.vecMulVec ![1, 2, 1] ![1, 2, 1]

theorem gaussianFilterKernel_def :
    gaussianFilterKernel = (1 / 16 : ℝ) • Matrix.vecMulVec ![1, 2, 1] ![1, 2, 1] := by rfl

theorem sum_gaussianFilterKernel_eq_one :
    ∑ i : Fin 3, ∑ j : Fin 3, gaussianFilterKernel i j = 1 := by
  simp only [gaussianFilterKernel_def, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Fin.sum_univ_three]
  norm_num

theorem gaussianFilterKernel_nonneg (i j : Fin 3) : 0 ≤ gaussianFilterKernel i j := by
  fin_cases i <;> fin_cases j <;> simp [gaussianFilterKernel_def]

/-- Joint non-vacuity witness for the Section 2 & Section 4 FEM elasticity problem: `d = 2`,
`N_Q = 2 ≥ 2` triangles on a `2 × 2` nodal grid `Fin 4` satisfying `∑_I ∂_β φ_I(x_q) = 0`,
positive quadrature weights `w > 0`, SPD reference tensor `paperRefElasticity 2`, yielding a
symmetric PSD stiffness matrix `K ≠ 0` with `constTranslation` strictly in `ker K`. -/
theorem exists_nontrivial_fem_elasticity_witness :
    ∃ (NQ : ℕ) (BComp : Fin 2 → Fin NQ → Fin 4 → ℝ) (w : Fin NQ → ℝ),
      2 ≤ NQ ∧ (∀ q, 0 < w q) ∧ (∀ β q, ∑ I : Fin 4, BComp β q I = 0) ∧
      (tensorToMandelMatrix (paperRefElasticity 2)).PosDef ∧
      let C := fun _ : Fin NQ ↦ tensorToMandelMatrix (paperRefElasticity 2)
      let K := stiffnessMat BComp w C
      K.IsSymm ∧ K.PosSemidef ∧ K ≠ 0 ∧
      (∀ c : Fin 2 → ℝ, K *ᵥ constTranslation c = 0) ∧
      (∃ c : Fin 2 → ℝ, constTranslation (N := Fin 4) c ≠ 0 ∧ K *ᵥ constTranslation c = 0) := by
  let BComp : Fin 2 → Fin 2 → Fin 4 → ℝ
    | 0, 0 => ![-2, 2, 0, 0]
    | 0, 1 => ![0, 0, -2, 2]
    | 1, 0 => ![-2, 0, 2, 0]
    | 1, 1 => ![0, -2, 0, 2]
  let w : Fin 2 → ℝ := fun _ ↦ 1 / 8
  let Cmat := tensorToMandelMatrix (paperRefElasticity 2)
  have hw : ∀ q, 0 < w q := fun _ ↦ by norm_num [w]
  have hB : ∀ β q, ∑ I : Fin 4, BComp β q I = 0 := fun β q ↦ by
    fin_cases β <;> fin_cases q <;> simp [BComp, Fin.sum_univ_four]
  have hCpos : Cmat.PosDef := posDef_tensorToMandelMatrix_paperRefElasticity (by omega)
  let C : Fin 2 → Matrix (TauCeti.upperTriangle 2) (TauCeti.upperTriangle 2) ℝ := fun _ ↦ Cmat
  let K := stiffnessMat BComp w C
  have hKsym : K.IsSymm :=
    isSymm_stiffnessMat BComp w fun _ ↦ Matrix.isHermitian_iff_isSymm.1 hCpos.isHermitian
  have hKpsd : K.PosSemidef :=
    posSemidef_stiffnessMat BComp (fun q ↦ (hw q).le) fun _ ↦ hCpos.posSemidef
  have hKne : K ≠ 0 := by
    intro hK0
    let u : Fin 2 × Fin 4 → ℝ := Pi.single (0, 1) 1
    have hdot0 : u ⬝ᵥ (K *ᵥ u) = 0 := by simp [hK0]
    rw [dotProduct_stiffnessMat_mulVec, Fin.sum_univ_two] at hdot0
    let b0 : TauCeti.upperTriangle 2 → ℝ := fun ij ↦ (gradMat BComp *ᵥ u) (ij, 0)
    have h0ne : b0 ≠ 0 := by
      intro hb
      have h00 := congrFun hb ⟨(0, 0), le_rfl⟩
      simp only [b0, gradMat_mulVec_eq_strainToMandel, strainToMandel_apply, ↓reduceIte,
        Matrix.of_apply, Pi.zero_apply, u, Pi.single_apply, Fin.sum_univ_four, BComp] at h00
      norm_num at h00
    have h0pos : 0 < b0 ⬝ᵥ (Cmat *ᵥ b0) := by
      simpa only [star_trivial] using hCpos.dotProduct_mulVec_pos h0ne
    have h1nn : 0 ≤ (fun ij ↦ (gradMat BComp *ᵥ u) (ij, 1)) ⬝ᵥ
        (Cmat *ᵥ (fun ij ↦ (gradMat BComp *ᵥ u) (ij, 1))) := by
      simpa only [star_trivial] using hCpos.posSemidef.dotProduct_mulVec_nonneg _
    exact (add_pos_of_pos_of_nonneg (mul_pos (hw 0) h0pos) (mul_nonneg (hw 1).le h1nn)).ne' hdot0
  have hker : ∀ c : Fin 2 → ℝ, K *ᵥ constTranslation c = 0 :=
    fun c ↦ stiffnessMat_mulVec_constTranslation_eq_zero hB w C c
  have hc_ne : constTranslation (N := Fin 4) ![1, 0] ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 (0, 0); simp at hval
  exact ⟨2, BComp, w, le_rfl, hw, hB, hCpos, hKsym, hKpsd, hKne, hker, ⟨![1, 0], hc_ne, hker _⟩⟩

end MaterialModels

end Papers.arxiv_2508_02613
