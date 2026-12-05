module

/- Source paper attribution (adapted work):
   Adapted from: Mustafa Topkara and A. Muhammed Uludağ,
   "Equivariant Modular Functions and Quantizations of Continued Fractions",
   arXiv:2509.06036 (v1), https://arxiv.org/abs/2509.06036.
   Copyright (c) 2025 Mustafa Topkara and A. Muhammed Uludağ, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the preprint; no endorsement by the original
   authors is implied.
-/

public import Papers.arxiv_2509_06036.CyclotomicGolden
public import Papers.arxiv_2509_06036.EquivariantPair
public import Papers.arxiv_2509_06036.ModularPresentation

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CenterFinTwo

/-!
# Dyer's Automorphism, Non-Existence Obstruction, and the Real/Complex Jimm Maps

Formalization of the `{U, T}` presentation repair for `PGL(2, ℤ)`, the scalar-extended embedding
into `PGL(2, F)`, the `α`-equivariance obstruction on `PGL(2, ℤ)`, and the classification of
`α`-equivariant maps for `PSL(2, ℤ)` and its index-two subgroup `Γ = ⟨L, S L S⟩` over `ℝ` and `ℂ`.

## Main declarations

* `ModularGroup.pgl2zLiftUT`, `ModularGroup.existsUnique_monoidHom_pgl2z_of_U_T`,
  `ModularGroup.eq_dyerAut_of_map_pglU_pglT`: repaired `{U, T}` universal property of `PGL(2, ℤ)`
  and uniqueness of `dyerAut` from its action on `pglU` and `pglT`.
* `ModularGroup.pgl2zToPGL2`, `ModularGroup.pgl2zToPGL2_injective`: scalar-extended modular
  embedding `PGL(2, ℤ) →* PGL(2, F)`.
* `ModularGroup.dyerPGLRep`, `ModularGroup.isEquivariantPair_dyerPGLRep_iff_U_K_V`,
  `ModularGroup.isEquivariantPair_dyerPGLRep_iff_U_T`,
  `ModularGroup.not_exists_isEquivariantPair_dyerPGLRep`: `α`-equivariance on `PGL(2, ℤ)` and the
  fixed-point obstruction over characteristic-zero fields.
* `ModularGroup.dyerPSLRep`, `ModularGroup.dyerGammaRep`,
  `ModularGroup.isEquivariantPair_dyerPSLRep_iff_L_S`,
  `ModularGroup.isEquivariantPair_dyerGammaRep_iff`: `α`-equivariance on `PSL(2, ℤ)` and `Γ`.
* `ModularGroup.pslStabOneGen_eq_mk`, `ModularGroup.pslStabOneGen_sq_eq_mk`,
  `ModularGroup.pslStabOneGen_ne_mk_sq`, `ModularGroup.dyerPSLRep_pslStabOneGen`,
  `ModularGroup.dyerPSLRep_pslStabOneGen_sq`: stabilizer matrix computations at basepoint `1`.
* `ModularGroup.jimmSharpReal`, `ModularGroup.jimmFlatReal`, `ModularGroup.jimmSharpComplex`,
  `ModularGroup.jimmFlatComplex`, `ModularGroup.isEquivariantPair_dyerPSLRep_real_iff`,
  `ModularGroup.isEquivariantPair_dyerGammaRep_real_iff`,
  `ModularGroup.isEquivariantPair_dyerPSLRep_complex_iff`,
  `ModularGroup.isEquivariantPair_dyerGammaRep_complex_iff`: the two `α`-equivariant maps
  `J_♯` and `J_♭`, their golden-ratio orbit membership, and irrationality on `OnePoint ℚ`.

## Source correspondence

* `arXiv:2509.06036v1`, Section 2 (line 180) and Section 5.1 (line 1331):
  `ModularGroup.pgl2zLiftUT`, `ModularGroup.existsUnique_monoidHom_pgl2z_of_U_T`,
  `ModularGroup.eq_dyerAut_of_map_pglU_pglT`.
* `arXiv:2509.06036v1`, Section 5.1, Eq. (9) (`\label{eq:jimmfe}`, lines 1333–1348):
  `ModularGroup.isEquivariantPair_dyerPGLRep_iff_U_K_V`,
  `ModularGroup.isEquivariantPair_dyerPGLRep_iff_U_T`,
  `ModularGroup.not_exists_isEquivariantPair_dyerPGLRep`.
* `arXiv:2509.06036v1`, Section 5.1, Eq. (10) (`\label{eq:jimmpsl}`, lines 1349–1357) and Eq. (11)
  (`\label{eq:jimmsgfe}`, lines 1377–1381):
  `ModularGroup.isEquivariantPair_dyerPSLRep_iff_L_S`,
  `ModularGroup.isEquivariantPair_dyerGammaRep_iff`.
* `arXiv:2509.06036v1`, Section 5.1, Theorem 5.2 (`\label{thm:jimmconsistent}`, lines 1383–1422,
  and remarks on lines 1425, 1433): `ModularGroup.jimmSharpReal`, `ModularGroup.jimmFlatReal`,
  `ModularGroup.jimmSharpComplex`, `ModularGroup.jimmFlatComplex`,
  `ModularGroup.isEquivariantPair_dyerPSLRep_real_iff`,
  `ModularGroup.isEquivariantPair_dyerGammaRep_real_iff`,
  `ModularGroup.isEquivariantPair_dyerPSLRep_complex_iff`,
  `ModularGroup.isEquivariantPair_dyerGammaRep_complex_iff`,
  `ModularGroup.jimmSharpReal_mem_orbit_goldenPhi`, `ModularGroup.jimmFlatReal_mem_orbit_goldenPhi`,
  `ModularGroup.jimmSharpReal_irrational`, `ModularGroup.jimmFlatReal_irrational`.
-/

public section

open OnePoint MulAction
open Matrix.ProjectiveSpecialLinearGroup (toPGL toPGL_mk toPGL_injective)
open scoped MatrixGroups

namespace Papers.arxiv_2509_06036

open Papers.arxiv_2509_06036.MulAction
open scoped Papers.arxiv_2509_06036.OnePoint Papers.arxiv_2509_06036.ModularGroup

namespace ModularGroup

/-! ### Repaired `{U, T}` presentation of `PGL(2, ℤ)` and uniqueness of `dyerAut` -/

section LiftUT

variable {G : Type*} [Group G] (u t : G) (hu : u ^ 2 = 1)
  (hutu : (u * t * u * t⁻¹) ^ 3 = 1)
  (hutut : (u * t * u * t⁻¹ * u * t) ^ 2 = 1)
  (htut : (t * u * t⁻¹ * u * t) ^ 2 = 1)

/-- Universal lift `PGL(2, ℤ) →* G` sending `pglU ↦ u` and `pglT ↦ t` under the four
presentation relations on `{U, T}`. -/
noncomputable def pgl2zLiftUT : PGL(2, ℤ) →* G :=
  pgl2zLiftUVK u (u * t * u * t⁻¹ * u * t) (u * t * u * t⁻¹ * u)
    hu hutut
    (by
      have hu2 : u * u = 1 := by rwa [← sq]
      rw [sq]
      calc
        (u * t * u * t⁻¹ * u) * (u * t * u * t⁻¹ * u)
            = u * t * u * t⁻¹ * (u * u) * t * u * t⁻¹ * u := by simp only [mul_assoc]
        _ = u * t * u * (t⁻¹ * t) * u * t⁻¹ * u := by
              rw [hu2, mul_one]; simp only [mul_assoc]
        _ = u * t * (u * u) * t⁻¹ * u := by
              rw [inv_mul_cancel, mul_one]; simp only [mul_assoc]
        _ = u * (t * t⁻¹) * u := by
              rw [hu2, mul_one]; simp only [mul_assoc]
        _ = u * u := by rw [mul_inv_cancel, mul_one]
        _ = 1 := hu2)
    (by
      have hu2 : u * u = 1 := by rwa [← sq]
      rwa [show u * (u * t * u * t⁻¹ * u * t) = t * u * t⁻¹ * u * t by
        simp only [← mul_assoc, hu2, one_mul]])
    (by
      have hu2 : u * u = 1 := by rwa [← sq]
      rwa [show u * t * u * t⁻¹ * u * u = u * t * u * t⁻¹ by
        simp only [mul_assoc, hu2, mul_one]])

/-- Explicit definition of `ModularGroup.pgl2zLiftUT`. -/
theorem pgl2zLiftUT_def :
    pgl2zLiftUT u t hu hutu hutut htut =
      pgl2zLiftUVK u (u * t * u * t⁻¹ * u * t) (u * t * u * t⁻¹ * u)
        hu hutut
        (by
          have hu2 : u * u = 1 := by rwa [← sq]
          rw [sq]
          calc
            (u * t * u * t⁻¹ * u) * (u * t * u * t⁻¹ * u)
                = u * t * u * t⁻¹ * (u * u) * t * u * t⁻¹ * u := by simp only [mul_assoc]
            _ = u * t * u * (t⁻¹ * t) * u * t⁻¹ * u := by
                  rw [hu2, mul_one]; simp only [mul_assoc]
            _ = u * t * (u * u) * t⁻¹ * u := by
                  rw [inv_mul_cancel, mul_one]; simp only [mul_assoc]
            _ = u * (t * t⁻¹) * u := by
                  rw [hu2, mul_one]; simp only [mul_assoc]
            _ = u * u := by rw [mul_inv_cancel, mul_one]
            _ = 1 := hu2)
        (by
          have hu2 : u * u = 1 := by rwa [← sq]
          rwa [show u * (u * t * u * t⁻¹ * u * t) = t * u * t⁻¹ * u * t by
            simp only [← mul_assoc, hu2, one_mul]])
        (by
          have hu2 : u * u = 1 := by rwa [← sq]
          rwa [show u * t * u * t⁻¹ * u * u = u * t * u * t⁻¹ by
            simp only [mul_assoc, hu2, mul_one]]) := by rfl

@[simp, grind =]
theorem pgl2zLiftUT_pglU : pgl2zLiftUT u t hu hutu hutut htut pglU = u := by
  rw [pgl2zLiftUT_def, pgl2zLiftUVK_pglU]

@[simp, grind =]
theorem pgl2zLiftUT_pglV :
    pgl2zLiftUT u t hu hutu hutut htut pglV = u * t * u * t⁻¹ * u * t := by
  rw [pgl2zLiftUT_def, pgl2zLiftUVK_pglV]

@[simp, grind =]
theorem pgl2zLiftUT_pglK :
    pgl2zLiftUT u t hu hutu hutut htut pglK = u * t * u * t⁻¹ * u := by
  rw [pgl2zLiftUT_def, pgl2zLiftUVK_pglK]

@[simp, grind =]
theorem pgl2zLiftUT_pglL :
    pgl2zLiftUT u t hu hutu hutut htut pglL = u * t * u * t⁻¹ := by
  have hu2 : u * u = 1 := by rwa [← sq]
  rw [pgl2zLiftUT_def, pgl2zLiftUVK_pglL]; simp only [mul_assoc, hu2, mul_one]

@[simp, grind =]
theorem pgl2zLiftUT_pglS :
    pgl2zLiftUT u t hu hutu hutut htut pglS = t * u * t⁻¹ * u * t := by
  have hu2 : u * u = 1 := by rwa [← sq]
  rw [pgl2zLiftUT_def, pgl2zLiftUVK_pglS]; simp only [← mul_assoc, hu2, one_mul]

@[simp, grind =]
theorem pgl2zLiftUT_pglT : pgl2zLiftUT u t hu hutu hutut htut pglT = t := by
  have hu2 : u * u = 1 := by rwa [← sq]
  rw [pgl2zLiftUT_def, pgl2zLiftUVK_pglT]
  calc
    (u * t * u * t⁻¹ * u) * (u * t * u * t⁻¹ * u * t)
        = u * t * u * t⁻¹ * (u * u) * t * u * t⁻¹ * u * t := by simp only [mul_assoc]
    _ = u * t * u * (t⁻¹ * t) * u * t⁻¹ * u * t := by
          rw [hu2, mul_one]; simp only [mul_assoc]
    _ = u * t * (u * u) * t⁻¹ * u * t := by
          rw [inv_mul_cancel, mul_one]; simp only [mul_assoc]
    _ = u * (t * t⁻¹) * u * t := by
          rw [hu2, mul_one]; simp only [mul_assoc]
    _ = (u * u) * t := by rw [mul_inv_cancel, mul_one]
    _ = t := by rw [hu2, one_mul]

end LiftUT

private lemma existsUnique_monoidHom_pgl2z_of_U_T_aux {G : Type*} [Group G] (u t : G)
    (hu : u ^ 2 = 1) (hutu : (u * t * u * t⁻¹) ^ 3 = 1)
    (hutut : (u * t * u * t⁻¹ * u * t) ^ 2 = 1)
    (htut : (t * u * t⁻¹ * u * t) ^ 2 = 1) :
    ∃! φ : PGL(2, ℤ) →* G, φ pglU = u ∧ φ pglT = t := by
  refine ⟨pgl2zLiftUT u t hu hutu hutut htut,
    ⟨pgl2zLiftUT_pglU u t hu hutu hutut htut, pgl2zLiftUT_pglT u t hu hutu hutut htut⟩,
    fun φ ⟨hφU, hφT⟩ ↦ ?_⟩
  refine MonoidHom.eq_of_eqOn_dense closure_pglU_pglT ?_
  rintro _ (rfl | rfl)
  · rw [hφU, pgl2zLiftUT_pglU]
  · rw [hφT, pgl2zLiftUT_pglT]

/-- Universal property of `PGL(2, ℤ)` on `{pglU, pglT}`: existence and uniqueness of a group
homomorphism sending `pglU ↦ u` and `pglT ↦ t` are characterized by four defining relations. -/
theorem existsUnique_monoidHom_pgl2z_of_U_T {G : Type*} [Group G] (u t : G) :
    ((∃ φ : PGL(2, ℤ) →* G, φ pglU = u ∧ φ pglT = t) ↔
      u ^ 2 = 1 ∧ (u * t * u * t⁻¹) ^ 3 = 1 ∧
      (u * t * u * t⁻¹ * u * t) ^ 2 = 1 ∧ (t * u * t⁻¹ * u * t) ^ 2 = 1) ∧
    (u ^ 2 = 1 → (u * t * u * t⁻¹) ^ 3 = 1 →
      (u * t * u * t⁻¹ * u * t) ^ 2 = 1 → (t * u * t⁻¹ * u * t) ^ 2 = 1 →
      ∃! φ : PGL(2, ℤ) →* G, φ pglU = u ∧ φ pglT = t) := by
  refine ⟨⟨?_, fun ⟨hu, hutu, hutut, htut⟩ ↦
    ⟨pgl2zLiftUT u t hu hutu hutut htut,
      pgl2zLiftUT_pglU u t hu hutu hutut htut,
      pgl2zLiftUT_pglT u t hu hutu hutut htut⟩⟩,
    fun hu hutu hutut htut ↦ existsUnique_monoidHom_pgl2z_of_U_T_aux u t hu hutu hutut htut⟩
  rintro ⟨φ, rfl, rfl⟩
  have hL : φ pglL = φ pglU * φ pglT * φ pglU * (φ pglT)⁻¹ := by
    rw [← pglU_mul_pglT_mul_pglU_mul_pglT_inv]; simp
  have hV : φ pglV = φ pglU * φ pglT * φ pglU * (φ pglT)⁻¹ * φ pglU * φ pglT := by
    have hV' : pglV = pglL * pglU * pglT := by
      rw [pglL_eq_pglK_mul_pglU, mul_assoc pglK pglU pglU, pglU_mul_self, mul_one,
        pglT_eq_pglK_mul_pglV, ← mul_assoc, pglK_mul_self, one_mul]
    rw [← hL, hV']
    simp [mul_assoc]
  have hS : φ pglS = φ pglT * φ pglU * (φ pglT)⁻¹ * φ pglU * φ pglT := by
    have hS' : φ pglS = φ pglU * φ pglV := by rw [pglS_eq_pglU_mul_pglV, map_mul]
    rw [hS', hV]
    simp only [← mul_assoc, ← map_mul, pglU_mul_self, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← map_pow, pglU_sq, map_one]
  · rw [← hL, ← map_pow, pglL_pow_three, map_one]
  · rw [← hV, ← map_pow, pglV_sq, map_one]
  · rw [← hS, ← map_pow, pglS_sq, map_one]

/-- Any endomorphism of `PGL(2, ℤ)` fixing `pglU` and mapping `pglT ↦ pglT * pglU` equals
`dyerAut.toMonoidHom`. -/
theorem eq_dyerAut_of_map_pglU_pglT (φ : PGL(2, ℤ) →* PGL(2, ℤ))
    (hU : φ pglU = pglU) (hT : φ pglT = pglT * pglU) :
    φ = dyerAut.toMonoidHom := by
  refine MonoidHom.eq_of_eqOn_dense closure_pglU_pglT ?_
  rintro _ (rfl | rfl)
  · simp [hU]
  · simp [hT]

/-! ### Scalar-extended modular embedding `PGL(2, ℤ) →* PGL(2, F)` -/

/-- Canonical group homomorphism `PGL(2, ℤ) →* PGL(2, F)` induced by `Int.castRingHom F`. -/
def pgl2zToPGL2 (F : Type*) [Field F] : PGL(2, ℤ) →* PGL(2, F) :=
  Matrix.ProjGenLinGroup.map (n := Fin 2) (Int.castRingHom F)

/-- Explicit definition of `ModularGroup.pgl2zToPGL2`. -/
theorem pgl2zToPGL2_def (F : Type*) [Field F] :
    pgl2zToPGL2 F = Matrix.ProjGenLinGroup.map (n := Fin 2) (Int.castRingHom F) := by rfl

/-- At `F = ℚ`, `pgl2zToPGL2 ℚ` coincides with `pgl2zToPGL2Q`. -/
theorem pgl2zToPGL2_rat : pgl2zToPGL2 ℚ = pgl2zToPGL2Q := by
  rw [pgl2zToPGL2_def, pgl2zToPGL2Q_def]

/-- Scalar extension of `pgl2zToPGL2` along a field homomorphism `f : E →+* F`. -/
@[simp]
theorem map_pgl2zToPGL2 {E F : Type*} [Field E] [Field F] (f : E →+* F) (g : PGL(2, ℤ)) :
    Matrix.ProjGenLinGroup.map (n := Fin 2) f (pgl2zToPGL2 E g) = pgl2zToPGL2 F g := by
  rw [pgl2zToPGL2_def, pgl2zToPGL2_def, ← MonoidHom.comp_apply,
    ← Matrix.ProjGenLinGroup.map_comp]
  have hring : f.comp (Int.castRingHom E) = Int.castRingHom F :=
    RingHom.ext_int (f.comp (Int.castRingHom E)) (Int.castRingHom F)
  rw [hring]

@[simp, grind =]
theorem pgl2zToPGL2_mk (F : Type*) [Field F] (g : GL (Fin 2) ℤ) :
    pgl2zToPGL2 F (Matrix.ProjGenLinGroup.mk g) =
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (Int.castRingHom F) g) := by rfl

@[simp, grind =]
theorem pgl2zToPGL2_pglU (F : Type*) [Field F] :
    pgl2zToPGL2 F pglU =
      Matrix.ProjGenLinGroup.mkFinTwo (0 : F) 1 1 0 (by norm_num) := by
  rw [pglU_def, pgl2zToPGL2_def, Matrix.ProjGenLinGroup.mk_eq_mkFinTwo glU,
    Matrix.ProjGenLinGroup.map_mkFinTwo]
  simp [coe_glU]

@[simp, grind =]
theorem pgl2zToPGL2_pglV (F : Type*) [Field F] :
    pgl2zToPGL2 F pglV =
      Matrix.ProjGenLinGroup.mkFinTwo (-1 : F) 0 0 1 (by norm_num) := by
  rw [pglV_def, pgl2zToPGL2_def, Matrix.ProjGenLinGroup.mk_eq_mkFinTwo glV,
    Matrix.ProjGenLinGroup.map_mkFinTwo]
  simp [coe_glV]

@[simp, grind =]
theorem pgl2zToPGL2_pglK (F : Type*) [Field F] :
    pgl2zToPGL2 F pglK =
      Matrix.ProjGenLinGroup.mkFinTwo (-1 : F) 1 0 1 (by norm_num) := by
  rw [pglK_def, pgl2zToPGL2_def, Matrix.ProjGenLinGroup.mk_eq_mkFinTwo glK,
    Matrix.ProjGenLinGroup.map_mkFinTwo]
  simp [coe_glK]

@[simp, grind =]
theorem pgl2zToPGL2_pglS (F : Type*) [Field F] :
    pgl2zToPGL2 F pglS =
      Matrix.ProjGenLinGroup.mkFinTwo (0 : F) (-1) 1 0 (by norm_num) := by
  rw [pglS_def, pslS_def, toPGL_mk, pgl2zToPGL2_def,
    Matrix.ProjGenLinGroup.mk_eq_mkFinTwo (ModularGroup.S : GL (Fin 2) ℤ),
    Matrix.ProjGenLinGroup.map_mkFinTwo]
  simp [ModularGroup.coe_S]

@[simp, grind =]
theorem pgl2zToPGL2_pglT (F : Type*) [Field F] :
    pgl2zToPGL2 F pglT =
      Matrix.ProjGenLinGroup.mkFinTwo (1 : F) 1 0 1 (by norm_num) := by
  rw [pglT_def, pslT_def, toPGL_mk, pgl2zToPGL2_def,
    Matrix.ProjGenLinGroup.mk_eq_mkFinTwo (ModularGroup.T : GL (Fin 2) ℤ),
    Matrix.ProjGenLinGroup.map_mkFinTwo]
  simp [ModularGroup.coe_T]

@[simp, grind =]
theorem pgl2zToPGL2_pglL (F : Type*) [Field F] :
    pgl2zToPGL2 F pglL =
      Matrix.ProjGenLinGroup.mkFinTwo (1 : F) (-1) 1 0 (by norm_num) := by
  rw [pglL_def, pslL_def, toPGL_mk, pgl2zToPGL2_def,
    Matrix.ProjGenLinGroup.mk_eq_mkFinTwo (slL : GL (Fin 2) ℤ),
    Matrix.ProjGenLinGroup.map_mkFinTwo]
  simp [coe_slL]

private lemma projGenLinGroup_map_injective {E F : Type*} [Field E] [Field F] (f : E →+* F) :
    Function.Injective (Matrix.ProjGenLinGroup.map (n := Fin 2) f) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  induction x using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  rw [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.mem_center_iff_entries] at hx
  rcases hx with ⟨h01, h10, hdiag⟩
  rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.mem_center_iff_entries]
  exact ⟨f.injective (by simpa using h01), f.injective (by simpa using h10),
    f.injective (by simpa using hdiag)⟩

/-- Over any characteristic-zero field `F`, `pgl2zToPGL2 F : PGL(2, ℤ) →* PGL(2, F)` is
injective. -/
theorem pgl2zToPGL2_injective (F : Type*) [Field F] [CharZero F] :
    Function.Injective (pgl2zToPGL2 F) := by
  have hcomp :
      pgl2zToPGL2 F = (Matrix.ProjGenLinGroup.map (n := Fin 2) (Rat.castHom F)).comp
        pgl2zToPGL2Q := by
    ext g
    simpa [pgl2zToPGL2_rat] using (map_pgl2zToPGL2 (Rat.castHom F) g).symm
  rw [hcomp]
  exact (projGenLinGroup_map_injective (Rat.castHom F)).comp pgl2zToPGL2Q_injective

/-! ### Equivariant pairs and generator characterizations -/

private lemma isEquivariantPair_iff_closure {G H X Y : Type*} [Group G] [Monoid H]
    [MulAction G X] [MulAction H Y] {s : Set G} (hs : Subgroup.closure s = ⊤)
    (Ψ : G →* H) (f : X → Y) :
    IsEquivariantPair Ψ f ↔ ∀ g ∈ s, ∀ x : X, f (g • x) = Ψ g • f x := by
  refine ⟨fun h g _ x ↦ h.map_smul g x, fun h ↦ ?_⟩
  rw [isEquivariantPair_iff]
  intro g
  have hg : g ∈ Subgroup.closure s := hs ▸ Subgroup.mem_top g
  refine Subgroup.closure_induction h (fun x ↦ by simp) (fun a b _ _ ha hb x ↦ ?_)
    (fun a _ ha x ↦ ?_) hg
  · rw [mul_smul, map_mul, mul_smul, ha, hb]
  · have ha' := ha (a⁻¹ • x)
    rw [smul_inv_smul] at ha'
    have hinv : Ψ a⁻¹ • Ψ a • f (a⁻¹ • x) = Ψ a⁻¹ • f x := congrArg (Ψ a⁻¹ • ·) ha'.symm
    rwa [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hinv

/-! ### Dyer `α`-equivariance on `PGL(2, ℤ)` and non-existence obstruction -/

/-- The `α`-twisted representation `pgl2zToPGL2 F ∘ dyerAut : PGL(2, ℤ) →* PGL(2, F)`. -/
noncomputable def dyerPGLRep (F : Type*) [Field F] : PGL(2, ℤ) →* PGL(2, F) :=
  (pgl2zToPGL2 F).comp dyerAut.toMonoidHom

/-- Explicit definition of `ModularGroup.dyerPGLRep`. -/
theorem dyerPGLRep_def (F : Type*) [Field F] :
    dyerPGLRep F = (pgl2zToPGL2 F).comp dyerAut.toMonoidHom := by rfl

/-- Evaluation of `ModularGroup.dyerPGLRep`. -/
theorem dyerPGLRep_apply (F : Type*) [Field F] (g : PGL(2, ℤ)) :
    dyerPGLRep F g = pgl2zToPGL2 F (dyerAut g) := by rfl

@[simp, grind =]
theorem dyerPGLRep_pglU (F : Type*) [Field F] :
    dyerPGLRep F pglU = pgl2zToPGL2 F pglU := by
  rw [dyerPGLRep_apply, dyerAut_pglU]

@[simp, grind =]
theorem dyerPGLRep_pglK (F : Type*) [Field F] :
    dyerPGLRep F pglK = pgl2zToPGL2 F pglK := by
  rw [dyerPGLRep_apply, dyerAut_pglK]

@[simp, grind =]
theorem dyerPGLRep_pglV (F : Type*) [Field F] :
    dyerPGLRep F pglV = pgl2zToPGL2 F pglS := by
  rw [dyerPGLRep_apply, dyerAut_pglV]

@[simp, grind =]
theorem dyerPGLRep_pglS (F : Type*) [Field F] :
    dyerPGLRep F pglS = pgl2zToPGL2 F pglV := by
  rw [dyerPGLRep_apply, dyerAut_pglS]

@[simp, grind =]
theorem dyerPGLRep_pglL (F : Type*) [Field F] :
    dyerPGLRep F pglL = pgl2zToPGL2 F pglL := by
  rw [dyerPGLRep_apply, dyerAut_pglL]

@[simp, grind =]
theorem dyerPGLRep_pglT (F : Type*) [Field F] :
    dyerPGLRep F pglT = pgl2zToPGL2 F (pglT * pglU) := by
  rw [dyerPGLRep_apply, dyerAut_pglT]

/-- A map `f : OnePoint ℚ → OnePoint F` is `dyerPGLRep F`-equivariant if and only if it satisfies
the three functional equations on `pglU`, `pglK`, and `pglV`. -/
theorem isEquivariantPair_dyerPGLRep_iff_U_K_V {F : Type*} [Field F] [DecidableEq F]
    (f : OnePoint ℚ → OnePoint F) :
    IsEquivariantPair (dyerPGLRep F) f ↔
      (∀ x, f (pglU • x) = pgl2zToPGL2 F pglU • f x) ∧
      (∀ x, f (pglK • x) = pgl2zToPGL2 F pglK • f x) ∧
      (∀ x, f (pglV • x) = pgl2zToPGL2 F pglS • f x) := by
  rw [isEquivariantPair_iff_closure closure_pglU_pglV_pglK]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    dyerPGLRep_pglU, dyerPGLRep_pglV, dyerPGLRep_pglK]
  tauto

/-- A map `f : OnePoint ℚ → OnePoint F` is `dyerPGLRep F`-equivariant if and only if it satisfies
the two functional equations on `pglU` and `pglT`. -/
theorem isEquivariantPair_dyerPGLRep_iff_U_T {F : Type*} [Field F] [DecidableEq F]
    (f : OnePoint ℚ → OnePoint F) :
    IsEquivariantPair (dyerPGLRep F) f ↔
      (∀ x, f (pglU • x) = pgl2zToPGL2 F pglU • f x) ∧
      (∀ x, f (pglT • x) = pgl2zToPGL2 F (pglT * pglU) • f x) := by
  rw [isEquivariantPair_iff_closure closure_pglU_pglT]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    dyerPGLRep_pglU, dyerPGLRep_pglT]

/-- Fixed-point obstruction for `PGL(2, ℤ)`: over any characteristic-zero field `F`, no map
`OnePoint ℚ → OnePoint F` forms an equivariant pair with `dyerPGLRep F`. -/
theorem not_exists_isEquivariantPair_dyerPGLRep (F : Type*) [Field F] [DecidableEq F]
    [CharZero F] :
    ¬ ∃ f : OnePoint ℚ → OnePoint F, IsEquivariantPair (dyerPGLRep F) f := by
  rintro ⟨f, hf⟩
  obtain ⟨hU, hK, hV⟩ := (isEquivariantPair_dyerPGLRep_iff_U_K_V f).mp hf
  have hf1 : f ((1 : ℚ) : OnePoint ℚ) = ((1 : F) : OnePoint F) ∨
      f ((1 : ℚ) : OnePoint ℚ) = ((-1 : F) : OnePoint F) := by
    have h1 := hU ((1 : ℚ) : OnePoint ℚ)
    rw [pglU_smul_one, pgl2zToPGL2_pglU] at h1
    cases hfx : f ((1 : ℚ) : OnePoint ℚ) with
    | infty =>
      rw [hfx, Matrix.ProjGenLinGroup.mkFinTwo_smul_infty] at h1
      simp only [one_ne_zero, ↓reduceIte, zero_div] at h1
      exact absurd h1.symm (OnePoint.coe_ne_infty _)
    | coe c =>
      rw [hfx, Matrix.ProjGenLinGroup.mkFinTwo_smul_coe] at h1
      by_cases hc : c = 0
      · simp [hc] at h1
      · simp only [one_mul, add_zero, hc, ↓reduceIte, zero_mul, zero_add,
          OnePoint.coe_eq_coe] at h1
        have hsq : c ^ 2 = 1 := by
          calc
            c ^ 2 = c * c := sq c
            _ = c * (1 / c) := by rw [← h1]
            _ = 1 := mul_one_div_cancel hc
        rcases sq_eq_one_iff.mp hsq with rfl | rfl <;> simp
  have hf0 : f ((0 : ℚ) : OnePoint ℚ) = ((0 : F) : OnePoint F) ∨
      f ((0 : ℚ) : OnePoint ℚ) = ((2 : F) : OnePoint F) := by
    have h0 := hK ((0 : ℚ) : OnePoint ℚ)
    rw [pglK_smul_coe, sub_zero, pgl2zToPGL2_pglK] at h0
    cases hfx : f ((0 : ℚ) : OnePoint ℚ) with
    | infty =>
      rw [hfx, Matrix.ProjGenLinGroup.mkFinTwo_smul_infty] at h0
      simp only [↓reduceIte] at h0
      rcases hf1 with hf1 | hf1 <;> rw [hf1] at h0 <;> exact absurd h0 (OnePoint.coe_ne_infty _)
    | coe a =>
      rw [hfx, Matrix.ProjGenLinGroup.mkFinTwo_smul_coe] at h0
      simp only [zero_mul, zero_add, one_ne_zero, ↓reduceIte, neg_mul, one_mul, div_one] at h0
      rcases hf1 with hf1 | hf1
      · rw [hf1, OnePoint.coe_eq_coe] at h0
        left; congr 1; linear_combination h0
      · rw [hf1, OnePoint.coe_eq_coe] at h0
        right; congr 1; linear_combination h0
  have hS0 := hV ((0 : ℚ) : OnePoint ℚ)
  rw [pglV_smul_coe, neg_zero, pgl2zToPGL2_pglS] at hS0
  rcases hf0 with hf0 | hf0
  · rw [hf0, Matrix.ProjGenLinGroup.mkFinTwo_smul_coe] at hS0
    simp only [one_mul, add_zero, ↓reduceIte] at hS0
    exact (OnePoint.coe_ne_infty _) hS0
  · rw [hf0, Matrix.ProjGenLinGroup.mkFinTwo_smul_coe] at hS0
    have h2 : (2 : F) ≠ 0 := by norm_num
    simp only [one_mul, add_zero, h2, ↓reduceIte, zero_mul, zero_add,
      OnePoint.coe_eq_coe] at hS0
    have h5 : (5 : F) = 0 := by
      have hmul := congrArg (· * (2 : F)) hS0
      rw [div_mul_cancel₀ _ h2] at hmul
      linear_combination hmul
    exact (by norm_num : (5 : F) ≠ 0) h5

/-! ### Dyer `α`-equivariance on `PSL(2, ℤ)` and `Γ = dyerSubgroup` -/

/-- The `α`-twisted representation of `PSL(2, ℤ)` in `PGL(2, F)`. -/
noncomputable def dyerPSLRep (F : Type*) [Field F] : PSL(2, ℤ) →* PGL(2, F) :=
  (dyerPGLRep F).comp toPGL

/-- Explicit definition of `ModularGroup.dyerPSLRep`. -/
theorem dyerPSLRep_def (F : Type*) [Field F] :
    dyerPSLRep F = (dyerPGLRep F).comp toPGL := by rfl

/-- Evaluation of `ModularGroup.dyerPSLRep`. -/
theorem dyerPSLRep_apply (F : Type*) [Field F] (g : PSL(2, ℤ)) :
    dyerPSLRep F g = pgl2zToPGL2 F (dyerAut (toPGL g)) := by rfl

/-- The `α`-twisted representation of `dyerSubgroup` in `PGL(2, F)`. -/
noncomputable def dyerGammaRep (F : Type*) [Field F] : dyerSubgroup →* PGL(2, F) :=
  (dyerPSLRep F).comp dyerSubgroup.subtype

/-- Explicit definition of `ModularGroup.dyerGammaRep`. -/
theorem dyerGammaRep_def (F : Type*) [Field F] :
    dyerGammaRep F = (dyerPSLRep F).comp dyerSubgroup.subtype := by rfl

/-- Evaluation of `ModularGroup.dyerGammaRep`. -/
theorem dyerGammaRep_apply (F : Type*) [Field F] (g : dyerSubgroup) :
    dyerGammaRep F g = dyerPSLRep F g := by rfl

/-- Factoring `dyerGammaRep F` through `dyerSubgroupAut` on `dyerSubgroup`. -/
theorem dyerGammaRep_eq_comp_dyerSubgroupAut (F : Type*) [Field F] :
    dyerGammaRep F =
      ((pgl2zToPGL2 F).comp (toPGL.comp dyerSubgroup.subtype)).comp
        dyerSubgroupAut.toMonoidHom := by
  ext g
  simp [dyerGammaRep_apply, dyerPSLRep_apply]

@[simp, grind =]
theorem dyerPSLRep_pslL (F : Type*) [Field F] :
    dyerPSLRep F pslL = pgl2zToPGL2 F pglL := by
  rw [dyerPSLRep_apply, toPGL_pslL, dyerAut_pglL]

@[simp, grind =]
theorem dyerPSLRep_pslS (F : Type*) [Field F] :
    dyerPSLRep F pslS = pgl2zToPGL2 F pglV := by
  rw [dyerPSLRep_apply, toPGL_pslS, dyerAut_pglS]

@[simp, grind =]
theorem dyerPSLRep_pslT (F : Type*) [Field F] :
    dyerPSLRep F pslT = pgl2zToPGL2 F (pglT * pglU) := by
  rw [dyerPSLRep_apply, toPGL_pslT, dyerAut_pglT]

@[simp, grind =]
theorem dyerGammaRep_pslL (F : Type*) [Field F] :
    dyerGammaRep F ⟨pslL, pslL_mem_dyerSubgroup⟩ = pgl2zToPGL2 F pglL := by
  rw [dyerGammaRep_apply, dyerPSLRep_pslL]

@[simp, grind =]
theorem dyerGammaRep_conj_pslS_pslL (F : Type*) [Field F] :
    dyerGammaRep F ⟨pslS * pslL * pslS, conj_pslS_pslL_mem_dyerSubgroup⟩ =
      pgl2zToPGL2 F (toPGL (pslS * pslL ^ 2 * pslS)) := by
  rw [dyerGammaRep_eq_comp_dyerSubgroupAut]
  simp

private lemma closure_pslL_pslS :
    Subgroup.closure ({pslL, pslS} : Set PSL(2, ℤ)) = ⊤ := by
  rw [Set.pair_comm, pslL_eq_pslT_mul_pslS, pslS_def, pslT_def]
  exact TauCeti.ModularGroup.closure_coe_S_coe_T_mul_coe_S

private lemma closure_dyerSubgroup_gens :
    Subgroup.closure
      ({⟨pslL, pslL_mem_dyerSubgroup⟩,
        ⟨pslS * pslL * pslS, conj_pslS_pslL_mem_dyerSubgroup⟩} : Set dyerSubgroup) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨g, hg⟩ _
  let K : Subgroup PSL(2, ℤ) :=
    (Subgroup.closure
      ({⟨pslL, pslL_mem_dyerSubgroup⟩,
        ⟨pslS * pslL * pslS, conj_pslS_pslL_mem_dyerSubgroup⟩} : Set dyerSubgroup)).map
      dyerSubgroup.subtype
  have hle : dyerSubgroup ≤ K := by
    rw [dyerSubgroup_def, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨⟨pslL, pslL_mem_dyerSubgroup⟩, Subgroup.subset_closure (by simp), rfl⟩
    · exact ⟨⟨pslS * pslL * pslS, conj_pslS_pslL_mem_dyerSubgroup⟩,
        Subgroup.subset_closure (by simp), rfl⟩
  obtain ⟨⟨y, hy⟩, hyK, hy_eq⟩ := hle hg
  have heq : (⟨g, hg⟩ : dyerSubgroup) = ⟨y, hy⟩ := Subtype.ext hy_eq.symm
  rwa [heq]

/-- A map `f : OnePoint ℚ → OnePoint F` is `dyerPSLRep F`-equivariant if and only if it satisfies
the two functional equations on `pslL` and `pslS`. -/
theorem isEquivariantPair_dyerPSLRep_iff_L_S {F : Type*} [Field F] [DecidableEq F]
    (f : OnePoint ℚ → OnePoint F) :
    IsEquivariantPair (dyerPSLRep F) f ↔
      (∀ x, f (pslL • x) = pgl2zToPGL2 F pglL • f x) ∧
      (∀ x, f (pslS • x) = pgl2zToPGL2 F pglV • f x) := by
  rw [isEquivariantPair_iff_closure closure_pslL_pslS]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    dyerPSLRep_pslL, dyerPSLRep_pslS]

/-- A map `f : OnePoint ℚ → OnePoint F` is `dyerGammaRep F`-equivariant if and only if it
satisfies the two functional equations on `pslL` and `pslS * pslL * pslS`. -/
theorem isEquivariantPair_dyerGammaRep_iff {F : Type*} [Field F] [DecidableEq F]
    (f : OnePoint ℚ → OnePoint F) :
    IsEquivariantPair (dyerGammaRep F) f ↔
      (∀ x, f (pslL • x) = pgl2zToPGL2 F pglL • f x) ∧
      (∀ x, f ((pslS * pslL * pslS) • x) =
        pgl2zToPGL2 F (toPGL (pslS * pslL ^ 2 * pslS)) • f x) := by
  rw [isEquivariantPair_iff_closure closure_dyerSubgroup_gens]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    dyerGammaRep_pslL, dyerGammaRep_conj_pslS_pslL]
  rfl

/-- Affine Möbius action of `pslS * pslL * pslS` at `∞ : OnePoint ℚ`. -/
@[simp, grind =]
theorem conj_pslS_pslL_smul_infty :
    (pslS * pslL * pslS) • (∞ : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
  rw [mul_smul, mul_smul, pslS_smul_infty, pslL_smul_zero, pslS_smul_infty]

/-- Affine Möbius action of `pslS * pslL * pslS` at `(-1 : ℚ) : OnePoint ℚ`. -/
@[simp, grind =]
theorem conj_pslS_pslL_smul_neg_one :
    (pslS * pslL * pslS) • ((-1 : ℚ) : OnePoint ℚ) = ∞ := by
  rw [mul_smul, mul_smul, pslS_smul_coe (by norm_num), show -(-1 : ℚ)⁻¹ = 1 by norm_num,
    pslL_smul_one, pslS_smul_zero]

/-- Affine Möbius formula `(pslS * pslL * pslS) • x = -1 / (1 + x)` away from the pole `-1`. -/
theorem conj_pslS_pslL_smul_coe {x : ℚ} (hx : x ≠ -1) :
    (pslS * pslL * pslS) • (x : OnePoint ℚ) = ((-1 / (1 + x) : ℚ) : OnePoint ℚ) := by
  rw [mul_smul, mul_smul]
  by_cases hx0 : x = 0
  · subst hx0; rw [pslS_smul_zero, pslL_smul_infty, pslS_smul_coe (by norm_num)]; norm_num
  · have h1x : 1 + x ≠ 0 := fun h ↦ hx (by linarith)
    rw [pslS_smul_coe hx0, pslL_smul_coe (neg_ne_zero.mpr (inv_ne_zero hx0)), inv_neg, inv_inv,
      sub_neg_eq_add, pslS_smul_coe h1x]
    congr 1; field_simp

/-- Matrix representation of `pgl2zToPGL2 F (toPGL (pslS * pslL ^ 2 * pslS))` in `PGL(2, F)`. -/
theorem pgl2zToPGL2_conj_pslS_pslL_sq_eq (F : Type*) [Field F] :
    pgl2zToPGL2 F (toPGL (pslS * pslL ^ 2 * pslS)) =
      Matrix.ProjGenLinGroup.mkFinTwo (-1 : F) (-1) 1 0 (by norm_num) := by
  simp only [sq, ← mul_assoc, map_mul, toPGL_pslS, toPGL_pslL, pgl2zToPGL2_pglS,
    pgl2zToPGL2_pglL]
  rw [Matrix.ProjGenLinGroup.mkFinTwo_mul, Matrix.ProjGenLinGroup.mkFinTwo_mul,
    Matrix.ProjGenLinGroup.mkFinTwo_mul, Matrix.ProjGenLinGroup.mkFinTwo_eq_mkFinTwo_iff]
  refine ⟨-1, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Affine Möbius formula `y ↦ -1 - 1 / y` for `pgl2zToPGL2 F (toPGL (pslS * pslL ^ 2 * pslS))`
away from `y = 0`. -/
theorem pgl2zToPGL2_conj_pslS_pslL_sq_smul_coe {F : Type*} [Field F] [DecidableEq F] {y : F}
    (hy : y ≠ 0) :
    pgl2zToPGL2 F (toPGL (pslS * pslL ^ 2 * pslS)) • (y : OnePoint F) =
      ((-1 - 1 / y : F) : OnePoint F) := by
  rw [pgl2zToPGL2_conj_pslS_pslL_sq_eq, Matrix.ProjGenLinGroup.mkFinTwo_smul_coe]
  simp only [one_mul, add_zero, hy, ↓reduceIte, neg_mul, OnePoint.coe_eq_coe]
  field_simp; ring

/-- Explicit affine Möbius formula for `pgl2zToPGL2 F pglL` away from `0`. -/
theorem pgl2zToPGL2_pglL_smul_coe {F : Type*} [Field F] [DecidableEq F] {y : F} (hy : y ≠ 0) :
    pgl2zToPGL2 F pglL • (y : OnePoint F) = ((1 - 1 / y : F) : OnePoint F) := by
  rw [pgl2zToPGL2_pglL, Matrix.ProjGenLinGroup.mkFinTwo_smul_coe]
  simp only [one_mul, add_zero, hy, ↓reduceIte, OnePoint.coe_eq_coe]
  field_simp; ring

/-- Explicit affine Möbius formula `y ↦ -y` for `pgl2zToPGL2 F pglV`. -/
theorem pgl2zToPGL2_pglV_smul_coe {F : Type*} [Field F] [DecidableEq F] (y : F) :
    pgl2zToPGL2 F pglV • (y : OnePoint F) = ((-y : F) : OnePoint F) := by
  rw [pgl2zToPGL2_pglV, Matrix.ProjGenLinGroup.mkFinTwo_smul_coe]
  simp

/-- Explicit affine Möbius formula `y ↦ 1 / y` for `pgl2zToPGL2 F pglU` away from `0`. -/
theorem pgl2zToPGL2_pglU_smul_coe {F : Type*} [Field F] [DecidableEq F] {y : F} (hy : y ≠ 0) :
    pgl2zToPGL2 F pglU • (y : OnePoint F) = ((1 / y : F) : OnePoint F) := by
  rw [pgl2zToPGL2_pglU, Matrix.ProjGenLinGroup.mkFinTwo_smul_coe]
  simp [hy]

/-- Explicit affine Möbius formula `y ↦ 1 - y` for `pgl2zToPGL2 F pglK`. -/
theorem pgl2zToPGL2_pglK_smul_coe {F : Type*} [Field F] [DecidableEq F] (y : F) :
    pgl2zToPGL2 F pglK • (y : OnePoint F) = ((1 - y : F) : OnePoint F) := by
  rw [pgl2zToPGL2_pglK, Matrix.ProjGenLinGroup.mkFinTwo_smul_coe]
  simp [sub_eq_neg_add]

/-- Explicit affine Möbius formula `y ↦ -1 / y` for `pgl2zToPGL2 F pglS` away from `0`. -/
theorem pgl2zToPGL2_pglS_smul_coe {F : Type*} [Field F] [DecidableEq F] {y : F} (hy : y ≠ 0) :
    pgl2zToPGL2 F pglS • (y : OnePoint F) = ((-1 / y : F) : OnePoint F) := by
  rw [pgl2zToPGL2_pglS, Matrix.ProjGenLinGroup.mkFinTwo_smul_coe]
  simp [hy]

/-- Explicit affine Möbius formula `y ↦ 1 + 1 / y` for `pgl2zToPGL2 F (pglT * pglU)` away from
`0`. -/
theorem pgl2zToPGL2_pglT_mul_pglU_smul_coe {F : Type*} [Field F] [DecidableEq F] {y : F}
    (hy : y ≠ 0) :
    pgl2zToPGL2 F (pglT * pglU) • (y : OnePoint F) = ((1 + 1 / y : F) : OnePoint F) := by
  rw [map_mul, mul_smul, pgl2zToPGL2_pglU_smul_coe hy, pgl2zToPGL2_pglT,
    Matrix.ProjGenLinGroup.mkFinTwo_smul_coe]
  simp [add_comm]

/-! ### Stabilizer matrices at `1` and fixed-point characterizations -/

/-- Matrix representation of `pslStabOneGen` in `PSL(2, ℤ)`. -/
theorem pslStabOneGen_eq_mk :
    pslStabOneGen =
      QuotientGroup.mk (s := Subgroup.center SL(2, ℤ))
        (⟨Matrix.of ![![0, 1], ![-1, 2]], by decide⟩ : SL(2, ℤ)) := by
  rw [pslStabOneGen_def, pslT_def, pslS_def, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    ← Matrix.ProjectiveSpecialLinearGroup.mk_neg]
  exact congrArg QuotientGroup.mk (Subtype.ext (by decide))

/-- Matrix representation of `pslStabOneGen ^ 2` in `PSL(2, ℤ)`. -/
theorem pslStabOneGen_sq_eq_mk :
    pslStabOneGen ^ 2 =
      QuotientGroup.mk (s := Subgroup.center SL(2, ℤ))
        (⟨Matrix.of ![![-1, 2], ![-2, 3]], by decide⟩ : SL(2, ℤ)) := by
  let A : SL(2, ℤ) := ⟨Matrix.of ![![0, 1], ![-1, 2]], by decide⟩
  let B : SL(2, ℤ) := ⟨Matrix.of ![![-1, 2], ![-2, 3]], by decide⟩
  have hA : pslStabOneGen = (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) A := pslStabOneGen_eq_mk
  change pslStabOneGen ^ 2 = (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) B
  rw [hA, ← map_pow]
  exact congrArg (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) (Subtype.ext (by decide))

/-- The stabilizer generator `pslStabOneGen` is distinct from `mk [[-1, 2], [-2, 3]]`
(which instead equals `pslStabOneGen ^ 2`). -/
theorem pslStabOneGen_ne_mk_sq :
    pslStabOneGen ≠
      QuotientGroup.mk (s := Subgroup.center SL(2, ℤ))
        (⟨Matrix.of ![![-1, 2], ![-2, 3]], by decide⟩ : SL(2, ℤ)) := by
  intro h
  apply pslStabOneGen_notMem_dyerSubgroup
  rw [h, ← pslStabOneGen_sq_eq_mk]
  exact pslStabOneGen_sq_mem_dyerSubgroup

private lemma dyerAut_toPGL_pslStabOneGen :
    dyerAut (toPGL pslStabOneGen) =
      Matrix.ProjGenLinGroup.mkFinTwo (-1 : ℤ) 1 (-1) 2 isUnit_neg_one := by
  rw [pslStabOneGen_eq_conj, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv,
    toPGL_pslL, toPGL_pslT, dyerAut_pglL, dyerAut_pglT]
  rw [pglL_def, pslL_def, toPGL_mk, pglT_def, pslT_def, toPGL_mk, pglU_def,
    Matrix.ProjGenLinGroup.mk_eq_mkFinTwo (Matrix.SpecialLinearGroup.toGL slL),
    Matrix.ProjGenLinGroup.mk_eq_mkFinTwo (Matrix.SpecialLinearGroup.toGL ModularGroup.T),
    Matrix.ProjGenLinGroup.mk_eq_mkFinTwo glU]
  simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, coe_slL, ModularGroup.coe_T, coe_glU,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Matrix.ProjGenLinGroup.mkFinTwo_mul, Matrix.ProjGenLinGroup.mkFinTwo_inv,
    Matrix.ProjGenLinGroup.mkFinTwo_mul, Matrix.ProjGenLinGroup.mkFinTwo_mul,
    Matrix.ProjGenLinGroup.mkFinTwo_eq_mkFinTwo_iff]
  refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Matrix representation of `dyerPSLRep F pslStabOneGen` in `PGL(2, F)`. -/
theorem dyerPSLRep_pslStabOneGen (F : Type*) [Field F] :
    dyerPSLRep F pslStabOneGen =
      Matrix.ProjGenLinGroup.mkFinTwo (-1 : F) 1 (-1) 2 (by norm_num) := by
  rw [dyerPSLRep_apply, dyerAut_toPGL_pslStabOneGen, pgl2zToPGL2_def,
    Matrix.ProjGenLinGroup.map_mkFinTwo]
  simp

/-- Matrix representation of `dyerPSLRep F (pslStabOneGen ^ 2)` in `PGL(2, F)`. -/
theorem dyerPSLRep_pslStabOneGen_sq (F : Type*) [Field F] :
    dyerPSLRep F (pslStabOneGen ^ 2) =
      Matrix.ProjGenLinGroup.mkFinTwo (0 : F) 1 (-1) 3 (by norm_num) := by
  rw [map_pow, dyerPSLRep_pslStabOneGen, sq, Matrix.ProjGenLinGroup.mkFinTwo_mul]
  rw [Matrix.ProjGenLinGroup.mkFinTwo_eq_mkFinTwo_iff]
  exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma dyerPSLRep_pslStabOneGen_smul_eq_self_iff {F : Type*} [Field F] [DecidableEq F]
    {y : OnePoint F} :
    dyerPSLRep F pslStabOneGen • y = y ↔ ∃ z : F, y = (z : OnePoint F) ∧ z ^ 2 - 3 * z + 1 = 0 := by
  rw [dyerPSLRep_pslStabOneGen]
  cases y with
  | infty =>
    rw [Matrix.ProjGenLinGroup.mkFinTwo_smul_infty]
    simp only [neg_eq_zero, one_ne_zero, ↓reduceIte, div_self (by norm_num : (-1 : F) ≠ 0)]
    exact ⟨fun h ↦ absurd h (OnePoint.coe_ne_infty _),
      fun ⟨z, hz, _⟩ ↦ absurd hz.symm (OnePoint.coe_ne_infty _)⟩
  | coe z =>
    rw [Matrix.ProjGenLinGroup.mkFinTwo_smul_coe]
    by_cases hden : (-1 : F) * z + 2 = 0
    · simp only [hden, ↓reduceIte]
      refine ⟨fun h ↦ absurd h.symm (OnePoint.coe_ne_infty _), fun ⟨w, hw, hquad⟩ ↦ ?_⟩
      have hzw : z = w := OnePoint.coe_injective hw
      subst hzw
      have hz2 : z = 2 := by linear_combination -hden
      have h10 : (1 : F) = 0 := by linear_combination -hquad + (z + 2 - 3) * hz2
      exact absurd h10 one_ne_zero
    · have hden' : -z + 2 ≠ 0 := by simpa [neg_mul, one_mul] using hden
      simp only [OnePoint.coe_eq_coe, neg_mul, one_mul]
      rw [ite_eq_right hden']
      simp only [OnePoint.coe_eq_coe]
      constructor
      · intro h
        refine ⟨z, rfl, ?_⟩
        rw [div_eq_iff hden'] at h
        linear_combination h
      · rintro ⟨w, hw, hquad⟩
        subst hw
        rw [div_eq_iff hden']
        linear_combination hquad

private lemma dyerPSLRep_pslStabOneGen_sq_smul_eq_self_iff {F : Type*} [Field F] [DecidableEq F]
    {y : OnePoint F} :
    dyerPSLRep F (pslStabOneGen ^ 2) • y = y ↔
      ∃ z : F, y = (z : OnePoint F) ∧ z ^ 2 - 3 * z + 1 = 0 := by
  rw [dyerPSLRep_pslStabOneGen_sq]
  cases y with
  | infty =>
    rw [Matrix.ProjGenLinGroup.mkFinTwo_smul_infty]
    simp only [neg_eq_zero, one_ne_zero, ↓reduceIte, zero_div]
    exact ⟨fun h ↦ absurd h (OnePoint.coe_ne_infty _),
      fun ⟨z, hz, _⟩ ↦ absurd hz.symm (OnePoint.coe_ne_infty _)⟩
  | coe z =>
    rw [Matrix.ProjGenLinGroup.mkFinTwo_smul_coe]
    by_cases hden : (-1 : F) * z + 3 = 0
    · simp only [hden, ↓reduceIte]
      refine ⟨fun h ↦ absurd h.symm (OnePoint.coe_ne_infty _), fun ⟨w, hw, hquad⟩ ↦ ?_⟩
      have hzw : z = w := OnePoint.coe_injective hw
      subst hzw
      have hz3 : z = 3 := by linear_combination -hden
      have h10 : (1 : F) = 0 := by linear_combination hquad - z * hz3
      exact absurd h10 one_ne_zero
    · have hden' : -z + 3 ≠ 0 := by simpa [neg_mul, one_mul] using hden
      simp only [OnePoint.coe_eq_coe, zero_mul, zero_add, neg_mul, one_mul]
      rw [ite_eq_right hden']
      simp only [OnePoint.coe_eq_coe]
      constructor
      · intro h
        refine ⟨z, rfl, ?_⟩
        rw [div_eq_iff hden'] at h
        linear_combination h
      · rintro ⟨w, hw, hquad⟩
        subst hw
        rw [div_eq_iff hden']
        linear_combination hquad

/-- Fixed points of `dyerPSLRep ℝ pslStabOneGen` in `OnePoint ℝ` are `φ²` and `φ̄²`. -/
theorem dyerPSLRep_pslStabOneGen_smul_real_iff (y : OnePoint ℝ) :
    dyerPSLRep ℝ pslStabOneGen • y = y ↔
      y = ((Real.goldenPhi ^ 2 : ℝ) : OnePoint ℝ) ∨
      y = ((Real.goldenPhiConj ^ 2 : ℝ) : OnePoint ℝ) := by
  rw [dyerPSLRep_pslStabOneGen_smul_eq_self_iff]
  constructor
  · rintro ⟨z, rfl, hz⟩
    rcases Real.sq_sub_three_mul_add_one_eq_zero_iff.mp hz with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨Real.goldenPhi ^ 2, rfl, Real.sq_sub_three_mul_add_one_eq_zero_iff.mpr (Or.inl rfl)⟩
    · exact ⟨Real.goldenPhiConj ^ 2, rfl,
        Real.sq_sub_three_mul_add_one_eq_zero_iff.mpr (Or.inr rfl)⟩

/-- Fixed points of `dyerPSLRep ℝ (pslStabOneGen ^ 2)` in `OnePoint ℝ` are `φ²` and `φ̄²`. -/
theorem dyerPSLRep_pslStabOneGen_sq_smul_real_iff (y : OnePoint ℝ) :
    dyerPSLRep ℝ (pslStabOneGen ^ 2) • y = y ↔
      y = ((Real.goldenPhi ^ 2 : ℝ) : OnePoint ℝ) ∨
      y = ((Real.goldenPhiConj ^ 2 : ℝ) : OnePoint ℝ) := by
  rw [dyerPSLRep_pslStabOneGen_sq_smul_eq_self_iff,
    ← dyerPSLRep_pslStabOneGen_smul_eq_self_iff, dyerPSLRep_pslStabOneGen_smul_real_iff]

/-- Fixed points of `dyerPSLRep ℂ pslStabOneGen` in `OnePoint ℂ` are `(φ : ℂ)²` and `(φ̄ : ℂ)²`. -/
theorem dyerPSLRep_pslStabOneGen_smul_complex_iff (y : OnePoint ℂ) :
    dyerPSLRep ℂ pslStabOneGen • y = y ↔
      y = (((Real.goldenPhi : ℂ) ^ 2 : ℂ) : OnePoint ℂ) ∨
      y = (((Real.goldenPhiConj : ℂ) ^ 2 : ℂ) : OnePoint ℂ) := by
  rw [dyerPSLRep_pslStabOneGen_smul_eq_self_iff]
  constructor
  · rintro ⟨z, rfl, hz⟩
    rcases Complex.sq_sub_three_mul_add_one_eq_zero_iff.mp hz with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨(Real.goldenPhi : ℂ) ^ 2, rfl,
        Complex.sq_sub_three_mul_add_one_eq_zero_iff.mpr (Or.inl rfl)⟩
    · exact ⟨(Real.goldenPhiConj : ℂ) ^ 2, rfl,
        Complex.sq_sub_three_mul_add_one_eq_zero_iff.mpr (Or.inr rfl)⟩

/-- Fixed points of `dyerPSLRep ℂ (pslStabOneGen ^ 2)` in `OnePoint ℂ` are `(φ : ℂ)²` and
`(φ̄ : ℂ)²`. -/
theorem dyerPSLRep_pslStabOneGen_sq_smul_complex_iff (y : OnePoint ℂ) :
    dyerPSLRep ℂ (pslStabOneGen ^ 2) • y = y ↔
      y = (((Real.goldenPhi : ℂ) ^ 2 : ℂ) : OnePoint ℂ) ∨
      y = (((Real.goldenPhiConj : ℂ) ^ 2 : ℂ) : OnePoint ℂ) := by
  rw [dyerPSLRep_pslStabOneGen_sq_smul_eq_self_iff,
    ← dyerPSLRep_pslStabOneGen_smul_eq_self_iff, dyerPSLRep_pslStabOneGen_smul_complex_iff]

/-! ### The real and complex Jimm maps `jimmSharp` and `jimmFlat` and classification -/

/-- The `α`-equivariant map `J_♯ : OnePoint ℚ → OnePoint ℝ` sending `1 ↦ φ²`. -/
noncomputable def jimmSharpReal : OnePoint ℚ → OnePoint ℝ :=
  inducedEquivariantMap (dyerPSLRep ℝ) ((1 : ℚ) : OnePoint ℚ)
    ((Real.goldenPhi ^ 2 : ℝ) : OnePoint ℝ)
    ((map_stabilizer_le_iff_smul_eq_of_zpowers (dyerPSLRep ℝ) stabilizer_psl2z_one _).mpr
      ((dyerPSLRep_pslStabOneGen_smul_real_iff _).mpr (Or.inl rfl)))

/-- Defining formula for `ModularGroup.jimmSharpReal`. -/
theorem jimmSharpReal_def :
    jimmSharpReal =
      inducedEquivariantMap (dyerPSLRep ℝ) ((1 : ℚ) : OnePoint ℚ)
        ((Real.goldenPhi ^ 2 : ℝ) : OnePoint ℝ)
        ((map_stabilizer_le_iff_smul_eq_of_zpowers (dyerPSLRep ℝ) stabilizer_psl2z_one _).mpr
          ((dyerPSLRep_pslStabOneGen_smul_real_iff _).mpr (Or.inl rfl))) := by rfl

/-- The `α`-equivariant map `J_♭ : OnePoint ℚ → OnePoint ℝ` sending `1 ↦ φ̄²`. -/
noncomputable def jimmFlatReal : OnePoint ℚ → OnePoint ℝ :=
  inducedEquivariantMap (dyerPSLRep ℝ) ((1 : ℚ) : OnePoint ℚ)
    ((Real.goldenPhiConj ^ 2 : ℝ) : OnePoint ℝ)
    ((map_stabilizer_le_iff_smul_eq_of_zpowers (dyerPSLRep ℝ) stabilizer_psl2z_one _).mpr
      ((dyerPSLRep_pslStabOneGen_smul_real_iff _).mpr (Or.inr rfl)))

/-- Defining formula for `ModularGroup.jimmFlatReal`. -/
theorem jimmFlatReal_def :
    jimmFlatReal =
      inducedEquivariantMap (dyerPSLRep ℝ) ((1 : ℚ) : OnePoint ℚ)
        ((Real.goldenPhiConj ^ 2 : ℝ) : OnePoint ℝ)
        ((map_stabilizer_le_iff_smul_eq_of_zpowers (dyerPSLRep ℝ) stabilizer_psl2z_one _).mpr
          ((dyerPSLRep_pslStabOneGen_smul_real_iff _).mpr (Or.inr rfl))) := by rfl

/-- The `α`-equivariant map `J_♯ : OnePoint ℚ → OnePoint ℂ` sending `1 ↦ (φ : ℂ)²`. -/
noncomputable def jimmSharpComplex : OnePoint ℚ → OnePoint ℂ :=
  inducedEquivariantMap (dyerPSLRep ℂ) ((1 : ℚ) : OnePoint ℚ)
    (((Real.goldenPhi : ℂ) ^ 2 : ℂ) : OnePoint ℂ)
    ((map_stabilizer_le_iff_smul_eq_of_zpowers (dyerPSLRep ℂ) stabilizer_psl2z_one _).mpr
      ((dyerPSLRep_pslStabOneGen_smul_complex_iff _).mpr (Or.inl rfl)))

/-- Defining formula for `ModularGroup.jimmSharpComplex`. -/
theorem jimmSharpComplex_def :
    jimmSharpComplex =
      inducedEquivariantMap (dyerPSLRep ℂ) ((1 : ℚ) : OnePoint ℚ)
        (((Real.goldenPhi : ℂ) ^ 2 : ℂ) : OnePoint ℂ)
        ((map_stabilizer_le_iff_smul_eq_of_zpowers (dyerPSLRep ℂ) stabilizer_psl2z_one _).mpr
          ((dyerPSLRep_pslStabOneGen_smul_complex_iff _).mpr (Or.inl rfl))) := by rfl

/-- The `α`-equivariant map `J_♭ : OnePoint ℚ → OnePoint ℂ` sending `1 ↦ (φ̄ : ℂ)²`. -/
noncomputable def jimmFlatComplex : OnePoint ℚ → OnePoint ℂ :=
  inducedEquivariantMap (dyerPSLRep ℂ) ((1 : ℚ) : OnePoint ℚ)
    (((Real.goldenPhiConj : ℂ) ^ 2 : ℂ) : OnePoint ℂ)
    ((map_stabilizer_le_iff_smul_eq_of_zpowers (dyerPSLRep ℂ) stabilizer_psl2z_one _).mpr
      ((dyerPSLRep_pslStabOneGen_smul_complex_iff _).mpr (Or.inr rfl)))

/-- Defining formula for `ModularGroup.jimmFlatComplex`. -/
theorem jimmFlatComplex_def :
    jimmFlatComplex =
      inducedEquivariantMap (dyerPSLRep ℂ) ((1 : ℚ) : OnePoint ℚ)
        (((Real.goldenPhiConj : ℂ) ^ 2 : ℂ) : OnePoint ℂ)
        ((map_stabilizer_le_iff_smul_eq_of_zpowers (dyerPSLRep ℂ) stabilizer_psl2z_one _).mpr
          ((dyerPSLRep_pslStabOneGen_smul_complex_iff _).mpr (Or.inr rfl))) := by rfl

/-- `jimmSharpReal` forms an equivariant pair with `dyerPSLRep ℝ`. -/
theorem isEquivariantPair_jimmSharpReal :
    IsEquivariantPair (dyerPSLRep ℝ) jimmSharpReal := by
  rw [jimmSharpReal_def]; exact isEquivariantPair_inducedEquivariantMap _ _ _ _

/-- `jimmFlatReal` forms an equivariant pair with `dyerPSLRep ℝ`. -/
theorem isEquivariantPair_jimmFlatReal :
    IsEquivariantPair (dyerPSLRep ℝ) jimmFlatReal := by
  rw [jimmFlatReal_def]; exact isEquivariantPair_inducedEquivariantMap _ _ _ _

/-- `jimmSharpReal` forms an equivariant pair with `dyerGammaRep ℝ`. -/
theorem isEquivariantPair_jimmSharpReal_dyerGammaRep :
    IsEquivariantPair (dyerGammaRep ℝ) jimmSharpReal :=
  isEquivariantPair_jimmSharpReal.restrictSubgroup dyerSubgroup

/-- `jimmFlatReal` forms an equivariant pair with `dyerGammaRep ℝ`. -/
theorem isEquivariantPair_jimmFlatReal_dyerGammaRep :
    IsEquivariantPair (dyerGammaRep ℝ) jimmFlatReal :=
  isEquivariantPair_jimmFlatReal.restrictSubgroup dyerSubgroup

/-- `jimmSharpComplex` forms an equivariant pair with `dyerPSLRep ℂ`. -/
theorem isEquivariantPair_jimmSharpComplex :
    IsEquivariantPair (dyerPSLRep ℂ) jimmSharpComplex := by
  rw [jimmSharpComplex_def]; exact isEquivariantPair_inducedEquivariantMap _ _ _ _

/-- `jimmFlatComplex` forms an equivariant pair with `dyerPSLRep ℂ`. -/
theorem isEquivariantPair_jimmFlatComplex :
    IsEquivariantPair (dyerPSLRep ℂ) jimmFlatComplex := by
  rw [jimmFlatComplex_def]; exact isEquivariantPair_inducedEquivariantMap _ _ _ _

/-- `jimmSharpComplex` forms an equivariant pair with `dyerGammaRep ℂ`. -/
theorem isEquivariantPair_jimmSharpComplex_dyerGammaRep :
    IsEquivariantPair (dyerGammaRep ℂ) jimmSharpComplex :=
  isEquivariantPair_jimmSharpComplex.restrictSubgroup dyerSubgroup

/-- `jimmFlatComplex` forms an equivariant pair with `dyerGammaRep ℂ`. -/
theorem isEquivariantPair_jimmFlatComplex_dyerGammaRep :
    IsEquivariantPair (dyerGammaRep ℂ) jimmFlatComplex :=
  isEquivariantPair_jimmFlatComplex.restrictSubgroup dyerSubgroup

@[simp, grind =]
theorem jimmSharpReal_one :
    jimmSharpReal ((1 : ℚ) : OnePoint ℚ) = ((Real.goldenPhi ^ 2 : ℝ) : OnePoint ℝ) := by
  rw [jimmSharpReal_def, inducedEquivariantMap_self]

@[simp, grind =]
theorem jimmFlatReal_one :
    jimmFlatReal ((1 : ℚ) : OnePoint ℚ) = ((Real.goldenPhiConj ^ 2 : ℝ) : OnePoint ℝ) := by
  rw [jimmFlatReal_def, inducedEquivariantMap_self]

@[simp, grind =]
theorem jimmSharpComplex_one :
    jimmSharpComplex ((1 : ℚ) : OnePoint ℚ) = (((Real.goldenPhi : ℂ) ^ 2 : ℂ) : OnePoint ℂ) := by
  rw [jimmSharpComplex_def, inducedEquivariantMap_self]

@[simp, grind =]
theorem jimmFlatComplex_one :
    jimmFlatComplex ((1 : ℚ) : OnePoint ℚ) =
      (((Real.goldenPhiConj : ℂ) ^ 2 : ℂ) : OnePoint ℂ) := by
  rw [jimmFlatComplex_def, inducedEquivariantMap_self]

@[simp, grind =]
theorem jimmSharpReal_zero :
    jimmSharpReal ((0 : ℚ) : OnePoint ℚ) = ((-Real.goldenPhiConj : ℝ) : OnePoint ℝ) := by
  rw [← pslL_smul_one, isEquivariantPair_jimmSharpReal.map_smul, dyerPSLRep_pslL,
    jimmSharpReal_one, pgl2zToPGL2_pglL_smul_coe (pow_ne_zero 2 Real.goldenPhi_ne_zero),
    OnePoint.coe_eq_coe]
  have hmul : (Real.goldenPhi ^ 2) * (Real.goldenPhiConj ^ 2) = 1 :=
    Real.goldenPhi_sq_mul_conj_sq
  have hinv : 1 / Real.goldenPhi ^ 2 = Real.goldenPhiConj ^ 2 := by
    rw [div_eq_iff (pow_ne_zero 2 Real.goldenPhi_ne_zero), mul_comm, hmul]
  rw [hinv, Real.goldenPhiConj_sq]; ring

@[simp, grind =]
theorem jimmFlatReal_zero :
    jimmFlatReal ((0 : ℚ) : OnePoint ℚ) = ((-Real.goldenPhi : ℝ) : OnePoint ℝ) := by
  rw [← pslL_smul_one, isEquivariantPair_jimmFlatReal.map_smul, dyerPSLRep_pslL,
    jimmFlatReal_one, pgl2zToPGL2_pglL_smul_coe (pow_ne_zero 2 Real.goldenPhiConj_ne_zero),
    OnePoint.coe_eq_coe]
  have hmul : (Real.goldenPhi ^ 2) * (Real.goldenPhiConj ^ 2) = 1 :=
    Real.goldenPhi_sq_mul_conj_sq
  have hinv : 1 / Real.goldenPhiConj ^ 2 = Real.goldenPhi ^ 2 := by
    rw [div_eq_iff (pow_ne_zero 2 Real.goldenPhiConj_ne_zero), hmul]
  rw [hinv, Real.goldenPhi_sq]; ring

@[simp, grind =]
theorem jimmSharpReal_infty :
    jimmSharpReal (∞ : OnePoint ℚ) = ((Real.goldenPhiConj : ℝ) : OnePoint ℝ) := by
  rw [← pslS_smul_zero, isEquivariantPair_jimmSharpReal.map_smul, dyerPSLRep_pslS,
    jimmSharpReal_zero, pgl2zToPGL2_pglV, Matrix.ProjGenLinGroup.mkFinTwo_smul_coe]
  simp

@[simp, grind =]
theorem jimmFlatReal_infty :
    jimmFlatReal (∞ : OnePoint ℚ) = ((Real.goldenPhi : ℝ) : OnePoint ℝ) := by
  rw [← pslS_smul_zero, isEquivariantPair_jimmFlatReal.map_smul, dyerPSLRep_pslS,
    jimmFlatReal_zero, pgl2zToPGL2_pglV, Matrix.ProjGenLinGroup.mkFinTwo_smul_coe]
  simp

private lemma onePoint_map_ofReal_dyerPSLRep_smul (g : PSL(2, ℤ)) (y : OnePoint ℝ) :
    OnePoint.map Complex.ofRealHom (dyerPSLRep ℝ g • y) =
      dyerPSLRep ℂ g • OnePoint.map Complex.ofRealHom y := by
  rw [dyerPSLRep_apply, dyerPSLRep_apply]
  generalize dyerAut (toPGL g) = m
  rw [← map_pgl2zToPGL2 Complex.ofRealHom m]
  induction pgl2zToPGL2 ℝ m using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  rw [OnePoint.pglMk_smul, Matrix.ProjGenLinGroup.map_mk, OnePoint.pglMk_smul,
    OnePoint.map_smul Complex.ofRealHom A y]

/-- Scalar-extension compatibility of `jimmSharpReal` and `jimmSharpComplex` along `ℝ → ℂ`. -/
theorem onePoint_map_ofReal_jimmSharpReal :
    OnePoint.map Complex.ofRealHom ∘ jimmSharpReal = jimmSharpComplex := by
  have heq : IsEquivariantPair (dyerPSLRep ℂ) (OnePoint.map Complex.ofRealHom ∘ jimmSharpReal) := by
    rw [isEquivariantPair_iff]
    intro g x
    simp only [Function.comp_apply, isEquivariantPair_jimmSharpReal.map_smul,
      onePoint_map_ofReal_dyerPSLRep_smul]
  refine heq.eq_of_apply_eq isEquivariantPair_jimmSharpComplex (x₀ := ((1 : ℚ) : OnePoint ℚ)) ?_
  simp only [Function.comp_apply, jimmSharpReal_one, jimmSharpComplex_one, OnePoint.map_some,
    Complex.ofRealHom_eq_coe, Complex.ofReal_pow]

/-- Pointwise scalar-extension compatibility of `jimmSharpReal` and `jimmSharpComplex`. -/
theorem onePoint_map_ofReal_jimmSharpReal_apply (x : OnePoint ℚ) :
    OnePoint.map Complex.ofRealHom (jimmSharpReal x) = jimmSharpComplex x :=
  congrFun onePoint_map_ofReal_jimmSharpReal x

/-- Scalar-extension compatibility of `jimmFlatReal` and `jimmFlatComplex` along `ℝ → ℂ`. -/
theorem onePoint_map_ofReal_jimmFlatReal :
    OnePoint.map Complex.ofRealHom ∘ jimmFlatReal = jimmFlatComplex := by
  have heq : IsEquivariantPair (dyerPSLRep ℂ) (OnePoint.map Complex.ofRealHom ∘ jimmFlatReal) := by
    rw [isEquivariantPair_iff]
    intro g x
    simp only [Function.comp_apply, isEquivariantPair_jimmFlatReal.map_smul,
      onePoint_map_ofReal_dyerPSLRep_smul]
  refine heq.eq_of_apply_eq isEquivariantPair_jimmFlatComplex (x₀ := ((1 : ℚ) : OnePoint ℚ)) ?_
  simp only [Function.comp_apply, jimmFlatReal_one, jimmFlatComplex_one, OnePoint.map_some,
    Complex.ofRealHom_eq_coe, Complex.ofReal_pow]

/-- Pointwise scalar-extension compatibility of `jimmFlatReal` and `jimmFlatComplex`. -/
theorem onePoint_map_ofReal_jimmFlatReal_apply (x : OnePoint ℚ) :
    OnePoint.map Complex.ofRealHom (jimmFlatReal x) = jimmFlatComplex x :=
  congrFun onePoint_map_ofReal_jimmFlatReal x

@[simp, grind =]
theorem jimmSharpComplex_zero :
    jimmSharpComplex ((0 : ℚ) : OnePoint ℚ) = ((-Real.goldenPhiConj : ℂ) : OnePoint ℂ) := by
  rw [← onePoint_map_ofReal_jimmSharpReal_apply, jimmSharpReal_zero]
  simp [Complex.ofRealHom_eq_coe]

@[simp, grind =]
theorem jimmFlatComplex_zero :
    jimmFlatComplex ((0 : ℚ) : OnePoint ℚ) = ((-Real.goldenPhi : ℂ) : OnePoint ℂ) := by
  rw [← onePoint_map_ofReal_jimmFlatReal_apply, jimmFlatReal_zero]
  simp [Complex.ofRealHom_eq_coe]

@[simp, grind =]
theorem jimmSharpComplex_infty :
    jimmSharpComplex (∞ : OnePoint ℚ) = ((Real.goldenPhiConj : ℂ) : OnePoint ℂ) := by
  rw [← onePoint_map_ofReal_jimmSharpReal_apply, jimmSharpReal_infty]
  simp [Complex.ofRealHom_eq_coe]

@[simp, grind =]
theorem jimmFlatComplex_infty :
    jimmFlatComplex (∞ : OnePoint ℚ) = ((Real.goldenPhi : ℂ) : OnePoint ℂ) := by
  rw [← onePoint_map_ofReal_jimmFlatReal_apply, jimmFlatReal_infty]
  simp [Complex.ofRealHom_eq_coe]

/-- The two real `α`-equivariant maps `jimmSharpReal` and `jimmFlatReal` are distinct. -/
theorem jimmSharpReal_ne_jimmFlatReal : jimmSharpReal ≠ jimmFlatReal := by
  intro h
  have h1 := congrFun h ((1 : ℚ) : OnePoint ℚ)
  rw [jimmSharpReal_one, jimmFlatReal_one, OnePoint.coe_eq_coe] at h1
  exact Real.goldenPhi_sq_ne_conj_sq h1

/-- The two complex `α`-equivariant maps `jimmSharpComplex` and `jimmFlatComplex` are distinct. -/
theorem jimmSharpComplex_ne_jimmFlatComplex : jimmSharpComplex ≠ jimmFlatComplex := by
  intro h
  have h1 := congrFun h ((1 : ℚ) : OnePoint ℚ)
  rw [jimmSharpComplex_one, jimmFlatComplex_one, OnePoint.coe_eq_coe] at h1
  exact Real.goldenPhi_sq_ne_conj_sq (by exact_mod_cast h1)

/-- Classification of `dyerPSLRep ℝ`-equivariant maps `OnePoint ℚ → OnePoint ℝ`. -/
theorem isEquivariantPair_dyerPSLRep_real_iff (f : OnePoint ℚ → OnePoint ℝ) :
    IsEquivariantPair (dyerPSLRep ℝ) f ↔ f = jimmSharpReal ∨ f = jimmFlatReal := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have hfix := hf.smul_eq_of_smul_eq (stabilizer_psl2z_one ▸ Subgroup.mem_zpowers pslStabOneGen)
    rcases (dyerPSLRep_pslStabOneGen_smul_real_iff _).mp hfix with h1 | h1
    · left; exact hf.eq_of_apply_eq isEquivariantPair_jimmSharpReal
        (h1.trans jimmSharpReal_one.symm)
    · right; exact hf.eq_of_apply_eq isEquivariantPair_jimmFlatReal
        (h1.trans jimmFlatReal_one.symm)
  · rintro (rfl | rfl)
    · exact isEquivariantPair_jimmSharpReal
    · exact isEquivariantPair_jimmFlatReal

/-- Classification of `dyerGammaRep ℝ`-equivariant maps `OnePoint ℚ → OnePoint ℝ`. -/
theorem isEquivariantPair_dyerGammaRep_real_iff (f : OnePoint ℚ → OnePoint ℝ) :
    IsEquivariantPair (dyerGammaRep ℝ) f ↔ f = jimmSharpReal ∨ f = jimmFlatReal := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have hmem : (⟨pslStabOneGen ^ 2, pslStabOneGen_sq_mem_dyerSubgroup⟩ : dyerSubgroup) ∈
        stabilizer dyerSubgroup ((1 : ℚ) : OnePoint ℚ) := by
      rw [stabilizer_dyerSubgroup_one]
      exact Subgroup.mem_zpowers (⟨pslStabOneGen ^ 2, pslStabOneGen_sq_mem_dyerSubgroup⟩ :
        dyerSubgroup)
    have hfix := hf.smul_eq_of_smul_eq hmem
    change dyerPSLRep ℝ (pslStabOneGen ^ 2) • f ((1 : ℚ) : OnePoint ℚ) = f ((1 : ℚ) : OnePoint ℚ)
      at hfix
    rcases (dyerPSLRep_pslStabOneGen_sq_smul_real_iff _).mp hfix with h1 | h1
    · left; exact hf.eq_of_apply_eq isEquivariantPair_jimmSharpReal_dyerGammaRep
        (h1.trans jimmSharpReal_one.symm)
    · right; exact hf.eq_of_apply_eq isEquivariantPair_jimmFlatReal_dyerGammaRep
        (h1.trans jimmFlatReal_one.symm)
  · rintro (rfl | rfl)
    · exact isEquivariantPair_jimmSharpReal_dyerGammaRep
    · exact isEquivariantPair_jimmFlatReal_dyerGammaRep

/-- Classification of `dyerPSLRep ℂ`-equivariant maps `OnePoint ℚ → OnePoint ℂ`. -/
theorem isEquivariantPair_dyerPSLRep_complex_iff (f : OnePoint ℚ → OnePoint ℂ) :
    IsEquivariantPair (dyerPSLRep ℂ) f ↔ f = jimmSharpComplex ∨ f = jimmFlatComplex := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have hfix := hf.smul_eq_of_smul_eq (stabilizer_psl2z_one ▸ Subgroup.mem_zpowers pslStabOneGen)
    rcases (dyerPSLRep_pslStabOneGen_smul_complex_iff _).mp hfix with h1 | h1
    · left; exact hf.eq_of_apply_eq isEquivariantPair_jimmSharpComplex
        (h1.trans jimmSharpComplex_one.symm)
    · right; exact hf.eq_of_apply_eq isEquivariantPair_jimmFlatComplex
        (h1.trans jimmFlatComplex_one.symm)
  · rintro (rfl | rfl)
    · exact isEquivariantPair_jimmSharpComplex
    · exact isEquivariantPair_jimmFlatComplex

/-- Classification of `dyerGammaRep ℂ`-equivariant maps `OnePoint ℚ → OnePoint ℂ`. -/
theorem isEquivariantPair_dyerGammaRep_complex_iff (f : OnePoint ℚ → OnePoint ℂ) :
    IsEquivariantPair (dyerGammaRep ℂ) f ↔ f = jimmSharpComplex ∨ f = jimmFlatComplex := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have hmem : (⟨pslStabOneGen ^ 2, pslStabOneGen_sq_mem_dyerSubgroup⟩ : dyerSubgroup) ∈
        stabilizer dyerSubgroup ((1 : ℚ) : OnePoint ℚ) := by
      rw [stabilizer_dyerSubgroup_one]
      exact Subgroup.mem_zpowers (⟨pslStabOneGen ^ 2, pslStabOneGen_sq_mem_dyerSubgroup⟩ :
        dyerSubgroup)
    have hfix := hf.smul_eq_of_smul_eq hmem
    change dyerPSLRep ℂ (pslStabOneGen ^ 2) • f ((1 : ℚ) : OnePoint ℚ) = f ((1 : ℚ) : OnePoint ℚ)
      at hfix
    rcases (dyerPSLRep_pslStabOneGen_sq_smul_complex_iff _).mp hfix with h1 | h1
    · left; exact hf.eq_of_apply_eq isEquivariantPair_jimmSharpComplex_dyerGammaRep
        (h1.trans jimmSharpComplex_one.symm)
    · right; exact hf.eq_of_apply_eq isEquivariantPair_jimmFlatComplex_dyerGammaRep
        (h1.trans jimmFlatComplex_one.symm)
  · rintro (rfl | rfl)
    · exact isEquivariantPair_jimmSharpComplex_dyerGammaRep
    · exact isEquivariantPair_jimmFlatComplex_dyerGammaRep

/-! ### Golden-ratio orbit and irrationality of `jimmSharpReal` and `jimmFlatReal` -/

/-- Every point in the `PGL(2, ℤ)`-orbit of `Real.goldenPhi` in `OnePoint ℝ` is finite and
irrational. -/
theorem exists_irrational_of_mem_orbit_pgl2z_goldenPhi {y : OnePoint ℝ}
    (hy : y ∈ MulAction.orbit (pgl2zToPGL2 ℝ).range ((Real.goldenPhi : ℝ) : OnePoint ℝ)) :
    ∃ r : ℝ, Irrational r ∧ y = (r : OnePoint ℝ) := by
  rcases hy with ⟨⟨_, A, rfl⟩, rfl⟩
  induction A using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  let a : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  let b : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  let c : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  let d : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have hdet : a * d - b * c ≠ 0 := by
    have hd : (g : Matrix (Fin 2) (Fin 2) ℤ).det = (g.det : ℤ) := by simp
    rw [Matrix.det_fin_two] at hd
    change a * d - b * c = (g.det : ℤ) at hd
    rw [hd]; exact Units.ne_zero _
  have hden : (c : ℝ) * Real.goldenPhi + (d : ℝ) ≠ 0 := by
    intro h0
    by_cases hc : c = 0
    · have hd0 : d = 0 := by
        apply Int.cast_injective (α := ℝ)
        simpa [hc] using h0
      exact hdet (by simp [hc, hd0])
    · have hphi : Real.goldenPhi = (((-d : ℚ) / (c : ℚ) : ℚ) : ℝ) := by
        have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
        push_cast
        rw [eq_div_iff hcR]
        linear_combination h0
      have hphi' : (((-d : ℚ) / (c : ℚ) : ℚ) : ℝ) = Real.goldenRatio :=
        hphi.symm.trans Real.goldenPhi_eq_goldenRatio
      exact Real.goldenRatio_irrational ⟨(-d : ℚ) / (c : ℚ), hphi'⟩
  have hsmul :
      (⟨pgl2zToPGL2 ℝ (Matrix.ProjGenLinGroup.mk g), ⟨_, rfl⟩⟩ :
          (pgl2zToPGL2 ℝ).range) • ((Real.goldenPhi : ℝ) : OnePoint ℝ) =
        ((((a : ℝ) * Real.goldenPhi + (b : ℝ)) /
          ((c : ℝ) * Real.goldenPhi + (d : ℝ)) : ℝ) : OnePoint ℝ) := by
    change pgl2zToPGL2 ℝ (Matrix.ProjGenLinGroup.mk g) • ((Real.goldenPhi : ℝ) : OnePoint ℝ) = _
    rw [pgl2zToPGL2_mk, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
    have h0' : (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) g) 1 0 * Real.goldenPhi +
        (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) g) 1 1 =
        (c : ℝ) * Real.goldenPhi + (d : ℝ) := rfl
    have h1' : (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) g) 0 0 * Real.goldenPhi +
        (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) g) 0 1 =
        (a : ℝ) * Real.goldenPhi + (b : ℝ) := rfl
    rw [h0', h1', ite_eq_right hden]
  refine ⟨((a : ℝ) * Real.goldenPhi + (b : ℝ)) / ((c : ℝ) * Real.goldenPhi + (d : ℝ)), ?_, hsmul⟩
  rintro ⟨q, hq⟩
  have hq' : ((a : ℝ) - (q : ℝ) * (c : ℝ)) * Real.goldenPhi = (q : ℝ) * (d : ℝ) - (b : ℝ) := by
    have hmul := congrArg (· * ((c : ℝ) * Real.goldenPhi + (d : ℝ))) hq
    rw [div_mul_cancel₀ _ hden] at hmul
    linear_combination -hmul
  by_cases haqc : (a : ℚ) - q * (c : ℚ) = 0
  · have hqdb : (q : ℚ) * (d : ℚ) - (b : ℚ) = 0 := by
      have haqcR : (a : ℝ) - (q : ℝ) * (c : ℝ) = 0 := by exact_mod_cast haqc
      have hqdbR : (q : ℝ) * (d : ℝ) - (b : ℝ) = 0 := by
        rw [← hq', haqcR, zero_mul]
      exact_mod_cast hqdbR
    have hdetQ : (a : ℚ) * (d : ℚ) - (b : ℚ) * (c : ℚ) = 0 := by
      have ha : (a : ℚ) = q * (c : ℚ) := sub_eq_zero.mp haqc
      have hb : (b : ℚ) = q * (d : ℚ) := (sub_eq_zero.mp hqdb).symm
      rw [ha, hb]; ring
    exact hdet (by exact_mod_cast hdetQ)
  · have hphi : Real.goldenPhi =
        ((((q : ℚ) * (d : ℚ) - (b : ℚ)) / ((a : ℚ) - q * (c : ℚ)) : ℚ) : ℝ) := by
      have haqcR : (a : ℝ) - (q : ℝ) * (c : ℝ) ≠ 0 := by exact_mod_cast haqc
      push_cast
      rw [eq_div_iff haqcR, mul_comm]
      exact hq'
    have hphi' :
        ((((q : ℚ) * (d : ℚ) - (b : ℚ)) / ((a : ℚ) - q * (c : ℚ)) : ℚ) : ℝ) =
          Real.goldenRatio :=
      hphi.symm.trans Real.goldenPhi_eq_goldenRatio
    exact Real.goldenRatio_irrational
      ⟨((q : ℚ) * (d : ℚ) - (b : ℚ)) / ((a : ℚ) - q * (c : ℚ)), hphi'⟩

/-- Every value `jimmSharpReal x` lies in the `PGL(2, ℤ)`-orbit of `Real.goldenPhi`. -/
theorem jimmSharpReal_mem_orbit_goldenPhi (x : OnePoint ℚ) :
    jimmSharpReal x ∈
      MulAction.orbit (pgl2zToPGL2 ℝ).range ((Real.goldenPhi : ℝ) : OnePoint ℝ) := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq PSL(2, ℤ) (∞ : OnePoint ℚ) x
  rw [isEquivariantPair_jimmSharpReal.map_smul, jimmSharpReal_infty]
  have hconj : pgl2zToPGL2 ℝ pglK • ((Real.goldenPhi : ℝ) : OnePoint ℝ) =
      ((Real.goldenPhiConj : ℝ) : OnePoint ℝ) := by
    rw [pgl2zToPGL2_pglK, Matrix.ProjGenLinGroup.mkFinTwo_smul_coe]
    simp only [zero_mul, zero_add, one_ne_zero, ↓reduceIte, neg_mul, one_mul, div_one,
      OnePoint.coe_eq_coe]
    linarith [Real.goldenPhi_add_conj]
  rw [← hconj, dyerPSLRep_apply, ← mul_smul, ← map_mul]
  exact ⟨⟨pgl2zToPGL2 ℝ (dyerAut (toPGL g) * pglK), ⟨_, rfl⟩⟩, rfl⟩

/-- Every value `jimmFlatReal x` lies in the `PGL(2, ℤ)`-orbit of `Real.goldenPhi`. -/
theorem jimmFlatReal_mem_orbit_goldenPhi (x : OnePoint ℚ) :
    jimmFlatReal x ∈
      MulAction.orbit (pgl2zToPGL2 ℝ).range ((Real.goldenPhi : ℝ) : OnePoint ℝ) := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq PSL(2, ℤ) (∞ : OnePoint ℚ) x
  rw [isEquivariantPair_jimmFlatReal.map_smul, jimmFlatReal_infty, dyerPSLRep_apply]
  exact ⟨⟨pgl2zToPGL2 ℝ (dyerAut (toPGL g)), ⟨_, rfl⟩⟩, rfl⟩

/-- Every value `jimmSharpReal x` is a finite irrational real number. -/
theorem jimmSharpReal_irrational (x : OnePoint ℚ) :
    ∃ r : ℝ, Irrational r ∧ jimmSharpReal x = (r : OnePoint ℝ) :=
  exists_irrational_of_mem_orbit_pgl2z_goldenPhi (jimmSharpReal_mem_orbit_goldenPhi x)

/-- Every value `jimmFlatReal x` is a finite irrational real number. -/
theorem jimmFlatReal_irrational (x : OnePoint ℚ) :
    ∃ r : ℝ, Irrational r ∧ jimmFlatReal x = (r : OnePoint ℝ) :=
  exists_irrational_of_mem_orbit_pgl2z_goldenPhi (jimmFlatReal_mem_orbit_goldenPhi x)

/-- `jimmSharpReal x` is never `∞`. -/
theorem jimmSharpReal_ne_infty (x : OnePoint ℚ) : jimmSharpReal x ≠ ∞ := by
  obtain ⟨r, _, hr⟩ := jimmSharpReal_irrational x
  rw [hr]; exact OnePoint.coe_ne_infty r

/-- `jimmFlatReal x` is never `∞`. -/
theorem jimmFlatReal_ne_infty (x : OnePoint ℚ) : jimmFlatReal x ≠ ∞ := by
  obtain ⟨r, _, hr⟩ := jimmFlatReal_irrational x
  rw [hr]; exact OnePoint.coe_ne_infty r

/-- `jimmSharpReal x` is never a rational point `((q : ℝ) : OnePoint ℝ)`. -/
theorem jimmSharpReal_ne_rat (x : OnePoint ℚ) (q : ℚ) :
    jimmSharpReal x ≠ ((q : ℝ) : OnePoint ℝ) := by
  obtain ⟨r, hr_irr, hr⟩ := jimmSharpReal_irrational x
  rw [hr, ne_eq, OnePoint.coe_eq_coe]
  exact fun h ↦ hr_irr ⟨q, h.symm⟩

/-- `jimmFlatReal x` is never a rational point `((q : ℝ) : OnePoint ℝ)`. -/
theorem jimmFlatReal_ne_rat (x : OnePoint ℚ) (q : ℚ) :
    jimmFlatReal x ≠ ((q : ℝ) : OnePoint ℝ) := by
  obtain ⟨r, hr_irr, hr⟩ := jimmFlatReal_irrational x
  rw [hr, ne_eq, OnePoint.coe_eq_coe]
  exact fun h ↦ hr_irr ⟨q, h.symm⟩

end ModularGroup

end Papers.arxiv_2509_06036
