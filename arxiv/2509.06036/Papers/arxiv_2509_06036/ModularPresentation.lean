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

public import PaperLib.NumberTheory.Modular.FreeProduct
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Determinant
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.NumberTheory.ModularForms.Cusps

/-!
# Presentations, Actions, and Dyer's Outer Automorphism of `PSL(2, ℤ)` and `PGL(2, ℤ)`

Group-theoretic presentations, universal mapping properties, rational projective-line actions,
point stabilizers, Dyer's involutive outer automorphism, its invariant index-two subgroup `Γ`, and
the positive-rational Jimm involution underlying quantized continued fractions.

## Main declarations

* `ModularGroup.glU`, `ModularGroup.glV`, `ModularGroup.glK`, `ModularGroup.pglU`,
  `ModularGroup.pglV`, `ModularGroup.pglK`, `ModularGroup.pslS`, `ModularGroup.pslT`,
  `ModularGroup.slL`, `ModularGroup.pslL`, `ModularGroup.pglS`, `ModularGroup.pglT`,
  `ModularGroup.pglL`: standard generators, relations, coset decomposition, index `2`, and
  generating sets `{pglU, pglV, pglK}` and `{pglU, pglT}`.
* `ModularGroup.psl2zLiftST`, `ModularGroup.existsUnique_monoidHom_psl2z_of_S_T`,
  `ModularGroup.pgl2zExtend`, `ModularGroup.existsUnique_monoidHom_pgl2z_extending`,
  `ModularGroup.pgl2zLiftUVK`, `ModularGroup.existsUnique_monoidHom_pgl2z_of_U_V_K`: universal
  mapping properties of `PSL(2, ℤ)` and `PGL(2, ℤ)`.
* `ModularGroup.pgl2zToPGL2Q`, `ModularGroup.pgl2zToPGL2Q_injective`,
  `OnePoint.instMulActionPGL2ZOnePointRat`, `OnePoint.instMulActionPSL2ZOnePointRat`,
  `ModularGroup.stabilizer_psl2z_infty`, `ModularGroup.pslStabOneGen`,
  `ModularGroup.stabilizer_psl2z_one`: faithful transitive actions and stabilizers on `OnePoint ℚ`.
* `ModularGroup.dyerAut`, `ModularGroup.not_exists_conj_eq_dyerAut`, `ModularGroup.dyerSubgroup`,
  `ModularGroup.dyerSubgroupAut`, `ModularGroup.not_exists_conj_eq_dyerSubgroupAut`,
  `ModularGroup.jimmPosRat`: Dyer's outer automorphism on `PGL(2, ℤ)` and `Γ`, transitivity and
  stabilizer of `1` for `Γ` on `OnePoint ℚ`, and the positive-rational Jimm involution.

## Source correspondence

* `arXiv:2509.06036v1`, Sections 1.2 & 2 (lines 110–128, 168–183, 351–356): generators `U, V, K`
  and `S, T, L`, presentations, semidirect extension equations (2)–(4), and action on `OnePoint ℚ`.
* `arXiv:2509.06036v1`, Section 3.3 (lines 1043–1050): `PSL(2, ℤ)`-stabilizer of `1`.
* `arXiv:2509.06036v1`, Section 5.1 (lines 1325–1406, 1427–1429): Dyer's outer automorphism `α`,
  subgroup `Γ = ⟨L, S L S⟩`, Lemma 5.1, `Γ`-stabilizer of `1`, and Jimm involution `J` on `ℚ⁺`.
-/

public section

namespace Papers.arxiv_2509_06036

open OnePoint
open ModularGroup (psl2zLift psl2zLift_coe_S psl2zLift_coe_T_mul_coe_S)
open Matrix.ProjGenLinGroup (detClass detClass_mk)
open Matrix.ProjectiveSpecialLinearGroup (toPGL toPGL_mk toPGL_injective)
open scoped LinearAlgebra.Projectivization MatrixGroups

namespace ModularGroup

/-! ### Classical generators and relations of `PSL(2, ℤ)` and `PGL(2, ℤ)` -/

/-- The involution matrix `[[0, 1], [1, 0]]` in `GL (Fin 2) ℤ`, representing `x ↦ 1 / x`. -/
def glU : GL (Fin 2) ℤ :=
  ⟨Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, 1], ![1, 0]], by decide, by decide⟩
/-- Explicit definition of `ModularGroup.glU`. -/
theorem glU_def : glU =
    ⟨Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, 1], ![1, 0]], by decide, by decide⟩ := by rfl
@[simp, grind =] theorem coe_glU :
    (glU : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![0, 1], ![1, 0]] := by rfl
@[simp, grind =] theorem glU_sq : glU ^ 2 = 1 := by decide
@[simp, grind =] theorem det_glU : glU.det = -1 := by decide

/-- The involution matrix `[[-1, 0], [0, 1]]` in `GL (Fin 2) ℤ`, representing `x ↦ -x`. -/
def glV : GL (Fin 2) ℤ :=
  ⟨Matrix.of ![![-1, 0], ![0, 1]], Matrix.of ![![-1, 0], ![0, 1]], by decide, by decide⟩
/-- Explicit definition of `ModularGroup.glV`. -/
theorem glV_def : glV =
    ⟨Matrix.of ![![-1, 0], ![0, 1]], Matrix.of ![![-1, 0], ![0, 1]], by decide, by decide⟩ := by rfl
@[simp, grind =] theorem coe_glV :
    (glV : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![-1, 0], ![0, 1]] := by rfl
@[simp, grind =] theorem glV_sq : glV ^ 2 = 1 := by decide
@[simp, grind =] theorem det_glV : glV.det = -1 := by decide

/-- The involution matrix `[[-1, 1], [0, 1]]` in `GL (Fin 2) ℤ`, representing `x ↦ 1 - x`. -/
def glK : GL (Fin 2) ℤ :=
  ⟨Matrix.of ![![-1, 1], ![0, 1]], Matrix.of ![![-1, 1], ![0, 1]], by decide, by decide⟩
/-- Explicit definition of `ModularGroup.glK`. -/
theorem glK_def : glK =
    ⟨Matrix.of ![![-1, 1], ![0, 1]], Matrix.of ![![-1, 1], ![0, 1]], by decide, by decide⟩ := by rfl
@[simp, grind =] theorem coe_glK :
    (glK : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![-1, 1], ![0, 1]] := by rfl
@[simp, grind =] theorem glK_sq : glK ^ 2 = 1 := by decide
@[simp, grind =] theorem det_glK : glK.det = -1 := by decide

/-- The projective involution `U` in `PGL(2, ℤ)` represented by `ModularGroup.glU` (`x ↦ 1 / x`). -/
def pglU : PGL(2, ℤ) := Matrix.ProjGenLinGroup.mk glU
/-- Explicit definition of `ModularGroup.pglU`. -/
theorem pglU_def : pglU = Matrix.ProjGenLinGroup.mk glU := by rfl
/-- The projective involution `V` in `PGL(2, ℤ)` represented by `ModularGroup.glV` (`x ↦ -x`). -/
def pglV : PGL(2, ℤ) := Matrix.ProjGenLinGroup.mk glV
/-- Explicit definition of `ModularGroup.pglV`. -/
theorem pglV_def : pglV = Matrix.ProjGenLinGroup.mk glV := by rfl
/-- The projective involution `K` in `PGL(2, ℤ)` represented by `ModularGroup.glK` (`x ↦ 1 - x`). -/
def pglK : PGL(2, ℤ) := Matrix.ProjGenLinGroup.mk glK
/-- Explicit definition of `ModularGroup.pglK`. -/
theorem pglK_def : pglK = Matrix.ProjGenLinGroup.mk glK := by rfl

/-- The standard order-two generator `S = [0, -1; 1, 0]` in `PSL(2, ℤ)` (`x ↦ -1 / x`). -/
def pslS : PSL(2, ℤ) := (ModularGroup.S : PSL(2, ℤ))
/-- Explicit definition of `ModularGroup.pslS`. -/
theorem pslS_def : pslS = (ModularGroup.S : PSL(2, ℤ)) := by rfl
/-- The standard parabolic generator `T = [1, 1; 0, 1]` in `PSL(2, ℤ)` (`x ↦ 1 + x`). -/
def pslT : PSL(2, ℤ) := (ModularGroup.T : PSL(2, ℤ))
/-- Explicit definition of `ModularGroup.pslT`. -/
theorem pslT_def : pslT = (ModularGroup.T : PSL(2, ℤ)) := by rfl
/-- The special linear matrix `L = T * S = [[1, -1], [1, 0]]` in `SL(2, ℤ)`. -/
def slL : SL(2, ℤ) := ModularGroup.T * ModularGroup.S
/-- Explicit definition of `ModularGroup.slL`. -/
theorem slL_def : slL = ModularGroup.T * ModularGroup.S := by rfl
@[simp, grind =] theorem coe_slL :
    (slL : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, -1], ![1, 0]] := by decide
/-- The order-three generator `L = T * S` in `PSL(2, ℤ)` (`x ↦ 1 - 1 / x`). -/
def pslL : PSL(2, ℤ) := (slL : PSL(2, ℤ))
/-- Explicit definition of `ModularGroup.pslL`. -/
theorem pslL_def : pslL = (slL : PSL(2, ℤ)) := by rfl
/-- Factorization `L = T * S` in `PSL(2, ℤ)`. -/
theorem pslL_eq_pslT_mul_pslS : pslL = pslT * pslS := by
  rw [pslL_def, slL_def, QuotientGroup.mk_mul, ← pslT_def, ← pslS_def]

/-- The image of `ModularGroup.pslS` in `PGL(2, ℤ)`. -/
def pglS : PGL(2, ℤ) := toPGL pslS
/-- Explicit definition of `ModularGroup.pglS`. -/
theorem pglS_def : pglS = toPGL pslS := by rfl
/-- The image of `ModularGroup.pslT` in `PGL(2, ℤ)`. -/
def pglT : PGL(2, ℤ) := toPGL pslT
/-- Explicit definition of `ModularGroup.pglT`. -/
theorem pglT_def : pglT = toPGL pslT := by rfl
/-- The image of `ModularGroup.pslL` in `PGL(2, ℤ)`. -/
def pglL : PGL(2, ℤ) := toPGL pslL
/-- Explicit definition of `ModularGroup.pglL`. -/
theorem pglL_def : pglL = toPGL pslL := by rfl
@[simp, grind =] theorem toPGL_pslS : toPGL pslS = pglS := by rfl
@[simp, grind =] theorem toPGL_pslT : toPGL pslT = pglT := by rfl
@[simp, grind =] theorem toPGL_pslL : toPGL pslL = pglL := by rfl
/-- Factorization `L = T * S` in `PGL(2, ℤ)`. -/
theorem pglL_eq_pglT_mul_pglS : pglL = pglT * pglS := by
  rw [← toPGL_pslL, pslL_eq_pslT_mul_pslS, map_mul, toPGL_pslT, toPGL_pslS]

@[simp, grind =] theorem pglU_sq : pglU ^ 2 = 1 := by rw [pglU_def, ← map_pow, glU_sq, map_one]
@[simp, grind =] theorem pglU_mul_self : pglU * pglU = 1 := by rw [← sq, pglU_sq]
@[simp, grind =] theorem pglU_inv : pglU⁻¹ = pglU := inv_eq_of_mul_eq_one_right pglU_mul_self
@[simp, grind =] theorem pglV_sq : pglV ^ 2 = 1 := by rw [pglV_def, ← map_pow, glV_sq, map_one]
@[simp, grind =] theorem pglV_mul_self : pglV * pglV = 1 := by rw [← sq, pglV_sq]
@[simp, grind =] theorem pglV_inv : pglV⁻¹ = pglV := inv_eq_of_mul_eq_one_right pglV_mul_self
@[simp, grind =] theorem pglK_sq : pglK ^ 2 = 1 := by rw [pglK_def, ← map_pow, glK_sq, map_one]
@[simp, grind =] theorem pglK_mul_self : pglK * pglK = 1 := by rw [← sq, pglK_sq]
@[simp, grind =] theorem pglK_inv : pglK⁻¹ = pglK := inv_eq_of_mul_eq_one_right pglK_mul_self
@[simp, grind =] theorem pslS_sq : pslS ^ 2 = 1 := TauCeti.ModularGroup.coe_S_sq
@[simp, grind =] theorem pslS_mul_self : pslS * pslS = 1 := by rw [← sq, pslS_sq]
@[simp, grind =] theorem pslS_inv : pslS⁻¹ = pslS := inv_eq_of_mul_eq_one_right pslS_mul_self
@[simp, grind =] theorem pglS_sq : pglS ^ 2 = 1 := by rw [← toPGL_pslS, ← map_pow, pslS_sq, map_one]
@[simp, grind =] theorem pglS_mul_self : pglS * pglS = 1 := by rw [← sq, pglS_sq]
@[simp, grind =] theorem pglS_inv : pglS⁻¹ = pglS := inv_eq_of_mul_eq_one_right pglS_mul_self
@[simp, grind =] theorem pslT_mul_pslS_pow_three : (pslT * pslS) ^ 3 = 1 :=
  TauCeti.ModularGroup.coe_T_mul_coe_S_pow_three
@[simp, grind =] theorem pslL_pow_three : pslL ^ 3 = 1 := by
  rw [pslL_eq_pslT_mul_pslS, pslT_mul_pslS_pow_three]
@[simp, grind =] theorem pglL_pow_three : pglL ^ 3 = 1 := by
  rw [← toPGL_pslL, ← map_pow, pslL_pow_three, map_one]

/-- In `PGL(2, ℤ)`, the order-three element `L` factors as `K * U`. -/
theorem pglL_eq_pglK_mul_pglU : pglL = pglK * pglU := by
  rw [pglL_def, pslL_def, toPGL_mk, pglK_def, pglU_def, ← map_mul]
  exact congrArg Matrix.ProjGenLinGroup.mk (by decide)
/-- In `PGL(2, ℤ)`, the translation `T` factors as `K * V`. -/
theorem pglT_eq_pglK_mul_pglV : pglT = pglK * pglV := by
  rw [pglT_def, pslT_def, toPGL_mk, pglK_def, pglV_def, ← map_mul]
  exact congrArg Matrix.ProjGenLinGroup.mk (by decide)
/-- In `PGL(2, ℤ)`, the inversion `S` factors as `U * V`. -/
theorem pglS_eq_pglU_mul_pglV : pglS = pglU * pglV := by
  rw [pglS_def, pslS_def, toPGL_mk, pglU_def, pglV_def, ← map_mul,
    Matrix.ProjGenLinGroup.mk_eq_mk_iff]; exact ⟨-1, Units.ext (by decide)⟩
/-- The product `U * V` has order dividing `2` in `PGL(2, ℤ)`. -/
theorem pglU_mul_pglV_sq : (pglU * pglV) ^ 2 = 1 := by rw [← pglS_eq_pglU_mul_pglV, pglS_sq]
/-- The involutions `pglU` and `pglV` commute in `PGL(2, ℤ)`. -/
theorem pglU_mul_pglV_comm : pglU * pglV = pglV * pglU := by
  rw [← pglS_eq_pglU_mul_pglV, ← pglS_inv, pglS_eq_pglU_mul_pglV, mul_inv_rev, pglV_inv, pglU_inv]
/-- The product `K * U` has order dividing `3` in `PGL(2, ℤ)`. -/
theorem pglK_mul_pglU_pow_three : (pglK * pglU) ^ 3 = 1 := by
  rw [← pglL_eq_pglK_mul_pglU, pglL_pow_three]
/-- The product `T * V` equals `K` and therefore squares to `1` in `PGL(2, ℤ)`. -/
theorem pglT_mul_pglV_sq : (pglT * pglV) ^ 2 = 1 := by
  rw [pglT_eq_pglK_mul_pglV, mul_assoc, pglV_mul_self, mul_one, pglK_sq]
/-- The product `S * V` equals `U` and therefore squares to `1` in `PGL(2, ℤ)`. -/
theorem pglS_mul_pglV_sq : (pglS * pglV) ^ 2 = 1 := by
  rw [pglS_eq_pglU_mul_pglV, mul_assoc, pglV_mul_self, mul_one, pglU_sq]
/-- Conjugation by `pglV` inverts `pglT` in `PGL(2, ℤ)`. -/
theorem pglV_mul_pglT_mul_pglV_inv : pglV * pglT * pglV⁻¹ = pglT⁻¹ := by
  rw [pglV_inv, pglT_eq_pglK_mul_pglV, mul_inv_rev, pglV_inv, pglK_inv, mul_assoc,
    mul_assoc pglK pglV pglV, pglV_mul_self, mul_one]
/-- Conjugation by `pglV` fixes `pglS` in `PGL(2, ℤ)`. -/
theorem pglV_mul_pglS_mul_pglV_inv : pglV * pglS * pglV⁻¹ = pglS := by
  rw [pglV_inv, pglS_eq_pglU_mul_pglV, ← mul_assoc, ← pglU_mul_pglV_comm, mul_assoc,
    pglV_mul_self, mul_one]
/-- Expressing `pglL` in terms of `pglU` and `pglT`: `U * T * U * T⁻¹ = L` in `PGL(2, ℤ)`. -/
theorem pglU_mul_pglT_mul_pglU_mul_pglT_inv : pglU * pglT * pglU * pglT⁻¹ = pglL := by
  rw [pglU_def, pglT_def, pslT_def, toPGL_mk, pglL_def, pslL_def, toPGL_mk, ← map_inv, ← map_mul,
    ← map_mul, ← map_mul]; exact congrArg Matrix.ProjGenLinGroup.mk (by decide)
/-- The relation `(U * T * U * T⁻¹) ^ 3 = 1` in `PGL(2, ℤ)`. -/
theorem pglU_mul_pglT_mul_pglU_mul_pglT_inv_pow_three :
    (pglU * pglT * pglU * pglT⁻¹) ^ 3 = 1 := by
  rw [pglU_mul_pglT_mul_pglU_mul_pglT_inv, pglL_pow_three]
/-- In `PGL(2, ℤ)`, `(U * T * U ^ (-2 : ℤ)) ^ 2 = (U * T) ^ 2` is non-trivial. -/
theorem pglU_mul_pglT_sq_ne_one : (pglU * pglT * pglU ^ (-2 : ℤ)) ^ 2 ≠ 1 := by
  rw [show pglU ^ (-2 : ℤ) = 1 by rw [zpow_neg, zpow_ofNat, pglU_sq, inv_one], mul_one, pglU_def,
    pglT_def, pslT_def, toPGL_mk, ← map_mul, ← map_pow, ne_eq, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range]
  rintro ⟨u, hu⟩
  have h01 := congrArg (fun g : GL (Fin 2) ℤ ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) hu
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)] at h01
  revert h01; decide

/-! ### Coset decomposition and generating sets of `PGL(2, ℤ)` -/

private lemma range_powMonoidHom_intUnits_two :
    (powMonoidHom (α := ℤˣ) (Fintype.card (Fin 2))).range = ⊥ := by
  rw [eq_bot_iff]; rintro _ ⟨u, rfl⟩
  rw [Subgroup.mem_bot, Fintype.card_fin, powMonoidHom_apply, Int.units_sq]

/-- The kernel of `detClass` on `PGL(2, R)` equals the range of `PSL(2, R) →* PGL(2, R)`. -/
theorem ker_detClass_eq_range_psl_toPGL {R : Type*} [CommRing R] :
    (detClass (n := Fin 2) (R := R)).ker = (toPGL (n := Fin 2) (R := R)).range := by
  rw [Matrix.ProjGenLinGroup.ker_detClass]; ext y; constructor
  · rintro ⟨A, rfl⟩; exact ⟨(A : PSL(2, R)), rfl⟩
  · rintro ⟨x, rfl⟩; induction x using QuotientGroup.induction_on with | H A => exact ⟨A, rfl⟩

/-- The determinant class of `pglV` in `ℤˣ / (ℤˣ)²` is non-trivial. -/
theorem detClass_pglV_ne_one : detClass pglV ≠ 1 := by
  rw [pglV_def, detClass_mk, det_glV, ne_eq, QuotientGroup.eq_one_iff,
    range_powMonoidHom_intUnits_two, Subgroup.mem_bot]; decide

/-- Every element of `PGL(2, ℤ)` has determinant class equal either to `1` or to `detClass pglV`. -/
theorem detClass_eq_one_or_detClass_pglV (g : PGL(2, ℤ)) :
    detClass g = 1 ∨ detClass g = detClass pglV := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
    rw [detClass_mk, pglV_def, detClass_mk, det_glV]
    exact (Int.units_eq_one_or A.det).imp (fun h ↦ by rw [h, QuotientGroup.mk_one]) (by rw [·])

@[simp, grind =] theorem detClass_toPGL (x : PSL(2, ℤ)) : detClass (toPGL x) = 1 := by
  rw [← MonoidHom.mem_ker, ker_detClass_eq_range_psl_toPGL]; exact ⟨x, rfl⟩

/-- Every `g : PGL(2, ℤ)` with `detClass g = 1` lifts to a unique `x : PSL(2, ℤ)`. -/
theorem existsUnique_psl_of_detClass_eq_one {g : PGL(2, ℤ)} (hg : detClass g = 1) :
    ∃! x : PSL(2, ℤ), toPGL x = g := by
  obtain ⟨x, rfl⟩ : g ∈ (toPGL (n := Fin 2) (R := ℤ)).range := by
    rwa [← ker_detClass_eq_range_psl_toPGL, MonoidHom.mem_ker]
  exact ⟨x, rfl, fun _ hy ↦ toPGL_injective hy⟩

/-- Every `g : PGL(2, ℤ)` with `detClass g ≠ 1` factors uniquely as `toPGL x * pglV`. -/
theorem existsUnique_psl_mul_pglV_of_detClass_ne_one {g : PGL(2, ℤ)} (hg : detClass g ≠ 1) :
    ∃! x : PSL(2, ℤ), toPGL x * pglV = g := by
  have hgv : detClass (g * pglV) = 1 := by
    rw [map_mul, (detClass_eq_one_or_detClass_pglV g).resolve_left hg, ← map_mul, pglV_mul_self,
      map_one]
  obtain ⟨x, hx, huniq⟩ := existsUnique_psl_of_detClass_eq_one hgv
  refine ⟨x, by dsimp only; rw [hx, mul_assoc, pglV_mul_self, mul_one], fun y hy ↦ huniq y ?_⟩
  dsimp only at hy; rw [← hy, mul_assoc, pglV_mul_self, mul_one]

/-- Disjoint coset decomposition of `PGL(2, ℤ)` over `PSL(2, ℤ)` with representative `pglV`. -/
theorem existsUnique_psl_coset_pglV (g : PGL(2, ℤ)) :
    (detClass g = 1 ∧ ∃! x : PSL(2, ℤ), toPGL x = g) ∨
      (detClass g ≠ 1 ∧ ∃! x : PSL(2, ℤ), toPGL x * pglV = g) :=
  if hg : detClass g = 1 then Or.inl ⟨hg, existsUnique_psl_of_detClass_eq_one hg⟩
  else Or.inr ⟨hg, existsUnique_psl_mul_pglV_of_detClass_ne_one hg⟩

/-- The image of `PSL(2, ℤ)` has index `2` in `PGL(2, ℤ)`. -/
theorem index_range_toPGL_psl2z : (toPGL (n := Fin 2) (R := ℤ)).range.index = 2 := by
  rw [Subgroup.index_eq_two_iff]; refine ⟨pglV, fun b ↦ ?_⟩
  simp only [← ker_detClass_eq_range_psl_toPGL, MonoidHom.mem_ker]
  by_cases hb : detClass b = 1
  · exact Or.inr ⟨hb, by rw [map_mul, hb, one_mul]; exact detClass_pglV_ne_one⟩
  · exact Or.inl ⟨by rw [map_mul, (detClass_eq_one_or_detClass_pglV b).resolve_left hb,
      ← map_mul, pglV_mul_self, map_one], hb⟩

/-- The involutions `pglU`, `pglV`, and `pglK` generate `PGL(2, ℤ)`. -/
theorem closure_pglU_pglV_pglK : Subgroup.closure ({pglU, pglV, pglK} : Set PGL(2, ℤ)) = ⊤ := by
  rw [eq_top_iff]; intro g _
  let H := Subgroup.closure ({pglU, pglV, pglK} : Set PGL(2, ℤ))
  have hu : pglU ∈ H := Subgroup.subset_closure (by simp)
  have hv : pglV ∈ H := Subgroup.subset_closure (by simp)
  have hk : pglK ∈ H := Subgroup.subset_closure (by simp)
  have hrange : (toPGL (n := Fin 2) (R := ℤ)).range ≤ H := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ Subgroup.closure ({pslS, pslT} : Set PSL(2, ℤ)) := by
      rw [pslS_def, pslT_def, TauCeti.ModularGroup.closure_coe_S_coe_T]; trivial
    have hmap := Subgroup.mem_map_of_mem toPGL hx
    rw [MonoidHom.map_closure, Set.image_pair, toPGL_pslS, toPGL_pslT] at hmap
    have hle : Subgroup.closure ({pglS, pglT} : Set PGL(2, ℤ)) ≤ H := by
      rw [Subgroup.closure_le]; rintro _ (rfl | rfl)
      · exact pglS_eq_pglU_mul_pglV ▸ mul_mem hu hv
      · exact pglT_eq_pglK_mul_pglV ▸ mul_mem hk hv
    exact hle hmap
  rcases existsUnique_psl_coset_pglV g with ⟨_, x, rfl, _⟩ | ⟨_, x, rfl, _⟩
  · exact hrange ⟨x, rfl⟩
  · exact mul_mem (hrange ⟨x, rfl⟩) hv

/-- The elements `pglU` and `pglT` generate `PGL(2, ℤ)`. -/
theorem closure_pglU_pglT : Subgroup.closure ({pglU, pglT} : Set PGL(2, ℤ)) = ⊤ := by
  rw [eq_top_iff, ← closure_pglU_pglV_pglK, Subgroup.closure_le]
  let H := Subgroup.closure ({pglU, pglT} : Set PGL(2, ℤ))
  have hu : pglU ∈ H := Subgroup.subset_closure (by simp)
  have ht : pglT ∈ H := Subgroup.subset_closure (by simp)
  have hl : pglL ∈ H := pglU_mul_pglT_mul_pglU_mul_pglT_inv ▸
    mul_mem (mul_mem (mul_mem hu ht) hu) (inv_mem ht)
  have hk : pglK ∈ H := (by rw [pglL_eq_pglK_mul_pglU, mul_assoc, pglU_mul_self, mul_one] :
    pglL * pglU = pglK) ▸ mul_mem hl hu
  have hv : pglV ∈ H := (by rw [pglT_eq_pglK_mul_pglV, ← mul_assoc, pglK_mul_self, one_mul] :
    pglK * pglT = pglV) ▸ mul_mem hk ht
  rintro _ (rfl | rfl | rfl); exacts [hu, hv, hk]

/-! ### Universal mapping properties of `PSL(2, ℤ)` and `PGL(2, ℤ)` -/

section LiftST
variable {G : Type*} [Group G] (s t : G) (hs : s ^ 2 = 1) (hts : (t * s) ^ 3 = 1)

/-- Universal lift `PSL(2, ℤ) →* G` sending `pslS ↦ s` and `pslT ↦ t` (`s² = (t s)³ = 1`). -/
noncomputable def psl2zLiftST : PSL(2, ℤ) →* G := psl2zLift s (t * s) hs hts
/-- Explicit definition of `ModularGroup.psl2zLiftST`. -/
theorem psl2zLiftST_def : psl2zLiftST s t hs hts = psl2zLift s (t * s) hs hts := by rfl
@[simp, grind =] theorem psl2zLiftST_pslS : psl2zLiftST s t hs hts pslS = s :=
  psl2zLift_coe_S s (t * s) hs hts
@[simp, grind =] theorem psl2zLiftST_pslL : psl2zLiftST s t hs hts pslL = t * s := by
  rw [pslL_eq_pslT_mul_pslS]; exact psl2zLift_coe_T_mul_coe_S s (t * s) hs hts
@[simp, grind =] theorem psl2zLiftST_pslT : psl2zLiftST s t hs hts pslT = t := by
  rw [show pslT = pslL * pslS by rw [pslL_eq_pslT_mul_pslS, mul_assoc, pslS_mul_self, mul_one],
    map_mul, psl2zLiftST_pslL, psl2zLiftST_pslS, mul_assoc, ← sq, hs, mul_one]

include hs hts in
/-- Universal property of `PSL(2, ℤ)` on `(pslS, pslT)`. -/
theorem existsUnique_monoidHom_psl2z_of_S_T :
    ∃! φ : PSL(2, ℤ) →* G, φ pslS = s ∧ φ pslT = t := by
  refine ⟨psl2zLiftST s t hs hts,
    ⟨psl2zLiftST_pslS s t hs hts, psl2zLiftST_pslT s t hs hts⟩, fun φ ⟨hφS, hφT⟩ ↦ ?_⟩
  refine MonoidHom.eq_of_eqOn_dense TauCeti.ModularGroup.closure_coe_S_coe_T ?_
  rintro _ (rfl | rfl); · rw [← pslS_def, hφS, psl2zLiftST_pslS]
  · rw [← pslT_def, hφT, psl2zLiftST_pslT]
end LiftST

private noncomputable def pslConjV : PSL(2, ℤ) →* PSL(2, ℤ) :=
  psl2zLiftST pslS pslT⁻¹ pslS_sq (by
    have h1 : pslT⁻¹ * pslS = MulAut.conj pslS ((pslT * pslS)⁻¹) := by
      rw [MulAut.conj_apply, mul_inv_rev, pslS_inv, ← mul_assoc, pslS_mul_self, one_mul]
    rw [h1, ← map_pow, inv_pow, pslT_mul_pslS_pow_three, inv_one, map_one])

private lemma toPGL_pslConjV (x : PSL(2, ℤ)) :
    toPGL (pslConjV x) = pglV * toPGL x * pglV⁻¹ := by
  suffices toPGL.comp pslConjV = (MulAut.conj pglV).toMonoidHom.comp toPGL from
    DFunLike.congr_fun this x
  refine MonoidHom.eq_of_eqOn_dense TauCeti.ModularGroup.closure_coe_S_coe_T ?_
  rintro _ (rfl | rfl)
  · change toPGL (pslConjV pslS) = pglV * pglS * pglV⁻¹
    rw [pslConjV, psl2zLiftST_pslS, toPGL_pslS, pglV_mul_pglS_mul_pglV_inv]
  · change toPGL (pslConjV pslT) = pglV * pglT * pglV⁻¹
    rw [pslConjV, psl2zLiftST_pslT, map_inv, toPGL_pslT, pglV_mul_pglT_mul_pglV_inv]

private lemma inv_eq_of_sq_eq_one {G : Type*} [Group G] {a : G} (ha : a ^ 2 = 1) : a⁻¹ = a :=
  inv_eq_of_mul_eq_one_right (by rwa [← sq])

private lemma conj_eq_inv_of_mul_sq_eq_one {G : Type*} [Group G] {a v : G}
    (hv : v ^ 2 = 1) (hav : (a * v) ^ 2 = 1) : v * a * v⁻¹ = a⁻¹ := by
  rw [inv_eq_of_sq_eq_one hv, mul_assoc, ← inv_eq_of_sq_eq_one hav, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel, one_mul]

private lemma apply_pslConjV_eq_conj {G : Type*} [Group G] (φ₀ : PSL(2, ℤ) →* G) (v : G)
    (hv : v ^ 2 = 1) (htv : (φ₀ pslT * v) ^ 2 = 1) (hsv : (φ₀ pslS * v) ^ 2 = 1)
    (x : PSL(2, ℤ)) : φ₀ (pslConjV x) = v * φ₀ x * v⁻¹ := by
  suffices φ₀.comp pslConjV = (MulAut.conj v).toMonoidHom.comp φ₀ from DFunLike.congr_fun this x
  refine MonoidHom.eq_of_eqOn_dense TauCeti.ModularGroup.closure_coe_S_coe_T ?_
  rintro _ (rfl | rfl)
  · change φ₀ (pslConjV pslS) = v * φ₀ pslS * v⁻¹
    rw [pslConjV, psl2zLiftST_pslS, conj_eq_inv_of_mul_sq_eq_one hv hsv, ← map_inv, pslS_inv]
  · change φ₀ (pslConjV pslT) = v * φ₀ pslT * v⁻¹
    rw [pslConjV, psl2zLiftST_pslT, map_inv, conj_eq_inv_of_mul_sq_eq_one hv htv]

private noncomputable def pgl2zExtendFun {G : Type*} [Group G] (φ₀ : PSL(2, ℤ) →* G) (v : G)
    (g : PGL(2, ℤ)) : G := by
  classical
  exact if h : detClass g = 1 then φ₀ (existsUnique_psl_of_detClass_eq_one h).choose
    else φ₀ (existsUnique_psl_mul_pglV_of_detClass_ne_one h).choose * v

private lemma pgl2zExtendFun_toPGL {G : Type*} [Group G] (φ₀ : PSL(2, ℤ) →* G) (v : G)
    (x : PSL(2, ℤ)) : pgl2zExtendFun φ₀ v (toPGL x) = φ₀ x := by
  classical
  rw [pgl2zExtendFun]; split_ifs with h
  · exact congrArg φ₀ (toPGL_injective (existsUnique_psl_of_detClass_eq_one h).choose_spec.1)
  · exact (h (detClass_toPGL x)).elim

private lemma pgl2zExtendFun_toPGL_mul_pglV {G : Type*} [Group G] (φ₀ : PSL(2, ℤ) →* G) (v : G)
    (x : PSL(2, ℤ)) : pgl2zExtendFun φ₀ v (toPGL x * pglV) = φ₀ x * v := by
  classical
  have hd : detClass (toPGL x * pglV) ≠ 1 := by
    rw [map_mul, detClass_toPGL, one_mul]; exact detClass_pglV_ne_one
  rw [pgl2zExtendFun]; split_ifs with h
  · exact (hd h).elim
  · exact congrArg (fun u ↦ φ₀ u * v) (toPGL_injective (mul_right_cancel
      (existsUnique_psl_mul_pglV_of_detClass_ne_one h).choose_spec.1))

section Extend
variable {G : Type*} [Group G] (φ₀ : PSL(2, ℤ) →* G) (v : G)
  (hv : v ^ 2 = 1) (htv : (φ₀ pslT * v) ^ 2 = 1) (hsv : (φ₀ pslS * v) ^ 2 = 1)

/-- Unique extension of `φ₀ : PSL(2, ℤ) →* G` to `PGL(2, ℤ) →* G` sending `pglV ↦ v`. -/
noncomputable def pgl2zExtend : PGL(2, ℤ) →* G where
  toFun := pgl2zExtendFun φ₀ v
  map_one' := by
    rw [show (1 : PGL(2, ℤ)) = toPGL 1 from (map_one _).symm, pgl2zExtendFun_toPGL, map_one]
  map_mul' g₁ g₂ := by
    have hv_inv : v⁻¹ = v := inv_eq_of_sq_eq_one hv
    have hv_mul : v * v = 1 := by rwa [← sq]
    rcases existsUnique_psl_coset_pglV g₁ with ⟨_, x₁, rfl, _⟩ | ⟨_, x₁, rfl, _⟩ <;>
      rcases existsUnique_psl_coset_pglV g₂ with ⟨_, x₂, rfl, _⟩ | ⟨_, x₂, rfl, _⟩
    · rw [← map_mul, pgl2zExtendFun_toPGL, pgl2zExtendFun_toPGL, pgl2zExtendFun_toPGL, map_mul]
    · rw [← mul_assoc, ← map_mul, pgl2zExtendFun_toPGL_mul_pglV, pgl2zExtendFun_toPGL,
        pgl2zExtendFun_toPGL_mul_pglV, map_mul, mul_assoc]
    · have hmul : toPGL x₁ * pglV * toPGL x₂ = toPGL (x₁ * pslConjV x₂) * pglV := by
        calc
          toPGL x₁ * pglV * toPGL x₂ = toPGL x₁ * (pglV * toPGL x₂ * pglV⁻¹) * pglV := by
            rw [pglV_inv]; simp only [mul_assoc, pglV_mul_self, mul_one]
          _ = toPGL (x₁ * pslConjV x₂) * pglV := by rw [← toPGL_pslConjV, ← map_mul]
      rw [hmul, pgl2zExtendFun_toPGL_mul_pglV, pgl2zExtendFun_toPGL_mul_pglV, pgl2zExtendFun_toPGL,
        map_mul, apply_pslConjV_eq_conj φ₀ v hv htv hsv x₂, hv_inv]
      simp only [mul_assoc, hv_mul, mul_one]
    · have hmul : toPGL x₁ * pglV * (toPGL x₂ * pglV) = toPGL (x₁ * pslConjV x₂) := by
        rw [map_mul, toPGL_pslConjV, pglV_inv]; simp only [mul_assoc]
      rw [hmul, pgl2zExtendFun_toPGL, pgl2zExtendFun_toPGL_mul_pglV, pgl2zExtendFun_toPGL_mul_pglV,
        map_mul, apply_pslConjV_eq_conj φ₀ v hv htv hsv x₂, hv_inv]
      simp only [mul_assoc]

@[simp, grind =] theorem pgl2zExtend_toPGL (x : PSL(2, ℤ)) :
    pgl2zExtend φ₀ v hv htv hsv (toPGL x) = φ₀ x := pgl2zExtendFun_toPGL φ₀ v x
/-- Composing `ModularGroup.pgl2zExtend` with `toPGL` recovers `φ₀`. -/
@[simp] theorem pgl2zExtend_comp_toPGL : (pgl2zExtend φ₀ v hv htv hsv).comp toPGL = φ₀ := by
  ext x; exact pgl2zExtend_toPGL φ₀ v hv htv hsv x
@[simp, grind =] theorem pgl2zExtend_pglV : pgl2zExtend φ₀ v hv htv hsv pglV = v := by
  change pgl2zExtendFun φ₀ v pglV = v
  rw [show pglV = toPGL 1 * pglV by rw [map_one, one_mul], pgl2zExtendFun_toPGL_mul_pglV, map_one,
    one_mul]
@[simp, grind =] theorem pgl2zExtend_pglS : pgl2zExtend φ₀ v hv htv hsv pglS = φ₀ pslS :=
  pgl2zExtend_toPGL φ₀ v hv htv hsv pslS
@[simp, grind =] theorem pgl2zExtend_pglT : pgl2zExtend φ₀ v hv htv hsv pglT = φ₀ pslT :=
  pgl2zExtend_toPGL φ₀ v hv htv hsv pslT
@[simp, grind =] theorem pgl2zExtend_pglL : pgl2zExtend φ₀ v hv htv hsv pglL = φ₀ pslL :=
  pgl2zExtend_toPGL φ₀ v hv htv hsv pslL
@[simp, grind =] theorem pgl2zExtend_pglU : pgl2zExtend φ₀ v hv htv hsv pglU = φ₀ pslS * v := by
  rw [show pglU = pglS * pglV by rw [pglS_eq_pglU_mul_pglV, mul_assoc, pglV_mul_self, mul_one],
    map_mul, pgl2zExtend_pglS, pgl2zExtend_pglV]
@[simp, grind =] theorem pgl2zExtend_pglK : pgl2zExtend φ₀ v hv htv hsv pglK = φ₀ pslT * v := by
  rw [show pglK = pglT * pglV by rw [pglT_eq_pglK_mul_pglV, mul_assoc, pglV_mul_self, mul_one],
    map_mul, pgl2zExtend_pglT, pgl2zExtend_pglV]
end Extend

/-- Necessary and sufficient compatibility conditions and uniqueness for extending
`φ₀ : PSL(2, ℤ) →* G` to `PGL(2, ℤ)` with `pglV ↦ v`. -/
theorem existsUnique_monoidHom_pgl2z_extending {G : Type*} [Group G] (φ₀ : PSL(2, ℤ) →* G)
    (v : G) :
    ((∃ φ : PGL(2, ℤ) →* G, φ.comp toPGL = φ₀ ∧ φ pglV = v) ↔
      v ^ 2 = 1 ∧ (φ₀ pslT * v) ^ 2 = 1 ∧ (φ₀ pslS * v) ^ 2 = 1) ∧
    (v ^ 2 = 1 → (φ₀ pslT * v) ^ 2 = 1 → (φ₀ pslS * v) ^ 2 = 1 →
      ∃! φ : PGL(2, ℤ) →* G, φ.comp toPGL = φ₀ ∧ φ pglV = v) := by
  refine ⟨⟨?_, fun ⟨hv, htv, hsv⟩ ↦ ⟨pgl2zExtend φ₀ v hv htv hsv,
    pgl2zExtend_comp_toPGL φ₀ v hv htv hsv, pgl2zExtend_pglV φ₀ v hv htv hsv⟩⟩,
    fun hv htv hsv ↦ ⟨pgl2zExtend φ₀ v hv htv hsv,
      ⟨pgl2zExtend_comp_toPGL φ₀ v hv htv hsv, pgl2zExtend_pglV φ₀ v hv htv hsv⟩,
      fun φ ⟨hcomp, hV⟩ ↦ ?_⟩⟩
  · rintro ⟨φ, rfl, rfl⟩
    refine ⟨by rw [← map_pow, pglV_sq, map_one], ?_, ?_⟩
    · rw [MonoidHom.comp_apply, toPGL_pslT, ← map_mul, ← map_pow, pglT_mul_pglV_sq, map_one]
    · rw [MonoidHom.comp_apply, toPGL_pslS, ← map_mul, ← map_pow, pglS_mul_pglV_sq, map_one]
  · ext g; rcases existsUnique_psl_coset_pglV g with ⟨_, x, rfl, _⟩ | ⟨_, x, rfl, _⟩
    · rw [pgl2zExtend_toPGL, ← hcomp, MonoidHom.comp_apply]
    · rw [map_mul, map_mul, pgl2zExtend_toPGL, pgl2zExtend_pglV, ← hcomp, MonoidHom.comp_apply, hV]

section LiftUVK
variable {G : Type*} [Group G] (u v k : G)
  (hu : u ^ 2 = 1) (hv : v ^ 2 = 1) (hk : k ^ 2 = 1) (huv : (u * v) ^ 2 = 1) (hku : (k * u) ^ 3 = 1)

/-- Universal lift `PGL(2, ℤ) →* G` sending `pglU ↦ u`, `pglV ↦ v`, `pglK ↦ k`. -/
noncomputable def pgl2zLiftUVK : PGL(2, ℤ) →* G :=
  have hvu : v * u = u * v := by
    rw [← inv_eq_of_sq_eq_one huv, mul_inv_rev, inv_eq_of_sq_eq_one hv, inv_eq_of_sq_eq_one hu]
  have hts : (k * v * (u * v)) ^ 3 = 1 := by
    rwa [show k * v * (u * v) = k * u by
      calc
        k * v * (u * v) = k * (v * u) * v := by simp only [mul_assoc]
        _ = k * u * (v ^ 2) := by rw [hvu, sq]; simp only [mul_assoc]
        _ = k * u := by rw [hv, mul_one]]
  pgl2zExtend (psl2zLiftST (u * v) (k * v) huv hts) v hv
    (by rw [psl2zLiftST_pslT, mul_assoc, ← sq, hv, mul_one, hk])
    (by rw [psl2zLiftST_pslS, mul_assoc, ← sq, hv, mul_one, hu])

@[simp, grind =] theorem pgl2zLiftUVK_pglU : pgl2zLiftUVK u v k hu hv hk huv hku pglU = u := by
  rw [pgl2zLiftUVK, pgl2zExtend_pglU, psl2zLiftST_pslS, mul_assoc, ← sq, hv, mul_one]
@[simp, grind =] theorem pgl2zLiftUVK_pglV : pgl2zLiftUVK u v k hu hv hk huv hku pglV = v := by
  rw [pgl2zLiftUVK, pgl2zExtend_pglV]
@[simp, grind =] theorem pgl2zLiftUVK_pglK : pgl2zLiftUVK u v k hu hv hk huv hku pglK = k := by
  rw [pgl2zLiftUVK, pgl2zExtend_pglK, psl2zLiftST_pslT, mul_assoc, ← sq, hv, mul_one]
@[simp, grind =] theorem pgl2zLiftUVK_pglS : pgl2zLiftUVK u v k hu hv hk huv hku pglS = u * v := by
  rw [pglS_eq_pglU_mul_pglV, map_mul, pgl2zLiftUVK_pglU, pgl2zLiftUVK_pglV]
@[simp, grind =] theorem pgl2zLiftUVK_pglT : pgl2zLiftUVK u v k hu hv hk huv hku pglT = k * v := by
  rw [pglT_eq_pglK_mul_pglV, map_mul, pgl2zLiftUVK_pglK, pgl2zLiftUVK_pglV]
@[simp, grind =] theorem pgl2zLiftUVK_pglL : pgl2zLiftUVK u v k hu hv hk huv hku pglL = k * u := by
  rw [pglL_eq_pglK_mul_pglU, map_mul, pgl2zLiftUVK_pglK, pgl2zLiftUVK_pglU]

include hu hv hk huv hku in
/-- Universal property of `PGL(2, ℤ)` on `(pglU, pglV, pglK)`. -/
theorem existsUnique_monoidHom_pgl2z_of_U_V_K :
    ∃! φ : PGL(2, ℤ) →* G, φ pglU = u ∧ φ pglV = v ∧ φ pglK = k := by
  refine ⟨pgl2zLiftUVK u v k hu hv hk huv hku,
    ⟨pgl2zLiftUVK_pglU u v k hu hv hk huv hku,
     pgl2zLiftUVK_pglV u v k hu hv hk huv hku,
     pgl2zLiftUVK_pglK u v k hu hv hk huv hku⟩, fun φ ⟨hφU, hφV, hφK⟩ ↦ ?_⟩
  refine MonoidHom.eq_of_eqOn_dense closure_pglU_pglV_pglK ?_
  rintro _ (rfl | rfl | rfl) <;> simp [hφU, hφV, hφK]
end LiftUVK

/-! ### Canonical embedding `PGL(2, ℤ) →* PGL(2, ℚ)` -/

/-- Canonical group homomorphism `PGL(2, ℤ) →* PGL(2, ℚ)` induced by `Int.castRingHom ℚ`. -/
def pgl2zToPGL2Q : PGL(2, ℤ) →* PGL(2, ℚ) :=
  Matrix.ProjGenLinGroup.map (n := Fin 2) (Int.castRingHom ℚ)
/-- Explicit definition of `ModularGroup.pgl2zToPGL2Q`. -/
theorem pgl2zToPGL2Q_def :
    pgl2zToPGL2Q = Matrix.ProjGenLinGroup.map (n := Fin 2) (Int.castRingHom ℚ) := by rfl
@[simp, grind =] theorem pgl2zToPGL2Q_mk (g : GL (Fin 2) ℤ) :
    pgl2zToPGL2Q (Matrix.ProjGenLinGroup.mk g) =
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ) g) := by rfl

/-- The canonical homomorphism `pgl2zToPGL2Q : PGL(2, ℤ) →* PGL(2, ℚ)` is injective. -/
theorem pgl2zToPGL2Q_injective : Function.Injective pgl2zToPGL2Q := by
  rw [injective_iff_map_eq_one]; intro x hx
  induction x using Matrix.ProjGenLinGroup.induction_on with | mk g =>
    rw [pgl2zToPGL2Q_mk, Matrix.ProjGenLinGroup.mk_eq_one,
      Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range] at hx
    obtain ⟨q, hq⟩ := hx
    have hentry (i j : Fin 2) :
        ((g : Matrix (Fin 2) (Fin 2) ℤ) i j : ℚ) = (Matrix.scalar (Fin 2) (q : ℚ)) i j :=
      (congrArg (fun M : GL (Fin 2) ℚ ↦ (M : Matrix (Fin 2) (Fin 2) ℚ) i j) hq).symm
    have h01 : (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 :=
      Int.cast_eq_zero.mp ((hentry 0 1).trans (by simp [Matrix.scalar_apply]))
    have h10 : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 :=
      Int.cast_eq_zero.mp ((hentry 1 0).trans (by simp [Matrix.scalar_apply]))
    have hdiag : (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 :=
      Int.cast_injective (((hentry 0 0).trans (by simp [Matrix.scalar_apply]) :
        ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℚ) = q).trans
        ((hentry 1 1).trans (by simp [Matrix.scalar_apply]) :
          ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℚ) = q).symm)
    set a : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 with ha_def
    have hdet : a * a = (g.det : ℤ) := by
      rw [show (g.det : ℤ) = (g : Matrix (Fin 2) (Fin 2) ℤ).det by simp, Matrix.det_fin_two,
        h01, h10, ← hdiag, ← ha_def]; ring
    have hsq : a * a = 1 := by
      have hnn := mul_self_nonneg a
      rcases Int.units_eq_one_or g.det with h1 | hneg1
      · rwa [h1, Units.val_one] at hdet
      · rw [hneg1, Units.val_neg, Units.val_one] at hdet; linarith
    rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar,
      MonoidHom.mem_range]
    refine ⟨⟨a, a, hsq, hsq⟩, Units.ext ?_⟩
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, ← hdiag, ← ha_def]

end ModularGroup

namespace OnePoint
open Matrix.ProjectiveSpecialLinearGroup (toPGL toPGL_injective)

/-- Canonical Möbius action of `PGL(2, ℤ)` on `OnePoint ℚ` along `ModularGroup.pgl2zToPGL2Q`. -/
scoped instance instMulActionPGL2ZOnePointRat : MulAction PGL(2, ℤ) (OnePoint ℚ) :=
  MulAction.compHom (OnePoint ℚ) ModularGroup.pgl2zToPGL2Q
/-- Canonical Möbius action of `PSL(2, ℤ)` on `OnePoint ℚ` through `PGL(2, ℤ)`. -/
scoped instance instMulActionPSL2ZOnePointRat : MulAction PSL(2, ℤ) (OnePoint ℚ) :=
  MulAction.compHom (OnePoint ℚ) (ModularGroup.pgl2zToPGL2Q.comp toPGL)
/-- Canonical projective action of `PGL(2, ℤ)` on `ℙ ℚ (Fin 2 → ℚ)`. -/
scoped instance instMulActionPGL2ZProjRat : MulAction PGL(2, ℤ) (ℙ ℚ (Fin 2 → ℚ)) :=
  MulAction.compHom (ℙ ℚ (Fin 2 → ℚ)) ModularGroup.pgl2zToPGL2Q
/-- Canonical projective action of `PSL(2, ℤ)` on `ℙ ℚ (Fin 2 → ℚ)`. -/
scoped instance instMulActionPSL2ZProjRat : MulAction PSL(2, ℤ) (ℙ ℚ (Fin 2 → ℚ)) :=
  MulAction.compHom (ℙ ℚ (Fin 2 → ℚ)) (ModularGroup.pgl2zToPGL2Q.comp toPGL)
/-- Explicit definition of the `PGL(2, ℤ)` action on `OnePoint ℚ`. -/
theorem pgl2z_smul_def (g : PGL(2, ℤ)) (x : OnePoint ℚ) :
    g • x = ModularGroup.pgl2zToPGL2Q g • x := by rfl
/-- Compatibility of the `PSL(2, ℤ)` and `PGL(2, ℤ)` actions on `OnePoint ℚ`. -/
@[simp, grind =] theorem toPGL_psl2z_smul (g : PSL(2, ℤ)) (x : OnePoint ℚ) :
    toPGL g • x = g • x := by rfl
/-- The action of `PGL(2, ℤ)` on `OnePoint ℚ` is faithful. -/
scoped instance instFaithfulSMulPGL2ZOnePointRat : FaithfulSMul PGL(2, ℤ) (OnePoint ℚ) where
  eq_of_smul_eq_smul h :=
    ModularGroup.pgl2zToPGL2Q_injective (eq_of_smul_eq_smul (α := OnePoint ℚ) h)
/-- The action of `PSL(2, ℤ)` on `OnePoint ℚ` is faithful. -/
scoped instance instFaithfulSMulPSL2ZOnePointRat : FaithfulSMul PSL(2, ℤ) (OnePoint ℚ) where
  eq_of_smul_eq_smul h :=
    toPGL_injective (eq_of_smul_eq_smul (α := OnePoint ℚ) fun x ↦ by simpa using h x)

private lemma equivProjectivization_pgl_smul {K : Type*} [Field K] [DecidableEq K]
    (g : PGL(2, K)) (x : OnePoint K) :
    equivProjectivization K (g • x) = g • equivProjectivization K x := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
    rw [pglMk_smul, equivProjectivization_smul]; generalize equivProjectivization K x = p
    induction p using Projectivization.ind with | h v hv => rfl

/-- Equivariance of `OnePoint.equivProjectivization ℚ` for the `PGL(2, ℤ)` action. -/
theorem equivProjectivization_pgl2z_smul (g : PGL(2, ℤ)) (x : OnePoint ℚ) :
    equivProjectivization ℚ (g • x) = g • equivProjectivization ℚ x :=
  equivProjectivization_pgl_smul (ModularGroup.pgl2zToPGL2Q g) x
/-- Equivariance of `OnePoint.equivProjectivization ℚ` for the `PSL(2, ℤ)` action. -/
theorem equivProjectivization_psl2z_smul (g : PSL(2, ℤ)) (x : OnePoint ℚ) :
    equivProjectivization ℚ (g • x) = g • equivProjectivization ℚ x :=
  equivProjectivization_pgl_smul (ModularGroup.pgl2zToPGL2Q (toPGL g)) x

end OnePoint

namespace ModularGroup

open scoped Papers.arxiv_2509_06036.OnePoint Papers.arxiv_2509_06036.ModularGroup

/-! ### Möbius evaluations, transitivity, and point stabilizers on `OnePoint ℚ` -/

private lemma pglMk_int_smul_infty (g : GL (Fin 2) ℤ) :
    Matrix.ProjGenLinGroup.mk g • (∞ : OnePoint ℚ) =
      if ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℚ) = 0 then ∞
      else ↑(((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℚ) /
        ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℚ)) := by
  rw [OnePoint.pgl2z_smul_def, pgl2zToPGL2Q_mk, OnePoint.pglMk_smul, OnePoint.smul_infty_eq_ite]
  rfl

private lemma pglMk_int_smul_coe (g : GL (Fin 2) ℤ) (x : ℚ) :
    Matrix.ProjGenLinGroup.mk g • (x : OnePoint ℚ) =
      if ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℚ) * x +
          ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℚ) = 0 then ∞
      else ↑((((g : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℚ) * x +
          ((g : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℚ)) /
        (((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℚ) * x +
          ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℚ))) := by
  rw [OnePoint.pgl2z_smul_def, pgl2zToPGL2Q_mk, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  rfl

private lemma pslMk_int_smul_eq_mapGL (A : SL(2, ℤ)) (x : OnePoint ℚ) :
    (A : PSL(2, ℤ)) • x = Matrix.SpecialLinearGroup.mapGL ℚ A • x := by
  rw [← OnePoint.toPGL_psl2z_smul, toPGL_mk, OnePoint.pgl2z_smul_def, pgl2zToPGL2Q_mk,
    OnePoint.pglMk_smul]; congr 1; ext i j; rfl

@[simp, grind =] theorem pglS_smul (x : OnePoint ℚ) : pglS • x = pslS • x :=
  OnePoint.toPGL_psl2z_smul pslS x
@[simp, grind =] theorem pglT_smul (x : OnePoint ℚ) : pglT • x = pslT • x :=
  OnePoint.toPGL_psl2z_smul pslT x
@[simp, grind =] theorem pglL_smul (x : OnePoint ℚ) : pglL • x = pslL • x :=
  OnePoint.toPGL_psl2z_smul pslL x
@[simp, grind =] theorem pglU_smul_infty : pglU • (∞ : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
  rw [pglU_def, pglMk_int_smul_infty, coe_glU]; norm_num
@[simp, grind =] theorem pglU_smul_zero : pglU • ((0 : ℚ) : OnePoint ℚ) = ∞ := by
  rw [pglU_def, pglMk_int_smul_coe, coe_glU]; norm_num
@[simp, grind =] theorem pglU_smul_coe {x : ℚ} (hx : x ≠ 0) :
    pglU • (x : OnePoint ℚ) = ((x⁻¹ : ℚ) : OnePoint ℚ) := by
  rw [pglU_def, pglMk_int_smul_coe, coe_glU]; simp [hx]
/-- The involution `pglU` fixes `1 : OnePoint ℚ`. -/
theorem pglU_smul_one : pglU • ((1 : ℚ) : OnePoint ℚ) = ((1 : ℚ) : OnePoint ℚ) := by simp
@[simp, grind =] theorem pglV_smul_infty : pglV • (∞ : OnePoint ℚ) = ∞ := by
  rw [pglV_def, pglMk_int_smul_infty, coe_glV]; norm_num
@[simp, grind =] theorem pglV_smul_coe (x : ℚ) :
    pglV • (x : OnePoint ℚ) = ((-x : ℚ) : OnePoint ℚ) := by
  rw [pglV_def, pglMk_int_smul_coe, coe_glV]; simp
@[simp, grind =] theorem pglK_smul_infty : pglK • (∞ : OnePoint ℚ) = ∞ := by
  rw [pglK_def, pglMk_int_smul_infty, coe_glK]; norm_num
@[simp, grind =] theorem pglK_smul_coe (x : ℚ) :
    pglK • (x : OnePoint ℚ) = ((1 - x : ℚ) : OnePoint ℚ) := by
  rw [pglK_def, pglMk_int_smul_coe, coe_glK]; simp [sub_eq_neg_add]
@[simp, grind =] theorem pslT_smul_infty : pslT • (∞ : OnePoint ℚ) = ∞ := by
  rw [← pglT_smul, pglT_eq_pglK_mul_pglV, mul_smul, pglV_smul_infty, pglK_smul_infty]
@[simp, grind =] theorem pslT_smul_coe (x : ℚ) :
    pslT • (x : OnePoint ℚ) = ((1 + x : ℚ) : OnePoint ℚ) := by
  rw [← pglT_smul, pglT_eq_pglK_mul_pglV, mul_smul, pglV_smul_coe, pglK_smul_coe, sub_neg_eq_add]
@[simp, grind =] theorem pslS_smul_infty : pslS • (∞ : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by
  rw [← pglS_smul, pglS_eq_pglU_mul_pglV, mul_smul, pglV_smul_infty, pglU_smul_infty]
@[simp, grind =] theorem pslS_smul_zero : pslS • ((0 : ℚ) : OnePoint ℚ) = ∞ := by
  rw [← pglS_smul, pglS_eq_pglU_mul_pglV, mul_smul, pglV_smul_coe, neg_zero, pglU_smul_zero]
@[simp, grind =] theorem pslS_smul_coe {x : ℚ} (hx : x ≠ 0) :
    pslS • (x : OnePoint ℚ) = ((-x⁻¹ : ℚ) : OnePoint ℚ) := by
  rw [← pglS_smul, pglS_eq_pglU_mul_pglV, mul_smul, pglV_smul_coe,
    pglU_smul_coe (neg_ne_zero.mpr hx), inv_neg]
@[simp, grind =] theorem pslL_smul_infty : pslL • (∞ : OnePoint ℚ) = ((1 : ℚ) : OnePoint ℚ) := by
  rw [pslL_eq_pslT_mul_pslS, mul_smul, pslS_smul_infty, pslT_smul_coe, add_zero]
@[simp, grind =] theorem pslL_smul_zero : pslL • ((0 : ℚ) : OnePoint ℚ) = ∞ := by
  rw [pslL_eq_pslT_mul_pslS, mul_smul, pslS_smul_zero, pslT_smul_infty]
@[simp, grind =] theorem pslL_smul_coe {x : ℚ} (hx : x ≠ 0) :
    pslL • (x : OnePoint ℚ) = ((1 - x⁻¹ : ℚ) : OnePoint ℚ) := by
  rw [pslL_eq_pslT_mul_pslS, mul_smul, pslS_smul_coe hx, pslT_smul_coe, sub_eq_add_neg]
/-- The order-three element `pslL` sends `1` to `0` on `OnePoint ℚ`. -/
theorem pslL_smul_one : pslL • ((1 : ℚ) : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by simp

/-- The modular group `PSL(2, ℤ)` acts transitively on `OnePoint ℚ`. -/
instance instIsPretransitivePSL2ZOnePointRat :
    MulAction.IsPretransitive PSL(2, ℤ) (OnePoint ℚ) where
  exists_smul_eq x y := by
    obtain ⟨gx, hgx⟩ := OnePoint.exists_mem_SL2 ℤ x
    obtain ⟨gy, hgy⟩ := OnePoint.exists_mem_SL2 ℤ y
    exact ⟨(gy : PSL(2, ℤ)) * (gx : PSL(2, ℤ))⁻¹, by
      rw [← (pslMk_int_smul_eq_mapGL gx ∞).trans hgx, ← (pslMk_int_smul_eq_mapGL gy ∞).trans hgy,
        mul_smul, inv_smul_smul]⟩

/-- The extended modular group `PGL(2, ℤ)` acts transitively on `OnePoint ℚ`. -/
instance instIsPretransitivePGL2ZOnePointRat :
    MulAction.IsPretransitive PGL(2, ℤ) (OnePoint ℚ) where
  exists_smul_eq x y := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq PSL(2, ℤ) x y
    exact ⟨toPGL g, by rwa [OnePoint.toPGL_psl2z_smul]⟩

/-- The stabilizer of `∞ : OnePoint ℚ` in `PSL(2, ℤ)` is the cyclic subgroup generated by `pslT`. -/
theorem stabilizer_psl2z_infty :
    MulAction.stabilizer PSL(2, ℤ) (∞ : OnePoint ℚ) = Subgroup.zpowers pslT := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr pslT_smul_infty)
  intro g hg; induction g using QuotientGroup.induction_on with | H A =>
    rw [MulAction.mem_stabilizer_iff, pslMk_int_smul_eq_mapGL,
      OnePoint.smul_infty_eq_self_iff] at hg
    have h10 : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by simpa using hg
    have hdet : (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
      have hd := A.det_coe; rw [Matrix.det_fin_two, h10] at hd; linarith
    rw [Subgroup.mem_zpowers_iff]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨h00, h11⟩ | ⟨h00, h11⟩
    · refine ⟨(A : Matrix (Fin 2) (Fin 2) ℤ) 0 1, ?_⟩
      rw [pslT_def, ← QuotientGroup.mk_zpow]; refine congrArg _ (Subtype.ext ?_)
      ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, h00, h10, h11]
    · refine ⟨-(A : Matrix (Fin 2) (Fin 2) ℤ) 0 1, ?_⟩
      rw [pslT_def, ← QuotientGroup.mk_zpow, ← Matrix.ProjectiveSpecialLinearGroup.mk_neg]
      refine congrArg _ (Subtype.ext ?_)
      ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, h00, h10, h11]

/-- Parabolic generator `A = T * S * T * S * T⁻¹` of `Stab_{PSL(2, ℤ)}(1)`. -/
def pslStabOneGen : PSL(2, ℤ) := pslT * pslS * pslT * pslS * pslT⁻¹
/-- Explicit definition of `ModularGroup.pslStabOneGen`. -/
theorem pslStabOneGen_def : pslStabOneGen = pslT * pslS * pslT * pslS * pslT⁻¹ := by rfl
/-- Conjugate form `A = L * T * L⁻¹` of `ModularGroup.pslStabOneGen`. -/
theorem pslStabOneGen_eq_conj : pslStabOneGen = pslL * pslT * pslL⁻¹ := by
  rw [pslStabOneGen_def, pslL_eq_pslT_mul_pslS, mul_inv_rev, pslS_inv]; simp only [mul_assoc]
/-- Integer powers of `ModularGroup.pslStabOneGen` satisfy `A ^ n = T * S * T ^ n * S * T⁻¹`. -/
theorem pslStabOneGen_zpow (n : ℤ) :
    pslStabOneGen ^ n = pslT * pslS * pslT ^ n * pslS * pslT⁻¹ := by
  rw [pslStabOneGen_eq_conj, show pslL * pslT * pslL⁻¹ = MulAut.conj pslL pslT from rfl,
    ← map_zpow, MulAut.conj_apply, pslL_eq_pslT_mul_pslS, mul_inv_rev, pslS_inv]
  simp only [mul_assoc]
/-- The family `{T * S * T ^ n * S * T⁻¹ | n : ℤ}` equals `Subgroup.zpowers pslStabOneGen`. -/
theorem range_conj_pslT_zpow :
    Set.range (fun n : ℤ ↦ pslT * pslS * pslT ^ n * pslS * pslT⁻¹) =
      (Subgroup.zpowers pslStabOneGen : Set PSL(2, ℤ)) := by
  ext g; simp only [Set.mem_range, SetLike.mem_coe, Subgroup.mem_zpowers_iff, pslStabOneGen_zpow]

/-- The stabilizer of `1 : OnePoint ℚ` in `PSL(2, ℤ)` is generated by `pslStabOneGen`. -/
theorem stabilizer_psl2z_one :
    MulAction.stabilizer PSL(2, ℤ) ((1 : ℚ) : OnePoint ℚ) = Subgroup.zpowers pslStabOneGen := by
  ext g; rw [MulAction.mem_stabilizer_iff, ← pslL_smul_infty]
  have hconj : g • (pslL • (∞ : OnePoint ℚ)) = pslL • (∞ : OnePoint ℚ) ↔
      (pslL⁻¹ * g * pslL) ∈ MulAction.stabilizer PSL(2, ℤ) (∞ : OnePoint ℚ) := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
  rw [hconj, stabilizer_psl2z_infty, Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
    rw [pslStabOneGen_eq_conj, show pslL * pslT * pslL⁻¹ = MulAut.conj pslL pslT from rfl,
      ← map_zpow, MulAut.conj_apply, hn]; group
  · rintro ⟨n, rfl⟩; refine ⟨n, ?_⟩
    rw [pslStabOneGen_eq_conj, show pslL * pslT * pslL⁻¹ = MulAut.conj pslL pslT from rfl,
      ← map_zpow, MulAut.conj_apply]; group

/-! ### Dyer's outer automorphism and the invariant subgroup `Γ` -/

private noncomputable def dyerEnd : PGL(2, ℤ) →* PGL(2, ℤ) :=
  pgl2zLiftUVK pglU (pglU * pglV) pglK pglU_sq pglU_mul_pglV_sq pglK_sq
    (by rw [← mul_assoc, pglU_mul_self, one_mul, pglV_sq]) pglK_mul_pglU_pow_three

private lemma dyerEnd_comp_self : dyerEnd.comp dyerEnd = MonoidHom.id (PGL(2, ℤ)) := by
  refine MonoidHom.eq_of_eqOn_dense closure_pglU_pglV_pglK ?_
  rintro _ (rfl | rfl | rfl) <;> simp [dyerEnd, ← mul_assoc]

/-- Dyer's involutive automorphism `α` of `PGL(2, ℤ)` sending `U ↦ U`, `K ↦ K`, and `V ↦ U * V`. -/
noncomputable def dyerAut : PGL(2, ℤ) ≃* PGL(2, ℤ) :=
  MonoidHom.toMulEquiv dyerEnd dyerEnd dyerEnd_comp_self dyerEnd_comp_self

@[simp, grind =] theorem dyerAut_pglU : dyerAut pglU = pglU := by simp [dyerAut, dyerEnd]
@[simp, grind =] theorem dyerAut_pglK : dyerAut pglK = pglK := by simp [dyerAut, dyerEnd]
@[simp, grind =] theorem dyerAut_pglV : dyerAut pglV = pglS := by
  simp [dyerAut, dyerEnd, pglS_eq_pglU_mul_pglV]
/-- Explicit product form `dyerAut pglV = pglU * pglV`. -/
theorem dyerAut_pglV_eq_pglU_mul_pglV : dyerAut pglV = pglU * pglV := by
  rw [dyerAut_pglV, pglS_eq_pglU_mul_pglV]
@[simp, grind =] theorem dyerAut_pglS : dyerAut pglS = pglV := by
  rw [pglS_eq_pglU_mul_pglV, map_mul, dyerAut_pglU, dyerAut_pglV, pglS_eq_pglU_mul_pglV,
    ← mul_assoc, pglU_mul_self, one_mul]
@[simp, grind =] theorem dyerAut_pglT : dyerAut pglT = pglT * pglU := by
  rw [pglT_eq_pglK_mul_pglV, map_mul, dyerAut_pglK, dyerAut_pglV_eq_pglU_mul_pglV,
    pglU_mul_pglV_comm, ← mul_assoc]
@[simp, grind =] theorem dyerAut_pglL : dyerAut pglL = pglL := by
  rw [pglL_eq_pglK_mul_pglU, map_mul, dyerAut_pglK, dyerAut_pglU]
@[simp, grind =] theorem dyerAut_symm : dyerAut.symm = dyerAut := by rfl
/-- Dyer's automorphism `dyerAut` is an involution on `PGL(2, ℤ)`. -/
theorem dyerAut_involutive : Function.Involutive dyerAut := fun g ↦
  DFunLike.congr_fun dyerEnd_comp_self g
@[simp, grind =] theorem dyerAut_dyerAut (g : PGL(2, ℤ)) : dyerAut (dyerAut g) = g :=
  dyerAut_involutive g

/-- Dyer's automorphism `dyerAut` is an outer automorphism of `PGL(2, ℤ)`. -/
theorem not_exists_conj_eq_dyerAut :
    ¬ ∃ c : PGL(2, ℤ), ∀ g : PGL(2, ℤ), dyerAut g = c * g * c⁻¹ := by
  rintro ⟨c, hc⟩
  have hS := congrArg detClass (hc pglS)
  rw [dyerAut_pglS, map_mul, map_mul, map_inv, ← toPGL_pslS, detClass_toPGL, mul_one,
    mul_inv_cancel] at hS
  exact detClass_pglV_ne_one hS

/-- Image of `PSL(2, ℤ)` under `dyerAut` inside `PGL(2, ℤ)`: `α(PSL(2, ℤ)) = ⟨L, V⟩`. -/
theorem map_dyerAut_range_toPGL :
    (toPGL (n := Fin 2) (R := ℤ)).range.map dyerAut.toMonoidHom =
      Subgroup.closure ({pglL, pglV} : Set PGL(2, ℤ)) := by
  have hrange : (toPGL (n := Fin 2) (R := ℤ)).range = Subgroup.closure {pglS, pglL} := by
    rw [show (toPGL (n := Fin 2) (R := ℤ)).range = (⊤ : Subgroup PSL(2, ℤ)).map toPGL by ext; simp,
      ← TauCeti.ModularGroup.closure_coe_S_coe_T_mul_coe_S, MonoidHom.map_closure,
      Set.image_pair, ← pslS_def, ← pslT_def, ← pslL_eq_pslT_mul_pslS, toPGL_pslS, toPGL_pslL]
  rw [hrange, MonoidHom.map_closure, Set.image_pair]
  simp only [MulEquiv.coe_toMonoidHom, dyerAut_pglS, dyerAut_pglL, Set.pair_comm pglV pglL]

/-- The subgroup `PSL(2, ℤ)` of `PGL(2, ℤ)` is not invariant under `dyerAut`. -/
theorem map_dyerAut_range_toPGL_ne :
    (toPGL (n := Fin 2) (R := ℤ)).range.map dyerAut.toMonoidHom ≠
      (toPGL (n := Fin 2) (R := ℤ)).range := by
  intro heq
  have hv : pglV ∈ (toPGL (n := Fin 2) (R := ℤ)).range := by
    rw [← heq, map_dyerAut_range_toPGL]; exact Subgroup.subset_closure (by simp)
  rw [← ker_detClass_eq_range_psl_toPGL, MonoidHom.mem_ker] at hv
  exact detClass_pglV_ne_one hv

/-- The `S`-word-length parity character `PSL(2, ℤ) →* Multiplicative (ZMod 2)`. -/
noncomputable def pslParityHom : PSL(2, ℤ) →* Multiplicative (ZMod 2) :=
  psl2zLift (Multiplicative.ofAdd (1 : ZMod 2)) 1 (by decide) (one_pow 3)
/-- Explicit definition of `ModularGroup.pslParityHom`. -/
theorem pslParityHom_def :
    pslParityHom = psl2zLift (Multiplicative.ofAdd (1 : ZMod 2)) 1 (by decide) (one_pow 3) := by rfl
@[simp, grind =] theorem pslParityHom_pslS :
    pslParityHom pslS = Multiplicative.ofAdd (1 : ZMod 2) := psl2zLift_coe_S _ _ _ _
@[simp, grind =] theorem pslParityHom_pslL : pslParityHom pslL = 1 := by
  rw [pslL_eq_pslT_mul_pslS]; exact psl2zLift_coe_T_mul_coe_S _ _ _ _
@[simp, grind =] theorem pslParityHom_pslT :
    pslParityHom pslT = Multiplicative.ofAdd (1 : ZMod 2) := by
  rw [show pslT = pslL * pslS by rw [pslL_eq_pslT_mul_pslS, mul_assoc, pslS_mul_self, mul_one],
    map_mul, pslParityHom_pslL, pslParityHom_pslS, one_mul]

/-- The index-two subgroup `Γ = ⟨L, S * L * S⟩` of `PSL(2, ℤ)`. -/
def dyerSubgroup : Subgroup PSL(2, ℤ) := Subgroup.closure {pslL, pslS * pslL * pslS}
/-- Explicit definition of `ModularGroup.dyerSubgroup`. -/
theorem dyerSubgroup_def : dyerSubgroup = Subgroup.closure {pslL, pslS * pslL * pslS} := by rfl
/-- The generator `pslL` belongs to `ModularGroup.dyerSubgroup`. -/
theorem pslL_mem_dyerSubgroup : pslL ∈ dyerSubgroup := Subgroup.subset_closure (by simp)
/-- The conjugate generator `pslS * pslL * pslS` belongs to `ModularGroup.dyerSubgroup`. -/
theorem conj_pslS_pslL_mem_dyerSubgroup : pslS * pslL * pslS ∈ dyerSubgroup :=
  Subgroup.subset_closure (by simp)
/-- The element `pslS * pslL ^ 2 * pslS` belongs to `ModularGroup.dyerSubgroup`. -/
theorem conj_pslS_pslL_sq_mem_dyerSubgroup : pslS * pslL ^ 2 * pslS ∈ dyerSubgroup := by
  have hsq : pslS * pslL ^ 2 * pslS = (pslS * pslL * pslS) ^ 2 := by
    rw [sq, sq]; calc
      pslS * (pslL * pslL) * pslS = pslS * pslL * (pslS * pslS) * pslL * pslS := by
        rw [pslS_mul_self, mul_one]; simp only [mul_assoc]
      _ = pslS * pslL * pslS * (pslS * pslL * pslS) := by simp only [mul_assoc]
  exact hsq ▸ pow_mem conj_pslS_pslL_mem_dyerSubgroup 2

private lemma conj_pslS_mem_dyerSubgroup {h : PSL(2, ℤ)} (hh : h ∈ dyerSubgroup) :
    pslS * h * pslS ∈ dyerSubgroup := by
  have hle : dyerSubgroup ≤ dyerSubgroup.comap (MulAut.conj pslS).toMonoidHom := by
    nth_rw 1 [dyerSubgroup_def]; rw [Subgroup.closure_le]; rintro _ (rfl | rfl)
    · change pslS * pslL * pslS⁻¹ ∈ dyerSubgroup
      rw [pslS_inv]; exact conj_pslS_pslL_mem_dyerSubgroup
    · change pslS * (pslS * pslL * pslS) * pslS⁻¹ ∈ dyerSubgroup
      rw [pslS_inv, ← mul_assoc, ← mul_assoc, pslS_mul_self, one_mul, mul_assoc, pslS_mul_self,
        mul_one]; exact pslL_mem_dyerSubgroup
  simpa [MulAut.conj_apply, pslS_inv] using hle hh

/-- Every element of `PSL(2, ℤ)` lies in `dyerSubgroup` or in `pslS • dyerSubgroup`. -/
theorem mem_dyerSubgroup_or_pslS_mul_mem (g : PSL(2, ℤ)) :
    g ∈ dyerSubgroup ∨ pslS * g ∈ dyerSubgroup := by
  have htop : g ∈ Subgroup.closure ({pslS, pslL} : Set PSL(2, ℤ)) := by
    rw [pslL_eq_pslT_mul_pslS, pslS_def, pslT_def,
      TauCeti.ModularGroup.closure_coe_S_coe_T_mul_coe_S]; trivial
  refine Subgroup.closure_induction ?_ (Or.inl (one_mem _)) ?_ ?_ htop
  · rintro _ (rfl | rfl)
    · exact Or.inr (by rw [pslS_mul_self]; exact one_mem _)
    · exact Or.inl pslL_mem_dyerSubgroup
  · intro x y _ _ hx hy; rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (mul_mem hx hy)
    · exact Or.inr ((by simp only [← mul_assoc, mul_assoc (pslS * x) pslS pslS, pslS_mul_self,
        mul_one] : pslS * (x * y) = (pslS * x * pslS) * (pslS * y)) ▸
        mul_mem (conj_pslS_mem_dyerSubgroup hx) hy)
    · exact Or.inr (by rw [← mul_assoc]; exact mul_mem hx hy)
    · have hx' : x * pslS ∈ dyerSubgroup := by
        simpa [← mul_assoc, pslS_mul_self] using conj_pslS_mem_dyerSubgroup hx
      exact Or.inl ((by simp only [mul_assoc, ← mul_assoc pslS pslS y, pslS_mul_self, one_mul] :
        x * y = (x * pslS) * (pslS * y)) ▸ mul_mem hx' hy)
  · intro x _ hx; rcases hx with hx | hx
    · exact Or.inl (inv_mem hx)
    · have hinv : x⁻¹ * pslS ∈ dyerSubgroup := by simpa [mul_inv_rev, pslS_inv] using inv_mem hx
      exact Or.inr (by simpa [mul_assoc, pslS_mul_self] using conj_pslS_mem_dyerSubgroup hinv)

/-- `ModularGroup.dyerSubgroup` is the kernel of `ModularGroup.pslParityHom`. -/
theorem dyerSubgroup_eq_ker_pslParityHom : dyerSubgroup = pslParityHom.ker := by
  have hle : dyerSubgroup ≤ pslParityHom.ker := by
    rw [dyerSubgroup_def, Subgroup.closure_le]; rintro _ (rfl | rfl)
    · exact pslParityHom_pslL
    · change pslParityHom (pslS * pslL * pslS) = 1
      rw [map_mul, map_mul, pslParityHom_pslS, pslParityHom_pslL, mul_one]; decide
  refine le_antisymm hle fun g hg ↦ (mem_dyerSubgroup_or_pslS_mul_mem g).resolve_right fun hSg ↦ ?_
  have h1 : pslParityHom (pslS * g) = 1 := hle hSg
  rw [map_mul, pslParityHom_pslS, MonoidHom.mem_ker.mp hg, mul_one] at h1; revert h1; decide

/-- `ModularGroup.dyerSubgroup` is a normal subgroup of `PSL(2, ℤ)`. -/
instance instNormalDyerSubgroup : dyerSubgroup.Normal := by
  rw [dyerSubgroup_eq_ker_pslParityHom]; infer_instance
/-- The inversion `pslS` does not belong to `ModularGroup.dyerSubgroup`. -/
theorem pslS_notMem_dyerSubgroup : pslS ∉ dyerSubgroup := by
  rw [dyerSubgroup_eq_ker_pslParityHom, MonoidHom.mem_ker, pslParityHom_pslS]; decide

/-- The subgroup `ModularGroup.dyerSubgroup` has index `2` in `PSL(2, ℤ)`. -/
theorem dyerSubgroup_index : dyerSubgroup.index = 2 := by
  rw [Subgroup.index_eq_two_iff]; refine ⟨pslS, fun b ↦ ?_⟩
  by_cases hb : b ∈ dyerSubgroup
  · exact Or.inr ⟨hb, fun hbs ↦ pslS_notMem_dyerSubgroup (by simpa using mul_mem (inv_mem hb) hbs)⟩
  · exact Or.inl ⟨by simpa [← mul_assoc, pslS_mul_self] using
      conj_pslS_mem_dyerSubgroup ((mem_dyerSubgroup_or_pslS_mul_mem b).resolve_left hb), hb⟩

/-- Product identity `L * (S * L * S) = T ^ 2` in `PSL(2, ℤ)`. -/
theorem pslL_mul_conj_pslS_pslL : pslL * (pslS * pslL * pslS) = pslT ^ 2 := by
  rw [pslL_eq_pslT_mul_pslS, sq]; calc
    pslT * pslS * (pslS * (pslT * pslS) * pslS) =
        pslT * (pslS * pslS) * pslT * (pslS * pslS) := by simp only [mul_assoc]
    _ = pslT * pslT := by rw [pslS_mul_self, mul_one, mul_one]

/-- The squared translation `pslT ^ 2` belongs to `ModularGroup.dyerSubgroup`. -/
theorem pslT_sq_mem_dyerSubgroup : pslT ^ 2 ∈ dyerSubgroup :=
  pslL_mul_conj_pslS_pslL ▸ mul_mem pslL_mem_dyerSubgroup conj_pslS_pslL_mem_dyerSubgroup

private lemma dyerAut_toPGL_conj_pslS_pslL :
    dyerAut (toPGL (pslS * pslL * pslS)) = toPGL (pslS * pslL ^ 2 * pslS) := by
  have hL2 : pslL ^ 2 = pslL⁻¹ :=
    (inv_eq_of_mul_eq_one_right (by rw [← pow_succ', pslL_pow_three])).symm
  simp only [hL2, map_mul, map_inv, toPGL_pslS, toPGL_pslL, dyerAut_pglS, dyerAut_pglL]
  rw [pglS_eq_pglU_mul_pglV, pglL_eq_pglK_mul_pglU, mul_inv_rev, pglU_inv, pglK_inv]
  calc
    pglV * (pglK * pglU) * pglV = pglV * (1 * pglK * pglU) * pglV := by simp
    _ = pglV * ((pglU * pglU) * pglK * pglU) * pglV := by rw [pglU_mul_self]
    _ = (pglV * pglU) * (pglU * pglK) * (pglU * pglV) := by simp only [mul_assoc]
    _ = (pglU * pglV) * (pglU * pglK) * (pglU * pglV) := by rw [pglU_mul_pglV_comm]

private lemma dyerAut_mem_map_dyerSubgroup {y : PGL(2, ℤ)} (hy : y ∈ dyerSubgroup.map toPGL) :
    dyerAut y ∈ dyerSubgroup.map toPGL := by
  have hle : dyerSubgroup.map toPGL ≤ (dyerSubgroup.map toPGL).comap dyerAut.toMonoidHom := by
    nth_rw 1 [dyerSubgroup_def]; rw [MonoidHom.map_closure, Set.image_pair, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · change dyerAut (toPGL pslL) ∈ dyerSubgroup.map toPGL
      rw [toPGL_pslL, dyerAut_pglL, ← toPGL_pslL]
      exact Subgroup.mem_map_of_mem _ pslL_mem_dyerSubgroup
    · change dyerAut (toPGL (pslS * pslL * pslS)) ∈ dyerSubgroup.map toPGL
      rw [dyerAut_toPGL_conj_pslS_pslL]
      exact Subgroup.mem_map_of_mem _ conj_pslS_pslL_sq_mem_dyerSubgroup
  exact hle hy

/-- `dyerSubgroup` mapped into `PGL(2, ℤ)` is `PSL(2, ℤ) ⊓ α(PSL(2, ℤ))`, making `Γ` the largest
`dyerAut`-invariant subgroup of `PSL(2, ℤ)`. -/
theorem map_toPGL_dyerSubgroup_eq_inf :
    dyerSubgroup.map toPGL =
      (toPGL (n := Fin 2) (R := ℤ)).range ⊓
        ((toPGL (n := Fin 2) (R := ℤ)).range.map dyerAut.toMonoidHom) := by
  refine le_antisymm (le_inf (Subgroup.map_le_range _ _) fun y hy ↦
    ⟨dyerAut y, Subgroup.map_le_range _ _ (dyerAut_mem_map_dyerSubgroup hy), dyerAut_dyerAut y⟩) ?_
  rintro y ⟨⟨x, rfl⟩, ⟨z, ⟨w, rfl⟩, hzw⟩⟩
  have hαx : dyerAut (toPGL x) = toPGL w := by simpa using (congrArg dyerAut hzw).symm
  rcases mem_dyerSubgroup_or_pslS_mul_mem x with hx | hSx
  · exact Subgroup.mem_map_of_mem _ hx
  · exfalso
    have hαh : dyerAut (toPGL (pslS * x)) ∈ (toPGL (n := Fin 2) (R := ℤ)).range :=
      Subgroup.map_le_range _ _ (dyerAut_mem_map_dyerSubgroup (Subgroup.mem_map_of_mem _ hSx))
    have hmem : pglV * dyerAut (toPGL (pslS * x)) ∈ (toPGL (n := Fin 2) (R := ℤ)).range := by
      have hmul : dyerAut (toPGL x) = pglV * dyerAut (toPGL (pslS * x)) := by
        conv_lhs =>
          rw [show x = pslS * (pslS * x) by rw [← mul_assoc, pslS_mul_self, one_mul],
            map_mul, toPGL_pslS, map_mul, dyerAut_pglS]
      exact hmul ▸ ⟨w, hαx.symm⟩
    have hv_in : pglV ∈ (toPGL (n := Fin 2) (R := ℤ)).range := by
      simpa [mul_assoc] using mul_mem hmem (inv_mem hαh)
    rw [← ker_detClass_eq_range_psl_toPGL, MonoidHom.mem_ker] at hv_in
    exact detClass_pglV_ne_one hv_in

private noncomputable def dyerSubgroupMapEquiv : dyerSubgroup ≃* dyerSubgroup.map toPGL :=
  dyerSubgroup.equivMapOfInjective toPGL toPGL_injective

private noncomputable def dyerSubgroupEnd : dyerSubgroup →* dyerSubgroup :=
  dyerSubgroupMapEquiv.symm.toMonoidHom.comp
    ((dyerAut.toMonoidHom.comp (toPGL.comp dyerSubgroup.subtype)).codRestrict
      (dyerSubgroup.map toPGL) fun g ↦
        dyerAut_mem_map_dyerSubgroup (Subgroup.mem_map_of_mem _ g.2))

private lemma toPGL_dyerSubgroupEnd (g : dyerSubgroup) :
    toPGL (dyerSubgroupEnd g : PSL(2, ℤ)) = dyerAut (toPGL (g : PSL(2, ℤ))) :=
  congrArg Subtype.val (dyerSubgroupMapEquiv.apply_symm_apply _)

private lemma dyerSubgroupEnd_comp_self :
    dyerSubgroupEnd.comp dyerSubgroupEnd = MonoidHom.id dyerSubgroup := by
  ext g; apply toPGL_injective
  rw [MonoidHom.comp_apply, toPGL_dyerSubgroupEnd, toPGL_dyerSubgroupEnd, dyerAut_dyerAut,
    MonoidHom.id_apply]

/-- Restriction of Dyer's outer automorphism `dyerAut` to `ModularGroup.dyerSubgroup`. -/
noncomputable def dyerSubgroupAut : dyerSubgroup ≃* dyerSubgroup :=
  MonoidHom.toMulEquiv dyerSubgroupEnd dyerSubgroupEnd
    dyerSubgroupEnd_comp_self dyerSubgroupEnd_comp_self

@[simp, grind =] theorem toPGL_dyerSubgroupAut (g : dyerSubgroup) :
    toPGL (dyerSubgroupAut g : PSL(2, ℤ)) = dyerAut (toPGL (g : PSL(2, ℤ))) :=
  toPGL_dyerSubgroupEnd g
@[simp, grind =] theorem dyerSubgroupAut_pslL :
    dyerSubgroupAut ⟨pslL, pslL_mem_dyerSubgroup⟩ = ⟨pslL, pslL_mem_dyerSubgroup⟩ := by
  ext; apply toPGL_injective; rw [toPGL_dyerSubgroupAut, toPGL_pslL, dyerAut_pglL]
@[simp, grind =] theorem dyerSubgroupAut_conj_pslS_pslL :
    dyerSubgroupAut ⟨pslS * pslL * pslS, conj_pslS_pslL_mem_dyerSubgroup⟩ =
      ⟨pslS * pslL ^ 2 * pslS, conj_pslS_pslL_sq_mem_dyerSubgroup⟩ := by
  ext; apply toPGL_injective; rw [toPGL_dyerSubgroupAut, dyerAut_toPGL_conj_pslS_pslL]
/-- `ModularGroup.dyerSubgroupAut` is an involution on `ModularGroup.dyerSubgroup`. -/
theorem dyerSubgroupAut_involutive : Function.Involutive dyerSubgroupAut := fun g ↦
  DFunLike.congr_fun dyerSubgroupEnd_comp_self g
@[simp, grind =] theorem dyerSubgroupAut_dyerSubgroupAut (g : dyerSubgroup) :
    dyerSubgroupAut (dyerSubgroupAut g) = g := dyerSubgroupAut_involutive g

/-- The restricted automorphism `dyerSubgroupAut` is an outer automorphism of `dyerSubgroup`. -/
theorem not_exists_conj_eq_dyerSubgroupAut :
    ¬ ∃ c : dyerSubgroup, ∀ g : dyerSubgroup, dyerSubgroupAut g = c * g * c⁻¹ := by
  rintro ⟨c, hc⟩
  let gT2 : dyerSubgroup := ⟨pslT ^ 2, pslT_sq_mem_dyerSubgroup⟩
  let slB : SL(2, ℤ) := ⟨Matrix.of ![![2, 1], ![1, 1]], by decide⟩
  have hB_eq : (dyerSubgroupAut gT2 : PSL(2, ℤ)) = (slB : PSL(2, ℤ)) := by
    apply toPGL_injective; rw [toPGL_dyerSubgroupAut]
    change dyerAut (toPGL (pslT ^ 2)) = toPGL (slB : PSL(2, ℤ))
    rw [map_pow, toPGL_pslT, map_pow, dyerAut_pglT, pglT_def, pslT_def, toPGL_mk, pglU_def,
      toPGL_mk, ← map_mul, ← map_pow]; exact congrArg Matrix.ProjGenLinGroup.mk (by decide)
  have hpar_T2 : Matrix.ProjectiveSpecialLinearGroup.IsParabolic (pslT ^ 2) := by
    rw [pslT_def, ← QuotientGroup.mk_pow, Matrix.ProjectiveSpecialLinearGroup.isParabolic_mk_iff]
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, ?_⟩
    · have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) hr
      rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)] at h01
      revert h01; decide
    · rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.discr_fin_two, Matrix.trace_fin_two,
        Matrix.det_fin_two]; decide
  have hpar_B : Matrix.ProjectiveSpecialLinearGroup.IsParabolic (slB : PSL(2, ℤ)) := by
    rw [← hB_eq, hc gT2, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff]; exact hpar_T2
  have hdiscr := (Matrix.ProjectiveSpecialLinearGroup.isParabolic_mk_iff slB |>.mp hpar_B).2
  rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.discr_fin_two, Matrix.trace_fin_two,
    Matrix.det_fin_two] at hdiscr
  revert hdiscr; decide

/-- The subgroup `dyerSubgroup` acts transitively on `OnePoint ℚ`. -/
instance instIsPretransitiveDyerSubgroupOnePointRat :
    MulAction.IsPretransitive dyerSubgroup (OnePoint ℚ) where
  exists_smul_eq x y := by
    have to_infty : ∀ z : OnePoint ℚ, ∃ γ : dyerSubgroup, γ • z = (∞ : OnePoint ℚ) := fun z ↦ by
      obtain ⟨M, hM⟩ := MulAction.exists_smul_eq PSL(2, ℤ) z ((0 : ℚ) : OnePoint ℚ)
      rcases mem_dyerSubgroup_or_pslS_mul_mem M with hMΓ | hSMΓ
      · refine ⟨⟨pslL * M, mul_mem pslL_mem_dyerSubgroup hMΓ⟩, ?_⟩
        change (pslL * M) • z = ∞; rw [mul_smul, hM, pslL_smul_zero]
      · refine ⟨⟨pslS * M, hSMΓ⟩, ?_⟩
        change (pslS * M) • z = ∞; rw [mul_smul, hM, pslS_smul_zero]
    obtain ⟨γx, hγx⟩ := to_infty x; obtain ⟨γy, hγy⟩ := to_infty y
    exact ⟨γy⁻¹ * γx, by rw [mul_smul, inv_smul_eq_iff, hγx, hγy]⟩

/-- The generator `pslStabOneGen` of `Stab_{PSL(2, ℤ)}(1)` does not lie in `dyerSubgroup`. -/
theorem pslStabOneGen_notMem_dyerSubgroup : pslStabOneGen ∉ dyerSubgroup := by
  rw [dyerSubgroup_eq_ker_pslParityHom, MonoidHom.mem_ker, pslStabOneGen_eq_conj, map_mul,
    map_mul, map_inv, pslParityHom_pslL, pslParityHom_pslT]; decide

/-- The square `pslStabOneGen ^ 2` belongs to `dyerSubgroup`. -/
theorem pslStabOneGen_sq_mem_dyerSubgroup : pslStabOneGen ^ 2 ∈ dyerSubgroup := by
  rw [dyerSubgroup_eq_ker_pslParityHom, MonoidHom.mem_ker, map_pow, pslStabOneGen_eq_conj,
    map_mul, map_mul, map_inv, pslParityHom_pslL, pslParityHom_pslT]; decide

/-- The stabilizer of `1 : OnePoint ℚ` in `dyerSubgroup` is generated by `pslStabOneGen ^ 2`. -/
theorem stabilizer_dyerSubgroup_one :
    MulAction.stabilizer dyerSubgroup ((1 : ℚ) : OnePoint ℚ) =
      Subgroup.zpowers ⟨pslStabOneGen ^ 2, pslStabOneGen_sq_mem_dyerSubgroup⟩ := by
  refine le_antisymm ?_ ?_
  · intro g hg
    have hg1 : (g : PSL(2, ℤ)) ∈ MulAction.stabilizer PSL(2, ℤ) ((1 : ℚ) : OnePoint ℚ) := hg
    rw [stabilizer_psl2z_one, Subgroup.mem_zpowers_iff] at hg1; obtain ⟨n, hn⟩ := hg1
    have hpar : pslParityHom (pslStabOneGen ^ n) = 1 := by
      rw [hn, ← MonoidHom.mem_ker, ← dyerSubgroup_eq_ker_pslParityHom]; exact g.2
    have hgen_par : pslParityHom pslStabOneGen = Multiplicative.ofAdd (1 : ZMod 2) := by
      rw [pslStabOneGen_eq_conj, map_mul, map_mul, map_inv, pslParityHom_pslL, pslParityHom_pslT,
        one_mul, inv_one, mul_one]
    rw [Subgroup.mem_zpowers_iff]
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨k, Subtype.ext ?_⟩
      rw [Subgroup.coe_zpow, Subtype.coe_mk, ← zpow_natCast, ← zpow_mul, ← hn]; congr 1; omega
    · exfalso
      rw [map_zpow, hgen_par, zpow_add, zpow_one, zpow_mul,
        show (Multiplicative.ofAdd (1 : ZMod 2)) ^ (2 : ℤ) = 1 by decide, one_zpow, one_mul] at hpar
      revert hpar; decide
  · rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff]
    change (pslStabOneGen ^ 2) • ((1 : ℚ) : OnePoint ℚ) = ((1 : ℚ) : OnePoint ℚ)
    exact pow_mem (stabilizer_psl2z_one ▸ Subgroup.mem_zpowers pslStabOneGen) 2

/-! ### The positive-rational Jimm involution `jimmPosRat` -/

private def posRatMeasure (x : {q : ℚ // 0 < q}) : ℕ :=
  2 * (x.1.num.natAbs + x.1.den) + if x.1 < 1 then 1 else 0

private lemma inv_num_den_sum_eq {q : ℚ} (hq : 0 < q) :
    (q⁻¹).num.natAbs + (q⁻¹).den = q.num.natAbs + q.den := by
  rw [show (q⁻¹).num = q.den by rw [Rat.num_inv, Int.sign_eq_one_of_pos (Rat.num_pos.mpr hq),
    one_mul], Int.natAbs_natCast, Rat.den_inv_of_ne_zero hq.ne', add_comm]

private lemma sub_one_num_den_sum_lt {q : ℚ} (hq1 : 1 < q) :
    (q - 1).num.natAbs + (q - 1).den < q.num.natAbs + q.den := by
  have hden_pos : 0 < (q.den : ℤ) := Nat.cast_pos.mpr q.den_pos
  have hgt : (q.den : ℤ) < q.num := by
    have h1 : (1 : ℚ) < (q.num : ℚ) / (q.den : ℚ) := by rwa [Rat.num_div_den q]
    exact_mod_cast (one_lt_div (Nat.cast_pos.mpr q.den_pos)).mp h1
  have hsub_eq : q - 1 = ((q.num - q.den : ℤ) : ℚ) / ((q.den : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    push_cast; field_simp
  have hsub_natAbs : (q.num - q.den).natAbs + q.den = q.num.natAbs := by omega
  have hcop : Nat.Coprime (q.num - q.den).natAbs (q.den : ℤ).natAbs := by
    rw [Int.natAbs_natCast]; exact Nat.coprime_add_self_left.mp (hsub_natAbs.symm ▸ q.reduced)
  have hd := Rat.den_div_eq_of_coprime hden_pos hcop
  rw [← hsub_eq] at hd
  have hden_sub : (q - 1).den = q.den := by exact_mod_cast hd
  rw [show (q - 1).num = q.num - q.den by rw [hsub_eq, Rat.num_div_eq_of_coprime hden_pos hcop],
    hden_sub, hsub_natAbs]
  exact Nat.lt_add_of_pos_right q.den_pos

private lemma posRatMeasure_inv_lt {x : {q : ℚ // 0 < q}} (hx1 : x.1 < 1) :
    posRatMeasure ⟨x.1⁻¹, inv_pos.mpr x.2⟩ < posRatMeasure x := by
  have hnlt : ¬ x.1⁻¹ < 1 := not_lt.mpr ((one_lt_inv₀ x.2).mpr hx1).le
  simp only [posRatMeasure, inv_num_den_sum_eq x.2, hx1, hnlt, ↓reduceIte]; omega

private lemma posRatMeasure_sub_one_lt {x : {q : ℚ // 0 < q}} (hx2 : 1 < x.1) :
    posRatMeasure ⟨x.1 - 1, sub_pos.mpr hx2⟩ < posRatMeasure x := by
  have hnlt : ¬ x.1 < 1 := not_lt.mpr hx2.le
  have hsum := sub_one_num_den_sum_lt hx2
  simp only [posRatMeasure, hnlt, ↓reduceIte]; split_ifs <;> omega

private def jimmPosRatFun (x : {q : ℚ // 0 < q}) : {q : ℚ // 0 < q} :=
  if hx1 : x.1 < 1 then
    let r := jimmPosRatFun ⟨x.1⁻¹, inv_pos.mpr x.2⟩
    ⟨r.1⁻¹, inv_pos.mpr r.2⟩
  else if hx2 : 1 < x.1 then
    let r := jimmPosRatFun ⟨x.1 - 1, sub_pos.mpr hx2⟩
    ⟨1 + r.1⁻¹, add_pos zero_lt_one (inv_pos.mpr r.2)⟩
  else ⟨1, zero_lt_one⟩
termination_by posRatMeasure x
decreasing_by
  · exact posRatMeasure_inv_lt hx1
  · exact posRatMeasure_sub_one_lt hx2

private lemma jimmPosRatFun_one : jimmPosRatFun ⟨1, zero_lt_one⟩ = ⟨1, zero_lt_one⟩ := by
  rw [jimmPosRatFun]; simp

private lemma jimmPosRatFun_one_add {q : ℚ} (hq : 0 < q) :
    jimmPosRatFun ⟨1 + q, add_pos zero_lt_one hq⟩ =
      ⟨1 + (jimmPosRatFun ⟨q, hq⟩).1⁻¹,
        add_pos zero_lt_one (inv_pos.mpr (jimmPosRatFun ⟨q, hq⟩).2)⟩ := by
  have hnlt : ¬ (1 + q < 1) := by linarith
  have hgt : 1 < 1 + q := by linarith
  conv_lhs => rw [jimmPosRatFun]
  simp only [hnlt, hgt, ↓reduceDIte]; ext; simp only [add_sub_cancel_left]

private lemma jimmPosRatFun_inv {q : ℚ} (hq : 0 < q) :
    jimmPosRatFun ⟨q⁻¹, inv_pos.mpr hq⟩ =
      ⟨(jimmPosRatFun ⟨q, hq⟩).1⁻¹, inv_pos.mpr (jimmPosRatFun ⟨q, hq⟩).2⟩ := by
  rcases lt_trichotomy q 1 with hlt | rfl | hgt
  · conv_rhs => rw [jimmPosRatFun]
    simp only [hlt, ↓reduceDIte]; ext; simp only [inv_inv]
  · ext
    rw [show (⟨(1 : ℚ)⁻¹, inv_pos.mpr hq⟩ : {x : ℚ // 0 < x}) = ⟨1, zero_lt_one⟩ by ext; norm_num,
      jimmPosRatFun_one]; norm_num
  · have hinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    conv_lhs => rw [jimmPosRatFun]
    simp only [hinv_lt, ↓reduceDIte]
    have hqq : (⟨q⁻¹⁻¹, inv_pos.mpr (inv_pos.mpr hq)⟩ : {x : ℚ // 0 < x}) = ⟨q, hq⟩ := by
      ext; exact inv_inv q
    ext; simp only [hqq]

private lemma jimmPosRatFun_involutive : Function.Involutive jimmPosRatFun := by
  suffices ∀ (n : ℕ) (x : {q : ℚ // 0 < q}), posRatMeasure x = n →
      jimmPosRatFun (jimmPosRatFun x) = x from fun x ↦ this _ x rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro x hlen; rcases lt_trichotomy x.1 1 with hlt | heq | hgt
    · have hmeas : posRatMeasure ⟨x.1⁻¹, inv_pos.mpr x.2⟩ < n := hlen ▸ posRatMeasure_inv_lt hlt
      have hx_inv : x = ⟨(x.1⁻¹)⁻¹, inv_pos.mpr (inv_pos.mpr x.2)⟩ := by
        ext; exact (inv_inv x.1).symm
      rw [hx_inv, jimmPosRatFun_inv (inv_pos.mpr x.2),
        jimmPosRatFun_inv (jimmPosRatFun ⟨x.1⁻¹, inv_pos.mpr x.2⟩).2, ih _ hmeas _ rfl]
    · have hx1 : x = ⟨1, zero_lt_one⟩ := Subtype.ext heq
      rw [hx1, jimmPosRatFun_one, jimmPosRatFun_one]
    · let y : {q : ℚ // 0 < q} := ⟨x.1 - 1, sub_pos.mpr hgt⟩
      have hmeas : posRatMeasure y < n := hlen ▸ posRatMeasure_sub_one_lt hgt
      have hx_add : x = ⟨1 + y.1, add_pos zero_lt_one y.2⟩ := by ext; simp [y]
      rw [hx_add, jimmPosRatFun_one_add y.2,
        jimmPosRatFun_one_add (inv_pos.mpr (jimmPosRatFun y).2),
        jimmPosRatFun_inv (jimmPosRatFun y).2, ih _ hmeas y rfl]
      ext; simp only [inv_inv]

/-- The Jimm involution `J` on positive rationals `{x : ℚ // 0 < x}`, characterized by `J(1) = 1`,
`J(x⁻¹) = J(x)⁻¹`, and `J(1 + x) = 1 + J(x)⁻¹`. -/
def jimmPosRat : {x : ℚ // 0 < x} ≃ {x : ℚ // 0 < x} :=
  ⟨jimmPosRatFun, jimmPosRatFun, jimmPosRatFun_involutive, jimmPosRatFun_involutive⟩

@[simp, grind =] theorem jimmPosRat_symm : jimmPosRat.symm = jimmPosRat := by rfl
@[simp, grind =] theorem jimmPosRat_one : jimmPosRat ⟨1, zero_lt_one⟩ = ⟨1, zero_lt_one⟩ :=
  jimmPosRatFun_one
@[simp, grind =] theorem jimmPosRat_inv {x : ℚ} (hx : 0 < x) :
    jimmPosRat ⟨x⁻¹, inv_pos.mpr hx⟩ =
      ⟨(jimmPosRat ⟨x, hx⟩).1⁻¹, inv_pos.mpr (jimmPosRat ⟨x, hx⟩).2⟩ := jimmPosRatFun_inv hx
@[simp, grind =] theorem jimmPosRat_one_add {x : ℚ} (hx : 0 < x) :
    jimmPosRat ⟨1 + x, add_pos zero_lt_one hx⟩ =
      ⟨1 + (jimmPosRat ⟨x, hx⟩).1⁻¹,
        add_pos zero_lt_one (inv_pos.mpr (jimmPosRat ⟨x, hx⟩).2)⟩ := jimmPosRatFun_one_add hx
/-- `ModularGroup.jimmPosRat` is an involution on `{x : ℚ // 0 < x}`. -/
theorem jimmPosRat_involutive : Function.Involutive jimmPosRat := jimmPosRatFun_involutive
@[simp, grind =] theorem jimmPosRat_jimmPosRat (x : {q : ℚ // 0 < q}) :
    jimmPosRat (jimmPosRat x) = x := jimmPosRatFun_involutive x

/-- Concrete evaluation `jimmPosRat 3 = 3 / 2`, witnessing that `jimmPosRat` is non-trivial. -/
theorem jimmPosRat_three : jimmPosRat ⟨3, by norm_num⟩ = ⟨3 / 2, by norm_num⟩ := by
  have h3 : (⟨3, by norm_num⟩ : {x : ℚ // 0 < x}) = ⟨1 + (1 + 1), by norm_num⟩ := by ext; norm_num
  rw [h3, jimmPosRat_one_add (by norm_num), jimmPosRat_one_add zero_lt_one, jimmPosRat_one]
  ext; norm_num

/-- Uniqueness of the positive-rational Jimm involution `jimmPosRat` from its three defining
functional equations. -/
theorem existsUnique_jimmPosRat_equations :
    ∃! f : {x : ℚ // 0 < x} → {x : ℚ // 0 < x},
      f ⟨1, zero_lt_one⟩ = ⟨1, zero_lt_one⟩ ∧
      (∀ (x : ℚ) (hx : 0 < x), (f ⟨x⁻¹, inv_pos.mpr hx⟩).1 = (f ⟨x, hx⟩).1⁻¹) ∧
      (∀ (x : ℚ) (hx : 0 < x),
        (f ⟨1 + x, add_pos zero_lt_one hx⟩).1 = 1 + (f ⟨x, hx⟩).1⁻¹) := by
  refine ⟨jimmPosRat, ⟨jimmPosRat_one,
    fun x hx ↦ congrArg Subtype.val (jimmPosRat_inv hx),
    fun x hx ↦ congrArg Subtype.val (jimmPosRat_one_add hx)⟩, ?_⟩
  rintro f ⟨hf1, hfinv, hfadd⟩; funext x
  suffices ∀ (n : ℕ) (y : {q : ℚ // 0 < q}), posRatMeasure y = n → f y = jimmPosRat y from
    this _ x rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro y hlen; rcases lt_trichotomy y.1 1 with hlt | heq | hgt
    · have hmeas : posRatMeasure ⟨y.1⁻¹, inv_pos.mpr y.2⟩ < n := hlen ▸ posRatMeasure_inv_lt hlt
      have hy_eq : y = ⟨(y.1⁻¹)⁻¹, inv_pos.mpr (inv_pos.mpr y.2)⟩ := by
        ext; exact (inv_inv y.1).symm
      rw [hy_eq]; ext
      rw [hfinv y.1⁻¹ (inv_pos.mpr y.2), ih _ hmeas ⟨y.1⁻¹, inv_pos.mpr y.2⟩ rfl,
        jimmPosRat_inv (inv_pos.mpr y.2)]
    · have hy1 : y = ⟨1, zero_lt_one⟩ := Subtype.ext heq
      rw [hy1, hf1, jimmPosRat_one]
    · have hmeas : posRatMeasure ⟨y.1 - 1, sub_pos.mpr hgt⟩ < n :=
        hlen ▸ posRatMeasure_sub_one_lt hgt
      have hy_eq : y = ⟨1 + (y.1 - 1), add_pos zero_lt_one (sub_pos.mpr hgt)⟩ := by ext; ring
      rw [hy_eq]; ext
      rw [hfadd (y.1 - 1) (sub_pos.mpr hgt), ih _ hmeas ⟨y.1 - 1, sub_pos.mpr hgt⟩ rfl,
        jimmPosRat_one_add (sub_pos.mpr hgt)]

end ModularGroup

end Papers.arxiv_2509_06036
