module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Aalok Thakkar, "Stochastic
   Languages at Sub-stochastic Cost", arXiv:2510.19276, https://arxiv.org/abs/2510.19276.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.RE
public import Papers.arxiv_2510_19276.DecidabilityEnc

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computability of Total Mass and Stochasticity for Nonnegative Affine CRAs

Formalization of **Theorem `thm:affine-decidable`** (`main.tex:464-484`) of
*Stochastic Languages at Sub-stochastic Cost* (`arXiv:2510.19276`): given a nonnegative affine CRA
with rational parameters, its total mass `∑_{w ∈ Σ*} ⟦𝒜⟧(w)` (returning `none` when divergent and
`some m` with exact rational `m` when convergent) is formally computable (`Computable`), and hence
both finite-massness (`IsFiniteMass`) and stochasticity (`IsStochastic`) are decidable
(`ComputablePred`).

## Main definitions

* `Papers.arxiv_2510_19276.computeMass`: formally `Computable` function
  `RatNonnegAffineCRA → Option NNRatFrac` computing the exact total mass (or `none` if divergent)
  via linearization, exact graph trimming, and rational M-matrix / kernel certification.

## Main results

* `computable_computeMass` (`thm:affine-decidable`): `computeMass` is formally `Computable`.
* `computeMass_sound_some`, `computeMass_sound_none`, `computeMass_isSome_iff`:
  `computeMass A = some m` implies `HasSum A.toCRA.semantics m.toReal`, and
  `(computeMass A).isSome = true ↔ IsFiniteMass A.toCRA.semantics`.
* `nonnegAffineCRA_finiteMass_computable`, `nonnegAffineCRA_stochastic_computable`: decidability
  (`ComputablePred`) of `IsFiniteMass` and `IsStochastic` for rational nonnegative affine CRAs.
-/

public section

namespace Papers.arxiv_2510_19276

open Finset Matrix
open scoped BigOperators

/-! ### Pure-`NNRatFrac` matrix operations and 3-way certificate verifier -/

section CertVerification

private def isSquareMat (k : ℕ) (U : List (List NNRatFrac)) : Bool :=
  decide (U.length = k) && listAll (U.map fun row ↦ decide (row.length = k))

private def idMatList (k : ℕ) : List (List NNRatFrac) :=
  (listRange k).map fun i ↦ (listRange k).map fun j ↦
    if i = j then NNRatFrac.ofNat 1 else NNRatFrac.ofNat 0

private def matAddList (k : ℕ) (A B : List (List NNRatFrac)) : List (List NNRatFrac) :=
  (listRange k).map fun i ↦ (listRange k).map fun j ↦
    (getNN2 A i j).add (getNN2 B i j)

private def matMulList (k : ℕ) (A B : List (List NNRatFrac)) : List (List NNRatFrac) :=
  (listRange k).map fun i ↦ (listRange k).map fun j ↦
    nnSumList ((listRange k).map fun r ↦ (getNN2 A i r).mul (getNN2 B r j))

private def matVecList (k : ℕ) (A : List (List NNRatFrac)) (v : List NNRatFrac) :
    List NNRatFrac :=
  (listRange k).map fun i ↦
    nnSumList ((listRange k).map fun j ↦ (getNN2 A i j).mul (getNN v j))

private def vecAddList (k : ℕ) (u v : List NNRatFrac) : List NNRatFrac :=
  (listRange k).map fun i ↦ (getNN u i).add (getNN v i)

private def vecDotList (k : ℕ) (u v : List NNRatFrac) : NNRatFrac :=
  nnSumList ((listRange k).map fun i ↦ (getNN u i).mul (getNN v i))

private def matEqList (k : ℕ) (A B : List (List NNRatFrac)) : Bool :=
  listAll ((listRange k).map fun i ↦
    listAll ((listRange k).map fun j ↦ (getNN2 A i j).eqb (getNN2 B i j)))

private def matHasLtList (k : ℕ) (A B : List (List NNRatFrac)) : Bool :=
  listAny ((listRange k).map fun i ↦
    listAny ((listRange k).map fun j ↦ (getNN2 A i j).ltb (getNN2 B i j)))

private def vecEqList (k : ℕ) (u v : List NNRatFrac) : Bool :=
  listAll ((listRange k).map fun i ↦ (getNN u i).eqb (getNN v i))

/-- Finite rational certificate type decoded from `n : ℕ`. -/
private abbrev MassCert :=
  Sum (List (List NNRatFrac))
    (Sum (List (List NNRatFrac) × List (List NNRatFrac))
      (List NNRatFrac × List NNRatFrac))

private def checkCertCase1Aux (k : ℕ) (M : List (List NNRatFrac))
    (lam gam : List NNRatFrac) (U : List (List NNRatFrac)) : Option (Option NNRatFrac) :=
  if isSquareMat k U &&
      matEqList k (matAddList k (idMatList k) (matMulList k M U)) U then
    some (some (vecDotList k lam (matVecList k U gam)))
  else none

private def checkCertCase1 (A : RatNonnegAffineCRA) (U : List (List NNRatFrac)) :
    Option (Option NNRatFrac) :=
  checkCertCase1Aux (activeIndices A).length (trimMatList A) (trimLamList A) (trimGamList A) U

private def checkCertCase2Aux (k : ℕ) (M : List (List NNRatFrac))
    (pair : List (List NNRatFrac) × List (List NNRatFrac)) : Option (Option NNRatFrac) :=
  if isSquareMat k pair.1 && isSquareMat k pair.2 &&
      matEqList k (matAddList k pair.1 (matMulList k M pair.2))
        (matAddList k (idMatList k) (matAddList k pair.2 (matMulList k M pair.1))) &&
      matHasLtList k pair.1 pair.2 then
    some none
  else none

private def checkCertCase2 (A : RatNonnegAffineCRA)
    (pair : List (List NNRatFrac) × List (List NNRatFrac)) : Option (Option NNRatFrac) :=
  checkCertCase2Aux (activeIndices A).length (trimMatList A) pair

private def checkCertCase3Aux (k : ℕ) (M : List (List NNRatFrac))
    (pair : List NNRatFrac × List NNRatFrac) : Option (Option NNRatFrac) :=
  if decide (pair.1.length = k) && decide (pair.2.length = k) &&
      vecEqList k (vecAddList k pair.1 (matVecList k M pair.2))
        (vecAddList k pair.2 (matVecList k M pair.1)) &&
      !(vecEqList k pair.1 pair.2) then
    some none
  else none

private def checkCertCase3 (A : RatNonnegAffineCRA)
    (pair : List NNRatFrac × List NNRatFrac) : Option (Option NNRatFrac) :=
  checkCertCase3Aux (activeIndices A).length (trimMatList A) pair

/-- Primitive-recursive certificate verifier for `computeMass`. -/
private def checkMassCert (A : RatNonnegAffineCRA) (n : ℕ) : Option (Option NNRatFrac) :=
  match Encodable.decode (α := MassCert) n with
  | none => none
  | some (Sum.inl U) => checkCertCase1 A U
  | some (Sum.inr (Sum.inl pair)) => checkCertCase2 A pair
  | some (Sum.inr (Sum.inr pair)) => checkCertCase3 A pair

/-! ### Correctness and totality of `checkMassCert` -/

private def listToRatMat (k : ℕ) (U : List (List NNRatFrac)) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun i j ↦ (getNN2 U i.1 j.1).toRat

private def listToRatVec (k : ℕ) (v : List NNRatFrac) : Fin k → ℚ :=
  fun i ↦ (getNN v i.1).toRat

private theorem listToRatMat_id (k : ℕ) : listToRatMat k (idMatList k) = 1 := by
  ext i j
  simp only [listToRatMat, Matrix.of_apply, idMatList, getNN2_eq, getNN_eq, listRange_eq_range,
    List.getElem?_map, List.getElem?_range i.2, List.getElem?_range j.2, Option.map_some,
    Option.getD_some, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have hne : i.1 ≠ j.1 := fun h1 ↦ h (Fin.ext h1)
    simp [h, hne]

private theorem listToRatMat_add (k : ℕ) (A B : List (List NNRatFrac)) :
    listToRatMat k (matAddList k A B) = listToRatMat k A + listToRatMat k B := by
  ext i j
  simp [listToRatMat, matAddList, getNN2_eq, getNN_eq, listRange_eq_range, NNRatFrac.toRat_add]

private theorem listToRatMat_mul (k : ℕ) (A B : List (List NNRatFrac)) :
    listToRatMat k (matMulList k A B) = listToRatMat k A * listToRatMat k B := by
  ext i j
  simp only [listToRatMat, Matrix.of_apply, matMulList, getNN2_eq, getNN_eq, listRange_eq_range,
    List.getElem?_map, List.getElem?_range i.2, List.getElem?_range j.2, Option.map_some,
    Option.getD_some, nnSumList_toRat, Matrix.mul_apply, List.map_map]
  rw [list_map_range_sum k]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Function.comp_def, NNRatFrac.toRat_mul]

private theorem listToRatVec_add (k : ℕ) (u v : List NNRatFrac) :
    listToRatVec k (vecAddList k u v) = listToRatVec k u + listToRatVec k v := by
  ext i
  simp [listToRatVec, vecAddList, getNN_eq, listRange_eq_range, NNRatFrac.toRat_add]

private theorem listToRatVec_matVec (k : ℕ) (A : List (List NNRatFrac)) (v : List NNRatFrac) :
    listToRatVec k (matVecList k A v) = listToRatMat k A *ᵥ listToRatVec k v := by
  ext i
  simp only [listToRatVec, matVecList, getNN_eq, listRange_eq_range, List.getElem?_map,
    List.getElem?_range i.2, Option.map_some, Option.getD_some, nnSumList_toRat, mulVec,
    dotProduct, listToRatMat, Matrix.of_apply, List.map_map]
  rw [list_map_range_sum k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_def, NNRatFrac.toRat_mul]

private theorem vecDotList_toRat (k : ℕ) (u v : List NNRatFrac) :
    (vecDotList k u v).toRat = listToRatVec k u ⬝ᵥ listToRatVec k v := by
  simp only [vecDotList, nnSumList_toRat, listRange_eq_range, List.map_map, dotProduct,
    listToRatVec]
  rw [list_map_range_sum k]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_def, NNRatFrac.toRat_mul]

private theorem matEqList_iff (k : ℕ) (A B : List (List NNRatFrac)) :
    matEqList k A B = true ↔ listToRatMat k A = listToRatMat k B := by
  simp only [matEqList, listAll_eq_true_iff, List.mem_map, listRange_eq_range, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, NNRatFrac.eqb_eq_true_iff]
  constructor
  · intro h; ext i j; exact h i.1 i.2 j.1 j.2
  · intro h i hi j hj; exact congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩

private theorem matHasLtList_iff (k : ℕ) (A B : List (List NNRatFrac)) :
    matHasLtList k A B = true ↔
      ∃ i j : Fin k, listToRatMat k A i j < listToRatMat k B i j := by
  simp only [matHasLtList, listAny_eq_true_iff, List.mem_map, listRange_eq_range, List.mem_range,
    exists_exists_and_eq_and, NNRatFrac.ltb_eq_true_iff]
  constructor
  · rintro ⟨i, hi, j, hj, hlt⟩; exact ⟨⟨i, hi⟩, ⟨j, hj⟩, hlt⟩
  · rintro ⟨i, j, hlt⟩; exact ⟨i.1, i.2, j.1, j.2, hlt⟩

private theorem vecEqList_iff (k : ℕ) (u v : List NNRatFrac) :
    vecEqList k u v = true ↔ listToRatVec k u = listToRatVec k v := by
  simp only [vecEqList, listAll_eq_true_iff, List.mem_map, listRange_eq_range, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, NNRatFrac.eqb_eq_true_iff]
  constructor
  · intro h; ext i; exact h i.1 i.2
  · intro h i hi; exact congrFun h ⟨i, hi⟩

private theorem map_ratCast_one_sub {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ) :
    (1 - M).map (Rat.cast : ℚ → ℝ) = 1 - M.map (Rat.cast : ℚ → ℝ) := by
  ext i j
  by_cases h : i = j <;> simp [h]

private theorem map_ratCast_one_sub_mul {k : ℕ} (M U : Matrix (Fin k) (Fin k) ℚ)
    (h : (1 - M) * U = 1) :
    (1 - M.map (Rat.cast : ℚ → ℝ)) * U.map (Rat.cast : ℚ → ℝ) = 1 := by
  rw [← map_ratCast_one_sub M]
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.mul_apply, Matrix.map_apply] at hij ⊢
  have hcast : ∑ r : Fin k, (((1 - M) i r : ℚ) : ℝ) * ((U r j : ℚ) : ℝ) =
      ((∑ r : Fin k, (1 - M) i r * U r j : ℚ) : ℝ) := by push_cast; rfl
  rw [hcast, hij]
  by_cases h1 : i = j <;> simp [Matrix.one_apply, h1]

private theorem checkMassCert_sound (A : RatNonnegAffineCRA) (n : ℕ) (ans : Option NNRatFrac)
    (h : checkMassCert A n = some ans) :
    match ans with
    | some m => HasSum A.toCRA.semantics m.toReal
    | none => ¬IsFiniteMass A.toCRA.semantics := by
  obtain ⟨hnn, htrim, hser, hlam, hmat, hgam⟩ := trimWFA_spec A
  let k := (activeIndices A).length
  let Mq : Matrix (Fin k) (Fin k) ℚ := listToRatMat k (trimMatList A)
  have hMreal : (trimWFA A).totalMatrix = Mq.map (Rat.cast : ℚ → ℝ) := by
    ext i j; rw [hmat i j, Matrix.map_apply, NNRatFrac.toReal_eq_cast]; rfl
  unfold checkMassCert at h
  cases hdec : Encodable.decode (α := MassCert) n with
  | none => simp [hdec] at h
  | some cert =>
    rw [hdec] at h
    cases cert with
    | inl U =>
      dsimp only [checkCertCase1, checkCertCase1Aux] at h
      split_ifs at h with hcond
      simp only [Option.some.injEq] at h
      subst h
      dsimp only
      simp only [Bool.and_eq_true] at hcond
      have heq := (matEqList_iff k _ _).mp hcond.2
      rw [listToRatMat_add, listToRatMat_id, listToRatMat_mul] at heq
      let Uq := listToRatMat k U
      have h1U_q : (1 - Mq) * Uq = 1 := by
        dsimp only [Uq, Mq]
        rw [sub_mul, Matrix.one_mul]
        calc listToRatMat k U - listToRatMat k (trimMatList A) * listToRatMat k U
            = (1 + listToRatMat k (trimMatList A) * listToRatMat k U) -
                listToRatMat k (trimMatList A) * listToRatMat k U := by rw [heq]
          _ = 1 := add_sub_cancel_right _ _
      let Ur : Matrix (Fin k) (Fin k) ℝ := Uq.map (Rat.cast : ℚ → ℝ)
      have h1U_r : (1 - (trimWFA A).totalMatrix) * Ur = 1 := by
        rw [hMreal]
        exact map_ratCast_one_sub_mul Mq Uq h1U_q
      have hUr_nn : ∀ i j, 0 ≤ Ur i j := fun i j ↦ by
        dsimp only [Ur, Matrix.map_apply, Uq, listToRatMat, Matrix.of_apply]
        exact_mod_cast (getNN2 U i.1 j.1).toRat_nonneg
      have hrad : matrixSpectralRadius (trimWFA A).totalMatrix < 1 :=
        matrixSpectralRadius_lt_one_of_one_sub_mul_eq_one_of_nonneg
          ((trimWFA A).totalMatrix_nonneg hnn) h1U_r hUr_nn
      have hdet : IsUnit (1 - (trimWFA A).totalMatrix).det :=
        isUnit_iff_ne_zero.mpr (det_one_sub_ne_zero_of_matrixSpectralRadius_lt_one
          ((trimWFA A).totalMatrix_nonneg hnn) hrad)
      have hinv_eq : (1 - (trimWFA A).totalMatrix)⁻¹ = Ur := by
        calc (1 - (trimWFA A).totalMatrix)⁻¹
            = (1 - (trimWFA A).totalMatrix)⁻¹ * ((1 - (trimWFA A).totalMatrix) * Ur) := by
              rw [h1U_r, Matrix.mul_one]
          _ = Ur := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      have hsum := (trimWFA A).hasSum_of_spectralRadius_lt_one hnn hrad
      rw [hser, hinv_eq] at hsum
      have hval : (vecDotList k (trimLamList A) (matVecList k U (trimGamList A))).toReal =
          (trimWFA A).lam ⬝ᵥ (Ur *ᵥ (trimWFA A).gam) := by
        rw [NNRatFrac.toReal_eq_cast, vecDotList_toRat, listToRatVec_matVec]
        simp only [dotProduct, mulVec, Rat.cast_sum, Rat.cast_mul, hlam, hgam, Ur,
          Matrix.map_apply, Uq, listToRatVec, listToRatMat, Matrix.of_apply,
          NNRatFrac.toReal_eq_cast]
        rfl
      rwa [hval]
    | inr cert2 =>
      cases cert2 with
      | inl pair =>
        rcases pair with ⟨Upos, Uneg⟩
        dsimp only [checkCertCase2, checkCertCase2Aux] at h
        split_ifs at h with hcond
        simp only [Option.some.injEq] at h
        subst h
        dsimp only
        simp only [Bool.and_eq_true] at hcond
        have heq := (matEqList_iff k _ _).mp hcond.1.2
        have hlt := (matHasLtList_iff k _ _).mp hcond.2
        rw [listToRatMat_add, listToRatMat_add, listToRatMat_add, listToRatMat_id,
          listToRatMat_mul, listToRatMat_mul] at heq
        let Uq : Matrix (Fin k) (Fin k) ℚ := listToRatMat k Upos - listToRatMat k Uneg
        have h1U_q : (1 - Mq) * Uq = 1 := by
          dsimp only [Uq]
          rw [sub_mul, Matrix.one_mul, mul_sub]
          have hsub : listToRatMat k Upos - listToRatMat k Uneg -
              (Mq * listToRatMat k Upos - Mq * listToRatMat k Uneg) =
              (listToRatMat k Upos + Mq * listToRatMat k Uneg) -
              (listToRatMat k Uneg + Mq * listToRatMat k Upos) := by abel
          rw [hsub, heq]
          abel
        let Ur : Matrix (Fin k) (Fin k) ℝ := Uq.map (Rat.cast : ℚ → ℝ)
        have h1U_r : (1 - (trimWFA A).totalMatrix) * Ur = 1 := by
          rw [hMreal]
          exact map_ratCast_one_sub_mul Mq Uq h1U_q
        intro hfin
        rw [isFiniteMass_iff, ← hser] at hfin
        have hrad := (trimWFA A).spectralRadius_lt_one_of_summable_of_isTrim hnn htrim hfin
        have hinv_nn := ((matrixSpectralRadius_lt_one_iff_inv_nonneg
          ((trimWFA A).totalMatrix_nonneg hnn)).mp hrad).2
        have hdet : IsUnit (1 - (trimWFA A).totalMatrix).det :=
          isUnit_iff_ne_zero.mpr (det_one_sub_ne_zero_of_matrixSpectralRadius_lt_one
            ((trimWFA A).totalMatrix_nonneg hnn) hrad)
        have hinv_eq : (1 - (trimWFA A).totalMatrix)⁻¹ = Ur := by
          calc (1 - (trimWFA A).totalMatrix)⁻¹
              = (1 - (trimWFA A).totalMatrix)⁻¹ * ((1 - (trimWFA A).totalMatrix) * Ur) := by
                rw [h1U_r, Matrix.mul_one]
            _ = Ur := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
        obtain ⟨i, j, hij⟩ := hlt
        have hneg : Ur i j < 0 := by
          dsimp only [Ur, Matrix.map_apply, Uq, Matrix.sub_apply]
          have : listToRatMat k Upos i j - listToRatMat k Uneg i j < 0 := sub_neg.mpr hij
          exact_mod_cast this
        linarith [hinv_eq ▸ hinv_nn i j]
      | inr pair =>
        rcases pair with ⟨vpos, vneg⟩
        dsimp only [checkCertCase3, checkCertCase3Aux] at h
        split_ifs at h with hcond
        simp only [Option.some.injEq] at h
        subst h
        dsimp only
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        have heq := (vecEqList_iff k _ _).mp hcond.1.2
        have hne : listToRatVec k vpos ≠ listToRatVec k vneg := fun h1 ↦ by
          have := (vecEqList_iff k vpos vneg).mpr h1
          rw [hcond.2] at this; exact Bool.false_ne_true this
        rw [listToRatVec_add, listToRatVec_add, listToRatVec_matVec, listToRatVec_matVec] at heq
        let vq : Fin k → ℚ := listToRatVec k vpos - listToRatVec k vneg
        have hvq_ne : vq ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0)
        have h1v_q : (1 - Mq) *ᵥ vq = 0 := by
          dsimp only [vq]
          rw [sub_mulVec, one_mulVec, mulVec_sub]
          ext i
          have hi := congr_fun heq i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
          linarith
        let vr : Fin k → ℝ := fun i ↦ (vq i : ℝ)
        have hvr_ne : vr ≠ 0 := fun h0 ↦ hvq_ne (by
          ext i; exact Rat.cast_eq_zero.mp (congr_fun h0 i))
        have h1v_r : (1 - (trimWFA A).totalMatrix) *ᵥ vr = 0 := by
          ext i
          have hi := congr_fun h1v_q i
          rw [hMreal]
          simp only [mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply,
            vr, Pi.zero_apply] at hi ⊢
          have hcast :
              ∑ j : Fin k, ((if i = j then (1 : ℝ) else 0) - (Mq i j : ℝ)) * (vq j : ℝ) =
              ((∑ j : Fin k, ((if i = j then (1 : ℚ) else 0) - Mq i j) * vq j : ℚ) : ℝ) := by
            push_cast
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hij : i = j <;> simp [hij]
          rw [hcast, hi, Rat.cast_zero]
        have hdet0 : (1 - (trimWFA A).totalMatrix).det = 0 :=
          Matrix.exists_mulVec_eq_zero_iff.mp ⟨vr, hvr_ne, h1v_r⟩
        intro hfin
        rw [isFiniteMass_iff, ← hser] at hfin
        have hrad := (trimWFA A).spectralRadius_lt_one_of_summable_of_isTrim hnn htrim hfin
        exact det_one_sub_ne_zero_of_matrixSpectralRadius_lt_one
          ((trimWFA A).totalMatrix_nonneg hnn) hrad hdet0

private def ratMatToNNList {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ) : List (List NNRatFrac) :=
  (List.range k).map fun i ↦ (List.range k).map fun j ↦
    if hi : i < k then
      if hj : j < k then NNRatFrac.ofRat (M ⟨i, hi⟩ ⟨j, hj⟩) else NNRatFrac.ofNat 0
    else NNRatFrac.ofNat 0

private def ratVecToNNList {k : ℕ} (v : Fin k → ℚ) : List NNRatFrac :=
  (List.range k).map fun i ↦
    if hi : i < k then NNRatFrac.ofRat (v ⟨i, hi⟩) else NNRatFrac.ofNat 0

private theorem listToRatMat_ratMatToNNList {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ)
    (hnn : ∀ i j, 0 ≤ M i j) :
    listToRatMat k (ratMatToNNList M) = M := by
  ext i j
  simp only [listToRatMat, Matrix.of_apply, ratMatToNNList, getNN2_eq, getNN_eq, List.getElem?_map,
    List.getElem?_range i.2, List.getElem?_range j.2, Option.map_some, Option.getD_some,
    i.2, j.2, ↓reduceDIte]
  exact NNRatFrac.toRat_ofRat (hnn i j)

private theorem isSquareMat_ratMatToNNList {k : ℕ} (M : Matrix (Fin k) (Fin k) ℚ) :
    isSquareMat k (ratMatToNNList M) = true := by
  simp [isSquareMat, ratMatToNNList, listAll_eq_true_iff]

private theorem listToRatVec_ratVecToNNList {k : ℕ} (v : Fin k → ℚ) (hnn : ∀ i, 0 ≤ v i) :
    listToRatVec k (ratVecToNNList v) = v := by
  ext i
  simp only [listToRatVec, ratVecToNNList, getNN_eq, List.getElem?_map, List.getElem?_range i.2,
    Option.map_some, Option.getD_some, i.2, ↓reduceDIte]
  exact NNRatFrac.toRat_ofRat (hnn i)

private theorem rfindOpt_checkMassCert_dom (A : RatNonnegAffineCRA) :
    (Nat.rfindOpt (checkMassCert A)).Dom := by
  rw [Nat.rfindOpt_dom]
  obtain ⟨hnn, htrim, hser, hlam, hmat, hgam⟩ := trimWFA_spec A
  let k := (activeIndices A).length
  let Mq : Matrix (Fin k) (Fin k) ℚ := listToRatMat k (trimMatList A)
  by_cases hdet : (1 - Mq).det = 0
  · obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let vpos : Fin k → ℚ := fun i ↦ max (v i) 0
    let vneg : Fin k → ℚ := fun i ↦ max (-v i) 0
    have hvp_nn : ∀ i, 0 ≤ vpos i := fun i ↦ le_max_right _ _
    have hvn_nn : ∀ i, 0 ≤ vneg i := fun i ↦ le_max_right _ _
    have hv_sub : v = vpos - vneg := by
      ext i; dsimp only [vpos, vneg, Pi.sub_apply]
      rcases le_total 0 (v i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hv_ne' : vpos ≠ vneg := fun h ↦ hv_ne (by rw [hv_sub, h, sub_self])
    have hv_eq : vpos + Mq *ᵥ vneg = vneg + Mq *ᵥ vpos := by
      rw [hv_sub, sub_mulVec, one_mulVec, mulVec_sub] at hv0
      ext i
      have hi := congr_fun hv0 i
      simp only [Pi.sub_apply, Pi.zero_apply, Pi.add_apply] at hi ⊢
      linarith
    let vpL := ratVecToNNList vpos
    let vnL := ratVecToNNList vneg
    let cert : MassCert := Sum.inr (Sum.inr (vpL, vnL))
    refine ⟨Encodable.encode cert, none, ?_⟩
    unfold checkMassCert
    rw [Encodable.encodek]
    dsimp only [cert, checkCertCase3, checkCertCase3Aux]
    have hlen1 : vpL.length = (activeIndices A).length := by simp [vpL, ratVecToNNList, k]
    have hlen2 : vnL.length = (activeIndices A).length := by simp [vnL, ratVecToNNList, k]
    have heqL : vecEqList (activeIndices A).length
        (vecAddList (activeIndices A).length vpL
          (matVecList (activeIndices A).length (trimMatList A) vnL))
        (vecAddList (activeIndices A).length vnL
          (matVecList (activeIndices A).length (trimMatList A) vpL)) =
        true := by
      change vecEqList k (vecAddList k vpL (matVecList k (trimMatList A) vnL))
        (vecAddList k vnL (matVecList k (trimMatList A) vpL)) = true
      rw [vecEqList_iff, listToRatVec_add, listToRatVec_add, listToRatVec_matVec,
        listToRatVec_matVec, listToRatVec_ratVecToNNList vpos hvp_nn,
        listToRatVec_ratVecToNNList vneg hvn_nn]
      exact hv_eq
    have hneL : vecEqList (activeIndices A).length vpL vnL = false := by
      change vecEqList k vpL vnL = false
      rw [Bool.eq_false_iff]
      intro h1
      rw [vecEqList_iff, listToRatVec_ratVecToNNList vpos hvp_nn,
        listToRatVec_ratVecToNNList vneg hvn_nn] at h1
      exact hv_ne' h1
    simp [hlen1, hlen2, heqL, hneL]
  · let Uq : Matrix (Fin k) (Fin k) ℚ := (1 - Mq)⁻¹
    have h1Uq : (1 - Mq) * Uq = 1 :=
      Matrix.mul_nonsing_inv (1 - Mq) (isUnit_iff_ne_zero.mpr hdet)
    by_cases hUnn : ∀ i j : Fin k, 0 ≤ Uq i j
    · let UL := ratMatToNNList Uq
      let cert : MassCert := Sum.inl UL
      refine ⟨Encodable.encode cert, some (vecDotList (activeIndices A).length (trimLamList A)
        (matVecList (activeIndices A).length UL (trimGamList A))), ?_⟩
      unfold checkMassCert
      rw [Encodable.encodek]
      dsimp only [cert, checkCertCase1, checkCertCase1Aux]
      have hsq : isSquareMat (activeIndices A).length UL = true := isSquareMat_ratMatToNNList Uq
      have heqL : matEqList (activeIndices A).length
          (matAddList (activeIndices A).length (idMatList (activeIndices A).length)
            (matMulList (activeIndices A).length (trimMatList A) UL)) UL = true := by
        change matEqList k (matAddList k (idMatList k) (matMulList k (trimMatList A) UL)) UL = true
        rw [matEqList_iff, listToRatMat_add, listToRatMat_id, listToRatMat_mul,
          listToRatMat_ratMatToNNList Uq hUnn]
        rw [sub_mul, Matrix.one_mul] at h1Uq
        exact eq_of_sub_eq_zero (by rw [← h1Uq]; abel)
      simp [hsq, heqL]
    · push Not at hUnn
      obtain ⟨i₀, j₀, hneg⟩ := hUnn
      let Upos : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j ↦ max (Uq i j) 0
      let Uneg : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j ↦ max (-Uq i j) 0
      have hUp_nn : ∀ i j, 0 ≤ Upos i j := fun i j ↦ le_max_right _ _
      have hUn_nn : ∀ i j, 0 ≤ Uneg i j := fun i j ↦ le_max_right _ _
      have hU_sub : Uq = Upos - Uneg := by
        ext i j; dsimp only [Upos, Uneg, Matrix.sub_apply, Matrix.of_apply]
        rcases le_total 0 (Uq i j) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      have hU_eq : Upos + Mq * Uneg = 1 + (Uneg + Mq * Upos) := by
        rw [hU_sub, sub_mul, Matrix.one_mul, mul_sub] at h1Uq
        exact eq_of_sub_eq_zero (by
          calc Upos + Mq * Uneg - (1 + (Uneg + Mq * Upos))
              = (Upos - Uneg - (Mq * Upos - Mq * Uneg)) - 1 := by abel
            _ = 0 := by rw [h1Uq, sub_self])
      have hlt0 : Upos i₀ j₀ < Uneg i₀ j₀ := by
        dsimp only [Upos, Uneg, Matrix.of_apply]
        rw [max_eq_right hneg.le, max_eq_left (by linarith)]
        linarith
      let UpL := ratMatToNNList Upos
      let UnL := ratMatToNNList Uneg
      let cert : MassCert := Sum.inr (Sum.inl (UpL, UnL))
      refine ⟨Encodable.encode cert, none, ?_⟩
      unfold checkMassCert
      rw [Encodable.encodek]
      dsimp only [cert, checkCertCase2, checkCertCase2Aux]
      have hsq1 : isSquareMat (activeIndices A).length UpL = true :=
        isSquareMat_ratMatToNNList Upos
      have hsq2 : isSquareMat (activeIndices A).length UnL = true :=
        isSquareMat_ratMatToNNList Uneg
      have heqL : matEqList (activeIndices A).length
          (matAddList (activeIndices A).length UpL
            (matMulList (activeIndices A).length (trimMatList A) UnL))
          (matAddList (activeIndices A).length (idMatList (activeIndices A).length)
            (matAddList (activeIndices A).length UnL
              (matMulList (activeIndices A).length (trimMatList A) UpL))) = true := by
        change matEqList k (matAddList k UpL (matMulList k (trimMatList A) UnL))
          (matAddList k (idMatList k) (matAddList k UnL (matMulList k (trimMatList A) UpL))) = true
        rw [matEqList_iff, listToRatMat_add, listToRatMat_add, listToRatMat_add,
          listToRatMat_id, listToRatMat_mul, listToRatMat_mul,
          listToRatMat_ratMatToNNList Upos hUp_nn, listToRatMat_ratMatToNNList Uneg hUn_nn]
        exact hU_eq
      have hltL : matHasLtList (activeIndices A).length UpL UnL = true := by
        change matHasLtList k UpL UnL = true
        rw [matHasLtList_iff, listToRatMat_ratMatToNNList Upos hUp_nn,
          listToRatMat_ratMatToNNList Uneg hUn_nn]
        exact ⟨i₀, j₀, hlt0⟩
      simp [hsq1, hsq2, heqL, hltL]

/-! ### `Primrec` verification of `checkMassCert` -/

private theorem primrec_isSquareMat : Primrec₂ isSquareMat := by
  have h : Primrec (fun p : ℕ × List (List NNRatFrac) ↦ isSquareMat p.1 p.2) :=
    (Primrec.and.comp
      (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst)
        (Primrec.const true) (Primrec.const false))
      (primrec_listAll.comp (Primrec.list_map Primrec.snd
        (Primrec.ite
          (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
          (Primrec.const true) (Primrec.const false)).to₂))).of_eq fun ⟨k, U⟩ ↦ by
      simp [isSquareMat]
  exact h.to₂

private theorem primrec_idMatList : Primrec idMatList :=
  Primrec.list_map primrec_listRange
    (Primrec.list_map (primrec_listRange.comp Primrec.fst)
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const (NNRatFrac.ofNat 1)) (Primrec.const (NNRatFrac.ofNat 0))).to₂).to₂

private theorem primrec_matZip {β : Type*} [Primcodable β] {op : NNRatFrac → NNRatFrac → β}
    (hop : Primrec₂ op) :
    Primrec (fun p : ℕ × (List (List NNRatFrac) × List (List NNRatFrac)) ↦
      (listRange p.1).map fun i ↦ (listRange p.1).map fun j ↦
        op (getNN2 p.2.1 i j) (getNN2 p.2.2 i j)) :=
  Primrec.list_map (primrec_listRange.comp Primrec.fst)
    (Primrec.list_map (primrec_listRange.comp (Primrec.fst.comp Primrec.fst))
      (hop.comp
        (primrec_getNN2.comp (Primrec.pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
        (primrec_getNN2.comp (Primrec.pair
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))).to₂).to₂

private theorem primrec_matAddList :
    Primrec (fun p : ℕ × (List (List NNRatFrac) × List (List NNRatFrac)) ↦
      matAddList p.1 p.2.1 p.2.2) :=
  primrec_matZip primrec_nnAdd

private theorem primrec_matMulList :
    Primrec (fun p : ℕ × (List (List NNRatFrac) × List (List NNRatFrac)) ↦
      matMulList p.1 p.2.1 p.2.2) := by
  have hinner : Primrec₂ (fun (q : ((ℕ × (List (List NNRatFrac) × List (List NNRatFrac))) × ℕ) × ℕ)
      (r : ℕ) ↦ (getNN2 q.1.1.2.1 q.1.2 r).mul (getNN2 q.1.1.2.2 r q.2)) :=
    (primrec_nnMul.comp
      (primrec_getNN2.comp (Primrec.pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)))
      (primrec_getNN2.comp (Primrec.pair
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))))).to₂
  exact Primrec.list_map (primrec_listRange.comp Primrec.fst)
    (Primrec.list_map (primrec_listRange.comp (Primrec.fst.comp Primrec.fst))
      (primrec_nnSumList.comp (Primrec.list_map
        (primrec_listRange.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) hinner)).to₂).to₂

private theorem primrec_matVecList :
    Primrec (fun p : ℕ × (List (List NNRatFrac) × List NNRatFrac) ↦
      matVecList p.1 p.2.1 p.2.2) :=
  Primrec.list_map (primrec_listRange.comp Primrec.fst)
    (primrec_nnSumList.comp (Primrec.list_map
      (primrec_listRange.comp (Primrec.fst.comp Primrec.fst))
      (primrec_nnMul.comp
        (primrec_getNN2.comp (Primrec.pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
        (primrec_getNN.comp
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          Primrec.snd)).to₂)).to₂

private theorem primrec_vecAddList :
    Primrec (fun p : ℕ × (List NNRatFrac × List NNRatFrac) ↦ vecAddList p.1 p.2.1 p.2.2) :=
  Primrec.list_map (primrec_listRange.comp Primrec.fst)
    (primrec_nnAdd.comp
      (primrec_getNN.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
      (primrec_getNN.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to₂

private theorem primrec_vecDotList :
    Primrec (fun p : ℕ × (List NNRatFrac × List NNRatFrac) ↦ vecDotList p.1 p.2.1 p.2.2) :=
  primrec_nnSumList.comp (Primrec.list_map (primrec_listRange.comp Primrec.fst)
    (primrec_nnMul.comp
      (primrec_getNN.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
      (primrec_getNN.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to₂)

private theorem primrec_matEqList :
    Primrec (fun p : ℕ × (List (List NNRatFrac) × List (List NNRatFrac)) ↦
      matEqList p.1 p.2.1 p.2.2) :=
  (primrec_listAll.comp (Primrec.list_map (primrec_matZip primrec_nnEqb)
    (primrec_listAll.comp Primrec.snd).to₂)).of_eq fun ⟨_, _, _⟩ ↦ by
      simp [matEqList, List.map_map, Function.comp_def]

private theorem primrec_matHasLtList :
    Primrec (fun p : ℕ × (List (List NNRatFrac) × List (List NNRatFrac)) ↦
      matHasLtList p.1 p.2.1 p.2.2) :=
  (primrec_listAny.comp (Primrec.list_map (primrec_matZip primrec_nnLtb)
    (primrec_listAny.comp Primrec.snd).to₂)).of_eq fun ⟨_, _, _⟩ ↦ by
      simp [matHasLtList, List.map_map, Function.comp_def]

private theorem primrec_vecEqList :
    Primrec (fun p : ℕ × (List NNRatFrac × List NNRatFrac) ↦ vecEqList p.1 p.2.1 p.2.2) :=
  primrec_listAll.comp (Primrec.list_map (primrec_listRange.comp Primrec.fst)
    (primrec_nnEqb.comp
      (primrec_getNN.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
      (primrec_getNN.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to₂)

private theorem primrec_checkCertCase1Aux :
    Primrec (fun q : ((ℕ × List (List NNRatFrac)) × (List NNRatFrac × List NNRatFrac)) ×
        List (List NNRatFrac) ↦
      checkCertCase1Aux q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2) := by
  let S := ((ℕ × List (List NNRatFrac)) × (List NNRatFrac × List NNRatFrac)) × List (List NNRatFrac)
  have hk : Primrec (fun q : S ↦ q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hM : Primrec (fun q : S ↦ q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hlam : Primrec (fun q : S ↦ q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hgam : Primrec (fun q : S ↦ q.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hU : Primrec (fun q : S ↦ q.2) := Primrec.snd
  have hId := primrec_idMatList.comp hk
  have hMU := primrec_matMulList.comp (Primrec.pair hk (Primrec.pair hM hU))
  have hAdd := primrec_matAddList.comp (Primrec.pair hk (Primrec.pair hId hMU))
  have hEq := primrec_matEqList.comp (Primrec.pair hk (Primrec.pair hAdd hU))
  have hSq := primrec_isSquareMat.comp hk hU
  have hcond := Primrec.eq.comp (Primrec.and.comp hSq hEq) (Primrec.const true)
  have hUgam := primrec_matVecList.comp (Primrec.pair hk (Primrec.pair hU hgam))
  have hval := Primrec.option_some.comp (Primrec.option_some.comp
    (primrec_vecDotList.comp (Primrec.pair hk (Primrec.pair hlam hUgam))))
  exact (Primrec.ite hcond hval (Primrec.const none)).of_eq fun _ ↦ by simp [checkCertCase1Aux]

private theorem primrec_checkCertCase1 : Primrec₂ checkCertCase1 := by
  have hk : Primrec (fun A : RatNonnegAffineCRA ↦ (activeIndices A).length) :=
    Primrec.list_length.comp primrec_activeIndices
  refine (primrec_checkCertCase1Aux.comp (Primrec.pair
    (Primrec.pair (Primrec.pair (hk.comp Primrec.fst) (primrec_trimMatList.comp Primrec.fst))
      (Primrec.pair (primrec_trimLamList.comp Primrec.fst) (primrec_trimGamList.comp Primrec.fst)))
    Primrec.snd)).of_eq fun _ ↦ rfl

private theorem primrec_checkCertCase2Aux :
    Primrec (fun q : (ℕ × List (List NNRatFrac)) ×
        (List (List NNRatFrac) × List (List NNRatFrac)) ↦
      checkCertCase2Aux q.1.1 q.1.2 q.2) := by
  let S := (ℕ × List (List NNRatFrac)) × (List (List NNRatFrac) × List (List NNRatFrac))
  have hk : Primrec (fun q : S ↦ q.1.1) := Primrec.fst.comp Primrec.fst
  have hM : Primrec (fun q : S ↦ q.1.2) := Primrec.snd.comp Primrec.fst
  have hUp : Primrec (fun q : S ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hUn : Primrec (fun q : S ↦ q.2.2) := Primrec.snd.comp Primrec.snd
  have hId := primrec_idMatList.comp hk
  have hMUn := primrec_matMulList.comp (Primrec.pair hk (Primrec.pair hM hUn))
  have hMUp := primrec_matMulList.comp (Primrec.pair hk (Primrec.pair hM hUp))
  have hL := primrec_matAddList.comp (Primrec.pair hk (Primrec.pair hUp hMUn))
  have hR0 := primrec_matAddList.comp (Primrec.pair hk (Primrec.pair hUn hMUp))
  have hR := primrec_matAddList.comp (Primrec.pair hk (Primrec.pair hId hR0))
  have hEq := primrec_matEqList.comp (Primrec.pair hk (Primrec.pair hL hR))
  have hLt := primrec_matHasLtList.comp (Primrec.pair hk (Primrec.pair hUp hUn))
  have hSq := Primrec.and.comp (primrec_isSquareMat.comp hk hUp) (primrec_isSquareMat.comp hk hUn)
  have hcond := Primrec.eq.comp
    (Primrec.and.comp (Primrec.and.comp hSq hEq) hLt) (Primrec.const true)
  exact (Primrec.ite hcond (Primrec.const (some none)) (Primrec.const none)).of_eq fun _ ↦ by
    simp [checkCertCase2Aux]

private theorem primrec_checkCertCase2 : Primrec₂ checkCertCase2 := by
  have hk : Primrec (fun A : RatNonnegAffineCRA ↦ (activeIndices A).length) :=
    Primrec.list_length.comp primrec_activeIndices
  refine (primrec_checkCertCase2Aux.comp (Primrec.pair
    (Primrec.pair (hk.comp Primrec.fst) (primrec_trimMatList.comp Primrec.fst))
    Primrec.snd)).of_eq fun _ ↦ rfl

private theorem primrec_checkCertCase3Aux :
    Primrec (fun q : (ℕ × List (List NNRatFrac)) × (List NNRatFrac × List NNRatFrac) ↦
      checkCertCase3Aux q.1.1 q.1.2 q.2) := by
  let S := (ℕ × List (List NNRatFrac)) × (List NNRatFrac × List NNRatFrac)
  have hk : Primrec (fun q : S ↦ q.1.1) := Primrec.fst.comp Primrec.fst
  have hM : Primrec (fun q : S ↦ q.1.2) := Primrec.snd.comp Primrec.fst
  have hvp : Primrec (fun q : S ↦ q.2.1) := Primrec.fst.comp Primrec.snd
  have hvn : Primrec (fun q : S ↦ q.2.2) := Primrec.snd.comp Primrec.snd
  have hlen1 : Primrec (fun q : S ↦ decide (q.2.1.length = q.1.1)) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp hvp) hk)
      (Primrec.const true) (Primrec.const false)).of_eq fun _ ↦ by simp
  have hlen2 : Primrec (fun q : S ↦ decide (q.2.2.length = q.1.1)) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp hvn) hk)
      (Primrec.const true) (Primrec.const false)).of_eq fun _ ↦ by simp
  have hMvn := primrec_matVecList.comp (Primrec.pair hk (Primrec.pair hM hvn))
  have hMvp := primrec_matVecList.comp (Primrec.pair hk (Primrec.pair hM hvp))
  have hL := primrec_vecAddList.comp (Primrec.pair hk (Primrec.pair hvp hMvn))
  have hR := primrec_vecAddList.comp (Primrec.pair hk (Primrec.pair hvn hMvp))
  have hEq := primrec_vecEqList.comp (Primrec.pair hk (Primrec.pair hL hR))
  have hNe := Primrec.not.comp (primrec_vecEqList.comp (Primrec.pair hk (Primrec.pair hvp hvn)))
  have hcond := Primrec.eq.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hlen1 hlen2) hEq) hNe)
    (Primrec.const true)
  exact (Primrec.ite hcond (Primrec.const (some none)) (Primrec.const none)).of_eq fun _ ↦ by
    simp [checkCertCase3Aux]

private theorem primrec_checkCertCase3 : Primrec₂ checkCertCase3 := by
  have hk : Primrec (fun A : RatNonnegAffineCRA ↦ (activeIndices A).length) :=
    Primrec.list_length.comp primrec_activeIndices
  refine (primrec_checkCertCase3Aux.comp (Primrec.pair
    (Primrec.pair (hk.comp Primrec.fst) (primrec_trimMatList.comp Primrec.fst))
    Primrec.snd)).of_eq fun _ ↦ rfl

private theorem primrec₂_checkMassCert : Primrec₂ checkMassCert := by
  have hcase23 : Primrec₂ (fun (A : RatNonnegAffineCRA)
      (s : Sum (List (List NNRatFrac) × List (List NNRatFrac))
        (List NNRatFrac × List NNRatFrac)) ↦
      Sum.casesOn (motive := fun _ ↦ Option (Option NNRatFrac)) s
        (checkCertCase2 A) (checkCertCase3 A)) :=
    (Primrec.sumCasesOn Primrec.snd
      (primrec_checkCertCase2.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (primrec_checkCertCase3.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂
  have hcert : Primrec₂ (fun (A : RatNonnegAffineCRA) (cert : MassCert) ↦
      Sum.casesOn (motive := fun _ ↦ Option (Option NNRatFrac)) cert
        (checkCertCase1 A)
        (fun s ↦ Sum.casesOn (motive := fun _ ↦ Option (Option NNRatFrac)) s
          (checkCertCase2 A) (checkCertCase3 A))) :=
    (Primrec.sumCasesOn Primrec.snd
      (primrec_checkCertCase1.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (hcase23.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂
  have hsome : Primrec₂ (fun (p : RatNonnegAffineCRA × ℕ) (cert : MassCert) ↦
      Sum.casesOn (motive := fun _ ↦ Option (Option NNRatFrac)) cert
        (checkCertCase1 p.1)
        (fun s ↦ Sum.casesOn (motive := fun _ ↦ Option (Option NNRatFrac)) s
          (checkCertCase2 p.1) (checkCertCase3 p.1))) :=
    (hcert.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have h : Primrec (fun p : RatNonnegAffineCRA × ℕ ↦ checkMassCert p.1 p.2) :=
    (Primrec.option_casesOn
      ((Primrec.decode (α := MassCert)).comp Primrec.snd)
      (Primrec.const none) hsome).of_eq fun ⟨A, n⟩ ↦ by
        dsimp only
        unfold checkMassCert
        cases Encodable.decode (α := MassCert) n with
        | none => rfl
        | some cert => cases cert with
          | inl U => rfl
          | inr s => cases s <;> rfl
  exact h.to₂

end CertVerification

/-! ### Theorem `thm:affine-decidable`: Computable total mass and decidability -/

section AffineDecidableMain

/-- Exact total-mass computation for rational nonnegative affine CRAs (`thm:affine-decidable`,
`main.tex:464-484`): returns `some m` (with `HasSum A.toCRA.semantics m.toReal`) when the total
mass converges, and `none` when it diverges. -/
noncomputable def computeMass (A : RatNonnegAffineCRA) : Option NNRatFrac :=
  (Nat.rfindOpt (checkMassCert A)).get (rfindOpt_checkMassCert_dom A)

/-- **Theorem `thm:affine-decidable`** (`main.tex:464-484`): `computeMass` is formally
`Computable`. -/
theorem computable_computeMass : Computable computeMass :=
  (Partrec.rfindOpt primrec₂_checkMassCert.to_comp).of_eq fun A ↦
    (Part.some_get (rfindOpt_checkMassCert_dom A)).symm

/-- Soundness of `computeMass`: whenever `computeMass A = some m`, the CRA series converges to
`m.toReal`. -/
theorem computeMass_sound_some (A : RatNonnegAffineCRA) (m : NNRatFrac)
    (h : computeMass A = some m) : HasSum A.toCRA.semantics m.toReal := by
  have hmem : some m ∈ Nat.rfindOpt (checkMassCert A) := by
    rw [← h]; exact Part.get_mem (rfindOpt_checkMassCert_dom A)
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hmem
  exact checkMassCert_sound A n (some m) hn

/-- Soundness of `computeMass` on divergence: `computeMass A = none` implies the CRA does not have
finite mass. -/
theorem computeMass_sound_none (A : RatNonnegAffineCRA) (h : computeMass A = none) :
    ¬IsFiniteMass A.toCRA.semantics := by
  have hmem : (none : Option NNRatFrac) ∈ Nat.rfindOpt (checkMassCert A) := by
    rw [← h]; exact Part.get_mem (rfindOpt_checkMassCert_dom A)
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hmem
  exact checkMassCert_sound A n none hn

/-- Complete characterization of `computeMass`: `(computeMass A).isSome = true` if and only if
`A.toCRA.semantics` has finite mass. -/
theorem computeMass_isSome_iff (A : RatNonnegAffineCRA) :
    (computeMass A).isSome = true ↔ IsFiniteMass A.toCRA.semantics := by
  cases h : computeMass A with
  | none =>
    simp [computeMass_sound_none A h]
  | some m =>
    simp only [Option.isSome_some, true_iff, isFiniteMass_iff]
    exact (computeMass_sound_some A m h).summable

/-- Complete characterization of stochasticity via `computeMass`. -/
theorem computeMass_stochastic_iff (A : RatNonnegAffineCRA) :
    (match computeMass A with | some m => m.eqb (NNRatFrac.ofNat 1) | none => false) = true ↔
      IsStochastic A.toCRA.semantics := by
  have hnn : ∀ w, 0 ≤ A.toCRA.semantics w := by
    obtain ⟨hWnn, _, hser, _, _, _⟩ := trimWFA_spec A
    rw [← hser]
    exact (trimWFA A).series_nonneg hWnn
  cases h : computeMass A with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    intro hst
    exact computeMass_sound_none A h (isFiniteMass_iff.mpr hst.summable)
  | some m =>
    simp only [NNRatFrac.eqb_eq_true_iff, NNRatFrac.toRat_ofNat, Nat.cast_one]
    have hsum := computeMass_sound_some A m h
    constructor
    · intro hm1
      have hm1r : m.toReal = 1 := by rw [NNRatFrac.toReal_eq_cast, hm1, Rat.cast_one]
      rw [hm1r] at hsum
      exact isStochastic_mk hnn hsum
    · intro hst
      have heq : m.toReal = 1 := hsum.unique hst.hasSum
      rw [NNRatFrac.toReal_eq_cast] at heq
      exact_mod_cast heq

/-- **Decidability of finite mass** for rational nonnegative affine CRAs (`thm:affine-decidable`,
`main.tex:464-484`). -/
theorem nonnegAffineCRA_finiteMass_computable :
    ComputablePred (fun A : RatNonnegAffineCRA ↦ IsFiniteMass A.toCRA.semantics) := by
  classical
  refine Computable.computablePred ?_
  exact (Primrec.option_isSome.to_comp.comp computable_computeMass).of_eq fun A ↦ by
    by_cases h : IsFiniteMass A.toCRA.semantics
    · simp [h, (computeMass_isSome_iff A).mpr h]
    · have hne : (computeMass A).isSome = false := by
        rw [Bool.eq_false_iff]; intro ht; exact h ((computeMass_isSome_iff A).mp ht)
      simp [h, hne]

/-- **Decidability of stochasticity** for rational nonnegative affine CRAs (`thm:affine-decidable`,
`main.tex:519-522`). -/
theorem nonnegAffineCRA_stochastic_computable :
    ComputablePred (fun A : RatNonnegAffineCRA ↦ IsStochastic A.toCRA.semantics) := by
  classical
  have hcomp : Computable (fun A : RatNonnegAffineCRA ↦
      Option.casesOn (motive := fun _ ↦ Bool) (computeMass A) false
        (fun m ↦ m.eqb (NNRatFrac.ofNat 1))) :=
    Computable.option_casesOn computable_computeMass (Computable.const false)
      (primrec_nnEqb.to_comp.comp Computable.snd (Computable.const (NNRatFrac.ofNat 1))).to₂
  refine Computable.computablePred (hcomp.of_eq fun A ↦ ?_)
  have hiff := computeMass_stochastic_iff A
  by_cases h : IsStochastic A.toCRA.semantics
  · have ht := hiff.mpr h
    cases hm : computeMass A with
    | none => rw [hm] at ht; simp at ht
    | some m => rw [hm] at ht; simp [h, ht]
  · have hf : (match computeMass A with | some m => m.eqb (NNRatFrac.ofNat 1) | none => false) =
        false := by
      rw [Bool.eq_false_iff]; intro ht; exact h (hiff.mp ht)
    cases hm : computeMass A with
    | none => simp [h]
    | some m => rw [hm] at hf; simp [h, hf]

end AffineDecidableMain

end Papers.arxiv_2510_19276
