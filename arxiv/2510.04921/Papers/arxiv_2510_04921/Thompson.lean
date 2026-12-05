module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Cleve, Zhiqian Ding, Luke
   Schaeffer, "Improved Clifford operations in constant commutative depth", arXiv:2510.04921,
   https://arxiv.org/abs/2510.04921. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04921.ThompsonBlocks
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Thompson's Commutator Theorem over `𝔽₂`

This module proves Theorem `thm:commutator` (Thompson 1961) from Section 4.1 of
Cleve–Ding–Schaeffer (`arXiv:2510.04921`): every `n × n` binary matrix with `n ≥ 3` and
determinant `1` is a commutator `P Q P⁻¹ Q⁻¹` in `GL (Fin n) (ZMod 2)`.

## Main results

* `thm_commutator`: every `M : GL (Fin n) (ZMod 2)` with `3 ≤ n` is a group commutator.
* `thm_commutator_mat`: matrix form for `M : Matrix (Fin n) (Fin n) (ZMod 2)` with `M.det = 1`.
-/

public section

namespace Papers.arxiv_2510_04921

open Polynomial Matrix
open scoped DirectSum

/-! ### Block-diagonal companion lists and permutation invariance -/

private theorem fromBlocksFin'_apply_val {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) (ZMod 2)) (B : Matrix (Fin b) (Fin b) (ZMod 2))
    (u v : Fin (a + b)) :
    fromBlocksFin' A 0 0 B u v =
      if hu : u.val < a then
        if hv : v.val < a then A ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0
      else if hv : v.val < a then 0
      else B ⟨u.val - a, by omega⟩ ⟨v.val - a, by omega⟩ := by
  rw [fromBlocksFin'_apply]
  cases hu' : finSumFinEquiv.symm u with
  | inl x =>
    have hux : u.val = x.val := by
      simpa using congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hu')
    have hult : u.val < a := by omega
    rw [dite_eq_left hult]
    cases hv' : finSumFinEquiv.symm v with
    | inl y =>
      have hvy : v.val = y.val := by
        simpa using congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hv')
      have hvlt : v.val < a := by omega
      rw [dite_eq_left hvlt]; simp only [Matrix.fromBlocks_apply₁₁]
      congr 1 <;> exact Fin.ext (by dsimp; omega)
    | inr y =>
      have hvy : v.val = a + y.val := by
        simpa using congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hv')
      have hvlt : ¬(v.val < a) := by omega
      rw [dite_eq_right hvlt]; rfl
  | inr x =>
    have hux : u.val = a + x.val := by
      simpa using congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hu')
    have hult : ¬(u.val < a) := by omega
    rw [dite_eq_right hult]
    cases hv' : finSumFinEquiv.symm v with
    | inl y =>
      have hvy : v.val = y.val := by
        simpa using congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hv')
      have hvlt : v.val < a := by omega
      rw [dite_eq_left hvlt]; rfl
    | inr y =>
      have hvy : v.val = a + y.val := by
        simpa using congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).mp hv')
      have hvlt : ¬(v.val < a) := by omega
      rw [dite_eq_right hvlt]; simp only [Matrix.fromBlocks_apply₂₂]
      congr 1 <;> exact Fin.ext (by dsimp; omega)

private abbrev listDeg : List (ZMod 2)[X] → ℕ
  | [] => 0
  | q :: qs => q.natDegree + listDeg qs

private theorem listDeg_append (qs₁ qs₂ : List (ZMod 2)[X]) :
    listDeg (qs₁ ++ qs₂) = listDeg qs₁ + listDeg qs₂ := by
  induction qs₁ with
  | nil => simp [listDeg]
  | cons q qs ih => simp [listDeg, ih, Nat.add_assoc]

private theorem listDeg_perm {qs₁ qs₂ : List (ZMod 2)[X]} (h : qs₁.Perm qs₂) :
    listDeg qs₁ = listDeg qs₂ := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [listDeg, ih]
  | swap x y l => simp [listDeg]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def blockDiagCompList : (qs : List (ZMod 2)[X]) →
    Matrix (Fin (listDeg qs)) (Fin (listDeg qs)) (ZMod 2)
  | [] => 1
  | q :: qs => fromBlocksFin' (companionMat q.natDegree q) 0 0 (blockDiagCompList qs)

private theorem det_fromBlocksFin'_diag {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) (ZMod 2)) (B : Matrix (Fin b) (Fin b) (ZMod 2)) :
    (fromBlocksFin' A 0 0 B).det = A.det * B.det := by
  have h : fromBlocksFin' A 0 0 B =
      (Matrix.fromBlocks A 0 0 B).reindex finSumFinEquiv finSumFinEquiv := by
    ext i j; rw [fromBlocksFin'_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [h, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

private theorem det_companionMat_eq_coeff_zero {d : ℕ} (hd : 1 ≤ d) (p : (ZMod 2)[X]) :
    (companionMat d p).det = p.coeff 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Matrix.det_succ_row_zero (companionMat (m + 1) p)]
  rw [Finset.sum_eq_single (Fin.last m)]
  · have hneg : (-1 : ZMod 2) ^ (Fin.last m).val = 1 := by
      rw [zmod2_neg, one_pow]
    rw [hneg, one_mul, companionMat_apply, Fin.val_last, ite_eq_left rfl]
    have hsub : ((companionMat (m + 1) p).submatrix Fin.succ (Fin.last m).succAbove) = 1 := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.one_apply, companionMat_apply]
      have hlt : j.castSucc < Fin.last m := Fin.castSucc_lt_last j
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      simp only [Fin.val_castSucc, Fin.val_succ]
      have hne : j.val + 1 ≠ m + 1 := by omega
      rw [ite_eq_right hne]
      have hiff : i.val + 1 = j.val + 1 ↔ i = j := by
        constructor
        · intro h; exact Fin.ext (by omega)
        · rintro rfl; rfl
      simp only [hiff]
    rw [hsub, Matrix.det_one, mul_one]; rfl
  · intro j _ hj
    have hjne : j.val + 1 ≠ m + 1 := by
      intro h; apply hj; exact Fin.ext (by simp; omega)
    have h0 : companionMat (m + 1) p 0 j = 0 := by
      rw [companionMat_apply, ite_eq_right hjne, ite_eq_right (by simp)]
    rw [h0, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem det_blockDiagCompList (qs : List (ZMod 2)[X])
    (hpos : ∀ q ∈ qs, 1 ≤ q.natDegree) :
    (blockDiagCompList qs).det = (qs.map fun q => q.coeff 0).prod := by
  induction qs with
  | nil => simp [blockDiagCompList]
  | cons q qs ih =>
    rw [blockDiagCompList, det_fromBlocksFin'_diag,
      det_companionMat_eq_coeff_zero (hpos q (by simp)),
      ih (fun r hr => hpos r (by simp [hr]))]
    simp

private theorem fromBlocksFin'_reindex {a₁ b₁ a₂ b₂ : ℕ}
    (σa : Fin a₁ ≃ Fin a₂) (σb : Fin b₁ ≃ Fin b₂)
    (A : Matrix (Fin a₁) (Fin a₁) (ZMod 2)) (B : Matrix (Fin b₁) (Fin b₁) (ZMod 2)) :
    Matrix.reindex (finSumFinEquiv.symm.trans ((Equiv.sumCongr σa σb).trans finSumFinEquiv))
      (finSumFinEquiv.symm.trans ((Equiv.sumCongr σa σb).trans finSumFinEquiv))
      (fromBlocksFin' A 0 0 B) =
      fromBlocksFin' (Matrix.reindex σa σa A) 0 0 (Matrix.reindex σb σb B) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, fromBlocksFin'_apply,
    Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

private theorem blockDiagCompList_append_eq (qs₁ qs₂ : List (ZMod 2)[X]) :
    blockDiagCompList (qs₁ ++ qs₂) =
      Matrix.reindex (finCongr (listDeg_append qs₁ qs₂).symm)
        (finCongr (listDeg_append qs₁ qs₂).symm)
        (fromBlocksFin' (blockDiagCompList qs₁) 0 0 (blockDiagCompList qs₂)) := by
  induction qs₁ with
  | nil =>
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, fromBlocksFin'_apply_val]
    have hnot : ∀ x : ℕ, ¬(x < 0) := fun _ => Nat.not_lt_zero _
    simp only [hnot, ↓reduceDIte, Nat.sub_zero]
    rfl
  | cons q qs ih =>
    ext i j
    simp only [List.cons_append, blockDiagCompList, Matrix.reindex_apply, Matrix.submatrix_apply,
      finCongr_symm, finCongr_apply, fromBlocksFin'_apply_val, Fin.val_cast]
    by_cases hi1 : i.val < q.natDegree
    · have hi12 : i.val < q.natDegree + listDeg qs := by omega
      by_cases hj1 : j.val < q.natDegree
      · have hj12 : j.val < q.natDegree + listDeg qs := by omega
        simp only [hi1, hi12, hj1, hj12, ↓reduceDIte]
      · by_cases hj12 : j.val < q.natDegree + listDeg qs
        · simp only [hi1, hi12, hj1, hj12, ↓reduceDIte]
        · simp only [hi1, hi12, hj1, hj12, ↓reduceDIte]
    · by_cases hi12 : i.val < q.natDegree + listDeg qs
      · by_cases hj1 : j.val < q.natDegree
        · have hj12 : j.val < q.natDegree + listDeg qs := by omega
          simp only [hi1, hi12, hj1, hj12, ↓reduceDIte]
        · by_cases hj12 : j.val < q.natDegree + listDeg qs
          · simp only [hi1, hi12, hj1, hj12, ↓reduceDIte]
            rw [ih, Matrix.reindex_apply, Matrix.submatrix_apply, fromBlocksFin'_apply_val]
            have h1 : i.val - q.natDegree < listDeg qs := by omega
            have h2 : j.val - q.natDegree < listDeg qs := by omega
            simp only [finCongr_symm, finCongr_apply, Fin.val_cast, h1, h2, ↓reduceDIte]
          · simp only [hi1, hi12, hj1, hj12, ↓reduceDIte]
            rw [ih, Matrix.reindex_apply, Matrix.submatrix_apply, fromBlocksFin'_apply_val]
            have h1 : i.val - q.natDegree < listDeg qs := by omega
            have h2 : ¬(j.val - q.natDegree < listDeg qs) := by omega
            simp only [finCongr_symm, finCongr_apply, Fin.val_cast, h1, h2, ↓reduceDIte]
      · by_cases hj1 : j.val < q.natDegree
        · have hj12 : j.val < q.natDegree + listDeg qs := by omega
          simp only [hi1, hi12, hj1, hj12, ↓reduceDIte]
        · by_cases hj12 : j.val < q.natDegree + listDeg qs
          · simp only [hi1, hi12, hj1, hj12, ↓reduceDIte]
            rw [ih, Matrix.reindex_apply, Matrix.submatrix_apply, fromBlocksFin'_apply_val]
            have h1 : ¬(i.val - q.natDegree < listDeg qs) := by omega
            have h2 : j.val - q.natDegree < listDeg qs := by omega
            simp only [finCongr_symm, finCongr_apply, Fin.val_cast, h1, h2, ↓reduceDIte]
          · simp only [hi1, hi12, hj1, hj12, ↓reduceDIte]
            rw [ih, Matrix.reindex_apply, Matrix.submatrix_apply, fromBlocksFin'_apply_val]
            have h1 : ¬(i.val - q.natDegree < listDeg qs) := by omega
            have h2 : ¬(j.val - q.natDegree < listDeg qs) := by omega
            simp only [finCongr_symm, finCongr_apply, Fin.val_cast, h1, h2, ↓reduceDIte]
            congr 1 <;> exact Fin.ext (by dsimp only [listDeg]; omega)

private theorem matIsCommutator_blockDiagCompList_append {qs₁ qs₂ : List (ZMod 2)[X]}
    (h₁ : MatIsCommutator (blockDiagCompList qs₁))
    (h₂ : MatIsCommutator (blockDiagCompList qs₂)) :
    MatIsCommutator (blockDiagCompList (qs₁ ++ qs₂)) := by
  rw [blockDiagCompList_append_eq]
  exact matIsCommutator_reindex _ (matIsCommutator_fromBlocksFin' h₁ h₂)

private theorem blockDiagCompList_perm_reindex {qs₁ qs₂ : List (ZMod 2)[X]} (h : qs₁.Perm qs₂) :
    ∃ σ : Fin (listDeg qs₁) ≃ Fin (listDeg qs₂),
      Matrix.reindex σ σ (blockDiagCompList qs₁) = blockDiagCompList qs₂ := by
  induction h with
  | nil => exact ⟨Equiv.refl _, by ext i j; rfl⟩
  | cons q h ih =>
    rcases ih with ⟨σ, hσ⟩
    refine ⟨finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) σ).trans finSumFinEquiv), ?_⟩
    rw [blockDiagCompList, blockDiagCompList, fromBlocksFin'_reindex, hσ]
    congr 1
  | swap y x l =>
    set a := x.natDegree
    set b := y.natDegree
    set c := listDeg l
    let σ : Fin (a + (b + c)) ≃ Fin (b + (a + c)) :=
      { toFun := fun k =>
          if h1 : k.val < a then ⟨b + k.val, by omega⟩
          else if h2 : k.val < a + b then ⟨k.val - a, by omega⟩
          else ⟨k.val, by omega⟩
        invFun := fun k =>
          if h1 : k.val < b then ⟨a + k.val, by omega⟩
          else if h2 : k.val < b + a then ⟨k.val - b, by omega⟩
          else ⟨k.val, by omega⟩
        left_inv := fun k => by
          apply Fin.ext
          dsimp only
          by_cases h1 : k.val < a
          · simp only [h1, ↓reduceDIte, show ¬(b + k.val < b) by omega,
              show b + k.val < b + a by omega]
            omega
          · by_cases h2 : k.val < a + b
            · simp only [h1, h2, ↓reduceDIte, show k.val - a < b by omega]
              omega
            · simp only [h1, h2, ↓reduceDIte, show ¬(k.val < b) by omega,
                show ¬(k.val < b + a) by omega]
        right_inv := fun k => by
          apply Fin.ext
          dsimp only
          by_cases h1 : k.val < b
          · simp only [h1, ↓reduceDIte, show ¬(a + k.val < a) by omega,
              show a + k.val < a + b by omega]
            omega
          · by_cases h2 : k.val < b + a
            · simp only [h1, h2, ↓reduceDIte, show k.val - b < a by omega]
              omega
            · simp only [h1, h2, ↓reduceDIte, show ¬(k.val < a) by omega,
                show ¬(k.val < a + b) by omega] }
    refine ⟨σ, ?_⟩
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [blockDiagCompList, fromBlocksFin'_apply_val]
    by_cases hi1 : i.val < y.natDegree
    · have hσi : (σ.symm i).val = x.natDegree + i.val := by simp [σ, a, b, hi1]
      have hiσ : ¬((σ.symm i).val < x.natDegree) := by omega
      have hiσ2 : (σ.symm i).val - x.natDegree < y.natDegree := by omega
      by_cases hj1 : j.val < y.natDegree
      · have hσj : (σ.symm j).val = x.natDegree + j.val := by simp [σ, a, b, hj1]
        have hjσ : ¬((σ.symm j).val < x.natDegree) := by omega
        have hjσ2 : (σ.symm j).val - x.natDegree < y.natDegree := by omega
        simp only [hi1, hj1, hiσ, hjσ, hiσ2, hjσ2, ↓reduceDIte]
        congr 1 <;> exact Fin.ext (by dsimp; omega)
      · by_cases hj2 : j.val < y.natDegree + x.natDegree
        · have hσj : (σ.symm j).val = j.val - y.natDegree := by simp [σ, a, b, hj1, hj2]
          have hjσ : (σ.symm j).val < x.natDegree := by omega
          simp only [hi1, hj1, hiσ, hjσ, ↓reduceDIte]
        · have hσj : (σ.symm j).val = j.val := by simp [σ, a, b, hj1, hj2]
          have hjσ : ¬((σ.symm j).val < x.natDegree) := by omega
          have hjσ2 : ¬((σ.symm j).val - x.natDegree < y.natDegree) := by omega
          simp only [hi1, hj1, hiσ, hjσ, hiσ2, hjσ2, ↓reduceDIte]
    · by_cases hi2 : i.val < y.natDegree + x.natDegree
      · have hσi : (σ.symm i).val = i.val - y.natDegree := by simp [σ, a, b, hi1, hi2]
        have hiσ : (σ.symm i).val < x.natDegree := by omega
        have hi_sub : i.val - y.natDegree < x.natDegree := by omega
        by_cases hj1 : j.val < y.natDegree
        · have hσj : (σ.symm j).val = x.natDegree + j.val := by simp [σ, a, b, hj1]
          have hjσ : ¬((σ.symm j).val < x.natDegree) := by omega
          simp only [hi1, hj1, hiσ, hjσ, ↓reduceDIte]
        · by_cases hj2 : j.val < y.natDegree + x.natDegree
          · have hσj : (σ.symm j).val = j.val - y.natDegree := by simp [σ, a, b, hj1, hj2]
            have hjσ : (σ.symm j).val < x.natDegree := by omega
            have hj_sub : j.val - y.natDegree < x.natDegree := by omega
            simp only [hi1, hj1, hiσ, hjσ, hi_sub, hj_sub, ↓reduceDIte]
            congr 1 <;> exact Fin.ext (by dsimp; omega)
          · have hσj : (σ.symm j).val = j.val := by simp [σ, a, b, hj1, hj2]
            have hjσ : ¬((σ.symm j).val < x.natDegree) := by omega
            have hj_sub : ¬(j.val - y.natDegree < x.natDegree) := by omega
            simp only [hi1, hj1, hiσ, hjσ, hi_sub, hj_sub, ↓reduceDIte]
      · have hσi : (σ.symm i).val = i.val := by simp [σ, a, b, hi1, hi2]
        have hiσ : ¬((σ.symm i).val < x.natDegree) := by omega
        have hiσ2 : ¬((σ.symm i).val - x.natDegree < y.natDegree) := by omega
        have hi_sub : ¬(i.val - y.natDegree < x.natDegree) := by omega
        by_cases hj1 : j.val < y.natDegree
        · have hσj : (σ.symm j).val = x.natDegree + j.val := by simp [σ, a, b, hj1]
          have hjσ : ¬((σ.symm j).val < x.natDegree) := by omega
          have hjσ2 : (σ.symm j).val - x.natDegree < y.natDegree := by omega
          simp only [hi1, hj1, hiσ, hjσ, hiσ2, hjσ2, ↓reduceDIte]
        · by_cases hj2 : j.val < y.natDegree + x.natDegree
          · have hσj : (σ.symm j).val = j.val - y.natDegree := by simp [σ, a, b, hj1, hj2]
            have hjσ : (σ.symm j).val < x.natDegree := by omega
            have hj_sub : j.val - y.natDegree < x.natDegree := by omega
            simp only [hi1, hj1, hiσ, hjσ, hi_sub, hj_sub, ↓reduceDIte]
          · have hσj : (σ.symm j).val = j.val := by simp [σ, a, b, hj1, hj2]
            have hjσ : ¬((σ.symm j).val < x.natDegree) := by omega
            have hjσ2 : ¬((σ.symm j).val - x.natDegree < y.natDegree) := by omega
            have hj_sub : ¬(j.val - y.natDegree < x.natDegree) := by omega
            simp only [hi1, hj1, hiσ, hjσ, hiσ2, hjσ2, hi_sub, hj_sub, ↓reduceDIte]
            congr 1 <;> exact Fin.ext (by dsimp; omega)
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨σ₁, h₁⟩
    rcases ih₂ with ⟨σ₂, h₂⟩
    refine ⟨σ₁.trans σ₂, ?_⟩
    rw [← h₂, ← h₁]
    ext i j; rfl

private theorem matIsCommutator_blockDiagCompList_perm {qs₁ qs₂ : List (ZMod 2)[X]}
    (h : qs₁.Perm qs₂) (hc : MatIsCommutator (blockDiagCompList qs₁)) :
    MatIsCommutator (blockDiagCompList qs₂) := by
  rcases blockDiagCompList_perm_reindex h with ⟨σ, hσ⟩
  rw [← hσ]
  exact matIsCommutator_reindex σ hc

/-! ### Elementary-divisor normal form over `(ZMod 2)[X]` -/

private theorem zmod2_poly_monic_of_ne_zero {p : (ZMod 2)[X]} (hp : p ≠ 0) : p.Monic := by
  rw [Polynomial.Monic]
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  rcases zmod2_eq_zero_or_one p.leadingCoeff with h0 | h1
  · exact absurd h0 hlc
  · exact h1

private theorem zmod2_poly_one_le_natDegree_of_irreducible {p : (ZMod 2)[X]}
    (hp : Irreducible p) : 1 ≤ p.natDegree := by
  by_contra hlt
  have hd0 : p.natDegree = 0 := by omega
  have hmon : p.Monic := zmod2_poly_monic_of_ne_zero hp.ne_zero
  have hp1 : p = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
    have hlc : p.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hd0] using hmon.leadingCoeff
    rw [hlc, map_one]
  exact hp.not_isUnit (by rw [hp1]; exact isUnit_one)

private theorem aeval_toLin'_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (f : (ZMod 2)[X]) :
    Polynomial.aeval (Matrix.toLin' A) f = Matrix.toLin' (Polynomial.aeval A f) := by
  refine Polynomial.induction_on' f ?_ ?_
  · intro f₁ f₂ h₁ h₂
    rw [map_add, map_add, map_add, h₁, h₂]
  · intro r c
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, map_smul]
    congr 1
    induction r with
    | zero => apply LinearMap.ext; intro v; simp
    | succ r ih =>
      apply LinearMap.ext; intro v
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
      change A *ᵥ (A ^ r *ᵥ v) = (A * A ^ r) *ᵥ v
      rw [Matrix.mulVec_mulVec]

/-- Every `n × n` binary matrix is conjugate in `GL (Fin n) (ZMod 2)` to a block-diagonal
companion matrix `blockDiagCompList qs` where every `q ∈ qs` is a prime power `p^e` (`e ≥ 1`). -/
private theorem exists_conj_blockDiagCompList {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ∃ (qs : List (ZMod 2)[X]) (hsum : listDeg qs = n) (P : GL (Fin n) (ZMod 2)),
      (∀ q ∈ qs, ∃ (p : (ZMod 2)[X]) (e : ℕ), Irreducible p ∧ 1 ≤ e ∧ q = p ^ e) ∧
      P.val * A * (P⁻¹ : GL (Fin n) (ZMod 2)).val =
        Matrix.reindex (finCongr hsum) (finCongr hsum) (blockDiagCompList qs) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let V := Module.AEval' (Matrix.toLin' A)
  have htor : Module.IsTorsion (ZMod 2)[X] V := by
    intro x
    refine ⟨⟨A.charpoly, mem_nonZeroDivisors_of_ne_zero A.charpoly_monic.ne_zero⟩, ?_⟩
    apply (Module.AEval.of (ZMod 2) (Fin n → ZMod 2) (Matrix.toLin' A)).symm.injective
    change (Module.AEval.of (ZMod 2) (Fin n → ZMod 2) (Matrix.toLin' A)).symm (A.charpoly • x) = _
    rw [Module.AEval.of_symm_smul, map_zero]
    change (Polynomial.aeval (Matrix.toLin' A) A.charpoly) _ = 0
    rw [aeval_toLin'_eq, Matrix.aeval_self_charpoly A, map_zero, LinearMap.zero_apply]
  obtain ⟨ι, hfin, p, hp, e, ⟨φ⟩⟩ := Module.equiv_directSum_of_isTorsion htor
  let Q : ι → Type := fun i => (ZMod 2)[X] ⧸ Ideal.span {p i ^ e i}
  let DS := ⨁ i : ι, Q i
  let is : List ι := (Finset.univ.filter fun i : ι => 1 ≤ e i).toList
  have hnd : is.Nodup := Finset.nodup_toList _
  have his_mem : ∀ i : ι, i ∈ is ↔ 1 ≤ e i := by
    intro i; simp [is]
  let qs : List (ZMod 2)[X] := is.map fun i => p i ^ e i
  have hq_monic : ∀ i : ι, (p i ^ e i).Monic := fun i =>
    (zmod2_poly_monic_of_ne_zero (hp i).ne_zero).pow (e i)
  have hq_pos : ∀ i : ι, 1 ≤ e i → 1 ≤ (p i ^ e i).natDegree := by
    intro i hei
    have h1 := zmod2_poly_one_le_natDegree_of_irreducible (hp i)
    rw [(zmod2_poly_monic_of_ne_zero (hp i).ne_zero).natDegree_pow]
    exact Nat.le_mul_of_pos_left _ (by omega) |> le_trans h1
  -- Build a `ZMod 2`-vector family on any list `l : List ι` matching `blockDiagCompList`.
  let gen : (l : List ι) → Fin (listDeg (l.map fun i => p i ^ e i)) → DS := fun l =>
    List.recOn l (fun k => Fin.elim0 k) fun i l' rec k =>
      match finSumFinEquiv.symm k with
      | Sum.inl r =>
          DirectSum.lof (ZMod 2)[X] ι Q i (Ideal.Quotient.mk _ ((X : (ZMod 2)[X]) ^ r.val))
      | Sum.inr s => rec s
  have hgen_mem_supp : ∀ (l : List ι) (k : Fin (listDeg (l.map fun i => p i ^ e i))) (j : ι),
      j ∉ l → gen l k j = 0 := by
    intro l
    induction l with
    | nil => intro k; exact Fin.elim0 k
    | cons i l' ih =>
      intro k j hj
      simp only [List.mem_cons, not_or] at hj
      dsimp only [gen]
      cases finSumFinEquiv.symm k with
      | inl r =>
        exact DirectSum.of_eq_of_ne i j _ hj.1
      | inr s => exact ih s j hj.2
  have hgen_linInd : ∀ (l : List ι), l.Nodup → (∀ i ∈ l, 1 ≤ e i) →
      LinearIndependent (ZMod 2) (gen l) := by
    intro l
    induction l with
    | nil =>
      intro _ _
      rw [Fintype.linearIndependent_iff]
      intro c _ k; exact Fin.elim0 k
    | cons i l' ih =>
      intro hnod hpos
      rw [List.nodup_cons] at hnod
      rw [Fintype.linearIndependent_iff]
      intro c hc
      set d := (p i ^ e i).natDegree
      set m := listDeg (l'.map fun j => p j ^ e j)
      have hsplit : ∑ k : Fin (d + m), c k • gen (i :: l') k =
          (∑ r : Fin d, c (finSumFinEquiv (Sum.inl r)) •
            DirectSum.lof (ZMod 2)[X] ι Q i
              (Ideal.Quotient.mk _ ((X : (ZMod 2)[X]) ^ r.val))) +
          (∑ s : Fin m, c (finSumFinEquiv (Sum.inr s)) • gen l' s) := by
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;>
          simp [gen, d, m]
      change ∑ k : Fin (d + m), c k • gen (i :: l') k = 0 at hc
      rw [hsplit] at hc
      -- Evaluate at coordinate `i` to prove the first `d` coefficients vanish.
      have hc_left : ∀ r : Fin d, c (finSumFinEquiv (Sum.inl r)) = 0 := by
        have hci := congrArg (fun x : DS => x i) hc
        rw [DirectSum.add_apply, DirectSum.zero_apply] at hci
        have hright0 : (∑ s : Fin m, c (finSumFinEquiv (Sum.inr s)) • gen l' s) i = 0 := by
          change DirectSum.component (ZMod 2) ι Q i
            (∑ s : Fin m, c (finSumFinEquiv (Sum.inr s)) • gen l' s) = 0
          rw [map_sum]
          apply Finset.sum_eq_zero; intro s _
          change (c (finSumFinEquiv (Sum.inr s)) • gen l' s) i = 0
          rw [DirectSum.smul_apply, hgen_mem_supp l' s i hnod.1, smul_zero]
        rw [hright0, add_zero] at hci
        let g : (ZMod 2)[X] := ∑ r : Fin d, C (c (finSumFinEquiv (Sum.inl r))) * X ^ r.val
        have hmk0 : Ideal.Quotient.mk (Ideal.span {p i ^ e i}) g = 0 := by
          have hlhs : (∑ r : Fin d, c (finSumFinEquiv (Sum.inl r)) •
              DirectSum.lof (ZMod 2)[X] ι Q i
                (Ideal.Quotient.mk _ ((X : (ZMod 2)[X]) ^ r.val))) i =
              Ideal.Quotient.mk (Ideal.span {p i ^ e i}) g := by
            change DirectSum.component (ZMod 2) ι Q i
              (∑ r : Fin d, c (finSumFinEquiv (Sum.inl r)) •
                DirectSum.lof (ZMod 2)[X] ι Q i
                  (Ideal.Quotient.mk _ ((X : (ZMod 2)[X]) ^ r.val))) = _
            rw [map_sum]
            dsimp only [g]
            rw [map_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            change (c (finSumFinEquiv (Sum.inl r)) •
              DirectSum.lof (ZMod 2)[X] ι Q i
                (Ideal.Quotient.mk _ ((X : (ZMod 2)[X]) ^ r.val))) i = _
            rw [DirectSum.smul_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same,
              ← Polynomial.smul_eq_C_mul]
            exact (map_smul (Ideal.Quotient.mkₐ (ZMod 2) (Ideal.span {p i ^ e i})) _ _).symm
          rw [← hlhs]; exact hci
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk0
        have hg0 : g = 0 := by
          by_contra hne
          rcases hmk0 with ⟨u, hu⟩
          have hune : u ≠ 0 := fun h => hne (by rw [hu, h, mul_zero])
          have hle : d ≤ g.natDegree := by
            rw [hu, (hq_monic i).natDegree_mul' hune]; omega
          have hlt : g.natDegree < d := by
            have hdpos : 1 ≤ d := hq_pos i (hpos i (by simp))
            refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
            rw [Finset.fold_max_lt]
            refine ⟨by omega, fun r _ => ?_⟩
            dsimp only [Function.comp_apply]
            by_cases hcr : c (finSumFinEquiv (Sum.inl r)) = 0
            · rw [hcr, map_zero, zero_mul, Polynomial.natDegree_zero]; omega
            · rw [Polynomial.natDegree_C_mul_X_pow _ _ hcr]; exact r.isLt
          omega
        intro r
        have hcr := congrArg (fun f : (ZMod 2)[X] => f.coeff r.val) hg0
        rw [Polynomial.coeff_zero, coeff_finset_sum] at hcr
        simp only [Polynomial.coeff_C_mul_X_pow] at hcr
        rw [Finset.sum_eq_single r] at hcr
        · simpa using hcr
        · intro x _ hx; exact ite_eq_right (fun h : r.val = x.val => hx (Fin.ext h.symm))
        · intro h; exact absurd (Finset.mem_univ _) h
      have hc_right : ∀ s : Fin m, c (finSumFinEquiv (Sum.inr s)) = 0 := by
        have hleft0 : (∑ r : Fin d, c (finSumFinEquiv (Sum.inl r)) •
            DirectSum.lof (ZMod 2)[X] ι Q i
              (Ideal.Quotient.mk _ ((X : (ZMod 2)[X]) ^ r.val))) = 0 := by
          apply Finset.sum_eq_zero; intro r _; rw [hc_left r, zero_smul]
        rw [hleft0, zero_add] at hc
        exact Fintype.linearIndependent_iff.mp
          (ih hnod.2 (fun j hj => hpos j (by simp [hj]))) _ hc
      intro k
      rcases hkeq : finSumFinEquiv.symm k with r | s
      · have : k = finSumFinEquiv (Sum.inl r) := (Equiv.symm_apply_eq finSumFinEquiv).mp hkeq
        rw [this]; exact hc_left r
      · have : k = finSumFinEquiv (Sum.inr s) := (Equiv.symm_apply_eq finSumFinEquiv).mp hkeq
        rw [this]; exact hc_right s
  have hgen_mem_range : ∀ (l : List ι) (i : ι), i ∈ l → ∀ (r : Fin (p i ^ e i).natDegree),
      DirectSum.lof (ZMod 2)[X] ι Q i (Ideal.Quotient.mk _ ((X : (ZMod 2)[X]) ^ r.val)) ∈
        Set.range (gen l) := by
    intro l
    induction l with
    | nil => intro i hi; simp at hi
    | cons j l' ih =>
      intro i hi r
      rw [List.mem_cons] at hi
      rcases hi with rfl | hi'
      · exact ⟨finSumFinEquiv (Sum.inl r), by simp [gen]⟩
      · rcases ih i hi' r with ⟨s, hs⟩
        exact ⟨finSumFinEquiv (Sum.inr s), by
          have hstep : gen (j :: l') (finSumFinEquiv (Sum.inr s)) = gen l' s := by simp [gen]
          rw [hstep, hs]⟩
  have hgen_span : Submodule.span (ZMod 2) (Set.range (gen is)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of i y =>
      rcases Ideal.Quotient.mk_surjective y with ⟨f, rfl⟩
      by_cases hei : 1 ≤ e i
      · have hi_mem : i ∈ is := (his_mem i).mpr hei
        let q := p i ^ e i
        let rem := f %ₘ q
        have hmk_eq : Ideal.Quotient.mk (Ideal.span {q}) f =
            Ideal.Quotient.mk (Ideal.span {q}) rem := by
          rw [Ideal.Quotient.eq]
          have hsub : f - rem = q * (f /ₘ q) := by
            have hdiv := Polynomial.modByMonic_add_div f q
            change rem + q * (f /ₘ q) = f at hdiv
            conv_lhs => rw [← hdiv]
            rw [add_sub_cancel_left]
          rw [hsub, Ideal.mem_span_singleton]
          exact dvd_mul_right q _
        have hdpos : 1 ≤ q.natDegree := hq_pos i hei
        have hrem_sum : rem = ∑ r : Fin q.natDegree, C (rem.coeff r.val) * X ^ r.val := by
          by_cases hrem0 : rem = 0
          · simp [hrem0]
          · have hlt : rem.natDegree < q.natDegree :=
              Polynomial.natDegree_modByMonic_lt f (hq_monic i)
                (by intro h1; rw [h1, Polynomial.natDegree_one] at hdpos; omega)
            ext m
            rw [coeff_finset_sum]
            simp only [Polynomial.coeff_C_mul_X_pow]
            by_cases hmd : m < q.natDegree
            · rw [Finset.sum_eq_single (⟨m, hmd⟩ : Fin q.natDegree)]
              · simp
              · intro x _ hx; exact ite_eq_right (fun h : m = x.val => hx (Fin.ext h.symm))
              · intro h; exact absurd (Finset.mem_univ _) h
            · have hgt : rem.natDegree < m := by omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
              symm; apply Finset.sum_eq_zero; intro x _; exact ite_eq_right (by omega)
        rw [hmk_eq, hrem_sum, map_sum, map_sum]
        refine Submodule.sum_mem _ fun r _ => ?_
        have hterm : DirectSum.of Q i (Ideal.Quotient.mk (Ideal.span {q})
            (C (rem.coeff r.val) * X ^ r.val)) =
            rem.coeff r.val • DirectSum.lof (ZMod 2)[X] ι Q i
              (Ideal.Quotient.mk _ ((X : (ZMod 2)[X]) ^ r.val)) := by
          have h1 : Ideal.Quotient.mk (Ideal.span {q}) (C (rem.coeff r.val) * X ^ r.val) =
              rem.coeff r.val • Ideal.Quotient.mk (Ideal.span {q}) (X ^ r.val) := by
            rw [← Polynomial.smul_eq_C_mul]
            exact map_smul (Ideal.Quotient.mkₐ (ZMod 2) (Ideal.span {q})) _ _
          rw [h1, DirectSum.lof_eq_of]
          change DirectSum.lof (ZMod 2) ι Q i
            (rem.coeff r.val • Ideal.Quotient.mk (Ideal.span {q}) (X ^ r.val)) = _
          rw [map_smul]; rfl
        rw [hterm]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (hgen_mem_range is i hi_mem r))
      · have he0 : e i = 0 := by omega
        have htop : Ideal.span {p i ^ e i} = ⊤ := by
          rw [he0, pow_zero, Ideal.span_singleton_one]
        have h0 : Ideal.Quotient.mk (Ideal.span {p i ^ e i}) f = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem, htop]; trivial
        rw [h0, map_zero]; exact zero_mem _
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  -- Action of `X • ·` on `gen l` matches `blockDiagCompList`.
  have hbdc_map_cons : ∀ (i₀ : ι) (l₀ : List ι)
      (r c : Fin ((p i₀ ^ e i₀).natDegree + listDeg (l₀.map fun t => p t ^ e t))),
      blockDiagCompList ((i₀ :: l₀).map fun t => p t ^ e t) r c =
        fromBlocksFin' (companionMat (p i₀ ^ e i₀).natDegree (p i₀ ^ e i₀)) 0 0
          (blockDiagCompList (l₀.map fun t => p t ^ e t)) r c :=
    fun _ _ _ _ => rfl
  have hgen_X_smul : ∀ (l : List ι) (hpos : ∀ i ∈ l, 1 ≤ e i)
      (j : Fin (listDeg (l.map fun i => p i ^ e i))),
      (X : (ZMod 2)[X]) • gen l j =
        ∑ r : Fin (listDeg (l.map fun i => p i ^ e i)),
          blockDiagCompList (l.map fun i => p i ^ e i) r j • gen l r := by
    intro l
    induction l with
    | nil => intro _ j; exact Fin.elim0 j
    | cons i l' ih =>
      intro hpos j
      let q : (ZMod 2)[X] := p i ^ e i
      let d : ℕ := q.natDegree
      let m : ℕ := listDeg (l'.map fun t => p t ^ e t)
      have hdpos : 1 ≤ d := hq_pos i (hpos i (by simp))
      have hsum_eq :
          (∑ r : Fin (d + m),
            blockDiagCompList ((i :: l').map fun t => p t ^ e t) r j • gen (i :: l') r) =
          (∑ a : Fin d,
            blockDiagCompList ((i :: l').map fun t => p t ^ e t)
              (finSumFinEquiv (m := d) (n := m) (Sum.inl a)) j •
                gen (i :: l') (finSumFinEquiv (m := d) (n := m) (Sum.inl a))) +
          (∑ b ∈ @Finset.univ (Fin m) (Fin.fintype m),
            blockDiagCompList ((i :: l').map fun t => p t ^ e t)
              (finSumFinEquiv (m := d) (n := m) (Sum.inr b)) j •
                gen (i :: l') (finSumFinEquiv (m := d) (n := m) (Sum.inr b))) := by
        rw [Fin.sum_univ_add]
        simp only [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]
      change _ = ∑ r : Fin (d + m), _
      rw [hsum_eq]
      cases hj : finSumFinEquiv.symm j with
      | inl c =>
        have hjeq : j = finSumFinEquiv (Sum.inl c) := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
        have hright0 : ∑ b ∈ @Finset.univ (Fin m) (Fin.fintype m),
            blockDiagCompList ((i :: l').map fun t => p t ^ e t)
              (finSumFinEquiv (m := d) (n := m) (Sum.inr b)) j •
                gen (i :: l') (finSumFinEquiv (m := d) (n := m) (Sum.inr b)) = 0 := by
          apply Finset.sum_eq_zero; intro b _
          rw [hjeq, hbdc_map_cons, fromBlocksFin'_apply, Equiv.symm_apply_apply,
            Equiv.symm_apply_apply]
          simp
        rw [hright0, add_zero]
        have hlhs : (X : (ZMod 2)[X]) • gen (i :: l') j =
            DirectSum.lof (ZMod 2)[X] ι Q i
              (Ideal.Quotient.mk _ ((X : (ZMod 2)[X]) ^ (c.val + 1))) := by
          rw [hjeq]; simp only [gen, Equiv.symm_apply_apply, ← map_smul]
          congr 1
          change Ideal.Quotient.mk (Ideal.span {q}) (X * X ^ c.val) = _
          rw [pow_succ']
        rw [hlhs]
        by_cases hlast : c.val + 1 = d
        · have hpoly : (X : (ZMod 2)[X]) ^ d -
              ∑ a : Fin d, C (q.coeff a.val) * X ^ a.val = q := by
            ext k
            rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, coeff_finset_sum]
            simp only [Polynomial.coeff_C_mul_X_pow]
            by_cases hkd : k = d
            · subst hkd
              have hsum0 : (∑ a : Fin d, if d = a.val then q.coeff a.val else 0) = 0 := by
                apply Finset.sum_eq_zero; intro a _; exact ite_eq_right (by omega)
              rw [hsum0, sub_zero, ite_eq_left rfl, Polynomial.coeff_natDegree,
                (hq_monic i).leadingCoeff]
            · by_cases hklt : k < d
              · rw [ite_eq_right hkd, zero_sub, CharTwo.neg_eq]
                rw [Finset.sum_eq_single (⟨k, hklt⟩ : Fin d)]
                · simp
                · intro x _ hx; exact ite_eq_right (fun h : k = x.val => hx (Fin.ext h.symm))
                · intro h; exact absurd (Finset.mem_univ _) h
              · have hkgt : q.natDegree < k := by omega
                have hsum0 : (∑ a : Fin d, if k = a.val then q.coeff a.val else 0) = 0 := by
                  apply Finset.sum_eq_zero; intro a _; exact ite_eq_right (by omega)
                rw [ite_eq_right hkd, hsum0, sub_zero,
                  Polynomial.coeff_eq_zero_of_natDegree_lt hkgt]
          have hmk : Ideal.Quotient.mk (Ideal.span {q}) ((X : (ZMod 2)[X]) ^ (c.val + 1)) =
              Ideal.Quotient.mk (Ideal.span {q}) (∑ a : Fin d, C (q.coeff a.val) * X ^ a.val) := by
            rw [hlast, Ideal.Quotient.eq, hpoly]
            exact Ideal.subset_span rfl
          rw [hmk, map_sum, map_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hjeq, hbdc_map_cons, fromBlocksFin'_apply, Equiv.symm_apply_apply,
            Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, companionMat_apply,
            ite_eq_left hlast]
          simp only [gen, Equiv.symm_apply_apply]
          have h1 : Ideal.Quotient.mk (Ideal.span {q}) (C (q.coeff a.val) * X ^ a.val) =
              q.coeff a.val • Ideal.Quotient.mk (Ideal.span {q}) (X ^ a.val) := by
            rw [← Polynomial.smul_eq_C_mul]
            exact map_smul (Ideal.Quotient.mkₐ (ZMod 2) (Ideal.span {q})) _ _
          rw [h1, DirectSum.lof_eq_of, DirectSum.lof_eq_of]
          change DirectSum.lof (ZMod 2) ι Q i
            (q.coeff a.val • Ideal.Quotient.mk (Ideal.span {q}) (X ^ a.val)) = _
          rw [map_smul]; rfl
        · have hclt : c.val < d := c.isLt
          have hlt : c.val + 1 < d := by omega
          rw [Finset.sum_eq_single (⟨c.val + 1, hlt⟩ : Fin d)]
          · rw [hjeq, hbdc_map_cons, fromBlocksFin'_apply,
              Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
              companionMat_apply, ite_eq_right hlast, ite_eq_left rfl, one_smul]
            simp only [gen, Equiv.symm_apply_apply]
          · intro a _ ha
            rw [hjeq, hbdc_map_cons, fromBlocksFin'_apply,
              Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁,
              companionMat_apply, ite_eq_right hlast, ite_eq_right (fun h => ha (Fin.ext h)),
              zero_smul]
          · intro h; exact absurd (Finset.mem_univ _) h
      | inr s =>
        have hjeq : j = finSumFinEquiv (Sum.inr s) := (Equiv.symm_apply_eq finSumFinEquiv).mp hj
        have hleft0 : ∑ a : Fin d,
            blockDiagCompList ((i :: l').map fun t => p t ^ e t)
              (finSumFinEquiv (Sum.inl a)) j • gen (i :: l') (finSumFinEquiv (Sum.inl a)) = 0 := by
          apply Finset.sum_eq_zero; intro a _
          rw [hjeq, hbdc_map_cons, fromBlocksFin'_apply, Equiv.symm_apply_apply,
            Equiv.symm_apply_apply]
          simp
        rw [hleft0, zero_add]
        have hlhs : (X : (ZMod 2)[X]) • gen (i :: l') j = (X : (ZMod 2)[X]) • gen l' s := by
          rw [hjeq]; simp [gen]
        rw [hlhs, ih (fun t ht => hpos t (by simp [ht])) s]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hjeq, hbdc_map_cons, fromBlocksFin'_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂]
        simp only [gen, Equiv.symm_apply_apply]
  -- Assemble the `ZMod 2`-basis of `Fin n → ZMod 2` via `φ.symm` and `AEval.of.symm`.
  let basDS : Module.Basis (Fin (listDeg qs)) (ZMod 2) DS :=
    Module.Basis.mk (hgen_linInd is hnd (fun i hi => (his_mem i).mp hi)) (le_of_eq hgen_span.symm)
  let eVec : DS ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    (φ.restrictScalars (ZMod 2)).symm.trans
      (Module.AEval.of (ZMod 2) (Fin n → ZMod 2) (Matrix.toLin' A)).symm
  let basV : Module.Basis (Fin (listDeg qs)) (ZMod 2) (Fin n → ZMod 2) := basDS.map eVec
  have hsum : listDeg qs = n := by
    have hcard : Fintype.card (Fin n → ZMod 2) = Fintype.card (Fin (listDeg qs) → ZMod 2) :=
      Fintype.card_congr basV.equivFun.toEquiv
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
    exact (Nat.pow_right_injective (by decide : 1 < 2) hcard).symm
  let σ : Fin (listDeg qs) ≃ Fin n := finCongr hsum
  let basN : Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2) := basV.reindex σ
  have hmat : LinearMap.toMatrix basN basN (Matrix.toLin' A) =
      Matrix.reindex σ σ (blockDiagCompList qs) := by
    have heVec_X : ∀ y : DS, Matrix.toLin' A (eVec y) = eVec ((X : (ZMod 2)[X]) • y) := by
      intro y
      symm
      change (Module.AEval.of (ZMod 2) (Fin n → ZMod 2) (Matrix.toLin' A)).symm
          (φ.symm ((X : (ZMod 2)[X]) • y)) = _
      rw [map_smul, Module.AEval.of_symm_smul]
      simp [eVec]
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [basN, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
      basV, Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply]
    rw [heVec_X, LinearEquiv.symm_apply_apply]
    have hbasDS : ∀ k, basDS k = gen is k := fun k => by simp [basDS]
    rw [hbasDS (σ.symm j), hgen_X_smul is (fun t ht => (his_mem t).mp ht) (σ.symm j)]
    simp_rw [← hbasDS]
    have hsum_apply : ∀ (s : Finset (Fin (listDeg qs)))
        (f : Fin (listDeg qs) → (Fin (listDeg qs) →₀ ZMod 2)) (k : Fin (listDeg qs)),
        (∑ r ∈ s, f r) k = ∑ r ∈ s, f r k := fun _ _ _ => by simp
    rw [map_sum, hsum_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp; rfl
    · intro r _ hr
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hr.symm,
        smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rcases exists_gl_conj_of_basis A (Matrix.reindex σ σ (blockDiagCompList qs)) basN hmat
    with ⟨P, hP⟩
  refine ⟨qs, hsum, P, ?_, hP⟩
  intro q hq
  rcases List.mem_map.mp hq with ⟨i, hi, rfl⟩
  exact ⟨p i, e i, hp i, (his_mem i).mp hi, rfl⟩

/-! ### Assembling Thompson's commutator theorem for all `n ≥ 3` -/

private theorem companion_single_commutator {p : (ZMod 2)[X]} {e : ℕ}
    (hp : Irreducible p) (he : 1 ≤ e) (hc0 : (p ^ e).coeff 0 = 1)
    (hne : p ^ e ≠ (X : (ZMod 2)[X]) ^ 2 + 1) :
    MatIsCommutator (companionMat (p ^ e).natDegree (p ^ e)) := by
  let q := p ^ e
  have hqc0 : q.coeff 0 = 1 := hc0
  have hmon : q.Monic := (zmod2_poly_monic_of_ne_zero hp.ne_zero).pow e
  have hdeg_pos : 1 ≤ q.natDegree := by
    have h1 := zmod2_poly_one_le_natDegree_of_irreducible hp
    rw [(zmod2_poly_monic_of_ne_zero hp.ne_zero).natDegree_pow]
    exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
  by_cases h3 : 3 ≤ q.natDegree
  · exact matIsCommutator_companion_of_three_le hmon h3 hqc0
  · by_cases h1 : q.natDegree = 1
    · have hmat : companionMat q.natDegree q = 1 := by
        ext i j
        rw [companionMat_apply, Matrix.one_apply]
        have hi : i.val = 0 := by omega
        have hj : j.val = 0 := by omega
        have hij : i = j := Fin.ext (by omega)
        simp [hij, h1, hj, hqc0]
      rw [hmat]
      exact matIsCommutator_one q.natDegree
    · have h2 : q.natDegree = 2 := by omega
      have hc1 : q.coeff 1 = 1 := by
        rcases zmod2_eq_zero_or_one (q.coeff 1) with hc1_0 | hc1_1
        · exfalso; apply hne
          change q = (X : (ZMod 2)[X]) ^ 2 + 1
          ext m
          rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
          match m with
          | 0 => simp [hqc0]
          | 1 => simp [hc1_0]
          | 2 =>
            have hlc : q.coeff 2 = 1 := by
              simpa [Polynomial.leadingCoeff, h2] using hmon.leadingCoeff
            simp [hlc]
          | m + 3 =>
            have hgt : q.natDegree < m + 3 := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        · exact hc1_1
      have hre : Matrix.reindex (finCongr h2.symm) (finCongr h2.symm)
          (!![(0 : ZMod 2), 1; 1, 1]) = companionMat q.natDegree q := by
        ext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, companionMat_apply]
        have hi : i.val < 2 := by omega
        have hj : j.val < 2 := by omega
        have h1' : (finCongr h2.symm).symm i = ⟨i.val, hi⟩ := Fin.ext rfl
        have h2' : (finCongr h2.symm).symm j = ⟨j.val, hj⟩ := Fin.ext rfl
        rw [h1', h2']
        have hi' : i.val = 0 ∨ i.val = 1 := by omega
        have hj' : j.val = 0 ∨ j.val = 1 := by omega
        rcases hi' with h | h <;> rcases hj' with h' | h' <;>
          simp [h, h', h2, hqc0, hc1]
      rw [← hre]
      exact matIsCommutator_reindex (finCongr h2.symm) matIsCommutator_cb

private theorem natDegree_Ca : ((X : (ZMod 2)[X]) ^ 2 + 1).natDegree = 2 := by
  have h1 : (1 : (ZMod 2)[X]).natDegree < ((X : (ZMod 2)[X]) ^ 2).natDegree := by
    rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; decide
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]

private theorem coeff_Ca_one : ((X : (ZMod 2)[X]) ^ 2 + 1).coeff 1 = 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]; simp

private theorem matIsCommutator_Ca_pair :
    MatIsCommutator (blockDiagCompList [(X : (ZMod 2)[X]) ^ 2 + 1, X ^ 2 + 1]) := by
  have hd : listDeg [(X : (ZMod 2)[X]) ^ 2 + 1, X ^ 2 + 1] = 4 := by
    simp [listDeg]
  have hre : Matrix.reindex (finCongr hd.symm) (finCongr hd.symm)
      !![(0 : ZMod 2), 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] =
      blockDiagCompList [(X : (ZMod 2)[X]) ^ 2 + 1, X ^ 2 + 1] := by
    ext i j
    obtain ⟨i', rfl⟩ := (finCongr hd.symm).surjective i
    obtain ⟨j', rfl⟩ := (finCongr hd.symm).surjective j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    simp only [blockDiagCompList, fromBlocksFin'_apply_val, companionMat_apply, finCongr_apply,
      Fin.val_cast]
    have h2 : ((X : (ZMod 2)[X]) ^ 2 + 1).natDegree = 2 := natDegree_Ca
    fin_cases i' <;> fin_cases j' <;> simp [h2, Polynomial.coeff_one]
  rw [← hre]
  exact matIsCommutator_reindex (finCongr hd.symm) matIsCommutator_Ca_oplus_Ca

private theorem matIsCommutator_Ca_triple_list :
    MatIsCommutator
      (blockDiagCompList [(X : (ZMod 2)[X]) ^ 2 + 1, X ^ 2 + 1, X ^ 2 + 1]) := by
  have hd : listDeg [(X : (ZMod 2)[X]) ^ 2 + 1, X ^ 2 + 1, X ^ 2 + 1] = 6 := by
    simp [listDeg]
  have hre : Matrix.reindex (finCongr hd.symm) (finCongr hd.symm)
      !![(0 : ZMod 2), 1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0;
         0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0;
         0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 1, 0] =
      blockDiagCompList [(X : (ZMod 2)[X]) ^ 2 + 1, X ^ 2 + 1, X ^ 2 + 1] := by
    ext i j
    obtain ⟨i', rfl⟩ := (finCongr hd.symm).surjective i
    obtain ⟨j', rfl⟩ := (finCongr hd.symm).surjective j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    simp only [blockDiagCompList, fromBlocksFin'_apply_val, companionMat_apply, finCongr_apply,
      Fin.val_cast]
    have h2 : ((X : (ZMod 2)[X]) ^ 2 + 1).natDegree = 2 := natDegree_Ca
    fin_cases i' <;> fin_cases j' <;> simp [h2, Polynomial.coeff_one]
  rw [← hre]
  exact matIsCommutator_reindex (finCongr hd.symm) matIsCommutator_Ca_triple

private theorem matIsCommutator_Ca_replicate_even (m : ℕ) :
    MatIsCommutator (blockDiagCompList (List.replicate (2 * m) ((X : (ZMod 2)[X]) ^ 2 + 1))) := by
  induction m with
  | zero => exact matIsCommutator_one 0
  | succ m ih =>
    have hrew : List.replicate (2 * (m + 1)) ((X : (ZMod 2)[X]) ^ 2 + 1) =
        [(X : (ZMod 2)[X]) ^ 2 + 1, X ^ 2 + 1] ++
          List.replicate (2 * m) ((X : (ZMod 2)[X]) ^ 2 + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, List.replicate_add]; rfl
    rw [hrew]
    exact matIsCommutator_blockDiagCompList_append matIsCommutator_Ca_pair ih

private theorem matIsCommutator_Ca_pair_other {p : (ZMod 2)[X]} {e : ℕ}
    (hp : Irreducible p) (he : 1 ≤ e) (hc0 : (p ^ e).coeff 0 = 1)
    (hne : p ^ e ≠ (X : (ZMod 2)[X]) ^ 2 + 1) :
    MatIsCommutator (blockDiagCompList [(X : (ZMod 2)[X]) ^ 2 + 1, p ^ e]) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let q := p ^ e
  have hmon : q.Monic := (zmod2_poly_monic_of_ne_zero hp.ne_zero).pow e
  have hdeg_pos : 1 ≤ q.natDegree := by
    have h1 := zmod2_poly_one_le_natDegree_of_irreducible hp
    rw [(zmod2_poly_monic_of_ne_zero hp.ne_zero).natDegree_pow]
    exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
  have hld_eq : 2 + q.natDegree = listDeg [(X : (ZMod 2)[X]) ^ 2 + 1, q] := by
    simp [listDeg]
  have hblock_eq : blockDiagCompList [(X : (ZMod 2)[X]) ^ 2 + 1, q] =
      Matrix.reindex (finCongr hld_eq) (finCongr hld_eq)
        (fromBlocksFin' (companionMat 2 ((X : (ZMod 2)[X]) ^ 2 + 1)) 0 0
          (companionMat q.natDegree q)) := by
    ext i j
    simp only [blockDiagCompList, Matrix.reindex_apply, Matrix.submatrix_apply,
      finCongr_symm, finCongr_apply]
    simp only [fromBlocksFin'_apply_val, companionMat_apply, Fin.val_cast]
    have h2 : ((X : (ZMod 2)[X]) ^ 2 + 1).natDegree = 2 := natDegree_Ca
    have hi_lt : i.val < 2 + q.natDegree := by omega
    have hj_lt : j.val < 2 + q.natDegree := by omega
    by_cases hi : i.val < 2
    · by_cases hj : j.val < 2 <;> simp [h2, hi, hj]
    · by_cases hj : j.val < 2
      · simp [h2, hi, hj]
      · have h1 : i.val - 2 < q.natDegree := by omega
        have h2' : j.val - 2 < q.natDegree := by omega
        simp [h2, hi, hj, h1, h2']
  rw [hblock_eq]
  apply matIsCommutator_reindex
  by_cases hpX : p = X + 1
  · subst hpX
    by_cases he1 : e = 1
    · subst he1
      have hd1 : ((X + 1 : (ZMod 2)[X]) ^ 1).natDegree = 1 := by
        rw [pow_one, show (1 : (ZMod 2)[X]) = C 1 from Polynomial.C_1.symm,
          Polynomial.natDegree_X_add_C]
      have h3eq : 3 = 2 + ((X + 1 : (ZMod 2)[X]) ^ 1).natDegree := by omega
      let τ : Fin 3 ≃ Fin 3 := ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2)).symm
      have hre : Matrix.reindex (finCongr h3eq) (finCongr h3eq)
          (Matrix.reindex τ τ !![(1 : ZMod 2), 0, 0; 0, 0, 1; 0, 1, 0]) =
          fromBlocksFin' (companionMat 2 ((X : (ZMod 2)[X]) ^ 2 + 1)) 0 0
            (companionMat ((X + 1 : (ZMod 2)[X]) ^ 1).natDegree ((X + 1) ^ 1)) := by
        ext i j
        obtain ⟨i', rfl⟩ := (finCongr h3eq).surjective i
        obtain ⟨j', rfl⟩ := (finCongr h3eq).surjective j
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        simp only [fromBlocksFin'_apply_val, companionMat_apply, finCongr_apply, Fin.val_cast]
        fin_cases i' <;> fin_cases j' <;>
          simp [τ, Equiv.swap_apply_def, Polynomial.coeff_one]
      rw [← hre]
      exact matIsCommutator_reindex _ (matIsCommutator_reindex _ matIsCommutator_I1_oplus_Ca)
    · have he2 : e ≠ 2 := by
        intro h2; subst h2; exact hne poly_X_add_one_sq
      have hge3 : 2 ≤ e := by omega
      have hde : ((X + 1 : (ZMod 2)[X]) ^ e).natDegree = e := by
        rw [show (1 : (ZMod 2)[X]) = C 1 from Polynomial.C_1.symm,
          (Polynomial.monic_X_add_C 1).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
      have h2eq : 2 + e = 2 + ((X + 1 : (ZMod 2)[X]) ^ e).natDegree := by omega
      have hre : Matrix.reindex (finCongr h2eq) (finCongr h2eq)
          (fromBlocksFin' (companionMat 2 ((X : (ZMod 2)[X]) ^ 2 + 1)) 0 0
            (companionMat e ((X + 1 : (ZMod 2)[X]) ^ e))) =
          fromBlocksFin' (companionMat 2 ((X : (ZMod 2)[X]) ^ 2 + 1)) 0 0
            (companionMat ((X + 1 : (ZMod 2)[X]) ^ e).natDegree ((X + 1) ^ e)) := by
        ext i j
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, fromBlocksFin'_apply_val,
          companionMat_apply, finCongr_symm, finCongr_apply, Fin.val_cast, hde]
      rw [← hre]
      exact matIsCommutator_reindex _ (matIsCommutator_Ca_oplus_X_add_one_pow e hge3)
  · -- `p ≠ X + 1`, both monic irreducibles over the PID `(ZMod 2)[X]`, hence coprime!
    have hX1_irr : Irreducible ((X : (ZMod 2)[X]) + 1) := by
      rw [show (1 : (ZMod 2)[X]) = C 1 from Polynomial.C_1.symm]
      exact Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C 1)
    have hcop1 : IsCoprime ((X : (ZMod 2)[X]) + 1) p := by
      refine (irreducible_iff_prime.mp hX1_irr).coprime_iff_not_dvd.mpr ?_
      intro hdvd
      rcases hdvd with ⟨u, hu_eq⟩
      rcases hp.isUnit_or_isUnit hu_eq with hu | hu
      · exact hX1_irr.not_isUnit hu
      · have hmon_u : u.Monic := by
          have h1 : (X + 1 : (ZMod 2)[X]).Monic := by
            rw [show (1 : (ZMod 2)[X]) = C 1 from Polynomial.C_1.symm]
            exact Polynomial.monic_X_add_C 1
          have h2 : p.Monic := zmod2_poly_monic_of_ne_zero hp.ne_zero
          rw [hu_eq, Polynomial.Monic, Polynomial.leadingCoeff_mul, h1.leadingCoeff, one_mul] at h2
          exact h2
        have hdeg_u : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hu1 : u = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_u]
          have : u.coeff 0 = 1 := by
            simpa [Polynomial.leadingCoeff, hdeg_u] using hmon_u.leadingCoeff
          rw [this, map_one]
        rw [hu1, mul_one] at hu_eq
        exact hpX hu_eq
    have hcop : IsCoprime ((X : (ZMod 2)[X]) ^ 2 + 1) q := by
      rw [← poly_X_add_one_sq]
      exact (hcop1.pow_left (m := 2)).pow_right (n := e)
    have hca_mon : ((X : (ZMod 2)[X]) ^ 2 + 1).Monic := by
      rw [← poly_X_add_one_sq]; exact (Polynomial.monic_X_add_C 1).pow 2
    rcases companion_mul_conj_fromBlocks hca_mon hmon (by rw [natDegree_Ca]; decide) hdeg_pos hcop
      with ⟨P, hP⟩
    have hprod_mon : (((X : (ZMod 2)[X]) ^ 2 + 1) * q).Monic := hca_mon.mul hmon
    have hprod_deg : (((X : (ZMod 2)[X]) ^ 2 + 1) * q).natDegree = 2 + q.natDegree := by
      rw [hca_mon.natDegree_mul hmon, natDegree_Ca]
    have hprod_c0 : (((X : (ZMod 2)[X]) ^ 2 + 1) * q).coeff 0 = 1 := by
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_one, hc0]; simp
    have hcomm_prod : MatIsCommutator
        (companionMat (((X : (ZMod 2)[X]) ^ 2 + 1) * q).natDegree
          (((X : (ZMod 2)[X]) ^ 2 + 1) * q)) :=
      matIsCommutator_companion_of_three_le hprod_mon (by omega) hprod_c0
    have hre1 : Matrix.reindex (finCongr natDegree_Ca) (finCongr natDegree_Ca)
        (companionMat ((X : (ZMod 2)[X]) ^ 2 + 1).natDegree ((X : (ZMod 2)[X]) ^ 2 + 1)) =
        companionMat 2 ((X : (ZMod 2)[X]) ^ 2 + 1) := by
      ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply, companionMat_apply]
    have hre_all : Matrix.reindex (finCongr (by rw [natDegree_Ca]))
        (finCongr (by rw [natDegree_Ca]))
        (fromBlocksFin' (companionMat ((X : (ZMod 2)[X]) ^ 2 + 1).natDegree
          ((X : (ZMod 2)[X]) ^ 2 + 1)) 0 0 (companionMat q.natDegree q)) =
        fromBlocksFin' (companionMat 2 ((X : (ZMod 2)[X]) ^ 2 + 1)) 0 0
          (companionMat q.natDegree q) := by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, fromBlocksFin'_apply_val,
        companionMat_apply, finCongr_symm, finCongr_apply, Fin.val_cast, natDegree_Ca]
    rw [← hre_all]
    apply matIsCommutator_reindex
    refine matIsCommutator_of_conj P hP ?_
    have hre_prod : Matrix.reindex (finCongr (by rw [hprod_deg, natDegree_Ca]))
        (finCongr (by rw [hprod_deg, natDegree_Ca]))
        (companionMat (((X : (ZMod 2)[X]) ^ 2 + 1) * q).natDegree
          (((X : (ZMod 2)[X]) ^ 2 + 1) * q)) =
        companionMat (((X : (ZMod 2)[X]) ^ 2 + 1).natDegree + q.natDegree)
          (((X : (ZMod 2)[X]) ^ 2 + 1) * q) := by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, companionMat_apply,
        finCongr_symm, finCongr_apply, Fin.val_cast, hprod_deg, natDegree_Ca]
    rw [← hre_prod]
    exact matIsCommutator_reindex _ hcomm_prod

private theorem matIsCommutator_otherList (qs : List (ZMod 2)[X])
    (hprime : ∀ q ∈ qs, ∃ (p : (ZMod 2)[X]) (e : ℕ), Irreducible p ∧ 1 ≤ e ∧ q = p ^ e)
    (hc0 : ∀ q ∈ qs, q.coeff 0 = 1)
    (hne : ∀ q ∈ qs, q ≠ (X : (ZMod 2)[X]) ^ 2 + 1) :
    MatIsCommutator (blockDiagCompList qs) := by
  induction qs with
  | nil => exact matIsCommutator_one 0
  | cons q qs ih =>
    rcases hprime q (by simp) with ⟨p, e, hp, he, rfl⟩
    have hq := companion_single_commutator hp he (hc0 _ (by simp)) (hne _ (by simp))
    have hqs := ih (fun r hr => hprime r (by simp [hr])) (fun r hr => hc0 r (by simp [hr]))
      (fun r hr => hne r (by simp [hr]))
    exact matIsCommutator_fromBlocksFin' hq hqs

/-- **Theorem (`thm:commutator`, Thompson 1961)**: every `M ∈ GL (Fin n) (ZMod 2)` with `n ≥ 3`
can be written as a group commutator `P * Q * P⁻¹ * Q⁻¹`. -/
theorem thm_commutator {n : ℕ} (hn : 3 ≤ n) (M : GL (Fin n) (ZMod 2)) :
    IsCommutator M := by
  rw [isCommutator_iff_mat]
  rcases exists_conj_blockDiagCompList M.val with ⟨qs, hsum, P, hprime, hP⟩
  refine matIsCommutator_of_conj P hP ?_
  apply matIsCommutator_reindex
  have hpos : ∀ q ∈ qs, 1 ≤ q.natDegree := by
    intro q hq
    rcases hprime q hq with ⟨p, e, hp, he, rfl⟩
    have h1 := zmod2_poly_one_le_natDegree_of_irreducible hp
    rw [(zmod2_poly_monic_of_ne_zero hp.ne_zero).natDegree_pow]
    exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
  have hdet1 : (blockDiagCompList qs).det = 1 := by
    have hdetM : M.val.det = 1 := by
      have hu : IsUnit M.val.det := (Matrix.isUnit_iff_isUnit_det _).mp M.isUnit
      rcases zmod2_eq_zero_or_one M.val.det with h0 | h1
      · rw [h0] at hu; exact absurd hu not_isUnit_zero
      · exact h1
    have hconj_det : (P.val * M.val * (P⁻¹ : GL (Fin n) (ZMod 2)).val).det = M.val.det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm P.val.det, mul_assoc, ← Matrix.det_mul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, mul_one]
    rw [hP, Matrix.det_reindex_self] at hconj_det
    rw [hconj_det, hdetM]
  have hc0 : ∀ q ∈ qs, q.coeff 0 = 1 := by
    rw [det_blockDiagCompList qs hpos] at hdet1
    intro q hq
    rcases zmod2_eq_zero_or_one (q.coeff 0) with h0 | h1
    · exfalso
      have h0mem : (0 : ZMod 2) ∈ qs.map (fun r => r.coeff 0) :=
        List.mem_map.mpr ⟨q, hq, h0⟩
      have hprod0 : (qs.map fun r => r.coeff 0).prod = 0 := List.prod_eq_zero h0mem
      rw [hprod0] at hdet1
      exact zero_ne_one hdet1
    · exact h1
  let caPoly : (ZMod 2)[X] := X ^ 2 + 1
  let caList := qs.filter fun q => decide (q = caPoly)
  let otherList := qs.filter fun q => decide (q ≠ caPoly)
  have hperm : (caList ++ otherList).Perm qs := by
    have haux : ∀ (l : List (ZMod 2)[X]),
        (l.filter (fun q => decide (q = caPoly)) ++
          l.filter (fun q => decide (q ≠ caPoly))).Perm l := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        by_cases hx : x = caPoly
        · have h1 : decide (x = caPoly) = true := by simp [hx]
          have h2 : decide (x ≠ caPoly) = false := by simp [hx]
          rw [List.filter_cons, List.filter_cons, h1, h2]
          simp only [↓reduceIte, Bool.false_eq_true, List.cons_append]
          exact ih.cons _
        · have h1 : decide (x = caPoly) = false := by simp [hx]
          have h2 : decide (x ≠ caPoly) = true := by simp [hx]
          rw [List.filter_cons, List.filter_cons, h1, h2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact List.perm_middle.trans (ih.cons x)
    exact haux qs
  refine matIsCommutator_blockDiagCompList_perm hperm ?_
  have hca_all : ∀ q ∈ caList, q = caPoly := by
    intro q hq; simpa [caList] using (List.mem_filter.mp hq).2
  have hca_eq : caList = List.replicate caList.length caPoly :=
    List.eq_replicate_iff.mpr ⟨rfl, hca_all⟩
  have hother_prime : ∀ q ∈ otherList,
      ∃ (p : (ZMod 2)[X]) (e : ℕ), Irreducible p ∧ 1 ≤ e ∧ q = p ^ e :=
    fun q hq => hprime q (List.mem_filter.mp hq).1
  have hother_c0 : ∀ q ∈ otherList, q.coeff 0 = 1 :=
    fun q hq => hc0 q (List.mem_filter.mp hq).1
  have hother_ne : ∀ q ∈ otherList, q ≠ caPoly := by
    intro q hq; simpa [otherList] using (List.mem_filter.mp hq).2
  by_cases heven : caList.length % 2 = 0
  · have hca_comm : MatIsCommutator (blockDiagCompList caList) := by
      rw [hca_eq, show caList.length = 2 * (caList.length / 2) by omega]
      exact matIsCommutator_Ca_replicate_even (caList.length / 2)
    have hother_comm : MatIsCommutator (blockDiagCompList otherList) :=
      matIsCommutator_otherList otherList hother_prime hother_c0 hother_ne
    exact matIsCommutator_blockDiagCompList_append hca_comm hother_comm
  · cases hoth : otherList with
    | nil =>
      have hdeg_ca : listDeg caList = n := by
        have := listDeg_perm hperm
        rw [hoth, List.append_nil] at this
        exact this.trans hsum
      have hdeg_rep : ∀ m : ℕ, listDeg (List.replicate m caPoly) = 2 * m := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => simp [List.replicate_succ, listDeg, ih, caPoly]; omega
      rw [hca_eq, hdeg_rep] at hdeg_ca
      have hlen3 : 3 ≤ caList.length := by omega
      let m := (caList.length - 3) / 2
      have hlen_eq : caList.length = 3 + 2 * m := by omega
      rw [List.append_nil, hca_eq, hlen_eq, List.replicate_add]
      exact matIsCommutator_blockDiagCompList_append
        matIsCommutator_Ca_triple_list (matIsCommutator_Ca_replicate_even m)
    | cons q₀ rest =>
      let m := (caList.length - 1) / 2
      have hlen_eq : caList.length = 2 * m + 1 := by omega
      have hrew : caList ++ q₀ :: rest =
          List.replicate (2 * m) caPoly ++ ([caPoly, q₀] ++ rest) := by
        rw [hca_eq, hlen_eq, List.replicate_add]
        simp
      rw [hrew]
      have hmem_q0 : q₀ ∈ otherList := by rw [hoth]; simp
      rcases hother_prime q₀ hmem_q0 with ⟨p₀, e₀, hp₀, he₀, hq₀⟩
      have hpair_comm : MatIsCommutator (blockDiagCompList [caPoly, q₀]) := by
        rw [hq₀]
        exact matIsCommutator_Ca_pair_other hp₀ he₀
          (hq₀ ▸ hother_c0 q₀ hmem_q0) (hq₀ ▸ hother_ne q₀ hmem_q0)
      have hrest_comm : MatIsCommutator (blockDiagCompList rest) :=
        matIsCommutator_otherList rest
          (fun r hr => hother_prime r (by rw [hoth]; simp [hr]))
          (fun r hr => hother_c0 r (by rw [hoth]; simp [hr]))
          (fun r hr => hother_ne r (by rw [hoth]; simp [hr]))
      exact matIsCommutator_blockDiagCompList_append
        (matIsCommutator_Ca_replicate_even m)
        (matIsCommutator_blockDiagCompList_append hpair_comm hrest_comm)

/-- Matrix form of Theorem `thm:commutator`: every `n × n` binary matrix with `n ≥ 3` and
`det = 1` is a commutator `P * Q * P⁻¹ * Q⁻¹` in `GL (Fin n) (ZMod 2)`. -/
theorem thm_commutator_mat {n : ℕ} (hn : 3 ≤ n) (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (hdet : M.det = 1) :
    ∃ P Q : GL (Fin n) (ZMod 2), M = (P * Q * P⁻¹ * Q⁻¹).val := by
  rcases isCommutator_iff.mp (thm_commutator hn (glOfDetOne M hdet)) with ⟨P, Q, hPQ⟩
  refine ⟨P, Q, ?_⟩
  have := congrArg Units.val hPQ
  simpa using this

end Papers.arxiv_2510_04921
