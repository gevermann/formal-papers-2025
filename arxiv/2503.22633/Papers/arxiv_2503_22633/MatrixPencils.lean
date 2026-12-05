module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim van den Berg, Matthias Christandl,
   Vladimir Lysikov, Harold Nieuwboer, Michael Walter, Jeroen Zuiddam, "The moment polytope of
   matrix multiplication is not maximal", arXiv:2503.22633, https://arxiv.org/abs/2503.22633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22633.Defs

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_22633.OrbitBorder
import Papers.arxiv_2503_22633.PencilCore
import Papers.arxiv_2503_22633.Semistability
import Papers.arxiv_2503_22633.UniformMarginals

/-!
# Closed `SL`-Orbit and Semistable Characterization of `pencilTensor c`

This module formalizes Lemma 3.3 (`lemma_P_c_closed_SL_orbit`: the `SL`-orbit of
`pencilTensor c` is closed) and Corollary 3.5 (`corollary_P_c_all_semistable`: for `c ≥ 2`,
`glOrbit3 (pencilTensor c)` consists precisely of all `SL`-semistable tensors in
`Tensor3 2 (c - 1) c`) of `arXiv:2503.22633`.
-/

public section

namespace Papers.arxiv_2503_22633

open Filter Metric Topology
open scoped Matrix

/-! ### Closed `SL`-Orbit of `pencilTensor c` (`lemma_P_c_closed_SL_orbit`) -/

private noncomputable def sl2Diag {t : ℂ} (ht : t ≠ 0) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![t, 0; 0, t⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ ht]⟩

private def sl2Upper (s : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, s; 0, 1], by simp [Matrix.det_fin_two]⟩

private def sl2Lower (s : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, 0; s, 1], by simp [Matrix.det_fin_two]⟩

private theorem sl2_gen_decomp (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (∃ (s₁ : ℂ) (t : ℂ) (ht : t ≠ 0) (s₂ : ℂ),
      A = sl2Lower s₁ * sl2Diag ht * sl2Upper s₂) ∨
    (∃ (s₁ : ℂ) (t : ℂ) (ht : t ≠ 0) (s₂ : ℂ),
      A = sl2Lower 1 * sl2Upper (-1) * sl2Lower 1 * sl2Lower s₁ * sl2Diag ht * sl2Upper s₂) := by
  have hdetA : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    have hd := A.prop
    rwa [Matrix.det_fin_two] at hd
  by_cases ha : A.1 0 0 ≠ 0
  · left
    refine ⟨A.1 1 0 / A.1 0 0, A.1 0 0, ha, A.1 0 1 / A.1 0 0, ?_⟩
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    dsimp only [sl2Lower, sl2Diag, sl2Upper]
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [ha]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [ha]; ring
    · have hA11 : A.1 1 1 = (1 + A.1 0 1 * A.1 1 0) / A.1 0 0 :=
        eq_div_of_mul_eq ha (by linear_combination hdetA)
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      rw [hA11]; field_simp [ha]; ring
  · right
    have ha0 : A.1 0 0 = 0 := not_ne_iff.mp ha
    have hc_ne : A.1 1 0 ≠ 0 := fun hc0 => by
      rw [ha0, hc0] at hdetA; norm_num at hdetA
    let S₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ := sl2Lower 1 * sl2Upper (-1) * sl2Lower 1
    let B : Matrix.SpecialLinearGroup (Fin 2) ℂ := S₀⁻¹ * A
    have hS₀ : S₀.1 = !![0, -1; 1, 0] := by
      dsimp only [S₀]
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      ext i j
      dsimp only [sl2Lower, sl2Upper]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hS₀_inv : (S₀⁻¹).1 = !![0, 1; -1, 0] := by
      rw [Matrix.SpecialLinearGroup.coe_inv, hS₀, Matrix.adjugate_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hB00 : B.1 0 0 = A.1 1 0 := by
      simp [B, hS₀_inv, Matrix.mul_apply, Fin.sum_univ_two]
    have hc_b00 : B.1 0 0 ≠ 0 := by rw [hB00]; exact hc_ne
    have hdetB : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 1 := by
      have hd := B.prop; rwa [Matrix.det_fin_two] at hd
    refine ⟨B.1 1 0 / B.1 0 0, B.1 0 0, hc_b00, B.1 0 1 / B.1 0 0, ?_⟩
    have hB_eq : B = sl2Lower (B.1 1 0 / B.1 0 0) * sl2Diag hc_b00 *
        sl2Upper (B.1 0 1 / B.1 0 0) := by
      apply Subtype.ext
      change (B : Matrix (Fin 2) (Fin 2) ℂ) =
        ((sl2Lower (B.1 1 0 / B.1 0 0) * sl2Diag hc_b00 *
          sl2Upper (B.1 0 1 / B.1 0 0) : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ)
      conv_rhs => rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      ext i j
      dsimp only [sl2Lower, sl2Diag, sl2Upper]
      fin_cases i <;> fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [hc_b00]; ring
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [hc_b00]; ring
      · have hB11 : B.1 1 1 = (1 + B.1 0 1 * B.1 1 0) / B.1 0 0 :=
          eq_div_of_mul_eq hc_b00 (by linear_combination hdetB)
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.mk_one, Matrix.of_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
        rw [hB11]; field_simp [hc_b00]; ring
    have hA_fac : A = S₀ * B := by simp [B]
    conv_lhs => rw [hA_fac, hB_eq]
    simp [S₀, mul_assoc]

private theorem sl2Diag_pencilTensor {m : ℕ} {t : ℂ} (ht : t ≠ 0) :
    ∃ (B : Matrix.SpecialLinearGroup (Fin m) ℂ)
      (C : Matrix.SpecialLinearGroup (Fin (m + 1)) ℂ),
      slAction3 (sl2Diag ht, 1, 1) (pencilTensor (m + 1)) =
        slAction3 (1, B, C) (pencilTensor (m + 1)) := by
  let b : Fin m → ℂ := fun j => t ^ (2 * (j : ℤ) - (m : ℤ) + 1)
  let c : Fin (m + 1) → ℂ := fun k => t ^ ((m : ℤ) - 2 * (k : ℤ))
  have hprod_zpow : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ),
      (∏ x ∈ s, t ^ f x) = t ^ (∑ x ∈ s, f x) := fun s f => by
    induction s using Finset.induction with
    | empty => simp
    | @insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ht]
  have hsum_id_z : ∀ k : ℕ, 2 * ∑ j ∈ Finset.range k, (j : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
      ring
  have hb_det : (Matrix.diagonal b).det = 1 := by
    rw [Matrix.det_diagonal, hprod_zpow]
    have hsum : (∑ j : Fin m, (2 * (j : ℤ) - (m : ℤ) + 1)) = 0 := by
      suffices h2 : 2 * ∑ j : Fin m, (2 * (j : ℤ) - (m : ℤ) + 1) = 0 by omega
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      have hfin : ∑ j : Fin m, (j : ℤ) = ∑ j ∈ Finset.range m, (j : ℤ) := by
        rw [Fin.sum_univ_eq_sum_range]
      rw [hfin]
      linear_combination 2 * hsum_id_z m
    rw [hsum, zpow_zero]
  have hc_det : (Matrix.diagonal c).det = 1 := by
    rw [Matrix.det_diagonal, hprod_zpow]
    have hsum : (∑ k : Fin (m + 1), ((m : ℤ) - 2 * (k : ℤ))) = 0 := by
      suffices h2 : 2 * ∑ k : Fin (m + 1), ((m : ℤ) - 2 * (k : ℤ)) = 0 by omega
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      have hfin : ∑ k : Fin (m + 1), (k : ℤ) = ∑ k ∈ Finset.range (m + 1), (k : ℤ) := by
        rw [Fin.sum_univ_eq_sum_range]
      rw [hfin]
      have hid := hsum_id_z (m + 1)
      rw [Nat.cast_succ] at hid ⊢
      linear_combination -2 * hid
    rw [hsum, zpow_zero]
  let B : Matrix.SpecialLinearGroup (Fin m) ℂ := ⟨Matrix.diagonal b, hb_det⟩
  let C : Matrix.SpecialLinearGroup (Fin (m + 1)) ℂ := ⟨Matrix.diagonal c, hc_det⟩
  let P₀ : Tensor3 2 m (m + 1) := pencilTensor (m + 1)
  refine ⟨B, C, ?_⟩
  change slAction3 (sl2Diag ht, 1, 1) P₀ = slAction3 (1, B, C) P₀
  ext i j0 k
  simp only [slAction3_apply, map3_apply, Matrix.SpecialLinearGroup.coe_one, B, C,
    Matrix.diagonal_apply, P₀, pencilTensor_apply, sl2Diag]
  refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun i'' => Fin.elim0 i'') i') i
  · have hL : (∑ i' : Fin 2, ∑ j' : Fin m, ∑ k' : Fin (m + 1),
        (!![t, (0 : ℂ); 0, t⁻¹] 0 i') * (1 : Matrix (Fin m) (Fin m) ℂ) j0 j' *
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) k k' *
          (if (i' : ℕ) + (j' : ℕ) = (k' : ℕ) then 1 else 0)) =
        t * (if (j0 : ℕ) = (k : ℕ) then 1 else 0) := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one,
        zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, zero_add]
      rw [Finset.sum_eq_single j0]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro y _ hy; simp [hy.symm]
      · intro hj; exact absurd (Finset.mem_univ j0) hj
    have hR : (∑ i' : Fin 2, ∑ j' : Fin m, ∑ k' : Fin (m + 1),
        (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 i' * (if j0 = j' then b j0 else 0) *
          (if k = k' then c k else 0) * (if (i' : ℕ) + (j' : ℕ) = (k' : ℕ) then 1 else 0)) =
        b j0 * c k * (if (j0 : ℕ) = (k : ℕ) then 1 else 0) := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        one_mul, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, zero_add]
      rw [Finset.sum_eq_single j0]
      · rw [Finset.sum_eq_single k]
        · simp [mul_comm]
        · intro x _ hx; simp [hx.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro y _ hy; simp [hy.symm]
      · intro hj; exact absurd (Finset.mem_univ j0) hj
    change (∑ i', ∑ j', ∑ k',
        !![t, (0 : ℂ); 0, t⁻¹] 0 i' * (1 : Matrix (Fin m) (Fin m) ℂ) j0 j' *
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) k k' *
          (if (i' : ℕ) + (j' : ℕ) = (k' : ℕ) then 1 else 0)) =
      (∑ i', ∑ j', ∑ k',
        (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 i' * (if j0 = j' then b j0 else 0) *
          (if k = k' then c k else 0) * (if (i' : ℕ) + (j' : ℕ) = (k' : ℕ) then 1 else 0))
    rw [hL, hR]
    split_ifs with hjk
    · simp only [mul_one, b, c, hjk]
      rw [← zpow_add₀ ht]
      conv_lhs => rw [← zpow_one t]
      congr 1; omega
    · simp
  · change (∑ i' : Fin 2, ∑ j' : Fin m, ∑ k' : Fin (m + 1),
        (!![t, (0 : ℂ); 0, t⁻¹] 1 i') * (1 : Matrix (Fin m) (Fin m) ℂ) j0 j' *
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) k k' *
          (if (i' : ℕ) + (j' : ℕ) = (k' : ℕ) then 1 else 0)) =
      (∑ i' : Fin 2, ∑ j' : Fin m, ∑ k' : Fin (m + 1),
        (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 i' * (if j0 = j' then b j0 else 0) *
          (if k = k' then c k else 0) * (if (i' : ℕ) + (j' : ℕ) = (k' : ℕ) then 1 else 0))
    have hL : (∑ i' : Fin 2, ∑ j' : Fin m, ∑ k' : Fin (m + 1),
        (!![t, (0 : ℂ); 0, t⁻¹] 1 i') * (1 : Matrix (Fin m) (Fin m) ℂ) j0 j' *
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) k k' *
          (if (i' : ℕ) + (j' : ℕ) = (k' : ℕ) then 1 else 0)) =
        t⁻¹ * (if 1 + (j0 : ℕ) = (k : ℕ) then 1 else 0) := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, zero_mul, Finset.sum_const_zero, zero_add, Fin.val_one]
      rw [Finset.sum_eq_single j0]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro y _ hy; simp [hy.symm]
      · intro hj; exact absurd (Finset.mem_univ j0) hj
    have hR : (∑ i' : Fin 2, ∑ j' : Fin m, ∑ k' : Fin (m + 1),
        (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 i' * (if j0 = j' then b j0 else 0) *
          (if k = k' then c k else 0) * (if (i' : ℕ) + (j' : ℕ) = (k' : ℕ) then 1 else 0)) =
        b j0 * c k * (if 1 + (j0 : ℕ) = (k : ℕ) then 1 else 0) := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        one_mul, zero_mul, Finset.sum_const_zero, zero_add, Fin.val_one]
      rw [Finset.sum_eq_single j0]
      · rw [Finset.sum_eq_single k]
        · simp [mul_comm]
        · intro x _ hx; simp [hx.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro y _ hy; simp [hy.symm]
      · intro hj; exact absurd (Finset.mem_univ j0) hj
    rw [hL, hR]
    split_ifs with hjk
    · simp only [mul_one, b, c, ← hjk]
      rw [← zpow_add₀ ht, ← zpow_neg_one]
      congr 1; omega
    · simp

private def pascalUpper (n : ℕ) (s : ℂ) : Matrix.SpecialLinearGroup (Fin n) ℂ :=
  ⟨Matrix.of fun i j =>
    if (i : ℕ) ≤ (j : ℕ) then (-s) ^ ((j : ℕ) - (i : ℕ)) *
      (Nat.choose (n - 1 - i.1) (j.1 - i.1) : ℂ)
    else 0, by
    have htri : (Matrix.of fun i j : Fin n =>
        if (i : ℕ) ≤ (j : ℕ) then (-s) ^ ((j : ℕ) - (i : ℕ)) *
          (Nat.choose (n - 1 - i.1) (j.1 - i.1) : ℂ)
        else 0).IsUpperTriangular := by
      intro i j hij
      simp only [Matrix.of_apply]
      rw [ite_eq_right_iff]
      intro hle
      exfalso
      exact absurd hij (not_lt.mpr hle)
    rw [Matrix.det_of_isUpperTriangular htri]
    simp⟩

private theorem sl2Upper_pencilTensor {m : ℕ} (s : ℂ) :
    ∃ (B : Matrix.SpecialLinearGroup (Fin m) ℂ)
      (C : Matrix.SpecialLinearGroup (Fin (m + 1)) ℂ),
      slAction3 (sl2Upper s, 1, 1) (pencilTensor (m + 1)) =
        slAction3 (1, B, C) (pencilTensor (m + 1)) := by
  let U : Matrix.SpecialLinearGroup (Fin m) ℂ := pascalUpper m s
  let K : Matrix.SpecialLinearGroup (Fin (m + 1)) ℂ := pascalUpper (m + 1) s
  let Kt : Matrix.SpecialLinearGroup (Fin (m + 1)) ℂ := ⟨K.1ᵀ, by rw [Matrix.det_transpose, K.prop]⟩
  let P₀ : Tensor3 2 m (m + 1) := pencilTensor (m + 1)
  refine ⟨U, Kt⁻¹, ?_⟩
  change slAction3 (sl2Upper s, 1, 1) P₀ = slAction3 (1, U, Kt⁻¹) P₀
  suffices hinv : slAction3 (sl2Upper s, 1, Kt) P₀ = slAction3 (1, U, 1) P₀ by
    have hact1 : slAction3 (sl2Upper s, 1, 1) P₀ =
        slAction3 (1, 1, Kt⁻¹) (slAction3 (sl2Upper s, 1, Kt) P₀) := by
      rw [← slAction3_mul]; congr 1
      ext <;> simp [Matrix.SpecialLinearGroup.coe_one]
    have hact2 : slAction3 (1, 1, Kt⁻¹) (slAction3 (1, U, 1) P₀) =
        slAction3 (1, U, Kt⁻¹) P₀ := by
      rw [← slAction3_mul]; congr 1
      ext <;> simp [Matrix.SpecialLinearGroup.coe_one]
    rw [hact1, hinv, hact2]
  have hPascal : ∀ (j : Fin m) (d : Fin (m + 1)),
      K.1 ⟨j.1, by omega⟩ d + s * K.1 ⟨j.1 + 1, by omega⟩ d =
        if hdm : d.1 < m then U.1 j ⟨d.1, hdm⟩ else 0 := by
    intro j d
    by_cases hdm : d.1 < m
    · simp only [hdm, ↓reduceDIte]
      dsimp only [K, U, pascalUpper]
      simp only [Matrix.of_apply]
      by_cases hjd : j.1 ≤ d.1
      · simp only [hjd, ↓reduceIte, Nat.add_sub_cancel]
        by_cases hj1 : j.1 + 1 ≤ d.1
        · simp only [hj1, ↓reduceIte]
          have hchoose : Nat.choose (m - j.1) (d.1 - j.1) =
              Nat.choose (m - 1 - j.1) (d.1 - j.1) +
              Nat.choose (m - 1 - j.1) (d.1 - (j.1 + 1)) := by
            have h1 : m - j.1 = (m - 1 - j.1) + 1 := by omega
            have h2 : d.1 - j.1 = (d.1 - (j.1 + 1)) + 1 := by omega
            rw [h1, h2, Nat.choose_succ_succ, add_comm]
          have hpow : s * (-s) ^ (d.1 - (j.1 + 1)) = - ((-s) ^ (d.1 - j.1)) := by
            have hd' : d.1 - j.1 = (d.1 - (j.1 + 1)) + 1 := by omega
            rw [hd', pow_succ']; ring
          have hm1 : m - (j.1 + 1) = m - 1 - j.1 := by omega
          rw [hm1, hchoose, Nat.cast_add, mul_add]
          linear_combination (Nat.choose (m - 1 - j.1) (d.1 - (j.1 + 1)) : ℂ) * hpow
        · have hd_eq : d.1 = j.1 := by omega
          simp only [hd_eq, Nat.sub_self, pow_zero, one_mul, Nat.choose_zero_right,
            Nat.not_succ_le_self, ↓reduceIte, mul_zero, add_zero]
      · have hjd1 : ¬ j.1 + 1 ≤ d.1 := by omega
        simp only [hjd, hjd1, ↓reduceIte, mul_zero, add_zero]
    · have hd_eq : d.1 = m := by omega
      simp only [hdm, ↓reduceDIte]
      dsimp only [K, pascalUpper]
      simp only [Matrix.of_apply, Nat.add_sub_cancel, hd_eq,
        (by omega : j.1 ≤ m), (by omega : j.1 + 1 ≤ m), ↓reduceIte, Nat.choose_self,
        Nat.cast_one, mul_one]
      have hpow : s * (-s) ^ (m - (j.1 + 1)) = - ((-s) ^ (m - j.1)) := by
        have hm' : m - j.1 = (m - (j.1 + 1)) + 1 := by omega
        rw [hm', pow_succ']; ring
      rw [hpow]; ring
  ext i j0 d
  simp only [slAction3_apply, map3_apply, Matrix.SpecialLinearGroup.coe_one, sl2Upper, Kt,
    Matrix.one_apply, P₀, pencilTensor_apply]
  refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun i'' => Fin.elim0 i'') i') i
  · change (∑ i' : Fin 2, ∑ j' : Fin m, ∑ k' : Fin (m + 1),
        (!![1, s; 0, 1] 0 i') * (if j0 = j' then 1 else 0) * K.1 k' d *
          (if (i' : ℕ) + (j' : ℕ) = (k' : ℕ) then 1 else 0)) =
      (∑ i' : Fin 2, ∑ j' : Fin m, ∑ k' : Fin (m + 1),
        (if (0 : Fin 2) = i' then (1 : ℂ) else 0) * U.1 j0 j' * (if d = k' then 1 else 0) *
          (if (i' : ℕ) + (j' : ℕ) = (k' : ℕ) then 1 else 0))
    have hL : (∑ i' : Fin 2, ∑ j' : Fin m, ∑ k' : Fin (m + 1),
        (!![1, s; 0, 1] 0 i') * (if j0 = j' then 1 else 0) * K.1 k' d *
          (if (i' : ℕ) + (j' : ℕ) = (k' : ℕ) then 1 else 0)) =
        K.1 ⟨j0.1, by omega⟩ d + s * K.1 ⟨j0.1 + 1, by omega⟩ d := by
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
      have hs0 : (∑ j' : Fin m, ∑ k' : Fin (m + 1),
          1 * (if j0 = j' then (1 : ℂ) else 0) * K.1 k' d *
            (if 0 + (j' : ℕ) = (k' : ℕ) then 1 else 0)) = K.1 ⟨j0.1, by omega⟩ d := by
        rw [Finset.sum_eq_single j0]
        · rw [Finset.sum_eq_single ⟨j0.1, by omega⟩]
          · simp
          · intro k' _ hk'
            have hne : j0.1 ≠ k'.1 := fun h => hk' (Fin.ext h.symm)
            simp only [zero_add, hne, ↓reduceIte, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro j' _ hj'; simp [hj'.symm]
        · intro hmem; exact absurd (Finset.mem_univ j0) hmem
      have hs1 : (∑ j' : Fin m, ∑ k' : Fin (m + 1),
          s * (if j0 = j' then (1 : ℂ) else 0) * K.1 k' d *
            (if 1 + (j' : ℕ) = (k' : ℕ) then 1 else 0)) = s * K.1 ⟨j0.1 + 1, by omega⟩ d := by
        rw [Finset.sum_eq_single j0]
        · rw [Finset.sum_eq_single ⟨j0.1 + 1, by omega⟩]
          · simp [add_comm]
          · intro k' _ hk'
            have hne : 1 + j0.1 ≠ k'.1 := fun h => hk' (Fin.ext (show k'.1 = j0.1 + 1 by omega))
            simp only [hne, ↓reduceIte, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro j' _ hj'; simp [hj'.symm]
        · intro hmem; exact absurd (Finset.mem_univ j0) hmem
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hs0, hs1]
    have hR : (∑ i' : Fin 2, ∑ j' : Fin m, ∑ k' : Fin (m + 1),
        (if (0 : Fin 2) = i' then (1 : ℂ) else 0) * U.1 j0 j' * (if d = k' then 1 else 0) *
          (if (i' : ℕ) + (j' : ℕ) = (k' : ℕ) then 1 else 0)) =
        if hdm : d.1 < m then U.1 j0 ⟨d.1, hdm⟩ else 0 := by
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ↓reduceIte,
        (by decide : ¬ (0 : Fin 2) = 1), zero_mul, Finset.sum_const_zero, add_zero]
      by_cases hdm : d.1 < m
      · simp only [hdm, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨d.1, hdm⟩]
        · rw [Finset.sum_eq_single d]
          · simp
          · intro k' _ hk'; simp [hk'.symm]
          · intro hmem; exact absurd (Finset.mem_univ d) hmem
        · intro j' _ hj'
          rw [Finset.sum_eq_single d]
          · have hne : j'.1 ≠ d.1 := fun h => hj' (Fin.ext h)
            simp only [zero_add, hne, ↓reduceIte, mul_zero]
          · intro k' _ hk'; simp [hk'.symm]
          · intro hmem; exact absurd (Finset.mem_univ d) hmem
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [hdm, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_
        by_cases hk : d = k'
        · subst hk
          have hne : j'.1 ≠ d.1 := fun h => hdm (by omega)
          simp only [zero_add, hne, ↓reduceIte, mul_zero]
        · simp [hk]
    rw [hL, hR, hPascal]
  · change (∑ i' : Fin 2, ∑ j' : Fin m, ∑ k' : Fin (m + 1),
        (!![1, s; 0, 1] 1 i') * (if j0 = j' then 1 else 0) * K.1 k' d *
          (if (i' : ℕ) + (j' : ℕ) = (k' : ℕ) then 1 else 0)) =
      (∑ i' : Fin 2, ∑ j' : Fin m, ∑ k' : Fin (m + 1),
        (if (1 : Fin 2) = i' then (1 : ℂ) else 0) * U.1 j0 j' * (if d = k' then 1 else 0) *
          (if (i' : ℕ) + (j' : ℕ) = (k' : ℕ) then 1 else 0))
    have hL : (∑ i' : Fin 2, ∑ j' : Fin m, ∑ k' : Fin (m + 1),
        (!![1, s; 0, 1] 1 i') * (if j0 = j' then 1 else 0) * K.1 k' d *
          (if (i' : ℕ) + (j' : ℕ) = (k' : ℕ) then 1 else 0)) =
        K.1 ⟨j0.1 + 1, by omega⟩ d := by
      simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, zero_mul, Finset.sum_const_zero, zero_add, Fin.val_one]
      rw [Finset.sum_eq_single j0]
      · rw [Finset.sum_eq_single ⟨j0.1 + 1, by omega⟩]
        · simp [add_comm]
        · intro k' _ hk'
          have hne : 1 + j0.1 ≠ k'.1 := fun h => hk' (Fin.ext (show k'.1 = j0.1 + 1 by omega))
          simp only [hne, ↓reduceIte, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro j' _ hj'; simp [hj'.symm]
      · intro hmem; exact absurd (Finset.mem_univ j0) hmem
    have hR : (∑ i' : Fin 2, ∑ j' : Fin m, ∑ k' : Fin (m + 1),
        (if (1 : Fin 2) = i' then (1 : ℂ) else 0) * U.1 j0 j' * (if d = k' then 1 else 0) *
          (if (i' : ℕ) + (j' : ℕ) = (k' : ℕ) then 1 else 0)) =
        if hd0 : 0 < d.1 then U.1 j0 ⟨d.1 - 1, by omega⟩ else 0 := by
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
        (by decide : ¬ (1 : Fin 2) = 0), ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
      by_cases hd0 : 0 < d.1
      · simp only [hd0, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨d.1 - 1, by omega⟩]
        · rw [Finset.sum_eq_single d]
          · simp [show 1 + (d.1 - 1) = d.1 by omega]
          · intro k' _ hk'; simp [hk'.symm]
          · intro hmem; exact absurd (Finset.mem_univ d) hmem
        · intro j' _ hj'
          rw [Finset.sum_eq_single d]
          · have hne : 1 + j'.1 ≠ d.1 := fun h => hj' (Fin.ext (show j'.1 = d.1 - 1 by omega))
            simp only [hne, ↓reduceIte, mul_zero]
          · intro k' _ hk'; simp [hk'.symm]
          · intro hmem; exact absurd (Finset.mem_univ d) hmem
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [hd0, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => ?_
        by_cases hk : d = k'
        · subst hk
          have hne : (1 : ℕ) + j'.1 ≠ d.1 := fun h => hd0 (by omega)
          simp only [hne, ↓reduceIte, mul_zero]
        · simp [hk]
    rw [hL, hR]
    by_cases hd0 : 0 < d.1
    · simp only [hd0, ↓reduceDIte]
      dsimp only [K, U, pascalUpper]
      simp only [Matrix.of_apply]
      by_cases hjd : j0.1 + 1 ≤ d.1
      · have hjd' : j0.1 ≤ d.1 - 1 := by omega
        simp only [hjd, hjd', ↓reduceIte, Nat.add_sub_cancel]
        have h1 : m - 1 - j0.1 = m - (j0.1 + 1) := by omega
        have h2 : d.1 - 1 - j0.1 = d.1 - (j0.1 + 1) := by omega
        rw [h1, h2]
      · have hjd' : ¬ j0.1 ≤ d.1 - 1 := by omega
        simp only [hjd, hjd', ↓reduceIte]
    · simp only [hd0, ↓reduceDIte]
      have hd_eq : d.1 = 0 := by omega
      dsimp only [K, pascalUpper]
      simp only [Matrix.of_apply, hd_eq]
      rw [ite_eq_right_iff]
      intro hle
      exfalso
      omega

private def revPermMat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if j = Fin.rev i then 1 else 0

private theorem revPermMat_mul_self (n : ℕ) : revPermMat n * revPermMat n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.rev i)]
  · simp [revPermMat, eq_comm]
  · intro x _ hx; simp [revPermMat, hx]
  · intro hi; exact absurd (Finset.mem_univ _) hi

private theorem det_conj_revPermMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (revPermMat n * M * revPermMat n).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (revPermMat n).det M.det, mul_assoc,
    ← Matrix.det_mul, revPermMat_mul_self, Matrix.det_one, mul_one]

private theorem sl2Lower_pencilTensor {m : ℕ} (s : ℂ) :
    ∃ (B : Matrix.SpecialLinearGroup (Fin m) ℂ)
      (C : Matrix.SpecialLinearGroup (Fin (m + 1)) ℂ),
      slAction3 (sl2Lower s, 1, 1) (pencilTensor (m + 1)) =
        slAction3 (1, B, C) (pencilTensor (m + 1)) := by
  rcases sl2Upper_pencilTensor (m := m) s with ⟨Bu, Cu, hU⟩
  let J2 := revPermMat 2
  let Jm := revPermMat m
  let Jm1 := revPermMat (m + 1)
  let B : Matrix.SpecialLinearGroup (Fin m) ℂ :=
    ⟨Jm * Bu.1 * Jm, by rw [det_conj_revPermMat, Bu.prop]⟩
  let C : Matrix.SpecialLinearGroup (Fin (m + 1)) ℂ :=
    ⟨Jm1 * Cu.1 * Jm1, by rw [det_conj_revPermMat, Cu.prop]⟩
  refine ⟨B, C, ?_⟩
  have hP_rev : map3 J2 Jm Jm1 (pencilTensor (m + 1)) = pencilTensor (m + 1) := by
    ext i j k
    simp only [map3_apply, J2, Jm, Jm1, revPermMat, Matrix.of_apply, pencilTensor_apply]
    rw [Finset.sum_eq_single (Fin.rev i)]
    · rw [Finset.sum_eq_single (Fin.rev j)]
      · rw [Finset.sum_eq_single (Fin.rev k)]
        · simp only [↓reduceIte, one_mul, Fin.val_rev]
          split_ifs with h₁ h₂ h₂
          · rfl
          · exfalso; apply h₂; omega
          · exfalso; apply h₁; omega
          · rfl
        · intro k' _ hk'; simp [hk']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro j' _ hj'; simp [hj']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro i' _ hi'; simp [hi']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hL_conj : J2 * (sl2Upper s).1 * J2 = (sl2Lower s).1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [J2, revPermMat, sl2Upper, sl2Lower, Matrix.mul_apply, Fin.sum_univ_two]
  have hU_m : map3 (sl2Upper s).1 (1 : Matrix (Fin m) (Fin m) ℂ)
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (pencilTensor (m + 1)) =
      map3 (1 : Matrix (Fin 2) (Fin 2) ℂ) Bu.1 Cu.1 (pencilTensor (m + 1)) := by
    simpa [slAction3_apply, Matrix.SpecialLinearGroup.coe_one] using hU
  calc slAction3 (sl2Lower s, 1, 1) (pencilTensor (m + 1))
      = map3 (sl2Lower s).1 1 1 (pencilTensor (m + 1)) := by
        simp [slAction3_apply, Matrix.SpecialLinearGroup.coe_one]
    _ = map3 (J2 * (sl2Upper s).1 * J2) (Jm * 1 * Jm) (Jm1 * 1 * Jm1)
          (pencilTensor (m + 1)) := by
        rw [hL_conj, Matrix.mul_one, Matrix.mul_one, revPermMat_mul_self, revPermMat_mul_self]
    _ = map3 J2 Jm Jm1 (map3 (sl2Upper s).1 1 1 (map3 J2 Jm Jm1 (pencilTensor (m + 1)))) := by
        rw [map3_comp, map3_comp]
    _ = map3 J2 Jm Jm1 (map3 1 Bu.1 Cu.1 (pencilTensor (m + 1))) := by
        rw [hP_rev, hU_m]
    _ = map3 (J2 * 1) (Jm * Bu.1) (Jm1 * Cu.1) (map3 J2 Jm Jm1 (pencilTensor (m + 1))) := by
        rw [hP_rev, map3_comp]
    _ = map3 (J2 * 1 * J2) (Jm * Bu.1 * Jm) (Jm1 * Cu.1 * Jm1) (pencilTensor (m + 1)) := by
        rw [map3_comp]
    _ = map3 1 (Jm * Bu.1 * Jm) (Jm1 * Cu.1 * Jm1) (pencilTensor (m + 1)) := by
        rw [Matrix.mul_one, revPermMat_mul_self]
    _ = slAction3 (1, B, C) (pencilTensor (m + 1)) := by
        simp only [slAction3_apply, Matrix.SpecialLinearGroup.coe_one, B, C]

private theorem slAction3_mode1_eq_modes23 {m : ℕ} (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ∃ (B : Matrix.SpecialLinearGroup (Fin m) ℂ)
      (C : Matrix.SpecialLinearGroup (Fin (m + 1)) ℂ),
      slAction3 (A, 1, 1) (pencilTensor (m + 1)) =
        slAction3 (1, B, C) (pencilTensor (m + 1)) := by
  have hgen : ∀ (A₁ A₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ),
      (∃ B₁ C₁, slAction3 (A₁, 1, 1) (pencilTensor (m + 1)) =
        slAction3 (1, B₁, C₁) (pencilTensor (m + 1))) →
      (∃ B₂ C₂, slAction3 (A₂, 1, 1) (pencilTensor (m + 1)) =
        slAction3 (1, B₂, C₂) (pencilTensor (m + 1))) →
      ∃ B C, slAction3 (A₁ * A₂, 1, 1) (pencilTensor (m + 1)) =
        slAction3 (1, B, C) (pencilTensor (m + 1)) := by
    rintro A₁ A₂ ⟨B₁, C₁, h₁⟩ ⟨B₂, C₂, h₂⟩
    refine ⟨B₂ * B₁, C₂ * C₁, ?_⟩
    have hmul1 : (A₁ * A₂, (1 : Matrix.SpecialLinearGroup (Fin m) ℂ),
        (1 : Matrix.SpecialLinearGroup (Fin (m + 1)) ℂ)) =
        (A₁, 1, 1) * (A₂, 1, 1) := by ext <;> simp
    have hmul2 : (A₁, (1 : Matrix.SpecialLinearGroup (Fin m) ℂ),
        (1 : Matrix.SpecialLinearGroup (Fin (m + 1)) ℂ)) * (1, B₂, C₂) =
        (1, B₂, C₂) * (A₁, 1, 1) := by ext <;> simp
    have hmul3 : ((1 : Matrix.SpecialLinearGroup (Fin 2) ℂ), B₂, C₂) * (1, B₁, C₁) =
        (1, B₂ * B₁, C₂ * C₁) := by ext <;> simp
    rw [hmul1, slAction3_mul, h₂, ← slAction3_mul, hmul2, slAction3_mul, h₁, ← slAction3_mul, hmul3]
  rcases sl2_gen_decomp A with ⟨s₁, t, ht, s₂, rfl⟩ | ⟨s₁, t, ht, s₂, rfl⟩
  · exact hgen _ _ (hgen _ _ (sl2Lower_pencilTensor s₁) (sl2Diag_pencilTensor ht))
      (sl2Upper_pencilTensor s₂)
  · exact hgen _ _ (hgen _ _ (hgen _ _ (hgen _ _ (hgen _ _
      (sl2Lower_pencilTensor 1) (sl2Upper_pencilTensor (-1))) (sl2Lower_pencilTensor 1))
      (sl2Lower_pencilTensor s₁)) (sl2Diag_pencilTensor ht)) (sl2Upper_pencilTensor s₂)

private theorem pencilMinorVec_mul_right {m : ℕ} {R : Type*} [CommRing R]
    (N : Matrix (Fin m) (Fin (m + 1)) R) (C : Matrix.SpecialLinearGroup (Fin (m + 1)) R) :
    C.1ᵀ *ᵥ (fun k : Fin (m + 1) =>
        (-1 : R) ^ (k : ℕ) * ((N * C.1ᵀ).submatrix id k.succAbove).det) =
      fun r : Fin (m + 1) => (-1 : R) ^ (r : ℕ) * (N.submatrix id r.succAbove).det := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of (Matrix.vecCons (fun k => C.1 k r) (N * C.1ᵀ))
  have hdetA_exp : A.det = ∑ k : Fin (m + 1),
      C.1 k r * ((-1 : R) ^ (k : ℕ) * ((N * C.1ᵀ).submatrix id k.succAbove).det) := by
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : A.submatrix Fin.succ k.succAbove = (N * C.1ᵀ).submatrix id k.succAbove := by
      ext i j; rfl
    have hA0 : A 0 k = C.1 k r := rfl
    rw [hsub, hA0]
    ring
  let er : Fin (m + 1) → R := Pi.single r (1 : R)
  have hA_fac : A = Matrix.of (Matrix.vecCons er N) * C.1ᵀ := by
    ext i k
    refine Fin.cases ?_ (fun i' => ?_) i
    · change C.1 k r = ∑ l : Fin (m + 1), er l * (C.1ᵀ l k)
      rw [Finset.sum_eq_single r]
      · simp [er]
      · intro l _ hl; simp [er, Pi.single_eq_of_ne hl]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · rfl
  have hdet_fac : A.det = (Matrix.of (Matrix.vecCons er N)).det := by
    rw [hA_fac, Matrix.det_mul, Matrix.det_transpose, C.prop, mul_one]
  have hdet_lhs : (Matrix.of (Matrix.vecCons er N)).det =
      (-1 : R) ^ (r : ℕ) * (N.submatrix id r.succAbove).det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single r]
    · have hrow0 : Matrix.of (Matrix.vecCons er N) 0 r = 1 := by
        change er r = 1; simp [er]
      have hsub : (Matrix.of (Matrix.vecCons er N)).submatrix
          Fin.succ r.succAbove = N.submatrix id r.succAbove := by ext i j; rfl
      rw [hrow0, hsub, mul_one]
    · intro k _ hk
      have hrow0 : Matrix.of (Matrix.vecCons er N) 0 k = 0 := by
        change er k = 0
        simp [er, hk]
      rw [hrow0, mul_zero, zero_mul]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  rw [← hdetA_exp, hdet_fac, hdet_lhs]

private theorem pencilCoeffMat_slAction3_modes23 {m : ℕ}
    (B : Matrix.SpecialLinearGroup (Fin m) ℂ)
    (C : Matrix.SpecialLinearGroup (Fin (m + 1)) ℂ)
    (T : Tensor3 2 m (m + 1)) :
    C.1ᵀ * pencilCoeffMat (slAction3 (1, B, C) T) = pencilCoeffMat T := by
  have hM : pencilMatrix (slAction3 (1, B, C) T) =
      B.1.map Polynomial.C * pencilMatrix T * (C.1ᵀ).map Polynomial.C := by
    refine Matrix.ext fun j k => ?_
    have hL0 : slAction3 (1, B, C) T 0 j k =
        ∑ j' : Fin m, ∑ k' : Fin (m + 1), B.1 j j' * C.1 k k' * T 0 j' k' := by
      simp only [slAction3_apply, map3_apply, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply,
        Fin.sum_univ_two, ↓reduceIte, (by decide : ¬ (0 : Fin 2) = 1), one_mul, zero_mul,
        Finset.sum_const_zero, add_zero]
    have hL1 : slAction3 (1, B, C) T 1 j k =
        ∑ j' : Fin m, ∑ k' : Fin (m + 1), B.1 j j' * C.1 k k' * T 1 j' k' := by
      simp only [slAction3_apply, map3_apply, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply,
        Fin.sum_univ_two, ↓reduceIte, (by decide : ¬ (1 : Fin 2) = 0), one_mul, zero_mul,
        Finset.sum_const_zero, zero_add]
    simp only [pencilMatrix_apply, Matrix.mul_apply, Matrix.map_apply,
      Matrix.transpose_apply, hL0, hL1, map_sum, map_mul, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun k' _ => ?_
    ring
  have hminor : ∀ r : Fin (m + 1),
      ∑ k : Fin (m + 1), Polynomial.C (C.1 k r) * pencilMinorVec (slAction3 (1, B, C) T) k =
        pencilMinorVec T r := by
    intro r
    let C_poly : Matrix.SpecialLinearGroup (Fin (m + 1)) (Polynomial ℂ) :=
      ⟨C.1.map Polynomial.C, by
        change (RingHom.mapMatrix Polynomial.C C.1).det = 1
        rw [← RingHom.map_det, C.prop, map_one]⟩
    let N := B.1.map Polynomial.C * pencilMatrix T
    have hmul_B : ∀ k : Fin (m + 1),
        ((N * C_poly.1ᵀ).submatrix id k.succAbove).det =
          ((pencilMatrix (slAction3 (1, B, C) T)).submatrix id k.succAbove).det := fun k => by
      rw [hM]; rfl
    have hmul_rel := congrFun (pencilMinorVec_mul_right N C_poly) r
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, C_poly, Matrix.map_apply]
      at hmul_rel
    have hLHS : (∑ k : Fin (m + 1), Polynomial.C (C.1 k r) *
        pencilMinorVec (slAction3 (1, B, C) T) k) =
        ∑ k : Fin (m + 1), Polynomial.C (C.1 k r) *
          ((-1 : Polynomial ℂ) ^ (k : ℕ) * ((N * C_poly.1ᵀ).submatrix id k.succAbove).det) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hmul_B k]; rfl
    have hRHS : (-1 : Polynomial ℂ) ^ (r : ℕ) * (N.submatrix id r.succAbove).det =
        pencilMinorVec T r := by
      have hsub_N : N.submatrix id r.succAbove =
          RingHom.mapMatrix Polynomial.C B.1 * (pencilMatrix T).submatrix id r.succAbove := by
        ext i s; simp [N, Matrix.mul_apply]
      rw [hsub_N, Matrix.det_mul, ← RingHom.map_det, B.prop, map_one, one_mul]
      rfl
    exact hLHS.trans (hmul_rel.trans hRHS)
  ext r d
  rw [Matrix.mul_apply]
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff d.1) (hminor r)
  let coeffHom (n : ℕ) : Polynomial ℂ →+ ℂ :=
    ⟨⟨fun p => p.coeff n, Polynomial.coeff_zero n⟩, fun p q => Polynomial.coeff_add p q n⟩
  have hsum_coeff : (∑ k : Fin (m + 1),
      Polynomial.C (C.1 k r) * pencilMinorVec (slAction3 (1, B, C) T) k).coeff d.1 =
      ∑ k : Fin (m + 1),
        (Polynomial.C (C.1 k r) * pencilMinorVec (slAction3 (1, B, C) T) k).coeff d.1 :=
    map_sum (coeffHom d.1) _ Finset.univ
  rw [hsum_coeff] at hc
  simpa only [Matrix.transpose_apply, pencilCoeffMat_apply, Polynomial.coeff_C_mul]
    using hc

private theorem continuous_pencilCoeffMat {m : ℕ} :
    Continuous (pencilCoeffMat (m := m)) := by
  let v : Fin (m + 1) → ℂ := fun r => (r : ℂ)
  let V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.vandermonde v
  have hv_inj : Function.Injective v := fun r₁ r₂ h => Fin.ext (Nat.cast_injective h)
  have hV_det : V.det ≠ 0 := (Matrix.det_vandermonde_ne_zero_iff (v := v)).mpr hv_inj
  have hV_inv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hV_det)
  have hcoeff_eq : ∀ (T : Tensor3 2 m (m + 1)) (k d : Fin (m + 1)),
      pencilCoeffMat T k d = ∑ r : Fin (m + 1), V⁻¹ d r * ((-1 : ℂ) ^ (k : ℕ) *
        (Matrix.of fun j s =>
          T 0 j (k.succAbove s) * (r : ℂ) + T 1 j (k.succAbove s)).det) := by
    intro T k d
    have heval : ∀ r : Fin (m + 1),
        (∑ d' : Fin (m + 1), V r d' * pencilCoeffMat T k d') =
          (-1 : ℂ) ^ (k : ℕ) * (Matrix.of fun j s =>
            T 0 j (k.succAbove s) * (r : ℂ) + T 1 j (k.succAbove s)).det := by
      intro r
      have hs := congrArg (Polynomial.evalRingHom (r : ℂ)) (pencilMinorVec_eq_sum T k)
      change (pencilMinorVec T k).eval (r : ℂ) =
        (Polynomial.evalRingHom (r : ℂ)) (∑ d' : Fin (m + 1),
          Polynomial.C (pencilCoeffMat T k d') * Polynomial.X ^ (d' : ℕ)) at hs
      rw [map_sum] at hs
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] at hs
      have hLHS : ∑ d' : Fin (m + 1), V r d' * pencilCoeffMat T k d' =
          ∑ x : Fin (m + 1), pencilCoeffMat T k x * (r : ℂ) ^ (x : ℕ) :=
        Finset.sum_congr rfl fun x _ => by dsimp [V, v]; rw [mul_comm]
      rw [hLHS, ← hs, pencilMinorVec_eq]
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one]
      congr 1
      let ev : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom (r : ℂ)
      change ev ((pencilMatrix T).submatrix id k.succAbove).det = _
      rw [RingHom.map_det]
      congr 1; ext j s
      simp [pencilMatrix_apply, ev]
    calc pencilCoeffMat T k d
        = ∑ d' : Fin (m + 1), (V⁻¹ * V) d d' * pencilCoeffMat T k d' := by
          rw [hV_inv]; simp [Matrix.one_apply]
      _ = ∑ d' : Fin (m + 1), (∑ r : Fin (m + 1), V⁻¹ d r * V r d') * pencilCoeffMat T k d' := by
          simp_rw [Matrix.mul_apply]
      _ = ∑ r : Fin (m + 1), V⁻¹ d r * ∑ d' : Fin (m + 1), V r d' * pencilCoeffMat T k d' := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]
      _ = ∑ r : Fin (m + 1), V⁻¹ d r * ((-1 : ℂ) ^ (k : ℕ) *
            (Matrix.of fun j s =>
              T 0 j (k.succAbove s) * (r : ℂ) + T 1 j (k.succAbove s)).det) :=
          Finset.sum_congr rfl fun r _ => by rw [heval r]
  refine continuous_pi fun k => continuous_pi fun d => ?_
  simp_rw [hcoeff_eq _ k d]
  have hterm : ∀ r : Fin (m + 1), Continuous fun T : Tensor3 2 m (m + 1) =>
      V⁻¹ d r * ((-1 : ℂ) ^ (k : ℕ) * (Matrix.of fun j s =>
        T 0 j (k.succAbove s) * (r : ℂ) + T 1 j (k.succAbove s)).det) := fun r => by
    refine continuous_const.mul (continuous_const.mul (Continuous.matrix_det ?_))
    refine continuous_pi fun j => continuous_pi fun s => ?_
    fun_prop
  fun_prop

private theorem tendsto_map3 {a b c a' b' c' : ℕ}
    {An : ℕ → Matrix (Fin a') (Fin a) ℂ} {A : Matrix (Fin a') (Fin a) ℂ}
    {Bn : ℕ → Matrix (Fin b') (Fin b) ℂ} {B : Matrix (Fin b') (Fin b) ℂ}
    {Cn : ℕ → Matrix (Fin c') (Fin c) ℂ} {C : Matrix (Fin c') (Fin c) ℂ}
    {Xn : ℕ → Tensor3 a b c} {X : Tensor3 a b c}
    (hA : Tendsto An atTop (𝓝 A)) (hB : Tendsto Bn atTop (𝓝 B))
    (hC : Tendsto Cn atTop (𝓝 C)) (hX : Tendsto Xn atTop (𝓝 X)) :
    Tendsto (fun n => map3 (An n) (Bn n) (Cn n) (Xn n)) atTop (𝓝 (map3 A B C X)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    tendsto_pi_nhds.mpr fun k => ?_
  have hsum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
      (f : ι → ℕ → ℂ) (g : ι → ℂ),
      (∀ x ∈ s, Tendsto (f x) atTop (𝓝 (g x))) →
      Tendsto (fun n => ∑ x ∈ s, f x n) atTop (𝓝 (∑ x ∈ s, g x)) := fun s f g hf => by
    induction s using Finset.induction with
    | empty => simp
    | @insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      exact (hf x (Finset.mem_insert_self x s)).add
        (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))
  exact hsum Finset.univ _ _ fun i' _ => hsum Finset.univ _ _ fun j' _ =>
    hsum Finset.univ _ _ fun k' _ => by
      have hcA : Continuous (fun M : Matrix (Fin a') (Fin a) ℂ => M i i') := by fun_prop
      have hcB : Continuous (fun M : Matrix (Fin b') (Fin b) ℂ => M j j') := by fun_prop
      have hcC : Continuous (fun M : Matrix (Fin c') (Fin c) ℂ => M k k') := by fun_prop
      have hcX : Continuous (fun T : Tensor3 a b c => T i' j' k') := by fun_prop
      exact ((((hcA.tendsto A).comp hA).mul ((hcB.tendsto B).comp hB)).mul
        ((hcC.tendsto C).comp hC)).mul ((hcX.tendsto X).comp hX)

private theorem lemma_P_c_closed_SL_orbit_succ (m : ℕ) :
    @IsSLPolystable3 2 m (m + 1) (pencilTensor (m + 1)) := by
  let P₀ : Tensor3 2 m (m + 1) := pencilTensor (m + 1)
  change IsSLPolystable3 P₀
  rw [isSLPolystable3_iff]
  rw [← closure_eq_iff_isClosed]
  refine Set.Subset.antisymm (fun R hR => ?_) subset_closure
  rcases mem_closure_iff_seq_limit.mp hR with ⟨x, hx_mem, hx_lim⟩
  choose gseq hgseq using hx_mem
  have hred : ∀ n : ℕ, ∃ (Bn : Matrix.SpecialLinearGroup (Fin m) ℂ)
      (Cn : Matrix.SpecialLinearGroup (Fin (m + 1)) ℂ),
      x n = slAction3 (1, Bn, Cn) P₀ := fun n => by
    rcases slAction3_mode1_eq_modes23 (m := m) (gseq n).1 with ⟨B₀, C₀, hmode⟩
    refine ⟨(gseq n).2.1 * B₀, (gseq n).2.2 * C₀, ?_⟩
    change slAction3 ((gseq n).1, 1, 1) P₀ = slAction3 (1, B₀, C₀) P₀ at hmode
    dsimp only at hgseq
    rw [← hgseq n]
    have hg_split : gseq n = (1, (gseq n).2.1, (gseq n).2.2) * ((gseq n).1, 1, 1) := by
      ext <;> simp
    have hmul : (1, (gseq n).2.1, (gseq n).2.2) * (1, B₀, C₀) =
        ((1 : Matrix.SpecialLinearGroup (Fin 2) ℂ), (gseq n).2.1 * B₀, (gseq n).2.2 * C₀) := by
      ext <;> simp
    conv_lhs => rw [hg_split, slAction3_mul, hmode, ← slAction3_mul, hmul]
  choose Bseq Cseq hx_eq using hred
  have hK_eq : ∀ n : ℕ,
      (Cseq n).1ᵀ * pencilCoeffMat (x n) = pencilCoeffMat P₀ :=
    fun n => by rw [hx_eq n]; exact pencilCoeffMat_slAction3_modes23 (Bseq n) (Cseq n) _
  have hK_det_n : ∀ n : ℕ, (pencilCoeffMat (x n)).det =
      (pencilCoeffMat P₀).det := fun n => by
    have h := congrArg Matrix.det (hK_eq n)
    rw [Matrix.det_mul, Matrix.det_transpose, (Cseq n).prop, one_mul] at h
    exact h
  have hK_lim : Tendsto (fun n => pencilCoeffMat (x n)) atTop (𝓝 (pencilCoeffMat R)) :=
    continuous_pencilCoeffMat.continuousAt.tendsto.comp hx_lim
  have hKR_det : (pencilCoeffMat R).det ≠ 0 := by
    have hdet_lim : Tendsto (fun n => (pencilCoeffMat (x n)).det) atTop
        (𝓝 (pencilCoeffMat R).det) :=
      (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hK_lim
    have hconst : (fun n => (pencilCoeffMat (x n)).det) =
        fun _ => (pencilCoeffMat P₀).det := funext hK_det_n
    rw [hconst] at hdet_lim
    have hdet_eq : (pencilCoeffMat R).det = (pencilCoeffMat P₀).det :=
      tendsto_nhds_unique hdet_lim tendsto_const_nhds
    rw [hdet_eq]
    exact pencilCoeffMat_det_pencilTensor
  let C_inf_t : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    pencilCoeffMat P₀ * (pencilCoeffMat R)⁻¹
  let C_inf_mat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := C_inf_tᵀ
  have hC_lim : Tendsto (fun n => (Cseq n).1) atTop (𝓝 C_inf_mat) := by
    have hC_eq : ∀ n : ℕ, ((Cseq n).1)ᵀ =
        pencilCoeffMat P₀ * (pencilCoeffMat (x n))⁻¹ := fun n => by
      have hdet_n : (pencilCoeffMat (x n)).det ≠ 0 :=
        hK_det_n n ▸ pencilCoeffMat_det_pencilTensor
      have hinv := Matrix.mul_nonsing_inv (pencilCoeffMat (x n)) (isUnit_iff_ne_zero.mpr hdet_n)
      calc ((Cseq n).1)ᵀ = ((Cseq n).1)ᵀ * (pencilCoeffMat (x n) * (pencilCoeffMat (x n))⁻¹) := by
            rw [hinv, Matrix.mul_one]
        _ = (((Cseq n).1)ᵀ * pencilCoeffMat (x n)) * (pencilCoeffMat (x n))⁻¹ := by
            rw [Matrix.mul_assoc]
        _ = pencilCoeffMat P₀ * (pencilCoeffMat (x n))⁻¹ := by rw [hK_eq n]
    have hinv_cont : ContinuousAt
        (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ => (M.det)⁻¹ • M.adjugate)
        (pencilCoeffMat R) :=
      ((Continuous.matrix_det continuous_id).continuousAt.inv₀ hKR_det).smul
        (Continuous.matrix_adjugate continuous_id).continuousAt
    have hinv_eq : (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ => (M.det)⁻¹ • M.adjugate) =
        Inv.inv := funext fun M => by rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [hinv_eq] at hinv_cont
    have hinv_lim : Tendsto (fun n => (pencilCoeffMat (x n))⁻¹) atTop
        (𝓝 (pencilCoeffMat R)⁻¹) := hinv_cont.tendsto.comp hK_lim
    have hCt_lim : Tendsto (fun n => ((Cseq n).1)ᵀ) atTop (𝓝 C_inf_t) := by
      refine (tendsto_const_nhds.mul hinv_lim).congr fun n => ?_
      exact (hC_eq n).symm
    exact (Continuous.matrix_transpose continuous_id).continuousAt.tendsto.comp hCt_lim
  have hC_det : C_inf_mat.det = 1 := by
    have hdet_lim : Tendsto (fun n => (Cseq n).1.det) atTop (𝓝 C_inf_mat.det) :=
      (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hC_lim
    have hconst : (fun n => (Cseq n).1.det) = fun _ => (1 : ℂ) := funext fun n => (Cseq n).prop
    rw [hconst] at hdet_lim
    exact (tendsto_nhds_unique hdet_lim tendsto_const_nhds)
  let C_inf : Matrix.SpecialLinearGroup (Fin (m + 1)) ℂ := ⟨C_inf_mat, hC_det⟩
  let R' := slAction3 (1, 1, C_inf⁻¹) R
  let B_inf_mat : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun j j' => R' 0 j j'.castSucc
  have hB_lim : Tendsto (fun n => (Bseq n).1) atTop (𝓝 B_inf_mat) := by
    have hCinv_lim : Tendsto (fun n => ((Cseq n)⁻¹).1) atTop (𝓝 (C_inf⁻¹).1) := by
      have heq1 : ∀ n, ((Cseq n)⁻¹).1 = (Cseq n).1.adjugate := fun n => by
        rw [Matrix.SpecialLinearGroup.coe_inv]
      have heq2 : (C_inf⁻¹).1 = C_inf.1.adjugate := by rw [Matrix.SpecialLinearGroup.coe_inv]
      simp_rw [heq1, heq2]
      exact (Continuous.matrix_adjugate continuous_id).continuousAt.tendsto.comp hC_lim
    have hslice_lim : Tendsto
        (fun n => map3 (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin m) (Fin m) ℂ)
          ((Cseq n)⁻¹).1 (x n))
        atTop (𝓝 (map3 (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin m) (Fin m) ℂ)
          (C_inf⁻¹).1 R)) :=
      tendsto_map3 tendsto_const_nhds tendsto_const_nhds hCinv_lim hx_lim
    have hslice_eq : ∀ n (j j' : Fin m),
        map3 (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin m) (Fin m) ℂ) ((Cseq n)⁻¹).1 (x n)
          0 j j'.castSucc = (Bseq n).1 j j' := by
      intro n j j'
      rw [hx_eq n]
      change slAction3 (1, 1, (Cseq n)⁻¹) (slAction3 (1, Bseq n, Cseq n) P₀)
        0 j j'.castSucc = _
      rw [← slAction3_mul]
      have hmul : ((1 : Matrix.SpecialLinearGroup (Fin 2) ℂ),
          (1 : Matrix.SpecialLinearGroup (Fin m) ℂ), (Cseq n)⁻¹) * (1, Bseq n, Cseq n) =
          (1, Bseq n, 1) := by ext <;> simp
      rw [hmul]
      change (∑ i' : Fin 2, ∑ j_in : Fin m, ∑ k_in : Fin (m + 1),
          (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 i' * (Bseq n).1 j j_in *
            (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) j'.castSucc k_in *
            (if (i' : ℕ) + (j_in : ℕ) = (k_in : ℕ) then 1 else 0)) = (Bseq n).1 j j'
      rw [Fin.sum_univ_two]
      simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        one_mul, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, zero_add]
      rw [Finset.sum_eq_single j']
      · rw [Finset.sum_eq_single j'.castSucc]
        · simp
        · intro k' _ hk'
          rw [Matrix.one_apply_ne (Ne.symm hk'), mul_zero, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hx
        rw [Finset.sum_eq_single j'.castSucc]
        · have hne : (x : ℕ) ≠ (j' : ℕ) := fun h => hx (Fin.ext h)
          simp only [Matrix.one_apply_eq, Fin.val_castSucc, hne, ↓reduceIte, mul_zero]
        · intro k' _ hk'
          rw [Matrix.one_apply_ne (Ne.symm hk'), mul_zero, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro hm; exact absurd (Finset.mem_univ _) hm
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun j' => ?_
    have hc_pt : Continuous (fun T : Tensor3 2 m (m + 1) => T 0 j j'.castSucc) := by fun_prop
    exact (hc_pt.continuousAt.tendsto.comp hslice_lim).congr fun n => hslice_eq n j j'
  have hB_det : B_inf_mat.det = 1 := by
    have hdet_lim : Tendsto (fun n => (Bseq n).1.det) atTop (𝓝 B_inf_mat.det) :=
      (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hB_lim
    have hconst : (fun n => (Bseq n).1.det) = fun _ => (1 : ℂ) := funext fun n => (Bseq n).prop
    rw [hconst] at hdet_lim
    exact (tendsto_nhds_unique hdet_lim tendsto_const_nhds)
  let B_inf : Matrix.SpecialLinearGroup (Fin m) ℂ := ⟨B_inf_mat, hB_det⟩
  have hact_lim : Tendsto (fun n => x n) atTop
      (𝓝 (slAction3 (1, B_inf, C_inf) P₀)) := by
    have hseq_eq : (fun n => x n) = fun n =>
        map3 (1 : Matrix (Fin 2) (Fin 2) ℂ) (Bseq n).1 (Cseq n).1 P₀ :=
      funext fun n => by rw [hx_eq n]; rfl
    rw [hseq_eq]
    exact tendsto_map3 tendsto_const_nhds hB_lim hC_lim tendsto_const_nhds
  refine ⟨(1, B_inf, C_inf), ?_⟩
  exact tendsto_nhds_unique hact_lim hx_lim

/-- The `SL`-orbit of `pencilTensor c` is closed (Lemma 3.3). -/
theorem lemma_P_c_closed_SL_orbit (c : ℕ) : IsSLPolystable3 (pencilTensor c) := by
  by_cases hc0 : c = 0
  · subst hc0
    rw [isSLPolystable3_iff]
    have : Subsingleton (Tensor3 2 (0 - 1) 0) :=
      ⟨fun a b => funext fun i => funext fun j => funext fun k => Fin.elim0 k⟩
    exact (Set.finite_univ.subset (Set.subset_univ _)).isClosed
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
    exact lemma_P_c_closed_SL_orbit_succ m

/-! ### Semistable Characterization of `glOrbit3 (pencilTensor c)` (`corollary_P_c_all_semistable`)
-/

/-- Every `SL`-semistable tensor in `ℂ^2 ⊗ ℂ^{c-1} ⊗ ℂ^c` (`c ≥ 2`) lies in
`glOrbit3 (pencilTensor c)`, and conversely (Corollary 3.5). -/
theorem corollary_P_c_all_semistable {c : ℕ} (hc : 2 ≤ c) (S : Tensor3 2 (c - 1) c) :
    S ∈ glOrbit3 (pencilTensor c) ↔ IsSLSemistable3 S := by
  have hc1 : 1 ≤ c := by omega
  let b_fun : Fin (c - 1) → ℂ := fun j =>
    ((Real.sqrt ((c - 1 - j.1 : ℕ) : ℝ) *
      Real.sqrt ((Nat.choose (c - 1) j.1 : ℕ) : ℝ) : ℝ) : ℂ)
  let c_fun : Fin c → ℂ := fun k =>
    (((Real.sqrt ((Nat.choose (c - 1) k.1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ)
  have hb_ne : ∀ j : Fin (c - 1), b_fun j ≠ 0 := fun j => by
    have h1 : 0 < c - 1 - j.1 := by omega
    have h2 : 0 < Nat.choose (c - 1) j.1 := Nat.choose_pos (by omega)
    dsimp only [b_fun]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero
      (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h1)))
      (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h2))))
  have hc_ne : ∀ k : Fin c, c_fun k ≠ 0 := fun k => by
    have h2 : 0 < Nat.choose (c - 1) k.1 := Nat.choose_pos (by omega)
    dsimp only [c_fun]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h2))))
  let B_gl : Matrix.GeneralLinearGroup (Fin (c - 1)) ℂ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal b_fun) (by
      rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hb_ne j)
  let C_gl : Matrix.GeneralLinearGroup (Fin c) ℂ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal c_fun) (by
      rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun k _ => hc_ne k)
  let P' : Tensor3 2 (c - 1) c := glAction3 (1, B_gl, C_gl) (pencilTensor c)
  have hP'_entry : ∀ (i : Fin 2) (j : Fin (c - 1)) (k : Fin c),
      P' i j k =
        if i = 0 ∧ (j : ℕ) = (k : ℕ) then ((Real.sqrt ((c - 1 - j.1 : ℕ) : ℝ) : ℝ) : ℂ)
        else if i = 1 ∧ (j : ℕ) + 1 = (k : ℕ) then ((Real.sqrt ((j.1 + 1 : ℕ) : ℝ) : ℝ) : ℂ)
        else 0 := by
    intro i j k
    simp only [P', glAction3_apply, map3_apply, Units.val_one, Matrix.one_apply]
    have hB : (B_gl : Matrix (Fin (c - 1)) (Fin (c - 1)) ℂ) = Matrix.diagonal b_fun := rfl
    have hC : (C_gl : Matrix (Fin c) (Fin c) ℂ) = Matrix.diagonal c_fun := rfl
    rw [hB, hC]
    simp only [Matrix.diagonal_apply, pencilTensor_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, one_mul]
          rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
          · simp only [Fin.val_zero, zero_add, true_and]
            by_cases hjk : (j : ℕ) = (k : ℕ)
            · simp only [↓reduceIte, hjk, mul_one]
              dsimp only [b_fun, c_fun]
              rw [← Complex.ofReal_mul]
              congr 1
              have hch : 0 < Nat.choose (c - 1) j.1 := Nat.choose_pos (by omega)
              have hsq : Real.sqrt (Nat.choose (c - 1) j.1 : ℝ) *
                  (Real.sqrt (Nat.choose (c - 1) j.1 : ℝ))⁻¹ = 1 :=
                mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hch)))
              rw [← hjk, mul_assoc, hsq, mul_one]
            · simp [hjk]
          · simp only [Fin.val_one, (by decide : ¬ (1 : Fin 2) = 0), false_and, ↓reduceIte,
              true_and]
            by_cases hjk : 1 + (j : ℕ) = (k : ℕ)
            · have hjk' : (j : ℕ) + 1 = (k : ℕ) := by omega
              simp only [hjk, ↓reduceIte, mul_one, hjk']
              dsimp only [b_fun, c_fun]
              rw [← Complex.ofReal_mul, ← hjk']
              congr 1
              have hchoose : (j.1 + 1) * Nat.choose (c - 1) (j.1 + 1) =
                  (c - 1 - j.1) * Nat.choose (c - 1) j.1 := by
                rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
              have hchoose_r : ((j.1 + 1 : ℕ) : ℝ) * (Nat.choose (c - 1) (j.1 + 1) : ℝ) =
                  ((c - 1 - j.1 : ℕ) : ℝ) * (Nat.choose (c - 1) j.1 : ℝ) := by
                exact_mod_cast hchoose
              have hfrac : ((Nat.choose (c - 1) j.1 : ℝ) /
                  (Nat.choose (c - 1) (j.1 + 1) : ℝ)) =
                  ((j.1 + 1 : ℕ) : ℝ) / ((c - 1 - j.1 : ℕ) : ℝ) := by
                have hne1 : (Nat.choose (c - 1) (j.1 + 1) : ℝ) ≠ 0 := by
                  exact_mod_cast (Nat.choose_pos (by omega : j.1 + 1 ≤ c - 1)).ne'
                have hne2 : ((c - 1 - j.1 : ℕ) : ℝ) ≠ 0 := by
                  exact_mod_cast (by omega : c - 1 - j.1 ≠ 0)
                field_simp [hne1, hne2]; linarith
              rw [← Real.sqrt_inv, mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _),
                ← div_eq_mul_inv, hfrac, ← Real.sqrt_mul (Nat.cast_nonneg _),
                mul_div_cancel₀ _ (by
                  exact_mod_cast (by omega : c - 1 - j.1 ≠ 0) : ((c - 1 - j.1 : ℕ) : ℝ) ≠ 0)]
            · simp [hjk, show ¬ (j : ℕ) + 1 = (k : ℕ) by omega]
        · intro k' _ hk'; simp [hk'.symm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro j' _ hj'; simp [hj'.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro i' _ hi'; simp [hi'.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hP'0_entry : ∀ (j : Fin (c - 1)) (k : Fin c), P' 0 j k =
      if (j : ℕ) = (k : ℕ) then ((Real.sqrt ((c - 1 - j.1 : ℕ) : ℝ) : ℝ) : ℂ) else 0 :=
    fun j k => by simp [hP'_entry]
  have hP'1_entry : ∀ (j : Fin (c - 1)) (k : Fin c), P' 1 j k =
      if (j : ℕ) + 1 = (k : ℕ) then ((Real.sqrt ((j.1 + 1 : ℕ) : ℝ) : ℝ) : ℂ) else 0 :=
    fun j k => by simp [hP'_entry]
  have hnorm_sum : ∀ j : Fin (c - 1),
      (∑ k : Fin c, ‖P' 0 j k‖ ^ 2) = ((c - 1 - j.1 : ℕ) : ℝ) ∧
      (∑ k : Fin c, ‖P' 1 j k‖ ^ 2) = ((j.1 + 1 : ℕ) : ℝ) := by
    intro j
    constructor
    · let kj : Fin c := ⟨j.1, by omega⟩
      rw [Finset.sum_eq_single kj]
      · have hkj : (j : ℕ) = (kj : ℕ) := rfl
        rw [hP'0_entry j kj]
        simp only [hkj, ↓reduceIte, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      · intro k _ hk
        have hne : (j : ℕ) ≠ (k : ℕ) := fun h => hk (Fin.ext h.symm)
        rw [hP'0_entry j k]
        simp only [hne, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
      · intro hm; exact absurd (Finset.mem_univ kj) hm
    · let kj : Fin c := ⟨j.1 + 1, by omega⟩
      rw [Finset.sum_eq_single kj]
      · have hkj : (j : ℕ) + 1 = (kj : ℕ) := rfl
        rw [hP'1_entry j kj]
        simp only [hkj, ↓reduceIte, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      · intro k _ hk
        have hne : (j : ℕ) + 1 ≠ (k : ℕ) := fun h => hk (Fin.ext h.symm)
        rw [hP'1_entry j k]
        simp only [hne, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
      · intro hm; exact absurd (Finset.mem_univ kj) hm
  have hP'_normSq : normSq3 P' = ((c * (c - 1) : ℕ) : ℝ) := by
    have hs1 : (∑ j : Fin (c - 1), ∑ k : Fin c, ‖P' 0 j k‖ ^ 2) +
        (∑ j : Fin (c - 1), ∑ k : Fin c, ‖P' 1 j k‖ ^ 2) = (c : ℝ) * (c - 1 : ℝ) := by
      simp_rw [fun j => (hnorm_sum j).1, fun j => (hnorm_sum j).2, ← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin (c - 1),
          ((c - 1 - j.1 : ℕ) : ℝ) + ((j.1 + 1 : ℕ) : ℝ) = (c : ℝ) := fun j => by
        have h : (c - 1 - j.1) + (j.1 + 1) = c := by omega
        exact_mod_cast h
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [Nat.cast_sub hc1, Nat.cast_one]; ring
    rw [normSq3_eq, Fin.sum_univ_two, hs1, Nat.cast_mul, Nat.cast_sub hc1, Nat.cast_one]
  have hc2_pos : 0 < c * (c - 1) := Nat.mul_pos (by omega) (by omega)
  have hP'_ne : P' ≠ 0 := by
    intro h0
    have hn : normSq3 P' = 0 := by rw [h0, normSq3_eq_zero_iff.mpr rfl]
    rw [hP'_normSq] at hn
    have hpos : (0 : ℝ) < ((c * (c - 1) : ℕ) : ℝ) := by exact_mod_cast hc2_pos
    linarith
  have hsum_id : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, (j + 1) = (n + 1) * n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hP'_unif : HasUniformMarginals3 P' := by
    have hinv_ne : ((c * (c - 1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hc2_pos.ne'
    refine ⟨?_, ?_, ?_⟩
    · ext i i'
      simp only [momentMarginal1_eq, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, flattening1_apply, Fintype.sum_prod_type, Complex.real_smul,
        hP'_normSq, Matrix.one_apply, smul_eq_mul]
      have hdiag_sum : ∀ t : Fin 2, (∑ j : Fin (c - 1), ∑ k : Fin c, star (P' t j k) * P' t j k) =
          (((c * (c - 1) : ℕ) : ℂ) / 2) := by
        intro t
        have hre : ∀ j k, star (P' t j k) * P' t j k = ((‖P' t j k‖ ^ 2 : ℝ) : ℂ) := by
          intro j k; simp [Complex.conj_mul']
        simp_rw [hre, ← Complex.ofReal_sum]
        refine Fin.cases ?_ (fun t' => Fin.cases ?_ (fun t'' => Fin.elim0 t'') t') t
        · have h0 : (∑ j : Fin (c - 1), ∑ k : Fin c, ‖P' 0 j k‖ ^ 2) =
              ∑ j : Fin (c - 1), ((c - 1 - j.1 : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun j _ => (hnorm_sum j).1
          have hsum_nat : 2 * ∑ j ∈ Finset.range (c - 1), (c - 1 - j) = c * (c - 1) := by
            have hrev : ∑ j ∈ Finset.range (c - 1), (c - 1 - j) =
                ∑ j ∈ Finset.range (c - 1), (j + 1) := by
              rw [← Finset.sum_range_reflect (fun j => j + 1) (c - 1)]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj' := Finset.mem_range.mp hj
              omega
            rw [hrev]
            simpa [show (c - 1) + 1 = c by omega] using hsum_id (c - 1)
          have hcast : ∑ j : Fin (c - 1), ((c - 1 - j.1 : ℕ) : ℝ) =
              ((c * (c - 1) : ℕ) : ℝ) / 2 := by
            rw [Fin.sum_univ_eq_sum_range (fun j => ((c - 1 - j : ℕ) : ℝ)), ← Nat.cast_sum]
            have hr : (2 : ℝ) * ↑(∑ j ∈ Finset.range (c - 1), (c - 1 - j)) =
                ((c * (c - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
            linarith
          rw [h0, hcast]; simp
        · change ((∑ j : Fin (c - 1), ∑ k : Fin c, ‖P' 1 j k‖ ^ 2 : ℝ) : ℂ) =
            ((c * (c - 1) : ℕ) : ℂ) / 2
          have h1 : (∑ j : Fin (c - 1), ∑ k : Fin c, ‖P' 1 j k‖ ^ 2) =
              ∑ j : Fin (c - 1), ((j.1 + 1 : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun j _ => (hnorm_sum j).2
          have hsum_nat : 2 * ∑ j ∈ Finset.range (c - 1), (j + 1) = c * (c - 1) := by
            simpa [show (c - 1) + 1 = c by omega] using hsum_id (c - 1)
          have hcast : ∑ j : Fin (c - 1), ((j.1 + 1 : ℕ) : ℝ) =
              ((c * (c - 1) : ℕ) : ℝ) / 2 := by
            rw [Fin.sum_univ_eq_sum_range (fun j => ((j + 1 : ℕ) : ℝ)), ← Nat.cast_sum]
            have hr : (2 : ℝ) * ↑(∑ j ∈ Finset.range (c - 1), (j + 1)) =
                ((c * (c - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
            linarith
          rw [h1, hcast]; simp
      by_cases hii' : i = i'
      · subst hii'
        simp only [↓reduceIte, hdiag_sum i, Complex.ofReal_inv, Complex.ofReal_natCast]
        field_simp [hinv_ne]; norm_num
      · simp only [hii', ↓reduceIte, mul_zero]
        suffices h0 : (∑ j : Fin (c - 1), ∑ k : Fin c, star (P' i j k) * P' i' j k) = 0 by
          rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
          rcases (by fin_cases i' <;> simp : i' = 0 ∨ i' = 1) with rfl | rfl
        · exact absurd rfl hii'
        · by_cases hjk : (j : ℕ) = (k : ℕ)
          · have hne : ¬ (j : ℕ) + 1 = (k : ℕ) := by omega
            rw [hP'1_entry j k]; simp [hne]
          · rw [hP'0_entry j k]; simp [hjk]
        · by_cases hjk : (j : ℕ) = (k : ℕ)
          · have hne : ¬ (j : ℕ) + 1 = (k : ℕ) := by omega
            rw [hP'1_entry j k]; simp [hne]
          · rw [hP'0_entry j k]; simp [hjk]
        · exact absurd rfl hii'
    · ext j j'
      simp only [momentMarginal2_eq, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, flattening2_apply, Fintype.sum_prod_type, Complex.real_smul,
        hP'_normSq, Matrix.one_apply, smul_eq_mul]
      by_cases hjj' : j = j'
      · subst hjj'
        simp only [↓reduceIte]
        have hsum : (∑ i : Fin 2, ∑ k : Fin c, star (P' i j k) * P' i j k) = (c : ℂ) := by
          have hre : ∀ i k, star (P' i j k) * P' i j k = ((‖P' i j k‖ ^ 2 : ℝ) : ℂ) := by
            intro i k; simp [Complex.conj_mul']
          simp_rw [hre, Fin.sum_univ_two, ← Complex.ofReal_sum, ← Complex.ofReal_add,
            (hnorm_sum j).1, (hnorm_sum j).2]
          have hadd : ((c - 1 - j.1 : ℕ) : ℝ) + ((j.1 + 1 : ℕ) : ℝ) = (c : ℝ) := by
            exact_mod_cast (by omega : (c - 1 - j.1) + (j.1 + 1) = c)
          rw [hadd]; rfl
        rw [hsum, Complex.ofReal_inv, Complex.ofReal_natCast, Nat.cast_mul, Nat.cast_sub hc1,
          Nat.cast_one]
        have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hc1' : ((c : ℂ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : c ≠ 1))
        field_simp [hc0, hc1']
      · simp only [hjj', ↓reduceIte, mul_zero]
        suffices h0 : (∑ i : Fin 2, ∑ k : Fin c, star (P' i j k) * P' i j' k) = 0 by
          rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
        refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun i'' => Fin.elim0 i'') i') i
        · by_cases hjk : (j : ℕ) = (k : ℕ)
          · have hne : (j' : ℕ) ≠ (k : ℕ) := fun h => hjj' (Fin.ext (by omega))
            rw [hP'0_entry j' k]; simp [hne]
          · rw [hP'0_entry j k]; simp [hjk]
        · change star (P' 1 j k) * P' 1 j' k = 0
          by_cases hjk : (j : ℕ) + 1 = (k : ℕ)
          · have hne : (j' : ℕ) + 1 ≠ (k : ℕ) := fun h => hjj' (Fin.ext (by omega))
            rw [hP'1_entry j' k]; simp [hne]
          · rw [hP'1_entry j k]; simp [hjk]
    · ext k k'
      simp only [momentMarginal3_eq, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, flattening3_apply, Fintype.sum_prod_type, Complex.real_smul,
        hP'_normSq, Matrix.one_apply, smul_eq_mul]
      by_cases hkk' : k = k'
      · subst hkk'
        simp only [↓reduceIte]
        have hsum : (∑ i : Fin 2, ∑ j : Fin (c - 1), star (P' i j k) * P' i j k) =
            ((c - 1 : ℕ) : ℂ) := by
          have hre : ∀ i j, star (P' i j k) * P' i j k = ((‖P' i j k‖ ^ 2 : ℝ) : ℂ) := by
            intro i j; simp [Complex.conj_mul']
          simp_rw [hre, Fin.sum_univ_two, ← Complex.ofReal_sum, ← Complex.ofReal_add]
          have hs0 : (∑ j : Fin (c - 1), ‖P' 0 j k‖ ^ 2) =
              if hkc : k.1 < c - 1 then ((c - 1 - k.1 : ℕ) : ℝ) else 0 := by
            by_cases hkc : k.1 < c - 1
            · simp only [hkc, ↓reduceDIte]
              rw [Finset.sum_eq_single ⟨k.1, hkc⟩]
              · rw [hP'0_entry ⟨k.1, hkc⟩ k]
                simp only [↓reduceIte, Complex.norm_real,
                  Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
              · intro j _ hj
                have hne : (j : ℕ) ≠ (k : ℕ) := fun h => hj (Fin.ext h)
                rw [hP'0_entry j k]; simp [hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · simp only [hkc, ↓reduceDIte]
              refine Finset.sum_eq_zero fun j _ => ?_
              have hne : (j : ℕ) ≠ (k : ℕ) := fun h => hkc (h ▸ j.isLt)
              rw [hP'0_entry j k]; simp [hne]
          have hs1 : (∑ j : Fin (c - 1), ‖P' 1 j k‖ ^ 2) =
              if hk0 : 0 < k.1 then ((k.1 : ℕ) : ℝ) else 0 := by
            by_cases hk0 : 0 < k.1
            · simp only [hk0, ↓reduceDIte]
              rw [Finset.sum_eq_single ⟨k.1 - 1, by omega⟩]
              · have hkk : ((⟨k.1 - 1, by omega⟩ : Fin (c - 1)) : ℕ) + 1 = (k : ℕ) := by
                  simp [Nat.sub_add_cancel hk0]
                rw [hP'1_entry ⟨k.1 - 1, by omega⟩ k]
                simp only [hkk, ↓reduceIte, Complex.norm_real,
                  Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
              · intro j _ hj
                have hne : (j : ℕ) + 1 ≠ (k : ℕ) := fun h => hj (Fin.ext (by simp; omega))
                rw [hP'1_entry j k]; simp [hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · simp only [hk0, ↓reduceDIte]
              refine Finset.sum_eq_zero fun j _ => ?_
              have hne : (j : ℕ) + 1 ≠ (k : ℕ) := by omega
              rw [hP'1_entry j k]; simp [hne]
          rw [hs0, hs1]
          have hreal : (if hkc : k.1 < c - 1 then ((c - 1 - k.1 : ℕ) : ℝ) else 0) +
              (if hk0 : 0 < k.1 then ((k.1 : ℕ) : ℝ) else 0) = ((c - 1 : ℕ) : ℝ) := by
            by_cases hk0 : 0 < k.1 <;> by_cases hkc : k.1 < c - 1
            · simp only [hk0, hkc, ↓reduceDIte]
              exact_mod_cast (by omega : (c - 1 - k.1) + k.1 = c - 1)
            · simp only [hk0, hkc, ↓reduceDIte, zero_add]
              exact_mod_cast (by omega : k.1 = c - 1)
            · simp only [hk0, hkc, ↓reduceDIte, add_zero]
              exact_mod_cast (by omega : c - 1 - k.1 = c - 1)
            · exfalso; omega
          rw [hreal]; rfl
        rw [hsum, Complex.ofReal_inv, Complex.ofReal_natCast, Nat.cast_mul, Nat.cast_sub hc1,
          Nat.cast_one]
        have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hc1' : ((c : ℂ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : c ≠ 1))
        field_simp [hc0, hc1']
      · simp only [hkk', ↓reduceIte, mul_zero]
        suffices h0 : (∑ i : Fin 2, ∑ j : Fin (c - 1), star (P' i j k) * P' i j k') = 0 by
          rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun i'' => Fin.elim0 i'') i') i
        · by_cases hjk : (j : ℕ) = (k : ℕ)
          · have hne : (j : ℕ) ≠ (k' : ℕ) := fun h => hkk' (Fin.ext (by omega))
            rw [hP'0_entry j k']; simp [hne]
          · rw [hP'0_entry j k]; simp [hjk]
        · change star (P' 1 j k) * P' 1 j k' = 0
          by_cases hjk : (j : ℕ) + 1 = (k : ℕ)
          · have hne : (j : ℕ) + 1 ≠ (k' : ℕ) := fun h => hkk' (Fin.ext (by omega))
            rw [hP'1_entry j k']; simp [hne]
          · rw [hP'1_entry j k]; simp [hjk]
  have hP'_ss : IsSLSemistable3 P' := isSLSemistable3_of_uniform_marginals hP'_ne hP'_unif
  have hPc_ss : IsSLSemistable3 (pencilTensor c) :=
    (isSLSemistable3_glAction3_iff (1, B_gl, C_gl) (pencilTensor c)).mp hP'_ss
  constructor
  · rintro ⟨g, rfl⟩
    exact (isSLSemistable3_glAction3_iff g (pencilTensor c)).mpr hPc_ss
  · intro hS
    by_contra hnot
    have hcl : S ∈ closure (glOrbit3 (pencilTensor c)) :=
      (dense_glOrbit3_pencilTensor c).closure_eq.symm ▸ Set.mem_univ S
    exact hS (lemma_orbit_border (lemma_P_c_closed_SL_orbit c) S ⟨hcl, hnot⟩)

end Papers.arxiv_2503_22633
