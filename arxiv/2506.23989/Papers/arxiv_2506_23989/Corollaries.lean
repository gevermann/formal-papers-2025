module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Balla, Lianna Hambardzumyan, István
   Tomon, "Factorization norms and an inverse theorem for MaxCut", arXiv:2506.23989,
   https://arxiv.org/abs/2506.23989, DOI: https://doi.org/10.1007/s00208-026-03355-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2506_23989.MonoRectangle

/-!
# Trace-Norm, Integer-Matrix, and Equiangular-Lines Corollaries (Corollaries 1.2–1.3, Theorem 2.4)

This module proves the direct corollaries and geometric applications of **Theorem 1.1**
(`thm_mono_rectangle`) and **Theorem 5.2** (`thm_all_zero_rect`) from Balla, Hambardzumyan, and
Tomon (`arXiv:2506.23989`):

* `cor_trace` (**Corollary 1.2**, `cor:trace`): every `m × n` Boolean matrix with normalized trace
  norm `traceNorm M / √(m n) ≤ γ` contains an all-zeros or all-ones submatrix of size at least
  `2^{-(C γ^3 + 1)} m × 2^{-(C γ^3 + 1)} n` (and `2^{-C' γ^3} m × 2^{-C' γ^3} n` when `γ ≥ 1`).
* `cor_integer` and `cor_integer_all` (**Corollary 1.3**, `cor:integer`): every `m × n` integer
  matrix with `gamma2 M ≤ γ` contains a constant submatrix of size at least
  `2^{-γ^{C γ}} m × 2^{-γ^{C γ}} n`.
* `thm_equiangular_lines` (**Theorem 2.4**, Section 2.3.2): every pair of finite unit-vector
  families in a real inner product space with `|⟪v_A, v_B⟫| = cos α` (`0 ≤ α < π / 2 - δ`) contains
  linear-sized subfamilies with all inner products `+cos α` or all `-cos α`.
-/

public section

open scoped BigOperators
open PaperLib PaperLib.Matrix

namespace Papers.arxiv_2506_23989

variable {m n : Type*}

private theorem gamma2_onesMatrix_le [Fintype m] [Fintype n] :
    gamma2 (onesMatrix m n) ≤ 1 := by
  have heq : onesMatrix m n = Matrix.of fun _ _ ↦ (1 : ℝ) := by ext; simp
  exact heq ▸ gamma2_ones_le_one

/-- Explicit universal constant `C_tr > 0` in Corollary 1.2 (`cor:trace`). -/
noncomputable def traceRectConst : ℝ :=
  8 * monoRectConst + 1

/-- Positivity of `traceRectConst`. -/
theorem traceRectConst_pos : 0 < traceRectConst := by
  unfold traceRectConst; linarith [monoRectConst_pos]

/-- **Corollary 1.2 (`cor:trace`)**: there exists an absolute constant `C > 0` (`traceRectConst`)
such that every `m × n` Boolean matrix `M` with `traceNorm M / √(m n) ≤ γ` contains an all-zeros or
all-ones submatrix `M[A × B]` with `|A| ≥ (1 / 2) * 2^{-C γ^3} |m|` and
`|B| ≥ (1 / 2) * 2^{-C γ^3} |n|`. -/
theorem cor_trace [Fintype m] [Fintype n] {M : Matrix m n ℝ} (hM : IsBooleanMatrix M)
    {γ : ℝ} (hγ0 : 0 ≤ γ)
    (htr : traceNorm M / √((Fintype.card m : ℝ) * Fintype.card n) ≤ γ) :
    ∃ (A : Finset m) (B : Finset n),
      (2 : ℝ) ^ (-(traceRectConst * γ ^ 3 + 1)) * (Fintype.card m : ℝ) ≤ (A.card : ℝ) ∧
      (2 : ℝ) ^ (-(traceRectConst * γ ^ 3 + 1)) * (Fintype.card n : ℝ) ≤ (B.card : ℝ) ∧
      (IsConstantRect M A B 0 ∨ IsConstantRect M A B 1) := by
  classical
  have htr' : traceNorm M ≤ γ * √((Fintype.card m : ℝ) * Fintype.card n) := by
    by_cases hmn : (Fintype.card m : ℝ) * Fintype.card n = 0
    · rcases mul_eq_zero.mp hmn with hm | hn
      · have he : IsEmpty m := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp hm)
        have hM0 : M = 0 := by ext i; exact he.elim i
        simp [hM0, traceNorm_zero]
      · have he : IsEmpty n := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp hn)
        have hM0 : M = 0 := by ext _ j; exact he.elim j
        simp [hM0, traceNorm_zero]
    have hpos : 0 < √((Fintype.card m : ℝ) * Fintype.card n) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hmn))
    exact (div_le_iff₀ hpos).mp htr
  obtain ⟨A₁, B₁, hA₁, hB₁, hγ₁⟩ :=
    lemma_trace_to_gamma M hγ0 (ε := 1 / 2) (by norm_num) le_rfl htr'
  rw [show γ / (1 / 2 : ℝ) = 2 * γ by ring] at hγ₁
  rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num] at hA₁ hB₁
  obtain ⟨A₂, B₂, hA₂, hB₂, hmono⟩ :=
    thm_mono_rectangle (hM.submatrix (fun i : A₁ ↦ i.1) (fun j : B₁ ↦ j.1)) hγ₁
  let A : Finset m := A₂.image Subtype.val
  let B : Finset n := B₂.image Subtype.val
  have hpow : (2 : ℝ) ^ (-(traceRectConst * γ ^ 3 + 1)) ≤
      (2 : ℝ) ^ (-(monoRectConst * (2 * γ) ^ 3)) * (2 : ℝ) ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h8 : monoRectConst * (2 * γ) ^ 3 ≤ traceRectConst * γ ^ 3 := by
      have : monoRectConst * (2 * γ) ^ 3 = 8 * monoRectConst * γ ^ 3 := by ring
      unfold traceRectConst
      linarith [pow_nonneg hγ0 3]
    linarith
  refine ⟨A, B, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]
    simp only [Fintype.card_coe] at hA₂
    calc (2 : ℝ) ^ (-(traceRectConst * γ ^ 3 + 1)) * (Fintype.card m : ℝ)
        ≤ (2 : ℝ) ^ (-(monoRectConst * (2 * γ) ^ 3)) *
            ((2 : ℝ) ^ (-(1 : ℝ)) * (Fintype.card m : ℝ)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
      _ ≤ (2 : ℝ) ^ (-(monoRectConst * (2 * γ) ^ 3)) * (A₁.card : ℝ) :=
          mul_le_mul_of_nonneg_left hA₁ (by positivity)
      _ ≤ (A₂.card : ℝ) := hA₂
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]
    simp only [Fintype.card_coe] at hB₂
    calc (2 : ℝ) ^ (-(traceRectConst * γ ^ 3 + 1)) * (Fintype.card n : ℝ)
        ≤ (2 : ℝ) ^ (-(monoRectConst * (2 * γ) ^ 3)) *
            ((2 : ℝ) ^ (-(1 : ℝ)) * (Fintype.card n : ℝ)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
      _ ≤ (2 : ℝ) ^ (-(monoRectConst * (2 * γ) ^ 3)) * (B₁.card : ℝ) :=
          mul_le_mul_of_nonneg_left hB₁ (by positivity)
      _ ≤ (B₂.card : ℝ) := hB₂
  · refine hmono.imp (fun h0 i hi j hj ↦ ?_) (fun h1 i hi j hj ↦ ?_)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
      exact h0 x hx y hy
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
      exact h1 x hx y hy

/-- **Corollary 1.2 (`cor:trace`, `γ ≥ 1`)**: when `1 ≤ γ`, the `+ 1` offset is absorbed into
`2 * traceRectConst * γ ^ 3`, giving literal `2^{-C γ^3}` fractional side lengths. -/
theorem cor_trace_of_one_le [Fintype m] [Fintype n] {M : Matrix m n ℝ} (hM : IsBooleanMatrix M)
    {γ : ℝ} (hγ1 : 1 ≤ γ)
    (htr : traceNorm M / √((Fintype.card m : ℝ) * Fintype.card n) ≤ γ) :
    ∃ (A : Finset m) (B : Finset n),
      (2 : ℝ) ^ (-((traceRectConst + 1) * γ ^ 3)) * (Fintype.card m : ℝ) ≤ (A.card : ℝ) ∧
      (2 : ℝ) ^ (-((traceRectConst + 1) * γ ^ 3)) * (Fintype.card n : ℝ) ≤ (B.card : ℝ) ∧
      (IsConstantRect M A B 0 ∨ IsConstantRect M A B 1) := by
  obtain ⟨A, B, hA, hB, hmono⟩ := cor_trace hM (by linarith) htr
  have h1 : (1 : ℝ) ≤ γ ^ 3 := one_le_pow₀ hγ1
  have hpow : (2 : ℝ) ^ (-((traceRectConst + 1) * γ ^ 3)) ≤
      (2 : ℝ) ^ (-(traceRectConst * γ ^ 3 + 1)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  exact ⟨A, B,
    (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans hA,
    (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans hB, hmono⟩

/-- Finite Hadamard product over a list of matrices, satisfying `gamma2 ≤ ∏ gamma2`. -/
private def listHadamard (m n : Type*) : List (Matrix m n ℝ) → Matrix m n ℝ
  | [] => onesMatrix m n
  | A :: L => hadamard A (listHadamard m n L)

private theorem listHadamard_apply (L : List (Matrix m n ℝ)) (i : m) (j : n) :
    listHadamard m n L i j = (L.map fun A ↦ A i j).prod := by
  induction L with
  | nil => simp [listHadamard]
  | cons A L ih => simp [listHadamard, ih]

private theorem gamma2_listHadamard_le [Fintype m] [Fintype n] :
    ∀ (L : List (Matrix m n ℝ)) {B : ℝ}, 1 ≤ B → (∀ A ∈ L, gamma2 A ≤ B) →
      gamma2 (listHadamard m n L) ≤ B ^ L.length
  | [], _, _, _ => by simpa [listHadamard] using (gamma2_onesMatrix_le (m := m) (n := n))
  | A :: L, B, hB1, hall => by
    have hA : gamma2 A ≤ B := hall A List.mem_cons_self
    have hL : gamma2 (listHadamard m n L) ≤ B ^ L.length :=
      gamma2_listHadamard_le L hB1 fun X hX ↦ hall X (List.mem_cons_of_mem A hX)
    calc gamma2 (hadamard A (listHadamard m n L))
        ≤ gamma2 A * gamma2 (listHadamard m n L) := gamma2_hadamard_le _ _
      _ ≤ B * B ^ L.length :=
          mul_le_mul hA hL (gamma2_nonneg _) (le_trans zero_le_one hB1)
      _ = B ^ (A :: L).length := by simp [pow_succ']

/-- Explicit universal constant `C_int > 0` in Corollary 1.3 (`cor:integer`). -/
noncomputable def integerRectConst : ℝ :=
  16 + 32 * sparsifyingConst + 8 * allZeroConst

/-- Positivity of `integerRectConst`. -/
theorem integerRectConst_pos : 0 < integerRectConst := by
  unfold integerRectConst
  linarith [sparsifyingConst_pos, allZeroConst_pos]

/-- **Corollary 1.3 (`cor:integer`)**: there exists an absolute constant `C > 0`
(`integerRectConst`) such that every `m × n` integer matrix `M` with `gamma2 M ≤ γ` (`γ ≥ 2`)
contains a constant submatrix `M[A × B] = t J` with `|A| ≥ 2^{-γ^{C γ}} |m|` and
`|B| ≥ 2^{-γ^{C γ}} |n|`. -/
theorem cor_integer [Fintype m] [Fintype n] (M : Matrix m n ℤ) {γ : ℝ} (hγ2 : 2 ≤ γ)
    (hγ : gamma2 (M.map (Int.cast : ℤ → ℝ)) ≤ γ) :
    ∃ (A : Finset m) (B : Finset n) (t : ℤ),
      (2 : ℝ) ^ (-(γ ^ (integerRectConst * γ))) * (Fintype.card m : ℝ) ≤ (A.card : ℝ) ∧
      (2 : ℝ) ^ (-(γ ^ (integerRectConst * γ))) * (Fintype.card n : ℝ) ≤ (B.card : ℝ) ∧
      ∀ i ∈ A, ∀ j ∈ B, M i j = t := by
  classical
  let MR : Matrix m n ℝ := M.map (Int.cast : ℤ → ℝ)
  have hγ0 : 0 < γ := by linarith
  by_cases hmn : Fintype.card m = 0 ∨ Fintype.card n = 0
  · have hpow_le : (2 : ℝ) ^ (-(γ ^ (integerRectConst * γ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (neg_nonpos.mpr (Real.rpow_nonneg hγ0.le _))
    exact ⟨Finset.univ, Finset.univ, 0,
      by simpa using mul_le_of_le_one_left (Nat.cast_nonneg _) hpow_le,
      by simpa using mul_le_of_le_one_left (Nat.cast_nonneg _) hpow_le,
      fun i _ j _ ↦ by
        rcases hmn with hm | hn
        · exact (Fintype.card_eq_zero_iff.mp hm).elim i
        · exact (Fintype.card_eq_zero_iff.mp hn).elim j⟩
  push Not at hmn
  have : Nonempty m := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hmn.1)
  have : Nonempty n := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hmn.2)
  let g : ℤ := Int.floor γ
  have hg_nn : 0 ≤ g := Int.floor_nonneg.mpr hγ0.le
  have hg_le : (g : ℝ) ≤ γ := Int.floor_le γ
  let S : Finset ℤ := Finset.Icc (-g) g
  have hmem_S : ∀ i j, M i j ∈ S := fun i j ↦ by
    have habs : |(M i j : ℝ)| ≤ γ := (abs_apply_le_gamma2 MR i j).trans hγ
    rw [abs_le] at habs
    refine Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr habs.2⟩
    have : -(M i j) ≤ g := Int.le_floor.mpr (by push_cast; linarith)
    omega
  have hScard_eq : S.card = 2 * g.toNat + 1 := by rw [Int.card_Icc]; omega
  have hScard_le : (S.card : ℝ) ≤ 2 * γ + 1 := by
    have hgn : (g.toNat : ℝ) = (g : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hg_nn
    rw [hScard_eq]; push_cast; linarith
  -- Pigeonhole principle: pick `t ∈ S` attained at least `|m| * |n| / (2 γ + 1)` times.
  let cnt : ℤ → ℕ := fun z ↦
    ((Finset.univ ×ˢ Finset.univ : Finset (m × n)).filter fun p ↦ M p.1 p.2 = z).card
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, hg_nn⟩⟩
  obtain ⟨t, htS, htmax⟩ := S.exists_max_image cnt hS_ne
  have hcnt_sum : ∑ z ∈ S, cnt z = Fintype.card m * Fintype.card n := by
    rw [← Fintype.card_prod, ← Finset.card_univ,
      ← Finset.card_biUnion fun z₁ _ z₂ _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)]
    congr 1; ext p
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, and_true]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨M p.1 p.2, hmem_S p.1 p.2, rfl⟩⟩
  have ht_ge : ((Fintype.card m : ℝ) * Fintype.card n) / (2 * γ + 1) ≤ (cnt t : ℝ) := by
    rw [div_le_iff₀ (by linarith), mul_comm (cnt t : ℝ)]
    have h1 : Fintype.card m * Fintype.card n ≤ S.card * cnt t := by
      rw [← hcnt_sum]; simpa using Finset.sum_le_card_nsmul S cnt (cnt t) htmax
    have h1' : (Fintype.card m : ℝ) * Fintype.card n ≤ (S.card : ℝ) * cnt t := by
      exact_mod_cast h1
    exact h1'.trans (mul_le_mul_of_nonneg_right hScard_le (Nat.cast_nonneg _))
  -- Build Lagrange indicator `N = J - ∏°_{z ∈ S.erase t} ((t - z)⁻¹ • (MR - z • J))`.
  let Lz : List ℤ := (S.erase t).toList
  let factor : ℤ → Matrix m n ℝ := fun z ↦ ((t - z : ℝ)⁻¹) • (MR - (z : ℝ) • onesMatrix m n)
  let P : Matrix m n ℝ := listHadamard m n (Lz.map factor)
  let N : Matrix m n ℝ := onesMatrix m n - P
  have hP_val : ∀ i j, P i j = if M i j = t then 1 else 0 := fun i j ↦ by
    have hprod : P i j = (Lz.map fun z ↦ factor z i j).prod := by
      have h := listHadamard_apply (Lz.map factor) i j
      rw [List.map_map] at h
      exact h
    rw [hprod]
    split_ifs with hij
    · refine List.prod_eq_one fun x hx ↦ ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      have hne : (t : ℝ) - z ≠ 0 := sub_ne_zero.mpr (by
        exact_mod_cast (Finset.mem_erase.mp (Finset.mem_toList.mp hz)).1.symm)
      simp [factor, MR, hij, inv_mul_cancel₀ hne]
    · refine List.prod_eq_zero (List.mem_map.mpr ⟨M i j, ?_, ?_⟩)
      · exact Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hij, hmem_S i j⟩)
      · simp [factor, MR]
  have hN_val : ∀ i j, N i j = if M i j = t then 0 else 1 := fun i j ↦ by
    simp only [N, Matrix.sub_apply, onesMatrix_apply, hP_val]; split_ifs <;> norm_num
  have hN_bool : IsBooleanMatrix N := fun i j ↦ by rw [hN_val]; split_ifs <;> simp
  -- Bound `gamma2 N ≤ (2 * γ) ^ (2 * g.toNat) + 1 ≤ γ ^ (5 * γ)`.
  have hγP : gamma2 P ≤ (2 * γ) ^ (2 * g.toNat) := by
    have hlen : (Lz.map factor).length = 2 * g.toNat := by
      rw [List.length_map, Finset.length_toList, Finset.card_erase_of_mem htS, hScard_eq]; omega
    rw [← hlen]
    refine gamma2_listHadamard_le _ (by linarith) fun A hA ↦ ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hA
    obtain ⟨hzt, hzS⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hz)
    have h1le : (1 : ℝ) ≤ |(t : ℝ) - z| := by
      have : (1 : ℤ) ≤ |t - z| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hzt))
      exact_mod_cast this
    have hzabs : |(z : ℝ)| ≤ γ := by
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hzS
      rw [abs_le]
      exact ⟨by linarith [show (-g : ℝ) ≤ z by exact_mod_cast hl],
        by linarith [show (z : ℝ) ≤ g by exact_mod_cast hu]⟩
    calc gamma2 (factor z)
        = |(t - z : ℝ)|⁻¹ * gamma2 (MR - (z : ℝ) • onesMatrix m n) := by
          simp [factor, gamma2_smul]
      _ ≤ 1 * (gamma2 MR + |(z : ℝ)| * gamma2 (onesMatrix m n)) := by
          refine mul_le_mul (inv_le_one_of_one_le₀ h1le) ?_ (gamma2_nonneg _) zero_le_one
          exact (gamma2_sub_le _ _).trans (by rw [gamma2_smul])
      _ ≤ γ + γ * 1 := by
          rw [one_mul]
          exact add_le_add hγ (mul_le_mul hzabs gamma2_onesMatrix_le (gamma2_nonneg _) hγ0.le)
      _ = 2 * γ := by ring
  set γ' : ℝ := (2 * γ) ^ (2 * g.toNat) + 1
  have hγN : gamma2 N ≤ γ' := by
    linarith [gamma2_sub_le (onesMatrix m n) P, gamma2_onesMatrix_le (m := m) (n := n)]
  have hγ'_pos : 0 < γ' := by positivity
  have hγ'_le : γ' ≤ γ ^ (5 * γ) := by
    have h2γ_sq : 2 * γ ≤ γ ^ 2 := by nlinarith
    have hgn : (g.toNat : ℝ) ≤ γ := by
      have : (g.toNat : ℝ) = (g : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hg_nn
      linarith
    have h1 : (2 * γ) ^ (2 * g.toNat) ≤ γ ^ (4 * γ) := by
      calc (2 * γ) ^ (2 * g.toNat) ≤ (γ ^ 2) ^ (2 * g.toNat) :=
            pow_le_pow_left₀ (by positivity) h2γ_sq _
        _ = γ ^ ((4 * g.toNat : ℕ) : ℝ) := by
            rw [← pow_mul, ← Real.rpow_natCast]; congr 2; ring
        _ ≤ γ ^ (4 * γ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have h2 : γ ^ (4 * γ) + 1 ≤ 2 * γ ^ (4 * γ) := by
      linarith [Real.one_le_rpow (by linarith : 1 ≤ γ) (by positivity : 0 ≤ 4 * γ)]
    have h2_le_γγ : (2 : ℝ) ≤ γ ^ γ :=
      hγ2.trans ((Real.rpow_one γ).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))
    have h3 : 2 * γ ^ (4 * γ) ≤ γ ^ (5 * γ) := by
      calc 2 * γ ^ (4 * γ) ≤ γ ^ γ * γ ^ (4 * γ) :=
            mul_le_mul_of_nonneg_right h2_le_γγ (by positivity)
        _ = γ ^ (5 * γ) := by rw [← Real.rpow_add hγ0]; congr 1; ring
    linarith
  -- Bound density `matrixDensity N ≤ 1 - 1 / (2 * γ + 1)`.
  let ε : ℝ := 1 / (2 * γ + 1)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 / 2 := by simp only [ε]; rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith
  have hpN : matrixDensity N ≤ 1 - ε := by
    have hone : oneCount N = (Fintype.card m : ℝ) * Fintype.card n - (cnt t : ℝ) := by
      have hcnt_eq : (cnt t : ℝ) = ∑ x : m, ∑ y : n, if M x y = t then (1 : ℝ) else 0 := by
        simp only [cnt]
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_product]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
          split_ifs <;> simp
      have hsum : oneCount N + (cnt t : ℝ) = (Fintype.card m : ℝ) * Fintype.card n := by
        rw [oneCount_eq_sum, hcnt_eq, ← Finset.sum_add_distrib]
        calc ∑ x : m, ((∑ y : n, N x y) + ∑ y : n, if M x y = t then (1 : ℝ) else 0)
            = ∑ _x : m, ∑ _y : n, (1 : ℝ) :=
              Finset.sum_congr rfl fun x _ ↦ by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun y _ ↦ by rw [hN_val]; split_ifs <;> norm_num
          _ = (Fintype.card m : ℝ) * Fintype.card n := by simp
      linarith
    have hpos : 0 < (Fintype.card m : ℝ) * Fintype.card n :=
      mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
    rw [matrixDensity_eq_div, hone, sub_div, div_self hpos.ne']
    have : ε ≤ (cnt t : ℝ) / ((Fintype.card m : ℝ) * Fintype.card n) := by
      rw [le_div_iff₀ hpos]; simp only [ε]
      linarith [show 1 / (2 * γ + 1) * ((Fintype.card m : ℝ) * Fintype.card n) =
        ((Fintype.card m : ℝ) * Fintype.card n) / (2 * γ + 1) by ring]
    linarith
  -- Step 1: Sparsify `N` with `δ = 1 / 4` to drive density `≤ 1 / 4 ≤ 1 / 2`.
  obtain ⟨S₁, T₁, hS₁, hT₁, hrow₁, _⟩ :=
    lemma_sparsifying hN_bool hγ'_pos hε0 hε1 (δ := 1 / 4) (by norm_num) (by norm_num) hγN hpN
  have hS₁pos : (0 : ℝ) < S₁.card :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Nat.cast_pos.mpr Fintype.card_pos)) hS₁
  have hT₁pos : (0 : ℝ) < T₁.card :=
    lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Nat.cast_pos.mpr Fintype.card_pos)) hT₁
  have hp₁ : matrixDensity (N.submatrix (fun i : S₁ ↦ i.1) (fun j : T₁ ↦ j.1)) ≤ 1 / 2 := by
    rw [matrixDensity_eq_div, oneCount_submatrix, Fintype.card_coe, Fintype.card_coe,
      div_le_iff₀ (mul_pos hS₁pos hT₁pos)]
    have h1 : rectSum N S₁ T₁ ≤ (S₁.card : ℝ) * ((1 / 4 : ℝ) * T₁.card) := by
      simpa [rectSum_eq_sum] using Finset.sum_le_card_nsmul S₁ (fun i ↦ ∑ j ∈ T₁, N i j) _ hrow₁
    linarith [mul_pos hS₁pos hT₁pos]
  -- Step 2: Apply `thm_all_zero_rect` to `N[S₁ × T₁]` with `γ'`.
  obtain ⟨A₂, B₂, hA₂, hB₂, hzero⟩ :=
    thm_all_zero_rect (hN_bool.submatrix _ _) ((gamma2_submatrix_le N _ _).trans hγN) hp₁
  let A : Finset m := A₂.image Subtype.val
  let B : Finset n := B₂.image Subtype.val
  have hpow : (2 : ℝ) ^ (-(γ ^ (integerRectConst * γ))) ≤
      (2 : ℝ) ^ (-(allZeroConst * γ' ^ 3)) * (1 / 4 : ℝ) ^ (sparsifyingConst * γ' / ε ^ 2) := by
    have h4 : (1 / 4 : ℝ) ^ (sparsifyingConst * γ' / ε ^ 2) =
        (2 : ℝ) ^ (-(2 * sparsifyingConst * γ' * (2 * γ + 1) ^ 2)) := by
      have hrw : (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℝ)) := by norm_num
      rw [hrw, ← Real.rpow_mul two_pos.le]; congr 1; simp only [ε]; field_simp
    rw [h4, ← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hCsp : 0 < sparsifyingConst := sparsifyingConst_pos
    have hCaz : 0 < allZeroConst := allZeroConst_pos
    have hγ'3 : γ' ^ 3 ≤ γ ^ (15 * γ) := by
      calc γ' ^ 3 ≤ (γ ^ (5 * γ)) ^ (3 : ℕ) := pow_le_pow_left₀ hγ'_pos.le hγ'_le 3
        _ = γ ^ (15 * γ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hγ0.le]; congr 1; push_cast; ring
    have h2γ1 : (2 * γ + 1) ^ 2 ≤ 16 * γ ^ 2 := by nlinarith
    have hγ2_le : γ ^ 2 ≤ γ ^ γ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by exact_mod_cast hγ2)
    have h6 : γ' * γ ^ 2 ≤ γ ^ (15 * γ) := by
      calc γ' * γ ^ 2 ≤ γ ^ (5 * γ) * γ ^ γ :=
            mul_le_mul hγ'_le hγ2_le (sq_nonneg γ) (by positivity)
        _ = γ ^ (6 * γ) := by rw [← Real.rpow_add hγ0]; congr 1; ring
        _ ≤ γ ^ (15 * γ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hterm1 : 2 * sparsifyingConst * γ' * (2 * γ + 1) ^ 2 ≤
        (32 * sparsifyingConst) * γ ^ (15 * γ) := by
      calc 2 * sparsifyingConst * γ' * (2 * γ + 1) ^ 2
          ≤ 2 * sparsifyingConst * γ' * (16 * γ ^ 2) :=
            mul_le_mul_of_nonneg_left h2γ1 (by positivity)
        _ = (32 * sparsifyingConst) * (γ' * γ ^ 2) := by ring
        _ ≤ (32 * sparsifyingConst) * γ ^ (15 * γ) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
    have hterm0 : allZeroConst * γ' ^ 3 ≤ allZeroConst * γ ^ (15 * γ) :=
      mul_le_mul_of_nonneg_left hγ'3 hCaz.le
    have hsum : allZeroConst * γ' ^ 3 + 2 * sparsifyingConst * γ' * (2 * γ + 1) ^ 2 ≤
        (allZeroConst + 32 * sparsifyingConst) * γ ^ (15 * γ) := by
      calc allZeroConst * γ' ^ 3 + 2 * sparsifyingConst * γ' * (2 * γ + 1) ^ 2
          ≤ allZeroConst * γ ^ (15 * γ) + (32 * sparsifyingConst) * γ ^ (15 * γ) :=
            add_le_add hterm0 hterm1
        _ = (allZeroConst + 32 * sparsifyingConst) * γ ^ (15 * γ) := by ring
    set Eexp : ℝ := (1 + 32 * sparsifyingConst + 8 * allZeroConst) * γ
    have hEexp_nn : 0 ≤ Eexp := by positivity
    have hcoef' : allZeroConst + 32 * sparsifyingConst ≤ γ ^ Eexp := by
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
        rw [one_div, Real.log_inv] at h; linarith
      have h2K : 2 * (allZeroConst + 32 * sparsifyingConst) ≤ Eexp := by
        calc 2 * (allZeroConst + 32 * sparsifyingConst)
            ≤ (1 + 32 * sparsifyingConst + 8 * allZeroConst) * 2 := by linarith
          _ ≤ (1 + 32 * sparsifyingConst + 8 * allZeroConst) * γ :=
              mul_le_mul_of_nonneg_left hγ2 (by positivity)
      have hK_le : allZeroConst + 32 * sparsifyingConst ≤ Eexp * Real.log 2 := by
        calc allZeroConst + 32 * sparsifyingConst ≤ Eexp * (1 / 2) := by linarith
          _ ≤ Eexp * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 hEexp_nn
      have hexp := Real.add_one_le_exp (Eexp * Real.log 2)
      calc allZeroConst + 32 * sparsifyingConst ≤ Real.exp (Eexp * Real.log 2) := by linarith
        _ = (2 : ℝ) ^ Eexp := by rw [Real.rpow_def_of_pos two_pos, mul_comm]
        _ ≤ γ ^ Eexp := Real.rpow_le_rpow two_pos.le hγ2 hEexp_nn
    have htot : (allZeroConst + 32 * sparsifyingConst) * γ ^ (15 * γ) ≤
        γ ^ (integerRectConst * γ) := by
      calc (allZeroConst + 32 * sparsifyingConst) * γ ^ (15 * γ)
          ≤ γ ^ Eexp * γ ^ (15 * γ) := mul_le_mul_of_nonneg_right hcoef' (by positivity)
        _ = γ ^ (integerRectConst * γ) := by
            rw [← Real.rpow_add hγ0]; congr 1; simp only [Eexp, integerRectConst]; ring
    linarith [hsum.trans htot]
  refine ⟨A, B, t, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]
    simp only [Fintype.card_coe] at hA₂
    calc (2 : ℝ) ^ (-(γ ^ (integerRectConst * γ))) * (Fintype.card m : ℝ)
        ≤ (2 : ℝ) ^ (-(allZeroConst * γ' ^ 3)) *
            ((1 / 4 : ℝ) ^ (sparsifyingConst * γ' / ε ^ 2) * (Fintype.card m : ℝ)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
      _ ≤ (2 : ℝ) ^ (-(allZeroConst * γ' ^ 3)) * (S₁.card : ℝ) :=
          mul_le_mul_of_nonneg_left hS₁ (by positivity)
      _ ≤ (A₂.card : ℝ) := hA₂
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]
    simp only [Fintype.card_coe] at hB₂
    calc (2 : ℝ) ^ (-(γ ^ (integerRectConst * γ))) * (Fintype.card n : ℝ)
        ≤ (2 : ℝ) ^ (-(allZeroConst * γ' ^ 3)) *
            ((1 / 4 : ℝ) ^ (sparsifyingConst * γ' / ε ^ 2) * (Fintype.card n : ℝ)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
      _ ≤ (2 : ℝ) ^ (-(allZeroConst * γ' ^ 3)) * (T₁.card : ℝ) :=
          mul_le_mul_of_nonneg_left hT₁ (by positivity)
      _ ≤ (B₂.card : ℝ) := hB₂
  · intro i hi j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    have h0 : N x.1 y.1 = 0 := hzero x hx y hy
    rw [hN_val] at h0
    by_contra hne; simp [hne] at h0

/-- **Corollary 1.3 (`cor:integer`, all `γ ≥ 0`)**: uniform version of `cor_integer` valid for all
`γ` via `max γ 2`. -/
theorem cor_integer_all [Fintype m] [Fintype n] (M : Matrix m n ℤ) {γ : ℝ}
    (hγ : gamma2 (M.map (Int.cast : ℤ → ℝ)) ≤ γ) :
    ∃ (A : Finset m) (B : Finset n) (t : ℤ),
      (2 : ℝ) ^ (-((max γ 2) ^ (integerRectConst * max γ 2))) * (Fintype.card m : ℝ) ≤
        (A.card : ℝ) ∧
      (2 : ℝ) ^ (-((max γ 2) ^ (integerRectConst * max γ 2))) * (Fintype.card n : ℝ) ≤
        (B.card : ℝ) ∧
      ∀ i ∈ A, ∀ j ∈ B, M i j = t :=
  cor_integer M (le_max_right γ 2) (hγ.trans (le_max_left γ 2))

/-- **Theorem 2.4 (Bipartite equiangular lines, Section 2.3.2)**: for every `δ > 0`, there exists
`c = c(δ) > 0` such that for every `α ∈ [0, π / 2 - δ)`, every real inner product space `E`, and
every pair of finite families of unit direction vectors `vA : m → E`, `vB : n → E` spanning lines at
pairwise angle `α` (i.e., `|⟪vA i, vB j⟫_ℝ| = cos α` for all `(i, j)`), there exist subsets
`A ⊆ m` and `B ⊆ n` with `|A| ≥ c |m|`, `|B| ≥ c |n|` on which either `⟪vA i, vB j⟫_ℝ = cos α`
everywhere (all angles equal `α`) or `⟪vA i, vB j⟫_ℝ = -cos α` everywhere (all angles equal
`π - α`). -/
theorem thm_equiangular_lines (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        {m n : Type*} [Fintype m] [Fintype n]
        (α : ℝ), 0 ≤ α → α < Real.pi / 2 - δ →
        ∀ (vA : m → E) (vB : n → E),
          (∀ i, ‖vA i‖ = 1) → (∀ j, ‖vB j‖ = 1) →
          (∀ i j, |@inner ℝ E _ (vA i) (vB j)| = Real.cos α) →
          ∃ (A : Finset m) (B : Finset n),
            c * (Fintype.card m : ℝ) ≤ (A.card : ℝ) ∧
            c * (Fintype.card n : ℝ) ≤ (B.card : ℝ) ∧
            ((∀ i ∈ A, ∀ j ∈ B, @inner ℝ E _ (vA i) (vB j) = Real.cos α) ∨
             (∀ i ∈ A, ∀ j ∈ B, @inner ℝ E _ (vA i) (vB j) = -Real.cos α)) := by
  let s : ℝ := Real.sin (min δ (Real.pi / 2))
  have hs_pos : 0 < s := Real.sin_pos_of_pos_of_lt_pi (lt_min hδ Real.pi_div_two_pos)
    ((min_le_right _ _).trans_lt (by linarith [Real.pi_pos]))
  refine ⟨(2 : ℝ) ^ (-(monoRectConst * (1 / s) ^ 3)), Real.rpow_pos_of_pos two_pos _, ?_⟩
  intro E _ _ m n _ _ α hα0 hαlt vA vB hnormA hnormB hangle
  have hδ_le : δ ≤ Real.pi / 2 := by linarith
  have hs_eq : s = Real.sin δ := by simp [s, min_eq_left hδ_le]
  have hcos_gt : s < Real.cos α := by
    rw [hs_eq, ← Real.cos_pi_div_two_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos]) hαlt
  have hcos_pos : 0 < Real.cos α := hs_pos.trans hcos_gt
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range vA ∪ Set.range vB)
  have : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range vA).union (Set.finite_range vB))
  let b := stdOrthonormalBasis ℝ W
  let d := Module.finrank ℝ W
  let U : Matrix m (Fin d) ℝ :=
    Matrix.of fun i k ↦ (b.repr ⟨vA i, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩).ofLp k
  let V : Matrix (Fin d) n ℝ :=
    Matrix.of fun k j ↦ (b.repr ⟨vB j, Submodule.subset_span (Or.inr ⟨j, rfl⟩)⟩).ofLp k
  let N : Matrix m n ℝ := U * V
  have hN_apply : ∀ i j, N i j = @inner ℝ E _ (vA i) (vB j) := fun i j ↦ by
    let x : W := ⟨vA i, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩
    let y : W := ⟨vB j, Submodule.subset_span (Or.inr ⟨j, rfl⟩)⟩
    have hiso : @inner ℝ E _ (vA i) (vB j) = @inner ℝ (EuclideanSpace ℝ (Fin d)) _
        (b.repr x) (b.repr y) := (b.repr.inner_map_map x y).symm
    rw [hiso, PiLp.inner_apply]
    simp only [N, U, V, x, y, Matrix.mul_apply, Matrix.of_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hU_row : rowL2Norm U ≤ 1 := (rowL2Norm_le_iff zero_le_one).mpr fun i ↦ by
    let x : W := ⟨vA i, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩
    have hn : ‖b.repr x‖ = 1 := (b.repr.norm_map x).trans (hnormA i)
    have hsq : ∑ k : Fin d, U i k ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hn
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
        one_pow] at h
      simpa only [U, Matrix.of_apply, Real.norm_eq_abs, sq_abs] using h
    simp [hsq]
  have hV_col : colL2Norm V ≤ 1 := (colL2Norm_le_iff zero_le_one).mpr fun j ↦ by
    let y : W := ⟨vB j, Submodule.subset_span (Or.inr ⟨j, rfl⟩)⟩
    have hn : ‖b.repr y‖ = 1 := (b.repr.norm_map y).trans (hnormB j)
    have hsq : ∑ k : Fin d, V k j ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hn
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
        one_pow] at h
      simpa only [V, Matrix.of_apply, Real.norm_eq_abs, sq_abs] using h
    simp [hsq]
  have hγN : gamma2 N ≤ 1 :=
    (gamma2_le_of_factorization U V rfl).trans
      ((mul_le_mul hU_row hV_col (colL2Norm_nonneg V) zero_le_one).trans (by norm_num))
  -- Rescale `M = (2 cos α)⁻¹ • N + (1 / 2) • J ∈ {0, 1}^{m × n}` with `gamma2 M ≤ 1 / s`.
  let M : Matrix m n ℝ := (2 * Real.cos α)⁻¹ • N + (1 / 2 : ℝ) • onesMatrix m n
  have hM_bool : IsBooleanMatrix M := fun i j ↦ by
    rcases eq_or_eq_neg_of_abs_eq (hangle i j) with h | h
    · right
      simp only [M, Matrix.add_apply, Matrix.smul_apply, hN_apply, h, onesMatrix_apply,
        smul_eq_mul]
      field_simp [hcos_pos.ne']; norm_num
    · left
      simp only [M, Matrix.add_apply, Matrix.smul_apply, hN_apply, h, onesMatrix_apply,
        smul_eq_mul]
      field_simp [hcos_pos.ne']; ring
  have hγM : gamma2 M ≤ 1 / s := by
    have hs1 : s ≤ 1 := hs_eq ▸ Real.sin_le_one δ
    have h1 : (2 * Real.cos α)⁻¹ ≤ 1 / (2 * s) := by
      rw [← one_div]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have h2 : (1 / 2 : ℝ) ≤ 1 / (2 * s) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    calc gamma2 M ≤ gamma2 ((2 * Real.cos α)⁻¹ • N) + gamma2 ((1 / 2 : ℝ) • onesMatrix m n) :=
          gamma2_add_le _ _
      _ = (2 * Real.cos α)⁻¹ * gamma2 N + (1 / 2) * gamma2 (onesMatrix m n) := by
          rw [gamma2_smul, gamma2_smul, abs_of_pos (by positivity), abs_of_pos (by norm_num)]
      _ ≤ 1 / (2 * s) * 1 + 1 / (2 * s) * 1 :=
          add_le_add (mul_le_mul h1 hγN (gamma2_nonneg N) (by positivity))
            (mul_le_mul h2 gamma2_onesMatrix_le (gamma2_nonneg _) (by positivity))
      _ = 1 / s := by field_simp [hs_pos.ne']; ring
  obtain ⟨A, B, hA, hB, hmono⟩ := thm_mono_rectangle hM_bool hγM
  refine ⟨A, B, hA, hB, ?_⟩
  rcases hmono with h0 | h1
  · right; intro i hi j hj
    have hij := h0 i hi j hj
    simp only [M, Matrix.add_apply, Matrix.smul_apply, hN_apply, onesMatrix_apply,
      smul_eq_mul] at hij
    have heq : (2 * Real.cos α)⁻¹ * @inner ℝ E _ (vA i) (vB j) = -(1 / 2 : ℝ) := by linarith
    have hmul := congrArg (fun x ↦ 2 * Real.cos α * x) heq
    simp only [← mul_assoc] at hmul
    rw [mul_inv_cancel₀ (by positivity)] at hmul
    linarith
  · left; intro i hi j hj
    have hij := h1 i hi j hj
    simp only [M, Matrix.add_apply, Matrix.smul_apply, hN_apply, onesMatrix_apply,
      smul_eq_mul] at hij
    have heq : (2 * Real.cos α)⁻¹ * @inner ℝ E _ (vA i) (vB j) = (1 / 2 : ℝ) := by linarith
    have hmul := congrArg (fun x ↦ 2 * Real.cos α * x) heq
    simp only [← mul_assoc] at hmul
    rw [mul_inv_cancel₀ (by positivity)] at hmul
    linarith

end Papers.arxiv_2506_23989
