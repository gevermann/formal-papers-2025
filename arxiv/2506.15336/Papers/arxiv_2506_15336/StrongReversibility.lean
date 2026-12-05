module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Krishnendu Gongopadhyay and Rahul Mondal, "Conjugate Reversibility in Complex Special Linear
Groups", arXiv:2506.15336, https://arxiv.org/abs/2506.15336. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.JordanNormalForm.Block
public import Papers.arxiv_2506_15336.JordanStructure

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Explicit Involutory `c`-Symmetries and Strong `c`-Reversibility in `SL(n, ℂ)`

This module formalizes the second half of Section 3 (`\label{sec:SCR}`, `main.tex` lines 397–594)
of Krishnendu Gongopadhyay and Rahul Mondal, *Conjugate Reversibility in Complex Special Linear
Groups* (`arXiv:2506.15336`, `main.tex`). All declarations are
isolated inside `namespace Papers.arxiv_2506_15336`.

## Main declarations

- **Binomial identities (`\label{BL1}` and `\label{BL2}`)**:
  - `binomial_identity_one`, `binomial_identity_two`
- **Explicit involutory `c`-symmetries for Jordan blocks**:
  - `jordanBlockCSymmetry`, `jordanBlockCSymmetry_def`, `jordanBlockCSymmetry_apply`,
    `jordanBlockCSymmetry_blockTriangular`, `det_jordanBlockCSymmetry`,
    `jordanBlockCSymmetry_mul_star_eq_one`, `jordanBlockCSymmetry_four_example`,
    `jordanBlockCSymmetry_conj_jordanFormBlock`, `exists_sl_involutoryCSymmetry_jordanFormBlock`
- **Paired Jordan block `c`-symmetries (`main.tex` lines 536–578)**:
  - `jordanPairCSymmetry`, `jordanPairCSymmetry_def`, `jordanPairCSymmetry_mul_star_eq_one`,
    `jordanPairCSymmetry_conj_pair`, `exists_sl_involutoryCSymmetry_jordanPair`
- **Equivalence of `c`-reversibility and strong `c`-reversibility**:
  - `isCReversible_iff_isStronglyCReversible`

## Formalization Notes

None in the results of this file (depends on Proposition `\label{JB}` from `JordanStructure.lean`;
see `README.md` and `README.md#formalization-notes` for the errata in Theorem `\label{CM}` and
Corollary `\label{EPL}`).
-/

@[expose] public section

namespace Papers.arxiv_2506_15336

open Complex Matrix.SpecialLinearGroup
open scoped MatrixGroups

private lemma conjInv_eq_self_iff_norm {z : ℂ} (hz : z ≠ 0) : (star z)⁻¹ = z ↔ ‖z‖ = 1 := by
  have hsq : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : z * star z = 1 := by nth_rw 1 [← h]; exact inv_mul_cancel₀ (star_ne_zero.mpr hz)
    rw [hsq] at h1
    have hnorm : (‖z‖ : ℝ) ^ 2 = 1 := Complex.ofReal_injective (by simpa using h1)
    nlinarith [norm_nonneg z]
  · have h1 : z * star z = 1 := by rw [hsq, h, one_pow, Complex.ofReal_one]
    rw [mul_comm] at h1
    exact inv_eq_of_mul_eq_one_right h1

private lemma jordanBlocks_toLin'_reindex_eq {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] (e : m ≃ k) (M : Matrix m m ℂ) :
    Module.End.jordanBlocks (Matrix.toLin' (M.reindex e e)) =
      Module.End.jordanBlocks (Matrix.toLin' M) := by
  have h : Matrix.toLin' (M.reindex e e) =
      (LinearEquiv.funCongrLeft ℂ ℂ e.symm).conj (Matrix.toLin' M) := by
    rw [Matrix.toLin'_reindex]; ext x i; rfl
  rw [h, Module.End.jordanBlocks_conj]

/-! ### Section 3.4: Binomial identities (`\label{BL1}` and `\label{BL2}`) -/

/-- **Lemma `\label{BL1}`**: For integers `n > 1` and `r < n`,
`choose (n - 1) r + ∑ j ∈ Finset.Icc (r + 1) n, (-1) ^ (j - r) * choose n j = 0`. -/
theorem binomial_identity_one {n r : ℕ} (hn : 1 < n) (hr : r < n) :
    (Nat.choose (n - 1) r : ℤ) +
      ∑ j ∈ Finset.Icc (r + 1) n, (-1 : ℤ) ^ (j - r) * (Nat.choose n j : ℤ) = 0 := by
  induction r with
  | zero =>
    have hfull : ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * (Nat.choose n j : ℤ) = 0 :=
      Int.alternating_sum_range_choose_of_ne (by omega)
    rw [Finset.sum_range_succ'] at hfull
    have hIcc : Finset.Icc 1 n = (Finset.range n).map (⟨Nat.succ, Nat.succ_injective⟩ : ℕ ↪ ℕ) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hx1, hxn⟩; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hIcc, Finset.sum_map]
    simp only [Nat.choose_zero_right, Nat.cast_one, Function.Embedding.coeFn_mk,
      Nat.succ_eq_add_one, Nat.sub_zero] at hfull ⊢
    linarith
  | succ r ih =>
    have hsplit :
        ∑ j ∈ Finset.Icc (r + 1) n, (-1 : ℤ) ^ (j - r) * (Nat.choose n j : ℤ) =
          -(Nat.choose n (r + 1) : ℤ) -
            ∑ j ∈ Finset.Icc (r + 2) n, (-1 : ℤ) ^ (j - (r + 1)) * (Nat.choose n j : ℤ) := by
      have hmem : r + 1 ∈ Finset.Icc (r + 1) n := Finset.left_mem_Icc.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem]
      have herase : (Finset.Icc (r + 1) n).erase (r + 1) = Finset.Icc (r + 2) n := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_Icc]
        omega
      rw [herase, Nat.add_sub_cancel_left, pow_one, neg_one_mul, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ge : r + 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hexp : j - r = (j - (r + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hpascal : (Nat.choose n (r + 1) : ℤ) =
        (Nat.choose (n - 1) r : ℤ) + (Nat.choose (n - 1) (r + 1) : ℤ) := by
      have hn_eq : (n - 1) + 1 = n := by omega
      conv_lhs => rw [← hn_eq, Nat.choose_succ_succ]
      push_cast
      ring
    have hih := ih (by omega)
    linarith

/-- **Lemma `\label{BL2}`**: For `k < n`,
`∑ j ∈ Finset.Icc k n, (-1) ^ (j - k) * choose j k * choose n j = 0`. -/
theorem binomial_identity_two {n k : ℕ} (hk : k < n) :
    ∑ j ∈ Finset.Icc k n,
      (-1 : ℤ) ^ (j - k) * (Nat.choose j k : ℤ) * (Nat.choose n j : ℤ) = 0 := by
  let emb : ℕ ↪ ℕ := ⟨fun i ↦ k + i, fun a b h ↦ Nat.add_left_cancel (show k + a = k + b from h)⟩
  have hemb : ∀ i, emb i = k + i := fun _ ↦ rfl
  have hIcc : Finset.Icc k n = (Finset.range (n - k + 1)).map emb := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, hemb]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨x - k, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [hIcc, Finset.sum_map]
  have hterm : ∀ i ∈ Finset.range (n - k + 1),
      (-1 : ℤ) ^ (emb i - k) * (Nat.choose (emb i) k : ℤ) * (Nat.choose n (emb i) : ℤ) =
        (Nat.choose n k : ℤ) * ((-1 : ℤ) ^ i * (Nat.choose (n - k) i : ℤ)) := by
    intro i _
    rw [hemb, Nat.add_sub_cancel_left]
    have hcm := Nat.choose_mul (n := n) (k := k + i) (s := k) (Nat.le_add_right k i)
    have hcm' : (Nat.choose (k + i) k : ℤ) * (Nat.choose n (k + i) : ℤ) =
        (Nat.choose n k : ℤ) * (Nat.choose (n - k) i : ℤ) := by
      have hcast := congrArg (Nat.cast : ℕ → ℤ) hcm
      simp only [Nat.cast_mul, Nat.add_sub_cancel_left] at hcast
      linarith
    calc (-1 : ℤ) ^ i * (Nat.choose (k + i) k : ℤ) * (Nat.choose n (k + i) : ℤ)
        = (-1 : ℤ) ^ i * ((Nat.choose (k + i) k : ℤ) * (Nat.choose n (k + i) : ℤ)) := by ring
      _ = (-1 : ℤ) ^ i * ((Nat.choose n k : ℤ) * (Nat.choose (n - k) i : ℤ)) := by rw [hcm']
      _ = (Nat.choose n k : ℤ) * ((-1 : ℤ) ^ i * (Nat.choose (n - k) i : ℤ)) := by ring
  rw [Finset.sum_congr rfl fun i hi ↦ hterm i hi, ← Finset.mul_sum,
    Int.alternating_sum_range_choose_of_ne (by omega), mul_zero]

/-! ### Section 3.5: Explicit involutory `c`-symmetries and Theorem `\label{2.8}` -/

/-- The explicit upper-triangular matrix `B` (`\label{c-B}`, `main.tex` line 399)
conjugate-reversing the Jordan block `J(λ, n)`. -/
noncomputable def jordanBlockCSymmetry (lam b : ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun (i j : Fin n) ↦
    if (j : ℕ) < i then 0
    else if (i : ℕ) = 0 then if (j : ℕ) = 0 then b else 0
    else (-1 : ℂ) ^ (j : ℕ) * (Nat.choose ((j : ℕ) - 1) ((i : ℕ) - 1) : ℂ) * b /
      lam ^ ((i : ℕ) + j)

/-- Definitional expansion of `jordanBlockCSymmetry`. -/
theorem jordanBlockCSymmetry_def (lam b : ℂ) (n : ℕ) :
    jordanBlockCSymmetry lam b n =
      Matrix.of fun (i j : Fin n) ↦
        if (j : ℕ) < i then 0
        else if (i : ℕ) = 0 then if (j : ℕ) = 0 then b else 0
        else (-1 : ℂ) ^ (j : ℕ) * (Nat.choose ((j : ℕ) - 1) ((i : ℕ) - 1) : ℂ) * b /
          lam ^ ((i : ℕ) + j) :=
  rfl

/-- Entrywise evaluation of `jordanBlockCSymmetry`. -/
@[simp, grind =]
theorem jordanBlockCSymmetry_apply (lam b : ℂ) (n : ℕ) (i j : Fin n) :
    jordanBlockCSymmetry lam b n i j =
      if (j : ℕ) < i then 0
      else if (i : ℕ) = 0 then if (j : ℕ) = 0 then b else 0
      else (-1 : ℂ) ^ (j : ℕ) * (Nat.choose ((j : ℕ) - 1) ((i : ℕ) - 1) : ℂ) * b /
        lam ^ ((i : ℕ) + j) :=
  rfl

/-- `jordanBlockCSymmetry lam b n` is upper triangular. -/
theorem jordanBlockCSymmetry_blockTriangular (lam b : ℂ) (n : ℕ) :
    (jordanBlockCSymmetry lam b n).BlockTriangular id := by
  intro i j hij
  simp [jordanBlockCSymmetry_apply, show (j : ℕ) < i from hij]

private lemma sum_range_id_eq (n : ℕ) :
    (∑ i ∈ Finset.range n, i) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases k with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      have hmul : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private lemma sum_range_two_mul_eq (n : ℕ) :
    (∑ i ∈ Finset.range n, 2 * i) = n * (n - 1) := by
  rw [← Finset.mul_sum, sum_range_id_eq]
  rcases n with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    have heven : Even ((k + 1) * k) := Nat.even_mul_pred_self (k + 1)
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)

private lemma prod_range_pow_eq_pow_sum {α : Type*} [CommMonoid α] (a : α) (f : ℕ → ℕ) (n : ℕ) :
    (∏ i ∈ Finset.range n, a ^ f i) = a ^ ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, pow_add]

/-- Determinant of `jordanBlockCSymmetry lam b n`. -/
theorem det_jordanBlockCSymmetry (lam b : ℂ) (n : ℕ) :
    (jordanBlockCSymmetry lam b n).det =
      (-1 : ℂ) ^ (n * (n - 1) / 2) * b ^ n / lam ^ (n * (n - 1)) := by
  rw [Matrix.det_of_isUpperTriangular (jordanBlockCSymmetry_blockTriangular lam b n)]
  have hsplit : ∀ m : ℕ,
      (∏ i ∈ Finset.range m, (-1 : ℂ) ^ i * b / lam ^ (2 * i)) =
        (∏ i ∈ Finset.range m, (-1 : ℂ) ^ i) * (∏ _i ∈ Finset.range m, b) /
          (∏ i ∈ Finset.range m, lam ^ (2 * i)) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, ih]
      ring
  have hprod : (∏ i : Fin n, jordanBlockCSymmetry lam b n i i) =
      ∏ i ∈ Finset.range n, (-1 : ℂ) ^ i * b / lam ^ (2 * i) := by
    rw [← Fin.prod_univ_eq_prod_range (fun i ↦ (-1 : ℂ) ^ i * b / lam ^ (2 * i)) n]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases hi : (i : ℕ) with _ | k
    · simp [jordanBlockCSymmetry_apply, hi]
    · simp [jordanBlockCSymmetry_apply, hi, two_mul]
  rw [hprod, hsplit n, prod_range_pow_eq_pow_sum, sum_range_id_eq, Finset.prod_const,
    Finset.card_range, prod_range_pow_eq_pow_sum, sum_range_two_mul_eq]

/-- **Lemma `\label{c-B}`**: For `‖λ‖ = 1` and `‖b‖ = 1`, `B := jordanBlockCSymmetry lam b n`
satisfies `B * B.map star = 1`. -/
theorem jordanBlockCSymmetry_mul_star_eq_one {lam b : ℂ} (hlam : ‖lam‖ = 1) (hb : ‖b‖ = 1)
    (n : ℕ) :
    jordanBlockCSymmetry lam b n * (jordanBlockCSymmetry lam b n).map star = 1 := by
  have hlam0 : lam ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hlam; norm_num at hlam
  have hb0 : b ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hb; norm_num at hb
  have hlam_star : star lam = lam⁻¹ := by
    simpa using congrArg Inv.inv ((conjInv_eq_self_iff_norm hlam0).mpr hlam)
  have hb_star : star b = b⁻¹ := by
    simpa using congrArg Inv.inv ((conjInv_eq_self_iff_norm hb0).mpr hb)
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases lt_trichotomy (j : ℕ) (i : ℕ) with hlt | heq | hgt
  · have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : (k : ℕ) < i
    · simp [jordanBlockCSymmetry_apply, hki]
    · have hjk : (j : ℕ) < k := by omega
      simp [Matrix.map_apply, jordanBlockCSymmetry_apply, hjk]
  · have hij : i = j := Fin.ext heq.symm
    subst hij
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · rcases hi0 : (i : ℕ) with _ | m
      · simp only [Matrix.map_apply, jordanBlockCSymmetry_apply, hi0, lt_irrefl, ↓reduceIte,
          hb_star, mul_inv_cancel₀ hb0]
      · simp only [Matrix.map_apply, jordanBlockCSymmetry_apply, hi0, lt_irrefl, ↓reduceIte,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel, Nat.choose_self,
          Nat.cast_one, mul_one, star_div₀, star_mul, star_pow, star_neg, star_one, hlam_star,
          hb_star]
        have hp : lam ^ (m + 1 + (m + 1)) ≠ 0 := pow_ne_zero _ hlam0
        field_simp [hb0, hp]
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow, ← mul_pow,
          mul_one_div_cancel hlam0, one_pow]
    · intro k _ hki
      have hne_val : (k : ℕ) ≠ i := fun h ↦ hki (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt_k | hgt_k
      · simp [jordanBlockCSymmetry_apply, hlt_k]
      · simp [Matrix.map_apply, jordanBlockCSymmetry_apply, hgt_k]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  · have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hgt
    rw [ite_eq_right hne]
    rcases hi0 : (i : ℕ) with _ | m
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases hk0 : (k : ℕ) with _ | r
      · have hj_ne : (j : ℕ) ≠ 0 := by omega
        simp [Matrix.map_apply, jordanBlockCSymmetry_apply, hi0, hk0, hj_ne]
      · simp [jordanBlockCSymmetry_apply, hi0, hk0]
    · have hsum_range :
          (∑ k : Fin n, jordanBlockCSymmetry lam b n i k *
            ((jordanBlockCSymmetry lam b n).map star) k j) =
          ∑ r ∈ Finset.range ((j : ℕ) - m),
            ((-1 : ℂ) ^ (m + 1 + r) * (Nat.choose (m + r) m : ℂ) * b /
              lam ^ (m + 1 + (m + 1 + r))) *
            ((-1 : ℂ) ^ (j : ℕ) * (Nat.choose ((j : ℕ) - 1) (m + r) : ℂ) * star b /
              (star lam) ^ (m + 1 + r + (j : ℕ))) := by
        rw [← Finset.sum_subset (Finset.subset_univ
            (Finset.univ.filter fun k : Fin n ↦ (i : ℕ) ≤ k ∧ (k : ℕ) ≤ j))]
        · refine Finset.sum_bij (fun k _ ↦ (k : ℕ) - (m + 1)) ?_ ?_ ?_ ?_
          · intro k hk
            obtain ⟨-, -, hkj⟩ := Finset.mem_filter.mp hk
            rw [Finset.mem_range]; omega
          · intro k₁ hk₁ k₂ hk₂ h
            obtain ⟨-, hki₁, -⟩ := Finset.mem_filter.mp hk₁
            obtain ⟨-, hki₂, -⟩ := Finset.mem_filter.mp hk₂
            exact Fin.ext (by omega)
          · intro r hr
            have hr_lt : r < (j : ℕ) - m := Finset.mem_range.mp hr
            refine ⟨⟨m + 1 + r, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi0], by simp; omega⟩, by simp⟩
          · intro k hk
            obtain ⟨-, hki, hkj⟩ := Finset.mem_filter.mp hk
            let r := (k : ℕ) - (m + 1)
            have hr_eq : (k : ℕ) - (m + 1) = r := rfl
            have hk_eq : (k : ℕ) = m + 1 + r := by omega
            have hlt1 : ¬ m + 1 + r < m + 1 := by omega
            have hjk_not : ¬ (j : ℕ) < m + 1 + r := by omega
            have hk0_not : m + 1 + r ≠ 0 := by omega
            have hsub1 : (m + 1 + r) - 1 = m + r := by omega
            rw [hr_eq]
            simp only [Matrix.map_apply, jordanBlockCSymmetry_apply, hi0, hk_eq, hlt1, hjk_not,
              Nat.succ_ne_zero, hk0_not, ↓reduceIte, Nat.add_sub_cancel, hsub1, star_div₀,
              star_mul, star_pow, star_neg, star_one, star_natCast]
            ring
        · intro k _ hk_not
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hk_not
          rcases hk_not with hlt_k | hgt_k
          · simp [jordanBlockCSymmetry_apply, hlt_k]
          · simp [Matrix.map_apply, jordanBlockCSymmetry_apply, hgt_k]
      rw [hsum_range]
      have hfactor :
          (∑ r ∈ Finset.range ((j : ℕ) - m),
            ((-1 : ℂ) ^ (m + 1 + r) * (Nat.choose (m + r) m : ℂ) * b /
              lam ^ (m + 1 + (m + 1 + r))) *
            ((-1 : ℂ) ^ (j : ℕ) * (Nat.choose ((j : ℕ) - 1) (m + r) : ℂ) * star b /
              (star lam) ^ (m + 1 + r + (j : ℕ)))) =
          ((-1 : ℂ) ^ (m + 1 + (j : ℕ)) * lam ^ ((j : ℕ) - (m + 1))) *
            (∑ r ∈ Finset.range (((j : ℕ) - 1) - m + 1),
              (-1 : ℂ) ^ r * (Nat.choose (m + r) m : ℂ) *
                (Nat.choose ((j : ℕ) - 1) (m + r) : ℂ)) := by
        have hlen : (j : ℕ) - m = ((j : ℕ) - 1) - m + 1 := by omega
        rw [hlen, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_le : m + r ≤ (j : ℕ) - 1 := by rw [Finset.mem_range] at hr; omega
        rw [div_eq_mul_inv (a := _ * star b), ← inv_pow, hlam_star, inv_inv, hb_star]
        have hp1 : lam ^ (m + 1 + (m + 1 + r)) ≠ 0 := pow_ne_zero _ hlam0
        have hpow_rel : lam ^ (m + 1 + r + (j : ℕ)) =
            lam ^ (m + 1 + (m + 1 + r)) * lam ^ ((j : ℕ) - (m + 1)) := by
          rw [← pow_add]; congr 1; omega
        have hsign : (-1 : ℂ) ^ (m + 1 + r) * (-1 : ℂ) ^ (j : ℕ) =
            (-1 : ℂ) ^ (m + 1 + (j : ℕ)) * (-1 : ℂ) ^ r := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hpow_rel]
        calc ((-1 : ℂ) ^ (m + 1 + r) * ↑((m + r).choose m) * b / lam ^ (m + 1 + (m + 1 + r))) *
              ((-1 : ℂ) ^ (j : ℕ) * ↑(((j : ℕ) - 1).choose (m + r)) * b⁻¹ *
                (lam ^ (m + 1 + (m + 1 + r)) * lam ^ ((j : ℕ) - (m + 1))))
            = ((-1 : ℂ) ^ (m + 1 + r) * (-1 : ℂ) ^ (j : ℕ)) *
                (b * b⁻¹) * (lam ^ (m + 1 + (m + 1 + r)) / lam ^ (m + 1 + (m + 1 + r))) *
                lam ^ ((j : ℕ) - (m + 1)) * ↑((m + r).choose m) *
                ↑(((j : ℕ) - 1).choose (m + r)) := by ring
          _ = (-1 : ℂ) ^ (m + 1 + (j : ℕ)) * lam ^ ((j : ℕ) - (m + 1)) *
                ((-1 : ℂ) ^ r * ↑((m + r).choose m) * ↑(((j : ℕ) - 1).choose (m + r))) := by
              rw [hsign, mul_inv_cancel₀ hb0, div_self hp1]; ring
      rw [hfactor]
      have hbl2 := congrArg (Int.cast : ℤ → ℂ)
        (binomial_identity_two (n := (j : ℕ) - 1) (k := m) (by omega))
      let emb : ℕ ↪ ℕ :=
        ⟨fun r ↦ m + r, fun a b h ↦ Nat.add_left_cancel (show m + a = m + b from h)⟩
      have hemb : ∀ r, emb r = m + r := fun _ ↦ rfl
      have hIcc : Finset.Icc m ((j : ℕ) - 1) =
          (Finset.range (((j : ℕ) - 1) - m + 1)).map emb := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, hemb]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨x - m, by omega, by omega⟩
        · rintro ⟨r, hr, rfl⟩; omega
      rw [hIcc, Finset.sum_map] at hbl2
      push_cast at hbl2
      simp only [hemb, Nat.add_sub_cancel_left] at hbl2
      rw [hbl2, mul_zero]

/-- **Example (`main.tex` lines 452–463)**: Explicit `4 × 4` block form of
`jordanBlockCSymmetry lam b 4`. -/
theorem jordanBlockCSymmetry_four_example (lam b : ℂ) :
    jordanBlockCSymmetry lam b 4 =
      !![b, 0, 0, 0;
         0, -b / lam ^ 2, b / lam ^ 3, -b / lam ^ 4;
         0, 0, b / lam ^ 4, -2 * b / lam ^ 5;
         0, 0, 0, -b / lam ^ 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jordanBlockCSymmetry_apply] <;> ring

private lemma jordanBlockCSymmetry_mul_jordanFormBlock_row_zero {lam b : ℂ} (hlam : lam ≠ 0) {n : ℕ}
    {i j : Fin n} (hgt : (i : ℕ) < j) (hi0 : (i : ℕ) = 0)
    (hinv_entry : ∀ u v : Fin n, (Matrix.jordanFormBlock lam⁻¹ n)⁻¹ u v =
      if (u : ℕ) ≤ v then (-1 : ℂ) ^ ((v : ℕ) - u) * lam ^ ((v : ℕ) - u + 1) else 0) :
    jordanBlockCSymmetry lam b n i ⟨(j : ℕ) - 1, by omega⟩ +
      jordanBlockCSymmetry lam b n i j * lam =
      ∑ k : Fin n, (Matrix.jordanFormBlock lam⁻¹ n)⁻¹ i k * jordanBlockCSymmetry lam b n k j := by
  have hL0 : jordanBlockCSymmetry lam b n i ⟨(j : ℕ) - 1, by omega⟩ +
      jordanBlockCSymmetry lam b n i j * lam = if (j : ℕ) = 1 then b else 0 := by
    by_cases hj1 : (j : ℕ) = 1
    · simp [jordanBlockCSymmetry_apply, hi0, hj1]
    · have hjp_ne0 : (j : ℕ) - 1 ≠ 0 := by omega
      have hj_ne0 : (j : ℕ) ≠ 0 := by omega
      simp [jordanBlockCSymmetry_apply, hi0, hj1, hj_ne0, hjp_ne0]
  rw [hL0]
  by_cases hj1 : (j : ℕ) = 1
  · rw [ite_eq_left hj1]
    let k1 : Fin n := ⟨1, by omega⟩
    rw [Finset.sum_eq_single k1]
    · simp only [hinv_entry, jordanBlockCSymmetry_apply, hi0, hj1, k1, zero_le, lt_irrefl,
        ↓reduceIte, tsub_zero, pow_one, one_ne_zero, Nat.sub_self, Nat.choose_self, Nat.cast_one,
        mul_one]
      field_simp [hlam]
    · intro k _ hkk1
      have hk_ne1 : (k : ℕ) ≠ 1 := fun h ↦ hkk1 (Fin.ext h)
      rcases lt_or_gt_of_ne hk_ne1 with hlt1 | hgt1
      · have hk0 : (k : ℕ) = 0 := by omega
        simp [jordanBlockCSymmetry_apply, hk0, hj1]
      · have hjk : (j : ℕ) < k := by omega
        simp [jordanBlockCSymmetry_apply, hjk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ k1))
  · rw [ite_eq_right hj1]
    have hsum_range :
        (∑ k : Fin n, (Matrix.jordanFormBlock lam⁻¹ n)⁻¹ i k * jordanBlockCSymmetry lam b n k j) =
        ∑ r ∈ Finset.range (j : ℕ),
          ((-1 : ℂ) ^ (r + 1) * lam ^ (r + 1 + 1)) *
            ((-1 : ℂ) ^ (j : ℕ) * (Nat.choose ((j : ℕ) - 1) r : ℂ) * b /
              lam ^ (r + 1 + (j : ℕ))) := by
      rw [← Finset.sum_subset (Finset.subset_univ
          (Finset.univ.filter fun k : Fin n ↦ 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ j))]
      · refine Finset.sum_bij (fun k _ ↦ (k : ℕ) - 1) ?_ ?_ ?_ ?_
        · intro k hk
          obtain ⟨-, -, hkj⟩ := Finset.mem_filter.mp hk
          rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ h
          obtain ⟨-, hk1, -⟩ := Finset.mem_filter.mp hk₁
          obtain ⟨-, hk2, -⟩ := Finset.mem_filter.mp hk₂
          exact Fin.ext (by omega)
        · intro r hr
          have hr_lt : r < (j : ℕ) := Finset.mem_range.mp hr
          refine ⟨⟨r + 1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp; omega⟩, by simp⟩
        · intro k hk
          obtain ⟨-, hk1, hkj⟩ := Finset.mem_filter.mp hk
          let r := (k : ℕ) - 1
          have hk_eq : (k : ℕ) = r + 1 := by omega
          have hjk_not : ¬ (j : ℕ) < r + 1 := by omega
          simp only [hinv_entry, jordanBlockCSymmetry_apply, hi0, hk_eq, zero_le, ↓reduceIte,
            tsub_zero, hjk_not, Nat.succ_ne_zero, Nat.add_sub_cancel]
      · intro k _ hk_not
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hk_not
        rcases hk_not with hlt1 | hgt_j
        · have hk0 : (k : ℕ) = 0 := by omega
          have hj0 : (j : ℕ) ≠ 0 := by omega
          simp [jordanBlockCSymmetry_apply, hk0, hj0]
        · simp [jordanBlockCSymmetry_apply, hgt_j]
    rw [hsum_range]
    have hfactor :
        (∑ r ∈ Finset.range (j : ℕ),
          ((-1 : ℂ) ^ (r + 1) * lam ^ (r + 1 + 1)) *
            ((-1 : ℂ) ^ (j : ℕ) * (Nat.choose ((j : ℕ) - 1) r : ℂ) * b /
              lam ^ (r + 1 + (j : ℕ)))) =
        ((-1 : ℂ) ^ ((j : ℕ) + 1) * b / lam ^ ((j : ℕ) - 1)) *
          (∑ r ∈ Finset.range ((j : ℕ) - 1 + 1),
            (-1 : ℂ) ^ r * (Nat.choose ((j : ℕ) - 1) r : ℂ)) := by
      have hrange_eq : Finset.range (j : ℕ) = Finset.range ((j : ℕ) - 1 + 1) := by
        congr 1; omega
      rw [hrange_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hp1 : lam ^ (r + 1 + (j : ℕ)) ≠ 0 := pow_ne_zero _ hlam
      have hp2 : lam ^ ((j : ℕ) - 1) ≠ 0 := pow_ne_zero _ hlam
      have hpow_rel : lam ^ (r + 1 + (j : ℕ)) =
          lam ^ (r + 1 + 1) * lam ^ ((j : ℕ) - 1) := by
        rw [← pow_add]; congr 1; omega
      have hsign : (-1 : ℂ) ^ (r + 1) * (-1 : ℂ) ^ (j : ℕ) =
          (-1 : ℂ) ^ ((j : ℕ) + 1) * (-1 : ℂ) ^ r := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hpow_rel]
      field_simp [hp1, hp2]
      rw [hsign]
      ring
    rw [hfactor]
    have halt := congrArg (Int.cast : ℤ → ℂ)
      (Int.alternating_sum_range_choose_of_ne (n := (j : ℕ) - 1) (by omega))
    push_cast at halt
    rw [halt, mul_zero]

private lemma jordanBlockCSymmetry_mul_jordanFormBlock_row_succ
    {lam b : ℂ} (hlam : lam ≠ 0) {n m : ℕ} {i j : Fin n} (hgt : (i : ℕ) < j) (hi0 : (i : ℕ) = m + 1)
    (hinv_entry : ∀ u v : Fin n, (Matrix.jordanFormBlock lam⁻¹ n)⁻¹ u v =
      if (u : ℕ) ≤ v then (-1 : ℂ) ^ ((v : ℕ) - u) * lam ^ ((v : ℕ) - u + 1) else 0) :
    jordanBlockCSymmetry lam b n i ⟨(j : ℕ) - 1, by omega⟩ +
      jordanBlockCSymmetry lam b n i j * lam =
      ∑ k : Fin n, (Matrix.jordanFormBlock lam⁻¹ n)⁻¹ i k * jordanBlockCSymmetry lam b n k j := by
  have hL_val : jordanBlockCSymmetry lam b n i ⟨(j : ℕ) - 1, by omega⟩ +
      jordanBlockCSymmetry lam b n i j * lam =
      ((-1 : ℂ) ^ (j : ℕ) * b / lam ^ (m + (j : ℕ))) *
        ((Nat.choose ((j : ℕ) - 1) m : ℂ) - (Nat.choose ((j : ℕ) - 2) m : ℂ)) := by
    have hjp_not_lt : ¬ (j : ℕ) - 1 < m + 1 := by omega
    have hj_not_lt : ¬ (j : ℕ) < m + 1 := by omega
    simp only [jordanBlockCSymmetry_apply, hi0, hjp_not_lt, hj_not_lt, Nat.add_sub_cancel,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hp1 : lam ^ (m + 1 + ((j : ℕ) - 1)) ≠ 0 := pow_ne_zero _ hlam
    have hp2 : lam ^ (m + 1 + (j : ℕ)) ≠ 0 := pow_ne_zero _ hlam
    have hp3 : lam ^ (m + (j : ℕ)) ≠ 0 := pow_ne_zero _ hlam
    have hexp1 : m + 1 + ((j : ℕ) - 1) = m + (j : ℕ) := by omega
    have hexp2 : m + 1 + (j : ℕ) = (m + (j : ℕ)) + 1 := by omega
    have hsub2 : (j : ℕ) - 1 - 1 = (j : ℕ) - 2 := by omega
    have hsign : (-1 : ℂ) ^ ((j : ℕ) - 1) = -((-1 : ℂ) ^ (j : ℕ)) := by
      have hj_eq : (j : ℕ) = ((j : ℕ) - 1) + 1 := by omega
      conv_rhs => rw [hj_eq, pow_succ]
      ring
    rw [hexp1, hexp2, hsub2, pow_succ, hsign]
    field_simp [hlam, hp1, hp2, hp3]
    ring
  have hR_range :
      (∑ k : Fin n, (Matrix.jordanFormBlock lam⁻¹ n)⁻¹ i k * jordanBlockCSymmetry lam b n k j) =
      ∑ r ∈ Finset.range ((j : ℕ) - m),
        ((-1 : ℂ) ^ r * lam ^ (r + 1)) *
          ((-1 : ℂ) ^ (j : ℕ) * (Nat.choose ((j : ℕ) - 1) (m + r) : ℂ) * b /
            lam ^ (m + 1 + r + (j : ℕ))) := by
    rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.filter fun k : Fin n ↦ (i : ℕ) ≤ k ∧ (k : ℕ) ≤ j))]
    · refine Finset.sum_bij (fun k _ ↦ (k : ℕ) - (m + 1)) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨-, -, hkj⟩ := Finset.mem_filter.mp hk
        rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ h
        obtain ⟨-, hki₁, -⟩ := Finset.mem_filter.mp hk₁
        obtain ⟨-, hki₂, -⟩ := Finset.mem_filter.mp hk₂
        exact Fin.ext (by omega)
      · intro r hr
        have hr_lt : r < (j : ℕ) - m := Finset.mem_range.mp hr
        refine ⟨⟨m + 1 + r, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi0], by simp; omega⟩, by simp⟩
      · intro k hk
        obtain ⟨-, hki, hkj⟩ := Finset.mem_filter.mp hk
        let r := (k : ℕ) - (m + 1)
        have hk_eq : (k : ℕ) = m + 1 + r := by omega
        have hk0 : m + 1 + r ≠ 0 := by omega
        have hjk_not : ¬ (j : ℕ) < m + 1 + r := by omega
        have hsub1 : (m + 1 + r) - 1 = m + r := by omega
        simp only [hinv_entry, jordanBlockCSymmetry_apply, hi0, hk_eq, Nat.le_add_right,
          ↓reduceIte, Nat.add_sub_cancel_left, hjk_not, hk0, hsub1]
    · intro k _ hk_not
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hk_not
      rcases hk_not with hlt_k | hgt_k
      · simp [hinv_entry, hlt_k.not_ge]
      · simp [jordanBlockCSymmetry_apply, hgt_k]
  have hR_factor :
      (∑ r ∈ Finset.range ((j : ℕ) - m),
        ((-1 : ℂ) ^ r * lam ^ (r + 1)) *
          ((-1 : ℂ) ^ (j : ℕ) * (Nat.choose ((j : ℕ) - 1) (m + r) : ℂ) * b /
            lam ^ (m + 1 + r + (j : ℕ)))) =
      ((-1 : ℂ) ^ (j : ℕ) * b / lam ^ (m + (j : ℕ))) *
        (∑ r ∈ Finset.range ((j : ℕ) - m),
          (-1 : ℂ) ^ r * (Nat.choose ((j : ℕ) - 1) (m + r) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hp1 : lam ^ (m + 1 + r + (j : ℕ)) ≠ 0 := pow_ne_zero _ hlam
    have hp2 : lam ^ (m + (j : ℕ)) ≠ 0 := pow_ne_zero _ hlam
    have hpow_rel : lam ^ (m + 1 + r + (j : ℕ)) =
        lam ^ (r + 1) * lam ^ (m + (j : ℕ)) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_rel]
    field_simp [hp1, hp2]
  rw [hL_val, hR_range, hR_factor]
  congr 1
  have hlen : (j : ℕ) - m = (((j : ℕ) - 1) - m) + 1 := by omega
  rw [hlen, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.add_zero]
  by_cases hj2 : (j : ℕ) = 2
  · have hm0 : m = 0 := by omega
    subst hm0
    simp [hj2]
  · have hbl1 := congrArg (Int.cast : ℤ → ℂ)
      (binomial_identity_one (n := (j : ℕ) - 1) (r := m) (by omega) (by omega))
    let emb : ℕ ↪ ℕ :=
      ⟨fun r ↦ m + (r + 1),
        fun a b h ↦ Nat.add_right_cancel
          (Nat.add_left_cancel (show m + (a + 1) = m + (b + 1) from h))⟩
    have hemb : ∀ r, emb r = m + (r + 1) := fun _ ↦ rfl
    have hIcc : Finset.Icc (m + 1) ((j : ℕ) - 1) =
        (Finset.range (((j : ℕ) - 1) - m)).map emb := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, hemb]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨x - (m + 1), by omega, by omega⟩
      · rintro ⟨r, hr, rfl⟩; omega
    rw [hIcc, Finset.sum_map] at hbl1
    push_cast at hbl1
    have hsub2 : (j : ℕ) - 1 - 1 = (j : ℕ) - 2 := by omega
    rw [hsub2] at hbl1
    simp only [hemb, Nat.add_sub_cancel_left] at hbl1
    have hsum_neg :
        (∑ x ∈ Finset.range ((j : ℕ) - 1 - m),
          (-1 : ℂ) ^ (x + 1) * (Nat.choose ((j : ℕ) - 1) (m + (x + 1)) : ℂ)) =
        -(Nat.choose ((j : ℕ) - 2) m : ℂ) :=
      eq_neg_of_add_eq_zero_right hbl1
    rw [hsum_neg]
    ring

private lemma jordanBlockCSymmetry_mul_jordanFormBlock {lam b : ℂ} (hlam : lam ≠ 0) (n : ℕ) :
    jordanBlockCSymmetry lam b n * Matrix.jordanFormBlock lam n =
      ((Matrix.jordanFormBlock (star lam)⁻¹ n).map star)⁻¹ * jordanBlockCSymmetry lam b n := by
  have hstar_eq :
      (Matrix.jordanFormBlock (star lam)⁻¹ n).map star = Matrix.jordanFormBlock lam⁻¹ n := by
    rw [Matrix.jordanFormBlock_map_star, star_inv₀, star_star]
  rw [hstar_eq]
  have hinv_entry : ∀ i j : Fin n,
      (Matrix.jordanFormBlock lam⁻¹ n)⁻¹ i j =
        if (i : ℕ) ≤ j then (-1 : ℂ) ^ ((j : ℕ) - i) * lam ^ ((j : ℕ) - i + 1) else 0 := by
    intro i j
    rw [Matrix.inv_jordanFormBlock_apply (inv_ne_zero hlam), inv_inv]
    split_ifs with hij
    · have hneg : (-lam) ^ ((j : ℕ) - i) = (-1 : ℂ) ^ ((j : ℕ) - i) * lam ^ ((j : ℕ) - i) := by
        rw [neg_eq_neg_one_mul, mul_pow]
      rw [hneg, pow_succ]
      ring
    · rfl
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rcases lt_trichotomy (j : ℕ) (i : ℕ) with hlt | heq | hgt
  · have hL :
        (∑ k : Fin n, jordanBlockCSymmetry lam b n i k * Matrix.jordanFormBlock lam n k j) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : (k : ℕ) < i
      · simp [jordanBlockCSymmetry_apply, hki]
      · have hne : k ≠ j := fun h ↦ by subst h; omega
        have hne2 : (j : ℕ) ≠ (k : ℕ) + 1 := by omega
        simp [Matrix.jordanFormBlock_apply, hne, hne2]
    have hR : (∑ k : Fin n,
        (Matrix.jordanFormBlock lam⁻¹ n)⁻¹ i k * jordanBlockCSymmetry lam b n k j) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : (i : ℕ) ≤ k
      · have hjk : (j : ℕ) < k := by omega
        simp [jordanBlockCSymmetry_apply, hjk]
      · simp [hinv_entry, hik]
    rw [hL, hR]
  · have hij : i = j := Fin.ext heq.symm
    subst hij
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · simp [hinv_entry, mul_comm]
    · intro k _ hki
      have hne_val : (k : ℕ) ≠ i := fun h ↦ hki (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt_k | hgt_k
      · simp [hinv_entry, hlt_k.not_ge]
      · simp [jordanBlockCSymmetry_apply, hgt_k]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
    · intro k _ hki
      have hne_val : (k : ℕ) ≠ i := fun h ↦ hki (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt_k | hgt_k
      · simp [jordanBlockCSymmetry_apply, hlt_k]
      · have hne2 : (i : ℕ) ≠ (k : ℕ) + 1 := by omega
        simp [Matrix.jordanFormBlock_apply, hki, hne2]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
  · have hL : (∑ k : Fin n, jordanBlockCSymmetry lam b n i k * Matrix.jordanFormBlock lam n k j) =
        jordanBlockCSymmetry lam b n i ⟨(j : ℕ) - 1, by omega⟩ +
          jordanBlockCSymmetry lam b n i j * lam := by
      let jPred : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      have hjPred_ne : jPred ≠ j := fun h ↦ by
        have := congrArg Fin.val h; dsimp [jPred] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjPred_ne, Finset.mem_univ jPred⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase j).erase jPred,
          jordanBlockCSymmetry lam b n i k * Matrix.jordanFormBlock lam n k j = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hkp : k ≠ jPred := (Finset.mem_erase.mp hk).1
        have hkp_val : (j : ℕ) ≠ (k : ℕ) + 1 := by
          intro h; apply hkp; ext; dsimp [jPred]; omega
        simp [Matrix.jordanFormBlock_apply, hkj, hkp_val]
      rw [hrest, add_zero]
      have hJ_pred : Matrix.jordanFormBlock lam n jPred j = 1 := by
        simp [Matrix.jordanFormBlock_apply, jPred, hjPred_ne,
          Nat.sub_add_cancel (by omega : 1 ≤ (j : ℕ))]
      have hJ_self : Matrix.jordanFormBlock lam n j j = lam := by simp
      rw [hJ_pred, hJ_self, mul_one]
      ring
    rw [hL]
    rcases hi0 : (i : ℕ) with _ | m
    · exact jordanBlockCSymmetry_mul_jordanFormBlock_row_zero hlam hgt hi0 hinv_entry
    · exact jordanBlockCSymmetry_mul_jordanFormBlock_row_succ hlam hgt hi0 hinv_entry

/-- Conjugacy identity for `jordanBlockCSymmetry`: for any `lam ≠ 0` and `b ≠ 0`,
`B * J(lam, n) * B⁻¹ = ((J((star lam)⁻¹, n)).map star)⁻¹`. -/
theorem jordanBlockCSymmetry_conj_jordanFormBlock {lam b : ℂ} (hlam : lam ≠ 0) (hb : b ≠ 0)
    (n : ℕ) :
    jordanBlockCSymmetry lam b n * Matrix.jordanFormBlock lam n *
        (jordanBlockCSymmetry lam b n)⁻¹ =
      ((Matrix.jordanFormBlock (star lam)⁻¹ n).map star)⁻¹ := by
  have hdet : IsUnit (jordanBlockCSymmetry lam b n).det := by
    rw [det_jordanBlockCSymmetry]
    refine IsUnit.div ?_ (pow_ne_zero _ hlam).isUnit
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hb)).isUnit
  rw [jordanBlockCSymmetry_mul_jordanFormBlock hlam n, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Every unit-modulus Jordan block `J(μ, m)` (`‖μ‖ = 1`, `0 < m`) admits an involutory
`c`-symmetry `B : SL(m, ℂ)` conjugate-reversing `J(μ, m)`. -/
theorem exists_sl_involutoryCSymmetry_jordanFormBlock {mu : ℂ} (hmu : ‖mu‖ = 1) {m : ℕ}
    (hm : 0 < m) :
    ∃ B : SL(m, ℂ),
      IsInvolutoryCSymmetry B ∧
        (B : Matrix (Fin m) (Fin m) ℂ) * Matrix.jordanFormBlock mu m *
            ((B⁻¹ : SL(m, ℂ)) : Matrix (Fin m) (Fin m) ℂ) =
          ((Matrix.jordanFormBlock mu m).map star)⁻¹ := by
  have hmu0 : mu ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hmu; norm_num at hmu
  let w : ℂ := (-1 : ℂ) ^ (m * (m - 1) / 2) * mu ^ (m * (m - 1))
  obtain ⟨b, hb_pow⟩ := IsAlgClosed.exists_pow_nat_eq w hm
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, hmu, one_pow]
  have hb_norm : ‖b‖ = 1 := by
    have hpow_norm : ‖b‖ ^ m = 1 := by rw [← norm_pow, hb_pow, hw_norm]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg b) hm.ne').mp hpow_norm
  have hb0 : b ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hb_norm; norm_num at hb_norm
  have hdet : (jordanBlockCSymmetry mu b m).det = 1 := by
    rw [det_jordanBlockCSymmetry, hb_pow]
    dsimp [w]
    have hpow_mu : mu ^ (m * (m - 1)) ≠ 0 := pow_ne_zero _ hmu0
    field_simp [hpow_mu]
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  let B : SL(m, ℂ) := ⟨jordanBlockCSymmetry mu b m, hdet⟩
  refine ⟨B, ?_, ?_⟩
  · ext i j
    exact congrFun (congrFun (jordanBlockCSymmetry_mul_star_eq_one hmu hb_norm m) i) j
  · have hB_inv : ((B⁻¹ : SL(m, ℂ)) : Matrix (Fin m) (Fin m) ℂ) =
        (jordanBlockCSymmetry mu b m)⁻¹ :=
      (Matrix.inv_eq_right_inv
        (congrArg (fun g : SL(m, ℂ) ↦ (g : Matrix (Fin m) (Fin m) ℂ)) (mul_inv_cancel B))).symm
    rw [hB_inv]
    have hconj := jordanBlockCSymmetry_conj_jordanFormBlock hmu0 hb0 m
    rw [(conjInv_eq_self_iff_norm hmu0).mpr hmu] at hconj
    exact hconj

/-- The `2m × 2m` block anti-diagonal matrix `C` (`main.tex` line 538) conjugate-reversing the
paired Jordan block `J(λ, m) ⊕ J((star λ)⁻¹, m)`. -/
noncomputable def jordanPairCSymmetry (lam b : ℂ) (m : ℕ) :
    Matrix (Fin (m + m)) (Fin (m + m)) ℂ :=
  let B₀ := jordanBlockCSymmetry (star lam)⁻¹ b m
  (Matrix.fromBlocks 0 B₀ (B₀.map star)⁻¹ 0).reindex finSumFinEquiv finSumFinEquiv

/-- Definitional expansion of `jordanPairCSymmetry`. -/
theorem jordanPairCSymmetry_def (lam b : ℂ) (m : ℕ) :
    jordanPairCSymmetry lam b m =
      let B₀ := jordanBlockCSymmetry (star lam)⁻¹ b m
      (Matrix.fromBlocks 0 B₀ (B₀.map star)⁻¹ 0).reindex finSumFinEquiv finSumFinEquiv :=
  rfl

private lemma det_fromBlocks_swap_one (m : ℕ) :
    (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin m) (Fin m) ℂ) 1 0).det =
      (-1 : ℂ) ^ m := by
  let I_m : Matrix (Fin m) (Fin m) ℂ := 1
  have h1 : (Matrix.fromBlocks I_m I_m 0 I_m).det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have h2 : (Matrix.fromBlocks I_m 0 (-1) I_m).det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hprod :
      Matrix.fromBlocks I_m I_m 0 I_m * Matrix.fromBlocks I_m 0 (-1) I_m *
        Matrix.fromBlocks I_m I_m 0 I_m =
      Matrix.fromBlocks 0 I_m (-1) 0 := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [I_m]
  have hdet_skew : (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) I_m (-1) 0).det = 1 := by
    rw [← hprod, Matrix.det_mul, Matrix.det_mul, h1, h2, mul_one, mul_one]
  have hfactor :
      Matrix.fromBlocks I_m 0 0 (-1) * Matrix.fromBlocks 0 I_m I_m 0 =
        Matrix.fromBlocks 0 I_m (-1) 0 := by
    rw [Matrix.fromBlocks_multiply]
    simp [I_m]
  have hdet_diag :
      (Matrix.fromBlocks I_m 0 0 (-I_m)).det = (-1 : ℂ) ^ m := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_neg, Matrix.det_one, one_mul,
      Fintype.card_fin, mul_one]
  have hmul_det := congrArg Matrix.det hfactor
  rw [Matrix.det_mul, hdet_diag, hdet_skew] at hmul_det
  calc (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) I_m I_m 0).det
      = (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m *
          (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ) I_m I_m 0).det) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    _ = (-1 : ℂ) ^ m * 1 := by rw [hmul_det]
    _ = (-1 : ℂ) ^ m := mul_one _

private lemma map_star_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : IsUnit M.det) :
    (M.map star)⁻¹ = M⁻¹.map star := by
  refine Matrix.inv_eq_right_inv ?_
  have hmul : (M * M⁻¹).map star = (1 : Matrix ι ι ℂ).map star :=
    congrArg (fun X ↦ X.map star) (Matrix.mul_nonsing_inv M hM)
  have h1 : (1 : Matrix ι ι ℂ).map star = 1 := by
    ext i j; simp [Matrix.one_apply]
  have hmul' : M.map star * M⁻¹.map star = (M * M⁻¹).map star := by
    ext i j; simp [Matrix.mul_apply]
  rw [hmul', hmul, h1]

/-- For any `lam ≠ 0` and `b ≠ 0`, `C := jordanPairCSymmetry lam b m` satisfies
`C * C.map star = 1`. -/
theorem jordanPairCSymmetry_mul_star_eq_one {lam b : ℂ} (hlam : lam ≠ 0) (hb : b ≠ 0) (m : ℕ) :
    jordanPairCSymmetry lam b m * (jordanPairCSymmetry lam b m).map star = 1 := by
  let B₀ := jordanBlockCSymmetry (star lam)⁻¹ b m
  have hB₀_unit : IsUnit B₀.det := by
    rw [det_jordanBlockCSymmetry]
    refine IsUnit.div ?_ (pow_ne_zero _ (inv_ne_zero (star_ne_zero.mpr hlam))).isUnit
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hb)).isUnit
  have hB₀_star_unit : IsUnit (B₀.map star).det := by
    change IsUnit ((starRingEnd ℂ).mapMatrix B₀).det
    rw [← RingHom.map_det]
    exact hB₀_unit.map (starRingEnd ℂ)
  have hstar_inv_star : ((B₀.map star)⁻¹).map star = B₀⁻¹ := by
    rw [← map_star_inv_eq (B₀.map star) hB₀_star_unit]
    have hinv : (B₀.map star).map star = B₀ := by ext i j; simp
    rw [hinv]
  have hblock_mul :
      Matrix.fromBlocks 0 B₀ (B₀.map star)⁻¹ 0 *
        (Matrix.fromBlocks 0 B₀ (B₀.map star)⁻¹ 0).map star = 1 := by
    have hmap_fb :
        (Matrix.fromBlocks 0 B₀ (B₀.map star)⁻¹ 0).map star =
          Matrix.fromBlocks 0 (B₀.map star) B₀⁻¹ 0 := by
      ext (i | i) (j | j)
      · simp
      · simp
      · exact congrFun (congrFun hstar_inv_star i) j
      · simp
    rw [hmap_fb, Matrix.fromBlocks_multiply]
    have h1 : B₀ * B₀⁻¹ = 1 := Matrix.mul_nonsing_inv _ hB₀_unit
    have h2 : (B₀.map star)⁻¹ * B₀.map star = 1 := Matrix.nonsing_inv_mul _ hB₀_star_unit
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h1, h2,
      ← Matrix.fromBlocks_one]
  rw [jordanPairCSymmetry_def]
  change (Matrix.reindexRingEquiv ℂ finSumFinEquiv _) *
    ((Matrix.reindexRingEquiv ℂ finSumFinEquiv _).map star) = 1
  have hreindex_star :
      ((Matrix.reindexRingEquiv ℂ finSumFinEquiv
        (Matrix.fromBlocks 0 B₀ (B₀.map star)⁻¹ 0)).map star) =
      Matrix.reindexRingEquiv ℂ finSumFinEquiv
        ((Matrix.fromBlocks 0 B₀ (B₀.map star)⁻¹ 0).map star) := by
    ext i j; rfl
  rw [hreindex_star, ← map_mul, hblock_mul, map_one]

/-- Conjugacy identity for `jordanPairCSymmetry`: for any `lam ≠ 0` and `b ≠ 0`,
`C * (J(lam, m) ⊕ J((star lam)⁻¹, m)) * C⁻¹ = ((J(lam, m) ⊕ J((star lam)⁻¹, m)).map star)⁻¹`. -/
theorem jordanPairCSymmetry_conj_pair {lam b : ℂ} (hlam : lam ≠ 0) (hb : b ≠ 0) (m : ℕ) :
    let JPair : Matrix (Fin (m + m)) (Fin (m + m)) ℂ :=
      (Matrix.fromBlocks (Matrix.jordanFormBlock lam m) 0 0
        (Matrix.jordanFormBlock (star lam)⁻¹ m)).reindex finSumFinEquiv finSumFinEquiv
    jordanPairCSymmetry lam b m * JPair * (jordanPairCSymmetry lam b m)⁻¹ =
      (JPair.map star)⁻¹ := by
  intro JPair
  let B₀ := jordanBlockCSymmetry (star lam)⁻¹ b m
  have hB₀_unit : IsUnit B₀.det := by
    rw [det_jordanBlockCSymmetry]
    refine IsUnit.div ?_ (pow_ne_zero _ (inv_ne_zero (star_ne_zero.mpr hlam))).isUnit
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hb)).isUnit
  have hB₀_star_unit : IsUnit (B₀.map star).det := by
    change IsUnit ((starRingEnd ℂ).mapMatrix B₀).det
    rw [← RingHom.map_det]
    exact hB₀_unit.map (starRingEnd ℂ)
  have hC_inv : (jordanPairCSymmetry lam b m)⁻¹ = (jordanPairCSymmetry lam b m).map star :=
    Matrix.inv_eq_right_inv (jordanPairCSymmetry_mul_star_eq_one hlam hb m)
  have h1 : B₀ * Matrix.jordanFormBlock (star lam)⁻¹ m * B₀⁻¹ =
      ((Matrix.jordanFormBlock lam m).map star)⁻¹ := by
    have hconj :=
      jordanBlockCSymmetry_conj_jordanFormBlock (inv_ne_zero (star_ne_zero.mpr hlam)) hb m
    rwa [star_inv₀, star_star, inv_inv] at hconj
  have h2 : (B₀.map star)⁻¹ * Matrix.jordanFormBlock lam m * B₀.map star =
      ((Matrix.jordanFormBlock (star lam)⁻¹ m).map star)⁻¹ := by
    have hmul1 : B₀ * Matrix.jordanFormBlock (star lam)⁻¹ m =
        ((Matrix.jordanFormBlock lam m).map star)⁻¹ * B₀ := by
      calc B₀ * Matrix.jordanFormBlock (star lam)⁻¹ m
          = (B₀ * Matrix.jordanFormBlock (star lam)⁻¹ m * B₀⁻¹) * B₀ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB₀_unit,
              Matrix.mul_one]
        _ = ((Matrix.jordanFormBlock lam m).map star)⁻¹ * B₀ := by rw [h1]
    have hJ1_unit : IsUnit (Matrix.jordanFormBlock lam m).det := by
      rw [Matrix.det_jordanFormBlock]; exact (pow_ne_zero m hlam).isUnit
    have hmap1 := congrArg (fun X ↦ X.map star) hmul1
    have hmap_lhs : (B₀ * Matrix.jordanFormBlock (star lam)⁻¹ m).map star =
        B₀.map star * (Matrix.jordanFormBlock (star lam)⁻¹ m).map star := by
      ext i j; simp [Matrix.mul_apply, apply_ite (starRingEnd ℂ)]
    have hmap_rhs : (((Matrix.jordanFormBlock lam m).map star)⁻¹ * B₀).map star =
        (Matrix.jordanFormBlock lam m)⁻¹ * B₀.map star := by
      have hstar_inv : (((Matrix.jordanFormBlock lam m).map star)⁻¹).map star =
          (Matrix.jordanFormBlock lam m)⁻¹ := by
        have hJ1_star_unit : IsUnit ((Matrix.jordanFormBlock lam m).map star).det := by
          change IsUnit ((starRingEnd ℂ).mapMatrix (Matrix.jordanFormBlock lam m)).det
          rw [← RingHom.map_det]
          exact hJ1_unit.map (starRingEnd ℂ)
        rw [← map_star_inv_eq _ hJ1_star_unit]
        have hinv :
            ((Matrix.jordanFormBlock lam m).map star).map star = Matrix.jordanFormBlock lam m := by
          ext i j; simp only [Matrix.map_apply, star_star]
        rw [hinv]
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_comm]
      congr 1
      exact congrFun (congrFun hstar_inv i) r
    rw [hmap_lhs, hmap_rhs] at hmap1
    symm
    refine Matrix.inv_eq_right_inv ?_
    calc ((Matrix.jordanFormBlock (star lam)⁻¹ m).map star) *
          ((B₀.map star)⁻¹ * Matrix.jordanFormBlock lam m * B₀.map star)
        = (B₀.map star)⁻¹ * ((B₀.map star * (Matrix.jordanFormBlock (star lam)⁻¹ m).map star) *
            ((B₀.map star)⁻¹ * Matrix.jordanFormBlock lam m * B₀.map star)) := by
          rw [← Matrix.mul_assoc (B₀.map star)⁻¹, ← Matrix.mul_assoc (B₀.map star)⁻¹,
            Matrix.nonsing_inv_mul _ hB₀_star_unit, Matrix.one_mul]
      _ = (B₀.map star)⁻¹ * (((Matrix.jordanFormBlock lam m)⁻¹ * B₀.map star) *
            ((B₀.map star)⁻¹ * Matrix.jordanFormBlock lam m * B₀.map star)) := by rw [hmap1]
      _ = (B₀.map star)⁻¹ * ((Matrix.jordanFormBlock lam m)⁻¹ *
            (((B₀.map star * (B₀.map star)⁻¹) * Matrix.jordanFormBlock lam m) * B₀.map star)) := by
          simp only [Matrix.mul_assoc]
      _ = (B₀.map star)⁻¹ * (((Matrix.jordanFormBlock lam m)⁻¹ * Matrix.jordanFormBlock lam m) *
            B₀.map star) := by
          rw [Matrix.mul_nonsing_inv _ hB₀_star_unit, Matrix.one_mul, Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ hJ1_unit, Matrix.one_mul,
            Matrix.nonsing_inv_mul _ hB₀_star_unit]
  have hstar_inv_star : ((B₀.map star)⁻¹).map star = B₀⁻¹ := by
    rw [← map_star_inv_eq (B₀.map star) hB₀_star_unit]
    have hinv : (B₀.map star).map star = B₀ := by ext i j; simp
    rw [hinv]
  let eR := Matrix.reindexRingEquiv ℂ (finSumFinEquiv (m := m) (n := m))
  have hC_eq : jordanPairCSymmetry lam b m = eR (Matrix.fromBlocks 0 B₀ (B₀.map star)⁻¹ 0) := rfl
  have hC_inv_eq : (jordanPairCSymmetry lam b m)⁻¹ =
      eR (Matrix.fromBlocks 0 (B₀.map star) B₀⁻¹ 0) := by
    have hmap_eR :
        (eR (Matrix.fromBlocks 0 B₀ (B₀.map star)⁻¹ 0)).map star =
          eR ((Matrix.fromBlocks 0 B₀ (B₀.map star)⁻¹ 0).map star) := by
      ext i j; rfl
    rw [hC_inv, hC_eq, hmap_eR]
    refine congrArg eR ?_
    ext (a | a) (c | c)
    · simp
    · simp
    · exact congrFun (congrFun hstar_inv_star a) c
    · simp
  have hJPair_eq : JPair =
      eR (Matrix.fromBlocks (Matrix.jordanFormBlock lam m) 0 0
        (Matrix.jordanFormBlock (star lam)⁻¹ m)) :=
    rfl
  have hblock_conj :
      Matrix.fromBlocks 0 B₀ (B₀.map star)⁻¹ 0 *
        Matrix.fromBlocks (Matrix.jordanFormBlock lam m) 0 0
          (Matrix.jordanFormBlock (star lam)⁻¹ m) *
        Matrix.fromBlocks 0 (B₀.map star) B₀⁻¹ 0 =
      Matrix.fromBlocks ((Matrix.jordanFormBlock lam m).map star)⁻¹ 0 0
        ((Matrix.jordanFormBlock (star lam)⁻¹ m).map star)⁻¹ := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, h1, h2]
  rw [hC_inv_eq, hC_eq, hJPair_eq, ← map_mul, ← map_mul, hblock_conj]
  symm
  refine Matrix.inv_eq_left_inv ?_
  have hJPair_star :
      (eR (Matrix.fromBlocks (Matrix.jordanFormBlock lam m) 0 0
        (Matrix.jordanFormBlock (star lam)⁻¹ m))).map star =
        eR (Matrix.fromBlocks ((Matrix.jordanFormBlock lam m).map star) 0 0
          ((Matrix.jordanFormBlock (star lam)⁻¹ m).map star)) := by
    have hmap_eR :
        (eR (Matrix.fromBlocks (Matrix.jordanFormBlock lam m) 0 0
          (Matrix.jordanFormBlock (star lam)⁻¹ m))).map star =
          eR ((Matrix.fromBlocks (Matrix.jordanFormBlock lam m) 0 0
            (Matrix.jordanFormBlock (star lam)⁻¹ m)).map star) := by
      ext i j; rfl
    rw [hmap_eR]
    refine congrArg eR ?_
    ext (a | a) (c | c) <;> simp <;> split_ifs <;> simp
  rw [hJPair_star, ← map_mul, Matrix.fromBlocks_multiply]
  have hJ1_star_unit : IsUnit ((Matrix.jordanFormBlock lam m).map star).det := by
    change IsUnit ((starRingEnd ℂ).mapMatrix (Matrix.jordanFormBlock lam m)).det
    rw [← RingHom.map_det, Matrix.det_jordanFormBlock]
    exact (pow_ne_zero m hlam).isUnit.map (starRingEnd ℂ)
  have hJ2_star_unit : IsUnit ((Matrix.jordanFormBlock (star lam)⁻¹ m).map star).det := by
    change IsUnit ((starRingEnd ℂ).mapMatrix (Matrix.jordanFormBlock (star lam)⁻¹ m)).det
    rw [← RingHom.map_det, Matrix.det_jordanFormBlock]
    exact (pow_ne_zero m (inv_ne_zero (star_ne_zero.mpr hlam))).isUnit.map (starRingEnd ℂ)
  have hmul1 : ((Matrix.jordanFormBlock lam m).map star)⁻¹ *
      ((Matrix.jordanFormBlock lam m).map star) = 1 := Matrix.nonsing_inv_mul _ hJ1_star_unit
  have hmul2 : ((Matrix.jordanFormBlock (star lam)⁻¹ m).map star)⁻¹ *
      ((Matrix.jordanFormBlock (star lam)⁻¹ m).map star) = 1 :=
    Matrix.nonsing_inv_mul _ hJ2_star_unit
  simp only [hmul1, hmul2, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have h1_fb :
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0
        (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := Matrix.fromBlocks_one
  exact (congrArg eR h1_fb).trans (map_one eR)

/-- Every `c`-reciprocal Jordan block pair `J(λ, m) ⊕ J((star λ)⁻¹, m)` (`λ ≠ 0`, `0 < m`) admits
an involutory `c`-symmetry `C : SL(m + m, ℂ)` conjugate-reversing it. -/
theorem exists_sl_involutoryCSymmetry_jordanPair {lam : ℂ} (hlam : lam ≠ 0) {m : ℕ}
    (hm : 0 < m) :
    ∃ C : SL(m + m, ℂ),
      IsInvolutoryCSymmetry C ∧
        let JPair : Matrix (Fin (m + m)) (Fin (m + m)) ℂ :=
          (Matrix.fromBlocks (Matrix.jordanFormBlock lam m) 0 0
            (Matrix.jordanFormBlock (star lam)⁻¹ m)).reindex finSumFinEquiv finSumFinEquiv
        (C : Matrix (Fin (m + m)) (Fin (m + m)) ℂ) * JPair *
            ((C⁻¹ : SL(m + m, ℂ)) : Matrix (Fin (m + m)) (Fin (m + m)) ℂ) =
          (JPair.map star)⁻¹ := by
  let z₀ : ℂ := if Even m then 1 else Complex.I
  have hz₀_ne : z₀ ≠ 0 := by dsimp [z₀]; split_ifs <;> simp [Complex.I_ne_zero]
  have hz₀_sym : z₀ = (-1 : ℂ) ^ m * star z₀ := by
    dsimp [z₀]
    split_ifs with heven
    · rw [heven.neg_one_pow, map_one, mul_one]
    · rw [(Nat.not_even_iff_odd.mp heven).neg_one_pow, Complex.conj_I]; ring
  let w : ℂ := z₀ / (star lam) ^ (m * (m - 1))
  obtain ⟨b, hb_pow⟩ := IsAlgClosed.exists_pow_nat_eq w hm
  have hw_ne : w ≠ 0 := div_ne_zero hz₀_ne (pow_ne_zero _ (star_ne_zero.mpr hlam))
  have hb0 : b ≠ 0 := fun h0 ↦ hw_ne (by rw [← hb_pow, h0, zero_pow hm.ne'])
  let B₀ := jordanBlockCSymmetry (star lam)⁻¹ b m
  have hB₀_det_eq : B₀.det = (-1 : ℂ) ^ (m * (m - 1) / 2) * z₀ := by
    dsimp [B₀]
    rw [det_jordanBlockCSymmetry, hb_pow]
    dsimp [w]
    have hpow_ne : (star lam) ^ (m * (m - 1)) ≠ 0 := pow_ne_zero _ (star_ne_zero.mpr hlam)
    rw [inv_pow, div_inv_eq_mul]
    calc (-1 : ℂ) ^ (m * (m - 1) / 2) * (z₀ / (star lam) ^ (m * (m - 1))) *
          (star lam) ^ (m * (m - 1))
        = (-1 : ℂ) ^ (m * (m - 1) / 2) * z₀ *
            ((star lam) ^ (m * (m - 1)) / (star lam) ^ (m * (m - 1))) := by ring
      _ = (-1 : ℂ) ^ (m * (m - 1) / 2) * z₀ := by rw [div_self hpow_ne, mul_one]
  have hB₀_unit : IsUnit B₀.det := by
    rw [hB₀_det_eq]
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) hz₀_ne).isUnit
  have hB₀_star_unit : IsUnit (B₀.map star).det := by
    change IsUnit ((starRingEnd ℂ).mapMatrix B₀).det
    rw [← RingHom.map_det]
    exact hB₀_unit.map (starRingEnd ℂ)
  have hdet_inv : (B₀.map star)⁻¹.det = (B₀.map star).det⁻¹ := by
    have h1 := congrArg Matrix.det (Matrix.mul_nonsing_inv (B₀.map star) hB₀_star_unit)
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact (inv_eq_of_mul_eq_one_right h1).symm
  have hdet_C : (jordanPairCSymmetry lam b m).det = 1 := by
    rw [jordanPairCSymmetry_def, Matrix.det_reindex_self]
    have hfactor :
        Matrix.fromBlocks 0 B₀ (B₀.map star)⁻¹ 0 =
          Matrix.fromBlocks B₀ 0 0 (B₀.map star)⁻¹ *
            Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℂ)
              (1 : Matrix (Fin m) (Fin m) ℂ) 1 0 := by
      rw [Matrix.fromBlocks_multiply]; simp
    rw [hfactor, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, det_fromBlocks_swap_one, hdet_inv]
    have hdet_map : (B₀.map star).det = star B₀.det := by
      change ((starRingEnd ℂ).mapMatrix B₀).det = star B₀.det; rw [← RingHom.map_det]; rfl
    rw [hdet_map, hB₀_det_eq, star_mul, star_pow, star_neg, star_one]
    have hstar_B₀_ne : star B₀.det ≠ 0 := star_ne_zero.mpr hB₀_unit.ne_zero
    rw [hB₀_det_eq, star_mul, star_pow, star_neg, star_one] at hstar_B₀_ne
    field_simp [hstar_B₀_ne]
    have h_num_eq : (-1 : ℂ) ^ m * z₀ = star z₀ := by
      calc (-1 : ℂ) ^ m * z₀
          = (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m * star z₀) := by rw [← hz₀_sym]
        _ = ((-1 : ℂ) ^ 2) ^ m * star z₀ := by rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
        _ = star z₀ := by norm_num
    rw [div_eq_one_iff_eq (star_ne_zero.mpr hz₀_ne), mul_comm z₀]
    exact h_num_eq
  let C : SL(m + m, ℂ) := ⟨jordanPairCSymmetry lam b m, hdet_C⟩
  refine ⟨C, ?_, ?_⟩
  · ext i j; exact congrFun (congrFun (jordanPairCSymmetry_mul_star_eq_one hlam hb0 m) i) j
  · have hC_inv : ((C⁻¹ : SL(m + m, ℂ)) : Matrix (Fin (m + m)) (Fin (m + m)) ℂ) =
        (jordanPairCSymmetry lam b m)⁻¹ :=
      (Matrix.inv_eq_right_inv
        (congrArg (fun g : SL(m + m, ℂ) ↦
          (g : Matrix (Fin (m + m)) (Fin (m + m)) ℂ)) (mul_inv_cancel C))).symm
    rw [hC_inv]; exact jordanPairCSymmetry_conj_pair hlam hb0 m

private lemma sum_fin_list_getElem {α : Type*} (l : List α) (g : α → Multiset (ℂ × ℕ)) :
    (∑ i : Fin l.length, g l[i]) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    change (∑ i : Fin (t.length + 1), g (a :: t)[i]) = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    have h0 : g (a :: t)[(0 : Fin (t.length + 1))] = g a := rfl
    have hs : ∀ i : Fin t.length, g (a :: t)[i.succ] = g t[i] := fun _ ↦ rfl
    simp only [h0, hs, ih]

private lemma list_map_sum_singleton (l : List (ℂ × ℕ)) :
    (l.map (fun p ↦ ({p} : Multiset (ℂ × ℕ)))).sum = (l : Multiset (ℂ × ℕ)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact Multiset.singleton_add a (t : Multiset (ℂ × ℕ))

private lemma list_map_sum_pair (l : List (ℂ × ℕ)) :
    (l.map (fun p ↦ ({p} + {((star p.1)⁻¹, p.2)} : Multiset (ℂ × ℕ)))).sum =
      (l : Multiset (ℂ × ℕ)) +
        (l : Multiset (ℂ × ℕ)).map (fun p ↦ ((star p.1)⁻¹, p.2)) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih]
    change ({a} + {((star a.1)⁻¹, a.2)} : Multiset (ℂ × ℕ)) +
        ((t : Multiset (ℂ × ℕ)) + (t : Multiset (ℂ × ℕ)).map (fun p ↦ ((star p.1)⁻¹, p.2))) =
      (a ::ₘ (t : Multiset (ℂ × ℕ))) +
        (a ::ₘ (t : Multiset (ℂ × ℕ))).map (fun p ↦ ((star p.1)⁻¹, p.2))
    rw [Multiset.map_cons, ← Multiset.singleton_add a,
      ← Multiset.singleton_add ((star a.1)⁻¹, a.2)]
    abel

private lemma det_blockDiagonal'_fin {K : ℕ} {sz : Fin K → ℕ}
    (M : ∀ i : Fin K, Matrix (Fin (sz i)) (Fin (sz i)) ℂ) :
    (Matrix.blockDiagonal' M).det = ∏ i : Fin K, (M i).det := by
  have hbt : (Matrix.blockDiagonal' M).BlockTriangular Sigma.fst :=
    Matrix.blockTriangular_blockDiagonal' M
  rw [hbt.det_fintype]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let e : Fin (sz i) ≃ { p : Sigma (fun j : Fin K ↦ Fin (sz j)) // p.1 = i } :=
    { toFun := fun x ↦ ⟨⟨i, x⟩, rfl⟩
      invFun := fun p ↦ p.2 ▸ p.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨j, x⟩, hj⟩ ↦ by subst hj; rfl }
  rw [← Matrix.det_reindex_self e.symm ((Matrix.blockDiagonal' M).toSquareBlock Sigma.fst i)]
  congr 1; ext a c
  simp [e, Matrix.toSquareBlock_def, Matrix.blockDiagonal'_apply_eq]

private lemma jordanBlocks_jordanPair_block (p : ℂ × ℕ) (hp : 0 < p.2) :
    Module.End.jordanBlocks
      (Matrix.toLin'
        ((Matrix.fromBlocks (Matrix.jordanFormBlock p.1 p.2) 0 0
          (Matrix.jordanFormBlock (star p.1)⁻¹ p.2)).reindex
          finSumFinEquiv finSumFinEquiv)) =
    {p} + {((star p.1)⁻¹, p.2)} := by
  rw [jordanBlocks_toLin'_reindex_eq]
  let B₂ : Bool → Matrix (Fin p.2) (Fin p.2) ℂ := fun
    | false => Matrix.jordanFormBlock p.1 p.2
    | true => Matrix.jordanFormBlock (star p.1)⁻¹ p.2
  let eBool : Fin p.2 ⊕ Fin p.2 ≃ Sigma (fun _ : Bool ↦ Fin p.2) :=
    { toFun := fun | Sum.inl x => ⟨false, x⟩ | Sum.inr x => ⟨true, x⟩
      invFun := fun | ⟨false, x⟩ => Sum.inl x | ⟨true, x⟩ => Sum.inr x
      left_inv := fun | Sum.inl _ => rfl | Sum.inr _ => rfl
      right_inv := fun | ⟨false, _⟩ => rfl | ⟨true, _⟩ => rfl }
  have hfb_eq :
      Matrix.fromBlocks (Matrix.jordanFormBlock p.1 p.2) 0 0
        (Matrix.jordanFormBlock (star p.1)⁻¹ p.2) =
      (Matrix.blockDiagonal' B₂).reindex eBool.symm eBool.symm := by
    ext (a | a) (c | c) <;> simp [eBool, B₂, Matrix.blockDiagonal'_apply_eq,
      Matrix.blockDiagonal'_apply_ne]
  rw [hfb_eq, jordanBlocks_toLin'_reindex_eq, Matrix.jordanBlocks_blockDiagonal',
    Fintype.sum_bool, add_comm]
  simp only [B₂, Matrix.jordanBlocks_toLin'_jordanFormBlock_of_pos _ hp]

private lemma exists_block_c_symmetry (pairs units : Multiset (ℂ × ℕ))
    (hpairs : ∀ p ∈ pairs, p.1 ≠ 0 ∧ ‖p.1‖ ≠ 1 ∧ 0 < p.2)
    (hunits : ∀ p ∈ units, ‖p.1‖ = 1 ∧ 0 < p.2) :
    ∃ (N : ℕ) (H₀ : SL(N, ℂ)) (D₀ : Matrix (Fin N) (Fin N) ℂ),
      IsInvolutoryCSymmetry H₀ ∧
      (H₀ : Matrix (Fin N) (Fin N) ℂ) * D₀ *
          ((H₀⁻¹ : SL(N, ℂ)) : Matrix (Fin N) (Fin N) ℂ) =
        (D₀.map star)⁻¹ ∧
      Module.End.jordanBlocks (Matrix.toLin' D₀) =
        pairs + pairs.map (fun p ↦ ((star p.1)⁻¹, p.2)) + units := by
  let pairList := pairs.toList
  let unitList := units.toList
  have hpair_coe : (pairList : Multiset (ℂ × ℕ)) = pairs := Multiset.coe_toList pairs
  have hunit_coe : (unitList : Multiset (ℂ × ℕ)) = units := Multiset.coe_toList units
  have hpair_ex : ∀ k : Fin pairList.length,
      ∃ C : SL((pairList[k]).2 + (pairList[k]).2, ℂ),
        IsInvolutoryCSymmetry C ∧
          let JPair : Matrix (Fin ((pairList[k]).2 + (pairList[k]).2))
              (Fin ((pairList[k]).2 + (pairList[k]).2)) ℂ :=
            (Matrix.fromBlocks (Matrix.jordanFormBlock (pairList[k]).1 (pairList[k]).2) 0 0
              (Matrix.jordanFormBlock (star (pairList[k]).1)⁻¹ (pairList[k]).2)).reindex
              finSumFinEquiv finSumFinEquiv
          (C : Matrix (Fin ((pairList[k]).2 + (pairList[k]).2))
              (Fin ((pairList[k]).2 + (pairList[k]).2)) ℂ) * JPair *
            ((C⁻¹ : SL((pairList[k]).2 + (pairList[k]).2, ℂ)) :
              Matrix (Fin ((pairList[k]).2 + (pairList[k]).2))
                (Fin ((pairList[k]).2 + (pairList[k]).2)) ℂ) =
          (JPair.map star)⁻¹ := by
    intro k
    have hk_mem : pairList[k] ∈ pairs := Multiset.mem_toList.mp (List.getElem_mem k.isLt)
    exact exists_sl_involutoryCSymmetry_jordanPair (hpairs _ hk_mem).1 (hpairs _ hk_mem).2.2
  have hunit_ex : ∀ k : Fin unitList.length,
      ∃ B : SL((unitList[k]).2, ℂ),
        IsInvolutoryCSymmetry B ∧
          (B : Matrix (Fin (unitList[k]).2) (Fin (unitList[k]).2) ℂ) *
              Matrix.jordanFormBlock (unitList[k]).1 (unitList[k]).2 *
            ((B⁻¹ : SL((unitList[k]).2, ℂ)) :
              Matrix (Fin (unitList[k]).2) (Fin (unitList[k]).2) ℂ) =
          ((Matrix.jordanFormBlock (unitList[k]).1 (unitList[k]).2).map star)⁻¹ := by
    intro k
    have hk_mem : unitList[k] ∈ units := Multiset.mem_toList.mp (List.getElem_mem k.isLt)
    exact exists_sl_involutoryCSymmetry_jordanFormBlock (hunits _ hk_mem).1 (hunits _ hk_mem).2
  choose C_pair hC_pair_sym hC_pair_conj using hpair_ex
  choose B_unit hB_unit_sym hB_unit_conj using hunit_ex
  let Block := Σ m : ℕ, SL(m, ℂ) × Matrix (Fin m) (Fin m) ℂ
  let pairBlocks : List Block :=
    List.ofFn fun k : Fin pairList.length ↦
      ⟨(pairList[k]).2 + (pairList[k]).2, C_pair k,
        (Matrix.fromBlocks (Matrix.jordanFormBlock (pairList[k]).1 (pairList[k]).2) 0 0
          (Matrix.jordanFormBlock (star (pairList[k]).1)⁻¹ (pairList[k]).2)).reindex
          finSumFinEquiv finSumFinEquiv⟩
  let unitBlocks : List Block :=
    List.ofFn fun k : Fin unitList.length ↦
      ⟨(unitList[k]).2, B_unit k, Matrix.jordanFormBlock (unitList[k]).1 (unitList[k]).2⟩
  let blocks : List Block := pairBlocks ++ unitBlocks
  let K := blocks.length
  let sz : Fin K → ℕ := fun i ↦ (blocks[i]).1
  let H_blk : ∀ i : Fin K, SL(sz i, ℂ) := fun i ↦ (blocks[i]).2.1
  let D_blk : ∀ i : Fin K, Matrix (Fin (sz i)) (Fin (sz i)) ℂ := fun i ↦ (blocks[i]).2.2
  have hblocks_valid : ∀ b ∈ blocks,
      IsInvolutoryCSymmetry b.2.1 ∧
      IsUnit b.2.2.det ∧
      (b.2.1 : Matrix (Fin b.1) (Fin b.1) ℂ) * b.2.2 *
          ((b.2.1⁻¹ : SL(b.1, ℂ)) : Matrix (Fin b.1) (Fin b.1) ℂ) =
        (b.2.2.map star)⁻¹ := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
      have hk_mem : pairList[k] ∈ pairs := Multiset.mem_toList.mp (List.getElem_mem k.isLt)
      have h1 : (pairList[k]).1 ≠ 0 := (hpairs _ hk_mem).1
      have h2 : (star (pairList[k]).1)⁻¹ ≠ 0 := inv_ne_zero (star_ne_zero.mpr h1)
      refine ⟨hC_pair_sym k, ?_, hC_pair_conj k⟩
      dsimp only
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_jordanFormBlock,
        Matrix.det_jordanFormBlock]
      exact (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)).isUnit
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
      have hk_mem : unitList[k] ∈ units := Multiset.mem_toList.mp (List.getElem_mem k.isLt)
      have h1 : (unitList[k]).1 ≠ 0 := fun h0 ↦ by
        have hnorm := (hunits _ hk_mem).1; rw [h0, norm_zero] at hnorm; norm_num at hnorm
      refine ⟨hB_unit_sym k, ?_, hB_unit_conj k⟩
      dsimp only; rw [Matrix.det_jordanFormBlock]; exact (pow_ne_zero _ h1).isUnit
  have hcard : Fintype.card (Sigma fun i : Fin K ↦ Fin (sz i)) = ∑ i : Fin K, sz i := by
    simp [Fintype.card_sigma, Fintype.card_fin]
  let eSigma : Sigma (fun i : Fin K ↦ Fin (sz i)) ≃ Fin (∑ i : Fin K, sz i) :=
    Fintype.equivFinOfCardEq hcard
  let eR := Matrix.reindexRingEquiv ℂ eSigma
  let D₀ : Matrix (Fin (∑ i : Fin K, sz i)) (Fin (∑ i : Fin K, sz i)) ℂ :=
    eR (Matrix.blockDiagonal' D_blk)
  let H₀_mat : Matrix (Fin (∑ i : Fin K, sz i)) (Fin (∑ i : Fin K, sz i)) ℂ :=
    eR (Matrix.blockDiagonal' fun i : Fin K ↦ (H_blk i : Matrix (Fin (sz i)) (Fin (sz i)) ℂ))
  have hH₀_det : H₀_mat.det = 1 := by
    change ((Matrix.blockDiagonal' fun i : Fin K ↦
      (H_blk i : Matrix (Fin (sz i)) (Fin (sz i)) ℂ)).reindex eSigma eSigma).det = 1
    rw [Matrix.det_reindex_self, det_blockDiagonal'_fin]
    exact Finset.prod_eq_one fun i _ ↦ (H_blk i).det_coe
  let H₀ : SL(∑ i : Fin K, sz i, ℂ) := ⟨H₀_mat, hH₀_det⟩
  have hH₀_sym : IsInvolutoryCSymmetry H₀ := by
    ext a b
    obtain ⟨⟨i₁, x₁⟩, rfl⟩ := eSigma.surjective a
    obtain ⟨⟨i₂, x₂⟩, rfl⟩ := eSigma.surjective b
    have hmap : H₀_mat.map star =
        eR (Matrix.blockDiagonal' fun i : Fin K ↦
          ((H_blk i : Matrix (Fin (sz i)) (Fin (sz i)) ℂ)).map star) := by
      ext u v
      obtain ⟨⟨j₁, y₁⟩, rfl⟩ := eSigma.surjective u
      obtain ⟨⟨j₂, y₂⟩, rfl⟩ := eSigma.surjective v
      by_cases hij : j₁ = j₂
      · subst hij; simp [H₀_mat, eR, Matrix.blockDiagonal'_apply_eq]
      · simp [H₀_mat, eR, Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    have hmul : H₀_mat * H₀_mat.map star =
        eR (Matrix.blockDiagonal' fun i : Fin K ↦
          (H_blk i : Matrix (Fin (sz i)) (Fin (sz i)) ℂ) *
            ((H_blk i : Matrix (Fin (sz i)) (Fin (sz i)) ℂ)).map star) := by
      change eR _ * H₀_mat.map star = _
      rw [hmap, ← map_mul, ← Matrix.blockDiagonal'_mul]
    rw [Matrix.SpecialLinearGroup.coe_mul, coe_map_starRingEnd,
      Matrix.SpecialLinearGroup.coe_one]
    change (H₀_mat * H₀_mat.map star) (eSigma ⟨i₁, x₁⟩) (eSigma ⟨i₂, x₂⟩) =
      (1 : Matrix _ _ ℂ) (eSigma ⟨i₁, x₁⟩) (eSigma ⟨i₂, x₂⟩)
    rw [hmul]
    change ((Matrix.blockDiagonal' fun i : Fin K ↦
      (H_blk i : Matrix (Fin (sz i)) (Fin (sz i)) ℂ) *
        ((H_blk i : Matrix (Fin (sz i)) (Fin (sz i)) ℂ)).map star).reindex eSigma eSigma)
      (eSigma ⟨i₁, x₁⟩) (eSigma ⟨i₂, x₂⟩) =
      (1 : Matrix _ _ ℂ) (eSigma ⟨i₁, x₁⟩) (eSigma ⟨i₂, x₂⟩)
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    by_cases hij : i₁ = i₂
    · subst hij
      have hblk_one :
          (H_blk i₁ : Matrix (Fin (sz i₁)) (Fin (sz i₁)) ℂ) *
            ((H_blk i₁ : Matrix (Fin (sz i₁)) (Fin (sz i₁)) ℂ)).map star = 1 :=
        congrArg (fun g : SL(sz i₁, ℂ) ↦ (g : Matrix (Fin (sz i₁)) (Fin (sz i₁)) ℂ))
          (hblocks_valid blocks[i₁] (List.getElem_mem i₁.isLt)).1
      rw [Matrix.blockDiagonal'_apply_eq, hblk_one]
      by_cases hx : x₁ = x₂
      · subst hx; simp
      · have hne : eSigma ⟨i₁, x₁⟩ ≠ eSigma ⟨i₁, x₂⟩ := fun h ↦ by
          have hinj := eSigma.injective h
          injection hinj with _ hx'
          exact hx hx'
        simp [hx, hne]
    · have hne : eSigma ⟨i₁, x₁⟩ ≠ eSigma ⟨i₂, x₂⟩ := fun h ↦
        hij (Sigma.mk.inj (eSigma.injective h)).1
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij, Matrix.one_apply,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
  have hH₀_conj :
      H₀_mat * D₀ * ((H₀⁻¹ : SL(∑ i : Fin K, sz i, ℂ)) :
        Matrix (Fin (∑ i : Fin K, sz i)) (Fin (∑ i : Fin K, sz i)) ℂ) = (D₀.map star)⁻¹ := by
    have hH_inv_eq :
        ((H₀⁻¹ : SL(∑ i : Fin K, sz i, ℂ)) :
          Matrix (Fin (∑ i : Fin K, sz i)) (Fin (∑ i : Fin K, sz i)) ℂ) =
        eR (Matrix.blockDiagonal' fun i : Fin K ↦
          (((H_blk i)⁻¹ : SL(sz i, ℂ)) : Matrix (Fin (sz i)) (Fin (sz i)) ℂ)) := by
      have hH₀_inv : ((H₀⁻¹ : SL(∑ i : Fin K, sz i, ℂ)) :
          Matrix (Fin (∑ i : Fin K, sz i)) (Fin (∑ i : Fin K, sz i)) ℂ) = H₀_mat⁻¹ :=
        (Matrix.inv_eq_right_inv
          (congrArg (fun g : SL(∑ i : Fin K, sz i, ℂ) ↦
            (g : Matrix (Fin (∑ i : Fin K, sz i)) (Fin (∑ i : Fin K, sz i)) ℂ))
            (mul_inv_cancel H₀))).symm
      rw [hH₀_inv]
      refine Matrix.inv_eq_right_inv ?_
      change eR _ * eR _ = 1
      rw [← map_mul, ← Matrix.blockDiagonal'_mul]
      have h1 : (Matrix.blockDiagonal' fun i : Fin K ↦
          (H_blk i : Matrix (Fin (sz i)) (Fin (sz i)) ℂ) *
            (((H_blk i)⁻¹ : SL(sz i, ℂ)) : Matrix (Fin (sz i)) (Fin (sz i)) ℂ)) = 1 := by
        rw [← Matrix.blockDiagonal'_one]
        congr 1; funext i; dsimp only [Pi.one_apply]
        exact congrArg (fun g : SL(sz i, ℂ) ↦ (g : Matrix (Fin (sz i)) (Fin (sz i)) ℂ))
          (mul_inv_cancel (H_blk i))
      rw [h1, map_one]
    change eR _ * eR _ * _ = _
    rw [hH_inv_eq, ← map_mul, ← map_mul, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    symm
    refine Matrix.inv_eq_right_inv ?_
    have hD₀_star : D₀.map star =
        eR (Matrix.blockDiagonal' fun i : Fin K ↦ (D_blk i).map star) := by
      ext u v
      obtain ⟨⟨j₁, y₁⟩, rfl⟩ := eSigma.surjective u
      obtain ⟨⟨j₂, y₂⟩, rfl⟩ := eSigma.surjective v
      by_cases hij : j₁ = j₂
      · subst hij; simp [D₀, eR, Matrix.blockDiagonal'_apply_eq]
      · simp [D₀, eR, Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    rw [hD₀_star, ← map_mul, ← Matrix.blockDiagonal'_mul]
    have h1 : (Matrix.blockDiagonal' fun i : Fin K ↦
        (D_blk i).map star * ((H_blk i : Matrix (Fin (sz i)) (Fin (sz i)) ℂ) * D_blk i *
          (((H_blk i)⁻¹ : SL(sz i, ℂ)) : Matrix (Fin (sz i)) (Fin (sz i)) ℂ))) = 1 := by
      rw [← Matrix.blockDiagonal'_one]
      congr 1; funext i; dsimp only [Pi.one_apply]
      have hvi := hblocks_valid blocks[i] (List.getElem_mem i.isLt)
      have hDi_star_unit : IsUnit ((D_blk i).map star).det := by
        change IsUnit ((starRingEnd ℂ).mapMatrix (D_blk i)).det
        rw [← RingHom.map_det]; exact hvi.2.1.map (starRingEnd ℂ)
      rw [hvi.2.2, Matrix.mul_nonsing_inv _ hDi_star_unit]
    exact (congrArg eR h1).trans (map_one eR)
  refine ⟨∑ i : Fin K, sz i, H₀, D₀, hH₀_sym, hH₀_conj, ?_⟩
  rw [← hpair_coe, ← hunit_coe]
  change Module.End.jordanBlocks
    (Matrix.toLin' ((Matrix.blockDiagonal' D_blk).reindex eSigma eSigma)) = _
  rw [jordanBlocks_toLin'_reindex_eq, Matrix.jordanBlocks_blockDiagonal',
    sum_fin_list_getElem blocks (fun b ↦ Module.End.jordanBlocks (Matrix.toLin' b.2.2))]
  change ((pairBlocks ++ unitBlocks).map
    (fun b ↦ Module.End.jordanBlocks (Matrix.toLin' b.2.2))).sum = _
  rw [List.map_append, List.sum_append]
  have hpair_map :
      pairBlocks.map (fun b ↦ Module.End.jordanBlocks (Matrix.toLin' b.2.2)) =
        pairList.map (fun p ↦ ({p} + {((star p.1)⁻¹, p.2)} : Multiset (ℂ × ℕ))) := by
    rw [← List.ofFn_getElem (xs := pairList), List.map_ofFn]
    dsimp [pairBlocks]; rw [List.map_ofFn]
    congr 1; funext k; dsimp only [Function.comp_apply]
    have hk_mem : pairList[k] ∈ pairs := Multiset.mem_toList.mp (List.getElem_mem k.isLt)
    exact jordanBlocks_jordanPair_block pairList[k] (hpairs _ hk_mem).2.2
  have hunit_map :
      unitBlocks.map (fun b ↦ Module.End.jordanBlocks (Matrix.toLin' b.2.2)) =
        unitList.map (fun p ↦ ({p} : Multiset (ℂ × ℕ))) := by
    rw [← List.ofFn_getElem (xs := unitList), List.map_ofFn]
    dsimp [unitBlocks]; rw [List.map_ofFn]
    congr 1; funext k; dsimp only [Function.comp_apply]
    have hk_mem : unitList[k] ∈ units := Multiset.mem_toList.mp (List.getElem_mem k.isLt)
    exact Matrix.jordanBlocks_toLin'_jordanFormBlock_of_pos (unitList[k]).1 (hunits _ hk_mem).2
  rw [hpair_map, hunit_map, list_map_sum_pair, list_map_sum_singleton]

/-- **Theorem `\label{2.8}`**: An element `A : SL(n, ℂ)` is `c`-reversible if and only if it is
strongly `c`-reversible. -/
theorem isCReversible_iff_isStronglyCReversible {n : ℕ} (A : SL(n, ℂ)) :
    IsCReversible A ↔ IsStronglyCReversible A := by
  refine ⟨fun hA ↦ ?_, fun hA ↦ hA.isCReversible⟩
  obtain ⟨pairs, units, hpairs, hunits, hjb⟩ :=
    (isCReversible_iff_exists_jordanBlocks_partition A).mp hA
  obtain ⟨N, H₀, D₀, hH₀_sym, hH₀_conj, hjb_D₀⟩ := exists_block_c_symmetry pairs units hpairs hunits
  have hjb_eq :
      Module.End.jordanBlocks (Matrix.toLin' D₀) =
        Module.End.jordanBlocks (Matrix.toLin' (A : Matrix (Fin n) (Fin n) ℂ)) :=
    hjb_D₀.trans hjb.symm
  have hsum_eq : N = n := by
    have h1 := congrArg (fun s : Multiset (ℂ × ℕ) ↦ (s.map Prod.snd).sum) hjb_eq
    rw [Module.End.sum_snd_jordanBlocks_eq_finrank (Module.End.iSup_maxGenEigenspace_eq_top _),
      Module.End.sum_snd_jordanBlocks_eq_finrank (Module.End.iSup_maxGenEigenspace_eq_top _),
      Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
    exact h1
  let eN : Fin N ≃ Fin n := finCongr hsum_eq
  let eR := Matrix.reindexRingEquiv ℂ eN
  let D : Matrix (Fin n) (Fin n) ℂ := eR D₀
  have hjb_D :
      Module.End.jordanBlocks (Matrix.toLin' D) =
        Module.End.jordanBlocks (Matrix.toLin' (A : Matrix (Fin n) (Fin n) ℂ)) := by
    change Module.End.jordanBlocks (Matrix.toLin' (D₀.reindex eN eN)) = _
    rw [jordanBlocks_toLin'_reindex_eq, hjb_eq]
  obtain ⟨Q, hQ⟩ := (Matrix.exists_sl_conj_eq_iff_jordanBlocks_eq).mpr hjb_D
  have hD_det : D.det = 1 := by
    have hdet_conj := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_mul, Q.det_coe, Q⁻¹.det_coe, one_mul, mul_one,
      A.det_coe] at hdet_conj
    exact hdet_conj
  let D_sl : SL(n, ℂ) := ⟨D, hD_det⟩
  let H_D : SL(n, ℂ) :=
    ⟨eR (H₀ : Matrix (Fin N) (Fin N) ℂ), by
      change ((H₀ : Matrix (Fin N) (Fin N) ℂ).reindex eN eN).det = 1
      rw [Matrix.det_reindex_self]
      exact H₀.det_coe⟩
  have hH_D_sym : H_D * map (starRingEnd ℂ) H_D = 1 := by
    ext i j
    obtain ⟨u, rfl⟩ := eN.surjective i
    obtain ⟨v, rfl⟩ := eN.surjective j
    have h1 : (H_D : Matrix (Fin n) (Fin n) ℂ) = eR (H₀ : Matrix (Fin N) (Fin N) ℂ) := rfl
    have h2 : ((map (starRingEnd ℂ) H_D : SL(n, ℂ)) : Matrix (Fin n) (Fin n) ℂ) =
        eR ((H₀ : Matrix (Fin N) (Fin N) ℂ).map star) := by
      ext a b
      obtain ⟨x, rfl⟩ := eN.surjective a
      obtain ⟨y, rfl⟩ := eN.surjective b
      rfl
    have h := congrFun (congrFun
      (congrArg (fun g : SL(N, ℂ) ↦ (g : Matrix (Fin N) (Fin N) ℂ)) hH₀_sym) u) v
    rw [Matrix.SpecialLinearGroup.coe_mul, h1, h2, ← map_mul,
      Matrix.SpecialLinearGroup.coe_one]
    change eR ((H₀ : Matrix (Fin N) (Fin N) ℂ) * (H₀ : Matrix (Fin N) (Fin N) ℂ).map star)
      (eN u) (eN v) = (1 : Matrix (Fin n) (Fin n) ℂ) (eN u) (eN v)
    simpa [eR, Matrix.one_apply, eN.injective.eq_iff] using h
  have hH_D_conj : H_D * D_sl * H_D⁻¹ = (map (starRingEnd ℂ) D_sl)⁻¹ := by
    ext i j
    obtain ⟨u, rfl⟩ := eN.surjective i
    obtain ⟨v, rfl⟩ := eN.surjective j
    have h1 : (H_D : Matrix (Fin n) (Fin n) ℂ) = eR (H₀ : Matrix (Fin N) (Fin N) ℂ) := rfl
    have h2 : (D_sl : Matrix (Fin n) (Fin n) ℂ) = eR D₀ := rfl
    have h3 : ((H_D⁻¹ : SL(n, ℂ)) : Matrix (Fin n) (Fin n) ℂ) =
        eR ((H₀⁻¹ : SL(N, ℂ)) : Matrix (Fin N) (Fin N) ℂ) := by
      have hH_D_inv : ((H_D⁻¹ : SL(n, ℂ)) : Matrix (Fin n) (Fin n) ℂ) =
          (H_D : Matrix (Fin n) (Fin n) ℂ)⁻¹ :=
        (Matrix.inv_eq_right_inv
          (congrArg (fun g : SL(n, ℂ) ↦
            (g : Matrix (Fin n) (Fin n) ℂ)) (mul_inv_cancel H_D))).symm
      have hH₀_inv : ((H₀⁻¹ : SL(N, ℂ)) : Matrix (Fin N) (Fin N) ℂ) =
          (H₀ : Matrix (Fin N) (Fin N) ℂ)⁻¹ :=
        (Matrix.inv_eq_right_inv
          (congrArg (fun g : SL(N, ℂ) ↦
            (g : Matrix (Fin N) (Fin N) ℂ)) (mul_inv_cancel H₀))).symm
      rw [hH_D_inv, hH₀_inv, h1]
      refine Matrix.inv_eq_right_inv ?_
      rw [← map_mul, Matrix.mul_nonsing_inv _ (by rw [H₀.det_coe]; exact isUnit_one), map_one]
    have h4 : (((map (starRingEnd ℂ) D_sl)⁻¹ : SL(n, ℂ)) : Matrix (Fin n) (Fin n) ℂ) =
        eR ((D₀.map star)⁻¹) := by
      have hD_star_inv :
          (((map (starRingEnd ℂ) D_sl)⁻¹ : SL(n, ℂ)) : Matrix (Fin n) (Fin n) ℂ) =
          (((map (starRingEnd ℂ) D_sl : SL(n, ℂ)) : Matrix (Fin n) (Fin n) ℂ))⁻¹ :=
        (Matrix.inv_eq_right_inv
          (congrArg (fun g : SL(n, ℂ) ↦ (g : Matrix (Fin n) (Fin n) ℂ))
            (mul_inv_cancel (map (starRingEnd ℂ) D_sl)))).symm
      have hD_star : (((map (starRingEnd ℂ) D_sl : SL(n, ℂ)) : Matrix (Fin n) (Fin n) ℂ)) =
          eR (D₀.map star) := by
        ext a b
        obtain ⟨x, rfl⟩ := eN.surjective a
        obtain ⟨y, rfl⟩ := eN.surjective b
        rfl
      rw [hD_star_inv, hD_star]
      refine Matrix.inv_eq_right_inv ?_
      rw [← map_mul]
      have hD₀_det : IsUnit D₀.det := by
        have : D₀.det = 1 := by
          change (D₀.reindex eN eN).det = 1 at hD_det
          rw [Matrix.det_reindex_self] at hD_det
          exact hD_det
        rw [this]; exact isUnit_one
      have hD₀_star_det : IsUnit (D₀.map star).det := by
        change IsUnit ((starRingEnd ℂ).mapMatrix D₀).det
        rw [← RingHom.map_det]; exact hD₀_det.map (starRingEnd ℂ)
      rw [Matrix.mul_nonsing_inv _ hD₀_star_det, map_one]
    have hmul_reidx :
        ((H_D * D_sl * H_D⁻¹ : SL(n, ℂ)) : Matrix (Fin n) (Fin n) ℂ) =
          eR ((H₀ : Matrix (Fin N) (Fin N) ℂ) * D₀ *
            ((H₀⁻¹ : SL(N, ℂ)) : Matrix (Fin N) (Fin N) ℂ)) := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        h1, h2, h3, ← map_mul, ← map_mul]
    rw [hmul_reidx, h4, hH₀_conj]
  have hD_strong : IsStronglyCReversible D_sl := ⟨H_D, hH_D_conj, hH_D_sym⟩
  have hA_eq : A = Q * D_sl * Q⁻¹ := by
    ext i j
    simpa using congrFun (congrFun hQ.symm i) j
  rw [hA_eq]
  exact hD_strong.conj Q

end Papers.arxiv_2506_15336
