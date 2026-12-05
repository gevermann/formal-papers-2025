module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad N. Nasser, "On extensions of the standard representation of the braid group to the Singular
Braid group", arXiv:2504.09256, https://arxiv.org/abs/2504.09256v1. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_09256.SingularExtensions

/-!
# Classification of Extensions of the Standard Representation for `n ≥ 3`

This module formalizes Theorem 13 of Mohamad N. Nasser, *On extensions of the standard
representation of the braid group to the Singular Braid group* (`arXiv:2504.09256v1`), classifying
all representations `ρ' : SB_n →* GL_n(R)` extending `standardBraidRep n t` for `n ≥ 3`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2504_09256.singularBraidExtension_eq_of_three_le`,
  `Papers.arxiv_2504_09256.singularBraidExtensionLaurent_eq_of_three_le`,
  `Papers.arxiv_2504_09256.singularBraidExtension_local_eq_of_three_le`, and
  `Papers.arxiv_2504_09256.exists_singularBraidExtensionLaurent_ne_unscaled`: complete
  classification of extensions for `n ≥ 3` when `t - 1` (and `t + 1` for `n ≥ 4`) is regular,
  recovery of the unscaled local form under `IsLocalSingularBraidRep` (Theorem 13), and an explicit
  counterexample (`u = -1`) when outer-strand locality is omitted.

## Source correspondence

* Section 3, `\label{ThSB3}` (lines 334–497 of `arXiv:2504.09256v1`):
  `singularBraidExtension_eq_of_three_le`, `singularBraidExtensionLaurent_eq_of_three_le`,
  `singularBraidExtension_local_eq_of_three_le`, and
  `exists_singularBraidExtensionLaurent_ne_unscaled`.

## Formalization Notes

* Theorem 13 (`\label{ThSB3}`, lines 334–364 of `main.tex`) omits
  the unconstrained outer diagonal scalar `u ∈ Rˣ` in `ρ'(τ_i) = u I_{i-1} ⊕ [[a, ct], [c, a]] ⊕
  u I_{n-i-1}` when `n ≥ 3`. Setting `a = 1`, `c = 0`, `u = -1` gives a valid extension
  (`exists_singularBraidExtensionLaurent_ne_unscaled`); `u = 1` holds precisely under
  `IsLocalSingularBraidRep` (`singularBraidExtension_local_eq_of_three_le`).
-/

public section

open Matrix

namespace Papers.arxiv_2504_09256

private theorem entry_of_mulVec_single {R : Type*} [Ring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (b : Fin n) (v : Fin n → R)
    (hv : M *ᵥ Pi.single b 1 = v) (a : Fin n) : M a b = v a := by
  have h := congrFun hv a
  rw [congrFun (M.mulVec_single_one b) a, Matrix.col_apply] at h
  exact h

private theorem standardGenMatrix_mulVec_single_eval {R : Type*} [CommRing R] (n : ℕ) (t : R)
    (i : Fin (n - 1)) (k : Fin n) :
    standardGenMatrix n t i *ᵥ Pi.single k 1 =
      if (k : ℕ) = i then Pi.single ⟨(i : ℕ) + 1, by omega⟩ 1
      else if (k : ℕ) = i + 1 then t • Pi.single ⟨i, by omega⟩ 1
      else Pi.single k 1 := by
  obtain ⟨k, hk_lt⟩ := k
  ext a
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ⟨k, hk_lt⟩ _ (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  · by_cases hk0 : k = i
    · subst hk0
      simp only [↓reduceIte, Pi.single_apply]
      by_cases ha1 : a = ⟨(i : ℕ) + 1, by omega⟩
      · subst ha1; simp
      · by_cases ha0 : a = ⟨i, by omega⟩
        · subst ha0; simp [ha1]
        · have ha_not : (a : ℕ) ≠ i ∧ (a : ℕ) ≠ i + 1 :=
            ⟨fun e ↦ ha0 (Fin.ext e), fun e ↦ ha1 (Fin.ext e)⟩
          rw [standardGenMatrix_def, localBlockMatrix_apply_of_not_mem _ _ _ _ ha_not]
          simp [ha0, ha1]
    · by_cases hk1 : k = i + 1
      · subst hk1
        simp only [hk0, ↓reduceIte, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        by_cases ha0 : a = ⟨i, by omega⟩
        · subst ha0; simp
        · by_cases ha1 : a = ⟨(i : ℕ) + 1, by omega⟩
          · subst ha1; simp [ha0]
          · have ha_not : (a : ℕ) ≠ i ∧ (a : ℕ) ≠ i + 1 :=
              ⟨fun e ↦ ha0 (Fin.ext e), fun e ↦ ha1 (Fin.ext e)⟩
            rw [standardGenMatrix_def, localBlockMatrix_apply_of_not_mem _ _ _ _ ha_not]
            simp [ha0, ha1]
      · simp only [hk0, hk1, ↓reduceIte, Pi.single_apply]
        rw [standardGenMatrix_def, localBlockMatrix_apply_of_not_mem_right _ _ _ _ _ ⟨hk0, hk1⟩]
        simp
  · intro x _ hxk; simp [hxk]

private theorem standardGenMatrix_apply_eq {R : Type*} [CommRing R] (n : ℕ) (t : R)
    (k : Fin (n - 1)) (a b : Fin n) :
    standardGenMatrix n t k a b =
      if (b : ℕ) = k then if a = ⟨(k : ℕ) + 1, by omega⟩ then 1 else 0
      else if (b : ℕ) = k + 1 then if a = ⟨k, by omega⟩ then t else 0
      else if a = b then 1 else 0 := by
  rw [entry_of_mulVec_single _ b _ (standardGenMatrix_mulVec_single_eval n t k b)]
  by_cases hb0 : (b : ℕ) = k
  · by_cases ha : a = ⟨(k : ℕ) + 1, by omega⟩ <;> simp [hb0, ha]
  · by_cases hb1 : (b : ℕ) = k + 1
    · by_cases ha : a = ⟨k, by omega⟩ <;> simp [hb1, ha]
    · by_cases ha : a = b <;> simp [hb0, hb1, ha]

/-! ### Classification for `n ≥ 3` (Theorem 13) -/

private theorem comm_standardGenMatrix_entries {R : Type*} [CommRing R] {n : ℕ} (t : Rˣ)
    (ht : IsSMulRegular R ((t : R) - 1)) {X : Matrix (Fin n) (Fin n) R} (k : Fin (n - 1))
    (hcomm : X * standardGenMatrix n (t : R) k = standardGenMatrix n (t : R) k * X) :
    X ⟨k, by omega⟩ ⟨(k : ℕ) + 1, by omega⟩ =
        X ⟨(k : ℕ) + 1, by omega⟩ ⟨k, by omega⟩ * (t : R) ∧
      X ⟨(k : ℕ) + 1, by omega⟩ ⟨(k : ℕ) + 1, by omega⟩ =
        X ⟨k, by omega⟩ ⟨k, by omega⟩ ∧
      (∀ r : Fin n, (r : ℕ) ≠ k → (r : ℕ) ≠ k + 1 →
        X r ⟨k, by omega⟩ = 0 ∧ X r ⟨(k : ℕ) + 1, by omega⟩ = 0 ∧
        X ⟨k, by omega⟩ r = 0 ∧ X ⟨(k : ℕ) + 1, by omega⟩ r = 0) := by
  let k₀ : Fin n := ⟨k, by omega⟩
  let k₁ : Fin n := ⟨(k : ℕ) + 1, by omega⟩
  have hcol : ∀ r s : Fin n,
      (X * standardGenMatrix n (t : R) k) r s =
        (standardGenMatrix n (t : R) k * X) r s := fun r s ↦ congrFun₂ hcomm r s
  have hSk0 : ∀ x : Fin n,
      standardGenMatrix n (t : R) k x k₀ = if x = k₁ then 1 else 0 := fun x ↦ by
    rw [standardGenMatrix_apply_eq]; simp [k₀, k₁]
  have hSk1 : ∀ x : Fin n,
      standardGenMatrix n (t : R) k x k₁ = if x = k₀ then (t : R) else 0 := fun x ↦ by
    rw [standardGenMatrix_apply_eq]; simp [k₀, k₁]
  have hSk0_row : ∀ x : Fin n,
      standardGenMatrix n (t : R) k k₀ x = if x = k₁ then (t : R) else 0 := fun x ↦ by
    rw [standardGenMatrix_apply_eq]
    by_cases hx0 : (x : ℕ) = k
    · have hxeq : x = k₀ := Fin.ext hx0
      subst hxeq; simp [k₀, k₁]
    · by_cases hx1 : (x : ℕ) = k + 1
      · have hxeq : x = k₁ := Fin.ext hx1
        subst hxeq; simp [k₀, k₁]
      · have hxne : x ≠ k₁ := fun e ↦ hx1 (congrArg Fin.val e)
        have hk0ne : k₀ ≠ x := fun e ↦ hx0 (congrArg Fin.val e.symm)
        simp [k₀, hx0, hx1, hxne, hk0ne]
  have hSk1_row : ∀ x : Fin n,
      standardGenMatrix n (t : R) k k₁ x = if x = k₀ then 1 else 0 := fun x ↦ by
    rw [standardGenMatrix_apply_eq]
    by_cases hx0 : (x : ℕ) = k
    · have hxeq : x = k₀ := Fin.ext hx0
      subst hxeq; simp [k₀, k₁]
    · by_cases hx1 : (x : ℕ) = k + 1
      · have hxeq : x = k₁ := Fin.ext hx1
        subst hxeq; simp [k₀, k₁]
      · have hxne : x ≠ k₀ := fun e ↦ hx0 (congrArg Fin.val e)
        have hk1ne : k₁ ≠ x := fun e ↦ hx1 (congrArg Fin.val e.symm)
        simp [k₁, hx0, hx1, hxne, hk1ne]
  have h00 : X k₀ k₁ = X k₁ k₀ * (t : R) := by
    have h := hcol k₀ k₀
    simp only [Matrix.mul_apply, hSk0, hSk0_row, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    rw [h, mul_comm]
  have h10 : X k₁ k₁ = X k₀ k₀ := by
    have h := hcol k₁ k₀
    simp only [Matrix.mul_apply, hSk0, hSk1_row, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact h
  refine ⟨h00, h10, fun r hr0 hr1 ↦ ?_⟩
  have hSr_col : ∀ x : Fin n,
      standardGenMatrix n (t : R) k x r = if x = r then 1 else 0 := fun x ↦ by
    rw [standardGenMatrix_apply_eq]; simp [hr0, hr1]
  have hSr_row : ∀ x : Fin n,
      standardGenMatrix n (t : R) k r x = if x = r then 1 else 0 := fun x ↦ by
    rw [standardGenMatrix_apply_eq]
    have hrk0 : r ≠ ⟨k, by omega⟩ := fun e ↦ hr0 (congrArg Fin.val e)
    have hrk1 : r ≠ ⟨(k : ℕ) + 1, by omega⟩ := fun e ↦ hr1 (congrArg Fin.val e)
    by_cases hx0 : (x : ℕ) = k
    · have hxr : x ≠ r := fun e ↦ hr0 (e ▸ hx0)
      simp [hx0, hrk1, hxr]
    · by_cases hx1 : (x : ℕ) = k + 1
      · have hxr : x ≠ r := fun e ↦ hr1 (e ▸ hx1)
        simp [hx1, hrk0, hxr]
      · simp [hx0, hx1, eq_comm]
  have h_rk0 : X r k₁ = X r k₀ := by
    have h := hcol r k₀
    simp only [Matrix.mul_apply, hSk0, hSr_row, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact h
  have h_rk1 : X r k₀ * (t : R) = X r k₁ := by
    have h := hcol r k₁
    simp only [Matrix.mul_apply, hSk1, hSr_row, mul_ite, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    rw [← h, mul_comm]
  have h_k0r : X k₀ r = (t : R) * X k₁ r := by
    have h := hcol k₀ r
    simp only [Matrix.mul_apply, hSr_col, hSk0_row, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact h
  have h_k1r : X k₁ r = X k₀ r := by
    have h := hcol k₁ r
    simp only [Matrix.mul_apply, hSr_col, hSk1_row, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact h
  have hXrk0 : X r k₀ = 0 := by
    have hdiff : ((t : R) - 1) * X r k₀ = ((t : R) - 1) * 0 := by
      linear_combination (norm := ring) h_rk1 + h_rk0
    exact ht hdiff
  have hXk1r : X k₁ r = 0 := by
    have hdiff : ((t : R) - 1) * X k₁ r = ((t : R) - 1) * 0 := by
      linear_combination (norm := ring) -(h_k0r + h_k1r)
    exact ht hdiff
  exact ⟨hXrk0, by rw [h_rk0, hXrk0], by rw [h_k0r, hXk1r, mul_zero], hXk1r⟩

private theorem standardBraid_adj_mulVec_single {R : Type*} [CommRing R] (n : ℕ) (t : R)
    {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) (k : Fin n) :
    (standardGenMatrix n t i * standardGenMatrix n t j) *ᵥ Pi.single k 1 =
      if (k : ℕ) = i then Pi.single ⟨(i : ℕ) + 1, by omega⟩ 1
      else if (k : ℕ) = i + 1 then Pi.single ⟨(i : ℕ) + 2, by omega⟩ 1
      else if (k : ℕ) = i + 2 then (t ^ 2) • Pi.single ⟨i, by omega⟩ 1
      else Pi.single k 1 := by
  have hj_lt : (j : ℕ) < n - 1 := j.isLt
  have hj_eq : (j : ℕ) = i + 1 := h.symm
  rw [← Matrix.mulVec_mulVec]
  obtain ⟨k, hk_lt⟩ := k
  by_cases hk0 : k = i
  · subst hk0
    have hne : (i : ℕ) ≠ i + 1 := by omega
    rw [standardGenMatrix_mulVec_single_eval]
    simp only [hj_eq, hne, show (i : ℕ) ≠ i + 1 + 1 by omega, ↓reduceIte]
    rw [standardGenMatrix_mulVec_single_eval]; simp
  · by_cases hk1 : k = i + 1
    · subst hk1
      have hne1 : (i : ℕ) + 1 ≠ i := by omega
      have hne2 : (i : ℕ) + 2 ≠ i := by omega
      rw [standardGenMatrix_mulVec_single_eval]; simp only [hj_eq, hne1, ↓reduceIte]
      rw [standardGenMatrix_mulVec_single_eval]; simp [hne2]
    · by_cases hk2 : k = i + 2
      · subst hk2
        have hne1 : (i : ℕ) + 2 ≠ i := by omega
        have hne2 : (i : ℕ) + 2 ≠ i + 1 := by omega
        rw [standardGenMatrix_mulVec_single_eval]
        simp only [hj_eq, hne1, hne2, ↓reduceIte, Matrix.mulVec_smul]
        rw [standardGenMatrix_mulVec_single_eval]; simp [smul_smul, ← sq]
      · have hne1 : k ≠ j := by omega
        have hne2 : k ≠ (j : ℕ) + 1 := by omega
        rw [standardGenMatrix_mulVec_single_eval]; simp only [hk0, hk1, hne1, hne2, ↓reduceIte]
        rw [standardGenMatrix_mulVec_single_eval]; simp [hk0, hk1, hk2]

private theorem braid_tau_left_entries {R : Type*} [CommRing R] {n : ℕ} (t : Rˣ)
    {Ti Tj : Matrix (Fin n) (Fin n) R} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j)
    (hrel : standardGenMatrix n (t : R) i * standardGenMatrix n (t : R) j * Ti =
      Tj * (standardGenMatrix n (t : R) i * standardGenMatrix n (t : R) j)) :
    Ti ⟨i, by omega⟩ ⟨i, by omega⟩ = Tj ⟨j, by omega⟩ ⟨j, by omega⟩ ∧
      Ti ⟨(i : ℕ) + 1, by omega⟩ ⟨i, by omega⟩ = Tj ⟨(j : ℕ) + 1, by omega⟩ ⟨j, by omega⟩ ∧
      Ti ⟨(i : ℕ) + 2, by omega⟩ ⟨(i : ℕ) + 2, by omega⟩ = Tj ⟨i, by omega⟩ ⟨i, by omega⟩ ∧
      (∀ r : Fin n, (r : ℕ) ≠ i → (r : ℕ) ≠ i + 1 → (r : ℕ) ≠ i + 2 →
        Ti r ⟨(i : ℕ) + 2, by omega⟩ = (t : R) ^ 2 * Tj r ⟨i, by omega⟩ ∧
        (t : R) ^ 2 * Ti ⟨(i : ℕ) + 2, by omega⟩ r = Tj ⟨i, by omega⟩ r) ∧
      (∀ r s : Fin n, (r : ℕ) ≠ i → (r : ℕ) ≠ i + 1 → (r : ℕ) ≠ i + 2 →
        (s : ℕ) ≠ i → (s : ℕ) ≠ i + 1 → (s : ℕ) ≠ i + 2 →
        Ti r s = Tj r s) := by
  let P : Matrix (Fin n) (Fin n) R :=
    standardGenMatrix n (t : R) i * standardGenMatrix n (t : R) j
  have hj_lt : (j : ℕ) < n - 1 := j.isLt
  have hj_eq : (j : ℕ) = i + 1 := h.symm
  have hPcol : ∀ (r k : Fin n), (Tj * P) r k =
      if (k : ℕ) = i then Tj r ⟨(i : ℕ) + 1, by omega⟩
      else if (k : ℕ) = i + 1 then Tj r ⟨(i : ℕ) + 2, by omega⟩
      else if (k : ℕ) = i + 2 then (t : R) ^ 2 * Tj r ⟨i, by omega⟩
      else Tj r k := by
    intro r k
    have hv := congrFun (congrArg (Tj *ᵥ ·) (standardBraid_adj_mulVec_single n (t : R) h k)) r
    rw [Matrix.mulVec_mulVec] at hv
    change ((Tj * P) *ᵥ Pi.single k 1) r = _ at hv
    rw [congrFun ((Tj * P).mulVec_single_one k) r, Matrix.col_apply] at hv
    rw [hv]
    split_ifs <;> simp [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hP_entry : ∀ a b : Fin n, P a b =
      (if (b : ℕ) = i then if a = ⟨(i : ℕ) + 1, by omega⟩ then 1 else 0
       else if (b : ℕ) = i + 1 then if a = ⟨(i : ℕ) + 2, by omega⟩ then 1 else 0
       else if (b : ℕ) = i + 2 then if a = ⟨i, by omega⟩ then (t : R) ^ 2 else 0
       else if a = b then 1 else 0) := by
    intro a b
    rw [entry_of_mulVec_single P b _ (standardBraid_adj_mulVec_single n (t : R) h b)]
    by_cases hb0 : (b : ℕ) = i
    · by_cases ha : a = ⟨(i : ℕ) + 1, by omega⟩ <;> simp [hb0, ha]
    · by_cases hb1 : (b : ℕ) = i + 1
      · by_cases ha : a = ⟨(i : ℕ) + 2, by omega⟩ <;> simp [hb1, ha]
      · by_cases hb2 : (b : ℕ) = i + 2
        · by_cases ha : a = ⟨i, by omega⟩ <;> simp [hb2, ha]
        · by_cases ha : a = b <;> simp [hb0, hb1, hb2, ha]
  have hP_row : ∀ a b : Fin n, P a b =
      (if (a : ℕ) = i then if b = ⟨(i : ℕ) + 2, by omega⟩ then (t : R) ^ 2 else 0
       else if (a : ℕ) = i + 1 then if b = ⟨i, by omega⟩ then 1 else 0
       else if (a : ℕ) = i + 2 then if b = ⟨(i : ℕ) + 1, by omega⟩ then 1 else 0
       else if b = a then 1 else 0) := by
    intro a b
    rw [hP_entry]
    by_cases ha0 : (a : ℕ) = i
    · have haeq : a = ⟨i, by omega⟩ := Fin.ext ha0
      rw [haeq]; simp only [↓reduceIte]
      by_cases hb2 : b = ⟨(i : ℕ) + 2, by omega⟩
      · rw [hb2]; simp
      · have hb2' : (b : ℕ) ≠ i + 2 := fun e ↦ hb2 (Fin.ext e)
        simp only [hb2, hb2', ↓reduceIte]
        split_ifs <;> first | rfl | (exfalso; simp only [Fin.ext_iff] at *; omega)
    · by_cases ha1 : (a : ℕ) = i + 1
      · have haeq : a = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext ha1
        rw [haeq]; simp only [show (i : ℕ) + 1 ≠ i by omega, ↓reduceIte]
        by_cases hb0 : b = ⟨i, by omega⟩
        · rw [hb0]; simp
        · have hb0' : (b : ℕ) ≠ i := fun e ↦ hb0 (Fin.ext e)
          simp only [hb0, hb0', ↓reduceIte]
          split_ifs <;> first | rfl | (exfalso; simp only [Fin.ext_iff] at *; omega)
      · by_cases ha2 : (a : ℕ) = i + 2
        · have haeq : a = ⟨(i : ℕ) + 2, by omega⟩ := Fin.ext ha2
          rw [haeq]
          simp only [show (i : ℕ) + 2 ≠ i by omega,
            show (i : ℕ) + 2 ≠ i + 1 by omega, ↓reduceIte]
          by_cases hb1 : b = ⟨(i : ℕ) + 1, by omega⟩
          · rw [hb1]; simp
          · have hb1' : (b : ℕ) ≠ i + 1 := fun e ↦ hb1 (Fin.ext e)
            simp only [hb1, hb1', ↓reduceIte]
            split_ifs <;> first | rfl | (exfalso; simp only [Fin.ext_iff] at *; omega)
        · simp only [ha0, ha1, ha2, ↓reduceIte]
          split_ifs <;> first | rfl | (exfalso; simp only [Fin.ext_iff] at *; omega)
  have hProw : ∀ (r s : Fin n), (P * Ti) r s =
      if (r : ℕ) = i then (t : R) ^ 2 * Ti ⟨(i : ℕ) + 2, by omega⟩ s
      else if (r : ℕ) = i + 1 then Ti ⟨i, by omega⟩ s
      else if (r : ℕ) = i + 2 then Ti ⟨(i : ℕ) + 1, by omega⟩ s
      else Ti r s := by
    intro r s
    by_cases hr0 : (r : ℕ) = i
    · simp only [Matrix.mul_apply, hP_row, hr0, ↓reduceIte, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ]
    · by_cases hr1 : (r : ℕ) = i + 1
      · simp only [Matrix.mul_apply, hP_row, hr1, show (i : ℕ) + 1 ≠ i by omega, ↓reduceIte,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
      · by_cases hr2 : (r : ℕ) = i + 2
        · simp only [Matrix.mul_apply, hP_row, hr2, show (i : ℕ) + 2 ≠ i by omega,
            show (i : ℕ) + 2 ≠ i + 1 by omega, ↓reduceIte, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ]
        · simp only [Matrix.mul_apply, hP_row, hr0, hr1, hr2, ↓reduceIte, ite_mul, one_mul,
            zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  have heq : ∀ r s : Fin n, (P * Ti) r s = (Tj * P) r s := fun r s ↦ congrFun₂ hrel r s
  have ha : Ti ⟨i, by omega⟩ ⟨i, by omega⟩ = Tj ⟨j, by omega⟩ ⟨j, by omega⟩ := by
    have h1 := heq ⟨(i : ℕ) + 1, by omega⟩ ⟨i, by omega⟩
    rw [hProw, hPcol] at h1
    simp only [show (i : ℕ) + 1 ≠ i by omega, ↓reduceIte] at h1
    convert h1 using 2 <;> exact Fin.ext (by simp [hj_eq])
  have hc : Ti ⟨(i : ℕ) + 1, by omega⟩ ⟨i, by omega⟩ =
      Tj ⟨(j : ℕ) + 1, by omega⟩ ⟨j, by omega⟩ := by
    have h1 := heq ⟨(i : ℕ) + 2, by omega⟩ ⟨i, by omega⟩
    rw [hProw, hPcol] at h1
    simp only [show (i : ℕ) + 2 ≠ i by omega, show (i : ℕ) + 2 ≠ i + 1 by omega,
      ↓reduceIte] at h1
    convert h1 using 2 <;> exact Fin.ext (by simp [hj_eq])
  have hu : Ti ⟨(i : ℕ) + 2, by omega⟩ ⟨(i : ℕ) + 2, by omega⟩ =
      Tj ⟨i, by omega⟩ ⟨i, by omega⟩ := by
    have h1 := heq ⟨i, by omega⟩ ⟨(i : ℕ) + 2, by omega⟩
    rw [hProw, hPcol] at h1
    simp only [show (i : ℕ) + 2 ≠ i by omega, show (i : ℕ) + 2 ≠ i + 1 by omega,
      ↓reduceIte] at h1
    exact t.mul_right_inj.mp (t.mul_right_inj.mp (by linear_combination (norm := ring) h1))
  refine ⟨ha, hc, hu, fun r hr0 hr1 hr2 ↦ ⟨?_, ?_⟩, fun r s hr0 hr1 hr2 hs0 hs1 hs2 ↦ ?_⟩
  · have h1 := heq r ⟨(i : ℕ) + 2, by omega⟩
    rw [hProw, hPcol] at h1
    simp only [hr0, hr1, hr2, show (i : ℕ) + 2 ≠ i by omega, show (i : ℕ) + 2 ≠ i + 1 by omega,
      ↓reduceIte] at h1
    exact h1
  · have h1 := heq ⟨i, by omega⟩ r
    rw [hProw, hPcol] at h1
    simp only [hr0, hr1, hr2, ↓reduceIte] at h1
    exact h1
  · have h1 := heq r s
    rw [hProw, hPcol] at h1
    simp only [hr0, hr1, hr2, hs0, hs1, hs2, ↓reduceIte] at h1
    exact h1

private theorem singularBraidExtension_eq_of_three_le_aux {n : ℕ} (hn : 3 ≤ n)
    {R : Type*} [CommRing R] (t : Rˣ) (ht : IsSMulRegular R ((t : R) - 1))
    {ρ' : SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R}
    (hext : IsSingularBraidExtension (standardBraidRep n t) ρ')
    (h23_32 : ∀ (hn4 : 4 ≤ n),
      (ρ' (SingularBraidGroup.tau ⟨0, by omega⟩) : Matrix (Fin n) (Fin n) R)
          ⟨2, by omega⟩ ⟨3, by omega⟩ = 0 ∧
        (ρ' (SingularBraidGroup.tau ⟨0, by omega⟩) : Matrix (Fin n) (Fin n) R)
          ⟨3, by omega⟩ ⟨2, by omega⟩ = 0) :
    ∃ (a c : R) (u : Rˣ), ∀ i : Fin (n - 1),
      (ρ' (SingularBraidGroup.tau i) : Matrix (Fin n) (Fin n) R) =
        singularStandardScaledGenMatrix n (t : R) a c (u : R) i := by
  let T : Fin (n - 1) → Matrix (Fin n) (Fin n) R :=
    fun i ↦ (ρ' (SingularBraidGroup.tau i) : Matrix (Fin n) (Fin n) R)
  have h5 : ∀ i : Fin (n - 1),
      T i * standardGenMatrix n (t : R) i = standardGenMatrix n (t : R) i * T i := by
    intro i
    have hrel := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) R ↦
      (g : Matrix (Fin n) (Fin n) R)) (congrArg ρ' (SingularBraidGroup.tau_mul_sigma_self i))
    simpa only [T, map_mul, Units.val_mul, hext.apply_sigma i,
      coe_standardBraidRep_sigma] using hrel
  have h4 : ∀ {i k : Fin (n - 1)}, (i : ℕ) + 2 ≤ k ∨ (k : ℕ) + 2 ≤ i →
      T i * standardGenMatrix n (t : R) k = standardGenMatrix n (t : R) k * T i := by
    intro i k hik
    have hrel := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) R ↦
      (g : Matrix (Fin n) (Fin n) R)) (congrArg ρ' (SingularBraidGroup.tau_mul_sigma_comm hik))
    simpa only [T, map_mul, Units.val_mul, hext.apply_sigma k,
      coe_standardBraidRep_sigma] using hrel
  have h6 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      standardGenMatrix n (t : R) i * standardGenMatrix n (t : R) j * T i =
        T j * (standardGenMatrix n (t : R) i * standardGenMatrix n (t : R) j) := by
    intro i j hij
    have hrel := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) R ↦
      (g : Matrix (Fin n) (Fin n) R))
      (congrArg ρ' (SingularBraidGroup.sigma_mul_sigma_mul_tau hij))
    simp only [T, map_mul, Units.val_mul, hext.apply_sigma i, hext.apply_sigma j,
      coe_standardBraidRep_sigma, mul_assoc] at hrel ⊢
    exact hrel
  have hi0 : 0 < n - 1 := by omega
  let idx0 : Fin (n - 1) := ⟨0, hi0⟩
  let a : R := T idx0 ⟨0, by omega⟩ ⟨0, by omega⟩
  let c : R := T idx0 ⟨1, by omega⟩ ⟨0, by omega⟩
  let u0 : R := T idx0 ⟨2, by omega⟩ ⟨2, by omega⟩
  have hac : ∀ (m : ℕ) (hm : m < n - 1),
      T ⟨m, hm⟩ ⟨m, by omega⟩ ⟨m, by omega⟩ = a ∧
        T ⟨m, hm⟩ ⟨m + 1, by omega⟩ ⟨m, by omega⟩ = c := by
    intro m hm
    induction m with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
      obtain ⟨iha, ihc⟩ := ih (by omega)
      obtain ⟨ha_step, hc_step, _, _, _⟩ :=
        braid_tau_left_entries t (i := ⟨m, by omega⟩) (j := ⟨m + 1, hm⟩) rfl (h6 rfl)
      exact ⟨ha_step.symm.trans iha, hc_step.symm.trans ihc⟩
  have h_upper_diag : ∀ (i : Fin (n - 1)) (m : ℕ) (hm : m < n) (hle : (i : ℕ) + 2 ≤ m),
      T i ⟨m, hm⟩ ⟨m, hm⟩ =
        T i ⟨(i : ℕ) + 2, by omega⟩ ⟨(i : ℕ) + 2, by omega⟩ := by
    intro i m hm hle
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    subst hd
    induction d with
    | zero => rfl
    | succ d ih =>
      let k : Fin (n - 1) := ⟨(i : ℕ) + 2 + d, by omega⟩
      have hk_comm : T i * standardGenMatrix n (t : R) k =
          standardGenMatrix n (t : R) k * T i := h4 (Or.inl (by simp only [k]; omega))
      obtain ⟨_, hk_diag, _⟩ := comm_standardGenMatrix_entries t ht k hk_comm
      have hm' : (i : ℕ) + 2 + d < n := by omega
      have hstep : T i ⟨(i : ℕ) + 2 + d + 1, hm⟩ ⟨(i : ℕ) + 2 + d + 1, hm⟩ =
          T i ⟨(i : ℕ) + 2 + d, hm'⟩ ⟨(i : ℕ) + 2 + d, hm'⟩ := hk_diag
      exact hstep.trans (ih hm' (by omega))
  have h_lower_diag : ∀ (i : Fin (n - 1)) (m : ℕ) (hm : m < n), m < i →
      T i ⟨m, hm⟩ ⟨m, hm⟩ = T i ⟨(i : ℕ) - 1, by omega⟩ ⟨(i : ℕ) - 1, by omega⟩ := by
    intro i m hm hlt
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_sub_of_add_le (by omega : m + 1 ≤ i))
    induction d generalizing m hm hlt with
    | zero =>
      have hmeq : m = (i : ℕ) - 1 := by omega
      subst hmeq
      rfl
    | succ d ih =>
      let k : Fin (n - 1) := ⟨m, by omega⟩
      have hk_comm : T i * standardGenMatrix n (t : R) k =
          standardGenMatrix n (t : R) k * T i := h4 (Or.inr (by simp [k]; omega))
      obtain ⟨_, hk_diag, _⟩ := comm_standardGenMatrix_entries t ht k hk_comm
      have hstep : T i ⟨m, hm⟩ ⟨m, hm⟩ = T i ⟨m + 1, by omega⟩ ⟨m + 1, by omega⟩ :=
        hk_diag.symm
      exact hstep.trans (ih (m + 1) (by omega) (by omega) (by omega))
  have h_interior_balance : ∀ (i : Fin (n - 1)) (hi1 : 1 ≤ (i : ℕ)) (hi2 : (i : ℕ) + 2 < n),
      T i ⟨(i : ℕ) - 1, by omega⟩ ⟨(i : ℕ) - 1, by omega⟩ =
        T i ⟨(i : ℕ) + 2, by omega⟩ ⟨(i : ℕ) + 2, by omega⟩ := by
    intro i hi1 hi2
    let j : Fin (n - 1) := ⟨(i : ℕ) + 1, by omega⟩
    have hij : (i : ℕ) + 1 = j := rfl
    obtain ⟨_, _, hu, _, hsame⟩ := braid_tau_left_entries t (i := i) (j := j) hij (h6 hij)
    have h1 : T i ⟨(i : ℕ) - 1, by omega⟩ ⟨(i : ℕ) - 1, by omega⟩ =
        T j ⟨(i : ℕ) - 1, by omega⟩ ⟨(i : ℕ) - 1, by omega⟩ :=
      hsame _ _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    let k : Fin (n - 1) := ⟨(i : ℕ) - 1, by omega⟩
    have hk_comm : T j * standardGenMatrix n (t : R) k =
        standardGenMatrix n (t : R) k * T j := h4 (Or.inr (by simp only [j, k]; omega))
    obtain ⟨_, hk_diag, _⟩ := comm_standardGenMatrix_entries t ht k hk_comm
    have h2 : T j ⟨(i : ℕ) - 1, by omega⟩ ⟨(i : ℕ) - 1, by omega⟩ =
        T j ⟨i, by omega⟩ ⟨i, by omega⟩ := by
      convert hk_diag.symm using 2 <;> exact Fin.ext (by simp only [k]; omega)
    exact h1.trans (h2.trans hu.symm)
  let diagOut : ℕ → R := fun m ↦
    if hm : m + 2 < n then T ⟨m, by omega⟩ ⟨m + 2, hm⟩ ⟨m + 2, hm⟩
    else if hm1 : 1 ≤ m ∧ m < n - 1 then T ⟨m, hm1.2⟩ ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩
    else u0
  have hdiagOut_eq : ∀ (m : ℕ) (hm : m < n - 1), diagOut m = u0 := by
    intro m hm
    induction m with
    | zero => simp [diagOut, u0, idx0]
    | succ m ih =>
      have ihm : diagOut m = u0 := ih (by omega)
      let i : Fin (n - 1) := ⟨m, by omega⟩
      let j : Fin (n - 1) := ⟨m + 1, hm⟩
      obtain ⟨_, _, hu, _, _⟩ := braid_tau_left_entries t (i := i) (j := j) rfl (h6 rfl)
      have hdi : diagOut m = T i ⟨m + 2, by omega⟩ ⟨m + 2, by omega⟩ := by
        simp [diagOut, i, show m + 2 < n by omega]
      by_cases hj2 : m + 1 + 2 < n
      · have hdj : diagOut (m + 1) = T j ⟨m + 1 + 2, hj2⟩ ⟨m + 1 + 2, hj2⟩ := by
          simp [diagOut, j, hj2]
        have hbal := h_interior_balance j (by simp [j]) hj2
        have hm1_eq : (⟨(j : ℕ) - 1, by omega⟩ : Fin n) = ⟨m, by omega⟩ :=
          Fin.ext (by simp [j])
        rw [hm1_eq] at hbal
        rw [hdj, ← hbal, ← hu, ← hdi, ihm]
      · have hdj : diagOut (m + 1) = T j ⟨m, by omega⟩ ⟨m, by omega⟩ := by
          simp [diagOut, j, hj2, hm]
        rw [hdj, ← hu, ← hdi, ihm]
  have h_diag_outside : ∀ (i : Fin (n - 1)) (r : Fin n),
      (r : ℕ) ≠ i → (r : ℕ) ≠ i + 1 → T i r r = u0 := by
    intro i r hr0 hr1
    by_cases hgt : (i : ℕ) + 2 ≤ (r : ℕ)
    · have h1 := h_upper_diag i (r : ℕ) r.isLt hgt
      have h2 : T i ⟨(i : ℕ) + 2, by omega⟩ ⟨(i : ℕ) + 2, by omega⟩ = diagOut (i : ℕ) := by
        simp [diagOut, show (i : ℕ) + 2 < n by omega]
      exact h1.trans (h2.trans (hdiagOut_eq i i.isLt))
    · have hlt : (r : ℕ) < (i : ℕ) := by omega
      have h1 := h_lower_diag i (r : ℕ) r.isLt hlt
      by_cases hi2 : (i : ℕ) + 2 < n
      · have hbal := h_interior_balance i (by omega) hi2
        have h2 : T i ⟨(i : ℕ) + 2, hi2⟩ ⟨(i : ℕ) + 2, hi2⟩ = diagOut (i : ℕ) := by
          simp [diagOut, hi2]
        exact h1.trans (hbal.trans (h2.trans (hdiagOut_eq i i.isLt)))
      · have h2 : T i ⟨(i : ℕ) - 1, by omega⟩ ⟨(i : ℕ) - 1, by omega⟩ = diagOut (i : ℕ) := by
          simp [diagOut, hi2, show 1 ≤ (i : ℕ) by omega, i.isLt]
        exact h1.trans (h2.trans (hdiagOut_eq i i.isLt))
  have h_offdiag_outside : ∀ (i : Fin (n - 1)) (r s : Fin n),
      (r : ℕ) ≠ i → (r : ℕ) ≠ i + 1 → (s : ℕ) ≠ i → (s : ℕ) ≠ i + 1 → r ≠ s →
      T i r s = 0 := by
    by_cases hn3 : n = 3
    · intro i r s hr0 hr1 hs0 hs1 hrs
      exfalso; apply hrs; ext; omega
    · have hn4 : 4 ≤ n := by omega
      have hT0_23 := h23_32 hn4
      have h_ind : ∀ (m : ℕ) (hm : m < n - 1) (r s : Fin n),
          (r : ℕ) ≠ m → (r : ℕ) ≠ m + 1 → (s : ℕ) ≠ m → (s : ℕ) ≠ m + 1 → r ≠ s →
          T ⟨m, hm⟩ r s = 0 := by
        intro m
        induction m with
        | zero =>
          intro hm r s hr0 hr1 hs0 hs1 hrs
          have hr_lt := r.isLt
          have hs_lt := s.isLt
          have hrs_val : (r : ℕ) ≠ (s : ℕ) := fun e ↦ hrs (Fin.ext e)
          by_cases h23 : (r : ℕ) = 2 ∧ (s : ℕ) = 3
          · rw [show r = ⟨2, by omega⟩ from Fin.ext h23.1,
              show s = ⟨3, by omega⟩ from Fin.ext h23.2]; exact hT0_23.1
          · by_cases h32 : (r : ℕ) = 3 ∧ (s : ℕ) = 2
            · rw [show r = ⟨3, by omega⟩ from Fin.ext h32.1,
                show s = ⟨2, by omega⟩ from Fin.ext h32.2]; exact hT0_23.2
            · by_cases hr_hi : 3 ≤ (r : ℕ) ∧ (r : ℕ) ≠ (s : ℕ) + 1
              · let k : Fin (n - 1) := ⟨(r : ℕ) - 1, by omega⟩
                have hk_comm : T ⟨0, hm⟩ * standardGenMatrix n (t : R) k =
                    standardGenMatrix n (t : R) k * T ⟨0, hm⟩ :=
                  h4 (Or.inl (by simp only [k]; omega))
                obtain ⟨_, _, hk_s⟩ := comm_standardGenMatrix_entries t ht k hk_comm
                rw [show r = ⟨(k : ℕ) + 1, by omega⟩ from Fin.ext (by simp only [k]; omega)]
                exact (hk_s s (by simp only [k]; omega) (by simp only [k]; omega)).2.2.2
              · let k : Fin (n - 1) := ⟨(s : ℕ) - 1, by omega⟩
                have hk_comm : T ⟨0, hm⟩ * standardGenMatrix n (t : R) k =
                    standardGenMatrix n (t : R) k * T ⟨0, hm⟩ :=
                  h4 (Or.inl (by simp only [k]; omega))
                obtain ⟨_, _, hk_r⟩ := comm_standardGenMatrix_entries t ht k hk_comm
                rw [show s = ⟨(k : ℕ) + 1, by omega⟩ from Fin.ext (by simp only [k]; omega)]
                exact (hk_r r (by simp only [k]; omega) (by simp only [k]; omega)).2.1
        | succ m ih =>
          intro hm r s hr1 hr2 hs1 hs2 hrs
          let i : Fin (n - 1) := ⟨m, by omega⟩
          let j : Fin (n - 1) := ⟨m + 1, hm⟩
          obtain ⟨_, _, _, h_off, hsame⟩ := braid_tau_left_entries t (i := i) (j := j) rfl (h6 rfl)
          by_cases hr0 : (r : ℕ) = m
          · have hs0 : (s : ℕ) ≠ m := fun e ↦ hrs (Fin.ext (hr0.trans e.symm))
            have h_rel := (h_off s hs0 hs1 hs2).2
            have hTi_ms : T i ⟨m + 2, by omega⟩ s = 0 :=
              ih (by omega) ⟨m + 2, by omega⟩ s (by simp only; omega) (by simp only; omega)
                hs0 hs1 (fun e ↦ hs2 (by have hv := congrArg Fin.val e; simp at hv; omega))
            rw [hTi_ms, mul_zero] at h_rel
            rw [show r = ⟨m, by omega⟩ from Fin.ext hr0]; exact h_rel.symm
          · by_cases hs0 : (s : ℕ) = m
            · have h_rel := (h_off r hr0 hr1 hr2).1
              have hTi_rm : T i r ⟨m + 2, by omega⟩ = 0 :=
                ih (by omega) r ⟨m + 2, by omega⟩ hr0 hr1 (by simp only; omega)
                  (by simp only; omega)
                  (fun e ↦ hr2 (by have hv := congrArg Fin.val e; simp at hv; omega))
              rw [hTi_rm] at h_rel
              rw [show s = ⟨m, by omega⟩ from Fin.ext hs0]
              exact t.mul_right_inj.mp (t.mul_right_inj.mp (by
                linear_combination (norm := ring) h_rel.symm))
            · exact (hsame r s hr0 hr1 hr2 hs0 hs1 hs2).symm.trans
                (ih (by omega) r s hr0 hr1 hs0 hs1 hrs)
      exact fun i r s hr0 hr1 hs0 hs1 hrs ↦ h_ind (i : ℕ) i.isLt r s hr0 hr1 hs0 hs1 hrs
  have hT_form : ∀ i : Fin (n - 1),
      T i = singularStandardScaledGenMatrix n (t : R) a c u0 i := by
    intro i
    obtain ⟨h01, h11, h_out⟩ := comm_standardGenMatrix_entries t ht i (h5 i)
    obtain ⟨hai, hci⟩ := hac i i.isLt
    ext r s
    by_cases hr0 : (r : ℕ) = i
    · rw [show r = ⟨i, by omega⟩ from Fin.ext hr0]
      by_cases hs0 : (s : ℕ) = i
      · rw [show s = ⟨i, by omega⟩ from Fin.ext hs0,
          singularStandardScaledGenMatrix_apply_self, hai]
      · by_cases hs1 : (s : ℕ) = i + 1
        · rw [show s = ⟨(i : ℕ) + 1, by omega⟩ from Fin.ext hs1,
            singularStandardScaledGenMatrix_apply_self_succ, h01, hci]
        · rw [(h_out s hs0 hs1).2.2.1,
            singularStandardScaledGenMatrix_apply_of_not_mem_right _ _ _ _ _ _ _ ⟨hs0, hs1⟩]
          simp [show (⟨(i : ℕ), by omega⟩ : Fin n) ≠ s from fun e ↦ hs0 (congrArg Fin.val e.symm)]
    · by_cases hr1 : (r : ℕ) = i + 1
      · rw [show r = ⟨(i : ℕ) + 1, by omega⟩ from Fin.ext hr1]
        by_cases hs0 : (s : ℕ) = i
        · rw [show s = ⟨i, by omega⟩ from Fin.ext hs0,
            singularStandardScaledGenMatrix_apply_succ_self, hci]
        · by_cases hs1 : (s : ℕ) = i + 1
          · rw [show s = ⟨(i : ℕ) + 1, by omega⟩ from Fin.ext hs1,
              singularStandardScaledGenMatrix_apply_succ_succ, h11, hai]
          · rw [(h_out s hs0 hs1).2.2.2,
              singularStandardScaledGenMatrix_apply_of_not_mem_right _ _ _ _ _ _ _ ⟨hs0, hs1⟩]
            simp [show (⟨(i : ℕ) + 1, by omega⟩ : Fin n) ≠ s from
              fun e ↦ hs1 (congrArg Fin.val e.symm)]
      · by_cases hs0 : (s : ℕ) = i
        · rw [show s = ⟨i, by omega⟩ from Fin.ext hs0, (h_out r hr0 hr1).1,
            singularStandardScaledGenMatrix_apply_of_not_mem _ _ _ _ _ _ ⟨hr0, hr1⟩]
          simp [show r ≠ ⟨i, by omega⟩ from fun e ↦ hr0 (congrArg Fin.val e)]
        · by_cases hs1 : (s : ℕ) = i + 1
          · rw [show s = ⟨(i : ℕ) + 1, by omega⟩ from Fin.ext hs1, (h_out r hr0 hr1).2.1,
              singularStandardScaledGenMatrix_apply_of_not_mem _ _ _ _ _ _ ⟨hr0, hr1⟩]
            simp [show r ≠ ⟨(i : ℕ) + 1, by omega⟩ from fun e ↦ hr1 (congrArg Fin.val e)]
          · rw [singularStandardScaledGenMatrix_apply_of_not_mem _ _ _ _ _ _ ⟨hr0, hr1⟩]
            split_ifs with hrs
            · subst hrs; exact h_diag_outside i r hr0 hr1
            · exact h_offdiag_outside i r s hr0 hr1 hs0 hs1 hrs
  let g0 : Matrix.GeneralLinearGroup (Fin n) R := ρ' (SingularBraidGroup.tau idx0)
  let V : Matrix (Fin n) (Fin n) R := ((g0⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : _)
  have hTV : T idx0 * V = 1 := by
    change (g0 : Matrix (Fin n) (Fin n) R) *
      ((g0⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  let e2 : Fin n := ⟨2, by omega⟩
  have hu_inv : u0 * V e2 e2 = 1 := by
    have h22 := congrFun₂ hTV e2 e2
    rw [Matrix.mul_apply, Finset.sum_eq_single e2 _ (fun hm ↦ absurd (Finset.mem_univ _) hm)] at h22
    · simpa [u0, e2] using h22
    · intro x _ hx
      rw [hT_form idx0,
        singularStandardScaledGenMatrix_apply_of_not_mem _ _ _ _ _ idx0 (by simp [idx0, e2])]
      simp [Ne.symm hx]
  exact ⟨a, c, Units.mkOfMulEqOne u0 (V e2 e2) hu_inv, hT_form⟩

/-- **Theorem 13 (`n ≥ 3`, general scaled form)**: For `3 ≤ n`, any commutative ring `R`, any
unit `t : Rˣ` such that `t - 1` is regular in `R` (and `t + 1` is regular when `4 ≤ n`), and any
representation `ρ' : SB_n →* GL_n(R)` extending `standardBraidRep n t`, there exist `a, c ∈ R` and
`u ∈ Rˣ` such that `ρ'(τ_i)` equals `singularStandardScaledGenMatrix n t a c u i` for all `i`. -/
theorem singularBraidExtension_eq_of_three_le {n : ℕ} (hn : 3 ≤ n) {R : Type*} [CommRing R]
    (t : Rˣ) (ht : IsSMulRegular R ((t : R) - 1))
    (ht2 : 4 ≤ n → IsSMulRegular R ((t : R) + 1))
    {ρ' : SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R}
    (hext : IsSingularBraidExtension (standardBraidRep n t) ρ') :
    ∃ (a c : R) (u : Rˣ), ∀ i : Fin (n - 1),
      (ρ' (SingularBraidGroup.tau i) : Matrix (Fin n) (Fin n) R) =
        singularStandardScaledGenMatrix n (t : R) a c (u : R) i := by
  refine singularBraidExtension_eq_of_three_le_aux hn t ht hext fun hn4 ↦ ?_
  let T : Fin (n - 1) → Matrix (Fin n) (Fin n) R :=
    fun i ↦ (ρ' (SingularBraidGroup.tau i) : Matrix (Fin n) (Fin n) R)
  have ht2' : IsSMulRegular R ((t : R) + 1) := ht2 hn4
  have h6 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      standardGenMatrix n (t : R) i * standardGenMatrix n (t : R) j * T i =
        T j * (standardGenMatrix n (t : R) i * standardGenMatrix n (t : R) j) := by
    intro i j hij
    have hrel := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) R ↦
      (g : Matrix (Fin n) (Fin n) R))
      (congrArg ρ' (SingularBraidGroup.sigma_mul_sigma_mul_tau hij))
    simp only [T, map_mul, Units.val_mul, hext.apply_sigma i, hext.apply_sigma j,
      coe_standardBraidRep_sigma, mul_assoc] at hrel ⊢
    exact hrel
  have h7 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      standardGenMatrix n (t : R) j * standardGenMatrix n (t : R) i * T j =
        T i * (standardGenMatrix n (t : R) j * standardGenMatrix n (t : R) i) := by
    intro i j hij
    have hrel := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) R ↦
      (g : Matrix (Fin n) (Fin n) R))
      (congrArg ρ' (SingularBraidGroup.sigma_succ_mul_sigma_mul_tau hij))
    simp only [T, map_mul, Units.val_mul, hext.apply_sigma i, hext.apply_sigma j,
      coe_standardBraidRep_sigma, mul_assoc] at hrel ⊢
    exact hrel
  let i0 : Fin (n - 1) := ⟨0, by omega⟩
  let j0 : Fin (n - 1) := ⟨1, by omega⟩
  let P0 : Matrix (Fin n) (Fin n) R :=
    standardGenMatrix n (t : R) i0 * standardGenMatrix n (t : R) j0
  let Q0 : Matrix (Fin n) (Fin n) R :=
    standardGenMatrix n (t : R) j0 * standardGenMatrix n (t : R) i0
  have hP0_entry : ∀ a b : Fin n, P0 a b =
      (if (b : ℕ) = 0 then if a = ⟨1, by omega⟩ then 1 else 0
       else if (b : ℕ) = 1 then if a = ⟨2, by omega⟩ then 1 else 0
       else if (b : ℕ) = 2 then if a = ⟨0, by omega⟩ then (t : R) ^ 2 else 0
       else if a = b then 1 else 0) := by
    intro a b
    rw [entry_of_mulVec_single P0 b _
      (standardBraid_adj_mulVec_single n (t : R) (i := i0) (j := j0) rfl b)]
    by_cases hb0 : (b : ℕ) = 0
    · by_cases ha : a = ⟨1, by omega⟩ <;> simp [i0, hb0, ha]
    · by_cases hb1 : (b : ℕ) = 1
      · by_cases ha : a = ⟨2, by omega⟩ <;> simp [i0, hb1, ha]
      · by_cases hb2 : (b : ℕ) = 2
        · by_cases ha : a = ⟨0, by omega⟩ <;> simp [i0, hb2, ha]
        · by_cases ha : a = b <;> simp [i0, hb0, hb1, hb2, ha]
  have hQ0_mulVec : ∀ k : Fin n, Q0 *ᵥ Pi.single k 1 =
      if (k : ℕ) = 0 then Pi.single ⟨2, by omega⟩ 1
      else if (k : ℕ) = 1 then (t : R) • Pi.single ⟨0, by omega⟩ 1
      else if (k : ℕ) = 2 then (t : R) • Pi.single ⟨1, by omega⟩ 1
      else Pi.single k 1 := by
    intro k
    dsimp only [Q0]
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨k, hk_lt⟩ := k
    by_cases hk0 : k = 0
    · subst hk0
      rw [standardGenMatrix_mulVec_single_eval]; simp only [i0, ↓reduceIte]
      rw [standardGenMatrix_mulVec_single_eval]; simp [j0]
    · by_cases hk1 : k = 1
      · subst hk1
        rw [standardGenMatrix_mulVec_single_eval]; simp only [i0, one_ne_zero, ↓reduceIte]
        rw [Matrix.mulVec_smul, standardGenMatrix_mulVec_single_eval]; simp [j0]
      · by_cases hk2 : k = 2
        · subst hk2
          rw [standardGenMatrix_mulVec_single_eval]
          simp only [i0, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
          rw [standardGenMatrix_mulVec_single_eval]; simp [j0]
        · rw [standardGenMatrix_mulVec_single_eval]; simp only [i0, hk0, hk1, ↓reduceIte]
          rw [standardGenMatrix_mulVec_single_eval]; simp [j0, hk1, hk2]
  have hQ0_entry : ∀ a b : Fin n, Q0 a b =
      (if (b : ℕ) = 0 then if a = ⟨2, by omega⟩ then 1 else 0
       else if (b : ℕ) = 1 then if a = ⟨0, by omega⟩ then (t : R) else 0
       else if (b : ℕ) = 2 then if a = ⟨1, by omega⟩ then (t : R) else 0
       else if a = b then 1 else 0) := by
    intro a b
    rw [entry_of_mulVec_single Q0 b _ (hQ0_mulVec b)]
    by_cases hb0 : (b : ℕ) = 0
    · by_cases ha : a = ⟨2, by omega⟩ <;> simp [hb0, ha]
    · by_cases hb1 : (b : ℕ) = 1
      · by_cases ha : a = ⟨0, by omega⟩ <;> simp [hb1, ha]
      · by_cases hb2 : (b : ℕ) = 2
        · by_cases ha : a = ⟨1, by omega⟩ <;> simp [hb2, ha]
        · by_cases ha : a = b <;> simp [hb0, hb1, hb2, ha]
  have hP0_r0 : ∀ x : Fin n, P0 ⟨0, by omega⟩ x = if x = ⟨2, by omega⟩ then (t : R) ^ 2 else 0 :=
    fun x ↦ by
      rw [hP0_entry]
      by_cases hx2 : (x : ℕ) = 2
      · rw [show x = ⟨2, by omega⟩ from Fin.ext hx2]; simp
      · simp only [hx2, Fin.ext_iff]
        split_ifs at * <;> first | omega | rfl
  have hP0_c3 : ∀ x : Fin n, P0 x ⟨3, by omega⟩ = if x = ⟨3, by omega⟩ then 1 else 0 :=
    fun x ↦ by rw [hP0_entry]; simp
  have hP0_r3 : ∀ x : Fin n, P0 ⟨3, by omega⟩ x = if x = ⟨3, by omega⟩ then 1 else 0 :=
    fun x ↦ by
      rw [hP0_entry]
      by_cases hx3 : x = ⟨3, by omega⟩
      · subst hx3; simp
      · have hx3' : (⟨3, by omega⟩ : Fin n) ≠ x := Ne.symm hx3
        simp only [hx3, hx3', Fin.mk.injEq, OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero,
          Nat.succ_ne_self, ↓reduceIte]
        split_ifs <;> rfl
  have hP0_c2 : ∀ x : Fin n, P0 x ⟨2, by omega⟩ = if x = ⟨0, by omega⟩ then (t : R) ^ 2 else 0 :=
    fun x ↦ by rw [hP0_entry]; simp
  have hQ0_r2 : ∀ x : Fin n, Q0 ⟨2, by omega⟩ x = if x = ⟨0, by omega⟩ then 1 else 0 :=
    fun x ↦ by
      rw [hQ0_entry]
      by_cases hx0 : (x : ℕ) = 0
      · rw [show x = ⟨0, by omega⟩ from Fin.ext hx0]; simp
      · simp only [hx0, Fin.ext_iff]
        split_ifs <;> first | omega | rfl
  have hQ0_c3 : ∀ x : Fin n, Q0 x ⟨3, by omega⟩ = if x = ⟨3, by omega⟩ then 1 else 0 :=
    fun x ↦ by rw [hQ0_entry]; simp
  have hQ0_r3 : ∀ x : Fin n, Q0 ⟨3, by omega⟩ x = if x = ⟨3, by omega⟩ then 1 else 0 :=
    fun x ↦ by
      rw [hQ0_entry]
      by_cases hx3 : x = ⟨3, by omega⟩
      · subst hx3; simp
      · have hx3' : (⟨3, by omega⟩ : Fin n) ≠ x := Ne.symm hx3
        simp only [hx3, hx3', Fin.mk.injEq, OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero,
          Nat.succ_ne_self, ↓reduceIte]
        split_ifs <;> rfl
  have hQ0_c0 : ∀ x : Fin n, Q0 x ⟨0, by omega⟩ = if x = ⟨2, by omega⟩ then 1 else 0 :=
    fun x ↦ by rw [hQ0_entry]; simp
  have eq23_a : (t : R) ^ 2 * T i0 ⟨2, by omega⟩ ⟨3, by omega⟩ =
      T j0 ⟨0, by omega⟩ ⟨3, by omega⟩ := by
    have h := congrFun₂ (h6 (i := i0) (j := j0) rfl) ⟨0, by omega⟩ ⟨3, by omega⟩
    dsimp only [P0] at hP0_r0 hP0_c3
    simpa only [Matrix.mul_apply, hP0_r0, hP0_c3, ite_mul, mul_ite, zero_mul, mul_zero,
      one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h
  have eq23_b : T j0 ⟨0, by omega⟩ ⟨3, by omega⟩ =
      T i0 ⟨2, by omega⟩ ⟨3, by omega⟩ := by
    have h := congrFun₂ (h7 (i := i0) (j := j0) rfl) ⟨2, by omega⟩ ⟨3, by omega⟩
    dsimp only [Q0] at hQ0_r2 hQ0_c3
    simpa only [Matrix.mul_apply, hQ0_r2, hQ0_c3, ite_mul, mul_ite, zero_mul, mul_zero,
      one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h
  have eq32_a : T i0 ⟨3, by omega⟩ ⟨2, by omega⟩ =
      (t : R) ^ 2 * T j0 ⟨3, by omega⟩ ⟨0, by omega⟩ := by
    have h := congrFun₂ (h6 (i := i0) (j := j0) rfl) ⟨3, by omega⟩ ⟨2, by omega⟩
    dsimp only [P0] at hP0_r3 hP0_c2
    simpa only [Matrix.mul_apply, hP0_r3, hP0_c2, ite_mul, mul_ite, zero_mul, mul_zero,
      one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm] using h
  have eq32_b : T j0 ⟨3, by omega⟩ ⟨0, by omega⟩ =
      T i0 ⟨3, by omega⟩ ⟨2, by omega⟩ := by
    have h := congrFun₂ (h7 (i := i0) (j := j0) rfl) ⟨3, by omega⟩ ⟨0, by omega⟩
    dsimp only [Q0] at hQ0_r3 hQ0_c0
    simpa only [Matrix.mul_apply, hQ0_r3, hQ0_c0, ite_mul, mul_ite, zero_mul, mul_zero,
      one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h
  have h23 : T i0 ⟨2, by omega⟩ ⟨3, by omega⟩ = 0 := by
    have h1 : ((t : R) - 1) * (((t : R) + 1) * T i0 ⟨2, by omega⟩ ⟨3, by omega⟩) =
        ((t : R) - 1) * 0 := by
      linear_combination (norm := ring) eq23_a + eq23_b
    have h2 : ((t : R) + 1) * T i0 ⟨2, by omega⟩ ⟨3, by omega⟩ = ((t : R) + 1) * 0 := by
      simpa using ht h1
    exact ht2' h2
  have h32 : T i0 ⟨3, by omega⟩ ⟨2, by omega⟩ = 0 := by
    have h1 : ((t : R) - 1) * (((t : R) + 1) * T j0 ⟨3, by omega⟩ ⟨0, by omega⟩) =
        ((t : R) - 1) * 0 := by
      linear_combination (norm := ring) -(eq32_a + eq32_b)
    have h2 : ((t : R) + 1) * T j0 ⟨3, by omega⟩ ⟨0, by omega⟩ = ((t : R) + 1) * 0 := by
      simpa using ht h1
    have h3 : T j0 ⟨3, by omega⟩ ⟨0, by omega⟩ = 0 := ht2' h2
    rw [← eq32_b, h3]
  exact ⟨h23, h32⟩

private theorem isSMulRegular_laurentTUnit_sub_or_add (s : ℤ) (hs : s = -1 ∨ s = 1) :
    IsSMulRegular (LaurentPolynomial ℤ)
      ((laurentTUnit : LaurentPolynomial ℤ) + LaurentPolynomial.C s) := by
  intro x y hxy
  have hsub : ((laurentTUnit : LaurentPolynomial ℤ) + LaurentPolynomial.C s) * (x - y) = 0 := by
    linear_combination hxy
  have hne : (laurentTUnit : LaurentPolynomial ℤ) + LaurentPolynomial.C s ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff 1) h0
    have hzero : (0 : LaurentPolynomial ℤ).coeff 1 = 0 := rfl
    have hone : (1 : LaurentPolynomial ℤ).coeff 1 = 0 := Finsupp.single_eq_of_ne (by decide)
    rw [coe_laurentTUnit, hzero] at hc
    rcases hs with rfl | rfl <;> simp [hone] at hc
  rcases mul_eq_zero.mp hsub with h | h
  · exact absurd h hne
  · exact sub_eq_zero.mp h

private theorem isSMulRegular_laurentTUnit_sub_one :
    IsSMulRegular (LaurentPolynomial ℤ) ((laurentTUnit : LaurentPolynomial ℤ) - 1) := by
  simpa [sub_eq_add_neg] using isSMulRegular_laurentTUnit_sub_or_add (-1) (Or.inl rfl)

private theorem isSMulRegular_laurentTUnit_add_one :
    IsSMulRegular (LaurentPolynomial ℤ) ((laurentTUnit : LaurentPolynomial ℤ) + 1) := by
  simpa using isSMulRegular_laurentTUnit_sub_or_add 1 (Or.inr rfl)

/-- Specialization of Theorem 13 (`n ≥ 3`, general scaled form) to `R = ℤ[t^{± 1}]`
(`LaurentPolynomial ℤ`). -/
theorem singularBraidExtensionLaurent_eq_of_three_le {n : ℕ} (hn : 3 ≤ n)
    {ρ' : SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) (LaurentPolynomial ℤ)}
    (hext : IsSingularBraidExtension (standardBraidRepLaurent n) ρ') :
    ∃ (a c : LaurentPolynomial ℤ) (u : (LaurentPolynomial ℤ)ˣ), ∀ i : Fin (n - 1),
      (ρ' (SingularBraidGroup.tau i) : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) =
        singularStandardScaledGenMatrix n (laurentTUnit : LaurentPolynomial ℤ) a c (u : _) i := by
  rw [standardBraidRepLaurent_def] at hext
  exact singularBraidExtension_eq_of_three_le hn laurentTUnit isSMulRegular_laurentTUnit_sub_one
    (fun _ ↦ isSMulRegular_laurentTUnit_add_one) hext

/-- **Theorem 13 (`n ≥ 3`, local form)**: If `ρ' : SB_n →* GL_n(R)` (`3 ≤ n`) extends
`standardBraidRep n t` (with `t - 1` regular) and is local (`IsLocalSingularBraidRep ρ'`), then
the outer diagonal scalar `u` equals `1`, so `ρ'(τ_i) = singularStandardGenMatrix n t a c i`
for all `i`. -/
theorem singularBraidExtension_local_eq_of_three_le {n : ℕ} (hn : 3 ≤ n) {R : Type*} [CommRing R]
    (t : Rˣ) (ht : IsSMulRegular R ((t : R) - 1))
    {ρ' : SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R}
    (hext : IsSingularBraidExtension (standardBraidRep n t) ρ')
    (hloc : IsLocalSingularBraidRep ρ') :
    ∃ a c : R, ∀ i : Fin (n - 1),
      (ρ' (SingularBraidGroup.tau i) : Matrix (Fin n) (Fin n) R) =
        singularStandardGenMatrix n (t : R) a c i := by
  rw [isLocalSingularBraidRep_iff] at hloc
  obtain ⟨k, hk, hn', M, N, hMN⟩ := hloc
  have hk2 : k = 2 := by omega
  subst hk2
  let i0 : Fin (n - 1) := ⟨0, by omega⟩
  obtain ⟨a, c, u, hu⟩ := singularBraidExtension_eq_of_three_le_aux hn t ht hext fun hn4 ↦ by
    have h0 := (hMN i0).2
    rw [generalLocalBlockMatrix_two_eq_localBlockMatrix] at h0
    have h23 := congrFun₂ h0 ⟨2, by omega⟩ ⟨3, by omega⟩
    have h32 := congrFun₂ h0 ⟨3, by omega⟩ ⟨2, by omega⟩
    rw [localBlockMatrix_apply_of_not_mem _ _ _ _ (by simp [i0])] at h23 h32
    simp only [Fin.ext_iff, show 2 ≠ 3 by omega, show 3 ≠ 2 by omega, ↓reduceIte] at h23 h32
    exact ⟨h23, h32⟩
  let e2 : Fin n := ⟨2, by omega⟩
  have h0 := (hu i0).symm.trans (hMN i0).2
  have h22 := congrFun₂ h0 e2 e2
  rw [singularStandardScaledGenMatrix_apply_of_not_mem _ _ _ _ _ i0 (by simp [e2, i0]),
    generalLocalBlockMatrix_two_eq_localBlockMatrix,
    localBlockMatrix_apply_of_not_mem _ _ _ _ (by simp [e2, i0])] at h22
  simp only [↓reduceIte] at h22
  refine ⟨a, c, fun i ↦ ?_⟩
  rw [hu i, h22, singularStandardScaledGenMatrix_one]

/-- Counterexample for `n ≥ 3` without outer-strand locality: for every `n ≥ 3`, setting
`a = 1`, `c = 0`, `u = -1` yields a representation `SB_n →* GL_n(ℤ[t^{± 1}])` extending
`standardBraidRepLaurent n` whose singular generators `τ_i` do not lie in the unscaled
two-parameter family `singularStandardGenMatrix`. -/
theorem exists_singularBraidExtensionLaurent_ne_unscaled {n : ℕ} (hn : 3 ≤ n) :
    ∃ ρ' : SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) (LaurentPolynomial ℤ),
      IsSingularBraidExtension (standardBraidRepLaurent n) ρ' ∧
        ¬ ∃ a c : LaurentPolynomial ℤ, ∀ i : Fin (n - 1),
          (ρ' (SingularBraidGroup.tau i) : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) =
            singularStandardGenMatrix n (laurentTUnit : LaurentPolynomial ℤ) a c i := by
  have hdet : IsUnit ((1 : LaurentPolynomial ℤ) ^ 2 -
      (laurentTUnit : LaurentPolynomial ℤ) * (0 : LaurentPolynomial ℤ) ^ 2) := by
    simp
  rw [standardBraidRepLaurent_def]
  refine ⟨singularStandardScaledBraidRep n laurentTUnit 1 0 (-1) hdet,
    isSingularBraidExtension_singularStandardScaledBraidRep n laurentTUnit 1 0 (-1) hdet, ?_⟩
  rintro ⟨a, c, h⟩
  let i0 : Fin (n - 1) := ⟨0, by omega⟩
  let e2 : Fin n := ⟨2, by omega⟩
  have h0 := h i0
  rw [coe_singularStandardScaledBraidRep_tau] at h0
  have h22 := congrFun₂ h0 e2 e2
  rw [singularStandardScaledGenMatrix_apply_of_not_mem _ _ _ _ _ i0 (by simp [e2, i0]),
    singularStandardGenMatrix_def,
    localBlockMatrix_apply_of_not_mem _ _ _ _ (by simp [e2, i0])] at h22
  simp only [↓reduceIte, Units.val_neg, Units.val_one] at h22
  have hc0 := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff 0) h22
  simp at hc0

end Papers.arxiv_2504_09256
