module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingzeng Wu, Xiangshuai Dong, Huazhong Lü,
   "Brualdi-Goldwasser-Michael problem for maximum permanents of {\rm(0,1)}-matrices",
   arXiv:2502.12787, https://arxiv.org/abs/2502.12787. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatchingEnumeration.BregmanEquality
public import Papers.arxiv_2502_12787.Defs

/-!
# Elementary Upper Bound for `μ(8, 40)`

This module proves that every `8 × 8` `(0, 1)`-matrix `A ∈ U(8, 40)` (equivalently, with `24`
entries equal to `1`) satisfies `A.permanent ≤ 106`, and hence `maxPerm 8 40 ≤ 106`. The proof
combines the balanced Brégman inequality with small-order Laplace expansion and requires no
exhaustive case search. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_12787

open Finset Matrix

/-! ### Balanced Brégman bounds and numeric permanent table -/

private lemma zero_or_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ} (hM : IsZeroOneMatrix M)
    (i j : Fin n) : M i j = 0 ∨ M i j = 1 :=
  (isZeroOneMatrix_iff M).mp hM i j

private lemma bregmanWeight_pow {d : ℕ} (hd : 0 < d) :
    Real.bregmanWeight d ^ d = (d.factorial : ℝ) := by
  rw [Real.bregmanWeight_of_pos hd, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have hmul : (1 / (d : ℝ)) * (d : ℝ) = 1 := by field_simp
  rw [hmul, Real.rpow_one]

private lemma bregmanWeight_le_succ (k : ℕ) :
    Real.bregmanWeight k ≤ Real.bregmanWeight (k + 1) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [Real.bregmanWeight_zero, Real.bregmanWeight_one]; norm_num
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    refine le_of_pow_le_pow_left₀ (by positivity : k * (k + 1) ≠ 0)
      (Real.bregmanWeight_nonneg _) ?_
    rw [pow_mul, bregmanWeight_pow hk, mul_comm, pow_mul, bregmanWeight_pow (Nat.succ_pos k)]
    exact_mod_cast show k.factorial ^ (k + 1) ≤ (k + 1).factorial ^ k by
      rw [pow_succ, Nat.factorial_succ, mul_pow, mul_comm ((k + 1) ^ k)]
      exact Nat.mul_le_mul_left _
        ((Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left (Nat.le_succ k) k))

private lemma prod_bregmanWeight_le_balanced_of_le {m k s : ℕ} (hm : 0 < m) (hk : 1 ≤ k)
    (r : Fin m → ℕ) (hr : ∀ i, 0 < r i) (hs : ∑ i, r i ≤ s)
    (hlo : k * m ≤ s) (hhi : s ≤ (k + 1) * m) :
    ∏ i, Real.bregmanWeight (r i) ≤
      Real.bregmanWeight (k + 1) ^ (s - k * m) *
        Real.bregmanWeight k ^ ((k + 1) * m - s) := by
  generalize hd : s - ∑ i, r i = d
  induction d generalizing r with
  | zero =>
    have hsum : ∑ i, r i = s := by omega
    simpa [hsum] using Real.prod_bregmanWeight_le_balanced r hk hr
      (by simpa [hsum] using hlo) (by simpa [hsum] using hhi)
  | succ d ih =>
    let i₀ : Fin m := ⟨0, hm⟩
    let r' : Fin m → ℕ := Function.update r i₀ (r i₀ + 1)
    have hr' : ∀ i, 0 < r' i := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simp [r']
      · simp [r', hi, hr i]
    have hsum' : ∑ i, r' i = (∑ i, r i) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ r (Finset.mem_univ i₀)]
      have heq : ∑ x ∈ Finset.univ.erase i₀, r' x = ∑ x ∈ Finset.univ.erase i₀, r x :=
        Finset.sum_congr rfl fun x hx ↦ by simp [r', Finset.ne_of_mem_erase hx]
      rw [heq]; simp [r']; omega
    have hprod : ∏ i, Real.bregmanWeight (r i) ≤ ∏ i, Real.bregmanWeight (r' i) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      have heq : ∏ x ∈ Finset.univ.erase i₀, Real.bregmanWeight (r' x) =
          ∏ x ∈ Finset.univ.erase i₀, Real.bregmanWeight (r x) :=
        Finset.prod_congr rfl fun x hx ↦ by simp [r', Finset.ne_of_mem_erase hx]
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by simpa [r'] using bregmanWeight_le_succ (r i₀))
        (Finset.prod_nonneg fun _ _ ↦ Real.bregmanWeight_nonneg _)
    exact hprod.trans (ih r' hr' (by omega) (by omega))

private lemma permanent_le_balanced_bregman {m k s : ℕ} (hm : 0 < m) (hk : 1 ≤ k)
    {M : Matrix (Fin m) (Fin m) ℕ} (hM : IsZeroOneMatrix M) (hs : oneCount M ≤ s)
    (hlo : k * m ≤ s) (hhi : s ≤ (k + 1) * m) :
    (M.permanent : ℝ) ≤
      Real.bregmanWeight (k + 1) ^ (s - k * m) *
        Real.bregmanWeight k ^ ((k + 1) * m - s) := by
  have hbreg := Matrix.nat_permanent_le_prod_bregmanWeight_rowSupportCard (zero_or_one hM)
  by_cases hpos : ∀ i, 0 < M.rowSupportCard i
  · rw [oneCount_eq_sum_rowSupportCard hM] at hs
    exact hbreg.trans (prod_bregmanWeight_le_balanced_of_le hm hk _ hpos hs hlo hhi)
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    have hzero : ∏ j : Fin m, Real.bregmanWeight (M.rowSupportCard j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.eq_zero_of_le_zero hi])
    rw [hzero] at hbreg
    exact hbreg.trans (mul_nonneg (pow_nonneg (Real.bregmanWeight_nonneg _) _)
      (pow_nonneg (Real.bregmanWeight_nonneg _) _))

private lemma nat_le_of_pow_lt {a : ℕ} {x : ℝ} {d B : ℕ}
    (hx : (a : ℝ) ≤ x) (hpow : x ^ d < ((B + 1 : ℕ) : ℝ) ^ d) : a ≤ B := by
  by_contra h
  have h1 : ((B + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show B + 1 ≤ a by omega)
  have h2 : ((B + 1 : ℕ) : ℝ) ^ d ≤ x ^ d :=
    pow_le_pow_left₀ (by positivity) (h1.trans hx) d
  linarith

private lemma perm_le_breg2 {m : ℕ} (s B : ℕ) {M : Matrix (Fin m) (Fin m) ℕ}
    (hM : IsZeroOneMatrix M) (hs : oneCount M ≤ s)
    (hm : 0 < m := by decide) (hlo : 2 * m ≤ s := by decide) (hhi : s ≤ 3 * m := by decide)
    (hnum : 6 ^ (2 * (s - 2 * m)) * 2 ^ (3 * (3 * m - s)) < (B + 1) ^ 6 := by norm_num) :
    M.permanent ≤ B := by
  have hb := permanent_le_balanced_bregman hm (k := 2) (by decide) hM hs hlo hhi
  refine nat_le_of_pow_lt (d := 6) hb ?_
  have h3 : (Real.bregmanWeight 3 ^ (s - 2 * m)) ^ 6 = (6 : ℝ) ^ (2 * (s - 2 * m)) := by
    rw [← pow_mul, show (s - 2 * m) * 6 = 3 * (2 * (s - 2 * m)) by ring, pow_mul,
      bregmanWeight_pow (d := 3) (by decide)]
    norm_num
  have h2 : (Real.bregmanWeight 2 ^ (3 * m - s)) ^ 6 = (2 : ℝ) ^ (3 * (3 * m - s)) := by
    rw [← pow_mul, show (3 * m - s) * 6 = 2 * (3 * (3 * m - s)) by ring, pow_mul,
      bregmanWeight_pow (d := 2) (by decide)]
    norm_num
  rw [mul_pow, h3, h2]
  exact_mod_cast hnum

/-! ### Minor one-counts and small-support Laplace expansion -/

private lemma isZeroOneMatrix_submatrix_succAbove {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ} (hM : IsZeroOneMatrix M)
    (i j : Fin (n + 1)) : IsZeroOneMatrix (M.submatrix i.succAbove j.succAbove) :=
  (isZeroOneMatrix_iff _).mpr fun r c ↦ zero_or_one hM (i.succAbove r) (j.succAbove c)

private lemma rowSupportCard_submatrix_le {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) (i j : Fin (n + 1)) (r : Fin n) :
    (M.submatrix i.succAbove j.succAbove).rowSupportCard r ≤ M.rowSupportCard (i.succAbove r) := by
  rw [rowSupportCard_submatrix_succAbove]; exact Nat.sub_le _ _

private lemma colSupportCard_submatrix_le {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) (i j : Fin (n + 1)) (c : Fin n) :
    (M.submatrix i.succAbove j.succAbove).colSupportCard c ≤ M.colSupportCard (j.succAbove c) := by
  rw [colSupportCard_submatrix_succAbove]; exact Nat.sub_le _ _

private lemma oneCount_submatrix_succAbove_of_eq_one {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ} (hM : IsZeroOneMatrix M)
    {i j : Fin (n + 1)} (hij : M i j = 1) :
    oneCount (M.submatrix i.succAbove j.succAbove) + M.rowSupportCard i + M.colSupportCard j =
      oneCount M + 1 := by
  have hsub := isZeroOneMatrix_submatrix_succAbove hM i j
  rw [oneCount_eq_sum_rowSupportCard hsub, oneCount_eq_sum_rowSupportCard hM,
    Fin.sum_univ_succAbove _ i]
  have hcol : M.colSupportCard j =
      1 + ∑ r : Fin n, (if M (i.succAbove r) j = 0 then 0 else 1) := by
    rw [Matrix.colSupportCard_eq_card_filter, Finset.card_eq_sum_ones, Finset.sum_filter,
      Fin.sum_univ_succAbove _ i]
    congr 1
    · simp [hij]
    · exact Finset.sum_congr rfl fun r _ ↦ by by_cases h0 : M (i.succAbove r) j = 0 <;> simp [h0]
  have hrow_sum :
      ∑ r : Fin n, (M.submatrix i.succAbove j.succAbove).rowSupportCard r +
        ∑ r : Fin n, (if M (i.succAbove r) j = 0 then 0 else 1) =
      ∑ r : Fin n, M.rowSupportCard (i.succAbove r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [rowSupportCard_submatrix_succAbove]
    by_cases h0 : M (i.succAbove r) j = 0
    · simp [h0]
    · have hpos : 1 ≤ M.rowSupportCard (i.succAbove r) := by
        rw [Matrix.rowSupportCard_eq_card_filter]
        exact Finset.card_pos.mpr ⟨j, by simp [h0]⟩
      simp [h0]; omega
  omega

private lemma permanent_eq_sum_col_filter {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ} (hM : IsZeroOneMatrix M) (j : Fin (n + 1)) :
    M.permanent =
      ∑ i ∈ Finset.univ.filter (fun i ↦ M i j = 1),
        (M.submatrix i.succAbove j.succAbove).permanent := by
  rw [← Matrix.permanent_transpose M, permanent_eq_sum_row_filter hM.transpose j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Matrix.permanent_transpose]; simp [Matrix.transpose_submatrix]

private lemma card_filter_row_eq_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : IsZeroOneMatrix M) (i : Fin n) :
    (Finset.univ.filter fun j ↦ M i j = 1).card = M.rowSupportCard i := by
  rw [Matrix.rowSupportCard_eq_card_filter]
  congr 1; ext j
  simp only [mem_filter, mem_univ, true_and]
  rcases zero_or_one hM i j with h | h <;> simp [h]

private lemma card_filter_col_eq_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : IsZeroOneMatrix M) (j : Fin n) :
    (Finset.univ.filter fun i ↦ M i j = 1).card = M.colSupportCard j := by
  rw [Matrix.colSupportCard_eq_card_filter]
  congr 1; ext i
  simp only [mem_filter, mem_univ, true_and]
  rcases zero_or_one hM i j with h | h <;> simp [h]

private lemma exists_row_eq_one_of_rowSupportCard_eq_one {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ} (hM : IsZeroOneMatrix M)
    {i : Fin (n + 1)} (hi : M.rowSupportCard i = 1) :
    ∃ j : Fin (n + 1), M i j = 1 ∧ (∀ j', M i j' = 1 → j' = j) ∧
      M.permanent = (M.submatrix i.succAbove j.succAbove).permanent := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (by rw [card_filter_row_eq_one hM, hi])
  have hmem : ∀ j', M i j' = 1 ↔ j' = j := fun j' ↦ by simpa using Finset.ext_iff.mp hj j'
  refine ⟨j, (hmem j).mpr rfl, fun j' h ↦ (hmem j').mp h, ?_⟩
  rw [permanent_eq_sum_row_filter hM i, hj, Finset.sum_singleton]

private lemma exists_col_eq_one_of_colSupportCard_eq_one {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ} (hM : IsZeroOneMatrix M)
    {j : Fin (n + 1)} (hj : M.colSupportCard j = 1) :
    ∃ i : Fin (n + 1), M i j = 1 ∧ (∀ i', M i' j = 1 → i' = i) ∧
      M.permanent = (M.submatrix i.succAbove j.succAbove).permanent := by
  obtain ⟨i, hij, huniq, hperm⟩ := exists_row_eq_one_of_rowSupportCard_eq_one hM.transpose
    (by simpa [Matrix.rowSupportCard_transpose] using hj)
  refine ⟨i, hij, huniq, ?_⟩
  rw [← Matrix.permanent_transpose M, hperm, ← Matrix.permanent_transpose]
  simp [Matrix.transpose_submatrix]

private lemma exists_row_eq_one_of_rowSupportCard_eq_two {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ} (hM : IsZeroOneMatrix M)
    {i : Fin (n + 1)} (hi : M.rowSupportCard i = 2) :
    ∃ j₁ j₂ : Fin (n + 1), j₁ ≠ j₂ ∧ M i j₁ = 1 ∧ M i j₂ = 1 ∧
      (∀ j, M i j = 1 ↔ j = j₁ ∨ j = j₂) ∧
      M.permanent = (M.submatrix i.succAbove j₁.succAbove).permanent +
        (M.submatrix i.succAbove j₂.succAbove).permanent := by
  obtain ⟨j₁, j₂, hne, hset⟩ := Finset.card_eq_two.mp (by rw [card_filter_row_eq_one hM, hi])
  have hmem : ∀ j, M i j = 1 ↔ j = j₁ ∨ j = j₂ := fun j ↦ by
    simpa using Finset.ext_iff.mp hset j
  refine ⟨j₁, j₂, hne, (hmem j₁).mpr (Or.inl rfl), (hmem j₂).mpr (Or.inr rfl), hmem, ?_⟩
  rw [permanent_eq_sum_row_filter hM i, hset, Finset.sum_pair hne]

private lemma exists_col_eq_one_of_colSupportCard_eq_two {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ} (hM : IsZeroOneMatrix M)
    {j : Fin (n + 1)} (hj : M.colSupportCard j = 2) :
    ∃ i₁ i₂ : Fin (n + 1), i₁ ≠ i₂ ∧ M i₁ j = 1 ∧ M i₂ j = 1 ∧
      (∀ i, M i j = 1 ↔ i = i₁ ∨ i = i₂) ∧
      M.permanent = (M.submatrix i₁.succAbove j.succAbove).permanent +
        (M.submatrix i₂.succAbove j.succAbove).permanent := by
  obtain ⟨i₁, i₂, hne, h1, h2, hmem, hperm⟩ :=
    exists_row_eq_one_of_rowSupportCard_eq_two hM.transpose
      (by simpa [Matrix.rowSupportCard_transpose] using hj)
  refine ⟨i₁, i₂, hne, h1, h2, hmem, ?_⟩
  rw [← Matrix.permanent_transpose M, hperm]
  congr 1 <;> rw [← Matrix.permanent_transpose] <;> simp [Matrix.transpose_submatrix]

private lemma exists_succAbove_eq_of_ne {n : ℕ} {a b : Fin (n + 1)} (h : a ≠ b) :
    ∃ b' : Fin n, a.succAbove b' = b := by
  rcases Fin.eq_self_or_eq_succAbove a b with rfl | ⟨b', hb'⟩
  · exact absurd rfl h
  · exact ⟨b', hb'.symm⟩

private lemma entry_eq_zero_of_ne_pair {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : IsZeroOneMatrix M) {i j a b : Fin n}
    (hmem : ∀ c, M i c = 1 ↔ c = a ∨ c = b) (ha : j ≠ a) (hb : j ≠ b) : M i j = 0 := by
  rcases zero_or_one hM i j with h | h
  · exact h
  · rcases (hmem j).mp h with h' | h'
    · exact absurd h' ha
    · exact absurd h' hb

private lemma eq_const_of_le_of_sum_eq {n c : ℕ} (f : Fin n → ℕ)
    (hle : ∀ i, f i ≤ c) (hsum : ∑ i, f i = n * c) : ∀ i, f i = c := by
  intro i; by_contra hne
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun j _ ↦ hle j)
    ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hne⟩
  simp at hlt; omega

private lemma eq_const_of_ge_of_sum_eq {n c : ℕ} (f : Fin n → ℕ)
    (hge : ∀ i, c ≤ f i) (hsum : ∑ i, f i = n * c) : ∀ i, f i = c := by
  intro i; by_contra hne
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun j _ ↦ hge j)
    ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hge i) (Ne.symm hne)⟩
  simp at hlt; omega

private lemma exists_row_eq_two_of_two_or_three {n : ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (hM : IsZeroOneMatrix M) (hr : ∀ r, M.rowSupportCard r = 2 ∨ M.rowSupportCard r = 3)
    (hlt : oneCount M < 3 * n) : ∃ r, M.rowSupportCard r = 2 := by
  by_contra hall; push Not at hall
  have h3 : ∀ r, M.rowSupportCard r = 3 := fun r ↦ (hr r).resolve_left (hall r)
  have hsum := oneCount_eq_sum_rowSupportCard hM
  simp [h3] at hsum; omega

/-! ### Small-order structural permanent bounds -/

private lemma perm_4x4_2233_le_5 {M : Matrix (Fin 4) (Fin 4) ℕ}
    (hM : IsZeroOneMatrix M) (h1 : oneCount M = 10)
    (hc : ∀ c, 2 ≤ M.colSupportCard c) (hr2 : ∃ r, M.rowSupportCard r = 2) :
    M.permanent ≤ 5 := by
  obtain ⟨r, hr⟩ := hr2
  obtain ⟨c₁, c₂, hne, h11, h12, _, hperm⟩ :=
    exists_row_eq_one_of_rowSupportCard_eq_two hM hr
  have hc1 := hc c₁; have hc2 := hc c₂
  have hM1 := isZeroOneMatrix_submatrix_succAbove hM r c₁
  have hM2 := isZeroOneMatrix_submatrix_succAbove hM r c₂
  have ho1 := oneCount_submatrix_succAbove_of_eq_one hM h11
  have ho2 := oneCount_submatrix_succAbove_of_eq_one hM h12
  rw [hperm]
  by_cases h31 : 3 ≤ M.colSupportCard c₁
  · have := perm_le_breg2 6 2 hM1 (by omega)
    have := perm_le_breg2 7 3 hM2 (by omega); omega
  · by_cases h32 : 3 ≤ M.colSupportCard c₂
    · have := perm_le_breg2 7 3 hM1 (by omega)
      have := perm_le_breg2 6 2 hM2 (by omega); omega
    · have aux : ∀ a b : Fin 4, a ≠ b → M r b = 1 → M.colSupportCard b = 2 →
          (M.submatrix r.succAbove a.succAbove).permanent ≤ 2 := by
        intro a b hab hrb hcb
        obtain ⟨b', hb'⟩ := exists_succAbove_eq_of_ne hab
        have hcol1 : (M.submatrix r.succAbove a.succAbove).colSupportCard b' = 1 := by
          rw [colSupportCard_submatrix_succAbove, hb', hcb, hrb]; rfl
        obtain ⟨r', _, _, hp⟩ := exists_col_eq_one_of_colSupportCard_eq_one
          (isZeroOneMatrix_submatrix_succAbove hM r a) hcol1
        rw [hp]
        exact permanent_le_factorial_of_isZeroOne
          (isZeroOneMatrix_submatrix_succAbove
            (isZeroOneMatrix_submatrix_succAbove hM r a) r' b')
      have := aux c₁ c₂ hne h12 (by omega)
      have := aux c₂ c₁ hne.symm h11 (by omega); omega

private lemma perm_4x4_3reg_le_9 {M : Matrix (Fin 4) (Fin 4) ℕ}
    (hM : IsZeroOneMatrix M)
    (hr : ∀ r, M.rowSupportCard r = 3) (hc : ∀ c, M.colSupportCard c = 3) :
    M.permanent ≤ 9 := by
  have h1 : oneCount M = 12 := by rw [oneCount_eq_sum_rowSupportCard hM]; simp [hr]
  rw [permanent_eq_sum_row_filter hM 0]
  calc ∑ j ∈ Finset.univ.filter (fun j ↦ M 0 j = 1),
          (M.submatrix (0 : Fin 4).succAbove j.succAbove).permanent
      ≤ ∑ _j ∈ Finset.univ.filter (fun j ↦ M 0 j = 1), 3 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have ho := oneCount_submatrix_succAbove_of_eq_one hM (Finset.mem_filter.mp hj).2
        rw [hr 0, hc j, h1] at ho
        exact perm_le_breg2 7 3 (isZeroOneMatrix_submatrix_succAbove hM 0 j) (by omega)
    _ = 9 := by rw [Finset.sum_const, smul_eq_mul, card_filter_row_eq_one hM, hr 0]

private lemma perm_5x5_3reg_le_15 {M : Matrix (Fin 5) (Fin 5) ℕ}
    (hM : IsZeroOneMatrix M)
    (hr : ∀ r, M.rowSupportCard r = 3) (hc : ∀ c, M.colSupportCard c = 3) :
    M.permanent ≤ 15 := by
  have h1 : oneCount M = 15 := by rw [oneCount_eq_sum_rowSupportCard hM]; simp [hr]
  rw [permanent_eq_sum_row_filter hM 0]
  calc ∑ j ∈ Finset.univ.filter (fun j ↦ M 0 j = 1),
          (M.submatrix (0 : Fin 5).succAbove j.succAbove).permanent
      ≤ ∑ _j ∈ Finset.univ.filter (fun j ↦ M 0 j = 1), 5 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hsub := isZeroOneMatrix_submatrix_succAbove hM 0 j
        have ho := oneCount_submatrix_succAbove_of_eq_one hM (Finset.mem_filter.mp hj).2
        rw [hr 0, hc j, h1] at ho
        have hcol2 : ∀ c, 2 ≤ (M.submatrix (0 : Fin 5).succAbove j.succAbove).colSupportCard c :=
          fun c ↦ by rw [colSupportCard_submatrix_succAbove, hc]; split_ifs <;> omega
        have hrow23 : ∀ r, (M.submatrix (0 : Fin 5).succAbove j.succAbove).rowSupportCard r = 2 ∨
            (M.submatrix (0 : Fin 5).succAbove j.succAbove).rowSupportCard r = 3 :=
          fun r ↦ by rw [rowSupportCard_submatrix_succAbove, hr]; split_ifs <;> omega
        exact perm_4x4_2233_le_5 hsub (by omega) hcol2
          (exists_row_eq_two_of_two_or_three hsub hrow23 (by omega))
    _ = 15 := by rw [Finset.sum_const, smul_eq_mul, card_filter_row_eq_one hM, hr 0]

private lemma perm_submatrix_of_col2_col2 {n B : ℕ}
    {M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℕ}
    (hM : IsZeroOneMatrix M) (h1 : oneCount M = 3 * n + 4)
    (hr3 : ∀ i, M.rowSupportCard i ≤ 3) (hc3 : ∀ j, M.colSupportCard j ≤ 3)
    {r a b : Fin (n + 2)} (hab : a ≠ b) (hrr : M.rowSupportCard r = 2)
    (hra : M r a = 1) (hrb : M r b = 1)
    (hca : M.colSupportCard a = 2) (hcb : M.colSupportCard b = 2)
    (hlo : ∀ N : Matrix (Fin n) (Fin n) ℕ, IsZeroOneMatrix N →
      oneCount N ≤ 3 * n - 1 → N.permanent ≤ B)
    (hreg : ∀ N : Matrix (Fin n) (Fin n) ℕ, IsZeroOneMatrix N →
      (∀ i, N.rowSupportCard i = 3) → (∀ j, N.colSupportCard j = 3) → N.permanent ≤ B) :
    (M.submatrix r.succAbove a.succAbove).permanent ≤ B := by
  set M₁ := M.submatrix r.succAbove a.succAbove
  have hM₁ : IsZeroOneMatrix M₁ := isZeroOneMatrix_submatrix_succAbove hM r a
  have ho1 : oneCount M₁ = 3 * n + 1 := by
    have := oneCount_submatrix_succAbove_of_eq_one hM hra
    change oneCount M₁ + M.rowSupportCard r + M.colSupportCard a = oneCount M + 1 at this
    omega
  obtain ⟨b', hb'⟩ := exists_succAbove_eq_of_ne hab
  have hcol1 : M₁.colSupportCard b' = 1 := by
    rw [colSupportCard_submatrix_succAbove, hb', hcb, hrb]; rfl
  obtain ⟨r', hr'1, _, hp⟩ := exists_col_eq_one_of_colSupportCard_eq_one hM₁ hcol1
  set M₂ := M₁.submatrix r'.succAbove b'.succAbove
  have hM₂ : IsZeroOneMatrix M₂ := isZeroOneMatrix_submatrix_succAbove hM₁ r' b'
  have ho2 : oneCount M₂ + M₁.rowSupportCard r' + M₁.colSupportCard b' = oneCount M₁ + 1 :=
    oneCount_submatrix_succAbove_of_eq_one hM₁ hr'1
  rw [hp]
  by_cases hrow2 : 2 ≤ M₁.rowSupportCard r'
  · exact hlo M₂ hM₂ (by omega)
  · have hrow_pos : 1 ≤ M₁.rowSupportCard r' := by
      rw [Matrix.rowSupportCard_eq_card_filter]
      exact Finset.card_pos.mpr ⟨b', by simp [hr'1]⟩
    have ho2_eq : oneCount M₂ = 3 * n := by omega
    have hrow_le3 : ∀ i : Fin n, M₂.rowSupportCard i ≤ 3 := fun i ↦
      (rowSupportCard_submatrix_le M₁ r' b' i).trans
        ((rowSupportCard_submatrix_le M r a (r'.succAbove i)).trans (hr3 _))
    have hcol_le3 : ∀ j : Fin n, M₂.colSupportCard j ≤ 3 := fun j ↦
      (colSupportCard_submatrix_le M₁ r' b' j).trans
        ((colSupportCard_submatrix_le M r a (b'.succAbove j)).trans (hc3 _))
    exact hreg M₂ hM₂
      (eq_const_of_le_of_sum_eq _ hrow_le3
        (by rw [← oneCount_eq_sum_rowSupportCard hM₂, ho2_eq, mul_comm]))
      (eq_const_of_le_of_sum_eq _ hcol_le3
        (by rw [← oneCount_eq_sum_colSupportCard hM₂, ho2_eq, mul_comm]))

private lemma perm_6x6_223333_le_18 {M : Matrix (Fin 6) (Fin 6) ℕ}
    (hM : IsZeroOneMatrix M) (h1 : oneCount M = 16)
    (hr : ∀ r, M.rowSupportCard r = 2 ∨ M.rowSupportCard r = 3)
    (hc : ∀ c, M.colSupportCard c = 2 ∨ M.colSupportCard c = 3) :
    M.permanent ≤ 18 := by
  obtain ⟨r, hrr⟩ := exists_row_eq_two_of_two_or_three hM hr (by omega)
  obtain ⟨c₁, c₂, hne, h11, h12, hmemr, hperm⟩ :=
    exists_row_eq_one_of_rowSupportCard_eq_two hM hrr
  have hr3 : ∀ i, M.rowSupportCard i ≤ 3 := fun i ↦ by rcases hr i with h | h <;> omega
  have hc3 : ∀ j, M.colSupportCard j ≤ 3 := fun j ↦ by rcases hc j with h | h <;> omega
  have h23 : ∀ a b : Fin 6, a ≠ b → M r a = 1 → M r b = 1 →
      (∀ c, M r c = 1 ↔ c = a ∨ c = b) →
      M.colSupportCard a = 2 → M.colSupportCard b = 3 →
      (M.submatrix r.succAbove a.succAbove).permanent +
        (M.submatrix r.succAbove b.succAbove).permanent ≤ 18 := by
    intro a b hab hra hrb hmem hca hcb
    set M₁ := M.submatrix r.succAbove a.succAbove
    set M₂ := M.submatrix r.succAbove b.succAbove
    have hM₁ : IsZeroOneMatrix M₁ := isZeroOneMatrix_submatrix_succAbove hM r a
    have hM₂ : IsZeroOneMatrix M₂ := isZeroOneMatrix_submatrix_succAbove hM r b
    have ho1 : oneCount M₁ = 13 := by
      have := oneCount_submatrix_succAbove_of_eq_one hM hra
      change oneCount M₁ + M.rowSupportCard r + M.colSupportCard a = oneCount M + 1 at this
      omega
    have ho2 : oneCount M₂ = 12 := by
      have := oneCount_submatrix_succAbove_of_eq_one hM hrb
      change oneCount M₂ + M.rowSupportCard r + M.colSupportCard b = oneCount M + 1 at this
      omega
    obtain ⟨a', ha'⟩ := exists_succAbove_eq_of_ne hab.symm
    have hcol1 : M₂.colSupportCard a' = 1 := by
      rw [colSupportCard_submatrix_succAbove, ha', hca, hra]; rfl
    obtain ⟨r', hr'1, _, hp2⟩ := exists_col_eq_one_of_colSupportCard_eq_one hM₂ hcol1
    by_cases hrow2 : 2 ≤ M₂.rowSupportCard r'
    · have := perm_le_breg2 13 12 hM₁ (by omega)
      have ho2' := oneCount_submatrix_succAbove_of_eq_one hM₂ hr'1
      have hp2' : M₂.permanent ≤ 6 := by
        rw [hp2]
        exact perm_le_breg2 10 6 (isZeroOneMatrix_submatrix_succAbove hM₂ r' a') (by omega)
      omega
    · have hrow_pos : 1 ≤ M₂.rowSupportCard r' := by
        rw [Matrix.rowSupportCard_eq_card_filter]
        exact Finset.card_pos.mpr ⟨a', by simp [hr'1]⟩
      have hr2_eq : M.rowSupportCard (r.succAbove r') = 2 := by
        have hsub : M₂.rowSupportCard r' =
            M.rowSupportCard (r.succAbove r') - if M (r.succAbove r') b = 0 then 0 else 1 :=
          rowSupportCard_submatrix_succAbove M r b r'
        rcases hr (r.succAbove r') with h | h <;> split_ifs at hsub <;> omega
      have hr2_a : M (r.succAbove r') a = 1 := by simpa [M₂, ha'] using hr'1
      have hM₁_row : M₁.rowSupportCard r' = 1 := by
        rw [rowSupportCard_submatrix_succAbove, hr2_eq, hr2_a]; rfl
      obtain ⟨c', hc'1, _, hp1⟩ := exists_row_eq_one_of_rowSupportCard_eq_one hM₁ hM₁_row
      have hM₁_col2 : 2 ≤ M₁.colSupportCard c' := by
        rw [colSupportCard_submatrix_succAbove]
        by_cases hcb' : a.succAbove c' = b
        · rw [hcb', hcb, hrb]; decide
        · have hrc0 := entry_eq_zero_of_ne_pair hM hmem (Fin.succAbove_ne a c') hcb'
          rw [hrc0]; simp only [↓reduceIte, tsub_zero]
          rcases hc (a.succAbove c') with h | h <;> omega
      have ho1' := oneCount_submatrix_succAbove_of_eq_one hM₁ hc'1
      have hp1' : M₁.permanent ≤ 8 := by
        rw [hp1]
        exact perm_le_breg2 11 8 (isZeroOneMatrix_submatrix_succAbove hM₁ r' c') (by omega)
      have := perm_le_breg2 12 9 hM₂ (by omega)
      omega
  rw [hperm]
  rcases hc c₁ with hc1 | hc1 <;> rcases hc c₂ with hc2 | hc2
  · have hlo4 : ∀ N : Matrix (Fin 4) (Fin 4) ℕ, IsZeroOneMatrix N → oneCount N ≤ 11 →
        N.permanent ≤ 9 := fun _ hN hle ↦ (perm_le_breg2 11 8 hN hle).trans (by decide)
    have := perm_submatrix_of_col2_col2 (n := 4) hM h1 hr3 hc3 hne hrr h11 h12 hc1 hc2 hlo4
      (fun _ hN hr' hc' ↦ perm_4x4_3reg_le_9 hN hr' hc')
    have := perm_submatrix_of_col2_col2 (n := 4) hM h1 hr3 hc3 hne.symm hrr h12 h11 hc2 hc1 hlo4
      (fun _ hN hr' hc' ↦ perm_4x4_3reg_le_9 hN hr' hc')
    omega
  · exact h23 c₁ c₂ hne h11 h12 hmemr hc1 hc2
  · rw [add_comm]
    exact h23 c₂ c₁ hne.symm h12 h11 (fun c ↦ (hmemr c).trans or_comm) hc2 hc1
  · have ho1 := oneCount_submatrix_succAbove_of_eq_one hM h11
    have ho2 := oneCount_submatrix_succAbove_of_eq_one hM h12
    have := perm_le_breg2 12 9 (isZeroOneMatrix_submatrix_succAbove hM r c₁) (by omega)
    have := perm_le_breg2 12 9 (isZeroOneMatrix_submatrix_succAbove hM r c₂) (by omega)
    omega

private lemma perm_7x7_2233333_le_34 {M : Matrix (Fin 7) (Fin 7) ℕ}
    (hM : IsZeroOneMatrix M) (h1 : oneCount M = 19)
    (hr : ∀ r, M.rowSupportCard r = 2 ∨ M.rowSupportCard r = 3)
    (hc : ∀ c, M.colSupportCard c = 2 ∨ M.colSupportCard c = 3) :
    M.permanent ≤ 34 := by
  obtain ⟨r, hrr⟩ := exists_row_eq_two_of_two_or_three hM hr (by omega)
  obtain ⟨c₁, c₂, hne, h11, h12, hmemr, hperm⟩ :=
    exists_row_eq_one_of_rowSupportCard_eq_two hM hrr
  have hr3 : ∀ i, M.rowSupportCard i ≤ 3 := fun i ↦ by rcases hr i with h | h <;> omega
  have hc3 : ∀ j, M.colSupportCard j ≤ 3 := fun j ↦ by rcases hc j with h | h <;> omega
  have h23 : ∀ a b : Fin 7, a ≠ b → M r a = 1 → M r b = 1 →
      (∀ c, M r c = 1 ↔ c = a ∨ c = b) →
      M.colSupportCard a = 2 → M.colSupportCard b = 3 →
      (M.submatrix r.succAbove a.succAbove).permanent +
        (M.submatrix r.succAbove b.succAbove).permanent ≤ 34 := by
    intro a b hab hra hrb hmem hca hcb
    set M₁ := M.submatrix r.succAbove a.succAbove
    set M₂ := M.submatrix r.succAbove b.succAbove
    have hM₁ : IsZeroOneMatrix M₁ := isZeroOneMatrix_submatrix_succAbove hM r a
    have hM₂ : IsZeroOneMatrix M₂ := isZeroOneMatrix_submatrix_succAbove hM r b
    have ho1 : oneCount M₁ = 16 := by
      have := oneCount_submatrix_succAbove_of_eq_one hM hra
      change oneCount M₁ + M.rowSupportCard r + M.colSupportCard a = oneCount M + 1 at this
      omega
    have ho2 : oneCount M₂ = 15 := by
      have := oneCount_submatrix_succAbove_of_eq_one hM hrb
      change oneCount M₂ + M.rowSupportCard r + M.colSupportCard b = oneCount M + 1 at this
      omega
    have hp2 : M₂.permanent ≤ 16 := perm_le_breg2 15 16 hM₂ (by omega)
    have hM₁_col : ∀ c : Fin 6, M₁.colSupportCard c = 2 ∨ M₁.colSupportCard c = 3 := by
      intro c
      rw [colSupportCard_submatrix_succAbove]
      by_cases hcb' : a.succAbove c = b
      · left; rw [hcb', hcb, hrb]; rfl
      · rw [entry_eq_zero_of_ne_pair hM hmem (Fin.succAbove_ne a c) hcb']
        simpa using hc (a.succAbove c)
    have hp1 : M₁.permanent ≤ 18 := by
      by_cases hr1 : ∃ r' : Fin 6, M₁.rowSupportCard r' = 1
      · obtain ⟨r', hr'⟩ := hr1
        obtain ⟨c', hc'1, _, hp⟩ := exists_row_eq_one_of_rowSupportCard_eq_one hM₁ hr'
        have ho1' := oneCount_submatrix_succAbove_of_eq_one hM₁ hc'1
        have hc'2 : 2 ≤ M₁.colSupportCard c' := by rcases hM₁_col c' with h | h <;> omega
        rw [hp]
        exact (perm_le_breg2 14 15 (isZeroOneMatrix_submatrix_succAbove hM₁ r' c')
          (by omega)).trans (by decide)
      · push Not at hr1
        have hM₁_row : ∀ r' : Fin 6, M₁.rowSupportCard r' = 2 ∨ M₁.rowSupportCard r' = 3 := by
          intro r'; have hne1 := hr1 r'
          rw [rowSupportCard_submatrix_succAbove] at hne1 ⊢
          rcases hr (r.succAbove r') with h | h <;> split_ifs at hne1 ⊢ <;> omega
        exact perm_6x6_223333_le_18 hM₁ ho1 hM₁_row hM₁_col
    omega
  rw [hperm]
  rcases hc c₁ with hc1 | hc1 <;> rcases hc c₂ with hc2 | hc2
  · have hlo5 : ∀ N : Matrix (Fin 5) (Fin 5) ℕ, IsZeroOneMatrix N → oneCount N ≤ 14 →
        N.permanent ≤ 15 := fun _ hN hle ↦ perm_le_breg2 14 15 hN hle
    have := perm_submatrix_of_col2_col2 (n := 5) hM h1 hr3 hc3 hne hrr h11 h12 hc1 hc2 hlo5
      (fun _ hN hr' hc' ↦ perm_5x5_3reg_le_15 hN hr' hc')
    have := perm_submatrix_of_col2_col2 (n := 5) hM h1 hr3 hc3 hne.symm hrr h12 h11 hc2 hc1 hlo5
      (fun _ hN hr' hc' ↦ perm_5x5_3reg_le_15 hN hr' hc')
    omega
  · exact h23 c₁ c₂ hne h11 h12 hmemr hc1 hc2
  · rw [add_comm]
    exact h23 c₂ c₁ hne.symm h12 h11 (fun c ↦ (hmemr c).trans or_comm) hc2 hc1
  · have ho1 := oneCount_submatrix_succAbove_of_eq_one hM h11
    have ho2 := oneCount_submatrix_succAbove_of_eq_one hM h12
    have := perm_le_breg2 15 16 (isZeroOneMatrix_submatrix_succAbove hM r c₁) (by omega)
    have := perm_le_breg2 15 16 (isZeroOneMatrix_submatrix_succAbove hM r c₂) (by omega)
    omega

/-! ### Degree filter and upper bound for `8 × 8` matrices in `U(8, 40)` -/

private lemma row_degrees_8x8_of_perm_gt_106 {A : Matrix (Fin 8) (Fin 8) ℕ}
    (hA : IsZeroOneMatrix A) (h1 : oneCount A = 24) (hgt : 106 < A.permanent) :
    (∀ i, A.rowSupportCard i = 3) ∨
      ∃ i₀, A.rowSupportCard i₀ = 2 ∧ ∀ i, i ≠ i₀ → 3 ≤ A.rowSupportCard i := by
  have hbreg := Matrix.nat_permanent_le_prod_bregmanWeight_rowSupportCard (zero_or_one hA)
  have hsum : ∑ i : Fin 8, A.rowSupportCard i = 24 := by
    rw [← oneCount_eq_sum_rowSupportCard hA, h1]
  have hpos : ∀ i, 0 < A.rowSupportCard i := by
    intro i; by_contra h0
    have hprod0 : ∏ j : Fin 8, Real.bregmanWeight (A.rowSupportCard j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [show A.rowSupportCard i = 0 by omega])
    rw [hprod0] at hbreg
    have : A.permanent = 0 := by exact_mod_cast le_antisymm hbreg (Nat.cast_nonneg _)
    omega
  have hge2 : ∀ i, 2 ≤ A.rowSupportCard i := by
    intro i₀; by_contra hlt
    have hi0 : A.rowSupportCard i₀ = 1 := by have := hpos i₀; omega
    let r : Fin 7 → ℕ := fun j ↦ A.rowSupportCard (i₀.succAbove j)
    have hsum7 : ∑ j : Fin 7, r j = 23 := by
      have := Fin.sum_univ_succAbove (fun i ↦ A.rowSupportCard i) i₀
      change ∑ i : Fin 8, A.rowSupportCard i = A.rowSupportCard i₀ + ∑ j : Fin 7, r j at this
      omega
    have hbal := Real.prod_bregmanWeight_le_balanced r (k := 3) (by decide) (fun j ↦ hpos _)
      (by simp [hsum7]) (by simp [hsum7])
    simp only [Fintype.card_fin, hsum7] at hbal
    norm_num at hbal
    have hprod_eq : ∏ i : Fin 8, Real.bregmanWeight (A.rowSupportCard i) =
        ∏ j : Fin 7, Real.bregmanWeight (r j) := by
      rw [Fin.prod_univ_succAbove (fun i ↦ Real.bregmanWeight (A.rowSupportCard i)) i₀,
        hi0, Real.bregmanWeight_one, one_mul]
    have hle : (A.permanent : ℝ) ≤ Real.bregmanWeight 4 ^ 2 * Real.bregmanWeight 3 ^ 5 := by
      linarith [hbreg, hprod_eq, hbal]
    have hle106 : A.permanent ≤ 106 := by
      refine nat_le_of_pow_lt (d := 6) hle ?_
      have h4 : (Real.bregmanWeight 4 ^ 2) ^ 6 = (24 : ℝ) ^ 3 := by
        rw [← pow_mul, show 2 * 6 = 4 * 3 by rfl, pow_mul, bregmanWeight_pow (d := 4) (by decide)]
        norm_num
      have h3 : (Real.bregmanWeight 3 ^ 5) ^ 6 = (6 : ℝ) ^ 10 := by
        rw [← pow_mul, show 5 * 6 = 3 * 10 by rfl, pow_mul, bregmanWeight_pow (d := 3) (by decide)]
        norm_num
      rw [mul_pow, h4, h3]
      exact_mod_cast (by norm_num : 24 ^ 3 * 6 ^ 10 < 107 ^ 6)
    omega
  have hatmost1 : ∀ i₁ i₂, i₁ ≠ i₂ → A.rowSupportCard i₁ = 2 → A.rowSupportCard i₂ ≠ 2 := by
    intro i₁ i₂ hne h1eq h2eq
    obtain ⟨i₂', hi₂'⟩ := exists_succAbove_eq_of_ne hne
    let r : Fin 6 → ℕ := fun j ↦ A.rowSupportCard (i₁.succAbove (i₂'.succAbove j))
    have hsum6 : ∑ j : Fin 6, r j = 20 := by
      have hs1 := Fin.sum_univ_succAbove (fun i ↦ A.rowSupportCard i) i₁
      have hs2 := Fin.sum_univ_succAbove (fun j ↦ A.rowSupportCard (i₁.succAbove j)) i₂'
      rw [hi₂', h2eq] at hs2
      rw [hsum, h1eq, hs2] at hs1
      change 24 = 2 + (2 + ∑ j : Fin 6, r j) at hs1
      omega
    have hbal := Real.prod_bregmanWeight_le_balanced r (k := 3) (by decide) (fun j ↦ hpos _)
      (by simp [hsum6]) (by simp [hsum6])
    simp only [Fintype.card_fin, hsum6] at hbal
    norm_num at hbal
    have hprod_eq : ∏ i : Fin 8, Real.bregmanWeight (A.rowSupportCard i) =
        Real.bregmanWeight 2 ^ 2 * ∏ j : Fin 6, Real.bregmanWeight (r j) := by
      rw [Fin.prod_univ_succAbove (fun i ↦ Real.bregmanWeight (A.rowSupportCard i)) i₁,
        Fin.prod_univ_succAbove (fun j ↦ Real.bregmanWeight (A.rowSupportCard (i₁.succAbove j)))
          i₂', hi₂', h1eq, h2eq]
      ring
    have hle : (A.permanent : ℝ) ≤
        Real.bregmanWeight 2 ^ 2 * (Real.bregmanWeight 4 ^ 2 * Real.bregmanWeight 3 ^ 4) := by
      have hmul := mul_le_mul_of_nonneg_left hbal (pow_nonneg (Real.bregmanWeight_nonneg 2) 2)
      linarith [hbreg, hprod_eq, hmul]
    have hle106 : A.permanent ≤ 106 := by
      refine nat_le_of_pow_lt (d := 6) hle ?_
      have h2 : (Real.bregmanWeight 2 ^ 2) ^ 6 = (2 : ℝ) ^ 6 := by
        rw [bregmanWeight_pow (d := 2) (by decide)]; norm_num
      have h4 : (Real.bregmanWeight 4 ^ 2) ^ 6 = (24 : ℝ) ^ 3 := by
        rw [← pow_mul, show 2 * 6 = 4 * 3 by rfl, pow_mul, bregmanWeight_pow (d := 4) (by decide)]
        norm_num
      have h3 : (Real.bregmanWeight 3 ^ 4) ^ 6 = (6 : ℝ) ^ 8 := by
        rw [← pow_mul, show 4 * 6 = 3 * 8 by rfl, pow_mul, bregmanWeight_pow (d := 3) (by decide)]
        norm_num
      rw [mul_pow, mul_pow, h2, h4, h3]
      exact_mod_cast (by norm_num : 2 ^ 6 * (24 ^ 3 * 6 ^ 8) < 107 ^ 6)
    omega
  by_cases hex : ∃ i₀, A.rowSupportCard i₀ = 2
  · obtain ⟨i₀, hi₀⟩ := hex
    exact Or.inr ⟨i₀, hi₀, fun i hi ↦ by have := hatmost1 i₀ i hi.symm hi₀; have := hge2 i; omega⟩
  · push Not at hex
    exact Or.inl (eq_const_of_ge_of_sum_eq _
      (fun i ↦ by have := hge2 i; have := hex i; omega) hsum)

private lemma perm_8x8_row_two_le_106 {A : Matrix (Fin 8) (Fin 8) ℕ}
    (hA : IsZeroOneMatrix A) (h1 : oneCount A = 24)
    {i₀ : Fin 8} (hi₀ : A.rowSupportCard i₀ = 2)
    (hrow3 : ∀ i, i ≠ i₀ → 3 ≤ A.rowSupportCard i)
    (hcol2 : ∀ j, 2 ≤ A.colSupportCard j)
    (hcol_uniq : ∀ j₁ j₂, j₁ ≠ j₂ → A.colSupportCard j₁ = 2 → 3 ≤ A.colSupportCard j₂) :
    A.permanent ≤ 106 := by
  obtain ⟨j₁, j₂, hne, h11, h12, _, hperm⟩ :=
    exists_row_eq_one_of_rowSupportCard_eq_two hA hi₀
  have hcase : ∀ a b : Fin 8, a ≠ b → A i₀ a = 1 → A i₀ b = 1 →
      A.colSupportCard a = 2 → 3 ≤ A.colSupportCard b →
      (A.submatrix i₀.succAbove a.succAbove).permanent +
        (A.submatrix i₀.succAbove b.succAbove).permanent ≤ 106 := by
    intro a b hab ha hb hca hcb
    set B := A.submatrix i₀.succAbove a.succAbove
    set C := A.submatrix i₀.succAbove b.succAbove
    have hB : IsZeroOneMatrix B := isZeroOneMatrix_submatrix_succAbove hA i₀ a
    have hC : IsZeroOneMatrix C := isZeroOneMatrix_submatrix_succAbove hA i₀ b
    have hoB : oneCount B = 21 := by
      have := oneCount_submatrix_succAbove_of_eq_one hA ha
      change oneCount B + A.rowSupportCard i₀ + A.colSupportCard a = oneCount A + 1 at this
      omega
    have hoC : oneCount C + A.colSupportCard b = 23 := by
      have := oneCount_submatrix_succAbove_of_eq_one hA hb
      change oneCount C + A.rowSupportCard i₀ + A.colSupportCard b = oneCount A + 1 at this
      omega
    by_cases hcb4 : 4 ≤ A.colSupportCard b
    · have := perm_le_breg2 21 65 hB (by omega)
      have := perm_le_breg2 19 39 hC (by omega); omega
    · have hcb3 : A.colSupportCard b = 3 := by omega
      obtain ⟨r₁, r₂, hrne, hr1a, hr2a, hmema, _⟩ :=
        exists_col_eq_one_of_colSupportCard_eq_two hA hca
      have hex_r : ∃ r : Fin 8, r ≠ i₀ ∧ A r a = 1 ∧
          ∀ r', A r' a = 1 ↔ r' = i₀ ∨ r' = r := by
        rcases (hmema i₀).mp ha with rfl | rfl
        · exact ⟨r₂, hrne.symm, hr2a, hmema⟩
        · exact ⟨r₁, hrne, hr1a, fun r' ↦ (hmema r').trans or_comm⟩
      obtain ⟨r, hrne_i0, hra, hmema'⟩ := hex_r
      rcases zero_or_one hA r b with hrb0 | hrb1
      · obtain ⟨b', hb'⟩ := exists_succAbove_eq_of_ne hab
        have hBcol : B.colSupportCard b' = 2 := by
          rw [colSupportCard_submatrix_succAbove, hb', hcb3, hb]; rfl
        have hpB : B.permanent ≤ 56 := by
          rw [permanent_eq_sum_col_filter hB b']
          calc ∑ r' ∈ Finset.univ.filter (fun r' ↦ B r' b' = 1),
                  (B.submatrix r'.succAbove b'.succAbove).permanent
              ≤ ∑ _r' ∈ Finset.univ.filter (fun r' ↦ B r' b' = 1), 28 := by
                refine Finset.sum_le_sum fun r' hr' ↦ ?_
                have hr'1 : B r' b' = 1 := (Finset.mem_filter.mp hr').2
                have hAr'b : A (i₀.succAbove r') b = 1 := by simpa [B, hb'] using hr'1
                have hne_r : i₀.succAbove r' ≠ r := fun heq ↦ by
                  rw [heq, hrb0] at hAr'b; exact absurd hAr'b (by decide)
                have hAr'a0 : A (i₀.succAbove r') a = 0 :=
                  entry_eq_zero_of_ne_pair hA.transpose hmema' (Fin.succAbove_ne i₀ r') hne_r
                have hBrow : 3 ≤ B.rowSupportCard r' := by
                  rw [rowSupportCard_submatrix_succAbove, hAr'a0]
                  simpa using hrow3 _ (Fin.succAbove_ne i₀ r')
                have hoB' := oneCount_submatrix_succAbove_of_eq_one hB hr'1
                exact perm_le_breg2 17 28 (isZeroOneMatrix_submatrix_succAbove hB r' b') (by omega)
            _ = 56 := by rw [Finset.sum_const, smul_eq_mul, card_filter_col_eq_one hB, hBcol]
        have := perm_le_breg2 20 50 hC (by omega); omega
      · obtain ⟨a', ha'⟩ := exists_succAbove_eq_of_ne hab.symm
        obtain ⟨r', hr'⟩ := exists_succAbove_eq_of_ne hrne_i0.symm
        have hCcol : C.colSupportCard a' = 1 := by
          rw [colSupportCard_submatrix_succAbove, ha', hca, ha]; rfl
        obtain ⟨r'', hr''1, huniq, hpC_eq⟩ := exists_col_eq_one_of_colSupportCard_eq_one hC hCcol
        have hr''_eq : r'' = r' := (huniq r' (by simpa [C, hr', ha'] using hra)).symm
        subst hr''_eq
        have hCrow : 2 ≤ C.rowSupportCard r'' := by
          rw [rowSupportCard_submatrix_succAbove, hr', hrb1]
          simp only [one_ne_zero, ↓reduceIte]; have := hrow3 r hrne_i0; omega
        have hoC' := oneCount_submatrix_succAbove_of_eq_one hC hr''1
        have hpC : C.permanent ≤ 36 := by
          rw [hpC_eq]
          exact perm_le_breg2 18 36 (isZeroOneMatrix_submatrix_succAbove hC r'' a') (by omega)
        have := perm_le_breg2 21 65 hB (by omega); omega
  rw [hperm]
  by_cases hc1 : A.colSupportCard j₁ = 2
  · exact hcase j₁ j₂ hne h11 h12 hc1 (hcol_uniq j₁ j₂ hne hc1)
  · by_cases hc2 : A.colSupportCard j₂ = 2
    · rw [add_comm]; exact hcase j₂ j₁ hne.symm h12 h11 hc2 (hcol_uniq j₂ j₁ hne.symm hc2)
    · have h31 : 3 ≤ A.colSupportCard j₁ := by have := hcol2 j₁; omega
      have h32 : 3 ≤ A.colSupportCard j₂ := by have := hcol2 j₂; omega
      have ho1 := oneCount_submatrix_succAbove_of_eq_one hA h11
      have ho2 := oneCount_submatrix_succAbove_of_eq_one hA h12
      have := perm_le_breg2 20 50 (isZeroOneMatrix_submatrix_succAbove hA i₀ j₁) (by omega)
      have := perm_le_breg2 20 50 (isZeroOneMatrix_submatrix_succAbove hA i₀ j₂) (by omega)
      omega

/-- Every `8 × 8` `(0, 1)`-matrix in `U(8, 40)` has permanent at most `106`. -/
theorem permanent_le_106_of_mem_classU_8_40 {A : Matrix (Fin 8) (Fin 8) ℕ}
    (hA : A ∈ classU 8 40) : A.permanent ≤ 106 := by
  by_contra hlt; push Not at hlt
  rcases (mem_classU_iff).mp hA with ⟨h01, hzero⟩
  have h1 : oneCount A = 24 := by have := zeroCount_add_oneCount_eq h01; omega
  have hrows := row_degrees_8x8_of_perm_gt_106 h01 h1 hlt
  have hcols_t := row_degrees_8x8_of_perm_gt_106 h01.transpose
    (by simpa [oneCount_transpose] using h1) (by simpa [Matrix.permanent_transpose] using hlt)
  simp only [Matrix.rowSupportCard_transpose] at hcols_t
  rcases hrows with hr3 | ⟨i₀, hi₀, hrow3⟩
  · rcases hcols_t with hc3 | ⟨j₀, hj₀, hcol3⟩
    · have hle102 : A.permanent ≤ 102 := by
        rw [permanent_eq_sum_row_filter h01 0]
        calc ∑ j ∈ Finset.univ.filter (fun j ↦ A 0 j = 1),
                (A.submatrix (0 : Fin 8).succAbove j.succAbove).permanent
            ≤ ∑ _j ∈ Finset.univ.filter (fun j ↦ A 0 j = 1), 34 := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have ho := oneCount_submatrix_succAbove_of_eq_one h01 (Finset.mem_filter.mp hj).2
              rw [hr3 0, hc3 j, h1] at ho
              have hsub_r : ∀ r, (A.submatrix (0 : Fin 8).succAbove j.succAbove).rowSupportCard r =
                  2 ∨ (A.submatrix (0 : Fin 8).succAbove j.succAbove).rowSupportCard r = 3 :=
                fun r ↦ by rw [rowSupportCard_submatrix_succAbove, hr3]; split_ifs <;> omega
              have hsub_c : ∀ c, (A.submatrix (0 : Fin 8).succAbove j.succAbove).colSupportCard c =
                  2 ∨ (A.submatrix (0 : Fin 8).succAbove j.succAbove).colSupportCard c = 3 :=
                fun c ↦ by rw [colSupportCard_submatrix_succAbove, hc3]; split_ifs <;> omega
              exact perm_7x7_2233333_le_34 (isZeroOneMatrix_submatrix_succAbove h01 0 j)
                (by omega) hsub_r hsub_c
          _ = 102 := by rw [Finset.sum_const, smul_eq_mul, card_filter_row_eq_one h01, hr3 0]
      omega
    · have hle106 : Aᵀ.permanent ≤ 106 :=
        perm_8x8_row_two_le_106 h01.transpose (by simpa [oneCount_transpose] using h1)
          (by simpa [Matrix.rowSupportCard_transpose] using hj₀)
          (fun j hj ↦ by simpa [Matrix.rowSupportCard_transpose] using hcol3 j hj)
          (fun i ↦ by rw [Matrix.colSupportCard_transpose, hr3 i]; decide)
          (fun i₁ _ _ h ↦ by rw [Matrix.colSupportCard_transpose, hr3 i₁] at h; omega)
      rw [Matrix.permanent_transpose] at hle106; omega
  · have hcol2 : ∀ j, 2 ≤ A.colSupportCard j := by
      rcases hcols_t with hc3 | ⟨j₀, hj₀, hcol3⟩
      · intro j; rw [hc3 j]; decide
      · intro j; by_cases hj : j = j₀
        · subst hj; omega
        · have := hcol3 j hj; omega
    have hcol_uniq : ∀ j₁ j₂, j₁ ≠ j₂ → A.colSupportCard j₁ = 2 → 3 ≤ A.colSupportCard j₂ := by
      rcases hcols_t with hc3 | ⟨j₀, hj₀, hcol3⟩
      · intro j₁ _ _ h; rw [hc3 j₁] at h; omega
      · intro j₁ j₂ hne hj1
        have heq : j₁ = j₀ := by by_contra hne0; have := hcol3 j₁ hne0; omega
        subst heq; exact hcol3 j₂ hne.symm
    have := perm_8x8_row_two_le_106 h01 h1 hi₀ hrow3 hcol2 hcol_uniq; omega

/-- The maximum permanent `μ(8, 40)` over `U(8, 40)` is at most `106`. -/
theorem maxPerm_8_40_le : maxPerm 8 40 ≤ 106 :=
  (maxPerm_le_iff (classU_nonempty_iff.mpr (by decide))).mpr
    fun _ hA ↦ permanent_le_106_of_mem_classU_8_40 hA

end Papers.arxiv_2502_12787
