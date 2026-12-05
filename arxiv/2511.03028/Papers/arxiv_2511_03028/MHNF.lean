module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Krebs, Alejandro Leyva, "Chromatic
   numbers of rank-two Abelian Cayley graphs", arXiv:2511.03028v1,
   https://arxiv.org/abs/2511.03028v1, DOI: https://doi.org/10.1007/s00373-026-03080-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03028.Basic

import Mathlib.Data.Int.GCD
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Modified Hermite Normal Form and Triangle-Forcing Bounds (`arXiv:2511.03028`)

Establishes row-divisibility and zero-row invariance under unimodular and signed-permutation
operations, modified Hermite normal form (MHNF) reduction for `3 × 2` integer matrices, the six
exceptional `3 × 2` families, a general triangle-forcing period-3 lemma for `3`-colorings of
Abelian Cayley graphs, and chromatic lower bounds (`¬ CayleyColorable · 3`) for the L-shaped and
exceptional `3 × 2` and `4 × 2` families under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.03028».HasFullColRank3x2`, `hasZeroRow_mul_unimodular_iff`,
  `hasZeroRow_signedPerm_mul_iff`, `rowDivBy_mul_unimodular_iff`, `rowDivBy_signedPerm_mul_iff`
- `Papers.«arxiv-2511.03028».exists_mhnf_iso_of_top_row_ready`, `exists_mhnf_iso`,
  `exists_mhnf_or_rankOne_iso`
- `Papers.«arxiv-2511.03028».IsExceptional3x2`, `not_rowDivBy_three_of_isExceptional3x2`
- `Papers.«arxiv-2511.03028».cayley_triangle_period_three`, `lShaped_not_colorable_three`,
  `exceptional3x2_not_colorable_three`, `exceptional4x2_not_colorable_three`

## Source correspondence

- `arXiv:2511.03028`, `main.tex`: MHNF reduction following Definition 2.6, the six exceptional
  families of Theorem 2.7 (`3by2`), and non-3-colorability lower bounds for Lemma 2.5
  (`lemma-L-shaped`), Theorem 2.7 (`3by2`), and Theorem 2.10 (`thm:four-by-two`).
-/

namespace Papers.arxiv_2511_03028

public section

/-! ### Section 1: Invariance under Unimodular and Signed-Permutation Operations -/

/-- A `3 × 2` integer matrix has full column rank `2` if at least one `2 × 2` minor is nonzero. -/
def HasFullColRank3x2 (M : Matrix (Fin 3) (Fin 2) ℤ) : Prop :=
  M 0 0 * M 1 1 ≠ M 0 1 * M 1 0 ∨
  M 0 0 * M 2 1 ≠ M 0 1 * M 2 0 ∨
  M 1 0 * M 2 1 ≠ M 1 1 * M 2 0

lemma hasFullColRank3x2_iff (M : Matrix (Fin 3) (Fin 2) ℤ) :
    HasFullColRank3x2 M ↔
      M 0 0 * M 1 1 ≠ M 0 1 * M 1 0 ∨
      M 0 0 * M 2 1 ≠ M 0 1 * M 2 0 ∨
      M 1 0 * M 2 1 ≠ M 1 1 * M 2 0 := by rfl

private lemma unimodular_exists_right_inv {r : ℕ} {U : Matrix (Fin r) (Fin r) ℤ}
    (hU : IsUnimodular U) : ∃ V : Matrix (Fin r) (Fin r) ℤ, U * V = 1 := by
  rw [isUnimodular_iff] at hU
  rcases hU with hdet | hdet
  · exact ⟨U.adjugate, by rw [Matrix.mul_adjugate, hdet, one_smul]⟩
  · exact ⟨-U.adjugate, by
      rw [Matrix.mul_neg, Matrix.mul_adjugate, hdet, neg_smul, one_smul, neg_neg]⟩

private lemma rowDivBy_mul_of_rowDivBy {m r s : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    (A : Matrix (Fin r) (Fin s) ℤ) {d : ℤ} (h : RowDivBy M d) : RowDivBy (M * A) d := by
  rw [rowDivBy_iff] at h ⊢
  rcases h with ⟨i, hi⟩
  refine ⟨i, fun k => ?_⟩
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hi j) _

private lemma hasZeroRow_mul_of_hasZeroRow {m r s : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    (A : Matrix (Fin r) (Fin s) ℤ) (h : HasZeroRow M) : HasZeroRow (M * A) := by
  rw [hasZeroRow_iff] at h ⊢
  rcases h with ⟨i, hi⟩
  refine ⟨i, fun k => ?_⟩
  simp [Matrix.mul_apply, hi]

/-- Right multiplication by a unimodular matrix preserves `RowDivBy · d`. -/
theorem rowDivBy_mul_unimodular_iff {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {U : Matrix (Fin r) (Fin r) ℤ} (hU : IsUnimodular U) (d : ℤ) :
    RowDivBy (M * U) d ↔ RowDivBy M d := by
  constructor
  · intro h
    rcases unimodular_exists_right_inv hU with ⟨V, hV⟩
    have h' := rowDivBy_mul_of_rowDivBy V h
    rwa [Matrix.mul_assoc, hV, Matrix.mul_one] at h'
  · exact rowDivBy_mul_of_rowDivBy U

/-- Right multiplication by a unimodular matrix preserves `HasZeroRow`. -/
theorem hasZeroRow_mul_unimodular_iff {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    {U : Matrix (Fin r) (Fin r) ℤ} (hU : IsUnimodular U) :
    HasZeroRow (M * U) ↔ HasZeroRow M := by
  constructor
  · intro h
    rcases unimodular_exists_right_inv hU with ⟨V, hV⟩
    have h' := hasZeroRow_mul_of_hasZeroRow V h
    rwa [Matrix.mul_assoc, hV, Matrix.mul_one] at h'
  · exact hasZeroRow_mul_of_hasZeroRow U

private lemma signedPerm_mul_apply {m r : ℕ} {P : Matrix (Fin m) (Fin m) ℤ}
    {σ : Equiv.Perm (Fin m)} {ε : Fin m → ℤ}
    (hP : ∀ i j, P i j = if j = σ i then ε i else 0)
    (M : Matrix (Fin m) (Fin r) ℤ) (i : Fin m) (j : Fin r) :
    (P * M) i j = ε i * M (σ i) j := by
  simp [Matrix.mul_apply, hP]

/-- Left multiplication by a signed permutation matrix preserves `RowDivBy · d`. -/
theorem rowDivBy_signedPerm_mul_iff {m r : ℕ} {P : Matrix (Fin m) (Fin m) ℤ}
    (hP : IsSignedPermMatrix P) (M : Matrix (Fin m) (Fin r) ℤ) (d : ℤ) :
    RowDivBy (P * M) d ↔ RowDivBy M d := by
  rw [isSignedPermMatrix_iff] at hP
  rcases hP with ⟨σ, ε, hε, hP⟩
  rw [rowDivBy_iff, rowDivBy_iff]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨σ i, fun j => ?_⟩
    have h := hi j
    rw [signedPerm_mul_apply hP] at h
    rcases hε i with h1 | h1 <;> simpa [h1] using h
  · rintro ⟨i, hi⟩
    refine ⟨σ.symm i, fun j => ?_⟩
    rw [signedPerm_mul_apply hP, Equiv.apply_symm_apply]
    exact dvd_mul_of_dvd_right (hi j) _

/-- Left multiplication by a signed permutation matrix preserves `HasZeroRow`. -/
theorem hasZeroRow_signedPerm_mul_iff {m r : ℕ} {P : Matrix (Fin m) (Fin m) ℤ}
    (hP : IsSignedPermMatrix P) (M : Matrix (Fin m) (Fin r) ℤ) :
    HasZeroRow (P * M) ↔ HasZeroRow M := by
  rw [isSignedPermMatrix_iff] at hP
  rcases hP with ⟨σ, ε, hε, hP⟩
  rw [hasZeroRow_iff, hasZeroRow_iff]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨σ i, fun j => ?_⟩
    have h := hi j
    rw [signedPerm_mul_apply hP] at h
    rcases hε i with h1 | h1 <;> simpa [h1] using h
  · rintro ⟨i, hi⟩
    refine ⟨σ.symm i, fun j => ?_⟩
    rw [signedPerm_mul_apply hP, Equiv.apply_symm_apply, hi j, mul_zero]

private lemma minor2_mul (M : Matrix (Fin 3) (Fin 2) ℤ) (U : Matrix (Fin 2) (Fin 2) ℤ)
    (i k : Fin 3) :
    (M * U) i 0 * (M * U) k 1 - (M * U) i 1 * (M * U) k 0 =
      (M i 0 * M k 1 - M i 1 * M k 0) * U.det := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private lemma minor2_signedPerm {P : Matrix (Fin 3) (Fin 3) ℤ}
    {σ : Equiv.Perm (Fin 3)} {ε : Fin 3 → ℤ}
    (hP : ∀ i j, P i j = if j = σ i then ε i else 0)
    (M : Matrix (Fin 3) (Fin 2) ℤ) (i k : Fin 3) :
    (P * M) i 0 * (P * M) k 1 - (P * M) i 1 * (P * M) k 0 =
      ε i * ε k * (M (σ i) 0 * M (σ k) 1 - M (σ i) 1 * M (σ k) 0) := by
  simp only [signedPerm_mul_apply hP]
  ring

private lemma zmod3_collin_sub_or_add (a b c d : ZMod 3)
    (h1 : ¬ (a = 0 ∧ b = 0)) (h2 : ¬ (c = 0 ∧ d = 0)) (hdet : a * d - b * c = 0) :
    b - d = 0 ∨ b + d = 0 := by
  decide +revert

private lemma zmod3_nonzero_sub_or_add (b d : ZMod 3) (hb : b ≠ 0) (hd : d ≠ 0) :
    b - d = 0 ∨ b + d = 0 := by
  decide +revert

/-- Right multiplication by a unimodular matrix preserves `HasFullColRank3x2`. -/
theorem hasFullColRank3x2_mul_unimodular_iff (M : Matrix (Fin 3) (Fin 2) ℤ)
    {U : Matrix (Fin 2) (Fin 2) ℤ} (hU : IsUnimodular U) :
    HasFullColRank3x2 (M * U) ↔ HasFullColRank3x2 M := by
  rw [isUnimodular_iff] at hU
  have hdet_ne : U.det ≠ 0 := by rcases hU with h | h <;> omega
  have hminor : ∀ i k : Fin 3,
      (M * U) i 0 * (M * U) k 1 ≠ (M * U) i 1 * (M * U) k 0 ↔
        M i 0 * M k 1 ≠ M i 1 * M k 0 := fun i k => by
    rw [ne_eq, ← sub_eq_zero, minor2_mul, mul_eq_zero, not_or, sub_eq_zero]
    simp [hdet_ne]
  rw [hasFullColRank3x2_iff, hasFullColRank3x2_iff, hminor 0 1, hminor 0 2, hminor 1 2]

/-- Left multiplication by a signed permutation matrix preserves `HasFullColRank3x2`. -/
theorem hasFullColRank3x2_signedPerm_mul_iff {P : Matrix (Fin 3) (Fin 3) ℤ}
    (hP : IsSignedPermMatrix P) (M : Matrix (Fin 3) (Fin 2) ℤ) :
    HasFullColRank3x2 (P * M) ↔ HasFullColRank3x2 M := by
  rw [isSignedPermMatrix_iff] at hP
  rcases hP with ⟨σ, ε, hε, hP⟩
  have hε_ne : ∀ i, ε i ≠ 0 := fun i => by rcases hε i with h | h <;> omega
  have hiff : HasFullColRank3x2 M ↔ ∃ i k : Fin 3, M i 0 * M k 1 ≠ M i 1 * M k 0 := by
    rw [hasFullColRank3x2_iff]
    constructor
    · rintro (h | h | h)
      · exact ⟨0, 1, h⟩
      · exact ⟨0, 2, h⟩
      · exact ⟨1, 2, h⟩
    · rintro ⟨i, k, h⟩
      fin_cases i <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h
      · exact absurd (by ring) h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (fun heq => h (by linarith))
      · exact absurd (by ring) h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl (fun heq => h (by linarith)))
      · exact Or.inr (Or.inr (fun heq => h (by linarith)))
      · exact absurd (by ring) h
  have hiffPM : HasFullColRank3x2 (P * M) ↔
      ∃ i k : Fin 3, (P * M) i 0 * (P * M) k 1 ≠ (P * M) i 1 * (P * M) k 0 := by
    rw [hasFullColRank3x2_iff]
    constructor
    · rintro (h | h | h)
      · exact ⟨0, 1, h⟩
      · exact ⟨0, 2, h⟩
      · exact ⟨1, 2, h⟩
    · rintro ⟨i, k, h⟩
      fin_cases i <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h
      · exact absurd (by ring) h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (fun heq => h (by linarith))
      · exact absurd (by ring) h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl (fun heq => h (by linarith)))
      · exact Or.inr (Or.inr (fun heq => h (by linarith)))
      · exact absurd (by ring) h
  rw [hiff, hiffPM]
  constructor
  · rintro ⟨i, k, h⟩
    refine ⟨σ i, σ k, ?_⟩
    rw [ne_eq, ← sub_eq_zero, minor2_signedPerm hP] at h
    exact fun heq => h (by rw [heq, sub_self, mul_zero])
  · rintro ⟨i, k, h⟩
    refine ⟨σ.symm i, σ.symm k, ?_⟩
    rw [ne_eq, ← sub_eq_zero, minor2_signedPerm hP, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    intro heq
    rcases mul_eq_zero.mp heq with h1 | h2
    · rcases mul_eq_zero.mp h1 with hε1 | hε2
      · exact hε_ne _ hε1
      · exact hε_ne _ hε2
    · exact h (sub_eq_zero.mp h2)

/-! ### Section 2: Modified Hermite Normal Form (MHNF) Reduction -/

private def signedPermOf {m : ℕ} (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤ) :
    Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => if j = σ i then ε i else 0

private lemma isSignedPermMatrix_signedPermOf {m : ℕ} (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) : IsSignedPermMatrix (signedPermOf σ ε) :=
  (isSignedPermMatrix_iff _).mpr ⟨σ, ε, hε, fun _ _ => rfl⟩

private lemma signedPermOf_mul_apply {m r : ℕ} (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤ)
    (M : Matrix (Fin m) (Fin r) ℤ) (i : Fin m) (j : Fin r) :
    (signedPermOf σ ε * M) i j = ε i * M (σ i) j :=
  signedPerm_mul_apply (fun _ _ => rfl) M i j

private lemma minor2_signedPermOf (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ)
    (M : Matrix (Fin 3) (Fin 2) ℤ) (i k : Fin 3) :
    (signedPermOf σ ε * M) i 0 * (signedPermOf σ ε * M) k 1 -
      (signedPermOf σ ε * M) i 1 * (signedPermOf σ ε * M) k 0 =
      ε i * ε k * (M (σ i) 0 * M (σ k) 1 - M (σ i) 1 * M (σ k) 0) :=
  minor2_signedPerm (fun _ _ => rfl) M i k

private lemma exists_unimodular_reduce_pair (a b : ℤ) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℤ, IsUnimodular U ∧
      a * U 0 0 + b * U 1 0 = (Int.gcd a b : ℤ) ∧
      a * U 0 1 + b * U 1 1 = 0 := by
  by_cases h0 : a = 0 ∧ b = 0
  · refine ⟨1, (isUnimodular_iff _).mpr (Or.inl Matrix.det_one), ?_, ?_⟩
    · simp [h0.1, h0.2]
    · simp [h0.1, h0.2]
  · set g : ℤ := (Int.gcd a b : ℤ)
    have hg_ne : g ≠ 0 := by
      intro hg
      have hgcd : Int.gcd a b = 0 := Int.ofNat_eq_zero.mp hg
      rw [Int.gcd_eq_zero_iff] at hgcd
      exact h0 hgcd
    have hda : g ∣ a := Int.gcd_dvd_left a b
    have hdb : g ∣ b := Int.gcd_dvd_right a b
    rcases hda with ⟨a', ha'⟩
    rcases hdb with ⟨b', hb'⟩
    have hbez : g = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
    have hdet1 : a' * Int.gcdA a b + b' * Int.gcdB a b = 1 := by
      apply mul_left_cancel₀ hg_ne
      calc g * (a' * Int.gcdA a b + b' * Int.gcdB a b)
          = (g * a') * Int.gcdA a b + (g * b') * Int.gcdB a b := by ring
        _ = a * Int.gcdA a b + b * Int.gcdB a b := by rw [← ha', ← hb']
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    let U : Matrix (Fin 2) (Fin 2) ℤ := !![Int.gcdA a b, -b'; Int.gcdB a b, a']
    refine ⟨U, ?_, ?_, ?_⟩
    · rw [isUnimodular_iff]
      left
      simp only [U, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one]
      linarith
    · simp only [U, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one]
      exact hbez.symm
    · simp only [U, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one]
      rw [ha', hb']
      ring

private lemma exists_mhnf_iso_of_top_row_ready_aux (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow M) (h00 : 0 < M 0 0) (h01 : M 0 1 = 0)
    (hdiv3 : (3 : ℤ) ∣ M 0 0 * (M 1 1 - M 2 1)) (hcol1 : M 1 1 ≠ 0 ∨ M 2 1 ≠ 0) :
    ∃ M' : Matrix (Fin 3) (Fin 2) ℤ,
      IsMHNF M' ∧ SACGIso M M' ∧ (∀ d, RowDivBy M d ↔ RowDivBy M' d) ∧
      M' 0 0 = M 0 0 ∧ M' 0 1 = 0 := by
  -- Step 1: swap rows 1 and 2 if `|M 1 1| > |M 2 1|`.
  let σ₁ : Equiv.Perm (Fin 3) := if |M 1 1| ≤ |M 2 1| then Equiv.refl _ else Equiv.swap 1 2
  let P₁ : Matrix (Fin 3) (Fin 3) ℤ := signedPermOf σ₁ (fun _ => 1)
  have hP₁ : IsSignedPermMatrix P₁ := isSignedPermMatrix_signedPermOf σ₁ _ (fun _ => Or.inl rfl)
  let M₁ : Matrix (Fin 3) (Fin 2) ℤ := P₁ * M
  have hM₁_iso : SACGIso M M₁ := sacgIso_signedPerm_mul hP₁ M
  have hM₁_nz : ¬ HasZeroRow M₁ := by rwa [hasZeroRow_signedPerm_mul_iff hP₁]
  have hM₁_div : ∀ d, RowDivBy M d ↔ RowDivBy M₁ d := fun d =>
    (rowDivBy_signedPerm_mul_iff hP₁ M d).symm
  have hM₁_00 : M₁ 0 0 = M 0 0 := by
    simp only [M₁, P₁, signedPermOf_mul_apply, one_mul, σ₁]
    split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne]
  have hM₁_01 : M₁ 0 1 = 0 := by
    simp only [M₁, P₁, signedPermOf_mul_apply, one_mul, σ₁]
    split_ifs <;> simp [Equiv.swap_apply_of_ne_of_ne, h01]
  have hM₁_abs : |M₁ 1 1| ≤ |M₁ 2 1| := by
    simp only [M₁, P₁, signedPermOf_mul_apply, one_mul, σ₁]
    split_ifs with h
    · simpa using h
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      omega
  have hM₁_div3 : (3 : ℤ) ∣ M₁ 0 0 * (M₁ 1 1 - M₁ 2 1) := by
    rw [hM₁_00]
    simp only [M₁, P₁, signedPermOf_mul_apply, one_mul, σ₁]
    split_ifs
    · simpa using hdiv3
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      have heq : M 0 0 * (M 2 1 - M 1 1) = -(M 0 0 * (M 1 1 - M 2 1)) := by ring
      rw [heq]
      exact dvd_neg.mpr hdiv3
  have hM₁_col1 : M₁ 2 1 ≠ 0 := by
    have hne : M₁ 1 1 ≠ 0 ∨ M₁ 2 1 ≠ 0 := by
      simp only [M₁, P₁, signedPermOf_mul_apply, one_mul, σ₁]
      split_ifs
      · simpa using hcol1
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact hcol1.symm
    intro hz
    rw [hz, abs_zero] at hM₁_abs
    have h1 : M₁ 1 1 = 0 := abs_eq_zero.mp (le_antisymm hM₁_abs (abs_nonneg _))
    rcases hne with h | h <;> contradiction
  -- Step 2: negate column 1 if `M₁ 2 1 < 0` so that `0 < M₂ 2 1` and `M₂ 1 1 ≤ M₂ 2 1`.
  let sgn : ℤ := if 0 ≤ M₁ 2 1 then 1 else -1
  let U₁ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, sgn]
  have hU₁ : IsUnimodular U₁ := by
    rw [isUnimodular_iff]
    simp only [U₁, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, one_mul, mul_zero, sub_zero, sgn]
    split_ifs <;> simp
  let M₂ : Matrix (Fin 3) (Fin 2) ℤ := M₁ * U₁
  have hM₂_iso : SACGIso M M₂ := sacgIso_trans hM₁_iso (sacgIso_mul_unimodular M₁ hU₁)
  have hM₂_nz : ¬ HasZeroRow M₂ := by rwa [hasZeroRow_mul_unimodular_iff M₁ hU₁]
  have hM₂_div : ∀ d, RowDivBy M d ↔ RowDivBy M₂ d := fun d =>
    (hM₁_div d).trans (rowDivBy_mul_unimodular_iff M₁ hU₁ d).symm
  have hM₂_c0 : ∀ i, M₂ i 0 = M₁ i 0 := fun i => by
    simp [M₂, U₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hM₂_c1 : ∀ i, M₂ i 1 = M₁ i 1 * sgn := fun i => by
    simp [M₂, U₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hM₂_00 : M₂ 0 0 = M 0 0 := by rw [hM₂_c0, hM₁_00]
  have hM₂_01 : M₂ 0 1 = 0 := by rw [hM₂_c1, hM₁_01, zero_mul]
  have hM₂_21_pos : 0 < M₂ 2 1 := by
    rw [hM₂_c1]
    dsimp only [sgn]
    split_ifs with h <;> omega
  have hM₂_abs : |M₂ 1 1| ≤ |M₂ 2 1| := by
    rw [hM₂_c1, hM₂_c1, abs_mul, abs_mul]
    have hs : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> decide
    rw [hs, mul_one, mul_one]
    exact hM₁_abs
  have hM₂_le : M₂ 1 1 ≤ M₂ 2 1 := by
    have h1 : M₂ 1 1 ≤ |M₂ 1 1| := le_abs_self _
    have h2 : |M₂ 2 1| = M₂ 2 1 := abs_of_pos hM₂_21_pos
    omega
  have hM₂_div3 : (3 : ℤ) ∣ M₂ 0 0 * (M₂ 1 1 - M₂ 2 1) := by
    rw [hM₂_c0, hM₂_c1, hM₂_c1]
    have heq : M₁ 0 0 * (M₁ 1 1 * sgn - M₁ 2 1 * sgn) =
        M₁ 0 0 * (M₁ 1 1 - M₁ 2 1) * sgn := by ring
    rw [heq]
    exact dvd_mul_of_dvd_left hM₁_div3 sgn
  -- Step 3: reduce target entry `M₂ idx 0` into `[-|M₂ idx 1|/2, 0]` via col 0 := col 0 + q*col 1
  -- and, if positive, negate both col 0 and row 0 (preserving `M₂ 0 0`, `M₂ 0 1`, and col 1).
  let target : Fin 3 := if M₂ 1 1 = 0 then 2 else 1
  have htd_ne : M₂ target 1 ≠ 0 := by
    dsimp only [target]
    split_ifs with h
    · exact ne_of_gt hM₂_21_pos
    · exact h
  set d : ℤ := |M₂ target 1|
  have hd_pos : 0 < d := abs_pos.mpr htd_ne
  let sd : ℤ := if 0 ≤ M₂ target 1 then 1 else -1
  have hsd_mul : sd * M₂ target 1 = d := by
    dsimp only [sd, d]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  set x : ℤ := M₂ target 0
  set r₀ : ℤ := x % d
  have hr₀_nn : 0 ≤ r₀ := Int.emod_nonneg x (ne_of_gt hd_pos)
  have hr₀_lt : r₀ < d := Int.emod_lt_of_pos x hd_pos
  have hdiv_eq : d * (x / d) + r₀ = x := Int.mul_ediv_add_emod x d
  by_cases hhalf : 2 * r₀ ≤ d
  · -- Add `(-sd * (x / d)) * col 1` to `col 0`, then negate both col 0 and row 0.
    let q : ℤ := -(sd * (x / d))
    let U₂ : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; -q, 1]
    have hU₂ : IsUnimodular U₂ := by
      rw [isUnimodular_iff]
      right
      simp [U₂, Matrix.det_fin_two]
    let ε₂ : Fin 3 → ℤ := fun i => if i = 0 then -1 else 1
    let P₂ : Matrix (Fin 3) (Fin 3) ℤ := signedPermOf (Equiv.refl _) ε₂
    have hP₂ : IsSignedPermMatrix P₂ := isSignedPermMatrix_signedPermOf _ ε₂ fun i => by
      by_cases hi : i = 0 <;> simp [ε₂, hi]
    let M₃ : Matrix (Fin 3) (Fin 2) ℤ := P₂ * (M₂ * U₂)
    have hM₃_iso : SACGIso M M₃ :=
      sacgIso_trans hM₂_iso (sacgIso_trans (sacgIso_mul_unimodular M₂ hU₂)
        (sacgIso_signedPerm_mul hP₂ _))
    have hM₃_nz : ¬ HasZeroRow M₃ := by
      rwa [hasZeroRow_signedPerm_mul_iff hP₂, hasZeroRow_mul_unimodular_iff M₂ hU₂]
    have hM₃_div : ∀ d', RowDivBy M d' ↔ RowDivBy M₃ d' := fun d' =>
      (hM₂_div d').trans ((rowDivBy_mul_unimodular_iff M₂ hU₂ d').symm.trans
        (rowDivBy_signedPerm_mul_iff hP₂ _ d').symm)
    have hM₃_apply : ∀ i j, M₃ i j = ε₂ i * (M₂ * U₂) i j := fun i j =>
      signedPermOf_mul_apply (Equiv.refl _) ε₂ (M₂ * U₂) i j
    have hM₃_00 : M₃ 0 0 = M 0 0 := by
      rw [hM₃_apply]
      simp [U₂, ε₂, Matrix.mul_apply, Fin.sum_univ_two, hM₂_00, hM₂_01]
    have hM₃_01 : M₃ 0 1 = 0 := by
      rw [hM₃_apply]
      simp [U₂, ε₂, Matrix.mul_apply, Fin.sum_univ_two, hM₂_01]
    have hM₃_11 : M₃ 1 1 = M₂ 1 1 := by
      rw [hM₃_apply]
      simp [U₂, ε₂, Matrix.mul_apply, Fin.sum_univ_two]
    have hM₃_21 : M₃ 2 1 = M₂ 2 1 := by
      rw [hM₃_apply]
      simp [U₂, ε₂, Matrix.mul_apply, Fin.sum_univ_two]
    have hM₃_t0 : M₃ target 0 = -r₀ := by
      have htne : target ≠ 0 := by dsimp only [target]; split_ifs <;> decide
      have hmul : M₃ target 0 = -(M₂ target 0 + q * M₂ target 1) := by
        rw [hM₃_apply]
        simp only [ε₂, htne, ↓reduceIte, one_mul, Matrix.mul_apply, Fin.sum_univ_two, U₂,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
          Matrix.cons_val_one]
        ring
      rw [hmul]
      have hcalc : M₂ target 0 + q * M₂ target 1 = r₀ := by
        dsimp only [q, x]
        calc M₂ target 0 + -(sd * (M₂ target 0 / d)) * M₂ target 1
            = M₂ target 0 - (sd * M₂ target 1) * (M₂ target 0 / d) := by ring
          _ = M₂ target 0 - d * (M₂ target 0 / d) := by rw [hsd_mul]
          _ = r₀ := by linarith
      rw [hcalc]
    refine ⟨M₃, ?_, hM₃_iso, hM₃_div, hM₃_00, hM₃_01⟩
    rw [isMHNF_iff]
    refine ⟨hM₃_nz, by omega, hM₃_01, ?_, ?_, ?_, ?_⟩
    · rw [hM₃_00, ← hM₂_00, hM₃_11, hM₃_21]; exact hM₂_div3
    · rw [hM₃_11, hM₃_21]; exact hM₂_le
    · rw [hM₃_11, hM₃_21]; exact hM₂_abs
    · by_cases h11 : M₂ 1 1 = 0
      · left
        have ht2 : target = 2 := by simp [target, h11]
        have hd2 : d = |M₃ 2 1| := by simp [d, ht2, hM₃_21]
        rw [ht2] at hM₃_t0
        refine ⟨by rw [hM₃_11, h11], ?_, ?_⟩ <;> omega
      · right
        have ht1 : target = 1 := by simp [target, h11]
        have hd1 : d = |M₃ 1 1| := by simp [d, ht1, hM₃_11]
        rw [ht1] at hM₃_t0
        constructor <;> omega
  · -- `2 * r₀ > d`: add `(-sd * (x / d + 1)) * col 1` to `col 0` directly.
    let q : ℤ := -(sd * (x / d + 1))
    let U₂ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; q, 1]
    have hU₂ : IsUnimodular U₂ := by
      rw [isUnimodular_iff]
      left
      simp [U₂, Matrix.det_fin_two]
    let M₃ : Matrix (Fin 3) (Fin 2) ℤ := M₂ * U₂
    have hM₃_iso : SACGIso M M₃ := sacgIso_trans hM₂_iso (sacgIso_mul_unimodular M₂ hU₂)
    have hM₃_nz : ¬ HasZeroRow M₃ := by rwa [hasZeroRow_mul_unimodular_iff M₂ hU₂]
    have hM₃_div : ∀ d', RowDivBy M d' ↔ RowDivBy M₃ d' := fun d' =>
      (hM₂_div d').trans (rowDivBy_mul_unimodular_iff M₂ hU₂ d').symm
    have hM₃_00 : M₃ 0 0 = M 0 0 := by
      simp [M₃, U₂, Matrix.mul_apply, Fin.sum_univ_two, hM₂_00, hM₂_01]
    have hM₃_01 : M₃ 0 1 = 0 := by
      simp [M₃, U₂, Matrix.mul_apply, Fin.sum_univ_two, hM₂_01]
    have hM₃_11 : M₃ 1 1 = M₂ 1 1 := by
      simp [M₃, U₂, Matrix.mul_apply, Fin.sum_univ_two]
    have hM₃_21 : M₃ 2 1 = M₂ 2 1 := by
      simp [M₃, U₂, Matrix.mul_apply, Fin.sum_univ_two]
    have hM₃_t0 : M₃ target 0 = r₀ - d := by
      have hmul : M₃ target 0 = M₂ target 0 + q * M₂ target 1 := by
        simp only [M₃, Matrix.mul_apply, Fin.sum_univ_two, U₂, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
        ring
      rw [hmul]
      dsimp only [q, x]
      calc M₂ target 0 + -(sd * (M₂ target 0 / d + 1)) * M₂ target 1
          = M₂ target 0 - (sd * M₂ target 1) * (M₂ target 0 / d) - sd * M₂ target 1 := by ring
        _ = M₂ target 0 - d * (M₂ target 0 / d) - d := by rw [hsd_mul]
        _ = r₀ - d := by linarith
    refine ⟨M₃, ?_, hM₃_iso, hM₃_div, hM₃_00, hM₃_01⟩
    rw [isMHNF_iff]
    refine ⟨hM₃_nz, by omega, hM₃_01, ?_, ?_, ?_, ?_⟩
    · rw [hM₃_00, ← hM₂_00, hM₃_11, hM₃_21]; exact hM₂_div3
    · rw [hM₃_11, hM₃_21]; exact hM₂_le
    · rw [hM₃_11, hM₃_21]; exact hM₂_abs
    · by_cases h11 : M₂ 1 1 = 0
      · left
        have ht2 : target = 2 := by simp [target, h11]
        have hd2 : d = |M₃ 2 1| := by simp [d, ht2, hM₃_21]
        rw [ht2] at hM₃_t0
        refine ⟨by rw [hM₃_11, h11], ?_, ?_⟩ <;> omega
      · right
        have ht1 : target = 1 := by simp [target, h11]
        have hd1 : d = |M₃ 1 1| := by simp [d, ht1, hM₃_11]
        rw [ht1] at hM₃_t0
        constructor <;> omega

/-- Specialized MHNF reduction preserving the top row `(M 0 0, 0)` when `M` has no zero rows,
`0 < M 0 0`, `M 0 1 = 0`, `3 ∣ M 0 0 * (M 1 1 - M 2 1)`, and column 1 is nonzero. -/
theorem exists_mhnf_iso_of_top_row_ready (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow M) (h00 : 0 < M 0 0) (h01 : M 0 1 = 0)
    (hdiv3 : (3 : ℤ) ∣ M 0 0 * (M 1 1 - M 2 1)) (hcol1 : M 1 1 ≠ 0 ∨ M 2 1 ≠ 0) :
    ∃ M' : Matrix (Fin 3) (Fin 2) ℤ,
      IsMHNF M' ∧ SACGIso M M' ∧ M' 0 0 = M 0 0 ∧ M' 0 1 = 0 := by
  rcases exists_mhnf_iso_of_top_row_ready_aux M hnz h00 h01 hdiv3 hcol1 with
    ⟨M', hmhnf, hiso, _, h00', h01'⟩
  exact ⟨M', hmhnf, hiso, h00', h01'⟩

private lemma exists_top_row_ready_aux (M : Matrix (Fin 3) (Fin 2) ℤ) (hnz : ¬ HasZeroRow M) :
    ∃ M₁ : Matrix (Fin 3) (Fin 2) ℤ,
      ¬ HasZeroRow M₁ ∧ SACGIso M M₁ ∧
      (∀ d, RowDivBy M d ↔ RowDivBy M₁ d) ∧
      (HasFullColRank3x2 M ↔ HasFullColRank3x2 M₁) ∧
      0 < M₁ 0 0 ∧ M₁ 0 1 = 0 ∧ (3 : ℤ) ∣ M₁ 0 0 * (M₁ 1 1 - M₁ 2 1) := by
  -- Helper: given a permutation `σ`, move `σ 0` to row 0 and Euclidean-reduce row 0.
  have hprep : ∀ σ : Equiv.Perm (Fin 3), ∃ M₁ : Matrix (Fin 3) (Fin 2) ℤ,
      ¬ HasZeroRow M₁ ∧ SACGIso M M₁ ∧
      (∀ d, RowDivBy M d ↔ RowDivBy M₁ d) ∧
      (HasFullColRank3x2 M ↔ HasFullColRank3x2 M₁) ∧
      0 < M₁ 0 0 ∧ M₁ 0 1 = 0 ∧
      M₁ 0 0 = (Int.gcd (M (σ 0) 0) (M (σ 0) 1) : ℤ) ∧
      ∃ U : Matrix (Fin 2) (Fin 2) ℤ, IsUnimodular U ∧
        M₁ = signedPermOf σ (fun _ => 1) * M * U := by
    intro σ
    let P := signedPermOf σ (fun _ => 1)
    have hP : IsSignedPermMatrix P := isSignedPermMatrix_signedPermOf σ _ (fun _ => Or.inl rfl)
    rcases exists_unimodular_reduce_pair (M (σ 0) 0) (M (σ 0) 1) with ⟨U, hU, hgcd, hzero⟩
    let M₁ := P * M * U
    have hPM : ∀ i j, (P * M) i j = M (σ i) j := fun i j => by
      simpa [P] using signedPermOf_mul_apply σ (fun _ => 1) M i j
    have h00_eq : M₁ 0 0 = (Int.gcd (M (σ 0) 0) (M (σ 0) 1) : ℤ) := by
      simp only [M₁, Matrix.mul_apply, Fin.sum_univ_two, hPM]
      exact hgcd
    have h01_eq : M₁ 0 1 = 0 := by
      simp only [M₁, Matrix.mul_apply, Fin.sum_univ_two, hPM]
      exact hzero
    have h00_pos : 0 < M₁ 0 0 := by
      rw [h00_eq]
      have hne : M (σ 0) 0 ≠ 0 ∨ M (σ 0) 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hnz
        rw [hasZeroRow_iff]
        refine ⟨σ 0, fun j => ?_⟩
        fin_cases j <;> [exact h.1; exact h.2]
      have hg : 0 < Int.gcd (M (σ 0) 0) (M (σ 0) 1) := by
        by_contra h
        have hg0 : Int.gcd (M (σ 0) 0) (M (σ 0) 1) = 0 := by omega
        rw [Int.gcd_eq_zero_iff] at hg0
        rcases hne with h1 | h1 <;> [exact h1 hg0.1; exact h1 hg0.2]
      omega
    refine ⟨M₁, ?_, sacgIso_signedPerm_mul_unimodular hP hU M, ?_, ?_, h00_pos, h01_eq, h00_eq,
      U, hU, rfl⟩
    · rw [hasZeroRow_mul_unimodular_iff _ hU, hasZeroRow_signedPerm_mul_iff hP]; exact hnz
    · intro d
      rw [rowDivBy_mul_unimodular_iff _ hU, rowDivBy_signedPerm_mul_iff hP]
    · rw [hasFullColRank3x2_mul_unimodular_iff _ hU, hasFullColRank3x2_signedPerm_mul_iff hP]
  -- Helper: given `M₁` with `0 < M₁ 0 0`, `M₁ 0 1 = 0`, and
  -- `3 ∣ M₁ 1 1 - M₁ 2 1 ∨ 3 ∣ M₁ 1 1 + M₁ 2 1`, optionally negate row 2 to get `3 ∣ ...`.
  have hfix_sign : ∀ (M₁ : Matrix (Fin 3) (Fin 2) ℤ),
      ¬ HasZeroRow M₁ → SACGIso M M₁ → (∀ d, RowDivBy M d ↔ RowDivBy M₁ d) →
      (HasFullColRank3x2 M ↔ HasFullColRank3x2 M₁) →
      0 < M₁ 0 0 → M₁ 0 1 = 0 →
      ((3 : ℤ) ∣ M₁ 1 1 - M₁ 2 1 ∨ (3 : ℤ) ∣ M₁ 1 1 + M₁ 2 1) →
      ∃ M₂ : Matrix (Fin 3) (Fin 2) ℤ,
        ¬ HasZeroRow M₂ ∧ SACGIso M M₂ ∧
        (∀ d, RowDivBy M d ↔ RowDivBy M₂ d) ∧
        (HasFullColRank3x2 M ↔ HasFullColRank3x2 M₂) ∧
        0 < M₂ 0 0 ∧ M₂ 0 1 = 0 ∧ (3 : ℤ) ∣ M₂ 0 0 * (M₂ 1 1 - M₂ 2 1) := by
    intro M₁ hnz₁ hiso₁ hdiv₁ hrank₁ h00₁ h01₁ hmod
    rcases hmod with hsub | hadd
    · exact ⟨M₁, hnz₁, hiso₁, hdiv₁, hrank₁, h00₁, h01₁, dvd_mul_of_dvd_right hsub _⟩
    · let ε : Fin 3 → ℤ := fun i => if i = 2 then -1 else 1
      let P₂ := signedPermOf (Equiv.refl _) ε
      have hP₂ : IsSignedPermMatrix P₂ := isSignedPermMatrix_signedPermOf _ ε fun i => by
        by_cases hi : i = 2 <;> simp [ε, hi]
      let M₂ := P₂ * M₁
      refine ⟨M₂, by rwa [hasZeroRow_signedPerm_mul_iff hP₂],
        sacgIso_trans hiso₁ (sacgIso_signedPerm_mul hP₂ M₁),
        fun d => (hdiv₁ d).trans (rowDivBy_signedPerm_mul_iff hP₂ M₁ d).symm,
        hrank₁.trans (hasFullColRank3x2_signedPerm_mul_iff hP₂ M₁).symm, ?_, ?_, ?_⟩
      · simpa [M₂, P₂, signedPermOf_mul_apply, ε] using h00₁
      · simpa [M₂, P₂, signedPermOf_mul_apply, ε] using h01₁
      · have h11 : M₂ 1 1 = M₁ 1 1 := by simp [M₂, P₂, signedPermOf_mul_apply, ε]
        have h21 : M₂ 2 1 = -M₁ 2 1 := by simp [M₂, P₂, signedPermOf_mul_apply, ε]
        rw [h11, h21, sub_neg_eq_add]
        exact dvd_mul_of_dvd_right hadd _
  -- Case 1: Some row is divisible by 3.
  by_cases hrow3 : RowDivBy M 3
  · rw [rowDivBy_iff] at hrow3
    rcases hrow3 with ⟨i₀, hi₀⟩
    rcases hprep (Equiv.swap 0 i₀) with
      ⟨M₁, hnz₁, hiso₁, hdiv₁, hrank₁, h00₁, h01₁, hgcd₁, _, _, _⟩
    have hdvd00 : (3 : ℤ) ∣ M₁ 0 0 := by
      rw [hgcd₁]
      have h30 : (3 : ℕ) ∣ (M i₀ 0).natAbs := Int.ofNat_dvd_left.mp (by simpa using hi₀ 0)
      have h31 : (3 : ℕ) ∣ (M i₀ 1).natAbs := Int.ofNat_dvd_left.mp (by simpa using hi₀ 1)
      exact Int.ofNat_dvd.mpr (Nat.dvd_gcd h30 h31)
    exact ⟨M₁, hnz₁, hiso₁, hdiv₁, hrank₁, h00₁, h01₁, dvd_mul_of_dvd_left hdvd00 _⟩
  · -- No row is divisible by 3.
    have hnotrow3 : ∀ i : Fin 3, ¬ ((3 : ℤ) ∣ M i 0 ∧ (3 : ℤ) ∣ M i 1) := by
      intro i ⟨h0, h1⟩
      apply hrow3
      rw [rowDivBy_iff]
      refine ⟨i, fun j => ?_⟩
      fin_cases j <;> [exact h0; exact h1]
    -- Case 2: Some pair of distinct rows has minor divisible by 3.
    by_cases hcollin :
        (3 : ℤ) ∣ M 1 0 * M 2 1 - M 1 1 * M 2 0 ∨
        (3 : ℤ) ∣ M 0 0 * M 2 1 - M 0 1 * M 2 0 ∨
        (3 : ℤ) ∣ M 0 0 * M 1 1 - M 0 1 * M 1 0
    · -- Move the remaining third row to row 0.
      have hex_perm : ∃ σ : Equiv.Perm (Fin 3),
          (3 : ℤ) ∣ M (σ 1) 0 * M (σ 2) 1 - M (σ 1) 1 * M (σ 2) 0 := by
        rcases hcollin with h | h | h
        · exact ⟨Equiv.refl _, h⟩
        · exact ⟨Equiv.swap 0 1, by
            simpa [Equiv.swap_apply_of_ne_of_ne] using h⟩
        · exact ⟨Equiv.swap 0 2, by
            have hneg : (3 : ℤ) ∣ M 1 0 * M 0 1 - M 1 1 * M 0 0 := by
              have : M 1 0 * M 0 1 - M 1 1 * M 0 0 = -(M 0 0 * M 1 1 - M 0 1 * M 1 0) := by ring
              rw [this]; exact dvd_neg.mpr h
            simpa [Equiv.swap_apply_of_ne_of_ne] using hneg⟩
      rcases hex_perm with ⟨σ, hσ⟩
      rcases hprep σ with ⟨M₁, hnz₁, hiso₁, hdiv₁, hrank₁, h00₁, h01₁, _, U, hU, hM₁_eq⟩
      have hminor12 : (3 : ℤ) ∣ M₁ 1 0 * M₁ 2 1 - M₁ 1 1 * M₁ 2 0 := by
        rw [hM₁_eq, minor2_mul, minor2_signedPermOf]
        simp only [one_mul]
        exact dvd_mul_of_dvd_left hσ U.det
      have hno3_M₁ : ∀ i : Fin 3, ¬ ((3 : ℤ) ∣ M₁ i 0 ∧ (3 : ℤ) ∣ M₁ i 1) := by
        intro i ⟨h0, h1⟩
        apply hrow3
        rw [hdiv₁ 3, rowDivBy_iff]
        refine ⟨i, fun j => ?_⟩
        fin_cases j <;> [exact h0; exact h1]
      have hmod : (3 : ℤ) ∣ M₁ 1 1 - M₁ 2 1 ∨ (3 : ℤ) ∣ M₁ 1 1 + M₁ 2 1 := by
        have h1 : ¬ (((M₁ 1 0 : ℤ) : ZMod 3) = 0 ∧ ((M₁ 1 1 : ℤ) : ZMod 3) = 0) := by
          rintro ⟨h0, h1⟩
          exact hno3_M₁ 1 ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0,
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h1⟩
        have h2 : ¬ (((M₁ 2 0 : ℤ) : ZMod 3) = 0 ∧ ((M₁ 2 1 : ℤ) : ZMod 3) = 0) := by
          rintro ⟨h0, h1⟩
          exact hno3_M₁ 2 ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0,
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h1⟩
        have hdet : ((M₁ 1 0 : ℤ) : ZMod 3) * (M₁ 2 1 : ZMod 3) -
            (M₁ 1 1 : ZMod 3) * (M₁ 2 0 : ZMod 3) = 0 := by
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hminor12
          simpa using hz
        rcases zmod3_collin_sub_or_add _ _ _ _ h1 h2 hdet with hs | ha
        · left
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by simpa using hs)
        · right
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by simpa using ha)
      exact hfix_sign M₁ hnz₁ hiso₁ hdiv₁ hrank₁ h00₁ h01₁ hmod
    · -- Case 3: No two distinct rows are collinear mod 3.
      push Not at hcollin
      rcases hprep (Equiv.refl _) with
        ⟨M₁, hnz₁, hiso₁, hdiv₁, hrank₁, h00₁, h01₁, _, U, hU, hM₁_eq⟩
      have hdet_pm : U.det = 1 ∨ U.det = -1 := (isUnimodular_iff U).mp hU
      have hndiv01 : ¬ (3 : ℤ) ∣ M₁ 0 0 * M₁ 1 1 := by
        intro hd
        have heq : M₁ 0 0 * M₁ 1 1 - M₁ 0 1 * M₁ 1 0 =
            (M 0 0 * M 1 1 - M 0 1 * M 1 0) * U.det := by
          rw [hM₁_eq, minor2_mul, minor2_signedPermOf]
          simp
        rw [h01₁, zero_mul, sub_zero] at heq
        rw [heq] at hd
        apply hcollin.2.2
        rcases hdet_pm with h | h
        · simpa [h] using hd
        · rw [h, mul_neg_one] at hd; exact dvd_neg.mp hd
      have hndiv02 : ¬ (3 : ℤ) ∣ M₁ 0 0 * M₁ 2 1 := by
        intro hd
        have heq : M₁ 0 0 * M₁ 2 1 - M₁ 0 1 * M₁ 2 0 =
            (M 0 0 * M 2 1 - M 0 1 * M 2 0) * U.det := by
          rw [hM₁_eq, minor2_mul, minor2_signedPermOf]
          simp
        rw [h01₁, zero_mul, sub_zero] at heq
        rw [heq] at hd
        apply hcollin.2.1
        rcases hdet_pm with h | h
        · simpa [h] using hd
        · rw [h, mul_neg_one] at hd; exact dvd_neg.mp hd
      have h11_nd : ((M₁ 1 1 : ℤ) : ZMod 3) ≠ 0 := fun h =>
        hndiv01 (dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h) _)
      have h21_nd : ((M₁ 2 1 : ℤ) : ZMod 3) ≠ 0 := fun h =>
        hndiv02 (dvd_mul_of_dvd_right ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h) _)
      have hmod : (3 : ℤ) ∣ M₁ 1 1 - M₁ 2 1 ∨ (3 : ℤ) ∣ M₁ 1 1 + M₁ 2 1 := by
        rcases zmod3_nonzero_sub_or_add _ _ h11_nd h21_nd with hs | ha
        · left
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by simpa using hs)
        · right
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (by simpa using ha)
      exact hfix_sign M₁ hnz₁ hiso₁ hdiv₁ hrank₁ h00₁ h01₁ hmod

/-- General MHNF reduction for rank-two `3 × 2` matrices without zero rows: every `3 × 2` integer
matrix without zero rows and with full column rank `2` is SACG-isomorphic to a matrix in MHNF,
preserving divisibility of a row by `3`. -/
theorem exists_mhnf_iso (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hnz : ¬ HasZeroRow M) (hrank : HasFullColRank3x2 M) :
    ∃ M' : Matrix (Fin 3) (Fin 2) ℤ,
      IsMHNF M' ∧ SACGIso M M' ∧ (RowDivBy M 3 → RowDivBy M' 3) := by
  rcases exists_top_row_ready_aux M hnz with
    ⟨M₁, hnz₁, hiso₁, hdiv₁, hrank₁, h00₁, h01₁, hdiv3₁⟩
  have hcol1 : M₁ 1 1 ≠ 0 ∨ M₁ 2 1 ≠ 0 := by
    by_contra h
    push Not at h
    have hr := hrank₁.mp hrank
    rw [hasFullColRank3x2_iff] at hr
    simp [h01₁, h.1, h.2] at hr
  rcases exists_mhnf_iso_of_top_row_ready_aux M₁ hnz₁ h00₁ h01₁ hdiv3₁ hcol1 with
    ⟨M', hmhnf, hiso₂, hdiv₂, _, _⟩
  exact ⟨M', hmhnf, sacgIso_trans hiso₁ hiso₂, fun h3 => (hdiv₂ 3).mp ((hdiv₁ 3).mp h3)⟩

/-- Dichotomy for arbitrary `3 × 2` matrices without zero rows: either `M` is SACG-isomorphic to
a `3 × 2` matrix in MHNF, or `M` has column rank `1` and is SACG-isomorphic to a `3 × 1` matrix,
preserving divisibility of a row by `3` in both branches. -/
theorem exists_mhnf_or_rankOne_iso (M : Matrix (Fin 3) (Fin 2) ℤ) (hnz : ¬ HasZeroRow M) :
    (∃ M' : Matrix (Fin 3) (Fin 2) ℤ,
      IsMHNF M' ∧ SACGIso M M' ∧ (RowDivBy M 3 → RowDivBy M' 3)) ∨
    (∃ M₁ : Matrix (Fin 3) (Fin 1) ℤ,
      SACGIso M M₁ ∧ (RowDivBy M 3 → RowDivBy M₁ 3)) := by
  by_cases hrank : HasFullColRank3x2 M
  · exact Or.inl (exists_mhnf_iso M hnz hrank)
  · right
    rcases exists_top_row_ready_aux M hnz with
      ⟨M₁, _, hiso₁, hdiv₁, hrank₁, h00₁, h01₁, _⟩
    have hnr : ¬ HasFullColRank3x2 M₁ := fun h => hrank (hrank₁.mpr h)
    rw [hasFullColRank3x2_iff] at hnr
    push Not at hnr
    have h11 : M₁ 1 1 = 0 := by
      have h := hnr.1
      rw [h01₁, zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (ne_of_gt h00₁)
    have h21 : M₁ 2 1 = 0 := by
      have h := hnr.2.1
      rw [h01₁, zero_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (ne_of_gt h00₁)
    let M₀ : Matrix (Fin 3) (Fin 1) ℤ := M₁.submatrix id (Fin.succAbove (1 : Fin 2))
    have hred : (fun i => M₁ i 1) ∈ colSpan M₀ := by
      have hzero : (fun i => M₁ i 1) = 0 := by
        ext i; fin_cases i <;> [exact h01₁; exact h11; exact h21]
      rw [hzero]
      exact zero_mem _
    refine ⟨M₀, sacgIso_trans hiso₁ (sacgIso_deleteRedundantCol M₁ 1 hred), fun h3 => ?_⟩
    have h3' := (hdiv₁ 3).mp h3
    rw [rowDivBy_iff] at h3' ⊢
    rcases h3' with ⟨i, hi⟩
    refine ⟨i, fun j => ?_⟩
    fin_cases j
    exact hi 0

/-! ### Section 3: Exceptional `3 × 2` Families and Triangle-Forcing Lower Bounds -/

/-- Predicate characterizing the six exceptional `3 × 2` MHNF matrix families with chromatic
number `4`. -/
def IsExceptional3x2 (M : Matrix (Fin 3) (Fin 2) ℤ) : Prop :=
  (∃ k : ℤ, 0 < k ∧ M 0 0 = 1 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 1 ∧
    (M 2 0 = 3 * k ∨ M 2 0 = -3 * k) ∧ M 2 1 = 1 + 3 * k) ∨
  (∃ k : ℤ, 0 < k ∧ M 0 0 = 1 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = -1 ∧
    (M 2 0 = 3 * k ∨ M 2 0 = -3 * k) ∧ M 2 1 = -1 + 3 * k) ∨
  (∃ k : ℤ, 0 < k ∧ M 0 0 = 1 ∧ M 0 1 = 0 ∧ M 1 0 = -1 ∧ M 1 1 = 2 ∧
    M 2 0 = -1 - 3 * k ∧ M 2 1 = 2 + 3 * k) ∨
  (∃ k : ℤ, 0 < k ∧ M 0 0 = 1 ∧ M 0 1 = 0 ∧ M 1 0 = -1 ∧ M 1 1 = -2 ∧
    M 2 0 = -1 + 3 * k ∧ M 2 1 = -2 + 3 * k) ∨
  (∃ b : ℤ, M 0 0 = 1 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = -1 ∧
    M 2 0 = 3 * b ∧ M 2 1 = 2) ∨
  (∃ a k : ℤ, ¬ ((3 : ℤ) ∣ a) ∧ 0 < k ∧ M 0 0 = 1 ∧ M 0 1 = 0 ∧
    M 1 0 = -1 ∧ M 1 1 = a ∧ M 2 0 = -1 ∧ M 2 1 = a + 3 * (k - 1))

lemma isExceptional3x2_iff (M : Matrix (Fin 3) (Fin 2) ℤ) :
    IsExceptional3x2 M ↔
      (∃ k : ℤ, 0 < k ∧ M 0 0 = 1 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 1 ∧
        (M 2 0 = 3 * k ∨ M 2 0 = -3 * k) ∧ M 2 1 = 1 + 3 * k) ∨
      (∃ k : ℤ, 0 < k ∧ M 0 0 = 1 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = -1 ∧
        (M 2 0 = 3 * k ∨ M 2 0 = -3 * k) ∧ M 2 1 = -1 + 3 * k) ∨
      (∃ k : ℤ, 0 < k ∧ M 0 0 = 1 ∧ M 0 1 = 0 ∧ M 1 0 = -1 ∧ M 1 1 = 2 ∧
        M 2 0 = -1 - 3 * k ∧ M 2 1 = 2 + 3 * k) ∨
      (∃ k : ℤ, 0 < k ∧ M 0 0 = 1 ∧ M 0 1 = 0 ∧ M 1 0 = -1 ∧ M 1 1 = -2 ∧
        M 2 0 = -1 + 3 * k ∧ M 2 1 = -2 + 3 * k) ∨
      (∃ b : ℤ, M 0 0 = 1 ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = -1 ∧
        M 2 0 = 3 * b ∧ M 2 1 = 2) ∨
      (∃ a k : ℤ, ¬ ((3 : ℤ) ∣ a) ∧ 0 < k ∧ M 0 0 = 1 ∧ M 0 1 = 0 ∧
        M 1 0 = -1 ∧ M 1 1 = a ∧ M 2 0 = -1 ∧ M 2 1 = a + 3 * (k - 1)) := by rfl

/-- None of the six exceptional `3 × 2` MHNF families has a row divisible by `3`. -/
theorem not_rowDivBy_three_of_isExceptional3x2 {M : Matrix (Fin 3) (Fin 2) ℤ}
    (hex : IsExceptional3x2 M) : ¬ RowDivBy M 3 := by
  rw [rowDivBy_iff]
  rintro ⟨i, hi⟩
  have h0 := hi 0
  have h1 := hi 1
  rw [isExceptional3x2_iff] at hex
  rcases hex with
      ⟨k, _, h00, _, _, h11, _, h21⟩ |
      ⟨k, _, h00, _, _, h11, _, h21⟩ |
      ⟨k, _, h00, _, _, h11, _, h21⟩ |
      ⟨k, _, h00, _, _, h11, _, h21⟩ |
      ⟨b, h00, _, _, h11, _, h21⟩ |
      ⟨a, k, hna, _, h00, _, _, h11, _, h21⟩
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 h1
    · rw [h00] at h0; omega
    · rw [h11] at h1; omega
    · rw [h21] at h1; omega
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 h1
    · rw [h00] at h0; omega
    · rw [h11] at h1; omega
    · rw [h21] at h1; omega
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 h1
    · rw [h00] at h0; omega
    · rw [h11] at h1; omega
    · rw [h21] at h1; omega
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 h1
    · rw [h00] at h0; omega
    · rw [h11] at h1; omega
    · rw [h21] at h1; omega
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 h1
    · rw [h00] at h0; omega
    · rw [h11] at h1; omega
    · rw [h21] at h1; omega
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 h1
    · rw [h00] at h0; omega
    · rw [h11] at h1; exact hna h1
    · rw [h21] at h1; exact hna (by omega)

private lemma zmod3_triangle_unique {a b c d : ZMod 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hdc : d ≠ c) : d = b := by
  decide +revert

private lemma zmod3_triangle_step {a b c : ZMod 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : c - a = 2 * (b - a) := by
  decide +revert

private lemma zmod3_of_fin3_inj {x y : Fin 3}
    (h : ((x.val : ℤ) : ZMod 3) = ((y.val : ℤ) : ZMod 3)) : x = y := by
  fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h (by decide)

/-- Core triangle-forcing period-3 lemma: if generators `g₁, g₂, g₃ ∈ S` satisfy `g₁ + g₂ = g₃`,
then any proper `3`-coloring `c : G → Fin 3` of `Cay(G, S)` restricts to an affine linear map
with nonzero step `δ : ZMod 3` on the subgroup `⟨g₁, g₂⟩`. -/
theorem cayley_triangle_period_three {G : Type*} [AddCommGroup G] {S : Set G}
    {g₁ g₂ g₃ : G} (hg₁ : g₁ ∈ S) (hg₂ : g₂ ∈ S) (hg₃ : g₃ ∈ S) (hadd : g₁ + g₂ = g₃)
    {c : G → Fin 3} (hc : ∀ u v : G, v - u ∈ S → c u ≠ c v) :
    ∃ δ : ZMod 3, δ ≠ 0 ∧ ∀ m n : ℤ,
      (((c (m • g₁ + n • g₂)).val : ℤ) : ZMod 3) =
        ((c 0).val : ℤ) + ((m + n : ℤ) : ZMod 3) * δ := by
  let f : G → ZMod 3 := fun u => ((c u).val : ℤ)
  have hf_ne : ∀ u v : G, v - u ∈ S → f u ≠ f v := fun u v h heq =>
    hc u v h (zmod3_of_fin3_inj heq)
  have h12 : ∀ u : G, f (u + g₂) = f (u + g₁) := fun u => by
    apply zmod3_triangle_unique (a := f u) (b := f (u + g₁)) (c := f (u + g₃))
    · exact hf_ne u (u + g₁) (by simpa using hg₁)
    · exact hf_ne u (u + g₃) (by simpa using hg₃)
    · exact hf_ne (u + g₁) (u + g₃) (by
        have : u + g₃ - (u + g₁) = g₂ := by rw [← hadd]; abel
        rwa [this])
    · exact hf_ne u (u + g₂) (by simpa using hg₂)
    · exact hf_ne (u + g₂) (u + g₃) (by
        have : u + g₃ - (u + g₂) = g₁ := by rw [← hadd]; abel
        rwa [this])
  have h13 : ∀ u : G, f (u + g₃) - f u = 2 * (f (u + g₁) - f u) := fun u => by
    apply zmod3_triangle_step
    · exact hf_ne u (u + g₁) (by simpa using hg₁)
    · exact hf_ne u (u + g₃) (by simpa using hg₃)
    · exact hf_ne (u + g₁) (u + g₃) (by
        have : u + g₃ - (u + g₁) = g₂ := by rw [← hadd]; abel
        rwa [this])
  let δfn : G → ZMod 3 := fun u => f (u + g₁) - f u
  have hδ_g₁ : ∀ u : G, δfn (u + g₁) = δfn u := fun u => by
    dsimp only [δfn]
    rw [← h12 (u + g₁), add_assoc, hadd]
    have h := h13 u
    calc f (u + g₃) - f (u + g₁)
        = (f (u + g₃) - f u) - (f (u + g₁) - f u) := by ring
      _ = 2 * (f (u + g₁) - f u) - (f (u + g₁) - f u) := by rw [h]
      _ = f (u + g₁) - f u := by ring
  have hδ_g₂ : ∀ u : G, δfn (u + g₂) = δfn u := fun u => by
    dsimp only [δfn]
    have hcomm : u + g₂ + g₁ = u + g₃ := by rw [← hadd]; abel
    rw [hcomm, h12 u]
    have h := h13 u
    calc f (u + g₃) - f (u + g₁)
        = (f (u + g₃) - f u) - (f (u + g₁) - f u) := by ring
      _ = 2 * (f (u + g₁) - f u) - (f (u + g₁) - f u) := by rw [h]
      _ = f (u + g₁) - f u := by ring
  set δ : ZMod 3 := δfn 0
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have heq : f (0 + g₁) = f 0 := sub_eq_zero.mp h0
    exact hf_ne 0 (0 + g₁) (by simpa using hg₁) heq.symm
  have hstep1 : ∀ (u : G), δfn u = δ → ∀ m : ℤ,
      δfn (u + m • g₁) = δ ∧ f (u + m • g₁) = f u + (m : ZMod 3) * δ := by
    intro u hu m
    induction m using Int.induction_on with
    | zero => simp [hu]
    | succ k ih =>
      have heq : u + ((k : ℤ) + 1) • g₁ = (u + (k : ℤ) • g₁) + g₁ := by
        rw [add_zsmul, one_zsmul, add_assoc]
      rw [heq, hδ_g₁, ih.1]
      refine ⟨rfl, ?_⟩
      have hstep : f (u + (k : ℤ) • g₁ + g₁) = f (u + (k : ℤ) • g₁) + δfn (u + (k : ℤ) • g₁) := by
        dsimp only [δfn]; ring
      rw [hstep, ih.1, ih.2]
      push_cast
      ring
    | pred k ih =>
      have hback : (u + (-(k : ℤ) - 1) • g₁) + g₁ = u + (-(k : ℤ)) • g₁ := by
        rw [add_assoc]
        congr 1
        calc (-(k : ℤ) - 1) • g₁ + g₁
            = (-(k : ℤ) - 1) • g₁ + (1 : ℤ) • g₁ := by rw [one_zsmul]
          _ = (-(k : ℤ) - 1 + 1) • g₁ := (add_zsmul g₁ _ _).symm
          _ = (-(k : ℤ)) • g₁ := by ring_nf
      have hδp : δfn (u + (-(k : ℤ) - 1) • g₁) = δ := by
        have := hδ_g₁ (u + (-(k : ℤ) - 1) • g₁)
        rw [hback, ih.1] at this
        exact this.symm
      refine ⟨hδp, ?_⟩
      have hstep : f (u + (-(k : ℤ)) • g₁) - f (u + (-(k : ℤ) - 1) • g₁) = δ := by
        rw [← hback]; exact hδp
      have hf' : f (u + (-(k : ℤ) - 1) • g₁) = f (u + (-(k : ℤ)) • g₁) - δ := by
        rw [← hstep]; ring
      rw [hf', ih.2]
      push_cast
      ring
  have hstep2 : ∀ (u : G), δfn u = δ → ∀ n : ℤ,
      δfn (u + n • g₂) = δ ∧ f (u + n • g₂) = f u + (n : ZMod 3) * δ := by
    intro u hu n
    induction n using Int.induction_on with
    | zero => simp [hu]
    | succ k ih =>
      have heq : u + ((k : ℤ) + 1) • g₂ = (u + (k : ℤ) • g₂) + g₂ := by
        rw [add_zsmul, one_zsmul, add_assoc]
      rw [heq, hδ_g₂, ih.1]
      refine ⟨rfl, ?_⟩
      have hstep : f (u + (k : ℤ) • g₂ + g₂) = f (u + (k : ℤ) • g₂) + δfn (u + (k : ℤ) • g₂) := by
        rw [h12]; dsimp only [δfn]; ring
      rw [hstep, ih.1, ih.2]
      push_cast
      ring
    | pred k ih =>
      have hback : (u + (-(k : ℤ) - 1) • g₂) + g₂ = u + (-(k : ℤ)) • g₂ := by
        rw [add_assoc]
        congr 1
        calc (-(k : ℤ) - 1) • g₂ + g₂
            = (-(k : ℤ) - 1) • g₂ + (1 : ℤ) • g₂ := by rw [one_zsmul]
          _ = (-(k : ℤ) - 1 + 1) • g₂ := (add_zsmul g₂ _ _).symm
          _ = (-(k : ℤ)) • g₂ := by ring_nf
      have hδp : δfn (u + (-(k : ℤ) - 1) • g₂) = δ := by
        have := hδ_g₂ (u + (-(k : ℤ) - 1) • g₂)
        rw [hback, ih.1] at this
        exact this.symm
      refine ⟨hδp, ?_⟩
      have hstep : f (u + (-(k : ℤ)) • g₂) - f (u + (-(k : ℤ) - 1) • g₂) = δ := by
        rw [← hback, h12]; exact hδp
      have hf' : f (u + (-(k : ℤ) - 1) • g₂) = f (u + (-(k : ℤ)) • g₂) - δ := by
        rw [← hstep]; ring
      rw [hf', ih.2]
      push_cast
      ring
  refine ⟨δ, hδ_ne, fun m n => ?_⟩
  have h1 := hstep1 0 rfl m
  have h2 := hstep2 (0 + m • g₁) h1.1 n
  change f (m • g₁ + n • g₂) = f 0 + ((m + n : ℤ) : ZMod 3) * δ
  rw [show m • g₁ + n • g₂ = (0 + m • g₁) + n • g₂ by simp, h2.2, h1.2]
  push_cast
  ring

private lemma sacg_col_rel {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (j : Fin r) :
    (∑ i : Fin m, M i j • sacgMk M (Pi.single i 1)) = 0 := by
  have hcol : (fun i => M i j) ∈ colSpan M := by
    rw [colSpan_def]; exact AddSubgroup.subset_closure ⟨j, rfl⟩
  have hsum : (∑ i : Fin m, M i j • Pi.single i (1 : ℤ)) = fun i => M i j := by
    ext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hmap : (∑ i : Fin m, M i j • sacgMk M (Pi.single i 1)) =
      sacgMk M (∑ i : Fin m, M i j • Pi.single i (1 : ℤ)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_zsmul (sacgMk M) _ _).symm
  rw [hmap, hsum, sacgMk_def]
  exact (QuotientAddGroup.eq_zero_iff _).mpr hcol

private lemma sacgGen_pos {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (i : Fin m) :
    sacgMk M (Pi.single i 1) ∈ sacgGenSet M :=
  (sacgGenSet_mem_iff M _).mpr ⟨i, Or.inl rfl⟩

private lemma sacgGen_neg {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (i : Fin m) :
    -sacgMk M (Pi.single i 1) ∈ sacgGenSet M :=
  (sacgGenSet_mem_iff M _).mpr ⟨i, Or.inr rfl⟩

private lemma zmod3_mul_eq_zero_of_ne_zero {a δ : ZMod 3} (hδ : δ ≠ 0) (h : a * δ = 0) :
    a = 0 := by
  decide +revert

/-- When an L-shaped `3 × 2` matrix satisfies `y₁₁ = y₂₁ = -y₃₁ = 1`, `y₁₂ = y₂₂ = 0`, and
`3 ∤ y₃₂`, its standardized Abelian Cayley graph is not `3`-colorable. -/
theorem lShaped_not_colorable_three (M : Matrix (Fin 3) (Fin 2) ℤ)
    (h00 : M 0 0 = 1) (h01 : M 0 1 = 0) (h10 : M 1 0 = 1) (h11 : M 1 1 = 0)
    (h20 : M 2 0 = -1) (hndiv : ¬ (3 : ℤ) ∣ M 2 1) :
    ¬ CayleyColorable (SACGGroup M) (sacgGenSet M) 3 := by
  rw [cayleyColorable_iff]
  rintro ⟨c, hc⟩
  set e₀ := sacgMk M (Pi.single 0 1)
  set e₁ := sacgMk M (Pi.single 1 1)
  set e₂ := sacgMk M (Pi.single 2 1)
  have hrel0 : e₀ + e₁ - e₂ = 0 := by
    have h := sacg_col_rel M 0
    simp only [Fin.sum_univ_three, h00, h10, h20, one_zsmul, neg_one_zsmul] at h
    simpa [sub_eq_add_neg, add_assoc] using h
  have hrel1 : M 2 1 • e₂ = 0 := by
    have h := sacg_col_rel M 1
    simp only [Fin.sum_univ_three, h01, h11, zero_zsmul, zero_add] at h
    exact h
  have hadd : e₀ + e₁ = e₂ := sub_eq_zero.mp hrel0
  rcases cayley_triangle_period_three (sacgGen_pos M 0) (sacgGen_pos M 1) (sacgGen_pos M 2)
    hadd hc with ⟨δ, hδ, hlin⟩
  have hzero := hlin (M 2 1) (M 2 1)
  have hpt : M 2 1 • e₀ + M 2 1 • e₁ = 0 := by
    rw [← smul_add, hadd, hrel1]
  rw [hpt] at hzero
  have hz : ((M 2 1 + M 2 1 : ℤ) : ZMod 3) * δ = 0 := by simpa using hzero.symm
  have h2y : ((2 * M 2 1 : ℤ) : ZMod 3) = 0 := by
    have := zmod3_mul_eq_zero_of_ne_zero hδ hz
    rwa [show M 2 1 + M 2 1 = 2 * M 2 1 by ring] at this
  have hdvd : (3 : ℤ) ∣ 2 * M 2 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h2y
  exact hndiv (by omega)

/-- None of the six exceptional `3 × 2` MHNF matrix families is `3`-colorable. -/
theorem exceptional3x2_not_colorable_three (M : Matrix (Fin 3) (Fin 2) ℤ)
    (hex : IsExceptional3x2 M) :
    ¬ CayleyColorable (SACGGroup M) (sacgGenSet M) 3 := by
  rw [cayleyColorable_iff]
  rintro ⟨c, hc⟩
  set e₀ := sacgMk M (Pi.single 0 1)
  set e₁ := sacgMk M (Pi.single 1 1)
  set e₂ := sacgMk M (Pi.single 2 1)
  have hr0 : M 0 0 • e₀ + M 1 0 • e₁ + M 2 0 • e₂ = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using sacg_col_rel M 0
  have hr1 : M 0 1 • e₀ + M 1 1 • e₁ + M 2 1 • e₂ = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using sacg_col_rel M 1
  rw [isExceptional3x2_iff] at hex
  rcases hex with
      ⟨k, _, h00, h01, h10, h11, h20, h21⟩ |
      ⟨k, _, h00, h01, h10, h11, h20, h21⟩ |
      ⟨k, _, h00, h01, h10, h11, h20, h21⟩ |
      ⟨k, _, h00, h01, h10, h11, h20, h21⟩ |
      ⟨b, h00, h01, h10, h11, h20, h21⟩ |
      ⟨a, k, hna, _, h00, h01, h10, h11, h20, h21⟩
  · -- Case 1: `[[1,0],[0,1],[±3k, 1+3k]]`
    rw [h01, h11, h21, zero_zsmul, zero_add, one_zsmul] at hr1
    rcases h20 with h20 | h20
    · rw [h00, h10, h20, one_zsmul, zero_zsmul, add_zero] at hr0
      have hadd : e₂ + (-e₀) = -e₁ := by
        have h1 : -e₀ = (3 * k) • e₂ := (eq_neg_of_add_eq_zero_right hr0).symm
        have h2 : -e₁ = (1 + 3 * k) • e₂ := (eq_neg_of_add_eq_zero_right hr1).symm
        rw [h1, h2, add_zsmul, one_zsmul]
      rcases cayley_triangle_period_three (sacgGen_pos M 2) (sacgGen_neg M 0) (sacgGen_neg M 1)
        hadd hc with ⟨δ, _, hlin⟩
      have hpt : (3 * k) • e₂ + (0 : ℤ) • (-e₀) = -e₀ := by
        simp only [zero_zsmul, add_zero]
        exact eq_neg_of_add_eq_zero_right hr0
      have heq := hlin (3 * k) 0
      rw [hpt] at heq
      have hmul0 : (((3 * k + 0 : ℤ) : ZMod 3)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ⟨k, by ring⟩
      rw [hmul0, zero_mul, add_zero] at heq
      exact hc 0 (-e₀) (by simpa using sacgGen_neg M 0) (zmod3_of_fin3_inj heq.symm)
    · rw [h00, h10, h20, one_zsmul, zero_zsmul, add_zero] at hr0
      have hadd : e₂ + e₀ = -e₁ := by
        have h1 : e₀ = (3 * k) • e₂ := by
          have h' : e₀ + (-(3 * k)) • e₂ = 0 := by simpa [neg_mul] using hr0
          rw [neg_zsmul, ← sub_eq_add_neg] at h'
          exact sub_eq_zero.mp h'
        have h2 : -e₁ = (1 + 3 * k) • e₂ := (eq_neg_of_add_eq_zero_right hr1).symm
        rw [h1, h2, add_zsmul, one_zsmul]
      rcases cayley_triangle_period_three (sacgGen_pos M 2) (sacgGen_pos M 0) (sacgGen_neg M 1)
        hadd hc with ⟨δ, _, hlin⟩
      have hpt : (3 * k) • e₂ + (0 : ℤ) • e₀ = e₀ := by
        simp only [zero_zsmul, add_zero]
        have h' : e₀ + (-(3 * k)) • e₂ = 0 := by simpa [neg_mul] using hr0
        rw [neg_zsmul, ← sub_eq_add_neg] at h'
        exact (sub_eq_zero.mp h').symm
      have heq := hlin (3 * k) 0
      rw [hpt] at heq
      have hmul0 : (((3 * k + 0 : ℤ) : ZMod 3)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ⟨k, by ring⟩
      rw [hmul0, zero_mul, add_zero] at heq
      exact hc 0 e₀ (by simpa using sacgGen_pos M 0) (zmod3_of_fin3_inj heq.symm)
  · -- Case 2: `[[1,0],[0,-1],[±3k, -1+3k]]`
    rw [h01, h11, h21, zero_zsmul, zero_add, neg_one_zsmul] at hr1
    have he1 : e₁ = (-1 + 3 * k) • e₂ := by
      have : (-1 + 3 * k) • e₂ - e₁ = 0 := by simpa [sub_eq_add_neg, add_comm] using hr1
      exact (sub_eq_zero.mp this).symm
    rcases h20 with h20 | h20
    · rw [h00, h10, h20, one_zsmul, zero_zsmul, add_zero] at hr0
      have he0 : -e₀ = (3 * k) • e₂ := (eq_neg_of_add_eq_zero_right hr0).symm
      have hadd : e₂ + e₁ = -e₀ := by
        calc e₂ + e₁ = (1 : ℤ) • e₂ + (-1 + 3 * k) • e₂ := by rw [one_zsmul, he1]
          _ = (1 + (-1 + 3 * k)) • e₂ := (add_zsmul _ _ _).symm
          _ = -e₀ := by rw [he0]; congr 1; ring
      rcases cayley_triangle_period_three (sacgGen_pos M 2) (sacgGen_pos M 1) (sacgGen_neg M 0)
        hadd hc with ⟨δ, _, hlin⟩
      have heq := hlin (3 * k) 0
      rw [zero_zsmul, add_zero, ← he0] at heq
      have hmul0 : (((3 * k + 0 : ℤ) : ZMod 3)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ⟨k, by ring⟩
      rw [hmul0, zero_mul, add_zero] at heq
      exact hc 0 (-e₀) (by simpa using sacgGen_neg M 0) (zmod3_of_fin3_inj heq.symm)
    · rw [h00, h10, h20, one_zsmul, zero_zsmul, add_zero] at hr0
      have he0 : e₀ = (3 * k) • e₂ := by
        have h' : e₀ + (-(3 * k)) • e₂ = 0 := by simpa [neg_mul] using hr0
        rw [neg_zsmul, ← sub_eq_add_neg] at h'
        exact sub_eq_zero.mp h'
      have hadd : e₂ + e₁ = e₀ := by
        calc e₂ + e₁ = (1 : ℤ) • e₂ + (-1 + 3 * k) • e₂ := by rw [one_zsmul, he1]
          _ = (1 + (-1 + 3 * k)) • e₂ := (add_zsmul _ _ _).symm
          _ = e₀ := by rw [he0]; congr 1; ring
      rcases cayley_triangle_period_three (sacgGen_pos M 2) (sacgGen_pos M 1) (sacgGen_pos M 0)
        hadd hc with ⟨δ, _, hlin⟩
      have heq := hlin (3 * k) 0
      rw [zero_zsmul, add_zero, ← he0] at heq
      have hmul0 : (((3 * k + 0 : ℤ) : ZMod 3)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ⟨k, by ring⟩
      rw [hmul0, zero_mul, add_zero] at heq
      exact hc 0 e₀ (by simpa using sacgGen_pos M 0) (zmod3_of_fin3_inj heq.symm)
  · -- Case 3: `[[1,0],[-1,2],[-1-3k, 2+3k]]`
    rw [h00, h10, h20, one_zsmul, neg_one_zsmul] at hr0
    rw [h01, h11, h21, zero_zsmul, zero_add] at hr1
    have hadd : e₁ + e₂ = -e₀ := by
      have hsum : (e₀ + -e₁ + (-1 - 3 * k) • e₂) + ((2 : ℤ) • e₁ + (2 + 3 * k) • e₂) = 0 := by
        rw [hr0, hr1, add_zero]
      have hsimpl : e₀ + (e₁ + e₂) = 0 := by
        have h21' : (-1 - 3 * k) • e₂ + (2 + 3 * k) • e₂ = e₂ := by
          rw [← add_zsmul]; norm_num
        have h11' : -e₁ + (2 : ℤ) • e₁ = e₁ := by
          rw [← neg_one_zsmul e₁, ← add_zsmul]; norm_num
        calc e₀ + (e₁ + e₂)
            = e₀ + (-e₁ + (2 : ℤ) • e₁) + ((-1 - 3 * k) • e₂ + (2 + 3 * k) • e₂) := by
              rw [h11', h21', add_assoc]
          _ = (e₀ + -e₁ + (-1 - 3 * k) • e₂) + ((2 : ℤ) • e₁ + (2 + 3 * k) • e₂) := by abel
          _ = 0 := hsum
      exact eq_neg_of_add_eq_zero_right hsimpl
    rcases cayley_triangle_period_three (sacgGen_pos M 1) (sacgGen_pos M 2) (sacgGen_neg M 0)
      hadd hc with ⟨δ, hδ, hlin⟩
    have heq := hlin 2 (2 + 3 * k)
    rw [hr1] at heq
    have hz : ((2 + (2 + 3 * k) : ℤ) : ZMod 3) * δ = 0 := by simpa using heq.symm
    have h4 := zmod3_mul_eq_zero_of_ne_zero hδ hz
    have hdvd : (3 : ℤ) ∣ 2 + (2 + 3 * k) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h4
    omega
  · -- Case 4: `[[1,0],[-1,-2],[-1+3k, -2+3k]]`
    rw [h00, h10, h20, one_zsmul, neg_one_zsmul] at hr0
    rw [h01, h11, h21, zero_zsmul, zero_add] at hr1
    have hadd : e₁ + e₂ = -e₀ := by
      have hdiff : (e₀ + -e₁ + (-1 + 3 * k) • e₂) - ((-2 : ℤ) • e₁ + (-2 + 3 * k) • e₂) = 0 := by
        rw [hr0, hr1, sub_self]
      have hsimpl : e₀ + (e₁ + e₂) = 0 := by
        have h21' : (-1 + 3 * k) • e₂ - (-2 + 3 * k) • e₂ = e₂ := by
          rw [sub_eq_add_neg, ← neg_zsmul, ← add_zsmul]
          have : (-1 + 3 * k) + -(-2 + 3 * k) = 1 := by ring
          rw [this, one_zsmul]
        have h11' : -e₁ - (-2 : ℤ) • e₁ = e₁ := by
          rw [sub_eq_add_neg, ← neg_one_zsmul e₁, ← neg_zsmul, ← add_zsmul]
          norm_num
        calc e₀ + (e₁ + e₂)
            = e₀ + (-e₁ - (-2 : ℤ) • e₁) + ((-1 + 3 * k) • e₂ - (-2 + 3 * k) • e₂) := by
              rw [h11', h21', add_assoc]
          _ = (e₀ + -e₁ + (-1 + 3 * k) • e₂) - ((-2 : ℤ) • e₁ + (-2 + 3 * k) • e₂) := by abel
          _ = 0 := hdiff
      exact eq_neg_of_add_eq_zero_right hsimpl
    rcases cayley_triangle_period_three (sacgGen_pos M 1) (sacgGen_pos M 2) (sacgGen_neg M 0)
      hadd hc with ⟨δ, hδ, hlin⟩
    have heq := hlin (-2) (-2 + 3 * k)
    rw [hr1] at heq
    have hz : ((-2 + (-2 + 3 * k) : ℤ) : ZMod 3) * δ = 0 := by simpa using heq.symm
    have h4 := zmod3_mul_eq_zero_of_ne_zero hδ hz
    have hdvd : (3 : ℤ) ∣ -2 + (-2 + 3 * k) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h4
    omega
  · -- Case 5: `[[1,0],[0,-1],[3b, 2]]`
    rw [h00, h10, h20, one_zsmul, zero_zsmul, add_zero] at hr0
    rw [h01, h11, h21, zero_zsmul, zero_add, neg_one_zsmul] at hr1
    have hadd : e₂ + e₂ = e₁ := by
      have h2 : (2 : ℤ) • e₂ = e₁ := by
        have : (2 : ℤ) • e₂ - e₁ = 0 := by simpa [sub_eq_add_neg, add_comm] using hr1
        exact sub_eq_zero.mp this
      rw [← h2, two_zsmul]
    rcases cayley_triangle_period_three (sacgGen_pos M 2) (sacgGen_pos M 2) (sacgGen_pos M 1)
      hadd hc with ⟨δ, _, hlin⟩
    have he0 : -e₀ = (3 * b) • e₂ := (eq_neg_of_add_eq_zero_right hr0).symm
    have heq := hlin (3 * b) 0
    rw [zero_zsmul, add_zero, ← he0] at heq
    have hmul0 : (((3 * b + 0 : ℤ) : ZMod 3)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr ⟨b, by ring⟩
    rw [hmul0, zero_mul, add_zero] at heq
    exact hc 0 (-e₀) (by simpa using sacgGen_neg M 0) (zmod3_of_fin3_inj heq.symm)
  · -- Case 6: `[[1,0],[-1,a],[-1, a+3(k-1)]]` with `3 ∤ a`
    rw [h00, h10, h20, one_zsmul, neg_one_zsmul] at hr0
    rw [h01, h11, h21, zero_zsmul, zero_add] at hr1
    have hadd : e₁ + e₂ = e₀ := by
      have h : e₀ - (e₁ + e₂) = 0 := by
        calc e₀ - (e₁ + e₂) = e₀ + -e₁ + -e₂ := by abel
          _ = 0 := by simpa using hr0
      exact (sub_eq_zero.mp h).symm
    rcases cayley_triangle_period_three (sacgGen_pos M 1) (sacgGen_pos M 2) (sacgGen_pos M 0)
      hadd hc with ⟨δ, hδ, hlin⟩
    have heq := hlin a (a + 3 * (k - 1))
    rw [hr1] at heq
    have hz : ((a + (a + 3 * (k - 1)) : ℤ) : ZMod 3) * δ = 0 := by simpa using heq.symm
    have h0 := zmod3_mul_eq_zero_of_ne_zero hδ hz
    have hdvd : (3 : ℤ) ∣ a + (a + 3 * (k - 1)) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
    exact hna (by omega)

/-- When a `4 × 2` integer matrix has the exceptional form `[[1, a], [1, b], [1, c], [0, 1]]`
with `3 ∣ a + b + c`, its standardized Abelian Cayley graph is not `3`-colorable. -/
theorem exceptional4x2_not_colorable_three (M : Matrix (Fin 4) (Fin 2) ℤ) (a b c : ℤ)
    (h00 : M 0 0 = 1) (h01 : M 0 1 = a) (h10 : M 1 0 = 1) (h11 : M 1 1 = b)
    (h20 : M 2 0 = 1) (h21 : M 2 1 = c) (h30 : M 3 0 = 0) (h31 : M 3 1 = 1)
    (hdiv : (3 : ℤ) ∣ a + b + c) :
    ¬ CayleyColorable (SACGGroup M) (sacgGenSet M) 3 := by
  rw [cayleyColorable_iff]
  rintro ⟨col, hcol⟩
  set e₀ := sacgMk M (Pi.single 0 1)
  set e₁ := sacgMk M (Pi.single 1 1)
  set e₂ := sacgMk M (Pi.single 2 1)
  set e₃ := sacgMk M (Pi.single 3 1)
  have hr0 : e₀ + e₁ + e₂ = 0 := by
    have h := sacg_col_rel M 0
    simp only [Fin.sum_univ_four, h00, h10, h20, h30, one_zsmul, zero_zsmul, add_zero] at h
    exact h
  have hr1 : a • e₀ + b • e₁ + c • e₂ + e₃ = 0 := by
    have h := sacg_col_rel M 1
    simp only [Fin.sum_univ_four, h01, h11, h21, h31, one_zsmul] at h
    exact h
  have hadd : e₀ + e₁ = -e₂ := eq_neg_of_add_eq_zero_left hr0
  rcases cayley_triangle_period_three (sacgGen_pos M 0) (sacgGen_pos M 1) (sacgGen_neg M 2)
    hadd hcol with ⟨δ, _, hlin⟩
  have he3 : -e₃ = (a - c) • e₀ + (b - c) • e₁ := by
    have he2 : e₂ = -(e₀ + e₁) := eq_neg_of_add_eq_zero_right hr0
    have h1 : a • e₀ + b • e₁ + c • (-(e₀ + e₁)) = -e₃ := by
      rw [← he2]
      exact eq_neg_of_add_eq_zero_left hr1
    rw [← h1, smul_neg, smul_add, sub_zsmul, sub_zsmul]
    abel
  have heq := hlin (a - c) (b - c)
  rw [← he3] at heq
  have hsum3 : (3 : ℤ) ∣ (a - c) + (b - c) := by
    rcases hdiv with ⟨t, ht⟩
    exact ⟨t - c, by linarith⟩
  have hmul0 : (((a - c) + (b - c) : ℤ) : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hsum3
  rw [hmul0, zero_mul, add_zero] at heq
  exact hcol 0 (-e₃) (by simpa using sacgGen_neg M 3) (zmod3_of_fin3_inj heq.symm)

end

end Papers.arxiv_2511_03028
