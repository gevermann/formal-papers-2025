/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehua Lai, Lek-Heng Lim, Ke Ye, "Euclidean
   Distance Degree in Manifold Optimization", arXiv:2502.10336,
   https://arxiv.org/abs/2502.10336v1, DOI: https://doi.org/10.1137/25m1735032. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10336.GrassmannManifold
public import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Quadratic Models for Schubert Varieties (Theorem 4.4)

Formalization of the quadratic variety model `Ω_{a,b}(U, W)` in Section 4 of
Lai, Lim, and Ye, *Euclidean distance degree in manifold optimization* (`arXiv:2502.10336`):
* Block-diagonal embedding `schubertBlockDiag`, `schubertBottomRightBlock`, `schubertBlockEmbed`,
  and rotated coordinate matrix `schubertRotatedVarMatrix`;
* Quadratic affine variety `schubertQuadVariety` with exact characterizations of its real and
  complex loci (`schubertQuadVariety_realLocus_iff`, `schubertQuadVariety_complexLocus_iff`);
* **Theorem 4.4 (`grassmannEmbed_image_schubertVariety_eq`)**:
  `grassmannEmbed a b '' schubertVariety U W = (schubertQuadVariety hkl hlm hmn Q a b).realLocus`.

Corollary 4.5, Proposition 4.6, and Corollary 4.7 are formalized in
`Papers.arxiv_2502_10336.SchubertEDDegree`.

## Main declarations

* `schubertBlockDiag`, `schubertBottomRightBlock`, `schubertBlockEmbed`,
  `schubertRotatedVarMatrix`.
* `schubertQuadVariety`, `schubertQuadVariety_realLocus_iff`,
  `schubertQuadVariety_complexLocus_iff`.
* `grassmannEmbed_image_schubertVariety_eq` (Theorem 4.4).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.10336`):
* Section `\label{sec:Gr}`, Theorem `\label{thm:Schubert}` (`\label{eq:OmAB}`,
  `grassmannEmbed_image_schubertVariety_eq`).

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix Polynomial BigOperators InnerProductSpace

namespace Papers.arxiv_2502_10336

private theorem orthogonal_conj_cancel {n : ℕ} {R : Type*} [CommRing R]
    {Q : Matrix (Fin n) (Fin n) R} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) R)
    (M : Matrix (Fin n) (Fin n) R) : Qᵀ * (Q * M * Qᵀ) * Q = M := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) R).mp hQ
  calc Qᵀ * (Q * M * Qᵀ) * Q = (Qᵀ * Q) * M * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hQtQ, Matrix.one_mul, Matrix.mul_one]

private theorem map_orthogonalGroup_field {n : ℕ} {K : Type*} [Field K] [Algebra ℝ K]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Q.map (algebraMap ℝ K) ∈ Matrix.orthogonalGroup (Fin n) K := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have hm := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.map (algebraMap ℝ K))
    ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ)
  rw [Matrix.map_mul, Matrix.transpose_map] at hm
  rw [hm]; ext u v; simp [Matrix.one_apply, apply_ite]

private theorem sum_fin_block3 {k m n : ℕ} (_hkm : k ≤ m) (hmn : m ≤ n) {M : Type*}
    [AddCommMonoid M] (f : Fin n → M) (hf : ∀ r : Fin n, r.1 < k + (n - m) → f r = 0) :
    ∑ r : Fin n, f r = ∑ s : Fin (m - k), f ⟨k + (n - m) + s.1, by omega⟩ := by
  rw [← Finset.sum_subset (s₁ := Finset.univ.image fun s : Fin (m - k) ↦
      (⟨k + (n - m) + s.1, by omega⟩ : Fin n)) (Finset.subset_univ _)]
  · exact Finset.sum_image fun s₁ _ s₂ _ hs ↦ Fin.ext (by
      have := congrArg (Fin.val : Fin n → ℕ) hs; dsimp at this; omega)
  · refine fun r _ hr ↦ hf r (by
      by_contra hge
      exact hr (Finset.mem_image.2
        ⟨⟨r.1 - (k + (n - m)), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩))

/-! ### 1. Quadratic models for Schubert varieties (Theorem 4.4) -/

section SchubertQuadraticModel

/-- `3 × 3` block-diagonal matrix `diag(a I_k, b I_{n - m}, X)` with block sizes `k`, `n - m`, and
`m - k` (`k ≤ m ≤ n`). -/
def schubertBlockDiag {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) {R : Type*} [Zero R] (a b : R)
    (X : Matrix (Fin (m - k)) (Fin (m - k)) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if i.1 < k then
      if i = j then a else 0
    else if i.1 < k + (n - m) then
      if i = j then b else 0
    else if hj : k + (n - m) ≤ j.1 then
      X ⟨i.1 - (k + (n - m)), by omega⟩ ⟨j.1 - (k + (n - m)), by omega⟩
    else 0

/-- Entrywise expansion of `schubertBlockDiag`. -/
theorem schubertBlockDiag_apply {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) {R : Type*} [Zero R]
    (a b : R) (X : Matrix (Fin (m - k)) (Fin (m - k)) R) (i j : Fin n) :
    schubertBlockDiag hkm hmn a b X i j =
      if i.1 < k then
        if i = j then a else 0
      else if i.1 < k + (n - m) then
        if i = j then b else 0
      else if hj : k + (n - m) ≤ j.1 then
        X ⟨i.1 - (k + (n - m)), by omega⟩ ⟨j.1 - (k + (n - m)), by omega⟩
      else 0 :=
  rfl

/-- Extract the bottom-right `(m - k) × (m - k)` block of an `n × n` matrix (`k ≤ m ≤ n`). -/
def schubertBottomRightBlock {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) {R : Type*}
    (Z : Matrix (Fin n) (Fin n) R) : Matrix (Fin (m - k)) (Fin (m - k)) R :=
  Matrix.of fun u v : Fin (m - k) ↦
    Z ⟨k + (n - m) + u.1, by omega⟩ ⟨k + (n - m) + v.1, by omega⟩

/-- Entrywise expansion of `schubertBottomRightBlock`. -/
theorem schubertBottomRightBlock_apply {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) {R : Type*}
    (Z : Matrix (Fin n) (Fin n) R) (u v : Fin (m - k)) :
    schubertBottomRightBlock hkm hmn Z u v =
      Z ⟨k + (n - m) + u.1, by omega⟩ ⟨k + (n - m) + v.1, by omega⟩ :=
  rfl

@[simp]
theorem schubertBottomRightBlock_schubertBlockDiag {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    {R : Type*} [Zero R] (a b : R) (X : Matrix (Fin (m - k)) (Fin (m - k)) R) :
    schubertBottomRightBlock hkm hmn (schubertBlockDiag hkm hmn a b X) = X := by
  ext u v
  simp only [schubertBottomRightBlock, schubertBlockDiag, Matrix.of_apply]
  rw [ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
    dite_eq_left (by omega)]
  congr 1 <;> ext <;> simp

theorem schubertBlockDiag_isSymm_iff {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    {R : Type*} [Zero R] (a b : R) (X : Matrix (Fin (m - k)) (Fin (m - k)) R) :
    (schubertBlockDiag hkm hmn a b X).IsSymm ↔ X.IsSymm := by
  constructor
  · intro h
    ext u v
    have h1 := congrFun (congrFun h ⟨k + (n - m) + v.1, by omega⟩) ⟨k + (n - m) + u.1, by omega⟩
    simpa [Matrix.transpose_apply, schubertBlockDiag,
      show ¬ k + (n - m) + v.1 < k by omega, show ¬ k + (n - m) + v.1 < k + (n - m) by omega,
      show ¬ k + (n - m) + u.1 < k by omega, show ¬ k + (n - m) + u.1 < k + (n - m) by omega]
      using h1.symm
  · intro hX
    ext i j
    simp only [Matrix.transpose_apply, schubertBlockDiag, Matrix.of_apply]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    all_goals first
      | subst_vars; rfl
      | exfalso; omega
      | exact hX.apply _ _

/-- Block-conjugated embedding `X ↦ Q * diag(a I_k, b I_{n - m}, X) * Qᵀ` from Theorem 4.4 of
`arXiv:2502.10336`. -/
def schubertBlockEmbed {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) {R : Type*} [CommRing R]
    (Q : Matrix (Fin n) (Fin n) R) (a b : R)
    (X : Matrix (Fin (m - k)) (Fin (m - k)) R) : Matrix (Fin n) (Fin n) R :=
  Q * schubertBlockDiag hkm hmn a b X * Qᵀ

/-- Definitional expansion of `schubertBlockEmbed`. -/
theorem schubertBlockEmbed_def {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) {R : Type*} [CommRing R]
    (Q : Matrix (Fin n) (Fin n) R) (a b : R) (X : Matrix (Fin (m - k)) (Fin (m - k)) R) :
    schubertBlockEmbed hkm hmn Q a b X = Q * schubertBlockDiag hkm hmn a b X * Qᵀ :=
  rfl

/-- Injectivity of `schubertBlockEmbed` when `Q ∈ O_n(R)`. -/
theorem schubertBlockEmbed_injective {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    {R : Type*} [CommRing R] {Q : Matrix (Fin n) (Fin n) R}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) R) (a b : R) :
    Function.Injective (schubertBlockEmbed hkm hmn Q a b) := by
  intro X₁ X₂ h
  have h1 := congrArg (fun M ↦ schubertBottomRightBlock hkm hmn (Qᵀ * M * Q)) h
  dsimp only [schubertBlockEmbed] at h1
  rwa [orthogonal_conj_cancel hQ, orthogonal_conj_cancel hQ,
    schubertBottomRightBlock_schubertBlockDiag, schubertBottomRightBlock_schubertBlockDiag] at h1

/-- Block-diagonal product identity
`(diag(a I_k, b I_{n-m}, X) - a I_n)(diag(a I_k, b I_{n-m}, X) - b I_n) = 0 ↔
(X - a I)(X - b I) = 0`. -/
theorem schubertBlockDiag_quad_eq_zero_iff {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    {K : Type*} [CommRing K] (a b : K) (X : Matrix (Fin (m - k)) (Fin (m - k)) K) :
    (schubertBlockDiag hkm hmn a b X - a • (1 : Matrix (Fin n) (Fin n) K)) *
      (schubertBlockDiag hkm hmn a b X - b • (1 : Matrix (Fin n) (Fin n) K)) = 0 ↔
      (X - a • (1 : Matrix (Fin (m - k)) (Fin (m - k)) K)) *
        (X - b • (1 : Matrix (Fin (m - k)) (Fin (m - k)) K)) = 0 := by
  let D := schubertBlockDiag hkm hmn a b X
  have hfactor : ∀ (c : K) (i j : Fin n),
      (D - c • (1 : Matrix (Fin n) (Fin n) K)) i j =
        if i.1 < k then
          if i = j then a - c else 0
        else if i.1 < k + (n - m) then
          if i = j then b - c else 0
        else if hj : k + (n - m) ≤ j.1 then
          (X - c • (1 : Matrix (Fin (m - k)) (Fin (m - k)) K))
            ⟨i.1 - (k + (n - m)), by omega⟩ ⟨j.1 - (k + (n - m)), by omega⟩
        else 0 := by
    intro c i j
    simp only [D, schubertBlockDiag, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      by_cases h1 : i.1 < k
      · simp [h1]
      · by_cases h2 : i.1 < k + (n - m)
        · simp [h1, h2]
        · simp [h1, h2, Nat.not_lt.1 h2]
    · simp only [hij, ↓reduceIte]
      split_ifs with h1 h2 h3
      all_goals first
        | rfl
        | (have hv := congrArg Fin.val ‹_›; dsimp at hv; exfalso; apply hij; ext; omega)
        | simp
  have hblock3_mul : ∀ (u v : Fin (m - k)),
      ((D - a • 1) * (D - b • 1)) ⟨k + (n - m) + u.1, by omega⟩ ⟨k + (n - m) + v.1, by omega⟩ =
        ((X - a • 1) * (X - b • 1)) u v := by
    intro u v
    let i : Fin n := ⟨k + (n - m) + u.1, by omega⟩
    let j : Fin n := ⟨k + (n - m) + v.1, by omega⟩
    simp only [Matrix.mul_apply]
    rw [sum_fin_block3 hkm hmn _ (fun r hr ↦ by
      rw [hfactor a i r, ite_eq_right (fun h ↦ by dsimp [i] at h; omega),
        ite_eq_right (fun h ↦ by dsimp [i] at h; omega),
        dite_eq_right (Nat.not_le.2 hr), zero_mul])]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hfactor a i ⟨k + (n - m) + s.1, by omega⟩, hfactor b ⟨k + (n - m) + s.1, by omega⟩ j,
      ite_eq_right (fun h ↦ by dsimp [i] at h; omega),
      ite_eq_right (fun h ↦ by dsimp [i] at h; omega),
      dite_eq_left (by dsimp; omega),
      ite_eq_right (fun h ↦ by dsimp at h; omega),
      ite_eq_right (fun h ↦ by dsimp at h; omega),
      dite_eq_left (by dsimp [j]; omega)]
    exact congrArg₂ (· * ·)
      (congrArg₂ (X - a • 1) (Fin.ext (by dsimp [i]; omega)) (Fin.ext (by dsimp; omega)))
      (congrArg₂ (X - b • 1) (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp [j]; omega)))
  constructor
  · intro h
    ext u v
    have hij := congrFun (congrFun h ⟨k + (n - m) + u.1, by omega⟩) ⟨k + (n - m) + v.1, by omega⟩
    rwa [hblock3_mul] at hij
  · intro hX
    ext i j
    by_cases hi1 : i.1 < k
    · rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [hfactor a i r, ite_eq_left hi1]
      split_ifs with hir
      · subst hir; simp
      · simp
    · by_cases hi2 : i.1 < k + (n - m)
      · rw [Matrix.mul_apply, Matrix.zero_apply]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [hfactor a i r, hfactor b r j, ite_eq_right hi1, ite_eq_left hi2]
        by_cases hir : i = r
        · subst hir; simp [hi1, hi2]
        · simp [hir]
      · by_cases hj3 : k + (n - m) ≤ j.1
        · have hi_eq : i = ⟨k + (n - m) + (i.1 - (k + (n - m))), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hj_eq : j = ⟨k + (n - m) + (j.1 - (k + (n - m))), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          change ((D - a • 1) * (D - b • 1)) i j = 0
          rw [hi_eq, hj_eq,
            hblock3_mul ⟨i.1 - (k + (n - m)), by omega⟩ ⟨j.1 - (k + (n - m)), by omega⟩,
            hX, Matrix.zero_apply]
        · rw [Matrix.mul_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [hfactor a i r, hfactor b r j, ite_eq_right hi1, ite_eq_right hi2]
          by_cases hr3 : k + (n - m) ≤ r.1
          · rw [dite_eq_left hr3]
            have hr1 : ¬ r.1 < k := by omega
            have hr2 : ¬ r.1 < k + (n - m) := by omega
            rw [ite_eq_right hr1, ite_eq_right hr2, dite_eq_right hj3, mul_zero]
          · rw [dite_eq_right hr3, zero_mul]

/-- Trace formula for `schubertBlockDiag`. -/
theorem trace_schubertBlockDiag {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    {K : Type*} [CommRing K] (a b : K) (X : Matrix (Fin (m - k)) (Fin (m - k)) K) :
    (schubertBlockDiag hkm hmn a b X).trace =
      a * (k : K) + b * ((n - m : ℕ) : K) + X.trace := by
  rw [Matrix.trace]
  have hdiag : ∀ i : Fin n,
      (schubertBlockDiag hkm hmn a b X).diag i =
        (if i.1 < k then a else 0) +
        (if k ≤ i.1 ∧ i.1 < k + (n - m) then b else 0) +
        (if hi : k + (n - m) ≤ i.1 then
          X ⟨i.1 - (k + (n - m)), by omega⟩ ⟨i.1 - (k + (n - m)), by omega⟩
        else 0) := by
    intro i
    by_cases h1 : i.1 < k
    · simp [Matrix.diag_apply, schubertBlockDiag, h1,
        show ¬ (k ≤ i.1 ∧ i.1 < k + (n - m)) by omega, show ¬ k + (n - m) ≤ i.1 by omega]
    · by_cases h2 : i.1 < k + (n - m)
      · simp [Matrix.diag_apply, schubertBlockDiag, h1, h2, Nat.not_lt.1 h1,
          show ¬ k + (n - m) ≤ i.1 by omega]
      · simp [Matrix.diag_apply, schubertBlockDiag, h1, h2, Nat.not_lt.1 h2]
  simp_rw [hdiag, Finset.sum_add_distrib]
  have hs1 : (∑ i : Fin n, if i.1 < k then a else 0) = a * (k : K) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    have hcard : (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card =
        (Finset.univ : Finset (Fin k)).card := by
      symm
      refine Finset.card_bij (fun r _ ↦ ⟨r.1, by omega⟩)
        (fun r _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, r.2⟩)
        (fun r₁ _ r₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
        (fun i hi ↦ ?_)
      have hlt : i.1 < k := (Finset.mem_filter.1 hi).2
      exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  have hs2 : (∑ i : Fin n, if k ≤ i.1 ∧ i.1 < k + (n - m) then b else 0) =
      b * ((n - m : ℕ) : K) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    have hcard : (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ i.1 < k + (n - m)).card =
        (Finset.univ : Finset (Fin (n - m))).card := by
      symm
      refine Finset.card_bij (fun r _ ↦ ⟨k + r.1, by omega⟩)
        (fun r _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun r₁ _ r₂ _ h ↦ Fin.ext (by
          have := congrArg (Fin.val : Fin n → ℕ) h; dsimp at this; omega))
        (fun i hi ↦ ?_)
      have hbd : k ≤ i.1 ∧ i.1 < k + (n - m) := (Finset.mem_filter.1 hi).2
      exact ⟨⟨i.1 - k, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  have hs3 : (∑ i : Fin n,
      if hi : k + (n - m) ≤ i.1 then
        X ⟨i.1 - (k + (n - m)), by omega⟩ ⟨i.1 - (k + (n - m)), by omega⟩
      else 0) = X.trace := by
    rw [Matrix.trace, sum_fin_block3 hkm hmn _ (fun i hi ↦ dite_eq_right (Nat.not_le.2 hi))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [dite_eq_left (by dsimp; omega)]
    congr 1 <;> ext <;> simp
  rw [hs1, hs2, hs3]

theorem schubertBlockDiag_mem_grassmannVariety_realLocus_iff
    {k l m n : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) (a b : ℝ)
    (X : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) :
    schubertBlockDiag (le_trans hkl hlm) hmn a b X ∈
        (grassmannVariety (k := l) (le_trans hlm hmn) a b).realLocus ↔
      X ∈ (grassmannVariety (Nat.sub_le_sub_right hlm k) a b).realLocus := by
  rw [grassmannVariety_realLocus_iff, grassmannVariety_realLocus_iff,
    schubertBlockDiag_isSymm_iff, schubertBlockDiag_quad_eq_zero_iff, trace_schubertBlockDiag]
  have h1 : (l : ℝ) = (k : ℝ) + ((l - k : ℕ) : ℝ) := by rw [Nat.cast_sub hkl]; ring
  have h2 : ((n - l : ℕ) : ℝ) = ((n - m : ℕ) : ℝ) + (((m - k) - (l - k) : ℕ) : ℝ) := by
    have hnat : n - l = (n - m) + ((m - k) - (l - k)) := by omega
    rw [hnat, Nat.cast_add]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [h1, h2]
  constructor <;> intro h <;> linarith

/-- Polynomial matrix `Qᵀ * Y * Q` in the coordinate indeterminates `Y_{rs}` of `ℝ^{n × n}`. -/
noncomputable def schubertRotatedVarMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℝ) :=
  Qᵀ.map MvPolynomial.C *
    (Matrix.of fun r c : Fin n ↦ MvPolynomial.X (r, c)) *
    Q.map MvPolynomial.C

/-- Definitional expansion of `schubertRotatedVarMatrix`. -/
theorem schubertRotatedVarMatrix_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    schubertRotatedVarMatrix Q =
      Qᵀ.map MvPolynomial.C *
        (Matrix.of fun r c : Fin n ↦ MvPolynomial.X (r, c)) *
        Q.map MvPolynomial.C :=
  rfl

/-- **Quadratic affine variety model `Ω_{a,b}(U, W) ⊆ ℝ^{n × n}`** from Theorem 4.4 of
`arXiv:2502.10336`. -/
noncomputable def schubertQuadVariety {k l m n : ℕ}
    (_hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) :
    RealMatrixVariety (Fin n) (Fin n) where
  polys :=
    (((Finset.univ ×ˢ Finset.univ).filter fun idx : Fin n × Fin n ↦
        idx.1.1 < k + (n - m) ∨ idx.2.1 < k + (n - m)).image fun idx : Fin n × Fin n ↦
      schubertRotatedVarMatrix Q idx.1 idx.2 -
        MvPolynomial.C (if idx.1 = idx.2 then (if idx.1.1 < k then a else b) else 0)) ∪
    ((grassmannVariety (Nat.sub_le_sub_right hlm k) a b).polys.image fun g ↦
      MvPolynomial.bind₁
        (fun uv : Fin (m - k) × Fin (m - k) ↦
          schubertRotatedVarMatrix Q
            ⟨k + (n - m) + uv.1.1, by omega⟩
            ⟨k + (n - m) + uv.2.1, by omega⟩) g)

/-- Definitional expansion of `schubertQuadVariety`. -/
theorem schubertQuadVariety_def {k l m n : ℕ}
    (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) :
    (schubertQuadVariety hkl hlm hmn Q a b).polys =
      (((Finset.univ ×ˢ Finset.univ).filter fun idx : Fin n × Fin n ↦
          idx.1.1 < k + (n - m) ∨ idx.2.1 < k + (n - m)).image fun idx : Fin n × Fin n ↦
        schubertRotatedVarMatrix Q idx.1 idx.2 -
          MvPolynomial.C (if idx.1 = idx.2 then (if idx.1.1 < k then a else b) else 0)) ∪
      ((grassmannVariety (Nat.sub_le_sub_right hlm k) a b).polys.image fun g ↦
        MvPolynomial.bind₁
          (fun uv : Fin (m - k) × Fin (m - k) ↦
            schubertRotatedVarMatrix Q
              ⟨k + (n - m) + uv.1.1, by omega⟩
              ⟨k + (n - m) + uv.2.1, by omega⟩) g) :=
  rfl

/-- Evaluating `schubertRotatedVarMatrix Q` at `Y` gives `(Q.map _)ᵀ * Y * (Q.map _)`. -/
theorem eval_schubertRotatedVarMatrix {n : ℕ} {K : Type*} [Field K] [Algebra ℝ K]
    (Q : Matrix (Fin n) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin n) K) :
    (schubertRotatedVarMatrix Q).map
        (fun p ↦ MvPolynomial.eval (fun idx : Fin n × Fin n ↦ Y idx.1 idx.2)
          (MvPolynomial.map (algebraMap ℝ K) p)) =
      (Q.map (algebraMap ℝ K))ᵀ * Y * (Q.map (algebraMap ℝ K)) := by
  let φ : MvPolynomial (Fin n × Fin n) ℝ →+* K :=
    (MvPolynomial.eval fun idx : Fin n × Fin n ↦ Y idx.1 idx.2).comp
      (MvPolynomial.map (algebraMap ℝ K))
  change (schubertRotatedVarMatrix Q).map φ = _
  unfold schubertRotatedVarMatrix
  rw [Matrix.map_mul, Matrix.map_mul]
  congr 1
  · congr 1
    · ext i j; simp [φ]
    · ext i j; simp [φ]
  · ext i j; simp [φ]

private theorem eval₂_bind₁_apply {σ W R K : Type*} [CommSemiring R] [CommSemiring K]
    (φ : R →+* K) (y : W → K) (Q : σ → MvPolynomial W R) (f : MvPolynomial σ R) :
    MvPolynomial.eval₂ φ y (MvPolynomial.bind₁ Q f) =
      MvPolynomial.eval₂ φ (fun s ↦ MvPolynomial.eval₂ φ y (Q s)) f := by
  induction f using MvPolynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | monomial d c =>
    simp only [MvPolynomial.bind₁_monomial, MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_C, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_pow]; rfl

private theorem schubertQuadVariety_locus_field_iff {k l m n : ℕ}
    (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (a b : ℝ) {K : Type*} [Field K] [Algebra ℝ K] (Y : Matrix (Fin n) (Fin n) K) :
    (∀ f ∈ (schubertQuadVariety hkl hlm hmn Q a b).polys,
      MvPolynomial.eval (fun idx ↦ Y idx.1 idx.2) (MvPolynomial.map (algebraMap ℝ K) f) = 0) ↔
      ∃ X : Matrix (Fin (m - k)) (Fin (m - k)) K,
        (∀ g ∈ (grassmannVariety (Nat.sub_le_sub_right hlm k) a b).polys,
          MvPolynomial.eval (fun uv ↦ X uv.1 uv.2) (MvPolynomial.map (algebraMap ℝ K) g) = 0) ∧
        Y = schubertBlockEmbed (le_trans hkl hlm) hmn
          (Q.map (algebraMap ℝ K)) (algebraMap ℝ K a) (algebraMap ℝ K b) X := by
  let QK := Q.map (algebraMap ℝ K)
  have hQK : QK ∈ Matrix.orthogonalGroup (Fin n) K := map_orthogonalGroup_field hQ
  have hQQt : QK * QKᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) K).mp hQK
  let Z : Matrix (Fin n) (Fin n) K := QKᵀ * Y * QK
  have hev_Z := eval_schubertRotatedVarMatrix (K := K) Q Y
  rw [schubertQuadVariety_def]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, and_self, true_and, Prod.exists]
  constructor
  · intro hY
    let X : Matrix (Fin (m - k)) (Fin (m - k)) K :=
      schubertBottomRightBlock (le_trans hkl hlm) hmn Z
    have hZ_eq : Z = schubertBlockDiag (le_trans hkl hlm) hmn
        (algebraMap ℝ K a) (algebraMap ℝ K b) X := by
      ext i j
      by_cases hij_out : i.1 < k + (n - m) ∨ j.1 < k + (n - m)
      · have hp := hY _ (Or.inl ⟨i, j, hij_out, rfl⟩)
        simp only [map_sub, MvPolynomial.eval_map, MvPolynomial.eval₂_C, sub_eq_zero] at hp
        have hZij := congrFun (congrFun hev_Z i) j
        rw [Matrix.map_apply, MvPolynomial.eval_map] at hZij
        rw [hZij] at hp
        change ((Q.map (algebraMap ℝ K))ᵀ * Y * Q.map (algebraMap ℝ K)) i j = _
        rw [hp]
        by_cases hi1 : i.1 < k
        · by_cases hij : i = j
          · subst hij; simp [schubertBlockDiag, hi1]
          · simp [schubertBlockDiag, hi1, hij]
        · by_cases hi2 : i.1 < k + (n - m)
          · by_cases hij : i = j
            · subst hij; simp [schubertBlockDiag, hi1, hi2]
            · simp [schubertBlockDiag, hi1, hi2, hij]
          · have hij : i ≠ j := fun h ↦ by subst h; omega
            simp [schubertBlockDiag, hi1, hi2, hij, show ¬ k + (n - m) ≤ j.1 by omega]
      · simp only [schubertBlockDiag, Matrix.of_apply, X, schubertBottomRightBlock]
        rw [ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
          dite_eq_left (by omega)]
        congr 1 <;> ext <;> dsimp <;> omega
    refine ⟨X, ?_, ?_⟩
    · intro g hg
      have hp := hY _ (Or.inr ⟨g, hg, rfl⟩)
      rw [MvPolynomial.eval_map, eval₂_bind₁_apply] at hp
      have harg : (fun uv : Fin (m - k) × Fin (m - k) ↦
          MvPolynomial.eval₂ (algebraMap ℝ K) (fun idx ↦ Y idx.1 idx.2)
            (schubertRotatedVarMatrix Q
              ⟨k + (n - m) + uv.1.1, by omega⟩
              ⟨k + (n - m) + uv.2.1, by omega⟩)) =
          fun uv ↦ X uv.1 uv.2 := by
        ext uv
        have hZuv := congrFun (congrFun hev_Z
          ⟨k + (n - m) + uv.1.1, by omega⟩) ⟨k + (n - m) + uv.2.1, by omega⟩
        rw [Matrix.map_apply, MvPolynomial.eval_map] at hZuv
        exact hZuv
      rw [harg, ← MvPolynomial.eval_map] at hp
      exact hp
    · rw [schubertBlockEmbed, ← hZ_eq]
      calc Y = (QK * QKᵀ) * Y * (QK * QKᵀ) := by rw [hQQt, Matrix.one_mul, Matrix.mul_one]
        _ = QK * Z * QKᵀ := by simp only [Z, Matrix.mul_assoc]
  · rintro ⟨X, hX, rfl⟩ f hf
    have hZ_eq : Z = schubertBlockDiag (le_trans hkl hlm) hmn
        (algebraMap ℝ K a) (algebraMap ℝ K b) X :=
      orthogonal_conj_cancel hQK _
    rcases hf with ⟨i, j, hij_out, rfl⟩ | ⟨g, hg, rfl⟩
    · simp only [map_sub, MvPolynomial.eval_map, MvPolynomial.eval₂_C, sub_eq_zero]
      have hZij := congrFun (congrFun hev_Z i) j
      rw [Matrix.map_apply, MvPolynomial.eval_map] at hZij
      rw [hZij]
      change Z i j = _
      rw [hZ_eq]
      by_cases hi1 : i.1 < k
      · by_cases hij : i = j
        · subst hij; simp [schubertBlockDiag, hi1]
        · simp [schubertBlockDiag, hi1, hij]
      · by_cases hi2 : i.1 < k + (n - m)
        · by_cases hij : i = j
          · subst hij; simp [schubertBlockDiag, hi1, hi2]
          · simp [schubertBlockDiag, hi1, hi2, hij]
        · have hij : i ≠ j := fun h ↦ by subst h; omega
          simp [schubertBlockDiag, hi1, hi2, hij, show ¬ k + (n - m) ≤ j.1 by omega]
    · rw [MvPolynomial.eval_map, eval₂_bind₁_apply]
      have harg : (fun uv : Fin (m - k) × Fin (m - k) ↦
          MvPolynomial.eval₂ (algebraMap ℝ K) (fun idx ↦
              (schubertBlockEmbed (le_trans hkl hlm) hmn QK
                (algebraMap ℝ K a) (algebraMap ℝ K b) X) idx.1 idx.2)
            (schubertRotatedVarMatrix Q
              ⟨k + (n - m) + uv.1.1, by omega⟩
              ⟨k + (n - m) + uv.2.1, by omega⟩)) =
          fun uv ↦ X uv.1 uv.2 := by
        ext uv
        have hZuv := congrFun (congrFun hev_Z
          ⟨k + (n - m) + uv.1.1, by omega⟩) ⟨k + (n - m) + uv.2.1, by omega⟩
        rw [Matrix.map_apply, MvPolynomial.eval_map] at hZuv
        rw [hZuv]
        change Z _ _ = _
        rw [hZ_eq]
        exact congrFun (congrFun
          (schubertBottomRightBlock_schubertBlockDiag (le_trans hkl hlm) hmn
            (algebraMap ℝ K a) (algebraMap ℝ K b) X) uv.1) uv.2
      rw [harg, ← MvPolynomial.eval_map]
      exact hX g hg

/-- Exact characterization of `(schubertQuadVariety hkl hlm hmn Q a b).realLocus` for
`Q ∈ O_n(ℝ)`. -/
theorem schubertQuadVariety_realLocus_iff {k l m n : ℕ}
    (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (a b : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    Y ∈ (schubertQuadVariety hkl hlm hmn Q a b).realLocus ↔
      ∃ X ∈ (grassmannVariety (Nat.sub_le_sub_right hlm k) a b).realLocus,
        Y = schubertBlockEmbed (le_trans hkl hlm) hmn Q a b X := by
  have h := schubertQuadVariety_locus_field_iff (K := ℝ) hkl hlm hmn hQ a b Y
  simp only [MvPolynomial.eval_map, Algebra.algebraMap_self, MvPolynomial.eval₂_id] at h
  exact h

/-- Exact characterization of `(schubertQuadVariety hkl hlm hmn Q a b).complexLocus` for
`Q ∈ O_n(ℝ)`. -/
theorem schubertQuadVariety_complexLocus_iff {k l m n : ℕ}
    (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (a b : ℝ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    Y ∈ (schubertQuadVariety hkl hlm hmn Q a b).complexLocus ↔
      ∃ X ∈ (grassmannVariety (Nat.sub_le_sub_right hlm k) a b).complexLocus,
        Y = schubertBlockEmbed (le_trans hkl hlm) hmn
          (Q.map (algebraMap ℝ ℂ)) (algebraMap ℝ ℂ a) (algebraMap ℝ ℂ b) X :=
  schubertQuadVariety_locus_field_iff (K := ℂ) hkl hlm hmn hQ a b Y

private theorem schubertBlockDiag_mem_orthogonalGroup {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    {V₀ : Matrix (Fin (m - k)) (Fin (m - k)) ℝ}
    (hV₀ : V₀ ∈ Matrix.orthogonalGroup (Fin (m - k)) ℝ) :
    schubertBlockDiag hkm hmn 1 1 V₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have hV₀tV₀ : V₀ᵀ * V₀ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (m - k)) ℝ).mp hV₀
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  by_cases hi1 : i.1 < k
  · rw [Finset.sum_eq_single i]
    · simp [schubertBlockDiag, hi1]
    · intro r _ hri
      have hB : schubertBlockDiag hkm hmn (1 : ℝ) 1 V₀ r i = 0 := by
        simp only [schubertBlockDiag, Matrix.of_apply]
        split_ifs
        all_goals first | (exfalso; omega) | rfl
      rw [hB, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  · by_cases hi2 : i.1 < k + (n - m)
    · rw [Finset.sum_eq_single i]
      · simp [schubertBlockDiag, hi1, hi2]
      · intro r _ hri
        have hB : schubertBlockDiag hkm hmn (1 : ℝ) 1 V₀ r i = 0 := by
          simp only [schubertBlockDiag, Matrix.of_apply]
          split_ifs
          all_goals first | (exfalso; omega) | rfl
        rw [hB, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    · by_cases hj3 : k + (n - m) ≤ j.1
      · refine (sum_fin_block3 hkm hmn _ fun r hr ↦ ?_).trans ?_
        · have hB : schubertBlockDiag hkm hmn (1 : ℝ) 1 V₀ r i = 0 := by
            simp only [schubertBlockDiag, Matrix.of_apply]
            split_ifs
            all_goals first | (subst_vars; exfalso; omega) | rfl
          rw [hB, zero_mul]
        have hterms : ∀ s : Fin (m - k),
            schubertBlockDiag hkm hmn (1 : ℝ) 1 V₀ ⟨k + (n - m) + s.1, by omega⟩ i *
              schubertBlockDiag hkm hmn (1 : ℝ) 1 V₀ ⟨k + (n - m) + s.1, by omega⟩ j =
            V₀ s ⟨i.1 - (k + (n - m)), by omega⟩ * V₀ s ⟨j.1 - (k + (n - m)), by omega⟩ := by
          intro s
          have hs_eq : (⟨k + (n - m) + s.1 - (k + (n - m)), by omega⟩ : Fin (m - k)) = s := by
            ext; simp
          simp only [schubertBlockDiag, Matrix.of_apply,
            show ¬ k + (n - m) + s.1 < k by omega, show ¬ k + (n - m) + s.1 < k + (n - m) by omega,
            ↓reduceIte, dite_eq_left (Nat.not_lt.1 hi2), dite_eq_left hj3, hs_eq]
        simp_rw [hterms]
        have hsum_V : ∑ s : Fin (m - k),
            V₀ s ⟨i.1 - (k + (n - m)), by omega⟩ * V₀ s ⟨j.1 - (k + (n - m)), by omega⟩ =
            (V₀ᵀ * V₀) ⟨i.1 - (k + (n - m)), by omega⟩ ⟨j.1 - (k + (n - m)), by omega⟩ := by
          simp [Matrix.mul_apply]
        rw [hsum_V, hV₀tV₀, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.1 - (k + (n - m)), by omega⟩ : Fin (m - k)) ≠
              ⟨j.1 - (k + (n - m)), by omega⟩ := fun h ↦
            hij (Fin.ext (by have := congrArg (Fin.val : Fin (m - k) → ℕ) h; dsimp at this; omega))
          simp [hij, hne]
      · rw [ite_eq_right (fun h ↦ by subst h; omega)]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hr : r.1 < k + (n - m)
        · have hB : schubertBlockDiag hkm hmn (1 : ℝ) 1 V₀ r i = 0 := by
            simp only [schubertBlockDiag, Matrix.of_apply]
            split_ifs
            all_goals first | (subst_vars; exfalso; omega) | rfl
          rw [hB, zero_mul]
        · have hB : schubertBlockDiag hkm hmn (1 : ℝ) 1 V₀ r j = 0 := by
            simp only [schubertBlockDiag, Matrix.of_apply]
            split_ifs
            all_goals first | (exfalso; omega) | rfl
          rw [hB, mul_zero]

/-- **Theorem 4.4 of `arXiv:2502.10336` (Quadratic models for Schubert varieties)**:
For `k ≤ l ≤ m ≤ n`, `a ≠ b`, `U ∈ Gr(k, ℝ^n)`, `W ∈ Gr(m, ℝ^n)`, and `Q ∈ O_n(ℝ)` whose first
`k` columns span `U` and next `n - m` columns span `Wᗮ`, the image of `Ω(U, W)` under the
quadratic Grassmannian embedding `φ` equals `(schubertQuadVariety hkl hlm hmn Q a b).realLocus`. -/
theorem grassmannEmbed_image_schubertVariety_eq {k l m n : ℕ}
    (hkl : k ≤ l) (hlm : l ≤ m) (hmn : m ≤ n) {a b : ℝ} (hab : a ≠ b)
    {U : Grassmannian ℝ k (EuclideanSpace ℝ (Fin n))}
    {W : Grassmannian ℝ m (EuclideanSpace ℝ (Fin n))}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hU : Submodule.span ℝ
      (Set.range fun r : Fin k ↦ matrixCol Q ⟨r.1, by omega⟩) = U.submodule)
    (hW : Submodule.span ℝ
      (Set.range fun r : Fin (n - m) ↦ matrixCol Q ⟨k + r.1, by omega⟩) = W.submoduleᗮ) :
    grassmannEmbed a b '' schubertVariety (l := l) U W =
      (schubertQuadVariety hkl hlm hmn Q a b).realLocus := by
  have hl : l ≤ n := le_trans hlm hmn
  have hkm : k ≤ m := le_trans hkl hlm
  have hlk : l - k ≤ m - k := Nat.sub_le_sub_right hlm k
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  have horthQ : Orthonormal ℝ (matrixCol Q) := (orthonormal_matrixCol_iff Q).2 hQ
  ext Y
  simp only [Set.mem_image, mem_schubertVariety_iff]
  constructor
  · rintro ⟨V, ⟨hUV, hVW⟩, rfl⟩
    have hV_mem := grassmannEmbed_mem_realLocus hl hab V
    let Z : Matrix (Fin n) (Fin n) ℝ := Qᵀ * grassmannEmbed a b V * Q
    have hZ_mem : Z ∈ (grassmannVariety hl a b).realLocus := by
      rw [grassmannVariety_realLocus_eq_orbit hl hab] at hV_mem ⊢
      obtain ⟨V₀, hV₀, hV₀_eq⟩ := hV_mem
      have hQt_orth : Qᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
        (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).2
          (by rw [Matrix.transpose_transpose]; exact hQtQ)
      refine ⟨Qᵀ * V₀, Submonoid.mul_mem _ hQt_orth hV₀, ?_⟩
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      dsimp only [Z]; rw [hV₀_eq]; simp only [Matrix.mul_assoc]
    have hZ_entry : ∀ i j : Fin n,
        Z i j = a * ⟪matrixCol Q i, V.submodule.starProjection (matrixCol Q j)⟫_ℝ +
          b * ((if i = j then (1 : ℝ) else 0) -
            ⟪matrixCol Q i, V.submodule.starProjection (matrixCol Q j)⟫_ℝ) := by
      intro i j
      have hZ_decomp : Z =
          a • (Qᵀ * orthoProjMatrix V.submodule * Q) +
            b • ((1 : Matrix (Fin n) (Fin n) ℝ) - Qᵀ * orthoProjMatrix V.submodule * Q) := by
        dsimp only [Z, grassmannEmbed_def]
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQtQ]
      rw [hZ_decomp]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        smul_eq_mul, conj_orthoProjMatrix_entry]
    have hZ_symm : Z.IsSymm := ((grassmannVariety_realLocus_iff hl a b Z).1 hZ_mem).1
    let X : Matrix (Fin (m - k)) (Fin (m - k)) ℝ := schubertBottomRightBlock hkm hmn Z
    have hZ_block : Z = schubertBlockDiag hkm hmn a b X := by
      have hcol_U : ∀ j : Fin n, j.1 < k → ∀ i : Fin n, Z i j = if i = j then a else 0 := by
        intro j hj i
        have hj_mem : matrixCol Q j ∈ V.submodule :=
          hUV (hU ▸ Submodule.subset_span ⟨⟨j.1, hj⟩, rfl⟩)
        rw [hZ_entry, V.submodule.starProjection_eq_self_iff.2 hj_mem,
          orthonormal_iff_ite.1 horthQ i j]
        split_ifs <;> ring
      have hcol_W : ∀ j : Fin n, k ≤ j.1 → j.1 < k + (n - m) → ∀ i : Fin n,
          Z i j = if i = j then b else 0 := by
        intro j hj1 hj2 i
        have hj_mem : matrixCol Q j ∈ W.submoduleᗮ := by
          rw [← hW]
          refine Submodule.subset_span ⟨⟨j.1 - k, by omega⟩, ?_⟩
          exact congrArg (matrixCol Q) (Fin.ext (by dsimp; omega))
        have hj_orth : matrixCol Q j ∈ V.submoduleᗮ := Submodule.orthogonal_le hVW hj_mem
        have hp0 : V.submodule.starProjection (matrixCol Q j) = 0 := by
          rw [← inner_self_eq_zero (𝕜 := ℝ)]
          have h1 := Submodule.inner_right_of_mem_orthogonal
            (V.submodule.starProjection_apply_mem (matrixCol Q j)) hj_orth
          have h2 := Submodule.inner_right_of_mem_orthogonal
            (V.submodule.starProjection_apply_mem (matrixCol Q j))
            (V.submodule.sub_starProjection_mem_orthogonal (matrixCol Q j))
          rw [inner_sub_right, h1, zero_sub, neg_eq_zero] at h2
          exact h2
        rw [hZ_entry, hp0, inner_zero_right]
        split_ifs <;> ring
      ext i j
      simp only [schubertBlockDiag, Matrix.of_apply]
      by_cases hi1 : i.1 < k
      · rw [ite_eq_left hi1, hZ_symm.apply j i, hcol_U i hi1 j]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      · rw [ite_eq_right hi1]
        by_cases hi2 : i.1 < k + (n - m)
        · rw [ite_eq_left hi2, hZ_symm.apply j i, hcol_W i (Nat.not_lt.1 hi1) hi2 j]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · rw [ite_eq_right hi2]
          by_cases hj3 : k + (n - m) ≤ j.1
          · rw [dite_eq_left hj3]; dsimp only [X, schubertBottomRightBlock, Matrix.of_apply]
            congr 1 <;> ext <;> dsimp <;> omega
          · rw [dite_eq_right hj3]
            by_cases hj1 : j.1 < k
            · rw [hcol_U j hj1 i, ite_eq_right (fun h ↦ by subst h; omega)]
            · rw [hcol_W j (by omega) (by omega) i, ite_eq_right (fun h ↦ by subst h; omega)]
    have hX_mem : X ∈ (grassmannVariety hlk a b).realLocus := by
      rw [← schubertBlockDiag_mem_grassmannVariety_realLocus_iff hkl hlm hmn a b X, ← hZ_block]
      exact hZ_mem
    rw [schubertQuadVariety_realLocus_iff hkl hlm hmn hQ]
    refine ⟨X, hX_mem, ?_⟩
    rw [schubertBlockEmbed, ← hZ_block]
    calc grassmannEmbed a b V
        = (Q * Qᵀ) * grassmannEmbed a b V * (Q * Qᵀ) := by rw [hQQt, Matrix.one_mul, Matrix.mul_one]
      _ = Q * Z * Qᵀ := by simp only [Z, Matrix.mul_assoc]
  · intro hY
    rw [schubertQuadVariety_realLocus_iff hkl hlm hmn hQ] at hY
    obtain ⟨X, hX, rfl⟩ := hY
    rw [grassmannVariety_realLocus_eq_orbit hlk hab] at hX
    obtain ⟨V₀, hV₀, rfl⟩ := hX
    let B_V : Matrix (Fin n) (Fin n) ℝ := schubertBlockDiag hkm hmn 1 1 V₀
    have hB_V := schubertBlockDiag_mem_orthogonalGroup hkm hmn hV₀
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun r ↦
          if hr1 : r.1 < k then ⟨r.1, by omega⟩
          else if hr2 : r.1 < l then ⟨k + (n - m) + (r.1 - k), by omega⟩
          else if hr3 : r.1 < l + (n - m) then ⟨k + (r.1 - l), by omega⟩
          else ⟨r.1, r.2⟩
        invFun := fun s ↦
          if hs1 : s.1 < k then ⟨s.1, by omega⟩
          else if hs2 : s.1 < k + (n - m) then ⟨l + (s.1 - k), by omega⟩
          else if hs3 : s.1 < k + (n - m) + (l - k) then ⟨k + (s.1 - (k + (n - m))), by omega⟩
          else ⟨s.1, s.2⟩
        left_inv := fun r ↦ by
          dsimp only
          by_cases h1 : r.1 < k
          · rw [dite_eq_left h1]; dsimp; rw [dite_eq_left h1]
          · rw [dite_eq_right h1]
            by_cases h2 : r.1 < l
            · rw [dite_eq_left h2]; dsimp
              rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left (by omega)]
              ext; dsimp; omega
            · rw [dite_eq_right h2]
              by_cases h3 : r.1 < l + (n - m)
              · rw [dite_eq_left h3]; dsimp
                rw [dite_eq_right (by omega), dite_eq_left (by omega)]
                ext; dsimp; omega
              · rw [dite_eq_right h3]; dsimp
                rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega)]
        right_inv := fun s ↦ by
          dsimp only
          by_cases h1 : s.1 < k
          · rw [dite_eq_left h1]; dsimp; rw [dite_eq_left h1]
          · rw [dite_eq_right h1]
            by_cases h2 : s.1 < k + (n - m)
            · rw [dite_eq_left h2]; dsimp
              rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left (by omega)]
              ext; dsimp; omega
            · rw [dite_eq_right h2]
              by_cases h3 : s.1 < k + (n - m) + (l - k)
              · rw [dite_eq_left h3]; dsimp
                rw [dite_eq_right (by omega), dite_eq_left (by omega)]
                ext; dsimp; omega
              · rw [dite_eq_right h3]; dsimp
                rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega)] }
    let Q_V : Matrix (Fin n) (Fin n) ℝ := Q * B_V * permMatrix ℝ σ
    have hQ_V : Q_V ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ hQ hB_V) (permMatrix_mem_orthogonalGroup σ)
    have horth_QV : Orthonormal ℝ (matrixCol Q_V) := (orthonormal_matrixCol_iff Q_V).2 hQ_V
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.span ℝ (Set.range fun r : Fin l ↦ matrixCol Q_V ⟨r.1, lt_of_lt_of_le r.2 hl⟩)
    have hli : LinearIndependent ℝ (fun r : Fin l ↦ matrixCol Q_V ⟨r.1, lt_of_lt_of_le r.2 hl⟩) :=
      horth_QV.linearIndependent.comp _ fun r₁ r₂ h ↦
        Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    have hdim_V : Module.finrank ℝ S = l :=
      (finrank_span_eq_card hli).trans (Fintype.card_fin l)
    let V_pt : Grassmannian ℝ l (EuclideanSpace ℝ (Fin n)) := ⟨S, inferInstance, hdim_V⟩
    have hQV_first : ∀ r : Fin k, matrixCol Q_V ⟨r.1, by omega⟩ = matrixCol Q ⟨r.1, by omega⟩ := by
      intro r; ext i
      have hσr : σ ⟨r.1, by omega⟩ = ⟨r.1, by omega⟩ := by
        dsimp only [σ, Equiv.coe_fn_mk]; exact dite_eq_left r.2
      simp only [matrixCol_apply, Q_V, Matrix.mul_apply, permMatrix_apply]
      rw [Finset.sum_eq_single (σ ⟨r.1, by omega⟩)]
      · simp only [↓reduceIte, mul_one, hσr]
        rw [Finset.sum_eq_single (⟨r.1, by omega⟩ : Fin n)]
        · simp [B_V, schubertBlockDiag]
        · intro s _ hs
          have hB : B_V s ⟨r.1, by omega⟩ = 0 := by
            simp only [B_V, schubertBlockDiag, Matrix.of_apply]
            split_ifs
            all_goals first | rfl | (exfalso; omega)
          rw [hB, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro s _ hs; simp [Ne.symm hs]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hQV_mid : ∀ r : Fin (n - m),
        matrixCol Q_V ⟨l + r.1, by omega⟩ = matrixCol Q ⟨k + r.1, by omega⟩ := by
      intro r; ext i
      have hσr : σ ⟨l + r.1, by omega⟩ = ⟨k + r.1, by omega⟩ := by
        dsimp only [σ, Equiv.coe_fn_mk]
        have h1 : ¬ l + r.1 < k := by omega
        have h2 : ¬ l + r.1 < l := by omega
        have h3 : l + r.1 < l + (n - m) := by omega
        rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
        ext; dsimp; omega
      simp only [matrixCol_apply, Q_V, Matrix.mul_apply, permMatrix_apply]
      rw [Finset.sum_eq_single (σ ⟨l + r.1, by omega⟩)]
      · simp only [↓reduceIte, mul_one, hσr]
        rw [Finset.sum_eq_single (⟨k + r.1, by omega⟩ : Fin n)]
        · have h1 : ¬ k + r.1 < k := by omega
          have h2 : k + r.1 < k + (n - m) := by omega
          simp [B_V, schubertBlockDiag, h1, h2]
        · intro s _ hs
          have hB : B_V s ⟨k + r.1, by omega⟩ = 0 := by
            simp only [B_V, schubertBlockDiag, Matrix.of_apply]
            split_ifs
            all_goals first | rfl | (exfalso; omega)
          rw [hB, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro s _ hs; simp [Ne.symm hs]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    refine ⟨V_pt, ⟨?_, ?_⟩, ?_⟩
    · rw [← hU]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨r, rfl⟩
      dsimp only; rw [← hQV_first r]; exact Submodule.subset_span ⟨⟨r.1, by omega⟩, rfl⟩
    · rw [← Submodule.orthogonal_orthogonal W.submodule]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨t, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal]
      intro y hy
      rw [← hW] at hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨r, rfl⟩ := hz
        dsimp only; rw [← hQV_mid r]
        have hne : (⟨l + r.1, by omega⟩ : Fin n) ≠ ⟨t.1, lt_of_lt_of_le t.2 hl⟩ := by
          have htl : t.1 < l := t.2
          intro h; have := congrArg (Fin.val : Fin n → ℕ) h; dsimp at this; omega
        exact orthonormal_iff_ite.1 horth_QV _ _ ▸ ite_eq_right (fun h ↦ absurd h hne)
      | zero => simp
      | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
      | smul c x _ ihx => rw [inner_smul_left, ihx, mul_zero]
    · rw [grassmannEmbed_eq_conj_of_span hl a b hQ_V rfl]
      dsimp only [Q_V, schubertBlockEmbed]
      rw [Matrix.transpose_mul, Matrix.transpose_mul]
      have hconj_diag : B_V * (permMatrix ℝ σ * grassmannDiagMatrix hl a b *
          (permMatrix ℝ σ)ᵀ) * B_Vᵀ =
          schubertBlockDiag hkm hmn a b (V₀ * grassmannDiagMatrix hlk a b * V₀ᵀ) := by
        ext i j
        rw [grassmannDiagMatrix_def, permMatrix_mul_diagonal_mul_transpose]
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hi1 : i.1 < k
        · have hσi : (σ.symm i).1 < l := by
            dsimp only [σ, Equiv.coe_fn_symm_mk]; rw [dite_eq_left hi1]; dsimp; omega
          simp only [B_V, schubertBlockDiag, Matrix.of_apply, hi1, ↓reduceIte]
          rw [Finset.sum_eq_single i (fun x _ hxi ↦ by simp [hxi.symm])
            (fun hm ↦ absurd (Finset.mem_univ i) hm)]
          simp only [↓reduceIte, one_mul, hσi]
          by_cases hij : i = j
          · subst hij; simp [hi1]
          · simp only [hij, ↓reduceIte]; split_ifs with h1 h2 h3
            all_goals first | exact absurd ‹j = i› (Ne.symm hij) | (exfalso; omega) | simp
        · by_cases hi2 : i.1 < k + (n - m)
          · have hσi : ¬ (σ.symm i).1 < l := by
              dsimp only [σ, Equiv.coe_fn_symm_mk]
              rw [dite_eq_right hi1, dite_eq_left hi2]; dsimp; omega
            simp only [B_V, schubertBlockDiag, Matrix.of_apply, hi1, hi2, ↓reduceIte]
            rw [Finset.sum_eq_single i (fun x _ hxi ↦ by simp [hxi.symm])
              (fun hm ↦ absurd (Finset.mem_univ i) hm)]
            simp only [↓reduceIte, one_mul, hσi]
            by_cases hij : i = j
            · subst hij; simp [hi1, hi2]
            · simp only [hij, ↓reduceIte]; split_ifs with h1 h2 h3
              all_goals first | exact absurd ‹j = i› (Ne.symm hij) | (exfalso; omega) | simp
          · by_cases hj3 : k + (n - m) ≤ j.1
            · dsimp only [B_V]
              simp only [schubertBlockDiag, Matrix.of_apply, hi1, hi2, ↓reduceIte, dite_eq_left hj3]
              rw [sum_fin_block3 hkm hmn _ (fun r hr ↦ by rw [dite_eq_right (by omega)]; simp)]
              have hV_mul : ((V₀ * grassmannDiagMatrix hlk a b * V₀ᵀ)
                  ⟨i.1 - (k + (n - m)), by omega⟩ ⟨j.1 - (k + (n - m)), by omega⟩) =
                  ∑ s : Fin (m - k), V₀ ⟨i.1 - (k + (n - m)), by omega⟩ s *
                    (if s.1 < l - k then a else b) * V₀ ⟨j.1 - (k + (n - m)), by omega⟩ s := by
                simp [Matrix.mul_apply, grassmannDiagMatrix_def, Matrix.diagonal_apply, mul_assoc]
              rw [hV_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
              have hσs : (σ.symm ⟨k + (n - m) + s.1, by omega⟩).1 < l ↔ s.1 < l - k := by
                dsimp only [σ, Equiv.coe_fn_symm_mk]
                rw [dite_eq_right (by omega), dite_eq_right (by omega)]
                split_ifs with hs3 <;> dsimp only <;> omega
              have hs_eq : (⟨k + (n - m) + s.1 - (k + (n - m)), by omega⟩ : Fin (m - k)) = s := by
                ext; simp
              simp only [show ¬ j.1 < k by omega, show ¬ j.1 < k + (n - m) by omega, ↓reduceIte]
              rw [dite_eq_left (by omega), dite_eq_left (by omega), hs_eq]
              simp only [hσs, mul_ite]
            · dsimp only [B_V]
              simp only [schubertBlockDiag, Matrix.of_apply, hi1, hi2, ↓reduceIte,
                dite_eq_right hj3]
              refine Finset.sum_eq_zero fun x _ ↦ ?_
              by_cases hx : k + (n - m) ≤ x.1
              · have hjx : (if j.1 < k then (if j = x then (1 : ℝ) else 0)
                    else if j.1 < k + (n - m) then (if j = x then 1 else 0)
                    else if hj : k + (n - m) ≤ x.1 then
                      V₀ ⟨j.1 - (k + (n - m)), by omega⟩ ⟨x.1 - (k + (n - m)), by omega⟩
                    else 0) = 0 := by
                  have hj2 : j.1 < k + (n - m) := by omega
                  have hjne : j ≠ x := fun h ↦ by subst h; omega
                  by_cases hj1 : j.1 < k <;> simp only [hj1, hj2, hjne, ↓reduceIte]
                rw [hjx, mul_zero]
              · rw [dite_eq_right hx]; simp
      calc Q * B_V * permMatrix ℝ σ * grassmannDiagMatrix hl a b *
            ((permMatrix ℝ σ)ᵀ * (B_Vᵀ * Qᵀ))
          = Q * (B_V * (permMatrix ℝ σ * grassmannDiagMatrix hl a b *
              (permMatrix ℝ σ)ᵀ) * B_Vᵀ) * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * schubertBlockDiag hkm hmn a b (V₀ * grassmannDiagMatrix hlk a b * V₀ᵀ) * Qᵀ := by
            rw [hconj_diag]

end SchubertQuadraticModel

end Papers.arxiv_2502_10336
