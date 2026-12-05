module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamad Maassarani, "One generator
   algebras", arXiv:2512.20187 (v1), https://arxiv.org/abs/2512.20187. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2512_20187.TruncatedAutomorphisms

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Lower-Triangular Matrix Realization of Truncated-Polynomial Automorphisms

Formalization of the matrix-group half of Section 3.2.1 of Mohamad Maassarani, *One generator
algebras* (`arXiv:2512.20187v1`) under standard Lean axioms: the composition-sum entries
`α_{ij}(λ)`, the lower-triangular matrices `A(λ)`, the power-basis block representation
`1 ⊕ A(λ)`, the algebraic matrix subgroup `G_n(L) ≤ GL_{n-1}(L)` isomorphic to
`Aut_L(L[X]/(X^n))`, and the transferred `⋆`-product group structure on `Lˣ × L^{n-2}`.

## Main declarations

- `posCompFinset`, `alpha`, `alpha_eq_coeff_pow`, `matrixA`, `glMatrixA`, `glMatrixAOfProd`:
  composition-sum entries `α_{ij}(λ)` and lower-triangular `(n - 1) × (n - 1)` matrices `A(λ)`.
- `toMatrix_autTruncPoly_eq_fromBlocks`, `autSubmatrix`, `autToGL`: block-diagonal matrix
  representation `1 ⊕ A(λ)` of `f ∈ Aut_L(L[X]/(X^n))` in `(1, X, ..., X^{n-1})`.
- `GnSubgroup`, `mem_gnSubgroup_iff_prod`, `mem_gnSubgroup_iff`, `gnMulEquivAut`: the matrix
  subgroup `G_n(L) ≤ GL_{n-1}(L)`, its parameterization by `Lˣ × L^{n-2}`, its polynomial defining
  equations, and its group isomorphism `G_n(L) ≃* Aut_L(L[X]/(X^n))`.
- `starMul`, `vecOfPair_starMul_eq_sum_le`, `StarParam`, `starGroup`, `starParamMulEquivAut`,
  `starParamMulEquivGn`: transferred `⋆`-product group structure and triangular summation formula
  on `Lˣ × L^{n-2}` (`2 ≤ n`).
- `sanityCheck_truncPoly_rat_three`: non-vacuity check on `TruncPoly ℚ 3`.

## Source correspondence

- `one_generator_algebras.tex`:
  - Section 3.2.1, equation (`\label{alpha}`, lines 298–314):
    `posCompFinset`, `alpha`, `alpha_eq_coeff_pow`, `matrixA`, `GnSubgroup`,
    `mem_gnSubgroup_iff_prod`, `mem_gnSubgroup_iff`.
  - Section 3.2.1, Proposition (`\label{Gnp}`, lines 315–341):
    `toMatrix_autTruncPoly_eq_fromBlocks`.
  - Section 3.2.1, Corollary (`\label{Gn}`, lines 344–346):
    `gnMulEquivAut`.
  - Section 3.2.1, transferred `⋆`-product (lines 348–351):
    `starMul`, `vecOfPair_starMul_eq_sum_le`, `StarParam`, `starGroup`, `starParamMulEquivAut`,
    `starParamMulEquivGn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_20187

open Polynomial

section MatrixEntries

/-- Finset of positive compositions of `i + 1` into `j + 1` positive parts. -/
def posCompFinset (i j : ℕ) : Finset (Fin (j + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (j + 1) ↦ Finset.Icc 1 (i + 1)).filter
    fun c ↦ ∑ t : Fin (j + 1), c t = i + 1

/-- Unfolding lemma for `posCompFinset`. -/
theorem posCompFinset_def (i j : ℕ) :
    posCompFinset i j =
      (Fintype.piFinset fun _ : Fin (j + 1) ↦ Finset.Icc 1 (i + 1)).filter
        fun c ↦ ∑ t : Fin (j + 1), c t = i + 1 := by
  rfl

@[simp]
theorem mem_posCompFinset {i j : ℕ} {c : Fin (j + 1) → ℕ} :
    c ∈ posCompFinset i j ↔ (∀ t, 0 < c t) ∧ ∑ t : Fin (j + 1), c t = i + 1 := by
  simp only [posCompFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨hc, hsum⟩
    exact ⟨fun t ↦ (hc t).1, hsum⟩
  · rintro ⟨hc, hsum⟩
    refine ⟨fun t ↦ ⟨hc t, ?_⟩, hsum⟩
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)

/-- The entry `α_{ij}(λ)` of the matrix `A(λ)` as a sum over positive compositions `c` of `i + 1`
into `j + 1` parts. -/
def alpha (L : Type*) [CommSemiring L] (n : ℕ) (i j : Fin (n - 1))
    (lam : Fin (n - 1) → L) : L :=
  ∑ c ∈ posCompFinset i j, ∏ t : Fin ((j : ℕ) + 1),
    if h : c t - 1 < n - 1 then lam ⟨c t - 1, h⟩ else 0

/-- Unfolding lemma for `alpha`. -/
theorem alpha_def {R : Type*} [CommSemiring R] (n : ℕ) (i j : Fin (n - 1))
    (lam : Fin (n - 1) → R) :
    alpha R n i j lam =
      ∑ c ∈ posCompFinset i j, ∏ t : Fin ((j : ℕ) + 1),
        if h : c t - 1 < n - 1 then lam ⟨c t - 1, h⟩ else 0 := by
  rfl

/-- Ring homomorphisms commute with `alpha`. -/
theorem alpha_map {R S : Type*} [CommSemiring R] [CommSemiring S] (σ : R →+* S) (n : ℕ)
    (i j : Fin (n - 1)) (lam : Fin (n - 1) → R) :
    σ (alpha R n i j lam) = alpha S n i j (σ ∘ lam) := by
  simp only [alpha, map_sum, map_prod]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp

private lemma prod_C_mul_X_pow {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (a : ι → R) (d : ι → ℕ) :
    ∏ t ∈ s, (C (a t) * X ^ d t) = C (∏ t ∈ s, a t) * X ^ (∑ t ∈ s, d t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s hts ih =>
    rw [Finset.prod_insert hts, ih, Finset.prod_insert hts, Finset.sum_insert hts, map_mul,
      pow_add]
    ring

/-- Polynomial-coefficient formula for `α_{ij}(λ)`: it equals the `(i + 1)`-th coefficient of
`(∑_{k=1}^{n-1} λ_k X^k)^{j + 1}`. -/
theorem alpha_eq_coeff_pow (R : Type*) [CommSemiring R] (n : ℕ) (i j : Fin (n - 1))
    (lam : Fin (n - 1) → R) :
    alpha R n i j lam =
      ((∑ k : Fin (n - 1), C (lam k) * X ^ ((k : ℕ) + 1)) ^ ((j : ℕ) + 1)).coeff
        ((i : ℕ) + 1) := by
  have hpow : (∑ k : Fin (n - 1), C (lam k) * X ^ ((k : ℕ) + 1)) ^ ((j : ℕ) + 1) =
      ∑ f : Fin ((j : ℕ) + 1) → Fin (n - 1),
        C (∏ t, lam (f t)) * X ^ (∑ t, ((f t : ℕ) + 1)) := by
    rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    exact prod_C_mul_X_pow Finset.univ (fun t ↦ lam (f t)) (fun t ↦ (f t : ℕ) + 1)
  rw [hpow, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow, eq_comm (a := (i : ℕ) + 1)]
  rw [← Finset.sum_filter (p := fun f : Fin ((j : ℕ) + 1) → Fin (n - 1) ↦
    ∑ t, ((f t : ℕ) + 1) = (i : ℕ) + 1)]
  symm
  have hpos_n : 0 < n - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  refine Finset.sum_nbij' (fun f t ↦ (f t : ℕ) + 1)
    (fun c t ↦ ⟨min (c t - 1) (n - 2), by omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf
    rw [mem_posCompFinset]
    exact ⟨fun t ↦ Nat.succ_pos _, hf.2⟩
  · intro c hc
    rw [mem_posCompFinset] at hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hc.2]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hpos : 0 < c t := hc.1 t
    have hle : c t ≤ (i : ℕ) + 1 := by
      rw [← hc.2]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
    have hlt : c t - 1 ≤ n - 2 := by have hi := i.isLt; omega
    rw [Nat.min_eq_left hlt]
    omega
  · intro f _
    ext t
    have hf_lt : (f t : ℕ) ≤ n - 2 := by have hft := (f t).isLt; omega
    dsimp only
    rw [Nat.add_sub_cancel, Nat.min_eq_left hf_lt]
  · intro c hc
    rw [mem_posCompFinset] at hc
    ext t
    have hpos : 0 < c t := hc.1 t
    have hle : c t ≤ (i : ℕ) + 1 := by
      rw [← hc.2]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
    have hlt : c t - 1 ≤ n - 2 := by have hi := i.isLt; omega
    dsimp only
    rw [Nat.min_eq_left hlt]
    omega
  · intro f _
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hlt : ((f t : ℕ) + 1) - 1 < n - 1 := by simp
    rw [dite_eq_left hlt]
    rfl

/-- Above the diagonal (`i < j`), `α_{ij}(λ) = 0`. -/
theorem alpha_eq_zero_of_lt {R : Type*} [CommSemiring R] {n : ℕ} {i j : Fin (n - 1)}
    (hij : i < j) (lam : Fin (n - 1) → R) : alpha R n i j lam = 0 := by
  rw [alpha, Finset.sum_eq_zero]
  intro c hc
  rw [mem_posCompFinset] at hc
  have hge : (j : ℕ) + 1 ≤ ∑ t : Fin ((j : ℕ) + 1), c t := by
    calc (j : ℕ) + 1 = ∑ _t : Fin ((j : ℕ) + 1), 1 := by simp
      _ ≤ ∑ t : Fin ((j : ℕ) + 1), c t := Finset.sum_le_sum fun t _ ↦ hc.1 t
  rw [hc.2] at hge
  exact False.elim (Nat.not_lt.mpr hge (Nat.succ_lt_succ hij))

/-- Diagonal entry formula `α_{ii}(λ) = λ_1^{i + 1}`. -/
theorem alpha_diag {R : Type*} [CommSemiring R] {n : ℕ} (i : Fin (n - 1))
    (lam : Fin (n - 1) → R) :
    alpha R n i i lam =
      lam ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ ^ ((i : ℕ) + 1) := by
  have h1 : (fun _ : Fin ((i : ℕ) + 1) ↦ 1) ∈ posCompFinset i i := by
    rw [mem_posCompFinset]
    exact ⟨fun _ ↦ Nat.one_pos, by simp⟩
  rw [alpha, Finset.sum_eq_single (fun _ ↦ 1)]
  · have h0 : 0 < n - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    simp [h0]
  · intro c hc hne
    rw [mem_posCompFinset] at hc
    exfalso
    apply hne
    ext t
    by_contra hct
    have hgt : 2 ≤ c t := by have := hc.1 t; omega
    have hge : (i : ℕ) + 2 ≤ ∑ s : Fin ((i : ℕ) + 1), c s := by
      have hsub := Finset.add_sum_erase Finset.univ c (Finset.mem_univ t)
      have hrest : (i : ℕ) ≤ ∑ s ∈ Finset.univ.erase t, c s := by
        calc (i : ℕ) = ∑ _s ∈ Finset.univ.erase t, 1 := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ t)]
          _ ≤ ∑ s ∈ Finset.univ.erase t, c s := Finset.sum_le_sum fun s _ ↦ hc.1 s
      omega
    omega
  · intro hmem
    exact absurd h1 hmem

/-- First-column formula `α_{i,0}(λ) = λ_i`. -/
theorem alpha_col_zero {R : Type*} [CommSemiring R] {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1))
    (lam : Fin (n - 1) → R) : alpha R n i ⟨0, by omega⟩ lam = lam i := by
  have h1 : (fun _ : Fin 1 ↦ (i : ℕ) + 1) ∈ posCompFinset i 0 := by
    rw [mem_posCompFinset]
    exact ⟨fun _ ↦ Nat.succ_pos _, by simp⟩
  rw [alpha, Finset.sum_eq_single (fun _ ↦ (i : ℕ) + 1)]
  · simp [i.isLt]
  · intro c hc hne
    rw [mem_posCompFinset] at hc
    exfalso
    apply hne
    ext t
    rw [Fin.fin_one_eq_zero t]
    simpa using hc.2
  · intro hmem
    exact absurd h1 hmem

/-- The `(n - 1) × (n - 1)` lower-triangular matrix `A(λ) = (α_{ij}(λ))`. -/
def matrixA (R : Type*) [CommSemiring R] (n : ℕ) (lam : Fin (n - 1) → R) :
    Matrix (Fin (n - 1)) (Fin (n - 1)) R :=
  Matrix.of fun i j ↦ alpha R n i j lam

/-- Unfolding lemma for `matrixA`. -/
theorem matrixA_def {R : Type*} [CommSemiring R] (n : ℕ) (lam : Fin (n - 1) → R) :
    matrixA R n lam = Matrix.of fun i j ↦ alpha R n i j lam := by
  rfl

@[simp]
theorem matrixA_apply {R : Type*} [CommSemiring R] (n : ℕ) (lam : Fin (n - 1) → R)
    (i j : Fin (n - 1)) : matrixA R n lam i j = alpha R n i j lam := by
  rfl

/-- Applying a ring homomorphism entrywise to `A(λ)` gives `A(σ ∘ λ)`. -/
theorem matrixA_map {R S : Type*} [CommSemiring R] [CommSemiring S] (σ : R →+* S) (n : ℕ)
    (lam : Fin (n - 1) → R) :
    (matrixA R n lam).map σ = matrixA S n (σ ∘ lam) := by
  ext i j
  exact alpha_map σ n i j lam

/-- `matrixA R n lam` is lower triangular. -/
theorem matrixA_isLowerTriangular {R : Type*} [CommSemiring R] (n : ℕ)
    (lam : Fin (n - 1) → R) : (matrixA R n lam).IsLowerTriangular :=
  fun _ _ hij ↦ alpha_eq_zero_of_lt hij lam

/-- Determinant of `matrixA R n lam` as a product of powers of `λ_1`. -/
theorem matrixA_det {R : Type*} [CommRing R] (n : ℕ) (lam : Fin (n - 1) → R) :
    (matrixA R n lam).det =
      ∏ i : Fin (n - 1), lam ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ ^ ((i : ℕ) + 1) := by
  rw [Matrix.det_of_isLowerTriangular _ (matrixA_isLowerTriangular n lam)]
  refine Finset.prod_congr rfl fun i _ ↦ alpha_diag i lam

/-- When `λ_1 ≠ 0`, `matrixA L n lam` has nonzero determinant. -/
theorem matrixA_det_ne_zero (L : Type*) [Field L] (n : ℕ) (lam : Fin (n - 1) → L)
    (h0 : ∀ h : 0 < n - 1, lam ⟨0, h⟩ ≠ 0) : (matrixA L n lam).det ≠ 0 := by
  rw [matrixA_det, Finset.prod_ne_zero_iff]
  intro i _
  exact pow_ne_zero _ (h0 _)

/-- Element of `GL (Fin (n - 1)) L` given by `matrixA L n lam` when `λ_1 ≠ 0`. -/
noncomputable def glMatrixA (L : Type*) [Field L] (n : ℕ) (lam : Fin (n - 1) → L)
    (h0 : ∀ h : 0 < n - 1, lam ⟨0, h⟩ ≠ 0) : GL (Fin (n - 1)) L :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (matrixA L n lam) (matrixA_det_ne_zero L n lam h0)

/-- Unfolding lemma for `glMatrixA`. -/
theorem glMatrixA_def (L : Type*) [Field L] (n : ℕ) (lam : Fin (n - 1) → L)
    (h0 : ∀ h : 0 < n - 1, lam ⟨0, h⟩ ≠ 0) :
    glMatrixA L n lam h0 =
      Matrix.GeneralLinearGroup.mkOfDetNeZero (matrixA L n lam)
        (matrixA_det_ne_zero L n lam h0) := by
  rfl

@[simp]
theorem coe_glMatrixA (L : Type*) [Field L] (n : ℕ) (lam : Fin (n - 1) → L)
    (h0 : ∀ h : 0 < n - 1, lam ⟨0, h⟩ ≠ 0) :
    (glMatrixA L n lam h0 : Matrix (Fin (n - 1)) (Fin (n - 1)) L) = matrixA L n lam := by
  rfl

/-- Element of `GL (Fin (n - 1)) L` corresponding to `(u, rest) : Lˣ × (Fin (n - 2) → L)`. -/
noncomputable def glMatrixAOfProd (L : Type*) [Field L] {n : ℕ} (hn : 2 ≤ n) (u : Lˣ)
    (rest : Fin (n - 2) → L) : GL (Fin (n - 1)) L :=
  glMatrixA L n (vecOfPair u rest) (fun _ ↦ by rw [vecOfPair_zero hn]; exact u.ne_zero)

/-- Unfolding lemma for `glMatrixAOfProd`. -/
theorem glMatrixAOfProd_def (L : Type*) [Field L] {n : ℕ} (hn : 2 ≤ n) (u : Lˣ)
    (rest : Fin (n - 2) → L) :
    glMatrixAOfProd L hn u rest =
      glMatrixA L n (vecOfPair u rest) (fun _ ↦ by rw [vecOfPair_zero hn]; exact u.ne_zero) := by
  rfl

@[simp]
theorem coe_glMatrixAOfProd (L : Type*) [Field L] {n : ℕ} (hn : 2 ≤ n) (u : Lˣ)
    (rest : Fin (n - 2) → L) :
    (glMatrixAOfProd L hn u rest : Matrix (Fin (n - 1)) (Fin (n - 1)) L) =
      matrixA L n (vecOfPair u rest) := by
  rfl

end MatrixEntries

section PowerBasisBlockMatrix

/-- Index equivalence splitting `Fin n` into `Fin 1 ⊕ Fin (n - 1)` when `1 ≤ n`. -/
def blockIndexEquiv (n : ℕ) (hn : 1 ≤ n) : Fin 1 ⊕ Fin (n - 1) ≃ Fin n where
  toFun
    | Sum.inl _ => ⟨0, hn⟩
    | Sum.inr i => ⟨(i : ℕ) + 1, by omega⟩
  invFun k :=
    if hk : (k : ℕ) = 0 then Sum.inl 0 else Sum.inr ⟨(k : ℕ) - 1, by omega⟩
  left_inv x := by
    rcases x with ⟨a, ha⟩ | ⟨i, hi⟩
    · simp; omega
    · simp
  right_inv k := by
    rcases eq_or_ne (k : ℕ) 0 with hk0 | hk0
    · simp [hk0, Fin.ext_iff]
    · simp [hk0, Fin.ext_iff]; omega

/-- Evaluation formula for `blockIndexEquiv`. -/
theorem blockIndexEquiv_apply (n : ℕ) (hn : 1 ≤ n) (x : Fin 1 ⊕ Fin (n - 1)) :
    blockIndexEquiv n hn x =
      match x with
      | Sum.inl _ => ⟨0, hn⟩
      | Sum.inr i => ⟨(i : ℕ) + 1, by omega⟩ := by
  rfl

@[simp]
theorem blockIndexEquiv_inl (n : ℕ) (hn : 1 ≤ n) (a : Fin 1) :
    blockIndexEquiv n hn (Sum.inl a) = ⟨0, hn⟩ := by
  rfl

@[simp]
theorem blockIndexEquiv_inr (n : ℕ) (hn : 1 ≤ n) (i : Fin (n - 1)) :
    blockIndexEquiv n hn (Sum.inr i) = ⟨(i : ℕ) + 1, by omega⟩ := by
  rfl

@[simp]
theorem blockIndexEquiv_symm_zero (n : ℕ) (hn : 1 ≤ n) :
    (blockIndexEquiv n hn).symm ⟨0, hn⟩ = Sum.inl 0 := by
  rfl

@[simp]
theorem blockIndexEquiv_symm_succ (n : ℕ) (hn : 1 ≤ n) (i : Fin (n - 1)) :
    (blockIndexEquiv n hn).symm ⟨(i : ℕ) + 1, by omega⟩ = Sum.inr i := by
  simp [blockIndexEquiv]

/-- Index equivalence between `Fin 1 ⊕ Fin (n - 1)` and `(truncPowerBasis L n).dim` for
`1 ≤ n`. -/
noncomputable def pbEquiv (L : Type*) [Field L] (n : ℕ) (hn : 1 ≤ n) :
    Fin 1 ⊕ Fin (n - 1) ≃ Fin (truncPowerBasis L n).dim :=
  (blockIndexEquiv n hn).trans (finCongr (truncPowerBasis_dim n).symm)

/-- Unfolding lemma for `pbEquiv`. -/
theorem pbEquiv_def {L : Type*} [Field L] (n : ℕ) (hn : 1 ≤ n) :
    pbEquiv L n hn = (blockIndexEquiv n hn).trans (finCongr (truncPowerBasis_dim n).symm) := by
  rfl

/-- Evaluation of `pbEquiv`. -/
theorem pbEquiv_apply {L : Type*} [Field L] (n : ℕ) (hn : 1 ≤ n) (x : Fin 1 ⊕ Fin (n - 1)) :
    pbEquiv L n hn x = finCongr (truncPowerBasis_dim n).symm (blockIndexEquiv n hn x) := by
  rfl

@[simp]
theorem pbEquiv_inl_val {L : Type*} [Field L] (n : ℕ) (hn : 1 ≤ n) (a : Fin 1) :
    (pbEquiv L n hn (Sum.inl a) : ℕ) = 0 := by
  rfl

@[simp]
theorem pbEquiv_inr_val {L : Type*} [Field L] (n : ℕ) (hn : 1 ≤ n) (i : Fin (n - 1)) :
    (pbEquiv L n hn (Sum.inr i) : ℕ) = (i : ℕ) + 1 := by
  rfl

section

variable {L : Type*} [Field L]

private lemma aut_root_zero_coeff {n : ℕ} (hn : 1 ≤ n)
    (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) :
    truncCoeff L n 0 (f (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n))) = 0 := by
  by_cases hn1 : n = 1
  · subst hn1
    have hr : AdjoinRoot.root ((Polynomial.X : L[X]) ^ 1) = 0 := by
      rw [← AdjoinRoot.mk_X, AdjoinRoot.mk_eq_zero, pow_one]
    rw [hr, map_zero, truncCoeff_zero]
  · obtain ⟨lam, _, hfr⟩ := aut_root_eq_sum_pos (by omega : 2 ≤ n) f
    rw [hfr, truncCoeff_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [truncCoeff_algebraMap_mul_root_pow, ite_eq_right (by omega)]

private lemma autMatrix_apply {n : ℕ} (f : TruncPoly L n ≃ₐ[L] TruncPoly L n)
    (i j : Fin (truncPowerBasis L n).dim) :
    LinearMap.toMatrix (truncPowerBasis L n).basis (truncPowerBasis L n).basis f.toLinearMap i j =
      truncCoeff L n (i : ℕ) (f ((AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ (j : ℕ))) := by
  rw [LinearMap.toMatrix_apply, truncPowerBasis_repr_apply, AlgEquiv.toLinearMap_apply,
    truncPowerBasis_basis_apply]

/-- Top-left `(0, 0)` entry of the power-basis matrix of `f` is `1`. -/
theorem autMatrix_zero_zero {n : ℕ} (hn : 1 ≤ n) (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) :
    LinearMap.toMatrix (truncPowerBasis L n).basis (truncPowerBasis L n).basis f.toLinearMap
      (pbEquiv L n hn (Sum.inl 0)) (pbEquiv L n hn (Sum.inl 0)) = 1 := by
  rw [autMatrix_apply, pbEquiv_inl_val, pow_zero, map_one, truncCoeff_one, ite_eq_left ⟨rfl, hn⟩]

/-- Top-right `(0, j + 1)` entries of the power-basis matrix of `f` vanish. -/
theorem autMatrix_zero_succ {n : ℕ} (hn : 1 ≤ n) (f : TruncPoly L n ≃ₐ[L] TruncPoly L n)
    (j : Fin (n - 1)) :
    LinearMap.toMatrix (truncPowerBasis L n).basis (truncPowerBasis L n).basis f.toLinearMap
      (pbEquiv L n hn (Sum.inl 0)) (pbEquiv L n hn (Sum.inr j)) = 0 := by
  rw [autMatrix_apply, pbEquiv_inl_val, pbEquiv_inr_val, map_pow, pow_succ']
  obtain ⟨z, hz⟩ := eq_add_root_mul hn (f (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)))
  rw [aut_root_zero_coeff hn f, map_zero, zero_add] at hz
  rw [hz, mul_assoc]
  have hmul : AdjoinRoot.root ((Polynomial.X : L[X]) ^ n) *
      (z * (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n) * z) ^ (j : ℕ)) =
      ∑ k : Fin n, algebraMap L (TruncPoly L n) (truncCoeff L n k
        (z * (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n) * z) ^ (j : ℕ))) *
        (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ ((k : ℕ) + 1) := by
    conv_lhs => rw [eq_sum_truncCoeff n (z * (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n) * z) ^
      (j : ℕ))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_left_comm, pow_succ']
  rw [hmul, truncCoeff_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [truncCoeff_algebraMap_mul_root_pow, ite_eq_right (by omega)]

/-- Bottom-left `(i + 1, 0)` entries of the power-basis matrix of `f` vanish. -/
theorem autMatrix_succ_zero {n : ℕ} (hn : 1 ≤ n) (f : TruncPoly L n ≃ₐ[L] TruncPoly L n)
    (i : Fin (n - 1)) :
    LinearMap.toMatrix (truncPowerBasis L n).basis (truncPowerBasis L n).basis f.toLinearMap
      (pbEquiv L n hn (Sum.inr i)) (pbEquiv L n hn (Sum.inl 0)) = 0 := by
  rw [autMatrix_apply, pbEquiv_inl_val, pbEquiv_inr_val, pow_zero, map_one, truncCoeff_one,
    ite_eq_right (by omega)]

/-- Bottom-right `(i + 1, j + 1)` entry of the power-basis matrix of `f` equals `α_{ij}(λ)`. -/
theorem autMatrix_succ_succ {n : ℕ} (hn : 2 ≤ n) (f : TruncPoly L n ≃ₐ[L] TruncPoly L n)
    (lam : Fin (n - 1) → L)
    (hfr : f (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) =
      ∑ k : Fin (n - 1), algebraMap L (TruncPoly L n) (lam k) *
        (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ ((k : ℕ) + 1))
    (i j : Fin (n - 1)) :
    LinearMap.toMatrix (truncPowerBasis L n).basis (truncPowerBasis L n).basis f.toLinearMap
      (pbEquiv L n (by omega) (Sum.inr i)) (pbEquiv L n (by omega) (Sum.inr j)) =
      alpha L n i j lam := by
  rw [autMatrix_apply, pbEquiv_inr_val, pbEquiv_inr_val, map_pow, hfr]
  have hmk : ∑ k : Fin (n - 1), algebraMap L (TruncPoly L n) (lam k) *
      (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ ((k : ℕ) + 1) =
      AdjoinRoot.mk ((Polynomial.X : L[X]) ^ n)
        (∑ k : Fin (n - 1), C (lam k) * X ^ ((k : ℕ) + 1)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
  rw [hmk, ← map_pow, truncCoeff_mk, ite_eq_left (by omega : (i : ℕ) + 1 < n),
    alpha_eq_coeff_pow]

/-- Matrix of `f : TruncPoly L n ≃ₐ[L] TruncPoly L n` in the power basis `(1, X, ..., X^{n-1})`
is block-diagonal `1 ⊕ A(λ)` (`2 ≤ n`). -/
theorem toMatrix_autTruncPoly_eq_fromBlocks {n : ℕ} (hn : 2 ≤ n)
    (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) (lam : Fin (n - 1) → L)
    (hfr : f (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) =
      ∑ k : Fin (n - 1), algebraMap L (TruncPoly L n) (lam k) *
        (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ ((k : ℕ) + 1)) :
    (LinearMap.toMatrix (truncPowerBasis L n).basis (truncPowerBasis L n).basis
      f.toLinearMap).submatrix (pbEquiv L n (by omega)) (pbEquiv L n (by omega)) =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) L) 0 0 (matrixA L n lam) := by
  ext a b
  rcases a with a | i <;> rcases b with b | j
  · rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
    simpa [Matrix.fromBlocks] using autMatrix_zero_zero (by omega) f
  · rw [Fin.fin_one_eq_zero a]
    simpa [Matrix.fromBlocks] using autMatrix_zero_succ (by omega) f j
  · rw [Fin.fin_one_eq_zero b]
    simpa [Matrix.fromBlocks] using autMatrix_succ_zero (by omega) f i
  · simpa [Matrix.fromBlocks] using autMatrix_succ_succ hn f lam hfr i j

end

end PowerBasisBlockMatrix

section GnSubgroupAndStarProduct

/-- Lower-right `(n - 1) × (n - 1)` submatrix of `f : TruncPoly L n ≃ₐ[L] TruncPoly L n` in the
power basis (`1 ≤ n`). -/
noncomputable def autSubmatrix (L : Type*) [Field L] {n : ℕ} (hn : 1 ≤ n)
    (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) : Matrix (Fin (n - 1)) (Fin (n - 1)) L :=
  (LinearMap.toMatrix (truncPowerBasis L n).basis (truncPowerBasis L n).basis
    f.toLinearMap).submatrix (fun i ↦ pbEquiv L n hn (Sum.inr i))
      (fun j ↦ pbEquiv L n hn (Sum.inr j))

section

variable {L : Type*} [Field L]

/-- Unfolding lemma for `autSubmatrix`. -/
theorem autSubmatrix_def {n : ℕ} (hn : 1 ≤ n) (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) :
    autSubmatrix L hn f =
      (LinearMap.toMatrix (truncPowerBasis L n).basis (truncPowerBasis L n).basis
        f.toLinearMap).submatrix (fun i ↦ pbEquiv L n hn (Sum.inr i))
          (fun j ↦ pbEquiv L n hn (Sum.inr j)) := by
  rfl

@[simp]
theorem autSubmatrix_apply {n : ℕ} (hn : 1 ≤ n) (f : TruncPoly L n ≃ₐ[L] TruncPoly L n)
    (i j : Fin (n - 1)) :
    autSubmatrix L hn f i j =
      LinearMap.toMatrix (truncPowerBasis L n).basis (truncPowerBasis L n).basis
        f.toLinearMap (pbEquiv L n hn (Sum.inr i)) (pbEquiv L n hn (Sum.inr j)) := by
  rfl

@[simp]
theorem autSubmatrix_one {n : ℕ} (hn : 1 ≤ n) :
    autSubmatrix L hn (1 : TruncPoly L n ≃ₐ[L] TruncPoly L n) = 1 := by
  ext i j
  rw [autSubmatrix_apply]
  change LinearMap.toMatrix (truncPowerBasis L n).basis (truncPowerBasis L n).basis
    LinearMap.id _ _ = _
  rw [LinearMap.toMatrix_id, Matrix.one_apply, Matrix.one_apply]
  simp [(pbEquiv L n hn).injective.eq_iff]

/-- Multiplicativity of `autSubmatrix`. -/
theorem autSubmatrix_mul {n : ℕ} (hn : 1 ≤ n)
    (f g : TruncPoly L n ≃ₐ[L] TruncPoly L n) :
    autSubmatrix L hn (f * g) = autSubmatrix L hn f * autSubmatrix L hn g := by
  ext i j
  rw [autSubmatrix_apply, Matrix.mul_apply]
  have hcomp : (f * g).toLinearMap = f.toLinearMap.comp g.toLinearMap := rfl
  rw [hcomp, LinearMap.toMatrix_comp (truncPowerBasis L n).basis (truncPowerBasis L n).basis
    (truncPowerBasis L n).basis, Matrix.mul_apply, ← Equiv.sum_comp (pbEquiv L n hn)]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one]
  have h0 : LinearMap.toMatrix (truncPowerBasis L n).basis (truncPowerBasis L n).basis
      g.toLinearMap (pbEquiv L n hn (Sum.inl 0)) (pbEquiv L n hn (Sum.inr j)) = 0 :=
    autMatrix_zero_succ hn g j
  rw [h0, mul_zero, zero_add]
  rfl

end

/-- Group homomorphism sending an `L`-algebra automorphism of `TruncPoly L n` to its
`(n - 1) × (n - 1)` matrix block in `GL (Fin (n - 1)) L`. -/
noncomputable def autToGL (L : Type*) [Field L] (n : ℕ) :
    (TruncPoly L n ≃ₐ[L] TruncPoly L n) →* GL (Fin (n - 1)) L :=
  if hn : 1 ≤ n then
    { toFun := fun f ↦
        { val := autSubmatrix L hn f
          inv := autSubmatrix L hn f⁻¹
          val_inv := by rw [← autSubmatrix_mul hn f f⁻¹, mul_inv_cancel, autSubmatrix_one]
          inv_val := by rw [← autSubmatrix_mul hn f⁻¹ f, inv_mul_cancel, autSubmatrix_one] }
      map_one' := Units.ext (autSubmatrix_one hn)
      map_mul' := fun f g ↦ Units.ext (autSubmatrix_mul hn f g) }
  else
    { toFun := fun _ ↦ 1
      map_one' := rfl
      map_mul' := fun _ _ ↦ (mul_one 1).symm }

section

variable {L : Type*} [Field L]

/-- Underlying matrix of `autToGL L n f`. -/
theorem autToGL_def (n : ℕ) (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) :
    (autToGL L n f : Matrix (Fin (n - 1)) (Fin (n - 1)) L) =
      if hn : 1 ≤ n then autSubmatrix L hn f else 1 := by
  dsimp only [autToGL]
  split_ifs <;> rfl

@[simp]
theorem coe_autToGL_of_one_le {n : ℕ} (hn : 1 ≤ n)
    (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) :
    (autToGL L n f : Matrix (Fin (n - 1)) (Fin (n - 1)) L) = autSubmatrix L hn f := by
  rw [autToGL_def, dite_eq_left hn]

/-- For `2 ≤ n`, `autToGL L n f` has underlying matrix `matrixA L n lam`. -/
theorem coe_autToGL_of_two_le {n : ℕ} (hn : 2 ≤ n) (f : TruncPoly L n ≃ₐ[L] TruncPoly L n)
    (lam : Fin (n - 1) → L)
    (hfr : f (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) =
      ∑ k : Fin (n - 1), algebraMap L (TruncPoly L n) (lam k) *
        (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ ((k : ℕ) + 1)) :
    (autToGL L n f : Matrix (Fin (n - 1)) (Fin (n - 1)) L) = matrixA L n lam := by
  rw [coe_autToGL_of_one_le (by omega : 1 ≤ n)]
  ext i j
  exact autMatrix_succ_succ hn f lam hfr i j

/-- For `1 ≤ n`, `autToGL L n` is injective. -/
theorem autToGL_injective (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (autToGL L n) := by
  intro f g hfg
  by_cases hn1 : n = 1
  · subst hn1
    exact Subsingleton.elim f g
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨lamf, _, hfrf⟩ := aut_root_eq_sum_pos hn2 f
    obtain ⟨lamg, _, hfrg⟩ := aut_root_eq_sum_pos hn2 g
    have hmat : matrixA L n lamf = matrixA L n lamg := by
      rw [← coe_autToGL_of_two_le hn2 f lamf hfrf, ← coe_autToGL_of_two_le hn2 g lamg hfrg, hfg]
    have hlam : lamf = lamg := by
      ext i
      have hent := congrFun (congrFun hmat i) ⟨0, by omega⟩
      simpa [matrixA_apply, alpha_col_zero hn2] using hent
    apply AlgEquiv.coe_toAlgHom_injective
    apply AdjoinRoot.algHom_ext
    dsimp only [AlgEquiv.coe_toAlgHom]
    rw [hfrf, hfrg, hlam]

private lemma vec_head_ne_zero_of_matrixA_eq {n : ℕ} (hn : 2 ≤ n)
    (M : GL (Fin (n - 1)) L) (lam : Fin (n - 1) → L)
    (hM : (M : Matrix (Fin (n - 1)) (Fin (n - 1)) L) = matrixA L n lam) :
    lam ⟨0, by omega⟩ ≠ 0 := by
  intro h0
  have hd : (M : Matrix (Fin (n - 1)) (Fin (n - 1)) L).det = 0 := by
    rw [hM, matrixA_det]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by simp [h0])
  exact M.det.ne_zero (by simpa [Matrix.GeneralLinearGroup.val_det_apply] using hd)

end

/-- The algebraic subgroup `G_n(L) ≤ GL (Fin (n - 1)) L` of matrices of the form `A(λ)`. -/
noncomputable def GnSubgroup (L : Type*) [Field L] (n : ℕ) : Subgroup (GL (Fin (n - 1)) L) where
  carrier := {M : GL (Fin (n - 1)) L |
    ∃ lam : Fin (n - 1) → L, (M : Matrix (Fin (n - 1)) (Fin (n - 1)) L) = matrixA L n lam}
  one_mem' := by
    refine ⟨fun k ↦ if (k : ℕ) = 0 then 1 else 0, ?_⟩
    by_cases hn2 : 2 ≤ n
    · have h1 := coe_autToGL_of_two_le hn2 (1 : TruncPoly L n ≃ₐ[L] TruncPoly L n)
        (fun k ↦ if (k : ℕ) = 0 then 1 else 0) (by
          rw [AlgEquiv.one_apply, Finset.sum_eq_single ⟨0, by omega⟩]
          · simp
          · intro k _ hk
            have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
            simp [hk0]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem)
      rw [map_one, Units.val_one] at h1
      exact h1
    · ext i
      exact absurd i.isLt (by omega)
  mul_mem' {M₁ M₂} h₁ h₂ := by
    by_cases hn2 : 2 ≤ n
    · rcases h₁ with ⟨lam₁, hM₁⟩
      rcases h₂ with ⟨lam₂, hM₂⟩
      have hdet₁ := vec_head_ne_zero_of_matrixA_eq hn2 M₁ lam₁ hM₁
      have hdet₂ := vec_head_ne_zero_of_matrixA_eq hn2 M₂ lam₂ hM₂
      let f₁ := autOfVec hn2 lam₁ hdet₁
      let f₂ := autOfVec hn2 lam₂ hdet₂
      have hf₁ : autToGL L n f₁ = M₁ := Units.ext <| by
        rw [coe_autToGL_of_two_le hn2 f₁ lam₁ (autOfVec_root hn2 lam₁ hdet₁), hM₁]
      have hf₂ : autToGL L n f₂ = M₂ := Units.ext <| by
        rw [coe_autToGL_of_two_le hn2 f₂ lam₂ (autOfVec_root hn2 lam₂ hdet₂), hM₂]
      obtain ⟨lam₁₂, _, hfr₁₂⟩ := aut_root_eq_sum_pos hn2 (f₁ * f₂)
      refine ⟨lam₁₂, ?_⟩
      rw [← hf₁, ← hf₂, ← map_mul, coe_autToGL_of_two_le hn2 (f₁ * f₂) lam₁₂ hfr₁₂]
    · refine ⟨fun i ↦ absurd i.isLt (by omega), ?_⟩
      ext i
      exact absurd i.isLt (by omega)
  inv_mem' {M} hM := by
    by_cases hn2 : 2 ≤ n
    · rcases hM with ⟨lam, hM'⟩
      have hdet := vec_head_ne_zero_of_matrixA_eq hn2 M lam hM'
      let f := autOfVec hn2 lam hdet
      have hf : autToGL L n f = M := Units.ext <| by
        rw [coe_autToGL_of_two_le hn2 f lam (autOfVec_root hn2 lam hdet), hM']
      obtain ⟨lam', _, hfr'⟩ := aut_root_eq_sum_pos hn2 f⁻¹
      refine ⟨lam', ?_⟩
      rw [← hf, ← map_inv, coe_autToGL_of_two_le hn2 f⁻¹ lam' hfr']
    · refine ⟨fun i ↦ absurd i.isLt (by omega), ?_⟩
      ext i
      exact absurd i.isLt (by omega)

section

variable {L : Type*} [Field L]

/-- Carrier definition of `GnSubgroup L n`. -/
theorem GnSubgroup_def (n : ℕ) :
    (GnSubgroup L n : Set (GL (Fin (n - 1)) L)) =
      {M : GL (Fin (n - 1)) L |
        ∃ lam : Fin (n - 1) → L, (M : Matrix (Fin (n - 1)) (Fin (n - 1)) L) = matrixA L n lam} := by
  rfl

@[simp]
theorem mem_gnSubgroup_iff_exists {n : ℕ} (M : GL (Fin (n - 1)) L) :
    M ∈ GnSubgroup L n ↔
      ∃ lam : Fin (n - 1) → L, (M : Matrix (Fin (n - 1)) (Fin (n - 1)) L) = matrixA L n lam := by
  rfl

/-- Parameterization of `G_n(L)` (`2 ≤ n`) by `Lˣ × (Fin (n - 2) → L)`: a matrix `M ∈ GL_{n-1}(L)`
belongs to `G_n(L)` if and only if `M = A(λ_1, ..., λ_{n-1})` for some
`(λ_1, ..., λ_{n-1}) ∈ Lˣ × L^{n-2}`. -/
theorem mem_gnSubgroup_iff_prod {n : ℕ} (hn : 2 ≤ n) (M : GL (Fin (n - 1)) L) :
    M ∈ GnSubgroup L n ↔
      ∃ p : Lˣ × (Fin (n - 2) → L), M = glMatrixAOfProd L hn p.1 p.2 := by
  rw [mem_gnSubgroup_iff_exists]
  constructor
  · rintro ⟨lam, hM⟩
    have h0 : lam ⟨0, by omega⟩ ≠ 0 := vec_head_ne_zero_of_matrixA_eq hn M lam hM
    refine ⟨pairOfVec hn lam h0, Units.ext ?_⟩
    rw [coe_glMatrixAOfProd, vecOfPair_pairOfVec, hM]
  · rintro ⟨p, rfl⟩
    exact ⟨vecOfPair p.1 p.2, coe_glMatrixAOfProd L hn p.1 p.2⟩

/-- Algebraic subgroup characterization of `G_n(L)`: `M ∈ G_n(L)` iff `M` is lower triangular
and every entry `(i, j)` equals `α_{ij}` evaluated on the first column of `M`. -/
theorem mem_gnSubgroup_iff {n : ℕ} (hn : 2 ≤ n) (M : GL (Fin (n - 1)) L) :
    M ∈ GnSubgroup L n ↔
      (∀ i j : Fin (n - 1), i < j → (M : Matrix (Fin (n - 1)) (Fin (n - 1)) L) i j = 0) ∧
      (∀ i j : Fin (n - 1), (M : Matrix (Fin (n - 1)) (Fin (n - 1)) L) i j =
        alpha L n i j (fun k ↦ (M : Matrix (Fin (n - 1)) (Fin (n - 1)) L) k ⟨0, by omega⟩)) := by
  rw [mem_gnSubgroup_iff_exists]
  constructor
  · rintro ⟨lam, hM⟩
    have hlam : (fun k : Fin (n - 1) ↦
        (M : Matrix (Fin (n - 1)) (Fin (n - 1)) L) k ⟨0, by omega⟩) = lam := by
      ext k
      rw [hM, matrixA_apply, alpha_col_zero hn]
    refine ⟨fun i j hij ↦ ?_, fun i j ↦ ?_⟩
    · rw [hM, matrixA_apply, alpha_eq_zero_of_lt hij]
    · rw [hlam, hM, matrixA_apply]
  · rintro ⟨_, halpha⟩
    exact ⟨fun k ↦ (M : Matrix (Fin (n - 1)) (Fin (n - 1)) L) k ⟨0, by omega⟩,
      Matrix.ext fun i j ↦ halpha i j⟩

/-- Image of any `f ∈ Aut_L(L[X]/(X^n))` under `autToGL` lies in `GnSubgroup L n`. -/
theorem autToGL_mem_gnSubgroup {n : ℕ} (hn : 1 ≤ n) (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) :
    autToGL L n f ∈ GnSubgroup L n := by
  rw [mem_gnSubgroup_iff_exists]
  by_cases hn2 : 2 ≤ n
  · obtain ⟨lam, _, hfr⟩ := aut_root_eq_sum_pos hn2 f
    exact ⟨lam, coe_autToGL_of_two_le hn2 f lam hfr⟩
  · refine ⟨fun i ↦ absurd i.isLt (by omega), ?_⟩
    ext i
    exact absurd i.isLt (by omega)

/-- The range of `autToGL L n` (`1 ≤ n`) is `GnSubgroup L n`. -/
theorem autToGL_range_eq_gnSubgroup (n : ℕ) (hn : 1 ≤ n) :
    (autToGL L n).range = GnSubgroup L n := by
  ext M
  simp only [MonoidHom.mem_range]
  constructor
  · rintro ⟨f, rfl⟩
    exact autToGL_mem_gnSubgroup hn f
  · intro hM
    by_cases hn2 : 2 ≤ n
    · rcases mem_gnSubgroup_iff_exists M |>.mp hM with ⟨lam, hM'⟩
      have hdet := vec_head_ne_zero_of_matrixA_eq hn2 M lam hM'
      refine ⟨autOfVec hn2 lam hdet, Units.ext ?_⟩
      rw [coe_autToGL_of_two_le hn2 _ lam (autOfVec_root hn2 lam hdet), hM']
    · refine ⟨1, ?_⟩
      ext i
      exact absurd i.isLt (by omega)

end

/-- Group isomorphism `G_n(L) ≃* Aut_L(L[X]/(X^n))` (`1 ≤ n`). -/
noncomputable def gnMulEquivAut (L : Type*) [Field L] (n : ℕ) (hn : 1 ≤ n) :
    GnSubgroup L n ≃* (TruncPoly L n ≃ₐ[L] TruncPoly L n) :=
  let φ := (autToGL L n).codRestrict (GnSubgroup L n) (autToGL_mem_gnSubgroup hn)
  have hbij : Function.Bijective φ := by
    refine ⟨fun f g h ↦ autToGL_injective n hn (congrArg Subtype.val h), fun ⟨M, hM⟩ ↦ ?_⟩
    have hmem : M ∈ (autToGL L n).range :=
      (autToGL_range_eq_gnSubgroup (L := L) n hn).symm ▸ hM
    obtain ⟨f, rfl⟩ := hmem
    exact ⟨f, rfl⟩
  (MulEquiv.ofBijective φ hbij).symm

section

variable {L : Type*} [Field L]

@[simp]
theorem gnMulEquivAut_symm_apply {n : ℕ} (hn : 1 ≤ n)
    (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) :
    (gnMulEquivAut L n hn).symm f = ⟨autToGL L n f, autToGL_mem_gnSubgroup hn f⟩ := by
  rfl

@[simp]
theorem autToGL_gnMulEquivAut {n : ℕ} (hn : 1 ≤ n) (M : GnSubgroup L n) :
    autToGL L n (gnMulEquivAut L n hn M) = (M : GL (Fin (n - 1)) L) :=
  congrArg Subtype.val ((gnMulEquivAut L n hn).symm_apply_apply M)

/-- Matrix form of `(gnMulEquivAut L n _).symm f` when `f(X) = ∑_{k=1}^{n-1} λ_k X^k` (`2 ≤ n`). -/
theorem gnMulEquivAut_symm_apply_coe {n : ℕ} (hn : 2 ≤ n)
    (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) (lam : Fin (n - 1) → L)
    (hfr : f (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) =
      ∑ k : Fin (n - 1), algebraMap L (TruncPoly L n) (lam k) *
        (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ ((k : ℕ) + 1)) :
    ((((gnMulEquivAut L n (by omega)).symm f : GnSubgroup L n) : GL (Fin (n - 1)) L) :
      Matrix (Fin (n - 1)) (Fin (n - 1)) L) = matrixA L n lam := by
  rw [gnMulEquivAut_symm_apply]
  exact coe_autToGL_of_two_le hn f lam hfr

/-- Action of `gnMulEquivAut L n _ M` on the generator `X` (`2 ≤ n`) in terms of the first column
of `M`. -/
theorem gnMulEquivAut_apply_root {n : ℕ} (hn : 2 ≤ n) (M : GnSubgroup L n) :
    gnMulEquivAut L n (by omega) M (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) =
      ∑ k : Fin (n - 1),
        algebraMap L (TruncPoly L n)
          ((M.1 : Matrix (Fin (n - 1)) (Fin (n - 1)) L) k ⟨0, by omega⟩) *
          (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ ((k : ℕ) + 1) := by
  obtain ⟨lam, _, hfr⟩ := aut_root_eq_sum_pos hn (gnMulEquivAut L n (by omega) M)
  have hcoe := gnMulEquivAut_symm_apply_coe hn (gnMulEquivAut L n (by omega) M) lam hfr
  rw [(gnMulEquivAut L n (by omega)).symm_apply_apply M] at hcoe
  rw [hfr]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hcoe, matrixA_apply, alpha_col_zero hn]

end

/-- The `⋆`-product on `Lˣ × (Fin (n - 2) → L)` (`2 ≤ n`), transferred from composition in
`G_n(L)` / `Aut_L(L[X]/(X^n))`. -/
def starMul (L : Type*) [Field L] (n : ℕ) (hn : 2 ≤ n)
    (p q : Lˣ × (Fin (n - 2) → L)) : Lˣ × (Fin (n - 2) → L) :=
  (p.1 * q.1, fun j ↦ ∑ i : Fin (n - 1),
    alpha L n ⟨(j : ℕ) + 1, by omega⟩ i (vecOfPair p.1 p.2) * vecOfPair q.1 q.2 i)

section

variable {L : Type*} [Field L]

/-- Unfolding lemma for `starMul`. -/
theorem starMul_def (n : ℕ) (hn : 2 ≤ n) :
    starMul L n hn = fun p q : Lˣ × (Fin (n - 2) → L) ↦
      (p.1 * q.1, fun j : Fin (n - 2) ↦ ∑ i : Fin (n - 1),
        alpha L n ⟨(j : ℕ) + 1, by omega⟩ i (vecOfPair p.1 p.2) * vecOfPair q.1 q.2 i) := by
  rfl

@[simp]
theorem starMul_fst (n : ℕ) (hn : 2 ≤ n) (p q : Lˣ × (Fin (n - 2) → L)) :
    (starMul L n hn p q).1 = p.1 * q.1 := by
  rfl

@[simp]
theorem starMul_snd_apply (n : ℕ) (hn : 2 ≤ n) (p q : Lˣ × (Fin (n - 2) → L))
    (j : Fin (n - 2)) :
    (starMul L n hn p q).2 j = ∑ i : Fin (n - 1),
      alpha L n ⟨(j : ℕ) + 1, by omega⟩ i (vecOfPair p.1 p.2) * vecOfPair q.1 q.2 i := by
  rfl

/-- Triangular summation formula for all coordinates of the `⋆`-product (`2 ≤ n`): for every
`k : Fin (n - 1)`, the `k`-th coordinate of `p ⋆ q` equals
`∑_{i ≤ k} α_{k,i}(λ) λ'_i`. -/
theorem vecOfPair_starMul_eq_sum_le {n : ℕ} (hn : 2 ≤ n)
    (p q : Lˣ × (Fin (n - 2) → L)) (k : Fin (n - 1)) :
    vecOfPair (starMul L n hn p q).1 (starMul L n hn p q).2 k =
      ∑ i ∈ Finset.univ.filter (· ≤ k),
        alpha L n k i (vecOfPair p.1 p.2) * vecOfPair q.1 q.2 i := by
  have hsum : (∑ i ∈ Finset.univ.filter (· ≤ k),
      alpha L n k i (vecOfPair p.1 p.2) * vecOfPair q.1 q.2 i) =
      ∑ i : Fin (n - 1), alpha L n k i (vecOfPair p.1 p.2) * vecOfPair q.1 q.2 i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    rw [Finset.mem_filter] at hi
    have hlt : k < i := lt_of_not_ge fun hle ↦ hi ⟨Finset.mem_univ i, hle⟩
    rw [alpha_eq_zero_of_lt hlt, zero_mul]
  rw [hsum]
  rcases k with ⟨k, hk⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [vecOfPair_zero hn, starMul_fst, Units.val_mul, Finset.sum_eq_single ⟨0, hk⟩]
    · rw [alpha_diag, zero_add, pow_one, vecOfPair_zero hn, vecOfPair_zero hn]
    · intro i _ hi
      have hlt : (⟨0, hk⟩ : Fin (n - 1)) < i :=
        Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hi0 ↦ hi (Fin.ext hi0))
      rw [alpha_eq_zero_of_lt hlt, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hj_lt : k - 1 < n - 2 := by omega
    have hk_eq : (⟨k, hk⟩ : Fin (n - 1)) = ⟨(⟨k - 1, hj_lt⟩ : Fin (n - 2)) + 1, by omega⟩ := by
      ext; dsimp; omega
    rw [hk_eq, vecOfPair_succ hn, starMul_snd_apply]

/-- `autEquivProd` intertwines automorphism composition with `starMul`. -/
theorem autEquivProd_mul {n : ℕ} (hn : 2 ≤ n) (f g : TruncPoly L n ≃ₐ[L] TruncPoly L n) :
    autEquivProd hn (f * g) = starMul L n hn (autEquivProd hn f) (autEquivProd hn g) := by
  let p := autEquivProd hn f
  let q := autEquivProd hn g
  have hf : f = (autEquivProd hn).symm p := ((autEquivProd hn).symm_apply_apply f).symm
  have hg : g = (autEquivProd hn).symm q := ((autEquivProd hn).symm_apply_apply g).symm
  have hp0 : vecOfPair p.1 p.2 ⟨0, by omega⟩ ≠ 0 := by
    rw [vecOfPair_zero hn]
    exact p.1.ne_zero
  have hq0 : vecOfPair q.1 q.2 ⟨0, by omega⟩ ≠ 0 := by
    rw [vecOfPair_zero hn]
    exact q.1.ne_zero
  have hpq0 :
      vecOfPair (autEquivProd hn (f * g)).1 (autEquivProd hn (f * g)).2 ⟨0, by omega⟩ ≠ 0 := by
    rw [vecOfPair_zero hn]
    exact (autEquivProd hn (f * g)).1.ne_zero
  have hfg_mat :
      matrixA L n (vecOfPair (autEquivProd hn (f * g)).1 (autEquivProd hn (f * g)).2) =
      matrixA L n (vecOfPair p.1 p.2) * matrixA L n (vecOfPair q.1 q.2) := by
    have hm1 : (autToGL L n f : Matrix (Fin (n - 1)) (Fin (n - 1)) L) =
        matrixA L n (vecOfPair p.1 p.2) := by
      rw [hf, autEquivProd_symm_apply]
      exact coe_autToGL_of_two_le hn _ _ (autOfVec_root hn (vecOfPair p.1 p.2) hp0)
    have hm2 : (autToGL L n g : Matrix (Fin (n - 1)) (Fin (n - 1)) L) =
        matrixA L n (vecOfPair q.1 q.2) := by
      rw [hg, autEquivProd_symm_apply]
      exact coe_autToGL_of_two_le hn _ _ (autOfVec_root hn (vecOfPair q.1 q.2) hq0)
    have hm12 : (autToGL L n (f * g) : Matrix (Fin (n - 1)) (Fin (n - 1)) L) =
        matrixA L n (vecOfPair (autEquivProd hn (f * g)).1 (autEquivProd hn (f * g)).2) := by
      have hfg' : f * g = (autEquivProd hn).symm (autEquivProd hn (f * g)) :=
        ((autEquivProd hn).symm_apply_apply (f * g)).symm
      conv_lhs => rw [hfg', autEquivProd_symm_apply]
      exact coe_autToGL_of_two_le hn _ _ (autOfVec_root hn _ hpq0)
    rw [← hm1, ← hm2, ← hm12, map_mul, Units.val_mul]
  ext
  · have h00 := congrFun (congrFun hfg_mat ⟨0, by omega⟩) ⟨0, by omega⟩
    simp only [matrixA_apply, alpha_diag, zero_add, pow_one, vecOfPair_zero hn,
      Matrix.mul_apply] at h00
    rw [Finset.sum_eq_single ⟨0, by omega⟩] at h00
    · simp only [alpha_diag, zero_add, pow_one, vecOfPair_zero hn] at h00
      exact h00
    · intro k _ hk
      have hlt : (⟨0, by omega⟩ : Fin (n - 1)) < k :=
        Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hk0 ↦ hk (Fin.ext hk0))
      rw [alpha_eq_zero_of_lt hlt, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · next j =>
    have hj0 := congrFun (congrFun hfg_mat ⟨(j : ℕ) + 1, by omega⟩) ⟨0, by omega⟩
    simp only [matrixA_apply, alpha_col_zero hn, vecOfPair_succ hn, Matrix.mul_apply] at hj0
    rw [hj0, starMul_snd_apply]

private lemma autEquivProd_symm_one_zero {n : ℕ} (hn : 2 ≤ n) :
    (1 : TruncPoly L n ≃ₐ[L] TruncPoly L n) = (autEquivProd hn).symm (1, 0) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AdjoinRoot.algHom_ext
  dsimp only [AlgEquiv.coe_toAlgHom]
  rw [AlgEquiv.one_apply, autEquivProd_symm_apply_root, Finset.sum_eq_single ⟨0, by omega⟩]
  · simp [vecOfPair_zero hn]
  · intro k _ hk
    have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [vecOfPair_apply, hk0]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

end

/-- Type synonym for `Lˣ × (Fin (n - 2) → L)` equipped with the `⋆`-group structure (`2 ≤ n`),
avoiding a typeclass diamond with `Prod.instMul`. -/
@[expose]
def StarParam (L : Type*) [Field L] {n : ℕ} (_hn : 2 ≤ n) : Type _ :=
  Lˣ × (Fin (n - 2) → L)

section

variable {L : Type*} [Field L]

/-- Equivalence reinterpreting `Lˣ × (Fin (n - 2) → L)` as `StarParam L hn`. -/
def StarParam.ofProd {n : ℕ} (hn : 2 ≤ n) :
    Lˣ × (Fin (n - 2) → L) ≃ StarParam L hn :=
  ⟨fun p ↦ p, fun p ↦ p, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Equivalence reinterpreting `StarParam L hn` as `Lˣ × (Fin (n - 2) → L)`. -/
def StarParam.toProd {n : ℕ} (hn : 2 ≤ n) :
    StarParam L hn ≃ Lˣ × (Fin (n - 2) → L) :=
  (StarParam.ofProd hn).symm

@[simp]
theorem StarParam.ofProd_symm {n : ℕ} (hn : 2 ≤ n) :
    (StarParam.ofProd (L := L) hn).symm = StarParam.toProd hn := by
  rfl

@[simp]
theorem StarParam.toProd_symm {n : ℕ} (hn : 2 ≤ n) :
    (StarParam.toProd (L := L) hn).symm = StarParam.ofProd hn := by
  rfl

@[simp]
theorem StarParam.toProd_ofProd {n : ℕ} (hn : 2 ≤ n) (p : Lˣ × (Fin (n - 2) → L)) :
    StarParam.toProd hn (StarParam.ofProd hn p) = p := by
  rfl

@[simp]
theorem StarParam.ofProd_toProd {n : ℕ} (hn : 2 ≤ n) (p : StarParam L hn) :
    StarParam.ofProd hn (StarParam.toProd hn p) = p := by
  rfl

/-- Extensionality for `StarParam L hn` via `StarParam.toProd`. -/
@[ext]
theorem StarParam.ext {n : ℕ} {hn : 2 ≤ n} {p q : StarParam L hn}
    (h : StarParam.toProd hn p = StarParam.toProd hn q) : p = q :=
  h

/-- Group structure on `StarParam L hn` given by the `⋆`-product `starMul` (`2 ≤ n`). -/
noncomputable instance instGroupStarParam {n : ℕ} (hn : 2 ≤ n) : Group (StarParam L hn) where
  mul p q := StarParam.ofProd hn (starMul L n hn (StarParam.toProd hn p) (StarParam.toProd hn q))
  one := StarParam.ofProd hn (1, 0)
  inv p := StarParam.ofProd hn
    (autEquivProd hn ((autEquivProd hn).symm (StarParam.toProd hn p))⁻¹)
  mul_assoc a b c := by
    apply (StarParam.toProd hn).injective
    change starMul L n hn (starMul L n hn (StarParam.toProd hn a) (StarParam.toProd hn b))
        (StarParam.toProd hn c) =
      starMul L n hn (StarParam.toProd hn a)
        (starMul L n hn (StarParam.toProd hn b) (StarParam.toProd hn c))
    have h := congrArg (autEquivProd hn)
      (mul_assoc ((autEquivProd hn).symm (StarParam.toProd hn a))
        ((autEquivProd hn).symm (StarParam.toProd hn b))
        ((autEquivProd hn).symm (StarParam.toProd hn c)))
    simpa only [autEquivProd_mul, Equiv.apply_symm_apply] using h
  one_mul a := by
    apply (StarParam.toProd hn).injective
    change starMul L n hn (1, 0) (StarParam.toProd hn a) = StarParam.toProd hn a
    have h := congrArg (autEquivProd hn)
      (one_mul ((autEquivProd hn).symm (StarParam.toProd hn a)))
    rw [autEquivProd_symm_one_zero hn] at h
    simpa only [autEquivProd_mul, Equiv.apply_symm_apply] using h
  mul_one a := by
    apply (StarParam.toProd hn).injective
    change starMul L n hn (StarParam.toProd hn a) (1, 0) = StarParam.toProd hn a
    have h := congrArg (autEquivProd hn)
      (mul_one ((autEquivProd hn).symm (StarParam.toProd hn a)))
    rw [autEquivProd_symm_one_zero hn] at h
    simpa only [autEquivProd_mul, Equiv.apply_symm_apply] using h
  inv_mul_cancel a := by
    apply (StarParam.toProd hn).injective
    change starMul L n hn
      (autEquivProd hn ((autEquivProd hn).symm (StarParam.toProd hn a))⁻¹)
      (StarParam.toProd hn a) = (1, 0)
    have h := congrArg (autEquivProd hn)
      (inv_mul_cancel ((autEquivProd hn).symm (StarParam.toProd hn a)))
    rw [autEquivProd_symm_one_zero hn, Equiv.apply_symm_apply] at h
    simpa only [autEquivProd_mul, Equiv.apply_symm_apply] using h

@[simp]
theorem StarParam.toProd_one {n : ℕ} (hn : 2 ≤ n) :
    StarParam.toProd hn (1 : StarParam L hn) = (1, 0) := by
  rfl

@[simp]
theorem StarParam.toProd_mul {n : ℕ} (hn : 2 ≤ n) (p q : StarParam L hn) :
    StarParam.toProd hn (p * q) =
      starMul L n hn (StarParam.toProd hn p) (StarParam.toProd hn q) := by
  rfl

end

/-- Group structure on `Lˣ × (Fin (n - 2) → L)` induced by `starMul` (`2 ≤ n`). -/
@[instance_reducible]
noncomputable def starGroup (L : Type*) [Field L] {n : ℕ} (hn : 2 ≤ n) :
    Group (Lˣ × (Fin (n - 2) → L)) where
  mul a b := StarParam.toProd hn (StarParam.ofProd hn a * StarParam.ofProd hn b)
  one := StarParam.toProd hn 1
  inv a := StarParam.toProd hn (StarParam.ofProd hn a)⁻¹
  div a b := StarParam.toProd hn (StarParam.ofProd hn a / StarParam.ofProd hn b)
  npow k a := StarParam.toProd hn (StarParam.ofProd hn a ^ k)
  zpow k a := StarParam.toProd hn (StarParam.ofProd hn a ^ k)
  mul_assoc a b c :=
    congrArg (StarParam.toProd hn)
      (mul_assoc (StarParam.ofProd hn a) (StarParam.ofProd hn b) (StarParam.ofProd hn c))
  one_mul a := congrArg (StarParam.toProd hn) (one_mul (StarParam.ofProd hn a))
  mul_one a := congrArg (StarParam.toProd hn) (mul_one (StarParam.ofProd hn a))
  inv_mul_cancel a := congrArg (StarParam.toProd hn) (inv_mul_cancel (StarParam.ofProd hn a))
  div_eq_mul_inv a b :=
    congrArg (StarParam.toProd hn)
      (div_eq_mul_inv (StarParam.ofProd hn a) (StarParam.ofProd hn b))
  npow_zero a := congrArg (StarParam.toProd hn) (Monoid.npow_zero (StarParam.ofProd hn a))
  npow_succ k a := congrArg (StarParam.toProd hn) (Monoid.npow_succ k (StarParam.ofProd hn a))
  zpow_zero' a := congrArg (StarParam.toProd hn) (DivInvMonoid.zpow_zero' (StarParam.ofProd hn a))
  zpow_succ' k a :=
    congrArg (StarParam.toProd hn) (DivInvMonoid.zpow_succ' k (StarParam.ofProd hn a))
  zpow_neg' k a :=
    congrArg (StarParam.toProd hn) (DivInvMonoid.zpow_neg' k (StarParam.ofProd hn a))

section

variable {L : Type*} [Field L]

/-- Identity of `starGroup`. -/
theorem starGroup_one {n : ℕ} (hn : 2 ≤ n) : (starGroup L hn).one = (1, 0) := by
  rfl

/-- Multiplication of `starGroup` agrees with `starMul`. -/
theorem starGroup_mul {n : ℕ} (hn : 2 ≤ n) (a b : Lˣ × (Fin (n - 2) → L)) :
    (starGroup L hn).mul a b = starMul L n hn a b := by
  rfl

/-- Group isomorphism between `StarParam L hn` (`Lˣ × L^{n-2}` under `⋆`) and
`Aut_L(L[X]/(X^n))` for `2 ≤ n`. -/
noncomputable def starParamMulEquivAut {n : ℕ} (hn : 2 ≤ n) :
    StarParam L hn ≃* (TruncPoly L n ≃ₐ[L] TruncPoly L n) where
  toFun p := (autEquivProd hn).symm (StarParam.toProd hn p)
  invFun f := StarParam.ofProd hn (autEquivProd hn f)
  left_inv p := by simp
  right_inv f := by simp
  map_mul' p q := by
    apply (autEquivProd hn).injective
    rw [Equiv.apply_symm_apply, autEquivProd_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl

@[simp]
theorem starParamMulEquivAut_apply {n : ℕ} (hn : 2 ≤ n) (p : StarParam L hn) :
    starParamMulEquivAut hn p = (autEquivProd hn).symm (StarParam.toProd hn p) := by
  rfl

@[simp]
theorem starParamMulEquivAut_symm_apply {n : ℕ} (hn : 2 ≤ n)
    (f : TruncPoly L n ≃ₐ[L] TruncPoly L n) :
    (starParamMulEquivAut hn).symm f = StarParam.ofProd hn (autEquivProd hn f) := by
  rfl

/-- Action of `starParamMulEquivAut hn p` on `X`. -/
theorem starParamMulEquivAut_apply_root {n : ℕ} (hn : 2 ≤ n) (p : StarParam L hn) :
    starParamMulEquivAut hn p (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) =
      ∑ k : Fin (n - 1),
        algebraMap L (TruncPoly L n)
          (vecOfPair (StarParam.toProd hn p).1 (StarParam.toProd hn p).2 k) *
          (AdjoinRoot.root ((Polynomial.X : L[X]) ^ n)) ^ ((k : ℕ) + 1) := by
  rw [starParamMulEquivAut_apply, autEquivProd_symm_apply_root]

/-- Group isomorphism between `StarParam L hn` (`Lˣ × L^{n-2}` under `⋆`) and `G_n(L)`
for `2 ≤ n`. -/
noncomputable def starParamMulEquivGn {n : ℕ} (hn : 2 ≤ n) :
    StarParam L hn ≃* GnSubgroup L n :=
  (starParamMulEquivAut hn).trans (gnMulEquivAut L n (by omega)).symm

/-- Unfolding lemma for `starParamMulEquivGn`. -/
theorem starParamMulEquivGn_def {n : ℕ} (hn : 2 ≤ n) :
    (starParamMulEquivGn hn : StarParam L hn ≃* GnSubgroup L n) =
      (starParamMulEquivAut hn).trans (gnMulEquivAut L n (by omega)).symm := by
  rfl

@[simp]
theorem starParamMulEquivGn_apply {n : ℕ} (hn : 2 ≤ n) (p : StarParam L hn) :
    starParamMulEquivGn hn p =
      (gnMulEquivAut L n (by omega)).symm (starParamMulEquivAut hn p) := by
  rfl

/-- Underlying matrix of `starParamMulEquivGn hn p` equals
`matrixA L n (vecOfPair (StarParam.toProd hn p).1 (StarParam.toProd hn p).2)`. -/
theorem starParamMulEquivGn_apply_coe {n : ℕ} (hn : 2 ≤ n) (p : StarParam L hn) :
    (((starParamMulEquivGn hn p : GnSubgroup L n) : GL (Fin (n - 1)) L) :
      Matrix (Fin (n - 1)) (Fin (n - 1)) L) =
      matrixA L n (vecOfPair (StarParam.toProd hn p).1 (StarParam.toProd hn p).2) := by
  rw [starParamMulEquivGn_apply]
  refine gnMulEquivAut_symm_apply_coe hn (starParamMulEquivAut hn p)
    (vecOfPair (StarParam.toProd hn p).1 (StarParam.toProd hn p).2) ?_
  exact starParamMulEquivAut_apply_root hn p

end

end GnSubgroupAndStarProduct

section SanityCheck

/-- Non-vacuity sanity check on `TruncPoly ℚ 3`: explicit computation of `matrixA`, `starMul`,
`autEquivProd (f * g)`, `starParamMulEquivGn`, and non-commutativity of `Aut_ℚ(ℚ[X]/(X^3))`. -/
theorem sanityCheck_truncPoly_rat_three :
    let hn : 2 ≤ 3 := by decide
    let p : StarParam ℚ hn := StarParam.ofProd hn (Units.mk0 (2 : ℚ) (by norm_num), fun _ ↦ 3)
    let q : StarParam ℚ hn := StarParam.ofProd hn (Units.mk0 (5 : ℚ) (by norm_num), fun _ ↦ 7)
    let f := starParamMulEquivAut hn p
    let g := starParamMulEquivAut hn q
    autEquivProd hn (f * g) =
        starMul ℚ 3 hn (StarParam.toProd hn p) (StarParam.toProd hn q) ∧
      ((StarParam.toProd hn (p * q)).1 : ℚ) = 10 ∧
      (StarParam.toProd hn (p * q)).2 0 = 43 ∧
      (StarParam.toProd hn (q * p)).2 0 = 89 ∧
      p * q ≠ q * p ∧
      matrixA ℚ 3 (vecOfPair (StarParam.toProd hn p).1 (StarParam.toProd hn p).2) =
        Matrix.of ![![(2 : ℚ), 0], ![3, 4]] ∧
      matrixA ℚ 3 (vecOfPair (autEquivProd hn (f * g)).1 (autEquivProd hn (f * g)).2) =
        matrixA ℚ 3 (vecOfPair (StarParam.toProd hn p).1 (StarParam.toProd hn p).2) *
          matrixA ℚ 3 (vecOfPair (StarParam.toProd hn q).1 (StarParam.toProd hn q).2) ∧
      (((starParamMulEquivGn hn (p * q) : GnSubgroup ℚ 3) : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ) = Matrix.of ![![(10 : ℚ), 0], ![43, 100]] := by
  intro hn p q f g
  let p0 := StarParam.toProd hn p
  let q0 := StarParam.toProd hn q
  have hp_fst : (p0.1 : ℚ) = 2 := rfl
  have hp_snd : p0.2 0 = 3 := rfl
  have hq_fst : (q0.1 : ℚ) = 5 := rfl
  have hq_snd : q0.2 0 = 7 := rfl
  have hv0 : vecOfPair p0.1 p0.2 0 = 2 := by
    simpa [hp_fst] using vecOfPair_zero hn p0.1 p0.2
  have hv1 : vecOfPair p0.1 p0.2 1 = 3 := by
    simpa [hp_snd] using vecOfPair_succ hn p0.1 p0.2 0
  have hw0 : vecOfPair q0.1 q0.2 0 = 5 := by
    simpa [hq_fst] using vecOfPair_zero hn q0.1 q0.2
  have hw1 : vecOfPair q0.1 q0.2 1 = 7 := by
    simpa [hq_snd] using vecOfPair_succ hn q0.1 q0.2 0
  have hprod : autEquivProd hn (f * g) = starMul ℚ 3 hn p0 q0 := by
    rw [autEquivProd_mul hn f g]
    simp only [f, g, p0, q0, starParamMulEquivAut_apply, Equiv.apply_symm_apply]
  have hpq1 : ((StarParam.toProd hn (p * q)).1 : ℚ) = 10 := by
    rw [StarParam.toProd_mul, starMul_fst, Units.val_mul]
    change (p0.1 : ℚ) * (q0.1 : ℚ) = 10
    rw [hp_fst, hq_fst]
    norm_num
  have hpq2 : (StarParam.toProd hn (p * q)).2 0 = 43 := by
    rw [StarParam.toProd_mul, starMul_snd_apply, Fin.sum_univ_two]
    have ha0 : alpha ℚ 3 1 0 (vecOfPair p0.1 p0.2) = 3 := by
      simpa [hv1] using alpha_col_zero hn (1 : Fin 2) (vecOfPair p0.1 p0.2)
    have ha1 : alpha ℚ 3 1 1 (vecOfPair p0.1 p0.2) = 4 := by
      rw [alpha_diag, show (⟨0, _⟩ : Fin 2) = 0 from rfl, hv0]
      norm_num
    change alpha ℚ 3 1 0 (vecOfPair p0.1 p0.2) * vecOfPair q0.1 q0.2 0 +
      alpha ℚ 3 1 1 (vecOfPair p0.1 p0.2) * vecOfPair q0.1 q0.2 1 = 43
    rw [ha0, ha1, hw0, hw1]
    norm_num
  have hqp2 : (StarParam.toProd hn (q * p)).2 0 = 89 := by
    rw [StarParam.toProd_mul, starMul_snd_apply, Fin.sum_univ_two]
    have hb0 : alpha ℚ 3 1 0 (vecOfPair q0.1 q0.2) = 7 := by
      simpa [hw1] using alpha_col_zero hn (1 : Fin 2) (vecOfPair q0.1 q0.2)
    have hb1 : alpha ℚ 3 1 1 (vecOfPair q0.1 q0.2) = 25 := by
      rw [alpha_diag, show (⟨0, _⟩ : Fin 2) = 0 from rfl, hw0]
      norm_num
    change alpha ℚ 3 1 0 (vecOfPair q0.1 q0.2) * vecOfPair p0.1 p0.2 0 +
      alpha ℚ 3 1 1 (vecOfPair q0.1 q0.2) * vecOfPair p0.1 p0.2 1 = 89
    rw [hb0, hb1, hv0, hv1]
    norm_num
  have hne : p * q ≠ q * p := by
    intro h
    have h2 : (StarParam.toProd hn (p * q)).2 0 = (StarParam.toProd hn (q * p)).2 0 :=
      congrArg (fun x ↦ (StarParam.toProd hn x).2 0) h
    rw [hpq2, hqp2] at h2
    norm_num at h2
  have h01 : (0 : Fin 2) < (1 : Fin 2) := by decide
  have hmatA : matrixA ℚ 3 (vecOfPair p0.1 p0.2) = Matrix.of ![![(2 : ℚ), 0], ![3, 4]] := by
    ext i j
    fin_cases i <;> fin_cases j
    · rw [matrixA_apply, alpha_diag, show (⟨0, _⟩ : Fin 2) = 0 from rfl, hv0]; norm_num
    · rw [matrixA_apply, alpha_eq_zero_of_lt h01]; rfl
    · simpa [matrixA_apply, hv1] using alpha_col_zero hn (1 : Fin 2) (vecOfPair p0.1 p0.2)
    · rw [matrixA_apply, alpha_diag, show (⟨0, _⟩ : Fin 2) = 0 from rfl, hv0]; norm_num
  have hmatQ : matrixA ℚ 3 (vecOfPair q0.1 q0.2) = Matrix.of ![![(5 : ℚ), 0], ![7, 25]] := by
    ext i j
    fin_cases i <;> fin_cases j
    · rw [matrixA_apply, alpha_diag, show (⟨0, _⟩ : Fin 2) = 0 from rfl, hw0]; norm_num
    · rw [matrixA_apply, alpha_eq_zero_of_lt h01]; rfl
    · simpa [matrixA_apply, hw1] using alpha_col_zero hn (1 : Fin 2) (vecOfPair q0.1 q0.2)
    · rw [matrixA_apply, alpha_diag, show (⟨0, _⟩ : Fin 2) = 0 from rfl, hw0]; norm_num
  have hpq_v0 :
      vecOfPair (n := 3) (StarParam.toProd hn (p * q)).1 (StarParam.toProd hn (p * q)).2 0 = 10 :=
    (vecOfPair_zero hn (StarParam.toProd hn (p * q)).1 (StarParam.toProd hn (p * q)).2).trans hpq1
  have hpq_v1 :
      vecOfPair (n := 3) (StarParam.toProd hn (p * q)).1 (StarParam.toProd hn (p * q)).2 1 = 43 :=
    (vecOfPair_succ hn (StarParam.toProd hn (p * q)).1 (StarParam.toProd hn (p * q)).2 0).trans
      hpq2
  have hmatPQ : (((starParamMulEquivGn hn (p * q) : GnSubgroup ℚ 3) : GL (Fin 2) ℚ) :
      Matrix (Fin 2) (Fin 2) ℚ) = Matrix.of ![![(10 : ℚ), 0], ![43, 100]] := by
    rw [starParamMulEquivGn_apply_coe]
    ext i j
    fin_cases i <;> fin_cases j
    · rw [matrixA_apply, alpha_diag, show (⟨0, _⟩ : Fin 2) = 0 from rfl, hpq_v0]; norm_num
    · rw [matrixA_apply, alpha_eq_zero_of_lt h01]; rfl
    · rw [matrixA_apply]
      exact (alpha_col_zero hn (1 : Fin 2)
        (vecOfPair (StarParam.toProd hn (p * q)).1 (StarParam.toProd hn (p * q)).2)).trans hpq_v1
    · rw [matrixA_apply, alpha_diag, show (⟨0, _⟩ : Fin 2) = 0 from rfl, hpq_v0]; norm_num
  have hmat_mul :
      matrixA ℚ 3 (vecOfPair (autEquivProd hn (f * g)).1 (autEquivProd hn (f * g)).2) =
      matrixA ℚ 3 (vecOfPair p0.1 p0.2) * matrixA ℚ 3 (vecOfPair q0.1 q0.2) := by
    have heq : autEquivProd hn (f * g) = StarParam.toProd hn (p * q) := by
      rw [hprod, StarParam.toProd_mul]
    rw [heq, ← starParamMulEquivGn_apply_coe hn (p * q), hmatPQ, hmatA, hmatQ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  exact ⟨hprod, hpq1, hpq2, hqp2, hne, hmatA, hmat_mul, hmatPQ⟩

end SanityCheck

end Papers.arxiv_2512_20187

end
