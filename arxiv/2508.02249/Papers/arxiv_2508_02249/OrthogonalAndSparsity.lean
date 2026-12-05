module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kuhlmann, Robert Weismantel, "A
   Threshold Number for the Shortest Vector Problem in the Infinity Norm", arXiv:2508.02249
   (v4), https://arxiv.org/abs/2508.02249v4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02249.Defs

import PaperLib.LinearAlgebra.Matrix.Adjugate
import PaperLib.Optimization.IntegerProgramming.DifferenceConstraints
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Existence

/-!
# Orthogonal Lattice Subdeterminants and Sparse Optimal Integer Solutions Lower Bound

This module establishes Lemma `\label{lemma_orthogonal_lattices}` (together with the Hermite
normal form orthogonal lattice basis construction used to switch from standard form to inequality
form in Section `\label{sec_standard_form_proofs}`) and Proposition
`\label{prop_lower_bound_sparsity}` (the explicit totally $\Delta$-modular construction in which
the all-ones vector $\mathbf{1}$ is the unique nonnegative integer solution, yielding support size
$m + \Delta - 1$ for every objective vector $c \in \mathbb{R}^n$).

## Main declarations

- `Papers.arxiv_2508_02249.lemma_orthogonal_lattices_nat`,
  `Papers.arxiv_2508_02249.lemma_orthogonal_lattices`: complementary subdeterminant identity
  `\label{lemma_orthogonal_lattices}` in integer (`ℕ`) and rational (`ℚ`) forms.
- `Papers.arxiv_2508_02249.exists_orthogonal_lattice_basis`: Hermite normal form construction of
  an integral basis $W \in \mathbb{Z}^{n \times (n - m)}$ of $\ker(A) \cap \mathbb{Z}^n$ with
  $\gcd(W) = 1$, real kernel parametrization, and $(\Delta / \gcd(A))$-modularity whenever $A$ is
  row $\Delta$-modular.
- `Papers.arxiv_2508_02249.sparsityLowerMatrix`,
  `Papers.arxiv_2508_02249.sparsityLowerRhs`: the explicit $m \times n$ matrix $A$ and
  right-hand side $b$ for $m = (\Delta - 1)^2 + 1$ and $n = (\Delta - 1)^2 + \Delta$ from the
  proof of Proposition `\label{prop_lower_bound_sparsity}`.
- `Papers.arxiv_2508_02249.sparsityLowerMatrix_isTotallyDeltaModular`: proof that
  `sparsityLowerMatrix Δ` is totally $\Delta$-modular for all $\Delta \ge 1$.
- `Papers.arxiv_2508_02249.sparsityLowerMatrix_unique_nonneg_int_sol`: proof that the all-ones
  vector `fun _ ↦ 1` is the unique nonnegative integer solution to
  `sparsityLowerMatrix Δ *ᵥ z = sparsityLowerRhs Δ`.
- `Papers.arxiv_2508_02249.prop_lower_bound_sparsity`: Proposition
  `\label{prop_lower_bound_sparsity}`, establishing both non-vacuous existence of an optimal
  standard-form ILP solution for every $c \in \mathbb{R}^n$ and exact support size
  $|\mathrm{supp}(z^*)| = m + \Delta - 1$ for every optimal solution $z^*$.

## Source correspondence

Corresponds to Sections 2 and 4 of `shortest_vector.tex`
(`arXiv:2508.02249v4`):
- `\label{lemma_orthogonal_lattices}` (lines 505–512): `lemma_orthogonal_lattices_nat`,
  `lemma_orthogonal_lattices`, `exists_orthogonal_lattice_basis`.
- `\label{prop_lower_bound_sparsity}` (lines 210–217, 527–558): `sparsityLowerMatrix`,
  `sparsityLowerRhs`, `sparsityLowerMatrix_isTotallyDeltaModular`,
  `sparsityLowerMatrix_unique_nonneg_int_sol`, `prop_lower_bound_sparsity`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_02249

open Matrix

/-! ### Part 1: Orthogonal Lattice Subdeterminants -/

/-- `Matrix.rank` of an integer matrix coincides with `Matrix.rank` of its transpose. -/
private lemma rank_transpose_int {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Aᵀ.rank = A.rank := by
  obtain ⟨k₁, H₁, U₁, h₁⟩ := Matrix.exists_isHermiteDecomposition A
  obtain ⟨k₂, H₂, U₂, h₂⟩ := Matrix.exists_isHermiteDecomposition Aᵀ
  have hQ₁ : (A.map (Int.cast : ℤ → ℚ)).rank = k₁ := h₁.rank_map_eq
  have hQ₂ : (Aᵀ.map (Int.cast : ℤ → ℚ)).rank = k₂ := h₂.rank_map_eq
  have htr : Aᵀ.map (Int.cast : ℤ → ℚ) = (A.map (Int.cast : ℤ → ℚ))ᵀ := rfl
  rw [h₂.rank_eq, h₁.rank_eq, ← hQ₂, ← hQ₁, htr, Matrix.rank_transpose]

/-- Full-row-rank Hermite normal form decomposition: if `HasFullColRank Aᵀ`, then `m ≤ n` and
there exist a square Hermite matrix `H : Matrix (Fin m) (Fin m) ℤ` with `0 < H.det` and a
unimodular matrix `U : GL (Fin n) ℤ` such that `A * U = hermitePad H n`. -/
private lemma exists_fullRowRank_hermite {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : HasFullColRank Aᵀ) :
    ∃ (H : Matrix (Fin m) (Fin m) ℤ) (U : GL (Fin n) ℤ),
      m ≤ n ∧ H.IsHermiteNormalForm ∧ 0 < H.det ∧
        IsHermiteDecomposition A H U.val U⁻¹.val := by
  have hmn : m ≤ n := hA.le_rows
  have hrank : A.rank = m := by
    rw [← rank_transpose_int, ← hasFullColRank_def]
    exact hA
  obtain ⟨k, H, U, hdecomp⟩ := Matrix.exists_isHermiteDecomposition A
  have hk : k = m := hdecomp.rank_eq.symm.trans hrank
  subst hk
  exact ⟨H, U, hmn, hdecomp.isHermiteNormalForm, hdecomp.isHermiteNormalForm.det_pos, hdecomp⟩

/-- If `P * Q = 1` for `P : Matrix (Fin k) (Fin n) ℤ` and `Q : Matrix (Fin n) (Fin k) ℤ`, then
`fullRankRowSubdetGcd P = 1` and `fullRankColSubdetGcd Q = 1`. -/
private lemma subdetGcd_eq_one_of_mul_eq_one {k n : ℕ}
    {P : Matrix (Fin k) (Fin n) ℤ} {Q : Matrix (Fin n) (Fin k) ℤ} (hPQ : P * Q = 1) :
    fullRankRowSubdetGcd P = 1 ∧ fullRankColSubdetGcd Q = 1 := by
  have hcb : (1 : ℤ) =
      ∑ e : Fin k ↪o Fin n, (P.submatrix id e).det * (Q.submatrix e id).det := by
    rw [← Matrix.det_one (n := Fin k) (R := ℤ), ← hPQ, Matrix.det_mul_eq_sum_fin_orderEmb]
  constructor
  · apply Nat.eq_one_of_dvd_one
    have hdvd : (fullRankRowSubdetGcd P : ℤ) ∣ (1 : ℤ) := by
      rw [hcb]
      refine Finset.dvd_sum fun e _ ↦ dvd_mul_of_dvd_left ?_ _
      exact Int.natCast_dvd.mpr (fullRankRowSubdetGcd_dvd P e)
    exact Int.ofNat_dvd.mp hdvd
  · apply Nat.eq_one_of_dvd_one
    have hdvd : (fullRankColSubdetGcd Q : ℤ) ∣ (1 : ℤ) := by
      rw [hcb]
      refine Finset.dvd_sum fun e _ ↦ dvd_mul_of_dvd_right ?_ _
      exact Int.natCast_dvd.mpr (fullRankColSubdetGcd_dvd Q e)
    exact Int.ofNat_dvd.mp hdvd

/-- Left-multiplication by `H : Matrix (Fin m) (Fin m) ℤ` scales `fullRankRowSubdetGcd` by
`H.det.natAbs`. -/
private lemma fullRankRowSubdetGcd_left_mul {m n : ℕ}
    (H : Matrix (Fin m) (Fin m) ℤ) (P : Matrix (Fin m) (Fin n) ℤ) :
    fullRankRowSubdetGcd (H * P) = H.det.natAbs * fullRankRowSubdetGcd P := by
  apply Nat.dvd_antisymm
  · by_cases h0 : H.det.natAbs = 0
    · rw [h0, zero_mul]
      have hH0 : H.det = 0 := Int.natAbs_eq_zero.mp h0
      have hgcd0 : fullRankRowSubdetGcd (H * P) = 0 := by
        apply zero_dvd_iff.mp
        rw [dvd_fullRankRowSubdetGcd_iff]
        intro c
        have hsub : (H * P).submatrix id c = H * P.submatrix id c := by
          ext i j; simp [Matrix.mul_apply, Matrix.submatrix]
        rw [hsub, Matrix.det_mul, hH0, zero_mul]
        exact dvd_zero 0
      rw [hgcd0]
    · have hdiv_all : ∀ c : Fin m → Fin n,
          H.det.natAbs ∣ ((H * P).submatrix id c).det.natAbs := fun c ↦ by
        have hsub : (H * P).submatrix id c = H * P.submatrix id c := by
          ext i j; simp [Matrix.mul_apply, Matrix.submatrix]
        rw [hsub, Matrix.det_mul, Int.natAbs_mul]
        exact dvd_mul_right _ _
      obtain ⟨q, hq⟩ := dvd_fullRankRowSubdetGcd_iff.mpr hdiv_all
      rw [hq]
      refine Nat.mul_dvd_mul_left H.det.natAbs ?_
      rw [dvd_fullRankRowSubdetGcd_iff]
      intro c
      have hc := fullRankRowSubdetGcd_dvd (H * P) c
      have hsub : (H * P).submatrix id c = H * P.submatrix id c := by
        ext i j; simp [Matrix.mul_apply, Matrix.submatrix]
      rw [hq, hsub, Matrix.det_mul, Int.natAbs_mul] at hc
      exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero h0)).mp hc
  · rw [dvd_fullRankRowSubdetGcd_iff]
    intro c
    have hsub : (H * P).submatrix id c = H * P.submatrix id c := by
      ext i j; simp [Matrix.mul_apply, Matrix.submatrix]
    rw [hsub, Matrix.det_mul, Int.natAbs_mul]
    exact Nat.mul_dvd_mul_left _ (fullRankRowSubdetGcd_dvd P c)

/-- Right-multiplication by `K : Matrix (Fin k) (Fin k) ℤ` scales `fullRankColSubdetGcd` by
`K.det.natAbs`. -/
private lemma fullRankColSubdetGcd_right_mul {n k : ℕ}
    (Q : Matrix (Fin n) (Fin k) ℤ) (K : Matrix (Fin k) (Fin k) ℤ) :
    fullRankColSubdetGcd (Q * K) = K.det.natAbs * fullRankColSubdetGcd Q := by
  rw [fullRankColSubdetGcd_def, Matrix.transpose_mul, fullRankRowSubdetGcd_left_mul,
    Matrix.det_transpose, ← fullRankColSubdetGcd_def]

/-- Over `ℤ`, if `H : Matrix (Fin m) (Fin m) ℤ` has `H.det ≠ 0`, then `H.mulVec` is injective. -/
private lemma mulVec_injective_of_det_ne_zero_int {m : ℕ} {H : Matrix (Fin m) (Fin m) ℤ}
    (hH : H.det ≠ 0) : Function.Injective H.mulVec := by
  intro u v huv
  have hzero : H *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hadj := congrArg (H.adjugate *ᵥ ·) hzero
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hadj
  ext i
  have hi := congrFun hadj i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.sub_apply] at hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hH)

/-- Over a field `F` of characteristic zero, if `H : Matrix (Fin m) (Fin m) ℤ` has `H.det ≠ 0`,
then `(H.map (Int.cast : ℤ → F)).mulVec` is injective. -/
private lemma mulVec_map_injective_of_det_ne_zero {m : ℕ} {F : Type*} [Field F] [CharZero F]
    {H : Matrix (Fin m) (Fin m) ℤ} (hH : H.det ≠ 0) :
    Function.Injective (H.map (Int.cast : ℤ → F)).mulVec := by
  have hdetF : (H.map (Int.cast : ℤ → F)).det ≠ 0 := by
    have hcast : (H.map (Int.cast : ℤ → F)).det = (H.det : F) := by
      simpa using (RingHom.map_det (Int.castRingHom F) H).symm
    rw [hcast]
    exact Int.cast_ne_zero.mpr hH
  intro u v huv
  have hzero : (H.map (Int.cast : ℤ → F)) *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hadj := congrArg ((H.map (Int.cast : ℤ → F)).adjugate *ᵥ ·) hzero
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hadj
  ext i
  have hi := congrFun hadj i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.sub_apply] at hi
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hdetF)

/-- Complementary minor equality for inverse unimodular block-partitioned matrices: if
`P * U = 1` on `Fin n` with `m ≤ n`, `P₁` the top `m` rows of `P`, and `U₂` the right `n - m`
columns of `U`, then for every `I : Finset (Fin n)` with `I.card = m` and bijections
`eI : Fin m ≃ I`, `eIc : Fin (n - m) ≃ {j : Fin n // j ∉ I}`, we have
`|(P₁.submatrix id eI).det| = |(U₂.submatrix eIc id).det|`. -/
private lemma natAbs_det_topLeft_eq_botRight_of_mul_eq_one {m n : ℕ} (hmn : m ≤ n)
    {P U : Matrix (Fin n) (Fin n) ℤ} (hPU : P * U = 1) (hUdet : U.det.natAbs = 1)
    (I : Finset (Fin n)) (eI : Fin m ≃ I) (eIc : Fin (n - m) ≃ {j : Fin n // j ∉ I}) :
    let P₁ : Matrix (Fin m) (Fin n) ℤ := P.submatrix (Fin.castLE hmn) id
    let rightIdx : Fin (n - m) → Fin n := fun j ↦ ⟨m + j.1, by omega⟩
    let U₂ : Matrix (Fin n) (Fin (n - m)) ℤ := U.submatrix id rightIdx
    (P₁.submatrix id (fun k ↦ (eI k).1)).det.natAbs =
      (U₂.submatrix (fun k ↦ (eIc k).1) id).det.natAbs := by
  intro P₁ rightIdx U₂
  let U₁ : Matrix (Fin n) (Fin m) ℤ := U.submatrix id (Fin.castLE hmn)
  let σFun : Fin m ⊕ Fin (n - m) → Fin n :=
    Sum.elim (fun k ↦ (eI k).1) (fun k ↦ (eIc k).1)
  have hσ_inj : Function.Injective σFun := by
    intro a b hab
    cases a with
    | inl k₁ =>
      cases b with
      | inl k₂ => exact congrArg Sum.inl (eI.injective (Subtype.ext hab))
      | inr k₂ =>
        exfalso
        have hmem : σFun (Sum.inl k₁) ∈ I := (eI k₁).2
        rw [hab] at hmem
        exact (eIc k₂).2 hmem
    | inr k₁ =>
      cases b with
      | inl k₂ =>
        exfalso
        have hmem : σFun (Sum.inl k₂) ∈ I := (eI k₂).2
        rw [← hab] at hmem
        exact (eIc k₁).2 hmem
      | inr k₂ => exact congrArg Sum.inr (eIc.injective (Subtype.ext hab))
  have hσ_card : Fintype.card (Fin m ⊕ Fin (n - m)) = Fintype.card (Fin n) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let σ : Fin m ⊕ Fin (n - m) ≃ Fin n := Equiv.ofBijective σFun
    ((Fintype.bijective_iff_injective_and_card σFun).mpr ⟨hσ_inj, hσ_card⟩)
  let τ : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : m + (n - m) = n))
  have hτ_inl : ∀ k : Fin m, τ (Sum.inl k) = Fin.castLE hmn k := fun k ↦ by
    ext; simp [τ]
  have hτ_inr : ∀ k : Fin (n - m), τ (Sum.inr k) = rightIdx k := fun k ↦ by
    ext; simp [τ, rightIdx]
  let M₁ : Matrix (Fin m ⊕ Fin (n - m)) (Fin m ⊕ Fin (n - m)) ℤ :=
    Matrix.fromBlocks
      (P₁.submatrix id (fun k ↦ (eI k).1))
      (P₁.submatrix id (fun k ↦ (eIc k).1))
      0 1
  let M₂ : Matrix (Fin m ⊕ Fin (n - m)) (Fin m ⊕ Fin (n - m)) ℤ :=
    Matrix.fromBlocks
      (U₁.submatrix (fun k ↦ (eI k).1) id)
      (U₂.submatrix (fun k ↦ (eI k).1) id)
      (U₁.submatrix (fun k ↦ (eIc k).1) id)
      (U₂.submatrix (fun k ↦ (eIc k).1) id)
  have hM₂_eq : M₂ = U.submatrix σ τ := by
    ext r c
    cases r <;> cases c <;> simp [M₂, U₁, U₂, σ, σFun, hτ_inl, hτ_inr]
  have hM₂_det : M₂.det.natAbs = 1 := by
    rw [hM₂_eq]
    have habs := Matrix.abs_det_submatrix_equiv_equiv σ τ U
    have hnat : (U.submatrix σ τ).det.natAbs = U.det.natAbs := by
      rw [← Int.natCast_inj, Int.natCast_natAbs, Int.natCast_natAbs]
      exact habs
    simpa [hUdet] using hnat
  have hP₁U₁ : P₁.submatrix id (fun k ↦ (eI k).1) * U₁.submatrix (fun k ↦ (eI k).1) id +
      P₁.submatrix id (fun k ↦ (eIc k).1) * U₁.submatrix (fun k ↦ (eIc k).1) id = 1 := by
    ext i j
    have hsum : (∑ s : Fin m ⊕ Fin (n - m), P₁ i (σ s) * U₁ (σ s) j) =
        (P * U) (Fin.castLE hmn i) (Fin.castLE hmn j) := by
      rw [Matrix.mul_apply, ← σ.sum_comp]
      rfl
    rw [hPU] at hsum
    have hone : (1 : Matrix (Fin n) (Fin n) ℤ) (Fin.castLE hmn i) (Fin.castLE hmn j) =
        (1 : Matrix (Fin m) (Fin m) ℤ) i j := by
      simp [Matrix.one_apply, Fin.ext_iff]
    rw [hone, Fintype.sum_sum_type] at hsum
    simpa [Matrix.add_apply, Matrix.mul_apply, σ, σFun] using hsum
  have hP₁U₂ : P₁.submatrix id (fun k ↦ (eI k).1) * U₂.submatrix (fun k ↦ (eI k).1) id +
      P₁.submatrix id (fun k ↦ (eIc k).1) * U₂.submatrix (fun k ↦ (eIc k).1) id = 0 := by
    ext i j
    have hsum : (∑ s : Fin m ⊕ Fin (n - m), P₁ i (σ s) * U₂ (σ s) j) =
        (P * U) (Fin.castLE hmn i) (rightIdx j) := by
      rw [Matrix.mul_apply, ← σ.sum_comp]
      rfl
    rw [hPU] at hsum
    have hne : Fin.castLE hmn i ≠ rightIdx j := by
      intro heq
      have hval : (i : ℕ) = m + j.1 := congrArg Fin.val heq
      omega
    rw [Matrix.one_apply_ne hne, Fintype.sum_sum_type] at hsum
    simpa [Matrix.add_apply, Matrix.mul_apply, σ, σFun] using hsum
  have hprod : M₁ * M₂ = Matrix.fromBlocks 1 0
      (U₁.submatrix (fun k ↦ (eIc k).1) id) (U₂.submatrix (fun k ↦ (eIc k).1) id) := by
    simp only [M₁, M₂, Matrix.fromBlocks_multiply, hP₁U₁, hP₁U₂, Matrix.zero_mul,
      Matrix.one_mul, zero_add]
  have hdet_prod : (M₁ * M₂).det.natAbs =
      (U₂.submatrix (fun k ↦ (eIc k).1) id).det.natAbs := by
    rw [hprod, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hdet_M₁ : M₁.det.natAbs = (P₁.submatrix id (fun k ↦ (eI k).1)).det.natAbs := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  calc
    (P₁.submatrix id (fun k ↦ (eI k).1)).det.natAbs
        = M₁.det.natAbs * M₂.det.natAbs := by rw [hdet_M₁, hM₂_det, mul_one]
    _ = (M₁ * M₂).det.natAbs := by rw [← Int.natAbs_mul, ← Matrix.det_mul]
    _ = (U₂.submatrix (fun k ↦ (eIc k).1) id).det.natAbs := hdet_prod

/-- **Lemma `\label{lemma_orthogonal_lattices}` (natural-number cross-multiplied form).**
Let `A : Matrix (Fin m) (Fin n) ℤ` have full row rank (`HasFullColRank Aᵀ`) and
`W : Matrix (Fin n) (Fin (n - m)) ℤ` satisfy `A * W = 0`.
Then for every `I : Finset (Fin n)` with `I.card = m` and any bijections `eI : Fin m ≃ I` and
`eIc : Fin (n - m) ≃ {j : Fin n // j ∉ I}`,
`fullRankColSubdetGcd W * |(A.submatrix id eI).det| =
  fullRankRowSubdetGcd A * |(W.submatrix eIc id).det|`. -/
theorem lemma_orthogonal_lattices_nat {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : HasFullColRank Aᵀ)
    {W : Matrix (Fin n) (Fin (n - m)) ℤ} (hAW : A * W = 0)
    (I : Finset (Fin n)) (eI : Fin m ≃ I) (eIc : Fin (n - m) ≃ {j : Fin n // j ∉ I}) :
    fullRankColSubdetGcd W * (A.submatrix id (fun k ↦ (eI k).1)).det.natAbs =
      fullRankRowSubdetGcd A * (W.submatrix (fun k ↦ (eIc k).1) id).det.natAbs := by
  obtain ⟨H, U, hmn, _, hHpos, hdecomp⟩ := exists_fullRowRank_hermite hA
  let P : Matrix (Fin n) (Fin n) ℤ := U⁻¹.val
  have hPU : P * U.val = 1 := hdecomp.inv_mul
  have hUP : U.val * P = 1 := hdecomp.mul_inv
  have hUdet : U.val.det.natAbs = 1 := by
    rcases hdecomp.det_eq_one_or_neg_one with h | h <;> simp [h]
  let P₁ : Matrix (Fin m) (Fin n) ℤ := P.submatrix (Fin.castLE hmn) id
  let rightIdx : Fin (n - m) → Fin n := fun j ↦ ⟨m + j.1, by omega⟩
  let P₂ : Matrix (Fin (n - m)) (Fin n) ℤ := P.submatrix rightIdx id
  let U₁ : Matrix (Fin n) (Fin m) ℤ := U.val.submatrix id (Fin.castLE hmn)
  let U₂ : Matrix (Fin n) (Fin (n - m)) ℤ := U.val.submatrix id rightIdx
  let τ : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : m + (n - m) = n))
  have hA_eq : A = H * P₁ := by
    rw [hdecomp.eq_hermitePad_mul]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hsplit : (∑ s : Fin n, hermitePad H n i s * P s j) =
        ∑ s : Fin m ⊕ Fin (n - m), hermitePad H n i (τ s) * P (τ s) j :=
      (Equiv.sum_comp τ fun s ↦ hermitePad H n i s * P s j).symm
    rw [hsplit, Fintype.sum_sum_type]
    have hleft :
        (∑ s : Fin m, hermitePad H n i (τ (Sum.inl s)) * P (τ (Sum.inl s)) j) =
        ∑ s : Fin m, H i s * P₁ s j := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hinl : τ (Sum.inl s) = Fin.castLE hmn s := by ext; simp [τ]
      rw [hinl, hermitePad_apply_castLE H hmn]
      rfl
    have hright :
        (∑ s : Fin (n - m), hermitePad H n i (τ (Sum.inr s)) * P (τ (Sum.inr s)) j) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hle : m ≤ (τ (Sum.inr s) : ℕ) := by simp [τ]
      rw [hermitePad_apply_of_le H i hle, zero_mul]
    rw [hleft, hright, add_zero]
  have hP₁U₁ : P₁ * U₁ = 1 := by
    ext i j
    have h : (P * U.val) (Fin.castLE hmn i) (Fin.castLE hmn j) =
        (1 : Matrix (Fin n) (Fin n) ℤ) (Fin.castLE hmn i) (Fin.castLE hmn j) := by rw [hPU]
    simpa [P₁, U₁, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h
  have hP₂U₂ : P₂ * U₂ = 1 := by
    ext i j
    have h : (P * U.val) (rightIdx i) (rightIdx j) =
        (1 : Matrix (Fin n) (Fin n) ℤ) (rightIdx i) (rightIdx j) := by rw [hPU]
    simpa [P₂, U₂, rightIdx, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h
  have hgcdP₁ : fullRankRowSubdetGcd P₁ = 1 := (subdetGcd_eq_one_of_mul_eq_one hP₁U₁).1
  have hgcdU₂ : fullRankColSubdetGcd U₂ = 1 := (subdetGcd_eq_one_of_mul_eq_one hP₂U₂).2
  have hgcdA : fullRankRowSubdetGcd A = H.det.natAbs := by
    rw [hA_eq, fullRankRowSubdetGcd_left_mul, hgcdP₁, mul_one]
  have hP₁W : P₁ * W = 0 := by
    have hHP₁W : H * (P₁ * W) = 0 := by rw [← Matrix.mul_assoc, ← hA_eq, hAW]
    have hinj := mulVec_injective_of_det_ne_zero_int (ne_of_gt hHpos)
    ext i j
    have hcol : H *ᵥ (fun r ↦ (P₁ * W) r j) = H *ᵥ 0 := by
      ext r
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congr($hHP₁W r j)
    exact congrFun (hinj hcol) i
  let K : Matrix (Fin (n - m)) (Fin (n - m)) ℤ := P₂ * W
  have hW_eq : W = U₂ * K := by
    calc
      W = (U.val * P) * W := by rw [hUP, Matrix.one_mul]
      _ = U.val * (P * W) := Matrix.mul_assoc _ _ _
      _ = U₁ * (P₁ * W) + U₂ * (P₂ * W) := by
        ext i j
        rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
        have hsplit : (∑ s : Fin n, U.val i s * (P * W) s j) =
            ∑ s : Fin m ⊕ Fin (n - m), U.val i (τ s) * (P * W) (τ s) j :=
          (Equiv.sum_comp τ fun s ↦ U.val i s * (P * W) s j).symm
        rw [hsplit, Fintype.sum_sum_type]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hinl : τ (Sum.inl s) = Fin.castLE hmn s := by ext; simp [τ]
          rw [hinl]
          rfl
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hinr : τ (Sum.inr s) = rightIdx s := by ext; simp [τ, rightIdx]
          rw [hinr]
          rfl
      _ = U₂ * K := by rw [hP₁W, Matrix.mul_zero, zero_add]
  have hgcdW : fullRankColSubdetGcd W = K.det.natAbs := by
    rw [hW_eq, fullRankColSubdetGcd_right_mul, hgcdU₂, mul_one]
  have hA_sub : (A.submatrix id (fun k ↦ (eI k).1)).det.natAbs =
      H.det.natAbs * (P₁.submatrix id (fun k ↦ (eI k).1)).det.natAbs := by
    have hsub : A.submatrix id (fun k ↦ (eI k).1) = H * P₁.submatrix id (fun k ↦ (eI k).1) := by
      rw [hA_eq]; ext i j; simp [Matrix.mul_apply, Matrix.submatrix]
    rw [hsub, Matrix.det_mul, Int.natAbs_mul]
  have hW_sub : (W.submatrix (fun k ↦ (eIc k).1) id).det.natAbs =
      (U₂.submatrix (fun k ↦ (eIc k).1) id).det.natAbs * K.det.natAbs := by
    have hsub : W.submatrix (fun k ↦ (eIc k).1) id = U₂.submatrix (fun k ↦ (eIc k).1) id * K := by
      rw [hW_eq]; ext i j; simp [Matrix.mul_apply, Matrix.submatrix]
    rw [hsub, Matrix.det_mul, Int.natAbs_mul]
  have hcomp := natAbs_det_topLeft_eq_botRight_of_mul_eq_one hmn hPU hUdet I eI eIc
  dsimp only at hcomp
  rw [hgcdW, hgcdA, hA_sub, hW_sub, hcomp]
  ring

/-- **Lemma `\label{lemma_orthogonal_lattices}` (rational quotient form).**
Let `A : Matrix (Fin m) (Fin n) ℤ` have full row rank (`HasFullColRank Aᵀ`) and
`W : Matrix (Fin n) (Fin (n - m)) ℤ` have full column rank (`HasFullColRank W`) with `A * W = 0`.
Then for every `I : Finset (Fin n)` with `I.card = m` and bijections `eI : Fin m ≃ I` and
`eIc : Fin (n - m) ≃ {j : Fin n // j ∉ I}`,
`|(A.submatrix id eI).det| / gcd(A) = |(W.submatrix eIc id).det| / gcd(W)` in `ℚ`. -/
theorem lemma_orthogonal_lattices {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : HasFullColRank Aᵀ)
    {W : Matrix (Fin n) (Fin (n - m)) ℤ} (hW : HasFullColRank W) (hAW : A * W = 0)
    (I : Finset (Fin n)) (eI : Fin m ≃ I) (eIc : Fin (n - m) ≃ {j : Fin n // j ∉ I}) :
    ((A.submatrix id (fun k ↦ (eI k).1)).det.natAbs : ℚ) / (fullRankRowSubdetGcd A : ℚ) =
      ((W.submatrix (fun k ↦ (eIc k).1) id).det.natAbs : ℚ) / (fullRankColSubdetGcd W : ℚ) := by
  have hApos : (fullRankRowSubdetGcd A : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (fullRankRowSubdetGcd_pos hA))
  have hWpos : (fullRankColSubdetGcd W : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (fullRankColSubdetGcd_pos hW))
  rw [div_eq_div_iff hApos hWpos]
  have hnat := lemma_orthogonal_lattices_nat hA hAW I eI eIc
  have hrat : ((fullRankColSubdetGcd W * (A.submatrix id (fun k ↦ (eI k).1)).det.natAbs : ℕ) : ℚ) =
      ((fullRankRowSubdetGcd A * (W.submatrix (fun k ↦ (eIc k).1) id).det.natAbs : ℕ) : ℚ) :=
    congrArg Nat.cast hnat
  push_cast at hrat
  linarith

/-- Complementary bijections `Fin m ≃ I` and `Fin (n - m) ≃ {j : Fin n // j ∉ I}` for any
`m`-element subset `I : Finset (Fin n)`. -/
private noncomputable def finsetComplEquivs {m n : ℕ}
    (I : Finset (Fin n)) (hI : I.card = m) :
    (Fin m ≃ I) × (Fin (n - m) ≃ {j : Fin n // j ∉ I}) := by
  have hcardI : Fintype.card I = m := (Fintype.card_coe I).trans hI
  have hcardIc : Fintype.card {j : Fin n // j ∉ I} = n - m := by
    have heq : {j : Fin n // j ∉ I} ≃ (Iᶜ : Finset (Fin n)) :=
      { toFun := fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hI]
  exact ((Fintype.equivFinOfCardEq hcardI).symm, (Fintype.equivFinOfCardEq hcardIc).symm)

/-- **Orthogonal lattice basis construction via Hermite normal form.**
Given `A : Matrix (Fin m) (Fin n) ℤ` of full row rank (`HasFullColRank Aᵀ`), there exists an
integral matrix `W : Matrix (Fin n) (Fin (n - m)) ℤ` whose columns form a lattice basis of
`ker(A) ∩ ℤ^n`:
- `HasFullColRank W`, `A * W = 0`, and `fullRankColSubdetGcd W = 1`;
- `∀ v : Fin n → ℤ, A *ᵥ v = 0 ↔ ∃ y : Fin (n - m) → ℤ, W *ᵥ y = v`;
- `∀ v : Fin n → ℝ, A_ℝ *ᵥ v = 0 ↔ ∃ y : Fin (n - m) → ℝ, W_ℝ *ᵥ y = v`;
- `W_ℝ.mulVec` is injective;
- if `IsRowDeltaModular Δ A`, then `fullRankRowSubdetGcd A ∣ Δ`,
  `1 ≤ Δ / fullRankRowSubdetGcd A ≤ Δ`, and `IsDeltaModular (Δ / fullRankRowSubdetGcd A) W`. -/
theorem exists_orthogonal_lattice_basis {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} (hA : HasFullColRank Aᵀ) :
    ∃ W : Matrix (Fin n) (Fin (n - m)) ℤ,
      HasFullColRank W ∧
      A * W = 0 ∧
      fullRankColSubdetGcd W = 1 ∧
      (∀ v : Fin n → ℤ, A *ᵥ v = 0 ↔ ∃ y : Fin (n - m) → ℤ, W *ᵥ y = v) ∧
      (∀ v : Fin n → ℝ,
        (A.map (Int.cast : ℤ → ℝ)) *ᵥ v = 0 ↔
          ∃ y : Fin (n - m) → ℝ, (W.map (Int.cast : ℤ → ℝ)) *ᵥ y = v) ∧
      Function.Injective (W.map (Int.cast : ℤ → ℝ)).mulVec ∧
      (∀ Δ : ℕ, IsRowDeltaModular Δ A →
        fullRankRowSubdetGcd A ∣ Δ ∧
          1 ≤ Δ / fullRankRowSubdetGcd A ∧
          Δ / fullRankRowSubdetGcd A ≤ Δ ∧
          IsDeltaModular (Δ / fullRankRowSubdetGcd A) W) := by
  obtain ⟨H, U, hmn, _, hHpos, hdecomp⟩ := exists_fullRowRank_hermite hA
  let P : Matrix (Fin n) (Fin n) ℤ := U⁻¹.val
  have hPU : P * U.val = 1 := hdecomp.inv_mul
  have hUP : U.val * P = 1 := hdecomp.mul_inv
  let rightIdx : Fin (n - m) → Fin n := fun j ↦ ⟨m + j.1, by omega⟩
  let τ : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : m + (n - m) = n))
  let P₂ : Matrix (Fin (n - m)) (Fin n) ℤ := P.submatrix rightIdx id
  let W : Matrix (Fin n) (Fin (n - m)) ℤ := U.val.submatrix id rightIdx
  have hP₂W : P₂ * W = 1 := by
    ext i j
    have h : (P * U.val) (rightIdx i) (rightIdx j) =
        (1 : Matrix (Fin n) (Fin n) ℤ) (rightIdx i) (rightIdx j) := by rw [hPU]
    simpa [P₂, W, rightIdx, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h
  have hW_full : HasFullColRank W := by
    rw [hasFullColRank_iff_mulVec_injective]
    intro y₁ y₂ hy
    have h := congrArg (P₂ *ᵥ ·) hy
    simpa [Matrix.mulVec_mulVec, hP₂W] using h
  have hAW : A * W = 0 := by
    calc
      A * W = (A * U.val).submatrix id rightIdx := by
        ext i j; simp [W, Matrix.mul_apply, Matrix.submatrix]
      _ = (hermitePad H n).submatrix id rightIdx := by rw [hdecomp.mul_eq_hermitePad]
      _ = 0 := by
        ext i j
        change hermitePad H n i (rightIdx j) = 0
        exact hermitePad_apply_of_le H i (by simp [rightIdx])
  have hgcdW : fullRankColSubdetGcd W = 1 := (subdetGcd_eq_one_of_mul_eq_one hP₂W).2
  have hker_int : ∀ v : Fin n → ℤ, A *ᵥ v = 0 ↔ ∃ y : Fin (n - m) → ℤ, W *ᵥ y = v := by
    intro v
    constructor
    · intro hv
      let u : Fin n → ℤ := P *ᵥ v
      have hUv : U.val *ᵥ u = v := by
        simp [u, Matrix.mulVec_mulVec, hUP]
      have hpad0 : hermitePad H n *ᵥ u = 0 := by
        rw [← hdecomp.mul_eq_hermitePad, ← Matrix.mulVec_mulVec, hUv, hv]
      rw [hermitePad_mulVec H hmn u] at hpad0
      have hu_top : u ∘ Fin.castLE hmn = 0 :=
        mulVec_injective_of_det_ne_zero_int (ne_of_gt hHpos) (by simpa using hpad0)
      refine ⟨fun k ↦ u (rightIdx k), ?_⟩
      ext i
      rw [← hUv, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
      have hsplit : (∑ s : Fin n, U.val i s * u s) =
          ∑ s : Fin m ⊕ Fin (n - m), U.val i (τ s) * u (τ s) :=
        (Equiv.sum_comp τ fun s ↦ U.val i s * u s).symm
      rw [hsplit, Fintype.sum_sum_type]
      have hleft : (∑ s : Fin m, U.val i (τ (Sum.inl s)) * u (τ (Sum.inl s))) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hinl : τ (Sum.inl s) = Fin.castLE hmn s := by ext; simp [τ]
        have hus : u (Fin.castLE hmn s) = 0 := congrFun hu_top s
        rw [hinl, hus, mul_zero]
      have hright :
          (∑ s : Fin (n - m), U.val i (τ (Sum.inr s)) * u (τ (Sum.inr s))) =
          ∑ s : Fin (n - m), W i s * u (rightIdx s) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hinr : τ (Sum.inr s) = rightIdx s := by ext; simp [τ, rightIdx]
        rw [hinr]
        rfl
      rw [hleft, zero_add, hright]
    · rintro ⟨y, rfl⟩
      rw [Matrix.mulVec_mulVec, hAW, Matrix.zero_mulVec]
  let AR := A.map (Int.cast : ℤ → ℝ)
  let WR := W.map (Int.cast : ℤ → ℝ)
  let UR := U.val.map (Int.cast : ℤ → ℝ)
  let PR := P.map (Int.cast : ℤ → ℝ)
  let P₂R := P₂.map (Int.cast : ℤ → ℝ)
  have hUP_R : UR * PR = 1 := by
    ext i j
    have h := congr($hUP i j)
    simp only [Matrix.mul_apply, Matrix.one_apply, UR, PR, Matrix.map_apply] at h ⊢
    exact_mod_cast h
  have hP₂W_R : P₂R * WR = 1 := by
    ext i j
    have h := congr($hP₂W i j)
    simp only [Matrix.mul_apply, Matrix.one_apply, P₂R, WR, Matrix.map_apply] at h ⊢
    exact_mod_cast h
  have hAW_R : AR * WR = 0 := by
    ext i j
    have h := congr($hAW i j)
    simp only [Matrix.mul_apply, Matrix.zero_apply, AR, WR, Matrix.map_apply] at h ⊢
    exact_mod_cast h
  have hWR_inj : Function.Injective WR.mulVec := by
    intro y₁ y₂ hy
    have h := congrArg (P₂R *ᵥ ·) hy
    simpa [Matrix.mulVec_mulVec, hP₂W_R] using h
  have hker_real : ∀ v : Fin n → ℝ, AR *ᵥ v = 0 ↔ ∃ y : Fin (n - m) → ℝ, WR *ᵥ y = v := by
    intro v
    constructor
    · intro hv
      let u : Fin n → ℝ := PR *ᵥ v
      have hUv : UR *ᵥ u = v := by
        simp [u, Matrix.mulVec_mulVec, hUP_R]
      have hAU_R : AR * UR = hermitePad (H.map (Int.cast : ℤ → ℝ)) n := by
        rw [← hermitePad_map H n Int.cast_zero]
        ext i j
        have h := congr($(hdecomp.mul_eq_hermitePad) i j)
        simp only [Matrix.mul_apply, AR, UR, Matrix.map_apply] at h ⊢
        exact_mod_cast h
      have hpad0 : hermitePad (H.map (Int.cast : ℤ → ℝ)) n *ᵥ u = 0 := by
        rw [← hAU_R, ← Matrix.mulVec_mulVec, hUv, hv]
      rw [hermitePad_mulVec (H.map (Int.cast : ℤ → ℝ)) hmn u] at hpad0
      have hu_top : u ∘ Fin.castLE hmn = 0 :=
        mulVec_map_injective_of_det_ne_zero (F := ℝ) (ne_of_gt hHpos) (by simpa using hpad0)
      refine ⟨fun k ↦ u (rightIdx k), ?_⟩
      ext i
      rw [← hUv, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
      have hsplit : (∑ s : Fin n, UR i s * u s) =
          ∑ s : Fin m ⊕ Fin (n - m), UR i (τ s) * u (τ s) :=
        (Equiv.sum_comp τ fun s ↦ UR i s * u s).symm
      rw [hsplit, Fintype.sum_sum_type]
      have hleft : (∑ s : Fin m, UR i (τ (Sum.inl s)) * u (τ (Sum.inl s))) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hinl : τ (Sum.inl s) = Fin.castLE hmn s := by ext; simp [τ]
        have hus : u (Fin.castLE hmn s) = 0 := congrFun hu_top s
        rw [hinl, hus, mul_zero]
      have hright :
          (∑ s : Fin (n - m), UR i (τ (Sum.inr s)) * u (τ (Sum.inr s))) =
          ∑ s : Fin (n - m), WR i s * u (rightIdx s) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hinr : τ (Sum.inr s) = rightIdx s := by ext; simp [τ, rightIdx]
        rw [hinr]
        rfl
      rw [hleft, zero_add, hright]
    · rintro ⟨y, rfl⟩
      rw [Matrix.mulVec_mulVec, hAW_R, Matrix.zero_mulVec]
  refine ⟨W, hW_full, hAW, hgcdW, hker_int, hker_real, hWR_inj, ?_⟩
  intro Δ hA_mod
  rw [isRowDeltaModular_iff, isDeltaModular_iff] at hA_mod
  obtain ⟨_, hA_le, ⟨c₀, hc₀⟩⟩ := hA_mod
  have hdet_tr : ∀ c : Fin m → Fin n, (Aᵀ.submatrix c id).det = (A.submatrix id c).det :=
    fun c ↦ by rw [← Matrix.det_transpose]; rfl
  let g := fullRankRowSubdetGcd A
  have hg_pos : 0 < g := fullRankRowSubdetGcd_pos hA
  have hg_dvd : g ∣ Δ := by
    rw [← hc₀, hdet_tr]
    exact fullRankRowSubdetGcd_dvd A c₀
  have hΔ_pos : 1 ≤ Δ := (isDeltaModular_iff.mpr ⟨hA, hA_le, ⟨c₀, hc₀⟩⟩).one_le
  have hδ_pos : 1 ≤ Δ / g := by
    have hg_le : g ≤ Δ := Nat.le_of_dvd (by omega) hg_dvd
    exact Nat.div_pos hg_le hg_pos
  have hδ_le : Δ / g ≤ Δ := Nat.div_le_self Δ g
  refine ⟨hg_dvd, hδ_pos, hδ_le, isDeltaModular_iff.mpr ⟨hW_full, ?_, ?_⟩⟩
  · intro r
    by_cases hinj : Function.Injective r
    · let Ic : Finset (Fin n) := Finset.univ.image r
      have hIc_card : Ic.card = n - m := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      let I : Finset (Fin n) := Icᶜ
      have hI_card : I.card = m := by
        rw [Finset.card_compl, Fintype.card_fin, hIc_card]
        omega
      let eqs := finsetComplEquivs I hI_card
      let eI := eqs.1
      let rSub : Fin (n - m) → {j : Fin n // j ∉ I} := fun k ↦ ⟨r k, by simp [I, Ic]⟩
      have hrSub_bij : Function.Bijective rSub := by
        refine ⟨fun k₁ k₂ h ↦ hinj (congrArg Subtype.val h), fun y ↦ ?_⟩
        have hy : y.1 ∈ Ic := by simpa [I] using y.2
        obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hy
        exact ⟨k, Subtype.ext hk⟩
      let eIc : Fin (n - m) ≃ {j : Fin n // j ∉ I} := Equiv.ofBijective rSub hrSub_bij
      have hident := lemma_orthogonal_lattices_nat hA hAW I eI eIc
      rw [hgcdW, one_mul] at hident
      have hleA : (A.submatrix id (fun k ↦ (eI k).1)).det.natAbs ≤ Δ := by
        rw [← hdet_tr]
        exact hA_le _
      have hmul_le : g * (W.submatrix r id).det.natAbs ≤ g * (Δ / g) := by
        calc
          g * (W.submatrix r id).det.natAbs = (A.submatrix id (fun k ↦ (eI k).1)).det.natAbs :=
            hident.symm
          _ ≤ Δ := hleA
          _ = g * (Δ / g) := (Nat.mul_div_cancel' hg_dvd).symm
      exact Nat.le_of_mul_le_mul_left hmul_le hg_pos
    · rw [Function.not_injective_iff] at hinj
      obtain ⟨k₁, k₂, hreq, hkne⟩ := hinj
      have hdet0 : (W.submatrix r id).det = 0 :=
        Matrix.det_zero_of_row_eq hkne (by ext j; simp [hreq])
      simp [hdet0]
  · have hc₀_inj : Function.Injective c₀ := by
      by_contra hnot
      rw [Function.not_injective_iff] at hnot
      obtain ⟨k₁, k₂, hceq, hkne⟩ := hnot
      have hdet0 : (Aᵀ.submatrix c₀ id).det = 0 :=
        Matrix.det_zero_of_row_eq hkne (by ext j; simp [hceq])
      rw [hdet0] at hc₀
      simp at hc₀
      omega
    let I : Finset (Fin n) := Finset.univ.image c₀
    have hI_card : I.card = m := by
      rw [Finset.card_image_of_injective _ hc₀_inj, Finset.card_univ, Fintype.card_fin]
    let c₀Sub : Fin m → I := fun k ↦ ⟨c₀ k, Finset.mem_image_of_mem c₀ (Finset.mem_univ k)⟩
    have hc₀Sub_bij : Function.Bijective c₀Sub := by
      refine ⟨fun k₁ k₂ h ↦ hc₀_inj (congrArg Subtype.val h), fun y ↦ ?_⟩
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp y.2
      exact ⟨k, Subtype.ext hk⟩
    let eI : Fin m ≃ I := Equiv.ofBijective c₀Sub hc₀Sub_bij
    let eIc := (finsetComplEquivs I hI_card).2
    refine ⟨fun k ↦ (eIc k).1, ?_⟩
    have hident := lemma_orthogonal_lattices_nat hA hAW I eI eIc
    rw [hgcdW, one_mul] at hident
    have hA_eq_Δ : (A.submatrix id (fun k ↦ (eI k).1)).det.natAbs = Δ := by
      change (A.submatrix id c₀).det.natAbs = Δ
      rw [← hdet_tr, hc₀]
    have hmul_eq : g * (W.submatrix (fun k ↦ (eIc k).1) id).det.natAbs = g * (Δ / g) := by
      calc
        g * (W.submatrix (fun k ↦ (eIc k).1) id).det.natAbs = Δ := by
          rw [← hident, hA_eq_Δ]
        _ = g * (Δ / g) := (Nat.mul_div_cancel' hg_dvd).symm
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul_eq

/-! ### Part 2: Lower Bound on Sparsity -/

/-- Arithmetic identity `d + d * (d - 1) = d ^ 2` for every `d : ℕ`. -/
private lemma add_mul_pred_eq_sq (d : ℕ) : d + d * (d - 1) = d ^ 2 := by
  cases d with
  | zero => rfl
  | succ k => simp [Nat.pow_two]; ring

/-- Every natural number satisfies `d ≤ d ^ 2`. -/
private lemma self_le_sq (d : ℕ) : d ≤ d ^ 2 := by
  rw [Nat.pow_two]
  exact Nat.le_mul_self d

/-- Source vertex `u < d` of the `k`-th arc of the complete directed graph on `d` vertices. -/
private lemma completeDigraph_src_lt {d k : ℕ} (hk : k < d * (d - 1)) :
    k / (d - 1) < d := by
  have hpos : 0 < d - 1 := by
    by_contra h0
    have h0' : d - 1 = 0 := by omega
    simp [h0'] at hk
  exact (Nat.div_lt_iff_lt_mul hpos).mpr (by simpa [mul_comm] using hk)

/-- Destination vertex `v < d` of the `k`-th arc of the complete directed graph on `d` vertices. -/
private lemma completeDigraph_dst_lt {d k : ℕ} (hk : k < d * (d - 1)) :
    (if k % (d - 1) < k / (d - 1) then k % (d - 1) else k % (d - 1) + 1) < d := by
  have hpos : 0 < d - 1 := by
    by_contra h0
    have h0' : d - 1 = 0 := by omega
    simp [h0'] at hk
  have hr : k % (d - 1) < d - 1 := Nat.mod_lt k hpos
  split_ifs <;> omega

/-- Every ordered pair of distinct vertices `(u, v)` in `Fin d` occurs in the arc enumeration. -/
private lemma exists_completeDigraph_arc {d : ℕ} {u v : Fin d} (huv : u ≠ v) :
    ∃ k < d * (d - 1),
      k / (d - 1) = u.1 ∧
        (if k % (d - 1) < k / (d - 1) then k % (d - 1) else k % (d - 1) + 1) = v.1 := by
  have hne : u.1 ≠ v.1 := fun h ↦ huv (Fin.ext h)
  have hd2 : 2 ≤ d := by omega
  have hpos : 0 < d - 1 := by omega
  let r : ℕ := if v.1 < u.1 then v.1 else v.1 - 1
  have hr_lt : r < d - 1 := by
    dsimp only [r]
    split_ifs <;> omega
  have hk_lt : u.1 * (d - 1) + r < d * (d - 1) := by
    calc
      u.1 * (d - 1) + r < u.1 * (d - 1) + (d - 1) := Nat.add_lt_add_left hr_lt _
      _ = (u.1 + 1) * (d - 1) := by ring
      _ ≤ d * (d - 1) := Nat.mul_le_mul_right _ u.2
  have hdiv : (u.1 * (d - 1) + r) / (d - 1) = u.1 := by
    rw [Nat.mul_comm u.1 (d - 1), Nat.mul_add_div hpos, Nat.div_eq_of_lt hr_lt, add_zero]
  have hmod : (u.1 * (d - 1) + r) % (d - 1) = r := by
    rw [Nat.mul_comm u.1 (d - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  refine ⟨u.1 * (d - 1) + r, hk_lt, hdiv, ?_⟩
  rw [hdiv, hmod]
  dsimp only [r]
  split_ifs <;> omega

/-- Entrywise explicit matrix `A ∈ ℤ^{((Δ - 1)^2 + 1) × ((Δ - 1)^2 + Δ)}` from the proof of
Proposition `\label{prop_lower_bound_sparsity}` (lines 530–540):
- rows `0 .. d - 1`: `[I_d | I_d | 0 | 0]`;
- rows `d .. d^2 - 1`: `[T | 0 | I_{d*(d-1)} | 0]`, where `T` is the node-arc incidence matrix of
  the complete directed graph on `d = Δ - 1` vertices (`+1` at `src`, `-1` at `dst`);
- row `d^2`: `[-1_dᵀ | 0 | 0 | Δ]`. -/
def sparsityLowerMatrix (Δ : ℕ) :
    Matrix (Fin ((Δ - 1) ^ 2 + 1)) (Fin ((Δ - 1) ^ 2 + Δ)) ℤ :=
  let d := Δ - 1
  Matrix.of fun i j ↦
    if i.1 < d then
      (if j.1 = i.1 then (1 : ℤ) else 0) + (if j.1 = d + i.1 then 1 else 0)
    else if i.1 < d ^ 2 then
      let k := i.1 - d
      let u := k / (d - 1)
      let r := k % (d - 1)
      let v := if r < u then r else r + 1
      (if j.1 = u then (1 : ℤ) else 0) - (if j.1 = v then 1 else 0) +
        (if j.1 = d + i.1 then 1 else 0)
    else
      if j.1 < d then (-1 : ℤ)
      else if j.1 = d ^ 2 + d then (Δ : ℤ)
      else 0

/-- Definitional unfolding of `sparsityLowerMatrix`. -/
lemma sparsityLowerMatrix_def (Δ : ℕ) :
    sparsityLowerMatrix Δ =
      let d := Δ - 1
      Matrix.of fun i j ↦
        if i.1 < d then
          (if j.1 = i.1 then (1 : ℤ) else 0) + (if j.1 = d + i.1 then 1 else 0)
        else if i.1 < d ^ 2 then
          let k := i.1 - d
          let u := k / (d - 1)
          let r := k % (d - 1)
          let v := if r < u then r else r + 1
          (if j.1 = u then (1 : ℤ) else 0) - (if j.1 = v then 1 else 0) +
            (if j.1 = d + i.1 then 1 else 0)
        else
          if j.1 < d then (-1 : ℤ)
          else if j.1 = d ^ 2 + d then (Δ : ℤ)
          else 0 := by
  rfl

/-- Right-hand side vector `b ∈ ℤ^{(Δ - 1)^2 + 1}` from the proof of Proposition
`\label{prop_lower_bound_sparsity}`: `2` on the first `Δ - 1` rows and `1` on all remaining
rows. -/
def sparsityLowerRhs (Δ : ℕ) : Fin ((Δ - 1) ^ 2 + 1) → ℤ :=
  fun i ↦ if i.1 < Δ - 1 then 2 else 1

/-- Definitional unfolding of `sparsityLowerRhs`. -/
lemma sparsityLowerRhs_def (Δ : ℕ) :
    sparsityLowerRhs Δ = fun i ↦ if i.1 < Δ - 1 then 2 else 1 := by
  rfl

/-- Entrywise evaluation of `sparsityLowerRhs`. -/
@[simp]
lemma sparsityLowerRhs_apply (Δ : ℕ) (i : Fin ((Δ - 1) ^ 2 + 1)) :
    sparsityLowerRhs Δ i = if i.1 < Δ - 1 then 2 else 1 := by
  rfl

/-- Entry formula for the top `Δ - 1` rows of `sparsityLowerMatrix Δ`. -/
private lemma sparsityLowerMatrix_apply_top {Δ : ℕ}
    {i : Fin ((Δ - 1) ^ 2 + 1)} (hi : i.1 < Δ - 1) (j : Fin ((Δ - 1) ^ 2 + Δ)) :
    sparsityLowerMatrix Δ i j =
      (if j.1 = i.1 then (1 : ℤ) else 0) + (if j.1 = (Δ - 1) + i.1 then 1 else 0) := by
  simp [sparsityLowerMatrix, hi]

/-- Entry formula for the middle arc-incidence rows of `sparsityLowerMatrix Δ`. -/
private lemma sparsityLowerMatrix_apply_mid {Δ : ℕ}
    {i : Fin ((Δ - 1) ^ 2 + 1)} (hi1 : ¬ i.1 < Δ - 1) (hi2 : i.1 < (Δ - 1) ^ 2)
    (j : Fin ((Δ - 1) ^ 2 + Δ)) :
    let k := i.1 - (Δ - 1)
    let u := k / ((Δ - 1) - 1)
    let r := k % ((Δ - 1) - 1)
    let v := if r < u then r else r + 1
    sparsityLowerMatrix Δ i j =
      (if j.1 = u then (1 : ℤ) else 0) - (if j.1 = v then 1 else 0) +
        (if j.1 = (Δ - 1) + i.1 then 1 else 0) := by
  simp [sparsityLowerMatrix, hi1, hi2]

/-- Entry formula for the last row `i.1 = (Δ - 1) ^ 2` of `sparsityLowerMatrix Δ`. -/
private lemma sparsityLowerMatrix_apply_last {Δ : ℕ}
    {i : Fin ((Δ - 1) ^ 2 + 1)} (hi : i.1 = (Δ - 1) ^ 2) (j : Fin ((Δ - 1) ^ 2 + Δ)) :
    sparsityLowerMatrix Δ i j =
      if j.1 < Δ - 1 then (-1 : ℤ)
      else if j.1 = (Δ - 1) ^ 2 + (Δ - 1) then (Δ : ℤ)
      else 0 := by
  have hle : Δ - 1 ≤ (Δ - 1) ^ 2 := self_le_sq (Δ - 1)
  have h1 : ¬ i.1 < Δ - 1 := by omega
  have h2 : ¬ i.1 < (Δ - 1) ^ 2 := by omega
  simp [sparsityLowerMatrix, h1, h2]

/-- The first `(Δ - 1) ^ 2` rows of `sparsityLowerMatrix Δ` form a totally unimodular matrix. -/
private lemma sparsityLowerMatrix_top_isTotallyUnimodular {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ((sparsityLowerMatrix Δ).submatrix
      (fun i : Fin ((Δ - 1) ^ 2) ↦ (⟨i.1, by omega⟩ : Fin ((Δ - 1) ^ 2 + 1)))
      id).IsTotallyUnimodular := by
  let Atop := (sparsityLowerMatrix Δ).submatrix
    (fun i : Fin ((Δ - 1) ^ 2) ↦ (⟨i.1, by omega⟩ : Fin ((Δ - 1) ^ 2 + 1))) id
  let L : Matrix (Fin ((Δ - 1) ^ 2)) (Fin (Δ - 1)) ℤ :=
    Matrix.of fun i j ↦
      if i.1 < Δ - 1 then
        if j.1 = i.1 then (1 : ℤ) else 0
      else
        let k := i.1 - (Δ - 1)
        let u := k / ((Δ - 1) - 1)
        let r := k % ((Δ - 1) - 1)
        let v := if r < u then r else r + 1
        (if j.1 = u then (1 : ℤ) else 0) - (if j.1 = v then 1 else 0)
  have hL_tu : L.IsTotallyUnimodular := by
    apply Matrix.isTotallyUnimodular_of_differenceOrUnitRows
    intro i
    by_cases hi1 : i.1 < Δ - 1
    · have hrow : L i = Pi.single (⟨i.1, hi1⟩ : Fin (Δ - 1)) (1 : ℤ) := by
        ext j
        simp only [L, Matrix.of_apply, hi1, ↓reduceIte, Pi.single_apply, Fin.ext_iff]
      rw [hrow]
      exact Matrix.isDifferenceOrUnitRow_single_one (⟨i.1, hi1⟩ : Fin (Δ - 1))
    · have hsq := add_mul_pred_eq_sq (Δ - 1)
      have hk : i.1 - (Δ - 1) < (Δ - 1) * ((Δ - 1) - 1) := by omega
      let u : Fin (Δ - 1) := ⟨(i.1 - (Δ - 1)) / ((Δ - 1) - 1), completeDigraph_src_lt hk⟩
      let v : Fin (Δ - 1) :=
        ⟨if (i.1 - (Δ - 1)) % ((Δ - 1) - 1) < (i.1 - (Δ - 1)) / ((Δ - 1) - 1)
          then (i.1 - (Δ - 1)) % ((Δ - 1) - 1)
          else (i.1 - (Δ - 1)) % ((Δ - 1) - 1) + 1,
          completeDigraph_dst_lt hk⟩
      have hrow : L i = Pi.single u (1 : ℤ) - Pi.single v (1 : ℤ) := by
        ext j
        simp only [L, Matrix.of_apply, hi1, ↓reduceIte, Pi.sub_apply, Pi.single_apply,
          Fin.ext_iff, u, v]
      rw [hrow]
      exact Matrix.isDifferenceOrUnitRow_single_sub_single u v
  let LI : Matrix (Fin ((Δ - 1) ^ 2)) (Fin (Δ - 1) ⊕ Fin ((Δ - 1) ^ 2)) ℤ := Matrix.fromCols L 1
  have hLI_tu : LI.IsTotallyUnimodular :=
    (Matrix.fromCols_one_isTotallyUnimodular_iff L).mpr hL_tu
  let LI0 : Matrix (Fin ((Δ - 1) ^ 2)) ((Fin (Δ - 1) ⊕ Fin ((Δ - 1) ^ 2)) ⊕ Fin 1) ℤ :=
    Matrix.fromCols LI (Matrix.replicateCol (Fin 1) 0)
  have hLI0_tu : LI0.IsTotallyUnimodular :=
    (Matrix.fromCols_replicateCol0_isTotallyUnimodular_iff LI).mpr hLI_tu
  have hdim : (Δ - 1) + (Δ - 1) ^ 2 + 1 = (Δ - 1) ^ 2 + Δ := by omega
  let eCol : (Fin (Δ - 1) ⊕ Fin ((Δ - 1) ^ 2)) ⊕ Fin 1 ≃ Fin ((Δ - 1) ^ 2 + Δ) :=
    (finSumFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr hdim))
  have hAtop_eq : Atop = LI0.submatrix id eCol.symm := by
    ext i j
    let i' : Fin ((Δ - 1) ^ 2 + 1) := ⟨i.1, by omega⟩
    have hi'_val : i'.1 = i.1 := rfl
    have heq : Atop i (eCol (eCol.symm j)) = LI0 i (eCol.symm j) := by
      generalize eCol.symm j = s
      have hsq := add_mul_pred_eq_sq (Δ - 1)
      change sparsityLowerMatrix Δ i' (eCol s) = LI0 i s
      rcases s with (j1 | j2) | j3
      · have hval : (eCol (Sum.inl (Sum.inl j1)) : ℕ) = j1.1 := by simp [eCol]
        by_cases hi1 : i'.1 < Δ - 1
        · have hne : j1.1 ≠ (Δ - 1) + i.1 := by omega
          rw [sparsityLowerMatrix_apply_top hi1]
          simp [LI0, LI, L, i', hval, hi1, hne]
        · have hne : j1.1 ≠ (Δ - 1) + i.1 := by omega
          rw [sparsityLowerMatrix_apply_mid hi1 i.2]
          simp [LI0, LI, L, i', hval, hi1, hne]
      · have hval : (eCol (Sum.inl (Sum.inr j2)) : ℕ) = (Δ - 1) + j2.1 := by simp [eCol]
        by_cases hi1 : i'.1 < Δ - 1
        · have hne : (Δ - 1) + j2.1 ≠ i.1 := by omega
          rw [sparsityLowerMatrix_apply_top hi1]
          simp [LI0, LI, i', hval, hne, Matrix.one_apply, Fin.ext_iff, eq_comm]
        · have hk : i.1 - (Δ - 1) < (Δ - 1) * ((Δ - 1) - 1) := by omega
          have hu := completeDigraph_src_lt hk
          have hv := completeDigraph_dst_lt hk
          have hne1 : (Δ - 1) + j2.1 ≠ (i.1 - (Δ - 1)) / ((Δ - 1) - 1) := by omega
          have hne2 : (Δ - 1) + j2.1 ≠
              (if (i.1 - (Δ - 1)) % ((Δ - 1) - 1) < (i.1 - (Δ - 1)) / ((Δ - 1) - 1)
                then (i.1 - (Δ - 1)) % ((Δ - 1) - 1)
                else (i.1 - (Δ - 1)) % ((Δ - 1) - 1) + 1) := by omega
          rw [sparsityLowerMatrix_apply_mid hi1 i.2]
          simp [LI0, LI, i', hval, hne1, hne2, Matrix.one_apply, Fin.ext_iff, eq_comm]
      · have hval : (eCol (Sum.inr j3) : ℕ) = (Δ - 1) + (Δ - 1) ^ 2 := by
          simp [eCol]
        have hne_sq : (Δ - 1) ^ 2 ≠ i.1 := Nat.ne_of_gt i.2
        by_cases hi1 : i'.1 < Δ - 1
        · have hne1 : (Δ - 1) + (Δ - 1) ^ 2 ≠ i.1 := by omega
          rw [sparsityLowerMatrix_apply_top hi1]
          simp [LI0, i', hval, hne1, hne_sq]
        · have hk : i.1 - (Δ - 1) < (Δ - 1) * ((Δ - 1) - 1) := by omega
          have hu := completeDigraph_src_lt hk
          have hv := completeDigraph_dst_lt hk
          have hne1 : (Δ - 1) + (Δ - 1) ^ 2 ≠ (i.1 - (Δ - 1)) / ((Δ - 1) - 1) := by omega
          have hne2 : (Δ - 1) + (Δ - 1) ^ 2 ≠
              (if (i.1 - (Δ - 1)) % ((Δ - 1) - 1) < (i.1 - (Δ - 1)) / ((Δ - 1) - 1)
                then (i.1 - (Δ - 1)) % ((Δ - 1) - 1)
                else (i.1 - (Δ - 1)) % ((Δ - 1) - 1) + 1) := by omega
          rw [sparsityLowerMatrix_apply_mid hi1 i.2]
          simp [LI0, i', hval, hne1, hne2, hne_sq]
    simpa [Equiv.apply_symm_apply] using heq
  change Atop.IsTotallyUnimodular
  rw [hAtop_eq]
  exact hLI0_tu.submatrix id eCol.symm

/-- Every `k × k` minor of a totally unimodular integer matrix has `natAbs ≤ 1`. -/
private lemma natAbs_det_submatrix_le_one_of_tu {m n k : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    (hM : M.IsTotallyUnimodular) (r : Fin k → Fin m) (c : Fin k → Fin n) :
    (M.submatrix r c).det.natAbs ≤ 1 := by
  obtain ⟨s, hs⟩ := (Matrix.isTotallyUnimodular_iff M).mp hM k r c
  rw [← hs]
  cases s <;> decide

/-- `sparsityLowerMatrix Δ` is totally `Δ`-modular for every `Δ ≥ 1`. -/
theorem sparsityLowerMatrix_isTotallyDeltaModular {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    IsTotallyDeltaModular Δ (sparsityLowerMatrix Δ) := by
  let m := (Δ - 1) ^ 2 + 1
  let n := (Δ - 1) ^ 2 + Δ
  let A := sparsityLowerMatrix Δ
  let lastRow : Fin m := ⟨(Δ - 1) ^ 2, by omega⟩
  let lastCol : Fin n := ⟨(Δ - 1) ^ 2 + (Δ - 1), by omega⟩
  have hsq := add_mul_pred_eq_sq (Δ - 1)
  have hle_sq := self_le_sq (Δ - 1)
  have htop_tu := sparsityLowerMatrix_top_isTotallyUnimodular hΔ
  have hminor : ∀ (k : ℕ) (r : Fin k → Fin m) (c : Fin k → Fin n),
      (A.submatrix r c).det.natAbs ≤ Δ := by
    intro k r c
    by_cases hrinj : Function.Injective r
    · by_cases hcinj : Function.Injective c
      · by_cases hlastR : ∃ i₀ : Fin k, r i₀ = lastRow
        · obtain ⟨i₀, hi₀⟩ := hlastR
          cases k with
          | zero => exact False.elim (Fin.elim0 i₀)
          | succ k' =>
            have hr_ne : ∀ i : Fin k', (r (i₀.succAbove i)).1 < (Δ - 1) ^ 2 := fun i ↦ by
              have hne : r (i₀.succAbove i) ≠ lastRow := by
                rw [← hi₀]
                exact fun h ↦ Fin.succAbove_ne i₀ i (hrinj h)
              have hval : (r (i₀.succAbove i)).1 ≠ (Δ - 1) ^ 2 := fun h ↦ hne (Fin.ext h)
              have hlt := (r (i₀.succAbove i)).2
              omega
            have hminor_top : ∀ j₀ : Fin (k' + 1),
                ((A.submatrix r c).submatrix i₀.succAbove j₀.succAbove).det.natAbs ≤ 1 := by
              intro j₀
              let r' : Fin k' → Fin ((Δ - 1) ^ 2) := fun i ↦ ⟨(r (i₀.succAbove i)).1, hr_ne i⟩
              have hsub : (A.submatrix r c).submatrix i₀.succAbove j₀.succAbove =
                  (A.submatrix (fun i : Fin ((Δ - 1) ^ 2) ↦ (⟨i.1, by omega⟩ : Fin m))
                    id).submatrix r' (c ∘ j₀.succAbove) := by
                ext a b; rfl
              rw [hsub]
              exact natAbs_det_submatrix_le_one_of_tu htop_tu r' (c ∘ j₀.succAbove)
            have hadj_le : ∀ j₀ : Fin (k' + 1),
                ((A.submatrix r c).adjugate j₀ i₀).natAbs ≤ 1 := by
              intro j₀
              rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Int.natAbs_mul,
                Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
              exact hminor_top j₀
            by_cases hlastC : ∃ j₀ : Fin (k' + 1), c j₀ = lastCol
            · obtain ⟨j₀, hj₀⟩ := hlastC
              rw [Matrix.det_eq_sum_mul_adjugate_col (A.submatrix r c) j₀]
              have hsum : (∑ i : Fin (k' + 1),
                  (A.submatrix r c) i j₀ * (A.submatrix r c).adjugate j₀ i) =
                  (Δ : ℤ) * (A.submatrix r c).adjugate j₀ i₀ := by
                rw [Finset.sum_eq_single i₀]
                · have hentry : (A.submatrix r c) i₀ j₀ = (Δ : ℤ) := by
                    simp only [Matrix.submatrix_apply, hi₀, hj₀, A]
                    rw [sparsityLowerMatrix_apply_last (i := lastRow) rfl lastCol]
                    have hnotlt : ¬ (Δ - 1) ^ 2 + (Δ - 1) < Δ - 1 := by omega
                    simp [lastCol, hnotlt]
                  rw [hentry]
                · intro i _ hi_ne
                  have hlt : (r i).1 < (Δ - 1) ^ 2 := by
                    have hne : r i ≠ lastRow := by
                      rw [← hi₀]
                      exact fun h ↦ hi_ne (hrinj h)
                    have hval : (r i).1 ≠ (Δ - 1) ^ 2 := fun h ↦ hne (Fin.ext h)
                    have hlt' := (r i).2
                    omega
                  have hentry : (A.submatrix r c) i j₀ = 0 := by
                    simp only [Matrix.submatrix_apply, hj₀, A]
                    by_cases hi1 : (r i).1 < Δ - 1
                    · rw [sparsityLowerMatrix_apply_top hi1]
                      have hne1 : (Δ - 1) ^ 2 + (Δ - 1) ≠ (r i).1 := by omega
                      have hne2 : (Δ - 1) ^ 2 + (Δ - 1) ≠ (Δ - 1) + (r i).1 := by omega
                      simp [lastCol, hne1, hne2]
                    · rw [sparsityLowerMatrix_apply_mid hi1 hlt]
                      have hk : (r i).1 - (Δ - 1) < (Δ - 1) * ((Δ - 1) - 1) := by omega
                      have hu := completeDigraph_src_lt hk
                      have hv := completeDigraph_dst_lt hk
                      have hne1 : (Δ - 1) ^ 2 + (Δ - 1) ≠
                          ((r i).1 - (Δ - 1)) / ((Δ - 1) - 1) := by omega
                      have hne2 : (Δ - 1) ^ 2 + (Δ - 1) ≠
                          (if ((r i).1 - (Δ - 1)) % ((Δ - 1) - 1) <
                              ((r i).1 - (Δ - 1)) / ((Δ - 1) - 1)
                            then ((r i).1 - (Δ - 1)) % ((Δ - 1) - 1)
                            else ((r i).1 - (Δ - 1)) % ((Δ - 1) - 1) + 1) := by omega
                      have hne3 : (Δ - 1) ^ 2 + (Δ - 1) ≠ (Δ - 1) + (r i).1 := by omega
                      simp [lastCol, hne1, hne2, hne3]
                  rw [hentry, zero_mul]
                · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))
              rw [hsum, Int.natAbs_mul, Int.natAbs_natCast]
              calc
                Δ * ((A.submatrix r c).adjugate j₀ i₀).natAbs ≤ Δ * 1 :=
                  Nat.mul_le_mul_left Δ (hadj_le j₀)
                _ = Δ := mul_one Δ
            · push Not at hlastC
              rw [Matrix.det_eq_sum_mul_adjugate_row (A.submatrix r c) i₀]
              let S : Finset (Fin (k' + 1)) := Finset.univ.filter fun j ↦ (c j).1 < Δ - 1
              have hS_card : S.card ≤ Δ - 1 := by
                have hinjS : Set.InjOn (fun j : Fin (k' + 1) ↦ (c j).1) (S : Set (Fin (k' + 1))) :=
                  fun a _ b _ h ↦ hcinj (Fin.ext h)
                have himg : S.image (fun j : Fin (k' + 1) ↦ (c j).1) ⊆ Finset.range (Δ - 1) := by
                  intro x hx
                  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
                  exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
                calc
                  S.card = (S.image (fun j : Fin (k' + 1) ↦ (c j).1)).card :=
                    (Finset.card_image_of_injOn hinjS).symm
                  _ ≤ (Finset.range (Δ - 1)).card := Finset.card_le_card himg
                  _ = Δ - 1 := Finset.card_range (Δ - 1)
              have hzero : ∀ j ∈ (Finset.univ : Finset (Fin (k' + 1))), j ∉ S →
                  (A.submatrix r c) i₀ j * (A.submatrix r c).adjugate j i₀ = 0 := by
                intro j _ hjS
                have hge : ¬ (c j).1 < Δ - 1 := by simpa [S] using hjS
                have hne : (c j).1 ≠ (Δ - 1) ^ 2 + (Δ - 1) := fun h ↦ hlastC j (Fin.ext h)
                have hentry : (A.submatrix r c) i₀ j = 0 := by
                  simp only [Matrix.submatrix_apply, hi₀, A]
                  rw [sparsityLowerMatrix_apply_last (i := lastRow) rfl (c j)]
                  simp [hge, hne]
                rw [hentry, zero_mul]
              rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
              have htri : (∑ j ∈ S,
                  (A.submatrix r c) i₀ j * (A.submatrix r c).adjugate j i₀).natAbs ≤
                  ∑ j ∈ S, ((A.submatrix r c) i₀ j * (A.submatrix r c).adjugate j i₀).natAbs := by
                have habs : |∑ j ∈ S,
                    (A.submatrix r c) i₀ j * (A.submatrix r c).adjugate j i₀| ≤
                    ∑ j ∈ S, |(A.submatrix r c) i₀ j * (A.submatrix r c).adjugate j i₀| :=
                  Finset.abs_sum_le_sum_abs _ S
                have hcast : (((∑ j ∈ S,
                    (A.submatrix r c) i₀ j * (A.submatrix r c).adjugate j i₀).natAbs : ℕ) : ℤ) ≤
                    ((∑ j ∈ S,
                      ((A.submatrix r c) i₀ j * (A.submatrix r c).adjugate j i₀).natAbs : ℕ) :
                      ℤ) := by
                  simpa [Int.natCast_natAbs, Nat.cast_sum] using habs
                exact Int.ofNat_le.mp hcast
              have hterm : ∀ j ∈ S,
                  ((A.submatrix r c) i₀ j * (A.submatrix r c).adjugate j i₀).natAbs ≤ 1 := by
                intro j hjS
                have hlt : (c j).1 < Δ - 1 := (Finset.mem_filter.mp hjS).2
                have hentry : (A.submatrix r c) i₀ j = -1 := by
                  simp only [Matrix.submatrix_apply, hi₀, A]
                  rw [sparsityLowerMatrix_apply_last (i := lastRow) rfl (c j)]
                  simp [hlt]
                rw [hentry, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_one, one_mul]
                exact hadj_le j
              calc
                (∑ j ∈ S, (A.submatrix r c) i₀ j * (A.submatrix r c).adjugate j i₀).natAbs
                    ≤ ∑ j ∈ S,
                        ((A.submatrix r c) i₀ j * (A.submatrix r c).adjugate j i₀).natAbs := htri
                _ ≤ ∑ _j ∈ S, (1 : ℕ) := Finset.sum_le_sum hterm
                _ = S.card := by simp
                _ ≤ Δ - 1 := hS_card
                _ ≤ Δ := by omega
        · push Not at hlastR
          have hr_lt : ∀ i : Fin k, (r i).1 < (Δ - 1) ^ 2 := fun i ↦ by
            have hne : (r i).1 ≠ (Δ - 1) ^ 2 := fun h ↦ hlastR i (Fin.ext h)
            have hlt := (r i).2
            omega
          let r' : Fin k → Fin ((Δ - 1) ^ 2) := fun i ↦ ⟨(r i).1, hr_lt i⟩
          have hsub : A.submatrix r c =
              (A.submatrix (fun i : Fin ((Δ - 1) ^ 2) ↦ (⟨i.1, by omega⟩ : Fin m)) id).submatrix
                r' c := by
            ext a b; rfl
          rw [hsub]
          exact le_trans (natAbs_det_submatrix_le_one_of_tu htop_tu r' c) hΔ
      · rw [Function.not_injective_iff] at hcinj
        obtain ⟨j₁, j₂, hceq, hjne⟩ := hcinj
        have hdet0 : (A.submatrix r c).det = 0 :=
          Matrix.det_zero_of_column_eq hjne (fun i ↦ by simp [hceq])
        simp [hdet0]
    · rw [Function.not_injective_iff] at hrinj
      obtain ⟨i₁, i₂, hreq, hine⟩ := hrinj
      have hdet0 : (A.submatrix r c).det = 0 :=
        Matrix.det_zero_of_row_eq hine (by ext j; simp [hreq])
      simp [hdet0]
  let cLast : Fin m → Fin n := fun j ↦ ⟨(Δ - 1) + j.1, by omega⟩
  have hdiag : A.submatrix id cLast =
      Matrix.diagonal (fun i : Fin m ↦ if i.1 < (Δ - 1) ^ 2 then (1 : ℤ) else (Δ : ℤ)) := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply, A]
    by_cases hi1 : i.1 < Δ - 1
    · have hi2 : i.1 < (Δ - 1) ^ 2 := by omega
      have hne1 : (Δ - 1) + j.1 ≠ i.1 := by omega
      rw [sparsityLowerMatrix_apply_top hi1]
      simp [cLast, hi2, hne1, Fin.ext_iff, eq_comm]
    · by_cases hi2 : i.1 < (Δ - 1) ^ 2
      · have hk : i.1 - (Δ - 1) < (Δ - 1) * ((Δ - 1) - 1) := by omega
        have hu := completeDigraph_src_lt hk
        have hv := completeDigraph_dst_lt hk
        have hne1 : (Δ - 1) + j.1 ≠ (i.1 - (Δ - 1)) / ((Δ - 1) - 1) := by omega
        have hne2 : (Δ - 1) + j.1 ≠
            (if (i.1 - (Δ - 1)) % ((Δ - 1) - 1) < (i.1 - (Δ - 1)) / ((Δ - 1) - 1)
              then (i.1 - (Δ - 1)) % ((Δ - 1) - 1)
              else (i.1 - (Δ - 1)) % ((Δ - 1) - 1) + 1) := by omega
        rw [sparsityLowerMatrix_apply_mid hi1 hi2]
        simp [cLast, hi2, hne1, hne2, Fin.ext_iff, eq_comm]
      · have hi_eq : i.1 = (Δ - 1) ^ 2 := by omega
        have hnotlt : ¬ (Δ - 1) + j.1 < Δ - 1 := by omega
        have heq : ((Δ - 1) + j.1 = (Δ - 1) ^ 2 + (Δ - 1)) ↔ i = j := by
          rw [Fin.ext_iff]; omega
        rw [sparsityLowerMatrix_apply_last hi_eq]
        simp [cLast, hi2, hnotlt, heq]
  have hdet_last : (A.submatrix id cLast).det = (Δ : ℤ) := by
    rw [hdiag, Matrix.det_diagonal, Finset.prod_eq_single lastRow]
    · simp [lastRow]
    · intro i _ hine
      have hlt : i.1 < (Δ - 1) ^ 2 := by
        have hne : i.1 ≠ (Δ - 1) ^ 2 := fun h ↦ hine (Fin.ext h)
        have := i.2
        omega
      simp [hlt]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ lastRow))
  have hfull : HasFullColRank Aᵀ := by
    rw [hasFullColRank_iff_mulVec_injective]
    intro u v huv
    have hsub : (A.submatrix id cLast)ᵀ *ᵥ u = (A.submatrix id cLast)ᵀ *ᵥ v := by
      ext j
      have h := congrFun huv (cLast j)
      simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.transpose_apply] using h
    have hdet_tr : (A.submatrix id cLast)ᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose, hdet_last]
      exact Int.natCast_ne_zero.mpr (by omega)
    exact mulVec_injective_of_det_ne_zero_int hdet_tr hsub
  rw [isTotallyDeltaModular_iff, isRowDeltaModular_iff, isDeltaModular_iff]
  refine ⟨⟨hfull, fun r ↦ ?_, ⟨cLast, ?_⟩⟩, hminor⟩
  · have hdet : (Aᵀ.submatrix r id).det = (A.submatrix id r).det := by
      rw [← Matrix.det_transpose]; rfl
    rw [hdet]
    exact hminor m id r
  · have hdet : (Aᵀ.submatrix cLast id).det = (A.submatrix id cLast).det := by
      rw [← Matrix.det_transpose]; rfl
    rw [hdet, hdet_last, Int.natAbs_natCast]

/-- Evaluation of `(sparsityLowerMatrix Δ *ᵥ z)` on the top `Δ - 1` rows. -/
private lemma sparsityLowerMatrix_mulVec_top {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (z : Fin ((Δ - 1) ^ 2 + Δ) → ℤ) {i : Fin (Δ - 1)} :
    (sparsityLowerMatrix Δ *ᵥ z) ⟨i.1, by have := self_le_sq (Δ - 1); omega⟩ =
      z ⟨i.1, by have := self_le_sq (Δ - 1); omega⟩ +
        z ⟨(Δ - 1) + i.1, by have := self_le_sq (Δ - 1); omega⟩ := by
  have hle := self_le_sq (Δ - 1)
  let j₁ : Fin ((Δ - 1) ^ 2 + Δ) := ⟨i.1, by omega⟩
  let j₂ : Fin ((Δ - 1) ^ 2 + Δ) := ⟨(Δ - 1) + i.1, by omega⟩
  rw [Matrix.mulVec, dotProduct]
  have hrow : ∀ j : Fin ((Δ - 1) ^ 2 + Δ),
      sparsityLowerMatrix Δ ⟨i.1, by omega⟩ j * z j =
        (if j = j₁ then z j else 0) + (if j = j₂ then z j else 0) := by
    intro j
    rw [sparsityLowerMatrix_apply_top (i := ⟨i.1, by omega⟩) i.2 j]
    simp only [Fin.ext_iff, j₁, j₂]
    split_ifs <;> ring
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [j₁, j₂]

/-- Evaluation of `(sparsityLowerMatrix Δ *ᵥ z)` on the middle arc-incidence rows. -/
private lemma sparsityLowerMatrix_mulVec_mid {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (z : Fin ((Δ - 1) ^ 2 + Δ) → ℤ) {k : ℕ} (hk : k < (Δ - 1) * ((Δ - 1) - 1)) :
    (sparsityLowerMatrix Δ *ᵥ z) ⟨(Δ - 1) + k, by
      have := add_mul_pred_eq_sq (Δ - 1); omega⟩ =
      z ⟨k / ((Δ - 1) - 1), by
          have := completeDigraph_src_lt hk
          have := self_le_sq (Δ - 1); omega⟩ -
        z ⟨if k % ((Δ - 1) - 1) < k / ((Δ - 1) - 1)
            then k % ((Δ - 1) - 1) else k % ((Δ - 1) - 1) + 1, by
          have := completeDigraph_dst_lt hk
          have := self_le_sq (Δ - 1); omega⟩ +
        z ⟨(Δ - 1) + ((Δ - 1) + k), by
          have := add_mul_pred_eq_sq (Δ - 1); omega⟩ := by
  have hsq := add_mul_pred_eq_sq (Δ - 1)
  have hle := self_le_sq (Δ - 1)
  have hu := completeDigraph_src_lt hk
  have hv := completeDigraph_dst_lt hk
  let j₁ : Fin ((Δ - 1) ^ 2 + Δ) := ⟨k / ((Δ - 1) - 1), by omega⟩
  let j₂ : Fin ((Δ - 1) ^ 2 + Δ) :=
    ⟨if k % ((Δ - 1) - 1) < k / ((Δ - 1) - 1)
      then k % ((Δ - 1) - 1) else k % ((Δ - 1) - 1) + 1, by omega⟩
  let j₃ : Fin ((Δ - 1) ^ 2 + Δ) := ⟨(Δ - 1) + ((Δ - 1) + k), by omega⟩
  rw [Matrix.mulVec, dotProduct]
  have hrow : ∀ j : Fin ((Δ - 1) ^ 2 + Δ),
      sparsityLowerMatrix Δ ⟨(Δ - 1) + k, by omega⟩ j * z j =
        (if j = j₁ then z j else 0) - (if j = j₂ then z j else 0) +
          (if j = j₃ then z j else 0) := by
    intro j
    have h1 : ¬ (Δ - 1) + k < Δ - 1 := by omega
    have h2 : (Δ - 1) + k < (Δ - 1) ^ 2 := by omega
    rw [sparsityLowerMatrix_apply_mid (i := ⟨(Δ - 1) + k, by omega⟩) h1 h2 j]
    have hsub : (Δ - 1) + k - (Δ - 1) = k := by omega
    simp only [hsub, Fin.ext_iff, j₁, j₂, j₃]
    split_ifs <;> ring
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp [j₁, j₂, j₃]

/-- Evaluation of `(sparsityLowerMatrix Δ *ᵥ z)` on the last row `(Δ - 1) ^ 2`. -/
private lemma sparsityLowerMatrix_mulVec_last {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (z : Fin ((Δ - 1) ^ 2 + Δ) → ℤ) :
    (sparsityLowerMatrix Δ *ᵥ z) ⟨(Δ - 1) ^ 2, by omega⟩ =
      (Δ : ℤ) * z ⟨(Δ - 1) ^ 2 + (Δ - 1), by omega⟩ -
        ∑ i : Fin (Δ - 1), z ⟨i.1, by have := self_le_sq (Δ - 1); omega⟩ := by
  have hle := self_le_sq (Δ - 1)
  let lastCol : Fin ((Δ - 1) ^ 2 + Δ) := ⟨(Δ - 1) ^ 2 + (Δ - 1), by omega⟩
  rw [Matrix.mulVec, dotProduct]
  have hrow : ∀ j : Fin ((Δ - 1) ^ 2 + Δ),
      sparsityLowerMatrix Δ ⟨(Δ - 1) ^ 2, by omega⟩ j * z j =
        (if j = lastCol then (Δ : ℤ) * z j else 0) -
          (if j.1 < Δ - 1 then z j else 0) := by
    intro j
    rw [sparsityLowerMatrix_apply_last (i := ⟨(Δ - 1) ^ 2, by omega⟩) rfl j]
    simp only [Fin.ext_iff, lastCol]
    split_ifs <;> omega
  simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  congr 1
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij
    (fun (i : Fin (Δ - 1)) _ ↦ (⟨i.1, by omega⟩ : Fin ((Δ - 1) ^ 2 + Δ)))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- The all-ones vector satisfies `sparsityLowerMatrix Δ *ᵥ (fun _ ↦ 1) = sparsityLowerRhs Δ`. -/
private lemma sparsityLowerMatrix_mulVec_ones {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    sparsityLowerMatrix Δ *ᵥ (fun _ ↦ (1 : ℤ)) = sparsityLowerRhs Δ := by
  have hsq := add_mul_pred_eq_sq (Δ - 1)
  have hle := self_le_sq (Δ - 1)
  ext i
  by_cases hi1 : i.1 < Δ - 1
  · have hi_eq : i = ⟨i.1, by omega⟩ := Fin.ext rfl
    rw [hi_eq, sparsityLowerMatrix_mulVec_top hΔ (fun _ ↦ 1) (i := ⟨i.1, hi1⟩)]
    simp [sparsityLowerRhs_apply, hi1]
  · by_cases hi2 : i.1 < (Δ - 1) ^ 2
    · have hk : i.1 - (Δ - 1) < (Δ - 1) * ((Δ - 1) - 1) := by omega
      have hi_eq : i = ⟨(Δ - 1) + (i.1 - (Δ - 1)), by omega⟩ := by
        apply Fin.ext
        change i.1 = (Δ - 1) + (i.1 - (Δ - 1))
        omega
      rw [hi_eq, sparsityLowerMatrix_mulVec_mid hΔ (fun _ ↦ 1) hk]
      have hnotlt : ¬ (Δ - 1) + (i.1 - (Δ - 1)) < Δ - 1 := by omega
      simp [sparsityLowerRhs_apply, hnotlt]
    · have hi_eq : i = ⟨(Δ - 1) ^ 2, by omega⟩ := by
        apply Fin.ext
        have := i.2
        change i.1 = (Δ - 1) ^ 2
        omega
      rw [hi_eq, sparsityLowerMatrix_mulVec_last hΔ (fun _ ↦ 1)]
      have hnotlt : ¬ (Δ - 1) ^ 2 < Δ - 1 := by omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_one,
        sparsityLowerRhs_apply, hnotlt, ↓reduceIte, nsmul_eq_mul]
      omega

/-- Uniqueness of the nonnegative integer solution: for every `Δ ≥ 1`, `fun _ ↦ 1` is the unique
`z ≥ 0` satisfying `sparsityLowerMatrix Δ *ᵥ z = sparsityLowerRhs Δ`. -/
theorem sparsityLowerMatrix_unique_nonneg_int_sol {Δ : ℕ} (hΔ : 1 ≤ Δ)
    {z : Fin ((Δ - 1) ^ 2 + Δ) → ℤ}
    (hAz : sparsityLowerMatrix Δ *ᵥ z = sparsityLowerRhs Δ) (hz : 0 ≤ z) :
    z = fun _ ↦ 1 := by
  have hsq := add_mul_pred_eq_sq (Δ - 1)
  have hle := self_le_sq (Δ - 1)
  let lastCol : Fin ((Δ - 1) ^ 2 + Δ) := ⟨(Δ - 1) ^ 2 + (Δ - 1), by omega⟩
  have hlast_eq : (Δ : ℤ) * z lastCol - 1 =
      ∑ i : Fin (Δ - 1), z ⟨i.1, by omega⟩ := by
    have h1 := congrFun hAz ⟨(Δ - 1) ^ 2, by omega⟩
    rw [sparsityLowerMatrix_mulVec_last hΔ z, sparsityLowerRhs_apply] at h1
    have hnotlt : ¬ (Δ - 1) ^ 2 < Δ - 1 := by omega
    simp only [hnotlt, ↓reduceIte] at h1
    linarith
  have htop_eq : ∀ i : Fin (Δ - 1),
      z ⟨i.1, by omega⟩ + z ⟨(Δ - 1) + i.1, by omega⟩ = 2 := by
    intro i
    have h1 := congrFun hAz ⟨i.1, by omega⟩
    rw [sparsityLowerMatrix_mulVec_top hΔ z (i := i), sparsityLowerRhs_apply] at h1
    simpa [i.2] using h1
  have hz_top_le_two : ∀ i : Fin (Δ - 1), z ⟨i.1, by omega⟩ ≤ 2 := by
    intro i
    have h2 := htop_eq i
    have hnonneg : 0 ≤ z ⟨(Δ - 1) + i.1, by omega⟩ := hz _
    linarith
  have hz_last_eq_one : z lastCol = 1 := by
    have hsum_nonneg : 0 ≤ ∑ i : Fin (Δ - 1), z ⟨i.1, by omega⟩ :=
      Finset.sum_nonneg fun i _ ↦ hz _
    have hsum_le : (∑ i : Fin (Δ - 1), z ⟨i.1, by omega⟩) ≤ 2 * ((Δ - 1 : ℕ) : ℤ) := by
      calc
        (∑ i : Fin (Δ - 1), z ⟨i.1, by omega⟩) ≤ ∑ _i : Fin (Δ - 1), (2 : ℤ) :=
          Finset.sum_le_sum fun i _ ↦ hz_top_le_two i
        _ = 2 * ((Δ - 1 : ℕ) : ℤ) := by simp [mul_comm]
    have hge1 : 1 ≤ z lastCol := by
      have hpos : 0 < (Δ : ℤ) * z lastCol := by linarith
      have hΔpos : (0 : ℤ) < Δ := by omega
      nlinarith
    have hle1 : z lastCol ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ z lastCol := by omega
      have hmul : 2 * (Δ : ℤ) ≤ (Δ : ℤ) * z lastCol := by nlinarith
      have : (2 : ℤ) * Δ - 1 ≤ 2 * ((Δ - 1 : ℕ) : ℤ) := by linarith
      omega
    omega
  have hsum_eq_d : (∑ i : Fin (Δ - 1), z ⟨i.1, by omega⟩) = ((Δ - 1 : ℕ) : ℤ) := by
    rw [← hlast_eq, hz_last_eq_one, mul_one]
    omega
  have hz_top_ge_one : ∀ i : Fin (Δ - 1), 1 ≤ z ⟨i.1, by omega⟩ := by
    intro i
    by_contra hlt
    have hnn : 0 ≤ z ⟨i.1, by omega⟩ := hz ⟨i.1, by omega⟩
    have hi0 : z ⟨i.1, by omega⟩ = 0 := by omega
    have hex : ∃ j : Fin (Δ - 1), 2 ≤ z ⟨j.1, by omega⟩ := by
      by_contra hall
      push Not at hall
      have hle1 : ∀ j : Fin (Δ - 1), z ⟨j.1, by omega⟩ ≤ 1 := fun j ↦ by
        have := hall j
        omega
      have hsum_lt : (∑ j : Fin (Δ - 1), z ⟨j.1, by omega⟩) < ((Δ - 1 : ℕ) : ℤ) := by
        have hlt_i : z ⟨i.1, by omega⟩ < (1 : ℤ) := by omega
        calc
          (∑ j : Fin (Δ - 1), z ⟨j.1, by omega⟩) < ∑ _j : Fin (Δ - 1), (1 : ℤ) :=
            Finset.sum_lt_sum (fun j _ ↦ hle1 j) ⟨i, Finset.mem_univ i, hlt_i⟩
          _ = ((Δ - 1 : ℕ) : ℤ) := by simp
      omega
    obtain ⟨j, hj2⟩ := hex
    have hji : j ≠ i := by
      intro heq
      subst heq
      omega
    obtain ⟨k, hk, hsrc, hdst⟩ := exists_completeDigraph_arc hji
    have hmid := congrFun hAz ⟨(Δ - 1) + k, by omega⟩
    rw [sparsityLowerMatrix_mulVec_mid hΔ z hk, sparsityLowerRhs_apply] at hmid
    have hnotlt : ¬ (Δ - 1) + k < Δ - 1 := by omega
    simp only [hnotlt, ↓reduceIte] at hmid
    have hsrc_eq : (⟨k / ((Δ - 1) - 1), by
        have := completeDigraph_src_lt hk; omega⟩ : Fin ((Δ - 1) ^ 2 + Δ)) =
        ⟨j.1, by omega⟩ := Fin.ext hsrc
    have hdst_eq : (⟨if k % ((Δ - 1) - 1) < k / ((Δ - 1) - 1)
          then k % ((Δ - 1) - 1) else k % ((Δ - 1) - 1) + 1, by
        have := completeDigraph_dst_lt hk; omega⟩ : Fin ((Δ - 1) ^ 2 + Δ)) =
        ⟨i.1, by omega⟩ := Fin.ext hdst
    rw [hsrc_eq, hdst_eq] at hmid
    have hnn_k : 0 ≤ z ⟨(Δ - 1) + ((Δ - 1) + k), by omega⟩ := hz _
    linarith
  have hz_top_eq_one : ∀ i : Fin (Δ - 1), z ⟨i.1, by omega⟩ = 1 := by
    intro i
    by_contra hne
    have hgt : (1 : ℤ) < z ⟨i.1, by omega⟩ := by
      have hge := hz_top_ge_one i
      omega
    have hsum_gt : ((Δ - 1 : ℕ) : ℤ) < ∑ j : Fin (Δ - 1), z ⟨j.1, by omega⟩ := by
      calc
        ((Δ - 1 : ℕ) : ℤ) = ∑ _j : Fin (Δ - 1), (1 : ℤ) := by simp
        _ < ∑ j : Fin (Δ - 1), z ⟨j.1, by omega⟩ :=
          Finset.sum_lt_sum (fun j _ ↦ hz_top_ge_one j) ⟨i, Finset.mem_univ i, hgt⟩
    omega
  ext j
  by_cases hj1 : j.1 < Δ - 1
  · exact hz_top_eq_one ⟨j.1, hj1⟩
  · by_cases hj2 : j.1 < 2 * (Δ - 1)
    · let i : Fin (Δ - 1) := ⟨j.1 - (Δ - 1), by omega⟩
      have hj_eq : j = ⟨(Δ - 1) + i.1, by omega⟩ := by ext; simp [i]; omega
      rw [hj_eq]
      have h2 := htop_eq i
      have h1 := hz_top_eq_one i
      linarith
    · by_cases hj3 : j.1 < (Δ - 1) ^ 2 + (Δ - 1)
      · have hk : j.1 - 2 * (Δ - 1) < (Δ - 1) * ((Δ - 1) - 1) := by omega
        let k := j.1 - 2 * (Δ - 1)
        have hj_eq : j = ⟨(Δ - 1) + ((Δ - 1) + k), by omega⟩ := by ext; simp [k]; omega
        rw [hj_eq]
        have hmid := congrFun hAz ⟨(Δ - 1) + k, by omega⟩
        rw [sparsityLowerMatrix_mulVec_mid hΔ z hk, sparsityLowerRhs_apply] at hmid
        have hnotlt : ¬ (Δ - 1) + k < Δ - 1 := by omega
        simp only [hnotlt, ↓reduceIte] at hmid
        have hsrc1 := hz_top_eq_one ⟨k / ((Δ - 1) - 1), completeDigraph_src_lt hk⟩
        have hdst1 := hz_top_eq_one
          ⟨if k % ((Δ - 1) - 1) < k / ((Δ - 1) - 1)
            then k % ((Δ - 1) - 1) else k % ((Δ - 1) - 1) + 1,
            completeDigraph_dst_lt hk⟩
        linarith
      · have hj_eq : j = lastCol := by
          ext
          have hlt := j.2
          change j.1 = (Δ - 1) ^ 2 + (Δ - 1)
          omega
        rw [hj_eq]
        exact hz_last_eq_one

/-- **Proposition `\label{prop_lower_bound_sparsity}`.**
For every `Δ ≥ 1`, letting `m = (Δ - 1)^2 + 1` and `n = (Δ - 1)^2 + Δ`, there exist a totally
`Δ`-modular integer matrix `A : Matrix (Fin m) (Fin n) ℤ` and right-hand side `b : Fin m → ℤ` such
that:
1. for every objective `c : Fin n → ℝ`, the standard-form ILP `\eqref{ilp_standard_form}` admits an
   optimal integer solution (namely `fun _ ↦ 1`);
2. every optimal integer solution `zStar` for any `c : Fin n → ℝ` satisfies
   `(vecSupport zStar).card = m + Δ - 1`. -/
theorem prop_lower_bound_sparsity {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    let m := (Δ - 1) ^ 2 + 1
    let n := (Δ - 1) ^ 2 + Δ
    ∃ (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
      IsTotallyDeltaModular Δ A ∧
      (∀ c : Fin n → ℝ, ∃ z : Fin n → ℤ, IsOptimalStandardILP A b c z) ∧
      ∀ (c : Fin n → ℝ) (zStar : Fin n → ℤ),
        IsOptimalStandardILP A b c zStar → (vecSupport zStar).card = m + Δ - 1 := by
  refine ⟨sparsityLowerMatrix Δ, sparsityLowerRhs Δ,
    sparsityLowerMatrix_isTotallyDeltaModular hΔ, ?_, ?_⟩
  · intro c
    refine ⟨fun _ ↦ 1, isOptimalStandardILP_iff.mpr ⟨sparsityLowerMatrix_mulVec_ones hΔ,
      fun _ ↦ zero_le_one, fun x hxA hx0 ↦ ?_⟩⟩
    have hx1 := sparsityLowerMatrix_unique_nonneg_int_sol hΔ hxA hx0
    rw [hx1]
  · intro c zStar hzOpt
    rw [isOptimalStandardILP_iff] at hzOpt
    have hz1 := sparsityLowerMatrix_unique_nonneg_int_sol hΔ hzOpt.1 hzOpt.2.1
    have hsupp : vecSupport zStar = Finset.univ := by
      ext j
      simp [hz1]
    rw [hsupp, Finset.card_univ, Fintype.card_fin]
    omega

end Papers.arxiv_2508_02249
