module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Trifonov, Ivan Oseledets,
   Ekaterina Muravleva, "Spectral Analysis of the Weighted Frobenius Objective",
   arXiv:2509.16783v1, https://arxiv.org/abs/2509.16783. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16783.ObjectivesAndSpectrum

/-!
# Weighted Frobenius Functional Inequality and Mode-Concentration Analysis

This module formalizes the weighted functional inequality and equality characterizations from
Section 2 of Vladislav Trifonov, Ivan Oseledets, and Ekaterina Muravleva,
*Spectral Analysis of the Weighted Frobenius Objective* (`arXiv:2509.16783v1`), together with the
complementary upper bound, strict low-frequency penalty comparison, universal attainment of the
minimum, non-diagonal `2 × 2` SPD witnesses, and explicit counterexamples and refutation showing
the necessity of eigenspace simplicity in the strict index-equality condition.

## Main declarations

All declarations live in `namespace Papers.arxiv_2509_16783`:

- `weightedFrobeniusObjective_ge_div_maxEigenvalue_sq`,
  `weightedFrobeniusObjective_eq_div_maxEigenvalue_sq_iff`,
  `weightedFrobeniusObjective_eq_div_maxEigenvalue_sq_iff_sum_max`:
  index-free lower bound `c / λ_max(A) ^ 2 ≤ ‖(P - A) * A⁻¹‖_F ^ 2` and sharp equality
  characterizations requiring zero modal error energy on modes with `lam j < λ_max(A)` (or full
  concentration on the `λ_max(A)` eigenspace).
- `weightedFrobeniusObjective_ge_div_last_sq`,
  `weightedFrobeniusObjective_eq_div_last_sq_iff`,
  `weighted_functional_inequality`,
  `weightedFrobeniusObjective_eq_div_last_sq_iff_of_lt_last`,
  `weighted_functional_inequality_of_lt_last`:
  monotone `Fin (n + 1)` forms matching the paper's weighted functional inequality, sharp
  equality iff all modes with `lam j < lam (Fin.last n)` vanish, and the strict `< Fin.last n`
  characterization under simplicity `∀ j < Fin.last n, lam j < lam (Fin.last n)`.
- `weightedFrobeniusObjective_le_div_zero_sq`,
  `weightedFrobeniusObjective_eq_div_zero_sq_iff`:
  complementary upper bound `‖(P - A) * A⁻¹‖_F ^ 2 ≤ c / lam 0 ^ 2` and equality characterization.
- `weightedFrobeniusObjective_lt_of_concentrated_mode`,
  `exists_approximation_attaining_weightedFrobenius_min`:
  strict monotonicity of concentrated-mode weighted error in the eigenvalue and universal attainment
  of the lower bound `c / lam (Fin.last n) ^ 2` for every SPD matrix and `c > 0`.
- `exists_nontrivial_weightedInequality_witness`,
  `exists_nontrivial_simple_top_eigenvalue_witness`,
  `exists_counterexample_weightedInequality_eq_iff`,
  `exists_counterexample_weightedInequality_nonscalar_eq_iff`,
  `not_weightedInequality_strict_index_eq_iff`:
  non-diagonal `2 × 2` SPD witnesses, concrete `Fin 2` and non-scalar `Fin 3` counterexamples with
  repeated top eigenvalue, and an explicit refutation of the un-repaired universal strict
  index-equality equivalence.

## Source correspondence

- `IEEE-conference-template-062824.tex`:
  - Section 2, Theorem 2.2 ("Weighted functional inequality", companion to Lemma 2.1,
    `IEEE-conference-template-062824.tex:132-147`):
    `weightedFrobeniusObjective_ge_div_maxEigenvalue_sq`,
    `weightedFrobeniusObjective_eq_div_maxEigenvalue_sq_iff`,
    `weightedFrobeniusObjective_eq_div_maxEigenvalue_sq_iff_sum_max`,
    `weightedFrobeniusObjective_ge_div_last_sq`,
    `weightedFrobeniusObjective_eq_div_last_sq_iff`,
    `weighted_functional_inequality`,
    `weightedFrobeniusObjective_eq_div_last_sq_iff_of_lt_last`,
    `weighted_functional_inequality_of_lt_last`.
-/

public section

namespace Papers.arxiv_2509_16783

open Matrix

/-! ### 1. Index-Free Weighted Functional Inequality -/

section IndexFree

private lemma nonempty_of_sum_modalErrorEnergy_pos {ι : Type*} [Fintype ι]
    {Q E : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c) (hsum : ∑ j : ι, modalErrorEnergy Q E j = c) :
    Nonempty ι := by
  by_contra h_empty
  rw [not_nonempty_iff] at h_empty
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  linarith

private lemma weightedFrobeniusObjective_sub_div_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Q P : Matrix ι ι ℝ} {lam : ι → ℝ} {c : ℝ}
    (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    (hEig : A = Q * Matrix.diagonal lam * Qᵀ)
    (hsum : ∑ j : ι, modalErrorEnergy Q (P - A) j = c) (μ : ℝ) :
    weightedFrobeniusObjective P A - c / μ ^ 2 =
      ∑ j : ι, modalErrorEnergy Q (P - A) j * (1 / lam j ^ 2 - 1 / μ ^ 2) := by
  rw [weightedFrobeniusObjective_eq_sum_modalErrorEnergy_div_sq hA hQ hEig P, ← hsum,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma div_sq_sub_weightedFrobeniusObjective_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Q P : Matrix ι ι ℝ} {lam : ι → ℝ} {c : ℝ}
    (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    (hEig : A = Q * Matrix.diagonal lam * Qᵀ)
    (hsum : ∑ j : ι, modalErrorEnergy Q (P - A) j = c) (ν : ℝ) :
    c / ν ^ 2 - weightedFrobeniusObjective P A =
      ∑ j : ι, modalErrorEnergy Q (P - A) j * (1 / ν ^ 2 - 1 / lam j ^ 2) := by
  rw [weightedFrobeniusObjective_eq_sum_modalErrorEnergy_div_sq hA hQ hEig P, ← hsum,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma inv_sq_sub_inv_sq_nonneg {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    0 ≤ 1 / x ^ 2 - 1 / y ^ 2 := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx.le hxy 2
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos hx) hsq)

private lemma inv_sq_eq_inv_sq_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 / x ^ 2 = 1 / y ^ 2 ↔ x = y := by
  rw [div_eq_div_iff (sq_pos_of_pos hx).ne' (sq_pos_of_pos hy).ne', one_mul, one_mul, eq_comm]
  exact sq_eq_sq₀ hx.le hy.le

private lemma weightedFrobeniusObjective_ge_div_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Q P : Matrix ι ι ℝ} {lam : ι → ℝ} {c : ℝ}
    (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    (hEig : A = Q * Matrix.diagonal lam * Qᵀ)
    (hsum : ∑ j : ι, modalErrorEnergy Q (P - A) j = c)
    {μ : ℝ} (hμ : 0 < μ) (hle : ∀ j : ι, lam j ≤ μ) :
    c / μ ^ 2 ≤ weightedFrobeniusObjective P A := by
  rw [div_le_iff₀ (sq_pos_of_pos hμ), weightedFrobeniusObjective_eq_sum_modalErrorEnergy_div_sq
    hA hQ hEig P, ← hsum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hlj : 0 < lam j := pos_of_orthogonal_diagonal_eq_posDef hA hQ hEig j
  have hsq : lam j ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ hlj.le (hle j) 2
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hlj)]
  exact mul_le_mul_of_nonneg_left hsq (modalErrorEnergy_nonneg Q (P - A) j)

private lemma weightedFrobeniusObjective_eq_div_upper_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Q P : Matrix ι ι ℝ} {lam : ι → ℝ} {c : ℝ}
    (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    (hEig : A = Q * Matrix.diagonal lam * Qᵀ)
    (hsum : ∑ j : ι, modalErrorEnergy Q (P - A) j = c)
    {μ : ℝ} (hμ : 0 < μ) (hle : ∀ j : ι, lam j ≤ μ) :
    weightedFrobeniusObjective P A = c / μ ^ 2 ↔
      ∀ j : ι, lam j < μ → modalErrorEnergy Q (P - A) j = 0 := by
  have hnonneg : ∀ j ∈ (Finset.univ : Finset ι),
      0 ≤ modalErrorEnergy Q (P - A) j * (1 / lam j ^ 2 - 1 / μ ^ 2) := fun j _ ↦
    mul_nonneg (modalErrorEnergy_nonneg Q (P - A) j)
      (inv_sq_sub_inv_sq_nonneg (pos_of_orthogonal_diagonal_eq_posDef hA hQ hEig j) (hle j))
  rw [← sub_eq_zero, weightedFrobeniusObjective_sub_div_sq_eq hA hQ hEig hsum μ,
    Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  refine ⟨fun h j hlt ↦ ?_, fun h j _ ↦ ?_⟩
  · have hj := mul_eq_zero.mp (h j (Finset.mem_univ j))
    rcases hj with h0 | hdiff
    · exact h0
    · exfalso
      have heq := (inv_sq_eq_inv_sq_iff
        (pos_of_orthogonal_diagonal_eq_posDef hA hQ hEig j) hμ).mp (sub_eq_zero.mp hdiff)
      exact hlt.ne heq
  · by_cases hlt : lam j < μ
    · rw [h j hlt, zero_mul]
    · have heq : lam j = μ := le_antisymm (hle j) (not_lt.mp hlt)
      rw [heq, sub_self, mul_zero]

/-- Index-free weighted functional inequality: for any SPD matrix `A` with orthogonal
eigendecomposition `A = Q * Matrix.diagonal lam * Qᵀ` and total unweighted error energy
`∑ j, modalErrorEnergy Q (P - A) j = c > 0`, the weighted Frobenius objective satisfies
`c / hA.isHermitian.isSymm.maxEigenvalue ^ 2 ≤ weightedFrobeniusObjective P A`. -/
theorem weightedFrobeniusObjective_ge_div_maxEigenvalue_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Q P : Matrix ι ι ℝ} {lam : ι → ℝ} {c : ℝ}
    (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    (hEig : A = Q * Matrix.diagonal lam * Qᵀ)
    (hc : 0 < c) (hsum : ∑ j : ι, modalErrorEnergy Q (P - A) j = c) :
    c / hA.isHermitian.isSymm.maxEigenvalue ^ 2 ≤ weightedFrobeniusObjective P A := by
  have : Nonempty ι := nonempty_of_sum_modalErrorEnergy_pos hc hsum
  exact weightedFrobeniusObjective_ge_div_upper hA hQ hEig hsum hA.maxEigenvalue_pos
    (lam_le_maxEigenvalue_of_orthogonal_diagonal hA hQ hEig)

/-- Sharp equality characterization for the index-free weighted functional inequality: equality
`weightedFrobeniusObjective P A = c / hA.isHermitian.isSymm.maxEigenvalue ^ 2` holds if and only if
every eigenmode with `lam j < hA.isHermitian.isSymm.maxEigenvalue` has zero modal error energy. -/
theorem weightedFrobeniusObjective_eq_div_maxEigenvalue_sq_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A Q P : Matrix ι ι ℝ} {lam : ι → ℝ} {c : ℝ}
    (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    (hEig : A = Q * Matrix.diagonal lam * Qᵀ)
    (hc : 0 < c) (hsum : ∑ j : ι, modalErrorEnergy Q (P - A) j = c) :
    weightedFrobeniusObjective P A = c / hA.isHermitian.isSymm.maxEigenvalue ^ 2 ↔
      ∀ j : ι, lam j < hA.isHermitian.isSymm.maxEigenvalue → modalErrorEnergy Q (P - A) j = 0 := by
  have : Nonempty ι := nonempty_of_sum_modalErrorEnergy_pos hc hsum
  exact weightedFrobeniusObjective_eq_div_upper_iff hA hQ hEig hsum hA.maxEigenvalue_pos
    (lam_le_maxEigenvalue_of_orthogonal_diagonal hA hQ hEig)

/-- Spectral-cluster equality characterization for the index-free weighted functional inequality:
equality `weightedFrobeniusObjective P A = c / hA.isHermitian.isSymm.maxEigenvalue ^ 2` holds if
and only if the sum of modal error energies over modes attaining the maximum eigenvalue equals
`c`. -/
theorem weightedFrobeniusObjective_eq_div_maxEigenvalue_sq_iff_sum_max {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A Q P : Matrix ι ι ℝ} {lam : ι → ℝ} {c : ℝ}
    (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    (hEig : A = Q * Matrix.diagonal lam * Qᵀ)
    (hc : 0 < c) (hsum : ∑ j : ι, modalErrorEnergy Q (P - A) j = c) :
    weightedFrobeniusObjective P A = c / hA.isHermitian.isSymm.maxEigenvalue ^ 2 ↔
      ∑ j ∈ Finset.univ.filter (fun j ↦ lam j = hA.isHermitian.isSymm.maxEigenvalue),
        modalErrorEnergy Q (P - A) j = c := by
  classical
  rw [weightedFrobeniusObjective_eq_div_maxEigenvalue_sq_iff hA hQ hEig hc hsum]
  let μ : ℝ := hA.isHermitian.isSymm.maxEigenvalue
  have hsplit :
      ∑ j ∈ Finset.univ.filter (fun j : ι ↦ lam j = μ), modalErrorEnergy Q (P - A) j +
        ∑ j ∈ Finset.univ.filter (fun j : ι ↦ ¬ lam j = μ), modalErrorEnergy Q (P - A) j =
          c := by
    rw [Finset.sum_filter_add_sum_filter_not, hsum]
  have hnonneg : ∀ j ∈ Finset.univ.filter (fun j : ι ↦ ¬ lam j = μ),
      0 ≤ modalErrorEnergy Q (P - A) j := fun j _ ↦ modalErrorEnergy_nonneg Q (P - A) j
  constructor
  · intro hzero
    have hrest :
        ∑ j ∈ Finset.univ.filter (fun j : ι ↦ ¬ lam j = μ),
          modalErrorEnergy Q (P - A) j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      have hlt : lam j < μ :=
        lt_of_le_of_ne (lam_le_maxEigenvalue_of_orthogonal_diagonal hA hQ hEig j) hj.2
      exact hzero j hlt
    linarith
  · intro hmax j hlt
    have hrest :
        ∑ k ∈ Finset.univ.filter (fun k : ι ↦ ¬ lam k = μ),
          modalErrorEnergy Q (P - A) k = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hrest
    exact hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt.ne⟩)

end IndexFree

/-! ### 2. Monotone `Fin (n + 1)` Form and Equality Under Simplicity -/

section MonotoneFin

/-- Weighted functional inequality on `Fin (n + 1)` with monotone eigenvalues `lam`:
`c / lam (Fin.last n) ^ 2 ≤ weightedFrobeniusObjective P A`. -/
theorem weightedFrobeniusObjective_ge_div_last_sq {n : ℕ}
    {A Q P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam : Fin (n + 1) → ℝ} {c : ℝ}
    (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hEig : A = Q * Matrix.diagonal lam * Qᵀ) (hmono : Monotone lam)
    (hc : 0 < c) (hsum : ∑ j, modalErrorEnergy Q (P - A) j = c) :
    c / lam (Fin.last n) ^ 2 ≤ weightedFrobeniusObjective P A := by
  simpa only [maxEigenvalue_eq_last_of_orthogonal_diagonal hA hQ hEig hmono] using
    weightedFrobeniusObjective_ge_div_maxEigenvalue_sq hA hQ hEig hc hsum

/-- Sharp equality characterization for the weighted functional inequality on `Fin (n + 1)` with
monotone eigenvalues `lam`: equality `weightedFrobeniusObjective P A = c / lam (Fin.last n) ^ 2`
holds if and only if every mode strictly below `lam (Fin.last n)` has zero modal error energy. -/
theorem weightedFrobeniusObjective_eq_div_last_sq_iff {n : ℕ}
    {A Q P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam : Fin (n + 1) → ℝ} {c : ℝ}
    (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hEig : A = Q * Matrix.diagonal lam * Qᵀ) (hmono : Monotone lam)
    (hc : 0 < c) (hsum : ∑ j, modalErrorEnergy Q (P - A) j = c) :
    weightedFrobeniusObjective P A = c / lam (Fin.last n) ^ 2 ↔
      ∀ j : Fin (n + 1), lam j < lam (Fin.last n) → modalErrorEnergy Q (P - A) j = 0 := by
  simpa only [maxEigenvalue_eq_last_of_orthogonal_diagonal hA hQ hEig hmono] using
    weightedFrobeniusObjective_eq_div_maxEigenvalue_sq_iff hA hQ hEig hc hsum

/-- Combined weighted functional inequality on `Fin (n + 1)` with monotone eigenvalues `lam`:
spectral expansion of `weightedFrobeniusObjective P A`, lower bound `c / lam (Fin.last n) ^ 2`, and
sharp equality characterization in terms of modes with `lam j < lam (Fin.last n)`. -/
theorem weighted_functional_inequality {n : ℕ}
    {A Q P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam : Fin (n + 1) → ℝ} {c : ℝ}
    (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hEig : A = Q * Matrix.diagonal lam * Qᵀ) (hmono : Monotone lam)
    (hc : 0 < c) (hsum : ∑ j, modalErrorEnergy Q (P - A) j = c) :
    weightedFrobeniusObjective P A = ∑ j, modalErrorEnergy Q (P - A) j / lam j ^ 2 ∧
      c / lam (Fin.last n) ^ 2 ≤ weightedFrobeniusObjective P A ∧
      (weightedFrobeniusObjective P A = c / lam (Fin.last n) ^ 2 ↔
        ∀ j : Fin (n + 1), lam j < lam (Fin.last n) → modalErrorEnergy Q (P - A) j = 0) :=
  ⟨weightedFrobeniusObjective_eq_sum_modalErrorEnergy_div_sq hA hQ hEig P,
    weightedFrobeniusObjective_ge_div_last_sq hA hQ hEig hmono hc hsum,
    weightedFrobeniusObjective_eq_div_last_sq_iff hA hQ hEig hmono hc hsum⟩

/-- Index-level equality characterization when the largest eigenvalue `lam (Fin.last n)` is simple
(`∀ j < Fin.last n, lam j < lam (Fin.last n)`): equality holds if and only if
`modalErrorEnergy Q (P - A) j = 0` for all `j < Fin.last n` and
`modalErrorEnergy Q (P - A) (Fin.last n) = c`. -/
theorem weightedFrobeniusObjective_eq_div_last_sq_iff_of_lt_last {n : ℕ}
    {A Q P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam : Fin (n + 1) → ℝ} {c : ℝ}
    (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hEig : A = Q * Matrix.diagonal lam * Qᵀ) (hmono : Monotone lam)
    (hc : 0 < c) (hsum : ∑ j, modalErrorEnergy Q (P - A) j = c)
    (hsimple : ∀ j : Fin (n + 1), j < Fin.last n → lam j < lam (Fin.last n)) :
    weightedFrobeniusObjective P A = c / lam (Fin.last n) ^ 2 ↔
      (∀ j : Fin (n + 1), j < Fin.last n → modalErrorEnergy Q (P - A) j = 0) ∧
        modalErrorEnergy Q (P - A) (Fin.last n) = c := by
  rw [weightedFrobeniusObjective_eq_div_last_sq_iff hA hQ hEig hmono hc hsum]
  constructor
  · intro hzero
    have hlt : ∀ j : Fin (n + 1), j < Fin.last n → modalErrorEnergy Q (P - A) j = 0 :=
      fun j hj ↦ hzero j (hsimple j hj)
    refine ⟨hlt, ?_⟩
    have hsplit :
        ∑ j : Fin (n + 1), modalErrorEnergy Q (P - A) j =
          (∑ k : Fin n, modalErrorEnergy Q (P - A) k.castSucc) +
            modalErrorEnergy Q (P - A) (Fin.last n) :=
      Fin.sum_univ_castSucc _
    have hinit : ∑ k : Fin n, modalErrorEnergy Q (P - A) k.castSucc = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hlt k.castSucc (Fin.castSucc_lt_last k)
    linarith
  · intro ⟨hlt, _⟩ j hj
    have hne : j ≠ Fin.last n := fun heq ↦ by rw [heq] at hj; exact lt_irrefl _ hj
    exact hlt j (Fin.lt_last_iff_ne_last.mpr hne)

/-- Combined weighted functional inequality on `Fin (n + 1)` with monotone eigenvalues `lam` and
simple top eigenvalue (`∀ j < Fin.last n, lam j < lam (Fin.last n)`): spectral expansion, lower
bound `c / lam (Fin.last n) ^ 2`, and the strict index-level equality characterization
`modalErrorEnergy Q (P - A) j = 0` for all `j < Fin.last n` and
`modalErrorEnergy Q (P - A) (Fin.last n) = c`. -/
theorem weighted_functional_inequality_of_lt_last {n : ℕ}
    {A Q P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam : Fin (n + 1) → ℝ} {c : ℝ}
    (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hEig : A = Q * Matrix.diagonal lam * Qᵀ) (hmono : Monotone lam)
    (hc : 0 < c) (hsum : ∑ j, modalErrorEnergy Q (P - A) j = c)
    (hsimple : ∀ j : Fin (n + 1), j < Fin.last n → lam j < lam (Fin.last n)) :
    weightedFrobeniusObjective P A = ∑ j, modalErrorEnergy Q (P - A) j / lam j ^ 2 ∧
      c / lam (Fin.last n) ^ 2 ≤ weightedFrobeniusObjective P A ∧
      (weightedFrobeniusObjective P A = c / lam (Fin.last n) ^ 2 ↔
        (∀ j : Fin (n + 1), j < Fin.last n → modalErrorEnergy Q (P - A) j = 0) ∧
          modalErrorEnergy Q (P - A) (Fin.last n) = c) :=
  ⟨weightedFrobeniusObjective_eq_sum_modalErrorEnergy_div_sq hA hQ hEig P,
    weightedFrobeniusObjective_ge_div_last_sq hA hQ hEig hmono hc hsum,
    weightedFrobeniusObjective_eq_div_last_sq_iff_of_lt_last hA hQ hEig hmono hc hsum hsimple⟩

end MonotoneFin

/-! ### 3. Upper Bound, Low-Frequency Dominance, and Universal Attainment -/

section UpperBoundAndAttainment

/-- Complementary upper bound for the weighted Frobenius objective on `Fin (n + 1)` with monotone
eigenvalues `lam`: `weightedFrobeniusObjective P A ≤ c / lam 0 ^ 2`. -/
theorem weightedFrobeniusObjective_le_div_zero_sq {n : ℕ}
    {A Q P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam : Fin (n + 1) → ℝ} {c : ℝ}
    (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hEig : A = Q * Matrix.diagonal lam * Qᵀ) (hmono : Monotone lam)
    (hsum : ∑ j, modalErrorEnergy Q (P - A) j = c) :
    weightedFrobeniusObjective P A ≤ c / lam 0 ^ 2 := by
  rw [← sub_nonneg, div_sq_sub_weightedFrobeniusObjective_eq hA hQ hEig hsum (lam 0)]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (modalErrorEnergy_nonneg Q (P - A) j)
    (inv_sq_sub_inv_sq_nonneg (pos_of_orthogonal_diagonal_eq_posDef hA hQ hEig 0)
      (hmono (Fin.zero_le j)))

/-- Sharp equality characterization for the complementary upper bound: equality
`weightedFrobeniusObjective P A = c / lam 0 ^ 2` holds if and only if every eigenmode strictly
above `lam 0` has zero modal error energy. -/
theorem weightedFrobeniusObjective_eq_div_zero_sq_iff {n : ℕ}
    {A Q P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam : Fin (n + 1) → ℝ} {c : ℝ}
    (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hEig : A = Q * Matrix.diagonal lam * Qᵀ) (hmono : Monotone lam)
    (hsum : ∑ j, modalErrorEnergy Q (P - A) j = c) :
    weightedFrobeniusObjective P A = c / lam 0 ^ 2 ↔
      ∀ j : Fin (n + 1), lam 0 < lam j → modalErrorEnergy Q (P - A) j = 0 := by
  have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
      0 ≤ modalErrorEnergy Q (P - A) j * (1 / lam 0 ^ 2 - 1 / lam j ^ 2) := fun j _ ↦
    mul_nonneg (modalErrorEnergy_nonneg Q (P - A) j)
      (inv_sq_sub_inv_sq_nonneg (pos_of_orthogonal_diagonal_eq_posDef hA hQ hEig 0)
        (hmono (Fin.zero_le j)))
  rw [eq_comm, ← sub_eq_zero, div_sq_sub_weightedFrobeniusObjective_eq hA hQ hEig hsum (lam 0),
    Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  refine ⟨fun h j hlt ↦ ?_, fun h j _ ↦ ?_⟩
  · have hj := mul_eq_zero.mp (h j (Finset.mem_univ j))
    rcases hj with h0 | hdiff
    · exact h0
    · exfalso
      have heq := (inv_sq_eq_inv_sq_iff
        (pos_of_orthogonal_diagonal_eq_posDef hA hQ hEig 0)
        (pos_of_orthogonal_diagonal_eq_posDef hA hQ hEig j)).mp (sub_eq_zero.mp hdiff)
      exact hlt.ne heq
  · by_cases hlt : lam 0 < lam j
    · rw [h j hlt, zero_mul]
    · have heq : lam 0 = lam j := le_antisymm (hmono (Fin.zero_le j)) (not_lt.mp hlt)
      rw [heq, sub_self, mul_zero]

/-- Low-frequency dominance: under equal total unweighted error energy `c > 0`, concentrating all
modal error energy on a mode `j` with strictly larger eigenvalue `lam i < lam j` yields a strictly
smaller weighted Frobenius objective than concentrating all modal error energy on mode `i`. -/
theorem weightedFrobeniusObjective_lt_of_concentrated_mode {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Q P₁ P₂ : Matrix ι ι ℝ} {lam : ι → ℝ} {i j : ι} {c : ℝ}
    (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    (hEig : A = Q * Matrix.diagonal lam * Qᵀ) (hlam : lam i < lam j) (hc : 0 < c)
    (hsum₁ : ∑ k : ι, modalErrorEnergy Q (P₁ - A) k = c)
    (hsupp₁ : ∀ k : ι, k ≠ i → modalErrorEnergy Q (P₁ - A) k = 0)
    (hsum₂ : ∑ k : ι, modalErrorEnergy Q (P₂ - A) k = c)
    (hsupp₂ : ∀ k : ι, k ≠ j → modalErrorEnergy Q (P₂ - A) k = 0) :
    weightedFrobeniusObjective P₂ A < weightedFrobeniusObjective P₁ A := by
  have ha₁ : modalErrorEnergy Q (P₁ - A) i = c := by
    have hs : ∑ k : ι, modalErrorEnergy Q (P₁ - A) k = modalErrorEnergy Q (P₁ - A) i :=
      Finset.sum_eq_single i (fun k _ hk ↦ hsupp₁ k hk) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    linarith
  have ha₂ : modalErrorEnergy Q (P₂ - A) j = c := by
    have hs : ∑ k : ι, modalErrorEnergy Q (P₂ - A) k = modalErrorEnergy Q (P₂ - A) j :=
      Finset.sum_eq_single j (fun k _ hk ↦ hsupp₂ k hk) (fun hj ↦ absurd (Finset.mem_univ j) hj)
    linarith
  have hw₁ : weightedFrobeniusObjective P₁ A = c / lam i ^ 2 := by
    rw [weightedFrobeniusObjective_eq_sum_modalErrorEnergy_div_sq hA hQ hEig P₁]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by rw [hsupp₁ k hk, zero_div])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), ha₁]
  have hw₂ : weightedFrobeniusObjective P₂ A = c / lam j ^ 2 := by
    rw [weightedFrobeniusObjective_eq_sum_modalErrorEnergy_div_sq hA hQ hEig P₂]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by rw [hsupp₂ k hk, zero_div])
      (fun hj ↦ absurd (Finset.mem_univ j) hj), ha₂]
  rw [hw₁, hw₂]
  have hli_pos : 0 < lam i := pos_of_orthogonal_diagonal_eq_posDef hA hQ hEig i
  have hsq_lt : lam i ^ 2 < lam j ^ 2 :=
    pow_lt_pow_left₀ hlam hli_pos.le (by norm_num)
  exact div_lt_div_of_pos_left hc (sq_pos_of_pos hli_pos) hsq_lt

private lemma concentrated_mode_properties {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Q : Matrix ι ι ℝ} (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    {lam : ι → ℝ} (hEig : A = Q * Matrix.diagonal lam * Qᵀ) (k : ι) {c : ℝ} (hc : 0 ≤ c) :
    let P : Matrix ι ι ℝ := A + Q * Matrix.diagonal (Pi.single k (Real.sqrt c)) * Qᵀ
    P.PosDef ∧
      modalErrorEnergy Q (P - A) k = c ∧
      (∀ j : ι, j ≠ k → modalErrorEnergy Q (P - A) j = 0) ∧
      unweightedFrobeniusObjective P A = c ∧
      weightedFrobeniusObjective P A = c / lam k ^ 2 := by
  classical
  intro P
  have hQtQ : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' ι ℝ).mp hQ
  have hQQt : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff ι ℝ).mp hQ
  have hP_sub : P - A = Q * Matrix.diagonal (Pi.single k (Real.sqrt c)) * Qᵀ := by
    simp [P]
  have hconj : Qᵀ * (P - A) * Q = Matrix.diagonal (Pi.single k (Real.sqrt c)) := by
    calc
      Qᵀ * (P - A) * Q
          = Qᵀ * (Q * Matrix.diagonal (Pi.single k (Real.sqrt c)) * Qᵀ) * Q := by rw [hP_sub]
      _ = (Qᵀ * Q) * Matrix.diagonal (Pi.single k (Real.sqrt c)) * (Qᵀ * Q) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (Pi.single k (Real.sqrt c)) := by
            rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
  have hP_posDef : P.PosDef := by
    have hP_eq : P = star Qᵀ * Matrix.diagonal (lam + Pi.single k (Real.sqrt c)) * Qᵀ := by
      have hstar : star Qᵀ = Q := by
        rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
      have hdiag_add : Matrix.diagonal (lam + Pi.single k (Real.sqrt c)) =
          Matrix.diagonal lam + Matrix.diagonal (Pi.single k (Real.sqrt c)) := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [hstar, hdiag_add, Matrix.mul_add, Matrix.add_mul, ← hEig]
    have hQt_unit : IsUnit Qᵀ := ⟨⟨Qᵀ, Q, hQtQ, hQQt⟩, rfl⟩
    have hdiag_pos : (Matrix.diagonal (lam + Pi.single k (Real.sqrt c))).PosDef := by
      refine Matrix.posDef_diagonal_iff.mpr fun j ↦ ?_
      have hlam_j : 0 < lam j := pos_of_orthogonal_diagonal_eq_posDef hA hQ hEig j
      by_cases hjk : j = k
      · subst hjk
        simpa only [Pi.add_apply, Pi.single_eq_same] using add_pos_of_pos_of_nonneg hlam_j
          (Real.sqrt_nonneg c)
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hjk, add_zero]
        exact hlam_j
    rw [hP_eq]
    exact (IsUnit.posDef_star_left_conjugate_iff hQt_unit).mpr hdiag_pos
  have ha_k : modalErrorEnergy Q (P - A) k = c := by
    rw [modalErrorEnergy_def, hconj, Finset.sum_eq_single k]
    · simp [Real.sq_sqrt hc]
    · intro i _ hi
      simp [hi]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have ha_ne : ∀ j : ι, j ≠ k → modalErrorEnergy Q (P - A) j = 0 := fun j hj ↦ by
    rw [modalErrorEnergy_def, hconj]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [hj]
    · simp [hij]
  have hunw : unweightedFrobeniusObjective P A = c := by
    rw [unweightedFrobeniusObjective_eq_sum_modalErrorEnergy hQ P A,
      Finset.sum_eq_single k (fun j _ hj ↦ ha_ne j hj)
        (fun hk ↦ absurd (Finset.mem_univ k) hk), ha_k]
  have hw : weightedFrobeniusObjective P A = c / lam k ^ 2 := by
    rw [weightedFrobeniusObjective_eq_sum_modalErrorEnergy_div_sq hA hQ hEig P,
      Finset.sum_eq_single k (fun j _ hj ↦ by rw [ha_ne j hj, zero_div])
        (fun hk ↦ absurd (Finset.mem_univ k) hk), ha_k]
  exact ⟨hP_posDef, ha_k, ha_ne, hunw, hw⟩

/-- Universal attainment of the weighted functional minimum: for every SPD matrix `A` on
`Fin (n + 1)` with orthogonal eigendecomposition `A = Q * Matrix.diagonal lam * Qᵀ` (monotone
`lam`) and every `c > 0`, there exists `P` attaining `unweightedFrobeniusObjective P A = c` and
`weightedFrobeniusObjective P A = c / lam (Fin.last n) ^ 2`, with all error concentrated on mode
`Fin.last n`. -/
theorem exists_approximation_attaining_weightedFrobenius_min {n : ℕ}
    {A Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam : Fin (n + 1) → ℝ} {c : ℝ}
    (hA : A.PosDef) (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hEig : A = Q * Matrix.diagonal lam * Qᵀ) (hmono : Monotone lam) (hc : 0 < c) :
    ∃ P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      unweightedFrobeniusObjective P A = c ∧
      weightedFrobeniusObjective P A = c / lam (Fin.last n) ^ 2 ∧
      modalErrorEnergy Q (P - A) (Fin.last n) = c ∧
      ∀ j : Fin (n + 1), j < Fin.last n → modalErrorEnergy Q (P - A) j = 0 := by
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    A + Q * Matrix.diagonal (Pi.single (Fin.last n) (Real.sqrt c)) * Qᵀ
  obtain ⟨_, ha_last, ha_ne, hunw, _⟩ :=
    concentrated_mode_properties hA hQ hEig (Fin.last n) hc.le
  have hsum : ∑ j : Fin (n + 1), modalErrorEnergy Q (P - A) j = c := by
    rwa [← unweightedFrobeniusObjective_eq_sum_modalErrorEnergy hQ P A]
  have hw : weightedFrobeniusObjective P A = c / lam (Fin.last n) ^ 2 :=
    (weightedFrobeniusObjective_eq_div_last_sq_iff hA hQ hEig hmono hc hsum).mpr
      fun j hj ↦ ha_ne j (fun heq ↦ by rw [heq] at hj; exact lt_irrefl _ hj)
  exact ⟨P, hunw, hw, ha_last, fun j hj ↦ ha_ne j hj.ne⟩

end UpperBoundAndAttainment

/-! ### 4. Non-Degenerate Witnesses, Counterexamples, and Refutation -/

section Witnesses

private lemma witness2x2_spectral_data :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1
    let lam : Fin 2 → ℝ := ![1, 3]
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then -(1 / Real.sqrt 2) else 1 / Real.sqrt 2
    A.PosDef ∧
      Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      Monotone lam ∧
      A = Q * Matrix.diagonal lam * Qᵀ := by
  intro A lam Q
  have hA_symm : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hA_posDef : A.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hA_symm) fun x hx ↦ ?_
    rw [star_trivial]
    have hcalc : dotProduct x (A *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp only [A, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply]
      norm_num
      ring
    rw [hcalc]
    have h01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
    rcases h01 with h0 | h1
    · positivity
    · positivity
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmono : Monotone lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hEig : A = Q * Matrix.diagonal lam * Qᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Q, lam, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨hA_posDef, hQ_orth, hmono, hEig⟩

/-- Non-degenerate `2 × 2` SPD witness using the non-diagonal matrix
`A = Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1` (eigenvalues `1 < 3`) and
explicit orthogonal eigenbasis
`Q = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then -(1 / Real.sqrt 2) else 1 / Real.sqrt 2`:
exhibits approximations attaining the lower bound `1 / 9` and the upper bound `1` strictly
exceeding `1 / 9`. -/
theorem exists_nontrivial_weightedInequality_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1
    let lam : Fin 2 → ℝ := fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 3
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then -(1 / Real.sqrt 2) else 1 / Real.sqrt 2
    ∃ Pmin Pmax : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosDef ∧
      Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      Monotone lam ∧
      A = Q * Matrix.diagonal lam * Qᵀ ∧
      Pmin.PosDef ∧
      Pmax.PosDef ∧
      unweightedFrobeniusObjective Pmin A = 1 ∧
      weightedFrobeniusObjective Pmin A = 1 / 9 ∧
      modalErrorEnergy Q (Pmin - A) 0 = 0 ∧
      modalErrorEnergy Q (Pmin - A) (Fin.last 1) = 1 ∧
      unweightedFrobeniusObjective Pmax A = 1 ∧
      weightedFrobeniusObjective Pmax A = 1 ∧
      modalErrorEnergy Q (Pmax - A) 0 = 1 ∧
      modalErrorEnergy Q (Pmax - A) (Fin.last 1) = 0 ∧
      weightedFrobeniusObjective Pmin A < weightedFrobeniusObjective Pmax A := by
  intro A lam Q
  have hlam_eq : lam = ![1, 3] := by
    funext j
    fin_cases j <;> rfl
  obtain ⟨hA_posDef, hQ_orth, hmono', hEig'⟩ := witness2x2_spectral_data
  have hmono : Monotone lam := hlam_eq.symm ▸ hmono'
  have hEig : A = Q * Matrix.diagonal lam * Qᵀ := hlam_eq.symm ▸ hEig'
  let Pmin : Matrix (Fin 2) (Fin 2) ℝ :=
    A + Q * Matrix.diagonal (Pi.single (Fin.last 1) (Real.sqrt 1)) * Qᵀ
  let Pmax : Matrix (Fin 2) (Fin 2) ℝ :=
    A + Q * Matrix.diagonal (Pi.single (0 : Fin 2) (Real.sqrt 1)) * Qᵀ
  obtain ⟨hPmin_pos, hmin_1, hmin_ne, hmin_unw, hmin_w⟩ :=
    concentrated_mode_properties hA_posDef hQ_orth hEig (Fin.last 1) zero_le_one
  obtain ⟨hPmax_pos, hmax_0, hmax_ne, hmax_unw, hmax_w⟩ :=
    concentrated_mode_properties hA_posDef hQ_orth hEig (0 : Fin 2) zero_le_one
  have hmin_0 : modalErrorEnergy Q (Pmin - A) 0 = 0 := hmin_ne 0 (by decide)
  have hmax_1 : modalErrorEnergy Q (Pmax - A) (Fin.last 1) = 0 := hmax_ne (Fin.last 1) (by decide)
  have hmin_w' : weightedFrobeniusObjective Pmin A = 1 / 9 := by
    rw [hmin_w]
    norm_num [lam]
  have hmax_w' : weightedFrobeniusObjective Pmax A = 1 := by
    rw [hmax_w]
    norm_num [lam]
  refine ⟨Pmin, Pmax, hA_posDef, hQ_orth, hmono, hEig, hPmin_pos, hPmax_pos, hmin_unw, hmin_w',
    hmin_0, hmin_1, hmax_unw, hmax_w', hmax_0, hmax_1, ?_⟩
  linarith

/-- Non-degenerate `2 × 2` SPD witness for `weighted_functional_inequality_of_lt_last`: using
the non-diagonal matrix `A = Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1` with
simple top eigenvalue (`lam = ![1, 3]`) and an SPD approximation `P`, all standing and local
hypotheses (including `P.PosDef` and `∀ j < Fin.last 1, lam j < lam (Fin.last 1)`) hold jointly
and non-vacuously while attaining equality `weightedFrobeniusObjective P A =
  1 / lam (Fin.last 1) ^ 2`. -/
theorem exists_nontrivial_simple_top_eigenvalue_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1
    let lam : Fin 2 → ℝ := ![1, 3]
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then -(1 / Real.sqrt 2) else 1 / Real.sqrt 2
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosDef ∧
      P.PosDef ∧
      Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      A = Q * Matrix.diagonal lam * Qᵀ ∧
      Monotone lam ∧
      (∀ j : Fin 2, 0 < lam j) ∧
      (∀ j : Fin 2, j < Fin.last 1 → lam j < lam (Fin.last 1)) ∧
      ∑ j : Fin 2, modalErrorEnergy Q (P - A) j = 1 ∧
      weightedFrobeniusObjective P A = 1 / lam (Fin.last 1) ^ 2 ∧
      (∀ j : Fin 2, j < Fin.last 1 → modalErrorEnergy Q (P - A) j = 0) ∧
      modalErrorEnergy Q (P - A) (Fin.last 1) = 1 := by
  intro A lam Q
  obtain ⟨hA_posDef, hQ_orth, hmono, hEig⟩ := witness2x2_spectral_data
  have hlam_pos : ∀ j : Fin 2, 0 < lam j := fun j ↦ by
    fin_cases j <;> norm_num [lam]
  have hsimple : ∀ j : Fin 2, j < Fin.last 1 → lam j < lam (Fin.last 1) := fun j hj ↦ by
    fin_cases j
    · norm_num [lam]
    · exact absurd hj (lt_irrefl _)
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    A + Q * Matrix.diagonal (Pi.single (Fin.last 1) (Real.sqrt 1)) * Qᵀ
  obtain ⟨hP_pos, ha_last, ha_ne, hunw, hw⟩ :=
    concentrated_mode_properties hA_posDef hQ_orth hEig (Fin.last 1) zero_le_one
  have hsum : ∑ j : Fin 2, modalErrorEnergy Q (P - A) j = 1 := by
    rwa [← unweightedFrobeniusObjective_eq_sum_modalErrorEnergy hQ_orth P A]
  have hlt_zero : ∀ j : Fin 2, j < Fin.last 1 → modalErrorEnergy Q (P - A) j = 0 :=
    fun j hj ↦ ha_ne j hj.ne
  exact ⟨P, hA_posDef, hP_pos, hQ_orth, hEig, hmono, hlam_pos, hsimple, hsum, hw, hlt_zero,
    ha_last⟩

/-- Concrete counterexample on `Fin 2` demonstrating why eigenspace simplicity is required for
the strict index-equality condition: taking `A = 1`, `Q = 1`, `lam = ![1, 1]`,
`P = Matrix.diagonal ![2, 1]`, and `c = 1`, all assumptions of the weighted functional inequality
hold and equality `weightedFrobeniusObjective P A = 1 / lam (Fin.last 1) ^ 2` holds, yet
`modalErrorEnergy Q (P - A) 0 = 1` and `modalErrorEnergy Q (P - A) (Fin.last 1) = 0`. -/
theorem exists_counterexample_weightedInequality_eq_iff :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let lam : Fin 2 → ℝ := ![1, 1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    A.PosDef ∧
      P.PosDef ∧
      Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      Monotone lam ∧
      (∀ j, 0 < lam j) ∧
      A = Q * Matrix.diagonal lam * Qᵀ ∧
      ∑ j, modalErrorEnergy Q (P - A) j = 1 ∧
      weightedFrobeniusObjective P A = 1 / lam (Fin.last 1) ^ 2 ∧
      modalErrorEnergy Q (P - A) 0 = 1 ∧
      modalErrorEnergy Q (P - A) (Fin.last 1) = 0 ∧
      ¬ ((∀ j : Fin 2, j < Fin.last 1 → modalErrorEnergy Q (P - A) j = 0) ∧
          modalErrorEnergy Q (P - A) (Fin.last 1) = 1) := by
  intro A Q lam P
  have hA_pos : A.PosDef := Matrix.PosDef.one
  have hP_pos : P.PosDef := by
    refine Matrix.posDef_diagonal_iff.mpr fun j ↦ ?_
    fin_cases j <;> norm_num
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    simp [Q]
  have hmono : Monotone lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam]
  have hlam_pos : ∀ j, 0 < lam j := fun j ↦ by
    fin_cases j <;> norm_num [lam]
  have hEig : A = Q * Matrix.diagonal lam * Qᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Q, lam]
  have ha_0 : modalErrorEnergy Q (P - A) 0 = 1 := by
    rw [modalErrorEnergy_def]
    simp [Q, P, A, Fin.sum_univ_two]
    norm_num
  have ha_1 : modalErrorEnergy Q (P - A) (Fin.last 1) = 0 := by
    rw [modalErrorEnergy_def]
    simp [Q, P, A, Fin.sum_univ_two]
  have ha_1' : modalErrorEnergy Q (P - A) 1 = 0 := ha_1
  have hsum : ∑ j : Fin 2, modalErrorEnergy Q (P - A) j = 1 := by
    rw [Fin.sum_univ_two, ha_0, ha_1', add_zero]
  have hw : weightedFrobeniusObjective P A = 1 / lam (Fin.last 1) ^ 2 := by
    rw [weightedFrobeniusObjective_eq_sum_modalErrorEnergy_div_sq hA_pos hQ_orth hEig P,
      Fin.sum_univ_two, ha_0, ha_1', zero_div, add_zero]
    norm_num [lam]
  have hnot :
      ¬ ((∀ j : Fin 2, j < Fin.last 1 → modalErrorEnergy Q (P - A) j = 0) ∧
          modalErrorEnergy Q (P - A) (Fin.last 1) = 1) := by
    intro ⟨_, h1⟩
    linarith [ha_1]
  exact ⟨hA_pos, hP_pos, hQ_orth, hmono, hlam_pos, hEig, hsum, hw, ha_0, ha_1, hnot⟩

/-- Concrete non-scalar `Fin 3` counterexample demonstrating why eigenspace simplicity is required
for the strict index-equality condition even for non-scalar SPD matrices: taking
`A = Matrix.diagonal ![1, 2, 2]` (distinct lower eigenvalue `1 < 2`, repeated top eigenvalue
`2 = 2`), `Q = 1`, `lam = ![1, 2, 2]`, `P = Matrix.diagonal ![1, 3, 2]`, and `c = 1`, all standing
and local hypotheses hold and equality `weightedFrobeniusObjective P A = 1 / lam (Fin.last 2) ^ 2`
holds, yet `modalErrorEnergy Q (P - A) 1 = 1` and `modalErrorEnergy Q (P - A) (Fin.last 2) = 0`. -/
theorem exists_counterexample_weightedInequality_nonscalar_eq_iff :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 2]
    let Q : Matrix (Fin 3) (Fin 3) ℝ := 1
    let lam : Fin 3 → ℝ := ![1, 2, 2]
    let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 3, 2]
    A.PosDef ∧
      P.PosDef ∧
      Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      Monotone lam ∧
      (∀ j : Fin 3, 0 < lam j) ∧
      lam 0 < lam (Fin.last 2) ∧
      A = Q * Matrix.diagonal lam * Qᵀ ∧
      ∑ j : Fin 3, modalErrorEnergy Q (P - A) j = 1 ∧
      weightedFrobeniusObjective P A = 1 / lam (Fin.last 2) ^ 2 ∧
      modalErrorEnergy Q (P - A) 0 = 0 ∧
      modalErrorEnergy Q (P - A) 1 = 1 ∧
      modalErrorEnergy Q (P - A) (Fin.last 2) = 0 ∧
      ¬ ((∀ j : Fin 3, j < Fin.last 2 → modalErrorEnergy Q (P - A) j = 0) ∧
          modalErrorEnergy Q (P - A) (Fin.last 2) = 1) := by
  intro A Q lam P
  have hA_pos : A.PosDef := by
    refine Matrix.posDef_diagonal_iff.mpr fun j ↦ ?_
    fin_cases j <;> norm_num
  have hP_pos : P.PosDef := by
    refine Matrix.posDef_diagonal_iff.mpr fun j ↦ ?_
    fin_cases j <;> norm_num
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff]
    simp [Q]
  have hmono : Monotone lam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hlam_pos : ∀ j : Fin 3, 0 < lam j := fun j ↦ by
    fin_cases j <;> norm_num [lam]
  have hnonscalar : lam 0 < lam (Fin.last 2) := by
    norm_num [lam]
  have hEig : A = Q * Matrix.diagonal lam * Qᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Q, lam]
  have ha_0 : modalErrorEnergy Q (P - A) 0 = 0 := by
    rw [modalErrorEnergy_def]
    simp [Q, P, A, Fin.sum_univ_three]
  have ha_1 : modalErrorEnergy Q (P - A) 1 = 1 := by
    rw [modalErrorEnergy_def]
    simp [Q, P, A, Fin.sum_univ_three]
    norm_num
  have ha_2 : modalErrorEnergy Q (P - A) (Fin.last 2) = 0 := by
    rw [modalErrorEnergy_def]
    simp [Q, P, A, Fin.sum_univ_three]
  have ha_2' : modalErrorEnergy Q (P - A) 2 = 0 := ha_2
  have hsum : ∑ j : Fin 3, modalErrorEnergy Q (P - A) j = 1 := by
    rw [Fin.sum_univ_three, ha_0, ha_1, ha_2', zero_add, add_zero]
  have hw : weightedFrobeniusObjective P A = 1 / lam (Fin.last 2) ^ 2 := by
    rw [weightedFrobeniusObjective_eq_sum_modalErrorEnergy_div_sq hA_pos hQ_orth hEig P,
      Fin.sum_univ_three, ha_0, ha_1, ha_2', zero_div, zero_div, zero_add, add_zero]
    norm_num [lam]
  have hnot :
      ¬ ((∀ j : Fin 3, j < Fin.last 2 → modalErrorEnergy Q (P - A) j = 0) ∧
          modalErrorEnergy Q (P - A) (Fin.last 2) = 1) := by
    intro ⟨_, h2⟩
    linarith [ha_2]
  exact ⟨hA_pos, hP_pos, hQ_orth, hmono, hlam_pos, hnonscalar, hEig, hsum, hw, ha_0, ha_1, ha_2,
    hnot⟩

/-- Explicit refutation of the universally quantified strict index-equality characterization
stated without simplicity of the top eigenvalue: under all standing and local hypotheses
(`A.PosDef`, `P.PosDef`, orthogonal eigendecomposition with monotone positive `lam`, and positive
total modal error energy `c`), equality `weightedFrobeniusObjective P A = c / lam (Fin.last n) ^ 2`
does not in general imply `a_j = 0` for all `j < Fin.last n` and `a_{Fin.last n} = c`. -/
theorem not_weightedInequality_strict_index_eq_iff :
    ¬ ∀ (n : ℕ) (A Q P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (lam : Fin (n + 1) → ℝ) (c : ℝ),
      A.PosDef →
      P.PosDef →
      Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ →
      A = Q * Matrix.diagonal lam * Qᵀ →
      Monotone lam →
      (∀ j, 0 < lam j) →
      0 < c →
      ∑ j, modalErrorEnergy Q (P - A) j = c →
      (weightedFrobeniusObjective P A = c / lam (Fin.last n) ^ 2 ↔
        (∀ j : Fin (n + 1), j < Fin.last n → modalErrorEnergy Q (P - A) j = 0) ∧
          modalErrorEnergy Q (P - A) (Fin.last n) = c) := by
  intro h
  obtain ⟨hA, hP, hQ, hmono, hpos, _, hEig, hsum, hw, _, _, _, hnot⟩ :=
    exists_counterexample_weightedInequality_nonscalar_eq_iff
  have hiff := h 2 (Matrix.diagonal ![1, 2, 2]) 1 (Matrix.diagonal ![1, 3, 2]) ![1, 2, 2] 1
    hA hP hQ hEig hmono hpos zero_lt_one hsum
  exact hnot (hiff.mp hw)

end Witnesses

end Papers.arxiv_2509_16783
