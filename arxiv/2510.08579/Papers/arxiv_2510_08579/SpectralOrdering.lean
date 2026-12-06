module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Spectral and Nilpotent
   Matrix Orderings: Comparison and Applications in Dynamic Systems", arXiv:2510.08579 (v1),
   https://arxiv.org/abs/2510.08579v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Papers.arxiv_2510_08579.Defs

import Papers.arxiv_2510_08579.SpectralDisjointDisks

/-!
# Spectral Matrix Ordering via $2 \times 2$ Discriminants and Generalized Gershgorin Disks

This module formalizes Section 3.1 (2×2 matrix example) and
Section 3.2 (Spectral Ordering via Generalized Gershgorin Theorem) of Shih-Yu Chang,
*Spectral and Nilpotent Matrix Orderings: Comparison and Applications in Dynamic Systems*
(`arXiv:2510.08579v1`, `OperatorCompare_SNO_v3.tex`,
lines 252–551), proved under standard Lean axioms:

1. **$2 \times 2$ explicit characterization**:
   lexicographically nonnegative complex square root `lexSqrt` (with uniqueness
   `eq_lexSqrt_of_sq_eq`), trace `trace2`, determinant `det2`, discriminant `disc2`, sorted
   eigenvalues `sortedEigenvalues_fin2_eq`, and the trace-discriminant equivalence
   `spectralWeakLe_fin2_iff` for `SpectralWeakLe X₁ X₂` on $2 \times 2$ matrices.
2. **Ostrowski's generalized Gershgorin localization and counterexample to the sum-of-products
   disk formula**:
   constructive $3 \times 3$ counterexample `not_forall_eigenvalue_mem_furtatDisk` showing that
   the entrywise sum-of-products radius formula $\sum_{j \ne i} |a_{ij}|^\gamma |a_{ji}|^{1-\gamma}$
   in Theorem 1 (`furtatRadius`) fails to contain all eigenvalues
   at $\gamma = 1/2$, endpoint agreement `furtatRadius_one` and `furtatRadius_zero` with
   `Matrix.ostrowskiRadius` at $\gamma \in \{0, 1\}$, and Ostrowski's product-of-sums disk
   localization `eigenvalue_mem_ostrowskiDisk` on `Matrix.ostrowskiRadius`.
3. **Generalized Gershgorin spectral ordering**:
   canonical descending diagonal-center sorting permutation `diagSortPerm` and sorted centers
   `sortedDiagCenters`, $2 \times 2$ strict-real-separation counterexample
   `not_forall_eigenvalue_lexLe_of_unseparated_ostrowskiDisks` refuting indexwise eigenvalue
   dominance $\lambda_k(A) \le_{\mathrm{lex}} \mu_k(B)$ at $\gamma = 1$, $3 \times 3$
   strict-real-separation counterexample `not_spectralWeakLe_of_unseparated_ostrowskiDisks`
   refuting both $\lambda_k(A) \le_{\mathrm{lex}} \mu_k(B)$ and `SpectralWeakLe A B` at
   $\gamma = 1$, and two complementary repairs:
   - global all-pairs disk separation (allowing overlapping disks within `A` and within `B`:
     `spectralWeakLe_of_ostrowskiDisk_global_sep`, `spectralWeakLe_of_ostrowskiDisk_paper_sep`,
     and `ostrowskiDisk_global_sep_witness`), and
   - pairwise-disjoint-disk matching-index separation (allowing interleaved spectra between `A` and
     `B` via `SpectralDisjointDisks`:
     `spectralWeakLe_of_ostrowskiDisk_disjoint_matching_sep`,
     `spectralWeakLe_of_ostrowskiDisk_disjoint_paper_sep`, and
     `ostrowskiDisk_disjoint_matching_sep_witness`).

Perturbation bounds under entrywise uncertainty (Section 3.3) are formalized in
`Papers.arxiv_2510_08579.SpectralPerturbation`.

## Main declarations

* `Papers.arxiv_2510_08579.lexSqrt`, `Papers.arxiv_2510_08579.eq_lexSqrt_of_sq_eq`,
  `Papers.arxiv_2510_08579.trace2`, `Papers.arxiv_2510_08579.det2`,
  `Papers.arxiv_2510_08579.disc2`, `Papers.arxiv_2510_08579.sortedEigenvalues_fin2_eq`,
  `Papers.arxiv_2510_08579.spectralWeakLe_fin2_iff`.
* `Papers.arxiv_2510_08579.furtatRadius`,
  `Papers.arxiv_2510_08579.not_forall_eigenvalue_mem_furtatDisk`,
  `Papers.arxiv_2510_08579.eigenvalue_mem_ostrowskiDisk`.
* `Papers.arxiv_2510_08579.diagCenterGe`, `Papers.arxiv_2510_08579.diagSortPerm`,
  `Papers.arxiv_2510_08579.sortedDiagCenters`,
  `Papers.arxiv_2510_08579.not_forall_eigenvalue_lexLe_of_unseparated_ostrowskiDisks`,
  `Papers.arxiv_2510_08579.not_spectralWeakLe_of_unseparated_ostrowskiDisks`,
  `Papers.arxiv_2510_08579.spectralWeakLe_of_ostrowskiDisk_global_sep`,
  `Papers.arxiv_2510_08579.spectralWeakLe_of_ostrowskiDisk_paper_sep`,
  `Papers.arxiv_2510_08579.ostrowskiDisk_global_sep_witness`,
  `Papers.arxiv_2510_08579.spectralWeakLe_of_ostrowskiDisk_disjoint_matching_sep`,
  `Papers.arxiv_2510_08579.spectralWeakLe_of_ostrowskiDisk_disjoint_paper_sep`,
  `Papers.arxiv_2510_08579.ostrowskiDisk_disjoint_matching_sep_witness`.

## Source correspondence

Corresponds to `OperatorCompare_SNO_v3.tex`:
* Section 3.1 (Eqs. (8)–(11)): `lexSqrt`, `eq_lexSqrt_of_sq_eq`, `trace2`, `det2`, `disc2`,
  `lambdaMax2`, `lambdaMin2`, `sortedEigenvalues_fin2_eq`, `spectralWeakLe_fin2_iff`.
* Theorem 1 (Generalized Gershgorin Circle Theorem): `furtatRadius`, `furtatRadius_one`,
  `furtatRadius_zero`, `not_forall_eigenvalue_mem_furtatDisk`, `eigenvalue_mem_ostrowskiDisk`
  (via `Matrix.ostrowskiRadius` from `PaperLib.Analysis.Matrix.Perturbation`).
* Lemma 1: `Papers.arxiv_2510_08579.lexLe_add` (in `Defs`).
* Theorem 2 (Spectral Ordering Conditions, Eq. (13)): `diagCenterGe`, `diagSortPerm`,
  `sortedDiagCenters`, `not_forall_eigenvalue_lexLe_of_unseparated_ostrowskiDisks`,
  `not_spectralWeakLe_of_unseparated_ostrowskiDisks`,
  `spectralWeakLe_of_ostrowskiDisk_global_sep`, `spectralWeakLe_of_ostrowskiDisk_paper_sep`,
  `ostrowskiDisk_global_sep_witness`,
  `spectralWeakLe_of_ostrowskiDisk_disjoint_matching_sep`,
  `spectralWeakLe_of_ostrowskiDisk_disjoint_paper_sep`,
  `ostrowskiDisk_disjoint_matching_sep_witness`.

## Formalization Notes

* In Theorem 1 (lines 345–356 of `OperatorCompare_SNO_v3.tex`),
  the disk radius is written as the entrywise sum-of-products formula
  $\sum_{j \ne i} |a_{ij}|^\gamma |a_{ji}|^{1-\gamma}$. For the $3 \times 3$ cyclic permutation
  matrix at $\gamma = 1/2$, every summand $|a_{ij}|^{1/2} |a_{ji}|^{1/2}$ vanishes so all disks
  collapse to $\{0\}$, whereas $\lambda = 1$ is an eigenvalue
  (`not_forall_eigenvalue_mem_furtatDisk`). Ostrowski's theorem uses the product of row and column
  sums $(\sum_{j \ne i} |a_{ij}|)^\gamma (\sum_{j \ne i} |a_{ji}|)^{1-\gamma}$
  (`Matrix.ostrowskiRadius`, `eigenvalue_mem_ostrowskiDisk`).
* In Theorem 2 (lines 452–500 of `OperatorCompare_SNO_v3.tex`),
  assuming disk separation only at matching sorted-center indices $k = 1, \dots, n$ allows multiple
  eigenvalues of $A$ to cluster in a higher disk while eigenvalues of $B$ cluster in a lower disk,
  even under strict real-part separation $\mathrm{Re}(c_A^{(k)}) + r_{A,k} <
  \mathrm{Re}(c_B^{(k)}) - r_{B,k}$ at $\gamma = 1$ (where `furtatRadius` and
  `Matrix.ostrowskiRadius` coincide): for $2 \times 2$ matrices,
  `not_forall_eigenvalue_lexLe_of_unseparated_ostrowskiDisks` refutes
  $\lambda_2(A) \le_{\mathrm{lex}} \mu_2(B)$, and for $3 \times 3$ matrices,
  `not_spectralWeakLe_of_unseparated_ostrowskiDisks` refutes both
  $\lambda_2(A) \le_{\mathrm{lex}} \mu_2(B)$ and `SpectralWeakLe A B`. Two complementary repairs
  restore both conclusions: (1) global all-pairs disk separation
  (`spectralWeakLe_of_ostrowskiDisk_global_sep`, `spectralWeakLe_of_ostrowskiDisk_paper_sep`),
  which allows overlapping disks within `A` and within `B`, and (2) pairwise disjointness of the
  Ostrowski disks within `A` and within `B` together with the paper's matching-index separation
  (`spectralWeakLe_of_ostrowskiDisk_disjoint_matching_sep`,
  `spectralWeakLe_of_ostrowskiDisk_disjoint_paper_sep`), which allows interleaved spectra between
  `A` and `B`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2510_08579

/-! ### 1. Explicit Characterization of Spectral Weak Majorization for $2 \times 2$ Matrices -/

/-- The lexicographically nonnegative complex square root of `z : ℂ`, satisfying
`lexLe 0 (lexSqrt z)` and `(lexSqrt z) ^ 2 = z`. -/
noncomputable def lexSqrt (z : ℂ) : ℂ :=
  ⟨Real.sqrt ((‖z‖ + z.re) / 2),
    if 0 ≤ z.im then Real.sqrt ((‖z‖ - z.re) / 2) else -Real.sqrt ((‖z‖ - z.re) / 2)⟩

/-- Definitional expansion of `lexSqrt`. -/
theorem lexSqrt_def (z : ℂ) :
    lexSqrt z =
      ⟨Real.sqrt ((‖z‖ + z.re) / 2),
        if 0 ≤ z.im then Real.sqrt ((‖z‖ - z.re) / 2)
        else -Real.sqrt ((‖z‖ - z.re) / 2)⟩ := by
  rfl

/-- `lexSqrt z` squares to `z`. -/
@[simp]
theorem lexSqrt_sq (z : ℂ) : (lexSqrt z) ^ 2 = z := by
  have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have h1 : 0 ≤ (‖z‖ + z.re) / 2 := by
    have := neg_abs_le z.re
    linarith
  have h2 : 0 ≤ (‖z‖ - z.re) / 2 := by
    have := le_abs_self z.re
    linarith
  let u := Real.sqrt ((‖z‖ + z.re) / 2)
  let v := Real.sqrt ((‖z‖ - z.re) / 2)
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hv_nonneg : 0 ≤ v := Real.sqrt_nonneg _
  have huv_sq : (2 * u * v) ^ 2 = z.im ^ 2 := by
    have hmul : (u * v) ^ 2 = ((‖z‖ + z.re) / 2) * ((‖z‖ - z.re) / 2) := by
      rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
    have hnorm : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    calc (2 * u * v) ^ 2 = 4 * (u * v) ^ 2 := by ring
      _ = 4 * (((‖z‖ + z.re) / 2) * ((‖z‖ - z.re) / 2)) := by rw [hmul]
      _ = ‖z‖ ^ 2 - z.re ^ 2 := by ring
      _ = z.im ^ 2 := by linarith
  apply Complex.ext
  · simp only [lexSqrt_def, sq, Complex.mul_re]
    change u * u - (if 0 ≤ z.im then v else -v) * (if 0 ≤ z.im then v else -v) = z.re
    have hu_sq : u * u = (‖z‖ + z.re) / 2 := Real.mul_self_sqrt h1
    have hv_sq : v * v = (‖z‖ - z.re) / 2 := Real.mul_self_sqrt h2
    split_ifs <;> simp only [neg_mul, mul_neg, neg_neg, hu_sq, hv_sq] <;> ring
  · simp only [lexSqrt_def, sq, Complex.mul_im]
    change u * (if 0 ≤ z.im then v else -v) + (if 0 ≤ z.im then v else -v) * u = z.im
    split_ifs with him
    · have heq : 2 * u * v = z.im := by nlinarith [mul_nonneg hu_nonneg hv_nonneg]
      linarith
    · push Not at him
      have heq : 2 * u * v = -z.im := by nlinarith [mul_nonneg hu_nonneg hv_nonneg]
      linarith

/-- `lexSqrt z` is lexicographically nonnegative (`lexLe 0 (lexSqrt z)`). -/
theorem lexLe_zero_lexSqrt (z : ℂ) : lexLe 0 (lexSqrt z) := by
  have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have h1 : 0 ≤ (‖z‖ + z.re) / 2 := by
    have := neg_abs_le z.re
    linarith
  rw [lexLe_iff]
  simp only [lexSqrt_def, Complex.zero_re, Complex.zero_im]
  by_cases hu : 0 < Real.sqrt ((‖z‖ + z.re) / 2)
  · exact Or.inl hu
  · have hu0 : Real.sqrt ((‖z‖ + z.re) / 2) = 0 :=
      le_antisymm (not_lt.mp hu) (Real.sqrt_nonneg _)
    refine Or.inr ⟨hu0.symm, ?_⟩
    have hsum0 : ‖z‖ + z.re = 0 := by
      have := congrArg (· ^ 2) hu0
      rw [Real.sq_sqrt h1] at this
      linarith
    have him0 : z.im = 0 := by
      have hnorm : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      have hre_eq : z.re = -‖z‖ := by linarith
      have hre_sq : z.re ^ 2 = ‖z‖ ^ 2 := by rw [hre_eq]; ring
      exact sq_eq_zero_iff.mp (by linarith)
    simp only [him0, le_refl, ↓reduceIte]
    exact Real.sqrt_nonneg _

/-- `lexSqrt z` is the unique lexicographically nonnegative complex square root of `z`. -/
theorem eq_lexSqrt_of_sq_eq {z w : ℂ} (hsq : w ^ 2 = z) (hw : lexLe 0 w) :
    w = lexSqrt z := by
  have hmul : (w - lexSqrt z) * (w + lexSqrt z) = 0 := by
    linear_combination hsq - lexSqrt_sq z
  rcases mul_eq_zero.mp hmul with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · have hneg : w = -lexSqrt z := eq_neg_of_add_eq_zero_left hadd
    rw [hneg] at hw
    have hle0 : lexLe (lexSqrt z) 0 := by
      rw [← lexLe_neg_iff, neg_zero]
      exact hw
    have hz0 : lexSqrt z = 0 := lexLe_antisymm hle0 (lexLe_zero_lexSqrt z)
    rw [hneg, hz0, neg_zero]

/-- Trace `τ = X 0 0 + X 1 1` of a $2 \times 2$ complex matrix. -/
def trace2 (X : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  X 0 0 + X 1 1

/-- Definitional expansion of `trace2`. -/
theorem trace2_def (X : Matrix (Fin 2) (Fin 2) ℂ) :
    trace2 X = X 0 0 + X 1 1 := by
  rfl

/-- Determinant `s = X 0 0 * X 1 1 - X 0 1 * X 1 0` of a $2 \times 2$ complex matrix. -/
def det2 (X : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  X 0 0 * X 1 1 - X 0 1 * X 1 0

/-- Definitional expansion of `det2`. -/
theorem det2_def (X : Matrix (Fin 2) (Fin 2) ℂ) :
    det2 X = X 0 0 * X 1 1 - X 0 1 * X 1 0 := by
  rfl

/-- Lexicographically nonnegative discriminant `Δ = lexSqrt (τ ^ 2 - 4 * s)` of a $2 \times 2$
complex matrix. -/
noncomputable def disc2 (X : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  lexSqrt (trace2 X ^ 2 - 4 * det2 X)

/-- Definitional expansion of `disc2`. -/
theorem disc2_def (X : Matrix (Fin 2) (Fin 2) ℂ) :
    disc2 X = lexSqrt (trace2 X ^ 2 - 4 * det2 X) := by
  rfl

/-- Lexicographically larger eigenvalue `(τ + Δ) / 2` of a $2 \times 2$ complex matrix. -/
noncomputable def lambdaMax2 (X : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (trace2 X + disc2 X) / 2

/-- Definitional expansion of `lambdaMax2`. -/
theorem lambdaMax2_def (X : Matrix (Fin 2) (Fin 2) ℂ) :
    lambdaMax2 X = (trace2 X + disc2 X) / 2 := by
  rfl

/-- Lexicographically smaller eigenvalue `(τ - Δ) / 2` of a $2 \times 2$ complex matrix. -/
noncomputable def lambdaMin2 (X : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (trace2 X - disc2 X) / 2

/-- Definitional expansion of `lambdaMin2`. -/
theorem lambdaMin2_def (X : Matrix (Fin 2) (Fin 2) ℂ) :
    lambdaMin2 X = (trace2 X - disc2 X) / 2 := by
  rfl

private lemma charpoly_fin2 (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X.charpoly =
      (Polynomial.X - Polynomial.C (lambdaMax2 X)) *
        (Polynomial.X - Polynomial.C (lambdaMin2 X)) := by
  have hdisc : disc2 X ^ 2 = trace2 X ^ 2 - 4 * det2 X := lexSqrt_sq _
  have hprod : lambdaMax2 X * lambdaMin2 X = det2 X := by
    simp only [lambdaMax2_def, lambdaMin2_def]
    linear_combination -hdisc / 4
  have hsum : lambdaMax2 X + lambdaMin2 X = trace2 X := by
    simp only [lambdaMax2_def, lambdaMin2_def]
    ring
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  change Polynomial.X ^ 2 - Polynomial.C (trace2 X) * Polynomial.X + Polynomial.C (det2 X) = _
  rw [← hsum, ← hprod]
  simp only [map_add, map_mul]
  ring

private lemma lexLe_lambdaMin2_lambdaMax2 (X : Matrix (Fin 2) (Fin 2) ℂ) :
    lexLe (lambdaMin2 X) (lambdaMax2 X) := by
  have h0 : lexLe 0 (disc2 X) := lexLe_zero_lexSqrt _
  have hadd := lexLe_add h0 h0
  rw [zero_add] at hadd
  have hshift := lexLe_add (lexLe_refl (trace2 X - disc2 X)) hadd
  have h1 : trace2 X - disc2 X + 0 = 2 * lambdaMin2 X := by
    simp only [lambdaMin2_def]; ring
  have h2 : trace2 X - disc2 X + (disc2 X + disc2 X) = 2 * lambdaMax2 X := by
    simp only [lambdaMax2_def]; ring
  rw [h1, h2, lexLe_iff] at hshift
  rw [lexLe_iff]
  simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero, add_zero] at hshift
  rcases hshift with hlt | ⟨heq, him⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, by linarith⟩

/-- For any $2 \times 2$ complex matrix `X`, `sortedEigenvalues X` is
`![lambdaMax2 X, lambdaMin2 X]`. -/
theorem sortedEigenvalues_fin2_eq (X : Matrix (Fin 2) (Fin 2) ℂ) :
    sortedEigenvalues X = ![lambdaMax2 X, lambdaMin2 X] := by
  have hroots : X.charpoly.roots = {lambdaMax2 X, lambdaMin2 X} := by
    rw [charpoly_fin2,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hlist : sortedEigenvalueList X = [lambdaMax2 X, lambdaMin2 X] := by
    refine (eq_sortedEigenvalueList_of_perm_roots X [lambdaMax2 X, lambdaMin2 X] ?_ ?_).symm
    · rw [List.pairwise_pair]
      exact lexLe_lambdaMin2_lambdaMax2 X
    · rw [hroots]
      rfl
  ext i
  fin_cases i <;> simp [hlist]

/-- Explicit trace-discriminant characterization of `SpectralWeakLe X₁ X₂` on $2 \times 2$ complex
matrices: `SpectralWeakLe X₁ X₂ ↔ lexLe (trace2 X₁) (trace2 X₂) ∧
lexLe (trace2 X₁ + disc2 X₁) (trace2 X₂ + disc2 X₂)`. -/
theorem spectralWeakLe_fin2_iff (X₁ X₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    SpectralWeakLe X₁ X₂ ↔
      lexLe (trace2 X₁) (trace2 X₂) ∧
        lexLe (trace2 X₁ + disc2 X₁) (trace2 X₂ + disc2 X₂) := by
  rw [spectralWeakLe_iff, weakMajorizes_iff]
  have hs₁ := sortedEigenvalues_fin2_eq X₁
  have hs₂ := sortedEigenvalues_fin2_eq X₂
  have h0 : Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} := by decide
  have h1 : Finset.univ.filter (· ≤ (1 : Fin 2)) = Finset.univ := by decide
  have hsum_eq (X : Matrix (Fin 2) (Fin 2) ℂ) :
      lambdaMax2 X + lambdaMin2 X = trace2 X := by
    simp only [lambdaMax2_def, lambdaMin2_def]; ring
  constructor
  · intro hw
    have hw0 := hw 0
    have hw1 := hw 1
    rw [h0, Finset.sum_singleton, Finset.sum_singleton] at hw0
    simp only [hs₁, hs₂, Matrix.cons_val_zero, lambdaMax2_def,
      lexLe_iff, Complex.div_ofNat_re, Complex.div_ofNat_im] at hw0
    rw [h1, Fin.sum_univ_two, Fin.sum_univ_two] at hw1
    simp only [hs₁, hs₂, Matrix.cons_val_zero, Matrix.cons_val_one, hsum_eq] at hw1
    refine ⟨hw1, ?_⟩
    rw [lexLe_iff]
    rcases hw0 with hlt | ⟨heq, him⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro ⟨htr, hgap⟩ k
    fin_cases k
    · change lexLe (∑ i ∈ Finset.univ.filter (· ≤ (0 : Fin 2)), sortedEigenvalues X₁ i)
        (∑ i ∈ Finset.univ.filter (· ≤ (0 : Fin 2)), sortedEigenvalues X₂ i)
      rw [h0, Finset.sum_singleton, Finset.sum_singleton]
      simp only [hs₁, hs₂, Matrix.cons_val_zero, lambdaMax2_def,
        lexLe_iff, Complex.div_ofNat_re, Complex.div_ofNat_im]
      rw [lexLe_iff] at hgap
      rcases hgap with hlt | ⟨heq, him⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, by linarith⟩
    · change lexLe (∑ i ∈ Finset.univ.filter (· ≤ (1 : Fin 2)), sortedEigenvalues X₁ i)
        (∑ i ∈ Finset.univ.filter (· ≤ (1 : Fin 2)), sortedEigenvalues X₂ i)
      rw [h1, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [hs₁, hs₂, Matrix.cons_val_zero, Matrix.cons_val_one, hsum_eq]
      exact htr

/-! ### 2. Ostrowski's Generalized Gershgorin Localization and Sum-of-Products Counterexample -/

/-- The entrywise sum-of-products disk radius
`∑ j ∈ Finset.univ.erase i, ‖A i j‖ ^ γ * ‖A j i‖ ^ (1 - γ)`. -/
noncomputable def furtatRadius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ^ γ * ‖A j i‖ ^ (1 - γ)

/-- Definitional expansion of `furtatRadius`. -/
theorem furtatRadius_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ) (i : Fin n) :
    furtatRadius A γ i = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ^ γ * ‖A j i‖ ^ (1 - γ) := by
  rfl

/-- `furtatRadius` is nonnegative for every `A`, `γ`, and `i`. -/
theorem furtatRadius_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ) (i : Fin n) :
    0 ≤ furtatRadius A γ i := by
  rw [furtatRadius_def]
  exact Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- At `γ = 1`, the entrywise sum-of-products radius `furtatRadius` coincides with
`A.ostrowskiRadius 1 i` (`A.offDiagRowSum i`). -/
@[simp]
theorem furtatRadius_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    furtatRadius A 1 i = A.ostrowskiRadius 1 i := by
  simp [furtatRadius_def, Matrix.offDiagRowSum_def]

/-- At `γ = 0`, the entrywise sum-of-products radius `furtatRadius` coincides with
`A.ostrowskiRadius 0 i` (`A.offDiagColSum i`). -/
@[simp]
theorem furtatRadius_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    furtatRadius A 0 i = A.ostrowskiRadius 0 i := by
  simp [furtatRadius_def, Matrix.offDiagColSum_def]

private lemma charpoly_fin3 (M : Matrix (Fin 3) (Fin 3) ℂ) :
    M.charpoly =
      (Polynomial.X - Polynomial.C (M 0 0)) *
        ((Polynomial.X - Polynomial.C (M 1 1)) * (Polynomial.X - Polynomial.C (M 2 2)) -
          Polynomial.C (M 1 2) * Polynomial.C (M 2 1)) -
      (-Polynomial.C (M 0 1)) *
        ((-Polynomial.C (M 1 0)) * (Polynomial.X - Polynomial.C (M 2 2)) -
          (-Polynomial.C (M 1 2)) * (-Polynomial.C (M 2 0))) +
      (-Polynomial.C (M 0 2)) *
        ((-Polynomial.C (M 1 0)) * (-Polynomial.C (M 2 1)) -
          (Polynomial.X - Polynomial.C (M 1 1)) * (-Polynomial.C (M 2 0))) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ 0 1 (by decide), Matrix.charmatrix_apply_ne _ 0 2 (by decide),
    Matrix.charmatrix_apply_ne _ 1 0 (by decide), Matrix.charmatrix_apply_ne _ 1 2 (by decide),
    Matrix.charmatrix_apply_ne _ 2 0 (by decide), Matrix.charmatrix_apply_ne _ 2 1 (by decide)]
  ring

private lemma furtatRadius_fin3_zero (M : Matrix (Fin 3) (Fin 3) ℂ) (γ : ℝ) :
    furtatRadius M γ 0 =
      ‖M 0 1‖ ^ γ * ‖M 1 0‖ ^ (1 - γ) + ‖M 0 2‖ ^ γ * ‖M 2 0‖ ^ (1 - γ) := by
  have her : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  rw [furtatRadius_def, her, Finset.sum_pair (by decide)]

private lemma furtatRadius_fin3_one (M : Matrix (Fin 3) (Fin 3) ℂ) (γ : ℝ) :
    furtatRadius M γ 1 =
      ‖M 1 0‖ ^ γ * ‖M 0 1‖ ^ (1 - γ) + ‖M 1 2‖ ^ γ * ‖M 2 1‖ ^ (1 - γ) := by
  have her : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  rw [furtatRadius_def, her, Finset.sum_pair (by decide)]

private lemma furtatRadius_fin3_two (M : Matrix (Fin 3) (Fin 3) ℂ) (γ : ℝ) :
    furtatRadius M γ 2 =
      ‖M 2 0‖ ^ γ * ‖M 0 2‖ ^ (1 - γ) + ‖M 2 1‖ ^ γ * ‖M 1 2‖ ^ (1 - γ) := by
  have her : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  rw [furtatRadius_def, her, Finset.sum_pair (by decide)]

/-- **Counterexample to the entrywise sum-of-products disk localization formula**: for the
$3 \times 3$ cyclic permutation matrix $A$ and $\gamma = 1 / 2 \in [0, 1]$, $\lambda = 1$ is an
eigenvalue (`1 ∈ A.charpoly.roots`), yet `furtatRadius A (1 / 2) i = 0` and `‖1 - A i i‖ = 1` for
every `i : Fin 3`. -/
theorem not_forall_eigenvalue_mem_furtatDisk :
    let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
    (1 / 2 : ℝ) ∈ Set.Icc 0 1 ∧
      (1 : ℂ) ∈ A.charpoly.roots ∧
      ∀ i : Fin 3, furtatRadius A (1 / 2) i = 0 ∧
        ¬ (‖(1 : ℂ) - A i i‖ ≤ furtatRadius A (1 / 2) i) := by
  intro A
  have hγ : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have hchar : A.charpoly = Polynomial.X ^ 3 - 1 := by
    rw [charpoly_fin3]
    change (Polynomial.X - Polynomial.C 0) *
        ((Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 0) -
          Polynomial.C 1 * Polynomial.C 0) -
      (-Polynomial.C 1) *
        ((-Polynomial.C 0) * (Polynomial.X - Polynomial.C 0) -
          (-Polynomial.C 1) * (-Polynomial.C 1)) +
      (-Polynomial.C 0) *
        ((-Polynomial.C 0) * (-Polynomial.C 0) -
          (Polynomial.X - Polynomial.C 0) * (-Polynomial.C 1)) = Polynomial.X ^ 3 - 1
    simp only [map_zero, map_one]
    ring
  have hmem : (1 : ℂ) ∈ A.charpoly.roots := by
    rw [hchar, Polynomial.mem_roots (by
      intro h0
      have h0' := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) h0
      simp at h0')]
    simp
  refine ⟨hγ, hmem, fun i ↦ ?_⟩
  have hrad : furtatRadius A (1 / 2) i = 0 := by
    fin_cases i
    · change furtatRadius A (1 / 2) 0 = 0
      rw [furtatRadius_fin3_zero]
      change ‖(1 : ℂ)‖ ^ (1 / 2 : ℝ) * ‖(0 : ℂ)‖ ^ (1 - 1 / 2 : ℝ) +
        ‖(0 : ℂ)‖ ^ (1 / 2 : ℝ) * ‖(1 : ℂ)‖ ^ (1 - 1 / 2 : ℝ) = 0
      norm_num [Real.zero_rpow]
    · change furtatRadius A (1 / 2) 1 = 0
      rw [furtatRadius_fin3_one]
      change ‖(0 : ℂ)‖ ^ (1 / 2 : ℝ) * ‖(1 : ℂ)‖ ^ (1 - 1 / 2 : ℝ) +
        ‖(1 : ℂ)‖ ^ (1 / 2 : ℝ) * ‖(0 : ℂ)‖ ^ (1 - 1 / 2 : ℝ) = 0
      norm_num [Real.zero_rpow]
    · change furtatRadius A (1 / 2) 2 = 0
      rw [furtatRadius_fin3_two]
      change ‖(1 : ℂ)‖ ^ (1 / 2 : ℝ) * ‖(0 : ℂ)‖ ^ (1 - 1 / 2 : ℝ) +
        ‖(0 : ℂ)‖ ^ (1 / 2 : ℝ) * ‖(1 : ℂ)‖ ^ (1 - 1 / 2 : ℝ) = 0
      norm_num [Real.zero_rpow]
  have hdiag : A i i = 0 := by fin_cases i <;> rfl
  rw [hrad, hdiag, sub_zero, norm_one]
  exact ⟨rfl, not_le.mpr zero_lt_one⟩

/-- **Ostrowski's Generalized Gershgorin Circle Theorem**: for every `A : Matrix (Fin n) (Fin n) ℂ`,
`γ ∈ Set.Icc 0 1`, and eigenvalue `μ ∈ A.charpoly.roots`, there exists `i : Fin n` such that
`‖μ - A i i‖ ≤ A.ostrowskiRadius γ i`. -/
theorem eigenvalue_mem_ostrowskiDisk {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1) {μ : ℂ} (hμ : μ ∈ A.charpoly.roots) :
    ∃ i : Fin n, ‖μ - A i i‖ ≤ A.ostrowskiRadius γ i := by
  have heval : A.charpoly.eval μ = 0 := Polynomial.isRoot_of_mem_roots hμ
  rw [Matrix.eval_charpoly] at heval
  obtain ⟨x, hx0, hxker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr heval
  have hAx : A *ᵥ x = μ • x := by
    ext i
    have hi := congrFun hxker i
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal,
      Pi.sub_apply, Pi.zero_apply] at hi
    exact (sub_eq_zero.mp hi).symm
  exact A.exists_norm_sub_diag_le_ostrowskiRadius_of_mulVec_eq_smul hγ hAx hx0

/-! ### 3. Generalized Gershgorin Spectral Ordering -/

/-- Descending lexicographic tie-breaking order on diagonal indices of `A`. -/
def diagCenterGe {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : Prop :=
  lexLt (A j j) (A i i) ∨ (A i i = A j j ∧ i ≤ j)

/-- Definitional expansion of `diagCenterGe`. -/
theorem diagCenterGe_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    diagCenterGe A i j = (lexLt (A j j) (A i i) ∨ (A i i = A j j ∧ i ≤ j)) := by
  rfl

/-- Characterization of `diagCenterGe`. -/
@[grind =]
theorem diagCenterGe_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {i j : Fin n} :
    diagCenterGe A i j ↔ lexLt (A j j) (A i i) ∨ (A i i = A j j ∧ i ≤ j) :=
  Iff.rfl

@[instance_reducible]
private noncomputable def decRelDiagCenterGe {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    DecidableRel (diagCenterGe A) :=
  Classical.decRel (diagCenterGe A)

private instance instIsTransDiagCenterGe {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IsTrans (Fin n) (diagCenterGe A) where
  trans _ _ _ hab hbc := by
    rcases hab with h1 | ⟨heq1, hle1⟩
    · rcases hbc with h2 | ⟨heq2, _⟩
      · exact Or.inl (lexLt_trans h2 h1)
      · exact Or.inl (heq2 ▸ h1)
    · rcases hbc with h2 | ⟨heq2, hle2⟩
      · exact Or.inl (heq1.symm ▸ h2)
      · exact Or.inr ⟨heq1.trans heq2, hle1.trans hle2⟩

private instance instAntisymmDiagCenterGe {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Std.Antisymm (diagCenterGe A) where
  antisymm _ _ hab hba := by
    rcases hab with h1 | ⟨heq1, hle1⟩
    · rcases hba with h2 | ⟨heq2, _⟩
      · exact False.elim (lexLt_asymm h1 h2)
      · exact False.elim (lexLt_irrefl _ (heq2 ▸ h1))
    · rcases hba with h2 | ⟨_, hle2⟩
      · exact False.elim (lexLt_irrefl _ (heq1 ▸ h2))
      · exact le_antisymm hle1 hle2

private instance instTotalDiagCenterGe {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Std.Total (diagCenterGe A) where
  total a b := by
    by_cases heq : A a a = A b b
    · rcases le_total a b with hle | hle
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hle⟩)
    · rcases lexLe_total (A b b) (A a a) with h1 | h2
      · exact Or.inl (Or.inl (lexLt_iff_lexLe_and_ne.mpr ⟨h1, Ne.symm heq⟩))
      · exact Or.inr (Or.inl (lexLt_iff_lexLe_and_ne.mpr ⟨h2, heq⟩))

private noncomputable def diagSortList {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : List (Fin n) :=
  @Multiset.sort (Fin n) Finset.univ.val (diagCenterGe A) (decRelDiagCenterGe A)
    (instIsTransDiagCenterGe A) (instAntisymmDiagCenterGe A) (instTotalDiagCenterGe A)

private lemma length_diagSortList {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (diagSortList A).length = n := by
  rw [diagSortList, Multiset.length_sort, Finset.card_val, Finset.card_univ, Fintype.card_fin]

/-- Permutation `σ : Equiv.Perm (Fin n)` sorting the diagonal entries `A i i` in descending
lexicographic order (`k₁ < k₂ → diagCenterGe A (σ k₁) (σ k₂)`). -/
noncomputable def diagSortPerm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun k : Fin n ↦ (diagSortList A)[k.1]'(by rw [length_diagSortList]; exact k.2))
    (by
      have hcoe : ((diagSortList A : Multiset (Fin n))) = Finset.univ.val :=
        @Multiset.sort_eq (Fin n) Finset.univ.val (diagCenterGe A) (decRelDiagCenterGe A)
          (instIsTransDiagCenterGe A) (instAntisymmDiagCenterGe A) (instTotalDiagCenterGe A)
      have hnodup : (diagSortList A).Nodup := by
        rw [← Multiset.coe_nodup, hcoe]
        exact Finset.nodup _
      refine ⟨fun a b hab ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hab), fun i ↦ ?_⟩
      have hmem : i ∈ diagSortList A := by
        rw [← Multiset.mem_coe, hcoe]
        exact Finset.mem_univ_val i
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨idx, by rwa [length_diagSortList] at hidx⟩, rfl⟩)

/-- `diagSortPerm A` orders indices strictly according to `diagCenterGe A`. -/
theorem diagSortPerm_rel_of_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {k₁ k₂ : Fin n}
    (hk : k₁ < k₂) :
    diagCenterGe A (diagSortPerm A k₁) (diagSortPerm A k₂) := by
  have hpair : (diagSortList A).Pairwise (diagCenterGe A) :=
    @Multiset.pairwise_sort (Fin n) Finset.univ.val (diagCenterGe A) (decRelDiagCenterGe A)
      (instIsTransDiagCenterGe A) (instAntisymmDiagCenterGe A) (instTotalDiagCenterGe A)
  exact List.Pairwise.rel_get_of_lt hpair
    (a := ⟨k₁.1, by rw [length_diagSortList]; exact k₁.2⟩)
    (b := ⟨k₂.1, by rw [length_diagSortList]; exact k₂.2⟩) hk

/-- `diagSortPerm A` is the unique permutation ordering `Fin n` by `diagCenterGe A`. -/
theorem eq_diagSortPerm_of_rel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (σ : Equiv.Perm (Fin n))
    (hrel : ∀ {k₁ k₂ : Fin n}, k₁ < k₂ → diagCenterGe A (σ k₁) (σ k₂)) :
    σ = diagSortPerm A := by
  by_contra hne
  have hS : (Finset.univ.filter fun k : Fin n ↦ σ k ≠ diagSortPerm A k).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
    exact hne (Equiv.ext fun k ↦ Classical.not_not.mp (hempty (Finset.mem_univ k)))
  let k := (Finset.univ.filter fun i : Fin n ↦ σ i ≠ diagSortPerm A i).min' hS
  have hk_ne : σ k ≠ diagSortPerm A k :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
  have hlt_eq : ∀ j : Fin n, j < k → σ j = diagSortPerm A j := fun j hj ↦ by
    by_contra hj_ne
    exact not_le_of_gt hj
      (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩))
  let j₁ := σ.symm (diagSortPerm A k)
  have hj₁ : k < j₁ := by
    rcases lt_trichotomy j₁ k with hlt | heq | hgt
    · have := hlt_eq j₁ hlt
      rw [Equiv.apply_symm_apply] at this
      exact absurd ((diagSortPerm A).injective this) hlt.ne'
    · have : σ j₁ = σ k := congrArg σ heq
      rw [Equiv.apply_symm_apply] at this
      exact absurd this.symm hk_ne
    · exact hgt
  let j₂ := (diagSortPerm A).symm (σ k)
  have hj₂ : k < j₂ := by
    rcases lt_trichotomy j₂ k with hlt | heq | hgt
    · have := hlt_eq j₂ hlt
      rw [Equiv.apply_symm_apply] at this
      exact absurd (σ.injective this) hlt.ne
    · have : diagSortPerm A j₂ = diagSortPerm A k := congrArg (diagSortPerm A) heq
      rw [Equiv.apply_symm_apply] at this
      exact absurd this hk_ne
    · exact hgt
  have hr₁ : diagCenterGe A (σ k) (diagSortPerm A k) := by
    have := hrel hj₁
    rwa [Equiv.apply_symm_apply] at this
  have hr₂ : diagCenterGe A (diagSortPerm A k) (σ k) := by
    have := diagSortPerm_rel_of_lt A hj₂
    rwa [Equiv.apply_symm_apply] at this
  exact hk_ne ((instAntisymmDiagCenterGe A).antisymm _ _ hr₁ hr₂)

/-- The `k`-th diagonal entry of `A` sorted in descending lexicographic order. -/
noncomputable def sortedDiagCenters {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) : ℂ :=
  A (diagSortPerm A k) (diagSortPerm A k)

/-- Definitional expansion of `sortedDiagCenters`. -/
theorem sortedDiagCenters_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    sortedDiagCenters A k = A (diagSortPerm A k) (diagSortPerm A k) := by
  rfl

/-- `sortedDiagCenters A` is antitone with respect to `lexLe`. -/
theorem sortedDiagCenters_antitone {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {k₁ k₂ : Fin n}
    (hk : k₁ ≤ k₂) :
    lexLe (sortedDiagCenters A k₂) (sortedDiagCenters A k₁) := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact lexLe_refl _
  · rw [sortedDiagCenters_def, sortedDiagCenters_def]
    rcases diagSortPerm_rel_of_lt A hlt with h1 | ⟨heq, _⟩
    · exact (lexLt_iff_lexLe_and_ne.mp h1).1
    · exact heq ▸ lexLe_refl _

private lemma furtatRadius_fin2_zero (M : Matrix (Fin 2) (Fin 2) ℂ) (γ : ℝ) :
    furtatRadius M γ 0 = ‖M 0 1‖ ^ γ * ‖M 1 0‖ ^ (1 - γ) := by
  have her : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [furtatRadius_def, her, Finset.sum_singleton]

private lemma furtatRadius_fin2_one (M : Matrix (Fin 2) (Fin 2) ℂ) (γ : ℝ) :
    furtatRadius M γ 1 = ‖M 1 0‖ ^ γ * ‖M 0 1‖ ^ (1 - γ) := by
  have her : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [furtatRadius_def, her, Finset.sum_singleton]

private lemma ostrowskiRadius_fin2_zero (M : Matrix (Fin 2) (Fin 2) ℂ) (γ : ℝ) :
    M.ostrowskiRadius γ 0 = ‖M 0 1‖ ^ γ * ‖M 1 0‖ ^ (1 - γ) := by
  have her : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [Matrix.ostrowskiRadius_def, Matrix.offDiagRowSum_def, Matrix.offDiagColSum_def,
    her, Finset.sum_singleton, Finset.sum_singleton]

private lemma ostrowskiRadius_fin2_one (M : Matrix (Fin 2) (Fin 2) ℂ) (γ : ℝ) :
    M.ostrowskiRadius γ 1 = ‖M 1 0‖ ^ γ * ‖M 0 1‖ ^ (1 - γ) := by
  have her : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [Matrix.ostrowskiRadius_def, Matrix.offDiagRowSum_def, Matrix.offDiagColSum_def,
    her, Finset.sum_singleton, Finset.sum_singleton]

private lemma sortedEigenvalues_fin3_of_charpoly (M : Matrix (Fin 3) (Fin 3) ℂ) (r₁ r₂ r₃ : ℂ)
    (hchar : M.charpoly =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃))
    (h₁₂ : lexLe r₂ r₁) (h₂₃ : lexLe r₃ r₂) :
    sortedEigenvalues M = ![r₁, r₂, r₃] := by
  have hroots : M.charpoly.roots = {r₁, r₂, r₃} := by
    rw [hchar,
      Polynomial.roots_mul (mul_ne_zero
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _))]
    simp only [Polynomial.roots_X_sub_C]
    rfl
  have hlist : sortedEigenvalueList M = [r₁, r₂, r₃] := by
    refine (eq_sortedEigenvalueList_of_perm_roots M [r₁, r₂, r₃] ?_ ?_).symm
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
      exact ⟨⟨h₁₂, lexLe_trans h₂₃ h₁₂⟩, h₂₃, fun _ h ↦ h.elim⟩
    · rw [hroots]
      rfl
  ext i
  fin_cases i <;> simp [hlist]

/-- **$2 \times 2$ counterexample to indexwise eigenvalue dominance under strict real-part
matching-index disk separation**: for $A = \begin{pmatrix} 8 & 8 \\ -2 & 0 \end{pmatrix}$,
$B = \begin{pmatrix} 17 & 0 \\ 0 & 3 \end{pmatrix}$, and $\gamma = 1 \in [0, 1]$, strict real-part
matching-index separation `(sortedDiagCenters A k).re + furtatRadius A 1 (diagSortPerm A k) <
(sortedDiagCenters B k).re - furtatRadius B 1 (diagSortPerm B k)` (namely `16 < 17` and `2 < 3`)
and `lexLe (sortedDiagCenters A k + A.ostrowskiRadius 1 (diagSortPerm A k))
(sortedDiagCenters B k - B.ostrowskiRadius 1 (diagSortPerm B k))` hold for every `k : Fin 2`,
yet `sortedEigenvalues A = ![4, 4]` and `sortedEigenvalues B = ![17, 3]`, so
`lexLe (sortedEigenvalues A 1) (sortedEigenvalues B 1)` fails (`4 > 3`). -/
theorem not_forall_eigenvalue_lexLe_of_unseparated_ostrowskiDisks :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![8, 8], ![-2, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![17, 0], ![0, 3]]
    (1 : ℝ) ∈ Set.Icc 0 1 ∧
      (∀ k : Fin 2,
        (sortedDiagCenters A k).re + furtatRadius A 1 (diagSortPerm A k) <
          (sortedDiagCenters B k).re - furtatRadius B 1 (diagSortPerm B k)) ∧
      (∀ k : Fin 2,
        lexLe (sortedDiagCenters A k + A.ostrowskiRadius 1 (diagSortPerm A k))
          (sortedDiagCenters B k - B.ostrowskiRadius 1 (diagSortPerm B k))) ∧
      sortedEigenvalues A = ![4, 4] ∧
      sortedEigenvalues B = ![17, 3] ∧
      ¬ lexLe (sortedEigenvalues A 1) (sortedEigenvalues B 1) := by
  intro A B
  have hγ : (1 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have hpermA : diagSortPerm A = 1 :=
    (eq_diagSortPerm_of_rel A 1 fun {k₁ k₂} hk ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> simp at hk
      rw [diagCenterGe_iff]
      exact Or.inl (lexLt_of_re_lt (by change (0 : ℂ).re < (8 : ℂ).re; norm_num))).symm
  have hpermB : diagSortPerm B = 1 :=
    (eq_diagSortPerm_of_rel B 1 fun {k₁ k₂} hk ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> simp at hk
      rw [diagCenterGe_iff]
      exact Or.inl (lexLt_of_re_lt (by change (3 : ℂ).re < (17 : ℂ).re; norm_num))).symm
  have hsep_re : ∀ k : Fin 2,
      (sortedDiagCenters A k).re + furtatRadius A 1 (diagSortPerm A k) <
        (sortedDiagCenters B k).re - furtatRadius B 1 (diagSortPerm B k) := by
    intro k
    fin_cases k
    · change (sortedDiagCenters A 0).re + furtatRadius A 1 (diagSortPerm A 0) <
        (sortedDiagCenters B 0).re - furtatRadius B 1 (diagSortPerm B 0)
      rw [sortedDiagCenters_def, sortedDiagCenters_def, hpermA, hpermB]
      change (A 0 0).re + furtatRadius A 1 0 < (B 0 0).re - furtatRadius B 1 0
      rw [furtatRadius_fin2_zero, furtatRadius_fin2_zero]
      change (8 : ℂ).re + ‖(8 : ℂ)‖ ^ (1 : ℝ) * ‖(-2 : ℂ)‖ ^ (1 - 1 : ℝ) <
        (17 : ℂ).re - ‖(0 : ℂ)‖ ^ (1 : ℝ) * ‖(0 : ℂ)‖ ^ (1 - 1 : ℝ)
      norm_num
    · change (sortedDiagCenters A 1).re + furtatRadius A 1 (diagSortPerm A 1) <
        (sortedDiagCenters B 1).re - furtatRadius B 1 (diagSortPerm B 1)
      rw [sortedDiagCenters_def, sortedDiagCenters_def, hpermA, hpermB]
      change (A 1 1).re + furtatRadius A 1 1 < (B 1 1).re - furtatRadius B 1 1
      rw [furtatRadius_fin2_one, furtatRadius_fin2_one]
      change (0 : ℂ).re + ‖(-2 : ℂ)‖ ^ (1 : ℝ) * ‖(8 : ℂ)‖ ^ (1 - 1 : ℝ) <
        (3 : ℂ).re - ‖(0 : ℂ)‖ ^ (1 : ℝ) * ‖(0 : ℂ)‖ ^ (1 - 1 : ℝ)
      norm_num
  have hsep_lex : ∀ k : Fin 2,
      lexLe (sortedDiagCenters A k + A.ostrowskiRadius 1 (diagSortPerm A k))
        (sortedDiagCenters B k - B.ostrowskiRadius 1 (diagSortPerm B k)) := fun k ↦ by
    apply lexLe_of_re_lt
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, ← furtatRadius_one]
    exact hsep_re k
  have hsA : sortedEigenvalues A = ![4, 4] := by
    rw [sortedEigenvalues_fin2_eq]
    have htr : trace2 A = 8 := by
      rw [trace2_def]; change (8 : ℂ) + 0 = 8; norm_num
    have hdet : det2 A = 16 := by
      rw [det2_def]; change (8 : ℂ) * 0 - 8 * (-2) = 16; norm_num
    have hdisc : disc2 A = 0 := by
      rw [disc2_def, htr, hdet]
      have h0 : (8 : ℂ) ^ 2 - 4 * 16 = 0 := by norm_num
      rw [h0]
      exact (eq_lexSqrt_of_sq_eq (w := 0) (by norm_num) (lexLe_refl 0)).symm
    have hmax : lambdaMax2 A = 4 := by rw [lambdaMax2_def, htr, hdisc]; norm_num
    have hmin : lambdaMin2 A = 4 := by rw [lambdaMin2_def, htr, hdisc]; norm_num
    rw [hmax, hmin]
  have hsB : sortedEigenvalues B = ![17, 3] := by
    rw [sortedEigenvalues_fin2_eq]
    have htr : trace2 B = 20 := by
      rw [trace2_def]; change (17 : ℂ) + 3 = 20; norm_num
    have hdet : det2 B = 51 := by
      rw [det2_def]; change (17 : ℂ) * 3 - 0 * 0 = 51; norm_num
    have hdisc : disc2 B = 14 := by
      rw [disc2_def, htr, hdet]
      exact (eq_lexSqrt_of_sq_eq (w := 14) (by norm_num)
        (lexLe_of_re_lt (by norm_num))).symm
    have hmax : lambdaMax2 B = 17 := by rw [lambdaMax2_def, htr, hdisc]; norm_num
    have hmin : lambdaMin2 B = 3 := by rw [lambdaMin2_def, htr, hdisc]; norm_num
    rw [hmax, hmin]
  refine ⟨hγ, hsep_re, hsep_lex, hsA, hsB, ?_⟩
  rw [hsA, hsB, not_lexLe_iff]
  exact lexLt_of_re_lt (by simp; norm_num)

/-- **$3 \times 3$ counterexample to weak majorization under strict real-part matching-index disk
separation**: for $A = \begin{pmatrix} 10 & 8 & 0 \\ -2 & 2 & 0 \\ 0 & 0 & -500 \end{pmatrix}$,
$B = \begin{pmatrix} 20 & 0 & 0 \\ 0 & 6 & 1 \\ 0 & -441 & -36 \end{pmatrix}$, and
$\gamma = 1 \in [0, 1]$, strict real-part matching-index separation (`18 < 20`, `4 < 5`,
`-500 < -477`) and `lexLe` separation hold for every `k : Fin 3`, yet
`sortedEigenvalues A = ![6, 6, -500]` and `sortedEigenvalues B = ![20, -15, -15]`, refuting both
`lexLe (sortedEigenvalues A 1) (sortedEigenvalues B 1)` and `SpectralWeakLe A B`. -/
theorem not_spectralWeakLe_of_unseparated_ostrowskiDisks :
    let A : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![10, 8, 0], ![-2, 2, 0], ![0, 0, -500]]
    let B : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![20, 0, 0], ![0, 6, 1], ![0, -441, -36]]
    (1 : ℝ) ∈ Set.Icc 0 1 ∧
      (∀ k : Fin 3,
        (sortedDiagCenters A k).re + furtatRadius A 1 (diagSortPerm A k) <
          (sortedDiagCenters B k).re - furtatRadius B 1 (diagSortPerm B k)) ∧
      (∀ k : Fin 3,
        lexLe (sortedDiagCenters A k + A.ostrowskiRadius 1 (diagSortPerm A k))
          (sortedDiagCenters B k - B.ostrowskiRadius 1 (diagSortPerm B k))) ∧
      sortedEigenvalues A = ![6, 6, -500] ∧
      sortedEigenvalues B = ![20, -15, -15] ∧
      ¬ lexLe (sortedEigenvalues A 1) (sortedEigenvalues B 1) ∧
      ¬ SpectralWeakLe A B := by
  intro A B
  have hγ : (1 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have hpermA : diagSortPerm A = 1 :=
    (eq_diagSortPerm_of_rel A 1 fun {k₁ k₂} hk ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> simp at hk
      · rw [diagCenterGe_iff]
        exact Or.inl (lexLt_of_re_lt (by change (2 : ℂ).re < (10 : ℂ).re; norm_num))
      · rw [diagCenterGe_iff]
        exact Or.inl (lexLt_of_re_lt (by change (-500 : ℂ).re < (10 : ℂ).re; norm_num))
      · rw [diagCenterGe_iff]
        exact Or.inl (lexLt_of_re_lt (by change (-500 : ℂ).re < (2 : ℂ).re; norm_num))).symm
  have hpermB : diagSortPerm B = 1 :=
    (eq_diagSortPerm_of_rel B 1 fun {k₁ k₂} hk ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> simp at hk
      · rw [diagCenterGe_iff]
        exact Or.inl (lexLt_of_re_lt (by change (6 : ℂ).re < (20 : ℂ).re; norm_num))
      · rw [diagCenterGe_iff]
        exact Or.inl (lexLt_of_re_lt (by change (-36 : ℂ).re < (20 : ℂ).re; norm_num))
      · rw [diagCenterGe_iff]
        exact Or.inl (lexLt_of_re_lt (by change (-36 : ℂ).re < (6 : ℂ).re; norm_num))).symm
  have hsep_re : ∀ k : Fin 3,
      (sortedDiagCenters A k).re + furtatRadius A 1 (diagSortPerm A k) <
        (sortedDiagCenters B k).re - furtatRadius B 1 (diagSortPerm B k) := by
    intro k
    fin_cases k
    · change (sortedDiagCenters A 0).re + furtatRadius A 1 (diagSortPerm A 0) <
        (sortedDiagCenters B 0).re - furtatRadius B 1 (diagSortPerm B 0)
      rw [sortedDiagCenters_def, sortedDiagCenters_def, hpermA, hpermB]
      change (A 0 0).re + furtatRadius A 1 0 < (B 0 0).re - furtatRadius B 1 0
      rw [furtatRadius_fin3_zero, furtatRadius_fin3_zero]
      change (10 : ℂ).re + (‖(8 : ℂ)‖ ^ (1 : ℝ) * ‖(-2 : ℂ)‖ ^ (1 - 1 : ℝ) +
          ‖(0 : ℂ)‖ ^ (1 : ℝ) * ‖(0 : ℂ)‖ ^ (1 - 1 : ℝ)) <
        (20 : ℂ).re - (‖(0 : ℂ)‖ ^ (1 : ℝ) * ‖(0 : ℂ)‖ ^ (1 - 1 : ℝ) +
          ‖(0 : ℂ)‖ ^ (1 : ℝ) * ‖(0 : ℂ)‖ ^ (1 - 1 : ℝ))
      norm_num
    · change (sortedDiagCenters A 1).re + furtatRadius A 1 (diagSortPerm A 1) <
        (sortedDiagCenters B 1).re - furtatRadius B 1 (diagSortPerm B 1)
      rw [sortedDiagCenters_def, sortedDiagCenters_def, hpermA, hpermB]
      change (A 1 1).re + furtatRadius A 1 1 < (B 1 1).re - furtatRadius B 1 1
      rw [furtatRadius_fin3_one, furtatRadius_fin3_one]
      change (2 : ℂ).re + (‖(-2 : ℂ)‖ ^ (1 : ℝ) * ‖(8 : ℂ)‖ ^ (1 - 1 : ℝ) +
          ‖(0 : ℂ)‖ ^ (1 : ℝ) * ‖(0 : ℂ)‖ ^ (1 - 1 : ℝ)) <
        (6 : ℂ).re - (‖(0 : ℂ)‖ ^ (1 : ℝ) * ‖(0 : ℂ)‖ ^ (1 - 1 : ℝ) +
          ‖(1 : ℂ)‖ ^ (1 : ℝ) * ‖(-441 : ℂ)‖ ^ (1 - 1 : ℝ))
      norm_num
    · change (sortedDiagCenters A 2).re + furtatRadius A 1 (diagSortPerm A 2) <
        (sortedDiagCenters B 2).re - furtatRadius B 1 (diagSortPerm B 2)
      rw [sortedDiagCenters_def, sortedDiagCenters_def, hpermA, hpermB]
      change (A 2 2).re + furtatRadius A 1 2 < (B 2 2).re - furtatRadius B 1 2
      rw [furtatRadius_fin3_two, furtatRadius_fin3_two]
      change (-500 : ℂ).re + (‖(0 : ℂ)‖ ^ (1 : ℝ) * ‖(0 : ℂ)‖ ^ (1 - 1 : ℝ) +
          ‖(0 : ℂ)‖ ^ (1 : ℝ) * ‖(0 : ℂ)‖ ^ (1 - 1 : ℝ)) <
        (-36 : ℂ).re - (‖(0 : ℂ)‖ ^ (1 : ℝ) * ‖(0 : ℂ)‖ ^ (1 - 1 : ℝ) +
          ‖(-441 : ℂ)‖ ^ (1 : ℝ) * ‖(1 : ℂ)‖ ^ (1 - 1 : ℝ))
      norm_num
  have hsep_lex : ∀ k : Fin 3,
      lexLe (sortedDiagCenters A k + A.ostrowskiRadius 1 (diagSortPerm A k))
        (sortedDiagCenters B k - B.ostrowskiRadius 1 (diagSortPerm B k)) := fun k ↦ by
    apply lexLe_of_re_lt
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, ← furtatRadius_one]
    exact hsep_re k
  have hcharA : A.charpoly =
      (Polynomial.X - Polynomial.C 6) * (Polynomial.X - Polynomial.C 6) *
        (Polynomial.X - Polynomial.C (-500)) := by
    rw [charpoly_fin3]
    change (Polynomial.X - Polynomial.C 10) *
        ((Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C (-500)) -
          Polynomial.C 0 * Polynomial.C 0) -
      (-Polynomial.C 8) *
        ((-Polynomial.C (-2)) * (Polynomial.X - Polynomial.C (-500)) -
          (-Polynomial.C 0) * (-Polynomial.C 0)) +
      (-Polynomial.C 0) *
        ((-Polynomial.C (-2)) * (-Polynomial.C 0) -
          (Polynomial.X - Polynomial.C 2) * (-Polynomial.C 0)) =
      (Polynomial.X - Polynomial.C 6) * (Polynomial.X - Polynomial.C 6) *
        (Polynomial.X - Polynomial.C (-500))
    simp only [map_zero, map_neg, map_ofNat]
    ring
  have hsA : sortedEigenvalues A = ![6, 6, -500] :=
    sortedEigenvalues_fin3_of_charpoly A 6 6 (-500) hcharA
      (lexLe_refl 6) (lexLe_of_re_lt (by norm_num))
  have hcharB : B.charpoly =
      (Polynomial.X - Polynomial.C 20) * (Polynomial.X - Polynomial.C (-15)) *
        (Polynomial.X - Polynomial.C (-15)) := by
    rw [charpoly_fin3]
    change (Polynomial.X - Polynomial.C 20) *
        ((Polynomial.X - Polynomial.C 6) * (Polynomial.X - Polynomial.C (-36)) -
          Polynomial.C 1 * Polynomial.C (-441)) -
      (-Polynomial.C 0) *
        ((-Polynomial.C 0) * (Polynomial.X - Polynomial.C (-36)) -
          (-Polynomial.C 1) * (-Polynomial.C 0)) +
      (-Polynomial.C 0) *
        ((-Polynomial.C 0) * (-Polynomial.C (-441)) -
          (Polynomial.X - Polynomial.C 6) * (-Polynomial.C 0)) =
      (Polynomial.X - Polynomial.C 20) * (Polynomial.X - Polynomial.C (-15)) *
        (Polynomial.X - Polynomial.C (-15))
    simp only [map_zero, map_one, map_neg, map_ofNat]
    ring
  have hsB : sortedEigenvalues B = ![20, -15, -15] :=
    sortedEigenvalues_fin3_of_charpoly B 20 (-15) (-15) hcharB
      (lexLe_of_re_lt (by norm_num)) (lexLe_refl (-15))
  refine ⟨hγ, hsep_re, hsep_lex, hsA, hsB, ?_, ?_⟩
  · rw [hsA, hsB, not_lexLe_iff]
    exact lexLt_of_re_lt (by simp; norm_num)
  · intro hw
    rw [spectralWeakLe_iff, weakMajorizes_iff] at hw
    have hw1 := hw 1
    have hset1 : Finset.univ.filter (· ≤ (1 : Fin 3)) = {0, 1} := by decide
    rw [hset1, Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at hw1
    have hre := re_le_of_lexLe hw1
    simp only [hsA, hsB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.add_re, Complex.re_ofNat, Complex.neg_re] at hre
    norm_num at hre

private lemma lexLe_ostrowski_right_of_mem_disk {c μ : ℂ} {r : ℝ} (h : ‖μ - c‖ ≤ r) :
    lexLe μ (c + (r : ℂ)) := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans h
  have hre : μ.re - c.re ≤ r := by
    have h1 : |μ.re - c.re| ≤ ‖μ - c‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (μ - c)
    exact (le_abs_self _).trans (h1.trans h)
  rw [lexLe_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
  rcases lt_or_eq_of_le (by linarith : μ.re ≤ c.re + r) with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    have him0 : μ.im - c.im = 0 := by
      have hre_eq : μ.re - c.re = r := by linarith
      have hnorm : (μ.re - c.re) ^ 2 + (μ.im - c.im) ^ 2 ≤ r ^ 2 := by
        have hsq : ‖μ - c‖ ^ 2 ≤ r ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr0]; exact h)
        rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq,
          Complex.sub_re, Complex.sub_im] at hsq
      have him_sq : (μ.im - c.im) ^ 2 ≤ 0 := by
        have hre_sq : (μ.re - c.re) ^ 2 = r ^ 2 := by rw [hre_eq]
        linarith
      exact sq_eq_zero_iff.mp (le_antisymm him_sq (sq_nonneg _))
    linarith

private lemma ostrowski_left_lexLe_of_mem_disk {c μ : ℂ} {r : ℝ} (h : ‖μ - c‖ ≤ r) :
    lexLe (c - (r : ℂ)) μ := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans h
  have hre : c.re - μ.re ≤ r := by
    have h1 : |c.re - μ.re| ≤ ‖μ - c‖ := by
      rw [← abs_neg, neg_sub]
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (μ - c)
    exact (le_abs_self _).trans (h1.trans h)
  rw [lexLe_iff]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  rcases lt_or_eq_of_le (by linarith : c.re - r ≤ μ.re) with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    have him0 : μ.im - c.im = 0 := by
      have hsq_eq : (μ.re - c.re) ^ 2 = r ^ 2 := by
        have : μ.re - c.re = -r := by linarith
        rw [this]; ring
      have hnorm : (μ.re - c.re) ^ 2 + (μ.im - c.im) ^ 2 ≤ r ^ 2 := by
        have hsq : ‖μ - c‖ ^ 2 ≤ r ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hr0]; exact h)
        rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq,
          Complex.sub_re, Complex.sub_im] at hsq
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    linarith

/-- **Repaired Generalized Gershgorin Spectral Ordering**:
if `γ ∈ Set.Icc 0 1` and every Ostrowski disk of `A` lies lexicographically to the left of every
Ostrowski disk of `B`, i.e., for all `i j : Fin n`,
`lexLe (A i i + A.ostrowskiRadius γ i) (B j j - B.ostrowskiRadius γ j)`,
then `lexLe (sortedEigenvalues A k) (sortedEigenvalues B k)` for every `k : Fin n`, and
consequently `SpectralWeakLe A B`. -/
theorem spectralWeakLe_of_ostrowskiDisk_global_sep {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1)
    (hsep : ∀ i j : Fin n,
      lexLe (A i i + A.ostrowskiRadius γ i) (B j j - B.ostrowskiRadius γ j)) :
    (∀ k : Fin n, lexLe (sortedEigenvalues A k) (sortedEigenvalues B k)) ∧
      SpectralWeakLe A B := by
  have hpoint : ∀ k : Fin n, lexLe (sortedEigenvalues A k) (sortedEigenvalues B k) := fun k ↦ by
    obtain ⟨i, hi⟩ := eigenvalue_mem_ostrowskiDisk A hγ (sortedEigenvalues_mem_roots A k)
    obtain ⟨j, hj⟩ := eigenvalue_mem_ostrowskiDisk B hγ (sortedEigenvalues_mem_roots B k)
    exact lexLe_trans (lexLe_ostrowski_right_of_mem_disk hi)
      (lexLe_trans (hsep i j) (ostrowski_left_lexLe_of_mem_disk hj))
  exact ⟨hpoint, spectralWeakLe_iff.mpr (weakMajorizes_of_forall_lexLe hpoint)⟩

/-- **Generalized Gershgorin Spectral Ordering under Literal Imaginary Tie-Breaker**:
if `γ ∈ Set.Icc 0 1` and every pair of indices `i, j : Fin n` satisfies either strict real-part
separation `(A i i).re + A.ostrowskiRadius γ i < (B j j).re - B.ostrowskiRadius γ j` or real-part
equality together with `(A i i).im + A.ostrowskiRadius γ i ≤ (B j j).im - B.ostrowskiRadius γ j`,
then `lexLe (sortedEigenvalues A k) (sortedEigenvalues B k)` for every `k : Fin n`, and
consequently `SpectralWeakLe A B`. -/
theorem spectralWeakLe_of_ostrowskiDisk_paper_sep {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1)
    (hsep : ∀ i j : Fin n,
      (A i i).re + A.ostrowskiRadius γ i < (B j j).re - B.ostrowskiRadius γ j ∨
        ((A i i).re + A.ostrowskiRadius γ i = (B j j).re - B.ostrowskiRadius γ j ∧
          (A i i).im + A.ostrowskiRadius γ i ≤ (B j j).im - B.ostrowskiRadius γ j)) :
    (∀ k : Fin n, lexLe (sortedEigenvalues A k) (sortedEigenvalues B k)) ∧
      SpectralWeakLe A B := by
  refine spectralWeakLe_of_ostrowskiDisk_global_sep A B hγ fun i j ↦ ?_
  have hrA : 0 ≤ A.ostrowskiRadius γ i := A.ostrowskiRadius_nonneg γ i
  have hrB : 0 ≤ B.ostrowskiRadius γ j := B.ostrowskiRadius_nonneg γ j
  rw [lexLe_iff]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.add_im, Complex.sub_im, Complex.ofReal_im, add_zero, sub_zero]
  rcases hsep i j with hlt | ⟨heq, him⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, by linarith⟩

/-- Concrete non-diagonal $2 \times 2$ complex witness jointly satisfying all hypotheses of
`spectralWeakLe_of_ostrowskiDisk_global_sep` at `γ = 1 / 2` and concluding `SpectralWeakLe A B`. -/
theorem ostrowskiDisk_global_sep_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![Complex.I, Complex.I], ![4, -2]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![6, 1], ![4 * Complex.I, 5 - Complex.I]]
    (1 / 2 : ℝ) ∈ Set.Icc 0 1 ∧
      (∀ i j : Fin 2,
        lexLe (A i i + A.ostrowskiRadius (1 / 2) i) (B j j - B.ostrowskiRadius (1 / 2) j)) ∧
      (∀ k : Fin 2, lexLe (sortedEigenvalues A k) (sortedEigenvalues B k)) ∧
      SpectralWeakLe A B := by
  intro A B
  have hγ : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have hrad_four : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hradA : ∀ i : Fin 2, A.ostrowskiRadius (1 / 2) i = 2 := by
    intro i
    fin_cases i
    · change A.ostrowskiRadius (1 / 2) 0 = 2
      rw [ostrowskiRadius_fin2_zero]
      change ‖Complex.I‖ ^ (1 / 2 : ℝ) * ‖(4 : ℂ)‖ ^ (1 - 1 / 2 : ℝ) = 2
      rw [Complex.norm_I, Complex.norm_ofNat]
      norm_num [hrad_four]
    · change A.ostrowskiRadius (1 / 2) 1 = 2
      rw [ostrowskiRadius_fin2_one]
      change ‖(4 : ℂ)‖ ^ (1 / 2 : ℝ) * ‖Complex.I‖ ^ (1 - 1 / 2 : ℝ) = 2
      rw [Complex.norm_ofNat, Complex.norm_I]
      norm_num [hrad_four]
  have hradB : ∀ j : Fin 2, B.ostrowskiRadius (1 / 2) j = 2 := by
    intro j
    fin_cases j
    · change B.ostrowskiRadius (1 / 2) 0 = 2
      rw [ostrowskiRadius_fin2_zero]
      change ‖(1 : ℂ)‖ ^ (1 / 2 : ℝ) * ‖(4 : ℂ) * Complex.I‖ ^ (1 - 1 / 2 : ℝ) = 2
      rw [norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      norm_num [hrad_four]
    · change B.ostrowskiRadius (1 / 2) 1 = 2
      rw [ostrowskiRadius_fin2_one]
      change ‖(4 : ℂ) * Complex.I‖ ^ (1 / 2 : ℝ) * ‖(1 : ℂ)‖ ^ (1 - 1 / 2 : ℝ) = 2
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, norm_one]
      norm_num [hrad_four]
  have hsep : ∀ i j : Fin 2,
      lexLe (A i i + A.ostrowskiRadius (1 / 2) i) (B j j - B.ostrowskiRadius (1 / 2) j) := by
    intro i j
    rw [hradA i, hradB j]
    fin_cases i <;> fin_cases j <;>
      exact lexLe_of_re_lt (by simp [A, B]; norm_num)
  obtain ⟨hpoint, hweak⟩ := spectralWeakLe_of_ostrowskiDisk_global_sep A B hγ hsep
  exact ⟨hγ, hsep, hpoint, hweak⟩


/-- **Pairwise-Disjoint Generalized Gershgorin Spectral Ordering (matching-index repair)**:
if `γ ∈ Set.Icc 0 1`, the closed Ostrowski disks of `A` are pairwise disjoint, the closed
Ostrowski disks of `B` are pairwise disjoint, and the sorted-center matching-index disk separation
`lexLe (sortedDiagCenters A k + A.ostrowskiRadius γ (diagSortPerm A k))
(sortedDiagCenters B k - B.ostrowskiRadius γ (diagSortPerm B k))` holds for every `k : Fin n`,
then `lexLe (sortedEigenvalues A k) (sortedEigenvalues B k)` for every `k : Fin n`, and
consequently `SpectralWeakLe A B`. Unlike `spectralWeakLe_of_ostrowskiDisk_global_sep`, this
repair allows interleaved spectra between `A` and `B`. -/
theorem spectralWeakLe_of_ostrowskiDisk_disjoint_matching_sep {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1)
    (hdisjA : ∀ i j : Fin n, i ≠ j →
      A.ostrowskiRadius γ i + A.ostrowskiRadius γ j < ‖A i i - A j j‖)
    (hdisjB : ∀ i j : Fin n, i ≠ j →
      B.ostrowskiRadius γ i + B.ostrowskiRadius γ j < ‖B i i - B j j‖)
    (hsep : ∀ k : Fin n,
      lexLe (sortedDiagCenters A k + A.ostrowskiRadius γ (diagSortPerm A k))
        (sortedDiagCenters B k - B.ostrowskiRadius γ (diagSortPerm B k))) :
    (∀ k : Fin n, lexLe (sortedEigenvalues A k) (sortedEigenvalues B k)) ∧
      SpectralWeakLe A B := by
  obtain ⟨α, hα_ball, hα_roots⟩ :=
    multiset_roots_eq_map_of_pairwise_disjoint_ostrowskiDisk A hγ hdisjA
  obtain ⟨β, hβ_ball, hβ_roots⟩ :=
    multiset_roots_eq_map_of_pairwise_disjoint_ostrowskiDisk B hγ hdisjB
  let a : Fin n → ℂ := fun k ↦ α (diagSortPerm A k)
  let b : Fin n → ℂ := fun k ↦ β (diagSortPerm B k)
  have ha_roots : Multiset.map a Finset.univ.val = A.charpoly.roots := by
    rw [← hα_roots]
    change Multiset.map (α ∘ diagSortPerm A) Finset.univ.val = Multiset.map α Finset.univ.val
    rw [← Multiset.map_map,
      show Multiset.map (diagSortPerm A) Finset.univ.val = Finset.univ.val from
        congrArg Finset.val (Finset.map_univ_equiv (diagSortPerm A))]
  have hb_roots : Multiset.map b Finset.univ.val = B.charpoly.roots := by
    rw [← hβ_roots]
    change Multiset.map (β ∘ diagSortPerm B) Finset.univ.val = Multiset.map β Finset.univ.val
    rw [← Multiset.map_map,
      show Multiset.map (diagSortPerm B) Finset.univ.val = Finset.univ.val from
        congrArg Finset.val (Finset.map_univ_equiv (diagSortPerm B))]
  have hle : ∀ k : Fin n, lexLe (a k) (b k) := fun k ↦ by
    have h1 : lexLe (a k) (sortedDiagCenters A k + A.ostrowskiRadius γ (diagSortPerm A k)) :=
      lexLe_ostrowski_right_of_mem_disk (hα_ball (diagSortPerm A k))
    have h2 : lexLe (sortedDiagCenters B k - B.ostrowskiRadius γ (diagSortPerm B k)) (b k) :=
      ostrowski_left_lexLe_of_mem_disk (hβ_ball (diagSortPerm B k))
    exact lexLe_trans h1 (lexLe_trans (hsep k) h2)
  have hpoint := forall_sortedEigenvalues_lexLe_of_multiset_map_lexLe ha_roots hb_roots hle
  exact ⟨hpoint, spectralWeakLe_iff.mpr (weakMajorizes_of_forall_lexLe hpoint)⟩

/-- **Pairwise-Disjoint Generalized Gershgorin Spectral Ordering under Literal Imaginary
Tie-Breaker**: if `γ ∈ Set.Icc 0 1`, the Ostrowski disks of `A` and of `B` are each pairwise
disjoint, and every matching sorted-center index `k : Fin n` satisfies either strict real-part
separation `(sortedDiagCenters A k).re + A.ostrowskiRadius γ (diagSortPerm A k) <
(sortedDiagCenters B k).re - B.ostrowskiRadius γ (diagSortPerm B k)` or real-part equality
together with `(sortedDiagCenters A k).im + A.ostrowskiRadius γ (diagSortPerm A k) ≤
(sortedDiagCenters B k).im - B.ostrowskiRadius γ (diagSortPerm B k)`, then
`lexLe (sortedEigenvalues A k) (sortedEigenvalues B k)` for every `k : Fin n`, and consequently
`SpectralWeakLe A B`. -/
theorem spectralWeakLe_of_ostrowskiDisk_disjoint_paper_sep {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) {γ : ℝ} (hγ : γ ∈ Set.Icc 0 1)
    (hdisjA : ∀ i j : Fin n, i ≠ j →
      A.ostrowskiRadius γ i + A.ostrowskiRadius γ j < ‖A i i - A j j‖)
    (hdisjB : ∀ i j : Fin n, i ≠ j →
      B.ostrowskiRadius γ i + B.ostrowskiRadius γ j < ‖B i i - B j j‖)
    (hsep : ∀ k : Fin n,
      (sortedDiagCenters A k).re + A.ostrowskiRadius γ (diagSortPerm A k) <
          (sortedDiagCenters B k).re - B.ostrowskiRadius γ (diagSortPerm B k) ∨
        ((sortedDiagCenters A k).re + A.ostrowskiRadius γ (diagSortPerm A k) =
            (sortedDiagCenters B k).re - B.ostrowskiRadius γ (diagSortPerm B k) ∧
          (sortedDiagCenters A k).im + A.ostrowskiRadius γ (diagSortPerm A k) ≤
            (sortedDiagCenters B k).im - B.ostrowskiRadius γ (diagSortPerm B k))) :
    (∀ k : Fin n, lexLe (sortedEigenvalues A k) (sortedEigenvalues B k)) ∧
      SpectralWeakLe A B := by
  refine spectralWeakLe_of_ostrowskiDisk_disjoint_matching_sep A B hγ hdisjA hdisjB fun k ↦ ?_
  have hrA : 0 ≤ A.ostrowskiRadius γ (diagSortPerm A k) := A.ostrowskiRadius_nonneg γ _
  have hrB : 0 ≤ B.ostrowskiRadius γ (diagSortPerm B k) := B.ostrowskiRadius_nonneg γ _
  rw [lexLe_iff]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.add_im, Complex.sub_im, Complex.ofReal_im, add_zero, sub_zero]
  rcases hsep k with hlt | ⟨heq, him⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, by linarith⟩

/-- Concrete non-diagonal $2 \times 2$ interleaved-spectra witness for
`spectralWeakLe_of_ostrowskiDisk_disjoint_matching_sep` at `γ = 1 / 2`: both matrices have
pairwise-disjoint Ostrowski disks and satisfy matching-index separation (while global all-pairs
separation fails because disk `0` of `A` lies to the right of disk `1` of `B`), concluding
`lexLe (sortedEigenvalues A k) (sortedEigenvalues B k)` and `SpectralWeakLe A B`. -/
theorem ostrowskiDisk_disjoint_matching_sep_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![10, 1 / 2], ![1 / 2, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![13, 1 / 2], ![1 / 2, 3]]
    (1 / 2 : ℝ) ∈ Set.Icc 0 1 ∧
      (∀ i j : Fin 2, i ≠ j →
        A.ostrowskiRadius (1 / 2) i + A.ostrowskiRadius (1 / 2) j < ‖A i i - A j j‖) ∧
      (∀ i j : Fin 2, i ≠ j →
        B.ostrowskiRadius (1 / 2) i + B.ostrowskiRadius (1 / 2) j < ‖B i i - B j j‖) ∧
      (∀ k : Fin 2,
        lexLe (sortedDiagCenters A k + A.ostrowskiRadius (1 / 2) (diagSortPerm A k))
          (sortedDiagCenters B k - B.ostrowskiRadius (1 / 2) (diagSortPerm B k))) ∧
      ¬ (∀ i j : Fin 2,
        lexLe (A i i + A.ostrowskiRadius (1 / 2) i)
          (B j j - B.ostrowskiRadius (1 / 2) j)) ∧
      (∀ k : Fin 2, lexLe (sortedEigenvalues A k) (sortedEigenvalues B k)) ∧
      SpectralWeakLe A B := by
  intro A B
  have hγ : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hradA : ∀ i : Fin 2, A.ostrowskiRadius (1 / 2) i = 1 / 2 := fun i ↦ by
    fin_cases i
    · change A.ostrowskiRadius (1 / 2) 0 = 1 / 2
      rw [ostrowskiRadius_fin2_zero]
      change ‖(1 / 2 : ℂ)‖ ^ (1 / 2 : ℝ) * ‖(1 / 2 : ℂ)‖ ^ (1 - 1 / 2 : ℝ) = 1 / 2
      rw [h12, ← Real.rpow_add (by norm_num)]; norm_num
    · change A.ostrowskiRadius (1 / 2) 1 = 1 / 2
      rw [ostrowskiRadius_fin2_one]
      change ‖(1 / 2 : ℂ)‖ ^ (1 / 2 : ℝ) * ‖(1 / 2 : ℂ)‖ ^ (1 - 1 / 2 : ℝ) = 1 / 2
      rw [h12, ← Real.rpow_add (by norm_num)]; norm_num
  have hradB : ∀ j : Fin 2, B.ostrowskiRadius (1 / 2) j = 1 / 2 := fun j ↦ by
    fin_cases j
    · change B.ostrowskiRadius (1 / 2) 0 = 1 / 2
      rw [ostrowskiRadius_fin2_zero]
      change ‖(1 / 2 : ℂ)‖ ^ (1 / 2 : ℝ) * ‖(1 / 2 : ℂ)‖ ^ (1 - 1 / 2 : ℝ) = 1 / 2
      rw [h12, ← Real.rpow_add (by norm_num)]; norm_num
    · change B.ostrowskiRadius (1 / 2) 1 = 1 / 2
      rw [ostrowskiRadius_fin2_one]
      change ‖(1 / 2 : ℂ)‖ ^ (1 / 2 : ℝ) * ‖(1 / 2 : ℂ)‖ ^ (1 - 1 / 2 : ℝ) = 1 / 2
      rw [h12, ← Real.rpow_add (by norm_num)]; norm_num
  have hdisjA : ∀ i j : Fin 2, i ≠ j →
      A.ostrowskiRadius (1 / 2) i + A.ostrowskiRadius (1 / 2) j < ‖A i i - A j j‖ := by
    intro i j hij
    rw [hradA i, hradA j]
    fin_cases i <;> fin_cases j <;> simp at hij
    · change (1 / 2 : ℝ) + 1 / 2 < ‖A 0 0 - A 1 1‖
      have h10 : ‖A 0 0 - A 1 1‖ = 10 := by
        change ‖(10 : ℂ) - 0‖ = 10
        rw [sub_zero, Complex.norm_ofNat]
      rw [h10]; norm_num
    · change (1 / 2 : ℝ) + 1 / 2 < ‖A 1 1 - A 0 0‖
      have h10 : ‖A 1 1 - A 0 0‖ = 10 := by
        change ‖(0 : ℂ) - 10‖ = 10
        rw [zero_sub, norm_neg, Complex.norm_ofNat]
      rw [h10]; norm_num
  have hdisjB : ∀ i j : Fin 2, i ≠ j →
      B.ostrowskiRadius (1 / 2) i + B.ostrowskiRadius (1 / 2) j < ‖B i i - B j j‖ := by
    intro i j hij
    rw [hradB i, hradB j]
    fin_cases i <;> fin_cases j <;> simp at hij
    · change (1 / 2 : ℝ) + 1 / 2 < ‖B 0 0 - B 1 1‖
      have h10 : ‖B 0 0 - B 1 1‖ = 10 := by
        change ‖(13 : ℂ) - 3‖ = 10
        rw [show (13 : ℂ) - 3 = (10 : ℂ) by norm_num, Complex.norm_ofNat]
      rw [h10]; norm_num
    · change (1 / 2 : ℝ) + 1 / 2 < ‖B 1 1 - B 0 0‖
      have h10 : ‖B 1 1 - B 0 0‖ = 10 := by
        change ‖(3 : ℂ) - 13‖ = 10
        rw [show (3 : ℂ) - 13 = -(10 : ℂ) by norm_num, norm_neg, Complex.norm_ofNat]
      rw [h10]; norm_num
  have hpermA : diagSortPerm A = 1 :=
    (eq_diagSortPerm_of_rel A 1 fun {k₁ k₂} hk ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> simp at hk
      rw [diagCenterGe_iff]
      exact Or.inl (lexLt_of_re_lt (by change (0 : ℂ).re < (10 : ℂ).re; norm_num))).symm
  have hpermB : diagSortPerm B = 1 :=
    (eq_diagSortPerm_of_rel B 1 fun {k₁ k₂} hk ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> simp at hk
      rw [diagCenterGe_iff]
      exact Or.inl (lexLt_of_re_lt (by change (3 : ℂ).re < (13 : ℂ).re; norm_num))).symm
  have hsep : ∀ k : Fin 2,
      lexLe (sortedDiagCenters A k + A.ostrowskiRadius (1 / 2) (diagSortPerm A k))
        (sortedDiagCenters B k - B.ostrowskiRadius (1 / 2) (diagSortPerm B k)) := by
    intro k
    rw [sortedDiagCenters_def, sortedDiagCenters_def, hpermA, hpermB]
    simp only [Equiv.Perm.one_apply, hradA, hradB]
    fin_cases k <;> exact lexLe_of_re_lt (by simp [A, B]; norm_num)
  have hnot_global : ¬ (∀ i j : Fin 2,
      lexLe (A i i + A.ostrowskiRadius (1 / 2) i)
        (B j j - B.ostrowskiRadius (1 / 2) j)) := by
    intro h
    have hre := re_le_of_lexLe (h 0 1)
    rw [hradA 0, hradB 1] at hre
    simp [A, B] at hre
    norm_num at hre
  obtain ⟨hpoint, hweak⟩ :=
    spectralWeakLe_of_ostrowskiDisk_disjoint_matching_sep A B hγ hdisjA hdisjB hsep
  exact ⟨hγ, hdisjA, hdisjB, hsep, hnot_global, hpoint, hweak⟩

end Papers.arxiv_2510_08579
