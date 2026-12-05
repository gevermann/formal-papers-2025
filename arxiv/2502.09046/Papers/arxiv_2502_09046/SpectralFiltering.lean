module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jin-Duk Park, Jaemin Yoo, and Won-Yong Shin, "Criteria-Aware Graph Filtering: Extremely Fast Yet
Accurate Multi-Criteria Recommendation", arXiv:2502.09046 (v1), https://arxiv.org/abs/2502.09046v1,
published in WWW '25 (DOI 10.1145/3696410.3714799). Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2502_09046.Preliminaries

/-!
# Polynomial Graph Filters and Low-Pass Frequency Responses

This module formalizes Section 3.3.2, Appendix A, and Appendix C of Jin-Duk Park, Jaemin Yoo, and
Won-Yong Shin, *"Criteria-Aware Graph Filtering: Extremely Fast Yet Accurate Multi-Criteria
Recommendation"* (`arXiv:2502.09046v1`):

1. **Polynomial graph filters** (Section 3.3.2, Eq. `\label{matrix_polynomial}`, Lemma 4
   `\label{thm_poly}`): `Papers.arxiv_2502_09046.polyFilter` and the exact spectral frequency
   response identity `Papers.arxiv_2502_09046.polyFilter_eq_graphFilter`.
2. **Predefined polynomial low-pass filters** (Section 3.3.2, Corollaries 4.1--4.3
   `\label{thm_linear}`, Appendix C
   `\label{app:proof}`): `Papers.arxiv_2502_09046.FilterKind`,
   `Papers.arxiv_2502_09046.linearFilter`, `Papers.arxiv_2502_09046.inwardFilter`,
   `Papers.arxiv_2502_09046.outwardFilter`, `Papers.arxiv_2502_09046.applyFilterKind`,
   their exact response functions `Papers.arxiv_2502_09046.linearResponse`,
   `Papers.arxiv_2502_09046.inwardResponse`, `Papers.arxiv_2502_09046.outwardResponse`,
   `Papers.arxiv_2502_09046.filterResponse`, and the repaired sufficient conditions
   `Papers.arxiv_2502_09046.isKLowPassFilter_filterResponse` and
   `Papers.arxiv_2502_09046.isKLowPassFilter_itemSimMatrix` ensuring the $k$-low-pass property.

## Source correspondence

- Eq. `\label{matrix_polynomial}`: `polyFilter`.
- Lemma 4: `polyFilter_eq_graphFilter`.
- Corollaries 4.1--4.3 and
  Appendix C: `FilterKind`, `linearFilter`, `inwardFilter`, `outwardFilter`,
  `applyFilterKind`, `linearResponse`, `inwardResponse`, `outwardResponse`, `filterResponse`,
  `linearFilter_eq_graphFilter`, `inwardFilter_eq_graphFilter`, `outwardFilter_eq_graphFilter`,
  `applyFilterKind_eq_graphFilter`, `isKLowPassFilter_filterResponse`,
  `isKLowPassFilter_itemSimMatrix`.

## Formalization Notes

- Appendix C asserts that `linearFilter P`, `inwardFilter P`, and `outwardFilter P` are low-pass
  filters for the adjusted similarity matrix $\bar{P}_f$ using the algebraic spectral
  decomposition `L = I - P`; however, for $s_f \neq 1$ (e.g., $s_f = 1/8$), $I - \bar{P}_f$ need
  not have spectrum contained in `[0, 1]` and all three filters can violate `IsKLowPassFilter`
  (see `Papers/arxiv_2502_09046/ErrataWitnesses.lean`). Adding the spectral hypothesis
  `spectrum ℝ (1 - P) ⊆ Set.Icc 0 1` together with `ascEigenvalue hL ⟨k - 1, _⟩ < 1` yields the
  repaired low-pass theorems proved here.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_2502_09046

noncomputable section

section PolynomialFilter

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Matrix polynomial graph filter $\sum_{k=1}^K a_k P^k$ (Eq. `\label{matrix_polynomial}`). -/
def polyFilter (P : Matrix V V ℝ) (K : ℕ) (a : ℕ → ℝ) : Matrix V V ℝ :=
  ∑ k ∈ Finset.Icc 1 K, a k • P ^ k

/-- Definitional expansion of `polyFilter`. -/
theorem polyFilter_def (P : Matrix V V ℝ) (K : ℕ) (a : ℕ → ℝ) :
    polyFilter P K a = ∑ k ∈ Finset.Icc 1 K, a k • P ^ k :=
  rfl

/-- Zero-order polynomial filter vanishes. -/
@[simp]
theorem polyFilter_zero (P : Matrix V V ℝ) (a : ℕ → ℝ) : polyFilter P 0 a = 0 := by
  simp [polyFilter_def]

/-- Inductive step for `polyFilter`. -/
theorem polyFilter_succ (P : Matrix V V ℝ) (K : ℕ) (a : ℕ → ℝ) :
    polyFilter P (K + 1) a = polyFilter P K a + a (K + 1) • P ^ (K + 1) := by
  have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [polyFilter_def, polyFilter_def, hIcc, Finset.sum_insert (by simp), add_comm]

private lemma isSymm_pow {P : Matrix V V ℝ} (hP : P.IsSymm) : ∀ k : ℕ, (P ^ k).IsSymm
  | 0 => by simp [Matrix.IsSymm]
  | k + 1 => by
    rw [pow_succ, Matrix.IsSymm, Matrix.transpose_mul, hP.eq, (isSymm_pow hP k).eq,
      ← pow_succ', ← pow_succ]

/-- Every polynomial filter of a symmetric matrix is symmetric. -/
theorem isSymm_polyFilter {P : Matrix V V ℝ} (hP : P.IsSymm) (K : ℕ) (a : ℕ → ℝ) :
    (polyFilter P K a).IsSymm := by
  rw [polyFilter_def, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_smul, (isSymm_pow hP k).eq]

/-- Every polynomial filter of a symmetric matrix is Hermitian. -/
theorem isHermitian_polyFilter {P : Matrix V V ℝ} (hP : P.IsSymm) (K : ℕ) (a : ℕ → ℝ) :
    (polyFilter P K a).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_polyFilter hP K a

end PolynomialFilter

section OneSubHermitian

variable {V : Type*} [DecidableEq V]

/-- `1 - P` is Hermitian whenever `P` is symmetric. -/
theorem isHermitian_one_sub {P : Matrix V V ℝ} (hP : P.IsSymm) : (1 - P).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
    Matrix.transpose_one, hP.eq]

end OneSubHermitian

section PolynomialSpectral

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eq_gftMatrix_one_sub_mul_transpose {P : Matrix V V ℝ} (hL : (1 - P).IsHermitian) :
    P = gftMatrix hL * Matrix.diagonal (fun i ↦ 1 - ascEigenvalue hL i) * (gftMatrix hL)ᵀ := by
  let U := gftMatrix hL
  let lam := ascEigenvalue hL
  have h1 : (1 : Matrix V V ℝ) = U * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ := by
    rw [Matrix.diagonal_one, Matrix.mul_one, gftMatrix_mul_transpose_self hL]
  have hLdiag : 1 - P = U * Matrix.diagonal lam * Uᵀ :=
    eq_gftMatrix_mul_diagonal_mul_transpose hL
  have hdiag_sub :
      Matrix.diagonal (fun _ : Fin (Fintype.card V) ↦ (1 : ℝ)) - Matrix.diagonal lam =
        Matrix.diagonal (fun i ↦ 1 - lam i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  calc
    P = 1 - (1 - P) := (sub_sub_cancel 1 P).symm
    _ = U * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Uᵀ - U * Matrix.diagonal lam * Uᵀ := by
          rw [← h1, ← hLdiag]
    _ = U * (Matrix.diagonal (fun _ ↦ (1 : ℝ)) - Matrix.diagonal lam) * Uᵀ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    _ = U * Matrix.diagonal (fun i ↦ 1 - lam i) * Uᵀ := by rw [hdiag_sub]

private lemma pow_eq_gftMatrix_mul_diagonal_mul_transpose {P : Matrix V V ℝ}
    (hL : (1 - P).IsHermitian) (k : ℕ) :
    P ^ k =
      gftMatrix hL * Matrix.diagonal (fun i ↦ (1 - ascEigenvalue hL i) ^ k) * (gftMatrix hL)ᵀ := by
  let U := gftMatrix hL
  let lam := ascEigenvalue hL
  induction k with
  | zero =>
    have hdiag0 :
        Matrix.diagonal (fun i : Fin (Fintype.card V) ↦ (1 - lam i) ^ 0) = 1 := by
      simp [Matrix.diagonal_one]
    rw [pow_zero, hdiag0, Matrix.mul_one, gftMatrix_mul_transpose_self hL]
  | succ k ih =>
    have hP1 : P = U * Matrix.diagonal (fun i ↦ 1 - lam i) * Uᵀ :=
      eq_gftMatrix_one_sub_mul_transpose hL
    rw [pow_succ, ih]
    conv_lhs => rhs; rw [hP1]
    calc
      U * Matrix.diagonal (fun i ↦ (1 - lam i) ^ k) * Uᵀ *
          (U * Matrix.diagonal (fun i ↦ 1 - lam i) * Uᵀ)
          = U * Matrix.diagonal (fun i ↦ (1 - lam i) ^ k) * (Uᵀ * U) *
              Matrix.diagonal (fun i ↦ 1 - lam i) * Uᵀ := by
                simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ (1 - lam i) ^ k) *
              Matrix.diagonal (fun i ↦ 1 - lam i)) * Uᵀ := by
            rw [transpose_gftMatrix_mul_self hL, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (1 - lam i) ^ (k + 1)) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            simp_rw [← pow_succ]

/-- Lemma 4: for any symmetric matrix `P` (`hL : (1 - P).IsHermitian`),
the polynomial filter $\sum_{k=1}^K a_k P^k$ equals the graph filter with frequency response
$h(\lambda) = \sum_{k=1}^K a_k (1 - \lambda)^k$. -/
theorem polyFilter_eq_graphFilter {P : Matrix V V ℝ} (hL : (1 - P).IsHermitian)
    (K : ℕ) (a : ℕ → ℝ) :
    polyFilter P K a = graphFilter hL (fun μ ↦ ∑ k ∈ Finset.Icc 1 K, a k * (1 - μ) ^ k) := by
  let U := gftMatrix hL
  let lam := ascEigenvalue hL
  have hsum :
      ∀ s : Finset ℕ,
        ∑ k ∈ s, a k • (U * Matrix.diagonal (fun i ↦ (1 - lam i) ^ k) * Uᵀ) =
          U * Matrix.diagonal (fun i ↦ ∑ k ∈ s, a k * (1 - lam i) ^ k) * Uᵀ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp [Matrix.diagonal_zero]
    | @insert k s hks ih =>
      rw [Finset.sum_insert hks, ih, ← Matrix.smul_mul, ← Matrix.mul_smul]
      have hsmul :
          a k • Matrix.diagonal (fun i ↦ (1 - lam i) ^ k) =
            Matrix.diagonal (fun i ↦ a k * (1 - lam i) ^ k) := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      have hadd :
          Matrix.diagonal (fun i ↦ a k * (1 - lam i) ^ k) +
              Matrix.diagonal (fun i ↦ ∑ m ∈ s, a m * (1 - lam i) ^ m) =
            Matrix.diagonal (fun i ↦ ∑ m ∈ insert k s, a m * (1 - lam i) ^ m) := by
        ext i j
        by_cases hij : i = j <;> simp [hij, Finset.sum_insert hks]
      rw [hsmul, ← Matrix.add_mul, ← Matrix.mul_add, hadd]
  rw [polyFilter_def, graphFilter_eq_gftMatrix hL]
  have hterm :
      ∑ k ∈ Finset.Icc 1 K, a k • P ^ k =
        ∑ k ∈ Finset.Icc 1 K, a k • (U * Matrix.diagonal (fun i ↦ (1 - lam i) ^ k) * Uᵀ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_eq_gftMatrix_mul_diagonal_mul_transpose hL k]
  rw [hterm, hsum]
  rfl

end PolynomialSpectral

section PredefinedLPFs

/-- The three predefined second-order polynomial low-pass filter types used by `CA-GF`:
linear ($P$), inward ($P^2$), and outward ($2P - P^2$). -/
inductive FilterKind : Type
  | linear
  | inward
  | outward
  deriving DecidableEq, Repr

/-- Linear graph filter $P$ (Corollary `\label{thm_linear}`). -/
def linearFilter {V : Type*} (P : Matrix V V ℝ) : Matrix V V ℝ := P

/-- Definitional expansion of `linearFilter`. -/
theorem linearFilter_def {V : Type*} (P : Matrix V V ℝ) : linearFilter P = P := rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `linearFilter P` expressed as a degree-1 `polyFilter`. -/
@[simp]
theorem linearFilter_eq_polyFilter (P : Matrix V V ℝ) :
    linearFilter P = polyFilter P 1 (fun _ ↦ 1) := by
  rw [linearFilter_def, polyFilter_def]
  simp

/-- Inward graph filter $P^2$ (Corollary `\label{thm_inward}`). -/
def inwardFilter (P : Matrix V V ℝ) : Matrix V V ℝ := P ^ 2

/-- Definitional expansion of `inwardFilter`. -/
theorem inwardFilter_def (P : Matrix V V ℝ) : inwardFilter P = P ^ 2 := rfl

/-- `inwardFilter P` expressed as a degree-2 `polyFilter`. -/
@[simp]
theorem inwardFilter_eq_polyFilter (P : Matrix V V ℝ) :
    inwardFilter P = polyFilter P 2 (fun k ↦ if k = 2 then 1 else 0) := by
  rw [inwardFilter_def, polyFilter_def]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  simp

/-- Outward graph filter $2 P - P^2$ (Corollary `\label{thm_outward}`). -/
def outwardFilter (P : Matrix V V ℝ) : Matrix V V ℝ := (2 : ℝ) • P - P ^ 2

/-- Definitional expansion of `outwardFilter`. -/
theorem outwardFilter_def (P : Matrix V V ℝ) : outwardFilter P = (2 : ℝ) • P - P ^ 2 := rfl

/-- `outwardFilter P` expressed as a degree-2 `polyFilter`. -/
@[simp]
theorem outwardFilter_eq_polyFilter (P : Matrix V V ℝ) :
    outwardFilter P = polyFilter P 2 (fun k ↦ if k = 1 then 2 else -1) := by
  rw [outwardFilter_def, polyFilter_def]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  simp [sub_eq_add_neg]

/-- Apply a predefined `FilterKind` to a similarity matrix `P`. -/
def applyFilterKind (kind : FilterKind) (P : Matrix V V ℝ) : Matrix V V ℝ :=
  match kind with
  | .linear => linearFilter P
  | .inward => inwardFilter P
  | .outward => outwardFilter P

/-- Evaluation of `applyFilterKind` on `.linear`. -/
@[simp, grind =]
theorem applyFilterKind_linear (P : Matrix V V ℝ) :
    applyFilterKind .linear P = linearFilter P := rfl

/-- Evaluation of `applyFilterKind` on `.inward`. -/
@[simp, grind =]
theorem applyFilterKind_inward (P : Matrix V V ℝ) :
    applyFilterKind .inward P = inwardFilter P := rfl

/-- Evaluation of `applyFilterKind` on `.outward`. -/
@[simp, grind =]
theorem applyFilterKind_outward (P : Matrix V V ℝ) :
    applyFilterKind .outward P = outwardFilter P := rfl

/-- `applyFilterKind kind P` is symmetric whenever `P` is symmetric. -/
theorem isSymm_applyFilterKind (kind : FilterKind) {P : Matrix V V ℝ} (hP : P.IsSymm) :
    (applyFilterKind kind P).IsSymm := by
  cases kind
  · rw [applyFilterKind_linear, linearFilter_eq_polyFilter]
    exact isSymm_polyFilter hP _ _
  · rw [applyFilterKind_inward, inwardFilter_eq_polyFilter]
    exact isSymm_polyFilter hP _ _
  · rw [applyFilterKind_outward, outwardFilter_eq_polyFilter]
    exact isSymm_polyFilter hP _ _

/-- `applyFilterKind kind P` is Hermitian whenever `P` is symmetric. -/
theorem isHermitian_applyFilterKind (kind : FilterKind) {P : Matrix V V ℝ} (hP : P.IsSymm) :
    (applyFilterKind kind P).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_applyFilterKind kind hP

end PredefinedLPFs

section FilterResponses

/-- Linear filter frequency response $h(\lambda) = 1 - \lambda$ (Eq. `\label{eq_thm_linear}`). -/
def linearResponse (μ : ℝ) : ℝ := 1 - μ

/-- Definitional expansion of `linearResponse`. -/
theorem linearResponse_def (μ : ℝ) : linearResponse μ = 1 - μ := rfl

/-- Inward filter frequency response $h(\lambda) = \lambda^2 - 2\lambda + 1$
(Eq. `\label{eq_thm_inward}`). -/
def inwardResponse (μ : ℝ) : ℝ := μ ^ 2 - 2 * μ + 1

/-- Definitional expansion of `inwardResponse`. -/
theorem inwardResponse_def (μ : ℝ) : inwardResponse μ = μ ^ 2 - 2 * μ + 1 := rfl

/-- Factored form `inwardResponse μ = (1 - μ) ^ 2`. -/
theorem inwardResponse_eq_sq (μ : ℝ) : inwardResponse μ = (1 - μ) ^ 2 := by
  rw [inwardResponse_def]
  ring

/-- Outward filter frequency response $h(\lambda) = 1 - \lambda^2$
(Eq. `\label{eq_thm_outward}`). -/
def outwardResponse (μ : ℝ) : ℝ := 1 - μ ^ 2

/-- Definitional expansion of `outwardResponse`. -/
theorem outwardResponse_def (μ : ℝ) : outwardResponse μ = 1 - μ ^ 2 := rfl

/-- Frequency response function corresponding to each predefined `FilterKind`. -/
def filterResponse (kind : FilterKind) (μ : ℝ) : ℝ :=
  match kind with
  | .linear => linearResponse μ
  | .inward => inwardResponse μ
  | .outward => outwardResponse μ

/-- Evaluation of `filterResponse` on `.linear`. -/
@[simp, grind =]
theorem filterResponse_linear (μ : ℝ) : filterResponse .linear μ = linearResponse μ := rfl

/-- Evaluation of `filterResponse` on `.inward`. -/
@[simp, grind =]
theorem filterResponse_inward (μ : ℝ) : filterResponse .inward μ = inwardResponse μ := rfl

/-- Evaluation of `filterResponse` on `.outward`. -/
@[simp, grind =]
theorem filterResponse_outward (μ : ℝ) : filterResponse .outward μ = outwardResponse μ := rfl

/-- Strict positivity of every predefined frequency response on `[0, 1)`. -/
theorem filterResponse_pos_of_mem_Ico (kind : FilterKind) {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ < 1) :
    0 < filterResponse kind μ := by
  cases kind
  · rw [filterResponse_linear, linearResponse_def]
    linarith
  · rw [filterResponse_inward, inwardResponse_eq_sq]
    exact sq_pos_of_pos (by linarith)
  · rw [filterResponse_outward, outwardResponse_def]
    nlinarith

/-- Nonnegativity of every predefined frequency response on `[0, 1]`. -/
theorem filterResponse_nonneg_of_mem_Icc (kind : FilterKind) {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    0 ≤ filterResponse kind μ := by
  cases kind
  · rw [filterResponse_linear, linearResponse_def]
    linarith
  · rw [filterResponse_inward, inwardResponse_eq_sq]
    exact sq_nonneg _
  · rw [filterResponse_outward, outwardResponse_def]
    nlinarith

/-- Every predefined frequency response is antitone on `[0, 1]`. -/
theorem filterResponse_antitoneOn (kind : FilterKind) :
    AntitoneOn (filterResponse kind) (Set.Icc 0 1) := by
  rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ hxy
  cases kind
  · simp only [filterResponse_linear, linearResponse_def]
    linarith
  · simp only [filterResponse_inward, inwardResponse_eq_sq]
    have hsub : 1 - y ≤ 1 - x := by linarith
    have hy_nn : 0 ≤ 1 - y := by linarith
    nlinarith
  · simp only [filterResponse_outward, outwardResponse_def]
    have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
    linarith

end FilterResponses

section SpectralCorollaries

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Corollary 4.1 (`\label{thm_linear}`, frequency response identity): `linearFilter P` equals
`graphFilter hL linearResponse` with `L = 1 - P`. -/
theorem linearFilter_eq_graphFilter {P : Matrix V V ℝ} (hL : (1 - P).IsHermitian) :
    linearFilter P = graphFilter hL linearResponse := by
  rw [linearFilter_eq_polyFilter, polyFilter_eq_graphFilter hL]
  refine graphFilter_congr hL fun μ _ ↦ ?_
  simp [linearResponse_def]

/-- Corollary 4.2 (`\label{thm_inward}`, frequency response identity): `inwardFilter P` equals
`graphFilter hL inwardResponse` with `L = 1 - P`. -/
theorem inwardFilter_eq_graphFilter {P : Matrix V V ℝ} (hL : (1 - P).IsHermitian) :
    inwardFilter P = graphFilter hL inwardResponse := by
  rw [inwardFilter_eq_polyFilter, polyFilter_eq_graphFilter hL]
  refine graphFilter_congr hL fun μ _ ↦ ?_
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  simp [inwardResponse_def]
  ring

/-- Corollary 4.3 (`\label{thm_outward}`, frequency response identity): `outwardFilter P` equals
`graphFilter hL outwardResponse` with `L = 1 - P`. -/
theorem outwardFilter_eq_graphFilter {P : Matrix V V ℝ} (hL : (1 - P).IsHermitian) :
    outwardFilter P = graphFilter hL outwardResponse := by
  rw [outwardFilter_eq_polyFilter, polyFilter_eq_graphFilter hL]
  refine graphFilter_congr hL fun μ _ ↦ ?_
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  simp [outwardResponse_def]
  ring

/-- Unified spectral representation for all three predefined polynomial filters. -/
theorem applyFilterKind_eq_graphFilter (kind : FilterKind) {P : Matrix V V ℝ}
    (hL : (1 - P).IsHermitian) :
    applyFilterKind kind P = graphFilter hL (filterResponse kind) := by
  cases kind
  · exact linearFilter_eq_graphFilter hL
  · exact inwardFilter_eq_graphFilter hL
  · exact outwardFilter_eq_graphFilter hL

/-- Repaired Corollaries 4.1--4.3: whenever `spectrum ℝ (1 - P) ⊆ Set.Icc 0 1`, `1 ≤ k < |V|`,
and the top
passband eigenvalue satisfies `ascEigenvalue hL ⟨k - 1, _⟩ < 1`, each predefined polynomial filter
is a $k$-low-pass filter on `L = 1 - P`. -/
theorem isKLowPassFilter_filterResponse {P : Matrix V V ℝ} (hL : (1 - P).IsHermitian)
    (hspec : spectrum ℝ (1 - P) ⊆ Set.Icc 0 1) (kind : FilterKind) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < Fintype.card V)
    (hcut : ascEigenvalue hL ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk2⟩ < 1) :
    IsKLowPassFilter hL (filterResponse kind) k := by
  rw [isKLowPassFilter_iff]
  have hmem : ∀ idx : Fin (Fintype.card V), ascEigenvalue hL idx ∈ Set.Icc (0 : ℝ) 1 :=
    fun idx ↦ hspec (ascEigenvalue_mem_spectrum hL idx)
  refine ⟨hk1, hk2, fun i hi ↦ ?_, fun i j hi hj ↦ ?_⟩
  · have hi_le : i ≤ ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk2⟩ := by
      change i.val ≤ k - 1
      omega
    have hlt1 : ascEigenvalue hL i < 1 :=
      (ascEigenvalue_mono hL hi_le).trans_lt hcut
    exact (filterResponse_pos_of_mem_Ico kind (hmem i).1 hlt1).ne'
  · have hij : i ≤ j := by
      change i.val ≤ j.val
      omega
    have hmono : ascEigenvalue hL i ≤ ascEigenvalue hL j := ascEigenvalue_mono hL hij
    have hanti : filterResponse kind (ascEigenvalue hL j) ≤
        filterResponse kind (ascEigenvalue hL i) :=
      filterResponse_antitoneOn kind (hmem i) (hmem j) hmono
    rw [abs_of_nonneg (filterResponse_nonneg_of_mem_Icc kind (hmem j).1 (hmem j).2),
      abs_of_nonneg (filterResponse_nonneg_of_mem_Icc kind (hmem i).1 (hmem i).2)]
    exact hanti

/-- Application of the repaired low-pass theorem to the unadjusted single-criterion similarity
matrix `itemSimMatrix R` of any entrywise nonnegative rating matrix `R`. -/
theorem isKLowPassFilter_itemSimMatrix {U : Type*} [Fintype U] [DecidableEq U]
    {R : Matrix U V ℝ} (hR : ∀ u v, 0 ≤ R u v) (kind : FilterKind) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < Fintype.card V)
    (hcut :
      ascEigenvalue (isHermitian_one_sub (isSymm_itemSimMatrix R))
        ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk2⟩ < 1) :
    IsKLowPassFilter (isHermitian_one_sub (isSymm_itemSimMatrix R)) (filterResponse kind) k :=
  isKLowPassFilter_filterResponse (isHermitian_one_sub (isSymm_itemSimMatrix R))
    (spectrum_one_sub_itemSimMatrix_subset_Icc hR) kind hk1 hk2 hcut

end SpectralCorollaries

end

end Papers.arxiv_2502_09046
