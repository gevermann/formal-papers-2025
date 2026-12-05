module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Huang, Jungong Xue, "Exact deflation
   for accurate SVD computation of nonnegative bidiagonal products of arbitrary rank",
   arXiv:2510.10502, https://arxiv.org/abs/2510.10502v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10502.TwoFactorDeflationFL
public import Papers.arxiv_2510_10502.SubmatrixProduct
public import Papers.arxiv_2510_10502.StructuredMatrices

import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Overall Floating-Point SVD Accuracy (Theorem 1), Submatrix Products, and Section 5 Examples

This module formalizes Algorithm 3 floating-point overall SVD assembly (`overallSVDFL`),
**Theorem 1** (`overallSVDFL_accuracy`) on exact zero singular-value deflation and `O(C μ)`
high relative accuracy for all nonzero singular values (where
`C = r S + max (n₀² r) (n_K² r)` and `r = min_{0 ≤ k ≤ K} n_k`), the submatrix and
repeated-node structured-product accuracy theorems (`submatrix_overallSVDFL_accuracy`,
`repeatedNodeBidiagProd_overallSVDFL_accuracy`, `chainSubmatrix_overallSVDFL_accuracy`), a genuine
rank-deficient non-vacuity witness (`overallSVDFL_nonvacuous_witness`), and the mathematical
matrix setups of Section 5 Examples 5.1–5.4 for Rong Huang and Jungong Xue, *Exact deflation for
accurate SVD computation of nonnegative bidiagonal products of arbitrary rank*
(`arXiv:2510.10502v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.OverallSVDFLOutput`, `Papers.arxiv_2510_10502.overallSVDFL`:
  Section 4.3 Algorithm 3 floating-point overall SVD combining `periodicDeflateFL` and
  `bidiagSingularValuesFL`.
* `Papers.arxiv_2510_10502.overallSVDFL_accuracy`: **Theorem 1** proving exact zero
  deflation (`rBar = P.eval.rank`, `0 < sigma i ↔ i < P.eval.rank`), `SVRelApprox (9032 * C) μ`,
  and the explicit `(1 + η_i)` relative error bound `|η_i| ≤ 2 * (9032 * C) * μ /
  (1 - 2 * (9032 * C) * μ)`.
* `Papers.arxiv_2510_10502.submatrix_overallSVDFL_accuracy`,
  `Papers.arxiv_2510_10502.repeatedNodeBidiagProd_overallSVDFL_accuracy`,
  `Papers.arxiv_2510_10502.chainSubmatrix_overallSVDFL_accuracy`: exact zero deflation and high
  relative accuracy for arbitrary submatrices of nonnegative bidiagonal products and repeated-node
  structured matrices.
* `Papers.arxiv_2510_10502.overallSVDFL_nonvacuous_witness`: explicit rank-deficient 3-factor
  nonnegative bidiagonal product jointly satisfying every hypothesis of `overallSVDFL_accuracy`
  with `0 < P.eval.rank < min (dims 0) (dims K)`.
* `Papers.arxiv_2510_10502.Section5Examples`: mathematical node definitions, nonnegativity,
  repeated-node factorizations, and triple-product singular-value identities for Examples 5.1–5.4.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 4.3
  (Algorithm 3 `\label{nbp}`, Theorem 1, lines 835–923) and Section 5 (`\label{sec5}`, Examples
  `\label{exp1.1}`–`\label{exp1.4}`, lines 927–1157).

## Formalization Notes

* Inherits Section 2.2 (`SubmatrixProduct.lean`), Section 3 `\ref{pt1}` (`PassThrough.lean`), and
  Section 4.2 / Algorithm 2 (`ChaseZeroCol.lean`, `PeriodicDeflation.lean`,
  `TwoFactorDeflationFL.lean`) errata repairs.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

noncomputable section

/-! ### 1. Algorithm 3 Floating-Point Overall SVD and Theorem 1 -/

section Theorem1

/-- Output of floating-point Algorithm 3 (`overallSVDFL`): deflated core metadata `deflation`
together with computed descending-padded singular value approximations `sigma`. -/
structure OverallSVDFLOutput (n₀ n_K : ℕ) where
  /-- Deflated bidiagonal core produced by `periodicDeflateFL`. -/
  deflation : DeflationFLOutput n₀ n_K
  /-- Computed singular values `sigma i` for `i : Fin (min n₀ n_K)` (vanishing for `i ≥ rBar`). -/
  sigma : Fin (min n₀ n_K) → ℝ

/-- **Floating-point Algorithm 3 overall SVD (`overallSVDFL`).** Applies `periodicDeflateFL P ρ`
and computes the `defl.rBar` core singular values via `bidiagSingularValuesFL μ defl.d defl.e δ`,
padding all deflated indices `i ≥ defl.rBar` with exact `0`. -/
@[expose] def overallSVDFL {K : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims ℝ) (μ : ℝ)
    (ρ : RoundEnv) (δ : ℕ → ℝ) : OverallSVDFLOutput (dims 0) (dims K) :=
  let defl := periodicDeflateFL P ρ
  { deflation := defl
    sigma := fun i ↦
      if hi : (i : ℕ) < defl.rBar then bidiagSingularValuesFL μ defl.d defl.e δ ⟨i, hi⟩ else 0 }

/-- Definitional expansion of `(overallSVDFL P μ ρ δ).deflation`. -/
theorem overallSVDFL_deflation_eq {K : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims ℝ) (μ : ℝ)
    (ρ : RoundEnv) (δ : ℕ → ℝ) :
    (overallSVDFL P μ ρ δ).deflation = periodicDeflateFL P ρ := rfl

/-- Entry formula for `(overallSVDFL P μ ρ δ).sigma i` when `(i : ℕ) < defl.rBar`. -/
theorem overallSVDFL_sigma_lt {K : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims ℝ) (μ : ℝ)
    (ρ : RoundEnv) (δ : ℕ → ℝ) (i : Fin (min (dims 0) (dims K)))
    (hi : (i : ℕ) < (periodicDeflateFL P ρ).rBar) :
    (overallSVDFL P μ ρ δ).sigma i =
      bidiagSingularValuesFL μ (periodicDeflateFL P ρ).d (periodicDeflateFL P ρ).e δ ⟨i, hi⟩ :=
  dite_eq_left hi

/-- Zero-deflation formula `(overallSVDFL P μ ρ δ).sigma i = 0` for `defl.rBar ≤ (i : ℕ)`. -/
theorem overallSVDFL_sigma_ge {K : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims ℝ) (μ : ℝ)
    (ρ : RoundEnv) (δ : ℕ → ℝ) (i : Fin (min (dims 0) (dims K)))
    (hi : (periodicDeflateFL P ρ).rBar ≤ (i : ℕ)) :
    (overallSVDFL P μ ρ δ).sigma i = 0 :=
  dite_eq_right (Nat.not_lt_of_ge hi)

private lemma two_mul_lt_one_of_le {a b : ℕ} {μ : ℝ} (hμ0 : 0 ≤ μ) (hab : a ≤ b)
    (h2N : 2 * (b : ℝ) * μ < 1) : 2 * (a : ℝ) * μ < 1 := by
  have hcast : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  nlinarith

private lemma bidiagProd_rank_le_cut {K : ℕ} {dims : ℕ → ℕ} (P : BidiagProd K dims ℝ)
    {T : ℕ} (hT : T ≤ K) : P.eval.rank ≤ dims T :=
  (Matrix.rank_le_iff_exists_eq_mul P.eval (dims T)).mpr
    ⟨P.leftSplit T, P.rightSplit T hT, P.eval_eq_leftSplit_mul_rightSplit hT⟩

/-- **Theorem 1 (`overallSVDFL_accuracy`, Section 4.3 lines 861–908).**
Let $P = B_1 \cdots B_K \in \mathbb{R}^{n_0 \times n_K}$ be a nonnegative bidiagonal product with
$S = \mathrm{totalPairs}(P)$ nontrivial element pairs, minimum intermediate dimension
$r = \min_{0 \le k \le K} n_k = \mathrm{dims}(\mathrm{minDimCutIndex}\ \mathrm{dims}\ K)$, and
$C = r S + \max(n_0^2 r, n_K^2 r)$. Under unit roundoff $0 < \mu < 1$, rounding tape bounds
`ρ.BoundedBy μ` and `∀ k, |δ k| ≤ μ`, and `2 * (9032 * C) * μ < 1`, Algorithm 3
(`overallSVDFL P μ ρ δ`):
1. exactly deflates all zero singular values (`rBar = P.eval.rank`, positive `d`, nonnegative `e`,
   stage rank `deflation.stageMatrix.rank = P.eval.rank`, and
   `0 < sigma i ↔ (i : ℕ) < P.eval.rank`), and
2. computes every singular value `sigma i` within `SVRelApprox (9032 * C) μ` and explicit relative
   error `|η_i| ≤ 2 * (9032 * C) * μ / (1 - 2 * (9032 * C) * μ)`. -/
theorem overallSVDFL_accuracy {K : ℕ} {dims : ℕ → ℕ} {P : BidiagProd K dims ℝ}
    (hP : P.IsNonneg) {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) {ρ : RoundEnv} (hρ : ρ.BoundedBy μ)
    {δ : ℕ → ℝ} (hδ : ∀ k, |δ k| ≤ μ) :
    let T := minDimCutIndex dims K
    let r := dims T
    let C := r * P.totalPairs + max (dims 0 ^ 2 * r) (dims K ^ 2 * r)
    2 * ((9032 * C : ℕ) : ℝ) * μ < 1 →
    let res := overallSVDFL P μ ρ δ
    res.deflation.rBar = P.eval.rank ∧
      res.deflation.stageMatrix.rank = P.eval.rank ∧
      (∀ p, 0 < res.deflation.d p) ∧
      (∀ p, 0 ≤ res.deflation.e p) ∧
      (∀ i : Fin (min (dims 0) (dims K)),
        (0 < res.sigma i ↔ (i : ℕ) < P.eval.rank) ∧
        (P.eval.rank ≤ (i : ℕ) →
          res.sigma i = 0 ∧ (P.eval.toEuclideanLin).singularValues i = 0) ∧
        SVRelApprox (9032 * C) μ ((P.eval.toEuclideanLin).singularValues i) (res.sigma i) ∧
        ∃ η : ℝ, |η| ≤ 2 * ((9032 * C : ℕ) : ℝ) * μ / (1 - 2 * ((9032 * C : ℕ) : ℝ) * μ) ∧
          res.sigma i = (1 + η) * (P.eval.toEuclideanLin).singularValues i) := by
  intro T r C h2N res
  have hT_spec := minDimCutIndex_spec dims K
  have h2N_defl : 2 * ((9000 * C : ℕ) : ℝ) * μ < 1 :=
    two_mul_lt_one_of_le hμ.le (Nat.mul_le_mul_right C (by omega : 9000 ≤ 9032)) h2N
  obtain ⟨hd, he, hrBar_eq, hsv_defl⟩ := periodicDeflateFL_spec hP hμ.le hμ1 hρ h2N_defl
  have hdefl_rank : res.deflation.rBar = P.eval.rank := hrBar_eq
  have hstage_rank : res.deflation.stageMatrix.rank = P.eval.rank :=
    (res.deflation.stageMatrix_rank hd he).trans hdefl_rank
  have hrBar_le_r : res.deflation.rBar ≤ r := by
    rw [hdefl_rank]; exact bidiagProd_rank_le_cut P hT_spec.1
  have hrBar_le_n0 : res.deflation.rBar ≤ dims 0 := res.deflation.hr0
  have hrBar_sq_le_C : res.deflation.rBar ^ 2 ≤ C := by
    rcases Nat.eq_zero_or_pos (dims 0) with h0 | h0_pos
    · have hz : res.deflation.rBar = 0 := by omega
      simp [hz]
    · have h1 : res.deflation.rBar * res.deflation.rBar ≤ dims 0 * r :=
        Nat.mul_le_mul hrBar_le_n0 hrBar_le_r
      have h2 : dims 0 * r ≤ dims 0 * dims 0 * r :=
        Nat.mul_le_mul_right r (Nat.le_mul_of_pos_left (dims 0) h0_pos)
      have h3 : dims 0 * dims 0 * r = dims 0 ^ 2 * r := by ring
      rw [sq]
      exact (h1.trans (h2.trans_eq h3)).trans ((le_max_left _ _).trans (Nat.le_add_left _ _))
  have hsum_le : 9000 * C + 32 * res.deflation.rBar ^ 2 ≤ 9032 * C := by omega
  have h2N_sum : 2 * ((9000 * C + 32 * res.deflation.rBar ^ 2 : ℕ) : ℝ) * μ < 1 :=
    two_mul_lt_one_of_le hμ.le hsum_le h2N
  have h64 : 64 * ((res.deflation.rBar ^ 2 : ℕ) : ℝ) * μ < 1 := by
    have h64_le : 64 * res.deflation.rBar ^ 2 ≤ 2 * (9032 * C) := by omega
    have hle : (64 * (res.deflation.rBar ^ 2 : ℕ) : ℝ) ≤ ((2 * (9032 * C) : ℕ) : ℝ) := by
      exact_mod_cast h64_le
    have hmul : (64 * ((res.deflation.rBar ^ 2 : ℕ) : ℝ)) * μ ≤
        ((2 * (9032 * C) : ℕ) : ℝ) * μ := mul_le_mul_of_nonneg_right hle hμ.le
    push_cast at hmul h2N ⊢
    linarith
  have hthin := isOrderedThinSVD_canonicalThinSVD P.eval
  refine ⟨hdefl_rank, hstage_rank, hd, he, fun i ↦ ?_⟩
  by_cases hi : (i : ℕ) < res.deflation.rBar
  · have hsig_eq : res.sigma i =
        bidiagSingularValuesFL μ res.deflation.d res.deflation.e δ ⟨i, hi⟩ :=
      overallSVDFL_sigma_lt P μ ρ δ i hi
    have hsig_pos : 0 < res.sigma i := by
      rw [hsig_eq]
      exact bidiagSingularValuesFL_pos hd he hμ
        (by
          have hnn : 0 ≤ ((res.deflation.rBar ^ 2 : ℕ) : ℝ) * μ := by positivity
          dsimp only [res, overallSVDFL] at h64 ⊢
          push_cast at h64 ⊢; linarith)
        hδ ⟨i, hi⟩
    have hsv_stage := hsv_defl i
    have hstage_core := (res.deflation.stageMatrix_singularValues hd he).1 ⟨i, hi⟩
    dsimp only [res, overallSVDFL] at hstage_core
    rw [hstage_core] at hsv_stage
    have hsv_bidiag := SVRelApprox.of_bidiagSingularValuesFL hd he hμ
      (by dsimp only [res, overallSVDFL] at h64 ⊢; push_cast at h64 ⊢; exact h64) hδ ⟨i, hi⟩
    have hsv_tot : SVRelApprox (9032 * C) μ
        ((P.eval.toEuclideanLin).singularValues i) (res.sigma i) := by
      rw [hsig_eq]
      exact (hsv_stage.trans hμ.le h2N_sum hsv_bidiag).mono hsum_le hμ.le h2N
    have hi_rank : (i : ℕ) < P.eval.rank := hdefl_rank ▸ hi
    refine ⟨⟨fun _ ↦ hi_rank, fun _ ↦ hsig_pos⟩,
      fun hge ↦ False.elim (by linarith), hsv_tot,
      hsv_tot.to_rel_error hμ.le h2N⟩
  · have hi_ge : res.deflation.rBar ≤ (i : ℕ) := Nat.le_of_not_lt hi
    have hrank_ge : P.eval.rank ≤ (i : ℕ) := hdefl_rank ▸ hi_ge
    have hsig0 : res.sigma i = 0 := overallSVDFL_sigma_ge P μ ρ δ i hi_ge
    have hsv0 : (P.eval.toEuclideanLin).singularValues i = 0 := by
      refine le_antisymm ?_ ((P.eval.toEuclideanLin).singularValues_nonneg i)
      rw [← hthin.singularValues_eq i]
      exact le_of_not_gt (mt (hthin.singularValues_pos_iff_lt_rank i).mp (by omega))
    have hsv_tot : SVRelApprox (9032 * C) μ
        ((P.eval.toEuclideanLin).singularValues i) (res.sigma i) := by
      rw [hsig0, hsv0]
      exact (SVRelApprox.refl μ 0).mono (Nat.zero_le _) hμ.le h2N
    refine ⟨⟨fun hpos ↦ False.elim (by linarith), fun hlt ↦ False.elim (by omega)⟩,
      fun _ ↦ ⟨hsig0, hsv0⟩, hsv_tot, hsv_tot.to_rel_error hμ.le h2N⟩

end Theorem1

/-! ### 2. Arbitrary Submatrix & Repeated-Node Structured Product Accuracy -/

section SubmatrixAndStructuredAccuracy

private lemma submatrix_finCast_rank_sv {n₁ n₂ m₁ m₂ : ℕ} (h1 : n₁ = n₂) (h2 : m₁ = m₂)
    (A : Matrix (Fin n₁) (Fin m₁) ℝ) :
    (A.submatrix (Fin.cast h1.symm) (Fin.cast h2.symm)).rank = A.rank ∧
      ∀ k : ℕ,
        ((A.submatrix (Fin.cast h1.symm) (Fin.cast h2.symm)).toEuclideanLin).singularValues k =
          (A.toEuclideanLin).singularValues k := by
  subst h1; subst h2; exact ⟨rfl, fun _ ↦ rfl⟩

/-- **Submatrix Accuracy Theorem (Section 2.2, Section 3, Section 4.3 lines 921–923).**
For any nonnegative `P : BidiagProd K dims ℝ` and arbitrary row/column deletion embeddings
`α : Fin k ↪o Fin (dims 0)` and `β : Fin l ↪o Fin (dims K)`, let
`P_sub := deleteSubmatrixBidiagProd α β P rfl rfl`. Running `overallSVDFL P_sub μ ρ δ`
exactly deflates all zero singular values of `deleteSubmatrix α β P.eval` and computes every
singular value within `SVRelApprox (9032 * C_sub) μ`. -/
theorem submatrix_overallSVDFL_accuracy {K k l : ℕ} {dims : ℕ → ℕ} {P : BidiagProd K dims ℝ}
    (hP : P.IsNonneg) (α : Fin k ↪o Fin (dims 0)) (β : Fin l ↪o Fin (dims K))
    {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) {ρ : RoundEnv} (hρ : ρ.BoundedBy μ)
    {δ : ℕ → ℝ} (hδ : ∀ idx, |δ idx| ≤ μ) :
    let P_sub := deleteSubmatrixBidiagProd α β P rfl rfl
    let K_sub := ((rowDelChain α ℝ).append (P.toChain rfl rfl)).append (colDelChain β ℝ) |>.length
    let dims_sub := (((rowDelChain α ℝ).append (P.toChain rfl rfl)).append
      (colDelChain β ℝ)).dims
    let T := minDimCutIndex dims_sub K_sub
    let r := dims_sub T
    let C := r * P_sub.totalPairs + max (dims_sub 0 ^ 2 * r) (dims_sub K_sub ^ 2 * r)
    2 * ((9032 * C : ℕ) : ℝ) * μ < 1 →
    let res := overallSVDFL P_sub μ ρ δ
    let A_sub := deleteSubmatrix α β P.eval
    res.deflation.rBar = A_sub.rank ∧
      res.deflation.stageMatrix.rank = A_sub.rank ∧
      (∀ i : Fin (min (dims_sub 0) (dims_sub K_sub)),
        (0 < res.sigma i ↔ (i : ℕ) < A_sub.rank) ∧
        (A_sub.rank ≤ (i : ℕ) →
          res.sigma i = 0 ∧ (A_sub.toEuclideanLin).singularValues i = 0) ∧
        SVRelApprox (9032 * C) μ ((A_sub.toEuclideanLin).singularValues i) (res.sigma i) ∧
        ∃ η : ℝ, |η| ≤ 2 * ((9032 * C : ℕ) : ℝ) * μ / (1 - 2 * ((9032 * C : ℕ) : ℝ) * μ) ∧
          res.sigma i = (1 + η) * (A_sub.toEuclideanLin).singularValues i) := by
  intro P_sub K_sub dims_sub T r C h2N res A_sub
  have h0 : dims_sub 0 = dims 0 - k := BidiagChain.dims_zero _
  have hK : dims_sub K_sub = dims K - l := BidiagChain.dims_end _
  have hP_sub : P_sub.IsNonneg := isNonneg_deleteSubmatrixBidiagProd α β rfl rfl hP
  have hcast : P_sub.evalCast h0 hK = A_sub :=
    deleteSubmatrixBidiagProd_evalCast α β P rfl rfl rfl
  obtain ⟨hrk, hsv_eq⟩ := submatrix_finCast_rank_sv h0 hK P_sub.eval
  have hrk' : P_sub.eval.rank = A_sub.rank := by rw [← hrk, ← hcast]; rfl
  have hsv' : ∀ idx : ℕ,
      (P_sub.eval.toEuclideanLin).singularValues idx =
        (A_sub.toEuclideanLin).singularValues idx := fun idx ↦ by
    rw [← hsv_eq idx, ← hcast]; rfl
  obtain ⟨h1, h2, _, _, h5⟩ := overallSVDFL_accuracy hP_sub hμ hμ1 hρ hδ h2N
  refine ⟨h1.trans hrk', h2.trans hrk', fun i ↦ ?_⟩
  rcases h5 i with ⟨ha, hb, hc, hd⟩
  dsimp only [res, A_sub] at ha hb hc hd ⊢
  simp only [hrk', hsv'] at ha hb hc hd
  exact ⟨ha, hb, hc, hd⟩

/-- **Repeated-Node Structured Matrix Accuracy Theorem.**
Whenever an `n × m` matrix `A` is constant on consecutive row/column runs (`rowStart`, `colStart`)
and its distinct-node submatrix equals `B.eval` for a nonnegative `B : BDRep n₁ m₁ ℝ`, applying
`overallSVDFL` to `repeatedNodeBidiagProd n n₁ m m₁ rowStart colStart B` exact-deflates all zero
singular values of `A` and achieves `SVRelApprox (9032 * C) μ` for every singular value of `A`. -/
theorem repeatedNodeBidiagProd_overallSVDFL_accuracy
    {n n₁ m m₁ : ℕ} {rowStart : Fin (n₁ + 1) → ℕ} {colStart : Fin (m₁ + 1) → ℕ}
    (hr0 : rowStart 0 = 0) (hrlast : rowStart (Fin.last n₁) = n) (hrmono : StrictMono rowStart)
    (hc0 : colStart 0 = 0) (hclast : colStart (Fin.last m₁) = m) (hcmono : StrictMono colStart)
    {A : Matrix (Fin n) (Fin m) ℝ}
    (hconst : ∀ i j, A i j =
      A (runRep rowStart hr0 hrlast hrmono i) (runRep colStart hc0 hclast hcmono j))
    {B : BDRep n₁ m₁ ℝ} (hB : B.IsNonneg)
    (hsub : A.submatrix (runStartEmb rowStart hrlast hrmono)
      (runStartEmb colStart hclast hcmono) = B.eval)
    {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) {ρ : RoundEnv} (hρ : ρ.BoundedBy μ)
    {δ : ℕ → ℝ} (hδ : ∀ idx, |δ idx| ≤ μ) :
    let P := repeatedNodeBidiagProd n n₁ m m₁ rowStart colStart B
    let ch := ((rowRepeatChain n n₁ rowStart ℝ).append B.toBidiagChain).append
      (rowRepeatChain m m₁ colStart ℝ).transpose
    let T := minDimCutIndex ch.dims ch.length
    let r := ch.dims T
    let C := r * P.totalPairs + max (ch.dims 0 ^ 2 * r) (ch.dims ch.length ^ 2 * r)
    2 * ((9032 * C : ℕ) : ℝ) * μ < 1 →
    let res := overallSVDFL P μ ρ δ
    res.deflation.rBar = A.rank ∧
      res.deflation.stageMatrix.rank = A.rank ∧
      (∀ i : Fin (min (ch.dims 0) (ch.dims ch.length)),
        (0 < res.sigma i ↔ (i : ℕ) < A.rank) ∧
        (A.rank ≤ (i : ℕ) →
          res.sigma i = 0 ∧ (A.toEuclideanLin).singularValues i = 0) ∧
        SVRelApprox (9032 * C) μ ((A.toEuclideanLin).singularValues i) (res.sigma i) ∧
        ∃ η : ℝ, |η| ≤ 2 * ((9032 * C : ℕ) : ℝ) * μ / (1 - 2 * ((9032 * C : ℕ) : ℝ) * μ) ∧
          res.sigma i = (1 + η) * (A.toEuclideanLin).singularValues i) := by
  intro P ch T r C h2N res
  have h0 : ch.dims 0 = n := BidiagChain.dims_zero ch
  have hK : ch.dims ch.length = m := BidiagChain.dims_end ch
  have hP_nn : P.IsNonneg := isNonneg_repeatedNodeBidiagProd n n₁ m m₁ rowStart colStart hB
  have hcast : P.evalCast h0 hK = A :=
    repeatedNodeBidiagProd_evalCast hr0 hrlast hrmono hc0 hclast hcmono hconst B hsub
  obtain ⟨hrk, hsv_eq⟩ := submatrix_finCast_rank_sv h0 hK P.eval
  have hrk' : P.eval.rank = A.rank := by rw [← hrk, ← hcast]; rfl
  have hsv' : ∀ idx : ℕ,
      (P.eval.toEuclideanLin).singularValues idx = (A.toEuclideanLin).singularValues idx :=
    fun idx ↦ by rw [← hsv_eq idx, ← hcast]; rfl
  obtain ⟨h1, h2, _, _, h5⟩ := overallSVDFL_accuracy hP_nn hμ hμ1 hρ hδ h2N
  refine ⟨h1.trans hrk', h2.trans hrk', fun i ↦ ?_⟩
  rcases h5 i with ⟨ha, hb, hc, hd⟩
  dsimp only [res] at ha hb hc hd ⊢
  simp only [hrk', hsv'] at ha hb hc hd
  exact ⟨ha, hb, hc, hd⟩

/-- **Submatrix of Nonnegative Bidiagonal Chain Accuracy Theorem.**
For any nonnegative composable chain `C_chain : BidiagChain ℝ n m` (such as a product of
repeated-node Cauchy, Vandermonde, Cauchy–Vandermonde, and Bernstein–Vandermonde chains via
`BidiagChain.append`) and arbitrary deletion embeddings `α : Fin k ↪o Fin n` and
`β : Fin l ↪o Fin m`, `overallSVDFL` on the extracted `BidiagProd` exactly deflates all zero
singular values of `deleteSubmatrix α β C_chain.eval` and achieves high relative accuracy. -/
theorem chainSubmatrix_overallSVDFL_accuracy {k l n m : ℕ} (C_chain : BidiagChain ℝ n m)
    (hC : C_chain.IsNonneg) (α : Fin k ↪o Fin n) (β : Fin l ↪o Fin m)
    {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ < 1) {ρ : RoundEnv} (hρ : ρ.BoundedBy μ)
    {δ : ℕ → ℝ} (hδ : ∀ idx, |δ idx| ≤ μ) :
    let P_base := C_chain.toBidiagProd
    let P_sub := deleteSubmatrixBidiagProd α β P_base (BidiagChain.dims_zero _)
      (BidiagChain.dims_end _)
    let ch_sub := ((rowDelChain α ℝ).append
      (P_base.toChain (BidiagChain.dims_zero _) (BidiagChain.dims_end _))).append
      (colDelChain β ℝ)
    let T := minDimCutIndex ch_sub.dims ch_sub.length
    let r := ch_sub.dims T
    let C := r * P_sub.totalPairs + max (ch_sub.dims 0 ^ 2 * r) (ch_sub.dims ch_sub.length ^ 2 * r)
    2 * ((9032 * C : ℕ) : ℝ) * μ < 1 →
    let res := overallSVDFL P_sub μ ρ δ
    let A_sub := deleteSubmatrix α β C_chain.eval
    res.deflation.rBar = A_sub.rank ∧
      res.deflation.stageMatrix.rank = A_sub.rank ∧
      (∀ i : Fin (min (ch_sub.dims 0) (ch_sub.dims ch_sub.length)),
        (0 < res.sigma i ↔ (i : ℕ) < A_sub.rank) ∧
        (A_sub.rank ≤ (i : ℕ) →
          res.sigma i = 0 ∧ (A_sub.toEuclideanLin).singularValues i = 0) ∧
        SVRelApprox (9032 * C) μ ((A_sub.toEuclideanLin).singularValues i) (res.sigma i) ∧
        ∃ η : ℝ, |η| ≤ 2 * ((9032 * C : ℕ) : ℝ) * μ / (1 - 2 * ((9032 * C : ℕ) : ℝ) * μ) ∧
          res.sigma i = (1 + η) * (A_sub.toEuclideanLin).singularValues i) := by
  intro P_base P_sub ch_sub T r C h2N res A_sub
  have hP_base : P_base.IsNonneg := (BidiagChain.toBidiagProd_eval_nonneg C_chain).2.mpr hC
  have hP_sub : P_sub.IsNonneg :=
    isNonneg_deleteSubmatrixBidiagProd α β (BidiagChain.dims_zero _) (BidiagChain.dims_end _)
      hP_base
  have h0 : ch_sub.dims 0 = n - k := BidiagChain.dims_zero ch_sub
  have hK : ch_sub.dims ch_sub.length = m - l := BidiagChain.dims_end ch_sub
  have hbase_eval : P_base.evalCast (BidiagChain.dims_zero _) (BidiagChain.dims_end _) =
      C_chain.eval := (BidiagChain.toBidiagProd_eval_nonneg C_chain).1
  have hcast : P_sub.evalCast h0 hK = A_sub :=
    deleteSubmatrixBidiagProd_evalCast α β P_base (BidiagChain.dims_zero _)
      (BidiagChain.dims_end _) hbase_eval
  obtain ⟨hrk, hsv_eq⟩ := submatrix_finCast_rank_sv h0 hK P_sub.eval
  have hrk' : P_sub.eval.rank = A_sub.rank := by rw [← hrk, ← hcast]; rfl
  have hsv' : ∀ idx : ℕ,
      (P_sub.eval.toEuclideanLin).singularValues idx =
        (A_sub.toEuclideanLin).singularValues idx :=
    fun idx ↦ by rw [← hsv_eq idx, ← hcast]; rfl
  obtain ⟨h1, h2, _, _, h5⟩ := overallSVDFL_accuracy hP_sub hμ hμ1 hρ hδ h2N
  refine ⟨h1.trans hrk', h2.trans hrk', fun i ↦ ?_⟩
  rcases h5 i with ⟨ha, hb, hc, hd⟩
  dsimp only [res, A_sub] at ha hb hc hd ⊢
  simp only [hrk', hsv'] at ha hb hc hd
  exact ⟨ha, hb, hc, hd⟩

end SubmatrixAndStructuredAccuracy

/-! ### 3. Joint Non-Vacuity Witness on a Genuine Rank-Deficient Bidiagonal Product -/

section NonVacuityWitness

/-- Dimension sequence `3 → 2 → 2 → 3` with minimum interior cut `r = 2 < min 3 3 = 3`. -/
@[expose] def nonvacWitnessDims (k : ℕ) : ℕ :=
  if k = 0 then 3 else if k = 1 then 2 else if k = 2 then 2 else 3

/-- Explicit 3-factor nonnegative bidiagonal product `P = B₀ B₁ B₂` in `ℝ^{3 × 3}` through
interior dimension `2`, evaluating to `[[2, 4, 0], [1, 2, 0], [0, 0, 0]]` of exact rank `1`. -/
def nonvacWitnessProd : BidiagProd 3 nonvacWitnessDims ℝ where
  factors k :=
    if k = 0 then
      ⟨false, 0, 2, (fun p ↦ if p = 0 then 2 else 1), (fun p ↦ if p = 0 then 1 else 0)⟩
    else if k = 1 then
      ⟨true, 0, 2, (fun p ↦ if p = 0 then 1 else 0), (fun p ↦ if p = 0 then 2 else 0)⟩
    else ⟨true, 0, 2, (fun _ ↦ 1), (fun _ ↦ 0)⟩

/-- **Joint Non-Vacuity Witness for Theorem 1 (`overallSVDFL_accuracy`).**
Verifies all hypotheses jointly on `nonvacWitnessProd` (`3 × 3` matrix of genuine rank `1` with
nonzero entries and interior cut `r = 2 < 3`, unit roundoff `μ = 10⁻¹⁰`, and nontrivial rounding
tape `|ρ.pert k| ≤ μ`): `P.IsNonneg`, `P.eval ≠ 0`, `0 < P.eval.rank`, `P.eval.rank < 3`,
`2 * (9032 * C) * μ < 1`, exact zero-deflation `res.deflation.rBar = 1`, and relative accuracy
`|η_0| ≤ 2 * (9032 * C) * μ / (1 - 2 * (9032 * C) * μ)` for the leading singular value. -/
theorem overallSVDFL_nonvacuous_witness :
    let P := nonvacWitnessProd
    let μ : ℝ := (1 : ℝ) / 10 ^ 10
    let ρ : RoundEnv := ⟨fun k ↦ if k % 2 = 0 then μ / 2 else -μ / 3⟩
    let δ : ℕ → ℝ := fun k ↦ if k % 2 = 0 then μ / 4 else -μ / 5
    let T := minDimCutIndex nonvacWitnessDims 3
    let r := nonvacWitnessDims T
    let C := r * P.totalPairs + max (nonvacWitnessDims 0 ^ 2 * r) (nonvacWitnessDims 3 ^ 2 * r)
    let res := overallSVDFL P μ ρ δ
    P.IsNonneg ∧
      P.eval = of (fun (i : Fin (nonvacWitnessDims 0)) (j : Fin (nonvacWitnessDims 3)) ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (2 : ℝ)
        else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 4
        else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1
        else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 2 else 0) ∧
      P.eval ≠ 0 ∧
      0 < P.eval.rank ∧
      P.eval.rank = 1 ∧
      P.eval.rank < min (nonvacWitnessDims 0) (nonvacWitnessDims 3) ∧
      r = 2 ∧
      0 < μ ∧ μ < 1 ∧ ρ.BoundedBy μ ∧ (∀ k, |δ k| ≤ μ) ∧
      2 * ((9032 * C : ℕ) : ℝ) * μ < 1 ∧
      res.deflation.rBar = 1 ∧
      0 < res.sigma ⟨0, by dsimp [nonvacWitnessDims]; omega⟩ ∧
      res.sigma ⟨1, by dsimp [nonvacWitnessDims]; omega⟩ = 0 ∧
      res.sigma ⟨2, by dsimp [nonvacWitnessDims]; omega⟩ = 0 ∧
      ∃ η : ℝ, |η| ≤ 2 * ((9032 * C : ℕ) : ℝ) * μ / (1 - 2 * ((9032 * C : ℕ) : ℝ) * μ) ∧
        res.sigma ⟨0, by dsimp [nonvacWitnessDims]; omega⟩ =
          (1 + η) * (P.eval.toEuclideanLin).singularValues 0 := by
  intro P μ ρ δ T r C res
  have hP_nn : P.IsNonneg := by
    intro k hk; rcases k with _ | _ | _ | k
    · exact ⟨fun p _ _ ↦ by dsimp [P, nonvacWitnessProd]; split_ifs <;> norm_num,
        fun p _ _ ↦ by dsimp [P, nonvacWitnessProd]; split_ifs <;> norm_num⟩
    · exact ⟨fun p _ _ ↦ by dsimp [P, nonvacWitnessProd]; split_ifs <;> norm_num,
        fun p _ _ ↦ by dsimp [P, nonvacWitnessProd]; split_ifs <;> norm_num⟩
    · exact ⟨fun _ _ _ ↦ zero_le_one, fun _ _ _ ↦ le_rfl⟩
    · omega
  have hP_eval : P.eval = of (fun (i : Fin (nonvacWitnessDims 0)) (j : Fin (nonvacWitnessDims 3)) ↦
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then (2 : ℝ)
      else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 4
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1
      else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 2 else 0) := by
    let F0 : BidiagFactor 3 2 ℝ :=
      ⟨false, 0, 2, (fun p ↦ if p = 0 then 2 else 1), (fun p ↦ if p = 0 then 1 else 0)⟩
    let F1 : BidiagFactor 2 2 ℝ :=
      ⟨true, 0, 2, (fun p ↦ if p = 0 then 1 else 0), (fun p ↦ if p = 0 then 2 else 0)⟩
    let F2 : BidiagFactor 2 3 ℝ := ⟨true, 0, 2, (fun _ ↦ 1), (fun _ ↦ 0)⟩
    have hch : P.eval = F0.eval * (F1.eval * F2.eval) := by
      change chainMatProd _ _ 0 3 _ = _
      rw [chainMatProd_succ_left _ _ (by omega), chainMatProd_succ_left _ _ (by omega),
        chainMatProd_succ_left _ _ (by omega), chainMatProd_self, Matrix.mul_one]
      rfl
    rw [hch]; ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h22 : (2 : ℝ) * 2 = 4 := by norm_num
    fin_cases i <;> fin_cases j <;>
      · erw [Matrix.of_apply]
        simp [F0, F1, F2, BidiagFactor.eval_def, Matrix.mul_apply, Fin.sum_univ_three,
          Fin.sum_univ_two, bilow_apply, biupp_apply, rectId_apply, h22]
  have hP_ne0 : P.eval ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h ⟨0, by dsimp [nonvacWitnessDims]; omega⟩)
      ⟨0, by dsimp [nonvacWitnessDims]; omega⟩
    rw [hP_eval] at h00
    change (2 : ℝ) = 0 at h00
    norm_num at h00
  have hP_rank : P.eval.rank = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.rank_le_iff_exists_eq_mul]
      refine ⟨of (fun (i : Fin (nonvacWitnessDims 0)) (_ : Fin 1) ↦
          if (i : ℕ) = 0 then (2 : ℝ) else if (i : ℕ) = 1 then 1 else 0),
        of (fun (_ : Fin 1) (j : Fin (nonvacWitnessDims 3)) ↦
          if (j : ℕ) = 0 then (1 : ℝ) else if (j : ℕ) = 1 then 2 else 0), ?_⟩
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_one, hP_eval]
      have h22 : (2 : ℝ) * 2 = 4 := by norm_num
      fin_cases i <;> fin_cases j <;> simp [h22]
    · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
      refine ⟨⟨fun _ ↦ ⟨0, by dsimp [nonvacWitnessDims]; omega⟩,
          fun a b h ↦ by simp [Subsingleton.elim a b]⟩,
        ⟨fun _ ↦ ⟨0, by dsimp [nonvacWitnessDims]; omega⟩,
          fun a b h ↦ by simp [Subsingleton.elim a b]⟩, ?_⟩
      rw [hP_eval, Matrix.det_fin_one]
      change (2 : ℝ) ≠ 0
      norm_num
  have hr_eq : r = 2 := by
    obtain ⟨hT3, hTmin⟩ := minDimCutIndex_spec nonvacWitnessDims 3
    have hle : r ≤ 2 := hTmin 1 (by omega)
    have hge : 2 ≤ r := by
      rcases (by omega : T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3) with h | h | h | h <;>
        simp [r, h, nonvacWitnessDims]
    omega
  have hμ : 0 < μ := by norm_num [μ]
  have hμ1 : μ < 1 := by norm_num [μ]
  have hρ : ρ.BoundedBy μ := (RoundEnv.boundedBy_iff ρ μ).mpr fun k ↦ by
    dsimp [ρ]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hδ : ∀ k, |δ k| ≤ μ := fun k ↦ by
    dsimp [δ]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hP_pairs : P.totalPairs = 6 := by
    have hsum : P.totalPairs =
        (P.factors 0).numPairs + (P.factors 1).numPairs + (P.factors 2).numPairs := by
      change (∑ k ∈ Finset.range 3, (P.factors k).numPairs) = _
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (P.factors 0).numPairs = 2 := rfl
    have h1 : (P.factors 1).numPairs = 2 := rfl
    have h2 : (P.factors 2).numPairs = 2 := rfl
    rw [hsum, h0, h1, h2]
  have hC_eq : C = 30 := by
    dsimp [C]; rw [hr_eq, hP_pairs]; simp [nonvacWitnessDims]
  have h2N : 2 * ((9032 * C : ℕ) : ℝ) * μ < 1 := by
    rw [hC_eq]; norm_num [μ]
  obtain ⟨hdefl_rk, _, _, _, hsv⟩ := overallSVDFL_accuracy hP_nn hμ hμ1 hρ hδ h2N
  have h0 := hsv ⟨0, by dsimp [nonvacWitnessDims]; omega⟩
  have h1 := hsv ⟨1, by dsimp [nonvacWitnessDims]; omega⟩
  have h2 := hsv ⟨2, by dsimp [nonvacWitnessDims]; omega⟩
  refine ⟨hP_nn, hP_eval, hP_ne0, by rw [hP_rank]; omega, hP_rank,
    by rw [hP_rank]; dsimp [nonvacWitnessDims]; omega, hr_eq,
    hμ, hμ1, hρ, hδ, h2N, hdefl_rk.trans hP_rank,
    h0.1.mpr (by rw [hP_rank]; exact Nat.zero_lt_one),
    (h1.2.1 (by rw [hP_rank])).1,
    (h2.2.1 (by rw [hP_rank]; decide)).1, h0.2.2.2⟩

end NonVacuityWitness

/-! ### 4. Section 5 Repeated-Node Structured Examples (`exp1.1`–`exp1.4`) -/

section Section5Examples

/-- Consecutive uniform block boundaries `rowStart k = k * s` for `n` runs of multiplicity `s`. -/
def uniformRunStart (n s : ℕ) : Fin (n + 1) → ℕ := fun k ↦ (k : ℕ) * s

@[simp]
theorem uniformRunStart_zero (n s : ℕ) : uniformRunStart n s 0 = 0 := by
  simp [uniformRunStart]

@[simp]
theorem uniformRunStart_last (n s : ℕ) : uniformRunStart n s (Fin.last n) = n * s := by
  simp [uniformRunStart]

theorem uniformRunStart_strictMono {n s : ℕ} (hs : 0 < s) : StrictMono (uniformRunStart n s) :=
  fun _ _ h ↦ Nat.mul_lt_mul_of_pos_right h hs

/-- Repeated node vector taking constant value `x k` on each block `[k * s, (k + 1) * s)`. -/
def uniformRepeatedNodes {n s : ℕ} (hs : 0 < s) {α : Type*} (x : Fin n → α) :
    Fin (n * s) → α :=
  fun i ↦ x (runIndex (uniformRunStart n s) (uniformRunStart_zero n s)
    (uniformRunStart_last n s) (uniformRunStart_strictMono hs) i)

theorem uniformRepeatedNodes_const {n s : ℕ} (hs : 0 < s) {α : Type*} (x : Fin n → α)
    (i : Fin (n * s)) :
    uniformRepeatedNodes hs x i =
      uniformRepeatedNodes hs x (runRep (uniformRunStart n s) (uniformRunStart_zero n s)
        (uniformRunStart_last n s) (uniformRunStart_strictMono hs) i) := by
  dsimp only [uniformRepeatedNodes]
  rw [runIndex_runStartEmb]

@[simp]
theorem uniformRepeatedNodes_runStartEmb {n s : ℕ} (hs : 0 < s) {α : Type*} (x : Fin n → α) :
    uniformRepeatedNodes hs x ∘
        runStartEmb (uniformRunStart n s) (uniformRunStart_last n s)
          (uniformRunStart_strictMono hs) = x := by
  ext k; simp [uniformRepeatedNodes, runIndex_runStartEmb]

/-- **Section 5 Structured Matrix Setup (`exp1.1`–`exp1.3`).** Positive strictly increasing nodes
on `(0, 1]` yield entrywise nonnegative repeated-node Cauchy, Vandermonde, Cauchy–Vandermonde,
and Bernstein–Vandermonde matrices factoring cleanly through `rowRepeatFactor` and the canonical
distinct-node matrices (`repeatedNode_*`), while `A₁ * A₁ᵀ * A₁` satisfies
`σ_i(A₁ * A₁ᵀ * A₁) = σ_i(A₁)^3` (`exp1.2`–`exp1.4`). -/
theorem section5_structured_setup {n m l s₁ s₂ : ℕ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    {x : Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    {y₀ : Fin l → ℝ} (hy0 : ∀ j, 0 < y₀ j)
    {y : Fin m → ℝ} (hxy : ∀ i j, 0 < x i + y j) :
    let rs := uniformRunStart n s₁
    let cs := uniformRunStart m s₂
    let cIdx := runIndex cs (uniformRunStart_zero m s₂) (uniformRunStart_last m s₂)
      (uniformRunStart_strictMono hs₂)
    let xRep := uniformRepeatedNodes hs₁ x
    let yRep := uniformRepeatedNodes hs₂ y
    let A_c := rectCauchyMatrix xRep yRep
    let A_v := repeatedVandermonde xRep cIdx
    let A_cv := cauchyVandermonde xRep y₀ cIdx
    let A_bv := bernsteinVandermonde xRep cIdx
    (∀ i j, 0 ≤ A_c i j) ∧ (∀ i j, 0 ≤ A_v i j) ∧
      (∀ i j, 0 ≤ A_cv i j) ∧ (∀ i j, 0 ≤ A_bv i j) ∧
      (A_c = rowRepeatFactor (n * s₁) n rs ℝ * rectCauchyMatrix x y *
        (rowRepeatFactor (m * s₂) m cs ℝ)ᵀ) ∧
      (A_v = rowRepeatFactor (n * s₁) n rs ℝ * repeatedVandermonde x id *
        (rowRepeatFactor (m * s₂) m cs ℝ)ᵀ) ∧
      (A_cv = rowRepeatFactor (n * s₁) n rs ℝ * cauchyVandermonde x y₀ id *
        (rowRepeatFactor (m * s₂) m cs ℝ)ᵀ) ∧
      (A_bv = rowRepeatFactor (n * s₁) n rs ℝ * bernsteinVandermonde x id *
        (rowRepeatFactor (m * s₂) m cs ℝ)ᵀ) ∧
      (∀ i : Fin (min (n * s₁) (m * s₂)),
        ((A_cv * A_cvᵀ * A_cv).toEuclideanLin).singularValues i =
          ((A_cv.toEuclideanLin).singularValues i) ^ 3) ∧
      (∀ i : Fin (min (n * s₁) (m * s₂)),
        ((A_v * A_vᵀ * A_v).toEuclideanLin).singularValues i =
          ((A_v.toEuclideanLin).singularValues i) ^ 3) := by
  intro rs cs cIdx xRep yRep A_c A_v A_cv A_bv
  have hx0' : ∀ i, 0 ≤ xRep i := fun i ↦ hx0 _
  have hx1' : ∀ i, xRep i ≤ 1 := fun i ↦ hx1 _
  have hxy' : ∀ i j, 0 < xRep i + yRep j := fun i j ↦ hxy _ _
  have hxy0' : ∀ i c, 0 < xRep i + y₀ c := fun i c ↦ add_pos_of_nonneg_of_pos (hx0' i) (hy0 c)
  have hc0 := uniformRunStart_zero m s₂
  have hcl := uniformRunStart_last m s₂
  have hcm := uniformRunStart_strictMono (n := m) hs₂
  have hr0 := uniformRunStart_zero n s₁
  have hrl := uniformRunStart_last n s₁
  have hrm := uniformRunStart_strictMono (n := n) hs₁
  refine ⟨rectCauchyMatrix_apply_nonneg hxy', repeatedVandermonde_apply_nonneg hx0' cIdx,
    cauchyVandermonde_apply_nonneg hx0' hxy0' cIdx,
    bernsteinVandermonde_apply_nonneg (fun i ↦ ⟨hx0' i, hx1' i⟩) cIdx, ?_, ?_, ?_, ?_,
    singularValues_mul_transpose_mul_self A_cv, singularValues_mul_transpose_mul_self A_v⟩
  · have h := repeatedNode_rectCauchyMatrix hr0 hrl hrm hc0 hcl hcm xRep yRep
      (uniformRepeatedNodes_const hs₁ x) (uniformRepeatedNodes_const hs₂ y)
    rwa [uniformRepeatedNodes_runStartEmb, uniformRepeatedNodes_runStartEmb] at h
  · have h := repeatedNode_repeatedVandermonde hr0 hrl hrm hc0 hcl hcm xRep
      (uniformRepeatedNodes_const hs₁ x)
    rwa [uniformRepeatedNodes_runStartEmb] at h
  · have h := repeatedNode_cauchyVandermonde hr0 hrl hrm hc0 hcl hcm xRep y₀
      (uniformRepeatedNodes_const hs₁ x)
    rwa [uniformRepeatedNodes_runStartEmb] at h
  · have h := repeatedNode_bernsteinVandermonde hr0 hrl hrm hc0 hcl hcm xRep
      (uniformRepeatedNodes_const hs₁ x)
    rwa [uniformRepeatedNodes_runStartEmb] at h

end Section5Examples

end
end Papers.arxiv_2510_10502
