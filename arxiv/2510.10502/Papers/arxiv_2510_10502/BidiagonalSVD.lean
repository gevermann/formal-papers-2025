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

public import Papers.arxiv_2510_10502.ChaseZeroCol
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.Interlacing

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deflated Full SVD Assembly, Golub–Kahan Inertia Bisection, and Triple-Product SVD

This module formalizes Section 4.3 (Algorithm 3) and Section 5 (Example 5.4) of Rong Huang and
Jungong Xue, *Exact deflation for accurate SVD computation of nonnegative bidiagonal products of
arbitrary rank* (`arXiv:2510.10502v1`), under standard Lean axioms:

1. Exact block-padded full SVD assembly (`padTopLeftOrthog`, `assembleDeflatedFullSVD`,
   `assembleDeflatedFullSVD_isFullSVD`) lifting the SVD of `Matrix.upperBidiag d e` to a full SVD
   of `A` with exact zero singular-value deflation at indices `≥ rBar`.
2. Genuine floating-point singular-value computation (`golubKahanNegCountFL`,
   `golubKahanNegCountFL_spec`, `bidiagSingularValuesFL`, `bidiagSingularValuesFL_pos`,
   `bidiagSingularValuesFL_singularValues_rel`) via Demmel–Kahan Golub–Kahan tridiagonal $L D L^T$
   inertia bisection using exclusively rounded floating-point operations.
3. Triple-product singular-value identity $\sigma_i(A_1 A_1^T A_1) = \sigma_i(A_1)^3$
   (`singularValues_mul_transpose_mul_self`, `singularValues_mul_transpose_mul_self_nat`).

## Main declarations

* `Papers.arxiv_2510_10502.padTopLeftOrthog`,
  `Papers.arxiv_2510_10502.padTopLeftOrthog_mem_orthogonalGroup`
* `Papers.arxiv_2510_10502.assembleDeflatedFullSVD`,
  `Papers.arxiv_2510_10502.assembleDeflatedFullSVD_isFullSVD`
* `Papers.arxiv_2510_10502.sylvester_inertia_neg_card`,
  `Papers.arxiv_2510_10502.golubKahanNegCountFL`,
  `Papers.arxiv_2510_10502.golubKahanNegCountFL_spec`
* `Papers.arxiv_2510_10502.bidiagSingularValuesFL`,
  `Papers.arxiv_2510_10502.bidiagSingularValuesFL_pos`,
  `Papers.arxiv_2510_10502.bidiagSingularValuesFL_singularValues_rel`
* `Papers.arxiv_2510_10502.singularValues_mul_transpose_mul_self`,
  `Papers.arxiv_2510_10502.singularValues_mul_transpose_mul_self_nat`

## Source correspondence & errata

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 4.3
  (Algorithm 3 `\label{nbp}`, lines 838–849, 903–904) and Section 5 (Example 5.4, line 1128).
* Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

/-! ### 1. Exact block-padded full SVD assembly -/

section DeflatedSVDAssembly

/-- Block-diagonal orthogonal padding $\mathrm{diag}(Q, I_{n - r})$ on `Fin n × Fin n` (`r ≤ n`). -/
def padTopLeftOrthog {r n : ℕ} (_hr : r ≤ n) (Q : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  of fun (i j : Fin n) ↦
    if hi : (i : ℕ) < r then if hj : (j : ℕ) < r then Q ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if (i : ℕ) = (j : ℕ) then 1 else 0

/-- Definitional expansion of `padTopLeftOrthog`. -/
theorem padTopLeftOrthog_def {r n : ℕ} (hr : r ≤ n) (Q : Matrix (Fin r) (Fin r) ℝ) :
    padTopLeftOrthog hr Q = of fun (i j : Fin n) ↦
      if hi : (i : ℕ) < r then if hj : (j : ℕ) < r then Q ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if (i : ℕ) = (j : ℕ) then 1 else 0 := by rfl

@[simp, grind =]
theorem padTopLeftOrthog_apply {r n : ℕ} (hr : r ≤ n) (Q : Matrix (Fin r) (Fin r) ℝ)
    (i j : Fin n) : padTopLeftOrthog hr Q i j =
      if hi : (i : ℕ) < r then if hj : (j : ℕ) < r then Q ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if (i : ℕ) = (j : ℕ) then 1 else 0 := by rfl

private lemma sum_dite_lt_eq_sum_fin {r n : ℕ} (hr : r ≤ n) (f : Fin r → ℝ) :
    (∑ k : Fin n, if hk : (k : ℕ) < r then f ⟨k, hk⟩ else 0) = ∑ p : Fin r, f p := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun k : Fin n ↦ (k : ℕ) < r)
    (fun k _ hne ↦ by by_contra h; exact hne (by simp [h]))]
  refine (Finset.sum_bij (fun (p : Fin r) _ ↦ Fin.castLE hr p)
    (fun p _ ↦ by simp [p.2]) (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun k hk ↦ ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun p _ ↦ by simp [p.2])).symm

@[simp]
theorem padTopLeftOrthog_one {r n : ℕ} (hr : r ≤ n) :
    padTopLeftOrthog hr (1 : Matrix (Fin r) (Fin r) ℝ) = 1 := by
  ext i j; rw [padTopLeftOrthog_apply, Matrix.one_apply]
  by_cases hi : (i : ℕ) < r
  · rw [dite_eq_left hi]; by_cases hj : (j : ℕ) < r
    · rw [dite_eq_left hj, Matrix.one_apply]; simp [Fin.ext_iff]
    · rw [dite_eq_right hj]; simp [Fin.ext_iff]; omega
  · rw [dite_eq_right hi]; simp [Fin.ext_iff]

@[simp]
theorem padTopLeftOrthog_transpose {r n : ℕ} (hr : r ≤ n) (Q : Matrix (Fin r) (Fin r) ℝ) :
    (padTopLeftOrthog hr Q)ᵀ = padTopLeftOrthog hr Qᵀ := by
  ext i j; simp only [transpose_apply, padTopLeftOrthog_apply]
  by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r
  · simp [hi, hj]
  · simp [hi, hj]; omega
  · simp [hi, hj]; omega
  · simp [hi, hj, eq_comm]

theorem padTopLeftOrthog_mul {r n : ℕ} (hr : r ≤ n) (Q₁ Q₂ : Matrix (Fin r) (Fin r) ℝ) :
    padTopLeftOrthog hr Q₁ * padTopLeftOrthog hr Q₂ = padTopLeftOrthog hr (Q₁ * Q₂) := by
  ext i j; rw [Matrix.mul_apply, padTopLeftOrthog_apply]
  by_cases hi : (i : ℕ) < r
  · rw [dite_eq_left hi]; by_cases hj : (j : ℕ) < r
    · rw [dite_eq_left hj, Matrix.mul_apply,
        ← sum_dite_lt_eq_sum_fin hr (fun p ↦ Q₁ ⟨i, hi⟩ p * Q₂ p ⟨j, hj⟩)]
      exact Finset.sum_congr rfl fun k _ ↦ by
        by_cases hk : (k : ℕ) < r <;> simp [padTopLeftOrthog_apply, hi, hj, hk]
    · rw [dite_eq_right hj]; exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases hk : (k : ℕ) < r <;> simp [padTopLeftOrthog_apply, hi, hj, hk]
  · rw [dite_eq_right hi, Finset.sum_eq_single i (fun k _ hk ↦ by
        simp [padTopLeftOrthog_apply, hi, show (i : ℕ) ≠ (k : ℕ) from fun e ↦ hk (Fin.ext e.symm)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [padTopLeftOrthog_apply, hi]

/-- Block-diagonal padding preserves membership in `Matrix.orthogonalGroup`. -/
theorem padTopLeftOrthog_mem_orthogonalGroup {r n : ℕ} (hr : r ≤ n)
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    padTopLeftOrthog hr Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hQ ⊢
  rw [padTopLeftOrthog_transpose, padTopLeftOrthog_mul, hQ, padTopLeftOrthog_one]

private lemma padTopLeftOrthog_mul_rectId {r n : ℕ} (hr : r ≤ n) (Q : Matrix (Fin r) (Fin r) ℝ) :
    padTopLeftOrthog hr Q * rectId n r ℝ = rectId n r ℝ * Q := by
  ext i p; rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (Fin.castLE hr p)
    (fun k _ hk ↦ by simp [rectId_apply, show (k : ℕ) ≠ (p : ℕ) from fun e ↦ hk (Fin.ext e)])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [Fin.val_castLE, rectId_apply, ↓reduceIte, mul_one, padTopLeftOrthog_apply, p.2,
    ↓reduceDIte]
  by_cases hi : (i : ℕ) < r
  · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i, hi⟩
      (fun q _ hq ↦ by simp [show (i : ℕ) ≠ (q : ℕ) from fun e ↦ hq (Fin.ext e.symm)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · rw [dite_eq_right hi, ite_eq_right_iff.mpr (by have := p.2; omega)]
    exact (Finset.sum_eq_zero fun (q : Fin r) _ ↦ by
      rw [ite_eq_right_iff.mpr (by have := q.2; omega), zero_mul]).symm

/-- Full SVD assembly from deflated orthogonal factors `(G, V)` and full-rank `rBar × rBar` upper
bidiagonal core `Matrix.upperBidiag d e` (Algorithm 3). -/
noncomputable def assembleDeflatedFullSVD {n₀ n_K rBar : ℕ} (hr0 : rBar ≤ n₀) (hrK : rBar ≤ n_K)
    (G : Matrix (Fin n₀) (Fin n₀) ℝ) (V : Matrix (Fin n_K) (Fin n_K) ℝ)
    (d : Fin rBar → ℝ) (e : Fin (rBar - 1) → ℝ) : Matrix.FullSVD n₀ n_K :=
  let D_bar := Matrix.canonicalFullSVD (Matrix.upperBidiag d e)
  { U := G * padTopLeftOrthog hr0 D_bar.U
    s := fun i ↦ if hi : (i : ℕ) < rBar then D_bar.s ⟨i, Nat.lt_min.mpr ⟨hi, hi⟩⟩ else 0
    V := V * padTopLeftOrthog hrK D_bar.V }

/-- Definitional expansion of `assembleDeflatedFullSVD`. -/
theorem assembleDeflatedFullSVD_def {n₀ n_K rBar : ℕ} (hr0 : rBar ≤ n₀) (hrK : rBar ≤ n_K)
    (G : Matrix (Fin n₀) (Fin n₀) ℝ) (V : Matrix (Fin n_K) (Fin n_K) ℝ)
    (d : Fin rBar → ℝ) (e : Fin (rBar - 1) → ℝ) :
    assembleDeflatedFullSVD hr0 hrK G V d e =
      let D_bar := Matrix.canonicalFullSVD (Matrix.upperBidiag d e)
      { U := G * padTopLeftOrthog hr0 D_bar.U
        s := fun i ↦ if hi : (i : ℕ) < rBar then D_bar.s ⟨i, Nat.lt_min.mpr ⟨hi, hi⟩⟩ else 0
        V := V * padTopLeftOrthog hrK D_bar.V } := by rfl

@[simp]
theorem assembleDeflatedFullSVD_U {n₀ n_K rBar : ℕ} (hr0 : rBar ≤ n₀) (hrK : rBar ≤ n_K)
    (G : Matrix (Fin n₀) (Fin n₀) ℝ) (V : Matrix (Fin n_K) (Fin n_K) ℝ)
    (d : Fin rBar → ℝ) (e : Fin (rBar - 1) → ℝ) : (assembleDeflatedFullSVD hr0 hrK G V d e).U =
      G * padTopLeftOrthog hr0 (Matrix.canonicalFullSVD (Matrix.upperBidiag d e)).U := by rfl

@[simp]
theorem assembleDeflatedFullSVD_s {n₀ n_K rBar : ℕ} (hr0 : rBar ≤ n₀) (hrK : rBar ≤ n_K)
    (G : Matrix (Fin n₀) (Fin n₀) ℝ) (V : Matrix (Fin n_K) (Fin n_K) ℝ)
    (d : Fin rBar → ℝ) (e : Fin (rBar - 1) → ℝ) (i : Fin (min n₀ n_K)) :
    (assembleDeflatedFullSVD hr0 hrK G V d e).s i = if hi : (i : ℕ) < rBar then
      (Matrix.canonicalFullSVD (Matrix.upperBidiag d e)).s
        ⟨i, Nat.lt_min.mpr ⟨hi, hi⟩⟩ else 0 := by rfl

@[simp]
theorem assembleDeflatedFullSVD_V {n₀ n_K rBar : ℕ} (hr0 : rBar ≤ n₀) (hrK : rBar ≤ n_K)
    (G : Matrix (Fin n₀) (Fin n₀) ℝ) (V : Matrix (Fin n_K) (Fin n_K) ℝ)
    (d : Fin rBar → ℝ) (e : Fin (rBar - 1) → ℝ) : (assembleDeflatedFullSVD hr0 hrK G V d e).V =
      V * padTopLeftOrthog hrK (Matrix.canonicalFullSVD (Matrix.upperBidiag d e)).V := by rfl

private lemma rank_upperBidiag_of_pos {rBar : ℕ} {d : Fin rBar → ℝ}
    (hd : ∀ p, 0 < d p) (e : Fin (rBar - 1) → ℝ) : (Matrix.upperBidiag d e).rank = rBar := by
  let B := Matrix.upperBidiag d e
  refine le_antisymm ((Matrix.rank_le_card_height B).trans_eq (Fintype.card_fin rBar)) ?_
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨Function.Embedding.refl _, Function.Embedding.refl _, ?_⟩
  rw [Function.Embedding.coe_refl, Matrix.submatrix_id_id, Matrix.det_upperBidiag]
  exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ (hd p).ne'

private lemma singularValues_upperBidiag_pos {rBar : ℕ} {d : Fin rBar → ℝ}
    (hd : ∀ p, 0 < d p) (e : Fin (rBar - 1) → ℝ) (p : Fin rBar) :
    0 < ((Matrix.upperBidiag d e).toEuclideanLin).singularValues p := by
  let B := Matrix.upperBidiag d e; have hD := Matrix.isFullSVD_canonicalFullSVD B
  let q : Fin (min rBar rBar) := ⟨p, Nat.lt_min.mpr ⟨p.2, p.2⟩⟩
  have hpos : 0 < (Matrix.canonicalFullSVD B).toThin.s q :=
    (hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank q).mpr
      (by rw [rank_upperBidiag_of_pos hd e]; exact p.2)
  rwa [Matrix.FullSVD.toThin_s, hD.singularValues_eq q] at hpos

/-- **Correctness of `assembleDeflatedFullSVD`.** When `G, V` are orthogonal, `d > 0`, and
`Gᵀ * A * V` equals the zero-padded `rBar × rBar` bidiagonal block `upperBidiag d e`,
`assembleDeflatedFullSVD` is a valid `FullSVD` of `A`, `A.rank = rBar`, all singular values at
indices `≥ rBar` vanish identically, and the first `rBar` singular values match those of
`upperBidiag d e`. -/
theorem assembleDeflatedFullSVD_isFullSVD {n₀ n_K rBar : ℕ}
    (hr0 : rBar ≤ n₀) (hrK : rBar ≤ n_K) {A : Matrix (Fin n₀) (Fin n_K) ℝ}
    {G : Matrix (Fin n₀) (Fin n₀) ℝ} {V : Matrix (Fin n_K) (Fin n_K) ℝ}
    (hG : G ∈ Matrix.orthogonalGroup (Fin n₀) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n_K) ℝ)
    {d : Fin rBar → ℝ} (hd : ∀ p, 0 < d p) (e : Fin (rBar - 1) → ℝ)
    (hrel : Gᵀ * A * V = rectId n₀ rBar ℝ * Matrix.upperBidiag d e * rectId rBar n_K ℝ) :
    let D := assembleDeflatedFullSVD hr0 hrK G V d e
    D.IsFullSVD A ∧ (∀ i : Fin (min n₀ n_K), D.s i = (A.toEuclideanLin).singularValues i) ∧
      A.rank = rBar ∧
      (∀ i : Fin (min n₀ n_K), 0 < (A.toEuclideanLin).singularValues i ↔ (i : ℕ) < rBar) ∧
      (∀ i : Fin (min n₀ n_K), rBar ≤ (i : ℕ) → (A.toEuclideanLin).singularValues i = 0) ∧
      (∀ p : Fin rBar, (A.toEuclideanLin).singularValues p =
        ((Matrix.upperBidiag d e).toEuclideanLin).singularValues p) := by
  intro D; let B := Matrix.upperBidiag d e; let D_bar := Matrix.canonicalFullSVD B
  have hD_bar : D_bar.IsFullSVD B := Matrix.isFullSVD_canonicalFullSVD B
  rcases (Matrix.FullSVD.isFullSVD_iff D_bar B).mp hD_bar with
    ⟨hU_bar, hV_bar, hs_nn, hs_anti, hB_eval⟩
  have hGGt : G * Gᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n₀) ℝ).mp hG
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n_K) ℝ).mp hV
  have hA_eq : A = G * (rectId n₀ rBar ℝ * B * rectId rBar n_K ℝ) * Vᵀ := by
    calc A = (G * Gᵀ) * A * (V * Vᵀ) := by rw [hGGt, hVVt, Matrix.one_mul, Matrix.mul_one]
      _ = G * (Gᵀ * A * V) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = G * (rectId n₀ rBar ℝ * B * rectId rBar n_K ℝ) * Vᵀ := by rw [hrel]
  have hsig_pad : D.sigmaMatrix = rectId n₀ rBar ℝ * D_bar.sigmaMatrix * rectId rBar n_K ℝ := by
    ext i j; rw [Matrix.FullSVD.sigmaMatrix_apply, Matrix.mul_assoc, Matrix.mul_apply]
    by_cases hi : (i : ℕ) < rBar
    · rw [Finset.sum_eq_single ⟨i, hi⟩ (fun p _ hp ↦ by rw [rectId_apply,
          ite_eq_right_iff.mpr (fun c ↦ absurd (Fin.ext c.symm) hp), zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [rectId_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul, Matrix.mul_apply]
      by_cases hj : (j : ℕ) < rBar
      · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun q _ hq ↦ by rw [rectId_apply,
            ite_eq_right_iff.mpr (fun c ↦ absurd (Fin.ext c) hq), mul_zero])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        rw [rectId_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one,
          Matrix.FullSVD.sigmaMatrix_apply]
        by_cases hij : (i : ℕ) = (j : ℕ)
        · rw [dite_eq_left hij, dite_eq_left hij]; dsimp only [D, D_bar, B]
          rw [assembleDeflatedFullSVD_s, dite_eq_left hi]
        · rw [dite_eq_right hij, dite_eq_right hij]
      · rw [Finset.sum_eq_zero fun q _ ↦ by
          rw [rectId_apply, ite_eq_right_iff.mpr (by have := q.2; omega), mul_zero]]
        rw [dite_eq_right (by omega)]
    · rw [Finset.sum_eq_zero fun p _ ↦ by
        rw [rectId_apply, ite_eq_right_iff.mpr (by have := p.2; omega), zero_mul]]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [dite_eq_left hij]; dsimp only [D]; rw [assembleDeflatedFullSVD_s, dite_eq_right hi]
      · rw [dite_eq_right hij]
  have hV_pad : rectId rBar n_K ℝ * (padTopLeftOrthog hrK D_bar.V)ᵀ =
      D_bar.Vᵀ * rectId rBar n_K ℝ := by
    rw [← rectId_transpose n_K rBar, ← Matrix.transpose_mul, padTopLeftOrthog_mul_rectId,
      Matrix.transpose_mul, rectId_transpose]
  have hD_isFull : D.IsFullSVD A := by
    rw [Matrix.FullSVD.isFullSVD_iff]
    refine ⟨Submonoid.mul_mem _ hG (padTopLeftOrthog_mem_orthogonalGroup hr0 hU_bar),
      Submonoid.mul_mem _ hV (padTopLeftOrthog_mem_orthogonalGroup hrK hV_bar),
      fun i ↦ by
        dsimp only [D]; rw [assembleDeflatedFullSVD_s]; split_ifs; exacts [hs_nn _, le_rfl],
      fun i j hij ↦ ?_, ?_⟩
    · dsimp only [D]; rw [assembleDeflatedFullSVD_s, assembleDeflatedFullSVD_s]
      split_ifs with hj hi hi
      · exact hs_anti (Fin.mk_le_mk.mpr hij)
      · have : (i : ℕ) ≤ (j : ℕ) := hij; omega
      · exact hs_nn _
      · exact le_rfl
    · rw [Matrix.FullSVD.eval_def, hsig_pad]; dsimp only [D]
      rw [assembleDeflatedFullSVD_U, assembleDeflatedFullSVD_V, Matrix.transpose_mul, hA_eq,
        hB_eval, Matrix.FullSVD.eval_def]
      calc G * (rectId n₀ rBar ℝ * (D_bar.U * D_bar.sigmaMatrix * D_bar.Vᵀ) *
            rectId rBar n_K ℝ) * Vᵀ
          = G * ((rectId n₀ rBar ℝ * D_bar.U) * D_bar.sigmaMatrix *
            (D_bar.Vᵀ * rectId rBar n_K ℝ)) * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = G * ((padTopLeftOrthog hr0 D_bar.U * rectId n₀ rBar ℝ) * D_bar.sigmaMatrix *
            (rectId rBar n_K ℝ * (padTopLeftOrthog hrK D_bar.V)ᵀ)) * Vᵀ := by
            rw [padTopLeftOrthog_mul_rectId, hV_pad]
        _ = G * padTopLeftOrthog hr0 D_bar.U *
            (rectId n₀ rBar ℝ * D_bar.sigmaMatrix * rectId rBar n_K ℝ) *
            ((padTopLeftOrthog hrK D_bar.V)ᵀ * Vᵀ) := by simp only [Matrix.mul_assoc]
  have hs_eq : ∀ i : Fin (min n₀ n_K), D.s i = (A.toEuclideanLin).singularValues i :=
    fun i ↦ hD_isFull.singularValues_eq i
  have hpos_iff : ∀ i : Fin (min n₀ n_K),
      0 < (A.toEuclideanLin).singularValues i ↔ (i : ℕ) < rBar := fun i ↦ by
    rw [← hs_eq i]; dsimp only [D]; rw [assembleDeflatedFullSVD_s]
    by_cases hi : (i : ℕ) < rBar
    · rw [dite_eq_left hi, hD_bar.singularValues_eq]
      exact iff_of_true (singularValues_upperBidiag_pos hd e ⟨i, hi⟩) hi
    · rw [dite_eq_right hi]; simp [hi]
  have hrank : A.rank = rBar := by
    rw [← hD_isFull.toOrderedThinSVD.card_pos_eq_rank, Matrix.FullSVD.toThin_s]
    have hfilt : (Finset.univ.filter fun i : Fin (min n₀ n_K) ↦ 0 < D.s i) =
        Finset.univ.filter (fun i : Fin (min n₀ n_K) ↦ (i : ℕ) < rBar) := by
      ext i; simp [hs_eq i, hpos_iff i]
    rw [hfilt, Fin.card_filter_val_lt, min_eq_right (Nat.le_min.mpr ⟨hr0, hrK⟩)]
  refine ⟨hD_isFull, hs_eq, hrank, hpos_iff, fun i hi ↦ ?_, fun p ↦ ?_⟩
  · exact le_antisymm (not_lt.mp (by rw [hpos_iff]; omega)) (LinearMap.singularValues_nonneg _ _)
  · let i : Fin (min n₀ n_K) := ⟨p, Nat.lt_min.mpr ⟨p.2.trans_le hr0, p.2.trans_le hrK⟩⟩
    have h1 := (hs_eq i).symm; dsimp only [i, D] at h1
    rw [h1, assembleDeflatedFullSVD_s, dite_eq_left p.2]
    exact hD_bar.singularValues_eq ⟨p, Nat.lt_min.mpr ⟨p.2, p.2⟩⟩

end DeflatedSVDAssembly

/-! ### 2. Sylvester inertia and shifted Golub–Kahan negative-eigenvalue count -/

section SylvesterAndGolubKahan

private lemma card_neg_le_of_diag_congr {M₁ M₂ : ℕ} {q : Fin M₁ → ℝ} {p : Fin M₂ → ℝ}
    (C : Matrix (Fin M₁) (Fin M₂) ℝ) (hC : Matrix.diagonal q = C * Matrix.diagonal p * Cᵀ) :
    (Finset.univ.filter fun k : Fin M₁ ↦ q k < 0).card ≤
      (Finset.univ.filter fun j : Fin M₂ ↦ p j < 0).card := by
  classical
  let Sq := {k : Fin M₁ // q k < 0}; let Sp := {j : Fin M₂ // p j < 0}
  let extVec : (Sq → ℝ) →ₗ[ℝ] (Fin M₁ → ℝ) :=
    { toFun := fun v k ↦ if hk : q k < 0 then v ⟨k, hk⟩ else 0
      map_add' := fun v w ↦ by ext k; by_cases hk : q k < 0 <;> simp [hk]
      map_smul' := fun c v ↦ by ext k; by_cases hk : q k < 0 <;> simp [hk] }
  let resVec : (Fin M₂ → ℝ) →ₗ[ℝ] (Sp → ℝ) := ⟨⟨fun y j ↦ y j.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hinj : Function.Injective (resVec.comp ((Matrix.mulVecLin Cᵀ).comp extVec)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv0
    by_contra hv; obtain ⟨k₀, hvk₀⟩ := Function.ne_iff.mp hv
    let x : Fin M₁ → ℝ := extVec v; let y : Fin M₂ → ℝ := Cᵀ *ᵥ x
    have hquad_eq : dotProduct x (Matrix.diagonal q *ᵥ x) =
        dotProduct y (Matrix.diagonal p *ᵥ y) := by
      have hxv : x ᵥ* C = y := by rw [← Matrix.transpose_transpose C, Matrix.vecMul_transpose]
      rw [hC, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, hxv]
    have hle_k : ∀ k : Fin M₁, x k * (Matrix.diagonal q *ᵥ x) k ≤ 0 := fun k ↦ by
      rw [Matrix.mulVec_diagonal]; dsimp [x, extVec]
      by_cases hk : q k < 0
      · rw [dite_eq_left hk, show v ⟨k, hk⟩ * (q k * v ⟨k, hk⟩) = q k * (v ⟨k, hk⟩) ^ 2 by ring]
        exact mul_nonpos_of_nonpos_of_nonneg hk.le (sq_nonneg _)
      · rw [dite_eq_right hk, zero_mul]
    have hterm_lt : x k₀.1 * (Matrix.diagonal q *ᵥ x) k₀.1 < 0 := by
      rw [Matrix.mulVec_diagonal]; dsimp [x, extVec]
      rw [dite_eq_left k₀.2, show v k₀ * (q k₀.1 * v k₀) = q k₀.1 * (v k₀) ^ 2 by ring]
      exact mul_neg_of_neg_of_pos k₀.2 (sq_pos_of_ne_zero hvk₀)
    have hquad_lt : dotProduct x (Matrix.diagonal q *ᵥ x) < 0 := by
      change ∑ k : Fin M₁, x k * (Matrix.diagonal q *ᵥ x) k < 0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀.1)]
      exact add_neg_of_neg_of_nonpos hterm_lt (Finset.sum_nonpos fun k _ ↦ hle_k k)
    have hquad_nn : 0 ≤ dotProduct y (Matrix.diagonal p *ᵥ y) := by
      change 0 ≤ ∑ j : Fin M₂, y j * (Matrix.diagonal p *ᵥ y) j
      refine Finset.sum_nonneg fun j _ ↦ ?_; rw [Matrix.mulVec_diagonal]
      by_cases hj : p j < 0
      · have hyj : y j = 0 := congrFun hv0 ⟨j, hj⟩; rw [hyj, zero_mul]
      · rw [show y j * (p j * y j) = p j * (y j) ^ 2 by ring]
        exact mul_nonneg (not_lt.mp hj) (sq_nonneg _)
    linarith
  simpa [Module.finrank_pi, Sq, Sp, Fintype.card_subtype] using
    LinearMap.finrank_le_finrank_of_injective hinj

private lemma card_neg_eq_of_diag_congr {M : ℕ} {q p : Fin M → ℝ}
    (C : Matrix (Fin M) (Fin M) ℝ) (hC_det : IsUnit C.det)
    (hC : Matrix.diagonal q = C * Matrix.diagonal p * Cᵀ) :
    (Finset.univ.filter fun k : Fin M ↦ q k < 0).card =
      (Finset.univ.filter fun j : Fin M ↦ p j < 0).card := by
  refine le_antisymm (card_neg_le_of_diag_congr C hC) (card_neg_le_of_diag_congr C⁻¹ ?_)
  have h1 : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hC_det
  have h2 : Cᵀ * (C⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  calc Matrix.diagonal p = (C⁻¹ * C) * Matrix.diagonal p * (Cᵀ * (C⁻¹)ᵀ) := by
        rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    _ = C⁻¹ * (C * Matrix.diagonal p * Cᵀ) * (C⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
    _ = C⁻¹ * Matrix.diagonal q * (C⁻¹)ᵀ := by rw [hC]

/-- **Sylvester's law of inertia (negative-eigenvalue count).** Under invertible congruence
`H = L * diagonal p * Lᵀ`, the count of strictly negative eigenvalues of `H` equals the count of
strictly negative entries of `p`. -/
theorem sylvester_inertia_neg_card {M : ℕ} {H L : Matrix (Fin M) (Fin M) ℝ}
    (hH : H.IsHermitian) (hL : IsUnit L.det) (p : Fin M → ℝ)
    (hHL : H = L * Matrix.diagonal p * Lᵀ) :
    (Finset.univ.filter fun k : Fin (Fintype.card (Fin M)) ↦ hH.eigenvaluesInc k < 0).card =
      (Finset.univ.filter fun j : Fin M ↦ p j < 0).card := by
  let U : Matrix (Fin M) (Fin M) ℝ := (hH.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)
  have hUtU : Uᵀ * U = 1 :=
    mul_eq_one_comm.mp ((Matrix.mem_orthogonalGroup_iff (Fin M) ℝ).mp hH.eigenvectorUnitary.2)
  have hspec : H = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  have hdiag_eq : Matrix.diagonal hH.eigenvalues = (Uᵀ * L) * Matrix.diagonal p * (Uᵀ * L)ᵀ := by
    calc Matrix.diagonal hH.eigenvalues
        = (Uᵀ * U) * Matrix.diagonal hH.eigenvalues * (Uᵀ * U) := by
          rw [hUtU, Matrix.one_mul, Matrix.mul_one]
      _ = Uᵀ * (U * Matrix.diagonal hH.eigenvalues * Uᵀ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * (L * Matrix.diagonal p * Lᵀ) * U := by rw [← hspec, hHL]
      _ = (Uᵀ * L) * Matrix.diagonal p * (Uᵀ * L)ᵀ := by
          rw [Matrix.transpose_mul Uᵀ L, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
  have hUt_unit : IsUnit Uᵀ.det :=
    isUnit_iff_exists_inv.mpr ⟨U.det, by rw [← Matrix.det_mul, hUtU, Matrix.det_one]⟩
  have hUL_unit : IsUnit (Uᵀ * L).det := by rw [Matrix.det_mul]; exact hUt_unit.mul hL
  rw [← card_neg_eq_of_diag_congr (Uᵀ * L) hUL_unit hdiag_eq]
  have hrev : (Finset.univ.filter fun k : Fin (Fintype.card (Fin M)) ↦
        hH.eigenvaluesInc k < 0).card =
      (Finset.univ.filter fun k : Fin (Fintype.card (Fin M)) ↦ hH.eigenvalues₀ k < 0).card := by
    apply Finset.card_bij (fun k _ ↦ k.rev)
    · intro k hk; rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ _, by simpa [Matrix.IsHermitian.eigenvaluesInc_def] using hk.2⟩
    · intro _ _ _ _ h; exact Fin.rev_inj.mp h
    · intro k hk; rw [Finset.mem_filter] at hk
      refine ⟨k.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev k⟩
      simpa [Matrix.IsHermitian.eigenvaluesInc_def, Fin.rev_rev] using hk.2
  rw [hrev]
  have hroots : Multiset.map hH.eigenvalues₀ Finset.univ.val =
      Multiset.map hH.eigenvalues Finset.univ.val := by
    simpa [Function.comp_def] using
      hH.roots_charpoly_eq_eigenvalues₀.symm.trans hH.roots_charpoly_eq_eigenvalues
  have hcnt := congrArg (Multiset.countP (· < (0 : ℝ))) hroots
  simpa only [Multiset.countP_eq_card_filter, Multiset.filter_map, Function.comp_def,
    Multiset.card_map, ← Finset.filter_val, ← Finset.card_def] using hcnt

private lemma golubKahan_shift_congr_neg_card {rBar : ℕ} (B : Matrix (Fin rBar) (Fin rBar) ℝ)
    {τ : ℝ} (hτ : 0 < τ) {C : Matrix (Fin (2 * rBar)) (Fin (2 * rBar)) ℝ} (hC : IsUnit C.det)
    {piv : Fin (2 * rBar) → ℝ}
    (hG : Matrix.golubKahanMatrix B - τ • (1 : Matrix (Fin (2 * rBar)) (Fin (2 * rBar)) ℝ) =
      C * Matrix.diagonal piv * Cᵀ) :
    (Finset.univ.filter fun m : Fin (2 * rBar) ↦ piv m < 0).card =
      rBar + (Finset.univ.filter fun j : Fin rBar ↦
        (B.toEuclideanLin).singularValues j < τ).card := by
  let D := Matrix.canonicalFullSVD B
  have hD : D.IsFullSVD B := Matrix.isFullSVD_canonicalFullSVD B
  rcases (Matrix.FullSVD.isFullSVD_iff D B).mp hD with ⟨hU, hV, hs_nn, _, hBeval⟩
  let σ : Fin rBar → ℝ := fun j ↦ D.s ⟨j, Nat.lt_min.mpr ⟨j.2, j.2⟩⟩
  have hσ_eq : ∀ j : Fin rBar, σ j = (B.toEuclideanLin).singularValues j :=
    fun j ↦ hD.singularValues_eq ⟨j, Nat.lt_min.mpr ⟨j.2, j.2⟩⟩
  have hsig : D.sigmaMatrix = Matrix.diagonal σ := by
    ext i j; rw [Matrix.FullSVD.sigmaMatrix_apply]
    by_cases h : (i : ℕ) = (j : ℕ)
    · rcases Fin.ext h with rfl; simp [σ]
    · simp [h, Matrix.diagonal_apply_ne _ (fun e ↦ h (congrArg Fin.val e))]
  have hB_diag : B = D.U * Matrix.diagonal σ * D.Vᵀ := by
    rw [hBeval, Matrix.FullSVD.eval_def, hsig]
  have hUtU : D.Uᵀ * D.U = 1 := mul_eq_one_comm.mp ((Matrix.mem_orthogonalGroup_iff _ _).mp hU)
  have hVtV : D.Vᵀ * D.V = 1 := mul_eq_one_comm.mp ((Matrix.mem_orthogonalGroup_iff _ _).mp hV)
  rcases Matrix.golubKahan_svd_spectral B D.U D.V σ hB_diag hUtU hVtV with ⟨_, hQQt, -, -, hGK_eq⟩
  set Q := (1 / Real.sqrt 2) • Matrix.fromBlocks D.U D.U (-D.V) D.V
  set P := Matrix.perfectShuffleMatrix rBar ℝ
  let eSum : Fin rBar ⊕ Fin rBar ≃ Fin (2 * rBar) :=
    finSumFinEquiv.trans (finCongr (Nat.two_mul rBar).symm)
  let E : Matrix (Fin rBar ⊕ Fin rBar) (Fin (2 * rBar)) ℝ :=
    of fun r c ↦ if eSum r = c then 1 else 0
  have hEEt : E * Eᵀ = 1 := by
    ext r s; rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [E, transpose_apply, of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ (eSum s)]; simp [eSum.injective.eq_iff]
  let W : Matrix (Fin (2 * rBar)) (Fin (2 * rBar)) ℝ := P * Q * E
  have hWWt : W * Wᵀ = 1 := by
    dsimp only [W]; rw [Matrix.transpose_mul, Matrix.transpose_mul]
    calc P * Q * E * (Eᵀ * (Qᵀ * Pᵀ))
        = P * (Q * (E * Eᵀ) * Qᵀ) * Pᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hEEt, Matrix.mul_one, hQQt, Matrix.mul_one,
          Matrix.perfectShuffleMatrix_mul_transpose]
  have hW_unit : IsUnit W.det :=
    isUnit_iff_exists_inv.mpr ⟨Wᵀ.det, by rw [← Matrix.det_mul, hWWt, Matrix.det_one]⟩
  let qGK : Fin (2 * rBar) → ℝ :=
    fun m ↦ Sum.elim (fun i ↦ -σ i - τ) (fun i ↦ σ i - τ) (eSum.symm m)
  have hE_diag : E * Matrix.diagonal (fun m ↦ Sum.elim (fun i ↦ -σ i) σ (eSum.symm m)) * Eᵀ =
      Matrix.diagonal (Sum.elim (fun i ↦ -σ i) σ) := by
    ext r s; rw [Matrix.mul_apply, Finset.sum_eq_single (eSum s)
      (fun m _ hm ↦ by simp [E, mul_diagonal, show eSum s ≠ m from fun h ↦ hm h.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [mul_diagonal, E, transpose_apply, of_apply, ↓reduceIte, mul_one,
      Equiv.symm_apply_apply]
    by_cases hrs : r = s
    · subst hrs; simp
    · simp [eSum.injective.ne hrs, Matrix.diagonal_apply_ne _ hrs]
  have hshift_eq : Matrix.golubKahanMatrix B -
        τ • (1 : Matrix (Fin (2 * rBar)) (Fin (2 * rBar)) ℝ) = W * Matrix.diagonal qGK * Wᵀ := by
    have hdiag_split : Matrix.diagonal qGK =
        Matrix.diagonal (fun m ↦ Sum.elim (fun i ↦ -σ i) σ (eSum.symm m)) -
          τ • (1 : Matrix (Fin (2 * rBar)) (Fin (2 * rBar)) ℝ) := by
      ext m₁ m₂; by_cases hm : m₁ = m₂
      · subst hm; simp only [Matrix.diagonal_apply_eq, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one, qGK]; cases eSum.symm m₁ <;> rfl
      · simp [Matrix.diagonal_apply_ne _ hm, Matrix.one_apply_ne hm]
    rw [hdiag_split, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hWWt]
    congr 1; dsimp only [W]
    rw [hGK_eq, ← hE_diag, Matrix.transpose_mul (P * Q) E]; simp only [Matrix.mul_assoc]
  have hWtW : Wᵀ * W = 1 := mul_eq_one_comm.mp hWWt
  have hcongr : Matrix.diagonal qGK = (Wᵀ * C) * Matrix.diagonal piv * (Wᵀ * C)ᵀ := by
    calc Matrix.diagonal qGK = (Wᵀ * W) * Matrix.diagonal qGK * (Wᵀ * W) := by
          rw [hWtW, Matrix.one_mul, Matrix.mul_one]
      _ = Wᵀ * (W * Matrix.diagonal qGK * Wᵀ) * W := by simp only [Matrix.mul_assoc]
      _ = Wᵀ * (C * Matrix.diagonal piv * Cᵀ) * W := by rw [← hshift_eq, hG]
      _ = (Wᵀ * C) * Matrix.diagonal piv * (Wᵀ * C)ᵀ := by
          rw [Matrix.transpose_mul Wᵀ C, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
  have hWtC_unit : IsUnit (Wᵀ * C).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]; exact hW_unit.mul hC
  rw [← card_neg_eq_of_diag_congr (Wᵀ * C) hWtC_unit hcongr]
  have hbij : (Finset.univ.filter fun m : Fin (2 * rBar) ↦ qGK m < 0).card =
      (Finset.univ.filter fun s : Fin rBar ⊕ Fin rBar ↦
        Sum.elim (fun i ↦ -σ i - τ) (fun i ↦ σ i - τ) s < 0).card := by
    apply Finset.card_bij (fun m _ ↦ eSum.symm m)
    · intro m hm; simpa [qGK] using hm
    · intro _ _ _ _ h; exact eSum.symm.injective h
    · intro s hs; exact ⟨eSum s, by simpa [qGK] using hs, eSum.symm_apply_apply s⟩
  have hsum_card : (Finset.univ.filter fun s : Fin rBar ⊕ Fin rBar ↦
        Sum.elim (fun i ↦ -σ i - τ) (fun i ↦ σ i - τ) s < 0).card =
      (Finset.univ.filter fun i : Fin rBar ↦ -σ i - τ < 0).card +
        (Finset.univ.filter fun i : Fin rBar ↦ σ i - τ < 0).card := by
    let sL : Finset (Fin rBar ⊕ Fin rBar) :=
      (Finset.univ.filter fun i : Fin rBar ↦ -σ i - τ < 0).map ⟨Sum.inl, Sum.inl_injective⟩
    let sR : Finset (Fin rBar ⊕ Fin rBar) :=
      (Finset.univ.filter fun i : Fin rBar ↦ σ i - τ < 0).map ⟨Sum.inr, Sum.inr_injective⟩
    have hunion : (Finset.univ.filter fun s : Fin rBar ⊕ Fin rBar ↦
          Sum.elim (fun i ↦ -σ i - τ) (fun i ↦ σ i - τ) s < 0) = sL ∪ sR := by
      ext (i | i) <;> simp [sL, sR]
    rw [hunion, Finset.card_union_of_disjoint (by simp [sL, sR, Finset.disjoint_left]),
      Finset.card_map, Finset.card_map]
  have hleft : (Finset.univ.filter fun i : Fin rBar ↦ -σ i - τ < 0) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; dsimp only [σ]
    linarith [hs_nn ⟨i, Nat.lt_min.mpr ⟨i.2, i.2⟩⟩]
  have hright : (Finset.univ.filter fun i : Fin rBar ↦ σ i - τ < 0) =
      Finset.univ.filter (fun i : Fin rBar ↦ (B.toEuclideanLin).singularValues i < τ) := by
    ext i; simp [hσ_eq i, sub_neg]
  rw [hbij, hsum_card, hleft, Finset.card_univ, Fintype.card_fin, hright]

end SylvesterAndGolubKahan

/-! ### 3. Floating-point Golub–Kahan tridiagonal $L D L^T$ pivot count -/

section GolubKahanFL

private noncomputable def flDivBidiag (x y δ : ℝ) : ℝ := (x / y) * (1 + δ)

private noncomputable def flSqrtBidiag (x δ : ℝ) : ℝ := Real.sqrt x * (1 + δ)

private def gkOffDiag {rBar : ℕ} (d : Fin rBar → ℝ) (e : Fin (rBar - 1) → ℝ)
    (m : Fin (2 * rBar - 1)) : ℝ :=
  if h : (m : ℕ) % 2 = 0 then d ⟨(m : ℕ) / 2, by have := m.2; omega⟩
  else e ⟨(m : ℕ) / 2, by have := m.2; omega⟩

private noncomputable def gkPivotStepFL (μ τ b piv δ₁ δ₂ δ₃ : ℝ) : ℝ × Bool :=
  let sq := FloatingPoint.flMul b b δ₁
  let q := flDivBidiag sq piv δ₂
  let raw := FloatingPoint.flSub (-τ) q δ₃
  if raw = 0 then (-τ * (μ / 2), true) else (raw, false)

private noncomputable def gkPivotFL {rBar : ℕ} (μ : ℝ) (d : Fin rBar → ℝ)
    (e : Fin (rBar - 1) → ℝ) (τ : ℝ) (δ : ℕ → ℝ) : ∀ (k : ℕ), k < 2 * rBar → ℝ
  | 0, _ => -τ
  | k + 1, hk =>
    (gkPivotStepFL μ τ (gkOffDiag d e ⟨k, by omega⟩) (gkPivotFL μ d e τ δ k (by omega))
      (δ (3 * k)) (δ (3 * k + 1)) (δ (3 * k + 2))).1

/-- Floating-point negative-pivot count of `golubKahanMatrix (upperBidiag d e) - τ • 1` computed
via the tridiagonal $L D L^T$ Sturm pivot recurrence using rounded operations with perturbations
`δ`. -/
noncomputable def golubKahanNegCountFL {rBar : ℕ} (μ : ℝ)
    (d : Fin rBar → ℝ) (e : Fin (rBar - 1) → ℝ) (τ : ℝ) (δ : ℕ → ℝ) : ℕ :=
  (Finset.univ.filter fun k : Fin (2 * rBar) ↦ gkPivotFL μ d e τ δ k.1 k.2 < 0).card

private lemma gkPivotFL_ne_zero {rBar : ℕ} {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    (d : Fin rBar → ℝ) (e : Fin (rBar - 1) → ℝ) (δ : ℕ → ℝ) :
    ∀ (k : ℕ) (hk : k < 2 * rBar), gkPivotFL μ d e τ δ k hk ≠ 0
  | 0, _ => neg_ne_zero.mpr hτ.ne'
  | _ + 1, _ => by
    dsimp [gkPivotFL, gkPivotStepFL]
    split_ifs with hraw
    · exact mul_ne_zero (neg_ne_zero.mpr hτ.ne') (by positivity)
    · exact hraw

private lemma scale_factor_bounds {μ δ₁ δ₂ δ₃ γ₁ γ₂ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 16)
    (h1 : |δ₁| ≤ μ) (h2 : |δ₂| ≤ μ) (h3 : |δ₃| ≤ μ)
    (hγ₁ : |γ₁ - 1| ≤ 2 * μ) (hγ₂ : |γ₂ - 1| ≤ 2 * μ) :
    let ω := Real.sqrt ((1 + δ₁) * (1 + δ₂) * (1 + δ₃))
    let g₁ := 1 / Real.sqrt γ₁; let g₂ := 1 / Real.sqrt γ₂
    0 < g₁ * ω * g₂ ∧ max |g₁ * ω * g₂| |g₁ * ω * g₂|⁻¹ ≤ 1 + 5 * μ := by
  intro ω g₁ g₂
  have hd1 := abs_le.mp h1; have hd2 := abs_le.mp h2; have hd3 := abs_le.mp h3
  have hg1 := abs_le.mp hγ₁; have hg2 := abs_le.mp hγ₂
  have hprod_pos : 0 < (1 + δ₁) * (1 + δ₂) * (1 + δ₃) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hγ₁_pos : 0 < γ₁ := by linarith
  have hγ₂_pos : 0 < γ₂ := by linarith
  have hpos : 0 < g₁ * ω * g₂ := by positivity
  have hω_sq : ω ^ 2 = (1 + δ₁) * (1 + δ₂) * (1 + δ₃) := Real.sq_sqrt hprod_pos.le
  have hg1_sq : g₁ ^ 2 = 1 / γ₁ := by dsimp [g₁]; rw [div_pow, one_pow, Real.sq_sqrt hγ₁_pos.le]
  have hg2_sq : g₂ ^ 2 = 1 / γ₂ := by dsimp [g₂]; rw [div_pow, one_pow, Real.sq_sqrt hγ₂_pos.le]
  refine ⟨hpos, max_le ?_ ?_⟩
  · rw [abs_of_pos hpos]
    have hnum : (1 + δ₁) * (1 + δ₂) * (1 + δ₃) ≤ (1 + μ) ^ 3 := by
      calc (1 + δ₁) * (1 + δ₂) * (1 + δ₃) ≤ (1 + μ) * (1 + μ) * (1 + μ) :=
            mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
              (by linarith) (by linarith) (by positivity)
        _ = (1 + μ) ^ 3 := by ring
    have hden : (1 - 2 * μ) ^ 2 ≤ γ₁ * γ₂ := by
      calc (1 - 2 * μ) ^ 2 = (1 - 2 * μ) * (1 - 2 * μ) := sq _
        _ ≤ γ₁ * γ₂ := mul_le_mul (by linarith) (by linarith) (by linarith) hγ₁_pos.le
    have hpoly : (1 + μ) ^ 3 ≤ (1 + 5 * μ) ^ 2 * (1 - 2 * μ) ^ 2 := by
      nlinarith [sq_nonneg μ, pow_nonneg hμ0.le 3]
    have hsq : (g₁ * ω * g₂) ^ 2 ≤ (1 + 5 * μ) ^ 2 := by
      have hexpr : (g₁ * ω * g₂) ^ 2 = ((1 + δ₁) * (1 + δ₂) * (1 + δ₃)) / (γ₁ * γ₂) := by
        calc (g₁ * ω * g₂) ^ 2 = ω ^ 2 * g₁ ^ 2 * g₂ ^ 2 := by ring
          _ = _ := by rw [hω_sq, hg1_sq, hg2_sq]; ring
      rw [hexpr, div_le_iff₀ (mul_pos hγ₁_pos hγ₂_pos)]
      exact hnum.trans (hpoly.trans (mul_le_mul_of_nonneg_left hden (by positivity)))
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by rwa [← sq, ← sq])
  · rw [abs_of_pos hpos, inv_le_iff_one_le_mul₀ hpos]
    have hnum : (1 - μ) ^ 3 ≤ (1 + δ₁) * (1 + δ₂) * (1 + δ₃) := by
      calc (1 - μ) ^ 3 = (1 - μ) * (1 - μ) * (1 - μ) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
            (by linarith) (by linarith) (mul_nonneg (by linarith) (by linarith))
    have hden : γ₁ * γ₂ ≤ (1 + 2 * μ) ^ 2 := by
      calc γ₁ * γ₂ ≤ (1 + 2 * μ) * (1 + 2 * μ) :=
            mul_le_mul (by linarith) (by linarith) hγ₂_pos.le (by linarith)
        _ = (1 + 2 * μ) ^ 2 := (sq _).symm
    have hstep1 : 1 + 3 * μ ≤ (1 + 5 * μ) * (1 - μ) := by nlinarith [sq_nonneg μ]
    have hstep2 : (1 + 2 * μ) ^ 2 ≤ (1 + 3 * μ) ^ 2 * (1 - μ) := by
      nlinarith [sq_nonneg μ, mul_nonneg (sq_nonneg μ) (show 0 ≤ 1 / 16 - μ by linarith)]
    have hpoly : (1 + 2 * μ) ^ 2 ≤ (1 + 5 * μ) ^ 2 * (1 - μ) ^ 3 := by
      calc (1 + 2 * μ) ^ 2 ≤ (1 + 3 * μ) ^ 2 * (1 - μ) := hstep2
        _ ≤ ((1 + 5 * μ) * (1 - μ)) ^ 2 * (1 - μ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hstep1 2) (by linarith)
        _ = (1 + 5 * μ) ^ 2 * (1 - μ) ^ 3 := by ring
    have hsq : 1 ≤ ((1 + 5 * μ) * (g₁ * ω * g₂)) ^ 2 := by
      have hexpr : ((1 + 5 * μ) * (g₁ * ω * g₂)) ^ 2 =
          (1 + 5 * μ) ^ 2 * ((1 + δ₁) * (1 + δ₂) * (1 + δ₃)) / (γ₁ * γ₂) := by
        calc ((1 + 5 * μ) * (g₁ * ω * g₂)) ^ 2
            = (1 + 5 * μ) ^ 2 * ω ^ 2 * g₁ ^ 2 * g₂ ^ 2 := by ring
          _ = _ := by rw [hω_sq, hg1_sq, hg2_sq]; ring
      rw [hexpr, le_div_iff₀ (mul_pos hγ₁_pos hγ₂_pos), one_mul]
      exact hden.trans (hpoly.trans (mul_le_mul_of_nonneg_left hnum (by positivity)))
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)

private lemma golubKahanMatrix_upperBidiag_super {rBar : ℕ}
    (d : Fin rBar → ℝ) (e : Fin (rBar - 1) → ℝ) (r s : Fin (2 * rBar))
    (hs : (s : ℕ) = (r : ℕ) + 1) :
    Matrix.golubKahanMatrix (Matrix.upperBidiag d e) r s = gkOffDiag d e ⟨r, by omega⟩ := by
  rcases r with ⟨rv, hrv⟩; rcases s with ⟨sv, hsv⟩; dsimp at hs ⊢; subst hs
  rcases Nat.even_or_odd rv with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 := Matrix.golubKahanMatrix_even_odd (Matrix.upperBidiag d e) ⟨k, by omega⟩
    rw [Matrix.upperBidiag_apply_self] at h1
    simpa [gkOffDiag, show (k + k) % 2 = 0 by omega, show (k + k) / 2 = k by omega,
      Nat.two_mul] using h1
  · have h1 := Matrix.golubKahanMatrix_odd_even_succ (Matrix.upperBidiag d e) ⟨k, by omega⟩
    rw [Matrix.upperBidiag_apply_superdiag] at h1
    simpa [gkOffDiag, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega,
      Nat.mul_add] using h1

private lemma golubKahanMatrix_upperBidiag_apply {rBar : ℕ}
    (d : Fin rBar → ℝ) (e : Fin (rBar - 1) → ℝ) (r s : Fin (2 * rBar)) :
    Matrix.golubKahanMatrix (Matrix.upperBidiag d e) r s =
      if hs : (s : ℕ) = (r : ℕ) + 1 then gkOffDiag d e ⟨r, by omega⟩
      else if hr : (r : ℕ) = (s : ℕ) + 1 then gkOffDiag d e ⟨s, by omega⟩ else 0 := by
  by_cases hs : (s : ℕ) = (r : ℕ) + 1
  · rw [dite_eq_left hs]; exact golubKahanMatrix_upperBidiag_super d e r s hs
  · rw [dite_eq_right hs]
    by_cases hr : (r : ℕ) = (s : ℕ) + 1
    · have hsym : Matrix.golubKahanMatrix (Matrix.upperBidiag d e) r s =
          Matrix.golubKahanMatrix (Matrix.upperBidiag d e) s r :=
        Matrix.isSymm_golubKahanMatrix (Matrix.upperBidiag d e) |>.apply s r
      rw [dite_eq_left hr, hsym]; exact golubKahanMatrix_upperBidiag_super d e s r hr
    · rw [dite_eq_right hr]
      by_cases heq : (r : ℕ) = (s : ℕ)
      · rcases Fin.ext heq with rfl; exact Matrix.golubKahanMatrix_diag_zero _ r
      · exact Matrix.isTridiagonal_iff.mp
          (Matrix.isUpperBidiagonal_upperBidiag d e).isTridiagonal_golubKahanMatrix r s (by omega)

/-- **Backward-error characterization of `golubKahanNegCountFL`.** Every floating-point evaluation
of `golubKahanNegCountFL` at shift `τ > 0` equals `rBar` plus the exact count of singular values
`< τ` of an entrywise multiplicatively perturbed bidiagonal matrix `upperBidiag (α * d) (β * e)`
with `max |α p| |α p|⁻¹ ≤ 1 + 5 * μ` and `max |β p| |β p|⁻¹ ≤ 1 + 5 * μ`. -/
theorem golubKahanNegCountFL_spec {rBar : ℕ} (hrBar : 0 < rBar)
    {μ τ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 16) (hτ : 0 < τ)
    (d : Fin rBar → ℝ) (e : Fin (rBar - 1) → ℝ) (δ : ℕ → ℝ) (hδ : ∀ k, |δ k| ≤ μ) :
    ∃ (α : Fin rBar → ℝ) (β : Fin (rBar - 1) → ℝ),
      (∀ p, 0 < α p) ∧ (∀ p, max |α p| |α p|⁻¹ ≤ 1 + 5 * μ) ∧
      (∀ p, 0 < β p) ∧ (∀ p, max |β p| |β p|⁻¹ ≤ 1 + 5 * μ) ∧
      golubKahanNegCountFL μ d e τ δ =
        rBar + (Finset.univ.filter fun j : Fin rBar ↦
          ((Matrix.upperBidiag (fun p ↦ α p * d p)
            (fun p ↦ β p * e p)).toEuclideanLin).singularValues j < τ).card := by
  let piv : Fin (2 * rBar) → ℝ := fun r ↦ gkPivotFL μ d e τ δ r.1 r.2
  have hpiv_ne : ∀ r : Fin (2 * rBar), piv r ≠ 0 := fun r ↦ gkPivotFL_ne_zero hμ0 hτ d e δ r.1 r.2
  let ω : Fin (2 * rBar - 1) → ℝ :=
    fun m ↦ Real.sqrt ((1 + δ (3 * m)) * (1 + δ (3 * m + 1)) * (1 + δ (3 * m + 2)))
  let bTil : Fin (2 * rBar - 1) → ℝ := fun m ↦ ω m * gkOffDiag d e m
  let lVec : Fin (2 * rBar - 1) → ℝ := fun m ↦ bTil m / piv ⟨m, by omega⟩
  let γ : Fin (2 * rBar) → ℝ := fun r ↦
    if (r : ℕ) = 0 then 1
    else
      let m : ℕ := (r : ℕ) - 1
      if (gkPivotStepFL μ τ (gkOffDiag d e ⟨m, by omega⟩) (gkPivotFL μ d e τ δ m (by omega))
          (δ (3 * m)) (δ (3 * m + 1)) (δ (3 * m + 2))).2 then 1 + δ (3 * m + 2) + μ / 2
      else 1 + δ (3 * m + 2)
  have hγ_bd : ∀ r : Fin (2 * rBar), |γ r - 1| ≤ 2 * μ := fun r ↦ by
    dsimp [γ]; split_ifs with h0 hs
    · simp only [sub_self, abs_zero]; positivity
    · have := abs_le.mp (hδ (3 * ((r : ℕ) - 1) + 2)); rw [abs_le]; constructor <;> linarith
    · have := abs_le.mp (hδ (3 * ((r : ℕ) - 1) + 2)); rw [abs_le]; constructor <;> linarith
  have hγ_pos : ∀ r : Fin (2 * rBar), 0 < γ r := fun r ↦ by linarith [(abs_le.mp (hγ_bd r)).1]
  have hrec : ∀ m : Fin (2 * rBar - 1),
      piv ⟨(m : ℕ) + 1, by omega⟩ + (lVec m) ^ 2 * piv ⟨m, by omega⟩ =
        -τ * γ ⟨(m : ℕ) + 1, by omega⟩ ∧ lVec m * piv ⟨m, by omega⟩ = bTil m := fun m ↦ by
    have hpm : piv ⟨m, by omega⟩ ≠ 0 := hpiv_ne ⟨m, by omega⟩
    refine ⟨?_, div_mul_cancel₀ _ hpm⟩
    have hd1 := abs_le.mp (hδ (3 * m)); have hd2 := abs_le.mp (hδ (3 * m + 1))
    have hd3 := abs_le.mp (hδ (3 * m + 2))
    have hω_sq : (ω m) ^ 2 = (1 + δ (3 * m)) * (1 + δ (3 * m + 1)) * (1 + δ (3 * m + 2)) :=
      Real.sq_sqrt (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
    have hl_sq : (lVec m) ^ 2 * piv ⟨m, by omega⟩ =
        (gkOffDiag d e m) ^ 2 * (1 + δ (3 * m)) * (1 + δ (3 * m + 1)) * (1 + δ (3 * m + 2)) /
          piv ⟨m, by omega⟩ := by dsimp [lVec, bTil]; rw [div_pow, mul_pow, hω_sq]; field_simp [hpm]
    have hpiv_succ : piv ⟨(m : ℕ) + 1, by omega⟩ = (gkPivotStepFL μ τ (gkOffDiag d e m)
        (piv ⟨m, by omega⟩) (δ (3 * m)) (δ (3 * m + 1)) (δ (3 * m + 2))).1 := rfl
    have hγ_succ : γ ⟨(m : ℕ) + 1, by omega⟩ =
        if (gkPivotStepFL μ τ (gkOffDiag d e m) (piv ⟨m, by omega⟩)
            (δ (3 * m)) (δ (3 * m + 1)) (δ (3 * m + 2))).2 then 1 + δ (3 * m + 2) + μ / 2
        else 1 + δ (3 * m + 2) := by dsimp [γ]
    rw [hpiv_succ, hγ_succ, hl_sq]
    set raw := FloatingPoint.flSub (-τ) (flDivBidiag
      (FloatingPoint.flMul (gkOffDiag d e m) (gkOffDiag d e m) (δ (3 * m)))
      (piv ⟨m, by omega⟩) (δ (3 * m + 1))) (δ (3 * m + 2))
    have hraw_alg : raw + (gkOffDiag d e m) ^ 2 * (1 + δ (3 * m)) * (1 + δ (3 * m + 1)) *
        (1 + δ (3 * m + 2)) / piv ⟨m, by omega⟩ = -τ * (1 + δ (3 * m + 2)) := by
      dsimp only [raw, flDivBidiag]; rw [FloatingPoint.flSub_def, FloatingPoint.flMul_def]
      field_simp [hpm]; ring
    change (if raw = 0 then (-τ * (μ / 2), true) else (raw, false)).1 + _ =
      -τ * if (if raw = 0 then (-τ * (μ / 2), true) else (raw, false)).2 = true then
        1 + δ (3 * m + 2) + μ / 2 else 1 + δ (3 * m + 2)
    by_cases h0 : raw = 0 <;> simp only [h0, ↓reduceIte, Bool.false_eq_true]
    · linarith
    · exact hraw_alg
  let L : Matrix (Fin (2 * rBar)) (Fin (2 * rBar)) ℝ := of fun r c ↦
    if (r : ℕ) = (c : ℕ) then 1
    else if h : (r : ℕ) = (c : ℕ) + 1 then lVec ⟨c, by have := r.2; omega⟩ else 0
  have hL_tri : L.BlockTriangular OrderDual.toDual := fun i j hij ↦ by
    have hlt : (i : ℕ) < (j : ℕ) := hij
    simp [L, show (i : ℕ) ≠ (j : ℕ) by omega, show (i : ℕ) ≠ (j : ℕ) + 1 by omega]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]; exact Finset.prod_eq_one fun i _ ↦ by simp [L]
  let g : Fin (2 * rBar) → ℝ := fun r ↦ 1 / Real.sqrt (γ r)
  let Γ_mat : Matrix (Fin (2 * rBar)) (Fin (2 * rBar)) ℝ := Matrix.diagonal g
  have hΓ_det : IsUnit Γ_mat.det := by
    rw [Matrix.det_diagonal]; exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun r _ ↦
      (div_pos one_pos (Real.sqrt_pos.mpr (hγ_pos r))).ne')
  let α : Fin rBar → ℝ := fun p ↦
    g ⟨2 * (p : ℕ), by omega⟩ * ω ⟨2 * (p : ℕ), by omega⟩ * g ⟨2 * (p : ℕ) + 1, by omega⟩
  let β : Fin (rBar - 1) → ℝ := fun p ↦
    g ⟨2 * (p : ℕ) + 1, by omega⟩ * ω ⟨2 * (p : ℕ) + 1, by omega⟩ * g ⟨2 * ((p : ℕ) + 1), by omega⟩
  have hα_props : ∀ p : Fin rBar, 0 < α p ∧ max |α p| |α p|⁻¹ ≤ 1 + 5 * μ := fun p ↦
    scale_factor_bounds hμ0 hμ (hδ _) (hδ _) (hδ _) (hγ_bd _) (hγ_bd _)
  have hβ_props : ∀ p : Fin (rBar - 1), 0 < β p ∧ max |β p| |β p|⁻¹ ≤ 1 + 5 * μ := fun p ↦
    scale_factor_bounds hμ0 hμ (hδ _) (hδ _) (hδ _) (hγ_bd _) (hγ_bd _)
  let B_ω := Matrix.upperBidiag (fun p : Fin rBar ↦ ω ⟨2 * p, by omega⟩ * d p)
    (fun p : Fin (rBar - 1) ↦ ω ⟨2 * p + 1, by omega⟩ * e p)
  let B_eff := Matrix.upperBidiag (fun p ↦ α p * d p) (fun p ↦ β p * e p)
  have hbTil_eq : ∀ m : Fin (2 * rBar - 1),
      gkOffDiag (fun p : Fin rBar ↦ ω ⟨2 * p, by omega⟩ * d p)
        (fun p : Fin (rBar - 1) ↦ ω ⟨2 * p + 1, by omega⟩ * e p) m = bTil m := fun m ↦ by
    dsimp [gkOffDiag, bTil]; by_cases hm : (m : ℕ) % 2 = 0 <;>
      [rw [dite_eq_left hm, dite_eq_left hm]; rw [dite_eq_right hm, dite_eq_right hm]] <;>
      (congr 2; exact Fin.ext (by dsimp; omega))
  have hscale_off : ∀ m : Fin (2 * rBar - 1),
      g ⟨m, by omega⟩ * bTil m * g ⟨(m : ℕ) + 1, by omega⟩ =
        gkOffDiag (fun p ↦ α p * d p) (fun p ↦ β p * e p) m := fun m ↦ by
    dsimp [gkOffDiag, bTil, α, β]; by_cases hm : (m : ℕ) % 2 = 0
    · rw [dite_eq_left hm, dite_eq_left hm,
        show (⟨2 * ((m : ℕ) / 2), by have := m.2; omega⟩ : Fin (2 * rBar)) = ⟨m, by omega⟩ from
          Fin.ext (by dsimp; omega),
        show (⟨2 * ((m : ℕ) / 2) + 1, by have := m.2; omega⟩ : Fin (2 * rBar)) =
          ⟨(m : ℕ) + 1, by omega⟩ from Fin.ext (by dsimp; omega),
        show (⟨2 * ((m : ℕ) / 2), by have := m.2; omega⟩ : Fin (2 * rBar - 1)) = m from
          Fin.ext (by dsimp; omega)]; ring
    · rw [dite_eq_right hm, dite_eq_right hm,
        show (⟨2 * ((m : ℕ) / 2) + 1, by have := m.2; omega⟩ : Fin (2 * rBar)) = ⟨m, by omega⟩ from
          Fin.ext (by dsimp; omega),
        show (⟨2 * ((m : ℕ) / 2 + 1), by have := m.2; omega⟩ : Fin (2 * rBar)) =
          ⟨(m : ℕ) + 1, by omega⟩ from Fin.ext (by dsimp; omega),
        show (⟨2 * ((m : ℕ) / 2) + 1, by have := m.2; omega⟩ : Fin (2 * rBar - 1)) = m from
          Fin.ext (by dsimp; omega)]; ring
  have hLDL_super : ∀ (r s : Fin (2 * rBar)) (hs1 : (s : ℕ) = (r : ℕ) + 1),
      (∑ k, L r k * piv k * L s k) = gkOffDiag (fun p ↦ ω ⟨2 * p, by omega⟩ * d p)
        (fun p : Fin (rBar - 1) ↦ ω ⟨2 * p + 1, by omega⟩ * e p)
        ⟨r, by have := s.2; omega⟩ := by
    intro r s hs1
    rw [hbTil_eq ⟨r, by have := s.2; omega⟩, Finset.sum_eq_single r (fun k _ hkr ↦ by
        by_cases h1 : (r : ℕ) = (k : ℕ) + 1
        · simp [L, show (s : ℕ) ≠ (k : ℕ) by omega, show (s : ℕ) ≠ (k : ℕ) + 1 by omega]
        · simp [L, show (r : ℕ) ≠ (k : ℕ) from fun e ↦ hkr (Fin.ext e.symm), h1])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hLsr : L s r = lVec ⟨r, by have := s.2; omega⟩ := by
      dsimp [L]; rw [ite_eq_right_iff.mpr (by omega), dite_eq_left hs1]
    rw [show L r r = 1 by simp [L], hLsr, one_mul, mul_comm]
    exact (hrec ⟨r, by have := s.2; omega⟩).2
  have hLDL : L * Matrix.diagonal piv * Lᵀ =
      Matrix.golubKahanMatrix B_ω - Matrix.diagonal (fun r ↦ τ * γ r) := by
    ext r s; rw [Matrix.mul_apply, Matrix.sub_apply, golubKahanMatrix_upperBidiag_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    by_cases hrs : r = s
    · subst hrs
      rw [dite_eq_right (by omega), dite_eq_right (by omega), Matrix.diagonal_apply_eq, zero_sub]
      rcases Nat.eq_zero_or_pos (r : ℕ) with hr0 | hr_pos
      · rw [Finset.sum_eq_single r (fun k _ hk ↦ by
            simp [L, hr0, show (k : ℕ) ≠ 0 from fun e ↦ hk (Fin.ext (e.trans hr0.symm)), eq_comm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        rw [show r = ⟨0, by omega⟩ from Fin.ext hr0]; simp [L, piv, gkPivotFL, γ]
      · let m : Fin (2 * rBar - 1) := ⟨(r : ℕ) - 1, by omega⟩
        rw [Finset.sum_eq_add ⟨m, by omega⟩ r
          (fun h ↦ by have := congrArg Fin.val h; dsimp [m] at this; omega)
          (fun k _ ⟨hkm, hkr⟩ ↦ by
            simp [L, show (r : ℕ) ≠ (k : ℕ) from fun e ↦ hkr (Fin.ext e.symm),
              show (r : ℕ) ≠ (k : ℕ) + 1 from fun e ↦ hkm (Fin.ext (by dsimp [m]; omega))])
          (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
        have hLr_m : L r ⟨m, by omega⟩ = lVec m := by
          dsimp [L]
          rw [ite_eq_right_iff.mpr (by dsimp [m]; omega), ite_eq_left_iff.mpr (by dsimp [m]; omega)]
        have hrm : r = ⟨(m : ℕ) + 1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
        rw [hLr_m, show L r r = 1 by simp [L], congrArg piv hrm, congrArg γ hrm]
        linarith [(hrec m).1]
    · rw [Matrix.diagonal_apply_ne _ hrs, sub_zero]
      by_cases hs1 : (s : ℕ) = (r : ℕ) + 1
      · rw [dite_eq_left hs1]; exact hLDL_super r s hs1
      · rw [dite_eq_right hs1]
        by_cases hr1 : (r : ℕ) = (s : ℕ) + 1
        · rw [dite_eq_left hr1, ← hLDL_super s r hr1]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        · rw [dite_eq_right hr1]; refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hrs_ne : (r : ℕ) ≠ (s : ℕ) := fun e ↦ hrs (Fin.ext e)
          by_cases hkr : (r : ℕ) = (k : ℕ) ∨ (r : ℕ) = (k : ℕ) + 1
          · simp [L, show (s : ℕ) ≠ (k : ℕ) by omega, show (s : ℕ) ≠ (k : ℕ) + 1 by omega]
          · simp [L, show (r : ℕ) ≠ (k : ℕ) by omega, show (r : ℕ) ≠ (k : ℕ) + 1 by omega]
  have hGamma_conj : Matrix.golubKahanMatrix B_eff -
        τ • (1 : Matrix (Fin (2 * rBar)) (Fin (2 * rBar)) ℝ) =
      (Γ_mat * L) * Matrix.diagonal piv * (Γ_mat * L)ᵀ := by
    calc Matrix.golubKahanMatrix B_eff - τ • (1 : Matrix (Fin (2 * rBar)) (Fin (2 * rBar)) ℝ)
        = Γ_mat * (Matrix.golubKahanMatrix B_ω - Matrix.diagonal (fun r ↦ τ * γ r)) * Γ_mat := by
          ext r s
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.sub_apply,
            golubKahanMatrix_upperBidiag_apply, golubKahanMatrix_upperBidiag_apply]
          by_cases hs : (s : ℕ) = (r : ℕ) + 1
          · have hrs : r ≠ s := fun e ↦ by have := congrArg Fin.val e; omega
            rw [dite_eq_left hs, dite_eq_left hs, hbTil_eq ⟨r, by omega⟩, Matrix.smul_apply,
              Matrix.one_apply_ne hrs, smul_zero, sub_zero, Matrix.diagonal_apply_ne _ hrs,
              sub_zero, show g s = g ⟨(r : ℕ) + 1, by omega⟩ from congrArg g (Fin.ext hs),
              show g r = g ⟨(r : ℕ), by omega⟩ from congrArg g (Fin.ext rfl)]
            exact (hscale_off ⟨r, by omega⟩).symm
          · rw [dite_eq_right hs, dite_eq_right hs]
            by_cases hr : (r : ℕ) = (s : ℕ) + 1
            · have hrs : r ≠ s := fun e ↦ by have := congrArg Fin.val e; omega
              rw [dite_eq_left hr, dite_eq_left hr, hbTil_eq ⟨s, by omega⟩, Matrix.smul_apply,
                Matrix.one_apply_ne hrs, smul_zero, sub_zero, Matrix.diagonal_apply_ne _ hrs,
                sub_zero, show g r = g ⟨(s : ℕ) + 1, by omega⟩ from congrArg g (Fin.ext hr),
                show g s = g ⟨(s : ℕ), by omega⟩ from congrArg g (Fin.ext rfl),
                ← hscale_off ⟨s, by omega⟩]; ring
            · rw [dite_eq_right hr, dite_eq_right hr]
              by_cases heq : r = s
              · subst heq
                simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
                  Matrix.diagonal_apply_eq, zero_sub]
                have hsq : (Real.sqrt (γ r)) ^ 2 = γ r := Real.sq_sqrt (hγ_pos r).le
                have hne : Real.sqrt (γ r) ≠ 0 := (Real.sqrt_pos.mpr (hγ_pos r)).ne'
                dsimp [g]; field_simp [hne]; linarith [hsq]
              · simp [Matrix.one_apply_ne heq, Matrix.diagonal_apply_ne _ heq]
      _ = Γ_mat * (L * Matrix.diagonal piv * Lᵀ) * Γ_matᵀ := by
          rw [← hLDL, Matrix.diagonal_transpose]
      _ = (Γ_mat * L) * Matrix.diagonal piv * (Γ_mat * L)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have hΓL_unit : IsUnit (Γ_mat * L).det := by rw [Matrix.det_mul, hL_det, mul_one]; exact hΓ_det
  exact ⟨α, β, fun p ↦ (hα_props p).1, fun p ↦ (hα_props p).2,
    fun p ↦ (hβ_props p).1, fun p ↦ (hβ_props p).2,
    golubKahan_shift_congr_neg_card B_eff hτ hΓL_unit hGamma_conj⟩

end GolubKahanFL

/-! ### 4. Floating-point geometric-midpoint bisection for bidiagonal singular values -/

section BisectionFL

private lemma one_sub_mul_mul_one_add_pow_le_one {x : ℝ} (hx : 0 ≤ x) :
    ∀ k : ℕ, (1 - (k : ℝ) * x) * (1 + x) ^ k ≤ 1
  | 0 => by simp
  | k + 1 => by
    by_cases h1 : 1 - ((k + 1 : ℕ) : ℝ) * x ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg h1 (pow_nonneg (by linarith) _)).trans zero_le_one
    · calc (1 - ((k + 1 : ℕ) : ℝ) * x) * (1 + x) ^ (k + 1)
          = ((1 - ((k + 1 : ℕ) : ℝ) * x) * (1 + x)) * (1 + x) ^ k := by rw [pow_succ']; ring
        _ ≤ (1 - (k : ℝ) * x) * (1 + x) ^ k :=
          mul_le_mul_of_nonneg_right (by push_cast; nlinarith [sq_nonneg x])
            (pow_nonneg (by linarith) _)
        _ ≤ 1 := one_sub_mul_mul_one_add_pow_le_one hx k

private lemma finset_prod_le_pow {α : Type*} (s : Finset α) {f : α → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ p ∈ s, 0 ≤ f p) (hle : ∀ p ∈ s, f p ≤ C) :
    ∏ p ∈ s, f p ≤ C ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hle a (Finset.mem_insert_self a s))
      (ih (fun p hp ↦ hf p (Finset.mem_insert_of_mem hp))
        (fun p hp ↦ hle p (Finset.mem_insert_of_mem hp)))
      (Finset.prod_nonneg fun p hp ↦ hf p (Finset.mem_insert_of_mem hp)) hC

private def bidiagMaxDiag {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Fin.foldl n (fun acc p ↦ max acc (v p)) 0

private lemma le_bidiagMaxDiag {n : ℕ} {v : Fin n → ℝ} (p : Fin n) :
    v p ≤ bidiagMaxDiag v := by
  dsimp [bidiagMaxDiag]
  suffices ∀ (k : ℕ) (hk : k ≤ n), ∀ q : Fin n, (q : ℕ) < k →
      v q ≤ Fin.foldl k (fun acc (r : Fin k) ↦ max acc (v ⟨r, by omega⟩)) 0 by
    simpa using this n le_rfl p p.2
  intro k hk; induction k with
  | zero => intro _ hq; omega
  | succ k ih =>
    intro q hq; rw [Fin.foldl_succ_last]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | heq
    · exact (ih (by omega) q hlt).trans (le_max_left _ _)
    · rw [show q = ⟨k, by omega⟩ from Fin.ext heq]; exact le_max_right _ _

private lemma bidiagMaxDiag_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ bidiagMaxDiag v := by
  dsimp [bidiagMaxDiag]
  suffices ∀ (k : ℕ) (hk : k ≤ n),
      0 ≤ Fin.foldl k (fun acc (r : Fin k) ↦ max acc (v ⟨r, by omega⟩)) 0 by
    simpa using this n le_rfl
  intro k hk; induction k with
  | zero => simp
  | succ k ih => rw [Fin.foldl_succ_last]; exact (ih (by omega)).trans (le_max_left _ _)

private noncomputable def bidiagHiFL {rBar : ℕ} (d : Fin rBar → ℝ) (e : Fin (rBar - 1) → ℝ)
    (δ : ℕ → ℝ) : ℝ :=
  FloatingPoint.flMul 8 (FloatingPoint.flAdd (bidiagMaxDiag d) (bidiagMaxDiag e) (δ 0)) (δ 1)

private noncomputable def bidiagLoLoop {rBar : ℕ} (d : Fin rBar → ℝ) (hi : ℝ) (δ : ℕ → ℝ) :
    ∀ (m : ℕ), 0 < m → m ≤ rBar → ℝ
  | 0, hm, _ => absurd hm (lt_irrefl 0)
  | 1, _, hm => flDivBidiag (d ⟨0, hm⟩) 8 (δ 2)
  | m + 2, _, hm =>
    FloatingPoint.flMul (bidiagLoLoop d hi δ (m + 1) (Nat.succ_pos _) (by omega))
      (flDivBidiag (d ⟨m + 1, hm⟩) hi (δ (2 * m + 3))) (δ (2 * m + 4))

private noncomputable def bidiagBisectStepFL {rBar : ℕ} (μ : ℝ) (d : Fin rBar → ℝ)
    (e : Fin (rBar - 1) → ℝ) (i : Fin rBar) (ab : ℝ × ℝ) (δ : ℕ → ℝ) : ℝ × ℝ :=
  let m := max ab.1 (min ab.2 (flSqrtBidiag (FloatingPoint.flMul ab.1 ab.2 (δ 0)) (δ 1)))
  if golubKahanNegCountFL μ d e m (fun k ↦ δ (k + 2)) < 2 * rBar - (i : ℕ) then (m, ab.2)
  else (ab.1, m)

private noncomputable def bidiagBisectLoopFL {rBar : ℕ} (μ : ℝ) (d : Fin rBar → ℝ)
    (e : Fin (rBar - 1) → ℝ) (i : Fin rBar) : ℕ → ℝ × ℝ → (ℕ → ℝ) → ℝ × ℝ
  | 0, ab, _ => ab
  | t + 1, ab, δ =>
    bidiagBisectLoopFL μ d e i t (bidiagBisectStepFL μ d e i ab δ)
      (fun k ↦ δ (k + (6 * rBar + 4)))

/-- Genuine floating-point computation of the descending singular values of a positive-diagonal
nonnegative upper bidiagonal matrix `Matrix.upperBidiag d e` via Golub–Kahan tridiagonal $L D L^T$
inertia bisection using exclusively rounded arithmetic operations with perturbations `δ`. -/
noncomputable def bidiagSingularValuesFL {rBar : ℕ} (μ : ℝ) (d : Fin rBar → ℝ)
    (e : Fin (rBar - 1) → ℝ) (δ : ℕ → ℝ) : Fin rBar → ℝ :=
  fun i ↦
    let hi := bidiagHiFL d e δ
    let lo := bidiagLoLoop d hi δ rBar (Nat.zero_lt_of_lt i.2) le_rfl
    let q := flDivBidiag (flDivBidiag hi lo (δ (2 * rBar + 3))) μ (δ (2 * rBar + 4))
    let N := Nat.ceil q + 2
    let stride := (N + 1) * (6 * rBar + 4)
    (bidiagBisectLoopFL μ d e i N (lo, hi) (fun k ↦ δ (2 * rBar + 5 + (i : ℕ) * stride + k))).1

private lemma bidiagLoLoop_bounds {rBar : ℕ} {d : Fin rBar → ℝ} (hd : ∀ p, 0 < d p)
    {hi μ : ℝ} (hhi : 0 < hi) (hμ0 : 0 < μ) (hμ : μ < 1) {δ : ℕ → ℝ} (hδ : ∀ k, |δ k| ≤ μ) :
    ∀ (m : ℕ) (hm0 : 0 < m) (hm : m ≤ rBar),
      0 < bidiagLoLoop d hi δ m hm0 hm ∧
      bidiagLoLoop d hi δ m hm0 hm ≤
        ((∏ p : Fin m, d ⟨p, by omega⟩) / (8 * hi ^ (m - 1))) * (1 + μ) ^ (2 * m - 1)
  | 0, hm0, _ => absurd hm0 (lt_irrefl 0)
  | 1, _, hm => by
    dsimp [bidiagLoLoop, flDivBidiag]
    have h2 := abs_le.mp (hδ 2); have hd0 := hd ⟨0, hm⟩
    refine ⟨mul_pos (div_pos hd0 (by norm_num)) (by linarith), ?_⟩
    simp only [pow_zero, mul_one, pow_one, Fin.prod_univ_one, Fin.val_zero]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  | m + 2, _, hm => by
    obtain ⟨hpos_prev, hle_prev⟩ :=
      bidiagLoLoop_bounds hd hhi hμ0 hμ hδ (m + 1) (Nat.succ_pos _) (by omega)
    dsimp [bidiagLoLoop, flDivBidiag]; rw [FloatingPoint.flMul_def]
    have ha := abs_le.mp (hδ (2 * m + 3)); have hb := abs_le.mp (hδ (2 * m + 4))
    have hdm := hd ⟨m + 1, hm⟩
    have hfac_pos : 0 < d ⟨m + 1, hm⟩ / hi * (1 + δ (2 * m + 3)) :=
      mul_pos (div_pos hdm hhi) (by linarith)
    refine ⟨mul_pos (mul_pos hpos_prev hfac_pos) (by linarith), ?_⟩
    have hm1 : m + 1 - 1 = m := by omega
    rw [hm1] at hle_prev
    have hprod_split : (∏ p : Fin (m + 2), d ⟨p, by omega⟩) =
        (∏ p : Fin (m + 1), d ⟨p, by omega⟩) * d ⟨m + 1, hm⟩ := by
      rw [Fin.prod_univ_castSucc]; rfl
    rw [hprod_split, pow_succ hi m, show 2 * (m + 2) - 1 = (2 * (m + 1) - 1) + 2 by omega, pow_add]
    calc bidiagLoLoop d hi δ (m + 1) (Nat.succ_pos _) (by omega) *
          (d ⟨m + 1, hm⟩ / hi * (1 + δ (2 * m + 3))) * (1 + δ (2 * m + 4))
        ≤ (((∏ p : Fin (m + 1), d ⟨p, by omega⟩) / (8 * hi ^ m)) *
            (1 + μ) ^ (2 * (m + 1) - 1)) * (d ⟨m + 1, hm⟩ / hi * (1 + μ)) * (1 + μ) := by
          have hprev_nn := hpos_prev.le.trans hle_prev
          have hfac2_nn : 0 ≤ d ⟨m + 1, hm⟩ / hi * (1 + μ) :=
            mul_nonneg (div_nonneg hdm.le hhi.le) (by linarith)
          exact mul_le_mul (mul_le_mul hle_prev
            (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hdm.le hhi.le))
            hfac_pos.le hprev_nn) (by linarith) (by linarith) (mul_nonneg hprev_nn hfac2_nn)
      _ = ((∏ p : Fin (m + 1), d ⟨p, by omega⟩) * d ⟨m + 1, hm⟩) /
            (8 * (hi ^ m * hi)) * ((1 + μ) ^ (2 * (m + 1) - 1) * (1 + μ) ^ 2) := by
          field_simp [hhi.ne']

private lemma bidiagBracket_bounds {rBar : ℕ} (hrBar : 0 < rBar)
    {d : Fin rBar → ℝ} (hd : ∀ p, 0 < d p) {e : Fin (rBar - 1) → ℝ} (he : ∀ p, 0 ≤ e p)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ_small : 32 * (rBar ^ 2 : ℝ) * μ < 1)
    {δ : ℕ → ℝ} (hδ : ∀ k, |δ k| ≤ μ) (i : Fin rBar) :
    let K_DK := (1 + 5 * μ) ^ (2 * rBar); let hi := bidiagHiFL d e δ
    let lo := bidiagLoLoop d hi δ rBar hrBar le_rfl
    let σ_i := ((Matrix.upperBidiag d e).toEuclideanLin).singularValues i
    0 < lo ∧ lo ≤ hi ∧ lo ≤ K_DK * σ_i ∧ K_DK⁻¹ * σ_i ≤ hi := by
  intro K_DK hi lo σ_i
  have hr_le : (rBar : ℝ) ≤ rBar ^ 2 := by
    simpa [sq] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_mul_self rBar)
  have hrμ : (rBar : ℝ) * μ < 1 / 32 := by nlinarith
  have hμ32 : μ < 1 / 32 := by have : (1 : ℝ) ≤ rBar := Nat.one_le_cast.mpr hrBar; nlinarith
  have hK_pos : 0 < K_DK := by positivity
  have hK_ge1 : 1 ≤ K_DK := one_le_pow₀ (by linarith)
  have hK_le : K_DK ≤ 3 / 2 := by
    have h1 := one_sub_mul_mul_one_add_pow_le_one (x := 5 * μ) (by positivity) (2 * rBar)
    push_cast at h1; nlinarith
  let B := Matrix.upperBidiag d e; let M := bidiagMaxDiag d + bidiagMaxDiag e
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg
    ((hd ⟨0, hrBar⟩).trans_le (le_bidiagMaxDiag _)) (bidiagMaxDiag_nonneg e)
  have hBM : ∀ r s : Fin rBar, |B r s| ≤ M := fun r s ↦ by
    dsimp only [B]; by_cases h1 : (s : ℕ) = (r : ℕ)
    · rcases Fin.ext h1 with rfl; rw [Matrix.upperBidiag_apply_self, abs_of_pos (hd s)]
      exact (le_bidiagMaxDiag s).trans (le_add_of_nonneg_right (bidiagMaxDiag_nonneg e))
    · by_cases h2 : (s : ℕ) = (r : ℕ) + 1
      · rw [Matrix.upperBidiag_apply_of_eq_add_one d e h2, abs_of_nonneg (he _)]
        exact (le_bidiagMaxDiag _).trans (le_add_of_nonneg_left (bidiagMaxDiag_nonneg d))
      · rw [Matrix.upperBidiag_apply_of_ne d e ⟨h1, h2⟩, abs_zero]; exact hM_pos.le
  have hop : ∀ p : Fin rBar, (B.toEuclideanLin).singularValues p ≤ 2 * M := fun p ↦ by
    have hnorm := ContinuousLinearMap.opNorm_le_bound B.toEuclideanLin.toContinuousLinearMap
      (by positivity : 0 ≤ 2 * M) fun x ↦
        (Matrix.isUpperBidiagonal_upperBidiag d e).norm_toEuclideanLin_mul_le hM_pos.le hBM x
    have hD := Matrix.isFullSVD_canonicalFullSVD B
    have h0 := hD.toOrderedThinSVD.singularValues_zero_eq_l2_opNorm (by omega)
    rw [Matrix.FullSVD.toThin_s, hD.singularValues_eq] at h0
    exact (LinearMap.singularValues_antitone B.toEuclideanLin (Nat.zero_le p)).trans
      (by simpa [h0] using hnorm)
  have hhi_ge : 4 * M ≤ hi := by
    dsimp [hi, bidiagHiFL]; rw [FloatingPoint.flMul_def, FloatingPoint.flAdd_def]
    have h0 := abs_le.mp (hδ 0); have h1 := abs_le.mp (hδ 1)
    have hprod : 1 / 2 ≤ (1 + δ 0) * (1 + δ 1) := by
      calc (1 / 2 : ℝ) ≤ (31 / 32) * (31 / 32) := by norm_num
        _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    change 4 * M ≤ 8 * (M * (1 + δ 0)) * (1 + δ 1); nlinarith
  have hhi_pos : 0 < hi := by linarith
  have hK_sig_hi : ∀ p : Fin rBar, K_DK * (B.toEuclideanLin).singularValues p ≤ hi := fun p ↦ by
    nlinarith [hop p, LinearMap.singularValues_nonneg B.toEuclideanLin p]
  obtain ⟨hlo_pos, hlo_ub⟩ := bidiagLoLoop_bounds hd hhi_pos hμ0 (by linarith) hδ rBar hrBar le_rfl
  have hdet_le : ∏ p : Fin rBar, d p ≤ ∏ p : Fin rBar, (B.toEuclideanLin).singularValues p := by
    let D := Matrix.canonicalFullSVD B; have hD := Matrix.isFullSVD_canonicalFullSVD B
    rcases (Matrix.FullSVD.isFullSVD_iff D B).mp hD with ⟨hU, hV, _, _, hBeval⟩
    let σ : Fin rBar → ℝ := fun p ↦ (B.toEuclideanLin).singularValues p
    have hsig : D.sigmaMatrix = Matrix.diagonal σ := by
      ext a b; rw [Matrix.FullSVD.sigmaMatrix_apply]; by_cases hab : (a : ℕ) = (b : ℕ)
      · rcases Fin.ext hab with rfl; rw [dite_eq_left rfl, Matrix.diagonal_apply_eq]
        exact hD.singularValues_eq ⟨a, Nat.lt_min.mpr ⟨a.2, a.2⟩⟩
      · simp [hab, Matrix.diagonal_apply_ne _ (fun c ↦ hab (congrArg Fin.val c))]
    have hdetB : B.det = (D.U.det * D.V.det) * ∏ p : Fin rBar, σ p := by
      rw [hBeval, Matrix.FullSVD.eval_def, hsig, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_diagonal, Matrix.det_transpose]; ring
    have hUU : D.U.det ^ 2 = 1 := by
      have := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).mp hU)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this; linear_combination this
    have hVV : D.V.det ^ 2 = 1 := by
      have := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).mp hV)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this; linear_combination this
    have hUV2 : (D.U.det * D.V.det) ^ 2 = 1 := by linear_combination D.V.det ^ 2 * hUU + hVV
    have hUV_le : D.U.det * D.V.det ≤ 1 := by nlinarith [sq_nonneg (D.U.det * D.V.det - 1)]
    rw [← Matrix.det_upperBidiag d e, hdetB]
    exact mul_le_of_le_one_left
      (Finset.prod_nonneg fun p _ ↦ LinearMap.singularValues_nonneg _ _) hUV_le
  have hprod_hi : ∏ p : Fin rBar, d p ≤ σ_i * hi ^ (rBar - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun p : Fin rBar ↦ (B.toEuclideanLin).singularValues p) (Finset.mem_univ i)] at hdet_le
    refine hdet_le.trans (mul_le_mul_of_nonneg_left ?_ (LinearMap.singularValues_nonneg _ _))
    exact (finset_prod_le_pow (Finset.univ.erase i) hhi_pos.le
      (fun p _ ↦ LinearMap.singularValues_nonneg _ _)
      (fun p _ ↦ (le_mul_of_one_le_left (LinearMap.singularValues_nonneg _ _) hK_ge1).trans
        (hK_sig_hi p))).trans_eq (by simp [Finset.card_erase_of_mem (Finset.mem_univ i)])
  have hpow_le_K : (1 + μ) ^ (2 * rBar - 1) ≤ K_DK :=
    (pow_le_pow_left₀ (by positivity) (by linarith : 1 + μ ≤ 1 + 5 * μ) _).trans
      (pow_le_pow_right₀ (by linarith) (by omega))
  have hlo_le_inv : lo ≤ K_DK⁻¹ * σ_i := by
    have h1 : (∏ p : Fin rBar, d ⟨p, p.2⟩) / (8 * hi ^ (rBar - 1)) ≤ σ_i / 8 := by
      rw [div_le_iff₀ (by positivity)]
      change ∏ p : Fin rBar, d p ≤ σ_i / 8 * (8 * hi ^ (rBar - 1)); linarith
    have h2 : lo ≤ (σ_i / 8) * (3 / 2) :=
      hlo_ub.trans ((mul_le_mul h1 (hpow_le_K.trans hK_le) (by positivity)
        (div_nonneg (LinearMap.singularValues_nonneg _ _) (by norm_num))))
    have h3 : (2 / 3 : ℝ) ≤ K_DK⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hK_pos]; norm_num; exact hK_le
    nlinarith [LinearMap.singularValues_nonneg B.toEuclideanLin i]
  have hinv_le_K : K_DK⁻¹ * σ_i ≤ K_DK * σ_i :=
    mul_le_mul_of_nonneg_right ((inv_le_one_of_one_le₀ hK_ge1).trans hK_ge1)
      (LinearMap.singularValues_nonneg _ _)
  exact ⟨hlo_pos, hlo_le_inv.trans (hinv_le_K.trans (hK_sig_hi i)),
    hlo_le_inv.trans hinv_le_K, hinv_le_K.trans (hK_sig_hi i)⟩

private lemma bidiagBisectStep_spec {rBar : ℕ} (hrBar : 0 < rBar)
    {d : Fin rBar → ℝ} {e : Fin (rBar - 1) → ℝ} {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 32)
    (i : Fin rBar) {ab : ℝ × ℝ} (ha : 0 < ab.1) (hab : ab.1 ≤ ab.2)
    (ha_ub : ab.1 ≤ (1 + 5 * μ) ^ (2 * rBar) *
      ((Matrix.upperBidiag d e).toEuclideanLin).singularValues i)
    (hb_lb : ((1 + 5 * μ) ^ (2 * rBar))⁻¹ *
      ((Matrix.upperBidiag d e).toEuclideanLin).singularValues i ≤ ab.2)
    {δ : ℕ → ℝ} (hδ : ∀ k, |δ k| ≤ μ) :
    let ab' := bidiagBisectStepFL μ d e i ab δ; let K_DK := (1 + 5 * μ) ^ (2 * rBar)
    let σ_i := ((Matrix.upperBidiag d e).toEuclideanLin).singularValues i
    ab.1 ≤ ab'.1 ∧ ab'.1 ≤ ab'.2 ∧ ab'.1 ≤ K_DK * σ_i ∧ K_DK⁻¹ * σ_i ≤ ab'.2 ∧
      ab'.2 / ab'.1 ≤ (1 + 3 * μ) * Real.sqrt (ab.2 / ab.1) := by
  intro ab' K_DK σ_i
  set m_raw := flSqrtBidiag (FloatingPoint.flMul ab.1 ab.2 (δ 0)) (δ 1)
  set m := max ab.1 (min ab.2 m_raw)
  have hm_ge : ab.1 ≤ m := le_max_left _ _; have hm_le : m ≤ ab.2 := max_le hab (min_le_left _ _)
  have hm_pos : 0 < m := ha.trans_le hm_ge; have hb_pos : 0 < ab.2 := ha.trans_le hab
  have hd0 := abs_le.mp (hδ 0); have hd1 := abs_le.mp (hδ 1)
  have hsa : Real.sqrt ab.1 ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsb : Real.sqrt ab.2 ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
  have hm_ratio_a : m / ab.1 ≤ (1 + 3 * μ) * Real.sqrt (ab.2 / ab.1) := by
    have hm_raw_ub : m_raw ≤ Real.sqrt (ab.1 * ab.2) * (1 + 3 * μ) := by
      dsimp [m_raw, flSqrtBidiag]; rw [FloatingPoint.flMul_def]
      have h1 : Real.sqrt (ab.1 * ab.2 * (1 + δ 0)) ≤ Real.sqrt (ab.1 * ab.2) * (1 + μ) := by
        rw [Real.sqrt_mul (mul_nonneg ha.le hb_pos.le)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg μ] : 1 + δ 0 ≤ (1 + μ) ^ 2)).trans_eq
          (Real.sqrt_sq (by positivity))
      calc Real.sqrt (ab.1 * ab.2 * (1 + δ 0)) * (1 + δ 1)
          ≤ Real.sqrt (ab.1 * ab.2) * ((1 + μ) * (1 + μ)) := by
            rw [← mul_assoc]; exact mul_le_mul h1 (by linarith) (by linarith) (by positivity)
        _ ≤ Real.sqrt (ab.1 * ab.2) * (1 + 3 * μ) :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg μ]) (Real.sqrt_nonneg _)
    have ha_le_sqrt : ab.1 ≤ Real.sqrt (ab.1 * ab.2) * (1 + 3 * μ) := by
      have : ab.1 ≤ Real.sqrt (ab.1 * ab.2) :=
        (Real.sqrt_sq ha.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
      nlinarith [Real.sqrt_nonneg (ab.1 * ab.2)]
    have hm_ub : m ≤ Real.sqrt (ab.1 * ab.2) * (1 + 3 * μ) :=
      max_le ha_le_sqrt ((min_le_right _ _).trans hm_raw_ub)
    have hdiv_sqrt : Real.sqrt (ab.1 * ab.2) / ab.1 = Real.sqrt (ab.2 / ab.1) := by
      rw [Real.sqrt_mul ha.le, Real.sqrt_div hb_pos.le, div_eq_div_iff ha.ne' hsa]
      linear_combination Real.sqrt ab.2 * Real.sq_sqrt ha.le
    calc m / ab.1 ≤ (Real.sqrt (ab.1 * ab.2) * (1 + 3 * μ)) / ab.1 :=
          div_le_div_of_nonneg_right hm_ub ha.le
      _ = (1 + 3 * μ) * (Real.sqrt (ab.1 * ab.2) / ab.1) := by ring
      _ = (1 + 3 * μ) * Real.sqrt (ab.2 / ab.1) := by rw [hdiv_sqrt]
  have hm_ratio_b : ab.2 / m ≤ (1 + 3 * μ) * Real.sqrt (ab.2 / ab.1) := by
    have hm_raw_lb : Real.sqrt (ab.1 * ab.2) / (1 + 3 * μ) ≤ m_raw := by
      dsimp [m_raw, flSqrtBidiag]
      rw [FloatingPoint.flMul_def, div_le_iff₀ (by positivity),
        Real.sqrt_mul (mul_nonneg ha.le hb_pos.le)]
      have hone : 1 ≤ (1 + 3 * μ) * Real.sqrt (1 + δ 0) * (1 + δ 1) := by
        have hsq : 1 ≤ ((1 + 3 * μ) * Real.sqrt (1 + δ 0) * (1 + δ 1)) ^ 2 := by
          have hs0 : (Real.sqrt (1 + δ 0)) ^ 2 = 1 + δ 0 := Real.sq_sqrt (by linarith)
          calc (1 : ℝ) ≤ (1 + μ) ^ 2 * (1 - μ) := by
                nlinarith [sq_nonneg μ, mul_nonneg (sq_nonneg μ) (show 0 ≤ 1 / 32 - μ by linarith)]
            _ ≤ ((1 + 3 * μ) * (1 - μ)) ^ 2 * (1 - μ) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg μ]) 2) (by linarith)
            _ = (1 + 3 * μ) ^ 2 * ((1 - μ) * (1 - μ) ^ 2) := by ring
            _ ≤ (1 + 3 * μ) ^ 2 * ((1 + δ 0) * (1 + δ 1) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
                  (sq_nonneg _) (by linarith)) (by positivity)
            _ = ((1 + 3 * μ) * Real.sqrt (1 + δ 0) * (1 + δ 1)) ^ 2 := by
              rw [mul_pow, mul_pow, hs0]; ring
        exact nonneg_le_nonneg_of_sq_le_sq
          (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (by linarith))
          (by simpa [sq] using hsq)
      calc Real.sqrt (ab.1 * ab.2) ≤ Real.sqrt (ab.1 * ab.2) *
            ((1 + 3 * μ) * Real.sqrt (1 + δ 0) * (1 + δ 1)) :=
            le_mul_of_one_le_right (Real.sqrt_nonneg _) hone
        _ = Real.sqrt (ab.1 * ab.2) * Real.sqrt (1 + δ 0) * (1 + δ 1) * (1 + 3 * μ) := by ring
    have hb_ge_sqrt : Real.sqrt (ab.1 * ab.2) / (1 + 3 * μ) ≤ ab.2 := by
      have h1 : Real.sqrt (ab.1 * ab.2) ≤ ab.2 :=
        (Real.sqrt_le_sqrt (by nlinarith : ab.1 * ab.2 ≤ ab.2 ^ 2)).trans_eq
          (Real.sqrt_sq hb_pos.le)
      exact (div_le_self (Real.sqrt_nonneg _) (by linarith)).trans h1
    have hm_lb : Real.sqrt (ab.1 * ab.2) / (1 + 3 * μ) ≤ m :=
      (le_min hb_ge_sqrt hm_raw_lb).trans (le_max_right _ _)
    have hpos_s : 0 < Real.sqrt (ab.1 * ab.2) / (1 + 3 * μ) :=
      div_pos (Real.sqrt_pos.mpr (mul_pos ha hb_pos)) (by positivity)
    have hdiv_sqrt : ab.2 / Real.sqrt (ab.1 * ab.2) = Real.sqrt (ab.2 / ab.1) := by
      rw [Real.sqrt_mul ha.le, Real.sqrt_div hb_pos.le, div_eq_div_iff (mul_ne_zero hsa hsb) hsa]
      linear_combination Real.sqrt ab.1 * (Real.sq_sqrt hb_pos.le).symm
    calc ab.2 / m ≤ ab.2 / (Real.sqrt (ab.1 * ab.2) / (1 + 3 * μ)) :=
          div_le_div_of_nonneg_left hb_pos.le hpos_s hm_lb
      _ = (1 + 3 * μ) * (ab.2 / Real.sqrt (ab.1 * ab.2)) := by rw [div_div_eq_mul_div]; ring
      _ = (1 + 3 * μ) * Real.sqrt (ab.2 / ab.1) := by rw [hdiv_sqrt]
  obtain ⟨α, β, hα0, hαb, hβ0, hβb, hgk⟩ :=
    golubKahanNegCountFL_spec hrBar hμ0 (by linarith) hm_pos d e (fun k ↦ δ (k + 2))
      (fun k ↦ hδ _)
  let B_eff := Matrix.upperBidiag (fun p ↦ α p * d p) (fun p ↦ β p * e p)
  have hdk := Matrix.demmelKahan_singularValues_bounds d e α β (fun p ↦ (hα0 p).ne')
    (fun p ↦ (hβ0 p).ne') i
  set Γ := (∏ p, max |α p| |α p|⁻¹) * (∏ p, max |β p| |β p|⁻¹)
  have hΓ_pos : 0 < Γ := mul_pos
    (Finset.prod_pos fun p _ ↦ lt_of_lt_of_le (hα0 p) ((le_abs_self _).trans (le_max_left _ _)))
    (Finset.prod_pos fun p _ ↦ lt_of_lt_of_le (hβ0 p) ((le_abs_self _).trans (le_max_left _ _)))
  have hΓ_le_K : Γ ≤ K_DK := by
    have h1 : ∏ p : Fin rBar, max |α p| |α p|⁻¹ ≤ (1 + 5 * μ) ^ rBar :=
      (finset_prod_le_pow Finset.univ (by positivity)
        (fun p _ ↦ by positivity) (fun p _ ↦ hαb p)).trans_eq (by simp)
    have h2 : ∏ p : Fin (rBar - 1), max |β p| |β p|⁻¹ ≤ (1 + 5 * μ) ^ (rBar - 1) :=
      (finset_prod_le_pow Finset.univ (by positivity)
        (fun p _ ↦ by positivity) (fun p _ ↦ hβb p)).trans_eq (by simp)
    calc Γ ≤ (1 + 5 * μ) ^ rBar * (1 + 5 * μ) ^ (rBar - 1) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (1 + 5 * μ) ^ (rBar + (rBar - 1)) := (pow_add _ _ _).symm
      _ ≤ K_DK := pow_le_pow_right₀ (by linarith) (by omega)
  have hBeff_ub : (B_eff.toEuclideanLin).singularValues i ≤ K_DK * σ_i :=
    hdk.2.trans (mul_le_mul_of_nonneg_right hΓ_le_K (LinearMap.singularValues_nonneg _ _))
  have hBeff_lb : K_DK⁻¹ * σ_i ≤ (B_eff.toEuclideanLin).singularValues i :=
    (mul_le_mul_of_nonneg_right ((inv_le_inv₀ (by positivity) hΓ_pos).mpr hΓ_le_K)
      (LinearMap.singularValues_nonneg _ _)).trans hdk.1
  dsimp [ab', bidiagBisectStepFL]; split_ifs with hlt
  · refine ⟨hm_ge, hm_le, ?_, hb_lb, hm_ratio_b⟩
    by_contra hm_gt; push Not at hm_gt
    have hBeff_lt : (B_eff.toEuclideanLin).singularValues i < m := hBeff_ub.trans_lt hm_gt
    have hsub : (Finset.univ.filter fun j : Fin rBar ↦ ¬ (j : ℕ) < (i : ℕ)) ⊆
        Finset.univ.filter (fun j : Fin rBar ↦ (B_eff.toEuclideanLin).singularValues j < m) := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj ⊢
      exact (LinearMap.singularValues_antitone B_eff.toEuclideanLin hj).trans_lt hBeff_lt
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (p := fun j : Fin rBar ↦ (j : ℕ) < (i : ℕ))
    rw [Fin.card_filter_val_lt, min_eq_right i.2.le, Finset.card_univ, Fintype.card_fin] at hcomp
    have hle_c := Finset.card_le_card hsub; dsimp only [B_eff] at hle_c; rw [hgk] at hlt; omega
  · refine ⟨le_rfl, hm_ge, ha_ub, ?_, hm_ratio_a⟩
    by_contra hm_lt; push Not at hm_lt
    have hm_le_Beff : m ≤ (B_eff.toEuclideanLin).singularValues i := hm_lt.le.trans hBeff_lb
    have hsub : (Finset.univ.filter fun j : Fin rBar ↦
          (B_eff.toEuclideanLin).singularValues j < m) ⊆
        Finset.univ.filter (fun j : Fin rBar ↦ ¬ (j : ℕ) < (i : ℕ) + 1) := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; intro hji
      exact absurd (hm_le_Beff.trans (LinearMap.singularValues_antitone B_eff.toEuclideanLin
        (by omega : (j : ℕ) ≤ (i : ℕ)))) (not_le.mpr hj)
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (p := fun j : Fin rBar ↦ (j : ℕ) < (i : ℕ) + 1)
    rw [Fin.card_filter_val_lt, min_eq_right i.2, Finset.card_univ, Fintype.card_fin] at hcomp
    have hle_c := Finset.card_le_card hsub; dsimp only [B_eff] at hle_c; rw [hgk] at hlt; omega

private lemma bidiagBisectLoop_spec {rBar : ℕ} (hrBar : 0 < rBar)
    {d : Fin rBar → ℝ} {e : Fin (rBar - 1) → ℝ} {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 32)
    (i : Fin rBar) (t : ℕ) (ab : ℝ × ℝ) (ha : 0 < ab.1) (hab : ab.1 ≤ ab.2)
    (ha_ub : ab.1 ≤ (1 + 5 * μ) ^ (2 * rBar) *
      ((Matrix.upperBidiag d e).toEuclideanLin).singularValues i)
    (hb_lb : ((1 + 5 * μ) ^ (2 * rBar))⁻¹ *
      ((Matrix.upperBidiag d e).toEuclideanLin).singularValues i ≤ ab.2)
    (X : ℝ) (hX0 : 0 ≤ X) (hrat : (ab.2 / ab.1) / (1 + 3 * μ) ^ 2 ≤ 1 + X)
    {δ : ℕ → ℝ} (hδ : ∀ k, |δ k| ≤ μ) :
    let res := bidiagBisectLoopFL μ d e i t ab δ; let K_DK := (1 + 5 * μ) ^ (2 * rBar)
    let σ_i := ((Matrix.upperBidiag d e).toEuclideanLin).singularValues i
    ab.1 ≤ res.1 ∧ res.1 ≤ res.2 ∧ res.1 ≤ K_DK * σ_i ∧ K_DK⁻¹ * σ_i ≤ res.2 ∧
      (res.2 / res.1) / (1 + 3 * μ) ^ 2 ≤ 1 + X / (2 : ℝ) ^ t := by
  induction t generalizing ab X δ with
  | zero => dsimp only [bidiagBisectLoopFL]; exact ⟨le_rfl, hab, ha_ub, hb_lb, by simpa using hrat⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := bidiagBisectStep_spec hrBar hμ0 hμ i ha hab ha_ub hb_lb hδ
    set ab' := bidiagBisectStepFL μ d e i ab δ
    have hrat' : (ab'.2 / ab'.1) / (1 + 3 * μ) ^ 2 ≤ 1 + X / 2 := by
      have h1_step : (ab'.2 / ab'.1) / (1 + 3 * μ) ^ 2 ≤
          Real.sqrt ((ab.2 / ab.1) / (1 + 3 * μ) ^ 2) := by
        rw [Real.sqrt_div (div_nonneg (ha.le.trans hab) ha.le), Real.sqrt_sq (by positivity)]
        calc (ab'.2 / ab'.1) / (1 + 3 * μ) ^ 2
            ≤ ((1 + 3 * μ) * Real.sqrt (ab.2 / ab.1)) / (1 + 3 * μ) ^ 2 :=
              div_le_div_of_nonneg_right h5 (by positivity)
          _ = Real.sqrt (ab.2 / ab.1) / (1 + 3 * μ) := by
              field_simp [show (1 + 3 * μ) ≠ 0 by positivity]
      have h2_step : (ab.2 / ab.1) / (1 + 3 * μ) ^ 2 ≤ (1 + X / 2) ^ 2 :=
        hrat.trans (by nlinarith [sq_nonneg X])
      exact h1_step.trans
        ((Real.sqrt_le_sqrt h2_step).trans_eq (Real.sqrt_sq (by linarith : 0 ≤ 1 + X / 2)))
    obtain ⟨g1, g2, g3, g4, g5⟩ := ih ab' (ha.trans_le h1) h2 h3 h4 (X / 2) (by linarith) hrat'
      (fun k ↦ hδ _)
    dsimp only [bidiagBisectLoopFL]
    exact ⟨h1.trans g1, g2, g3, g4, by simpa [div_div, pow_succ'] using g5⟩

private lemma nat_cast_le_two_pow : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n
  | 0 => by norm_num
  | n + 1 => by
    have ih := nat_cast_le_two_pow n
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast; rw [pow_succ]; linarith

/-- Every singular value computed by `bidiagSingularValuesFL` is strictly positive. -/
theorem bidiagSingularValuesFL_pos {rBar : ℕ} {d : Fin rBar → ℝ} (hd : ∀ p, 0 < d p)
    {e : Fin (rBar - 1) → ℝ} (he : ∀ p, 0 ≤ e p) {μ : ℝ} (hμ : 0 < μ)
    (hμ_small : 32 * (rBar ^ 2 : ℝ) * μ < 1) {δ : ℕ → ℝ} (hδ : ∀ k, |δ k| ≤ μ)
    (i : Fin rBar) : 0 < bidiagSingularValuesFL μ d e δ i := by
  have hrBar : 0 < rBar := Nat.zero_lt_of_lt i.2
  have hμ32 : μ ≤ 1 / 32 := by
    have : (1 : ℝ) ≤ rBar ^ 2 := by
      simpa [sq] using (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt (Nat.mul_pos hrBar hrBar))
    nlinarith
  obtain ⟨hlo_pos, hlo_hi, hlo_ub, hhi_lb⟩ := bidiagBracket_bounds hrBar hd he hμ hμ_small hδ i
  dsimp [bidiagSingularValuesFL]
  set hi := bidiagHiFL d e δ; set lo := bidiagLoLoop d hi δ rBar hrBar le_rfl
  set q := flDivBidiag (flDivBidiag hi lo (δ (2 * rBar + 3))) μ (δ (2 * rBar + 4))
  obtain ⟨hle, -⟩ := bidiagBisectLoop_spec hrBar hμ hμ32 i (Nat.ceil q + 2) (lo, hi) hlo_pos
    hlo_hi hlo_ub hhi_lb (hi / lo) (div_nonneg (hlo_pos.le.trans hlo_hi) hlo_pos.le)
    (by
      dsimp only
      have := div_le_self (div_nonneg (hlo_pos.le.trans hlo_hi) hlo_pos.le)
        (one_le_pow₀ (n := 2) (by linarith : 1 ≤ 1 + 3 * μ))
      linarith)
    (fun k ↦ hδ _)
  exact hlo_pos.trans_le hle

/-- **High relative accuracy of `bidiagSingularValuesFL`.** Under unit roundoff `0 < μ` with
`32 * rBar ^ 2 * μ < 1` and rounding perturbations `|δ k| ≤ μ`, every floating-point singular value
computed by `bidiagSingularValuesFL` has relative error bounded by
`32 * rBar ^ 2 * μ / (1 - 32 * rBar ^ 2 * μ)` (`arXiv:2510.10502v1`, Section 4.3, lines 903–904). -/
theorem bidiagSingularValuesFL_singularValues_rel {rBar : ℕ}
    {d : Fin rBar → ℝ} (hd : ∀ p, 0 < d p) {e : Fin (rBar - 1) → ℝ} (he : ∀ p, 0 ≤ e p)
    {μ : ℝ} (hμ : 0 < μ) (hμ_small : 32 * (rBar ^ 2 : ℝ) * μ < 1)
    {δ : ℕ → ℝ} (hδ : ∀ k, |δ k| ≤ μ) (i : Fin rBar) :
    let E := 32 * (rBar ^ 2 : ℝ) * μ
    ∃ ζ : ℝ, |ζ| ≤ E / (1 - E) ∧ bidiagSingularValuesFL μ d e δ i =
      (1 + ζ) * ((Matrix.upperBidiag d e).toEuclideanLin).singularValues i := by
  intro E; have hrBar : 0 < rBar := Nat.zero_lt_of_lt i.2
  have hr_ge1 : (1 : ℝ) ≤ rBar := Nat.one_le_cast.mpr hrBar
  have hr_sq : (rBar : ℝ) ≤ rBar ^ 2 := by
    simpa [sq] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_mul_self rBar)
  have hμ32 : μ ≤ 1 / 32 := by nlinarith
  have h1E : 0 < 1 - E := sub_pos.mpr hμ_small
  set σ_i := ((Matrix.upperBidiag d e).toEuclideanLin).singularValues i
  have hσ_pos : 0 < σ_i := singularValues_upperBidiag_pos hd e i
  obtain ⟨hlo_pos, hlo_hi, hlo_ub, hhi_lb⟩ := bidiagBracket_bounds hrBar hd he hμ hμ_small hδ i
  dsimp [bidiagSingularValuesFL]
  set hi := bidiagHiFL d e δ; set lo := bidiagLoLoop d hi δ rBar hrBar le_rfl
  set q := flDivBidiag (flDivBidiag hi lo (δ (2 * rBar + 3))) μ (δ (2 * rBar + 4))
  set N := ⌈q⌉₊ + 2
  have hhi_pos : 0 < hi := hlo_pos.trans_le hlo_hi
  obtain ⟨ha_ge, _, ha_ub, hb_lb, hrat_N⟩ :=
    bidiagBisectLoop_spec hrBar hμ hμ32 i N (lo, hi) hlo_pos hlo_hi hlo_ub hhi_lb (hi / lo)
      (div_nonneg hhi_pos.le hlo_pos.le) (by
        dsimp only; linarith [div_le_self (div_nonneg hhi_pos.le hlo_pos.le)
          (one_le_pow₀ (n := 2) (by linarith : 1 ≤ 1 + 3 * μ))]) (fun k ↦ hδ _)
  set res := bidiagBisectLoopFL μ d e i N (lo, hi)
    (fun k ↦ δ (2 * rBar + 5 + (i : ℕ) * ((N + 1) * (6 * rBar + 4)) + k))
  have ha_pos : 0 < res.1 := hlo_pos.trans_le ha_ge
  have hY_nn : 0 ≤ (hi / lo) / μ := div_nonneg (div_nonneg hhi_pos.le hlo_pos.le) hμ.le
  have hpowN : (hi / lo) / μ ≤ (2 : ℝ) ^ N := by
    have hd1 := abs_le.mp (hδ (2 * rBar + 3)); have hd2 := abs_le.mp (hδ (2 * rBar + 4))
    have hq_ge : (1 / 2) * ((hi / lo) / μ) ≤ q := by
      dsimp [q, flDivBidiag]
      have hp : 1 / 2 ≤ (1 + δ (2 * rBar + 3)) * (1 + δ (2 * rBar + 4)) := by
        calc (1 / 2 : ℝ) ≤ (31 / 32) * (31 / 32) := by norm_num
          _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      have heq_q : hi / lo * (1 + δ (2 * rBar + 3)) / μ * (1 + δ (2 * rBar + 4)) =
          ((hi / lo) / μ) * ((1 + δ (2 * rBar + 3)) * (1 + δ (2 * rBar + 4))) := by ring
      rw [heq_q]; nlinarith
    have hceil : q ≤ (Nat.ceil q : ℝ) := Nat.le_ceil q
    have h2 : (Nat.ceil q : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil q) := nat_cast_le_two_pow _
    have hpow2 : (2 : ℝ) ^ N = 4 * (2 : ℝ) ^ (Nat.ceil q) := by dsimp [N]; rw [pow_add]; ring
    linarith
  have hX_div : (hi / lo) / (2 : ℝ) ^ N ≤ μ := by
    rw [div_le_iff₀ (by positivity)]
    exact (div_le_iff₀ hμ).mp hpowN |>.trans_eq (mul_comm _ _)
  have hba : res.2 ≤ (1 + 5 * μ) ^ 2 * res.1 := by
    have h1 : res.2 / res.1 ≤ (1 + 3 * μ) ^ 2 * (1 + μ) :=
      ((div_le_iff₀ (by positivity : 0 < (1 + 3 * μ) ^ 2)).mp
        (hrat_N.trans (by linarith))).trans_eq (mul_comm _ _)
    have h2 : (1 + 3 * μ) ^ 2 * (1 + μ) ≤ (1 + 5 * μ) ^ 2 := by
      nlinarith [sq_nonneg μ, mul_nonneg (sq_nonneg μ) (show 0 ≤ 1 / 32 - μ by linarith)]
    exact (div_le_iff₀ ha_pos).mp (h1.trans h2)
  have hub_final : res.1 ≤ (1 + E / (1 - E)) * σ_i := by
    have h1 := one_sub_mul_mul_one_add_pow_le_one (x := 5 * μ) (by positivity) (2 * rBar)
    have h10 : ((2 * rBar : ℕ) : ℝ) * (5 * μ) ≤ E := by push_cast; nlinarith
    have hK_le : (1 + 5 * μ) ^ (2 * rBar) ≤ 1 / (1 - E) := by
      rw [le_div_iff₀ h1E]
      exact (mul_le_mul_of_nonneg_left (by linarith : 1 - E ≤ 1 - ((2 * rBar : ℕ) : ℝ) * (5 * μ))
        (by positivity)).trans (by simpa [mul_comm] using h1)
    have h1div : 1 / (1 - E) = 1 + E / (1 - E) := by field_simp [h1E.ne']; ring
    exact ha_ub.trans ((mul_le_mul_of_nonneg_right hK_le hσ_pos.le).trans_eq (by rw [h1div]))
  have hlb_final : (1 - E / (1 - E)) * σ_i ≤ res.1 := by
    have h1 : σ_i ≤ (1 + 5 * μ) ^ (2 * rBar + 2) * res.1 := by
      have hK_pos : 0 < (1 + 5 * μ) ^ (2 * rBar) := by positivity
      simpa [pow_add, mul_assoc] using (inv_mul_le_iff₀ hK_pos).mp (hb_lb.trans hba)
    have h2 := one_sub_mul_mul_one_add_pow_le_one (x := 5 * μ) (by positivity) (2 * rBar + 2)
    have h20 : ((2 * rBar + 2 : ℕ) : ℝ) * (5 * μ) ≤ E := by push_cast; nlinarith
    have h3 : (1 - E) * σ_i ≤ res.1 := by
      calc (1 - E) * σ_i ≤ (1 - E) * ((1 + 5 * μ) ^ (2 * rBar + 2) * res.1) :=
            mul_le_mul_of_nonneg_left h1 h1E.le
        _ = ((1 - E) * (1 + 5 * μ) ^ (2 * rBar + 2)) * res.1 := by ring
        _ ≤ 1 * res.1 := mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans h2) ha_pos.le
        _ = res.1 := one_mul _
    have hE_le : E ≤ E / (1 - E) := by rw [le_div_iff₀ h1E]; nlinarith [show 0 < E by positivity]
    exact (mul_le_mul_of_nonneg_right (by linarith : 1 - E / (1 - E) ≤ 1 - E) hσ_pos.le).trans h3
  refine ⟨res.1 / σ_i - 1, abs_le.mpr ⟨?_, ?_⟩, by field_simp [hσ_pos.ne']; ring⟩
  · have := (le_div_iff₀ hσ_pos).mpr hlb_final; linarith
  · have := (div_le_iff₀ hσ_pos).mpr hub_final; linarith

end BisectionFL

/-! ### 5. Triple-product singular-value identity (Example 5.4) -/

section TripleProductSVD

/-- **Triple-product singular-value identity (Example 5.4, line 1128).** For any rectangular real
matrix `A₁ : Matrix (Fin n) (Fin m) ℝ` and index `i : Fin (min n m)`,
$\sigma_i(A_1 A_1^T A_1) = \sigma_i(A_1)^3$. -/
theorem singularValues_mul_transpose_mul_self {n m : ℕ} (A₁ : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin (min n m)) :
    ((A₁ * A₁ᵀ * A₁).toEuclideanLin).singularValues i =
      ((A₁.toEuclideanLin).singularValues i) ^ 3 := by
  let D := Matrix.canonicalFullSVD A₁
  have hD : D.IsFullSVD A₁ := Matrix.isFullSVD_canonicalFullSVD A₁
  rcases (Matrix.FullSVD.isFullSVD_iff D A₁).mp hD with ⟨hU, hV, hs_nn, hs_anti, hA₁⟩
  let D₃ : Matrix.FullSVD n m := ⟨D.U, fun k ↦ (D.s k) ^ 3, D.V⟩
  have hUtU : D.Uᵀ * D.U = 1 := mul_eq_one_comm.mp ((Matrix.mem_orthogonalGroup_iff _ _).mp hU)
  have hVtV : D.Vᵀ * D.V = 1 := mul_eq_one_comm.mp ((Matrix.mem_orthogonalGroup_iff _ _).mp hV)
  have hsig3 : D.sigmaMatrix * D.sigmaMatrixᵀ * D.sigmaMatrix = D₃.sigmaMatrix := by
    ext r c; rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.FullSVD.sigmaMatrix_apply]
    by_cases hrc : (r : ℕ) < min n m
    · rw [Finset.sum_eq_single ⟨r, Nat.lt_of_lt_of_le hrc (min_le_right n m)⟩
        (fun k _ hk ↦ by rw [Matrix.FullSVD.sigmaMatrix_apply,
          dite_eq_right (fun h ↦ hk (Fin.ext h.symm)), zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Matrix.FullSVD.sigmaMatrix_apply, dite_eq_left rfl, Matrix.mul_apply,
        Finset.sum_eq_single r
          (fun r' _ hr' ↦ by rw [Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply,
            dite_eq_right (fun h ↦ hr' (Fin.ext h)), zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Matrix.transpose_apply, Matrix.FullSVD.sigmaMatrix_apply, dite_eq_left rfl,
        Matrix.FullSVD.sigmaMatrix_apply]
      by_cases heq : (r : ℕ) = (c : ℕ)
      · rw [dite_eq_left heq, dite_eq_left heq]; dsimp [D₃]; ring
      · rw [dite_eq_right heq, dite_eq_right heq]; ring
    · rw [Finset.sum_eq_zero fun k _ ↦ by
        rw [Matrix.FullSVD.sigmaMatrix_apply, dite_eq_right (by have := k.2; omega), zero_mul]]
      rw [dite_eq_right (by intro heq; exact hrc (Nat.lt_min.mpr ⟨r.2, by have := c.2; omega⟩))]
  have hD₃ : D₃.IsFullSVD (A₁ * A₁ᵀ * A₁) := by
    rw [Matrix.FullSVD.isFullSVD_iff]
    refine ⟨hU, hV, fun k ↦ pow_nonneg (hs_nn k) 3,
      fun k₁ k₂ hk ↦ pow_le_pow_left₀ (hs_nn k₂) (hs_anti hk) 3, ?_⟩
    rw [hA₁, Matrix.FullSVD.eval_def, Matrix.FullSVD.eval_def, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose]
    dsimp only [D₃]; rw [← hsig3]
    calc _ = D.U * (D.sigmaMatrix * (D.Vᵀ * D.V) * D.sigmaMatrixᵀ * (D.Uᵀ * D.U) * D.sigmaMatrix) *
          D.Vᵀ := by simp only [Matrix.mul_assoc]
      _ = D.U * (D.sigmaMatrix * D.sigmaMatrixᵀ * D.sigmaMatrix) * D.Vᵀ := by
          rw [hVtV, hUtU, Matrix.mul_one, Matrix.mul_one]
  rw [← hD₃.singularValues_eq i, ← hD.singularValues_eq i]

/-- Natural-number index form of `singularValues_mul_transpose_mul_self`:
$\sigma_k(A_1 A_1^T A_1) = \sigma_k(A_1)^3$ for all `k : ℕ`. -/
theorem singularValues_mul_transpose_mul_self_nat {n m : ℕ} (A₁ : Matrix (Fin n) (Fin m) ℝ)
    (k : ℕ) : ((A₁ * A₁ᵀ * A₁).toEuclideanLin).singularValues k =
      ((A₁.toEuclideanLin).singularValues k) ^ 3 := by
  by_cases hk : k < min n m
  · exact singularValues_mul_transpose_mul_self A₁ ⟨k, hk⟩
  · rcases min_le_iff.mp (not_lt.mp hk) with hn | hm
    · rw [LinearMap.singularValues_of_finrank_le_right _ (by simpa using hn),
        LinearMap.singularValues_of_finrank_le_right _ (by simpa using hn)]; norm_num
    · rw [LinearMap.singularValues_of_finrank_le _ (by simpa using hm),
        LinearMap.singularValues_of_finrank_le _ (by simpa using hm)]; norm_num

end TripleProductSVD

end Papers.arxiv_2510_10502
