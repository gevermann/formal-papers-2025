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

public import Papers.arxiv_2510_10502.GivensElim
public import Papers.arxiv_2510_10502.BidiagonalSVD

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-!
# Deflation Output Carrier and Active-Stage Orthogonal/Permutation Helpers

This module formalizes the exact deflation output carrier `DeflationOutput`, its `FullSVD` assembly
link `DeflationOutput.toFullSVD`, and the reusable active-subblock orthogonal conjugation,
cyclic zero-row/column shrinking, and zero-diagonal peeling lemmas on `deflateStageMatrix` for
Rong Huang and Jungong Xue, *Exact deflation for accurate SVD computation of nonnegative bidiagonal
products of arbitrary rank* (`arXiv:2510.10502v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.DeflationOutput`,
  `Papers.arxiv_2510_10502.DeflationOutput.IsExactDeflation`,
  `Papers.arxiv_2510_10502.DeflationOutput.toFullSVD`,
  `Papers.arxiv_2510_10502.DeflationOutput.IsExactDeflation.toFullSVD_isFullSVD`: deflated
  upper-bidiagonal core carrier and `FullSVD` assembly link.
* `Papers.arxiv_2510_10502.mul_embedSubblockOrthog_transpose_left`,
  `Papers.arxiv_2510_10502.deflateStageMatrix_mul_embedSubblockOrthog_right`,
  `Papers.arxiv_2510_10502.deflateStageMatrix_cycleZeroRow_shrink`,
  `Papers.arxiv_2510_10502.deflateStageMatrix_cycleZeroCol_shrink`,
  `Papers.arxiv_2510_10502.deflateStageMatrix_peel_zero_diag`,
  `Papers.arxiv_2510_10502.padOneTopLeft_eq_blockOneSum`: active-subblock orthogonal conjugation,
  cyclic zero-row/column shrinking, and zero-diagonal peeling on `deflateStageMatrix`.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 4.1
  (lines 540–633), Section 4.2 (`\label{biform}`, line 747), and Section 4.3 (`\label{nbp}`,
  lines 835–850).

## Formalization Notes

* When column `0` of the trailing active block vanishes (`g_{0, 0} = 0`) or has all zero rows below
  `0` while terminating with `m' = 0` or `n' = 0`, `chaseZeroCol` must be invoked before peeling or
  terminating whenever `t > 0` and a coupling entry `e_{t-1}` may be nonzero (matching the Section
  4.2 / Algorithm 2 errata witnessed in `ChaseZeroCol.lean`).
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

/-! ### 1. Deflation Output Carrier and Exact Deflation Predicate -/

section DeflationOutput

/-- Output of exact bidiagonal deflation of an `n₀ × n_K` matrix: deflated rank `rBar`,
orthogonal factors `G ∈ O(n₀)` and `V ∈ O(n_K)`, positive diagonal `d`, and nonnegative
superdiagonal `e` forming the `rBar × rBar` full-rank upper bidiagonal core
`Matrix.upperBidiag d e` (`eq:biform`). -/
structure DeflationOutput (n₀ n_K : ℕ) where
  /-- Deflated rank $\bar{r}$. -/
  rBar : ℕ
  /-- Row bound $\bar{r} \le n_0$. -/
  hr0 : rBar ≤ n₀
  /-- Column bound $\bar{r} \le n_K$. -/
  hrK : rBar ≤ n_K
  /-- Orthogonal left factor $G \in O(n_0)$. -/
  G : Matrix (Fin n₀) (Fin n₀) ℝ
  /-- Orthogonal right factor $V \in O(n_K)$. -/
  V : Matrix (Fin n_K) (Fin n_K) ℝ
  /-- Positive main diagonal of the deflated bidiagonal core $\bar{B}$. -/
  d : Fin rBar → ℝ
  /-- Nonnegative superdiagonal of the deflated bidiagonal core $\bar{B}$. -/
  e : Fin (rBar - 1) → ℝ

/-- The `out.rBar × out.rBar` upper bidiagonal core matrix `Matrix.upperBidiag out.d out.e`. -/
@[expose] def DeflationOutput.coreMatrix {n₀ n_K : ℕ} (out : DeflationOutput n₀ n_K) :
    Matrix (Fin out.rBar) (Fin out.rBar) ℝ :=
  Matrix.upperBidiag out.d out.e

/-- Definitional expansion of `DeflationOutput.coreMatrix`. -/
theorem DeflationOutput.coreMatrix_def {n₀ n_K : ℕ} (out : DeflationOutput n₀ n_K) :
    out.coreMatrix = Matrix.upperBidiag out.d out.e := rfl

@[simp]
theorem DeflationOutput.coreMatrix_apply {n₀ n_K : ℕ} (out : DeflationOutput n₀ n_K)
    (i j : Fin out.rBar) :
    out.coreMatrix i j = Matrix.upperBidiag out.d out.e i j := rfl

/-- Exact deflation specification (`eq:biform`): `G, V` are orthogonal, `out.d > 0`,
`out.e ≥ 0`, `Gᵀ * A * V = rectId n₀ rBar ℝ * out.coreMatrix * rectId rBar n_K ℝ`, and
`out.rBar = A.rank`. -/
def DeflationOutput.IsExactDeflation {n₀ n_K : ℕ} (out : DeflationOutput n₀ n_K)
    (A : Matrix (Fin n₀) (Fin n_K) ℝ) : Prop :=
  out.G ∈ Matrix.orthogonalGroup (Fin n₀) ℝ ∧
    out.V ∈ Matrix.orthogonalGroup (Fin n_K) ℝ ∧
    (∀ p, 0 < out.d p) ∧
    (∀ p, 0 ≤ out.e p) ∧
    out.Gᵀ * A * out.V =
      rectId n₀ out.rBar ℝ * out.coreMatrix * rectId out.rBar n_K ℝ ∧
    out.rBar = A.rank

/-- Definitional expansion of `DeflationOutput.IsExactDeflation`. -/
theorem DeflationOutput.isExactDeflation_def {n₀ n_K : ℕ} (out : DeflationOutput n₀ n_K)
    (A : Matrix (Fin n₀) (Fin n_K) ℝ) :
    out.IsExactDeflation A ↔
      out.G ∈ Matrix.orthogonalGroup (Fin n₀) ℝ ∧
      out.V ∈ Matrix.orthogonalGroup (Fin n_K) ℝ ∧
      (∀ p, 0 < out.d p) ∧
      (∀ p, 0 ≤ out.e p) ∧
      out.Gᵀ * A * out.V =
        rectId n₀ out.rBar ℝ * out.coreMatrix * rectId out.rBar n_K ℝ ∧
      out.rBar = A.rank := Iff.rfl

@[simp]
theorem DeflationOutput.isExactDeflation_iff {n₀ n_K : ℕ} (out : DeflationOutput n₀ n_K)
    (A : Matrix (Fin n₀) (Fin n_K) ℝ) :
    out.IsExactDeflation A ↔
      out.G ∈ Matrix.orthogonalGroup (Fin n₀) ℝ ∧
      out.V ∈ Matrix.orthogonalGroup (Fin n_K) ℝ ∧
      (∀ p, 0 < out.d p) ∧
      (∀ p, 0 ≤ out.e p) ∧
      out.Gᵀ * A * out.V =
        rectId n₀ out.rBar ℝ * out.coreMatrix * rectId out.rBar n_K ℝ ∧
      out.rBar = A.rank := Iff.rfl

/-- Assemble a `Matrix.FullSVD n₀ n_K` from a `DeflationOutput n₀ n_K` via
`assembleDeflatedFullSVD`. -/
@[expose] noncomputable def DeflationOutput.toFullSVD {n₀ n_K : ℕ} (out : DeflationOutput n₀ n_K) :
    Matrix.FullSVD n₀ n_K :=
  assembleDeflatedFullSVD out.hr0 out.hrK out.G out.V out.d out.e

/-- Definitional expansion of `DeflationOutput.toFullSVD`. -/
theorem DeflationOutput.toFullSVD_def {n₀ n_K : ℕ} (out : DeflationOutput n₀ n_K) :
    out.toFullSVD = assembleDeflatedFullSVD out.hr0 out.hrK out.G out.V out.d out.e := rfl

/-- When `out.IsExactDeflation A` holds, `out.toFullSVD` is a valid `FullSVD` of `A`,
its singular values match `(A.toEuclideanLin).singularValues`, the first `A.rank` singular
values are strictly positive and equal those of `out.coreMatrix`, and all singular values at
indices `k ≥ A.rank` vanish identically. -/
theorem DeflationOutput.IsExactDeflation.toFullSVD_isFullSVD {n₀ n_K : ℕ}
    {out : DeflationOutput n₀ n_K} {A : Matrix (Fin n₀) (Fin n_K) ℝ}
    (hout : out.IsExactDeflation A) :
    out.toFullSVD.IsFullSVD A ∧
      (∀ i : Fin (min n₀ n_K), out.toFullSVD.s i = (A.toEuclideanLin).singularValues i) ∧
      (∀ i : Fin (min n₀ n_K), 0 < (A.toEuclideanLin).singularValues i ↔ (i : ℕ) < A.rank) ∧
      (∀ k : ℕ, A.rank ≤ k → (A.toEuclideanLin).singularValues k = 0) ∧
      (∀ p : Fin out.rBar, (A.toEuclideanLin).singularValues p =
        (out.coreMatrix.toEuclideanLin).singularValues p) := by
  rcases hout with ⟨hG, hV, hd, _, hrel, hrBar⟩
  have hasm := assembleDeflatedFullSVD_isFullSVD out.hr0 out.hrK hG hV hd out.e hrel
  rcases hasm with ⟨hfull, hs_eq, _, hpos, _, hcore⟩
  refine ⟨hfull, hs_eq, fun i ↦ by simpa [hrBar] using hpos i, fun k hk ↦ ?_, hcore⟩
  exact (LinearMap.singularValues_eq_zero_iff_le_finrank_range _).mpr
    (by simpa [Matrix.rank_eq_finrank_range_toEuclideanLin] using hk)

end DeflationOutput

/-! ### 2. Orthogonal Subblock and Cyclic-Shift Helpers on `deflateStageMatrix` -/

section StageHelpers

/-- Left-multiplication of `deflateStageMatrix` by `(embedSubblockOrthog htn Q)ᵀ` acts directly
as `Qᵀ * A_trail` on the active trailing block. -/
theorem mul_embedSubblockOrthog_transpose_left {n₀ n_K t n' m' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ)
    (Q : Matrix (Fin n') (Fin n') ℝ) :
    (embedSubblockOrthog (R := ℝ) htn Q)ᵀ *
        deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail =
      deflateStageMatrix n₀ n_K t n' m' htn htm d e (Qᵀ * A_trail) := by
  ext i j
  rw [Matrix.mul_apply, deflateStageMatrix_apply]
  by_cases hi : t ≤ (i : ℕ) ∧ (i : ℕ) < t + n'
  · rw [dite_eq_right (by omega), dite_eq_left hi.2]
    have hsum :
        (∑ k : Fin n₀, (embedSubblockOrthog (R := ℝ) htn Q)ᵀ i k *
          deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail k j) =
        ∑ r : Fin n', Qᵀ ⟨(i : ℕ) - t, by omega⟩ r *
          deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail ⟨t + r, by omega⟩ j := by
      rw [← Finset.sum_filter_of_ne (p := fun k : Fin n₀ ↦ t ≤ (k : ℕ) ∧ (k : ℕ) < t + n')
        (fun k _ hne ↦ by
          by_contra hnot
          have h0 : (embedSubblockOrthog (R := ℝ) htn Q)ᵀ i k = 0 := by
            rw [transpose_embedSubblockOrthog, embedSubblockOrthog_apply, dite_eq_left hi,
              dite_eq_right hnot]
          exact hne (by rw [h0, zero_mul]))]
      refine (Finset.sum_bij (fun (r : Fin n') _ ↦ (⟨t + r, by omega⟩ : Fin n₀))
        (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun a _ b _ h ↦ Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega))
        (fun k hk ↦ ⟨⟨(k : ℕ) - t, by have := (Finset.mem_filter.mp hk).2; omega⟩,
          Finset.mem_univ _, Fin.ext (by
            have := (Finset.mem_filter.mp hk).2; dsimp; omega)⟩)
        (fun r _ ↦ by
          have hr1 : t ≤ (⟨t + r, by omega⟩ : Fin n₀).val ∧
              (⟨t + r, by omega⟩ : Fin n₀).val < t + n' := ⟨by dsimp; omega, by dsimp; omega⟩
          rw [transpose_embedSubblockOrthog, embedSubblockOrthog_apply, dite_eq_left hi,
            dite_eq_left hr1]
          congr 2; exact Fin.ext (by dsimp; omega))).symm
    rw [hsum]
    by_cases hj : t ≤ (j : ℕ) ∧ (j : ℕ) < t + m'
    · rw [dite_eq_left hj, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [deflateStageMatrix_apply, dite_eq_right (by dsimp; omega),
        dite_eq_left (by dsimp; omega), dite_eq_left hj]
      congr 2; exact Fin.ext (by dsimp; omega)
    · rw [dite_eq_right hj]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [deflateStageMatrix_apply, dite_eq_right (by dsimp; omega),
        dite_eq_left (by dsimp; omega), dite_eq_right hj, mul_zero]
  · rw [Finset.sum_eq_single i
      (fun k _ hk ↦ by
        rw [transpose_embedSubblockOrthog, embedSubblockOrthog_apply, dite_eq_right hi,
          ite_eq_right (fun h ↦ hk (Fin.ext h.symm)), zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [transpose_embedSubblockOrthog, embedSubblockOrthog_apply, dite_eq_right hi,
      ite_eq_left rfl, one_mul, deflateStageMatrix_apply]
    by_cases hi_lt : (i : ℕ) < t
    · rw [dite_eq_left hi_lt, dite_eq_left hi_lt]
    · rw [dite_eq_right hi_lt, dite_eq_right hi_lt, dite_eq_right (by omega),
        dite_eq_right (by omega)]

/-- Right-multiplication of `deflateStageMatrix` by `embedSubblockOrthog htm Q` acts as
`A_trail * Q` on the active block whenever `Q` fixes coordinate `0` or the coupling entry
`e (t - 1)` vanishes. -/
theorem deflateStageMatrix_mul_embedSubblockOrthog_right {n₀ n_K t n' m' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ)
    (Q : Matrix (Fin m') (Fin m') ℝ)
    (hQ : (∀ hm' : 0 < m',
        (∀ a : Fin m', Q a ⟨0, hm'⟩ = if (a : ℕ) = 0 then 1 else 0) ∧
        (∀ b : Fin m', Q ⟨0, hm'⟩ b = if (b : ℕ) = 0 then 1 else 0)) ∨
      (∀ ht : 0 < t, e ⟨t - 1, by omega⟩ = 0)) :
    deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail *
        embedSubblockOrthog (R := ℝ) htm Q =
      deflateStageMatrix n₀ n_K t n' m' htn htm d e (A_trail * Q) := by
  ext i j
  rw [Matrix.mul_apply, deflateStageMatrix_apply]
  by_cases hi : (i : ℕ) < t
  · rw [dite_eq_left hi]
    by_cases hj_act : t ≤ (j : ℕ) ∧ (j : ℕ) < t + m'
    · have hj_ne_i : (j : ℕ) ≠ (i : ℕ) := by omega
      rw [ite_eq_right hj_ne_i]
      by_cases hj_t : (j : ℕ) = t
      · by_cases hi_last : (i : ℕ) + 1 = t
        · rw [ite_eq_left (by omega)]
          have ht_pos : 0 < t := by omega
          have hm'_pos : 0 < m' := by omega
          have hfin : (⟨(i : ℕ), hi⟩ : Fin t) = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rcases hQ with hQ0 | he0
          · let kt : Fin n_K := ⟨t, by omega⟩
            have hkt_val : (kt : ℕ) = t := rfl
            rw [Finset.sum_eq_single kt
              (fun k _ hk ↦ by
                rw [embedSubblockOrthog_apply]
                by_cases hk_act : t ≤ (k : ℕ) ∧ (k : ℕ) < t + m'
                · rw [dite_eq_left hk_act, dite_eq_left hj_act]
                  have h1 : (⟨(j : ℕ) - t, by omega⟩ : Fin m') = ⟨0, hm'_pos⟩ :=
                    Fin.ext (by dsimp; omega)
                  have hne0 : (⟨(k : ℕ) - t, by omega⟩ : Fin m').val ≠ 0 := by
                    intro h; apply hk; exact Fin.ext (by dsimp at h; rw [hkt_val]; omega)
                  rw [h1, (hQ0 hm'_pos).1 _, ite_eq_right hne0, mul_zero]
                · rw [dite_eq_right hk_act,
                    ite_eq_right (fun h ↦ hk (Fin.ext (by rw [hkt_val]; omega))), mul_zero])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            rw [embedSubblockOrthog_apply, dite_eq_left (show t ≤ (kt : ℕ) ∧ (kt : ℕ) < t + m' from
                ⟨by omega, by omega⟩),
              dite_eq_left hj_act]
            have h00 : (⟨(kt : ℕ) - t, by omega⟩ : Fin m') = ⟨0, hm'_pos⟩ :=
              Fin.ext (by simp [kt])
            have hj0 : (⟨(j : ℕ) - t, by omega⟩ : Fin m') = ⟨0, hm'_pos⟩ :=
              Fin.ext (by dsimp; omega)
            rw [h00, hj0, (hQ0 hm'_pos).1 ⟨0, hm'_pos⟩, ite_eq_left rfl, mul_one,
              deflateStageMatrix_apply, dite_eq_left hi, ite_eq_right (by omega),
              ite_eq_left (by omega)]
          · rw [hfin, he0 ht_pos]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rw [deflateStageMatrix_apply, dite_eq_left hi]
            by_cases hk1 : (k : ℕ) = (i : ℕ)
            · rw [ite_eq_left hk1, embedSubblockOrthog_apply, dite_eq_right (by omega),
                ite_eq_right (by omega), mul_zero]
            · by_cases hk2 : (k : ℕ) = (i : ℕ) + 1
              · rw [ite_eq_right hk1, ite_eq_left hk2]
                have hfk : (⟨(i : ℕ), hi⟩ : Fin t) = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hfk, he0 ht_pos, zero_mul]
              · rw [ite_eq_right hk1, ite_eq_right hk2, zero_mul]
        · rw [ite_eq_right (by omega)]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [deflateStageMatrix_apply, dite_eq_left hi]
          by_cases hk1 : (k : ℕ) = (i : ℕ)
          · rw [ite_eq_left hk1, embedSubblockOrthog_apply, dite_eq_right (by omega),
              ite_eq_right (by omega), mul_zero]
          · by_cases hk2 : (k : ℕ) = (i : ℕ) + 1
            · rw [ite_eq_right hk1, ite_eq_left hk2, embedSubblockOrthog_apply,
                dite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
            · rw [ite_eq_right hk1, ite_eq_right hk2, zero_mul]
      · rw [ite_eq_right (by omega)]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [deflateStageMatrix_apply, dite_eq_left hi]
        by_cases hk1 : (k : ℕ) = (i : ℕ)
        · rw [ite_eq_left hk1, embedSubblockOrthog_apply, dite_eq_right (by omega),
            ite_eq_right (by omega), mul_zero]
        · by_cases hk2 : (k : ℕ) = (i : ℕ) + 1
          · rw [ite_eq_right hk1, ite_eq_left hk2]
            by_cases hkt : t ≤ (k : ℕ) ∧ (k : ℕ) < t + m'
            · rcases hQ with hQ0 | he0
              · have hm'_pos : 0 < m' := by omega
                rw [embedSubblockOrthog_apply, dite_eq_left hkt, dite_eq_left hj_act]
                have h00 : (⟨(k : ℕ) - t, by omega⟩ : Fin m') = ⟨0, hm'_pos⟩ :=
                  Fin.ext (by dsimp; omega)
                have hj0_ne : (⟨(j : ℕ) - t, by omega⟩ : Fin m').val ≠ 0 := by dsimp; omega
                rw [h00, (hQ0 hm'_pos).2 _, ite_eq_right hj0_ne, mul_zero]
              · have hfk : (⟨(i : ℕ), hi⟩ : Fin t) = ⟨t - 1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hfk, he0 (by omega), zero_mul]
            · rw [embedSubblockOrthog_apply, dite_eq_right hkt, ite_eq_right (by omega), mul_zero]
          · rw [ite_eq_right hk1, ite_eq_right hk2, zero_mul]
    · rw [Finset.sum_eq_single j
        (fun k _ hk ↦ by
          rw [embedSubblockOrthog_apply]
          by_cases hk_act : t ≤ (k : ℕ) ∧ (k : ℕ) < t + m'
          · rw [dite_eq_left hk_act, dite_eq_right hj_act, mul_zero]
          · rw [dite_eq_right hk_act, ite_eq_right (fun h ↦ hk (Fin.ext h)), mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [embedSubblockOrthog_apply, dite_eq_right hj_act, ite_eq_left rfl, mul_one,
        deflateStageMatrix_apply, dite_eq_left hi]
  · rw [dite_eq_right hi]
    by_cases hi_act : (i : ℕ) < t + n'
    · rw [dite_eq_left hi_act]
      by_cases hj_act : t ≤ (j : ℕ) ∧ (j : ℕ) < t + m'
      · rw [dite_eq_left hj_act, Matrix.mul_apply]
        have hsum :
            (∑ k : Fin n_K, deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail i k *
              embedSubblockOrthog (R := ℝ) htm Q k j) =
            ∑ c : Fin m', A_trail ⟨(i : ℕ) - t, by omega⟩ c *
              Q c ⟨(j : ℕ) - t, by omega⟩ := by
          rw [← Finset.sum_filter_of_ne (p := fun k : Fin n_K ↦ t ≤ (k : ℕ) ∧ (k : ℕ) < t + m')
            (fun k _ hne ↦ by
              by_contra hnot
              have h0 : deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail i k = 0 := by
                rw [deflateStageMatrix_apply, dite_eq_right hi, dite_eq_left hi_act,
                  dite_eq_right hnot]
              exact hne (by rw [h0, zero_mul]))]
          refine (Finset.sum_bij (fun (c : Fin m') _ ↦ (⟨t + c, by omega⟩ : Fin n_K))
            (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            (fun a _ b _ h ↦ Fin.ext (by
              have := congrArg Fin.val h; dsimp at this; omega))
            (fun k hk ↦ ⟨⟨(k : ℕ) - t, by have := (Finset.mem_filter.mp hk).2; omega⟩,
              Finset.mem_univ _, Fin.ext (by
                have := (Finset.mem_filter.mp hk).2; dsimp; omega)⟩)
            (fun c _ ↦ by
              have hc : t ≤ t + (c : ℕ) ∧ t + (c : ℕ) < t + m' := ⟨by omega, by omega⟩
              rw [deflateStageMatrix_apply, dite_eq_right hi, dite_eq_left hi_act,
                dite_eq_left hc, embedSubblockOrthog_apply, dite_eq_left hc, dite_eq_left hj_act]
              congr 2 <;> exact Fin.ext (by dsimp; omega))).symm
        exact hsum
      · rw [dite_eq_right hj_act]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [deflateStageMatrix_apply, dite_eq_right hi, dite_eq_left hi_act]
        by_cases hk : t ≤ (k : ℕ) ∧ (k : ℕ) < t + m'
        · rw [dite_eq_left hk, embedSubblockOrthog_apply, dite_eq_left hk, dite_eq_right hj_act,
            mul_zero]
        · rw [dite_eq_right hk, zero_mul]
    · rw [dite_eq_right hi_act]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [deflateStageMatrix_apply, dite_eq_right hi, dite_eq_right hi_act, zero_mul]

/-- Cycling a zero row `p` of `A_trail` to the bottom via `cycleToEndPerm` shrinks `n'` by `1`
and updates `A_trail` to `deleteRow p A_trail`. -/
theorem deflateStageMatrix_cycleZeroRow_shrink {n₀ n_K t n' m' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (p : Fin n')
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ)
    (hp : ∀ j : Fin m', A_trail p j = 0) :
    (embedSubblockOrthog (R := ℝ) htn (cycleToEndPerm n' p ℝ))ᵀ *
        deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail =
      deflateStageMatrix n₀ n_K t (n' - 1) m' (by omega) htm d e (deleteRow p A_trail) := by
  rw [mul_embedSubblockOrthog_transpose_left]
  ext i j
  simp only [deflateStageMatrix_apply]
  by_cases hi : (i : ℕ) < t
  · rw [dite_eq_left hi, dite_eq_left hi]
  · rw [dite_eq_right hi, dite_eq_right hi]
    by_cases hi1 : (i : ℕ) < t + (n' - 1)
    · have hi' : (i : ℕ) < t + n' := by omega
      rw [dite_eq_left hi', dite_eq_left hi1]
      split_ifs with hj
      · rw [transpose_cycleToEndPerm_mul_apply_of_row_eq_zero p hp]
        exact dite_eq_left (by dsimp; omega)
      · rfl
    · rw [dite_eq_right hi1]
      by_cases hi' : (i : ℕ) < t + n'
      · rw [dite_eq_left hi']
        split_ifs with hj
        · rw [transpose_cycleToEndPerm_mul_apply_of_row_eq_zero p hp]
          exact dite_eq_right (by dsimp; omega)
        · rfl
      · rw [dite_eq_right hi']

/-- Cycling a zero column `q` of `A_trail` to the right via `cycleToEndPerm` shrinks `m'` by `1`
and updates `A_trail` to `deleteCol q A_trail` when either `1 ≤ q` or `e (t - 1) = 0`. -/
theorem deflateStageMatrix_cycleZeroCol_shrink {n₀ n_K t n' m' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (q : Fin m')
    (d e : Fin t → ℝ) (A_trail : Matrix (Fin n') (Fin m') ℝ)
    (hq : ∀ i : Fin n', A_trail i q = 0)
    (hguard : 1 ≤ (q : ℕ) ∨ (∀ ht : 0 < t, e ⟨t - 1, by omega⟩ = 0)) :
    deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail *
        embedSubblockOrthog (R := ℝ) htm (cycleToEndPerm m' q ℝ) =
      deflateStageMatrix n₀ n_K t n' (m' - 1) htn (by omega) d e (deleteCol q A_trail) := by
  have hQ : (∀ hm' : 0 < m',
        (∀ a : Fin m', cycleToEndPerm m' q ℝ a ⟨0, hm'⟩ = if (a : ℕ) = 0 then 1 else 0) ∧
        (∀ b : Fin m', cycleToEndPerm m' q ℝ ⟨0, hm'⟩ b = if (b : ℕ) = 0 then 1 else 0)) ∨
      (∀ ht : 0 < t, e ⟨t - 1, by omega⟩ = 0) := by
    rcases hguard with hq1 | he0
    · refine Or.inl fun hm' ↦ ⟨fun a ↦ ?_, fun b ↦ ?_⟩
      · rw [cycleToEndPerm_apply, ite_eq_left (show (⟨0, hm'⟩ : Fin m').val < (q : ℕ) from by
          dsimp; exact hq1)]
      · rw [cycleToEndPerm_apply]
        by_cases hb0 : (b : ℕ) = 0
        · rw [ite_eq_left hb0, ite_eq_left (show (b : ℕ) < (q : ℕ) by omega),
            ite_eq_left (show (⟨0, hm'⟩ : Fin m').val = (b : ℕ) from by simp [hb0])]
        · rw [ite_eq_right hb0]
          by_cases h1 : (b : ℕ) < (q : ℕ)
          · rw [ite_eq_left h1]; exact ite_eq_right (by dsimp; omega)
          · rw [ite_eq_right h1]
            by_cases h2 : (b : ℕ) + 1 < m'
            · rw [ite_eq_left h2]; exact ite_eq_right (by dsimp; omega)
            · rw [ite_eq_right h2]
              exact ite_eq_right (fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega)
    · exact Or.inr he0
  rw [deflateStageMatrix_mul_embedSubblockOrthog_right htn htm d e A_trail
    (cycleToEndPerm m' q ℝ) hQ]
  ext i j
  simp only [deflateStageMatrix_apply]
  by_cases hi : (i : ℕ) < t
  · rw [dite_eq_left hi, dite_eq_left hi]
  · rw [dite_eq_right hi, dite_eq_right hi]
    by_cases hi' : (i : ℕ) < t + n'
    · rw [dite_eq_left hi', dite_eq_left hi']
      by_cases hj1 : t ≤ (j : ℕ) ∧ (j : ℕ) < t + (m' - 1)
      · have hj' : t ≤ (j : ℕ) ∧ (j : ℕ) < t + m' := ⟨hj1.1, by omega⟩
        rw [dite_eq_left hj', dite_eq_left hj1, mul_cycleToEndPerm_apply_of_col_eq_zero q hq]
        exact dite_eq_left (by dsimp; omega)
      · rw [dite_eq_right hj1]
        by_cases hj' : t ≤ (j : ℕ) ∧ (j : ℕ) < t + m'
        · rw [dite_eq_left hj', mul_cycleToEndPerm_apply_of_col_eq_zero q hq]
          exact dite_eq_right (by dsimp; omega)
        · rw [dite_eq_right hj']
    · rw [dite_eq_right hi', dite_eq_right hi']

private lemma cycleToEndPerm_zero_delete_eq_peelTopLeft {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) :
    deleteRow (0 : Fin (n + 1)) (deleteCol (0 : Fin (m + 1))
      (padOneTopLeft M * elemUpp (m + 1) 0 (0 : ℝ) (0 : ℝ))) = M := by
  ext i j
  rw [deleteRow_apply, deleteCol_apply]
  change (padOneTopLeft M * elemUpp (m + 1) 0 (0 : ℝ) (0 : ℝ))
    ⟨if (i : ℕ) < 0 then (i : ℕ) else (i : ℕ) + 1, _⟩
    ⟨if (j : ℕ) < 0 then (j : ℕ) else (j : ℕ) + 1, _⟩ = M i j
  simp only [Nat.not_lt_zero, ↓reduceIte]
  change (padOneTopLeft M * elemUpp (m + 1) 0 (0 : ℝ) (0 : ℝ))
    ⟨(i : ℕ) + 1, by omega⟩ ⟨(j : ℕ) + 1, by omega⟩ = M i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨(j : ℕ) + 1, by omega⟩ : Fin (m + 1))
    (fun k _ hk ↦ by
      rw [elemUpp_def, biupp_apply]
      have hne : (k : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hk (Fin.ext h)
      rw [ite_eq_right hne]
      split_ifs <;> exact mul_zero _)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [elemUpp_def, biupp_apply, ite_eq_left rfl, ite_eq_right (by dsimp; omega), mul_one,
    padOneTopLeft_apply, dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega)]
  congr 1

/-- Column `0` and row `0` of `padOneTopLeft M * elemUpp (m + 1) 0 0 0` vanish identically. -/
theorem padOneTopLeft_mul_elemUpp_zero_col0 {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) :
    (∀ i : Fin (n + 1), (padOneTopLeft M * elemUpp (m + 1) 0 (0 : ℝ) (0 : ℝ)) i 0 = 0) ∧
      (∀ j : Fin (m + 1), (padOneTopLeft M * elemUpp (m + 1) 0 (0 : ℝ) (0 : ℝ)) 0 j = 0) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [elemUpp_def, biupp_apply]; by_cases hk0 : (k : ℕ) = 0 <;> simp [hk0]
  · rw [Matrix.mul_apply, Fin.sum_univ_succ, padOneTopLeft_zero_zero, one_mul, elemUpp_def,
      biupp_apply]
    simp only [Fin.val_zero, le_rfl, Nat.zero_lt_one, and_self, ↓reduceIte, zero_add]
    split_ifs <;> simp

/-- Peeling a zero diagonal entry `d_new = 0` (`e_new = 0`) out of `(n'' + 1) × (m'' + 1)` via
left and right `cycleToEndPerm ... 0` shifts shrinks both active dimensions by `1` whenever
`e (t - 1) = 0`. -/
theorem deflateStageMatrix_peel_zero_diag {n₀ n_K t n'' m'' : ℕ}
    (htn : t + (n'' + 1) ≤ n₀) (htm : t + (m'' + 1) ≤ n_K)
    (d e : Fin t → ℝ) (A_next : Matrix (Fin n'') (Fin m'') ℝ)
    (he_last : ∀ ht : 0 < t, e ⟨t - 1, by omega⟩ = 0) :
    let M := padOneTopLeft A_next * elemUpp (m'' + 1) 0 (0 : ℝ) (0 : ℝ)
    (embedSubblockOrthog (R := ℝ) htn (cycleToEndPerm (n'' + 1) 0 ℝ))ᵀ *
        (deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1) htn htm d e M *
          embedSubblockOrthog (R := ℝ) htm (cycleToEndPerm (m'' + 1) 0 ℝ)) =
      deflateStageMatrix n₀ n_K t n'' m'' (by omega) (by omega) d e A_next := by
  intro M
  have hcol0 : ∀ i : Fin (n'' + 1), M i 0 = 0 := (padOneTopLeft_mul_elemUpp_zero_col0 A_next).1
  have hrow0 : ∀ j : Fin (m'' + 1), M 0 j = 0 := (padOneTopLeft_mul_elemUpp_zero_col0 A_next).2
  have hrow0_del : ∀ j : Fin m'', deleteCol (0 : Fin (m'' + 1)) M 0 j = 0 := fun j ↦ by
    rw [deleteCol_apply]; exact hrow0 _
  have hcol_shrink :=
    deflateStageMatrix_cycleZeroCol_shrink htn htm (0 : Fin (m'' + 1)) d e M hcol0
      (Or.inr he_last)
  have hrow_shrink :=
    deflateStageMatrix_cycleZeroRow_shrink htn (by omega : t + m'' ≤ n_K) (0 : Fin (n'' + 1))
      d e (deleteCol (0 : Fin (m'' + 1)) M) hrow0_del
  rw [hcol_shrink]
  have hcast :
      deflateStageMatrix n₀ n_K t (n'' + 1) (m'' + 1 - 1) htn (by omega) d e
        (deleteCol (0 : Fin (m'' + 1)) M) =
      deflateStageMatrix n₀ n_K t (n'' + 1) m'' htn (by omega) d e
        (deleteCol (0 : Fin (m'' + 1)) M) := by
    congr 1
  rw [hcast, hrow_shrink, cycleToEndPerm_zero_delete_eq_peelTopLeft]
  congr 1

/-- Reindexing equality between `padOneTopLeft` and `blockOneSum`. -/
theorem padOneTopLeft_eq_blockOneSum {n m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin n) (Fin m) R) : padOneTopLeft M = blockOneSum M := by
  ext i j; simp [padOneTopLeft_apply, blockOneSum_apply]

/-- Orthogonal equivalence `(Gᵀ * A * V).rank = A.rank` for `G ∈ O(n₀)` and `V ∈ O(n_K)`. -/
theorem rank_transpose_mul_self_orthog {n₀ n_K : ℕ}
    {G : Matrix (Fin n₀) (Fin n₀) ℝ} {V : Matrix (Fin n_K) (Fin n_K) ℝ}
    (hG : G ∈ Matrix.orthogonalGroup (Fin n₀) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin n_K) ℝ)
    (A : Matrix (Fin n₀) (Fin n_K) ℝ) :
    (Gᵀ * A * V).rank = A.rank := by
  have hG_unit : IsUnit Gᵀ.det := by
    have hmul : Gᵀ * G = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n₀) ℝ).mp hG
    exact IsUnit.of_mul_eq_one G.det (by rw [← Matrix.det_mul, hmul, Matrix.det_one])
  have hV_unit : IsUnit V.det := by
    have hmul : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n_K) ℝ).mp hV
    exact IsUnit.of_mul_eq_one Vᵀ.det (by rw [← Matrix.det_mul, hmul, Matrix.det_one])
  rw [Matrix.rank_mul_eq_left_of_isUnit_det V (Gᵀ * A) hV_unit,
    Matrix.rank_mul_eq_right_of_isUnit_det Gᵀ A hG_unit]

/-- Exact deflation terminal certificate when `n' = 0 ∨ m' = 0` and the coupling entry
`e (t - 1)` already vanishes. -/
theorem isExactDeflation_of_done {n₀ n_K t n' m' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K)
    {G : Matrix (Fin n₀) (Fin n₀) ℝ} {V : Matrix (Fin n_K) (Fin n_K) ℝ}
    {d e : Fin t → ℝ} {A_trail : Matrix (Fin n') (Fin m') ℝ}
    {A_init : Matrix (Fin n₀) (Fin n_K) ℝ}
    (hG : G ∈ Matrix.orthogonalGroup (Fin n₀) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin n_K) ℝ)
    (hd : ∀ p, 0 < d p) (he : ∀ p, 0 ≤ e p)
    (hterm : n' = 0 ∨ m' = 0) (he_last : ∀ ht : 0 < t, e ⟨t - 1, by omega⟩ = 0)
    (hmat : Gᵀ * A_init * V = deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail) :
    DeflationOutput.IsExactDeflation
      ⟨t, by omega, by omega, G, V, d, fun p ↦ e ⟨p, by omega⟩⟩ A_init := by
  have hdone := deflateStageMatrix_done htn htm d e A_trail hterm he_last
  rw [← hmat] at hdone
  rcases hdone with ⟨_, _, hfac, hdet⟩
  have hrank_eq : t = A_init.rank := by
    rw [← (hdet hd).2, rank_transpose_mul_self_orthog hG hV]
  rw [DeflationOutput.isExactDeflation_iff]
  exact ⟨hG, hV, hd, fun p ↦ he _, by rwa [DeflationOutput.coreMatrix_def], hrank_eq⟩

/-- Exact deflation terminal certificate when `n' = 0 ∨ m' = 0` using `chaseZeroCol` to eliminate
any nonzero coupling entry `e (t - 1)`. -/
theorem isExactDeflation_chaseDone {n₀ n_K t n' m' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (ht1 : t + 1 ≤ n_K)
    {G : Matrix (Fin n₀) (Fin n₀) ℝ} {V : Matrix (Fin n_K) (Fin n_K) ℝ}
    {d e : Fin t → ℝ} {A_trail : Matrix (Fin n') (Fin m') ℝ}
    {A_init : Matrix (Fin n₀) (Fin n_K) ℝ}
    (hG : G ∈ Matrix.orthogonalGroup (Fin n₀) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin n_K) ℝ)
    (hd : ∀ p, 0 < d p) (he : ∀ p, 0 ≤ e p)
    (hterm : n' = 0 ∨ m' = 0)
    (hmat : Gᵀ * A_init * V = deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail) :
    let chase := chaseZeroCol n_K t ht1 d e
    DeflationOutput.IsExactDeflation
      ⟨t, by omega, by omega, G, V * chase.2.2, chase.1, fun p ↦ chase.2.1 ⟨p, by omega⟩⟩
      A_init := by
  have hcol0 : ∀ (r : Fin n') (hm' : 0 < m'), A_trail r ⟨0, hm'⟩ = 0 := fun r hm' ↦ by
    rcases hterm with rfl | rfl; exacts [Fin.elim0 r, absurd hm' (Nat.not_lt_zero 0)]
  have hchase := chaseZeroCol_spec htn htm ht1 d e A_trail hd he hcol0
  rcases hc_eq : chaseZeroCol n_K t ht1 d e with ⟨d', e', R_chase⟩
  rw [hc_eq] at hchase
  rcases hchase with ⟨hR_orth, hd', he', he'_last, _, hmul_chase, _⟩
  have hmat_fin : Gᵀ * A_init * (V * R_chase) =
      deflateStageMatrix n₀ n_K t n' m' htn htm d' e' A_trail := by
    calc Gᵀ * A_init * (V * R_chase) = (Gᵀ * A_init * V) * R_chase := by simp [Matrix.mul_assoc]
      _ = deflateStageMatrix n₀ n_K t n' m' htn htm d' e' A_trail := by rw [hmat, hmul_chase]
  dsimp only
  exact isExactDeflation_of_done htn htm hG (Submonoid.mul_mem _ hV hR_orth)
    hd' he' hterm he'_last hmat_fin

/-- Exact deflation terminal certificate when `A_trail = 0`, using `chaseZeroCol` to eliminate any
nonzero coupling entry `e (t - 1)`. -/
theorem isExactDeflation_chaseZeroTrail {n₀ n_K t n' m' : ℕ}
    (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (ht1 : t + 1 ≤ n_K)
    {G : Matrix (Fin n₀) (Fin n₀) ℝ} {V : Matrix (Fin n_K) (Fin n_K) ℝ}
    {d e : Fin t → ℝ} {A_trail : Matrix (Fin n') (Fin m') ℝ}
    {A_init : Matrix (Fin n₀) (Fin n_K) ℝ}
    (hG : G ∈ Matrix.orthogonalGroup (Fin n₀) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin n_K) ℝ)
    (hd : ∀ p, 0 < d p) (he : ∀ p, 0 ≤ e p) (hz : A_trail = 0)
    (hmat : Gᵀ * A_init * V = deflateStageMatrix n₀ n_K t n' m' htn htm d e A_trail) :
    let chase := chaseZeroCol n_K t ht1 d e
    DeflationOutput.IsExactDeflation
      ⟨t, by omega, by omega, G, V * chase.2.2, chase.1, fun p ↦ chase.2.1 ⟨p, by omega⟩⟩
      A_init := by
  subst hz
  have hchase := chaseZeroCol_spec htn htm ht1 d e (0 : Matrix (Fin n') (Fin m') ℝ) hd he
    (fun _ _ ↦ rfl)
  rcases hc_eq : chaseZeroCol n_K t ht1 d e with ⟨d', e', R_chase⟩
  rw [hc_eq] at hchase
  rcases hchase with ⟨hR_orth, hd', he', he'_last, _, hmul_chase, _⟩
  have hstage0 : deflateStageMatrix n₀ n_K t n' m' htn htm d' e' (0 : Matrix (Fin n') (Fin m') ℝ) =
      deflateStageMatrix n₀ n_K t 0 0 (by omega) (by omega) d' e' 0 := by
    ext i j; simp only [deflateStageMatrix_apply]; split_ifs <;> rfl
  have hmat_fin : Gᵀ * A_init * (V * R_chase) =
      deflateStageMatrix n₀ n_K t 0 0 (by omega) (by omega) d' e' 0 := by
    calc Gᵀ * A_init * (V * R_chase) = (Gᵀ * A_init * V) * R_chase := by simp [Matrix.mul_assoc]
      _ = deflateStageMatrix n₀ n_K t n' m' htn htm d' e' 0 := by rw [hmat, hmul_chase]
      _ = deflateStageMatrix n₀ n_K t 0 0 (by omega) (by omega) d' e' 0 := hstage0
  dsimp only
  exact isExactDeflation_of_done (by omega) (by omega) hG (Submonoid.mul_mem _ hV hR_orth)
    hd' he' (Or.inl rfl) he'_last hmat_fin

end StageHelpers

end Papers.arxiv_2510_10502
