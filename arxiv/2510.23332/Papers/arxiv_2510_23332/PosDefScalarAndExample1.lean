module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyi Teng, Dan Wang, Wei Chen, Yulong Gao,
   "Quadratic Truncated Random Return in Distributional LQR: Positive Definiteness, Density, and
   Log-Concavity", arXiv:2510.23332, https://arxiv.org/abs/2510.23332. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23332.QuadraticAndPosDef
public import PaperLib.Analysis.TotalPositivity.PosDefCriterion
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Lp.PiLp
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Unconditional Positive Definiteness, Scalar Proposition 3.2, and Example 3.1

This module proves unconditional positive definiteness of the quadratic-return block matrix $H_N$,
formalizes Proposition 3.2 (`Sec/main-results.tex:123-131`) via Sylvester's leading principal
minor criterion for scalar systems ($n = 1$), and verifies Example 3.1 (`Exam:exam1`).

## Source correspondence

* `Sec/main-results.tex:123-131` (Proposition 3.2): `scalarBlockH`, `scalarBlockH_det`,
  `scalarBlockH_leadingPrincipalMinor_pos`, `blockH_posDef_fin_one`; unconditional counterpart
  `blockH_posDef_of_isLyapunovSol`.
* `Sec/main-results.tex:138-188` (`Exam:exam1`): `exam1A`, `exam1B`, `exam1Q`, `exam1R`, `exam1K`,
  `exam1Gamma`, `exam1P`, `exam1_closedLoopMat_l2_opNorm_le`, `exam1_isLyapunovSol`,
  `exam1P_posDef`, `exam1_spectralBoundBar_lt_and_assumptionPhi`.

## Formalization Notes

None for the results in this module (`Exam:exam1` validates Assumption `\ref{Ass:phi}` and
$H_N \succ 0$ on the data-center cooling parameters).
-/

public section

noncomputable section

open Matrix
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2510_23332

section UnconditionalAndScalar

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

private def trajState (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    {N : ℕ} (w : Fin N → n → ℝ) : ℕ → n → ℝ
  | 0 => 0
  | t + 1 =>
    if h : t < N then closedLoopMat A B K *ᵥ trajState A B K w t + w ⟨t, h⟩
    else 0

private lemma trajState_eq_sum (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    {N : ℕ} (w : Fin N → n → ℝ) :
    ∀ {t : ℕ} (_ : t ≤ N),
      trajState A B K w t =
        ∑ j ∈ Finset.univ.filter (fun s : Fin N ↦ s.1 < t),
          closedLoopMat A B K ^ (t - 1 - j.1) *ᵥ w j
  | 0, _ => by
    simp [trajState]
  | t + 1, ht => by
    have ht_lt : t < N := ht
    have hrec := trajState_eq_sum A B K w (Nat.le_of_lt ht_lt)
    rw [trajState]
    split_ifs
    rw [hrec, Matrix.mulVec_sum]
    have hsplit : Finset.univ.filter (fun s : Fin N ↦ s.1 < t + 1) =
        insert ⟨t, ht_lt⟩ (Finset.univ.filter (fun s : Fin N ↦ s.1 < t)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨t, ht_lt⟩ : Fin N) ∉ Finset.univ.filter (fun s : Fin N ↦ s.1 < t) := by
      simp
    rw [hsplit, Finset.sum_insert hnotmem, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      Matrix.one_mulVec, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j.1 < t := (Finset.mem_filter.mp hj).2
    rw [Matrix.mulVec_mulVec, ← pow_succ']
    congr 2
    omega

private lemma blockH_dotProduct_eq_trajectory_sum (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (K : Matrix p n ℝ) (Q : Matrix n n ℝ) (R : Matrix p p ℝ) {γ : ℝ} {P : Matrix n n ℝ}
    (hP : P.IsSymm) (hsol : IsLyapunovSol A B K Q R γ P) :
    ∀ (N : ℕ) (w : Fin N → n → ℝ),
      stackVec w ⬝ᵥ (blockH A B K P γ N *ᵥ stackVec w) =
        (∑ t ∈ Finset.Ico 1 N,
          γ ^ t * (trajState A B K w t ⬝ᵥ (closedLoopCost Q R K *ᵥ trajState A B K w t))) +
        if N = 0 then 0
        else γ ^ N * (trajState A B K w N ⬝ᵥ (P *ᵥ trajState A B K w N))
  | 0, w => by
    simp [dotProduct]
  | 1, w => by
    have hx1 : trajState A B K w 1 = w 0 := by
      rw [trajState]
      split_ifs with h
      · simp [trajState]
      · exact absurd Nat.zero_lt_one h
    have hblock : stackVec w ⬝ᵥ (blockH A B K P γ 1 *ᵥ stackVec w) =
        γ ^ 1 * (w 0 ⬝ᵥ (P *ᵥ w 0)) := by
      simp only [dotProduct, mulVec, Fintype.sum_sigma, Fin.sum_univ_one, blockH_apply,
        blockHBlock_diag, stackVec_apply, Matrix.smul_apply, smul_eq_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [Fin.val_zero, zero_add, pow_one]
      ring
    simp [hblock, hx1]
  | m + 2, w => by
    let N := m + 1
    let w' : Fin N → n → ℝ := fun i ↦ w i.castSucc
    have htraj : ∀ t ≤ N, trajState A B K w t = trajState A B K w' t := by
      intro t ht
      induction t with
      | zero => simp [trajState]
      | succ k ih =>
        have hk : k < N := ht
        have hk2 : k < N + 1 := Nat.lt_succ_of_lt hk
        rw [trajState, trajState]
        split_ifs
        · rw [ih hk.le]; rfl
        · exact absurd hk2 (by dsimp [N] at *; omega)
    have ih := blockH_dotProduct_eq_trajectory_sum A B K Q R hP hsol N w'
    have hquad_succ :
        stackVec w ⬝ᵥ (blockH A B K P γ (N + 1) *ᵥ stackVec w) =
          stackVec w' ⬝ᵥ (blockH A B K P γ N *ᵥ stackVec w') +
          γ ^ (N + 1) * (w (Fin.last N) ⬝ᵥ (P *ᵥ w (Fin.last N))) +
          2 * γ ^ (N + 1) *
            (w (Fin.last N) ⬝ᵥ (P *ᵥ (closedLoopMat A B K *ᵥ trajState A B K w' N))) := by
      let A_K := closedLoopMat A B K
      have hLHS := truncatedReturn_eq_quadReturnForm A B K hP γ (N + 1) 0 w
      have hIH := truncatedReturn_eq_quadReturnForm A B K hP γ N 0 w'
      have htr1 :
          truncatedReturn A B K P γ (N + 1) 0 w =
            stackVec w ⬝ᵥ (blockH A B K P γ (N + 1) *ᵥ stackVec w) := by
        rw [hLHS, quadReturnForm_def]
        have hlin : linearCoeff A B K P γ (N + 1) 0 = 0 := by
          ext ⟨i, u⟩; simp [linearCoeff_apply, Matrix.mulVec_zero]
        have hcon : constCoeff P 0 = 0 := by simp [constCoeff_def]
        rw [hlin, hcon, zero_dotProduct, mul_zero, add_zero, add_zero]
      have htr2 :
          truncatedReturn A B K P γ N 0 w' =
            stackVec w' ⬝ᵥ (blockH A B K P γ N *ᵥ stackVec w') := by
        rw [hIH, quadReturnForm_def]
        have hlin : linearCoeff A B K P γ N 0 = 0 := by
          ext ⟨i, u⟩; simp [linearCoeff_apply, Matrix.mulVec_zero]
        have hcon : constCoeff P 0 = 0 := by simp [constCoeff_def]
        rw [hlin, hcon, zero_dotProduct, mul_zero, add_zero, add_zero]
      rw [← htr1, ← htr2]
      simp only [truncatedReturn_def, Matrix.mulVec_zero, dotProduct_zero, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero]
      have heq_off :
          (∑ i : Fin N, γ ^ (i.1 + 1) * (w i.castSucc ⬝ᵥ (P *ᵥ ∑ τ ∈ Finset.filter
              (fun t : Fin (N + 1) ↦ t.1 < i.1) Finset.univ, A_K ^ (i.1 - τ.1) *ᵥ w τ))) =
            ∑ i : Fin N, γ ^ (i.1 + 1) * (w' i ⬝ᵥ (P *ᵥ ∑ τ ∈ Finset.filter
              (fun t : Fin N ↦ t.1 < i.1) Finset.univ, A_K ^ (i.1 - τ.1) *ᵥ w' τ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 3
        symm
        refine Finset.sum_nbij Fin.castSucc ?_ ?_ ?_ ?_
        · intro τ hτ
          simpa [Finset.mem_filter] using (Finset.mem_filter.mp hτ).2
        · intro a _ b _ h; exact Fin.castSucc_injective N h
        · intro t ht
          have ht_lt : t.1 < N := lt_trans (Finset.mem_filter.mp ht).2 i.2
          refine ⟨⟨t.1, ht_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp ht).2⟩, Fin.ext rfl⟩
        · intro _ _; rfl
      have hlast_off :
          (∑ τ ∈ Finset.filter (fun t : Fin (N + 1) ↦ t.1 < N) Finset.univ,
              A_K ^ (N - τ.1) *ᵥ w τ) =
            A_K *ᵥ trajState A B K w' N := by
        rw [trajState_eq_sum A B K w' le_rfl, Matrix.mulVec_sum]
        symm
        refine Finset.sum_nbij Fin.castSucc ?_ ?_ ?_ ?_
        · intro j _; simp [Finset.mem_filter]
        · intro a _ b _ h; exact Fin.castSucc_injective N h
        · intro t ht
          have ht_lt : t.1 < N := (Finset.mem_filter.mp ht).2
          refine ⟨⟨t.1, ht_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_lt⟩, Fin.ext rfl⟩
        · intro j _
          have hj_lt : j.1 < N := j.2
          have hj_val : (j.castSucc : ℕ) = j.1 := Fin.val_castSucc j
          rw [Matrix.mulVec_mulVec, ← pow_succ']
          congr 2
          rw [hj_val]
          omega
      have hdiag_split :
          (∑ k : Fin (N + 1), γ ^ (k.1 + 1) * (w k ⬝ᵥ (P *ᵥ w k))) =
            (∑ i : Fin N, γ ^ (i.1 + 1) * (w' i ⬝ᵥ (P *ᵥ w' i))) +
              γ ^ (N + 1) * (w (Fin.last N) ⬝ᵥ (P *ᵥ w (Fin.last N))) := by
        rw [Fin.sum_univ_castSucc]; rfl
      have hoff_split :
          (∑ k : Fin (N + 1), γ ^ (k.1 + 1) * (w k ⬝ᵥ (P *ᵥ ∑ τ ∈ Finset.filter
              (fun t : Fin (N + 1) ↦ t.1 < k.1) Finset.univ, A_K ^ (k.1 - τ.1) *ᵥ w τ))) =
            (∑ i : Fin N, γ ^ (i.1 + 1) * (w' i ⬝ᵥ (P *ᵥ ∑ τ ∈ Finset.filter
              (fun t : Fin N ↦ t.1 < i.1) Finset.univ, A_K ^ (i.1 - τ.1) *ᵥ w' τ))) +
              γ ^ (N + 1) * (w (Fin.last N) ⬝ᵥ (P *ᵥ (A_K *ᵥ trajState A B K w' N))) := by
        rw [Fin.sum_univ_castSucc]
        refine congrArg₂ (· + ·) heq_off ?_
        simp only [Fin.val_last]
        rw [hlast_off]
      rw [hdiag_split, hoff_split]
      ring
    have hx_next :
        trajState A B K w (N + 1) =
          closedLoopMat A B K *ᵥ trajState A B K w' N + w (Fin.last N) := by
      rw [trajState]
      split_ifs with h
      · rw [htraj N le_rfl]; rfl
      · exact absurd (Nat.lt_succ_self N) h
    have hlyap_step :
        γ ^ N * (trajState A B K w' N ⬝ᵥ (P *ᵥ trajState A B K w' N)) +
          γ ^ (N + 1) * (w (Fin.last N) ⬝ᵥ (P *ᵥ w (Fin.last N))) +
          2 * γ ^ (N + 1) *
            (w (Fin.last N) ⬝ᵥ (P *ᵥ (closedLoopMat A B K *ᵥ trajState A B K w' N))) =
          γ ^ N * (trajState A B K w' N ⬝ᵥ (closedLoopCost Q R K *ᵥ trajState A B K w' N)) +
          γ ^ (N + 1) * (trajState A B K w (N + 1) ⬝ᵥ (P *ᵥ trajState A B K w (N + 1))) := by
      let xN := trajState A B K w' N
      let u := w (Fin.last N)
      let A_K := closedLoopMat A B K
      have hquad_AK :
          xN ⬝ᵥ ((A_Kᵀ * P * A_K) *ᵥ xN) = (A_K *ᵥ xN) ⬝ᵥ (P *ᵥ (A_K *ᵥ xN)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      have hP_x : xN ⬝ᵥ (P *ᵥ xN) =
          xN ⬝ᵥ (closedLoopCost Q R K *ᵥ xN) +
            γ * ((A_K *ᵥ xN) ⬝ᵥ (P *ᵥ (A_K *ᵥ xN))) := by
        have hsol' := isLyapunovSol_iff.mp hsol
        nth_rewrite 1 [hsol']
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        exact congrArg (xN ⬝ᵥ (closedLoopCost Q R K *ᵥ xN) + γ * ·) hquad_AK
      have hsym_cross :
          (A_K *ᵥ xN) ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (P *ᵥ (A_K *ᵥ xN)) := by
        rw [dotProduct_comm]
        nth_rewrite 1 [← hP.eq]
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      rw [hx_next, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hsym_cross,
        hP_x, pow_succ]
      ring
    rw [hquad_succ, ih]
    simp only [N, Nat.succ_ne_zero, ↓reduceIte]
    have hIco : Finset.Ico 1 (N + 1) = insert N (Finset.Ico 1 N) := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hN_not : N ∉ Finset.Ico 1 N := by simp
    have hsum_ico :
        (∑ t ∈ Finset.Ico 1 (N + 1),
            γ ^ t * (trajState A B K w t ⬝ᵥ (closedLoopCost Q R K *ᵥ trajState A B K w t))) =
          (∑ t ∈ Finset.Ico 1 N,
            γ ^ t * (trajState A B K w' t ⬝ᵥ (closedLoopCost Q R K *ᵥ trajState A B K w' t))) +
            γ ^ N * (trajState A B K w' N ⬝ᵥ (closedLoopCost Q R K *ᵥ trajState A B K w' N)) := by
      rw [hIco, Finset.sum_insert hN_not, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htl := (Finset.mem_Ico.mp ht).2.le
        rw [htraj t htl]
      · rw [htraj N le_rfl]
    rw [hsum_ico]
    linarith [hlyap_step]

/-- **Unconditional positive definiteness of $H_N$**: without `AssumptionPhi` or scalar
dimension $n = 1$, if $Q \succ 0$, $R \succeq 0$, $\gamma > 0$, and $P \succ 0$ solves the
discounted Lyapunov equation `\eqref{Eq:Lyapunov}`, then $H_N \succ 0$ for all `N : ℕ`. -/
theorem blockH_posDef_of_isLyapunovSol (A : Matrix n n ℝ) (B : Matrix n p ℝ)
    (K : Matrix p n ℝ) (Q : Matrix n n ℝ) (R : Matrix p p ℝ) {γ : ℝ} {P : Matrix n n ℝ}
    (N : ℕ) (hQ : Q.PosDef) (hR : R.PosSemidef) (hP : P.PosDef)
    (hsol : IsLyapunovSol A B K Q R γ P) (hγ : 0 < γ) :
    (blockH A B K P γ N).PosDef := by
  have hQK : (closedLoopCost Q R K).PosDef := posDef_closedLoopCost K hQ hR
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_blockH A B K hP.isHermitian.isSymm γ N, fun z hz ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact False.elim (hz (by ext ⟨i, _⟩; exact i.elim0))
  · let w : Fin N → n → ℝ := fun i u ↦ z ⟨i, u⟩
    have hz_eq : z = stackVec w := by ext ⟨i, u⟩; rw [stackVec_apply]
    rw [hz_eq, star_trivial,
      blockH_dotProduct_eq_trajectory_sum A B K Q R hP.isHermitian.isSymm hsol N w]
    simp only [hN.ne', ↓reduceIte]
    have hterms_nonneg : ∀ t ∈ Finset.Ico 1 N,
        0 ≤ γ ^ t * (trajState A B K w t ⬝ᵥ (closedLoopCost Q R K *ᵥ trajState A B K w t)) :=
      fun t _ ↦ mul_nonneg (pow_nonneg hγ.le t)
        (by simpa only [star_trivial] using hQK.posSemidef.dotProduct_mulVec_nonneg _)
    have hlast_nonneg :
        0 ≤ γ ^ N * (trajState A B K w N ⬝ᵥ (P *ᵥ trajState A B K w N)) :=
      mul_nonneg (pow_nonneg hγ.le N)
        (by simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg _)
    by_contra hle
    push Not at hle
    have hsum_zero :
        (∑ t ∈ Finset.Ico 1 N,
          γ ^ t * (trajState A B K w t ⬝ᵥ (closedLoopCost Q R K *ᵥ trajState A B K w t))) +
        γ ^ N * (trajState A B K w N ⬝ᵥ (P *ᵥ trajState A B K w N)) = 0 :=
      le_antisymm hle (add_nonneg (Finset.sum_nonneg hterms_nonneg) hlast_nonneg)
    have hfirst_zero :
        (∑ t ∈ Finset.Ico 1 N,
          γ ^ t * (trajState A B K w t ⬝ᵥ (closedLoopCost Q R K *ᵥ trajState A B K w t))) = 0 :=
      (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg hterms_nonneg) hlast_nonneg).mp hsum_zero |>.1
    have hlast_zero : γ ^ N * (trajState A B K w N ⬝ᵥ (P *ᵥ trajState A B K w N)) = 0 :=
      (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg hterms_nonneg) hlast_nonneg).mp hsum_zero |>.2
    have hx_zero : ∀ t ≤ N, trajState A B K w t = 0 := by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · rfl
      · rcases eq_or_lt_of_le ht with hteq | ht_lt
        · subst hteq
          have hquad : trajState A B K w t ⬝ᵥ (P *ᵥ trajState A B K w t) = 0 :=
            (mul_eq_zero.mp hlast_zero).resolve_left (pow_pos hγ t).ne'
          by_contra hxne
          have hpos : 0 < trajState A B K w t ⬝ᵥ (P *ᵥ trajState A B K w t) := by
            simpa only [star_trivial] using hP.dotProduct_mulVec_pos hxne
          exact hpos.ne' hquad
        · have hterm := Finset.sum_eq_zero_iff_of_nonneg hterms_nonneg |>.mp hfirst_zero t
            (Finset.mem_Ico.mpr ⟨ht_pos, ht_lt⟩)
          have hquad : trajState A B K w t ⬝ᵥ (closedLoopCost Q R K *ᵥ trajState A B K w t) = 0 :=
            (mul_eq_zero.mp hterm).resolve_left (pow_pos hγ t).ne'
          by_contra hxne
          have hpos :
              0 < trajState A B K w t ⬝ᵥ (closedLoopCost Q R K *ᵥ trajState A B K w t) := by
            simpa only [star_trivial] using hQK.dotProduct_mulVec_pos hxne
          exact hpos.ne' hquad
    apply hz
    rw [hz_eq]
    ext ⟨i, u⟩
    have hi_next : trajState A B K w (i.1 + 1) = 0 := hx_zero (i.1 + 1) i.2
    have hi_cur : trajState A B K w i.1 = 0 := hx_zero i.1 i.2.le
    rw [trajState] at hi_next
    split_ifs at hi_next with h
    · rw [hi_cur, Matrix.mulVec_zero, zero_add] at hi_next
      have hi_eq : w i u = 0 := congrFun hi_next u
      rw [stackVec_apply, Pi.zero_apply]
      exact hi_eq
    · exact absurd i.2 h

/-- Scalar ($n = 1$) reindexing equivalence `(Σ _ : Fin N, Fin 1) ≃ Fin N`. -/
def sigmaFinOneEquiv (N : ℕ) : (Σ _ : Fin N, Fin 1) ≃ Fin N where
  toFun p := p.1
  invFun i := ⟨i, 0⟩
  left_inv p := by rcases p with ⟨i, j⟩; fin_cases j; rfl
  right_inv _ := rfl

/-- Explicit $N \times N$ scalar block matrix $H_N$ for $n = 1$. -/
def scalarBlockH (a_K P γ : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then γ ^ (i.1 + 1) * P
    else if i < j then γ ^ (j.1 + 1) * a_K ^ (j.1 - i.1) * P
    else γ ^ (i.1 + 1) * P * a_K ^ (i.1 - j.1)

lemma blockH_finOne_submatrix_eq_scalarBlockH (A : Matrix (Fin 1) (Fin 1) ℝ)
    (B : Matrix (Fin 1) p ℝ) (K : Matrix p (Fin 1) ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ)
    (γ : ℝ) (N : ℕ) :
    (blockH A B K P γ N).submatrix (sigmaFinOneEquiv N).symm (sigmaFinOneEquiv N).symm =
      scalarBlockH (closedLoopMat A B K 0 0) (P 0 0) γ N := by
  ext i j
  simp only [Matrix.submatrix_apply, sigmaFinOneEquiv, Equiv.coe_fn_symm_mk, blockH_apply,
    scalarBlockH, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [blockHBlock_of_lt A B K P γ hij]
    simp only [hij.ne, ↓reduceIte, hij, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.transpose_apply,
      show ∀ m : ℕ, (closedLoopMat A B K ^ m) 0 0 = closedLoopMat A B K 0 0 ^ m by
        intro m; induction m with
        | zero => simp
        | succ m ih => simp [pow_succ, Matrix.mul_apply, ih]]
    ring
  · simp [blockHBlock_diag]
  · rw [blockHBlock_of_gt A B K P γ hij]
    simp only [hij.ne', ↓reduceIte, hij.not_gt, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_one,
      show ∀ m : ℕ, (closedLoopMat A B K ^ m) 0 0 = closedLoopMat A B K 0 0 ^ m by
        intro m; induction m with
        | zero => simp
        | succ m ih => simp [pow_succ, Matrix.mul_apply, ih]]
    ring

lemma scalarBlockH_leadingPrincipalSubmatrix {a_K P γ : ℝ} {m N : ℕ} (hm : m ≤ N) :
    (scalarBlockH a_K P γ N).leadingPrincipalSubmatrix hm = scalarBlockH a_K P γ m := by
  ext i j
  simp only [Matrix.leadingPrincipalSubmatrix_apply, scalarBlockH, Matrix.of_apply,
    Fin.val_castLE, Fin.ext_iff, Fin.lt_def]

/-- **Proposition 3.2 (determinant formula)**: for any $N \ge 1$,
$\det H_N^{(n=1)} = P^N \gamma^{N(N+1)/2} (1 - \gamma A_K^2)^{N-1}$. -/
theorem scalarBlockH_det (a_K P γ : ℝ) :
    ∀ N : ℕ, 1 ≤ N →
      (scalarBlockH a_K P γ N).det =
        P ^ N * γ ^ (N * (N + 1) / 2) * (1 - γ * a_K ^ 2) ^ (N - 1)
  | 0, h => by omega
  | 1, _ => by
    rw [Matrix.det_fin_one]
    simp [scalarBlockH]
    ring
  | k + 2, _ => by
    have ih := scalarBlockH_det a_K P γ (k + 1) (by omega)
    let H := scalarBlockH a_K P γ (k + 2)
    let rLast : Fin (k + 2) := Fin.last (k + 1)
    let rPrev : Fin (k + 2) := (Fin.last k).castSucc
    have hne : rLast ≠ rPrev := by
      simp [rLast, rPrev, Fin.ext_iff]
    let H' := H.updateRow rLast (H rLast + (-(γ * a_K)) • H rPrev)
    have hdet_eq : H'.det = H.det := Matrix.det_updateRow_add_smul_self H hne (-(γ * a_K))
    have hrow_zero : ∀ j : Fin (k + 2), j ≠ rLast → H' rLast j = 0 := by
      intro j hj
      have hj_lt : j.1 < k + 1 := by
        have := j.2
        have hne_val : j.1 ≠ k + 1 := fun h ↦ hj (Fin.ext h)
        omega
      have h1 : rLast ≠ j := hj.symm
      have h2 : ¬ (rLast < j) := not_lt.mpr (Fin.le_last j)
      simp only [H', Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        H, scalarBlockH, Matrix.of_apply, h1, ↓reduceIte, h2]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj_lt) with hj_lt_k | hj_eq_k
      · have h3 : rPrev ≠ j := fun h ↦ by
          have hv : rPrev.1 = j.1 := congrArg Fin.val h
          simp only [rPrev, Fin.val_castSucc, Fin.val_last] at hv
          omega
        have h4 : ¬ (rPrev < j) := fun hlt ↦ by
          have hv : rPrev.1 < j.1 := hlt
          simp only [rPrev, Fin.val_castSucc, Fin.val_last] at hv
          omega
        simp only [h3, ↓reduceIte, h4, rLast, rPrev, Fin.val_last, Fin.val_castSucc]
        have hexp : k + 1 - j.1 = (k - j.1) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      · have hjeq : j = rPrev := Fin.ext hj_eq_k
        subst hjeq
        simp only [↓reduceIte, rLast, rPrev, Fin.val_last, Fin.val_castSucc,
          Nat.add_sub_self_left, pow_one]
        ring
    have hdiag_val : H' rLast rLast = γ ^ (k + 2) * P * (1 - γ * a_K ^ 2) := by
      simp only [H', Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        H, scalarBlockH, Matrix.of_apply]
      have hne' : rPrev ≠ rLast := hne.symm
      have hlt : rPrev < rLast := by change k < k + 1; omega
      simp only [↓reduceIte, hne', hlt, rLast, rPrev, Fin.val_last, Fin.val_castSucc,
        Nat.add_sub_self_left, pow_one]
      ring
    have hsub_eq : H'.submatrix rLast.succAbove rLast.succAbove = scalarBlockH a_K P γ (k + 1) := by
      ext i j
      dsimp [H', H]
      simp only [rLast, Fin.succAbove_last, Matrix.updateRow_ne (Fin.castSucc_lt_last _).ne,
        scalarBlockH, Matrix.of_apply, Fin.ext_iff, Fin.lt_def, Fin.val_castSucc]
    rw [← hdet_eq, Matrix.det_succ_row H' rLast,
      Finset.sum_eq_single rLast (fun j _ hj ↦ by simp [hrow_zero j hj])
        (fun h ↦ absurd (Finset.mem_univ rLast) h),
      hdiag_val, hsub_eq, ih]
    have hpow_even : (-1 : ℝ) ^ (rLast + rLast : ℕ) = 1 := by
      have : rLast.1 + rLast.1 = 2 * rLast.1 := by ring
      rw [this, pow_mul, neg_one_sq, one_pow]
    have htri : (k + 2) * (k + 2 + 1) / 2 = (k + 1) * (k + 1 + 1) / 2 + (k + 2) := by
      have h2 : 2 * ((k + 1) * (k + 1 + 1) / 2) = (k + 1) * (k + 1 + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 1)).two_dvd
      have h3 : 2 * ((k + 2) * (k + 2 + 1) / 2) = (k + 2) * (k + 2 + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 2)).two_dvd
      have hlin : 2 * ((k + 2) * (k + 2 + 1) / 2) =
          2 * ((k + 1) * (k + 1 + 1) / 2) + 2 * (k + 2) := by
        rw [h3, h2]; ring
      omega
    have hexp : k + 2 - 1 = k + 1 := by omega
    rw [hpow_even, one_mul, hexp]
    simp only [Nat.add_sub_cancel]
    rw [htri, pow_add, pow_succ _ (k + 1), pow_succ _ k]
    ring

/-- **Proposition 3.2 (scalar systems)**: for $n = 1$ with $Q \succ 0, R \succeq 0$,
$\gamma \in (0, 1)$, $|A_K| < 1$, and $P \succ 0$ solving Lyapunov, every leading principal minor
of order $m \in \{1, \dots, N\}$ is $\Delta_m = P^m \gamma^{m(m+1)/2} (1 - \gamma A_K^2)^{m-1} > 0$,
and hence $H_N \succ 0$ without requiring Assumption `\ref{Ass:phi}`. -/
theorem scalarBlockH_leadingPrincipalMinor_pos (a_K P γ : ℝ) {N : ℕ}
    (ha : |a_K| < 1) (hP : 0 < P) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ (m : ℕ) (hm : m ≤ N),
      0 < (scalarBlockH a_K P γ N).leadingPrincipalMinor hm ∧
        (1 ≤ m →
          (scalarBlockH a_K P γ N).leadingPrincipalMinor hm =
            P ^ m * γ ^ (m * (m + 1) / 2) * (1 - γ * a_K ^ 2) ^ (m - 1)) := by
  intro m hm
  have h1ga : 0 < 1 - γ * a_K ^ 2 := by
    have ha2 : a_K ^ 2 < 1 := by nlinarith [abs_lt.mp ha]
    nlinarith [sq_nonneg a_K]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨by simp, fun h ↦ by omega⟩
  · have hdet : (scalarBlockH a_K P γ N).leadingPrincipalMinor hm =
        P ^ m * γ ^ (m * (m + 1) / 2) * (1 - γ * a_K ^ 2) ^ (m - 1) := by
      rw [Matrix.leadingPrincipalMinor_def, scalarBlockH_leadingPrincipalSubmatrix hm]
      exact scalarBlockH_det a_K P γ m hm_pos
    exact ⟨hdet ▸ by positivity, fun _ ↦ hdet⟩

/-- **Proposition 3.2 (positive definiteness for $n = 1$)**: for any scalar system ($n = 1$)
with $|A_K| < 1$, $P \succ 0$, and $\gamma \in (0, 1)$, $H_N \succ 0$ for every $N : \mathbb{N}$,
proved via Sylvester's leading principal minor criterion
(`Matrix.IsHermitian.posDef_iff_leadingPrincipalMinor_pos`). -/
theorem blockH_posDef_fin_one (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) p ℝ)
    (K : Matrix p (Fin 1) ℝ) {P : Matrix (Fin 1) (Fin 1) ℝ} {γ : ℝ} (N : ℕ)
    (hP : P.PosDef) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hAK : ‖closedLoopMat A B K‖ < 1) :
    (blockH A B K P γ N).PosDef := by
  have ha_abs : |closedLoopMat A B K 0 0| < 1 := by
    have hle := Matrix.norm_apply_le_l2_opNorm (closedLoopMat A B K) 0 0
    simpa [Real.norm_eq_abs] using hle.trans_lt hAK
  have hP00 : 0 < P 0 0 := by
    simpa [dotProduct, mulVec] using hP.dotProduct_mulVec_pos (x := ![1]) (by simp)
  have hS_herm : (scalarBlockH (closedLoopMat A B K 0 0) (P 0 0) γ N).IsHermitian := by
    rw [← blockH_finOne_submatrix_eq_scalarBlockH]
    exact (isHermitian_blockH A B K hP.isHermitian.isSymm γ N).submatrix _
  have hS_pd : (scalarBlockH (closedLoopMat A B K 0 0) (P 0 0) γ N).PosDef :=
    hS_herm.posDef_iff_leadingPrincipalMinor_pos.mpr fun m hm ↦
      (scalarBlockH_leadingPrincipalMinor_pos (closedLoopMat A B K 0 0) (P 0 0) γ
        ha_abs hP00 hγ0 hγ1 m hm).1
  rw [← blockH_finOne_submatrix_eq_scalarBlockH] at hS_pd
  have heq : blockH A B K P γ N =
      ((blockH A B K P γ N).submatrix (sigmaFinOneEquiv N).symm
        (sigmaFinOneEquiv N).symm).submatrix (sigmaFinOneEquiv N) (sigmaFinOneEquiv N) := by
    ext ⟨i, u⟩ ⟨j, v⟩
    fin_cases u; fin_cases v
    simp [sigmaFinOneEquiv]
  rw [heq]
  exact hS_pd.submatrix (sigmaFinOneEquiv N).injective

end UnconditionalAndScalar

section Example1

/-- State matrix $A$ of the 3-state data-center cooling example (`Exam:exam1`). -/
def exam1A : Matrix (Fin 3) (Fin 3) ℝ :=
  !![101 / 100, 1 / 100, 0;
     1 / 100, 101 / 100, 1 / 100;
     0, 1 / 100, 101 / 100]

/-- Input matrix $B = I_3$ of `Exam:exam1`. -/
def exam1B : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- State cost matrix $Q = I_3$ of `Exam:exam1`. -/
def exam1Q : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Control cost matrix $R = I_3$ of `Exam:exam1`. -/
def exam1R : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Feedback gain matrix $K$ of `Exam:exam1`. -/
def exam1K : Matrix (Fin 3) (Fin 3) ℝ :=
  (-3 / 200 : ℝ) •
    !![5619 / 100, 7692 / 10000, 27 / 10000;
       7692 / 10000, 5620 / 100, 7692 / 10000;
       27 / 10000, 7692 / 10000, 5619 / 100]

/-- Discount factor $\gamma = 0.6$ of `Exam:exam1`. -/
def exam1Gamma : ℝ := 3 / 5

private lemma symm_fin3_bound_of_gershgorin {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    {lo hi : ℝ}
    (hlo : ∀ i : Fin 3, lo + ∑ j ∈ Finset.univ.erase i, |M i j| ≤ M i i)
    (hhi : ∀ i : Fin 3, M i i + ∑ j ∈ Finset.univ.erase i, |M i j| ≤ hi) :
    (∀ v : Fin 3 → ℝ, lo * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)) ∧
      (∀ v : Fin 3 → ℝ, v ⬝ᵥ (M *ᵥ v) ≤ hi * (v ⬝ᵥ v)) := by
  have hM01 : M 1 0 = M 0 1 := (congrFun (congrFun hM.eq 1) 0).symm
  have hM02 : M 2 0 = M 0 2 := (congrFun (congrFun hM.eq 2) 0).symm
  have hM12 : M 2 1 = M 1 2 := (congrFun (congrFun hM.eq 2) 1).symm
  have hl0 := hlo 0; have hl1 := hlo 1; have hl2 := hlo 2
  have hh0 := hhi 0; have hh1 := hhi 1; have hh2 := hhi 2
  have hE0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have hE1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have hE2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  rw [hE0, Finset.sum_pair (by decide)] at hl0 hh0
  rw [hE1, Finset.sum_pair (by decide)] at hl1 hh1
  rw [hE2, Finset.sum_pair (by decide)] at hl2 hh2
  rw [hM01] at hl1 hh1
  rw [hM02, hM12] at hl2 hh2
  have hq : ∀ v : Fin 3 → ℝ,
      v ⬝ᵥ (M *ᵥ v) = M 0 0 * v 0 ^ 2 + M 1 1 * v 1 ^ 2 + M 2 2 * v 2 ^ 2 +
        2 * M 0 1 * (v 0 * v 1) + 2 * M 0 2 * (v 0 * v 2) + 2 * M 1 2 * (v 1 * v 2) := by
    intro v
    simp only [dotProduct, mulVec, Fin.sum_univ_three, hM01, hM02, hM12]
    ring
  have hdot : ∀ v : Fin 3 → ℝ, v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    intro v; simp [dotProduct, Fin.sum_univ_three, sq]
  have hpairs (x y m : ℝ) : -(|m| * (x ^ 2 + y ^ 2)) ≤ 2 * m * (x * y) ∧
      2 * m * (x * y) ≤ |m| * (x ^ 2 + y ^ 2) := by
    have hxy : 2 * |x * y| ≤ x ^ 2 + y ^ 2 := by
      have := sq_nonneg (|x| - |y|)
      rw [abs_mul]
      nlinarith [sq_abs x, sq_abs y]
    have h1 : |2 * m * (x * y)| = |m| * (2 * |x * y|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have h2 : |2 * m * (x * y)| ≤ |m| * (x ^ 2 + y ^ 2) :=
      h1.le.trans (mul_le_mul_of_nonneg_left hxy (abs_nonneg m))
    exact abs_le.mp h2
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [hq, hdot]
    have p01 := (hpairs (v 0) (v 1) (M 0 1)).1
    have p02 := (hpairs (v 0) (v 2) (M 0 2)).1
    have p12 := (hpairs (v 1) (v 2) (M 1 2)).1
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  · rw [hq, hdot]
    have p01 := (hpairs (v 0) (v 1) (M 0 1)).2
    have p02 := (hpairs (v 0) (v 2) (M 0 2)).2
    have p12 := (hpairs (v 1) (v 2) (M 1 2)).2
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- `‖closedLoopMat exam1A exam1B exam1K‖ ≤ 170076 / 1000000 < 1` (`Exam:exam1`). -/
theorem exam1_closedLoopMat_l2_opNorm_le :
    ‖closedLoopMat exam1A exam1B exam1K‖ ≤ 170076 / 1000000 := by
  let AK := closedLoopMat exam1A exam1B exam1K
  have hsymm : AK.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [AK, closedLoopMat_def, exam1A, exam1B, exam1K]
  have hAK_herm := Matrix.isHermitian_iff_isSymm.mpr hsymm
  have hb := symm_fin3_bound_of_gershgorin hsymm (lo := -170076 / 1000000) (hi := 170076 / 1000000)
    (fun i ↦ by fin_cases i <;>
      simp [AK, closedLoopMat_def, exam1A, exam1B, exam1K, Fin.sum_univ_three] <;> norm_num)
    (fun i ↦ by fin_cases i <;>
      simp [AK, closedLoopMat_def, exam1A, exam1B, exam1K, Fin.sum_univ_three] <;> norm_num)
  rw [hAK_herm.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
  obtain ⟨kmin, hkmin⟩ := hAK_herm.isLeast_range_eigenvalues_minEigenvalue.1
  obtain ⟨kmax, hkmax⟩ := hAK_herm.isGreatest_range_eigenvalues_maxEigenvalue.1
  have heig_le : ∀ k : Fin 3, |hAK_herm.eigenvalues k| ≤ 170076 / 1000000 := by
    intro k
    let x : Fin 3 → ℝ := (hAK_herm.eigenvectorBasis k).ofLp
    have hx_dot : x ⬝ᵥ x = 1 := by
      have hn := hAK_herm.eigenvectorBasis.norm_eq_one k
      rw [EuclideanSpace.norm_eq] at hn
      have hsq : ∑ i : Fin 3, ‖x i‖ ^ 2 = 1 := by
        have := congrArg (· ^ 2) hn
        rwa [one_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at this
      simpa [dotProduct, x, Real.norm_eq_abs, sq] using hsq
    have hval : x ⬝ᵥ (AK *ᵥ x) = hAK_herm.eigenvalues k := by
      rw [hAK_herm.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, hx_dot, mul_one]
    have h1 := hb.1 x
    have h2 := hb.2 x
    rw [hx_dot, hval] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact max_le (hkmin ▸ heig_le kmin) (hkmax ▸ heig_le kmax)

/-- Unique Lyapunov solution `exam1P` for `Exam:exam1`, constructed as the convergent Stein series
$P = \sum_{k=0}^\infty \gamma^k (A_K^\top)^k Q_K A_K^k$. -/
def exam1P : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.steinSeries (Real.sqrt exam1Gamma • closedLoopMat exam1A exam1B exam1K)
    (closedLoopCost exam1Q exam1R exam1K)

private lemma exam1_stab :
    (Real.sqrt exam1Gamma • closedLoopMat exam1A exam1B exam1K).IsSchurStable :=
  isSchurStable_sqrt_smul_of_isSchurStable
    (isSchurStable_of_l2_opNorm_lt_one (exam1_closedLoopMat_l2_opNorm_le.trans_lt (by norm_num)))
    (by rw [exam1Gamma]; norm_num)

theorem exam1_isLyapunovSol :
    IsLyapunovSol exam1A exam1B exam1K exam1Q exam1R exam1Gamma exam1P := by
  rw [isLyapunovSol_iff]
  have hst := exam1_stab.steinLinearMap_steinSeries (closedLoopCost exam1Q exam1R exam1K)
  change Matrix.steinLinearMap (Real.sqrt exam1Gamma • closedLoopMat exam1A exam1B exam1K) exam1P =
    closedLoopCost exam1Q exam1R exam1K at hst
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, smul_smul, Real.mul_self_sqrt (by rw [exam1Gamma]; norm_num)] at hst
  exact eq_add_of_sub_eq hst

theorem exam1P_posDef : exam1P.PosDef :=
  exam1_isLyapunovSol.posDef Matrix.PosDef.one Matrix.PosDef.one.posSemidef
    (by rw [exam1Gamma]; norm_num) exam1_stab

/-- In `Exam:exam1`, `spectralBoundBar < 1 / 4` and hence `AssumptionPhi` holds for every horizon
`N : ℕ` (with `phiTerm < 2 / 3 < 1`), guaranteeing `blockH ≻ 0` by Theorem `\ref{The:posdef}`. -/
theorem exam1_spectralBoundBar_lt_and_assumptionPhi (N : ℕ) :
    spectralBoundBar exam1Q exam1R exam1K exam1P exam1Gamma < 1 / 4 ∧
      AssumptionPhi (spectralBoundBar exam1Q exam1R exam1K exam1P exam1Gamma) exam1Gamma N ∧
      (blockH exam1A exam1B exam1K exam1P exam1Gamma N).PosDef := by
  let QK := closedLoopCost exam1Q exam1R exam1K
  have hQK_symm : QK.IsSymm := isSymm_closedLoopCost exam1K Matrix.isSymm_one Matrix.isSymm_one
  have hQK_pd : QK.PosDef :=
    posDef_closedLoopCost exam1K Matrix.PosDef.one Matrix.PosDef.one.posSemidef
  have hQK_bounds := symm_fin3_bound_of_gershgorin hQK_symm (lo := 167 / 100) (hi := 175 / 100)
    (fun i ↦ by fin_cases i <;> simp [QK, closedLoopCost_def, exam1Q, exam1R, exam1K,
      Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)
    (fun i ↦ by fin_cases i <;> simp [QK, closedLoopCost_def, exam1Q, exam1R, exam1K,
      Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)
  have hQK_norm : ‖QK‖ ≤ 175 / 100 := by
    have hQK_herm := hQK_pd.isHermitian
    rw [hQK_pd.posSemidef.l2_opNorm_eq_maxEigenvalue]
    obtain ⟨kmax, hkmax⟩ := hQK_herm.isGreatest_range_eigenvalues_maxEigenvalue.1
    let x : Fin 3 → ℝ := (hQK_herm.eigenvectorBasis kmax).ofLp
    have hx_dot : x ⬝ᵥ x = 1 := by
      have hn := hQK_herm.eigenvectorBasis.norm_eq_one kmax
      rw [EuclideanSpace.norm_eq] at hn
      have hsq : ∑ i : Fin 3, ‖x i‖ ^ 2 = 1 := by
        have := congrArg (· ^ 2) hn
        rwa [one_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at this
      simpa [dotProduct, x, Real.norm_eq_abs, sq] using hsq
    have hval : x ⬝ᵥ (QK *ᵥ x) = hQK_herm.maxEigenvalue := by
      rw [hQK_herm.mulVec_eigenvectorBasis kmax, hkmax, dotProduct_smul, smul_eq_mul, hx_dot,
        mul_one]
    have hle := hQK_bounds.2 x
    rw [hx_dot, hval] at hle
    linarith
  have hP_min : 167 / 100 ≤ exam1P_posDef.isHermitian.minEigenvalue := by
    have hsub := exam1_stab.posSemidef_steinSeries_sub_self hQK_pd.posSemidef
    change (exam1P - QK).PosSemidef at hsub
    obtain ⟨kmin, hkmin⟩ := exam1P_posDef.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1
    let x : Fin 3 → ℝ := (exam1P_posDef.isHermitian.eigenvectorBasis kmin).ofLp
    have hx_dot : x ⬝ᵥ x = 1 := by
      have hn := exam1P_posDef.isHermitian.eigenvectorBasis.norm_eq_one kmin
      rw [EuclideanSpace.norm_eq] at hn
      have hsq : ∑ i : Fin 3, ‖x i‖ ^ 2 = 1 := by
        have := congrArg (· ^ 2) hn
        rwa [one_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at this
      simpa [dotProduct, x, Real.norm_eq_abs, sq] using hsq
    have hx_sub := hsub.dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hx_sub
    have hPx : x ⬝ᵥ (exam1P *ᵥ x) = exam1P_posDef.isHermitian.minEigenvalue := by
      rw [exam1P_posDef.isHermitian.mulVec_eigenvectorBasis kmin, hkmin, dotProduct_smul,
        smul_eq_mul, hx_dot, mul_one]
    have hQKx := hQK_bounds.1 x
    rw [hx_dot] at hQKx
    linarith
  have hAK_le := exam1_closedLoopMat_l2_opNorm_le
  have hγ_pos : (0 : ℝ) < exam1Gamma := by rw [exam1Gamma]; norm_num
  have hP_norm : ‖exam1P‖ ≤ 179 / 100 := by
    have hP_eq : exam1P = QK + exam1Gamma •
        ((closedLoopMat exam1A exam1B exam1K)ᵀ * exam1P * closedLoopMat exam1A exam1B exam1K) :=
      isLyapunovSol_iff.mp exam1_isLyapunovSol
    have htri :
        ‖exam1P‖ ≤ ‖QK‖ + exam1Gamma * (‖closedLoopMat exam1A exam1B exam1K‖ ^ 2 * ‖exam1P‖) := by
      calc ‖exam1P‖
          = ‖QK + exam1Gamma •
              ((closedLoopMat exam1A exam1B exam1K)ᵀ * exam1P *
                closedLoopMat exam1A exam1B exam1K)‖ := by rw [← hP_eq]
        _ ≤ ‖QK‖ + ‖exam1Gamma •
              ((closedLoopMat exam1A exam1B exam1K)ᵀ * exam1P *
                closedLoopMat exam1A exam1B exam1K)‖ := norm_add_le _ _
        _ = ‖QK‖ + exam1Gamma *
              ‖(closedLoopMat exam1A exam1B exam1K)ᵀ * exam1P *
                closedLoopMat exam1A exam1B exam1K‖ := by
            rw [norm_smul, Real.norm_of_nonneg hγ_pos.le]
        _ ≤ ‖QK‖ + exam1Gamma * (‖closedLoopMat exam1A exam1B exam1K‖ ^ 2 * ‖exam1P‖) := by
            gcongr
            calc ‖(closedLoopMat exam1A exam1B exam1K)ᵀ * exam1P *
                    closedLoopMat exam1A exam1B exam1K‖
                ≤ ‖(closedLoopMat exam1A exam1B exam1K)ᵀ * exam1P‖ *
                    ‖closedLoopMat exam1A exam1B exam1K‖ := Matrix.l2_opNorm_mul _ _
              _ ≤ (‖(closedLoopMat exam1A exam1B exam1K)ᵀ‖ * ‖exam1P‖) *
                    ‖closedLoopMat exam1A exam1B exam1K‖ :=
                  mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
              _ = ‖closedLoopMat exam1A exam1B exam1K‖ ^ 2 * ‖exam1P‖ := by
                  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
                    Matrix.l2_opNorm_conjTranspose]; ring
    have hsq_le : ‖closedLoopMat exam1A exam1B exam1K‖ ^ 2 ≤ (170076 / 1000000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hAK_le 2
    have hmul_le : exam1Gamma * (‖closedLoopMat exam1A exam1B exam1K‖ ^ 2 * ‖exam1P‖) ≤
        (3 / 5) * ((170076 / 1000000 : ℝ) ^ 2 * ‖exam1P‖) := by
      rw [show exam1Gamma = 3 / 5 by rfl]
      gcongr
    linarith
  have hbar_lt : spectralBoundBar exam1Q exam1R exam1K exam1P exam1Gamma < 1 / 4 := by
    rw [← l2_opNorm_scaledClosedLoopMat_eq_spectralBoundBar exam1A exam1B exam1K exam1Q exam1R
      Matrix.isSymm_one Matrix.isSymm_one exam1P_posDef exam1_isLyapunovSol hγ_pos]
    rw [scaledClosedLoopMat_def]
    have hsq_sqrt : ‖CFC.sqrt exam1P‖ ^ 2 = ‖exam1P‖ := l2_opNorm_cfcSqrt_sq exam1P_posDef
    have hsq_inv : ‖(CFC.sqrt exam1P)⁻¹‖ ^ 2 = exam1P_posDef.isHermitian.minEigenvalue⁻¹ := by
      have h1 : ((CFC.sqrt exam1P)⁻¹)ᴴ * (CFC.sqrt exam1P)⁻¹ = exam1P⁻¹ := by
        have hs : (CFC.sqrt exam1P).IsSymm :=
          (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg exam1P)).isHermitian.isSymm
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv, hs.eq,
          ← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self exam1P exam1P_posDef.posSemidef.nonneg]
      have h2 := CStarRing.norm_star_mul_self (x := (CFC.sqrt exam1P)⁻¹)
      rw [Matrix.star_eq_conjTranspose, h1, ← sq,
        exam1P_posDef.l2_opNorm_inv_eq_inv_minEigenvalue] at h2
      exact h2.symm
    have hsubm : ‖CFC.sqrt exam1P * closedLoopMat exam1A exam1B exam1K * (CFC.sqrt exam1P)⁻¹‖ ≤
        ‖CFC.sqrt exam1P‖ * ‖closedLoopMat exam1A exam1B exam1K‖ * ‖(CFC.sqrt exam1P)⁻¹‖ :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    have hinv_le : exam1P_posDef.isHermitian.minEigenvalue⁻¹ ≤ (167 / 100 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hP_min
    have hsq_bound :
        ‖CFC.sqrt exam1P * closedLoopMat exam1A exam1B exam1K * (CFC.sqrt exam1P)⁻¹‖ ^ 2 <
          (1 / 4 : ℝ) ^ 2 := by
      calc ‖CFC.sqrt exam1P * closedLoopMat exam1A exam1B exam1K * (CFC.sqrt exam1P)⁻¹‖ ^ 2
          ≤ (‖CFC.sqrt exam1P‖ * ‖closedLoopMat exam1A exam1B exam1K‖ *
              ‖(CFC.sqrt exam1P)⁻¹‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hsubm 2
        _ = ‖exam1P‖ * ‖closedLoopMat exam1A exam1B exam1K‖ ^ 2 *
              exam1P_posDef.isHermitian.minEigenvalue⁻¹ := by
            rw [mul_pow, mul_pow, hsq_sqrt, hsq_inv]
        _ ≤ (179 / 100) * (170076 / 1000000) ^ 2 * (167 / 100 : ℝ)⁻¹ := by
            gcongr
        _ < (1 / 4 : ℝ) ^ 2 := by norm_num
    nlinarith [norm_nonneg (CFC.sqrt exam1P * closedLoopMat exam1A exam1B exam1K *
      (CFC.sqrt exam1P)⁻¹)]
  have hphi :
      AssumptionPhi (spectralBoundBar exam1Q exam1R exam1K exam1P exam1Gamma) exam1Gamma N := by
    rw [assumptionPhi_iff]
    intro i
    let r : ℝ := spectralBoundBar exam1Q exam1R exam1K exam1P exam1Gamma
    have hr0 : 0 ≤ r := spectralBoundBar_nonneg _ _ _ _ _
    have hgr0 : 0 ≤ exam1Gamma * r := mul_nonneg (by rw [exam1Gamma]; norm_num) hr0
    have hr_lt : r < 1 / 4 := hbar_lt
    have hgr_lt : exam1Gamma * r < 1 / 4 := by rw [exam1Gamma]; linarith
    have hsum_geom : ∀ (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1 / 4) (m : ℕ),
        ∑ j ∈ Finset.Icc 1 m, q ^ j < 1 / 3 := by
      intro q hq0 hq1 m
      have hle_sum : ∑ j ∈ Finset.Icc 1 m, q ^ j ≤ ∑ j ∈ Finset.Icc 1 m, (1 / 4 : ℝ) ^ j :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hq0 hq1.le j
      have hgeom_eq : ∀ k : ℕ,
          ∑ j ∈ Finset.Icc 1 k, (1 / 4 : ℝ) ^ j = (1 - (1 / 4 : ℝ) ^ k) / 3 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
          rw [hsplit, Finset.sum_insert hnotmem, ih, pow_succ]
          ring
      have hgeom : ∑ j ∈ Finset.Icc 1 m, (1 / 4 : ℝ) ^ j < 1 / 3 := by
        rw [hgeom_eq]
        have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ m := by positivity
        linarith
      exact hle_sum.trans_lt hgeom
    rw [phiTerm_def]
    linarith [hsum_geom r hr0 hr_lt (i.1 + 1),
      hsum_geom (exam1Gamma * r) hgr0 hgr_lt (N - (i.1 + 1))]
  exact ⟨hbar_lt, hphi, blockH_posDef_of_assumptionPhi exam1A exam1B exam1K exam1Q exam1R N
    Matrix.isSymm_one Matrix.isSymm_one exam1P_posDef exam1_isLyapunovSol hγ_pos hphi⟩

end Example1

end Papers.arxiv_2510_23332
