module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Burer, Karthik Natarajan, Rick
   Willemsen, "On the Semidefinite Representability of Continuous Quadratic Submodular
   Minimization With Applications to Pricing and Moment Problems", arXiv:2504.03996v3,
   https://arxiv.org/abs/2504.03996. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03996.QSMBLowDim
public import Papers.arxiv_2504_03996.RankTwoFace
public import Papers.arxiv_2504_03996.BoundaryAndDiagonal
public import Papers.arxiv_2504_03996.Counterexample

import Mathlib.Analysis.Convex.KreinMilman

/-!
# Tightness of the RLT-Strengthened SDP Relaxation for QSMB (`n ≤ 3`) and Sharpness (`n ≥ 4`)

This module formalizes Section 2 of Burer, Natarajan, and Willemsen
(`arXiv:2504.03996v3`, `main1.tex`), proving Theorem 1 (`\label{the:n=3}`, unconditional SDP
tightness for all `n ≤ 3` and all symmetric submodular `(Q, c)`), exact SDP representability over
general boxes `[l, u]`, and the exact sharpness threshold `QSMBSDPTightAt n ↔ n ≤ 3` via the
`n ≥ 4` counterexamples.

## Main declarations

- `Papers.arxiv_2504_03996.qsmb_sdp_tight_succ`: Helper lemma for boundary-coordinate reduction
  from dimension `n` to `n + 1` at a boundary-coordinate SDP minimizer.
- `Papers.arxiv_2504_03996.QSMBSDPTightAt`: Tightness predicate for dimension `n`.
- `Papers.arxiv_2504_03996.qsmb_sdp_tight_of_le_two`,
  `Papers.arxiv_2504_03996.qsmb_sdp_tight_succ_of_le_one`: Unconditional low-dimensional
  tightness and boundary-coordinate reduction for `n ≤ 2`.
- `Papers.arxiv_2504_03996.qsmb_sdp_tight_three`,
  `Papers.arxiv_2504_03996.qsmb_sdp_tight_of_le_three`: Theorem 1,
  unconditional SDP tightness for `n = 3` and all `n ≤ 3`.
- `Papers.arxiv_2504_03996.box_qsmb_sdp_tight_of_tightAt`,
  `Papers.arxiv_2504_03996.box_qsmb_sdp_tight_of_le_three`,
  `Papers.arxiv_2504_03996.box_qsmb_sdp_tight_of_posSemidef`: Exact SDP representation over
  general boxes `[l, u]`.
- `Papers.arxiv_2504_03996.not_qsmbSDPTightAt_of_four_le`,
  `Papers.arxiv_2504_03996.qsmbSDPTightAt_iff_le_three`: Sharpness failure for all `n ≥ 4` and
  exact characterization `QSMBSDPTightAt n ↔ n ≤ 3`.
-/

@[expose] public section

namespace Papers.arxiv_2504_03996

open scoped Matrix

section InductionAndMain

private lemma insertNth_mem_unitBox {n : ℕ} (j : Fin (n + 1)) {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    {x : Fin n → ℝ} (hx : x ∈ unitBox n) :
    Fin.insertNth j t x ∈ unitBox (n + 1) := by
  rw [mem_unitBox_iff] at hx ⊢
  intro i
  refine Fin.succAboveCases j ?_ ?_ i
  · simpa [Fin.insertNth_apply_same] using ht
  · intro a
    simpa [Fin.insertNth_apply_succAbove] using hx a

private lemma submatrix_qsmbSDPFeasible {n : ℕ} (j : Fin (n + 1))
    {p : (Fin (n + 1) → ℝ) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hp : p ∈ qsmbSDPFeasible (n + 1)) :
    (fun i : Fin n ↦ p.1 (j.succAbove i), p.2.submatrix j.succAbove j.succAbove) ∈
      qsmbSDPFeasible n := by
  refine ⟨fun a b ↦ hp.1 (j.succAbove a) (j.succAbove b), ?_⟩
  have hsub : borderedMatrix (fun i : Fin n ↦ p.1 (j.succAbove i))
      (p.2.submatrix j.succAbove j.succAbove) =
      (borderedMatrix p.1 p.2).submatrix (Sum.map id j.succAbove) (Sum.map id j.succAbove) := by
    ext a b
    rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | k <;>
      simp [Matrix.submatrix_apply]
  rw [hsub]
  exact hp.2.submatrix (Sum.map id j.succAbove)

private lemma quadFun_insertNth_zero {n : ℕ} (j : Fin (n + 1))
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c : Fin (n + 1) → ℝ) (κ : ℝ) (x : Fin n → ℝ) :
    quadFun Q c κ (Fin.insertNth j 0 x) =
      quadFun (Q.submatrix j.succAbove j.succAbove) (fun i ↦ c (j.succAbove i)) κ x := by
  let y : Fin (n + 1) → ℝ := Fin.insertNth j 0 x
  change quadFun Q c κ y = _
  simp only [quadFun_apply_sum, Matrix.submatrix_apply]
  have hlin : (∑ i : Fin (n + 1), c i * y i) =
      ∑ a : Fin n, c (j.succAbove a) * x a := by
    rw [Fin.sum_univ_succAbove _ j]
    simp [y, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hquad : (∑ i : Fin (n + 1), ∑ k : Fin (n + 1),
      Q i k * y i * y k) =
      ∑ a : Fin n, ∑ b : Fin n, Q (j.succAbove a) (j.succAbove b) * x a * x b := by
    rw [Fin.sum_univ_succAbove _ j]
    simp only [y, Fin.insertNth_apply_same, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fin.sum_univ_succAbove _ j]
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [hlin, hquad]

private lemma quadFun_insertNth_one {n : ℕ} (j : Fin (n + 1))
    {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hQ : Q.IsSymm)
    (c : Fin (n + 1) → ℝ) (κ : ℝ) (x : Fin n → ℝ) :
    quadFun Q c κ (Fin.insertNth j 1 x) =
      quadFun (Q.submatrix j.succAbove j.succAbove)
        (fun a ↦ c (j.succAbove a) + 2 * Q (j.succAbove a) j)
        (κ + Q j j + c j) x := by
  let y : Fin (n + 1) → ℝ := Fin.insertNth j 1 x
  change quadFun Q c κ y = _
  simp only [quadFun_apply_sum, Matrix.submatrix_apply]
  have hlin : (∑ i : Fin (n + 1), c i * y i) =
      c j + ∑ a : Fin n, c (j.succAbove a) * x a := by
    rw [Fin.sum_univ_succAbove _ j]
    simp [y, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hquad : (∑ i : Fin (n + 1), ∑ k : Fin (n + 1),
      Q i k * y i * y k) =
      Q j j + (∑ a : Fin n, 2 * Q (j.succAbove a) j * x a) +
        ∑ a : Fin n, ∑ b : Fin n, Q (j.succAbove a) (j.succAbove b) * x a * x b := by
    rw [Fin.sum_univ_succAbove _ j]
    simp only [y, Fin.insertNth_apply_same, mul_one]
    have hrow_j : (∑ k : Fin (n + 1), Q j k * y k) =
        Q j j + ∑ b : Fin n, Q (j.succAbove b) j * x b := by
      rw [Fin.sum_univ_succAbove _ j]
      simp only [y, Fin.insertNth_apply_same, mul_one, Fin.insertNth_apply_succAbove]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hQ.apply (j.succAbove b) j]
    have hrest : (∑ a : Fin n, ∑ k : Fin (n + 1),
        Q (j.succAbove a) k * y (j.succAbove a) * y k) =
        (∑ a : Fin n, Q (j.succAbove a) j * x a) +
          ∑ a : Fin n, ∑ b : Fin n, Q (j.succAbove a) (j.succAbove b) * x a * x b := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fin.sum_univ_succAbove _ j]
      simp only [y, Fin.insertNth_apply_same, mul_one, Fin.insertNth_apply_succAbove]
    rw [hrow_j, hrest]
    simp only [two_mul, add_mul, Finset.sum_add_distrib]
    ring
  rw [hlin, hquad]
  simp only [add_mul, Finset.sum_add_distrib]
  ring

private lemma sdpObj_zero_coord_eq_of_psd {n : ℕ} (j : Fin (n + 1))
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c : Fin (n + 1) → ℝ) (κ : ℝ)
    {p : (Fin (n + 1) → ℝ) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hpsd : (borderedMatrix p.1 p.2).PosSemidef) (hXjj_le : p.2 j j ≤ p.1 j) (hj : p.1 j = 0) :
    sdpObj Q c κ p =
      sdpObj (Q.submatrix j.succAbove j.succAbove) (fun a ↦ c (j.succAbove a)) κ
        (fun a ↦ p.1 (j.succAbove a), p.2.submatrix j.succAbove j.succAbove) := by
  have hX_symm : p.2.IsSymm := isSymm_borderedMatrix_iff.mp hpsd.isHermitian
  have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hpsd
  have hXjj : p.2 j j = 0 := by
    have hdiag := hschur.diag_nonneg (i := j)
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, sub_nonneg, hj] at hdiag
    linarith
  have hX_row_zero : ∀ k : Fin (n + 1), p.2 j k = 0 := by
    intro k
    by_cases hkj : k = j
    · subst hkj; exact hXjj
    · have hquad : ∀ t : ℝ, 0 ≤ (fun a ↦ if a = j then t else if a = k then 1 else 0) ⬝ᵥ
          ((p.2 - Matrix.vecMulVec p.1 p.1) *ᵥ
            (fun a ↦ if a = j then t else if a = k then 1 else 0)) := fun t ↦ by
        simpa only [star_trivial] using
          hschur.dotProduct_mulVec_nonneg (fun a ↦ if a = j then t else if a = k then 1 else 0)
      have hcalc : ∀ t : ℝ, (fun a ↦ if a = j then t else if a = k then 1 else 0) ⬝ᵥ
          ((p.2 - Matrix.vecMulVec p.1 p.1) *ᵥ
            (fun a ↦ if a = j then t else if a = k then 1 else 0)) =
          2 * t * p.2 j k + (p.2 k k - p.1 k ^ 2) := by
        intro t
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.vecMulVec_apply]
        rw [Fintype.sum_eq_add j k (Ne.symm hkj)]
        · have h1 : (∑ l, (p.2 j l - p.1 j * p.1 l) *
              (if l = j then t else if l = k then 1 else 0)) =
              (p.2 j j - p.1 j * p.1 j) * t + (p.2 j k - p.1 j * p.1 k) * 1 := by
            rw [Fintype.sum_eq_add j k (Ne.symm hkj)]
            · simp [hkj]
            · intro l ⟨hlj, hlk⟩; simp [hlj, hlk]
          have h2 : (∑ l, (p.2 k l - p.1 k * p.1 l) *
              (if l = j then t else if l = k then 1 else 0)) =
              (p.2 k j - p.1 k * p.1 j) * t + (p.2 k k - p.1 k * p.1 k) * 1 := by
            rw [Fintype.sum_eq_add j k (Ne.symm hkj)]
            · simp [hkj]
            · intro l ⟨hlj, hlk⟩; simp [hlj, hlk]
          rw [h1, h2]
          have hsym_jk : p.2 k j = p.2 j k := congrFun (congrFun hX_symm j) k
          simp only [ite_true, hkj, ite_false, hj, hXjj, hsym_jk]
          ring
        · intro a ⟨haj, hak⟩; simp [haj, hak]
      by_contra hne
      let t0 : ℝ := -(p.2 k k - p.1 k ^ 2 + 1) / (2 * p.2 j k)
      have h0 := hquad t0
      rw [hcalc t0] at h0
      have hmul : 2 * t0 * p.2 j k = -(p.2 k k - p.1 k ^ 2 + 1) := by
        dsimp [t0]; field_simp
      linarith
  have hX_col_zero : ∀ k : Fin (n + 1), p.2 k j = 0 := fun k ↦ by
    rw [hX_symm.apply j k]; exact hX_row_zero k
  simp only [sdpObj_def, frobInner_eq_sum, dotProduct, Matrix.submatrix_apply]
  have hlin : (∑ i : Fin (n + 1), c i * p.1 i) =
      ∑ a : Fin n, c (j.succAbove a) * p.1 (j.succAbove a) := by
    rw [Fin.sum_univ_succAbove _ j]
    simp [hj]
  have hquad : (∑ i : Fin (n + 1), ∑ k : Fin (n + 1), Q i k * p.2 i k) =
      ∑ a : Fin n, ∑ b : Fin n,
        Q (j.succAbove a) (j.succAbove b) * p.2 (j.succAbove a) (j.succAbove b) := by
    rw [Fin.sum_univ_succAbove _ j]
    simp only [hX_row_zero, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fin.sum_univ_succAbove _ j]
    simp [hX_col_zero]
  rw [hlin, hquad]

private lemma sdpObj_one_coord_ge {n : ℕ} (j : Fin (n + 1))
    {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hQ : Q.IsSymm) (hsub : IsSubmodularMatrix Q)
    (c : Fin (n + 1) → ℝ) (κ : ℝ)
    {p : (Fin (n + 1) → ℝ) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hp : p ∈ qsmbSDPFeasible (n + 1)) (hj : p.1 j = 1) :
    sdpObj (Q.submatrix j.succAbove j.succAbove)
      (fun a ↦ c (j.succAbove a) + 2 * Q (j.succAbove a) j)
      (κ + Q j j + c j)
      (fun a ↦ p.1 (j.succAbove a), p.2.submatrix j.succAbove j.succAbove) ≤
      sdpObj Q c κ p := by
  have hX_symm : p.2.IsSymm := isSymm_borderedMatrix_iff.mp hp.2.isHermitian
  have hXjj : p.2 j j = 1 := by
    have hschur := borderedMatrix_posSemidef_iff_sub_vecMulVec.mp hp.2
    have hdiag := hschur.diag_nonneg (i := j)
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, sub_nonneg, hj] at hdiag
    have hle := hp.1 j j
    linarith
  simp only [sdpObj_def, frobInner_eq_sum, dotProduct, Matrix.submatrix_apply]
  have hlin : (∑ i : Fin (n + 1), c i * p.1 i) =
      c j + ∑ a : Fin n, c (j.succAbove a) * p.1 (j.succAbove a) := by
    rw [Fin.sum_univ_succAbove _ j]
    simp [hj]
  have hquad : (∑ i : Fin (n + 1), ∑ k : Fin (n + 1), Q i k * p.2 i k) =
      Q j j + (∑ a : Fin n, 2 * Q (j.succAbove a) j * p.2 (j.succAbove a) j) +
        ∑ a : Fin n, ∑ b : Fin n,
          Q (j.succAbove a) (j.succAbove b) * p.2 (j.succAbove a) (j.succAbove b) := by
    rw [Fin.sum_univ_succAbove _ j]
    have hrow_j : (∑ k : Fin (n + 1), Q j k * p.2 j k) =
        Q j j + ∑ b : Fin n, Q (j.succAbove b) j * p.2 (j.succAbove b) j := by
      rw [Fin.sum_univ_succAbove _ j]
      simp only [hXjj, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hQ.apply (j.succAbove b) j, hX_symm.apply (j.succAbove b) j]
    have hrest : (∑ a : Fin n, ∑ k : Fin (n + 1), Q (j.succAbove a) k * p.2 (j.succAbove a) k) =
        (∑ a : Fin n, Q (j.succAbove a) j * p.2 (j.succAbove a) j) +
          ∑ a : Fin n, ∑ b : Fin n,
            Q (j.succAbove a) (j.succAbove b) * p.2 (j.succAbove a) (j.succAbove b) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fin.sum_univ_succAbove _ j]
    rw [hrow_j, hrest]
    simp only [two_mul, add_mul, Finset.sum_add_distrib]
    ring
  rw [hlin, hquad]
  have hsub_sum : ∑ a : Fin n, 2 * Q (j.succAbove a) j * p.1 (j.succAbove a) ≤
      ∑ a : Fin n, 2 * Q (j.succAbove a) j * p.2 (j.succAbove a) j := by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hq_nonpos : 2 * Q (j.succAbove a) j ≤ 0 := by
      linarith [hsub (j.succAbove a) j (Fin.succAbove_ne j a)]
    exact mul_le_mul_of_nonpos_left (hp.1 (j.succAbove a) j) hq_nonpos
  simp only [add_mul, Finset.sum_add_distrib]
  linarith

/-- Helper lemma for boundary-coordinate reduction: if the RLT-strengthened SDP relaxation is
tight in dimension `n` for all symmetric submodular triples and an optimal SDP solution in
dimension `n + 1` attains a boundary coordinate `p.1 j ∈ {0, 1}`, then the relaxation is tight in
dimension `n + 1`. -/
theorem qsmb_sdp_tight_succ {n : ℕ}
    (ih : ∀ {Q' : Matrix (Fin n) (Fin n) ℝ}, Q'.IsSymm → IsSubmodularMatrix Q' →
      ∀ (c' : Fin n → ℝ) (κ' : ℝ), qsmbSDPOptVal Q' c' κ' = qsmbOptVal Q' c' κ')
    {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hQ : Q.IsSymm) (hsub : IsSubmodularMatrix Q)
    (c : Fin (n + 1) → ℝ) (κ : ℝ)
    {p : (Fin (n + 1) → ℝ) × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hp_opt : IsQSMBSDPOptimal Q c κ p) {j : Fin (n + 1)} (hj : p.1 j = 0 ∨ p.1 j = 1) :
    qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ := by
  refine le_antisymm (qsmbSDPOptVal_le_qsmbOptVal Q c κ) ?_
  rw [hp_opt.qsmbSDPOptVal_eq]
  let Qhat : Matrix (Fin n) (Fin n) ℝ := Q.submatrix j.succAbove j.succAbove
  have hQhat_symm : Qhat.IsSymm := hQ.submatrix j.succAbove
  have hQhat_sub : IsSubmodularMatrix Qhat := hsub.submatrix (Fin.succAbove_right_injective)
  let phat := (fun a : Fin n ↦ p.1 (j.succAbove a), p.2.submatrix j.succAbove j.succAbove)
  have hphat_feas : phat ∈ qsmbSDPFeasible n := submatrix_qsmbSDPFeasible j hp_opt.1
  rcases hj with hj0 | hj1
  · let chat : Fin n → ℝ := fun a ↦ c (j.succAbove a)
    obtain ⟨xhat, hxhat_opt⟩ := exists_isQSMBOptimal Qhat chat κ
    have hle1 : quadFun Qhat chat κ xhat ≤ sdpObj Qhat chat κ phat := by
      rw [← hxhat_opt.qsmbOptVal_eq, ← ih hQhat_symm hQhat_sub chat κ]
      exact csInf_le ((isCompact_qsmbSDPFeasible n).image (continuous_sdpObj Qhat chat κ)).bddBelow
        ⟨phat, hphat_feas, rfl⟩
    have hx_mem : Fin.insertNth j 0 xhat ∈ unitBox (n + 1) :=
      insertNth_mem_unitBox j ⟨le_rfl, zero_le_one⟩ hxhat_opt.1
    rw [← sdpObj_zero_coord_eq_of_psd j Q c κ hp_opt.1.2 (hp_opt.1.1 j j) hj0,
      ← quadFun_insertNth_zero j Q c κ xhat] at hle1
    exact le_trans (qsmbOptVal_le_of_mem Q c κ hx_mem) hle1
  · let chat : Fin n → ℝ := fun a ↦ c (j.succAbove a) + 2 * Q (j.succAbove a) j
    let κhat : ℝ := κ + Q j j + c j
    obtain ⟨xhat, hxhat_opt⟩ := exists_isQSMBOptimal Qhat chat κhat
    have hle1 : quadFun Qhat chat κhat xhat ≤ sdpObj Qhat chat κhat phat := by
      rw [← hxhat_opt.qsmbOptVal_eq, ← ih hQhat_symm hQhat_sub chat κhat]
      exact csInf_le ((isCompact_qsmbSDPFeasible n).image
        (continuous_sdpObj Qhat chat κhat)).bddBelow ⟨phat, hphat_feas, rfl⟩
    have hle2 := sdpObj_one_coord_ge j hQ hsub c κ hp_opt.1 hj1
    have hx_mem : Fin.insertNth j 1 xhat ∈ unitBox (n + 1) :=
      insertNth_mem_unitBox j ⟨zero_le_one, le_rfl⟩ hxhat_opt.1
    rw [← quadFun_insertNth_one j hQ c κ xhat] at hle1
    exact le_trans (qsmbOptVal_le_of_mem Q c κ hx_mem) (le_trans hle1 hle2)

/-- Tightness predicate for the RLT-strengthened SDP relaxation (`\ref{equ:sdp}`) in dimension
`n` across all symmetric submodular triples `(Q, c, κ)` (Theorem 1, holds
for `n ≤ 3` and fails for `n ≥ 4`). -/
def QSMBSDPTightAt (n : ℕ) : Prop :=
  ∀ {Q : Matrix (Fin n) (Fin n) ℝ}, Q.IsSymm → IsSubmodularMatrix Q →
    ∀ (c : Fin n → ℝ) (κ : ℝ), qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ

/-- Unconditional tightness in dimensions `n = 0, 1, 2`. -/
theorem qsmb_sdp_tight_of_le_two {n : ℕ} (hn : n ≤ 2) : QSMBSDPTightAt n := by
  intro Q hQ hsub c κ
  interval_cases n
  · exact qsmb_sdp_tight_zero Q c κ
  · exact qsmb_sdp_tight_one Q c κ
  · exact qsmb_sdp_tight_two hQ hsub c κ

/-- Unconditional boundary-coordinate reduction step for `n + 1 ≤ 2` (`n ≤ 1`), requiring no
boundary-coordinate assumption. -/
theorem qsmb_sdp_tight_succ_of_le_one {n : ℕ} (hn : n ≤ 1)
    (_ih : QSMBSDPTightAt n)
    {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hQ : Q.IsSymm) (hsub : IsSubmodularMatrix Q)
    (c : Fin (n + 1) → ℝ) (κ : ℝ) :
    qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ :=
  qsmb_sdp_tight_of_le_two (by omega) hQ hsub c κ

/-- Exact SDP representability of quadratic submodular minimization over an arbitrary box
`[l, u] ⊆ ℝⁿ` (`l ≤ u`) via affine normalization (`Section 1`, Eq. `\ref{equ:qpb}`) whenever
the RLT-strengthened SDP relaxation is tight in dimension `n`. -/
theorem box_qsmb_sdp_tight_of_tightAt {n : ℕ} (htight : QSMBSDPTightAt n)
    {l u : Fin n → ℝ} (hlu : l ≤ u)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (hsub : IsSubmodularMatrix Q)
    (c : Fin n → ℝ) (κ : ℝ) :
    sInf (quadFun Q c κ '' Set.Icc l u) =
      qsmbSDPOptVal (boxScaledMatrix l u Q) (boxScaledVec l u Q c) (quadFun Q c κ l) := by
  have himg : quadFun Q c κ '' Set.Icc l u =
      quadFun (boxScaledMatrix l u Q) (boxScaledVec l u Q c) (quadFun Q c κ l) '' unitBox n := by
    ext v
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := exists_boxAffineMap_eq hy
      exact ⟨x, mem_unitBox_iff.mpr hx, (quadFun_comp_boxAffineMap l u Q c κ x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨boxAffineMap l u x, boxAffineMap_mem_Icc hlu (mem_unitBox_iff.mp hx),
        quadFun_comp_boxAffineMap l u Q c κ x⟩
  rw [himg]
  change qsmbOptVal (boxScaledMatrix l u Q) (boxScaledVec l u Q c) (quadFun Q c κ l) = _
  exact (htight (isSymm_boxScaledMatrix hQ) (isSubmodularMatrix_boxScaledMatrix hlu hsub) _ _).symm

/-- Unconditional exact SDP representation over `[l, u] ⊆ ℝⁿ` when `Q` is positive semidefinite
for arbitrary dimension `n`. -/
theorem box_qsmb_sdp_tight_of_posSemidef {n : ℕ} {l u : Fin n → ℝ} (hlu : l ≤ u)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (hQ_psd : Q.PosSemidef)
    (c : Fin n → ℝ) (κ : ℝ) :
    sInf (quadFun Q c κ '' Set.Icc l u) =
      qsmbSDPOptVal (boxScaledMatrix l u Q) (boxScaledVec l u Q c) (quadFun Q c κ l) := by
  have himg : quadFun Q c κ '' Set.Icc l u =
      quadFun (boxScaledMatrix l u Q) (boxScaledVec l u Q c) (quadFun Q c κ l) '' unitBox n := by
    ext v
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := exists_boxAffineMap_eq hy
      exact ⟨x, mem_unitBox_iff.mpr hx, (quadFun_comp_boxAffineMap l u Q c κ x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨boxAffineMap l u x, boxAffineMap_mem_Icc hlu (mem_unitBox_iff.mp hx),
        quadFun_comp_boxAffineMap l u Q c κ x⟩
  have hscaled_psd : (boxScaledMatrix l u Q).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isSymm_boxScaledMatrix hQ, fun x ↦ ?_⟩
    let w : Fin n → ℝ := fun i ↦ (u i - l i) * x i
    have hq : x ⬝ᵥ ((boxScaledMatrix l u Q) *ᵥ x) = w ⬝ᵥ (Q *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, boxScaledMatrix_apply, w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simpa [star_trivial, hq] using hQ_psd.dotProduct_mulVec_nonneg w
  rw [himg]
  change qsmbOptVal (boxScaledMatrix l u Q) (boxScaledVec l u Q c) (quadFun Q c κ l) = _
  exact (qsmb_sdp_tight_of_posSemidef hscaled_psd _ _).symm

end InductionAndMain

section TheoremOne

private lemma borderedRank_le_succ {n : ℕ} (x : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    borderedRank x X ≤ n + 1 := by
  rw [borderedRank_def]
  calc (borderedMatrix x X).rank ≤ Fintype.card (Unit ⊕ Fin n) :=
        Matrix.rank_le_card_height (borderedMatrix x X)
    _ = n + 1 := by simp [Fintype.card_sum, Fintype.card_fin, add_comm]

private lemma qsmb_sdp_tight_three_of_rank_four {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q.IsSymm) (hsub : IsSubmodularMatrix Q) (c : Fin 3 → ℝ) (κ : ℝ)
    {p : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ}
    (hp_ext : p ∈ (qsmbSDPFeasible 3).extremePoints ℝ)
    (hp_opt : IsQSMBSDPOptimal Q c κ p) (hr4 : borderedRank p.1 p.2 = 4) :
    qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ := by
  have h9 : 9 ≤ activeRLTCount p.1 p.2 := (pataki_low_rank_cases hp_ext).2.2.2 hr4
  have huniv : activeRLTSet p.1 (p.2 - Matrix.vecMulVec p.1 p.1) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    have hle := activeRLTCount_le_sq p.1 p.2
    rw [activeRLTCount_def] at h9 hle
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  have hdiag : ∀ i : Fin 3, IsDiagActive p.1 p.2 i := fun i ↦ by
    rw [isDiagActive_iff, ← mem_activeRLTSet_sub_iff, huniv]
    exact Finset.mem_univ (i, i)
  exact qsmb_sdp_tight_of_all_diag_active hQ hsub c κ hp_opt hdiag

private lemma qsmb_sdp_tight_three_of_rank_three {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q.IsSymm) (hsub : IsSubmodularMatrix Q) (c : Fin 3 → ℝ) (κ : ℝ)
    {p : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ}
    (hp_ext : p ∈ (qsmbSDPFeasible 3).extremePoints ℝ)
    (hp_opt : IsQSMBSDPOptimal Q c κ p) (hr3 : borderedRank p.1 p.2 = 3) :
    qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ := by
  have h5 : 5 ≤ activeRLTCount p.1 p.2 := (pataki_low_rank_cases hp_ext).2.2.1 hr3
  obtain ⟨σ, hmono, hfeas', _, _, hact_eq, hsub', hQ', hoptVal_eq, hsdpVal_eq, hopt_imp⟩ :=
    exists_sorted_perm_qsmbSDPFeasible hQ hsub c κ hp_opt.1
  let x' : Fin 3 → ℝ := p.1 ∘ σ
  let X' : Matrix (Fin 3) (Fin 3) ℝ := p.2.submatrix σ σ
  let Q' : Matrix (Fin 3) (Fin 3) ℝ := Q.submatrix σ σ
  let c' : Fin 3 → ℝ := c ∘ σ
  have hopt' : IsQSMBSDPOptimal Q' c' κ (x', X') := hopt_imp hp_opt
  have h5' : 5 ≤ activeRLTCount x' X' := by
    change 5 ≤ activeRLTCount (p.1 ∘ σ) (p.2.submatrix σ σ)
    omega
  let act : Finset (Fin 3 × Fin 3) := activeRLTSet x' (X' - Matrix.vecMulVec x' x')
  let sLower : Finset (Fin 3 × Fin 3) := act.filter fun ij ↦ ij.2 < ij.1
  let diagSet : Finset (Fin 3 × Fin 3) := act.filter fun ij ↦ ij.1 = ij.2
  let sUpper : Finset (Fin 3 × Fin 3) := act.filter fun ij ↦ ij.1 < ij.2
  have hsLower_le : sLower.card ≤ 3 := by
    have hsub_all : sLower ⊆ Finset.univ.filter fun ij : Fin 3 × Fin 3 ↦ ij.2 < ij.1 :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hcard_all : (Finset.univ.filter fun ij : Fin 3 × Fin 3 ↦ ij.2 < ij.1).card = 3 := by
      decide
    exact (Finset.card_le_card hsub_all).trans_eq hcard_all
  have hdiag_le : diagSet.card ≤ 3 := by
    have hsub_all : diagSet ⊆ Finset.univ.filter fun ij : Fin 3 × Fin 3 ↦ ij.1 = ij.2 :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hcard_all : (Finset.univ.filter fun ij : Fin 3 × Fin 3 ↦ ij.1 = ij.2).card = 3 := by
      decide
    exact (Finset.card_le_card hsub_all).trans_eq hcard_all
  have hsUpper_le : sUpper.card ≤ 3 := by
    have hsub_all : sUpper ⊆ Finset.univ.filter fun ij : Fin 3 × Fin 3 ↦ ij.1 < ij.2 :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hcard_all : (Finset.univ.filter fun ij : Fin 3 × Fin 3 ↦ ij.1 < ij.2).card = 3 := by
      decide
    exact (Finset.card_le_card hsub_all).trans_eq hcard_all
  have hdisj12 : Disjoint sLower diagSet :=
    Finset.disjoint_filter.mpr fun ij _ h1 h2 ↦ (ne_of_gt h1) h2
  have hdisj13 : Disjoint sLower sUpper :=
    Finset.disjoint_filter.mpr fun ij _ h1 h2 ↦ lt_asymm h1 h2
  have hdisj23 : Disjoint diagSet sUpper :=
    Finset.disjoint_filter.mpr fun ij _ h1 h2 ↦ (ne_of_lt h2) h1
  have hdisj12_3 : Disjoint (sLower ∪ diagSet) sUpper :=
    Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
  have hunion : sLower ∪ diagSet ∪ sUpper = act := by
    ext ij
    simp only [Finset.mem_union, sLower, diagSet, sUpper, Finset.mem_filter]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro h
      rcases lt_trichotomy ij.1 ij.2 with hlt | heq | hgt
      · exact Or.inr ⟨h, hlt⟩
      · exact Or.inl (Or.inr ⟨h, heq⟩)
      · exact Or.inl (Or.inl ⟨h, hgt⟩)
  have hsum_card : sLower.card + diagSet.card + sUpper.card = activeRLTCount x' X' := by
    rw [activeRLTCount_def]
    change sLower.card + diagSet.card + sUpper.card = act.card
    rw [← hunion, Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12]
  by_cases hl : 1 ≤ sLower.card
  · obtain ⟨⟨j, i⟩, hij_mem⟩ := Finset.card_pos.mp hl
    simp only [sLower, Finset.mem_filter] at hij_mem
    have hact_ji : IsSLowerActive x' X' j i :=
      isSLowerActive_iff.mpr ⟨hij_mem.2, mem_activeRLTSet_sub_iff.mp hij_mem.1⟩
    have htight' : qsmbSDPOptVal Q' c' κ = qsmbOptVal Q' c' κ :=
      qsmb_sdp_tight_of_exists_isSLowerActive
        (qsmb_sdp_tight_of_le_two (le_refl 2)) hQ' hsub' c' κ hopt' hmono
        ⟨i, j, hij_mem.2, hact_ji⟩
    rwa [hsdpVal_eq, hoptVal_eq] at htight'
  · have hcases : diagSet.card = 3 ∨ (diagSet.card = 2 ∧ sUpper.card = 3) := by omega
    rcases hcases with hd3 | ⟨hd2, hu3⟩
    · have hdiag_all : diagSet = Finset.univ.filter fun ij : Fin 3 × Fin 3 ↦ ij.1 = ij.2 :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ (Finset.subset_univ _))
          (by rw [hd3]; decide)
      have hdiag : ∀ i : Fin 3, IsDiagActive x' X' i := fun i ↦ by
        have hi : (i, i) ∈ diagSet := by rw [hdiag_all]; simp
        exact isDiagActive_iff.mpr (mem_activeRLTSet_sub_iff.mp (Finset.mem_filter.mp hi).1)
      have htight' := qsmb_sdp_tight_of_all_diag_active hQ' hsub' c' κ hopt' hdiag
      rwa [hsdpVal_eq, hoptVal_eq] at htight'
    · have hupper_all : sUpper = Finset.univ.filter fun ij : Fin 3 × Fin 3 ↦ ij.1 < ij.2 :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ (Finset.subset_univ _))
          (by rw [hu3]; decide)
      have hupper : ∀ i k : Fin 3, i < k → IsSUpperActive x' X' i k := fun i k hik ↦ by
        have hik_mem : (i, k) ∈ sUpper := by rw [hupper_all]; simp [hik]
        exact isSUpperActive_iff.mpr
          ⟨hik, mem_activeRLTSet_sub_iff.mp (Finset.mem_filter.mp hik_mem).1⟩
      let diagIdx : Finset (Fin 3) := Finset.univ.filter fun i ↦ (i, i) ∈ act
      have hdiagIdx_eq : diagSet = diagIdx.image (fun i ↦ (i, i)) := by
        ext ⟨a, b⟩
        simp only [diagSet, diagIdx, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨hab, rfl⟩; exact ⟨a, hab, rfl⟩
        · rintro ⟨i, hi, hpair⟩
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpair
          exact ⟨hi, rfl⟩
      have hdiagIdx_card : diagIdx.card = 2 := by
        have hinj : Function.Injective (fun i : Fin 3 ↦ (i, i)) := fun a b h ↦
          (Prod.ext_iff.mp h).1
        rw [hdiagIdx_eq, Finset.card_image_of_injective _ hinj] at hd2
        exact hd2
      have hcomp_card : diagIdxᶜ.card = 1 := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcomp_card
      have hj_not : j ∉ diagIdx := by
        have hmem : j ∈ diagIdxᶜ := hj ▸ Finset.mem_singleton_self j
        exact Finset.mem_compl.mp hmem
      have hj_lt : X' j j < x' j := by
        have hne : X' j j ≠ x' j := fun hmem ↦
          hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, mem_activeRLTSet_sub_iff.mpr hmem⟩)
        exact lt_of_le_of_ne (hfeas'.1 j j) hne
      have hdiag : ∀ i : Fin 3, i ≠ j → IsDiagActive x' X' i := fun i hij ↦ by
        have hi_not_compl : i ∉ diagIdxᶜ := by
          rw [hj, Finset.mem_singleton]
          exact hij
        have hi_mem : i ∈ diagIdx := of_not_not fun h ↦ hi_not_compl (Finset.mem_compl.mpr h)
        exact isDiagActive_iff.mpr (mem_activeRLTSet_sub_iff.mp (Finset.mem_filter.mp hi_mem).2)
      have htight' := qsmb_sdp_tight_of_nearly_maximal hQ' hsub' c' κ hopt' hmono hupper hdiag hj_lt
      rwa [hsdpVal_eq, hoptVal_eq] at htight'

private lemma qsmb_sdp_tight_three_of_rank_three_or_four {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q.IsSymm) (hsub : IsSubmodularMatrix Q) (c : Fin 3 → ℝ) (κ : ℝ)
    {p : (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ}
    (hp_ext : p ∈ (qsmbSDPFeasible 3).extremePoints ℝ)
    (hp_opt : IsQSMBSDPOptimal Q c κ p)
    (hr : borderedRank p.1 p.2 = 3 ∨ borderedRank p.1 p.2 = 4) :
    qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ := by
  rcases hr with hr3 | hr4
  · exact qsmb_sdp_tight_three_of_rank_three hQ hsub c κ hp_ext hp_opt hr3
  · exact qsmb_sdp_tight_three_of_rank_four hQ hsub c κ hp_ext hp_opt hr4

/-- **Theorem 1 (`\label{the:n=3}`, dimension `n = 3`, `main1.tex:672–715`)**: Unconditional
tightness of the RLT-strengthened SDP relaxation (`\ref{equ:sdp}`) for all symmetric submodular
`3 × 3` matrices `Q`, `c ∈ ℝ³`, and `κ ∈ ℝ`. -/
theorem qsmb_sdp_tight_three {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.IsSymm)
    (hsub : IsSubmodularMatrix Q) (c : Fin 3 → ℝ) (κ : ℝ) :
    qsmbSDPOptVal Q c κ = qsmbOptVal Q c κ := by
  have : LocallyConvexSpace ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Pi.locallyConvexSpace
  obtain ⟨p, hp_ext⟩ :=
    (isCompact_optFace Q c κ).extremePoints_nonempty (nonempty_optFace Q c κ)
  have hp_feas_ext : p ∈ (qsmbSDPFeasible 3).extremePoints ℝ :=
    (isExtreme_optFace Q c κ).extremePoints_subset_extremePoints hp_ext
  have hp_opt : IsQSMBSDPOptimal Q c κ p := mem_optFace_iff.mp (extremePoints_subset hp_ext)
  have hr_ge : 1 ≤ borderedRank p.1 p.2 := one_le_borderedRank p.1 p.2
  have hr_le : borderedRank p.1 p.2 ≤ 4 := borderedRank_le_succ p.1 p.2
  have hrcases : borderedRank p.1 p.2 = 1 ∨ borderedRank p.1 p.2 = 2 ∨
      borderedRank p.1 p.2 = 3 ∨ borderedRank p.1 p.2 = 4 := by
    omega
  rcases hrcases with hr1 | hr2 | hr3 | hr4
  · exact qsmb_sdp_tight_of_rank_one hp_opt hr1
  · rcases qsmb_sdp_tight_or_properFace_rank_ge_three hQ hsub c κ hp_opt hr2 with htight |
        ⟨F, hF_ne, hF_comp, _, hF_ext, _, hF_rank⟩
    · exact htight
    · obtain ⟨q, hq_ext⟩ := hF_comp.extremePoints_nonempty hF_ne
      have hq_opt_ext : q ∈ (optFace Q c κ).extremePoints ℝ :=
        hF_ext.extremePoints_subset_extremePoints hq_ext
      have hq_feas_ext : q ∈ (qsmbSDPFeasible 3).extremePoints ℝ :=
        (isExtreme_optFace Q c κ).extremePoints_subset_extremePoints hq_opt_ext
      have hq_opt : IsQSMBSDPOptimal Q c κ q :=
        mem_optFace_iff.mp (extremePoints_subset hq_opt_ext)
      have hq_ge3 : 3 ≤ borderedRank q.1 q.2 := hF_rank q hq_ext
      have hq_le4 : borderedRank q.1 q.2 ≤ 4 := borderedRank_le_succ q.1 q.2
      have hq_cases : borderedRank q.1 q.2 = 3 ∨ borderedRank q.1 q.2 = 4 := by omega
      exact qsmb_sdp_tight_three_of_rank_three_or_four hQ hsub c κ hq_feas_ext hq_opt hq_cases
  · exact qsmb_sdp_tight_three_of_rank_three_or_four hQ hsub c κ hp_feas_ext hp_opt (Or.inl hr3)
  · exact qsmb_sdp_tight_three_of_rank_three_or_four hQ hsub c κ hp_feas_ext hp_opt (Or.inr hr4)

/-- **Theorem 1 (`\label{the:n=3}`, `main1.tex:672–715`)**: Unconditional tightness of the
RLT-strengthened SDP relaxation (`\ref{equ:sdp}`) across all dimensions `n ≤ 3` and all symmetric
submodular triples `(Q, c, κ)`. -/
theorem qsmb_sdp_tight_of_le_three {n : ℕ} (hn : n ≤ 3) : QSMBSDPTightAt n := by
  intro Q hQ hsub c κ
  interval_cases n
  · exact qsmb_sdp_tight_zero Q c κ
  · exact qsmb_sdp_tight_one Q c κ
  · exact qsmb_sdp_tight_two hQ hsub c κ
  · exact qsmb_sdp_tight_three hQ hsub c κ

/-- Exact SDP representation of quadratic submodular minimization over an arbitrary box
`[l, u] ⊆ ℝⁿ` (`l ≤ u`) for all `n ≤ 3` via affine normalization (`Section 1`, Eq. `\ref{equ:qpb}`,
and Theorem 1). -/
theorem box_qsmb_sdp_tight_of_le_three {n : ℕ} (hn : n ≤ 3)
    {l u : Fin n → ℝ} (hlu : l ≤ u)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (hsub : IsSubmodularMatrix Q)
    (c : Fin n → ℝ) (κ : ℝ) :
    sInf (quadFun Q c κ '' Set.Icc l u) =
      qsmbSDPOptVal (boxScaledMatrix l u Q) (boxScaledVec l u Q c) (quadFun Q c κ l) :=
  box_qsmb_sdp_tight_of_tightAt (qsmb_sdp_tight_of_le_three hn) hlu hQ hsub c κ

/-- Sharpness of Theorem 1 (`\label{the:n=3}`, Example `\label{exa:counter}` and Proposition
`\label{pro:counter}`, `main1.tex:774–801`): for every `n ≥ 4`, there exists a symmetric
submodular instance `(Q, c)` for which the RLT-strengthened SDP relaxation has a strict gap. -/
theorem not_qsmbSDPTightAt_of_four_le {n : ℕ} (hn : 4 ≤ n) : ¬ QSMBSDPTightAt n := by
  intro htight
  obtain ⟨Q, c, hQ, hsub, hlt⟩ := exists_qsmbSDPOptVal_lt_qsmbOptVal_of_four_le hn
  have heq := htight hQ hsub c 0
  linarith

/-- Exact characterization of SDP tightness across dimensions (Theorem 1,
and Example `\label{exa:counter}`, `main1.tex:672–715, 774–801`): the RLT-strengthened SDP
relaxation is tight for all symmetric submodular instances in dimension `n` if and only if
`n ≤ 3`. -/
theorem qsmbSDPTightAt_iff_le_three {n : ℕ} : QSMBSDPTightAt n ↔ n ≤ 3 := by
  constructor
  · intro htight
    by_contra hnot
    exact not_qsmbSDPTightAt_of_four_le (by omega) htight
  · exact qsmb_sdp_tight_of_le_three

end TheoremOne

end Papers.arxiv_2504_03996
