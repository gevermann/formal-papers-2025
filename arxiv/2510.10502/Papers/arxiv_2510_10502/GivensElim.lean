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

public import Papers.arxiv_2510_10502.ZeroRevealAndQR

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Backward Givens QR Inverse, Orthogonal Elimination, and Top-Left Block Peeling

This module formalizes the backward Givens QR factorization of a lower bidiagonal matrix and its
nonnegative elementary upper bidiagonal inverse product, subtraction-free left column and right
row orthogonal elimination steps on condensed bidiagonal representations `BDRep`, and single-factor
and two-factor top-left `1 × 1` block peeling identities for Rong Huang and Jungong Xue
(`arXiv:2510.10502v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.GivensQROut`, `Papers.arxiv_2510_10502.givensQRData`,
  `Papers.arxiv_2510_10502.givensQROrthogonal`, `Papers.arxiv_2510_10502.givensQRInvProd`:
  backward Givens QR recurrence, orthogonal rotation product, forward QR identity
  $L_k G = U_k$, and nonnegative elementary inverse factorization $G^T = U_k^{-1} L_k$.
* `Papers.arxiv_2510_10502.leftOrthogElimColBD`,
  `Papers.arxiv_2510_10502.rightOrthogElimRowAfterSecondBD`: subtraction-free orthogonal first
  column elimination and post-second-entry first row elimination on `BDRep` preserving
  nonnegativity, unit normalization, and reduced `{1, 0}` subdiagonal pairs.
* `Papers.arxiv_2510_10502.padOneTopLeft`, `Papers.arxiv_2510_10502.BDRep.peelTopLeft`,
  `Papers.arxiv_2510_10502.BDRep.eval_eq_padOneTopLeft_mul_elemUpp`,
  `Papers.arxiv_2510_10502.twoFactor_peelTopLeft_eval`: top-left `1 × 1` block-diagonal lift
  and single-factor and two-factor condensed bidiagonal peeling identities.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 4
  (`\label{q1}`, lines 520–536), Section 4.1 (lines 560–620), Section 4.2 (`\label{def2}`, lines
  708–739), and Algorithm 2 (`\label{a5}`, lines 795–823).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

/-! ### 1. Backward Givens QR factorization and bidiagonal inverse (`eq:q1`) -/

section GivensQR

/-- Output sequences `(z, yBar, y, c, s)` of the backward Givens QR recurrence. -/
structure GivensQROut where
  /-- Intermediate diagonal sequence $z_p$. -/
  z : ℕ → ℝ
  /-- Upper bidiagonal diagonal sequence $\bar{y}_p$. -/
  yBar : ℕ → ℝ
  /-- Negated upper bidiagonal superdiagonal sequence $y_p$ (with `(p, p + 1)` entry `-y_p`). -/
  y : ℕ → ℝ
  /-- Givens cosine sequence $c_q$ for `k + 1 ≤ q < n`. -/
  c : ℕ → ℝ
  /-- Givens sine sequence $s_q$ for `k + 1 ≤ q < n`. -/
  s : ℕ → ℝ

private noncomputable def givensQRZRev (n : ℕ) (xBar x : ℕ → ℝ) : ℕ → ℝ
  | 0 => xBar (n - 1)
  | d + 1 =>
    let q := n - 1 - d; let zq := givensQRZRev n xBar x d
    let r := Real.sqrt (zq ^ 2 + x (q - 1) ^ 2)
    (if r = 0 then 1 else zq / r) * xBar (q - 1)

/-- Backward Givens QR scalar recurrence from `n - 1` down to `k` for `bilow n k n xBar (-x)`. -/
noncomputable def givensQRData (n k : ℕ) (xBar x : ℕ → ℝ) : GivensQROut :=
  let z : ℕ → ℝ := fun p ↦ if p < n then givensQRZRev n xBar x (n - 1 - p) else 0
  let c : ℕ → ℝ := fun q ↦ if k < q ∧ q < n then
    let r := Real.sqrt (z q ^ 2 + x (q - 1) ^ 2); if r = 0 then 1 else z q / r else 1
  let s : ℕ → ℝ := fun q ↦ if k < q ∧ q < n then
    let r := Real.sqrt (z q ^ 2 + x (q - 1) ^ 2); if r = 0 then 0 else x (q - 1) / r else 0
  let yBar : ℕ → ℝ := fun p ↦ if k ≤ p ∧ p < n then
    if k < p then Real.sqrt (z p ^ 2 + x (p - 1) ^ 2) else z k else 1
  let y : ℕ → ℝ := fun p ↦ if k ≤ p ∧ p + 1 < n then s (p + 1) * xBar p else 0
  { z, yBar, y, c, s }

/-- Terminal value `z (n - 1) = xBar (n - 1)` when `0 < n`. -/
@[simp] theorem givensQRData_z_last {n : ℕ} (hn : 0 < n) (k : ℕ) (xBar x : ℕ → ℝ) :
    (givensQRData n k xBar x).z (n - 1) = xBar (n - 1) := by
  dsimp [givensQRData]; rw [ite_eq_left (by omega), Nat.sub_self]; rfl
/-- Backward recurrence step `z p = c (p + 1) * xBar p` for `k ≤ p` and `p + 1 < n`. -/
theorem givensQRData_z_step {n k p : ℕ} (hkp : k ≤ p) (hp1 : p + 1 < n) (xBar x : ℕ → ℝ) :
    (givensQRData n k xBar x).z p = (givensQRData n k xBar x).c (p + 1) * xBar p := by
  dsimp [givensQRData]
  rw [ite_eq_left (by omega), ite_eq_left ⟨by omega, hp1⟩, ite_eq_left hp1,
    show n - 1 - p = (n - 1 - (p + 1)) + 1 by omega]
  dsimp [givensQRZRev]
  simp only [show n - 1 - (n - 1 - (p + 1)) = p + 1 by omega, Nat.add_sub_cancel]
/-- Initial output diagonal value `yBar k = z k` when `k < n`. -/
@[simp] theorem givensQRData_yBar_first {n k : ℕ} (hkn : k < n) (xBar x : ℕ → ℝ) :
    (givensQRData n k xBar x).yBar k = (givensQRData n k xBar x).z k := by
  dsimp [givensQRData]; rw [ite_eq_left ⟨le_rfl, hkn⟩, ite_eq_right (lt_irrefl k)]
/-- Output diagonal formula `yBar q = √(z q ^ 2 + x (q - 1) ^ 2)` for `k < q < n`. -/
theorem givensQRData_yBar_of_gt {n k q : ℕ} (hkq : k < q) (hqn : q < n) (xBar x : ℕ → ℝ) :
    (givensQRData n k xBar x).yBar q =
      Real.sqrt ((givensQRData n k xBar x).z q ^ 2 + x (q - 1) ^ 2) := by
  dsimp [givensQRData]; rw [ite_eq_left ⟨Nat.le_of_lt hkq, hqn⟩, ite_eq_left hkq]
/-- Output superdiagonal formula `y p = s (p + 1) * xBar p` for `k ≤ p` and `p + 1 < n`. -/
theorem givensQRData_y_of_lt {n k p : ℕ} (hkp : k ≤ p) (hp1 : p + 1 < n) (xBar x : ℕ → ℝ) :
    (givensQRData n k xBar x).y p = (givensQRData n k xBar x).s (p + 1) * xBar p := by
  dsimp [givensQRData]; rw [ite_eq_left ⟨hkp, hp1⟩]
/-- Final superdiagonal entry `y (n - 1) = 0`. -/
@[simp] theorem givensQRData_y_last (n k : ℕ) (xBar x : ℕ → ℝ) :
    (givensQRData n k xBar x).y (n - 1) = 0 := by
  dsimp [givensQRData]; exact ite_eq_right (by omega)
/-- Explicit formula for the Givens cosine `(givensQRData n k xBar x).c q`. -/
theorem givensQRData_c_eq (n k q : ℕ) (xBar x : ℕ → ℝ) :
    let out := givensQRData n k xBar x
    out.c q = if k < q ∧ q < n then
      let r := Real.sqrt (out.z q ^ 2 + x (q - 1) ^ 2); if r = 0 then 1 else out.z q / r
    else 1 := by rfl

/-- Explicit formula for the Givens sine `(givensQRData n k xBar x).s q`. -/
theorem givensQRData_s_eq (n k q : ℕ) (xBar x : ℕ → ℝ) :
    let out := givensQRData n k xBar x
    out.s q = if k < q ∧ q < n then
      let r := Real.sqrt (out.z q ^ 2 + x (q - 1) ^ 2); if r = 0 then 0 else x (q - 1) / r
    else 0 := by rfl

/-- Pythagorean identity `c q ^ 2 + s q ^ 2 = 1` for all `q : ℕ`. -/
@[simp] theorem givensQRData_c_sq_add_s_sq (n k q : ℕ) (xBar x : ℕ → ℝ) :
    (givensQRData n k xBar x).c q ^ 2 + (givensQRData n k xBar x).s q ^ 2 = 1 := by
  rw [givensQRData_c_eq, givensQRData_s_eq]; by_cases hq : k < q ∧ q < n
  · rw [ite_eq_left hq, ite_eq_left hq]; dsimp only
    set zq := (givensQRData n k xBar x).z q; set r := Real.sqrt (zq ^ 2 + x (q - 1) ^ 2)
    by_cases hr : r = 0; · simp [hr]
    rw [ite_eq_right hr, ite_eq_right hr, div_pow, div_pow, ← add_div,
      ← Real.sq_sqrt (by positivity : 0 ≤ zq ^ 2 + x (q - 1) ^ 2), div_self (pow_ne_zero 2 hr)]
  · rw [ite_eq_right hq, ite_eq_right hq]; norm_num

private theorem givensQRData_step_annihilate {n k p : ℕ} (hkp : k ≤ p) (hp1 : p + 1 < n)
    (xBar x : ℕ → ℝ) :
    let out := givensQRData n k xBar x;
    -x p * out.c (p + 1) + out.z (p + 1) * out.s (p + 1) = 0 ∧
      x p * out.s (p + 1) + out.z (p + 1) * out.c (p + 1) = out.yBar (p + 1) := by
  have hq : k < p + 1 ∧ p + 1 < n := ⟨by omega, hp1⟩
  dsimp only; rw [givensQRData_yBar_of_gt hq.1 hq.2, givensQRData_c_eq, givensQRData_s_eq,
    ite_eq_left hq, ite_eq_left hq, Nat.add_sub_cancel]; dsimp only
  set zq := (givensQRData n k xBar x).z (p + 1)
  have hnn : 0 ≤ zq ^ 2 + x p ^ 2 := by positivity
  set r := Real.sqrt (zq ^ 2 + x p ^ 2)
  by_cases hr : r = 0
  · have := Real.sqrt_eq_zero'.mp hr
    have hzq0 : zq = 0 := by nlinarith [sq_nonneg zq, sq_nonneg (x p)]
    have hxp0 : x p = 0 := by nlinarith [sq_nonneg zq, sq_nonneg (x p)]
    simp [hr, hzq0, hxp0]
  · rw [ite_eq_right hr, ite_eq_right hr]; refine ⟨by ring, ?_⟩
    calc x p * (x p / r) + zq * (zq / r) = (zq ^ 2 + x p ^ 2) / r := by ring
      _ = r ^ 2 / r := by rw [Real.sq_sqrt hnn]
      _ = r := by rw [sq, mul_div_cancel_right₀ r hr]

/-- Nonnegativity preservation of `givensQRData` when `xBar` and `x` are nonnegative on `[k, n)`. -/
theorem givensQRData_nonneg {n k : ℕ} {xBar x : ℕ → ℝ}
    (hxBar : ∀ p, k ≤ p → p < n → 0 ≤ xBar p) (hx : ∀ p, k ≤ p → p + 1 < n → 0 ≤ x p) :
    let out := givensQRData n k xBar x;
    (∀ p, k ≤ p → p < n → 0 ≤ out.z p) ∧ (∀ p, k ≤ p → p < n → 0 ≤ out.yBar p) ∧
      (∀ p, k ≤ p → p + 1 < n → 0 ≤ out.y p) ∧ (∀ q, 0 ≤ out.c q) ∧ (∀ q, 0 ≤ out.s q) := by
  dsimp only; set out := givensQRData n k xBar x
  have hz_aux : ∀ d < n, k ≤ n - 1 - d → 0 ≤ out.z (n - 1 - d) := fun d ↦ by
    induction d with
    | zero =>
      intro _ hk; rw [Nat.sub_zero, givensQRData_z_last (by omega)]; exact hxBar _ hk (by omega)
    | succ d ih =>
      intro hdn hk; let p := n - 1 - (d + 1); have hp1 : p + 1 < n := by omega
      have hzq : 0 ≤ out.z (p + 1) := by
        rw [show p + 1 = n - 1 - d by omega]; exact ih (by omega) (by omega)
      have hcq : 0 ≤ out.c (p + 1) := by
        rw [givensQRData_c_eq, ite_eq_left ⟨by omega, hp1⟩]; dsimp only
        split_ifs; exacts [zero_le_one, div_nonneg hzq (Real.sqrt_nonneg _)]
      change 0 ≤ out.z p; rw [givensQRData_z_step hk hp1]
      exact mul_nonneg hcq (hxBar p hk (by omega))
  have hz : ∀ p, k ≤ p → p < n → 0 ≤ out.z p := fun p hkp hpn ↦ by
    have h := hz_aux (n - 1 - p) (by omega) (by omega)
    rwa [show n - 1 - (n - 1 - p) = p by omega] at h
  have hc : ∀ q, 0 ≤ out.c q := fun q ↦ by
    rw [givensQRData_c_eq]; split_ifs with hq
    · dsimp only; split_ifs
      exacts [zero_le_one, div_nonneg (hz q (by omega) hq.2) (Real.sqrt_nonneg _)]
    · exact zero_le_one
  have hs : ∀ q, 0 ≤ out.s q := fun q ↦ by
    rw [givensQRData_s_eq]; split_ifs with hq
    · dsimp only; split_ifs
      exacts [le_rfl, div_nonneg (hx (q - 1) (by omega) (by omega)) (Real.sqrt_nonneg _)]
    · exact le_rfl
  refine ⟨hz, fun p hkp hpn ↦ ?_, fun p hkp hp1 ↦ ?_, hc, hs⟩
  · rcases eq_or_lt_of_le hkp with rfl | hlt
    · rw [givensQRData_yBar_first hpn]; exact hz k le_rfl hpn
    · rw [givensQRData_yBar_of_gt hlt hpn]; exact Real.sqrt_nonneg _
  · rw [givensQRData_y_of_lt hkp hp1]; exact mul_nonneg (hs (p + 1)) (hxBar p hkp (by omega))

/-- Strict positivity of `out.z` and `out.yBar` on `[k, n)` when `0 < xBar p` on `[k, n)`. -/
theorem givensQRData_yBar_pos {n k : ℕ} {xBar x : ℕ → ℝ}
    (hxBar : ∀ p, k ≤ p → p < n → 0 < xBar p) :
    let out := givensQRData n k xBar x;
    (∀ p, k ≤ p → p < n → 0 < out.z p) ∧ (∀ p, k ≤ p → p < n → 0 < out.yBar p) := by
  dsimp only; set out := givensQRData n k xBar x
  have hz_aux : ∀ d < n, k ≤ n - 1 - d → 0 < out.z (n - 1 - d) := fun d ↦ by
    induction d with
    | zero =>
      intro _ hk; rw [Nat.sub_zero, givensQRData_z_last (by omega)]; exact hxBar _ hk (by omega)
    | succ d ih =>
      intro hdn hk; let p := n - 1 - (d + 1); have hp1 : p + 1 < n := by omega
      have hzq : 0 < out.z (p + 1) := by
        rw [show p + 1 = n - 1 - d by omega]; exact ih (by omega) (by omega)
      have hr : 0 < Real.sqrt (out.z (p + 1) ^ 2 + x p ^ 2) := Real.sqrt_pos_of_pos (by positivity)
      have hcq : 0 < out.c (p + 1) := by
        rw [givensQRData_c_eq, ite_eq_left ⟨by omega, hp1⟩, Nat.add_sub_cancel]
        dsimp only; rw [ite_eq_right hr.ne']; exact div_pos hzq hr
      change 0 < out.z p; rw [givensQRData_z_step hk hp1]
      exact mul_pos hcq (hxBar p hk (by omega))
  have hz : ∀ p, k ≤ p → p < n → 0 < out.z p := fun p hkp hpn ↦ by
    have h := hz_aux (n - 1 - p) (by omega) (by omega)
    rwa [show n - 1 - (n - 1 - p) = p by omega] at h
  refine ⟨hz, fun p hkp hpn ↦ ?_⟩
  rcases eq_or_lt_of_le hkp with rfl | hlt
  · rw [givensQRData_yBar_first hpn]; exact hz k le_rfl hpn
  · rw [givensQRData_yBar_of_gt hlt hpn]; have := hz p hkp hpn
    exact Real.sqrt_pos_of_pos (by positivity)

private def givensStepMat (n q : ℕ) (c s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if hq : q < n ∧ 0 < q then Matrix.givensMatrix (⟨q - 1, by omega⟩ : Fin n) ⟨q, hq.1⟩ c (-s) else 1
private theorem givensStepMat_mem_orthogonalGroup (n q : ℕ) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    givensStepMat n q c s ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  dsimp [givensStepMat]; split_ifs with hq
  · have hne : (⟨q - 1, by omega⟩ : Fin n) ≠ ⟨q, hq.1⟩ := fun e ↦ by
      have := congrArg Fin.val e; dsimp at this; omega
    exact Matrix.givensMatrix_mem_unitaryGroup hne (by simpa [Real.norm_eq_abs, sq_abs] using hcs)
  · exact Submonoid.one_mem _
private theorem mul_givensStepMat_apply {m n q : ℕ} (hq1 : 0 < q) (hqn : q < n) (c s : ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (M * givensStepMat n q c s) i j =
      if (j : ℕ) = q - 1 then M i ⟨q - 1, by omega⟩ * c + M i ⟨q, hqn⟩ * s
      else if (j : ℕ) = q then M i ⟨q - 1, by omega⟩ * (-s) + M i ⟨q, hqn⟩ * c
      else M i j := by
  let pFin : Fin n := ⟨q - 1, by omega⟩; let qFin : Fin n := ⟨q, hqn⟩
  have hpq : pFin ≠ qFin := fun e ↦ by have := congrArg Fin.val e; dsimp [pFin, qFin] at this; omega
  dsimp [givensStepMat]; rw [dite_eq_left ⟨hqn, hq1⟩, Matrix.mul_apply]
  by_cases hj1 : (j : ℕ) = q - 1
  · rw [ite_eq_left hj1, show j = pFin from Fin.ext hj1, Finset.sum_eq_add pFin qFin hpq
      (fun r _ ⟨hrp, hrq⟩ ↦ by
        rw [Matrix.givensMatrix_apply_of_ne_row hrp hrq, ite_eq_right hrp, mul_zero])
      (by simp) (by simp), Matrix.givensMatrix_apply_pp, Matrix.givensMatrix_apply_qp hpq]
    simp [pFin, qFin]
  · rw [ite_eq_right hj1]; by_cases hj2 : (j : ℕ) = q
    · rw [ite_eq_left hj2, show j = qFin from Fin.ext hj2, Finset.sum_eq_add pFin qFin hpq
        (fun r _ ⟨hrp, hrq⟩ ↦ by
          rw [Matrix.givensMatrix_apply_of_ne_row hrp hrq, ite_eq_right hrq, mul_zero])
        (by simp) (by simp), Matrix.givensMatrix_apply_pq hpq, Matrix.givensMatrix_apply_qq hpq]
      simp [pFin, qFin]
    · have hjp : j ≠ pFin := fun e ↦ hj1 (congrArg Fin.val e)
      have hjq : j ≠ qFin := fun e ↦ hj2 (congrArg Fin.val e)
      rw [ite_eq_right hj2, Finset.sum_eq_single j (fun r _ hrj ↦ by
          rw [Matrix.givensMatrix_apply_of_ne_col hjp hjq, ite_eq_right hrj, mul_zero]) (by simp),
        Matrix.givensMatrix_apply_of_ne_col hjp hjq, ite_eq_left rfl, mul_one]

/-- Orthogonal product $G = G_n G_{n - 1} \cdots G_{k + 1}$ of backward Givens rotations. -/
noncomputable def givensQROrthogonal (n k : ℕ) (xBar x : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let out := givensQRData n k xBar x
  rangeProdDesc (k + 1) n (fun q ↦ givensStepMat n q (out.c q) (out.s q))
/-- Definitional expansion of `givensQROrthogonal`. -/
theorem givensQROrthogonal_def (n k : ℕ) (xBar x : ℕ → ℝ) :
    givensQROrthogonal n k xBar x =
      let out := givensQRData n k xBar x
      rangeProdDesc (k + 1) n (fun q ↦
        if hq : q < n ∧ 0 < q then
          Matrix.givensMatrix (⟨q - 1, by omega⟩ : Fin n) ⟨q, hq.1⟩ (out.c q) (-out.s q)
        else 1) := by rfl
/-- `givensQROrthogonal n k xBar x` belongs to `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem givensQROrthogonal_mem_orthogonalGroup (n k : ℕ) (xBar x : ℕ → ℝ) :
    givensQROrthogonal n k xBar x ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [givensQROrthogonal, rangeProdDesc_def]
  exact Submonoid.list_prod_mem _ fun M hM ↦ by
    rcases List.mem_map.mp hM with ⟨t, _, rfl⟩
    exact givensStepMat_mem_orthogonalGroup n _ (givensQRData_c_sq_add_s_sq n k _ xBar x)
/-- `givensQROrthogonal n k xBar x` acts as the identity on all rows and columns `< k`. -/
theorem givensQROrthogonal_apply_of_lt (n k : ℕ) (xBar x : ℕ → ℝ) (i j : Fin n)
    (hij : (i : ℕ) < k ∨ (j : ℕ) < k) :
    givensQROrthogonal n k xBar x i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  rw [givensQROrthogonal]; set out := givensQRData n k xBar x
  have hstep : ∀ q ≥ k + 1, ∀ r c : Fin n, ((r : ℕ) < k ∨ (c : ℕ) < k) →
      givensStepMat n q (out.c q) (out.s q) r c = (1 : Matrix (Fin n) (Fin n) ℝ) r c := by
    intro q _ r c hrc; dsimp [givensStepMat]; split_ifs with hq
    · rcases hrc with hr | hc
      · rw [Matrix.givensMatrix_apply_of_ne_row
          (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
          (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega), Matrix.one_apply]
      · rw [Matrix.givensMatrix_apply_of_ne_col
          (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega)
          (fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega), Matrix.one_apply]
    · rfl
  have aux : ∀ d (r c : Fin n), ((r : ℕ) < k ∨ (c : ℕ) < k) →
      rangeProdDesc (k + 1) ((k + 1) + d) (fun q ↦ givensStepMat n q (out.c q) (out.s q)) r c =
        (1 : Matrix (Fin n) (Fin n) ℝ) r c := fun d ↦ by
    induction d with
    | zero => intro r c _; rw [Nat.add_zero, rangeProdDesc_of_le le_rfl]
    | succ d ih =>
      intro r c hrc
      rw [← Nat.add_assoc, rangeProdDesc_succ_right (Nat.le_add_right _ d), Matrix.mul_apply]
      rcases hrc with hr | hc
      · rw [Finset.sum_eq_single r (fun s _ hsr ↦ by
            rw [hstep _ (Nat.le_add_right _ d) r s (Or.inl hr),
              Matrix.one_apply_ne (Ne.symm hsr), zero_mul]) (by simp),
          hstep _ (Nat.le_add_right _ d) r r (Or.inl hr), Matrix.one_apply_eq, one_mul,
          ih r c (Or.inl hr)]
      · rw [Finset.sum_eq_single c (fun s _ hsc ↦ by
            rw [ih s c (Or.inr hc), Matrix.one_apply_ne hsc, mul_zero]) (by simp),
          ih c c (Or.inr hc), Matrix.one_apply_eq, mul_one,
          hstep _ (Nat.le_add_right _ d) r c (Or.inr hc)]
  rcases le_or_gt n (k + 1) with hnk | _
  · rw [rangeProdDesc_of_le hnk]
  · have h := aux (n - (k + 1)) i j hij; rwa [show (k + 1) + (n - (k + 1)) = n by omega] at h

private noncomputable def givensQRStage (n k m : ℕ) (xBar x : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let out := givensQRData n k xBar x
  of fun (i j : Fin n) ↦
    if (i : ℕ) = (j : ℕ) then
      if (i : ℕ) < k then 1 else if (i : ℕ) < m then xBar i
      else if (i : ℕ) = m then out.z m else out.yBar i
    else if (i : ℕ) = (j : ℕ) + 1 ∧ k ≤ (j : ℕ) ∧ (j : ℕ) < m then -x j
    else if (j : ℕ) = (i : ℕ) + 1 ∧ m ≤ (i : ℕ) then -out.y i else 0

/-- **Backward Givens QR factorization** (`eq:q1`):
`bilow n k n xBar (-x) * givensQROrthogonal n k xBar x = biupp n k n out.yBar (-out.y)`. -/
theorem bilow_mul_givensQROrthogonal (n k : ℕ) (xBar x : ℕ → ℝ) :
    let out := givensQRData n k xBar x;
    bilow n k n xBar (fun p ↦ -x p) * givensQROrthogonal n k xBar x =
      biupp n k n out.yBar (fun p ↦ -out.y p) := by
  dsimp only; set out := givensQRData n k xBar x
  rcases le_or_gt n k with hnk | hkn
  · rw [bilow_of_dim_le hnk, biupp_of_dim_le hnk, givensQROrthogonal,
      rangeProdDesc_of_le (by omega), Matrix.mul_one]
  · have hstage : ∀ d < n, k ≤ n - 1 - d →
        bilow n k n xBar (fun p ↦ -x p) *
          rangeProdDesc (n - 1 - d + 1) n (fun q ↦ givensStepMat n q (out.c q) (out.s q)) =
          givensQRStage n k (n - 1 - d) xBar x := fun d ↦ by
      induction d with
      | zero =>
        intro _ hk
        rw [Nat.sub_zero, show n - 1 + 1 = n by omega, rangeProdDesc_of_le le_rfl, Matrix.mul_one]
        ext i j; rw [bilow_apply, givensQRStage, of_apply]; have hi := i.2; have hj := j.2
        by_cases hij : (i : ℕ) = (j : ℕ)
        · rw [ite_eq_left hij, ite_eq_left hij]; by_cases hik : (i : ℕ) < k
          · rw [ite_eq_right (by omega), ite_eq_left hik]
          · rw [ite_eq_left ⟨by omega, hi⟩, ite_eq_right hik]; by_cases him : (i : ℕ) < n - 1
            · rw [ite_eq_left him]
            · have hieq : (i : ℕ) = n - 1 := by omega
              rw [ite_eq_right him, ite_eq_left hieq, hieq, givensQRData_z_last (by omega) k xBar x]
        · rw [ite_eq_right hij, ite_eq_right hij]
          by_cases hsub : (i : ℕ) = (j : ℕ) + 1 ∧ k ≤ (j : ℕ) ∧ (j : ℕ) < n - 1
          · rw [ite_eq_left ⟨hsub.1, hsub.2.1, hj⟩, ite_eq_left hsub]
          · rw [ite_eq_right (by omega), ite_eq_right hsub, ite_eq_right (by omega)]
      | succ d ih =>
        intro hdn hk; let p := n - 1 - (d + 1); have hp1 : p + 1 < n := by omega
        have ih' := ih (by omega) (by omega); rw [show n - 1 - d = p + 1 by omega] at ih'
        change bilow n k n xBar (fun p ↦ -x p) *
          rangeProdDesc (p + 1) n (fun q ↦ givensStepMat n q (out.c q) (out.s q)) =
          givensQRStage n k p xBar x
        rw [rangeProdDesc_succ_left hp1, ← Matrix.mul_assoc, ih']
        obtain ⟨hann, hdiag⟩ := givensQRData_step_annihilate hk hp1 xBar x
        have hzp := givensQRData_z_step hk hp1 xBar x
        have hyp := givensQRData_y_of_lt hk hp1 xBar x
        ext i j; rw [mul_givensStepMat_apply (by omega) hp1]
        by_cases hj1 : (j : ℕ) = p + 1 - 1
        · rw [ite_eq_left hj1]; have hjp : (j : ℕ) = p := by omega
          simp only [givensQRStage, of_apply, Nat.add_sub_cancel]
          by_cases hip : (i : ℕ) = p
          · rw [ite_eq_left hip, ite_eq_right (by omega), ite_eq_left (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              zero_mul, add_zero, hip, ite_eq_left hjp.symm, ite_eq_right (by omega),
              ite_eq_right (lt_irrefl p), ite_eq_left rfl, hzp, mul_comm]
          · by_cases hip1 : (i : ℕ) = p + 1
            · rw [ite_eq_right hip, ite_eq_left ⟨hip1, hk, Nat.lt_succ_self p⟩,
                ite_eq_left hip1, ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_left hip1, ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega)]
              exact hann
            · rw [ite_eq_right hip, ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right hip1, ite_eq_right (by omega), ite_eq_right (by omega),
                zero_mul, zero_mul, add_zero, ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega)]
        · rw [ite_eq_right hj1]; by_cases hj2 : (j : ℕ) = p + 1
          · rw [ite_eq_left hj2]; simp only [givensQRStage, of_apply, Nat.add_sub_cancel]
            by_cases hip : (i : ℕ) = p
            · rw [ite_eq_left hip, ite_eq_right (by omega), ite_eq_left (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                zero_mul, add_zero, ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_left ⟨by omega, by omega⟩, hip, hyp]; ring
            · by_cases hip1 : (i : ℕ) = p + 1
              · rw [ite_eq_right hip, ite_eq_left ⟨hip1, hk, Nat.lt_succ_self p⟩,
                  ite_eq_left hip1, ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_left hip1, ite_eq_left (hip1.trans hj2.symm), hip1,
                  ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
                linarith [hdiag]
              · rw [ite_eq_right hip, ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right hip1, ite_eq_right (by omega), ite_eq_right (by omega),
                  zero_mul, zero_mul, add_zero, ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega)]
          · rw [ite_eq_right hj2]; simp only [givensQRStage, of_apply]
            by_cases hij : (i : ℕ) = (j : ℕ)
            · rw [ite_eq_left hij, ite_eq_left hij]; split_ifs <;> first | rfl | (exfalso; omega)
            · rw [ite_eq_right hij, ite_eq_right hij]; split_ifs <;> first | rfl | (exfalso; omega)
    have hfin := hstage (n - 1 - k) (by omega) (by omega)
    rw [show n - 1 - (n - 1 - k) = k by omega] at hfin
    rw [givensQROrthogonal, hfin]; ext i j
    rw [givensQRStage, of_apply, biupp_apply]; have hi := i.2
    by_cases hij : (i : ℕ) = (j : ℕ)
    · rw [ite_eq_left hij, ite_eq_left hij]; by_cases hik : (i : ℕ) < k
      · rw [ite_eq_left hik, ite_eq_right (by omega)]
      · rw [ite_eq_right hik, ite_eq_right hik]
        by_cases hieq : (i : ℕ) = k
        · rw [ite_eq_left hieq, ite_eq_left ⟨by omega, hi⟩, hieq]
          exact (givensQRData_yBar_first hkn xBar x).symm
        · rw [ite_eq_right hieq, ite_eq_left ⟨by omega, hi⟩]
    · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right (by omega)]
      by_cases hsup : (j : ℕ) = (i : ℕ) + 1 ∧ k ≤ (i : ℕ)
      · rw [ite_eq_left hsup, ite_eq_left ⟨hsup.1, hsup.2, hi⟩]
      · rw [ite_eq_right hsup, ite_eq_right (by omega)]

/-- Nonnegative ascending elementary upper bidiagonal inverse product
$U_k^{-1} = \prod_{p = k}^{n - 1} U_{p+1:p+1}(1 / \bar{y}_p, y_p / \bar{y}_p)$ (`eq:q1`). -/
noncomputable def givensQRInvProd (n k : ℕ) (xBar x : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let out := givensQRData n k xBar x
  rangeProdAsc k n (fun p ↦ elemUpp n p (1 / out.yBar p) (out.y p / out.yBar p))
/-- Definitional expansion of `givensQRInvProd`. -/
theorem givensQRInvProd_def (n k : ℕ) (xBar x : ℕ → ℝ) :
    givensQRInvProd n k xBar x =
      let out := givensQRData n k xBar x
      rangeProdAsc k n (fun p ↦ elemUpp n p (1 / out.yBar p) (out.y p / out.yBar p)) := by rfl

private theorem elemUpp_mul_apply_any {n q : ℕ} (p : ℕ) {R : Type*} [NonAssocSemiring R]
    (u v : R) (M : Matrix (Fin n) (Fin q) R) (i : Fin n) (j : Fin q) :
    (elemUpp n p u v * M) i j =
      if (i : ℕ) = p then u * M i j + (if hp1 : p + 1 < n then v * M ⟨p + 1, hp1⟩ j else 0)
      else M i j := by
  rw [elemUpp_def, biupp_mul_apply]; by_cases hip : (i : ℕ) = p
  · rw [ite_eq_left hip, ite_eq_left ⟨by omega, by omega⟩]; by_cases hi1 : (i : ℕ) + 1 < n
    · have hp1 : p + 1 < n := hip ▸ hi1
      rw [dite_eq_left hi1, dite_eq_left hp1, ite_eq_left ⟨by omega, by omega⟩,
        show (⟨(i : ℕ) + 1, hi1⟩ : Fin n) = ⟨p + 1, hp1⟩ from Fin.ext (by dsimp; omega)]
    · rw [dite_eq_right hi1, dite_eq_right (by omega), add_zero]
  · rw [ite_eq_right hip, ite_eq_right (by omega), one_mul]; by_cases hi1 : (i : ℕ) + 1 < n
    · rw [dite_eq_left hi1, ite_eq_right (by omega), zero_mul, add_zero]
    · rw [dite_eq_right hi1, add_zero]

private theorem elemUpp_mul_elemUpp (n p : ℕ) {R : Type*} [NonAssocSemiring R]
    (u₁ v₁ u₂ v₂ : R) :
    elemUpp n p u₁ v₁ * elemUpp n p u₂ v₂ = elemUpp n p (u₁ * u₂) (u₁ * v₂ + v₁) := by
  ext i j; rw [elemUpp_mul_apply_any]; simp only [elemUpp_def, biupp_apply]
  by_cases hip : (i : ℕ) = p
  · rw [ite_eq_left hip]; by_cases hp1 : p + 1 < n
    · rw [dite_eq_left hp1]; by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [ite_eq_left hij, ite_eq_left hij, ite_eq_left ⟨by omega, by omega⟩,
          ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, add_zero,
          ite_eq_left ⟨by omega, by omega⟩]
      · rw [ite_eq_right hij, ite_eq_right hij]; by_cases hsup : (j : ℕ) = (i : ℕ) + 1
        · rw [ite_eq_left ⟨hsup, by omega, by omega⟩, ite_eq_left (by omega),
            ite_eq_right (by omega), mul_one, ite_eq_left ⟨hsup, by omega, by omega⟩]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            mul_zero, mul_zero, add_zero, ite_eq_right (by omega)]
    · rw [dite_eq_right hp1, add_zero]; by_cases hij : (i : ℕ) = (j : ℕ)
      · rw [ite_eq_left hij, ite_eq_left hij, ite_eq_left ⟨by omega, by omega⟩,
          ite_eq_left ⟨by omega, by omega⟩]
      · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right (by have := j.2; omega),
          ite_eq_right (by have := j.2; omega), mul_zero]
  · rw [ite_eq_right hip]; split_ifs <;> first | rfl | (exfalso; omega)

@[simp] private theorem elemUpp_one_zero (n p : ℕ) (R : Type*) [Zero R] [One R] :
    elemUpp n p (1 : R) 0 = 1 := by
  ext i j; rw [elemUpp_def, biupp_apply, Matrix.one_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rw [ite_eq_left hij, ite_eq_left (Fin.ext hij)]; split_ifs <;> rfl
  · rw [ite_eq_right hij, ite_eq_right (fun e ↦ hij (congrArg Fin.val e))]; split_ifs <;> rfl

private theorem elemUpp_mul_elemUpp_inv {n p : ℕ} {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    elemUpp n p a (-b) * elemUpp n p (1 / a) (b / a) = 1 ∧
      elemUpp n p (1 / a) (b / a) * elemUpp n p a (-b) = 1 :=
  ⟨by rw [elemUpp_mul_elemUpp, mul_one_div_cancel ha, mul_div_cancel₀ _ ha, add_neg_cancel,
        elemUpp_one_zero],
   by rw [elemUpp_mul_elemUpp, one_div_mul_cancel ha, show 1 / a * -b + b / a = 0 by ring,
        elemUpp_one_zero]⟩

/-- Right inverse identity `biupp n k n out.yBar (-out.y) * givensQRInvProd n k xBar x = 1`. -/
theorem biupp_mul_givensQRInvProd {n k : ℕ} {xBar x : ℕ → ℝ}
    (hy : ∀ p, k ≤ p → p < n → (givensQRData n k xBar x).yBar p ≠ 0) :
    let out := givensQRData n k xBar x;
    biupp n k n out.yBar (fun p ↦ -out.y p) * givensQRInvProd n k xBar x = 1 := by
  dsimp only; set out := givensQRData n k xBar x; rw [biupp_eq_rangeProdDesc, givensQRInvProd]
  have aux : ∀ c d, k ≤ c → c + d ≤ n →
      rangeProdDesc c (c + d) (fun p ↦ elemUpp n p (out.yBar p) (-out.y p)) *
        rangeProdAsc c (c + d) (fun p ↦ elemUpp n p (1 / out.yBar p) (out.y p / out.yBar p)) = 1 :=
    fun c d ↦ by
      induction d generalizing c with
      | zero => intro _ _; simp
      | succ d ih =>
        intro hkc hcdn
        rw [rangeProdDesc_succ_left (by omega : c < c + (d + 1)),
          rangeProdAsc_succ_left (by omega : c < c + (d + 1)), Matrix.mul_assoc,
          ← Matrix.mul_assoc (elemUpp n c (out.yBar c) (-out.y c)),
          (elemUpp_mul_elemUpp_inv (hy c hkc (by omega)) (out.y c)).1,
          Matrix.one_mul, show c + (d + 1) = (c + 1) + d by omega]
        exact ih (c + 1) (by omega) (by omega)
  rcases le_or_gt n k with hnk | _
  · simp [hnk]
  · have h := aux k (n - k) le_rfl (by omega); rwa [show k + (n - k) = n by omega] at h

/-- Left inverse identity `givensQRInvProd n k xBar x * biupp n k n out.yBar (-out.y) = 1`. -/
theorem givensQRInvProd_mul_biupp {n k : ℕ} {xBar x : ℕ → ℝ}
    (hy : ∀ p, k ≤ p → p < n → (givensQRData n k xBar x).yBar p ≠ 0) :
    let out := givensQRData n k xBar x;
    givensQRInvProd n k xBar x * biupp n k n out.yBar (fun p ↦ -out.y p) = 1 := by
  dsimp only; set out := givensQRData n k xBar x; rw [biupp_eq_rangeProdDesc, givensQRInvProd]
  have aux : ∀ d, k + d ≤ n →
      rangeProdAsc k (k + d) (fun p ↦ elemUpp n p (1 / out.yBar p) (out.y p / out.yBar p)) *
        rangeProdDesc k (k + d) (fun p ↦ elemUpp n p (out.yBar p) (-out.y p)) = 1 := fun d ↦ by
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hdn
      rw [← Nat.add_assoc, rangeProdAsc_succ_right (Nat.le_add_right k d),
        rangeProdDesc_succ_right (Nat.le_add_right k d), Matrix.mul_assoc,
        ← Matrix.mul_assoc (elemUpp n (k + d) _ _),
        (elemUpp_mul_elemUpp_inv (hy (k + d) (Nat.le_add_right k d) (by omega)) _).2,
        Matrix.one_mul]
      exact ih (by omega)
  rcases le_or_gt n k with hnk | _
  · simp [hnk]
  · have h := aux (n - k) (by omega); rwa [show k + (n - k) = n by omega] at h

/-- **Transpose Givens QR identity** (`eq:q1`):
`(givensQROrthogonal n k xBar x)ᵀ = givensQRInvProd n k xBar x * bilow n k n xBar (-x)`. -/
theorem transpose_givensQROrthogonal_eq {n k : ℕ} {xBar x : ℕ → ℝ}
    (hy : ∀ p, k ≤ p → p < n → (givensQRData n k xBar x).yBar p ≠ 0) :
    (givensQROrthogonal n k xBar x)ᵀ =
      givensQRInvProd n k xBar x * bilow n k n xBar (fun p ↦ -x p) := by
  have hG := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp
    (givensQROrthogonal_mem_orthogonalGroup n k xBar x)
  calc (givensQROrthogonal n k xBar x)ᵀ
      = (givensQRInvProd n k xBar x *
          biupp n k n (givensQRData n k xBar x).yBar (fun p ↦ -(givensQRData n k xBar x).y p)) *
          (givensQROrthogonal n k xBar x)ᵀ := by rw [givensQRInvProd_mul_biupp hy, Matrix.one_mul]
    _ = givensQRInvProd n k xBar x * (bilow n k n xBar (fun p ↦ -x p) *
          (givensQROrthogonal n k xBar x * (givensQROrthogonal n k xBar x)ᵀ)) := by
        rw [← bilow_mul_givensQROrthogonal n k xBar x]; simp only [Matrix.mul_assoc]
    _ = givensQRInvProd n k xBar x * bilow n k n xBar (fun p ↦ -x p) := by rw [hG, Matrix.mul_one]

/-- **Bidiagonal inverse factorization** (`eq:q1`, right inverse):
`L_k * (givensQROrthogonal n k xBar x * givensQRInvProd n k xBar x) = 1`. -/
theorem bilow_mul_givensQROrthogonal_mul_invProd {n k : ℕ} {xBar x : ℕ → ℝ}
    (hy : ∀ p, k ≤ p → p < n → (givensQRData n k xBar x).yBar p ≠ 0) :
    bilow n k n xBar (fun p ↦ -x p) *
      (givensQROrthogonal n k xBar x * givensQRInvProd n k xBar x) = 1 := by
  rw [← Matrix.mul_assoc, bilow_mul_givensQROrthogonal, biupp_mul_givensQRInvProd hy]

/-- **Bidiagonal inverse factorization** (`eq:q1`, left inverse):
`(givensQROrthogonal n k xBar x * givensQRInvProd n k xBar x) * L_k = 1`. -/
theorem givensQROrthogonal_mul_invProd_mul_bilow {n k : ℕ} {xBar x : ℕ → ℝ}
    (hy : ∀ p, k ≤ p → p < n → (givensQRData n k xBar x).yBar p ≠ 0) :
    (givensQROrthogonal n k xBar x * givensQRInvProd n k xBar x) *
      bilow n k n xBar (fun p ↦ -x p) = 1 := by
  rw [Matrix.mul_assoc, ← transpose_givensQROrthogonal_eq hy]
  exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp
    (givensQROrthogonal_mem_orthogonalGroup n k xBar x)

end GivensQR

/-! ### 2. Subtraction-free orthogonal column and row elimination on `BDRep` -/

section OrthogElimBD

private def foldLeftElemUppProdAsc {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (c : ℕ) (u v : ℕ → R) : ℕ → BDRep n m R → BDRep n m R
  | 0, B => B
  | d + 1, B =>
    let p := c - (d + 1); leftMulElemUppBD p (u p) (v p) (foldLeftElemUppProdAsc c u v d B)
private theorem foldLeftElemUppProdAsc_unit {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (c : ℕ) (u v : ℕ → R) : ∀ d {B : BDRep n m R}, B.IsUnitNormalized →
      (foldLeftElemUppProdAsc c u v d B).IsUnitNormalized
  | 0, _, hB => hB
  | d + 1, _, hB =>
    leftMulElemUppBD_isUnitNormalized _ _ _ (foldLeftElemUppProdAsc_unit c u v d hB)
private theorem foldLeftElemUppProdAsc_firstCol {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (c : ℕ) (u v : ℕ → R) : ∀ d {B : BDRep n m R}, B.HasZeroFirstColSubdiag →
      (foldLeftElemUppProdAsc c u v d B).HasZeroFirstColSubdiag
  | 0, _, hcol => hcol
  | d + 1, _, hcol =>
    BDRep.hasZeroFirstColSubdiag_def _ |>.mpr fun i j hj hi ↦
      leftMulElemUppBD_firstCol_subdiag _ _ _
        ((BDRep.hasZeroFirstColSubdiag_def _).mp (foldLeftElemUppProdAsc_firstCol c u v d hcol))
        i j hj hi
private theorem foldLeftElemUppProdAsc_row_lt {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (c : ℕ) (u v : ℕ → R) : ∀ d (B : BDRep n m R) (i : Fin n), (i : ℕ) < c - d → ∀ (j : Fin m),
      (foldLeftElemUppProdAsc c u v d B).gBar i j = B.gBar i j ∧
        (foldLeftElemUppProdAsc c u v d B).g i j = B.g i j
  | 0, _, _, _, _ => ⟨rfl, rfl⟩
  | d + 1, B, i, hi, j => by
    obtain ⟨h1, h2⟩ := leftMulElemUppBD_row_eq_of_lt (c - (d + 1)) (u (c - (d + 1)))
      (v (c - (d + 1))) (foldLeftElemUppProdAsc c u v d B) hi j
    obtain ⟨ih1, ih2⟩ := foldLeftElemUppProdAsc_row_lt c u v d B i (by omega) j
    exact ⟨h1.trans ih1, h2.trans ih2⟩
private theorem foldLeftElemUppProdAsc_spec {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (c : ℕ) {u v : ℕ → R} {B : BDRep n m R} (hB : B.IsNonneg) :
    ∀ d ≤ c, (∀ p, c - d ≤ p → p < c → 0 ≤ u p) → (∀ p, c - d ≤ p → p < c → 0 ≤ v p) →
      (foldLeftElemUppProdAsc c u v d B).IsNonneg ∧
        (foldLeftElemUppProdAsc c u v d B).eval =
          rangeProdAsc (c - d) c (fun p ↦ elemUpp n p (u p) (v p)) * B.eval
  | 0, _, _, _ => ⟨hB, by simp [foldLeftElemUppProdAsc]⟩
  | d + 1, hdc, hu, hv => by
    obtain ⟨hd_nn, hd_ev⟩ := foldLeftElemUppProdAsc_spec c hB d (by omega)
      (fun p _ h2 ↦ hu p (by omega) h2) (fun p _ h2 ↦ hv p (by omega) h2)
    have hup := hu (c - (d + 1)) le_rfl (by omega); have hvp := hv (c - (d + 1)) le_rfl (by omega)
    refine ⟨leftMulElemUppBD_isNonneg _ hup hvp hd_nn, ?_⟩; dsimp [foldLeftElemUppProdAsc]
    rw [leftMulElemUppBD_eval _ hup hvp hd_nn, hd_ev,
      rangeProdAsc_succ_left (by omega : c - (d + 1) < c),
      show c - (d + 1) + 1 = c - d by omega, Matrix.mul_assoc]
private theorem bilow_one_sub_one_eq (n k : ℕ) {R : Type*} [Zero R] [One R] (f : ℕ → R) :
    bilow n k (n - 1) (fun _ ↦ 1) f = bilow n k n (fun _ ↦ 1) f := by
  ext i j; rw [bilow_apply, bilow_apply]; have := i.2
  split_ifs <;> first | rfl | (exfalso; omega)
private theorem givensQRData_one_inv_pos_nonneg {n k : ℕ} {x : ℕ → ℝ}
    (hx : ∀ p, k ≤ p → p + 1 < n → 0 ≤ x p) :
    let out := givensQRData n k (fun _ ↦ 1) x;
    (∀ p, k ≤ p → p < n → 0 < out.yBar p) ∧ (∀ p, k ≤ p → p < n → 0 ≤ 1 / out.yBar p) ∧
      (∀ p, k ≤ p → p < n → 0 ≤ out.y p / out.yBar p) := by
  obtain ⟨_, hyBar, hy, _, _⟩ := givensQRData_nonneg (n := n) (k := k)
    (fun _ _ _ ↦ zero_le_one) hx
  refine ⟨(givensQRData_yBar_pos (n := n) (k := k) (x := x) (fun _ _ _ ↦ zero_lt_one)).2,
    fun p hkp hpn ↦ div_nonneg zero_le_one (hyBar p hkp hpn), fun p hkp hpn ↦ ?_⟩
  rcases lt_or_ge (p + 1) n with hp1 | _
  · exact div_nonneg (hy p hkp hp1) (hyBar p hkp hpn)
  · rw [show p = n - 1 by omega, givensQRData_y_last, zero_div]

/-- **Subtraction-free left orthogonal first-column elimination** (`eq:def2`): computes an
orthogonal matrix `G` and condensed representation `B'` with `B'.eval = Gᵀ * B.eval` and
`B'.HasZeroFirstColSubdiag`. -/
noncomputable def leftOrthogElimColBD {n m : ℕ} (B : BDRep n m ℝ) :
    Matrix (Fin n) (Fin n) ℝ × BDRep n m ℝ :=
  if hm : 0 < m then
    let x : ℕ → ℝ := fun p ↦ if hp : p + 1 < n then B.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0
    let out := givensQRData n 0 (fun _ ↦ 1) x
    (givensQROrthogonal n 0 (fun _ ↦ 1) x,
     foldLeftElemUppProdAsc n (fun p ↦ 1 / out.yBar p) (fun p ↦ out.y p / out.yBar p)
       n B.zeroFirstCol)
  else (1, B)
/-- Orthogonality of `(leftOrthogElimColBD B).1`. -/
theorem leftOrthogElimColBD_fst_mem_orthogonalGroup {n m : ℕ} (B : BDRep n m ℝ) :
    (leftOrthogElimColBD B).1 ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  unfold leftOrthogElimColBD; split_ifs
  exacts [givensQROrthogonal_mem_orthogonalGroup n 0 _ _, Submonoid.one_mem _]
/-- Unit-normalization preservation of `leftOrthogElimColBD`. -/
theorem leftOrthogElimColBD_snd_isUnitNormalized {n m : ℕ} {B : BDRep n m ℝ}
    (hB : B.IsUnitNormalized) : (leftOrthogElimColBD B).2.IsUnitNormalized := by
  unfold leftOrthogElimColBD; split_ifs
  exacts [foldLeftElemUppProdAsc_unit n _ _ n (B.zeroFirstCol_isUnitNormalized hB), hB]
/-- Nonnegativity preservation of `leftOrthogElimColBD`. -/
theorem leftOrthogElimColBD_snd_isNonneg {n m : ℕ} {B : BDRep n m ℝ} (hB : B.IsNonneg) :
    (leftOrthogElimColBD B).2.IsNonneg := by
  unfold leftOrthogElimColBD; split_ifs with hm
  · obtain ⟨_, hu, hv⟩ := givensQRData_one_inv_pos_nonneg (n := n) (k := 0)
      (x := fun p ↦ if hp : p + 1 < n then B.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0)
      (fun p _ hp1 ↦ by simp only [dite_eq_left hp1]; exact hB.2 _ _)
    exact (foldLeftElemUppProdAsc_spec n (B.zeroFirstCol_isNonneg hB) n le_rfl
      (fun p _ hpn ↦ hu p (Nat.zero_le p) hpn) (fun p _ hpn ↦ hv p (Nat.zero_le p) hpn)).1
  · exact hB
/-- Reduced `{1, 0}` first-column subdiagonal property of `(leftOrthogElimColBD B).2`. -/
theorem leftOrthogElimColBD_snd_hasZeroFirstColSubdiag {n m : ℕ} {B : BDRep n m ℝ}
    (hbar : B.HasUnitFirstColBar) : (leftOrthogElimColBD B).2.HasZeroFirstColSubdiag := by
  unfold leftOrthogElimColBD; split_ifs with hm
  · exact foldLeftElemUppProdAsc_firstCol n _ _ n (B.zeroFirstCol_hasZeroFirstColSubdiag hbar)
  · rw [BDRep.hasZeroFirstColSubdiag_def]; intro _ j
    have hm0 : m = 0 := by omega
    subst hm0; exact Fin.elim0 j
/-- Matrix evaluation identity
`(leftOrthogElimColBD B).2.eval = (leftOrthogElimColBD B).1ᵀ * B.eval`. -/
theorem leftOrthogElimColBD_snd_eval {n m : ℕ} {B : BDRep n m ℝ} (hB : B.IsNonneg)
    (hbar : B.HasUnitFirstColBar) :
    (leftOrthogElimColBD B).2.eval = (leftOrthogElimColBD B).1ᵀ * B.eval := by
  unfold leftOrthogElimColBD; split_ifs with hm
  · let x : ℕ → ℝ := fun p ↦ if hp : p + 1 < n then B.g ⟨p + 1, hp⟩ ⟨0, hm⟩ else 0
    obtain ⟨hy_pos, hu, hv⟩ := givensQRData_one_inv_pos_nonneg (n := n) (k := 0) (x := x)
      (fun p _ hp1 ↦ by simp only [x, dite_eq_left hp1]; exact hB.2 _ _)
    have hspec := (foldLeftElemUppProdAsc_spec n (B.zeroFirstCol_isNonneg hB) n le_rfl
      (fun p _ hpn ↦ hu p (Nat.zero_le p) hpn) (fun p _ hpn ↦ hv p (Nat.zero_le p) hpn)).2
    rw [Nat.sub_self] at hspec
    have helim : elimFirstColFactor B = bilow n 0 n (fun _ ↦ 1) (fun p ↦ -x p) := by
      rw [elimFirstColFactor_def, dite_eq_left hm, bilow_one_sub_one_eq]
      refine bilow_congr_active (fun _ _ ↦ rfl) (fun p _ ↦ ?_)
      by_cases hp : p < n
      · rw [ite_eq_left ⟨Nat.zero_le p, hp⟩, ite_eq_left ⟨Nat.zero_le p, hp⟩]
        dsimp [x]; rw [dite_eq_left ‹p + 1 < n›, dite_eq_left ‹p + 1 < n›]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    dsimp only; rw [hspec, ← givensQRInvProd_def, B.zeroFirstCol_eval hbar, helim,
      ← Matrix.mul_assoc,
      ← transpose_givensQROrthogonal_eq (fun p hp0 hpn ↦ (hy_pos p hp0 hpn).ne')]
  · rw [transpose_one, Matrix.one_mul]

private theorem elemLow_mul_apply_any {n q : ℕ} (p : ℕ) {R : Type*} [NonAssocSemiring R]
    (u v : R) (M : Matrix (Fin n) (Fin q) R) (i : Fin n) (j : Fin q) :
    (elemLow n p u v * M) i j =
      if (i : ℕ) = p then u * M i j
      else if hp : (i : ℕ) = p + 1 then M i j + v * M ⟨p, by have := i.2; omega⟩ j else M i j := by
  rw [elemLow_def, bilow_mul_apply]; by_cases hip : (i : ℕ) = p
  · rw [ite_eq_left hip, ite_eq_left ⟨by omega, by omega⟩]; by_cases h0 : 0 < (i : ℕ)
    · rw [dite_eq_left h0, ite_eq_right (by omega), zero_mul, add_zero]
    · rw [dite_eq_right h0, add_zero]
  · rw [ite_eq_right hip]; by_cases hip1 : (i : ℕ) = p + 1
    · rw [dite_eq_left hip1, ite_eq_right (by omega), one_mul, dite_eq_left (by omega),
        ite_eq_left ⟨by omega, by omega⟩,
        show (⟨(i : ℕ) - 1, _⟩ : Fin n) = ⟨p, by have := i.2; omega⟩ from Fin.ext (by dsimp; omega)]
    · rw [dite_eq_right hip1, ite_eq_right (by omega), one_mul]; by_cases h0 : 0 < (i : ℕ)
      · rw [dite_eq_left h0, ite_eq_right (by omega), zero_mul, add_zero]
      · rw [dite_eq_right h0, add_zero]

private theorem elemUpp_zero_mul_elemLow_comm {m p : ℕ} (hp : 1 ≤ p) {R : Type*} [CommSemiring R]
    (g u v : R) :
    elemUpp m 0 1 g * elemLow m p u v =
      elemLow m p u v * elemUpp m 0 1 (if p = 1 then g * u else g) := by
  let w := if p = 1 then g * u else g
  have hrhs : elemLow m p u v * elemUpp m 0 1 w = (elemLow m 0 1 w * (elemLow m p u v)ᵀ)ᵀ := by
    rw [Matrix.transpose_mul, transpose_transpose, transpose_elemLow]
  change elemUpp m 0 1 g * elemLow m p u v = elemLow m p u v * elemUpp m 0 1 w
  rw [hrhs]; ext i j
  rw [elemUpp_mul_apply_any, transpose_apply, elemLow_mul_apply_any]
  simp only [transpose_apply, elemLow_def, bilow_apply, w]; have := i.2; have := j.2
  split_ifs <;> first | rfl | (exfalso; dsimp at *; omega) |
    simp [mul_zero, mul_one, one_mul, add_zero, zero_add]

private theorem elemUpp_zero_mul_rangeProdDesc_elemLow {m : ℕ} (hm : 2 ≤ m) {R : Type*}
    [CommSemiring R] (g : R) (u v : ℕ → R) :
    elemUpp m 0 1 g * rangeProdDesc 1 m (fun p ↦ elemLow m p (u p) (v p)) =
      rangeProdDesc 1 m (fun p ↦ elemLow m p (u p) (v p)) * elemUpp m 0 1 (g * u 1) := by
  have hge2 : ∀ d, elemUpp m 0 1 g * rangeProdDesc 2 (2 + d) (fun p ↦ elemLow m p (u p) (v p)) =
      rangeProdDesc 2 (2 + d) (fun p ↦ elemLow m p (u p) (v p)) * elemUpp m 0 1 g := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, rangeProdDesc_succ_right (Nat.le_add_right 2 d), ← Matrix.mul_assoc,
        elemUpp_zero_mul_elemLow_comm (by omega), ite_eq_right (by omega), Matrix.mul_assoc, ih,
        Matrix.mul_assoc]
  have h2m := hge2 (m - 2); rw [show 2 + (m - 2) = m by omega] at h2m
  rw [rangeProdDesc_succ_left (by omega : 1 < m), ← Matrix.mul_assoc, h2m, Matrix.mul_assoc,
    elemUpp_zero_mul_elemLow_comm le_rfl, ite_eq_left rfl, ← Matrix.mul_assoc]

private theorem eval_eq_zeroFirstRowFrom_one_mul_elemUpp {n m : ℕ} (hn : 0 < n) {R : Type*}
    [CommRing R] {M : BDRep n m R} (hbar1 : M.HasUnitFirstRowBarFrom 1)
    (h2 : M.HasZeroFirstRowSuperdiagFrom 2) :
    M.eval = (M.zeroFirstRowFrom 1).eval *
      elemUpp m 0 1 (if hm : 1 < m then M.g ⟨0, hn⟩ ⟨1, hm⟩ else 0) := by
  by_cases hm : 1 < m
  · rw [dite_eq_left hm]
    have hinv : elimFirstRowInvFactorFrom 1 M = elemUpp m 0 1 (M.g ⟨0, hn⟩ ⟨1, hm⟩) := by
      rw [BDRep.hasZeroFirstRowSuperdiagFrom_def] at h2
      rw [elimFirstRowInvFactorFrom_def, dite_eq_left hn, Nat.sub_self,
        rangeProdAsc_succ_left (by omega : 0 < m - 1)]
      have hrest : rangeProdAsc 1 (m - 1)
          (fun q ↦ elemUpp m q 1 (if hq : q + 1 < m then M.g ⟨0, hn⟩ ⟨q + 1, hq⟩ else 0)) = 1 := by
        rw [rangeProdAsc_congr (g := fun _ ↦ 1) fun q hq1 _ ↦ by
          split_ifs with hq
          · rw [(h2 ⟨0, hn⟩ ⟨q + 1, hq⟩ rfl (show 2 ≤ q + 1 by omega)).2, elemUpp_one_zero]
          · exact elemUpp_one_zero m q R]
        exact rangeProdAsc_one 1 (m - 1)
      rw [hrest, Matrix.mul_one, dite_eq_left hm]
    calc M.eval = M.eval * (elimFirstRowFactorFrom 1 M * elimFirstRowInvFactorFrom 1 M) := by
          rw [elimFirstRowFactorFrom_mul_inv, Matrix.mul_one]
      _ = (M.zeroFirstRowFrom 1).eval * elemUpp m 0 1 (M.g ⟨0, hn⟩ ⟨1, hm⟩) := by
          rw [← Matrix.mul_assoc, ← M.zeroFirstRowFrom_eval le_rfl hbar1, hinv]
  · rw [dite_eq_right hm, elemUpp_one_zero, Matrix.mul_one]
    congr 1; symm; ext i j; · simp
    rw [BDRep.zeroFirstRowFrom_g, ite_eq_right (by have := j.2; omega)]

/-- **Subtraction-free right orthogonal post-second-entry row elimination** (`eq:def3`): zeroes
`B.g 0 j` for `2 ≤ j < m` via an orthogonal `V` fixing index `0`, preserving
`HasZeroFirstColSubdiag` and `B.g 0 0`. -/
noncomputable def rightOrthogElimRowAfterSecondBD {n m : ℕ} (B : BDRep n m ℝ) :
    BDRep n m ℝ × Matrix (Fin m) (Fin m) ℝ :=
  if hnm : 0 < n ∧ 2 ≤ m then
    let x : ℕ → ℝ := fun q ↦ if hq : q + 1 < m then B.g ⟨0, hnm.1⟩ ⟨q + 1, hq⟩ else 0
    let out := givensQRData m 1 (fun _ ↦ 1) x
    let B_mid := (foldLeftElemUppProdAsc m (fun p ↦ 1 / out.yBar p)
      (fun p ↦ out.y p / out.yBar p) (m - 1) (B.zeroFirstRowFrom 1).transpose).transpose
    ({ gBar := B_mid.gBar
       g := of fun (i : Fin n) (j : Fin m) ↦
         if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then B.g i j * (1 / out.yBar 1) else B_mid.g i j },
     givensQROrthogonal m 1 (fun _ ↦ 1) x)
  else (B, 1)
/-- Orthogonality of `(rightOrthogElimRowAfterSecondBD B).2`. -/
theorem rightOrthogElimRowAfterSecondBD_snd_mem_orthogonalGroup {n m : ℕ} (B : BDRep n m ℝ) :
    (rightOrthogElimRowAfterSecondBD B).2 ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  unfold rightOrthogElimRowAfterSecondBD; split_ifs
  exacts [givensQROrthogonal_mem_orthogonalGroup m 1 _ _, Submonoid.one_mem _]
/-- Row `0` and column `0` of `(rightOrthogElimRowAfterSecondBD B).2` coincide with `1`. -/
theorem rightOrthogElimRowAfterSecondBD_snd_firstRowCol {n m : ℕ} (B : BDRep n m ℝ)
    (i j : Fin m) (hij : (i : ℕ) = 0 ∨ (j : ℕ) = 0) :
    (rightOrthogElimRowAfterSecondBD B).2 i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
  unfold rightOrthogElimRowAfterSecondBD; split_ifs
  · exact givensQROrthogonal_apply_of_lt m 1 _ _ i j
      (hij.imp (fun h ↦ by omega) (fun h ↦ by omega))
  · rfl
/-- Unit-normalization preservation of `rightOrthogElimRowAfterSecondBD`. -/
theorem rightOrthogElimRowAfterSecondBD_fst_isUnitNormalized {n m : ℕ} {B : BDRep n m ℝ}
    (hB : B.IsUnitNormalized) : (rightOrthogElimRowAfterSecondBD B).1.IsUnitNormalized := by
  unfold rightOrthogElimRowAfterSecondBD; split_ifs
  · exact BDRep.isUnitNormalized_transpose_iff.mpr
      (foldLeftElemUppProdAsc_unit m _ _ (m - 1)
        (BDRep.isUnitNormalized_transpose_iff.mpr (B.zeroFirstRowFrom_isUnitNormalized 1 hB)))
  · exact hB
/-- Nonnegativity preservation of `rightOrthogElimRowAfterSecondBD`. -/
theorem rightOrthogElimRowAfterSecondBD_fst_isNonneg {n m : ℕ} {B : BDRep n m ℝ}
    (hB : B.IsNonneg) : (rightOrthogElimRowAfterSecondBD B).1.IsNonneg := by
  unfold rightOrthogElimRowAfterSecondBD; split_ifs with hnm
  · obtain ⟨_, hu, hv⟩ := givensQRData_one_inv_pos_nonneg (n := m) (k := 1)
      (x := fun q ↦ if hq : q + 1 < m then B.g ⟨0, hnm.1⟩ ⟨q + 1, hq⟩ else 0)
      (fun q _ hq1 ↦ by simp only [dite_eq_left hq1]; exact hB.2 _ _)
    have hmid : ((foldLeftElemUppProdAsc m _ _ (m - 1)
        (B.zeroFirstRowFrom 1).transpose).transpose).IsNonneg :=
      BDRep.isNonneg_transpose_iff.mpr (foldLeftElemUppProdAsc_spec m
        (BDRep.isNonneg_transpose_iff.mpr (B.zeroFirstRowFrom_isNonneg 1 hB))
        (m - 1) (Nat.sub_le m 1)
        (fun p _ hpm ↦ hu p (by omega) hpm) (fun p _ hpm ↦ hv p (by omega) hpm)).1
    refine ⟨hmid.1, fun i j ↦ ?_⟩; dsimp only [of_apply]; split_ifs
    · exact mul_nonneg (hB.2 i j) (hu 1 le_rfl (by omega))
    · exact hmid.2 i j
  · exact hB
/-- `(rightOrthogElimRowAfterSecondBD B).1` leaves column `0` completely unchanged. -/
theorem rightOrthogElimRowAfterSecondBD_fst_firstCol_eq {n m : ℕ} (B : BDRep n m ℝ)
    (i : Fin n) (j : Fin m) (hj : (j : ℕ) = 0) :
    (rightOrthogElimRowAfterSecondBD B).1.gBar i j = B.gBar i j ∧
      (rightOrthogElimRowAfterSecondBD B).1.g i j = B.g i j := by
  unfold rightOrthogElimRowAfterSecondBD; split_ifs with hnm
  · let x : ℕ → ℝ := fun q ↦ if hq : q + 1 < m then B.g ⟨0, hnm.1⟩ ⟨q + 1, hq⟩ else 0
    let out := givensQRData m 1 (fun _ ↦ 1) x
    obtain ⟨h1, h2⟩ := foldLeftElemUppProdAsc_row_lt m (fun p ↦ 1 / out.yBar p)
      (fun p ↦ out.y p / out.yBar p) (m - 1) (B.zeroFirstRowFrom 1).transpose j (by omega) i
    simp only [BDRep.transpose_gBar, BDRep.transpose_g, transpose_apply,
      BDRep.zeroFirstRowFrom_gBar, BDRep.zeroFirstRowFrom_g] at h1 h2 ⊢
    dsimp only [of_apply]; rw [ite_eq_right (by omega)]
    exact ⟨h1, h2.trans (ite_eq_right (by omega))⟩
  · exact ⟨rfl, rfl⟩
/-- Preservation of `HasZeroFirstColSubdiag` by `rightOrthogElimRowAfterSecondBD`. -/
theorem rightOrthogElimRowAfterSecondBD_fst_hasZeroFirstColSubdiag {n m : ℕ} {B : BDRep n m ℝ}
    (hcol : B.HasZeroFirstColSubdiag) :
    (rightOrthogElimRowAfterSecondBD B).1.HasZeroFirstColSubdiag := by
  rw [BDRep.hasZeroFirstColSubdiag_def] at hcol ⊢; intro i j hj hi
  obtain ⟨h1, h2⟩ := rightOrthogElimRowAfterSecondBD_fst_firstCol_eq B i j hj
  exact ⟨h1.trans (hcol i j hj hi).1, h2.trans (hcol i j hj hi).2⟩
/-- Preservation of column `0` entries of `g` by `rightOrthogElimRowAfterSecondBD`. -/
theorem rightOrthogElimRowAfterSecondBD_fst_g_zero_zero {n m : ℕ} (B : BDRep n m ℝ)
    (i : Fin n) (j : Fin m) (hj : (j : ℕ) = 0) :
    (rightOrthogElimRowAfterSecondBD B).1.g i j = B.g i j :=
  (rightOrthogElimRowAfterSecondBD_fst_firstCol_eq B i j hj).2
/-- Post-second-entry superdiagonal elimination `HasZeroFirstRowSuperdiagFrom 2` and unit bar
preservation `HasUnitFirstRowBarFrom 1` for `(rightOrthogElimRowAfterSecondBD B).1`. -/
theorem rightOrthogElimRowAfterSecondBD_fst_firstRow_superdiag {n m : ℕ} {B : BDRep n m ℝ}
    (hbar : B.HasUnitFirstRowBarFrom 1) :
    (rightOrthogElimRowAfterSecondBD B).1.HasZeroFirstRowSuperdiagFrom 2 ∧
      (rightOrthogElimRowAfterSecondBD B).1.HasUnitFirstRowBarFrom 1 := by
  rw [BDRep.hasZeroFirstRowSuperdiagFrom_def, BDRep.hasUnitFirstRowBarFrom_def]
  unfold rightOrthogElimRowAfterSecondBD; split_ifs with hnm
  · let x : ℕ → ℝ := fun q ↦ if hq : q + 1 < m then B.g ⟨0, hnm.1⟩ ⟨q + 1, hq⟩ else 0
    let out := givensQRData m 1 (fun _ ↦ 1) x
    have htr0 : (B.zeroFirstRowFrom 1).transpose.HasZeroFirstColSubdiag :=
      (BDRep.hasZeroFirstColSubdiag_def _).mpr fun j i hi hj ↦
        (BDRep.hasZeroFirstRowSuperdiagFrom_def 1 _).mp
          (B.zeroFirstRowFrom_hasZeroFirstRowSuperdiagFrom 1 hbar) i j hi hj
    have hmid := (BDRep.hasZeroFirstColSubdiag_def _).mp
      (foldLeftElemUppProdAsc_firstCol m (fun p ↦ 1 / out.yBar p)
        (fun p ↦ out.y p / out.yBar p) (m - 1) htr0)
    dsimp only [BDRep.transpose_gBar, BDRep.transpose_g, transpose_apply, of_apply]
    refine ⟨fun i j hi hj2 ↦ ⟨(hmid j i hi (by omega)).1, ?_⟩,
      fun i j hi hj1 ↦ (hmid j i hi hj1).1⟩
    rw [ite_eq_right (by omega)]; exact (hmid j i hi (by omega)).2
  · refine ⟨fun i j _ _ ↦ ?_, (BDRep.hasUnitFirstRowBarFrom_def 1 B).mp hbar⟩
    exfalso; have := i.2; have := j.2; omega

/-- Matrix evaluation identity
`(rightOrthogElimRowAfterSecondBD B).1.eval = B.eval * (rightOrthogElimRowAfterSecondBD B).2`. -/
theorem rightOrthogElimRowAfterSecondBD_fst_eval {n m : ℕ} {B : BDRep n m ℝ}
    (hB : B.IsNonneg) (hbar : B.HasUnitFirstRowBarFrom 1) :
    (rightOrthogElimRowAfterSecondBD B).1.eval =
      B.eval * (rightOrthogElimRowAfterSecondBD B).2 := by
  unfold rightOrthogElimRowAfterSecondBD; split_ifs with hnm
  · obtain ⟨hn, hm⟩ := hnm
    let x : ℕ → ℝ := fun q ↦ if hq : q + 1 < m then B.g ⟨0, hn⟩ ⟨q + 1, hq⟩ else 0
    obtain ⟨hy_pos, hu, hv⟩ := givensQRData_one_inv_pos_nonneg (n := m) (k := 1) (x := x)
      (fun q _ hq1 ↦ by simp only [x, dite_eq_left hq1]; exact hB.2 _ _)
    set out := givensQRData m 1 (fun _ ↦ 1) x
    set B_mid := (foldLeftElemUppProdAsc m (fun p ↦ 1 / out.yBar p)
      (fun p ↦ out.y p / out.yBar p) (m - 1) (B.zeroFirstRowFrom 1).transpose).transpose
    let B' : BDRep n m ℝ :=
      { gBar := B_mid.gBar
        g := of fun (i : Fin n) (j : Fin m) ↦
          if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then B.g i j * (1 / out.yBar 1) else B_mid.g i j }
    change B'.eval = B.eval * givensQROrthogonal m 1 (fun _ ↦ 1) x
    have htr_ev := (foldLeftElemUppProdAsc_spec m
      (BDRep.isNonneg_transpose_iff.mpr (B.zeroFirstRowFrom_isNonneg 1 hB))
      (m - 1) (Nat.sub_le m 1)
      (fun p _ hpm ↦ hu p (by omega) hpm) (fun p _ hpm ↦ hv p (by omega) hpm)).2
    rw [show m - (m - 1) = 1 by omega] at htr_ev
    have hmid_ev : B_mid.eval = (B.zeroFirstRowFrom 1).eval *
        rangeProdDesc 1 m (fun p ↦ elemLow m p (1 / out.yBar p) (out.y p / out.yBar p)) := by
      rw [← transpose_inj, ← BDRep.transpose_eval, BDRep.transpose_transpose, htr_ev,
        BDRep.transpose_eval, Matrix.transpose_mul, transpose_rangeProdDesc]
      simp only [transpose_elemLow]
    have htr0 : (B.zeroFirstRowFrom 1).transpose.HasZeroFirstColSubdiag :=
      (BDRep.hasZeroFirstColSubdiag_def _).mpr fun j i hi hj ↦
        (BDRep.hasZeroFirstRowSuperdiagFrom_def 1 _).mp
          (B.zeroFirstRowFrom_hasZeroFirstRowSuperdiagFrom 1 hbar) i j hi hj
    have hmid_col := (BDRep.hasZeroFirstColSubdiag_def _).mp
      (foldLeftElemUppProdAsc_firstCol m (fun p ↦ 1 / out.yBar p)
        (fun p ↦ out.y p / out.yBar p) (m - 1) htr0)
    have hB'_zf1 : B'.zeroFirstRowFrom 1 = B_mid := by
      ext i j; · simp [B']
      rw [BDRep.zeroFirstRowFrom_g]; split_ifs with h1
      · exact ((hmid_col j i h1.1 h1.2).2).symm
      · dsimp [B']; exact ite_eq_right (by omega)
    have hB'_ev : B'.eval =
        B_mid.eval * elemUpp m 0 1 (B.g ⟨0, hn⟩ ⟨1, by omega⟩ * (1 / out.yBar 1)) := by
      rw [eval_eq_zeroFirstRowFrom_one_mul_elemUpp hn
          ((BDRep.hasUnitFirstRowBarFrom_def 1 B').mpr fun i j hi hj1 ↦ (hmid_col j i hi hj1).1)
          ((BDRep.hasZeroFirstRowSuperdiagFrom_def 2 B').mpr fun i j hi hj2 ↦
            ⟨(hmid_col j i hi (by omega)).1, by
              dsimp [B']; rw [ite_eq_right (by omega)]; exact (hmid_col j i hi (by omega)).2⟩),
        hB'_zf1, dite_eq_left (by omega)]
      dsimp [B']
    let B₁ := B.zeroFirstRowFrom 2
    have hB₁_zf1 : B₁.zeroFirstRowFrom 1 = B.zeroFirstRowFrom 1 := by
      ext i j; · simp [B₁]
      simp only [B₁, BDRep.zeroFirstRowFrom_g]; split_ifs <;> first | rfl | (exfalso; omega)
    have hbar2 : B.HasUnitFirstRowBarFrom 2 :=
      (BDRep.hasUnitFirstRowBarFrom_def 2 B).mpr fun i j hi hj2 ↦
        (BDRep.hasUnitFirstRowBarFrom_def 1 B).mp hbar i j hi (by omega)
    have hB₁_ev : B₁.eval =
        (B.zeroFirstRowFrom 1).eval * elemUpp m 0 1 (B.g ⟨0, hn⟩ ⟨1, by omega⟩) := by
      rw [eval_eq_zeroFirstRowFrom_one_mul_elemUpp hn
          ((BDRep.hasUnitFirstRowBarFrom_def 1 B₁).mpr fun i j hi hj1 ↦ by
            simp only [B₁, BDRep.zeroFirstRowFrom_gBar]
            exact (BDRep.hasUnitFirstRowBarFrom_def 1 B).mp hbar i j hi hj1)
          (B.zeroFirstRowFrom_hasZeroFirstRowSuperdiagFrom 2 hbar2),
        hB₁_zf1, dite_eq_left (by omega)]
      simp only [B₁, BDRep.zeroFirstRowFrom_g]; rw [ite_eq_right (by simp)]
    have hV_eq : elimFirstRowFactorFrom 2 B *
        rangeProdDesc 1 m (fun p ↦ elemLow m p (1 / out.yBar p) (out.y p / out.yBar p)) =
        givensQROrthogonal m 1 (fun _ ↦ 1) x := by
      have helim_tr : (elimFirstRowFactorFrom 2 B)ᵀ = bilow m 1 m (fun _ ↦ 1) (fun q ↦ -x q) := by
        rw [elimFirstRowFactorFrom_def, dite_eq_left hn, transpose_biupp, show 2 - 1 = 1 by omega,
          bilow_one_sub_one_eq]
        refine bilow_congr_active (fun _ _ ↦ rfl) (fun q _ ↦ ?_)
        split_ifs <;> simp [x, *]
      rw [← transpose_inj, Matrix.transpose_mul, transpose_rangeProdDesc]
      simp only [transpose_elemLow, helim_tr]
      rw [← givensQRInvProd_def]
      exact (transpose_givensQROrthogonal_eq (fun p hp1 hpm ↦ (hy_pos p hp1 hpm).ne')).symm
    rw [hB'_ev, hmid_ev, Matrix.mul_assoc, ← elemUpp_zero_mul_rangeProdDesc_elemLow hm,
      ← Matrix.mul_assoc, ← hB₁_ev, B.zeroFirstRowFrom_eval (by omega : 1 ≤ 2) hbar2,
      Matrix.mul_assoc, hV_eq]
  · rw [Matrix.mul_one]

end OrthogElimBD

/-! ### 3. Top-left `1 × 1` block peeling on `BDRep` -/

section PeelTopLeft

/-- Rectangular `(n + 1) × (m + 1)` block-diagonal lift $\mathrm{diag}(1, M)$ placing `1` at
`(0, 0)`, `M` on the bottom-right `n × m` block, and `0` elsewhere. -/
def padOneTopLeft {n m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin n) (Fin m) R) : Matrix (Fin (n + 1)) (Fin (m + 1)) R :=
  of fun (i : Fin (n + 1)) (j : Fin (m + 1)) ↦
    if hi : (i : ℕ) = 0 then if (j : ℕ) = 0 then 1 else 0
    else if hj : (j : ℕ) = 0 then 0
    else M ⟨(i : ℕ) - 1, by have := i.2; omega⟩ ⟨(j : ℕ) - 1, by have := j.2; omega⟩
/-- Definitional expansion of `padOneTopLeft`. -/
theorem padOneTopLeft_def {n m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin n) (Fin m) R) :
    padOneTopLeft M = of fun (i : Fin (n + 1)) (j : Fin (m + 1)) ↦
      if hi : (i : ℕ) = 0 then if (j : ℕ) = 0 then 1 else 0
      else if hj : (j : ℕ) = 0 then 0
      else M ⟨(i : ℕ) - 1, by have := i.2; omega⟩ ⟨(j : ℕ) - 1, by have := j.2; omega⟩ := by rfl
@[simp, grind =] theorem padOneTopLeft_apply {n m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin n) (Fin m) R) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    padOneTopLeft M i j =
      if hi : (i : ℕ) = 0 then if (j : ℕ) = 0 then 1 else 0
      else if hj : (j : ℕ) = 0 then 0
      else M ⟨(i : ℕ) - 1, by have := i.2; omega⟩ ⟨(j : ℕ) - 1, by have := j.2; omega⟩ := by rfl
/-- Top-left `(0, 0)` entry of `padOneTopLeft M` is `1`. -/
theorem padOneTopLeft_zero_zero {n m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin n) (Fin m) R) : padOneTopLeft M 0 0 = 1 := by simp
/-- First-row off-diagonal entries `(0, j.succ)` of `padOneTopLeft M` vanish. -/
theorem padOneTopLeft_zero_succ {n m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin n) (Fin m) R) (j : Fin m) : padOneTopLeft M 0 j.succ = 0 := by simp
/-- First-column off-diagonal entries `(i.succ, 0)` of `padOneTopLeft M` vanish. -/
theorem padOneTopLeft_succ_zero {n m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin n) (Fin m) R) (i : Fin n) : padOneTopLeft M i.succ 0 = 0 := by simp
/-- Bottom-right `(i.succ, j.succ)` entry of `padOneTopLeft M` equals `M i j`. -/
theorem padOneTopLeft_succ_succ {n m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin n) (Fin m) R) (i : Fin n) (j : Fin m) :
    padOneTopLeft M i.succ j.succ = M i j := by simp
@[simp] theorem padOneTopLeft_one (n : ℕ) (R : Type*) [Zero R] [One R] :
    padOneTopLeft (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.one_apply, Fin.ext_iff]
@[simp] theorem transpose_padOneTopLeft {n m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin n) (Fin m) R) : (padOneTopLeft M)ᵀ = padOneTopLeft Mᵀ := by
  ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp
@[simp] theorem padOneTopLeft_mul {n r m : ℕ} {R : Type*} [NonAssocSemiring R]
    (M₂ : Matrix (Fin n) (Fin r) R) (M₁ : Matrix (Fin r) (Fin m) R) :
    padOneTopLeft (M₂ * M₁) = padOneTopLeft M₂ * padOneTopLeft M₁ := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.mul_apply]

/-- Block-matrix equivalence expressing `padOneTopLeft M` via `Matrix.fromBlocks 1 0 0 M`. -/
theorem padOneTopLeft_eq_reindex_fromBlocks {n m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin n) (Fin m) R) :
    padOneTopLeft M =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n)))
        (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m)))
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 M) := by
  have h0 : ∀ k, (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))).symm 0 = Sum.inl 0 :=
    fun k ↦ Equiv.symm_apply_eq _ |>.mpr (by ext; simp)
  have hs : ∀ {k} (x : Fin k),
      (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))).symm x.succ = Sum.inr x :=
    fun x ↦ Equiv.symm_apply_eq _ |>.mpr (by ext; simp)
  ext i j; rw [reindex_apply, submatrix_apply]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · rw [padOneTopLeft_zero_zero, h0, h0, fromBlocks_apply₁₁, Matrix.one_apply_eq]
  · rw [padOneTopLeft_zero_succ, h0, hs, fromBlocks_apply₁₂]; rfl
  · rw [padOneTopLeft_succ_zero, hs, h0, fromBlocks_apply₂₁]; rfl
  · rw [padOneTopLeft_succ_succ, hs, hs, fromBlocks_apply₂₂]

/-- Orthogonal group membership of `padOneTopLeft Q` when `Q ∈ Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem padOneTopLeft_mem_orthogonalGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    padOneTopLeft Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff] at hQ ⊢
  rw [transpose_padOneTopLeft, ← padOneTopLeft_mul, hQ, padOneTopLeft_one]

private theorem elemUpp_zero_zero_mul_padOneTopLeft {r m : ℕ} {R : Type*} [NonAssocSemiring R]
    (d : R) (M : Matrix (Fin r) (Fin m) R) :
    elemUpp (r + 1) 0 d 0 * padOneTopLeft M = padOneTopLeft M * elemUpp (m + 1) 0 d 0 := by
  ext i j
  rw [elemUpp_mul_apply_any, Matrix.mul_apply, Finset.sum_eq_single j (fun k _ hkj ↦ by
    have hne : (k : ℕ) ≠ (j : ℕ) := fun e ↦ hkj (Fin.ext e)
    rw [elemUpp_def, biupp_apply, ite_eq_right hne]; split_ifs <;> exact mul_zero _) (by simp)]
  rw [elemUpp_def, biupp_apply, ite_eq_left rfl]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

/-- Bottom-right `n × m` condensed sub-representation obtained by peeling row `0` and column `0`
from `B : BDRep (n + 1) (m + 1) R`. -/
def BDRep.peelTopLeft {n m : ℕ} {R : Type*} (B : BDRep (n + 1) (m + 1) R) : BDRep n m R where
  gBar := of fun (i : Fin n) (j : Fin m) ↦ B.gBar i.succ j.succ
  g := of fun (i : Fin n) (j : Fin m) ↦ B.g i.succ j.succ
/-- Definitional expansion of `BDRep.peelTopLeft`. -/
theorem BDRep.peelTopLeft_def {n m : ℕ} {R : Type*} (B : BDRep (n + 1) (m + 1) R) :
    B.peelTopLeft = ⟨of fun i j ↦ B.gBar i.succ j.succ, of fun i j ↦ B.g i.succ j.succ⟩ := by rfl
@[simp, grind =] theorem BDRep.peelTopLeft_gBar {n m : ℕ} {R : Type*}
    (B : BDRep (n + 1) (m + 1) R) (i : Fin n) (j : Fin m) :
    B.peelTopLeft.gBar i j = B.gBar i.succ j.succ := by rfl
@[simp, grind =] theorem BDRep.peelTopLeft_g {n m : ℕ} {R : Type*}
    (B : BDRep (n + 1) (m + 1) R) (i : Fin n) (j : Fin m) :
    B.peelTopLeft.g i j = B.g i.succ j.succ := by rfl
@[simp] theorem BDRep.transpose_peelTopLeft {n m : ℕ} {R : Type*}
    (B : BDRep (n + 1) (m + 1) R) : B.peelTopLeft.transpose = B.transpose.peelTopLeft := by rfl
/-- Nonnegativity preservation of `BDRep.peelTopLeft`. -/
theorem BDRep.peelTopLeft_isNonneg {n m : ℕ} {R : Type*} [Zero R] [Preorder R]
    {B : BDRep (n + 1) (m + 1) R} (hB : B.IsNonneg) : B.peelTopLeft.IsNonneg :=
  ⟨fun i j hij ↦ hB.1 i.succ j.succ (by simp; omega), fun i j ↦ hB.2 i.succ j.succ⟩
/-- Unit-normalization preservation of `BDRep.peelTopLeft`. -/
theorem BDRep.peelTopLeft_isUnitNormalized {n m : ℕ} {R : Type*} [Zero R] [One R]
    {B : BDRep (n + 1) (m + 1) R} (hB : B.IsUnitNormalized) : B.peelTopLeft.IsUnitNormalized :=
  fun i j hij ↦ hB i.succ j.succ (by simp; omega)

private theorem peelTopLeft_lowerProd_eq {n m : ℕ} {R : Type*} [Semiring R]
    {B : BDRep (n + 1) (m + 1) R} (hcol : B.HasZeroFirstColSubdiag) :
    rangeProdDesc 1 (n + 1) B.lowerFactor =
      padOneTopLeft (rangeProdDesc 1 n B.peelTopLeft.lowerFactor) := by
  rw [BDRep.hasZeroFirstColSubdiag_def] at hcol
  have hfac : ∀ k, 1 ≤ k → k < n → B.lowerFactor k = padOneTopLeft (B.peelTopLeft.lowerFactor k) :=
    fun k hk1 hkn ↦ by
      ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · rw [padOneTopLeft_zero_zero, BDRep.lowerFactor_def, bilow_apply]
        simp only [Fin.val_zero, ite_true]
        exact ite_eq_right_iff.mpr fun _ ↦ dite_eq_right_iff.mpr fun hp ↦
          (hcol ⟨0 + 1, hp.1⟩ ⟨0 + 1 - k, hp.2.1⟩ (by dsimp; omega) (by dsimp; omega)).1
      · rw [padOneTopLeft_zero_succ, BDRep.lowerFactor_def, bilow_apply]
        simp only [Fin.val_zero, Fin.val_succ]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [padOneTopLeft_succ_zero, BDRep.lowerFactor_def, bilow_apply]
        simp only [Fin.val_zero, Fin.val_succ]; rw [ite_eq_right (by omega)]
        exact ite_eq_right_iff.mpr fun _ ↦ dite_eq_right_iff.mpr fun hp ↦
          (hcol ⟨0 + 1, hp.1⟩ ⟨0 + 1 - k, hp.2.1⟩ (by dsimp; omega) (by dsimp; omega)).2
      · rw [padOneTopLeft_succ_succ, BDRep.lowerFactor_def, BDRep.lowerFactor_def,
          bilow_apply, bilow_apply]
        simp only [Fin.val_succ, add_left_inj, BDRep.peelTopLeft_gBar, BDRep.peelTopLeft_g,
          Nat.add_sub_cancel, show m + 1 + k - 1 = m + k by omega, Nat.lt_min]
        have := i'.2; have := j'.2
        by_cases hij : (i' : ℕ) = (j' : ℕ)
        · rw [ite_eq_left hij, ite_eq_left hij]; split_ifs
          all_goals first | rfl | (exfalso; omega) |
            exact (hcol _ _ (by dsimp; omega) (by dsimp; omega)).1 |
            (congr 1; exact Fin.ext (by simp; omega))
        · rw [ite_eq_right hij, ite_eq_right hij]; split_ifs
          all_goals first | rfl | (exfalso; omega) |
            exact (hcol _ _ (by dsimp; omega) (by dsimp; omega)).2 |
            (congr 1; exact Fin.ext (by simp; omega))
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn1
  · rw [rangeProdDesc_of_le le_rfl, rangeProdDesc_of_le (Nat.zero_le 1), padOneTopLeft_one]
  · have hlast : B.lowerFactor n = 1 := by
      ext i j; rw [BDRep.lowerFactor_def, bilow_apply, Matrix.one_apply]
      simp only [Nat.add_sub_cancel, show m + 1 + n - 1 = m + n by omega, Nat.lt_min]
      have := i.2; have := j.2; split_ifs with h1 h2 h3
      all_goals first | rfl | (exfalso; omega) |
        exact (hcol _ _ (by dsimp; omega) (by dsimp; omega)).1 |
        exact (hcol _ _ (by dsimp; omega) (by dsimp; omega)).2
    have hprod : ∀ d, 1 + d ≤ n → rangeProdDesc 1 (1 + d) B.lowerFactor =
        padOneTopLeft (rangeProdDesc 1 (1 + d) B.peelTopLeft.lowerFactor) := fun d ↦ by
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hdn
        rw [← Nat.add_assoc, rangeProdDesc_succ_right (Nat.le_add_right 1 d),
          rangeProdDesc_succ_right (Nat.le_add_right 1 d), hfac (1 + d) (by omega) (by omega),
          ih (by omega), padOneTopLeft_mul]
    have hp := hprod (n - 1) (by omega); rw [show 1 + (n - 1) = n by omega] at hp
    rw [rangeProdDesc_succ_right hn1, hlast, Matrix.one_mul, hp]

/-- **Single-factor top-left block peeling identity** (Section 4.1): when column `0` below `(0, 0)`
and row `0` from column `2` onward are reduced to `{1, 0}` (with $\bar{g}_{0, 1} = 1$ if `0 < m`),
`B.eval` factors as `padOneTopLeft B.peelTopLeft.eval` times the top-row elementary bidiagonal
factor `elemUpp (m + 1) 0 (B.g 0 0) (B.g 0 0 * B.g 0 1)`. -/
theorem BDRep.eval_eq_padOneTopLeft_mul_elemUpp {n m : ℕ} {R : Type*} [CommRing R]
    (B : BDRep (n + 1) (m + 1) R) (hcol : B.HasZeroFirstColSubdiag)
    (hrow : B.HasZeroFirstRowSuperdiagFrom 2)
    (hbar1 : ∀ hm : 0 < m, B.gBar 0 ⟨1, Nat.succ_lt_succ hm⟩ = 1) :
    B.eval = padOneTopLeft B.peelTopLeft.eval *
      elemUpp (m + 1) 0 (B.g 0 0)
        (if hm : 0 < m then B.g 0 0 * B.g 0 ⟨1, Nat.succ_lt_succ hm⟩ else 0) := by
  have hB_bar1 : B.HasUnitFirstRowBarFrom 1 := by
    rw [BDRep.hasUnitFirstRowBarFrom_def]; intro i j hi hj
    rcases eq_or_lt_of_le hj with h1 | h2
    · have hm : 0 < m := by have := j.2; omega
      rw [show i = 0 from Fin.ext hi, show j = ⟨1, Nat.succ_lt_succ hm⟩ from Fin.ext h1.symm]
      exact hbar1 hm
    · exact ((BDRep.hasZeroFirstRowSuperdiagFrom_def 2 B).mp hrow i j hi h2).1
  let Bz : BDRep (n + 1) (m + 1) R := B.zeroFirstRowFrom 1
  have hBz_peel : Bz.peelTopLeft = B.peelTopLeft := by
    ext i j <;> simp [Bz, BDRep.zeroFirstRowFrom_g]
  have hBz_D : Bz.diagFactor =
      padOneTopLeft B.peelTopLeft.diagFactor * elemUpp (m + 1) 0 (B.g 0 0) 0 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single j (fun k _ hkj ↦ by
      have hne : (k : ℕ) ≠ (j : ℕ) := fun e ↦ hkj (Fin.ext e)
      rw [elemUpp_def, biupp_apply, ite_eq_right hne]; split_ifs <;> exact mul_zero _) (by simp)]
    rw [elemUpp_def, biupp_apply, ite_eq_left rfl, BDRep.diagFactor_def, BDRep.diagFactor_def]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp [Bz, Matrix.rectDiagMatrix_apply]
  have hBz_U : rangeProdAsc 1 (m + 1) Bz.upperFactor =
      padOneTopLeft (rangeProdAsc 1 m B.peelTopLeft.upperFactor) := by
    have htr_col : Bz.transpose.HasZeroFirstColSubdiag :=
      (BDRep.hasZeroFirstColSubdiag_def _).mpr fun j i hi hj ↦
        (BDRep.hasZeroFirstRowSuperdiagFrom_def 1 _).mp
          (B.zeroFirstRowFrom_hasZeroFirstRowSuperdiagFrom 1 hB_bar1) i j hi hj
    rw [← transpose_inj, transpose_rangeProdAsc, transpose_padOneTopLeft]
    simp only [BDRep.transpose_upperFactor]
    rw [peelTopLeft_lowerProd_eq htr_col, ← BDRep.transpose_peelTopLeft, hBz_peel,
      transpose_rangeProdAsc]
    simp only [BDRep.transpose_upperFactor]
  have hBz_ev : Bz.eval = padOneTopLeft B.peelTopLeft.eval * elemUpp (m + 1) 0 (B.g 0 0) 0 := by
    calc Bz.eval
        = padOneTopLeft (rangeProdDesc 1 n B.peelTopLeft.lowerFactor) *
            (padOneTopLeft B.peelTopLeft.diagFactor * elemUpp (m + 1) 0 (B.g 0 0) 0) *
            padOneTopLeft (rangeProdAsc 1 m B.peelTopLeft.upperFactor) := by
          rw [BDRep.eval_def,
            peelTopLeft_lowerProd_eq (B.zeroFirstRowFrom_hasZeroFirstColSubdiag 1 hcol),
            hBz_peel, hBz_D, hBz_U]
      _ = padOneTopLeft (rangeProdDesc 1 n B.peelTopLeft.lowerFactor) *
            padOneTopLeft B.peelTopLeft.diagFactor *
            (elemUpp (m + 1) 0 (B.g 0 0) 0 *
              padOneTopLeft (rangeProdAsc 1 m B.peelTopLeft.upperFactor)) := by
          simp only [Matrix.mul_assoc]
      _ = padOneTopLeft B.peelTopLeft.eval * elemUpp (m + 1) 0 (B.g 0 0) 0 := by
          rw [elemUpp_zero_zero_mul_padOneTopLeft, ← Matrix.mul_assoc, ← padOneTopLeft_mul,
            ← padOneTopLeft_mul, ← BDRep.eval_def]
  rw [eval_eq_zeroFirstRowFrom_one_mul_elemUpp (Nat.succ_pos n) hB_bar1 hrow]
  change Bz.eval * _ = _
  rw [hBz_ev, Matrix.mul_assoc, elemUpp_mul_elemUpp, mul_one, add_zero]
  congr 2; by_cases hm : 0 < m
  · rw [dite_eq_left (Nat.succ_lt_succ hm), dite_eq_left hm]; rfl
  · rw [dite_eq_right (by omega), dite_eq_right hm, mul_zero]

/-- **Two-factor top-left block peeling identity** (Section 4.2): when `B₂` has reduced `{1, 0}`
first column and first row, and `B₁` has reduced `{1, 0}` first column and post-second-entry first
row (with $\bar{a}_{0, 1} = 1$ if `0 < m`), the product `B₂.eval * B₁.eval` peels into
`padOneTopLeft (B₂.peelTopLeft.eval * B₁.peelTopLeft.eval)` times the combined top-row elementary
factor `elemUpp (m + 1) 0 (b_{0,0} * a_{0,0}) (b_{0,0} * a_{0,0} * a_{0,1})`. -/
theorem twoFactor_peelTopLeft_eval {n r m : ℕ} {R : Type*} [CommRing R]
    (B₂ : BDRep (n + 1) (r + 1) R) (B₁ : BDRep (r + 1) (m + 1) R)
    (hcol₂ : B₂.HasZeroFirstColSubdiag) (hrow₂ : B₂.HasZeroFirstRowSuperdiagFrom 1)
    (hcol₁ : B₁.HasZeroFirstColSubdiag) (hrow₁ : B₁.HasZeroFirstRowSuperdiagFrom 2)
    (hbar₁ : ∀ hm : 0 < m, B₁.gBar 0 ⟨1, Nat.succ_lt_succ hm⟩ = 1) :
    B₂.eval * B₁.eval =
      padOneTopLeft (B₂.peelTopLeft.eval * B₁.peelTopLeft.eval) *
        elemUpp (m + 1) 0 (B₂.g 0 0 * B₁.g 0 0)
          (if hm : 0 < m then B₂.g 0 0 * B₁.g 0 0 * B₁.g 0 ⟨1, Nat.succ_lt_succ hm⟩ else 0) := by
  have hrow₂' : B₂.HasZeroFirstRowSuperdiagFrom 2 :=
    (BDRep.hasZeroFirstRowSuperdiagFrom_def 2 B₂).mpr fun i j hi hj2 ↦
      (BDRep.hasZeroFirstRowSuperdiagFrom_def 1 B₂).mp hrow₂ i j hi (by omega)
  have hbar₂ : ∀ hr : 0 < r, B₂.gBar 0 ⟨1, Nat.succ_lt_succ hr⟩ = 1 ∧
      B₂.g 0 ⟨1, Nat.succ_lt_succ hr⟩ = 0 := fun hr ↦
    (BDRep.hasZeroFirstRowSuperdiagFrom_def 1 B₂).mp hrow₂ 0 ⟨1, Nat.succ_lt_succ hr⟩ rfl le_rfl
  have h₂ := B₂.eval_eq_padOneTopLeft_mul_elemUpp hcol₂ hrow₂' (fun hr ↦ (hbar₂ hr).1)
  have hz₂ : (if hr : 0 < r then B₂.g 0 0 * B₂.g 0 ⟨1, Nat.succ_lt_succ hr⟩ else 0) = 0 := by
    split_ifs with hr; · rw [(hbar₂ hr).2, mul_zero]
    · rfl
  rw [hz₂] at h₂
  rw [h₂, B₁.eval_eq_padOneTopLeft_mul_elemUpp hcol₁ hrow₁ hbar₁, Matrix.mul_assoc,
    ← Matrix.mul_assoc (elemUpp (r + 1) 0 (B₂.g 0 0) 0), elemUpp_zero_zero_mul_padOneTopLeft,
    Matrix.mul_assoc (padOneTopLeft _), elemUpp_mul_elemUpp, add_zero, ← Matrix.mul_assoc,
    ← padOneTopLeft_mul]
  congr 2; split_ifs <;> simp [mul_assoc]

end PeelTopLeft

end Papers.arxiv_2510_10502
