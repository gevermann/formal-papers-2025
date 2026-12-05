module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Mao, Anqi Dong, Ziqin He, Yidan Mei,
   Shenghan Mei, Can Chen, "Tensor-based homogeneous polynomial dynamical system analysis from
   data", arXiv:2503.17774 (arXiv:2503.17774v1), https://arxiv.org/abs/2503.17774. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_17774.Observability

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Low-Rank TTD and HTD Observability Criteria, Recursive Contractions, and Complexity

This module formalizes the tensor-train decomposition (TTD) and hierarchical Tucker decomposition
(HTD) observability matrices, recursive window-merging Jacobian algorithms, arithmetic complexity
estimates, and planar fourth-order rotational benchmark for homogeneous polynomial dynamical
systems (HPDSs) with linear output $\dot{x}(t) = \mathscr{A} x(t)^{k-1}$, $y(t) = C x(t)$, proved
under standard Lean axioms.

1. **Slot-tuple recursive Jacobian calculus (`RecursiveJ`)**: `kronVecTuple`, `JacobianSlotTuple`,
   `initJacobianSlotTuple`, `mergeSlotTuple`, `recursiveSlotJ`, `recursiveSlotJOps`, and
   `recursiveSlotJ_mulVec_single`.
2. **TTD-based observability and complexity**: `ttCoreMode2Mat`, `ttContractSuffix`,
   `ttdMergeMatWindow`, `ttdRecursiveJ`, `obsMatrixTTD`, `obsMatrixTTD_eq_obsMatrixTensor`,
   `cor_4_10_ttd_observability`, `ttdObservabilityOps`, and `remark_4_11_ttd_observability_ops`.
3. **HTD-based observability and complexity**: `htdMatNodeContract`, `htdMergeMatWindow`,
   `htdMergeMatWindow_apply`, `htdRecursiveJ`, `obsMatrixHTD`, `obsMatrixHTD_eq_obsMatrixTensor`,
   `cor_4_12_htd_observability`, `htdObservabilityOps`, and `remark_4_13_htd_observability_ops`.
4. **Planar fourth-order (`n = 2, k = 4`) rotational HPDS benchmark**:
   `cubicRotational_observable_all_formats`.

## Main declarations

* `Papers.arxiv_2503_17774.kronVecTuple`, `Papers.arxiv_2503_17774.JacobianSlotTuple`,
  `Papers.arxiv_2503_17774.mergeSlotTuple`, `Papers.arxiv_2503_17774.recursiveSlotJ`,
  `Papers.arxiv_2503_17774.recursiveSlotJ_mulVec_single`.
* `Papers.arxiv_2503_17774.ttdMergeMatWindow`, `Papers.arxiv_2503_17774.obsMatrixTTD`,
  `Papers.arxiv_2503_17774.cor_4_10_ttd_observability`,
  `Papers.arxiv_2503_17774.remark_4_11_ttd_observability_ops`.
* `Papers.arxiv_2503_17774.htdMatNodeContract`, `Papers.arxiv_2503_17774.htdMergeMatWindow`,
  `Papers.arxiv_2503_17774.obsMatrixHTD`, `Papers.arxiv_2503_17774.cor_4_12_htd_observability`,
  `Papers.arxiv_2503_17774.remark_4_13_htd_observability_ops`.
* `Papers.arxiv_2503_17774.cubicRotational_observable_all_formats`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2503.17774v1`),
Section 4.2 (`\label{sec: observability}`, lines 639–735) and Appendix A (lines 789–845):
* Corollary 4.10 (`\label{cor: ttdo}`, `manuscript.tex:639-680`) and Algorithm A.1
  (`\label{alg: ttdo}`, `manuscript.tex:791-807`): `obsMatrixTTD`, `cor_4_10_ttd_observability`.
* Remark 4.11 (`manuscript.tex:683-685`): `ttdObservabilityOps`,
  `remark_4_11_ttd_observability_ops`.
* Corollary 4.12 (`\label{cor: htdo}`, `manuscript.tex:690-727`) and Algorithm A.2
  (`\label{alg: htdo}`, `manuscript.tex:809-844`): `obsMatrixHTD`, `cor_4_12_htd_observability`.
* Remark 4.13 (`manuscript.tex:729-731`): `htdObservabilityOps`,
  `remark_4_13_htd_observability_ops`.

## Formalization Notes

1. In Corollary 4.12 (`manuscript.tex:698`), the trailing factor count in the last block of
   $\mathbf{O}_{\mathrm{HTD}}(x)$ is written `\stackrel{nk-2n+1-q}{\dots}` whereas the summation
   upper limit on the same line is $(n-1)k - 2n + 3$; the intended trailing count is
   $(n-1)k - 2n + 3 - q$ (matching Proposition 4.9 line 615 and Corollary 4.10 line 647).
2. In Algorithm A.2 (`manuscript.tex:822, 835`), internal updates are written
   `U_Q = (U_{Q_r} ⊗ U_{Q_l}) G_Q` (reversing child order relative to
   `U_Q = (U_{Q_l} ⊗ U_{Q_r}) G_Q` in `\label{eq: HTrelation}`, lines 179–181) alongside
   `reshape(..., [n, N/n])` (column-major in MATLAB, vs. row-major when $U_k$ is leftmost as in
   line 701), and line 827 places `\Return J_j(x)` outside `\EndIf`. `htdMergeMatWindow` contracts
   children in native `(U_{Q_l} ⊗ U_{Q_r}) G_Q` order and selects row-major vs. column-major root
   reshape via `htdLastPrecedesSlot`, holding for every valid dimension tree `H : ExactHTD 𝒜`.
3. In Remarks 4.11 and 4.13 (`manuscript.tex:684, 730`), multiplying $C \in \mathbb{R}^{l \times n}$
   against all $n - 1$ nonlinear blocks takes $(n - 1) l n^2$ scalar multiplications, absorbed into
   $\mathcal{O}(k^n n^{n+1} r^2 + l n^2)$ (resp. $r^3$) whenever $l \le n$; both bounds are proved
   in `remark_4_11_ttd_observability_ops` and `remark_4_13_htd_observability_ops`.
-/

@[expose] public section

namespace Papers.arxiv_2503_17774

open PaperLib
open scoped Kronecker Matrix Topology

/-! ### 1. Slot-Tuple Recursive Jacobian Calculus (`RecursiveJ`) -/

/-- Left-to-right iterated vector Kronecker product $v_0 \otimes v_1 \otimes \cdots \otimes
v_{L-1} \in \mathbb{R}^{n^L}$, defined via `kroneckerVecList (v ∘ Fin.revPerm)`. -/
def kronVecTuple {n L : ℕ} (v : Fin L → Fin n → ℝ) : Fin (n ^ L) → ℝ :=
  kroneckerVecList (v ∘ Fin.revPerm)

/-- Empty tuple Kronecker product `kronVecTuple v u = 1`. -/
@[simp, grind =]
theorem kronVecTuple_zero {n : ℕ} (v : Fin 0 → Fin n → ℝ) (u : Fin (n ^ 0)) :
    kronVecTuple v u = 1 := rfl

/-- Step recurrence peeling off the leftmost factor `v 0` of `kronVecTuple`. -/
@[simp, grind =]
theorem kronVecTuple_succ {n L : ℕ} (v : Fin (L + 1) → Fin n → ℝ) (u : Fin (n ^ (L + 1))) :
    kronVecTuple v u =
      kroneckerVec (v 0) (kronVecTuple (fun p : Fin L ↦ v p.succ))
        (Fin.cast ((Nat.pow_succ n L).trans (Nat.mul_comm (n ^ L) n)) u) := by
  rw [kronVecTuple, kroneckerVecList_succ]
  have h0 : (v ∘ Fin.revPerm) (Fin.last L) = v 0 := by
    change v (Fin.rev (Fin.last L)) = v 0; rw [Fin.rev_last]
  have htail : (fun p : Fin L ↦ (v ∘ Fin.revPerm) p.castSucc) =
      (fun p : Fin L ↦ v p.succ) ∘ Fin.revPerm := by
    funext p; change v (Fin.rev p.castSucc) = v (Fin.rev p).succ; rw [Fin.rev_castSucc]
  rw [h0, htail]; rfl

/-- Constant-tuple specialization `kronVecTuple (fun _ ↦ x) = kroneckerVecPow x L`. -/
theorem kronVecTuple_const {n L : ℕ} (x : Fin n → ℝ) :
    kronVecTuple (fun _ : Fin L ↦ x) = kroneckerVecPow x L :=
  kroneckerVecList_const x

/-- Length-cast invariance for `kronVecTuple`. -/
theorem kronVecTuple_cast_len {n L₁ L₂ : ℕ} (hL : L₁ = L₂) (v : Fin L₁ → Fin n → ℝ)
    (hnp : n ^ L₁ = n ^ L₂) (u : Fin (n ^ L₁)) :
    kronVecTuple (fun p : Fin L₂ ↦ v (Fin.cast hL.symm p)) (Fin.cast hnp u) =
      kronVecTuple v u := by
  subst hL; rfl

/-- Multiplicative splitting of `kronVecTuple` across `a + b` factors. -/
theorem kronVecTuple_add {n a b : ℕ} (v : Fin (a + b) → Fin n → ℝ) (u : Fin (n ^ (a + b))) :
    kronVecTuple v u =
      kroneckerVec (kronVecTuple (fun p : Fin a ↦ v ⟨p.1, by omega⟩))
        (kronVecTuple (fun p : Fin b ↦ v ⟨a + p.1, by omega⟩))
        (Fin.cast (Nat.pow_add n a b) u) := by
  induction a with
  | zero =>
    have hv : (fun p : Fin b ↦ v ⟨0 + p.1, by omega⟩) =
        fun p : Fin b ↦ v (Fin.cast (Nat.zero_add b).symm p) :=
      funext fun _ ↦ congr_arg v (Fin.ext (by simp))
    have hcast : Fin.cast (Nat.pow_add n 0 b) u =
        finMulEquiv (n ^ 0) (n ^ b)
          (⟨0, by simp⟩, Fin.cast (congr_arg (n ^ ·) (Nat.zero_add b)) u) := by
      apply Fin.ext; rw [val_finMulEquiv]; change (u : ℕ) = 0 * n ^ b + (u : ℕ); simp
    rw [hcast, kroneckerVec_finMulEquiv, kronVecTuple_zero, one_mul, hv,
      kronVecTuple_cast_len (Nat.zero_add b) v (congr_arg (n ^ ·) (Nat.zero_add b)) u]
  | succ a ih =>
    have heq : a + 1 + b = (a + b) + 1 := by omega
    have hstep : kronVecTuple v u =
        kroneckerVec (v 0) (kronVecTuple (fun p : Fin (a + b) ↦ v ⟨p.1 + 1, by omega⟩))
          (Fin.cast (by rw [Nat.add_right_comm a 1 b, Nat.pow_succ, Nat.mul_comm]) u) := by
      rw [← kronVecTuple_cast_len heq v (congr_arg (n ^ ·) heq) u, kronVecTuple_succ]
      have h0 : v (Fin.cast heq.symm 0) = v 0 := congr_arg v (Fin.ext rfl)
      have ht : (fun p : Fin (a + b) ↦ v (Fin.cast heq.symm p.succ)) =
          fun p : Fin (a + b) ↦ v ⟨p.1 + 1, by omega⟩ :=
        funext fun _ ↦ congr_arg v (Fin.ext rfl)
      rw [h0, ht]; congr 1
    rw [hstep]
    set w := Fin.cast (by rw [Nat.add_right_comm a 1 b, Nat.pow_succ, Nat.mul_comm]) u
    obtain ⟨⟨i, r⟩, hw⟩ := (finMulEquiv n (n ^ (a + b))).surjective w
    have hu_val : (u : ℕ) = i.1 * n ^ (a + b) + r.1 := by
      have := congr_arg Fin.val hw.symm; simpa [w] using this
    obtain ⟨⟨wa, wb⟩, hrv⟩ := (finMulEquiv (n ^ a) (n ^ b)).surjective
      (Fin.cast (Nat.pow_add n a b) r)
    have hr_val : (r : ℕ) = wa.1 * n ^ b + wb.1 := by
      have := congr_arg Fin.val hrv.symm; simpa using this
    have h1 : kronVecTuple (fun p : Fin (a + b) ↦ v ⟨p.1 + 1, by omega⟩) r =
        kronVecTuple (fun p : Fin a ↦ v ⟨p.1 + 1, by omega⟩) wa *
          kronVecTuple (fun p : Fin b ↦ v ⟨a + 1 + p.1, by omega⟩) wb := by
      rw [ih (fun p : Fin (a + b) ↦ v ⟨p.1 + 1, by omega⟩) r, ← hrv, kroneckerVec_finMulEquiv]
      congr 2; funext p; exact congr_arg v (Fin.ext (by dsimp; omega))
    have hcast_rhs : Fin.cast (Nat.pow_add n (a + 1) b) u =
        finMulEquiv (n ^ (a + 1)) (n ^ b)
          (Fin.cast ((Nat.pow_succ n a).trans (Nat.mul_comm (n ^ a) n)).symm
            (finMulEquiv n (n ^ a) (i, wa)), wb) := by
      apply Fin.ext; simp [hu_val, hr_val, Nat.pow_add]; ring
    rw [← hw, kroneckerVec_finMulEquiv, h1, hcast_rhs, kroneckerVec_finMulEquiv,
      kronVecTuple_succ]
    have hinner : Fin.cast ((Nat.pow_succ n a).trans (Nat.mul_comm (n ^ a) n))
        (Fin.cast ((Nat.pow_succ n a).trans (Nat.mul_comm (n ^ a) n)).symm
          (finMulEquiv n (n ^ a) (i, wa))) = finMulEquiv n (n ^ a) (i, wa) := Fin.ext rfl
    rw [hinner, kroneckerVec_finMulEquiv, mul_assoc]; rfl

/-- Singleton-tuple evaluation `kronVecTuple v u = v 0 (Fin.cast (Nat.pow_one n) u)`. -/
theorem kronVecTuple_one {n : ℕ} (v : Fin 1 → Fin n → ℝ) (u : Fin (n ^ 1)) :
    kronVecTuple v u = v 0 (Fin.cast (Nat.pow_one n) u) := by
  rw [kronVecTuple_succ]
  have hcast : Fin.cast ((Nat.pow_succ n 0).trans (Nat.mul_comm (n ^ 0) n)) u =
      finMulEquiv n (n ^ 0) (Fin.cast (Nat.pow_one n) u, ⟨0, by simp⟩) := by
    apply Fin.ext; rw [val_finMulEquiv]; change (u : ℕ) = (u : ℕ) * n ^ 0 + 0; simp
  rw [hcast, kroneckerVec_finMulEquiv, kronVecTuple_zero, mul_one]

private lemma kronVecTuple_add3 {n a b c : ℕ} (v : Fin (a + b + c) → Fin n → ℝ)
    (u : Fin (n ^ (a + b + c))) :
    kronVecTuple v u =
      kronVec3 (kronVecTuple (fun p : Fin a ↦ v ⟨p.1, by omega⟩))
        (kronVecTuple (fun p : Fin b ↦ v ⟨a + p.1, by omega⟩))
        (kronVecTuple (fun p : Fin c ↦ v ⟨a + b + p.1, by omega⟩))
        (Fin.cast (by rw [Nat.pow_add, Nat.pow_add]) u) := by
  rw [kronVecTuple_add v u]
  obtain ⟨⟨ab, wc⟩, habc⟩ :=
    (finMulEquiv (n ^ (a + b)) (n ^ c)).surjective (Fin.cast (Nat.pow_add n (a + b) c) u)
  obtain ⟨⟨wa, wb⟩, hab⟩ :=
    (finMulEquiv (n ^ a) (n ^ b)).surjective (Fin.cast (Nat.pow_add n a b) ab)
  have hcast : Fin.cast (by rw [Nat.pow_add, Nat.pow_add]) u =
      finMulEquiv (n ^ a * n ^ b) (n ^ c) (finMulEquiv (n ^ a) (n ^ b) (wa, wb), wc) := by
    have h1 := congr_arg Fin.val habc; have h2 := congr_arg Fin.val hab
    apply Fin.ext; simp only [Fin.val_cast, val_finMulEquiv] at h1 h2 ⊢; rw [← h1, ← h2]
  rw [← habc, kroneckerVec_finMulEquiv, kronVecTuple_add _ ab, ← hab, kroneckerVec_finMulEquiv,
    hcast, kronVec3_def, kroneckerVec_finMulEquiv, kroneckerVec_finMulEquiv]

private lemma kronVecTuple_split_at {n M : ℕ} (v : Fin M → Fin n → ℝ) (q : Fin M)
    (u : Fin (n ^ M)) :
    kronVecTuple v u =
      kronVec3 (kronVecTuple fun p : Fin q.1 ↦ v ⟨p.1, by omega⟩) (v q)
        (kronVecTuple fun p : Fin (M - 1 - q.1) ↦ v ⟨q.1 + 1 + p.1, by omega⟩)
        (Fin.cast (kronPowJacobian_dim_eq n M q) u) := by
  have hq : M = q.1 + (1 + (M - 1 - q.1)) := by omega
  rw [← kronVecTuple_cast_len hq v (congr_arg (n ^ ·) hq) u, kronVecTuple_add]
  set u1 := Fin.cast (Nat.pow_add n q.1 (1 + (M - 1 - q.1))) (Fin.cast (congr_arg (n ^ ·) hq) u)
  obtain ⟨⟨wa, wbc⟩, hu1⟩ := (finMulEquiv (n ^ q.1) (n ^ (1 + (M - 1 - q.1)))).surjective u1
  have hbc_eq : n ^ (1 + (M - 1 - q.1)) = n * n ^ (M - 1 - q.1) := by
    rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
  obtain ⟨⟨wb, wc⟩, hwbc⟩ := (finMulEquiv n (n ^ (M - 1 - q.1))).surjective (Fin.cast hbc_eq wbc)
  have hmid : kronVecTuple (fun p : Fin (1 + (M - 1 - q.1)) ↦
      v (Fin.cast hq.symm ⟨q.1 + p.1, by omega⟩)) wbc =
      v q wb * kronVecTuple (fun p : Fin (M - 1 - q.1) ↦ v ⟨q.1 + 1 + p.1, by omega⟩) wc := by
    let w1 : Fin ((M - 1 - q.1) + 1) → Fin n → ℝ := fun p ↦ v ⟨q.1 + p.1, by omega⟩
    have hlen2 : 1 + (M - 1 - q.1) = (M - 1 - q.1) + 1 := Nat.add_comm _ _
    have h2 : kronVecTuple (fun p : Fin (1 + (M - 1 - q.1)) ↦
        v (Fin.cast hq.symm ⟨q.1 + p.1, by omega⟩)) wbc =
        kronVecTuple w1 (Fin.cast (congr_arg (n ^ ·) hlen2) wbc) :=
      (kronVecTuple_cast_len hlen2 _ (congr_arg (n ^ ·) hlen2) wbc).symm
    rw [h2, kronVecTuple_succ]
    have hw0 : w1 0 = v q := congr_arg v (Fin.ext (by simp))
    have hwt : (fun p : Fin (M - 1 - q.1) ↦ w1 p.succ) =
        fun p : Fin (M - 1 - q.1) ↦ v ⟨q.1 + 1 + p.1, by omega⟩ :=
      funext fun _ ↦ congr_arg v (Fin.ext (by dsimp; omega))
    have hcw : Fin.cast ((Nat.pow_succ n (M - 1 - q.1)).trans
        (Nat.mul_comm (n ^ (M - 1 - q.1)) n)) (Fin.cast (congr_arg (n ^ ·) hlen2) wbc) =
        finMulEquiv n (n ^ (M - 1 - q.1)) (wb, wc) := by rw [hwbc]; exact Fin.ext rfl
    rw [hw0, hwt, hcw, kroneckerVec_finMulEquiv]
  have hidx : Fin.cast (kronPowJacobian_dim_eq n M q) u =
      finMulEquiv (n ^ q.1 * n) (n ^ (M - 1 - q.1))
        (finMulEquiv (n ^ q.1) n (wa, wb), wc) := by
    have h_u1 := congr_arg Fin.val hu1; have h_wbc := congr_arg Fin.val hwbc
    apply Fin.ext; simp only [u1, Fin.val_cast, val_finMulEquiv] at h_u1 h_wbc ⊢
    rw [← h_u1, ← h_wbc]; ring
  have hleft : (fun p : Fin q.1 ↦ v (Fin.cast hq.symm ⟨p.1, by omega⟩)) =
      fun p : Fin q.1 ↦ v ⟨p.1, by omega⟩ := funext fun _ ↦ congr_arg v (Fin.ext rfl)
  rw [← hu1, kroneckerVec_finMulEquiv, hleft, hmid, hidx, kronVec3_def,
    kroneckerVec_finMulEquiv, kroneckerVec_finMulEquiv, mul_assoc]

/-- For an almost symmetric tensor `𝒜`, multiplying `lastModeMatricize 𝒜` by `kronVecTuple w`
equals `hpdsMultilinear 𝒜 w`. -/
theorem lastModeMatricize_mulVec_kronVecTuple {d n : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (h𝒜 : IsAlmostSymmetric 𝒜) (w : Fin d → Fin n → ℝ) :
    lastModeMatricize 𝒜 *ᵥ kronVecTuple w = hpdsMultilinear 𝒜 w := by
  rw [kronVecTuple, lastModeMatricize_mulVec_kroneckerVecList,
    hpdsMultilinear_comp_perm h𝒜 w Fin.revPerm]

/-- Tuple $\mathcal{Z}_L = \{z_0, \dots, z_{L-1}\}$ of $L$ factors containing a unique
matrix-valued slot `matIdx` (`matVal : Matrix (Fin n) (Fin n) ℝ`) and state vectors `vecVal` in
all remaining slots, modeling the factor lists passed to `RecursiveJ` in TTD and HTD observability
computation. -/
structure JacobianSlotTuple (n L : ℕ) where
  /-- Index of the single `n × n` matrix slot. -/
  matIdx : Fin L
  /-- Matrix occupying slot `matIdx`. -/
  matVal : Matrix (Fin n) (Fin n) ℝ
  /-- Vectors occupying all slots `p ≠ matIdx`. -/
  vecVal : Fin L → Fin n → ℝ

/-- Initial factor tuple $\{x, \dots, x, I_n, x, \dots, x\}$ of length $L$ with $I_n$ at slot $q$.
-/
def initJacobianSlotTuple {n : ℕ} (L : ℕ) (x : Fin n → ℝ) (q : Fin L) :
    JacobianSlotTuple n L where
  matIdx := q
  matVal := 1
  vecVal := fun _ ↦ x

/-- Vector tuple obtained from `Z : JacobianSlotTuple n L` by selecting column `col` of `Z.matVal`
at slot `Z.matIdx`. -/
def JacobianSlotTuple.colVec {n L : ℕ} (Z : JacobianSlotTuple n L) (col : Fin n) :
    Fin L → Fin n → ℝ :=
  fun p ↦ if p = Z.matIdx then fun a ↦ Z.matVal a col else Z.vecVal p

private lemma kronVecTuple_initJacobianSlotTuple_colVec {n : ℕ} (M : ℕ) (x : Fin n → ℝ)
    (q : Fin M) (col : Fin n) :
    kronVecTuple ((initJacobianSlotTuple M x q).colVec col) =
      kronPowJacobianTerm M x q *ᵥ Pi.single col 1 := by
  ext u
  rw [kronPowJacobianTerm_mulVec, kronVecTuple_split_at _ q u]
  have h1 : (fun p : Fin q.1 ↦ (initJacobianSlotTuple M x q).colVec col ⟨p.1, by omega⟩) =
      fun _ ↦ x := by
    funext p
    have hne : (⟨p.1, by omega⟩ : Fin M) ≠ q := by simp only [ne_eq, Fin.ext_iff]; omega
    simp [JacobianSlotTuple.colVec, initJacobianSlotTuple, hne]
  have h2 : (initJacobianSlotTuple M x q).colVec col q = Pi.single col 1 := by
    ext a
    simp [JacobianSlotTuple.colVec, initJacobianSlotTuple, Matrix.one_apply, Pi.single_apply,
      eq_comm]
  have h3 : (fun p : Fin (M - 1 - q.1) ↦
      (initJacobianSlotTuple M x q).colVec col ⟨q.1 + 1 + p.1, by omega⟩) = fun _ ↦ x := by
    funext p
    have hne : (⟨q.1 + 1 + p.1, by omega⟩ : Fin M) ≠ q := by simp only [ne_eq, Fin.ext_iff]; omega
    simp [JacobianSlotTuple.colVec, initJacobianSlotTuple, hne]
  rw [h1, kronVecTuple_const, h2, h3, kronVecTuple_const]

/-- Window-merging step replacing the contiguous $d$-slot window `[i, i + d)` of
`Z : JacobianSlotTuple n (obsKronExp d (m + 2))` by its contracted vector or matrix $\hat{z}$,
yielding $\hat{\mathcal{Z}}^i$ of length `obsKronExp d (m + 1)`. -/
def mergeSlotTuple {d n : ℕ} (hd : 1 ≤ d)
    (mergeVec : (Fin d → Fin n → ℝ) → (Fin n → ℝ))
    (mergeMat : (Fin d → Fin n → ℝ) → Fin d → Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ)
    (m : ℕ) (Z : JacobianSlotTuple n (obsKronExp d (m + 2)))
    (i : Fin (obsKronExp d (m + 1))) :
    JacobianSlotTuple n (obsKronExp d (m + 1)) :=
  have hlen : obsKronExp d (m + 2) = obsKronExp d (m + 1) + (d - 1) := obsKronExp_succ d (m + 1)
  let win : Fin d → Fin n → ℝ := fun p ↦ Z.vecVal ⟨i.1 + p.1, by omega⟩
  let mkVec (zHat : Fin n → ℝ) : Fin (obsKronExp d (m + 1)) → Fin n → ℝ := fun p ↦
    if p.1 < i.1 then Z.vecVal ⟨p.1, by omega⟩
    else if p.1 = i.1 then zHat
    else Z.vecVal ⟨p.1 + (d - 1), by omega⟩
  if hlt : Z.matIdx.1 < i.1 then
    ⟨⟨Z.matIdx.1, lt_trans hlt i.2⟩, Z.matVal, mkVec (mergeVec win)⟩
  else if hwin : Z.matIdx.1 < i.1 + d then
    ⟨i, mergeMat win ⟨Z.matIdx.1 - i.1, by omega⟩ Z.matVal, mkVec 0⟩
  else
    ⟨⟨Z.matIdx.1 - (d - 1), by have := i.2; have := Z.matIdx.2; omega⟩,
      Z.matVal, mkVec (mergeVec win)⟩

/-- Generic recursive contraction `RecursiveJ` parameterized by single-window vector and matrix
contractions `mergeVec` and `mergeMat` (`m = 0` corresponds to $J_1$, `m + 1` to $J_{m+2}$). -/
def recursiveSlotJ {d n : ℕ} (hd : 1 ≤ d)
    (mergeVec : (Fin d → Fin n → ℝ) → (Fin n → ℝ))
    (mergeMat : (Fin d → Fin n → ℝ) → Fin d → Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ) :
    (m : ℕ) → JacobianSlotTuple n (obsKronExp d (m + 1)) → Matrix (Fin n) (Fin n) ℝ
  | 0, Z =>
      have h01 : obsKronExp d (0 + 1) = d := by simpa using obsKronExp_one hd
      mergeMat (fun p ↦ Z.vecVal (Fin.cast h01.symm p)) (Fin.cast h01 Z.matIdx) Z.matVal
  | m + 1, Z =>
      ∑ i : Fin (obsKronExp d (m + 1)),
        recursiveSlotJ hd mergeVec mergeMat m (mergeSlotTuple hd mergeVec mergeMat m Z i)

private lemma mergeSlotTuple_colVec_eq {d n : ℕ} {𝒜 : CubicOrderTensor (d + 1) n} (hd : 1 ≤ d)
    {mergeVec : (Fin d → Fin n → ℝ) → (Fin n → ℝ)}
    {mergeMat : (Fin d → Fin n → ℝ) → Fin d → Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ}
    (hVec : ∀ w, mergeVec w = hpdsMultilinear 𝒜 w)
    (hMat : ∀ w s M row col,
      mergeMat w s M row col = hpdsMultilinear 𝒜 (Function.update w s (fun a ↦ M a col)) row)
    (m : ℕ) (Z : JacobianSlotTuple n (obsKronExp d (m + 2)))
    (i : Fin (obsKronExp d (m + 1))) (col : Fin n) (p : Fin (obsKronExp d (m + 1))) :
    (mergeSlotTuple hd mergeVec mergeMat m Z i).colVec col p =
      if p.1 < i.1 then
        Z.colVec col ⟨p.1, by
          change p.1 < obsKronExp d ((m + 1) + 1)
          have := p.2; have := obsKronExp_succ d (m + 1); omega⟩
      else if p.1 = i.1 then
        hpdsMultilinear 𝒜 (fun q : Fin d ↦ Z.colVec col ⟨i.1 + q.1, by
          change i.1 + q.1 < obsKronExp d ((m + 1) + 1)
          have := i.2; have := q.2; have := obsKronExp_succ d (m + 1); omega⟩)
      else
        Z.colVec col ⟨p.1 + (d - 1), by
          change p.1 + (d - 1) < obsKronExp d ((m + 1) + 1)
          have := p.2; have := obsKronExp_succ d (m + 1); omega⟩ := by
  have hlen : obsKronExp d (m + 2) = obsKronExp d (m + 1) + (d - 1) := obsKronExp_succ d (m + 1)
  have hm_lt : Z.matIdx.1 < obsKronExp d (m + 1) + (d - 1) := hlen ▸ Z.matIdx.2
  dsimp only [mergeSlotTuple, JacobianSlotTuple.colVec]
  by_cases hlt : Z.matIdx.1 < i.1
  · simp only [hlt, ↓reduceDIte]
    by_cases hp1 : p.1 < i.1
    · simp only [hp1, ↓reduceIte, show (p = ⟨Z.matIdx.1, lt_trans hlt i.2⟩) ↔
        ((⟨p.1, by have := p.2; omega⟩ : Fin (obsKronExp d (m + 2))) = Z.matIdx)
        by simp [Fin.ext_iff]]
    · have hpne : p ≠ ⟨Z.matIdx.1, lt_trans hlt i.2⟩ := by simp only [ne_eq, Fin.ext_iff]; omega
      simp only [hpne, hp1, ↓reduceIte]
      by_cases hp2 : p.1 = i.1
      · simp only [hp2, ↓reduceIte, hVec]; congr 1; funext q
        simp only [show (⟨i.1 + q.1, by have := i.2; have := q.2; omega⟩ :
          Fin (obsKronExp d (m + 2))) ≠ Z.matIdx by simp only [ne_eq, Fin.ext_iff]; omega,
          ↓reduceIte]
      · simp only [hp2, show (⟨p.1 + (d - 1), by have := p.2; omega⟩ :
          Fin (obsKronExp d (m + 2))) ≠ Z.matIdx by simp only [ne_eq, Fin.ext_iff]; omega,
          ↓reduceIte]
  · simp only [hlt, ↓reduceDIte]
    by_cases hwin : Z.matIdx.1 < i.1 + d
    · simp only [hwin, ↓reduceDIte]
      by_cases hp1 : p.1 < i.1
      · simp only [show p ≠ i by simp only [ne_eq, Fin.ext_iff]; omega, hp1,
          show (⟨p.1, by have := p.2; omega⟩ : Fin (obsKronExp d (m + 2))) ≠ Z.matIdx
            by simp only [ne_eq, Fin.ext_iff]; omega, ↓reduceIte]
      · simp only [hp1, ↓reduceIte]
        by_cases hp2 : p.1 = i.1
        · simp only [Fin.ext hp2, ↓reduceIte]; ext row; rw [hMat]; congr 1; funext q
          by_cases hqs : q = ⟨Z.matIdx.1 - i.1, by omega⟩
          · rw [hqs, Function.update_self]
            simp only [show (⟨i.1 + (Z.matIdx.1 - i.1), by have := i.2; omega⟩ :
              Fin (obsKronExp d (m + 2))) = Z.matIdx by simp only [Fin.ext_iff]; omega, ↓reduceIte]
          · rw [Function.update_of_ne hqs]
            simp only [show (⟨i.1 + q.1, by have := i.2; have := q.2; omega⟩ :
              Fin (obsKronExp d (m + 2))) ≠ Z.matIdx from fun h ↦ hqs (by
                simp only [Fin.ext_iff] at h ⊢; omega), ↓reduceIte]
        · simp only [show p ≠ i from fun h ↦ hp2 (congr_arg Fin.val h), hp2,
            show (⟨p.1 + (d - 1), by have := p.2; omega⟩ : Fin (obsKronExp d (m + 2))) ≠ Z.matIdx
              by simp only [ne_eq, Fin.ext_iff]; omega, ↓reduceIte]
    · simp only [hwin, ↓reduceDIte]
      by_cases hp1 : p.1 < i.1
      · simp only [show p ≠ ⟨Z.matIdx.1 - (d - 1), by have := i.2; omega⟩
            by simp only [ne_eq, Fin.ext_iff]; omega, hp1,
          show (⟨p.1, by have := p.2; omega⟩ : Fin (obsKronExp d (m + 2))) ≠ Z.matIdx
            by simp only [ne_eq, Fin.ext_iff]; omega, ↓reduceIte]
      · simp only [hp1, ↓reduceIte]
        by_cases hp2 : p.1 = i.1
        · simp only [show p ≠ ⟨Z.matIdx.1 - (d - 1), by have := i.2; omega⟩
              by simp only [ne_eq, Fin.ext_iff]; omega, hp2, ↓reduceIte, hVec]; congr 1; funext q
          simp only [show (⟨i.1 + q.1, by have := i.2; have := q.2; omega⟩ :
            Fin (obsKronExp d (m + 2))) ≠ Z.matIdx by simp only [ne_eq, Fin.ext_iff]; omega,
            ↓reduceIte]
        · simp only [hp2, ↓reduceIte, show (p = ⟨Z.matIdx.1 - (d - 1), by have := i.2; omega⟩) ↔
            ((⟨p.1 + (d - 1), by have := p.2; omega⟩ : Fin (obsKronExp d (m + 2))) = Z.matIdx)
            by simp only [Fin.ext_iff]; omega]

private lemma kronVecTuple_mergeSlotTuple_colVec {d n : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (h𝒜 : IsAlmostSymmetric 𝒜) (hd : 1 ≤ d)
    {mergeVec : (Fin d → Fin n → ℝ) → (Fin n → ℝ)}
    {mergeMat : (Fin d → Fin n → ℝ) → Fin d → Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ}
    (hVec : ∀ w, mergeVec w = hpdsMultilinear 𝒜 w)
    (hMat : ∀ w s M row col,
      mergeMat w s M row col = hpdsMultilinear 𝒜 (Function.update w s (fun a ↦ M a col)) row)
    (m : ℕ) (Z : JacobianSlotTuple n (obsKronExp d (m + 2)))
    (i : Fin (obsKronExp d (m + 1))) (col : Fin n) :
    kronVecTuple ((mergeSlotTuple hd mergeVec mergeMat m Z i).colVec col) =
      obsStepMatTerm 𝒜 hd (obsKronExp d (m + 1)) i *ᵥ
        (kronVecTuple (Z.colVec col) ∘
          (finCongr (congr_arg (n ^ ·) (obsKronExp_succ d (m + 1)))).symm) := by
  let M := obsKronExp d (m + 1)
  have hlen : obsKronExp d (m + 2) = M + (d - 1) := obsKronExp_succ d (m + 1)
  ext u
  let vHat := (mergeSlotTuple hd mergeVec mergeMat m Z i).colVec col
  let vZ : Fin (M + (d - 1)) → Fin n → ℝ := fun p ↦ Z.colVec col (Fin.cast hlen.symm p)
  rw [kronVecTuple_split_at vHat i u]
  have hL1 : (fun p : Fin i.1 ↦ vHat ⟨p.1, by omega⟩) = fun p : Fin i.1 ↦ vZ ⟨p.1, by omega⟩ := by
    funext p; dsimp only [vHat]
    rw [mergeSlotTuple_colVec_eq hd hVec hMat m Z i col ⟨p.1, lt_trans p.2 i.2⟩]
    simp only [p.2, ↓reduceIte]; rfl
  have hL2 : vHat i =
      lastModeMatricize 𝒜 *ᵥ kronVecTuple (fun q : Fin d ↦ vZ ⟨i.1 + q.1, by omega⟩) := by
    rw [lastModeMatricize_mulVec_kronVecTuple h𝒜]; dsimp only [vHat]
    rw [mergeSlotTuple_colVec_eq hd hVec hMat m Z i col i]
    simp only [lt_self_iff_false, ↓reduceIte]; rfl
  have hL3 : (fun p : Fin (M - 1 - i.1) ↦ vHat ⟨i.1 + 1 + p.1, by omega⟩) =
      fun p : Fin (M - 1 - i.1) ↦ vZ ⟨i.1 + d + p.1, by omega⟩ := by
    funext p; dsimp only [vHat]
    rw [mergeSlotTuple_colVec_eq hd hVec hMat m Z i col ⟨i.1 + 1 + p.1, by omega⟩]
    have hnlt : ¬ (i.1 + 1 + p.1 < i.1) := by omega
    have hne : ¬ (i.1 + 1 + p.1 = i.1) := by omega
    simp only [hnlt, hne, ↓reduceIte]
    exact congr_arg (Z.colVec col) (Fin.ext (by dsimp; omega))
  let ec : Fin (n ^ (M + (d - 1))) ≃ Fin (n ^ i.1 * n ^ d * n ^ (M - 1 - i.1)) :=
    finCongr (obsStepMatTerm_col_eq hd n M i)
  have hrhs_sub :
      (obsStepMatTerm 𝒜 hd M i *ᵥ
        (kronVecTuple (Z.colVec col) ∘ (finCongr (congr_arg (n ^ ·) hlen)).symm)) u =
      (kronMat3 (1 : Matrix (Fin (n ^ i.1)) (Fin (n ^ i.1)) ℝ) (lastModeMatricize 𝒜)
        (1 : Matrix (Fin (n ^ (M - 1 - i.1))) (Fin (n ^ (M - 1 - i.1))) ℝ) *ᵥ
        (kronVecTuple vZ ∘ ec.symm)) (Fin.cast (kronPowJacobian_dim_eq n M i) u) := by
    rw [obsStepMatTerm_def]
    simp only [obsKroneckerMatPow_one, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [← ec.symm.sum_comp]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hvz : kronVecTuple (Z.colVec col)
        ((finCongr (congr_arg (n ^ ·) hlen)).symm (ec.symm w)) = kronVecTuple vZ (ec.symm w) :=
      (kronVecTuple_cast_len hlen (Z.colVec col) (congr_arg (n ^ ·) hlen) _).symm
    have hec : (finCongr (obsStepMatTerm_col_eq hd n M i)) (ec.symm w) = w :=
      ec.apply_symm_apply w
    simp only [Function.comp_apply, hec, hvz]; rfl
  have hvZ_split : kronVecTuple vZ ∘ ec.symm =
      kronVec3 (kronVecTuple (fun p : Fin i.1 ↦ vZ ⟨p.1, by omega⟩))
        (kronVecTuple (fun q : Fin d ↦ vZ ⟨i.1 + q.1, by omega⟩))
        (kronVecTuple (fun p : Fin (M - 1 - i.1) ↦ vZ ⟨i.1 + d + p.1, by omega⟩)) := by
    ext w
    have hi_col : M + (d - 1) = i.1 + d + (M - 1 - i.1) := by omega
    rw [Function.comp_apply,
      ← kronVecTuple_cast_len hi_col vZ (congr_arg (n ^ ·) hi_col) (ec.symm w), kronVecTuple_add3]
    rfl
  rw [hL1, hL2, hL3, hrhs_sub, hvZ_split, kronMat3_mulVec_kronVec3, Matrix.one_mulVec,
    Matrix.one_mulVec]

/-- Master inductive correctness theorem for `recursiveSlotJ`: whenever `mergeVec` and `mergeMat`
agree columnwise with `hpdsMultilinear 𝒜` for an almost symmetric tensor `𝒜`, `recursiveSlotJ`
evaluates `obsChainMat 𝒜 hd (m + 1)` on every `JacobianSlotTuple`. -/
theorem recursiveSlotJ_mulVec_single {d n : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (h𝒜 : IsAlmostSymmetric 𝒜) (hd : 1 ≤ d)
    {mergeVec : (Fin d → Fin n → ℝ) → (Fin n → ℝ)}
    {mergeMat : (Fin d → Fin n → ℝ) → Fin d → Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ}
    (hVec : ∀ w, mergeVec w = hpdsMultilinear 𝒜 w)
    (hMat : ∀ w s M row col,
      mergeMat w s M row col = hpdsMultilinear 𝒜 (Function.update w s (fun a ↦ M a col)) row)
    (m : ℕ) (Z : JacobianSlotTuple n (obsKronExp d (m + 1))) (col : Fin n) :
    recursiveSlotJ hd mergeVec mergeMat m Z *ᵥ Pi.single col 1 =
      obsChainMat 𝒜 hd (m + 1) *ᵥ kronVecTuple (Z.colVec col) := by
  induction m with
  | zero =>
    ext row
    rw [Matrix.mulVec_single_one, Matrix.col_apply, recursiveSlotJ, hMat, obsChainMat_one]
    have h1 : obsKronExp d (0 + 1) = d := by simpa using obsKronExp_one hd
    let ec : Fin (n ^ obsKronExp d (0 + 1)) ≃ Fin (n ^ d) := finCongr (congr_arg (n ^ ·) h1)
    have hrhs : ((lastModeMatricize 𝒜).submatrix id ec *ᵥ kronVecTuple (Z.colVec col)) row =
        (lastModeMatricize 𝒜 *ᵥ
          kronVecTuple (fun p : Fin d ↦ Z.colVec col (Fin.cast h1.symm p))) row := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      rw [← ec.symm.sum_comp]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hv : kronVecTuple (Z.colVec col) (ec.symm u) =
          kronVecTuple (fun p : Fin d ↦ Z.colVec col (Fin.cast h1.symm p)) u := by
        rw [← kronVecTuple_cast_len h1 (Z.colVec col) (congr_arg (n ^ ·) h1) (ec.symm u)]
        exact congr_arg _ (ec.apply_symm_apply u)
      simp only [ec.apply_symm_apply, hv]
    rw [hrhs, lastModeMatricize_mulVec_kronVecTuple h𝒜]
    congr 1; funext p
    by_cases hps : p = Fin.cast h1 Z.matIdx
    · rw [hps, Function.update_self]
      simp [JacobianSlotTuple.colVec, show Fin.cast h1.symm (Fin.cast h1 Z.matIdx) = Z.matIdx
        from Fin.ext rfl]
    · rw [Function.update_of_ne hps]
      have hpm : Fin.cast h1.symm p ≠ Z.matIdx :=
        fun h ↦ hps (Fin.ext (by simpa using congr_arg Fin.val h))
      simp [JacobianSlotTuple.colVec, hpm]
  | succ m ih =>
    rw [recursiveSlotJ, Matrix.sum_mulVec]
    simp_rw [ih, kronVecTuple_mergeSlotTuple_colVec h𝒜 hd hVec hMat]
    rw [← Matrix.mulVec_sum, ← Matrix.sum_mulVec, obsChainMat_succ 𝒜 hd (m + 1),
      ← Matrix.mulVec_mulVec]
    apply congr_arg (obsChainMat 𝒜 hd (m + 1) *ᵥ ·)
    ext u
    let ec : Fin (n ^ obsKronExp d (m + 2)) ≃ Fin (n ^ (obsKronExp d (m + 1) + (d - 1))) :=
      finCongr (congr_arg (n ^ ·) (obsKronExp_succ d (m + 1)))
    rw [obsMatrixF_def]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    rw [← ec.symm.sum_comp]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hec : (finCongr (congr_arg (n ^ ·) (obsKronExp_succ d (m + 1)))) (ec.symm w) = w :=
      ec.apply_symm_apply w
    simp only [Function.comp_apply, hec]; rfl

private lemma obsMatrix_of_recursiveSlotJ_eq {d n l : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (h𝒜 : IsAlmostSymmetric 𝒜) (hd : 1 ≤ d)
    {mergeVec : (Fin d → Fin n → ℝ) → (Fin n → ℝ)}
    {mergeMat : (Fin d → Fin n → ℝ) → Fin d → Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ}
    (hVec : ∀ w, mergeVec w = hpdsMultilinear 𝒜 w)
    (hMat : ∀ w s M row col,
      mergeMat w s M row col = hpdsMultilinear 𝒜 (Function.update w s (fun a ↦ M a col)) row)
    (C : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) :
    (Matrix.of fun (p : Fin n × Fin l) (j : Fin n) ↦ match p.1.1 with
      | 0 => C p.2 j
      | m + 1 => (C * ∑ q : Fin (obsKronExp d (m + 1)),
          recursiveSlotJ hd mergeVec mergeMat m
            (initJacobianSlotTuple (obsKronExp d (m + 1)) x q)) p.2 j) =
      obsMatrixTensor 𝒜 hd C x := by
  ext ⟨⟨r, hr⟩, i⟩ j
  cases r with
  | zero => exact (obsMatrixTensor_zero_block hr 𝒜 hd C x i j).symm
  | succ m =>
    change (C * ∑ q : Fin (obsKronExp d (m + 1)),
        recursiveSlotJ hd mergeVec mergeMat m
          (initJacobianSlotTuple (obsKronExp d (m + 1)) x q)) i j =
      (C * obsChainMat 𝒜 hd (m + 1) * kronPowJacobian (obsKronExp d (m + 1)) x) i j
    have hsum : (∑ q : Fin (obsKronExp d (m + 1)),
        recursiveSlotJ hd mergeVec mergeMat m
          (initJacobianSlotTuple (obsKronExp d (m + 1)) x q)) =
        obsChainMat 𝒜 hd (m + 1) * kronPowJacobian (obsKronExp d (m + 1)) x := by
      ext row col
      have hcol_l : (∑ q : Fin (obsKronExp d (m + 1)),
          recursiveSlotJ hd mergeVec mergeMat m
            (initJacobianSlotTuple (obsKronExp d (m + 1)) x q)) row col =
          ((∑ q : Fin (obsKronExp d (m + 1)), recursiveSlotJ hd mergeVec mergeMat m
            (initJacobianSlotTuple (obsKronExp d (m + 1)) x q)) *ᵥ Pi.single col 1) row := by
        rw [Matrix.mulVec_single_one, Matrix.col_apply]
      have hcol_r : (obsChainMat 𝒜 hd (m + 1) *
          kronPowJacobian (obsKronExp d (m + 1)) x) row col =
          ((obsChainMat 𝒜 hd (m + 1) * kronPowJacobian (obsKronExp d (m + 1)) x) *ᵥ
            Pi.single col 1) row := by rw [Matrix.mulVec_single_one, Matrix.col_apply]
      rw [hcol_l, hcol_r, Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, kronPowJacobian_def,
        Matrix.sum_mulVec, Matrix.mulVec_sum]
      simp only [Finset.sum_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [recursiveSlotJ_mulVec_single h𝒜 hd hVec hMat, kronVecTuple_initJacobianSlotTuple_colVec]
    rw [hsum, Matrix.mul_assoc]

/-- Updated matrix-slot index after contracting the contiguous $d$-slot window `[i, i + d)`. -/
def mergeSlotMatIdx {d : ℕ} (m : ℕ) (matIdx : Fin (obsKronExp d (m + 2)))
    (i : Fin (obsKronExp d (m + 1))) : Fin (obsKronExp d (m + 1)) :=
  have hlen : obsKronExp d (m + 2) = obsKronExp d (m + 1) + (d - 1) := obsKronExp_succ d (m + 1)
  if hlt : matIdx.1 < i.1 then ⟨matIdx.1, lt_trans hlt i.2⟩
  else if matIdx.1 < i.1 + d then i
  else ⟨matIdx.1 - (d - 1), by have := i.2; have := matIdx.2; omega⟩

/-- The matrix slot index of `mergeSlotTuple` equals `mergeSlotMatIdx`. -/
@[simp, grind =]
theorem mergeSlotTuple_matIdx {d n : ℕ} (hd : 1 ≤ d)
    (mergeVec : (Fin d → Fin n → ℝ) → (Fin n → ℝ))
    (mergeMat : (Fin d → Fin n → ℝ) → Fin d → Matrix (Fin n) (Fin n) ℝ →
      Matrix (Fin n) (Fin n) ℝ)
    (m : ℕ) (Z : JacobianSlotTuple n (obsKronExp d (m + 2)))
    (i : Fin (obsKronExp d (m + 1))) :
    (mergeSlotTuple hd mergeVec mergeMat m Z i).matIdx = mergeSlotMatIdx m Z.matIdx i := by
  dsimp only [mergeSlotTuple, mergeSlotMatIdx]; split_ifs <;> rfl

/-- Generic recursive scalar multiplication count of `recursiveSlotJ`, tracking single-window
vector cost `vecOps` and active-slot matrix cost `matOps` along `mergeSlotMatIdx`. -/
def recursiveSlotJOps {d : ℕ} (hd : 1 ≤ d) (vecOps : ℕ) (matOps : Fin d → ℕ) :
    (m : ℕ) → Fin (obsKronExp d (m + 1)) → ℕ
  | 0, matIdx =>
      have h01 : obsKronExp d (0 + 1) = d := by simpa using obsKronExp_one hd
      matOps (Fin.cast h01 matIdx)
  | m + 1, matIdx =>
      ∑ i : Fin (obsKronExp d (m + 1)),
        ((if matIdx.1 < i.1 then vecOps
          else if hwin : matIdx.1 < i.1 + d then matOps ⟨matIdx.1 - i.1, by omega⟩
          else vecOps) + recursiveSlotJOps hd vecOps matOps m (mergeSlotMatIdx m matIdx i))

private def obsTreeNodes (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => obsKronExp d (m + 1) * (1 + obsTreeNodes d m)

private def obsKronProd (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => obsKronExp d (m + 1) * obsKronProd d m

private lemma obsKronProd_pos (d : ℕ) : ∀ m : ℕ, 1 ≤ obsKronProd d m
  | 0 => le_rfl
  | m + 1 => Nat.one_le_iff_ne_zero.mpr <| Nat.mul_ne_zero
      (Nat.one_le_iff_ne_zero.mp (obsKronExp_pos d (m + 1)))
      (Nat.one_le_iff_ne_zero.mp (obsKronProd_pos d m))

private lemma obsTreeNodes_le_mul_obsKronProd (d : ℕ) :
    ∀ m : ℕ, obsTreeNodes d m ≤ (m + 1) * obsKronProd d m
  | 0 => by simp [obsTreeNodes, obsKronProd]
  | m + 1 => by
      calc obsTreeNodes d (m + 1)
          ≤ obsKronExp d (m + 1) * (obsKronProd d m + (m + 1) * obsKronProd d m) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add (obsKronProd_pos d m)
              (obsTreeNodes_le_mul_obsKronProd d m))
        _ = (m + 2) * (obsKronExp d (m + 1) * obsKronProd d m) := by ring
        _ = (m + 2) * obsKronProd d (m + 1) := rfl

private lemma obsKronExp_le_mul_of_le {d n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    obsKronExp d j ≤ (d + 1) * n := by
  rw [obsKronExp_def]
  calc (d - 1) * j + 1 ≤ d * n + n := Nat.add_le_add (Nat.mul_le_mul (Nat.sub_le d 1) hj) hn
    _ = (d + 1) * n := by ring

private lemma obsKronProd_succ_le {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ∀ m : ℕ, m + 1 ≤ n → obsKronProd d (m + 1) ≤ (d + 1) ^ (m + 1) * n ^ m
  | 0, _ => by
      simp only [obsKronProd, obsKronExp_one hd, Nat.zero_add, pow_one, pow_zero, mul_one]; omega
  | m + 1, hm => by
      calc obsKronProd d (m + 2) ≤ ((d + 1) * n) * ((d + 1) ^ (m + 1) * n ^ m) :=
            Nat.mul_le_mul (obsKronExp_le_mul_of_le hn hm) (obsKronProd_succ_le hd hn m (by omega))
        _ = (d + 1) ^ (m + 2) * n ^ (m + 1) := by ring

private lemma sum_obsTreeNodes_le (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (∑ m : Fin (n - 1), obsKronExp d (m.1 + 1) * obsTreeNodes d m.1) ≤
      2 * (d + 1) ^ (n - 1) * n ^ (n - 1) := by
  by_cases hn2 : 2 ≤ n
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn2
    have hsub : 2 + n' - 1 = n' + 1 := by omega
    let k := d + 1; let N := 2 + n'; have hk_pos : 1 ≤ k := by omega
    have hterm : ∀ m : ℕ, m ≤ n' →
        obsKronExp d (m + 1) * obsTreeNodes d m ≤ (m + 1) * k ^ (m + 1) * N ^ m := fun m _ ↦ by
      calc obsKronExp d (m + 1) * obsTreeNodes d m
          ≤ obsKronExp d (m + 1) * ((m + 1) * obsKronProd d m) :=
            Nat.mul_le_mul_left _ (obsTreeNodes_le_mul_obsKronProd d m)
        _ = (m + 1) * (obsKronExp d (m + 1) * obsKronProd d m) := by ring
        _ = (m + 1) * obsKronProd d (m + 1) := rfl
        _ ≤ (m + 1) * (k ^ (m + 1) * N ^ m) :=
            Nat.mul_le_mul_left _ (obsKronProd_succ_le hd (by omega) m (by omega))
        _ = (m + 1) * k ^ (m + 1) * N ^ m := by ring
    rw [← (finCongr hsub).symm.sum_comp, Fin.sum_univ_castSucc]
    have hlast : obsKronExp d (((finCongr hsub).symm (Fin.last n')).1 + 1) *
        obsTreeNodes d ((finCongr hsub).symm (Fin.last n')).1 ≤ k ^ (n' + 1) * N ^ (n' + 1) := by
      change obsKronExp d (n' + 1) * obsTreeNodes d n' ≤ _
      calc obsKronExp d (n' + 1) * obsTreeNodes d n' ≤ (n' + 1) * k ^ (n' + 1) * N ^ n' :=
            hterm n' le_rfl
        _ ≤ N * k ^ (n' + 1) * N ^ n' :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : n' + 1 ≤ N))
        _ = k ^ (n' + 1) * N ^ (n' + 1) := by rw [pow_succ]; ring
    have hinit : (∑ p : Fin n',
        obsKronExp d (((finCongr hsub).symm p.castSucc).1 + 1) *
          obsTreeNodes d ((finCongr hsub).symm p.castSucc).1) ≤ k ^ (n' + 1) * N ^ (n' + 1) := by
      rcases Nat.eq_zero_or_pos n' with rfl | _
      · simp
      · have hp_le : ∀ p : Fin n',
            obsKronExp d (p.1 + 1) * obsTreeNodes d p.1 ≤ k ^ n' * N ^ n' := fun p ↦ by
          have hk_p : k ^ (p.1 + 1) ≤ k ^ n' := Nat.pow_le_pow_right hk_pos p.2
          have hN_p : N * N ^ p.1 ≤ N ^ n' := by
            rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by omega) p.2
          calc obsKronExp d (p.1 + 1) * obsTreeNodes d p.1
              ≤ (p.1 + 1) * k ^ (p.1 + 1) * N ^ p.1 := hterm p.1 (by omega)
            _ ≤ N * k ^ n' * N ^ p.1 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega : p.1 + 1 ≤ N) hk_p)
            _ = k ^ n' * (N * N ^ p.1) := by ring
            _ ≤ k ^ n' * N ^ n' := Nat.mul_le_mul_left _ hN_p
        calc _ ≤ ∑ _ : Fin n', k ^ n' * N ^ n' := Finset.sum_le_sum fun p _ ↦ hp_le p
          _ = n' * (k ^ n' * N ^ n') := by simp
          _ = 1 * k ^ n' * (n' * N ^ n') := by ring
          _ ≤ k * k ^ n' * (N * N ^ n') := Nat.mul_le_mul (Nat.mul_le_mul_right _ hk_pos)
              (Nat.mul_le_mul_right _ (by omega : n' ≤ N))
          _ = k ^ (n' + 1) * N ^ (n' + 1) := by rw [pow_succ k, pow_succ N]; ring
    calc _ ≤ k ^ (n' + 1) * N ^ (n' + 1) + k ^ (n' + 1) * N ^ (n' + 1) := Nat.add_le_add hinit hlast
      _ = 2 * k ^ (2 + n' - 1) * N ^ (2 + n' - 1) := by rw [hsub]; ring
  · have hn1 : n = 1 := by omega
    subst hn1; simp

private lemma recursiveSlotJOps_le {d W : ℕ} (hd : 1 ≤ d) {vecOps : ℕ} {matOps : Fin d → ℕ}
    (hV : vecOps ≤ W) (hM : ∀ s : Fin d, matOps s ≤ W) :
    ∀ (m : ℕ) (matIdx : Fin (obsKronExp d (m + 1))),
      recursiveSlotJOps hd vecOps matOps m matIdx ≤ obsTreeNodes d m * W
  | 0, _ => by simpa only [recursiveSlotJOps, obsTreeNodes, one_mul] using hM _
  | m + 1, matIdx => by
      have hterm : ∀ i : Fin (obsKronExp d (m + 1)),
          ((if matIdx.1 < i.1 then vecOps
            else if hwin : matIdx.1 < i.1 + d then matOps ⟨matIdx.1 - i.1, by omega⟩
            else vecOps) + recursiveSlotJOps hd vecOps matOps m (mergeSlotMatIdx m matIdx i)) ≤
          W + obsTreeNodes d m * W := fun _ ↦ by
        refine Nat.add_le_add ?_ (recursiveSlotJOps_le hd hV hM m _)
        split_ifs <;> [exact hV; exact hM _; exact hV]
      calc recursiveSlotJOps hd vecOps matOps (m + 1) matIdx
          ≤ ∑ _ : Fin (obsKronExp d (m + 1)), (W + obsTreeNodes d m * W) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = obsKronExp d (m + 1) * (W + obsTreeNodes d m * W) := by simp
        _ = obsTreeNodes d (m + 1) * W := by simp [obsTreeNodes]; ring

private lemma observabilityOps_bound {d n l rMax p : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hr1 : 1 ≤ rMax) {vecOps : ℕ} {matOps : Fin d → ℕ}
    (hV : vecOps ≤ 3 * (d + 1) * n ^ 2 * rMax ^ p)
    (hM : ∀ s : Fin d, matOps s ≤ 3 * (d + 1) * n ^ 2 * rMax ^ p) :
    let tot := (∑ m : Fin (n - 1), ∑ q : Fin (obsKronExp d (m.1 + 1)),
      recursiveSlotJOps hd vecOps matOps m.1 q) + (n - 1) * l * n ^ 2
    tot ≤ 6 * (d + 1) ^ n * n ^ (n + 1) * rMax ^ p + (n - 1) * l * n ^ 2 ∧
      (l ≤ n → tot ≤ 7 * ((d + 1) ^ n * n ^ (n + 1) * rMax ^ p + l * n ^ 2)) := by
  intro tot; let W := 3 * (d + 1) * n ^ 2 * rMax ^ p
  have hsum : (∑ m : Fin (n - 1), ∑ q : Fin (obsKronExp d (m.1 + 1)),
      recursiveSlotJOps hd vecOps matOps m.1 q) ≤ 6 * (d + 1) ^ n * n ^ (n + 1) * rMax ^ p := by
    have hinner : ∀ m : Fin (n - 1),
        (∑ q : Fin (obsKronExp d (m.1 + 1)), recursiveSlotJOps hd vecOps matOps m.1 q) ≤
          obsKronExp d (m.1 + 1) * obsTreeNodes d m.1 * W := fun m ↦ by
      calc _ ≤ ∑ _ : Fin (obsKronExp d (m.1 + 1)), obsTreeNodes d m.1 * W :=
            Finset.sum_le_sum fun q _ ↦ recursiveSlotJOps_le hd hV hM m.1 q
        _ = obsKronExp d (m.1 + 1) * obsTreeNodes d m.1 * W := by simp [mul_assoc]
    have hpow : (d + 1) ^ (n - 1) * (d + 1) = (d + 1) ^ n := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨_, rfl⟩; simp [pow_succ]
    have hnpow : n ^ (n - 1) * n ^ 2 = n ^ (n + 1) := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨_, rfl⟩; simp [pow_succ]; ring
    calc _ ≤ ∑ m : Fin (n - 1), obsKronExp d (m.1 + 1) * obsTreeNodes d m.1 * W :=
          Finset.sum_le_sum fun m _ ↦ hinner m
      _ = (∑ m : Fin (n - 1), obsKronExp d (m.1 + 1) * obsTreeNodes d m.1) * W :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * (d + 1) ^ (n - 1) * n ^ (n - 1)) * W :=
          Nat.mul_le_mul_right W (sum_obsTreeNodes_le d n hd hn)
      _ = 6 * ((d + 1) ^ (n - 1) * (d + 1)) * (n ^ (n - 1) * n ^ 2) * rMax ^ p := by dsimp [W]; ring
      _ = 6 * (d + 1) ^ n * n ^ (n + 1) * rMax ^ p := by rw [hpow, hnpow]
  refine ⟨Nat.add_le_add_right hsum _, fun hl ↦ ?_⟩
  let A := (d + 1) ^ n * n ^ (n + 1) * rMax ^ p; let B := l * n ^ 2
  have hread : (n - 1) * l * n ^ 2 ≤ A + B := by
    by_cases hn2 : n ≤ 2
    · calc (n - 1) * l * n ^ 2 ≤ 1 * l * n ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = B := by dsimp [B]; ring
        _ ≤ A + B := Nat.le_add_left B A
    · have hk1 : 1 ≤ (d + 1) ^ n := Nat.one_le_pow n (d + 1) (by omega)
      have hr_pos : 1 ≤ rMax ^ p := Nat.one_le_pow p rMax hr1
      have hn4 : (n - 1) * l * n ^ 2 ≤ n ^ (n + 1) := by
        calc (n - 1) * l * n ^ 2 ≤ n * n * n ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le n 1) hl)
          _ = n ^ 4 := by ring
          _ ≤ n ^ (n + 1) := Nat.pow_le_pow_right hn (by omega)
      calc (n - 1) * l * n ^ 2 ≤ 1 * n ^ (n + 1) * 1 := by simpa using hn4
        _ ≤ A := Nat.mul_le_mul (Nat.mul_le_mul_right _ hk1) hr_pos
        _ ≤ A + B := Nat.le_add_right A B
  have hsumA : (∑ m : Fin (n - 1), ∑ q : Fin (obsKronExp d (m.1 + 1)),
      recursiveSlotJOps hd vecOps matOps m.1 q) ≤ 6 * A := by simpa [A, mul_assoc] using hsum
  calc tot ≤ 6 * A + (A + B) := Nat.add_le_add hsumA hread
    _ = 7 * A + B := by ring
    _ ≤ 7 * (A + B) := by omega

/-! ### 2. TTD-Based Observability Criterion and Complexity -/

/-- Mode-2 contraction of core `s` of a TT decomposition with the columns of an `n × n` matrix `M`,
giving a family of `r_s × r_{s+1}` matrices indexed by `col : Fin n`. -/
def ttCoreMode2Mat {d n : ℕ} {r : Fin (d + 2) → ℕ}
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ) (s : Fin d)
    (M : Matrix (Fin n) (Fin n) ℝ) (col : Fin n) :
    Matrix (Fin (r ⟨s.1, by omega⟩)) (Fin (r ⟨s.1 + 1, by omega⟩)) ℝ :=
  Matrix.of fun α β ↦ ∑ a : Fin n, T.cores s.castSucc α a β * M a col

/-- Right-to-left suffix contraction of TT cores `p, …, d - 1` with `v` against the last core
`T.cores (Fin.last d) · row 0`, producing an `r_p × n` matrix. -/
def ttContractSuffix {d n : ℕ} {r : Fin (d + 2) → ℕ} [NeZero (r (Fin.last (d + 1)))]
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ) (v : Fin d → Fin n → ℝ) :
    (p : ℕ) → (hp : p ≤ d) →
      Matrix (Fin (r ⟨p, Nat.lt_succ_of_le (hp.trans (Nat.le_succ d))⟩)) (Fin n) ℝ
  | p, hp =>
      if hlt : p < d then
        ttCoreMode2Vec T ⟨p, Nat.lt_succ_of_lt hlt⟩ (v ⟨p, hlt⟩) *
          ttContractSuffix T v (p + 1) hlt
      else
        have hpd : p = d := by omega
        Matrix.of fun α row ↦
          T.cores (Fin.last d) (Fin.cast (by subst hpd; rfl) α) row
            ⟨0, NeZero.pos (r (Fin.last (d + 1)))⟩
  termination_by p _ => d - p

private lemma ttContractPrefix_mul_ttContractSuffix {d n : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r 0)] [NeZero (r (Fin.last (d + 1)))]
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ) (v : Fin d → Fin n → ℝ)
    (p : ℕ) (hp : p ≤ d) (row : Fin n) :
    (ttContractPrefix T v p hp * ttContractSuffix T v p hp) ⟨0, NeZero.pos (r 0)⟩ row =
      ttdMultilinearEval T v row := by
  induction hk : d - p generalizing p with
  | zero =>
    have hpd : p = d := by omega
    subst hpd
    rw [ttContractSuffix, dite_eq_right (Nat.lt_irrefl p), Matrix.mul_apply, ttdMultilinearEval_def]
    rfl
  | succ k ih =>
    have hlt : p < d := by omega
    rw [ttContractSuffix, dite_eq_left hlt, ← Matrix.mul_assoc, ← ttContractPrefix_succ]
    exact ih (p + 1) hlt (by omega)

/-- Single-window TTD matrix contraction contracting core `s` with `M`, prefix cores `< s` via
`ttContractPrefix`, and suffix cores `> s` via `ttContractSuffix`. -/
def ttdMergeMatWindow {d n : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (T : ExactTTD (n := fun _ : Fin (d + 1) ↦ n) 𝒜) (w : Fin d → Fin n → ℝ) (s : Fin d)
    (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let _ : NeZero (T.ranks (Fin.last (d + 1))) := ⟨by rw [T.rank_last]; exact one_ne_zero⟩
  let pref := ttContractPrefix T.tt w s.1 s.2.le
  let suff := ttContractSuffix T.tt w (s.1 + 1) s.2
  have h0 : T.ranks ⟨0, Nat.zero_lt_succ (d + 1)⟩ = 1 := T.rank_zero
  Matrix.of fun row col ↦
    ((pref * ttCoreMode2Mat T.tt s M col) * suff) ⟨0, by omega⟩ row

private lemma ttContractPrefix_congr_lt {d n : ℕ} {r : Fin (d + 2) → ℕ}
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    {v₁ v₂ : Fin d → Fin n → ℝ} (m : ℕ) (hm : m ≤ d)
    (h : ∀ q : Fin d, q.1 < m → v₁ q = v₂ q) :
    ttContractPrefix T v₁ m hm = ttContractPrefix T v₂ m hm := by
  induction m with
  | zero => rw [ttContractPrefix_zero, ttContractPrefix_zero]
  | succ m ih =>
    rw [ttContractPrefix_succ, ttContractPrefix_succ,
      ih (Nat.le_of_succ_le hm) (fun q hq ↦ h q (Nat.lt_succ_of_lt hq)),
      h ⟨m, hm⟩ (Nat.lt_succ_self m)]

private lemma ttContractSuffix_congr_ge {d n : ℕ} {r : Fin (d + 2) → ℕ}
    [NeZero (r (Fin.last (d + 1)))]
    (T : TensorTrain.TTDecomposition (d + 1) (fun _ ↦ n) r ℝ)
    {v₁ v₂ : Fin d → Fin n → ℝ} (p : ℕ) (hp : p ≤ d)
    (h : ∀ q : Fin d, p ≤ q.1 → v₁ q = v₂ q) :
    ttContractSuffix T v₁ p hp = ttContractSuffix T v₂ p hp := by
  induction hk : d - p generalizing p with
  | zero =>
    have hpd : p = d := by omega
    subst hpd
    rw [ttContractSuffix, ttContractSuffix, dite_eq_right (Nat.lt_irrefl p),
      dite_eq_right (Nat.lt_irrefl p)]
  | succ k ih =>
    have hlt : p < d := by omega
    rw [ttContractSuffix, ttContractSuffix, dite_eq_left hlt, dite_eq_left hlt,
      h ⟨p, hlt⟩ le_rfl, ih (p + 1) hlt (fun q hq ↦ h q (Nat.le_of_succ_le hq)) (by omega)]

/-- Columnwise agreement of `ttdMergeMatWindow` with `hpdsMultilinear 𝒜`. -/
theorem ttdMergeMatWindow_apply {d n : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (T : ExactTTD (n := fun _ : Fin (d + 1) ↦ n) 𝒜) (w : Fin d → Fin n → ℝ) (s : Fin d)
    (M : Matrix (Fin n) (Fin n) ℝ) (row col : Fin n) :
    ttdMergeMatWindow T w s M row col =
      hpdsMultilinear 𝒜 (Function.update w s (fun a ↦ M a col)) row := by
  let _ : NeZero (T.ranks 0) := ⟨by rw [T.rank_zero]; exact one_ne_zero⟩
  let _ : NeZero (T.ranks (Fin.last (d + 1))) := ⟨by rw [T.rank_last]; exact one_ne_zero⟩
  dsimp only [ttdMergeMatWindow, Matrix.of_apply]
  let v' := Function.update w s (fun a ↦ M a col)
  have hpref : ttContractPrefix T.tt w s.1 s.2.le = ttContractPrefix T.tt v' s.1 s.2.le :=
    ttContractPrefix_congr_lt T.tt s.1 s.2.le fun q hq ↦
      (Function.update_of_ne (fun h ↦ by subst h; exact Nat.lt_irrefl _ hq) _ _).symm
  have hsuff : ttContractSuffix T.tt w (s.1 + 1) s.2 =
      ttContractSuffix T.tt v' (s.1 + 1) s.2 :=
    ttContractSuffix_congr_ge T.tt (s.1 + 1) s.2 fun q hq ↦
      (Function.update_of_ne (fun h ↦ by subst h; omega) _ _).symm
  have hcore : ttCoreMode2Mat T.tt s M col =
      ttCoreMode2Vec T.tt ⟨s.1, Nat.lt_succ_of_lt s.2⟩ (v' s) := by
    ext α β; rw [ttCoreMode2Vec_apply]
    simp only [ttCoreMode2Mat, Matrix.of_apply, v', Function.update_self]; rfl
  have hstep : ttContractPrefix T.tt v' s.1 s.2.le *
      ttCoreMode2Vec T.tt ⟨s.1, Nat.lt_succ_of_lt s.2⟩ (v' s) =
      ttContractPrefix T.tt v' (s.1 + 1) s.2 :=
    (ttContractPrefix_succ T.tt v' s.1 s.2).symm
  rw [hpref, hsuff, hcore, hstep, ttContractPrefix_mul_ttContractSuffix,
    ttdMultilinearEval_eq_hpdsMultilinear, T.eval_eq]

/-- TTD-based `RecursiveJ` contraction computing $J_{m+1}(\mathcal{Z}_{L(m+1)})$ directly from the
TT cores of `T : ExactTTD 𝒜` without forming $\mathscr{A}$ or $\mathbf{F}_j$. -/
def ttdRecursiveJ {d n : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (T : ExactTTD (n := fun _ : Fin (d + 1) ↦ n) 𝒜) (hd : 1 ≤ d) :
    (m : ℕ) → JacobianSlotTuple n (obsKronExp d (m + 1)) → Matrix (Fin n) (Fin n) ℝ :=
  let _ : NeZero (T.ranks 0) := ⟨by rw [T.rank_zero]; exact one_ne_zero⟩
  let _ : NeZero (T.ranks (Fin.last (d + 1))) := ⟨by rw [T.rank_last]; exact one_ne_zero⟩
  recursiveSlotJ hd (ttdMultilinearEval T.tt) (ttdMergeMatWindow T)

/-- TTD-based state-dependent observability matrix $\mathbf{O}_{\mathrm{TTD}}(x) \in
\mathbb{R}^{(n \times l) \times n}$ assembled from `C` and `ttdRecursiveJ`. -/
def obsMatrixTTD {d n l : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (T : ExactTTD (n := fun _ : Fin (d + 1) ↦ n) 𝒜) (hd : 1 ≤ d)
    (C : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) : Matrix (Fin n × Fin l) (Fin n) ℝ :=
  Matrix.of fun p j ↦ match p.1.1 with
    | 0 => C p.2 j
    | m + 1 => (C * ∑ q : Fin (obsKronExp d (m + 1)),
        ttdRecursiveJ T hd m (initJacobianSlotTuple (obsKronExp d (m + 1)) x q)) p.2 j

/-- Definitional unfolding of `obsMatrixTTD`. -/
theorem obsMatrixTTD_def {d n l : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (T : ExactTTD (n := fun _ : Fin (d + 1) ↦ n) 𝒜) (hd : 1 ≤ d)
    (C : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) :
    obsMatrixTTD T hd C x = Matrix.of fun p j ↦ match p.1.1 with
      | 0 => C p.2 j
      | m + 1 => (C * ∑ q : Fin (obsKronExp d (m + 1)),
          ttdRecursiveJ T hd m (initJacobianSlotTuple (obsKronExp d (m + 1)) x q)) p.2 j := rfl

/-- **Exact Matrix Equality (`\mathbf{O}_{\mathrm{TTD}}(x) = \mathbf{O}(x)`)**: for every almost
symmetric dynamic tensor $\mathscr{A}$ of order $k = d + 1 \ge 2$ (`1 ≤ d`) and exact TTD `T`,
`obsMatrixTTD T hd C x` equals `obsMatrixTensor 𝒜 hd C x` (and hence `nonlinearObsMatrix`). -/
theorem obsMatrixTTD_eq_obsMatrixTensor {d n l : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (h𝒜 : IsAlmostSymmetric 𝒜) (T : ExactTTD (n := fun _ : Fin (d + 1) ↦ n) 𝒜) (hd : 1 ≤ d)
    (C : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) :
    obsMatrixTTD T hd C x = obsMatrixTensor 𝒜 hd C x := by
  let _ : NeZero (T.ranks 0) := ⟨by rw [T.rank_zero]; exact one_ne_zero⟩
  let _ : NeZero (T.ranks (Fin.last (d + 1))) := ⟨by rw [T.rank_last]; exact one_ne_zero⟩
  have hVec : ∀ w, ttdMultilinearEval T.tt w = hpdsMultilinear 𝒜 w := by
    intro w; rw [ttdMultilinearEval_eq_hpdsMultilinear, T.eval_eq]
  exact obsMatrix_of_recursiveSlotJ_eq h𝒜 hd hVec (ttdMergeMatWindow_apply T) C x

/-- **TTD-Based HPDS Observability Criterion**: for a complete HPDS with almost symmetric dynamic
tensor $\mathscr{A}$ of order $k = d + 1 \ge 2$ (`1 ≤ d`) and exact TTD `T` on an open state set
$M \subseteq \mathbb{R}^n$, local weak observability holds on an open dense subset of $M$ if and
only if $\{x \in M \mid \mathrm{rank}(\mathbf{O}_{\mathrm{TTD}}(x)) = n\}$ is open and dense in
$M$. -/
theorem cor_4_10_ttd_observability {d n l : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (h𝒜 : IsAlmostSymmetric 𝒜) (T : ExactTTD (n := fun _ : Fin (d + 1) ↦ n) 𝒜) (hd : 1 ≤ d)
    (C : Matrix (Fin l) (Fin n) ℝ) {M : Set (Fin n → ℝ)}
    (hM : IsOpen M) (hcomp : IsCompleteHPDSOn 𝒜 M) :
    (∃ D, Dynamics.IsOpenDenseIn D M ∧ ∀ x ∈ D, IsHPDSLocallyWeaklyObservableAt 𝒜 C M x) ↔
      Dynamics.IsOpenDenseIn {x ∈ M | (obsMatrixTTD T hd C x).rank = n} M := by
  rw [prop_4_9_observability 𝒜 hd C hM hcomp]
  simp only [obsMatrixTTD_eq_obsMatrixTensor h𝒜 T hd C]

/-- Scalar multiplication count of a single TTD vector-window contraction `ttdMultilinearEval`. -/
def ttdVecWindowOps (d n : ℕ) (r : Fin (d + 2) → ℕ) : ℕ :=
  (∑ p : Fin d, r ⟨p.1, by omega⟩ * n * r ⟨p.1 + 1, by omega⟩) +
    (∑ p : Fin d, r ⟨p.1, by omega⟩ * r ⟨p.1 + 1, by omega⟩) + r ⟨d, by omega⟩ * n

/-- Scalar multiplication count of a single TTD matrix-window contraction `ttdMergeMatWindow` at
slot `s : Fin d`. -/
def ttdMatWindowOps (d n : ℕ) (r : Fin (d + 2) → ℕ) (s : Fin d) : ℕ :=
  (∑ p : Fin d, if p = s then r ⟨p.1, by omega⟩ * n ^ 2 * r ⟨p.1 + 1, by omega⟩
      else r ⟨p.1, by omega⟩ * n * r ⟨p.1 + 1, by omega⟩) +
    (∑ p : Fin d, n * r ⟨p.1, by omega⟩ * r ⟨p.1 + 1, by omega⟩) + r ⟨d, by omega⟩ * n ^ 2

/-- Total scalar multiplication count for assembling $\mathbf{O}_{\mathrm{TTD}}(x)$ across all
nonlinear row blocks $r = 1, \dots, n - 1$, including the $C \in \mathbb{R}^{l \times n}$ readout
multiplications. -/
def ttdObservabilityOps {d n : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (T : ExactTTD (n := fun _ : Fin (d + 1) ↦ n) 𝒜) (hd : 1 ≤ d) (l : ℕ) : ℕ :=
  (∑ m : Fin (n - 1), ∑ q : Fin (obsKronExp d (m.1 + 1)),
    recursiveSlotJOps hd (ttdVecWindowOps d n T.ranks) (ttdMatWindowOps d n T.ranks) m.1 q) +
    (n - 1) * l * n ^ 2

private lemma ttdWindowOps_le {d n rMax : ℕ} {r : Fin (d + 2) → ℕ}
    (hn : 1 ≤ n) (hr1 : 1 ≤ rMax) (hr : ∀ p : Fin (d + 2), r p ≤ rMax) :
    ttdVecWindowOps d n r ≤ 3 * (d + 1) * n ^ 2 * rMax ^ 2 ∧
      ∀ s : Fin d, ttdMatWindowOps d n r s ≤ 3 * (d + 1) * n ^ 2 * rMax ^ 2 := by
  have hn_sq : n ≤ n ^ 2 := by nlinarith
  have h1_sq : 1 ≤ n ^ 2 := by nlinarith
  have hr_sq : r ⟨d, by omega⟩ ≤ rMax ^ 2 := by
    calc r ⟨d, by omega⟩ ≤ rMax * 1 := by simp [hr]
      _ ≤ rMax * rMax := Nat.mul_le_mul_left rMax hr1
      _ = rMax ^ 2 := by ring
  let X := n ^ 2 * rMax ^ 2
  have hlin : d * X + d * X + 3 * X ≤ 3 * (d + 1) * n ^ 2 * rMax ^ 2 := by
    calc d * X + d * X + 3 * X = (2 * d + 3) * X := by ring
      _ ≤ (3 * (d + 1)) * X := Nat.mul_le_mul_right X (by omega)
      _ = 3 * (d + 1) * n ^ 2 * rMax ^ 2 := by dsimp [X]; ring
  refine ⟨?_, fun s ↦ ?_⟩
  · have hs1 : (∑ p : Fin d, r ⟨p.1, by omega⟩ * n * r ⟨p.1 + 1, by omega⟩) ≤ d * X := by
      calc _ ≤ ∑ _ : Fin d, rMax * n ^ 2 * rMax :=
            Finset.sum_le_sum fun _ _ ↦ Nat.mul_le_mul (Nat.mul_le_mul (hr _) hn_sq) (hr _)
        _ = d * (rMax * n ^ 2 * rMax) := by simp
        _ = d * X := by dsimp [X]; ring
    have hs2 : (∑ p : Fin d, r ⟨p.1, by omega⟩ * r ⟨p.1 + 1, by omega⟩) ≤ d * X := by
      calc _ ≤ ∑ _ : Fin d, n ^ 2 * (rMax * rMax) := Finset.sum_le_sum fun p _ ↦ by
            calc r ⟨p.1, by omega⟩ * r ⟨p.1 + 1, by omega⟩
                ≤ 1 * (rMax * rMax) := by rw [one_mul]; exact Nat.mul_le_mul (hr _) (hr _)
              _ ≤ n ^ 2 * (rMax * rMax) := Nat.mul_le_mul_right _ h1_sq
        _ = d * (n ^ 2 * (rMax * rMax)) := by simp
        _ = d * X := by dsimp [X]; ring
    have hs3 : r ⟨d, by omega⟩ * n ≤ 3 * X := by
      calc r ⟨d, by omega⟩ * n ≤ rMax ^ 2 * n ^ 2 := Nat.mul_le_mul hr_sq hn_sq
        _ = 1 * X := by dsimp [X]; ring
        _ ≤ 3 * X := Nat.mul_le_mul_right X (by omega)
    exact (Nat.add_le_add (Nat.add_le_add hs1 hs2) hs3).trans hlin
  · have hs1 : (∑ p : Fin d, if p = s then r ⟨p.1, by omega⟩ * n ^ 2 * r ⟨p.1 + 1, by omega⟩
        else r ⟨p.1, by omega⟩ * n * r ⟨p.1 + 1, by omega⟩) ≤ d * X := by
      calc _ ≤ ∑ _ : Fin d, rMax * n ^ 2 * rMax := Finset.sum_le_sum fun _ _ ↦ by
            split_ifs <;> [exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (hr _)) (hr _);
              exact Nat.mul_le_mul (Nat.mul_le_mul (hr _) hn_sq) (hr _)]
        _ = d * (rMax * n ^ 2 * rMax) := by simp
        _ = d * X := by dsimp [X]; ring
    have hs2 : (∑ p : Fin d, n * r ⟨p.1, by omega⟩ * r ⟨p.1 + 1, by omega⟩) ≤ d * X := by
      calc _ ≤ ∑ _ : Fin d, n ^ 2 * rMax * rMax :=
            Finset.sum_le_sum fun _ _ ↦ Nat.mul_le_mul (Nat.mul_le_mul hn_sq (hr _)) (hr _)
        _ = d * (n ^ 2 * rMax * rMax) := by simp
        _ = d * X := by dsimp [X]; ring
    have hs3 : r ⟨d, by omega⟩ * n ^ 2 ≤ 3 * X := by
      calc r ⟨d, by omega⟩ * n ^ 2 ≤ rMax ^ 2 * n ^ 2 := Nat.mul_le_mul_right _ hr_sq
        _ = 1 * X := by dsimp [X]; ring
        _ ≤ 3 * X := Nat.mul_le_mul_right X (by omega)
    exact (Nat.add_le_add (Nat.add_le_add hs1 hs2) hs3).trans hlin

/-- **Arithmetic complexity bound for TTD observability matrix construction**:
when `k = d + 1`, `1 ≤ d`, `1 ≤ n`, `1 ≤ rMax`, and every TT-rank `T.ranks p ≤ rMax`, the total
operation count `ttdObservabilityOps T hd l` satisfies the unrestricted bound
`6 * k ^ n * n ^ (n + 1) * rMax ^ 2 + (n - 1) * l * n ^ 2` for all `l`, and when `l ≤ n` satisfies
`ttdObservabilityOps T hd l ≤ 7 * (k ^ n * n ^ (n + 1) * rMax ^ 2 + l * n ^ 2)`. -/
theorem remark_4_11_ttd_observability_ops {d n rMax : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (T : ExactTTD (n := fun _ : Fin (d + 1) ↦ n) 𝒜) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hr1 : 1 ≤ rMax) (hr : ∀ p : Fin (d + 2), T.ranks p ≤ rMax) (l : ℕ) :
    let k := d + 1
    ttdObservabilityOps T hd l ≤ 6 * k ^ n * n ^ (n + 1) * rMax ^ 2 + (n - 1) * l * n ^ 2 ∧
      (l ≤ n → ttdObservabilityOps T hd l ≤
        7 * (k ^ n * n ^ (n + 1) * rMax ^ 2 + l * n ^ 2)) := by
  obtain ⟨hV, hM⟩ := ttdWindowOps_le hn hr1 hr
  exact observabilityOps_bound (l := l) (p := 2) hd hn hr1 hV hM

/-! ### 3. HTD-Based Observability Criterion and Complexity -/

/-- Row height of the bottom-up HTD matrix contraction at a subtree `t : HTDTree (d + 1)` when
input mode `s.castSucc` carries an `n × n` matrix and output mode `Fin.last d` carries `U_k`. -/
def htdMatRowDim (d n : ℕ) (s : Fin d) : HTDTree (d + 1) → ℕ
  | .leaf p => if p = Fin.last d then n else if p = s.castSucc then n else 1
  | .branch l r => htdMatRowDim d n s l * htdMatRowDim d n s r

/-- Bottom-up HTD tree matrix contraction propagating leaf contractions `(w q)ᵀ U_q` (`1 × r_q`),
`Mᵀ U_s` (`n × r_s`), and `U_k` (`n × r_k`) upward via `(U_l ⊗ U_r) * B_Q`. -/
def htdMatNodeContract {d n : ℕ} (w : Fin d → Fin n → ℝ) (s : Fin d)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    {t : HTDTree (d + 1)} → {ranks : HTDRanks t} → HTDFactors (d + 1) (fun _ ↦ n) t ranks →
      Matrix (Fin (htdMatRowDim d n s t)) (Fin (ranks .here)) ℝ
  | .leaf p, _, .leaf _ _ U =>
      if hp1 : p = Fin.last d then U.submatrix (finCongr (by simp [htdMatRowDim, hp1])) id
      else if hp2 : p = s.castSucc then
        (Mᵀ * U).submatrix (finCongr (by simp [htdMatRowDim, hp2])) id
      else
        have hlt : p.1 < d := by
          have := p.2; have : p.1 ≠ d := fun heq ↦ hp1 (Fin.ext heq); omega
        ((Matrix.of fun (_ : Fin 1) a ↦ w ⟨p.1, hlt⟩ a) * U).submatrix
          (finCongr (by simp [htdMatRowDim, hp1, hp2])) id
  | .branch _ _, _, .branch _ fL fR B =>
      kroneckerMat (htdMatNodeContract w s M fL) (htdMatNodeContract w s M fR) * B

/-- Boolean flag recording whether output mode `Fin.last d` precedes active input mode `s.castSucc`
in the leaf order of `t : HTDTree (d + 1)`. -/
def htdLastPrecedesSlot {d : ℕ} (s : Fin d) : HTDTree (d + 1) → Bool
  | .leaf _ => false
  | .branch l r => (decide (Fin.last d ∈ l.modes) && decide (s.castSucc ∈ r.modes)) ||
      htdLastPrecedesSlot s l || htdLastPrecedesSlot s r

/-- Reshapes a length-`(n * n)` HTD root vector into an `n × n` matrix, selecting row-major
`(row, col)` when `Fin.last d` precedes `s.castSucc` and column-major `(col, row)` otherwise. -/
def htdRootReshape {n : ℕ} (rowMajor : Bool) (v : Fin (n * n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun row col ↦
    v (if rowMajor then finMulEquiv n n (row, col) else finMulEquiv n n (col, row))

private lemma htdMatRowDim_cases {d n : ℕ} (s : Fin d) (t : HTDTree (d + 1)) (ht : t.modes.Nodup) :
    htdMatRowDim d n s t =
      if Fin.last d ∈ t.modes then if s.castSucc ∈ t.modes then n * n else n
      else if s.castSucc ∈ t.modes then n else 1 := by
  have hne_modes : s.castSucc ≠ Fin.last d := by
    intro h; have := congr_arg Fin.val h; simp only [Fin.val_castSucc, Fin.val_last] at this
    exact Nat.ne_of_lt s.2 this
  induction t with
  | leaf p =>
    simp only [htdMatRowDim, HTDTree.modes_leaf, List.mem_singleton]
    by_cases hp1 : p = Fin.last d
    · subst hp1; simp [hne_modes]
    · by_cases hp2 : p = s.castSucc
      · subst hp2; simp [hne_modes.symm]
      · simp [hp1, hp2, Ne.symm hp1, Ne.symm hp2]
  | branch l r ihl ihr =>
    obtain ⟨hl_nd, hr_nd, hdisj⟩ := List.nodup_append.mp ht
    simp only [htdMatRowDim, HTDTree.modes_branch, List.mem_append, ihl hl_nd, ihr hr_nd]
    by_cases hLl : Fin.last d ∈ l.modes
    · have hLr : Fin.last d ∉ r.modes := fun hm ↦ hdisj _ hLl _ hm rfl
      by_cases hSl : s.castSucc ∈ l.modes
      · simp [hLl, hLr, hSl, show s.castSucc ∉ r.modes from fun hm ↦ hdisj _ hSl _ hm rfl]
      · by_cases hSr : s.castSucc ∈ r.modes <;> simp [hLl, hLr, hSl, hSr]
    · by_cases hLr : Fin.last d ∈ r.modes <;> by_cases hSl : s.castSucc ∈ l.modes <;>
        by_cases hSr : s.castSucc ∈ r.modes <;>
        first | exact False.elim (hdisj _ hSl _ hSr rfl) | simp [hLl, hLr, hSl, hSr]

/-- For every valid dimension tree `t : HTDTree (d + 1)`, `htdMatRowDim d n s t = n * n`. -/
theorem htdMatRowDim_valid {d n : ℕ} (s : Fin d) {t : HTDTree (d + 1)} (ht : t.IsValid) :
    htdMatRowDim d n s t = n * n := by
  simp only [htdMatRowDim_cases s t ht.1, ht.2 (Fin.last d), ht.2 s.castSucc, ↓reduceIte]

/-- Single-window HTD matrix contraction computing $\hat{z} = \phi(\cdots) \in
\mathbb{R}^{n \times n}$ over any exact hierarchical Tucker decomposition `H : ExactHTD 𝒜`. -/
def htdMergeMatWindow {d n : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD (n := fun _ : Fin (d + 1) ↦ n) 𝒜) (w : Fin d → Fin n → ℝ) (s : Fin d)
    (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let rootMat := htdMatNodeContract w s M H.factors
  let rootCol : Fin (H.ranks .here) := ⟨0, by rw [H.root_rank_one]; exact Nat.zero_lt_one⟩
  htdRootReshape (htdLastPrecedesSlot s H.tree)
    (fun u ↦ rootMat (Fin.cast (htdMatRowDim_valid s H.valid_tree).symm u) rootCol)

private def htdMatRowIdx {d n : ℕ} (s : Fin d) (row col : Fin n) :
    (t : HTDTree (d + 1)) → Fin (htdMatRowDim d n s t)
  | .leaf p =>
      if hp1 : p = Fin.last d then Fin.cast (by simp [htdMatRowDim, hp1]) row
      else if hp2 : p = s.castSucc then Fin.cast (by simp [htdMatRowDim, hp2]) col
      else Fin.cast (by simp [htdMatRowDim, hp1, hp2]) (0 : Fin 1)
  | .branch l r =>
      finMulEquiv (htdMatRowDim d n s l) (htdMatRowDim d n s r)
        (htdMatRowIdx s row col l, htdMatRowIdx s row col r)

private lemma htdMatNodeContract_row_eq_htdBasisContract {d n : ℕ}
    (w : Fin d → Fin n → ℝ) (s : Fin d) (M : Matrix (Fin n) (Fin n) ℝ) (row col : Fin n) :
    ∀ {t : HTDTree (d + 1)} {ranks : HTDRanks t}
      (f : HTDFactors (d + 1) (fun _ ↦ n) t ranks) (α : Fin (ranks .here)),
      htdMatNodeContract w s M f (htdMatRowIdx s row col t) α =
        htdBasisContract f
          (Fin.snoc (Function.update w s (fun a ↦ M a col)) (Pi.single row 1)) α
  | .leaf p, _, .leaf _ _ U, α => by
    let vTest : Fin (d + 1) → Fin n → ℝ :=
      Fin.snoc (Function.update w s (fun a ↦ M a col)) (Pi.single row 1)
    change (if hp1 : p = Fin.last d then
        U.submatrix (finCongr (by simp [htdMatRowDim, hp1])) id
      else if hp2 : p = s.castSucc then
        (Mᵀ * U).submatrix (finCongr (by simp [htdMatRowDim, hp2])) id
      else
        ((Matrix.of fun (_ : Fin 1) a ↦
          w ⟨p.1, by have := p.2; have : p.1 ≠ d := fun heq ↦ hp1 (Fin.ext heq); omega⟩ a) *
            U).submatrix (finCongr (by simp [htdMatRowDim, hp1, hp2])) id)
        (if hp1 : p = Fin.last d then Fin.cast (by simp [htdMatRowDim, hp1]) row
         else if hp2 : p = s.castSucc then Fin.cast (by simp [htdMatRowDim, hp2]) col
         else Fin.cast (by simp [htdMatRowDim, hp1, hp2]) (0 : Fin 1)) α =
      ∑ i : Fin n, U i α * vTest p i
    by_cases hp1 : p = Fin.last d
    · subst hp1
      simp only [↓reduceDIte, Matrix.submatrix_apply, finCongr_apply, Fin.cast_cast,
        Fin.cast_eq_self, id_eq, vTest, Fin.snoc_last, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · simp only [hp1, ↓reduceDIte]
      by_cases hp2 : p = s.castSucc
      · subst hp2
        simp only [↓reduceDIte, Matrix.submatrix_apply, finCongr_apply, Fin.cast_cast,
          Fin.cast_eq_self, id_eq, Matrix.mul_apply, Matrix.transpose_apply, vTest,
          Fin.snoc_castSucc, Function.update_self]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      · simp only [hp2, ↓reduceDIte, Matrix.submatrix_apply, finCongr_apply, Fin.cast_cast,
          Fin.cast_eq_self, id_eq, Matrix.mul_apply, Matrix.of_apply]
        let q0 : Fin d := ⟨p.1, by
          have := p.2; have : p.1 ≠ d := fun heq ↦ hp1 (Fin.ext heq); omega⟩
        have hp_eq : p = q0.castSucc := Fin.ext rfl
        have hq_ne : q0 ≠ s := fun hq ↦ hp2 (hp_eq.trans (congr_arg _ hq))
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hv : vTest p a = w q0 a := by
          dsimp only [vTest]; rw [hp_eq, Fin.snoc_castSucc, Function.update_of_ne hq_ne]
        change w q0 a * U a α = U a α * vTest p a
        rw [hv, mul_comm]
  | .branch l r, ranks, .branch _ fL fR B, α => by
    let vTest : Fin (d + 1) → Fin n → ℝ :=
      Fin.snoc (Function.update w s (fun a ↦ M a col)) (Pi.single row 1)
    change (kroneckerMat (htdMatNodeContract w s M fL) (htdMatNodeContract w s M fR) * B)
        (finMulEquiv (htdMatRowDim d n s l) (htdMatRowDim d n s r)
          (htdMatRowIdx s row col l, htdMatRowIdx s row col r)) α =
      ∑ β, kroneckerVec (htdBasisContract fL vTest) (htdBasisContract fR vTest) β * B β α
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    obtain ⟨⟨β₁, β₂⟩, rfl⟩ :=
      (finMulEquiv (ranks (.left .here)) (ranks (.right .here))).surjective β
    rw [kroneckerMat_finMulEquiv, kroneckerVec_finMulEquiv,
      htdMatNodeContract_row_eq_htdBasisContract w s M row col fL β₁,
      htdMatNodeContract_row_eq_htdBasisContract w s M row col fR β₂]

private lemma htdLastPrecedesSlot_eq_false_of_not_mem {d : ℕ} (s : Fin d) :
    ∀ (t : HTDTree (d + 1)),
      (Fin.last d ∉ t.modes ∨ s.castSucc ∉ t.modes) → htdLastPrecedesSlot s t = false
  | .leaf _, _ => rfl
  | .branch l r, h => by
      simp only [HTDTree.modes_branch, List.mem_append, not_or] at h
      rcases h with ⟨hLl, hLr⟩ | ⟨hSl, hSr⟩
      · simp [htdLastPrecedesSlot, hLl, htdLastPrecedesSlot_eq_false_of_not_mem s l (Or.inl hLl),
          htdLastPrecedesSlot_eq_false_of_not_mem s r (Or.inl hLr)]
      · simp [htdLastPrecedesSlot, hSr, htdLastPrecedesSlot_eq_false_of_not_mem s l (Or.inr hSl),
          htdLastPrecedesSlot_eq_false_of_not_mem s r (Or.inr hSr)]

private lemma val_htdMatRowIdx {d n : ℕ} (s : Fin d) (row col : Fin n)
    (t : HTDTree (d + 1)) (ht : t.modes.Nodup) :
    (htdMatRowIdx s row col t : ℕ) =
      if Fin.last d ∈ t.modes then
        if s.castSucc ∈ t.modes then
          if htdLastPrecedesSlot s t then row.1 * n + col.1 else col.1 * n + row.1
        else row.1
      else if s.castSucc ∈ t.modes then col.1 else 0 := by
  have hne_modes : s.castSucc ≠ Fin.last d := by
    intro h; have := congr_arg Fin.val h; simp only [Fin.val_castSucc, Fin.val_last] at this
    exact Nat.ne_of_lt s.2 this
  induction t with
  | leaf p =>
    simp only [htdMatRowIdx, HTDTree.modes_leaf, List.mem_singleton]
    by_cases hp1 : p = Fin.last d
    · subst hp1; simp [hne_modes]
    · by_cases hp2 : p = s.castSucc
      · subst hp2; simp [hne_modes.symm]
      · simp [hp1, hp2, Ne.symm hp1, Ne.symm hp2]
  | branch l r ihl ihr =>
    obtain ⟨hl_nd, hr_nd, hdisj⟩ := List.nodup_append.mp ht
    simp only [htdMatRowIdx, val_finMulEquiv, ihl hl_nd, ihr hr_nd,
      htdMatRowDim_cases s r hr_nd, HTDTree.modes_branch, List.mem_append]
    by_cases hLl : Fin.last d ∈ l.modes
    · have hLr : Fin.last d ∉ r.modes := fun hm ↦ hdisj _ hLl _ hm rfl
      by_cases hSl : s.castSucc ∈ l.modes
      · have hSr : s.castSucc ∉ r.modes := fun hm ↦ hdisj _ hSl _ hm rfl
        simp [htdLastPrecedesSlot, hLl, hLr, hSl, hSr,
          htdLastPrecedesSlot_eq_false_of_not_mem s r (Or.inl hLr)]
      · by_cases hSr : s.castSucc ∈ r.modes <;> simp [htdLastPrecedesSlot, hLl, hLr, hSl, hSr]
    · by_cases hLr : Fin.last d ∈ r.modes
      · have hpL := htdLastPrecedesSlot_eq_false_of_not_mem s l (Or.inl hLl)
        by_cases hSl : s.castSucc ∈ l.modes
        · have hSr : s.castSucc ∉ r.modes := fun hm ↦ hdisj _ hSl _ hm rfl
          simp [htdLastPrecedesSlot, hLl, hLr, hSl, hSr, hpL,
            htdLastPrecedesSlot_eq_false_of_not_mem s r (Or.inr hSr)]
        · by_cases hSr : s.castSucc ∈ r.modes <;>
            simp [htdLastPrecedesSlot, hLl, hLr, hSl, hSr, hpL]
      · by_cases hSl : s.castSucc ∈ l.modes
        · simp [hLl, hLr, hSl, show s.castSucc ∉ r.modes from fun hm ↦ hdisj _ hSl _ hm rfl]
        · by_cases hSr : s.castSucc ∈ r.modes <;> simp [hLl, hLr, hSl, hSr]

/-- Columnwise agreement of `htdMergeMatWindow` with `hpdsMultilinear 𝒜` for every valid
dimension tree `H : ExactHTD 𝒜`. -/
theorem htdMergeMatWindow_apply {d n : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD (n := fun _ : Fin (d + 1) ↦ n) 𝒜) (w : Fin d → Fin n → ℝ) (s : Fin d)
    (M : Matrix (Fin n) (Fin n) ℝ) (row col : Fin n) :
    htdMergeMatWindow H w s M row col =
      hpdsMultilinear 𝒜 (Function.update w s (fun a ↦ M a col)) row := by
  dsimp only [htdMergeMatWindow, htdRootReshape, Matrix.of_apply]
  have hidx : Fin.cast (htdMatRowDim_valid s H.valid_tree).symm
      (if htdLastPrecedesSlot s H.tree then finMulEquiv n n (row, col)
        else finMulEquiv n n (col, row)) = htdMatRowIdx s row col H.tree := by
    apply Fin.ext; rw [Fin.val_cast, val_htdMatRowIdx s row col H.tree H.valid_tree.1]
    simp only [H.valid_tree.2 (Fin.last d), H.valid_tree.2 s.castSucc, ↓reduceIte]
    cases htdLastPrecedesSlot s H.tree <;> simp [val_finMulEquiv]
  rw [hidx, htdMatNodeContract_row_eq_htdBasisContract, ← htdMultilinearEval_eq_hpdsMultilinear H]
  rfl

/-- HTD-based `RecursiveJ` contraction computing $J_{m+1}(\mathcal{Z}_{L(m+1)})$ directly from the
hierarchical Tucker factors of `H : ExactHTD 𝒜`. -/
noncomputable def htdRecursiveJ {d n : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD (n := fun _ : Fin (d + 1) ↦ n) 𝒜) (hd : 1 ≤ d) :
    (m : ℕ) → JacobianSlotTuple n (obsKronExp d (m + 1)) → Matrix (Fin n) (Fin n) ℝ :=
  recursiveSlotJ hd (htdMultilinearEval H) (htdMergeMatWindow H)

/-- HTD-based state-dependent observability matrix $\mathbf{O}_{\mathrm{HTD}}(x) \in
\mathbb{R}^{(n \times l) \times n}$ assembled from `C` and `htdRecursiveJ`. -/
noncomputable def obsMatrixHTD {d n l : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD (n := fun _ : Fin (d + 1) ↦ n) 𝒜) (hd : 1 ≤ d)
    (C : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) : Matrix (Fin n × Fin l) (Fin n) ℝ :=
  Matrix.of fun p j ↦ match p.1.1 with
    | 0 => C p.2 j
    | m + 1 => (C * ∑ q : Fin (obsKronExp d (m + 1)),
        htdRecursiveJ H hd m (initJacobianSlotTuple (obsKronExp d (m + 1)) x q)) p.2 j

/-- Definitional unfolding of `obsMatrixHTD`. -/
theorem obsMatrixHTD_def {d n l : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD (n := fun _ : Fin (d + 1) ↦ n) 𝒜) (hd : 1 ≤ d)
    (C : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) :
    obsMatrixHTD H hd C x = Matrix.of fun p j ↦ match p.1.1 with
      | 0 => C p.2 j
      | m + 1 => (C * ∑ q : Fin (obsKronExp d (m + 1)),
          htdRecursiveJ H hd m (initJacobianSlotTuple (obsKronExp d (m + 1)) x q)) p.2 j := rfl

/-- **Exact Matrix Equality (`\mathbf{O}_{\mathrm{HTD}}(x) = \mathbf{O}(x)`)**: for every almost
symmetric dynamic tensor $\mathscr{A}$ of order $k = d + 1 \ge 2$ (`1 ≤ d`) and exact HTD `H`,
`obsMatrixHTD H hd C x` equals `obsMatrixTensor 𝒜 hd C x` (and hence `nonlinearObsMatrix`). -/
theorem obsMatrixHTD_eq_obsMatrixTensor {d n l : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (h𝒜 : IsAlmostSymmetric 𝒜) (H : ExactHTD (n := fun _ : Fin (d + 1) ↦ n) 𝒜) (hd : 1 ≤ d)
    (C : Matrix (Fin l) (Fin n) ℝ) (x : Fin n → ℝ) :
    obsMatrixHTD H hd C x = obsMatrixTensor 𝒜 hd C x :=
  obsMatrix_of_recursiveSlotJ_eq h𝒜 hd (htdMultilinearEval_eq_hpdsMultilinear H)
    (htdMergeMatWindow_apply H) C x

/-- **HTD-Based HPDS Observability Criterion**: for a complete HPDS with almost symmetric dynamic
tensor $\mathscr{A}$ of order $k = d + 1 \ge 2$ (`1 ≤ d`) and exact HTD `H` on an open state set
$M \subseteq \mathbb{R}^n$, local weak observability holds on an open dense subset of $M$ if and
only if $\{x \in M \mid \mathrm{rank}(\mathbf{O}_{\mathrm{HTD}}(x)) = n\}$ is open and dense in
$M$. -/
theorem cor_4_12_htd_observability {d n l : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (h𝒜 : IsAlmostSymmetric 𝒜) (H : ExactHTD (n := fun _ : Fin (d + 1) ↦ n) 𝒜) (hd : 1 ≤ d)
    (C : Matrix (Fin l) (Fin n) ℝ) {M : Set (Fin n → ℝ)}
    (hM : IsOpen M) (hcomp : IsCompleteHPDSOn 𝒜 M) :
    (∃ D, Dynamics.IsOpenDenseIn D M ∧ ∀ x ∈ D, IsHPDSLocallyWeaklyObservableAt 𝒜 C M x) ↔
      Dynamics.IsOpenDenseIn {x ∈ M | (obsMatrixHTD H hd C x).rank = n} M := by
  rw [prop_4_9_observability 𝒜 hd C hM hcomp]
  simp only [obsMatrixHTD_eq_obsMatrixTensor h𝒜 H hd C]

/-- Bottom-up scalar multiplication count of a single HTD vector-window contraction on `t`. -/
def htdVecWindowOps {d : ℕ} (n : ℕ) : (t : HTDTree (d + 1)) → HTDRanks t → ℕ
  | .leaf p, ranks => if p = Fin.last d then 0 else n * ranks .here
  | .branch l r, ranks =>
      (if Fin.last d ∈ (HTDTree.branch l r).modes then n else 1) *
        ranks (.left .here) * ranks (.right .here) * (1 + ranks .here) +
        htdVecWindowOps n l (fun w ↦ ranks (.left w)) +
        htdVecWindowOps n r (fun w ↦ ranks (.right w))

/-- Bottom-up scalar multiplication count of a single HTD matrix-window contraction at slot
`s : Fin d` on `t`. -/
def htdMatWindowOps {d : ℕ} (n : ℕ) (s : Fin d) : (t : HTDTree (d + 1)) → HTDRanks t → ℕ
  | .leaf p, ranks =>
      if p = Fin.last d then 0 else if p = s.castSucc then n ^ 2 * ranks .here else n * ranks .here
  | .branch l r, ranks =>
      htdMatRowDim d n s (.branch l r) *
        ranks (.left .here) * ranks (.right .here) * (1 + ranks .here) +
        htdMatWindowOps n s l (fun w ↦ ranks (.left w)) +
        htdMatWindowOps n s r (fun w ↦ ranks (.right w))

/-- Total scalar multiplication count for assembling $\mathbf{O}_{\mathrm{HTD}}(x)$ across all
nonlinear row blocks $r = 1, \dots, n - 1$, including the $C \in \mathbb{R}^{l \times n}$ readout
multiplications. -/
def htdObservabilityOps {d n : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD (n := fun _ : Fin (d + 1) ↦ n) 𝒜) (hd : 1 ≤ d) (l : ℕ) : ℕ :=
  (∑ m : Fin (n - 1), ∑ q : Fin (obsKronExp d (m.1 + 1)),
    recursiveSlotJOps hd (htdVecWindowOps n H.tree H.ranks)
      (fun s ↦ htdMatWindowOps n s H.tree H.ranks) m.1 q) + (n - 1) * l * n ^ 2

private lemma htdWindowOps_le {d n rMax : ℕ} (hd : 1 ≤ d) {t : HTDTree (d + 1)} (ht : t.IsValid)
    {ranks : HTDRanks t} (hn : 1 ≤ n) (hr1 : 1 ≤ rMax)
    (hr : ∀ w : HTDPath (d + 1) t, ranks w ≤ rMax) :
    htdVecWindowOps n t ranks ≤ 3 * (d + 1) * n ^ 2 * rMax ^ 3 ∧
      ∀ s : Fin d, htdMatWindowOps n s t ranks ≤ 3 * (d + 1) * n ^ 2 * rMax ^ 3 := by
  have hn_sq : n ≤ n ^ 2 := by nlinarith
  have hr_cub : ∀ m : ℕ, m ≤ rMax → m ≤ rMax ^ 3 := fun m hm ↦ by
    calc m ≤ rMax * 1 * 1 := by simpa using hm
      _ ≤ rMax * rMax * rMax := Nat.mul_le_mul (Nat.mul_le_mul_left rMax hr1) hr1
      _ = rMax ^ 3 := by ring
  have hbranch : t.branchCount ≤ d + 1 := by have := ht.branchCount_add_one_eq; omega
  let X := n ^ 2 * rMax ^ 3
  have hmat : ∀ s : Fin d, htdMatWindowOps n s t ranks ≤ 3 * (d + 1) * n ^ 2 * rMax ^ 3 :=
      fun s ↦ by
    have hgen : ∀ {t' : HTDTree (d + 1)} (ht' : t'.modes.Nodup) {ranks' : HTDRanks t'},
        (∀ w : HTDPath (d + 1) t', ranks' w ≤ rMax) →
        htdMatWindowOps n s t' ranks' ≤ t'.leafCount * X + t'.branchCount * (2 * X) := by
      intro t'; induction t' with
      | leaf _ =>
        intro _ ranks' hr'
        change htdMatWindowOps n s (.leaf _) ranks' ≤ 1 * X + 0 * (2 * X)
        simp only [htdMatWindowOps, one_mul, zero_mul, add_zero]
        split_ifs <;> [exact Nat.zero_le _; exact Nat.mul_le_mul_left _ (hr_cub _ (hr' .here));
          exact Nat.mul_le_mul hn_sq (hr_cub _ (hr' .here))]
      | branch l r ihl ihr =>
        intro ht' ranks' hr'
        obtain ⟨hl_nd, hr_nd, _⟩ := List.nodup_append.mp ht'
        have hdim : htdMatRowDim d n s (.branch l r) ≤ n ^ 2 := by
          rw [htdMatRowDim_cases s (.branch l r) ht']; split_ifs <;> nlinarith
        have hB : htdMatRowDim d n s (.branch l r) *
            ranks' (.left .here) * ranks' (.right .here) * (1 + ranks' .here) ≤ 2 * X := by
          calc _ ≤ n ^ 2 * rMax * rMax * (2 * rMax) := Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul hdim (hr' (.left .here))) (hr' (.right .here)))
                (by have := hr' .here; omega)
            _ = 2 * X := by dsimp [X]; ring
        calc htdMatWindowOps n s (.branch l r) ranks'
            ≤ 2 * X + (l.leafCount * X + l.branchCount * (2 * X)) +
                (r.leafCount * X + r.branchCount * (2 * X)) :=
              Nat.add_le_add (Nat.add_le_add hB (ihl hl_nd (fun w ↦ hr' (.left w))))
                (ihr hr_nd (fun w ↦ hr' (.right w)))
          _ = (l.leafCount + r.leafCount) * X + (1 + l.branchCount + r.branchCount) * (2 * X) := by
              ring
    calc htdMatWindowOps n s t ranks ≤ t.leafCount * X + t.branchCount * (2 * X) := hgen ht.1 hr
      _ ≤ (d + 1) * X + (d + 1) * (2 * X) := by
          rw [ht.leafCount_eq]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hbranch) _
      _ = 3 * (d + 1) * n ^ 2 * rMax ^ 3 := by dsimp [X]; ring
  have hvec_le : ∀ {t' : HTDTree (d + 1)} (ht' : t'.modes.Nodup) (ranks' : HTDRanks t'),
      htdVecWindowOps n t' ranks' ≤ htdMatWindowOps n ⟨0, hd⟩ t' ranks' := by
    intro t'; induction t' with
    | leaf _ =>
      intro _ _; simp only [htdVecWindowOps, htdMatWindowOps]
      split_ifs <;> [exact le_rfl; exact Nat.mul_le_mul_right _ hn_sq; exact le_rfl]
    | branch l r ihl ihr =>
      intro ht' ranks'; obtain ⟨hl_nd, hr_nd, _⟩ := List.nodup_append.mp ht'
      have hrow : (if Fin.last d ∈ (HTDTree.branch l r).modes then n else 1) ≤
          htdMatRowDim d n ⟨0, hd⟩ (.branch l r) := by
        rw [htdMatRowDim_cases ⟨0, hd⟩ (.branch l r) ht']; split_ifs <;> nlinarith
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ hrow))) (ihl hl_nd _)) (ihr hr_nd _)
  exact ⟨(hvec_le ht.1 ranks).trans (hmat ⟨0, hd⟩), hmat⟩

/-- **Arithmetic complexity bound for HTD observability matrix construction**:
when `k = d + 1`, `1 ≤ d`, `1 ≤ n`, `1 ≤ rMax`, and every hierarchical node rank
`H.ranks w ≤ rMax`, the total operation count `htdObservabilityOps H hd l` satisfies the
unrestricted bound `6 * k ^ n * n ^ (n + 1) * rMax ^ 3 + (n - 1) * l * n ^ 2` for all `l`, and
when `l ≤ n` satisfies
`htdObservabilityOps H hd l ≤ 7 * (k ^ n * n ^ (n + 1) * rMax ^ 3 + l * n ^ 2)`. -/
theorem remark_4_13_htd_observability_ops {d n rMax : ℕ} {𝒜 : CubicOrderTensor (d + 1) n}
    (H : ExactHTD (n := fun _ : Fin (d + 1) ↦ n) 𝒜) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hr1 : 1 ≤ rMax) (hr : ∀ w : HTDPath (d + 1) H.tree, H.ranks w ≤ rMax) (l : ℕ) :
    let k := d + 1
    htdObservabilityOps H hd l ≤ 6 * k ^ n * n ^ (n + 1) * rMax ^ 3 + (n - 1) * l * n ^ 2 ∧
      (l ≤ n → htdObservabilityOps H hd l ≤
        7 * (k ^ n * n ^ (n + 1) * rMax ^ 3 + l * n ^ 2)) := by
  obtain ⟨hV, hM⟩ := htdWindowOps_le hd H.valid_tree hn hr1 hr
  exact observabilityOps_bound (l := l) (p := 3) hd hn hr1 hV hM

/-! ### 4. Planar Fourth-Order (`n = 2, k = 4`) Cubic Rotational HPDS Witness -/

/-- End-to-end intended-domain observability benchmark on the planar fourth-order (`n = 2, k = 4`,
`d = 3`) almost symmetric (non-symmetric) `cubicRotationalTensor` and linear readout
`Dynamics.cubicRotationalReadout`: certifies global completeness on $\mathbb{R}^2$, exact matrix
agreement `obsMatrixTTD = obsMatrixTensor` and `obsMatrixHTD = obsMatrixTensor` over
`optimalExactTTD` and the balanced depth-2 `optimalExactHTD`, full rank `2` on
$\mathbb{R}^2 \setminus \{0\}$, and open-dense local weak observability on $\mathbb{R}^2$ across
all three representations. -/
theorem cubicRotational_observable_all_formats :
    let 𝒜 := cubicRotationalTensor
    let C := Dynamics.cubicRotationalReadout
    let hd : 1 ≤ 3 := by decide
    let T := optimalExactTTD (by decide : 1 ≤ 4) (n := fun _ ↦ 2) 𝒜
    let t4 : HTDTree 4 := .branch (.branch (.leaf 0) (.leaf 1)) (.branch (.leaf 2) (.leaf 3))
    have ht4 : t4.IsValid := ⟨by decide, fun p ↦ by fin_cases p <;> simp [t4]⟩
    let H := optimalExactHTD (n := fun _ ↦ 2) 𝒜 ht4
    IsAlmostSymmetric 𝒜 ∧ ¬ IsSymmetricTensor 𝒜 ∧ IsCompleteHPDSOn 𝒜 Set.univ ∧
      (∀ x : Fin 2 → ℝ, obsMatrixTTD T hd C x = obsMatrixTensor 𝒜 hd C x) ∧
      (∀ x : Fin 2 → ℝ, obsMatrixHTD H hd C x = obsMatrixTensor 𝒜 hd C x) ∧
      (∀ x : Fin 2 → ℝ, (obsMatrixTensor 𝒜 hd C x).rank = 2 ↔ x ≠ 0) ∧
      (∀ x : Fin 2 → ℝ, (obsMatrixTTD T hd C x).rank = 2 ↔ x ≠ 0) ∧
      (∀ x : Fin 2 → ℝ, (obsMatrixHTD H hd C x).rank = 2 ↔ x ≠ 0) ∧
      Dynamics.IsOpenDenseIn {x ∈ Set.univ | (obsMatrixTensor 𝒜 hd C x).rank = 2} Set.univ ∧
      Dynamics.IsOpenDenseIn {x ∈ Set.univ | (obsMatrixTTD T hd C x).rank = 2} Set.univ ∧
      Dynamics.IsOpenDenseIn {x ∈ Set.univ | (obsMatrixHTD H hd C x).rank = 2} Set.univ ∧
      (∀ x ∈ ({0}ᶜ : Set (Fin 2 → ℝ)), IsHPDSLocallyWeaklyObservableAt 𝒜 C Set.univ x) := by
  intro 𝒜 C hd T t4 ht4 H
  obtain ⟨halm, hnsym⟩ := isAlmostSymmetric_and_not_symm_cubicRotationalTensor
  have hcomp : IsCompleteHPDSOn 𝒜 Set.univ := by
    change Dynamics.IsCompleteAutonomousOn (hpdsDrift 𝒜) Set.univ
    rw [hpdsDrift_cubicRotationalTensor]
    exact Dynamics.isCompleteAutonomousOn_cubicRotationalOscillator
  have httd := obsMatrixTTD_eq_obsMatrixTensor halm T hd C
  have hhtd := obsMatrixHTD_eq_obsMatrixTensor halm H hd C
  have hrank_full : ∀ x : Fin 2 → ℝ, (obsMatrixTensor 𝒜 hd C x).rank = 2 ↔ x ≠ 0 := fun x ↦ by
    rw [← nonlinearObsMatrix_hpdsDrift_eq_obsMatrixTensor 𝒜 hd C x, hpdsDrift_cubicRotationalTensor]
    exact Dynamics.rank_nonlinearObsMatrix_cubicRotationalOscillator_eq_two_iff x
  have hrank_ttd : ∀ x : Fin 2 → ℝ, (obsMatrixTTD T hd C x).rank = 2 ↔ x ≠ 0 := fun x ↦ by
    rw [httd x]; exact hrank_full x
  have hrank_htd : ∀ x : Fin 2 → ℝ, (obsMatrixHTD H hd C x).rank = 2 ↔ x ≠ 0 := fun x ↦ by
    rw [hhtd x]; exact hrank_full x
  have hdense_full :
      Dynamics.IsOpenDenseIn {x ∈ Set.univ | (obsMatrixTensor 𝒜 hd C x).rank = 2} Set.univ := by
    have heq : {x ∈ Set.univ | (obsMatrixTensor 𝒜 hd C x).rank = 2} =
        {x ∈ (Set.univ : Set (Fin 2 → ℝ)) |
          (Dynamics.nonlinearObsMatrix Dynamics.cubicRotationalOscillator C x).rank = 2} := by
      ext x; simp only [Set.mem_sep_iff]
      rw [← nonlinearObsMatrix_hpdsDrift_eq_obsMatrixTensor 𝒜 hd C x,
        hpdsDrift_cubicRotationalTensor]
    rw [heq]; exact Dynamics.isOpenDenseIn_rank_cubicRotationalOscillator
  have hdense_ttd :
      Dynamics.IsOpenDenseIn {x ∈ Set.univ | (obsMatrixTTD T hd C x).rank = 2} Set.univ := by
    simpa only [httd] using hdense_full
  have hdense_htd :
      Dynamics.IsOpenDenseIn {x ∈ Set.univ | (obsMatrixHTD H hd C x).rank = 2} Set.univ := by
    simpa only [hhtd] using hdense_full
  have hobs : ∀ x ∈ ({0}ᶜ : Set (Fin 2 → ℝ)), IsHPDSLocallyWeaklyObservableAt 𝒜 C Set.univ x :=
    fun x hx ↦ isHPDSLocallyWeaklyObservableAt_of_obsMatrixTensor_rank 𝒜 hd C isOpen_univ hcomp
      trivial ((hrank_full x).mpr (Set.mem_compl_singleton_iff.mp hx))
  exact ⟨halm, hnsym, hcomp, httd, hhtd, hrank_full, hrank_ttd, hrank_htd,
    hdense_full, hdense_ttd, hdense_htd, hobs⟩

end Papers.arxiv_2503_17774
