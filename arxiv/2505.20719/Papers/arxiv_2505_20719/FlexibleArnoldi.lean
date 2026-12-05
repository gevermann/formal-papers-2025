module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kengo Suzuki and Takeshi Iwashita, "A Nested Krylov Method Using Half-Precision Arithmetic",
arXiv:2505.20719 (2025-05-27), https://arxiv.org/abs/2505.20719v1. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See README.md. -/

public import Papers.arxiv_2505_20719.MemoryModel
public import Papers.arxiv_2505_20719.RichardsonAdaptive

/-!
# Classical Gram-Schmidt Flexible Arnoldi and Nested Tuple Composition

Formalization of the Classical Gram-Schmidt (CGS) flexible Arnoldi realization, breakdown-safe
FGMRES stage operators, recursive nested Krylov tuple composition $(S^{(1)}, \dots, S^{(D)}, M)$,
and primary-preconditioner call-count calculus from Suzuki and Iwashita, *A Nested Krylov Method
Using Half-Precision Arithmetic* (`arXiv:2505.20719v1`).

## Main declarations

- `Papers.arxiv_2505_20719.cgsFlexArnoldiV`, `Papers.arxiv_2505_20719.cgsFlexArnoldiZ`,
  `Papers.arxiv_2505_20719.cgsFlexArnoldiH`,
  `Papers.arxiv_2505_20719.isFlexibleArnoldi_cgsFlex`,
  `Papers.arxiv_2505_20719.fgmresStageOp`, `Papers.arxiv_2505_20719.fgmresStage`,
  `Papers.arxiv_2505_20719.richardsonStage`, `Papers.arxiv_2505_20719.nestedSolverApply`,
  `Papers.arxiv_2505_20719.nestedSolverApply_assoc_pair`,
  `Papers.arxiv_2505_20719.nestedPrecondCalls`,
  `Papers.arxiv_2505_20719.nestedPrecondCalls_f3r_cycle`.

## Source correspondence

- `fxr.tex` (`arXiv:2505.20719v1`): `\label{sec:notation}`
  (`143–155`) and `\label{subsec:fxr}` (`243, 250–252`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2505_20719

/-! ### 1. Classical Gram-Schmidt Flexible Arnoldi and Approximate-Inverse Contraction -/
section CGSFlexArnoldi
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
omit [Fintype I] [DecidableEq I] in
private lemma toEuclideanLin_single_eq_col {n : ℕ} (M : Matrix I (Fin n) 𝕜) (j : Fin n) :
    M.toEuclideanLin (EuclideanSpace.single j 1) = WithLp.toLp 2 (fun i ↦ M i j) := by
  apply WithLp.ofLp_injective 2; ext i
  change (M *ᵥ (EuclideanSpace.single j (1 : 𝕜)).ofLp) i = M i j; simp [Matrix.mulVec_single]
omit [DecidableEq I] in
private lemma norm_unit_smul_inv {v : EuclideanSpace 𝕜 I} (hv : v ≠ 0) : ‖((‖v‖ : 𝕜)⁻¹) • v‖ = 1 :=
    by
  have hpos := norm_pos_iff.mpr hv
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
private lemma l2_opNorm_le_of_forall_toEuclideanLin {m' n' : Type*} [Fintype m'] [Fintype n']
    [DecidableEq n'] {M : Matrix m' n' 𝕜} {c : ℝ} (hc : 0 ≤ c) (h : ∀ v : EuclideanSpace 𝕜 n',
    ‖M.toEuclideanLin v‖ ≤ c * ‖v‖) : ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]; exact ContinuousLinearMap.opNorm_le_bound _ hc h
private lemma norm_toEuclideanLin_le_l2_opNorm {m' n' : Type*} [Fintype m'] [Fintype n']
    [DecidableEq n'] (M : Matrix m' n' 𝕜) (v : EuclideanSpace 𝕜 n') : ‖M.toEuclideanLin v‖ ≤ ‖M‖ *
    ‖v‖ := by
  have h := M.l2_opNorm_mulVec v
  have heq : (EuclideanSpace.equiv m' 𝕜).symm (M *ᵥ v.ofLp) = M.toEuclideanLin v := rfl
  rwa [heq] at h
/-- Step-by-step CGS flexible Arnoldi basis vector recurrence starting at `v₀`. -/
noncomputable def cgsFlexVRec (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) : ℕ → EuclideanSpace 𝕜 I
  | 0 => v₀
  | k + 1 => if hk : k < m then
      let v := cgsFlexVRec A P v₀ k; let w := A.toEuclideanLin (P ⟨k, hk⟩ v)
      let wPerp := w - ∑ i : Fin (k + 1), ⟪cgsFlexVRec A P v₀ i.1, w⟫_𝕜 • cgsFlexVRec A P v₀ i.1
      if wPerp = 0 then 0 else ((‖wPerp‖ : 𝕜)⁻¹) • wPerp
    else 0
termination_by k => k
decreasing_by · exact Nat.lt_succ_self k
              · exact i.isLt
@[simp, grind =] theorem cgsFlexVRec_zero (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜
    I → EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) : cgsFlexVRec A P v₀ 0 = v₀ := by rw
    [cgsFlexVRec]
/-- Preconditioned search-direction vector `z_j = P j v_j` at CGS flexible Arnoldi step `j`. -/
noncomputable def cgsFlexZVec (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) (j : Fin m) : EuclideanSpace 𝕜 I :=
  P j (cgsFlexVRec A P v₀ j.1)
theorem cgsFlexZVec_def (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) (j : Fin m) :
    cgsFlexZVec A P v₀ j = P j (cgsFlexVRec A P v₀ j.1) := rfl
/-- Orthogonalized Arnoldi residual `w_perp j = A z_j - ∑ i ≤ j, ⟪v_i, A z_j⟫ • v_i`. -/
noncomputable def cgsFlexPerp (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) (j : Fin m) : EuclideanSpace 𝕜 I :=
  let w := A.toEuclideanLin (cgsFlexZVec A P v₀ j)
  w - ∑ i : Fin (j.1 + 1), ⟪cgsFlexVRec A P v₀ i.1, w⟫_𝕜 • cgsFlexVRec A P v₀ i.1
theorem cgsFlexPerp_def (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) (j : Fin m) :
    cgsFlexPerp A P v₀ j = (let w := A.toEuclideanLin (cgsFlexZVec A P v₀ j);
      w - ∑ i : Fin (j.1 + 1), ⟪cgsFlexVRec A P v₀ i.1, w⟫_𝕜 • cgsFlexVRec A P v₀ i.1) := rfl
/-- Step-`(k + 1)` normalization identity for `cgsFlexVRec` when `k < m`. -/
theorem cgsFlexVRec_succ_lt (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) {k : ℕ} (hk : k < m) :
    cgsFlexVRec A P v₀ (k + 1) = (let wPerp := cgsFlexPerp A P v₀ ⟨k, hk⟩;
      if wPerp = 0 then 0 else ((‖wPerp‖ : 𝕜)⁻¹) • wPerp) := by
  rw [cgsFlexVRec]; simp only [hk, ↓reduceDIte, cgsFlexPerp_def, cgsFlexZVec_def]; rfl
private lemma smul_cgsFlexVRec_succ_eq_cgsFlexPerp (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m →
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) (j : Fin m) : (‖cgsFlexPerp
    A P v₀ j‖ : 𝕜) • cgsFlexVRec A P v₀ (j.1 + 1) = cgsFlexPerp A P v₀ j := by
  rw [cgsFlexVRec_succ_lt A P v₀ j.isLt]; by_cases hw : cgsFlexPerp A P v₀ j = 0
  · simp [hw]
  · have hK : (‖cgsFlexPerp A P v₀ j‖ : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw).ne'
    simp only [hw, ↓reduceIte, smul_smul, mul_inv_cancel₀ hK, one_smul]
/-- Arnoldi orthonormal basis matrix `V : Matrix I (Fin (m + 1)) 𝕜` for CGS flexible Arnoldi. -/
noncomputable def cgsFlexArnoldiV (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) : Matrix I (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i (k : Fin (m + 1)) ↦ (cgsFlexVRec A P v₀ k.1).ofLp i
theorem cgsFlexArnoldiV_def (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) : cgsFlexArnoldiV A P v₀ =
      Matrix.of fun i (k : Fin (m + 1)) ↦ (cgsFlexVRec A P v₀ k.1).ofLp i := rfl
@[simp, grind =] theorem cgsFlexArnoldiV_apply (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m →
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) (i : I) (k : Fin (m + 1)) :
    cgsFlexArnoldiV A P v₀ i k = (cgsFlexVRec A P v₀ k.1).ofLp i := rfl
theorem cgsFlexArnoldiV_toEuclideanLin_single (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m →
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) (k : Fin (m + 1)) :
    (cgsFlexArnoldiV A P v₀).toEuclideanLin (EuclideanSpace.single k 1) = cgsFlexVRec A P v₀ k.1 :=
  by rw [toEuclideanLin_single_eq_col]; apply WithLp.ofLp_injective 2; ext i; simp
/-- Search-direction matrix `Z : Matrix I (Fin m) 𝕜` with columns `P j v_j`. -/
noncomputable def cgsFlexArnoldiZ (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) : Matrix I (Fin m) 𝕜 :=
  Matrix.of fun i (j : Fin m) ↦ (cgsFlexZVec A P v₀ j).ofLp i
theorem cgsFlexArnoldiZ_def (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) :
    cgsFlexArnoldiZ A P v₀ = Matrix.of fun i (j : Fin m) ↦ (cgsFlexZVec A P v₀ j).ofLp i := rfl
@[simp, grind =] theorem cgsFlexArnoldiZ_apply (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m →
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) (i : I) (j : Fin m) :
    cgsFlexArnoldiZ A P v₀ i j = (cgsFlexZVec A P v₀ j).ofLp i := rfl
theorem cgsFlexArnoldiZ_toEuclideanLin_single (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m →
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) (j : Fin m) :
    (cgsFlexArnoldiZ A P v₀).toEuclideanLin (EuclideanSpace.single j 1) = cgsFlexZVec A P v₀ j :=
    by
  rw [toEuclideanLin_single_eq_col]; apply WithLp.ofLp_injective 2; ext i; simp
/-- Linear preconditioners `P j = (B j).toEuclideanLin` match `Matrix.varPrecondBasis`. -/
theorem cgsFlexArnoldiZ_linear_eq_varPrecondBasis (A : Matrix I I 𝕜) {m : ℕ} (B : Fin m → Matrix I
    I 𝕜) (v₀ : EuclideanSpace 𝕜 I) : cgsFlexArnoldiZ A (fun j ↦ (B j).toEuclideanLin) v₀ =
    Matrix.varPrecondBasis B (cgsFlexArnoldiV A (fun j ↦ (B j).toEuclideanLin) v₀) := by
  ext i j; rw [cgsFlexArnoldiZ_apply, cgsFlexZVec_def, Matrix.varPrecondBasis_apply]; rfl
/-- Rectangular `(m + 1) × m` upper Hessenberg matrix produced by CGS flexible Arnoldi. -/
noncomputable def cgsFlexArnoldiH (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) : Matrix (Fin (m + 1)) (Fin m) 𝕜 :=
  Matrix.of fun (i : Fin (m + 1)) (j : Fin m) ↦
    if (i : ℕ) ≤ (j : ℕ) then ⟪cgsFlexVRec A P v₀ i.1, A.toEuclideanLin (cgsFlexZVec A P v₀ j)⟫_𝕜
    else if (i : ℕ) = (j : ℕ) + 1 then (‖cgsFlexPerp A P v₀ j‖ : 𝕜) else 0
theorem cgsFlexArnoldiH_def (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) : cgsFlexArnoldiH A P v₀ = Matrix.of fun
    (i : Fin (m + 1)) (j : Fin m) ↦ if (i : ℕ) ≤ (j : ℕ) then ⟪cgsFlexVRec A P v₀ i.1,
      A.toEuclideanLin (cgsFlexZVec A P v₀ j)⟫_𝕜 else if (i : ℕ) = (j : ℕ) + 1 then
      (‖cgsFlexPerp A P v₀ j‖ : 𝕜) else 0 := rfl
@[simp, grind =] theorem cgsFlexArnoldiH_apply (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m →
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) (i : Fin (m + 1)) (j : Fin
    m) : cgsFlexArnoldiH A P v₀ i j = if (i : ℕ) ≤ (j : ℕ) then ⟪cgsFlexVRec A P v₀ i.1,
    A.toEuclideanLin (cgsFlexZVec A P v₀ j)⟫_𝕜 else if (i : ℕ) = (j : ℕ) + 1 then (‖cgsFlexPerp A P
    v₀ j‖ : 𝕜) else 0 := rfl
/-- `cgsFlexArnoldiH` is unconditionally rectangular upper Hessenberg. -/
theorem isRectUpperHessenberg_cgsFlexArnoldiH (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m →
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) : (cgsFlexArnoldiH A P
    v₀).IsRectUpperHessenberg := by
  rw [Matrix.isRectUpperHessenberg_iff]; intro i j hij; rw [cgsFlexArnoldiH_apply]
  simp [show ¬ (i : ℕ) ≤ (j : ℕ) by omega, show (i : ℕ) ≠ (j : ℕ) + 1 by omega]
/-- Hessenberg least-squares residual norm `‖β e₀ - H y⋆‖` for CGS flexible Arnoldi. -/
noncomputable def cgsFlexResidualNorm (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) (β : 𝕜) : ℝ :=
  ‖β • EuclideanSpace.single (0 : Fin (m + 1)) 1 - (cgsFlexArnoldiH A P v₀).toEuclideanLin
    (Matrix.fgmresCoeff (cgsFlexArnoldiH A P v₀) β)‖
theorem cgsFlexResidualNorm_def (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) (β : 𝕜) : cgsFlexResidualNorm A P v₀ β = ‖β •
    EuclideanSpace.single (0 : Fin (m + 1)) 1 - (cgsFlexArnoldiH A P v₀).toEuclideanLin
    (Matrix.fgmresCoeff (cgsFlexArnoldiH A P v₀) β)‖ := rfl
private lemma cgsFlexVRec_orthonormal_aux (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜
    I → EuclideanSpace 𝕜 I) {v₀ : EuclideanSpace 𝕜 I} (hv₀ : ‖v₀‖ = 1) {k : ℕ} (hk : k ≤ m) (hnz :
    ∀ j : Fin m, (j : ℕ) < k → cgsFlexPerp A P v₀ j ≠ 0) : ∀ r ≤ k, ‖cgsFlexVRec A P v₀ r‖ = 1 ∧ ∀
    s < r, ⟪cgsFlexVRec A P v₀ s, cgsFlexVRec A P v₀ r⟫_𝕜 = 0 := by
  intro r; induction r using Nat.strong_induction_on with | ind r ih =>
  intro hrk; cases r with
  | zero => exact ⟨by simpa [cgsFlexVRec_zero] using hv₀, fun s hs ↦ by omega⟩
  | succ r =>
    have hrm : r < m := lt_of_lt_of_le (Nat.lt_succ_self r) (le_trans hrk hk)
    let j : Fin m := ⟨r, hrm⟩; have hj_ne := hnz j (lt_of_lt_of_le (Nat.lt_succ_self r) hrk)
    have hih : ∀ a ≤ r, ‖cgsFlexVRec A P v₀ a‖ = 1 ∧ ∀ b < a, ⟪cgsFlexVRec A P v₀ b, cgsFlexVRec
        A P v₀ a⟫_𝕜 = 0 := fun a ha ↦
      ih a (Nat.lt_succ_of_le ha) (le_trans ha (Nat.le_of_succ_le hrk))
    have horth_ab : ∀ a b : Fin (r + 1), ⟪cgsFlexVRec A P v₀ a.1, cgsFlexVRec A P v₀ b.1⟫_𝕜 =
        if a = b then 1 else 0 := by
      intro a b; rcases lt_trichotomy a.1 b.1 with hab | hab | hba
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.ne_of_lt hab)]
        exact (hih b.1 (Nat.le_of_lt_succ b.isLt)).2 a.1 hab
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Fin.ext hab) h]
        obtain ⟨h1, -⟩ := hih a.1 (Nat.le_of_lt_succ a.isLt)
        have heq : a = b := Fin.ext hab; subst heq; simp [inner_self_eq_norm_sq_to_K, h1]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.ne_of_gt hba), ← inner_conj_symm,
          (hih a.1 (Nat.le_of_lt_succ a.isLt)).2 b.1 hba, map_zero]
    have hperp_orth : ∀ s ≤ r, ⟪cgsFlexVRec A P v₀ s, cgsFlexPerp A P v₀ j⟫_𝕜 = 0 := by
      intro s hs; let w := A.toEuclideanLin (cgsFlexZVec A P v₀ j)
      let sFin : Fin (r + 1) := ⟨s, Nat.lt_succ_of_le hs⟩; rw [cgsFlexPerp_def]
      change ⟪cgsFlexVRec A P v₀ sFin.1, w - ∑ i : Fin (r + 1), ⟪cgsFlexVRec A P v₀ i.1, w⟫_𝕜 •
        cgsFlexVRec A P v₀ i.1⟫_𝕜 = 0
      rw [inner_sub_right, inner_sum]
      have hsum : (∑ i : Fin (r + 1), ⟪cgsFlexVRec A P v₀ sFin.1, ⟪cgsFlexVRec A P v₀ i.1, w⟫_𝕜 •
          cgsFlexVRec A P v₀ i.1⟫_𝕜) = ⟪cgsFlexVRec A P v₀ sFin.1, w⟫_𝕜 := by
        rw [Finset.sum_congr rfl fun i _ ↦ show ⟪cgsFlexVRec A P v₀ sFin.1,
            ⟪cgsFlexVRec A P v₀ i.1, w⟫_𝕜 • cgsFlexVRec A P v₀ i.1⟫_𝕜 =
            if sFin = i then ⟪cgsFlexVRec A P v₀ i.1, w⟫_𝕜 else 0 by
          rw [inner_smul_right, horth_ab sFin i]; split_ifs <;> simp]; simp
      rw [hsum, sub_self]
    rw [cgsFlexVRec_succ_lt A P v₀ hrm]; dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne]
    exact ⟨norm_unit_smul_inv hj_ne, fun s hs ↦ by
      rw [inner_smul_right, hperp_orth s (Nat.lt_succ_iff.mp hs), mul_zero]⟩
private lemma isUnitaryCols_cgsFlexV_of_ne_zero (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m →
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) {v₀ : EuclideanSpace 𝕜 I} (hv₀ : ‖v₀‖ = 1) {k : ℕ} (hk
    : k ≤ m) (hnz : ∀ j : Fin m, (j : ℕ) < k → cgsFlexPerp A P v₀ j ≠ 0) : ((cgsFlexArnoldiV A P
    v₀).submatrix id (Fin.castLE (Nat.succ_le_succ hk))).IsUnitaryCols := by
  have horth := cgsFlexVRec_orthonormal_aux A P hv₀ hk hnz; rw [Matrix.isUnitaryCols_iff]; ext r s
  have hinner : ∀ x y : EuclideanSpace 𝕜 I, (∑ i : I, star (x.ofLp i) * y.ofLp i) = ⟪x, y⟫_𝕜 :=
    fun x y ↦ by simp [PiLp.inner_apply, mul_comm]
  rw [Matrix.mul_apply]
  change (∑ i : I, star ((cgsFlexVRec A P v₀ r.1).ofLp i) * (cgsFlexVRec A P v₀ s.1).ofLp i) = (1 :
    Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜) r s
  rw [hinner]; rcases lt_trichotomy r.1 s.1 with hrs | hrs | hsr
  · rw [Matrix.one_apply_ne (Fin.ne_of_lt hrs)]
    exact (horth s.1 (Nat.le_of_lt_succ s.isLt)).2 r.1 hrs
  · have heq : r = s := Fin.ext hrs; subst heq
    rw [Matrix.one_apply_eq, inner_self_eq_norm_sq_to_K, (horth r.1 (Nat.le_of_lt_succ r.isLt)).1]
    simp
  · rw [Matrix.one_apply_ne (Fin.ne_of_gt hsr), ← inner_conj_symm,
      (horth r.1 (Nat.le_of_lt_succ r.isLt)).2 s.1 hsr, map_zero]
private lemma cgsFlexArnoldi_col_eq (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) (j : Fin m) : A.toEuclideanLin (cgsFlexZVec A P
    v₀ j) = ∑ i : Fin (m + 1), cgsFlexArnoldiH A P v₀ i j • cgsFlexVRec A P v₀ i.1 := by
  let w := A.toEuclideanLin (cgsFlexZVec A P v₀ j)
  have hdecomp : w = (∑ i : Fin (j.1 + 1), ⟪cgsFlexVRec A P v₀ i.1, w⟫_𝕜 • cgsFlexVRec A P v₀ i.1)
    + cgsFlexPerp A P v₀ j := by rw [cgsFlexPerp_def]; exact (add_sub_cancel _ _).symm
  have hL : A.toEuclideanLin (cgsFlexZVec A P v₀ j) = (∑ i : Fin (j.1 + 1), ⟪cgsFlexVRec A P v₀
    i.1, w⟫_𝕜 • cgsFlexVRec A P v₀ i.1) + (‖cgsFlexPerp A P v₀ j‖ : 𝕜) • cgsFlexVRec A P v₀ (j.1 +
    1) := by
    rw [smul_cgsFlexVRec_succ_eq_cgsFlexPerp]; exact hdecomp
  rw [hL]; let g : Fin (m + 1) → EuclideanSpace 𝕜 I := fun i ↦ cgsFlexArnoldiH A P v₀ i j •
    cgsFlexVRec A P v₀ i.1
  let jNext : Fin (m + 1) := ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (m + 1))) (fun i :
    Fin (m + 1) ↦ (i : ℕ) ≤ j.1 + 1) g).symm
  have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ ¬ (i : ℕ) ≤ j.1 + 1), g i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hgt := (Finset.mem_filter.mp hi).2; have h1 : ¬ (i : ℕ) ≤ (j : ℕ) := by omega
      have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
      simp [g, cgsFlexArnoldiH_apply, h1, h2]
  have hhead : Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) ≤ j.1 + 1) = insert jNext
    ((Finset.univ : Finset (Fin (j.1 + 1))).image (Fin.castLE (by omega : j.1 + 1 ≤ m + 1))) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image]
    exact ⟨fun hi ↦ (Nat.lt_or_eq_of_le hi).elim (fun h ↦ Or.inr ⟨⟨i.1, h⟩, Fin.ext rfl⟩)
      (fun h ↦ Or.inl (Fin.ext h)),
      by rintro (rfl | ⟨a, rfl⟩); exacts [le_rfl, Nat.le_succ_of_le (Nat.lt_succ_iff.mp a.isLt)]⟩
  have hnotin : jNext ∉ (Finset.univ : Finset (Fin (j.1 + 1))).image (Fin.castLE (by omega : j.1 +
    1 ≤ m + 1)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro a ha; have := congr_arg Fin.val ha; simp only [Fin.val_castLE, jNext] at this; omega
  change _ = ∑ i : Fin (m + 1), g i
  rw [hpart, htail, add_zero, hhead, Finset.sum_insert hnotin, Finset.sum_image (fun _ _ _ _ h ↦
    Fin.ext (by simpa [Fin.ext_iff] using h)), add_comm (g jNext)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_le : (i : ℕ) ≤ (j : ℕ) := Nat.lt_succ_iff.mp i.isLt
    dsimp only [g]; rw [cgsFlexArnoldiH_apply, Fin.val_castLE, ite_eq_left_iff.mpr fun h ↦ absurd
      hi_le h]
  · have hnot : ¬ (jNext : ℕ) ≤ (j : ℕ) := by dsimp [jNext]; omega
    have heq : (jNext : ℕ) = (j : ℕ) + 1 := rfl
    dsimp only [g]; rw [cgsFlexArnoldiH_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      ite_eq_left_iff.mpr fun h ↦ absurd heq h]
/-- Unconditional matrix identity `A * Z = V * H` for CGS flexible Arnoldi. -/
theorem cgsFlexArnoldi_mul_eq (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) (v₀ : EuclideanSpace 𝕜 I) : A * cgsFlexArnoldiZ A P v₀ = cgsFlexArnoldiV A
    P v₀ * cgsFlexArnoldiH A P v₀ := by
  ext r j; have hcol := congr_fun (congr_arg WithLp.ofLp (cgsFlexArnoldi_col_eq A P v₀ j)) r
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hcol
  simpa only [Matrix.mul_apply, cgsFlexArnoldiZ_apply, cgsFlexArnoldiV_apply, mul_comm] using hcol
/-- **CGS flexible Arnoldi theorem (`fxr.tex:243`)**. -/
theorem isFlexibleArnoldi_cgsFlex (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) {v₀ : EuclideanSpace 𝕜 I} (hv₀ : ‖v₀‖ = 1) (hnz : ∀ j : Fin m, cgsFlexPerp
    A P v₀ j ≠ 0) : A.IsFlexibleArnoldi (cgsFlexArnoldiZ A P v₀) (cgsFlexArnoldiV A P v₀)
    (cgsFlexArnoldiH A P v₀) := by
  rw [Matrix.isFlexibleArnoldi_iff]
  refine ⟨?_, isRectUpperHessenberg_cgsFlexArnoldiH A P v₀, cgsFlexArnoldi_mul_eq A P v₀⟩
  have hsub := isUnitaryCols_cgsFlexV_of_ne_zero A P hv₀ le_rfl (fun j _ ↦ hnz j)
  have hV_sub : (cgsFlexArnoldiV A P v₀).submatrix id (Fin.castLE (Nat.succ_le_succ le_rfl)) =
    cgsFlexArnoldiV A P v₀ := by ext i k; rfl
  rwa [hV_sub] at hsub
/-- Exact residual norm identity for CGS flexible Arnoldi FGMRES when no breakdown occurs. -/
theorem norm_linearResidual_fgmresUpdate_cgsFlex_eq (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m →
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) {v₀ : EuclideanSpace 𝕜 I} (hv₀ : ‖v₀‖ = 1) (hnz : ∀ j
    : Fin m, cgsFlexPerp A P v₀ j ≠ 0) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜} (hres₀ : b -
    A.toEuclideanLin x₀ = β • v₀) : ‖A.linearResidual b (Matrix.fgmresUpdate x₀ (cgsFlexArnoldiZ A
    P v₀) (cgsFlexArnoldiH A P v₀) β)‖ = cgsFlexResidualNorm A P v₀ β := by
  have hflex := isFlexibleArnoldi_cgsFlex A P hv₀ hnz
  have hres' : b - A.toEuclideanLin x₀ = β • (cgsFlexArnoldiV A P v₀).toEuclideanLin
    (EuclideanSpace.single 0 1) := by
    rwa [cgsFlexArnoldiV_toEuclideanLin_single, Fin.val_zero, cgsFlexVRec_zero]
  rw [Matrix.fgmresUpdate_def, hflex.norm_linearResidual_eq hres' (Matrix.fgmresCoeff
    (cgsFlexArnoldiH A P v₀) β), cgsFlexResidualNorm_def]
/-- **One-step approximate-inverse contraction for any `IsFlexibleArnoldi`**. -/
theorem norm_linearResidual_fgmresUpdate_le_mul_of_approxInv {A : Matrix I I 𝕜} {m : ℕ} (hm : 1 ≤
    m) {Z : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (hflex : A.IsFlexibleArnoldi Z V H) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜} (hres₀ : b -
    A.toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1)) {η : ℝ} (happrox :
    ‖V.toEuclideanLin (EuclideanSpace.single 0 1) - A.toEuclideanLin (Z.toEuclideanLin
    (EuclideanSpace.single ⟨0, hm⟩ 1))‖ ≤ η) : ‖A.linearResidual b (Matrix.fgmresUpdate x₀ Z H β)‖
    ≤ η * ‖A.linearResidual b x₀‖ := by
  let e₀ : EuclideanSpace 𝕜 (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
  have hopt := hflex.norm_linearResidual_fgmresUpdate_le hres₀ (β • e₀)
  have hres_eq : A.linearResidual b (x₀ + Z.toEuclideanLin (β • e₀)) = β • (V.toEuclideanLin
    (EuclideanSpace.single 0 1) - A.toEuclideanLin (Z.toEuclideanLin e₀)) := by
    rw [Matrix.linearResidual_def, map_add, map_smul, map_smul, sub_add_eq_sub_sub, hres₀,
      smul_sub]
  rw [hres_eq, norm_smul, ← hflex.norm_linearResidual_initial hres₀, mul_comm ‖A.linearResidual b
    x₀‖] at hopt
  exact hopt.trans (mul_le_mul_of_nonneg_right happrox (norm_nonneg _))
end CGSFlexArnoldi

/-! ### 2. `fgmresStageOp`, Tuple Nesting Composition, and Call-Count Calculus -/
section StageAndNesting
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
/-- Zero-row extension `Matrix (Fin (p + 1)) (Fin p) 𝕜` stacking a zero bottom row under `H`. -/
def padZeroRow {p : ℕ} (H : Matrix (Fin p) (Fin p) 𝕜) : Matrix (Fin (p + 1)) (Fin p) 𝕜 :=
  Matrix.of fun i j ↦ Fin.lastCases 0 (fun r ↦ H r j) i
@[simp, grind =] theorem padZeroRow_apply_castSucc {p : ℕ} (H : Matrix (Fin p) (Fin p) 𝕜) (r j :
    Fin p) : padZeroRow H r.castSucc j = H r j := by simp [padZeroRow]
@[simp, grind =] theorem padZeroRow_apply_last {p : ℕ} (H : Matrix (Fin p) (Fin p) 𝕜) (j : Fin p) :
    padZeroRow H (Fin.last p) j = 0 := by simp [padZeroRow]
private lemma norm_sub_padZeroRow_toEuclideanLin {p : ℕ} (hp : 1 ≤ p) (H : Matrix (Fin p) (Fin p)
    𝕜) (β : 𝕜) (y : EuclideanSpace 𝕜 (Fin p)) : ‖β • EuclideanSpace.single (0 : Fin (p + 1)) 1 -
    (padZeroRow H).toEuclideanLin y‖ = ‖β • EuclideanSpace.single (⟨0, hp⟩ : Fin p) 1 -
    H.toEuclideanLin y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  have hlast : (β • EuclideanSpace.single (0 : Fin (p + 1)) 1 - (padZeroRow H).toEuclideanLin
    y).ofLp (Fin.last p) = 0 := by
    have hne : Fin.last p ≠ (0 : Fin (p + 1)) := by
      intro h0; have hv := congr_arg Fin.val h0; simp at hv; omega
    change β * (EuclideanSpace.single (0 : Fin (p + 1)) (1 : 𝕜)).ofLp (Fin.last p) - ((padZeroRow
      H) *ᵥ y.ofLp) (Fin.last p) = 0
    simp [EuclideanSpace.single, hne.symm, Matrix.mulVec, dotProduct]
  rw [hlast, norm_zero, zero_pow two_ne_zero, add_zero]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcast_eq : (β • EuclideanSpace.single (0 : Fin (p + 1)) 1 - (padZeroRow H).toEuclideanLin
    y).ofLp r.castSucc = (β • EuclideanSpace.single (⟨0, hp⟩ : Fin p) 1 - H.toEuclideanLin y).ofLp
    r := by
    change β * (EuclideanSpace.single (0 : Fin (p + 1)) (1 : 𝕜)).ofLp r.castSucc - ((padZeroRow H)
      *ᵥ y.ofLp) r.castSucc = β * (EuclideanSpace.single (⟨0, hp⟩ : Fin p) (1 : 𝕜)).ofLp r - (H *ᵥ
      y.ofLp) r
    simp [EuclideanSpace.single, Matrix.mulVec, dotProduct, Fin.ext_iff]
  rw [hcast_eq]
private lemma cgsFlex_breakdown_prefix_rel (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m → EuclideanSpace 𝕜
    I → EuclideanSpace 𝕜 I) {v₀ : EuclideanSpace 𝕜 I} {k₀ : ℕ} (hk₀ : k₀ < m) (hbrk : cgsFlexPerp A
    P v₀ ⟨k₀, hk₀⟩ = 0) :
    let Zp : Matrix I (Fin (k₀ + 1)) 𝕜 := (cgsFlexArnoldiZ A P v₀).submatrix id (Fin.castLE hk₀)
    let Vp : Matrix I (Fin (k₀ + 1)) 𝕜 := (cgsFlexArnoldiV A P v₀).submatrix id (Fin.castLE (by
      omega : k₀ + 1 ≤ m + 1))
    let Hp : Matrix (Fin (k₀ + 1)) (Fin (k₀ + 1)) 𝕜 := (cgsFlexArnoldiH A P v₀).submatrix
      (Fin.castLE (by omega : k₀ + 1 ≤ m + 1)) (Fin.castLE hk₀)
    A * Zp = Vp * Hp := by
  intro Zp Vp Hp; have hmul := cgsFlexArnoldi_mul_eq A P v₀; ext r j
  have hij := congr_fun (congr_fun hmul r) (Fin.castLE hk₀ j)
  rw [Matrix.mul_apply, Matrix.mul_apply] at hij ⊢
  change (∑ x : I, A r x * cgsFlexArnoldiZ A P v₀ x (Fin.castLE hk₀ j)) = ∑ i : Fin (k₀ + 1),
    cgsFlexArnoldiV A P v₀ r (Fin.castLE (by omega : k₀ + 1 ≤ m + 1) i) * cgsFlexArnoldiH A P v₀
    (Fin.castLE (by omega : k₀ + 1 ≤ m + 1) i) (Fin.castLE hk₀ j)
  rw [hij]; symm
  refine Finset.sum_of_injOn (Fin.castLE (by omega : k₀ + 1 ≤ m + 1)) (fun a _ b _ h ↦ Fin.ext (by
    simpa [Fin.ext_iff] using h)) (fun _ _ ↦ Finset.mem_univ _) (fun l _ hl ↦ ?_) (fun _ _ ↦ rfl)
  have hl_ge : k₀ + 1 ≤ (l : ℕ) := by
    by_contra hlt; push Not at hlt; exact hl ⟨⟨l.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hj_le := Nat.lt_succ_iff.mp j.isLt
  have hnot_le : ¬ (l : ℕ) ≤ (Fin.castLE hk₀ j : ℕ) := by simp only [Fin.val_castLE]; omega
  rw [cgsFlexArnoldiH_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_le]; split_ifs with heq
  · have hj_eq : Fin.castLE hk₀ j = ⟨k₀, hk₀⟩ :=
      Fin.ext (by simp only [Fin.val_castLE] at heq ⊢; omega)
    rw [hj_eq, hbrk, norm_zero, RCLike.ofReal_zero, mul_zero]
  · rw [mul_zero]
/-- Right-preconditioned CGS flexible GMRES stage operator mapping `b` to `x ≈ A⁻¹ b` starting from
`x₀ = 0`, using `m` steps of CGS flexible Arnoldi with variable inner solver family `P`. -/
noncomputable def fgmresStageOp (A : Matrix I I 𝕜) (m : ℕ) (P : Fin m → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) (b : EuclideanSpace 𝕜 I) : EuclideanSpace 𝕜 I := by
  classical
  exact if m = 0 then 0 else if b = 0 then 0 else
    let β : 𝕜 := (‖b‖ : 𝕜); let v₀ : EuclideanSpace 𝕜 I := ((‖b‖ : 𝕜)⁻¹) • b
    if hbrk : ∃ k : ℕ, ∃ hk : k < m, cgsFlexPerp A P v₀ ⟨k, hk⟩ = 0 then
      let k₀ := Nat.find hbrk; have hk₀ : k₀ < m := (Nat.find_spec hbrk).1
      Matrix.fgmresUpdate 0 ((cgsFlexArnoldiZ A P v₀).submatrix id (Fin.castLE hk₀)) (padZeroRow
        ((cgsFlexArnoldiH A P v₀).submatrix (Fin.castLE (by omega : k₀ + 1 ≤ m + 1)) (Fin.castLE
        hk₀))) β
    else Matrix.fgmresUpdate 0 (cgsFlexArnoldiZ A P v₀) (cgsFlexArnoldiH A P v₀) β
theorem fgmresStageOp_def (A : Matrix I I 𝕜) (m : ℕ) (P : Fin m → EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) (b : EuclideanSpace 𝕜 I) : fgmresStageOp A m P b = (by
      classical
      exact if m = 0 then 0 else if b = 0 then 0 else
        let β : 𝕜 := (‖b‖ : 𝕜); let v₀ : EuclideanSpace 𝕜 I := ((‖b‖ : 𝕜)⁻¹) • b
        if hbrk : ∃ k : ℕ, ∃ hk : k < m, cgsFlexPerp A P v₀ ⟨k, hk⟩ = 0 then
          let k₀ := Nat.find hbrk; have hk₀ : k₀ < m := (Nat.find_spec hbrk).1
          Matrix.fgmresUpdate 0 ((cgsFlexArnoldiZ A P v₀).submatrix id (Fin.castLE hk₀))
            (padZeroRow ((cgsFlexArnoldiH A P v₀).submatrix (Fin.castLE (by omega : k₀ + 1 ≤ m +
            1)) (Fin.castLE hk₀))) β
        else Matrix.fgmresUpdate 0 (cgsFlexArnoldiZ A P v₀) (cgsFlexArnoldiH A P v₀) β) := rfl
@[simp, grind =] theorem fgmresStageOp_zero_steps (A : Matrix I I 𝕜) (P : Fin 0 → EuclideanSpace 𝕜
    I → EuclideanSpace 𝕜 I) (b : EuclideanSpace 𝕜 I) : fgmresStageOp A 0 P b = 0 := by
  classical
  simp [fgmresStageOp_def]
@[simp, grind =] theorem fgmresStageOp_zero_vec (A : Matrix I I 𝕜) (m : ℕ) (P : Fin m →
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) : fgmresStageOp A m P 0 = 0 := by
  classical
  rw [fgmresStageOp_def]; split_ifs <;> simp_all
/-- No-breakdown evaluation of `fgmresStageOp`. -/
theorem fgmresStageOp_eq_fgmresUpdate_of_noBreakdown (A : Matrix I I 𝕜) {m : ℕ} (hm : 0 < m) (P :
    Fin m → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) {b : EuclideanSpace 𝕜 I} (hb : b ≠ 0) (hnz : ∀
    j : Fin m, cgsFlexPerp A P (((‖b‖ : 𝕜)⁻¹) • b) j ≠ 0) : fgmresStageOp A m P b =
    Matrix.fgmresUpdate 0 (cgsFlexArnoldiZ A P (((‖b‖ : 𝕜)⁻¹) • b)) (cgsFlexArnoldiH A P (((‖b‖ :
    𝕜)⁻¹) • b)) (‖b‖ : 𝕜) := by
  classical
  have hnb : ¬ ∃ k : ℕ, ∃ hk : k < m, cgsFlexPerp A P (((‖b‖ : 𝕜)⁻¹) • b) ⟨k, hk⟩ = 0 := fun ⟨k,
    hk, heq⟩ ↦ hnz ⟨k, hk⟩ heq
  rw [fgmresStageOp_def]; simp [hm.ne', hb, hnb]
private lemma norm_linearResidual_fgmresUpdate_breakdown_le (A : Matrix I I 𝕜) {m : ℕ} (P : Fin m →
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) {b : EuclideanSpace 𝕜 I} (hb : b ≠ 0) {k₀ : ℕ} (hk₀ :
    k₀ < m) (hmin : ∀ j : Fin m, (j : ℕ) < k₀ → cgsFlexPerp A P (((‖b‖ : 𝕜)⁻¹) • b) j ≠ 0) (hbrk :
    cgsFlexPerp A P (((‖b‖ : 𝕜)⁻¹) • b) ⟨k₀, hk₀⟩ = 0) (y : EuclideanSpace 𝕜 (Fin (k₀ + 1))) :
    let v₀ := ((‖b‖ : 𝕜)⁻¹) • b
    let Zp := (cgsFlexArnoldiZ A P v₀).submatrix id (Fin.castLE hk₀)
    let Hp := (cgsFlexArnoldiH A P v₀).submatrix (Fin.castLE (by omega : k₀ + 1 ≤ m + 1))
      (Fin.castLE hk₀)
    ‖A.linearResidual b (Matrix.fgmresUpdate 0 Zp (padZeroRow Hp) (‖b‖ : 𝕜))‖ ≤ ‖A.linearResidual b
      (Zp.toEuclideanLin y)‖ := by
  intro v₀ Zp Hp; let β : 𝕜 := (‖b‖ : 𝕜)
  let Vp := (cgsFlexArnoldiV A P v₀).submatrix id (Fin.castLE (by omega : k₀ + 1 ≤ m + 1))
  have hVp : Vp.IsUnitaryCols := by
    simpa [Vp] using isUnitaryCols_cgsFlexV_of_ne_zero A P (norm_unit_smul_inv hb) (le_of_lt hk₀)
      hmin
  have hAZ : A * Zp = Vp * Hp := cgsFlex_breakdown_prefix_rel A P hk₀ hbrk
  let e₀ : EuclideanSpace 𝕜 (Fin (k₀ + 1)) := EuclideanSpace.single ⟨0, Nat.succ_pos k₀⟩ 1
  have hVpe₀ : Vp.toEuclideanLin e₀ = v₀ := by
    rw [toEuclideanLin_single_eq_col]; apply WithLp.ofLp_injective 2; ext i
    simp [Vp, cgsFlexArnoldiV_apply]
  have hb_eq : b = β • Vp.toEuclideanLin e₀ := by
    rw [hVpe₀]; have hK : β ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_pos_iff.mpr hb).ne'
    simp [v₀, β, smul_smul, mul_inv_cancel₀ hK]
  have hres_norm : ∀ z : EuclideanSpace 𝕜 (Fin (k₀ + 1)), ‖A.linearResidual b (Zp.toEuclideanLin
    z)‖ = ‖β • EuclideanSpace.single (0 : Fin (k₀ + 2)) 1 - (padZeroRow Hp).toEuclideanLin z‖ := by
    intro z
    have hlin : A.toEuclideanLin (Zp.toEuclideanLin z) = Vp.toEuclideanLin (Hp.toEuclideanLin z) :=
      by
      have hcomp : (A * Zp).toEuclideanLin z = (Vp * Hp).toEuclideanLin z := by rw [hAZ]
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using hcomp
    rw [show A.linearResidual b (Zp.toEuclideanLin z) =
        Vp.toEuclideanLin (β • e₀ - Hp.toEuclideanLin z) by
      rw [Matrix.linearResidual_def, hlin, hb_eq, map_sub, map_smul],
      hVp.norm_toEuclideanLin, norm_sub_padZeroRow_toEuclideanLin (Nat.succ_pos k₀) Hp β z]
  have hleast := Matrix.isLeastSquaresSol_iff.mp (Matrix.isLeastSquaresSol_fgmresCoeff (padZeroRow
    Hp) β)
  rw [Matrix.fgmresUpdate_def, zero_add, hres_norm, hres_norm, norm_sub_rev, norm_sub_rev _
    ((padZeroRow Hp).toEuclideanLin y)]
  exact hleast y
private lemma norm_linearResidual_fgmresStageOp_le_scalar (A : Matrix I I 𝕜) {m : ℕ} (hm : 1 ≤ m)
    (P : Fin m → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) {b : EuclideanSpace 𝕜 I} (hb : b ≠ 0)
    (c : 𝕜) : let v₀ : EuclideanSpace 𝕜 I := ((‖b‖ : 𝕜)⁻¹) • b; ‖A.linearResidual b
      (fgmresStageOp A m P b)‖ ≤ ‖b - ((‖b‖ : 𝕜) * c) • A.toEuclideanLin (P ⟨0, hm⟩ v₀)‖ := by
  classical
  intro v₀; have hm0 : m ≠ 0 := by omega
  rw [fgmresStageOp_def]; simp only [hm0, ↓reduceIte, hb]; split_ifs with hbrk
  · let k₀ := Nat.find hbrk; have hk₀ : k₀ < m := (Nat.find_spec hbrk).1
    have hmin : ∀ j : Fin m, (j : ℕ) < k₀ → cgsFlexPerp A P v₀ j ≠ 0 := fun j hj hjeq ↦
      Nat.find_min hbrk hj ⟨lt_trans hj hk₀, hjeq⟩
    let y : EuclideanSpace 𝕜 (Fin (k₀ + 1)) := ((‖b‖ : 𝕜) * c) • EuclideanSpace.single ⟨0,
      Nat.succ_pos k₀⟩ 1
    have hle := norm_linearResidual_fgmresUpdate_breakdown_le A P hb hk₀ hmin (Nat.find_spec
      hbrk).2 y
    have hZy : ((cgsFlexArnoldiZ A P v₀).submatrix id (Fin.castLE hk₀)).toEuclideanLin y = ((‖b‖ :
      𝕜) * c) • P ⟨0, hm⟩ v₀ := by
      rw [map_smul, toEuclideanLin_single_eq_col]; congr 1
      apply WithLp.ofLp_injective 2; ext i; simp [cgsFlexArnoldiZ_apply, cgsFlexZVec_def]; rfl
    dsimp only at hle; rw [hZy] at hle; simpa only [Matrix.linearResidual_def, map_smul] using hle
  · have hnz : ∀ j : Fin m, cgsFlexPerp A P v₀ j ≠ 0 := fun j heq ↦ hbrk ⟨j.1, j.isLt, heq⟩
    have hflex := isFlexibleArnoldi_cgsFlex A P (norm_unit_smul_inv hb) hnz
    have hK : (‖b‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_pos_iff.mpr hb).ne'
    have hres₀ : b - A.toEuclideanLin 0 = (‖b‖ : 𝕜) • (cgsFlexArnoldiV A P v₀).toEuclideanLin
      (EuclideanSpace.single 0 1) := by
      rw [cgsFlexArnoldiV_toEuclideanLin_single, Fin.val_zero, cgsFlexVRec_zero, map_zero, sub_zero]
      simp [v₀, smul_smul, mul_inv_cancel₀ hK]
    let y : EuclideanSpace 𝕜 (Fin m) := ((‖b‖ : 𝕜) * c) • EuclideanSpace.single ⟨0, hm⟩ 1
    have hopt := hflex.norm_linearResidual_fgmresUpdate_le hres₀ y
    have hZy : (cgsFlexArnoldiZ A P v₀).toEuclideanLin y = ((‖b‖ : 𝕜) * c) • P ⟨0, hm⟩ v₀ := by
      rw [map_smul, cgsFlexArnoldiZ_toEuclideanLin_single, cgsFlexZVec_def]
      dsimp only; rw [cgsFlexVRec_zero]
    rw [zero_add, hZy] at hopt; simpa only [Matrix.linearResidual_def, map_smul] using hopt
/-- Unconditional residual non-increase `‖b - A (fgmresStageOp A m P b)‖ ≤ ‖b‖`. -/
theorem norm_linearResidual_fgmresStageOp_le_self (A : Matrix I I 𝕜) (m : ℕ) (P : Fin m →
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (b : EuclideanSpace 𝕜 I) : ‖A.linearResidual b
    (fgmresStageOp A m P b)‖ ≤ ‖b‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Matrix.linearResidual_zero_right]
  · by_cases hb : b = 0
    · subst hb; simp [Matrix.linearResidual_zero_right]
    · simpa using norm_linearResidual_fgmresStageOp_le_scalar A hm P hb 0
/-- **One-step approximate-inverse contraction for `fgmresStageOp`**. -/
theorem norm_linearResidual_fgmresStageOp_le (A : Matrix I I 𝕜) {m : ℕ} (hm : 1 ≤ m) (P : Fin m →
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (b : EuclideanSpace 𝕜 I) {η : ℝ} (_hη : 0 ≤ η)
    (happrox : b ≠ 0 → ‖(((‖b‖ : 𝕜)⁻¹) • b) - A.toEuclideanLin (P ⟨0, hm⟩ (((‖b‖ : 𝕜)⁻¹) • b))‖ ≤
    η) : ‖A.linearResidual b (fgmresStageOp A m P b)‖ ≤ η * ‖b‖ := by
  by_cases hb : b = 0
  · subst hb; rw [fgmresStageOp_zero_vec, Matrix.linearResidual_zero_right, norm_zero, mul_zero]
  · have hsc := norm_linearResidual_fgmresStageOp_le_scalar A hm P hb 1; dsimp only at hsc
    have hpos := norm_pos_iff.mpr hb; have hK : (‖b‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hpos.ne'
    have hrew : b - ((‖b‖ : 𝕜) * 1) • A.toEuclideanLin (P ⟨0, hm⟩ (((‖b‖ : 𝕜)⁻¹) • b)) = (‖b‖ : 𝕜)
      • ((((‖b‖ : 𝕜)⁻¹) • b) - A.toEuclideanLin (P ⟨0, hm⟩ (((‖b‖ : 𝕜)⁻¹) • b))) := by
      rw [mul_one, smul_sub, smul_smul, mul_inv_cancel₀ hK, one_smul]
    rw [hrew, norm_smul, RCLike.norm_ofReal, abs_of_pos hpos, mul_comm ‖b‖] at hsc
    exact hsc.trans (mul_le_mul_of_nonneg_right (happrox hb) hpos.le)
/-- Lucky-breakdown exactness for `fgmresStageOp` when truncated Hessenberg `Hp` is a unit. -/
theorem linearResidual_fgmresStageOp_eq_zero_of_breakdown_isUnit (A : Matrix I I 𝕜) {m : ℕ} (hm : 0
    < m) (P : Fin m → EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) {b : EuclideanSpace 𝕜 I} (hb : b ≠
    0) (hbrk : ∃ k : ℕ, ∃ hk : k < m, cgsFlexPerp A P (((‖b‖ : 𝕜)⁻¹) • b) ⟨k, hk⟩ = 0)
    (hunit : let k₀ := Nat.find hbrk; have hk₀ : k₀ < m := (Nat.find_spec hbrk).1;
      IsUnit ((cgsFlexArnoldiH A P (((‖b‖ : 𝕜)⁻¹) • b)).submatrix
        (Fin.castLE (by omega : k₀ + 1 ≤ m + 1)) (Fin.castLE hk₀))) :
    A.linearResidual b (fgmresStageOp A m P b) = 0 := by
  classical
  let v₀ : EuclideanSpace 𝕜 I := ((‖b‖ : 𝕜)⁻¹) • b
  let k₀ := Nat.find hbrk; have hk₀ : k₀ < m := (Nat.find_spec hbrk).1
  have hmin : ∀ j : Fin m, (j : ℕ) < k₀ → cgsFlexPerp A P v₀ j ≠ 0 := fun j hj hjeq ↦ Nat.find_min
    hbrk hj ⟨lt_trans hj hk₀, hjeq⟩
  let Zp := (cgsFlexArnoldiZ A P v₀).submatrix id (Fin.castLE hk₀)
  let Vp := (cgsFlexArnoldiV A P v₀).submatrix id (Fin.castLE (by omega : k₀ + 1 ≤ m + 1))
  let Hp := (cgsFlexArnoldiH A P v₀).submatrix (Fin.castLE (by omega : k₀ + 1 ≤ m + 1)) (Fin.castLE
    hk₀)
  have hdet : IsUnit Hp.det := Hp.isUnit_iff_isUnit_det.mp hunit; let β : 𝕜 := (‖b‖ : 𝕜)
  let e₀ : EuclideanSpace 𝕜 (Fin (k₀ + 1)) := EuclideanSpace.single ⟨0, Nat.succ_pos k₀⟩ 1
  let y := Hp⁻¹.toEuclideanLin (β • e₀)
  have hy_eq : Hp.toEuclideanLin y = β • e₀ := by
    simp only [y, Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv Hp hdet, Matrix.toLpLin_one, LinearMap.id_apply]
  have hAZ : A * Zp = Vp * Hp := cgsFlex_breakdown_prefix_rel A P hk₀ (Nat.find_spec hbrk).2
  have hVpe₀ : Vp.toEuclideanLin e₀ = v₀ := by
    rw [toEuclideanLin_single_eq_col]; apply WithLp.ofLp_injective 2; ext i
    simp [Vp, cgsFlexArnoldiV_apply]
  have hb_eq : b = β • Vp.toEuclideanLin e₀ := by
    rw [hVpe₀]; have hK : β ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_pos_iff.mpr hb).ne'
    simp [v₀, β, smul_smul, mul_inv_cancel₀ hK]
  have hres_y : A.linearResidual b (Zp.toEuclideanLin y) = 0 := by
    have hcomp : (A * Zp).toEuclideanLin y = (Vp * Hp).toEuclideanLin y := by rw [hAZ]
    have hlin : A.toEuclideanLin (Zp.toEuclideanLin y) = Vp.toEuclideanLin (Hp.toEuclideanLin y) :=
      by simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
           hcomp
    rw [Matrix.linearResidual_def, hlin, hy_eq, hb_eq, map_smul, sub_self]
  have hle := norm_linearResidual_fgmresUpdate_breakdown_le A P hb hk₀ hmin (Nat.find_spec hbrk).2 y
  dsimp only at hle; rw [hres_y, norm_zero] at hle
  rw [show fgmresStageOp A m P b = Matrix.fgmresUpdate 0 Zp (padZeroRow Hp) β by
    rw [fgmresStageOp_def]; simp [hm.ne', hb, hbrk, k₀, Zp, Hp, v₀, β]]
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
/-- Higher-order FGMRES stage transformer `F_m`: wraps `fgmresStageOp` around `P_op`. -/
noncomputable def fgmresStage (A : Matrix I I 𝕜) (m : ℕ) : (EuclideanSpace 𝕜 I → EuclideanSpace 𝕜
    I) → (EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) := fun P_op ↦ fgmresStageOp A m (fun _ ↦ P_op)
theorem fgmresStage_def (A : Matrix I I 𝕜) (m : ℕ) (P_op : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I)
    : fgmresStage A m P_op = fgmresStageOp A m (fun _ ↦ P_op) := rfl
/-- Higher-order Richardson stage transformer `R_m`. -/
noncomputable def richardsonStage (A : Matrix I I 𝕜) : ℕ → (ℕ → 𝕜) → (EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I) → (EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I)
  | 0, _, _, _ => 0
  | k + 1, ω, M_op, v =>
    let z := richardsonStage A k ω M_op v; z + ω k • M_op (v - A.toEuclideanLin z)
@[simp, grind =] theorem richardsonStage_zero (A : Matrix I I 𝕜) (ω : ℕ → 𝕜) (M_op : EuclideanSpace
    𝕜 I → EuclideanSpace 𝕜 I) (v : EuclideanSpace 𝕜 I) : richardsonStage A 0 ω M_op v = 0 := rfl
@[simp, grind =] theorem richardsonStage_succ (A : Matrix I I 𝕜) (k : ℕ) (ω : ℕ → 𝕜) (M_op :
    EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) (v : EuclideanSpace 𝕜 I) : richardsonStage A (k + 1) ω
    M_op v = richardsonStage A k ω M_op v + ω k • M_op (v - A.toEuclideanLin (richardsonStage A k ω
    M_op v)) := rfl
theorem richardsonStage_one (A : Matrix I I 𝕜) (ω : ℕ → 𝕜) (M_op : EuclideanSpace
    𝕜 I → EuclideanSpace 𝕜 I) (v : EuclideanSpace 𝕜 I) : richardsonStage A 1 ω M_op v = ω 0 • M_op
    v := by simp
/-- When `M_op = M.toEuclideanLin`, `richardsonStage` equals `precondRichardsonLinSeq`. -/
theorem richardsonStage_toEuclideanLin_eq_precondRichardsonLinSeq (A M : Matrix I I 𝕜) (m : ℕ) (ω :
    ℕ → 𝕜) (v : EuclideanSpace 𝕜 I) : richardsonStage A m ω M.toEuclideanLin v =
    precondRichardsonLinSeq A M ω v 0 m := by
  induction m with | zero => rfl | succ k ih =>
    rw [richardsonStage_succ, ih, precondRichardsonLinSeq_succ, precondRichardsonLinStep_def]
end StageAndNesting
section TupleComposition
variable {I 𝕜 : Type*}
/-- Recursive tuple-nesting composition `(S^{(1)}, …, S^{(D)}, M) = S^{(1)} (… (S^{(D)} M))`. -/
def nestedStageCompose : List ((EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) → (EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I)) → (EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) → (EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I)
  | [] => id
  | S :: Ss => fun M ↦ S (nestedStageCompose Ss M)
theorem nestedStageCompose_def :
    @nestedStageCompose I 𝕜 = List.rec id (fun S _ rec M ↦ S (rec M)) := by
  funext ss M; induction ss with | nil => rfl | cons S Ss ih => simp [nestedStageCompose, ih]
@[simp, grind =] theorem nestedStageCompose_nil (M : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) :
    nestedStageCompose ([] : List ((EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) → (EuclideanSpace 𝕜 I
    → EuclideanSpace 𝕜 I))) M = M := rfl
@[simp, grind =] theorem nestedStageCompose_cons (S : (EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) →
    (EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I)) (Ss : List ((EuclideanSpace 𝕜 I → EuclideanSpace 𝕜
    I) → (EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I))) (M : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I)
    : nestedStageCompose (S :: Ss) M = S (nestedStageCompose Ss M) := rfl
/-- Applying a nested Krylov tuple `(S^{(1)}, …, S^{(D)}, M)` to `M` (`fxr.tex:144-148`). -/
def nestedSolverApply (stages : List ((EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) → (EuclideanSpace 𝕜
    I → EuclideanSpace 𝕜 I))) (M : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) : EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I := nestedStageCompose stages M
theorem nestedSolverApply_def (stages : List ((EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) →
    (EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I))) (M : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) :
    nestedSolverApply stages M = nestedStageCompose stages M := rfl
@[simp, grind =] theorem nestedSolverApply_nil (M : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) :
    nestedSolverApply ([] : List ((EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) → (EuclideanSpace 𝕜 I →
    EuclideanSpace 𝕜 I))) M = M := rfl
@[simp, grind =] theorem nestedSolverApply_cons (S : (EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) →
    (EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I)) (Ss : List ((EuclideanSpace 𝕜 I → EuclideanSpace 𝕜
    I) → (EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I))) (M : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I)
    : nestedSolverApply (S :: Ss) M = S (nestedSolverApply Ss M) := rfl
/-- **Nesting associativity (`fxr.tex:146-148`)**. -/
theorem nestedSolverApply_append (ss₁ ss₂ : List ((EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) →
    (EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I))) (M : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) :
    nestedSolverApply (ss₁ ++ ss₂) M = nestedSolverApply ss₁ (nestedSolverApply ss₂ M) := by
  induction ss₁ with | nil => rfl | cons S Ss ih => simp [ih]
/-- Exact tuple-flattening identity `(S^{(1)}, (S^{(2)}, M)) = (S^{(1)}, S^{(2)}, M)`. -/
theorem nestedSolverApply_assoc_pair (S₁ S₂ : (EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) →
    (EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I)) (M : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) :
    nestedSolverApply [S₁] (nestedSolverApply [S₂] M) = nestedSolverApply [S₁, S₂] M := rfl
/-- Total primary preconditioner calls in a nested Krylov cycle with iteration counts `ms`. -/
def nestedPrecondCalls : List ℕ → ℕ | [] => 1 | m :: ms => m * nestedPrecondCalls ms
theorem nestedPrecondCalls_def :
    nestedPrecondCalls = List.rec 1 (fun m _ rec ↦ m * rec) := by
  funext ms; induction ms with | nil => rfl | cons m ms ih => simp [nestedPrecondCalls, ih]
@[simp, grind =] theorem nestedPrecondCalls_nil : nestedPrecondCalls [] = 1 := rfl
@[simp, grind =] theorem nestedPrecondCalls_cons (m : ℕ) (ms : List ℕ) :
    nestedPrecondCalls (m :: ms) = m * nestedPrecondCalls ms := rfl
theorem nestedPrecondCalls_singleton (m : ℕ) : nestedPrecondCalls [m] = m := by
  simp [nestedPrecondCalls]
/-- **Call-count multiplicativity across nesting levels** and F3R bridges. -/
theorem nestedPrecondCalls_append (ms₁ ms₂ : List ℕ) : nestedPrecondCalls (ms₁ ++ ms₂) =
    nestedPrecondCalls ms₁ * nestedPrecondCalls ms₂ := by
  induction ms₁ with | nil => simp | cons m ms ih => simp [ih, mul_assoc]
theorem nestedPrecondCalls_f3r_inner (m₂ m₃ m₄ : ℕ) : nestedPrecondCalls [m₂, m₃, m₄] =
    f3rInnerPrecondCalls m₂ m₃ m₄ := by rw [f3rInnerPrecondCalls_def]; simp [mul_assoc]
theorem nestedPrecondCalls_f3r_cycle (m₁ m₂ m₃ m₄ : ℕ) : nestedPrecondCalls [m₁, m₂, m₃, m₄] = m₁ *
    f3rInnerPrecondCalls m₂ m₃ m₄ := by rw [nestedPrecondCalls_cons, nestedPrecondCalls_f3r_inner]
theorem nestedPrecondCalls_f3r_default : nestedPrecondCalls [8, 4, 2] = 64 ∧ nestedPrecondCalls
    [100, 8, 4, 2] = 6400 := by simp
theorem nestedPrecondCalls_eq_f3rMemAccess_cM_coeff (cA cM : ℝ) (m₁ m₂ m₃ m₄ : ℕ) :
    (nestedPrecondCalls [m₁, m₂, m₃, m₄] : ℝ) = f3rMemAccess cA (cM + 1) m₁ m₂ m₃ m₄ - f3rMemAccess
    cA cM m₁ m₂ m₃ m₄ := by
  rw [f3rMemAccess_cM_coeff, nestedPrecondCalls_f3r_cycle]; push_cast; rfl
/-- Additive primary-preconditioner call count across `m` iterations of one solver stage. -/
def nestedStagePrecondCalls (m : ℕ) (inner : Fin m → ℕ) : ℕ := ∑ j : Fin m, inner j
theorem nestedStagePrecondCalls_def (m : ℕ) (inner : Fin m → ℕ) :
    nestedStagePrecondCalls m inner = ∑ j : Fin m, inner j := rfl
theorem nestedStagePrecondCalls_const (m c : ℕ) : nestedStagePrecondCalls m (fun _ ↦ c) = m * c :=
  by simp [nestedStagePrecondCalls]
theorem nestedStagePrecondCalls_add (m₁ m₂ c : ℕ) : nestedStagePrecondCalls (m₁ + m₂) (fun _ ↦ c) =
    nestedStagePrecondCalls m₁ (fun _ ↦ c) + nestedStagePrecondCalls m₂ (fun _ ↦ c) := by
  simp [nestedStagePrecondCalls_const, add_mul]
/-- Cumulative primary-preconditioner call count across `q` outer restarts. -/
def nestedCyclePrecondCalls (ms : List ℕ) (q : ℕ) : ℕ := q * nestedPrecondCalls ms
theorem nestedCyclePrecondCalls_def (ms : List ℕ) (q : ℕ) :
    nestedCyclePrecondCalls ms q = q * nestedPrecondCalls ms := rfl
theorem nestedCyclePrecondCalls_add (ms : List ℕ) (q₁ q₂ : ℕ) : nestedCyclePrecondCalls ms (q₁ +
    q₂) = nestedCyclePrecondCalls ms q₁ + nestedCyclePrecondCalls ms q₂ := by
  rw [nestedCyclePrecondCalls_def, nestedCyclePrecondCalls_def, nestedCyclePrecondCalls_def,
    add_mul]
end TupleComposition

end Papers.arxiv_2505_20719
