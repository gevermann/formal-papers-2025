module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loaie Solyman, Aamir Ahmad, Ayman
   El-Badawy, "A Lyapunov-based MPC for Distributed Multi Agent Systems with Time Delays and
   Packet Dropouts using Hidden Markov Models", arXiv:2512.03708 (arXiv:2512.03708v1),
   https://arxiv.org/abs/2512.03708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SProcedure
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2512_03708.CompactSystem

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Lyapunov-Based MPC Stability, LMI Verification, and Telescoping Horizon Costs

This module formalizes (inside `namespace Papers.«arxiv-2512.03708»`) Section IV.B (Theorem 1 and
its Lyapunov cost telescoping derivations `\eqref{eq22}`–`\eqref{eq38}`) from `arXiv:2512.03708`
(`arXiv:2512.03708v1`):

1. **Lyapunov candidate, feedback gain, and bound LMIs (`\eqref{eq22}`, `\eqref{eq26}`,
   `\eqref{eq220}`, `\eqref{eq30}`)**: quadratic Lyapunov function `lyapunovCandidate`, state
   feedback `feedbackGain` ($K = \Pi \Omega^{-1}$), closed-loop error operator
   `closedLoopErrorMatrix`, exact Schur-complement equivalences for `literalBoundLMI`
   ($E^\top P_v^{-1} E \le \alpha^{-1}$) and `repairedBoundLMI` / `affineBoundLMI`
   ($E^\top P_v E \le \alpha$), plus a strict counterexample showing `literalBoundLMI` permits
   $V(E) > \alpha$.
2. **Stability LMI (`\eqref{eq221}`, `\eqref{eq31}`–`\eqref{eq38}`) and Theorem 1**: exact Schur
   complement equivalence for `literalStabilityLMI` ($P_v - A_{\mathrm{cl}}^\top P_v^{-1}
   A_{\mathrm{cl}} - I > 0$, retaining $P_v^{-1}$ instead of $P_v$) together with a strict
   counterexample on connected `tableOneGraph` where both literal LMIs hold while $A_{\mathrm{cl}} =
   I$ is not Schur stable; and `repairedStabilityLMI` (replacing $-\Omega^{-1}$ with $-\Omega$)
   proving equivalence to $\mathcal{L}_{A_{\mathrm{cl}}}(P_v) - I > 0$, Schur stability
   `Matrix.IsSchurStable`, unit-disk eigenvalue containment, exponential trajectory decay to `0`,
   and strict Lyapunov decrease (`repairedLMPC_theoremOne`).
3. **Cost telescoping (`\eqref{eq23}`–`\eqref{eq25}`)**: finite-horizon and infinite-horizon stage
   cost bounds `compactHorizonCost ≤ V(E(k)) ≤ α` and `Summable` / `tsum` upper bounds under the
   Lyapunov decrease condition, together with compatibility against `\eqref{eq33}`.

## Main declarations

* `lyapunovCandidate`, `feedbackGain`, `closedLoopErrorMatrix`.
* `literalBoundLMI`, `literalBoundLMI_posSemidef_iff`, `literalBoundLMI_posDef_iff`,
  `exists_literalBoundLMI_posDef_lt_lyapunovCandidate`.
* `repairedBoundLMI`, `repairedBoundLMI_posSemidef_iff`, `repairedBoundLMI_posDef_iff`,
  `affineBoundLMI`, `affineBoundLMI_posSemidef_iff`.
* `literalStabilityLMI`, `neg_literalStabilityLMI_posDef_iff`,
  `exists_literalLMIs_posDef_not_isSchurStable_tableOneGraph`.
* `repairedStabilityLMI`, `neg_repairedStabilityLMI_posDef_iff`,
  `isSchurStable_closedLoopErrorMatrix_of_repairedStabilityLMI`,
  `tendsto_closedLoopError_zero_of_repairedStabilityLMI`,
  `lyapunovCandidate_strict_anti_of_repairedStabilityLMI`, `repairedLMPC_theoremOne`.
* `lyapunovCandidate_step_sub_le_of_steinLinearMap_sub_posSemidef`,
  `sum_stageCost_range_le_lyapunovCandidate`,
  `compactHorizonCost_le_lyapunovCandidate_and_le_alpha`,
  `summable_and_tsum_stageCost_le_lyapunovCandidate`,
  `steinLinearMap_sub_stageWeight_posSemidef_of_weight_le_one`,
  `exists_steinLinearMap_sub_one_posDef_not_stageCost_decrease`.

## Source correspondence

Corresponds to `arXiv:2512.03708` (`arXiv:2512.03708v1`, `bare_jrnl_new_sample4.tex`):
* `\eqref{eq22}`, `\eqref{eq26}`–`\eqref{eq30}`, `\eqref{eq220}`: `lyapunovCandidate`,
  `feedbackGain`, `literalBoundLMI`, `repairedBoundLMI`, `affineBoundLMI`,
  `repairedBoundLMI_posSemidef_iff`.
* Theorem 1 (`\eqref{eq221}`, `\eqref{eq31}`–`\eqref{eq38}`): `closedLoopErrorMatrix`,
  `literalStabilityLMI`, `repairedStabilityLMI`, `neg_repairedStabilityLMI_posDef_iff`,
  `repairedLMPC_theoremOne`.
* `\eqref{eq23}`–`\eqref{eq25}`:
  `lyapunovCandidate_step_sub_le_of_steinLinearMap_sub_posSemidef`,
  `sum_stageCost_range_le_lyapunovCandidate`,
  `compactHorizonCost_le_lyapunovCandidate_and_le_alpha`,
  `summable_and_tsum_stageCost_le_lyapunovCandidate`.
-/

namespace Papers.arxiv_2512_03708

open Filter
open scoped Topology Kronecker Matrix MatrixOrder

/-! ### Private Matrix Helpers -/

section MatrixHelpers

private lemma isSymm_of_posDef {d : Type*} {M : Matrix d d ℝ} (hM : M.PosDef) : M.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hM.isHermitian

private lemma matrix_inv_one {d : Type*} [Fintype d] [DecidableEq d] :
    (1 : Matrix d d ℝ)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.mul_one 1)

private lemma inv_inv_of_isUnit {d : Type*} [Fintype d] [DecidableEq d] {M : Matrix d d ℝ}
    (hM : IsUnit M) : M⁻¹⁻¹ = M :=
  Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM))

private lemma inv_smul_eq_of_isUnit {d : Type*} [Fintype d] [DecidableEq d] {M : Matrix d d ℝ}
    (hM : IsUnit M) {c : ℝ} (hc : c ≠ 0) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)]

private lemma unit_posSemidef_iff (S : Matrix Unit Unit ℝ) : S.PosSemidef ↔ 0 ≤ S () () := by
  refine ⟨fun h ↦ by simpa using h.diag_nonneg (i := ()), fun h ↦ ?_⟩
  have hHerm : S.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext ⟨⟩ ⟨⟩; rfl
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  have hval : x ⬝ᵥ S *ᵥ x = (x () * x ()) * S () () := by
    simp [dotProduct, Matrix.mulVec]; ring
  rw [star_trivial, hval]
  exact mul_nonneg (mul_self_nonneg (x ())) h

private lemma unit_posDef_iff (S : Matrix Unit Unit ℝ) : S.PosDef ↔ 0 < S () () := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : (fun _ : Unit ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 ())
    simpa [dotProduct, Matrix.mulVec] using h.dotProduct_mulVec_pos h1
  · have hHerm : S.IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]; ext ⟨⟩ ⟨⟩; rfl
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    have hx0 : x () ≠ 0 := fun h0 ↦ hx (funext fun ⟨⟩ ↦ h0)
    have hval : x ⬝ᵥ S *ᵥ x = (x () * x ()) * S () () := by
      simp [dotProduct, Matrix.mulVec]; ring
    rw [star_trivial, hval]
    exact mul_pos (mul_self_pos.mpr hx0) h

private lemma replicateRow_mul_mul_replicateCol {d : Type*} [Fintype d] (E : d → ℝ)
    (M : Matrix d d ℝ) :
    (Matrix.replicateRow Unit E * M * Matrix.replicateCol Unit E) () () = E ⬝ᵥ (M *ᵥ E) := by
  simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma posDef_fromBlocks_iff_posDef_schur₂₂ {a b : Type*} [Finite a] [Fintype b]
    [DecidableEq b] (A : Matrix a a ℝ) (B : Matrix a b ℝ) {D : Matrix b b ℝ} (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosDef ↔ (A - B * D⁻¹ * Bᵀ).PosDef := by
  have hneg : Matrix.fromBlocks A B Bᵀ D = -Matrix.fromBlocks (-A) (-B) (-B)ᵀ (-D) := by
    rw [Matrix.fromBlocks_neg, neg_neg, neg_neg, Matrix.transpose_neg, neg_neg, neg_neg]
  have hschur : A - B * D⁻¹ * Bᵀ = -((-A) + (-B) * D⁻¹ * (-B)ᵀ) := by
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_eq_add_neg,
      neg_add]
  rw [hneg, Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ (-A) (-B) hD, hschur]

end MatrixHelpers

/-! ### 1. Lyapunov Candidate, Feedback Gain, Closed-Loop Dynamics, and Bound LMIs -/

section LyapunovAndBoundLMI

public section

variable {d u : Type*}

/-- Quadratic Lyapunov candidate $V(E) = E^\top P_v E$ (`\eqref{eq22}`). -/
def lyapunovCandidate [Fintype d] (P_v : Matrix d d ℝ) (E : d → ℝ) : ℝ :=
  E ⬝ᵥ (P_v *ᵥ E)

/-- Unfolding formula for `lyapunovCandidate`. -/
theorem lyapunovCandidate_def [Fintype d] (P_v : Matrix d d ℝ) (E : d → ℝ) :
    lyapunovCandidate P_v E = E ⬝ᵥ (P_v *ᵥ E) := by
  rfl

@[simp, grind =]
theorem lyapunovCandidate_zero [Fintype d] (P_v : Matrix d d ℝ) :
    lyapunovCandidate P_v 0 = 0 := by
  simp [lyapunovCandidate]

/-- Nonnegativity of `lyapunovCandidate P_v E` for positive semidefinite `P_v`. -/
theorem lyapunovCandidate_nonneg [Fintype d] {P_v : Matrix d d ℝ} (hPv : P_v.PosSemidef)
    (E : d → ℝ) :
    0 ≤ lyapunovCandidate P_v E := by
  rw [lyapunovCandidate_def]
  simpa [star_trivial] using hPv.dotProduct_mulVec_nonneg E

/-- Strict positivity of `lyapunovCandidate P_v E` on nonzero vectors when `P_v.PosDef`. -/
theorem lyapunovCandidate_pos_of_ne_zero [Fintype d] {P_v : Matrix d d ℝ} (hPv : P_v.PosDef)
    {E : d → ℝ} (hE : E ≠ 0) :
    0 < lyapunovCandidate P_v E := by
  rw [lyapunovCandidate_def]
  simpa [star_trivial] using hPv.dotProduct_mulVec_pos hE

/-- For `P_v.PosDef`, `lyapunovCandidate P_v E = 0` if and only if `E = 0`. -/
theorem lyapunovCandidate_eq_zero_iff [Fintype d] {P_v : Matrix d d ℝ} (hPv : P_v.PosDef)
    (E : d → ℝ) :
    lyapunovCandidate P_v E = 0 ↔ E = 0 := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by rw [h, lyapunovCandidate_zero]⟩
  exact (lyapunovCandidate_pos_of_ne_zero hPv hne).ne' h

/-- LMPC state-feedback gain $K = \Pi \Omega^{-1}$ (`\eqref{eq26}`, `\eqref{eq38}`). -/
noncomputable def feedbackGain [Fintype d] [DecidableEq d] (PiMat : Matrix u d ℝ)
    (Ω : Matrix d d ℝ) : Matrix u d ℝ :=
  PiMat * Ω⁻¹

/-- Unfolding formula for `feedbackGain`. -/
theorem feedbackGain_def [Fintype d] [DecidableEq d] (PiMat : Matrix u d ℝ) (Ω : Matrix d d ℝ) :
    feedbackGain PiMat Ω = PiMat * Ω⁻¹ := by
  rfl

/-- Right multiplication by invertible $\Omega$ recovers $\Pi = K \Omega$ (`\eqref{eq36}`). -/
theorem feedbackGain_mul_self [Fintype d] [DecidableEq d] (PiMat : Matrix u d ℝ)
    {Ω : Matrix d d ℝ} (hΩ : IsUnit Ω) :
    feedbackGain PiMat Ω * Ω = PiMat := by
  rw [feedbackGain_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul Ω (Ω.isUnit_iff_isUnit_det.mp hΩ), Matrix.mul_one]

/-- Closed-loop similarity error dynamics matrix
$A_{\mathrm{cl}} = A_e A_c A_e^{-1} + A_e B_c K$ (`\eqref{eq31}`). -/
noncomputable def closedLoopErrorMatrix [Fintype d] [DecidableEq d] [Fintype u]
    (A_e A_c : Matrix d d ℝ) (B_c : Matrix d u ℝ) (K : Matrix u d ℝ) : Matrix d d ℝ :=
  A_e * A_c * A_e⁻¹ + A_e * B_c * K

/-- Unfolding formula for `closedLoopErrorMatrix`. -/
theorem closedLoopErrorMatrix_def [Fintype d] [DecidableEq d] [Fintype u]
    (A_e A_c : Matrix d d ℝ) (B_c : Matrix d u ℝ) (K : Matrix u d ℝ) :
    closedLoopErrorMatrix A_e A_c B_c K = A_e * A_c * A_e⁻¹ + A_e * B_c * K := by
  rfl

/-- Action of `closedLoopErrorMatrix` equals the similarity drift plus linear feedback
`(A_e * B_c) *ᵥ (K *ᵥ E)` (`\eqref{eq16}`, `\eqref{eq21}`, `\eqref{eq31}`). -/
theorem closedLoopErrorMatrix_mulVec [Fintype d] [DecidableEq d] [Fintype u]
    (A_e A_c : Matrix d d ℝ) (B_c : Matrix d u ℝ) (K : Matrix u d ℝ) (E : d → ℝ) :
    closedLoopErrorMatrix A_e A_c B_c K *ᵥ E =
      (A_e * A_c * A_e⁻¹) *ᵥ E + (A_e * B_c) *ᵥ (K *ᵥ E) := by
  rw [closedLoopErrorMatrix_def, Matrix.add_mulVec, Matrix.mulVec_mulVec]

/-- Product identity $A_{\mathrm{cl}} \Omega = A_e A_c A_e^{-1} \Omega + A_e B_c \Pi$ when
$K = \Pi \Omega^{-1}$ and $\Omega$ is invertible. -/
theorem closedLoopErrorMatrix_mul_omega [Fintype d] [DecidableEq d] [Fintype u]
    (A_e A_c : Matrix d d ℝ) (B_c : Matrix d u ℝ) {Ω : Matrix d d ℝ} (hΩ : IsUnit Ω)
    (PiMat : Matrix u d ℝ) :
    closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω) * Ω =
      A_e * A_c * A_e⁻¹ * Ω + A_e * B_c * PiMat := by
  rw [closedLoopErrorMatrix_def, Matrix.add_mul, Matrix.mul_assoc (A_e * B_c),
    feedbackGain_mul_self PiMat hΩ]

/-- Literal Lyapunov-level LMI $\begin{bmatrix} 1 & E^\top \\ E & \alpha^{-1} P_v \end{bmatrix}$
from `\eqref{eq220}` and `\eqref{eq30}`. -/
noncomputable def literalBoundLMI (α : ℝ) (P_v : Matrix d d ℝ) (E : d → ℝ) :
    Matrix (Unit ⊕ d) (Unit ⊕ d) ℝ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.replicateRow Unit E)
    (Matrix.replicateCol Unit E) (α⁻¹ • P_v)

/-- Unfolding formula for `literalBoundLMI`. -/
theorem literalBoundLMI_def (α : ℝ) (P_v : Matrix d d ℝ) (E : d → ℝ) :
    literalBoundLMI α P_v E =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.replicateRow Unit E)
        (Matrix.replicateCol Unit E) (α⁻¹ • P_v) := by
  rfl

/-- Exact Schur-complement characterization of `literalBoundLMI`: for $\alpha > 0$ and positive
definite $P_v$, `literalBoundLMI α P_v E` is positive semidefinite if and only if
$E^\top P_v^{-1} E \le \alpha^{-1}$ (rather than $E^\top P_v E \le \alpha$). -/
theorem literalBoundLMI_posSemidef_iff [Fintype d] [DecidableEq d] {α : ℝ} (hα : 0 < α)
    {P_v : Matrix d d ℝ} (hPv : P_v.PosDef) (E : d → ℝ) :
    (literalBoundLMI α P_v E).PosSemidef ↔ E ⬝ᵥ (P_v⁻¹ *ᵥ E) ≤ α⁻¹ := by
  have hD : (α⁻¹ • P_v).PosDef := hPv.smul (inv_pos.mpr hα)
  let _ : Invertible (α⁻¹ • P_v) := hD.isUnit.invertible
  have hcol : Matrix.replicateCol Unit E = (Matrix.replicateRow Unit E)ᴴ := by
    ext i ⟨⟩; simp [Matrix.conjTranspose_apply]
  have hschur := Matrix.PosDef.fromBlocks₂₂ (1 : Matrix Unit Unit ℝ)
    (Matrix.replicateRow Unit E) hD
  rw [literalBoundLMI_def, hcol, hschur, unit_posSemidef_iff, Matrix.sub_apply, Matrix.one_apply_eq,
    inv_smul_eq_of_isUnit hPv.isUnit (inv_ne_zero hα.ne'), inv_inv, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← hcol,
    replicateRow_mul_mul_replicateCol E P_v⁻¹]
  constructor
  · intro h
    have hmul : α⁻¹ * (α * (E ⬝ᵥ (P_v⁻¹ *ᵥ E))) ≤ α⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (sub_nonneg.mp h) (inv_nonneg.mpr hα.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul, mul_one] at hmul
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hα.le
    rw [mul_inv_cancel₀ hα.ne'] at hmul
    linarith

/-- Strict positive-definiteness equivalence for `literalBoundLMI`:
`(literalBoundLMI α P_v E).PosDef` if and only if $E^\top P_v^{-1} E < \alpha^{-1}$. -/
theorem literalBoundLMI_posDef_iff [Fintype d] [DecidableEq d] {α : ℝ} (hα : 0 < α)
    {P_v : Matrix d d ℝ} (hPv : P_v.PosDef) (E : d → ℝ) :
    (literalBoundLMI α P_v E).PosDef ↔ E ⬝ᵥ (P_v⁻¹ *ᵥ E) < α⁻¹ := by
  have hD : (α⁻¹ • P_v).PosDef := hPv.smul (inv_pos.mpr hα)
  have hcolT : Matrix.replicateCol Unit E = (Matrix.replicateRow Unit E)ᵀ := by
    ext i ⟨⟩; simp
  rw [literalBoundLMI_def, hcolT, posDef_fromBlocks_iff_posDef_schur₂₂ _ _ hD, unit_posDef_iff,
    Matrix.sub_apply, Matrix.one_apply_eq, inv_smul_eq_of_isUnit hPv.isUnit (inv_ne_zero hα.ne'),
    inv_inv, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← hcolT,
    replicateRow_mul_mul_replicateCol E P_v⁻¹]
  constructor
  · intro h
    have hmul : α⁻¹ * (α * (E ⬝ᵥ (P_v⁻¹ *ᵥ E))) < α⁻¹ * 1 :=
      mul_lt_mul_of_pos_left (sub_pos.mp h) (inv_pos.mpr hα)
    rwa [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul, mul_one] at hmul
  · intro h
    have hmul := mul_lt_mul_of_pos_left h hα
    rw [mul_inv_cancel₀ hα.ne'] at hmul
    linarith

/-- Concrete counterexample to `\eqref{eq220}`: with $\alpha = 1$, $P_v = 2 I_1$, and $E = (1)$,
`literalBoundLMI` is strictly positive definite (hence positive semidefinite), yet
`lyapunovCandidate P_v E = 2 > 1 = α`. -/
theorem exists_literalBoundLMI_posDef_lt_lyapunovCandidate :
    ∃ (α : ℝ) (P_v : Matrix (Fin 1) (Fin 1) ℝ) (E : Fin 1 → ℝ),
      0 < α ∧ P_v.PosDef ∧ (literalBoundLMI α P_v E).PosDef ∧ α < lyapunovCandidate P_v E := by
  refine ⟨1, (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ), fun _ ↦ 1, one_pos,
    Matrix.PosDef.one.smul (by norm_num), ?_, ?_⟩
  · rw [literalBoundLMI_posDef_iff one_pos (Matrix.PosDef.one.smul (by norm_num)),
      inv_smul_eq_of_isUnit isUnit_one (by norm_num), matrix_inv_one]
    simp [dotProduct, Matrix.mulVec]
    norm_num
  · simp [lyapunovCandidate, dotProduct, Matrix.mulVec]

/-- Repaired Lyapunov-level LMI $\begin{bmatrix} 1 & E^\top \\ E & \alpha \Omega \end{bmatrix}$
with $\Omega = P_v^{-1}$ in the $(2,2)$ block scaled by $\alpha$. -/
def repairedBoundLMI (α : ℝ) (Ω : Matrix d d ℝ) (E : d → ℝ) :
    Matrix (Unit ⊕ d) (Unit ⊕ d) ℝ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.replicateRow Unit E)
    (Matrix.replicateCol Unit E) (α • Ω)

/-- Unfolding formula for `repairedBoundLMI`. -/
theorem repairedBoundLMI_def (α : ℝ) (Ω : Matrix d d ℝ) (E : d → ℝ) :
    repairedBoundLMI α Ω E =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.replicateRow Unit E)
        (Matrix.replicateCol Unit E) (α • Ω) := by
  rfl

/-- Exact Schur-complement equivalence for `repairedBoundLMI`: for $\alpha > 0$ and $\Omega > 0$
(with $P_v = \Omega^{-1}$), `(repairedBoundLMI α Ω E).PosSemidef` if and only if
`lyapunovCandidate Ω⁻¹ E ≤ α` (`\eqref{eq27}`, `\eqref{eq29}`). -/
theorem repairedBoundLMI_posSemidef_iff [Fintype d] [DecidableEq d] {α : ℝ} (hα : 0 < α)
    {Ω : Matrix d d ℝ} (hΩ : Ω.PosDef) (E : d → ℝ) :
    (repairedBoundLMI α Ω E).PosSemidef ↔ lyapunovCandidate Ω⁻¹ E ≤ α := by
  have hD : (α • Ω).PosDef := hΩ.smul hα
  let _ : Invertible (α • Ω) := hD.isUnit.invertible
  have hcol : Matrix.replicateCol Unit E = (Matrix.replicateRow Unit E)ᴴ := by
    ext i ⟨⟩; simp [Matrix.conjTranspose_apply]
  have hschur := Matrix.PosDef.fromBlocks₂₂ (1 : Matrix Unit Unit ℝ)
    (Matrix.replicateRow Unit E) hD
  rw [repairedBoundLMI_def, hcol, hschur, unit_posSemidef_iff, Matrix.sub_apply,
    Matrix.one_apply_eq, inv_smul_eq_of_isUnit hΩ.isUnit hα.ne', Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← hcol,
    replicateRow_mul_mul_replicateCol E Ω⁻¹, ← lyapunovCandidate_def]
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp h) hα.le
    have hcan : α * (α⁻¹ * lyapunovCandidate Ω⁻¹ E) = lyapunovCandidate Ω⁻¹ E := by
      rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
    linarith
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hα.le)
    rw [inv_mul_cancel₀ hα.ne'] at hmul
    linarith

/-- Strict positive-definiteness equivalence for `repairedBoundLMI`:
`(repairedBoundLMI α Ω E).PosDef` if and only if `lyapunovCandidate Ω⁻¹ E < α`. -/
theorem repairedBoundLMI_posDef_iff [Fintype d] [DecidableEq d] {α : ℝ} (hα : 0 < α)
    {Ω : Matrix d d ℝ} (hΩ : Ω.PosDef) (E : d → ℝ) :
    (repairedBoundLMI α Ω E).PosDef ↔ lyapunovCandidate Ω⁻¹ E < α := by
  have hD : (α • Ω).PosDef := hΩ.smul hα
  have hcolT : Matrix.replicateCol Unit E = (Matrix.replicateRow Unit E)ᵀ := by
    ext i ⟨⟩; simp
  rw [repairedBoundLMI_def, hcolT, posDef_fromBlocks_iff_posDef_schur₂₂ _ _ hD, unit_posDef_iff,
    Matrix.sub_apply, Matrix.one_apply_eq, inv_smul_eq_of_isUnit hΩ.isUnit hα.ne',
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← hcolT,
    replicateRow_mul_mul_replicateCol E Ω⁻¹, ← lyapunovCandidate_def]
  constructor
  · intro h
    have hmul := mul_lt_mul_of_pos_left (sub_pos.mp h) hα
    have hcan : α * (α⁻¹ * lyapunovCandidate Ω⁻¹ E) = lyapunovCandidate Ω⁻¹ E := by
      rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
    linarith
  · intro h
    have hmul := mul_lt_mul_of_pos_left h (inv_pos.mpr hα)
    rw [inv_mul_cancel₀ hα.ne'] at hmul
    linarith

/-- Jointly affine bound LMI $\begin{bmatrix} \alpha & E^\top \\ E & \Omega \end{bmatrix}$ in
$(\alpha, \Omega)$, equivalent to $E^\top \Omega^{-1} E \le \alpha$. -/
def affineBoundLMI (α : ℝ) (Ω : Matrix d d ℝ) (E : d → ℝ) :
    Matrix (Unit ⊕ d) (Unit ⊕ d) ℝ :=
  Matrix.fromBlocks (α • (1 : Matrix Unit Unit ℝ)) (Matrix.replicateRow Unit E)
    (Matrix.replicateCol Unit E) Ω

/-- Unfolding formula for `affineBoundLMI`. -/
theorem affineBoundLMI_def (α : ℝ) (Ω : Matrix d d ℝ) (E : d → ℝ) :
    affineBoundLMI α Ω E =
      Matrix.fromBlocks (α • (1 : Matrix Unit Unit ℝ)) (Matrix.replicateRow Unit E)
        (Matrix.replicateCol Unit E) Ω := by
  rfl

/-- Exact Schur-complement equivalence for `affineBoundLMI`: `(affineBoundLMI α Ω E).PosSemidef`
if and only if `lyapunovCandidate Ω⁻¹ E ≤ α`. -/
theorem affineBoundLMI_posSemidef_iff [Fintype d] [DecidableEq d] (α : ℝ) {Ω : Matrix d d ℝ}
    (hΩ : Ω.PosDef) (E : d → ℝ) :
    (affineBoundLMI α Ω E).PosSemidef ↔ lyapunovCandidate Ω⁻¹ E ≤ α := by
  let _ : Invertible Ω := hΩ.isUnit.invertible
  have hcol : Matrix.replicateCol Unit E = (Matrix.replicateRow Unit E)ᴴ := by
    ext i ⟨⟩; simp [Matrix.conjTranspose_apply]
  have hschur := Matrix.PosDef.fromBlocks₂₂ (α • (1 : Matrix Unit Unit ℝ))
    (Matrix.replicateRow Unit E) hΩ
  rw [affineBoundLMI_def, hcol, hschur, unit_posSemidef_iff, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, ← hcol,
    replicateRow_mul_mul_replicateCol E Ω⁻¹, ← lyapunovCandidate_def,
    sub_nonneg]

end

end LyapunovAndBoundLMI

/-! ### 2. Stability LMI, Counterexample, and Repaired Theorem 1 -/

section StabilityLMI

public section

variable {d u : Type*} [Fintype d] [DecidableEq d] [Fintype u]

/-- Literal stability LMI block matrix from `\eqref{eq221}` with $(2,2)$ block $-\Omega^{-1}$. -/
noncomputable def literalStabilityLMI (A_e A_c : Matrix d d ℝ) (B_c : Matrix d u ℝ)
    (Ω : Matrix d d ℝ) (PiMat : Matrix u d ℝ) : Matrix (d ⊕ d) (d ⊕ d) ℝ :=
  Matrix.fromBlocks ((Ω - 1) * Ω)
    (Ω * (A_e⁻¹)ᵀ * A_cᵀ * A_eᵀ + Ω * (Ω⁻¹)ᵀ * PiMatᵀ * B_cᵀ * A_eᵀ)
    (A_e * A_c * A_e⁻¹ * Ω + A_e * B_c * PiMat)
    (-Ω⁻¹)

/-- Unfolding formula for `literalStabilityLMI`. -/
theorem literalStabilityLMI_def (A_e A_c : Matrix d d ℝ) (B_c : Matrix d u ℝ) (Ω : Matrix d d ℝ)
    (PiMat : Matrix u d ℝ) :
    literalStabilityLMI A_e A_c B_c Ω PiMat =
      Matrix.fromBlocks ((Ω - 1) * Ω)
        (Ω * (A_e⁻¹)ᵀ * A_cᵀ * A_eᵀ + Ω * (Ω⁻¹)ᵀ * PiMatᵀ * B_cᵀ * A_eᵀ)
        (A_e * A_c * A_e⁻¹ * Ω + A_e * B_c * PiMat)
        (-Ω⁻¹) := by
  rfl

private lemma stabilityLMI_offDiag_eq (A_e A_c : Matrix d d ℝ) (B_c : Matrix d u ℝ)
    {Ω : Matrix d d ℝ} (hΩ : Ω.PosDef) (PiMat : Matrix u d ℝ) :
    let A_cl := closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)
    (Ω * (A_e⁻¹)ᵀ * A_cᵀ * A_eᵀ + Ω * (Ω⁻¹)ᵀ * PiMatᵀ * B_cᵀ * A_eᵀ = (A_cl * Ω)ᵀ) ∧
      (A_e * A_c * A_e⁻¹ * Ω + A_e * B_c * PiMat = A_cl * Ω) := by
  have hΩ_symm : Ωᵀ = Ω := (isSymm_of_posDef hΩ).eq
  have hΩinv_symm : (Ω⁻¹)ᵀ = Ω⁻¹ := (isSymm_of_posDef hΩ.inv).eq
  have hcancel : Ω * (Ω⁻¹)ᵀ = 1 := by
    rw [hΩinv_symm, Matrix.mul_nonsing_inv Ω (Ω.isUnit_iff_isUnit_det.mp hΩ.isUnit)]
  have h21 : A_e * A_c * A_e⁻¹ * Ω + A_e * B_c * PiMat =
      closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω) * Ω :=
    (closedLoopErrorMatrix_mul_omega A_e A_c B_c hΩ.isUnit PiMat).symm
  refine ⟨?_, h21⟩
  rw [← h21, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, hΩ_symm, hcancel,
    Matrix.one_mul, Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]

/-- Exact Schur-complement characterization of the literal stability LMI `\eqref{eq221}`: for
`Ω.PosDef` and `A_cl = closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)`,
`(-literalStabilityLMI ...).PosDef` holds if and only if
$(\Omega^{-1} - A_{\mathrm{cl}}^\top \Omega A_{\mathrm{cl}} - I).\mathrm{PosDef}$, in which the
quadratic term carries $\Omega = P_v^{-1}$ rather than $P_v$. -/
theorem neg_literalStabilityLMI_posDef_iff (A_e A_c : Matrix d d ℝ) (B_c : Matrix d u ℝ)
    {Ω : Matrix d d ℝ} (hΩ : Ω.PosDef) (PiMat : Matrix u d ℝ) :
    (-literalStabilityLMI A_e A_c B_c Ω PiMat).PosDef ↔
      (Ω⁻¹ -
        (closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω))ᵀ * Ω *
          closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω) - 1).PosDef := by
  let A_cl := closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)
  obtain ⟨h12, h21⟩ := stabilityLMI_offDiag_eq A_e A_c B_c hΩ PiMat
  change (-literalStabilityLMI A_e A_c B_c Ω PiMat).PosDef ↔
    (Ω⁻¹ - A_clᵀ * Ω * A_cl - 1).PosDef
  have hform : literalStabilityLMI A_e A_c B_c Ω PiMat =
      Matrix.fromBlocks ((Ω - 1) * Ω) (A_cl * Ω)ᵀ (A_cl * Ω)ᵀᵀ (-Ω⁻¹) := by
    rw [literalStabilityLMI_def, h12, h21, Matrix.transpose_transpose]
  rw [hform, Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ hΩ.inv,
    inv_inv_of_isUnit hΩ.isUnit]
  have hconj := Matrix.IsUnit.posDef_star_left_conjugate_iff hΩ.inv.isUnit
    (x := -((Ω - 1) * Ω + (A_cl * Ω)ᵀ * Ω * (A_cl * Ω)ᵀᵀ))
  rw [← hconj]
  have hid :
      star (Ω⁻¹) * (-((Ω - 1) * Ω + (A_cl * Ω)ᵀ * Ω * (A_cl * Ω)ᵀᵀ)) * Ω⁻¹ =
        Ω⁻¹ - A_clᵀ * Ω * A_cl - 1 := by
    have hΩinv_symm : Ω⁻¹ᴴ = Ω⁻¹ := hΩ.inv.isHermitian.eq
    have hΩ_symm : Ωᵀ = Ω := (isSymm_of_posDef hΩ).eq
    have hL : Ω⁻¹ * Ω = 1 := Matrix.nonsing_inv_mul Ω (Ω.isUnit_iff_isUnit_det.mp hΩ.isUnit)
    have hR : Ω * Ω⁻¹ = 1 := Matrix.mul_nonsing_inv Ω (Ω.isUnit_iff_isUnit_det.mp hΩ.isUnit)
    rw [Matrix.star_eq_conjTranspose, hΩinv_symm, Matrix.transpose_transpose,
      Matrix.transpose_mul, hΩ_symm]
    calc
      Ω⁻¹ * (-((Ω - 1) * Ω + Ω * A_clᵀ * Ω * (A_cl * Ω))) * Ω⁻¹
          = -(Ω⁻¹ * ((Ω - 1) * Ω) * Ω⁻¹) - Ω⁻¹ * (Ω * A_clᵀ * Ω * (A_cl * Ω)) * Ω⁻¹ := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul]
              abel
      _ = -(Ω⁻¹ * (Ω - 1) * (Ω * Ω⁻¹)) - (Ω⁻¹ * Ω) * A_clᵀ * Ω * A_cl * (Ω * Ω⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = -(Ω⁻¹ * (Ω - 1)) - A_clᵀ * Ω * A_cl := by
            rw [hR, hL, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
      _ = -(Ω⁻¹ * Ω - Ω⁻¹) - A_clᵀ * Ω * A_cl := by
            rw [Matrix.mul_sub, Matrix.mul_one]
      _ = Ω⁻¹ - A_clᵀ * Ω * A_cl - 1 := by
            rw [hL]; abel
  rw [hid]

/-- Connected benchmark counterexample to Theorem 1 under literal `\eqref{eq220}` and
`\eqref{eq221}`: on the 3-agent connected graph `tableOneGraph` with reduced invertible operator
`A_e = (Rᵀ * normalizedLaplacianMatrix tableOneGraph * R) ⊗ₖ I₁`, `A_c = I`, `B_c = 0`, `Π = 0`,
`Ω = (1 / 2)I`, `α = 2`, and `E₀ = (1 / 2, 1 / 2)`, both literal LMIs hold strictly (`PosDef`), yet
the closed-loop matrix `A_cl = I` fails to be Schur stable and `A_cl^k E₀` fails to converge to
`0`. -/
theorem exists_literalLMIs_posDef_not_isSchurStable_tableOneGraph :
    let R := Matrix.householderDisagreementBasis 2
    let A_e : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
      (Rᵀ * normalizedLaplacianMatrix tableOneGraph * R) ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let A_c : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 1
    let B_c : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 0
    let Ω : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let PiMat : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ := 0
    let α : ℝ := 2
    let E₀ : Fin 2 × Fin 1 → ℝ := fun _ ↦ 1 / 2
    IsUnit A_e ∧ 0 < α ∧ Ω.PosDef ∧
      (literalBoundLMI α Ω⁻¹ E₀).PosDef ∧
      (-literalStabilityLMI A_e A_c B_c Ω PiMat).PosDef ∧
      ¬ (closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)).IsSchurStable ∧
      ¬ Filter.Tendsto
        (fun k : ℕ ↦ (closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)) ^ k *ᵥ E₀)
        Filter.atTop (𝓝 0) := by
  intro R A_e A_c B_c Ω PiMat α E₀
  have hAe : IsUnit A_e := isUnit_reducedCompactErrorMatrix tableOneGraph_connected
    (Matrix.isDisagreementBasis_householderDisagreementBasis 2)
  have hΩ : Ω.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hAcl : closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω) = 1 := by
    dsimp only [closedLoopErrorMatrix, feedbackGain, A_c, B_c, PiMat]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    exact Matrix.mul_nonsing_inv A_e (A_e.isUnit_iff_isUnit_det.mp hAe)
  refine ⟨hAe, by norm_num, hΩ, ?_, ?_, ?_, ?_⟩
  · have hP : (Ω⁻¹).PosDef := hΩ.inv
    rw [literalBoundLMI_posDef_iff (by norm_num) hP, inv_inv_of_isUnit hΩ.isUnit]
    simp only [Ω, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct, E₀, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num
  · rw [neg_literalStabilityLMI_posDef_iff A_e A_c B_c hΩ PiMat, hAcl, Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one]
    have hsub : Ω⁻¹ - Ω - 1 = (1 / 2 : ℝ) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) := by
      dsimp only [Ω]
      rw [inv_smul_eq_of_isUnit isUnit_one (by norm_num), matrix_inv_one]
      ext i j; simp; ring
    rw [hsub]
    exact Matrix.PosDef.one.smul (by norm_num)
  · rw [hAcl, Matrix.isSchurStable_iff]
    intro hT
    have h00 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (𝓝 0) :=
      ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hT) (0, 0))) (0, 0)).congr fun k ↦ by simp
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h00
    exact one_ne_zero h10
  · rw [hAcl]
    intro hT
    have h0 : Filter.Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) Filter.atTop (𝓝 0) :=
      ((tendsto_pi_nhds.mp hT) (0, 0)).congr fun k ↦ by simp [E₀]
    have hval : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
    norm_num at hval

/-- Repaired stability LMI block matrix from `\eqref{eq221}` with $(2,2)$ block $-\Omega$ instead
of $-\Omega^{-1}$. -/
noncomputable def repairedStabilityLMI (A_e A_c : Matrix d d ℝ) (B_c : Matrix d u ℝ)
    (Ω : Matrix d d ℝ) (PiMat : Matrix u d ℝ) : Matrix (d ⊕ d) (d ⊕ d) ℝ :=
  Matrix.fromBlocks ((Ω - 1) * Ω)
    (Ω * (A_e⁻¹)ᵀ * A_cᵀ * A_eᵀ + Ω * (Ω⁻¹)ᵀ * PiMatᵀ * B_cᵀ * A_eᵀ)
    (A_e * A_c * A_e⁻¹ * Ω + A_e * B_c * PiMat)
    (-Ω)

/-- Unfolding formula for `repairedStabilityLMI`. -/
theorem repairedStabilityLMI_def (A_e A_c : Matrix d d ℝ) (B_c : Matrix d u ℝ) (Ω : Matrix d d ℝ)
    (PiMat : Matrix u d ℝ) :
    repairedStabilityLMI A_e A_c B_c Ω PiMat =
      Matrix.fromBlocks ((Ω - 1) * Ω)
        (Ω * (A_e⁻¹)ᵀ * A_cᵀ * A_eᵀ + Ω * (Ω⁻¹)ᵀ * PiMatᵀ * B_cᵀ * A_eᵀ)
        (A_e * A_c * A_e⁻¹ * Ω + A_e * B_c * PiMat)
        (-Ω) := by
  rfl

/-- Exact Schur-complement equivalence for `repairedStabilityLMI`: for `Ω.PosDef` and
`A_cl = closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)`,
`(-repairedStabilityLMI A_e A_c B_c Ω PiMat).PosDef` if and only if
`(Matrix.steinLinearMap A_cl Ω⁻¹ - 1).PosDef`, i.e., $P_v - A_{\mathrm{cl}}^\top P_v A_{\mathrm{cl}}
- I > 0$ with $P_v = \Omega^{-1}$ (`\eqref{eq33}`). -/
theorem neg_repairedStabilityLMI_posDef_iff (A_e A_c : Matrix d d ℝ) (B_c : Matrix d u ℝ)
    {Ω : Matrix d d ℝ} (hΩ : Ω.PosDef) (PiMat : Matrix u d ℝ) :
    (-repairedStabilityLMI A_e A_c B_c Ω PiMat).PosDef ↔
      (Matrix.steinLinearMap
        (closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)) Ω⁻¹ - 1).PosDef := by
  let A_cl := closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)
  obtain ⟨h12, h21⟩ := stabilityLMI_offDiag_eq A_e A_c B_c hΩ PiMat
  change (-repairedStabilityLMI A_e A_c B_c Ω PiMat).PosDef ↔
    (Matrix.steinLinearMap A_cl Ω⁻¹ - 1).PosDef
  have hform : repairedStabilityLMI A_e A_c B_c Ω PiMat =
      Matrix.fromBlocks ((Ω - 1) * Ω) (A_cl * Ω)ᵀ (A_cl * Ω)ᵀᵀ (-Ω) := by
    rw [repairedStabilityLMI_def, h12, h21, Matrix.transpose_transpose]
  rw [hform, Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ hΩ]
  have hconj := Matrix.IsUnit.posDef_star_left_conjugate_iff hΩ.inv.isUnit
    (x := -((Ω - 1) * Ω + (A_cl * Ω)ᵀ * Ω⁻¹ * (A_cl * Ω)ᵀᵀ))
  rw [← hconj]
  have hid :
      star (Ω⁻¹) * (-((Ω - 1) * Ω + (A_cl * Ω)ᵀ * Ω⁻¹ * (A_cl * Ω)ᵀᵀ)) * Ω⁻¹ =
        Matrix.steinLinearMap A_cl Ω⁻¹ - 1 := by
    have hΩinv_symm : Ω⁻¹ᴴ = Ω⁻¹ := hΩ.inv.isHermitian.eq
    have hΩ_symm : Ωᵀ = Ω := (isSymm_of_posDef hΩ).eq
    have hL : Ω⁻¹ * Ω = 1 := Matrix.nonsing_inv_mul Ω (Ω.isUnit_iff_isUnit_det.mp hΩ.isUnit)
    have hR : Ω * Ω⁻¹ = 1 := Matrix.mul_nonsing_inv Ω (Ω.isUnit_iff_isUnit_det.mp hΩ.isUnit)
    rw [Matrix.star_eq_conjTranspose, hΩinv_symm, Matrix.transpose_transpose,
      Matrix.transpose_mul, hΩ_symm, Matrix.steinLinearMap_apply]
    calc
      Ω⁻¹ * (-((Ω - 1) * Ω + Ω * A_clᵀ * Ω⁻¹ * (A_cl * Ω))) * Ω⁻¹
          = -(Ω⁻¹ * ((Ω - 1) * Ω) * Ω⁻¹) - Ω⁻¹ * (Ω * A_clᵀ * Ω⁻¹ * (A_cl * Ω)) * Ω⁻¹ := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul]
              abel
      _ = -(Ω⁻¹ * (Ω - 1) * (Ω * Ω⁻¹)) - (Ω⁻¹ * Ω) * A_clᵀ * Ω⁻¹ * A_cl * (Ω * Ω⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = -(Ω⁻¹ * (Ω - 1)) - A_clᵀ * Ω⁻¹ * A_cl := by
            rw [hR, hL, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
      _ = -(Ω⁻¹ * Ω - Ω⁻¹) - A_clᵀ * Ω⁻¹ * A_cl := by
            rw [Matrix.mul_sub, Matrix.mul_one]
      _ = Ω⁻¹ - A_clᵀ * Ω⁻¹ * A_cl - 1 := by
            rw [hL]; abel
  rw [hid]

/-- Under `Ω.PosDef` and `(-repairedStabilityLMI A_e A_c B_c Ω PiMat).PosDef`, the closed-loop error
matrix `closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)` is Schur stable. -/
theorem isSchurStable_closedLoopErrorMatrix_of_repairedStabilityLMI
    (A_e A_c : Matrix d d ℝ) (B_c : Matrix d u ℝ) {Ω : Matrix d d ℝ} (hΩ : Ω.PosDef)
    (PiMat : Matrix u d ℝ) (hStab : (-repairedStabilityLMI A_e A_c B_c Ω PiMat).PosDef) :
    (closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)).IsSchurStable := by
  let A_cl := closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)
  have hDiff : (Matrix.steinLinearMap A_cl Ω⁻¹ - 1).PosDef :=
    (neg_repairedStabilityLMI_posDef_iff A_e A_c B_c hΩ PiMat).mp hStab
  have hStein : (Matrix.steinLinearMap A_cl Ω⁻¹).PosDef :=
    Matrix.posDef_of_posDef_of_posSemidef_sub Matrix.PosDef.one hDiff.posSemidef
  exact Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
    ⟨Ω⁻¹, Matrix.steinLinearMap A_cl Ω⁻¹, hΩ.inv, hStein, rfl⟩

/-- Under `Ω.PosDef` and `(-repairedStabilityLMI A_e A_c B_c Ω PiMat).PosDef`, every closed-loop
error trajectory `k ↦ A_cl ^ k *ᵥ E₀` converges to `0` as `k → ∞`. -/
theorem tendsto_closedLoopError_zero_of_repairedStabilityLMI
    (A_e A_c : Matrix d d ℝ) (B_c : Matrix d u ℝ) {Ω : Matrix d d ℝ} (hΩ : Ω.PosDef)
    (PiMat : Matrix u d ℝ) (hStab : (-repairedStabilityLMI A_e A_c B_c Ω PiMat).PosDef)
    (E₀ : d → ℝ) :
    Filter.Tendsto
      (fun k : ℕ ↦ (closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)) ^ k *ᵥ E₀)
      Filter.atTop (𝓝 0) := by
  have hSchur := isSchurStable_closedLoopErrorMatrix_of_repairedStabilityLMI
    A_e A_c B_c hΩ PiMat hStab
  have hCont : Continuous (fun M : Matrix d d ℝ ↦ M *ᵥ E₀) := by fun_prop
  have h0 := (hCont.tendsto 0).comp (Matrix.isSchurStable_iff.mp hSchur)
  rw [Matrix.zero_mulVec] at h0
  exact h0

/-- Strict Lyapunov decrease along nonzero states `E ≠ 0` under the repaired stability LMI. -/
theorem lyapunovCandidate_strict_anti_of_repairedStabilityLMI
    (A_e A_c : Matrix d d ℝ) (B_c : Matrix d u ℝ) {Ω : Matrix d d ℝ} (hΩ : Ω.PosDef)
    (PiMat : Matrix u d ℝ) (hStab : (-repairedStabilityLMI A_e A_c B_c Ω PiMat).PosDef)
    {E : d → ℝ} (hE : E ≠ 0) :
    lyapunovCandidate Ω⁻¹ (closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω) *ᵥ E) <
      lyapunovCandidate Ω⁻¹ E := by
  let A_cl := closedLoopErrorMatrix A_e A_c B_c (feedbackGain PiMat Ω)
  have hDiff : (Matrix.steinLinearMap A_cl Ω⁻¹ - 1).PosDef :=
    (neg_repairedStabilityLMI_posDef_iff A_e A_c B_c hΩ PiMat).mp hStab
  have hStein : (Matrix.steinLinearMap A_cl Ω⁻¹).PosDef :=
    Matrix.posDef_of_posDef_of_posSemidef_sub Matrix.PosDef.one hDiff.posSemidef
  have hpos : 0 < E ⬝ᵥ (Matrix.steinLinearMap A_cl Ω⁻¹ *ᵥ E) := by
    simpa [star_trivial] using hStein.dotProduct_mulVec_pos hE
  rw [← Matrix.dotProduct_steinLinearMap_mulVec A_cl Ω⁻¹ E] at hpos
  change lyapunovCandidate Ω⁻¹ (A_cl *ᵥ E) < lyapunovCandidate Ω⁻¹ E
  rw [lyapunovCandidate_def, lyapunovCandidate_def]
  linarith

/-- **Repaired Theorem 1 (LMPC Asymptotic Stability)**: for $\alpha > 0$, $\Omega > 0$, initial
error $E_0$, and feedback gain $K = \Pi \Omega^{-1}$ satisfying the repaired LMIs
`repairedBoundLMI α Ω E₀ ≥ 0` and `repairedStabilityLMI A_e A_c B_c Ω PiMat < 0`, with
$P_v = \Omega^{-1}$ and $A_{\mathrm{cl}} = A_e A_c A_e^{-1} + A_e B_c K$:
1. $P_v > 0$ and $\mathcal{L}_{A_{\mathrm{cl}}}(P_v) - I > 0$;
2. $A_{\mathrm{cl}}$ is Schur stable, with all complex eigenvalues inside the open unit disk;
3. every closed-loop trajectory $(A_{\mathrm{cl}}^k E_0)_{k \ge 0}$ decays exponentially to $0$;
4. $V(A_{\mathrm{cl}}^k E_0) \le \alpha$ for all $k$, and $V$ strictly decreases along every
   nonzero trajectory state. -/
theorem repairedLMPC_theoremOne {α : ℝ} (hα : 0 < α) (A_e A_c : Matrix d d ℝ)
    (B_c : Matrix d u ℝ) {Ω : Matrix d d ℝ} (hΩ : Ω.PosDef) (PiMat : Matrix u d ℝ) (E₀ : d → ℝ)
    (hBound : (repairedBoundLMI α Ω E₀).PosSemidef)
    (hStab : (-repairedStabilityLMI A_e A_c B_c Ω PiMat).PosDef) :
    let K := feedbackGain PiMat Ω
    let P_v := Ω⁻¹
    let A_cl := closedLoopErrorMatrix A_e A_c B_c K
    P_v.PosDef ∧
      (Matrix.steinLinearMap A_cl P_v - 1).PosDef ∧
      A_cl.IsSchurStable ∧
      (∀ μ ∈ spectrum ℂ (A_cl.map Complex.ofRealHom), ‖μ‖ < 1) ∧
      Filter.Tendsto (fun k : ℕ ↦ (A_cl ^ k) *ᵥ E₀) Filter.atTop (𝓝 0) ∧
      (∃ M > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (k : ℕ) (x : d → ℝ),
          ‖WithLp.toLp 2 ((A_cl ^ k) *ᵥ x)‖ ≤ M * γ ^ k * ‖WithLp.toLp 2 x‖) ∧
      (∀ k : ℕ, lyapunovCandidate P_v ((A_cl ^ k) *ᵥ E₀) ≤ α) ∧
      (∀ k : ℕ, (A_cl ^ k) *ᵥ E₀ ≠ 0 →
        lyapunovCandidate P_v ((A_cl ^ (k + 1)) *ᵥ E₀) <
          lyapunovCandidate P_v ((A_cl ^ k) *ᵥ E₀)) := by
  intro K P_v A_cl
  have hPv : P_v.PosDef := hΩ.inv
  have hDiff : (Matrix.steinLinearMap A_cl P_v - 1).PosDef :=
    (neg_repairedStabilityLMI_posDef_iff A_e A_c B_c hΩ PiMat).mp hStab
  have hSchur : A_cl.IsSchurStable :=
    isSchurStable_closedLoopErrorMatrix_of_repairedStabilityLMI A_e A_c B_c hΩ PiMat hStab
  have hV0 : lyapunovCandidate P_v E₀ ≤ α := (repairedBoundLMI_posSemidef_iff hα hΩ E₀).mp hBound
  have hDec : ∀ k : ℕ,
      lyapunovCandidate P_v ((A_cl ^ (k + 1)) *ᵥ E₀) ≤ lyapunovCandidate P_v ((A_cl ^ k) *ᵥ E₀) :=
    fun k ↦ by
      have hnext : (A_cl ^ (k + 1)) *ᵥ E₀ = A_cl *ᵥ ((A_cl ^ k) *ᵥ E₀) := by
        rw [pow_succ', Matrix.mulVec_mulVec]
      rw [hnext]
      by_cases hk : (A_cl ^ k) *ᵥ E₀ = 0
      · simp [hk]
      · exact (lyapunovCandidate_strict_anti_of_repairedStabilityLMI
          A_e A_c B_c hΩ PiMat hStab hk).le
  refine ⟨hPv, hDiff, hSchur,
    Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hSchur,
    tendsto_closedLoopError_zero_of_repairedStabilityLMI A_e A_c B_c hΩ PiMat hStab E₀,
    Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hSchur, fun k ↦ ?_, fun k hk ↦ ?_⟩
  · induction k with
    | zero => simpa using hV0
    | succ k ih => exact (hDec k).trans ih
  · have hnext : (A_cl ^ (k + 1)) *ᵥ E₀ = A_cl *ᵥ ((A_cl ^ k) *ᵥ E₀) := by
      rw [pow_succ', Matrix.mulVec_mulVec]
    rw [hnext]
    exact lyapunovCandidate_strict_anti_of_repairedStabilityLMI A_e A_c B_c hΩ PiMat hStab hk

end

end StabilityLMI

/-! ### 3. Cost Telescoping and Infinite/Finite-Horizon Bounds -/

section CostTelescoping

public section

variable {d u : Type*} [Fintype d] [Fintype u]

/-- Single-step Lyapunov stage-cost decrease (`\eqref{eq23}`): if
$\mathcal{L}_{A_{\mathrm{cl}}}(P_v) - (P_J + K^\top Q_J K) \ge 0$, then
$V(A_{\mathrm{cl}} E) - V(E) \le -(E^\top P_J E + (KE)^\top Q_J (KE))$. -/
theorem lyapunovCandidate_step_sub_le_of_steinLinearMap_sub_posSemidef
    (A_cl P_v P_J : Matrix d d ℝ) (Q_J : Matrix u u ℝ) (K : Matrix u d ℝ)
    (hDesc : (Matrix.steinLinearMap A_cl P_v - (P_J + Kᵀ * Q_J * K)).PosSemidef) (E : d → ℝ) :
    lyapunovCandidate P_v (A_cl *ᵥ E) - lyapunovCandidate P_v E ≤
      -(E ⬝ᵥ (P_J *ᵥ E) + (K *ᵥ E) ⬝ᵥ (Q_J *ᵥ (K *ᵥ E))) := by
  have hquad : 0 ≤ E ⬝ᵥ ((Matrix.steinLinearMap A_cl P_v - (P_J + Kᵀ * Q_J * K)) *ᵥ E) := by
    simpa [star_trivial] using hDesc.dotProduct_mulVec_nonneg E
  have hK : (K *ᵥ E) ⬝ᵥ (Q_J *ᵥ (K *ᵥ E)) = E ⬝ᵥ ((Kᵀ * Q_J * K) *ᵥ E) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec E Kᵀ (Q_J *ᵥ (K *ᵥ E)), Matrix.vecMul_transpose]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.add_mulVec, dotProduct_add,
    ← Matrix.dotProduct_steinLinearMap_mulVec A_cl P_v E, ← hK] at hquad
  rw [lyapunovCandidate_def, lyapunovCandidate_def]
  linarith

variable [DecidableEq d]

/-- Finite-horizon telescoping bound (`\eqref{eq24}`): summing stage costs over $p \in [0, N)$
along `p ↦ A_cl ^ p *ᵥ E₀` is bounded above by `lyapunovCandidate P_v E₀`. -/
theorem sum_stageCost_range_le_lyapunovCandidate {A_cl P_v P_J : Matrix d d ℝ}
    {Q_J : Matrix u u ℝ} {K : Matrix u d ℝ} (hPv : P_v.PosSemidef)
    (hDesc : (Matrix.steinLinearMap A_cl P_v - (P_J + Kᵀ * Q_J * K)).PosSemidef)
    (E₀ : d → ℝ) (N : ℕ) :
    ∑ p ∈ Finset.range N,
        (((A_cl ^ p) *ᵥ E₀) ⬝ᵥ (P_J *ᵥ ((A_cl ^ p) *ᵥ E₀)) +
          (K *ᵥ ((A_cl ^ p) *ᵥ E₀)) ⬝ᵥ (Q_J *ᵥ (K *ᵥ ((A_cl ^ p) *ᵥ E₀)))) ≤
      lyapunovCandidate P_v E₀ := by
  have hstep : ∀ p : ℕ,
      (((A_cl ^ p) *ᵥ E₀) ⬝ᵥ (P_J *ᵥ ((A_cl ^ p) *ᵥ E₀)) +
        (K *ᵥ ((A_cl ^ p) *ᵥ E₀)) ⬝ᵥ (Q_J *ᵥ (K *ᵥ ((A_cl ^ p) *ᵥ E₀)))) ≤
      ((A_cl ^ p) *ᵥ E₀) ⬝ᵥ (Matrix.steinLinearMap A_cl P_v *ᵥ ((A_cl ^ p) *ᵥ E₀)) := by
    intro p
    have hq :=
      lyapunovCandidate_step_sub_le_of_steinLinearMap_sub_posSemidef A_cl P_v P_J Q_J K hDesc
        ((A_cl ^ p) *ᵥ E₀)
    rw [lyapunovCandidate_def, lyapunovCandidate_def] at hq
    have hstein := Matrix.dotProduct_steinLinearMap_mulVec A_cl P_v ((A_cl ^ p) *ᵥ E₀)
    linarith
  have hsum :
      (∑ p ∈ Finset.range N,
        (((A_cl ^ p) *ᵥ E₀) ⬝ᵥ (P_J *ᵥ ((A_cl ^ p) *ᵥ E₀)) +
          (K *ᵥ ((A_cl ^ p) *ᵥ E₀)) ⬝ᵥ (Q_J *ᵥ (K *ᵥ ((A_cl ^ p) *ᵥ E₀))))) ≤
      ∑ p ∈ Finset.range N,
        ((A_cl ^ p) *ᵥ E₀) ⬝ᵥ (Matrix.steinLinearMap A_cl P_v *ᵥ ((A_cl ^ p) *ᵥ E₀)) :=
    Finset.sum_le_sum fun p _ ↦ hstep p
  rw [Matrix.sum_dotProduct_steinLinearMap_pow_mulVec A_cl P_v E₀ N,
    ← lyapunovCandidate_def] at hsum
  have hVN : 0 ≤ ((A_cl ^ N) *ᵥ E₀) ⬝ᵥ (P_v *ᵥ ((A_cl ^ N) *ᵥ E₀)) := by
    simpa [star_trivial] using hPv.dotProduct_mulVec_nonneg ((A_cl ^ N) *ᵥ E₀)
  linarith

/-- Finite-horizon compact cost bound (`\eqref{eq20}`, `\eqref{eq25}`, `\eqref{eq27}`): along
closed-loop error trajectories `E (k + p) = A_cl ^ p *ᵥ E k` and feedback `U = K E`, the compact
horizon cost `compactHorizonCost P Q E U k N_α` is bounded above by `V(E k)` and by `α`. -/
theorem compactHorizonCost_le_lyapunovCandidate_and_le_alpha {V n m : Type*}
    [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Fintype m]
    {α : ℝ} (hα : 0 < α) {Ω A_cl : Matrix (V × n) (V × n) ℝ} (hΩ : Ω.PosDef)
    {P : Matrix n n ℝ} {Q : Matrix m m ℝ} {K : Matrix (V × m) (V × n) ℝ}
    (hDesc : (Matrix.steinLinearMap A_cl Ω⁻¹ -
      (compactWeightMatrix P + Kᵀ * compactWeightMatrix Q * K)).PosSemidef)
    {E : ℕ → V × n → ℝ} {U : ℕ → V × m → ℝ} {k : ℕ} (N_α : ℕ)
    (hBound : (repairedBoundLMI α Ω (E k)).PosSemidef)
    (hE : ∀ p : ℕ, E (k + p) = (A_cl ^ p) *ᵥ E k)
    (hU : ∀ p : ℕ, U (k + p) = compactFeedbackLaw K (E (k + p))) :
    compactHorizonCost P Q E U k N_α ≤ lyapunovCandidate Ω⁻¹ (E k) ∧
      lyapunovCandidate Ω⁻¹ (E k) ≤ α := by
  have hV : lyapunovCandidate Ω⁻¹ (E k) ≤ α :=
    (repairedBoundLMI_posSemidef_iff hα hΩ (E k)).mp hBound
  have hsum := sum_stageCost_range_le_lyapunovCandidate hΩ.inv.posSemidef hDesc (E k) (N_α + 1)
  refine ⟨?_, hV⟩
  rw [compactHorizonCost_def]
  refine le_trans (Finset.sum_le_sum fun p _ ↦ le_of_eq ?_) hsum
  rw [hU p, compactFeedbackLaw_def, hE p]

/-- Infinite-horizon telescoping bound (`\eqref{eq24}`–`\eqref{eq25}`): under positive semidefinite
weights `P_J, Q_J` and the stage-cost decrease inequality, the infinite-horizon stage cost is
summable and bounded above by `lyapunovCandidate P_v E₀`. -/
theorem summable_and_tsum_stageCost_le_lyapunovCandidate {A_cl P_v P_J : Matrix d d ℝ}
    {Q_J : Matrix u u ℝ} {K : Matrix u d ℝ} (hPv : P_v.PosSemidef)
    (hPJ : P_J.PosSemidef) (hQJ : Q_J.PosSemidef)
    (hDesc : (Matrix.steinLinearMap A_cl P_v - (P_J + Kᵀ * Q_J * K)).PosSemidef) (E₀ : d → ℝ) :
    let stage : ℕ → ℝ := fun p ↦
      ((A_cl ^ p) *ᵥ E₀) ⬝ᵥ (P_J *ᵥ ((A_cl ^ p) *ᵥ E₀)) +
        (K *ᵥ ((A_cl ^ p) *ᵥ E₀)) ⬝ᵥ (Q_J *ᵥ (K *ᵥ ((A_cl ^ p) *ᵥ E₀)))
    Summable stage ∧ (∑' p : ℕ, stage p) ≤ lyapunovCandidate P_v E₀ := by
  intro stage
  have hnn : ∀ p : ℕ, 0 ≤ stage p := fun p ↦ by
    refine add_nonneg ?_ ?_
    · simpa [star_trivial] using hPJ.dotProduct_mulVec_nonneg ((A_cl ^ p) *ᵥ E₀)
    · simpa [star_trivial] using hQJ.dotProduct_mulVec_nonneg (K *ᵥ ((A_cl ^ p) *ᵥ E₀))
  have hbd : ∀ N : ℕ, ∑ p ∈ Finset.range N, stage p ≤ lyapunovCandidate P_v E₀ :=
    sum_stageCost_range_le_lyapunovCandidate hPv hDesc E₀
  have hsum : Summable stage := summable_of_sum_range_le hnn hbd
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hbd⟩

/-- Sufficient compatibility between `\eqref{eq33}` (`steinLinearMap A_cl P_v - 1 > 0`) and
`\eqref{eq23}`: if `P_J + Kᵀ * Q_J * K ≤ 1` in the Loewner order, then
`steinLinearMap A_cl P_v - (P_J + Kᵀ * Q_J * K) ≥ 0`. -/
theorem steinLinearMap_sub_stageWeight_posSemidef_of_weight_le_one
    {A_cl P_v P_J : Matrix d d ℝ} {Q_J : Matrix u u ℝ} {K : Matrix u d ℝ}
    (hStein : (Matrix.steinLinearMap A_cl P_v - 1).PosDef)
    (hW : (1 - (P_J + Kᵀ * Q_J * K)).PosSemidef) :
    (Matrix.steinLinearMap A_cl P_v - (P_J + Kᵀ * Q_J * K)).PosSemidef := by
  have hadd : (Matrix.steinLinearMap A_cl P_v - 1) + (1 - (P_J + Kᵀ * Q_J * K)) =
      Matrix.steinLinearMap A_cl P_v - (P_J + Kᵀ * Q_J * K) := by
    abel
  rw [← hadd]
  exact hStein.posSemidef.add hW

/-- Without an upper bound on `P_J + Kᵀ * Q_J * K`, the Stein condition `\eqref{eq33}` alone does
not imply the cost-decrease inequality `\eqref{eq23}`. -/
theorem exists_steinLinearMap_sub_one_posDef_not_stageCost_decrease :
    ∃ (A_cl P_v P_J Q_J K : Matrix (Fin 1) (Fin 1) ℝ) (E : Fin 1 → ℝ),
      P_v.PosDef ∧ P_J.PosDef ∧ Q_J.PosDef ∧
      (Matrix.steinLinearMap A_cl P_v - 1).PosDef ∧
      -(E ⬝ᵥ (P_J *ᵥ E) + (K *ᵥ E) ⬝ᵥ (Q_J *ᵥ (K *ᵥ E))) <
        lyapunovCandidate P_v (A_cl *ᵥ E) - lyapunovCandidate P_v E := by
  refine ⟨0, (2 : ℝ) • 1, (10 : ℝ) • 1, 1, 0, fun _ ↦ 1,
    Matrix.PosDef.one.smul (by norm_num),
    Matrix.PosDef.one.smul (by norm_num), Matrix.PosDef.one, ?_, ?_⟩
  · have hsub : Matrix.steinLinearMap (0 : Matrix (Fin 1) (Fin 1) ℝ) ((2 : ℝ) • 1) - 1 = 1 := by
      ext i j; simp [Matrix.steinLinearMap_apply]; ring
    rw [hsub]
    exact Matrix.PosDef.one
  · simp [lyapunovCandidate, dotProduct, Matrix.mulVec]
    norm_num

end

end CostTelescoping

end Papers.arxiv_2512_03708
