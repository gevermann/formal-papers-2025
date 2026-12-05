module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaorong Zou,
"Trigonometric Interpolation Based Approach for Second Order ODE with Mixed Boundary Conditions",
arXiv:2505.07183 (v1), https://arxiv.org/abs/2505.07183.
Original paper copyright (c) 2025 Xiaorong Zou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Collocation.SineCollocation
public import Papers.arxiv_2505_07183.ContinuousBVP

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Nonlinear TIBA Collocation System, Reconstruction, and Jacobian

Formalization of Section 3 ("TIBA for Second Order Nonlinear ODE") and Appendix A of Xiaorong Zou,
*"Trigonometric Interpolation Based Approach for Second Order ODE with Mixed Boundary Conditions"*
(`arXiv:2505.07183v1`), under standard Lean axioms.

## Main declarations

* **Orthogonal discrete sine normalization & grid recovery**:
  `Papers.arxiv_2505_07183.orthoSineMatrix`,
  `Papers.arxiv_2505_07183.orthoSineMatrix_mul_self`,
  `Papers.arxiv_2505_07183.sineInvLaplacianMatrix_eq_orthoSineMatrix`,
  `Papers.arxiv_2505_07183.tibaReconstruct`,
  `Papers.arxiv_2505_07183.tibaReconstructDeriv`,
  `Papers.arxiv_2505_07183.tibaReconstructDeriv2`,
  `Papers.arxiv_2505_07183.tibaReconstruct_halfGridNode`,
  `Papers.arxiv_2505_07183.tibaReconstructDeriv_halfGridNode`,
  `Papers.arxiv_2505_07183.sineInvLaplacianMatrix_mulVec_tibaReconstructDeriv2`,
  `Papers.arxiv_2505_07183.tibaReconstruct_eq_of_trigAntiderivVal`.
* **Nonlinear TIBA collocation system & Algorithm 3.1 equivalence**:
  `Papers.arxiv_2505_07183.nonlinearTIBAResidual`,
  `Papers.arxiv_2505_07183.nonlinearTIBAResidual_boundary_eq_zero_iff`,
  `Papers.arxiv_2505_07183.nonlinearTIBAResidual_interior_eq_zero_iff`,
  `Papers.arxiv_2505_07183.nonlinearTIBAResidual_eq_zero_iff`,
  `Papers.arxiv_2505_07183.nonlinearTIBAResidual_eq_zero_of_trigAntideriv_sol`.
* **Closed-form Jacobian and Fréchet differentiability**:
  `Papers.arxiv_2505_07183.nonlinearTIBAJacobian`,
  `Papers.arxiv_2505_07183.hasFDerivAt_nonlinearTIBAResidual`.

## Source correspondence

* `arXiv:2505.07183v1`, §3:
  * `\label{eq:z_M_nonlinear}`–`\label{eq:UAV}` (lines 135–202): trigonometric antiderivative
    ansatz, orthogonal sine matrix `O`, inverse Dirichlet Laplacian `Θ`, discrete second-derivative
    collocation, and `U = A V`.
  * `\label{eq:top}`–`\label{eq:bottom}` (lines 204–224) & Appendix A (`\label{appendix:eq:UAV}`,
    lines 544–598): closed-form cotangent/tangent entries of `A` and singularity `A *ᵥ 1 = 0`.
  * `\label{eq:alpha}`, `\label{alg:nonlinearODE}`
    (lines 226–247): `(M + 1)`-dimensional nonlinear TIBA system `H(V) = 0` and Algorithm 3.1.
  * Line 249: closed-form Jacobian `∂h_i / ∂v_j` of the nonlinear TIBA residual.

## Formalization Notes

* **§3 orthogonal sine factor (line 176)**: Given `S * S = (M / 2) • 1` on `Fin (M - 1)`, the
  orthogonal symmetric matrix satisfying `O * O = 1` and `Θ = O * diag(1 / K²) * O` is
  `O = √(2 / M) • S` (`orthoSineMatrix (M - 1)`) rather than `√(M / 2) • S`.
-/

@[expose] public section

open scoped BigOperators ContDiff Matrix

namespace Papers.arxiv_2505_07183

/-! ### 1. Orthogonal Discrete Sine Normalization and Trigonometric Reconstruction -/

section Reconstruction

/-- Symmetric orthogonal discrete sine matrix `O = √(2 / (m + 1)) • S_m` (`= dstOneMatrix m`). -/
noncomputable def orthoSineMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Real.sqrt (2 / ((m : ℝ) + 1)) • SineCollocation.rawSineMatrix m

theorem orthoSineMatrix_def (m : ℕ) :
    orthoSineMatrix m = Real.sqrt (2 / ((m : ℝ) + 1)) • SineCollocation.rawSineMatrix m := rfl

@[simp, grind =]
theorem orthoSineMatrix_apply (m : ℕ) (i j : Fin m) :
    orthoSineMatrix m i j =
      Real.sqrt (2 / ((m : ℝ) + 1)) * SineCollocation.rawSineMatrix m i j := rfl

/-- `orthoSineMatrix m` coincides with `Matrix.dstOneMatrix m`. -/
theorem orthoSineMatrix_eq_dstOneMatrix (m : ℕ) :
    orthoSineMatrix m = Matrix.dstOneMatrix m :=
  (SineCollocation.dstOneMatrix_eq_sqrt_smul_rawSineMatrix m).symm

/-- `orthoSineMatrix m` is symmetric. -/
theorem isSymm_orthoSineMatrix (m : ℕ) : (orthoSineMatrix m).IsSymm := by
  rw [orthoSineMatrix_eq_dstOneMatrix]
  exact Matrix.isSymm_dstOneMatrix m

/-- `orthoSineMatrix m` is an involution (`O * O = 1`), repairing the `√(M / 2)` typo on line 176
of `arXiv:2505.07183v1` (where `m = M - 1`). -/
@[simp]
theorem orthoSineMatrix_mul_self (m : ℕ) : orthoSineMatrix m * orthoSineMatrix m = 1 := by
  rw [orthoSineMatrix_eq_dstOneMatrix]
  exact Matrix.dstOneMatrix_mul_self m

/-- Spectral inverse Dirichlet Laplacian `Θ_m = O * diag(1 / (j + 1)²) * O`. -/
theorem sineInvLaplacianMatrix_eq_orthoSineMatrix (m : ℕ) :
    SineCollocation.sineInvLaplacianMatrix m =
      orthoSineMatrix m *
        Matrix.diagonal (fun j : Fin m ↦ 1 / (((j.1 + 1 : ℕ) : ℝ) ^ 2)) *
        orthoSineMatrix m := by
  rw [SineCollocation.sineInvLaplacianMatrix_def, orthoSineMatrix_eq_dstOneMatrix]

/-- Reconstructed trigonometric antiderivative solution `ṽ_M` from nodal vector
`V : Fin (M + 1) → ℝ` (Algorithm 3.1 step 4). -/
noncomputable def tibaReconstruct (b : ℝ) (M : ℕ) (V : Fin (M + 1) → ℝ) : ℝ → ℝ :=
  SineCollocation.trigAntiderivVal b M (SineCollocation.recoverSlope b M V) (V 0)
    (SineCollocation.recoverSineCoeff b M V)

theorem tibaReconstruct_def (b : ℝ) (M : ℕ) (V : Fin (M + 1) → ℝ) :
    tibaReconstruct b M V = SineCollocation.trigAntiderivVal b M
      (SineCollocation.recoverSlope b M V) (V 0) (SineCollocation.recoverSineCoeff b M V) := rfl

@[simp, grind =]
theorem tibaReconstruct_apply (b : ℝ) (M : ℕ) (V : Fin (M + 1) → ℝ) (x : ℝ) :
    tibaReconstruct b M V x = SineCollocation.trigAntiderivVal b M
      (SineCollocation.recoverSlope b M V) (V 0) (SineCollocation.recoverSineCoeff b M V) x := rfl

/-- First derivative `ũ_M` of `tibaReconstruct b M V`. -/
noncomputable def tibaReconstructDeriv (b : ℝ) (M : ℕ) (V : Fin (M + 1) → ℝ) : ℝ → ℝ :=
  SineCollocation.trigAntiderivDeriv b M (SineCollocation.recoverSlope b M V)
    (SineCollocation.recoverSineCoeff b M V)

theorem tibaReconstructDeriv_def (b : ℝ) (M : ℕ) (V : Fin (M + 1) → ℝ) :
    tibaReconstructDeriv b M V = SineCollocation.trigAntiderivDeriv b M
      (SineCollocation.recoverSlope b M V) (SineCollocation.recoverSineCoeff b M V) := rfl

@[simp, grind =]
theorem tibaReconstructDeriv_apply (b : ℝ) (M : ℕ) (V : Fin (M + 1) → ℝ) (x : ℝ) :
    tibaReconstructDeriv b M V x = SineCollocation.trigAntiderivDeriv b M
      (SineCollocation.recoverSlope b M V) (SineCollocation.recoverSineCoeff b M V) x := rfl

/-- Second derivative `z̃_M` of `tibaReconstruct b M V`. -/
noncomputable def tibaReconstructDeriv2 (b : ℝ) (M : ℕ) (V : Fin (M + 1) → ℝ) : ℝ → ℝ :=
  SineCollocation.trigAntiderivDeriv2 b M (SineCollocation.recoverSineCoeff b M V)

theorem tibaReconstructDeriv2_def (b : ℝ) (M : ℕ) (V : Fin (M + 1) → ℝ) :
    tibaReconstructDeriv2 b M V =
      SineCollocation.trigAntiderivDeriv2 b M (SineCollocation.recoverSineCoeff b M V) := rfl

@[simp, grind =]
theorem tibaReconstructDeriv2_apply (b : ℝ) (M : ℕ) (V : Fin (M + 1) → ℝ) (x : ℝ) :
    tibaReconstructDeriv2 b M V x =
      SineCollocation.trigAntiderivDeriv2 b M (SineCollocation.recoverSineCoeff b M V) x := rfl

/-- `tibaReconstruct b M V` is `C^n` on `ℝ` for every `n : WithTop ℕ∞`. -/
theorem contDiff_tibaReconstruct {n : WithTop ℕ∞} (b : ℝ) (M : ℕ) (V : Fin (M + 1) → ℝ) :
    ContDiff ℝ n (tibaReconstruct b M V) :=
  SineCollocation.contDiff_trigAntiderivVal b M _ _ _

/-- When `b ≠ 0`, `deriv (tibaReconstruct b M V) = tibaReconstructDeriv b M V`. -/
theorem deriv_tibaReconstruct {b : ℝ} (hb : b ≠ 0) (M : ℕ) (V : Fin (M + 1) → ℝ) :
    deriv (tibaReconstruct b M V) = tibaReconstructDeriv b M V :=
  funext fun x ↦ (SineCollocation.hasDerivAt_trigAntiderivVal hb M _ _ _ x).deriv

/-- When `b ≠ 0`, `deriv (tibaReconstructDeriv b M V) = tibaReconstructDeriv2 b M V`. -/
theorem deriv_tibaReconstructDeriv {b : ℝ} (hb : b ≠ 0) (M : ℕ) (V : Fin (M + 1) → ℝ) :
    deriv (tibaReconstructDeriv b M V) = tibaReconstructDeriv2 b M V :=
  funext fun x ↦ (SineCollocation.hasDerivAt_trigAntiderivDeriv hb M _ _ x).deriv

/-- `tibaReconstruct b M V` reproduces `V` at every half-period grid node `halfGridNode b M k.1`
when `b ≠ 0` and `1 ≤ M`. -/
theorem tibaReconstruct_halfGridNode {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (V : Fin (M + 1) → ℝ) (k : Fin (M + 1)) :
    tibaReconstruct b M V (SineCollocation.halfGridNode b M k.1) = V k :=
  SineCollocation.trigAntiderivVal_recover_eq hb hM V k

/-- At every half-period grid node, `tibaReconstructDeriv b M V` equals `(A_{b, M} *ᵥ V) k`
(`U = A V`, Eq. `\label{eq:UAV}`). -/
theorem tibaReconstructDeriv_halfGridNode {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (V : Fin (M + 1) → ℝ) (k : Fin (M + 1)) :
    tibaReconstructDeriv b M V (SineCollocation.halfGridNode b M k.1) =
      (SineCollocation.spectralFirstDerivMatrix b M *ᵥ V) k := by
  have hU := SineCollocation.trigAntiderivDeriv_halfGridNode_eq_mulVec hb hM
    (SineCollocation.recoverSlope b M V) (V 0) (SineCollocation.recoverSineCoeff b M V)
  have hV : (fun j : Fin (M + 1) ↦
      SineCollocation.trigAntiderivVal b M (SineCollocation.recoverSlope b M V) (V 0)
        (SineCollocation.recoverSineCoeff b M V) (SineCollocation.halfGridNode b M j.1)) = V :=
    funext (SineCollocation.trigAntiderivVal_recover_eq hb hM V)
  rw [hV] at hU
  exact congr_fun hU k

/-- Interior second-derivative collocation relation for `tibaReconstructDeriv2 b M V`. -/
theorem sineInvLaplacianMatrix_mulVec_tibaReconstructDeriv2 {b : ℝ} (hb : b ≠ 0) {M : ℕ}
    (hM : 1 ≤ M) (V : Fin (M + 1) → ℝ) (i : Fin (M - 1)) :
    (SineCollocation.sineInvLaplacianMatrix (M - 1) *ᵥ
      fun r : Fin (M - 1) ↦
        tibaReconstructDeriv2 b M V (SineCollocation.halfGridNode b M (r.1 + 1))) i =
    (V 0 * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) * ((M : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) +
      (V (Fin.last M) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) * ((i.1 + 1 : ℕ) : ℝ) -
      (Real.pi ^ 2 / b ^ 2) * V ⟨i.1 + 1, by omega⟩ := by
  have h := SineCollocation.sineInvLaplacianMatrix_mulVec_trigAntiderivDeriv2 hb hM
    (SineCollocation.recoverSlope b M V) (V 0) (SineCollocation.recoverSineCoeff b M V) i
  have h0 : SineCollocation.trigAntiderivVal b M (SineCollocation.recoverSlope b M V) (V 0)
      (SineCollocation.recoverSineCoeff b M V) (SineCollocation.halfGridNode b M 0) = V 0 :=
    SineCollocation.trigAntiderivVal_recover_eq hb hM V 0
  have hM' : SineCollocation.trigAntiderivVal b M (SineCollocation.recoverSlope b M V) (V 0)
      (SineCollocation.recoverSineCoeff b M V) (SineCollocation.halfGridNode b M M) =
      V (Fin.last M) :=
    SineCollocation.trigAntiderivVal_recover_eq hb hM V (Fin.last M)
  have hi : SineCollocation.trigAntiderivVal b M (SineCollocation.recoverSlope b M V) (V 0)
      (SineCollocation.recoverSineCoeff b M V) (SineCollocation.halfGridNode b M (i.1 + 1)) =
      V ⟨i.1 + 1, by omega⟩ :=
    SineCollocation.trigAntiderivVal_recover_eq hb hM V ⟨i.1 + 1, by omega⟩
  rw [h0, hM', hi] at h
  exact h

/-- `tibaReconstruct b M` recovers any `trigAntiderivVal b M a₀ a₁ B` identically from its
grid values whenever `b ≠ 0` and `1 ≤ M`. -/
theorem tibaReconstruct_eq_of_trigAntiderivVal {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 1 ≤ M)
    (a₀ a₁ : ℝ) (B : Fin (M - 1) → ℝ) :
    tibaReconstruct b M
      (fun k : Fin (M + 1) ↦
        SineCollocation.trigAntiderivVal b M a₀ a₁ B (SineCollocation.halfGridNode b M k.1)) =
      SineCollocation.trigAntiderivVal b M a₀ a₁ B := by
  let V : Fin (M + 1) → ℝ := fun k ↦
    SineCollocation.trigAntiderivVal b M a₀ a₁ B (SineCollocation.halfGridNode b M k.1)
  obtain ⟨_, _, hp_uniq⟩ := SineCollocation.existsUnique_trigAntiderivVal_halfGridNode hb hM V
  have hrec := hp_uniq
    ⟨SineCollocation.recoverSlope b M V, V 0, SineCollocation.recoverSineCoeff b M V⟩
    (SineCollocation.trigAntiderivVal_recover_eq hb hM V)
  have horig := hp_uniq ⟨a₀, a₁, B⟩ fun _ ↦ rfl
  have heq := hrec.trans horig.symm
  have ha₀ : SineCollocation.recoverSlope b M V = a₀ := congrArg Prod.fst heq
  have ha₁ : V 0 = a₁ := congrArg (fun q ↦ q.2.1) heq
  have hB : SineCollocation.recoverSineCoeff b M V = B := congrArg (fun q ↦ q.2.2) heq
  rw [tibaReconstruct_def]
  change SineCollocation.trigAntiderivVal b M (SineCollocation.recoverSlope b M V) (V 0)
    (SineCollocation.recoverSineCoeff b M V) = _
  rw [ha₀, ha₁, hB]

end Reconstruction

/-! ### 2. Nonlinear TIBA Collocation Residual and Algorithm 3.1 Equivalence -/

section NonlinearSystem

/-- `(M + 1)`-dimensional nonlinear TIBA residual `H(V) = (h_0(V), ..., h_M(V))` defined by
Equations,, and of
`arXiv:2505.07183v1`, with `s = x_m` and `e = x_{m + n}`. -/
noncomputable def nonlinearTIBAResidual (b : ℝ) (M m n : ℕ) (hm : m ≤ M) (hmn : m + n ≤ M)
    (h : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ)
    (V : Fin (M + 1) → ℝ) (k : Fin (M + 1)) : ℝ :=
  let A := SineCollocation.spectralFirstDerivMatrix b M
  let U := A *ᵥ V
  let idx_s : Fin (M + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  let idx_e : Fin (M + 1) := ⟨m + n, Nat.lt_succ_of_le hmn⟩
  if hk0 : k.1 = 0 then
    D 0 0 * V idx_s + D 0 2 * V idx_e +
      ∑ j : Fin (M + 1), (D 0 1 * A idx_s j + D 0 3 * A idx_e j) * V j - α
  else if hk : k.1 < M then
    let F_int : Fin (M - 1) → ℝ := fun r ↦
      cutoffRHS h f (SineCollocation.halfGridNode b M (r.1 + 1))
        (V (Fin.succ (Fin.castLE (Nat.sub_le M 1) r)))
        (U (Fin.succ (Fin.castLE (Nat.sub_le M 1) r)))
    (V 0 * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) * ((M : ℝ) - (k.1 : ℝ)) +
      (V (Fin.last M) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) * (k.1 : ℝ) -
      (Real.pi ^ 2 / b ^ 2) * V k -
      (SineCollocation.sineInvLaplacianMatrix (M - 1) *ᵥ F_int)
        ⟨k.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hk0) hk⟩
  else
    D 1 0 * V idx_s + D 1 2 * V idx_e +
      ∑ j : Fin (M + 1), (D 1 1 * A idx_s j + D 1 3 * A idx_e j) * V j - β

theorem nonlinearTIBAResidual_def (b : ℝ) (M m n : ℕ) (hm : m ≤ M) (hmn : m + n ≤ M)
    (h : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ)
    (V : Fin (M + 1) → ℝ) (k : Fin (M + 1)) :
    nonlinearTIBAResidual b M m n hm hmn h f D α β V k =
      let A := SineCollocation.spectralFirstDerivMatrix b M
      let U := A *ᵥ V
      let idx_s : Fin (M + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
      let idx_e : Fin (M + 1) := ⟨m + n, Nat.lt_succ_of_le hmn⟩
      if hk0 : k.1 = 0 then
        D 0 0 * V idx_s + D 0 2 * V idx_e +
          ∑ j : Fin (M + 1), (D 0 1 * A idx_s j + D 0 3 * A idx_e j) * V j - α
      else if hk : k.1 < M then
        let F_int : Fin (M - 1) → ℝ := fun r ↦
          cutoffRHS h f (SineCollocation.halfGridNode b M (r.1 + 1))
            (V (Fin.succ (Fin.castLE (Nat.sub_le M 1) r)))
            (U (Fin.succ (Fin.castLE (Nat.sub_le M 1) r)))
        (V 0 * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) * ((M : ℝ) - (k.1 : ℝ)) +
          (V (Fin.last M) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) * (k.1 : ℝ) -
          (Real.pi ^ 2 / b ^ 2) * V k -
          (SineCollocation.sineInvLaplacianMatrix (M - 1) *ᵥ F_int)
            ⟨k.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hk0) hk⟩
      else
        D 1 0 * V idx_s + D 1 2 * V idx_e +
          ∑ j : Fin (M + 1), (D 1 1 * A idx_s j + D 1 3 * A idx_e j) * V j - β := rfl

/-- Boundary row `k = 0` (`h_0(V)`) of `nonlinearTIBAResidual`. -/
@[simp]
theorem nonlinearTIBAResidual_zero (b : ℝ) (M m n : ℕ) (hm : m ≤ M) (hmn : m + n ≤ M)
    (h : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ)
    (V : Fin (M + 1) → ℝ) :
    nonlinearTIBAResidual b M m n hm hmn h f D α β V 0 =
      D 0 0 * V ⟨m, Nat.lt_succ_of_le hm⟩ + D 0 2 * V ⟨m + n, Nat.lt_succ_of_le hmn⟩ +
        ∑ j : Fin (M + 1),
          (D 0 1 * SineCollocation.spectralFirstDerivMatrix b M ⟨m, Nat.lt_succ_of_le hm⟩ j +
            D 0 3 * SineCollocation.spectralFirstDerivMatrix b M
              ⟨m + n, Nat.lt_succ_of_le hmn⟩ j) * V j - α := by
  rw [nonlinearTIBAResidual_def]
  simp only [Fin.val_zero, ↓reduceDIte]

/-- Interior row `k = ⟨i.1 + 1, _⟩` (`h_{i+1}(V)`) of `nonlinearTIBAResidual`. -/
@[simp]
theorem nonlinearTIBAResidual_interior (b : ℝ) {M : ℕ} (hM : 1 ≤ M) (m n : ℕ) (hm : m ≤ M)
    (hmn : m + n ≤ M) (h : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ)
    (V : Fin (M + 1) → ℝ) (i : Fin (M - 1)) :
    nonlinearTIBAResidual b M m n hm hmn h f D α β V ⟨i.1 + 1, by omega⟩ =
      (V 0 * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) * ((M : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) +
        (V (Fin.last M) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) * ((i.1 + 1 : ℕ) : ℝ) -
        (Real.pi ^ 2 / b ^ 2) * V ⟨i.1 + 1, by omega⟩ -
        (SineCollocation.sineInvLaplacianMatrix (M - 1) *ᵥ
          fun r : Fin (M - 1) ↦
            cutoffRHS h f (SineCollocation.halfGridNode b M (r.1 + 1))
              (V ⟨r.1 + 1, by omega⟩)
              ((SineCollocation.spectralFirstDerivMatrix b M *ᵥ V) ⟨r.1 + 1, by omega⟩)) i := by
  have hi_ne : i.1 + 1 ≠ 0 := by omega
  have hi_lt : i.1 + 1 < M := by omega
  rw [nonlinearTIBAResidual_def]
  simp only [hi_ne, ↓reduceDIte, hi_lt]
  have hidx_i : (⟨i.1 + 1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hi_ne) hi_lt⟩ :
      Fin (M - 1)) = i := Fin.ext (by simp)
  rw [hidx_i]
  congr 2

/-- Terminal boundary row `k = Fin.last M` (`h_M(V)`) of `nonlinearTIBAResidual` when `1 ≤ M`. -/
@[simp]
theorem nonlinearTIBAResidual_last (b : ℝ) {M : ℕ} (hM : 1 ≤ M) (m n : ℕ) (hm : m ≤ M)
    (hmn : m + n ≤ M) (h : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ)
    (V : Fin (M + 1) → ℝ) :
    nonlinearTIBAResidual b M m n hm hmn h f D α β V (Fin.last M) =
      D 1 0 * V ⟨m, Nat.lt_succ_of_le hm⟩ + D 1 2 * V ⟨m + n, Nat.lt_succ_of_le hmn⟩ +
        ∑ j : Fin (M + 1),
          (D 1 1 * SineCollocation.spectralFirstDerivMatrix b M ⟨m, Nat.lt_succ_of_le hm⟩ j +
            D 1 3 * SineCollocation.spectralFirstDerivMatrix b M
              ⟨m + n, Nat.lt_succ_of_le hmn⟩ j) * V j - β := by
  have hM0 : M ≠ 0 := by omega
  have hMlt : ¬ M < M := Nat.lt_irrefl M
  rw [nonlinearTIBAResidual_def]
  simp only [Fin.val_last, hM0, ↓reduceDIte, hMlt]

/-- Boundary trace vector of `tibaReconstruct b M V` at `s = halfGridNode b M m` and
`e = halfGridNode b M (m + n)` expressed directly in terms of `V` and `A_{b, M} *ᵥ V`. -/
theorem boundaryTraceVec_tibaReconstruct {b : ℝ} (hb : 0 < b) {M m n : ℕ} (hM : 1 ≤ M)
    (hm : m ≤ M) (hmn : m + n ≤ M) (hn : 0 < n) (V : Fin (M + 1) → ℝ) :
    boundaryTraceVec (SineCollocation.halfGridNode b M m)
        (SineCollocation.halfGridNode b M (m + n)) (tibaReconstruct b M V) =
      ![V ⟨m, Nat.lt_succ_of_le hm⟩,
        (SineCollocation.spectralFirstDerivMatrix b M *ᵥ V) ⟨m, Nat.lt_succ_of_le hm⟩,
        V ⟨m + n, Nat.lt_succ_of_le hmn⟩,
        (SineCollocation.spectralFirstDerivMatrix b M *ᵥ V) ⟨m + n, Nat.lt_succ_of_le hmn⟩] := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hM
  have hse : SineCollocation.halfGridNode b M m < SineCollocation.halfGridNode b M (m + n) := by
    simp only [SineCollocation.halfGridNode_apply, Nat.cast_add]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hstep : 0 < b / (M : ℝ) := div_pos hb hM0
    nlinarith
  rw [boundaryTraceVec_of_contDiff hse (contDiff_tibaReconstruct b M V),
    deriv_tibaReconstruct hb.ne']
  ext i; fin_cases i
  · exact tibaReconstruct_halfGridNode hb.ne' hM V ⟨m, Nat.lt_succ_of_le hm⟩
  · exact tibaReconstructDeriv_halfGridNode hb.ne' hM V ⟨m, Nat.lt_succ_of_le hm⟩
  · exact tibaReconstruct_halfGridNode hb.ne' hM V ⟨m + n, Nat.lt_succ_of_le hmn⟩
  · exact tibaReconstructDeriv_halfGridNode hb.ne' hM V ⟨m + n, Nat.lt_succ_of_le hmn⟩

/-- **Exact boundary condition equivalence**: the two boundary equations `h_0(V) = 0` and
`h_M(V) = 0` hold if and only if `tibaReconstruct b M V` satisfies the exact two-point linear
boundary conditions at `s = halfGridNode b M m` and `e = halfGridNode b M (m + n)`. -/
theorem nonlinearTIBAResidual_boundary_eq_zero_iff {b : ℝ} (hb : 0 < b) {M m n : ℕ} (hM : 1 ≤ M)
    (hm : m ≤ M) (hmn : m + n ≤ M) (hn : 0 < n) (h : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ) (V : Fin (M + 1) → ℝ) :
    (nonlinearTIBAResidual b M m n hm hmn h f D α β V 0 = 0 ∧
      nonlinearTIBAResidual b M m n hm hmn h f D α β V (Fin.last M) = 0) ↔
    D *ᵥ boundaryTraceVec (SineCollocation.halfGridNode b M m)
      (SineCollocation.halfGridNode b M (m + n)) (tibaReconstruct b M V) = ![α, β] := by
  rw [boundaryTraceVec_tibaReconstruct hb hM hm hmn hn V, nonlinearTIBAResidual_zero,
    nonlinearTIBAResidual_last b hM, sub_eq_zero, sub_eq_zero]
  have hrow : ∀ r : Fin 2,
      (D *ᵥ ![V ⟨m, Nat.lt_succ_of_le hm⟩,
        (SineCollocation.spectralFirstDerivMatrix b M *ᵥ V) ⟨m, Nat.lt_succ_of_le hm⟩,
        V ⟨m + n, Nat.lt_succ_of_le hmn⟩,
        (SineCollocation.spectralFirstDerivMatrix b M *ᵥ V) ⟨m + n, Nat.lt_succ_of_le hmn⟩]) r =
      D r 0 * V ⟨m, Nat.lt_succ_of_le hm⟩ + D r 2 * V ⟨m + n, Nat.lt_succ_of_le hmn⟩ +
        ∑ j : Fin (M + 1),
          (D r 1 * SineCollocation.spectralFirstDerivMatrix b M ⟨m, Nat.lt_succ_of_le hm⟩ j +
            D r 3 * SineCollocation.spectralFirstDerivMatrix b M
              ⟨m + n, Nat.lt_succ_of_le hmn⟩ j) * V j := fun r ↦ by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Finset.mul_sum, add_assoc, add_left_comm, ← Finset.sum_add_distrib]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun hvec ↦ ?_⟩
  · ext r; fin_cases r
    · simpa [hrow 0] using h0
    · simpa [hrow 1] using h1
  · exact ⟨by simpa [hrow 0] using congr_fun hvec 0,
      by simpa [hrow 1] using congr_fun hvec 1⟩

/-- **Exact interior ODE collocation equivalence**: `h_i(V) = 0` for all `0 < i < M` if and only
if `ṽ_M = tibaReconstruct b M V` satisfies `ṽ_M''(x_i) = f_h(x_i, ṽ_M(x_i), ṽ_M'(x_i))` at every
interior grid node `x_i = halfGridNode b M (i + 1)`. -/
theorem nonlinearTIBAResidual_interior_eq_zero_iff {b : ℝ} (hb : b ≠ 0) {M m n : ℕ} (hM : 1 ≤ M)
    (hm : m ≤ M) (hmn : m + n ≤ M) (h : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ) (V : Fin (M + 1) → ℝ) :
    (∀ i : Fin (M - 1),
      nonlinearTIBAResidual b M m n hm hmn h f D α β V ⟨i.1 + 1, by omega⟩ = 0) ↔
    ∀ i : Fin (M - 1),
      deriv (deriv (tibaReconstruct b M V)) (SineCollocation.halfGridNode b M (i.1 + 1)) =
        cutoffRHS h f (SineCollocation.halfGridNode b M (i.1 + 1))
          (tibaReconstruct b M V (SineCollocation.halfGridNode b M (i.1 + 1)))
          (deriv (tibaReconstruct b M V) (SineCollocation.halfGridNode b M (i.1 + 1))) := by
  let Z_vec : Fin (M - 1) → ℝ := fun r ↦
    tibaReconstructDeriv2 b M V (SineCollocation.halfGridNode b M (r.1 + 1))
  let F_vec : Fin (M - 1) → ℝ := fun r ↦
    cutoffRHS h f (SineCollocation.halfGridNode b M (r.1 + 1))
      (V ⟨r.1 + 1, by omega⟩)
      ((SineCollocation.spectralFirstDerivMatrix b M *ᵥ V) ⟨r.1 + 1, by omega⟩)
  have hleft : ∀ i : Fin (M - 1),
      nonlinearTIBAResidual b M m n hm hmn h f D α β V ⟨i.1 + 1, by omega⟩ =
        (SineCollocation.sineInvLaplacianMatrix (M - 1) *ᵥ (Z_vec - F_vec)) i := fun i ↦ by
    rw [nonlinearTIBAResidual_interior b hM,
      ← sineInvLaplacianMatrix_mulVec_tibaReconstructDeriv2 hb hM V i, Matrix.mulVec_sub]
    rfl
  have hright : ∀ i : Fin (M - 1),
      (deriv (deriv (tibaReconstruct b M V)) (SineCollocation.halfGridNode b M (i.1 + 1)) =
        cutoffRHS h f (SineCollocation.halfGridNode b M (i.1 + 1))
          (tibaReconstruct b M V (SineCollocation.halfGridNode b M (i.1 + 1)))
          (deriv (tibaReconstruct b M V) (SineCollocation.halfGridNode b M (i.1 + 1)))) ↔
      Z_vec i = F_vec i := fun i ↦ by
    rw [deriv_tibaReconstruct hb, deriv_tibaReconstructDeriv hb,
      tibaReconstruct_halfGridNode hb hM V ⟨i.1 + 1, by omega⟩,
      tibaReconstructDeriv_halfGridNode hb hM V ⟨i.1 + 1, by omega⟩]
  simp_rw [hleft, hright]
  refine ⟨fun h0 i ↦ ?_, fun hZF i ↦ by
    have hsub : Z_vec - F_vec = 0 := funext fun r ↦ sub_eq_zero.mpr (hZF r)
    rw [hsub, Matrix.mulVec_zero, Pi.zero_apply]⟩
  have hvec : SineCollocation.sineInvLaplacianMatrix (M - 1) *ᵥ (Z_vec - F_vec) = 0 := funext h0
  have hinv := congrArg (SineCollocation.sineLaplacianMatrix (M - 1)).mulVec hvec
  rw [Matrix.mulVec_mulVec, SineCollocation.sineLaplacianMatrix_mul_sineInvLaplacianMatrix,
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact sub_eq_zero.mp (congr_fun hinv i)

/-- **Algorithm 3.1 Complete Equivalence Theorem**:
for `0 < b`, `1 ≤ M`, `m + n ≤ M`, and `0 < n`, `V : Fin (M + 1) → ℝ` solves the nonlinear TIBA
system `nonlinearTIBAResidual ... V = 0` if and only if `ṽ_M = tibaReconstruct b M V` satisfies
both the exact two-point linear boundary conditions at `s = x_m, e = x_{m + n}` and the
interior second-order ODE collocation equations `ṽ_M''(x_i) = f_h(x_i, ṽ_M(x_i), ṽ_M'(x_i))`
at all interior grid points `0 < i < M`. -/
theorem nonlinearTIBAResidual_eq_zero_iff {b : ℝ} (hb : 0 < b) {M m n : ℕ} (hM : 1 ≤ M)
    (hm : m ≤ M) (hmn : m + n ≤ M) (hn : 0 < n) (h : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (D : Matrix (Fin 2) (Fin 4) ℝ) (α β : ℝ) (V : Fin (M + 1) → ℝ) :
    nonlinearTIBAResidual b M m n hm hmn h f D α β V = 0 ↔
      D *ᵥ boundaryTraceVec (SineCollocation.halfGridNode b M m)
        (SineCollocation.halfGridNode b M (m + n)) (tibaReconstruct b M V) = ![α, β] ∧
      ∀ i : Fin (M - 1),
        deriv (deriv (tibaReconstruct b M V)) (SineCollocation.halfGridNode b M (i.1 + 1)) =
          cutoffRHS h f (SineCollocation.halfGridNode b M (i.1 + 1))
            (tibaReconstruct b M V (SineCollocation.halfGridNode b M (i.1 + 1)))
            (deriv (tibaReconstruct b M V) (SineCollocation.halfGridNode b M (i.1 + 1))) := by
  rw [← nonlinearTIBAResidual_boundary_eq_zero_iff hb hM hm hmn hn,
    ← nonlinearTIBAResidual_interior_eq_zero_iff hb.ne' hM hm hmn]
  refine ⟨fun h0 ↦ ⟨⟨congr_fun h0 0, congr_fun h0 (Fin.last M)⟩,
    fun i ↦ congr_fun h0 ⟨i.1 + 1, by omega⟩⟩, ?_⟩
  rintro ⟨⟨h0, hlast⟩, hint⟩
  ext k
  rcases eq_or_ne k.1 0 with hk0 | hk0
  · exact (Fin.ext hk0 : k = 0) ▸ h0
  · rcases eq_or_lt_of_le (Nat.le_of_lt_succ k.isLt) with hkM | hklt
    · exact (Fin.ext hkM : k = Fin.last M) ▸ hlast
    · have hk_eq : k = ⟨(k.1 - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hk_eq]
      exact hint ⟨k.1 - 1, by omega⟩

/-- **Exactness on trigonometric antiderivative BVP solutions**: if
`v = SineCollocation.trigAntiderivVal b M a₀ a₁ B` satisfies the cut-off ODE
`v''(x_i) = f_h(x_i, v(x_i), v'(x_i))` at all interior nodes `0 < i < M` and the boundary
conditions at `s = halfGridNode b M m`, `e = halfGridNode b M (m + n)`, then its nodal sample
vector `V k = v (halfGridNode b M k.1)` solves `nonlinearTIBAResidual ... V = 0` and
`tibaReconstruct b M V = v`. -/
theorem nonlinearTIBAResidual_eq_zero_of_trigAntideriv_sol {b : ℝ} (hb : 0 < b) {M m n : ℕ}
    (hM : 1 ≤ M) (hm : m ≤ M) (hmn : m + n ≤ M) (hn : 0 < n) (h : ℝ → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ) (α β a₀ a₁ : ℝ)
    (B : Fin (M - 1) → ℝ)
    (hbc : D *ᵥ boundaryTraceVec (SineCollocation.halfGridNode b M m)
      (SineCollocation.halfGridNode b M (m + n))
      (SineCollocation.trigAntiderivVal b M a₀ a₁ B) = ![α, β])
    (hode : ∀ i : Fin (M - 1),
      deriv (deriv (SineCollocation.trigAntiderivVal b M a₀ a₁ B))
        (SineCollocation.halfGridNode b M (i.1 + 1)) =
      cutoffRHS h f (SineCollocation.halfGridNode b M (i.1 + 1))
        (SineCollocation.trigAntiderivVal b M a₀ a₁ B
          (SineCollocation.halfGridNode b M (i.1 + 1)))
        (deriv (SineCollocation.trigAntiderivVal b M a₀ a₁ B)
          (SineCollocation.halfGridNode b M (i.1 + 1)))) :
    let V : Fin (M + 1) → ℝ := fun k ↦
      SineCollocation.trigAntiderivVal b M a₀ a₁ B (SineCollocation.halfGridNode b M k.1)
    nonlinearTIBAResidual b M m n hm hmn h f D α β V = 0 ∧
      tibaReconstruct b M V = SineCollocation.trigAntiderivVal b M a₀ a₁ B := by
  intro V
  have hrec : tibaReconstruct b M V = SineCollocation.trigAntiderivVal b M a₀ a₁ B :=
    tibaReconstruct_eq_of_trigAntiderivVal hb.ne' hM a₀ a₁ B
  refine ⟨(nonlinearTIBAResidual_eq_zero_iff hb hM hm hmn hn h f D α β V).mpr ?_, hrec⟩
  rw [hrec]
  exact ⟨hbc, hode⟩

end NonlinearSystem

/-! ### 3. Closed-Form Jacobian Matrix and Fréchet Differentiability -/

section Jacobian

/-- Closed-form `(M + 1) × (M + 1)` Jacobian matrix `∂h_i / ∂v_k` of `nonlinearTIBAResidual`
at `V` (Section 3, line 249 of `arXiv:2505.07183v1`), given partial derivatives `df_v` and `df_u`
of `f(x, v, u)` with respect to `v` and `u`. -/
noncomputable def nonlinearTIBAJacobian (b : ℝ) (M m n : ℕ) (hm : m ≤ M) (hmn : m + n ≤ M)
    (h : ℝ → ℝ) (df_v df_u : ℝ → ℝ → ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ)
    (V : Fin (M + 1) → ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  let A := SineCollocation.spectralFirstDerivMatrix b M
  let U := A *ᵥ V
  let Θ := SineCollocation.sineInvLaplacianMatrix (M - 1)
  let idx_s : Fin (M + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  let idx_e : Fin (M + 1) := ⟨m + n, Nat.lt_succ_of_le hmn⟩
  Matrix.of fun i k ↦
    if hi0 : i.1 = 0 then
      (if k = idx_s then D 0 0 else 0) + (if k = idx_e then D 0 2 else 0) +
        D 0 1 * A idx_s k + D 0 3 * A idx_e k
    else if hi : i.1 < M then
      let i' : Fin (M - 1) := ⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hi0) hi⟩
      (if k.1 = 0 then ((M : ℝ) - (i.1 : ℝ)) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2) else 0) +
        (if k.1 = M then (i.1 : ℝ) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2) else 0) -
        (if i = k then Real.pi ^ 2 / b ^ 2 else 0) -
        ∑ r : Fin (M - 1),
          let r_idx : Fin (M + 1) := Fin.succ (Fin.castLE (Nat.sub_le M 1) r)
          let x_r := SineCollocation.halfGridNode b M (r.1 + 1)
          Θ i' r * h x_r *
            ((if r_idx = k then df_v x_r (V r_idx) (U r_idx) else 0) +
              df_u x_r (V r_idx) (U r_idx) * A r_idx k)
    else
      (if k = idx_s then D 1 0 else 0) + (if k = idx_e then D 1 2 else 0) +
        D 1 1 * A idx_s k + D 1 3 * A idx_e k

theorem nonlinearTIBAJacobian_def (b : ℝ) (M m n : ℕ) (hm : m ≤ M) (hmn : m + n ≤ M)
    (h : ℝ → ℝ) (df_v df_u : ℝ → ℝ → ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ)
    (V : Fin (M + 1) → ℝ) :
    nonlinearTIBAJacobian b M m n hm hmn h df_v df_u D V =
      let A := SineCollocation.spectralFirstDerivMatrix b M
      let U := A *ᵥ V
      let Θ := SineCollocation.sineInvLaplacianMatrix (M - 1)
      let idx_s : Fin (M + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
      let idx_e : Fin (M + 1) := ⟨m + n, Nat.lt_succ_of_le hmn⟩
      Matrix.of fun i k ↦
        if hi0 : i.1 = 0 then
          (if k = idx_s then D 0 0 else 0) + (if k = idx_e then D 0 2 else 0) +
            D 0 1 * A idx_s k + D 0 3 * A idx_e k
        else if hi : i.1 < M then
          let i' : Fin (M - 1) := ⟨i.1 - 1, Nat.sub_lt_sub_right (Nat.pos_of_ne_zero hi0) hi⟩
          (if k.1 = 0 then ((M : ℝ) - (i.1 : ℝ)) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2) else 0) +
            (if k.1 = M then (i.1 : ℝ) * Real.pi ^ 2 / ((M : ℝ) * b ^ 2) else 0) -
            (if i = k then Real.pi ^ 2 / b ^ 2 else 0) -
            ∑ r : Fin (M - 1),
              let r_idx : Fin (M + 1) := Fin.succ (Fin.castLE (Nat.sub_le M 1) r)
              let x_r := SineCollocation.halfGridNode b M (r.1 + 1)
              Θ i' r * h x_r *
                ((if r_idx = k then df_v x_r (V r_idx) (U r_idx) else 0) +
                  df_u x_r (V r_idx) (U r_idx) * A r_idx k)
        else
          (if k = idx_s then D 1 0 else 0) + (if k = idx_e then D 1 2 else 0) +
            D 1 1 * A idx_s k + D 1 3 * A idx_e k := rfl

private lemma hasFDerivAt_proj_apply {n : ℕ} (k : Fin n) (V : Fin n → ℝ) :
    HasFDerivAt (fun W : Fin n → ℝ ↦ W k)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ : Fin n ↦ ℝ) k) V :=
  (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt

private lemma hasFDerivAt_mulVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (V : Fin n → ℝ) :
    HasFDerivAt (fun W : Fin n → ℝ ↦ (A *ᵥ W) i)
      (∑ k : Fin n,
        A i k • ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ : Fin n ↦ ℝ) k) V := by
  have hsum : (fun W : Fin n → ℝ ↦ (A *ᵥ W) i) =
      fun W ↦ ∑ k : Fin n, A i k * W k := by
    ext W; simp [Matrix.mulVec, dotProduct]
  rw [hsum]
  exact HasFDerivAt.fun_sum fun k _ ↦ (hasFDerivAt_proj_apply k V).const_mul (A i k)

/-- **Exact Fréchet derivative of `nonlinearTIBAResidual` via `nonlinearTIBAJacobian`**:
whenever `f(x_r, ·, ·)` is differentiable at `(V_r, U_r)` with partial derivatives `df_v, df_u`,
the Fréchet derivative of `nonlinearTIBAResidual ...` at `V` is the linear map represented by
`nonlinearTIBAJacobian ... V`. -/
theorem hasFDerivAt_nonlinearTIBAResidual (b : ℝ) (M m n : ℕ) (hm : m ≤ M) (hmn : m + n ≤ M)
    (h : ℝ → ℝ) (f df_v df_u : ℝ → ℝ → ℝ → ℝ) (D : Matrix (Fin 2) (Fin 4) ℝ)
    (α β : ℝ) (V : Fin (M + 1) → ℝ)
    (hf : ∀ r : Fin (M - 1),
      let x_r := SineCollocation.halfGridNode b M (r.1 + 1)
      let r_idx : Fin (M + 1) := ⟨r.1 + 1, by omega⟩
      let u_r := (SineCollocation.spectralFirstDerivMatrix b M *ᵥ V) r_idx
      HasFDerivAt (fun p : ℝ × ℝ ↦ f x_r p.1 p.2)
        (df_v x_r (V r_idx) u_r • ContinuousLinearMap.fst ℝ ℝ ℝ +
          df_u x_r (V r_idx) u_r • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (V r_idx, u_r)) :
    HasFDerivAt (nonlinearTIBAResidual b M m n hm hmn h f D α β)
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (nonlinearTIBAJacobian b M m n hm hmn h df_v df_u D V)))
      V := by
  let A := SineCollocation.spectralFirstDerivMatrix b M
  let Θ := SineCollocation.sineInvLaplacianMatrix (M - 1)
  let idx_s : Fin (M + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  let idx_e : Fin (M + 1) := ⟨m + n, Nat.lt_succ_of_le hmn⟩
  have hpi_eq :
      LinearMap.toContinuousLinearMap
          (Matrix.toLin' (nonlinearTIBAJacobian b M m n hm hmn h df_v df_u D V)) =
        ContinuousLinearMap.pi fun i : Fin (M + 1) ↦
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (M + 1))
            (φ := fun _ : Fin (M + 1) ↦ ℝ) i).comp
            (LinearMap.toContinuousLinearMap
              (Matrix.toLin' (nonlinearTIBAJacobian b M m n hm hmn h df_v df_u D V))) := by
    ext W i; simp
  rw [hpi_eq, hasFDerivAt_pi]
  intro i
  have hcomp : ∀ (g : (Fin (M + 1) → ℝ) → ℝ) (L : (Fin (M + 1) → ℝ) →L[ℝ] ℝ),
      (∀ k : Fin (M + 1), L (Pi.single k 1) =
        nonlinearTIBAJacobian b M m n hm hmn h df_v df_u D V i k) →
      HasFDerivAt g L V →
      HasFDerivAt g
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin (M + 1))
          (φ := fun _ : Fin (M + 1) ↦ ℝ) i).comp
          (LinearMap.toContinuousLinearMap
            (Matrix.toLin' (nonlinearTIBAJacobian b M m n hm hmn h df_v df_u D V)))) V :=
    fun g L hL hg ↦ by
      suffices hLeq : L =
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (M + 1))
            (φ := fun _ : Fin (M + 1) ↦ ℝ) i).comp
            (LinearMap.toContinuousLinearMap
              (Matrix.toLin' (nonlinearTIBAJacobian b M m n hm hmn h df_v df_u D V))) by
        rwa [← hLeq]
      ext W
      rw [← Finset.univ_sum_single W]
      simp only [map_sum, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.proj_apply,
        Matrix.toLin'_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsingle : (nonlinearTIBAJacobian b M m n hm hmn h df_v df_u D V *ᵥ
          Pi.single k (1 : ℝ)) i =
          nonlinearTIBAJacobian b M m n hm hmn h df_v df_u D V i k := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hW_single : Pi.single k (W k) = W k • Pi.single k (1 : ℝ) := by
        ext j; simp [Pi.single_apply]
      rw [hW_single, map_smul, smul_eq_mul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        hsingle, ← hL k]
  rcases eq_or_ne i.1 0 with hi0 | hi0
  · apply hcomp _ _ (fun k ↦ ?_)
    · have hfn : (fun W : Fin (M + 1) → ℝ ↦
          nonlinearTIBAResidual b M m n hm hmn h f D α β W i) =
          fun W ↦ D 0 0 * W idx_s + D 0 2 * W idx_e +
            ∑ j : Fin (M + 1), (D 0 1 * A idx_s j + D 0 3 * A idx_e j) * W j - α := by
        ext W; simp [nonlinearTIBAResidual_def, hi0, A, idx_s, idx_e]
      rw [hfn]
      exact (((((hasFDerivAt_proj_apply idx_s V).const_mul (D 0 0)).fun_add
        ((hasFDerivAt_proj_apply idx_e V).const_mul (D 0 2))).fun_add
        (HasFDerivAt.fun_sum fun j _ ↦
          (hasFDerivAt_proj_apply j V).const_mul
            (D 0 1 * A idx_s j + D 0 3 * A idx_e j)))).sub_const α
    · simp only [nonlinearTIBAJacobian_def, Matrix.of_apply, hi0, ↓reduceDIte,
        add_apply, smul_apply, ContinuousLinearMap.proj_apply, sum_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, A, idx_s, idx_e]
      simp only [eq_comm]
      ring
  · by_cases hilt : i.1 < M
    · let L_mid : (Fin (M + 1) → ℝ) →L[ℝ] ℝ :=
        ((((M : ℝ) - (i.1 : ℝ)) • (Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) • ContinuousLinearMap.proj 0 +
          (i.1 : ℝ) • (Real.pi ^ 2 / ((M : ℝ) * b ^ 2)) • ContinuousLinearMap.proj (Fin.last M)) -
          (Real.pi ^ 2 / b ^ 2) • ContinuousLinearMap.proj i) -
        ∑ r : Fin (M - 1),
          let x_r := SineCollocation.halfGridNode b M (r.1 + 1)
          let r_idx : Fin (M + 1) := ⟨r.1 + 1, by omega⟩
          let u_r := (A *ᵥ V) r_idx
          Θ ⟨i.1 - 1, by omega⟩ r • h x_r •
            ((df_v x_r (V r_idx) u_r • ContinuousLinearMap.fst ℝ ℝ ℝ +
              df_u x_r (V r_idx) u_r • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              ((ContinuousLinearMap.proj r_idx).prod
                (∑ j : Fin (M + 1), A r_idx j • ContinuousLinearMap.proj j)))
      refine hcomp _ L_mid (fun k ↦ ?_) ?_
      · simp only [L_mid, nonlinearTIBAJacobian_def, Matrix.of_apply, hi0, ↓reduceDIte, hilt,
          sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, sum_apply,
          Pi.single_apply, smul_eq_mul]
        congr 1
        · congr 1
          · congr 1
            · by_cases hk0 : k.1 = 0
              · have hk : 0 = k := Fin.ext hk0.symm
                simp only [hk0, hk, ↓reduceIte, mul_one]
                ring
              · have hk : 0 ≠ k := fun h ↦ hk0 (congrArg Fin.val h).symm
                simp only [hk0, hk, ↓reduceIte, mul_zero]
            · by_cases hkM : k.1 = M
              · have hk : Fin.last M = k := Fin.ext hkM.symm
                simp only [hkM, hk, ↓reduceIte, mul_one]
                ring
              · have hk : Fin.last M ≠ k := fun h ↦ hkM (congrArg Fin.val h).symm
                simp only [hkM, hk, ↓reduceIte, mul_zero]
          · by_cases hik : i = k
            · simp only [hik, ↓reduceIte, mul_one]
            · simp only [hik, ↓reduceIte, mul_zero]
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hidx_r : (Fin.castLE (Nat.sub_le M 1) r).succ =
              (⟨r.1 + 1, by omega⟩ : Fin (M + 1)) := Fin.ext (by simp)
          have hfst : ∀ a b : ℝ, (ContinuousLinearMap.fst ℝ ℝ ℝ) (a, b) = a := fun _ _ ↦ rfl
          have hsnd : ∀ a b : ℝ, (ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) = b := fun _ _ ↦ rfl
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
            Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hidx_r, hfst, hsnd]
          ring
      · have hfn : (fun W : Fin (M + 1) → ℝ ↦
            nonlinearTIBAResidual b M m n hm hmn h f D α β W i) =
            fun W ↦
              (W 0 * (Real.pi ^ 2 / ((M : ℝ) * b ^ 2))) * ((M : ℝ) - (i.1 : ℝ)) +
                (W (Fin.last M) * (Real.pi ^ 2 / ((M : ℝ) * b ^ 2))) * (i.1 : ℝ) -
                (Real.pi ^ 2 / b ^ 2) * W i -
                ∑ r : Fin (M - 1),
                  Θ ⟨i.1 - 1, by omega⟩ r *
                    (h (SineCollocation.halfGridNode b M (r.1 + 1)) *
                      f (SineCollocation.halfGridNode b M (r.1 + 1))
                        (W ⟨r.1 + 1, by omega⟩) ((A *ᵥ W) ⟨r.1 + 1, by omega⟩)) := by
          ext W
          simp only [nonlinearTIBAResidual_def, hi0, ↓reduceDIte, hilt, Matrix.mulVec, dotProduct,
            cutoffRHS_apply, A, Θ]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            congr 1
            rw [mul_comm]; rfl
        rw [hfn]
        have hlin1 :=
          ((hasFDerivAt_proj_apply 0 V).mul_const (Real.pi ^ 2 / ((M : ℝ) * b ^ 2))).mul_const
            ((M : ℝ) - (i.1 : ℝ))
        have hlin2 :=
          ((hasFDerivAt_proj_apply (Fin.last M) V).mul_const
            (Real.pi ^ 2 / ((M : ℝ) * b ^ 2))).mul_const (i.1 : ℝ)
        have hlin3 := (hasFDerivAt_proj_apply i V).const_mul (Real.pi ^ 2 / b ^ 2)
        refine ((hlin1.fun_add hlin2).fun_sub hlin3).fun_sub (HasFDerivAt.fun_sum fun r _ ↦ ?_)
        let x_r := SineCollocation.halfGridNode b M (r.1 + 1)
        let r_idx : Fin (M + 1) := ⟨r.1 + 1, by omega⟩
        have hpair : HasFDerivAt (fun W : Fin (M + 1) → ℝ ↦ (W r_idx, (A *ᵥ W) r_idx))
            ((ContinuousLinearMap.proj r_idx).prod
              (∑ j : Fin (M + 1), A r_idx j • ContinuousLinearMap.proj j)) V :=
          HasFDerivAt.prodMk (hasFDerivAt_proj_apply r_idx V) (hasFDerivAt_mulVec_apply A r_idx V)
        have hcomp_f := (hf r).comp V hpair
        exact (hcomp_f.const_mul (h x_r)).const_mul (Θ ⟨i.1 - 1, by omega⟩ r)
    · apply hcomp _ _ (fun k ↦ ?_)
      · have hfn : (fun W : Fin (M + 1) → ℝ ↦
            nonlinearTIBAResidual b M m n hm hmn h f D α β W i) =
            fun W ↦ D 1 0 * W idx_s + D 1 2 * W idx_e +
              ∑ j : Fin (M + 1), (D 1 1 * A idx_s j + D 1 3 * A idx_e j) * W j - β := by
          ext W; simp [nonlinearTIBAResidual_def, hi0, hilt, A, idx_s, idx_e]
        rw [hfn]
        exact (((((hasFDerivAt_proj_apply idx_s V).const_mul (D 1 0)).fun_add
          ((hasFDerivAt_proj_apply idx_e V).const_mul (D 1 2))).fun_add
          (HasFDerivAt.fun_sum fun j _ ↦
            (hasFDerivAt_proj_apply j V).const_mul
              (D 1 1 * A idx_s j + D 1 3 * A idx_e j)))).sub_const β
      · simp only [nonlinearTIBAJacobian_def, Matrix.of_apply, hi0, ↓reduceDIte, hilt,
          add_apply, smul_apply, ContinuousLinearMap.proj_apply, sum_apply, Pi.single_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, A, idx_s, idx_e]
        simp only [eq_comm]
        ring

end Jacobian

end Papers.arxiv_2505_07183
