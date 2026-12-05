module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Vernekar, "Nonlinear Feedback
   Linearization and LQG/LTR Control: A Comparative Study for a Single-Machine Infinite-Bus
   System", arXiv:2502.10889 (v1), https://arxiv.org/abs/2502.10889v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.FeedbackLinearization.Basic
public import PaperLib.Optimization.FeedbackLinearization.Brunovsky
public import Papers.arxiv_2502_10889.FeedbackLinearizationCoord

import PaperLib.Optimization.FeedbackLinearization.NormalForm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Feedback-Linearized SMIB Dynamics, Tracking Error, and Subsystem Decoupling

Formalization of Steps 2–3 of the Nonlinear Feedback Linearization Control (NFLC/INFLC) design
for the fifth-order Control-Design Model (CDM) of the single-machine infinite-bus (SMIB) system
in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_10889.nflcInput`, `Papers.arxiv_2502_10889.nflcInput_zero`,
  `Papers.arxiv_2502_10889.nflcInput_one`,
  `Papers.arxiv_2502_10889.nflcInput_zero_eq_feedbackLinearizingInput`,
  `Papers.arxiv_2502_10889.nflcInput_one_eq_feedbackLinearizingInput`: feedback-linearizing
  control law $u = \gamma^{-1}(x)(w - \sigma(x))$ and agreement with
  `Dynamics.feedbackLinearizingInput`.
- `Papers.arxiv_2502_10889.nflcLinearA`, `Papers.arxiv_2502_10889.nflcLinearB`,
  `Papers.arxiv_2502_10889.nflcBlockEquiv`, `Papers.arxiv_2502_10889.nflcInputEquiv`,
  `Papers.arxiv_2502_10889.nflcLinearA_eq_reindex_fromBlocks`,
  `Papers.arxiv_2502_10889.nflcLinearB_eq_reindex_fromBlocks`,
  `Papers.arxiv_2502_10889.nflcGenSub`, `Papers.arxiv_2502_10889.nflcTurbSub`: global
  Brunovsky matrices $(A, B)$ and block reindexing to the decoupled generator ($r_1 = 3$) and
  turbine-governor ($r_2 = 2$) Brunovsky subsystems.
- `Papers.arxiv_2502_10889.hasDerivAt_nflcTransform_of_cdm`,
  `Papers.arxiv_2502_10889.hasDerivAt_nflcTransform_feedbackLinearizing`,
  `Papers.arxiv_2502_10889.isControlledLinearTrajectory_nflcTransform_feedbackLinearizing`,
  `Papers.arxiv_2502_10889.hasDerivAt_iff_nflcNegBranchDiffeomorph`,
  `Papers.arxiv_2502_10889.isControlledLinearTrajectory_iff_cdm_of_nflcNegBranch`:
  pushforward of CDM trajectories under $z = T(x)$ and bidirectional trajectory equivalence on the
  global negative-branch diffeomorphism `nflcNegBranchDiffeomorph`.
- `Papers.arxiv_2502_10889.hasDerivAt_nflcTrackingError_of_traj`,
  `Papers.arxiv_2502_10889.nflcTransform_cdmIsEquilibrium`,
  `Papers.arxiv_2502_10889.hasDerivAt_nflcTrackingError_of_equilibrium`,
  `Papers.arxiv_2502_10889.isControlledLinearTrajectory_nflcLinear_iff_decoupled`:
  tracking error dynamics $e = z - z_d$, steady-state equilibrium transformation, and
  decomposition into the decoupled Brunovsky generator and turbine-governor subsystems.

## Source correspondence

- Pratik Vernekar, *Nonlinear Feedback Linearization and LQG/LTR Control: A Comparative Study
  for a Single-Machine Infinite-Bus System*, `arXiv:2502.10889v1`:
  - Section IV, Step 2 (`\eqref{nfc2}`, `\eqref{nfc4a}`, `\eqref{nfc4}`, `\eqref{nfc5}`):
    coordinate derivative pushforward, feedback-linearizing state feedback, linearized dynamics
    $\dot{z} = Az + Bw$, and tracking error coordinates $e = z - z_d$.
  - Section IV, Step 3 (`\eqref{nfc6}`–`\eqref{nfc8}`): decomposition into the decoupled
    third-order synchronous generator and second-order turbine-governor Brunovsky subsystems.

## Formalization Notes

- As formalized in `Papers.arxiv_2502_10889.FeedbackLinearizationCoord`, global invertibility
  of $z = T(x)$ fails on $0 < \delta < \pi$; accordingly, the bidirectional trajectory equivalence
  `hasDerivAt_iff_nflcNegBranchDiffeomorph` and
  `isControlledLinearTrajectory_iff_cdm_of_nflcNegBranch` holds on each signed branch half-region
  such as `nflcNegBranchDomain`, which contains benchmark Operating Points I and II.
-/

public section

namespace Papers.arxiv_2502_10889

open Matrix
open scoped Topology

/-! ### 1. Feedback-Linearizing Control Law -/

/-- Feedback-linearizing state-feedback control law
$u(x, w) = [\gamma_1(x)^{-1}(w_1 - \sigma_1(x)),\, \gamma_2^{-1}(w_2 - \sigma_2(x))]^{\mathrm{T}}$
for the fifth-order SMIB CDM. -/
noncomputable def nflcInput (c : CDMParams) (x : Fin 5 → ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(w 0 - nflcSigma1 c x) / nflcGamma1 c x, (w 1 - nflcSigma2 c x) / nflcGamma2 c]

/-- Definitional equation for `nflcInput`. -/
theorem nflcInput_def (c : CDMParams) (x : Fin 5 → ℝ) (w : Fin 2 → ℝ) :
    nflcInput c x w =
      ![(w 0 - nflcSigma1 c x) / nflcGamma1 c x, (w 1 - nflcSigma2 c x) / nflcGamma2 c] := by
  rfl

@[simp, grind =]
theorem nflcInput_zero (c : CDMParams) (x : Fin 5 → ℝ) (w : Fin 2 → ℝ) :
    nflcInput c x w 0 = (w 0 - nflcSigma1 c x) / nflcGamma1 c x := by
  rfl

@[simp, grind =]
theorem nflcInput_one (c : CDMParams) (x : Fin 5 → ℝ) (w : Fin 2 → ℝ) :
    nflcInput c x w 1 = (w 1 - nflcSigma2 c x) / nflcGamma2 c := by
  rfl

/-- Channel 1 of `nflcInput` coincides with `Dynamics.feedbackLinearizingInput` at relative
degree `3` for output `nflcOutput1`. -/
theorem nflcInput_zero_eq_feedbackLinearizingInput
    (c : CDMParams) (x : Fin 5 → ℝ) (w : Fin 2 → ℝ) :
    nflcInput c x w 0 =
      Dynamics.feedbackLinearizingInput
        (cdmDrift c) (fun _ ↦ cdmInputCol1 c) nflcOutput1 3 x (w 0) := by
  rw [nflcInput_zero, Dynamics.feedbackLinearizingInput_def, Nat.sub_one, Nat.pred_succ,
    lieDeriv_cdmInputCol1_nflcOutput1_two, iteratedLieDeriv_cdmDrift_nflcOutput1_three,
    div_eq_inv_mul]
  ring

/-- Channel 2 of `nflcInput` coincides with `Dynamics.feedbackLinearizingInput` at relative
degree `2` for output `nflcOutput2`. -/
theorem nflcInput_one_eq_feedbackLinearizingInput
    (c : CDMParams) (x : Fin 5 → ℝ) (w : Fin 2 → ℝ) :
    nflcInput c x w 1 =
      Dynamics.feedbackLinearizingInput
        (cdmDrift c) (fun _ ↦ cdmInputCol2 c) nflcOutput2 2 x (w 1) := by
  rw [nflcInput_one, Dynamics.feedbackLinearizingInput_def, Nat.sub_one, Nat.pred_succ,
    lieDeriv_cdmInputCol2_nflcOutput2_one, iteratedLieDeriv_cdmDrift_nflcOutput2_two,
    div_eq_inv_mul]
  ring

/-- On `nflcNegBranchDomain c`, nonvanishing of `c.g11` implies `nflcGamma1 c x ≠ 0`. -/
theorem nflcGamma1_ne_zero_of_mem_nflcNegBranchDomain
    {c : CDMParams} {x : Fin 5 → ℝ} (hx : x ∈ nflcNegBranchDomain c) (hg11 : c.g11 ≠ 0) :
    nflcGamma1 c x ≠ 0 := by
  rw [mem_nflcNegBranchDomain_iff] at hx
  rw [nflcGamma1_apply]
  have hfac :
      (2 * c.f21 * c.g11) * x 0 + (c.f22 * c.g11) * Real.cos (x 2 - c.alpha) +
          (c.f23 * c.g11) * Real.sin (x 2 - c.alpha) =
        c.g11 * (2 * c.f21 * x 0 + c.f22 * Real.cos (x 2 - c.alpha) +
          c.f23 * Real.sin (x 2 - c.alpha)) := by
    ring
  rw [hfac]
  exact mul_ne_zero hg11 hx.2.2.ne

/-- On `nflcNegBranchDomain c`, nonvanishing of `c.g55` implies `nflcGamma2 c ≠ 0`. -/
theorem nflcGamma2_ne_zero_of_mem_nflcNegBranchDomain
    {c : CDMParams} {x : Fin 5 → ℝ} (hx : x ∈ nflcNegBranchDomain c) (hg55 : c.g55 ≠ 0) :
    nflcGamma2 c ≠ 0 := by
  rw [mem_nflcNegBranchDomain_iff] at hx
  rw [nflcGamma2_apply]
  exact mul_ne_zero hx.2.1 hg55

/-! ### 2. Global Decoupled Brunovsky Matrices and Subsystem Projections -/

/-- Global $5 \times 5$ decoupled Brunovsky state matrix $A = \mathrm{diag}(A_G, A_T)$ in the
feedback-linearized coordinates $z = T(x)$. -/
def nflcLinearA : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![0, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0]]

/-- Definitional equation for `nflcLinearA`. -/
theorem nflcLinearA_def :
    nflcLinearA =
      Matrix.of
        ![![0, 1, 0, 0, 0],
          ![0, 0, 1, 0, 0],
          ![0, 0, 0, 0, 0],
          ![0, 0, 0, 0, 1],
          ![0, 0, 0, 0, 0]] := by
  rfl

@[simp, grind =]
theorem nflcLinearA_apply (i j : Fin 5) :
    nflcLinearA i j =
      ![![0, 1, 0, 0, 0],
        ![0, 0, 1, 0, 0],
        ![0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 1],
        ![0, 0, 0, 0, 0]] i j := by
  rfl

/-- Global $5 \times 2$ decoupled Brunovsky input matrix $B = \mathrm{diag}(B_G, B_T)$ in the
feedback-linearized coordinates $z = T(x)$. -/
def nflcLinearB : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of
    ![![0, 0],
      ![0, 0],
      ![1, 0],
      ![0, 0],
      ![0, 1]]

/-- Definitional equation for `nflcLinearB`. -/
theorem nflcLinearB_def :
    nflcLinearB =
      Matrix.of
        ![![0, 0],
          ![0, 0],
          ![1, 0],
          ![0, 0],
          ![0, 1]] := by
  rfl

@[simp, grind =]
theorem nflcLinearB_apply (i : Fin 5) (j : Fin 2) :
    nflcLinearB i j =
      ![![0, 0],
        ![0, 0],
        ![1, 0],
        ![0, 0],
        ![0, 1]] i j := by
  rfl

/-- Block-sum equivalence `Fin 3 ⊕ Fin 2 ≃ Fin 5` splitting the five feedback-linearized states
into the third-order generator block (`Fin 3`) and second-order turbine-governor block
(`Fin 2`). -/
def nflcBlockEquiv : Fin 3 ⊕ Fin 2 ≃ Fin 5 :=
  finSumFinEquiv

/-- Definitional equation for `nflcBlockEquiv`. -/
theorem nflcBlockEquiv_def : nflcBlockEquiv = finSumFinEquiv := by rfl

@[simp, grind =]
theorem nflcBlockEquiv_inl (i : Fin 3) : nflcBlockEquiv (Sum.inl i) = Fin.castAdd 2 i := by rfl

@[simp, grind =]
theorem nflcBlockEquiv_inr (j : Fin 2) : nflcBlockEquiv (Sum.inr j) = Fin.natAdd 3 j := by rfl

@[simp, grind =]
theorem nflcBlockEquiv_symm_castAdd (i : Fin 3) :
    nflcBlockEquiv.symm (Fin.castAdd 2 i) = Sum.inl i :=
  finSumFinEquiv_symm_apply_castAdd i

@[simp, grind =]
theorem nflcBlockEquiv_symm_natAdd (j : Fin 2) :
    nflcBlockEquiv.symm (Fin.natAdd 3 j) = Sum.inr j :=
  finSumFinEquiv_symm_apply_natAdd j

/-- Block-sum equivalence `Fin 1 ⊕ Fin 1 ≃ Fin 2` splitting the synthetic control vector $w$ into
its generator channel (`w 0`) and turbine-governor channel (`w 1`). -/
def nflcInputEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
  finSumFinEquiv

/-- Definitional equation for `nflcInputEquiv`. -/
theorem nflcInputEquiv_def : nflcInputEquiv = finSumFinEquiv := by rfl

@[simp, grind =]
theorem nflcInputEquiv_inl (i : Fin 1) : nflcInputEquiv (Sum.inl i) = Fin.castAdd 1 i := by rfl

@[simp, grind =]
theorem nflcInputEquiv_inr (j : Fin 1) : nflcInputEquiv (Sum.inr j) = Fin.natAdd 1 j := by rfl

@[simp, grind =]
theorem nflcInputEquiv_symm_castAdd (i : Fin 1) :
    nflcInputEquiv.symm (Fin.castAdd 1 i) = Sum.inl i :=
  finSumFinEquiv_symm_apply_castAdd i

@[grind =]
theorem nflcInputEquiv_symm_natAdd (j : Fin 1) :
    nflcInputEquiv.symm (Fin.natAdd 1 j) = Sum.inr j :=
  finSumFinEquiv_symm_apply_natAdd j

/-- Reindexing `nflcLinearA` along `nflcBlockEquiv.symm` recovers the block-diagonal Brunovsky
matrix `fromBlocks (brunovskyA 3) 0 0 (brunovskyA 2)`. -/
theorem reindex_nflcLinearA_eq_fromBlocks :
    Matrix.reindex nflcBlockEquiv.symm nflcBlockEquiv.symm nflcLinearA =
      Matrix.fromBlocks (Matrix.brunovskyA 3) 0 0 (Matrix.brunovskyA 2) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, nflcLinearA_apply,
      Matrix.brunovskyA_apply]

/-- Reindexing the block-diagonal matrix `fromBlocks (brunovskyA 3) 0 0 (brunovskyA 2)` along
`nflcBlockEquiv` produces `nflcLinearA`. -/
theorem nflcLinearA_eq_reindex_fromBlocks :
    nflcLinearA =
      Matrix.reindex nflcBlockEquiv nflcBlockEquiv
        (Matrix.fromBlocks (Matrix.brunovskyA 3) 0 0 (Matrix.brunovskyA 2)) := by
  rw [← reindex_nflcLinearA_eq_fromBlocks]
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Reindexing `nflcLinearB` along `(nflcBlockEquiv.symm, nflcInputEquiv.symm)` recovers the
block-diagonal Brunovsky input matrix `fromBlocks (brunovskyBCol 3) 0 0 (brunovskyBCol 2)`. -/
theorem reindex_nflcLinearB_eq_fromBlocks :
    Matrix.reindex nflcBlockEquiv.symm nflcInputEquiv.symm nflcLinearB =
      Matrix.fromBlocks (Matrix.brunovskyBCol 3) 0 0 (Matrix.brunovskyBCol 2) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, nflcLinearB_apply,
      Matrix.brunovskyBCol_apply]

/-- Reindexing the block-diagonal matrix `fromBlocks (brunovskyBCol 3) 0 0 (brunovskyBCol 2)`
along `(nflcBlockEquiv, nflcInputEquiv)` produces `nflcLinearB`. -/
theorem nflcLinearB_eq_reindex_fromBlocks :
    nflcLinearB =
      Matrix.reindex nflcBlockEquiv nflcInputEquiv
        (Matrix.fromBlocks (Matrix.brunovskyBCol 3) 0 0 (Matrix.brunovskyBCol 2)) := by
  rw [← reindex_nflcLinearB_eq_fromBlocks]
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Generator subsystem state projection `(z 0, z 1, z 2)` in `Fin 3 → ℝ` (paper
$[z_1, z_2, z_3]^{\mathrm{T}}$). -/
def nflcGenSub (z : Fin 5 → ℝ) : Fin 3 → ℝ := ![z 0, z 1, z 2]

/-- Definitional equation for `nflcGenSub`. -/
theorem nflcGenSub_def (z : Fin 5 → ℝ) : nflcGenSub z = ![z 0, z 1, z 2] := by rfl

@[simp, grind =]
theorem nflcGenSub_apply (z : Fin 5 → ℝ) (i : Fin 3) :
    nflcGenSub z i = ![z 0, z 1, z 2] i := by
  rfl

/-- Turbine-governor subsystem state projection `(z 3, z 4)` in `Fin 2 → ℝ` (paper
$[z_4, z_5]^{\mathrm{T}}$). -/
def nflcTurbSub (z : Fin 5 → ℝ) : Fin 2 → ℝ := ![z 3, z 4]

/-- Definitional equation for `nflcTurbSub`. -/
theorem nflcTurbSub_def (z : Fin 5 → ℝ) : nflcTurbSub z = ![z 3, z 4] := by rfl

@[simp, grind =]
theorem nflcTurbSub_apply (z : Fin 5 → ℝ) (i : Fin 2) :
    nflcTurbSub z i = ![z 3, z 4] i := by
  rfl

/-- On `nflcTransform c x`, `nflcGenSub` agrees with the order-3 normal output coordinates of
`nflcOutput1`. -/
theorem nflcGenSub_nflcTransform (c : CDMParams) (x : Fin 5 → ℝ) :
    nflcGenSub (nflcTransform c x) = Dynamics.normalOutputCoord (cdmDrift c) nflcOutput1 3 x := by
  ext i
  fin_cases i
  · change nflcTransform c x 0 = Dynamics.normalOutputCoord (cdmDrift c) nflcOutput1 3 x 0
    rw [nflcTransform_eq_normalOutputCoord]
    rfl
  · change nflcTransform c x 1 = Dynamics.normalOutputCoord (cdmDrift c) nflcOutput1 3 x 1
    rw [nflcTransform_eq_normalOutputCoord]
    rfl
  · change nflcTransform c x 2 = Dynamics.normalOutputCoord (cdmDrift c) nflcOutput1 3 x 2
    rw [nflcTransform_eq_normalOutputCoord]
    rfl

/-- On `nflcTransform c x`, `nflcTurbSub` agrees with the order-2 normal output coordinates of
`nflcOutput2`. -/
theorem nflcTurbSub_nflcTransform (c : CDMParams) (x : Fin 5 → ℝ) :
    nflcTurbSub (nflcTransform c x) =
      Dynamics.normalOutputCoord (cdmDrift c) nflcOutput2 2 x := by
  ext i
  fin_cases i
  · change nflcTransform c x 3 = Dynamics.normalOutputCoord (cdmDrift c) nflcOutput2 2 x 0
    rw [nflcTransform_eq_normalOutputCoord]
    rfl
  · change nflcTransform c x 4 = Dynamics.normalOutputCoord (cdmDrift c) nflcOutput2 2 x 1
    rw [nflcTransform_eq_normalOutputCoord]
    rfl

/-! ### 3. Coordinate Pushforward, Feedback Linearization, and Diffeomorphism Pullback -/

/-- Exact pushforward identity $DT(x)\,(f(x) + g\,u) = A\,T(x) + B\,[\sigma_1(x) + \gamma_1(x)u_1,
\sigma_2(x) + \gamma_2 u_2]^{\mathrm{T}}$. -/
theorem nflcJacobian_mulVec_cdmRhs (c : CDMParams) (x : Fin 5 → ℝ) (u : Fin 2 → ℝ) :
    nflcJacobian c x *ᵥ cdmRhs c x u =
      nflcLinearA *ᵥ nflcTransform c x +
        nflcLinearB *ᵥ
          ![nflcSigma1 c x + nflcGamma1 c x * u 0, nflcSigma2 c x + nflcGamma2 c * u 1] := by
  ext i
  fin_cases i
  · change (nflcJacobian c x *ᵥ cdmRhs c x u) 0 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two, nflcJacobian_apply,
      nflcLinearA_apply, nflcLinearB_apply, nflcTransform_apply, cdmInput_def]
  · change (nflcJacobian c x *ᵥ cdmRhs c x u) 1 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two, nflcJacobian_apply,
      nflcLinearA_apply, nflcLinearB_apply, nflcTransform_apply, cdmInput_def]
  · change (nflcJacobian c x *ᵥ cdmRhs c x u) 2 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two, nflcJacobian_apply,
      nflcLinearA_apply, nflcLinearB_apply, nflcTransform_apply, cdmInput_def, nflcSigma1_apply,
      nflcGamma1_apply]
    ring
  · change (nflcJacobian c x *ᵥ cdmRhs c x u) 3 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two, nflcJacobian_apply,
      nflcLinearA_apply, nflcLinearB_apply, nflcTransform_apply, cdmInput_def]
  · change (nflcJacobian c x *ᵥ cdmRhs c x u) 4 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two, nflcJacobian_apply,
      nflcLinearA_apply, nflcLinearB_apply, nflcTransform_apply, cdmInput_def, nflcSigma2_apply,
      nflcGamma2_apply]
    ring

/-- Cancellation identity under `nflcInput c x w` when both decoupling coefficients are
nonzero: $DT(x)\,(f(x) + g\,u(x, w)) = A\,T(x) + B\,w$. -/
theorem nflcJacobian_mulVec_cdmRhs_nflcInput
    {c : CDMParams} {x : Fin 5 → ℝ} {w : Fin 2 → ℝ}
    (hg1 : nflcGamma1 c x ≠ 0) (hg2 : nflcGamma2 c ≠ 0) :
    nflcJacobian c x *ᵥ cdmRhs c x (nflcInput c x w) =
      nflcLinearA *ᵥ nflcTransform c x + nflcLinearB *ᵥ w := by
  rw [nflcJacobian_mulVec_cdmRhs]
  congr 2
  ext j
  fin_cases j
  · change nflcSigma1 c x + nflcGamma1 c x * nflcInput c x w 0 = w 0
    rw [nflcInput_zero]
    field_simp
    ring
  · change nflcSigma2 c x + nflcGamma2 c * nflcInput c x w 1 = w 1
    rw [nflcInput_one]
    field_simp
    ring

/-- Coordinate derivative pushforward for an arbitrary control input `u : ℝ → Fin 2 → ℝ`: any
CDM solution `HasDerivAt x (cdmRhs c (x t) (u t)) t` transforms to
`z'(t) = A z(t) + B [σ₁(x(t)) + γ₁(x(t)) u₁(t), σ₂(x(t)) + γ₂ u₂(t)]ᵀ`. -/
theorem hasDerivAt_nflcTransform_of_cdm
    {c : CDMParams} {x : ℝ → Fin 5 → ℝ} {u : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hx : HasDerivAt x (cdmRhs c (x t) (u t)) t) :
    HasDerivAt (fun s ↦ nflcTransform c (x s))
      (nflcLinearA *ᵥ nflcTransform c (x t) +
        nflcLinearB *ᵥ
          ![nflcSigma1 c (x t) + nflcGamma1 c (x t) * u t 0,
            nflcSigma2 c (x t) + nflcGamma2 c * u t 1]) t := by
  have hcomp := (hasFDerivAt_nflcTransform c (x t)).comp_hasDerivAt t hx
  simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, nflcJacobian_mulVec_cdmRhs] using hcomp

private lemma nflc_pushforward_rhs_apply (c : CDMParams) (x : Fin 5 → ℝ) (u : Fin 2 → ℝ) :
    nflcLinearA *ᵥ nflcTransform c x +
        nflcLinearB *ᵥ
          ![nflcSigma1 c x + nflcGamma1 c x * u 0, nflcSigma2 c x + nflcGamma2 c * u 1] =
      ![nflcTransform c x 1,
        nflcTransform c x 2,
        nflcSigma1 c x + nflcGamma1 c x * u 0,
        nflcTransform c x 4,
        nflcSigma2 c x + nflcGamma2 c * u 1] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two,
      nflcLinearA_apply, nflcLinearB_apply]

/-- First component of the coordinate pushforward: $\dot{z}_1 = z_2$. -/
theorem hasDerivAt_nflcTransform_zero_of_cdm
    {c : CDMParams} {x : ℝ → Fin 5 → ℝ} {u : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hx : HasDerivAt x (cdmRhs c (x t) (u t)) t) :
    HasDerivAt (fun s ↦ nflcTransform c (x s) 0) (nflcTransform c (x t) 1) t := by
  have h0 := (hasDerivAt_pi.1 (hasDerivAt_nflcTransform_of_cdm hx)) 0
  rwa [nflc_pushforward_rhs_apply] at h0

/-- Second component of the coordinate pushforward: $\dot{z}_2 = z_3$. -/
theorem hasDerivAt_nflcTransform_one_of_cdm
    {c : CDMParams} {x : ℝ → Fin 5 → ℝ} {u : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hx : HasDerivAt x (cdmRhs c (x t) (u t)) t) :
    HasDerivAt (fun s ↦ nflcTransform c (x s) 1) (nflcTransform c (x t) 2) t := by
  have h1 := (hasDerivAt_pi.1 (hasDerivAt_nflcTransform_of_cdm hx)) 1
  rwa [nflc_pushforward_rhs_apply] at h1

/-- Third component of the coordinate pushforward: $\dot{z}_3 = \sigma_1(x) + \gamma_1(x) u_1$. -/
theorem hasDerivAt_nflcTransform_two_of_cdm
    {c : CDMParams} {x : ℝ → Fin 5 → ℝ} {u : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hx : HasDerivAt x (cdmRhs c (x t) (u t)) t) :
    HasDerivAt (fun s ↦ nflcTransform c (x s) 2)
      (nflcSigma1 c (x t) + nflcGamma1 c (x t) * u t 0) t := by
  have h2 := (hasDerivAt_pi.1 (hasDerivAt_nflcTransform_of_cdm hx)) 2
  rwa [nflc_pushforward_rhs_apply] at h2

/-- Fourth component of the coordinate pushforward: $\dot{z}_4 = z_5$. -/
theorem hasDerivAt_nflcTransform_three_of_cdm
    {c : CDMParams} {x : ℝ → Fin 5 → ℝ} {u : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hx : HasDerivAt x (cdmRhs c (x t) (u t)) t) :
    HasDerivAt (fun s ↦ nflcTransform c (x s) 3) (nflcTransform c (x t) 4) t := by
  have h3 := (hasDerivAt_pi.1 (hasDerivAt_nflcTransform_of_cdm hx)) 3
  rwa [nflc_pushforward_rhs_apply] at h3

/-- Fifth component of the coordinate pushforward: $\dot{z}_5 = \sigma_2(x) + \gamma_2 u_2$. -/
theorem hasDerivAt_nflcTransform_four_of_cdm
    {c : CDMParams} {x : ℝ → Fin 5 → ℝ} {u : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hx : HasDerivAt x (cdmRhs c (x t) (u t)) t) :
    HasDerivAt (fun s ↦ nflcTransform c (x s) 4)
      (nflcSigma2 c (x t) + nflcGamma2 c * u t 1) t := by
  have h4 := (hasDerivAt_pi.1 (hasDerivAt_nflcTransform_of_cdm hx)) 4
  rwa [nflc_pushforward_rhs_apply] at h4

/-- Exact pointwise feedback linearization: under `nflcInput c (x t) (w t)` and nonvanishing
decoupling `nflcGamma1 c (x t) ≠ 0`, `nflcGamma2 c ≠ 0`, `z(s) = nflcTransform c (x s)` satisfies
`z'(t) = nflcLinearA *ᵥ z(t) + nflcLinearB *ᵥ w(t)`. -/
theorem hasDerivAt_nflcTransform_feedbackLinearizing
    {c : CDMParams} {x : ℝ → Fin 5 → ℝ} {w : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hg1 : nflcGamma1 c (x t) ≠ 0) (hg2 : nflcGamma2 c ≠ 0)
    (hx : HasDerivAt x (cdmRhs c (x t) (nflcInput c (x t) (w t))) t) :
    HasDerivAt (fun s ↦ nflcTransform c (x s))
      (nflcLinearA *ᵥ nflcTransform c (x t) + nflcLinearB *ᵥ w t) t := by
  have hcomp := (hasFDerivAt_nflcTransform c (x t)).comp_hasDerivAt t hx
  simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
    nflcJacobian_mulVec_cdmRhs_nflcInput hg1 hg2] using hcomp

/-- Trajectory-level exact feedback linearization on `ℝ`: if `x` solves the closed-loop CDM under
`nflcInput` and decoupling never vanishes along `x`, then `t ↦ nflcTransform c (x t)` is a
controlled linear trajectory of `(nflcLinearA, nflcLinearB)` with input `w`. -/
theorem isControlledLinearTrajectory_nflcTransform_feedbackLinearizing
    {c : CDMParams} {x : ℝ → Fin 5 → ℝ} {w : ℝ → Fin 2 → ℝ}
    (hg1 : ∀ t, nflcGamma1 c (x t) ≠ 0) (hg2 : nflcGamma2 c ≠ 0)
    (hx : ∀ t, HasDerivAt x (cdmRhs c (x t) (nflcInput c (x t) (w t))) t) :
    Matrix.IsControlledLinearTrajectory nflcLinearA nflcLinearB w
      (fun t ↦ nflcTransform c (x t)) :=
  Matrix.isControlledLinearTrajectory_iff.mpr fun t ↦
    hasDerivAt_nflcTransform_feedbackLinearizing (hg1 t) hg2 (hx t)

/-- Bidirectional diffeomorphism equivalence on a neighborhood `s ∈ 𝓝 t` inside
`nflcNegBranchDomain c` when `c.g11 ≠ 0` and `c.g55 ≠ 0`: `x` solves the feedback-linearized CDM
at `t` if and only if `nflcTransform c ∘ x` solves the linear Brunovsky system `(nflcLinearA,
nflcLinearB)` driven by `w` at `t`. -/
theorem hasDerivAt_iff_nflcNegBranchDiffeomorph
    {c : CDMParams} (hg11 : c.g11 ≠ 0) (hg55 : c.g55 ≠ 0)
    {s : Set ℝ} {t : ℝ} (hs : s ∈ 𝓝 t)
    {x : ℝ → Fin 5 → ℝ} {w : ℝ → Fin 2 → ℝ}
    (hxD : ∀ τ ∈ s, x τ ∈ nflcNegBranchDomain c) :
    HasDerivAt x (cdmRhs c (x t) (nflcInput c (x t) (w t))) t ↔
      HasDerivAt (fun τ ↦ nflcTransform c (x τ))
        (nflcLinearA *ᵥ nflcTransform c (x t) + nflcLinearB *ᵥ w t) t := by
  have ht : t ∈ s := mem_of_mem_nhds hs
  have hxtD : x t ∈ nflcNegBranchDomain c := hxD t ht
  have hg1 : nflcGamma1 c (x t) ≠ 0 := nflcGamma1_ne_zero_of_mem_nflcNegBranchDomain hxtD hg11
  have hg2 : nflcGamma2 c ≠ 0 := nflcGamma2_ne_zero_of_mem_nflcNegBranchDomain hxtD hg55
  refine ⟨hasDerivAt_nflcTransform_feedbackLinearizing hg1 hg2, fun hz ↦ ?_⟩
  have hφ : ∀ (y : Fin 5 → ℝ) (hy : y ∈ nflcNegBranchDomain c),
      (nflcNegBranchDiffeomorph c ⟨y, hy⟩).1 = nflcTransform c y := fun y hy ↦
    coe_nflcNegBranchDiffeomorph_apply c ⟨y, hy⟩
  have hψ : ∀ (z : Fin 5 → ℝ) (hzT : z ∈ nflcNegBranchTarget c),
      ((nflcNegBranchDiffeomorph c).symm ⟨z, hzT⟩).1 = nflcNegBranchInv c z := fun z hzT ↦
    coe_nflcNegBranchDiffeomorph_symm_apply c ⟨z, hzT⟩
  have hTxt : nflcTransform c (x t) ∈ nflcNegBranchTarget c := by
    rw [← hφ (x t) hxtD]
    exact (nflcNegBranchDiffeomorph c ⟨x t, hxtD⟩).2
  have hinv_diff : DifferentiableAt ℝ (nflcNegBranchInv c) (nflcTransform c (x t)) :=
    Dynamics.differentiableAt_of_diffeomorph le_top (nflcNegBranchDiffeomorph c).symm hψ hTxt
  have hcomp := hinv_diff.hasFDerivAt.comp_hasDerivAt t hz
  have hlin :
      fderiv ℝ (nflcTransform c) (x t) (cdmRhs c (x t) (nflcInput c (x t) (w t))) =
        nflcLinearA *ᵥ nflcTransform c (x t) + nflcLinearB *ᵥ w t := by
    rw [(hasFDerivAt_nflcTransform c (x t)).fderiv]
    simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] using
      nflcJacobian_mulVec_cdmRhs_nflcInput (w := w t) hg1 hg2
  have hcancel :
      fderiv ℝ (nflcNegBranchInv c) (nflcTransform c (x t))
          (nflcLinearA *ᵥ nflcTransform c (x t) + nflcLinearB *ᵥ w t) =
        cdmRhs c (x t) (nflcInput c (x t) (w t)) := by
    rw [← hlin, ← ContinuousLinearMap.comp_apply,
      Dynamics.fderiv_comp_diffeomorph_symm le_top (nflcNegBranchDiffeomorph c) hφ hψ hxtD,
      ContinuousLinearMap.id_apply]
  have hev : (fun τ ↦ nflcNegBranchInv c (nflcTransform c (x τ))) =ᶠ[𝓝 t] x := by
    refine Filter.eventuallyEq_of_mem hs fun τ hτ ↦ ?_
    have hτD := hxD τ hτ
    have hτT : nflcTransform c (x τ) ∈ nflcNegBranchTarget c := by
      rw [← hφ (x τ) hτD]
      exact (nflcNegBranchDiffeomorph c ⟨x τ, hτD⟩).2
    rw [← hψ (nflcTransform c (x τ)) hτT]
    have hsub : (⟨nflcTransform c (x τ), hτT⟩ : nflcNegBranchTarget c) =
        nflcNegBranchDiffeomorph c ⟨x τ, hτD⟩ :=
      Subtype.ext (hφ (x τ) hτD).symm
    rw [hsub, (nflcNegBranchDiffeomorph c).symm_apply_apply]
  rw [hcancel] at hcomp
  exact hcomp.congr_of_eventuallyEq hev.symm

/-- Global trajectory pullback on `nflcNegBranchDomain c`: assuming `c.g11 ≠ 0`, `c.g55 ≠ 0`, and
`∀ t, x t ∈ nflcNegBranchDomain c`, `t ↦ nflcTransform c (x t)` is a controlled linear trajectory
of `(nflcLinearA, nflcLinearB)` with input `w` if and only if `x` solves the feedback-linearized
CDM under `nflcInput`. -/
theorem isControlledLinearTrajectory_iff_cdm_of_nflcNegBranch
    {c : CDMParams} (hg11 : c.g11 ≠ 0) (hg55 : c.g55 ≠ 0)
    {x : ℝ → Fin 5 → ℝ} {w : ℝ → Fin 2 → ℝ}
    (hxD : ∀ t, x t ∈ nflcNegBranchDomain c) :
    Matrix.IsControlledLinearTrajectory nflcLinearA nflcLinearB w
        (fun t ↦ nflcTransform c (x t)) ↔
      ∀ t, HasDerivAt x (cdmRhs c (x t) (nflcInput c (x t) (w t))) t := by
  rw [Matrix.isControlledLinearTrajectory_iff]
  exact forall_congr' fun t ↦
    (hasDerivAt_iff_nflcNegBranchDiffeomorph hg11 hg55 Filter.univ_mem fun τ _ ↦ hxD τ).symm

/-- Pullback of any controlled linear trajectory `z` remaining inside `nflcNegBranchTarget c`
along `nflcNegBranchInv c`: `z` solves `(nflcLinearA, nflcLinearB)` with input `w` if and only if
`t ↦ nflcNegBranchInv c (z t)` solves the feedback-linearized CDM under `nflcInput`. -/
theorem isControlledLinearTrajectory_nflcNegBranchTarget_iff
    {c : CDMParams} (hg11 : c.g11 ≠ 0) (hg55 : c.g55 ≠ 0)
    {z : ℝ → Fin 5 → ℝ} {w : ℝ → Fin 2 → ℝ}
    (hzT : ∀ t, z t ∈ nflcNegBranchTarget c) :
    Matrix.IsControlledLinearTrajectory nflcLinearA nflcLinearB w z ↔
      ∀ t, HasDerivAt (fun s ↦ nflcNegBranchInv c (z s))
        (cdmRhs c (nflcNegBranchInv c (z t))
          (nflcInput c (nflcNegBranchInv c (z t)) (w t))) t := by
  let x : ℝ → Fin 5 → ℝ := fun t ↦ nflcNegBranchInv c (z t)
  have hxD : ∀ t, x t ∈ nflcNegBranchDomain c := fun t ↦ by
    have hmem : ((nflcNegBranchDiffeomorph c).symm ⟨z t, hzT t⟩).1 ∈ nflcNegBranchDomain c :=
      ((nflcNegBranchDiffeomorph c).symm ⟨z t, hzT t⟩).2
    rwa [coe_nflcNegBranchDiffeomorph_symm_apply] at hmem
  have hTx : (fun t ↦ nflcTransform c (x t)) = z := by
    funext t
    have happ := coe_nflcNegBranchDiffeomorph_apply c
      ((nflcNegBranchDiffeomorph c).symm ⟨z t, hzT t⟩)
    rw [(nflcNegBranchDiffeomorph c).apply_symm_apply] at happ
    simpa only [x, coe_nflcNegBranchDiffeomorph_symm_apply] using happ.symm
  simpa only [hTx] using isControlledLinearTrajectory_iff_cdm_of_nflcNegBranch hg11 hg55 hxD

/-! ### 4. Tracking Error Dynamics, Equilibrium, and Subsystem Decoupling -/

/-- General tracking-error dynamics for `e = z - zd` along a differentiable reference trajectory
`zd`: `e'(t) = nflcLinearA *ᵥ e(t) + nflcLinearB *ᵥ w(t) + (nflcLinearA *ᵥ zd(t) - zd')`. -/
theorem hasDerivAt_nflcTrackingError_linear_of_traj
    {z zd : ℝ → Fin 5 → ℝ} {w : ℝ → Fin 2 → ℝ} {zd' : Fin 5 → ℝ} {t : ℝ}
    (hz : HasDerivAt z (nflcLinearA *ᵥ z t + nflcLinearB *ᵥ w t) t)
    (hzd : HasDerivAt zd zd' t) :
    HasDerivAt (fun s ↦ z s - zd s)
      (nflcLinearA *ᵥ (z t - zd t) + nflcLinearB *ᵥ w t + (nflcLinearA *ᵥ zd t - zd')) t := by
  refine (hz.sub hzd).congr_deriv ?_
  rw [Matrix.mulVec_sub]
  abel

/-- Componentwise tracking-error dynamics for `e = z - zd`, matching
$\dot{e}_1 = e_2 + z_{2d} - \dot{z}_{1d}$, $\dot{e}_2 = e_3 + z_{3d} - \dot{z}_{2d}$,
$\dot{e}_3 = w_1 - \dot{z}_{3d}$, $\dot{e}_4 = e_5 + z_{5d} - \dot{z}_{4d}$, and
$\dot{e}_5 = w_2 - \dot{z}_{5d}$ in zero-indexed coordinates. -/
theorem hasDerivAt_nflcTrackingError_of_traj
    {z zd : ℝ → Fin 5 → ℝ} {w : ℝ → Fin 2 → ℝ} {zd' : Fin 5 → ℝ} {t : ℝ}
    (hz : HasDerivAt z (nflcLinearA *ᵥ z t + nflcLinearB *ᵥ w t) t)
    (hzd : HasDerivAt zd zd' t) :
    HasDerivAt (fun s ↦ z s - zd s)
      ![(z t - zd t) 1 + zd t 1 - zd' 0,
        (z t - zd t) 2 + zd t 2 - zd' 1,
        w t 0 - zd' 2,
        (z t - zd t) 4 + zd t 4 - zd' 3,
        w t 1 - zd' 4] t := by
  refine (hasDerivAt_nflcTrackingError_linear_of_traj hz hzd).congr_deriv ?_
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two,
      nflcLinearA_apply, nflcLinearB_apply] <;>
    ring

/-- At any CDM steady-state equilibrium `(xd, ud)`, the drift image
`nflcLinearA *ᵥ nflcTransform c xd` vanishes identically. -/
theorem nflcLinearA_mulVec_nflcTransform_of_cdmIsEquilibrium
    {c : CDMParams} {xd : Fin 5 → ℝ} {ud : Fin 2 → ℝ}
    (heq : cdmIsEquilibrium c xd ud) :
    nflcLinearA *ᵥ nflcTransform c xd = 0 := by
  rw [cdmIsEquilibrium_iff] at heq
  rcases heq with ⟨_, h1, h2, h3, _⟩
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, nflcLinearA_apply, nflcTransform_apply,
      h1, h2, h3]

/-- Equilibrium characterization in feedback-linearized coordinates: if
`cdmIsEquilibrium c xd ud`, then all five components of `nflcTransform c xd` equal
`[xd 2, 0, 0, xd 3, 0]`, `nflcLinearA *ᵥ nflcTransform c xd = 0`, and under nonvanishing
decoupling coefficients `nflcGamma1 c xd ≠ 0`, `nflcGamma2 c ≠ 0`, the zero-virtual-input control
`nflcInput c xd 0` recovers `ud`. -/
theorem nflcTransform_cdmIsEquilibrium
    {c : CDMParams} {xd : Fin 5 → ℝ} {ud : Fin 2 → ℝ}
    (heq : cdmIsEquilibrium c xd ud)
    (hg1 : nflcGamma1 c xd ≠ 0) (hg2 : nflcGamma2 c ≠ 0) :
    nflcTransform c xd 0 = xd 2 ∧
      nflcTransform c xd 1 = 0 ∧
      nflcTransform c xd 2 = 0 ∧
      nflcTransform c xd 3 = xd 3 ∧
      nflcTransform c xd 4 = 0 ∧
      nflcLinearA *ᵥ nflcTransform c xd = 0 ∧
      nflcInput c xd 0 = ud := by
  have hAz : nflcLinearA *ᵥ nflcTransform c xd = 0 :=
    nflcLinearA_mulVec_nflcTransform_of_cdmIsEquilibrium heq
  have hcomp :
      nflcTransform c xd 0 = xd 2 ∧
        nflcTransform c xd 1 = 0 ∧
        nflcTransform c xd 2 = 0 ∧
        nflcTransform c xd 3 = xd 3 ∧
        nflcTransform c xd 4 = 0 := by
    rw [cdmIsEquilibrium_iff] at heq
    rcases heq with ⟨_, h1, h2, h3, _⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [nflcTransform_apply]
    · simpa [nflcTransform_apply] using h2
    · simpa [nflcTransform_apply] using h1
    · simp [nflcTransform_apply]
    · simpa [nflcTransform_apply] using h3
  have hrhs0 : cdmRhs c xd ud = 0 := cdmIsEquilibrium_def c xd ud |>.1 heq
  have hmul := nflcJacobian_mulVec_cdmRhs c xd ud
  rw [hrhs0, Matrix.mulVec_zero, hAz, zero_add] at hmul
  have hs1 : nflcSigma1 c xd + nflcGamma1 c xd * ud 0 = 0 := by
    have h2 := congrFun hmul 2
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nflcLinearB_apply] using h2.symm
  have hs2 : nflcSigma2 c xd + nflcGamma2 c * ud 1 = 0 := by
    have h4 := congrFun hmul 4
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, nflcLinearB_apply] using h4.symm
  have hu : nflcInput c xd 0 = ud := by
    ext j
    fin_cases j
    · change nflcInput c xd 0 0 = ud 0
      rw [nflcInput_zero, Pi.zero_apply]
      field_simp
      linarith
    · change nflcInput c xd 0 1 = ud 1
      rw [nflcInput_one, Pi.zero_apply]
      field_simp
      linarith
  exact ⟨hcomp.1, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2.1, hcomp.2.2.2.2, hAz, hu⟩

/-- Tracking-error linear ODE around a constant equilibrium reference `zd = nflcTransform c xd`:
the tracking error `e(s) = z(s) - nflcTransform c xd` satisfies
`e'(t) = nflcLinearA *ᵥ e(t) + nflcLinearB *ᵥ w(t)`. -/
theorem hasDerivAt_nflcTrackingError_of_equilibrium
    {c : CDMParams} {xd : Fin 5 → ℝ} {ud : Fin 2 → ℝ}
    (heq : cdmIsEquilibrium c xd ud)
    {z : ℝ → Fin 5 → ℝ} {w : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hz : HasDerivAt z (nflcLinearA *ᵥ z t + nflcLinearB *ᵥ w t) t) :
    HasDerivAt (fun s ↦ z s - nflcTransform c xd)
      (nflcLinearA *ᵥ (z t - nflcTransform c xd) + nflcLinearB *ᵥ w t) t := by
  have hAz := nflcLinearA_mulVec_nflcTransform_of_cdmIsEquilibrium heq
  have hlin := hasDerivAt_nflcTrackingError_linear_of_traj hz
    (hasDerivAt_const t (nflcTransform c xd))
  simpa only [hAz, sub_zero, add_zero] using hlin

/-- Projection of the global linear vector field `nflcLinearA *ᵥ v + nflcLinearB *ᵥ u` onto the
3-dimensional generator Brunovsky subsystem `(brunovskyA 3, brunovskyBCol 3)`. -/
theorem nflcGenSub_linear_rhs (v : Fin 5 → ℝ) (u : Fin 2 → ℝ) :
    nflcGenSub (nflcLinearA *ᵥ v + nflcLinearB *ᵥ u) =
      Matrix.brunovskyA 3 *ᵥ nflcGenSub v + Matrix.brunovskyBCol 3 *ᵥ (fun _ ↦ u 0) := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_two,
      nflcLinearA_apply, nflcLinearB_apply, Matrix.brunovskyA_apply, Matrix.brunovskyBCol_apply]

/-- Projection of the global linear vector field `nflcLinearA *ᵥ v + nflcLinearB *ᵥ u` onto the
2-dimensional turbine-governor Brunovsky subsystem `(brunovskyA 2, brunovskyBCol 2)`. -/
theorem nflcTurbSub_linear_rhs (v : Fin 5 → ℝ) (u : Fin 2 → ℝ) :
    nflcTurbSub (nflcLinearA *ᵥ v + nflcLinearB *ᵥ u) =
      Matrix.brunovskyA 2 *ᵥ nflcTurbSub v + Matrix.brunovskyBCol 2 *ᵥ (fun _ ↦ u 1) := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_two, nflcLinearA_apply,
      nflcLinearB_apply, Matrix.brunovskyA_apply, Matrix.brunovskyBCol_apply]

/-- Exact subsystem decoupling equivalence: a 5-state trajectory `e : ℝ → Fin 5 → ℝ` solves the
global linear system `(nflcLinearA, nflcLinearB)` under `w` if and only if its generator
projection `t ↦ nflcGenSub (e t)` solves the order-3 Brunovsky subsystem driven by `w t 0` and its
turbine-governor projection `t ↦ nflcTurbSub (e t)` solves the order-2 Brunovsky subsystem driven
by `w t 1`. -/
theorem isControlledLinearTrajectory_nflcLinear_iff_decoupled
    {w : ℝ → Fin 2 → ℝ} {e : ℝ → Fin 5 → ℝ} :
    Matrix.IsControlledLinearTrajectory nflcLinearA nflcLinearB w e ↔
      Matrix.IsControlledLinearTrajectory (Matrix.brunovskyA 3) (Matrix.brunovskyBCol 3)
          (fun t _ ↦ w t 0) (fun t ↦ nflcGenSub (e t)) ∧
        Matrix.IsControlledLinearTrajectory (Matrix.brunovskyA 2) (Matrix.brunovskyBCol 2)
          (fun t _ ↦ w t 1) (fun t ↦ nflcTurbSub (e t)) := by
  simp only [Matrix.isControlledLinearTrajectory_iff]
  constructor
  · intro he
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have hpi := hasDerivAt_pi.1 (he t)
      rw [← nflcGenSub_linear_rhs, hasDerivAt_pi]
      intro i
      fin_cases i
      · exact hpi 0
      · exact hpi 1
      · exact hpi 2
    · have hpi := hasDerivAt_pi.1 (he t)
      rw [← nflcTurbSub_linear_rhs, hasDerivAt_pi]
      intro i
      fin_cases i
      · exact hpi 3
      · exact hpi 4
  · rintro ⟨hg, ht⟩ t
    have hg_pi := hasDerivAt_pi.1 (hg t)
    have ht_pi := hasDerivAt_pi.1 (ht t)
    rw [← nflcGenSub_linear_rhs] at hg_pi
    rw [← nflcTurbSub_linear_rhs] at ht_pi
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hg_pi 0
    · exact hg_pi 1
    · exact hg_pi 2
    · exact ht_pi 0
    · exact ht_pi 1

end Papers.arxiv_2502_10889

end
