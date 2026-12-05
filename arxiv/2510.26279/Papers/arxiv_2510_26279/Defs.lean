module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuying Li, Yajun Wang, Zhuxian Lian, Wen
   Chen, "Efficient Spectral Efficiency Maximization Design for IRS-aided MIMO Systems",
   arXiv:2510.26279 (v1), https://arxiv.org/abs/2510.26279v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_26279/README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2510_26279.AdmmDecomposition
public import Papers.arxiv_2510_26279.AuxiliarySubproblem
public import Papers.arxiv_2510_26279.ChannelModel
public import Papers.arxiv_2510_26279.PhaseShiftApg
public import Papers.arxiv_2510_26279.TruncatedSvd

/-!
# Algorithm 1 State, Iteration Step, and Trajectory Definitions (`ADMM-APG`)

This module defines under standard Lean axioms the Algorithm 1 (`ADMM-APG`) iterate state,
feasibility invariant, auxiliary target matrix, single-step update map, and recursive trajectory
from Section III-E of Fuying Li, Yajun Wang, Zhuxian Lian, and Wen Chen, *"Efficient Spectral
Efficiency Maximization Design for IRS-aided MIMO Systems"* (`arXiv:2510.26279v1`).

## Main declarations

* `Papers.arxiv_2510_26279.auxMatrixTarget`,
  `Papers.arxiv_2510_26279.isHermitian_auxMatrixTarget`,
  `Papers.arxiv_2510_26279.auxMatrixTarget_eq_auxTargetMatrix` — target Hermitian matrix
  `\mathbf{Q} = \mathbf{I}_{M_r} + C\mathbf{H}\mathbf{G}\mathbf{G}^{\mathrm{H}}
  \mathbf{H}^{\mathrm{H}} - \mathbf{Z}` for the closed-form auxiliary matrix update in Eq. (10).
* `Papers.arxiv_2510_26279.AdmmApgIterate`,
  `Papers.arxiv_2510_26279.IsFeasibleAdmmApgIterate`,
  `Papers.arxiv_2510_26279.admmApgStep`,
  `Papers.arxiv_2510_26279.isFeasibleAdmmApgIterate_admmApgStep`,
  `Papers.arxiv_2510_26279.admmApgRunAux`, `Papers.arxiv_2510_26279.admmApgRun`,
  `Papers.arxiv_2510_26279.isFeasibleAdmmApgIterate_admmApgRun`,
  `Papers.arxiv_2510_26279.admmApgDefaultRun` — Algorithm 1 iterate state, single-step coupled
  update map, and trajectory feasibility preservation by induction (`\|\mathbf{G}\|_F^2 = M_s`,
  `\mathbf{Y} \succ \mathbf{0}`, `|\theta_n| = 1`, `\mathbf{Z}^{\mathrm{H}} = \mathbf{Z}`).

## Source correspondence

* `SE.tex`, Section III-E, Algorithm 1:
  `auxMatrixTarget`, `AdmmApgIterate`, `IsFeasibleAdmmApgIterate`, `admmApgStep`, `admmApgRun`,
  `isFeasibleAdmmApgIterate_admmApgRun`, and `admmApgDefaultRun`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_26279

open Matrix
open scoped ComplexOrder

/-- Target Hermitian matrix
`\mathbf{Q} = \mathbf{I}_{M_r} + C \mathbf{H}\mathbf{G}\mathbf{G}^{\mathrm{H}}
\mathbf{H}^{\mathrm{H}} - \mathbf{Z}` for the closed-form auxiliary matrix update in Eq. (10). -/
def auxMatrixTarget {Mr Mt Ms : ℕ} (C : ℝ) (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Z : Matrix (Fin Mr) (Fin Mr) ℂ) :
    Matrix (Fin Mr) (Fin Mr) ℂ :=
  1 + (C : ℂ) • (H * G * Gᴴ * Hᴴ) - Z

/-- Definitional expansion of `auxMatrixTarget`. -/
theorem auxMatrixTarget_def {Mr Mt Ms : ℕ} (C : ℝ) (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) (Z : Matrix (Fin Mr) (Fin Mr) ℂ) :
    auxMatrixTarget C H G Z = 1 + (C : ℂ) • (H * G * Gᴴ * Hᴴ) - Z := rfl

/-- Whenever the scaled dual matrix `\mathbf{Z}` is Hermitian, `auxMatrixTarget C H G Z` is
Hermitian. -/
theorem isHermitian_auxMatrixTarget {Mr Mt Ms : ℕ} (C : ℝ) (H : Matrix (Fin Mr) (Fin Mt) ℂ)
    (G : Matrix (Fin Mt) (Fin Ms) ℂ) {Z : Matrix (Fin Mr) (Fin Mr) ℂ}
    (hZ : Z.IsHermitian) :
    (auxMatrixTarget C H G Z).IsHermitian := by
  rw [auxMatrixTarget_def]; exact (isHermitian_effectiveCovariance C H G).sub hZ

/-- Under the truncated SVD `\mathbf{H} = \mathbf{U}\boldsymbol{\Lambda}\mathbf{V}^{\mathrm{H}}`
with `\mathbf{V}^{\mathrm{H}}\mathbf{V} = \mathbf{I}_{M_s}` and precoder
`\mathbf{G} = \mathbf{V}\boldsymbol{A}^{1/2}`, `auxMatrixTarget` coincides with
`auxTargetMatrix`. -/
theorem auxMatrixTarget_eq_auxTargetMatrix {Mr Mt Ms : ℕ} (C : ℝ)
    (H : Matrix (Fin Mr) (Fin Mt) ℂ) (U : Matrix (Fin Mr) (Fin Ms) ℂ)
    (V : Matrix (Fin Mt) (Fin Ms) ℂ) (σ p : Fin Ms → ℝ) (Z : Matrix (Fin Mr) (Fin Mr) ℂ)
    (hH : H = U * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * Vᴴ)
    (hV : Vᴴ * V = 1) (hp : ∀ j, 0 ≤ p j) :
    auxMatrixTarget C H (svdPrecoder V p) Z = auxTargetMatrix C U σ p Z := by
  rw [auxMatrixTarget_def, auxTargetMatrix_def,
    effectiveChannel_mul_svdPrecoder_outer H U V σ p hH hV hp]

/-- State tuple `(\mathbf{G}^k, \mathbf{Y}^k, \boldsymbol{\theta}^k,
\boldsymbol{\theta}^{k-1}, \mathbf{Z}^k)` maintained across iterations of Algorithm 1 (`ADMM-APG`).
Storing `prevPhase = \boldsymbol{\theta}^{k-1}` captures the two-step Nesterov momentum
extrapolation in Eq. (12). -/
@[ext]
structure AdmmApgIterate (Mr Mi Mt Ms : ℕ) where
  /-- Active transmit precoding matrix `\mathbf{G} \in \mathbb{C}^{M_t \times M_s}`. -/
  precoder : Matrix (Fin Mt) (Fin Ms) ℂ
  /-- Auxiliary positive-definite covariance matrix `\mathbf{Y} \in \mathbb{C}^{M_r \times M_r}`. -/
  auxCov : Matrix (Fin Mr) (Fin Mr) ℂ
  /-- Current IRS phase-shift vector `\boldsymbol{\theta}^k \in \mathbb{C}^{M_i}`. -/
  phase : Fin Mi → ℂ
  /-- Previous IRS phase-shift vector `\boldsymbol{\theta}^{k-1} \in \mathbb{C}^{M_i}`. -/
  prevPhase : Fin Mi → ℂ
  /-- Scaled ADMM dual matrix `\mathbf{Z} \in \mathbb{C}^{M_r \times M_r}`. -/
  dualCov : Matrix (Fin Mr) (Fin Mr) ℂ

/-- Feasibility invariant for iterates of Algorithm 1:
1. `\|\mathbf{G}\|_F^2 = M_s` (`IsTransmitPowerFeasible`),
2. `\mathbf{Y} \succ \mathbf{0}` (`Matrix.PosDef`),
3. `|\theta^k_n| = 1` for all `n` (`IsUnitModulusPhase`),
4. `|\theta^{k-1}_n| = 1` for all `n` (`IsUnitModulusPhase`),
5. `\mathbf{Z}^{\mathrm{H}} = \mathbf{Z}` (`Matrix.IsHermitian`). -/
def IsFeasibleAdmmApgIterate {Mr Mi Mt Ms : ℕ} (s : AdmmApgIterate Mr Mi Mt Ms) : Prop :=
  IsTransmitPowerFeasible s.precoder ∧
    s.auxCov.PosDef ∧
    IsUnitModulusPhase s.phase ∧
    IsUnitModulusPhase s.prevPhase ∧
    s.dualCov.IsHermitian

/-- Expanded equivalence for `IsFeasibleAdmmApgIterate`. -/
@[simp, grind =]
theorem isFeasibleAdmmApgIterate_iff {Mr Mi Mt Ms : ℕ} (s : AdmmApgIterate Mr Mi Mt Ms) :
    IsFeasibleAdmmApgIterate s ↔
      IsTransmitPowerFeasible s.precoder ∧
        s.auxCov.PosDef ∧
        IsUnitModulusPhase s.phase ∧
        IsUnitModulusPhase s.prevPhase ∧
        s.dualCov.IsHermitian :=
  Iff.rfl

/-- Single iteration of Algorithm 1 (`ADMM-APG`) at 0-based loop index `k : ℕ` (corresponding to
loop counter `k + 1 \in \{1, \dots, K_{\max}\}` in Algorithm 1 with momentum step
`t_{k+1} = \mathrm{apgStepSize}(k + 1)`):
1. Update `\mathbf{G}^{k+1}` via truncated-SVD water-filling Eq. (7);
2. Update `\mathbf{Y}^{k+1}` via closed-form EVD-quadratic Eq. (10);
3. Update `\boldsymbol{\theta}^{k+1}` via APG step Eqs. (12)--(15);
4. Update `\mathbf{Z}^{k+1}` via scaled dual ascent Eq. (5d) using
   `\mathbf{H}(\boldsymbol{\theta}^{k+1})`. -/
def admmApgStep {Mr Mi Mt Ms : ℕ} (P σnSq ρ τ : ℝ)
    (hP : 0 < P) (hσn : 0 < σnSq) (hMs : 0 < Ms) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (φ0 : Fin Mi → ℝ)
    (k : ℕ) (s : AdmmApgIterate Mr Mi Mt Ms) (hs : s.dualCov.IsHermitian) :
    AdmmApgIterate Mr Mi Mt Ms :=
  let C : ℝ := snrFactor P σnSq Ms
  let HCurr : Matrix (Fin Mr) (Fin Mt) ℂ := effectiveChannel H1 Hm H2 s.phase
  let GNext : Matrix (Fin Mt) (Fin Ms) ℂ :=
    fixedPhaseOptimalPrecoder hMs hP hσn HCurr hMr hMt
  let YNext : Matrix (Fin Mr) (Fin Mr) ℂ :=
    auxClosedFormOfHermitian ρ (isHermitian_auxMatrixTarget C HCurr GNext hs)
  let θNext : Fin Mi → ℂ :=
    apgPhaseUpdate C H1 Hm H2 GNext YNext s.dualCov τ (apgStepSize (k + 1)) φ0
      s.phase s.prevPhase
  let ZNext : Matrix (Fin Mr) (Fin Mr) ℂ :=
    admmDualUpdate C (effectiveChannel H1 Hm H2 θNext) GNext YNext s.dualCov
  ⟨GNext, YNext, θNext, s.phase, ZNext⟩

@[simp]
theorem admmApgStep_precoder {Mr Mi Mt Ms : ℕ} (P σnSq ρ τ : ℝ) (hP : 0 < P) (hσn : 0 < σnSq)
    (hMs : 0 < Ms) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (φ0 : Fin Mi → ℝ)
    (k : ℕ) (s : AdmmApgIterate Mr Mi Mt Ms) (hs : s.dualCov.IsHermitian) :
    (admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs).precoder =
      fixedPhaseOptimalPrecoder hMs hP hσn (effectiveChannel H1 Hm H2 s.phase) hMr hMt := rfl

@[simp]
theorem admmApgStep_auxCov {Mr Mi Mt Ms : ℕ} (P σnSq ρ τ : ℝ) (hP : 0 < P) (hσn : 0 < σnSq)
    (hMs : 0 < Ms) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (φ0 : Fin Mi → ℝ)
    (k : ℕ) (s : AdmmApgIterate Mr Mi Mt Ms) (hs : s.dualCov.IsHermitian) :
    (admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs).auxCov =
      auxClosedFormOfHermitian ρ
        (isHermitian_auxMatrixTarget (snrFactor P σnSq Ms) (effectiveChannel H1 Hm H2 s.phase)
          (fixedPhaseOptimalPrecoder hMs hP hσn (effectiveChannel H1 Hm H2 s.phase) hMr hMt)
          hs) := rfl

@[simp]
theorem admmApgStep_phase {Mr Mi Mt Ms : ℕ} (P σnSq ρ τ : ℝ) (hP : 0 < P) (hσn : 0 < σnSq)
    (hMs : 0 < Ms) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (φ0 : Fin Mi → ℝ)
    (k : ℕ) (s : AdmmApgIterate Mr Mi Mt Ms) (hs : s.dualCov.IsHermitian) :
    (admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs).phase =
      apgPhaseUpdate (snrFactor P σnSq Ms) H1 Hm H2
        (admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs).precoder
        (admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs).auxCov
        s.dualCov τ (apgStepSize (k + 1)) φ0 s.phase s.prevPhase := rfl

@[simp]
theorem admmApgStep_prevPhase {Mr Mi Mt Ms : ℕ} (P σnSq ρ τ : ℝ) (hP : 0 < P) (hσn : 0 < σnSq)
    (hMs : 0 < Ms) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (φ0 : Fin Mi → ℝ)
    (k : ℕ) (s : AdmmApgIterate Mr Mi Mt Ms) (hs : s.dualCov.IsHermitian) :
    (admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs).prevPhase = s.phase := rfl

@[simp]
theorem admmApgStep_dualCov {Mr Mi Mt Ms : ℕ} (P σnSq ρ τ : ℝ) (hP : 0 < P) (hσn : 0 < σnSq)
    (hMs : 0 < Ms) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (φ0 : Fin Mi → ℝ)
    (k : ℕ) (s : AdmmApgIterate Mr Mi Mt Ms) (hs : s.dualCov.IsHermitian) :
    (admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs).dualCov =
      admmDualUpdate (snrFactor P σnSq Ms)
        (effectiveChannel H1 Hm H2
          (admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs).phase)
        (admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs).precoder
        (admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs).auxCov
        s.dualCov := rfl

/-- Single step of Algorithm 1 preserves `IsFeasibleAdmmApgIterate`. -/
theorem isFeasibleAdmmApgIterate_admmApgStep {Mr Mi Mt Ms : ℕ} {P σnSq ρ τ : ℝ}
    (hP : 0 < P) (hσn : 0 < σnSq) (hρ : 0 < ρ) (hMs : 0 < Ms) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (φ0 : Fin Mi → ℝ) (k : ℕ)
    (s : AdmmApgIterate Mr Mi Mt Ms) (hs : IsFeasibleAdmmApgIterate s) :
    IsFeasibleAdmmApgIterate
      (admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k s hs.2.2.2.2) := by
  rw [isFeasibleAdmmApgIterate_iff, admmApgStep_precoder, admmApgStep_auxCov,
    admmApgStep_phase, admmApgStep_prevPhase, admmApgStep_dualCov]
  set C := snrFactor P σnSq Ms
  set HCurr := effectiveChannel H1 Hm H2 s.phase
  set GNext := fixedPhaseOptimalPrecoder hMs hP hσn HCurr hMr hMt
  set hQ := isHermitian_auxMatrixTarget C HCurr GNext hs.2.2.2.2
  set YNext := auxClosedFormOfHermitian ρ hQ
  set θNext :=
    apgPhaseUpdate C H1 Hm H2 GNext YNext s.dualCov τ (apgStepSize (k + 1)) φ0 s.phase s.prevPhase
  exact ⟨isTransmitPowerFeasible_fixedPhaseOptimalPrecoder hMs hP hσn HCurr hMr hMt,
    posDef_auxClosedFormOfHermitian hρ hQ,
    isUnitModulusPhase_apgPhaseUpdate C H1 Hm H2 GNext YNext s.dualCov τ (apgStepSize (k + 1)) φ0
      s.phase s.prevPhase,
    hs.2.2.1,
    isHermitian_admmDualUpdate C (effectiveChannel H1 Hm H2 θNext) GNext
      (posDef_auxClosedFormOfHermitian hρ hQ).isHermitian hs.2.2.2.2⟩

/-- Auxiliary dependent trajectory returning each Algorithm 1 iterate paired with its feasibility
proof. -/
def admmApgRunAux {Mr Mi Mt Ms : ℕ} (P σnSq ρ τ : ℝ) (hP : 0 < P) (hσn : 0 < σnSq) (hρ : 0 < ρ)
    (hMs : 0 < Ms) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (φ0 : Fin Mi → ℝ)
    (s0 : AdmmApgIterate Mr Mi Mt Ms) (hs0 : IsFeasibleAdmmApgIterate s0) :
    ℕ → { s : AdmmApgIterate Mr Mi Mt Ms // IsFeasibleAdmmApgIterate s }
  | 0 => ⟨s0, hs0⟩
  | k + 1 =>
      let prev := admmApgRunAux P σnSq ρ τ hP hσn hρ hMs hMr hMt H1 Hm H2 φ0 s0 hs0 k
      ⟨admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k prev.1 prev.2.2.2.2.2,
        isFeasibleAdmmApgIterate_admmApgStep hP hσn hρ hMs hMr hMt H1 Hm H2 φ0 k prev.1 prev.2⟩

/-- Full `K`-step trajectory of Algorithm 1 (`ADMM-APG`) starting from a feasible initial state
`s0`. -/
def admmApgRun {Mr Mi Mt Ms : ℕ} (P σnSq ρ τ : ℝ) (hP : 0 < P) (hσn : 0 < σnSq) (hρ : 0 < ρ)
    (hMs : 0 < Ms) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (φ0 : Fin Mi → ℝ)
    (s0 : AdmmApgIterate Mr Mi Mt Ms) (hs0 : IsFeasibleAdmmApgIterate s0) (k : ℕ) :
    AdmmApgIterate Mr Mi Mt Ms :=
  (admmApgRunAux P σnSq ρ τ hP hσn hρ hMs hMr hMt H1 Hm H2 φ0 s0 hs0 k).1

/-- Every iterate along the Algorithm 1 trajectory remains feasible across all
`k \in \mathbb{N}`. -/
theorem isFeasibleAdmmApgIterate_admmApgRun {Mr Mi Mt Ms : ℕ} (P σnSq ρ τ : ℝ)
    (hP : 0 < P) (hσn : 0 < σnSq) (hρ : 0 < ρ) (hMs : 0 < Ms) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (φ0 : Fin Mi → ℝ)
    (s0 : AdmmApgIterate Mr Mi Mt Ms) (hs0 : IsFeasibleAdmmApgIterate s0) (k : ℕ) :
    IsFeasibleAdmmApgIterate
      (admmApgRun P σnSq ρ τ hP hσn hρ hMs hMr hMt H1 Hm H2 φ0 s0 hs0 k) :=
  (admmApgRunAux P σnSq ρ τ hP hσn hρ hMs hMr hMt H1 Hm H2 φ0 s0 hs0 k).2

@[simp]
theorem admmApgRun_zero {Mr Mi Mt Ms : ℕ} (P σnSq ρ τ : ℝ) (hP : 0 < P) (hσn : 0 < σnSq)
    (hρ : 0 < ρ) (hMs : 0 < Ms) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (φ0 : Fin Mi → ℝ)
    (s0 : AdmmApgIterate Mr Mi Mt Ms) (hs0 : IsFeasibleAdmmApgIterate s0) :
    admmApgRun P σnSq ρ τ hP hσn hρ hMs hMr hMt H1 Hm H2 φ0 s0 hs0 0 = s0 := rfl

@[simp]
theorem admmApgRun_succ {Mr Mi Mt Ms : ℕ} (P σnSq ρ τ : ℝ) (hP : 0 < P) (hσn : 0 < σnSq)
    (hρ : 0 < ρ) (hMs : 0 < Ms) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt)
    (H1 : Matrix (Fin Mr) (Fin Mi) ℂ) (Hm : Matrix (Fin Mi) (Fin Mt) ℂ)
    (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (φ0 : Fin Mi → ℝ)
    (s0 : AdmmApgIterate Mr Mi Mt Ms) (hs0 : IsFeasibleAdmmApgIterate s0) (k : ℕ) :
    admmApgRun P σnSq ρ τ hP hσn hρ hMs hMr hMt H1 Hm H2 φ0 s0 hs0 (k + 1) =
      admmApgStep P σnSq ρ τ hP hσn hMs hMr hMt H1 Hm H2 φ0 k
        (admmApgRun P σnSq ρ τ hP hσn hρ hMs hMr hMt H1 Hm H2 φ0 s0 hs0 k)
        (isFeasibleAdmmApgIterate_admmApgRun P σnSq ρ τ hP hσn hρ hMs hMr hMt
          H1 Hm H2 φ0 s0 hs0 k).2.2.2.2 := rfl

/-- Default-parameter Algorithm 1 trajectory using `\rho = 1` and `\tau = 0.001 = 1 / 1000`
specified in Step 1 of Algorithm 1 (`SE.tex`). -/
def admmApgDefaultRun {Mr Mi Mt Ms : ℕ} (P σnSq : ℝ) (hP : 0 < P) (hσn : 0 < σnSq)
    (hMs : 0 < Ms) (hMr : Ms ≤ Mr) (hMt : Ms ≤ Mt) (H1 : Matrix (Fin Mr) (Fin Mi) ℂ)
    (Hm : Matrix (Fin Mi) (Fin Mt) ℂ) (H2 : Matrix (Fin Mr) (Fin Mt) ℂ) (φ0 : Fin Mi → ℝ)
    (s0 : AdmmApgIterate Mr Mi Mt Ms) (hs0 : IsFeasibleAdmmApgIterate s0) :
    ℕ → AdmmApgIterate Mr Mi Mt Ms :=
  admmApgRun P σnSq 1 (1 / 1000) hP hσn zero_lt_one hMs hMr hMt H1 Hm H2 φ0 s0 hs0

end Papers.arxiv_2510_26279
