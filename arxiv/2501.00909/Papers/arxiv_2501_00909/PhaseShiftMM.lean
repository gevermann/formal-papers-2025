module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongnan Xia, Cunhua Pan, Hong Ren, Zhiyuan
   Yu, Yasheng Jin, Jiangzhou Wang, "RIS-Aided Integrated Sensing and Communication Systems
   under Dual-polarized Channels", arXiv:2501.00909 (v1), https://arxiv.org/abs/2501.00909.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00909.Defs
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.Basic
public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.Quadratic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Matrix.Order

/-!
# Dual-Polarized RIS Phase-Shift Optimization via Majorization-Minimization

Trace expansion, quadratic-vectorization analysis and repair, majorization bound (Lemma 1),
closed-form phase update, and monotonic descent guarantees for the dual-polarized (DP) RIS
phase-shift subproblem.

## Main declarations

* `phaseRawObj`, `phaseCoeffF_k`, `phaseCoeffF`, `phaseCoeffC`, `phaseCoeffMkH`, `phaseCoeffNkH`,
  `phaseCoeffP`, `phaseConstTerm`: expanded trace-form coefficients and exact reduction
  (`phaseRawObj_eq_trace_form`), with positive-semidefiniteness (`phaseCoeffF_posSemidef`,
  `phaseCoeffC_posSemidef`).
* `phaseVecXi`, `trace_dpRisMatrix_mul_eq`, `re_trace_linear_phase_eq`: vectorization of the
  linear trace term `tr(Φ P)`.
* `literalXi`, `literalXi_counterexample`: disproof of Hermiticity and of the quadratic trace
  identity under the literal block-Hadamard formula at lines 520–528 (label `eq:46`).
* `repairedXi`, `repairedXi_eq_submatrix_hadamard`, `repairedXi_isHermitian`,
  `repairedXi_posSemidef`, `trace_mul_dpRisMatrix_eq_repairedXi`, `phaseObj`, `phaseObj_eq`:
  repaired quadratic matrix `Ξ` and exact equivalence of the phase-shift objective.
* `lemma1_majorization_gen`, `lemma1_majorization`, `mmDirectionVec`, `mmPhaseUpdate`,
  `isUnitModulus_mmPhaseUpdate`, `mmSurrogate_maximizer`, `phaseMmSurrogate`,
  `isMajorizerOn_phaseMmSurrogate_univ`, `isMajorizerOn_phaseMmSurrogate`,
  `mmPhaseUpdate_descent`, `mmPhaseUpdate_descent_maxEigenvalue`, `phaseRawObj_mmPhaseUpdate_le`:
  quadratic majorization via `Optimization.IsMajorizerOn`, closed-form unit-modulus update
  `e^{i arg(q)}`, and MM monotonic descent.

## Source correspondence

* `isac_polarization.tex` (`arXiv:2501.00909v1`), Section IV-B, lines 449–574 (labels
  `eq:40`–`eq:47`, `barphi`, `lemmaphi`, `asasdcjig`, `dcsd`), Lemma 1.

## Formalization notes

* Label `eq:44` (line 492, `N_kᴴ = G N_k W_k U_kᴴ H_{ru,k}`) contains typos `N_k` for `F_k` and
  `H_{ru,k}` for `H_{r,k}`; formalized as `phaseCoeffNkH`. (Line 465 / `eq:41` also omits `ᴴ` on
  the second `Φ`, and line 488 writes `k = i` for `i = 1` in the constant sum.)
* Label `eq:46` (lines 520–528) defines `Ξ_{i,j} = F_{j₂,i₁} ⊙ C_{i₂,j₁}` (`literalXi`), which is
  generally non-Hermitian and violates `tr(F Φ C Φᴴ) = φᴴ Ξ φ` even for diagonal PSD `F, C`
  (`literalXi_counterexample`). The repaired formula is `F_{i₁,j₁} ⊙ C_{j₂,i₂}ᵀ` (`repairedXi`).
* Lemma 1 (line 558, label `lemmaphi`) writes `φᴴ Υ₁ φ` on the left-hand side instead of
  `φᴴ Ξ φ`.
* Section IV-A writes `U_k ∈ ℂ^{2 × 1}`, whereas the `2 × 2` MSE and phase-shift trace
  expressions require `U_k ∈ ℂ^{2 × 2}`.
-/

public section

namespace Papers.arxiv_2501_00909

open Complex Matrix
open scoped Matrix ComplexOrder

section PhaseObjectiveExpansion

/-- Real part of the DP phase-shift optimization objective (label `eq:40a`, lines 455–457) for
fixed `{F_k, U_k, W_k}` and effective channels `H_k = H_{d,k} + H_{r,k} Φ G`. -/
noncomputable def phaseRawObj {K N_t L : ℕ}
    (H_d : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (H_r : Fin K → Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ)
    (Φ : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ) : ℝ :=
  (∑ k, (-(W k * (U k)ᴴ * effectiveChannel (H_d k) (H_r k) Φ G * F k).trace +
    (W k * (U k)ᴴ * effectiveChannel (H_d k) (H_r k) Φ G *
      (∑ i, F i * (F i)ᴴ) * (effectiveChannel (H_d k) (H_r k) Φ G)ᴴ * U k).trace -
    (W k * (F k)ᴴ * (effectiveChannel (H_d k) (H_r k) Φ G)ᴴ * U k).trace)).re

theorem phaseRawObj_def {K N_t L : ℕ}
    (H_d : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (H_r : Fin K → Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ)
    (Φ : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ) :
    phaseRawObj H_d H_r G F U W Φ =
      (∑ k, (-(W k * (U k)ᴴ * effectiveChannel (H_d k) (H_r k) Φ G * F k).trace +
        (W k * (U k)ᴴ * effectiveChannel (H_d k) (H_r k) Φ G *
          (∑ i, F i * (F i)ᴴ) * (effectiveChannel (H_d k) (H_r k) Φ G)ᴴ * U k).trace -
        (W k * (F k)ᴴ * (effectiveChannel (H_d k) (H_r k) Φ G)ᴴ * U k).trace)).re := by rfl

/-- Per-user quadratic coefficient matrix `F_k = H_{r,k}ᴴ U_k W_k U_kᴴ H_{r,k}`. -/
noncomputable def phaseCoeffF_k {L : ℕ}
    (H_r_k : Matrix (Fin 2) (Fin 2 × Fin L) ℂ) (U_k W_k : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ :=
  H_r_kᴴ * U_k * W_k * U_kᴴ * H_r_k

theorem phaseCoeffF_k_def {L : ℕ}
    (H_r_k : Matrix (Fin 2) (Fin 2 × Fin L) ℂ) (U_k W_k : Matrix (Fin 2) (Fin 2) ℂ) :
    phaseCoeffF_k H_r_k U_k W_k = H_r_kᴴ * U_k * W_k * U_kᴴ * H_r_k := by rfl

/-- Summed quadratic coefficient matrix `F = ∑_k H_{r,k}ᴴ U_k W_k U_kᴴ H_{r,k}`
(label `eq:45`, line 505). -/
noncomputable def phaseCoeffF {K L : ℕ}
    (H_r : Fin K → Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ :=
  ∑ k, phaseCoeffF_k (H_r k) (U k) (W k)

theorem phaseCoeffF_def {K L : ℕ}
    (H_r : Fin K → Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) :
    phaseCoeffF H_r U W = ∑ k, phaseCoeffF_k (H_r k) (U k) (W k) := by rfl

/-- Channel-transmit quadratic coefficient `C = G (∑_i F_i F_iᴴ) Gᴴ` (line 477, `eq:45`). -/
noncomputable def phaseCoeffC {K N_t L : ℕ}
    (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ :=
  G * (∑ i, F i * (F i)ᴴ) * Gᴴ

theorem phaseCoeffC_def {K N_t L : ℕ} (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) :
    phaseCoeffC G F = G * (∑ i, F i * (F i)ᴴ) * Gᴴ := by rfl

/-- Linear cross-term matrix `M_kᴴ = G (∑_i F_i F_iᴴ) H_{d,k}ᴴ U_k W_k U_kᴴ H_{r,k}`. -/
noncomputable def phaseCoeffMkH {K N_t L : ℕ}
    (H_d : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (H_r : Fin K → Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) (k : Fin K) :
    Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ :=
  G * (∑ i, F i * (F i)ᴴ) * (H_d k)ᴴ * U k * W k * (U k)ᴴ * H_r k

theorem phaseCoeffMkH_def {K N_t L : ℕ}
    (H_d : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (H_r : Fin K → Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) (k : Fin K) :
    phaseCoeffMkH H_d H_r G F U W k =
      G * (∑ i, F i * (F i)ᴴ) * (H_d k)ᴴ * U k * W k * (U k)ᴴ * H_r k := by rfl

/-- Repaired linear matrix `N_kᴴ = G F_k W_k U_kᴴ H_{r,k}`
(correcting typos at line 492, label `eq:44`). -/
noncomputable def phaseCoeffNkH {K N_t L : ℕ}
    (H_r : Fin K → Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) (k : Fin K) :
    Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ :=
  G * F k * W k * (U k)ᴴ * H_r k

theorem phaseCoeffNkH_def {K N_t L : ℕ}
    (H_r : Fin K → Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) (k : Fin K) :
    phaseCoeffNkH H_r G F U W k = G * F k * W k * (U k)ᴴ * H_r k := by rfl

/-- Aggregated linear trace coefficient `P = ∑_k (M_kᴴ - N_kᴴ)` (label `eq:45`, line 505). -/
noncomputable def phaseCoeffP {K N_t L : ℕ}
    (H_d : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (H_r : Fin K → Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ :=
  ∑ k, (phaseCoeffMkH H_d H_r G F U W k - phaseCoeffNkH H_r G F U W k)

theorem phaseCoeffP_def {K N_t L : ℕ}
    (H_d : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (H_r : Fin K → Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) :
    phaseCoeffP H_d H_r G F U W =
      ∑ k, (phaseCoeffMkH H_d H_r G F U W k - phaseCoeffNkH H_r G F U W k) := by rfl

/-- Constant trace terms independent of `Φ` in the expansion of `eq:40a` (lines 486–498). -/
noncomputable def phaseConstTerm {K N_t : ℕ}
    (H_d : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑ k, ((W k * (U k)ᴴ * H_d k * (∑ i, F i * (F i)ᴴ) * (H_d k)ᴴ * U k).trace -
    (W k * (U k)ᴴ * H_d k * F k).trace - (W k * (F k)ᴴ * (H_d k)ᴴ * U k).trace)

theorem phaseConstTerm_def {K N_t : ℕ}
    (H_d : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) :
    phaseConstTerm H_d F U W =
      ∑ k, ((W k * (U k)ᴴ * H_d k * (∑ i, F i * (F i)ᴴ) * (H_d k)ᴴ * U k).trace -
        (W k * (U k)ᴴ * H_d k * F k).trace - (W k * (F k)ᴴ * (H_d k)ᴴ * U k).trace) := by rfl

private theorem phaseCoeffF_k_factor {L : ℕ}
    (H_r_k : Matrix (Fin 2) (Fin 2 × Fin L) ℂ) (U_k W_k : Matrix (Fin 2) (Fin 2) ℂ) :
    phaseCoeffF_k H_r_k U_k W_k = (U_kᴴ * H_r_k)ᴴ * W_k * (U_kᴴ * H_r_k) := by
  rw [phaseCoeffF_k_def]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem phaseCoeffF_k_isHermitian {L : ℕ}
    (H_r_k : Matrix (Fin 2) (Fin 2 × Fin L) ℂ) (U_k : Matrix (Fin 2) (Fin 2) ℂ)
    {W_k : Matrix (Fin 2) (Fin 2) ℂ} (hW : W_k.IsHermitian) :
    (phaseCoeffF_k H_r_k U_k W_k).IsHermitian := by
  rw [phaseCoeffF_k_factor]; exact Matrix.isHermitian_conjTranspose_mul_mul (U_kᴴ * H_r_k) hW

theorem phaseCoeffF_isHermitian {K L : ℕ}
    (H_r : Fin K → Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) (hW : ∀ k, (W k).IsHermitian) :
    (phaseCoeffF H_r U W).IsHermitian := by
  rw [phaseCoeffF_def, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (phaseCoeffF_k_isHermitian (H_r k) (U k) (hW k)).eq

theorem phaseCoeffF_k_posSemidef {L : ℕ}
    (H_r_k : Matrix (Fin 2) (Fin 2 × Fin L) ℂ) (U_k : Matrix (Fin 2) (Fin 2) ℂ)
    {W_k : Matrix (Fin 2) (Fin 2) ℂ} (hW : W_k.PosSemidef) :
    (phaseCoeffF_k H_r_k U_k W_k).PosSemidef := by
  rw [phaseCoeffF_k_factor]; exact hW.conjTranspose_mul_mul_same (U_kᴴ * H_r_k)

/-- `phaseCoeffF` is positive semidefinite whenever each weight matrix `W_k` is PSD. -/
theorem phaseCoeffF_posSemidef {K L : ℕ}
    (H_r : Fin K → Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) (hW : ∀ k, (W k).PosSemidef) :
    (phaseCoeffF H_r U W).PosSemidef := by
  rw [phaseCoeffF_def]
  exact Matrix.posSemidef_sum Finset.univ fun k _ ↦ phaseCoeffF_k_posSemidef (H_r k) (U k) (hW k)

/-- `phaseCoeffC = G (∑_i F_i F_iᴴ) Gᴴ` is positive semidefinite. -/
theorem phaseCoeffC_posSemidef {K N_t L : ℕ}
    (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) : (phaseCoeffC G F).PosSemidef := by
  rw [phaseCoeffC_def]
  exact (Matrix.posSemidef_sum Finset.univ fun i _ ↦
    Matrix.posSemidef_self_mul_conjTranspose (F i)).mul_mul_conjTranspose_same G

theorem phaseCoeffC_isHermitian {K N_t L : ℕ}
    (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ) : (phaseCoeffC G F).IsHermitian :=
  (phaseCoeffC_posSemidef G F).isHermitian

/-- Exact complex trace identity underlying `eq:45` (line 502) when each `W_k` is Hermitian. -/
theorem trace_phaseRawObj_eq {K N_t L : ℕ}
    (H_d : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (H_r : Fin K → Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ k, (W k).IsHermitian) (Φ : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ) :
    (∑ k, (-(W k * (U k)ᴴ * effectiveChannel (H_d k) (H_r k) Φ G * F k).trace +
      (W k * (U k)ᴴ * effectiveChannel (H_d k) (H_r k) Φ G *
        (∑ i, F i * (F i)ᴴ) * (effectiveChannel (H_d k) (H_r k) Φ G)ᴴ * U k).trace -
      (W k * (F k)ᴴ * (effectiveChannel (H_d k) (H_r k) Φ G)ᴴ * U k).trace)) =
      (phaseCoeffF H_r U W * Φ * phaseCoeffC G F * Φᴴ).trace +
        (Φ * phaseCoeffP H_d H_r G F U W).trace +
        ((phaseCoeffP H_d H_r G F U W)ᴴ * Φᴴ).trace + phaseConstTerm H_d F U W := by
  have hS : (∑ i, F i * (F i)ᴴ)ᴴ = ∑ i, F i * (F i)ᴴ :=
    (Matrix.posSemidef_sum Finset.univ fun i _ ↦
      Matrix.posSemidef_self_mul_conjTranspose (F i)).isHermitian.eq
  have hper : ∀ k : Fin K,
      -(W k * (U k)ᴴ * effectiveChannel (H_d k) (H_r k) Φ G * F k).trace +
        (W k * (U k)ᴴ * effectiveChannel (H_d k) (H_r k) Φ G * (∑ i, F i * (F i)ᴴ) *
          (effectiveChannel (H_d k) (H_r k) Φ G)ᴴ * U k).trace -
        (W k * (F k)ᴴ * (effectiveChannel (H_d k) (H_r k) Φ G)ᴴ * U k).trace =
        (phaseCoeffF_k (H_r k) (U k) (W k) * Φ * phaseCoeffC G F * Φᴴ).trace +
          ((Φ * phaseCoeffMkH H_d H_r G F U W k).trace -
            (Φ * phaseCoeffNkH H_r G F U W k).trace) +
          (((phaseCoeffMkH H_d H_r G F U W k)ᴴ * Φᴴ).trace -
            ((phaseCoeffNkH H_r G F U W k)ᴴ * Φᴴ).trace) +
          ((W k * (U k)ᴴ * H_d k * (∑ i, F i * (F i)ᴴ) * (H_d k)ᴴ * U k).trace -
            (W k * (U k)ᴴ * H_d k * F k).trace -
            (W k * (F k)ᴴ * (H_d k)ᴴ * U k).trace) := by
    intro k; rw [effectiveChannel_def]
    have ht1 : (W k * (U k)ᴴ * (H_r k * Φ * G) * F k).trace =
        (Φ * phaseCoeffNkH H_r G F U W k).trace := by
      rw [phaseCoeffNkH_def]
      simpa only [Matrix.mul_assoc] using
        Matrix.trace_mul_comm (W k * (U k)ᴴ * H_r k) (Φ * G * F k)
    have ht3 : (W k * (F k)ᴴ * (H_r k * Φ * G)ᴴ * U k).trace =
        ((phaseCoeffNkH H_r G F U W k)ᴴ * Φᴴ).trace := by
      rw [phaseCoeffNkH_def]
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (hW k).eq,
        Matrix.mul_assoc] using Matrix.trace_mul_comm (W k * (F k)ᴴ * Gᴴ * Φᴴ) ((H_r k)ᴴ * U k)
    have ht2_rr : (W k * (U k)ᴴ * (H_r k * Φ * G) * (∑ i, F i * (F i)ᴴ) *
          (H_r k * Φ * G)ᴴ * U k).trace =
        (phaseCoeffF_k (H_r k) (U k) (W k) * Φ * phaseCoeffC G F * Φᴴ).trace := by
      rw [phaseCoeffF_k_def, phaseCoeffC_def]
      simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using Matrix.trace_mul_comm
        (W k * (U k)ᴴ * H_r k * Φ * G * (∑ i, F i * (F i)ᴴ) * Gᴴ * Φᴴ) ((H_r k)ᴴ * U k)
    have ht2_rd : (W k * (U k)ᴴ * (H_r k * Φ * G) * (∑ i, F i * (F i)ᴴ) *
          (H_d k)ᴴ * U k).trace = (Φ * phaseCoeffMkH H_d H_r G F U W k).trace := by
      rw [phaseCoeffMkH_def]
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (W k * (U k)ᴴ * H_r k)
        (Φ * G * (∑ i, F i * (F i)ᴴ) * (H_d k)ᴴ * U k)
    have ht2_dr : (W k * (U k)ᴴ * H_d k * (∑ i, F i * (F i)ᴴ) *
          (H_r k * Φ * G)ᴴ * U k).trace = ((phaseCoeffMkH H_d H_r G F U W k)ᴴ * Φᴴ).trace := by
      rw [phaseCoeffMkH_def]
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (hW k).eq, hS,
        Matrix.mul_assoc] using Matrix.trace_mul_comm
        (W k * (U k)ᴴ * H_d k * (∑ i, F i * (F i)ᴴ) * Gᴴ * Φᴴ) ((H_r k)ᴴ * U k)
    simp only [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add,
      ht1, ht3, ht2_rr, ht2_rd, ht2_dr]
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hper k]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, phaseCoeffF_def, phaseCoeffP_def,
    phaseConstTerm_def, Finset.sum_mul, Matrix.mul_sum, Matrix.conjTranspose_sum, Matrix.trace_sum,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_sub, Matrix.trace_sub,
    Finset.sum_sub_distrib]

/-- Expansion of the DP phase-shift optimization objective into quadratic, linear, and constant
trace terms (label `eq:45`, line 502). -/
theorem phaseRawObj_eq_trace_form {K N_t L : ℕ}
    (H_d : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (H_r : Fin K → Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ k, (W k).IsHermitian) (Φ : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ) :
    phaseRawObj H_d H_r G F U W Φ =
      ((phaseCoeffF H_r U W * Φ * phaseCoeffC G F * Φᴴ).trace +
        (Φ * phaseCoeffP H_d H_r G F U W).trace +
        ((phaseCoeffP H_d H_r G F U W)ᴴ * Φᴴ).trace + phaseConstTerm H_d F U W).re := by
  rw [phaseRawObj_def, trace_phaseRawObj_eq H_d H_r G F U W hW Φ]

end PhaseObjectiveExpansion

section LinearTraceAndXi

/-- Aggregated linear vector `ξ = [p_{00}; p_{10}; p_{01}; p_{11}]` formed from the diagonal
entries of the conjugated blocks `P_{qp}ᴴ` (label `eq:47`, lines 540–544). -/
def phaseVecXi {L : ℕ} (P : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ) :
    (Fin 2 × Fin 2) × Fin L → ℂ :=
  fun ((p, q), l) ↦ (dpBlockOfMatrix P q p)ᴴ l l

theorem phaseVecXi_def {L : ℕ} (P : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ) :
    phaseVecXi P = fun ((p, q), l) ↦ (dpBlockOfMatrix P q p)ᴴ l l := by rfl

@[simp]
theorem phaseVecXi_apply {L : ℕ} (P : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ)
    (p q : Fin 2) (l : Fin L) : phaseVecXi P ((p, q), l) = star (P (q, l) (p, l)) := by
  rw [phaseVecXi_def]; simp only [Matrix.conjTranspose_apply, dpBlockOfMatrix_apply]

/-- Linear trace identity `tr(Φ P) = ξᴴ φ` (label `eq:47`, line 543). -/
theorem trace_dpRisMatrix_mul_eq {L : ℕ}
    (φ : (Fin 2 × Fin 2) × Fin L → ℂ) (P : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ) :
    (dpRisMatrix φ * P).trace = dotProduct (star (phaseVecXi P)) φ := by
  rw [Matrix.trace, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, dpRisMatrix_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.star_apply,
    phaseVecXi_apply, star_star]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- Real part identity `Re(tr(Φ P) + tr(Pᴴ Φᴴ)) = 2 Re(φᴴ ξ)`. -/
theorem re_trace_linear_phase_eq {L : ℕ}
    (φ : (Fin 2 × Fin 2) × Fin L → ℂ) (P : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ) :
    ((dpRisMatrix φ * P).trace + (Pᴴ * (dpRisMatrix φ)ᴴ).trace).re =
      2 * (dotProduct (star φ) (phaseVecXi P)).re := by
  have hconj : (Pᴴ * (dpRisMatrix φ)ᴴ).trace = star (dpRisMatrix φ * P).trace := by
    rw [← Matrix.trace_conjTranspose (dpRisMatrix φ * P), Matrix.conjTranspose_mul]
  have hdot : star (dotProduct (star (phaseVecXi P)) φ) = dotProduct (star φ) (phaseVecXi P) := by
    simp only [dotProduct, star_sum, star_mul, star_star, Pi.star_apply]
  rw [hconj, trace_dpRisMatrix_mul_eq, Complex.add_re, Complex.star_def, Complex.conj_re,
    ← hdot, Complex.star_def, Complex.conj_re]
  ring

/-- Literal block-Hadamard matrix `Ξ` printed at lines 521–523 (`eq:46`):
`Ξ_{i,j} = F_{j₂,i₁} ⊙ C_{i₂,j₁}`. -/
def literalXi {L : ℕ} (F C : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ) :
    Matrix ((Fin 2 × Fin 2) × Fin L) ((Fin 2 × Fin 2) × Fin L) ℂ :=
  Matrix.of fun ((i₁, i₂), l₁) ((j₁, j₂), l₂) ↦ F (j₂, l₁) (i₁, l₂) * C (i₂, l₁) (j₁, l₂)

theorem literalXi_def {L : ℕ} (F C : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ) :
    literalXi F C = Matrix.of fun ((i₁, i₂), l₁) ((j₁, j₂), l₂) ↦
      F (j₂, l₁) (i₁, l₂) * C (i₂, l₁) (j₁, l₂) := by rfl

@[simp]
theorem literalXi_apply {L : ℕ} (F C : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ)
    (i₁ i₂ j₁ j₂ : Fin 2) (l₁ l₂ : Fin L) :
    literalXi F C ((i₁, i₂), l₁) ((j₁, j₂), l₂) =
      F (j₂, l₁) (i₁, l₂) * C (i₂, l₁) (j₁, l₂) := by rfl

/-- Counterexample for literal `eq:46` (lines 520–528): even for diagonal PSD matrices `F, C` at
`L = 1` and a real unit-modulus vector `φ`, `literalXi F C` fails Hermiticity and fails
`tr(F Φ C Φᴴ) = φᴴ Ξ φ`. -/
theorem literalXi_counterexample :
    ∃ (F C : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) (φ : (Fin 2 × Fin 2) × Fin 1 → ℂ),
      F.PosSemidef ∧ C.PosSemidef ∧ IsUnitModulus φ ∧ ¬ (literalXi F C).IsHermitian ∧
        (F * dpRisMatrix φ * C * (dpRisMatrix φ)ᴴ).trace ≠
          dotProduct (star φ) (literalXi F C *ᵥ φ) := by
  let F : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
    Matrix.diagonal fun (p, _) ↦ if p = 0 then (1 : ℂ) else 0
  let C : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ :=
    Matrix.diagonal fun (p, _) ↦ if p = 1 then (1 : ℂ) else 0
  let φ : (Fin 2 × Fin 2) × Fin 1 → ℂ := fun ((p, q), _) ↦ if p = 0 ∧ q = 1 then (-1 : ℂ) else 1
  refine ⟨F, C, φ, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.posSemidef_diagonal_iff.mpr fun ⟨p, _⟩ ↦ by fin_cases p <;> simp
  · exact Matrix.posSemidef_diagonal_iff.mpr fun ⟨p, _⟩ ↦ by fin_cases p <;> simp
  · rw [isUnitModulus_iff]; rintro ⟨⟨p, q⟩, l⟩; dsimp [φ]; split_ifs <;> simp
  · intro hHerm
    have hentry := congrArg (fun M : Matrix _ _ ℂ ↦ M ((0, 1), 0) ((1, 0), 0)) hHerm.eq
    simp [F, C, literalXi_apply] at hentry
  · have hlhs : (F * dpRisMatrix φ * C * (dpRisMatrix φ)ᴴ).trace = 1 := by
      simp [F, C, φ, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        dpRisMatrix_apply]
    have hrhs : dotProduct (star φ) (literalXi F C *ᵥ φ) = -1 := by
      simp [F, C, φ, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        literalXi_apply]
    rw [hlhs, hrhs]; norm_num

/-- Repaired block-Hadamard matrix `Ξ_{(i₁,i₂),(j₁,j₂)} = F_{i₁,j₁} ⊙ C_{j₂,i₂}ᵀ`
for `eq:46` (lines 520–528). -/
def repairedXi {L : ℕ} (F C : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ) :
    Matrix ((Fin 2 × Fin 2) × Fin L) ((Fin 2 × Fin 2) × Fin L) ℂ :=
  Matrix.of fun ((i₁, i₂), l₁) ((j₁, j₂), l₂) ↦ F (i₁, l₁) (j₁, l₂) * C (j₂, l₂) (i₂, l₁)

theorem repairedXi_def {L : ℕ} (F C : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ) :
    repairedXi F C = Matrix.of fun ((i₁, i₂), l₁) ((j₁, j₂), l₂) ↦
      F (i₁, l₁) (j₁, l₂) * C (j₂, l₂) (i₂, l₁) := by rfl

@[simp]
theorem repairedXi_apply {L : ℕ} (F C : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ)
    (i₁ i₂ j₁ j₂ : Fin 2) (l₁ l₂ : Fin L) :
    repairedXi F C ((i₁, i₂), l₁) ((j₁, j₂), l₂) =
      F (i₁, l₁) (j₁, l₂) * C (j₂, l₂) (i₂, l₁) := by rfl

/-- Decomposition of `repairedXi F C` as the Hadamard product of principal submatrices of `F` and
`Cᵀ`, proving Hermiticity and PSD preservation immediately by the Schur product theorem. -/
theorem repairedXi_eq_submatrix_hadamard {L : ℕ} (F C : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ) :
    repairedXi F C =
      (F.submatrix (fun ((p, _), l) ↦ (p, l)) (fun ((p, _), l) ↦ (p, l))) ⊙
        (Cᵀ.submatrix (fun ((_, q), l) ↦ (q, l)) (fun ((_, q), l) ↦ (q, l))) := by
  ext ⟨⟨i₁, i₂⟩, l₁⟩ ⟨⟨j₁, j₂⟩, l₂⟩; simp [repairedXi_apply]

theorem repairedXi_isHermitian {L : ℕ} {F C : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ}
    (hF : F.IsHermitian) (hC : C.IsHermitian) : (repairedXi F C).IsHermitian := by
  rw [repairedXi_eq_submatrix_hadamard]; exact (hF.submatrix _).hadamard (hC.transpose.submatrix _)

theorem repairedXi_posSemidef {L : ℕ} {F C : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ}
    (hF : F.PosSemidef) (hC : C.PosSemidef) : (repairedXi F C).PosSemidef := by
  rw [repairedXi_eq_submatrix_hadamard]; exact (hF.submatrix _).hadamard (hC.transpose.submatrix _)

/-- Repaired quadratic trace identity `tr(F Φ C Φᴴ) = φᴴ Ξ_rep φ` (label `eq:46`, line 526). -/
theorem trace_mul_dpRisMatrix_eq_repairedXi {L : ℕ}
    (F C : Matrix (Fin 2 × Fin L) (Fin 2 × Fin L) ℂ) (φ : (Fin 2 × Fin 2) × Fin L → ℂ) :
    (F * dpRisMatrix φ * C * (dpRisMatrix φ)ᴴ).trace =
      dotProduct (star φ) (repairedXi F C *ᵥ φ) := by
  have hL : ∀ i₁ j₂ l₁ l₂, (F * dpRisMatrix φ) (i₁, l₁) (j₂, l₂) =
      ∑ j₁, F (i₁, l₁) (j₁, l₂) * φ ((j₁, j₂), l₂) := fun i₁ j₂ l₁ l₂ ↦ by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, dpRisMatrix_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hR : ∀ j₂ i₁ l₂ l₁, (C * (dpRisMatrix φ)ᴴ) (j₂, l₂) (i₁, l₁) =
      ∑ i₂, C (j₂, l₂) (i₂, l₁) * star (φ ((i₁, i₂), l₁)) := fun j₂ i₁ l₂ l₁ ↦ by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      dpRisMatrix_apply, apply_ite star, star_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [Matrix.mul_assoc (F * dpRisMatrix φ) C (dpRisMatrix φ)ᴴ, Matrix.trace, dotProduct,
    Fintype.sum_prod_type]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, hL, hR,
    Matrix.mulVec, dotProduct, Pi.star_apply, repairedXi_apply]
  simp only [Finset.mul_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Reformulated phase-shift objective `f(φ) = Re(φᴴ Ξ φ + 2 φᴴ ξ)`
(label `barphi_ob`, line 549). -/
noncomputable def phaseObj {L : ℕ}
    (Ξ : Matrix ((Fin 2 × Fin 2) × Fin L) ((Fin 2 × Fin 2) × Fin L) ℂ)
    (ξ φ : (Fin 2 × Fin 2) × Fin L → ℂ) : ℝ :=
  (dotProduct (star φ) (Ξ *ᵥ φ) + 2 * dotProduct (star φ) ξ).re

theorem phaseObj_def {L : ℕ}
    (Ξ : Matrix ((Fin 2 × Fin 2) × Fin L) ((Fin 2 × Fin 2) × Fin L) ℂ)
    (ξ φ : (Fin 2 × Fin 2) × Fin L → ℂ) :
    phaseObj Ξ ξ φ = (dotProduct (star φ) (Ξ *ᵥ φ) + 2 * dotProduct (star φ) ξ).re := by rfl

/-- Exact equivalence between `phaseRawObj ... (dpRisMatrix φ)` and the vectorized quadratic
objective `phaseObj` plus the `Φ`-independent constant term (`eq:45`–`barphi_ob`, lines 501–550). -/
theorem phaseObj_eq {K N_t L : ℕ}
    (H_d : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (H_r : Fin K → Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ)
    (hW : ∀ k, (W k).IsHermitian) (φ : (Fin 2 × Fin 2) × Fin L → ℂ) :
    phaseRawObj H_d H_r G F U W (dpRisMatrix φ) =
      phaseObj (repairedXi (phaseCoeffF H_r U W) (phaseCoeffC G F))
        (phaseVecXi (phaseCoeffP H_d H_r G F U W)) φ + (phaseConstTerm H_d F U W).re := by
  rw [phaseRawObj_eq_trace_form H_d H_r G F U W hW (dpRisMatrix φ), phaseObj_def]
  have hquad := trace_mul_dpRisMatrix_eq_repairedXi (phaseCoeffF H_r U W) (phaseCoeffC G F) φ
  have hlin := re_trace_linear_phase_eq φ (phaseCoeffP H_d H_r G F U W)
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero] at hlin ⊢
  rw [hquad]; linarith

end LinearTraceAndXi

section MajorizationMinimization

/-- General quadratic majorization bound (Lemma 1, label `lemmaphi`, line 558): if
`lam • 1 - Ξ` is PSD, then
`Re(φᴴ Ξ φ) ≤ Re(φᴴ (lam • 1) φ) - 2 Re(φᴴ (lam • 1 - Ξ) φ_t) + Re(φ_tᴴ (lam • 1 - Ξ) φ_t)`. -/
theorem lemma1_majorization_gen {m : Type*} [Fintype m] [DecidableEq m]
    {Ξ : Matrix m m ℂ} {lam : ℝ}
    (hLam : ((lam : ℂ) • (1 : Matrix m m ℂ) - Ξ).PosSemidef) (φ φ_t : m → ℂ) :
    (dotProduct (star φ) (Ξ *ᵥ φ)).re ≤
      (dotProduct (star φ) (((lam : ℂ) • (1 : Matrix m m ℂ)) *ᵥ φ)).re -
        2 * (dotProduct (star φ) (((lam : ℂ) • (1 : Matrix m m ℂ) - Ξ) *ᵥ φ_t)).re +
        (dotProduct (star φ_t) (((lam : ℂ) • (1 : Matrix m m ℂ) - Ξ) *ᵥ φ_t)).re := by
  let A : Matrix m m ℂ := (lam : ℂ) • (1 : Matrix m m ℂ) - Ξ
  have hnonneg : 0 ≤ (star (φ - φ_t) ⬝ᵥ (A *ᵥ (φ - φ_t))).re :=
    hLam.re_dotProduct_nonneg (φ - φ_t)
  have hcross : (star φ_t ⬝ᵥ (A *ᵥ φ)).re = (star φ ⬝ᵥ (A *ᵥ φ_t)).re := by
    have hconj : star (star φ ⬝ᵥ (A *ᵥ φ_t)) = star φ_t ⬝ᵥ (A *ᵥ φ) := by
      rw [star_dotProduct, star_star, star_mulVec, dotProduct_mulVec, hLam.isHermitian.eq]
    rw [← hconj, Complex.star_def, Complex.conj_re]
  have hre : (star (φ - φ_t) ⬝ᵥ (A *ᵥ (φ - φ_t))).re =
      (star φ ⬝ᵥ (A *ᵥ φ)).re - 2 * (star φ ⬝ᵥ (A *ᵥ φ_t)).re +
        (star φ_t ⬝ᵥ (A *ᵥ φ_t)).re := by
    have hexp : star (φ - φ_t) ⬝ᵥ (A *ᵥ (φ - φ_t)) =
        star φ ⬝ᵥ (A *ᵥ φ) - star φ ⬝ᵥ (A *ᵥ φ_t) - star φ_t ⬝ᵥ (A *ᵥ φ) +
          star φ_t ⬝ᵥ (A *ᵥ φ_t) := by
      simp only [star_sub, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]; ring
    rw [hexp]; simp only [Complex.add_re, Complex.sub_re, hcross]; ring
  have hsplit : (star φ ⬝ᵥ (A *ᵥ φ)).re =
      (star φ ⬝ᵥ (((lam : ℂ) • (1 : Matrix m m ℂ)) *ᵥ φ)).re - (star φ ⬝ᵥ (Ξ *ᵥ φ)).re := by
    simp only [A, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  linarith

/-- For any Hermitian matrix `Ξ` on a nonempty finite type, `λ_max(Ξ) • 1 - Ξ` is PSD. -/
theorem maxEigenvalue_smul_one_sub_posSemidef {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {Ξ : Matrix m m ℂ} (hΞ : Ξ.IsHermitian) :
    ((hΞ.maxEigenvalue : ℂ) • (1 : Matrix m m ℂ) - Ξ).PosSemidef := by
  let U : Matrix m m ℂ := (hΞ.eigenvectorUnitary : Matrix m m ℂ)
  let D : Matrix m m ℂ := Matrix.diagonal fun i ↦ ((hΞ.maxEigenvalue - hΞ.eigenvalues i : ℝ) : ℂ)
  have hD : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦
    Complex.nonneg_iff.mpr ⟨by simp [sub_nonneg.mpr (hΞ.eigenvalues_le_maxEigenvalue i)], rfl⟩
  have hU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hΞ.eigenvectorUnitary
  have hspec : Ξ = U * Matrix.diagonal (RCLike.ofReal ∘ hΞ.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hΞ.spectral_theorem
  have hEq : (hΞ.maxEigenvalue : ℂ) • (1 : Matrix m m ℂ) - Ξ = U * D * Uᴴ := by
    have hdiag : ((hΞ.maxEigenvalue : ℂ) • (1 : Matrix m m ℂ) -
        Matrix.diagonal (RCLike.ofReal ∘ hΞ.eigenvalues)) = D := by
      ext i j; by_cases hij : i = j <;> simp [D, hij]
    calc (hΞ.maxEigenvalue : ℂ) • (1 : Matrix m m ℂ) - Ξ
        = U * ((hΞ.maxEigenvalue : ℂ) • (1 : Matrix m m ℂ)) * Uᴴ -
            U * Matrix.diagonal (RCLike.ofReal ∘ hΞ.eigenvalues) * Uᴴ := by
          rw [← hspec, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
      _ = U * D * Uᴴ := by rw [← hdiag, Matrix.mul_sub, Matrix.sub_mul]
  rw [hEq]; exact hD.mul_mul_conjTranspose_same U

/-- **Lemma 1** (label `lemmaphi`, lines 555–562): quadratic majorization with
`X = λ_max(Ξ) I`. -/
theorem lemma1_majorization {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {Ξ : Matrix m m ℂ} (hΞ : Ξ.IsHermitian) (φ φ_t : m → ℂ) :
    (dotProduct (star φ) (Ξ *ᵥ φ)).re ≤
      (dotProduct (star φ) (((hΞ.maxEigenvalue : ℂ) • (1 : Matrix m m ℂ)) *ᵥ φ)).re -
        2 * (dotProduct (star φ)
          (((hΞ.maxEigenvalue : ℂ) • (1 : Matrix m m ℂ) - Ξ) *ᵥ φ_t)).re +
        (dotProduct (star φ_t)
          (((hΞ.maxEigenvalue : ℂ) • (1 : Matrix m m ℂ) - Ξ) *ᵥ φ_t)).re :=
  lemma1_majorization_gen (maxEigenvalue_smul_one_sub_posSemidef hΞ) φ φ_t

/-- MM linear direction vector `q^{[t]} = (lam I - Ξ) φ^{[t]} - ξ` (line 570). -/
noncomputable def mmDirectionVec {L : ℕ}
    (Ξ : Matrix ((Fin 2 × Fin 2) × Fin L) ((Fin 2 × Fin 2) × Fin L) ℂ)
    (lam : ℝ) (φ_t ξ : (Fin 2 × Fin 2) × Fin L → ℂ) : (Fin 2 × Fin 2) × Fin L → ℂ :=
  ((lam : ℂ) • (1 : Matrix _ _ ℂ) - Ξ) *ᵥ φ_t - ξ

theorem mmDirectionVec_def {L : ℕ}
    (Ξ : Matrix ((Fin 2 × Fin 2) × Fin L) ((Fin 2 × Fin 2) × Fin L) ℂ)
    (lam : ℝ) (φ_t ξ : (Fin 2 × Fin 2) × Fin L → ℂ) :
    mmDirectionVec Ξ lam φ_t ξ = ((lam : ℂ) • (1 : Matrix _ _ ℂ) - Ξ) *ᵥ φ_t - ξ := by rfl

/-- Closed-form unit-modulus MM phase-shift update `φ^{[t+1]} = e^{i arg(q^{[t]})}`
(label `dcsd`, line 572). -/
noncomputable def mmPhaseUpdate {L : ℕ} (q : (Fin 2 × Fin 2) × Fin L → ℂ) :
    (Fin 2 × Fin 2) × Fin L → ℂ :=
  fun j ↦ Complex.exp (Complex.I * (Complex.arg (q j) : ℂ))

theorem mmPhaseUpdate_def {L : ℕ} (q : (Fin 2 × Fin 2) × Fin L → ℂ) :
    mmPhaseUpdate q = fun j ↦ Complex.exp (Complex.I * (Complex.arg (q j) : ℂ)) := by rfl

@[simp]
theorem mmPhaseUpdate_apply {L : ℕ} (q : (Fin 2 × Fin 2) × Fin L → ℂ)
    (j : (Fin 2 × Fin 2) × Fin L) :
    mmPhaseUpdate q j = Complex.exp (Complex.I * (Complex.arg (q j) : ℂ)) := by rfl

/-- Feasibility of the closed-form update `mmPhaseUpdate q` under `IsUnitModulus`
(label `P1_d`, line 387), including degenerate zero coordinates `q j = 0`. -/
theorem isUnitModulus_mmPhaseUpdate {L : ℕ} (q : (Fin 2 × Fin 2) × Fin L → ℂ) :
    IsUnitModulus (mmPhaseUpdate q) := by
  rw [isUnitModulus_iff]; intro j; rw [mmPhaseUpdate_apply, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (Complex.arg (q j))

/-- Exact value `Re((mmPhaseUpdate q)ᴴ q) = ∑ j, ‖q j‖`. -/
theorem re_dotProduct_mmPhaseUpdate_eq {L : ℕ} (q : (Fin 2 × Fin 2) × Fin L → ℂ) :
    (dotProduct (star (mmPhaseUpdate q)) q).re = ∑ j, ‖q j‖ := by
  have hterm : ∀ j, star (mmPhaseUpdate q j) * q j = (‖q j‖ : ℂ) := fun j ↦ by
    have hq := Complex.norm_mul_exp_arg_mul_I (q j)
    rw [mmPhaseUpdate_apply, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    conv_lhs => rhs; rw [← hq]
    rw [mul_left_comm, ← Complex.exp_add, show -Complex.I * (Complex.arg (q j) : ℂ) +
      (Complex.arg (q j) : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, mul_one]
  simp only [dotProduct, Pi.star_apply, hterm, Complex.re_sum, Complex.ofReal_re]

/-- Optimality of `mmPhaseUpdate q` for problem `asasdcjig` (lines 564–569):
`Re(φᴴ q) ≤ Re((mmPhaseUpdate q)ᴴ q)` for every unit-modulus `φ`. -/
theorem mmSurrogate_maximizer {L : ℕ} (q : (Fin 2 × Fin 2) × Fin L → ℂ)
    {φ : (Fin 2 × Fin 2) × Fin L → ℂ} (hφ : IsUnitModulus φ) :
    (dotProduct (star φ) q).re ≤ (dotProduct (star (mmPhaseUpdate q)) q).re := by
  rw [re_dotProduct_mmPhaseUpdate_eq, dotProduct, Complex.re_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa [norm_mul, norm_star, (isUnitModulus_iff φ).mp hφ j] using
    Complex.re_le_norm (star (φ j) * q j)

/-- Majorizing quadratic surrogate for `phaseObj` at iterate `φ_t`
(labels `lemmaphi`–`asasdcjig`, lines 555–570). -/
noncomputable def phaseMmSurrogate {L : ℕ}
    (Ξ : Matrix ((Fin 2 × Fin 2) × Fin L) ((Fin 2 × Fin 2) × Fin L) ℂ)
    (lam : ℝ) (φ_t ξ φ : (Fin 2 × Fin 2) × Fin L → ℂ) : ℝ :=
  (dotProduct (star φ) (((lam : ℂ) • (1 : Matrix _ _ ℂ)) *ᵥ φ)).re -
    2 * (dotProduct (star φ) (mmDirectionVec Ξ lam φ_t ξ)).re +
    (dotProduct (star φ_t) (((lam : ℂ) • (1 : Matrix _ _ ℂ) - Ξ) *ᵥ φ_t)).re

theorem phaseMmSurrogate_def {L : ℕ}
    (Ξ : Matrix ((Fin 2 × Fin 2) × Fin L) ((Fin 2 × Fin 2) × Fin L) ℂ)
    (lam : ℝ) (φ_t ξ φ : (Fin 2 × Fin 2) × Fin L → ℂ) :
    phaseMmSurrogate Ξ lam φ_t ξ φ =
      (dotProduct (star φ) (((lam : ℂ) • (1 : Matrix _ _ ℂ)) *ᵥ φ)).re -
        2 * (dotProduct (star φ) (mmDirectionVec Ξ lam φ_t ξ)).re +
        (dotProduct (star φ_t) (((lam : ℂ) • (1 : Matrix _ _ ℂ) - Ξ) *ᵥ φ_t)).re := by rfl

private theorem re_dotProduct_smul_one_of_isUnitModulus {L : ℕ} (lam : ℝ)
    {φ : (Fin 2 × Fin 2) × Fin L → ℂ} (hφ : IsUnitModulus φ) :
    (dotProduct (star φ) (((lam : ℂ) • (1 : Matrix _ _ ℂ)) *ᵥ φ)).re =
      lam * (Fintype.card ((Fin 2 × Fin 2) × Fin L) : ℝ) := by
  have hterm : ∀ j, (star (φ j) * φ j).re = 1 := fun j ↦ by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      (isUnitModulus_iff φ).mp hφ j, one_pow]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, hterm, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

theorem phaseObj_le_phaseMmSurrogate {L : ℕ}
    {Ξ : Matrix ((Fin 2 × Fin 2) × Fin L) ((Fin 2 × Fin 2) × Fin L) ℂ}
    {lam : ℝ} (hLam : ((lam : ℂ) • (1 : Matrix _ _ ℂ) - Ξ).PosSemidef)
    (φ_t ξ φ : (Fin 2 × Fin 2) × Fin L → ℂ) :
    phaseObj Ξ ξ φ ≤ phaseMmSurrogate Ξ lam φ_t ξ φ := by
  rw [phaseObj_def, phaseMmSurrogate_def, mmDirectionVec_def]
  have hlem := lemma1_majorization_gen hLam φ φ_t
  simp only [dotProduct_sub, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero] at hlem ⊢
  linarith

theorem phaseMmSurrogate_self {L : ℕ}
    (Ξ : Matrix ((Fin 2 × Fin 2) × Fin L) ((Fin 2 × Fin 2) × Fin L) ℂ)
    (lam : ℝ) (φ_t ξ : (Fin 2 × Fin 2) × Fin L → ℂ) :
    phaseMmSurrogate Ξ lam φ_t ξ φ_t = phaseObj Ξ ξ φ_t := by
  rw [phaseMmSurrogate_def, phaseObj_def, mmDirectionVec_def]
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  ring

section
open PaperLib

theorem isMajorizerOn_phaseMmSurrogate_univ {L : ℕ}
    {Ξ : Matrix ((Fin 2 × Fin 2) × Fin L) ((Fin 2 × Fin 2) × Fin L) ℂ}
    {lam : ℝ} (hLam : ((lam : ℂ) • (1 : Matrix _ _ ℂ) - Ξ).PosSemidef)
    (ξ : (Fin 2 × Fin 2) × Fin L → ℂ) :
    Optimization.IsMajorizerOn (phaseObj Ξ ξ)
      (fun φ φ_t ↦ phaseMmSurrogate Ξ lam φ_t ξ φ) Set.univ := by
  rw [Optimization.isMajorizerOn_iff]
  intro φ_t _
  exact ⟨phaseMmSurrogate_self Ξ lam φ_t ξ, fun φ _ ↦ phaseObj_le_phaseMmSurrogate hLam φ_t ξ φ⟩

theorem isMajorizerOn_phaseMmSurrogate {L : ℕ}
    {Ξ : Matrix ((Fin 2 × Fin 2) × Fin L) ((Fin 2 × Fin 2) × Fin L) ℂ}
    {lam : ℝ} (hLam : ((lam : ℂ) • (1 : Matrix _ _ ℂ) - Ξ).PosSemidef)
    (ξ : (Fin 2 × Fin 2) × Fin L → ℂ) (s : Set ((Fin 2 × Fin 2) × Fin L → ℂ)) :
    Optimization.IsMajorizerOn (phaseObj Ξ ξ)
      (fun φ φ_t ↦ phaseMmSurrogate Ξ lam φ_t ξ φ) s := by
  rw [Optimization.isMajorizerOn_iff]
  intro φ_t _
  exact ⟨phaseMmSurrogate_self Ξ lam φ_t ξ, fun φ _ ↦ phaseObj_le_phaseMmSurrogate hLam φ_t ξ φ⟩

end

/-- Monotonic MM majorization chain and objective descent for any `lam` with `lam • 1 - Ξ ≥ 0`. -/
theorem mmPhaseUpdate_descent_chain {L : ℕ}
    {Ξ : Matrix ((Fin 2 × Fin 2) × Fin L) ((Fin 2 × Fin 2) × Fin L) ℂ}
    {lam : ℝ} (hLam : ((lam : ℂ) • (1 : Matrix _ _ ℂ) - Ξ).PosSemidef)
    (ξ : (Fin 2 × Fin 2) × Fin L → ℂ)
    {φ_t : (Fin 2 × Fin 2) × Fin L → ℂ} (hφ_t : IsUnitModulus φ_t) :
    let φ_next := mmPhaseUpdate (mmDirectionVec Ξ lam φ_t ξ)
    IsUnitModulus φ_next ∧ phaseObj Ξ ξ φ_next ≤ phaseMmSurrogate Ξ lam φ_t ξ φ_next ∧
      phaseMmSurrogate Ξ lam φ_t ξ φ_next ≤ phaseMmSurrogate Ξ lam φ_t ξ φ_t ∧
      phaseMmSurrogate Ξ lam φ_t ξ φ_t = phaseObj Ξ ξ φ_t := by
  dsimp only
  set q := mmDirectionVec Ξ lam φ_t ξ
  set φ_next := mmPhaseUpdate q
  have hnext : IsUnitModulus φ_next := isUnitModulus_mmPhaseUpdate q
  have hsur : phaseMmSurrogate Ξ lam φ_t ξ φ_next ≤ phaseMmSurrogate Ξ lam φ_t ξ φ_t := by
    rw [phaseMmSurrogate_def, phaseMmSurrogate_def,
      re_dotProduct_smul_one_of_isUnitModulus lam hnext,
      re_dotProduct_smul_one_of_isUnitModulus lam hφ_t]
    have hmax : (dotProduct (star φ_t) q).re ≤ (dotProduct (star φ_next) q).re :=
      mmSurrogate_maximizer q hφ_t
    linarith
  exact ⟨hnext, phaseObj_le_phaseMmSurrogate hLam φ_t ξ φ_next, hsur,
    phaseMmSurrogate_self Ξ lam φ_t ξ⟩

/-- Monotonic MM descent `phaseObj Ξ ξ φ^{[t+1]} ≤ phaseObj Ξ ξ φ^{[t]}` for any `lam` with
`lam • 1 - Ξ` positive semidefinite. -/
theorem mmPhaseUpdate_descent {L : ℕ}
    {Ξ : Matrix ((Fin 2 × Fin 2) × Fin L) ((Fin 2 × Fin 2) × Fin L) ℂ}
    {lam : ℝ} (hLam : ((lam : ℂ) • (1 : Matrix _ _ ℂ) - Ξ).PosSemidef)
    (ξ : (Fin 2 × Fin 2) × Fin L → ℂ)
    {φ_t : (Fin 2 × Fin 2) × Fin L → ℂ} (hφ_t : IsUnitModulus φ_t) :
    phaseObj Ξ ξ (mmPhaseUpdate (mmDirectionVec Ξ lam φ_t ξ)) ≤ phaseObj Ξ ξ φ_t := by
  obtain ⟨_, h1, h2, h3⟩ := mmPhaseUpdate_descent_chain hLam ξ hφ_t
  exact (h1.trans h2).trans_eq h3

/-- Monotonic MM descent at the canonical step parameter `lam = λ_max(Ξ)` for `L ≠ 0`. -/
theorem mmPhaseUpdate_descent_maxEigenvalue {L : ℕ} [NeZero L]
    {Ξ : Matrix ((Fin 2 × Fin 2) × Fin L) ((Fin 2 × Fin 2) × Fin L) ℂ}
    (hΞ : Ξ.IsHermitian) (ξ : (Fin 2 × Fin 2) × Fin L → ℂ)
    {φ_t : (Fin 2 × Fin 2) × Fin L → ℂ} (hφ_t : IsUnitModulus φ_t) :
    let φ_next := mmPhaseUpdate (mmDirectionVec Ξ hΞ.maxEigenvalue φ_t ξ)
    IsUnitModulus φ_next ∧ phaseObj Ξ ξ φ_next ≤ phaseObj Ξ ξ φ_t :=
  ⟨isUnitModulus_mmPhaseUpdate _,
    mmPhaseUpdate_descent (maxEigenvalue_smul_one_sub_posSemidef hΞ) ξ hφ_t⟩

/-- End-to-end monotonic descent for the original DP phase-shift objective `phaseRawObj`
(label `eq:40a`, lines 455–457) under the closed-form MM update with `repairedXi`
and `λ_max(Ξ)`. -/
theorem phaseRawObj_mmPhaseUpdate_le {K N_t L : ℕ} [NeZero L]
    (H_d : Fin K → Matrix (Fin 2) (Fin 2 × Fin N_t) ℂ)
    (H_r : Fin K → Matrix (Fin 2) (Fin 2 × Fin L) ℂ)
    (G : Matrix (Fin 2 × Fin L) (Fin 2 × Fin N_t) ℂ)
    (F : Fin K → Matrix (Fin 2 × Fin N_t) (Fin 2) ℂ)
    (U W : Fin K → Matrix (Fin 2) (Fin 2) ℂ) (hW : ∀ k, (W k).IsHermitian)
    {φ_t : (Fin 2 × Fin 2) × Fin L → ℂ} (hφ_t : IsUnitModulus φ_t) :
    let Ξ := repairedXi (phaseCoeffF H_r U W) (phaseCoeffC G F)
    let ξ := phaseVecXi (phaseCoeffP H_d H_r G F U W)
    let hΞ := repairedXi_isHermitian (phaseCoeffF_isHermitian H_r U W hW)
      (phaseCoeffC_isHermitian G F)
    let φ_next := mmPhaseUpdate (mmDirectionVec Ξ hΞ.maxEigenvalue φ_t ξ)
    IsUnitModulus φ_next ∧
      phaseRawObj H_d H_r G F U W (dpRisMatrix φ_next) ≤
        phaseRawObj H_d H_r G F U W (dpRisMatrix φ_t) := by
  dsimp only
  have hΞ := repairedXi_isHermitian (phaseCoeffF_isHermitian H_r U W hW)
    (phaseCoeffC_isHermitian G F)
  refine ⟨isUnitModulus_mmPhaseUpdate _, ?_⟩
  rw [phaseObj_eq H_d H_r G F U W hW _, phaseObj_eq H_d H_r G F U W hW φ_t]
  exact add_le_add (mmPhaseUpdate_descent_maxEigenvalue hΞ _ hφ_t).2 le_rfl

end MajorizationMinimization

end Papers.arxiv_2501_00909
