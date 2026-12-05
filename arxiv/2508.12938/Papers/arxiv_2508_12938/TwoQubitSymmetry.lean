module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sawan Bhattacharyya, Turbasu Chatterjee,
   Pankaj Agrawal, Prasenjit Deb, "Modified security analysis of device-independent quantum key
   distribution with random key basis", arXiv:2508.12938 (v1), https://arxiv.org/abs/2508.12938.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12938.TwoQubitCHSH

/-!
# Relative-Entropy Pinching Objective `C*(S)` and Two-Qubit Quadrant Symmetries

This module formalizes the relative-entropy optimization objectives (`eqn18`, `eqn43`, `eqn87`,
and `eqn102`) and two-qubit quadrant symmetries of Bhattacharyya–Chatterjee–Agrawal–Deb
(`arXiv:2508.12938v1`).

1. **Entropy-production optimization (`eqn18`, `eqn43`, `eqn87`, `eqn102`)**: `relEntPinchingCost`,
   equivalence with the Stinespring purification objective, `cStar`, `cStarTwoQubitForAngles`,
   `cStarTwoQubit` (over `[0, π / 2]²`), and `cStarTwoQubitFull` (over `[0, π]²`).
2. **Quadrant symmetries (`eqn102` repaired)**: exact unitaries showing `φ_A ↦ π - φ_A` leaves
   `(Λ₀, Λ₁, CHSH)` invariant and `φ_B ↦ π - φ_B` swaps `Λ₀ ↔ Λ₁` while preserving `CHSH`,
   yielding `cStarTwoQubitFull 𝕜 lam S = min (cStarTwoQubit 𝕜 lam S) (cStarTwoQubit 𝕜 (1 - lam) S)`
   and exact equality on `[0, π]²` vs `[0, π / 2]²` at `lam = 1 / 2`.

## Main declarations

- `Papers.«arxiv-2508.12938».relEntPinchingCost`, `Papers.«arxiv-2508.12938».cStar`,
  `Papers.«arxiv-2508.12938».cStarTwoQubitForAngles`, `Papers.«arxiv-2508.12938».cStarTwoQubit`,
  `Papers.«arxiv-2508.12938».cStarTwoQubitFull`.
- `Papers.«arxiv-2508.12938».condEntropy_objective_eq_relEntPinchingCost`.
- `Papers.«arxiv-2508.12938».exists_unitary_alice_pi_sub`,
  `Papers.«arxiv-2508.12938».exists_unitary_bob_pi_sub`,
  `Papers.«arxiv-2508.12938».cStarTwoQubitFull_eq_min`,
  `Papers.«arxiv-2508.12938».cStarTwoQubitFull_two_inv`.

## Source correspondence

- Appendix Sections 1–3 (`eqn18`, `eqn43`, `eqn87`, `eqn102`): all declarations above.

## Formalization notes

Equation `eqn102` claims `[0, π]²` reduces to `[0, π / 2]²` for fixed `λ`, whereas `φ_B ↦ π - φ_B`
exchanges `Λ₀ ↔ Λ₁` (`λ ↔ 1 - λ`); `cStarTwoQubitFull_eq_min` proves the repaired identity
`cStarTwoQubitFull 𝕜 lam S = min (cStarTwoQubit 𝕜 lam S) (cStarTwoQubit 𝕜 (1 - lam) S)`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2508_12938

/-! ### 1. Main relative-entropy objectives and `C*(S)` optimization problems -/

section Objectives

/-- Relative-entropy pinching cost `λ D_bits(ρ ‖ Λ₀[ρ]) + (1 - λ) D_bits(ρ ‖ Λ₁[ρ])`
(`eqn43`). -/
def relEntPinchingCost {𝕜 dA dB : Type*} [RCLike 𝕜] [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (lam : ℝ) (P0 P1 : Fin 2 → Matrix dA dA 𝕜)
    (ρ : Matrix (dA × dB) (dA × dB) 𝕜) : ℝ :=
  lam * relativeEntropyBits ρ (pinchingChannel (bipartitePinchingProj (dB := dB) P0) ρ) +
    (1 - lam) * relativeEntropyBits ρ (pinchingChannel (bipartitePinchingProj (dB := dB) P1) ρ)

/-- General-dimension optimal uncertainty bound `C*(S)` (`eqn43`). -/
def cStar {𝕜 dA dB : Type*} [RCLike 𝕜] [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (lam : ℝ) (P0 P1 : Fin 2 → Matrix dA dA 𝕜)
    (CHSH : Matrix (dA × dB) (dA × dB) 𝕜) (S : ℝ) : ℝ :=
  sInf { relEntPinchingCost lam P0 P1 ρ |
    (ρ : Matrix (dA × dB) (dA × dB) 𝕜) (_ : ρ.IsDensityMatrix ∧ RCLike.re (ρ * CHSH).trace = S) }

/-- Single-angle `4 × 4` two-qubit optimization over density matrices `ρ` satisfying
`Re Tr(ρ CHSH(φ_A, φ_B)) = S` (`eqn87`). -/
def cStarTwoQubitForAngles (𝕜 : Type*) [RCLike 𝕜] (lam φA φB S : ℝ) : ℝ :=
  cStar lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0] ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA]
    (twoQubitCHSH 𝕜 φA φB) S

/-- Two-qubit optimization `C*_{C^{4×4}}(S)` over `(φ_A, φ_B) ∈ [0, π / 2]²` (`eqn102`). -/
def cStarTwoQubit (𝕜 : Type*) [RCLike 𝕜] (lam S : ℝ) : ℝ :=
  sInf { relEntPinchingCost lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
      ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ |
    (φA : ℝ) (φB : ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜)
    (_ : φA ∈ Set.Icc 0 (Real.pi / 2) ∧ φB ∈ Set.Icc 0 (Real.pi / 2) ∧
      ρ.IsDensityMatrix ∧ RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S) }

/-- Full-range two-qubit optimization over `(φ_A, φ_B) ∈ [0, π]²` directly produced by the
Jordan two-projector decomposition (`eqn87`). -/
def cStarTwoQubitFull (𝕜 : Type*) [RCLike 𝕜] (lam S : ℝ) : ℝ :=
  sInf { relEntPinchingCost lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
      ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ |
    (φA : ℝ) (φB : ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜)
    (_ : φA ∈ Set.Icc 0 Real.pi ∧ φB ∈ Set.Icc 0 Real.pi ∧
      ρ.IsDensityMatrix ∧ RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S) }

variable {𝕜 : Type*} [RCLike 𝕜]

theorem relEntPinchingCost_def {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (lam : ℝ) (P0 P1 : Fin 2 → Matrix dA dA 𝕜)
    (ρ : Matrix (dA × dB) (dA × dB) 𝕜) :
    relEntPinchingCost lam P0 P1 ρ =
      lam * relativeEntropyBits ρ (pinchingChannel (bipartitePinchingProj (dB := dB) P0) ρ) +
        (1 - lam) *
          relativeEntropyBits ρ (pinchingChannel (bipartitePinchingProj (dB := dB) P1) ρ) := by rfl

theorem cStar_def {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (lam : ℝ) (P0 P1 : Fin 2 → Matrix dA dA 𝕜)
    (CHSH : Matrix (dA × dB) (dA × dB) 𝕜) (S : ℝ) :
    cStar lam P0 P1 CHSH S =
      sInf { relEntPinchingCost lam P0 P1 ρ |
        (ρ : Matrix (dA × dB) (dA × dB) 𝕜)
        (_ : ρ.IsDensityMatrix ∧ RCLike.re (ρ * CHSH).trace = S) } := by rfl

theorem cStarTwoQubitForAngles_def (lam φA φB S : ℝ) :
    cStarTwoQubitForAngles 𝕜 lam φA φB S =
      cStar lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0] ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA]
        (twoQubitCHSH 𝕜 φA φB) S := by rfl

theorem cStarTwoQubit_def (lam S : ℝ) :
    cStarTwoQubit 𝕜 lam S =
      sInf { relEntPinchingCost lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
          ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ |
        (φA : ℝ) (φB : ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜)
        (_ : φA ∈ Set.Icc 0 (Real.pi / 2) ∧ φB ∈ Set.Icc 0 (Real.pi / 2) ∧
          ρ.IsDensityMatrix ∧ RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S) } := by rfl

theorem cStarTwoQubitFull_def (lam S : ℝ) :
    cStarTwoQubitFull 𝕜 lam S =
      sInf { relEntPinchingCost lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
          ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ |
        (φA : ℝ) (φB : ℝ) (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜)
        (_ : φA ∈ Set.Icc 0 Real.pi ∧ φB ∈ Set.Icc 0 Real.pi ∧
          ρ.IsDensityMatrix ∧ RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S) } := by rfl

theorem relEntPinchingCost_nonneg {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {P0 P1 : Fin 2 → Matrix dA dA 𝕜} (hP0 : IsBinaryProjMeas P0) (hP1 : IsBinaryProjMeas P1)
    {ρ : Matrix (dA × dB) (dA × dB) 𝕜} (hρ : ρ.PosSemidef) :
    0 ≤ relEntPinchingCost lam P0 P1 ρ := by
  have hterm (P : Fin 2 → Matrix dA dA 𝕜) (hP : IsBinaryProjMeas P) :
      0 ≤ relativeEntropyBits ρ (pinchingChannel (bipartitePinchingProj (dB := dB) P) ρ) := by
    rw [relativeEntropyBits_pinchingChannel_eq_sub
      (isHermitian_bipartitePinchingProj hP.isHermitian) (mul_bipartitePinchingProj hP.orth)
      (sum_bipartitePinchingProj hP.sum_eq_one) hρ, sub_nonneg]
    exact vonNeumannEntropyBits_le_pinchingChannel
      (isHermitian_bipartitePinchingProj hP.isHermitian) (mul_bipartitePinchingProj hP.orth)
      (sum_bipartitePinchingProj hP.sum_eq_one) hρ
  exact add_nonneg (mul_nonneg h0 (hterm P0 hP0)) (mul_nonneg (sub_nonneg.mpr h1) (hterm P1 hP1))

/-- Equivalence between the purified conditional-entropy objective (`eqn18`) and the bipartite
relative-entropy pinching objective (`eqn43`). -/
theorem condEntropy_objective_eq_relEntPinchingCost {dA dB dE : Type*} [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Fintype dE] [DecidableEq dE]
    (lam : ℝ) {P0 P1 : Fin 2 → Matrix dA dA 𝕜} (hP0 : IsBinaryProjMeas P0)
    (hP1 : IsBinaryProjMeas P1) (ψ : Matrix (dA × dB) dE 𝕜) :
    lam *
        condEntropyRightGivenLeftBits (pureBipartiteState (coherentMeasMat P0 ψ)).partialTraceLeft +
      (1 - lam) *
        condEntropyRightGivenLeftBits (pureBipartiteState (coherentMeasMat P1 ψ)).partialTraceLeft =
      relEntPinchingCost lam P0 P1 (ψ * ψᴴ) := by
  rw [condEntropyBits_coherentMeas_eq_relativeEntropyBits hP0.isHermitian hP0.orth hP0.sum_eq_one ψ,
    condEntropyBits_coherentMeas_eq_relativeEntropyBits hP1.isHermitian hP1.orth hP1.sum_eq_one ψ,
    relEntPinchingCost_def]

theorem cStar_nonneg {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {P0 P1 : Fin 2 → Matrix dA dA 𝕜}
    (hP0 : IsBinaryProjMeas P0) (hP1 : IsBinaryProjMeas P1)
    (CHSH : Matrix (dA × dB) (dA × dB) 𝕜) (S : ℝ) :
    0 ≤ cStar lam P0 P1 CHSH S := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨ρ, ⟨hρ, _⟩, rfl⟩
  exact relEntPinchingCost_nonneg h0 h1 hP0 hP1 hρ.posSemidef

theorem cStarTwoQubit_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (S : ℝ) :
    0 ≤ cStarTwoQubit 𝕜 lam S := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨φA, φB, ρ, ⟨_, _, hρ, _⟩, rfl⟩
  exact relEntPinchingCost_nonneg h0 h1 (isBinaryProjMeas_angleProj 0)
    (isBinaryProjMeas_angleProj φA) hρ.posSemidef

theorem cStarTwoQubitFull_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (S : ℝ) :
    0 ≤ cStarTwoQubitFull 𝕜 lam S := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨φA, φB, ρ, ⟨_, _, hρ, _⟩, rfl⟩
  exact relEntPinchingCost_nonneg h0 h1 (isBinaryProjMeas_angleProj 0)
    (isBinaryProjMeas_angleProj φA) hρ.posSemidef

theorem cStarTwoQubit_le_relEntPinchingCost {lam φA φB S : ℝ}
    (hA : φA ∈ Set.Icc 0 (Real.pi / 2)) (hB : φB ∈ Set.Icc 0 (Real.pi / 2))
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜} (hρ : ρ.IsDensityMatrix)
    (hS : RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    cStarTwoQubit 𝕜 lam S ≤ relEntPinchingCost lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
      ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ :=
  csInf_le ⟨0, fun _ ⟨_, _, _, ⟨_, _, hρ', _⟩, h⟩ ↦ h ▸ relEntPinchingCost_nonneg h0 h1
    (isBinaryProjMeas_angleProj 0) (isBinaryProjMeas_angleProj _) hρ'.posSemidef⟩
    ⟨φA, φB, ρ, ⟨hA, hB, hρ, hS⟩, rfl⟩

theorem cStarTwoQubitFull_le_relEntPinchingCost {lam φA φB S : ℝ}
    (hA : φA ∈ Set.Icc 0 Real.pi) (hB : φB ∈ Set.Icc 0 Real.pi)
    {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜} (hρ : ρ.IsDensityMatrix)
    (hS : RCLike.re (ρ * twoQubitCHSH 𝕜 φA φB).trace = S) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    cStarTwoQubitFull 𝕜 lam S ≤ relEntPinchingCost lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
      ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ :=
  csInf_le ⟨0, fun _ ⟨_, _, _, ⟨_, _, hρ', _⟩, h⟩ ↦ h ▸ relEntPinchingCost_nonneg h0 h1
    (isBinaryProjMeas_angleProj 0) (isBinaryProjMeas_angleProj _) hρ'.posSemidef⟩
    ⟨φA, φB, ρ, ⟨hA, hB, hρ, hS⟩, rfl⟩

end Objectives

/-! ### 2. Exact symmetries on `[0, π]²` and reduction to `[0, π / 2]²` -/

section QuadrantSymmetry

private def qubitSwapX (𝕜 : Type*) [RCLike 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma isHermitian_qubitSwapX : (qubitSwapX 𝕜).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, qubitSwapX]

private lemma qubitSwapX_mul_self : qubitSwapX 𝕜 * qubitSwapX 𝕜 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, qubitSwapX]

private lemma qubitSwapX_conj_angleProj (θ : ℝ) :
    qubitSwapX 𝕜 * angleProj 𝕜 θ * qubitSwapX 𝕜 = angleProj 𝕜 (Real.pi - θ) := by
  have hc : Real.cos ((Real.pi - θ) / 2) = Real.sin (θ / 2) := by
    rw [show (Real.pi - θ) / 2 = Real.pi / 2 - θ / 2 by ring, Real.cos_pi_div_two_sub]
  have hs : Real.sin ((Real.pi - θ) / 2) = Real.cos (θ / 2) := by
    rw [show (Real.pi - θ) / 2 = Real.pi / 2 - θ / 2 by ring, Real.sin_pi_div_two_sub]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, qubitSwapX, angleProj_apply_00, angleProj_apply_01,
      angleProj_apply_10, angleProj_apply_11, hc, hs, mul_comm]

private lemma qubitSwapX_conj_angleObs_zero :
    qubitSwapX 𝕜 * angleObs 𝕜 0 * qubitSwapX 𝕜 = -angleObs 𝕜 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, qubitSwapX, angleObs_eq_cos_sin]

private lemma qubitSwapX_conj_angleObs (θ : ℝ) :
    qubitSwapX 𝕜 * angleObs 𝕜 θ * qubitSwapX 𝕜 = angleObs 𝕜 (Real.pi - θ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, qubitSwapX, angleObs_eq_cos_sin,
      Real.cos_pi_sub, Real.sin_pi_sub]

private lemma angleObs_pi : angleObs 𝕜 Real.pi = -angleObs 𝕜 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [angleObs_eq_cos_sin]

private lemma angleObs_conj_angleProj (β α : ℝ) :
    angleObs 𝕜 β * angleProj 𝕜 α * angleObs 𝕜 β = angleProj 𝕜 (2 * β - α) := by
  have hsub : (2 * β - α) / 2 = β - α / 2 := by ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, angleObs_eq_cos_sin,
      angleProj_apply_00, angleProj_apply_01, angleProj_apply_10, angleProj_apply_11,
      Matrix.of_apply] <;>
    norm_cast <;> rw [hsub]
  · rw [Real.cos_sub]; ring
  · rw [Real.cos_sub, Real.sin_sub]; ring
  · rw [Real.cos_sub, Real.sin_sub]; ring
  · rw [Real.sin_sub]; ring

private lemma angleObs_conj_angleObs (β α : ℝ) :
    angleObs 𝕜 β * angleObs 𝕜 α * angleObs 𝕜 β = angleObs 𝕜 (2 * β - α) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, angleObs_eq_cos_sin,
      Matrix.of_apply] <;>
    norm_cast
  · rw [Real.cos_sub, Real.cos_two_mul', Real.sin_two_mul]; ring
  · rw [Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul']; ring
  · rw [Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul']; ring
  · rw [Real.cos_sub, Real.cos_two_mul', Real.sin_two_mul]; ring

private lemma kron_conj_mul {U V A : Matrix (Fin 2) (Fin 2) 𝕜} (hV : V * V = 1) :
    (U ⊗ₖ V) * (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)) * (U ⊗ₖ V) =
      (U * A * U) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hV]

private lemma kron_conj_sub_one {U V A : Matrix (Fin 2) (Fin 2) 𝕜}
    (hU : U * U = 1) (hV : V * V = 1) :
    (U ⊗ₖ V) * ((1 - A) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜)) * (U ⊗ₖ V) =
      (1 - U * A * U) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hV,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU]

private lemma pinchingChannel_unitary_conj_bipartite {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] (P : Fin 2 → Matrix dA dA 𝕜)
    (U : Matrix.unitaryGroup (dA × dB) 𝕜) (Q : Fin 2 → Matrix dA dA 𝕜)
    (hQ : ∀ i, (U : Matrix (dA × dB) (dA × dB) 𝕜)ᴴ *
      bipartitePinchingProj (dB := dB) P i * (U : Matrix (dA × dB) (dA × dB) 𝕜) =
      bipartitePinchingProj (dB := dB) Q i)
    (ρ : Matrix (dA × dB) (dA × dB) 𝕜) :
    pinchingChannel (bipartitePinchingProj (dB := dB) P)
        ((U : Matrix (dA × dB) (dA × dB) 𝕜) * ρ * (U : Matrix (dA × dB) (dA × dB) 𝕜)ᴴ) =
      (U : Matrix (dA × dB) (dA × dB) 𝕜) *
        pinchingChannel (bipartitePinchingProj (dB := dB) Q) ρ *
        (U : Matrix (dA × dB) (dA × dB) 𝕜)ᴴ := by
  have hUU : (U : Matrix (dA × dB) (dA × dB) 𝕜) * (U : Matrix (dA × dB) (dA × dB) 𝕜)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  simp only [pinchingChannel_def, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hPi : bipartitePinchingProj (dB := dB) P i * (U : Matrix (dA × dB) (dA × dB) 𝕜) =
      (U : Matrix (dA × dB) (dA × dB) 𝕜) * bipartitePinchingProj (dB := dB) Q i := by
    rw [← hQ i, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hPi' : (U : Matrix (dA × dB) (dA × dB) 𝕜)ᴴ * bipartitePinchingProj (dB := dB) P i =
      bipartitePinchingProj (dB := dB) Q i * (U : Matrix (dA × dB) (dA × dB) 𝕜)ᴴ := by
    rw [← hQ i, Matrix.mul_assoc, hUU, Matrix.mul_one]
  calc
    bipartitePinchingProj (dB := dB) P i *
        ((U : Matrix (dA × dB) (dA × dB) 𝕜) * ρ * (U : Matrix (dA × dB) (dA × dB) 𝕜)ᴴ) *
        bipartitePinchingProj (dB := dB) P i
        = (bipartitePinchingProj (dB := dB) P i * (U : Matrix (dA × dB) (dA × dB) 𝕜)) * ρ *
            ((U : Matrix (dA × dB) (dA × dB) 𝕜)ᴴ * bipartitePinchingProj (dB := dB) P i) := by
          simp only [Matrix.mul_assoc]
    _ = ((U : Matrix (dA × dB) (dA × dB) 𝕜) * bipartitePinchingProj (dB := dB) Q i) * ρ *
          (bipartitePinchingProj (dB := dB) Q i * (U : Matrix (dA × dB) (dA × dB) 𝕜)ᴴ) := by
          rw [hPi, hPi']
    _ = (U : Matrix (dA × dB) (dA × dB) 𝕜) *
          (bipartitePinchingProj (dB := dB) Q i * ρ * bipartitePinchingProj (dB := dB) Q i) *
          (U : Matrix (dA × dB) (dA × dB) 𝕜)ᴴ := by simp only [Matrix.mul_assoc]

private lemma relativeEntropyBits_unitary_conj {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d 𝕜) {ρ σ : Matrix d d 𝕜}
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    relativeEntropyBits ((U : Matrix d d 𝕜) * ρ * (U : Matrix d d 𝕜)ᴴ)
        ((U : Matrix d d 𝕜) * σ * (U : Matrix d d 𝕜)ᴴ) =
      relativeEntropyBits ρ σ := by
  have hrel := relativeEntropy_unitary_conj U ρ σ
  have hker' : LinearMap.ker ((U : Matrix d d 𝕜) * σ * (U : Matrix d d 𝕜)ᴴ).mulVecLin ≤
      LinearMap.ker ((U : Matrix d d 𝕜) * ρ * (U : Matrix d d 𝕜)ᴴ).mulVecLin := by
    by_contra hnot
    have h1 := Matrix.relativeEntropy_of_not_ker_le hnot
    have h2 := Matrix.relativeEntropy_of_ker_le hker
    rw [hrel, h2] at h1
    exact EReal.coe_ne_top _ h1
  rw [← EReal.coe_eq_coe_iff, ← relativeEntropyBitsE_eq_coe hker',
    ← relativeEntropyBitsE_eq_coe hker, relativeEntropyBitsE_def, relativeEntropyBitsE_def, hrel]

private lemma unitary_mem_kron_hermInv {U V : Matrix (Fin 2) (Fin 2) 𝕜}
    (hUh : U.IsHermitian) (hUs : U * U = 1) (hVh : V.IsHermitian) (hVs : V * V = 1) :
    U ⊗ₖ V ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hst : star (U ⊗ₖ V) = U ⊗ₖ V := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, hUh.eq, hVh.eq]
  rw [hst, ← Matrix.mul_kronecker_mul, hUs, hVs, Matrix.one_kronecker_one]

/-- Symmetry `φ_A ↦ π - φ_A`: preserves `(Λ₀, Λ₁, CHSH)` on `4 × 4` two-qubit states. -/
theorem exists_unitary_alice_pi_sub (φA φB : ℝ) :
    ∃ U : Matrix.unitaryGroup (Fin 2 × Fin 2) 𝕜,
      (∀ (lam : ℝ) {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜}, ρ.PosSemidef →
        relEntPinchingCost lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
            ![angleProj 𝕜 (Real.pi - φA), 1 - angleProj 𝕜 (Real.pi - φA)]
            ((U : Matrix _ _ 𝕜) * ρ * (U : Matrix _ _ 𝕜)ᴴ) =
          relEntPinchingCost lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
            ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ) ∧
      (∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜,
        (((U : Matrix _ _ 𝕜) * ρ * (U : Matrix _ _ 𝕜)ᴴ) * twoQubitCHSH 𝕜 (Real.pi - φA) φB).trace =
          (ρ * twoQubitCHSH 𝕜 φA φB).trace) := by
  let U0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
    qubitSwapX 𝕜 ⊗ₖ angleObs 𝕜 ((φB + Real.pi) / 2)
  have hU_mem : U0 ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) 𝕜 :=
    unitary_mem_kron_hermInv isHermitian_qubitSwapX qubitSwapX_mul_self
      (isHermitian_angleObs _) (angleObs_sq_eq_one _)
  let U : Matrix.unitaryGroup (Fin 2 × Fin 2) 𝕜 := ⟨U0, hU_mem⟩
  have hUh : U0ᴴ = U0 := by
    dsimp only [U0]
    rw [Matrix.conjTranspose_kronecker, isHermitian_qubitSwapX.eq, (isHermitian_angleObs _).eq]
  have hB2 : angleObs 𝕜 ((φB + Real.pi) / 2) * angleObs 𝕜 0 * angleObs 𝕜 ((φB + Real.pi) / 2) =
      -angleObs 𝕜 φB := by
    rw [angleObs_conj_angleObs, show 2 * ((φB + Real.pi) / 2) - 0 = φB + Real.pi by ring]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [angleObs_eq_cos_sin, Real.cos_add_pi, Real.sin_add_pi]
  have hB3 : angleObs 𝕜 ((φB + Real.pi) / 2) * angleObs 𝕜 φB * angleObs 𝕜 ((φB + Real.pi) / 2) =
      -angleObs 𝕜 0 := by
    rw [angleObs_conj_angleObs, show 2 * ((φB + Real.pi) / 2) - φB = Real.pi by ring, angleObs_pi]
  have hCHSH : U0ᴴ * twoQubitCHSH 𝕜 (Real.pi - φA) φB * U0 = twoQubitCHSH 𝕜 φA φB := by
    rw [hUh]; dsimp only [U0]
    simp only [twoQubitCHSH_def, generalCHSH_def, Matrix.mul_sub, Matrix.sub_mul,
      ← Matrix.mul_kronecker_mul, qubitSwapX_conj_angleObs, sub_zero,
      show Real.pi - (Real.pi - φA) = φA by ring, angleObs_pi, hB2, hB3]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.neg_apply]; ring
  refine ⟨U, fun lam ρ hρ ↦ ?_, fun ρ ↦ ?_⟩
  · have hswap0 : qubitSwapX 𝕜 * angleProj 𝕜 0 * qubitSwapX 𝕜 = 1 - angleProj 𝕜 0 := by
      rw [qubitSwapX_conj_angleProj, sub_zero, angleProj_pi, angleProj_zero]
      ext a b; fin_cases a <;> fin_cases b <;> simp
    have hP0 : ∀ i : Fin 2, U0ᴴ * bipartitePinchingProj (dB := Fin 2)
        ![angleProj 𝕜 0, 1 - angleProj 𝕜 0] i * U0 =
        bipartitePinchingProj (dB := Fin 2) ![1 - angleProj 𝕜 0, angleProj 𝕜 0] i := by
      intro i; rw [hUh]; dsimp only [U0]
      fin_cases i
      · simp only [Fin.zero_eta, bipartitePinchingProj_def, Matrix.cons_val_zero,
          kron_conj_mul (angleObs_sq_eq_one _), hswap0]
      · simp only [Fin.mk_one, bipartitePinchingProj_def, Matrix.cons_val_one,
          Matrix.cons_val_fin_one,
          kron_conj_sub_one qubitSwapX_mul_self (angleObs_sq_eq_one _), hswap0, sub_sub_cancel]
    have hP1 : ∀ i : Fin 2, U0ᴴ * bipartitePinchingProj (dB := Fin 2)
        ![angleProj 𝕜 (Real.pi - φA), 1 - angleProj 𝕜 (Real.pi - φA)] i * U0 =
        bipartitePinchingProj (dB := Fin 2) ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] i := by
      intro i; rw [hUh]; dsimp only [U0]
      fin_cases i
      · simp only [Fin.zero_eta, bipartitePinchingProj_def, Matrix.cons_val_zero,
          kron_conj_mul (angleObs_sq_eq_one _), qubitSwapX_conj_angleProj,
          show Real.pi - (Real.pi - φA) = φA by ring]
      · simp only [Fin.mk_one, bipartitePinchingProj_def, Matrix.cons_val_one,
          Matrix.cons_val_fin_one,
          kron_conj_sub_one qubitSwapX_mul_self (angleObs_sq_eq_one _), qubitSwapX_conj_angleProj,
          show Real.pi - (Real.pi - φA) = φA by ring]
    have hflip : pinchingChannel (bipartitePinchingProj (dB := Fin 2)
        ![1 - angleProj 𝕜 0, angleProj 𝕜 0]) ρ =
        pinchingChannel (bipartitePinchingProj (dB := Fin 2)
          ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]) ρ := by
      rw [pinchingChannel_def, pinchingChannel_def, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [bipartitePinchingProj_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, add_comm]
    have hker0 := ker_pinchingChannel_le
      (isHermitian_bipartitePinchingProj (isBinaryProjMeas_angleProj (𝕜 := 𝕜) 0).isHermitian)
      (sum_bipartitePinchingProj (isBinaryProjMeas_angleProj (𝕜 := 𝕜) 0).sum_eq_one) hρ
    have hker1 := ker_pinchingChannel_le
      (isHermitian_bipartitePinchingProj (isBinaryProjMeas_angleProj (𝕜 := 𝕜) φA).isHermitian)
      (sum_bipartitePinchingProj (isBinaryProjMeas_angleProj (𝕜 := 𝕜) φA).sum_eq_one) hρ
    rw [relEntPinchingCost_def,
      pinchingChannel_unitary_conj_bipartite _ U _ hP0 ρ,
      pinchingChannel_unitary_conj_bipartite _ U _ hP1 ρ,
      hflip, relativeEntropyBits_unitary_conj U hker0, relativeEntropyBits_unitary_conj U hker1,
      relEntPinchingCost_def]
  · calc
      ((U0 * ρ * U0ᴴ) * twoQubitCHSH 𝕜 (Real.pi - φA) φB).trace
          = (U0 * (ρ * (U0ᴴ * twoQubitCHSH 𝕜 (Real.pi - φA) φB))).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((ρ * (U0ᴴ * twoQubitCHSH 𝕜 (Real.pi - φA) φB)) * U0).trace := Matrix.trace_mul_comm _ _
      _ = (ρ * (U0ᴴ * twoQubitCHSH 𝕜 (Real.pi - φA) φB * U0)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (ρ * twoQubitCHSH 𝕜 φA φB).trace := by rw [hCHSH]

/-- Symmetry `φ_B ↦ π - φ_B`: preserves `CHSH` while swapping `Λ₀ ↔ Λ₁` (`λ ↔ 1 - λ`). -/
theorem exists_unitary_bob_pi_sub (φA φB : ℝ) :
    ∃ V : Matrix.unitaryGroup (Fin 2 × Fin 2) 𝕜,
      (∀ (lam : ℝ) {ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜}, ρ.PosSemidef →
        relEntPinchingCost lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
            ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA]
            ((V : Matrix _ _ 𝕜) * ρ * (V : Matrix _ _ 𝕜)ᴴ) =
          relEntPinchingCost (1 - lam) ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
            ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ) ∧
      (∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜,
        (((V : Matrix _ _ 𝕜) * ρ * (V : Matrix _ _ 𝕜)ᴴ) * twoQubitCHSH 𝕜 φA (Real.pi - φB)).trace =
          (ρ * twoQubitCHSH 𝕜 φA φB).trace) := by
  let V0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜 :=
    angleObs 𝕜 (φA / 2) ⊗ₖ qubitSwapX 𝕜
  have hV_mem : V0 ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) 𝕜 :=
    unitary_mem_kron_hermInv (isHermitian_angleObs _) (angleObs_sq_eq_one _)
      isHermitian_qubitSwapX qubitSwapX_mul_self
  let V : Matrix.unitaryGroup (Fin 2 × Fin 2) 𝕜 := ⟨V0, hV_mem⟩
  have hVh : V0ᴴ = V0 := by
    dsimp only [V0]
    rw [Matrix.conjTranspose_kronecker, (isHermitian_angleObs _).eq, isHermitian_qubitSwapX.eq]
  have hCHSH : V0ᴴ * twoQubitCHSH 𝕜 φA (Real.pi - φB) * V0 = twoQubitCHSH 𝕜 φA φB := by
    rw [hVh]; dsimp only [V0]
    simp only [twoQubitCHSH_def, generalCHSH_def, Matrix.mul_sub, Matrix.sub_mul,
      ← Matrix.mul_kronecker_mul, angleObs_conj_angleObs, qubitSwapX_conj_angleObs, sub_zero,
      angleObs_pi, show 2 * (φA / 2) = φA by ring, show φA - φA = 0 by ring,
      show Real.pi - (Real.pi - φB) = φB by ring]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.neg_apply]; ring
  refine ⟨V, fun lam ρ hρ ↦ ?_, fun ρ ↦ ?_⟩
  · have hP0 : ∀ i : Fin 2, V0ᴴ * bipartitePinchingProj (dB := Fin 2)
        ![angleProj 𝕜 0, 1 - angleProj 𝕜 0] i * V0 =
        bipartitePinchingProj (dB := Fin 2) ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] i := by
      intro i; rw [hVh]; dsimp only [V0]
      fin_cases i
      · simp only [Fin.zero_eta, bipartitePinchingProj_def, Matrix.cons_val_zero,
          kron_conj_mul qubitSwapX_mul_self, angleObs_conj_angleProj, sub_zero,
          show 2 * (φA / 2) = φA by ring]
      · simp only [Fin.mk_one, bipartitePinchingProj_def, Matrix.cons_val_one,
          Matrix.cons_val_fin_one,
          kron_conj_sub_one (angleObs_sq_eq_one _) qubitSwapX_mul_self, angleObs_conj_angleProj,
          sub_zero, show 2 * (φA / 2) = φA by ring]
    have hP1 : ∀ i : Fin 2, V0ᴴ * bipartitePinchingProj (dB := Fin 2)
        ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] i * V0 =
        bipartitePinchingProj (dB := Fin 2) ![angleProj 𝕜 0, 1 - angleProj 𝕜 0] i := by
      intro i; rw [hVh]; dsimp only [V0]
      fin_cases i
      · simp only [Fin.zero_eta, bipartitePinchingProj_def, Matrix.cons_val_zero,
          kron_conj_mul qubitSwapX_mul_self, angleObs_conj_angleProj,
          show 2 * (φA / 2) - φA = 0 by ring]
      · simp only [Fin.mk_one, bipartitePinchingProj_def, Matrix.cons_val_one,
          Matrix.cons_val_fin_one,
          kron_conj_sub_one (angleObs_sq_eq_one _) qubitSwapX_mul_self, angleObs_conj_angleProj,
          show 2 * (φA / 2) - φA = 0 by ring]
    have hker0 := ker_pinchingChannel_le
      (isHermitian_bipartitePinchingProj (isBinaryProjMeas_angleProj (𝕜 := 𝕜) 0).isHermitian)
      (sum_bipartitePinchingProj (isBinaryProjMeas_angleProj (𝕜 := 𝕜) 0).sum_eq_one) hρ
    have hker1 := ker_pinchingChannel_le
      (isHermitian_bipartitePinchingProj (isBinaryProjMeas_angleProj (𝕜 := 𝕜) φA).isHermitian)
      (sum_bipartitePinchingProj (isBinaryProjMeas_angleProj (𝕜 := 𝕜) φA).sum_eq_one) hρ
    rw [relEntPinchingCost_def,
      pinchingChannel_unitary_conj_bipartite _ V _ hP0 ρ,
      pinchingChannel_unitary_conj_bipartite _ V _ hP1 ρ,
      relativeEntropyBits_unitary_conj V hker1, relativeEntropyBits_unitary_conj V hker0,
      relEntPinchingCost_def, show 1 - (1 - lam) = lam by ring]
    ring
  · calc
      ((V0 * ρ * V0ᴴ) * twoQubitCHSH 𝕜 φA (Real.pi - φB)).trace
          = (V0 * (ρ * (V0ᴴ * twoQubitCHSH 𝕜 φA (Real.pi - φB)))).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((ρ * (V0ᴴ * twoQubitCHSH 𝕜 φA (Real.pi - φB))) * V0).trace := Matrix.trace_mul_comm _ _
      _ = (ρ * (V0ᴴ * twoQubitCHSH 𝕜 φA (Real.pi - φB) * V0)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (ρ * twoQubitCHSH 𝕜 φA φB).trace := by rw [hCHSH]

/-- Full-range `[0, π]²` two-qubit optimization equals the minimum over `λ` and `1 - λ` of
the first-quadrant `[0, π / 2]²` optimization (`eqn102` repaired). -/
theorem cStarTwoQubitFull_eq_min {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {S : ℝ} (hS : S ∈ Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2)) :
    cStarTwoQubitFull 𝕜 lam S = min (cStarTwoQubit 𝕜 lam S) (cStarTwoQubit 𝕜 (1 - lam) S) := by
  have hpi2 : Real.pi / 2 ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨by positivity, le_rfl⟩
  have hpi2_full : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hne_lam : ∃ ρ, ρ.IsDensityMatrix ∧
      RCLike.re (ρ * twoQubitCHSH 𝕜 (Real.pi / 2) (Real.pi / 2)).trace = S :=
    exists_isDensityMatrix_twoQubitCHSH_eq hS
  have hle1 : cStarTwoQubitFull 𝕜 lam S ≤ cStarTwoQubit 𝕜 lam S := by
    obtain ⟨ρ₀, hρ₀, hS₀⟩ := hne_lam
    refine le_csInf ⟨_, ⟨Real.pi / 2, Real.pi / 2, ρ₀, ⟨hpi2, hpi2, hρ₀, hS₀⟩, rfl⟩⟩ ?_
    rintro _ ⟨φA, φB, ρ, ⟨hA, hB, hρ, hS'⟩, rfl⟩
    exact cStarTwoQubitFull_le_relEntPinchingCost ⟨hA.1, hA.2.trans (by linarith [Real.pi_pos])⟩
      ⟨hB.1, hB.2.trans (by linarith [Real.pi_pos])⟩ hρ hS' h0 h1
  have hle2 : cStarTwoQubitFull 𝕜 lam S ≤ cStarTwoQubit 𝕜 (1 - lam) S := by
    obtain ⟨ρ₀, hρ₀, hS₀⟩ := hne_lam
    refine le_csInf ⟨_, ⟨Real.pi / 2, Real.pi / 2, ρ₀, ⟨hpi2, hpi2, hρ₀, hS₀⟩, rfl⟩⟩ ?_
    rintro _ ⟨φA, φB, ρ, ⟨hA, hB, hρ, hS'⟩, rfl⟩
    obtain ⟨V, hVcost, hVtr⟩ := exists_unitary_bob_pi_sub (𝕜 := 𝕜) φA φB
    have hVUU : V.1ᴴ * V.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
    have hBfull : Real.pi - φB ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith [hB.2, Real.pi_pos], by linarith [hB.1]⟩
    have hSB : RCLike.re (V.1 * ρ * V.1ᴴ * twoQubitCHSH 𝕜 φA (Real.pi - φB)).trace = S := by
      rw [hVtr ρ, hS']
    exact (cStarTwoQubitFull_le_relEntPinchingCost
      ⟨hA.1, hA.2.trans (by linarith [Real.pi_pos])⟩ hBfull
      (hρ.conj_of_conjTranspose_mul_self hVUU) hSB h0 h1).trans_eq (hVcost lam hρ.posSemidef)
  refine le_antisymm (le_min hle1 hle2) ?_
  obtain ⟨ρ₀, hρ₀, hS₀⟩ := hne_lam
  refine le_csInf ⟨_, ⟨Real.pi / 2, Real.pi / 2, ρ₀, ⟨hpi2_full, hpi2_full, hρ₀, hS₀⟩, rfl⟩⟩ ?_
  rintro _ ⟨φA, φB, ρ, ⟨hA, hB, hρ, hS'⟩, rfl⟩
  let φA' : ℝ := if φA ≤ Real.pi / 2 then φA else Real.pi - φA
  have hφA' : φA' ∈ Set.Icc 0 (Real.pi / 2) := by
    dsimp [φA']; split_ifs with h
    · exact ⟨hA.1, h⟩
    · exact ⟨by linarith [hA.2], by linarith⟩
  have hstepA : ∃ ρA : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜, ρA.IsDensityMatrix ∧
      RCLike.re (ρA * twoQubitCHSH 𝕜 φA' φB).trace = S ∧
      relEntPinchingCost lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
          ![angleProj 𝕜 φA', 1 - angleProj 𝕜 φA'] ρA =
        relEntPinchingCost lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
          ![angleProj 𝕜 φA, 1 - angleProj 𝕜 φA] ρ := by
    dsimp [φA']; split_ifs with h
    · exact ⟨ρ, hρ, hS', rfl⟩
    · obtain ⟨U, hUcost, hUtr⟩ := exists_unitary_alice_pi_sub (𝕜 := 𝕜) φA φB
      have hUU : U.1ᴴ * U.1 = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
      refine ⟨U.1 * ρ * U.1ᴴ, hρ.conj_of_conjTranspose_mul_self hUU, ?_, hUcost lam hρ.posSemidef⟩
      rw [hUtr ρ, hS']
  obtain ⟨ρA, hρA, hSA, hcostA⟩ := hstepA
  rw [← hcostA]
  by_cases hBle : φB ≤ Real.pi / 2
  · exact (min_le_left _ _).trans (cStarTwoQubit_le_relEntPinchingCost hφA' ⟨hB.1, hBle⟩ hρA
      hSA h0 h1)
  · obtain ⟨V, hVcost, hVtr⟩ := exists_unitary_bob_pi_sub (𝕜 := 𝕜) φA' φB
    have hVUU : V.1ᴴ * V.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
    have hB' : Real.pi - φB ∈ Set.Icc 0 (Real.pi / 2) := ⟨by linarith [hB.2], by linarith⟩
    have hSB' : RCLike.re ((V.1 * ρA * V.1ᴴ) * twoQubitCHSH 𝕜 φA' (Real.pi - φB)).trace = S := by
      rw [hVtr ρA, hSA]
    have hcostB : relEntPinchingCost (1 - lam) ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
        ![angleProj 𝕜 φA', 1 - angleProj 𝕜 φA'] (V.1 * ρA * V.1ᴴ) =
        relEntPinchingCost lam ![angleProj 𝕜 0, 1 - angleProj 𝕜 0]
          ![angleProj 𝕜 φA', 1 - angleProj 𝕜 φA'] ρA := by
      simpa [sub_sub_cancel] using hVcost (1 - lam) hρA.posSemidef
    exact (min_le_right _ _).trans (hcostB ▸ cStarTwoQubit_le_relEntPinchingCost hφA' hB'
      (hρA.conj_of_conjTranspose_mul_self hVUU) hSB' (sub_nonneg.mpr h1) (by linarith))

/-- At `λ = 1 / 2`, `[0, π]²` and `[0, π / 2]²` have the exact same infimum. -/
theorem cStarTwoQubitFull_two_inv {S : ℝ}
    (hS : S ∈ Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2)) :
    cStarTwoQubitFull 𝕜 (1 / 2) S = cStarTwoQubit 𝕜 (1 / 2) S := by
  rw [cStarTwoQubitFull_eq_min (by norm_num) (by norm_num) hS,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, min_self]

end QuadrantSymmetry

end Papers.arxiv_2508_12938

end
