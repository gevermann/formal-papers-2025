module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Nelson, Joel Rajakumar, Michael J.
   Gullans, "Non-Clifford Gates are Required for Long-Term Memory", arXiv:2510.08451,
   https://arxiv.org/abs/2510.08451. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08451.Channels

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Noisy Clifford-Reset Circuits and Adjoint Pauli Trajectories

This file defines noisy circuits composed of `d` layers of arbitrary Clifford gates and
single-qubit reset gates interspersed with single-qubit depolarizing noise of strength `γ`
(`main.tex:280, 287, 342-346, 395, 428-434`), together with their stochastic decomposition
$\Phi = \mathbf{E}_b \Phi_b$, their Hilbert–Schmidt adjoints $\Phi_b^\dagger$, their symbolic
projective Pauli trajectories, and the weight-grouped sets $S_w(\Phi^\dagger, G)$,
$S_{\ge w}(\Phi^\dagger, G)$, and $S_{< w}(\Phi^\dagger, G)$ of Definition 3.2.

## Main definitions

* `Papers.arxiv_2510_08451.CliffordResetGate`: an elementary Clifford unitary or single-qubit
  reset gate.
* `Papers.arxiv_2510_08451.NoisyCliffordResetCircuit`: a `d`-layer noisy circuit on `n` qubits.
* `Papers.arxiv_2510_08451.circuitNoisePMF`: i.i.d. `Bernoulli(γ)` error-bit distribution on
  `Fin d → Fin n → Bool`.
* `Papers.arxiv_2510_08451.NoisyCliffordResetCircuit.circuitChannel`, `sampledChannel`,
  `sampledAdjoint`: the noisy channel $\Phi$, deterministic realization $\Phi_b$, and adjoint
  $\Phi_b^\dagger$.
* `Papers.arxiv_2510_08451.IsNonIdentityPauliMultiple`: predicate characterizing nonzero scalar
  multiples of non-identity phaseless Pauli operators.
* `Papers.arxiv_2510_08451.NoisyCliffordResetCircuit.weightSet`, `weightGeSet`, `weightLtSet`:
  the sets $S_w$, $S_{\ge w}$, $S_{< w}$ of Definition 3.2 (`main.tex:428-434`).

## Main results

* `NoisyCliffordResetCircuit.circuitChannel_eq_expect_sampledChannel`: stochastic decomposition
  $\Phi = \mathbf{E}_b \Phi_b$ (`main.tex:345`).
* `NoisyCliffordResetCircuit.isChannelAdjoint_sampledChannel`: $\Phi_b^\dagger$ is the
  Hilbert–Schmidt adjoint of $\Phi_b$.
* `NoisyCliffordResetCircuit.sampledAdjoint_pauliMatrix`: many-to-one projective Pauli action of
  $\Phi_b^\dagger$ (`main.tex:395`).
* `NoisyCliffordResetCircuit.sampledPauliAdjoint_eq_ite`: exact characterization of Pauli
  survival in terms of the noiseless adjoint trajectory and the error bits `b`.
-/

public section

namespace Papers.arxiv_2510_08451

open Matrix Finset Cslib.Quantum Cslib.Probability.PMF

/-! ### Elementary Clifford and reset gates -/

/-- An elementary noiseless operation in a circuit layer: either an arbitrary $n$-qubit Clifford
unitary gate (`main.tex:333`) or a single-qubit reset channel to an arbitrary single-qubit density
matrix (`main.tex:351`). -/
inductive CliffordResetGate (n : ℕ) where
  /-- An $n$-qubit Clifford unitary gate $U \in \mathsf{C}_n$. -/
  | clifford (U : Matrix (QubitBasis n) (QubitBasis n) ℂ) (hU : IsClifford n U)
  /-- A single-qubit reset channel $\mathcal{R}_\rho$ acting on qubit `q`. -/
  | reset (q : Fin n) (ρ : Matrix Bool Bool ℂ) (hρ : IsDensityMatrix ρ)

namespace CliffordResetGate

variable {n : ℕ}

/-- Forward quantum channel of an elementary Clifford or reset gate. -/
noncomputable def channel : CliffordResetGate n →
    Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ
  | clifford U _ => densityConj U
  | reset q ρ _ => resetChannel q ρ

/-- Hilbert–Schmidt adjoint of an elementary Clifford or reset gate. -/
noncomputable def adjoint : CliffordResetGate n →
    Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ
  | clifford U _ => densityConj Uᴴ
  | reset q ρ _ => resetAdjoint q ρ

/-- Forward channel of a Clifford gate is unitary conjugation `densityConj U`. -/
@[simp] theorem channel_clifford (U : Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (hU : IsClifford n U) :
    (CliffordResetGate.clifford U hU).channel = densityConj U := by rfl

/-- Forward channel of a reset gate is `resetChannel q ρ`. -/
@[simp] theorem channel_reset (q : Fin n) (ρ : Matrix Bool Bool ℂ) (hρ : IsDensityMatrix ρ) :
    (CliffordResetGate.reset q ρ hρ).channel = resetChannel q ρ := by rfl

/-- Adjoint of a Clifford gate is `densityConj Uᴴ`. -/
@[simp] theorem adjoint_clifford (U : Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (hU : IsClifford n U) :
    (CliffordResetGate.clifford U hU).adjoint = densityConj Uᴴ := by rfl

/-- Adjoint of a reset gate is `resetAdjoint q ρ`. -/
@[simp] theorem adjoint_reset (q : Fin n) (ρ : Matrix Bool Bool ℂ) (hρ : IsDensityMatrix ρ) :
    (CliffordResetGate.reset q ρ hρ).adjoint = resetAdjoint q ρ := by rfl

/-- `g.adjoint` is the Hilbert–Schmidt adjoint of `g.channel`. -/
theorem isChannelAdjoint (g : CliffordResetGate n) :
    IsChannelAdjoint g.channel g.adjoint := by
  cases g with
  | clifford U _ => exact isChannelAdjoint_densityConj U
  | reset q ρ _ => exact isChannelAdjoint_resetChannel q ρ

/-- `g.channel` preserves density matrices. -/
theorem isDensityMatrix_channel (g : CliffordResetGate n)
    {σ : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (g.channel σ) := by
  cases g with
  | clifford U hU =>
    rw [channel, densityConj_apply]
    exact hσ.conj_unitary hU.mem_unitaryGroup
  | reset q ρ hρ => exact isDensityMatrix_resetChannel q hρ hσ

/-- `g.channel` contracts trace norm. -/
theorem traceNorm_channel_le (g : CliffordResetGate n)
    (Δ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    (g.channel Δ).traceNorm ≤ Δ.traceNorm := by
  cases g with
  | clifford U hU =>
    rw [channel, densityConj_apply]
    have hU' : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff').mp hU.mem_unitaryGroup
    rw [traceNorm_isometry_conj hU' Δ]
  | reset q ρ hρ => exact traceNorm_resetChannel_le q hρ Δ

/-- `g.channel` preserves trace. -/
theorem trace_channel (g : CliffordResetGate n)
    (Δ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    (g.channel Δ).trace = Δ.trace := by
  cases g with
  | clifford U hU =>
    rw [channel, densityConj_apply, trace_mul_cycle]
    have hU' : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff').mp hU.mem_unitaryGroup
    rw [hU', Matrix.one_mul]
  | reset q ρ hρ => exact trace_resetChannel q hρ Δ

/-- `g.channel` preserves Hermiticity. -/
theorem isHermitian_channel (g : CliffordResetGate n)
    {Δ : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hΔ : Δ.IsHermitian) :
    (g.channel Δ).IsHermitian := by
  cases g with
  | clifford U _ =>
    rw [channel, densityConj_apply, Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hΔ.eq, Matrix.mul_assoc]
  | reset q ρ hρ => exact isHermitian_resetChannel q hρ hΔ

/-- `g.adjoint` is unital. -/
theorem adjoint_one (g : CliffordResetGate n) : g.adjoint 1 = 1 := by
  cases g with
  | clifford U hU =>
    rw [adjoint, densityConj_apply, Matrix.mul_one, conjTranspose_conjTranspose]
    simpa only [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff').mp hU.mem_unitaryGroup
  | reset q ρ hρ => exact resetAdjoint_one q hρ

/-- Symbolic projective Pauli action of `g.adjoint`: returns `none` if `g.adjoint P_s = 0` and
`some s'` if `g.adjoint P_s = c • P_{s'}` with `c ≠ 0`. -/
noncomputable def pauliAdjoint (g : CliffordResetGate n) (s : PhaselessPauli n) :
    Option (PhaselessPauli n) := by
  classical
  exact match g with
  | clifford U hU => some (hU.exists_conj_pauli s).choose_spec.choose
  | reset q ρ _ =>
    if (ρᴴ * pauli1 (s.x q) (s.z q)).trace = 0 then none else some (s.clearQubit q)

/-- Scalar factor accompanying `g.pauliAdjoint s`. -/
noncomputable def pauliAdjointCoeff (g : CliffordResetGate n) (s : PhaselessPauli n) : ℂ := by
  classical
  exact match g with
  | clifford U hU => Complex.I ^ (hU.exists_conj_pauli s).choose.val
  | reset q ρ _ => (ρᴴ * pauli1 (s.x q) (s.z q)).trace

/-- Matrix action of `g.adjoint` on `s.toMatrix` matches its symbolic projective Pauli action. -/
theorem adjoint_pauliMatrix (g : CliffordResetGate n) (s : PhaselessPauli n) :
    g.adjoint s.toMatrix =
      match g.pauliAdjoint s with
      | none => 0
      | some s' => g.pauliAdjointCoeff s • s'.toMatrix := by
  classical
  cases g with
  | clifford U hU =>
    simp only [adjoint, pauliAdjoint, pauliAdjointCoeff, densityConj_apply,
      conjTranspose_conjTranspose]
    exact (hU.exists_conj_pauli s).choose_spec.choose_spec
  | reset q ρ hρ =>
    simp only [adjoint, pauliAdjoint, pauliAdjointCoeff, resetAdjoint_pauliMatrix]
    by_cases h0 : (ρᴴ * pauli1 (s.x q) (s.z q)).trace = 0
    · simp [h0]
    · simp [h0]

/-- Whenever `g.pauliAdjoint s = some s'`, the accompanying scalar is nonzero. -/
theorem pauliAdjointCoeff_ne_zero (g : CliffordResetGate n) {s s' : PhaselessPauli n}
    (h : g.pauliAdjoint s = some s') : g.pauliAdjointCoeff s ≠ 0 := by
  classical
  cases g with
  | clifford U hU =>
    simp only [pauliAdjointCoeff]
    exact pow_ne_zero _ Complex.I_ne_zero
  | reset q ρ hρ =>
    simp only [pauliAdjoint] at h
    simp only [pauliAdjointCoeff]
    by_cases h0 : (ρᴴ * pauli1 (s.x q) (s.z q)).trace = 0
    · simp [h0] at h
    · exact h0

/-- The symbolic adjoint of any gate preserves the identity Pauli `1`. -/
theorem pauliAdjoint_one (g : CliffordResetGate n) : g.pauliAdjoint 1 = some 1 := by
  have h1 := g.adjoint_pauliMatrix 1
  rw [PhaselessPauli.toMatrix_one, g.adjoint_one] at h1
  cases hp : g.pauliAdjoint 1 with
  | none =>
    rw [hp] at h1
    exact absurd h1 one_ne_zero
  | some s' =>
    rw [hp] at h1
    dsimp only at h1
    have htr : ((1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) * s'.toMatrix).trace =
        ((g.pauliAdjointCoeff 1 • s'.toMatrix) * s'.toMatrix).trace := by rw [← h1]
    rw [Matrix.one_mul, Matrix.smul_mul, trace_smul, PhaselessPauli.trace_toMatrix,
      PhaselessPauli.trace_toMatrix_mul] at htr
    simp only [ite_true, smul_eq_mul] at htr
    have hs' : s' = 1 := by
      by_contra hne
      simp only [hne, ite_false] at htr
      have hne0 := g.pauliAdjointCoeff_ne_zero hp
      exact hne0 ((mul_eq_zero.mp htr.symm).resolve_right (pow_ne_zero n (by norm_num)))
    rw [hs']

end CliffordResetGate

/-! ### Noiseless Clifford-reset layers -/

/-- Forward channel of a list of elementary Clifford and reset gates (applied left-to-right). -/
noncomputable def layerChannel {n : ℕ} : List (CliffordResetGate n) →
    Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ
  | [] => LinearMap.id
  | g :: gs => (layerChannel gs).comp g.channel

/-- Hilbert–Schmidt adjoint of `layerChannel L`. -/
noncomputable def layerAdjoint {n : ℕ} : List (CliffordResetGate n) →
    Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ
  | [] => LinearMap.id
  | g :: gs => g.adjoint.comp (layerAdjoint gs)

/-- `layerChannel` of an empty gate list is the identity channel. -/
@[simp] theorem layerChannel_nil {n : ℕ} :
    layerChannel ([] : List (CliffordResetGate n)) = LinearMap.id := by rfl

/-- `layerChannel` of `g :: gs` applies `g.channel` followed by `layerChannel gs`. -/
@[simp] theorem layerChannel_cons {n : ℕ} (g : CliffordResetGate n)
    (gs : List (CliffordResetGate n)) :
    layerChannel (g :: gs) = (layerChannel gs).comp g.channel := by rfl

/-- `layerAdjoint` of an empty gate list is the identity map. -/
@[simp] theorem layerAdjoint_nil {n : ℕ} :
    layerAdjoint ([] : List (CliffordResetGate n)) = LinearMap.id := by rfl

/-- `layerAdjoint` of `g :: gs` applies `layerAdjoint gs` followed by `g.adjoint`. -/
@[simp] theorem layerAdjoint_cons {n : ℕ} (g : CliffordResetGate n)
    (gs : List (CliffordResetGate n)) :
    layerAdjoint (g :: gs) = g.adjoint.comp (layerAdjoint gs) := by rfl

/-- `layerAdjoint L` is the Hilbert–Schmidt adjoint of `layerChannel L`. -/
theorem isChannelAdjoint_layerChannel {n : ℕ} (L : List (CliffordResetGate n)) :
    IsChannelAdjoint (layerChannel L) (layerAdjoint L) := by
  induction L with
  | nil => exact isChannelAdjoint_id
  | cons g gs ih => exact ih.comp g.isChannelAdjoint

/-- `layerChannel L` preserves density matrices. -/
theorem isDensityMatrix_layerChannel {n : ℕ} (L : List (CliffordResetGate n))
    {σ : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (layerChannel L σ) := by
  induction L generalizing σ with
  | nil => exact hσ
  | cons g gs ih => exact ih (g.isDensityMatrix_channel hσ)

/-- `layerChannel L` contracts trace norm. -/
theorem traceNorm_layerChannel_le {n : ℕ} (L : List (CliffordResetGate n))
    (Δ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    (layerChannel L Δ).traceNorm ≤ Δ.traceNorm := by
  induction L generalizing Δ with
  | nil => exact le_rfl
  | cons g gs ih => exact (ih (g.channel Δ)).trans (g.traceNorm_channel_le Δ)

/-- `layerChannel L` preserves trace. -/
theorem trace_layerChannel {n : ℕ} (L : List (CliffordResetGate n))
    (Δ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    (layerChannel L Δ).trace = Δ.trace := by
  induction L generalizing Δ with
  | nil => rfl
  | cons g gs ih => exact (ih (g.channel Δ)).trans (g.trace_channel Δ)

/-- `layerChannel L` preserves Hermiticity. -/
theorem isHermitian_layerChannel {n : ℕ} (L : List (CliffordResetGate n))
    {Δ : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hΔ : Δ.IsHermitian) :
    (layerChannel L Δ).IsHermitian := by
  induction L generalizing Δ with
  | nil => exact hΔ
  | cons g gs ih => exact ih (g.isHermitian_channel hΔ)

/-- `layerAdjoint L` is unital. -/
theorem layerAdjoint_one {n : ℕ} (L : List (CliffordResetGate n)) :
    layerAdjoint L 1 = 1 := by
  induction L with
  | nil => rfl
  | cons g gs ih =>
    simp only [layerAdjoint, LinearMap.comp_apply, ih, g.adjoint_one]

/-- Symbolic projective Pauli adjoint of a noiseless layer `L`. -/
noncomputable def layerPauliAdjoint {n : ℕ} :
    List (CliffordResetGate n) → PhaselessPauli n → Option (PhaselessPauli n)
  | [], s => some s
  | g :: gs, s => (layerPauliAdjoint gs s).bind g.pauliAdjoint

/-- Scalar factor accompanying `layerPauliAdjoint L s`. -/
noncomputable def layerPauliAdjointCoeff {n : ℕ} :
    List (CliffordResetGate n) → PhaselessPauli n → ℂ
  | [], _ => 1
  | g :: gs, s =>
    match layerPauliAdjoint gs s with
    | none => 0
    | some t => layerPauliAdjointCoeff gs s * g.pauliAdjointCoeff t

/-- Matrix action of `layerAdjoint L` on `s.toMatrix` matches `layerPauliAdjoint L s`. -/
theorem layerAdjoint_pauliMatrix {n : ℕ} (L : List (CliffordResetGate n))
    (s : PhaselessPauli n) :
    layerAdjoint L s.toMatrix =
      match layerPauliAdjoint L s with
      | none => 0
      | some s' => layerPauliAdjointCoeff L s • s'.toMatrix := by
  induction L with
  | nil => simp [layerAdjoint, layerPauliAdjoint, layerPauliAdjointCoeff]
  | cons g gs ih =>
    simp only [layerAdjoint, LinearMap.comp_apply, ih, layerPauliAdjoint, layerPauliAdjointCoeff]
    cases hp : layerPauliAdjoint gs s with
    | none => simp
    | some t =>
      simp only [Option.bind_some, map_smul, g.adjoint_pauliMatrix t]
      cases hg : g.pauliAdjoint t with
      | none => simp
      | some s' => rw [smul_smul]

/-- Whenever `layerPauliAdjoint L s = some s'`, the accompanying scalar is nonzero. -/
theorem layerPauliAdjointCoeff_ne_zero {n : ℕ} (L : List (CliffordResetGate n))
    {s s' : PhaselessPauli n} (h : layerPauliAdjoint L s = some s') :
    layerPauliAdjointCoeff L s ≠ 0 := by
  induction L generalizing s' with
  | nil =>
    simp [layerPauliAdjointCoeff]
  | cons g gs ih =>
    simp only [layerPauliAdjoint] at h
    simp only [layerPauliAdjointCoeff]
    cases hp : layerPauliAdjoint gs s with
    | none => simp [hp] at h
    | some t =>
      rw [hp, Option.bind_some] at h
      exact mul_ne_zero (ih hp) (g.pauliAdjointCoeff_ne_zero h)

/-- `layerPauliAdjoint L` preserves the identity Pauli `1`. -/
theorem layerPauliAdjoint_one {n : ℕ} (L : List (CliffordResetGate n)) :
    layerPauliAdjoint L 1 = some 1 := by
  induction L with
  | nil => rfl
  | cons g gs ih => simp [layerPauliAdjoint, ih, g.pauliAdjoint_one]

/-! ### Noisy Clifford-reset circuits of depth `d` -/

/-- A noisy circuit of `d` layers on `n` qubits, where each layer `k : Fin d` applies a sequence
`layers k` of Clifford gates and single-qubit reset gates followed by single-qubit depolarizing
noise on every qubit (`main.tex:280, 287`). -/
@[ext] structure NoisyCliffordResetCircuit (n d : ℕ) where
  /-- Noiseless Clifford and reset operations in each layer `k ∈ Fin d`. -/
  layers : Fin d → List (CliffordResetGate n)

/-- I.i.d. `Bernoulli(γ)` error-bit distribution across all `d` layers and `n` qubits. -/
noncomputable def circuitNoisePMF (n d : ℕ) (γ : Set.Icc (0 : ℝ) 1) :
    PMF (Fin d → Fin n → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : Fin d ↦ layerNoisePMF n γ)

/-- Pointwise real probability of a full-circuit error configuration `b`. -/
theorem circuitNoisePMF_apply_toReal {n d : ℕ} (γ : Set.Icc (0 : ℝ) 1)
    (b : Fin d → Fin n → Bool) :
    (circuitNoisePMF n d γ b).toReal = ∏ k : Fin d, (layerNoisePMF n γ (b k)).toReal := by
  rw [circuitNoisePMF, pi_apply, ENNReal.toReal_prod]

/-- Equivalence splitting `Fin (d + 1) → α` into `Fin d → α` (initial `d` layers) and `α` (last
layer). -/
def finSuccEquiv {α : Type*} (d : ℕ) : (Fin (d + 1) → α) ≃ (Fin d → α) × α where
  toFun b := (Fin.init b, b (Fin.last d))
  invFun p := Fin.snoc p.1 p.2
  left_inv b := Fin.snoc_init_self b
  right_inv p := by
    ext i
    · simp [Fin.init, Fin.snoc_castSucc]
    · simp [Fin.snoc_last]

/-- Equivalence splitting `Fin (d₁ + d₂) → α` into `(Fin d₁ → α) × (Fin d₂ → α)`. -/
def finAddEquiv {α : Type*} (d₁ d₂ : ℕ) :
    (Fin (d₁ + d₂) → α) ≃ (Fin d₁ → α) × (Fin d₂ → α) where
  toFun b := (fun i ↦ b (Fin.castAdd d₂ i), fun j ↦ b (Fin.natAdd d₁ j))
  invFun p := Fin.append p.1 p.2
  left_inv b := by
    funext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

/-- Forward action of `finAddEquiv d₁ d₂`. -/
@[simp] theorem finAddEquiv_apply {α : Type*} (d₁ d₂ : ℕ) (b : Fin (d₁ + d₂) → α) :
    finAddEquiv d₁ d₂ b = (fun i ↦ b (Fin.castAdd d₂ i), fun j ↦ b (Fin.natAdd d₁ j)) := by rfl

/-- Inverse action of `finAddEquiv d₁ d₂`. -/
@[simp] theorem finAddEquiv_symm_apply {α : Type*} (d₁ d₂ : ℕ)
    (p : (Fin d₁ → α) × (Fin d₂ → α)) :
    (finAddEquiv d₁ d₂).symm p = Fin.append p.1 p.2 := by rfl

/-- Factorization of `circuitNoisePMF n (d + 1) γ` into `Fin d` and the last layer. -/
theorem circuitNoisePMF_succ_toReal {n d : ℕ} (γ : Set.Icc (0 : ℝ) 1)
    (b : Fin (d + 1) → Fin n → Bool) :
    (circuitNoisePMF n (d + 1) γ b).toReal =
      (circuitNoisePMF n d γ (Fin.init b)).toReal *
        (layerNoisePMF n γ (b (Fin.last d))).toReal := by
  rw [circuitNoisePMF_apply_toReal, circuitNoisePMF_apply_toReal, Fin.prod_univ_castSucc]
  rfl

/-- Factorization of `circuitNoisePMF n (d₁ + d₂) γ` into `Fin d₁` and `Fin d₂`. -/
theorem circuitNoisePMF_add_toReal {n d₁ d₂ : ℕ} (γ : Set.Icc (0 : ℝ) 1)
    (b : Fin (d₁ + d₂) → Fin n → Bool) :
    (circuitNoisePMF n (d₁ + d₂) γ b).toReal =
      (circuitNoisePMF n d₁ γ (fun i ↦ b (Fin.castAdd d₂ i))).toReal *
        (circuitNoisePMF n d₂ γ (fun j ↦ b (Fin.natAdd d₁ j))).toReal := by
  rw [circuitNoisePMF_apply_toReal, circuitNoisePMF_apply_toReal, circuitNoisePMF_apply_toReal,
    Fin.prod_univ_add]

/-- A matrix `M` is a nonzero scalar multiple of a non-identity phaseless Pauli operator
(the projective meaning of $\Phi_b^\dagger(s) \in \hat{\mathsf{P}}_n \setminus \{\mathbb{I}\}$
in `main.tex:395, 403, 447`). -/
def IsNonIdentityPauliMultiple {n : ℕ}
    (M : Matrix (QubitBasis n) (QubitBasis n) ℂ) : Prop :=
  ∃ s : PhaselessPauli n, s ≠ 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ M = c • s.toMatrix

namespace NoisyCliffordResetCircuit

variable {n : ℕ}

/-- Drop the last forward layer of a `(d + 1)`-layer circuit. -/
def init {d : ℕ} (C : NoisyCliffordResetCircuit n (d + 1)) : NoisyCliffordResetCircuit n d :=
  ⟨Fin.init C.layers⟩

/-- Restrict a `(d₁ + d₂)`-layer circuit to its first `d₁` forward layers. -/
def takePrefix {d₁ d₂ : ℕ} (C : NoisyCliffordResetCircuit n (d₁ + d₂)) :
    NoisyCliffordResetCircuit n d₁ :=
  ⟨fun i ↦ C.layers (Fin.castAdd d₂ i)⟩

/-- Restrict a `(d₁ + d₂)`-layer circuit to its last `d₂` forward layers. -/
def dropPrefix {d₁ d₂ : ℕ} (C : NoisyCliffordResetCircuit n (d₁ + d₂)) :
    NoisyCliffordResetCircuit n d₂ :=
  ⟨fun j ↦ C.layers (Fin.natAdd d₁ j)⟩

/-- Overall noisy channel $\Phi$ produced by `C` with depolarizing noise strength `γ`. -/
noncomputable def circuitChannel : ∀ {d : ℕ}, NoisyCliffordResetCircuit n d → ℝ →
    Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ
  | 0, _, _ => LinearMap.id
  | d + 1, C, γ =>
    (depolLayer γ).comp ((layerChannel (C.layers (Fin.last d))).comp (C.init.circuitChannel γ))

/-- On a `0`-layer circuit, `circuitChannel` is the identity channel. -/
@[simp] theorem circuitChannel_zero (C : NoisyCliffordResetCircuit n 0) (γ : ℝ)
    (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    C.circuitChannel γ ρ = ρ := by rfl

/-- One-layer recursion for `circuitChannel`. -/
theorem circuitChannel_succ {d : ℕ} (C : NoisyCliffordResetCircuit n (d + 1)) (γ : ℝ)
    (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    C.circuitChannel γ ρ =
      depolLayer γ (layerChannel (C.layers (Fin.last d)) (C.init.circuitChannel γ ρ)) := by rfl

/-- Deterministic channel realization $\Phi_b$ for error-bit configuration `b` (`main.tex:343`). -/
noncomputable def sampledChannel : ∀ {d : ℕ}, NoisyCliffordResetCircuit n d →
    (Fin d → Fin n → Bool) →
    Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ
  | 0, _, _ => LinearMap.id
  | d + 1, C, b =>
    (depolErrorMask (b (Fin.last d))).comp
      ((layerChannel (C.layers (Fin.last d))).comp (C.init.sampledChannel (Fin.init b)))

/-- Hilbert–Schmidt adjoint $\Phi_b^\dagger$ of the deterministic realization $\Phi_b$. -/
noncomputable def sampledAdjoint : ∀ {d : ℕ}, NoisyCliffordResetCircuit n d →
    (Fin d → Fin n → Bool) →
    Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ
  | 0, _, _ => LinearMap.id
  | d + 1, C, b =>
    (C.init.sampledAdjoint (Fin.init b)).comp
      ((layerAdjoint (C.layers (Fin.last d))).comp (depolErrorMask (b (Fin.last d))))

/-- `C.sampledAdjoint b` is the Hilbert–Schmidt adjoint of `C.sampledChannel b`. -/
theorem isChannelAdjoint_sampledChannel :
    ∀ {d : ℕ} (C : NoisyCliffordResetCircuit n d) (b : Fin d → Fin n → Bool),
      IsChannelAdjoint (C.sampledChannel b) (C.sampledAdjoint b)
  | 0, _, _ => isChannelAdjoint_id
  | d + 1, C, b =>
    (isChannelAdjoint_depolErrorMask (b (Fin.last d))).comp
      ((isChannelAdjoint_layerChannel (C.layers (Fin.last d))).comp
        (isChannelAdjoint_sampledChannel C.init (Fin.init b)))

/-- `C.sampledChannel b` preserves density matrices. -/
theorem isDensityMatrix_sampledChannel :
    ∀ {d : ℕ} (C : NoisyCliffordResetCircuit n d) (b : Fin d → Fin n → Bool)
      {σ : Matrix (QubitBasis n) (QubitBasis n) ℂ},
      IsDensityMatrix σ → IsDensityMatrix (C.sampledChannel b σ)
  | 0, _, _, _, hσ => hσ
  | d + 1, C, b, _, hσ =>
    isDensityMatrix_depolErrorMask (b (Fin.last d))
      (isDensityMatrix_layerChannel (C.layers (Fin.last d))
        (isDensityMatrix_sampledChannel C.init (Fin.init b) hσ))

/-- `C.circuitChannel γ` preserves density matrices for `γ ∈ [0, 1]`. -/
theorem isDensityMatrix_circuitChannel :
    ∀ {d : ℕ} (C : NoisyCliffordResetCircuit n d) (γ : Set.Icc (0 : ℝ) 1)
      {σ : Matrix (QubitBasis n) (QubitBasis n) ℂ},
      IsDensityMatrix σ → IsDensityMatrix (C.circuitChannel (γ : ℝ) σ)
  | 0, _, _, _, hσ => hσ
  | d + 1, C, γ, _, hσ =>
    isDensityMatrix_depolLayer γ
      (isDensityMatrix_layerChannel (C.layers (Fin.last d))
        (isDensityMatrix_circuitChannel C.init γ hσ))

/-- `C.circuitChannel γ` preserves trace. -/
theorem trace_circuitChannel :
    ∀ {d : ℕ} (C : NoisyCliffordResetCircuit n d) (γ : Set.Icc (0 : ℝ) 1)
      (Δ : Matrix (QubitBasis n) (QubitBasis n) ℂ),
      (C.circuitChannel (γ : ℝ) Δ).trace = Δ.trace
  | 0, _, _, _ => rfl
  | d + 1, C, γ, Δ => by
    simp only [circuitChannel, LinearMap.comp_apply]
    rw [trace_depolLayer, trace_layerChannel, trace_circuitChannel C.init γ Δ]

/-- `C.circuitChannel γ` preserves Hermiticity. -/
theorem isHermitian_circuitChannel :
    ∀ {d : ℕ} (C : NoisyCliffordResetCircuit n d) (γ : Set.Icc (0 : ℝ) 1)
      {Δ : Matrix (QubitBasis n) (QubitBasis n) ℂ},
      Δ.IsHermitian → (C.circuitChannel (γ : ℝ) Δ).IsHermitian
  | 0, _, _, _, hΔ => hΔ
  | d + 1, C, γ, _, hΔ =>
    isHermitian_depolLayer γ
      (isHermitian_layerChannel (C.layers (Fin.last d))
        (isHermitian_circuitChannel C.init γ hΔ))

/-- `C.sampledAdjoint b` is unital ($\Phi_b^\dagger(I) = I$). -/
theorem sampledAdjoint_one :
    ∀ {d : ℕ} (C : NoisyCliffordResetCircuit n d) (b : Fin d → Fin n → Bool),
      C.sampledAdjoint b 1 = 1
  | 0, _, _ => rfl
  | d + 1, C, b => by
    simp only [sampledAdjoint, LinearMap.comp_apply, depolErrorMask_one, layerAdjoint_one,
      sampledAdjoint_one C.init (Fin.init b)]

/-- **Stochastic decomposition of the noisy circuit** (`main.tex:345`):
$\Phi(\sigma) = \mathbf{E}_{b} \Phi_b(\sigma)$. -/
theorem circuitChannel_eq_expect_sampledChannel :
    ∀ {d : ℕ} (C : NoisyCliffordResetCircuit n d) (γ : Set.Icc (0 : ℝ) 1)
      (σ : Matrix (QubitBasis n) (QubitBasis n) ℂ),
      C.circuitChannel (γ : ℝ) σ =
        ∑ b : Fin d → Fin n → Bool,
          ((circuitNoisePMF n d γ b).toReal : ℂ) • C.sampledChannel b σ
  | 0, C, γ, σ => by
    have huniq : Unique (Fin 0 → Fin n → Bool) := inferInstance
    rw [Fintype.sum_unique]
    simp [circuitChannel, sampledChannel, circuitNoisePMF_apply_toReal]
  | d + 1, C, γ, σ => by
    simp only [circuitChannel, LinearMap.comp_apply]
    rw [circuitChannel_eq_expect_sampledChannel C.init γ σ,
      depolLayer_eq_sum_depolErrorMask γ]
    simp only [map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    rw [Fintype.sum_equiv (finSuccEquiv d)
      (fun b ↦ ((circuitNoisePMF n (d + 1) γ b).toReal : ℂ) • C.sampledChannel b σ)
      (fun p ↦ ((circuitNoisePMF n d γ p.1).toReal : ℂ) •
        (((layerNoisePMF n γ p.2).toReal : ℂ) •
          depolErrorMask p.2 (layerChannel (C.layers (Fin.last d))
            (C.init.sampledChannel p.1 σ))))
      (fun b ↦ by
        simp only [finSuccEquiv, Equiv.coe_fn_mk, circuitNoisePMF_succ_toReal, sampledChannel,
          LinearMap.comp_apply, Complex.ofReal_mul, smul_smul])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
    simp only [smul_smul]
    congr 1
    ring

/-- Splitting `sampledAdjoint` across `d₁ + d₂` layers: the last `d₂` forward layers act FIRST in
the adjoint, followed by the first `d₁` forward layers. -/
theorem sampledAdjoint_add {d₁ : ℕ} :
    ∀ {d₂ : ℕ} (C : NoisyCliffordResetCircuit n (d₁ + d₂))
      (b : Fin (d₁ + d₂) → Fin n → Bool) (X : Matrix (QubitBasis n) (QubitBasis n) ℂ),
      C.sampledAdjoint b X =
        C.takePrefix.sampledAdjoint (fun i ↦ b (Fin.castAdd d₂ i))
          (C.dropPrefix.sampledAdjoint (fun j ↦ b (Fin.natAdd d₁ j)) X)
  | 0, C, b, X => by
    simp only [sampledAdjoint, LinearMap.id_apply]
    rfl
  | d₂ + 1, C, b, X => by
    simp only [sampledAdjoint, LinearMap.comp_apply]
    change (C.init.sampledAdjoint (Fin.init b))
      ((layerAdjoint (C.layers (Fin.last (d₁ + d₂))))
        ((depolErrorMask (b (Fin.last (d₁ + d₂)))) X)) = _
    have hinit := sampledAdjoint_add (d₁ := d₁) (d₂ := d₂) C.init (Fin.init b)
      (layerAdjoint (C.layers (Fin.last (d₁ + d₂))) (depolErrorMask (b (Fin.last (d₁ + d₂))) X))
    rw [hinit]
    have htake : C.init.takePrefix = C.takePrefix := by
      ext i
      simp [init, takePrefix, Fin.init, Fin.castSucc_castAdd]
    have hdrop : C.dropPrefix.init = C.init.dropPrefix := by
      ext j
      simp [init, dropPrefix, Fin.init, Fin.castSucc_natAdd]
    have hb1 : (fun i : Fin d₁ ↦ Fin.init b (Fin.castAdd d₂ i)) =
        (fun i : Fin d₁ ↦ b (Fin.castAdd (d₂ + 1) i)) := by
      funext i; simp [Fin.init, Fin.castSucc_castAdd]
    have hb2 : (fun j : Fin d₂ ↦ Fin.init b (Fin.natAdd d₁ j)) =
        Fin.init (fun j : Fin (d₂ + 1) ↦ b (Fin.natAdd d₁ j)) := by
      funext j; simp [Fin.init, Fin.castSucc_natAdd]
    have hlast_layer : C.dropPrefix.layers (Fin.last d₂) = C.layers (Fin.last (d₁ + d₂)) := by
      simp [dropPrefix, Fin.natAdd_last]
    have hlast_b : b (Fin.natAdd d₁ (Fin.last d₂)) = b (Fin.last (d₁ + d₂)) := by
      simp [Fin.natAdd_last]
    rw [htake, ← hdrop, hb1, hb2, hlast_layer, hlast_b]

/-! ### Symbolic projective Pauli adjoint and noiseless trajectory -/

/-- Depolarizing error filter on a phaseless Pauli: maps `s` to `none` if any qubit in
`s.support` suffers a depolarization error `e q = true`, and to `some s` otherwise. -/
def depolPauliFilter (e : Fin n → Bool) (s : PhaselessPauli n) : Option (PhaselessPauli n) :=
  if ∃ q ∈ s.support, e q = true then none else some s

/-- Symbolic projective Pauli action of $\Phi_b^\dagger$. -/
noncomputable def sampledPauliAdjoint : ∀ {d : ℕ}, NoisyCliffordResetCircuit n d →
    (Fin d → Fin n → Bool) → PhaselessPauli n → Option (PhaselessPauli n)
  | 0, _, _, s => some s
  | d + 1, C, b, s =>
    ((depolPauliFilter (b (Fin.last d)) s).bind
      (layerPauliAdjoint (C.layers (Fin.last d)))).bind
      (C.init.sampledPauliAdjoint (Fin.init b))

/-- Scalar coefficient accompanying `C.sampledPauliAdjoint b s`. -/
noncomputable def sampledPauliAdjointCoeff : ∀ {d : ℕ}, NoisyCliffordResetCircuit n d →
    (Fin d → Fin n → Bool) → PhaselessPauli n → ℂ
  | 0, _, _, _ => 1
  | d + 1, C, b, s =>
    match depolPauliFilter (b (Fin.last d)) s with
    | none => 0
    | some _ =>
      match layerPauliAdjoint (C.layers (Fin.last d)) s with
      | none => 0
      | some t =>
        layerPauliAdjointCoeff (C.layers (Fin.last d)) s *
          C.init.sampledPauliAdjointCoeff (Fin.init b) t

/-- Matrix action of $\Phi_b^\dagger$ on `s.toMatrix` matches `C.sampledPauliAdjoint b s`
(`main.tex:395`). -/
theorem sampledAdjoint_pauliMatrix :
    ∀ {d : ℕ} (C : NoisyCliffordResetCircuit n d) (b : Fin d → Fin n → Bool)
      (s : PhaselessPauli n),
      C.sampledAdjoint b s.toMatrix =
        match C.sampledPauliAdjoint b s with
        | none => 0
        | some s' => C.sampledPauliAdjointCoeff b s • s'.toMatrix
  | 0, _, _, s => by
    simp [sampledAdjoint, sampledPauliAdjoint, sampledPauliAdjointCoeff]
  | d + 1, C, b, s => by
    simp only [sampledAdjoint, LinearMap.comp_apply, sampledPauliAdjoint, sampledPauliAdjointCoeff,
      depolErrorMask_pauliMatrix, depolPauliFilter]
    by_cases hex : ∃ q ∈ s.support, b (Fin.last d) q = true
    · simp [hex]
    · simp only [hex, ite_false, Option.bind_some, layerAdjoint_pauliMatrix]
      cases hlay : layerPauliAdjoint (C.layers (Fin.last d)) s with
      | none => simp
      | some t =>
        simp only [Option.bind_some, map_smul, sampledAdjoint_pauliMatrix C.init (Fin.init b) t]
        cases hrest : C.init.sampledPauliAdjoint (Fin.init b) t with
        | none => simp
        | some s' => rw [smul_smul]

/-- Whenever `C.sampledPauliAdjoint b s = some s'`, the accompanying scalar is nonzero. -/
theorem sampledPauliAdjointCoeff_ne_zero :
    ∀ {d : ℕ} (C : NoisyCliffordResetCircuit n d) (b : Fin d → Fin n → Bool)
      {s s' : PhaselessPauli n},
      C.sampledPauliAdjoint b s = some s' → C.sampledPauliAdjointCoeff b s ≠ 0
  | 0, _, _, _, _, _ => one_ne_zero
  | d + 1, C, b, s, s', h => by
    simp only [sampledPauliAdjoint, depolPauliFilter] at h
    simp only [sampledPauliAdjointCoeff, depolPauliFilter]
    by_cases hex : ∃ q ∈ s.support, b (Fin.last d) q = true
    · simp [hex] at h
    · simp only [hex, ite_false, Option.bind_some] at h ⊢
      cases hlay : layerPauliAdjoint (C.layers (Fin.last d)) s with
      | none => simp [hlay] at h
      | some t =>
        rw [hlay, Option.bind_some] at h
        exact mul_ne_zero (layerPauliAdjointCoeff_ne_zero _ hlay)
          (sampledPauliAdjointCoeff_ne_zero C.init (Fin.init b) h)

/-- `C.sampledPauliAdjoint b` on a `0`-layer circuit is the identity map `some`. -/
@[simp] theorem sampledPauliAdjoint_zero (C : NoisyCliffordResetCircuit n 0)
    (b : Fin 0 → Fin n → Bool) (s : PhaselessPauli n) :
    C.sampledPauliAdjoint b s = some s := by rfl

/-- `C.sampledPauliAdjoint b` preserves the identity Pauli `1`. -/
theorem sampledPauliAdjoint_one :
    ∀ {d : ℕ} (C : NoisyCliffordResetCircuit n d) (b : Fin d → Fin n → Bool),
      C.sampledPauliAdjoint b 1 = some 1
  | 0, _, _ => rfl
  | d + 1, C, b => by
    simp [sampledPauliAdjoint, depolPauliFilter, layerPauliAdjoint_one,
      sampledPauliAdjoint_one C.init (Fin.init b)]

/-- Splitting `sampledPauliAdjoint` across `d₁ + d₂` layers. -/
theorem sampledPauliAdjoint_add {d₁ : ℕ} :
    ∀ {d₂ : ℕ} (C : NoisyCliffordResetCircuit n (d₁ + d₂))
      (b : Fin (d₁ + d₂) → Fin n → Bool) (s : PhaselessPauli n),
      C.sampledPauliAdjoint b s =
        (C.dropPrefix.sampledPauliAdjoint (fun j ↦ b (Fin.natAdd d₁ j)) s).bind
          (C.takePrefix.sampledPauliAdjoint (fun i ↦ b (Fin.castAdd d₂ i)))
  | 0, C, b, s => by
    simp only [sampledPauliAdjoint, Option.bind_some]
    rfl
  | d₂ + 1, C, b, s => by
    simp only [sampledPauliAdjoint]
    have hlast_layer : C.dropPrefix.layers (Fin.last d₂) = C.layers (Fin.last (d₁ + d₂)) := by
      simp [dropPrefix, Fin.natAdd_last]
    have hlast_b : b (Fin.natAdd d₁ (Fin.last d₂)) = b (Fin.last (d₁ + d₂)) := by
      simp [Fin.natAdd_last]
    rw [hlast_layer, hlast_b]
    cases h1 : (depolPauliFilter (b (Fin.last (d₁ + d₂))) s).bind
        (layerPauliAdjoint (C.layers (Fin.last (d₁ + d₂)))) with
    | none => simp
    | some t =>
      simp only [Option.bind_some]
      have hrec := sampledPauliAdjoint_add (d₁ := d₁) (d₂ := d₂) C.init (Fin.init b) t
      rw [hrec]
      have htake : C.init.takePrefix = C.takePrefix := by
        ext i; simp [init, takePrefix, Fin.init, Fin.castSucc_castAdd]
      have hdrop : C.dropPrefix.init = C.init.dropPrefix := by
        ext j; simp [init, dropPrefix, Fin.init, Fin.castSucc_natAdd]
      have hb1 : (fun i : Fin d₁ ↦ Fin.init b (Fin.castAdd d₂ i)) =
          (fun i : Fin d₁ ↦ b (Fin.castAdd (d₂ + 1) i)) := by
        funext i; simp [Fin.init, Fin.castSucc_castAdd]
      have hb2 : (fun j : Fin d₂ ↦ Fin.init b (Fin.natAdd d₁ j)) =
          Fin.init (fun j : Fin (d₂ + 1) ↦ b (Fin.natAdd d₁ j)) := by
        funext j; simp [Fin.init, Fin.castSucc_natAdd]
      rw [htake, ← hdrop, hb1, hb2]

/-- Equivalence between `IsNonIdentityPauliMultiple (C.sampledAdjoint b s.toMatrix)` and
the symbolic adjoint returning `some s'` with `s' ≠ 1`. -/
theorem isNonIdentityPauliMultiple_sampledAdjoint_iff {d : ℕ}
    (C : NoisyCliffordResetCircuit n d) (b : Fin d → Fin n → Bool) (s : PhaselessPauli n) :
    IsNonIdentityPauliMultiple (C.sampledAdjoint b s.toMatrix) ↔
      ∃ s' : PhaselessPauli n, s' ≠ 1 ∧ C.sampledPauliAdjoint b s = some s' := by
  rw [C.sampledAdjoint_pauliMatrix b s]
  constructor
  · rintro ⟨t, ht1, c, hc0, heq⟩
    cases hp : C.sampledPauliAdjoint b s with
    | none =>
      rw [hp] at heq
      have : c • t.toMatrix = 0 := heq.symm
      rw [smul_eq_zero] at this
      exact absurd (this.resolve_left hc0) t.toMatrix_ne_zero
    | some s' =>
      rw [hp] at heq
      dsimp only at heq
      have htr : ((C.sampledPauliAdjointCoeff b s • s'.toMatrix) * t.toMatrix).trace =
          ((c • t.toMatrix) * t.toMatrix).trace := by rw [heq]
      simp only [Matrix.smul_mul, trace_smul, PhaselessPauli.trace_toMatrix_mul, ite_true,
        smul_eq_mul] at htr
      have hst : s' = t := by
        by_contra hne
        simp only [hne, ite_false, mul_zero] at htr
        exact hc0 ((mul_eq_zero.mp htr.symm).resolve_right (pow_ne_zero n (by norm_num)))
      exact ⟨s', hst.symm ▸ ht1, rfl⟩
  · rintro ⟨s', hs'1, hp⟩
    rw [hp]
    exact ⟨s', hs'1, C.sampledPauliAdjointCoeff b s,
      C.sampledPauliAdjointCoeff_ne_zero b hp, rfl⟩

/-- `C.sampledAdjoint b s.toMatrix ≠ 0` if and only if `C.sampledPauliAdjoint b s ≠ none`. -/
theorem sampledAdjoint_pauliMatrix_ne_zero_iff {d : ℕ}
    (C : NoisyCliffordResetCircuit n d) (b : Fin d → Fin n → Bool) (s : PhaselessPauli n) :
    C.sampledAdjoint b s.toMatrix ≠ 0 ↔ C.sampledPauliAdjoint b s ≠ none := by
  rw [C.sampledAdjoint_pauliMatrix b s]
  cases hp : C.sampledPauliAdjoint b s with
  | none => simp
  | some s' =>
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, iff_true, smul_eq_zero, not_or]
    exact ⟨C.sampledPauliAdjointCoeff_ne_zero b hp, s'.toMatrix_ne_zero⟩

/-! ### Noiseless adjoint trajectory, exact survival criterion, and Definition 3.2 -/

/-- Final symbolic output of the noiseless adjoint circuit (all error bits `false`). -/
noncomputable def noiselessAdjointFinal : ∀ {d : ℕ}, NoisyCliffordResetCircuit n d →
    PhaselessPauli n → Option (PhaselessPauli n)
  | 0, _, s => some s
  | d + 1, C, s =>
    (layerPauliAdjoint (C.layers (Fin.last d)) s).bind C.init.noiselessAdjointFinal

/-- Intermediate Pauli state after the first `i` noiseless adjoint layers (right before
depolarizing error layer `Fin.rev i` acts). -/
noncomputable def noiselessAdjointState : ∀ {d : ℕ}, NoisyCliffordResetCircuit n d →
    Fin d → PhaselessPauli n → Option (PhaselessPauli n)
  | 0, _, i, _ => i.elim0
  | d + 1, C, i, s =>
    Fin.cases (some s)
      (fun j ↦ (layerPauliAdjoint (C.layers (Fin.last d)) s).bind (C.init.noiselessAdjointState j))
      i

/-- `noiselessAdjointState` at step `0` is `some s`. -/
@[simp] theorem noiselessAdjointState_zero {d : ℕ} (C : NoisyCliffordResetCircuit n (d + 1))
    (s : PhaselessPauli n) :
    C.noiselessAdjointState 0 s = some s := by rfl

/-- `noiselessAdjointState` at step `j.succ`. -/
@[simp] theorem noiselessAdjointState_succ {d : ℕ} (C : NoisyCliffordResetCircuit n (d + 1))
    (j : Fin d) (s : PhaselessPauli n) :
    C.noiselessAdjointState j.succ s =
      (layerPauliAdjoint (C.layers (Fin.last d)) s).bind (C.init.noiselessAdjointState j) := by rfl

/-- Suffix of the noiseless adjoint circuit starting from adjoint step `i : Fin d`. -/
noncomputable def noiselessAdjointSuffix : ∀ {d : ℕ}, NoisyCliffordResetCircuit n d →
    Fin d → PhaselessPauli n → Option (PhaselessPauli n)
  | 0, _, i, _ => i.elim0
  | _ + 1, C, i, p =>
    Fin.cases (C.noiselessAdjointFinal p) (fun j ↦ C.init.noiselessAdjointSuffix j p) i

/-- Composition of prefix and suffix of the noiseless adjoint trajectory at any step `i : Fin d`:
if `C.noiselessAdjointState i s = some p`, then `C.noiselessAdjointSuffix i p =
C.noiselessAdjointFinal s`. -/
theorem noiselessAdjointSuffix_of_state :
    ∀ {d : ℕ} (C : NoisyCliffordResetCircuit n d) (i : Fin d) {s p : PhaselessPauli n},
      C.noiselessAdjointState i s = some p →
      C.noiselessAdjointSuffix i p = C.noiselessAdjointFinal s
  | 0, _, i, _, _, _ => i.elim0
  | d + 1, C, i, s, p, h => by
    refine Fin.cases ?_ (fun j ↦ ?_) i h
    · intro h0
      simp only [noiselessAdjointState_zero, Option.some.injEq] at h0
      subst h0
      rfl
    · intro hj
      simp only [noiselessAdjointState_succ] at hj
      simp only [noiselessAdjointSuffix, Fin.cases_succ, noiselessAdjointFinal]
      cases hlay : layerPauliAdjoint (C.layers (Fin.last d)) s with
      | none => simp [hlay] at hj
      | some t =>
        rw [hlay] at hj
        simp only [Option.bind_some] at hj ⊢
        exact noiselessAdjointSuffix_of_state C.init j hj

/-- Exact characterization of `C.sampledPauliAdjoint b s`: it equals `C.noiselessAdjointFinal s`
iff no depolarizing error hits the support of any intermediate noiseless Pauli state, and `none`
otherwise. -/
theorem sampledPauliAdjoint_eq_ite :
    ∀ {d : ℕ} (C : NoisyCliffordResetCircuit n d) (b : Fin d → Fin n → Bool)
      (s : PhaselessPauli n),
      C.sampledPauliAdjoint b s =
        if ∀ i : Fin d, ∀ p : PhaselessPauli n,
            C.noiselessAdjointState i s = some p → ∀ q ∈ p.support, b (Fin.rev i) q = false
        then C.noiselessAdjointFinal s
        else none
  | 0, C, b, s => by
    simp [sampledPauliAdjoint, noiselessAdjointFinal]
  | d + 1, C, b, s => by
    simp only [sampledPauliAdjoint, depolPauliFilter, noiselessAdjointFinal]
    by_cases hex : ∃ q ∈ s.support, b (Fin.last d) q = true
    · simp only [hex, ite_true, Option.bind_none]
      symm
      rw [ite_eq_right]
      intro hall
      exfalso
      rcases hex with ⟨q, hq, hbq⟩
      have h0 := hall 0 s rfl q hq
      simp only [Fin.rev_zero] at h0
      rw [h0] at hbq
      exact Bool.false_ne_true hbq
    · simp only [hex, ite_false, Option.bind_some]
      cases hlay : layerPauliAdjoint (C.layers (Fin.last d)) s with
      | none =>
        simp only [Option.bind_none]
        split_ifs <;> rfl
      | some t =>
        simp only [Option.bind_some]
        rw [sampledPauliAdjoint_eq_ite C.init (Fin.init b) t]
        have hiff :
            (∀ j : Fin d, ∀ p : PhaselessPauli n,
              C.init.noiselessAdjointState j t = some p →
                ∀ q ∈ p.support, Fin.init b (Fin.rev j) q = false) ↔
            (∀ i : Fin (d + 1), ∀ p : PhaselessPauli n,
              C.noiselessAdjointState i s = some p →
                ∀ q ∈ p.support, b (Fin.rev i) q = false) := by
          constructor
          · intro hj i p hp q hq
            refine Fin.cases ?_ (fun j ↦ ?_) i hp
            · intro h0
              simp only [noiselessAdjointState_zero, Option.some.injEq] at h0
              subst h0
              simp only [Fin.rev_zero]
              by_contra hne
              have hbt : b (Fin.last d) q = true := by
                cases hb : b (Fin.last d) q <;> simp_all
              exact hex ⟨q, hq, hbt⟩
            · intro hsucc
              simp only [noiselessAdjointState_succ, hlay, Option.bind_some] at hsucc
              have hrev : Fin.rev j.succ = (Fin.rev j).castSucc := by
                ext
                simp [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
              rw [hrev]
              exact hj j p hsucc q hq
          · intro hall j p hp q hq
            have hsucc : C.noiselessAdjointState j.succ s = some p := by
              simp [noiselessAdjointState_succ, hlay, hp]
            have hrev : Fin.rev j.succ = (Fin.rev j).castSucc := by
              ext
              simp [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
            have h := hall j.succ p hsucc q hq
            simpa [Fin.init, hrev] using h
        by_cases hcond : ∀ j : Fin d, ∀ p : PhaselessPauli n,
            C.init.noiselessAdjointState j t = some p →
              ∀ q ∈ p.support, Fin.init b (Fin.rev j) q = false
        · have hcond' := hiff.mp hcond
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
            ite_eq_left_of_eq_true _ _ (eq_true hcond')]
        · have hcond' : ¬ ∀ i : Fin (d + 1), ∀ p : PhaselessPauli n,
              C.noiselessAdjointState i s = some p →
                ∀ q ∈ p.support, b (Fin.rev i) q = false := fun h ↦ hcond (hiff.mpr h)
          rw [ite_eq_right (fun hc ↦ absurd hc hcond),
            ite_eq_right (fun hc ↦ absurd hc hcond')]

/-- If the noiseless adjoint trajectory finishes at `some y`, then every intermediate state is
`some p` (never `none`). -/
theorem exists_noiselessAdjointState_of_final_eq_some :
    ∀ {d : ℕ} (C : NoisyCliffordResetCircuit n d) {s y : PhaselessPauli n},
      C.noiselessAdjointFinal s = some y →
      ∀ i : Fin d, ∃ p : PhaselessPauli n, C.noiselessAdjointState i s = some p
  | 0, _, _, _, _, i => i.elim0
  | d + 1, C, s, y, hfin, i => by
    simp only [noiselessAdjointFinal] at hfin
    cases hlay : layerPauliAdjoint (C.layers (Fin.last d)) s with
    | none => simp [hlay] at hfin
    | some t =>
      rw [hlay, Option.bind_some] at hfin
      refine Fin.cases ⟨s, rfl⟩ (fun j ↦ ?_) i
      simpa [noiselessAdjointState_succ, hlay] using
        exists_noiselessAdjointState_of_final_eq_some C.init hfin j

/-- If the identity Pauli `1` is reached at any intermediate step, the final noiseless output is
`some 1`. -/
theorem noiselessAdjointFinal_eq_one_of_state_eq_one :
    ∀ {d : ℕ} (C : NoisyCliffordResetCircuit n d) {s : PhaselessPauli n} (i : Fin d),
      C.noiselessAdjointState i s = some 1 → C.noiselessAdjointFinal s = some 1
  | 0, _, _, i, _ => i.elim0
  | d + 1, C, s, i, hi => by
    have h1 : ∀ {k : ℕ} (D : NoisyCliffordResetCircuit n k),
        D.noiselessAdjointFinal 1 = some 1 := by
      intro k D
      induction k with
      | zero => rfl
      | succ k ih =>
        simp [noiselessAdjointFinal, layerPauliAdjoint_one, ih D.init]
    have hsuf := C.noiselessAdjointSuffix_of_state i hi
    have hsuf_one : ∀ {k : ℕ} (D : NoisyCliffordResetCircuit n k) (j : Fin k),
        D.noiselessAdjointSuffix j 1 = some 1 := by
      intro k D j
      induction k with
      | zero => exact j.elim0
      | succ k ih =>
        refine Fin.cases (h1 D) (fun j' ↦ ih D.init j') j
    rw [← hsuf, hsuf_one C i]

/-- Weight of the intermediate Pauli at adjoint step `i : Fin d` (or `0` if already killed). -/
noncomputable def adjointStepWeight {d : ℕ} (C : NoisyCliffordResetCircuit n d)
    (i : Fin d) (s : PhaselessPauli n) : ℕ :=
  (C.noiselessAdjointState i s).elim 0 PhaselessPauli.weight

/-- Whenever `C.noiselessAdjointState i s = some p`, `C.adjointStepWeight i s = p.weight`. -/
theorem adjointStepWeight_of_some {d : ℕ} (C : NoisyCliffordResetCircuit n d)
    (i : Fin d) {s p : PhaselessPauli n} (h : C.noiselessAdjointState i s = some p) :
    C.adjointStepWeight i s = p.weight := by
  simp [adjointStepWeight, h]

/-- Total weight $\sum_{i=0}^{d-1} |s_i|$ along the noiseless adjoint trajectory of `s`. -/
noncomputable def totalAdjointWeight {d : ℕ} (C : NoisyCliffordResetCircuit n d)
    (s : PhaselessPauli n) : ℕ :=
  ∑ i : Fin d, C.adjointStepWeight i s

/-- Expansion of `C.totalAdjointWeight s` as a sum over `Fin d`. -/
theorem totalAdjointWeight_eq_sum {d : ℕ} (C : NoisyCliffordResetCircuit n d)
    (s : PhaselessPauli n) :
    C.totalAdjointWeight s = ∑ i : Fin d, C.adjointStepWeight i s := by rfl

/-- Minimum weight $\min_{i \in \mathrm{Fin}\,d} |\Phi^\dagger_{i \leftarrow}(s)|$ throughout the
adjoint circuit (defined as `s.weight` for `d = 0`). -/
noncomputable def minAdjointWeight {d : ℕ} (C : NoisyCliffordResetCircuit n d)
    (s : PhaselessPauli n) : ℕ :=
  if h : d = 0 then s.weight
  else
    (Finset.univ.image fun i : Fin d ↦ C.adjointStepWeight i s).min'
      (Finset.image_nonempty.mpr ⟨⟨0, Nat.pos_of_ne_zero h⟩, Finset.mem_univ _⟩)

/-- Every intermediate step weight is at least `C.minAdjointWeight s`. -/
theorem minAdjointWeight_le_adjointStepWeight {d : ℕ} (C : NoisyCliffordResetCircuit n d)
    (s : PhaselessPauli n) (i : Fin d) :
    C.minAdjointWeight s ≤ C.adjointStepWeight i s := by
  have hd : d ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  simp only [minAdjointWeight, hd, dite_false]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- If `w ≤ C.minAdjointWeight s`, then `w * d ≤ C.totalAdjointWeight s`. -/
theorem mul_depth_le_totalAdjointWeight {d w : ℕ} (C : NoisyCliffordResetCircuit n d)
    {s : PhaselessPauli n} (hw : w ≤ C.minAdjointWeight s) :
    w * d ≤ C.totalAdjointWeight s := by
  have hsum : ∑ _i : Fin d, w ≤ ∑ i : Fin d, C.adjointStepWeight i s :=
    Finset.sum_le_sum fun i _ ↦ hw.trans (C.minAdjointWeight_le_adjointStepWeight s i)
  simpa [totalAdjointWeight, Finset.sum_const, smul_eq_mul, mul_comm] using hsum

/-- **Definition 3.2** (`main.tex:428-434`): the subset $S_w(\Phi^\dagger, G)$ of Pauli operators
in `G` whose minimum weight throughout the adjoint circuit equals `w`. -/
noncomputable def weightSet {d : ℕ} (C : NoisyCliffordResetCircuit n d)
    (G : Finset (PhaselessPauli n)) (w : ℕ) : Finset (PhaselessPauli n) :=
  G.filter fun s ↦ C.minAdjointWeight s = w

/-- **Definition 3.2** (`main.tex:433`): $S_{\ge w}(\Phi^\dagger, G)$, operators in `G` with
minimum adjoint weight at least `w`. -/
noncomputable def weightGeSet {d : ℕ} (C : NoisyCliffordResetCircuit n d)
    (G : Finset (PhaselessPauli n)) (w : ℕ) : Finset (PhaselessPauli n) :=
  G.filter fun s ↦ w ≤ C.minAdjointWeight s

/-- **Definition 3.2** (`main.tex:433`): $S_{< w}(\Phi^\dagger, G)$, operators in `G` with
minimum adjoint weight strictly less than `w`. -/
noncomputable def weightLtSet {d : ℕ} (C : NoisyCliffordResetCircuit n d)
    (G : Finset (PhaselessPauli n)) (w : ℕ) : Finset (PhaselessPauli n) :=
  G.filter fun s ↦ C.minAdjointWeight s < w

/-- Membership characterization for `C.weightSet G w`. -/
theorem mem_weightSet_iff {d : ℕ} (C : NoisyCliffordResetCircuit n d)
    (G : Finset (PhaselessPauli n)) (w : ℕ) (s : PhaselessPauli n) :
    s ∈ C.weightSet G w ↔ s ∈ G ∧ C.minAdjointWeight s = w := by
  simp [weightSet]

/-- Membership characterization for `C.weightGeSet G w`. -/
theorem mem_weightGeSet_iff {d : ℕ} (C : NoisyCliffordResetCircuit n d)
    (G : Finset (PhaselessPauli n)) (w : ℕ) (s : PhaselessPauli n) :
    s ∈ C.weightGeSet G w ↔ s ∈ G ∧ w ≤ C.minAdjointWeight s := by
  simp [weightGeSet]

/-- Membership characterization for `C.weightLtSet G w`. -/
theorem mem_weightLtSet_iff {d : ℕ} (C : NoisyCliffordResetCircuit n d)
    (G : Finset (PhaselessPauli n)) (w : ℕ) (s : PhaselessPauli n) :
    s ∈ C.weightLtSet G w ↔ s ∈ G ∧ C.minAdjointWeight s < w := by
  simp [weightLtSet]

/-- `weightSet C G w` is contained in `weightGeSet C G w`. -/
theorem weightSet_subset_weightGeSet {d : ℕ} (C : NoisyCliffordResetCircuit n d)
    (G : Finset (PhaselessPauli n)) (w : ℕ) :
    C.weightSet G w ⊆ C.weightGeSet G w := by
  intro s hs
  simp only [weightSet, weightGeSet, Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, le_of_eq hs.2.symm⟩

end NoisyCliffordResetCircuit

end Papers.arxiv_2510_08451
