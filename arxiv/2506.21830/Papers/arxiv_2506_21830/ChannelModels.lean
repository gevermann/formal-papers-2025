module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew M. Lin, Bing-Ze Lu, "Optimizing
   Mixed Quantum Channels via Projected Gradient Dynamics", arXiv:2506.21830,
   https://arxiv.org/abs/2506.21830, DOI: https://doi.org/10.1007/s11128-025-04995-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2506_21830.Defs
public import Papers.arxiv_2506_21830.GradientFormula
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Quantum Channel Models, Fidelity, Choi Representation, and Multi-Pair Descent

This file develops the quantum-information structures and numerical-experiment models of
*Optimizing Mixed Quantum Channels via Projected Gradient Dynamics* (`arXiv:2506.21830`):

* density-matrix preservation of `mixedUnitaryChannel` and `mixedUnitaryChannelSimplex`;
* the qubit depolarizing channel `depolarizingChannel` using canonical
  `TauCeti.pauli` matrices, its embedding into `mixedUnitaryChannelSimplex`, and the concrete
  `p = 9 / 10` model from `Example 2`;
* quantum state fidelity `channelFidelity` (`F(σ, ρ) = (Tr √(√σ ρ √σ))^2`), including
  nonnegativity, unit fidelity on identical density matrices, unitary invariance, and the
  Cauchy-Schwarz trace bound `channelFidelity_le_mul_trace` (`channelFidelity_le_one`);
* the Choi matrix `choiMatrix` (`C(Φ) = ∑ k, vec(√p_k U_k) ...^*` via `Matrix.vec`),
  Hermiticity, positive semidefiniteness, trace, and the channel-Choi equivalence
  `choiMatrix_eq_iff_channel_eq` across arbitrary Kraus ranks;
* the multi-pair objective `multiChannelObj`, its gradient components
  `multiGradP`, `multiGradU`, its projected gradient flow `IsMultiDescentFlowSolution`,
  sum-to-constant and unitary invariance, exact partial derivatives, chain rule, and descent
  monotonicity (`multiChannelObj_antitoneOn_flow`, `multiChannelObj_antitoneOn_Ici_flow`).

## Source correspondence

* `\label{eq:optimization}`, `\label{eq:simplex}` (`main0303.tex:79-90`):
  `mixedUnitaryChannel_posSemidef`, `mixedUnitaryChannel_trace_eq`,
  `mixedUnitaryChannelSimplex_isDensityMatrix`.
* `\label{eq:depolar}` (`main0303.tex:93-95`, `817`): `depolarizingChannel`,
  `depolarizingSimplex`, `depolarizingUnitaries`,
  `depolarizingChannel_eq_mixedUnitaryChannelSimplex`, `example2_depolarizingChannel_eq`.
* Fidelity (`main0303.tex:100`): `channelFidelity`, `channelFidelity_nonneg`,
  `channelFidelity_self_eq_one`, `channelFidelity_unitary_conj`, `channelFidelity_le_mul_trace`,
  `channelFidelity_le_one`.
* Choi representation (`main0303.tex:684-687`): `choiMatrix`,
  `choiMatrix_eq_sqrt_outer`, `choiMatrix_posSemidef`, `choiMatrix_trace_of_unitary`,
  `choiMatrix_eq_iff_channel_eq`.
* `\label{eq:example1multi}` (`main0303.tex:699-706`, `776`): `multiChannelObj_eq_sum_channelObj`,
  `multiGradP`, `multiGradU`, `multiFlowField`, `IsMultiDescentFlowSolution`,
  `isMultiDescentFlowSolution_sum_p_const`, `isMultiDescentFlowSolution_unitary_mem`,
  `hasDerivAt_multiChannelObj_p`, `hasFDerivAt_multiChannelObj_U`,
  `multiChannelObj_antitoneOn_flow`, `multiChannelObj_antitoneOn_Ici_flow`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21830

open Complex Finset Matrix
open scoped Matrix.Norms.Frobenius ComplexConjugate ComplexOrder InnerProductSpace

/-! ### Density-matrix preservation of mixed-unitary channels -/

section DensityPreservation

/-- Mixed-unitary channels with nonnegative weights preserve positive semidefiniteness. -/
theorem mixedUnitaryChannel_posSemidef {n r : ℕ} {p : Fin r → ℝ} (hp : ∀ k, 0 ≤ p k)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.PosSemidef) :
    (mixedUnitaryChannel p U ρ).PosSemidef := by
  rw [mixedUnitaryChannel_def]
  refine Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_
  have hpk : (0 : ℂ) ≤ (p k : ℂ) := Complex.zero_le_real.mpr (hp k)
  exact (hρ.mul_mul_conjTranspose_same (U k)).smul hpk

/-- Trace scaling of a mixed-unitary channel over unitary Kraus operators. -/
theorem mixedUnitaryChannel_trace {n r : ℕ} (p : Fin r → ℝ)
    {U : Fin r → Matrix (Fin n) (Fin n) ℂ} (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (ρ : Matrix (Fin n) (Fin n) ℂ) :
    (mixedUnitaryChannel p U ρ).trace = (∑ k, (p k : ℂ)) * ρ.trace := by
  rw [mixedUnitaryChannel_def, Matrix.trace_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle]
  have hUk : (U k)ᴴ * U k = 1 := by
    simpa only [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp (hU k))
  rw [hUk, Matrix.one_mul]

/-- Mixed-unitary channels with weights summing to `1` preserve the trace. -/
theorem mixedUnitaryChannel_trace_eq {n r : ℕ} (p : Fin r → ℝ)
    {U : Fin r → Matrix (Fin n) (Fin n) ℂ} (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hsum : ∑ k, p k = 1) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    (mixedUnitaryChannel p U ρ).trace = ρ.trace := by
  rw [mixedUnitaryChannel_trace p hU ρ, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]

/-- Mixed-unitary channels preserve density matrices (`Matrix.IsDensityMatrix`). -/
theorem mixedUnitaryChannel_isDensityMatrix {n r : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.IsDensityMatrix) {p : Fin r → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    {U : Fin r → Matrix (Fin n) (Fin n) ℂ} (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (mixedUnitaryChannel p U ρ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff] at hρ ⊢
  exact ⟨mixedUnitaryChannel_posSemidef hp U hρ.1,
    (mixedUnitaryChannel_trace_eq p hU hsum ρ).trans hρ.2⟩

/-- Simplex-parameterized mixed-unitary channels preserve density matrices. -/
theorem mixedUnitaryChannelSimplex_isDensityMatrix {n r : ℕ}
    (p : Convexity.StdSimplex ℝ (Fin r)) (U : Fin r → Matrix.unitaryGroup (Fin n) ℂ)
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsDensityMatrix) :
    (mixedUnitaryChannelSimplex p U ρ).IsDensityMatrix := by
  rw [mixedUnitaryChannelSimplex_def]
  exact mixedUnitaryChannel_isDensityMatrix hρ (fun k ↦ p.weights_nonneg k)
    p.total_of_fintype (fun k ↦ (U k).prop)

end DensityPreservation

/-! ### Pauli matrices and the depolarizing channel (`\label{eq:depolar}`, `Example 2`) -/

section DepolarizingChannel

theorem pauli_mem_unitaryGroup {x : Fin 3 → ℝ} (hx : x ⬝ᵥ x = 1) :
    TauCeti.pauli x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change TauCeti.pauli x * (TauCeti.pauli x)ᴴ = 1
  rw [(TauCeti.isHermitian_pauli x).eq, TauCeti.pauli_mul_self, hx, Complex.ofReal_one, one_smul]

theorem pauliX_unitary :
    TauCeti.pauli ![1, 0, 0] ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  pauli_mem_unitaryGroup (by norm_num [dotProduct, Fin.sum_univ_three])

theorem pauliY_unitary :
    TauCeti.pauli ![0, 1, 0] ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  pauli_mem_unitaryGroup (by norm_num [dotProduct, Fin.sum_univ_three])

theorem pauliZ_unitary :
    TauCeti.pauli ![0, 0, 1] ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  pauli_mem_unitaryGroup (by norm_num [dotProduct, Fin.sum_univ_three])

/-- Single-qubit depolarizing channel `\label{eq:depolar}` (`main0303.tex:93-95`). -/
def depolarizingChannel (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ +
    ((p / 3 : ℝ) : ℂ) •
      (TauCeti.pauli ![1, 0, 0] * ρ * TauCeti.pauli ![1, 0, 0] +
       TauCeti.pauli ![0, 1, 0] * ρ * TauCeti.pauli ![0, 1, 0] +
       TauCeti.pauli ![0, 0, 1] * ρ * TauCeti.pauli ![0, 0, 1])

theorem depolarizingChannel_def (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    depolarizingChannel p ρ = ((1 - p : ℝ) : ℂ) • ρ +
      ((p / 3 : ℝ) : ℂ) •
        (TauCeti.pauli ![1, 0, 0] * ρ * TauCeti.pauli ![1, 0, 0] +
         TauCeti.pauli ![0, 1, 0] * ρ * TauCeti.pauli ![0, 1, 0] +
         TauCeti.pauli ![0, 0, 1] * ρ * TauCeti.pauli ![0, 0, 1]) := by
  rfl

@[simp]
theorem depolarizingChannel_apply (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    depolarizingChannel p ρ i j =
      ((1 - p : ℝ) : ℂ) * ρ i j +
        ((p / 3 : ℝ) : ℂ) *
          ((TauCeti.pauli ![1, 0, 0] * ρ * TauCeti.pauli ![1, 0, 0] +
            TauCeti.pauli ![0, 1, 0] * ρ * TauCeti.pauli ![0, 1, 0] +
            TauCeti.pauli ![0, 0, 1] * ρ * TauCeti.pauli ![0, 0, 1]) i j) := by
  rw [depolarizingChannel_def]; rfl

/-- Weight vector `[1 - p, p / 3, p / 3, p / 3]` for the mixed-unitary presentation of
`depolarizingChannel`. -/
def depolarizingWeights (p : ℝ) : Fin 4 → ℝ :=
  ![1 - p, p / 3, p / 3, p / 3]

theorem depolarizingWeights_def (p : ℝ) :
    depolarizingWeights p = ![1 - p, p / 3, p / 3, p / 3] := by rfl

@[simp]
theorem depolarizingWeights_zero (p : ℝ) : depolarizingWeights p 0 = 1 - p := by
  rw [depolarizingWeights_def]; rfl

@[simp]
theorem depolarizingWeights_one (p : ℝ) : depolarizingWeights p 1 = p / 3 := by
  rw [depolarizingWeights_def]; rfl

@[simp]
theorem depolarizingWeights_two (p : ℝ) : depolarizingWeights p 2 = p / 3 := by
  rw [depolarizingWeights_def]; rfl

@[simp]
theorem depolarizingWeights_three (p : ℝ) : depolarizingWeights p 3 = p / 3 := by
  rw [depolarizingWeights_def]; rfl

/-- Standard simplex point associated with `depolarizingWeights p` for `p ∈ [0, 1]`. -/
def depolarizingSimplex {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Convexity.StdSimplex ℝ (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm (depolarizingWeights p)
  nonneg := fun k ↦ by
    change 0 ≤ depolarizingWeights p k
    fin_cases k
    · change 0 ≤ depolarizingWeights p 0; rw [depolarizingWeights_zero]; linarith [hp.2]
    · change 0 ≤ depolarizingWeights p 1; rw [depolarizingWeights_one]; linarith [hp.1]
    · change 0 ≤ depolarizingWeights p 2; rw [depolarizingWeights_two]; linarith [hp.1]
    · change 0 ≤ depolarizingWeights p 3; rw [depolarizingWeights_three]; linarith [hp.1]
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change ∑ k : Fin 4, depolarizingWeights p k = 1
    rw [Fin.sum_univ_four, depolarizingWeights_zero, depolarizingWeights_one,
      depolarizingWeights_two, depolarizingWeights_three]
    ring

theorem depolarizingSimplex_def {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (depolarizingSimplex hp).weights = Finsupp.equivFunOnFinite.symm (depolarizingWeights p) := by
  rfl

@[simp]
theorem depolarizingSimplex_weights {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : Fin 4) :
    (depolarizingSimplex hp).weights k = depolarizingWeights p k := by
  rw [depolarizingSimplex_def]
  rfl

/-- Unitary Kraus tuple `[1, σ_X, σ_Y, σ_Z]` of the single-qubit depolarizing channel built from
canonical `TauCeti.pauli`. -/
def depolarizingUnitaries : Fin 4 → Matrix.unitaryGroup (Fin 2) ℂ :=
  ![1, ⟨TauCeti.pauli ![1, 0, 0], pauliX_unitary⟩, ⟨TauCeti.pauli ![0, 1, 0], pauliY_unitary⟩,
    ⟨TauCeti.pauli ![0, 0, 1], pauliZ_unitary⟩]

theorem depolarizingUnitaries_def :
    depolarizingUnitaries =
      ![1, ⟨TauCeti.pauli ![1, 0, 0], pauliX_unitary⟩, ⟨TauCeti.pauli ![0, 1, 0], pauliY_unitary⟩,
        ⟨TauCeti.pauli ![0, 0, 1], pauliZ_unitary⟩] := by rfl

@[simp]
theorem depolarizingUnitaries_zero : (depolarizingUnitaries 0 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [depolarizingUnitaries_def]; rfl

@[simp]
theorem depolarizingUnitaries_one :
    (depolarizingUnitaries 1 : Matrix (Fin 2) (Fin 2) ℂ) = TauCeti.pauli ![1, 0, 0] := by
  rw [depolarizingUnitaries_def]; rfl

@[simp]
theorem depolarizingUnitaries_two :
    (depolarizingUnitaries 2 : Matrix (Fin 2) (Fin 2) ℂ) = TauCeti.pauli ![0, 1, 0] := by
  rw [depolarizingUnitaries_def]; rfl

@[simp]
theorem depolarizingUnitaries_three :
    (depolarizingUnitaries 3 : Matrix (Fin 2) (Fin 2) ℂ) = TauCeti.pauli ![0, 0, 1] := by
  rw [depolarizingUnitaries_def]; rfl

/-- The depolarizing channel equals the rank-`4` mixed-unitary simplex channel
`mixedUnitaryChannelSimplex (depolarizingSimplex hp) depolarizingUnitaries`. -/
theorem depolarizingChannel_eq_mixedUnitaryChannelSimplex {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    depolarizingChannel p ρ =
      mixedUnitaryChannelSimplex (depolarizingSimplex hp) depolarizingUnitaries ρ := by
  rw [depolarizingChannel_def, mixedUnitaryChannelSimplex_def, mixedUnitaryChannel_def,
    Fin.sum_univ_four]
  simp only [depolarizingSimplex_weights, depolarizingWeights_zero, depolarizingWeights_one,
    depolarizingWeights_two, depolarizingWeights_three, depolarizingUnitaries_zero,
    depolarizingUnitaries_one, depolarizingUnitaries_two, depolarizingUnitaries_three,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, (TauCeti.isHermitian_pauli _).eq,
    smul_add, add_assoc]

/-- For `p ∈ [0, 1]`, `depolarizingChannel p` preserves density matrices. -/
theorem depolarizingChannel_isDensityMatrix {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.IsDensityMatrix) :
    (depolarizingChannel p ρ).IsDensityMatrix := by
  rw [depolarizingChannel_eq_mixedUnitaryChannelSimplex hp]
  exact mixedUnitaryChannelSimplex_isDensityMatrix (depolarizingSimplex hp)
    depolarizingUnitaries hρ

/-- Parameter admissibility for `Example 2` (`p = 9 / 10`, `main0303.tex:817`). -/
theorem example2_depolarizing_mem_Icc : (9 / 10 : ℝ) ∈ Set.Icc 0 1 := by norm_num

/-- Concrete `Example 2` representation (`p = 9 / 10`) as a `mixedUnitaryChannelSimplex`. -/
theorem example2_depolarizingChannel_eq (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    depolarizingChannel (9 / 10) ρ =
      mixedUnitaryChannelSimplex (depolarizingSimplex example2_depolarizing_mem_Icc)
        depolarizingUnitaries ρ :=
  depolarizingChannel_eq_mixedUnitaryChannelSimplex example2_depolarizing_mem_Icc ρ

/-- Concrete `Example 2` density-matrix preservation (`p = 9 / 10`). -/
theorem example2_depolarizingChannel_isDensityMatrix {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    (depolarizingChannel (9 / 10) ρ).IsDensityMatrix :=
  depolarizingChannel_isDensityMatrix example2_depolarizing_mem_Icc hρ

/-- Explicit non-vacuous density-matrix evaluation of `depolarizingChannel (9 / 10)` on the pure
state `|0⟩⟨0|`, producing `diag(2 / 5, 3 / 5)`. -/
theorem example2_depolarizing_pureZero :
    let e00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    e00.IsDensityMatrix ∧
      depolarizingChannel (9 / 10) e00 = Matrix.diagonal ![2 / 5, 3 / 5] ∧
      (depolarizingChannel (9 / 10) e00).IsDensityMatrix := by
  intro e00
  have he00 : e00.IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff]
    refine ⟨?_, ?_⟩
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
      · change e00ᴴ = e00
        ext i j; fin_cases i <;> fin_cases j <;> simp [e00]
      · simp only [dotProduct, Matrix.mulVec, e00, Fin.sum_univ_two, Matrix.of_apply,
          Fin.isValue, and_true, ↓reduceIte, Fin.reduceEq, and_false, zero_mul, mul_zero,
          add_zero, one_mul]
        exact star_mul_self_nonneg (x 0)
    · simp [Matrix.trace, e00]
  have hval : depolarizingChannel (9 / 10) e00 = Matrix.diagonal ![2 / 5, 3 / 5] := by
    rw [depolarizingChannel_def]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [e00, TauCeti.pauli_apply, Matrix.vecHead, Matrix.vecTail]; norm_num
    · simp [e00, TauCeti.pauli_apply, Matrix.vecHead, Matrix.vecTail]
    · simp [e00, TauCeti.pauli_apply, Matrix.vecHead, Matrix.vecTail]
    · simp [e00, TauCeti.pauli_apply, Matrix.vecHead, Matrix.vecTail]; norm_num
  exact ⟨he00, hval, example2_depolarizingChannel_isDensityMatrix he00⟩

end DepolarizingChannel

/-! ### Quantum fidelity (`main0303.tex:100`) -/

section Fidelity

open scoped MatrixOrder

/-- Uhlmann-Jozsa quantum fidelity `F(σ, ρ) = (Tr √(√σ ρ √σ))^2` (`main0303.tex:100`). -/
def channelFidelity {n : Type*} [Fintype n] [DecidableEq n]
    (σ ρ : Matrix n n ℂ) : ℝ :=
  ((CFC.sqrt (CFC.sqrt σ * ρ * CFC.sqrt σ)).trace.re) ^ 2

theorem channelFidelity_def {n : Type*} [Fintype n] [DecidableEq n]
    (σ ρ : Matrix n n ℂ) :
    channelFidelity σ ρ = ((CFC.sqrt (CFC.sqrt σ * ρ * CFC.sqrt σ)).trace.re) ^ 2 := by rfl

theorem channelFidelity_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (σ ρ : Matrix n n ℂ) : 0 ≤ channelFidelity σ ρ := by
  rw [channelFidelity_def]
  exact sq_nonneg _

private lemma sqrt_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U A : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (hA : A.PosSemidef) :
    CFC.sqrt (U * A * Uᴴ) = U * CFC.sqrt A * Uᴴ := by
  have hUU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  set B : Matrix n n ℂ := U * CFC.sqrt A * Uᴴ
  have hB : B.PosSemidef := (CFC.sqrt_nonneg A).posSemidef.mul_mul_conjTranspose_same U
  have hUAU : (U * A * Uᴴ).PosSemidef := hA.mul_mul_conjTranspose_same U
  rw [CFC.sqrt_eq_iff (U * A * Uᴴ) B hUAU.nonneg hB.nonneg]
  calc B * B
      = U * CFC.sqrt A * (Uᴴ * U) * CFC.sqrt A * Uᴴ := by
          simp only [B, Matrix.mul_assoc]
    _ = U * (CFC.sqrt A * CFC.sqrt A) * Uᴴ := by
          rw [hUU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = U * A * Uᴴ := by
          rw [CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- On identical density matrices, quantum fidelity equals `1`. -/
theorem channelFidelity_self_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    channelFidelity ρ ρ = 1 := by
  rw [channelFidelity_def]
  have hpsd : ρ.PosSemidef := hρ.posSemidef
  have hsq : CFC.sqrt ρ * ρ * CFC.sqrt ρ = ρ * ρ := by
    calc CFC.sqrt ρ * ρ * CFC.sqrt ρ
        = CFC.sqrt ρ * (CFC.sqrt ρ * CFC.sqrt ρ) * CFC.sqrt ρ := by
            rw [CFC.sqrt_mul_sqrt_self ρ hpsd.nonneg]
      _ = (CFC.sqrt ρ * CFC.sqrt ρ) * (CFC.sqrt ρ * CFC.sqrt ρ) := by
            simp only [Matrix.mul_assoc]
      _ = ρ * ρ := by
            rw [CFC.sqrt_mul_sqrt_self ρ hpsd.nonneg]
  rw [hsq, CFC.sqrt_mul_self ρ hpsd.nonneg, hρ.trace, Complex.one_re, one_pow]

/-- Quantum fidelity is invariant under simultaneous unitary conjugation. -/
theorem channelFidelity_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {U σ ρ : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (hσ : σ.PosSemidef) (hρ : ρ.PosSemidef) :
    channelFidelity (U * σ * Uᴴ) (U * ρ * Uᴴ) = channelFidelity σ ρ := by
  rw [channelFidelity_def, channelFidelity_def, sqrt_conj_unitary hU hσ]
  have hUU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hmid :
      (U * CFC.sqrt σ * Uᴴ) * (U * ρ * Uᴴ) * (U * CFC.sqrt σ * Uᴴ) =
        U * (CFC.sqrt σ * ρ * CFC.sqrt σ) * Uᴴ := by
    calc (U * CFC.sqrt σ * Uᴴ) * (U * ρ * Uᴴ) * (U * CFC.sqrt σ * Uᴴ)
        = U * CFC.sqrt σ * (Uᴴ * U) * ρ * (Uᴴ * U) * CFC.sqrt σ * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (CFC.sqrt σ * ρ * CFC.sqrt σ) * Uᴴ := by
            simp only [hUU, Matrix.mul_one, Matrix.mul_assoc]
  have hS : (CFC.sqrt σ).IsHermitian := (CFC.sqrt_nonneg σ).posSemidef.isHermitian
  have hM : (CFC.sqrt σ * ρ * CFC.sqrt σ).PosSemidef := by
    have heq : CFC.sqrt σ * ρ * CFC.sqrt σ = CFC.sqrt σ * ρ * (CFC.sqrt σ)ᴴ := by
      rw [hS.eq]
    rw [heq]
    exact hρ.mul_mul_conjTranspose_same (CFC.sqrt σ)
  rw [hmid, sqrt_conj_unitary hU hM, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]

private lemma sum_norm_sq_mulVec_le_trace_re {n ι : Type*} [Fintype n]
    [Fintype ι] {f : ι → EuclideanSpace ℂ n} (hf : Orthonormal ℂ f)
    (B : Matrix n n ℂ) :
    ∑ i : ι, ‖WithLp.toLp 2 (B *ᵥ ⇑(f i))‖ ^ 2 ≤ (Bᴴ * B).trace.re := by
  have hentry (i : ι) :
      ‖WithLp.toLp 2 (B *ᵥ ⇑(f i))‖ ^ 2 =
        ∑ k : n, ‖⟪f i, WithLp.toLp 2 (star (B k))⟫_ℂ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinn : ⟪WithLp.toLp 2 (star (B k)), f i⟫_ℂ = (B *ᵥ ⇑(f i)) k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_star, Matrix.mulVec, dotProduct_comm]
    change ‖(B *ᵥ ⇑(f i)) k‖ ^ 2 = ‖⟪f i, WithLp.toLp 2 (star (B k))⟫_ℂ‖ ^ 2
    rw [← hinn, norm_inner_symm]
  calc ∑ i : ι, ‖WithLp.toLp 2 (B *ᵥ ⇑(f i))‖ ^ 2
      = ∑ i : ι, ∑ k : n, ‖⟪f i, WithLp.toLp 2 (star (B k))⟫_ℂ‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ hentry i
    _ = ∑ k : n, ∑ i : ι, ‖⟪f i, WithLp.toLp 2 (star (B k))⟫_ℂ‖ ^ 2 :=
          Finset.sum_comm
    _ ≤ ∑ k : n, ‖WithLp.toLp 2 (star (B k))‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hf.sum_inner_products_le (WithLp.toLp 2 (star (B k)))
    _ = (Bᴴ * B).trace.re := by
          have htr : (Bᴴ * B).trace.re = ‖B‖ ^ 2 := by
            rw [← realFrobInner_eq_re_trace_conjTranspose_mul, realFrobInner_self]
          rw [htr, Matrix.frobenius_norm_sq_eq_sum_normSq]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Complex.normSq_eq_norm_sq]

/-- Cauchy-Schwarz / Bessel upper bound `F(σ, ρ) ≤ Tr(σ) * Tr(ρ)` for positive semidefinite
matrices. -/
theorem channelFidelity_le_mul_trace {n : Type*} [Fintype n] [DecidableEq n]
    {σ ρ : Matrix n n ℂ} (hσ : σ.PosSemidef) (hρ : ρ.PosSemidef) :
    channelFidelity σ ρ ≤ σ.trace.re * ρ.trace.re := by
  classical
  rw [channelFidelity_def]
  set S : Matrix n n ℂ := CFC.sqrt σ
  set R : Matrix n n ℂ := CFC.sqrt ρ
  have hS : S.PosSemidef := (CFC.sqrt_nonneg σ).posSemidef
  have hR : R.PosSemidef := (CFC.sqrt_nonneg ρ).posSemidef
  have hSS : S * S = σ := CFC.sqrt_mul_sqrt_self σ hσ.nonneg
  have hRR : R * R = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  set M : Matrix n n ℂ := S * ρ * S
  set X : Matrix n n ℂ := S * R
  have hXX : X * Xᴴ = M := by
    calc X * Xᴴ = (S * R) * (Rᴴ * Sᴴ) := by rw [Matrix.conjTranspose_mul]
      _ = S * (R * R) * S := by
          rw [hR.1.eq, hS.1.eq]
          simp only [Matrix.mul_assoc]
      _ = M := by rw [hRR]
  set A : Matrix n n ℂ := CFC.sqrt M
  have hM : M.PosSemidef := by
    have heq : M = S * ρ * Sᴴ := by rw [hS.1.eq]
    rw [heq]
    exact hρ.mul_mul_conjTranspose_same S
  have hA : A.PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have hAA : A * A = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  let b := hA.1.eigenvectorBasis
  let lam := hA.1.eigenvalues
  have htrA : A.trace.re = ∑ i : n, lam i := by
    rw [hA.1.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp [lam]
  set P : Finset n := (Finset.univ : Finset n).filter fun i : n ↦ 0 < lam i
  have hsumP : ∑ i : n, lam i = ∑ i ∈ P, lam i := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun i : n ↦ 0 < lam i) Finset.univ)
      fun i _ hi ↦ ?_]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (hA.eigenvalues_nonneg i)
  let w : P → EuclideanSpace ℂ n :=
    fun i ↦ ((lam i.1 : ℂ)⁻¹) • WithLp.toLp 2 (Xᴴ *ᵥ ⇑(b i.1))
  have hXXb (j : n) : (X * Xᴴ) *ᵥ ⇑(b j) = ((lam j : ℂ) ^ 2) • ⇑(b j) := by
    have h1 : A *ᵥ ⇑(b j) = (lam j : ℂ) • ⇑(b j) := by
      change A *ᵥ (hA.1.eigenvectorBasis j).ofLp =
        ((hA.1.eigenvalues j : ℂ)) • (hA.1.eigenvectorBasis j).ofLp
      rw [hA.1.mulVec_eigenvectorBasis j]
      ext a
      simp [Complex.real_smul]
    rw [hXX, ← hAA, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul, sq]
  have hXstar (i j : n) :
      star (Xᴴ *ᵥ ⇑(b i)) ⬝ᵥ (Xᴴ *ᵥ ⇑(b j)) = (lam j : ℂ) ^ 2 * ⟪b i, b j⟫_ℂ := by
    have heq1 : star (Xᴴ *ᵥ ⇑(b i)) ⬝ᵥ (Xᴴ *ᵥ ⇑(b j)) =
        star ⇑(b i) ⬝ᵥ ((X * Xᴴ) *ᵥ ⇑(b j)) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec]
    rw [heq1, hXXb j, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hw_orth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro i j
    have hlamj : (lam j.1 : ℝ) ≠ 0 :=
      ne_of_gt ((Finset.mem_filter.mp j.2).2)
    have hlami : (lam i.1 : ℝ) ≠ 0 :=
      ne_of_gt ((Finset.mem_filter.mp i.2).2)
    have hinn :
        ⟪w i, w j⟫_ℂ =
          (lam i.1 : ℂ)⁻¹ * (lam j.1 : ℂ)⁻¹ * ((lam j.1 : ℂ) ^ 2 * ⟪b i.1, b j.1⟫_ℂ) := by
      simp only [w, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
      rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
        dotProduct_comm, hXstar i.1 j.1]
      ring
    rw [hinn, orthonormal_iff_ite.mp b.orthonormal i.1 j.1]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      have hne : (lam i.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlami
      field_simp [hne]
    · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp [hij, hij']
  let u : P → EuclideanSpace ℂ n := fun i ↦ WithLp.toLp 2 (S *ᵥ ⇑(b i.1))
  let v : P → EuclideanSpace ℂ n := fun i ↦ WithLp.toLp 2 (R *ᵥ ⇑(w i))
  have hlam_eq (i : P) : lam i.1 = (⟪u i, v i⟫_ℂ).re := by
    have hlami : (lam i.1 : ℝ) ≠ 0 :=
      ne_of_gt ((Finset.mem_filter.mp i.2).2)
    have hne : (lam i.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlami
    have hbb : ⟪b i.1, b i.1⟫_ℂ = 1 :=
      (orthonormal_iff_ite.mp b.orthonormal i.1 i.1).trans (by simp)
    have hinn : ⟪u i, v i⟫_ℂ = (lam i.1 : ℂ) := by
      simp only [u, v, EuclideanSpace.inner_eq_star_dotProduct]
      rw [dotProduct_comm, Matrix.star_mulVec, hS.1.eq, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec]
      change star ⇑(b i.1) ⬝ᵥ (X *ᵥ ⇑(w i)) = (lam i.1 : ℂ)
      have hwi : ⇑(w i) = ((lam i.1 : ℂ)⁻¹) • (Xᴴ *ᵥ ⇑(b i.1)) := rfl
      rw [hwi, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Matrix.mulVec_mulVec,
        hXXb i.1, dotProduct_smul, smul_eq_mul, ← dotProduct_comm (⇑(b i.1)),
        ← EuclideanSpace.inner_eq_star_dotProduct, hbb, mul_one]
      field_simp [hne]
    rw [hinn, Complex.ofReal_re]
  have hlam_le (i : P) : lam i.1 ≤ ‖u i‖ * ‖v i‖ := by
    rw [hlam_eq i]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm (u i) (v i))
  have hcs : (∑ i : P, lam i.1) ^ 2 ≤ (∑ i : P, ‖u i‖ ^ 2) * ∑ i : P, ‖v i‖ ^ 2 := by
    have hle : ∑ i : P, lam i.1 ≤ ∑ i : P, ‖u i‖ * ‖v i‖ :=
      Finset.sum_le_sum fun i _ ↦ hlam_le i
    have hpos : 0 ≤ ∑ i : P, lam i.1 :=
      Finset.sum_nonneg fun i _ ↦ hA.eigenvalues_nonneg i.1
    have hnonneg : 0 ≤ ∑ i : P, ‖u i‖ * ‖v i‖ :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    exact (sq_le_sq' (by linarith) hle).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖))
  have hu_bd : ∑ i : P, ‖u i‖ ^ 2 ≤ σ.trace.re := by
    have hbor : Orthonormal ℂ (fun i : P ↦ b i.1) :=
      b.orthonormal.comp Subtype.val Subtype.val_injective
    have hle := sum_norm_sq_mulVec_le_trace_re hbor S
    have hSS' : (Sᴴ * S).trace.re = σ.trace.re := by rw [hS.1.eq, hSS]
    exact hle.trans_eq hSS'
  have hv_bd : ∑ i : P, ‖v i‖ ^ 2 ≤ ρ.trace.re := by
    have hle := sum_norm_sq_mulVec_le_trace_re hw_orth R
    have hRR' : (Rᴴ * R).trace.re = ρ.trace.re := by rw [hR.1.eq, hRR]
    exact hle.trans_eq hRR'
  have hattach : ∑ i ∈ P, lam i = ∑ i : P, lam i.1 :=
    (Finset.sum_coe_sort P lam).symm
  change A.trace.re ^ 2 ≤ σ.trace.re * ρ.trace.re
  rw [htrA, hsumP, hattach]
  exact hcs.trans (mul_le_mul hu_bd hv_bd
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hσ.trace_nonneg.1)

/-- Quantum fidelity between two density matrices is at most `1`. -/
theorem channelFidelity_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {σ ρ : Matrix n n ℂ} (hσ : σ.IsDensityMatrix) (hρ : ρ.IsDensityMatrix) :
    channelFidelity σ ρ ≤ 1 := by
  have hle := channelFidelity_le_mul_trace hσ.posSemidef hρ.posSemidef
  rwa [hσ.trace, hρ.trace, Complex.one_re, mul_one] at hle

end Fidelity

/-! ### Vectorization and Choi matrix representation (`main0303.tex:684-687`) -/

section ChoiRepresentation

/-- Choi matrix `C(Φ) = ∑ k, p_k vec(U_k) vec(U_k)^*` of a mixed-unitary channel using
Mathlib's `Matrix.vec` (`main0303.tex:685`). -/
def choiMatrix {n r : ℕ} (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  ∑ k, (p k : ℂ) • Matrix.vecMulVec (Matrix.vec (U k)) (star (Matrix.vec (U k)))

theorem choiMatrix_def {n r : ℕ} (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    choiMatrix p U =
      ∑ k, (p k : ℂ) • Matrix.vecMulVec (Matrix.vec (U k)) (star (Matrix.vec (U k))) := by rfl

@[simp]
theorem choiMatrix_apply {n r : ℕ} (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ)
    (i₁ i₂ j₁ j₂ : Fin n) :
    choiMatrix p U (i₁, i₂) (j₁, j₂) = ∑ k, (p k : ℂ) * U k i₂ i₁ * star (U k j₂ j₁) := by
  rw [choiMatrix_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.vec, smul_eq_mul,
    mul_assoc]

/-- Square-root outer-product form `C(Φ) = ∑ k, vec(√p_k U_k) vec(√p_k U_k)^*` (`main0303.tex:685`)
for nonnegative weights `p`. -/
theorem choiMatrix_eq_sqrt_outer {n r : ℕ} {p : Fin r → ℝ} (hp : ∀ k, 0 ≤ p k)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    choiMatrix p U =
      ∑ k, Matrix.vecMulVec (Matrix.vec ((Real.sqrt (p k) : ℂ) • U k))
        (star (Matrix.vec ((Real.sqrt (p k) : ℂ) • U k))) := by
  rw [choiMatrix_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.vec, smul_eq_mul,
    star_mul, Complex.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt (p k) : ℂ) * (Real.sqrt (p k) : ℂ)) = (p k : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp k)]
  calc (p k : ℂ) * (U k i₂ i₁ * star (U k j₂ j₁))
      = ((Real.sqrt (p k) : ℂ) * (Real.sqrt (p k) : ℂ)) * (U k i₂ i₁ * star (U k j₂ j₁)) := by
          rw [hsq]
    _ = ((Real.sqrt (p k) : ℂ) * U k i₂ i₁) * (star (U k j₂ j₁) * (Real.sqrt (p k) : ℂ)) := by
          ring

/-- The Choi matrix `choiMatrix p U` is Hermitian. -/
theorem choiMatrix_isHermitian {n r : ℕ} (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    (choiMatrix p U).IsHermitian := by
  change (choiMatrix p U)ᴴ = choiMatrix p U
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.conjTranspose_apply, choiMatrix_apply, map_sum, map_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_conj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- For nonnegative weights `p`, `choiMatrix p U` is positive semidefinite. -/
theorem choiMatrix_posSemidef {n r : ℕ} {p : Fin r → ℝ} (hp : ∀ k, 0 ≤ p k)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    (choiMatrix p U).PosSemidef := by
  rw [choiMatrix_eq_sqrt_outer hp]
  exact Matrix.posSemidef_sum Finset.univ fun k _ ↦ Matrix.posSemidef_vecMulVec_self_star _

/-- Trace formula for `choiMatrix p U`. -/
theorem choiMatrix_trace {n r : ℕ} (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    (choiMatrix p U).trace = ∑ k, (p k : ℂ) * ((U k)ᴴ * U k).trace := by
  rw [choiMatrix_def, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.vec,
    Fintype.sum_prod_type, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

/-- For unitary `U`, `(choiMatrix p U).trace = n * ∑ k, p k`. -/
theorem choiMatrix_trace_of_unitary {n r : ℕ} (p : Fin r → ℝ)
    {U : Fin r → Matrix (Fin n) (Fin n) ℂ} (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (choiMatrix p U).trace = (n : ℂ) * ∑ k, (p k : ℂ) := by
  rw [choiMatrix_trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hUk : (U k)ᴴ * U k = 1 := by
    simpa only [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp (hU k))
  rw [hUk, Matrix.trace_one, Fintype.card_fin, mul_comm]

/-- Action of a mixed-unitary channel expressed directly via its Choi matrix entries. -/
theorem mixedUnitaryChannel_apply_eq_sum_choiMatrix {n r : ℕ} (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    mixedUnitaryChannel p U X a b =
      ∑ i : Fin n, ∑ j : Fin n, choiMatrix p U (i, a) (j, b) * X i j := by
  rw [mixedUnitaryChannel_apply]
  simp_rw [choiMatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  have hstep (k : Fin r) :
      (p k : ℂ) * ∑ j : Fin n, ∑ i : Fin n, U k a i * X i j * star (U k b j) =
        ∑ i : Fin n, ∑ j : Fin n, (p k : ℂ) * U k a i * star (U k b j) * X i j := by
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- Two mixed-unitary channels (possibly of distinct Kraus ranks `r₁, r₂`) agree as linear maps on
`ℂ^{n×n}` if and only if they have the same Choi matrix (`main0303.tex:685-687`). -/
theorem choiMatrix_eq_iff_channel_eq {n r₁ r₂ : ℕ}
    (p₁ : Fin r₁ → ℝ) (U₁ : Fin r₁ → Matrix (Fin n) (Fin n) ℂ)
    (p₂ : Fin r₂ → ℝ) (U₂ : Fin r₂ → Matrix (Fin n) (Fin n) ℂ) :
    choiMatrix p₁ U₁ = choiMatrix p₂ U₂ ↔
      ∀ X : Matrix (Fin n) (Fin n) ℂ,
        mixedUnitaryChannel p₁ U₁ X = mixedUnitaryChannel p₂ U₂ X := by
  constructor
  · intro hC X
    ext a b
    rw [mixedUnitaryChannel_apply_eq_sum_choiMatrix,
      mixedUnitaryChannel_apply_eq_sum_choiMatrix, hC]
  · intro hPhi
    ext ⟨i, a⟩ ⟨j, b⟩
    have hpt := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a b)
      (hPhi (Matrix.single i j (1 : ℂ)))
    rw [mixedUnitaryChannel_apply_eq_sum_choiMatrix,
      mixedUnitaryChannel_apply_eq_sum_choiMatrix] at hpt
    have hsingle {r : ℕ} (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
        (∑ i' : Fin n, ∑ j' : Fin n,
            choiMatrix p U (i', a) (j', b) * Matrix.single i j (1 : ℂ) i' j') =
          choiMatrix p U (i, a) (j, b) := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b' _ hb'; simp [hb'.symm]
        · intro hb; exact absurd (Finset.mem_univ j) hb
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun b' _ ↦ by simp [ha'.symm]
      · intro ha; exact absurd (Finset.mem_univ i) ha
    simpa only [hsingle] using hpt

end ChoiRepresentation

/-! ### Multi-pair objective, gradients, and descent monotonicity -/

section MultiPairFlow

/-- Multi-pair objective is nonnegative. -/
theorem multiChannelObj_nonneg {n r m : ℕ} (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ multiChannelObj ρs σs p U := by
  rw [multiChannelObj_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `multiChannelObj` is the sum of single-pair `channelObj` terms. -/
theorem multiChannelObj_eq_sum_channelObj {n r m : ℕ}
    (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    multiChannelObj ρs σs p U = ∑ j : Fin m, channelObj (ρs j) (σs j) p U := by
  rw [multiChannelObj_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [channelObj_def]

/-- Multi-pair `p k` gradient component `∑ j, paperGradP (ρs j) (σs j) p U k`. -/
def multiGradP {n r m : ℕ} (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) : ℝ :=
  ∑ j : Fin m, paperGradP (ρs j) (σs j) p U k

theorem multiGradP_def {n r m : ℕ} (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    multiGradP ρs σs p U k = ∑ j : Fin m, paperGradP (ρs j) (σs j) p U k := by rfl

/-- Multi-pair `U k` gradient component `∑ j, paperGradU (ρs j) (σs j) p U k`. -/
def multiGradU {n r m : ℕ} (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ j : Fin m, paperGradU (ρs j) (σs j) p U k

theorem multiGradU_def {n r m : ℕ} (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    multiGradU ρs σs p U k = ∑ j : Fin m, paperGradU (ρs j) (σs j) p U k := by rfl

/-- Multi-pair simplex hyperplane vector field component (`main0303.tex:776`). -/
def multiFlowFieldP {n r m : ℕ} (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) : ℝ :=
  -multiGradP ρs σs p U k + (r : ℝ)⁻¹ * ∑ ℓ, multiGradP ρs σs p U ℓ

theorem multiFlowFieldP_def {n r m : ℕ} (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    multiFlowFieldP ρs σs p U k =
      -multiGradP ρs σs p U k + (r : ℝ)⁻¹ * ∑ ℓ, multiGradP ρs σs p U ℓ := by rfl

theorem sum_multiFlowFieldP_eq_zero {n r m : ℕ} (hr : 0 < r)
    (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    ∑ k : Fin r, multiFlowFieldP ρs σs p U k = 0 := by
  simp only [multiFlowFieldP_def, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hr0, one_mul, neg_add_cancel]

/-- Multi-pair unitary manifold vector field component (`main0303.tex:776`). -/
def multiFlowFieldU {n r m : ℕ} (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) : Matrix (Fin n) (Fin n) ℂ :=
  -U k * skewPart ((U k)ᴴ * multiGradU ρs σs p U k)

theorem multiFlowFieldU_def {n r m : ℕ} (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    multiFlowFieldU ρs σs p U k =
      -U k * skewPart ((U k)ᴴ * multiGradU ρs σs p U k) := by rfl

/-- Combined multi-pair projected gradient vector field. -/
def multiFlowField {n r m : ℕ} (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) :=
  (multiFlowFieldP ρs σs x.1 x.2, multiFlowFieldU ρs σs x.1 x.2)

theorem multiFlowField_def {n r m : ℕ} (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    multiFlowField ρs σs x =
      (multiFlowFieldP ρs σs x.1 x.2, multiFlowFieldU ρs σs x.1 x.2) := by rfl

@[simp]
theorem multiFlowField_fst {n r m : ℕ} (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    (multiFlowField ρs σs x).1 = multiFlowFieldP ρs σs x.1 x.2 := by
  rw [multiFlowField_def]

@[simp]
theorem multiFlowField_snd {n r m : ℕ} (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    (multiFlowField ρs σs x).2 = multiFlowFieldU ρs σs x.1 x.2 := by
  rw [multiFlowField_def]

/-- Solution predicate for the multi-pair projected gradient flow on time set `S`. -/
def IsMultiDescentFlowSolution {n r m : ℕ} (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (S : Set ℝ) (γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt γ (multiFlowField ρs σs (γ t)) S t

theorem isMultiDescentFlowSolution_def {n r m : ℕ}
    (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ) (S : Set ℝ)
    (γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    IsMultiDescentFlowSolution ρs σs S γ =
      ∀ t ∈ S, HasDerivWithinAt γ (multiFlowField ρs σs (γ t)) S t := by rfl

theorem isMultiDescentFlowSolution_iff_components {n r m : ℕ}
    (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ) (S : Set ℝ)
    (γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    IsMultiDescentFlowSolution ρs σs S γ ↔
      ∀ t ∈ S, (∀ k : Fin r,
          HasDerivWithinAt (fun s ↦ (γ s).1 k) (multiFlowFieldP ρs σs (γ t).1 (γ t).2 k) S t) ∧
        (∀ k : Fin r,
          HasDerivWithinAt (fun s ↦ (γ s).2 k)
            (multiFlowFieldU ρs σs (γ t).1 (γ t).2 k) S t) := by
  rw [isMultiDescentFlowSolution_def]
  refine forall₂_congr fun t _ ↦ ?_
  constructor
  · intro h
    exact ⟨fun k ↦ (hasDerivWithinAt_pi.1 h.fst) k, fun k ↦ (hasDerivWithinAt_pi.1 h.snd) k⟩
  · rintro ⟨hp, hU⟩
    exact (hasDerivWithinAt_pi.2 hp).prodMk (hasDerivWithinAt_pi.2 hU)

/-- Equilibrium predicate for the multi-pair flow. -/
def IsMultiEquilibrium {n r m : ℕ} (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  multiFlowField ρs σs x = 0

theorem isMultiEquilibrium_def {n r m : ℕ} (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    IsMultiEquilibrium ρs σs x = (multiFlowField ρs σs x = 0) := by rfl

theorem isMultiEquilibrium_iff {n r m : ℕ} {ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)} :
    IsMultiEquilibrium ρs σs x ↔
      (∀ k : Fin r, multiFlowFieldP ρs σs x.1 x.2 k = 0) ∧
      (∀ k : Fin r, multiFlowFieldU ρs σs x.1 x.2 k = 0) := by
  rw [isMultiEquilibrium_def, multiFlowField_def, Prod.ext_iff]
  simp [funext_iff]

/-- Exact `p k`-partial derivative of `multiChannelObj` at unitary `U k`. -/
theorem hasDerivAt_multiChannelObj_p {n r m : ℕ} (ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r)
    (hUk : U k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    HasDerivAt (fun t ↦ multiChannelObj ρs σs (Function.update p k t) U)
      (multiGradP ρs σs p U k) (p k) := by
  have hfun : (fun t ↦ multiChannelObj ρs σs (Function.update p k t) U) =
      fun t ↦ ∑ j : Fin m, channelObj (ρs j) (σs j) (Function.update p k t) U := by
    ext t; exact multiChannelObj_eq_sum_channelObj ρs σs (Function.update p k t) U
  rw [hfun, multiGradP_def]
  exact HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_channelObj_p (ρs j) (σs j) p U k hUk

private lemma realFrobInner_sum_left {m n ι : Type*} [Fintype m] [Fintype n]
    (s : Finset ι) (A : ι → Matrix m n ℂ) (B : Matrix m n ℂ) :
    realFrobInner (∑ i ∈ s, A i) B = ∑ i ∈ s, realFrobInner (A i) B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, realFrobInner_add_left, ih]

private lemma hasFDerivAt_sum_realFrob {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {f' : ι → E →L[ℝ] ℝ} {g' : E →L[ℝ] ℝ}
    {g : ι → E → ℝ} {g0 : E → ℝ} {x : E}
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x)
    (hfg : ∀ i ∈ s, ∀ v, f' i v = g i v)
    (hgg : ∀ v, g' v = g0 v)
    (hsum : ∀ v, ∑ i ∈ s, g i v = g0 v) :
    HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y) g' x := by
  refine (HasFDerivAt.fun_sum hf).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [sum_apply]
  calc ∑ i ∈ s, f' i v = ∑ i ∈ s, g i v := Finset.sum_congr rfl fun i hi ↦ hfg i hi v
    _ = g0 v := hsum v
    _ = g' v := (hgg v).symm

/-- Exact unconstrained `U k`-Fréchet derivative of `multiChannelObj` at unitary `U k` when every
`ρs j` and `σs j` is Hermitian. -/
theorem hasFDerivAt_multiChannelObj_U {n r m : ℕ}
    {ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hρ : ∀ j, (ρs j).IsHermitian) (hσ : ∀ j, (σs j).IsHermitian)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r)
    (hUk : U k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    HasFDerivAt (fun X ↦ multiChannelObj ρs σs p (Function.update U k X))
      (realFrobInnerCLM
        (multiGradU ρs σs p U k + (2 : ℂ) • ((p k ^ 2 : ℝ) : ℂ) • ∑ j, U k * ρs j * ρs j))
      (U k) := by
  have hfun : (fun X ↦ multiChannelObj ρs σs p (Function.update U k X)) =
      fun X ↦ ∑ j : Fin m, channelObj (ρs j) (σs j) p (Function.update U k X) := by
    ext X; exact multiChannelObj_eq_sum_channelObj ρs σs p (Function.update U k X)
  rw [hfun]
  refine hasFDerivAt_sum_realFrob Finset.univ
    (fun j _ ↦ hasFDerivAt_channelObj_U_of_isHermitian_unitary (hρ j) (hσ j) p U k hUk)
    (fun j _ H ↦ realFrobInnerCLM_apply _ H)
    (fun H ↦ realFrobInnerCLM_apply _ H)
    fun H ↦ ?_
  rw [realFrobInner_add_left, multiGradU_def, realFrobInner_sum_left,
    Finset.smul_sum, Finset.smul_sum, realFrobInner_sum_left, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [realFrobInner_add_left]

/-- Chain rule for `multiChannelObj` along a curve tangent to `Matrix.unitaryGroup`. -/
theorem hasDerivWithinAt_multiChannelObj_along_curve {n r m : ℕ}
    {ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hρ : ∀ j, (ρs j).IsHermitian) (hσ : ∀ j, (σs j).IsHermitian)
    {p : ℝ → Fin r → ℝ} {p' : Fin r → ℝ}
    {U : ℝ → Fin r → Matrix (Fin n) (Fin n) ℂ} {U' : Fin r → Matrix (Fin n) (Fin n) ℂ}
    {S : Set ℝ} {t : ℝ}
    (hp : ∀ k, HasDerivWithinAt (fun s ↦ p s k) (p' k) S t)
    (hU : ∀ k, HasDerivWithinAt (fun s ↦ U s k) (U' k) S t)
    (hU_unitary : ∀ k, U t k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hU'_tan : ∀ k, U' k ∈ tangentSpaceUnitary (U t k)) :
    HasDerivWithinAt (fun s ↦ multiChannelObj ρs σs (p s) (U s))
      (∑ k, multiGradP ρs σs (p t) (U t) k * p' k +
        ∑ k, realFrobInner (multiGradU ρs σs (p t) (U t) k) (U' k)) S t := by
  have hfun : (fun s ↦ multiChannelObj ρs σs (p s) (U s)) =
      fun s ↦ ∑ j : Fin m, channelObj (ρs j) (σs j) (p s) (U s) := by
    ext s; exact multiChannelObj_eq_sum_channelObj ρs σs (p s) (U s)
  rw [hfun]
  have hsum := HasDerivWithinAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) ↦
    hasDerivWithinAt_channelObj_along_curve (hρ j) (hσ j) hp hU hU_unitary hU'_tan
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [multiGradP_def, Finset.sum_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [multiGradU_def, realFrobInner_sum_left]

/-- Along any solution of the multi-pair projected gradient flow, the time derivative of
`multiChannelObj` equals `- (∑ k, (multiFlowFieldP ... k)^2 + ∑ k, ‖multiFlowFieldU ... k‖^2) ≤ 0`.
-/
theorem multiChannelObj_deriv_along_flow_eq {n r m : ℕ}
    {ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hρ : ∀ j, (ρs j).IsHermitian) (hσ : ∀ j, (σs j).IsHermitian)
    {S : Set ℝ} {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hsol : IsMultiDescentFlowSolution ρs σs S γ)
    (hU_unitary : ∀ s ∈ S, ∀ k, (γ s).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {t : ℝ} (ht : t ∈ S) (hS : UniqueDiffWithinAt ℝ S t) :
    HasDerivWithinAt (fun s ↦ multiChannelObj ρs σs (γ s).1 (γ s).2)
      (-(∑ k, multiFlowFieldP ρs σs (γ t).1 (γ t).2 k ^ 2 +
          ∑ k, ‖multiFlowFieldU ρs σs (γ t).1 (γ t).2 k‖ ^ 2))
      S t := by
  have hcomp := (isMultiDescentFlowSolution_iff_components ρs σs S γ).1 hsol t ht
  have hU'_tan : ∀ k, multiFlowFieldU ρs σs (γ t).1 (γ t).2 k ∈ tangentSpaceUnitary ((γ t).2 k) :=
    fun k ↦ mem_tangentSpaceUnitary_of_hasDerivWithinAt_unitary ht hS
      (fun s hs ↦ hU_unitary s hs k) (hcomp.2 k)
  have hchain := hasDerivWithinAt_multiChannelObj_along_curve hρ hσ hcomp.1 hcomp.2
    (fun k ↦ hU_unitary t ht k) hU'_tan
  refine hchain.congr_deriv ?_
  have hp_eq :
      ∑ k : Fin r, multiGradP ρs σs (γ t).1 (γ t).2 k * multiFlowFieldP ρs σs (γ t).1 (γ t).2 k =
        -(∑ k : Fin r, multiFlowFieldP ρs σs (γ t).1 (γ t).2 k ^ 2) := by
    by_cases hr : r = 0
    · subst hr; simp
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
      set μ : ℝ := (r : ℝ)⁻¹ * ∑ ℓ : Fin r, multiGradP ρs σs (γ t).1 (γ t).2 ℓ
      have hsum_zero : ∑ k : Fin r, multiFlowFieldP ρs σs (γ t).1 (γ t).2 k = 0 :=
        sum_multiFlowFieldP_eq_zero hrpos ρs σs (γ t).1 (γ t).2
      have hterm :
          ∑ k : Fin r,
              multiGradP ρs σs (γ t).1 (γ t).2 k * multiFlowFieldP ρs σs (γ t).1 (γ t).2 k =
            ∑ k : Fin r,
              (μ - multiFlowFieldP ρs σs (γ t).1 (γ t).2 k) *
                multiFlowFieldP ρs σs (γ t).1 (γ t).2 k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [multiFlowFieldP_def]
        dsimp only [μ]
        ring
      rw [hterm]
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_zero, mul_zero,
        zero_sub, sq]
  have hU_eq :
      ∑ k : Fin r,
          realFrobInner (multiGradU ρs σs (γ t).1 (γ t).2 k)
            (multiFlowFieldU ρs σs (γ t).1 (γ t).2 k) =
        -(∑ k : Fin r, ‖multiFlowFieldU ρs σs (γ t).1 (γ t).2 k‖ ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [multiFlowFieldU_def, Matrix.neg_mul, realFrobInner_neg_right, realFrobInner_comm,
      realFrobInner_mul_left, realFrobInner_comm, neg_inj]
    have hnorm :
        ‖-((γ t).2 k * skewPart (((γ t).2 k)ᴴ * multiGradU ρs σs (γ t).1 (γ t).2 k))‖ ^ 2 =
          ‖skewPart (((γ t).2 k)ᴴ * multiGradU ρs σs (γ t).1 (γ t).2 k)‖ ^ 2 := by
      rw [norm_neg, frobenius_norm_sq_unitary_mul (hU_unitary t ht k)]
    rw [hnorm, realFrobInner_self_skewPart]
  rw [hp_eq, hU_eq]
  ring

/-- Nonpositivity of the multi-pair objective derivative along the flow. -/
theorem multiChannelObj_deriv_nonpos_along_flow {n r m : ℕ}
    {ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hρ : ∀ j, (ρs j).IsHermitian) (hσ : ∀ j, (σs j).IsHermitian)
    {S : Set ℝ} {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hsol : IsMultiDescentFlowSolution ρs σs S γ)
    (hU_unitary : ∀ s ∈ S, ∀ k, (γ s).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {t : ℝ} (ht : t ∈ S) (hS : UniqueDiffWithinAt ℝ S t) :
    ∃ d ≤ 0, HasDerivWithinAt (fun s ↦ multiChannelObj ρs σs (γ s).1 (γ s).2) d S t := by
  refine ⟨-(∑ k, multiFlowFieldP ρs σs (γ t).1 (γ t).2 k ^ 2 +
      ∑ k, ‖multiFlowFieldU ρs σs (γ t).1 (γ t).2 k‖ ^ 2), ?_,
    multiChannelObj_deriv_along_flow_eq hρ hσ hsol hU_unitary ht hS⟩
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
      sq_nonneg (multiFlowFieldP ρs σs (γ t).1 (γ t).2 k),
    Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
      sq_nonneg ‖multiFlowFieldU ρs σs (γ t).1 (γ t).2 k‖]

/-- Equivalence between vanishing objective derivative and equilibrium along the multi-pair flow. -/
theorem multiChannelObj_deriv_eq_zero_iff_equilibrium {n r m : ℕ}
    {ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hρ : ∀ j, (ρs j).IsHermitian) (hσ : ∀ j, (σs j).IsHermitian)
    {S : Set ℝ} {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hsol : IsMultiDescentFlowSolution ρs σs S γ)
    (hU_unitary : ∀ s ∈ S, ∀ k, (γ s).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {t : ℝ} (ht : t ∈ S) (hS : UniqueDiffWithinAt ℝ S t) :
    HasDerivWithinAt (fun s ↦ multiChannelObj ρs σs (γ s).1 (γ s).2) 0 S t ↔
      IsMultiEquilibrium ρs σs (γ t) := by
  have hderiv := multiChannelObj_deriv_along_flow_eq hρ hσ hsol hU_unitary ht hS
  rw [isMultiEquilibrium_iff]
  constructor
  · intro h0
    have heq := hS.eq hderiv.hasFDerivWithinAt h0.hasFDerivWithinAt
    have hval := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) heq
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] at hval
    have hsum0 : ∑ k, multiFlowFieldP ρs σs (γ t).1 (γ t).2 k ^ 2 +
        ∑ k, ‖multiFlowFieldU ρs σs (γ t).1 (γ t).2 k‖ ^ 2 = 0 := by linarith
    have hp_sum : ∑ k, multiFlowFieldP ρs σs (γ t).1 (γ t).2 k ^ 2 = 0 := by
      have h1 : 0 ≤ ∑ k, multiFlowFieldP ρs σs (γ t).1 (γ t).2 k ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2 : 0 ≤ ∑ k, ‖multiFlowFieldU ρs σs (γ t).1 (γ t).2 k‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hU_sum : ∑ k, ‖multiFlowFieldU ρs σs (γ t).1 (γ t).2 k‖ ^ 2 = 0 := by
      linarith
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).1 hp_sum k
        (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp hsq
    · have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).1 hU_sum k
        (Finset.mem_univ k)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro ⟨hp0, hU0⟩
    refine hderiv.congr_deriv ?_
    simp [hp0, hU0]

/-- Along a multi-pair projected gradient flow on a convex time domain `S`, the objective
`multiChannelObj ρs σs (γ s).1 (γ s).2` is monotonically nonincreasing (`AntitoneOn`). -/
theorem multiChannelObj_antitoneOn_flow {n r m : ℕ}
    {ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hρ : ∀ j, (ρs j).IsHermitian) (hσ : ∀ j, (σs j).IsHermitian)
    {S : Set ℝ} (hS_conv : Convex ℝ S)
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hsol : IsMultiDescentFlowSolution ρs σs S γ)
    (hU_unitary : ∀ s ∈ S, ∀ k, (γ s).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    AntitoneOn (fun s ↦ multiChannelObj ρs σs (γ s).1 (γ s).2) S := by
  have hcont_γ : ContinuousOn γ S :=
    fun t ht ↦ (hsol t ht).continuousWithinAt
  have hcont_obj :
      Continuous (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦
        multiChannelObj ρs σs x.1 x.2) := by
    have hfun :
        (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦
          multiChannelObj ρs σs x.1 x.2) =
        fun x ↦ ∑ j : Fin m, channelObj (ρs j) (σs j) x.1 x.2 := by
      ext x; exact multiChannelObj_eq_sum_channelObj ρs σs x.1 x.2
    rw [hfun]
    refine continuous_multiset_sum _ fun j _ ↦ ?_
    exact continuous_iff_continuousAt.2 fun x ↦
      (hasFDerivAt_channelObj (ρs j) (σs j) x.1 x.2).continuousAt
  have hcont : ContinuousOn (fun s ↦ multiChannelObj ρs σs (γ s).1 (γ s).2) S :=
    hcont_obj.comp_continuousOn hcont_γ
  have hsol_int : IsMultiDescentFlowSolution ρs σs (interior S) γ :=
    fun s hs ↦ (hsol s (interior_subset hs)).mono interior_subset
  refine antitoneOn_of_hasDerivWithinAt_nonpos hS_conv hcont (f' := fun t ↦
    -(∑ k, multiFlowFieldP ρs σs (γ t).1 (γ t).2 k ^ 2 +
        ∑ k, ‖multiFlowFieldU ρs σs (γ t).1 (γ t).2 k‖ ^ 2)) ?_ ?_
  · intro t ht
    have huniq : UniqueDiffWithinAt ℝ (interior S) t :=
      isOpen_interior.uniqueDiffWithinAt ht
    exact multiChannelObj_deriv_along_flow_eq hρ hσ hsol_int
      (fun s hs ↦ hU_unitary s (interior_subset hs)) ht huniq
  · intro t _
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
        sq_nonneg (multiFlowFieldP ρs σs (γ t).1 (γ t).2 k),
      Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
        sq_nonneg ‖multiFlowFieldU ρs σs (γ t).1 (γ t).2 k‖]

private lemma isBoundedBilinearMap_matrix_mul_cm {n : ℕ} :
    IsBoundedBilinearMap ℝ
      (fun q : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ ↦ q.1 * q.2) where
  add_left x₁ x₂ y := add_mul x₁ x₂ y
  smul_left c x y := smul_mul_assoc c x y
  add_right x y₁ y₂ := mul_add x y₁ y₂
  smul_right c x y := mul_smul_comm c x y
  bound := ⟨1, zero_lt_one, fun x y ↦ by
    simpa only [one_mul] using Matrix.frobenius_norm_mul x y⟩

private lemma isBoundedBilinearMap_realFrobInner_cm {n : ℕ} :
    IsBoundedBilinearMap ℝ
      (fun q : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ ↦
        realFrobInner q.1 q.2) where
  add_left := realFrobInner_add_left
  smul_left := realFrobInner_smul_real_left
  add_right := realFrobInner_add_right
  smul_right := realFrobInner_smul_real_right
  bound := ⟨1, zero_lt_one, fun x y ↦ by
    rw [one_mul, Real.norm_eq_abs]
    exact realFrobInner_abs_le x y⟩

private lemma hasDerivWithinAt_multi_fst {n r m : ℕ}
    {ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    {S : Set ℝ} {t : ℝ} (hγt : HasDerivWithinAt γ (multiFlowField ρs σs (γ t)) S t) :
    HasDerivWithinAt (fun s ↦ (γ s).1) (multiFlowFieldP ρs σs (γ t).1 (γ t).2) S t := by
  have h := (ContinuousLinearMap.fst ℝ (Fin r → ℝ)
    (Fin r → Matrix (Fin n) (Fin n) ℂ)).hasFDerivAt.comp_hasDerivWithinAt t hγt
  change HasDerivWithinAt (fun s ↦ (γ s).1) (multiFlowField ρs σs (γ t)).1 S t at h
  rwa [multiFlowField_fst] at h

private lemma hasDerivWithinAt_multi_snd {n r m : ℕ}
    {ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    {S : Set ℝ} {t : ℝ} (hγt : HasDerivWithinAt γ (multiFlowField ρs σs (γ t)) S t) :
    HasDerivWithinAt (fun s ↦ (γ s).2) (multiFlowFieldU ρs σs (γ t).1 (γ t).2) S t := by
  have h := (ContinuousLinearMap.snd ℝ (Fin r → ℝ)
    (Fin r → Matrix (Fin n) (Fin n) ℂ)).hasFDerivAt.comp_hasDerivWithinAt t hγt
  change HasDerivWithinAt (fun s ↦ (γ s).2) (multiFlowField ρs σs (γ t)).2 S t at h
  rwa [multiFlowField_snd] at h

/-- Sum-to-constant invariance of the simplex weights along `IsMultiDescentFlowSolution`
(`main0303.tex:776`, `r ≥ 1`). -/
theorem isMultiDescentFlowSolution_sum_p_const {n r m : ℕ} (hr : 0 < r)
    {ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hsol : IsMultiDescentFlowSolution ρs σs (Set.Ici 0) γ) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∑ k : Fin r, (γ t).1 k = ∑ k : Fin r, (γ 0).1 k := by
  intro t ht
  rw [isMultiDescentFlowSolution_def] at hsol
  rcases eq_or_lt_of_le ht with rfl | h0t
  · rfl
  · refine (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun s ↦ ∑ k : Fin r, (γ s).1 k) ?_ ?_ ⟨ht, le_rfl⟩ ⟨le_rfl, ht⟩
    · intro s hs
      have hmono : HasDerivWithinAt γ (multiFlowField ρs σs (γ s)) (Set.Icc 0 t) s :=
        (hsol s hs.1).mono Set.Icc_subset_Ici_self
      have hp := hasDerivWithinAt_pi.1 (hasDerivWithinAt_multi_fst hmono)
      exact (HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ ↦ hp k).differentiableWithinAt
    · intro s hs
      have hmono : HasDerivWithinAt γ (multiFlowField ρs σs (γ s)) (Set.Icc 0 t) s :=
        (hsol s hs.1).mono Set.Icc_subset_Ici_self
      have hp := hasDerivWithinAt_pi.1 (hasDerivWithinAt_multi_fst hmono)
      have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun k _ ↦ hp k
      rw [sum_multiFlowFieldP_eq_zero hr] at hsum
      rw [hsum.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc h0t s hs),
        ContinuousLinearMap.toSpanSingleton_zero]

private lemma hasDerivWithinAt_multi_unitaryError_eq_zero {n r m : ℕ}
    {ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    {S : Set ℝ} {t : ℝ} (k : Fin r)
    (hγt : HasDerivWithinAt γ (multiFlowField ρs σs (γ t)) S t) :
    HasDerivWithinAt (fun s ↦ ‖((γ s).2 k)ᴴ * (γ s).2 k - 1‖ ^ 2) 0 S t := by
  let U : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s ↦ (γ s).2 k
  let U' : Matrix (Fin n) (Fin n) ℂ := multiFlowFieldU ρs σs (γ t).1 (γ t).2 k
  have hU : HasDerivWithinAt U U' S t :=
    (hasDerivWithinAt_pi.1 (hasDerivWithinAt_multi_snd hγt)) k
  have hUadj : HasDerivWithinAt (fun s ↦ (U s)ᴴ) U'ᴴ S t := hU.star
  have hM : HasDerivWithinAt (fun s ↦ (U s)ᴴ * U s - 1) ((U t)ᴴ * U' + U'ᴴ * U t) S t :=
    ((isBoundedBilinearMap_matrix_mul_cm.hasFDerivAt
      ((U t)ᴴ, U t)).comp_hasDerivWithinAt t (hUadj.prodMk hU)).sub_const 1
  have hnorm0 := (isBoundedBilinearMap_realFrobInner_cm.hasFDerivAt
      ((U t)ᴴ * U t - 1, (U t)ᴴ * U t - 1)).comp_hasDerivWithinAt t (hM.prodMk hM)
  have hnorm : HasDerivWithinAt (fun s ↦ realFrobInner ((U s)ᴴ * U s - 1) ((U s)ᴴ * U s - 1))
      (realFrobInner ((U t)ᴴ * U t - 1) ((U t)ᴴ * U' + U'ᴴ * U t) +
        realFrobInner ((U t)ᴴ * U' + U'ᴴ * U t) ((U t)ᴴ * U t - 1)) S t := by
    refine hnorm0.congr_deriv ?_
    exact isBoundedBilinearMap_realFrobInner_cm.deriv_apply _ _
  have hfun : (fun s ↦ ‖((γ s).2 k)ᴴ * (γ s).2 k - 1‖ ^ 2) =
      fun s ↦ realFrobInner ((U s)ᴴ * U s - 1) ((U s)ᴴ * U s - 1) := by
    ext s; rw [realFrobInner_self]
  rw [hfun]
  refine hnorm.congr_deriv ?_
  let M : Matrix (Fin n) (Fin n) ℂ := (U t)ᴴ * U t - 1
  let S_k : Matrix (Fin n) (Fin n) ℂ := skewPart ((U t)ᴴ * multiGradU ρs σs (γ t).1 (γ t).2 k)
  have hS_skew : S_kᴴ = -S_k := skewPart_conjTranspose _
  have hU'_eq : U' = -(U t * S_k) := by dsimp [U', S_k]; rw [multiFlowFieldU_def, neg_mul]
  have hU'_adj : U'ᴴ = S_k * (U t)ᴴ := by
    rw [hU'_eq, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hS_skew, neg_mul, neg_neg]
  have hM'_eq : (U t)ᴴ * U' + U'ᴴ * U t = S_k * M - M * S_k := by
    rw [hU'_adj, hU'_eq, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_assoc S_k (U t)ᴴ (U t)]
    have hUU : (U t)ᴴ * U t = M + 1 := by simp [M]
    rw [hUU, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have hterm1 : realFrobInner M (S_k * M) = 0 := by
    have hMM : (M * Mᴴ).IsHermitian := by
      change (M * Mᴴ)ᴴ = M * Mᴴ; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [realFrobInner_comm M (S_k * M), realFrobInner_mul_right, realFrobInner_comm S_k (M * Mᴴ),
      realFrobInner_hermitian_skewHermitian hMM hS_skew]
  have hterm2 : realFrobInner M (M * S_k) = 0 := by
    have hMM : (Mᴴ * M).IsHermitian := by
      change (Mᴴ * M)ᴴ = Mᴴ * M; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [realFrobInner_comm M (M * S_k), realFrobInner_mul_left, realFrobInner_comm S_k (Mᴴ * M),
      realFrobInner_hermitian_skewHermitian hMM hS_skew]
  have hzero : realFrobInner M ((U t)ᴴ * U' + U'ᴴ * U t) = 0 := by
    rw [hM'_eq, realFrobInner_sub_right, hterm1, hterm2, sub_zero]
  rw [realFrobInner_comm ((U t)ᴴ * U' + U'ᴴ * U t) M]
  change realFrobInner M ((U t)ᴴ * U' + U'ᴴ * U t) +
    realFrobInner M ((U t)ᴴ * U' + U'ᴴ * U t) = 0
  rw [hzero, add_zero]

/-- Preservation of the unitary group constraint along `IsMultiDescentFlowSolution`
(`main0303.tex:776`). -/
theorem isMultiDescentFlowSolution_unitary_mem {n r m : ℕ}
    {ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hsol : IsMultiDescentFlowSolution ρs σs (Set.Ici 0) γ)
    {k : Fin r} (hU₀ : (γ 0).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∀ t ∈ Set.Ici (0 : ℝ), (γ t).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  intro t ht
  rw [isMultiDescentFlowSolution_def] at hsol
  have herr_zero : ‖((γ t).2 k)ᴴ * (γ t).2 k - 1‖ ^ 2 = 0 := by
    have h1 : ((γ 0).2 k)ᴴ * (γ 0).2 k = 1 := by
      simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 hU₀
    rcases eq_or_lt_of_le ht with rfl | h0t
    · simp [h1]
    · have hconst := (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (f := fun s ↦ ‖((γ s).2 k)ᴴ * (γ s).2 k - 1‖ ^ 2)
        (fun s hs ↦ (hasDerivWithinAt_multi_unitaryError_eq_zero k
          ((hsol s hs.1).mono Set.Icc_subset_Ici_self)).differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hasDerivWithinAt_multi_unitaryError_eq_zero k
            ((hsol s hs.1).mono Set.Icc_subset_Ici_self)).hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Icc h0t s hs), ContinuousLinearMap.toSpanSingleton_zero])
        ⟨ht, le_rfl⟩ ⟨le_rfl, ht⟩
      simpa [h1] using hconst
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 herr_zero))

/-- Along any multi-pair projected gradient flow on `[0, ∞)` starting in `U(n)^r`,
`multiChannelObj` is monotonically nonincreasing (`AntitoneOn`, `main0303.tex:776`). -/
theorem multiChannelObj_antitoneOn_Ici_flow {n r m : ℕ}
    {ρs σs : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hρ : ∀ j, (ρs j).IsHermitian) (hσ : ∀ j, (σs j).IsHermitian)
    {γ : ℝ → (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)}
    (hsol : IsMultiDescentFlowSolution ρs σs (Set.Ici 0) γ)
    (hU₀ : ∀ k : Fin r, (γ 0).2 k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    AntitoneOn (fun s ↦ multiChannelObj ρs σs (γ s).1 (γ s).2) (Set.Ici 0) :=
  multiChannelObj_antitoneOn_flow hρ hσ (convex_Ici 0) hsol
    fun s hs k ↦ isMultiDescentFlowSolution_unitary_mem hsol (hU₀ k) s hs

end MultiPairFlow

end Papers.arxiv_2506_21830
