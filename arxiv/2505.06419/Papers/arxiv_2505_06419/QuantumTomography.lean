module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xun Tang, Yuehaw Khoo, and Lexing Ying, "Initialization and training of matrix product state
probabilistic models", arXiv:2505.06419 (v1), https://arxiv.org/abs/2505.06419.
Original paper copyright (c) 2025 Xun Tang, Yuehaw Khoo, and Lexing Ying, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Matrix Product State Quantum State Tomography and Local Product Unitaries

This module formalizes the quantum state tomography (QST) framework for complex matrix product
states (MPS), the reduction of computational-basis MPS tomography to real and complex Born
machines, and exact MPS bond-rank preservation under tensor-product local unitaries and random
Pauli-basis measurements from Xun Tang, Yuehaw Khoo, and Lexing Ying, *Initialization and training
of matrix product state probabilistic models* (`arXiv:2505.06419v1`).

## Main declarations

- **Complex MPS quantum states**: `boolToBit`, `mpsRawState`, `mpsStateNormSq`, `mpsQuantumState`,
  `isNormalizedState_mpsQuantumState`, `bornProb_mpsQuantumState`,
  `bornProb_mpsQuantumState_smul`, `not_isNormalizedState_div_mpsStateNormSq_counterexample`,
  `complexifyMPS`.
- **QST likelihood, Born-machine reduction, and KL optimality**: `qstOutcomeProb`,
  `qstEmpiricalNLL`, `mpsTomographyNLL`, `mpsTomographyNLL_refl_eq`,
  `mpsTomographyNLL_refl_complexifyMPS`, `qstPopulationNLL`, `qstEnsemblePopulationNLL`,
  `qstPopulationNLL_sub_self_eq_discreteKLDiv`, `qstEnsemblePopulationNLL_self_le`.
- **Local product unitaries and exact MPS shape preservation**: `localMatrixOp`, `prodLocalOp`,
  `prodLocalUnitary`, `applyLocalMatrices`, `mpsRawState_applyLocalMatrices`,
  `mpsQuantumState_applyLocalUnitary`, `phaseGateConjMat`, `pauliYBasisMat`, `pauliBasisMat`,
  `pauliBasisUnitary`, `pauliStringUnitary`, `mpsQuantumState_applyPauliBasis`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.06419v1`):
- Section `\label{sec: local minima in MPS tomography}` (lines 274–291): `boolToBit`,
  `mpsRawState`, `mpsStateNormSq`, `mpsQuantumState`, `isNormalizedState_mpsQuantumState`,
  `bornProb_mpsQuantumState`, `bornProb_mpsQuantumState_smul`,
  `not_isNormalizedState_div_mpsStateNormSq_counterexample`, `complexifyMPS`, `qstOutcomeProb`,
  `qstEmpiricalNLL`, `mpsTomographyNLL`, `mpsTomographyNLL_refl_eq`,
  `mpsTomographyNLL_refl_complexifyMPS`, `qstPopulationNLL_sub_self_eq_discreteKLDiv`,
  `qstEnsemblePopulationNLL_self_le`.
- Section `\label{sec: experiment setting TFIM}` (lines 306–307): `localMatrixOp`, `prodLocalOp`,
  `prodLocalUnitary`, `applyLocalMatrices`, `mpsRawState_applyLocalMatrices`,
  `mpsQuantumState_applyLocalUnitary`, `pauliYBasisMat`, `pauliBasisUnitary`,
  `pauliStringUnitary`, `mpsQuantumState_applyPauliBasis`.
-/

@[expose] public section

namespace Papers.arxiv_2505_06419

open scoped BigOperators InnerProductSpace
open QuantumInformation

/-! ### 1. Complex MPS quantum states on `QubitSpace n` -/

/-- Canonical equivalence between Boolean qubit coordinates `Bool` and binary mode indices
`Fin 2`, mapping `false ↦ 0` and `true ↦ 1`. -/
def boolToBit : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun | 0 => false | 1 => true
  left_inv b := by cases b <;> rfl
  right_inv s := by fin_cases s <;> rfl

/-- Definitional evaluation of `boolToBit` as `if b then 1 else 0`. -/
lemma boolToBit_def (b : Bool) : boolToBit b = if b then 1 else 0 := rfl

@[simp, grind =] lemma boolToBit_false : boolToBit false = 0 := rfl
@[simp, grind =] lemma boolToBit_true : boolToBit true = 1 := rfl
@[simp, grind =] lemma boolToBit_symm_zero : boolToBit.symm 0 = false := rfl
@[simp, grind =] lemma boolToBit_symm_one : boolToBit.symm 1 = true := rfl
@[simp, grind =] lemma boolToBit_not (b : Bool) : boolToBit (!b) = 1 - boolToBit b := by
  cases b <;> rfl

section ComplexMPS

variable {n : ℕ} {r : Fin (n + 1) → ℕ}

/-- Unnormalized complex matrix product state vector $\tilde{\psi}_\theta \in
\mathrm{QubitSpace}(n)$ with computational-basis amplitudes `T.eval (boolToBit ∘ b)`. -/
def mpsRawState (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] : QubitSpace n :=
  WithLp.toLp 2 (fun b : Fin n → Bool ↦ T.eval (boolToBit ∘ b))

/-- Definitional unfolding of `mpsRawState`. -/
lemma mpsRawState_def (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] :
    mpsRawState T = WithLp.toLp 2 (fun b : Fin n → Bool ↦ T.eval (boolToBit ∘ b)) := rfl

@[simp, grind =] lemma mpsRawState_apply (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] (b : Fin n → Bool) :
    (mpsRawState T).ofLp b = T.eval (boolToBit ∘ b) := rfl

/-- Computational-basis overlap $\langle b | \tilde{\psi}_\theta \rangle_{\mathbb{C}}$ of
`mpsRawState T` recovers `T.eval (boolToBit ∘ b)`. -/
@[simp, grind =] theorem inner_ket_mpsRawState (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] (b : Fin n → Bool) :
    ⟪ket b, mpsRawState T⟫_ℂ = T.eval (boolToBit ∘ b) := by
  rw [inner_ket_left, mpsRawState_apply]

/-- Scaling core `0` of `T` by $c \in \mathbb{C}$ scales `mpsRawState T` by $c$ when $0 < n$. -/
theorem mpsRawState_smul (c : ℂ) (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] (hn : 0 < n) :
    mpsRawState (T.smul c) = c • mpsRawState T := by ext b; simp [T.eval_smul c hn]

/-- MPS normalization constant $Z_\theta = \|\tilde{\psi}_\theta\|^2 =
\sum_{b \in \{0,1\}^n} |\tilde{\psi}_\theta(b)|^2$. -/
noncomputable def mpsStateNormSq (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] : ℝ := ‖mpsRawState T‖ ^ 2

/-- Definitional unfolding of `mpsStateNormSq`. -/
lemma mpsStateNormSq_def (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] : mpsStateNormSq T = ‖mpsRawState T‖ ^ 2 := rfl

/-- Expansion of `mpsStateNormSq T` as the sum of squared moduli over Boolean bitstrings. -/
theorem mpsStateNormSq_eq_sum (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] :
    mpsStateNormSq T = ∑ b : Fin n → Bool, ‖T.eval (boolToBit ∘ b)‖ ^ 2 := by
  rw [mpsStateNormSq_def, EuclideanSpace.norm_sq_eq]; simp

/-- Expansion of `mpsStateNormSq T` over binary multi-indices `Fin n → Fin 2`. -/
theorem mpsStateNormSq_eq_sum_fin (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] :
    mpsStateNormSq T = ∑ z : Fin n → Fin 2, ‖T.eval z‖ ^ 2 := by
  rw [mpsStateNormSq_eq_sum]
  exact (Equiv.arrowCongr (Equiv.refl (Fin n)) boolToBit).sum_comp fun z ↦ ‖T.eval z‖ ^ 2

/-- Complex self-inner product identity $\langle \tilde{\psi}_\theta, \tilde{\psi}_\theta
\rangle_{\mathbb{C}} = Z_\theta$. -/
theorem inner_mpsRawState_self (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] :
    ⟪mpsRawState T, mpsRawState T⟫_ℂ = (mpsStateNormSq T : ℂ) := by
  simp [inner_self_eq_norm_sq_to_K, mpsStateNormSq_def, Complex.ofReal_pow]

/-- Real inner-product characterization $Z_\theta = \mathrm{Re}\langle \tilde{\psi}_\theta,
\tilde{\psi}_\theta \rangle_{\mathbb{C}}$. -/
theorem mpsStateNormSq_eq_re_inner (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] :
    mpsStateNormSq T = (⟪mpsRawState T, mpsRawState T⟫_ℂ).re := by
  rw [inner_mpsRawState_self, Complex.ofReal_re]

/-- Nonnegativity of the MPS normalization constant $Z_\theta \ge 0$. -/
theorem mpsStateNormSq_nonneg (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] : 0 ≤ mpsStateNormSq T := sq_nonneg _

/-- Strict positivity of $Z_\theta$ holds if and only if `mpsRawState T ≠ 0`. -/
theorem mpsStateNormSq_pos_iff (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] : 0 < mpsStateNormSq T ↔ mpsRawState T ≠ 0 := by
  rw [mpsStateNormSq_def, sq_pos_iff, norm_ne_zero_iff]

/-- Scaling core `0` by $c \in \mathbb{C}$ multiplies `mpsStateNormSq` by $\|c\|^2$ when $0 < n$. -/
theorem mpsStateNormSq_smul (c : ℂ) (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] (hn : 0 < n) :
    mpsStateNormSq (T.smul c) = ‖c‖ ^ 2 * mpsStateNormSq T := by
  rw [mpsStateNormSq_def, mpsRawState_smul c T hn, norm_smul, mul_pow, mpsStateNormSq_def]

/-- Normalized complex matrix product state $|\psi_\theta\rangle =
\|\tilde{\psi}_\theta\|^{-1} \tilde{\psi}_\theta \in \mathrm{QubitSpace}(n)$. -/
noncomputable def mpsQuantumState (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] : QubitSpace n :=
  (‖mpsRawState T‖ : ℂ)⁻¹ • mpsRawState T

/-- Definitional unfolding of `mpsQuantumState`. -/
lemma mpsQuantumState_def (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] :
    mpsQuantumState T = (‖mpsRawState T‖ : ℂ)⁻¹ • mpsRawState T := rfl

@[simp, grind =] lemma mpsQuantumState_apply (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] (b : Fin n → Bool) :
    (mpsQuantumState T).ofLp b = (‖mpsRawState T‖ : ℂ)⁻¹ * T.eval (boolToBit ∘ b) := rfl

/-- Whenever `mpsRawState T ≠ 0`, `mpsQuantumState T` has unit Hilbert-space norm. -/
theorem isNormalizedState_mpsQuantumState {T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))] (hT : mpsRawState T ≠ 0) :
    IsNormalizedState (mpsQuantumState T) := by
  rw [mpsQuantumState_def, isNormalizedState_iff, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hT)]

/-- Born-rule probability $|\langle b | \psi_\theta \rangle|^2 = |q_\theta(b)|^2 / Z_\theta$. -/
theorem bornProb_mpsQuantumState (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] (b : Fin n → Bool) :
    bornProb (mpsQuantumState T) b = ‖T.eval (boolToBit ∘ b)‖ ^ 2 / mpsStateNormSq T := by
  rw [bornProb_apply, mpsQuantumState_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_norm, mul_pow, inv_pow, mpsStateNormSq_def, div_eq_inv_mul]

/-- Every nonzero complex MPS induces a valid probability distribution via `bornProb`. -/
theorem isProbDist_bornProb_mpsQuantumState {T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ}
    [NeZero (r 0)] [NeZero (r (Fin.last n))] (hT : mpsRawState T ≠ 0) :
    ProbabilityTheory.IsProbDist (bornProb (mpsQuantumState T)) :=
  (isNormalizedState_mpsQuantumState hT).isProbDist_bornProb

/-- Complex rescaling of core `0` multiplies `mpsQuantumState T` by $c / \|c\|$ when $0 < n$. -/
theorem mpsQuantumState_smul (c : ℂ) (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] (hn : 0 < n) :
    mpsQuantumState (T.smul c) = (c / (‖c‖ : ℂ)) • mpsQuantumState T := by
  rw [mpsQuantumState_def, mpsQuantumState_def, mpsRawState_smul c T hn, norm_smul,
    Complex.ofReal_mul, mul_inv, smul_smul, smul_smul]; congr 1; ring

/-- Global scale and phase invariance of MPS Born probabilities for $c \ne 0$ and $0 < n$. -/
theorem bornProb_mpsQuantumState_smul {c : ℂ} (hc : c ≠ 0)
    (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] (hn : 0 < n) :
    bornProb (mpsQuantumState (T.smul c)) = bornProb (mpsQuantumState T) := by
  funext b
  have hunit : ‖c / (‖c‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr hc)]
  rw [mpsQuantumState_smul c T hn, bornProb_apply, bornProb_apply, PiLp.smul_apply, smul_eq_mul,
    norm_mul, hunit, one_mul]

/-- Embedding of a real MPS `T` into a complex MPS of identical shape along $\mathbb{R}
\hookrightarrow \mathbb{C}$. -/
def complexifyMPS (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℝ) :
    TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ where
  cores p α s β := (T.cores p α s β : ℂ)

@[simp, grind =] lemma cores_complexifyMPS (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℝ)
    (p : Fin n) (α : Fin (r p.castSucc)) (s : Fin 2) (β : Fin (r p.succ)) :
    (complexifyMPS T).cores p α s β = (T.cores p α s β : ℂ) := rfl

private lemma prefixMat_complexifyMPS (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℝ)
    (k : ℕ) (hk : k ≤ n) (z : Fin n → Fin 2) :
    (complexifyMPS T).prefixMat k hk z = (T.prefixMat k hk z).map Complex.ofReal := by
  induction k with
  | zero =>
    ext α β
    rw [TensorTrain.TTDecomposition.prefixMat_zero, TensorTrain.TTDecomposition.prefixMat_zero,
      Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  | succ k ih =>
    rw [TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_succ,
      ih (Nat.le_of_succ_le hk)]
    ext α β; rw [Matrix.mul_apply, Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun γ _ ↦ by
      rw [Matrix.map_apply, Complex.ofReal_mul, TensorTrain.TTDecomposition.slice_apply,
        TensorTrain.TTDecomposition.slice_apply, cores_complexifyMPS]

/-- Evaluating `complexifyMPS T` casts `T.eval z` into $\mathbb{C}$. -/
@[simp, grind =] theorem eval_complexifyMPS (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℝ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] (z : Fin n → Fin 2) :
    (complexifyMPS T).eval z = (T.eval z : ℂ) := by
  rw [TensorTrain.TTDecomposition.eval_def, prefixMat_complexifyMPS, Matrix.map_apply,
    TensorTrain.TTDecomposition.eval_def]

/-- For a real MPS `T`, `mpsStateNormSq (complexifyMPS T)` equals
$\sum_z (T.\mathrm{eval}\,z)^2$. -/
theorem mpsStateNormSq_complexifyMPS (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℝ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] :
    mpsStateNormSq (complexifyMPS T) = ∑ z : Fin n → Fin 2, (T.eval z) ^ 2 := by
  rw [mpsStateNormSq_eq_sum_fin]
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [eval_complexifyMPS, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The Born distribution of `mpsQuantumState (complexifyMPS T)` coincides with the real
Born-machine density $(T.\mathrm{eval}(b))^2 / \sum_z (T.\mathrm{eval}(z))^2$. -/
theorem bornProb_mpsQuantumState_complexifyMPS (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℝ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] (b : Fin n → Bool) :
    bornProb (mpsQuantumState (complexifyMPS T)) b =
      (T.eval (boolToBit ∘ b)) ^ 2 / ∑ z : Fin n → Fin 2, (T.eval z) ^ 2 := by
  rw [bornProb_mpsQuantumState, eval_complexifyMPS, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    mpsStateNormSq_complexifyMPS]

end ComplexMPS

/-- Concrete 1-site open-boundary complex MPS with `G_0(0, 0, 0) = 2`, `G_0(0, 1, 0) = 0`, and
`Z_θ = mpsStateNormSq T = 4` showing that `mpsQuantumState T` has unit norm whereas dividing
`mpsRawState T` by `Z_θ` instead of `√Z_θ` fails `IsNormalizedState`. -/
theorem not_isNormalizedState_div_mpsStateNormSq_counterexample :
    ∃ (r : Fin 2 → ℕ) (_ : NeZero (r 0)) (_ : NeZero (r (Fin.last 1)))
      (T : TensorTrain.TTDecomposition 1 (fun _ ↦ 2) r ℂ),
      r = ![1, 1] ∧
      r 0 = 1 ∧
      r (Fin.last 1) = 1 ∧
      T.cores 0 ⟨0, NeZero.pos (r 0)⟩ 0 ⟨0, NeZero.pos (r (Fin.last 1))⟩ = 2 ∧
      T.cores 0 ⟨0, NeZero.pos (r 0)⟩ 1 ⟨0, NeZero.pos (r (Fin.last 1))⟩ = 0 ∧
      mpsRawState T ≠ 0 ∧
      mpsStateNormSq T = 4 ∧
      IsNormalizedState (mpsQuantumState T) ∧
      ¬ IsNormalizedState ((mpsStateNormSq T : ℂ)⁻¹ • mpsRawState T) := by
  let r : Fin 2 → ℕ := ![1, 1]
  have hr0 : NeZero (r 0) := ⟨by decide⟩
  have hr1 : NeZero (r (Fin.last 1)) := ⟨by decide⟩
  let T : TensorTrain.TTDecomposition 1 (fun _ ↦ 2) r ℂ :=
    { cores := fun _ _ s _ ↦ if s = 0 then 2 else 0 }
  have heval : ∀ z : Fin 1 → Fin 2, T.eval z = if z 0 = 0 then 2 else 0 := fun z ↦ by
    rw [TensorTrain.TTDecomposition.eval_def, TensorTrain.TTDecomposition.prefixMat_succ,
      TensorTrain.TTDecomposition.prefixMat_zero, Matrix.one_mul,
      TensorTrain.TTDecomposition.slice_apply]
    rfl
  have hnormSq : mpsStateNormSq T = 4 := by
    rw [mpsStateNormSq_eq_sum_fin]
    let e : Fin 2 ≃ (Fin 1 → Fin 2) :=
      { toFun := fun s _ ↦ s
        invFun := fun z ↦ z 0
        left_inv := fun _ ↦ rfl
        right_inv := fun z ↦ funext fun i ↦ by fin_cases i; rfl }
    rw [← e.sum_comp, Fin.sum_univ_two, heval, heval]
    norm_num [e]
  have hraw_ne : mpsRawState T ≠ 0 :=
    (mpsStateNormSq_pos_iff T).mp (by rw [hnormSq]; norm_num)
  have hnorm : ‖mpsRawState T‖ = 2 := by
    have hsq : ‖mpsRawState T‖ ^ 2 = 4 := hnormSq
    nlinarith [norm_nonneg (mpsRawState T)]
  refine ⟨r, hr0, hr1, T, rfl, rfl, rfl, rfl, rfl, hraw_ne, hnormSq,
    isNormalizedState_mpsQuantumState hraw_ne, ?_⟩
  rw [isNormalizedState_iff, norm_smul, hnormSq, hnorm]
  norm_num

/-! ### 2. QST negative log-likelihood, Born-machine reduction, and KL optimality -/

section TomographyNLL

variable {n B : ℕ} {r : Fin (n + 1) → ℕ}

/-- Outcome probability $|\langle b | U | \psi \rangle_{\mathbb{C}}|^2$ of observing bitstring $b$
when performing a computational-basis measurement on $U|\psi\rangle$. -/
noncomputable def qstOutcomeProb (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) (ψ : QubitSpace n)
    (b : Fin n → Bool) : ℝ := ‖⟪ket b, U ψ⟫_ℂ‖ ^ 2

lemma qstOutcomeProb_def (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) (ψ : QubitSpace n)
    (b : Fin n → Bool) : qstOutcomeProb U ψ b = ‖⟪ket b, U ψ⟫_ℂ‖ ^ 2 := rfl

@[simp, grind =] theorem qstOutcomeProb_eq_bornProb (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
    (ψ : QubitSpace n) (b : Fin n → Bool) : qstOutcomeProb U ψ b = bornProb (U ψ) b := by
  rw [qstOutcomeProb_def, inner_ket_left, bornProb_apply]

/-- Nonnegativity of QST measurement outcome probabilities. -/
theorem qstOutcomeProb_nonneg (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) (ψ : QubitSpace n)
    (b : Fin n → Bool) : 0 ≤ qstOutcomeProb U ψ b := sq_nonneg _

theorem qstOutcomeProb_refl (ψ : QubitSpace n) (b : Fin n → Bool) :
    qstOutcomeProb (LinearIsometryEquiv.refl ℂ (QubitSpace n)) ψ b = bornProb ψ b := by simp

/-- For any normalized state $\psi$ and unitary $U$, `qstOutcomeProb U ψ` is a probability
distribution on `Fin n → Bool`. -/
theorem isProbDist_qstOutcomeProb (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) : ProbabilityTheory.IsProbDist (qstOutcomeProb U ψ) := by
  rw [show qstOutcomeProb U ψ = bornProb (U ψ) from funext (qstOutcomeProb_eq_bornProb U ψ)]
  exact (hψ.map_linearIsometryEquiv U).isProbDist_bornProb

/-- For any normalized state $\psi$ and unitary $U$, the QST outcome probabilities sum to $1$. -/
theorem sum_qstOutcomeProb_eq_one (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) : ∑ b : Fin n → Bool, qstOutcomeProb U ψ b = 1 :=
  (isProbDist_qstOutcomeProb U hψ).sum_eq_one

/-- Global-phase invariance of QST outcome probabilities for $\|c\| = 1$. -/
theorem qstOutcomeProb_smul_of_norm_eq_one (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) {c : ℂ}
    (hc : ‖c‖ = 1) (ψ : QubitSpace n) :
    qstOutcomeProb U (c • ψ) = qstOutcomeProb U ψ := by funext b; simp [map_smul, hc]

/-- QST outcome probability on `mpsQuantumState T` via `mpsRawState T` and `mpsStateNormSq T`. -/
theorem qstOutcomeProb_mpsQuantumState (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
    (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] (b : Fin n → Bool) :
    qstOutcomeProb U (mpsQuantumState T) b =
      ‖⟪ket b, U (mpsRawState T)⟫_ℂ‖ ^ 2 / mpsStateNormSq T := by
  rw [qstOutcomeProb_def, mpsQuantumState_def, map_smul, inner_smul_right, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_norm, mul_pow, inv_pow, mpsStateNormSq_def,
    div_eq_inv_mul]

/-- Empirical quantum state tomography negative log-likelihood
$\mathcal{L}_{\mathrm{QST}}(\psi) = -\frac{1}{B}\sum_{j=1}^B \log |\langle b^{(j)} | U^{(j)} |
\psi \rangle|^2$. -/
noncomputable def qstEmpiricalNLL (outcomes : Fin B → (Fin n → Bool))
    (unitaries : Fin B → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)) (ψ : QubitSpace n) : ℝ :=
  -(B : ℝ)⁻¹ * ∑ j : Fin B, Real.log (qstOutcomeProb (unitaries j) ψ (outcomes j))

lemma qstEmpiricalNLL_def (outcomes : Fin B → (Fin n → Bool))
    (unitaries : Fin B → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)) (ψ : QubitSpace n) :
    qstEmpiricalNLL outcomes unitaries ψ =
      -(B : ℝ)⁻¹ * ∑ j : Fin B, Real.log (qstOutcomeProb (unitaries j) ψ (outcomes j)) := rfl

/-- Empirical MPS state tomography negative log-likelihood
$\mathcal{L}_{\mathrm{QST}}(\theta) = \mathcal{L}_{\mathrm{QST}}(|\psi_\theta\rangle)$. -/
noncomputable def mpsTomographyNLL (outcomes : Fin B → (Fin n → Bool))
    (unitaries : Fin B → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n))
    (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] : ℝ :=
  qstEmpiricalNLL outcomes unitaries (mpsQuantumState T)

lemma mpsTomographyNLL_def (outcomes : Fin B → (Fin n → Bool))
    (unitaries : Fin B → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n))
    (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] :
    mpsTomographyNLL outcomes unitaries T =
      qstEmpiricalNLL outcomes unitaries (mpsQuantumState T) := rfl

/-- Global scale/phase invariance of `mpsTomographyNLL` under `T.smul c` for $c \ne 0$ and
$0 < n$. -/
theorem mpsTomographyNLL_smul {c : ℂ} (hc : c ≠ 0) (outcomes : Fin B → (Fin n → Bool))
    (unitaries : Fin B → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n))
    (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] (hn : 0 < n) :
    mpsTomographyNLL outcomes unitaries (T.smul c) = mpsTomographyNLL outcomes unitaries T := by
  have hunit : ‖c / (‖c‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr hc)]
  rw [mpsTomographyNLL_def, mpsTomographyNLL_def, mpsQuantumState_smul c T hn,
    qstEmpiricalNLL_def, qstEmpiricalNLL_def]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [congr_fun (qstOutcomeProb_smul_of_norm_eq_one (unitaries j) hunit (mpsQuantumState T))
      (outcomes j)]

/-- **Reduction of MPS Tomography to Born Machine (`U^(j) = I`)**: when all measurement unitaries
are the identity, `mpsTomographyNLL` reduces to the computational-basis Born-machine empirical
negative log-likelihood over `bornProb (mpsQuantumState T)`. -/
theorem mpsTomographyNLL_refl_eq (outcomes : Fin B → (Fin n → Bool))
    (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] :
    mpsTomographyNLL outcomes (fun _ ↦ LinearIsometryEquiv.refl ℂ (QubitSpace n)) T =
      -(B : ℝ)⁻¹ * ∑ j : Fin B, Real.log (bornProb (mpsQuantumState T) (outcomes j)) := by
  simp [mpsTomographyNLL_def, qstEmpiricalNLL_def]

/-- **Reduction of Real-Core MPS Tomography to the Real Born Machine**: for real tensor-train cores
`T` under identity measurement unitaries, `mpsTomographyNLL` coincides with the real Born-machine
empirical negative log-likelihood. -/
theorem mpsTomographyNLL_refl_complexifyMPS (outcomes : Fin B → (Fin n → Bool))
    (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℝ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] :
    mpsTomographyNLL outcomes (fun _ ↦ LinearIsometryEquiv.refl ℂ (QubitSpace n))
        (complexifyMPS T) =
      -(B : ℝ)⁻¹ * ∑ j : Fin B,
        Real.log ((T.eval (boolToBit ∘ outcomes j)) ^ 2 / ∑ z : Fin n → Fin 2, (T.eval z) ^ 2) := by
  rw [mpsTomographyNLL_refl_eq]; simp only [bornProb_mpsQuantumState_complexifyMPS]

/-- Population (expected) QST negative log-likelihood of candidate state $\psi$ under ground-truth
state $\varphi$ and single unitary measurement setting $U$. -/
noncomputable def qstPopulationNLL (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
    (φ ψ : QubitSpace n) : ℝ :=
  -∑ b : Fin n → Bool, qstOutcomeProb U φ b * Real.log (qstOutcomeProb U ψ b)

lemma qstPopulationNLL_def (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) (φ ψ : QubitSpace n) :
    qstPopulationNLL U φ ψ =
      -∑ b : Fin n → Bool, qstOutcomeProb U φ b * Real.log (qstOutcomeProb U ψ b) := rfl

/-- Weighted ensemble population QST negative log-likelihood across a finite family of unitary
measurement settings `unitaries : ι → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)` with weights
`w : ι → ℝ`. -/
noncomputable def qstEnsemblePopulationNLL {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (unitaries : ι → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)) (φ ψ : QubitSpace n) : ℝ :=
  ∑ s : ι, w s * qstPopulationNLL (unitaries s) φ ψ

lemma qstEnsemblePopulationNLL_def {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (unitaries : ι → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)) (φ ψ : QubitSpace n) :
    qstEnsemblePopulationNLL w unitaries φ ψ =
      ∑ s : ι, w s * qstPopulationNLL (unitaries s) φ ψ := rfl

/-- **Exact Population QST Excess-Risk / KL Identity**: whenever the outcome support of $\varphi$
under $U$ is contained in that of $\psi$, the population QST NLL gap equals the discrete
Kullback–Leibler divergence between `qstOutcomeProb U φ` and `qstOutcomeProb U ψ`. -/
theorem qstPopulationNLL_sub_self_eq_discreteKLDiv (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
    (φ ψ : QubitSpace n) (hsupp : ∀ b, qstOutcomeProb U ψ b = 0 → qstOutcomeProb U φ b = 0) :
    qstPopulationNLL U φ ψ - qstPopulationNLL U φ φ =
      InformationTheory.discreteKLDiv (qstOutcomeProb U φ) (qstOutcomeProb U ψ) := by
  rw [qstPopulationNLL_def, qstPopulationNLL_def, InformationTheory.discreteKLDiv_eq_sum,
    neg_sub_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hp : qstOutcomeProb U φ b = 0
  · rw [hp]; ring
  · rw [Real.log_div hp (mt (hsupp b) hp)]; ring

private lemma discreteKLDiv_eq_zero_iff_of_isProbDist' {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hsupp : ∀ x, q x = 0 → p x = 0) : InformationTheory.discreteKLDiv p q = 0 ↔ p = q := by
  refine ⟨fun hkl ↦ ?_, fun h ↦ by rw [h, InformationTheory.discreteKLDiv_self]⟩
  have hterm_nn : ∀ x : X, 0 ≤ p x * Real.log (p x / q x) - (p x - q x) := fun x ↦ by
    by_cases hpx : p x = 0
    · simp [hpx, hq.nonneg x]
    · have hp_pos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx)
      have hq_pos : 0 < q x := lt_of_le_of_ne (hq.nonneg x) (Ne.symm (mt (hsupp x) hpx))
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      rw [show Real.log (q x / p x) = -Real.log (p x / q x) by rw [← inv_div, Real.log_inv]] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hsimp : p x * (q x / p x - 1) = q x - p x := by field_simp [hp_pos.ne']
      linarith
  have hsum_zero : ∑ x : X, (p x * Real.log (p x / q x) - (p x - q x)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← InformationTheory.discreteKLDiv_eq_sum,
      hkl, hp.sum_eq_one, hq.sum_eq_one, sub_self, sub_zero]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hterm_nn x).mp hsum_zero
  funext x; have hx := hall x (Finset.mem_univ x)
  by_cases hpx : p x = 0
  · simp only [hpx, zero_mul, zero_sub, neg_neg] at hx; linarith
  · have hp_pos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hpx)
    have hq_pos : 0 < q x := lt_of_le_of_ne (hq.nonneg x) (Ne.symm (mt (hsupp x) hpx))
    by_contra hne
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hq_pos hp_pos)
      (fun hr ↦ hne ((div_eq_one_iff_eq hp_pos.ne').mp hr).symm)
    rw [show Real.log (q x / p x) = -Real.log (p x / q x) by rw [← inv_div, Real.log_inv]] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hp_pos
    have hsimp : p x * (q x / p x - 1) = q x - p x := by field_simp [hp_pos.ne']
    linarith

/-- **Population QST Optimality (Single Unitary)**: for normalized states $\varphi, \psi$ with
outcome support inclusion under $U$, `qstPopulationNLL U φ` is minimized at $\psi = \varphi$. -/
theorem qstPopulationNLL_self_le (U : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) {φ ψ : QubitSpace n}
    (hφ : IsNormalizedState φ) (hψ : IsNormalizedState ψ)
    (hsupp : ∀ b, qstOutcomeProb U ψ b = 0 → qstOutcomeProb U φ b = 0) :
    qstPopulationNLL U φ φ ≤ qstPopulationNLL U φ ψ := by
  have hφ_dist := isProbDist_qstOutcomeProb U hφ
  have hψ_dist := isProbDist_qstOutcomeProb U hψ
  have hnn := InformationTheory.discreteKLDiv_nonneg hφ_dist.nonneg hψ_dist.nonneg
    hφ_dist.sum_eq_one hψ_dist.sum_eq_one hsupp
  linarith [qstPopulationNLL_sub_self_eq_discreteKLDiv U φ ψ hsupp]

/-- **Ensemble Population QST KL Optimality**: for any nonnegatively weighted unitary measurement
ensemble, expected QST NLL is globally minimized at $\psi = \varphi$ (and at any global-phase
multiple $c \cdot \varphi$ with $\|c\| = 1$). -/
theorem qstEnsemblePopulationNLL_self_le {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ s, 0 ≤ w s) (unitaries : ι → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n))
    {φ ψ : QubitSpace n} (hφ : IsNormalizedState φ) (hψ : IsNormalizedState ψ)
    (hsupp : ∀ s b, qstOutcomeProb (unitaries s) ψ b = 0 →
      qstOutcomeProb (unitaries s) φ b = 0) :
    qstEnsemblePopulationNLL w unitaries φ φ ≤ qstEnsemblePopulationNLL w unitaries φ ψ := by
  rw [qstEnsemblePopulationNLL_def, qstEnsemblePopulationNLL_def]
  exact Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (qstPopulationNLL_self_le (unitaries s) hφ hψ (hsupp s)) (hw s)

/-- Global-phase multiples $c \cdot \varphi$ ($\|c\| = 1$) achieve the exact ground-truth ensemble
population QST NLL. -/
theorem qstEnsemblePopulationNLL_smul_of_norm_eq_one {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (unitaries : ι → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)) (φ : QubitSpace n) {c : ℂ}
    (hc : ‖c‖ = 1) :
    qstEnsemblePopulationNLL w unitaries φ (c • φ) =
      qstEnsemblePopulationNLL w unitaries φ φ := by
  rw [qstEnsemblePopulationNLL_def, qstEnsemblePopulationNLL_def]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [qstPopulationNLL_def, qstPopulationNLL_def]
    simp only [qstOutcomeProb_smul_of_norm_eq_one (unitaries s) hc φ]

/-- For strictly positive ensemble weights `∀ s, 0 < w s`, a normalized state $\psi$ achieves the
minimum ensemble population QST NLL if and only if it matches the outcome distribution of $\varphi$
under every unitary in the ensemble. -/
theorem qstEnsemblePopulationNLL_eq_self_iff {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ s, 0 < w s) (unitaries : ι → (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n))
    {φ ψ : QubitSpace n} (hφ : IsNormalizedState φ) (hψ : IsNormalizedState ψ)
    (hsupp : ∀ s b, qstOutcomeProb (unitaries s) ψ b = 0 →
      qstOutcomeProb (unitaries s) φ b = 0) :
    qstEnsemblePopulationNLL w unitaries φ ψ = qstEnsemblePopulationNLL w unitaries φ φ ↔
      ∀ s, qstOutcomeProb (unitaries s) ψ = qstOutcomeProb (unitaries s) φ := by
  refine ⟨fun heq s ↦ ?_, fun hall ↦ ?_⟩
  · have hdiff : ∑ t : ι, w t * (qstPopulationNLL (unitaries t) φ ψ -
        qstPopulationNLL (unitaries t) φ φ) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← qstEnsemblePopulationNLL_def, heq, sub_self]
    have hnn : ∀ t : ι, 0 ≤ w t * (qstPopulationNLL (unitaries t) φ ψ -
        qstPopulationNLL (unitaries t) φ φ) := fun t ↦
      mul_nonneg (hw t).le (sub_nonneg.mpr (qstPopulationNLL_self_le (unitaries t) hφ hψ (hsupp t)))
    have hs := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ hnn t).mp hdiff s (Finset.mem_univ s)
    have hsub0 : qstPopulationNLL (unitaries s) φ ψ - qstPopulationNLL (unitaries s) φ φ = 0 :=
      (mul_eq_zero.mp hs).resolve_left (hw s).ne'
    rw [qstPopulationNLL_sub_self_eq_discreteKLDiv (unitaries s) φ ψ (hsupp s)] at hsub0
    exact ((discreteKLDiv_eq_zero_iff_of_isProbDist' (isProbDist_qstOutcomeProb (unitaries s) hφ)
      (isProbDist_qstOutcomeProb (unitaries s) hψ) (hsupp s)).mp hsub0).symm
  · rw [qstEnsemblePopulationNLL_def, qstEnsemblePopulationNLL_def]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [qstPopulationNLL_def, qstPopulationNLL_def, hall s]

end TomographyNLL

/-! ### 3. Local product unitaries $U = \bigotimes_{i=1}^n U_i$ and MPS shape preservation -/

section LocalProductUnitaries

variable {n : ℕ} {r : Fin (n + 1) → ℕ}

/-- Single-site $\mathbb{C}$-linear operator on `QubitSpace n` applying $A \in \mathrm{Mat}_{2\times
2}(\mathbb{C})$ to qubit $i$ and acting as the identity on all other sites. -/
def localMatrixOp (i : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun b : Fin n → Bool ↦
    ∑ s : Fin 2, A (boolToBit (b i)) s * ψ.ofLp (Function.update b i (boolToBit.symm s)))
  map_add' ψ φ := by ext b; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext b; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma localMatrixOp_def (i : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : QubitSpace n) :
    localMatrixOp i A ψ = WithLp.toLp 2 (fun b : Fin n → Bool ↦
      ∑ s : Fin 2, A (boolToBit (b i)) s * ψ.ofLp (Function.update b i (boolToBit.symm s))) := rfl

@[simp, grind =] lemma localMatrixOp_apply (i : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : QubitSpace n) (b : Fin n → Bool) :
    (localMatrixOp i A ψ).ofLp b =
      ∑ s : Fin 2, A (boolToBit (b i)) s * ψ.ofLp (Function.update b i (boolToBit.symm s)) := rfl

/-- `localMatrixOp i` of the complexified Pauli-$Z$ matrix coincides with `pauliZOp i`. -/
theorem localMatrixOp_pauliZMat (i : Fin n) :
    localMatrixOp i (pauliZMat.map Complex.ofReal) = pauliZOp i := by
  ext ψ b; cases h : b i <;>
  · simp only [localMatrixOp_apply, Fin.sum_univ_two, h, boolToBit_false, boolToBit_true,
      boolToBit_symm_zero, boolToBit_symm_one, Matrix.map_apply, pauliZMat_apply_zero_zero,
      pauliZMat_apply_zero_one, pauliZMat_apply_one_zero, pauliZMat_apply_one_one, pauliZOp_apply,
      bitSpin_false, bitSpin_true]
    rw [← h, Function.update_eq_self]; norm_num

/-- `localMatrixOp i` of the complexified Pauli-$X$ matrix coincides with `pauliXOp i`. -/
theorem localMatrixOp_pauliXMat (i : Fin n) :
    localMatrixOp i (pauliXMat.map Complex.ofReal) = pauliXOp i := by
  ext ψ b; cases h : b i <;> simp [Fin.sum_univ_two, bitFlip_apply, h]

/-- `localMatrixOp i` of `pauliYMat` coincides with `pauliYOp i`. -/
theorem localMatrixOp_pauliYMat (i : Fin n) :
    localMatrixOp i pauliYMat = pauliYOp i := by
  ext ψ b; cases h : b i <;> simp [Fin.sum_univ_two, bitFlip_apply, h]

/-- Action of `localMatrixOp i A` on `mpsRawState T` equals `mpsRawState (T.mapCore i A)`. -/
theorem localMatrixOp_mpsRawState (i : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] :
    localMatrixOp i A (mpsRawState T) = mpsRawState (T.mapCore i A) := by
  ext b; rw [localMatrixOp_apply, mpsRawState_apply, T.eval_mapCore i A, Matrix.modeEndo_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [mpsRawState_apply, Function.comp_apply]; congr 2; funext j
  by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]

/-- The $n$-site Kronecker tensor-product linear operator $\bigotimes_{i=0}^{n-1} A_i$ on
`QubitSpace n`. -/
def prodLocalOp (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun b : Fin n → Bool ↦
    ∑ b' : Fin n → Bool, (∏ i : Fin n, A i (boolToBit (b i)) (boolToBit (b' i))) * ψ.ofLp b')
  map_add' ψ φ := by ext b; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext b; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma prodLocalOp_def (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ψ : QubitSpace n) :
    prodLocalOp A ψ = WithLp.toLp 2 (fun b : Fin n → Bool ↦
      ∑ b' : Fin n → Bool,
        (∏ i : Fin n, A i (boolToBit (b i)) (boolToBit (b' i))) * ψ.ofLp b') := rfl

@[simp, grind =] lemma prodLocalOp_apply (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : QubitSpace n) (b : Fin n → Bool) :
    (prodLocalOp A ψ).ofLp b =
      ∑ b' : Fin n → Bool,
        (∏ i : Fin n, A i (boolToBit (b i)) (boolToBit (b' i))) * ψ.ofLp b' := rfl

/-- The tensor product of single-site identity matrices is the identity operator on
`QubitSpace n`. -/
@[simp] theorem prodLocalOp_one :
    prodLocalOp (fun _ : Fin n ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = LinearMap.id := by
  ext ψ b; rw [prodLocalOp_apply, LinearMap.id_apply, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    obtain ⟨i, hi⟩ : ∃ i : Fin n, b i ≠ b' i := by
      by_contra! hall; exact hb' (funext hall).symm
    have hzero : (1 : Matrix (Fin 2) (Fin 2) ℂ) (boolToBit (b i)) (boolToBit (b' i)) = 0 := by
      simp [boolToBit.injective.ne hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, zero_mul]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Functoriality of local tensor-product operators:
$(\bigotimes_i A_i) \circ (\bigotimes_i B_i) = \bigotimes_i (A_i B_i)$. -/
theorem prodLocalOp_comp (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (prodLocalOp A).comp (prodLocalOp B) = prodLocalOp (fun i ↦ A i * B i) := by
  ext ψ b; simp only [LinearMap.comp_apply, prodLocalOp_apply]
  simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [← Finset.sum_mul]; congr 1
  have hprod : ∏ i : Fin n, (A i * B i) (boolToBit (b i)) (boolToBit (b' i)) =
      ∑ z : Fin n → Fin 2,
        ∏ i : Fin n, A i (boolToBit (b i)) (z i) * B i (z i) (boolToBit (b' i)) := by
    simp_rw [Matrix.mul_apply, Fintype.prod_sum]
  rw [hprod, ← (Equiv.arrowCongr (Equiv.refl (Fin n)) boolToBit).sum_comp]
  refine Finset.sum_congr rfl fun b'' _ ↦ ?_
  rw [Finset.prod_mul_distrib]; rfl

/-- Single-site `localMatrixOp i M` agrees with `prodLocalOp` updated at site `i`. -/
theorem localMatrixOp_eq_prodLocalOp_update (i : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    localMatrixOp i M =
      prodLocalOp (Function.update (fun _ : Fin n ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i M) := by
  ext ψ b; rw [localMatrixOp_apply, prodLocalOp_apply]
  have hsub : ∀ b' : Fin n → Bool, (∃ j ≠ i, b' j ≠ b j) →
      (∏ j : Fin n, Function.update (fun _ : Fin n ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i M j
        (boolToBit (b j)) (boolToBit (b' j))) * ψ.ofLp b' = 0 := by
    rintro b' ⟨j, hji, hjb⟩
    have h0 : Function.update (fun _ : Fin n ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i M j
        (boolToBit (b j)) (boolToBit (b' j)) = 0 := by
      simp [Function.update_of_ne hji, boolToBit.injective.ne hjb.symm]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul]
  let sSet : Finset (Fin n → Bool) :=
    Finset.univ.image (fun s : Fin 2 ↦ Function.update b i (boolToBit.symm s))
  have hs_zero : ∀ b' ∈ Finset.univ, b' ∉ sSet →
      (∏ j : Fin n, Function.update (fun _ : Fin n ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i M j
        (boolToBit (b j)) (boolToBit (b' j))) * ψ.ofLp b' = 0 := fun b' _ hb' ↦ by
    refine hsub b' ?_; by_contra! hall; apply hb'
    refine Finset.mem_image.mpr ⟨boolToBit (b' i), Finset.mem_univ _, funext fun j ↦ ?_⟩
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, hall j hj]
  rw [← Finset.sum_subset (Finset.subset_univ sSet) hs_zero,
    Finset.sum_image (fun s₁ _ s₂ _ hs ↦ by simpa using congr_fun hs i)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1; rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Function.update_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Hilbert-space adjoint identity for `prodLocalOp`:
$\langle (\bigotimes_i A_i)\psi, \varphi \rangle_{\mathbb{C}} =
\langle \psi, (\bigotimes_i A_i^\dagger)\varphi \rangle_{\mathbb{C}}$. -/
theorem inner_prodLocalOp_left (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (ψ φ : QubitSpace n) :
    ⟪prodLocalOp A ψ, φ⟫_ℂ = ⟪ψ, prodLocalOp (fun i ↦ (A i).conjTranspose) φ⟫_ℂ := by
  simp only [PiLp.inner_apply, prodLocalOp_apply, RCLike.inner_apply, map_sum, Finset.sum_mul,
    Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_mul, map_prod]
  have hprod : (∏ i : Fin n, (starRingEnd ℂ) (A i (boolToBit (b i)) (boolToBit (b' i)))) =
      ∏ i : Fin n, (A i).conjTranspose (boolToBit (b' i)) (boolToBit (b i)) := rfl
  rw [hprod]; ring

/-- Single-site unitaries induce norm-preserving local tensor-product operators on
`QubitSpace n`. -/
theorem norm_prodLocalOp_unitary (U : Fin n → Matrix.unitaryGroup (Fin 2) ℂ)
    (ψ : QubitSpace n) : ‖prodLocalOp (fun i ↦ (U i).1) ψ‖ = ‖ψ‖ := by
  have hinner : ⟪prodLocalOp (fun i ↦ (U i).1) ψ, prodLocalOp (fun i ↦ (U i).1) ψ⟫_ℂ =
      ⟪ψ, ψ⟫_ℂ := by
    rw [inner_prodLocalOp_left, ← LinearMap.comp_apply, prodLocalOp_comp,
      show (fun i ↦ (U i).1.conjTranspose * (U i).1) = fun _ ↦ 1 from
        funext fun i ↦ Matrix.mem_unitaryGroup_iff'.mp (U i).2,
      prodLocalOp_one, LinearMap.id_apply]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), hinner]

/-- The $n$-site local product unitary $\bigotimes_{i=0}^{n-1} U_i$ bundled as a $\mathbb{C}$-linear
isometric equivalence on `QubitSpace n`. -/
noncomputable def prodLocalUnitary (U : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n where
  toLinearEquiv :=
    { toLinearMap := prodLocalOp (fun i ↦ (U i).1)
      invFun := prodLocalOp (fun i ↦ (U i).1.conjTranspose)
      left_inv := fun ψ ↦ by
        have hcomp : (prodLocalOp (fun i ↦ (U i).1.conjTranspose)).comp
            (prodLocalOp (fun i ↦ (U i).1)) = LinearMap.id := by
          rw [prodLocalOp_comp, show (fun i ↦ (U i).1.conjTranspose * (U i).1) = fun _ ↦ 1 from
            funext fun i ↦ Matrix.mem_unitaryGroup_iff'.mp (U i).2, prodLocalOp_one]
        exact DFunLike.congr_fun hcomp ψ
      right_inv := fun ψ ↦ by
        have hcomp : (prodLocalOp (fun i ↦ (U i).1)).comp
            (prodLocalOp (fun i ↦ (U i).1.conjTranspose)) = LinearMap.id := by
          rw [prodLocalOp_comp, show (fun i ↦ (U i).1 * (U i).1.conjTranspose) = fun _ ↦ 1 from
            funext fun i ↦ Matrix.mem_unitaryGroup_iff.mp (U i).2, prodLocalOp_one]
        exact DFunLike.congr_fun hcomp ψ }
  norm_map' := norm_prodLocalOp_unitary U

@[simp, grind =] lemma prodLocalUnitary_apply (U : Fin n → Matrix.unitaryGroup (Fin 2) ℂ)
    (ψ : QubitSpace n) : prodLocalUnitary U ψ = prodLocalOp (fun i ↦ (U i).1) ψ := rfl

/-- Simultaneous mode-matrix action on all $n$ cores of an MPS decomposition `T`, producing an MPS
of the exact same bond-rank function `r`. -/
def applyLocalMatrices (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ) :
    TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ where
  cores i α s β := ∑ t : Fin 2, A i s t * T.cores i α t β

@[simp, grind =] lemma cores_applyLocalMatrices (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    (i : Fin n) (α : Fin (r i.castSucc)) (s : Fin 2) (β : Fin (r i.succ)) :
    (applyLocalMatrices A T).cores i α s β = ∑ t : Fin 2, A i s t * T.cores i α t β := rfl

/-- Applying identity matrices on every site leaves the MPS cores unchanged. -/
@[simp] theorem applyLocalMatrices_one (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ) :
    applyLocalMatrices (fun _ : Fin n ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) T = T := by
  ext i α s β; simp [Matrix.one_apply]

/-- Composition of `applyLocalMatrices` corresponds to sitewise matrix multiplication. -/
theorem applyLocalMatrices_comp (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ) :
    applyLocalMatrices A (applyLocalMatrices B T) =
      applyLocalMatrices (fun i ↦ A i * B i) T := by
  ext i α s β
  simp only [cores_applyLocalMatrices, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring

/-- Updating site $p$ of `applyLocalMatrices` via `T.mapCore p (A p)` matches the prefix-updated
matrix family. -/
private lemma applyLocalMatrices_prefix_mapCore (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ) (k : ℕ) (hk : k < n) :
    let truncA : ℕ → Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
      fun m i ↦ if i.1 < m then A i else 1
    (applyLocalMatrices (truncA k) T).mapCore ⟨k, hk⟩ (A ⟨k, hk⟩) =
      applyLocalMatrices (truncA (k + 1)) T := by
  dsimp only; ext i α s β
  rw [← TensorTrain.TTDecomposition.slice_apply]
  by_cases hi : i = ⟨k, hk⟩
  · subst hi
    rw [TensorTrain.TTDecomposition.slice_mapCore_same, Matrix.sum_apply, cores_applyLocalMatrices]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, TensorTrain.TTDecomposition.slice_apply,
      cores_applyLocalMatrices]
    simp only [show ¬ (k < k) by omega, ↓reduceIte, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, Nat.lt_succ_self]
  · have hne_val : i.1 ≠ k := fun hv ↦ hi (Fin.ext hv)
    rw [TensorTrain.TTDecomposition.slice_mapCore_ne _ hi, TensorTrain.TTDecomposition.slice_apply,
      cores_applyLocalMatrices, cores_applyLocalMatrices]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hiff : (i.1 < k) ↔ (i.1 < k + 1) := ⟨by omega, by omega⟩
    simp only [hiff]

/-- **Exact MPS Core-Transformation Law for Local Product Operators**: applying
`prodLocalOp A` to `mpsRawState T` equals `mpsRawState (applyLocalMatrices A T)`. -/
theorem mpsRawState_applyLocalMatrices (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] :
    prodLocalOp A (mpsRawState T) = mpsRawState (applyLocalMatrices A T) := by
  let truncA : ℕ → Fin n → Matrix (Fin 2) (Fin 2) ℂ := fun m i ↦ if i.1 < m then A i else 1
  have hstep : ∀ (k : ℕ) (hk : k ≤ n),
      prodLocalOp (truncA k) (mpsRawState T) = mpsRawState (applyLocalMatrices (truncA k) T) := by
    intro k hk; induction k with
    | zero =>
      have h0 : truncA 0 = fun _ ↦ 1 := funext fun i ↦ by simp [truncA]
      rw [h0, prodLocalOp_one, LinearMap.id_apply, applyLocalMatrices_one]
    | succ k ih =>
      let p : Fin n := ⟨k, hk⟩
      have hcore : applyLocalMatrices (truncA (k + 1)) T =
          (applyLocalMatrices (truncA k) T).mapCore p (A p) :=
        (applyLocalMatrices_prefix_mapCore A T k hk).symm
      have hop : prodLocalOp (truncA (k + 1)) =
          (localMatrixOp p (A p)).comp (prodLocalOp (truncA k)) := by
        rw [localMatrixOp_eq_prodLocalOp_update, prodLocalOp_comp]; congr 1; funext q
        by_cases hqp : q = p
        · subst hqp; simp [truncA, p]
        · have hne_val : q.1 ≠ k := fun hv ↦ hqp (Fin.ext hv)
          have hq_eq : truncA (k + 1) q = truncA k q := by
            simp only [truncA]; congr 1; exact propext ⟨by omega, by omega⟩
          rw [hq_eq, Function.update_of_ne hqp, one_mul]
      rw [hcore, ← localMatrixOp_mpsRawState, ← ih (Nat.le_of_succ_le hk), hop,
        LinearMap.comp_apply]
  simpa [show truncA n = A from funext fun i ↦ by simp [truncA, i.isLt]] using hstep n le_rfl

/-- Local product unitaries preserve the MPS normalization constant $Z_\theta$. -/
theorem mpsStateNormSq_applyLocalUnitary (U : Fin n → Matrix.unitaryGroup (Fin 2) ℂ)
    (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] :
    mpsStateNormSq (applyLocalMatrices (fun i ↦ (U i).1) T) = mpsStateNormSq T := by
  rw [mpsStateNormSq_def, ← mpsRawState_applyLocalMatrices (fun i ↦ (U i).1) T,
    ← prodLocalUnitary_apply, (prodLocalUnitary U).norm_map, mpsStateNormSq_def]

/-- **Exact MPS Shape Preservation under Local Product Unitaries**: for any single-site unitaries
$U_i \in \mathrm{U}(2)$, the rotated normalized MPS state $(\bigotimes_{i=1}^n U_i)|\psi_\theta
\rangle$ equals `mpsQuantumState (applyLocalMatrices (fun i ↦ (U i).1) T)` with the exact same
bond-rank profile `r`. -/
theorem mpsQuantumState_applyLocalUnitary (U : Fin n → Matrix.unitaryGroup (Fin 2) ℂ)
    (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] :
    mpsQuantumState (applyLocalMatrices (fun i ↦ (U i).1) T) =
      prodLocalUnitary U (mpsQuantumState T) := by
  rw [mpsQuantumState_def, mpsQuantumState_def,
    ← mpsRawState_applyLocalMatrices (fun i ↦ (U i).1) T,
    ← prodLocalUnitary_apply, (prodLocalUnitary U).norm_map, map_smul]

/-- Under a local product unitary $U = \bigotimes_{i=1}^n U_i$, the QST outcome probability reduces
to a direct MPS contraction of `applyLocalMatrices (fun i ↦ (U i).1) T`. -/
theorem qstOutcomeProb_prodLocalUnitary_mpsQuantumState
    (U : Fin n → Matrix.unitaryGroup (Fin 2) ℂ)
    (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] (b : Fin n → Bool) :
    qstOutcomeProb (prodLocalUnitary U) (mpsQuantumState T) b =
      ‖(applyLocalMatrices (fun i ↦ (U i).1) T).eval (boolToBit ∘ b)‖ ^ 2 / mpsStateNormSq T := by
  rw [qstOutcomeProb_eq_bornProb, ← mpsQuantumState_applyLocalUnitary, bornProb_mpsQuantumState,
    mpsStateNormSq_applyLocalUnitary]

/-- Single-qubit phase gate $S^\dagger = \mathrm{diag}(1, -i)$ rotating the $Y$-eigenbasis onto the
$X$-eigenbasis before Hadamard transformation. -/
noncomputable def phaseGateConjMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -Complex.I else 0

lemma phaseGateConjMat_def :
    phaseGateConjMat = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -Complex.I else 0 := rfl

@[simp, grind =] lemma phaseGateConjMat_apply (i j : Fin 2) :
    phaseGateConjMat i j =
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -Complex.I else 0 := rfl

/-- `phaseGateConjMat` belongs to $\mathrm{U}(2)$. -/
theorem phaseGateConjMat_mem_unitaryGroup : phaseGateConjMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma phaseGateConjMat_mul_pauliYMat_mul_conjTranspose :
    phaseGateConjMat * pauliYMat * phaseGateConjMat.conjTranspose =
      pauliXMat.map Complex.ofReal := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The single-qubit Pauli-$Y$ eigenbasis measurement matrix
$U_Y = H S^\dagger = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & -i \\ 1 & i \end{pmatrix}$. -/
noncomputable def pauliYBasisMat : Matrix (Fin 2) (Fin 2) ℂ := hadamardMat * phaseGateConjMat

lemma pauliYBasisMat_def : pauliYBasisMat = hadamardMat * phaseGateConjMat := rfl

/-- `pauliYBasisMat` belongs to the single-qubit unitary group $\mathrm{U}(2)$. -/
theorem pauliYBasisMat_mem_unitaryGroup : pauliYBasisMat ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  Submonoid.mul_mem _ hadamardMat_mem_unitaryGroup phaseGateConjMat_mem_unitaryGroup

/-- Conjugating `pauliYMat` by `pauliYBasisMat` diagonalizes it into $Z_{\mathbb{C}}$. -/
theorem pauliYBasisMat_mul_pauliYMat_mul_conjTranspose :
    pauliYBasisMat * pauliYMat * pauliYBasisMat.conjTranspose = pauliZMat.map Complex.ofReal := by
  calc pauliYBasisMat * pauliYMat * pauliYBasisMat.conjTranspose
      = hadamardMat * (phaseGateConjMat * pauliYMat * phaseGateConjMat.conjTranspose) *
          hadamardMat := by
        rw [pauliYBasisMat_def, Matrix.conjTranspose_mul, hadamardMat_isHermitian.eq]
        simp only [Matrix.mul_assoc]
    _ = hadamardMat * pauliXMat.map Complex.ofReal * hadamardMat := by
        rw [phaseGateConjMat_mul_pauliYMat_mul_conjTranspose]
    _ = pauliZMat.map Complex.ofReal := hadamardMat_mul_pauliXMat_mul_hadamardMat

private lemma hadamardMat_mul_pauliXMat_mul_conjTranspose :
    hadamardMat * pauliXMat.map Complex.ofReal * hadamardMat.conjTranspose =
      pauliZMat.map Complex.ofReal := by
  rw [hadamardMat_isHermitian.eq, hadamardMat_mul_pauliXMat_mul_hadamardMat]

/-- The three single-qubit Pauli-basis measurement matrices indexed by `Fin 3` (`0` for $X$-basis
`hadamardMat`, `1` for $Y$-basis `pauliYBasisMat`, `2` for $Z$-basis `1`). -/
noncomputable def pauliBasisMat : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => hadamardMat | 1 => pauliYBasisMat | 2 => 1

@[simp, grind =] lemma pauliBasisMat_zero : pauliBasisMat 0 = hadamardMat := rfl
@[simp, grind =] lemma pauliBasisMat_one : pauliBasisMat 1 = pauliYBasisMat := rfl
@[simp, grind =] lemma pauliBasisMat_two : pauliBasisMat 2 = 1 := rfl

/-- Every Pauli-basis change-of-basis matrix `pauliBasisMat a` belongs to $\mathrm{U}(2)$. -/
theorem pauliBasisMat_mem_unitaryGroup (a : Fin 3) :
    pauliBasisMat a ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  fin_cases a
  · exact hadamardMat_mem_unitaryGroup
  · exact pauliYBasisMat_mem_unitaryGroup
  · exact OneMemClass.one_mem _

/-- Bundled single-qubit Pauli-basis change-of-basis unitaries in
`Matrix.unitaryGroup (Fin 2) ℂ`. -/
noncomputable def pauliBasisUnitary (a : Fin 3) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨pauliBasisMat a, pauliBasisMat_mem_unitaryGroup a⟩

@[simp, grind =] lemma coe_pauliBasisUnitary (a : Fin 3) :
    (pauliBasisUnitary a).1 = pauliBasisMat a := rfl

/-- The $n$-qubit tensor-product unitary $\bigotimes_{i=0}^{n-1} U_{\mathrm{axes}(i)}$ for a local
Pauli-basis measurement setting `axes : Fin n → Fin 3`. -/
noncomputable def pauliStringUnitary (axes : Fin n → Fin 3) :
    QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  prodLocalUnitary (fun i ↦ pauliBasisUnitary (axes i))

lemma pauliStringUnitary_def (axes : Fin n → Fin 3) :
    pauliStringUnitary axes = prodLocalUnitary (fun i ↦ pauliBasisUnitary (axes i)) := rfl

/-- Applying any $n$-site Pauli-basis measurement unitary `pauliStringUnitary axes` to an MPS state
yields an MPS state of the exact same shape `(n, fun _ ↦ 2, r)`. -/
theorem mpsQuantumState_applyPauliBasis (axes : Fin n → Fin 3)
    (T : TensorTrain.TTDecomposition n (fun _ ↦ 2) r ℂ)
    [NeZero (r 0)] [NeZero (r (Fin.last n))] :
    mpsQuantumState (applyLocalMatrices (fun i ↦ pauliBasisMat (axes i)) T) =
      pauliStringUnitary axes (mpsQuantumState T) :=
  mpsQuantumState_applyLocalUnitary (fun i ↦ pauliBasisUnitary (axes i)) T

end LocalProductUnitaries

end Papers.arxiv_2505_06419
