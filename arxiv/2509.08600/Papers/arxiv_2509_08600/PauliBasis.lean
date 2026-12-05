module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tsirulev, "Computation of
   operator exponentials using the Dunford-Cauchy integral", arXiv:2509.08600 (v1),
   https://arxiv.org/abs/2509.08600v1, DOI: https://doi.org/10.1134/S1063779625700078. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Multi-Qubit Pauli Basis, Unitary Lie Algebras, and Anticommuting Exponentials

This module formalizes Section 2 of Alexander Tsirulev, *Computation of
operator exponentials using the Dunford-Cauchy integral* (`arXiv:2509.08600v1`), using
canonical `QuantumInformation` and `Mathlib` carriers under standard Lean axioms.

## Main declarations

- Hilbert-space dimensions, unitary time evolution, and Gibbs density states:
  `qubitHilbertDim`, `finrank_qubitSpace`, `finrank_qubitEnd`, `finrank_qubitMatrix`,
  `unitaryDynamicsMat`, `unitaryDynamicsMat_mem_unitaryGroup`,
  `exp_neg_I_smul_mem_unitaryGroup`, `gibbsPartitionFn`, `gibbsState`,
  `gibbsPartitionFn_re_pos`, `gibbsState_posDef`, `gibbsState_trace`.
- Multi-qubit Pauli strings, composition, phase factors, and `\ref{tr-sigma}`:
  `PauliDigit`, `PauliKey`, `pauliKeyEquivFin`, `pauliSingleMat`, `pauliOp`, `pauliOpUnitary`,
  `pauliComposeDigit`, `pauliCompose`, `pauliPhaseCoeff`, `trace_pauliOp_zero`,
  `trace_pauliOp_ne_zero`, `pauliOp_mul_self`, `pauliOp_mul`, `trace_pauliOp_mul`,
  `pauliOp_commute_or_anticommute`.
- Operator basis and real Lie algebras $\mathfrak{u}(N)$ and $\mathfrak{su}(N)$:
  `pauliBasis`, `pauliCoeff`, `eq_sum_pauliCoeff`, `pauliCoeff_im_eq_zero_of_isHermitian`,
  `existsUnique_traceless_pauli_expansion`, `unitaryLieAlgebra`, `specialUnitaryLieAlgebra`,
  `skewPauliOp`, `pauliLieStructureConst`, `lie_skewPauliOp`, `unitaryLieAlgebraBasis`,
  `specialUnitaryLieAlgebraBasis`.
- Sparse Hamiltonians (`\ref{H-sigma}`), Pauli closure, and uniform superposition
  $\hat{\rho}_s$: `pauliHamiltonian`, `pauliHamiltonian_isHermitian`,
  `pauliHamiltonian_trace_eq_zero`, `exp_sub_trace_smul_one`, `IsPauliComposeClosed`,
  `pauliComposeClosure`, `pauliSpanLieSubalgebra`, `uniformSuperpositionKeys`,
  `uniformSuperpositionMat`, `uniformSuperpositionOp`, `uniformSuperpositionMat_eq_sum_ketbra`,
  `uniformSuperpositionOp_apply`, `uniformSuperpositionMat_eq_sum_pauliOp`,
  `card_uniformSuperpositionKeys`.
- Exact matrix exponentials of local and pairwise anticommuting Hamiltonians (`\ref{AntiComm}`):
  `pauliCoeffNorm`, `exp_pauliOp`, `pauliHamiltonian_sq_of_pairwise_anticomm`,
  `exp_of_sq_smul_one`, `exp_pauliHamiltonian_of_pairwise_anticomm`,
  `exp_pauliHamiltonian_of_pairwise_anticomm_unitary`.

## Source correspondence

- `DC-integral.tex` (`\label{Sec2}`, `arXiv:2509.08600v1`).
-/

@[expose] public section

namespace Papers.arxiv_2509_08600

open scoped Matrix ComplexOrder InnerProductSpace
open QuantumInformation

/-! ### 1. Hilbert Space Dimensions, Unitary Dynamics, and Gibbs States -/

section HilbertSpaceAndGibbs

/-- The Hilbert-space dimension $N = 2^n$ of an $n$-qubit quantum system. -/
def qubitHilbertDim (n : ℕ) : ℕ := 2 ^ n

lemma qubitHilbertDim_def (n : ℕ) : qubitHilbertDim n = 2 ^ n := rfl

private lemma qubitHilbertDim_cast_ne_zero (n : ℕ) : (qubitHilbertDim n : ℂ) ≠ 0 := by
  rw [qubitHilbertDim_def]; positivity

/-- The complex dimension of the $n$-qubit state space equals $2^n$. -/
theorem finrank_qubitSpace (n : ℕ) :
    Module.finrank ℂ (QubitSpace n) = qubitHilbertDim n := by
  have h : Module.finrank ℂ (EuclideanSpace ℂ (Fin n → Bool)) = qubitHilbertDim n := by
    rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      qubitHilbertDim_def]
  exact h

/-- The complex dimension of the operator algebra $L(\mathcal{H}_n)$ equals $(2^n)^2$. -/
theorem finrank_qubitEnd (n : ℕ) :
    Module.finrank ℂ (QubitSpace n →ₗ[ℂ] QubitSpace n) = qubitHilbertDim n ^ 2 := by
  let b := (EuclideanSpace.basisFun (Fin n → Bool) ℂ).toBasis
  have e := LinearMap.toMatrix b b
  rw [e.finrank_eq, Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, sq, qubitHilbertDim_def]

/-- The complex dimension of the $n$-qubit matrix algebra equals $(2^n)^2$. -/
theorem finrank_qubitMatrix (n : ℕ) :
    Module.finrank ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = qubitHilbertDim n ^ 2 := by
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, sq, qubitHilbertDim_def]

/-- The time-evolution matrix $\mathrm{e}^{-i t \hat{H}}$ for a Hamiltonian $H$ and real
time $t$. -/
noncomputable def unitaryDynamicsMat {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (t : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)

lemma unitaryDynamicsMat_def {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (t : ℝ) :
    unitaryDynamicsMat H t = NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) := rfl

lemma neg_I_mul_real_smul_mem_skewAdjoint {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (t : ℝ) :
    -(Complex.I * (t : ℂ)) • H ∈ skewAdjoint (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  ext a b; simp [Complex.conj_ofReal]

/-- For any Hermitian Hamiltonian $H$ and real time $t$, $\mathrm{e}^{-i t \hat{H}} \in U(2^n)$.
-/
theorem unitaryDynamicsMat_mem_unitaryGroup {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (t : ℝ) :
    unitaryDynamicsMat H t ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  open scoped Matrix.Norms.L2Operator in
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (neg_I_mul_real_smul_mem_skewAdjoint hH t)

/-- At $\beta = i$, any Hermitian Hamiltonian $H$ generates $\mathrm{e}^{-i\hat{H}} \in U(2^n)$.
-/
theorem exp_neg_I_smul_mem_unitaryGroup {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) :
    NormedSpace.exp (-Complex.I • H) ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  simpa [unitaryDynamicsMat_def] using unitaryDynamicsMat_mem_unitaryGroup hH 1

/-- The partition function $\mathcal{Z} = \mathrm{tr}\,\mathrm{e}^{-\beta \hat{H}}$. -/
noncomputable def gibbsPartitionFn {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (β : ℂ) : ℂ :=
  (NormedSpace.exp ((-β) • H)).trace

/-- The Gibbs density matrix $\hat{\rho} = \mathrm{e}^{-\beta \hat{H}} / \mathcal{Z}$. -/
noncomputable def gibbsState {n : ℕ}
    (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (β : ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (gibbsPartitionFn H β)⁻¹ • NormedSpace.exp ((-β) • H)

/-- For Hermitian $H$ and real $\beta$, $\mathrm{e}^{-\beta H}$ is Hermitian. -/
theorem exp_neg_real_smul_isHermitian {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (NormedSpace.exp ((-(β : ℂ)) • H)).IsHermitian := by
  apply Matrix.IsHermitian.exp
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH.eq]
  simp [Complex.conj_ofReal]

/-- For Hermitian $H$ and real $\beta$, $\mathrm{e}^{-\beta H}$ is positive definite. -/
theorem exp_neg_real_smul_posDef {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (NormedSpace.exp ((-(β : ℂ)) • H)).PosDef := by
  let E := NormedSpace.exp ((-(β / 2 : ℝ) : ℂ) • H)
  have hE_herm : E.IsHermitian := exp_neg_real_smul_isHermitian hH (β / 2)
  have hE_inj : Function.Injective E.vecMul :=
    Matrix.vecMul_injective_iff_isUnit.mpr (Matrix.isUnit_exp _)
  have hE_mul : E * Eᴴ = NormedSpace.exp ((-(β : ℂ)) • H) := by
    rw [hE_herm.eq, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    congr 2; push_cast; ring
  rw [← hE_mul]
  exact Matrix.PosDef.mul_conjTranspose_self E hE_inj

/-- For Hermitian $H$ and real $\beta$, $\mathcal{Z}$ has positive real part and zero
imaginary part. -/
theorem gibbsPartitionFn_re_pos_and_im_zero {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < (gibbsPartitionFn H (β : ℂ)).re ∧ (gibbsPartitionFn H (β : ℂ)).im = 0 := by
  have hpos := (exp_neg_real_smul_posDef hH β).trace_pos
  rw [Complex.lt_def] at hpos
  exact ⟨hpos.1, hpos.2.symm⟩

/-- Positivity of the real part of $\mathcal{Z} = \mathrm{tr}\,\mathrm{e}^{-\beta H}$ for
Hermitian $H$ and real $\beta$. -/
theorem gibbsPartitionFn_re_pos {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < (gibbsPartitionFn H (β : ℂ)).re :=
  (gibbsPartitionFn_re_pos_and_im_zero hH β).1

/-- Nonvanishing of the partition function $\mathcal{Z}$ for Hermitian $H$ and real $\beta$. -/
theorem gibbsPartitionFn_ne_zero {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (β : ℝ) :
    gibbsPartitionFn H (β : ℂ) ≠ 0 := by
  intro h0
  have hre := gibbsPartitionFn_re_pos hH β
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- For Hermitian $H$ and real $\beta$, the Gibbs state $\hat{\rho}$ is positive definite. -/
theorem gibbsState_posDef {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (gibbsState H (β : ℂ)).PosDef := by
  have hZ : gibbsPartitionFn H (β : ℂ) = ((gibbsPartitionFn H (β : ℂ)).re : ℂ) :=
    Complex.ext rfl (gibbsPartitionFn_re_pos_and_im_zero hH β).2
  have hinv : (0 : ℂ) < (gibbsPartitionFn H (β : ℂ))⁻¹ := by
    rw [hZ, ← Complex.ofReal_inv, Complex.zero_lt_real]
    exact inv_pos.mpr (gibbsPartitionFn_re_pos hH β)
  exact (exp_neg_real_smul_posDef hH β).smul hinv

/-- For Hermitian $H$ and real $\beta$, the Gibbs state $\hat{\rho}$ is Hermitian. -/
theorem gibbsState_isHermitian {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (gibbsState H (β : ℂ)).IsHermitian :=
  (gibbsState_posDef hH β).isHermitian

/-- For Hermitian $H$ and real $\beta$, the Gibbs state $\hat{\rho}$ has trace $1$. -/
theorem gibbsState_trace {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (gibbsState H (β : ℂ)).trace = 1 := by
  rw [gibbsState, Matrix.trace_smul, smul_eq_mul, ← gibbsPartitionFn,
    inv_mul_cancel₀ (gibbsPartitionFn_ne_zero hH β)]

end HilbertSpaceAndGibbs

/-! ### 2. Multi-Qubit Pauli Strings, Composition, and Trace/Algebra Relations -/

section PauliOperators

/-- Single-qubit Pauli label in `{0, 1, 2, 3}` corresponding to `I, X, Y, Z`. -/
abbrev PauliDigit : Type := Fin 4

/-- An $n$-qubit Pauli string $K = k_1 \dots k_n \in \{0, 1, 2, 3\}^n$. -/
abbrev PauliKey (n : ℕ) : Type := Fin n → PauliDigit

/-- Pauli-$X$ bit of a single-qubit label (`1` for `X` or `Y`). -/
def pauliDigitX (d : PauliDigit) : Bool :=
  match d with | 0 => false | 1 => true | 2 => true | 3 => false

/-- Pauli-$Z$ bit of a single-qubit label (`1` for `Y` or `Z`). -/
def pauliDigitZ (d : PauliDigit) : Bool :=
  match d with | 0 => false | 1 => false | 2 => true | 3 => true

/-- Recover a single-qubit Pauli label from its `(x, z)` Boolean coordinates. -/
def pauliDigitOfBools (x z : Bool) : PauliDigit :=
  match x, z with | false, false => 0 | true, false => 1 | true, true => 2 | false, true => 3

@[simp]
lemma pauliDigitOfBools_pauliDigitX_pauliDigitZ (d : PauliDigit) :
    pauliDigitOfBools (pauliDigitX d) (pauliDigitZ d) = d := by fin_cases d <;> rfl

@[simp]
lemma pauliDigitX_pauliDigitOfBools (x z : Bool) :
    pauliDigitX (pauliDigitOfBools x z) = x := by cases x <;> cases z <;> rfl

@[simp]
lemma pauliDigitZ_pauliDigitOfBools (x z : Bool) :
    pauliDigitZ (pauliDigitOfBools x z) = z := by cases x <;> cases z <;> rfl

/-- The $X$-bit vector associated with an $n$-qubit Pauli string $K$. -/
def pauliKeyX {n : ℕ} (K : PauliKey n) (i : Fin n) : Bool := pauliDigitX (K i)

/-- The $Z$-bit vector associated with an $n$-qubit Pauli string $K$. -/
def pauliKeyZ {n : ℕ} (K : PauliKey n) (i : Fin n) : Bool := pauliDigitZ (K i)

@[simp] lemma pauliKeyX_zero {n : ℕ} : pauliKeyX (0 : PauliKey n) = fun _ ↦ false := rfl
@[simp] lemma pauliKeyZ_zero {n : ℕ} : pauliKeyZ (0 : PauliKey n) = fun _ ↦ false := rfl

/-- Bijection between $n$-qubit Pauli strings and their base-4 decimal indices in
$\{0, \dots, 4^n - 1\}$ ($4^n = N^2$), mapping `0` to `0`. -/
def pauliKeyEquivFin : ∀ n : ℕ, PauliKey n ≃ Fin (4 ^ n)
  | 0 =>
    { toFun := fun _ ↦ 0
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun K ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun k ↦ Fin.ext (by omega) }
  | n + 1 =>
    let eHead : PauliKey (n + 1) ≃ PauliDigit × PauliKey n :=
      { toFun := fun K ↦ (K 0, Fin.tail K)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun K ↦ Fin.cons_self_tail K
        right_inv := fun _ ↦ Prod.ext (by simp) (by simp) }
    (eHead.trans (Equiv.prodCongr (Equiv.refl PauliDigit) (pauliKeyEquivFin n))).trans
      (finProdFinEquiv.trans (Fin.castOrderIso (by ring)).toEquiv)

@[simp]
lemma pauliKeyEquivFin_zero : ∀ n : ℕ, pauliKeyEquivFin n 0 = 0
  | 0 => rfl
  | n + 1 => Fin.ext (by
      have htail : Fin.tail (0 : PauliKey (n + 1)) = 0 := rfl
      simp [pauliKeyEquivFin, finProdFinEquiv, htail, pauliKeyEquivFin_zero n])

lemma pauliKeyEquivFin_ne_zero_iff {n : ℕ} (K : PauliKey n) :
    pauliKeyEquivFin n K ≠ 0 ↔ K ≠ 0 := by
  rw [ne_eq, ne_eq, ← pauliKeyEquivFin_zero n, (pauliKeyEquivFin n).apply_eq_iff_eq]

/-- Single-qubit Pauli matrix $\hat{\sigma}_k$ ($k \in \{0, 1, 2, 3\}$) on $\mathbb{C}^2$. -/
noncomputable def pauliSingleMat (d : PauliDigit) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliBitMat (pauliDigitX d) (pauliDigitZ d)

@[simp] lemma pauliSingleMat_zero : pauliSingleMat 0 = 1 := rfl
@[simp] lemma pauliSingleMat_one : pauliSingleMat 1 = pauliXMatC := rfl
@[simp] lemma pauliSingleMat_two : pauliSingleMat 2 = pauliYMat := rfl
@[simp] lemma pauliSingleMat_three : pauliSingleMat 3 = pauliZMatC := rfl

lemma pauliSingleMat_trace (d : PauliDigit) :
    (pauliSingleMat d).trace = if d = 0 then 2 else 0 := by
  fin_cases d <;> simp [Matrix.trace, Fin.sum_univ_two]

/-- The $n$-qubit Pauli operator $\hat{\sigma}_K = \hat{\sigma}_{k_1} \otimes \dots \otimes
\hat{\sigma}_{k_n}$, realized via `QuantumInformation.pauliNMat`. -/
noncomputable def pauliOp {n : ℕ} (K : PauliKey n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliNMat 0 (pauliKeyX K) (pauliKeyZ K)

/-- The $n$-qubit Pauli operator $\hat{\sigma}_K$ in $U(2^n)$. -/
noncomputable def pauliOpUnitary {n : ℕ} (K : PauliKey n) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (pauliKeyX K) (pauliKeyZ K)

lemma pauliOp_def {n : ℕ} (K : PauliKey n) :
    pauliOp K = pauliNMat 0 (pauliKeyX K) (pauliKeyZ K) := rfl

@[simp]
lemma coe_pauliOpUnitary {n : ℕ} (K : PauliKey n) :
    (pauliOpUnitary K : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliOp K := rfl

lemma pauliOp_entry {n : ℕ} (K : PauliKey n) (a b : Fin n → Bool) :
    pauliOp K a b =
      ∏ i : Fin n, pauliSingleMat (K i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) := by
  rw [pauliOp_def, pauliNMat_def, pauliPhase_zero, one_mul]; rfl

@[simp]
lemma pauliOp_zero {n : ℕ} : pauliOp (0 : PauliKey n) = 1 := by
  rw [pauliOp_def, pauliKeyX_zero, pauliKeyZ_zero, pauliNMat_zero_false_false]

/-- Every $n$-qubit Pauli operator $\hat{\sigma}_K$ is Hermitian. -/
theorem pauliOp_isHermitian {n : ℕ} (K : PauliKey n) : (pauliOp K).IsHermitian := by
  rw [Matrix.IsHermitian, pauliOp_def, pauliNMat_conjTranspose, neg_zero]

/-- Every $n$-qubit Pauli operator $\hat{\sigma}_K$ is unitary. -/
theorem pauliOp_mem_unitaryGroup {n : ℕ} (K : PauliKey n) :
    pauliOp K ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNMat_mem_unitaryGroup 0 (pauliKeyX K) (pauliKeyZ K)

lemma pauliOp_injective {n : ℕ} : Function.Injective (pauliOp (n := n)) := by
  intro K L hKL
  have h := @pauliNUnitary_injective n (0, pauliKeyX K, pauliKeyZ K)
    (0, pauliKeyX L, pauliKeyZ L) (Subtype.ext hKL)
  funext i
  have hx := congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1 i
  have hz := congrFun (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2 i
  simpa [pauliKeyX, pauliKeyZ] using congrArg₂ pauliDigitOfBools hx hz

/-- Componentwise composition of single-qubit Pauli labels (`0 * x = x`, `x * x = 0`,
`1 * 2 = 3`, `2 * 3 = 1`, `3 * 1 = 2`). -/
def pauliComposeDigit (a b : PauliDigit) : PauliDigit :=
  pauliDigitOfBools (xor (pauliDigitX a) (pauliDigitX b)) (xor (pauliDigitZ a) (pauliDigitZ b))

@[simp] lemma pauliComposeDigit_zero_left (a : PauliDigit) : pauliComposeDigit 0 a = a := by
  fin_cases a <;> rfl

@[simp] lemma pauliComposeDigit_zero_right (a : PauliDigit) : pauliComposeDigit a 0 = a := by
  fin_cases a <;> rfl

@[simp] lemma pauliComposeDigit_self (a : PauliDigit) : pauliComposeDigit a a = 0 := by
  fin_cases a <;> rfl

lemma pauliComposeDigit_comm (a b : PauliDigit) :
    pauliComposeDigit a b = pauliComposeDigit b a := by fin_cases a <;> fin_cases b <;> rfl

lemma pauliComposeDigit_assoc (a b c : PauliDigit) :
    pauliComposeDigit (pauliComposeDigit a b) c =
      pauliComposeDigit a (pauliComposeDigit b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- Composition $K * L$ of $n$-qubit Pauli strings. -/
def pauliCompose {n : ℕ} (K L : PauliKey n) : PauliKey n :=
  fun i ↦ pauliComposeDigit (K i) (L i)

@[simp] lemma pauliCompose_apply {n : ℕ} (K L : PauliKey n) (i : Fin n) :
    pauliCompose K L i = pauliComposeDigit (K i) (L i) := rfl

@[simp] lemma pauliCompose_zero_left {n : ℕ} (K : PauliKey n) : pauliCompose 0 K = K :=
  funext fun i ↦ pauliComposeDigit_zero_left (K i)

@[simp] lemma pauliCompose_zero_right {n : ℕ} (K : PauliKey n) : pauliCompose K 0 = K :=
  funext fun i ↦ pauliComposeDigit_zero_right (K i)

@[simp] lemma pauliCompose_self {n : ℕ} (K : PauliKey n) : pauliCompose K K = 0 :=
  funext fun i ↦ pauliComposeDigit_self (K i)

lemma pauliCompose_comm {n : ℕ} (K L : PauliKey n) : pauliCompose K L = pauliCompose L K :=
  funext fun i ↦ pauliComposeDigit_comm (K i) (L i)

lemma pauliCompose_assoc {n : ℕ} (K L M : PauliKey n) :
    pauliCompose (pauliCompose K L) M = pauliCompose K (pauliCompose L M) :=
  funext fun i ↦ pauliComposeDigit_assoc (K i) (L i) (M i)

lemma pauliCompose_eq_zero_iff {n : ℕ} (K L : PauliKey n) :
    pauliCompose K L = 0 ↔ K = L := by
  have hdigit : ∀ a b : PauliDigit, pauliComposeDigit a b = 0 → a = b := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  exact ⟨fun h ↦ funext fun i ↦ hdigit (K i) (L i) (congrFun h i),
    fun h ↦ h ▸ pauliCompose_self K⟩

@[simp]
lemma pauliKeyX_pauliCompose {n : ℕ} (K L : PauliKey n) (i : Fin n) :
    pauliKeyX (pauliCompose K L) i = xor (pauliKeyX K i) (pauliKeyX L i) := by
  simp [pauliKeyX, pauliComposeDigit]

@[simp]
lemma pauliKeyZ_pauliCompose {n : ℕ} (K L : PauliKey n) (i : Fin n) :
    pauliKeyZ (pauliCompose K L) i = xor (pauliKeyZ K i) (pauliKeyZ L i) := by
  simp [pauliKeyZ, pauliComposeDigit]

/-- The $\mathbb{Z}/4\mathbb{Z}$-valued phase exponent for $\hat{\sigma}_K \hat{\sigma}_L$. -/
def pauliMulPhaseKey {n : ℕ} (K L : PauliKey n) : ZMod 4 :=
  ∑ i : Fin n, pauliMulPhase (pauliKeyX K i) (pauliKeyZ K i) (pauliKeyX L i) (pauliKeyZ L i)

/-- The phase coefficient $S(K, L) \in \{\pm 1, \pm i\}$ satisfying
$\hat{\sigma}_K \hat{\sigma}_L = S(K, L)\,\hat{\sigma}_{K * L}$. -/
noncomputable def pauliPhaseCoeff {n : ℕ} (K L : PauliKey n) : ℂ :=
  pauliPhase (pauliMulPhaseKey K L)

lemma pauliPhaseCoeff_def {n : ℕ} (K L : PauliKey n) :
    pauliPhaseCoeff K L = pauliPhase (pauliMulPhaseKey K L) := rfl

/-- Every phase coefficient $S(K, L)$ belongs to $\{1, -1, i, -i\}$. -/
theorem pauliPhaseCoeff_mem {n : ℕ} (K L : PauliKey n) :
    pauliPhaseCoeff K L ∈ ({(1 : ℂ), -1, Complex.I, -Complex.I} : Set ℂ) := by
  rw [pauliPhaseCoeff_def]
  have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hk (pauliMulPhaseKey K L) with h | h | h | h <;> rw [h] <;> simp

lemma pauliPhaseCoeff_ne_zero {n : ℕ} (K L : PauliKey n) : pauliPhaseCoeff K L ≠ 0 :=
  pauliPhase_ne_zero _

@[simp] lemma pauliPhaseCoeff_zero_left {n : ℕ} (K : PauliKey n) : pauliPhaseCoeff 0 K = 1 := by
  simp [pauliPhaseCoeff_def, pauliMulPhaseKey]

@[simp] lemma pauliPhaseCoeff_zero_right {n : ℕ} (K : PauliKey n) : pauliPhaseCoeff K 0 = 1 := by
  simp [pauliPhaseCoeff_def, pauliMulPhaseKey]

@[simp] lemma pauliPhaseCoeff_self {n : ℕ} (K : PauliKey n) : pauliPhaseCoeff K K = 1 := by
  simp [pauliPhaseCoeff_def, pauliMulPhaseKey]

private lemma pauliNMat_eq_pauliPhase_smul {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNMat k x z = pauliPhase k • pauliNMat 0 x z := by
  ext a b
  rw [pauliNMat_def, Matrix.smul_apply, smul_eq_mul, pauliNMat_def, pauliPhase_zero, one_mul]

/-- The Pauli product formula $\hat{\sigma}_K \hat{\sigma}_L = S(K, L)\,\hat{\sigma}_{K * L}$. -/
theorem pauliOp_mul {n : ℕ} (K L : PauliKey n) :
    pauliOp K * pauliOp L = pauliPhaseCoeff K L • pauliOp (pauliCompose K L) := by
  rw [pauliOp_def, pauliOp_def, pauliNMat_mul, zero_add, zero_add, pauliNMat_eq_pauliPhase_smul]
  congr 2 <;> funext i <;> simp

/-- Squaring any Pauli operator yields the identity:
$\hat{\sigma}_K \hat{\sigma}_K = \hat{\sigma}_0$. -/
@[simp]
theorem pauliOp_mul_self {n : ℕ} (K : PauliKey n) : pauliOp K * pauliOp K = pauliOp 0 := by
  rw [pauliOp_mul, pauliPhaseCoeff_self, one_smul, pauliCompose_self]

/-- Squaring any Pauli operator yields the identity: $\hat{\sigma}_K^2 = \hat{\sigma}_0$. -/
theorem pauliOp_sq {n : ℕ} (K : PauliKey n) : pauliOp K ^ 2 = pauliOp 0 := by
  rw [sq, pauliOp_mul_self]

lemma trace_pauliOp_eq_prod {n : ℕ} (K : PauliKey n) :
    (pauliOp K).trace = ∏ i : Fin n, (pauliSingleMat (K i)).trace := by
  simp_rw [Matrix.trace, Matrix.diag, pauliOp_entry]
  rw [← Fintype.prod_sum fun (i : Fin n) (b : Bool) ↦
    pauliSingleMat (K i) (finTwoEquiv.symm b) (finTwoEquiv.symm b)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_equiv finTwoEquiv.symm
    (fun b ↦ pauliSingleMat (K i) (finTwoEquiv.symm b) (finTwoEquiv.symm b))
    (fun b' ↦ pauliSingleMat (K i) b' b') (fun _ ↦ rfl)]

/-- Trace of the identity Pauli operator: $\mathrm{tr}\,\hat{\sigma}_0 = 2^n$. -/
theorem trace_pauliOp_zero (n : ℕ) :
    (pauliOp (0 : PauliKey n)).trace = (qubitHilbertDim n : ℂ) := by
  rw [pauliOp_zero, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    qubitHilbertDim_def]

/-- Trace of any non-identity Pauli operator vanishes: $\mathrm{tr}\,\hat{\sigma}_K = 0$. -/
theorem trace_pauliOp_ne_zero {n : ℕ} {K : PauliKey n} (hK : K ≠ 0) :
    (pauliOp K).trace = 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, K i ≠ 0 := by
    by_contra h; push Not at h; exact hK (funext h)
  rw [trace_pauliOp_eq_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [pauliSingleMat_trace, ite_eq_right_iff]
  exact fun h ↦ absurd h hi

/-- Trace formula $\mathrm{tr}\,\hat{\sigma}_K = N \delta_{K, 0}$. -/
theorem trace_pauliOp {n : ℕ} (K : PauliKey n) :
    (pauliOp K).trace = if K = 0 then (qubitHilbertDim n : ℂ) else 0 := by
  split_ifs with h
  · subst h; exact trace_pauliOp_zero n
  · exact trace_pauliOp_ne_zero h

/-- Hilbert–Schmidt orthogonality: $\mathrm{tr}(\hat{\sigma}_K \hat{\sigma}_L) = N\,\delta_{K,L}$.
-/
theorem trace_pauliOp_mul {n : ℕ} (K L : PauliKey n) :
    (pauliOp K * pauliOp L).trace = if K = L then (qubitHilbertDim n : ℂ) else 0 := by
  rw [pauliOp_mul, Matrix.trace_smul, smul_eq_mul, trace_pauliOp]
  simp_rw [pauliCompose_eq_zero_iff]
  split_ifs with h
  · subst h; rw [pauliPhaseCoeff_self, one_mul]
  · rw [mul_zero]

/-- Hilbert–Schmidt inner product orthogonality:
$\mathrm{tr}(\hat{\sigma}_K^\dagger \hat{\sigma}_L) = N\,\delta_{K, L}$. -/
theorem trace_conjTranspose_pauliOp_mul {n : ℕ} (K L : PauliKey n) :
    ((pauliOp K)ᴴ * pauliOp L).trace = if K = L then (qubitHilbertDim n : ℂ) else 0 := by
  rw [(pauliOp_isHermitian K).eq, trace_pauliOp_mul]

/-- Number of qubit sites where $K$ and $L$ have distinct non-identity Pauli factors. -/
def pauliAnticommCount {n : ℕ} (K L : PauliKey n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ K i ≠ 0 ∧ L i ≠ 0 ∧ K i ≠ L i).card

private lemma pauliMulPhase_swap (a b : PauliDigit) :
    pauliPhase (pauliMulPhase (pauliDigitX a) (pauliDigitZ a) (pauliDigitX b) (pauliDigitZ b)) =
      (if a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b then (-1 : ℂ) else 1) *
        pauliPhase
          (pauliMulPhase (pauliDigitX b) (pauliDigitZ b) (pauliDigitX a) (pauliDigitZ a)) := by
  fin_cases a <;> fin_cases b <;> simp [pauliDigitX, pauliDigitZ]

/-- Swapping factors multiplies $S(K, L)$ by $(-1)^{c(K, L)}$. -/
theorem pauliPhaseCoeff_swap {n : ℕ} (K L : PauliKey n) :
    pauliPhaseCoeff K L = (-1 : ℂ) ^ pauliAnticommCount K L * pauliPhaseCoeff L K := by
  rw [pauliPhaseCoeff_def, pauliPhaseCoeff_def, pauliMulPhaseKey, pauliMulPhaseKey,
    ← prod_pauliPhase, ← prod_pauliPhase]
  simp_rw [pauliKeyX, pauliKeyZ]
  rw [Finset.prod_congr rfl fun i _ ↦ pauliMulPhase_swap (K i) (L i)]
  rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]
  congr 2

/-- Commutation sign law for $n$-qubit Pauli operators:
$\hat{\sigma}_K \hat{\sigma}_L = (-1)^{c(K, L)} \hat{\sigma}_L \hat{\sigma}_K$. -/
theorem pauliOp_mul_swap {n : ℕ} (K L : PauliKey n) :
    pauliOp K * pauliOp L = (-1 : ℂ) ^ pauliAnticommCount K L • (pauliOp L * pauliOp K) := by
  rw [pauliOp_mul, pauliOp_mul, pauliCompose_comm K L, pauliPhaseCoeff_swap K L, smul_smul]

private lemma pauliOp_mul_ne_zero {n : ℕ} (K L : PauliKey n) : pauliOp K * pauliOp L ≠ 0 := by
  intro h0
  have hsq := congrArg (fun M ↦ Matrix.trace (pauliOp L * (pauliOp K * M))) h0
  simp only [← mul_assoc, pauliOp_mul_self, pauliOp_zero, one_mul, mul_zero,
    Matrix.trace_zero] at hsq
  have htr : ((pauliOp L * pauliOp L).trace) = 0 := by
    simp at hsq
  rw [pauliOp_mul_self, trace_pauliOp_zero] at htr
  exact qubitHilbertDim_cast_ne_zero n htr

/-- Any two $n$-qubit Pauli operators either commute or anticommute. -/
theorem pauliOp_commute_or_anticommute {n : ℕ} (K L : PauliKey n) :
    Commute (pauliOp K) (pauliOp L) ∨ pauliOp K * pauliOp L + pauliOp L * pauliOp K = 0 := by
  rw [Commute, SemiconjBy, pauliOp_mul_swap K L]
  rcases Nat.even_or_odd (pauliAnticommCount K L) with h | h
  · left; rw [h.neg_one_pow, one_smul]
  · right; rw [h.neg_one_pow, neg_one_smul, neg_add_cancel]

/-- Two Pauli operators commute if and only if they differ on an even number of active sites. -/
theorem commute_pauliOp_iff {n : ℕ} (K L : PauliKey n) :
    Commute (pauliOp K) (pauliOp L) ↔ Even (pauliAnticommCount K L) := by
  rw [Commute, SemiconjBy, pauliOp_mul_swap K L]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.neg_one_pow, one_smul]⟩
  by_contra hodd
  rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow, neg_one_smul] at h
  have h2 : (2 : ℂ) • (pauliOp L * pauliOp K) = 0 := by
    rw [two_smul ℂ]; nth_rw 1 [← h]; rw [neg_add_cancel]
  exact pauliOp_mul_ne_zero L K ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- Two Pauli operators anticommute if and only if they differ on an odd number of active sites. -/
theorem anticommute_pauliOp_iff {n : ℕ} (K L : PauliKey n) :
    pauliOp K * pauliOp L + pauliOp L * pauliOp K = 0 ↔ Odd (pauliAnticommCount K L) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [pauliOp_mul_swap K L, h.neg_one_pow, neg_one_smul,
    neg_add_cancel]⟩
  by_contra heven
  have hcomm : pauliOp K * pauliOp L = pauliOp L * pauliOp K :=
    (commute_pauliOp_iff K L).mpr (Nat.not_odd_iff_even.mp heven)
  rw [hcomm, ← two_smul ℂ] at h
  exact pauliOp_mul_ne_zero L K ((smul_eq_zero.mp h).resolve_left two_ne_zero)

end PauliOperators

/-! ### 3. Pauli Basis of $L(\mathcal{H}_n)$ and Real Lie Algebras $\mathfrak{u}(N)$ and
$\mathfrak{su}(N)$ -/

section PauliBasisAndLieAlgebras

/-- Hilbert–Schmidt Pauli coordinate $c_K = \frac{1}{N} \mathrm{tr}(\hat{\sigma}_K A)$. -/
noncomputable def pauliCoeff {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (K : PauliKey n) : ℂ :=
  (qubitHilbertDim n : ℂ)⁻¹ * (pauliOp K * A).trace

lemma pauliCoeff_def {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (K : PauliKey n) :
    pauliCoeff A K = (qubitHilbertDim n : ℂ)⁻¹ * (pauliOp K * A).trace := rfl

/-- The Pauli operators $\{\hat{\sigma}_K\}$ are $\mathbb{C}$-linearly independent. -/
theorem linearIndependent_pauliOp (n : ℕ) :
    LinearIndependent ℂ (pauliOp (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc L
  have hmul := congrArg (fun M ↦ (pauliOp L * M).trace) hc
  simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    Matrix.mul_zero, Matrix.trace_zero, smul_eq_mul, trace_pauliOp_mul] at hmul
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (qubitHilbertDim_cast_ne_zero n)

/-- Every matrix in $M_{2^n}(\mathbb{C})$ expands uniquely in the Pauli basis. -/
noncomputable def pauliBasis (n : ℕ) :
    Module.Basis (PauliKey n) ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pauliOp n) (by
    rw [finrank_qubitMatrix, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      qubitHilbertDim_def, ← pow_mul, mul_comm, pow_mul]
    norm_num)

@[simp]
lemma pauliBasis_apply (n : ℕ) (K : PauliKey n) : pauliBasis n K = pauliOp K := by
  simp [pauliBasis]

/-- Explicit Hilbert–Schmidt expansion $A = \sum_K \frac{1}{N} \mathrm{tr}(\hat{\sigma}_K A)
\hat{\sigma}_K$. -/
theorem eq_sum_pauliCoeff {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    A = ∑ K : PauliKey n, pauliCoeff A K • pauliOp K := by
  have hmem : A ∈ Submodule.span ℂ (Set.range (pauliOp (n := n))) := by
    have hsp := (pauliBasis n).span_eq
    simp only [pauliBasis, coe_basisOfLinearIndependentOfCardEqFinrank] at hsp
    rw [hsp]; trivial
  obtain ⟨c, rfl⟩ : ∃ c : PauliKey n → ℂ, ∑ K : PauliKey n, c K • pauliOp K = A := by
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem; exact hmem
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  congr 1
  simp only [pauliCoeff_def, Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, trace_pauliOp_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [mul_comm (c L), ← mul_assoc, inv_mul_cancel₀ (qubitHilbertDim_cast_ne_zero n), one_mul]

/-- The Pauli coefficients of any Hermitian matrix are real. -/
theorem pauliCoeff_im_eq_zero_of_isHermitian {n : ℕ}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : A.IsHermitian) (K : PauliKey n) :
    (pauliCoeff A K).im = 0 := by
  have htr : star (pauliOp K * A).trace = (pauliOp K * A).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq,
      (pauliOp_isHermitian K).eq, Matrix.trace_mul_comm]
  rw [Complex.star_def, Complex.conj_eq_iff_im] at htr
  have hdim : ((qubitHilbertDim n : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
  simp [pauliCoeff_def, Complex.mul_im, htr, hdim]

lemma pauliCoeff_zero_eq_zero_of_trace_eq_zero {n : ℕ}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (htr : A.trace = 0) :
    pauliCoeff A 0 = 0 := by
  rw [pauliCoeff_def, pauliOp_zero, one_mul, htr, mul_zero]

/-- Every traceless Hermitian matrix expands uniquely with real coefficients over
non-identity Pauli keys. -/
theorem existsUnique_traceless_pauli_expansion {n : ℕ}
    {H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hH : H.IsHermitian) (htr : H.trace = 0) :
    ∃! h : PauliKey n → ℝ, h 0 = 0 ∧ H = ∑ K ∈ Finset.univ.erase 0, (h K : ℂ) • pauliOp K := by
  refine ⟨fun K ↦ (pauliCoeff H K).re, ⟨?_, ?_⟩, ?_⟩
  · dsimp only
    rw [pauliCoeff_zero_eq_zero_of_trace_eq_zero htr, Complex.zero_re]
  · conv_lhs => rw [eq_sum_pauliCoeff H]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : PauliKey n)),
      pauliCoeff_zero_eq_zero_of_trace_eq_zero htr, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    congr 1; dsimp only
    exact Complex.ext rfl
      (by rw [Complex.ofReal_im]; exact pauliCoeff_im_eq_zero_of_isHermitian hH K)
  · rintro h' ⟨h'0, heq⟩
    have hdiff : ∑ K : PauliKey n, ((h' K : ℂ) - pauliCoeff H K) • pauliOp K = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← eq_sum_pauliCoeff H]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : PauliKey n)), h'0,
        Complex.ofReal_zero, zero_smul, zero_add, ← heq, sub_self]
    have hl := Fintype.linearIndependent_iff.mp (linearIndependent_pauliOp n) _ hdiff
    funext K
    simpa using congrArg Complex.re (sub_eq_zero.mp (hl K))

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The real Lie algebra $\mathfrak{u}(N)$ of skew-Hermitian $N \times N$ matrices ($N = 2^n$).
-/
def unitaryLieAlgebra (n : ℕ) :
    LieSubalgebra ℝ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) where
  toSubmodule :=
    { carrier := (skewAdjoint (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Set _)
      zero_mem' := zero_mem _
      add_mem' := add_mem
      smul_mem' := fun r _ hx ↦ skewAdjoint.smul_mem r hx }
  lie_mem' := by
    intro A B hA hB
    rw [SetLike.mem_coe, skewAdjoint.mem_iff] at hA hB ⊢
    change (A * B - B * A)ᴴ = -(A * B - B * A)
    have hA' : Aᴴ = -A := hA
    have hB' : Bᴴ = -B := hB
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA', hB',
      neg_mul_neg, neg_mul_neg, neg_sub]

lemma mem_unitaryLieAlgebra_iff {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    A ∈ unitaryLieAlgebra n ↔ A ∈ skewAdjoint (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Iff.rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The real Lie algebra $\mathfrak{su}(N)$ of traceless skew-Hermitian $N \times N$ matrices. -/
def specialUnitaryLieAlgebra (n : ℕ) :
    LieSubalgebra ℝ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) where
  toSubmodule :=
    { carrier := { A | A ∈ unitaryLieAlgebra n ∧ A.trace = 0 }
      zero_mem' := ⟨zero_mem _, Matrix.trace_zero _ _⟩
      add_mem' := fun ⟨hA1, hA2⟩ ⟨hB1, hB2⟩ ↦
        ⟨add_mem hA1 hB1, by rw [Matrix.trace_add, hA2, hB2, add_zero]⟩
      smul_mem' := fun r _ ⟨hA1, hA2⟩ ↦
        ⟨(unitaryLieAlgebra n).smul_mem r hA1, by rw [Matrix.trace_smul, hA2, smul_zero]⟩ }
  lie_mem' := fun {A B} ⟨hA, _⟩ ⟨hB, _⟩ ↦
    ⟨(unitaryLieAlgebra n).lie_mem hA hB, LieAlgebra.matrix_trace_commutator_zero _ _ A B⟩

lemma mem_specialUnitaryLieAlgebra_iff {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    A ∈ specialUnitaryLieAlgebra n ↔
      A ∈ unitaryLieAlgebra n ∧ A ∈ LieAlgebra.SpecialLinear.sl (Fin n → Bool) ℂ :=
  Iff.rfl

/-- The anti-Hermitian generator $i\hat{\sigma}_K \in \mathfrak{u}(N)$. -/
noncomputable def skewPauliOp {n : ℕ} (K : PauliKey n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Complex.I • pauliOp K

lemma skewPauliOp_def {n : ℕ} (K : PauliKey n) : skewPauliOp K = Complex.I • pauliOp K := rfl

lemma skewPauliOp_mem_unitaryLieAlgebra {n : ℕ} (K : PauliKey n) :
    skewPauliOp K ∈ unitaryLieAlgebra n :=
  IsSelfAdjoint.smul_mem_skewAdjoint (by simp [skewAdjoint.mem_iff]) (pauliOp_isHermitian K)

lemma skewPauliOp_mem_specialUnitaryLieAlgebra {n : ℕ} {K : PauliKey n} (hK : K ≠ 0) :
    skewPauliOp K ∈ specialUnitaryLieAlgebra n := by
  refine ⟨skewPauliOp_mem_unitaryLieAlgebra K, ?_⟩
  rw [skewPauliOp_def, Matrix.trace_smul, smul_eq_mul, trace_pauliOp_ne_zero hK, mul_zero]

/-- Real structure constant $C_{KL} = i S(K, L) - i S(L, K)$ for $[i\hat{\sigma}_K,
i\hat{\sigma}_L]$. -/
noncomputable def pauliLieStructureConst {n : ℕ} (K L : PauliKey n) : ℝ :=
  (Complex.I * pauliPhaseCoeff K L - Complex.I * pauliPhaseCoeff L K).re

/-- The structure constant expression $i S(K, L) - i S(L, K)$ is real. -/
theorem pauliLieStructureConst_im_eq_zero {n : ℕ} (K L : PauliKey n) :
    (Complex.I * pauliPhaseCoeff K L - Complex.I * pauliPhaseCoeff L K).im = 0 := by
  rw [pauliPhaseCoeff_swap K L]
  rcases Nat.even_or_odd (pauliAnticommCount K L) with he | ho
  · rw [he.neg_one_pow, one_mul, sub_self, Complex.zero_im]
  · rw [ho.neg_one_pow, neg_one_mul]
    have hconj : star (pauliPhaseCoeff L K) = -pauliPhaseCoeff L K := by
      have h1 : (pauliOp L * pauliOp K)ᴴ = -(pauliOp L * pauliOp K) := by
        rw [Matrix.conjTranspose_mul, (pauliOp_isHermitian K).eq, (pauliOp_isHermitian L).eq]
        exact eq_neg_of_add_eq_zero_left ((anticommute_pauliOp_iff K L).mpr ho)
      rw [pauliOp_mul, Matrix.conjTranspose_smul, (pauliOp_isHermitian _).eq] at h1
      have h2 : (star (pauliPhaseCoeff L K) + pauliPhaseCoeff L K) •
          pauliOp (pauliCompose L K) = 0 := by
        rw [add_smul, h1, neg_add_cancel]
      have hne : pauliOp (pauliCompose L K) ≠ 0 := by
        simpa [pauliOp_zero] using pauliOp_mul_ne_zero (pauliCompose L K) 0
      exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h2).resolve_right hne)
    rw [Complex.star_def, Complex.ext_iff] at hconj
    have him : (pauliPhaseCoeff L K).re = 0 := by
      have h2re : (2 : ℝ) * (pauliPhaseCoeff L K).re = 0 := by
        have h := hconj.1; simp only [Complex.conj_re, Complex.neg_re] at h; linarith
      exact (mul_eq_zero.mp h2re).resolve_left two_ne_zero
    have hcoeff : Complex.I * (-pauliPhaseCoeff L K) - Complex.I * pauliPhaseCoeff L K =
        ((-2 * Complex.I) * pauliPhaseCoeff L K) := by ring
    rw [hcoeff, Complex.mul_im, him]; simp

lemma ofReal_pauliLieStructureConst {n : ℕ} (K L : PauliKey n) :
    (pauliLieStructureConst K L : ℂ) =
      Complex.I * pauliPhaseCoeff K L - Complex.I * pauliPhaseCoeff L K :=
  Complex.ext rfl (pauliLieStructureConst_im_eq_zero K L).symm

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Lie bracket of anti-Hermitian Pauli basis elements:
$[i\hat{\sigma}_K, i\hat{\sigma}_L] = C_{KL}\,(i\hat{\sigma}_{K * L})$. -/
theorem lie_skewPauliOp {n : ℕ} (K L : PauliKey n) :
    ⁅skewPauliOp K, skewPauliOp L⁆ =
      pauliLieStructureConst K L • skewPauliOp (pauliCompose K L) := by
  change (Complex.I • pauliOp K) * (Complex.I • pauliOp L) -
      (Complex.I • pauliOp L) * (Complex.I • pauliOp K) =
    (pauliLieStructureConst K L : ℂ) • (Complex.I • pauliOp (pauliCompose K L))
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, Complex.I_mul_I,
    pauliOp_mul, pauliOp_mul, pauliCompose_comm L K, smul_smul, smul_smul, smul_smul,
    ofReal_pauliLieStructureConst, ← sub_smul]
  congr 1
  calc (-1 : ℂ) * pauliPhaseCoeff K L - (-1 : ℂ) * pauliPhaseCoeff L K
      = (Complex.I * Complex.I) * (pauliPhaseCoeff K L - pauliPhaseCoeff L K) := by
        rw [Complex.I_mul_I]; ring
    _ = (Complex.I * pauliPhaseCoeff K L - Complex.I * pauliPhaseCoeff L K) * Complex.I := by
        ring

private lemma eq_sum_skewPauliOp_of_mem_unitaryLieAlgebra {n : ℕ}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : A ∈ unitaryLieAlgebra n) :
    ∃ c : PauliKey n → ℝ,
      A = ∑ K : PauliKey n, c K • skewPauliOp K ∧ (A.trace = 0 → c 0 = 0) := by
  let H := Complex.I • A
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
      show Aᴴ = -A from hA, Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]
  refine ⟨fun K ↦ -(pauliCoeff H K).re, ?_, fun htr ↦ ?_⟩
  · calc A = (-Complex.I) • H := by
          simp only [H, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      _ = (-Complex.I) • ∑ K : PauliKey n, pauliCoeff H K • pauliOp K := by
          rw [← eq_sum_pauliCoeff H]
      _ = ∑ K : PauliKey n, (-(pauliCoeff H K).re) • skewPauliOp K := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun K _ ↦ ?_
          have hcoeff : pauliCoeff H K = ((pauliCoeff H K).re : ℂ) :=
            Complex.ext rfl
              (by rw [Complex.ofReal_im]; exact pauliCoeff_im_eq_zero_of_isHermitian hH K)
          rw [hcoeff, skewPauliOp_def, smul_smul]
          change ((-Complex.I) * ((pauliCoeff H K).re : ℂ)) • pauliOp K =
            ((-(pauliCoeff H K).re : ℝ) : ℂ) • Complex.I • pauliOp K
          rw [smul_smul]; congr 1; push_cast; ring
  · have hHtr : H.trace = 0 := by rw [Matrix.trace_smul, smul_eq_mul, htr, mul_zero]
    dsimp only
    rw [pauliCoeff_zero_eq_zero_of_trace_eq_zero hHtr, Complex.zero_re, neg_zero]

/-- The elements $\{i\hat{\sigma}_K\}$ form a real basis of $\mathfrak{u}(N)$. -/
noncomputable def unitaryLieAlgebraBasis (n : ℕ) :
    Module.Basis (PauliKey n) ℝ (unitaryLieAlgebra n) :=
  Module.Basis.mk
    (v := fun K ↦ ⟨skewPauliOp K, skewPauliOp_mem_unitaryLieAlgebra K⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc K
      have hmat : ∑ L : PauliKey n, ((c L : ℂ) * Complex.I) • pauliOp L = 0 := by
        simpa [skewPauliOp_def, ← smul_assoc, Complex.real_smul] using congrArg Subtype.val hc
      have hl := Fintype.linearIndependent_iff.mp (linearIndependent_pauliOp n) _ hmat K
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hl).resolve_right Complex.I_ne_zero))
    (by
      intro ⟨A, hA⟩ _
      obtain ⟨c, hc, _⟩ := eq_sum_skewPauliOp_of_mem_unitaryLieAlgebra hA
      have hmem : (⟨A, hA⟩ : unitaryLieAlgebra n) =
          ∑ K : PauliKey n, c K •
            (⟨skewPauliOp K, skewPauliOp_mem_unitaryLieAlgebra K⟩ : unitaryLieAlgebra n) :=
        Subtype.ext <| by simpa using hc
      rw [hmem]
      exact Submodule.sum_mem _ fun K _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨K, rfl⟩))

@[simp]
lemma unitaryLieAlgebraBasis_apply (n : ℕ) (K : PauliKey n) :
    (unitaryLieAlgebraBasis n K : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = skewPauliOp K := by
  simp [unitaryLieAlgebraBasis]

/-- The real dimension of $\mathfrak{u}(N)$ equals $N^2 = 4^n$. -/
theorem finrank_unitaryLieAlgebra (n : ℕ) :
    Module.finrank ℝ (unitaryLieAlgebra n) = qubitHilbertDim n ^ 2 := by
  rw [Module.finrank_eq_card_basis (unitaryLieAlgebraBasis n), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, qubitHilbertDim_def, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- The elements $\{i\hat{\sigma}_K\}_{K \ne 0}$ form a real basis of $\mathfrak{su}(N)$. -/
noncomputable def specialUnitaryLieAlgebraBasis (n : ℕ) :
    Module.Basis { K : PauliKey n // K ≠ 0 } ℝ (specialUnitaryLieAlgebra n) :=
  Module.Basis.mk
    (v := fun K ↦ ⟨skewPauliOp K.1, skewPauliOp_mem_specialUnitaryLieAlgebra K.2⟩)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc K
      let c' : PauliKey n → ℝ := fun L ↦ if hL : L = 0 then 0 else c ⟨L, hL⟩
      have hc' : ∑ L : PauliKey n, ((c' L : ℂ) * Complex.I) • pauliOp L = 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : PauliKey n))]
        have h0 : c' 0 = 0 := dite_eq_left_iff.mpr fun h ↦ absurd rfl h
        rw [h0, Complex.ofReal_zero, zero_mul, zero_smul, zero_add]
        have hsum : (∑ x : { K : PauliKey n // K ≠ 0 },
            ((c x : ℂ) * Complex.I) • pauliOp x.1) = 0 := by
          have heq := congrArg Subtype.val hc
          simpa [skewPauliOp_def, ← smul_assoc, Complex.real_smul] using heq
        rw [← hsum]
        symm
        refine Finset.sum_bij (fun (x : { K : PauliKey n // K ≠ 0 }) _ ↦ x.1)
          (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun L hL ↦ ⟨⟨L, (Finset.mem_erase.mp hL).1⟩, Finset.mem_univ _, rfl⟩)
          (fun x _ ↦ by simp [c', x.2])
      have hl := Fintype.linearIndependent_iff.mp (linearIndependent_pauliOp n) _ hc' K.1
      have hre : c' K.1 = 0 :=
        Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hl).resolve_right Complex.I_ne_zero)
      simpa [c', K.2] using hre)
    (by
      intro ⟨A, hA⟩ _
      obtain ⟨c, hc, hc0⟩ := eq_sum_skewPauliOp_of_mem_unitaryLieAlgebra hA.1
      have hc_erase : A = ∑ K ∈ Finset.univ.erase (0 : PauliKey n), c K • skewPauliOp K := by
        conv_lhs => rw [hc]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : PauliKey n)), hc0 hA.2,
          zero_smul, zero_add]
      have hmem : (⟨A, hA⟩ : specialUnitaryLieAlgebra n) =
          ∑ K : { K : PauliKey n // K ≠ 0 }, c K.1 •
            (⟨skewPauliOp K.1, skewPauliOp_mem_specialUnitaryLieAlgebra K.2⟩ :
              specialUnitaryLieAlgebra n) := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        simp only [SetLike.val_smul]
        rw [hc_erase]
        symm
        refine Finset.sum_bij (fun (K : { K : PauliKey n // K ≠ 0 }) _ ↦ K.1)
          (fun K _ ↦ Finset.mem_erase.mpr ⟨K.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun K hK ↦ ⟨⟨K, (Finset.mem_erase.mp hK).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hmem]
      exact Submodule.sum_mem _ fun K _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨K, rfl⟩))

@[simp]
lemma specialUnitaryLieAlgebraBasis_apply (n : ℕ) (K : { K : PauliKey n // K ≠ 0 }) :
    (specialUnitaryLieAlgebraBasis n K : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
      skewPauliOp K.1 := by
  simp [specialUnitaryLieAlgebraBasis]

/-- The real dimension of $\mathfrak{su}(N)$ equals $N^2 - 1$. -/
theorem finrank_specialUnitaryLieAlgebra (n : ℕ) :
    Module.finrank ℝ (specialUnitaryLieAlgebra n) = qubitHilbertDim n ^ 2 - 1 := by
  rw [Module.finrank_eq_card_basis (specialUnitaryLieAlgebraBasis n), Fintype.card_subtype_compl,
    Fintype.card_subtype_eq (0 : PauliKey n), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, qubitHilbertDim_def, ← pow_mul, mul_comm, pow_mul]
  norm_num

end PauliBasisAndLieAlgebras

/-! ### 4. Sparse Pauli Hamiltonians, Closure, and Uniform Superposition $\hat{\rho}_s$ -/

section SparseHamiltoniansAndSuperposition

/-- A Hamiltonian expanded in the Pauli basis over a finite support $\mathcal{T}$:
$\hat{H} = \sum_{K \in \mathcal{T}} h_K \hat{\sigma}_K$. -/
noncomputable def pauliHamiltonian {n : ℕ} (T : Finset (PauliKey n))
    (hCoeff : PauliKey n → ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ K ∈ T, (hCoeff K : ℂ) • pauliOp K

lemma pauliHamiltonian_def {n : ℕ} (T : Finset (PauliKey n)) (hCoeff : PauliKey n → ℝ) :
    pauliHamiltonian T hCoeff = ∑ K ∈ T, (hCoeff K : ℂ) • pauliOp K := rfl

/-- Every real linear combination of Pauli operators is Hermitian. -/
theorem pauliHamiltonian_isHermitian {n : ℕ} (T : Finset (PauliKey n))
    (hCoeff : PauliKey n → ℝ) : (pauliHamiltonian T hCoeff).IsHermitian := by
  rw [Matrix.IsHermitian, pauliHamiltonian_def, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [Matrix.conjTranspose_smul, (pauliOp_isHermitian K).eq]
  simp [Complex.conj_ofReal]

/-- A Pauli Hamiltonian supported on non-identity keys is traceless. -/
theorem pauliHamiltonian_trace_eq_zero {n : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hCoeff : PauliKey n → ℝ) :
    (pauliHamiltonian T hCoeff).trace = 0 := by
  rw [pauliHamiltonian_def, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun K hK ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul, trace_pauliOp_ne_zero (fun h ↦ h0 (h ▸ hK)), mul_zero]

/-- Shifting $H$ by $\frac{\mathrm{tr}\,H}{N} I$ produces a traceless matrix whose exponential
differs by the scalar factor $\mathrm{e}^{-\beta\,\mathrm{tr}(H)/N}$. -/
theorem exp_sub_trace_smul_one {n : ℕ} (H : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (β : ℂ) :
    let c := (qubitHilbertDim n : ℂ)⁻¹ * H.trace
    (H - c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)).trace = 0 ∧
      NormedSpace.exp ((-β) • H) =
        Complex.exp (-β * c) •
          NormedSpace.exp ((-β) • (H - c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))) := by
  intro c
  refine ⟨?_, ?_⟩
  · rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    have hdim : ((2 ^ n : ℕ) : ℂ) = (qubitHilbertDim n : ℂ) := by rw [qubitHilbertDim_def]
    rw [hdim]
    dsimp only [c]
    rw [mul_assoc, mul_comm H.trace, ← mul_assoc,
      inv_mul_cancel₀ (qubitHilbertDim_cast_ne_zero n), one_mul, sub_self]
  · have hsplit : (-β) • H =
        (-β * c) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) +
          (-β) • (H - c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
      rw [smul_sub, smul_smul, add_sub_cancel]
    have hcomm : Commute ((-β * c) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
        ((-β) • (H - c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ))) :=
      (Commute.one_left _).smul_left _
    rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm]
    have hone : NormedSpace.exp ((-β * c) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
        Complex.exp (-β * c) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      open scoped Matrix.Norms.L2Operator in
      let +nondep : NormedAlgebra ℚ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
        NormedAlgebra.restrictScalars ℚ ℂ _
      have hmap := NormedSpace.map_exp (algebraMap ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
        (continuous_algebraMap ℂ _) (-β * c)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        ← Complex.exp_eq_exp_ℂ] at hmap
      exact hmap.symm
    rw [hone, Algebra.smul_mul_assoc, one_mul]

/-- Closure of $\sigma_{\hat{H}} = \{\hat{\sigma}_K\}_{K \in \mathcal{T}} \cup
\{\hat{\sigma}_0\}$ under Pauli composition. -/
def IsPauliComposeClosed {n : ℕ} (T : Finset (PauliKey n)) : Prop :=
  ∀ K ∈ T, ∀ L ∈ T, pauliCompose K L ∈ insert 0 T

lemma isPauliComposeClosed_iff_insert_zero {n : ℕ} (T : Finset (PauliKey n)) :
    IsPauliComposeClosed T ↔
      ∀ K ∈ insert 0 T, ∀ L ∈ insert 0 T, pauliCompose K L ∈ insert 0 T := by
  constructor
  · intro h K hK L hL
    rcases Finset.mem_insert.mp hK with rfl | hK
    · rwa [pauliCompose_zero_left]
    · rcases Finset.mem_insert.mp hL with rfl | hL
      · rw [pauliCompose_zero_right]; exact Finset.mem_insert_of_mem hK
      · exact h K hK L hL
  · intro h K hK L hL
    exact h K (Finset.mem_insert_of_mem hK) L (Finset.mem_insert_of_mem hL)

local instance instCommutativePauliCompose {n : ℕ} :
    Std.Commutative (pauliCompose (n := n)) where
  comm := pauliCompose_comm

local instance instAssociativePauliCompose {n : ℕ} :
    Std.Associative (pauliCompose (n := n)) where
  assoc := pauliCompose_assoc

/-- Product of all Pauli keys in a finite subset `S` under `pauliCompose`. -/
def pauliFold {n : ℕ} (S : Finset (PauliKey n)) : PauliKey n :=
  S.fold pauliCompose 0 id

private lemma pauliCompose_pauliFold {n : ℕ} (S₁ S₂ : Finset (PauliKey n)) :
    pauliCompose (pauliFold S₁) (pauliFold S₂) = pauliFold (symmDiff S₁ S₂) := by
  induction S₁ using Finset.induction_on generalizing S₂ with
  | empty =>
    have hsym : symmDiff (∅ : Finset (PauliKey n)) S₂ = S₂ := by
      ext x; simp [Finset.mem_symmDiff]
    simp [pauliFold, hsym]
  | insert a S₁ ha ih =>
    rw [pauliFold, Finset.fold_insert ha, pauliCompose_assoc]
    change pauliCompose a (pauliCompose (pauliFold S₁) (pauliFold S₂)) = _
    rw [ih S₂]
    by_cases haS₂ : a ∈ S₂
    · have ha_diff : a ∈ symmDiff S₁ S₂ := Finset.mem_symmDiff.mpr (Or.inr ⟨haS₂, ha⟩)
      have hsym : symmDiff (insert a S₁) S₂ = (symmDiff S₁ S₂).erase a := by
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase]
        by_cases hxa : x = a
        · subst hxa; simp [ha, haS₂]
        · tauto
      rw [hsym]
      have hrec : symmDiff S₁ S₂ = insert a ((symmDiff S₁ S₂).erase a) :=
        (Finset.insert_erase ha_diff).symm
      conv_lhs => rw [hrec, pauliFold, Finset.fold_insert (Finset.notMem_erase a _)]
      dsimp only [id_eq]
      rw [← pauliCompose_assoc, pauliCompose_self, pauliCompose_zero_left]
      rfl
    · have ha_not : a ∉ symmDiff S₁ S₂ := by
        rw [Finset.mem_symmDiff]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> contradiction
      have hsym : symmDiff (insert a S₁) S₂ = insert a (symmDiff S₁ S₂) := by
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_insert]
        by_cases hxa : x = a
        · subst hxa; simp [ha, haS₂]
        · tauto
      rw [hsym]
      conv_rhs => rw [pauliFold, Finset.fold_insert ha_not]
      rfl

/-- Explicit finite closure of $\mathcal{T} \cup \{0\}$ under Pauli composition. -/
def pauliComposeClosure {n : ℕ} (T : Finset (PauliKey n)) : Finset (PauliKey n) :=
  T.powerset.image pauliFold

lemma zero_mem_pauliComposeClosure {n : ℕ} (T : Finset (PauliKey n)) :
    0 ∈ pauliComposeClosure T :=
  Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset T), Finset.fold_empty⟩

lemma subset_pauliComposeClosure {n : ℕ} (T : Finset (PauliKey n)) :
    T ⊆ pauliComposeClosure T := fun K hK ↦
  Finset.mem_image.mpr ⟨{K}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hK), by
    rw [pauliFold, show ({K} : Finset (PauliKey n)) = insert K ∅ from rfl,
      Finset.fold_insert (Finset.notMem_empty K), Finset.fold_empty, pauliCompose_zero_right]
    rfl⟩

lemma pauliCompose_mem_pauliComposeClosure {n : ℕ} (T : Finset (PauliKey n))
    {K L : PauliKey n} (hK : K ∈ pauliComposeClosure T) (hL : L ∈ pauliComposeClosure T) :
    pauliCompose K L ∈ pauliComposeClosure T := by
  obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hK
  obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hL
  refine Finset.mem_image.mpr ⟨symmDiff S₁ S₂, Finset.mem_powerset.mpr ?_,
    (pauliCompose_pauliFold S₁ S₂).symm⟩
  intro x hx
  rcases Finset.mem_symmDiff.mp hx with ⟨hx1, _⟩ | ⟨hx2, _⟩
  · exact Finset.mem_powerset.mp hS₁ hx1
  · exact Finset.mem_powerset.mp hS₂ hx2

/-- Removing `0` from `pauliComposeClosure T` yields a closed traceless support set. -/
theorem isPauliComposeClosed_erase_zero_pauliComposeClosure {n : ℕ}
    (T : Finset (PauliKey n)) :
    IsPauliComposeClosed ((pauliComposeClosure T).erase 0) := by
  intro K hK L hL
  have hcomp := pauliCompose_mem_pauliComposeClosure T
    (Finset.mem_of_mem_erase hK) (Finset.mem_of_mem_erase hL)
  by_cases h0 : pauliCompose K L = 0
  · rw [h0]; exact Finset.mem_insert_self 0 _
  · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h0, hcomp⟩)

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- A closed traceless support set $\mathcal{T}$ spans a real Lie subalgebra of
$\mathfrak{su}(N)$. -/
noncomputable def pauliSpanLieSubalgebra {n : ℕ} {T : Finset (PauliKey n)}
    (h0 : (0 : PauliKey n) ∉ T) (hcl : IsPauliComposeClosed T) :
    LieSubalgebra ℝ (specialUnitaryLieAlgebra n) :=
  let gen : { K : PauliKey n // K ∈ T } → specialUnitaryLieAlgebra n := fun K ↦
    ⟨skewPauliOp K.1, skewPauliOp_mem_specialUnitaryLieAlgebra (fun h ↦ h0 (h ▸ K.2))⟩
  { toSubmodule := Submodule.span ℝ (Set.range gen)
    lie_mem' := by
      intro ⟨A, hA⟩ ⟨B, hB⟩ hA_mem hB_mem
      have hgen_lie : ∀ K L : { K : PauliKey n // K ∈ T },
          ⁅gen K, gen L⁆ ∈ Submodule.span ℝ (Set.range gen) := by
        intro K L
        by_cases hKL : pauliCompose K.1 L.1 = 0
        · have heq : K.1 = L.1 := (pauliCompose_eq_zero_iff K.1 L.1).mp hKL
          have hzero : ⁅gen K, gen L⁆ = 0 := by
            apply Subtype.ext
            change skewPauliOp K.1 * skewPauliOp L.1 - skewPauliOp L.1 * skewPauliOp K.1 = 0
            rw [heq, sub_self]
          rw [hzero]; exact zero_mem _
        · have hmem : pauliCompose K.1 L.1 ∈ T :=
            (Finset.mem_insert.mp (hcl K.1 K.2 L.1 L.2)).resolve_left hKL
          let M : { K : PauliKey n // K ∈ T } := ⟨pauliCompose K.1 L.1, hmem⟩
          have hlie : ⁅gen K, gen L⁆ = pauliLieStructureConst K.1 L.1 • gen M :=
            Subtype.ext (lie_skewPauliOp K.1 L.1)
          rw [hlie]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨M, rfl⟩)
      refine Submodule.span_induction
        (p := fun X _ ↦ ⁅X, ⟨B, hB⟩⁆ ∈ Submodule.span ℝ (Set.range gen))
        ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [add_lie]; exact add_mem hx hy)
        (fun r _ _ hx ↦ by rw [smul_lie]; exact Submodule.smul_mem _ r hx) hA_mem
      rintro _ ⟨K, rfl⟩
      refine Submodule.span_induction
        (p := fun Y _ ↦ ⁅gen K, Y⁆ ∈ Submodule.span ℝ (Set.range gen))
        ?_ (by simp) (fun _ _ _ _ hx hy ↦ by rw [lie_add]; exact add_mem hx hy)
        (fun r _ _ hx ↦ by rw [lie_smul]; exact Submodule.smul_mem _ r hx) hB_mem
      rintro _ ⟨L, rfl⟩
      exact hgen_lie K L }

/-- The Pauli keys $\{0, 1\}^n$ supporting the uniform quantum superposition $\hat{\rho}_s$. -/
def uniformSuperpositionKeys (n : ℕ) : Finset (PauliKey n) :=
  Finset.univ.filter fun K ↦ ∀ i : Fin n, K i = 0 ∨ K i = 1

/-- The density matrix $\hat{\rho}_s = \frac{1}{N}\sum_{k,l} |k\rangle\langle l|$ of the
uniform quantum superposition. -/
noncomputable def uniformSuperpositionMat (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (qubitHilbertDim n : ℂ)⁻¹ • Matrix.of fun _ _ ↦ 1

/-- Linear operator $\hat{\rho}_s$ on `QubitSpace n`. -/
noncomputable def uniformSuperpositionOp (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  Matrix.toEuclideanLin (uniformSuperpositionMat n)

/-- Computational-basis matrix expansion $\hat{\rho}_s = \frac{1}{N} \sum_{k,l} E_{k,l}$. -/
theorem uniformSuperpositionMat_eq_sum_ketbra (n : ℕ) :
    uniformSuperpositionMat n =
      (qubitHilbertDim n : ℂ)⁻¹ •
        ∑ k : Fin n → Bool, ∑ l : Fin n → Bool, Matrix.single k l (1 : ℂ) := by
  ext a b
  simp only [uniformSuperpositionMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Matrix.sum_apply]
  congr 1
  rw [Finset.sum_eq_single a (fun k _ hka ↦ Finset.sum_eq_zero fun l _ ↦ by
      simp [hka]) (fun ha ↦ absurd (Finset.mem_univ a) ha),
    Finset.sum_eq_single b (fun l _ hlb ↦ by simp [hlb])
      (fun hb ↦ absurd (Finset.mem_univ b) hb)]
  simp

/-- Ket-bra action of $\hat{\rho}_s$ on `QubitSpace n`. -/
theorem uniformSuperpositionOp_apply (n : ℕ) (ψ : QubitSpace n) :
    uniformSuperpositionOp n ψ =
      (qubitHilbertDim n : ℂ)⁻¹ •
        ∑ k : Fin n → Bool, ∑ l : Fin n → Bool, ⟪ket l, ψ⟫_ℂ • ket k := by
  ext a
  rw [uniformSuperpositionOp, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, uniformSuperpositionMat,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply, one_mul, WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply,
    Pi.smul_apply, ket_apply, inner_ket_left, smul_eq_mul, mul_ite, mul_one, mul_zero]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  symm
  rw [Finset.sum_eq_single a (fun x _ hxa ↦ by simp [Ne.symm hxa])
    (fun ha ↦ absurd (Finset.mem_univ a) ha)]
  simp

/-- Pauli-basis expansion $\hat{\rho}_s = \frac{1}{N} \sum_{K \in \{0, 1\}^n} \hat{\sigma}_K$. -/
theorem uniformSuperpositionMat_eq_sum_pauliOp (n : ℕ) :
    uniformSuperpositionMat n =
      (qubitHilbertDim n : ℂ)⁻¹ • ∑ K ∈ uniformSuperpositionKeys n, pauliOp K := by
  classical
  ext a b
  rw [uniformSuperpositionMat, Matrix.smul_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.sum_apply]
  congr 1
  have hsingle : ∀ u v : Fin 2, pauliSingleMat 0 u v + pauliSingleMat 1 u v = 1 := by
    intro u v; fin_cases u <;> fin_cases v <;> simp
  have hsum_all : (∑ K ∈ uniformSuperpositionKeys n, pauliOp K a b) =
      ∑ f : Fin n → Bool, ∏ i : Fin n,
        (if f i then pauliSingleMat 1 else pauliSingleMat 0)
          (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) := by
    refine Finset.sum_bij (fun K _ i ↦ decide (K i = 1)) (fun _ _ ↦ Finset.mem_univ _)
      (fun K₁ hK₁ K₂ hK₂ hfun ↦ funext fun i ↦ ?_) (fun f _ ↦ ?_) (fun K hK ↦ ?_)
    · have hi := congrFun hfun i
      rcases (Finset.mem_filter.mp hK₁).2 i with h1 | h1 <;>
        rcases (Finset.mem_filter.mp hK₂).2 i with h2 | h2 <;> simp_all
    · refine ⟨fun i ↦ if f i then 1 else 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i ↦ by by_cases hfi : f i <;> simp [hfi]⟩, funext fun i ↦ by
        by_cases hfi : f i <;> simp [hfi]⟩
    · rw [pauliOp_entry]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rcases (Finset.mem_filter.mp hK).2 i with h | h <;> simp [h]
  rw [hsum_all, ← Fintype.prod_sum fun (i : Fin n) (x : Bool) ↦
    (if x then pauliSingleMat 1 else pauliSingleMat 0)
      (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))]
  symm
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Fintype.sum_bool, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true), add_comm]
  exact hsingle _ _

/-- The Pauli expansion of $\hat{\rho}_s$ has $N = 2^n$ terms. -/
theorem card_uniformSuperpositionKeys (n : ℕ) :
    (uniformSuperpositionKeys n).card = qubitHilbertDim n := by
  let e : (Fin n → Bool) ≃ { K : PauliKey n // K ∈ uniformSuperpositionKeys n } :=
    { toFun := fun f ↦ ⟨fun i ↦ if f i then 1 else 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i ↦ by by_cases h : f i <;> simp [h]⟩⟩
      invFun := fun K i ↦ decide (K.1 i = 1)
      left_inv := fun f ↦ funext fun i ↦ by by_cases h : f i <;> simp [h]
      right_inv := fun K ↦ Subtype.ext <| funext fun i ↦ by
        rcases (Finset.mem_filter.mp K.2).2 i with h | h <;> simp [h] }
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, qubitHilbertDim_def]

/-- The support `{0, 1}^n` of $\hat{\rho}_s$ is closed under Pauli composition. -/
theorem isPauliComposeClosed_uniformSuperpositionKeys (n : ℕ) :
    ∀ K ∈ uniformSuperpositionKeys n, ∀ L ∈ uniformSuperpositionKeys n,
      pauliCompose K L ∈ uniformSuperpositionKeys n := by
  intro K hK L hL
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
  rcases (Finset.mem_filter.mp hK).2 i with hK' | hK' <;>
    rcases (Finset.mem_filter.mp hL).2 i with hL' | hL' <;>
    simp [hK', hL', pauliComposeDigit, pauliDigitX, pauliDigitZ, pauliDigitOfBools]

/-- The uniform quantum superposition density matrix $\hat{\rho}_s$ is Hermitian. -/
theorem uniformSuperpositionMat_isHermitian (n : ℕ) :
    (uniformSuperpositionMat n).IsHermitian := by
  ext a b; simp [uniformSuperpositionMat]

/-- The uniform quantum superposition density matrix $\hat{\rho}_s$ has unit trace. -/
theorem uniformSuperpositionMat_trace_eq_one (n : ℕ) :
    (uniformSuperpositionMat n).trace = 1 := by
  rw [uniformSuperpositionMat, Matrix.trace_smul, smul_eq_mul, Matrix.trace]
  simp only [Matrix.diag, Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [show ((2 ^ n : ℕ) : ℂ) = (qubitHilbertDim n : ℂ) by rw [qubitHilbertDim_def],
    inv_mul_cancel₀ (qubitHilbertDim_cast_ne_zero n)]

/-- The uniform quantum superposition density matrix $\hat{\rho}_s$ is idempotent:
$\hat{\rho}_s^2 = \hat{\rho}_s$. -/
theorem uniformSuperpositionMat_mul_self (n : ℕ) :
    uniformSuperpositionMat n * uniformSuperpositionMat n = uniformSuperpositionMat n := by
  ext a b
  simp only [uniformSuperpositionMat, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply,
    smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [show ((2 ^ n : ℕ) : ℂ) = (qubitHilbertDim n : ℂ) by rw [qubitHilbertDim_def],
    ← mul_assoc, mul_inv_cancel₀ (qubitHilbertDim_cast_ne_zero n), one_mul]

end SparseHamiltoniansAndSuperposition

/-! ### 5. Exact Exponentials for Local and Anticommuting Hamiltonians -/

section AnticommutingExponentials

/-- Euclidean norm $h = \left(\sum_{K \in \mathcal{T}} h_K^2\right)^{1/2}$. -/
noncomputable def pauliCoeffNorm {n : ℕ} (T : Finset (PauliKey n))
    (hCoeff : PauliKey n → ℝ) : ℝ :=
  Real.sqrt (∑ K ∈ T, hCoeff K ^ 2)

lemma pauliCoeffNorm_sq {n : ℕ} (T : Finset (PauliKey n)) (hCoeff : PauliKey n → ℝ) :
    pauliCoeffNorm T hCoeff ^ 2 = ∑ K ∈ T, hCoeff K ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact exponential when $A^2 = c^2 I$ ($c \ne 0$):
$\mathrm{e}^{-\beta A} = \cosh(c\beta) I - \frac{\sinh(c\beta)}{c} A$. -/
theorem exp_of_sq_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (c β : ℂ) (hc : c ≠ 0) (hsq : A ^ 2 = (c ^ 2) • (1 : Matrix m m ℂ)) :
    NormedSpace.exp ((-β) • A) =
      Complex.cosh (c * β) • (1 : Matrix m m ℂ) - (Complex.sinh (c * β) / c) • A := by
  open scoped Matrix.Norms.L2Operator in
  let +nondep : NormedAlgebra ℚ (Matrix m m ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let X : Matrix m m ℂ := (-β) • A
  have hXsq : X ^ 2 = ((c * β) ^ 2) • (1 : Matrix m m ℂ) := by
    dsimp only [X]
    rw [sq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← sq, hsq, smul_smul, smul_smul]
    congr 1; ring
  have hXeven : ∀ k : ℕ, X ^ (2 * k) = ((c * β) ^ (2 * k)) • (1 : Matrix m m ℂ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [mul_add, pow_add, ih, mul_one, hXsq, smul_mul_smul_comm, mul_one, ← pow_add]
  have hXodd : ∀ k : ℕ, X ^ (2 * k + 1) = (-((c * β) ^ (2 * k + 1) / c)) • A := by
    intro k
    rw [pow_succ, hXeven k, smul_mul_smul_comm, one_mul]
    congr 1; rw [pow_succ]; field_simp [hc]
  have hHasEven : HasSum
      (fun k : ℕ ↦ ((Nat.factorial (2 * k) : ℂ)⁻¹) • X ^ (2 * k))
      (Complex.cosh (c * β) • (1 : Matrix m m ℂ)) := by
    refine ((Complex.hasSum_cosh (c * β)).smul_const (1 : Matrix m m ℂ)).congr_fun fun k ↦ ?_
    rw [hXeven k, smul_smul, div_eq_mul_inv, mul_comm]
  have hHasOdd : HasSum
      (fun k : ℕ ↦ ((Nat.factorial (2 * k + 1) : ℂ)⁻¹) • X ^ (2 * k + 1))
      (-((Complex.sinh (c * β) / c) • A)) := by
    refine (((Complex.hasSum_sinh (c * β)).div_const c).smul_const A).neg.congr_fun fun k ↦ ?_
    rw [hXodd k, smul_smul, ← neg_smul]
    congr 1; ring
  have hHasAll : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹) • X ^ n)
      (Complex.cosh (c * β) • (1 : Matrix m m ℂ) - (Complex.sinh (c * β) / c) • A) := by
    rw [sub_eq_add_neg]
    exact HasSum.even_add_odd hHasEven hHasOdd
  rw [NormedSpace.exp_eq_tsum ℂ]
  exact hHasAll.tsum_eq

/-- Exact exponential of a single Pauli operator:
$\mathrm{e}^{-\beta \hat{\sigma}_K} =
\cosh(\beta)\,\hat{\sigma}_0 - \sinh(\beta)\,\hat{\sigma}_K$. -/
theorem exp_pauliOp {n : ℕ} (K : PauliKey n) (β : ℂ) :
    NormedSpace.exp ((-β) • pauliOp K) =
      Complex.cosh β • pauliOp 0 - Complex.sinh β • pauliOp K := by
  have h := exp_of_sq_smul_one (pauliOp K) 1 β one_ne_zero
    (by rw [pauliOp_sq, pauliOp_zero]; simp)
  simpa [pauliOp_zero] using h

/-- Unitary time-evolution exponential of a single Pauli operator:
$\mathrm{e}^{-i t \hat{\sigma}_K} = \cos(t)\,\hat{\sigma}_0 - i \sin(t)\,\hat{\sigma}_K$. -/
theorem exp_pauliOp_unitary {n : ℕ} (K : PauliKey n) (t : ℝ) :
    unitaryDynamicsMat (pauliOp K) t =
      (Real.cos t : ℂ) • pauliOp 0 - (Complex.I * Real.sin t) • pauliOp K := by
  rw [unitaryDynamicsMat_def, mul_comm Complex.I (t : ℂ), exp_pauliOp, Complex.cosh_mul_I,
    Complex.sinh_mul_I, Complex.ofReal_cos, Complex.ofReal_sin,
    mul_comm (Complex.sin t) Complex.I]

/-- Equivalence between pairwise anticommutation and $\{\hat{\sigma}_K, \hat{\sigma}_L\} =
2\delta_{K, L} \hat{\sigma}_0$. -/
theorem pairwise_anticomm_iff_kronecker {n : ℕ} (T : Finset (PauliKey n)) :
    (∀ K ∈ T, ∀ L ∈ T, K ≠ L → pauliOp K * pauliOp L + pauliOp L * pauliOp K = 0) ↔
      (∀ K ∈ T, ∀ L ∈ T,
        pauliOp K * pauliOp L + pauliOp L * pauliOp K =
          if K = L then (2 : ℂ) • pauliOp 0 else 0) := by
  refine ⟨fun h K hK L hL ↦ ?_, fun h K hK L hL hKL ↦ by simpa [hKL] using h K hK L hL⟩
  split_ifs with hKL
  · subst hKL; rw [pauliOp_mul_self, two_smul]
  · exact h K hK L hL hKL

/-- Squaring a Hamiltonian of pairwise anticommuting Pauli operators yields
$\hat{H}^2 = h^2 \hat{\sigma}_0$. -/
theorem pauliHamiltonian_sq_of_pairwise_anticomm {n : ℕ} (T : Finset (PauliKey n))
    (hCoeff : PauliKey n → ℝ)
    (hAnti : ∀ K ∈ T, ∀ L ∈ T, K ≠ L → pauliOp K * pauliOp L + pauliOp L * pauliOp K = 0) :
    pauliHamiltonian T hCoeff ^ 2 = ((pauliCoeffNorm T hCoeff : ℂ) ^ 2) • pauliOp 0 := by
  have hmul : pauliHamiltonian T hCoeff ^ 2 =
      ∑ K ∈ T, ∑ L ∈ T, ((hCoeff K : ℂ) * (hCoeff L : ℂ)) • (pauliOp K * pauliOp L) := by
    rw [sq, pauliHamiltonian_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have h2 : (2 : ℂ) • pauliHamiltonian T hCoeff ^ 2 =
      (2 : ℂ) • (((pauliCoeffNorm T hCoeff : ℂ) ^ 2) • pauliOp 0) := by
    rw [two_smul, hmul]
    calc (∑ K ∈ T, ∑ L ∈ T, ((hCoeff K : ℂ) * (hCoeff L : ℂ)) • (pauliOp K * pauliOp L)) +
          (∑ K ∈ T, ∑ L ∈ T, ((hCoeff K : ℂ) * (hCoeff L : ℂ)) • (pauliOp K * pauliOp L))
        = (∑ K ∈ T, ∑ L ∈ T, ((hCoeff K : ℂ) * (hCoeff L : ℂ)) • (pauliOp K * pauliOp L)) +
          (∑ K ∈ T, ∑ L ∈ T, ((hCoeff K : ℂ) * (hCoeff L : ℂ)) • (pauliOp L * pauliOp K)) := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun L _ ↦ Finset.sum_congr rfl fun K _ ↦ ?_
          rw [mul_comm (hCoeff L : ℂ)]
      _ = ∑ K ∈ T, ∑ L ∈ T, ((hCoeff K : ℂ) * (hCoeff L : ℂ)) •
            (pauliOp K * pauliOp L + pauliOp L * pauliOp K) := by
          simp_rw [← Finset.sum_add_distrib, ← smul_add]
      _ = ∑ K ∈ T, ∑ L ∈ T, ((hCoeff K : ℂ) * (hCoeff L : ℂ)) •
            (if K = L then (2 : ℂ) • pauliOp 0 else 0) := by
          refine Finset.sum_congr rfl fun K hK ↦ Finset.sum_congr rfl fun L hL ↦ ?_
          rw [(pairwise_anticomm_iff_kronecker T).mp hAnti K hK L hL]
      _ = ∑ K ∈ T, ((2 : ℂ) * (hCoeff K : ℂ) ^ 2) • pauliOp 0 := by
          refine Finset.sum_congr rfl fun K hK ↦ ?_
          rw [Finset.sum_eq_single K (fun L _ hLK ↦ by simp [Ne.symm hLK])
            (fun h ↦ absurd hK h)]
          simp [sq, mul_comm (2 : ℂ), smul_smul]
      _ = (2 : ℂ) • (((pauliCoeffNorm T hCoeff : ℂ) ^ 2) • pauliOp 0) := by
          rw [← Finset.sum_smul, ← Complex.ofReal_pow, pauliCoeffNorm_sq]
          push_cast; simp_rw [← Finset.mul_sum, smul_smul]
  have hhalf := congrArg ((2⁻¹ : ℂ) • ·) h2
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, one_smul] at hhalf

/-- Exact exponential of a pairwise anticommuting Pauli Hamiltonian ($h \ne 0$):
$\mathrm{e}^{-\beta \hat{H}} = \cosh(h\beta)\,\hat{\sigma}_0 - \frac{\sinh(h\beta)}{h}\hat{H}$. -/
theorem exp_pauliHamiltonian_of_pairwise_anticomm {n : ℕ} (T : Finset (PauliKey n))
    (hCoeff : PauliKey n → ℝ) (β : ℂ)
    (hAnti : ∀ K ∈ T, ∀ L ∈ T, K ≠ L → pauliOp K * pauliOp L + pauliOp L * pauliOp K = 0)
    (hh : pauliCoeffNorm T hCoeff ≠ 0) :
    NormedSpace.exp ((-β) • pauliHamiltonian T hCoeff) =
      Complex.cosh ((pauliCoeffNorm T hCoeff : ℂ) * β) • pauliOp 0 -
        (Complex.sinh ((pauliCoeffNorm T hCoeff : ℂ) * β) / (pauliCoeffNorm T hCoeff : ℂ)) •
          pauliHamiltonian T hCoeff := by
  have hsq := pauliHamiltonian_sq_of_pairwise_anticomm T hCoeff hAnti
  rw [pauliOp_zero] at hsq
  have h := exp_of_sq_smul_one (pauliHamiltonian T hCoeff) (pauliCoeffNorm T hCoeff : ℂ) β
    (Complex.ofReal_ne_zero.mpr hh) hsq
  simpa [pauliOp_zero] using h

/-- Exact exponential when all coefficients vanish ($h = 0$), yielding $\hat{\sigma}_0$. -/
theorem exp_pauliHamiltonian_of_pauliCoeffNorm_eq_zero {n : ℕ} (T : Finset (PauliKey n))
    (hCoeff : PauliKey n → ℝ) (β : ℂ) (hh : pauliCoeffNorm T hCoeff = 0) :
    NormedSpace.exp ((-β) • pauliHamiltonian T hCoeff) = pauliOp 0 := by
  have hsum : ∑ K ∈ T, hCoeff K ^ 2 = 0 := by
    rw [← pauliCoeffNorm_sq T hCoeff, hh, sq, mul_zero]
  have hzero : ∀ K ∈ T, hCoeff K = 0 := fun K hK ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum K hK)
  have hH : pauliHamiltonian T hCoeff = 0 := by
    rw [pauliHamiltonian_def]
    exact Finset.sum_eq_zero fun K hK ↦ by rw [hzero K hK, Complex.ofReal_zero, zero_smul]
  rw [hH, smul_zero, NormedSpace.exp_zero, pauliOp_zero]

/-- Unitary dynamics of a pairwise anticommuting Hamiltonian ($h \ne 0$):
$\mathrm{e}^{-i t \hat{H}} = \cos(h t)\,\hat{\sigma}_0 - i \frac{\sin(h t)}{h}\hat{H}$. -/
theorem exp_pauliHamiltonian_of_pairwise_anticomm_unitary {n : ℕ} (T : Finset (PauliKey n))
    (hCoeff : PauliKey n → ℝ) (t : ℝ)
    (hAnti : ∀ K ∈ T, ∀ L ∈ T, K ≠ L → pauliOp K * pauliOp L + pauliOp L * pauliOp K = 0)
    (hh : pauliCoeffNorm T hCoeff ≠ 0) :
    unitaryDynamicsMat (pauliHamiltonian T hCoeff) t =
      (Real.cos (pauliCoeffNorm T hCoeff * t) : ℂ) • pauliOp 0 -
        (Complex.I * Real.sin (pauliCoeffNorm T hCoeff * t) / (pauliCoeffNorm T hCoeff : ℂ)) •
          pauliHamiltonian T hCoeff := by
  rw [unitaryDynamicsMat_def, mul_comm Complex.I (t : ℂ),
    exp_pauliHamiltonian_of_pairwise_anticomm T hCoeff ((t : ℂ) * Complex.I) hAnti hh,
    ← mul_assoc, ← Complex.ofReal_mul, Complex.cosh_mul_I, Complex.sinh_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin, mul_comm (Complex.sin _), mul_div_assoc]

end AnticommutingExponentials

end Papers.arxiv_2509_08600
