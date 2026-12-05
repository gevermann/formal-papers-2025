module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar Singh, Ashish Kumar Patra,
   Anurag K. S. V., Sai Shankar P., Ruchika Bhat, Jaiganesh G, "A Polylogarithmic-Time Quantum
   Algorithm for the Laplace Transform", arXiv:2512.17980, https://arxiv.org/abs/2512.17980.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Quantum Laplace Transform (QLT)

This module defines the mathematical objects of Singh et al., *A Polylogarithmic-Time Quantum
Algorithm for the Laplace Transform* (`arXiv:2512.17980`), on canonical `Mathlib` and
`CslibFrontier` (`Cslib.Quantum`, `Cslib.BitString`) carriers:

## Main definitions

* `laplaceTransform`: the classical continuous Laplace transform `∫ t ≥ 0, e^{-st} g(t) dt`
  (`main.tex:125-128`, `eq:classical_laplace`).
* `qltMatrix`: the normalized `N × N` discrete Laplace transform matrix
  `(1 / N) (e^{-s_j t_l})` (`main.tex:136-143`, `eq:qlt_matrix`).
* `diagLaplaceMatrix`, `cartesianRealPart`, `cartesianImagPart`: the diagonal Laplace-variable
  matrix `A = diag(s_0, ..., s_{N-1})` and its Cartesian decomposition `A = L + i H`
  (`main.tex:229-233`, `eqn: lh_mats`; `main.tex:375-407`).
* `apSeq`, `apDiagMatrix`, `apLaplaceVar`: arithmetic-progression sequences and diagonal matrices
  (`main.tex:374`, `main.tex:558`).
* `lapLchsKernel`, `gridK`, `gridT`, `lapLchsUnitary`, `discretizedLapLchs`, `selectOp`:
  the Lap-LCHS kernel, discretization grids, Hamiltonian-simulation unitaries
  `U(k_j, t_l) = exp(-i t_l (k_j L + H))`, discretized sum, and two-index `SELECT` operator
  (`main.tex:249-271`, `main.tex:413-418`, `main.tex:526`).
* `topLeftBlock`, `IsBlockEncoding`: `(α, a, ε)`-block encoding in operator norm
  (`main.tex:190-197`).
* `gateP`, `gateRZ`, `gateRY`, `gateRX`, `ctrlGateP`, `ctrlGateRZ`, `ccGateRZ`:
  elementary quantum phase and rotation gates as genuine `Cslib.Quantum.Gate` unitaries
  (`main.tex:905-909`, `main.tex:989-1019`, `main.tex:1188-1189`).

## Main results

* `cartesian_decomp`, `cartesianRealPart_isHermitian`, `cartesianImagPart_isHermitian`,
  `cartesianRealPart_diagonal`, `cartesianImagPart_diagonal`,
  `cartesianRealPart_posSemidef_of_re_nonneg`, `commute_cartesian_diagonal`.
* `exp_neg_I_smul_mem_unitaryGroup`, `lapLchsUnitary_mem_unitaryGroup`,
  `lapLchsUnitary_diagonal`, `selectOp_mem_unitaryGroup`.
* Matrix-entry characterizations and exponential identities for the quantum gates.
-/

public section

namespace Papers.arxiv_2512_17980

open Matrix Complex
open Cslib (BitString)
open Cslib.Quantum (Gate)
open scoped Finset MeasureTheory ComplexOrder

/-! ### Classical and Discretized Laplace Transforms -/

/-- The classical Laplace transform `𝓛{g}(s) = ∫_{t ∈ [0, ∞)} e^{-s t} g(t) dt`
(`main.tex:125-128`, `eq:classical_laplace`). -/
noncomputable def laplaceTransform (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ici (0 : ℝ), Complex.exp (-s * (t : ℂ)) * g t

/-- Integral formula for `laplaceTransform`. -/
theorem laplaceTransform_eq_integral (g : ℝ → ℂ) (s : ℂ) :
    laplaceTransform g s = ∫ t in Set.Ici (0 : ℝ), Complex.exp (-s * (t : ℂ)) * g t := by
  rfl

/-- The normalized `N × N` discretized Laplace transform matrix
`QLT_{j, l} = (1 / N) e^{-s_j t_l}` (`main.tex:136-143`, `eq:qlt_matrix`). -/
noncomputable def qltMatrix {N : ℕ} (s : Fin N → ℂ) (t : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun j l => ((N : ℂ)⁻¹) * Complex.exp (-s j * (t l : ℂ))

/-- Entry formula for `qltMatrix`. -/
theorem qltMatrix_apply {N : ℕ} (s : Fin N → ℂ) (t : Fin N → ℝ) (j l : Fin N) :
    qltMatrix s t j l = ((N : ℂ)⁻¹) * Complex.exp (-s j * (t l : ℂ)) := by
  rfl

/-! ### Diagonal Laplace Matrix and Cartesian Decomposition -/

/-- The diagonal matrix `A = diag(s_0, ..., s_{2^n - 1})` encoding discrete Laplace variables on
`n` qubits (`main.tex:156-163`, `main.tex:375-383`, `eq:A_matrix_def`). -/
noncomputable def diagLaplaceMatrix {n : ℕ} (s : BitString n → ℂ) :
    Matrix (BitString n) (BitString n) ℂ :=
  Matrix.diagonal s

/-- Entry formula for `diagLaplaceMatrix`. -/
theorem diagLaplaceMatrix_apply {n : ℕ} (s : BitString n → ℂ) (y x : BitString n) :
    diagLaplaceMatrix s y x = if y = x then s y else 0 := by
  exact Matrix.diagonal_apply s y x

/-- The Hermitian real part `L = (A + A†) / 2` in the Cartesian decomposition `A = L + i H`
(`main.tex:229-233`, `eqn: lh_mats`). -/
noncomputable def cartesianRealPart {ι : Type*} (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (2⁻¹ : ℂ) • (A + Aᴴ)

/-- The Hermitian imaginary part `H = (A - A†) / (2i)` in the Cartesian decomposition
`A = L + i H` (`main.tex:229-233`, `eqn: lh_mats`). -/
noncomputable def cartesianImagPart {ι : Type*} (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (2 * Complex.I)⁻¹ • (A - Aᴴ)

/-- Exact Cartesian decomposition `A = L + i H` for any complex square matrix `A`. -/
theorem cartesian_decomp {ι : Type*} (A : Matrix ι ι ℂ) :
    cartesianRealPart A + Complex.I • cartesianImagPart A = A := by
  ext y x
  simp only [cartesianRealPart, cartesianImagPart, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp [hI]
  ring

/-- The Cartesian real part `L = (A + A†) / 2` is Hermitian. -/
theorem cartesianRealPart_isHermitian {ι : Type*} (A : Matrix ι ι ℂ) :
    (cartesianRealPart A).IsHermitian := by
  rw [Matrix.IsHermitian, cartesianRealPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm]
  simp

/-- The Cartesian imaginary part `H = (A - A†) / (2i)` is Hermitian. -/
theorem cartesianImagPart_isHermitian {ι : Type*} (A : Matrix ι ι ℂ) :
    (cartesianImagPart A).IsHermitian := by
  rw [Matrix.IsHermitian, cartesianImagPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose]
  ext y x
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.star_def, map_inv₀, map_mul,
    Complex.conj_I, map_ofNat]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have hI' : (2 * -Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  field_simp [hI, hI']
  ring

/-- For a diagonal matrix `A = diag(s)`, its Cartesian real part is `diag(Re s)`
(`main.tex:393-407`, `eq:L_H_matrices`). -/
theorem cartesianRealPart_diagonal {ι : Type*} [DecidableEq ι] (s : ι → ℂ) :
    cartesianRealPart (Matrix.diagonal s) = Matrix.diagonal (fun x => ((s x).re : ℂ)) := by
  ext y x
  simp only [cartesianRealPart, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_apply, smul_eq_mul, Pi.star_apply, Complex.star_def]
  split_ifs with h
  · subst h
    rw [Complex.add_conj]
    push_cast
    ring
  · simp

/-- For a diagonal matrix `A = diag(s)`, its Cartesian imaginary part is `diag(Im s)`
(`main.tex:393-407`, `eq:L_H_matrices`). -/
theorem cartesianImagPart_diagonal {ι : Type*} [DecidableEq ι] (s : ι → ℂ) :
    cartesianImagPart (Matrix.diagonal s) = Matrix.diagonal (fun x => ((s x).im : ℂ)) := by
  ext y x
  simp only [cartesianImagPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_apply, smul_eq_mul, Pi.star_apply, Complex.star_def]
  split_ifs with h
  · subst h
    rw [Complex.sub_conj]
    have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [hI]
    push_cast
    ring
  · simp

/-- When `Re(s_x) ≥ 0` for all `x`, the Cartesian real part `L` of `diag(s)` is positive
semidefinite (`L ⪰ 0`, `main.tex:234`, `main.tex:374`). -/
theorem cartesianRealPart_posSemidef_of_re_nonneg {ι : Type*} [DecidableEq ι]
    {s : ι → ℂ} (hs : ∀ x, 0 ≤ (s x).re) :
    (cartesianRealPart (Matrix.diagonal s)).PosSemidef := by
  rw [cartesianRealPart_diagonal, Matrix.posSemidef_diagonal_iff]
  intro x
  exact Complex.le_def.mpr ⟨by simpa using hs x, by simp⟩

/-- For any diagonal matrix `A = diag(s)`, its Cartesian parts `L` and `H` commute
(`[H, L] = 0`, `main.tex:168`, `main.tex:898`). -/
theorem commute_cartesian_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℂ) :
    Commute (cartesianRealPart (Matrix.diagonal s))
      (cartesianImagPart (Matrix.diagonal s)) := by
  rw [cartesianRealPart_diagonal, cartesianImagPart_diagonal, Commute, SemiconjBy,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1 with x
  ring

/-! ### Arithmetic-Progression Diagonal Matrices -/

/-- The arithmetic-progression sequence `x ↦ a₀ + δ * x` on `n`-bit strings numbered in
little-endian binary via `Cslib.BitString.equivFin` (`main.tex:558-565`, `eq:D-def`). -/
noncomputable def apSeq {n : ℕ} (a₀ δ : ℝ) (x : BitString n) : ℝ :=
  a₀ + δ * ((Cslib.BitString.equivFin n x : ℕ) : ℝ)

/-- Evaluation formula for `apSeq`. -/
theorem apSeq_apply {n : ℕ} (a₀ δ : ℝ) (x : BitString n) :
    apSeq a₀ δ x = a₀ + δ * ((Cslib.BitString.equivFin n x : ℕ) : ℝ) := by
  rfl

/-- The `2^n × 2^n` diagonal matrix `D = ∑_x (a₀ + δ x) |x⟩⟨x|` with arithmetic-progression
diagonal entries (`main.tex:555-565`, `eq:D-def`). -/
noncomputable def apDiagMatrix {n : ℕ} (a₀ δ : ℝ) :
    Matrix (BitString n) (BitString n) ℂ :=
  Matrix.diagonal fun x => (apSeq a₀ δ x : ℂ)

/-- Entry formula for `apDiagMatrix`. -/
theorem apDiagMatrix_apply {n : ℕ} (a₀ δ : ℝ) (y x : BitString n) :
    apDiagMatrix a₀ δ y x = if y = x then (apSeq a₀ δ y : ℂ) else 0 := by
  exact Matrix.diagonal_apply _ y x

/-- Characterization of `apDiagMatrix` as a `Matrix.diagonal`. -/
theorem apDiagMatrix_eq_diagonal {n : ℕ} (a₀ δ : ℝ) :
    apDiagMatrix (n := n) a₀ δ = Matrix.diagonal fun x => (apSeq a₀ δ x : ℂ) := by
  rfl

/-- Arithmetic-progression diagonal matrices with real parameters are Hermitian. -/
theorem apDiagMatrix_isHermitian {n : ℕ} (a₀ δ : ℝ) :
    (apDiagMatrix a₀ δ : Matrix (BitString n) (BitString n) ℂ).IsHermitian :=
  Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun x => by simp)

/-- Arithmetic-progression diagonal matrices with `a₀ ≥ 0` and `δ ≥ 0` are positive semidefinite. -/
theorem apDiagMatrix_posSemidef {n : ℕ} {a₀ δ : ℝ} (ha : 0 ≤ a₀) (hd : 0 ≤ δ) :
    (apDiagMatrix a₀ δ : Matrix (BitString n) (BitString n) ℂ).PosSemidef := by
  rw [apDiagMatrix, Matrix.posSemidef_diagonal_iff]
  intro x
  exact Complex.le_def.mpr
    ⟨by simpa [apSeq] using add_nonneg ha (mul_nonneg hd (Nat.cast_nonneg _)), by simp⟩

/-- Any two arithmetic-progression diagonal matrices commute. -/
theorem commute_apDiagMatrix {n : ℕ} (a₀ δ₁ b₀ δ₂ : ℝ) :
    Commute (apDiagMatrix a₀ δ₁ : Matrix (BitString n) (BitString n) ℂ) (apDiagMatrix b₀ δ₂) := by
  rw [apDiagMatrix, apDiagMatrix, Commute, SemiconjBy, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1 with x
  ring

/-- Complex Laplace variables `s_x = (a₀ + δ_a x) + i (b₀ + δ_b x)` whose real and imaginary parts
independently form arithmetic progressions (`main.tex:148`, `main.tex:374`). -/
noncomputable def apLaplaceVar {n : ℕ} (a₀ δ_a b₀ δ_b : ℝ) (x : BitString n) : ℂ :=
  (apSeq a₀ δ_a x : ℂ) + Complex.I * (apSeq b₀ δ_b x : ℂ)

/-- The Cartesian real part of `diagLaplaceMatrix (apLaplaceVar a₀ δ_a b₀ δ_b)` is
`apDiagMatrix a₀ δ_a`. -/
theorem cartesianRealPart_apLaplaceVar {n : ℕ} (a₀ δ_a b₀ δ_b : ℝ) :
    cartesianRealPart (diagLaplaceMatrix (apLaplaceVar a₀ δ_a b₀ δ_b : BitString n → ℂ)) =
      apDiagMatrix a₀ δ_a := by
  rw [diagLaplaceMatrix, cartesianRealPart_diagonal, apDiagMatrix]
  congr 1 with x
  simp [apLaplaceVar]

/-- The Cartesian imaginary part of `diagLaplaceMatrix (apLaplaceVar a₀ δ_a b₀ δ_b)` is
`apDiagMatrix b₀ δ_b`. -/
theorem cartesianImagPart_apLaplaceVar {n : ℕ} (a₀ δ_a b₀ δ_b : ℝ) :
    cartesianImagPart (diagLaplaceMatrix (apLaplaceVar a₀ δ_a b₀ δ_b : BitString n → ℂ)) =
      apDiagMatrix b₀ δ_b := by
  rw [diagLaplaceMatrix, cartesianImagPart_diagonal, apDiagMatrix]
  congr 1 with x
  simp [apLaplaceVar]

/-! ### Lap-LCHS Kernel, Grids, Block Encoding, and SELECT Operator -/

/-- The exponentially decaying Lap-LCHS kernel
`f(k) = (2 π e^{-2^β} e^{(1 + i k)^β})^{-1}` for `β ∈ (0, 1)` (`main.tex:250-252`). -/
noncomputable def lapLchsKernel (β k : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.exp (-((2 : ℂ) ^ (β : ℂ))) *
    Complex.exp ((1 + Complex.I * (k : ℂ)) ^ (β : ℂ)))⁻¹

/-- Discretized `k`-grid point `k_j = -K + j h_k` for `j ∈ {0, ..., 2^d - 1}`
(`main.tex:259`, `main.tex:534`). -/
noncomputable def gridK {d : ℕ} (K h_k : ℝ) (j : BitString d) : ℝ :=
  -K + ((Cslib.BitString.equivFin d j : ℕ) : ℝ) * h_k

/-- Discretized `t`-grid point `t_l = l h_t` for `l ∈ {0, ..., 2^{d'} - 1}`
(`main.tex:261`, `main.tex:534`). -/
noncomputable def gridT {d' : ℕ} (h_t : ℝ) (l : BitString d') : ℝ :=
  ((Cslib.BitString.equivFin d' l : ℕ) : ℝ) * h_t

/-- Evaluation formula for `gridK`. -/
theorem gridK_apply {d : ℕ} (K h_k : ℝ) (j : BitString d) :
    gridK K h_k j = -K + ((Cslib.BitString.equivFin d j : ℕ) : ℝ) * h_k := by
  rfl

/-- Evaluation formula for `gridT`. -/
theorem gridT_apply {d' : ℕ} (h_t : ℝ) (l : BitString d') :
    gridT h_t l = ((Cslib.BitString.equivFin d' l : ℕ) : ℝ) * h_t := by
  rfl

/-- The Hamiltonian-simulation unitary `U(k, t) = exp(-i t (k L + H))` appearing in Lap-LCHS
(`main.tex:270`, `main.tex:417`). -/
noncomputable def lapLchsUnitary {n : ℕ} (L H : Matrix (BitString n) (BitString n) ℂ)
    (k t : ℝ) : Matrix (BitString n) (BitString n) ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • ((k : ℂ) • L + H))

/-- Characterization of `lapLchsUnitary` as a matrix exponential. -/
theorem lapLchsUnitary_eq {n : ℕ} (L H : Matrix (BitString n) (BitString n) ℂ) (k t : ℝ) :
    lapLchsUnitary L H k t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • ((k : ℂ) • L + H)) := by
  rfl

/-- For any Hermitian matrix `M` and real scalar `θ`, `exp(-i θ M)` is unitary. -/
theorem exp_neg_I_smul_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • M) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_smul, hM.eq]
  have hstar : star (-Complex.I * (θ : ℂ)) = Complex.I * (θ : ℂ) := by
    simp
  rw [hstar]
  have hcomm : Commute ((-Complex.I * (θ : ℂ)) • M) ((Complex.I * (θ : ℂ)) • M) := by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, mul_comm]
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
  have h0 : (-Complex.I * (θ : ℂ)) + Complex.I * (θ : ℂ) = 0 := by ring
  rw [h0, zero_smul, NormedSpace.exp_zero]

/-- For Hermitian matrices `L` and `H` and real `k, t`, `U(k, t) = exp(-i t (k L + H))` is
unitary. -/
theorem lapLchsUnitary_mem_unitaryGroup {n : ℕ} {L H : Matrix (BitString n) (BitString n) ℂ}
    (hL : L.IsHermitian) (hH : H.IsHermitian) (k t : ℝ) :
    lapLchsUnitary L H k t ∈ Matrix.unitaryGroup (BitString n) ℂ := by
  have hLH : ((k : ℂ) • L + H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hL.eq, hH.eq]
    simp
  exact exp_neg_I_smul_mem_unitaryGroup hLH t

/-- Explicit diagonal form of `exp(diag v)` on `ℂ` via `Complex.exp`. -/
theorem exp_diagonal_complex {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun x => Complex.exp (v x)) := by
  rw [Matrix.exp_diagonal]
  congr 1
  ext x
  rw [NormedSpace.exp_eq_tsum_rat, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_rat]
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℚ)⁻¹ • v ^ n)) :=
    (NormedSpace.expSeries_summable' (𝕂 := ℚ) v).congr fun n => by simp
  exact (Pi.hasSum.mp hsum.hasSum x).tsum_eq.symm

/-- For real diagonal matrices `L = diag(a)` and `H = diag(b)`, the Lap-LCHS unitary
`U(k, t) = exp(-i t (k L + H))` is diagonal with entries `e^{-i t (k a_x + b_x)}`. -/
theorem lapLchsUnitary_diagonal {n : ℕ} (a b : BitString n → ℝ) (k t : ℝ) :
    lapLchsUnitary (Matrix.diagonal fun x => (a x : ℂ))
      (Matrix.diagonal fun x => (b x : ℂ)) k t =
      Matrix.diagonal fun x =>
        Complex.exp (-Complex.I * (t : ℂ) * ((k : ℂ) * (a x : ℂ) + (b x : ℂ))) := by
  rw [lapLchsUnitary]
  have hmat : (-Complex.I * (t : ℂ)) •
      ((k : ℂ) • Matrix.diagonal (fun x => (a x : ℂ)) +
        Matrix.diagonal (fun x => (b x : ℂ))) =
      Matrix.diagonal fun x =>
        -Complex.I * (t : ℂ) * ((k : ℂ) * (a x : ℂ) + (b x : ℂ)) := by
    ext y x
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hmat, exp_diagonal_complex]

/-- The discretized Lap-LCHS sum `∑_{j, l} c_j cHat_l U(k_j, t_l)` (`main.tex:264-271`,
`main.tex:416-418`). -/
noncomputable def discretizedLapLchs {d d' n : ℕ} (c : BitString d → ℂ)
    (cHat : BitString d' → ℂ) (K h_k h_t : ℝ)
    (L H : Matrix (BitString n) (BitString n) ℂ) : Matrix (BitString n) (BitString n) ℂ :=
  ∑ j : BitString d, ∑ l : BitString d',
    (c j * cHat l) • lapLchsUnitary L H (gridK K h_k j) (gridT h_t l)

/-- Entry formula for `discretizedLapLchs`. -/
theorem discretizedLapLchs_apply {d d' n : ℕ} (c : BitString d → ℂ)
    (cHat : BitString d' → ℂ) (K h_k h_t : ℝ)
    (L H : Matrix (BitString n) (BitString n) ℂ) (y x : BitString n) :
    discretizedLapLchs c cHat K h_k h_t L H y x =
      ∑ j : BitString d, ∑ l : BitString d',
        c j * cHat l * lapLchsUnitary L H (gridK K h_k j) (gridT h_t l) y x := by
  simp [discretizedLapLchs, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- The top-left block `(⟨0^a| ⊗ I) U (|0^a⟩ ⊗ I)` of a matrix acting on `a` ancilla qubits
and `n` system qubits (`main.tex:192-197`). -/
def topLeftBlock {a n : ℕ}
    (U : Matrix (BitString a × BitString n) (BitString a × BitString n) ℂ) :
    Matrix (BitString n) (BitString n) ℂ :=
  fun y x => U (0, y) (0, x)

/-- Entry formula for `topLeftBlock`. -/
theorem topLeftBlock_apply {a n : ℕ}
    (U : Matrix (BitString a × BitString n) (BitString a × BitString n) ℂ)
    (y x : BitString n) :
    topLeftBlock U y x = U (0, y) (0, x) := by
  rfl

/-- An `(α, a, ε)`-block encoding of a matrix `A` on `n` qubits by a unitary `U` on `a + n` qubits:
`‖A - α (⟨0^a| ⊗ I) U (|0^a⟩ ⊗ I)‖ ≤ ε` in Euclidean operator norm (`main.tex:190-197`). -/
def IsBlockEncoding {a n : ℕ} (α ε : ℝ)
    (U : Matrix.unitaryGroup (BitString a × BitString n) ℂ)
    (A : Matrix (BitString n) (BitString n) ℂ) : Prop :=
  0 ≤ α ∧ 0 ≤ ε ∧
    ‖Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ)
      (A - (α : ℂ) • topLeftBlock U.1)‖ ≤ ε

/-- Characterization of `IsBlockEncoding` without unfolding. -/
theorem isBlockEncoding_iff {a n : ℕ} {α ε : ℝ}
    {U : Matrix.unitaryGroup (BitString a × BitString n) ℂ}
    {A : Matrix (BitString n) (BitString n) ℂ} :
    IsBlockEncoding α ε U A ↔
      0 ≤ α ∧ 0 ≤ ε ∧
        ‖Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ)
          (A - (α : ℂ) • topLeftBlock U.1)‖ ≤ ε := by
  rfl

/-- Exact `(α, a, 0)`-block encoding when `topLeftBlock U = α⁻¹ • A` and `0 < α`. -/
theorem isBlockEncoding_zero_of_eq {a n : ℕ} {α : ℝ} (hα : 0 < α)
    {U : Matrix.unitaryGroup (BitString a × BitString n) ℂ}
    {A : Matrix (BitString n) (BitString n) ℂ}
    (hblock : topLeftBlock U.1 = ((α : ℂ)⁻¹) • A) :
    IsBlockEncoding α 0 U A := by
  refine ⟨hα.le, le_rfl, ?_⟩
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  rw [hblock, smul_smul, mul_inv_cancel₀ hαc, one_smul, sub_self, map_zero, norm_zero]

/-- The two-register `SELECT` operator
`SEL = ∑_{j, l} |j⟩⟨j| ⊗ |l⟩⟨l| ⊗ U(k_j, t_l)` acting on `d + d' + n` qubits
(`main.tex:355`, `main.tex:526`). -/
noncomputable def selectOp {d d' n : ℕ} (K h_k h_t : ℝ)
    (L H : Matrix (BitString n) (BitString n) ℂ) :
    Matrix ((BitString d × BitString d') × BitString n)
      ((BitString d × BitString d') × BitString n) ℂ :=
  fun p q =>
    if p.1 = q.1 then
      lapLchsUnitary L H (gridK K h_k p.1.1) (gridT h_t p.1.2) p.2 q.2
    else 0

/-- Entry formula for `selectOp`. -/
theorem selectOp_apply {d d' n : ℕ} (K h_k h_t : ℝ)
    (L H : Matrix (BitString n) (BitString n) ℂ)
    (j₁ j₂ : BitString d) (l₁ l₂ : BitString d') (y x : BitString n) :
    selectOp K h_k h_t L H ((j₁, l₁), y) ((j₂, l₂), x) =
      if (j₁, l₁) = (j₂, l₂) then
        lapLchsUnitary L H (gridK K h_k j₁) (gridT h_t l₁) y x
      else 0 := by
  rfl

/-- `selectOp` is unitary whenever `L` and `H` are Hermitian. -/
theorem selectOp_mem_unitaryGroup {d d' n : ℕ} (K h_k h_t : ℝ)
    {L H : Matrix (BitString n) (BitString n) ℂ} (hL : L.IsHermitian) (hH : H.IsHermitian) :
    selectOp (d := d) (d' := d') K h_k h_t L H ∈
      Matrix.unitaryGroup ((BitString d × BitString d') × BitString n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨p₁, y⟩ ⟨p₂, x⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [star_eq_conjTranspose, Matrix.conjTranspose_apply, selectOp]
  by_cases hp : p₁ = p₂
  · subst hp
    rw [Finset.sum_eq_single p₁
      (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha.symm]) (by simp)]
    simp only [↓reduceIte]
    have hU := Matrix.mem_unitaryGroup_iff.mp
      (lapLchsUnitary_mem_unitaryGroup hL hH (gridK K h_k p₁.1) (gridT h_t p₁.2))
    have hEntry := congrFun (congrFun hU y) x
    rw [Matrix.mul_apply, Matrix.one_apply] at hEntry
    simp only [star_eq_conjTranspose, Matrix.conjTranspose_apply] at hEntry
    simpa [Prod.mk.injEq] using hEntry
  · have hzero : (∑ a : BitString d × BitString d', ∑ b : BitString n,
        (if p₁ = a then lapLchsUnitary L H (gridK K h_k p₁.1) (gridT h_t p₁.2) y b else 0) *
          star (if p₂ = a then
            lapLchsUnitary L H (gridK K h_k p₂.1) (gridT h_t p₂.2) x b else 0)) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases h1 : p₁ = a
      · subst h1
        simp [Ne.symm hp]
      · simp [h1]
    rw [hzero]
    simp [hp]

/-! ### Elementary Quantum Gates (`Cslib.Quantum.Gate`) -/

private theorem exp_I_mul_conj (φ : ℝ) :
    Complex.exp (Complex.I * (φ : ℂ)) * star (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h0 : Complex.I * (φ : ℂ) + (starRingEnd ℂ) (Complex.I * (φ : ℂ)) = 0 := by
    simp [Complex.conj_I, Complex.conj_ofReal]
  rw [h0, Complex.exp_zero]

private theorem diag_unitary_of_exp_phase {k : ℕ} (θ : (Fin k → Bool) → ℝ) :
    Matrix.diagonal (fun x => Complex.exp (Complex.I * (θ x : ℂ))) ∈
      Matrix.unitaryGroup (Fin k → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1 with x
  exact exp_I_mul_conj (θ x)

/-- The single-qubit phase-shift gate `P(φ) = diag(1, e^{i φ})` (`main.tex:1189`). -/
noncomputable def gateP (φ : ℝ) : Gate 1 :=
  ⟨Matrix.diagonal fun x => Complex.exp (Complex.I * ((if x 0 then φ else 0 : ℝ) : ℂ)),
    diag_unitary_of_exp_phase _⟩

/-- Entry formula for `gateP`. -/
theorem gateP_apply (φ : ℝ) (y x : Fin 1 → Bool) :
    (gateP φ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then (if x 0 then Complex.exp (Complex.I * (φ : ℂ)) else 1) else 0 := by
  change Matrix.diagonal _ y x = _
  rw [Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    cases y 0 <;> simp
  · simp [hyx]

/-- The single-qubit `Z`-rotation gate `R_Z(θ) = exp(-i (θ / 2) Z) = diag(e^{-i θ/2}, e^{i θ/2})`
(`main.tex:903`, `main.tex:1188`). -/
noncomputable def gateRZ (θ : ℝ) : Gate 1 :=
  ⟨Matrix.diagonal fun x =>
      Complex.exp (Complex.I * ((if x 0 then θ / 2 else -(θ / 2) : ℝ) : ℂ)),
    diag_unitary_of_exp_phase _⟩

/-- Entry formula for `gateRZ`. -/
theorem gateRZ_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRZ θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then
        Complex.exp (Complex.I * ((if x 0 then θ / 2 else -(θ / 2) : ℝ) : ℂ))
      else 0 := by
  change Matrix.diagonal _ y x = _
  rw [Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    simp
  · simp [hyx]

/-- Exact exponential identity `R_Z(θ) = exp(-i (θ / 2) Z)`. -/
theorem gateRZ_eq_exp (θ : ℝ) :
    (gateRZ θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) •
        (Cslib.Quantum.Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) := by
  have hZ : (-Complex.I * ((θ / 2 : ℝ) : ℂ)) •
      (Cslib.Quantum.Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Matrix.diagonal fun x : Fin 1 → Bool =>
        Complex.I * ((if x 0 then θ / 2 else -(θ / 2) : ℝ) : ℂ) := by
    ext y x
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Cslib.Quantum.Gate.pauliZ_apply,
      Matrix.diagonal_apply, if_congr heq rfl rfl]
    by_cases h : y 0 = x 0
    · rw [h]; cases x 0 <;> simp
    · simp [h]
  rw [hZ, exp_diagonal_complex]
  rfl

/-- The single-qubit `Y`-rotation gate `R_Y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`
(`main.tex:989-994`). -/
noncomputable def gateRY (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ)
      else if y 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
    let eqv : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (Real.cos (θ / 2) : ℂ)
          else if y 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)) *
        star (if x 0 = z 0 then (Real.cos (θ / 2) : ℂ)
          else if x 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ))) =
        ∑ b : Bool,
          (if y 0 = b then (Real.cos (θ / 2) : ℂ)
            else if y 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)) *
          star (if x 0 = b then (Real.cos (θ / 2) : ℂ)
            else if x 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)) :=
      Fintype.sum_equiv eqv _ _ fun _ => rfl
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [hsum, Fintype.sum_bool, if_congr heq rfl rfl]
    have htrig : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    have hsc : star (Real.cos (θ / 2) : ℂ) = (Real.cos (θ / 2) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hss : star (Real.sin (θ / 2) : ℂ) = (Real.sin (θ / 2) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    cases y 0 <;> cases x 0 <;>
      simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, star_neg, hsc, hss]
    · linear_combination htrig
    · ring
    · ring
    · linear_combination htrig⟩

/-- Entry formula for `gateRY`. -/
theorem gateRY_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRY θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ)
      else if y 0 then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ) := by
  rfl

/-- Transpose of `R_Y(θ)` is `R_Y(-θ)` (`main.tex:985`, `main.tex:1018`). -/
theorem gateRY_transpose (θ : ℝ) :
    (gateRY θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᵀ =
      (gateRY (-θ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext y x
  simp only [Matrix.transpose_apply, gateRY_apply, neg_div, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  cases y 0 <;> cases x 0 <;> simp

/-- The single-qubit `X`-rotation gate
`R_X(θ) = [[cos(θ/2), -i sin(θ/2)], [-i sin(θ/2), cos(θ/2)]]` (`main.tex:973`, `main.tex:1008`). -/
noncomputable def gateRX (θ : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ)
      else -Complex.I * (Real.sin (θ / 2) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
    let eqv : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum : (∑ z : Fin 1 → Bool,
        (if y 0 = z 0 then (Real.cos (θ / 2) : ℂ)
          else -Complex.I * (Real.sin (θ / 2) : ℂ)) *
        star (if x 0 = z 0 then (Real.cos (θ / 2) : ℂ)
          else -Complex.I * (Real.sin (θ / 2) : ℂ))) =
        ∑ b : Bool,
          (if y 0 = b then (Real.cos (θ / 2) : ℂ)
            else -Complex.I * (Real.sin (θ / 2) : ℂ)) *
          star (if x 0 = b then (Real.cos (θ / 2) : ℂ)
            else -Complex.I * (Real.sin (θ / 2) : ℂ)) :=
      Fintype.sum_equiv eqv _ _ fun _ => rfl
    have heq : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
    rw [hsum, Fintype.sum_bool, if_congr heq rfl rfl]
    have htrig : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    have hsc : star (Real.cos (θ / 2) : ℂ) = (Real.cos (θ / 2) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hsis : star (-Complex.I * (Real.sin (θ / 2) : ℂ)) =
        Complex.I * (Real.sin (θ / 2) : ℂ) := by
      rw [Complex.star_def, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
    cases y 0 <;> cases x 0 <;>
      simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, hsc, hsis]
    · linear_combination htrig - Complex.I_sq * (Real.sin (θ / 2) : ℂ) ^ 2
    · ring
    · ring
    · linear_combination htrig - Complex.I_sq * (Real.sin (θ / 2) : ℂ) ^ 2⟩

/-- Entry formula for `gateRX`. -/
theorem gateRX_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRX θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ)
      else -Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rfl

/-- Two-qubit controlled phase-shift gate `C-P(φ) = diag(1, 1, 1, e^{i φ})` built via
`Cslib.Quantum.Gate.controlled` (`main.tex:907`). -/
noncomputable def ctrlGateP (φ : ℝ) : Gate 2 :=
  Cslib.Quantum.Gate.controlled (gateP φ)

/-- Entry formula for `ctrlGateP`. -/
theorem ctrlGateP_apply (φ : ℝ) (y x : Fin 2 → Bool) :
    (ctrlGateP φ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = x then (if x 0 && x 1 then Complex.exp (Complex.I * (φ : ℂ)) else 1) else 0 := by
  rw [ctrlGateP, Cslib.Quantum.Gate.controlled_apply, gateP_apply]
  have hyx : (y = x) ↔ y 0 = x 0 ∧ y 1 = x 1 := by
    simp only [funext_iff, Fin.forall_fin_two, Fin.isValue]
  have heq1 : ((fun _ : Fin 1 => y 1) = fun _ => x 1) ↔ y 1 = x 1 :=
    ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  rw [if_congr hyx rfl rfl, if_congr heq1 rfl rfl]
  cases y 0 <;> cases x 0 <;> cases y 1 <;> cases x 1 <;> simp

/-- Two-qubit controlled `Z`-rotation gate `C-R_Z(θ)` built via
`Cslib.Quantum.Gate.controlled` (`main.tex:908`). -/
noncomputable def ctrlGateRZ (θ : ℝ) : Gate 2 :=
  Cslib.Quantum.Gate.controlled (gateRZ θ)

/-- Entry formula for `ctrlGateRZ`. -/
theorem ctrlGateRZ_apply (θ : ℝ) (y x : Fin 2 → Bool) :
    (ctrlGateRZ θ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = x then
        if x 0 then Complex.exp (Complex.I * ((if x 1 then θ / 2 else -(θ / 2) : ℝ) : ℂ))
        else 1
      else 0 := by
  rw [ctrlGateRZ, Cslib.Quantum.Gate.controlled_apply, gateRZ_apply]
  have hyx : (y = x) ↔ y 0 = x 0 ∧ y 1 = x 1 := by
    simp only [funext_iff, Fin.forall_fin_two, Fin.isValue]
  have heq1 : ((fun _ : Fin 1 => y 1) = fun _ => x 1) ↔ y 1 = x 1 :=
    ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  rw [if_congr hyx rfl rfl, if_congr heq1 rfl rfl]
  cases y 0 <;> cases x 0 <;> cases y 1 <;> cases x 1 <;> simp

/-- Three-qubit doubly-controlled `Z`-rotation gate `CC-R_Z(θ)`, controlled on qubits `0` and `1`
and targeting qubit `2` (`main.tex:908`). -/
noncomputable def ccGateRZ (θ : ℝ) : Gate 3 :=
  ⟨Matrix.diagonal fun x =>
      Complex.exp (Complex.I *
        ((if x 0 && x 1 then (if x 2 then θ / 2 else -(θ / 2)) else 0 : ℝ) : ℂ)),
    diag_unitary_of_exp_phase _⟩

/-- Entry formula for `ccGateRZ`. -/
theorem ccGateRZ_apply (θ : ℝ) (y x : Fin 3 → Bool) :
    (ccGateRZ θ : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) y x =
      if y = x then
        if x 0 && x 1 then
          Complex.exp (Complex.I * ((if x 2 then θ / 2 else -(θ / 2) : ℝ) : ℂ))
        else 1
      else 0 := by
  change Matrix.diagonal _ y x = _
  rw [Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    by_cases hc : (y 0 && y 1) = true
    · simp [hc]
    · simp [hc]
  · simp [hyx]

end Papers.arxiv_2512_17980
