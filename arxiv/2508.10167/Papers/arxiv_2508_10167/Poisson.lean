module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Trabelsi, "From Symmetric Toeplitz
   Hamiltonians to Quantum Circuits", arXiv:2508.10167, https://arxiv.org/abs/2508.10167.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2508_10167.CircuitSynthesis
public import Papers.arxiv_2508_10167.Decomposition
public import Papers.arxiv_2508_10167.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-!
# Quantum Circuit for the 1D Discrete Poisson Equation and Witnesses (`arXiv:2508.10167`)

Formalization of Section 3 (`main.tex:297-354`) of Rayan Trabelsi,
*"From Symmetric Toeplitz Hamiltonians to Quantum Circuits"* (`arXiv:2508.10167`), together with
joint intended-domain non-vacuity witnesses on `n = 3` (`8 × 8` matrices).

## Main definitions

* `poissonCoeffs`, `poissonMatrix`: the 1D discrete Dirichlet Laplacian / Poisson matrix
  $\mathcal{L} = \frac{1}{\Delta x^2} \mathrm{tridiag}(-1, 2, -1)$ (`main.tex:305-314`).
* `poissonDiagPart`, `poissonOffDiagPart`: the commuting decomposition
  $\mathcal{L} = \mathcal{L}_0 + \mathcal{L}_1$ (`main.tex:316-333`).
* `poissonTrotterStep`: one Trotter step of the repaired circuit for $e^{-i \mathcal{L}_1 t}$
  with rotation angle $-2 t / (v \Delta x^2)$ (`main.tex:341-353`).

## Main results

* `poissonMatrix_apply_diag`, `poissonMatrix_apply_superdiag`, `poissonMatrix_apply_subdiag`,
  `poissonMatrix_apply_offband`: explicit tridiagonal entry characterization of $\mathcal{L}$.
* `poissonMatrix_isBandedSymmetricToeplitz`: $\mathcal{L}$ is banded symmetric Toeplitz with
  bandwidth $b = 1$ for $n \ge 2$ (`main.tex:315`).
* `poissonMatrix_eq_diag_add_offDiag`, `commute_poissonDiagPart_offDiagPart`,
  `exp_poissonMatrix_eq_mul`: commuting factorization
  $e^{-i \mathcal{L} t} = e^{-i \mathcal{L}_0 t} e^{-i \mathcal{L}_1 t}$ (`main.tex:316`).
* `exp_poissonDiagPart_eq_global_phase`, `norm_poissonGlobalPhase_eq_one`:
  $e^{-i \mathcal{L}_0 t} = e^{-i 2 t / \Delta x^2} I$ is a unit-modulus global phase
  (`main.tex:334`).
* `poissonOffDiagPart_decomp`, `poissonOffDiagPart_decomp_n1`: Theorem 1 decomposition of
  $\mathcal{L}_1$ for $n \ge 2$ (`main.tex:337`, repaired conjugation $P^{-1} E_1 P$) and $n = 1$.
* `tendsto_poisson_offDiag_trotter`, `tendsto_poisson_full_trotter`: convergence of the $v$-step
  repaired circuit to $e^{-i \mathcal{L}_1 t}$ and (up to global phase) $e^{-i \mathcal{L} t}$
  (`main.tex:341-353`).
* `poisson_literal_inner_eq_one`: shows that the literal inner subcircuit drawn in
  `main.tex:347-351` collapses to the identity.
* `main_theorems_nonvacuity_witness`: concrete joint non-vacuity witness on `n = 3` (`8 × 8`).
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2508_10167

/-! ### 1. 1D Discrete Poisson Matrix and Commuting Splitting (Section 3) -/

section PoissonEquation

/-- Diagonal coefficients of the 1D discrete Poisson matrix $\mathcal{L}$ (`main.tex:307-314`):
`a 0 = 2 / dx ^ 2`, `a 1 = -1 / dx ^ 2`, and `a k = 0` for `k ≥ 2`. -/
noncomputable def poissonCoeffs (dx : ℝ) : ℕ → ℝ
  | 0 => 2 / dx ^ 2
  | 1 => -1 / dx ^ 2
  | _ + 2 => 0

/-- The `2 ^ n × 2 ^ n` 1D discrete Poisson matrix
$\mathcal{L} = \frac{1}{\Delta x^2} \mathrm{tridiag}(-1, 2, -1)$ (`main.tex:305-314`). -/
noncomputable def poissonMatrix (n : ℕ) (dx : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  symmToeplitz (2 ^ n) (poissonCoeffs dx)

/-- Diagonal part $\mathcal{L}_0 = M_0 = \frac{2}{\Delta x^2} I$ (`main.tex:318-324`). -/
noncomputable def poissonDiagPart (n : ℕ) (dx : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  diagComponent n (poissonCoeffs dx) 0

/-- Off-diagonal part $\mathcal{L}_1 = M_1$ (`main.tex:326-332`). -/
noncomputable def poissonOffDiagPart (n : ℕ) (dx : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  diagComponent n (poissonCoeffs dx) 1

/-- Diagonal entry evaluation of `poissonMatrix n dx`: `ℒ i i = 2 / dx ^ 2`. -/
theorem poissonMatrix_apply_diag (n : ℕ) (dx : ℝ) (i : Fin (2 ^ n)) :
    poissonMatrix n dx i i = ((2 / dx ^ 2 : ℝ) : ℂ) := by
  rw [poissonMatrix, symmToeplitz_apply, Nat.dist_self]
  rfl

/-- Superdiagonal entry evaluation of `poissonMatrix n dx`: `ℒ i (i + 1) = -1 / dx ^ 2`. -/
theorem poissonMatrix_apply_superdiag (n : ℕ) (dx : ℝ) {r c : Fin (2 ^ n)}
    (h : r.val + 1 = c.val) :
    poissonMatrix n dx r c = ((-1 / dx ^ 2 : ℝ) : ℂ) := by
  rw [poissonMatrix, symmToeplitz_apply]
  have hd : Nat.dist r.val c.val = 1 := by rw [Nat.dist]; omega
  rw [hd]
  rfl

/-- Subdiagonal entry evaluation of `poissonMatrix n dx`: `ℒ (j + 1) j = -1 / dx ^ 2`. -/
theorem poissonMatrix_apply_subdiag (n : ℕ) (dx : ℝ) {r c : Fin (2 ^ n)}
    (h : c.val + 1 = r.val) :
    poissonMatrix n dx r c = ((-1 / dx ^ 2 : ℝ) : ℂ) := by
  rw [poissonMatrix, symmToeplitz_apply]
  have hd : Nat.dist r.val c.val = 1 := by rw [Nat.dist]; omega
  rw [hd]
  rfl

/-- Off-band vanishing of `poissonMatrix n dx`: `ℒ r c = 0` whenever `|r - c| ≥ 2`. -/
theorem poissonMatrix_apply_offband (n : ℕ) (dx : ℝ) {r c : Fin (2 ^ n)}
    (h : 2 ≤ Nat.dist r.val c.val) :
    poissonMatrix n dx r c = 0 := by
  rw [poissonMatrix, symmToeplitz_apply]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h
  rw [hk]
  simp [poissonCoeffs]

/-- The 1D discrete Poisson matrix is a banded symmetric Toeplitz matrix with bandwidth `b = 1`
for every `n ≥ 2` (`main.tex:315`). -/
theorem poissonMatrix_isBandedSymmetricToeplitz {n : ℕ} (hn : 2 ≤ n) (dx : ℝ) :
    IsBandedSymmetricToeplitz (poissonMatrix n dx) 1 := by
  refine symmToeplitz_isBandedSymmetricToeplitz (2 ^ n) 1 (poissonCoeffs dx) ?_ ?_
  · have : 4 ≤ 2 ^ n := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    omega
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
    rfl

/-- Splitting $\mathcal{L} = \mathcal{L}_0 + \mathcal{L}_1$ (`main.tex:316`). -/
theorem poissonMatrix_eq_diag_add_offDiag {n : ℕ} (hn : 1 ≤ n) (dx : ℝ) :
    poissonMatrix n dx = poissonDiagPart n dx + poissonOffDiagPart n dx := by
  rw [poissonMatrix, symmToeplitz_eq_sum_diagComponent, poissonDiagPart, poissonOffDiagPart]
  have h2 : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  let k0 : Fin (2 ^ n) := ⟨0, by omega⟩
  let k1 : Fin (2 ^ n) := ⟨1, by omega⟩
  have hne : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
  have hsub : ({k0, k1} : Finset (Fin (2 ^ n))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne]
  · intro k _ hnot
    have hk2 : 2 ≤ k.val := by
      by_contra hlt
      apply hnot
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have : k.val = 0 ∨ k.val = 1 := by omega
      rcases this with h0 | h1
      · left; exact Fin.ext h0
      · right; exact Fin.ext h1
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk2
    ext r c
    simp [diagComponent_apply, hm, poissonCoeffs]

/-- Explicit scalar form $\mathcal{L}_0 = \frac{2}{\Delta x^2} I$ (`main.tex:318-324`). -/
theorem poissonDiagPart_eq_smul_one (n : ℕ) (dx : ℝ) :
    poissonDiagPart n dx = ((2 / dx ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  rw [poissonDiagPart, diagComponent_zero]
  rfl

/-- Commutativity $[\mathcal{L}_0, \mathcal{L}_1] = 0$ (`main.tex:316`). -/
theorem commute_poissonDiagPart_offDiagPart (n : ℕ) (dx : ℝ) :
    Commute (poissonDiagPart n dx) (poissonOffDiagPart n dx) := by
  rw [poissonDiagPart_eq_smul_one]
  exact (Commute.one_left _).smul_left _

/-- Exact factorization $e^{-i \mathcal{L} t} = e^{-i \mathcal{L}_0 t} e^{-i \mathcal{L}_1 t}$
(`main.tex:316`). -/
theorem exp_poissonMatrix_eq_mul {n : ℕ} (hn : 1 ≤ n) (dx t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • poissonMatrix n dx) =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • poissonDiagPart n dx) *
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • poissonOffDiagPart n dx) := by
  rw [poissonMatrix_eq_diag_add_offDiag hn dx, smul_add]
  exact Matrix.exp_add_of_commute _ _
    (((commute_poissonDiagPart_offDiagPart n dx).smul_left _).smul_right _)

/-- Global phase factor `exp (-i 2 t / dx ^ 2)` generated by $\mathcal{L}_0$ (`main.tex:334`). -/
noncomputable def poissonGlobalPhase (dx t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((2 * t / dx ^ 2 : ℝ) : ℂ))

/-- The global phase has unit modulus (`‖poissonGlobalPhase dx t‖ = 1`). -/
theorem norm_poissonGlobalPhase_eq_one (dx t : ℝ) :
    ‖poissonGlobalPhase dx t‖ = 1 := by
  rw [poissonGlobalPhase]
  have hmul : -Complex.I * ((2 * t / dx ^ 2 : ℝ) : ℂ) =
      ((-(2 * t / dx ^ 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hmul]
  exact Complex.norm_exp_ofReal_mul_I _

/-- $e^{-i \mathcal{L}_0 t}$ is a global scalar phase (`main.tex:334`):
$e^{-i \mathcal{L}_0 t} = e^{-i 2 t / \Delta x^2} I$. -/
theorem exp_poissonDiagPart_eq_global_phase (n : ℕ) (dx t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • poissonDiagPart n dx) =
      poissonGlobalPhase dx t • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  rw [poissonDiagPart_eq_smul_one, smul_smul]
  have hcoeff : -Complex.I * (t : ℂ) * ((2 / dx ^ 2 : ℝ) : ℂ) =
      -Complex.I * ((2 * t / dx ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcoeff]
  have hdiag : (-Complex.I * ((2 * t / dx ^ 2 : ℝ) : ℂ)) •
      (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
      Matrix.diagonal (fun _ : Fin (2 ^ n) ↦ -Complex.I * ((2 * t / dx ^ 2 : ℝ) : ℂ)) := by
    ext r c
    by_cases hrc : r = c <;> simp [hrc]
  rw [hdiag, Matrix.exp_diagonal]
  ext r c
  by_cases hrc : r = c
  · subst hrc
    simp [poissonGlobalPhase, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  · simp [hrc]

/-! ### 2. Theorem 1 Application and Quantum Circuit Convergence for $\mathcal{L}_1$ -/

/-- Decomposition of $\mathcal{L}_1$ for `n ≥ 2` via Theorem 1 (`main.tex:337`, with repaired
conjugation $P^{-1} E_1 P$ and $E_1$ in place of the typographical $R_1$):
$\mathcal{L}_1 = \frac{-1}{\Delta x^2} (I^{\otimes (n - 1)} \otimes X + P^{-1} E_1 P)$. -/
theorem poissonOffDiagPart_decomp {n : ℕ} (hn : 2 ≤ n) (dx : ℝ) :
    poissonOffDiagPart n dx =
      ((-1 / dx ^ 2 : ℝ) : ℂ) •
        (pauliXAt n 0 + (cyclicDecMat n)⁻¹ * truncOp n 0 * cyclicDecMat n) := by
  have h := theorem1_sub_top_bit (n := n) (m := 0) (by omega) (poissonCoeffs dx)
  simpa [poissonOffDiagPart, poissonCoeffs] using h

/-- Special case `n = 1` (`2 × 2` system): $\mathcal{L}_1 = \frac{-1}{\Delta x^2} X$ directly by
Case 1 of Theorem 1. -/
theorem poissonOffDiagPart_decomp_n1 (dx : ℝ) :
    poissonOffDiagPart 1 dx = ((-1 / dx ^ 2 : ℝ) : ℂ) • pauliXAt 1 0 := by
  have h := theorem1_top_bit (n := 1) (by omega) (poissonCoeffs dx)
  simpa [poissonOffDiagPart, poissonCoeffs] using h

/-- One Trotter step of the repaired quantum circuit for the 1D discrete Poisson off-diagonal
Hamiltonian $\mathcal{L}_1$ (`main.tex:341-353`), using rotation angle `-2 t / (v Δx²)`. -/
noncomputable def poissonTrotterStep (n : ℕ) (dx t : ℝ) (v : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  theorem1TrotterStep n 0 (-(t / ((v : ℝ) * dx ^ 2)))

/-- Convergence of the `v`-step repaired Poisson quantum circuit to $e^{-i \mathcal{L}_1 t}$ as
`v → ∞` (`main.tex:341-353`). -/
theorem tendsto_poisson_offDiag_trotter {n : ℕ} (hn : 2 ≤ n) (dx t : ℝ) :
    Filter.Tendsto
      (fun v : ℕ ↦ (poissonTrotterStep n dx t v) ^ v)
      Filter.atTop
      (𝓝 (NormedSpace.exp ((-Complex.I * (t : ℂ)) • poissonOffDiagPart n dx))) := by
  have h := tendsto_theorem1_trotter_circuit (n := n) (m := 0) (by omega) (poissonCoeffs dx) t
  have hangle : ∀ v : ℕ, t / (v : ℝ) * poissonCoeffs dx 1 = -(t / ((v : ℝ) * dx ^ 2)) := by
    intro v
    simp only [poissonCoeffs]
    ring
  simpa [poissonTrotterStep, poissonOffDiagPart, hangle] using h

/-- Convergence of the `v`-step repaired Poisson quantum circuit (multiplied by the global phase
`poissonGlobalPhase dx t`) to the full Poisson evolution $e^{-i \mathcal{L} t}$
(`main.tex:316, 334, 341`). -/
theorem tendsto_poisson_full_trotter {n : ℕ} (hn : 2 ≤ n) (dx t : ℝ) :
    Filter.Tendsto
      (fun v : ℕ ↦ poissonGlobalPhase dx t • (poissonTrotterStep n dx t v) ^ v)
      Filter.atTop
      (𝓝 (NormedSpace.exp ((-Complex.I * (t : ℂ)) • poissonMatrix n dx))) := by
  rw [exp_poissonMatrix_eq_mul (by omega) dx t, exp_poissonDiagPart_eq_global_phase,
    Matrix.smul_mul, Matrix.one_mul]
  exact (tendsto_poisson_offDiag_trotter hn dx t).const_smul (poissonGlobalPhase dx t)

/-- Counterexample for the literal inner subcircuit in the Poisson diagram (`main.tex:347-351`):
replacing `E_1`'s circuit with `MCX · R_x(2 θ) · MCX · R_x(-2 θ)` collapses identically to `1`. -/
theorem poisson_literal_inner_eq_one {n : ℕ} (hn : 2 ≤ n) (dx t : ℝ) (v : ℕ) :
    fig1LiteralInner n 0 (-(t / ((v : ℝ) * dx ^ 2))) = 1 :=
  fig1_literal_inner_eq_one (by omega) _

end PoissonEquation

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete intended-domain joint non-vacuity witness on `n = 3` (`8 × 8` matrices, `N = 8`):
simultaneously exhibits a nontrivial banded symmetric Toeplitz Hamiltonian (`poissonMatrix 3 (1/2)`,
bandwidth `1`, nonzero diagonal `8` and off-diagonal `-4`), non-commuting Theorem 1 summands
for `m = 0` and `m = 1`, exact Theorem 2 congruence-class cancellation and Trotter-free circuit
synthesis for `j = 2` (`C_2 = {2, 6}`), and exact repaired circuit synthesis for `E_1`. -/
theorem main_theorems_nonvacuity_witness :
    let dx : ℝ := 1 / 2
    let a : ℕ → ℝ := fun k ↦ if k ∈ congruenceClass 3 2 then 3 else poissonCoeffs dx k
    IsBandedSymmetricToeplitz (poissonMatrix 3 dx) 1 ∧
      poissonMatrix 3 dx ⟨0, by omega⟩ ⟨0, by omega⟩ = (8 : ℂ) ∧
      poissonMatrix 3 dx ⟨0, by omega⟩ ⟨1, by omega⟩ = (-4 : ℂ) ∧
      ¬ Commute (pauliXAt 3 0) ((cyclicDecMat 3 ^ 1)⁻¹ * truncOp 3 0 * cyclicDecMat 3 ^ 1) ∧
      diagComponent 3 (poissonCoeffs dx) (2 ^ 0) =
        ((-4 : ℝ) : ℂ) •
          (pauliXAt 3 0 + (cyclicDecMat 3 ^ 1)⁻¹ * truncOp 3 0 * cyclicDecMat 3 ^ 1) ∧
      (∀ k ∈ congruenceClass 3 2, a k = a (2 ^ (2 - 1))) ∧
      congruenceHamiltonian 3 2 a = (3 : ℂ) • factoredCongruenceOp 3 2 ∧
      NormedSpace.exp ((-Complex.I * (1 : ℂ)) • congruenceHamiltonian 3 2 a) =
        fig2RepairedCircuit 3 2 (1 * 3 * (2 : ℝ) ^ (3 - 2 + 1)) ∧
      NormedSpace.exp ((-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • truncOp 3 0) =
        fig1RepairedInnerMcz 3 0 (Real.pi / 2) ∧
      fig1LiteralInner 3 0 (Real.pi / 2) ≠
        NormedSpace.exp ((-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • truncOp 3 0) := by
  intro dx a
  have hmem : 2 ∈ congruenceClass 3 2 := by
    simpa using two_pow_pred_mem_congruenceClass (n := 3) (j := 2) (by omega) (by omega)
  have hconst : ∀ k ∈ congruenceClass 3 2, a k = a (2 ^ (2 - 1)) := by
    intro k hk
    simp [a, hk, hmem]
  have ha2 : a 2 = 3 := by
    simp [a, hmem]
  refine ⟨poissonMatrix_isBandedSymmetricToeplitz (by omega) dx, ?_, ?_,
    not_commute_pauliXAt_conj_truncOp (n := 3) (m := 0) (by omega), ?_,
    hconst, ?_, ?_, exp_truncOp_eq_mcz_circuit (n := 3) (m := 0) (by omega) (Real.pi / 2),
    fig1_literal_inner_ne_exp_truncOp (n := 3) (m := 0) (by omega)
      (by rw [Real.sin_pi_div_two]; exact one_ne_zero)⟩
  · simp only [poissonMatrix, symmToeplitz_apply, Nat.dist_self, poissonCoeffs, dx]
    norm_num
  · simp only [poissonMatrix, symmToeplitz_apply, Nat.dist, poissonCoeffs, dx]
    norm_num
  · have h := theorem1_sub_top_bit (n := 3) (m := 0) (by omega) (poissonCoeffs dx)
    have hcoeff : poissonCoeffs dx 1 = -4 := by
      simp only [poissonCoeffs, dx]; norm_num
    simpa [hcoeff] using h
  · have h := congruenceHamiltonian_eq_factored (n := 3) (j := 2) (by omega) (by omega) a hconst
    simpa [ha2] using h
  · have h := congruenceEvolution_eq_repaired_fig2_circuit (n := 3) (j := 2) (by omega) (by omega)
      a hconst 1
    simpa [ha2] using h

end NonVacuityWitnesses

end Papers.arxiv_2508_10167
