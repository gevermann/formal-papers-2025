module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiuhua Hu, Daniel Appelö, and Yingda Cheng,
   "Arbitrary High Order Low-rank Completely Positive and Trace Preserving (CPTP) Schemes for
   Lindblad Equations with Time-dependent Hamiltonian", arXiv:2511.12012 (v1),
   https://arxiv.org/abs/2511.12012. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2511_12012.NestedPicardScheme

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Single-Qubit Amplification Matrices and Pure-Decay Stability Analysis

This module formalizes the vectorized superoperator framework and Section 3.1
(`\label{sec:teste1s}`)
of Hu, Appelö, and Cheng (`arXiv:2511.12012v1`), deriving exact $4 \times 4$ amplification
matrices, eigenvalue characterizations, and stability regions for first- through fourth-order
Nested Picard Iterative (NPI) schemes on the single-qubit pure-decay test equation:

1. **Superoperator vectorization and upper-triangular amplification matrices**: row-major
   vectorization equivalence `vecMat : Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℂ] (Fin 4 → ℂ)`, superoperator
   matrix representation `superopMatrix`, upper-triangular $4 \times 4$ template `ampMat c03 c33 u`,
   characteristic polynomial factorization `charpoly_ampMat`, spectral stability equivalence
   `ampMat_spectral_stable_iff`, and single-step NPI amplification composition
   `superopMatrix_npiStepSuperop_qubit`.
2. **Single-qubit pure-decay test equation (`Section 3.1`, `\label{sec:teste1s}`)**: for
   $H = \omega |1\rangle\langle 1|$ and $L = T^{-1/2} |0\rangle\langle 1|$ with $T > 0$, we derive
   the continuous superoperator matrix (`superopMatrix_qubitDecay_continuous`), compute the exact
   $4 \times 4$ amplification matrices for all first-, second- (all 8 explicit/implicit flow
   combinations), third- (Gauss–Radau), and fourth-order (Gauss–Legendre) schemes, prove explicit
   stability inequalities, and prove unconditional A-stability for all implicit flow choices
   (including the $(2,2)$-Padé identity and modulus bound for `gammaAux 1`).

## Main declarations

- `vecMat`, `superopMatrix`, `ampMat`, `charpoly_ampMat`, `ampMat_spectral_stable_iff`,
  `superopMatrix_npiStepSuperop_qubit`
- `alphaAux`, `betaAux`, `gammaAux`, `deltaAux`, `norm_alphaAux_one_le_one`,
  `norm_betaAux_one_le_one`, `gammaAux_one_eq_pade22`, `norm_gammaAux_one_le_one`,
  `flowForwardEuler_diagQubit`, `flowBackwardEuler_diagQubit`, `flowExplicitMidpoint_diagQubit`,
  `flowImplicitMidpoint_diagQubit`, `flowKuttaRK3_diagQubit`, `flowClassicalRK4_diagQubit`,
  `flowMagnusPade4_diagQubit`
- `qubitHam`, `qubitDecayOp`, `decayAlphaJ`, `krausJumpMap_qubitDecay_eq_qubitRateJumps`,
  `superopMatrix_qubitDecay_continuous`, `charpoly_superopMatrix_qubitDecay_continuous`,
  `mem_roots_charpoly_qubitDecay_continuous_iff`, `re_nonpos_of_mem_roots_qubitDecay_continuous`,
  `superopMatrix_decayOrder1`, `decayOrder1_explicit_stable_iff`,
  `decayOrder1_implicit_unconditionally_stable`, `superopMatrix_decayOrder2`,
  `decayOrder2_explicit_stable_iff`, `decayOrder2_implicit_unconditionally_stable`,
  `superopMatrix_decayOrder3`, `decayOrder3_explicit_stable_iff`,
  `decayOrder3_implicit_unconditionally_stable`,
  `superopMatrix_decayOrder4`, `decayOrder4_explicit_stable_iff`,
  `decayOrder4_implicit_unconditionally_stable`

## Source correspondence

Cites `KrausKing_NestedPicardIteration.tex`:
- Section 2.3 & Section 3.1 (`\label{sec:teste1s}`, lines 167–381): `flowForwardEuler_diagQubit`,
  `flowBackwardEuler_diagQubit`, `flowExplicitMidpoint_diagQubit`, `flowImplicitMidpoint_diagQubit`,
  `flowKuttaRK3_diagQubit`, `flowClassicalRK4_diagQubit`, `flowMagnusPade4_diagQubit`,
  `qubitHam`, `qubitDecayOp`, `decayAlphaJ`, `alphaAux`, `betaAux`, `gammaAux`, `deltaAux`,
  `superopMatrix_qubitDecay_continuous`, `charpoly_superopMatrix_qubitDecay_continuous`,
  `mem_roots_charpoly_qubitDecay_continuous_iff`, `re_nonpos_of_mem_roots_qubitDecay_continuous`,
  `superopMatrix_decayOrder1`, `decayOrder1_explicit_stable_iff`,
  `decayOrder1_implicit_unconditionally_stable`, `superopMatrix_decayOrder2`,
  `decayOrder2_explicit_stable_iff`, `decayOrder2_implicit_unconditionally_stable`,
  `superopMatrix_decayOrder3`, `decayOrder3_explicit_stable_iff`,
  `decayOrder3_implicit_unconditionally_stable`,
  `superopMatrix_decayOrder4`, `decayOrder4_explicit_stable_iff`,
  `decayOrder4_implicit_unconditionally_stable`.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2511_12012

/-! ### Vectorization, $4 \times 4$ Superoperator Matrices, and Spectral Stability -/

section VectorizationAndTemplate

/-- Row-major vectorization $\rho \mapsto (\rho_{00}, \rho_{01}, \rho_{10}, \rho_{11})^T$ of a
$2 \times 2$ complex matrix. -/
def vecMat : Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toFun ρ := ![ρ 0 0, ρ 0 1, ρ 1 0, ρ 1 1]
  map_add' ρ₁ ρ₂ := by ext i; fin_cases i <;> simp
  map_smul' c ρ := by ext i; fin_cases i <;> simp
  invFun v := Matrix.of ![![v 0, v 1], ![v 2, v 3]]
  left_inv ρ := by ext i j; fin_cases i <;> fin_cases j <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

theorem vecMat_apply (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    vecMat ρ = ![ρ 0 0, ρ 0 1, ρ 1 0, ρ 1 1] := rfl

theorem vecMat_symm_apply (v : Fin 4 → ℂ) :
    vecMat.symm v = Matrix.of ![![v 0, v 1], ![v 2, v 3]] := rfl

/-- Matrix representation of a linear superoperator
$\Phi \in \mathrm{End}_{\mathbb{C}}(M_2(\mathbb{C}))$ in the row-major basis `vecMat`. -/
def superopMatrix (Φ : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ)) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix (Pi.basisFun ℂ (Fin 4)) (Pi.basisFun ℂ (Fin 4)) (vecMat.conj Φ)

/-- If `vecMat (Φ ρ) = M *ᵥ vecMat ρ` for every $2 \times 2$ matrix $\rho$, then
`superopMatrix Φ = M`. -/
theorem superopMatrix_eq_of_apply {Φ : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ)}
    {M : Matrix (Fin 4) (Fin 4) ℂ}
    (h : ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, vecMat (Φ ρ) = M *ᵥ vecMat ρ) :
    superopMatrix Φ = M := by
  ext i j
  have hv := congrFun (h (vecMat.symm (Pi.single j 1))) i
  simpa [superopMatrix, LinearMap.toMatrix_apply, LinearEquiv.conj_apply, mulVec_single] using hv

/-- Upper-triangular $4 \times 4$ amplification matrix template
$\begin{pmatrix} 1 & 0 & 0 & c_{03} \\ 0 & \bar{u} & 0 & 0 \\ 0 & 0 & u & 0 \\
0 & 0 & 0 & c_{33} \end{pmatrix}$ shared by all single-qubit NPI schemes. -/
def ampMat (c03 c33 u : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![
    ![1, 0, 0, c03],
    ![0, star u, 0, 0],
    ![0, 0, u, 0],
    ![0, 0, 0, c33]]

theorem ampMat_def (c03 c33 u : ℂ) :
    ampMat c03 c33 u =
      Matrix.of ![
        ![1, 0, 0, c03],
        ![0, star u, 0, 0],
        ![0, 0, u, 0],
        ![0, 0, 0, c33]] := rfl

/-- Characteristic polynomial of `ampMat c03 c33 u` factors into its four diagonal roots
$1, \bar{u}, u, c_{33}$. -/
theorem charpoly_ampMat (c03 c33 u : ℂ) :
    (ampMat c03 c33 u).charpoly =
      (X - C 1) * (X - C (star u)) * (X - C u) * (X - C c33) := by
  have htri : (ampMat c03 c33 u).BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [ampMat]
  have huniq : ∀ k : Fin 4, Unique {x : Fin 4 // id x = k} := fun k ↦
    { default := ⟨k, rfl⟩, uniq := fun a ↦ Subtype.ext a.2 }
  have hblock : ∀ k : Fin 4,
      ((ampMat c03 c33 u).toSquareBlock id k).charpoly = X - C (ampMat c03 c33 u k k) := by
    intro k
    let : Unique {x : Fin 4 // id x = k} := huniq k
    have hd : (default : {x : Fin 4 // id x = k}).1 = k := (huniq k).default.2
    rw [Matrix.charpoly, Matrix.det_unique]
    simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp_def, hd]
  rw [htri.charpoly, Finset.image_id, Fin.prod_univ_four]
  simp only [hblock]
  simp [ampMat]

/-- Every root of `(ampMat c03 c33 u).charpoly` is one of $1, \bar{u}, u, c_{33}$. -/
theorem mem_roots_charpoly_ampMat_iff (c03 c33 u lam : ℂ) :
    lam ∈ (ampMat c03 c33 u).charpoly.aroots ℂ ↔
      lam = 1 ∨ lam = star u ∨ lam = u ∨ lam = c33 := by
  have hne : ((X - C 1) * (X - C (star u)) * (X - C u) * (X - C c33) : ℂ[X]) ≠ 0 := by
    rw [← charpoly_ampMat c03 c33 u]
    exact (ampMat c03 c33 u).charpoly_monic.ne_zero
  rw [Polynomial.mem_aroots, charpoly_ampMat]
  simp only [hne, ne_eq, not_false_eq_true, true_and, map_mul, map_sub, aeval_X, aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, mul_eq_zero, sub_eq_zero]
  tauto

/-- **Spectral stability equivalence for `ampMat`**: all eigenvalues of `ampMat c03 c33 u` lie in
the closed unit disk $\{\lambda \in \mathbb{C} : \|\lambda\| \le 1\}$ if and only if
$\|u\| \le 1$ and $\|c_{33}\| \le 1$. -/
theorem ampMat_spectral_stable_iff (c03 c33 u : ℂ) :
    (∀ lam ∈ (ampMat c03 c33 u).charpoly.aroots ℂ, ‖lam‖ ≤ 1) ↔
      ‖u‖ ≤ 1 ∧ ‖c33‖ ≤ 1 := by
  simp_rw [mem_roots_charpoly_ampMat_iff]
  constructor
  · intro h
    exact ⟨h u (Or.inr (Or.inr (Or.inl rfl))), h c33 (Or.inr (Or.inr (Or.inr rfl)))⟩
  · rintro ⟨hu, hc33⟩ lam (rfl | rfl | rfl | rfl)
    · norm_num
    · simpa using hu
    · exact hu
    · exact hc33

/-- General single-qubit diagonal flow matrix $\mathrm{diag}(1, u)$. -/
def diagQubit (u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![0, u]]

/-- Single-qubit decay-and-dephasing jump family with decay rate $r_1$ and dephasing rate $r_2$:
$L_0 = \sqrt{r_1} |0\rangle\langle 1|$ and $L_1 = \sqrt{r_2} |1\rangle\langle 1|$. -/
def qubitRateJumps (r₁ r₂ : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![((Real.sqrt r₁ : ℝ) : ℂ) • Matrix.of ![![0, 1], ![0, 0]],
    ((Real.sqrt r₂ : ℝ) : ℂ) • Matrix.of ![![0, 0], ![0, 1]]]

/-- Unfolding lemma for `qubitRateJumps`. -/
theorem qubitRateJumps_def (r₁ r₂ : ℝ) :
    qubitRateJumps r₁ r₂ =
      ![((Real.sqrt r₁ : ℝ) : ℂ) • Matrix.of ![![0, 1], ![0, 0]],
        ((Real.sqrt r₂ : ℝ) : ℂ) • Matrix.of ![![0, 0], ![0, 1]]] := rfl

/-- **Single-qubit NPI step composition law**: if each stage superoperator $\Psi_j$ has
amplification matrix `ampMat (a j) (b j) (w j)` and the flow operators are diagonal
`diagQubit uhom` and `diagQubit (uquad j)`, then `npiStepSuperop` has exact amplification matrix
`ampMat c03 c33 uhom` with $c_{03} = \Delta t \sum_j \omega_j r_1 b_j$ and
$c_{33} = \|u_{\mathrm{hom}}\|^2 + \Delta t \sum_j \omega_j r_2 \|u_{\mathrm{quad}, j}\|^2 b_j$. -/
theorem superopMatrix_npiStepSuperop_qubit {Nq : ℕ} (dt : ℝ) (Q : Quadrature.UnitRule Nq)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (uhom : ℂ) (uquad : Fin Nq → ℂ)
    (Ψ : Fin Nq → Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (a b w : Fin Nq → ℂ)
    (hΨ : ∀ j : Fin Nq, superopMatrix (Ψ j) = ampMat (a j) (b j) (w j)) :
    superopMatrix
        (npiStepSuperop dt Q (qubitRateJumps r₁ r₂) (diagQubit uhom)
          (fun j ↦ diagQubit (uquad j)) Ψ) =
      ampMat ((dt : ℂ) * ∑ j : Fin Nq, (Q.weights j : ℂ) * (r₁ : ℂ) * b j)
        (((‖uhom‖ ^ 2 : ℝ) : ℂ) +
          (dt : ℂ) * ∑ j : Fin Nq,
            (Q.weights j : ℂ) * (r₂ : ℂ) * (((‖uquad j‖ ^ 2 : ℝ) : ℂ)) * b j)
        uhom := by
  have hΨ_11 (j : Fin Nq) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
      (Ψ j ρ) 1 1 = b j * ρ 1 1 := by
    have hmat : vecMat (Ψ j ρ) = ampMat (a j) (b j) (w j) *ᵥ vecMat ρ := by
      have hv : vecMat (Ψ j ρ) = superopMatrix (Ψ j) *ᵥ vecMat ρ := by
        simp [superopMatrix]
      rwa [hΨ j] at hv
    have h3 := congrFun hmat 3
    simpa [vecMat, ampMat, mulVec, dotProduct, Fin.sum_univ_four] using h3
  have hsq₁ : ((Real.sqrt r₁ : ℝ) : ℂ) ^ 2 = (r₁ : ℂ) := by
    exact_mod_cast Real.sq_sqrt hr₁
  have hsq₂ : ((Real.sqrt r₂ : ℝ) : ℂ) ^ 2 = (r₂ : ℂ) := by
    exact_mod_cast Real.sq_sqrt hr₂
  have hnorm (z : ℂ) : z * (starRingEnd ℂ) z = (‖z‖ : ℂ) ^ 2 :=
    Complex.mul_conj' z
  refine superopMatrix_eq_of_apply fun ρ ↦ ?_
  ext i
  fin_cases i
  · suffices h0 :
        (dt : ℂ) * ∑ x, (Q.weights x : ℂ) *
          (((Real.sqrt r₁ : ℝ) : ℂ) * (b x * ρ 1 1 * ((Real.sqrt r₁ : ℝ) : ℂ))) =
        (dt : ℂ) * (∑ x, (Q.weights x : ℂ) * (r₁ : ℂ) * b x) * ρ 1 1 by
      simpa [npiStepSuperop_apply, npiStageUpdate_def, vecMat, ampMat, diagQubit, qubitRateJumps,
        krausJumpMap_apply, Fin.sum_univ_two, Fin.sum_univ_four, mulVec, vecMul, dotProduct,
        Matrix.sum_apply, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, hΨ_11,
        Finset.mul_sum, Finset.sum_mul] using h0
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    linear_combination (Q.weights x : ℂ) * b x * ρ 1 1 * hsq₁
  · simp [npiStepSuperop_apply, npiStageUpdate_def, vecMat, ampMat, diagQubit, qubitRateJumps,
      krausJumpMap_apply, Fin.sum_univ_two, Fin.sum_univ_four, mulVec, vecMul, dotProduct,
      Matrix.sum_apply, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, hΨ_11,
      Finset.mul_sum]
    ring
  · simp [npiStepSuperop_apply, npiStageUpdate_def, vecMat, ampMat, diagQubit, qubitRateJumps,
      krausJumpMap_apply, Fin.sum_univ_two, Fin.sum_univ_four, mulVec, vecMul, dotProduct,
      Matrix.sum_apply, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, hΨ_11,
      Finset.mul_sum]
  · suffices h3 :
        uhom * (ρ 1 1 * (starRingEnd ℂ) uhom) +
          ∑ i, (dt : ℂ) * ((Q.weights i : ℂ) *
            (uquad i * (((Real.sqrt r₂ : ℝ) : ℂ) * (b i * ρ 1 1 * ((Real.sqrt r₂ : ℝ) : ℂ))) *
              (starRingEnd ℂ) (uquad i))) =
        (‖uhom‖ : ℂ) ^ 2 * ρ 1 1 +
          ∑ i, (dt : ℂ) * ((Q.weights i : ℂ) * (r₂ : ℂ) * (‖uquad i‖ : ℂ) ^ 2 * b i) * ρ 1 1 by
      simpa [npiStepSuperop_apply, npiStageUpdate_def, vecMat, ampMat, diagQubit, qubitRateJumps,
        krausJumpMap_apply, Fin.sum_univ_two, Fin.sum_univ_four, mulVec, vecMul, dotProduct,
        Matrix.sum_apply, Matrix.of_apply, Matrix.mul_apply, conjTranspose_apply, hΨ_11,
        Finset.mul_sum, Finset.sum_mul, add_mul] using h3
    rw [← mul_assoc, mul_right_comm uhom (ρ 1 1) ((starRingEnd ℂ) uhom), hnorm uhom]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    linear_combination
      ρ 1 1 * (dt : ℂ) * (Q.weights x : ℂ) * uquad x * b x * (starRingEnd ℂ) (uquad x) * hsq₂ +
        ρ 1 1 * (dt : ℂ) * (Q.weights x : ℂ) * (r₂ : ℂ) * b x * hnorm (uquad x)

end VectorizationAndTemplate

/-! ### Auxiliary Flow-Operator Amplification Functions and Unconditional Stability Bounds -/

section AuxiliaryFunctions

/-- First-order amplification factor $\alpha_{i,s}$ ($i = 0$ explicit, $i = 1$ implicit). -/
def alphaAux (i : Fin 2) (s dt : ℝ) (αJ : ℂ) : ℂ :=
  match i with
  | 0 => 1 + ((s * dt : ℝ) : ℂ) * αJ
  | 1 => (1 - ((s * dt : ℝ) : ℂ) * αJ)⁻¹

theorem alphaAux_zero (s dt : ℝ) (αJ : ℂ) :
    alphaAux 0 s dt αJ = 1 + ((s * dt : ℝ) : ℂ) * αJ := rfl

theorem alphaAux_one (s dt : ℝ) (αJ : ℂ) :
    alphaAux 1 s dt αJ = (1 - ((s * dt : ℝ) : ℂ) * αJ)⁻¹ := rfl

/-- Second-order amplification factor $\beta_{i,s}$ ($i = 0$ explicit, $i = 1$ implicit). -/
def betaAux (i : Fin 2) (s dt : ℝ) (αJ : ℂ) : ℂ :=
  match i with
  | 0 => 1 + ((s * dt : ℝ) : ℂ) * αJ + (((s * dt) ^ 2 / 2 : ℝ) : ℂ) * αJ ^ 2
  | 1 => (1 + ((s * dt / 2 : ℝ) : ℂ) * αJ) / (1 - ((s * dt / 2 : ℝ) : ℂ) * αJ)

theorem betaAux_zero (s dt : ℝ) (αJ : ℂ) :
    betaAux 0 s dt αJ =
      1 + ((s * dt : ℝ) : ℂ) * αJ + (((s * dt) ^ 2 / 2 : ℝ) : ℂ) * αJ ^ 2 := rfl

theorem betaAux_one (s dt : ℝ) (αJ : ℂ) :
    betaAux 1 s dt αJ =
      (1 + ((s * dt / 2 : ℝ) : ℂ) * αJ) / (1 - ((s * dt / 2 : ℝ) : ℂ) * αJ) := rfl

/-- Third-order amplification factor $\gamma_{i,s}$ ($i = 0$ explicit RK3, $i = 1$ implicit
Magnus–Padé). -/
def gammaAux (i : Fin 2) (s dt : ℝ) (αJ : ℂ) : ℂ :=
  match i with
  | 0 =>
      1 + ((s * dt : ℝ) : ℂ) * αJ + (((s * dt) ^ 2 / 2 : ℝ) : ℂ) * αJ ^ 2 +
        (((s * dt) ^ 3 / 6 : ℝ) : ℂ) * αJ ^ 3
  | 1 =>
      ((1 + Complex.I * ((s * dt / 4 : ℝ) : ℂ) * magnusPadeCoeff * αJ) *
        (1 - Complex.I * ((s * dt / 4 : ℝ) : ℂ) * star magnusPadeCoeff * αJ)) /
      ((1 + Complex.I * ((s * dt / 4 : ℝ) : ℂ) * star magnusPadeCoeff * αJ) *
        (1 - Complex.I * ((s * dt / 4 : ℝ) : ℂ) * magnusPadeCoeff * αJ))

theorem gammaAux_zero (s dt : ℝ) (αJ : ℂ) :
    gammaAux 0 s dt αJ =
      1 + ((s * dt : ℝ) : ℂ) * αJ + (((s * dt) ^ 2 / 2 : ℝ) : ℂ) * αJ ^ 2 +
        (((s * dt) ^ 3 / 6 : ℝ) : ℂ) * αJ ^ 3 := rfl

theorem gammaAux_one (s dt : ℝ) (αJ : ℂ) :
    gammaAux 1 s dt αJ =
      ((1 + Complex.I * ((s * dt / 4 : ℝ) : ℂ) * magnusPadeCoeff * αJ) *
        (1 - Complex.I * ((s * dt / 4 : ℝ) : ℂ) * star magnusPadeCoeff * αJ)) /
      ((1 + Complex.I * ((s * dt / 4 : ℝ) : ℂ) * star magnusPadeCoeff * αJ) *
        (1 - Complex.I * ((s * dt / 4 : ℝ) : ℂ) * magnusPadeCoeff * αJ)) := rfl

/-- Fourth-order amplification factor $\delta_{i,s}$ ($i = 0$ explicit RK4,
$i = 1$ implicit Magnus–Padé $\delta_{1,s} = \gamma_{1,s}$). -/
def deltaAux (i : Fin 2) (s dt : ℝ) (αJ : ℂ) : ℂ :=
  match i with
  | 0 =>
      1 + ((s * dt : ℝ) : ℂ) * αJ + (((s * dt) ^ 2 / 2 : ℝ) : ℂ) * αJ ^ 2 +
        (((s * dt) ^ 3 / 6 : ℝ) : ℂ) * αJ ^ 3 + (((s * dt) ^ 4 / 24 : ℝ) : ℂ) * αJ ^ 4
  | 1 => gammaAux 1 s dt αJ

theorem deltaAux_zero (s dt : ℝ) (αJ : ℂ) :
    deltaAux 0 s dt αJ =
      1 + ((s * dt : ℝ) : ℂ) * αJ + (((s * dt) ^ 2 / 2 : ℝ) : ℂ) * αJ ^ 2 +
        (((s * dt) ^ 3 / 6 : ℝ) : ℂ) * αJ ^ 3 + (((s * dt) ^ 4 / 24 : ℝ) : ℂ) * αJ ^ 4 := rfl

theorem deltaAux_one (s dt : ℝ) (αJ : ℂ) :
    deltaAux 1 s dt αJ = gammaAux 1 s dt αJ := rfl

/-- Unconditional A-stability bound for backward Euler: $\|\alpha_{1,1}\| \le 1$ whenever
$\mathrm{Re}(\Delta t \, \alpha_J) \le 0$. -/
theorem norm_alphaAux_one_le_one {dt : ℝ} {αJ : ℂ} (hre : (((dt : ℂ) * αJ).re) ≤ 0) :
    ‖alphaAux 1 1 dt αJ‖ ≤ 1 := by
  simp only [alphaAux, one_mul, norm_inv]
  have h1 : (1 : ℝ) ≤ (1 - (dt : ℂ) * αJ).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hnorm : (1 : ℝ) ≤ ‖1 - (dt : ℂ) * αJ‖ := h1.trans (Complex.re_le_norm _)
  exact inv_le_one_of_one_le₀ hnorm

/-- Unconditional A-stability bound for implicit midpoint: $\|\beta_{1,1}\| \le 1$ whenever
$\mathrm{Re}(\Delta t \, \alpha_J) \le 0$. -/
theorem norm_betaAux_one_le_one {dt : ℝ} {αJ : ℂ} (hre : (((dt : ℂ) * αJ).re) ≤ 0) :
    ‖betaAux 1 1 dt αJ‖ ≤ 1 := by
  set z : ℂ := ((dt / 2 : ℝ) : ℂ) * αJ
  have hz : z.re ≤ 0 := by
    have hhalf : z = (1 / 2 : ℝ) • ((dt : ℂ) * αJ) := by
      simp [z, Complex.real_smul, Complex.ofReal_div]
      ring
    rw [hhalf, Complex.real_smul, Complex.re_ofReal_mul]
    nlinarith
  have hsq : Complex.normSq (1 + z) ≤ Complex.normSq (1 - z) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith
  have hnorm : ‖1 + z‖ ≤ ‖1 - z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    exact hsq
  simp only [betaAux, one_mul, norm_div]
  exact div_le_one_of_le₀ hnorm (norm_nonneg _)

/-- **$(2,2)$-Padé identity for `gammaAux 1`**: for $z = s \Delta t \alpha_J$,
$\gamma_{1,s} = \frac{1 + \frac{1}{2} z + \frac{1}{12} z^2}{1 - \frac{1}{2} z +
\frac{1}{12} z^2}$. -/
theorem gammaAux_one_eq_pade22 (s dt : ℝ) (αJ : ℂ) :
    gammaAux 1 s dt αJ =
      let z : ℂ := ((s * dt : ℝ) : ℂ) * αJ
      (1 + (1 / 2 : ℂ) * z + (1 / 12 : ℂ) * z ^ 2) /
        (1 - (1 / 2 : ℂ) * z + (1 / 12 : ℂ) * z ^ 2) := by
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsum : Complex.I * (magnusPadeCoeff - star magnusPadeCoeff) = 2 := by
    simp only [magnusPadeCoeff_def, RCLike.star_def, map_sub, map_div₀, map_one,
      Complex.conj_ofReal, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hprod : magnusPadeCoeff * star magnusPadeCoeff = 4 / 3 := by
    simp only [magnusPadeCoeff_def, RCLike.star_def, map_sub, map_div₀, map_one,
      Complex.conj_ofReal, Complex.conj_I]
    calc (1 / ((Real.sqrt 3 : ℝ) : ℂ) - Complex.I) *
            (1 / ((Real.sqrt 3 : ℝ) : ℂ) - -Complex.I)
        = 1 / ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 - Complex.I ^ 2 := by ring
      _ = 1 / 3 - (-1) := by rw [hsq, Complex.I_sq]
      _ = 4 / 3 := by norm_num
  simp only [gammaAux, Complex.ofReal_div, Complex.ofReal_ofNat]
  set z : ℂ := ((s * dt : ℝ) : ℂ) * αJ
  have hz4 : ((s * dt : ℝ) : ℂ) / 4 * magnusPadeCoeff * αJ =
      (1 / 4 : ℂ) * magnusPadeCoeff * z := by simp [z]; ring
  have hz4s : ((s * dt : ℝ) : ℂ) / 4 * star magnusPadeCoeff * αJ =
      (1 / 4 : ℂ) * star magnusPadeCoeff * z := by simp [z]; ring
  have hnum :
      (1 + Complex.I * (((s * dt : ℝ) : ℂ) / 4) * magnusPadeCoeff * αJ) *
        (1 - Complex.I * (((s * dt : ℝ) : ℂ) / 4) * star magnusPadeCoeff * αJ) =
      1 + (1 / 2 : ℂ) * z + (1 / 12 : ℂ) * z ^ 2 := by
    simp only [mul_assoc] at hz4 hz4s ⊢
    rw [hz4, hz4s]
    calc (1 + Complex.I * ((1 / 4 : ℂ) * (magnusPadeCoeff * z))) *
            (1 - Complex.I * ((1 / 4 : ℂ) * (star magnusPadeCoeff * z)))
        = 1 + (1 / 4 : ℂ) * (Complex.I * (magnusPadeCoeff - star magnusPadeCoeff)) * z -
            (1 / 16 : ℂ) * Complex.I ^ 2 * (magnusPadeCoeff * star magnusPadeCoeff) * z ^ 2 := by
          ring
      _ = 1 + (1 / 2 : ℂ) * z + (1 / 12 : ℂ) * z ^ 2 := by
          rw [hsum, Complex.I_sq, hprod]
          ring
  have hden :
      (1 + Complex.I * (((s * dt : ℝ) : ℂ) / 4) * star magnusPadeCoeff * αJ) *
        (1 - Complex.I * (((s * dt : ℝ) : ℂ) / 4) * magnusPadeCoeff * αJ) =
      1 - (1 / 2 : ℂ) * z + (1 / 12 : ℂ) * z ^ 2 := by
    simp only [mul_assoc] at hz4 hz4s ⊢
    rw [hz4, hz4s]
    calc (1 + Complex.I * ((1 / 4 : ℂ) * (star magnusPadeCoeff * z))) *
            (1 - Complex.I * ((1 / 4 : ℂ) * (magnusPadeCoeff * z)))
        = 1 - (1 / 4 : ℂ) * (Complex.I * (magnusPadeCoeff - star magnusPadeCoeff)) * z -
            (1 / 16 : ℂ) * Complex.I ^ 2 * (magnusPadeCoeff * star magnusPadeCoeff) * z ^ 2 := by
          ring
      _ = 1 - (1 / 2 : ℂ) * z + (1 / 12 : ℂ) * z ^ 2 := by
          rw [hsum, Complex.I_sq, hprod]
          ring
  rw [hnum, hden]

/-- Unconditional A-stability bound for the $(2,2)$-Padé implicit Magnus propagator:
$\|\gamma_{1,1}\| \le 1$ whenever $\mathrm{Re}(\Delta t \, \alpha_J) \le 0$. -/
theorem norm_gammaAux_one_le_one {dt : ℝ} {αJ : ℂ} (hre : (((dt : ℂ) * αJ).re) ≤ 0) :
    ‖gammaAux 1 1 dt αJ‖ ≤ 1 := by
  rw [gammaAux_one_eq_pade22]
  dsimp only
  simp only [one_mul, norm_div]
  set z : ℂ := (dt : ℂ) * αJ
  have hsq : Complex.normSq (1 + (1 / 2 : ℂ) * z + (1 / 12 : ℂ) * z ^ 2) ≤
      Complex.normSq (1 - (1 / 2 : ℂ) * z + (1 / 12 : ℂ) * z ^ 2) := by
    have hre1 : (1 + (1 / 2 : ℂ) * z + (1 / 12 : ℂ) * z ^ 2).re =
        1 + z.re / 2 + (z.re ^ 2 - z.im ^ 2) / 12 := by
      simp [sq, Complex.add_re, Complex.mul_re]
      ring
    have him1 : (1 + (1 / 2 : ℂ) * z + (1 / 12 : ℂ) * z ^ 2).im =
        z.im / 2 + z.re * z.im / 6 := by
      simp [sq, Complex.add_im, Complex.mul_im]
      ring
    have hre2 : (1 - (1 / 2 : ℂ) * z + (1 / 12 : ℂ) * z ^ 2).re =
        1 - z.re / 2 + (z.re ^ 2 - z.im ^ 2) / 12 := by
      simp [sq, Complex.sub_re, Complex.add_re, Complex.mul_re]
      ring
    have him2 : (1 - (1 / 2 : ℂ) * z + (1 / 12 : ℂ) * z ^ 2).im =
        -(z.im / 2) + z.re * z.im / 6 := by
      simp [sq, Complex.sub_im, Complex.add_im, Complex.mul_im]
      ring
    rw [Complex.normSq_apply, Complex.normSq_apply, hre1, him1, hre2, him2]
    have hdiff :
        (1 - z.re / 2 + (z.re ^ 2 - z.im ^ 2) / 12) ^ 2 + (-(z.im / 2) + z.re * z.im / 6) ^ 2 -
          ((1 + z.re / 2 + (z.re ^ 2 - z.im ^ 2) / 12) ^ 2 + (z.im / 2 + z.re * z.im / 6) ^ 2) =
        (-z.re) * (2 + (z.re ^ 2 + z.im ^ 2) / 6) := by ring
    have hnonneg : 0 ≤ (-z.re) * (2 + (z.re ^ 2 + z.im ^ 2) / 6) := by
      have h1 : 0 ≤ -z.re := neg_nonneg.mpr hre
      have h2 : 0 ≤ 2 + (z.re ^ 2 + z.im ^ 2) / 6 := by positivity
      exact mul_nonneg h1 h2
    linarith
  have hnorm : ‖1 + (1 / 2 : ℂ) * z + (1 / 12 : ℂ) * z ^ 2‖ ≤
      ‖1 - (1 / 2 : ℂ) * z + (1 / 12 : ℂ) * z ^ 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    exact hsq
  exact div_le_one_of_le₀ hnorm (norm_nonneg _)

private theorem diagQubit_mul (u v : ℂ) :
    diagQubit u * diagQubit v = diagQubit (u * v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagQubit, Matrix.mul_apply, Fin.sum_univ_two]

private theorem inv_diagQubit {u : ℂ} (hu : u ≠ 0) :
    (diagQubit u)⁻¹ = diagQubit u⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagQubit_mul, mul_inv_cancel₀ hu]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagQubit]

private theorem one_add_smul_J₀ (c αJ : ℂ) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) + c • Matrix.of ![![0, 0], ![0, αJ]] =
      diagQubit (1 + c * αJ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagQubit]

private theorem one_sub_smul_J₀ (c αJ : ℂ) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) - c • Matrix.of ![![0, 0], ![0, αJ]] =
      diagQubit (1 - c * αJ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagQubit]

/-- Nonvanishing of the Backward Euler denominator $1 - \Delta t \, \alpha_J$ when
$\mathrm{Re}(\Delta t \, \alpha_J) \le 0$. -/
theorem sub_mul_ne_zero_of_re_nonpos {dt : ℝ} {αJ : ℂ} (hre : (((dt : ℂ) * αJ).re) ≤ 0) :
    1 - (dt : ℂ) * αJ ≠ 0 := by
  intro hzero
  have h1 : (1 - (dt : ℂ) * αJ).re = 0 := by rw [hzero]; simp
  simp only [Complex.sub_re, Complex.one_re] at h1
  linarith

/-- Nonvanishing of the Implicit Midpoint denominator $1 - \frac{\Delta t}{2} \alpha_J$ when
$\mathrm{Re}(\Delta t \, \alpha_J) \le 0$. -/
theorem sub_half_mul_ne_zero_of_re_nonpos {dt : ℝ} {αJ : ℂ} (hre : (((dt : ℂ) * αJ).re) ≤ 0) :
    1 - ((dt / 2 : ℝ) : ℂ) * αJ ≠ 0 := by
  intro hzero
  have h1 : (1 - ((dt / 2 : ℝ) : ℂ) * αJ).re = 0 := by rw [hzero]; simp
  have hhalf : (((dt / 2 : ℝ) : ℂ) * αJ).re = (1 / 2 : ℝ) * ((dt : ℂ) * αJ).re := by
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.mul_re, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, zero_div, zero_mul, sub_zero]
    ring
  simp only [Complex.sub_re, Complex.one_re, hhalf] at h1
  linarith

private theorem magnusPade_denom_prod_ne_zero {dt : ℝ} {αJ : ℂ}
    (hre : (((dt : ℂ) * αJ).re) ≤ 0) :
    (1 + Complex.I * ((dt / 4 : ℝ) : ℂ) * star magnusPadeCoeff * αJ) *
      (1 - Complex.I * ((dt / 4 : ℝ) : ℂ) * magnusPadeCoeff * αJ) ≠ 0 := by
  set z : ℂ := (dt : ℂ) * αJ
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsum : Complex.I * (magnusPadeCoeff - star magnusPadeCoeff) = 2 := by
    simp only [magnusPadeCoeff_def, RCLike.star_def, map_sub, map_div₀, map_one,
      Complex.conj_ofReal, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hprod : magnusPadeCoeff * star magnusPadeCoeff = 4 / 3 := by
    simp only [magnusPadeCoeff_def, RCLike.star_def, map_sub, map_div₀, map_one,
      Complex.conj_ofReal, Complex.conj_I]
    calc (1 / ((Real.sqrt 3 : ℝ) : ℂ) - Complex.I) *
            (1 / ((Real.sqrt 3 : ℝ) : ℂ) - -Complex.I)
        = 1 / ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 - Complex.I ^ 2 := by ring
      _ = 1 / 3 - (-1) := by rw [hsq, Complex.I_sq]
      _ = 4 / 3 := by norm_num
  have hden :
      (1 + Complex.I * ((dt / 4 : ℝ) : ℂ) * star magnusPadeCoeff * αJ) *
        (1 - Complex.I * ((dt / 4 : ℝ) : ℂ) * magnusPadeCoeff * αJ) =
      1 - (1 / 2 : ℂ) * z + (1 / 12 : ℂ) * z ^ 2 := by
    have h1 : Complex.I * ((dt / 4 : ℝ) : ℂ) * star magnusPadeCoeff * αJ =
        (1 / 4 : ℂ) * Complex.I * star magnusPadeCoeff * z := by
      simp only [z, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    have h2 : Complex.I * ((dt / 4 : ℝ) : ℂ) * magnusPadeCoeff * αJ =
        (1 / 4 : ℂ) * Complex.I * magnusPadeCoeff * z := by
      simp only [z, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    rw [h1, h2]
    calc (1 + (1 / 4 : ℂ) * Complex.I * star magnusPadeCoeff * z) *
            (1 - (1 / 4 : ℂ) * Complex.I * magnusPadeCoeff * z)
        = 1 - (1 / 4 : ℂ) * (Complex.I * (magnusPadeCoeff - star magnusPadeCoeff)) * z -
            (1 / 16 : ℂ) * Complex.I ^ 2 * (magnusPadeCoeff * star magnusPadeCoeff) * z ^ 2 := by
          ring
      _ = 1 - (1 / 2 : ℂ) * z + (1 / 12 : ℂ) * z ^ 2 := by
          rw [hsum, Complex.I_sq, hprod]
          ring
  rw [hden]
  intro hzero
  have hre0 : (1 - (1 / 2 : ℂ) * z + (1 / 12 : ℂ) * z ^ 2).re = 0 := by rw [hzero]; simp
  have him0 : (1 - (1 / 2 : ℂ) * z + (1 / 12 : ℂ) * z ^ 2).im = 0 := by rw [hzero]; simp
  simp only [sq, Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.sub_im, Complex.add_im, Complex.one_im, Complex.mul_im] at hre0 him0
  norm_num at hre0 him0
  have him_fac : z.im * (z.re - 3) = 0 := by linarith
  have hre_ne : z.re - 3 ≠ 0 := by linarith
  have him_z : z.im = 0 := (mul_eq_zero.mp him_fac).resolve_right hre_ne
  nlinarith

/-- Nonvanishing of the first Magnus–Padé stage denominator when
$\mathrm{Re}(\Delta t \, \alpha_J) \le 0$. -/
theorem magnusPade_denom1_ne_zero_of_re_nonpos {dt : ℝ} {αJ : ℂ}
    (hre : (((dt : ℂ) * αJ).re) ≤ 0) :
    1 + Complex.I * ((dt / 4 : ℝ) : ℂ) * star magnusPadeCoeff * αJ ≠ 0 :=
  left_ne_zero_of_mul (magnusPade_denom_prod_ne_zero hre)

/-- Nonvanishing of the second Magnus–Padé stage denominator when
$\mathrm{Re}(\Delta t \, \alpha_J) \le 0$. -/
theorem magnusPade_denom2_ne_zero_of_re_nonpos {dt : ℝ} {αJ : ℂ}
    (hre : (((dt : ℂ) * αJ).re) ≤ 0) :
    1 - Complex.I * ((dt / 4 : ℝ) : ℂ) * magnusPadeCoeff * αJ ≠ 0 :=
  right_ne_zero_of_mul (magnusPade_denom_prod_ne_zero hre)

/-- Forward Euler flow operator on $J_0 = \mathrm{diag}(0, \alpha_J)$ equals
`diagQubit (alphaAux 0 1 dt αJ)`. -/
theorem flowForwardEuler_diagQubit (αJ : ℂ) (tn dt : ℝ) :
    flowForwardEuler (fun _ ↦ Matrix.of ![![0, 0], ![0, αJ]]) tn dt =
      diagQubit (alphaAux 0 1 dt αJ) := by
  rw [flowForwardEuler_const, one_add_smul_J₀]
  simp [alphaAux]

/-- Backward Euler flow operator on $J_0 = \mathrm{diag}(0, \alpha_J)$ equals
`diagQubit (alphaAux 1 1 dt αJ)` whenever $1 - \Delta t \, \alpha_J \ne 0$. -/
theorem flowBackwardEuler_diagQubit {αJ : ℂ} {dt : ℝ}
    (h : 1 - (dt : ℂ) * αJ ≠ 0) (tn : ℝ) :
    flowBackwardEuler (fun _ ↦ Matrix.of ![![0, 0], ![0, αJ]]) tn dt =
      diagQubit (alphaAux 1 1 dt αJ) := by
  rw [flowBackwardEuler_const, one_sub_smul_J₀, inv_diagQubit h]
  simp [alphaAux]

private theorem J₀_mul_diag (a b : ℂ) :
    (Matrix.of ![![0, 0], ![0, a]] : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.of ![![0, 0], ![0, b]] =
    Matrix.of ![![0, 0], ![0, a * b]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit midpoint flow operator on $J_0 = \mathrm{diag}(0, \alpha_J)$ equals
`diagQubit (betaAux 0 1 dt αJ)`. -/
theorem flowExplicitMidpoint_diagQubit (αJ : ℂ) (tn dt : ℝ) :
    flowExplicitMidpoint (fun _ ↦ Matrix.of ![![0, 0], ![0, αJ]]) tn dt =
      diagQubit (betaAux 0 1 dt αJ) := by
  rw [flowExplicitMidpoint_const, J₀_mul_diag]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagQubit, betaAux, sq]

/-- Implicit midpoint flow operator on $J_0 = \mathrm{diag}(0, \alpha_J)$ equals
`diagQubit (betaAux 1 1 dt αJ)` whenever $1 - \frac{\Delta t}{2}\alpha_J \ne 0$. -/
theorem flowImplicitMidpoint_diagQubit {αJ : ℂ} {dt : ℝ}
    (h : 1 - ((dt / 2 : ℝ) : ℂ) * αJ ≠ 0) (tn : ℝ) :
    flowImplicitMidpoint (fun _ ↦ Matrix.of ![![0, 0], ![0, αJ]]) tn dt =
      diagQubit (betaAux 1 1 dt αJ) := by
  rw [flowImplicitMidpoint_const, one_sub_smul_J₀, one_add_smul_J₀, inv_diagQubit h,
    diagQubit_mul]
  congr 1
  simp only [betaAux, one_mul, div_eq_inv_mul]

/-- Kutta RK3 flow operator on $J_0 = \mathrm{diag}(0, \alpha_J)$ equals
`diagQubit (gammaAux 0 1 dt αJ)`. -/
theorem flowKuttaRK3_diagQubit (αJ : ℂ) (tn dt : ℝ) :
    flowKuttaRK3 (fun _ ↦ Matrix.of ![![0, 0], ![0, αJ]]) tn dt =
      diagQubit (gammaAux 0 1 dt αJ) := by
  rw [flowKuttaRK3_const]
  simp only [J₀_mul_diag]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagQubit, gammaAux]
  ring

/-- Classical RK4 flow operator on $J_0 = \mathrm{diag}(0, \alpha_J)$ equals
`diagQubit (deltaAux 0 1 dt αJ)`. -/
theorem flowClassicalRK4_diagQubit (αJ : ℂ) (tn dt : ℝ) :
    flowClassicalRK4 (fun _ ↦ Matrix.of ![![0, 0], ![0, αJ]]) tn dt =
      diagQubit (deltaAux 0 1 dt αJ) := by
  rw [flowClassicalRK4_const]
  simp only [J₀_mul_diag]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagQubit, deltaAux]
  ring

/-- Fourth-order Magnus–Padé flow operator on $J_0 = \mathrm{diag}(0, \alpha_J)$ equals
`diagQubit (gammaAux 1 1 dt αJ)` when both implicit stage denominators are nonzero. -/
theorem flowMagnusPade4_diagQubit {αJ : ℂ} {dt : ℝ}
    (h1 : 1 + Complex.I * ((dt / 4 : ℝ) : ℂ) * star magnusPadeCoeff * αJ ≠ 0)
    (h2 : 1 - Complex.I * ((dt / 4 : ℝ) : ℂ) * magnusPadeCoeff * αJ ≠ 0)
    (tn : ℝ) :
    flowMagnusPade4 (fun _ ↦ Matrix.of ![![0, 0], ![0, αJ]]) 0 0 tn dt =
      diagQubit (gammaAux 1 1 dt αJ) := by
  rw [flowMagnusPade4_const, one_add_smul_J₀, one_add_smul_J₀, one_sub_smul_J₀, one_sub_smul_J₀,
    inv_diagQubit h1, inv_diagQubit h2, diagQubit_mul, diagQubit_mul, diagQubit_mul]
  congr 1
  simp only [gammaAux, one_mul]
  field_simp [h1, h2]

end AuxiliaryFunctions

/-! ### Section 3.1: Single-Qubit Pure-Decay Test Equation -/

section SingleQubitDecay

/-- Single-qubit Hamiltonian $H = \omega \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$. -/
def qubitHam (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ω : ℂ) • Matrix.of ![![0, 0], ![0, 1]]

theorem qubitHam_def (ω : ℝ) :
    qubitHam ω = (ω : ℂ) • Matrix.of ![![0, 0], ![0, 1]] := rfl

/-- Single-qubit decay jump operator $L = \frac{1}{\sqrt{T}} \begin{pmatrix} 0 & 1 \\ 0 & 0
\end{pmatrix}$. -/
def qubitDecayOp (T : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt T : ℝ) : ℂ) • Matrix.of ![![0, 1], ![0, 0]]

theorem qubitDecayOp_def (T : ℝ) :
    qubitDecayOp T = ((1 / Real.sqrt T : ℝ) : ℂ) • Matrix.of ![![0, 1], ![0, 0]] := rfl

/-- Effective decay eigenvalue $\alpha_J = -\omega \mathrm{i} - \frac{1}{2T}$ in Section 3.1. -/
def decayAlphaJ (ω T : ℝ) : ℂ :=
  -(ω : ℂ) * Complex.I - ((1 / (2 * T) : ℝ) : ℂ)

theorem decayAlphaJ_def (ω T : ℝ) :
    decayAlphaJ ω T = -(ω : ℂ) * Complex.I - ((1 / (2 * T) : ℝ) : ℂ) := rfl

/-- For $T > 0$ and $\Delta t \ge 0$, $\mathrm{Re}(\Delta t \, \alpha_J) = -\frac{\Delta t}{2T}
\le 0$. -/
theorem re_mul_decayAlphaJ_nonpos (ω : ℝ) {T : ℝ} (hT : 0 < T) {dt : ℝ} (hdt : 0 ≤ dt) :
    (((dt : ℂ) * decayAlphaJ ω T).re) ≤ 0 := by
  simp only [decayAlphaJ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
  have hpos : 0 ≤ dt * (1 / (2 * T)) := mul_nonneg hdt (by positivity)
  linarith

/-- For $T > 0$, the single-jump Lindblad dissipator for `![qubitDecayOp T]` agrees with the
two-operator decay-and-dephasing dissipator `qubitRateJumps (1 / T) 0` at zero dephasing. -/
theorem krausJumpMap_qubitDecay_eq_qubitRateJumps {T : ℝ} (hT : 0 < T) :
    krausJumpMap ![qubitDecayOp T] = krausJumpMap (qubitRateJumps (1 / T) 0) := by
  have h0 : qubitDecayOp T = qubitRateJumps (1 / T) 0 0 := by
    have hsqrt : (1 / Real.sqrt T : ℝ) = Real.sqrt (1 / T) := by
      symm
      rw [Real.sqrt_eq_iff_mul_self_eq (div_nonneg zero_le_one hT.le)
        (div_nonneg zero_le_one (Real.sqrt_nonneg T)),
        div_mul_div_comm, one_mul, Real.mul_self_sqrt hT.le]
    simp [qubitDecayOp, qubitRateJumps, hsqrt]
  ext ρ i j
  rw [krausJumpMap_apply, krausJumpMap_apply, Fin.sum_univ_two]
  simp [h0, qubitRateJumps]

/-- For $T > 0$, `effectiveGenerator (qubitHam ω) ![qubitDecayOp T]` equals
$\begin{pmatrix} 0 & 0 \\ 0 & \alpha_J \end{pmatrix}$. -/
theorem effectiveGenerator_qubitDecay (ω : ℝ) {T : ℝ} (hT : 0 < T) :
    effectiveGenerator (qubitHam ω) ![qubitDecayOp T] =
      Matrix.of ![![0, 0], ![0, decayAlphaJ ω T]] := by
  have hsq : ((Real.sqrt T : ℝ) : ℂ)⁻¹ * ((Real.sqrt T : ℝ) : ℂ)⁻¹ = (T : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hT.le]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [effectiveGenerator_eq, qubitHam, qubitDecayOp,
      decayAlphaJ, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, hsq];
    ring

/-- Continuous vectorized Lindblad superoperator matrix for the single-qubit pure-decay test
equation in Section 3.1, with eigenvalues $0, \overline{\alpha_J}, \alpha_J, -1/T$. -/
theorem superopMatrix_qubitDecay_continuous (ω : ℝ) {T : ℝ} (hT : 0 < T) :
    superopMatrix (gklsGenerator (qubitHam ω) ![qubitDecayOp T]) =
      Matrix.of ![
        ![0, 0, 0, ((1 / T : ℝ) : ℂ)],
        ![0, star (decayAlphaJ ω T), 0, 0],
        ![0, 0, decayAlphaJ ω T, 0],
        ![0, 0, 0, -((1 / T : ℝ) : ℂ)]] := by
  have hsq : ((Real.sqrt T : ℝ) : ℂ)⁻¹ * ((Real.sqrt T : ℝ) : ℂ)⁻¹ = (T : ℂ)⁻¹ := by
    rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hT.le]
  refine superopMatrix_eq_of_apply fun ρ ↦ ?_
  ext i
  fin_cases i <;>
    simp [vecMat, gklsGenerator_apply, qubitHam, qubitDecayOp,
      decayAlphaJ, mulVec, vecMul, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four,
      Matrix.mul_apply, mul_left_comm, mul_comm, hsq] <;>
    ring

/-- Characteristic polynomial of the continuous pure-decay superoperator matrix factors into
$X (X - \overline{\alpha_J}) (X - \alpha_J) (X + 1/T)$. -/
theorem charpoly_superopMatrix_qubitDecay_continuous (ω : ℝ) {T : ℝ} (hT : 0 < T) :
    (superopMatrix (gklsGenerator (qubitHam ω) ![qubitDecayOp T])).charpoly =
      X * (X - C (star (decayAlphaJ ω T))) * (X - C (decayAlphaJ ω T)) *
        (X + C ((1 / T : ℝ) : ℂ)) := by
  rw [superopMatrix_qubitDecay_continuous ω hT]
  set M : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![
      ![0, 0, 0, ((1 / T : ℝ) : ℂ)],
      ![0, star (decayAlphaJ ω T), 0, 0],
      ![0, 0, decayAlphaJ ω T, 0],
      ![0, 0, 0, -((1 / T : ℝ) : ℂ)]]
  have htri : M.BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [M]
  have huniq : ∀ k : Fin 4, Unique {x : Fin 4 // id x = k} := fun k ↦
    { default := ⟨k, rfl⟩, uniq := fun a ↦ Subtype.ext a.2 }
  have hblock : ∀ k : Fin 4,
      (M.toSquareBlock id k).charpoly = X - C (M k k) := by
    intro k
    let : Unique {x : Fin 4 // id x = k} := huniq k
    have hd : (default : {x : Fin 4 // id x = k}).1 = k := (huniq k).default.2
    rw [Matrix.charpoly, Matrix.det_unique]
    simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp_def, hd]
  rw [htri.charpoly, Finset.image_id, Fin.prod_univ_four]
  simp only [hblock]
  simp [M, sub_neg_eq_add]

/-- The eigenvalues of the continuous pure-decay Lindblad superoperator are precisely
$0, \overline{\alpha_J}, \alpha_J, -1/T$. -/
theorem mem_roots_charpoly_qubitDecay_continuous_iff (ω : ℝ) {T : ℝ} (hT : 0 < T) (lam : ℂ) :
    lam ∈ (superopMatrix (gklsGenerator (qubitHam ω) ![qubitDecayOp T])).charpoly.aroots ℂ ↔
      lam = 0 ∨ lam = star (decayAlphaJ ω T) ∨ lam = decayAlphaJ ω T ∨
        lam = -((1 / T : ℝ) : ℂ) := by
  have hne :
      (X * (X - C (star (decayAlphaJ ω T))) * (X - C (decayAlphaJ ω T)) *
        (X + C ((1 / T : ℝ) : ℂ)) : ℂ[X]) ≠ 0 := by
    rw [← charpoly_superopMatrix_qubitDecay_continuous ω hT]
    exact (superopMatrix (gklsGenerator (qubitHam ω) ![qubitDecayOp T])).charpoly_monic.ne_zero
  rw [Polynomial.mem_aroots, charpoly_superopMatrix_qubitDecay_continuous ω hT]
  simp only [hne, ne_eq, not_false_eq_true, true_and, map_mul, map_sub, map_add, aeval_X, aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

/-- Every eigenvalue of the continuous pure-decay Lindblad superoperator has nonpositive real
part for $T > 0$. -/
theorem re_nonpos_of_mem_roots_qubitDecay_continuous (ω : ℝ) {T : ℝ} (hT : 0 < T)
    {lam : ℂ}
    (hlam : lam ∈ (superopMatrix (gklsGenerator (qubitHam ω) ![qubitDecayOp T])).charpoly.aroots ℂ)
      :
    lam.re ≤ 0 := by
  rw [mem_roots_charpoly_qubitDecay_continuous_iff ω hT] at hlam
  rcases hlam with rfl | rfl | rfl | rfl
  · simp
  · simp only [RCLike.star_def, Complex.conj_re, decayAlphaJ, Complex.sub_re, Complex.neg_re,
      Complex.neg_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero]
    have hpos : 0 ≤ (1 / (2 * T) : ℝ) := by positivity
    linarith
  · simp only [decayAlphaJ, Complex.sub_re, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero]
    have hpos : 0 ≤ (1 / (2 * T) : ℝ) := by positivity
    linarith
  · simp only [Complex.neg_re, Complex.ofReal_re]
    have hpos : 0 ≤ (1 / T : ℝ) := by positivity
    linarith

/-- First-order NPI superoperator for the pure-decay test equation ($i = 0$ explicit,
$i = 1$ implicit). -/
def decayOrder1Superop (ω T dt : ℝ) (i : Fin 2) :
    Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  npiOrder1Superop dt (qubitRateJumps (1 / T) 0) (diagQubit (alphaAux i 1 dt (decayAlphaJ ω T)))

/-- Exact $4 \times 4$ amplification matrix for the first-order pure-decay NPI schemes
(Section 3.1.1). -/
theorem superopMatrix_decayOrder1 (ω : ℝ) {T : ℝ} (hT : 0 < T) (dt : ℝ) (i : Fin 2) :
    superopMatrix (decayOrder1Superop ω T dt i) =
      ampMat ((dt : ℂ) * ((1 / T : ℝ) : ℂ)) (((‖alphaAux i 1 dt (decayAlphaJ ω T)‖ ^ 2 : ℝ) : ℂ))
        (alphaAux i 1 dt (decayAlphaJ ω T)) := by
  have hr₁ : 0 ≤ (1 / T : ℝ) := div_nonneg zero_le_one hT.le
  have hstep := superopMatrix_npiStepSuperop_qubit dt leftEndpointQuad hr₁ le_rfl
    (alphaAux i 1 dt (decayAlphaJ ω T)) ![alphaAux i 1 dt (decayAlphaJ ω T)]
    ![LinearMap.id] ![0] ![1] ![1] fun j ↦ by
      fin_cases j
      refine superopMatrix_eq_of_apply fun ρ ↦ ?_
      ext k; fin_cases k <;> simp [vecMat, ampMat, mulVec, dotProduct, Fin.sum_univ_four]
  have hquad : (fun j : Fin 1 ↦ diagQubit (![alphaAux i 1 dt (decayAlphaJ ω T)] j)) =
      ![diagQubit (alphaAux i 1 dt (decayAlphaJ ω T))] := by
    ext j k l; fin_cases j; rfl
  rw [hquad] at hstep
  rw [decayOrder1Superop, npiOrder1Superop_def, hstep]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    leftEndpointQuad_weights, Complex.ofReal_one, one_mul, Matrix.cons_val_zero, mul_one,
    Complex.ofReal_zero, mul_zero, zero_mul, add_zero]

/-- **Explicit 1st-order stability condition**: for $T > 0$, spectral stability holds iff
$(1 - \frac{\Delta t}{2T})^2 + (\omega \Delta t)^2 \le 1$. -/
theorem decayOrder1_explicit_stable_iff (ω : ℝ) {T : ℝ} (hT : 0 < T) (dt : ℝ) :
    (∀ lam ∈ (superopMatrix (decayOrder1Superop ω T dt 0)).charpoly.aroots ℂ, ‖lam‖ ≤ 1) ↔
      (1 - dt / (2 * T)) ^ 2 + (ω * dt) ^ 2 ≤ 1 := by
  rw [superopMatrix_decayOrder1 ω hT dt 0, ampMat_spectral_stable_iff]
  have hnorm_sq : ‖alphaAux 0 1 dt (decayAlphaJ ω T)‖ ^ 2 =
      (1 - dt / (2 * T)) ^ 2 + (ω * dt) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [alphaAux, decayAlphaJ, one_mul, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.neg_re, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.sub_im, Complex.neg_im]
    ring
  constructor
  · rintro ⟨h1, _⟩
    rw [← hnorm_sq]
    nlinarith [norm_nonneg (alphaAux 0 1 dt (decayAlphaJ ω T))]
  · intro hle
    have h1 : ‖alphaAux 0 1 dt (decayAlphaJ ω T)‖ ≤ 1 := by
      nlinarith [norm_nonneg (alphaAux 0 1 dt (decayAlphaJ ω T)), hnorm_sq]
    refine ⟨h1, ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hnorm_sq]
    exact hle

/-- **Unconditional stability of implicit 1st-order pure-decay NPI**: holds for $\Delta t \ge 0$,
$\omega \in \mathbb{R}$, and $T > 0$. -/
theorem decayOrder1_implicit_unconditionally_stable (ω : ℝ) {T : ℝ} (hT : 0 < T)
    {dt : ℝ} (hdt : 0 ≤ dt) :
    ∀ lam ∈ (superopMatrix (decayOrder1Superop ω T dt 1)).charpoly.aroots ℂ, ‖lam‖ ≤ 1 := by
  rw [superopMatrix_decayOrder1 ω hT dt 1, ampMat_spectral_stable_iff]
  have hre : (((dt : ℂ) * decayAlphaJ ω T).re) ≤ 0 := by
    simp only [decayAlphaJ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
    have hpos : 0 ≤ dt * (1 / (2 * T)) := mul_nonneg hdt (by positivity)
    linarith
  have h1 := norm_alphaAux_one_le_one hre
  refine ⟨h1, ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (norm_nonneg _) h1

/-- Second-order midpoint NPI superoperator for the pure-decay test equation across all 8
combinations $(i, j, l) \in \{0, 1\}^3$ of explicit/implicit flow operators (Section 3.1.2). -/
def decayOrder2Superop (ω T dt : ℝ) (i j l : Fin 2) :
    Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  npiOrder2MidSuperop dt (qubitRateJumps (1 / T) 0)
    (diagQubit (betaAux i 1 dt (decayAlphaJ ω T)))
    (diagQubit (alphaAux j (1 / 2) dt (decayAlphaJ ω T)))
    (diagQubit (alphaAux l (1 / 2) dt (decayAlphaJ ω T)))

/-- Exact $4 \times 4$ amplification matrix for all 8 second-order midpoint pure-decay schemes
(Section 3.1.2), showing independence of the inner quadrature flow index $l$. -/
theorem superopMatrix_decayOrder2 (ω : ℝ) {T : ℝ} (hT : 0 < T) (dt : ℝ) (i j l : Fin 2) :
    superopMatrix (decayOrder2Superop ω T dt i j l) =
      ampMat
        ((dt : ℂ) * ((1 / T : ℝ) : ℂ) *
          (((‖alphaAux j (1 / 2) dt (decayAlphaJ ω T)‖ ^ 2 : ℝ) : ℂ)))
        (((‖betaAux i 1 dt (decayAlphaJ ω T)‖ ^ 2 : ℝ) : ℂ))
        (betaAux i 1 dt (decayAlphaJ ω T)) := by
  have hr₁ : 0 ≤ (1 / T : ℝ) := div_nonneg zero_le_one hT.le
  have hα : alphaAux j (1 / 2) dt (decayAlphaJ ω T) =
      alphaAux j 1 (dt / 2) (decayAlphaJ ω T) := by
    fin_cases j <;>
      simp only [alphaAux, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat] <;>
      congr 2 <;> ring
  have hstage := superopMatrix_decayOrder1 ω hT (dt / 2) j
  rw [← hα] at hstage
  have hstep := superopMatrix_npiStepSuperop_qubit dt midpointQuad hr₁ le_rfl
    (betaAux i 1 dt (decayAlphaJ ω T)) ![alphaAux l (1 / 2) dt (decayAlphaJ ω T)]
    ![decayOrder1Superop ω T (dt / 2) j]
    ![((dt / 2 : ℝ) : ℂ) * ((1 / T : ℝ) : ℂ)]
    ![((‖alphaAux j (1 / 2) dt (decayAlphaJ ω T)‖ ^ 2 : ℝ) : ℂ)]
    ![alphaAux j (1 / 2) dt (decayAlphaJ ω T)]
    (fun k ↦ match k with | ⟨0, _⟩ => hstage)
  have hquad : (fun j : Fin 1 ↦ diagQubit (![alphaAux l (1 / 2) dt (decayAlphaJ ω T)] j)) =
      ![diagQubit (alphaAux l (1 / 2) dt (decayAlphaJ ω T))] := by
    ext j k m; fin_cases j; rfl
  rw [hquad] at hstep
  have hd1 : decayOrder1Superop ω T (dt / 2) j =
      npiOrder1Superop (dt / 2) (qubitRateJumps (1 / T) 0)
        (diagQubit (alphaAux j (1 / 2) dt (decayAlphaJ ω T))) := by
    simp only [decayOrder1Superop, hα]
  rw [hd1] at hstep
  rw [decayOrder2Superop, npiOrder2MidSuperop_def, hstep]
  congr 1 <;>
    simp [midpointQuad_weights, Complex.ofReal_zero, mul_assoc]

/-- **Explicit 2nd-order stability condition**: holds iff
$\|\frac{1}{2}(-\Delta t \omega \mathrm{i} - \frac{\Delta t}{2T} + 1)^2 + \frac{1}{2}\| \le 1$. -/
theorem decayOrder2_explicit_stable_iff (ω : ℝ) {T : ℝ} (hT : 0 < T) (dt : ℝ) (j l : Fin 2) :
    (∀ lam ∈ (superopMatrix (decayOrder2Superop ω T dt 0 j l)).charpoly.aroots ℂ, ‖lam‖ ≤ 1) ↔
      ‖(1 / 2 : ℂ) * (-(dt : ℂ) * (ω : ℂ) * Complex.I - ((dt / (2 * T) : ℝ) : ℂ) + 1) ^ 2 +
        (1 / 2 : ℂ)‖ ≤ 1 := by
  rw [superopMatrix_decayOrder2 ω hT dt 0 j l, ampMat_spectral_stable_iff]
  have hβ : betaAux 0 1 dt (decayAlphaJ ω T) =
      (1 / 2 : ℂ) * (-(dt : ℂ) * (ω : ℂ) * Complex.I - ((dt / (2 * T) : ℝ) : ℂ) + 1) ^ 2 +
        (1 / 2 : ℂ) := by
    simp only [betaAux, decayAlphaJ, one_mul, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  rw [hβ]
  refine ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, ?_⟩⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (norm_nonneg _) h1

/-- **Unconditional stability of implicit 2nd-order pure-decay NPI**: holds for $\Delta t \ge 0$,
$\omega \in \mathbb{R}$, $T > 0$, and arbitrary inner flow choices $(j, l)$. -/
theorem decayOrder2_implicit_unconditionally_stable (ω : ℝ) {T : ℝ} (hT : 0 < T)
    {dt : ℝ} (hdt : 0 ≤ dt) (j l : Fin 2) :
    ∀ lam ∈ (superopMatrix (decayOrder2Superop ω T dt 1 j l)).charpoly.aroots ℂ, ‖lam‖ ≤ 1 := by
  rw [superopMatrix_decayOrder2 ω hT dt 1 j l, ampMat_spectral_stable_iff]
  have hre : (((dt : ℂ) * decayAlphaJ ω T).re) ≤ 0 := by
    simp only [decayAlphaJ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
    have hpos : 0 ≤ dt * (1 / (2 * T)) := mul_nonneg hdt (by positivity)
    linarith
  have h1 := norm_betaAux_one_le_one hre
  refine ⟨h1, ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (norm_nonneg _) h1

/-- Third-order Gauss–Radau NPI superoperator for the pure-decay test equation ($i = 0$ explicit
RK3, $i = 1$ implicit Magnus–Padé; Section 3.1.3). -/
def decayOrder3Superop (ω T dt : ℝ) (i : Fin 2) :
    Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  npiOrder3RadauSuperop dt (qubitRateJumps (1 / T) 0)
    (diagQubit (gammaAux i 1 dt (decayAlphaJ ω T)))
    (diagQubit (betaAux 0 1 dt (decayAlphaJ ω T)))
    (diagQubit (betaAux 0 (1 / 3) dt (decayAlphaJ ω T)))
    (decayOrder2Superop ω T (2 / 3 * dt) 0 0 0)

/-- Exact $4 \times 4$ amplification matrix for the third-order Gauss–Radau pure-decay NPI schemes
(Section 3.1.3). -/
theorem superopMatrix_decayOrder3 (ω : ℝ) {T : ℝ} (hT : 0 < T) (dt : ℝ) (i : Fin 2) :
    superopMatrix (decayOrder3Superop ω T dt i) =
      ampMat
        (((dt / (4 * T) : ℝ) : ℂ) +
          ((3 * dt / (4 * T) : ℝ) : ℂ) *
            (((‖betaAux 0 (2 / 3) dt (decayAlphaJ ω T)‖ ^ 2 : ℝ) : ℂ)))
        (((‖gammaAux i 1 dt (decayAlphaJ ω T)‖ ^ 2 : ℝ) : ℂ))
        (gammaAux i 1 dt (decayAlphaJ ω T)) := by
  have hr₁ : 0 ≤ (1 / T : ℝ) := div_nonneg zero_le_one hT.le
  have hβ23 : betaAux 0 1 (2 / 3 * dt) (decayAlphaJ ω T) =
      betaAux 0 (2 / 3) dt (decayAlphaJ ω T) := by
    simp only [betaAux, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    congr 2 <;> ring
  have hid : superopMatrix (LinearMap.id : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ)) =
      ampMat 0 1 1 := by
    refine superopMatrix_eq_of_apply fun ρ ↦ ?_
    ext k; fin_cases k <;> simp [vecMat, ampMat, mulVec, dotProduct, Fin.sum_univ_four]
  have hstage2 := superopMatrix_decayOrder2 ω hT (2 / 3 * dt) 0 0 0
  rw [show betaAux 0 1 (2 / 3 * dt) (decayAlphaJ ω T) =
        betaAux 0 (2 / 3) dt (decayAlphaJ ω T) from hβ23] at hstage2
  have hstep := superopMatrix_npiStepSuperop_qubit dt gaussRadau3Quad hr₁ le_rfl
    (gammaAux i 1 dt (decayAlphaJ ω T))
    ![betaAux 0 1 dt (decayAlphaJ ω T), betaAux 0 (1 / 3) dt (decayAlphaJ ω T)]
    ![LinearMap.id, decayOrder2Superop ω T (2 / 3 * dt) 0 0 0]
    ![0, ((2 / 3 * dt : ℝ) : ℂ) * ((1 / T : ℝ) : ℂ) *
      (((‖alphaAux 0 (1 / 2) (2 / 3 * dt) (decayAlphaJ ω T)‖ ^ 2 : ℝ) : ℂ))]
    ![1, (((‖betaAux 0 (2 / 3) dt (decayAlphaJ ω T)‖ ^ 2 : ℝ) : ℂ))]
    ![1, betaAux 0 (2 / 3) dt (decayAlphaJ ω T)]
    (fun k ↦ by
      fin_cases k
      · exact hid
      · exact hstage2)
  have hquad : (fun j : Fin 2 ↦
      diagQubit (![betaAux 0 1 dt (decayAlphaJ ω T), betaAux 0 (1 / 3) dt (decayAlphaJ ω T)] j)) =
      ![diagQubit (betaAux 0 1 dt (decayAlphaJ ω T)),
        diagQubit (betaAux 0 (1 / 3) dt (decayAlphaJ ω T))] := by
    ext j k l; fin_cases j <;> rfl
  rw [hquad] at hstep
  rw [decayOrder3Superop, npiOrder3RadauSuperop_def, hstep]
  congr 1 <;>
    simp only [Fin.sum_univ_two, gaussRadau3Quad_weights_zero, gaussRadau3Quad_weights_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat] <;>
    ring

/-- **Explicit 3rd-order stability condition**: holds iff the 3rd-order Taylor polynomial
in $-\Delta t \omega \mathrm{i} - \frac{\Delta t}{2T}$ has modulus at most $1$. -/
theorem decayOrder3_explicit_stable_iff (ω : ℝ) {T : ℝ} (hT : 0 < T) (dt : ℝ) :
    (∀ lam ∈ (superopMatrix (decayOrder3Superop ω T dt 0)).charpoly.aroots ℂ, ‖lam‖ ≤ 1) ↔
      ‖1 - (dt : ℂ) * (ω : ℂ) * Complex.I - ((dt / (2 * T) : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (-(dt : ℂ) * (ω : ℂ) * Complex.I - ((dt / (2 * T) : ℝ) : ℂ)) ^ 2 +
        (1 / 6 : ℂ) * (-(dt : ℂ) * (ω : ℂ) * Complex.I - ((dt / (2 * T) : ℝ) : ℂ)) ^ 3‖ ≤ 1 := by
  rw [superopMatrix_decayOrder3 ω hT dt 0, ampMat_spectral_stable_iff]
  have hγ : gammaAux 0 1 dt (decayAlphaJ ω T) =
      1 - (dt : ℂ) * (ω : ℂ) * Complex.I - ((dt / (2 * T) : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (-(dt : ℂ) * (ω : ℂ) * Complex.I - ((dt / (2 * T) : ℝ) : ℂ)) ^ 2 +
        (1 / 6 : ℂ) * (-(dt : ℂ) * (ω : ℂ) * Complex.I - ((dt / (2 * T) : ℝ) : ℂ)) ^ 3 := by
    simp only [gammaAux, decayAlphaJ, one_mul, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  rw [hγ]
  refine ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, ?_⟩⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (norm_nonneg _) h1

/-- **Unconditional stability of implicit 3rd-order pure-decay NPI**: holds for $\Delta t \ge 0$,
$\omega \in \mathbb{R}$, and $T > 0$. -/
theorem decayOrder3_implicit_unconditionally_stable (ω : ℝ) {T : ℝ} (hT : 0 < T)
    {dt : ℝ} (hdt : 0 ≤ dt) :
    ∀ lam ∈ (superopMatrix (decayOrder3Superop ω T dt 1)).charpoly.aroots ℂ, ‖lam‖ ≤ 1 := by
  rw [superopMatrix_decayOrder3 ω hT dt 1, ampMat_spectral_stable_iff]
  have h1 := norm_gammaAux_one_le_one (re_mul_decayAlphaJ_nonpos ω hT hdt)
  refine ⟨h1, ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (norm_nonneg _) h1

/-- Fourth-order 2-point Gauss–Legendre NPI superoperator for the pure-decay test equation
($i = 0$ explicit RK4, $i = 1$ implicit Magnus–Padé; Section 3.1.3). -/
def decayOrder4Superop (ω T dt : ℝ) (i : Fin 2) :
    Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  let c₁ := gaussLegendre4Quad.nodes 0
  let c₂ := gaussLegendre4Quad.nodes 1
  npiOrder4GaussSuperop dt (qubitRateJumps (1 / T) 0)
    (diagQubit (deltaAux i 1 dt (decayAlphaJ ω T)))
    (diagQubit (gammaAux 0 (1 - c₁) dt (decayAlphaJ ω T)))
    (diagQubit (gammaAux 0 (1 - c₂) dt (decayAlphaJ ω T)))
    (decayOrder3Superop ω T (c₁ * dt) 0)
    (decayOrder3Superop ω T (c₂ * dt) 0)

/-- Exact $4 \times 4$ amplification matrix for the fourth-order Gauss–Legendre pure-decay NPI
schemes (Section 3.1.3). -/
theorem superopMatrix_decayOrder4 (ω : ℝ) {T : ℝ} (hT : 0 < T) (dt : ℝ) (i : Fin 2) :
    let c₁ := gaussLegendre4Quad.nodes 0
    let c₂ := gaussLegendre4Quad.nodes 1
    superopMatrix (decayOrder4Superop ω T dt i) =
      ampMat
        (((dt / (2 * T) : ℝ) : ℂ) *
          ((((‖gammaAux 0 c₁ dt (decayAlphaJ ω T)‖ ^ 2 : ℝ) : ℂ)) +
            (((‖gammaAux 0 c₂ dt (decayAlphaJ ω T)‖ ^ 2 : ℝ) : ℂ))))
        (((‖deltaAux i 1 dt (decayAlphaJ ω T)‖ ^ 2 : ℝ) : ℂ))
        (deltaAux i 1 dt (decayAlphaJ ω T)) := by
  dsimp only
  set c₁ := gaussLegendre4Quad.nodes 0
  set c₂ := gaussLegendre4Quad.nodes 1
  have hr₁ : 0 ≤ (1 / T : ℝ) := div_nonneg zero_le_one hT.le
  have hγ (c : ℝ) : gammaAux 0 1 (c * dt) (decayAlphaJ ω T) =
      gammaAux 0 c dt (decayAlphaJ ω T) := by
    simp only [gammaAux, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    congr 2 <;> ring
  have hstage (c : ℝ) :
      superopMatrix (decayOrder3Superop ω T (c * dt) 0) =
        ampMat
          (((c * dt / (4 * T) : ℝ) : ℂ) +
            ((3 * (c * dt) / (4 * T) : ℝ) : ℂ) *
              (((‖betaAux 0 (2 / 3) (c * dt) (decayAlphaJ ω T)‖ ^ 2 : ℝ) : ℂ)))
          (((‖gammaAux 0 c dt (decayAlphaJ ω T)‖ ^ 2 : ℝ) : ℂ))
          (gammaAux 0 c dt (decayAlphaJ ω T)) := by
    rw [show gammaAux 0 c dt (decayAlphaJ ω T) =
      gammaAux 0 1 (c * dt) (decayAlphaJ ω T) from (hγ c).symm]
    exact superopMatrix_decayOrder3 ω hT (c * dt) 0
  have hstep := superopMatrix_npiStepSuperop_qubit dt gaussLegendre4Quad hr₁ le_rfl
    (deltaAux i 1 dt (decayAlphaJ ω T))
    ![gammaAux 0 (1 - c₁) dt (decayAlphaJ ω T), gammaAux 0 (1 - c₂) dt (decayAlphaJ ω T)]
    ![decayOrder3Superop ω T (c₁ * dt) 0, decayOrder3Superop ω T (c₂ * dt) 0]
    ![((c₁ * dt / (4 * T) : ℝ) : ℂ) + ((3 * (c₁ * dt) / (4 * T) : ℝ) : ℂ) *
        (((‖betaAux 0 (2 / 3) (c₁ * dt) (decayAlphaJ ω T)‖ ^ 2 : ℝ) : ℂ)),
      ((c₂ * dt / (4 * T) : ℝ) : ℂ) + ((3 * (c₂ * dt) / (4 * T) : ℝ) : ℂ) *
        (((‖betaAux 0 (2 / 3) (c₂ * dt) (decayAlphaJ ω T)‖ ^ 2 : ℝ) : ℂ))]
    ![(((‖gammaAux 0 c₁ dt (decayAlphaJ ω T)‖ ^ 2 : ℝ) : ℂ)),
      (((‖gammaAux 0 c₂ dt (decayAlphaJ ω T)‖ ^ 2 : ℝ) : ℂ))]
    ![gammaAux 0 c₁ dt (decayAlphaJ ω T), gammaAux 0 c₂ dt (decayAlphaJ ω T)]
    (fun k ↦ by
      fin_cases k
      · exact hstage c₁
      · exact hstage c₂)
  have hquad : (fun j : Fin 2 ↦
      diagQubit (![gammaAux 0 (1 - c₁) dt (decayAlphaJ ω T),
        gammaAux 0 (1 - c₂) dt (decayAlphaJ ω T)] j)) =
      ![diagQubit (gammaAux 0 (1 - c₁) dt (decayAlphaJ ω T)),
        diagQubit (gammaAux 0 (1 - c₂) dt (decayAlphaJ ω T))] := by
    ext j k l; fin_cases j <;> rfl
  rw [hquad] at hstep
  rw [decayOrder4Superop, npiOrder4GaussSuperop_def, hstep]
  congr 1 <;>
    simp only [Fin.sum_univ_two, gaussLegendre4Quad_weights, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat] <;>
    ring

/-- **Explicit 4th-order stability condition**: holds iff the 4th-order Taylor polynomial
in $-\Delta t \omega \mathrm{i} - \frac{\Delta t}{2T}$ has modulus at most $1$. -/
theorem decayOrder4_explicit_stable_iff (ω : ℝ) {T : ℝ} (hT : 0 < T) (dt : ℝ) :
    (∀ lam ∈ (superopMatrix (decayOrder4Superop ω T dt 0)).charpoly.aroots ℂ, ‖lam‖ ≤ 1) ↔
      ‖1 - (dt : ℂ) * (ω : ℂ) * Complex.I - ((dt / (2 * T) : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (-(dt : ℂ) * (ω : ℂ) * Complex.I - ((dt / (2 * T) : ℝ) : ℂ)) ^ 2 +
        (1 / 6 : ℂ) * (-(dt : ℂ) * (ω : ℂ) * Complex.I - ((dt / (2 * T) : ℝ) : ℂ)) ^ 3 +
        (1 / 24 : ℂ) * (-(dt : ℂ) * (ω : ℂ) * Complex.I - ((dt / (2 * T) : ℝ) : ℂ)) ^ 4‖ ≤ 1 := by
  have hmat := superopMatrix_decayOrder4 ω hT dt 0
  dsimp only at hmat
  rw [hmat, ampMat_spectral_stable_iff]
  have hδ : deltaAux 0 1 dt (decayAlphaJ ω T) =
      1 - (dt : ℂ) * (ω : ℂ) * Complex.I - ((dt / (2 * T) : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (-(dt : ℂ) * (ω : ℂ) * Complex.I - ((dt / (2 * T) : ℝ) : ℂ)) ^ 2 +
        (1 / 6 : ℂ) * (-(dt : ℂ) * (ω : ℂ) * Complex.I - ((dt / (2 * T) : ℝ) : ℂ)) ^ 3 +
        (1 / 24 : ℂ) * (-(dt : ℂ) * (ω : ℂ) * Complex.I - ((dt / (2 * T) : ℝ) : ℂ)) ^ 4 := by
    simp only [deltaAux, decayAlphaJ, one_mul, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  rw [hδ]
  refine ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, ?_⟩⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (norm_nonneg _) h1

/-- **Unconditional stability of implicit 4th-order pure-decay NPI**: holds for $\Delta t \ge 0$,
$\omega \in \mathbb{R}$, and $T > 0$. -/
theorem decayOrder4_implicit_unconditionally_stable (ω : ℝ) {T : ℝ} (hT : 0 < T)
    {dt : ℝ} (hdt : 0 ≤ dt) :
    ∀ lam ∈ (superopMatrix (decayOrder4Superop ω T dt 1)).charpoly.aroots ℂ, ‖lam‖ ≤ 1 := by
  have hmat := superopMatrix_decayOrder4 ω hT dt 1
  dsimp only at hmat
  rw [hmat, ampMat_spectral_stable_iff]
  have h1 : ‖deltaAux 1 1 dt (decayAlphaJ ω T)‖ ≤ 1 :=
    norm_gammaAux_one_le_one (re_mul_decayAlphaJ_nonpos ω hT hdt)
  refine ⟨h1, ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (norm_nonneg _) h1

end SingleQubitDecay

end Papers.arxiv_2511_12012
