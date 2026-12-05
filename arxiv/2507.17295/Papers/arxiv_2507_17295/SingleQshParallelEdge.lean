module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengjie Yang, Ching Hua Lee, "Beyond
   symmetry protection: Robust feedback-enforced edge states in non-Hermitian stacked quantum
   spin Hall systems", arXiv:2507.17295 (v3), https://arxiv.org/abs/2507.17295v3, DOI:
   https://doi.org/10.1016/j.newton.2026.100726. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.PauliFloquet
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.Positivity

/-!
# Effective Floquet Edge-State Theory in Single QSH Layers: Parallel Amplification

This module formalizes Supplemental Material Subsection S4.1 (`arxiv_v3.tex`, Eqs. (S33)–(S39) &
Example S4.1.1, lines 1294–1365, with `\label{eq:Ueff1}`
at line 1326 and `\label{eq:Eeff1}` at line 1350) for a single quantum spin Hall (QSH) layer under
parallel non-Hermitian skin-effect directional amplification under standard Lean axioms, together
with a compiling counterexample and sharp unit-circle eigenvalue repair for Eq. (S39).

## Main declarations

- `parallelEdgeUpperHam`, `parallelEdgeLowerHam`, `parallelEdgePeriod`, `parallelEdgeProp`,
  `parallelEdgeMonodromy`, `parallelEdgePeriodic`, `parallelEdgeMonodromy_eq_pauliFloquet`,
  `parallelEdgeMonodromy_indep_skinDepth`: effective Hamiltonians, Floquet propagators, and exact
  cancellation of $\kappa v$ over one period $T$.
- `parallelEdgeMonodromy_mem_specialUnitaryGroup`, `parallelEdgeMonodromy_eigenvalue_norm_eq_one`,
  `parallelEdgeMonodromy_quasienergy_im_eq_zero`, `norm_parallelEdgePeriodic_stroboscopic`,
  `norm_parallelEdgePeriodic_example`, `norm_parallelEdgeProp_mulVec_le`,
  `norm_parallelEdgePeriodic_mulVec_le`: $\mathrm{SU}(2)$ unitarity, unit-circle eigenvalues,
  stroboscopic norm conservation, and intra-period transient bounds.
- `parallelEdgeDisplayedMat`, `parallelEdgeMonodromy_eq_displayedMat`,
  `parallelEdgeMonodromy_mulVec_eq`, `parallelEdgeRadicand_eq`, `parallelEdgeClaimedEig`,
  `erratum_eq_S11_claimed_eigenvalues_ne`, `parallelEdgeTrueEig`,
  `parallelEdgeMonodromy_charpoly`, `parallelEdgeTrueEig_norm_eq_one`,
  `parallelEdgeMonodromy_isRoot_iff`: closed-form monodromy matrix, counterexample to the claimed
  real eigenvalue formula, and sharp unit-circle eigenvalue repair.

## Formalization notes

* **Supplemental Material Eqs. (S38)–(S39) (`\label{eq:Eeff1}`, lines 1338–1351)**: Eq. (S38)
  labels the $\mathrm{SU}(2)$ monodromy $U(T)$ as $H_{\mathrm{eff}}$, and Eq. (S39) flips the sign
  of $[\omega(1 + e^{i\omega T})(1 - e^{-i\omega T})]^2 = -4\omega^2\sin^2(\omega T)$ and replaces
  $-4k^2(1 - \cos(\omega T))^2$ by $+4k^2\sin^2(\omega T)$ (`parallelEdgeRadicand_eq`,
  `erratum_eq_S11_claimed_eigenvalues_ne`); repaired in `parallelEdgeMonodromy_isRoot_iff`.
-/

public section

namespace Papers.arxiv_2507_17295

open scoped Matrix

private lemma cos_eq_exp_pair (z : ℂ) :
    Complex.cos z = (Complex.exp (Complex.I * z) + Complex.exp (-Complex.I * z)) / 2 := by
  rw [Complex.cos]; congr 2 <;> [congr 1; congr 1] <;> ring

private lemma sin_eq_exp_pair (z : ℂ) :
    Complex.sin z =
      -Complex.I * (Complex.exp (Complex.I * z) - Complex.exp (-Complex.I * z)) / 2 := by
  rw [Complex.sin]
  have h1 : -z * Complex.I = -Complex.I * z := by ring
  have h2 : z * Complex.I = Complex.I * z := by ring
  rw [h1, h2]; ring

private lemma cos_two_mul_eq_exp_sq (z : ℂ) :
    Complex.cos (2 * z) =
      (Complex.exp (Complex.I * z) ^ 2 + Complex.exp (-Complex.I * z) ^ 2) / 2 := by
  rw [Complex.cos, sq, sq, ← Complex.exp_add, ← Complex.exp_add]
  congr 2 <;> [congr 1; congr 1] <;> ring

/-- Closed-form two-step Pauli monodromy matrix for symmetric opposite-$z$ steps
$P(\nu, 0, z)$ and $P(\nu, 0, -z)$ when $\omega \ne 0$ and $\omega^2 = \nu^2 + z^2$. -/
theorem twoStepFloquetMonodromy_pauliVecMat_symm_eq (T : ℝ) (ν z ω : ℂ)
    (hω0 : ω ≠ 0) (hω : ω ^ 2 = ν ^ 2 + z ^ 2) :
    Matrix.twoStepFloquetMonodromy
        (QuantumInformation.pauliVecMat ν 0 z)
        (QuantumInformation.pauliVecMat ν 0 (-z)) T =
      let Epos := Complex.exp (Complex.I * ω * T)
      let Eneg := Complex.exp (-Complex.I * ω * T)
      !![(ν ^ 2 * Complex.cos (ω * T) + z ^ 2) / ω ^ 2,
          (ν * (1 - Eneg) / (2 * ω ^ 2)) * (z * (1 - Epos) - ω * (1 + Epos));
        (ν * (1 - Eneg) / (2 * ω ^ 2)) * (z * (-1 + Epos) - ω * (1 + Epos)),
          (ν ^ 2 * Complex.cos (ω * T) + z ^ 2) / ω ^ 2] := by
  have hω₁ : ω ^ 2 = ν ^ 2 + 0 ^ 2 + z ^ 2 := by linear_combination hω
  have hω₂ : ω ^ 2 = ν ^ 2 + 0 ^ 2 + (-z) ^ 2 := by linear_combination hω
  have hz2 : z ^ 2 = ω ^ 2 - ν ^ 2 := by linear_combination -hω
  rw [QuantumInformation.twoStepFloquetMonodromy_pauliVecMat T ν 0 z ν 0 (-z) ω ω hω₁ hω₂,
    QuantumInformation.pauliCos_eq_cos, QuantumInformation.pauliSinc_of_ne_zero hω0]
  let u : ℂ := ω * ((T : ℂ) / 2)
  let E : ℂ := Complex.exp (Complex.I * u)
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hEm : Complex.exp (-Complex.I * u) = E⁻¹ := by
    dsimp [E]; rw [← Complex.exp_neg]; congr 1; ring
  have hexp_pos : Complex.exp (Complex.I * ω * T) = E ^ 2 := by
    dsimp [E, u]; rw [sq, ← Complex.exp_add]; congr 1; ring
  have hexp_neg : Complex.exp (-Complex.I * ω * T) = E⁻¹ ^ 2 := by
    rw [← hEm, sq, ← Complex.exp_add]; dsimp [u]; congr 1; ring
  have hcos_half : Complex.cos (ω * ((T : ℂ) / 2)) = (E + E⁻¹) / 2 := by
    rw [cos_eq_exp_pair u, hEm]
  have hsin_half : Complex.sin (ω * ((T : ℂ) / 2)) = -Complex.I * (E - E⁻¹) / 2 := by
    rw [sin_eq_exp_pair u, hEm]
  have hcos_full : Complex.cos (ω * (T : ℂ)) = (E ^ 2 + E⁻¹ ^ 2) / 2 := by
    have hu : ω * (T : ℂ) = 2 * u := by dsimp [u]; ring
    rw [hu, cos_two_mul_eq_exp_sq u, hEm]
  change _ = !![(ν ^ 2 * Complex.cos (ω * T) + z ^ 2) / ω ^ 2,
      (ν * (1 - Complex.exp (-Complex.I * ω * T)) / (2 * ω ^ 2)) *
        (z * (1 - Complex.exp (Complex.I * ω * T)) - ω * (1 + Complex.exp (Complex.I * ω * T)));
    (ν * (1 - Complex.exp (-Complex.I * ω * T)) / (2 * ω ^ 2)) *
        (z * (-1 + Complex.exp (Complex.I * ω * T)) - ω * (1 + Complex.exp (Complex.I * ω * T))),
      (ν ^ 2 * Complex.cos (ω * T) + z ^ 2) / ω ^ 2]
  rw [hcos_half, hsin_half, hcos_full, hexp_pos, hexp_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.zero_eta, Fin.mk_one] <;>
    field_simp [hω0, hE0] <;>
    simp only [Complex.I_sq, hz2] <;>
    ring

/-! ### Single QSH Layer with Parallel Directional Amplification -/

section ParallelAmplification

/-- Effective upper-edge Hamiltonian $H_u(k, \kappa v, \mu') = -i \kappa v I_2 + P(\mu', 0, k)$
(Eq. (S33), harmonizing $k_y v$ in Eqs. (S33)–(S34) with $k, k_y$ in Eqs. (S37)–(S39)). -/
noncomputable def parallelEdgeUpperHam (k κv μ' : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-Complex.I * κv) • 1 + QuantumInformation.pauliVecMat μ' 0 k

/-- Definitional expansion of `parallelEdgeUpperHam`. -/
theorem parallelEdgeUpperHam_def (k κv μ' : ℝ) :
    parallelEdgeUpperHam k κv μ' =
      (-Complex.I * κv) • 1 + QuantumInformation.pauliVecMat μ' 0 k := by rfl

/-- Entry $(0, 0)$ of `parallelEdgeUpperHam k κv μ'`. -/
@[simp, grind =]
theorem parallelEdgeUpperHam_apply_zero_zero (k κv μ' : ℝ) :
    parallelEdgeUpperHam k κv μ' 0 0 = (k : ℂ) - Complex.I * κv := by
  rw [parallelEdgeUpperHam_def]; simp [QuantumInformation.pauliVecMat_apply_zero_zero]; ring

/-- Entry $(0, 1)$ of `parallelEdgeUpperHam k κv μ'`. -/
@[simp, grind =]
theorem parallelEdgeUpperHam_apply_zero_one (k κv μ' : ℝ) :
    parallelEdgeUpperHam k κv μ' 0 1 = μ' := by
  rw [parallelEdgeUpperHam_def]; simp [QuantumInformation.pauliVecMat_apply_zero_one]

/-- Entry $(1, 0)$ of `parallelEdgeUpperHam k κv μ'`. -/
@[simp, grind =]
theorem parallelEdgeUpperHam_apply_one_zero (k κv μ' : ℝ) :
    parallelEdgeUpperHam k κv μ' 1 0 = μ' := by
  rw [parallelEdgeUpperHam_def]; simp [QuantumInformation.pauliVecMat_apply_one_zero]

/-- Entry $(1, 1)$ of `parallelEdgeUpperHam k κv μ'`. -/
@[simp, grind =]
theorem parallelEdgeUpperHam_apply_one_one (k κv μ' : ℝ) :
    parallelEdgeUpperHam k κv μ' 1 1 = -(k : ℂ) - Complex.I * κv := by
  rw [parallelEdgeUpperHam_def]; simp [QuantumInformation.pauliVecMat_apply_one_one]; ring

/-- Effective lower-edge Hamiltonian $H_l(k, \kappa v, \mu') = i \kappa v I_2 + P(\mu', 0, -k)$
(Eq. (S34), harmonizing $k_y v$ with $k \equiv k_y v$). -/
noncomputable def parallelEdgeLowerHam (k κv μ' : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Complex.I * κv) • 1 + QuantumInformation.pauliVecMat μ' 0 (-k)

/-- Definitional expansion of `parallelEdgeLowerHam`. -/
theorem parallelEdgeLowerHam_def (k κv μ' : ℝ) :
    parallelEdgeLowerHam k κv μ' =
      (Complex.I * κv) • 1 + QuantumInformation.pauliVecMat μ' 0 (-k) := by rfl

/-- Entry $(0, 0)$ of `parallelEdgeLowerHam k κv μ'`. -/
@[simp, grind =]
theorem parallelEdgeLowerHam_apply_zero_zero (k κv μ' : ℝ) :
    parallelEdgeLowerHam k κv μ' 0 0 = -(k : ℂ) + Complex.I * κv := by
  rw [parallelEdgeLowerHam_def]; simp [QuantumInformation.pauliVecMat_apply_zero_zero]; ring

/-- Entry $(0, 1)$ of `parallelEdgeLowerHam k κv μ'`. -/
@[simp, grind =]
theorem parallelEdgeLowerHam_apply_zero_one (k κv μ' : ℝ) :
    parallelEdgeLowerHam k κv μ' 0 1 = μ' := by
  rw [parallelEdgeLowerHam_def]; simp [QuantumInformation.pauliVecMat_apply_zero_one]

/-- Entry $(1, 0)$ of `parallelEdgeLowerHam k κv μ'`. -/
@[simp, grind =]
theorem parallelEdgeLowerHam_apply_one_zero (k κv μ' : ℝ) :
    parallelEdgeLowerHam k κv μ' 1 0 = μ' := by
  rw [parallelEdgeLowerHam_def]; simp [QuantumInformation.pauliVecMat_apply_one_zero]

/-- Entry $(1, 1)$ of `parallelEdgeLowerHam k κv μ'`. -/
@[simp, grind =]
theorem parallelEdgeLowerHam_apply_one_one (k κv μ' : ℝ) :
    parallelEdgeLowerHam k κv μ' 1 1 = (k : ℂ) + Complex.I * κv := by
  rw [parallelEdgeLowerHam_def]; simp [QuantumInformation.pauliVecMat_apply_one_one]; ring

/-- Traversal period $T = 2 L_x / v$ across upper and lower edges of length $L_x$. -/
noncomputable def parallelEdgePeriod (Lx v : ℝ) : ℝ := 2 * Lx / v

/-- Definitional expansion of `parallelEdgePeriod`. -/
theorem parallelEdgePeriod_def (Lx v : ℝ) : parallelEdgePeriod Lx v = 2 * Lx / v := by rfl

/-- Two-step Floquet propagator $U(t)$ on $[0, T]$ for parallel directional amplification. -/
noncomputable def parallelEdgeProp (k κv μ' T t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.twoStepFloquetProp (parallelEdgeUpperHam k κv μ') (parallelEdgeLowerHam k κv μ') T t

/-- Definitional expansion of `parallelEdgeProp`. -/
theorem parallelEdgeProp_def (k κv μ' T t : ℝ) :
    parallelEdgeProp k κv μ' T t =
      Matrix.twoStepFloquetProp
        (parallelEdgeUpperHam k κv μ') (parallelEdgeLowerHam k κv μ') T t := by rfl

/-- One-period Floquet monodromy matrix $U(T)$ for parallel directional amplification. -/
noncomputable def parallelEdgeMonodromy (k κv μ' T : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.twoStepFloquetMonodromy (parallelEdgeUpperHam k κv μ') (parallelEdgeLowerHam k κv μ') T

/-- Definitional expansion of `parallelEdgeMonodromy`. -/
theorem parallelEdgeMonodromy_def (k κv μ' T : ℝ) :
    parallelEdgeMonodromy k κv μ' T =
      Matrix.twoStepFloquetMonodromy
        (parallelEdgeUpperHam k κv μ') (parallelEdgeLowerHam k κv μ') T := by rfl

/-- Multi-period Floquet propagator $U(t + n T) = U(t) U(T)^n$ for parallel amplification. -/
noncomputable def parallelEdgePeriodic (k κv μ' T t : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.twoStepFloquetPeriodic
    (parallelEdgeUpperHam k κv μ') (parallelEdgeLowerHam k κv μ') T t n

/-- Definitional expansion of `parallelEdgePeriodic`. -/
theorem parallelEdgePeriodic_def (k κv μ' T t : ℝ) (n : ℕ) :
    parallelEdgePeriodic k κv μ' T t n =
      Matrix.twoStepFloquetPeriodic
        (parallelEdgeUpperHam k κv μ') (parallelEdgeLowerHam k κv μ') T t n := by rfl

/-- Over one full period $T$, the scalar gain/loss shifts $\mp i \kappa v I_2$ cancel identically,
reducing `parallelEdgeMonodromy` to the Hermitian Pauli monodromy of $P(\mu', 0, \pm k)$. -/
theorem parallelEdgeMonodromy_eq_pauliFloquet (k κv μ' T : ℝ) :
    parallelEdgeMonodromy k κv μ' T =
      Matrix.twoStepFloquetMonodromy
        (QuantumInformation.pauliVecMat μ' 0 k)
        (QuantumInformation.pauliVecMat μ' 0 (-k)) T := by
  rw [parallelEdgeMonodromy_def, Matrix.twoStepFloquetMonodromy_def,
    Matrix.twoStepFloquetMonodromy_def, parallelEdgeUpperHam_def, parallelEdgeLowerHam_def]
  have h1 := Matrix.exp_neg_I_smul_add_scalar
    (-Complex.I * κv) (QuantumInformation.pauliVecMat μ' 0 k) ((T : ℂ) / 2)
  have h2 := Matrix.exp_neg_I_smul_add_scalar
    (Complex.I * κv) (QuantumInformation.pauliVecMat μ' 0 (-k)) ((T : ℂ) / 2)
  change NormedSpace.exp ((-Complex.I * ((T : ℂ) / 2)) •
      ((Complex.I * κv) • 1 + QuantumInformation.pauliVecMat μ' 0 (-k))) *
    NormedSpace.exp ((-Complex.I * ((T : ℂ) / 2)) •
      ((-Complex.I * κv) • 1 + QuantumInformation.pauliVecMat μ' 0 k)) = _
  rw [h1, h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add]
  have hsum :
      -Complex.I * ((T : ℂ) / 2) * (Complex.I * κv) +
        -Complex.I * ((T : ℂ) / 2) * (-Complex.I * κv) = 0 := by ring
  rw [hsum, Complex.exp_zero, one_smul]

/-- Exact independence of `parallelEdgeMonodromy` from $\kappa v$. -/
theorem parallelEdgeMonodromy_indep_skinDepth (k κv μ' T : ℝ) :
    parallelEdgeMonodromy k κv μ' T = parallelEdgeMonodromy k 0 μ' T := by
  rw [parallelEdgeMonodromy_eq_pauliFloquet, parallelEdgeMonodromy_eq_pauliFloquet]

/-- Membership of `parallelEdgeMonodromy k κv μ' T` in $\mathrm{SU}(2)$ for all parameters. -/
theorem parallelEdgeMonodromy_mem_specialUnitaryGroup (k κv μ' T : ℝ) :
    parallelEdgeMonodromy k κv μ' T ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [parallelEdgeMonodromy_eq_pauliFloquet]
  have hH1 : (QuantumInformation.pauliVecMat (μ' : ℂ) 0 (k : ℂ)).IsHermitian := by
    simpa using QuantumInformation.pauliVecMat_ofReal_isHermitian μ' 0 k
  have hH2 : (QuantumInformation.pauliVecMat (μ' : ℂ) 0 (-(k : ℂ))).IsHermitian := by
    simpa using QuantumInformation.pauliVecMat_ofReal_isHermitian μ' 0 (-k)
  have htr :
      (QuantumInformation.pauliVecMat (μ' : ℂ) 0 (k : ℂ)).trace +
        (QuantumInformation.pauliVecMat (μ' : ℂ) 0 (-(k : ℂ))).trace = 0 := by
    simp [QuantumInformation.pauliVecMat_trace]
  exact Matrix.twoStepFloquetMonodromy_mem_specialUnitaryGroup hH1 hH2 htr T

/-- Unit determinant $\det U(T) = 1$ for parallel directional amplification. -/
@[simp]
theorem det_parallelEdgeMonodromy (k κv μ' T : ℝ) :
    (parallelEdgeMonodromy k κv μ' T).det = 1 :=
  (parallelEdgeMonodromy_mem_specialUnitaryGroup k κv μ' T).2

/-- Every eigenvalue $\lambda$ of `parallelEdgeMonodromy k κv μ' T` satisfies $|\lambda| = 1$. -/
theorem parallelEdgeMonodromy_eigenvalue_norm_eq_one {k κv μ' T : ℝ}
    {v : Fin 2 → ℂ} (hv0 : v ≠ 0) {μ : ℂ}
    (hv : parallelEdgeMonodromy k κv μ' T *ᵥ v = μ • v) : ‖μ‖ = 1 :=
  Matrix.norm_eigenvalue_eq_one_of_mem_unitaryGroup
    (parallelEdgeMonodromy_mem_specialUnitaryGroup k κv μ' T).1 hv0 hv

/-- Vanishing imaginary part $\frac{1}{T} \log |\lambda| = 0$ of the Floquet quasienergy for every
eigenvalue $\lambda$ of `parallelEdgeMonodromy k κv μ' T`. -/
theorem parallelEdgeMonodromy_quasienergy_im_eq_zero {k κv μ' T : ℝ}
    {v : Fin 2 → ℂ} (hv0 : v ≠ 0) {μ : ℂ}
    (hv : parallelEdgeMonodromy k κv μ' T *ᵥ v = μ • v) :
    (1 / T) * Real.log ‖μ‖ = 0 := by
  rw [parallelEdgeMonodromy_eigenvalue_norm_eq_one hv0 hv, Real.log_one, mul_zero]

/-- Exact stroboscopic $\ell^2$-norm conservation $\|U(T)^n \Phi_0\|_2 = \|\Phi_0\|_2$. -/
theorem norm_parallelEdgePeriodic_stroboscopic (k κv μ' T : ℝ) (Φ₀ : Fin 2 → ℂ) (n : ℕ) :
    ‖WithLp.toLp 2 ((parallelEdgeMonodromy k κv μ' T ^ n) *ᵥ Φ₀)‖ = ‖WithLp.toLp 2 Φ₀‖ :=
  Matrix.norm_toLp_pow_mulVec_eq_of_mem_unitaryGroup
    (parallelEdgeMonodromy_mem_specialUnitaryGroup k κv μ' T).1 Φ₀ n

/-- Unit $\ell^2$-norm of the benchmark initial wavepacket $\Phi_0 = (3/5, 4/5)^T$. -/
theorem norm_parallelEdgeExampleInit :
    ‖WithLp.toLp 2 (![(3 / 5 : ℂ), (4 / 5 : ℂ)] : Fin 2 → ℂ)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (![(3 / 5 : ℂ), (4 / 5 : ℂ)] : Fin 2 → ℂ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ i : Fin 2, ‖(![(3 / 5 : ℂ), (4 / 5 : ℂ)] : Fin 2 → ℂ) i‖ ^ 2 = 1
    rw [Fin.sum_univ_two]; norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 (![(3 / 5 : ℂ), (4 / 5 : ℂ)] : Fin 2 → ℂ))]

/-- Stroboscopic norm invariance $\|U(40)^n (3/5, 4/5)^T\|_2 = 1$ at the benchmark parameters
$k = 3, \kappa v = 24 / 1000, \mu' = 1 / 5, T = 40$. -/
theorem norm_parallelEdgePeriodic_example (n : ℕ) :
    ‖WithLp.toLp 2
      ((parallelEdgeMonodromy 3 (24 / 1000) (1 / 5) 40 ^ n) *ᵥ
        ![(3 / 5 : ℂ), (4 / 5 : ℂ)])‖ = 1 := by
  rw [norm_parallelEdgePeriodic_stroboscopic, norm_parallelEdgeExampleInit]

/-- Uniform intra-period $\ell^2$-norm bound on $[0, T]$ under parallel amplification. -/
theorem norm_parallelEdgeProp_mulVec_le (k κv μ' T t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (Φ₀ : Fin 2 → ℂ) :
    ‖WithLp.toLp 2 (parallelEdgeProp k κv μ' T t *ᵥ Φ₀)‖ ≤
      max 1 (Real.exp (|κv| * (T / 2))) * ‖WithLp.toLp 2 Φ₀‖ := by
  have hT0 : 0 ≤ T := le_trans ht0 htT
  have hmax : Real.exp (|κv| * (T / 2)) = max 1 (Real.exp (|κv| * (T / 2))) :=
    (max_eq_right (Real.one_le_exp (by positivity))).symm
  rw [← hmax, parallelEdgeProp_def]
  have hH1 : (QuantumInformation.pauliVecMat (μ' : ℂ) 0 (k : ℂ)).IsHermitian := by
    simpa using QuantumInformation.pauliVecMat_ofReal_isHermitian μ' 0 k
  have hH2 : (QuantumInformation.pauliVecMat (μ' : ℂ) 0 (-(k : ℂ))).IsHermitian := by
    simpa using QuantumInformation.pauliVecMat_ofReal_isHermitian μ' 0 (-k)
  by_cases hle : t ≤ T / 2
  · rw [Matrix.twoStepFloquetProp_of_le _ _ hle, parallelEdgeUpperHam_def]
    have hexp := Matrix.exp_neg_I_smul_add_scalar
      (-Complex.I * κv) (QuantumInformation.pauliVecMat μ' 0 k) (t : ℂ)
    change ‖WithLp.toLp 2
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) •
        ((-Complex.I * κv) • 1 + QuantumInformation.pauliVecMat μ' 0 k)) *ᵥ Φ₀)‖ ≤ _
    rw [hexp, Matrix.smul_mulVec, WithLp.toLp_smul, norm_smul]
    have hU : NormedSpace.exp ((-Complex.I * (t : ℂ)) •
        QuantumInformation.pauliVecMat (μ' : ℂ) 0 (k : ℂ)) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
      Matrix.exp_neg_I_smul_mem_unitaryGroup hH1 t
    rw [Matrix.norm_toLp_mulVec_eq_of_mem_unitaryGroup hU]
    have hsc : -Complex.I * (t : ℂ) * (-Complex.I * κv) = ((-(κv * t) : ℝ) : ℂ) := by
      push_cast; linear_combination ((κv : ℂ) * t) * Complex.I_sq
    rw [hsc, Complex.norm_exp_ofReal]
    have hexp_le : Real.exp (-(κv * t)) ≤ Real.exp (|κv| * (T / 2)) := by
      apply Real.exp_le_exp.mpr
      calc
        -(κv * t) ≤ |-(κv * t)| := le_abs_self _
        _ = |κv| * t := by rw [abs_neg, abs_mul, abs_of_nonneg ht0]
        _ ≤ |κv| * (T / 2) := mul_le_mul_of_nonneg_left hle (abs_nonneg κv)
    exact mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
  · push Not at hle
    rw [Matrix.twoStepFloquetProp_of_gt _ _ hle, parallelEdgeUpperHam_def,
      parallelEdgeLowerHam_def]
    have hexp1 := Matrix.exp_neg_I_smul_add_scalar
      (-Complex.I * κv) (QuantumInformation.pauliVecMat μ' 0 k) ((T : ℂ) / 2)
    have hexp2 := Matrix.exp_neg_I_smul_add_scalar
      (Complex.I * κv) (QuantumInformation.pauliVecMat μ' 0 (-k)) ((t : ℂ) - (T : ℂ) / 2)
    change ‖WithLp.toLp 2
      ((NormedSpace.exp ((-Complex.I * ((t : ℂ) - (T : ℂ) / 2)) •
          ((Complex.I * κv) • 1 + QuantumInformation.pauliVecMat μ' 0 (-k))) *
        NormedSpace.exp ((-Complex.I * ((T : ℂ) / 2)) •
          ((-Complex.I * κv) • 1 + QuantumInformation.pauliVecMat μ' 0 k))) *ᵥ Φ₀)‖ ≤ _
    rw [hexp1, hexp2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.exp_add,
      Matrix.smul_mulVec, WithLp.toLp_smul, norm_smul]
    have hU1 : NormedSpace.exp ((-Complex.I * ((T : ℂ) / 2)) •
        QuantumInformation.pauliVecMat (μ' : ℂ) 0 (k : ℂ)) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      simpa using Matrix.exp_neg_I_smul_mem_unitaryGroup hH1 (T / 2)
    have hU2 : NormedSpace.exp ((-Complex.I * ((t : ℂ) - (T : ℂ) / 2)) •
        QuantumInformation.pauliVecMat (μ' : ℂ) 0 (-(k : ℂ))) ∈
        Matrix.unitaryGroup (Fin 2) ℂ := by
      simpa using Matrix.exp_neg_I_smul_mem_unitaryGroup hH2 (t - T / 2)
    rw [Matrix.norm_toLp_mulVec_eq_of_mem_unitaryGroup (Submonoid.mul_mem _ hU2 hU1)]
    have hsc :
        -Complex.I * ((t : ℂ) - (T : ℂ) / 2) * (Complex.I * κv) +
          -Complex.I * ((T : ℂ) / 2) * (-Complex.I * κv) = ((κv * (t - T) : ℝ) : ℂ) := by
      push_cast; linear_combination -(κv : ℂ) * ((t : ℂ) - T) * Complex.I_sq
    rw [hsc, Complex.norm_exp_ofReal]
    have hexp_le : Real.exp (κv * (t - T)) ≤ Real.exp (|κv| * (T / 2)) := by
      apply Real.exp_le_exp.mpr
      have hsub : T - t ≤ T / 2 := by linarith
      have hnonneg : 0 ≤ T - t := sub_nonneg.mpr htT
      calc
        κv * (t - T) ≤ |κv * (t - T)| := le_abs_self _
        _ = |κv| * |t - T| := abs_mul _ _
        _ = |κv| * (T - t) := by rw [abs_sub_comm, abs_of_nonneg hnonneg]
        _ ≤ |κv| * (T / 2) := mul_le_mul_of_nonneg_left hsub (abs_nonneg κv)
    exact mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)

/-- Uniform multi-period $\ell^2$-norm bound across all $n \in \mathbb{N}$ and $t \in [0, T]$. -/
theorem norm_parallelEdgePeriodic_mulVec_le (k κv μ' T t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (Φ₀ : Fin 2 → ℂ) (n : ℕ) :
    ‖WithLp.toLp 2 (parallelEdgePeriodic k κv μ' T t n *ᵥ Φ₀)‖ ≤
      max 1 (Real.exp (|κv| * (T / 2))) * ‖WithLp.toLp 2 Φ₀‖ := by
  rw [parallelEdgePeriodic_def, Matrix.twoStepFloquetPeriodic_def, ← Matrix.mulVec_mulVec]
  change ‖WithLp.toLp 2
    (parallelEdgeProp k κv μ' T t *ᵥ ((parallelEdgeMonodromy k κv μ' T ^ n) *ᵥ Φ₀))‖ ≤ _
  exact (norm_parallelEdgeProp_mulVec_le k κv μ' T t ht0 htT _).trans_eq
    (by rw [norm_parallelEdgePeriodic_stroboscopic])

/-- Closed-form $2 \times 2$ monodromy matrix for parallel amplification at
$\omega = \sqrt{\mu'^2 + k^2}$. -/
noncomputable def parallelEdgeDisplayedMat (k μ' T : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let ω : ℂ := Real.sqrt (μ' ^ 2 + k ^ 2)
  let diag : ℂ := ((μ' : ℂ) ^ 2 * Complex.cos (ω * T) + (k : ℂ) ^ 2) / ω ^ 2
  let off₀₁ : ℂ :=
    ((μ' : ℂ) * (1 - Complex.exp (-Complex.I * ω * T)) / (2 * ω ^ 2)) *
      ((k : ℂ) * (1 - Complex.exp (Complex.I * ω * T)) -
        ω * (1 + Complex.exp (Complex.I * ω * T)))
  let off₁₀ : ℂ :=
    ((μ' : ℂ) * (1 - Complex.exp (-Complex.I * ω * T)) / (2 * ω ^ 2)) *
      ((k : ℂ) * (-1 + Complex.exp (Complex.I * ω * T)) -
        ω * (1 + Complex.exp (Complex.I * ω * T)))
  !![diag, off₀₁; off₁₀, diag]

/-- Definitional expansion of `parallelEdgeDisplayedMat`. -/
theorem parallelEdgeDisplayedMat_def (k μ' T : ℝ) :
    parallelEdgeDisplayedMat k μ' T =
      let ω : ℂ := Real.sqrt (μ' ^ 2 + k ^ 2)
      !![((μ' : ℂ) ^ 2 * Complex.cos (ω * T) + (k : ℂ) ^ 2) / ω ^ 2,
          ((μ' : ℂ) * (1 - Complex.exp (-Complex.I * ω * T)) / (2 * ω ^ 2)) *
            ((k : ℂ) * (1 - Complex.exp (Complex.I * ω * T)) -
              ω * (1 + Complex.exp (Complex.I * ω * T)));
        ((μ' : ℂ) * (1 - Complex.exp (-Complex.I * ω * T)) / (2 * ω ^ 2)) *
            ((k : ℂ) * (-1 + Complex.exp (Complex.I * ω * T)) -
              ω * (1 + Complex.exp (Complex.I * ω * T))),
          ((μ' : ℂ) ^ 2 * Complex.cos (ω * T) + (k : ℂ) ^ 2) / ω ^ 2] := by rfl

/-- Exact equality between `parallelEdgeMonodromy` and `parallelEdgeDisplayedMat` for
$\mu'^2 + k^2 \ne 0$. -/
theorem parallelEdgeMonodromy_eq_displayedMat (k κv μ' T : ℝ) (hω : μ' ^ 2 + k ^ 2 ≠ 0) :
    parallelEdgeMonodromy k κv μ' T = parallelEdgeDisplayedMat k μ' T := by
  have hpos : 0 < μ' ^ 2 + k ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hω)
  let ωr : ℝ := Real.sqrt (μ' ^ 2 + k ^ 2)
  have hω0 : (ωr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hω_sq : (ωr : ℂ) ^ 2 = (μ' : ℂ) ^ 2 + (k : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt hpos.le
  rw [parallelEdgeMonodromy_eq_pauliFloquet,
    twoStepFloquetMonodromy_pauliVecMat_symm_eq T μ' k ωr hω0 hω_sq,
    parallelEdgeDisplayedMat_def]

/-- Closed-form componentwise evolution $\Phi(T) = U(T) \Phi_0$ for $\mu'^2 + k^2 \ne 0$. -/
theorem parallelEdgeMonodromy_mulVec_eq (k κv μ' T : ℝ)
    (hω : μ' ^ 2 + k ^ 2 ≠ 0) (Φ₀ : Fin 2 → ℂ) :
    parallelEdgeMonodromy k κv μ' T *ᵥ Φ₀ =
      let ω : ℂ := Real.sqrt (μ' ^ 2 + k ^ 2)
      ![Φ₀ 0 * (((μ' : ℂ) ^ 2 * Complex.cos (ω * T) + (k : ℂ) ^ 2) / ω ^ 2) +
          Φ₀ 1 * (((μ' : ℂ) * (1 - Complex.exp (-Complex.I * ω * T)) / (2 * ω ^ 2)) *
            ((k : ℂ) * (1 - Complex.exp (Complex.I * ω * T)) -
              ω * (1 + Complex.exp (Complex.I * ω * T)))),
        Φ₀ 0 * (((μ' : ℂ) * (1 - Complex.exp (-Complex.I * ω * T)) / (2 * ω ^ 2)) *
            ((k : ℂ) * (-1 + Complex.exp (Complex.I * ω * T)) -
              ω * (1 + Complex.exp (Complex.I * ω * T)))) +
          Φ₀ 1 * (((μ' : ℂ) ^ 2 * Complex.cos (ω * T) + (k : ℂ) ^ 2) / ω ^ 2)] := by
  rw [parallelEdgeMonodromy_eq_displayedMat k κv μ' T hω, parallelEdgeDisplayedMat_def]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Trace of `parallelEdgeMonodromy k κv μ' T` for $\mu'^2 + k^2 \ne 0$. -/
theorem trace_parallelEdgeMonodromy (k κv μ' T : ℝ) (hω : μ' ^ 2 + k ^ 2 ≠ 0) :
    (parallelEdgeMonodromy k κv μ' T).trace =
      2 * (((μ' : ℂ) ^ 2 * Complex.cos ((Real.sqrt (μ' ^ 2 + k ^ 2) : ℂ) * T) + (k : ℂ) ^ 2) /
        (Real.sqrt (μ' ^ 2 + k ^ 2) : ℂ) ^ 2) := by
  rw [parallelEdgeMonodromy_eq_displayedMat k κv μ' T hω, parallelEdgeDisplayedMat_def]
  simp [Matrix.trace, Fin.sum_univ_two, two_mul]

/-- Exact algebraic simplification of the off-diagonal product radicand:
$[\omega(1 + e^{i\theta})(1 - e^{-i\theta})]^2 - [k(1 - e^{i\theta})(1 - e^{-i\theta})]^2 =
-4(\omega^2 \sin^2\theta + k^2(1 - \cos\theta)^2)$. -/
theorem parallelEdgeRadicand_eq (ω k θ : ℝ) :
    ((ω : ℂ) * (1 + Complex.exp (Complex.I * θ)) * (1 - Complex.exp (-Complex.I * θ))) ^ 2 -
      ((k : ℂ) * (1 - Complex.exp (Complex.I * θ)) * (1 - Complex.exp (-Complex.I * θ))) ^ 2 =
      -4 * ((ω : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2 +
        (k : ℂ) ^ 2 * (1 - (Real.cos θ : ℂ)) ^ 2) := by
  rw [Complex.ofReal_sin, Complex.ofReal_cos, sin_eq_exp_pair θ, cos_eq_exp_pair θ]
  let E : ℂ := Complex.exp (Complex.I * θ)
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hEm : Complex.exp (-Complex.I * θ) = E⁻¹ := by
    dsimp [E]; rw [← Complex.exp_neg]; congr 1; ring
  change ((ω : ℂ) * (1 + E) * (1 - Complex.exp (-Complex.I * θ))) ^ 2 -
      ((k : ℂ) * (1 - E) * (1 - Complex.exp (-Complex.I * θ))) ^ 2 =
    -4 * ((ω : ℂ) ^ 2 * (-Complex.I * (E - Complex.exp (-Complex.I * θ)) / 2) ^ 2 +
      (k : ℂ) ^ 2 * (1 - (E + Complex.exp (-Complex.I * θ)) / 2) ^ 2)
  rw [hEm]; field_simp [hE0]
  linear_combination 4 * (ω : ℂ) ^ 2 * (E ^ 2 - 1) ^ 2 * Complex.I_sq

/-- Claimed real monodromy eigenvalue expression at $\omega = \sqrt{\mu'^2 + k^2}$. -/
noncomputable def parallelEdgeClaimedEig (k μ' T sign : ℝ) : ℝ :=
  let ω := Real.sqrt (μ' ^ 2 + k ^ 2)
  (μ' ^ 2 * Real.cos (ω * T) + k ^ 2) / ω ^ 2 +
    sign * (μ' * Real.sin (ω * T) / ω ^ 2) * Real.sqrt (ω ^ 2 + k ^ 2)

/-- Definitional expansion of `parallelEdgeClaimedEig`. -/
theorem parallelEdgeClaimedEig_def (k μ' T sign : ℝ) :
    parallelEdgeClaimedEig k μ' T sign =
      let ω := Real.sqrt (μ' ^ 2 + k ^ 2)
      (μ' ^ 2 * Real.cos (ω * T) + k ^ 2) / ω ^ 2 +
        sign * (μ' * Real.sin (ω * T) / ω ^ 2) * Real.sqrt (ω ^ 2 + k ^ 2) := by rfl

/-- Characteristic polynomial of `parallelEdgeMonodromy k κv μ' T` for $\mu'^2 + k^2 \ne 0$. -/
theorem parallelEdgeMonodromy_charpoly (k κv μ' T : ℝ) (hω : μ' ^ 2 + k ^ 2 ≠ 0) :
    (parallelEdgeMonodromy k κv μ' T).charpoly =
      Polynomial.X ^ 2 -
        Polynomial.C
          (2 * (((μ' : ℂ) ^ 2 * Complex.cos ((Real.sqrt (μ' ^ 2 + k ^ 2) : ℂ) * T) +
            (k : ℂ) ^ 2) / (Real.sqrt (μ' ^ 2 + k ^ 2) : ℂ) ^ 2)) *
          Polynomial.X + 1 := by
  rw [Matrix.charpoly_fin_two, trace_parallelEdgeMonodromy k κv μ' T hω,
    det_parallelEdgeMonodromy, map_one]

/-- Counterexample to `parallelEdgeClaimedEig` at $(k, \kappa v, \mu', T) = (0, 0, 1, \pi / 2)$:
`parallelEdgeClaimedEig` gives $\pm 1$, whereas $\chi_{U(\pi / 2)}(X) = X^2 + 1$. -/
theorem erratum_eq_S11_claimed_eigenvalues_ne :
    (0 : ℝ) < 1 ^ 2 + 0 ^ 2 ∧
      parallelEdgeClaimedEig 0 1 (Real.pi / 2) 1 = 1 ∧
      parallelEdgeClaimedEig 0 1 (Real.pi / 2) (-1) = -1 ∧
      (parallelEdgeMonodromy 0 0 1 (Real.pi / 2)).charpoly = Polynomial.X ^ 2 + 1 ∧
      ¬ (parallelEdgeMonodromy 0 0 1 (Real.pi / 2)).charpoly.IsRoot
        (parallelEdgeClaimedEig 0 1 (Real.pi / 2) 1 : ℂ) ∧
      ¬ (parallelEdgeMonodromy 0 0 1 (Real.pi / 2)).charpoly.IsRoot
        (parallelEdgeClaimedEig 0 1 (Real.pi / 2) (-1) : ℂ) := by
  have hpos : (0 : ℝ) < 1 ^ 2 + 0 ^ 2 := by norm_num
  have hsqrt1 : Real.sqrt (1 ^ 2 + 0 ^ 2) = 1 := by norm_num
  have hclaim_pos : parallelEdgeClaimedEig 0 1 (Real.pi / 2) 1 = 1 := by
    rw [parallelEdgeClaimedEig_def]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hclaim_neg : parallelEdgeClaimedEig 0 1 (Real.pi / 2) (-1) = -1 := by
    rw [parallelEdgeClaimedEig_def]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hchar : (parallelEdgeMonodromy 0 0 1 (Real.pi / 2)).charpoly = Polynomial.X ^ 2 + 1 := by
    rw [parallelEdgeMonodromy_charpoly 0 0 1 (Real.pi / 2) (by norm_num)]
    have hcos : Complex.cos ((Real.sqrt (1 ^ 2 + 0 ^ 2) : ℂ) * (Real.pi / 2 : ℝ)) = 0 := by
      rw [hsqrt1, Complex.ofReal_one, one_mul, ← Complex.ofReal_cos, Real.cos_pi_div_two,
        Complex.ofReal_zero]
    rw [hcos]; simp
  refine ⟨hpos, hclaim_pos, hclaim_neg, hchar, ?_, ?_⟩ <;>
    simp [hchar, hclaim_pos, hclaim_neg, Polynomial.IsRoot.def]

/-- Sharp unit-modulus eigenvalue formula $\lambda_{\pm}$ for `parallelEdgeMonodromy`. -/
noncomputable def parallelEdgeTrueEig (k μ' T sign : ℝ) : ℂ :=
  let ω := Real.sqrt (μ' ^ 2 + k ^ 2)
  (((μ' ^ 2 * Real.cos (ω * T) + k ^ 2) / ω ^ 2 : ℝ) : ℂ) +
    Complex.I *
      ((sign * (|μ'| / ω ^ 2) *
        Real.sqrt (ω ^ 2 * Real.sin (ω * T) ^ 2 + k ^ 2 * (1 - Real.cos (ω * T)) ^ 2) : ℝ) : ℂ)

/-- Definitional expansion of `parallelEdgeTrueEig`. -/
theorem parallelEdgeTrueEig_def (k μ' T sign : ℝ) :
    parallelEdgeTrueEig k μ' T sign =
      let ω := Real.sqrt (μ' ^ 2 + k ^ 2)
      (((μ' ^ 2 * Real.cos (ω * T) + k ^ 2) / ω ^ 2 : ℝ) : ℂ) +
        Complex.I *
          ((sign * (|μ'| / ω ^ 2) *
            Real.sqrt (ω ^ 2 * Real.sin (ω * T) ^ 2 +
              k ^ 2 * (1 - Real.cos (ω * T)) ^ 2) : ℝ) : ℂ) := by rfl

private lemma parallelEdgeTrueEig_normSq_eq_one (k μ' T : ℝ) (hω : μ' ^ 2 + k ^ 2 ≠ 0)
    {sign : ℝ} (hs : sign = 1 ∨ sign = -1) :
    let ω := Real.sqrt (μ' ^ 2 + k ^ 2)
    ((μ' ^ 2 * Real.cos (ω * T) + k ^ 2) / ω ^ 2) ^ 2 +
      (sign * (|μ'| / ω ^ 2) *
        Real.sqrt (ω ^ 2 * Real.sin (ω * T) ^ 2 + k ^ 2 * (1 - Real.cos (ω * T)) ^ 2)) ^ 2 =
      1 := by
  intro ω
  have hpos : 0 < μ' ^ 2 + k ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hω)
  have hω0 : ω ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hω_sq : ω ^ 2 = μ' ^ 2 + k ^ 2 := Real.sq_sqrt hpos.le
  have hk_sq : k ^ 2 = ω ^ 2 - μ' ^ 2 := by linarith
  have hrad_nonneg : 0 ≤ ω ^ 2 * Real.sin (ω * T) ^ 2 + k ^ 2 * (1 - Real.cos (ω * T)) ^ 2 := by
    positivity
  have hsign_sq : sign ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsin_sq : Real.sin (ω * T) ^ 2 = 1 - Real.cos (ω * T) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (ω * T)]
  rw [mul_pow, mul_pow, hsign_sq, one_mul, div_pow, div_pow, sq_abs, Real.sq_sqrt hrad_nonneg,
    hsin_sq, hk_sq]
  field_simp [hω0]; ring

/-- Both repaired eigenvalues $\lambda_{\pm}$ satisfy $|\lambda_{\pm}| = 1$ for
$\mu'^2 + k^2 \ne 0$. -/
theorem parallelEdgeTrueEig_norm_eq_one (k μ' T : ℝ) (hω : μ' ^ 2 + k ^ 2 ≠ 0)
    {sign : ℝ} (hs : sign = 1 ∨ sign = -1) :
    ‖parallelEdgeTrueEig k μ' T sign‖ = 1 := by
  have hsq : ‖parallelEdgeTrueEig k μ' T sign‖ ^ 2 = 1 := by
    rw [parallelEdgeTrueEig_def, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero, zero_add, Complex.add_im,
      Complex.mul_im, sq]
    simpa only [sq] using parallelEdgeTrueEig_normSq_eq_one k μ' T hω hs
  nlinarith [norm_nonneg (parallelEdgeTrueEig k μ' T sign)]

/-- Exact characteristic root characterization for `parallelEdgeMonodromy k κv μ' T`. -/
theorem parallelEdgeMonodromy_isRoot_iff (k κv μ' T : ℝ) (hω : μ' ^ 2 + k ^ 2 ≠ 0) (μ : ℂ) :
    (parallelEdgeMonodromy k κv μ' T).charpoly.IsRoot μ ↔
      μ = parallelEdgeTrueEig k μ' T 1 ∨ μ = parallelEdgeTrueEig k μ' T (-1) := by
  rw [parallelEdgeMonodromy_charpoly k κv μ' T hω, Polynomial.IsRoot.def]
  let ω := Real.sqrt (μ' ^ 2 + k ^ 2)
  let a : ℝ := (μ' ^ 2 * Real.cos (ω * T) + k ^ 2) / ω ^ 2
  let b : ℝ :=
    (|μ'| / ω ^ 2) *
      Real.sqrt (ω ^ 2 * Real.sin (ω * T) ^ 2 + k ^ 2 * (1 - Real.cos (ω * T)) ^ 2)
  have hab : a ^ 2 + b ^ 2 = 1 := by
    simpa [a, b, one_mul] using parallelEdgeTrueEig_normSq_eq_one k μ' T hω (Or.inl rfl)
  have ha_cast :
      (((μ' : ℂ) ^ 2 * Complex.cos ((ω : ℂ) * T) + (k : ℂ) ^ 2) / (ω : ℂ) ^ 2) = (a : ℂ) := by
    dsimp [a]; rw [← Complex.ofReal_mul, ← Complex.ofReal_cos]; push_cast; rfl
  have hp : parallelEdgeTrueEig k μ' T 1 = (a : ℂ) + Complex.I * (b : ℂ) := by
    simp [parallelEdgeTrueEig_def, ω, a, b]
  have hm : parallelEdgeTrueEig k μ' T (-1) = (a : ℂ) - Complex.I * (b : ℂ) := by
    rw [parallelEdgeTrueEig_def]; dsimp [ω, a, b]; push_cast; ring
  rw [ha_cast, hp, hm]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  have hhab_c : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = 1 := by exact_mod_cast hab
  have hfac :
      μ ^ 2 - 2 * (a : ℂ) * μ + 1 =
        (μ - ((a : ℂ) + Complex.I * (b : ℂ))) * (μ - ((a : ℂ) - Complex.I * (b : ℂ))) := by
    linear_combination -hhab_c + (b : ℂ) ^ 2 * Complex.I_sq
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

end ParallelAmplification

end Papers.arxiv_2507_17295
