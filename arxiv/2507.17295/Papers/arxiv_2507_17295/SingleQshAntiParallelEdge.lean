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

public import Papers.arxiv_2507_17295.SingleQshParallelEdge

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.Positivity

/-!
# Effective Floquet Edge-State Theory in Single QSH Layers: Anti-Parallel Amplification

This module formalizes Supplemental Material Subsection S4.2 (`arxiv_v3.tex`, Eqs. (S40)–(S50) &
Example S4.2.2, lines 1367–1476, with `\label{eq:Ueff2}`
at line 1389, `\label{eq:ImEeff2}` at line 1448, and `\label{eq:ImReOmega}` at line 1458) for a
single quantum spin Hall (QSH) layer under anti-parallel non-Hermitian skin-effect directional
amplification under standard Lean axioms, together with compiling counterexamples and sharp
spectral repairs for the monodromy eigenvalue formulas.

## Main declarations

- `antiParallelEdgeUpperHam`, `antiParallelEdgeLowerHam`, `antiParallelEdgeProp`,
  `antiParallelEdgeMonodromy`, `antiParallelOmegaSq`, `antiParallelOmegaSq_eq_add_sq`,
  `antiParallelDisplayedMat`, `antiParallelEdgeMonodromy_eq_displayedMat`,
  `antiParallelEdgeMonodromy_mulVec_eq`: non-Hermitian edge Hamiltonians, complex squared
  frequency $\omega'^2 = \nu'^2 + (k - i\kappa)^2$, and closed-form monodromy matrix.
- `det_antiParallelEdgeMonodromy`, `antiParallelBigOmega`, `antiParallelBigOmega_eq_exp_forms`,
  `antiParallelBigOmega_im`, `antiParallelBigOmega_re`, `trace_antiParallelEdgeMonodromy`:
  unit determinant, $\Omega$ parameter identities, exact real/imaginary decompositions, and
  monodromy trace $2(1 + 2\Omega^2)$.
- `antiParallelClaimedEig`, `antiParallelClaimedEig_im`, `antiParallelEdgeMonodromy_charpoly`,
  `antiParallelEdgeMonodromy_charpoly_eval_claimedEig`, `erratum_eq_S20_claimed_eigenvalues_ne`,
  `erratum_eq_S20_nonHermitian_claimed_eigenvalues_ne`,
  `erratum_eq_S20_example_claimed_eigenvalues_ne`, `antiParallelEdgeMonodromy_isRoot_iff`:
  residual $-4\Omega^4$ of $(1 \pm \Omega)^2 + \Omega^2$, Hermitian and non-Hermitian
  counterexamples, and sharp $\sqrt{1 + \Omega^2}$ eigenvalue repair.
- `antiParallelEdgeMonodromy_exists_amplified_iff`,
  `exists_amplified_orbit_antiParallelEdgeMonodromy_zero_momentum`,
  `exists_amplified_orbit_antiParallelEdgeMonodromy_zero_momentum_example`,
  `exists_amplified_orbit_antiParallelEdgeMonodromy_nonHermitian`: exact amplification
  criterion $1 + 2\Omega^2 \notin [-1, 1]$ and unconditional stroboscopic divergence.

## Formalization notes

* **Supplemental Material Eqs. (S46) & (S48)–(S49) (`\label{eq:ImEeff2}`, lines 1412–1435,
  1442–1449)**:
  omitting the factor $\sqrt{1 + \Omega^2}$ yields $(1 \pm \Omega)^2 + \Omega^2$, where
  $\chi_{U'(T)}$ evaluates to $-4\Omega^4 \ne 0$ whenever $\Omega \ne 0$
  (`antiParallelEdgeMonodromy_charpoly_eval_claimedEig`, `erratum_eq_S20_claimed_eigenvalues_ne`,
  `erratum_eq_S20_nonHermitian_claimed_eigenvalues_ne`); repaired in
  `antiParallelEdgeMonodromy_isRoot_iff` and `antiParallelEdgeMonodromy_exists_amplified_iff`.
-/

public section

namespace Papers.arxiv_2507_17295

open scoped Matrix

private lemma cos_eq_exp_pair' (z : ℂ) :
    Complex.cos z = (Complex.exp (Complex.I * z) + Complex.exp (-Complex.I * z)) / 2 := by
  rw [Complex.cos]; congr 2 <;> [congr 1; congr 1] <;> ring

private lemma sin_eq_exp_pair' (z : ℂ) :
    Complex.sin z =
      -Complex.I * (Complex.exp (Complex.I * z) - Complex.exp (-Complex.I * z)) / 2 := by
  rw [Complex.sin]
  have h1 : -z * Complex.I = -Complex.I * z := by ring
  have h2 : z * Complex.I = Complex.I * z := by ring
  rw [h1, h2]; ring

/-! ### Single QSH Layer with Anti-Parallel Directional Amplification -/

section AntiParallelAmplification

/-- Effective upper-layer Hamiltonian $H'_u(k, \kappa, \nu') = P(\nu', 0, k - i \kappa)$ for
anti-parallel directional amplification. -/
noncomputable def antiParallelEdgeUpperHam (k κ ν' : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliVecMat ν' 0 ((k : ℂ) - Complex.I * κ)

/-- Definitional expansion of `antiParallelEdgeUpperHam`. -/
theorem antiParallelEdgeUpperHam_def (k κ ν' : ℝ) :
    antiParallelEdgeUpperHam k κ ν' =
      QuantumInformation.pauliVecMat ν' 0 ((k : ℂ) - Complex.I * κ) := by rfl

/-- Entry $(0, 0)$ of `antiParallelEdgeUpperHam k κ ν'`. -/
@[simp, grind =]
theorem antiParallelEdgeUpperHam_apply_zero_zero (k κ ν' : ℝ) :
    antiParallelEdgeUpperHam k κ ν' 0 0 = (k : ℂ) - Complex.I * κ := by
  rw [antiParallelEdgeUpperHam_def]; simp [QuantumInformation.pauliVecMat_apply_zero_zero]

/-- Entry $(0, 1)$ of `antiParallelEdgeUpperHam k κ ν'`. -/
@[simp, grind =]
theorem antiParallelEdgeUpperHam_apply_zero_one (k κ ν' : ℝ) :
    antiParallelEdgeUpperHam k κ ν' 0 1 = ν' := by
  rw [antiParallelEdgeUpperHam_def]; simp [QuantumInformation.pauliVecMat_apply_zero_one]

/-- Entry $(1, 0)$ of `antiParallelEdgeUpperHam k κ ν'`. -/
@[simp, grind =]
theorem antiParallelEdgeUpperHam_apply_one_zero (k κ ν' : ℝ) :
    antiParallelEdgeUpperHam k κ ν' 1 0 = ν' := by
  rw [antiParallelEdgeUpperHam_def]; simp [QuantumInformation.pauliVecMat_apply_one_zero]

/-- Entry $(1, 1)$ of `antiParallelEdgeUpperHam k κ ν'`. -/
@[simp, grind =]
theorem antiParallelEdgeUpperHam_apply_one_one (k κ ν' : ℝ) :
    antiParallelEdgeUpperHam k κ ν' 1 1 = -(k : ℂ) + Complex.I * κ := by
  rw [antiParallelEdgeUpperHam_def]; simp [QuantumInformation.pauliVecMat_apply_one_one]; ring

/-- Effective lower-layer Hamiltonian $H'_l(k, \kappa, \nu') = P(\nu', 0, -k + i \kappa)$ for
anti-parallel directional amplification. -/
noncomputable def antiParallelEdgeLowerHam (k κ ν' : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliVecMat ν' 0 (-(k : ℂ) + Complex.I * κ)

/-- Definitional expansion of `antiParallelEdgeLowerHam`. -/
theorem antiParallelEdgeLowerHam_def (k κ ν' : ℝ) :
    antiParallelEdgeLowerHam k κ ν' =
      QuantumInformation.pauliVecMat ν' 0 (-(k : ℂ) + Complex.I * κ) := by rfl

/-- Entry $(0, 0)$ of `antiParallelEdgeLowerHam k κ ν'`. -/
@[simp, grind =]
theorem antiParallelEdgeLowerHam_apply_zero_zero (k κ ν' : ℝ) :
    antiParallelEdgeLowerHam k κ ν' 0 0 = -(k : ℂ) + Complex.I * κ := by
  rw [antiParallelEdgeLowerHam_def]; simp [QuantumInformation.pauliVecMat_apply_zero_zero]

/-- Entry $(0, 1)$ of `antiParallelEdgeLowerHam k κ ν'`. -/
@[simp, grind =]
theorem antiParallelEdgeLowerHam_apply_zero_one (k κ ν' : ℝ) :
    antiParallelEdgeLowerHam k κ ν' 0 1 = ν' := by
  rw [antiParallelEdgeLowerHam_def]; simp [QuantumInformation.pauliVecMat_apply_zero_one]

/-- Entry $(1, 0)$ of `antiParallelEdgeLowerHam k κ ν'`. -/
@[simp, grind =]
theorem antiParallelEdgeLowerHam_apply_one_zero (k κ ν' : ℝ) :
    antiParallelEdgeLowerHam k κ ν' 1 0 = ν' := by
  rw [antiParallelEdgeLowerHam_def]; simp [QuantumInformation.pauliVecMat_apply_one_zero]

/-- Entry $(1, 1)$ of `antiParallelEdgeLowerHam k κ ν'`. -/
@[simp, grind =]
theorem antiParallelEdgeLowerHam_apply_one_one (k κ ν' : ℝ) :
    antiParallelEdgeLowerHam k κ ν' 1 1 = (k : ℂ) - Complex.I * κ := by
  rw [antiParallelEdgeLowerHam_def]; simp [QuantumInformation.pauliVecMat_apply_one_one]; ring

/-- Piecewise-constant two-step Floquet propagator $U'(t)$ on $[0, T]$ for anti-parallel
directional amplification. -/
noncomputable def antiParallelEdgeProp (k κ ν' T t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.twoStepFloquetProp
    (antiParallelEdgeUpperHam k κ ν') (antiParallelEdgeLowerHam k κ ν') T t

/-- Definitional expansion of `antiParallelEdgeProp`. -/
theorem antiParallelEdgeProp_def (k κ ν' T t : ℝ) :
    antiParallelEdgeProp k κ ν' T t =
      Matrix.twoStepFloquetProp
        (antiParallelEdgeUpperHam k κ ν') (antiParallelEdgeLowerHam k κ ν') T t := by rfl

/-- One-period Floquet monodromy matrix $U'(T)$ for anti-parallel directional amplification. -/
noncomputable def antiParallelEdgeMonodromy (k κ ν' T : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.twoStepFloquetMonodromy
    (antiParallelEdgeUpperHam k κ ν') (antiParallelEdgeLowerHam k κ ν') T

/-- Definitional expansion of `antiParallelEdgeMonodromy`. -/
theorem antiParallelEdgeMonodromy_def (k κ ν' T : ℝ) :
    antiParallelEdgeMonodromy k κ ν' T =
      Matrix.twoStepFloquetMonodromy
        (antiParallelEdgeUpperHam k κ ν') (antiParallelEdgeLowerHam k κ ν') T := by rfl

/-- Complex squared frequency $\omega'^2 = \nu'^2 + k^2 - \kappa^2 - 2 i k \kappa$. -/
noncomputable def antiParallelOmegaSq (k κ ν' : ℝ) : ℂ :=
  (ν' : ℂ) ^ 2 + (k : ℂ) ^ 2 - (κ : ℂ) ^ 2 - 2 * Complex.I * k * κ

/-- Definitional expansion of `antiParallelOmegaSq`. -/
theorem antiParallelOmegaSq_def (k κ ν' : ℝ) :
    antiParallelOmegaSq k κ ν' =
      (ν' : ℂ) ^ 2 + (k : ℂ) ^ 2 - (κ : ℂ) ^ 2 - 2 * Complex.I * k * κ := by rfl

/-- Algebraic factorization $\omega'^2 = \nu'^2 + (k - i \kappa)^2$. -/
theorem antiParallelOmegaSq_eq_add_sq (k κ ν' : ℝ) :
    antiParallelOmegaSq k κ ν' = (ν' : ℂ) ^ 2 + ((k : ℂ) - Complex.I * κ) ^ 2 := by
  rw [antiParallelOmegaSq_def]; linear_combination -(κ : ℂ) ^ 2 * Complex.I_sq

/-- Closed-form $2 \times 2$ monodromy matrix for anti-parallel directional amplification in terms
of $A = -1 + \exp(i \omega' T)$. -/
noncomputable def antiParallelDisplayedMat (k κ ν' T : ℝ) (ω' : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let A : ℂ := -1 + Complex.exp (Complex.I * ω' * T)
  let Em : ℂ := Complex.exp (-Complex.I * ω' * T)
  let diag : ℂ :=
    Em * (A ^ 2 * (ν' : ℂ) ^ 2 + 2 * Complex.exp (Complex.I * ω' * T) * ω' ^ 2) / (2 * ω' ^ 2)
  let off₀₁ : ℂ :=
    -(A * Em * (ν' : ℂ) * (A * k - Complex.I * A * κ + (A + 2) * ω')) / (2 * ω' ^ 2)
  let off₁₀ : ℂ :=
    -(A * Em * (ν' : ℂ) * (-A * k + Complex.I * A * κ + (A + 2) * ω')) / (2 * ω' ^ 2)
  !![diag, off₀₁; off₁₀, diag]

/-- Definitional expansion of `antiParallelDisplayedMat`. -/
theorem antiParallelDisplayedMat_def (k κ ν' T : ℝ) (ω' : ℂ) :
    antiParallelDisplayedMat k κ ν' T ω' =
      let A : ℂ := -1 + Complex.exp (Complex.I * ω' * T)
      let Em : ℂ := Complex.exp (-Complex.I * ω' * T)
      !![Em * (A ^ 2 * (ν' : ℂ) ^ 2 + 2 * Complex.exp (Complex.I * ω' * T) * ω' ^ 2) /
            (2 * ω' ^ 2),
          -(A * Em * (ν' : ℂ) * (A * k - Complex.I * A * κ + (A + 2) * ω')) / (2 * ω' ^ 2);
        -(A * Em * (ν' : ℂ) * (-A * k + Complex.I * A * κ + (A + 2) * ω')) / (2 * ω' ^ 2),
          Em * (A ^ 2 * (ν' : ℂ) ^ 2 + 2 * Complex.exp (Complex.I * ω' * T) * ω' ^ 2) /
            (2 * ω' ^ 2)] := by rfl

/-- Exact equality between `antiParallelEdgeMonodromy k κ ν' T` and
`antiParallelDisplayedMat k κ ν' T ω'` whenever $\omega' \ne 0$ and
$\omega'^2 = \mathrm{antiParallelOmegaSq}(k, \kappa, \nu')$. -/
theorem antiParallelEdgeMonodromy_eq_displayedMat (k κ ν' T : ℝ) {ω' : ℂ}
    (hω0 : ω' ≠ 0) (hω : ω' ^ 2 = antiParallelOmegaSq k κ ν') :
    antiParallelEdgeMonodromy k κ ν' T = antiParallelDisplayedMat k κ ν' T ω' := by
  let z : ℂ := (k : ℂ) - Complex.I * κ
  have hneg : -(k : ℂ) + Complex.I * κ = -z := by dsimp [z]; ring
  have hω_z : ω' ^ 2 = (ν' : ℂ) ^ 2 + z ^ 2 := hω.trans (antiParallelOmegaSq_eq_add_sq k κ ν')
  have hz2 : z ^ 2 = ω' ^ 2 - (ν' : ℂ) ^ 2 := by linear_combination -hω_z
  rw [antiParallelEdgeMonodromy_def, antiParallelEdgeUpperHam_def, antiParallelEdgeLowerHam_def,
    hneg, twoStepFloquetMonodromy_pauliVecMat_symm_eq T ν' z ω' hω0 hω_z,
    antiParallelDisplayedMat_def]
  let Ep : ℂ := Complex.exp (Complex.I * ω' * T)
  have hEp0 : Ep ≠ 0 := Complex.exp_ne_zero _
  have hEm : Complex.exp (-Complex.I * ω' * T) = Ep⁻¹ := by
    dsimp [Ep]; rw [← Complex.exp_neg]; congr 1; ring
  have hcos : Complex.cos (ω' * T) = (Ep + Ep⁻¹) / 2 := by
    rw [cos_eq_exp_pair' (ω' * T)]
    have h1 : Complex.I * (ω' * T) = Complex.I * ω' * T := by ring
    have h2 : -Complex.I * (ω' * T) = -Complex.I * ω' * T := by ring
    rw [h1, h2, hEm]
  change !![((ν' : ℂ) ^ 2 * Complex.cos (ω' * T) + z ^ 2) / ω' ^ 2,
      ((ν' : ℂ) * (1 - Complex.exp (-Complex.I * ω' * T)) / (2 * ω' ^ 2)) *
        (z * (1 - Ep) - ω' * (1 + Ep));
    ((ν' : ℂ) * (1 - Complex.exp (-Complex.I * ω' * T)) / (2 * ω' ^ 2)) *
        (z * (-1 + Ep) - ω' * (1 + Ep)),
      ((ν' : ℂ) ^ 2 * Complex.cos (ω' * T) + z ^ 2) / ω' ^ 2] =
    !![Complex.exp (-Complex.I * ω' * T) *
          ((-1 + Ep) ^ 2 * (ν' : ℂ) ^ 2 + 2 * Ep * ω' ^ 2) / (2 * ω' ^ 2),
        -((-1 + Ep) * Complex.exp (-Complex.I * ω' * T) * (ν' : ℂ) *
          ((-1 + Ep) * k - Complex.I * (-1 + Ep) * κ + ((-1 + Ep) + 2) * ω')) / (2 * ω' ^ 2);
      -((-1 + Ep) * Complex.exp (-Complex.I * ω' * T) * (ν' : ℂ) *
          (-(-1 + Ep) * k + Complex.I * (-1 + Ep) * κ + ((-1 + Ep) + 2) * ω')) / (2 * ω' ^ 2),
        Complex.exp (-Complex.I * ω' * T) *
          ((-1 + Ep) ^ 2 * (ν' : ℂ) ^ 2 + 2 * Ep * ω' ^ 2) / (2 * ω' ^ 2)]
  rw [hcos, hEm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.zero_eta, Fin.mk_one] <;>
    field_simp [hω0, hEp0]
  · rw [hz2]; ring
  · dsimp [z]; ring
  · dsimp [z]; ring
  · rw [hz2]; ring

/-- Componentwise one-period evolution $\Phi'(T) = U'(T) \Phi_0$ for anti-parallel directional
amplification. -/
theorem antiParallelEdgeMonodromy_mulVec_eq (k κ ν' T : ℝ) {ω' : ℂ}
    (hω0 : ω' ≠ 0) (hω : ω' ^ 2 = antiParallelOmegaSq k κ ν') (Φ₀ : Fin 2 → ℂ) :
    antiParallelEdgeMonodromy k κ ν' T *ᵥ Φ₀ =
      let A : ℂ := -1 + Complex.exp (Complex.I * ω' * T)
      let Em : ℂ := Complex.exp (-Complex.I * ω' * T)
      ![Φ₀ 0 * (Em * (A ^ 2 * (ν' : ℂ) ^ 2 + 2 * Complex.exp (Complex.I * ω' * T) * ω' ^ 2) /
            (2 * ω' ^ 2)) +
          Φ₀ 1 * (-(A * Em * (ν' : ℂ) * (A * k - Complex.I * A * κ + (A + 2) * ω')) /
            (2 * ω' ^ 2)),
        Φ₀ 0 * (-(A * Em * (ν' : ℂ) * (-A * k + Complex.I * A * κ + (A + 2) * ω')) /
            (2 * ω' ^ 2)) +
          Φ₀ 1 * (Em * (A ^ 2 * (ν' : ℂ) ^ 2 + 2 * Complex.exp (Complex.I * ω' * T) * ω' ^ 2) /
            (2 * ω' ^ 2))] := by
  rw [antiParallelEdgeMonodromy_eq_displayedMat k κ ν' T hω0 hω, antiParallelDisplayedMat_def]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Unconditional unit determinant $\det U'(T) = 1$ for anti-parallel amplification. -/
@[simp]
theorem det_antiParallelEdgeMonodromy (k κ ν' T : ℝ) :
    (antiParallelEdgeMonodromy k κ ν' T).det = 1 := by
  rw [antiParallelEdgeMonodromy_def, antiParallelEdgeUpperHam_def, antiParallelEdgeLowerHam_def]
  exact QuantumInformation.det_twoStepFloquetMonodromy_pauliVecMat T _ _ _ _ _ _

/-- Complex modulation parameter $\Omega = \frac{i \nu' \sin(\omega' T / 2)}{\omega'}$. -/
noncomputable def antiParallelBigOmega (ν' T : ℝ) (ω' : ℂ) : ℂ :=
  Complex.I * ν' * Complex.sin (ω' * T / 2) / ω'

/-- Definitional expansion of `antiParallelBigOmega`. -/
theorem antiParallelBigOmega_def (ν' T : ℝ) (ω' : ℂ) :
    antiParallelBigOmega ν' T ω' = Complex.I * ν' * Complex.sin (ω' * T / 2) / ω' := by rfl

/-- Three-way algebraic equivalence for $\Omega$ with $A = -1 + \exp(i \omega' T)$ and
$\omega' \ne 0$. -/
theorem antiParallelBigOmega_eq_exp_forms (ν' T : ℝ) {ω' : ℂ} (hω0 : ω' ≠ 0) :
    let A : ℂ := -1 + Complex.exp (Complex.I * ω' * T)
    (A * (ν' : ℂ) / (2 * ω')) * Complex.exp (-Complex.I * ω' * T / 2) =
        ((ν' : ℂ) / (2 * ω')) *
          (Complex.exp (Complex.I * ω' * T / 2) - Complex.exp (-Complex.I * ω' * T / 2)) ∧
      ((ν' : ℂ) / (2 * ω')) *
          (Complex.exp (Complex.I * ω' * T / 2) - Complex.exp (-Complex.I * ω' * T / 2)) =
        antiParallelBigOmega ν' T ω' := by
  intro A
  let E : ℂ := Complex.exp (Complex.I * ω' * T / 2)
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hEm : Complex.exp (-Complex.I * ω' * T / 2) = E⁻¹ := by
    dsimp [E]; rw [← Complex.exp_neg]; congr 1; ring
  have hE2 : Complex.exp (Complex.I * ω' * T) = E ^ 2 := by
    dsimp [E]; rw [sq, ← Complex.exp_add]; congr 1; ring
  refine ⟨?_, ?_⟩
  · dsimp [A]
    change ((-1 + Complex.exp (Complex.I * ω' * T)) * (ν' : ℂ) / (2 * ω')) *
        Complex.exp (-Complex.I * ω' * T / 2) =
      ((ν' : ℂ) / (2 * ω')) * (E - Complex.exp (-Complex.I * ω' * T / 2))
    rw [hE2, hEm]; field_simp [hω0, hE0]; ring
  · rw [antiParallelBigOmega_def, sin_eq_exp_pair' (ω' * T / 2)]
    have h1 : Complex.I * (ω' * T / 2) = Complex.I * ω' * T / 2 := by ring
    have h2 : -Complex.I * (ω' * T / 2) = -Complex.I * ω' * T / 2 := by ring
    rw [h1, h2]
    field_simp [hω0]
    simp only [Complex.I_sq]
    ring

private lemma complex_sin_re_im_decomp (z : ℂ) :
    Complex.sin z =
      ((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ) +
        ((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * Complex.I := by
  conv_lhs => rw [← Complex.re_add_im z, Complex.sin_add]
  rw [Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  push_cast; ring

/-- Exact imaginary-part formula for $\Omega$ when $\omega' \ne 0$ and
$\omega'^2 = \nu'^2 + k^2 - \kappa^2 - 2 i k \kappa$. -/
theorem antiParallelBigOmega_im (k κ ν' T : ℝ) {ω' : ℂ}
    (hω0 : ω' ≠ 0) (hω : ω' ^ 2 = antiParallelOmegaSq k κ ν') :
    (antiParallelBigOmega ν' T ω').im =
      ω'.re * ν' * Real.cosh (ω'.im * T / 2) * Real.sin (ω'.re * T / 2) /
          ‖antiParallelOmegaSq k κ ν'‖ +
        ω'.im * ν' * Real.cos (ω'.re * T / 2) * Real.sinh (ω'.im * T / 2) /
          ‖antiParallelOmegaSq k κ ν'‖ := by
  have hnsq : Complex.normSq ω' = ‖antiParallelOmegaSq k κ ν'‖ := by
    rw [Complex.normSq_eq_norm_sq, ← norm_pow, hω]
  have hre : (ω' * (T : ℂ) / 2).re = ω'.re * T / 2 := by
    simp [mul_div_assoc]
  have him : (ω' * (T : ℂ) / 2).im = ω'.im * T / 2 := by
    simp [mul_div_assoc]
  rw [antiParallelBigOmega_def, complex_sin_re_im_decomp (ω' * (T : ℂ) / 2), hre, him,
    Complex.div_im, hnsq]
  have hnorm_ne : ‖antiParallelOmegaSq k κ ν'‖ ≠ 0 := by
    rw [← hnsq]; exact (Complex.normSq_pos.mpr hω0).ne'
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp [hnorm_ne]; ring

/-- Exact real-part formula for $\Omega$ when $\omega' \ne 0$ and
$\omega'^2 = \nu'^2 + k^2 - \kappa^2 - 2 i k \kappa$. -/
theorem antiParallelBigOmega_re (k κ ν' T : ℝ) {ω' : ℂ}
    (hω0 : ω' ≠ 0) (hω : ω' ^ 2 = antiParallelOmegaSq k κ ν') :
    (antiParallelBigOmega ν' T ω').re =
      ω'.im * ν' * Real.cosh (ω'.im * T / 2) * Real.sin (ω'.re * T / 2) /
          ‖antiParallelOmegaSq k κ ν'‖ -
        ω'.re * ν' * Real.cos (ω'.re * T / 2) * Real.sinh (ω'.im * T / 2) /
          ‖antiParallelOmegaSq k κ ν'‖ := by
  have hnsq : Complex.normSq ω' = ‖antiParallelOmegaSq k κ ν'‖ := by
    rw [Complex.normSq_eq_norm_sq, ← norm_pow, hω]
  have hre : (ω' * (T : ℂ) / 2).re = ω'.re * T / 2 := by
    simp [mul_div_assoc]
  have him : (ω' * (T : ℂ) / 2).im = ω'.im * T / 2 := by
    simp [mul_div_assoc]
  rw [antiParallelBigOmega_def, complex_sin_re_im_decomp (ω' * (T : ℂ) / 2), hre, him,
    Complex.div_re, hnsq]
  have hnorm_ne : ‖antiParallelOmegaSq k κ ν'‖ ≠ 0 := by
    rw [← hnsq]; exact (Complex.normSq_pos.mpr hω0).ne'
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp [hnorm_ne]; ring

/-- Closed-form trace $\mathrm{tr}\,U'(T) = 2(1 + 2\Omega^2)$ for anti-parallel directional
amplification. -/
theorem trace_antiParallelEdgeMonodromy (k κ ν' T : ℝ) {ω' : ℂ}
    (hω0 : ω' ≠ 0) (hω : ω' ^ 2 = antiParallelOmegaSq k κ ν') :
    (antiParallelEdgeMonodromy k κ ν' T).trace =
      2 * (1 + 2 * antiParallelBigOmega ν' T ω' ^ 2) := by
  rw [antiParallelEdgeMonodromy_eq_displayedMat k κ ν' T hω0 hω, antiParallelDisplayedMat_def]
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hΩ : antiParallelBigOmega ν' T ω' =
      ((-1 + Complex.exp (Complex.I * ω' * T)) * (ν' : ℂ) / (2 * ω')) *
        Complex.exp (-Complex.I * ω' * T / 2) := by
    have hforms := antiParallelBigOmega_eq_exp_forms ν' T hω0
    exact (hforms.1.trans hforms.2).symm
  let E : ℂ := Complex.exp (Complex.I * ω' * T / 2)
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hEm_half : Complex.exp (-Complex.I * ω' * T / 2) = E⁻¹ := by
    dsimp [E]; rw [← Complex.exp_neg]; congr 1; ring
  have hEp : Complex.exp (Complex.I * ω' * T) = E ^ 2 := by
    dsimp [E]; rw [sq, ← Complex.exp_add]; congr 1; ring
  have hEm : Complex.exp (-Complex.I * ω' * T) = E⁻¹ ^ 2 := by
    rw [← hEm_half, sq, ← Complex.exp_add]; congr 1; ring
  rw [hΩ, hEp, hEm, hEm_half]
  field_simp [hω0, hE0]; ring

/-- Claimed monodromy eigenvalue expression $(1 + \mathrm{sign} \cdot \Omega)^2 + \Omega^2$. -/
noncomputable def antiParallelClaimedEig (Ω sign : ℂ) : ℂ :=
  (1 + sign * Ω) ^ 2 + Ω ^ 2

/-- Definitional expansion of `antiParallelClaimedEig`. -/
theorem antiParallelClaimedEig_def (Ω sign : ℂ) :
    antiParallelClaimedEig Ω sign = (1 + sign * Ω) ^ 2 + Ω ^ 2 := by rfl

/-- Imaginary part $2\,\mathrm{Im}\,\Omega\,(2\,\mathrm{Re}\,\Omega \pm 1)$ of
`antiParallelClaimedEig`. -/
theorem antiParallelClaimedEig_im (Ω : ℂ) {sign : ℝ} (hs : sign = 1 ∨ sign = -1) :
    (antiParallelClaimedEig Ω sign).im = 2 * Ω.im * (2 * Ω.re + sign) := by
  rw [antiParallelClaimedEig_def]
  rcases hs with rfl | rfl <;>
    simp [sq, Complex.add_im, Complex.mul_im] <;> ring

/-- Characteristic polynomial $\chi_{U'(T)}(X) = X^2 - 2(1 + 2\Omega^2) X + 1$ of
`antiParallelEdgeMonodromy`. -/
theorem antiParallelEdgeMonodromy_charpoly (k κ ν' T : ℝ) {ω' : ℂ}
    (hω0 : ω' ≠ 0) (hω : ω' ^ 2 = antiParallelOmegaSq k κ ν') :
    (antiParallelEdgeMonodromy k κ ν' T).charpoly =
      Polynomial.X ^ 2 -
        Polynomial.C (2 * (1 + 2 * antiParallelBigOmega ν' T ω' ^ 2)) * Polynomial.X + 1 := by
  rw [Matrix.charpoly_fin_two, trace_antiParallelEdgeMonodromy k κ ν' T hω0 hω,
    det_antiParallelEdgeMonodromy, map_one]

/-- Evaluating $\chi_{U'(T)}(X)$ at $(1 \pm \Omega)^2 + \Omega^2$ yields $-4\Omega^4$ (nonzero
whenever $\Omega \ne 0$). -/
theorem antiParallelEdgeMonodromy_charpoly_eval_claimedEig (k κ ν' T : ℝ) {ω' sign : ℂ}
    (hω0 : ω' ≠ 0) (hω : ω' ^ 2 = antiParallelOmegaSq k κ ν') (hs : sign = 1 ∨ sign = -1) :
    (antiParallelEdgeMonodromy k κ ν' T).charpoly.eval
        (antiParallelClaimedEig (antiParallelBigOmega ν' T ω') sign) =
      -4 * antiParallelBigOmega ν' T ω' ^ 4 := by
  rw [antiParallelEdgeMonodromy_charpoly k κ ν' T hω0 hω, antiParallelClaimedEig_def]
  rcases hs with rfl | rfl <;> simp <;> ring

/-- Counterexample to `antiParallelClaimedEig` at the Hermitian point
$(k, \kappa, \nu', T) = (0, 0, 1, \pi)$ with $\omega' = 1$: $\Omega = i$ and
$U'(\pi) = -I_2$ (double root $-1$), whereas $(1 \pm \Omega)^2 + \Omega^2 = -1 \pm 2i$ has
modulus $\sqrt{5} > 1$ and is not a root of $\chi_{U'(\pi)}$. -/
theorem erratum_eq_S20_claimed_eigenvalues_ne :
    (1 : ℂ) ^ 2 = antiParallelOmegaSq 0 0 1 ∧
      antiParallelBigOmega 1 Real.pi 1 = Complex.I ∧
      antiParallelEdgeMonodromy 0 0 1 Real.pi = -1 ∧
      antiParallelClaimedEig Complex.I 1 = -1 + 2 * Complex.I ∧
      antiParallelClaimedEig Complex.I (-1) = -1 - 2 * Complex.I ∧
      1 < ‖antiParallelClaimedEig Complex.I 1‖ ∧
      ¬ (antiParallelEdgeMonodromy 0 0 1 Real.pi).charpoly.IsRoot
        (antiParallelClaimedEig Complex.I 1) ∧
      ¬ (antiParallelEdgeMonodromy 0 0 1 Real.pi).charpoly.IsRoot
        (antiParallelClaimedEig Complex.I (-1)) := by
  have hω : (1 : ℂ) ^ 2 = antiParallelOmegaSq 0 0 1 := by
    rw [antiParallelOmegaSq_def]; norm_num
  have hΩ : antiParallelBigOmega 1 Real.pi 1 = Complex.I := by
    rw [antiParallelBigOmega_def]
    have hsin : Complex.sin ((1 : ℂ) * Real.pi / 2) = 1 := by
      rw [one_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_sin,
        Real.sin_pi_div_two, Complex.ofReal_one]
    rw [hsin]; simp
  have hU : antiParallelEdgeMonodromy 0 0 1 Real.pi = -1 := by
    rw [antiParallelEdgeMonodromy_eq_displayedMat 0 0 1 Real.pi one_ne_zero hω,
      antiParallelDisplayedMat_def]
    have hexp_pos : Complex.exp (Complex.I * Real.pi) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    have hexp_neg : Complex.exp (-(Complex.I * Real.pi)) = -1 := by
      rw [Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I, inv_neg, inv_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.zero_eta, Fin.mk_one, hexp_pos, hexp_neg] <;> norm_num
  have hc1 : antiParallelClaimedEig Complex.I 1 = -1 + 2 * Complex.I := by
    rw [antiParallelClaimedEig_def]
    linear_combination 2 * Complex.I_sq
  have hc2 : antiParallelClaimedEig Complex.I (-1) = -1 - 2 * Complex.I := by
    rw [antiParallelClaimedEig_def]
    linear_combination 2 * Complex.I_sq
  have hnorm : 1 < ‖antiParallelClaimedEig Complex.I 1‖ := by
    have hsq : (1 : ℝ) ^ 2 < ‖antiParallelClaimedEig Complex.I 1‖ ^ 2 := by
      rw [hc1, Complex.sq_norm, Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg (antiParallelClaimedEig Complex.I 1)]
  refine ⟨hω, hΩ, hU, hc1, hc2, hnorm, ?_, ?_⟩
  · rw [Polynomial.IsRoot.def, ← hΩ,
      antiParallelEdgeMonodromy_charpoly_eval_claimedEig 0 0 1 Real.pi one_ne_zero hω
        (Or.inl rfl), hΩ]
    have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
    rw [hI4]; norm_num
  · rw [Polynomial.IsRoot.def, ← hΩ,
      antiParallelEdgeMonodromy_charpoly_eval_claimedEig 0 0 1 Real.pi one_ne_zero hω
        (Or.inr rfl), hΩ]
    have hI4 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
    rw [hI4]; norm_num

private lemma complex_sin_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    Complex.sin z ≠ 0 := by
  intro h0
  have hdecomp := complex_sin_re_im_decomp z
  rw [h0] at hdecomp
  have hre : Real.sin z.re * Real.cosh z.im = 0 := by
    have h := congrArg Complex.re hdecomp.symm
    simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
      Complex.zero_re] using h
  have him : Real.cos z.re * Real.sinh z.im = 0 := by
    have h := congrArg Complex.im hdecomp.symm
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
      Complex.ofReal_re, Complex.I_re, mul_one, mul_zero, zero_add, add_zero,
      Complex.zero_im] using h
  have hsin : Real.sin z.re = 0 :=
    (mul_eq_zero.mp hre).resolve_right (Real.cosh_pos z.im).ne'
  have hsinh : Real.sinh z.im ≠ 0 := by
    rw [Real.sinh_eq]
    intro hs0
    have he : Real.exp z.im = Real.exp (-z.im) := by linarith
    have heq : z.im = -z.im := Real.exp_injective he
    exact hz (by linarith)
  have hcos : Real.cos z.re = 0 := (mul_eq_zero.mp him).resolve_right hsinh
  have h1 := Real.sin_sq_add_cos_sq z.re
  rw [hsin, hcos] at h1
  norm_num at h1

/-- For all non-Hermitian parameters $k \ne 0, \kappa \ne 0, \nu' \ne 0, T \ne 0$ and any
$\omega'$ with $\omega'^2 = \mathrm{antiParallelOmegaSq}(k, \kappa, \nu')$, neither branch of
`antiParallelClaimedEig` is a characteristic root of `antiParallelEdgeMonodromy k κ ν' T`. -/
theorem erratum_eq_S20_nonHermitian_claimed_eigenvalues_ne
    {k κ ν' T : ℝ} (hk : k ≠ 0) (hκ : κ ≠ 0) (hν : ν' ≠ 0) (hT : T ≠ 0)
    {ω' : ℂ} (hω : ω' ^ 2 = antiParallelOmegaSq k κ ν') :
    ω' ≠ 0 ∧ antiParallelBigOmega ν' T ω' ≠ 0 ∧
      ¬ (antiParallelEdgeMonodromy k κ ν' T).charpoly.IsRoot
        (antiParallelClaimedEig (antiParallelBigOmega ν' T ω') 1) ∧
      ¬ (antiParallelEdgeMonodromy k κ ν' T).charpoly.IsRoot
        (antiParallelClaimedEig (antiParallelBigOmega ν' T ω') (-1)) := by
  have him_sq : (ω' ^ 2).im ≠ 0 := by
    rw [hω, antiParallelOmegaSq_def]
    have him_eq :
        ((ν' : ℂ) ^ 2 + (k : ℂ) ^ 2 - (κ : ℂ) ^ 2 - 2 * Complex.I * k * κ).im =
          -2 * k * κ := by simp [sq]
    rw [him_eq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hk) hκ
  have hω_im : ω'.im ≠ 0 := by
    intro him0
    apply him_sq
    simp [sq, Complex.mul_im, him0]
  have hω0 : ω' ≠ 0 := fun h0 ↦ hω_im (by simp [h0])
  have hz_im : (ω' * (T : ℂ) / 2).im ≠ 0 := by
    simp [mul_div_assoc, hω_im, hT]
  have hΩ_ne : antiParallelBigOmega ν' T ω' ≠ 0 := by
    rw [antiParallelBigOmega_def]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hν))
        (complex_sin_ne_zero_of_im_ne_zero hz_im))
      hω0
  have hpow4 : -4 * antiParallelBigOmega ν' T ω' ^ 4 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 4 hΩ_ne)
  refine ⟨hω0, hΩ_ne, ?_, ?_⟩
  · rw [Polynomial.IsRoot.def,
      antiParallelEdgeMonodromy_charpoly_eval_claimedEig k κ ν' T hω0 hω (Or.inl rfl)]
    exact hpow4
  · rw [Polynomial.IsRoot.def,
      antiParallelEdgeMonodromy_charpoly_eval_claimedEig k κ ν' T hω0 hω (Or.inr rfl)]
    exact hpow4

/-- Concrete non-Hermitian counterexample at the numerical benchmark parameters
$(k, \kappa, \nu', T) = (3, 1 / 10, 1 / 5, 40)$. -/
theorem erratum_eq_S20_example_claimed_eigenvalues_ne :
    ∃ ω' : ℂ, ω' ^ 2 = antiParallelOmegaSq 3 (1 / 10) (1 / 5) ∧ ω' ≠ 0 ∧
      ¬ (antiParallelEdgeMonodromy 3 (1 / 10) (1 / 5) 40).charpoly.IsRoot
        (antiParallelClaimedEig (antiParallelBigOmega (1 / 5) 40 ω') 1) ∧
      ¬ (antiParallelEdgeMonodromy 3 (1 / 10) (1 / 5) 40).charpoly.IsRoot
        (antiParallelClaimedEig (antiParallelBigOmega (1 / 5) 40 ω') (-1)) := by
  obtain ⟨ω', hω⟩ :=
    IsAlgClosed.exists_pow_nat_eq (antiParallelOmegaSq 3 (1 / 10) (1 / 5)) (by decide : 0 < 2)
  obtain ⟨hω0, _, h1, h2⟩ := erratum_eq_S20_nonHermitian_claimed_eigenvalues_ne
    (by norm_num) (by norm_num) (by norm_num) (by norm_num : (40 : ℝ) ≠ 0) hω
  exact ⟨ω', hω, hω0, h1, h2⟩

/-- Sharp eigenvalue repair for `antiParallelEdgeMonodromy`: for any $s \in \mathbb{C}$ with
$s^2 = 1 + \Omega^2$, the characteristic roots of $U'(T)$ are precisely
$1 + 2\Omega^2 \pm 2 \Omega s$. -/
theorem antiParallelEdgeMonodromy_isRoot_iff (k κ ν' T : ℝ) {ω' s : ℂ}
    (hω0 : ω' ≠ 0) (hω : ω' ^ 2 = antiParallelOmegaSq k κ ν')
    (hs : s ^ 2 = 1 + antiParallelBigOmega ν' T ω' ^ 2) (μ : ℂ) :
    (antiParallelEdgeMonodromy k κ ν' T).charpoly.IsRoot μ ↔
      μ = 1 + 2 * antiParallelBigOmega ν' T ω' ^ 2 +
          2 * antiParallelBigOmega ν' T ω' * s ∨
        μ = 1 + 2 * antiParallelBigOmega ν' T ω' ^ 2 -
          2 * antiParallelBigOmega ν' T ω' * s := by
  let Ω := antiParallelBigOmega ν' T ω'
  rw [antiParallelEdgeMonodromy_charpoly k κ ν' T hω0 hω, Polynomial.IsRoot.def]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  have hfac :
      μ ^ 2 - 2 * (1 + 2 * Ω ^ 2) * μ + 1 =
        (μ - (1 + 2 * Ω ^ 2 + 2 * Ω * s)) * (μ - (1 + 2 * Ω ^ 2 - 2 * Ω * s)) := by
    linear_combination 4 * Ω ^ 2 * hs
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma isRoot_charpoly_iff_exists_eigenvector_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : M.det = 1) (μ : ℂ) :
    M.charpoly.IsRoot μ ↔ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  constructor
  · intro hroot
    have hspec : μ ∈ spectrum ℂ M := Matrix.mem_spectrum_of_isRoot_charpoly hroot
    have hspec' : μ ∈ spectrum ℂ (LinearMap.toMatrixAlgEquiv'.symm M) := by
      rwa [AlgEquiv.spectrum_eq]
    obtain ⟨v, hv⟩ :=
      (Module.End.HasUnifEigenvalue.of_mem_spectrum hspec').exists_hasUnifEigenvector
    exact ⟨v, hv.2, by simpa using hv.1⟩
  · rintro ⟨v, hv0, hv⟩
    have hch : M *ᵥ (M *ᵥ v) - M.trace • (M *ᵥ v) + M.det • v = 0 := by
      ext i
      fin_cases i <;>
        simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two, Matrix.trace,
          Matrix.det_fin_two] <;>
        ring
    rw [hv, Matrix.mulVec_smul, hv, hdet, smul_smul, smul_smul, ← sq, ← sub_smul, ← add_smul]
      at hch
    rw [Matrix.charpoly_fin_two, hdet, map_one, Polynomial.IsRoot.def]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    exact (smul_eq_zero.mp hch).resolve_right hv0

private lemma exists_root_norm_gt_one_quadratic_iff (w : ℂ) :
    (∃ μ : ℂ, μ ^ 2 - 2 * w * μ + 1 = 0 ∧ 1 < ‖μ‖) ↔ w.im ≠ 0 ∨ 1 < |w.re| := by
  constructor
  · rintro ⟨μ, hμ, hgt⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hw_im, hw_re⟩
    have hw_eq : w = (w.re : ℂ) := Complex.ext rfl hw_im
    have hw_sq : w.re ^ 2 ≤ 1 := by
      have h := sq_le_sq.mpr (by simpa using hw_re : |w.re| ≤ |(1 : ℝ)|)
      linarith
    have hnonneg : 0 ≤ 1 - w.re ^ 2 := by linarith
    let b : ℝ := Real.sqrt (1 - w.re ^ 2)
    have hb_sq : (b : ℂ) ^ 2 = 1 - (w.re : ℂ) ^ 2 := by
      exact_mod_cast Real.sq_sqrt hnonneg
    have hfac :
        μ ^ 2 - 2 * w * μ + 1 =
          (μ - ((w.re : ℂ) + Complex.I * b)) * (μ - ((w.re : ℂ) - Complex.I * b)) := by
      rw [hw_eq]
      linear_combination -hb_sq + (b : ℂ) ^ 2 * Complex.I_sq
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hμ
    have hnorm1 : ‖μ‖ ^ 2 = 1 := by
      rcases hμ with rfl | rfl <;>
        rw [Complex.sq_norm, Complex.normSq_apply] <;>
        simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, zero_mul, Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero,
          Complex.add_im, Complex.sub_im, Complex.mul_im, ← sq, b] <;>
        ring_nf <;>
        rw [Real.sq_sqrt hnonneg] <;>
        ring
    nlinarith [norm_nonneg μ]
  · intro hw
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (w ^ 2 - 1) (by decide : 0 < 2)
    let μ₁ : ℂ := w + u
    let μ₂ : ℂ := w - u
    have hr₁ : μ₁ ^ 2 - 2 * w * μ₁ + 1 = 0 := by dsimp [μ₁]; linear_combination hu
    have hr₂ : μ₂ ^ 2 - 2 * w * μ₂ + 1 = 0 := by dsimp [μ₂]; linear_combination hu
    have hprod : μ₁ * μ₂ = 1 := by dsimp [μ₁, μ₂]; linear_combination -hu
    have hnprod : ‖μ₁‖ * ‖μ₂‖ = 1 := by rw [← norm_mul, hprod, norm_one]
    by_cases h1 : 1 < ‖μ₁‖
    · exact ⟨μ₁, hr₁, h1⟩
    · by_cases h2 : 1 < ‖μ₂‖
      · exact ⟨μ₂, hr₂, h2⟩
      · exfalso
        push Not at h1 h2
        have hn1 : ‖μ₁‖ = 1 := by nlinarith [norm_nonneg μ₁, norm_nonneg μ₂]
        have hμ1_ne : μ₁ ≠ 0 := fun h0 ↦ by simp [h0] at hn1
        have hconj : μ₁ * starRingEnd ℂ μ₁ = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn1, one_pow, Complex.ofReal_one]
        have hμ2_eq : μ₂ = starRingEnd ℂ μ₁ :=
          mul_left_cancel₀ hμ1_ne (hprod.trans hconj.symm)
        have h2w : 2 * w = 2 * (μ₁.re : ℂ) := by
          have hsum : μ₁ + μ₂ = 2 * w := by dsimp [μ₁, μ₂]; ring
          rw [← hsum, hμ2_eq, Complex.add_conj]
          push_cast; ring
        have hw_eq : w = (μ₁.re : ℂ) := mul_left_cancel₀ two_ne_zero h2w
        have hw_im0 : w.im = 0 := by simp [hw_eq]
        have hw_re_le : |w.re| ≤ 1 := by
          have hre_eq : w.re = μ₁.re := by simp [hw_eq]
          rw [hre_eq, ← hn1]
          exact Complex.abs_re_le_norm μ₁
        rcases hw with him | hre
        · exact him hw_im0
        · linarith

/-- **Exact exponential amplification criterion**: `antiParallelEdgeMonodromy k κ ν' T` admits an
eigenvalue $\mu$ with $|\mu| > 1$ (and a nonzero eigenvector) if and only if
$1 + 2\Omega^2 \notin [-1, 1]$. -/
theorem antiParallelEdgeMonodromy_exists_amplified_iff (k κ ν' T : ℝ) {ω' : ℂ}
    (hω0 : ω' ≠ 0) (hω : ω' ^ 2 = antiParallelOmegaSq k κ ν') :
    (∃ μ : ℂ, ∃ v : Fin 2 → ℂ,
        v ≠ 0 ∧ antiParallelEdgeMonodromy k κ ν' T *ᵥ v = μ • v ∧ 1 < ‖μ‖) ↔
      (1 + 2 * antiParallelBigOmega ν' T ω' ^ 2).im ≠ 0 ∨
        1 < |(1 + 2 * antiParallelBigOmega ν' T ω' ^ 2).re| := by
  rw [← exists_root_norm_gt_one_quadratic_iff (1 + 2 * antiParallelBigOmega ν' T ω' ^ 2)]
  constructor
  · rintro ⟨μ, v, hv0, hv, hgt⟩
    have hroot : (antiParallelEdgeMonodromy k κ ν' T).charpoly.IsRoot μ :=
      (isRoot_charpoly_iff_exists_eigenvector_fin_two _
        (det_antiParallelEdgeMonodromy k κ ν' T) μ).mpr ⟨v, hv0, hv⟩
    rw [antiParallelEdgeMonodromy_charpoly k κ ν' T hω0 hω, Polynomial.IsRoot.def] at hroot
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] at hroot
    exact ⟨μ, hroot, hgt⟩
  · rintro ⟨μ, hμ, hgt⟩
    have hroot : (antiParallelEdgeMonodromy k κ ν' T).charpoly.IsRoot μ := by
      rw [antiParallelEdgeMonodromy_charpoly k κ ν' T hω0 hω, Polynomial.IsRoot.def]
      simpa using hμ
    obtain ⟨v, hv0, hv⟩ :=
      (isRoot_charpoly_iff_exists_eigenvector_fin_two _
        (det_antiParallelEdgeMonodromy k κ ν' T) μ).mp hroot
    exact ⟨μ, v, hv0, hv, hgt⟩

/-- Stroboscopic exponential growth at $k = 0$ in the skin-dominated regime $|\nu'| < \kappa$
whenever $\sqrt{\kappa^2 - \nu'^2} < |\nu'| \sinh(\sqrt{\kappa^2 - \nu'^2} T / 2)$. -/
theorem exists_amplified_orbit_antiParallelEdgeMonodromy_zero_momentum
    {κ ν' T : ℝ} (hνκ : |ν'| < κ)
    (hamp : Real.sqrt (κ ^ 2 - ν' ^ 2) <
      |ν'| * Real.sinh (Real.sqrt (κ ^ 2 - ν' ^ 2) * T / 2)) :
    ∃ μ : ℂ, ∃ v : Fin 2 → ℂ,
      v ≠ 0 ∧ antiParallelEdgeMonodromy 0 κ ν' T *ᵥ v = μ • v ∧ 1 < ‖μ‖ ∧
        Filter.Tendsto
          (fun n : ℕ ↦ ‖WithLp.toLp 2 ((antiParallelEdgeMonodromy 0 κ ν' T ^ n) *ᵥ v)‖)
          Filter.atTop Filter.atTop := by
  have hκ_pos : 0 < κ := lt_of_le_of_lt (abs_nonneg ν') hνκ
  have hdiff_pos : 0 < κ ^ 2 - ν' ^ 2 := by
    have hsq : |ν'| ^ 2 < κ ^ 2 := sq_lt_sq.mpr (by rwa [abs_abs, abs_of_pos hκ_pos])
    rw [sq_abs] at hsq; linarith
  let β : ℝ := Real.sqrt (κ ^ 2 - ν' ^ 2)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hdiff_pos
  let ω' : ℂ := Complex.I * β
  have hω0 : ω' ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hβ_pos.ne')
  have hω : ω' ^ 2 = antiParallelOmegaSq 0 κ ν' := by
    rw [antiParallelOmegaSq_def]
    dsimp [ω']
    have hβ2 : (β : ℂ) ^ 2 = (κ : ℂ) ^ 2 - (ν' : ℂ) ^ 2 := by
      exact_mod_cast Real.sq_sqrt hdiff_pos.le
    linear_combination (β : ℂ) ^ 2 * Complex.I_sq - hβ2
  let r : ℝ := ν' * Real.sinh (β * T / 2) / β
  have hΩ : antiParallelBigOmega ν' T ω' = Complex.I * (r : ℂ) := by
    rw [antiParallelBigOmega_def]
    dsimp [ω', r]
    have harg : Complex.I * (β : ℂ) * T / 2 = ((β * T / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.sin_mul_I, ← Complex.ofReal_sinh]
    push_cast
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hβ_pos.ne']
  have hgt1 : 1 < |(1 + 2 * antiParallelBigOmega ν' T ω' ^ 2).re| := by
    have hr_gt : 1 < |r| := by
      dsimp [r]
      rw [abs_div, abs_mul, abs_of_pos hβ_pos, one_lt_div hβ_pos]
      have hsinh_nonneg : 0 ≤ Real.sinh (β * T / 2) := by
        nlinarith [hβ_pos, abs_nonneg ν']
      rwa [abs_of_nonneg hsinh_nonneg]
    have hr_sq : 1 < r ^ 2 := by
      have h1 : (1 : ℝ) ^ 2 < |r| ^ 2 := sq_lt_sq.mpr (by rwa [abs_one, abs_abs])
      rw [sq_abs] at h1; linarith
    have hre : (1 + 2 * antiParallelBigOmega ν' T ω' ^ 2).re = 1 - 2 * r ^ 2 := by
      have hc : 1 + 2 * antiParallelBigOmega ν' T ω' ^ 2 = ((1 - 2 * r ^ 2 : ℝ) : ℂ) := by
        rw [hΩ]; push_cast
        linear_combination 2 * (r : ℂ) ^ 2 * Complex.I_sq
      rw [hc, Complex.ofReal_re]
    rw [hre, abs_of_neg (by linarith)]
    linarith
  obtain ⟨μ, v, hv0, hv, hμ⟩ :=
    (antiParallelEdgeMonodromy_exists_amplified_iff 0 κ ν' T hω0 hω).mpr (Or.inr hgt1)
  exact ⟨μ, v, hv0, hv, hμ, Matrix.tendsto_norm_toLp_pow_mulVec_atTop hμ hv0 hv⟩

/-- Unconditional stroboscopic growth at $(k, \kappa, \nu', T) = (0, 5 / 4, 3 / 4, 4)$. -/
theorem exists_amplified_orbit_antiParallelEdgeMonodromy_zero_momentum_example :
    ∃ μ : ℂ, ∃ v : Fin 2 → ℂ,
      v ≠ 0 ∧ antiParallelEdgeMonodromy 0 (5 / 4) (3 / 4) 4 *ᵥ v = μ • v ∧ 1 < ‖μ‖ ∧
        Filter.Tendsto
          (fun n : ℕ ↦
            ‖WithLp.toLp 2 ((antiParallelEdgeMonodromy 0 (5 / 4) (3 / 4) 4 ^ n) *ᵥ v)‖)
          Filter.atTop Filter.atTop := by
  apply exists_amplified_orbit_antiParallelEdgeMonodromy_zero_momentum (by norm_num)
  have hsqrt : Real.sqrt ((5 / 4 : ℝ) ^ 2 - (3 / 4) ^ 2) = 1 := by norm_num
  rw [hsqrt]
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    have he1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have hmul : (2 : ℝ) * 2 < Real.exp 1 * Real.exp 1 := by nlinarith
    rw [← Real.exp_add] at hmul
    norm_num at hmul ⊢
    exact hmul
  have hexp_neg2 : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsinh2 : (3 / 2 : ℝ) < Real.sinh 2 := by
    rw [Real.sinh_eq]
    linarith
  have harg : (1 : ℝ) * 4 / 2 = 2 := by norm_num
  rw [harg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  linarith

/-- Unconditional stroboscopic exponential amplification at the fully generic non-Hermitian point
$(k, \kappa, \nu', T) = (1, 3, 4, \pi)$ where $k \ne 0, \kappa \ne 0, \nu' \ne 0, T > 0$. -/
theorem exists_amplified_orbit_antiParallelEdgeMonodromy_nonHermitian :
    ∃ μ : ℂ, ∃ v : Fin 2 → ℂ,
      v ≠ 0 ∧ antiParallelEdgeMonodromy 1 3 4 Real.pi *ᵥ v = μ • v ∧ 1 < ‖μ‖ ∧
        Filter.Tendsto
          (fun n : ℕ ↦ ‖WithLp.toLp 2 ((antiParallelEdgeMonodromy 1 3 4 Real.pi ^ n) *ᵥ v)‖)
          Filter.atTop Filter.atTop := by
  let ω' : ℂ := 3 - Complex.I
  have hω0 : ω' ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [ω'] at hre
  have hω : ω' ^ 2 = antiParallelOmegaSq 1 3 4 := by
    rw [antiParallelOmegaSq_def]; dsimp [ω']
    linear_combination Complex.I_sq
  have hnorm_sq : ‖antiParallelOmegaSq 1 3 4‖ = 10 := by
    have hsq : ‖antiParallelOmegaSq 1 3 4‖ ^ 2 = 10 ^ 2 := by
      rw [← hω, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp [ω']; norm_num
    nlinarith [norm_nonneg (antiParallelOmegaSq 1 3 4)]
  have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
    have h : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h, Real.sin_add_pi, Real.sin_pi_div_two]
  have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
    have h : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [h, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hΩ_re_im : (ω' : ℂ).re = 3 ∧ (ω' : ℂ).im = -1 := by
    dsimp [ω']; simp
  have hΩ_im : (antiParallelBigOmega 4 Real.pi ω').im < 0 := by
    rw [antiParallelBigOmega_im 1 3 4 Real.pi hω0 hω, hΩ_re_im.1, hΩ_re_im.2, hnorm_sq,
      hsin3, hcos3]
    have hc : Real.cosh (-1 * Real.pi / 2) > 0 := Real.cosh_pos _
    linarith
  have hΩ_re : 0 < (antiParallelBigOmega 4 Real.pi ω').re := by
    rw [antiParallelBigOmega_re 1 3 4 Real.pi hω0 hω, hΩ_re_im.1, hΩ_re_im.2, hnorm_sq,
      hsin3, hcos3]
    have hc : Real.cosh (-1 * Real.pi / 2) > 0 := Real.cosh_pos _
    linarith
  have him_ne : (1 + 2 * antiParallelBigOmega 4 Real.pi ω' ^ 2).im ≠ 0 := by
    have him_eq : (1 + 2 * antiParallelBigOmega 4 Real.pi ω' ^ 2).im =
        4 * (antiParallelBigOmega 4 Real.pi ω').re * (antiParallelBigOmega 4 Real.pi ω').im := by
      simp [sq, Complex.mul_im]; ring
    rw [him_eq]
    nlinarith
  obtain ⟨μ, v, hv0, hv, hμ⟩ :=
    (antiParallelEdgeMonodromy_exists_amplified_iff 1 3 4 Real.pi hω0 hω).mpr (Or.inl him_ne)
  exact ⟨μ, v, hv0, hv, hμ, Matrix.tendsto_norm_toLp_pow_mulVec_atTop hμ hv0 hv⟩

end AntiParallelAmplification

end Papers.arxiv_2507_17295
