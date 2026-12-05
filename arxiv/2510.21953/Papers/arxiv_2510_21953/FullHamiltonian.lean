module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián P. Bustamante, Alessandra Celletti,
   Christoph Lhotka, "The dynamics of the spin-spin problem in Celestial Mechanics",
   arXiv:2510.21953, https://arxiv.org/abs/2510.21953, DOI:
   https://doi.org/10.1016/j.cnsns.2024.108548. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21953.EllipsoidPair
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Full Spin-Orbit and Spin-Spin Hamiltonian Dynamics

Formalization of the full coupled orbital-rotational Hamiltonian (`\eqref{orbital_eqs}`,
`\eqref{spin-spin_V}`, `\eqref{V0per}`, `\eqref{V024}`, conservation of $P_f = p_f + p_1 + p_2$
at line 327) from Section 3.1 and the analytical semi-major axis `\eqref{orb_a}` and full
dissipative equations (lines 813–815) from Section 7.2 of Bustamante, Celletti, and Lhotka
(`CNSNS_2024.tex`, `arXiv:2510.21953`).

## Main declarations

- **Barycentric kinematics & kinetic energy**: `relPos`, `posPrimary`, `posSecondary`,
  `barycenter_eq_zero`, `posSecondary_sub_posPrimary`, `orbitalKineticEnergy_barycentric_eq`,
  `orbitalKineticEnergy`, `rotationalKineticEnergy`, `conjugateMomenta`,
  `kineticEnergy_eq_hamiltonianKinetic` (in `namespace Papers.arxiv_2510_21953`).
- **Coupled potentials & rotational symmetry**: `keplerPotential`, `potentialV2`,
  `potentialV4Kernel`, `potentialV4`, `coupledPotential`, `fullPotential`,
  `partialFV4Kernel`, `partialTheta₁V4Kernel`, `partialTheta₂V4Kernel`,
  `partialRFullPotential`, `partialFFullPotential`, `partialTheta₁FullPotential`,
  `partialTheta₂FullPotential`, `hasFDerivAt_fullPotential`,
  `partialFFullPotential_add_partialTheta₁_add_partialTheta₂_eq_zero`, `partialFullPotential_diag`.
- **Canonical 8D symplectic formulation & conservation laws**: `fullHamiltonian`,
  `hamiltonianVectorField_fullHamiltonian_eq_prod`, `hamiltonianVectorField_fullHamiltonian_eq`,
  `fullHamiltonian_const_on_Icc`, `totalAngularMomentum`, `hasFDerivAt_totalAngularMomentum`,
  `poissonBracket_fullHamiltonian_totalAngularMomentum_eq_zero`,
  `hasDerivAt_totalAngularMomentum_of_hamiltonianFlow`, `totalAngularMomentum_const_on_Icc`.
- **Section 7.2 equations & non-vacuity**: `instSemiMajorAxis`, `instSemiMajorAxis_eq_iff`,
  `fullDissipativeVectorField`, `fullDissipativeVectorField_zero_dissipation`,
  `totalAngularMomentum_rate_fullDissipative`, `patroclusMenoetius_instSemiMajorAxis_circular`,
  `patroclusMenoetius_fullSpinSpin_relativeEquilibrium`,
  `patroclusMenoetius_fullDissipative_nonsync_witness`.

## Source correspondence

Corresponds to `CNSNS_2024.tex` (`arXiv:2510.21953`):
- Section 3.1 (lines 258–327): barycentric kinematics, kinetic energy, conjugate momenta, full
  Hamiltonian, `\eqref{orbital_eqs}`, `\eqref{spin-spin_V}`, `\eqref{V0per}`, `\eqref{V024}`, and
  total angular momentum conservation (line 327).
- Section 7.2 (lines 813–835): full dissipative spin-spin equations (lines 813–815) and
  instantaneous semi-major axis `\eqref{orb_a}` (line 830).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2510_21953

/-! ### 1. Barycentric Kinematics, Kinetic Energy, and Conjugate Momenta -/

/-- Relative complex-plane position vector $\vec{r} = r \exp(i f)$ from primary to secondary. -/
def relPos (r f : ℝ) : ℂ := (r : ℂ) * Complex.exp (Complex.I * f)
/-- Barycentric complex-plane position $\vec{r}_1 = -M_2 \vec{r}$ of the primary body. -/
def posPrimary (P : BinaryEllipsoids) (r f : ℝ) : ℂ := -(P.M₂ : ℂ) * relPos r f
/-- Barycentric complex-plane position $\vec{r}_2 = M_1 \vec{r}$ of the secondary body. -/
def posSecondary (P : BinaryEllipsoids) (r f : ℝ) : ℂ := (P.M₁ : ℂ) * relPos r f

/-- Definitional expansion of `relPos`. -/
theorem relPos_def (r f : ℝ) : relPos r f = (r : ℂ) * Complex.exp (Complex.I * f) := rfl
/-- Definitional expansion of `posPrimary`. -/
theorem posPrimary_def (P : BinaryEllipsoids) (r f : ℝ) :
    posPrimary P r f = -(P.M₂ : ℂ) * relPos r f := rfl
/-- Definitional expansion of `posSecondary`. -/
theorem posSecondary_def (P : BinaryEllipsoids) (r f : ℝ) :
    posSecondary P r f = (P.M₁ : ℂ) * relPos r f := rfl

/-- Barycenter identity $M_1 \vec{r}_1 + M_2 \vec{r}_2 = 0$ in the complex orbital plane. -/
theorem barycenter_eq_zero (P : BinaryEllipsoids) (r f : ℝ) :
    (P.M₁ : ℂ) * posPrimary P r f + (P.M₂ : ℂ) * posSecondary P r f = 0 := by
  rw [posPrimary_def, posSecondary_def]; ring

/-- Relative vector identity $\vec{r}_2 - \vec{r}_1 = \vec{r}$ under $M_1 + M_2 = 1$. -/
theorem posSecondary_sub_posPrimary (P : BinaryEllipsoids) (r f : ℝ) :
    posSecondary P r f - posPrimary P r f = relPos r f := by
  rw [posPrimary_def, posSecondary_def]
  calc (P.M₁ : ℂ) * relPos r f - -(P.M₂ : ℂ) * relPos r f
      = ((P.M₁ + P.M₂ : ℝ) : ℂ) * relPos r f := by push_cast; ring
    _ = relPos r f := by rw [P.M₁_add_M₂, Complex.ofReal_one, one_mul]

/-- Norm of the relative vector: $\|\vec{r}\| = |r|$. -/
@[simp]
theorem norm_relPos (r f : ℝ) : ‖relPos r f‖ = |r| := by
  rw [relPos_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma hasDerivAt_relPos {r f : ℝ → ℝ} {t r' f' : ℝ}
    (hr : HasDerivAt r r' t) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ relPos (r s) (f s))
      (((r' : ℂ) + Complex.I * (r t : ℂ) * (f' : ℂ)) * Complex.exp (Complex.I * f t)) t := by
  have hrC : HasDerivAt (fun s ↦ (r s : ℂ)) (r' : ℂ) t := hr.ofReal_comp
  have hfC : HasDerivAt (fun s ↦ Complex.I * (f s : ℂ)) (Complex.I * (f' : ℂ)) t := by
    simpa using hf.ofReal_comp.const_mul Complex.I
  refine (hrC.mul hfC.cexp).congr_deriv ?_; ring

private lemma norm_deriv_relPos_sq {r f : ℝ → ℝ} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hf : DifferentiableAt ℝ f t) :
    ‖deriv (fun s ↦ relPos (r s) (f s)) t‖ ^ 2 = deriv r t ^ 2 + r t ^ 2 * deriv f t ^ 2 := by
  have hrel := hasDerivAt_relPos hr.hasDerivAt hf.hasDerivAt
  rw [hrel.deriv, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
    Complex.sq_norm, Complex.normSq_apply]
  have hre : (Complex.ofReal (deriv r t) + Complex.I * Complex.ofReal (r t) *
      Complex.ofReal (deriv f t)).re = deriv r t := by simp [mul_assoc]
  have him : (Complex.ofReal (deriv r t) + Complex.I * Complex.ofReal (r t) *
      Complex.ofReal (deriv f t)).im = r t * deriv f t := by simp [mul_assoc]
  rw [hre, him]; ring

/-- Polar-coordinate reduction of the barycentric orbital kinetic energy along any trajectories
differentiable at `t`:
$\frac{1}{2}(M_1 \|\dot{\vec{r}}_1\|^2 + M_2 \|\dot{\vec{r}}_2\|^2) =
\frac{\mu}{2}(\dot{r}^2 + r^2 \dot{f}^2)$. -/
theorem orbitalKineticEnergy_barycentric_eq (P : BinaryEllipsoids) {r f : ℝ → ℝ} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hf : DifferentiableAt ℝ f t) :
    1 / 2 * (P.M₁ * ‖deriv (fun s ↦ posPrimary P (r s) (f s)) t‖ ^ 2 +
        P.M₂ * ‖deriv (fun s ↦ posSecondary P (r s) (f s)) t‖ ^ 2) =
      P.reducedMass / 2 * (deriv r t ^ 2 + r t ^ 2 * deriv f t ^ 2) := by
  have hrel := hasDerivAt_relPos hr.hasDerivAt hf.hasDerivAt
  have hn1 : ‖deriv (fun s ↦ posPrimary P (r s) (f s)) t‖ ^ 2 =
      P.M₂ ^ 2 * (deriv r t ^ 2 + r t ^ 2 * deriv f t ^ 2) := by
    rw [show (fun s ↦ posPrimary P (r s) (f s)) =
          fun s ↦ -(P.M₂ : ℂ) * relPos (r s) (f s) from rfl,
      (hrel.const_mul (-(P.M₂ : ℂ))).deriv, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos P.M₂_pos, mul_pow, ← hrel.deriv, norm_deriv_relPos_sq hr hf]
  have hn2 : ‖deriv (fun s ↦ posSecondary P (r s) (f s)) t‖ ^ 2 =
      P.M₁ ^ 2 * (deriv r t ^ 2 + r t ^ 2 * deriv f t ^ 2) := by
    rw [show (fun s ↦ posSecondary P (r s) (f s)) =
          fun s ↦ (P.M₁ : ℂ) * relPos (r s) (f s) from rfl,
      (hrel.const_mul (P.M₁ : ℂ)).deriv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos P.M₁_pos, mul_pow, ← hrel.deriv, norm_deriv_relPos_sq hr hf]
  rw [hn1, hn2, P.reducedMass_def]
  calc 1 / 2 * (P.M₁ * (P.M₂ ^ 2 * (deriv r t ^ 2 + r t ^ 2 * deriv f t ^ 2)) +
        P.M₂ * (P.M₁ ^ 2 * (deriv r t ^ 2 + r t ^ 2 * deriv f t ^ 2)))
      = P.M₁ * P.M₂ / 2 * (P.M₁ + P.M₂) * (deriv r t ^ 2 + r t ^ 2 * deriv f t ^ 2) := by ring
    _ = P.M₁ * P.M₂ / 2 * (deriv r t ^ 2 + r t ^ 2 * deriv f t ^ 2) := by rw [P.M₁_add_M₂, mul_one]

/-- Orbital kinetic energy $T_{\mathrm{orb}} = \frac{\mu}{2}(\dot{r}^2 + r^2 \dot{f}^2)$. -/
def orbitalKineticEnergy (P : BinaryEllipsoids) (r rDot fDot : ℝ) : ℝ :=
  P.reducedMass / 2 * (rDot ^ 2 + r ^ 2 * fDot ^ 2)

/-- Rotational kinetic energy
$T_{\mathrm{rot}} = \frac{1}{2} C_1 \dot{\theta}_1^2 + \frac{1}{2} C_2 \dot{\theta}_2^2$. -/
def rotationalKineticEnergy (P : BinaryEllipsoids) (theta₁Dot theta₂Dot : ℝ) : ℝ :=
  1 / 2 * P.C₁ * theta₁Dot ^ 2 + 1 / 2 * P.C₂ * theta₂Dot ^ 2

/-- Conjugate momenta vector $(p_r, p_f, p_1, p_2) =
(\mu \dot{r}, \mu r^2 \dot{f}, C_1 \dot{\theta}_1, C_2 \dot{\theta}_2)$ in $\mathbb{R}^4$. -/
def conjugateMomenta (P : BinaryEllipsoids) (r rDot fDot theta₁Dot theta₂Dot : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![P.reducedMass * rDot, P.reducedMass * r ^ 2 * fDot,
    P.C₁ * theta₁Dot, P.C₂ * theta₂Dot]

/-- Definitional expansion of `orbitalKineticEnergy`. -/
theorem orbitalKineticEnergy_def (P : BinaryEllipsoids) (r rDot fDot : ℝ) :
    orbitalKineticEnergy P r rDot fDot = P.reducedMass / 2 * (rDot ^ 2 + r ^ 2 * fDot ^ 2) := rfl
/-- Definitional expansion of `rotationalKineticEnergy`. -/
theorem rotationalKineticEnergy_def (P : BinaryEllipsoids) (theta₁Dot theta₂Dot : ℝ) :
    rotationalKineticEnergy P theta₁Dot theta₂Dot =
      1 / 2 * P.C₁ * theta₁Dot ^ 2 + 1 / 2 * P.C₂ * theta₂Dot ^ 2 := rfl
/-- Definitional expansion of `conjugateMomenta`. -/
theorem conjugateMomenta_def (P : BinaryEllipsoids) (r rDot fDot theta₁Dot theta₂Dot : ℝ) :
    conjugateMomenta P r rDot fDot theta₁Dot theta₂Dot =
      WithLp.toLp 2 ![P.reducedMass * rDot, P.reducedMass * r ^ 2 * fDot,
        P.C₁ * theta₁Dot, P.C₂ * theta₂Dot] := rfl
/-- Coordinate evaluation of `conjugateMomenta`. -/
@[simp]
theorem conjugateMomenta_apply (P : BinaryEllipsoids) (r rDot fDot theta₁Dot theta₂Dot : ℝ)
    (i : Fin 4) :
    conjugateMomenta P r rDot fDot theta₁Dot theta₂Dot i =
      ![P.reducedMass * rDot, P.reducedMass * r ^ 2 * fDot,
        P.C₁ * theta₁Dot, P.C₂ * theta₂Dot] i := rfl

/-- Equivalence between Lagrangian velocity kinetic energy $T_{\mathrm{orb}} + T_{\mathrm{rot}}$
and the Hamiltonian kinetic energy in conjugate momenta whenever $r \neq 0$. -/
theorem kineticEnergy_eq_hamiltonianKinetic (P : BinaryEllipsoids)
    {r rDot fDot theta₁Dot theta₂Dot : ℝ} (hr : r ≠ 0) :
    let p := conjugateMomenta P r rDot fDot theta₁Dot theta₂Dot
    orbitalKineticEnergy P r rDot fDot + rotationalKineticEnergy P theta₁Dot theta₂Dot =
      p 0 ^ 2 / (2 * P.reducedMass) + p 1 ^ 2 / (2 * P.reducedMass * r ^ 2) +
        p 2 ^ 2 / (2 * P.C₁) + p 3 ^ 2 / (2 * P.C₂) := by
  intro p
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hp0 : p 0 = P.reducedMass * rDot := rfl
  have hp1 : p 1 = P.reducedMass * r ^ 2 * fDot := rfl
  have hp2 : p 2 = P.C₁ * theta₁Dot := rfl
  have hp3 : p 3 = P.C₂ * theta₂Dot := rfl
  have h1 : p 1 ^ 2 / (2 * P.reducedMass * r ^ 2) = P.reducedMass / 2 * (r ^ 2 * fDot ^ 2) := by
    rw [hp1, show (P.reducedMass * r ^ 2 * fDot) ^ 2 / (2 * P.reducedMass * r ^ 2) =
        ((P.reducedMass ^ 2 * r ^ 2 * fDot ^ 2) * r ^ 2) / ((2 * P.reducedMass) * r ^ 2) by
      ring, mul_div_mul_right _ _ hr2]
    field_simp [P.reducedMass_pos.ne']
  rw [orbitalKineticEnergy_def, rotationalKineticEnergy_def, h1, hp0, hp2, hp3]
  field_simp [P.reducedMass_pos.ne', P.C₁_pos.ne', P.C₂_pos.ne']; ring

/-! ### 2. Potentials, Exact Partial Derivatives, and Rotational Symmetry -/

/-- Keplerian point-mass gravitational potential $V_0(r) = -\frac{G M_1 M_2}{r}$. -/
def keplerPotential (P : BinaryEllipsoids) (G r : ℝ) : ℝ := -(G * P.M₁ * P.M₂ / r)
/-- Quadrupole spin-orbit coupling potential $V_2(\theta_1, \theta_2, r, f)$. -/
def potentialV2 (P : BinaryEllipsoids) (G θ₁ θ₂ r f : ℝ) : ℝ :=
  -(G * P.M₂ / (4 * r ^ 3)) * (P.q₁ + 3 * P.d₁ * Real.cos (2 * θ₁ - 2 * f)) -
    G * P.M₁ / (4 * r ^ 3) * (P.q₂ + 3 * P.d₂ * Real.cos (2 * θ₂ - 2 * f))
/-- Angular and inertial bracket inside the octupole coupling potential $V_4$. -/
def potentialV4Kernel (P : BinaryEllipsoids) (θ₁ θ₂ f : ℝ) : ℝ :=
  12 * P.q₁ * P.q₂ + 15 / 7 * (P.M₂ / P.M₁ * P.d₁ ^ 2 + 2 * (P.M₂ / P.M₁) * P.q₁ ^ 2 +
      P.M₁ / P.M₂ * P.d₂ ^ 2 + 2 * (P.M₁ / P.M₂) * P.q₂ ^ 2) +
    P.d₁ * P.M₂ * ((20 * (P.q₂ / P.M₂) + 100 / 7 * (P.q₁ / P.M₁)) * Real.cos (2 * θ₁ - 2 * f) +
      25 * (P.d₁ / P.M₁) * Real.cos (4 * θ₁ - 4 * f)) +
    P.d₂ * P.M₁ * ((20 * (P.q₁ / P.M₁) + 100 / 7 * (P.q₂ / P.M₂)) * Real.cos (2 * θ₂ - 2 * f) +
      25 * (P.d₂ / P.M₂) * Real.cos (4 * θ₂ - 4 * f)) +
    6 * P.d₁ * P.d₂ * Real.cos (2 * θ₁ - 2 * θ₂) +
    70 * P.d₁ * P.d₂ * Real.cos (2 * θ₁ + 2 * θ₂ - 4 * f)

/-- Octupole spin-spin coupling potential $V_4(\theta_1, \theta_2, r, f)$. -/
def potentialV4 (P : BinaryEllipsoids) (G θ₁ θ₂ r f : ℝ) : ℝ :=
  -(3 * G / (64 * r ^ 5)) * potentialV4Kernel P θ₁ θ₂ f
/-- Perturbative coupling potential $V_{\mathrm{per}} = V_2 + \chi V_4$ ($\chi = 0$ for the
spin-orbit model and $\chi = 1$ for the spin-spin model). -/
def coupledPotential (P : BinaryEllipsoids) (G χ θ₁ θ₂ r f : ℝ) : ℝ :=
  potentialV2 P G θ₁ θ₂ r f + χ * potentialV4 P G θ₁ θ₂ r f
/-- Full potential $V = V_0 + V_2 + \chi V_4$. -/
def fullPotential (P : BinaryEllipsoids) (G χ θ₁ θ₂ r f : ℝ) : ℝ :=
  keplerPotential P G r + coupledPotential P G χ θ₁ θ₂ r f

/-- Definitional expansion of `keplerPotential`. -/
theorem keplerPotential_def (P : BinaryEllipsoids) (G r : ℝ) :
    keplerPotential P G r = -(G * P.M₁ * P.M₂ / r) := rfl
/-- Definitional expansion of `potentialV2`. -/
theorem potentialV2_def (P : BinaryEllipsoids) (G θ₁ θ₂ r f : ℝ) :
    potentialV2 P G θ₁ θ₂ r f =
      -(G * P.M₂ / (4 * r ^ 3)) * (P.q₁ + 3 * P.d₁ * Real.cos (2 * θ₁ - 2 * f)) -
        G * P.M₁ / (4 * r ^ 3) * (P.q₂ + 3 * P.d₂ * Real.cos (2 * θ₂ - 2 * f)) := rfl
/-- Definitional expansion of `potentialV4Kernel`. -/
theorem potentialV4Kernel_def (P : BinaryEllipsoids) (θ₁ θ₂ f : ℝ) :
    potentialV4Kernel P θ₁ θ₂ f =
      12 * P.q₁ * P.q₂ + 15 / 7 * (P.M₂ / P.M₁ * P.d₁ ^ 2 + 2 * (P.M₂ / P.M₁) * P.q₁ ^ 2 +
        P.M₁ / P.M₂ * P.d₂ ^ 2 + 2 * (P.M₁ / P.M₂) * P.q₂ ^ 2) +
      P.d₁ * P.M₂ * ((20 * (P.q₂ / P.M₂) + 100 / 7 * (P.q₁ / P.M₁)) * Real.cos (2 * θ₁ - 2 * f) +
        25 * (P.d₁ / P.M₁) * Real.cos (4 * θ₁ - 4 * f)) +
      P.d₂ * P.M₁ * ((20 * (P.q₁ / P.M₁) + 100 / 7 * (P.q₂ / P.M₂)) * Real.cos (2 * θ₂ - 2 * f) +
        25 * (P.d₂ / P.M₂) * Real.cos (4 * θ₂ - 4 * f)) +
      6 * P.d₁ * P.d₂ * Real.cos (2 * θ₁ - 2 * θ₂) +
      70 * P.d₁ * P.d₂ * Real.cos (2 * θ₁ + 2 * θ₂ - 4 * f) := rfl
/-- Definitional expansion of `potentialV4`. -/
theorem potentialV4_def (P : BinaryEllipsoids) (G θ₁ θ₂ r f : ℝ) :
    potentialV4 P G θ₁ θ₂ r f = -(3 * G / (64 * r ^ 5)) * potentialV4Kernel P θ₁ θ₂ f := rfl
/-- Definitional expansion of `coupledPotential`. -/
theorem coupledPotential_def (P : BinaryEllipsoids) (G χ θ₁ θ₂ r f : ℝ) :
    coupledPotential P G χ θ₁ θ₂ r f =
      potentialV2 P G θ₁ θ₂ r f + χ * potentialV4 P G θ₁ θ₂ r f := rfl
/-- Definitional expansion of `fullPotential`. -/
theorem fullPotential_def (P : BinaryEllipsoids) (G χ θ₁ θ₂ r f : ℝ) :
    fullPotential P G χ θ₁ θ₂ r f =
      keplerPotential P G r + coupledPotential P G χ θ₁ θ₂ r f := rfl

/-- Global rotational invariance of `fullPotential`: shifting $(\theta_1, \theta_2, f)$ by the
same angle $\alpha$ leaves $V$ unchanged. -/
theorem fullPotential_shift_angles (P : BinaryEllipsoids) (G χ θ₁ θ₂ r f α : ℝ) :
    fullPotential P G χ (θ₁ + α) (θ₂ + α) r (f + α) = fullPotential P G χ θ₁ θ₂ r f := by
  simp only [fullPotential_def, coupledPotential_def, potentialV2_def, potentialV4_def,
    potentialV4Kernel_def]
  ring_nf

/-- Angular partial derivative $-\partial_f W_4$ of the octupole bracket `potentialV4Kernel`. -/
def partialFV4Kernel (P : BinaryEllipsoids) (θ₁ θ₂ f : ℝ) : ℝ :=
  -2 * P.d₁ * P.M₂ * (20 * (P.q₂ / P.M₂) + 100 / 7 * (P.q₁ / P.M₁)) *
    Real.sin (2 * θ₁ - 2 * f) - 4 * P.d₁ * P.M₂ * (25 * (P.d₁ / P.M₁)) *
    Real.sin (4 * θ₁ - 4 * f) - 2 * P.d₂ * P.M₁ * (20 * (P.q₁ / P.M₁) +
    100 / 7 * (P.q₂ / P.M₂)) * Real.sin (2 * θ₂ - 2 * f) - 4 * P.d₂ * P.M₁ *
    (25 * (P.d₂ / P.M₂)) * Real.sin (4 * θ₂ - 4 * f) - 4 * (70 * P.d₁ * P.d₂) *
    Real.sin (2 * θ₁ + 2 * θ₂ - 4 * f)
/-- Angular partial derivative $-\partial_{\theta_1} W_4$ of `potentialV4Kernel`. -/
def partialTheta₁V4Kernel (P : BinaryEllipsoids) (θ₁ θ₂ f : ℝ) : ℝ :=
  2 * P.d₁ * P.M₂ * (20 * (P.q₂ / P.M₂) + 100 / 7 * (P.q₁ / P.M₁)) *
    Real.sin (2 * θ₁ - 2 * f) + 4 * P.d₁ * P.M₂ * (25 * (P.d₁ / P.M₁)) *
    Real.sin (4 * θ₁ - 4 * f) + 2 * (6 * P.d₁ * P.d₂) * Real.sin (2 * θ₁ - 2 * θ₂) +
    2 * (70 * P.d₁ * P.d₂) * Real.sin (2 * θ₁ + 2 * θ₂ - 4 * f)
/-- Angular partial derivative $-\partial_{\theta_2} W_4$ of `potentialV4Kernel`. -/
def partialTheta₂V4Kernel (P : BinaryEllipsoids) (θ₁ θ₂ f : ℝ) : ℝ :=
  2 * P.d₂ * P.M₁ * (20 * (P.q₁ / P.M₁) + 100 / 7 * (P.q₂ / P.M₂)) *
    Real.sin (2 * θ₂ - 2 * f) + 4 * P.d₂ * P.M₁ * (25 * (P.d₂ / P.M₂)) *
    Real.sin (4 * θ₂ - 4 * f) - 2 * (6 * P.d₁ * P.d₂) * Real.sin (2 * θ₁ - 2 * θ₂) +
    2 * (70 * P.d₁ * P.d₂) * Real.sin (2 * θ₁ + 2 * θ₂ - 4 * f)

/-- Definitional expansion of `partialFV4Kernel`. -/
theorem partialFV4Kernel_def (P : BinaryEllipsoids) (θ₁ θ₂ f : ℝ) :
    partialFV4Kernel P θ₁ θ₂ f =
      -2 * P.d₁ * P.M₂ * (20 * (P.q₂ / P.M₂) + 100 / 7 * (P.q₁ / P.M₁)) *
        Real.sin (2 * θ₁ - 2 * f) - 4 * P.d₁ * P.M₂ * (25 * (P.d₁ / P.M₁)) *
        Real.sin (4 * θ₁ - 4 * f) - 2 * P.d₂ * P.M₁ * (20 * (P.q₁ / P.M₁) +
        100 / 7 * (P.q₂ / P.M₂)) * Real.sin (2 * θ₂ - 2 * f) - 4 * P.d₂ * P.M₁ *
        (25 * (P.d₂ / P.M₂)) * Real.sin (4 * θ₂ - 4 * f) - 4 * (70 * P.d₁ * P.d₂) *
        Real.sin (2 * θ₁ + 2 * θ₂ - 4 * f) := rfl
/-- Definitional expansion of `partialTheta₁V4Kernel`. -/
theorem partialTheta₁V4Kernel_def (P : BinaryEllipsoids) (θ₁ θ₂ f : ℝ) :
    partialTheta₁V4Kernel P θ₁ θ₂ f =
      2 * P.d₁ * P.M₂ * (20 * (P.q₂ / P.M₂) + 100 / 7 * (P.q₁ / P.M₁)) *
        Real.sin (2 * θ₁ - 2 * f) + 4 * P.d₁ * P.M₂ * (25 * (P.d₁ / P.M₁)) *
        Real.sin (4 * θ₁ - 4 * f) + 2 * (6 * P.d₁ * P.d₂) * Real.sin (2 * θ₁ - 2 * θ₂) +
        2 * (70 * P.d₁ * P.d₂) * Real.sin (2 * θ₁ + 2 * θ₂ - 4 * f) := rfl
/-- Definitional expansion of `partialTheta₂V4Kernel`. -/
theorem partialTheta₂V4Kernel_def (P : BinaryEllipsoids) (θ₁ θ₂ f : ℝ) :
    partialTheta₂V4Kernel P θ₁ θ₂ f =
      2 * P.d₂ * P.M₁ * (20 * (P.q₁ / P.M₁) + 100 / 7 * (P.q₂ / P.M₂)) *
        Real.sin (2 * θ₂ - 2 * f) + 4 * P.d₂ * P.M₁ * (25 * (P.d₂ / P.M₂)) *
        Real.sin (4 * θ₂ - 4 * f) - 2 * (6 * P.d₁ * P.d₂) * Real.sin (2 * θ₁ - 2 * θ₂) +
        2 * (70 * P.d₁ * P.d₂) * Real.sin (2 * θ₁ + 2 * θ₂ - 4 * f) := rfl

/-- Explicit partial derivative $\partial_r V(\theta_1, \theta_2, r, f)$. -/
def partialRFullPotential (P : BinaryEllipsoids) (G χ θ₁ θ₂ r f : ℝ) : ℝ :=
  G * P.M₁ * P.M₂ / r ^ 2 +
    (3 * G * P.M₂ / (4 * r ^ 4) * (P.q₁ + 3 * P.d₁ * Real.cos (2 * θ₁ - 2 * f)) +
      3 * G * P.M₁ / (4 * r ^ 4) * (P.q₂ + 3 * P.d₂ * Real.cos (2 * θ₂ - 2 * f))) +
    χ * (15 * G / (64 * r ^ 6) * potentialV4Kernel P θ₁ θ₂ f)
/-- Explicit partial derivative $\partial_f V(\theta_1, \theta_2, r, f)$. -/
def partialFFullPotential (P : BinaryEllipsoids) (G χ θ₁ θ₂ r f : ℝ) : ℝ :=
  -(3 * G * P.M₂ * P.d₁ / (2 * r ^ 3) * Real.sin (2 * θ₁ - 2 * f) +
    3 * G * P.M₁ * P.d₂ / (2 * r ^ 3) * Real.sin (2 * θ₂ - 2 * f)) +
    χ * (3 * G / (64 * r ^ 5) * partialFV4Kernel P θ₁ θ₂ f)
/-- Explicit partial derivative $\partial_{\theta_1} V(\theta_1, \theta_2, r, f)$. -/
def partialTheta₁FullPotential (P : BinaryEllipsoids) (G χ θ₁ θ₂ r f : ℝ) : ℝ :=
  3 * G * P.M₂ * P.d₁ / (2 * r ^ 3) * Real.sin (2 * θ₁ - 2 * f) +
    χ * (3 * G / (64 * r ^ 5) * partialTheta₁V4Kernel P θ₁ θ₂ f)
/-- Explicit partial derivative $\partial_{\theta_2} V(\theta_1, \theta_2, r, f)$. -/
def partialTheta₂FullPotential (P : BinaryEllipsoids) (G χ θ₁ θ₂ r f : ℝ) : ℝ :=
  3 * G * P.M₁ * P.d₂ / (2 * r ^ 3) * Real.sin (2 * θ₂ - 2 * f) +
    χ * (3 * G / (64 * r ^ 5) * partialTheta₂V4Kernel P θ₁ θ₂ f)

/-- Definitional expansion of `partialRFullPotential`. -/
theorem partialRFullPotential_def (P : BinaryEllipsoids) (G χ θ₁ θ₂ r f : ℝ) :
    partialRFullPotential P G χ θ₁ θ₂ r f = G * P.M₁ * P.M₂ / r ^ 2 +
      (3 * G * P.M₂ / (4 * r ^ 4) * (P.q₁ + 3 * P.d₁ * Real.cos (2 * θ₁ - 2 * f)) +
        3 * G * P.M₁ / (4 * r ^ 4) * (P.q₂ + 3 * P.d₂ * Real.cos (2 * θ₂ - 2 * f))) +
      χ * (15 * G / (64 * r ^ 6) * potentialV4Kernel P θ₁ θ₂ f) := rfl
/-- Definitional expansion of `partialFFullPotential`. -/
theorem partialFFullPotential_def (P : BinaryEllipsoids) (G χ θ₁ θ₂ r f : ℝ) :
    partialFFullPotential P G χ θ₁ θ₂ r f =
      -(3 * G * P.M₂ * P.d₁ / (2 * r ^ 3) * Real.sin (2 * θ₁ - 2 * f) +
        3 * G * P.M₁ * P.d₂ / (2 * r ^ 3) * Real.sin (2 * θ₂ - 2 * f)) +
        χ * (3 * G / (64 * r ^ 5) * partialFV4Kernel P θ₁ θ₂ f) := rfl
/-- Definitional expansion of `partialTheta₁FullPotential`. -/
theorem partialTheta₁FullPotential_def (P : BinaryEllipsoids) (G χ θ₁ θ₂ r f : ℝ) :
    partialTheta₁FullPotential P G χ θ₁ θ₂ r f =
      3 * G * P.M₂ * P.d₁ / (2 * r ^ 3) * Real.sin (2 * θ₁ - 2 * f) +
        χ * (3 * G / (64 * r ^ 5) * partialTheta₁V4Kernel P θ₁ θ₂ f) := rfl
/-- Definitional expansion of `partialTheta₂FullPotential`. -/
theorem partialTheta₂FullPotential_def (P : BinaryEllipsoids) (G χ θ₁ θ₂ r f : ℝ) :
    partialTheta₂FullPotential P G χ θ₁ θ₂ r f =
      3 * G * P.M₁ * P.d₂ / (2 * r ^ 3) * Real.sin (2 * θ₂ - 2 * f) +
        χ * (3 * G / (64 * r ^ 5) * partialTheta₂V4Kernel P θ₁ θ₂ f) := rfl

/-- Rotational symmetry identity for the full potential:
$\partial_f V + \partial_{\theta_1} V + \partial_{\theta_2} V = 0$ identically. -/
theorem partialFFullPotential_add_partialTheta₁_add_partialTheta₂_eq_zero
    (P : BinaryEllipsoids) (G χ θ₁ θ₂ r f : ℝ) :
    partialFFullPotential P G χ θ₁ θ₂ r f + partialTheta₁FullPotential P G χ θ₁ θ₂ r f +
        partialTheta₂FullPotential P G χ θ₁ θ₂ r f = 0 := by
  rw [partialFFullPotential_def, partialTheta₁FullPotential_def, partialTheta₂FullPotential_def,
    partialFV4Kernel_def, partialTheta₁V4Kernel_def, partialTheta₂V4Kernel_def]
  ring

/-- Along synchronous alignment $\theta_1 = \theta_2 = f = \alpha$, the radial derivative equals
its $\alpha = 0$ value and all three angular partial derivatives vanish identically. -/
theorem partialFullPotential_diag (P : BinaryEllipsoids) (G χ r α : ℝ) :
    partialRFullPotential P G χ α α r α = partialRFullPotential P G χ 0 0 r 0 ∧
      partialFFullPotential P G χ α α r α = 0 ∧
      partialTheta₁FullPotential P G χ α α r α = 0 ∧
      partialTheta₂FullPotential P G χ α α r α = 0 := by
  have hS : 2 * α + 2 * α - 4 * α = 0 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [partialRFullPotential_def, potentialV4Kernel_def, hS]
  · simp [partialFFullPotential_def, partialFV4Kernel_def, hS]
  · simp [partialTheta₁FullPotential_def, partialTheta₁V4Kernel_def, hS]
  · simp [partialTheta₂FullPotential_def, partialTheta₂V4Kernel_def, hS]

private def proj4 (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) i

private lemma hasFDerivAt_proj4 (i : Fin 4) (q : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y i) (proj4 i) q := (proj4 i).hasFDerivAt

private lemma hasFDerivAt_cos_sub (a : ℝ) (i j : Fin 4) (q : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (a * y i - a * y j))
      ((-Real.sin (a * q i - a * q j)) • (a • proj4 i - a • proj4 j)) q := by
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ a * y i - a * y j)
      (a • proj4 i - a • proj4 j) q :=
    ((hasFDerivAt_proj4 i q).const_mul a).sub ((hasFDerivAt_proj4 j q).const_mul a)
  exact (Real.hasDerivAt_cos (a * q i - a * q j)).comp_hasFDerivAt q hlin

private lemma hasFDerivAt_cos_comb (q : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (2 * y 2 + 2 * y 3 - 4 * y 1))
      ((-Real.sin (2 * q 2 + 2 * q 3 - 4 * q 1)) •
        ((2 : ℝ) • proj4 2 + (2 : ℝ) • proj4 3 - (4 : ℝ) • proj4 1)) q := by
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ 2 * y 2 + 2 * y 3 - 4 * y 1)
      ((2 : ℝ) • proj4 2 + (2 : ℝ) • proj4 3 - (4 : ℝ) • proj4 1) q :=
    (((hasFDerivAt_proj4 2 q).const_mul 2).add ((hasFDerivAt_proj4 3 q).const_mul 2)).sub
      ((hasFDerivAt_proj4 1 q).const_mul 4)
  exact (Real.hasDerivAt_cos (2 * q 2 + 2 * q 3 - 4 * q 1)).comp_hasFDerivAt q hlin

private lemma hasFDerivAt_inv_pow (n : ℕ) {q : EuclideanSpace ℝ (Fin 4)} (hq : q 0 ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 0 ^ n)⁻¹)
      ((-(n : ℝ) / q 0 ^ (n + 1)) • proj4 0) q := by
  have hpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0 ^ n)
      (((n : ℝ) * q 0 ^ (n - 1)) • proj4 0) q :=
    (hasDerivAt_pow n (q 0)).comp_hasFDerivAt q (hasFDerivAt_proj4 0 q)
  refine ((hasDerivAt_inv (pow_ne_zero n hq)).comp_hasFDerivAt q hpow).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul, proj4, PiLp.proj_apply]
  cases n with
  | zero => simp
  | succ m => simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]; field_simp [hq]; ring

private lemma innerSL_fin4_eq (c₀ c₁ c₂ c₃ : ℝ) :
    innerSL ℝ (WithLp.toLp 2 ![c₀, c₁, c₂, c₃]) =
      c₀ • proj4 0 + c₁ • proj4 1 + c₂ • proj4 2 + c₃ • proj4 3 := by
  ext v
  simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_four, Real.inner_apply,
    add_apply, smul_apply, smul_eq_mul, proj4, PiLp.proj_apply]
  change ![c₀, c₁, c₂, c₃] 0 * v 0 + ![c₀, c₁, c₂, c₃] 1 * v 1 +
      ![c₀, c₁, c₂, c₃] 2 * v 2 + ![c₀, c₁, c₂, c₃] 3 * v 3 =
    c₀ * v 0 + c₁ * v 1 + c₂ * v 2 + c₃ * v 3
  rfl

private lemma hasFDerivAt_potentialV2 (P : BinaryEllipsoids) (G : ℝ)
    {q : EuclideanSpace ℝ (Fin 4)} (hq : q 0 ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ potentialV2 P G (y 2) (y 3) (y 0) (y 1))
      ((3 * G * P.M₂ / (4 * q 0 ^ 4) * (P.q₁ + 3 * P.d₁ * Real.cos (2 * q 2 - 2 * q 1)) +
          3 * G * P.M₁ / (4 * q 0 ^ 4) * (P.q₂ + 3 * P.d₂ * Real.cos (2 * q 3 - 2 * q 1))) •
          proj4 0 +
        (-(3 * G * P.M₂ * P.d₁ / (2 * q 0 ^ 3) * Real.sin (2 * q 2 - 2 * q 1) +
          3 * G * P.M₁ * P.d₂ / (2 * q 0 ^ 3) * Real.sin (2 * q 3 - 2 * q 1))) • proj4 1 +
        (3 * G * P.M₂ * P.d₁ / (2 * q 0 ^ 3) * Real.sin (2 * q 2 - 2 * q 1)) • proj4 2 +
        (3 * G * P.M₁ * P.d₂ / (2 * q 0 ^ 3) * Real.sin (2 * q 3 - 2 * q 1)) • proj4 3) q := by
  have hw1 := ((hasFDerivAt_cos_sub 2 2 1 q).const_mul (3 * P.d₁)).const_add P.q₁
  have hw2 := ((hasFDerivAt_cos_sub 2 3 1 q).const_mul (3 * P.d₂)).const_add P.q₂
  have hr3 := hasFDerivAt_inv_pow 3 hq
  have hsum := ((hr3.mul hw1).const_mul (-(G * P.M₂ / 4))).add
    ((hr3.mul hw2).const_mul (-(G * P.M₁ / 4)))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp only [potentialV2_def, Pi.add_apply, Pi.mul_apply, div_eq_mul_inv, mul_inv]; ring
  · ext v; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, proj4, PiLp.proj_apply]; ring

private lemma hasFDerivAt_potentialV4Kernel (P : BinaryEllipsoids) (q : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ potentialV4Kernel P (y 2) (y 3) (y 1))
      ((-partialFV4Kernel P (q 2) (q 3) (q 1)) • proj4 1 +
        (-partialTheta₁V4Kernel P (q 2) (q 3) (q 1)) • proj4 2 +
        (-partialTheta₂V4Kernel P (q 2) (q 3) (q 1)) • proj4 3) q := by
  let α₁ := P.d₁ * P.M₂ * (20 * (P.q₂ / P.M₂) + 100 / 7 * (P.q₁ / P.M₁))
  let β₁ := P.d₁ * P.M₂ * (25 * (P.d₁ / P.M₁))
  let α₂ := P.d₂ * P.M₁ * (20 * (P.q₁ / P.M₁) + 100 / 7 * (P.q₂ / P.M₂))
  let β₂ := P.d₂ * P.M₁ * (25 * (P.d₂ / P.M₂))
  let c₀ := 12 * P.q₁ * P.q₂ + 15 / 7 * (P.M₂ / P.M₁ * P.d₁ ^ 2 +
    2 * (P.M₂ / P.M₁) * P.q₁ ^ 2 + P.M₁ / P.M₂ * P.d₂ ^ 2 + 2 * (P.M₁ / P.M₂) * P.q₂ ^ 2)
  have hsum := ((((((hasFDerivAt_cos_sub 2 2 1 q).const_mul α₁).add
      ((hasFDerivAt_cos_sub 4 2 1 q).const_mul β₁)).add
    (((hasFDerivAt_cos_sub 2 3 1 q).const_mul α₂).add
      ((hasFDerivAt_cos_sub 4 3 1 q).const_mul β₂))).add
    ((hasFDerivAt_cos_sub 2 2 3 q).const_mul (6 * P.d₁ * P.d₂))).add
    ((hasFDerivAt_cos_comb q).const_mul (70 * P.d₁ * P.d₂))).const_add c₀
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp only [potentialV4Kernel_def, Pi.add_apply, α₁, β₁, α₂, β₂, c₀]; ring
  · ext v
    simp only [partialFV4Kernel_def, partialTheta₁V4Kernel_def, partialTheta₂V4Kernel_def,
      add_apply, sub_apply, smul_apply, smul_eq_mul, proj4, PiLp.proj_apply]
    dsimp [α₁, β₁, α₂, β₂]; ring

/-- Fréchet derivative of `fullPotential` in coordinates
`(r, f, θ₁, θ₂) : EuclideanSpace ℝ (Fin 4)` whenever `r ≠ 0`. -/
theorem hasFDerivAt_fullPotential (P : BinaryEllipsoids) (G χ : ℝ)
    {q : EuclideanSpace ℝ (Fin 4)} (hq : q 0 ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ fullPotential P G χ (y 2) (y 3) (y 0) (y 1))
      (innerSL ℝ (WithLp.toLp 2 ![
        partialRFullPotential P G χ (q 2) (q 3) (q 0) (q 1),
        partialFFullPotential P G χ (q 2) (q 3) (q 0) (q 1),
        partialTheta₁FullPotential P G χ (q 2) (q 3) (q 0) (q 1),
        partialTheta₂FullPotential P G χ (q 2) (q 3) (q 0) (q 1)])) q := by
  have hV0 := (hasFDerivAt_inv_pow 1 hq).const_mul (-(G * P.M₁ * P.M₂))
  have hV4 := ((hasFDerivAt_inv_pow 5 hq).mul (hasFDerivAt_potentialV4Kernel P q)).const_mul
    (-(3 * G / 64))
  have hsum := hV0.add ((hasFDerivAt_potentialV2 P G hq).add (hV4.const_mul χ))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp only [fullPotential_def, coupledPotential_def, keplerPotential_def, potentialV4_def,
      Pi.add_apply, Pi.mul_apply, pow_one, div_eq_mul_inv, mul_inv]; ring
  · rw [innerSL_fin4_eq]
    ext v
    simp only [partialRFullPotential_def, partialFFullPotential_def,
      partialTheta₁FullPotential_def, partialTheta₂FullPotential_def, add_apply, smul_apply,
      smul_eq_mul, proj4, PiLp.proj_apply, Nat.cast_one]
    ring

/-! ### 3. Canonical 8D Symplectic Formulation and Equations of Motion -/

/-- Full spin-spin Hamiltonian $H(q, p)$ on `EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)`
with $q = (r, f, \theta_1, \theta_2)$ and $p = (p_r, p_f, p_1, p_2)$. -/
def fullHamiltonian (P : BinaryEllipsoids) (G χ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : ℝ :=
  x.2 0 ^ 2 / (2 * P.reducedMass) + x.2 1 ^ 2 / (2 * P.reducedMass * x.1 0 ^ 2) +
    x.2 2 ^ 2 / (2 * P.C₁) + x.2 3 ^ 2 / (2 * P.C₂) +
    fullPotential P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1)

/-- Definitional expansion of `fullHamiltonian`. -/
theorem fullHamiltonian_def (P : BinaryEllipsoids) (G χ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    fullHamiltonian P G χ x =
      x.2 0 ^ 2 / (2 * P.reducedMass) + x.2 1 ^ 2 / (2 * P.reducedMass * x.1 0 ^ 2) +
        x.2 2 ^ 2 / (2 * P.C₁) + x.2 3 ^ 2 / (2 * P.C₂) +
        fullPotential P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1) := rfl

/-- Evaluation of `fullHamiltonian` at conjugate momenta gives total mechanical energy
$T_{\mathrm{orb}} + T_{\mathrm{rot}} + V$ whenever $r \neq 0$. -/
theorem fullHamiltonian_eq_kinetic_add_potential (P : BinaryEllipsoids) (G χ : ℝ)
    {r f θ₁ θ₂ rDot fDot theta₁Dot theta₂Dot : ℝ} (hr : r ≠ 0) :
    fullHamiltonian P G χ
        (WithLp.toLp 2 ![r, f, θ₁, θ₂],
          conjugateMomenta P r rDot fDot theta₁Dot theta₂Dot) =
      orbitalKineticEnergy P r rDot fDot + rotationalKineticEnergy P theta₁Dot theta₂Dot +
        fullPotential P G χ θ₁ θ₂ r f := by
  rw [fullHamiltonian_def,
    show (WithLp.toLp 2 ![r, f, θ₁, θ₂] : EuclideanSpace ℝ (Fin 4)) 0 = r from rfl,
    show (WithLp.toLp 2 ![r, f, θ₁, θ₂] : EuclideanSpace ℝ (Fin 4)) 1 = f from rfl,
    show (WithLp.toLp 2 ![r, f, θ₁, θ₂] : EuclideanSpace ℝ (Fin 4)) 2 = θ₁ from rfl,
    show (WithLp.toLp 2 ![r, f, θ₁, θ₂] : EuclideanSpace ℝ (Fin 4)) 3 = θ₂ from rfl,
    kineticEnergy_eq_hamiltonianKinetic P hr]

private lemma hasFDerivAt_snd_sq_div (i : Fin 4) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        y.2 i ^ 2 / (2 * c))
      ((x.2 i / c) • ((proj4 i).comp (ContinuousLinearMap.snd ℝ _ _))) x := by
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ y.2 i)
      ((proj4 i).comp (ContinuousLinearMap.snd ℝ _ _)) x :=
    (hasFDerivAt_proj4 i x.2).comp x hasFDerivAt_snd
  have h := ((hasDerivAt_pow 2 (x.2 i)).comp_hasFDerivAt x hp).const_mul (1 / (2 * c))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun z ↦ ?_)
  · simp only [Function.comp_apply]; ring
  · simp [proj4, PiLp.proj_apply]; ring

/-- Fréchet derivative of `fullHamiltonian` in `(q, p)` coordinates whenever `x.1 0 ≠ 0`. -/
theorem hasFDerivAt_fullHamiltonian (P : BinaryEllipsoids) (G χ : ℝ)
    {x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hx : x.1 0 ≠ 0) :
    HasFDerivAt (fullHamiltonian P G χ)
      ((innerSL ℝ (WithLp.toLp 2 ![
          -(x.2 1 ^ 2 / (P.reducedMass * x.1 0 ^ 3)) +
            partialRFullPotential P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1),
          partialFFullPotential P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1),
          partialTheta₁FullPotential P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1),
          partialTheta₂FullPotential P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1)])).coprod
        (innerSL ℝ (WithLp.toLp 2 ![x.2 0 / P.reducedMass,
          x.2 1 / (P.reducedMass * x.1 0 ^ 2), x.2 2 / P.C₁, x.2 3 / P.C₂]))) x := by
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ y.2 1)
      ((proj4 1).comp (ContinuousLinearMap.snd ℝ _ _)) x :=
    (hasFDerivAt_proj4 1 x.2).comp x hasFDerivAt_snd
  have hr2inv : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ (y.1 0 ^ 2)⁻¹)
      ((-2 / x.1 0 ^ 3) • ((proj4 0).comp (ContinuousLinearMap.fst ℝ _ _))) x := by
    refine ((hasFDerivAt_inv_pow 2 hx).comp x hasFDerivAt_fst).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ ?_)
    simp [proj4, PiLp.proj_apply]
  have hK1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦
        y.2 1 ^ 2 / (2 * P.reducedMass * y.1 0 ^ 2))
      ((-(x.2 1 ^ 2 / (P.reducedMass * x.1 0 ^ 3))) •
          ((proj4 0).comp (ContinuousLinearMap.fst ℝ _ _)) +
        (x.2 1 / (P.reducedMass * x.1 0 ^ 2)) •
          ((proj4 1).comp (ContinuousLinearMap.snd ℝ _ _))) x := by
    have hprod := (((hasDerivAt_pow 2 (x.2 1)).comp_hasFDerivAt x hp1).mul hr2inv).const_mul
      (1 / (2 * P.reducedMass))
    refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ ?_)
    · simp only [Pi.mul_apply, Function.comp_apply, div_eq_mul_inv, mul_inv]; ring
    · simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
        smul_eq_mul, proj4, PiLp.proj_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      have hsq : x.1 0 ^ 2 ≠ 0 := pow_ne_zero 2 hx
      field_simp [hsq, P.reducedMass_pos.ne']
  have htot := ((((hasFDerivAt_snd_sq_div 0 P.reducedMass x).add hK1).add
    (hasFDerivAt_snd_sq_div 2 P.C₁ x)).add (hasFDerivAt_snd_sq_div 3 P.C₂ x)).add
    ((hasFDerivAt_fullPotential P G χ hx).comp x hasFDerivAt_fst)
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun z ↦ ?_)
  · simp only [fullHamiltonian_def, Pi.add_apply, Function.comp_apply]
  · simp_rw [innerSL_fin4_eq]
    simp only [ContinuousLinearMap.coprod_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, proj4, PiLp.proj_apply]; ring

/-- Vector equality for the Hamiltonian vector field of `fullHamiltonian` with respect to
`TauCeti.stdSymplecticForm` whenever `x.1 0 ≠ 0`. -/
theorem hamiltonianVectorField_fullHamiltonian_eq_prod (P : BinaryEllipsoids) (G χ : ℝ)
    {x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hx : x.1 0 ≠ 0) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
        (fullHamiltonian P G χ) x =
      (WithLp.toLp 2 ![x.2 0 / P.reducedMass, x.2 1 / (P.reducedMass * x.1 0 ^ 2),
          x.2 2 / P.C₁, x.2 3 / P.C₂],
        WithLp.toLp 2 ![x.2 1 ^ 2 / (P.reducedMass * x.1 0 ^ 3) -
            partialRFullPotential P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1),
          -partialFFullPotential P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1),
          -partialTheta₁FullPotential P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1),
          -partialTheta₂FullPotential P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1)]) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_fullHamiltonian P G χ hx)]
  ext i
  · rfl
  · fin_cases i
    · change -(-(x.2 1 ^ 2 / (P.reducedMass * x.1 0 ^ 3)) +
          partialRFullPotential P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1)) =
        x.2 1 ^ 2 / (P.reducedMass * x.1 0 ^ 3) -
          partialRFullPotential P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1); ring
    all_goals rfl

/-- Componentwise Hamilton's equations for `fullHamiltonian` under `TauCeti.stdSymplecticForm`,
matching the orbital and spin-spin equations of motion whenever `x.1 0 ≠ 0`. -/
theorem hamiltonianVectorField_fullHamiltonian_eq (P : BinaryEllipsoids) (G χ : ℝ)
    {x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hx : x.1 0 ≠ 0) :
    let X := (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
      (fullHamiltonian P G χ) x
    X.1 0 = x.2 0 / P.reducedMass ∧
      X.1 1 = x.2 1 / (P.reducedMass * x.1 0 ^ 2) ∧
      X.1 2 = x.2 2 / P.C₁ ∧ X.1 3 = x.2 3 / P.C₂ ∧
      X.2 0 = x.2 1 ^ 2 / (P.reducedMass * x.1 0 ^ 3) -
        partialRFullPotential P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1) ∧
      X.2 1 = -partialFFullPotential P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1) ∧
      X.2 2 = -partialTheta₁FullPotential P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1) ∧
      X.2 3 = -partialTheta₂FullPotential P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1) := by
  intro X; have hvec := hamiltonianVectorField_fullHamiltonian_eq_prod P G χ hx
  refine ⟨congrArg (fun v ↦ v.1 0) hvec, congrArg (fun v ↦ v.1 1) hvec,
    congrArg (fun v ↦ v.1 2) hvec, congrArg (fun v ↦ v.1 3) hvec,
    congrArg (fun v ↦ v.2 0) hvec, congrArg (fun v ↦ v.2 1) hvec,
    congrArg (fun v ↦ v.2 2) hvec, congrArg (fun v ↦ v.2 3) hvec⟩

/-- Energy conservation: `fullHamiltonian` is constant on `[a, b]` along any trajectory solving
$\dot{\gamma}(t) = X_H(\gamma(t))$ with $\gamma(t)_r \neq 0$. -/
theorem fullHamiltonian_const_on_Icc (P : BinaryEllipsoids) (G χ a b : ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hγ : ∀ t ∈ Set.Icc a b, HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
        (fullHamiltonian P G χ) (γ t)) t)
    (hr : ∀ t ∈ Set.Icc a b, (γ t).1 0 ≠ 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) :
    fullHamiltonian P G χ (γ t₁) = fullHamiltonian P G χ (γ t₂) :=
  (TauCeti.stdSymplecticForm
      (V := EuclideanSpace ℝ (Fin 4))).apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
    isPreconnected_Icc (fun t ht ↦ (hγ t ht).hasDerivWithinAt)
    (fun t ht ↦ (hasFDerivAt_fullHamiltonian P G χ (hr t ht)).differentiableAt) ht₂ ht₁

/-! ### 4. Conservation of Total Angular Momentum -/

/-- Total angular momentum $P_f = p_f + p_1 + p_2$. -/
def totalAngularMomentum (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : ℝ :=
  x.2 1 + x.2 2 + x.2 3
/-- Definitional expansion of `totalAngularMomentum`. -/
theorem totalAngularMomentum_def (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    totalAngularMomentum x = x.2 1 + x.2 2 + x.2 3 := rfl

/-- Global Fréchet derivative of `totalAngularMomentum`. -/
theorem hasFDerivAt_totalAngularMomentum
    (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt totalAngularMomentum
      ((innerSL ℝ (0 : EuclideanSpace ℝ (Fin 4))).coprod
        (innerSL ℝ (WithLp.toLp 2 ![0, 1, 1, 1]))) x := by
  have hsnd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ y.2)
      (ContinuousLinearMap.snd ℝ _ _) x := hasFDerivAt_snd
  have hsum := (((hasFDerivAt_proj4 1 x.2).comp x hsnd).add
    ((hasFDerivAt_proj4 2 x.2).comp x hsnd)).add ((hasFDerivAt_proj4 3 x.2).comp x hsnd)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun z ↦ ?_)
  · simp only [totalAngularMomentum_def, Pi.add_apply, Function.comp_apply]
  · rw [innerSL_fin4_eq]; simp [proj4, PiLp.proj_apply]

private lemma inner_vec4_angMom (a₀ a₁ a₂ a₃ : ℝ) :
    ⟪(WithLp.toLp 2 ![a₀, a₁, a₂, a₃] : EuclideanSpace ℝ (Fin 4)),
      WithLp.toLp 2 ![0, 1, 1, 1]⟫_ℝ = a₁ + a₂ + a₃ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_four, Real.inner_apply]
  change a₀ * 0 + a₁ * 1 + a₂ * 1 + a₃ * 1 = a₁ + a₂ + a₃; ring

/-- Vanishing Poisson bracket $\{H, P_f\} = 0$ on
`EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)` whenever `x.1 0 ≠ 0`. -/
theorem poissonBracket_fullHamiltonian_totalAngularMomentum_eq_zero (P : BinaryEllipsoids)
    (G χ : ℝ) {x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hx : x.1 0 ≠ 0) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).poissonBracket
        (fullHamiltonian P G χ) totalAngularMomentum x = 0 := by
  rw [TauCeti.stdSymplecticForm_poissonBracket
    (hasFDerivAt_fullHamiltonian P G χ hx) (hasFDerivAt_totalAngularMomentum x),
    inner_vec4_angMom]
  simp only [inner_zero_right, sub_zero]
  exact partialFFullPotential_add_partialTheta₁_add_partialTheta₂_eq_zero
    P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1)

/-- Along any differentiable trajectory solving $\dot{\gamma}(t) = X_H(\gamma(t))$ with
$\gamma(t)_r \neq 0$, the total angular momentum has derivative zero at $t$. -/
theorem hasDerivAt_totalAngularMomentum_of_hamiltonianFlow (P : BinaryEllipsoids) (G χ : ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hγ : HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
        (fullHamiltonian P G χ) (γ t)) t)
    (hr : (γ t).1 0 ≠ 0) :
    HasDerivAt (fun s ↦ totalAngularMomentum (γ s)) 0 t := by
  have hcomp := (hasFDerivAt_totalAngularMomentum (γ t)).comp_hasDerivAt t hγ
  have hpb : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).poissonBracket
      totalAngularMomentum (fullHamiltonian P G χ) (γ t) = 0 := by
    rw [← TauCeti.SymplecticForm.neg_poissonBracket,
      poissonBracket_fullHamiltonian_totalAngularMomentum_eq_zero P G χ hr, neg_zero]
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    (hasFDerivAt_totalAngularMomentum (γ t)).fderiv] at hpb
  rwa [hpb] at hcomp

/-- Conservation of total angular momentum $P_f = p_f + p_1 + p_2$ on `[a, b]` along any
trajectory solving $\dot{\gamma}(t) = X_H(\gamma(t))$ with $\gamma(t)_r \neq 0$. -/
theorem totalAngularMomentum_const_on_Icc (P : BinaryEllipsoids) (G χ a b : ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hγ : ∀ t ∈ Set.Icc a b, HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
        (fullHamiltonian P G χ) (γ t)) t)
    (hr : ∀ t ∈ Set.Icc a b, (γ t).1 0 ≠ 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) :
    totalAngularMomentum (γ t₁) = totalAngularMomentum (γ t₂) := by
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s ↦ totalAngularMomentum (γ s)) (f' := fun _ ↦ 0) (C := 0)
    (fun t ht ↦ (hasDerivAt_totalAngularMomentum_of_hamiltonianFlow P G χ (hγ t ht)
      (hr t ht)).hasDerivWithinAt) (fun _ _ ↦ by simp) ht₂ ht₁
  simpa [sub_eq_zero] using h

/-! ### 5. Section 7.2 Analytical Equations and Non-Vacuity on Patroclus–Menoetius -/

/-- Instantaneous semi-major axis formula
$a = -\frac{a_0^3 M_1^2 M_2^2 r^2}{p_f^2 - 2 a_0^3 M_1^2 M_2^2 r + p_r^2 r^2}$ from
Section 7.2. -/
def instSemiMajorAxis (P : BinaryEllipsoids) (a₀ r p_r p_f : ℝ) : ℝ :=
  -(a₀ ^ 3 * P.M₁ ^ 2 * P.M₂ ^ 2 * r ^ 2) /
    (p_f ^ 2 - 2 * a₀ ^ 3 * P.M₁ ^ 2 * P.M₂ ^ 2 * r + p_r ^ 2 * r ^ 2)

/-- Definitional expansion of `instSemiMajorAxis`. -/
theorem instSemiMajorAxis_def (P : BinaryEllipsoids) (a₀ r p_r p_f : ℝ) :
    instSemiMajorAxis P a₀ r p_r p_f =
      -(a₀ ^ 3 * P.M₁ ^ 2 * P.M₂ ^ 2 * r ^ 2) /
        (p_f ^ 2 - 2 * a₀ ^ 3 * P.M₁ ^ 2 * P.M₂ ^ 2 * r + p_r ^ 2 * r ^ 2) := rfl

/-- Equivalence between the Keplerian orbital energy definition
$-\frac{G M}{2a} = \frac{\dot{r}^2 + r^2 \dot{f}^2}{2} - \frac{G M}{r}$ and the Section 7.2
instantaneous semi-major axis formula
$a = -\frac{a_0^3 M_1^2 M_2^2 r^2}{p_f^2 - 2 a_0^3 M_1^2 M_2^2 r + p_r^2 r^2}$. -/
theorem instSemiMajorAxis_eq_iff (P : BinaryEllipsoids) {G a a₀ r r' f' p_r p_f : ℝ}
    (ha : a ≠ 0) (hr : r ≠ 0)
    (hden : p_f ^ 2 - 2 * a₀ ^ 3 * P.M₁ ^ 2 * P.M₂ ^ 2 * r + p_r ^ 2 * r ^ 2 ≠ 0)
    (hG : G * (P.M₁ + P.M₂) = a₀ ^ 3) (hpr : p_r = P.reducedMass * r')
    (hpf : p_f = P.reducedMass * r ^ 2 * f') :
    -(G * (P.M₁ + P.M₂)) / (2 * a) = (r' ^ 2 + r ^ 2 * f' ^ 2) / 2 - G * (P.M₁ + P.M₂) / r ↔
      a = -(a₀ ^ 3 * P.M₁ ^ 2 * P.M₂ ^ 2 * r ^ 2) /
        (p_f ^ 2 - 2 * a₀ ^ 3 * P.M₁ ^ 2 * P.M₂ ^ 2 * r + p_r ^ 2 * r ^ 2) := by
  have hM1 := P.M₁_pos.ne'; have hM2 := P.M₂_pos.ne'; have hμ := P.reducedMass_def
  rw [hG]; constructor
  · intro hE
    have hmul := congrArg (fun z ↦ z * (2 * a * P.M₁ ^ 2 * P.M₂ ^ 2 * r ^ 2)) hE
    refine eq_div_of_mul_eq hden ?_; rw [hpr, hpf, hμ]
    calc a * ((P.M₁ * P.M₂ * r ^ 2 * f') ^ 2 - 2 * a₀ ^ 3 * P.M₁ ^ 2 * P.M₂ ^ 2 * r +
          (P.M₁ * P.M₂ * r') ^ 2 * r ^ 2)
        = ((r' ^ 2 + r ^ 2 * f' ^ 2) / 2 - a₀ ^ 3 / r) *
            (2 * a * P.M₁ ^ 2 * P.M₂ ^ 2 * r ^ 2) := by field_simp [hr]; ring
      _ = -(a₀ ^ 3) / (2 * a) * (2 * a * P.M₁ ^ 2 * P.M₂ ^ 2 * r ^ 2) := hmul.symm
      _ = -(a₀ ^ 3 * P.M₁ ^ 2 * P.M₂ ^ 2 * r ^ 2) := by field_simp [ha]
  · intro ha_eq
    have hcross := (eq_div_iff hden).mp ha_eq; rw [hpr, hpf, hμ] at hcross
    have hnum : -(a₀ ^ 3 * P.M₁ ^ 2 * P.M₂ ^ 2 * r ^ 2) -
        a * ((P.M₁ * P.M₂ * r ^ 2 * f') ^ 2 - 2 * a₀ ^ 3 * P.M₁ ^ 2 * P.M₂ ^ 2 * r +
          (P.M₁ * P.M₂ * r') ^ 2 * r ^ 2) = 0 := by linarith
    refine sub_eq_zero.mp ?_
    calc -(a₀ ^ 3) / (2 * a) - ((r' ^ 2 + r ^ 2 * f' ^ 2) / 2 - a₀ ^ 3 / r)
        = (-(a₀ ^ 3 * P.M₁ ^ 2 * P.M₂ ^ 2 * r ^ 2) -
            a * ((P.M₁ * P.M₂ * r ^ 2 * f') ^ 2 - 2 * a₀ ^ 3 * P.M₁ ^ 2 * P.M₂ ^ 2 * r +
              (P.M₁ * P.M₂ * r') ^ 2 * r ^ 2)) /
            (2 * a * P.M₁ ^ 2 * P.M₂ ^ 2 * r ^ 2) := by field_simp [ha, hr, hM1, hM2]; ring
      _ = 0 := by rw [hnum, zero_div]

/-- Full dissipative spin-spin vector field from Section 7.2, obtained by adding the MacDonald
tidal torques $-\delta_j C_j (a(r, p_r, p_f) / r)^6 (\dot{\theta}_j - \dot{f})$ to the
rotational momentum equations while computing `a` via `instSemiMajorAxis`. -/
def fullDissipativeVectorField (P : BinaryEllipsoids) (G χ a₀ δ₁ δ₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  let r := x.1 0; let f := x.1 1; let θ₁ := x.1 2; let θ₂ := x.1 3
  let p_r := x.2 0; let p_f := x.2 1; let p₁ := x.2 2; let p₂ := x.2 3
  let a := instSemiMajorAxis P a₀ r p_r p_f; let fDot := p_f / (P.reducedMass * r ^ 2)
  (WithLp.toLp 2 ![p_r / P.reducedMass, fDot, p₁ / P.C₁, p₂ / P.C₂],
    WithLp.toLp 2 ![p_f ^ 2 / (P.reducedMass * r ^ 3) - partialRFullPotential P G χ θ₁ θ₂ r f,
      -partialFFullPotential P G χ θ₁ θ₂ r f,
      -partialTheta₁FullPotential P G χ θ₁ θ₂ r f - δ₁ * P.C₁ * (a / r) ^ 6 * (p₁ / P.C₁ - fDot),
      -partialTheta₂FullPotential P G χ θ₁ θ₂ r f - δ₂ * P.C₂ * (a / r) ^ 6 * (p₂ / P.C₂ - fDot)])

/-- Definitional expansion of `fullDissipativeVectorField`. -/
theorem fullDissipativeVectorField_def (P : BinaryEllipsoids) (G χ a₀ δ₁ δ₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    fullDissipativeVectorField P G χ a₀ δ₁ δ₂ x =
      let r := x.1 0; let f := x.1 1; let θ₁ := x.1 2; let θ₂ := x.1 3
      let p_r := x.2 0; let p_f := x.2 1; let p₁ := x.2 2; let p₂ := x.2 3
      let a := instSemiMajorAxis P a₀ r p_r p_f; let fDot := p_f / (P.reducedMass * r ^ 2)
      (WithLp.toLp 2 ![p_r / P.reducedMass, fDot, p₁ / P.C₁, p₂ / P.C₂],
        WithLp.toLp 2 ![p_f ^ 2 / (P.reducedMass * r ^ 3) - partialRFullPotential P G χ θ₁ θ₂ r f,
          -partialFFullPotential P G χ θ₁ θ₂ r f,
          -partialTheta₁FullPotential P G χ θ₁ θ₂ r f -
            δ₁ * P.C₁ * (a / r) ^ 6 * (p₁ / P.C₁ - fDot),
          -partialTheta₂FullPotential P G χ θ₁ θ₂ r f -
            δ₂ * P.C₂ * (a / r) ^ 6 * (p₂ / P.C₂ - fDot)]) := rfl

/-- At zero dissipation ($\delta_1 = \delta_2 = 0$), `fullDissipativeVectorField` reduces
identically to the Hamiltonian vector field of `fullHamiltonian` whenever $r \neq 0$. -/
theorem fullDissipativeVectorField_zero_dissipation (P : BinaryEllipsoids) (G χ a₀ : ℝ)
    {x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hx : x.1 0 ≠ 0) :
    fullDissipativeVectorField P G χ a₀ 0 0 x =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
        (fullHamiltonian P G χ) x := by
  rw [fullDissipativeVectorField_def, hamiltonianVectorField_fullHamiltonian_eq_prod P G χ hx]
  ext i
  · rfl
  · fin_cases i <;> dsimp <;> simp only [zero_mul, sub_zero]

/-- Rate of change of total angular momentum $P_f = p_f + p_1 + p_2$ under
`fullDissipativeVectorField`: conservative gravitational torques cancel via
$\partial_f V + \partial_{\theta_1} V + \partial_{\theta_2} V = 0$, leaving only the sum of
the two tidal torques. -/
theorem totalAngularMomentum_rate_fullDissipative (P : BinaryEllipsoids) (G χ a₀ δ₁ δ₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    let X := fullDissipativeVectorField P G χ a₀ δ₁ δ₂ x
    let a := instSemiMajorAxis P a₀ (x.1 0) (x.2 0) (x.2 1)
    let fDot := x.2 1 / (P.reducedMass * x.1 0 ^ 2)
    X.2 1 + X.2 2 + X.2 3 =
      -(δ₁ * P.C₁ * (a / x.1 0) ^ 6 * (x.2 2 / P.C₁ - fDot)) -
        δ₂ * P.C₂ * (a / x.1 0) ^ 6 * (x.2 3 / P.C₂ - fDot) := by
  intro X a fDot
  have hsymm := partialFFullPotential_add_partialTheta₁_add_partialTheta₂_eq_zero
    P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1)
  rw [show X.2 1 = -partialFFullPotential P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1) from rfl,
    show X.2 2 = -partialTheta₁FullPotential P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1) -
      δ₁ * P.C₁ * (a / x.1 0) ^ 6 * (x.2 2 / P.C₁ - fDot) from rfl,
    show X.2 3 = -partialTheta₂FullPotential P G χ (x.1 2) (x.1 3) (x.1 0) (x.1 1) -
      δ₂ * P.C₂ * (a / x.1 0) ^ 6 * (x.2 3 / P.C₂ - fDot) from rfl]
  linear_combination -hsymm

/-- Non-vacuity witness for `\eqref{orb_a}` on `patroclusMenoetius` (`a₀ = 18.2`, `G = 18.2^3`)
at a circular Keplerian state: the denominator is strictly negative, `instSemiMajorAxis` recovers
`18.2`, and the equivalence `instSemiMajorAxis_eq_iff` holds. -/
theorem patroclusMenoetius_instSemiMajorAxis_circular :
    let a₀ : ℝ := 182 / 10; let G : ℝ := a₀ ^ 3; let r : ℝ := a₀
    let p_f : ℝ := patroclusMenoetius.reducedMass * r ^ 2
    p_f ^ 2 - 2 * a₀ ^ 3 * patroclusMenoetius.M₁ ^ 2 * patroclusMenoetius.M₂ ^ 2 * r +
        0 ^ 2 * r ^ 2 < 0 ∧
      instSemiMajorAxis patroclusMenoetius a₀ r 0 p_f = a₀ ∧
      (-(G * (patroclusMenoetius.M₁ + patroclusMenoetius.M₂)) / (2 * a₀) =
          (0 ^ 2 + r ^ 2 * 1 ^ 2) / 2 - G * (patroclusMenoetius.M₁ + patroclusMenoetius.M₂) / r ↔
        a₀ = -(a₀ ^ 3 * patroclusMenoetius.M₁ ^ 2 * patroclusMenoetius.M₂ ^ 2 * r ^ 2) /
          (p_f ^ 2 - 2 * a₀ ^ 3 * patroclusMenoetius.M₁ ^ 2 * patroclusMenoetius.M₂ ^ 2 * r +
            0 ^ 2 * r ^ 2)) := by
  intro a₀ G r p_f
  have hden : p_f ^ 2 - 2 * a₀ ^ 3 * patroclusMenoetius.M₁ ^ 2 * patroclusMenoetius.M₂ ^ 2 * r +
      0 ^ 2 * r ^ 2 < 0 := by
    simp only [p_f, r, a₀, patroclusMenoetius_M₁, patroclusMenoetius_M₂,
      BinaryEllipsoids.reducedMass_def]; norm_num
  refine ⟨hden, ?_, instSemiMajorAxis_eq_iff patroclusMenoetius (by norm_num [a₀])
      (by norm_num [r, a₀]) hden.ne (by rw [patroclusMenoetius.M₁_add_M₂, mul_one])
      (by ring) (by ring)⟩
  rw [instSemiMajorAxis_def]
  simp only [p_f, r, a₀, patroclusMenoetius_M₁, patroclusMenoetius_M₂,
    BinaryEllipsoids.reducedMass_def]; norm_num

private lemma hasDerivAt_syncCurve (r₀ ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (WithLp.toLp 2 ![r₀, ω * s, ω * s, ω * s] :
        EuclideanSpace ℝ (Fin 4))) (WithLp.toLp 2 ![0, ω, ω, ω]) t := by
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i ↦ EuclideanSpace.single i 1
  have hfun : (fun s : ℝ ↦ (WithLp.toLp 2 ![r₀, ω * s, ω * s, ω * s] :
      EuclideanSpace ℝ (Fin 4))) = fun s ↦ r₀ • e 0 + (ω * s) • (e 1 + e 2 + e 3) := by
    ext s i; fin_cases i <;> simp [e, EuclideanSpace.single, Fin.reduceEq]
  have hdv : ω • (e 1 + e 2 + e 3) = WithLp.toLp 2 ![0, ω, ω, ω] := by
    ext i; fin_cases i <;> simp [e, EuclideanSpace.single, Fin.reduceEq]
  rw [hfun, ← hdv]
  exact (((hasDerivAt_id t).const_mul ω).congr_deriv (by ring) |>.smul_const
    (e 1 + e 2 + e 3)).const_add (r₀ • e 0)

/-- Joint non-vacuity witness on `patroclusMenoetius` (`r₀ = a = 18.2`, `G = 18.2^3`, `χ = 1`):
exhibits an explicit global synchronous circular integral curve `γ` of the full 8D spin-spin
Hamiltonian vector field (and simultaneously of `fullDissipativeVectorField` for arbitrary
damping `δ₁, δ₂`), verifying nonzero radial coordinate, positive angular frequency `ω`, and
strict conservation of total angular momentum and energy. -/
theorem patroclusMenoetius_fullSpinSpin_relativeEquilibrium :
    let r₀ : ℝ := 182 / 10; let G : ℝ := r₀ ^ 3
    let F_r : ℝ := partialRFullPotential patroclusMenoetius G 1 0 0 r₀ 0
    let ω : ℝ := Real.sqrt (F_r / (patroclusMenoetius.reducedMass * r₀))
    let γ : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun t ↦
      (WithLp.toLp 2 ![r₀, ω * t, ω * t, ω * t],
        WithLp.toLp 2 ![0, patroclusMenoetius.reducedMass * r₀ ^ 2 * ω,
          patroclusMenoetius.C₁ * ω, patroclusMenoetius.C₂ * ω])
    0 < F_r ∧ 0 < ω ∧ (∀ t : ℝ, (γ t).1 0 ≠ 0) ∧
      (∀ t : ℝ, HasDerivAt γ
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
          (fullHamiltonian patroclusMenoetius G 1) (γ t)) t) ∧
      (∀ δ₁ δ₂ t : ℝ, HasDerivAt γ
        (fullDissipativeVectorField patroclusMenoetius G 1 r₀ δ₁ δ₂ (γ t)) t) ∧
      (∀ t₁ t₂ : ℝ, totalAngularMomentum (γ t₁) = totalAngularMomentum (γ t₂) ∧
        fullHamiltonian patroclusMenoetius G 1 (γ t₁) =
          fullHamiltonian patroclusMenoetius G 1 (γ t₂)) ∧
      (∀ t : ℝ, 0 < totalAngularMomentum (γ t)) := by
  intro r₀ G F_r ω γ
  have hr₀_pos : 0 < r₀ := by norm_num [r₀]
  have hFr_pos : 0 < F_r := by
    simp only [F_r, partialRFullPotential_def, potentialV4Kernel_def, mul_zero, add_zero,
      sub_zero, Real.cos_zero, patroclusMenoetius_M₁, patroclusMenoetius_M₂,
      patroclusMenoetius_d₁, patroclusMenoetius_d₂, patroclusMenoetius_q₁,
      patroclusMenoetius_q₂, r₀, G]; norm_num
  have hω_sq : ω ^ 2 = F_r / (patroclusMenoetius.reducedMass * r₀) :=
    Real.sq_sqrt (div_nonneg hFr_pos.le (mul_pos patroclusMenoetius.reducedMass_pos hr₀_pos).le)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr
    (div_pos hFr_pos (mul_pos patroclusMenoetius.reducedMass_pos hr₀_pos))
  have hr_ne : ∀ t : ℝ, (γ t).1 0 ≠ 0 := fun _ ↦ hr₀_pos.ne'
  have hμ := patroclusMenoetius.reducedMass_pos.ne'
  have hC1 := patroclusMenoetius.C₁_pos.ne'
  have hC2 := patroclusMenoetius.C₂_pos.ne'
  have hX : ∀ t : ℝ,
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
          (fullHamiltonian patroclusMenoetius G 1) (γ t) =
        (WithLp.toLp 2 ![0, ω, ω, ω], (0 : EuclideanSpace ℝ (Fin 4))) := by
    intro t
    rw [hamiltonianVectorField_fullHamiltonian_eq_prod patroclusMenoetius G 1 (hr_ne t)]
    have hdiag := partialFullPotential_diag patroclusMenoetius G 1 r₀ (ω * t)
    have h_pr : (patroclusMenoetius.reducedMass * r₀ ^ 2 * ω) ^ 2 /
          (patroclusMenoetius.reducedMass * r₀ ^ 3) = F_r := by
      calc _ = patroclusMenoetius.reducedMass * r₀ * ω ^ 2 := by field_simp [hμ, hr₀_pos.ne']
        _ = F_r := by rw [hω_sq]; field_simp [hμ, hr₀_pos.ne']
    ext i
    · fin_cases i <;> dsimp [γ] <;> field_simp [hμ, hC1, hC2, hr₀_pos.ne']; ring
    · fin_cases i <;> dsimp [γ]
      · rw [hdiag.1, h_pr, sub_self]
      · rw [hdiag.2.1, neg_zero]
      · rw [hdiag.2.2.1, neg_zero]
      · rw [hdiag.2.2.2, neg_zero]
  have hH_deriv : ∀ t : ℝ, HasDerivAt γ
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
        (fullHamiltonian patroclusMenoetius G 1) (γ t)) t :=
    fun t ↦ by rw [hX t]; exact (hasDerivAt_syncCurve r₀ ω t).prodMk (hasDerivAt_const t _)
  refine ⟨hFr_pos, hω_pos, hr_ne, hH_deriv, ?_, ?_, ?_⟩
  · intro δ₁ δ₂ t
    have hf (C : ℝ) (hC : C ≠ 0) : (C * ω) / C -
        (patroclusMenoetius.reducedMass * r₀ ^ 2 * ω) /
          (patroclusMenoetius.reducedMass * r₀ ^ 2) = 0 := by
      field_simp [hC, hμ, hr₀_pos.ne']; ring
    rw [show fullDissipativeVectorField patroclusMenoetius G 1 r₀ δ₁ δ₂ (γ t) =
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 4))).hamiltonianVectorField
          (fullHamiltonian patroclusMenoetius G 1) (γ t) by
      rw [fullDissipativeVectorField_def,
        hamiltonianVectorField_fullHamiltonian_eq_prod patroclusMenoetius G 1 (hr_ne t)]
      ext i
      · rfl
      · fin_cases i <;> dsimp [γ]
        · rw [hf _ hC1, mul_zero, sub_zero]
        · rw [hf _ hC2, mul_zero, sub_zero]]
    exact hH_deriv t
  · intro t₁ t₂
    exact ⟨totalAngularMomentum_const_on_Icc patroclusMenoetius G 1 (min t₁ t₂) (max t₁ t₂)
        (fun t _ ↦ hH_deriv t) (fun t _ ↦ hr_ne t) ⟨min_le_left _ _, le_max_left _ _⟩
        ⟨min_le_right _ _, le_max_right _ _⟩,
      fullHamiltonian_const_on_Icc patroclusMenoetius G 1 (min t₁ t₂) (max t₁ t₂)
        (fun t _ ↦ hH_deriv t) (fun t _ ↦ hr_ne t) ⟨min_le_left _ _, le_max_left _ _⟩
        ⟨min_le_right _ _, le_max_right _ _⟩⟩
  · intro t
    rw [totalAngularMomentum_def]; dsimp [γ]
    exact add_pos (add_pos (mul_pos (mul_pos patroclusMenoetius.reducedMass_pos
      (sq_pos_of_pos hr₀_pos)) hω_pos) (mul_pos patroclusMenoetius.C₁_pos hω_pos))
      (mul_pos patroclusMenoetius.C₂_pos hω_pos)

/-- Non-vacuity witness for nontrivial tidal dissipation in `fullDissipativeVectorField` on
`patroclusMenoetius` (`a₀ = 18.2`, `G = 18.2^3`, `χ = 1`) at $(p_1, p_2) = (0.2, 0.4)$,
$\theta_1 = \theta_2 = f = 0$, $\delta_1 = 6 \times 10^{-6}$, $\delta_2 = 4 \times 10^{-6}$. -/
theorem patroclusMenoetius_fullDissipative_nonsync_witness :
    let a₀ : ℝ := 182 / 10; let G : ℝ := a₀ ^ 3
    let δ₁ : ℝ := 6 / 10 ^ 6; let δ₂ : ℝ := 4 / 10 ^ 6
    let x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
      (WithLp.toLp 2 ![a₀, 0, 0, 0],
        WithLp.toLp 2 ![0, patroclusMenoetius.reducedMass * a₀ ^ 2, 2 / 10, 4 / 10])
    let X := fullDissipativeVectorField patroclusMenoetius G 1 a₀ δ₁ δ₂ x
    0 < X.2 2 ∧ X.2 3 = 0 := by
  intro a₀ G δ₁ δ₂ x X
  have h1 : X.2 2 = 24 / 10 ^ 7 := by
    dsimp [X, x]; rw [fullDissipativeVectorField_def]
    simp only [partialTheta₁FullPotential_def, partialTheta₁V4Kernel_def, instSemiMajorAxis_def,
      a₀, G, δ₁, patroclusMenoetius_M₁, patroclusMenoetius_M₂, patroclusMenoetius_C₁,
      BinaryEllipsoids.reducedMass_def]; norm_num
  have h2 : X.2 3 = 0 := by
    dsimp [X, x]; rw [fullDissipativeVectorField_def]
    simp only [partialTheta₂FullPotential_def, partialTheta₂V4Kernel_def, instSemiMajorAxis_def,
      a₀, G, δ₂, patroclusMenoetius_M₁, patroclusMenoetius_M₂, patroclusMenoetius_C₂,
      BinaryEllipsoids.reducedMass_def]; norm_num
  exact ⟨by rw [h1]; norm_num, h2⟩

end Papers.arxiv_2510_21953
