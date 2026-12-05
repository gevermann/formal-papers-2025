module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Vera, "Trivial Isochronous Centers in
   Odd Degrees: a Two--Branch Picture", arXiv:2510.25795 (v1), https://arxiv.org/abs/2510.25795v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PlanarCenter.TrivialIsochronous
public import PaperLib.RingTheory.Jacobian.PolyMap
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Planar Polynomial Hamiltonian Systems and Isochronous Branches: Definitions

Core paper-specific definitions and canonical carrier recalls for J. A. Vera, *"Trivial Isochronous
Centers in Odd Degrees: a Two--Branch Picture"* (`arXiv:2510.25795v1`):

- Canonical carriers from `PaperLib.Dynamics.PlanarCenter.TrivialIsochronous`,
  `PaperLib.AlgebraicGeometry.Singularity.JacobianCotangent`, and
  `PaperLib.RingTheory.Jacobian.PolyMap`: `MvPolynomial.evalPlanar`,
  `MvPolynomial.jacobianMatrix`, `Dynamics.planarHamiltonianFieldEval`,
  `Dynamics.planarHamiltonianSystemDegree`, `Dynamics.IsPlanarIsochronousCenter`,
  `Dynamics.IsGlobalPlanarIsochronousCenter`, `Dynamics.IsTrivialIsochronousCenterPoly`,
  `Dynamics.IsTrivialIsochronousCenter`, `Dynamics.IsGlobalTrivialIsochronousCenter`,
  `MvPolynomial.IsPolyInverse`, `MvPolynomial.HasPolyInverse`, and
  `MvPolynomial.IsPlanarLinearlyEquivalent`.
- Triangular branch and explicit polynomial
  inverse.
- Quadratic-shear (`Q`) branch and explicit polynomial inverse.

## Source correspondence

- `trivial_isochronous_centers_note.tex`:
  Section 1 (`eq:iso-criterion`, lines 67–103), Section 2 (`thm:triangular`, `eq:triangular-f`,
  lines 104–133), and Section 3 (`eq:Q-def`, `eq:septic-branch`, `prop:Q-branch`, `eq:Q-branch`,
  `cor:alternation`, lines 134–192), from `arXiv:2510.25795v1`.
-/

@[expose] public section

namespace Papers.arxiv_2510_25795

open MvPolynomial Dynamics

/-- First planar coordinate indeterminate `x = X 0` in `MvPolynomial (Fin 2) ℝ`. -/
noncomputable abbrev polyX : MvPolynomial (Fin 2) ℝ := X 0

/-- Second planar coordinate indeterminate `y = X 1` in `MvPolynomial (Fin 2) ℝ`. -/
noncomputable abbrev polyY : MvPolynomial (Fin 2) ℝ := X 1

theorem polyX_def : polyX = (X 0 : MvPolynomial (Fin 2) ℝ) := rfl

theorem polyY_def : polyY = (X 1 : MvPolynomial (Fin 2) ℝ) := rfl

/-- Standard harmonic oscillator Hamiltonian `H₀(x, y) = (x² + y²) / 2`. -/
noncomputable def harmonicHamiltonian : MvPolynomial (Fin 2) ℝ :=
  C (1 / 2 : ℝ) * (polyX ^ 2 + polyY ^ 2)

theorem harmonicHamiltonian_def :
    harmonicHamiltonian = C (1 / 2 : ℝ) * (polyX ^ 2 + polyY ^ 2) := rfl

@[simp]
theorem evalPlanar_harmonicHamiltonian (p : ℝ × ℝ) :
    evalPlanar harmonicHamiltonian p = (p.1 ^ 2 + p.2 ^ 2) / 2 := by
  simp only [harmonicHamiltonian, evalPlanar_mul, evalPlanar_C, evalPlanar_add,
    evalPlanar_pow, evalPlanar_X_zero, evalPlanar_X_one]
  ring

/-- First component `f₁(x, y) = x + ∑_{i=2}^k c_i y^i` of the triangular branch. -/
noncomputable def triangularF1 (k : ℕ) (c : ℕ → ℝ) : MvPolynomial (Fin 2) ℝ :=
  polyX + ∑ i ∈ Finset.Icc 2 k, C (c i) * polyY ^ i

theorem triangularF1_def (k : ℕ) (c : ℕ → ℝ) :
    triangularF1 k c = polyX + ∑ i ∈ Finset.Icc 2 k, C (c i) * polyY ^ i := rfl

@[simp]
theorem evalPlanar_triangularF1 (k : ℕ) (c : ℕ → ℝ) (p : ℝ × ℝ) :
    evalPlanar (triangularF1 k c) p = p.1 + ∑ i ∈ Finset.Icc 2 k, c i * p.2 ^ i := by
  simp [triangularF1]

/-- Second component `f₂(x, y) = y + λ f₁(x, y)` of the triangular branch. -/
noncomputable def triangularF2 (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) : MvPolynomial (Fin 2) ℝ :=
  polyY + C lam * triangularF1 k c

theorem triangularF2_def (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) :
    triangularF2 k c lam = polyY + C lam * triangularF1 k c := rfl

@[simp]
theorem evalPlanar_triangularF2 (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) (p : ℝ × ℝ) :
    evalPlanar (triangularF2 k c lam) p = p.2 + lam * evalPlanar (triangularF1 k c) p := by
  simp [triangularF2]

/-- Hamiltonian `H = (f₁² + f₂²) / 2` of the triangular branch. -/
noncomputable def triangularHamiltonian (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C (1 / 2 : ℝ) * (triangularF1 k c ^ 2 + triangularF2 k c lam ^ 2)

theorem triangularHamiltonian_def (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) :
    triangularHamiltonian k c lam =
      C (1 / 2 : ℝ) * (triangularF1 k c ^ 2 + triangularF2 k c lam ^ 2) := rfl

@[simp]
theorem evalPlanar_triangularHamiltonian (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) (p : ℝ × ℝ) :
    evalPlanar (triangularHamiltonian k c lam) p =
      (evalPlanar (triangularF1 k c) p ^ 2 + evalPlanar (triangularF2 k c lam) p ^ 2) / 2 := by
  simp only [triangularHamiltonian, evalPlanar_mul, evalPlanar_C, evalPlanar_add, evalPlanar_pow]
  ring

/-- First component `u - ∑_{i=2}^k c_i (v - λ u)^i` of the polynomial inverse of the triangular
map. -/
noncomputable def triangularInv1 (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) : MvPolynomial (Fin 2) ℝ :=
  polyX - ∑ i ∈ Finset.Icc 2 k, C (c i) * (polyY - C lam * polyX) ^ i

theorem triangularInv1_def (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) :
    triangularInv1 k c lam =
      polyX - ∑ i ∈ Finset.Icc 2 k, C (c i) * (polyY - C lam * polyX) ^ i := rfl

/-- Second component `v - λ u` of the polynomial inverse of the triangular map. -/
noncomputable def triangularInv2 (lam : ℝ) : MvPolynomial (Fin 2) ℝ :=
  polyY - C lam * polyX

theorem triangularInv2_def (lam : ℝ) :
    triangularInv2 lam = polyY - C lam * polyX := rfl

@[simp]
theorem evalPlanar_triangularInv1 (k : ℕ) (c : ℕ → ℝ) (lam : ℝ) (p : ℝ × ℝ) :
    evalPlanar (triangularInv1 k c lam) p =
      p.1 - ∑ i ∈ Finset.Icc 2 k, c i * (p.2 - lam * p.1) ^ i := by
  simp [triangularInv1]

@[simp]
theorem evalPlanar_triangularInv2 (lam : ℝ) (p : ℝ × ℝ) :
    evalPlanar (triangularInv2 lam) p = p.2 - lam * p.1 := by
  simp [triangularInv2]

/-- Quadratic shear polynomial `Q(x, y) = y + Γ x²`. -/
noncomputable def quadraticShearQ (Gamma : ℝ) : MvPolynomial (Fin 2) ℝ :=
  polyY + C Gamma * polyX ^ 2

theorem quadraticShearQ_def (Gamma : ℝ) :
    quadraticShearQ Gamma = polyY + C Gamma * polyX ^ 2 := rfl

@[simp]
theorem evalPlanar_quadraticShearQ (Gamma : ℝ) (p : ℝ × ℝ) :
    evalPlanar (quadraticShearQ Gamma) p = p.2 + Gamma * p.1 ^ 2 := by
  simp [quadraticShearQ]

/-- First component `f₁(x, y) = x + ∑_{i=1}^m β_i Q(x, y)^i` of the quadratic-shear (`Q`)
branch. -/
noncomputable def qBranchF1 (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) : MvPolynomial (Fin 2) ℝ :=
  polyX + ∑ i ∈ Finset.Icc 1 m, C (beta i) * quadraticShearQ Gamma ^ i

theorem qBranchF1_def (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) :
    qBranchF1 m Gamma beta =
      polyX + ∑ i ∈ Finset.Icc 1 m, C (beta i) * quadraticShearQ Gamma ^ i := rfl

@[simp]
theorem evalPlanar_qBranchF1 (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (p : ℝ × ℝ) :
    evalPlanar (qBranchF1 m Gamma beta) p =
      p.1 + ∑ i ∈ Finset.Icc 1 m, beta i * evalPlanar (quadraticShearQ Gamma) p ^ i := by
  simp [qBranchF1]

/-- Second component `f₂(x, y) = Q(x, y) + λ f₁(x, y)` of the quadratic-shear (`Q`) branch. -/
noncomputable def qBranchF2 (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  quadraticShearQ Gamma + C lam * qBranchF1 m Gamma beta

theorem qBranchF2_def (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    qBranchF2 m Gamma beta lam = quadraticShearQ Gamma + C lam * qBranchF1 m Gamma beta := rfl

@[simp]
theorem evalPlanar_qBranchF2 (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) (p : ℝ × ℝ) :
    evalPlanar (qBranchF2 m Gamma beta lam) p =
      evalPlanar (quadraticShearQ Gamma) p + lam * evalPlanar (qBranchF1 m Gamma beta) p := by
  simp [qBranchF2]

/-- Hamiltonian `H = (f₁² + f₂²) / 2` of the quadratic-shear (`Q`) branch. -/
noncomputable def qBranchHamiltonian (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  C (1 / 2 : ℝ) * (qBranchF1 m Gamma beta ^ 2 + qBranchF2 m Gamma beta lam ^ 2)

theorem qBranchHamiltonian_def (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    qBranchHamiltonian m Gamma beta lam =
      C (1 / 2 : ℝ) * (qBranchF1 m Gamma beta ^ 2 + qBranchF2 m Gamma beta lam ^ 2) := rfl

@[simp]
theorem evalPlanar_qBranchHamiltonian (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) (p : ℝ × ℝ) :
    evalPlanar (qBranchHamiltonian m Gamma beta lam) p =
      (evalPlanar (qBranchF1 m Gamma beta) p ^ 2 +
        evalPlanar (qBranchF2 m Gamma beta lam) p ^ 2) / 2 := by
  simp only [qBranchHamiltonian, evalPlanar_mul, evalPlanar_C, evalPlanar_add, evalPlanar_pow]
  ring

/-- Auxiliary series `S(x, y) = ∑_{i=1}^m i β_i Q(x, y)^{i-1}` in the Jacobian cancellation
proof of `\label{prop:Q-branch}`. -/
noncomputable def qBranchSeriesDeriv (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ i ∈ Finset.Icc 1 m, C ((i : ℝ) * beta i) * quadraticShearQ Gamma ^ (i - 1)

theorem qBranchSeriesDeriv_def (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) :
    qBranchSeriesDeriv m Gamma beta =
      ∑ i ∈ Finset.Icc 1 m, C ((i : ℝ) * beta i) * quadraticShearQ Gamma ^ (i - 1) := rfl

/-- First component `u - ∑_{i=1}^m β_i (v - λ u)^i` of the polynomial inverse of the `Q`-branch
map. -/
noncomputable def qBranchInv1 (m : ℕ) (beta : ℕ → ℝ) (lam : ℝ) : MvPolynomial (Fin 2) ℝ :=
  polyX - ∑ i ∈ Finset.Icc 1 m, C (beta i) * (polyY - C lam * polyX) ^ i

theorem qBranchInv1_def (m : ℕ) (beta : ℕ → ℝ) (lam : ℝ) :
    qBranchInv1 m beta lam =
      polyX - ∑ i ∈ Finset.Icc 1 m, C (beta i) * (polyY - C lam * polyX) ^ i := rfl

/-- Second component `(v - λ u) - Γ (qBranchInv1 u v)²` of the polynomial inverse of the
`Q`-branch map. -/
noncomputable def qBranchInv2 (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  (polyY - C lam * polyX) - C Gamma * qBranchInv1 m beta lam ^ 2

theorem qBranchInv2_def (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) :
    qBranchInv2 m Gamma beta lam =
      (polyY - C lam * polyX) - C Gamma * qBranchInv1 m beta lam ^ 2 := rfl

@[simp]
theorem evalPlanar_qBranchInv1 (m : ℕ) (beta : ℕ → ℝ) (lam : ℝ) (p : ℝ × ℝ) :
    evalPlanar (qBranchInv1 m beta lam) p =
      p.1 - ∑ i ∈ Finset.Icc 1 m, beta i * (p.2 - lam * p.1) ^ i := by
  simp [qBranchInv1]

@[simp]
theorem evalPlanar_qBranchInv2 (m : ℕ) (Gamma : ℝ) (beta : ℕ → ℝ) (lam : ℝ) (p : ℝ × ℝ) :
    evalPlanar (qBranchInv2 m Gamma beta lam) p =
      (p.2 - lam * p.1) - Gamma * evalPlanar (qBranchInv1 m beta lam) p ^ 2 := by
  simp [qBranchInv2]

end Papers.arxiv_2510_25795
