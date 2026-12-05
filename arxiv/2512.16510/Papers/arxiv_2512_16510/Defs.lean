module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christiane Quesne, "Rationally-extended
   radial harmonic oscillator in a position-dependent mass background", arXiv:2512.16510 (v1),
   https://arxiv.org/abs/2512.16510. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.Jacobi
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Definitions for the Radial Harmonic Oscillator with Position-Dependent Mass

Core definitions for Christiane Quesne's *Rationally-extended radial harmonic oscillator in a
position-dependent mass background* (`arXiv:2512.16510v1`, Section 2):

* Position-dependent mass profile `pdmMass` and deforming function `deformingFn`.
* General von Roos kinetic operator `vonRoosOp`, effective potential `vonRoosEffectivePotential`,
  Mustafa–Mazharimousavi operator `mmOp`, and deformed radial kinetic/Hamiltonian operators
  `deformedKineticOp` and `deformedOscillatorOp`.
* Point canonical transformation `pctCoord`, `pctInvCoord`, and Pöschl–Teller I / Scarf I
  potentials, parameters, eigenvalues, and bound-state wavefunctions.
* Exact eigenvalues, normalization constants, and bound-state wavefunctions of the radial
  harmonic oscillator in the `m(α; r) = (1 + α r^2)^(-2)` background and its `α = 0`
  constant-mass limit.

## Main declarations

* `Papers.arxiv_2512_16510.deformingFn`, `Papers.arxiv_2512_16510.pdmMass`.
* `Papers.arxiv_2512_16510.vonRoosOp`, `Papers.arxiv_2512_16510.vonRoosEffectivePotential`,
  `Papers.arxiv_2512_16510.mmOp`, `Papers.arxiv_2512_16510.radialOscPotential`,
  `Papers.arxiv_2512_16510.deformedKineticOp`, `Papers.arxiv_2512_16510.deformedOscillatorOp`.
* `Papers.arxiv_2512_16510.pctCoord`, `Papers.arxiv_2512_16510.pctInvCoord`,
  `Papers.arxiv_2512_16510.poschlTellerIPotential`, `Papers.arxiv_2512_16510.scarfIPotential`,
  `Papers.arxiv_2512_16510.ptDelta`, `Papers.arxiv_2512_16510.ptParamA`,
  `Papers.arxiv_2512_16510.ptParamB`, `Papers.arxiv_2512_16510.ptEnergyShift`,
  `Papers.arxiv_2512_16510.ptEigenvalue`, `Papers.arxiv_2512_16510.ptNormConst`,
  `Papers.arxiv_2512_16510.ptWavefunction`.
* `Papers.arxiv_2512_16510.pdmEigenvalue`, `Papers.arxiv_2512_16510.pdmNormConst`,
  `Papers.arxiv_2512_16510.pdmWavefunction`, `Papers.arxiv_2512_16510.constMassEigenvalue`,
  `Papers.arxiv_2512_16510.constMassNormConst`,
  `Papers.arxiv_2512_16510.constMassWavefunction`.

## Source correspondence

* `RHO-PDM.tex` (`arXiv:2512.16510v1`, Section 2):
  - `\label{eq:vonroos}` (`vonRoosOp`), `\label{eq:MM}` (`mmOp`), Eq. (2.3)
    (`vonRoosEffectivePotential`), Eq. (2.4) (`pdmMass`), `\label{eq:V}` (`radialOscPotential`),
    `\label{eq:def-SE}` (`deformedOscillatorOp`), `\label{eq:f}` (`deformingFn`,
    `deformedKineticOp`).
  - `\label{eq:u-r}` (`pctCoord`, `pctInvCoord`), `\label{eq:PT I}` (`poschlTellerIPotential`,
    `scarfIPotential`), `\label{eq:AB}` (`ptParamA`, `ptParamB`, `ptDelta`), `\label{eq:c}`
    (`ptEnergyShift`), `\label{eq:phi}` (`ptWavefunction`, `ptNormConst`), `\label{eq:epsilon}`
    (`ptEigenvalue`).
  - `\label{eq:E}` (`pdmEigenvalue`), `\label{eq:psi-phi}`–Eq. (2.20) (`pdmWavefunction`,
    `pdmNormConst`), `\label{eq:SE}`–Eq. (2.23) (`constMassEigenvalue`, `constMassWavefunction`,
    `constMassNormConst`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Polynomial Real

namespace Papers.arxiv_2512_16510

/-! ### 1. Position-Dependent Mass, Von Roos Ordering, and Deformed Kinetic Operator -/

/-- Deforming function `f(α; r) = 1 + α r^2`. -/
def deformingFn (α r : ℝ) : ℝ := 1 + α * r ^ 2

/-- Definitional formula for `deformingFn`. -/
theorem deformingFn_def (α r : ℝ) : deformingFn α r = 1 + α * r ^ 2 := rfl

/-- Positivity of `deformingFn α r` for `α > 0`. -/
theorem deformingFn_pos {α : ℝ} (hα : 0 < α) (r : ℝ) : 0 < deformingFn α r := by
  rw [deformingFn_def]; positivity

/-- Nonvanishing of `deformingFn α r` for `α > 0`. -/
theorem deformingFn_ne_zero {α : ℝ} (hα : 0 < α) (r : ℝ) : deformingFn α r ≠ 0 :=
  (deformingFn_pos hα r).ne'

/-- Dimensionless position-dependent mass profile `m(α; r) = (1 + α r^2)^(-2)`. -/
def pdmMass (α r : ℝ) : ℝ := (deformingFn α r)⁻¹ ^ 2

/-- Definitional formula for `pdmMass`. -/
theorem pdmMass_def (α r : ℝ) : pdmMass α r = (deformingFn α r)⁻¹ ^ 2 := rfl

/-- Positivity of `pdmMass α r` for `α > 0`. -/
theorem pdmMass_pos {α : ℝ} (hα : 0 < α) (r : ℝ) : 0 < pdmMass α r := by
  rw [pdmMass_def]; exact sq_pos_of_pos (inv_pos.mpr (deformingFn_pos hα r))

/-- General symmetric von Roos radial Hamiltonian operator with ambiguity parameters `ξ, η, ζ`. -/
def vonRoosOp (ξ η ζ : ℝ) (m V_eff ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(1 / 2 : ℝ) *
    (m r ^ ξ * deriv (fun s ↦ m s ^ η * deriv (fun t ↦ m t ^ ζ * ψ t) s) r +
      m r ^ ζ * deriv (fun s ↦ m s ^ η * deriv (fun t ↦ m t ^ ξ * ψ t) s) r) +
    V_eff r * ψ r

/-- Definitional formula for `vonRoosOp`. -/
theorem vonRoosOp_def (ξ η ζ : ℝ) (m V_eff ψ : ℝ → ℝ) (r : ℝ) :
    vonRoosOp ξ η ζ m V_eff ψ r =
      -(1 / 2 : ℝ) *
        (m r ^ ξ * deriv (fun s ↦ m s ^ η * deriv (fun t ↦ m t ^ ζ * ψ t) s) r +
          m r ^ ζ * deriv (fun s ↦ m s ^ η * deriv (fun t ↦ m t ^ ξ * ψ t) s) r) +
        V_eff r * ψ r := rfl

/-- Effective potential reducing the general von Roos operator (`ξ + η + ζ = -1`) to the
Mustafa–Mazharimousavi ordering (`ξ = ζ = -1/4`, `η = -1/2`). -/
def vonRoosEffectivePotential (ξ ζ : ℝ) (m V : ℝ → ℝ) (r : ℝ) : ℝ :=
  V r + (1 / 2 : ℝ) * (ξ + ζ + 1 / 2) * (deriv (deriv m) r / m r ^ 2) -
    (ξ * ζ + ξ + ζ + 7 / 16) * (deriv m r ^ 2 / m r ^ 3)

/-- Definitional formula for `vonRoosEffectivePotential`. -/
theorem vonRoosEffectivePotential_def (ξ ζ : ℝ) (m V : ℝ → ℝ) (r : ℝ) :
    vonRoosEffectivePotential ξ ζ m V r =
      V r + (1 / 2 : ℝ) * (ξ + ζ + 1 / 2) * (deriv (deriv m) r / m r ^ 2) -
        (ξ * ζ + ξ + ζ + 7 / 16) * (deriv m r ^ 2 / m r ^ 3) := rfl

/-- Mustafa–Mazharimousavi radial PDM Schrödinger operator (`ξ = ζ = -1/4`, `η = -1/2`). -/
def mmOp (m V ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(m r ^ (-(1 / 4 : ℝ)) *
      deriv (fun s ↦ m s ^ (-(1 / 2 : ℝ)) * deriv (fun t ↦ m t ^ (-(1 / 4 : ℝ)) * ψ t) s) r) +
    V r * ψ r

/-- Definitional formula for `mmOp`. -/
theorem mmOp_def (m V ψ : ℝ → ℝ) (r : ℝ) :
    mmOp m V ψ r =
      -(m r ^ (-(1 / 4 : ℝ)) *
          deriv (fun s ↦ m s ^ (-(1 / 2 : ℝ)) * deriv (fun t ↦ m t ^ (-(1 / 4 : ℝ)) * ψ t) s) r) +
        V r * ψ r := rfl

/-- Three-dimensional radial harmonic oscillator potential
`V(r; L, ω) = L(L + 1) / r^2 + (1 / 4) ω^2 r^2`. -/
def radialOscPotential (L ω r : ℝ) : ℝ :=
  L * (L + 1) / r ^ 2 + (1 / 4 : ℝ) * ω ^ 2 * r ^ 2

/-- Definitional formula for `radialOscPotential`. -/
theorem radialOscPotential_def (L ω r : ℝ) :
    radialOscPotential L ω r = L * (L + 1) / r ^ 2 + (1 / 4 : ℝ) * ω ^ 2 * r ^ 2 := rfl

/-- Squared deformed momentum operator
`π_r^2 ψ(r) = -√f(α; r) d/dr (f(α; r) d/dr (√f(α; r) ψ(r)))`. -/
def deformedKineticOp (α : ℝ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(Real.sqrt (deformingFn α r) *
    deriv (fun s ↦ deformingFn α s * deriv (fun t ↦ Real.sqrt (deformingFn α t) * ψ t) s) r)

/-- Definitional formula for `deformedKineticOp`. -/
theorem deformedKineticOp_def (α : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    deformedKineticOp α ψ r =
      -(Real.sqrt (deformingFn α r) *
        deriv (fun s ↦ deformingFn α s * deriv (fun t ↦ Real.sqrt (deformingFn α t) * ψ t) s) r) :=
  rfl

/-- Deformed radial harmonic oscillator Hamiltonian `[π_r^2 + V(r; L, ω)] ψ(r)`. -/
def deformedOscillatorOp (α L ω : ℝ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  deformedKineticOp α ψ r + radialOscPotential L ω r * ψ r

/-- Definitional formula for `deformedOscillatorOp`. -/
theorem deformedOscillatorOp_def (α L ω : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    deformedOscillatorOp α L ω ψ r = deformedKineticOp α ψ r + radialOscPotential L ω r * ψ r :=
  rfl

/-! ### 2. Point Canonical Transformation and Pöschl–Teller I Potential -/

/-- Point canonical coordinate `u(α; r) = arctan(√α r)` mapping `(0, ∞)` onto `(0, π/2)`. -/
def pctCoord (α r : ℝ) : ℝ := Real.arctan (Real.sqrt α * r)

/-- Definitional formula for `pctCoord`. -/
theorem pctCoord_def (α r : ℝ) : pctCoord α r = Real.arctan (Real.sqrt α * r) := rfl

/-- Inverse point canonical coordinate `r(α; u) = tan(u) / √α` mapping `(0, π/2)` onto `(0, ∞)`. -/
def pctInvCoord (α u : ℝ) : ℝ := Real.tan u / Real.sqrt α

/-- Definitional formula for `pctInvCoord`. -/
theorem pctInvCoord_def (α u : ℝ) : pctInvCoord α u = Real.tan u / Real.sqrt α := rfl

/-- Pöschl–Teller I (trigonometric Pöschl–Teller) potential
`U(u; A, B) = A(A - 1) csc^2 u + B(B - 1) sec^2 u`. -/
def poschlTellerIPotential (A B u : ℝ) : ℝ :=
  A * (A - 1) / Real.sin u ^ 2 + B * (B - 1) / Real.cos u ^ 2

/-- Definitional formula for `poschlTellerIPotential`. -/
theorem poschlTellerIPotential_def (A B u : ℝ) :
    poschlTellerIPotential A B u =
      A * (A - 1) / Real.sin u ^ 2 + B * (B - 1) / Real.cos u ^ 2 := rfl

/-- Bridge to `Polynomial.jacobiPotential` from `PaperLib`:
`poschlTellerIPotential A B u = jacobiPotential A B u + (A + B)^2`. -/
theorem poschlTellerIPotential_eq_jacobiPotential_add (A B u : ℝ) :
    poschlTellerIPotential A B u = Polynomial.jacobiPotential A B u + (A + B) ^ 2 := by
  rw [poschlTellerIPotential_def, Polynomial.jacobiPotential_def]; ring

/-- Scarf I potential `U_S(ū) = [Ā(Ā - 1) + B̄^2] sec^2 ū - B̄(2Ā - 1) sec ū tan ū`. -/
def scarfIPotential (Abar Bbar ubar : ℝ) : ℝ :=
  (Abar * (Abar - 1) + Bbar ^ 2) / Real.cos ubar ^ 2 -
    Bbar * (2 * Abar - 1) * (Real.sin ubar / Real.cos ubar ^ 2)

/-- Definitional formula for `scarfIPotential`. -/
theorem scarfIPotential_def (Abar Bbar ubar : ℝ) :
    scarfIPotential Abar Bbar ubar =
      (Abar * (Abar - 1) + Bbar ^ 2) / Real.cos ubar ^ 2 -
        Bbar * (2 * Abar - 1) * (Real.sin ubar / Real.cos ubar ^ 2) := rfl

/-- Auxiliary frequency-deformation parameter `Δ = √(ω^2 + α^2)`. -/
def ptDelta (α ω : ℝ) : ℝ := Real.sqrt (ω ^ 2 + α ^ 2)

/-- Definitional formula for `ptDelta`. -/
theorem ptDelta_def (α ω : ℝ) : ptDelta α ω = Real.sqrt (ω ^ 2 + α ^ 2) := rfl

/-- Square identity `ptDelta α ω ^ 2 = ω ^ 2 + α ^ 2`. -/
theorem ptDelta_sq (α ω : ℝ) : ptDelta α ω ^ 2 = ω ^ 2 + α ^ 2 := by
  rw [ptDelta_def]; exact Real.sq_sqrt (by positivity)

/-- Positivity of `ptDelta α ω` when `α ≠ 0` or `ω ≠ 0`. -/
theorem ptDelta_pos_of_alpha_ne_zero {α : ℝ} (hα : α ≠ 0) (ω : ℝ) : 0 < ptDelta α ω := by
  rw [ptDelta_def]; exact Real.sqrt_pos.mpr (by positivity)

/-- Pöschl–Teller I parameter `A = L + 1`. -/
def ptParamA (L : ℝ) : ℝ := L + 1

/-- Definitional formula for `ptParamA`. -/
theorem ptParamA_def (L : ℝ) : ptParamA L = L + 1 := rfl

/-- Pöschl–Teller I parameter `B = (1 / 2) (1 + Δ / α)`. -/
def ptParamB (α ω : ℝ) : ℝ := (1 / 2 : ℝ) * (1 + ptDelta α ω / α)

/-- Definitional formula for `ptParamB`. -/
theorem ptParamB_def (α ω : ℝ) : ptParamB α ω = (1 / 2 : ℝ) * (1 + ptDelta α ω / α) := rfl

/-- Additive PCT potential/energy shift `c = -α L(L + 1) - ω^2 / (4 α)`. -/
def ptEnergyShift (α L ω : ℝ) : ℝ := -α * L * (L + 1) - ω ^ 2 / (4 * α)

/-- Definitional formula for `ptEnergyShift`. -/
theorem ptEnergyShift_def (α L ω : ℝ) :
    ptEnergyShift α L ω = -α * L * (L + 1) - ω ^ 2 / (4 * α) := rfl

/-- Pöschl–Teller I bound-state eigenvalue `ε_n(A, B) = (A + B + 2 n)^2`. -/
def ptEigenvalue (A B : ℝ) (n : ℕ) : ℝ := (A + B + 2 * (n : ℝ)) ^ 2

/-- Definitional formula for `ptEigenvalue`. -/
theorem ptEigenvalue_def (A B : ℝ) (n : ℕ) :
    ptEigenvalue A B n = (A + B + 2 * (n : ℝ)) ^ 2 := rfl

/-- Normalization constant `𝒩_n^{(A, B)}` of the Pöschl–Teller I bound-state wavefunction. -/
def ptNormConst (A B : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt
    (2 * (A + B + 2 * (n : ℝ)) * (n.factorial : ℝ) * Real.Gamma (A + B + (n : ℝ)) /
      (Real.Gamma (A + (n : ℝ) + 1 / 2) * Real.Gamma (B + (n : ℝ) + 1 / 2)))

/-- Definitional formula for `ptNormConst`. -/
theorem ptNormConst_def (A B : ℝ) (n : ℕ) :
    ptNormConst A B n =
      Real.sqrt
        (2 * (A + B + 2 * (n : ℝ)) * (n.factorial : ℝ) * Real.Gamma (A + B + (n : ℝ)) /
          (Real.Gamma (A + (n : ℝ) + 1 / 2) * Real.Gamma (B + (n : ℝ) + 1 / 2))) := rfl

/-- Pöschl–Teller I bound-state wavefunction
`φ_n(u; A, B) = 𝒩_n^{(A, B)} (sin u)^A (cos u)^B P_n^{(A - 1/2, B - 1/2)}(cos 2u)`. -/
def ptWavefunction (A B : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  ptNormConst A B n * Polynomial.jacobiWave A B n u

/-- Definitional formula for `ptWavefunction`. -/
theorem ptWavefunction_def (A B : ℝ) (n : ℕ) (u : ℝ) :
    ptWavefunction A B n u = ptNormConst A B n * Polynomial.jacobiWave A B n u := rfl

/-! ### 3. PDM Radial Harmonic Oscillator Eigenvalues, Wavefunctions, and Constant-Mass Limit -/

/-- Exact energy eigenvalue `E_n^{(α)}(L, ω)` of the radial harmonic oscillator in the
`m(α; r) = (1 + α r^2)^(-2)` PDM background. -/
def pdmEigenvalue (α L ω : ℝ) (n : ℕ) : ℝ :=
  α * (2 * L + 5 / 2) + (L + 3 / 2) * ptDelta α ω +
    4 * (α * (L + 3 / 2) + (1 / 2 : ℝ) * ptDelta α ω) * (n : ℝ) +
    4 * α * (n : ℝ) ^ 2

/-- Definitional formula for `pdmEigenvalue`. -/
theorem pdmEigenvalue_def (α L ω : ℝ) (n : ℕ) :
    pdmEigenvalue α L ω n =
      α * (2 * L + 5 / 2) + (L + 3 / 2) * ptDelta α ω +
        4 * (α * (L + 3 / 2) + (1 / 2 : ℝ) * ptDelta α ω) * (n : ℝ) +
        4 * α * (n : ℝ) ^ 2 := rfl

/-- Normalization constant `𝒩_{n, L, ω}^{(α)}` of the PDM radial harmonic oscillator
eigenfunctions. -/
def pdmNormConst (α L ω : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt
    (2 * α ^ (L + 3 / 2) * (n.factorial : ℝ) *
        (2 * (n : ℝ) + L + 3 / 2 + ptDelta α ω / (2 * α)) *
        Real.Gamma ((n : ℝ) + L + 3 / 2 + ptDelta α ω / (2 * α)) /
      (Real.Gamma ((n : ℝ) + L + 3 / 2) * Real.Gamma ((n : ℝ) + 1 + ptDelta α ω / (2 * α))))

/-- Definitional formula for `pdmNormConst`. -/
theorem pdmNormConst_def (α L ω : ℝ) (n : ℕ) :
    pdmNormConst α L ω n =
      Real.sqrt
        (2 * α ^ (L + 3 / 2) * (n.factorial : ℝ) *
            (2 * (n : ℝ) + L + 3 / 2 + ptDelta α ω / (2 * α)) *
            Real.Gamma ((n : ℝ) + L + 3 / 2 + ptDelta α ω / (2 * α)) /
          (Real.Gamma ((n : ℝ) + L + 3 / 2) * Real.Gamma ((n : ℝ) + 1 + ptDelta α ω / (2 * α)))) :=
  rfl

/-- Exact bound-state wavefunction `ψ_n^{(α)}(r; L, ω)` of the PDM radial harmonic oscillator
written in terms of Jacobi polynomials in `t = (1 - α r^2) / (1 + α r^2)`. -/
def pdmWavefunction (α L ω : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  pdmNormConst α L ω n * r ^ (L + 1) *
    deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))) *
    (Polynomial.jacobiPoly ℝ (L + 1 / 2) (ptDelta α ω / (2 * α)) n).eval
      ((1 - α * r ^ 2) / (1 + α * r ^ 2))

/-- Definitional formula for `pdmWavefunction`. -/
theorem pdmWavefunction_def (α L ω : ℝ) (n : ℕ) (r : ℝ) :
    pdmWavefunction α L ω n r =
      pdmNormConst α L ω n * r ^ (L + 1) *
        deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))) *
        (Polynomial.jacobiPoly ℝ (L + 1 / 2) (ptDelta α ω / (2 * α)) n).eval
          ((1 - α * r ^ 2) / (1 + α * r ^ 2)) := rfl

/-- Constant-mass (`α = 0`) radial harmonic oscillator eigenvalue
`E_n^{(0)}(L, ω) = (2 n + L + 3 / 2) ω`. -/
def constMassEigenvalue (L ω : ℝ) (n : ℕ) : ℝ :=
  (2 * (n : ℝ) + L + 3 / 2) * ω

/-- Definitional formula for `constMassEigenvalue`. -/
theorem constMassEigenvalue_def (L ω : ℝ) (n : ℕ) :
    constMassEigenvalue L ω n = (2 * (n : ℝ) + L + 3 / 2) * ω := rfl

/-- Constant-mass (`α = 0`) normalization constant `𝒩_{n, L, ω}^{(0)}`. -/
def constMassNormConst (L ω : ℝ) (n : ℕ) : ℝ :=
  (ω / 2) ^ ((1 / 2 : ℝ) * (L + 3 / 2)) *
    Real.sqrt (2 * (n.factorial : ℝ) / Real.Gamma ((n : ℝ) + L + 3 / 2))

/-- Definitional formula for `constMassNormConst`. -/
theorem constMassNormConst_def (L ω : ℝ) (n : ℕ) :
    constMassNormConst L ω n =
      (ω / 2) ^ ((1 / 2 : ℝ) * (L + 3 / 2)) *
        Real.sqrt (2 * (n.factorial : ℝ) / Real.Gamma ((n : ℝ) + L + 3 / 2)) := rfl

/-- Constant-mass (`α = 0`) radial harmonic oscillator bound-state wavefunction
`ψ_n^{(0)}(r; L, ω) = 𝒩_{n, L, ω}^{(0)} r^{L + 1} e^{-ω r^2 / 4} L_n^{(L + 1/2)}(ω r^2 / 2)`. -/
def constMassWavefunction (L ω : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  constMassNormConst L ω n * r ^ (L + 1) * Real.exp (-(1 / 4 : ℝ) * ω * r ^ 2) *
    (Polynomial.genLaguerre ℝ (L + 1 / 2) n).eval ((1 / 2 : ℝ) * ω * r ^ 2)

/-- Definitional formula for `constMassWavefunction`. -/
theorem constMassWavefunction_def (L ω : ℝ) (n : ℕ) (r : ℝ) :
    constMassWavefunction L ω n r =
      constMassNormConst L ω n * r ^ (L + 1) * Real.exp (-(1 / 4 : ℝ) * ω * r ^ 2) *
        (Polynomial.genLaguerre ℝ (L + 1 / 2) n).eval ((1 / 2 : ℝ) * ω * r ^ 2) := rfl

end Papers.arxiv_2512_16510
