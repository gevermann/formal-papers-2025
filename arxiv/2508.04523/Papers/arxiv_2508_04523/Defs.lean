module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosper Rosaire Mama Assandje, Joseph
   Dongho, Thomas Bouetou Bouetou, "Completely Integrable Gradient System on the bivariate beta
   statistical manifold", arXiv:2508.04523, https://arxiv.org/abs/2508.04523v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_04523/README.md.
-/

public import PaperLib.Analysis.ODE.LaxPair
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.Analysis.SpecialFunctions.StirlingBinet
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Definitions for the Bivariate Beta Statistical Manifold and Its Gradient Systems

This module defines the mathematical objects of Mama Assandje, Dongho, and Bouetou Bouetou,
*Completely Integrable Gradient System on the bivariate beta statistical manifold*
(`arXiv:2508.04523`):

1. **Exact three-parameter bivariate Beta family of the first kind (Section 3)**:
   - the open positive octant `paramDomain` and open 2-simplex `simplex2`;
   - the multivariate Beta normalizing constant `bivariateBeta`, density `bivariateBetaDensity`,
     probability measure `bivariateBetaMeasure`, log-likelihood `logLikelihood`, and exponential
     family data `baseMeasureLog`, `suffStat`, `exactPotential`;
   - dual affine coordinates `exactDualCoord`, Legendre dual potential `exactDualPotential`,
     exact Fisher information matrix `exactFisherMatrix`, its determinant `exactFisherDet` and
     explicit Sherman–Morrison inverse `exactFisherInv`, exact gradient vector field
     `exactGradField`, and exact Hamiltonian `exactHamiltonian`.
2. **Stirling asymptotic pseudo-Riemannian structure (Section 4)**:
   - the asymptotic domain `asympDomain = (1, ∞)³`, unit cube `unitCube = [0, 1]³`, Stirling
     potential `asympPotential` (eq. `e17`), leading-order modified potential `asympModPotential`,
     asymptotic dual coordinates `asympDualCoord`, and dual potential `asympDualPotential`;
   - the asymptotic metric `asympMetric` (eq. `e18`), determinant polynomial `asympDetPoly`,
     degenerate loci `asympLineD` and `asympSurfaceV`, regular locus `asympRegDomain`, explicit
     inverse `asympMetricInv` (eq. `e22`), gradient vector field `asympGradField` (eq. `e21`),
     and asymptotic Hamiltonian `asympHamiltonian` (eq. `e25`).
3. **4D canonical Hamiltonian embedding and Lax pair (Sections 3, 5, 6)**:
   - canonical phase space `PhaseSpace4 := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)`
     equipped with `TauCeti.stdSymplecticForm`, the canonical lift `canonicalLift`, the
     Hamiltonian `canonicalHamiltonian`, the commuting first integrals `firstIntegral₁` and
     `firstIntegral₂`, the 4×4 Poisson tensor `poissonTensor4`, and the 3×3 Lax pair matrices
     `asympLaxL` and `asympLaxN`.
-/

public section

namespace Papers.arxiv_2508_04523

open MeasureTheory Real
open scoped Matrix

/-! ### Exact Three-Parameter Bivariate Beta Family (Section 3) -/

/-- The open positive parameter octant `(0, ∞)³` for the three-parameter bivariate Beta family. -/
def paramDomain : Set (Fin 3 → ℝ) :=
  {θ | 0 < θ 0 ∧ 0 < θ 1 ∧ 0 < θ 2}

theorem mem_paramDomain_iff {θ : Fin 3 → ℝ} :
    θ ∈ paramDomain ↔ 0 < θ 0 ∧ 0 < θ 1 ∧ 0 < θ 2 := by
  rfl

/-- The open 2-simplex `{(x₁, x₂) ∈ ℝ² | x₁ > 0, x₂ > 0, x₁ + x₂ < 1}`. -/
def simplex2 : Set (ℝ × ℝ) :=
  {x | 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1}

theorem mem_simplex2_iff {x : ℝ × ℝ} :
    x ∈ simplex2 ↔ 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1 := by
  rfl

/-- The three-parameter Beta normalizing constant `B(a, b, c) = Γ(a) Γ(b) Γ(c) / Γ(a + b + c)`. -/
noncomputable def bivariateBeta (a b c : ℝ) : ℝ :=
  Gamma a * Gamma b * Gamma c / Gamma (a + b + c)

theorem bivariateBeta_def (a b c : ℝ) :
    bivariateBeta a b c = Gamma a * Gamma b * Gamma c / Gamma (a + b + c) := by
  rfl

/-- Probability density function of the three-parameter bivariate Beta distribution of the first
kind on `simplex2`, extended by `0` outside `simplex2`. -/
noncomputable def bivariateBetaDensity (a b c : ℝ) (x : ℝ × ℝ) : ℝ :=
  simplex2.indicator
    (fun y ↦ y.1 ^ (a - 1) * y.2 ^ (b - 1) * (1 - y.1 - y.2) ^ (c - 1) / bivariateBeta a b c) x

theorem bivariateBetaDensity_def (a b c : ℝ) (x : ℝ × ℝ) :
    bivariateBetaDensity a b c x =
      simplex2.indicator
        (fun y ↦ y.1 ^ (a - 1) * y.2 ^ (b - 1) * (1 - y.1 - y.2) ^ (c - 1) / bivariateBeta a b c)
        x := by
  rfl

theorem bivariateBetaDensity_of_mem {a b c : ℝ} {x : ℝ × ℝ} (hx : x ∈ simplex2) :
    bivariateBetaDensity a b c x =
      x.1 ^ (a - 1) * x.2 ^ (b - 1) * (1 - x.1 - x.2) ^ (c - 1) / bivariateBeta a b c := by
  simp [bivariateBetaDensity, Set.indicator_of_mem hx]

theorem bivariateBetaDensity_of_not_mem {a b c : ℝ} {x : ℝ × ℝ} (hx : x ∉ simplex2) :
    bivariateBetaDensity a b c x = 0 := by
  simp [bivariateBetaDensity, Set.indicator_of_notMem hx]

/-- The probability measure on `ℝ × ℝ` with Lebesgue density `bivariateBetaDensity a b c`. -/
noncomputable def bivariateBetaMeasure (a b c : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (bivariateBetaDensity a b c x)

theorem bivariateBetaMeasure_def (a b c : ℝ) :
    bivariateBetaMeasure a b c =
      volume.withDensity fun x ↦ ENNReal.ofReal (bivariateBetaDensity a b c x) := by
  rfl

/-- Log-likelihood function `l(x, θ) = log p_θ(x)` of the bivariate Beta family. -/
noncomputable def logLikelihood (a b c : ℝ) (x : ℝ × ℝ) : ℝ :=
  log (bivariateBetaDensity a b c x)

theorem logLikelihood_def (a b c : ℝ) (x : ℝ × ℝ) :
    logLikelihood a b c x = log (bivariateBetaDensity a b c x) := by
  rfl

/-- Exponential-family base log-density `C(x) = -log x₁ - log x₂ - log(1 - x₁ - x₂)`. -/
noncomputable def baseMeasureLog (x : ℝ × ℝ) : ℝ :=
  -log x.1 - log x.2 - log (1 - x.1 - x.2)

theorem baseMeasureLog_def (x : ℝ × ℝ) :
    baseMeasureLog x = -log x.1 - log x.2 - log (1 - x.1 - x.2) := by
  rfl

/-- Exponential-family sufficient statistics `(log x₁, log x₂, log(1 - x₁ - x₂))`. -/
noncomputable def suffStat (x : ℝ × ℝ) : Fin 3 → ℝ :=
  ![log x.1, log x.2, log (1 - x.1 - x.2)]

theorem suffStat_def (x : ℝ × ℝ) :
    suffStat x = ![log x.1, log x.2, log (1 - x.1 - x.2)] := by
  rfl

@[simp]
theorem suffStat_zero (x : ℝ × ℝ) : suffStat x 0 = log x.1 := by rfl

@[simp]
theorem suffStat_one (x : ℝ × ℝ) : suffStat x 1 = log x.2 := by rfl

@[simp]
theorem suffStat_two (x : ℝ × ℝ) : suffStat x 2 = log (1 - x.1 - x.2) := by rfl

/-- Exact log-partition (potential) function
`Φ(a, b, c) = log Γ(a) + log Γ(b) + log Γ(c) - log Γ(a + b + c)` (eq. `e4`). -/
noncomputable def exactPotential (a b c : ℝ) : ℝ :=
  log (Gamma a) + log (Gamma b) + log (Gamma c) - log (Gamma (a + b + c))

theorem exactPotential_def (a b c : ℝ) :
    exactPotential a b c =
      log (Gamma a) + log (Gamma b) + log (Gamma c) - log (Gamma (a + b + c)) := by
  rfl

/-- Exact dual affine coordinates `η = ∇Φ(a, b, c)` with components
`η_i = ψ(θ_i) - ψ(a + b + c)` (eq. `e8`). -/
noncomputable def exactDualCoord (a b c : ℝ) : Fin 3 → ℝ :=
  ![digamma a - digamma (a + b + c),
    digamma b - digamma (a + b + c),
    digamma c - digamma (a + b + c)]

theorem exactDualCoord_def (a b c : ℝ) :
    exactDualCoord a b c =
      ![digamma a - digamma (a + b + c),
        digamma b - digamma (a + b + c),
        digamma c - digamma (a + b + c)] := by
  rfl

@[simp]
theorem exactDualCoord_zero (a b c : ℝ) :
    exactDualCoord a b c 0 = digamma a - digamma (a + b + c) := by rfl

@[simp]
theorem exactDualCoord_one (a b c : ℝ) :
    exactDualCoord a b c 1 = digamma b - digamma (a + b + c) := by rfl

@[simp]
theorem exactDualCoord_two (a b c : ℝ) :
    exactDualCoord a b c 2 = digamma c - digamma (a + b + c) := by rfl

/-- Exact Legendre dual potential `Ψ(η) = a η₁ + b η₂ + c η₃ - Φ(a, b, c)`. -/
noncomputable def exactDualPotential (a b c : ℝ) : ℝ :=
  a * digamma a - a * digamma (a + b + c) +
    b * digamma b - b * digamma (a + b + c) +
    c * digamma c - c * digamma (a + b + c) -
    log (Gamma a) - log (Gamma b) - log (Gamma c) + log (Gamma (a + b + c))

theorem exactDualPotential_def (a b c : ℝ) :
    exactDualPotential a b c =
      a * digamma a - a * digamma (a + b + c) +
        b * digamma b - b * digamma (a + b + c) +
        c * digamma c - c * digamma (a + b + c) -
        log (Gamma a) - log (Gamma b) - log (Gamma c) + log (Gamma (a + b + c)) := by
  rfl

/-- Exact positive-definite Fisher information matrix `G(a, b, c) = Hess Φ(a, b, c)` with diagonal
entries `ψ'(θ_i) - ψ'(a + b + c)` and off-diagonal entries `-ψ'(a + b + c)`. -/
noncomputable def exactFisherMatrix (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![polygamma 1 a - polygamma 1 (a + b + c), -polygamma 1 (a + b + c),
        -polygamma 1 (a + b + c);
     -polygamma 1 (a + b + c), polygamma 1 b - polygamma 1 (a + b + c),
        -polygamma 1 (a + b + c);
     -polygamma 1 (a + b + c), -polygamma 1 (a + b + c),
        polygamma 1 c - polygamma 1 (a + b + c)]

theorem exactFisherMatrix_def (a b c : ℝ) :
    exactFisherMatrix a b c =
      !![polygamma 1 a - polygamma 1 (a + b + c), -polygamma 1 (a + b + c),
            -polygamma 1 (a + b + c);
         -polygamma 1 (a + b + c), polygamma 1 b - polygamma 1 (a + b + c),
            -polygamma 1 (a + b + c);
         -polygamma 1 (a + b + c), -polygamma 1 (a + b + c),
            polygamma 1 c - polygamma 1 (a + b + c)] := by
  rfl

/-- Closed-form determinant of `exactFisherMatrix a b c`. -/
noncomputable def exactFisherDet (a b c : ℝ) : ℝ :=
  polygamma 1 a * polygamma 1 b * polygamma 1 c -
    polygamma 1 (a + b + c) *
      (polygamma 1 a * polygamma 1 b +
        polygamma 1 a * polygamma 1 c +
        polygamma 1 b * polygamma 1 c)

theorem exactFisherDet_def (a b c : ℝ) :
    exactFisherDet a b c =
      polygamma 1 a * polygamma 1 b * polygamma 1 c -
        polygamma 1 (a + b + c) *
          (polygamma 1 a * polygamma 1 b +
            polygamma 1 a * polygamma 1 c +
            polygamma 1 b * polygamma 1 c) := by
  rfl

/-- Explicit inverse `G(a, b, c)⁻¹` of `exactFisherMatrix a b c` via cofactors /
Sherman–Morrison. -/
noncomputable def exactFisherInv (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let pa := polygamma 1 a
  let pb := polygamma 1 b
  let pc := polygamma 1 c
  let ps := polygamma 1 (a + b + c)
  let d := exactFisherDet a b c
  !![(pb * pc - ps * (pb + pc)) / d, (ps * pc) / d, (ps * pb) / d;
     (ps * pc) / d, (pa * pc - ps * (pa + pc)) / d, (ps * pa) / d;
     (ps * pb) / d, (ps * pa) / d, (pa * pb - ps * (pa + pb)) / d]

theorem exactFisherInv_def (a b c : ℝ) :
    exactFisherInv a b c =
      let pa := polygamma 1 a
      let pb := polygamma 1 b
      let pc := polygamma 1 c
      let ps := polygamma 1 (a + b + c)
      let d := exactFisherDet a b c
      !![(pb * pc - ps * (pb + pc)) / d, (ps * pc) / d, (ps * pb) / d;
         (ps * pc) / d, (pa * pc - ps * (pa + pc)) / d, (ps * pa) / d;
         (ps * pb) / d, (ps * pa) / d, (pa * pb - ps * (pa + pb)) / d] := by
  rfl

/-- Exact gradient vector field `-G(a, b, c)⁻¹ ∇Φ(a, b, c)`. -/
noncomputable def exactGradField (a b c : ℝ) : Fin 3 → ℝ :=
  -(exactFisherInv a b c *ᵥ exactDualCoord a b c)

theorem exactGradField_def (a b c : ℝ) :
    exactGradField a b c = -(exactFisherInv a b c *ᵥ exactDualCoord a b c) := by
  rfl

/-- Exact Hamiltonian function `H(a, b, c) = η₂ / η₁ + η₃ / η₂` (eq. `e13`). -/
noncomputable def exactHamiltonian (a b c : ℝ) : ℝ :=
  exactDualCoord a b c 1 / exactDualCoord a b c 0 +
    exactDualCoord a b c 2 / exactDualCoord a b c 1

theorem exactHamiltonian_def (a b c : ℝ) :
    exactHamiltonian a b c =
      exactDualCoord a b c 1 / exactDualCoord a b c 0 +
        exactDualCoord a b c 2 / exactDualCoord a b c 1 := by
  rfl

/-! ### Stirling Asymptotic Pseudo-Riemannian Structure (Section 4) -/

/-- The asymptotic parameter domain `(1, ∞)³`. -/
def asympDomain : Set (Fin 3 → ℝ) :=
  {θ | 1 < θ 0 ∧ 1 < θ 1 ∧ 1 < θ 2}

theorem mem_asympDomain_iff {θ : Fin 3 → ℝ} :
    θ ∈ asympDomain ↔ 1 < θ 0 ∧ 1 < θ 1 ∧ 1 < θ 2 := by
  rfl

/-- The closed unit cube `Υ = [0, 1]³` from Section 4.1. -/
def unitCube : Set (Fin 3 → ℝ) :=
  {θ | ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1}

theorem mem_unitCube_iff {θ : Fin 3 → ℝ} :
    θ ∈ unitCube ↔ ∀ i, θ i ∈ Set.Icc (0 : ℝ) 1 := by
  rfl

/-- The asymptotic potential function of eq. (`e17`):
`Φ_asymp(a, b, c) = (a + b + c - 1/2) log(a + b + c - 1) + (1/2 - a) log(a - 1) +
(1/2 - b) log(b - 1) + (1/2 - c) log(c - 1) - log(2π) - 2`. -/
noncomputable def asympPotential (a b c : ℝ) : ℝ :=
  (a + b + c - 1 / 2) * log (a + b + c - 1) +
    (1 / 2 - a) * log (a - 1) +
    (1 / 2 - b) * log (b - 1) +
    (1 / 2 - c) * log (c - 1) -
    log (2 * Real.pi) - 2

theorem asympPotential_def (a b c : ℝ) :
    asympPotential a b c =
      (a + b + c - 1 / 2) * log (a + b + c - 1) +
        (1 / 2 - a) * log (a - 1) +
        (1 / 2 - b) * log (b - 1) +
        (1 / 2 - c) * log (c - 1) -
        log (2 * Real.pi) - 2 := by
  rfl

/-- Modified leading-order asymptotic potential obtained from `asympPotential` by dropping the
subleading `(1/2) log(a + b + c - 1)` term; its exact gradient is `asympDualCoord` and its
exact Hessian is `asympMetric`. -/
noncomputable def asympModPotential (a b c : ℝ) : ℝ :=
  (a + b + c - 1) * log (a + b + c - 1) +
    (1 / 2 - a) * log (a - 1) +
    (1 / 2 - b) * log (b - 1) +
    (1 / 2 - c) * log (c - 1) -
    log (2 * Real.pi) - 2

theorem asympModPotential_def (a b c : ℝ) :
    asympModPotential a b c =
      (a + b + c - 1) * log (a + b + c - 1) +
        (1 / 2 - a) * log (a - 1) +
        (1 / 2 - b) * log (b - 1) +
        (1 / 2 - c) * log (c - 1) -
        log (2 * Real.pi) - 2 := by
  rfl

/-- Asymptotic dual coordinates `η_i = log(a + b + c - 1) - log(θ_i - 1) - 1 / (2 (θ_i - 1))`
(Section 4.1, lines 787–789). -/
noncomputable def asympDualCoord (a b c : ℝ) : Fin 3 → ℝ :=
  ![log (a + b + c - 1) - log (a - 1) - (1 / 2) / (a - 1),
    log (a + b + c - 1) - log (b - 1) - (1 / 2) / (b - 1),
    log (a + b + c - 1) - log (c - 1) - (1 / 2) / (c - 1)]

theorem asympDualCoord_def (a b c : ℝ) :
    asympDualCoord a b c =
      ![log (a + b + c - 1) - log (a - 1) - (1 / 2) / (a - 1),
        log (a + b + c - 1) - log (b - 1) - (1 / 2) / (b - 1),
        log (a + b + c - 1) - log (c - 1) - (1 / 2) / (c - 1)] := by
  rfl

@[simp]
theorem asympDualCoord_zero (a b c : ℝ) :
    asympDualCoord a b c 0 = log (a + b + c - 1) - log (a - 1) - (1 / 2) / (a - 1) := by rfl

@[simp]
theorem asympDualCoord_one (a b c : ℝ) :
    asympDualCoord a b c 1 = log (a + b + c - 1) - log (b - 1) - (1 / 2) / (b - 1) := by rfl

@[simp]
theorem asympDualCoord_two (a b c : ℝ) :
    asympDualCoord a b c 2 = log (a + b + c - 1) - log (c - 1) - (1 / 2) / (c - 1) := by rfl

/-- Asymptotic dual potential `Ψ_asymp` (Section 4.1, Proposition 5). -/
noncomputable def asympDualPotential (k a b c : ℝ) : ℝ :=
  -(a / (2 * (a - 1))) - b / (2 * (b - 1)) - c / (2 * (c - 1)) +
    (1 / 2) * log (a + b + c - 1) - (1 / 2) * log (a - 1) -
    (1 / 2) * log (b - 1) - (1 / 2) * log (c - 1) - k

theorem asympDualPotential_def (k a b c : ℝ) :
    asympDualPotential k a b c =
      -(a / (2 * (a - 1))) - b / (2 * (b - 1)) - c / (2 * (c - 1)) +
        (1 / 2) * log (a + b + c - 1) - (1 / 2) * log (a - 1) -
        (1 / 2) * log (b - 1) - (1 / 2) * log (c - 1) - k := by
  rfl

/-- The asymptotic pseudo-Riemannian metric matrix `G` of eq. (`e18`). -/
noncomputable def asympMetric (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s := 1 / (a + b + c - 1)
  !![s - (a - 3 / 2) / (a - 1) ^ 2, s, s;
     s, s - (b - 3 / 2) / (b - 1) ^ 2, s;
     s, s, s - (c - 3 / 2) / (c - 1) ^ 2]

theorem asympMetric_def (a b c : ℝ) :
    asympMetric a b c =
      let s := 1 / (a + b + c - 1)
      !![s - (a - 3 / 2) / (a - 1) ^ 2, s, s;
         s, s - (b - 3 / 2) / (b - 1) ^ 2, s;
         s, s, s - (c - 3 / 2) / (c - 1) ^ 2] := by
  rfl

/-- The cubic numerator polynomial governing `det (asympMetric a b c)`:
`4 a b c - 8 a b - 8 a c - 8 b c + 15 a + 15 b + 15 c - 27`. -/
def asympDetPoly (a b c : ℝ) : ℝ :=
  4 * c * a * b - 8 * c * a + 15 * a - 8 * b * a + 15 * c - 8 * b * c - 27 + 15 * b

theorem asympDetPoly_def (a b c : ℝ) :
    asympDetPoly a b c =
      4 * c * a * b - 8 * c * a + 15 * a - 8 * b * a + 15 * c - 8 * b * c - 27 + 15 * b := by
  rfl

/-- The affine line `D = {(a, 3/2, 3/2) | a ∈ ℝ}` contained in the degenerate locus. -/
def asympLineD : Set (Fin 3 → ℝ) :=
  {θ | θ 1 = 3 / 2 ∧ θ 2 = 3 / 2}

theorem mem_asympLineD_iff {θ : Fin 3 → ℝ} :
    θ ∈ asympLineD ↔ θ 1 = 3 / 2 ∧ θ 2 = 3 / 2 := by
  rfl

/-- The algebraic surface `V` parametrized by
`a = (8 b c - 15 b - 15 c + 27) / (4 b c - 8 b - 8 c + 15)` where the denominator is nonzero. -/
def asympSurfaceV : Set (Fin 3 → ℝ) :=
  {θ | 4 * θ 2 * θ 1 - 8 * θ 1 - 8 * θ 2 + 15 ≠ 0 ∧
    θ 0 = (8 * θ 1 * θ 2 - 15 * θ 1 - 15 * θ 2 + 27) /
      (4 * θ 2 * θ 1 - 8 * θ 1 - 8 * θ 2 + 15)}

theorem mem_asympSurfaceV_iff {θ : Fin 3 → ℝ} :
    θ ∈ asympSurfaceV ↔
      4 * θ 2 * θ 1 - 8 * θ 1 - 8 * θ 2 + 15 ≠ 0 ∧
        θ 0 = (8 * θ 1 * θ 2 - 15 * θ 1 - 15 * θ 2 + 27) /
          (4 * θ 2 * θ 1 - 8 * θ 1 - 8 * θ 2 + 15) := by
  rfl

/-- The regular asymptotic domain `(1, ∞)³ \ (V ∪ D)` on which `asympMetric` is non-degenerate. -/
def asympRegDomain : Set (Fin 3 → ℝ) :=
  asympDomain \ (asympSurfaceV ∪ asympLineD)

theorem mem_asympRegDomain_iff {θ : Fin 3 → ℝ} :
    θ ∈ asympRegDomain ↔ θ ∈ asympDomain ∧ θ ∉ asympSurfaceV ∧ θ ∉ asympLineD := by
  simp [asympRegDomain]

/-- Explicit inverse `G⁻¹` of `asympMetric a b c` from eq. (`e22`). -/
noncomputable def asympMetricInv (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let d := asympDetPoly a b c
  !![-(2 * (a - 1) ^ 2 * (-6 * b * a - 6 * c * a + 9 * a + 4 * c * a * b - c - b + 3) / d),
     -(4 * (2 * c - 3) * (b - 1) ^ 2 * (a - 1) ^ 2 / d),
     -(4 * (2 * b - 3) * (c - 1) ^ 2 * (a - 1) ^ 2 / d);
     -(4 * (2 * c - 3) * (b - 1) ^ 2 * (a - 1) ^ 2 / d),
     -(2 * (b - 1) ^ 2 * (-6 * b * a - a + 4 * c * a * b + 9 * b - c - 6 * b * c + 3) / d),
     -(4 * (2 * a - 3) * (b - 1) ^ 2 * (c - 1) ^ 2 / d);
     -(4 * (2 * b - 3) * (c - 1) ^ 2 * (a - 1) ^ 2 / d),
     -(4 * (2 * a - 3) * (b - 1) ^ 2 * (c - 1) ^ 2 / d),
     -(2 * (c - 1) ^ 2 * (-6 * c * a - a + 4 * c * a * b + 9 * c + 3 - b - 6 * b * c) / d)]

theorem asympMetricInv_def (a b c : ℝ) :
    asympMetricInv a b c =
      let d := asympDetPoly a b c
      !![-(2 * (a - 1) ^ 2 * (-6 * b * a - 6 * c * a + 9 * a + 4 * c * a * b - c - b + 3) / d),
         -(4 * (2 * c - 3) * (b - 1) ^ 2 * (a - 1) ^ 2 / d),
         -(4 * (2 * b - 3) * (c - 1) ^ 2 * (a - 1) ^ 2 / d);
         -(4 * (2 * c - 3) * (b - 1) ^ 2 * (a - 1) ^ 2 / d),
         -(2 * (b - 1) ^ 2 * (-6 * b * a - a + 4 * c * a * b + 9 * b - c - 6 * b * c + 3) / d),
         -(4 * (2 * a - 3) * (b - 1) ^ 2 * (c - 1) ^ 2 / d);
         -(4 * (2 * b - 3) * (c - 1) ^ 2 * (a - 1) ^ 2 / d),
         -(4 * (2 * a - 3) * (b - 1) ^ 2 * (c - 1) ^ 2 / d),
         -(2 * (c - 1) ^ 2 * (-6 * c * a - a + 4 * c * a * b + 9 * c + 3 - b - 6 * b * c) /
           d)] := by
  rfl

/-- Explicit asymptotic gradient vector field of eq. (`e21`). -/
noncomputable def asympGradField (a b c : ℝ) : Fin 3 → ℝ :=
  let d := asympDetPoly a b c
  let η := asympDualCoord a b c
  ![2 * (a - 1) ^ 2 * (-6 * b * a - 6 * c * a + 9 * a + 4 * c * a * b - c - b + 3) / d * η 0 +
      4 * (2 * c - 3) * (b - 1) ^ 2 * (a - 1) ^ 2 / d * η 1 +
      4 * (2 * b - 3) * (c - 1) ^ 2 * (a - 1) ^ 2 / d * η 2,
    4 * (2 * c - 3) * (b - 1) ^ 2 * (a - 1) ^ 2 / d * η 0 +
      2 * (b - 1) ^ 2 * (-6 * b * a - a + 4 * c * a * b + 9 * b - c - 6 * b * c + 3) / d * η 1 +
      4 * (2 * a - 3) * (b - 1) ^ 2 * (c - 1) ^ 2 / d * η 2,
    4 * (2 * b - 3) * (c - 1) ^ 2 * (a - 1) ^ 2 / d * η 0 +
      4 * (2 * a - 3) * (b - 1) ^ 2 * (c - 1) ^ 2 / d * η 1 +
      2 * (c - 1) ^ 2 * (-6 * c * a - a + 4 * c * a * b + 9 * c + 3 - b - 6 * b * c) / d * η 2]

theorem asympGradField_def (a b c : ℝ) :
    asympGradField a b c =
      let d := asympDetPoly a b c
      let η := asympDualCoord a b c
      ![2 * (a - 1) ^ 2 * (-6 * b * a - 6 * c * a + 9 * a + 4 * c * a * b - c - b + 3) / d *
          η 0 +
          4 * (2 * c - 3) * (b - 1) ^ 2 * (a - 1) ^ 2 / d * η 1 +
          4 * (2 * b - 3) * (c - 1) ^ 2 * (a - 1) ^ 2 / d * η 2,
        4 * (2 * c - 3) * (b - 1) ^ 2 * (a - 1) ^ 2 / d * η 0 +
          2 * (b - 1) ^ 2 * (-6 * b * a - a + 4 * c * a * b + 9 * b - c - 6 * b * c + 3) / d *
            η 1 +
          4 * (2 * a - 3) * (b - 1) ^ 2 * (c - 1) ^ 2 / d * η 2,
        4 * (2 * b - 3) * (c - 1) ^ 2 * (a - 1) ^ 2 / d * η 0 +
          4 * (2 * a - 3) * (b - 1) ^ 2 * (c - 1) ^ 2 / d * η 1 +
          2 * (c - 1) ^ 2 * (-6 * c * a - a + 4 * c * a * b + 9 * c + 3 - b - 6 * b * c) / d *
            η 2] := by
  rfl

/-- Asymptotic Hamiltonian function `H(a, b, c) = η₂ / η₁ + η₃ / η₂` (eq. `e25`). -/
noncomputable def asympHamiltonian (a b c : ℝ) : ℝ :=
  asympDualCoord a b c 1 / asympDualCoord a b c 0 +
    asympDualCoord a b c 2 / asympDualCoord a b c 1

theorem asympHamiltonian_def (a b c : ℝ) :
    asympHamiltonian a b c =
      asympDualCoord a b c 1 / asympDualCoord a b c 0 +
        asympDualCoord a b c 2 / asympDualCoord a b c 1 := by
  rfl

/-! ### 4D Canonical Phase Space, Poisson Tensor, and Lax Pair (Sections 3, 5, 6) -/

/-- The 4-dimensional canonical phase space `ℝ² × ℝ²` carrying `TauCeti.stdSymplecticForm`,
representing `((P₁, P'₁), (Q₁, Q'₁))`. -/
abbrev PhaseSpace4 : Type :=
  EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)

/-- Embedding of dual coordinates `η = (η₁, η₂, η₃)` into 4D canonical coordinates
`((1/η₁, 1/η₂), (η₂, η₃))` on the invariant hypersurface `Q₁ P'₁ = 1`. -/
noncomputable def canonicalLift (η : Fin 3 → ℝ) : PhaseSpace4 :=
  (WithLp.toLp 2 ![(η 0)⁻¹, (η 1)⁻¹], WithLp.toLp 2 ![η 1, η 2])

theorem canonicalLift_def (η : Fin 3 → ℝ) :
    canonicalLift η = (WithLp.toLp 2 ![(η 0)⁻¹, (η 1)⁻¹], WithLp.toLp 2 ![η 1, η 2]) := by
  rfl

@[simp]
theorem canonicalLift_fst_zero (η : Fin 3 → ℝ) : (canonicalLift η).1 0 = (η 0)⁻¹ := by rfl

@[simp]
theorem canonicalLift_fst_one (η : Fin 3 → ℝ) : (canonicalLift η).1 1 = (η 1)⁻¹ := by rfl

@[simp]
theorem canonicalLift_snd_zero (η : Fin 3 → ℝ) : (canonicalLift η).2 0 = η 1 := by rfl

@[simp]
theorem canonicalLift_snd_one (η : Fin 3 → ℝ) : (canonicalLift η).2 1 = η 2 := by rfl

/-- First commuting integral `H₁(P, Q) = P₁ Q₁` on `PhaseSpace4`. -/
def firstIntegral₁ (z : PhaseSpace4) : ℝ :=
  z.1 0 * z.2 0

theorem firstIntegral₁_def (z : PhaseSpace4) :
    firstIntegral₁ z = z.1 0 * z.2 0 := by
  rfl

/-- Second commuting integral `H₂(P, Q) = P'₁ Q'₁` on `PhaseSpace4`. -/
def firstIntegral₂ (z : PhaseSpace4) : ℝ :=
  z.1 1 * z.2 1

theorem firstIntegral₂_def (z : PhaseSpace4) :
    firstIntegral₂ z = z.1 1 * z.2 1 := by
  rfl

/-- The 4D canonical Hamiltonian `H(P, Q) = P₁ Q₁ + P'₁ Q'₁`. -/
def canonicalHamiltonian (z : PhaseSpace4) : ℝ :=
  firstIntegral₁ z + firstIntegral₂ z

theorem canonicalHamiltonian_def (z : PhaseSpace4) :
    canonicalHamiltonian z = firstIntegral₁ z + firstIntegral₂ z := by
  rfl

theorem canonicalHamiltonian_eq_inner (z : PhaseSpace4) :
    canonicalHamiltonian z = inner ℝ z.1 z.2 := by
  simp [canonicalHamiltonian, firstIntegral₁, firstIntegral₂, PiLp.inner_apply,
    Fin.sum_univ_two, mul_comm]

/-- The 4×4 canonical Poisson tensor matrix `Π` of eqs. (`e15`) and (`e27`) in coordinate order
`(P₁, Q₁, P'₁, Q'₁)`. -/
def poissonTensor4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     -1, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, -1, 0]

theorem poissonTensor4_def :
    poissonTensor4 =
      !![0, 1, 0, 0;
         -1, 0, 0, 0;
         0, 0, 0, 1;
         0, 0, -1, 0] := by
  rfl

/-- Coordinate flattening `(P₁, Q₁, P'₁, Q'₁)` of a point in `PhaseSpace4`. -/
def toPQVec (z : PhaseSpace4) : Fin 4 → ℝ :=
  ![z.1 0, z.2 0, z.1 1, z.2 1]

theorem toPQVec_def (z : PhaseSpace4) :
    toPQVec z = ![z.1 0, z.2 0, z.1 1, z.2 1] := by
  rfl

@[simp]
theorem toPQVec_zero (z : PhaseSpace4) : toPQVec z 0 = z.1 0 := by rfl

@[simp]
theorem toPQVec_one (z : PhaseSpace4) : toPQVec z 1 = z.2 0 := by rfl

@[simp]
theorem toPQVec_two (z : PhaseSpace4) : toPQVec z 2 = z.1 1 := by rfl

@[simp]
theorem toPQVec_three (z : PhaseSpace4) : toPQVec z 3 = z.2 1 := by rfl

/-- Exact log-partition potential viewed as a function on `EuclideanSpace ℝ (Fin 3)` for
dually-flat Hessian geometry. -/
noncomputable def exactPotentialEucl (θ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  exactPotential (θ 0) (θ 1) (θ 2)

theorem exactPotentialEucl_def (θ : EuclideanSpace ℝ (Fin 3)) :
    exactPotentialEucl θ = exactPotential (θ 0) (θ 1) (θ 2) := by
  rfl

/-- Partial derivatives `(∂F/∂P₁, ∂F/∂Q₁, ∂F/∂P'₁, ∂F/∂Q'₁)` of a function `F : PhaseSpace4 → ℝ`
ordered to match `poissonTensor4` (eqs. `sh`, `e15`, `e27`). -/
noncomputable def partialCoordPQ (F : PhaseSpace4 → ℝ) (z : PhaseSpace4) : Fin 4 → ℝ :=
  ![fderiv ℝ F z (WithLp.toLp 2 ![(1 : ℝ), 0], 0),
    fderiv ℝ F z (0, WithLp.toLp 2 ![(1 : ℝ), 0]),
    fderiv ℝ F z (WithLp.toLp 2 ![(0 : ℝ), 1], 0),
    fderiv ℝ F z (0, WithLp.toLp 2 ![(0 : ℝ), 1])]

theorem partialCoordPQ_def (F : PhaseSpace4 → ℝ) (z : PhaseSpace4) :
    partialCoordPQ F z =
      ![fderiv ℝ F z (WithLp.toLp 2 ![(1 : ℝ), 0], 0),
        fderiv ℝ F z (0, WithLp.toLp 2 ![(1 : ℝ), 0]),
        fderiv ℝ F z (WithLp.toLp 2 ![(0 : ℝ), 1], 0),
        fderiv ℝ F z (0, WithLp.toLp 2 ![(0 : ℝ), 1])] := by
  rfl

/-- Coordinate Poisson bracket `{F, G}_Π(z) = ∑ i j, Π_{i,j} ∂_i F(z) ∂_j G(z)` induced by the
4×4 Poisson bivector `poissonTensor4` (`Manuscript.tex:272-276`). -/
noncomputable def poissonTensor4Bracket (F G : PhaseSpace4 → ℝ) (z : PhaseSpace4) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, poissonTensor4 i j * partialCoordPQ F z i * partialCoordPQ G z j

theorem poissonTensor4Bracket_def (F G : PhaseSpace4 → ℝ) (z : PhaseSpace4) :
    poissonTensor4Bracket F G z =
      ∑ i : Fin 4, ∑ j : Fin 4,
        poissonTensor4 i j * partialCoordPQ F z i * partialCoordPQ G z j := by
  rfl

/-- The 3×3 symmetric Lax matrix `L(a, b, c)` of Section 6 (Theorem 5). -/
noncomputable def asympLaxL (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let η := asympDualCoord a b c
  !![η 1 / η 0, 0, sqrt (η 2 / η 0);
     0, 0, 0;
     sqrt (η 2 / η 0), 0, η 2 / η 1]

theorem asympLaxL_def (a b c : ℝ) :
    asympLaxL a b c =
      let η := asympDualCoord a b c
      !![η 1 / η 0, 0, sqrt (η 2 / η 0);
         0, 0, 0;
         sqrt (η 2 / η 0), 0, η 2 / η 1] := by
  rfl

/-- The 3×3 diagonal Lax partner matrix `N(ℓ)` of Section 6 (Theorem 5). -/
def asympLaxN (ℓ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ℓ, 0, 0;
     0, 0, 0;
     0, 0, ℓ]

theorem asympLaxN_def (ℓ : ℝ) :
    asympLaxN ℓ =
      !![ℓ, 0, 0;
         0, 0, 0;
         0, 0, ℓ] := by
  rfl

end Papers.arxiv_2508_04523
