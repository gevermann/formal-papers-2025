module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Mamun Miah, Ryuhei Wakida, Masato
   Kimura, "Energy-consistent dynamic fracture phase field models: unilateral constraints and
   finite element simulations", arXiv:2506.14788 (v1), https://arxiv.org/abs/2506.14788.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2506_14788.ConstitutiveTensors

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy Functionals and Energy Dissipation Identities for DF-PFM and Unilateral DF-PFM

Formalizes the governing PDE systems (`\eqref{DF}` and `\eqref{DFU}`), total energies
(`E` and `E^\dagger`), external force energy injection rates (`\dot{F}` and `\dot{F}^\dagger`),
intermediate differentiation and integration-by-parts identities (`\eqref{q1}`, `\eqref{dee}`,
`\eqref{ibp}`, `\eqref{dke}`, `\eqref{dse}`, `\eqref{alpha}`, `\eqref{q2}`, `\eqref{dee2}`,
`\eqref{ibp2}`), and Theorems 2.1 (`\label{Theorem1:a}`) and 3.2 (`\label{Theorem1:a2}`) of
Miah, Wakida, and Kimura (`arXiv:2506.14788v1`).

## Main declarations

* `Papers.«arxiv-2506.14788».pointwiseGrad`, `Papers.«arxiv-2506.14788».vecDiv`,
  `Papers.«arxiv-2506.14788».matrixDiv`, `Papers.«arxiv-2506.14788».normalDeriv`,
  `Papers.«arxiv-2506.14788».tractionVec`: pointwise spatial differential and boundary operators.
* `Papers.«arxiv-2506.14788».elasticEnergy`, `Papers.«arxiv-2506.14788».kineticEnergy`,
  `Papers.«arxiv-2506.14788».surfaceEnergy`, `Papers.«arxiv-2506.14788».totalEnergy`,
  `Papers.«arxiv-2506.14788».energyInjectionRate`: standard DF-PFM energies (`\eqref{oee}`,
  `\eqref{oke}`, `\eqref{ose}`) and external power (`\eqref{oei}`).
* `Papers.«arxiv-2506.14788».unilateralElasticEnergy`,
  `Papers.«arxiv-2506.14788».unilateralTotalEnergy`,
  `Papers.«arxiv-2506.14788».unilateralEnergyInjectionRate`: unilateral DF-PFM energies
  (`\eqref{eeld}`) and external power (`\eqref{dFd}`).
* `Papers.«arxiv-2506.14788».unidirectional_flow_mul_eq_sq`: unidirectional gradient-flow
  algebraic identity `\alpha > 0 \wedge \alpha a = (b)_+ \implies a b = \alpha a^2`
  (`\eqref{alpha}`).
* `Papers.«arxiv-2506.14788».IsClassicalDFPFMSolution`,
  `Papers.«arxiv-2506.14788».formal_energy_dissipation_identity_I`,
  `Papers.«arxiv-2506.14788».formal_energy_dissipation_identity_I_ae`,
  `Papers.«arxiv-2506.14788».quasistatic_energy_dissipation_identity`: Theorem 2.1
  (`\label{Theorem1:a}`, Eq. `\eqref{Eq:Theorem2:a}`) and its quasi-static (`\rho = 0`) limit.
* `Papers.«arxiv-2506.14788».IsClassicalUnilateralDFPFMSolution`,
  `Papers.«arxiv-2506.14788».formal_energy_dissipation_identity_II`,
  `Papers.«arxiv-2506.14788».formal_energy_dissipation_identity_II_ae`: Theorem 3.2
  (`\label{Theorem1:a2}`, Eq. `\eqref{Eq:Theorem2:a2}`).

## Source correspondence

* `Wave_NP-F-PFM-arXiv-v3.tex`:
  Section 2 (`\eqref{DF}`, `\eqref{oee}`, `\eqref{oke}`, `\eqref{ose}`, `\eqref{oei}`,
  Theorem 2.1 `\label{Theorem1:a}` / `\eqref{Eq:Theorem2:a}`, `\eqref{q1}`--`\eqref{alpha}`) and
  Section 3 (`\eqref{DFU}`, `\eqref{eeld}`, `\eqref{dFd}`, Theorem 3.2 `\label{Theorem1:a2}` /
  `\eqref{Eq:Theorem2:a2}`, `\eqref{q2}`--`\eqref{ibp2}`).

## Formalization notes

None (note that Eq. `\eqref{Eq:Theorem2:a2}` in the source text uses the shorthand
`E^\dagger(u(t), z(t), t)` and `\dot{F}^\dagger(u(t), z(t), t)` for the four- and
three-argument functionals `E^\dagger(t, u(t), \dot{u}(t), z(t))` and
`\dot{F}^\dagger(t, u(t), z(t))` defined immediately above).
-/

@[expose] public section

namespace Papers.arxiv_2506_14788

open Elasticity Matrix MeasureTheory Set TauCeti.PDE TopologicalSpace
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Pointwise Differential Operators and Unidirectional Gradient-Flow Lemma -/

section DifferentialOperators

variable {d : ℕ}

/-- Pointwise Euclidean gradient `∇z(x) ∈ ℝ^d` of a scalar field `z : ℝ^d → ℝ`. -/
noncomputable def pointwiseGrad
    (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ z x)

theorem pointwiseGrad_def
    (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseGrad z x =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ z x) := rfl

@[simp]
theorem inner_pointwiseGrad
    (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    ⟪pointwiseGrad z x, v⟫_ℝ = fderiv ℝ z x v :=
  InnerProductSpace.toDual_symm_apply

/-- Pointwise scalar divergence `div w(x) = ∑ j, ∂_j w_j(x)` of a vector field `w : ℝ^d → ℝ^d`. -/
noncomputable def vecDiv
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, fderiv ℝ (fun y ↦ w y j) x (EuclideanSpace.single j (1 : ℝ))

theorem vecDiv_def
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    vecDiv w x = ∑ j : Fin d, fderiv ℝ (fun y ↦ w y j) x (EuclideanSpace.single j (1 : ℝ)) := rfl

/-- Pointwise row-wise divergence `(div S(x))_i = ∑ j, ∂_j S_{ij}(x)` of a matrix field
`S : ℝ^d → ℝ^{d × d}`. -/
noncomputable def matrixDiv
    (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦
    ∑ j : Fin d, fderiv ℝ (fun y ↦ S y i j) x (EuclideanSpace.single j (1 : ℝ)))

theorem matrixDiv_def
    (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    matrixDiv S x = WithLp.toLp 2 (fun i : Fin d ↦
      ∑ j : Fin d, fderiv ℝ (fun y ↦ S y i j) x (EuclideanSpace.single j (1 : ℝ))) := rfl

/-- Pointwise normal derivative `∂z/∂ν(x) = ⟪∇z(x), ν(x)⟫`. -/
noncomputable def normalDeriv
    (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪pointwiseGrad z x, ν x⟫_ℝ

theorem normalDeriv_def
    (z : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    normalDeriv z ν x = ⟪pointwiseGrad z x, ν x⟫_ℝ := rfl

/-- Pointwise boundary traction vector `S(x) ν(x) ∈ ℝ^d`. -/
noncomputable def tractionVec
    (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (S x).toEuclideanLin (ν x)

theorem tractionVec_def
    (S : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    tractionVec S ν x = (S x).toEuclideanLin (ν x) := rfl

/-- **Unidirectional gradient-flow algebraic identity** (Section 2, Eq. `\eqref{alpha}`):
if `α > 0` and `α a = max(b, 0)`, then `a b = α a²`. -/
theorem unidirectional_flow_mul_eq_sq {α a b : ℝ} (hα : 0 < α) (h : α * a = posPart b) :
    a * b = α * a ^ 2 := by
  rw [posPart_def] at h
  rcases le_or_gt 0 b with hb | hb
  · rw [max_eq_left hb] at h
    calc a * b = a * (α * a) := by rw [← h]
      _ = α * a ^ 2 := by ring
  · rw [max_eq_right hb.le] at h
    have ha : a = 0 := (mul_eq_zero.mp h).resolve_left hα.ne'
    simp [ha]

end DifferentialOperators

/-! ### 2. Energy Functionals and External Force Power (`\eqref{oee}`--`\eqref{oei}`) -/

section EnergyDefinitions

variable {d : ℕ}

/-- Domain volume measure `dx` restricted to `Ω ⊆ ℝ^d`. -/
noncomputable def domainMeasure (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))

theorem domainMeasure_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    domainMeasure Ω = volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := rfl

/-- Boundary surface measure `ds` on `Γ ⊆ ∂Ω` induced by `TauCeti.PDE.euclideanSurfaceMeasure`. -/
noncomputable def boundaryPieceMeasure (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ

theorem boundaryPieceMeasure_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    boundaryPieceMeasure Ω Γ =
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ := rfl

/-- Elastic energy including external body and Neumann traction potentials
(Section 2, Eq. `\eqref{oee}`):
`E_el(t, u, z) = (1/2) ∫_Ω ⟪σ[u, z], e[u]⟫ dx - ∫_Ω ⟪f(t), u⟫ dx - ∫_{Γ_N} ⟪q(t), u⟫ ds`. -/
noncomputable def elasticEnergy
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (C : FourthOrderTensor (Fin d))
    (f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, ⟪damagedStress C (z x) (pointwiseStrain u x), pointwiseStrain u x⟫_ℝ
      ∂domainMeasure Ω -
    ∫ x, ⟪f t x, u x⟫_ℝ ∂domainMeasure Ω -
    ∫ x, ⟪q t x, u x⟫_ℝ ∂boundaryPieceMeasure Ω ΓN

theorem elasticEnergy_def
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (C : FourthOrderTensor (Fin d))
    (f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) → ℝ) :
    elasticEnergy Ω ΓN C f q t u z =
      (1 / 2 : ℝ) * ∫ x, ⟪damagedStress C (z x) (pointwiseStrain u x), pointwiseStrain u x⟫_ℝ
          ∂domainMeasure Ω -
        ∫ x, ⟪f t x, u x⟫_ℝ ∂domainMeasure Ω -
        ∫ x, ⟪q t x, u x⟫_ℝ ∂boundaryPieceMeasure Ω ΓN := rfl

/-- Kinetic energy `E_ki(v) = (ρ / 2) ∫_Ω ‖v‖² dx` (Section 2, Eq. `\eqref{oke}`). -/
noncomputable def kineticEnergy
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (rho : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (rho / 2 : ℝ) * ∫ x, ‖v x‖ ^ 2 ∂domainMeasure Ω

theorem kineticEnergy_def
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (rho : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    kineticEnergy Ω rho v = (rho / 2 : ℝ) * ∫ x, ‖v x‖ ^ 2 ∂domainMeasure Ω := rfl

/-- Interfacial surface energy `E_s(z) = (1/2) ∫_Ω γ_* (ε ‖∇z‖² + z² / ε) dx`
(Section 2, Eq. `\eqref{ose}`). -/
noncomputable def surfaceEnergy
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (gammaStar : EuclideanSpace ℝ (Fin d) → ℝ)
    (eps : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, gammaStar x * (eps * ‖pointwiseGrad z x‖ ^ 2 + z x ^ 2 / eps)
      ∂domainMeasure Ω

theorem surfaceEnergy_def
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (gammaStar : EuclideanSpace ℝ (Fin d) → ℝ)
    (eps : ℝ)
    (z : EuclideanSpace ℝ (Fin d) → ℝ) :
    surfaceEnergy Ω gammaStar eps z =
      (1 / 2 : ℝ) * ∫ x, gammaStar x * (eps * ‖pointwiseGrad z x‖ ^ 2 + z x ^ 2 / eps)
          ∂domainMeasure Ω := rfl

/-- Total energy `E(t, u, v, z) = E_el(t, u, z) + E_ki(v) + E_s(z)` (Section 2). -/
noncomputable def totalEnergy
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (C : FourthOrderTensor (Fin d))
    (gammaStar : EuclideanSpace ℝ (Fin d) → ℝ)
    (rho eps : ℝ)
    (f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  elasticEnergy Ω ΓN C f q t u z + kineticEnergy Ω rho v + surfaceEnergy Ω gammaStar eps z

/-- External force energy injection rate `\dot{F}(t, u, z)` (Section 2, Eq. `\eqref{oei}`):
`\dot{F}(t, u, z) = ∫_{Γ_D} ⟪\dot{g}(t), σ[u, z] ν⟫ ds - ∫_Ω ⟪\dot{f}(t), u⟫ dx
  - ∫_{Γ_N} ⟪\dot{q}(t), u⟫ ds`. -/
noncomputable def energyInjectionRate
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ΓD ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : FourthOrderTensor (Fin d))
    (fDot qDot gDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x, ⟪gDot t x,
        tractionVec (fun y ↦ damagedStress C (z y) (pointwiseStrain u y)) ν x⟫_ℝ
      ∂boundaryPieceMeasure Ω ΓD -
    ∫ x, ⟪fDot t x, u x⟫_ℝ ∂domainMeasure Ω -
    ∫ x, ⟪qDot t x, u x⟫_ℝ ∂boundaryPieceMeasure Ω ΓN

/-- Unilateral elastic energy including external potentials (Section 3, Eq. `\eqref{eeld}`):
`E^\dagger_el(t, u, z) = (1/2) ∫_Ω ⟪σ†[u, z], e[u]⟫ dx - ∫_Ω ⟪f(t), u⟫ dx - ∫_{Γ_N} ⟪q(t), u⟫ ds`.
-/
noncomputable def unilateralElasticEnergy
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (lam mu : ℝ)
    (f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, ⟪unilateralDamagedStress d lam mu (z x) (pointwiseStrain u x),
        pointwiseStrain u x⟫_ℝ ∂domainMeasure Ω -
    ∫ x, ⟪f t x, u x⟫_ℝ ∂domainMeasure Ω -
    ∫ x, ⟪q t x, u x⟫_ℝ ∂boundaryPieceMeasure Ω ΓN

theorem unilateralElasticEnergy_def
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (lam mu : ℝ)
    (f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) → ℝ) :
    unilateralElasticEnergy Ω ΓN lam mu f q t u z =
      (1 / 2 : ℝ) * ∫ x, ⟪unilateralDamagedStress d lam mu (z x) (pointwiseStrain u x),
            pointwiseStrain u x⟫_ℝ ∂domainMeasure Ω -
        ∫ x, ⟪f t x, u x⟫_ℝ ∂domainMeasure Ω -
        ∫ x, ⟪q t x, u x⟫_ℝ ∂boundaryPieceMeasure Ω ΓN := rfl

/-- Unilateral total energy `E^\dagger(t, u, v, z) = E^\dagger_el(t, u, z) + E_ki(v) + E_s(z)`
(Section 3). -/
noncomputable def unilateralTotalEnergy
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (lam mu : ℝ)
    (gammaStar : EuclideanSpace ℝ (Fin d) → ℝ)
    (rho eps : ℝ)
    (f q : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  unilateralElasticEnergy Ω ΓN lam mu f q t u z +
    kineticEnergy Ω rho v + surfaceEnergy Ω gammaStar eps z

/-- Unilateral external force energy injection rate `\dot{F}^\dagger(t, u, z)`
(Section 3, Eq. `\eqref{dFd}`). -/
noncomputable def unilateralEnergyInjectionRate
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ΓD ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam mu : ℝ)
    (fDot qDot gDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x, ⟪gDot t x,
        tractionVec (fun y ↦ unilateralDamagedStress d lam mu (z y) (pointwiseStrain u y)) ν x⟫_ℝ
      ∂boundaryPieceMeasure Ω ΓD -
    ∫ x, ⟪fDot t x, u x⟫_ℝ ∂domainMeasure Ω -
    ∫ x, ⟪qDot t x, u x⟫_ℝ ∂boundaryPieceMeasure Ω ΓN

end EnergyDefinitions

/-! ### 3. Classical DF-PFM System and Theorem 2.1 (`\label{Theorem1:a}`) -/

section Theorem1a

variable {d : ℕ}

/-- Classical smooth solution equations for the standard DF-PFM system `\eqref{DF}`
(`\eqref{DF1}`--`\eqref{DF7}`) at time `t`, together with the spatial integration-by-parts
and time-differentiation identities (`\eqref{q1}`, `\eqref{dee}`, `\eqref{ibp}`, `\eqref{dke}`,
`\eqref{dse}`) used in the formal derivation of Theorem 2.1 (`\label{Theorem1:a}`). -/
structure IsClassicalDFPFMSolution
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ΓD ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : FourthOrderTensor (Fin d))
    (gammaStar : EuclideanSpace ℝ (Fin d) → ℝ)
    (rho alpha eps : ℝ)
    (f q g fDot qDot gDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u uDot uDDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z zDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) : Prop where
  /-- Measurability of the Dirichlet boundary piece `Γ_D`. -/
  measurableSet_dirichlet : MeasurableSet ΓD
  /-- Measurability of the Neumann boundary piece `Γ_N`. -/
  measurableSet_neumann : MeasurableSet ΓN
  /-- Elastodynamic momentum balance `\eqref{DF1}`: `ρ \ddot{u} = div σ[u, z] + f` in `Ω`. -/
  momentum_eq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
    rho • uDDot t x =
      matrixDiv (fun y ↦ damagedStress C (z t y) (pointwiseStrain (u t) y)) x + f t x
  /-- Unidirectional phase-field evolution `\eqref{DF2}`:
  `α \dot{z} = (ε div(γ_* ∇z) - (γ_*/ε) z + (1 - z) W(u))_+` in `Ω`. -/
  phase_eq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
    alpha * zDot t x = posPart
      (eps * vecDiv (fun y ↦ gammaStar y • pointwiseGrad (z t) y) x -
        (gammaStar x / eps) * z t x +
        (1 - z t x) * elasticEnergyDensity C (pointwiseStrain (u t) x))
  /-- Neumann traction condition `\eqref{DF3}`: `σ[u, z] ν = q` on `Γ_N`. -/
  neumann_bc : ∀ x ∈ ΓN,
    tractionVec (fun y ↦ damagedStress C (z t y) (pointwiseStrain (u t) y)) ν x = q t x
  /-- Differentiated Dirichlet velocity condition from `\eqref{DF4}`:
  `\dot{u} = \dot{g}` on `Γ_D`. -/
  dirichlet_vel_bc : ∀ x ∈ ΓD, uDot t x = gDot t x
  /-- Homogeneous Neumann phase-field condition `\eqref{DF5}`: `∂z/∂ν = 0` on `Γ_D ∪ Γ_N`. -/
  phase_neumann_bc : ∀ x ∈ ΓD ∪ ΓN, normalDeriv (z t) ν x = 0
  /-- Differentiated elastic energy identity `\eqref{q1}` + `\eqref{dee}`. -/
  hasDerivAt_elasticEnergy :
    HasDerivAt (fun s ↦ elasticEnergy Ω ΓN C f q s (u s) (z s))
      (∫ x, ⟪damagedStress C (z t x) (pointwiseStrain (u t) x),
            pointwiseStrain (uDot t) x⟫_ℝ ∂domainMeasure Ω -
        ∫ x, (1 - z t x) * elasticEnergyDensity C (pointwiseStrain (u t) x) * zDot t x
          ∂domainMeasure Ω -
        ∫ x, (⟪fDot t x, u t x⟫_ℝ + ⟪f t x, uDot t x⟫_ℝ) ∂domainMeasure Ω -
        ∫ x, (⟪qDot t x, u t x⟫_ℝ + ⟪q t x, uDot t x⟫_ℝ) ∂boundaryPieceMeasure Ω ΓN) t
  /-- Divergence theorem for the symmetric damaged stress tensor on `Ω` with `∂Ω = Γ_D ⊔ Γ_N`. -/
  ibp_stress :
    ∫ x, ⟪damagedStress C (z t x) (pointwiseStrain (u t) x),
          pointwiseStrain (uDot t) x⟫_ℝ ∂domainMeasure Ω =
      ∫ x, ⟪tractionVec (fun y ↦ damagedStress C (z t y) (pointwiseStrain (u t) y)) ν x,
            uDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓD +
      ∫ x, ⟪tractionVec (fun y ↦ damagedStress C (z t y) (pointwiseStrain (u t) y)) ν x,
            uDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓN -
      ∫ x, ⟪matrixDiv (fun y ↦ damagedStress C (z t y) (pointwiseStrain (u t) y)) x,
            uDot t x⟫_ℝ ∂domainMeasure Ω
  /-- Differentiated kinetic energy identity `\eqref{dke}`. -/
  hasDerivAt_kineticEnergy :
    HasDerivAt (fun s ↦ kineticEnergy Ω rho (uDot s))
      (rho * ∫ x, ⟪uDDot t x, uDot t x⟫_ℝ ∂domainMeasure Ω) t
  /-- Differentiated surface energy identity `\eqref{dse}` via Green's formula for `γ_* ∇z`. -/
  hasDerivAt_surfaceEnergy :
    HasDerivAt (fun s ↦ surfaceEnergy Ω gammaStar eps (z s))
      (∫ x, gammaStar x * eps * normalDeriv (z t) ν x * zDot t x
          ∂boundaryPieceMeasure Ω (ΓD ∪ ΓN) -
        ∫ x, (eps * vecDiv (fun y ↦ gammaStar y • pointwiseGrad (z t) y) x -
              gammaStar x * (z t x / eps)) * zDot t x ∂domainMeasure Ω) t
  /-- Linearity of domain integration for the energy balance assembly. -/
  integrable_terms :
    Integrable (fun x ↦ (1 - z t x) * elasticEnergyDensity C (pointwiseStrain (u t) x) * zDot t x)
      (domainMeasure Ω) ∧
    Integrable (fun x ↦ ⟪fDot t x, u t x⟫_ℝ) (domainMeasure Ω) ∧
    Integrable (fun x ↦ ⟪f t x, uDot t x⟫_ℝ) (domainMeasure Ω) ∧
    Integrable (fun x ↦ ⟪matrixDiv (fun y ↦ damagedStress C (z t y) (pointwiseStrain (u t) y)) x,
        uDot t x⟫_ℝ) (domainMeasure Ω) ∧
    Integrable (fun x ↦ ⟪uDDot t x, uDot t x⟫_ℝ) (domainMeasure Ω) ∧
    Integrable (fun x ↦ (eps * vecDiv (fun y ↦ gammaStar y • pointwiseGrad (z t) y) x -
        gammaStar x * (z t x / eps)) * zDot t x) (domainMeasure Ω) ∧
    Integrable (fun x ↦ alpha * zDot t x ^ 2) (domainMeasure Ω)
  /-- Linearity of `Γ_N` boundary integration for the external traction power assembly. -/
  integrable_neumann_terms :
    Integrable (fun x ↦ ⟪qDot t x, u t x⟫_ℝ) (boundaryPieceMeasure Ω ΓN) ∧
    Integrable (fun x ↦ ⟪q t x, uDot t x⟫_ℝ) (boundaryPieceMeasure Ω ΓN)

/-- Intermediate stress integration-by-parts identity `\eqref{ibp}` derived from `\eqref{DF1}`,
`\eqref{DF3}`, and `\eqref{DF4}`. -/
theorem ibp_damagedStress_identity
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : FourthOrderTensor (Fin d)}
    {gammaStar : EuclideanSpace ℝ (Fin d) → ℝ}
    {rho alpha eps : ℝ}
    {f q g fDot qDot gDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u uDot uDDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z zDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ}
    (hsol : IsClassicalDFPFMSolution Ω ΓD ΓN ν C gammaStar rho alpha eps
      f q g fDot qDot gDot u uDot uDDot z zDot t) :
    ∫ x, ⟪damagedStress C (z t x) (pointwiseStrain (u t) x),
          pointwiseStrain (uDot t) x⟫_ℝ ∂domainMeasure Ω =
      ∫ x, ⟪tractionVec (fun y ↦ damagedStress C (z t y) (pointwiseStrain (u t) y)) ν x,
            gDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓD +
      ∫ x, ⟪q t x, uDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓN -
      ∫ x, ⟪rho • uDDot t x - f t x, uDot t x⟫_ℝ ∂domainMeasure Ω := by
  rw [hsol.ibp_stress]
  have hD : ∫ x, ⟪tractionVec (fun y ↦ damagedStress C (z t y) (pointwiseStrain (u t) y)) ν x,
        uDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓD =
      ∫ x, ⟪tractionVec (fun y ↦ damagedStress C (z t y) (pointwiseStrain (u t) y)) ν x,
        gDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓD := by
    refine setIntegral_congr_fun hsol.measurableSet_dirichlet fun x hx ↦ ?_
    rw [hsol.dirichlet_vel_bc x hx]
  have hN : ∫ x, ⟪tractionVec (fun y ↦ damagedStress C (z t y) (pointwiseStrain (u t) y)) ν x,
        uDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓN =
      ∫ x, ⟪q t x, uDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓN := by
    refine setIntegral_congr_fun hsol.measurableSet_neumann fun x hx ↦ ?_
    rw [hsol.neumann_bc x hx]
  have hOm : ∫ x, ⟪matrixDiv (fun y ↦ damagedStress C (z t y) (pointwiseStrain (u t) y)) x,
        uDot t x⟫_ℝ ∂domainMeasure Ω =
      ∫ x, ⟪rho • uDDot t x - f t x, uDot t x⟫_ℝ ∂domainMeasure Ω := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    have hm := hsol.momentum_eq x hx
    have hsub : matrixDiv (fun y ↦ damagedStress C (z t y) (pointwiseStrain (u t) y)) x =
        rho • uDDot t x - f t x := eq_sub_of_add_eq hm.symm
    rw [hsub]
  rw [hD, hN, hOm]

/-- **Formal energy dissipation identity I** (`\eqref{Eq:Theorem2:a}`):
for a classical solution `(u, z)` of the DF-PFM `\eqref{DF}` with `α > 0`,
`(d/dt) E(t, u(t), \dot{u}(t), z(t)) = -α ∫_Ω |\dot{z}(t)|² dx + \dot{F}(t, u(t), z(t))`. -/
theorem formal_energy_dissipation_identity_I
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : FourthOrderTensor (Fin d)}
    {gammaStar : EuclideanSpace ℝ (Fin d) → ℝ}
    {rho alpha eps : ℝ} (halpha : 0 < alpha)
    {f q g fDot qDot gDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u uDot uDDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z zDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ}
    (hsol : IsClassicalDFPFMSolution Ω ΓD ΓN ν C gammaStar rho alpha eps
      f q g fDot qDot gDot u uDot uDDot z zDot t) :
    HasDerivAt (fun s ↦ totalEnergy Ω ΓN C gammaStar rho eps f q s (u s) (uDot s) (z s))
      (-alpha * ∫ x, ‖zDot t x‖ ^ 2 ∂domainMeasure Ω +
        energyInjectionRate Ω ΓD ΓN ν C fDot qDot gDot t (u t) (z t)) t := by
  obtain ⟨hi1, hi2, hi3, hi4, hi5, hi6, hi7⟩ := hsol.integrable_terms
  obtain ⟨hn1, hn2⟩ := hsol.integrable_neumann_terms
  have hibp := ibp_damagedStress_identity hsol
  have hsurf_bc :
      ∫ x, gammaStar x * eps * normalDeriv (z t) ν x * zDot t x
        ∂boundaryPieceMeasure Ω (ΓD ∪ ΓN) = 0 := by
    have hae : (fun x ↦ gammaStar x * eps * normalDeriv (z t) ν x * zDot t x) =ᵐ[
        boundaryPieceMeasure Ω (ΓD ∪ ΓN)] fun _ ↦ (0 : ℝ) := by
      rw [Filter.EventuallyEq, boundaryPieceMeasure,
        ae_restrict_iff' (hsol.measurableSet_dirichlet.union hsol.measurableSet_neumann)]
      exact Filter.Eventually.of_forall fun x hx ↦ by
        rw [hsol.phase_neumann_bc x hx]; ring
    rw [integral_congr_ae hae, integral_zero]
  have hsplit_Om_f : ∫ x, (⟪fDot t x, u t x⟫_ℝ + ⟪f t x, uDot t x⟫_ℝ) ∂domainMeasure Ω =
      (∫ x, ⟪fDot t x, u t x⟫_ℝ ∂domainMeasure Ω) +
        ∫ x, ⟪f t x, uDot t x⟫_ℝ ∂domainMeasure Ω :=
    integral_add hi2 hi3
  have hsplit_N_q : ∫ x, (⟪qDot t x, u t x⟫_ℝ + ⟪q t x, uDot t x⟫_ℝ)
        ∂boundaryPieceMeasure Ω ΓN =
      (∫ x, ⟪qDot t x, u t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓN) +
        ∫ x, ⟪q t x, uDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓN :=
    integral_add hn1 hn2
  have hkin_rew : rho * ∫ x, ⟪uDDot t x, uDot t x⟫_ℝ ∂domainMeasure Ω =
      ∫ x, ⟪rho • uDDot t x, uDot t x⟫_ℝ ∂domainMeasure Ω := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [real_inner_smul_left]
  have hOm_cancel :
      -(∫ x, ⟪rho • uDDot t x - f t x, uDot t x⟫_ℝ ∂domainMeasure Ω) -
        (∫ x, ⟪f t x, uDot t x⟫_ℝ ∂domainMeasure Ω) +
        (∫ x, ⟪rho • uDDot t x, uDot t x⟫_ℝ ∂domainMeasure Ω) = 0 := by
    have hi_sub : Integrable (fun x ↦ ⟪rho • uDDot t x - f t x, uDot t x⟫_ℝ) (domainMeasure Ω) := by
      have : (fun x ↦ ⟪rho • uDDot t x - f t x, uDot t x⟫_ℝ) =
          fun x ↦ rho * ⟪uDDot t x, uDot t x⟫_ℝ - ⟪f t x, uDot t x⟫_ℝ := by
        ext x; rw [inner_sub_left, real_inner_smul_left]
      rw [this]; exact (hi5.const_mul rho).sub hi3
    have h1 := integral_add hi_sub hi3
    have h2 : ∀ x, ⟪rho • uDDot t x - f t x, uDot t x⟫_ℝ + ⟪f t x, uDot t x⟫_ℝ =
        ⟪rho • uDDot t x, uDot t x⟫_ℝ := fun x ↦ by
      rw [inner_sub_left]; ring
    simp_rw [h2] at h1
    linarith
  have hphase_int :
      (∫ x, (1 - z t x) * elasticEnergyDensity C (pointwiseStrain (u t) x) * zDot t x
        ∂domainMeasure Ω) +
      (∫ x, (eps * vecDiv (fun y ↦ gammaStar y • pointwiseGrad (z t) y) x -
            gammaStar x * (z t x / eps)) * zDot t x ∂domainMeasure Ω) =
      alpha * ∫ x, ‖zDot t x‖ ^ 2 ∂domainMeasure Ω := by
    rw [← integral_add hi1 hi6, ← integral_const_mul]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    have hpf := hsol.phase_eq x hx
    have hmul := unidirectional_flow_mul_eq_sq halpha hpf
    rw [Real.norm_eq_abs, sq_abs]
    have hlin : (1 - z t x) * elasticEnergyDensity C (pointwiseStrain (u t) x) * zDot t x +
        (eps * vecDiv (fun y ↦ gammaStar y • pointwiseGrad (z t) y) x -
          gammaStar x * (z t x / eps)) * zDot t x =
        zDot t x * (eps * vecDiv (fun y ↦ gammaStar y • pointwiseGrad (z t) y) x -
          (gammaStar x / eps) * z t x +
          (1 - z t x) * elasticEnergyDensity C (pointwiseStrain (u t) x)) := by ring
    rw [hlin, hmul]
  have hD_comm :
      ∫ x, ⟪tractionVec (fun y ↦ damagedStress C (z t y) (pointwiseStrain (u t) y)) ν x,
            gDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓD =
      ∫ x, ⟪gDot t x,
            tractionVec (fun y ↦ damagedStress C (z t y) (pointwiseStrain (u t) y)) ν x⟫_ℝ
          ∂boundaryPieceMeasure Ω ΓD :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
  have hsum := (hsol.hasDerivAt_elasticEnergy.add hsol.hasDerivAt_kineticEnergy).add
    hsol.hasDerivAt_surfaceEnergy
  have htot : (fun s ↦ totalEnergy Ω ΓN C gammaStar rho eps f q s (u s) (uDot s) (z s)) =
      ((fun s ↦ elasticEnergy Ω ΓN C f q s (u s) (z s)) +
        fun s ↦ kineticEnergy Ω rho (uDot s)) +
        fun s ↦ surfaceEnergy Ω gammaStar eps (z s) := rfl
  rw [htot]
  convert hsum using 1
  rw [hibp, hsurf_bc, hsplit_Om_f, hsplit_N_q, hkin_rew, energyInjectionRate, hD_comm]
  linarith

/-- Almost-everywhere formulation on `(0, T)` of Theorem 2.1 (`\eqref{Eq:Theorem2:a}`). -/
theorem formal_energy_dissipation_identity_I_ae
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : FourthOrderTensor (Fin d)}
    {gammaStar : EuclideanSpace ℝ (Fin d) → ℝ}
    {rho alpha eps T : ℝ} (halpha : 0 < alpha)
    {f q g fDot qDot gDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u uDot uDDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z zDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      IsClassicalDFPFMSolution Ω ΓD ΓN ν C gammaStar rho alpha eps
        f q g fDot qDot gDot u uDot uDDot z zDot t) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      HasDerivAt (fun s ↦ totalEnergy Ω ΓN C gammaStar rho eps f q s (u s) (uDot s) (z s))
        (-alpha * ∫ x, ‖zDot t x‖ ^ 2 ∂domainMeasure Ω +
          energyInjectionRate Ω ΓD ΓN ν C fDot qDot gDot t (u t) (z t)) t := by
  filter_upwards [hsol] with t ht
  exact formal_energy_dissipation_identity_I halpha ht

/-- Quasi-static limit (`ρ = 0`, Section 2): kinetic energy vanishes identically and the
energy dissipation identity specializes to `E_el + E_s`. -/
theorem quasistatic_energy_dissipation_identity
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {C : FourthOrderTensor (Fin d)}
    {gammaStar : EuclideanSpace ℝ (Fin d) → ℝ}
    {alpha eps : ℝ} (halpha : 0 < alpha)
    {f q g fDot qDot gDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u uDot uDDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z zDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ}
    (hsol : IsClassicalDFPFMSolution Ω ΓD ΓN ν C gammaStar 0 alpha eps
      f q g fDot qDot gDot u uDot uDDot z zDot t) :
    HasDerivAt
      (fun s ↦ elasticEnergy Ω ΓN C f q s (u s) (z s) + surfaceEnergy Ω gammaStar eps (z s))
      (-alpha * ∫ x, ‖zDot t x‖ ^ 2 ∂domainMeasure Ω +
        energyInjectionRate Ω ΓD ΓN ν C fDot qDot gDot t (u t) (z t)) t := by
  have h := formal_energy_dissipation_identity_I halpha hsol
  have htot : (fun s ↦ totalEnergy Ω ΓN C gammaStar 0 eps f q s (u s) (uDot s) (z s)) =
      fun s ↦ elasticEnergy Ω ΓN C f q s (u s) (z s) + surfaceEnergy Ω gammaStar eps (z s) := by
    ext s; simp [totalEnergy, kineticEnergy]
  rwa [htot] at h

end Theorem1a

/-! ### 4. Classical Unilateral DF-PFM System and Theorem 3.2 (`\label{Theorem1:a2}`) -/

section Theorem1a2

variable {d : ℕ}

/-- Classical smooth solution equations for the DF-PFM with unilateral contact condition
`\eqref{DFU}` (`\eqref{DFU1}`--`\eqref{DFU3}` and `\eqref{DF4}`--`\eqref{DF7}`) at time `t`,
together with the integration-by-parts and time-differentiation identities (`\eqref{q2}`,
`\eqref{dee2}`, `\eqref{ibp2}`, `\eqref{dke}`, `\eqref{dse}`) of Theorem 3.2
(`\label{Theorem1:a2}`). -/
structure IsClassicalUnilateralDFPFMSolution
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ΓD ΓN : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lam mu : ℝ)
    (gammaStar : EuclideanSpace ℝ (Fin d) → ℝ)
    (rho alpha eps : ℝ)
    (f q g fDot qDot gDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u uDot uDDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z zDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) : Prop where
  /-- Measurability of the Dirichlet boundary piece `Γ_D`. -/
  measurableSet_dirichlet : MeasurableSet ΓD
  /-- Measurability of the Neumann boundary piece `Γ_N`. -/
  measurableSet_neumann : MeasurableSet ΓN
  /-- Elastodynamic momentum balance `\eqref{DFU1}`: `ρ \ddot{u} = div σ†[u, z] + f` in `Ω`. -/
  momentum_eq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
    rho • uDDot t x =
      matrixDiv (fun y ↦ unilateralDamagedStress d lam mu (z t y) (pointwiseStrain (u t) y)) x +
        f t x
  /-- Unidirectional phase-field evolution `\eqref{DFU2}` driven by `W_+(u)`. -/
  phase_eq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
    alpha * zDot t x = posPart
      (eps * vecDiv (fun y ↦ gammaStar y • pointwiseGrad (z t) y) x -
        (gammaStar x / eps) * z t x +
        (1 - z t x) * unilateralEnergyDensity d lam mu (pointwiseStrain (u t) x))
  /-- Neumann traction condition `\eqref{DFU3}`: `σ†[u, z] ν = q` on `Γ_N`. -/
  neumann_bc : ∀ x ∈ ΓN,
    tractionVec (fun y ↦ unilateralDamagedStress d lam mu (z t y) (pointwiseStrain (u t) y)) ν x =
      q t x
  /-- Differentiated Dirichlet velocity condition `\dot{u} = \dot{g}` on `Γ_D`. -/
  dirichlet_vel_bc : ∀ x ∈ ΓD, uDot t x = gDot t x
  /-- Homogeneous Neumann phase-field condition `\eqref{DF5}`: `∂z/∂ν = 0` on `Γ_D ∪ Γ_N`. -/
  phase_neumann_bc : ∀ x ∈ ΓD ∪ ΓN, normalDeriv (z t) ν x = 0
  /-- Differentiated unilateral elastic energy identity `\eqref{q2}` + `\eqref{dee2}`. -/
  hasDerivAt_unilateralElasticEnergy :
    HasDerivAt (fun s ↦ unilateralElasticEnergy Ω ΓN lam mu f q s (u s) (z s))
      (∫ x, ⟪unilateralDamagedStress d lam mu (z t x) (pointwiseStrain (u t) x),
            pointwiseStrain (uDot t) x⟫_ℝ ∂domainMeasure Ω -
        ∫ x, (1 - z t x) * unilateralEnergyDensity d lam mu (pointwiseStrain (u t) x) * zDot t x
          ∂domainMeasure Ω -
        ∫ x, (⟪fDot t x, u t x⟫_ℝ + ⟪f t x, uDot t x⟫_ℝ) ∂domainMeasure Ω -
        ∫ x, (⟪qDot t x, u t x⟫_ℝ + ⟪q t x, uDot t x⟫_ℝ) ∂boundaryPieceMeasure Ω ΓN) t
  /-- Divergence theorem for the symmetric unilateral damaged stress tensor on `Ω`. -/
  ibp_unilateralStress :
    ∫ x, ⟪unilateralDamagedStress d lam mu (z t x) (pointwiseStrain (u t) x),
          pointwiseStrain (uDot t) x⟫_ℝ ∂domainMeasure Ω =
      ∫ x, ⟪tractionVec (fun y ↦ unilateralDamagedStress d lam mu (z t y)
            (pointwiseStrain (u t) y)) ν x, uDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓD +
      ∫ x, ⟪tractionVec (fun y ↦ unilateralDamagedStress d lam mu (z t y)
            (pointwiseStrain (u t) y)) ν x, uDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓN -
      ∫ x, ⟪matrixDiv (fun y ↦ unilateralDamagedStress d lam mu (z t y)
            (pointwiseStrain (u t) y)) x, uDot t x⟫_ℝ ∂domainMeasure Ω
  /-- Differentiated kinetic energy identity `\eqref{dke}`. -/
  hasDerivAt_kineticEnergy :
    HasDerivAt (fun s ↦ kineticEnergy Ω rho (uDot s))
      (rho * ∫ x, ⟪uDDot t x, uDot t x⟫_ℝ ∂domainMeasure Ω) t
  /-- Differentiated surface energy identity `\eqref{dse}`. -/
  hasDerivAt_surfaceEnergy :
    HasDerivAt (fun s ↦ surfaceEnergy Ω gammaStar eps (z s))
      (∫ x, gammaStar x * eps * normalDeriv (z t) ν x * zDot t x
          ∂boundaryPieceMeasure Ω (ΓD ∪ ΓN) -
        ∫ x, (eps * vecDiv (fun y ↦ gammaStar y • pointwiseGrad (z t) y) x -
              gammaStar x * (z t x / eps)) * zDot t x ∂domainMeasure Ω) t
  /-- Integrability of domain terms for the unilateral energy balance assembly. -/
  integrable_terms :
    Integrable (fun x ↦ (1 - z t x) *
        unilateralEnergyDensity d lam mu (pointwiseStrain (u t) x) * zDot t x)
      (domainMeasure Ω) ∧
    Integrable (fun x ↦ ⟪fDot t x, u t x⟫_ℝ) (domainMeasure Ω) ∧
    Integrable (fun x ↦ ⟪f t x, uDot t x⟫_ℝ) (domainMeasure Ω) ∧
    Integrable (fun x ↦ ⟪matrixDiv (fun y ↦ unilateralDamagedStress d lam mu (z t y)
        (pointwiseStrain (u t) y)) x, uDot t x⟫_ℝ) (domainMeasure Ω) ∧
    Integrable (fun x ↦ ⟪uDDot t x, uDot t x⟫_ℝ) (domainMeasure Ω) ∧
    Integrable (fun x ↦ (eps * vecDiv (fun y ↦ gammaStar y • pointwiseGrad (z t) y) x -
        gammaStar x * (z t x / eps)) * zDot t x) (domainMeasure Ω) ∧
    Integrable (fun x ↦ alpha * zDot t x ^ 2) (domainMeasure Ω)
  /-- Integrability of `Γ_N` boundary terms. -/
  integrable_neumann_terms :
    Integrable (fun x ↦ ⟪qDot t x, u t x⟫_ℝ) (boundaryPieceMeasure Ω ΓN) ∧
    Integrable (fun x ↦ ⟪q t x, uDot t x⟫_ℝ) (boundaryPieceMeasure Ω ΓN)

/-- Intermediate unilateral stress integration-by-parts identity `\eqref{ibp2}`. -/
theorem ibp_unilateralDamagedStress_identity
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam mu : ℝ}
    {gammaStar : EuclideanSpace ℝ (Fin d) → ℝ}
    {rho alpha eps : ℝ}
    {f q g fDot qDot gDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u uDot uDDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z zDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ}
    (hsol : IsClassicalUnilateralDFPFMSolution Ω ΓD ΓN ν lam mu gammaStar rho alpha eps
      f q g fDot qDot gDot u uDot uDDot z zDot t) :
    ∫ x, ⟪unilateralDamagedStress d lam mu (z t x) (pointwiseStrain (u t) x),
          pointwiseStrain (uDot t) x⟫_ℝ ∂domainMeasure Ω =
      ∫ x, ⟪tractionVec (fun y ↦ unilateralDamagedStress d lam mu (z t y)
            (pointwiseStrain (u t) y)) ν x, gDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓD +
      ∫ x, ⟪q t x, uDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓN -
      ∫ x, ⟪rho • uDDot t x - f t x, uDot t x⟫_ℝ ∂domainMeasure Ω := by
  rw [hsol.ibp_unilateralStress]
  have hD : ∫ x, ⟪tractionVec (fun y ↦ unilateralDamagedStress d lam mu (z t y)
        (pointwiseStrain (u t) y)) ν x, uDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓD =
      ∫ x, ⟪tractionVec (fun y ↦ unilateralDamagedStress d lam mu (z t y)
        (pointwiseStrain (u t) y)) ν x, gDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓD := by
    refine setIntegral_congr_fun hsol.measurableSet_dirichlet fun x hx ↦ ?_
    rw [hsol.dirichlet_vel_bc x hx]
  have hN : ∫ x, ⟪tractionVec (fun y ↦ unilateralDamagedStress d lam mu (z t y)
        (pointwiseStrain (u t) y)) ν x, uDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓN =
      ∫ x, ⟪q t x, uDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓN := by
    refine setIntegral_congr_fun hsol.measurableSet_neumann fun x hx ↦ ?_
    rw [hsol.neumann_bc x hx]
  have hOm : ∫ x, ⟪matrixDiv (fun y ↦ unilateralDamagedStress d lam mu (z t y)
        (pointwiseStrain (u t) y)) x, uDot t x⟫_ℝ ∂domainMeasure Ω =
      ∫ x, ⟪rho • uDDot t x - f t x, uDot t x⟫_ℝ ∂domainMeasure Ω := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    have hm := hsol.momentum_eq x hx
    have hsub : matrixDiv (fun y ↦ unilateralDamagedStress d lam mu (z t y)
        (pointwiseStrain (u t) y)) x = rho • uDDot t x - f t x := eq_sub_of_add_eq hm.symm
    rw [hsub]
  rw [hD, hN, hOm]

/-- **Formal energy dissipation identity II** (`\eqref{Eq:Theorem2:a2}`):
for a classical solution `(u, z)` of the DF-PFM with unilateral contact condition `\eqref{DFU}`
and `α > 0`,
`(d/dt) E^\dagger(t, u(t), \dot{u}(t), z(t))` equals
`-α ∫_Ω |\dot{z}(t)|² dx + \dot{F}^\dagger(t, u(t), z(t))`.
-/
theorem formal_energy_dissipation_identity_II
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam mu : ℝ}
    {gammaStar : EuclideanSpace ℝ (Fin d) → ℝ}
    {rho alpha eps : ℝ} (halpha : 0 < alpha)
    {f q g fDot qDot gDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u uDot uDDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z zDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ}
    (hsol : IsClassicalUnilateralDFPFMSolution Ω ΓD ΓN ν lam mu gammaStar rho alpha eps
      f q g fDot qDot gDot u uDot uDDot z zDot t) :
    HasDerivAt (fun s ↦ unilateralTotalEnergy Ω ΓN lam mu gammaStar rho eps f q s
        (u s) (uDot s) (z s))
      (-alpha * ∫ x, ‖zDot t x‖ ^ 2 ∂domainMeasure Ω +
        unilateralEnergyInjectionRate Ω ΓD ΓN ν lam mu fDot qDot gDot t (u t) (z t)) t := by
  obtain ⟨hi1, hi2, hi3, hi4, hi5, hi6, hi7⟩ := hsol.integrable_terms
  obtain ⟨hn1, hn2⟩ := hsol.integrable_neumann_terms
  have hibp := ibp_unilateralDamagedStress_identity hsol
  have hsurf_bc :
      ∫ x, gammaStar x * eps * normalDeriv (z t) ν x * zDot t x
        ∂boundaryPieceMeasure Ω (ΓD ∪ ΓN) = 0 := by
    have hae : (fun x ↦ gammaStar x * eps * normalDeriv (z t) ν x * zDot t x) =ᵐ[
        boundaryPieceMeasure Ω (ΓD ∪ ΓN)] fun _ ↦ (0 : ℝ) := by
      rw [Filter.EventuallyEq, boundaryPieceMeasure,
        ae_restrict_iff' (hsol.measurableSet_dirichlet.union hsol.measurableSet_neumann)]
      exact Filter.Eventually.of_forall fun x hx ↦ by
        rw [hsol.phase_neumann_bc x hx]; ring
    rw [integral_congr_ae hae, integral_zero]
  have hsplit_Om_f : ∫ x, (⟪fDot t x, u t x⟫_ℝ + ⟪f t x, uDot t x⟫_ℝ) ∂domainMeasure Ω =
      (∫ x, ⟪fDot t x, u t x⟫_ℝ ∂domainMeasure Ω) +
        ∫ x, ⟪f t x, uDot t x⟫_ℝ ∂domainMeasure Ω :=
    integral_add hi2 hi3
  have hsplit_N_q : ∫ x, (⟪qDot t x, u t x⟫_ℝ + ⟪q t x, uDot t x⟫_ℝ)
        ∂boundaryPieceMeasure Ω ΓN =
      (∫ x, ⟪qDot t x, u t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓN) +
        ∫ x, ⟪q t x, uDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓN :=
    integral_add hn1 hn2
  have hkin_rew : rho * ∫ x, ⟪uDDot t x, uDot t x⟫_ℝ ∂domainMeasure Ω =
      ∫ x, ⟪rho • uDDot t x, uDot t x⟫_ℝ ∂domainMeasure Ω := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [real_inner_smul_left]
  have hOm_cancel :
      -(∫ x, ⟪rho • uDDot t x - f t x, uDot t x⟫_ℝ ∂domainMeasure Ω) -
        (∫ x, ⟪f t x, uDot t x⟫_ℝ ∂domainMeasure Ω) +
        (∫ x, ⟪rho • uDDot t x, uDot t x⟫_ℝ ∂domainMeasure Ω) = 0 := by
    have hi_sub : Integrable (fun x ↦ ⟪rho • uDDot t x - f t x, uDot t x⟫_ℝ) (domainMeasure Ω) := by
      have : (fun x ↦ ⟪rho • uDDot t x - f t x, uDot t x⟫_ℝ) =
          fun x ↦ rho * ⟪uDDot t x, uDot t x⟫_ℝ - ⟪f t x, uDot t x⟫_ℝ := by
        ext x; rw [inner_sub_left, real_inner_smul_left]
      rw [this]; exact (hi5.const_mul rho).sub hi3
    have h1 := integral_add hi_sub hi3
    have h2 : ∀ x, ⟪rho • uDDot t x - f t x, uDot t x⟫_ℝ + ⟪f t x, uDot t x⟫_ℝ =
        ⟪rho • uDDot t x, uDot t x⟫_ℝ := fun x ↦ by
      rw [inner_sub_left]; ring
    simp_rw [h2] at h1
    linarith
  have hphase_int :
      (∫ x, (1 - z t x) * unilateralEnergyDensity d lam mu (pointwiseStrain (u t) x) * zDot t x
        ∂domainMeasure Ω) +
      (∫ x, (eps * vecDiv (fun y ↦ gammaStar y • pointwiseGrad (z t) y) x -
            gammaStar x * (z t x / eps)) * zDot t x ∂domainMeasure Ω) =
      alpha * ∫ x, ‖zDot t x‖ ^ 2 ∂domainMeasure Ω := by
    rw [← integral_add hi1 hi6, ← integral_const_mul]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    have hpf := hsol.phase_eq x hx
    have hmul := unidirectional_flow_mul_eq_sq halpha hpf
    rw [Real.norm_eq_abs, sq_abs]
    have hlin :
        (1 - z t x) * unilateralEnergyDensity d lam mu (pointwiseStrain (u t) x) * zDot t x +
        (eps * vecDiv (fun y ↦ gammaStar y • pointwiseGrad (z t) y) x -
          gammaStar x * (z t x / eps)) * zDot t x =
        zDot t x * (eps * vecDiv (fun y ↦ gammaStar y • pointwiseGrad (z t) y) x -
          (gammaStar x / eps) * z t x +
          (1 - z t x) * unilateralEnergyDensity d lam mu (pointwiseStrain (u t) x)) := by ring
    rw [hlin, hmul]
  have hD_comm :
      ∫ x, ⟪tractionVec (fun y ↦ unilateralDamagedStress d lam mu (z t y)
            (pointwiseStrain (u t) y)) ν x, gDot t x⟫_ℝ ∂boundaryPieceMeasure Ω ΓD =
      ∫ x, ⟪gDot t x, tractionVec (fun y ↦ unilateralDamagedStress d lam mu (z t y)
            (pointwiseStrain (u t) y)) ν x⟫_ℝ ∂boundaryPieceMeasure Ω ΓD :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
  have hsum := (hsol.hasDerivAt_unilateralElasticEnergy.add hsol.hasDerivAt_kineticEnergy).add
    hsol.hasDerivAt_surfaceEnergy
  have htot : (fun s ↦ unilateralTotalEnergy Ω ΓN lam mu gammaStar rho eps f q s
        (u s) (uDot s) (z s)) =
      ((fun s ↦ unilateralElasticEnergy Ω ΓN lam mu f q s (u s) (z s)) +
        fun s ↦ kineticEnergy Ω rho (uDot s)) +
        fun s ↦ surfaceEnergy Ω gammaStar eps (z s) := rfl
  rw [htot]
  convert hsum using 1
  rw [hibp, hsurf_bc, hsplit_Om_f, hsplit_N_q, hkin_rew, unilateralEnergyInjectionRate, hD_comm]
  linarith

/-- Almost-everywhere formulation on `(0, T)` of Theorem 3.2 (`\eqref{Eq:Theorem2:a2}`). -/
theorem formal_energy_dissipation_identity_II_ae
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {lam mu : ℝ}
    {gammaStar : EuclideanSpace ℝ (Fin d) → ℝ}
    {rho alpha eps T : ℝ} (halpha : 0 < alpha)
    {f q g fDot qDot gDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u uDot uDDot : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {z zDot : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      IsClassicalUnilateralDFPFMSolution Ω ΓD ΓN ν lam mu gammaStar rho alpha eps
        f q g fDot qDot gDot u uDot uDDot z zDot t) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      HasDerivAt (fun s ↦ unilateralTotalEnergy Ω ΓN lam mu gammaStar rho eps f q s
          (u s) (uDot s) (z s))
        (-alpha * ∫ x, ‖zDot t x‖ ^ 2 ∂domainMeasure Ω +
          unilateralEnergyInjectionRate Ω ΓD ΓN ν lam mu fDot qDot gDot t (u t) (z t)) t := by
  filter_upwards [hsol] with t ht
  exact formal_energy_dissipation_identity_II halpha ht

end Theorem1a2

end Papers.arxiv_2506_14788
