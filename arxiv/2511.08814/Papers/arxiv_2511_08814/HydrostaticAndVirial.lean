module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven D Miller, "Kinetic Theory and the
   Mechanics of Isothermal Gas Spheres: Derivation of the Classical Emden--Chandrasekhar
   Equation via the Vlasov--Poisson Formalism", arXiv:2511.08814 (v1),
   https://arxiv.org/abs/2511.08814v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08814.Defs
public import PaperLib.Analysis.KineticTransport.NewtonianPotential

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Hydrostatic Equilibrium, Energy Decomposition, and the Scalar Virial Theorem

Formalizes Sections 4 and 5.1--5.2 of `arXiv:2511.08814v1` (`ISOTHERMALFINAL.tex`) under
standard Lean axioms:

1. **Section 4 (Theorem 4.1)**: Explicit Gaussian evaluation of the Maxwell--Boltzmann mass
   density `ρ` and scalar pressure `P`, recovery of the ideal gas law `P = (k_B T / m) ρ`,
   and hydrostatic equilibrium `∇ P + ρ ∇ Φ = 0`.
2. **Section 5.1 (Lemma 5.1)**: Local internal energy density `E(x) = (3/2) k_B T ρ(x) / m`,
   total energy decomposition `E_tot = ∫ E(x) + (1/2) ∫ ρ(x) Φ(x)`, ideal gas law, and
   hydrostatic balance.
3. **Section 5.2 (Lemma 5.2)**: Step-by-step derivation of the scalar virial theorem
   `2 ⟨K⟩ + U = 0` on `ℝ^3` for stationary Vlasov solutions with self-consistent Newtonian
   potential `Φ = 4 π G newtonianPotential 3 ρ`, including the pointwise second-derivative
   identity, corrected integral signs (`1 - 3/2 = -1/2`), a Newtonian gauge-shift
   counterexample, and a non-vacuity witness for the stationary virial identities.
-/

open Filter MeasureTheory Real Set Topology

namespace Papers.arxiv_2511_08814

public section

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Section 4: Hydrostatic Equilibrium from the Maxwell--Boltzmann Distribution -/

private lemma maxwellBoltzmann_factor (A β m : ℝ) (Φ : E3 → ℝ) (x p : E3) :
    maxwellBoltzmann A β m Φ x p =
      (A * Real.exp (-β * m * Φ x)) * Real.exp (-(β / (2 * m)) * ‖p‖ ^ 2) := by
  by_cases hm : m = 0
  · subst hm; simp [maxwellBoltzmann_apply, singleParticleEnergy_apply, Real.exp_zero]
  · rw [maxwellBoltzmann_apply, singleParticleEnergy_apply,
      show -β * (‖p‖ ^ 2 / (2 * m) + m * Φ x) =
        (-β * m * Φ x) + (-(β / (2 * m)) * ‖p‖ ^ 2) by field_simp [hm]; ring,
      Real.exp_add]
    ring

/-- Spatial mass density of the Maxwell--Boltzmann distribution (`ISOTHERMALFINAL.tex:1208`,
eq. (4.7)). -/
theorem maxwellBoltzmann_massDensity_eq {A β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    spatialMassDensity m (maxwellBoltzmann A β m Φ) x =
      m * A * (2 * Real.pi * m / β) ^ ((3 : ℝ) / 2) * Real.exp (-β * m * Φ x) := by
  have ha : 0 < β / (2 * m) := div_pos hβ (by positivity)
  rw [spatialMassDensity_apply]
  simp_rw [maxwellBoltzmann_factor A β m Φ x]
  have hrew : (fun p : E3 ↦
      m * (A * Real.exp (-β * m * Φ x) * Real.exp (-(β / (2 * m)) * ‖p‖ ^ 2))) =
      fun p : E3 ↦ (m * A * Real.exp (-β * m * Φ x)) *
        Real.exp (-(β / (2 * m)) * ‖p‖ ^ 2) := by ext p; ring
  rw [hrew, integral_const_mul, integral_exp_neg_mul_norm_sq_R3 ha]
  have hpow : (Real.pi / (β / (2 * m))) ^ ((3 : ℝ) / 2) =
      (2 * Real.pi * m / β) ^ ((3 : ℝ) / 2) := by congr 1; field_simp [hβ.ne', hm.ne']
  rw [hpow]; ring

/-- Scalar pressure of the Maxwell--Boltzmann distribution (`ISOTHERMALFINAL.tex:1230`,
eq. (4.11)). -/
theorem maxwellBoltzmann_scalarPressure_eq {A β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    scalarPressure m (maxwellBoltzmann A β m Φ) x =
      (A / β) * (2 * Real.pi * m / β) ^ ((3 : ℝ) / 2) * Real.exp (-β * m * Φ x) := by
  have ha : 0 < β / (2 * m) := div_pos hβ (by positivity)
  rw [scalarPressure_apply]
  simp_rw [maxwellBoltzmann_factor A β m Φ x]
  have hrew : (fun p : E3 ↦
      (‖p‖ ^ 2 / m) * (A * Real.exp (-β * m * Φ x) * Real.exp (-(β / (2 * m)) * ‖p‖ ^ 2))) =
      fun p : E3 ↦ (A * Real.exp (-β * m * Φ x) / m) *
        (‖p‖ ^ 2 * Real.exp (-(β / (2 * m)) * ‖p‖ ^ 2)) := by ext p; ring
  rw [hrew, integral_const_mul, integral_norm_sq_mul_exp_neg_mul_norm_sq_R3 ha]
  have hpow : (Real.pi / (β / (2 * m))) ^ ((3 : ℝ) / 2) =
      (2 * Real.pi * m / β) ^ ((3 : ℝ) / 2) := by congr 1; field_simp [hβ.ne', hm.ne']
  rw [hpow]; field_simp [hβ.ne', hm.ne']

/-- Isothermal ideal gas equation of state `P(x) = (k_B T / m) ρ(x)`
(`ISOTHERMALFINAL.tex:1235`, eq. (4.12)). -/
theorem maxwellBoltzmann_idealGasLaw {A β kB T m : ℝ} (hkB : 0 < kB) (hT : 0 < T)
    (hm : 0 < m) (hβ : β = 1 / (kB * T))
    (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    scalarPressure m (maxwellBoltzmann A β m Φ) x =
      (kB * T / m) * spatialMassDensity m (maxwellBoltzmann A β m Φ) x := by
  have hβpos : 0 < β := by rw [hβ]; positivity
  rw [maxwellBoltzmann_scalarPressure_eq hβpos hm Φ x,
    maxwellBoltzmann_massDensity_eq hβpos hm Φ x, hβ]
  field_simp [hkB.ne', hT.ne', hm.ne']

private lemma hasGradientAt_maxwellBoltzmann_massDensity {A β m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    {Φ : E3 → ℝ} {x : E3} (hΦ : DifferentiableAt ℝ Φ x) :
    HasGradientAt (spatialMassDensity m (maxwellBoltzmann A β m Φ))
      ((-β * m * spatialMassDensity m (maxwellBoltzmann A β m Φ) x) • gradient Φ x) x := by
  let C : ℝ := m * A * (2 * Real.pi * m / β) ^ ((3 : ℝ) / 2)
  have hρ_eq : spatialMassDensity m (maxwellBoltzmann A β m Φ) =
      fun y ↦ C * Real.exp (-β * m * Φ y) :=
    funext fun y ↦ maxwellBoltzmann_massDensity_eq hβ hm Φ y
  have hlin : HasDerivAt (fun t : ℝ ↦ C * Real.exp (-β * m * t))
      (-β * m * (C * Real.exp (-β * m * Φ x))) (Φ x) := by
    have hmul : HasDerivAt (fun t : ℝ ↦ -β * m * t) (-β * m) (Φ x) := by
      simpa using (hasDerivAt_id (Φ x)).const_mul (-β * m)
    convert hmul.exp.const_mul C using 1; ring
  have hg := hlin.comp_hasGradientAt hΦ.hasGradientAt
  rw [show (fun t : ℝ ↦ C * Real.exp (-β * m * t)) ∘ Φ =
      spatialMassDensity m (maxwellBoltzmann A β m Φ) from hρ_eq.symm,
    ← maxwellBoltzmann_massDensity_eq (A := A) hβ hm Φ x] at hg
  exact hg

/-- **Theorem 4.1 (Hydrostatic equilibrium from the Maxwell--Boltzmann distribution)**:
for a Maxwell--Boltzmann gas at uniform temperature `T` with `β = 1 / (k_B T)`, `ρ` and `P`
satisfy `∇ P(x) + ρ(x) ∇ Φ(x) = 0` wherever `Φ` is differentiable (`ISOTHERMALFINAL.tex:1174-1245`,
eq. (4.3)). -/
theorem hydrostaticEquilibrium_of_maxwellBoltzmann {A β kB T m : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m) (hβ : β = 1 / (kB * T))
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hΦ : DifferentiableAt ℝ Φ x) :
    let ρ := spatialMassDensity m (maxwellBoltzmann A β m Φ)
    let P := scalarPressure m (maxwellBoltzmann A β m Φ)
    gradient P x + ρ x • gradient Φ x = 0 := by
  intro ρ P
  have hβpos : 0 < β := by rw [hβ]; positivity
  have hP_eq : P = (kB * T / m) • ρ :=
    funext fun y ↦ maxwellBoltzmann_idealGasLaw hkB hT hm hβ Φ y
  have hgrad_ρ := (hasGradientAt_maxwellBoltzmann_massDensity (A := A) hβpos hm hΦ).gradient
  have hgrad_P : gradient P x = (kB * T / m) • gradient ρ x := by
    rw [hP_eq, TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial]
  rw [hgrad_P, hgrad_ρ, smul_smul]
  have hcoef : (kB * T / m) * (-β * m * ρ x) = -ρ x := by
    rw [hβ]; field_simp [hkB.ne', hT.ne', hm.ne']
  change ((kB * T / m) * (-β * m * ρ x)) • gradient Φ x + ρ x • gradient Φ x = 0
  rw [hcoef, neg_smul, neg_add_cancel]

/-! ### Section 5.1: Maxwell--Boltzmann Distribution and Energy Decomposition -/

/-- For any distribution `F`, local internal energy density satisfies `E(x) = (3/2) P(x)`. -/
theorem internalEnergyDensity_eq_three_halves_scalarPressure (m : ℝ)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    internalEnergyDensity m F x = (3 / 2 : ℝ) * scalarPressure m F x := by
  rw [internalEnergyDensity_apply, scalarPressure_apply, ← mul_assoc,
    show (3 / 2 : ℝ) * (1 / 3 : ℝ) = 1 / 2 by norm_num, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only; ring

/-- Local internal energy density of a Maxwell--Boltzmann gas
(`ISOTHERMALFINAL.tex:1346`, eq. (5.16)). -/
theorem maxwellBoltzmann_internalEnergyDensity_eq {A β kB T m : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m) (hβ : β = 1 / (kB * T))
    (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    internalEnergyDensity m (maxwellBoltzmann A β m Φ) x =
      (3 / 2 : ℝ) * kB * T * (spatialMassDensity m (maxwellBoltzmann A β m Φ) x / m) := by
  rw [internalEnergyDensity_eq_three_halves_scalarPressure,
    maxwellBoltzmann_idealGasLaw hkB hT hm hβ Φ x]; ring

/-- General astrophysical decomposition of total energy into integrated internal energy density
and gravitational potential energy (`ISOTHERMALFINAL.tex:1318`, eq. (5.10)). -/
theorem totalEnergy_eq_internal_add_potential (m : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hInt : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (‖z.2‖ ^ 2 / (2 * m)) * F z.1 z.2)
      (Ω ×ˢ Set.univ) volume) :
    meanKineticEnergy m Ω F + gravitationalPotentialEnergy Ω (spatialMassDensity m F) Φ =
      (∫ x in Ω, internalEnergyDensity m F x) +
        (1 / 2 : ℝ) * ∫ x in Ω, spatialMassDensity m F x * Φ x := by
  rw [Measure.volume_eq_prod] at hInt
  rw [meanKineticEnergy_def, Measure.volume_eq_prod, setIntegral_prod _ hInt,
    gravitationalPotentialEnergy_def]
  simp_rw [Measure.restrict_univ, internalEnergyDensity_apply]

/-- **Lemma 5.1 (Energy decomposition part)**: total energy decomposition for a
Maxwell--Boltzmann distribution on `Ω` (`ISOTHERMALFINAL.tex:1344`, eq. (5.14)). -/
theorem maxwellBoltzmann_totalEnergy_eq_internal_add_potential {A β m : ℝ}
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hInt : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (‖z.2‖ ^ 2 / (2 * m)) * maxwellBoltzmann A β m Φ z.1 z.2)
      (Ω ×ˢ Set.univ) volume) :
    meanKineticEnergy m Ω (maxwellBoltzmann A β m Φ) +
        gravitationalPotentialEnergy Ω (spatialMassDensity m (maxwellBoltzmann A β m Φ)) Φ =
      (∫ x in Ω, internalEnergyDensity m (maxwellBoltzmann A β m Φ) x) +
        (1 / 2 : ℝ) * ∫ x in Ω, spatialMassDensity m (maxwellBoltzmann A β m Φ) x * Φ x :=
  totalEnergy_eq_internal_add_potential m Ω (maxwellBoltzmann A β m Φ) Φ hInt

/-- **Lemma 5.1 (Maxwell--Boltzmann Distribution and Energy Decomposition)**: bundles
`E(x) = (3/2) k_B T ρ(x) / m`, total energy decomposition, `P = (k_B T / m) ρ`, and
hydrostatic balance `∇ P + ρ ∇ Φ = 0` (`ISOTHERMALFINAL.tex:1332-1407`). -/
theorem maxwellBoltzmann_energyDecomposition_and_hydrostatic {A β kB T m : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m) (hβ : β = 1 / (kB * T))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΦ : Differentiable ℝ Φ)
    (hInt : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (‖z.2‖ ^ 2 / (2 * m)) * maxwellBoltzmann A β m Φ z.1 z.2)
      (Ω ×ˢ Set.univ) volume) :
    let F := maxwellBoltzmann A β m Φ
    let ρ := spatialMassDensity m F
    let P := scalarPressure m F
    (∀ x, internalEnergyDensity m F x = (3 / 2 : ℝ) * kB * T * (ρ x / m)) ∧
      (meanKineticEnergy m Ω F + gravitationalPotentialEnergy Ω ρ Φ =
        (∫ x in Ω, internalEnergyDensity m F x) + (1 / 2 : ℝ) * ∫ x in Ω, ρ x * Φ x) ∧
      (∀ x, P x = (kB * T / m) * ρ x) ∧
      (∀ x, gradient P x + ρ x • gradient Φ x = 0) :=
  ⟨fun x ↦ maxwellBoltzmann_internalEnergyDensity_eq hkB hT hm hβ Φ x,
   maxwellBoltzmann_totalEnergy_eq_internal_add_potential Ω Φ hInt,
   fun x ↦ maxwellBoltzmann_idealGasLaw hkB hT hm hβ Φ x,
   fun x ↦ hydrostaticEquilibrium_of_maxwellBoltzmann hkB hT hm hβ (hΦ x)⟩

/-! ### Section 5.2: Scalar Virial Theorem -/

private lemma norm_sq_E3 (p : E3) : ‖p‖ ^ 2 = ∑ j : Fin 3, (p.ofLp j) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma abs_ofLp_le_norm (v : E3) (j : Fin 3) : |v.ofLp j| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j

private lemma measurable_ofLp (j : Fin 3) : Measurable (fun v : E3 ↦ v.ofLp j) :=
  (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable

private lemma measurable_inner_E3 {α : Type*} [MeasurableSpace α]
    {f g : α → E3} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ inner ℝ (f x) (g x)) :=
  continuous_inner.measurable.comp (hf.prodMk hg)

private lemma inner_basisFun (v : E3) (j : Fin 3) :
    inner ℝ v (EuclideanSpace.basisFun (Fin 3) ℝ j) = v.ofLp j :=
  (real_inner_comm _ _).trans ((EuclideanSpace.basisFun (Fin 3) ℝ).repr_apply_apply v j).symm

private lemma fderiv_basisFun_eq_ofLp_gradient (g : E3 → ℝ) (x : E3) (j : Fin 3) :
    fderiv ℝ g x (EuclideanSpace.basisFun (Fin 3) ℝ j) = (gradient g x).ofLp j := by
  rw [← inner_gradient_left, inner_basisFun]

private lemma inner_E3_eq_sum (u v : E3) :
    inner ℝ u v = ∑ j : Fin 3, u.ofLp j * v.ofLp j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp only [star_trivial, mul_comm]

private lemma hasFDerivAt_inner_const_mul (u : E3) (c : ℝ) (x : E3) :
    HasFDerivAt (fun y : E3 ↦ inner ℝ y u * c) (c • innerSL ℝ u) x := by
  rw [show (fun y : E3 ↦ inner ℝ y u * c) = fun y ↦ c * (innerSL ℝ u y) from
    funext fun y ↦ by rw [innerSL_apply_apply, real_inner_comm, mul_comm]]
  exact (innerSL ℝ u).hasFDerivAt.const_mul c

private lemma fderiv_inner_const_mul_apply (u w : E3) (c : ℝ) (x : E3) :
    fderiv ℝ (fun y : E3 ↦ inner ℝ y u * c) x w = inner ℝ u w * c := by
  rw [(hasFDerivAt_inner_const_mul u c x).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, mul_comm]

private lemma integral_inner_const_mul_fderiv_eq_neg (u : E3) (c : ℝ) (j : Fin 3)
    {g : E3 → ℝ} (hg_diff : Differentiable ℝ g)
    (hg_int : Integrable (fun x : E3 ↦ u.ofLp j * c * g x) volume)
    (hfg_int : Integrable (fun x : E3 ↦ inner ℝ x u * c * g x) volume)
    (hfg'_int : Integrable (fun x : E3 ↦
      inner ℝ x u * c * fderiv ℝ g x (EuclideanSpace.basisFun (Fin 3) ℝ j)) volume) :
    ∫ x : E3, inner ℝ x u * c * fderiv ℝ g x (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      -∫ x : E3, u.ofLp j * c * g x := by
  have hf'g : Integrable (fun x : E3 ↦ fderiv ℝ (fun y : E3 ↦ inner ℝ y u * c) x
      (EuclideanSpace.basisFun (Fin 3) ℝ j) * g x) volume :=
    hg_int.congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [fderiv_inner_const_mul_apply, inner_basisFun])
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun y : E3 ↦ inner ℝ y u * c) (g := g)
    (v := EuclideanSpace.basisFun (Fin 3) ℝ j) hf'g hfg'_int hfg_int
    (fun x _ ↦ (hasFDerivAt_inner_const_mul u c x).differentiableAt) (fun x _ ↦ hg_diff x)]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [fderiv_inner_const_mul_apply, inner_basisFun]

private lemma continuous_gradient_x_uncurry {f : E3 → E3 → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (fun z : E3 × E3 ↦ gradient (fun y ↦ f y z.2) z.1) := by
  have hfd : ∀ z : E3 × E3, fderiv ℝ (fun y ↦ f y z.2) z.1 =
      (fderiv ℝ (Function.uncurry f) z).comp (ContinuousLinearMap.inl ℝ E3 E3) := fun ⟨x, p⟩ ↦ by
    have hprod : HasFDerivAt (fun y : E3 ↦ (y, p)) (ContinuousLinearMap.inl ℝ E3 E3) x :=
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) p x)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    exact ((hf.differentiable one_ne_zero (x, p)).hasFDerivAt.comp x hprod).fderiv
  rw [show (fun z : E3 × E3 ↦ gradient (fun y ↦ f y z.2) z.1) =
      fun z ↦ (InnerProductSpace.toDual ℝ E3).symm
        ((fderiv ℝ (Function.uncurry f) z).comp (ContinuousLinearMap.inl ℝ E3 E3)) from
    funext fun z ↦ by simp [gradient, hfd z]]
  exact (InnerProductSpace.toDual ℝ E3).symm.continuous.comp
    (((ContinuousLinearMap.compL ℝ E3 (E3 × E3) ℝ).flip
      (ContinuousLinearMap.inl ℝ E3 E3)).continuous.comp (hf.continuous_fderiv one_ne_zero))

private lemma continuous_gradient_p_uncurry {f : E3 → E3 → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (fun z : E3 × E3 ↦ gradient (fun q ↦ f z.1 q) z.2) := by
  have hfd : ∀ z : E3 × E3, fderiv ℝ (fun q ↦ f z.1 q) z.2 =
      (fderiv ℝ (Function.uncurry f) z).comp (ContinuousLinearMap.inr ℝ E3 E3) := fun ⟨x, p⟩ ↦ by
    have hprod : HasFDerivAt (fun q : E3 ↦ (x, q)) (ContinuousLinearMap.inr ℝ E3 E3) p :=
      ((hasFDerivAt_const (𝕜 := ℝ) x p).prodMk (hasFDerivAt_id (𝕜 := ℝ) p)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    exact ((hf.differentiable one_ne_zero (x, p)).hasFDerivAt.comp p hprod).fderiv
  rw [show (fun z : E3 × E3 ↦ gradient (fun q ↦ f z.1 q) z.2) =
      fun z ↦ (InnerProductSpace.toDual ℝ E3).symm
        ((fderiv ℝ (Function.uncurry f) z).comp (ContinuousLinearMap.inr ℝ E3 E3)) from
    funext fun z ↦ by simp [gradient, hfd z]]
  exact (InnerProductSpace.toDual ℝ E3).symm.continuous.comp
    (((ContinuousLinearMap.compL ℝ E3 (E3 × E3) ℝ).flip
      (ContinuousLinearMap.inr ℝ E3 E3)).continuous.comp (hf.continuous_fderiv one_ne_zero))

private lemma gradient_four_pi_G_newtonianPotential (G : ℝ) {ρ : E3 → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hρ_int : Integrable ρ) {M_inf L : ℝ}
    (hM : ∀ y, |ρ y| ≤ M_inf) (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L) :
    gradient (fun x ↦ 4 * Real.pi * G * KineticTransport.newtonianPotential 3 ρ x) =
      fun x ↦ (4 * Real.pi * G) • KineticTransport.newtonianField 3 ρ x := by
  ext1 x
  change gradient ((4 * Real.pi * G) • KineticTransport.newtonianPotential 3 ρ) x = _
  rw [TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
    KineticTransport.gradient_newtonianPotential_eq_of_integrable (by decide) hρ hρ_int hM hL]

/-- **Step 1 of Lemma 5.2 (spatial advection term `B`)**: integration by parts in `x` yields
`∫ (x · p) ((p/m) · ∇_x f) d^3x d^3p = -2 ⟨K⟩` (`ISOTHERMALFINAL.tex:1445-1461`,
eqs. (5.26)--(5.31)). -/
theorem virial_advection_term_eq {m : ℝ} (hm : m ≠ 0)
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_c1 : ContDiff ℝ 1 (Function.uncurry f))
    (hf_kin : Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      (‖z.2‖ ^ 2 / (2 * m)) * f z.1 z.2))
    (hf_mom : Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.1‖ * ‖z.2‖ ^ 2 * |f z.1 z.2|))
    (hf_grad : Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.1‖ * ‖z.2‖ ^ 2 * ‖gradient (fun y ↦ f y z.2) z.1‖)) :
    ∫ z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      inner ℝ z.1 z.2 * inner ℝ ((1 / m) • z.2) (gradient (fun y ↦ f y z.2) z.1) =
      -2 * meanKineticEnergy m Set.univ f := by
  have hf_m : Measurable (fun z : E3 × E3 ↦ f z.1 z.2) := hf_c1.continuous.measurable
  have hgx_m : Measurable (fun z : E3 × E3 ↦ gradient (fun y ↦ f y z.2) z.1) :=
    (continuous_gradient_x_uncurry hf_c1).measurable
  have h_inn_m : Measurable (fun z : E3 × E3 ↦ inner ℝ z.1 z.2) :=
    measurable_inner_E3 measurable_fst measurable_snd
  have hf_norm_kin : Integrable (fun z : E3 × E3 ↦ ‖z.2‖ ^ 2 * f z.1 z.2) volume :=
    (hf_kin.const_mul (2 * m)).congr (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; field_simp [hm])
  have h_sq_j (j : Fin 3) : Integrable (fun z : E3 × E3 ↦ (z.2.ofLp j) ^ 2 * f z.1 z.2) volume := by
    refine hf_norm_kin.norm.mono'
      ((((measurable_ofLp j).comp measurable_snd).pow_const 2).mul hf_m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sq_nonneg (z.2.ofLp j)), abs_of_nonneg (sq_nonneg ‖z.2‖)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_ofLp_le_norm z.2 j) 2
  have h_mom_j (j : Fin 3) :
      Integrable (fun z : E3 × E3 ↦ inner ℝ z.1 z.2 * z.2.ofLp j * f z.1 z.2) volume := by
    refine hf_mom.mono' ((h_inn_m.mul ((measurable_ofLp j).comp measurable_snd)).mul
      hf_m).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      show ‖z.1‖ * ‖z.2‖ ^ 2 * |f z.1 z.2| = ‖z.1‖ * ‖z.2‖ * ‖z.2‖ * |f z.1 z.2| by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (abs_real_inner_le_norm z.1 z.2)
      (abs_ofLp_le_norm z.2 j) (abs_nonneg _) (by positivity)) (abs_nonneg _)
  have h_adv_j (j : Fin 3) : Integrable (fun z : E3 × E3 ↦ inner ℝ z.1 z.2 * z.2.ofLp j *
      fderiv ℝ (fun y ↦ f y z.2) z.1 (EuclideanSpace.basisFun (Fin 3) ℝ j)) volume := by
    refine hf_grad.mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · simp_rw [fderiv_basisFun_eq_ofLp_gradient]
      exact ((h_inn_m.mul ((measurable_ofLp j).comp measurable_snd)).mul
        ((measurable_ofLp j).comp hgx_m)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, fderiv_basisFun_eq_ofLp_gradient,
        show ‖z.1‖ * ‖z.2‖ ^ 2 * ‖gradient (fun y ↦ f y z.2) z.1‖ =
          ‖z.1‖ * ‖z.2‖ * ‖z.2‖ * ‖gradient (fun y ↦ f y z.2) z.1‖ by ring]
      exact mul_le_mul (mul_le_mul (abs_real_inner_le_norm z.1 z.2) (abs_ofLp_le_norm z.2 j)
        (abs_nonneg _) (by positivity)) (abs_ofLp_le_norm _ j) (abs_nonneg _) (by positivity)
  have hibp_j (j : Fin 3) : ∫ z : E3 × E3, inner ℝ z.1 z.2 * z.2.ofLp j *
      fderiv ℝ (fun y ↦ f y z.2) z.1 (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      -∫ z : E3 × E3, (z.2.ofLp j) ^ 2 * f z.1 z.2 := by
    rw [Measure.volume_eq_prod, integral_prod_symm _ (h_adv_j j),
      integral_prod_symm _ (h_sq_j j), ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [(h_sq_j j).prod_left_ae, (h_adv_j j).prod_left_ae,
      (h_mom_j j).prod_left_ae] with p hsq_p hadv_p hmom_p
    have hdiff : Differentiable ℝ (fun y ↦ f y p) :=
      (hf_c1.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
    rw [integral_inner_const_mul_fderiv_eq_neg p (p.ofLp j) j hdiff
      (hsq_p.congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)) hmom_p hadv_p]
    simp_rw [sq]
  have h_decomp : (fun z : E3 × E3 ↦
      inner ℝ z.1 z.2 * inner ℝ ((1 / m) • z.2) (gradient (fun y ↦ f y z.2) z.1)) =
      fun z ↦ ∑ j : Fin 3, (1 / m) * (inner ℝ z.1 z.2 * z.2.ofLp j *
        fderiv ℝ (fun y ↦ f y z.2) z.1 (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
    ext z; rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_E3_eq_sum z.2,
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [fderiv_basisFun_eq_ofLp_gradient]; ring
  rw [h_decomp, integral_finsetSum Finset.univ (fun j _ ↦ (h_adv_j j).const_mul (1 / m))]
  simp_rw [integral_const_mul, hibp_j]
  have hpull : (∑ j : Fin 3, (1 / m) * -∫ z : E3 × E3, (z.2.ofLp j) ^ 2 * f z.1 z.2) =
      -(1 / m) * ∑ j : Fin 3, ∫ z : E3 × E3, (z.2.ofLp j) ^ 2 * f z.1 z.2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpull, ← integral_finsetSum Finset.univ (fun j _ ↦ h_sq_j j),
    show ∫ z : E3 × E3, ∑ j : Fin 3, (z.2.ofLp j) ^ 2 * f z.1 z.2 =
      ∫ z : E3 × E3, ‖z.2‖ ^ 2 * f z.1 z.2 from integral_congr_ae (Filter.Eventually.of_forall
        fun z ↦ by dsimp only; rw [← Finset.sum_mul, norm_sq_E3]),
    meanKineticEnergy_def, Measure.restrict_congr_set
      (by simp [univ_prod_univ] : (Set.univ ×ˢ Set.univ : Set (E3 × E3)) =ᵐ[volume] Set.univ),
    Measure.restrict_univ, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by dsimp only; field_simp [hm])

/-- **Step 2 of Lemma 5.2 (force term `C`)**: integration by parts in `p` yields
`- ∫ (x · p) ((m ∇ Φ) · ∇_p f) d^3x d^3p = ∫ ρ(x) (x · ∇ Φ(x)) d^3x`
(`ISOTHERMALFINAL.tex:1463-1483`, eqs. (5.32)--(5.37)). -/
theorem virial_force_term_eq (m : ℝ)
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_c1 : ContDiff ℝ 1 (Function.uncurry f))
    (hf_p_mom : Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.1‖ * ‖z.2‖ * ‖gradient Φ z.1‖ * |f z.1 z.2|))
    (hf_x_gradΦ : Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.1‖ * ‖gradient Φ z.1‖ * |f z.1 z.2|))
    (hf_force : Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.1‖ * ‖z.2‖ * ‖gradient Φ z.1‖ * ‖gradient (fun q ↦ f z.1 q) z.2‖)) :
    -∫ z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      inner ℝ z.1 z.2 * inner ℝ (m • gradient Φ z.1) (gradient (fun q ↦ f z.1 q) z.2) =
      ∫ x : EuclideanSpace ℝ (Fin 3), spatialMassDensity m f x * inner ℝ x (gradient Φ x) := by
  have hf_m : Measurable (fun z : E3 × E3 ↦ f z.1 z.2) := hf_c1.continuous.measurable
  have hgp_m : Measurable (fun z : E3 × E3 ↦ gradient (fun q ↦ f z.1 q) z.2) :=
    (continuous_gradient_p_uncurry hf_c1).measurable
  have hgradΦ_m : Measurable (gradient Φ) := TauCeti.measurable_gradient Φ
  have h_inn_m : Measurable (fun z : E3 × E3 ↦ inner ℝ z.1 z.2) :=
    measurable_inner_E3 measurable_fst measurable_snd
  have h_x_gradΦ_j (j : Fin 3) : Integrable (fun z : E3 × E3 ↦
      z.1.ofLp j * (gradient Φ z.1).ofLp j * f z.1 z.2) volume := by
    refine hf_x_gradΦ.mono' ((((measurable_ofLp j).comp measurable_fst).mul
      ((measurable_ofLp j).comp (hgradΦ_m.comp measurable_fst))).mul
      hf_m).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (abs_ofLp_le_norm z.1 j)
      (abs_ofLp_le_norm _ j) (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  have h_pmom_j (j : Fin 3) : Integrable (fun z : E3 × E3 ↦
      inner ℝ z.1 z.2 * (gradient Φ z.1).ofLp j * f z.1 z.2) volume := by
    refine hf_p_mom.mono' ((h_inn_m.mul ((measurable_ofLp j).comp
      (hgradΦ_m.comp measurable_fst))).mul hf_m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (abs_real_inner_le_norm z.1 z.2)
      (abs_ofLp_le_norm _ j) (abs_nonneg _) (by positivity)) (abs_nonneg _)
  have h_force_j (j : Fin 3) : Integrable (fun z : E3 × E3 ↦
      inner ℝ z.1 z.2 * (gradient Φ z.1).ofLp j *
        fderiv ℝ (fun q ↦ f z.1 q) z.2 (EuclideanSpace.basisFun (Fin 3) ℝ j)) volume := by
    refine hf_force.mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · simp_rw [fderiv_basisFun_eq_ofLp_gradient]
      exact ((h_inn_m.mul ((measurable_ofLp j).comp (hgradΦ_m.comp measurable_fst))).mul
        ((measurable_ofLp j).comp hgp_m)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, fderiv_basisFun_eq_ofLp_gradient]
      exact mul_le_mul (mul_le_mul (abs_real_inner_le_norm z.1 z.2) (abs_ofLp_le_norm _ j)
        (abs_nonneg _) (by positivity)) (abs_ofLp_le_norm _ j) (abs_nonneg _) (by positivity)
  have hibp_j (j : Fin 3) : ∫ z : E3 × E3, inner ℝ z.1 z.2 * (gradient Φ z.1).ofLp j *
      fderiv ℝ (fun q ↦ f z.1 q) z.2 (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      -∫ z : E3 × E3, z.1.ofLp j * (gradient Φ z.1).ofLp j * f z.1 z.2 := by
    rw [Measure.volume_eq_prod, integral_prod _ (h_force_j j),
      integral_prod _ (h_x_gradΦ_j j), ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [(h_x_gradΦ_j j).prod_right_ae, (h_force_j j).prod_right_ae,
      (h_pmom_j j).prod_right_ae] with x hsq_x hforce_x hmom_x
    rw [show (fun p : E3 ↦ inner ℝ x p * (gradient Φ x).ofLp j *
        fderiv ℝ (fun q ↦ f x q) p (EuclideanSpace.basisFun (Fin 3) ℝ j)) =
        fun p : E3 ↦ inner ℝ p x * (gradient Φ x).ofLp j *
          fderiv ℝ (fun q ↦ f x q) p (EuclideanSpace.basisFun (Fin 3) ℝ j) from
      funext fun p ↦ by rw [real_inner_comm x p]]
    exact integral_inner_const_mul_fderiv_eq_neg x ((gradient Φ x).ofLp j) j
      ((hf_c1.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero) hsq_x
      (hmom_x.congr (Filter.Eventually.of_forall fun p ↦ by dsimp only; rw [real_inner_comm x p]))
      (hforce_x.congr (Filter.Eventually.of_forall fun p ↦ by dsimp only; rw [real_inner_comm x p]))
  have h_decomp : (fun z : E3 × E3 ↦
      inner ℝ z.1 z.2 * inner ℝ (m • gradient Φ z.1) (gradient (fun q ↦ f z.1 q) z.2)) =
      fun z ↦ ∑ j : Fin 3, m * (inner ℝ z.1 z.2 * (gradient Φ z.1).ofLp j *
        fderiv ℝ (fun q ↦ f z.1 q) z.2 (EuclideanSpace.basisFun (Fin 3) ℝ j)) := by
    ext z; rw [inner_smul_left, starRingEnd_apply, star_trivial,
      inner_E3_eq_sum (gradient Φ z.1), Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [fderiv_basisFun_eq_ofLp_gradient]; ring
  rw [h_decomp, integral_finsetSum Finset.univ (fun j _ ↦ (h_force_j j).const_mul m)]
  simp_rw [integral_const_mul, hibp_j]
  have hsum_neg : -(∑ j : Fin 3, m * -∫ z : E3 × E3,
      z.1.ofLp j * (gradient Φ z.1).ofLp j * f z.1 z.2) =
      ∑ j : Fin 3, ∫ z : E3 × E3, m * (z.1.ofLp j * (gradient Φ z.1).ofLp j * f z.1 z.2) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring
  have h_eq_int : (fun z : E3 × E3 ↦
      ∑ j : Fin 3, m * (z.1.ofLp j * (gradient Φ z.1).ofLp j * f z.1 z.2)) =
      fun z ↦ m * (inner ℝ z.1 (gradient Φ z.1) * f z.1 z.2) := by
    ext z; rw [← Finset.mul_sum, ← Finset.sum_mul, inner_E3_eq_sum]
  have h_sum_int : Integrable (fun z : E3 × E3 ↦
      m * (inner ℝ z.1 (gradient Φ z.1) * f z.1 z.2)) volume := by
    rw [← h_eq_int]
    exact integrable_finsetSum Finset.univ fun j _ ↦ (h_x_gradΦ_j j).const_mul m
  rw [hsum_neg, ← integral_finsetSum Finset.univ (fun j _ ↦ (h_x_gradΦ_j j).const_mul m),
    h_eq_int, Measure.volume_eq_prod, integral_prod _ h_sum_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [spatialMassDensity_apply, ← integral_mul_const]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by dsimp only; ring)

/-- **Step 3 of Lemma 5.2 (intermediate virial identity)**: combining `virial_advection_term_eq`
and `virial_force_term_eq` for a stationary Vlasov solution gives `2 ⟨K⟩ = ∫ ρ (x · ∇ Φ)`
(`ISOTHERMALFINAL.tex:1485-1490`, eq. (5.38)). -/
theorem virial_intermediate_eq {m : ℝ} (hm : m ≠ 0)
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_c1 : ContDiff ℝ 1 (Function.uncurry f))
    (hf_kin : Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      (‖z.2‖ ^ 2 / (2 * m)) * f z.1 z.2))
    (hf_mom : Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.1‖ * ‖z.2‖ ^ 2 * |f z.1 z.2|))
    (hf_grad : Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.1‖ * ‖z.2‖ ^ 2 * ‖gradient (fun y ↦ f y z.2) z.1‖))
    (hf_p_mom : Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.1‖ * ‖z.2‖ * ‖gradient Φ z.1‖ * |f z.1 z.2|))
    (hf_x_gradΦ : Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.1‖ * ‖gradient Φ z.1‖ * |f z.1 z.2|))
    (hf_force : Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.1‖ * ‖z.2‖ * ‖gradient Φ z.1‖ * ‖gradient (fun q ↦ f z.1 q) z.2‖))
    (hStat : SatisfiesStationaryVlasov m Set.univ Φ f) :
    2 * meanKineticEnergy m Set.univ f =
      ∫ x : EuclideanSpace ℝ (Fin 3), spatialMassDensity m f x * inner ℝ x (gradient Φ x) := by
  rw [satisfiesStationaryVlasov_iff] at hStat
  have hgx_m : Measurable (fun z : E3 × E3 ↦ gradient (fun y ↦ f y z.2) z.1) :=
    (continuous_gradient_x_uncurry hf_c1).measurable
  have hgp_m : Measurable (fun z : E3 × E3 ↦ gradient (fun q ↦ f z.1 q) z.2) :=
    (continuous_gradient_p_uncurry hf_c1).measurable
  have h_inn_m : Measurable (fun z : E3 × E3 ↦ inner ℝ z.1 z.2) :=
    measurable_inner_E3 measurable_fst measurable_snd
  have hB_int : Integrable (fun z : E3 × E3 ↦
      inner ℝ z.1 z.2 * inner ℝ ((1 / m) • z.2) (gradient (fun y ↦ f y z.2) z.1)) volume := by
    refine (hf_grad.const_mul |1 / m|).mono' (h_inn_m.mul (measurable_inner_E3
      (measurable_snd.const_smul (1 / m)) hgx_m)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, inner_smul_left, starRingEnd_apply, star_trivial, abs_mul,
      show |1 / m| * (‖z.1‖ * ‖z.2‖ ^ 2 * ‖gradient (fun y ↦ f y z.2) z.1‖) =
        (‖z.1‖ * ‖z.2‖) * (|1 / m| * (‖z.2‖ * ‖gradient (fun y ↦ f y z.2) z.1‖)) by ring]
    exact mul_le_mul (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left
      (abs_real_inner_le_norm _ _) (abs_nonneg _)) (by positivity) (by positivity)
  have hC_int : Integrable (fun z : E3 × E3 ↦
      inner ℝ z.1 z.2 * inner ℝ (m • gradient Φ z.1) (gradient (fun q ↦ f z.1 q) z.2)) volume := by
    refine (hf_force.const_mul |m|).mono' (h_inn_m.mul (measurable_inner_E3
      (((TauCeti.measurable_gradient Φ).comp measurable_fst).const_smul m)
      hgp_m)).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, inner_smul_left, starRingEnd_apply, star_trivial, abs_mul,
      show |m| * (‖z.1‖ * ‖z.2‖ * ‖gradient Φ z.1‖ * ‖gradient (fun q ↦ f z.1 q) z.2‖) =
        (‖z.1‖ * ‖z.2‖) * (|m| * (‖gradient Φ z.1‖ * ‖gradient (fun q ↦ f z.1 q) z.2‖)) by ring]
    exact mul_le_mul (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left
      (abs_real_inner_le_norm _ _) (abs_nonneg _)) (by positivity) (by positivity)
  have hzero : (∫ z : E3 × E3,
      inner ℝ z.1 z.2 * inner ℝ ((1 / m) • z.2) (gradient (fun y ↦ f y z.2) z.1)) +
      (-∫ z : E3 × E3, inner ℝ z.1 z.2 *
        inner ℝ (m • gradient Φ z.1) (gradient (fun q ↦ f z.1 q) z.2)) = 0 := by
    rw [← sub_eq_add_neg, ← integral_sub hB_int hC_int]
    rw [show (fun z : E3 × E3 ↦
        inner ℝ z.1 z.2 * inner ℝ ((1 / m) • z.2) (gradient (fun y ↦ f y z.2) z.1) -
        inner ℝ z.1 z.2 * inner ℝ (m • gradient Φ z.1) (gradient (fun q ↦ f z.1 q) z.2)) =
        fun _ ↦ 0 from funext fun z ↦ by
      rw [← mul_sub, ← stationaryVlasovOp_apply, hStat z.1 (Set.mem_univ z.1) z.2, mul_zero],
      integral_zero]
  rw [virial_advection_term_eq hm hf_c1 hf_kin hf_mom hf_grad,
    virial_force_term_eq m hf_c1 hf_p_mom hf_x_gradΦ hf_force] at hzero
  linarith

/-- Pointwise differential identity in `ISOTHERMALFINAL.tex:1503` (eq. (5.40)):
`⟪∇ (y ↦ ⟪y, ∇ Φ y⟫) x, ∇ Φ x⟫ = ‖∇ Φ x‖^2 + (1/2) ⟪x, ∇ (y ↦ ‖∇ Φ y‖^2) x⟫`
for `Φ` twice continuously differentiable at `x`. -/
theorem virial_grad_inner_grad_eq {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hΦ : ContDiffAt ℝ 2 Φ x) :
    inner ℝ (gradient (fun y ↦ inner ℝ y (gradient Φ y)) x) (gradient Φ x) =
      ‖gradient Φ x‖ ^ 2 +
        (1 / 2 : ℝ) * inner ℝ x (gradient (fun y ↦ ‖gradient Φ y‖ ^ 2) x) := by
  have hg_diff : DifferentiableAt ℝ (gradient Φ) x :=
    (hΦ.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hΦ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Φ y :=
    ((hΦ.of_le (by norm_num)).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt one_ne_zero
  have hsymm : (fderiv ℝ (gradient Φ) x : E3 →ₗ[ℝ] E3).IsSymmetric :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient hΦ_ev hg_diff.hasFDerivAt
  have hlhs : inner ℝ (gradient (fun y ↦ inner ℝ y (gradient Φ y)) x) (gradient Φ x) =
      inner ℝ x (fderiv ℝ (gradient Φ) x (gradient Φ x)) + ‖gradient Φ x‖ ^ 2 := by
    have hfd := fderiv_inner_apply ℝ (f := fun y : E3 ↦ y) differentiableAt_id hg_diff
      (gradient Φ x)
    simp only [fderiv_fun_id, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] at hfd
    rw [inner_gradient_left, hfd]
  have hrhs : inner ℝ x (gradient (fun y ↦ ‖gradient Φ y‖ ^ 2) x) =
      2 * inner ℝ x (fderiv ℝ (gradient Φ) x (gradient Φ x)) := by
    rw [real_inner_comm, inner_gradient_left, hg_diff.hasFDerivAt.norm_sq.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
      Nat.cast_ofNat]
    have hs := hsymm (gradient Φ x) x
    simp only [ContinuousLinearMap.coe_coe] at hs
    rw [← hs, real_inner_comm x]
  rw [hlhs, hrhs]; ring

/-- Radial divergence integration by parts (`ISOTHERMALFINAL.tex:1507`, eq. (5.41)):
`∫ ⟪x, ∇ ψ x⟫ d^3x = -3 ∫ ψ(x) d^3x`. -/
theorem virial_radial_divergence_eq {ψ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψ_int : Integrable ψ)
    (hψ_mom : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * |ψ x|))
    (hψ_grad : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * ‖gradient ψ x‖)) :
    ∫ x : EuclideanSpace ℝ (Fin 3), inner ℝ x (gradient ψ x) = -3 * ∫ x, ψ x := by
  have h_fg (j : Fin 3) : Integrable (fun x : E3 ↦ x.ofLp j * ψ x) volume := by
    refine hψ_mom.mono' ((measurable_ofLp j).mul hψ.continuous.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_ofLp_le_norm x j) (abs_nonneg _)
  have h_fg' (j : Fin 3) : Integrable (fun x : E3 ↦
      x.ofLp j * fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ j)) volume := by
    refine hψ_grad.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · simp_rw [fderiv_basisFun_eq_ofLp_gradient]
      exact ((measurable_ofLp j).mul
        ((measurable_ofLp j).comp (TauCeti.measurable_gradient ψ))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, fderiv_basisFun_eq_ofLp_gradient]
      exact mul_le_mul (abs_ofLp_le_norm x j) (abs_ofLp_le_norm _ j) (abs_nonneg _) (norm_nonneg _)
  have hibp_j (j : Fin 3) : ∫ x : E3,
      x.ofLp j * fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ j) = -∫ x : E3, ψ x := by
    have hbj : (EuclideanSpace.basisFun (Fin 3) ℝ j).ofLp j = 1 := by
      rw [← inner_basisFun, real_inner_self_eq_norm_sq,
        (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 j, one_pow]
    have hx_eq (x : E3) : inner ℝ x (EuclideanSpace.basisFun (Fin 3) ℝ j) * 1 = x.ofLp j := by
      rw [mul_one, inner_basisFun]
    have h1 := integral_inner_const_mul_fderiv_eq_neg (EuclideanSpace.basisFun (Fin 3) ℝ j) 1 j
      (hψ.differentiable one_ne_zero)
      (hψ_int.congr (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hbj, one_mul, one_mul]))
      ((h_fg j).congr (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hx_eq]))
      ((h_fg' j).congr (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hx_eq]))
    simp only [hbj, one_mul, hx_eq] at h1; exact h1
  have hsum : (fun x : E3 ↦ inner ℝ x (gradient ψ x)) =
      fun x ↦ ∑ j : Fin 3, x.ofLp j * fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
    ext x; rw [inner_E3_eq_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [fderiv_basisFun_eq_ofLp_gradient]
  rw [hsum, integral_finsetSum Finset.univ (fun j _ ↦ h_fg' j)]
  simp_rw [hibp_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Corrected integral identity corresponding to `ISOTHERMALFINAL.tex:1511` (eq. (5.42)):
`1 - 3/2 = -1/2`, fixing the sign error in eq. (5.42) where `+1/2` was printed. -/
theorem virial_grad_inner_grad_integral_eq {Φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΦ : ContDiff ℝ 2 Φ)
    (h_sq_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖gradient Φ x‖ ^ 2))
    (h_sq_mom : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * ‖gradient Φ x‖ ^ 2))
    (h_sq_grad : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ‖x‖ * ‖gradient (fun y ↦ ‖gradient Φ y‖ ^ 2) x‖)) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
      inner ℝ (gradient (fun y ↦ inner ℝ y (gradient Φ y)) x) (gradient Φ x) =
      -(1 / 2 : ℝ) * ∫ x, ‖gradient Φ x‖ ^ 2 := by
  have hq_cd : ContDiff ℝ 1 (fun y : E3 ↦ ‖gradient Φ y‖ ^ 2) :=
    ContDiff.norm_sq ℝ (hΦ.gradient_right (m := 1) le_rfl)
  have h_rhs_int : Integrable (fun x : E3 ↦
      (1 / 2 : ℝ) * inner ℝ x (gradient (fun y ↦ ‖gradient Φ y‖ ^ 2) x)) volume := by
    refine (h_sq_grad.const_mul (1 / 2 : ℝ)).mono' (measurable_const.mul (measurable_inner_E3
      measurable_id (TauCeti.measurable_gradient (fun y : E3 ↦ ‖gradient Φ y‖ ^ 2)))
      ).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
  rw [show (fun x : E3 ↦ inner ℝ (gradient (fun y ↦ inner ℝ y (gradient Φ y)) x) (gradient Φ x)) =
      fun x ↦ ‖gradient Φ x‖ ^ 2 +
        (1 / 2 : ℝ) * inner ℝ x (gradient (fun y ↦ ‖gradient Φ y‖ ^ 2) x) from
      funext fun x ↦ virial_grad_inner_grad_eq hΦ.contDiffAt,
    integral_add h_sq_int h_rhs_int, integral_const_mul,
    virial_radial_divergence_eq hq_cd h_sq_int
      (h_sq_mom.congr (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [abs_of_nonneg (sq_nonneg _)])) h_sq_grad]
  ring

/-- **Step 4 of Lemma 5.2 (Newtonian potential virial identity)**: for the self-consistent
Newtonian potential `Φ(x) = 4 π G newtonianPotential 3 ρ x`,
`∫ ρ(x) (x · ∇ Φ(x)) d^3x = -U` (`ISOTHERMALFINAL.tex:1492-1525`, eq. (5.45)). -/
theorem virial_potential_identity_newtonian (G : ℝ)
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hρ_int : Integrable ρ)
    {M_inf L : ℝ} (hM : ∀ y, |ρ y| ≤ M_inf) (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L)
    (hρ_mom : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * |ρ x|)) :
    let Φ := fun x ↦ 4 * Real.pi * G * KineticTransport.newtonianPotential 3 ρ x
    ∫ x : EuclideanSpace ℝ (Fin 3), ρ x * inner ℝ x (gradient Φ x) =
      -gravitationalPotentialEnergy Set.univ ρ Φ := by
  intro Φ
  have hgrad := gradient_four_pi_G_newtonianPotential G hρ hρ_int hM hL
  have hvir := KineticTransport.integral_inner_newtonianField_mul_eq_virial_of_integrable
    (d := 3) (by decide) hρ_int hM hρ_mom
  rw [show gradient Φ = fun x ↦ (4 * Real.pi * G) • KineticTransport.newtonianField 3 ρ x from
      hgrad, gravitationalPotentialEnergy_def, Measure.restrict_univ,
    show (fun x : E3 ↦ ρ x * inner ℝ x ((4 * Real.pi * G) •
        KineticTransport.newtonianField 3 ρ x)) = fun x ↦ (4 * Real.pi * G) *
        (inner ℝ x (KineticTransport.newtonianField 3 ρ x) * ρ x) from
      funext fun x ↦ by rw [inner_smul_right]; ring,
    integral_const_mul, hvir,
    show (fun x : E3 ↦ ρ x * Φ x) =
        fun x ↦ (4 * Real.pi * G) * (KineticTransport.newtonianPotential 3 ρ x * ρ x) from
      funext fun x ↦ by dsimp only [Φ]; ring,
    integral_const_mul]
  ring

/-- Field-energy identities for the Newtonian potential (`ISOTHERMALFINAL.tex:1516, 1520`),
verifying eq. (5.44) `∫ ρ Φ = -(1 / (4 π G)) ∫ ‖∇ Φ‖^2` and correcting the sign error in
eq. (5.43) to `∫ ρ (x · ∇ Φ) = +(1 / (8 π G)) ∫ ‖∇ Φ‖^2`. -/
theorem virial_newtonian_field_energy_eq {G : ℝ} (hG : G ≠ 0)
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hρ_int : Integrable ρ)
    {M_inf L : ℝ} (hM : ∀ y, |ρ y| ≤ M_inf) (hL : ∀ y, ‖fderiv ℝ ρ y‖ ≤ L)
    (hρ_mom : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ * |ρ x|)) :
    let Φ := fun x ↦ 4 * Real.pi * G * KineticTransport.newtonianPotential 3 ρ x
    (∫ x : EuclideanSpace ℝ (Fin 3), ρ x * Φ x =
        -(1 / (4 * Real.pi * G)) * ∫ x, ‖gradient Φ x‖ ^ 2) ∧
      (∫ x : EuclideanSpace ℝ (Fin 3), ρ x * inner ℝ x (gradient Φ x) =
        (1 / (8 * Real.pi * G)) * ∫ x, ‖gradient Φ x‖ ^ 2) := by
  intro Φ
  have hgrad := gradient_four_pi_G_newtonianPotential G hρ hρ_int hM hL
  have henergy :=
    KineticTransport.integral_newtonianPotential_mul_eq_neg_integral_norm_sq_of_integrable
      (d := 3) (by decide) hρ hρ_int hM hL
  have hvir := virial_potential_identity_newtonian G hρ hρ_int hM hL hρ_mom
  have hnorm_sq : ∫ x : E3, ‖gradient Φ x‖ ^ 2 =
      (4 * Real.pi * G) ^ 2 * ∫ x : E3, ‖KineticTransport.newtonianField 3 ρ x‖ ^ 2 := by
    rw [show gradient Φ = fun x ↦ (4 * Real.pi * G) • KineticTransport.newtonianField 3 ρ x from
      hgrad, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs])
  have hρΦ : ∫ x : E3, ρ x * Φ x =
      (4 * Real.pi * G) * ∫ x : E3, KineticTransport.newtonianPotential 3 ρ x * ρ x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only [Φ]; ring)
  have hpi : 4 * Real.pi * G ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG
  have h1 : ∫ x : E3, ρ x * Φ x = -(1 / (4 * Real.pi * G)) * ∫ x, ‖gradient Φ x‖ ^ 2 := by
    rw [hρΦ, henergy, hnorm_sq]; field_simp [hpi]
  exact ⟨h1, by rw [hvir, gravitationalPotentialEnergy_def, Measure.restrict_univ, h1]; ring⟩

private lemma integrable_mul_norm_gradient_le {Φ : E3 → ℝ} {B : ℝ} {g : E3 × E3 → ℝ}
    (hg_m : Measurable g) (hg_nn : ∀ z, 0 ≤ g z) (hg_int : Integrable g volume)
    (hB : ∀ x : E3, ‖gradient Φ x‖ ≤ B) :
    Integrable (fun z : E3 × E3 ↦ g z * ‖gradient Φ z.1‖) volume := by
  refine (hg_int.const_mul B).mono' (hg_m.mul ((TauCeti.measurable_gradient Φ).comp
    measurable_fst).norm).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hg_nn z) (norm_nonneg _)), mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB z.1) (hg_nn z)

/-- **Step 5 / Lemma 5.2 (Scalar virial theorem)**: for a stationary Vlasov solution `f`
on `ℝ^3 × ℝ^3` with self-consistent Newtonian potential
`Φ(x) = 4 π G newtonianPotential 3 (spatialMassDensity m f) x`, one has `2 ⟨K⟩ + U = 0`
(`ISOTHERMALFINAL.tex:1409-1533`, eq. (5.46)). -/
theorem scalar_virial_theorem {m : ℝ} (hm : m ≠ 0) (G : ℝ)
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_c1 : ContDiff ℝ 1 (Function.uncurry f))
    (hf_kin : Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      (‖z.2‖ ^ 2 / (2 * m)) * f z.1 z.2))
    (hf_mom : Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.1‖ * ‖z.2‖ ^ 2 * |f z.1 z.2|))
    (hf_grad : Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.1‖ * ‖z.2‖ ^ 2 * ‖gradient (fun y ↦ f y z.2) z.1‖))
    (hf_x_mom : Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.1‖ * |f z.1 z.2|))
    (hf_p_mom : Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.1‖ * ‖z.2‖ * |f z.1 z.2|))
    (hf_p_grad : Integrable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ‖z.1‖ * ‖z.2‖ * ‖gradient (fun q ↦ f z.1 q) z.2‖))
    (hρ_c1 : ContDiff ℝ 1 (spatialMassDensity m f))
    (hρ_int : Integrable (spatialMassDensity m f))
    {M_inf L : ℝ} (hM : ∀ y, |spatialMassDensity m f y| ≤ M_inf)
    (hL : ∀ y, ‖fderiv ℝ (spatialMassDensity m f) y‖ ≤ L)
    (hρ_mom : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ‖x‖ * |spatialMassDensity m f x|))
    (hStat : SatisfiesStationaryVlasov m Set.univ (fun x ↦ 4 * Real.pi * G *
      KineticTransport.newtonianPotential 3 (spatialMassDensity m f) x) f) :
    let Φ := fun x ↦ 4 * Real.pi * G *
      KineticTransport.newtonianPotential 3 (spatialMassDensity m f) x
    2 * meanKineticEnergy m Set.univ f +
      gravitationalPotentialEnergy Set.univ (spatialMassDensity m f) Φ = 0 := by
  intro Φ
  let ρ := spatialMassDensity m f
  have h1 : MemLp ρ 1 volume := memLp_one_iff_integrable.mpr hρ_int
  have hinf : MemLp ρ ⊤ volume :=
    memLp_top_of_bound hρ_c1.continuous.aestronglyMeasurable M_inf
      (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hM y)
  have hgradΦ_eq := gradient_four_pi_G_newtonianPotential G hρ_c1 hρ_int hM hL
  let B : ℝ := |4 * Real.pi * G| *
    ((1 + ((3 : ℝ) * volume.real (Metric.ball (0 : E3) 1))⁻¹) *
      (eLpNorm ρ 1 volume).toReal ^ ((1 : ℝ) / (3 : ℕ)) *
      (eLpNorm ρ ⊤ volume).toReal ^ (((3 : ℕ) - 1 : ℝ) / (3 : ℕ)))
  have hgradΦ_bdd : ∀ x : E3, ‖gradient Φ x‖ ≤ B := fun x ↦ by
    change ‖gradient (fun x ↦ 4 * Real.pi * G * KineticTransport.newtonianPotential 3 ρ x) x‖ ≤ B
    rw [hgradΦ_eq, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (KineticTransport.norm_newtonianField_le_L1_mul_Linfty (d := 3) (by decide) h1 hinf x)
      (abs_nonneg _)
  have hf_abs_m : Measurable (fun z : E3 × E3 ↦ |f z.1 z.2|) :=
    continuous_abs.measurable.comp hf_c1.continuous.measurable
  have hgp_m : Measurable (fun z : E3 × E3 ↦ gradient (fun q ↦ f z.1 q) z.2) :=
    (continuous_gradient_p_uncurry hf_c1).measurable
  have hf_p_momΦ : Integrable (fun z : E3 × E3 ↦
      ‖z.1‖ * ‖z.2‖ * ‖gradient Φ z.1‖ * |f z.1 z.2|) volume :=
    (integrable_mul_norm_gradient_le (g := fun z : E3 × E3 ↦ ‖z.1‖ * ‖z.2‖ * |f z.1 z.2|)
      ((measurable_fst.norm.mul measurable_snd.norm).mul hf_abs_m)
      (fun _ ↦ by positivity) hf_p_mom hgradΦ_bdd).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hf_x_gradΦ : Integrable (fun z : E3 × E3 ↦
      ‖z.1‖ * ‖gradient Φ z.1‖ * |f z.1 z.2|) volume :=
    (integrable_mul_norm_gradient_le (g := fun z : E3 × E3 ↦ ‖z.1‖ * |f z.1 z.2|)
      (measurable_fst.norm.mul hf_abs_m) (fun _ ↦ by positivity) hf_x_mom hgradΦ_bdd).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hf_forceΦ : Integrable (fun z : E3 × E3 ↦
      ‖z.1‖ * ‖z.2‖ * ‖gradient Φ z.1‖ * ‖gradient (fun q ↦ f z.1 q) z.2‖) volume :=
    (integrable_mul_norm_gradient_le
      (g := fun z : E3 × E3 ↦ ‖z.1‖ * ‖z.2‖ * ‖gradient (fun q ↦ f z.1 q) z.2‖)
      ((measurable_fst.norm.mul measurable_snd.norm).mul hgp_m.norm)
      (fun _ ↦ by positivity) hf_p_grad hgradΦ_bdd).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hinter := virial_intermediate_eq hm hf_c1 hf_kin hf_mom hf_grad hf_p_momΦ hf_x_gradΦ
    hf_forceΦ hStat
  have hpot := virial_potential_identity_newtonian G hρ_c1 hρ_int hM hL hρ_mom
  linarith

/-- **Bounded-domain gauge-shift counterexample** (Lemma 5.2, `ISOTHERMALFINAL.tex:1418`):
on any spatial domain `Ω` (in particular the bounded-domain branch of Lemma 5.2, where
`f|_{∂Ω} = 0` is assumed without constraining `Φ|_{∂Ω}`), shifting a Poisson potential `Φ₀`
by any nonzero constant `c` preserves `Δ Φ = 4 π G ρ` on `Ω` yet shifts `2 K + U` by
`(1/2) c ∫_Ω ρ ≠ 0`. -/
theorem virial_newtonian_gauge_counterexample {G c K : ℝ} (hc : c ≠ 0)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) {ρ Φ₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hPois : SatisfiesPoisson G Ω ρ Φ₀) (hΦ₀ : ContDiff ℝ 2 Φ₀)
    (hρ_int : IntegrableOn ρ Ω) (hρΦ₀_int : IntegrableOn (fun x ↦ ρ x * Φ₀ x) Ω)
    (hM_ne : ∫ x in Ω, ρ x ≠ 0)
    (hVir : 2 * K + gravitationalPotentialEnergy Ω ρ Φ₀ = 0) :
    let Φ := fun x ↦ Φ₀ x + c
    SatisfiesPoisson G Ω ρ Φ ∧
      2 * K + gravitationalPotentialEnergy Ω ρ Φ = (1 / 2 : ℝ) * c * ∫ x in Ω, ρ x ∧
      2 * K + gravitationalPotentialEnergy Ω ρ Φ ≠ 0 := by
  intro Φ
  rw [satisfiesPoisson_iff] at hPois ⊢
  have hPois' : ∀ x ∈ Ω, Laplacian.laplacian Φ x = 4 * Real.pi * G * ρ x := fun x hx ↦ by
    have hadd : Laplacian.laplacian (fun y ↦ Φ₀ y + c) x =
        Laplacian.laplacian Φ₀ x + Laplacian.laplacian (fun _ : E3 ↦ c) x :=
      hΦ₀.contDiffAt.laplacian_add contDiffAt_const
    rw [show Φ = fun y ↦ Φ₀ y + c from rfl, hadd, InnerProductSpace.laplacian_const,
      Pi.zero_apply, add_zero]
    exact hPois x hx
  have hU : gravitationalPotentialEnergy Ω ρ Φ =
      gravitationalPotentialEnergy Ω ρ Φ₀ + (1 / 2 : ℝ) * c * ∫ x in Ω, ρ x := by
    rw [gravitationalPotentialEnergy_def, gravitationalPotentialEnergy_def,
      show (fun x : E3 ↦ ρ x * Φ x) = fun x ↦ ρ x * Φ₀ x + c * ρ x from
        funext fun x ↦ by dsimp only [Φ]; ring,
      integral_add hρΦ₀_int (hρ_int.const_mul c), integral_const_mul]
    ring
  have hEq : 2 * K + gravitationalPotentialEnergy Ω ρ Φ = (1 / 2 : ℝ) * c * ∫ x in Ω, ρ x := by
    rw [hU]; linarith
  exact ⟨hPois', hEq, by rw [hEq]; exact mul_ne_zero (mul_ne_zero (by norm_num) hc) hM_ne⟩

/-- Concrete bounded-domain counterexample for the bounded-domain branch of Lemma 5.2
(`ISOTHERMALFINAL.tex:1418`): there exist a bounded open domain `Ω`, a compactly supported
smooth positive density `ρ₀` vanishing on `frontier Ω`, its Newtonian potential `Φ₀`, and
`0 < K` with `2 K + U(Ω, ρ₀, Φ₀) = 0`, such that the constant shift `Φ₀ + c` (`c ≠ 0`) still
solves `Δ(Φ₀ + c) = 4 π ρ₀` on `Ω` while violating `2 K + U = 0`. -/
theorem virial_newtonian_gauge_counterexample_exists {c : ℝ} (hc : c ≠ 0) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 3)))
      (ρ Φ₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (K : ℝ),
      Bornology.IsBounded Ω ∧ (∀ x ∈ frontier Ω, ρ x = 0) ∧
      0 < K ∧ SatisfiesPoisson 1 Ω ρ Φ₀ ∧
      2 * K + gravitationalPotentialEnergy Ω ρ Φ₀ = 0 ∧
      SatisfiesPoisson 1 Ω ρ (fun x ↦ Φ₀ x + c) ∧
      2 * K + gravitationalPotentialEnergy Ω ρ (fun x ↦ Φ₀ x + c) ≠ 0 := by
  obtain ⟨ρ₀, hρ_cd, hρ_cs, hρ_nn, hρ_ne, _⟩ :=
    KineticTransport.newtonianField_bump_energy_pos_witness (d := 3) (by decide)
  obtain ⟨R, hR⟩ := hρ_cs.isBounded.subset_ball (0 : E3)
  let Ω : Set E3 := Metric.ball (0 : E3) (max R 1)
  have hsub : tsupport ρ₀ ⊆ Ω := hR.trans (Metric.ball_subset_ball (le_max_left R 1))
  have hρ_out : ∀ x ∉ Ω, ρ₀ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsub hmem)
  have hρ_bdry : ∀ x ∈ frontier Ω, ρ₀ x = 0 := fun x hx ↦ by
    have hnot : x ∉ Ω := by
      have hopen : IsOpen Ω := Metric.isOpen_ball
      exact hopen.interior_eq ▸ hx.2
    exact hρ_out x hnot
  let Φ₀ : E3 → ℝ := fun x ↦ 4 * Real.pi * 1 * KineticTransport.newtonianPotential 3 ρ₀ x
  let K : ℝ := -(1 / 2 : ℝ) * gravitationalPotentialEnergy Ω ρ₀ Φ₀
  have hU_cd : ContDiff ℝ (⊤ : ℕ∞) (KineticTransport.newtonianPotential 3 ρ₀) :=
    KineticTransport.contDiff_newtonianPotential hρ_cd hρ_cs
  have hΦ₀_cd : ContDiff ℝ 2 Φ₀ := contDiff_const.mul (hU_cd.of_le (by simp))
  have hPois₀ : SatisfiesPoisson 1 Ω ρ₀ Φ₀ := by
    rw [satisfiesPoisson_iff]
    intro x _
    have hsm : Φ₀ = (4 * Real.pi * 1) • KineticTransport.newtonianPotential 3 ρ₀ := rfl
    rw [hsm, InnerProductSpace.laplacian_smul _ (hU_cd.of_le (by simp)).contDiffAt,
      KineticTransport.laplacian_newtonianPotential_eq (by decide)
        (hρ_cd.of_le (by simp)) hρ_cs]
    simp [smul_eq_mul]
  have hVir : 2 * K + gravitationalPotentialEnergy Ω ρ₀ Φ₀ = 0 := by dsimp only [K]; ring
  have hU_eq_univ : gravitationalPotentialEnergy Ω ρ₀ Φ₀ =
      gravitationalPotentialEnergy Set.univ ρ₀ Φ₀ := by
    rw [gravitationalPotentialEnergy_def, gravitationalPotentialEnergy_def, Measure.restrict_univ,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hρ_out x hx, zero_mul]]
  have hU_neg : gravitationalPotentialEnergy Ω ρ₀ Φ₀ < 0 := by
    rw [hU_eq_univ, gravitationalPotentialEnergy_def, Measure.restrict_univ,
      show (fun x : E3 ↦ ρ₀ x * Φ₀ x) =
          fun x ↦ (4 * Real.pi) * (KineticTransport.newtonianPotential 3 ρ₀ x * ρ₀ x) from
        funext fun x ↦ by dsimp only [Φ₀]; ring,
      integral_const_mul,
      KineticTransport.integral_newtonianPotential_mul_eq_neg_integral_norm_sq (d := 3)
        (by decide) (hρ_cd.of_le (by simp)) hρ_cs]
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith [integral_nonneg (μ := volume) fun x : E3 ↦
      sq_nonneg ‖KineticTransport.newtonianField 3 ρ₀ x‖]
  have hρ_int : Integrable ρ₀ := hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs
  have hM_pos : 0 < ∫ x in Ω, ρ₀ x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hρ_out]
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hρ_ne
    refine (integral_pos_iff_support_of_nonneg hρ_nn hρ_int).mpr ?_
    exact ((isOpen_lt (continuous_const : Continuous fun _ : E3 ↦ (0 : ℝ))
      hρ_cd.continuous).measure_pos volume
      ⟨x₀, lt_of_le_of_ne (hρ_nn x₀) (Ne.symm hx₀)⟩).trans_le
      (measure_mono fun _ h ↦ ne_of_gt h)
  have hρΦ₀_int : IntegrableOn (fun x ↦ ρ₀ x * Φ₀ x) Ω :=
    ((hρ_cd.continuous.mul hΦ₀_cd.continuous).integrable_of_hasCompactSupport
      hρ_cs.mul_right).integrableOn
  obtain ⟨hPois', _, hVir_ne⟩ := virial_newtonian_gauge_counterexample hc Ω hPois₀ hΦ₀_cd
    hρ_int.integrableOn hρΦ₀_int hM_pos.ne' hVir
  exact ⟨Ω, ρ₀, Φ₀, K, Metric.isBounded_ball, hρ_bdry, by dsimp only [K]; linarith,
    hPois₀, hVir, hPois', hVir_ne⟩

private lemma integrable_norm_mul_exp_neg_half_norm_sq :
    Integrable (fun x : E3 ↦ ‖x‖ * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) volume := by
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hdom := (integrable_exp_neg_mul_norm_sq_R3 ha).add
    (integrable_norm_sq_mul_exp_neg_mul_norm_sq_R3 ha)
  refine hdom.mono' (measurable_norm.mul
    (((measurable_norm.pow_const 2).const_mul (-(1 / 2 : ℝ))).exp)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]
  dsimp only [Pi.add_apply]
  have hle : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have heq : -(1 / 2 : ℝ) * ‖x‖ ^ 2 = -((1 / 2 : ℝ) * ‖x‖ ^ 2) := by ring
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (-((1 / 2 : ℝ) * ‖x‖ ^ 2)))
  linarith

private lemma hasGradientAt_exp_neg_half_norm_sq (x : E3) :
    HasGradientAt (fun y : E3 ↦ Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2))
      ((-Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) • x) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t))
      (-(1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) (‖x‖ ^ 2) := by
    have hd := ((hasDerivAt_id' (‖x‖ ^ 2)).const_mul (-(1 / 2 : ℝ))).exp
    simpa [mul_comm] using hd
  have hns : HasGradientAt (fun y : E3 ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : E3) x
  have hg := HasDerivAt.comp_hasGradientAt (g := fun y : E3 ↦ ‖y‖ ^ 2) hlin hns
  have hv : (-(1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) • ((2 : ℝ) • x) =
      (-Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) • x := by
    rw [smul_smul]; congr 1; ring
  rw [hv] at hg
  exact hg

/-- Non-vacuity witness for `virial_advection_term_eq`, `virial_force_term_eq`, and
`virial_intermediate_eq`: the harmonic-trap stationary Maxwell--Boltzmann distribution
`f(x, p) = exp(-(‖p‖^2 / 2 + ‖x‖^2 / 2))` with `m = 1` and `Φ(x) = ‖x‖^2 / 2` satisfies all
regularity, integrability, and stationary Vlasov hypotheses simultaneously with `0 < ⟨K⟩`. -/
theorem virial_harmonic_nonvacuity_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
      (Φ : EuclideanSpace ℝ (Fin 3) → ℝ),
      ContDiff ℝ 1 (Function.uncurry f) ∧
      SatisfiesStationaryVlasov 1 Set.univ Φ f ∧
      0 < meanKineticEnergy 1 Set.univ f ∧
      2 * meanKineticEnergy 1 Set.univ f =
        ∫ x : EuclideanSpace ℝ (Fin 3), spatialMassDensity 1 f x * inner ℝ x (gradient Φ x) := by
  let Φ : E3 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let f : E3 → E3 → ℝ :=
    fun x p ↦ Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) * Real.exp (-(1 / 2 : ℝ) * ‖p‖ ^ 2)
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hf_c1 : ContDiff ℝ 1 (Function.uncurry f) :=
    ((contDiff_const.mul (contDiff_fst.norm_sq ℝ)).exp).mul
      ((contDiff_const.mul (contDiff_snd.norm_sq ℝ)).exp)
  have hgradΦ : ∀ x : E3, gradient Φ x = x := fun x ↦ by
    simpa [Φ] using TauCeti.gradient_mul_norm_sq_add (E := E3) 1 0 x
  have hgrad_fx : ∀ x p : E3, gradient (fun y ↦ f y p) x = (-f x p) • x := fun x p ↦ by
    rw [show (fun y ↦ f y p) = Real.exp (-(1 / 2 : ℝ) * ‖p‖ ^ 2) •
        (fun y ↦ Real.exp (-(1 / 2 : ℝ) * ‖y‖ ^ 2)) from
        funext fun y ↦ by dsimp only [f, Pi.smul_apply, smul_eq_mul]; ring,
      TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
      (hasGradientAt_exp_neg_half_norm_sq x).gradient]
    dsimp only [f]; module
  have hgrad_fp : ∀ x p : E3, gradient (fun q ↦ f x q) p = (-f x p) • p := fun x p ↦ by
    rw [show (fun q ↦ f x q) = Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) •
        (fun q ↦ Real.exp (-(1 / 2 : ℝ) * ‖q‖ ^ 2)) from rfl,
      TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
      (hasGradientAt_exp_neg_half_norm_sq p).gradient]
    dsimp only [f]; module
  have hStat : SatisfiesStationaryVlasov 1 Set.univ Φ f := by
    rw [satisfiesStationaryVlasov_iff]
    intro x _ p
    rw [stationaryVlasovOp_apply, hgradΦ x, hgrad_fx x p, hgrad_fp x p, one_div_one, one_smul,
      one_smul, inner_smul_right, inner_smul_right, real_inner_comm x p]; ring
  have h0 := integrable_exp_neg_mul_norm_sq_R3 (a := 1 / 2) ha
  have h1 := integrable_norm_mul_exp_neg_half_norm_sq
  have h2 := integrable_norm_sq_mul_exp_neg_mul_norm_sq_R3 (a := 1 / 2) ha
  have hf_nn (x p : E3) : 0 ≤ f x p := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hf_kin : Integrable (fun z : E3 × E3 ↦ (‖z.2‖ ^ 2 / (2 * 1)) * f z.1 z.2) volume := by
    rw [Measure.volume_eq_prod]
    exact ((h0.mul_prod h2).const_mul (1 / 2 : ℝ)).congr
      (Filter.Eventually.of_forall fun z ↦ by dsimp only [f]; ring)
  have hf_mom : Integrable (fun z : E3 × E3 ↦ ‖z.1‖ * ‖z.2‖ ^ 2 * |f z.1 z.2|) volume := by
    rw [Measure.volume_eq_prod]
    exact (h1.mul_prod h2).congr (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [abs_of_nonneg (hf_nn z.1 z.2)]; dsimp only [f]; ring)
  have hf_grad : Integrable (fun z : E3 × E3 ↦
      ‖z.1‖ * ‖z.2‖ ^ 2 * ‖gradient (fun y ↦ f y z.2) z.1‖) volume := by
    rw [Measure.volume_eq_prod]
    exact (h2.mul_prod h2).congr (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [hgrad_fx, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (hf_nn z.1 z.2)]; dsimp only [f]; ring)
  have hf_p_mom : Integrable (fun z : E3 × E3 ↦
      ‖z.1‖ * ‖z.2‖ * ‖gradient Φ z.1‖ * |f z.1 z.2|) volume := by
    rw [Measure.volume_eq_prod]
    exact (h2.mul_prod h1).congr (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [hgradΦ, abs_of_nonneg (hf_nn z.1 z.2)]; dsimp only [f]; ring)
  have hf_x_gradΦ : Integrable (fun z : E3 × E3 ↦
      ‖z.1‖ * ‖gradient Φ z.1‖ * |f z.1 z.2|) volume := by
    rw [Measure.volume_eq_prod]
    exact (h2.mul_prod h0).congr (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [hgradΦ, abs_of_nonneg (hf_nn z.1 z.2)]; dsimp only [f]; ring)
  have hf_force : Integrable (fun z : E3 × E3 ↦
      ‖z.1‖ * ‖z.2‖ * ‖gradient Φ z.1‖ * ‖gradient (fun q ↦ f z.1 q) z.2‖) volume := by
    rw [Measure.volume_eq_prod]
    exact (h2.mul_prod h2).congr (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [hgradΦ, hgrad_fp, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (hf_nn z.1 z.2)]; dsimp only [f]; ring)
  have hK_pos : 0 < meanKineticEnergy 1 Set.univ f := by
    rw [meanKineticEnergy_def, Measure.restrict_congr_set
      (by simp [univ_prod_univ] : (Set.univ ×ˢ Set.univ : Set (E3 × E3)) =ᵐ[volume] Set.univ),
      Measure.restrict_univ, Measure.volume_eq_prod,
      show ∫ z : E3 × E3, (‖z.2‖ ^ 2 / (2 * 1)) * f z.1 z.2 ∂(volume.prod volume) =
          (1 / 2 : ℝ) * ((∫ x : E3, Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)) *
            ∫ p : E3, ‖p‖ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ‖p‖ ^ 2)) by
        rw [← integral_prod_mul (fun x : E3 ↦ Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2))
            (fun p : E3 ↦ ‖p‖ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ‖p‖ ^ 2)), ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by dsimp only [f]; ring),
      integral_exp_neg_mul_norm_sq_R3 ha, integral_norm_sq_mul_exp_neg_mul_norm_sq_R3 ha]
    have hpi : 0 < Real.pi := Real.pi_pos; positivity
  exact ⟨f, Φ, hf_c1, hStat, hK_pos,
    virial_intermediate_eq one_ne_zero hf_c1 hf_kin hf_mom hf_grad hf_p_mom hf_x_gradΦ
      hf_force hStat⟩

end

end Papers.arxiv_2511_08814
