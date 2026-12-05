module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Kemajou-Brown, Romario Gildas Foko
   Tiomela, Olawale Nasiru Lawal, Samson Adekola Alagbe, Serges Love Teutu Talla, "Optimal
   Control of Covid-19 Interventions in Public Health Management", arXiv:2505.18209,
   https://arxiv.org/abs/2505.18209v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18209.Adjoint
public import Papers.arxiv_2505_18209.PontryaginPrinciple

import Papers.arxiv_2505_18209.ControlExistence

/-!
# Effectiveness Objective Functional, Optimal Control Existence, and Pontryagin Characterization

Formalizes the discounted effectiveness maximization problem for the seven-compartment COVID-19
intervention model of Kemajou-Brown et al. (`arXiv:2505.18209v1`), including affinity/convexity and
concavity of the effectiveness integrand, existence of an optimal admissible control, the
seven-component backward adjoint ODE system with zero terminal conditions, explicit partial
derivatives of the Pontryagin Hamiltonian, and the complete bang-bang and singular-arc optimality
characterization, proved under standard Lean axioms.

## Main declarations

- `EffectivenessWeights`, `sampleEffectivenessWeights`: balancing cost factors `b : Fin 9 → ℝ` and
  exponential discount parameter `sigma : ℝ`, together with a positive parameter witness.
- `effectivenessCoeff`, `effectivenessLagrangian`, `effectivenessLagrangian_eq_sum_coeff`,
  `effectivenessObj`, `effectivenessObj_eq_lagrangeFunctional`, `effectivenessObj_eq_bolzaCost`:
  effectiveness integrand and objective functional over Carathéodory trajectories.
- `effectivenessLagrangian_combo_eq`, `convexOn_effectivenessLagrangian`,
  `convexOn_controlBox_effectivenessLagrangian`, `concaveOn_effectivenessLagrangian`,
  `concaveOn_controlBox_effectivenessLagrangian`, `exists_optimal_effectivenessControl`: control
  affinity, convexity/concavity, and existence of an optimal control maximizing `effectivenessObj`.
- `effectivenessHamiltonian`, `effectivenessStateGrad`, `effectivenessLagrangian_sub_decomp`,
  `effectivenessAdjointRHS`, `effectivenessAdjointTraj`, `effectivenessAdjointTraj_terminal`,
  `ae_hasDerivAt_effectivenessAdjointTraj`, `ae_hasDerivAt_effectivenessAdjointTraj_coords`:
  Pontryagin Hamiltonian, bilinear Lagrangian increment identity, and backward adjoint system.
- `effectivenessSwitch`, `effectivenessSwitch_apply_0`..`effectivenessSwitch_apply_8`,
  `hasDerivAt_effectivenessHamiltonian_coord`, `charac_effectivenessOptimalControl`,
  `effectivenessOptimalControl_singular_conditions`, `witness_effectivenessOptimalControl`:
  switching functions, Pontryagin bang-bang and singular-arc optimality characterization, explicit
  nine-control singular optimality conditions, and non-vacuous positive-effectiveness witness.

## Source correspondence

- `Optimal_Control_Max.tex` (Section 3.3, lines 872–1110):
  `\eqref{objective2}` (`effectivenessLagrangian`, `effectivenessObj`), Lemma `\label{convex2}`
  (`effectivenessLagrangian_combo_eq`, `convexOn_effectivenessLagrangian`,
  `concaveOn_effectivenessLagrangian`), `\eqref{optimiz2}` (`exists_optimal_effectivenessControl`),
  `\eqref{hamilton1}` (`effectivenessHamiltonian`), Theorem `\label{characTheoContr2}`,
  `\eqref{effectivenessCond}`, `\eqref{adjointSyst2}`, and `\eqref{partialHu1}`
  (`effectivenessAdjointTraj`, `ae_hasDerivAt_effectivenessAdjointTraj_coords`,
  `effectivenessSwitch`, `charac_effectivenessOptimalControl`,
  `effectivenessOptimalControl_singular_conditions`).

## Formalization Notes

- Uses the control upper bound `uMax ≤ 1 / 4` carried by `CovidParams` to ensure orthant and
  mass-simplex invariance of state trajectories; all statements and formulas of Section 3.3 hold
  verbatim without mathematical modification.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2505_18209

private lemma sum_fin7_eff {α : Type*} [AddCommMonoid α] (f : Fin 7 → α) :
    ∑ i : Fin 7, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) = _; simp only [add_assoc]

private lemma sum_fin9_eff {α : Type*} [AddCommMonoid α] (f : Fin 9 → α) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) = _
  simp only [add_assoc]

/-! ### Effectiveness weights, Lagrangian, and objective functional -/

section ObjectiveAndExistence

/-- Balancing weight factors `b : Fin 9 → ℝ` and temporal discount parameter `sigma : ℝ` for the
effectiveness objective functional. -/
structure EffectivenessWeights where
  /-- Balancing weight factors `b₁, …, b₉` associated with the nine intervention controls. -/
  b : Fin 9 → ℝ
  /-- Exponential temporal scaling parameter `σ`. -/
  sigma : ℝ

/-- Concrete positive effectiveness weights with `b_k = 1` for all `k` and `σ = 1 / 10`. -/
noncomputable def sampleEffectivenessWeights : EffectivenessWeights :=
  ⟨fun _ ↦ 1, 1 / 10⟩

lemma sampleEffectivenessWeights_def :
    sampleEffectivenessWeights = ⟨fun _ ↦ 1, 1 / 10⟩ := by rfl

@[simp, grind =]
lemma sampleEffectivenessWeights_b (k : Fin 9) : sampleEffectivenessWeights.b k = 1 := by rfl

@[simp, grind =]
lemma sampleEffectivenessWeights_sigma : sampleEffectivenessWeights.sigma = 1 / 10 := by rfl

/-- Undiscounted state-dependent control coefficients `(b₁ S, b₂ S, b₃(S+R), b₄(S+R), b₅(S+R),
b₆(E+I_a), b₇ I_s, b₈ I_s, b₉ H)` in the effectiveness integrand. -/
def effectivenessCoeff (b : Fin 9 → ℝ) (x : EuclideanSpace ℝ (Fin 7)) : Fin 9 → ℝ :=
  ![b 0 * x 0, b 1 * x 0, b 2 * (x 0 + x 5), b 3 * (x 0 + x 5), b 4 * (x 0 + x 5),
    b 5 * (x 1 + x 2), b 6 * x 3, b 7 * x 3, b 8 * x 4]

lemma effectivenessCoeff_def (b : Fin 9 → ℝ) (x : EuclideanSpace ℝ (Fin 7)) :
    effectivenessCoeff b x =
      ![b 0 * x 0, b 1 * x 0, b 2 * (x 0 + x 5), b 3 * (x 0 + x 5), b 4 * (x 0 + x 5),
        b 5 * (x 1 + x 2), b 6 * x 3, b 7 * x 3, b 8 * x 4] := by rfl

@[simp, grind =] lemma effectivenessCoeff_apply_0 (b : Fin 9 → ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) : effectivenessCoeff b x 0 = b 0 * x 0 := by rfl
@[simp, grind =] lemma effectivenessCoeff_apply_1 (b : Fin 9 → ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) : effectivenessCoeff b x 1 = b 1 * x 0 := by rfl
@[simp, grind =] lemma effectivenessCoeff_apply_2 (b : Fin 9 → ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) : effectivenessCoeff b x 2 = b 2 * (x 0 + x 5) := by rfl
@[simp, grind =] lemma effectivenessCoeff_apply_3 (b : Fin 9 → ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) : effectivenessCoeff b x 3 = b 3 * (x 0 + x 5) := by rfl
@[simp, grind =] lemma effectivenessCoeff_apply_4 (b : Fin 9 → ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) : effectivenessCoeff b x 4 = b 4 * (x 0 + x 5) := by rfl
@[simp, grind =] lemma effectivenessCoeff_apply_5 (b : Fin 9 → ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) : effectivenessCoeff b x 5 = b 5 * (x 1 + x 2) := by rfl
@[simp, grind =] lemma effectivenessCoeff_apply_6 (b : Fin 9 → ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) : effectivenessCoeff b x 6 = b 6 * x 3 := by rfl
@[simp, grind =] lemma effectivenessCoeff_apply_7 (b : Fin 9 → ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) : effectivenessCoeff b x 7 = b 7 * x 3 := by rfl
@[simp, grind =] lemma effectivenessCoeff_apply_8 (b : Fin 9 → ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) : effectivenessCoeff b x 8 = b 8 * x 4 := by rfl

/-- Discounted effectiveness Lagrangian `((b₁ u₁ + b₂ u₂) S + (b₃ u₃ + b₄ u₄ + b₅ u₅)(S + R) +
b₆ u₆ (E + I_a) + (b₇ u₇ + b₈ u₈) I_s + b₉ u₉ H) exp(-σ t)`. -/
noncomputable def effectivenessLagrangian (w : EffectivenessWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) : ℝ :=
  ((w.b 0 * u 0 + w.b 1 * u 1) * x 0 +
    (w.b 2 * u 2 + w.b 3 * u 3 + w.b 4 * u 4) * (x 0 + x 5) +
    w.b 5 * u 5 * (x 1 + x 2) +
    (w.b 6 * u 6 + w.b 7 * u 7) * x 3 +
    w.b 8 * u 8 * x 4) * Real.exp (-w.sigma * t)

lemma effectivenessLagrangian_def (w : EffectivenessWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    effectivenessLagrangian w t x u =
      ((w.b 0 * u 0 + w.b 1 * u 1) * x 0 +
        (w.b 2 * u 2 + w.b 3 * u 3 + w.b 4 * u 4) * (x 0 + x 5) +
        w.b 5 * u 5 * (x 1 + x 2) +
        (w.b 6 * u 6 + w.b 7 * u 7) * x 3 +
        w.b 8 * u 8 * x 4) * Real.exp (-w.sigma * t) := by rfl

@[simp, grind =]
lemma effectivenessLagrangian_apply (w : EffectivenessWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    effectivenessLagrangian w t x u =
      ((w.b 0 * u 0 + w.b 1 * u 1) * x 0 +
        (w.b 2 * u 2 + w.b 3 * u 3 + w.b 4 * u 4) * (x 0 + x 5) +
        w.b 5 * u 5 * (x 1 + x 2) +
        (w.b 6 * u 6 + w.b 7 * u 7) * x 3 +
        w.b 8 * u 8 * x 4) * Real.exp (-w.sigma * t) := by rfl

/-- Control-linear expansion of `effectivenessLagrangian` in terms of `effectivenessCoeff`. -/
theorem effectivenessLagrangian_eq_sum_coeff (w : EffectivenessWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    effectivenessLagrangian w t x u =
      (∑ k : Fin 9, effectivenessCoeff w.b x k * u k) * Real.exp (-w.sigma * t) := by
  rw [effectivenessLagrangian_apply, sum_fin9_eff]
  simp only [effectivenessCoeff_apply_0, effectivenessCoeff_apply_1, effectivenessCoeff_apply_2,
    effectivenessCoeff_apply_3, effectivenessCoeff_apply_4, effectivenessCoeff_apply_5,
    effectivenessCoeff_apply_6, effectivenessCoeff_apply_7, effectivenessCoeff_apply_8]
  ring

/-- The effectiveness Lagrangian vanishes at zero control. -/
theorem effectivenessLagrangian_zero_control (w : EffectivenessWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) : effectivenessLagrangian w t x 0 = 0 := by
  simp [effectivenessLagrangian_apply]

/-- Scalar homogeneity of `effectivenessLagrangian` with respect to the control vector `u`. -/
theorem effectivenessLagrangian_smul_control (w : EffectivenessWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) (c : ℝ) (u : Fin 9 → ℝ) :
    effectivenessLagrangian w t x (c • u) = c * effectivenessLagrangian w t x u := by
  simp only [effectivenessLagrangian_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Additivity of `effectivenessLagrangian` with respect to the control vector `u`. -/
theorem effectivenessLagrangian_add_control (w : EffectivenessWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) (u₁ u₂ : Fin 9 → ℝ) :
    effectivenessLagrangian w t x (u₁ + u₂) =
      effectivenessLagrangian w t x u₁ + effectivenessLagrangian w t x u₂ := by
  simp only [effectivenessLagrangian_apply, Pi.add_apply]; ring

/-- Subtractivity of `effectivenessLagrangian` with respect to the control vector `u`. -/
theorem effectivenessLagrangian_sub_control (w : EffectivenessWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) (u₁ u₂ : Fin 9 → ℝ) :
    effectivenessLagrangian w t x (u₁ - u₂) =
      effectivenessLagrangian w t x u₁ - effectivenessLagrangian w t x u₂ := by
  simp only [effectivenessLagrangian_apply, Pi.sub_apply]; ring

/-- Effectiveness objective functional `J₂(u)` integrated over `[0, T]` along the unique
Carathéodory state trajectory `covidTraj p hT x₀ u hu`. -/
noncomputable def effectivenessObj (p : CovidParams) (w : EffectivenessWeights) {T : ℝ}
    (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) : ℝ :=
  ∫ t in (0 : ℝ)..T, effectivenessLagrangian w t (covidTraj p hT x₀ u hu t) (u t)

lemma effectivenessObj_def (p : CovidParams) (w : EffectivenessWeights) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    effectivenessObj p w hT x₀ u hu =
      ∫ t in (0 : ℝ)..T, effectivenessLagrangian w t (covidTraj p hT x₀ u hu t) (u t) := by rfl

@[simp, grind =]
lemma effectivenessObj_apply (p : CovidParams) (w : EffectivenessWeights) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    effectivenessObj p w hT x₀ u hu =
      ∫ t in (0 : ℝ)..T, effectivenessLagrangian w t (covidTraj p hT x₀ u hu t) (u t) := by rfl

/-- Identification of `effectivenessObj` with `lagrangeFunctional`. -/
theorem effectivenessObj_eq_lagrangeFunctional (p : CovidParams) (w : EffectivenessWeights)
    {T : ℝ} (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    effectivenessObj p w hT x₀ u hu =
      lagrangeFunctional (effectivenessLagrangian w) 0 T (covidTraj p hT x₀ u hu) u := by
  rw [effectivenessObj_apply, lagrangeFunctional_apply]

/-- Identification of `effectivenessObj` with `Dynamics.bolzaCost` at zero terminal payoff. -/
theorem effectivenessObj_eq_bolzaCost (p : CovidParams) (w : EffectivenessWeights) {T : ℝ}
    (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    effectivenessObj p w hT x₀ u hu =
      Dynamics.bolzaCost (effectivenessLagrangian w) 0 0 T (covidTraj p hT x₀ u hu) u := by
  simp [Dynamics.bolzaCost_apply]

/-- Exact affine combination identity `L₂(t, x, α v + (1 - α) z) = α L₂(t, x, v) +
(1 - α) L₂(t, x, z)` in the control variable `u`. -/
theorem effectivenessLagrangian_combo_eq (w : EffectivenessWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) (α : ℝ) (v z : Fin 9 → ℝ) :
    effectivenessLagrangian w t x (α • v + (1 - α) • z) =
      α * effectivenessLagrangian w t x v + (1 - α) * effectivenessLagrangian w t x z := by
  rw [effectivenessLagrangian_add_control, effectivenessLagrangian_smul_control,
    effectivenessLagrangian_smul_control]

/-- Convexity of the effectiveness integrand `u ↦ effectivenessLagrangian w t x u` on `Set.univ`. -/
theorem convexOn_effectivenessLagrangian (w : EffectivenessWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) : ConvexOn ℝ univ (effectivenessLagrangian w t x) := by
  refine ⟨convex_univ, fun v _ z _ a b _ _ hab ↦ ?_⟩
  have hb : b = 1 - a := eq_sub_of_add_eq' hab
  rw [hb, effectivenessLagrangian_combo_eq, smul_eq_mul, smul_eq_mul]

/-- Convexity of the effectiveness integrand on `controlBox uMax`. -/
theorem convexOn_controlBox_effectivenessLagrangian (w : EffectivenessWeights) (uMax t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) :
    ConvexOn ℝ (controlBox uMax) (effectivenessLagrangian w t x) :=
  (convexOn_effectivenessLagrangian w t x).subset (subset_univ _) (convex_controlBox uMax)

/-- Concavity of the effectiveness integrand `u ↦ effectivenessLagrangian w t x u` on `Set.univ`. -/
theorem concaveOn_effectivenessLagrangian (w : EffectivenessWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) : ConcaveOn ℝ univ (effectivenessLagrangian w t x) := by
  refine ⟨convex_univ, fun v _ z _ a b _ _ hab ↦ ?_⟩
  have hb : b = 1 - a := eq_sub_of_add_eq' hab
  rw [hb, effectivenessLagrangian_combo_eq, smul_eq_mul, smul_eq_mul]

/-- Concavity of the effectiveness integrand on `controlBox uMax`. -/
theorem concaveOn_controlBox_effectivenessLagrangian (w : EffectivenessWeights) (uMax t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) :
    ConcaveOn ℝ (controlBox uMax) (effectivenessLagrangian w t x) :=
  (concaveOn_effectivenessLagrangian w t x).subset (subset_univ _) (convex_controlBox uMax)

private lemma contDiff_effectivenessLagrangian (w : EffectivenessWeights) :
    ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 7) × (Fin 9 → ℝ) ↦
      effectivenessLagrangian w q.1 q.2.1 q.2.2) := by
  have ht : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 7) × (Fin 9 → ℝ) ↦ q.1) :=
    contDiff_fst
  have hx (i : Fin 7) :
      ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 7) × (Fin 9 → ℝ) ↦ q.2.1 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 7) i).contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hu (k : Fin 9) :
      ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 7) × (Fin 9 → ℝ) ↦ q.2.2 k) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 9 ↦ ℝ) k).contDiff.comp
      (contDiff_snd.comp contDiff_snd)
  simp_rw [effectivenessLagrangian_apply]
  fun_prop

/-- **Existence of an optimal effectiveness control.** For any model parameters `p`, effectiveness
weights `w`, horizon `T ≥ 0`, and initial state `x₀` in the mass simplex `ODE.massSimplex (Fin 7)
p.N`, there exists an admissible control `uStar` maximizing `effectivenessObj p w hT x₀`. -/
theorem exists_optimal_effectivenessControl (p : CovidParams) (w : EffectivenessWeights)
    {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N) :
    ∃ (uStar : ℝ → (Fin 9 → ℝ)) (huStar : IsAdmissibleControl p.uMax T uStar),
      ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl p.uMax T u),
        effectivenessObj p w hT x₀ u hu.1 ≤ effectivenessObj p w hT x₀ uStar huStar.1 := by
  rcases eq_or_lt_of_le hT with rfl | _
  · refine ⟨0, IsAdmissibleControl.zero p.huMax0, fun u hu ↦ ?_⟩
    simp [effectivenessObj_apply]
  · let F₀ : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7) :=
      fun x ↦ covidDrift p (ODE.clampCube p.hN.le x)
    let F : Fin 9 → EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7) :=
      fun k x ↦ covidControlCol p (ODE.clampCube p.hN.le x) k
    have hclamp_lip : LocallyLipschitz (ODE.clampCube (ι := Fin 7) p.hN.le) :=
      (ODE.lipschitzWith_one_clampCube p.hN.le).locallyLipschitz
    have hF₀ : LocallyLipschitz F₀ := (locallyLipschitz_covidDrift p).comp hclamp_lip
    have hF : ∀ k, LocallyLipschitz (F k) :=
      fun k ↦ (locallyLipschitz_covidControlCol p k).comp hclamp_lip
    let M : ℝ := covidDriftBound p * p.N
    have hM_nn : 0 ≤ M := mul_nonneg (covidDriftBound_nonneg p) p.hN.le
    have hF₀_lin : ∀ x, ‖F₀ x‖ ≤ M * (1 + ‖x‖) := fun x ↦
      (norm_covidDrift_le_linear (ODE.clampCube_mem_boxCube p.hN.le x)).trans
        (by nlinarith [hM_nn, norm_nonneg x])
    have hF_lin : ∀ k x, ‖F k x‖ ≤ M * (1 + ‖x‖) := fun k x ↦ by
      have h1 : ‖F k x‖ ≤ M := norm_covidControlCol_le_on_boxCube
        (ODE.clampCube_mem_boxCube p.hN.le x) k
      exact h1.trans (by nlinarith [hM_nn, norm_nonneg x])
    have hadm_of_ctrl : ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl p.uMax T u),
        IsControlAffineAdmissible x₀ T (controlBox p.uMax) F₀ F
          (covidTraj p hT x₀ u hu.1) u := fun u hu ↦ by
      rw [isControlAffineAdmissible_iff]
      refine ⟨hu.1, hu.2, continuousOn_covidTraj p hT x₀ u hu.1, fun t ht ↦ ?_⟩
      rw [covidTraj_eq_add_intervalIntegral p hT hx₀ hu t ht]
      congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hbox := covidTraj_mem_boxCube p hT hx₀ hu.1 s hsT
      dsimp only [F₀, F]
      rw [ODE.clampCube_eq_self p.hN.le hbox, ← covidField_eq_affine_sum]
    obtain ⟨yStar, uStar, hadmStar, hOpt⟩ :=
      exists_optimalControl_controlAffine_max_of_linearGrowth hT
        (isCompact_controlBox p.uMax) (convex_controlBox p.uMax)
        ⟨0, zero_mem_controlBox p.huMax0⟩ hF₀ hF hM_nn hF₀_lin hF_lin x₀
        (contDiff_effectivenessLagrangian w)
        (fun t _ x ↦ concaveOn_controlBox_effectivenessLagrangian w p.uMax t x)
        (φ := 0) continuous_const
    obtain ⟨huStar_meas, huStar_mem, hyStar_cont, hyStar_sol⟩ :=
      isControlAffineAdmissible_iff.mp hadmStar
    have huStar : IsAdmissibleControl p.uMax T uStar := ⟨huStar_meas, huStar_mem⟩
    have hyStar_eq : EqOn yStar (covidTraj p hT x₀ uStar huStar.1) (Icc 0 T) := by
      refine (isCaratheodoryLipschitzOn_clampedCovidField p hT
        huStar.1).eqOn_forwardSol_of_eq_add_intervalIntegral hyStar_cont fun t ht ↦ ?_
      rw [hyStar_sol t ht]; congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp huStar.2] with s hsu hst
      rw [uIoc_of_le ht.1] at hst
      have hsT : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
      dsimp only [F₀, F]
      rw [← covidField_eq_affine_sum, clampedCovidField_def,
        clampControl_eq_self p.huMax0 (hsu hsT)]
    refine ⟨uStar, huStar, fun u hu ↦ ?_⟩
    have hle := hOpt (covidTraj p hT x₀ u hu.1) u (hadm_of_ctrl u hu)
    have hbolza_eq : Dynamics.bolzaCost (effectivenessLagrangian w) 0 0 T yStar uStar =
        effectivenessObj p w hT x₀ uStar huStar.1 := by
      rw [Dynamics.bolzaCost_apply, Pi.zero_apply, add_zero, effectivenessObj_apply]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT] at ht; rw [hyStar_eq ht]
    rwa [← effectivenessObj_eq_bolzaCost, hbolza_eq] at hle

end ObjectiveAndExistence

/-! ### Pontryagin Hamiltonian, state gradient, and seven-component adjoint system -/

section HamiltonianAndAdjoint

/-- Pontryagin Hamiltonian `H(t, x, α, u) = L₂(t, x, u) + ⟪α, covidField p x u⟫` for the
effectiveness maximization problem. -/
noncomputable def effectivenessHamiltonian (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) : ℝ :=
  Dynamics.pontryaginHamiltonian (fun _ z v ↦ covidField p z v) (effectivenessLagrangian w) t x α u

lemma effectivenessHamiltonian_def (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    effectivenessHamiltonian p w t x α u =
      Dynamics.pontryaginHamiltonian (fun _ z v ↦ covidField p z v)
        (effectivenessLagrangian w) t x α u := by rfl

@[simp, grind =]
lemma effectivenessHamiltonian_apply (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    effectivenessHamiltonian p w t x α u =
      effectivenessLagrangian w t x u + ⟪α, covidField p x u⟫ := by
  change Dynamics.pontryaginHamiltonian _ _ t x α u = _
  rw [Dynamics.pontryaginHamiltonian_apply]

/-- Coordinate sum representation `(∑ i, α i * covidField p x u i) +
effectivenessLagrangian w t x u` of `effectivenessHamiltonian`. -/
theorem effectivenessHamiltonian_euclid_eq (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    effectivenessHamiltonian p w t x α u =
      (∑ i : Fin 7, α i * covidField p x u i) + effectivenessLagrangian w t x u := by
  rw [effectivenessHamiltonian_def, pontryaginHamiltonian_euclid_eq, add_comm]

/-- Spatial gradient `∇_x L₂(t, x, u)` of `effectivenessLagrangian` on
`EuclideanSpace ℝ (Fin 7)`. -/
noncomputable def effectivenessStateGrad (w : EffectivenessWeights) (t : ℝ) (u : Fin 9 → ℝ) :
    EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 ![
    (w.b 0 * u 0 + w.b 1 * u 1 + w.b 2 * u 2 + w.b 3 * u 3 + w.b 4 * u 4) *
      Real.exp (-w.sigma * t),
    w.b 5 * u 5 * Real.exp (-w.sigma * t),
    w.b 5 * u 5 * Real.exp (-w.sigma * t),
    (w.b 6 * u 6 + w.b 7 * u 7) * Real.exp (-w.sigma * t),
    w.b 8 * u 8 * Real.exp (-w.sigma * t),
    (w.b 2 * u 2 + w.b 3 * u 3 + w.b 4 * u 4) * Real.exp (-w.sigma * t),
    0
  ]

lemma effectivenessStateGrad_def (w : EffectivenessWeights) (t : ℝ) (u : Fin 9 → ℝ) :
    effectivenessStateGrad w t u =
      WithLp.toLp 2 ![
        (w.b 0 * u 0 + w.b 1 * u 1 + w.b 2 * u 2 + w.b 3 * u 3 + w.b 4 * u 4) *
          Real.exp (-w.sigma * t),
        w.b 5 * u 5 * Real.exp (-w.sigma * t),
        w.b 5 * u 5 * Real.exp (-w.sigma * t),
        (w.b 6 * u 6 + w.b 7 * u 7) * Real.exp (-w.sigma * t),
        w.b 8 * u 8 * Real.exp (-w.sigma * t),
        (w.b 2 * u 2 + w.b 3 * u 3 + w.b 4 * u 4) * Real.exp (-w.sigma * t),
        0
      ] := by rfl

@[simp, grind =] lemma effectivenessStateGrad_apply_0 (w : EffectivenessWeights) (t : ℝ)
    (u : Fin 9 → ℝ) : effectivenessStateGrad w t u 0 =
    (w.b 0 * u 0 + w.b 1 * u 1 + w.b 2 * u 2 + w.b 3 * u 3 + w.b 4 * u 4) *
      Real.exp (-w.sigma * t) := by rfl
@[simp, grind =] lemma effectivenessStateGrad_apply_1 (w : EffectivenessWeights) (t : ℝ)
    (u : Fin 9 → ℝ) : effectivenessStateGrad w t u 1 =
    w.b 5 * u 5 * Real.exp (-w.sigma * t) := by rfl
@[simp, grind =] lemma effectivenessStateGrad_apply_2 (w : EffectivenessWeights) (t : ℝ)
    (u : Fin 9 → ℝ) : effectivenessStateGrad w t u 2 =
    w.b 5 * u 5 * Real.exp (-w.sigma * t) := by rfl
@[simp, grind =] lemma effectivenessStateGrad_apply_3 (w : EffectivenessWeights) (t : ℝ)
    (u : Fin 9 → ℝ) : effectivenessStateGrad w t u 3 =
    (w.b 6 * u 6 + w.b 7 * u 7) * Real.exp (-w.sigma * t) := by rfl
@[simp, grind =] lemma effectivenessStateGrad_apply_4 (w : EffectivenessWeights) (t : ℝ)
    (u : Fin 9 → ℝ) : effectivenessStateGrad w t u 4 =
    w.b 8 * u 8 * Real.exp (-w.sigma * t) := by rfl
@[simp, grind =] lemma effectivenessStateGrad_apply_5 (w : EffectivenessWeights) (t : ℝ)
    (u : Fin 9 → ℝ) : effectivenessStateGrad w t u 5 =
    (w.b 2 * u 2 + w.b 3 * u 3 + w.b 4 * u 4) * Real.exp (-w.sigma * t) := by rfl
@[simp, grind =] lemma effectivenessStateGrad_apply_6 (w : EffectivenessWeights) (t : ℝ)
    (u : Fin 9 → ℝ) : effectivenessStateGrad w t u 6 = 0 := by rfl

private lemma effectivenessStateGrad_sub (w : EffectivenessWeights) (t : ℝ) (u₁ u₀ : Fin 9 → ℝ) :
    effectivenessStateGrad w t (u₁ - u₀) =
      effectivenessStateGrad w t u₁ - effectivenessStateGrad w t u₀ := by
  ext i; fin_cases i <;> simp <;> ring

private lemma effectivenessStateGrad_smul (w : EffectivenessWeights) (t c : ℝ) (u : Fin 9 → ℝ) :
    effectivenessStateGrad w t (c • u) = c • effectivenessStateGrad w t u := by
  ext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring

/-- Exact duality `⟪effectivenessStateGrad w t u, x⟫ = effectivenessLagrangian w t x u`. -/
theorem inner_effectivenessStateGrad_eq (w : EffectivenessWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    inner ℝ (effectivenessStateGrad w t u) x = effectivenessLagrangian w t x u := by
  rw [PiLp.inner_apply, sum_fin7_eff, effectivenessLagrangian_apply]
  simp only [RCLike.inner_apply, conj_trivial, effectivenessStateGrad_apply_0,
    effectivenessStateGrad_apply_1, effectivenessStateGrad_apply_2, effectivenessStateGrad_apply_3,
    effectivenessStateGrad_apply_4, effectivenessStateGrad_apply_5, effectivenessStateGrad_apply_6]
  ring

/-- Exact bilinear increment identity decomposing `effectivenessLagrangian w t x₁ u₁ -
effectivenessLagrangian w t x₀ u₀` into state, control, and second-order cross variations. -/
theorem effectivenessLagrangian_sub_decomp (w : EffectivenessWeights) (t : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin 7)) (u₀ u₁ : Fin 9 → ℝ) :
    effectivenessLagrangian w t x₁ u₁ - effectivenessLagrangian w t x₀ u₀ =
      inner ℝ (effectivenessStateGrad w t u₀) (x₁ - x₀) +
        effectivenessLagrangian w t x₀ (u₁ - u₀) +
        inner ℝ (effectivenessStateGrad w t (u₁ - u₀)) (x₁ - x₀) := by
  rw [← inner_effectivenessStateGrad_eq w t x₁ u₁, ← inner_effectivenessStateGrad_eq w t x₀ u₀,
    ← inner_effectivenessStateGrad_eq w t x₀ (u₁ - u₀), effectivenessStateGrad_sub]
  simp only [inner_sub_left, inner_sub_right]; ring

private lemma continuous_effectivenessStateGrad (w : EffectivenessWeights) :
    Continuous (fun q : ℝ × (Fin 9 → ℝ) ↦ effectivenessStateGrad w q.1 q.2) := by
  have ht : Continuous (fun q : ℝ × (Fin 9 → ℝ) ↦ q.1) := continuous_fst
  have hu (k : Fin 9) : Continuous (fun q : ℝ × (Fin 9 → ℝ) ↦ q.2 k) :=
    (continuous_apply k).comp continuous_snd
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 7 ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ ?_)
  fin_cases i
  · change Continuous fun q : ℝ × (Fin 9 → ℝ) ↦ effectivenessStateGrad w q.1 q.2 0
    simp only [effectivenessStateGrad_apply_0]; fun_prop
  · change Continuous fun q : ℝ × (Fin 9 → ℝ) ↦ effectivenessStateGrad w q.1 q.2 1
    simp only [effectivenessStateGrad_apply_1]; fun_prop
  · change Continuous fun q : ℝ × (Fin 9 → ℝ) ↦ effectivenessStateGrad w q.1 q.2 2
    simp only [effectivenessStateGrad_apply_2]; fun_prop
  · change Continuous fun q : ℝ × (Fin 9 → ℝ) ↦ effectivenessStateGrad w q.1 q.2 3
    simp only [effectivenessStateGrad_apply_3]; fun_prop
  · change Continuous fun q : ℝ × (Fin 9 → ℝ) ↦ effectivenessStateGrad w q.1 q.2 4
    simp only [effectivenessStateGrad_apply_4]; fun_prop
  · change Continuous fun q : ℝ × (Fin 9 → ℝ) ↦ effectivenessStateGrad w q.1 q.2 5
    simp only [effectivenessStateGrad_apply_5]; fun_prop
  · change Continuous fun q : ℝ × (Fin 9 → ℝ) ↦ effectivenessStateGrad w q.1 q.2 6
    simp only [effectivenessStateGrad_apply_6]; fun_prop

/-- Integrability of `t ↦ effectivenessStateGrad w t (u t)` on `Icc 0 T` for any admissible
control `u`. -/
theorem integrableOn_effectivenessStateGrad (p : CovidParams) (w : EffectivenessWeights) (T : ℝ)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    IntegrableOn (fun t ↦ effectivenessStateGrad w t (u t)) (Icc 0 T) := by
  have hK : IsCompact (Icc 0 T ×ˢ controlBox p.uMax) :=
    isCompact_Icc.prod (isCompact_controlBox p.uMax)
  obtain ⟨C, hC⟩ :=
    hK.exists_bound_of_continuousOn (continuous_effectivenessStateGrad w).continuousOn
  refine (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)).mono'
    ((continuous_effectivenessStateGrad w).comp_aestronglyMeasurable
      ((continuousOn_id.aestronglyMeasurable measurableSet_Icc).prodMk hu.1)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hu.2] with t ht htu
  exact hC (t, u t) ⟨ht, htu⟩

/-- Right-hand side vector field of the seven-component effectiveness adjoint ODE system. -/
noncomputable def effectivenessAdjointRHS (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 ![
    (α 0 - α 1) / p.N * (1 - u 0 + u 1 - u 2 - u 3 - u 4) * covidForce p x -
      (w.b 0 * u 0 + w.b 1 * u 1 + w.b 2 * u 2 + w.b 3 * u 3 + w.b 4 * u 4) *
        Real.exp (-w.sigma * t),
    (α 1 - α 2) * (1 - u 5) * p.tauEIa - w.b 5 * u 5 * Real.exp (-w.sigma * t),
    (α 0 - α 1) * x 0 / p.N * (1 - u 0 + u 1 - u 2 - u 3 - u 4) * p.zetaIaS +
      (1 - u 5) * ((α 2 - α 3) * p.tauIaIs + (α 2 - α 5) * p.tauIaR) -
      w.b 5 * u 5 * Real.exp (-w.sigma * t),
    (α 0 - α 1) * x 0 / p.N * (1 - u 0 + u 1 - u 2 - u 3 - u 4) * p.zetaIsS +
      (1 - u 6 - u 7) *
        ((α 3 - α 5) * p.tauIsR + (α 3 - α 4) * p.tauIsH + (α 3 - α 6) * p.tauIsD) -
      (w.b 6 * u 6 + w.b 7 * u 7) * Real.exp (-w.sigma * t),
    (α 0 - α 1) * x 0 / p.N * (1 - u 0 + u 1 - u 2 - u 3 - u 4) * p.zetaHS +
      (1 - u 8) * (α 4 - α 6) * p.tauHD + u 8 * (α 4 - α 5) * p.tauHR -
      w.b 8 * u 8 * Real.exp (-w.sigma * t),
    (α 5 - α 0) * (1 - u 2 - u 3 - u 4) * p.tauRS -
      (w.b 2 * u 2 + w.b 3 * u 3 + w.b 4 * u 4) * Real.exp (-w.sigma * t),
    0
  ]

lemma effectivenessAdjointRHS_def (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    effectivenessAdjointRHS p w t x α u =
      WithLp.toLp 2 ![
        (α 0 - α 1) / p.N * (1 - u 0 + u 1 - u 2 - u 3 - u 4) * covidForce p x -
          (w.b 0 * u 0 + w.b 1 * u 1 + w.b 2 * u 2 + w.b 3 * u 3 + w.b 4 * u 4) *
            Real.exp (-w.sigma * t),
        (α 1 - α 2) * (1 - u 5) * p.tauEIa - w.b 5 * u 5 * Real.exp (-w.sigma * t),
        (α 0 - α 1) * x 0 / p.N * (1 - u 0 + u 1 - u 2 - u 3 - u 4) * p.zetaIaS +
          (1 - u 5) * ((α 2 - α 3) * p.tauIaIs + (α 2 - α 5) * p.tauIaR) -
          w.b 5 * u 5 * Real.exp (-w.sigma * t),
        (α 0 - α 1) * x 0 / p.N * (1 - u 0 + u 1 - u 2 - u 3 - u 4) * p.zetaIsS +
          (1 - u 6 - u 7) *
            ((α 3 - α 5) * p.tauIsR + (α 3 - α 4) * p.tauIsH + (α 3 - α 6) * p.tauIsD) -
          (w.b 6 * u 6 + w.b 7 * u 7) * Real.exp (-w.sigma * t),
        (α 0 - α 1) * x 0 / p.N * (1 - u 0 + u 1 - u 2 - u 3 - u 4) * p.zetaHS +
          (1 - u 8) * (α 4 - α 6) * p.tauHD + u 8 * (α 4 - α 5) * p.tauHR -
          w.b 8 * u 8 * Real.exp (-w.sigma * t),
        (α 5 - α 0) * (1 - u 2 - u 3 - u 4) * p.tauRS -
          (w.b 2 * u 2 + w.b 3 * u 3 + w.b 4 * u 4) * Real.exp (-w.sigma * t),
        0
      ] := by rfl

@[simp, grind =] lemma effectivenessAdjointRHS_apply_0 (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    effectivenessAdjointRHS p w t x α u 0 =
      (α 0 - α 1) / p.N * (1 - u 0 + u 1 - u 2 - u 3 - u 4) * covidForce p x -
        (w.b 0 * u 0 + w.b 1 * u 1 + w.b 2 * u 2 + w.b 3 * u 3 + w.b 4 * u 4) *
          Real.exp (-w.sigma * t) := by rfl
@[simp, grind =] lemma effectivenessAdjointRHS_apply_1 (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    effectivenessAdjointRHS p w t x α u 1 =
      (α 1 - α 2) * (1 - u 5) * p.tauEIa - w.b 5 * u 5 * Real.exp (-w.sigma * t) := by rfl
@[simp, grind =] lemma effectivenessAdjointRHS_apply_2 (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    effectivenessAdjointRHS p w t x α u 2 =
      (α 0 - α 1) * x 0 / p.N * (1 - u 0 + u 1 - u 2 - u 3 - u 4) * p.zetaIaS +
        (1 - u 5) * ((α 2 - α 3) * p.tauIaIs + (α 2 - α 5) * p.tauIaR) -
        w.b 5 * u 5 * Real.exp (-w.sigma * t) := by rfl
@[simp, grind =] lemma effectivenessAdjointRHS_apply_3 (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    effectivenessAdjointRHS p w t x α u 3 =
      (α 0 - α 1) * x 0 / p.N * (1 - u 0 + u 1 - u 2 - u 3 - u 4) * p.zetaIsS +
        (1 - u 6 - u 7) *
          ((α 3 - α 5) * p.tauIsR + (α 3 - α 4) * p.tauIsH + (α 3 - α 6) * p.tauIsD) -
        (w.b 6 * u 6 + w.b 7 * u 7) * Real.exp (-w.sigma * t) := by rfl
@[simp, grind =] lemma effectivenessAdjointRHS_apply_4 (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    effectivenessAdjointRHS p w t x α u 4 =
      (α 0 - α 1) * x 0 / p.N * (1 - u 0 + u 1 - u 2 - u 3 - u 4) * p.zetaHS +
        (1 - u 8) * (α 4 - α 6) * p.tauHD + u 8 * (α 4 - α 5) * p.tauHR -
        w.b 8 * u 8 * Real.exp (-w.sigma * t) := by rfl
@[simp, grind =] lemma effectivenessAdjointRHS_apply_5 (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    effectivenessAdjointRHS p w t x α u 5 =
      (α 5 - α 0) * (1 - u 2 - u 3 - u 4) * p.tauRS -
        (w.b 2 * u 2 + w.b 3 * u 3 + w.b 4 * u 4) * Real.exp (-w.sigma * t) := by rfl
@[simp, grind =] lemma effectivenessAdjointRHS_apply_6 (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    effectivenessAdjointRHS p w t x α u 6 = 0 := by rfl

/-- Identification of `-D_x f(x, u)^* α - ∇_x L₂(t, x, u)` with `effectivenessAdjointRHS`. -/
theorem neg_covidStateJacobian_adjoint_sub_effectivenessStateGrad_eq (p : CovidParams)
    (w : EffectivenessWeights) (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    -(covidStateJacobian p x u).adjoint α - effectivenessStateGrad w t u =
      effectivenessAdjointRHS p w t x α u := by
  ext i; rw [PiLp.sub_apply]
  fin_cases i
  · change -((covidStateJacobian p x u).adjoint α 0) - effectivenessStateGrad w t u 0 =
      effectivenessAdjointRHS p w t x α u 0
    rw [neg_covidStateJacobian_adjoint_apply_0, effectivenessStateGrad_apply_0,
      effectivenessAdjointRHS_apply_0]
  · change -((covidStateJacobian p x u).adjoint α 1) - effectivenessStateGrad w t u 1 =
      effectivenessAdjointRHS p w t x α u 1
    rw [neg_covidStateJacobian_adjoint_apply_1, effectivenessStateGrad_apply_1,
      effectivenessAdjointRHS_apply_1]
  · change -((covidStateJacobian p x u).adjoint α 2) - effectivenessStateGrad w t u 2 =
      effectivenessAdjointRHS p w t x α u 2
    rw [neg_covidStateJacobian_adjoint_apply_2, effectivenessStateGrad_apply_2,
      effectivenessAdjointRHS_apply_2]
  · change -((covidStateJacobian p x u).adjoint α 3) - effectivenessStateGrad w t u 3 =
      effectivenessAdjointRHS p w t x α u 3
    rw [neg_covidStateJacobian_adjoint_apply_3, effectivenessStateGrad_apply_3,
      effectivenessAdjointRHS_apply_3]
  · change -((covidStateJacobian p x u).adjoint α 4) - effectivenessStateGrad w t u 4 =
      effectivenessAdjointRHS p w t x α u 4
    rw [neg_covidStateJacobian_adjoint_apply_4, effectivenessStateGrad_apply_4,
      effectivenessAdjointRHS_apply_4]
  · change -((covidStateJacobian p x u).adjoint α 5) - effectivenessStateGrad w t u 5 =
      effectivenessAdjointRHS p w t x α u 5
    rw [neg_covidStateJacobian_adjoint_apply_5, effectivenessStateGrad_apply_5,
      effectivenessAdjointRHS_apply_5]
  · change -((covidStateJacobian p x u).adjoint α 6) - effectivenessStateGrad w t u 6 =
      effectivenessAdjointRHS p w t x α u 6
    rw [neg_covidStateJacobian_adjoint_apply_6, effectivenessStateGrad_apply_6,
      effectivenessAdjointRHS_apply_6, sub_zero]

/-- Unique Carathéodory backward adjoint trajectory `α : ℝ → EuclideanSpace ℝ (Fin 7)` on `[0, T]`
associated with the effectiveness objective and terminal condition `α(T) = 0`. -/
noncomputable def effectivenessAdjointTraj (p : CovidParams) (w : EffectivenessWeights) {T : ℝ}
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    ℝ → EuclideanSpace ℝ (Fin 7) :=
  covidAdjointTraj p hT hx₀ hu (integrableOn_effectivenessStateGrad p w T hu)

lemma effectivenessAdjointTraj_def (p : CovidParams) (w : EffectivenessWeights) {T : ℝ}
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    effectivenessAdjointTraj p w hT hx₀ hu =
      covidAdjointTraj p hT hx₀ hu (integrableOn_effectivenessStateGrad p w T hu) := by rfl

/-- Zero terminal transversality condition `α(T) = 0` for `effectivenessAdjointTraj`. -/
@[simp, grind =]
theorem effectivenessAdjointTraj_terminal (p : CovidParams) (w : EffectivenessWeights) {T : ℝ}
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    effectivenessAdjointTraj p w hT hx₀ hu T = 0 := by
  rw [effectivenessAdjointTraj_def, covidAdjointTraj_terminal]

/-- Continuity of `effectivenessAdjointTraj` on `[0, T]`. -/
theorem continuousOn_effectivenessAdjointTraj (p : CovidParams) (w : EffectivenessWeights) {T : ℝ}
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    ContinuousOn (effectivenessAdjointTraj p w hT hx₀ hu) (Icc 0 T) := by
  rw [effectivenessAdjointTraj_def]
  exact continuousOn_covidAdjointTraj p hT hx₀ hu _

/-- Almost-everywhere vector ODE satisfied by `effectivenessAdjointTraj` on `[0, T]`. -/
theorem ae_hasDerivAt_effectivenessAdjointTraj (p : CovidParams) (w : EffectivenessWeights)
    {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (effectivenessAdjointTraj p w hT hx₀ hu)
        (effectivenessAdjointRHS p w t (covidTraj p hT x₀ u hu.1 t)
          (effectivenessAdjointTraj p w hT hx₀ hu t) (u t)) t := by
  rw [effectivenessAdjointTraj_def]
  filter_upwards [ae_hasDerivAt_covidAdjointTraj p hT hx₀ hu
    (integrableOn_effectivenessStateGrad p w T hu)] with t ht
  rwa [neg_covidStateJacobian_adjoint_sub_effectivenessStateGrad_eq] at ht

/-- Explicit seven-component coordinate differential equations satisfied almost everywhere on
`[0, T]` by `effectivenessAdjointTraj`. -/
theorem ae_hasDerivAt_effectivenessAdjointTraj_coords (p : CovidParams) (w : EffectivenessWeights)
    {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    let x := covidTraj p hT x₀ u hu.1
    let α := effectivenessAdjointTraj p w hT hx₀ hu
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ α s 0)
        ((α t 0 - α t 1) / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) *
          covidForce p (x t) -
          (w.b 0 * u t 0 + w.b 1 * u t 1 + w.b 2 * u t 2 + w.b 3 * u t 3 + w.b 4 * u t 4) *
            Real.exp (-w.sigma * t)) t ∧
      HasDerivAt (fun s ↦ α s 1)
        ((α t 1 - α t 2) * (1 - u t 5) * p.tauEIa -
          w.b 5 * u t 5 * Real.exp (-w.sigma * t)) t ∧
      HasDerivAt (fun s ↦ α s 2)
        ((α t 0 - α t 1) * x t 0 / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) *
          p.zetaIaS + (1 - u t 5) * ((α t 2 - α t 3) * p.tauIaIs +
            (α t 2 - α t 5) * p.tauIaR) -
          w.b 5 * u t 5 * Real.exp (-w.sigma * t)) t ∧
      HasDerivAt (fun s ↦ α s 3)
        ((α t 0 - α t 1) * x t 0 / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) *
          p.zetaIsS + (1 - u t 6 - u t 7) *
            ((α t 3 - α t 5) * p.tauIsR + (α t 3 - α t 4) * p.tauIsH +
              (α t 3 - α t 6) * p.tauIsD) -
          (w.b 6 * u t 6 + w.b 7 * u t 7) * Real.exp (-w.sigma * t)) t ∧
      HasDerivAt (fun s ↦ α s 4)
        ((α t 0 - α t 1) * x t 0 / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) *
          p.zetaHS + (1 - u t 8) * (α t 4 - α t 6) * p.tauHD +
          u t 8 * (α t 4 - α t 5) * p.tauHR -
          w.b 8 * u t 8 * Real.exp (-w.sigma * t)) t ∧
      HasDerivAt (fun s ↦ α s 5)
        ((α t 5 - α t 0) * (1 - u t 2 - u t 3 - u t 4) * p.tauRS -
          (w.b 2 * u t 2 + w.b 3 * u t 3 + w.b 4 * u t 4) * Real.exp (-w.sigma * t)) t ∧
      HasDerivAt (fun s ↦ α s 6) 0 t := by
  intro x α
  filter_upwards [ae_hasDerivAt_effectivenessAdjointTraj p w hT hx₀ hu] with t ht
  have hc (i : Fin 7) :
      HasDerivAt (fun s ↦ α s i) (effectivenessAdjointRHS p w t (x t) (α t) (u t) i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 7) i).hasFDerivAt.comp_hasDerivAt t ht
  exact ⟨by simpa using hc 0, by simpa using hc 1, by simpa using hc 2, by simpa using hc 3,
    by simpa using hc 4, by simpa using hc 5, by simpa using hc 6⟩

end HamiltonianAndAdjoint

/-! ### Switching functions and Pontryagin bang-bang / singular characterization -/

section OptimalityCharacterization

/-- Partial derivative `∂H/∂u_k = ⟪α, covidControlCol p x k⟫ + effectivenessCoeff w.b x k *
exp(-σ t)` (switching function) of `effectivenessHamiltonian` with respect to `u_k`. -/
noncomputable def effectivenessSwitch (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (k : Fin 9) : ℝ :=
  ⟪α, covidControlCol p x k⟫ + effectivenessCoeff w.b x k * Real.exp (-w.sigma * t)

lemma effectivenessSwitch_def (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (k : Fin 9) :
    effectivenessSwitch p w t x α k =
      ⟪α, covidControlCol p x k⟫ + effectivenessCoeff w.b x k * Real.exp (-w.sigma * t) := by rfl

/-- Explicit switching function `∂H/∂u₁` for vaccination control `u 0`. -/
@[simp, grind =]
theorem effectivenessSwitch_apply_0 (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) :
    effectivenessSwitch p w t x α 0 =
      (α 0 - α 1) * x 0 / p.N * covidForce p x + w.b 0 * x 0 * Real.exp (-w.sigma * t) := by
  rw [effectivenessSwitch_def, inner_covidControlCol_0, effectivenessCoeff_apply_0]; ring

/-- Explicit switching function `∂H/∂u₂` for vaccine-adverse-effect control `u 1`. -/
@[simp, grind =]
theorem effectivenessSwitch_apply_1 (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) :
    effectivenessSwitch p w t x α 1 =
      (α 1 - α 0) * x 0 / p.N * covidForce p x + w.b 1 * x 0 * Real.exp (-w.sigma * t) := by
  rw [effectivenessSwitch_def, inner_covidControlCol_1, effectivenessCoeff_apply_1]; ring

/-- Explicit switching function `∂H/∂u₃` for control `u 2`. -/
@[simp, grind =]
theorem effectivenessSwitch_apply_2 (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) :
    effectivenessSwitch p w t x α 2 =
      (α 0 - α 1) * x 0 / p.N * covidForce p x + (α 5 - α 0) * p.tauRS * x 5 +
        w.b 2 * (x 0 + x 5) * Real.exp (-w.sigma * t) := by
  rw [effectivenessSwitch_def, inner_covidControlCol_2, effectivenessCoeff_apply_2]; ring

/-- Explicit switching function `∂H/∂u₄` for control `u 3`. -/
@[simp, grind =]
theorem effectivenessSwitch_apply_3 (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) :
    effectivenessSwitch p w t x α 3 =
      (α 0 - α 1) * x 0 / p.N * covidForce p x + (α 5 - α 0) * p.tauRS * x 5 +
        w.b 3 * (x 0 + x 5) * Real.exp (-w.sigma * t) := by
  rw [effectivenessSwitch_def, inner_covidControlCol_3, effectivenessCoeff_apply_3]; ring

/-- Explicit switching function `∂H/∂u₅` for control `u 4`. -/
@[simp, grind =]
theorem effectivenessSwitch_apply_4 (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) :
    effectivenessSwitch p w t x α 4 =
      (α 0 - α 1) * x 0 / p.N * covidForce p x + (α 5 - α 0) * p.tauRS * x 5 +
        w.b 4 * (x 0 + x 5) * Real.exp (-w.sigma * t) := by
  rw [effectivenessSwitch_def, inner_covidControlCol_4, effectivenessCoeff_apply_4]; ring

/-- Explicit switching function `∂H/∂u₆` for control `u 5`. -/
@[simp, grind =]
theorem effectivenessSwitch_apply_5 (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) :
    effectivenessSwitch p w t x α 5 =
      (α 1 - α 2) * p.tauEIa * x 1 +
        ((α 2 - α 3) * p.tauIaIs + (α 2 - α 5) * p.tauIaR) * x 2 +
        w.b 5 * (x 1 + x 2) * Real.exp (-w.sigma * t) := by
  rw [effectivenessSwitch_def, inner_covidControlCol_5, effectivenessCoeff_apply_5]

/-- Explicit switching function `∂H/∂u₇` for control `u 6`. -/
@[simp, grind =]
theorem effectivenessSwitch_apply_6 (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) :
    effectivenessSwitch p w t x α 6 =
      ((α 3 - α 4) * p.tauIsH + (α 3 - α 5) * p.tauIsR + (α 3 - α 6) * p.tauIsD) * x 3 +
        w.b 6 * x 3 * Real.exp (-w.sigma * t) := by
  rw [effectivenessSwitch_def, inner_covidControlCol_6, effectivenessCoeff_apply_6]; ring

/-- Explicit switching function `∂H/∂u₈` for control `u 7`. -/
@[simp, grind =]
theorem effectivenessSwitch_apply_7 (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) :
    effectivenessSwitch p w t x α 7 =
      ((α 3 - α 4) * p.tauIsH + (α 3 - α 5) * p.tauIsR + (α 3 - α 6) * p.tauIsD) * x 3 +
        w.b 7 * x 3 * Real.exp (-w.sigma * t) := by
  rw [effectivenessSwitch_def, inner_covidControlCol_7, effectivenessCoeff_apply_7]; ring

/-- Explicit switching function `∂H/∂u₉` for hospitalization-treatment control `u 8`. -/
@[simp, grind =]
theorem effectivenessSwitch_apply_8 (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) :
    effectivenessSwitch p w t x α 8 =
      ((α 5 - α 4) * p.tauHR + (α 4 - α 6) * p.tauHD) * x 4 +
        w.b 8 * x 4 * Real.exp (-w.sigma * t) := by
  rw [effectivenessSwitch_def, inner_covidControlCol_8, effectivenessCoeff_apply_8]

/-- Exact control-difference expansion of `effectivenessHamiltonian` via `effectivenessSwitch`. -/
theorem effectivenessHamiltonian_sub_control (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (u₁ u₀ : Fin 9 → ℝ) :
    effectivenessHamiltonian p w t x α u₁ - effectivenessHamiltonian p w t x α u₀ =
      ∑ k : Fin 9, effectivenessSwitch p w t x α k * (u₁ k - u₀ k) := by
  rw [effectivenessHamiltonian_apply, effectivenessHamiltonian_apply,
    covidField_eq_affine_sum p x u₁, covidField_eq_affine_sum p x u₀,
    inner_add_right, inner_add_right, inner_sum, inner_sum,
    effectivenessLagrangian_eq_sum_coeff w t x u₁,
    effectivenessLagrangian_eq_sum_coeff w t x u₀]
  have h1 : (∑ k : Fin 9, ⟪α, u₁ k • covidControlCol p x k⟫) -
      (∑ k : Fin 9, ⟪α, u₀ k • covidControlCol p x k⟫) =
      ∑ k : Fin 9, ⟪α, covidControlCol p x k⟫ * (u₁ k - u₀ k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, inner_smul_right]; ring
  have h2 : (∑ k : Fin 9, effectivenessCoeff w.b x k * u₁ k) * Real.exp (-w.sigma * t) -
      (∑ k : Fin 9, effectivenessCoeff w.b x k * u₀ k) * Real.exp (-w.sigma * t) =
      ∑ k : Fin 9, effectivenessCoeff w.b x k * Real.exp (-w.sigma * t) * (u₁ k - u₀ k) := by
    rw [← sub_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h3 : ∑ k : Fin 9, effectivenessSwitch p w t x α k * (u₁ k - u₀ k) =
      (∑ k : Fin 9, ⟪α, covidControlCol p x k⟫ * (u₁ k - u₀ k)) +
        ∑ k : Fin 9, effectivenessCoeff w.b x k * Real.exp (-w.sigma * t) * (u₁ k - u₀ k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [effectivenessSwitch_def]; ring
  linarith

/-- Coordinate derivative `∂H/∂u_k = effectivenessSwitch p w t x α k` of `effectivenessHamiltonian`
along control coordinate `k`. -/
theorem hasDerivAt_effectivenessHamiltonian_coord (p : CovidParams) (w : EffectivenessWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) (k : Fin 9) :
    HasDerivAt (fun r : ℝ ↦ effectivenessHamiltonian p w t x α (Function.update u k r))
      (effectivenessSwitch p w t x α k) (u k) := by
  have heq : (fun r : ℝ ↦ effectivenessHamiltonian p w t x α (Function.update u k r)) =
      fun r : ℝ ↦ effectivenessHamiltonian p w t x α u +
        effectivenessSwitch p w t x α k * (r - u k) := by
    ext r
    have hsub := effectivenessHamiltonian_sub_control p w t x α (Function.update u k r) u
    have hsum : (∑ j : Fin 9, effectivenessSwitch p w t x α j *
        (Function.update u k r j - u j)) = effectivenessSwitch p w t x α k * (r - u k) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Function.update_of_ne hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    linarith
  rw [heq]
  simpa only [mul_one] using
    (((hasDerivAt_id' (u k)).sub_const (u k)).const_mul
      (effectivenessSwitch p w t x α k)).const_add (effectivenessHamiltonian p w t x α u)

private lemma measurableSet_inter_of_continuousOn {s U : Set ℝ} (hs : MeasurableSet s)
    (hU : IsOpen U) {f : ℝ → ℝ} (hf : ContinuousOn f s) :
    MeasurableSet {t ∈ s | f t ∈ U} := by
  obtain ⟨V, hV, hpre⟩ := isOpen_induced_iff.mp
    (hU.preimage (continuousOn_iff_continuous_domRestrict.mp hf))
  have heq : {t ∈ s | f t ∈ U} = s ∩ V := by
    ext t; constructor
    · rintro ⟨hts, hft⟩
      have htV : (⟨t, hts⟩ : ↥s) ∈ (Subtype.val : ↥s → ℝ) ⁻¹' V := by
        rw [hpre]; exact hft
      exact ⟨hts, htV⟩
    · rintro ⟨hts, htV⟩
      have hft : (⟨t, hts⟩ : ↥s) ∈ s.domRestrict f ⁻¹' U := by
        rw [← hpre]; exact htV
      exact ⟨hts, hft⟩
  rw [heq]; exact hs.inter hV.measurableSet

private lemma continuousOn_effectivenessSwitch_comp (p : CovidParams) (w : EffectivenessWeights)
    {s : Set ℝ} {x α : ℝ → EuclideanSpace ℝ (Fin 7)} (hx : ContinuousOn x s)
    (hα : ContinuousOn α s) (k : Fin 9) :
    ContinuousOn (fun t ↦ effectivenessSwitch p w t (x t) (α t) k) s := by
  have hproj (i : Fin 7) : ContinuousOn (fun t ↦ x t i) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 7) i).continuous.comp_continuousOn hx
  have hcol : ContinuousOn (fun t ↦ covidControlCol p (x t) k) s :=
    (continuous_covidControlCol p k).comp_continuousOn hx
  have hinner : ContinuousOn (fun t ↦ ⟪α t, covidControlCol p (x t) k⟫) s := by
    have hα_i (i : Fin 7) : ContinuousOn (fun t ↦ α t i) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 7) i).continuous.comp_continuousOn hα
    have hc_i (i : Fin 7) : ContinuousOn (fun t ↦ covidControlCol p (x t) k i) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 7) i).continuous.comp_continuousOn hcol
    have hmul (i : Fin 7) : ContinuousOn (fun t ↦ covidControlCol p (x t) k i * α t i) s :=
      (hc_i i).mul (hα_i i)
    simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    fun_prop
  have hcoeff : ContinuousOn (fun t ↦ effectivenessCoeff w.b (x t) k) s := by
    fin_cases k
    · change ContinuousOn (fun t ↦ effectivenessCoeff w.b (x t) 0) s
      simp only [effectivenessCoeff_apply_0]; fun_prop
    · change ContinuousOn (fun t ↦ effectivenessCoeff w.b (x t) 1) s
      simp only [effectivenessCoeff_apply_1]; fun_prop
    · change ContinuousOn (fun t ↦ effectivenessCoeff w.b (x t) 2) s
      simp only [effectivenessCoeff_apply_2]; fun_prop
    · change ContinuousOn (fun t ↦ effectivenessCoeff w.b (x t) 3) s
      simp only [effectivenessCoeff_apply_3]; fun_prop
    · change ContinuousOn (fun t ↦ effectivenessCoeff w.b (x t) 4) s
      simp only [effectivenessCoeff_apply_4]; fun_prop
    · change ContinuousOn (fun t ↦ effectivenessCoeff w.b (x t) 5) s
      simp only [effectivenessCoeff_apply_5]; fun_prop
    · change ContinuousOn (fun t ↦ effectivenessCoeff w.b (x t) 6) s
      simp only [effectivenessCoeff_apply_6]; fun_prop
    · change ContinuousOn (fun t ↦ effectivenessCoeff w.b (x t) 7) s
      simp only [effectivenessCoeff_apply_7]; fun_prop
    · change ContinuousOn (fun t ↦ effectivenessCoeff w.b (x t) 8) s
      simp only [effectivenessCoeff_apply_8]; fun_prop
  have hexp : ContinuousOn (fun t : ℝ ↦ Real.exp (-w.sigma * t)) s :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  simp_rw [effectivenessSwitch_def]
  exact hinner.add (hcoeff.mul hexp)

private lemma intervalIntegrable_inner_left {T : ℝ} (hT : 0 ≤ T)
    {g φ : ℝ → EuclideanSpace ℝ (Fin 7)} (hg : IntegrableOn g (Icc 0 T))
    (hφ : ContinuousOn φ (Icc 0 T)) :
    IntervalIntegrable (fun t ↦ inner ℝ (g t) (φ t)) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  refine (hg.norm.const_mul (max R 0)).mono'
    (continuous_inner.comp_aestronglyMeasurable₂ hg.aestronglyMeasurable
      (hφ.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (abs_real_inner_le_norm (g t) (φ t)).trans
    ((mul_le_mul_of_nonneg_left ((hR t ht).trans (le_max_left R 0))
      (norm_nonneg _)).trans_eq (mul_comm _ _))

private lemma intervalIntegrable_effectivenessLagrangian (p : CovidParams)
    (w : EffectivenessWeights) {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 7)}
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    IntervalIntegrable (fun t ↦ effectivenessLagrangian w t (covidTraj p hT x₀ u hu.1 t) (u t))
      volume 0 T := by
  simp_rw [← inner_effectivenessStateGrad_eq]
  exact intervalIntegrable_inner_left hT (integrableOn_effectivenessStateGrad p w T hu)
    (continuousOn_covidTraj p hT x₀ u hu.1)

private lemma exists_extremalControl {uMax T : ℝ} (huMax0 : 0 ≤ uMax)
    {sFn uStar : ℝ → (Fin 9 → ℝ)} (hs_cont : ∀ k, ContinuousOn (fun t ↦ sFn t k) (Icc 0 T))
    (huStar : IsAdmissibleControl uMax T uStar) :
    ∃ v : ℝ → (Fin 9 → ℝ), IsAdmissibleControl uMax T v ∧
      IntegrableOn (fun t ↦ ∑ k : Fin 9, sFn t k * (v t k - uStar t k)) (Icc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ k : Fin 9, 0 ≤ sFn t k * (v t k - uStar t k)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        (∑ k : Fin 9, sFn t k * (v t k - uStar t k) = 0) →
        ∀ k : Fin 9, (0 < sFn t k → uStar t k = uMax) ∧
          (sFn t k < 0 → uStar t k = 0) ∧
          (uStar t k ∈ Ioo 0 uMax → sFn t k = 0)) := by
  classical
  let A_pos (k : Fin 9) : Set ℝ := {t ∈ Icc 0 T | sFn t k ∈ Ioi 0}
  let A_neg (k : Fin 9) : Set ℝ := {t ∈ Icc 0 T | sFn t k ∈ Iio 0}
  have hA_pos (k : Fin 9) : MeasurableSet (A_pos k) :=
    measurableSet_inter_of_continuousOn measurableSet_Icc isOpen_Ioi (hs_cont k)
  have hA_neg (k : Fin 9) : MeasurableSet (A_neg k) :=
    measurableSet_inter_of_continuousOn measurableSet_Icc isOpen_Iio (hs_cont k)
  let v : ℝ → (Fin 9 → ℝ) := fun t k ↦
    if t ∈ A_pos k then uMax else if t ∈ A_neg k then 0 else uStar t k
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Icc 0 T)) := by
    have hv_k (k : Fin 9) :
        AEStronglyMeasurable (fun t ↦ v t k) (volume.restrict (Icc 0 T)) := by
      have hu_k : AEStronglyMeasurable (fun t ↦ uStar t k) (volume.restrict (Icc 0 T)) :=
        (continuous_apply k).comp_aestronglyMeasurable huStar.1
      exact AEStronglyMeasurable.piecewise (hA_pos k).nullMeasurableSet aestronglyMeasurable_const
        ((AEStronglyMeasurable.piecewise (hA_neg k).nullMeasurableSet aestronglyMeasurable_const
          (hu_k.mono_measure Measure.restrict_le_self)).mono_measure Measure.restrict_le_self)
    have hv_eq : v = fun t ↦ ∑ k : Fin 9, v t k • (Pi.single k (1 : ℝ) : Fin 9 → ℝ) := by
      ext t j; simp [Pi.single_apply]
    rw [hv_eq]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (hv_k k).smul aestronglyMeasurable_const
  have hv : IsAdmissibleControl uMax T v := ⟨hv_meas, by
    filter_upwards [huStar.2] with t htu k
    dsimp only [v]; split_ifs
    · exact ⟨huMax0, le_rfl⟩
    · exact ⟨le_rfl, huMax0⟩
    · exact htu k⟩
  have hterm_int (k : Fin 9) :
      IntegrableOn (fun t ↦ sFn t k * (v t k - uStar t k)) (Icc 0 T) := by
    obtain ⟨Cs, hCs⟩ := isCompact_Icc.exists_bound_of_continuousOn (hs_cont k)
    have hmeas : AEStronglyMeasurable (fun t ↦ sFn t k * (v t k - uStar t k))
        (volume.restrict (Icc 0 T)) :=
      ((hs_cont k).aestronglyMeasurable measurableSet_Icc).mul
        (((continuous_apply k).comp_aestronglyMeasurable hv.1).sub
          ((continuous_apply k).comp_aestronglyMeasurable huStar.1))
    refine (integrableOn_const (C := max Cs 0 * (2 * uMax))
      (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hv.2, huStar.2] with t ht htv htu
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |sFn t k| ≤ max Cs 0 := (hCs t ht).trans (le_max_left Cs 0)
    have h2 : |v t k - uStar t k| ≤ 2 * uMax :=
      abs_le.mpr ⟨by linarith [(htv k).1, (htu k).2], by linarith [(htv k).2, (htu k).1]⟩
    exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right Cs 0)
  have hψ_int : IntegrableOn (fun t ↦ ∑ k : Fin 9, sFn t k * (v t k - uStar t k)) (Icc 0 T) := by
    simp_rw [sum_fin9_eff]
    exact ((((((((hterm_int 0).add (hterm_int 1)).add (hterm_int 2)).add (hterm_int 3)).add
      (hterm_int 4)).add (hterm_int 5)).add (hterm_int 6)).add (hterm_int 7)).add (hterm_int 8)
  have hterm_nn : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ k : Fin 9, 0 ≤ sFn t k * (v t k - uStar t k) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, huStar.2] with t _ htu k
    dsimp only [v]; split_ifs with hpos hneg
    · exact mul_nonneg hpos.2.le (sub_nonneg.mpr (htu k).2)
    · have hlt : sFn t k < 0 := hneg.2; nlinarith [(htu k).1]
    · simp
  refine ⟨v, hv, hψ_int, hterm_nn, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hterm_nn] with t ht hnn hsum0 k
  have hk0 : sFn t k * (v t k - uStar t k) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp hsum0 k (Finset.mem_univ k)
  have hpos_imp : 0 < sFn t k → uStar t k = uMax := fun hpos ↦ by
    have hv_eq : v t k = uMax := by
      dsimp only [v]; split_ifs with hp
      · rfl
      · exact absurd ⟨ht, hpos⟩ hp
      · exact absurd ⟨ht, hpos⟩ hp
    rw [hv_eq] at hk0
    rcases mul_eq_zero.mp hk0 with hs0 | hsub0 <;> linarith
  have hneg_imp : sFn t k < 0 → uStar t k = 0 := fun hneg ↦ by
    have hn : t ∉ A_pos k := fun hp ↦ absurd hneg (not_lt.mpr hp.2.le)
    have hv_eq : v t k = 0 := by
      dsimp only [v]; split_ifs with hm
      · rfl
      · exact absurd ⟨ht, hneg⟩ hm
    rw [hv_eq] at hk0
    rcases mul_eq_zero.mp hk0 with hs0 | hsub0 <;> linarith
  refine ⟨hpos_imp, hneg_imp, fun hIoo ↦ ?_⟩
  rcases lt_trichotomy (sFn t k) 0 with hlt | heq | hgt
  · linarith [hneg_imp hlt, hIoo.1]
  · exact heq
  · linarith [hpos_imp hgt, hIoo.2]

/-- **Pontryagin characterization of optimal effectiveness controls.** If `uStar` is an admissible
control maximizing `effectivenessObj p w hT x₀` on `[0, T]`, then with state trajectory
`xStar = covidTraj p hT x₀ uStar huStar.1` and adjoint trajectory
`αStar = effectivenessAdjointTraj p w hT hx₀ huStar`:
1. `αStar T = 0` and `αStar` satisfies the effectiveness adjoint ODE almost everywhere on `[0, T]`,
2. for almost every `t ∈ [0, T]`, `uStar t` maximizes `effectivenessHamiltonian p w t (xStar t)
   (αStar t)` over `controlBox p.uMax`,
3. for almost every `t ∈ [0, T]` and every control coordinate `k : Fin 9`, `uStar t k = p.uMax`
   when `effectivenessSwitch p w t (xStar t) (αStar t) k > 0`, `uStar t k = 0` when
   `effectivenessSwitch p w t (xStar t) (αStar t) k < 0`, and
   `effectivenessSwitch p w t (xStar t) (αStar t) k = 0` whenever `uStar t k ∈ Ioo 0 p.uMax`. -/
theorem charac_effectivenessOptimalControl (p : CovidParams) (w : EffectivenessWeights)
    {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N) {uStar : ℝ → (Fin 9 → ℝ)}
    (huStar : IsAdmissibleControl p.uMax T uStar)
    (hMax : ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl p.uMax T u),
      effectivenessObj p w hT x₀ u hu.1 ≤ effectivenessObj p w hT x₀ uStar huStar.1) :
    let xStar := covidTraj p hT x₀ uStar huStar.1
    let αStar := effectivenessAdjointTraj p w hT hx₀ huStar
    (αStar T = 0 ∧ ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt αStar (effectivenessAdjointRHS p w t (xStar t) (αStar t) (uStar t)) t) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      IsMaxOn (effectivenessHamiltonian p w t (xStar t) (αStar t)) (controlBox p.uMax)
        (uStar t)) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ k : Fin 9,
      (0 < effectivenessSwitch p w t (xStar t) (αStar t) k → uStar t k = p.uMax) ∧
      (effectivenessSwitch p w t (xStar t) (αStar t) k < 0 → uStar t k = 0) ∧
      (uStar t k ∈ Ioo 0 p.uMax → effectivenessSwitch p w t (xStar t) (αStar t) k = 0)) := by
  intro xStar αStar
  have hxStar_cont : ContinuousOn xStar (Icc 0 T) := continuousOn_covidTraj p hT x₀ uStar huStar.1
  have hαStar_cont : ContinuousOn αStar (Icc 0 T) :=
    continuousOn_effectivenessAdjointTraj p w hT hx₀ huStar
  let sFn : ℝ → Fin 9 → ℝ := fun t k ↦ effectivenessSwitch p w t (xStar t) (αStar t) k
  have hs_cont (k : Fin 9) : ContinuousOn (fun t ↦ sFn t k) (Icc 0 T) :=
    continuousOn_effectivenessSwitch_comp p w hxStar_cont hαStar_cont k
  obtain ⟨v, hv, hψ_int, hterm_nn, hbang_of_zero⟩ :=
    exists_extremalControl p.huMax0 hs_cont huStar
  let g_x : ℝ → EuclideanSpace ℝ (Fin 7) := fun t ↦ effectivenessStateGrad w t (uStar t)
  have hgx_int : IntegrableOn g_x (Icc 0 T) := integrableOn_effectivenessStateGrad p w T huStar
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := covid_adjoint_firstOrder_bound p hT hx₀ huStar hgx_int
  have hK_box : IsCompact (Icc 0 T ×ˢ controlBox p.uMax) :=
    isCompact_Icc.prod (isCompact_controlBox p.uMax)
  obtain ⟨M_g0, hM_g0⟩ := hK_box.exists_bound_of_continuousOn
    (continuous_effectivenessStateGrad w).continuousOn
  let M_g : ℝ := 2 * max M_g0 0
  have hM_g_nn : 0 ≤ M_g := by positivity
  have hdiff_grad_bd : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ‖effectivenessStateGrad w t (v t - uStar t)‖ ≤ M_g := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hv.2, huStar.2] with t ht htv htu
    rw [effectivenessStateGrad_sub]
    have h1 : ‖effectivenessStateGrad w t (v t)‖ ≤ max M_g0 0 :=
      (hM_g0 (t, v t) ⟨ht, htv⟩).trans (le_max_left M_g0 0)
    have h2 : ‖effectivenessStateGrad w t (uStar t)‖ ≤ max M_g0 0 :=
      (hM_g0 (t, uStar t) ⟨ht, htu⟩).trans (le_max_left M_g0 0)
    exact (norm_sub_le _ _).trans (by dsimp only [M_g]; linarith)
  have hgrad_vu_int : IntegrableOn
      (fun t ↦ effectivenessStateGrad w t (v t - uStar t)) (Icc 0 T) := by
    simp_rw [effectivenessStateGrad_sub]
    exact (integrableOn_effectivenessStateGrad p w T hv).sub hgx_int
  let D : ℝ := ∫ s in (0 : ℝ)..T, ‖v s - uStar s‖
  have hD_nn : 0 ≤ D := intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _
  let K_stab : ℝ := covidControlOpBound p * Real.exp ((covidLipBound p : ℝ) * T)
  have hK_stab_nn : 0 ≤ K_stab := mul_nonneg (covidControlOpBound_nonneg p) (Real.exp_nonneg _)
  let ψ : ℝ → ℝ := fun t ↦ ∑ k : Fin 9, sFn t k * (v t k - uStar t k)
  let C_tot : ℝ := C₁ * D ^ 2 + T * (M_g * (K_stab * D))
  have hC_tot_nn : 0 ≤ C_tot := by positivity
  have h_eps_ineq : ∀ ε ∈ Ioc (0 : ℝ) 1, (∫ t in (0 : ℝ)..T, ψ t) ≤ C_tot * ε := by
    intro ε ⟨hε0, hε1⟩
    let u_ε : ℝ → (Fin 9 → ℝ) := fun t ↦ (1 - ε) • uStar t + ε • v t
    have hu_ε : IsAdmissibleControl p.uMax T u_ε := huStar.convex hv hε0.le hε1
    have hdu (t : ℝ) : u_ε t - uStar t = ε • (v t - uStar t) := by
      dsimp only [u_ε]; ext k; simp [Pi.smul_apply, smul_eq_mul]; ring
    have hD_ε : (∫ s in (0 : ℝ)..T, ‖u_ε s - uStar s‖) = ε * D := by
      simp_rw [hdu, norm_smul, Real.norm_of_nonneg hε0.le]
      exact intervalIntegral.integral_const_mul ε _
    set x_ε := covidTraj p hT x₀ u_ε hu_ε.1
    have hx_ε_cont : ContinuousOn x_ε (Icc 0 T) := continuousOn_covidTraj p hT x₀ u_ε hu_ε.1
    have hopt_ε : (∫ t in (0 : ℝ)..T,
        (effectivenessLagrangian w t (x_ε t) (u_ε t) -
          effectivenessLagrangian w t (xStar t) (uStar t))) ≤ 0 := by
      rw [intervalIntegral.integral_sub
        (intervalIntegrable_effectivenessLagrangian p w hT hu_ε)
        (intervalIntegrable_effectivenessLagrangian p w hT huStar)]
      have hle := hMax u_ε hu_ε
      rw [effectivenessObj_apply, effectivenessObj_apply] at hle
      linarith
    have hii_t1 : IntervalIntegrable (fun t ↦ inner ℝ (g_x t) (x_ε t - xStar t)) volume 0 T :=
      intervalIntegrable_inner_left hT hgx_int (hx_ε_cont.sub hxStar_cont)
    have hii_cross_base : IntervalIntegrable
        (fun t ↦ inner ℝ (effectivenessStateGrad w t (v t - uStar t)) (x_ε t - xStar t))
        volume 0 T :=
      intervalIntegrable_inner_left hT hgrad_vu_int (hx_ε_cont.sub hxStar_cont)
    have hii_t3 : IntervalIntegrable
        (fun t ↦ inner ℝ (effectivenessStateGrad w t (u_ε t - uStar t)) (x_ε t - xStar t))
        volume 0 T := by
      have heq : (fun t ↦ inner ℝ (effectivenessStateGrad w t (u_ε t - uStar t))
          (x_ε t - xStar t)) = fun t ↦ ε * inner ℝ
            (effectivenessStateGrad w t (v t - uStar t)) (x_ε t - xStar t) := by
        ext t; rw [hdu t, effectivenessStateGrad_smul, inner_smul_left, RCLike.conj_to_real]
      rw [heq]; exact hii_cross_base.const_mul ε
    have hii_t2 : IntervalIntegrable
        (fun t ↦ effectivenessLagrangian w t (xStar t) (u_ε t - uStar t)) volume 0 T := by
      have heq : (fun t ↦ effectivenessLagrangian w t (xStar t) (u_ε t - uStar t)) =
          fun t ↦ (effectivenessLagrangian w t (x_ε t) (u_ε t) -
            effectivenessLagrangian w t (xStar t) (uStar t)) -
            inner ℝ (g_x t) (x_ε t - xStar t) -
            inner ℝ (effectivenessStateGrad w t (u_ε t - uStar t)) (x_ε t - xStar t) := by
        ext t; have hd := effectivenessLagrangian_sub_decomp w t (xStar t) (x_ε t) (uStar t) (u_ε t)
        dsimp only [g_x]; linarith
      rw [heq]
      exact (((intervalIntegrable_effectivenessLagrangian p w hT hu_ε).sub
        (intervalIntegrable_effectivenessLagrangian p w hT huStar)).sub hii_t1).sub hii_t3
    have hsplit : (∫ t in (0 : ℝ)..T,
          (effectivenessLagrangian w t (x_ε t) (u_ε t) -
            effectivenessLagrangian w t (xStar t) (uStar t))) =
        (∫ t in (0 : ℝ)..T, inner ℝ (g_x t) (x_ε t - xStar t)) +
          (∫ t in (0 : ℝ)..T, effectivenessLagrangian w t (xStar t) (u_ε t - uStar t)) +
          (∫ t in (0 : ℝ)..T,
            inner ℝ (effectivenessStateGrad w t (u_ε t - uStar t)) (x_ε t - xStar t)) := by
      have heq : (fun t ↦ effectivenessLagrangian w t (x_ε t) (u_ε t) -
            effectivenessLagrangian w t (xStar t) (uStar t)) =
          fun t ↦ (inner ℝ (g_x t) (x_ε t - xStar t) +
            effectivenessLagrangian w t (xStar t) (u_ε t - uStar t)) +
            inner ℝ (effectivenessStateGrad w t (u_ε t - uStar t)) (x_ε t - xStar t) := by
        ext t; exact effectivenessLagrangian_sub_decomp w t (xStar t) (x_ε t) (uStar t) (u_ε t)
      rw [heq, intervalIntegral.integral_add (hii_t1.add hii_t2) hii_t3,
        intervalIntegral.integral_add hii_t1 hii_t2]
    have hb1 := hC₁ u_ε hu_ε
    rw [← effectivenessAdjointTraj_def, hD_ε] at hb1
    have hb1_low : ε * (∫ t in (0 : ℝ)..T,
          inner ℝ (αStar t) (covidControlMatrix p (xStar t) (v t - uStar t))) -
        (C₁ * D ^ 2) * ε ^ 2 ≤ ∫ t in (0 : ℝ)..T, inner ℝ (g_x t) (x_ε t - xStar t) := by
      have heq_ctrl : (∫ t in (0 : ℝ)..T,
            inner ℝ (αStar t) (covidControlMatrix p (xStar t) (u_ε t - uStar t))) =
          ε * ∫ t in (0 : ℝ)..T,
            inner ℝ (αStar t) (covidControlMatrix p (xStar t) (v t - uStar t)) := by
        simp_rw [hdu, map_smul, inner_smul_right]
        exact intervalIntegral.integral_const_mul ε _
      rw [heq_ctrl, show C₁ * (ε * D) ^ 2 = (C₁ * D ^ 2) * ε ^ 2 by ring] at hb1
      linarith [(abs_le.mp hb1).1]
    have hsum_psi : ε * (∫ t in (0 : ℝ)..T,
          inner ℝ (αStar t) (covidControlMatrix p (xStar t) (v t - uStar t))) +
        (∫ t in (0 : ℝ)..T, effectivenessLagrangian w t (xStar t) (u_ε t - uStar t)) =
        ε * ∫ t in (0 : ℝ)..T, ψ t := by
      have hii_L_vu : IntervalIntegrable
          (fun t ↦ effectivenessLagrangian w t (xStar t) (v t - uStar t)) volume 0 T := by
        have heq : (fun t ↦ effectivenessLagrangian w t (xStar t) (v t - uStar t)) =
            fun t ↦ ε⁻¹ * effectivenessLagrangian w t (xStar t) (u_ε t - uStar t) := by
          ext t; rw [hdu t, effectivenessLagrangian_smul_control, inv_mul_cancel_left₀ hε0.ne']
        rw [heq]; exact hii_t2.const_mul ε⁻¹
      have ht2_eq : (∫ t in (0 : ℝ)..T, effectivenessLagrangian w t (xStar t) (u_ε t - uStar t)) =
          ε * ∫ t in (0 : ℝ)..T, effectivenessLagrangian w t (xStar t) (v t - uStar t) := by
        simp_rw [hdu, effectivenessLagrangian_smul_control]
        exact intervalIntegral.integral_const_mul ε _
      have hii_psi : IntervalIntegrable ψ volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hψ_int
      have hii_adj : IntervalIntegrable
          (fun t ↦ inner ℝ (αStar t) (covidControlMatrix p (xStar t) (v t - uStar t)))
          volume 0 T := by
        have heq : (fun t ↦ inner ℝ (αStar t) (covidControlMatrix p (xStar t) (v t - uStar t))) =
            fun t ↦ ψ t - effectivenessLagrangian w t (xStar t) (v t - uStar t) := by
          ext t; dsimp only [ψ, sFn]
          rw [covidControlMatrix_apply, inner_sum, effectivenessLagrangian_eq_sum_coeff,
            Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [inner_smul_right, effectivenessSwitch_def, Pi.sub_apply]; ring
        rw [heq]; exact hii_psi.sub hii_L_vu
      rw [ht2_eq, ← mul_add, ← intervalIntegral.integral_add hii_adj hii_L_vu]
      congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [ψ, sFn]
      rw [covidControlMatrix_apply, inner_sum, effectivenessLagrangian_eq_sum_coeff,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right, effectivenessSwitch_def, Pi.sub_apply]; ring
    have hb3_low : -(T * (M_g * (K_stab * D)) * ε ^ 2) ≤
        ∫ t in (0 : ℝ)..T,
          inner ℝ (effectivenessStateGrad w t (u_ε t - uStar t)) (x_ε t - xStar t) := by
      have heq3 : (∫ t in (0 : ℝ)..T,
            inner ℝ (effectivenessStateGrad w t (u_ε t - uStar t)) (x_ε t - xStar t)) =
          ε * ∫ t in (0 : ℝ)..T,
            inner ℝ (effectivenessStateGrad w t (v t - uStar t)) (x_ε t - xStar t) := by
        simp_rw [hdu, effectivenessStateGrad_smul, inner_smul_left, RCLike.conj_to_real]
        exact intervalIntegral.integral_const_mul ε _
      have hx_bd := norm_covidTraj_sub_le p hT hx₀ hu_ε huStar
      rw [hD_ε] at hx_bd
      have hpt : ∀ᵐ t ∂volume.restrict (Icc 0 T),
          ‖inner ℝ (effectivenessStateGrad w t (v t - uStar t)) (x_ε t - xStar t)‖ ≤
            M_g * (K_stab * (ε * D)) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hdiff_grad_bd] with t ht hgt
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hgt (hx_bd t ht) (norm_nonneg _) hM_g_nn)
      have hint_norm := (intervalIntegral.norm_integral_le_integral_norm hT).trans
        (intervalIntegral.integral_mono_ae_restrict hT hii_cross_base.norm
          intervalIntegrable_const hpt)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, Real.norm_eq_abs] at hint_norm
      have hneg := (abs_le.mp hint_norm).1
      have hmul_le := mul_le_mul_of_nonneg_left hneg hε0.le
      rw [heq3]
      linarith [show ε * -(T * (M_g * (K_stab * (ε * D)))) =
        -(T * (M_g * (K_stab * D)) * ε ^ 2) by ring]
    have hcomb : ε * (∫ t in (0 : ℝ)..T, ψ t) ≤ C_tot * ε ^ 2 := by
      dsimp only [C_tot]; linarith [hopt_ε, hsplit, hb1_low, hsum_psi, hb3_low]
    have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hε0.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hε0.ne', one_mul,
      show ε⁻¹ * (C_tot * ε ^ 2) = C_tot * ε by field_simp [hε0.ne']] at hdiv
  have hint_le_zero : (∫ t in (0 : ℝ)..T, ψ t) ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    let ε := min 1 (δ / (C_tot + 1))
    have hε0 : 0 < ε := lt_min zero_lt_one (div_pos hδ (by positivity))
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε_bd : C_tot * ε ≤ δ := by
      calc C_tot * ε
        _ ≤ C_tot * (δ / (C_tot + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_tot_nn
        _ ≤ (C_tot + 1) * (δ / (C_tot + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hδ.le (by positivity))
        _ = δ := mul_div_cancel₀ δ (by positivity)
    linarith [h_eps_ineq ε ⟨hε0, hε1⟩]
  have hψ_nn : 0 ≤ᵐ[volume.restrict (Icc 0 T)] ψ :=
    hterm_nn.mono fun t ht ↦ Finset.sum_nonneg fun k _ ↦ ht k
  have hint_Icc_le : ∫ t in Icc 0 T, ψ t ≤ 0 := by
    rwa [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  have hint_Icc_eq : ∫ t in Icc 0 T, ψ t = 0 :=
    le_antisymm hint_Icc_le (integral_nonneg_of_ae hψ_nn)
  have hψ_ae_zero : ψ =ᵐ[volume.restrict (Icc 0 T)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hψ_nn hψ_int).mp hint_Icc_eq
  have hbang : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ k : Fin 9,
      (0 < sFn t k → uStar t k = p.uMax) ∧
      (sFn t k < 0 → uStar t k = 0) ∧
      (uStar t k ∈ Ioo 0 p.uMax → sFn t k = 0) :=
    (hbang_of_zero.and hψ_ae_zero).mono fun t ⟨himp, hz⟩ ↦ himp hz
  have hmax_ham : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      IsMaxOn (effectivenessHamiltonian p w t (xStar t) (αStar t))
        (controlBox p.uMax) (uStar t) := by
    filter_upwards [huStar.2, hbang] with t htu hbt z hz
    have hdiff := effectivenessHamiltonian_sub_control p w t (xStar t) (αStar t) z (uStar t)
    have hsum_le : ∑ k : Fin 9, sFn t k * (z k - uStar t k) ≤ 0 := by
      refine Finset.sum_nonpos fun k _ ↦ ?_
      rcases lt_trichotomy (sFn t k) 0 with hlt | heq | hgt
      · rw [(hbt k).2.1 hlt, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg hlt.le (hz k).1
      · rw [heq, zero_mul]
      · rw [(hbt k).1 hgt]
        exact mul_nonpos_of_nonneg_of_nonpos hgt.le (sub_nonpos.mpr (hz k).2)
    change effectivenessHamiltonian p w t (xStar t) (αStar t) z ≤
      effectivenessHamiltonian p w t (xStar t) (αStar t) (uStar t)
    dsimp only [sFn] at hsum_le; linarith
  exact ⟨⟨effectivenessAdjointTraj_terminal p w hT hx₀ huStar,
    ae_hasDerivAt_effectivenessAdjointTraj p w hT hx₀ huStar⟩, hmax_ham, hbang⟩

/-- Explicit nine-control coordinate singular optimality conditions for interior values
`uStar t k ∈ (0, uMax)` along an optimal effectiveness trajectory. -/
theorem effectivenessOptimalControl_singular_conditions (p : CovidParams)
    (w : EffectivenessWeights) {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N) {uStar : ℝ → (Fin 9 → ℝ)}
    (huStar : IsAdmissibleControl p.uMax T uStar)
    (hMax : ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl p.uMax T u),
      effectivenessObj p w hT x₀ u hu.1 ≤ effectivenessObj p w hT x₀ uStar huStar.1) :
    let x := covidTraj p hT x₀ uStar huStar.1
    let α := effectivenessAdjointTraj p w hT hx₀ huStar
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (uStar t 0 ∈ Ioo 0 p.uMax →
        (α t 0 - α t 1) * x t 0 / p.N * covidForce p (x t) =
          -w.b 0 * x t 0 * Real.exp (-w.sigma * t)) ∧
      (uStar t 1 ∈ Ioo 0 p.uMax →
        (α t 1 - α t 0) * x t 0 / p.N * covidForce p (x t) =
          -w.b 1 * x t 0 * Real.exp (-w.sigma * t)) ∧
      (uStar t 2 ∈ Ioo 0 p.uMax →
        (α t 0 - α t 1) * x t 0 / p.N * covidForce p (x t) +
          (α t 5 - α t 0) * p.tauRS * x t 5 =
          -w.b 2 * (x t 0 + x t 5) * Real.exp (-w.sigma * t)) ∧
      (uStar t 3 ∈ Ioo 0 p.uMax →
        (α t 0 - α t 1) * x t 0 / p.N * covidForce p (x t) +
          (α t 5 - α t 0) * p.tauRS * x t 5 =
          -w.b 3 * (x t 0 + x t 5) * Real.exp (-w.sigma * t)) ∧
      (uStar t 4 ∈ Ioo 0 p.uMax →
        (α t 0 - α t 1) * x t 0 / p.N * covidForce p (x t) +
          (α t 5 - α t 0) * p.tauRS * x t 5 =
          -w.b 4 * (x t 0 + x t 5) * Real.exp (-w.sigma * t)) ∧
      (uStar t 5 ∈ Ioo 0 p.uMax →
        (α t 1 - α t 2) * p.tauEIa * x t 1 +
          ((α t 2 - α t 3) * p.tauIaIs + (α t 2 - α t 5) * p.tauIaR) * x t 2 =
          -w.b 5 * (x t 1 + x t 2) * Real.exp (-w.sigma * t)) ∧
      (uStar t 6 ∈ Ioo 0 p.uMax →
        ((α t 3 - α t 4) * p.tauIsH + (α t 3 - α t 5) * p.tauIsR +
          (α t 3 - α t 6) * p.tauIsD) * x t 3 =
          -w.b 6 * x t 3 * Real.exp (-w.sigma * t)) ∧
      (uStar t 7 ∈ Ioo 0 p.uMax →
        ((α t 3 - α t 4) * p.tauIsH + (α t 3 - α t 5) * p.tauIsR +
          (α t 3 - α t 6) * p.tauIsD) * x t 3 =
          -w.b 7 * x t 3 * Real.exp (-w.sigma * t)) ∧
      (uStar t 8 ∈ Ioo 0 p.uMax →
        ((α t 5 - α t 4) * p.tauHR + (α t 4 - α t 6) * p.tauHD) * x t 4 =
          -w.b 8 * x t 4 * Real.exp (-w.sigma * t)) := by
  intro x α
  filter_upwards [(charac_effectivenessOptimalControl p w hT hx₀ huStar hMax).2.2] with t ht
  refine ⟨fun h ↦ by linarith [(ht 0).2.2 h, effectivenessSwitch_apply_0 p w t (x t) (α t)],
    fun h ↦ by linarith [(ht 1).2.2 h, effectivenessSwitch_apply_1 p w t (x t) (α t)],
    fun h ↦ by linarith [(ht 2).2.2 h, effectivenessSwitch_apply_2 p w t (x t) (α t)],
    fun h ↦ by linarith [(ht 3).2.2 h, effectivenessSwitch_apply_3 p w t (x t) (α t)],
    fun h ↦ by linarith [(ht 4).2.2 h, effectivenessSwitch_apply_4 p w t (x t) (α t)],
    fun h ↦ by linarith [(ht 5).2.2 h, effectivenessSwitch_apply_5 p w t (x t) (α t)],
    fun h ↦ by linarith [(ht 6).2.2 h, effectivenessSwitch_apply_6 p w t (x t) (α t)],
    fun h ↦ by linarith [(ht 7).2.2 h, effectivenessSwitch_apply_7 p w t (x t) (α t)],
    fun h ↦ by linarith [(ht 8).2.2 h, effectivenessSwitch_apply_8 p w t (x t) (α t)]⟩

/-- Non-vacuity witness on `sampleCovidParams`, `sampleEffectivenessWeights`, `sampleInitialState`,
and horizon `T = 1`: produces a strictly positive optimal effectiveness control satisfying the full
Pontryagin adjoint and bang-bang/singular characterization. -/
theorem witness_effectivenessOptimalControl :
    ∃ (uStar : ℝ → (Fin 9 → ℝ)) (huStar : IsAdmissibleControl sampleCovidParams.uMax 1 uStar),
      0 < effectivenessObj sampleCovidParams sampleEffectivenessWeights zero_le_one
        sampleInitialState uStar huStar.1 ∧
      (∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl sampleCovidParams.uMax 1 u),
        effectivenessObj sampleCovidParams sampleEffectivenessWeights zero_le_one
          sampleInitialState u hu.1 ≤
        effectivenessObj sampleCovidParams sampleEffectivenessWeights zero_le_one
          sampleInitialState uStar huStar.1) ∧
      effectivenessAdjointTraj sampleCovidParams sampleEffectivenessWeights zero_le_one
        sampleInitialState_mem_massSimplex huStar 1 = 0 ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 1),
        IsMaxOn (effectivenessHamiltonian sampleCovidParams sampleEffectivenessWeights t
          (covidTraj sampleCovidParams zero_le_one sampleInitialState uStar huStar.1 t)
          (effectivenessAdjointTraj sampleCovidParams sampleEffectivenessWeights zero_le_one
            sampleInitialState_mem_massSimplex huStar t))
          (controlBox sampleCovidParams.uMax) (uStar t)) := by
  obtain ⟨uStar, huStar, hMax⟩ := exists_optimal_effectivenessControl sampleCovidParams
    sampleEffectivenessWeights zero_le_one sampleInitialState_mem_massSimplex
  have hchar := charac_effectivenessOptimalControl sampleCovidParams sampleEffectivenessWeights
    zero_le_one sampleInitialState_mem_massSimplex huStar hMax
  let uFull : ℝ → (Fin 9 → ℝ) := fun _ _ ↦ sampleCovidParams.uMax
  have huFull : IsAdmissibleControl sampleCovidParams.uMax 1 uFull :=
    IsAdmissibleControl.const fun _ ↦ ⟨sampleCovidParams.huMax0, le_rfl⟩
  set xFull := covidTraj sampleCovidParams zero_le_one sampleInitialState uFull huFull.1
  let fFull : ℝ → ℝ := fun t ↦
    effectivenessLagrangian sampleEffectivenessWeights t (xFull t) (uFull t)
  have hf_cont : ContinuousOn fFull (Icc 0 1) := by
    have hx_cont := continuousOn_covidTraj sampleCovidParams zero_le_one sampleInitialState
      uFull huFull.1
    have hproj (i : Fin 7) : ContinuousOn (fun t ↦ xFull t i) (Icc 0 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 7) i).continuous.comp_continuousOn hx_cont
    have hexp : ContinuousOn (fun t : ℝ ↦
        Real.exp (-sampleEffectivenessWeights.sigma * t)) (Icc 0 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    dsimp only [fFull, uFull]
    simp_rw [effectivenessLagrangian_apply]
    fun_prop
  have hf_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ fFull t := fun t ht ↦ by
    have hsimp := covidTraj_mem_massSimplex sampleCovidParams zero_le_one
      sampleInitialState_mem_massSimplex huFull.1 t ht
    have hx := hsimp.1
    have hu_nn : 0 ≤ sampleCovidParams.uMax := sampleCovidParams.huMax0
    dsimp only [fFull, uFull]
    rw [effectivenessLagrangian_apply]
    simp only [sampleEffectivenessWeights_b, one_mul]
    exact mul_nonneg (by nlinarith [hx 0, hx 1, hx 2, hx 3, hx 4, hx 5, hu_nn])
      (Real.exp_nonneg _)
  have hf0_pos : 0 < fFull 0 := by
    dsimp only [fFull, xFull, uFull]
    rw [covidTraj_initial, effectivenessLagrangian_apply]
    have hu_val : sampleCovidParams.uMax = 1 / 4 := rfl
    have hx0 : sampleInitialState 0 = 900 := rfl
    have hx1 : sampleInitialState 1 = 50 := rfl
    have hx2 : sampleInitialState 2 = 20 := rfl
    have hx3 : sampleInitialState 3 = 15 := rfl
    have hx4 : sampleInitialState 4 = 5 := rfl
    have hx5 : sampleInitialState 5 = 10 := rfl
    simp only [sampleEffectivenessWeights_b, sampleEffectivenessWeights_sigma, hu_val,
      hx0, hx1, hx2, hx3, hx4, hx5, mul_zero, Real.exp_zero]
    norm_num
  have hint_pos : 0 < effectivenessObj sampleCovidParams sampleEffectivenessWeights zero_le_one
      sampleInitialState uFull huFull.1 := by
    rw [effectivenessObj_apply]
    exact intervalIntegral.integral_pos zero_lt_one hf_cont (fun t ht ↦ hf_nn t
      ⟨ht.1.le, ht.2⟩) ⟨0, left_mem_Icc.mpr zero_le_one, hf0_pos⟩
  exact ⟨uStar, huStar, hint_pos.trans_le (hMax uFull huFull), hMax, hchar.1.1, hchar.2.1⟩

end OptimalityCharacterization

end Papers.arxiv_2505_18209
