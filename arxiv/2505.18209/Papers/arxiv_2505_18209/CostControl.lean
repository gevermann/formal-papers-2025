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

public import PaperLib.Optimization.Control.BoxControl
public import Papers.arxiv_2505_18209.Adjoint
public import Papers.arxiv_2505_18209.ControlExistence
public import Papers.arxiv_2505_18209.PontryaginPrinciple

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Cost Objective Functional, Optimal Control Existence, and Pontryagin Characterization

Formalizes the cost-minimization optimal control problem (`J₁`) for the seven-compartment COVID-19
epidemiological model of Kemajou-Brown et al. (`arXiv:2505.18209v1`, Section 3.2), including the
quadratic cost Lagrangian, convexity and coercivity estimates, global existence of an optimal
admissible control on `[0, T]`, the seven-component backward adjoint ODE with zero terminal
transversality conditions, explicit unconstrained stationary expressions `ω₁* .. ω₉*`, box-clamped
three-branch characterization, and non-vacuity witness, proved under standard Lean axioms.

## Main declarations

- `CostWeights`, `sampleCostWeights`, `costStateTerm`, `costLagrangian`, `costObj`,
  `costObj_eq_lagrangeFunctional`, `costObj_eq_bolzaCost`.
- `costLagrangian_combo_rhs`, `costLagrangian_combo_sub`, `convexOn_costLagrangian`,
  `convexOn_costLagrangian_controlBox`, `costLagrangian_ge_quad`,
  `costLagrangian_coercive_lower_bound`, `exists_optimal_costControl`.
- `costHamiltonian`, `costStateGrad`, `costAdjointTraj`, `costAdjointTraj_terminal`,
  `ae_hasDerivAt_costAdjointTraj_coords`.
- `costUnconstrainedOpt`, `costUnconstrainedOpt_apply_0`..`costUnconstrainedOpt_apply_8`,
  `hasDerivAt_costHamiltonian_coord`, `costClampedOpt`,
  `costClampedOpt_eq_separableQuadMinimizer`, `costClampedOpt_piecewise`,
  `isMinOn_costHamiltonian_costClampedOpt`, `charac_costOptimalControl`,
  `witness_costOptimalControl`.

## Source correspondence

- `Optimal_Control_Max.tex` (Section 3.2, lines 415–865):
  - Cost objective `\eqref{objective1}` (lines 417–427): `CostWeights`, `costStateTerm`,
    `costLagrangian`, `costObj`, `costObj_eq_lagrangeFunctional`.
  - Control-affine decomposition `\eqref{affine-funct}` (lines 431–472): `covidField_eq_affine`
    and `covidControlCol` from `Model.lean`.
  - Theorem `\label{control1}` and `\eqref{optimiz1}`, `\eqref{conv1}` (lines 477–685):
    `costLagrangian_combo_rhs`, `costLagrangian_combo_sub`, `convexOn_costLagrangian`,
    `costLagrangian_ge_quad`, `costLagrangian_coercive_lower_bound`, `exists_optimal_costControl`.
  - Cost Hamiltonian `\eqref{hamilton1}` (lines 693–698, 774–783): `costHamiltonian`,
    `costHamiltonian_eq_sum`.
  - Adjoint system `\eqref{adjointSyst1}` and Remark `\label{Tranversality}` (lines 740–808):
    `costStateGrad`, `costAdjointTraj`, `costAdjointTraj_terminal`,
    `ae_hasDerivAt_costAdjointTraj_coords`.
  - Unconstrained stationary expressions `ω₁* .. ω₉*` and characterization Theorem
    `\label{characTheoContr1}`, `\eqref{characSyst}` (lines 701–757, 811–865):
    `costUnconstrainedOpt`, `costUnconstrainedOpt_apply_0`..`_8`, `costClampedOpt`,
    `costClampedOpt_piecewise`, `charac_costOptimalControl`.

## Formalization Notes

- Admissible controls live in `controlBox p.uMax = [0, uMax]⁹` with `0 ≤ uMax ≤ 1 / 4` (repaired
  domain from `Model.lean`), and optimality/characterization hold a.e. on `[0, T]` for measurable
  controls.
- Minor display typos in Section 3.2 (such as omitting `^2` on line 635 before restoring `v_i^2` on
  lines 641–643, writing `α ∈ [0, u_{max}]` on line 638 where `α ∈ [0, 1]` is used on line 667, and
  omitting the superscript `*` on `ω_i` in lines 711–712 before restoring `ω_i^*` on lines 834–845)
  are formalized in their intended mathematical form.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2505_18209

/-! ### Cost weights, Lagrangian, and objective functional -/

section CostObjective

/-- Balancing weights for the cost objective functional: nonnegative state weights
`lam = (λ₁, λ₂, λ₃, λ₄)` on `(E, I_a, I_s, H)` and strictly positive quadratic control weights
`b = (b₁, ..., b₉)`. -/
structure CostWeights where
  /-- Balancing state weights `(λ₁, λ₂, λ₃, λ₄)` on `(E, I_a, I_s, H)`. -/
  lam : Fin 4 → ℝ
  /-- Nonnegativity of the state balancing weights `λᵢ ≥ 0`. -/
  hlam : ∀ i, 0 ≤ lam i
  /-- Quadratic cost factors `(b₁, ..., b₉)` on the nine controls `(u₁, ..., u₉)`. -/
  b : Fin 9 → ℝ
  /-- Strict positivity of the quadratic control cost factors `bᵢ > 0`. -/
  hb : ∀ i, 0 < b i

/-- Concrete positive cost-weight configuration with unit state weights and unit control weights. -/
def sampleCostWeights : CostWeights where
  lam := fun _ ↦ 1
  hlam := fun _ ↦ zero_le_one
  b := fun _ ↦ 1
  hb := fun _ ↦ zero_lt_one

theorem sampleCostWeights_def :
    sampleCostWeights = ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun _ ↦ 1, fun _ ↦ zero_lt_one⟩ := by rfl
@[simp, grind =] theorem sampleCostWeights_lam (i : Fin 4) : sampleCostWeights.lam i = 1 := by rfl
@[simp, grind =] theorem sampleCostWeights_b (i : Fin 9) : sampleCostWeights.b i = 1 := by rfl

/-- Linear infection-burden state cost `λ₁ E + λ₂ I_a + λ₃ I_s + λ₄ H` on
`EuclideanSpace ℝ (Fin 7)` with state ordering `(S, E, I_a, I_s, H, R, D)`. -/
noncomputable def costStateTerm (lam : Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 7)) : ℝ :=
  lam 0 * x 1 + lam 1 * x 2 + lam 2 * x 3 + lam 3 * x 4

theorem costStateTerm_def (lam : Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 7)) :
    costStateTerm lam x = lam 0 * x 1 + lam 1 * x 2 + lam 2 * x 3 + lam 3 * x 4 := by rfl

@[simp, grind =] theorem costStateTerm_apply (lam : Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 7)) :
    costStateTerm lam x = lam 0 * x 1 + lam 1 * x 2 + lam 2 * x 3 + lam 3 * x 4 := by rfl

/-- Nonnegativity of `costStateTerm` on the nonnegative orthant when `∀ i, 0 ≤ lam i`. -/
theorem costStateTerm_nonneg {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {x : EuclideanSpace ℝ (Fin 7)} (hx : x ∈ ODE.nonnegOrthant (Fin 7)) :
    0 ≤ costStateTerm lam x := by
  rw [costStateTerm_apply]
  positivity [hlam 0, hlam 1, hlam 2, hlam 3, hx 1, hx 2, hx 3, hx 4]

/-- Running cost Lagrangian `L₁(x, u) = λ₁ E + λ₂ I_a + λ₃ I_s + λ₄ H + (1 / 2) ∑ᵢ bᵢ uᵢ²`. -/
noncomputable def costLagrangian (w : CostWeights) (x : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) : ℝ :=
  costStateTerm w.lam x + (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * (u i) ^ 2

theorem costLagrangian_def (w : CostWeights) (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    costLagrangian w x u =
      costStateTerm w.lam x + (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * (u i) ^ 2 := by rfl

@[simp, grind =] theorem costLagrangian_apply (w : CostWeights) (x : EuclideanSpace ℝ (Fin 7))
    (u : Fin 9 → ℝ) :
    costLagrangian w x u =
      costStateTerm w.lam x + (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * (u i) ^ 2 := by rfl

/-- Joint `C^n` smoothness of `(t, x, u) ↦ costLagrangian w x u` for every smoothness order `n`. -/
theorem contDiff_costLagrangian (w : CostWeights) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun q : ℝ × EuclideanSpace ℝ (Fin 7) × (Fin 9 → ℝ) ↦
      costLagrangian w q.2.1 q.2.2) := by
  have hx (i : Fin 7) :
      ContDiff ℝ n (fun q : ℝ × EuclideanSpace ℝ (Fin 7) × (Fin 9 → ℝ) ↦ q.2.1 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 7) i).contDiff.comp
      ((contDiff_fst (𝕜 := ℝ)).comp (contDiff_snd (𝕜 := ℝ)))
  have hu (k : Fin 9) :
      ContDiff ℝ n (fun q : ℝ × EuclideanSpace ℝ (Fin 7) × (Fin 9 → ℝ) ↦ q.2.2 k) :=
    (contDiff_apply ℝ (fun _ : Fin 9 ↦ ℝ) k).comp
      ((contDiff_snd (𝕜 := ℝ)).comp (contDiff_snd (𝕜 := ℝ)))
  have hst : ContDiff ℝ n (fun q : ℝ × EuclideanSpace ℝ (Fin 7) × (Fin 9 → ℝ) ↦
      costStateTerm w.lam q.2.1) := by
    simp only [costStateTerm_apply]
    exact ((((contDiff_const.mul (hx 1)).add (contDiff_const.mul (hx 2))).add
      (contDiff_const.mul (hx 3))).add (contDiff_const.mul (hx 4)))
  have hquad : ContDiff ℝ n (fun q : ℝ × EuclideanSpace ℝ (Fin 7) × (Fin 9 → ℝ) ↦
      (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * (q.2.2 i) ^ 2) :=
    contDiff_const.mul (ContDiff.sum fun i _ ↦ contDiff_const.mul ((hu i).pow 2))
  simpa only [costLagrangian_apply] using hst.add hquad

/-- Cost objective functional `J₁(u) = ∫ t in 0..T, L₁(x_u(t), u(t))` along the unique global
Carathéodory trajectory `covidTraj p hT x₀ u hu`. -/
noncomputable def costObj (p : CovidParams) (w : CostWeights) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) : ℝ :=
  ∫ t in (0 : ℝ)..T, costLagrangian w (covidTraj p hT x₀ u hu t) (u t)

theorem costObj_def (p : CovidParams) (w : CostWeights) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    costObj p w hT x₀ u hu =
      ∫ t in (0 : ℝ)..T, costLagrangian w (covidTraj p hT x₀ u hu t) (u t) := by rfl

@[simp, grind =] theorem costObj_apply (p : CovidParams) (w : CostWeights) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    costObj p w hT x₀ u hu =
      ∫ t in (0 : ℝ)..T, costLagrangian w (covidTraj p hT x₀ u hu t) (u t) := by rfl

/-- Compatibility of `costObj` with `lagrangeFunctional`. -/
theorem costObj_eq_lagrangeFunctional (p : CovidParams) (w : CostWeights) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    costObj p w hT x₀ u hu =
      lagrangeFunctional (fun _ x v ↦ costLagrangian w x v) 0 T (covidTraj p hT x₀ u hu) u := by
  rw [costObj_apply, lagrangeFunctional_apply]

/-- Compatibility of `costObj` with `Dynamics.bolzaCost` under zero terminal cost `φ = 0`. -/
theorem costObj_eq_bolzaCost (p : CovidParams) (w : CostWeights) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    costObj p w hT x₀ u hu =
      Dynamics.bolzaCost (fun _ x v ↦ costLagrangian w x v) (fun _ ↦ 0) 0 T
        (covidTraj p hT x₀ u hu) u := by
  rw [Dynamics.bolzaCost_apply, add_zero, costObj_apply]

end CostObjective

/-! ### Convexity, quadratic coercivity, and existence of an optimal cost control -/

section CostExistence

/-- Weighted combination expansion `α L₁(x, v) + (1 - α) L₁(x, z)` for `costLagrangian`. -/
theorem costLagrangian_combo_rhs (w : CostWeights) (x : EuclideanSpace ℝ (Fin 7))
    (v z : Fin 9 → ℝ) (α : ℝ) :
    α * costLagrangian w x v + (1 - α) * costLagrangian w x z =
      costStateTerm w.lam x +
        (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * (α * (v i) ^ 2 + (1 - α) * (z i) ^ 2) := by
  simp only [costLagrangian_apply]
  have hsum : α * ∑ i : Fin 9, w.b i * (v i) ^ 2 + (1 - α) * ∑ i : Fin 9, w.b i * (z i) ^ 2 =
      ∑ i : Fin 9, w.b i * (α * (v i) ^ 2 + (1 - α) * (z i) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Exact algebraic convexity identity for `costLagrangian`:
`L₁(x, α v + (1 - α) z) - (α L₁(x, v) + (1 - α) L₁(x, z)) = (1 / 2) α (α - 1) ∑ᵢ bᵢ (vᵢ - zᵢ)²`. -/
theorem costLagrangian_combo_sub (w : CostWeights) (x : EuclideanSpace ℝ (Fin 7))
    (v z : Fin 9 → ℝ) (α : ℝ) :
    costLagrangian w x (α • v + (1 - α) • z) -
        (α * costLagrangian w x v + (1 - α) * costLagrangian w x z) =
      (1 / 2 : ℝ) * α * (α - 1) * ∑ i : Fin 9, w.b i * (v i - z i) ^ 2 := by
  rw [costLagrangian_combo_rhs, costLagrangian_apply]
  have hsum : (∑ i : Fin 9, w.b i * ((α • v + (1 - α) • z) i) ^ 2) -
        (∑ i : Fin 9, w.b i * (α * (v i) ^ 2 + (1 - α) * (z i) ^ 2)) =
      α * (α - 1) * ∑ i : Fin 9, w.b i * (v i - z i) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  linarith

/-- Global convexity of `u ↦ costLagrangian w x u` on `Fin 9 → ℝ`. -/
theorem convexOn_costLagrangian (w : CostWeights) (x : EuclideanSpace ℝ (Fin 7)) :
    ConvexOn ℝ univ (costLagrangian w x) := by
  refine ⟨convex_univ, fun v _ z _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have hsub := costLagrangian_combo_sub w x v z a
  have hsum_nn : 0 ≤ ∑ i : Fin 9, w.b i * (v i - z i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (w.hb i).le (sq_nonneg _)
  have hprod_np : (1 / 2 : ℝ) * a * (a - 1) * ∑ i : Fin 9, w.b i * (v i - z i) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hsum_nn
  simp only [smul_eq_mul]
  linarith

/-- Convexity of `u ↦ costLagrangian w x u` on the admissible control box `controlBox p.uMax`. -/
theorem convexOn_costLagrangian_controlBox (p : CovidParams) (w : CostWeights)
    (x : EuclideanSpace ℝ (Fin 7)) :
    ConvexOn ℝ (controlBox p.uMax) (costLagrangian w x) :=
  (convexOn_costLagrangian w x).subset (subset_univ _) (convex_controlBox p.uMax)

/-- Sharp quadratic lower bound `(1 / 2) (minᵢ bᵢ) ∑ᵢ uᵢ² ≤ costLagrangian w x u` for nonnegative
states `x ∈ ODE.nonnegOrthant (Fin 7)`. -/
theorem costLagrangian_ge_quad (w : CostWeights) {x : EuclideanSpace ℝ (Fin 7)}
    (hx : x ∈ ODE.nonnegOrthant (Fin 7)) (u : Fin 9 → ℝ) :
    (1 / 2 : ℝ) * (Finset.univ.inf' Finset.univ_nonempty w.b) * (∑ i : Fin 9, (u i) ^ 2) ≤
      costLagrangian w x u := by
  rw [costLagrangian_apply]
  have hst := costStateTerm_nonneg w.hlam hx
  have hquad : (Finset.univ.inf' Finset.univ_nonempty w.b) * (∑ i : Fin 9, (u i) ^ 2) ≤
      ∑ i : Fin 9, w.b i * (u i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le w.b (Finset.mem_univ i)) (sq_nonneg _)
  linarith

/-- Coercive quadratic lower bound `(1 / 2) (minᵢ bᵢ) ∑ᵢ uᵢ² - a₁ ≤ costLagrangian w x u` for any
`x ∈ ODE.nonnegOrthant (Fin 7)` and any positive constant `a₁ > 0`. -/
theorem costLagrangian_coercive_lower_bound (w : CostWeights) {x : EuclideanSpace ℝ (Fin 7)}
    (hx : x ∈ ODE.nonnegOrthant (Fin 7)) {a₁ : ℝ} (ha₁ : 0 < a₁) (u : Fin 9 → ℝ) :
    (1 / 2 : ℝ) * (Finset.univ.inf' Finset.univ_nonempty w.b) * (∑ i : Fin 9, (u i) ^ 2) - a₁ ≤
      costLagrangian w x u :=
  by linarith [costLagrangian_ge_quad w hx u]

/-- Global existence of an optimal admissible control minimizing `costObj` over
`IsAdmissibleControl p.uMax T` from any initial state `x₀ ∈ ODE.massSimplex (Fin 7) p.N`. -/
theorem exists_optimal_costControl (p : CovidParams) (w : CostWeights) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N) :
    ∃ (uStar : ℝ → (Fin 9 → ℝ)) (huStar : IsAdmissibleControl p.uMax T uStar),
      ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl p.uMax T u),
        costObj p w hT x₀ uStar huStar.1 ≤ costObj p w hT x₀ u hu.1 := by
  rcases eq_or_lt_of_le hT with hT0 | _
  · subst hT0
    refine ⟨0, IsAdmissibleControl.zero p.huMax0, fun u hu ↦ ?_⟩
    simp [costObj_apply]
  · let F₀ : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7) :=
      fun x ↦ covidDrift p (ODE.clampCube p.hN.le x)
    let F : Fin 9 → EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7) :=
      fun k x ↦ covidControlCol p (ODE.clampCube p.hN.le x) k
    have hclamp_lip :
        LocallyLipschitz (ODE.clampCube (ι := Fin 7) p.hN.le) :=
      (ODE.lipschitzWith_one_clampCube p.hN.le).locallyLipschitz
    have hF₀_lip : LocallyLipschitz F₀ :=
      (locallyLipschitz_covidDrift p).comp hclamp_lip
    have hF_lip : ∀ k, LocallyLipschitz (F k) :=
      fun k ↦ (locallyLipschitz_covidControlCol p k).comp hclamp_lip
    let M : ℝ := max (covidDriftBound p * p.N) (3 * (covidZetaSum p + covidTauSum p) * p.N)
    have hM_nn : 0 ≤ M :=
      le_trans (mul_nonneg (covidDriftBound_nonneg p) p.hN.le) (le_max_left _ _)
    have hF₀_lin : ∀ x, ‖F₀ x‖ ≤ M * (1 + ‖x‖) := fun x ↦ by
      have h1 : ‖F₀ x‖ ≤ M :=
        (norm_covidDrift_le_linear (ODE.clampCube_mem_boxCube p.hN.le x)).trans (le_max_left _ _)
      exact h1.trans (le_mul_of_one_le_right hM_nn (by linarith [norm_nonneg x]))
    have hF_lin : ∀ k x, ‖F k x‖ ≤ M * (1 + ‖x‖) := fun k x ↦ by
      have h1 : ‖F k x‖ ≤ M :=
        (norm_covidControlCol_le_on_boxCube (ODE.clampCube_mem_boxCube p.hN.le x) k).trans
          (le_max_right _ _)
      exact h1.trans (le_mul_of_one_le_right hM_nn (by linarith [norm_nonneg x]))
    have hadm_of_ctrl : ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl p.uMax T u),
        IsControlAffineAdmissible x₀ T (controlBox p.uMax) F₀ F
          (covidTraj p hT x₀ u hu.1) u := fun u hu ↦ by
      rw [isControlAffineAdmissible_iff]
      refine ⟨hu.1, hu.2, continuousOn_covidTraj p hT x₀ u hu.1, fun t ht ↦ ?_⟩
      rw [covidTraj_eq_add_intervalIntegral p hT hx₀ hu t ht]
      congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hcl : ODE.clampCube p.hN.le (covidTraj p hT x₀ u hu.1 s) =
          covidTraj p hT x₀ u hu.1 s :=
        ODE.clampCube_eq_self p.hN.le (covidTraj_mem_boxCube p hT hx₀ hu.1 s hsT)
      simp only [F₀, F, hcl, covidField_eq_affine_sum]
    obtain ⟨yStar, uStar, hadmStar, hmin⟩ :=
      exists_optimalControl_controlAffine_min_of_linearGrowth hT
        (isCompact_controlBox p.uMax) (convex_controlBox p.uMax)
        ⟨0, zero_mem_controlBox p.huMax0⟩ hF₀_lip hF_lip hM_nn
        hF₀_lin hF_lin x₀
        (L := fun _ x v ↦ costLagrangian w x v) (contDiff_costLagrangian w 1)
        (fun _ _ x ↦ convexOn_costLagrangian_controlBox p w x) (φ := fun _ ↦ 0) continuous_const
    obtain ⟨huStar_meas, huStar_mem, hyStar_cont, hyStar_int⟩ :=
      isControlAffineAdmissible_iff.mp hadmStar
    have huStar : IsAdmissibleControl p.uMax T uStar := ⟨huStar_meas, huStar_mem⟩
    have hyStar_eq : EqOn yStar (covidTraj p hT x₀ uStar huStar.1) (Icc 0 T) := by
      refine (isCaratheodoryLipschitzOn_clampedCovidField p hT
        huStar_meas).eqOn_forwardSol_of_eq_add_intervalIntegral hyStar_cont fun t ht ↦ ?_
      rw [hyStar_int t ht]
      congr 1; refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp huStar_mem] with s hsu hst
      rw [uIoc_of_le ht.1] at hst
      have hsT : s ∈ Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
      rw [clampedCovidField_def, clampControl_eq_self p.huMax0 (hsu hsT), covidField_eq_affine_sum]
    refine ⟨uStar, huStar, fun u hu ↦ ?_⟩
    have hle := hmin (covidTraj p hT x₀ u hu.1) u (hadm_of_ctrl u hu)
    rw [← costObj_eq_bolzaCost p w hT x₀ u hu.1, Dynamics.bolzaCost_apply, add_zero] at hle
    have hint_eq : (∫ t in (0 : ℝ)..T, costLagrangian w (yStar t) (uStar t)) =
        costObj p w hT x₀ uStar huStar.1 := by
      rw [costObj_apply]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT] at ht
      rw [hyStar_eq ht]
    linarith

end CostExistence

/-! ### Cost Hamiltonian, backward adjoint ODE, and optimal control characterization -/

section CostCharacterization

/-- Pontryagin Hamiltonian for the cost minimization problem:
`H(x, α, u) = L₁(x, u) + ⟪α, f₀(x, u)⟫`. -/
noncomputable def costHamiltonian (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) : ℝ :=
  Dynamics.pontryaginHamiltonian (fun _ z v ↦ covidField p z v)
    (fun _ z v ↦ costLagrangian w z v) 0 x α u

theorem costHamiltonian_def (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    costHamiltonian p w x α u =
      Dynamics.pontryaginHamiltonian (fun _ z v ↦ covidField p z v)
        (fun _ z v ↦ costLagrangian w z v) 0 x α u := by rfl

@[simp, grind =] theorem costHamiltonian_apply (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    costHamiltonian p w x α u = costLagrangian w x u + ⟪α, covidField p x u⟫ := by
  rw [costHamiltonian_def, Dynamics.pontryaginHamiltonian_apply]

/-- Coordinate sum representation `(∑ᵢ αᵢ f_{0,i}(x, u)) + L₁(x, u)` of `costHamiltonian`. -/
theorem costHamiltonian_eq_sum (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    costHamiltonian p w x α u =
      (∑ i : Fin 7, α i * covidField p x u i) + costLagrangian w x u := by
  rw [costHamiltonian_def, pontryaginHamiltonian_euclid_eq, add_comm]

/-- Spatial gradient vector `∂L₁/∂x = (0, λ₁, λ₂, λ₃, λ₄, 0, 0)` in `EuclideanSpace ℝ (Fin 7)`. -/
noncomputable def costStateGrad (w : CostWeights) : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 ![0, w.lam 0, w.lam 1, w.lam 2, w.lam 3, 0, 0]

theorem costStateGrad_def (w : CostWeights) :
    costStateGrad w = WithLp.toLp 2 ![0, w.lam 0, w.lam 1, w.lam 2, w.lam 3, 0, 0] := by rfl

@[simp, grind =] theorem costStateGrad_apply_0 (w : CostWeights) : costStateGrad w 0 = 0 := by rfl
@[simp, grind =] theorem costStateGrad_apply_1 (w : CostWeights) :
    costStateGrad w 1 = w.lam 0 := by rfl
@[simp, grind =] theorem costStateGrad_apply_2 (w : CostWeights) :
    costStateGrad w 2 = w.lam 1 := by rfl
@[simp, grind =] theorem costStateGrad_apply_3 (w : CostWeights) :
    costStateGrad w 3 = w.lam 2 := by rfl
@[simp, grind =] theorem costStateGrad_apply_4 (w : CostWeights) :
    costStateGrad w 4 = w.lam 3 := by rfl
@[simp, grind =] theorem costStateGrad_apply_5 (w : CostWeights) : costStateGrad w 5 = 0 := by rfl
@[simp, grind =] theorem costStateGrad_apply_6 (w : CostWeights) : costStateGrad w 6 = 0 := by rfl

/-- Inner-product representation `⟪costStateGrad w, y⟫ = costStateTerm w.lam y`. -/
theorem inner_costStateGrad (w : CostWeights) (y : EuclideanSpace ℝ (Fin 7)) :
    ⟪costStateGrad w, y⟫ = costStateTerm w.lam y := by
  rw [PiLp.inner_apply, Fin.sum_univ_seven]
  simp only [RCLike.inner_apply, conj_trivial, costStateGrad_apply_0, costStateGrad_apply_1,
    costStateGrad_apply_2, costStateGrad_apply_3, costStateGrad_apply_4, costStateGrad_apply_5,
    costStateGrad_apply_6, costStateTerm_apply]
  ring

/-- Backward adjoint trajectory `α : ℝ → EuclideanSpace ℝ (Fin 7)` on `[0, T]` for the cost
minimization problem with terminal condition `α(T) = 0`. -/
noncomputable def costAdjointTraj (p : CovidParams) (w : CostWeights) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    ℝ → EuclideanSpace ℝ (Fin 7) :=
  covidAdjointTraj p hT hx₀ hu
    (integrableOn_const (C := costStateGrad w) (hs := measure_Icc_lt_top.ne))

theorem costAdjointTraj_def (p : CovidParams) (w : CostWeights) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    costAdjointTraj p w hT hx₀ hu =
      covidAdjointTraj p hT hx₀ hu
        (integrableOn_const (C := costStateGrad w) (hs := measure_Icc_lt_top.ne)) := by rfl

/-- Zero terminal transversality condition `α(T) = 0` for `costAdjointTraj` when no terminal state
cost is present. -/
@[simp, grind =] theorem costAdjointTraj_terminal (p : CovidParams) (w : CostWeights)
    {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    costAdjointTraj p w hT hx₀ hu T = 0 := by
  rw [costAdjointTraj_def, covidAdjointTraj_terminal]

/-- Continuity of `costAdjointTraj` on `[0, T]`. -/
theorem continuousOn_costAdjointTraj (p : CovidParams) (w : CostWeights) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    ContinuousOn (costAdjointTraj p w hT hx₀ hu) (Icc 0 T) := by
  rw [costAdjointTraj_def]; exact continuousOn_covidAdjointTraj p hT hx₀ hu _

/-- Seven-component coordinatewise ODE satisfied a.e. on `[0, T]` by `costAdjointTraj`. -/
def HasCostAdjointCoordDeriv (p : CovidParams) (w : CostWeights)
    (x : ℝ → EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (α : ℝ → EuclideanSpace ℝ (Fin 7)) (t : ℝ) : Prop :=
  HasDerivAt (fun s ↦ α s 0)
      ((α t 0 - α t 1) / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) *
        covidForce p (x t)) t ∧
    HasDerivAt (fun s ↦ α s 1) ((α t 1 - α t 2) * (1 - u t 5) * p.tauEIa - w.lam 0) t ∧
    HasDerivAt (fun s ↦ α s 2)
      ((α t 0 - α t 1) * x t 0 / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) * p.zetaIaS +
        (1 - u t 5) * ((α t 2 - α t 3) * p.tauIaIs + (α t 2 - α t 5) * p.tauIaR) - w.lam 1) t ∧
    HasDerivAt (fun s ↦ α s 3)
      ((α t 0 - α t 1) * x t 0 / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) * p.zetaIsS +
        (1 - u t 6 - u t 7) * ((α t 3 - α t 5) * p.tauIsR + (α t 3 - α t 4) * p.tauIsH +
          (α t 3 - α t 6) * p.tauIsD) - w.lam 2) t ∧
    HasDerivAt (fun s ↦ α s 4)
      ((α t 0 - α t 1) * x t 0 / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) * p.zetaHS +
        (1 - u t 8) * (α t 4 - α t 6) * p.tauHD + u t 8 * (α t 4 - α t 5) * p.tauHR - w.lam 3) t ∧
    HasDerivAt (fun s ↦ α s 5) ((α t 5 - α t 0) * (1 - u t 2 - u t 3 - u t 4) * p.tauRS) t ∧
    HasDerivAt (fun s ↦ α s 6) 0 t

theorem hasCostAdjointCoordDeriv_def (p : CovidParams) (w : CostWeights)
    (x : ℝ → EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (α : ℝ → EuclideanSpace ℝ (Fin 7)) (t : ℝ) :
    HasCostAdjointCoordDeriv p w x u α t =
      (HasDerivAt (fun s ↦ α s 0)
          ((α t 0 - α t 1) / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) *
            covidForce p (x t)) t ∧
        HasDerivAt (fun s ↦ α s 1) ((α t 1 - α t 2) * (1 - u t 5) * p.tauEIa - w.lam 0) t ∧
        HasDerivAt (fun s ↦ α s 2)
          ((α t 0 - α t 1) * x t 0 / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) * p.zetaIaS +
            (1 - u t 5) * ((α t 2 - α t 3) * p.tauIaIs + (α t 2 - α t 5) * p.tauIaR) - w.lam 1) t ∧
        HasDerivAt (fun s ↦ α s 3)
          ((α t 0 - α t 1) * x t 0 / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) * p.zetaIsS +
            (1 - u t 6 - u t 7) * ((α t 3 - α t 5) * p.tauIsR + (α t 3 - α t 4) * p.tauIsH +
              (α t 3 - α t 6) * p.tauIsD) - w.lam 2) t ∧
        HasDerivAt (fun s ↦ α s 4)
          ((α t 0 - α t 1) * x t 0 / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) * p.zetaHS +
            (1 - u t 8) * (α t 4 - α t 6) * p.tauHD + u t 8 * (α t 4 - α t 5) * p.tauHR -
              w.lam 3) t ∧
        HasDerivAt (fun s ↦ α s 5) ((α t 5 - α t 0) * (1 - u t 2 - u t 3 - u t 4) * p.tauRS) t ∧
        HasDerivAt (fun s ↦ α s 6) 0 t) := by rfl

@[simp, grind =] theorem hasCostAdjointCoordDeriv_iff {p : CovidParams} {w : CostWeights}
    {x : ℝ → EuclideanSpace ℝ (Fin 7)} {u : ℝ → (Fin 9 → ℝ)}
    {α : ℝ → EuclideanSpace ℝ (Fin 7)} {t : ℝ} :
    HasCostAdjointCoordDeriv p w x u α t ↔
      HasDerivAt (fun s ↦ α s 0)
          ((α t 0 - α t 1) / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) *
            covidForce p (x t)) t ∧
        HasDerivAt (fun s ↦ α s 1) ((α t 1 - α t 2) * (1 - u t 5) * p.tauEIa - w.lam 0) t ∧
        HasDerivAt (fun s ↦ α s 2)
          ((α t 0 - α t 1) * x t 0 / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) * p.zetaIaS +
            (1 - u t 5) * ((α t 2 - α t 3) * p.tauIaIs + (α t 2 - α t 5) * p.tauIaR) - w.lam 1) t ∧
        HasDerivAt (fun s ↦ α s 3)
          ((α t 0 - α t 1) * x t 0 / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) * p.zetaIsS +
            (1 - u t 6 - u t 7) * ((α t 3 - α t 5) * p.tauIsR + (α t 3 - α t 4) * p.tauIsH +
              (α t 3 - α t 6) * p.tauIsD) - w.lam 2) t ∧
        HasDerivAt (fun s ↦ α s 4)
          ((α t 0 - α t 1) * x t 0 / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) * p.zetaHS +
            (1 - u t 8) * (α t 4 - α t 6) * p.tauHD + u t 8 * (α t 4 - α t 5) * p.tauHR -
              w.lam 3) t ∧
        HasDerivAt (fun s ↦ α s 5) ((α t 5 - α t 0) * (1 - u t 2 - u t 3 - u t 4) * p.tauRS) t ∧
        HasDerivAt (fun s ↦ α s 6) 0 t := by rfl

/-- `costAdjointTraj` satisfies all seven scalar adjoint differential equations a.e. on `[0, T]`. -/
theorem ae_hasDerivAt_costAdjointTraj_coords (p : CovidParams) (w : CostWeights)
    {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasCostAdjointCoordDeriv p w (covidTraj p hT x₀ u hu.1) u
        (costAdjointTraj p w hT hx₀ hu) t := by
  have hadj := ae_hasDerivAt_covidAdjointTraj p hT hx₀ hu
    (integrableOn_const (C := costStateGrad w) (hs := measure_Icc_lt_top.ne))
  filter_upwards [hadj] with t ht
  rw [← costAdjointTraj_def] at ht
  have hc (i : Fin 7) : HasDerivAt (fun s ↦ costAdjointTraj p w hT hx₀ hu s i)
      ((-(covidStateJacobian p (covidTraj p hT x₀ u hu.1 t) (u t)).adjoint
        (costAdjointTraj p w hT hx₀ hu t) - costStateGrad w) i) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 7) i).hasFDerivAt.comp_hasDerivAt t ht
  rw [hasCostAdjointCoordDeriv_iff]
  refine ⟨(hc 0).congr_deriv ?_, (hc 1).congr_deriv ?_, (hc 2).congr_deriv ?_,
    (hc 3).congr_deriv ?_, (hc 4).congr_deriv ?_, (hc 5).congr_deriv ?_, (hc 6).congr_deriv ?_⟩
  · rw [PiLp.sub_apply, PiLp.neg_apply, neg_covidStateJacobian_adjoint_apply_0,
      costStateGrad_apply_0, sub_zero]
  · rw [PiLp.sub_apply, PiLp.neg_apply, neg_covidStateJacobian_adjoint_apply_1,
      costStateGrad_apply_1]
  · rw [PiLp.sub_apply, PiLp.neg_apply, neg_covidStateJacobian_adjoint_apply_2,
      costStateGrad_apply_2]
  · rw [PiLp.sub_apply, PiLp.neg_apply, neg_covidStateJacobian_adjoint_apply_3,
      costStateGrad_apply_3]
  · rw [PiLp.sub_apply, PiLp.neg_apply, neg_covidStateJacobian_adjoint_apply_4,
      costStateGrad_apply_4]
  · rw [PiLp.sub_apply, PiLp.neg_apply, neg_covidStateJacobian_adjoint_apply_5,
      costStateGrad_apply_5, sub_zero]
  · rw [PiLp.sub_apply, PiLp.neg_apply, neg_covidStateJacobian_adjoint_apply_6,
      costStateGrad_apply_6, sub_zero]

/-- Unconstrained stationary control vector `ω* = (ω₁*, ..., ω₉*)` solving `∂H/∂uₖ = 0`:
`ωₖ*(x, α) = -⟪α, f_{2,k}(x)⟫ / bₖ`. -/
noncomputable def costUnconstrainedOpt (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) : Fin 9 → ℝ :=
  fun k ↦ -⟪α, covidControlCol p x k⟫ / w.b k

theorem costUnconstrainedOpt_def (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    costUnconstrainedOpt p w x α = fun k ↦ -⟪α, covidControlCol p x k⟫ / w.b k := by rfl

@[simp, grind =] theorem costUnconstrainedOpt_apply (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) (k : Fin 9) :
    costUnconstrainedOpt p w x α k = -⟪α, covidControlCol p x k⟫ / w.b k := by rfl

/-- Explicit coordinate formula for `ω₁*`. -/
theorem costUnconstrainedOpt_apply_0 (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    costUnconstrainedOpt p w x α 0 =
      x 0 * (α 1 - α 0) * covidForce p x / (w.b 0 * p.N) := by
  have hN := p.hN.ne'; have hb := (w.hb 0).ne'
  rw [costUnconstrainedOpt_apply, inner_covidControlCol_0]; field_simp [hN, hb]; ring

/-- Explicit coordinate formula for `ω₂*`. -/
theorem costUnconstrainedOpt_apply_1 (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    costUnconstrainedOpt p w x α 1 =
      x 0 * (α 0 - α 1) * covidForce p x / (w.b 1 * p.N) := by
  have hN := p.hN.ne'; have hb := (w.hb 1).ne'
  rw [costUnconstrainedOpt_apply, inner_covidControlCol_1]; field_simp [hN, hb]; ring

/-- Explicit coordinate formula for `ω₃*`. -/
theorem costUnconstrainedOpt_apply_2 (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    costUnconstrainedOpt p w x α 2 =
      x 0 * (α 1 - α 0) * covidForce p x / (w.b 2 * p.N) +
        (α 0 - α 5) * p.tauRS * x 5 / w.b 2 := by
  have hN := p.hN.ne'; have hb := (w.hb 2).ne'
  rw [costUnconstrainedOpt_apply, inner_covidControlCol_2]; field_simp [hN, hb]; ring

/-- Explicit coordinate formula for `ω₄*`. -/
theorem costUnconstrainedOpt_apply_3 (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    costUnconstrainedOpt p w x α 3 =
      x 0 * (α 1 - α 0) * covidForce p x / (w.b 3 * p.N) +
        (α 0 - α 5) * p.tauRS * x 5 / w.b 3 := by
  have hN := p.hN.ne'; have hb := (w.hb 3).ne'
  rw [costUnconstrainedOpt_apply, inner_covidControlCol_3]; field_simp [hN, hb]; ring

/-- Explicit coordinate formula for `ω₅*`. -/
theorem costUnconstrainedOpt_apply_4 (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    costUnconstrainedOpt p w x α 4 =
      x 0 * (α 1 - α 0) * covidForce p x / (w.b 4 * p.N) +
        (α 0 - α 5) * p.tauRS * x 5 / w.b 4 := by
  have hN := p.hN.ne'; have hb := (w.hb 4).ne'
  rw [costUnconstrainedOpt_apply, inner_covidControlCol_4]; field_simp [hN, hb]; ring

/-- Explicit coordinate formula for `ω₆*`. -/
theorem costUnconstrainedOpt_apply_5 (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    costUnconstrainedOpt p w x α 5 =
      ((α 2 - α 1) * p.tauEIa * x 1 + (α 3 - α 2) * p.tauIaIs * x 2 +
        (α 5 - α 2) * p.tauIaR * x 2) / w.b 5 := by
  rw [costUnconstrainedOpt_apply, inner_covidControlCol_5]; ring

/-- Explicit coordinate formula for `ω₇*`. -/
theorem costUnconstrainedOpt_apply_6 (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    costUnconstrainedOpt p w x α 6 =
      ((α 4 * p.tauIsH + α 5 * p.tauIsR + α 6 * p.tauIsD -
        α 3 * (p.tauIsR + p.tauIsH + p.tauIsD)) * x 3) / w.b 6 := by
  rw [costUnconstrainedOpt_apply, inner_covidControlCol_6]; ring

/-- Explicit coordinate formula for `ω₈*`. -/
theorem costUnconstrainedOpt_apply_7 (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    costUnconstrainedOpt p w x α 7 =
      ((α 4 * p.tauIsH + α 5 * p.tauIsR + α 6 * p.tauIsD -
        α 3 * (p.tauIsR + p.tauIsH + p.tauIsD)) * x 3) / w.b 7 := by
  rw [costUnconstrainedOpt_apply, inner_covidControlCol_7]; ring

/-- Explicit coordinate formula for `ω₉*`. -/
theorem costUnconstrainedOpt_apply_8 (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    costUnconstrainedOpt p w x α 8 =
      ((α 4 - α 5) * p.tauHR + (α 6 - α 4) * p.tauHD) * x 4 / w.b 8 := by
  rw [costUnconstrainedOpt_apply, inner_covidControlCol_8]; ring

/-- Separable quadratic representation of `costHamiltonian` matching
`Dynamics.separableQuadObjective`. -/
theorem costHamiltonian_eq_separableQuadObjective (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    costHamiltonian p w x α u =
      Dynamics.separableQuadObjective (fun i ↦ w.b i / 2)
        (fun i ↦ -⟪α, covidControlCol p x i⟫)
        (costStateTerm w.lam x + ⟪α, covidDrift p x⟫) u := by
  rw [costHamiltonian_apply, costLagrangian_apply, covidField_eq_affine_sum, inner_add_right,
    inner_sum, Dynamics.separableQuadObjective_apply]
  have hsum : (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * (u i) ^ 2 +
        ∑ i : Fin 9, ⟪α, u i • covidControlCol p x i⟫ =
      ∑ i : Fin 9, (w.b i / 2 * (u i) ^ 2 - -⟪α, covidControlCol p x i⟫ * u i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right]; ring
  linarith

/-- Partial derivative of `costHamiltonian` with respect to the `i`-th control coordinate `u i`,
together with unconstrained stationarity `∂H/∂uᵢ = 0 ↔ uᵢ = ωᵢ*(x, α)`. -/
theorem hasDerivAt_costHamiltonian_coord (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) (i : Fin 9) :
    HasDerivAt (fun r ↦ costHamiltonian p w x α (Function.update u i r))
        (⟪α, covidControlCol p x i⟫ + w.b i * u i) (u i) ∧
      (⟪α, covidControlCol p x i⟫ + w.b i * u i = 0 ↔
        u i = costUnconstrainedOpt p w x α i) := by
  refine ⟨?_, ?_⟩
  · have hfun : (fun r ↦ costHamiltonian p w x α (Function.update u i r)) =
        fun r ↦ Dynamics.quadControlObjective (w.b i / 2) (-⟪α, covidControlCol p x i⟫)
          ((∑ j ∈ Finset.univ.erase i,
              (w.b j / 2 * (u j) ^ 2 - -⟪α, covidControlCol p x j⟫ * u j)) +
            (costStateTerm w.lam x + ⟪α, covidDrift p x⟫)) r := by
      ext r
      rw [costHamiltonian_eq_separableQuadObjective, Dynamics.separableQuadObjective_apply,
        Dynamics.quadControlObjective_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        Function.update_self]
      have herase : ∑ j ∈ Finset.univ.erase i,
          (w.b j / 2 * (Function.update u i r j) ^ 2 -
            -⟪α, covidControlCol p x j⟫ * Function.update u i r j) =
          ∑ j ∈ Finset.univ.erase i,
            (w.b j / 2 * (u j) ^ 2 - -⟪α, covidControlCol p x j⟫ * u j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [herase]; ring
    rw [hfun]
    exact (Dynamics.hasDerivAt_quadControlObjective _ _ _ (u i)).congr_deriv (by ring)
  · have hb := (w.hb i).ne'
    rw [costUnconstrainedOpt_apply]
    constructor <;> intro h
    · rw [eq_div_iff hb]; linarith
    · rw [eq_div_iff hb] at h; linarith

/-- Box-clamped optimal control feedback `u*(x, α) = clampControl p.huMax0 (ω*(x, α))`. -/
noncomputable def costClampedOpt (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) : Fin 9 → ℝ :=
  clampControl p.huMax0 (costUnconstrainedOpt p w x α)

theorem costClampedOpt_def (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    costClampedOpt p w x α = clampControl p.huMax0 (costUnconstrainedOpt p w x α) := by rfl

@[simp, grind =] theorem costClampedOpt_apply (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) (i : Fin 9) :
    costClampedOpt p w x α i =
      (Set.projIcc 0 p.uMax p.huMax0 (costUnconstrainedOpt p w x α i) : ℝ) := by
  rw [costClampedOpt_def, clampControl_apply]

/-- `costClampedOpt p w x α` always belongs to `controlBox p.uMax`. -/
theorem costClampedOpt_mem_controlBox (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    costClampedOpt p w x α ∈ controlBox p.uMax := by
  rw [costClampedOpt_def]; exact clampControl_mem_controlBox p.huMax0 _

/-- Equivalence between `costClampedOpt` and `Dynamics.separableQuadMinimizer`. -/
theorem costClampedOpt_eq_separableQuadMinimizer (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    costClampedOpt p w x α =
      Dynamics.separableQuadMinimizer (l := fun _ ↦ 0) (u := fun _ ↦ p.uMax)
        (fun _ ↦ p.huMax0) (fun i ↦ w.b i / 2) (fun i ↦ -⟪α, covidControlCol p x i⟫) := by
  ext i
  rw [costClampedOpt_apply, Dynamics.separableQuadMinimizer_apply,
    Dynamics.quadControlMinimizer_apply, costUnconstrainedOpt_apply]
  congr 2; ring

/-- Min-max formula `costClampedOpt p w x α i = min (max 0 (ωᵢ*(x, α))) p.uMax`. -/
theorem costClampedOpt_eq_min_max (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) (i : Fin 9) :
    costClampedOpt p w x α i = min (max 0 (costUnconstrainedOpt p w x α i)) p.uMax := by
  rw [costClampedOpt_apply]
  rcases le_total (costUnconstrainedOpt p w x α i) 0 with hle | hge
  · rw [Set.projIcc_of_le_left p.huMax0 hle, max_eq_left hle, min_eq_left p.huMax0]
  · rcases le_total (costUnconstrainedOpt p w x α i) p.uMax with hu | hu
    · rw [Set.projIcc_of_mem p.huMax0 ⟨hge, hu⟩, max_eq_right hge, min_eq_left hu]
    · rw [Set.projIcc_of_right_le p.huMax0 hu, max_eq_right hge, min_eq_right hu]

/-- Three-branch piecewise characterization of `costClampedOpt` matching `\eqref{characSyst}`. -/
theorem costClampedOpt_piecewise (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) (i : Fin 9) :
    (costUnconstrainedOpt p w x α i ≤ 0 → costClampedOpt p w x α i = 0) ∧
      (0 < costUnconstrainedOpt p w x α i ∧ costUnconstrainedOpt p w x α i < p.uMax →
        costClampedOpt p w x α i = costUnconstrainedOpt p w x α i) ∧
      (p.uMax ≤ costUnconstrainedOpt p w x α i → costClampedOpt p w x α i = p.uMax) := by
  rw [costClampedOpt_apply]
  refine ⟨fun hle ↦ by rw [Set.projIcc_of_le_left p.huMax0 hle],
    fun ⟨hgt, hlt⟩ ↦ by rw [Set.projIcc_of_mem p.huMax0 ⟨hgt.le, hlt.le⟩],
    fun hge ↦ by rw [Set.projIcc_of_right_le p.huMax0 hge]⟩

/-- Conditional `if`-`then`-`else` form of the three-branch clamped control formula. -/
theorem costClampedOpt_apply_eq_ite (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) (i : Fin 9) :
    costClampedOpt p w x α i =
      if costUnconstrainedOpt p w x α i ≤ 0 then 0
      else if costUnconstrainedOpt p w x α i < p.uMax then costUnconstrainedOpt p w x α i
      else p.uMax := by
  obtain ⟨h1, h2, h3⟩ := costClampedOpt_piecewise p w x α i
  split_ifs with hle hlt
  · exact h1 hle
  · exact h2 ⟨lt_of_not_ge hle, hlt⟩
  · exact h3 (not_lt.mp hlt)

/-- Pointwise minimization of `costHamiltonian p w x α` over `controlBox p.uMax` by
`costClampedOpt p w x α`. -/
theorem isMinOn_costHamiltonian_costClampedOpt (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    IsMinOn (costHamiltonian p w x α) (controlBox p.uMax) (costClampedOpt p w x α) := by
  have hfun : costHamiltonian p w x α =
      Dynamics.separableQuadObjective (fun i ↦ w.b i / 2)
        (fun i ↦ -⟪α, covidControlCol p x i⟫)
        (costStateTerm w.lam x + ⟪α, covidDrift p x⟫) :=
    funext (costHamiltonian_eq_separableQuadObjective p w x α)
  rw [hfun, costClampedOpt_eq_separableQuadMinimizer]
  exact Dynamics.isMinOn_separableQuadObjective (fun _ ↦ p.huMax0)
    (fun i ↦ half_pos (w.hb i)) _ _

/-- Unique characterization of pointwise `costHamiltonian` minimizers on `controlBox p.uMax`. -/
theorem isMinOn_costHamiltonian_iff (p : CovidParams) (w : CostWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) {v : Fin 9 → ℝ} (hv : v ∈ controlBox p.uMax) :
    IsMinOn (costHamiltonian p w x α) (controlBox p.uMax) v ↔ v = costClampedOpt p w x α := by
  have hfun : costHamiltonian p w x α =
      Dynamics.separableQuadObjective (fun i ↦ w.b i / 2)
        (fun i ↦ -⟪α, covidControlCol p x i⟫)
        (costStateTerm w.lam x + ⟪α, covidDrift p x⟫) :=
    funext (costHamiltonian_eq_separableQuadObjective p w x α)
  rw [hfun, costClampedOpt_eq_separableQuadMinimizer]
  exact Dynamics.isMinOn_separableQuadObjective_iff (fun _ ↦ p.huMax0)
    (fun i ↦ half_pos (w.hb i)) _ hv

private lemma nonneg_of_forall_Ioc_add_mul_nonneg {I₁ K : ℝ}
    (h : ∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ I₁ + ε * K) : 0 ≤ I₁ := by
  by_contra hlt
  push Not at hlt
  set M := |K| + 1
  have hM_pos : 0 < M := by positivity
  set ε := min (1 : ℝ) (-I₁ / (2 * M))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le2 : ε ≤ -I₁ / (2 * M) := min_le_right _ _
  have hεK : ε * K ≤ -I₁ / 2 := by
    calc ε * K ≤ ε * |K| := mul_le_mul_of_nonneg_left (le_abs_self K) hε_pos.le
      _ ≤ ε * M := mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) hε_pos.le
      _ ≤ (-I₁ / (2 * M)) * M := mul_le_mul_of_nonneg_right hε_le2 hM_pos.le
      _ = -I₁ / 2 := by field_simp [hM_pos.ne']
  linarith [h ε ⟨hε_pos, hε_le1⟩]

private lemma projIcc_variational_sq_bound {uMax ω u : ℝ} (huMax : 0 ≤ uMax)
    (hu : u ∈ Icc 0 uMax) :
    (u - ω) * ((Set.projIcc 0 uMax huMax ω : ℝ) - u) ≤
      -((Set.projIcc 0 uMax huMax ω : ℝ) - u) ^ 2 := by
  set v : ℝ := (Set.projIcc 0 uMax huMax ω : ℝ)
  have hvi : (v - ω) * (v - u) ≤ 0 := by
    rcases le_total ω 0 with hle | hge
    · have hv0 : v = 0 := by simp [v, Set.projIcc_of_le_left huMax hle]
      rw [hv0]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hu.1])
    · rcases le_total ω uMax with hle2 | hge2
      · have hvω : v = ω := by simp [v, Set.projIcc_of_mem huMax ⟨hge, hle2⟩]
        rw [hvω, sub_self, zero_mul]
      · have hvu : v = uMax := by simp [v, Set.projIcc_of_right_le huMax hge2]
        rw [hvu]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hu.2])
  nlinarith

/-- Pontryagin characterization of any optimal admissible control `uStar` minimizing `costObj`:
with state trajectory `xStar = covidTraj p hT x₀ uStar huStar.1` and backward costate trajectory
`αStar = costAdjointTraj p w hT hx₀ huStar`, `αStar(T) = 0`, `αStar` satisfies the seven-component
adjoint ODE a.e. on `[0, T]`, `uStar(t)` minimizes `costHamiltonian` over `controlBox p.uMax` a.e.
on `[0, T]`, and `uStar(t)` equals the three-branch clamped control `costClampedOpt` a.e. on
`[0, T]`. -/
theorem charac_costOptimalControl (p : CovidParams) (w : CostWeights) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {uStar : ℝ → (Fin 9 → ℝ)} (huStar : IsAdmissibleControl p.uMax T uStar)
    (hOpt : ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl p.uMax T u),
      costObj p w hT x₀ uStar huStar.1 ≤ costObj p w hT x₀ u hu.1) :
    let xStar := covidTraj p hT x₀ uStar huStar.1
    let αStar := costAdjointTraj p w hT hx₀ huStar
    αStar T = 0 ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), HasCostAdjointCoordDeriv p w xStar uStar αStar t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        IsMinOn (costHamiltonian p w (xStar t) (αStar t)) (controlBox p.uMax) (uStar t)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ i : Fin 9,
        uStar t i = costClampedOpt p w (xStar t) (αStar t) i ∧
          uStar t i =
            (if costUnconstrainedOpt p w (xStar t) (αStar t) i ≤ 0 then 0
             else if costUnconstrainedOpt p w (xStar t) (αStar t) i < p.uMax then
               costUnconstrainedOpt p w (xStar t) (αStar t) i
             else p.uMax)) := by
  intro xStar αStar
  refine ⟨costAdjointTraj_terminal p w hT hx₀ huStar,
    ae_hasDerivAt_costAdjointTraj_coords p w hT hx₀ huStar, ?_⟩
  let ω : ℝ → (Fin 9 → ℝ) := fun t ↦ costUnconstrainedOpt p w (xStar t) (αStar t)
  let v : ℝ → (Fin 9 → ℝ) := fun t ↦ costClampedOpt p w (xStar t) (αStar t)
  have hx_cont : ContinuousOn xStar (Icc 0 T) := continuousOn_covidTraj p hT x₀ uStar huStar.1
  have hα_cont : ContinuousOn αStar (Icc 0 T) := continuousOn_costAdjointTraj p w hT hx₀ huStar
  have hω_cont : ContinuousOn ω (Icc 0 T) := by
    refine continuousOn_pi.mpr fun k ↦ ?_
    have hcol : ContinuousOn (fun t ↦ covidControlCol p (xStar t) k) (Icc 0 T) :=
      (continuous_covidControlCol p k).comp_continuousOn hx_cont
    exact ((continuous_inner.comp_continuousOn (hα_cont.prodMk hcol)).neg).div_const (w.b k)
  have hv_cont : ContinuousOn v (Icc 0 T) :=
    (continuous_clampControl p.huMax0).comp_continuousOn hω_cont
  have hv_adm : IsAdmissibleControl p.uMax T v :=
    ⟨hv_cont.aestronglyMeasurable measurableSet_Icc,
      Eventually.of_forall fun t ↦ costClampedOpt_mem_controlBox p w (xStar t) (αStar t)⟩
  obtain ⟨Mω, hMω⟩ := isCompact_Icc.exists_bound_of_continuousOn hω_cont
  set Bω := max Mω 0
  have hBω_nn : 0 ≤ Bω := le_max_right Mω 0
  have hω_bd : ∀ t ∈ Icc 0 T, ∀ i : Fin 9, |ω t i| ≤ Bω := fun t ht i ↦
    (show |ω t i| ≤ ‖ω t‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (ω t) i).trans
      ((hMω t ht).trans (le_max_left Mω 0))
  have hlag_int : ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl p.uMax T u),
      IntervalIntegrable (fun t ↦ costLagrangian w (covidTraj p hT x₀ u hu.1 t) (u t))
        volume 0 T := fun u hu ↦ by
    have hst_c : ContinuousOn (fun t ↦ costStateTerm w.lam (covidTraj p hT x₀ u hu.1 t))
        (Icc 0 T) := by
      have hc (i : Fin 7) : ContinuousOn (fun t ↦ covidTraj p hT x₀ u hu.1 t i) (Icc 0 T) :=
        (EuclideanSpace.proj i).continuous.comp_continuousOn (continuousOn_covidTraj p hT x₀ u hu.1)
      simp only [costStateTerm_apply]
      exact ((((hc 1).const_mul _).add ((hc 2).const_mul _)).add ((hc 3).const_mul _)).add
        ((hc 4).const_mul _)
    have hq_int : IntegrableOn (fun t ↦ (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * (u t i) ^ 2)
        (Icc 0 T) := by
      refine (integrable_finsetSum _ fun i _ ↦ ?_).const_mul (1 / 2 : ℝ)
      refine (integrableOn_const (C := w.b i * p.uMax ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
        (((continuous_pow 2).comp_aestronglyMeasurable
          ((continuous_apply i).comp_aestronglyMeasurable hu.1)).const_mul (w.b i)) ?_
      filter_upwards [hu.2] with t htu
      rw [Real.norm_of_nonneg (mul_nonneg (w.hb i).le (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (htu i).1 (htu i).2 2) (w.hb i).le
    simpa only [costLagrangian_apply] using
      (hst_c.intervalIntegrable_of_Icc hT).add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hq_int)
  have hlin_int : IntegrableOn
      (fun t ↦ ∑ i : Fin 9, w.b i * (uStar t i - ω t i) * (v t i - uStar t i)) (Icc 0 T) := by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have hm1 : AEStronglyMeasurable (fun t ↦ uStar t i - ω t i) (volume.restrict (Icc 0 T)) :=
      ((continuous_apply i).comp_aestronglyMeasurable huStar.1).sub
        ((continuous_apply i).comp_aestronglyMeasurable (hω_cont.aestronglyMeasurable
          measurableSet_Icc))
    have hm2 : AEStronglyMeasurable (fun t ↦ v t i - uStar t i) (volume.restrict (Icc 0 T)) :=
      ((continuous_apply i).comp_aestronglyMeasurable hv_adm.1).sub
        ((continuous_apply i).comp_aestronglyMeasurable huStar.1)
    refine (integrableOn_const (C := w.b i * (p.uMax + Bω) * (2 * p.uMax))
      (hs := measure_Icc_lt_top.ne)).mono' ((hm1.const_mul (w.b i)).mul hm2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, huStar.2, hv_adm.2] with t ht htu htv
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (w.hb i)]
    have h1 : |uStar t i - ω t i| ≤ p.uMax + Bω :=
      (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg (htu i).1]; exact (htu i).2)
        (hω_bd t ht i))
    have h2 : |v t i - uStar t i| ≤ 2 * p.uMax :=
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (htv i).1, abs_of_nonneg (htu i).1]; linarith [(htv i).2, (htu i).2])
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (w.hb i).le) h2 (abs_nonneg _)
      (mul_nonneg (w.hb i).le (add_nonneg p.huMax0 hBω_nn))
  have hsq_int : IntegrableOn
      (fun t ↦ ∑ i : Fin 9, w.b i * (v t i - uStar t i) ^ 2) (Icc 0 T) := by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have hm2 : AEStronglyMeasurable (fun t ↦ v t i - uStar t i) (volume.restrict (Icc 0 T)) :=
      ((continuous_apply i).comp_aestronglyMeasurable hv_adm.1).sub
        ((continuous_apply i).comp_aestronglyMeasurable huStar.1)
    refine (integrableOn_const (C := w.b i * (2 * p.uMax) ^ 2)
      (hs := measure_Icc_lt_top.ne)).mono' (((continuous_pow 2).comp_aestronglyMeasurable hm2
        |>.const_mul (w.b i))) ?_
    filter_upwards [huStar.2, hv_adm.2] with t htu htv
    rw [Real.norm_of_nonneg (mul_nonneg (w.hb i).le (sq_nonneg _))]
    have h2 : |v t i - uStar t i| ≤ 2 * p.uMax :=
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (htv i).1, abs_of_nonneg (htu i).1]; linarith [(htv i).2, (htu i).2])
    exact mul_le_mul_of_nonneg_left
      ((sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h2 2)) (w.hb i).le
  have hqterm_int : IntegrableOn
      (fun t ↦ ∑ i : Fin 9, w.b i * uStar t i * (v t i - uStar t i)) (Icc 0 T) := by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    have hm1 : AEStronglyMeasurable (fun t ↦ uStar t i) (volume.restrict (Icc 0 T)) :=
      (continuous_apply i).comp_aestronglyMeasurable huStar.1
    have hm2 : AEStronglyMeasurable (fun t ↦ v t i - uStar t i) (volume.restrict (Icc 0 T)) :=
      ((continuous_apply i).comp_aestronglyMeasurable hv_adm.1).sub hm1
    refine (integrableOn_const (C := w.b i * p.uMax * (2 * p.uMax))
      (hs := measure_Icc_lt_top.ne)).mono' ((hm1.const_mul (w.b i)).mul hm2) ?_
    filter_upwards [huStar.2, hv_adm.2] with t htu htv
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (w.hb i), abs_of_nonneg (htu i).1]
    have h2 : |v t i - uStar t i| ≤ 2 * p.uMax :=
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (htv i).1, abs_of_nonneg (htu i).1]; linarith [(htv i).2, (htu i).2])
    exact mul_le_mul (mul_le_mul_of_nonneg_left (htu i).2 (w.hb i).le) h2 (abs_nonneg _)
      (mul_nonneg (w.hb i).le p.huMax0)
  have hadj_col_int : IntegrableOn
      (fun t ↦ ∑ i : Fin 9, ⟪αStar t, covidControlCol p (xStar t) i⟫ * (v t i - uStar t i))
      (Icc 0 T) := by
    have heq : (fun t ↦ ∑ i : Fin 9,
          ⟪αStar t, covidControlCol p (xStar t) i⟫ * (v t i - uStar t i)) =
        fun t ↦ (∑ i : Fin 9, w.b i * (uStar t i - ω t i) * (v t i - uStar t i)) -
          ∑ i : Fin 9, w.b i * uStar t i * (v t i - uStar t i) := by
      ext t; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hb := (w.hb i).ne'
      dsimp only [ω]; rw [costUnconstrainedOpt_apply]; field_simp [hb]; ring
    rw [heq]; exact hlin_int.sub hqterm_int
  obtain ⟨C, hC_nn, hbound⟩ := covid_adjoint_firstOrder_bound p hT hx₀ huStar
    (integrableOn_const (C := costStateGrad w) (hs := measure_Icc_lt_top.ne))
  set D : ℝ := ∫ s in (0 : ℝ)..T, ‖v s - uStar s‖
  set I₁ : ℝ := ∫ t in (0 : ℝ)..T, ∑ i : Fin 9, w.b i * (uStar t i - ω t i) * (v t i - uStar t i)
  set I₂ : ℝ := ∫ t in (0 : ℝ)..T, ∑ i : Fin 9, w.b i * (v t i - uStar t i) ^ 2
  have hI₁_nonneg : 0 ≤ I₁ := by
    refine nonneg_of_forall_Ioc_add_mul_nonneg (K := (1 / 2 : ℝ) * I₂ + C * D ^ 2) ?_
    rintro ε ⟨hε0, hε1⟩
    let u_ε : ℝ → (Fin 9 → ℝ) := fun t ↦ (1 - ε) • uStar t + ε • v t
    have hu_ε : IsAdmissibleControl p.uMax T u_ε := huStar.convex hv_adm hε0.le hε1
    have hdiff_u (t : ℝ) : u_ε t - uStar t = ε • (v t - uStar t) := by
      ext i; simp [u_ε]; ring
    have hnorm_D : (∫ s in (0 : ℝ)..T, ‖u_ε s - uStar s‖) = ε * D := by
      have hcongr : (fun s ↦ ‖u_ε s - uStar s‖) = fun s ↦ ε * ‖v s - uStar s‖ := by
        ext s; rw [hdiff_u s, norm_smul, Real.norm_of_nonneg hε0.le]
      rw [hcongr, intervalIntegral.integral_const_mul]
    have h0_le : 0 ≤ costObj p w hT x₀ u_ε hu_ε.1 - costObj p w hT x₀ uStar huStar.1 :=
      sub_nonneg.mpr (hOpt u_ε hu_ε)
    set x_ε := covidTraj p hT x₀ u_ε hu_ε.1
    have hpt_lag (t : ℝ) :
        costLagrangian w (x_ε t) (u_ε t) - costLagrangian w (xStar t) (uStar t) =
          ⟪costStateGrad w, x_ε t - xStar t⟫ +
            ε * (∑ i : Fin 9, w.b i * uStar t i * (v t i - uStar t i)) +
            (ε ^ 2 * (1 / 2 : ℝ)) * ∑ i : Fin 9, w.b i * (v t i - uStar t i) ^ 2 := by
      rw [inner_costStateGrad, costLagrangian_apply, costLagrangian_apply, costStateTerm_apply,
        costStateTerm_apply, costStateTerm_apply]
      simp only [PiLp.sub_apply]
      have hquad : (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * (u_ε t i) ^ 2 -
            (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * (uStar t i) ^ 2 =
          ε * (∑ i : Fin 9, w.b i * uStar t i * (v t i - uStar t i)) +
            (ε ^ 2 * (1 / 2 : ℝ)) * ∑ i : Fin 9, w.b i * (v t i - uStar t i) ^ 2 := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [u_ε, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      linarith
    have hst_ii : IntervalIntegrable (fun t ↦ ⟪costStateGrad w, x_ε t - xStar t⟫) volume 0 T := by
      have hc : ContinuousOn (fun t ↦ ⟪costStateGrad w, x_ε t - xStar t⟫) (Icc 0 T) :=
        continuousOn_const.inner ((continuousOn_covidTraj p hT x₀ u_ε hu_ε.1).sub hx_cont)
      exact hc.intervalIntegrable_of_Icc hT
    have hqt_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hqterm_int
    have hsq_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hsq_int
    have hadj_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hadj_col_int
    have hobj_expand : costObj p w hT x₀ u_ε hu_ε.1 - costObj p w hT x₀ uStar huStar.1 =
        (∫ t in (0 : ℝ)..T, ⟪costStateGrad w, x_ε t - xStar t⟫) +
          ε * (∫ t in (0 : ℝ)..T, ∑ i : Fin 9, w.b i * uStar t i * (v t i - uStar t i)) +
          (ε ^ 2 * (1 / 2 : ℝ)) * I₂ := by
      rw [costObj_apply, costObj_apply,
        ← intervalIntegral.integral_sub (hlag_int u_ε hu_ε) (hlag_int uStar huStar),
        intervalIntegral.integral_congr fun t _ ↦ hpt_lag t,
        intervalIntegral.integral_add (hst_ii.add (hqt_ii.const_mul ε))
          (hsq_ii.const_mul (ε ^ 2 * (1 / 2 : ℝ))),
        intervalIntegral.integral_add hst_ii (hqt_ii.const_mul ε),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hfo := hbound u_ε hu_ε
    rw [← costAdjointTraj_def, hnorm_D] at hfo
    have hmat_eq : (∫ t in (0 : ℝ)..T,
          ⟪αStar t, covidControlMatrix p (xStar t) (u_ε t - uStar t)⟫) =
        ε * ∫ t in (0 : ℝ)..T,
          ∑ i : Fin 9, ⟪αStar t, covidControlCol p (xStar t) i⟫ * (v t i - uStar t i) := by
      have hpt (t : ℝ) : ⟪αStar t, covidControlMatrix p (xStar t) (u_ε t - uStar t)⟫ =
          ε * ∑ i : Fin 9, ⟪αStar t, covidControlCol p (xStar t) i⟫ * (v t i - uStar t i) := by
        rw [hdiff_u t, map_smul, inner_smul_right, covidControlMatrix_apply, inner_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right, Pi.sub_apply]; ring
      rw [intervalIntegral.integral_congr fun t _ ↦ hpt t, intervalIntegral.integral_const_mul]
    have hI₁_split : (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 9, ⟪αStar t, covidControlCol p (xStar t) i⟫ * (v t i - uStar t i)) +
        (∫ t in (0 : ℝ)..T, ∑ i : Fin 9, w.b i * uStar t i * (v t i - uStar t i)) = I₁ := by
      rw [← intervalIntegral.integral_add hadj_ii hqt_ii]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hb := (w.hb i).ne'
      dsimp only [ω]; rw [costUnconstrainedOpt_apply]; field_simp [hb]; ring
    have habs := (abs_le.mp hfo).2
    rw [hmat_eq] at habs
    have hineq : 0 ≤ ε * (I₁ + ε * ((1 / 2 : ℝ) * I₂ + C * D ^ 2)) := by
      nlinarith [h0_le, hobj_expand, habs, hI₁_split]
    exact nonneg_of_mul_nonneg_right hineq hε0
  have hI₁_le_neg_I₂ : I₁ ≤ -I₂ := by
    have hlin_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hlin_int
    have hsq_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hsq_int
    rw [show -I₂ = ∫ t in (0 : ℝ)..T, -(∑ i : Fin 9, w.b i * (v t i - uStar t i) ^ 2) from
      (intervalIntegral.integral_neg).symm]
    refine intervalIntegral.integral_mono_ae_restrict hT hlin_ii hsq_ii.neg ?_
    filter_upwards [huStar.2] with t htu
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hvi := projIcc_variational_sq_bound p.huMax0 (ω := ω t i) (htu i)
    have hv_eq : v t i = (Set.projIcc 0 p.uMax p.huMax0 (ω t i) : ℝ) :=
      costClampedOpt_apply p w (xStar t) (αStar t) i
    rw [← hv_eq] at hvi
    have hmul := mul_le_mul_of_nonneg_left hvi (w.hb i).le
    linarith
  have hI₂_zero : ∫ t in Icc 0 T, (∑ i : Fin 9, w.b i * (v t i - uStar t i) ^ 2) = 0 := by
    have hle0 : I₂ ≤ 0 := by linarith
    have heq_int : I₂ = ∫ t in Icc 0 T, (∑ i : Fin 9, w.b i * (v t i - uStar t i) ^ 2) := by
      dsimp only [I₂]
      rw [intervalIntegral.integral_of_le hT, MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hge0 : 0 ≤ ∫ t in Icc 0 T, (∑ i : Fin 9, w.b i * (v t i - uStar t i) ^ 2) :=
      integral_nonneg fun t ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (w.hb i).le (sq_nonneg _)
    linarith
  have hae_zero : (fun t ↦ ∑ i : Fin 9, w.b i * (v t i - uStar t i) ^ 2) =ᵐ[volume.restrict
      (Icc 0 T)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun t ↦
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (w.hb i).le (sq_nonneg _))
      hsq_int).mp hI₂_zero
  have hae_eq : ∀ᵐ t ∂volume.restrict (Icc 0 T), uStar t = v t := by
    filter_upwards [hae_zero] with t ht0
    ext i
    have hi0 : w.b i * (v t i - uStar t i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (w.hb j).le (sq_nonneg _)).mp ht0 i (Finset.mem_univ i)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hi0).resolve_left (w.hb i).ne'))).symm
  refine ⟨?_, ?_⟩
  · filter_upwards [hae_eq] with t ht
    rw [ht]; exact isMinOn_costHamiltonian_costClampedOpt p w (xStar t) (αStar t)
  · filter_upwards [hae_eq] with t ht i
    have hti : uStar t i = costClampedOpt p w (xStar t) (αStar t) i := congrFun ht i
    exact ⟨hti, hti.trans (costClampedOpt_apply_eq_ite p w (xStar t) (αStar t) i)⟩

/-- Concrete non-vacuity witness on `sampleCovidParams`, `sampleInitialState`, and
`sampleCostWeights` over `[0, 1]` exhibiting an admissible global minimizer of `costObj` whose
state trajectory remains on the mass simplex and whose costate and control satisfy the complete
Pontryagin characterization. -/
theorem witness_costOptimalControl :
    ∃ (uStar : ℝ → (Fin 9 → ℝ)) (huStar : IsAdmissibleControl sampleCovidParams.uMax 1 uStar),
      (∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl sampleCovidParams.uMax 1 u),
        costObj sampleCovidParams sampleCostWeights zero_le_one sampleInitialState uStar huStar.1 ≤
          costObj sampleCovidParams sampleCostWeights zero_le_one sampleInitialState u hu.1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        covidTraj sampleCovidParams zero_le_one sampleInitialState uStar huStar.1 t ∈
          ODE.massSimplex (Fin 7) sampleCovidParams.N) ∧
      costAdjointTraj sampleCovidParams sampleCostWeights zero_le_one
        sampleInitialState_mem_massSimplex huStar 1 = 0 ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        ∀ i : Fin 9,
          uStar t i =
            costClampedOpt sampleCovidParams sampleCostWeights
              (covidTraj sampleCovidParams zero_le_one sampleInitialState uStar huStar.1 t)
              (costAdjointTraj sampleCovidParams sampleCostWeights zero_le_one
                sampleInitialState_mem_massSimplex huStar t) i) := by
  obtain ⟨uStar, huStar, hOpt⟩ := exists_optimal_costControl sampleCovidParams sampleCostWeights
    zero_le_one sampleInitialState_mem_massSimplex
  obtain ⟨hT0, _, _, hcl⟩ := charac_costOptimalControl sampleCovidParams sampleCostWeights
    zero_le_one sampleInitialState_mem_massSimplex huStar hOpt
  exact ⟨uStar, huStar, hOpt,
    covidTraj_mem_massSimplex sampleCovidParams zero_le_one sampleInitialState_mem_massSimplex
      huStar.1,
    hT0, hcl.mono fun _ ht i ↦ (ht i).1⟩

end CostCharacterization

end Papers.arxiv_2505_18209
