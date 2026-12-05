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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Papers.arxiv_2505_18209.ControlExistence

/-!
# Feasibility Optimal Control Problem, Relaxed Existence, and Repaired Bang-Bang Characterization

Formalizes Section 3.4 (the feasibility objective function $J_3$, its concave-envelope relaxation,
relaxed optimal-control existence, bang-bang attainment criterion, unconditional large-weight
full-effort optimality, backward adjoint system, explicit switching coefficients $\omega_1^* \ldots
\omega_9^*$, and repaired bang-bang Pontryagin characterization) of Kemajou-Brown et al.
(`arXiv:2505.18209v1`), proved under standard Lean axioms.

## Main declarations

- `FeasibilityWeights`, `sampleFeasibilityWeights`: feasibility weights `λ ≥ 0`, `b > 0`, and
  discount factor `σ`.
- `feasibilityLagrangian`, `feasibilityObj`, `feasibilityRelaxedLagrangian`,
  `feasibilityRelaxedObj`, `feasibilityLagrangian_le_relaxed`, `feasibilityObj_le_relaxedObj`,
  `feasibilityObj_eq_relaxedObj_of_bangBang`: original quadratic-in-`u` feasibility objective and
  its linear-in-`u` concave envelope on `controlBox p.uMax`.
- `exists_optimal_feasibilityRelaxedControl`, `isMax_feasibilityObj_of_bangBang_relaxed`,
  `charac_feasibilityRelaxedControl`, `feasibilityLargeWeightThreshold`,
  `exists_optimal_feasibilityControl_of_large_weights`: relaxed attainment, bang-bang transfer to
  `feasibilityObj`, relaxed switching law, and unconditional global optimality of full effort when
  the control weights dominate the adjoint switching bound.
- `feasibilityHamiltonian`, `feasibilityStateGrad`, `feasibilityAdjointTraj`,
  `feasibilityAdjointTraj_terminal`, `ae_hasDerivAt_feasibilityAdjointTraj_coords`,
  `feasibilityOmega`, `feasibilityOmega_apply_0`..`_8`, `feasibilityStationaryPoint`,
  `isMinOn_feasibilityHamiltonian_stationaryPoint`, `charac_feasibilityOptimalControl`,
  `witness_feasibilityOptimalControl`: Hamiltonian, backward adjoint ODE coordinates, switching
  ratios, global minimization at the unconstrained stationary point, repaired bang-bang Pontryagin
  characterization, and concrete non-vacuity witness.

## Source correspondence

- `Optimal_Control_Max.tex` (Section 3.4, lines 1131–1328):
  - `\eqref{objective3}` (lines 1133–1136): `FeasibilityWeights`, `feasibilityLagrangian`,
    `feasibilityObj`.
  - `\eqref{optimiz3}` (lines 1140–1146): `feasibilityRelaxedLagrangian`, `feasibilityRelaxedObj`,
    `exists_optimal_feasibilityRelaxedControl`, `isMax_feasibilityObj_of_bangBang_relaxed`,
    `exists_optimal_feasibilityControl_of_large_weights`.
  - `\eqref{hamilton1}` (lines 1157–1162): `feasibilityHamiltonian`.
  - `\eqref{adjointSyst1}` (lines 1205–1220): `feasibilityStateGrad`, `feasibilityAdjointTraj`,
    `feasibilityAdjointTraj_terminal`, `ae_hasDerivAt_feasibilityAdjointTraj_coords`.
  - Theorem `\label{characTheoContr3}` and `\eqref{characSyst}` (lines 1165–1328):
    `feasibilityOmega`, `feasibilityOmega_apply_0`..`_8`, `feasibilityStationaryPoint`,
    `isMinOn_feasibilityHamiltonian_stationaryPoint`, `charac_feasibilityOptimalControl`,
    `witness_feasibilityOptimalControl`.

## Formalization Notes

- In `\eqref{objective3}` (`arXiv:2505.18209v1`, lines 1134–1146), maximizing the convex quadratic
  term `+(1/2) ∑ bᵢ uᵢ² e^{-σ t}` fails concavity and weak-$L^2$ upper semicontinuity; the
  repaired existence theory establishes attainment for the concave envelope `feasibilityRelaxedObj`,
  transfer to `feasibilityObj` for any bang-bang relaxed maximizer, and unconditional attainment
  at constant full effort for sufficiently large `b`.
- In Theorem `\ref{characTheoContr3}` (lines 1165–1328), setting `∂H/∂uᵢ = 0` locates the global
  minimum `ũᵢ = e^{σ t} ωᵢ*` of the strictly convex quadratic `uᵢ ↦ H` rather than its maximum,
  drops the `e^{σ t}` factor, and outputs `max {ωᵢ*, u_{max}}` which exits `[0, u_{max}]`. The
  repaired necessary condition `charac_feasibilityOptimalControl` proves pointwise maximization
  of `feasibilityHamiltonian` on `controlBox p.uMax`, almost-everywhere bang-bang saturation
  `u*ᵢ(t) ∈ {0, u_{max}}`, and the exact `e^{σ t} ωᵢ*(t) ≶ u_{max} / 2` switching rule.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2505_18209

/-! ### Feasibility weights, original objective, and concave-envelope relaxation -/

section FeasibilityObjective

/-- Nonnegative state weights `λ₁..λ₄`, strictly positive quadratic control weights `b₁..b₉`,
and exponential scaling rate `σ` for the feasibility objective `J₃`. -/
structure FeasibilityWeights where
  /-- State weights `(λ₁, λ₂, λ₃, λ₄)` on `(E, I_a, I_s, H)`. -/
  lam : Fin 4 → ℝ
  /-- Nonnegativity of the four state weights `λᵢ`. -/
  hlam : ∀ i, 0 ≤ lam i
  /-- Positive quadratic control weights `(b₁, ..., b₉)`. -/
  b : Fin 9 → ℝ
  /-- Strict positivity of the nine control weights `bᵢ`. -/
  hb : ∀ i, 0 < b i
  /-- Exponential discount/scaling rate `σ`. -/
  sigma : ℝ

/-- Concrete strictly positive feasibility weight witness. -/
noncomputable def sampleFeasibilityWeights : FeasibilityWeights where
  lam := ![1, 1, 1, 1]
  hlam i := by fin_cases i <;> norm_num
  b := ![1, 1, 1, 1, 1, 1, 1, 1, 1]
  hb i := by fin_cases i <;> norm_num
  sigma := 1 / 10

/-- Running feasibility integrand
`(λ₁ E + λ₂ I_a + λ₃ I_s + λ₄ H + (1 / 2) ∑ bᵢ uᵢ²) e^{-σ t}`. -/
noncomputable def feasibilityLagrangian (w : FeasibilityWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) : ℝ :=
  (w.lam 0 * x 1 + w.lam 1 * x 2 + w.lam 2 * x 3 + w.lam 3 * x 4 +
    (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * (u i) ^ 2) * Real.exp (-w.sigma * t)

lemma feasibilityLagrangian_def (w : FeasibilityWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    feasibilityLagrangian w t x u =
      (w.lam 0 * x 1 + w.lam 1 * x 2 + w.lam 2 * x 3 + w.lam 3 * x 4 +
        (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * (u i) ^ 2) * Real.exp (-w.sigma * t) := by rfl

@[simp, grind =]
lemma feasibilityLagrangian_apply (w : FeasibilityWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    feasibilityLagrangian w t x u =
      (w.lam 0 * x 1 + w.lam 1 * x 2 + w.lam 2 * x 3 + w.lam 3 * x 4 +
        (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * (u i) ^ 2) * Real.exp (-w.sigma * t) := by rfl

/-- Feasibility objective functional `J₃(u)` evaluated along `covidTraj`. -/
noncomputable def feasibilityObj (p : CovidParams) (w : FeasibilityWeights) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) : ℝ :=
  ∫ t in (0 : ℝ)..T, feasibilityLagrangian w t (covidTraj p hT x₀ u hu t) (u t)

lemma feasibilityObj_def (p : CovidParams) (w : FeasibilityWeights) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    feasibilityObj p w hT x₀ u hu =
      ∫ t in (0 : ℝ)..T, feasibilityLagrangian w t (covidTraj p hT x₀ u hu t) (u t) := by rfl

@[simp, grind =]
lemma feasibilityObj_apply (p : CovidParams) (w : FeasibilityWeights) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    feasibilityObj p w hT x₀ u hu =
      ∫ t in (0 : ℝ)..T, feasibilityLagrangian w t (covidTraj p hT x₀ u hu t) (u t) := by rfl

/-- Concave-envelope relaxation of `feasibilityLagrangian` on `[0, uMax]⁹`, replacing `uᵢ²` with
the secant `uMax * uᵢ`. -/
noncomputable def feasibilityRelaxedLagrangian (uMax : ℝ) (w : FeasibilityWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) : ℝ :=
  (w.lam 0 * x 1 + w.lam 1 * x 2 + w.lam 2 * x 3 + w.lam 3 * x 4 +
    (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * uMax * u i) * Real.exp (-w.sigma * t)

lemma feasibilityRelaxedLagrangian_def (uMax : ℝ) (w : FeasibilityWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    feasibilityRelaxedLagrangian uMax w t x u =
      (w.lam 0 * x 1 + w.lam 1 * x 2 + w.lam 2 * x 3 + w.lam 3 * x 4 +
        (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * uMax * u i) * Real.exp (-w.sigma * t) := by rfl

@[simp, grind =]
lemma feasibilityRelaxedLagrangian_apply (uMax : ℝ) (w : FeasibilityWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    feasibilityRelaxedLagrangian uMax w t x u =
      (w.lam 0 * x 1 + w.lam 1 * x 2 + w.lam 2 * x 3 + w.lam 3 * x 4 +
        (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * uMax * u i) * Real.exp (-w.sigma * t) := by rfl

/-- Relaxed feasibility objective functional `J₃^rel(u)` evaluated along `covidTraj`. -/
noncomputable def feasibilityRelaxedObj (p : CovidParams) (w : FeasibilityWeights) {T : ℝ}
    (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) : ℝ :=
  ∫ t in (0 : ℝ)..T, feasibilityRelaxedLagrangian p.uMax w t (covidTraj p hT x₀ u hu t) (u t)

lemma feasibilityRelaxedObj_def (p : CovidParams) (w : FeasibilityWeights) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    feasibilityRelaxedObj p w hT x₀ u hu =
      ∫ t in (0 : ℝ)..T,
        feasibilityRelaxedLagrangian p.uMax w t (covidTraj p hT x₀ u hu t) (u t) := by rfl

@[simp, grind =]
lemma feasibilityRelaxedObj_apply (p : CovidParams) (w : FeasibilityWeights) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 7)) (u : ℝ → (Fin 9 → ℝ))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    feasibilityRelaxedObj p w hT x₀ u hu =
      ∫ t in (0 : ℝ)..T,
        feasibilityRelaxedLagrangian p.uMax w t (covidTraj p hT x₀ u hu t) (u t) := by rfl

private lemma exp_neg_mul_le_of_mem_Icc (σ : ℝ) {s T : ℝ} (hs : s ∈ Icc 0 T) :
    Real.exp (-σ * s) ≤ Real.exp (|σ| * T) :=
  Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (neg_le_abs σ) hs.1).trans
    (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg σ)))

/-- Pointwise dominance of `feasibilityRelaxedLagrangian` over `feasibilityLagrangian` on
`controlBox uMax`, with equality iff every control coordinate is extreme (`0` or `uMax`). -/
theorem feasibilityLagrangian_le_relaxed {uMax : ℝ} (w : FeasibilityWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) {u : Fin 9 → ℝ} (hu : u ∈ controlBox uMax) :
    feasibilityLagrangian w t x u ≤ feasibilityRelaxedLagrangian uMax w t x u ∧
      (feasibilityLagrangian w t x u = feasibilityRelaxedLagrangian uMax w t x u ↔
        ∀ i : Fin 9, u i = 0 ∨ u i = uMax) := by
  have hexp : 0 < Real.exp (-w.sigma * t) := Real.exp_pos _
  have hterm : ∀ i : Fin 9, w.b i * (u i) ^ 2 ≤ w.b i * uMax * u i := fun i ↦ by
    have hu_sq : (u i) ^ 2 ≤ uMax * u i := by nlinarith [(hu i).1, (hu i).2]
    exact (mul_le_mul_of_nonneg_left hu_sq (w.hb i).le).trans_eq (by ring)
  have hsum : ∑ i : Fin 9, w.b i * (u i) ^ 2 ≤ ∑ i : Fin 9, w.b i * uMax * u i :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  simp only [feasibilityLagrangian_apply, feasibilityRelaxedLagrangian_apply]
  refine ⟨mul_le_mul_of_nonneg_right (by linarith) hexp.le, ?_⟩
  rw [mul_left_inj' hexp.ne']
  constructor
  · intro heq i
    have hdiff_zero : ∑ j : Fin 9, (w.b j * uMax * u j - w.b j * (u j) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
      linarith [hterm j]).mp hdiff_zero i (Finset.mem_univ i)
    have hfac : w.b i * (u i * (uMax - u i)) = 0 := by linarith
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (w.hb i).ne') with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1).symm
  · intro hbb
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hbb i with h0 | h1
    · simp [h0]
    · simp [h1, sq]; ring

private noncomputable def sepFeasIntegrand (w : FeasibilityWeights) (ψ : Fin 9 → ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) : ℝ :=
  (w.lam 0 * x 1 + w.lam 1 * x 2 + w.lam 2 * x 3 + w.lam 3 * x 4 +
    ∑ i : Fin 9, ψ i (u i)) * Real.exp (-w.sigma * t)

private lemma intervalIntegrable_sepFeasIntegrand (p : CovidParams) (w : FeasibilityWeights)
    {ψ : Fin 9 → ℝ → ℝ} (hψ : ∀ i, Continuous (ψ i)) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin 7)) {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    IntervalIntegrable (fun t ↦ sepFeasIntegrand w ψ t (covidTraj p hT x₀ u hu.1 t) (u t))
      volume 0 T := by
  have hx_cont := continuousOn_covidTraj p hT x₀ u hu.1
  obtain ⟨Mx, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  choose Mψ hMψ using fun i : Fin 9 ↦
    (isCompact_Icc (a := 0) (b := p.uMax)).exists_bound_of_continuousOn (hψ i).continuousOn
  have hxi (i : Fin 7) : AEStronglyMeasurable (fun t ↦ covidTraj p hT x₀ u hu.1 t i)
      (volume.restrict (Icc 0 T)) :=
    ((EuclideanSpace.proj i).continuous.comp_continuousOn hx_cont).aestronglyMeasurable
      measurableSet_Icc
  have hmeas : AEStronglyMeasurable
      (fun t ↦ sepFeasIntegrand w ψ t (covidTraj p hT x₀ u hu.1 t) (u t))
      (volume.restrict (Icc 0 T)) :=
    (((((hxi 1).const_mul _).add ((hxi 2).const_mul _)).add ((hxi 3).const_mul _)).add
      ((hxi 4).const_mul _)).add
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (hψ i).comp_aestronglyMeasurable ((continuous_apply i).comp_aestronglyMeasurable hu.1))
      |>.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  set C : ℝ := ((w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3) * max Mx 0 +
    ∑ i : Fin 9, max (Mψ i) 0) * Real.exp (|w.sigma| * T)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  refine (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hu.2] with t ht htu
  have hcoord (j : Fin 7) : |covidTraj p hT x₀ u hu.1 t j| ≤ max Mx 0 := by
    have h1 : |covidTraj p hT x₀ u hu.1 t j| ≤ ‖covidTraj p hT x₀ u hu.1 t‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (covidTraj p hT x₀ u hu.1 t) j
    exact h1.trans ((hMx t ht).trans (le_max_left Mx 0))
  have hst : |w.lam 0 * covidTraj p hT x₀ u hu.1 t 1 + w.lam 1 * covidTraj p hT x₀ u hu.1 t 2 +
      w.lam 2 * covidTraj p hT x₀ u hu.1 t 3 + w.lam 3 * covidTraj p hT x₀ u hu.1 t 4| ≤
      (w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3) * max Mx 0 := by
    have h (k : Fin 4) (j : Fin 7) : |w.lam k * covidTraj p hT x₀ u hu.1 t j| ≤
        w.lam k * max Mx 0 := by
      rw [abs_mul, abs_of_nonneg (w.hlam k)]
      exact mul_le_mul_of_nonneg_left (hcoord j) (w.hlam k)
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (h 0 1) (h 1 2))) (h 2 3))) (h 3 4))).trans_eq (by ring)
  have hsum : |∑ i : Fin 9, ψ i (u t i)| ≤ ∑ i : Fin 9, max (Mψ i) 0 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      have hi : |ψ i (u t i)| ≤ Mψ i := by simpa [Real.norm_eq_abs] using hMψ i (u t i) (htu i)
      exact hi.trans (le_max_left _ _))
  have he : |Real.exp (-w.sigma * t)| ≤ Real.exp (|w.sigma| * T) := by
    rw [abs_of_pos (Real.exp_pos _)]; exact exp_neg_mul_le_of_mem_Icc w.sigma ht
  rw [Real.norm_eq_abs, sepFeasIntegrand, abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (add_le_add hst hsum)) he (abs_nonneg _)
    (add_nonneg (mul_nonneg (by linarith [w.hlam 0, w.hlam 1, w.hlam 2, w.hlam 3])
      (le_max_right Mx 0)) (Finset.sum_nonneg fun i _ ↦ le_max_right (Mψ i) 0))

/-- Global upper bound `J₃(u) ≤ J₃^rel(u)` for every admissible control `u`. -/
theorem feasibilityObj_le_relaxedObj (p : CovidParams) (w : FeasibilityWeights) {T : ℝ}
    (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin 7)) {u : ℝ → (Fin 9 → ℝ)}
    (hu : IsAdmissibleControl p.uMax T u) :
    feasibilityObj p w hT x₀ u hu.1 ≤ feasibilityRelaxedObj p w hT x₀ u hu.1 := by
  have hii1 : IntervalIntegrable
      (fun t ↦ feasibilityLagrangian w t (covidTraj p hT x₀ u hu.1 t) (u t)) volume 0 T := by
    have h := intervalIntegrable_sepFeasIntegrand p w
      (ψ := fun i v ↦ (1 / 2 : ℝ) * (w.b i * v ^ 2)) (fun _ ↦ by fun_prop) hT x₀ hu
    refine h.congr (fun t _ ↦ ?_)
    simp only [sepFeasIntegrand, feasibilityLagrangian_apply, ← Finset.mul_sum]
  have hii2 : IntervalIntegrable
      (fun t ↦ feasibilityRelaxedLagrangian p.uMax w t (covidTraj p hT x₀ u hu.1 t) (u t))
      volume 0 T := by
    have h := intervalIntegrable_sepFeasIntegrand p w
      (ψ := fun i v ↦ (1 / 2 : ℝ) * (w.b i * p.uMax * v)) (fun _ ↦ by fun_prop) hT x₀ hu
    refine h.congr (fun t _ ↦ ?_)
    simp only [sepFeasIntegrand, feasibilityRelaxedLagrangian_apply, ← Finset.mul_sum]
  rw [feasibilityObj_apply, feasibilityRelaxedObj_apply]
  exact intervalIntegral.integral_mono_ae_restrict hT hii1 hii2
    (hu.2.mono fun t ht ↦ (feasibilityLagrangian_le_relaxed w t _ ht).1)

/-- Exact equality `J₃(u) = J₃^rel(u)` whenever `u` is bang-bang (`u(t)ᵢ ∈ {0, uMax}`) a.e. -/
theorem feasibilityObj_eq_relaxedObj_of_bangBang (p : CovidParams) (w : FeasibilityWeights)
    {T : ℝ} (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin 7)) {u : ℝ → (Fin 9 → ℝ)}
    (hu : IsAdmissibleControl p.uMax T u)
    (hbb : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ i : Fin 9, u t i = 0 ∨ u t i = p.uMax) :
    feasibilityObj p w hT x₀ u hu.1 = feasibilityRelaxedObj p w hT x₀ u hu.1 := by
  rw [feasibilityObj_apply, feasibilityRelaxedObj_apply]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu.2,
    (ae_restrict_iff' measurableSet_Icc).mp hbb] with t htu htbb ht
  rw [uIoc_of_le hT] at ht
  exact (feasibilityLagrangian_le_relaxed w t _ (htu (Ioc_subset_Icc_self ht))).2.mpr
    (htbb (Ioc_subset_Icc_self ht))

end FeasibilityObjective

/-! ### Hamiltonian, backward adjoint system, and switching ratios `ω₁*..ω₉*` -/

section HamiltonianAndAdjoint

/-- Feasibility Pontryagin Hamiltonian `H₃(t, x, α, u) = L₃(t, x, u) + ⟪α, f₀(x, u)⟫`. -/
noncomputable def feasibilityHamiltonian (p : CovidParams) (w : FeasibilityWeights) (t : ℝ)
    (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) : ℝ :=
  feasibilityLagrangian w t x u + ⟪α, covidField p x u⟫

lemma feasibilityHamiltonian_def (p : CovidParams) (w : FeasibilityWeights) (t : ℝ)
    (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    feasibilityHamiltonian p w t x α u =
      feasibilityLagrangian w t x u + ⟪α, covidField p x u⟫ := by rfl

@[simp, grind =]
lemma feasibilityHamiltonian_apply (p : CovidParams) (w : FeasibilityWeights) (t : ℝ)
    (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) :
    feasibilityHamiltonian p w t x α u =
      feasibilityLagrangian w t x u + ⟪α, covidField p x u⟫ := by rfl

/-- Spatial gradient `∇_x L₃(t, x, u)` of the feasibility running objective (independent of `x`
and `u`). -/
noncomputable def feasibilityStateGrad (w : FeasibilityWeights) (t : ℝ) :
    EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 ![0, w.lam 0 * Real.exp (-w.sigma * t), w.lam 1 * Real.exp (-w.sigma * t),
    w.lam 2 * Real.exp (-w.sigma * t), w.lam 3 * Real.exp (-w.sigma * t), 0, 0]

lemma feasibilityStateGrad_def (w : FeasibilityWeights) (t : ℝ) :
    feasibilityStateGrad w t =
      WithLp.toLp 2 ![0, w.lam 0 * Real.exp (-w.sigma * t), w.lam 1 * Real.exp (-w.sigma * t),
        w.lam 2 * Real.exp (-w.sigma * t), w.lam 3 * Real.exp (-w.sigma * t), 0, 0] := by rfl

@[simp, grind =] lemma feasibilityStateGrad_apply_0 (w : FeasibilityWeights) (t : ℝ) :
    feasibilityStateGrad w t 0 = 0 := by rfl
@[simp, grind =] lemma feasibilityStateGrad_apply_1 (w : FeasibilityWeights) (t : ℝ) :
    feasibilityStateGrad w t 1 = w.lam 0 * Real.exp (-w.sigma * t) := by rfl
@[simp, grind =] lemma feasibilityStateGrad_apply_2 (w : FeasibilityWeights) (t : ℝ) :
    feasibilityStateGrad w t 2 = w.lam 1 * Real.exp (-w.sigma * t) := by rfl
@[simp, grind =] lemma feasibilityStateGrad_apply_3 (w : FeasibilityWeights) (t : ℝ) :
    feasibilityStateGrad w t 3 = w.lam 2 * Real.exp (-w.sigma * t) := by rfl
@[simp, grind =] lemma feasibilityStateGrad_apply_4 (w : FeasibilityWeights) (t : ℝ) :
    feasibilityStateGrad w t 4 = w.lam 3 * Real.exp (-w.sigma * t) := by rfl
@[simp, grind =] lemma feasibilityStateGrad_apply_5 (w : FeasibilityWeights) (t : ℝ) :
    feasibilityStateGrad w t 5 = 0 := by rfl
@[simp, grind =] lemma feasibilityStateGrad_apply_6 (w : FeasibilityWeights) (t : ℝ) :
    feasibilityStateGrad w t 6 = 0 := by rfl

lemma continuous_feasibilityStateGrad (w : FeasibilityWeights) :
    Continuous (feasibilityStateGrad w) := by
  have hexp : Continuous (fun t : ℝ ↦ Real.exp (-w.sigma * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 7 ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_const
  · exact continuous_const.mul hexp
  · exact continuous_const.mul hexp
  · exact continuous_const.mul hexp
  · exact continuous_const.mul hexp
  · exact continuous_const
  · exact continuous_const

lemma integrableOn_feasibilityStateGrad (w : FeasibilityWeights) (T : ℝ) :
    IntegrableOn (feasibilityStateGrad w) (Icc 0 T) :=
  (continuous_feasibilityStateGrad w).continuousOn.integrableOn_Icc

/-- Backward adjoint trajectory `α` solving the feasibility adjoint ODE with `α(T) = 0`. -/
noncomputable def feasibilityAdjointTraj (p : CovidParams) (w : FeasibilityWeights) {T : ℝ}
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    ℝ → EuclideanSpace ℝ (Fin 7) :=
  covidAdjointTraj p hT hx₀ hu (integrableOn_feasibilityStateGrad w T)

lemma feasibilityAdjointTraj_def (p : CovidParams) (w : FeasibilityWeights) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    feasibilityAdjointTraj p w hT hx₀ hu =
      covidAdjointTraj p hT hx₀ hu (integrableOn_feasibilityStateGrad w T) := by rfl

@[simp, grind =]
theorem feasibilityAdjointTraj_terminal (p : CovidParams) (w : FeasibilityWeights) {T : ℝ}
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    feasibilityAdjointTraj p w hT hx₀ hu T = 0 := by
  rw [feasibilityAdjointTraj_def]; exact covidAdjointTraj_terminal p hT hx₀ hu _

/-- Continuous-on-`[0, T]` regularity of `feasibilityAdjointTraj`. -/
theorem continuousOn_feasibilityAdjointTraj (p : CovidParams) (w : FeasibilityWeights) {T : ℝ}
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    ContinuousOn (feasibilityAdjointTraj p w hT hx₀ hu) (Icc 0 T) := by
  rw [feasibilityAdjointTraj_def]; exact continuousOn_covidAdjointTraj p hT hx₀ hu _

/-- Backward integral equation satisfied on `[0, T]` by `feasibilityAdjointTraj`. -/
theorem feasibilityAdjointTraj_eq_integral (p : CovidParams) (w : FeasibilityWeights) {T : ℝ}
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    ∀ t ∈ Icc 0 T, feasibilityAdjointTraj p w hT hx₀ hu t =
      ∫ s in t..T, ((covidStateJacobian p (covidTraj p hT x₀ u hu.1 s) (u s)).adjoint
        (feasibilityAdjointTraj p w hT hx₀ hu s) + feasibilityStateGrad w s) := by
  intro t ht; rw [feasibilityAdjointTraj_def]
  exact covidAdjointTraj_eq_add_intervalIntegral p hT hx₀ hu _ t ht

/-- Seven-component backward adjoint ODE satisfied almost everywhere on `[0, T]` by
`feasibilityAdjointTraj`. -/
theorem ae_hasDerivAt_feasibilityAdjointTraj_coords (p : CovidParams) (w : FeasibilityWeights)
    {T : ℝ} (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N) {u : ℝ → (Fin 9 → ℝ)}
    (hu : IsAdmissibleControl p.uMax T u) :
    let x := covidTraj p hT x₀ u hu.1
    let α := feasibilityAdjointTraj p w hT hx₀ hu
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun s ↦ α s 0)
        ((α t 0 - α t 1) / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) *
          covidForce p (x t)) t ∧
      HasDerivAt (fun s ↦ α s 1)
        ((α t 1 - α t 2) * (1 - u t 5) * p.tauEIa - w.lam 0 * Real.exp (-w.sigma * t)) t ∧
      HasDerivAt (fun s ↦ α s 2)
        ((α t 0 - α t 1) * x t 0 / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) *
            p.zetaIaS +
          (1 - u t 5) * ((α t 2 - α t 3) * p.tauIaIs + (α t 2 - α t 5) * p.tauIaR) -
          w.lam 1 * Real.exp (-w.sigma * t)) t ∧
      HasDerivAt (fun s ↦ α s 3)
        ((α t 0 - α t 1) * x t 0 / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) *
            p.zetaIsS +
          (1 - u t 6 - u t 7) *
            ((α t 3 - α t 5) * p.tauIsR + (α t 3 - α t 4) * p.tauIsH +
              (α t 3 - α t 6) * p.tauIsD) -
          w.lam 2 * Real.exp (-w.sigma * t)) t ∧
      HasDerivAt (fun s ↦ α s 4)
        ((α t 0 - α t 1) * x t 0 / p.N * (1 - u t 0 + u t 1 - u t 2 - u t 3 - u t 4) *
            p.zetaHS +
          (1 - u t 8) * (α t 4 - α t 6) * p.tauHD + u t 8 * (α t 4 - α t 5) * p.tauHR -
          w.lam 3 * Real.exp (-w.sigma * t)) t ∧
      HasDerivAt (fun s ↦ α s 5)
        ((α t 5 - α t 0) * (1 - u t 2 - u t 3 - u t 4) * p.tauRS) t ∧
      HasDerivAt (fun s ↦ α s 6) 0 t := by
  intro x α
  have hderiv := ae_hasDerivAt_covidAdjointTraj p hT hx₀ hu (integrableOn_feasibilityStateGrad w T)
  filter_upwards [hderiv] with t ht
  have ht' : HasDerivAt α
      (-(covidStateJacobian p (x t) (u t)).adjoint (α t) - feasibilityStateGrad w t) t := by
    dsimp only [α, x]; rw [feasibilityAdjointTraj_def]; exact ht
  have hcoord (i : Fin 7) :
      HasDerivAt (fun s ↦ α s i)
        (-((covidStateJacobian p (x t) (u t)).adjoint (α t) i) - feasibilityStateGrad w t i) t := by
    simpa [Function.comp_def] using (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t ht'
  exact ⟨(hcoord 0).congr_deriv (by
      rw [neg_covidStateJacobian_adjoint_apply_0, feasibilityStateGrad_apply_0, sub_zero]),
    (hcoord 1).congr_deriv (by
      rw [neg_covidStateJacobian_adjoint_apply_1, feasibilityStateGrad_apply_1]),
    (hcoord 2).congr_deriv (by
      rw [neg_covidStateJacobian_adjoint_apply_2, feasibilityStateGrad_apply_2]),
    (hcoord 3).congr_deriv (by
      rw [neg_covidStateJacobian_adjoint_apply_3, feasibilityStateGrad_apply_3]),
    (hcoord 4).congr_deriv (by
      rw [neg_covidStateJacobian_adjoint_apply_4, feasibilityStateGrad_apply_4]),
    (hcoord 5).congr_deriv (by
      rw [neg_covidStateJacobian_adjoint_apply_5, feasibilityStateGrad_apply_5, sub_zero]),
    (hcoord 6).congr_deriv (by
      rw [neg_covidStateJacobian_adjoint_apply_6, feasibilityStateGrad_apply_6, sub_zero])⟩

/-- Switching ratio `ω_k* = -⟪α, f₂(x)_k⟫ / b_k` for each control `k : Fin 9`. -/
noncomputable def feasibilityOmega (p : CovidParams) (w : FeasibilityWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) (k : Fin 9) : ℝ :=
  -⟪α, covidControlCol p x k⟫ / w.b k

lemma feasibilityOmega_def (p : CovidParams) (w : FeasibilityWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) (k : Fin 9) :
    feasibilityOmega p w x α k = -⟪α, covidControlCol p x k⟫ / w.b k := by rfl

@[simp, grind =]
lemma feasibilityOmega_apply (p : CovidParams) (w : FeasibilityWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) (k : Fin 9) :
    feasibilityOmega p w x α k = -⟪α, covidControlCol p x k⟫ / w.b k := by rfl

/-- Explicit coordinate formula for `ω₁*`. -/
theorem feasibilityOmega_apply_0 (p : CovidParams) (w : FeasibilityWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    feasibilityOmega p w x α 0 = x 0 * (α 1 - α 0) * covidForce p x / (w.b 0 * p.N) := by
  rw [feasibilityOmega_apply, inner_covidControlCol_0]; ring

/-- Explicit coordinate formula for `ω₂*`. -/
theorem feasibilityOmega_apply_1 (p : CovidParams) (w : FeasibilityWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    feasibilityOmega p w x α 1 = x 0 * (α 0 - α 1) * covidForce p x / (w.b 1 * p.N) := by
  rw [feasibilityOmega_apply, inner_covidControlCol_1]; ring

/-- Explicit coordinate formula for `ω₃*`. -/
theorem feasibilityOmega_apply_2 (p : CovidParams) (w : FeasibilityWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    feasibilityOmega p w x α 2 = x 0 * (α 1 - α 0) * covidForce p x / (w.b 2 * p.N) +
      (α 0 - α 5) * p.tauRS * x 5 / w.b 2 := by
  rw [feasibilityOmega_apply, inner_covidControlCol_2]; ring

/-- Explicit coordinate formula for `ω₄*`. -/
theorem feasibilityOmega_apply_3 (p : CovidParams) (w : FeasibilityWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    feasibilityOmega p w x α 3 = x 0 * (α 1 - α 0) * covidForce p x / (w.b 3 * p.N) +
      (α 0 - α 5) * p.tauRS * x 5 / w.b 3 := by
  rw [feasibilityOmega_apply, inner_covidControlCol_3]; ring

/-- Explicit coordinate formula for `ω₅*`. -/
theorem feasibilityOmega_apply_4 (p : CovidParams) (w : FeasibilityWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    feasibilityOmega p w x α 4 = x 0 * (α 1 - α 0) * covidForce p x / (w.b 4 * p.N) +
      (α 0 - α 5) * p.tauRS * x 5 / w.b 4 := by
  rw [feasibilityOmega_apply, inner_covidControlCol_4]; ring

/-- Explicit coordinate formula for `ω₆*`. -/
theorem feasibilityOmega_apply_5 (p : CovidParams) (w : FeasibilityWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    feasibilityOmega p w x α 5 = ((α 2 - α 1) * p.tauEIa * x 1 +
      (α 3 - α 2) * p.tauIaIs * x 2 + (α 5 - α 2) * p.tauIaR * x 2) / w.b 5 := by
  rw [feasibilityOmega_apply, inner_covidControlCol_5]; ring

/-- Explicit coordinate formula for `ω₇*`. -/
theorem feasibilityOmega_apply_6 (p : CovidParams) (w : FeasibilityWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    feasibilityOmega p w x α 6 = ((α 4 * p.tauIsH + α 5 * p.tauIsR + α 6 * p.tauIsD) -
      α 3 * (p.tauIsR + p.tauIsH + p.tauIsD)) * x 3 / w.b 6 := by
  rw [feasibilityOmega_apply, inner_covidControlCol_6]; ring

/-- Explicit coordinate formula for `ω₈*`. -/
theorem feasibilityOmega_apply_7 (p : CovidParams) (w : FeasibilityWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    feasibilityOmega p w x α 7 = ((α 4 * p.tauIsH + α 5 * p.tauIsR + α 6 * p.tauIsD) -
      α 3 * (p.tauIsR + p.tauIsH + p.tauIsD)) * x 3 / w.b 7 := by
  rw [feasibilityOmega_apply, inner_covidControlCol_7]; ring

/-- Explicit coordinate formula for `ω₉*`. -/
theorem feasibilityOmega_apply_8 (p : CovidParams) (w : FeasibilityWeights)
    (x α : EuclideanSpace ℝ (Fin 7)) :
    feasibilityOmega p w x α 8 =
      ((α 4 - α 5) * p.tauHR + (α 6 - α 4) * p.tauHD) * x 4 / w.b 8 := by
  rw [feasibilityOmega_apply, inner_covidControlCol_8]; ring

/-- Unique unconstrained stationary point `ũ_k = e^{σ t} ω_k*` where `∂H₃/∂u_k = 0`; since
`b_k e^{-σ t} > 0`, this point minimizes (rather than maximizes) `u_k ↦ H₃`. -/
noncomputable def feasibilityStationaryPoint (p : CovidParams) (w : FeasibilityWeights) (t : ℝ)
    (x α : EuclideanSpace ℝ (Fin 7)) (k : Fin 9) : ℝ :=
  Real.exp (w.sigma * t) * feasibilityOmega p w x α k

lemma feasibilityStationaryPoint_def (p : CovidParams) (w : FeasibilityWeights) (t : ℝ)
    (x α : EuclideanSpace ℝ (Fin 7)) (k : Fin 9) :
    feasibilityStationaryPoint p w t x α k =
      Real.exp (w.sigma * t) * feasibilityOmega p w x α k := by rfl

@[simp, grind =]
lemma feasibilityStationaryPoint_apply (p : CovidParams) (w : FeasibilityWeights) (t : ℝ)
    (x α : EuclideanSpace ℝ (Fin 7)) (k : Fin 9) :
    feasibilityStationaryPoint p w t x α k =
      Real.exp (w.sigma * t) * feasibilityOmega p w x α k := by rfl

private lemma feasibilityHamiltonian_sub_eq_sum (p : CovidParams) (w : FeasibilityWeights) (t : ℝ)
    (x α : EuclideanSpace ℝ (Fin 7)) (v₁ v₀ : Fin 9 → ℝ) :
    feasibilityHamiltonian p w t x α v₁ - feasibilityHamiltonian p w t x α v₀ =
      ∑ k : Fin 9,
        (((1 / 2 : ℝ) * w.b k * Real.exp (-w.sigma * t) * (v₁ k) ^ 2 +
            ⟪α, covidControlCol p x k⟫ * v₁ k) -
          ((1 / 2 : ℝ) * w.b k * Real.exp (-w.sigma * t) * (v₀ k) ^ 2 +
            ⟪α, covidControlCol p x k⟫ * v₀ k)) := by
  rw [feasibilityHamiltonian_apply, feasibilityHamiltonian_apply, feasibilityLagrangian_apply,
    feasibilityLagrangian_apply, covidField_eq_affine_sum, covidField_eq_affine_sum,
    inner_add_right, inner_add_right, inner_sum, inner_sum]
  have h1 : (w.lam 0 * x 1 + w.lam 1 * x 2 + w.lam 2 * x 3 + w.lam 3 * x 4 +
        (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * (v₁ i) ^ 2) * Real.exp (-w.sigma * t) +
      (⟪α, covidDrift p x⟫ + ∑ k : Fin 9, ⟪α, v₁ k • covidControlCol p x k⟫) -
    ((w.lam 0 * x 1 + w.lam 1 * x 2 + w.lam 2 * x 3 + w.lam 3 * x 4 +
        (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * (v₀ i) ^ 2) * Real.exp (-w.sigma * t) +
      (⟪α, covidDrift p x⟫ + ∑ k : Fin 9, ⟪α, v₀ k • covidControlCol p x k⟫)) =
    (1 / 2 : ℝ) * Real.exp (-w.sigma * t) *
        (∑ k : Fin 9, w.b k * (v₁ k) ^ 2 - ∑ k : Fin 9, w.b k * (v₀ k) ^ 2) +
      (∑ k : Fin 9, ⟪α, v₁ k • covidControlCol p x k⟫ -
        ∑ k : Fin 9, ⟪α, v₀ k • covidControlCol p x k⟫) := by ring
  rw [h1, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [inner_smul_right]; ring

private lemma inner_covidControlCol_eq_stationary (p : CovidParams) (w : FeasibilityWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (k : Fin 9) :
    ⟪α, covidControlCol p x k⟫ =
      -w.b k * Real.exp (-w.sigma * t) *
        (Real.exp (w.sigma * t) * feasibilityOmega p w x α k) := by
  rw [feasibilityOmega_apply]
  have hexp_inv : Real.exp (-w.sigma * t) * Real.exp (w.sigma * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hne : w.b k ≠ 0 := (w.hb k).ne'
  calc ⟪α, covidControlCol p x k⟫
    _ = (Real.exp (-w.sigma * t) * Real.exp (w.sigma * t)) * ⟪α, covidControlCol p x k⟫ := by
        rw [hexp_inv, one_mul]
    _ = -w.b k * Real.exp (-w.sigma * t) *
          (Real.exp (w.sigma * t) * (-⟪α, covidControlCol p x k⟫ / w.b k)) := by
        field_simp [hne]

/-- The unconstrained stationary point `feasibilityStationaryPoint p w t x α k` satisfies
`∂H₃/∂u_k = 0` and is the global **minimum** (not maximum) of `v ↦ H₃(t, x, α, update u k v)`. -/
theorem isMinOn_feasibilityHamiltonian_stationaryPoint (p : CovidParams) (w : FeasibilityWeights)
    (t : ℝ) (x α : EuclideanSpace ℝ (Fin 7)) (u : Fin 9 → ℝ) (k : Fin 9) :
    let uTilde := feasibilityStationaryPoint p w t x α k
    HasDerivAt (fun v ↦ feasibilityHamiltonian p w t x α (Function.update u k v)) 0 uTilde ∧
      IsMinOn (fun v ↦ feasibilityHamiltonian p w t x α (Function.update u k v))
        Set.univ uTilde := by
  intro uTilde
  have hbk := w.hb k
  have hexp := Real.exp_pos (-w.sigma * t)
  have hcol_eq : ⟪α, covidControlCol p x k⟫ = -w.b k * Real.exp (-w.sigma * t) * uTilde := by
    dsimp only [uTilde]; rw [feasibilityStationaryPoint_apply]
    exact inner_covidControlCol_eq_stationary p w t x α k
  have hdiff : ∀ v : ℝ,
      feasibilityHamiltonian p w t x α (Function.update u k v) -
        feasibilityHamiltonian p w t x α (Function.update u k uTilde) =
      (1 / 2 : ℝ) * w.b k * Real.exp (-w.sigma * t) * (v - uTilde) ^ 2 := fun v ↦ by
    rw [feasibilityHamiltonian_sub_eq_sum, Finset.sum_eq_single k]
    · simp only [Function.update_self, hcol_eq]; ring
    · intro j _ hjk; simp [Function.update_of_ne hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  refine ⟨?_, isMinOn_iff.mpr fun v _ ↦ by
    have h := hdiff v
    have hnn : 0 ≤ (1 / 2 : ℝ) * w.b k * Real.exp (-w.sigma * t) * (v - uTilde) ^ 2 := by
      positivity
    linarith⟩
  have hfun : (fun v ↦ feasibilityHamiltonian p w t x α (Function.update u k v)) =
      fun v ↦ feasibilityHamiltonian p w t x α (Function.update u k uTilde) +
        (1 / 2 : ℝ) * w.b k * Real.exp (-w.sigma * t) * (v - uTilde) ^ 2 :=
    funext fun v ↦ eq_add_of_sub_eq' (hdiff v)
  rw [hfun]
  have hd : HasDerivAt (fun v : ℝ ↦ (v - uTilde) ^ 2) (2 * (uTilde - uTilde)) uTilde := by
    simpa [Pi.pow_def] using ((hasDerivAt_id' uTilde).sub_const uTilde).pow 2
  simpa using (hd.const_mul ((1 / 2 : ℝ) * w.b k * Real.exp (-w.sigma * t))).const_add
    (feasibilityHamiltonian p w t x α (Function.update u k uTilde))

end HamiltonianAndAdjoint

/-! ### Relaxed existence, bang-bang transfer, and large-weight full-effort optimality -/

section RelaxedAndLargeWeight

private lemma inner_feasibilityStateGrad_eq (w : FeasibilityWeights) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 7)) :
    inner ℝ (feasibilityStateGrad w t) x =
      (w.lam 0 * x 1 + w.lam 1 * x 2 + w.lam 2 * x 3 + w.lam 3 * x 4) *
        Real.exp (-w.sigma * t) := by
  rw [PiLp.inner_apply, Fin.sum_univ_seven]
  simp only [RCLike.inner_apply, conj_trivial, feasibilityStateGrad_apply_0,
    feasibilityStateGrad_apply_1, feasibilityStateGrad_apply_2, feasibilityStateGrad_apply_3,
    feasibilityStateGrad_apply_4, feasibilityStateGrad_apply_5, feasibilityStateGrad_apply_6]
  ring

/-- **Existence of an optimal control for the concave-envelope relaxed feasibility objective.**
For any `T ≥ 0` and any initial state `x₀`, `feasibilityRelaxedObj` attains its global maximum over
`IsAdmissibleControl p.uMax T`. -/
theorem exists_optimal_feasibilityRelaxedControl (p : CovidParams) (w : FeasibilityWeights)
    {T : ℝ} (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin 7)) :
    ∃ (uStar : ℝ → (Fin 9 → ℝ)) (huStar : IsAdmissibleControl p.uMax T uStar),
      ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl p.uMax T u),
        feasibilityRelaxedObj p w hT x₀ u hu.1 ≤
          feasibilityRelaxedObj p w hT x₀ uStar huStar.1 := by
  rcases hT.eq_or_lt with rfl | _
  · refine ⟨0, IsAdmissibleControl.zero p.huMax0, fun u _ ↦ ?_⟩
    simp [feasibilityRelaxedObj_apply]
  let F₀ : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7) :=
    fun x ↦ covidDrift p (ODE.clampCube p.hN.le x)
  let F : Fin 9 → EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7) :=
    fun k x ↦ covidControlCol p (ODE.clampCube p.hN.le x) k
  have hclamp_lip : LocallyLipschitz (ODE.clampCube (ι := Fin 7) p.hN.le) :=
    (ODE.lipschitzWith_one_clampCube p.hN.le).locallyLipschitz
  have hF₀_lip : LocallyLipschitz F₀ := (locallyLipschitz_covidDrift p).comp hclamp_lip
  have hF_lip : ∀ k, LocallyLipschitz (F k) :=
    fun k ↦ (locallyLipschitz_covidControlCol p k).comp hclamp_lip
  set M : ℝ := 3 * (covidZetaSum p + covidTauSum p) * p.N
  have hM_nn : 0 ≤ M := by
    have hZ := covidZetaSum_nonneg p; have hT' := covidTauSum_nonneg p; have hN := p.hN.le
    dsimp only [M]; positivity
  have hF₀_lin : ∀ x, ‖F₀ x‖ ≤ M * (1 + ‖x‖) := fun x ↦ by
    have h1 := norm_covidDrift_le_linear (ODE.clampCube_mem_boxCube p.hN.le x)
    have h2 : covidDriftBound p * p.N = M := rfl
    nlinarith [norm_nonneg x]
  have hF_lin : ∀ k x, ‖F k x‖ ≤ M * (1 + ‖x‖) := fun k x ↦ by
    have h1 := norm_covidControlCol_le_on_boxCube (ODE.clampCube_mem_boxCube p.hN.le x) k
    nlinarith [norm_nonneg x]
  have hbridge : ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl p.uMax T u),
      IsControlAffineAdmissible x₀ T (controlBox p.uMax) F₀ F (covidTraj p hT x₀ u hu.1) u :=
    fun u hu ↦ isControlAffineAdmissible_iff.mpr ⟨hu.1, hu.2,
      continuousOn_covidTraj p hT x₀ u hu.1, fun t ht ↦ by
        have hcl := isCaratheodoryLipschitzOn_clampedCovidField p hT hu.1
        change hcl.forwardSol x₀ t = _
        rw [hcl.forwardSol_eq_add_intervalIntegral x₀ t ht]
        congr 1; refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu.2] with s hsu hs
        rw [uIoc_of_le ht.1] at hs
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        rw [clampedCovidField_def, clampControl_eq_self p.huMax0 (hsu hsT),
          covidField_eq_affine_sum]; rfl⟩
  let pr_t : ℝ × EuclideanSpace ℝ (Fin 7) × (Fin 9 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 7) × (Fin 9 → ℝ))
  let pr_x (i : Fin 7) : ℝ × EuclideanSpace ℝ (Fin 7) × (Fin 9 → ℝ) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 7)) (Fin 9 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 7) × (Fin 9 → ℝ))))
  let pr_u (k : Fin 9) : ℝ × EuclideanSpace ℝ (Fin 7) × (Fin 9 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k).comp
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 7)) (Fin 9 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 7) × (Fin 9 → ℝ))))
  have hL_cd : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin 7) × (Fin 9 → ℝ) ↦
      feasibilityRelaxedLagrangian p.uMax w q.1 q.2.1 q.2.2) := by
    have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin 7) × (Fin 9 → ℝ) ↦
          feasibilityRelaxedLagrangian p.uMax w q.1 q.2.1 q.2.2) =
        fun q ↦ (w.lam 0 * pr_x 1 q + w.lam 1 * pr_x 2 q + w.lam 2 * pr_x 3 q +
          w.lam 3 * pr_x 4 q + (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * p.uMax * pr_u i q) *
          Real.exp (-w.sigma * pr_t q) := by ext q; rfl
    rw [hfun]
    have hsum : ContDiff ℝ 1 (fun q ↦ ∑ i : Fin 9, w.b i * p.uMax * pr_u i q) :=
      ContDiff.sum fun i _ ↦ contDiff_const.mul (pr_u i).contDiff
    exact (((((contDiff_const.mul (pr_x 1).contDiff).add (contDiff_const.mul (pr_x 2).contDiff)).add
      (contDiff_const.mul (pr_x 3).contDiff)).add (contDiff_const.mul (pr_x 4).contDiff)).add
      (contDiff_const.mul hsum)).mul (Real.contDiff_exp.comp (contDiff_const.mul pr_t.contDiff))
  have hL_conc : ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin 7),
      ConcaveOn ℝ (controlBox p.uMax) (feasibilityRelaxedLagrangian p.uMax w t x) := fun t _ x ↦ by
    refine ⟨convex_controlBox p.uMax, fun u _ v _ a b _ _ hab ↦ ?_⟩
    simp only [feasibilityRelaxedLagrangian_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ i : Fin 9, w.b i * p.uMax * (a * u i + b * v i) =
        a * (∑ i : Fin 9, w.b i * p.uMax * u i) + b * (∑ i : Fin 9, w.b i * p.uMax * v i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    refine le_of_eq ?_
    calc a * ((w.lam 0 * x 1 + w.lam 1 * x 2 + w.lam 2 * x 3 + w.lam 3 * x 4 +
            (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * p.uMax * u i) * Real.exp (-w.sigma * t)) +
          b * ((w.lam 0 * x 1 + w.lam 1 * x 2 + w.lam 2 * x 3 + w.lam 3 * x 4 +
            (1 / 2 : ℝ) * ∑ i : Fin 9, w.b i * p.uMax * v i) * Real.exp (-w.sigma * t))
      _ = ((a + b) * (w.lam 0 * x 1 + w.lam 1 * x 2 + w.lam 2 * x 3 + w.lam 3 * x 4) +
            (1 / 2 : ℝ) * (a * (∑ i : Fin 9, w.b i * p.uMax * u i) +
              b * (∑ i : Fin 9, w.b i * p.uMax * v i))) * Real.exp (-w.sigma * t) := by ring
      _ = _ := by rw [hab, one_mul]
  obtain ⟨yStar, uStar, hadmStar, hmax⟩ :=
    exists_optimalControl_controlAffine_max_of_linearGrowth hT (isCompact_controlBox p.uMax)
      (convex_controlBox p.uMax) ⟨0, zero_mem_controlBox p.huMax0⟩ hF₀_lip hF_lip hM_nn
      hF₀_lin hF_lin x₀ hL_cd hL_conc (φ := fun _ ↦ (0 : ℝ)) continuous_const
  obtain ⟨hu_meas, hu_mem, hy_cont, hy_eq⟩ := isControlAffineAdmissible_iff.mp hadmStar
  have huStar : IsAdmissibleControl p.uMax T uStar := ⟨hu_meas, hu_mem⟩
  have hyStar_eq : EqOn yStar (covidTraj p hT x₀ uStar huStar.1) (Icc 0 T) := by
    have hcl := isCaratheodoryLipschitzOn_clampedCovidField p hT huStar.1
    refine hcl.eqOn_forwardSol_of_eq_add_intervalIntegral hy_cont fun t ht ↦ ?_
    rw [hy_eq t ht]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp huStar.2] with s hsu hs
    rw [uIoc_of_le ht.1] at hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [clampedCovidField_def, clampControl_eq_self p.huMax0 (hsu hsT), covidField_eq_affine_sum]
  refine ⟨uStar, huStar, fun u hu ↦ ?_⟩
  have hle := hmax (covidTraj p hT x₀ u hu.1) u (hbridge u hu)
  simp only [Dynamics.bolzaCost_apply, add_zero] at hle
  rw [feasibilityRelaxedObj_apply, feasibilityRelaxedObj_apply]
  refine hle.trans_eq (intervalIntegral.integral_congr_ae ?_)
  filter_upwards with s hs
  rw [uIoc_of_le hT] at hs
  rw [hyStar_eq (Ioc_subset_Icc_self hs)]

/-- **Bang-bang attainment criterion for `feasibilityObj`**: any global maximizer of the concave
envelope `feasibilityRelaxedObj` that is almost everywhere bang-bang (`u*(t)ᵢ ∈ {0, uMax}`) is
automatically a global maximizer of the original feasibility objective `feasibilityObj`. -/
theorem isMax_feasibilityObj_of_bangBang_relaxed (p : CovidParams) (w : FeasibilityWeights)
    {T : ℝ} (hT : 0 ≤ T) (x₀ : EuclideanSpace ℝ (Fin 7)) {uStar : ℝ → (Fin 9 → ℝ)}
    (huStar : IsAdmissibleControl p.uMax T uStar)
    (hmax : ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl p.uMax T u),
      feasibilityRelaxedObj p w hT x₀ u hu.1 ≤ feasibilityRelaxedObj p w hT x₀ uStar huStar.1)
    (hbb : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ i : Fin 9, uStar t i = 0 ∨ uStar t i = p.uMax) :
    ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl p.uMax T u),
      feasibilityObj p w hT x₀ u hu.1 ≤ feasibilityObj p w hT x₀ uStar huStar.1 :=
  fun u hu ↦ (feasibilityObj_le_relaxedObj p w hT x₀ hu).trans
    ((hmax u hu).trans_eq (feasibilityObj_eq_relaxedObj_of_bangBang p w hT x₀ huStar hbb).symm)

private lemma ae_sep_needle_le (p : CovidParams) (w : FeasibilityWeights)
    {ψ : Fin 9 → ℝ → ℝ} (hψ : ∀ i, Continuous (ψ i)) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u₀ : ℝ → (Fin 9 → ℝ)} (hu₀ : IsAdmissibleControl p.uMax T u₀)
    (hmax : ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl p.uMax T u),
      (∫ t in (0 : ℝ)..T, sepFeasIntegrand w ψ t (covidTraj p hT x₀ u hu.1 t) (u t)) ≤
        ∫ t in (0 : ℝ)..T, sepFeasIntegrand w ψ t (covidTraj p hT x₀ u₀ hu₀.1 t) (u₀ t))
    (k : Fin 9) {c : ℝ} (hc : c ∈ Icc 0 p.uMax) :
    let xStar := covidTraj p hT x₀ u₀ hu₀.1
    let αStar := feasibilityAdjointTraj p w hT hx₀ hu₀
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      (ψ k c - ψ k (u₀ t k)) * Real.exp (-w.sigma * t) +
        ⟪αStar t, covidControlCol p (xStar t) k⟫ * (c - u₀ t k) ≤ 0 := by
  intro xStar αStar
  obtain ⟨C, hC_nn, hbd⟩ := covid_adjoint_firstOrder_bound p hT hx₀ hu₀
    (integrableOn_feasibilityStateGrad w T)
  let Δ : ℝ → ℝ := fun s ↦ (ψ k c - ψ k (u₀ s k)) * Real.exp (-w.sigma * s) +
    ⟪αStar s, covidControlCol p (xStar s) k⟫ * (c - u₀ s k)
  have hcol_cont : ContinuousOn (fun s ↦ ⟪αStar s, covidControlCol p (xStar s) k⟫) (Icc 0 T) :=
    continuous_inner.comp_continuousOn ((continuousOn_feasibilityAdjointTraj p w hT hx₀ hu₀).prodMk
      ((continuous_covidControlCol p k).comp_continuousOn
        (continuousOn_covidTraj p hT x₀ u₀ hu₀.1)))
  obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn hcol_cont
  have hΔ_ii : IntervalIntegrable Δ volume 0 T := by
    obtain ⟨Mψ, hMψ⟩ :=
      (isCompact_Icc (a := 0) (b := p.uMax)).exists_bound_of_continuousOn (hψ k).continuousOn
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    have hu_k := (continuous_apply k).comp_aestronglyMeasurable hu₀.1
    have hmeas : AEStronglyMeasurable Δ (volume.restrict (Icc 0 T)) :=
      ((aestronglyMeasurable_const.sub ((hψ k).comp_aestronglyMeasurable hu_k)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).add
        ((hcol_cont.aestronglyMeasurable measurableSet_Icc).mul
          (aestronglyMeasurable_const.sub hu_k))
    refine (integrableOn_const
      (C := 2 * max Mψ 0 * Real.exp (|w.sigma| * T) + max Mc 0 * p.uMax)
      (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu₀.2] with s hs hsu
    have h1 : |ψ k c - ψ k (u₀ s k)| ≤ 2 * max Mψ 0 := by
      have ha : |ψ k c| ≤ max Mψ 0 :=
        (Real.norm_eq_abs _ ▸ hMψ c hc).trans (le_max_left Mψ 0)
      have hb : |ψ k (u₀ s k)| ≤ max Mψ 0 :=
        (Real.norm_eq_abs _ ▸ hMψ (u₀ s k) (hsu k)).trans (le_max_left Mψ 0)
      exact (abs_sub _ _).trans (by linarith)
    have h2 : |Real.exp (-w.sigma * s)| ≤ Real.exp (|w.sigma| * T) := by
      rw [abs_of_pos (Real.exp_pos _)]; exact exp_neg_mul_le_of_mem_Icc w.sigma hs
    have h3 : |⟪αStar s, covidControlCol p (xStar s) k⟫| ≤ max Mc 0 :=
      (Real.norm_eq_abs _ ▸ hMc s hs).trans (le_max_left Mc 0)
    have h4 : |c - u₀ s k| ≤ p.uMax :=
      abs_le.mpr ⟨by linarith [hc.1, (hsu k).2], by linarith [hc.2, (hsu k).1]⟩
    have hp1 : |(ψ k c - ψ k (u₀ s k)) * Real.exp (-w.sigma * s)| ≤
        2 * max Mψ 0 * Real.exp (|w.sigma| * T) := by
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg zero_le_two (le_max_right Mψ 0))
    have hp2 : |⟪αStar s, covidControlCol p (xStar s) k⟫ * (c - u₀ s k)| ≤
        max Mc 0 * p.uMax := by
      rw [abs_mul]
      exact mul_le_mul h3 h4 (abs_nonneg _) (le_max_right Mc 0)
    rw [Real.norm_eq_abs]; dsimp only [Δ]
    exact (abs_add_le _ _).trans (add_le_add hp1 hp2)
  have hneedle : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      ∫ s in a..b, Δ s ≤ C * (p.uMax * (b - a)) ^ 2 := fun a b ha hab hb ↦ by
    let u₁ : ℝ → (Fin 9 → ℝ) :=
      fun s ↦ if s ∈ Icc a b then Function.update (u₀ s) k c else u₀ s
    have hu₁_pos {s : ℝ} (hs : s ∈ Icc a b) : u₁ s = Function.update (u₀ s) k c := by
      dsimp only [u₁]; split_ifs; rfl
    have hu₁_neg {s : ℝ} (hs : s ∉ Icc a b) : u₁ s = u₀ s := by
      dsimp only [u₁]; split_ifs; rfl
    have hcont_upd : Continuous (fun v : Fin 9 → ℝ ↦ Function.update v k c) :=
      continuous_pi fun j ↦ by
        by_cases hj : j = k
        · subst hj
          simpa only [Function.update_self] using (continuous_const : Continuous fun _ ↦ c)
        · simpa only [Function.update_of_ne hj] using continuous_apply j
    have hupd : IsAdmissibleControl p.uMax T (fun s ↦ Function.update (u₀ s) k c) :=
      ⟨hcont_upd.comp_aestronglyMeasurable hu₀.1, hu₀.2.mono fun s hs j ↦ by
        by_cases hj : j = k
        · subst hj; simpa only [Function.update_self] using hc
        · simpa only [Function.update_of_ne hj] using hs j⟩
    have hu₁ : IsAdmissibleControl p.uMax T u₁ := hu₀.ite measurableSet_Icc hupd
    have hnorm : ∫ s in (0 : ℝ)..T, ‖u₁ s - u₀ s‖ ≤ p.uMax * (b - a) := by
      have hd_ii : IntervalIntegrable (fun s ↦ ‖u₁ s - u₀ s‖) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
          (((hu₁.integrableOn p.huMax0).sub (hu₀.integrableOn p.huMax0)).norm)
      have hi_ii : IntervalIntegrable ((Icc a b).indicator (fun _ : ℝ ↦ p.uMax)) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
          ((integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Icc)
      refine (intervalIntegral.integral_mono_ae_restrict hT hd_ii hi_ii ?_).trans_eq ?_
      · filter_upwards [hu₀.2] with s hs
        by_cases hsab : s ∈ Icc a b
        · rw [hu₁_pos hsab, Set.indicator_of_mem hsab]
          refine (pi_norm_le_iff_of_nonneg p.huMax0).mpr fun j ↦ ?_
          by_cases hj : j = k
          · subst hj
            simp only [Pi.sub_apply, Function.update_self, Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [hc.1, (hs j).2], by linarith [hc.2, (hs j).1]⟩
          · simp [Pi.sub_apply, Function.update_of_ne hj, p.huMax0]
        · rw [hu₁_neg hsab, Set.indicator_of_notMem hsab, sub_self, norm_zero]
      · rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc,
          setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr (Icc_subset_Icc ha hb),
          setIntegral_const, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_comm]
    have hsq : (∫ s in (0 : ℝ)..T, ‖u₁ s - u₀ s‖) ^ 2 ≤ (p.uMax * (b - a)) ^ 2 :=
      pow_le_pow_left₀ (intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _) hnorm 2
    have hii1 := intervalIntegrable_sepFeasIntegrand p w hψ hT x₀ hu₁
    have hii0 := intervalIntegrable_sepFeasIntegrand p w hψ hT x₀ hu₀
    have hst_ii : IntervalIntegrable
        (fun t ↦ inner ℝ (feasibilityStateGrad w t)
          (covidTraj p hT x₀ u₁ hu₁.1 t - xStar t)) volume 0 T :=
      (continuous_inner.comp_continuousOn
        ((continuous_feasibilityStateGrad w).continuousOn.prodMk
          ((continuousOn_covidTraj p hT x₀ u₁ hu₁.1).sub
            (continuousOn_covidTraj p hT x₀ u₀ hu₀.1)))).intervalIntegrable_of_Icc hT
    have hsep_pt : ∀ t,
        sepFeasIntegrand w ψ t (covidTraj p hT x₀ u₁ hu₁.1 t) (u₁ t) -
          sepFeasIntegrand w ψ t (xStar t) (u₀ t) -
          inner ℝ (feasibilityStateGrad w t) (covidTraj p hT x₀ u₁ hu₁.1 t - xStar t) =
        (Icc a b).indicator
          (fun s ↦ (ψ k c - ψ k (u₀ s k)) * Real.exp (-w.sigma * s)) t := fun t ↦ by
      rw [sepFeasIntegrand, sepFeasIntegrand, inner_feasibilityStateGrad_eq]
      simp only [PiLp.sub_apply]
      have hsum : ∑ i : Fin 9, ψ i (u₁ t i) - ∑ i : Fin 9, ψ i (u₀ t i) =
          (Icc a b).indicator (fun s ↦ ψ k c - ψ k (u₀ s k)) t := by
        rw [← Finset.sum_sub_distrib]
        by_cases htab : t ∈ Icc a b
        · rw [hu₁_pos htab, Set.indicator_of_mem htab, Finset.sum_eq_single k]
          · simp only [Function.update_self]
          · intro j _ hjk; simp only [Function.update_of_ne hjk, sub_self]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        · rw [hu₁_neg htab, Set.indicator_of_notMem htab]
          exact Finset.sum_eq_zero fun j _ ↦ sub_self _
      have hlin : (w.lam 0 * covidTraj p hT x₀ u₁ hu₁.1 t 1 +
            w.lam 1 * covidTraj p hT x₀ u₁ hu₁.1 t 2 +
            w.lam 2 * covidTraj p hT x₀ u₁ hu₁.1 t 3 +
            w.lam 3 * covidTraj p hT x₀ u₁ hu₁.1 t 4 + ∑ i : Fin 9, ψ i (u₁ t i)) *
            Real.exp (-w.sigma * t) -
          (w.lam 0 * xStar t 1 + w.lam 1 * xStar t 2 + w.lam 2 * xStar t 3 +
            w.lam 3 * xStar t 4 + ∑ i : Fin 9, ψ i (u₀ t i)) * Real.exp (-w.sigma * t) -
          (w.lam 0 * (covidTraj p hT x₀ u₁ hu₁.1 t 1 - xStar t 1) +
            w.lam 1 * (covidTraj p hT x₀ u₁ hu₁.1 t 2 - xStar t 2) +
            w.lam 2 * (covidTraj p hT x₀ u₁ hu₁.1 t 3 - xStar t 3) +
            w.lam 3 * (covidTraj p hT x₀ u₁ hu₁.1 t 4 - xStar t 4)) * Real.exp (-w.sigma * t) =
          (∑ i : Fin 9, ψ i (u₁ t i) - ∑ i : Fin 9, ψ i (u₀ t i)) *
            Real.exp (-w.sigma * t) := by ring
      rw [hlin, hsum]
      by_cases htab : t ∈ Icc a b <;> simp [htab]
    have hψ_ind_ii : IntervalIntegrable
        ((Icc a b).indicator (fun s ↦ (ψ k c - ψ k (u₀ s k)) * Real.exp (-w.sigma * s)))
        volume 0 T := by
      rw [← funext hsep_pt]; exact (hii1.sub hii0).sub hst_ii
    have hB_eq : ∀ t, inner ℝ (αStar t) (covidControlMatrix p (xStar t) (u₁ t - u₀ t)) =
        (Icc a b).indicator
          (fun s ↦ ⟪αStar s, covidControlCol p (xStar s) k⟫ * (c - u₀ s k)) t := fun t ↦ by
      rw [covidControlMatrix_apply, inner_sum]
      by_cases htab : t ∈ Icc a b
      · rw [hu₁_pos htab, Set.indicator_of_mem htab, Finset.sum_eq_single k]
        · simp only [Pi.sub_apply, Function.update_self, inner_smul_right, mul_comm]
        · intro j _ hjk
          simp only [Pi.sub_apply, Function.update_of_ne hjk, sub_self, zero_smul, inner_zero_right]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · rw [hu₁_neg htab, Set.indicator_of_notMem htab, sub_self]
        exact Finset.sum_eq_zero fun j _ ↦ by simp only [Pi.zero_apply, zero_smul, inner_zero_right]
    have hB_ii : IntervalIntegrable
        (fun t ↦ inner ℝ (αStar t) (covidControlMatrix p (xStar t) (u₁ t - u₀ t))) volume 0 T := by
      rw [funext hB_eq]
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
      have hmeas : AEStronglyMeasurable
          (fun s ↦ ⟪αStar s, covidControlCol p (xStar s) k⟫ * (c - u₀ s k))
          (volume.restrict (Icc 0 T)) :=
        (hcol_cont.aestronglyMeasurable measurableSet_Icc).mul
          (aestronglyMeasurable_const.sub ((continuous_apply k).comp_aestronglyMeasurable hu₀.1))
      refine ((integrableOn_const (C := max Mc 0 * p.uMax) (hs := measure_Icc_lt_top.ne)).mono'
        hmeas ?_).indicator measurableSet_Icc
      filter_upwards [ae_restrict_mem measurableSet_Icc, hu₀.2] with s hs hsu
      have h3 : |⟪αStar s, covidControlCol p (xStar s) k⟫| ≤ max Mc 0 :=
        (Real.norm_eq_abs _ ▸ hMc s hs).trans (le_max_left Mc 0)
      have h4 : |c - u₀ s k| ≤ p.uMax :=
        abs_le.mpr ⟨by linarith [hc.1, (hsu k).2], by linarith [hc.2, (hsu k).1]⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul h3 h4 (abs_nonneg _) (le_max_right Mc 0)
    have hobj_le : (∫ t in (0 : ℝ)..T, inner ℝ (feasibilityStateGrad w t)
          (covidTraj p hT x₀ u₁ hu₁.1 t - xStar t)) +
        (∫ t in (0 : ℝ)..T, (Icc a b).indicator
          (fun s ↦ (ψ k c - ψ k (u₀ s k)) * Real.exp (-w.sigma * s)) t) ≤ 0 := by
      have hsub_le : (∫ t in (0 : ℝ)..T,
            sepFeasIntegrand w ψ t (covidTraj p hT x₀ u₁ hu₁.1 t) (u₁ t)) -
          (∫ t in (0 : ℝ)..T, sepFeasIntegrand w ψ t (xStar t) (u₀ t)) ≤ 0 :=
        sub_nonpos.mpr (hmax u₁ hu₁)
      rw [← intervalIntegral.integral_sub hii1 hii0] at hsub_le
      have hadd := intervalIntegral.integral_add hst_ii hψ_ind_ii
      have hcongr : (∫ t in (0 : ℝ)..T,
          (inner ℝ (feasibilityStateGrad w t) (covidTraj p hT x₀ u₁ hu₁.1 t - xStar t) +
            (Icc a b).indicator
              (fun s ↦ (ψ k c - ψ k (u₀ s k)) * Real.exp (-w.sigma * s)) t)) =
          ∫ t in (0 : ℝ)..T, (sepFeasIntegrand w ψ t (covidTraj p hT x₀ u₁ hu₁.1 t) (u₁ t) -
            sepFeasIntegrand w ψ t (xStar t) (u₀ t)) :=
        intervalIntegral.integral_congr fun t _ ↦ by linarith [hsep_pt t]
      linarith
    have h1 := (abs_le.mp (hbd u₁ hu₁)).1
    have hΔ_int_eq : (∫ s in a..b, Δ s) =
        (∫ t in (0 : ℝ)..T, (Icc a b).indicator
          (fun s ↦ (ψ k c - ψ k (u₀ s k)) * Real.exp (-w.sigma * s)) t) +
        (∫ t in (0 : ℝ)..T, inner ℝ (αStar t) (covidControlMatrix p (xStar t) (u₁ t - u₀ t))) := by
      rw [← intervalIntegral.integral_add hψ_ind_ii hB_ii]
      have hpt : ∀ t, (Icc a b).indicator
            (fun s ↦ (ψ k c - ψ k (u₀ s k)) * Real.exp (-w.sigma * s)) t +
          inner ℝ (αStar t) (covidControlMatrix p (xStar t) (u₁ t - u₀ t)) =
          (Icc a b).indicator Δ t := fun t ↦ by
        rw [hB_eq t]
        by_cases htab : t ∈ Icc a b <;> simp [htab, Δ]
      simp_rw [hpt]
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hab,
        Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc,
        setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr (Icc_subset_Icc ha hb)]
    have hle_tot : ∫ s in a..b, Δ s ≤ C * (∫ s in (0 : ℝ)..T, ‖u₁ s - u₀ s‖) ^ 2 := by
      dsimp only [αStar, xStar] at hΔ_int_eq hobj_le
      rw [feasibilityAdjointTraj_def] at hΔ_int_eq
      linarith
    exact hle_tot.trans (mul_le_mul_of_nonneg_left hsq hC_nn)
  have hneT : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hΔ_ii.ae_hasDerivAt_integral, hneT] with t ht htT htIcc
  have ht_lt : t < T := lt_of_le_of_ne htIcc.2 htT
  have hslope := (ht (uIcc_of_le hT ▸ htIcc) t (uIcc_of_le hT ▸ htIcc)).tendsto_slope_zero_right
  simp only [intervalIntegral.integral_same, sub_zero, smul_eq_mul] at hslope
  have hcont_lin : Continuous (fun h : ℝ ↦ C * p.uMax ^ 2 * h) :=
    continuous_const.mul continuous_id'
  have hrhs : Tendsto (fun h : ℝ ↦ C * p.uMax ^ 2 * h) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (hcont_lin.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hslope hrhs ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht_lt)] with h hh
  have hle := hneedle t (t + h) htIcc.1 (by linarith [hh.1]) (by linarith [hh.2])
  rw [add_sub_cancel_left] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hh.1.le)
  have hsimp : h⁻¹ * (C * (p.uMax * h) ^ 2) = C * p.uMax ^ 2 * h := by field_simp [hh.1.ne']
  linarith

/-- **Relaxed Pontryagin switching characterization**: along any global maximizer `uRel` of
`feasibilityRelaxedObj`, the switching function
`⟪α*(t), f₂(x*(t))_k⟫ + (1 / 2) b_k uMax e^{-σ t}` forces `uRel t k = uMax` when strictly positive
and `uRel t k = 0` when strictly negative, for a.e. `t ∈ [0, T]` and each `k : Fin 9`. -/
theorem charac_feasibilityRelaxedControl (p : CovidParams) (w : FeasibilityWeights) {T : ℝ}
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {uRel : ℝ → (Fin 9 → ℝ)} (huRel : IsAdmissibleControl p.uMax T uRel)
    (hmax : ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl p.uMax T u),
      feasibilityRelaxedObj p w hT x₀ u hu.1 ≤ feasibilityRelaxedObj p w hT x₀ uRel huRel.1) :
    let xStar := covidTraj p hT x₀ uRel huRel.1
    let αStar := feasibilityAdjointTraj p w hT hx₀ huRel
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ k : Fin 9,
      (0 < ⟪αStar t, covidControlCol p (xStar t) k⟫ +
          (1 / 2 : ℝ) * w.b k * p.uMax * Real.exp (-w.sigma * t) → uRel t k = p.uMax) ∧
      (⟪αStar t, covidControlCol p (xStar t) k⟫ +
          (1 / 2 : ℝ) * w.b k * p.uMax * Real.exp (-w.sigma * t) < 0 → uRel t k = 0) := by
  intro xStar αStar
  let ψ : Fin 9 → ℝ → ℝ := fun i v ↦ (1 / 2 : ℝ) * (w.b i * p.uMax * v)
  have hsep_eq : ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))),
      (∫ t in (0 : ℝ)..T, sepFeasIntegrand w ψ t (covidTraj p hT x₀ u hu t) (u t)) =
        feasibilityRelaxedObj p w hT x₀ u hu := fun u hu ↦ by
    rw [feasibilityRelaxedObj_apply]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [sepFeasIntegrand, ψ, feasibilityRelaxedLagrangian_apply, ← Finset.mul_sum]
  have hmax' : ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl p.uMax T u),
      (∫ t in (0 : ℝ)..T, sepFeasIntegrand w ψ t (covidTraj p hT x₀ u hu.1 t) (u t)) ≤
        ∫ t in (0 : ℝ)..T, sepFeasIntegrand w ψ t (covidTraj p hT x₀ uRel huRel.1 t) (uRel t) :=
    fun u hu ↦ by rw [hsep_eq u hu.1, hsep_eq uRel huRel.1]; exact hmax u hu
  have hall0 := ae_all_iff.mpr fun k ↦
    ae_sep_needle_le p w (fun _ ↦ by fun_prop) hT hx₀ huRel hmax' k (c := 0) ⟨le_rfl, p.huMax0⟩
  have hallM := ae_all_iff.mpr fun k ↦
    ae_sep_needle_le p w (fun _ ↦ by fun_prop) hT hx₀ huRel hmax' k (c := p.uMax)
      ⟨p.huMax0, le_rfl⟩
  filter_upwards [huRel.2, hall0, hallM] with t htu h0 hM k
  have h0k := h0 k; have hMk := hM k
  dsimp only [ψ] at h0k hMk
  have hfac0 : (0 - uRel t k) * (⟪αStar t, covidControlCol p (xStar t) k⟫ +
      (1 / 2 : ℝ) * w.b k * p.uMax * Real.exp (-w.sigma * t)) ≤ 0 := by linarith
  have hfacM : (p.uMax - uRel t k) * (⟪αStar t, covidControlCol p (xStar t) k⟫ +
      (1 / 2 : ℝ) * w.b k * p.uMax * Real.exp (-w.sigma * t)) ≤ 0 := by linarith
  refine ⟨fun hpos ↦ le_antisymm (htu k).2 (by nlinarith),
    fun hneg ↦ le_antisymm (by nlinarith) (htu k).1⟩

/-- Explicit threshold `B_min(p, λ, σ, T)` above which the quadratic feasibility weights `b_k`
dominate every adjoint switching term on `[0, T]`, forcing constant full effort to be optimal. -/
noncomputable def feasibilityLargeWeightThreshold (p : CovidParams) (lam : Fin 4 → ℝ)
    (sigma T : ℝ) : ℝ :=
  (6 / p.uMax) * (covidZetaSum p + covidTauSum p) * p.N *
    ((lam 0 + lam 1 + lam 2 + lam 3) * T * Real.exp (2 * |sigma| * T + covidJacBound p * T))

lemma feasibilityLargeWeightThreshold_def (p : CovidParams) (lam : Fin 4 → ℝ) (sigma T : ℝ) :
    feasibilityLargeWeightThreshold p lam sigma T =
      (6 / p.uMax) * (covidZetaSum p + covidTauSum p) * p.N *
        ((lam 0 + lam 1 + lam 2 + lam 3) * T *
          Real.exp (2 * |sigma| * T + covidJacBound p * T)) := by rfl

@[simp, grind =]
lemma feasibilityLargeWeightThreshold_apply (p : CovidParams) (lam : Fin 4 → ℝ) (sigma T : ℝ) :
    feasibilityLargeWeightThreshold p lam sigma T =
      (6 / p.uMax) * (covidZetaSum p + covidTauSum p) * p.N *
        ((lam 0 + lam 1 + lam 2 + lam 3) * T *
          Real.exp (2 * |sigma| * T + covidJacBound p * T)) := by rfl

private lemma norm_feasibilityAdjointTraj_le (p : CovidParams) (w : FeasibilityWeights) {T : ℝ}
    (hT : 0 ≤ T) {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    {u : ℝ → (Fin 9 → ℝ)} (hu : IsAdmissibleControl p.uMax T u) :
    ∀ t ∈ Icc 0 T,
      ‖feasibilityAdjointTraj p w hT hx₀ hu t‖ ≤
        (w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3) * T *
          Real.exp (|w.sigma| * T + covidJacBound p * T) := by
  set α := feasibilityAdjointTraj p w hT hx₀ hu
  have hα_cont := continuousOn_feasibilityAdjointTraj p w hT hx₀ hu
  have hg_bd : ∀ s ∈ Icc 0 T, ‖feasibilityStateGrad w s‖ ≤
      (w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3) * Real.exp (|w.sigma| * T) := fun s hs ↦ by
    have hlam_nn : 0 ≤ w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3 := by
      linarith [w.hlam 0, w.hlam 1, w.hlam 2, w.hlam 3]
    have hexp := exp_neg_mul_le_of_mem_Icc w.sigma hs
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hlam_nn (Real.exp_nonneg _)),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_seven]
    simp only [feasibilityStateGrad_apply_0, feasibilityStateGrad_apply_1,
      feasibilityStateGrad_apply_2, feasibilityStateGrad_apply_3, feasibilityStateGrad_apply_4,
      feasibilityStateGrad_apply_5, feasibilityStateGrad_apply_6, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, add_zero]
    have hsq_sum : (w.lam 0) ^ 2 + (w.lam 1) ^ 2 + (w.lam 2) ^ 2 + (w.lam 3) ^ 2 ≤
        (w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3) ^ 2 := by
      nlinarith [w.hlam 0, w.hlam 1, w.hlam 2, w.hlam 3]
    have he2 : (Real.exp (-w.sigma * s)) ^ 2 ≤ (Real.exp (|w.sigma| * T)) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_nonneg _) hexp 2
    nlinarith [sq_nonneg (Real.exp (-w.sigma * s)),
      sq_nonneg (w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3)]
  have hgr_ineq : ∀ t ∈ Icc 0 T,
      ‖α t‖ ≤ (w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3) * T * Real.exp (|w.sigma| * T) +
        ∫ s in t..T, covidJacBound p * ‖α s‖ := fun t ht ↦ by
    have heq := feasibilityAdjointTraj_eq_integral p w hT hx₀ hu t ht
    change ‖feasibilityAdjointTraj p w hT hx₀ hu t‖ ≤ _
    rw [heq]
    have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht.1
    have hbd_ii : IntervalIntegrable
        (fun s ↦ covidJacBound p * ‖α s‖ +
          (w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3) * Real.exp (|w.sigma| * T)) volume t T :=
      (((hα_cont.mono hsub).norm.const_mul (covidJacBound p)).add continuousOn_const
        |>.intervalIntegrable_of_Icc ht.2)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le ht.2
      (by
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu.2] with s hsu hs
        have hsT : s ∈ Icc 0 T := ⟨ht.1.trans hs.1.le, hs.2⟩
        have hadj_op : ‖(covidStateJacobian p (covidTraj p hT x₀ u hu.1 s) (u s)).adjoint‖ ≤
            covidJacBound p := by
          rw [LinearIsometryEquiv.norm_map]
          exact opNorm_covidStateJacobian_le_on_boxCube
            (covidTraj_mem_boxCube p hT hx₀ hu.1 s hsT) (hsu hsT)
        exact (norm_add_le _ _).trans (add_le_add
          (((covidStateJacobian p (covidTraj p hT x₀ u hu.1 s) (u s)).adjoint.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hadj_op (norm_nonneg _)))
          (hg_bd s hsT))) hbd_ii
    rw [intervalIntegral.integral_add
      (((hα_cont.mono hsub).norm.const_mul (covidJacBound p)).intervalIntegrable_of_Icc ht.2)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hnorm
    have hlam_nn : 0 ≤ w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3 := by
      linarith [w.hlam 0, w.hlam 1, w.hlam 2, w.hlam 3]
    have hTt : (T - t) * ((w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3) * Real.exp (|w.sigma| * T)) ≤
        (w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3) * T * Real.exp (|w.sigma| * T) := by
      have h1 : T - t ≤ T := by linarith [ht.1]
      have h2 := mul_le_mul_of_nonneg_right h1
        (mul_nonneg hlam_nn (Real.exp_nonneg (|w.sigma| * T)))
      linarith
    dsimp only [α] at hnorm ⊢; linarith
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hα_cont.norm
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ covidJacBound_nonneg p) hgr_ineq
  intro t ht
  have h1 := hgr t ht
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 : Real.exp ((T - t) * covidJacBound p) ≤ Real.exp (covidJacBound p * T) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.1, covidJacBound_nonneg p])
  have hlam_nn : 0 ≤ w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3 := by
    linarith [w.hlam 0, w.hlam 1, w.hlam 2, w.hlam 3]
  have hC_nn : 0 ≤ (w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3) * T * Real.exp (|w.sigma| * T) := by
    positivity
  calc ‖α t‖
    _ ≤ (w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3) * T * Real.exp (|w.sigma| * T) *
          Real.exp ((T - t) * covidJacBound p) := h1
    _ ≤ (w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3) * T * Real.exp (|w.sigma| * T) *
          Real.exp (covidJacBound p * T) := mul_le_mul_of_nonneg_left h2 hC_nn
    _ = (w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3) * T *
          Real.exp (|w.sigma| * T + covidJacBound p * T) := by
        rw [mul_assoc, Real.exp_add]

/-- **Unconditional large-weight optimality for `feasibilityObj`**: when `0 ≤ T`, `0 < p.uMax`,
and every weight `w.b k` exceeds `feasibilityLargeWeightThreshold p w.lam w.sigma T`, the constant
full-effort control `fun _ _ ↦ p.uMax` is a global maximizer of `feasibilityObj`. -/
theorem exists_optimal_feasibilityControl_of_large_weights (p : CovidParams)
    (w : FeasibilityWeights) {T : ℝ} (hT : 0 ≤ T) (huMax : 0 < p.uMax)
    {x₀ : EuclideanSpace ℝ (Fin 7)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N)
    (hb_large : ∀ k : Fin 9, feasibilityLargeWeightThreshold p w.lam w.sigma T < w.b k) :
    let uFull : ℝ → (Fin 9 → ℝ) := fun _ _ ↦ p.uMax
    ∃ huFull : IsAdmissibleControl p.uMax T uFull,
      ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl p.uMax T u),
        feasibilityObj p w hT x₀ u hu.1 ≤ feasibilityObj p w hT x₀ uFull huFull.1 := by
  intro uFull
  have huFull : IsAdmissibleControl p.uMax T uFull :=
    IsAdmissibleControl.const fun _ ↦ ⟨p.huMax0, le_rfl⟩
  obtain ⟨uRel, huRel, hmaxRel⟩ := exists_optimal_feasibilityRelaxedControl p w hT x₀
  have hsw := charac_feasibilityRelaxedControl p w hT hx₀ huRel hmaxRel
  have huRel_eq : ∀ᵐ t ∂volume.restrict (Icc 0 T), uRel t = fun _ ↦ p.uMax := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hsw] with t ht hswt
    ext k
    refine (hswt k).1 ?_
    have hα_bd := norm_feasibilityAdjointTraj_le p w hT hx₀ huRel t ht
    have hcol_bd := norm_covidControlCol_le_on_boxCube
      (covidTraj_mem_boxCube p hT hx₀ huRel.1 t ht) k
    have hZ := covidZetaSum_nonneg p; have hT' := covidTauSum_nonneg p; have hN := p.hN.le
    have hlam_nn : 0 ≤ w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3 := by
      linarith [w.hlam 0, w.hlam 1, w.hlam 2, w.hlam 3]
    have hinner_bd : |⟪feasibilityAdjointTraj p w hT hx₀ huRel t,
        covidControlCol p (covidTraj p hT x₀ uRel huRel.1 t) k⟫| ≤
        3 * (covidZetaSum p + covidTauSum p) * p.N *
          ((w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3) * T *
            Real.exp (|w.sigma| * T + covidJacBound p * T)) :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hα_bd hcol_bd (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hexp_ge : Real.exp (-(|w.sigma| * T)) ≤ Real.exp (-w.sigma * t) :=
      Real.exp_le_exp.mpr (by
        have h1 : -|w.sigma| ≤ -w.sigma := neg_le_neg (le_abs_self w.sigma)
        have h2 : -|w.sigma| * T ≤ -|w.sigma| * t := by nlinarith [ht.2, abs_nonneg w.sigma]
        have h3 : -|w.sigma| * t ≤ -w.sigma * t := mul_le_mul_of_nonneg_right h1 ht.1
        linarith)
    have hth := mul_lt_mul_of_pos_right (hb_large k) huMax
    rw [feasibilityLargeWeightThreshold_apply] at hth
    have hmul_pos := mul_lt_mul_of_pos_right hth (Real.exp_pos (-(|w.sigma| * T)))
    have hprod_eq : (6 / p.uMax) * (covidZetaSum p + covidTauSum p) * p.N *
          ((w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3) * T *
            Real.exp (2 * |w.sigma| * T + covidJacBound p * T)) * p.uMax *
          Real.exp (-(|w.sigma| * T)) =
        2 * (3 * (covidZetaSum p + covidTauSum p) * p.N *
          ((w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3) * T *
            Real.exp (|w.sigma| * T + covidJacBound p * T))) := by
      have hexp_id : Real.exp (2 * |w.sigma| * T + covidJacBound p * T) *
          Real.exp (-(|w.sigma| * T)) = Real.exp (|w.sigma| * T + covidJacBound p * T) := by
        rw [← Real.exp_add]; congr 1; ring
      have hu_ne : p.uMax ≠ 0 := huMax.ne'
      calc (6 / p.uMax) * (covidZetaSum p + covidTauSum p) * p.N *
            ((w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3) * T *
              Real.exp (2 * |w.sigma| * T + covidJacBound p * T)) * p.uMax *
            Real.exp (-(|w.sigma| * T))
        _ = 6 * (covidZetaSum p + covidTauSum p) * p.N *
              ((w.lam 0 + w.lam 1 + w.lam 2 + w.lam 3) * T *
                (Real.exp (2 * |w.sigma| * T + covidJacBound p * T) *
                  Real.exp (-(|w.sigma| * T)))) := by field_simp [hu_ne]
        _ = _ := by rw [hexp_id]; ring
    have hwb_pos : 0 < w.b k * p.uMax := mul_pos (w.hb k) huMax
    have hwb_exp : w.b k * p.uMax * Real.exp (-(|w.sigma| * T)) ≤
        w.b k * p.uMax * Real.exp (-w.sigma * t) :=
      mul_le_mul_of_nonneg_left hexp_ge hwb_pos.le
    linarith [(abs_le.mp hinner_bd).1]
  have htraj_eq : EqOn (covidTraj p hT x₀ uRel huRel.1)
      (covidTraj p hT x₀ uFull huFull.1) (Icc 0 T) := by
    refine eqOn_covidTraj_of_eq_add_intervalIntegral p hT huFull
      (continuousOn_covidTraj p hT x₀ uRel huRel.1)
      (covidTraj_mem_boxCube p hT hx₀ huRel.1) fun t ht ↦ ?_
    rw [covidTraj_eq_add_intervalIntegral p hT hx₀ huRel t ht]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp huRel_eq] with s hs hst
    rw [uIoc_of_le ht.1] at hst
    rw [hs ⟨hst.1.le, hst.2.trans ht.2⟩]
  have hrel_eq : feasibilityRelaxedObj p w hT x₀ uRel huRel.1 =
      feasibilityRelaxedObj p w hT x₀ uFull huFull.1 := by
    rw [feasibilityRelaxedObj_apply, feasibilityRelaxedObj_apply]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp huRel_eq] with s hs hst
    rw [uIoc_of_le hT] at hst
    have hsT := Ioc_subset_Icc_self hst
    rw [htraj_eq hsT, hs hsT]
  exact ⟨huFull, isMax_feasibilityObj_of_bangBang_relaxed p w hT x₀ huFull
    (fun u hu ↦ (hmaxRel u hu).trans_eq hrel_eq)
    (Eventually.of_forall fun _ _ ↦ Or.inr rfl)⟩

end RelaxedAndLargeWeight

/-! ### Repaired bang-bang Pontryagin characterization and non-vacuity witness -/

section RepairedCharacterization

/-- **Repaired feasibility optimal control characterization**: for `0 < p.uMax`, any global
maximizer `uStar` of `feasibilityObj` satisfies:
1. the backward adjoint system with `α*(T) = 0`,
2. pointwise maximization of `feasibilityHamiltonian` on `controlBox p.uMax` a.e., and
3. almost-everywhere bang-bang saturation `u*(t)_k ∈ {0, uMax}` governed by the exact
   `e^{σ t} ω_k*(t) ≶ uMax / 2` threshold. -/
theorem charac_feasibilityOptimalControl (p : CovidParams) (w : FeasibilityWeights) {T : ℝ}
    (hT : 0 ≤ T) (huMax : 0 < p.uMax) {x₀ : EuclideanSpace ℝ (Fin 7)}
    (hx₀ : x₀ ∈ ODE.massSimplex (Fin 7) p.N) {uStar : ℝ → (Fin 9 → ℝ)}
    (huStar : IsAdmissibleControl p.uMax T uStar)
    (hmax : ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl p.uMax T u),
      feasibilityObj p w hT x₀ u hu.1 ≤ feasibilityObj p w hT x₀ uStar huStar.1) :
    let xStar := covidTraj p hT x₀ uStar huStar.1
    let αStar := feasibilityAdjointTraj p w hT hx₀ huStar
    αStar T = 0 ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt (fun s ↦ αStar s 0)
          ((αStar t 0 - αStar t 1) / p.N *
            (1 - uStar t 0 + uStar t 1 - uStar t 2 - uStar t 3 - uStar t 4) *
            covidForce p (xStar t)) t ∧
        HasDerivAt (fun s ↦ αStar s 1)
          ((αStar t 1 - αStar t 2) * (1 - uStar t 5) * p.tauEIa -
            w.lam 0 * Real.exp (-w.sigma * t)) t ∧
        HasDerivAt (fun s ↦ αStar s 2)
          ((αStar t 0 - αStar t 1) * xStar t 0 / p.N *
              (1 - uStar t 0 + uStar t 1 - uStar t 2 - uStar t 3 - uStar t 4) * p.zetaIaS +
            (1 - uStar t 5) * ((αStar t 2 - αStar t 3) * p.tauIaIs +
              (αStar t 2 - αStar t 5) * p.tauIaR) -
            w.lam 1 * Real.exp (-w.sigma * t)) t ∧
        HasDerivAt (fun s ↦ αStar s 3)
          ((αStar t 0 - αStar t 1) * xStar t 0 / p.N *
              (1 - uStar t 0 + uStar t 1 - uStar t 2 - uStar t 3 - uStar t 4) * p.zetaIsS +
            (1 - uStar t 6 - uStar t 7) *
              ((αStar t 3 - αStar t 5) * p.tauIsR + (αStar t 3 - αStar t 4) * p.tauIsH +
                (αStar t 3 - αStar t 6) * p.tauIsD) -
            w.lam 2 * Real.exp (-w.sigma * t)) t ∧
        HasDerivAt (fun s ↦ αStar s 4)
          ((αStar t 0 - αStar t 1) * xStar t 0 / p.N *
              (1 - uStar t 0 + uStar t 1 - uStar t 2 - uStar t 3 - uStar t 4) * p.zetaHS +
            (1 - uStar t 8) * (αStar t 4 - αStar t 6) * p.tauHD +
            uStar t 8 * (αStar t 4 - αStar t 5) * p.tauHR -
            w.lam 3 * Real.exp (-w.sigma * t)) t ∧
        HasDerivAt (fun s ↦ αStar s 5)
          ((αStar t 5 - αStar t 0) * (1 - uStar t 2 - uStar t 3 - uStar t 4) * p.tauRS) t ∧
        HasDerivAt (fun s ↦ αStar s 6) 0 t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        IsMaxOn (feasibilityHamiltonian p w t (xStar t) (αStar t))
          (controlBox p.uMax) (uStar t)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ k : Fin 9,
        (uStar t k = 0 ∨ uStar t k = p.uMax) ∧
        (Real.exp (w.sigma * t) * feasibilityOmega p w (xStar t) (αStar t) k < p.uMax / 2 →
          uStar t k = p.uMax) ∧
        (p.uMax / 2 < Real.exp (w.sigma * t) * feasibilityOmega p w (xStar t) (αStar t) k →
          uStar t k = 0)) := by
  intro xStar αStar
  let ψ : Fin 9 → ℝ → ℝ := fun i v ↦ (1 / 2 : ℝ) * (w.b i * v ^ 2)
  let q (k : Fin 9) (t v : ℝ) : ℝ :=
    (1 / 2 : ℝ) * w.b k * Real.exp (-w.sigma * t) * v ^ 2 +
      ⟪αStar t, covidControlCol p (xStar t) k⟫ * v
  have hsep_eq : ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))),
      (∫ t in (0 : ℝ)..T, sepFeasIntegrand w ψ t (covidTraj p hT x₀ u hu t) (u t)) =
        feasibilityObj p w hT x₀ u hu := fun u hu ↦ by
    rw [feasibilityObj_apply]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [sepFeasIntegrand, ψ, feasibilityLagrangian_apply, ← Finset.mul_sum]
  have hmax' : ∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl p.uMax T u),
      (∫ t in (0 : ℝ)..T, sepFeasIntegrand w ψ t (covidTraj p hT x₀ u hu.1 t) (u t)) ≤
        ∫ t in (0 : ℝ)..T, sepFeasIntegrand w ψ t (covidTraj p hT x₀ uStar huStar.1 t) (uStar t) :=
    fun u hu ↦ by rw [hsep_eq u hu.1, hsep_eq uStar huStar.1]; exact hmax u hu
  have hall0 : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ k : Fin 9, q k t 0 ≤ q k t (uStar t k) :=
    ae_all_iff.mpr fun k ↦
      (ae_sep_needle_le p w (fun _ ↦ by fun_prop) hT hx₀ huStar hmax' k (c := 0)
        ⟨le_rfl, p.huMax0⟩).mono fun t ht ↦ by dsimp only [ψ, q] at ht ⊢; linarith
  have hallM : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ k : Fin 9, q k t p.uMax ≤ q k t (uStar t k) :=
    ae_all_iff.mpr fun k ↦
      (ae_sep_needle_le p w (fun _ ↦ by fun_prop) hT hx₀ huStar hmax' k (c := p.uMax)
        ⟨p.huMax0, le_rfl⟩).mono fun t ht ↦ by dsimp only [ψ, q] at ht ⊢; linarith
  have hham_decomp : ∀ (t : ℝ) (v₁ v₀ : Fin 9 → ℝ),
      feasibilityHamiltonian p w t (xStar t) (αStar t) v₁ -
        feasibilityHamiltonian p w t (xStar t) (αStar t) v₀ =
      ∑ k : Fin 9, (q k t (v₁ k) - q k t (v₀ k)) :=
    fun t v₁ v₀ ↦ feasibilityHamiltonian_sub_eq_sum p w t (xStar t) (αStar t) v₁ v₀
  have hpointwise : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ∀ k : Fin 9,
        (∀ v ∈ Icc 0 p.uMax, q k t v ≤ q k t (uStar t k)) ∧
        (uStar t k = 0 ∨ uStar t k = p.uMax) ∧
        (Real.exp (w.sigma * t) * feasibilityOmega p w (xStar t) (αStar t) k < p.uMax / 2 →
          uStar t k = p.uMax) ∧
        (p.uMax / 2 < Real.exp (w.sigma * t) * feasibilityOmega p w (xStar t) (αStar t) k →
          uStar t k = 0) := by
    filter_upwards [huStar.2, hall0, hallM] with t htu h0 hM k
    have hbk := w.hb k
    have hexp := Real.exp_pos (-w.sigma * t)
    have hA : 0 < (1 / 2 : ℝ) * w.b k * Real.exp (-w.sigma * t) := by positivity
    have hcomb : ∀ v : ℝ, (p.uMax - v) * (q k t 0 - q k t v) + v * (q k t p.uMax - q k t v) =
        (1 / 2 : ℝ) * w.b k * Real.exp (-w.sigma * t) * p.uMax * v * (p.uMax - v) := fun v ↦ by
      dsimp only [q]; ring
    have hmax_v : ∀ v ∈ Icc 0 p.uMax, q k t v ≤ q k t (uStar t k) := fun v hv ↦ by
      have hid := hcomb v
      have hnn : 0 ≤ (1 / 2 : ℝ) * w.b k * Real.exp (-w.sigma * t) * p.uMax * v * (p.uMax - v) :=
        mul_nonneg (mul_nonneg (mul_nonneg hA.le huMax.le) hv.1) (sub_nonneg.mpr hv.2)
      have hle0 : (p.uMax - v) * q k t 0 ≤ (p.uMax - v) * q k t (uStar t k) :=
        mul_le_mul_of_nonneg_left (h0 k) (sub_nonneg.mpr hv.2)
      have hleM : v * q k t p.uMax ≤ v * q k t (uStar t k) :=
        mul_le_mul_of_nonneg_left (hM k) hv.1
      have hmul : p.uMax * q k t v ≤ p.uMax * q k t (uStar t k) := by linarith
      exact le_of_mul_le_mul_left hmul huMax
    have hbb : uStar t k = 0 ∨ uStar t k = p.uMax := by
      have hid := hcomb (uStar t k)
      have hle1 : (p.uMax - uStar t k) * (q k t 0 - q k t (uStar t k)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (htu k).2) (sub_nonpos.mpr (h0 k))
      have hle2 : uStar t k * (q k t p.uMax - q k t (uStar t k)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (htu k).1 (sub_nonpos.mpr (hM k))
      have hprod_pos : 0 < (1 / 2 : ℝ) * w.b k * Real.exp (-w.sigma * t) * p.uMax :=
        mul_pos hA huMax
      have hnn : 0 ≤ uStar t k * (p.uMax - uStar t k) :=
        mul_nonneg (htu k).1 (sub_nonneg.mpr (htu k).2)
      have hzero : uStar t k * (p.uMax - uStar t k) = 0 := by nlinarith
      rcases mul_eq_zero.mp hzero with hz | hf
      · exact Or.inl hz
      · exact Or.inr (sub_eq_zero.mp hf).symm
    have hq_diff : q k t p.uMax - q k t 0 =
        w.b k * Real.exp (-w.sigma * t) * p.uMax *
          (p.uMax / 2 - Real.exp (w.sigma * t) * feasibilityOmega p w (xStar t) (αStar t) k) := by
      dsimp only [q]; rw [inner_covidControlCol_eq_stationary p w t (xStar t) (αStar t) k]; ring
    refine ⟨hmax_v, hbb, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
    · rcases hbb with hzero | hfull
      · exfalso
        have hpos : 0 < q k t p.uMax - q k t 0 := by
          rw [hq_diff]; exact mul_pos (mul_pos (mul_pos hbk hexp) huMax) (sub_pos.mpr hlt)
        linarith [hM k, show q k t (uStar t k) = q k t 0 by rw [hzero]]
      · exact hfull
    · rcases hbb with hzero | hfull
      · exact hzero
      · exfalso
        have hneg : q k t p.uMax - q k t 0 < 0 := by
          rw [hq_diff]; exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hbk hexp) huMax)
            (sub_neg.mpr hgt)
        linarith [h0 k, show q k t (uStar t k) = q k t p.uMax by rw [hfull]]
  refine ⟨feasibilityAdjointTraj_terminal p w hT hx₀ huStar,
    ae_hasDerivAt_feasibilityAdjointTraj_coords p w hT hx₀ huStar, ?_, ?_⟩
  · filter_upwards [hpointwise] with t ht
    rw [isMaxOn_iff]
    intro v hv
    have hsum : ∑ k : Fin 9, (q k t (v k) - q k t (uStar t k)) ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ sub_nonpos.mpr ((ht k).1 (v k) (hv k))
    linarith [hham_decomp t v (uStar t)]
  · filter_upwards [hpointwise] with t ht k
    exact ⟨(ht k).2.1, (ht k).2.2.1, (ht k).2.2.2⟩

/-- Non-vacuity witness for `charac_feasibilityOptimalControl`: on `sampleCovidParams` and
`sampleInitialState` over `[0, 1]` with sufficiently large positive weights `b`, constant full
effort is globally optimal and satisfies the full repaired bang-bang characterization. -/
theorem witness_feasibilityOptimalControl :
    let B : ℝ := feasibilityLargeWeightThreshold sampleCovidParams ![1, 1, 1, 1] (1 / 10) 1 + 1
    let w : FeasibilityWeights :=
      { lam := ![1, 1, 1, 1]
        hlam := fun i ↦ by fin_cases i <;> norm_num
        b := fun _ ↦ B
        hb := fun _ ↦ by
          have hth : 0 ≤ feasibilityLargeWeightThreshold sampleCovidParams ![1, 1, 1, 1] (1 / 10)
              1 := by
            rw [feasibilityLargeWeightThreshold_apply]
            have hZ := covidZetaSum_nonneg sampleCovidParams
            have hT' := covidTauSum_nonneg sampleCovidParams
            have hN := sampleCovidParams.hN.le
            have hu := sampleCovidParams.huMax0
            have hlam : (0 : ℝ) ≤ (![1, 1, 1, 1] : Fin 4 → ℝ) 0 + (![1, 1, 1, 1] : Fin 4 → ℝ) 1 +
                (![1, 1, 1, 1] : Fin 4 → ℝ) 2 + (![1, 1, 1, 1] : Fin 4 → ℝ) 3 := by norm_num
            positivity
          dsimp only [B]; linarith
        sigma := 1 / 10 }
    ∃ (uStar : ℝ → (Fin 9 → ℝ)) (huStar : IsAdmissibleControl sampleCovidParams.uMax 1 uStar),
      (∀ (u : ℝ → (Fin 9 → ℝ)) (hu : IsAdmissibleControl sampleCovidParams.uMax 1 u),
        feasibilityObj sampleCovidParams w zero_le_one sampleInitialState u hu.1 ≤
          feasibilityObj sampleCovidParams w zero_le_one sampleInitialState uStar huStar.1) ∧
      feasibilityAdjointTraj sampleCovidParams w zero_le_one sampleInitialState_mem_massSimplex
          huStar 1 = 0 ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        IsMaxOn (feasibilityHamiltonian sampleCovidParams w t
            (covidTraj sampleCovidParams zero_le_one sampleInitialState uStar huStar.1 t)
            (feasibilityAdjointTraj sampleCovidParams w zero_le_one
              sampleInitialState_mem_massSimplex huStar t))
          (controlBox sampleCovidParams.uMax) (uStar t)) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∀ k : Fin 9,
        uStar t k = 0 ∨ uStar t k = sampleCovidParams.uMax) := by
  intro B w
  have huMax : (0 : ℝ) < sampleCovidParams.uMax := by
    change (0 : ℝ) < 1 / 4; norm_num
  have hb_large : ∀ k : Fin 9,
      feasibilityLargeWeightThreshold sampleCovidParams w.lam w.sigma 1 < w.b k := fun _ ↦ by
    change feasibilityLargeWeightThreshold sampleCovidParams ![1, 1, 1, 1] (1 / 10) 1 < B
    dsimp only [B]; linarith
  obtain ⟨huFull, hmax⟩ := exists_optimal_feasibilityControl_of_large_weights sampleCovidParams w
    zero_le_one huMax sampleInitialState_mem_massSimplex hb_large
  have hchar := charac_feasibilityOptimalControl sampleCovidParams w zero_le_one huMax
    sampleInitialState_mem_massSimplex huFull hmax
  exact ⟨fun _ _ ↦ sampleCovidParams.uMax, huFull, hmax, hchar.1, hchar.2.2.1,
    hchar.2.2.2.mono fun t ht k ↦ (ht k).1⟩

end RepairedCharacterization

end Papers.arxiv_2505_18209
