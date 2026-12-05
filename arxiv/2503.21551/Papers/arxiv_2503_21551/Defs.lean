module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Ferraro, Christian Grilletta,
   Emanuele Pigani, Samir Suweis, Sandro Azaele, Amos Maritan, "Synchronization and chaos in
   complex ecological communities with delayed interactions", arXiv:2503.21551 (v1),
   https://arxiv.org/abs/2503.21551v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Delayed Generalized Lotka–Volterra Models and Environment Projection

Foundational definitions and exact environment-elimination theorems for complex ecological
communities with delayed interactions.

## Main declarations

- `CoupledCommunityEnv`: parameters for a community of `S` species coupled linearly to `R`
  external environmental variables.
- `linearEnvGrowthRate`, `IsLinearEnvSolution`, `effectiveGrowthRate`, `effectiveMemoryKernel`:
  linearized community–environment dynamics and projected effective parameters.
- `env_variation_of_constants`: exact integral representation of linearly relaxing external
  variables.
- `env_elimination_gives_delayed_glv`: exact projection of the `(S + R)`-dimensional coupled
  system onto the delayed generalized Lotka–Volterra integro-differential equation.
- `consumer_resource_competitive_kernel`, `effectiveGrowthRate_strictMono_uptake`: positivity of
  effective growth rates, strict monotonicity in consumer uptake rates `b_{iμ}`, and negativity
  of the projected memory kernel for consumer–resource couplings.
- `twoSpeciesTwoResourceEnv`, `twoSpeciesTwoResourceEnv_witness`: non-degenerate `S = 2, R = 2`
  consumer–resource instance jointly witnessing the environment-elimination projection and
  competitive kernel signs.
- `IsDistributedDelayedGLV`, `IsDiscreteDelayedGLV`, `IsLowHetDiscreteDMFT`: normalized
  delayed generalized Lotka–Volterra and low-heterogeneity dynamical mean-field equations.
- `quenchedEquilibrium`, `quenchedEquilibriumWithIntra`, `quenchedEquilibrium_stationary`,
  `quenchedEquilibrium_isLowHetDiscreteDMFT`: stationary quenched abundance profiles and their
  stationary DMFT solution property.

## Source correspondence

- `2_results.tex`: `\label{eq:xydot}`, and stationary abundance `x^*(z)`.
- `4_MM.tex`: `\label{eq:MM-ydot}` and equations for `r_i`,
  `K_{ij}(\tau)`, and consumer–resource uptake monotonicity (line 21).
- `arXiv:2503.21551v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_21551

open MeasureTheory ProbabilityTheory Filter

/-- Parameters of a community of `S` species coupled linearly to `R` external environmental
variables near steady state. -/
@[ext]
structure CoupledCommunityEnv (S R : ℕ) where
  /-- Direct species–species interaction matrix `a_{ij}`. -/
  a : Fin S → Fin S → ℝ
  /-- Species–environment response coefficients `b_{iμ}`. -/
  b : Fin S → Fin R → ℝ
  /-- Environment–species feedback coefficients `c_{μj}`. -/
  c : Fin R → Fin S → ℝ
  /-- Environmental relaxation rates `r_μ`. -/
  rEnv : Fin R → ℝ
  /-- Reference steady-state species abundances `x_i^*`. -/
  xStar : Fin S → ℝ
  /-- Reference steady-state environmental variables `y_μ^*`. -/
  yStar : Fin R → ℝ

/-- Linearized growth rate `g_i(x, y) = ∑_j a_{ij} x_j + ∑_μ b_{iμ} (y_μ - y_μ^*)`. -/
@[expose] def linearEnvGrowthRate {S R : ℕ} (p : CoupledCommunityEnv S R)
    (x : Fin S → ℝ) (y : Fin R → ℝ) (i : Fin S) : ℝ :=
  ∑ j : Fin S, p.a i j * x j + ∑ μ : Fin R, p.b i μ * (y μ - p.yStar μ)

@[simp]
lemma linearEnvGrowthRate_apply {S R : ℕ} (p : CoupledCommunityEnv S R)
    (x : Fin S → ℝ) (y : Fin R → ℝ) (i : Fin S) :
    linearEnvGrowthRate p x y i =
      ∑ j : Fin S, p.a i j * x j + ∑ μ : Fin R, p.b i μ * (y μ - p.yStar μ) :=
  rfl

/-- Trajectory `y : Fin R → ℝ → ℝ` solves the linearized external-variable dynamics
`ẏ_μ(t) = -r_μ (y_μ(t) - y_μ^*) + ∑_j c_{μj} (x_j(t) - x_j^*)`. -/
def IsLinearEnvSolution {S R : ℕ} (p : CoupledCommunityEnv S R)
    (x : Fin S → ℝ → ℝ) (y : Fin R → ℝ → ℝ) : Prop :=
  ∀ (μ : Fin R) (t : ℝ),
    HasDerivAt (y μ)
      (-p.rEnv μ * (y μ t - p.yStar μ) + ∑ j : Fin S, p.c μ j * (x j t - p.xStar j)) t

lemma isLinearEnvSolution_iff {S R : ℕ} (p : CoupledCommunityEnv S R)
    (x : Fin S → ℝ → ℝ) (y : Fin R → ℝ → ℝ) :
    IsLinearEnvSolution p x y ↔
      ∀ (μ : Fin R) (t : ℝ),
        HasDerivAt (y μ)
          (-p.rEnv μ * (y μ t - p.yStar μ) + ∑ j : Fin S, p.c μ j * (x j t - p.xStar j)) t :=
  Iff.rfl

/-- Effective intrinsic growth rate `r_i = -∑_j ∑_μ (b_{iμ} c_{μj} x_j^*) / r_μ` induced by
eliminating external variables. -/
@[expose] noncomputable def effectiveGrowthRate {S R : ℕ} (p : CoupledCommunityEnv S R)
    (i : Fin S) : ℝ :=
  -∑ j : Fin S, ∑ μ : Fin R, p.b i μ * p.c μ j * p.xStar j / p.rEnv μ

@[simp]
lemma effectiveGrowthRate_apply {S R : ℕ} (p : CoupledCommunityEnv S R) (i : Fin S) :
    effectiveGrowthRate p i =
      -∑ j : Fin S, ∑ μ : Fin R, p.b i μ * p.c μ j * p.xStar j / p.rEnv μ :=
  rfl

/-- Effective delayed interaction kernel `K^{mem}_{ij}(τ) = r_i⁻¹ ∑_μ e^{-r_μ τ} b_{iμ} c_{μj}`
for lag `τ ≥ 0`. -/
@[expose] noncomputable def effectiveMemoryKernel {S R : ℕ} (p : CoupledCommunityEnv S R)
    (i j : Fin S) (τ : ℝ) : ℝ :=
  (effectiveGrowthRate p i)⁻¹ * ∑ μ : Fin R, Real.exp (-p.rEnv μ * τ) * p.b i μ * p.c μ j

@[simp]
lemma effectiveMemoryKernel_apply {S R : ℕ} (p : CoupledCommunityEnv S R)
    (i j : Fin S) (τ : ℝ) :
    effectiveMemoryKernel p i j τ =
      (effectiveGrowthRate p i)⁻¹ * ∑ μ : Fin R, Real.exp (-p.rEnv μ * τ) * p.b i μ * p.c μ j :=
  rfl

private lemma integrableOn_exp_neg_mul_Ioi' {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-r * τ)) (Set.Ioi 0) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (I := r⁻¹) 0
    (fun _ ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).integrableOn_Ioc)
    tendsto_id ?_
  have h_eq : ∀ b : ℝ,
      ∫ τ in (0 : ℝ)..b, ‖Real.exp (-r * τ)‖ = r⁻¹ - r⁻¹ * Real.exp (-r * b) := by
    intro b
    have h1 : ∀ τ ∈ Set.uIcc (0 : ℝ) b,
        HasDerivAt (fun u : ℝ ↦ -r⁻¹ * Real.exp (-r * u)) (Real.exp (-r * τ)) τ := by
      intro τ _
      have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-r * u)) (Real.exp (-r * τ) * (-r)) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (-r)).exp
      convert hd.const_mul (-r⁻¹) using 1
      field_simp [hr.ne']
    have h2 : IntervalIntegrable (fun τ : ℝ ↦ Real.exp (-r * τ)) volume 0 b :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 b
    calc
      ∫ τ in (0 : ℝ)..b, ‖Real.exp (-r * τ)‖
        = ∫ τ in (0 : ℝ)..b, Real.exp (-r * τ) := by
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ = -r⁻¹ * Real.exp (-r * b) - (-r⁻¹ * Real.exp (-r * 0)) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt h1 h2
      _ = r⁻¹ - r⁻¹ * Real.exp (-r * b) := by simp; ring
  simp_rw [h_eq]
  have hlim : Tendsto (fun b : ℝ ↦ r⁻¹ * Real.exp (-r * b)) atTop (nhds 0) := by
    have hmul : Tendsto (fun b : ℝ ↦ -r * b) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr) tendsto_id
    simpa using (tendsto_const_nhds (x := r⁻¹)).mul (Real.tendsto_exp_atBot.comp hmul)
  simpa using (tendsto_const_nhds (x := r⁻¹)).sub hlim

private lemma integral_exp_neg_mul_Ioi' {r : ℝ} (hr : 0 < r) :
    ∫ τ : ℝ in Set.Ioi 0, Real.exp (-r * τ) = r⁻¹ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := r) zero_lt_one hr
  simp only [sub_self, Real.rpow_zero, one_mul, Real.Gamma_one, mul_one, one_div,
    Real.rpow_one] at h
  convert h using 2
  funext τ
  rw [neg_mul]

private lemma integrableOn_shifted_exp_Ioi {r t : ℝ} (hr : 0 < r)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : ∃ M : ℝ, ∀ s : ℝ, |f s| ≤ M) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-r * τ) * f (t - τ)) (Set.Ioi 0) := by
  obtain ⟨M, hM⟩ := hf_bdd
  refine Integrable.mono' ((integrableOn_exp_neg_mul_Ioi' hr).const_mul M)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hf_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le

private lemma integrableOn_finset_sum_Ioi {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ j ∈ s, IntegrableOn (g j) (Set.Ioi 0)) :
    IntegrableOn (fun τ ↦ ∑ j ∈ s, g j τ) (Set.Ioi 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h_eq : (fun τ ↦ ∑ j ∈ insert a s, g j τ) = (fun τ ↦ g a τ + ∑ j ∈ s, g j τ) := by
      funext τ
      exact Finset.sum_insert ha
    rw [h_eq]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma setIntegral_finset_sum_Ioi {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ j ∈ s, IntegrableOn (g j) (Set.Ioi 0)) :
    ∫ τ : ℝ in Set.Ioi 0, ∑ j ∈ s, g j τ = ∑ j ∈ s, ∫ τ : ℝ in Set.Ioi 0, g j τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_Ioi s g fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

/-- Exact variation-of-constants formula for a linearly relaxing external variable `y_μ(t)` with
relaxation rate `r_μ > 0` and vanishing past boundary term
`lim_{t₀ → -∞} e^{r_μ t₀}(y_μ(t₀) - y_μ^*) = 0`. -/
theorem env_variation_of_constants {S R : ℕ} (p : CoupledCommunityEnv S R)
    {x : Fin S → ℝ → ℝ} {y : Fin R → ℝ → ℝ}
    (hsol : IsLinearEnvSolution p x y)
    (hr : ∀ μ : Fin R, 0 < p.rEnv μ)
    (hx_cont : ∀ j : Fin S, Continuous (x j))
    (hx_bdd : ∀ j : Fin S, ∃ M : ℝ, ∀ s : ℝ, |x j s| ≤ M)
    (hy_past : ∀ μ : Fin R,
      Tendsto (fun t₀ : ℝ ↦ Real.exp (p.rEnv μ * t₀) * (y μ t₀ - p.yStar μ))
        atBot (nhds 0))
    (μ : Fin R) (t : ℝ) :
    y μ t = p.yStar μ +
      ∫ τ : ℝ in Set.Ioi 0, Real.exp (-p.rEnv μ * τ) *
        ∑ j : Fin S, p.c μ j * (x j (t - τ) - p.xStar j) := by
  set r := p.rEnv μ
  set F : ℝ → ℝ := fun s ↦ ∑ j : Fin S, p.c μ j * (x j s - p.xStar j)
  have hr_pos : 0 < r := hr μ
  have hF_cont : Continuous F := by
    change Continuous (fun s ↦ ∑ j ∈ Finset.univ, p.c μ j * (x j s - p.xStar j))
    induction (Finset.univ : Finset (Fin S)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_const.mul ((hx_cont a).sub continuous_const)).add ih
  have hF_bdd : ∃ M : ℝ, ∀ s : ℝ, |F s| ≤ M := by
    choose M hM using hx_bdd
    refine ⟨∑ j : Fin S, |p.c μ j| * (M j + |p.xStar j|), fun s ↦ ?_⟩
    calc
      |F s| ≤ ∑ j : Fin S, |p.c μ j * (x j s - p.xStar j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin S, |p.c μ j| * (M j + |p.xStar j|) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc
          |x j s - p.xStar j| ≤ |x j s| + |p.xStar j| := abs_sub _ _
          _ ≤ M j + |p.xStar j| := add_le_add_left (hM j s) _
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ Real.exp (r * u) * (y μ u - p.yStar μ))
        (Real.exp (r * s) * F s) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (r * u)) (Real.exp (r * s) * r) s := by
      simpa using ((hasDerivAt_id s).const_mul r).exp
    have h2 : HasDerivAt (fun u : ℝ ↦ y μ u - p.yStar μ)
        (-r * (y μ s - p.yStar μ) + F s) s :=
      (hsol μ s).sub_const (p.yStar μ)
    convert h1.mul h2 using 1
    ring
  have hcont_int : Continuous (fun s : ℝ ↦ Real.exp (r * s) * F s) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hF_cont
  have hftc : ∀ t₀ : ℝ,
      ∫ s in t₀..t, Real.exp (r * s) * F s =
        Real.exp (r * t) * (y μ t - p.yStar μ) -
          Real.exp (r * t₀) * (y μ t₀ - p.yStar μ) := by
    intro t₀
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont_int.intervalIntegrable t₀ t)
  have hchange : ∀ t₀ : ℝ,
      ∫ s in t₀..t, Real.exp (r * s) * F s =
        Real.exp (r * t) * ∫ τ in (0 : ℝ)..(t - t₀), Real.exp (-r * τ) * F (t - τ) := by
    intro t₀
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ Real.exp (r * u) * F u) t (a := 0) (b := t - t₀)
    simp only [sub_zero, sub_sub_cancel] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hexp : Real.exp (r * (t - τ)) = Real.exp (r * t) * Real.exp (-r * τ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  have hint_Ioi : IntegrableOn (fun τ : ℝ ↦ Real.exp (-r * τ) * F (t - τ)) (Set.Ioi 0) :=
    integrableOn_shifted_exp_Ioi hr_pos hF_cont hF_bdd
  have h_tendsto_int :
      Tendsto (fun t₀ : ℝ ↦
        Real.exp (r * t) * ∫ τ in (0 : ℝ)..(t - t₀), Real.exp (-r * τ) * F (t - τ))
        atBot (nhds (Real.exp (r * t) * ∫ τ in Set.Ioi 0, Real.exp (-r * τ) * F (t - τ))) := by
    refine Tendsto.const_mul (Real.exp (r * t)) ?_
    have hlim_top : Tendsto (fun t₀ : ℝ ↦ t - t₀) atBot atTop := by
      simpa [sub_eq_add_neg] using
        (tendsto_const_nhds (x := t)).add_atTop Filter.tendsto_neg_atBot_atTop
    exact (intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_id).comp hlim_top
  have h_tendsto_rhs :
      Tendsto (fun t₀ : ℝ ↦
        Real.exp (r * t) * (y μ t - p.yStar μ) -
          Real.exp (r * t₀) * (y μ t₀ - p.yStar μ))
        atBot (nhds (Real.exp (r * t) * (y μ t - p.yStar μ))) := by
    simpa using tendsto_const_nhds.sub (hy_past μ)
  have heq_fun :
      (fun t₀ : ℝ ↦ Real.exp (r * t) * ∫ τ in (0 : ℝ)..(t - t₀), Real.exp (-r * τ) * F (t - τ)) =
        (fun t₀ : ℝ ↦ Real.exp (r * t) * (y μ t - p.yStar μ) -
          Real.exp (r * t₀) * (y μ t₀ - p.yStar μ)) := by
    funext t₀
    rw [← hchange t₀, hftc t₀]
  rw [heq_fun] at h_tendsto_int
  have h_exp_eq :
      Real.exp (r * t) * (y μ t - p.yStar μ) =
        Real.exp (r * t) * ∫ τ in Set.Ioi 0, Real.exp (-r * τ) * F (t - τ) :=
    tendsto_nhds_unique h_tendsto_rhs h_tendsto_int
  have h_sub_eq : y μ t - p.yStar μ = ∫ τ in Set.Ioi 0, Real.exp (-r * τ) * F (t - τ) :=
    mul_left_cancel₀ (Real.exp_ne_zero _) h_exp_eq
  linarith

/-- Eliminating the linearly relaxing environmental variables `y_μ` from `ẋ_i = x_i g_i(x, y)`
produces the exact delayed generalized Lotka–Volterra integro-differential equation with
effective growth rates `r_i = effectiveGrowthRate p i` and memory kernels
`K^{mem}_{ij}(τ) = effectiveMemoryKernel p i j τ`. -/
theorem env_elimination_gives_delayed_glv {S R : ℕ} (p : CoupledCommunityEnv S R)
    {x : Fin S → ℝ → ℝ} {y : Fin R → ℝ → ℝ}
    (hx_eq : ∀ (i : Fin S) (t : ℝ),
      HasDerivAt (x i) (x i t * linearEnvGrowthRate p (fun j ↦ x j t) (fun μ ↦ y μ t) i) t)
    (hsol : IsLinearEnvSolution p x y)
    (hr : ∀ μ : Fin R, 0 < p.rEnv μ)
    (hx_cont : ∀ j : Fin S, Continuous (x j))
    (hx_bdd : ∀ j : Fin S, ∃ M : ℝ, ∀ s : ℝ, |x j s| ≤ M)
    (hy_past : ∀ μ : Fin R,
      Tendsto (fun t₀ : ℝ ↦ Real.exp (p.rEnv μ * t₀) * (y μ t₀ - p.yStar μ))
        atBot (nhds 0))
    (i : Fin S) (hr_i : effectiveGrowthRate p i ≠ 0) (t : ℝ) :
    HasDerivAt (x i)
      (effectiveGrowthRate p i * x i t *
        (1 + (effectiveGrowthRate p i)⁻¹ * ∑ j : Fin S, p.a i j * x j t +
          ∑ j : Fin S, ∫ τ : ℝ in Set.Ioi 0, effectiveMemoryKernel p i j τ * x j (t - τ))) t := by
  have hy_rep : ∀ μ : Fin R,
      y μ t - p.yStar μ =
        ∑ j : Fin S, p.c μ j *
          (∫ τ : ℝ in Set.Ioi 0, Real.exp (-p.rEnv μ * τ) * (x j (t - τ) - p.xStar j)) := by
    intro μ
    rw [env_variation_of_constants p hsol hr hx_cont hx_bdd hy_past μ t, add_sub_cancel_left]
    have h_int_sum :
        ∫ τ : ℝ in Set.Ioi 0,
          ∑ j : Fin S, Real.exp (-p.rEnv μ * τ) * (p.c μ j * (x j (t - τ) - p.xStar j)) =
          ∑ j : Fin S, ∫ τ : ℝ in Set.Ioi 0,
            Real.exp (-p.rEnv μ * τ) * (p.c μ j * (x j (t - τ) - p.xStar j)) := by
      refine setIntegral_finset_sum_Ioi Finset.univ _ fun j _ ↦ ?_
      refine IntegrableOn.congr_fun
        (((integrableOn_shifted_exp_Ioi (t := t) (hr μ) (hx_cont j) (hx_bdd j)).sub
          ((integrableOn_exp_neg_mul_Ioi' (hr μ)).mul_const (p.xStar j))).const_mul (p.c μ j))
        (fun τ _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
    calc
      ∫ τ : ℝ in Set.Ioi 0, Real.exp (-p.rEnv μ * τ) *
          ∑ j : Fin S, p.c μ j * (x j (t - τ) - p.xStar j)
        = ∫ τ : ℝ in Set.Ioi 0,
            ∑ j : Fin S, Real.exp (-p.rEnv μ * τ) * (p.c μ j * (x j (t - τ) - p.xStar j)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ j : Fin S, ∫ τ : ℝ in Set.Ioi 0,
            Real.exp (-p.rEnv μ * τ) * (p.c μ j * (x j (t - τ) - p.xStar j)) := h_int_sum
      _ = ∑ j : Fin S, p.c μ j *
            ∫ τ : ℝ in Set.Ioi 0, Real.exp (-p.rEnv μ * τ) * (x j (t - τ) - p.xStar j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by ring
  have h_split_j : ∀ (μ : Fin R) (j : Fin S),
      ∫ τ : ℝ in Set.Ioi 0, Real.exp (-p.rEnv μ * τ) * (x j (t - τ) - p.xStar j) =
        (∫ τ : ℝ in Set.Ioi 0, Real.exp (-p.rEnv μ * τ) * x j (t - τ)) -
          p.xStar j / p.rEnv μ := by
    intro μ j
    have h1 := integrableOn_shifted_exp_Ioi (t := t) (hr μ) (hx_cont j) (hx_bdd j)
    have h2 : IntegrableOn (fun τ : ℝ ↦ Real.exp (-p.rEnv μ * τ) * p.xStar j) (Set.Ioi 0) :=
      (integrableOn_exp_neg_mul_Ioi' (hr μ)).mul_const _
    have hsub :
        (fun τ : ℝ ↦ Real.exp (-p.rEnv μ * τ) * (x j (t - τ) - p.xStar j)) =
          (fun τ : ℝ ↦ Real.exp (-p.rEnv μ * τ) * x j (t - τ) -
            Real.exp (-p.rEnv μ * τ) * p.xStar j) := by
      funext τ
      ring
    rw [hsub, integral_sub h1 h2, integral_mul_const, integral_exp_neg_mul_Ioi' (hr μ),
      div_eq_mul_inv]
    ring
  have h_mem_sum :
      ∑ j : Fin S, ∫ τ : ℝ in Set.Ioi 0, effectiveMemoryKernel p i j τ * x j (t - τ) =
        (effectiveGrowthRate p i)⁻¹ *
          ∑ μ : Fin R, ∑ j : Fin S, p.b i μ * p.c μ j *
            ∫ τ : ℝ in Set.Ioi 0, Real.exp (-p.rEnv μ * τ) * x j (t - τ) := by
    have h_inner : ∀ j : Fin S,
        ∫ τ : ℝ in Set.Ioi 0, effectiveMemoryKernel p i j τ * x j (t - τ) =
          (effectiveGrowthRate p i)⁻¹ * ∑ μ : Fin R, p.b i μ * p.c μ j *
            ∫ τ : ℝ in Set.Ioi 0, Real.exp (-p.rEnv μ * τ) * x j (t - τ) := by
      intro j
      have h_int_μ :
          ∫ τ : ℝ in Set.Ioi 0,
            ∑ μ : Fin R, Real.exp (-p.rEnv μ * τ) * p.b i μ * p.c μ j * x j (t - τ) =
            ∑ μ : Fin R, ∫ τ : ℝ in Set.Ioi 0,
              Real.exp (-p.rEnv μ * τ) * p.b i μ * p.c μ j * x j (t - τ) := by
        refine setIntegral_finset_sum_Ioi Finset.univ _ fun μ _ ↦ ?_
        refine IntegrableOn.congr_fun
          ((integrableOn_shifted_exp_Ioi (t := t) (hr μ) (hx_cont j) (hx_bdd j)).const_mul
            (p.b i μ * p.c μ j))
          (fun τ _ ↦ by ring) measurableSet_Ioi
      calc
        ∫ τ : ℝ in Set.Ioi 0, effectiveMemoryKernel p i j τ * x j (t - τ)
          = (effectiveGrowthRate p i)⁻¹ *
              ∫ τ : ℝ in Set.Ioi 0,
                ∑ μ : Fin R, Real.exp (-p.rEnv μ * τ) * p.b i μ * p.c μ j * x j (t - τ) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
            simp only [effectiveMemoryKernel_apply, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun μ _ ↦ by ring
        _ = (effectiveGrowthRate p i)⁻¹ *
              ∑ μ : Fin R, ∫ τ : ℝ in Set.Ioi 0,
                Real.exp (-p.rEnv μ * τ) * p.b i μ * p.c μ j * x j (t - τ) := by
            rw [h_int_μ]
        _ = (effectiveGrowthRate p i)⁻¹ *
              ∑ μ : Fin R, p.b i μ * p.c μ j *
                ∫ τ : ℝ in Set.Ioi 0, Real.exp (-p.rEnv μ * τ) * x j (t - τ) := by
            congr 1
            refine Finset.sum_congr rfl fun μ _ ↦ ?_
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by ring
    simp_rw [h_inner, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  have h_alg :
      effectiveGrowthRate p i * x i t *
        (1 + (effectiveGrowthRate p i)⁻¹ * ∑ j : Fin S, p.a i j * x j t +
          ∑ j : Fin S, ∫ τ : ℝ in Set.Ioi 0, effectiveMemoryKernel p i j τ * x j (t - τ)) =
      x i t * linearEnvGrowthRate p (fun j ↦ x j t) (fun μ ↦ y μ t) i := by
    rw [linearEnvGrowthRate_apply, h_mem_sum]
    simp_rw [hy_rep, h_split_j, Finset.mul_sum, mul_sub]
    simp only [Finset.sum_sub_distrib, effectiveGrowthRate_apply]
    have h_double :
        (∑ μ : Fin R, ∑ j : Fin S, p.b i μ * (p.c μ j * (p.xStar j / p.rEnv μ))) =
          ∑ j : Fin S, ∑ μ : Fin R, p.b i μ * p.c μ j * p.xStar j / p.rEnv μ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
    rw [h_double]
    set R_i := -∑ j : Fin S, ∑ μ : Fin R, p.b i μ * p.c μ j * p.xStar j / p.rEnv μ
    have hR_ne : R_i ≠ 0 := hr_i
    have hR_def :
        -∑ j : Fin S, ∑ μ : Fin R, p.b i μ * p.c μ j * p.xStar j / p.rEnv μ = R_i := rfl
    have h_assoc :
        (∑ μ : Fin R, ∑ j : Fin S, p.b i μ * (p.c μ j *
            ∫ τ : ℝ in Set.Ioi 0, Real.exp (-p.rEnv μ * τ) * x j (t - τ))) =
          ∑ μ : Fin R, ∑ j : Fin S, p.b i μ * p.c μ j *
            ∫ τ : ℝ in Set.Ioi 0, Real.exp (-p.rEnv μ * τ) * x j (t - τ) := by
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h_assoc, sub_eq_add_neg, hR_def]
    simp_rw [mul_add, Finset.mul_sum]
    field_simp [hR_ne]
    ring
  rw [h_alg]
  exact hx_eq i t

/-- For consumer–resource couplings (`b_{iμ} > 0`, `c_{μj} < 0`, `x_j^* > 0`, `r_μ > 0`), the
induced effective growth rate `r_i` is strictly positive and the induced memory kernel
`K^{mem}_{ij}(τ)` is strictly negative (competitive) for all lags `τ ≥ 0`. -/
theorem consumer_resource_competitive_kernel {S R : ℕ} [NeZero S] [NeZero R]
    (p : CoupledCommunityEnv S R)
    (hb : ∀ i μ, 0 < p.b i μ)
    (hc : ∀ μ j, p.c μ j < 0)
    (hx : ∀ j, 0 < p.xStar j)
    (hr : ∀ μ, 0 < p.rEnv μ)
    (i j : Fin S) (τ : ℝ) :
    0 < effectiveGrowthRate p i ∧ effectiveMemoryKernel p i j τ < 0 := by
  have hr_pos : 0 < effectiveGrowthRate p i := by
    rw [effectiveGrowthRate_apply, neg_pos]
    refine Finset.sum_neg (fun k _ ↦ ?_) Finset.univ_nonempty
    refine Finset.sum_neg (fun μ _ ↦ ?_) Finset.univ_nonempty
    refine div_neg_of_neg_of_pos ?_ (hr μ)
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hb i μ) (hc μ k)) (hx k)
  refine ⟨hr_pos, ?_⟩
  rw [effectiveMemoryKernel_apply]
  refine mul_neg_of_pos_of_neg (inv_pos.mpr hr_pos) ?_
  refine Finset.sum_neg (fun μ _ ↦ ?_) Finset.univ_nonempty
  exact mul_neg_of_pos_of_neg
    (mul_pos (Real.exp_pos _) (hb i μ))
    (hc μ j)

/-- In consumer–resource couplings (`c_{μj} < 0`, `x_j^* > 0`, `r_μ > 0`), increasing consumer
uptake rate `b_{iμ}` strictly increases the effective growth rate `effectiveGrowthRate p i`. -/
theorem effectiveGrowthRate_strictMono_uptake {S R : ℕ} [NeZero S]
    (p₁ p₂ : CoupledCommunityEnv S R) (i : Fin S)
    (hc : ∀ μ j, p₁.c μ j < 0) (hx : ∀ j, 0 < p₁.xStar j) (hr : ∀ μ, 0 < p₁.rEnv μ)
    (hc_eq : p₂.c = p₁.c) (hx_eq : p₂.xStar = p₁.xStar) (hr_eq : p₂.rEnv = p₁.rEnv)
    (hb_le : ∀ μ, p₁.b i μ ≤ p₂.b i μ) (hb_lt : ∃ μ₀, p₁.b i μ₀ < p₂.b i μ₀) :
    effectiveGrowthRate p₁ i < effectiveGrowthRate p₂ i := by
  obtain ⟨μ₀, hμ₀⟩ := hb_lt
  obtain ⟨j₀, hj₀⟩ := Finset.univ_nonempty (α := Fin S)
  simp only [effectiveGrowthRate_apply, hc_eq, hx_eq, hr_eq, neg_lt_neg_iff]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, hj₀, ?_⟩
  · refine Finset.sum_le_sum fun μ _ ↦ ?_
    refine div_le_div_of_nonneg_right ?_ (hr μ).le
    have hmul : p₂.b i μ * p₁.c μ j ≤ p₁.b i μ * p₁.c μ j :=
      mul_le_mul_of_nonpos_right (hb_le μ) (hc μ j).le
    exact mul_le_mul_of_nonneg_right hmul (hx j).le
  · refine Finset.sum_lt_sum (fun μ _ ↦ ?_) ⟨μ₀, Finset.mem_univ _, ?_⟩
    · refine div_le_div_of_nonneg_right ?_ (hr μ).le
      have hmul : p₂.b i μ * p₁.c μ j₀ ≤ p₁.b i μ * p₁.c μ j₀ :=
        mul_le_mul_of_nonpos_right (hb_le μ) (hc μ j₀).le
      exact mul_le_mul_of_nonneg_right hmul (hx j₀).le
    · refine div_lt_div_of_pos_right ?_ (hr μ₀)
      have hmul : p₂.b i μ₀ * p₁.c μ₀ j₀ < p₁.b i μ₀ * p₁.c μ₀ j₀ :=
        mul_lt_mul_of_neg_right hμ₀ (hc μ₀ j₀)
      exact mul_lt_mul_of_pos_right hmul (hx j₀)

/-- Concrete non-degenerate `S = 2, R = 2` consumer–resource instance of `CoupledCommunityEnv`
with zero direct interspecific matrix (`a = 0`) and asymmetric uptake/consumption rates. -/
@[expose] def twoSpeciesTwoResourceEnv : CoupledCommunityEnv 2 2 where
  a := fun _ _ ↦ 0
  b := fun i μ ↦ if i = μ then 2 else 1
  c := fun μ j ↦ if μ = j then -2 else -1
  rEnv := fun μ ↦ if μ = 0 then 1 else 2
  xStar := fun _ ↦ 1
  yStar := fun _ ↦ 1

/-- The `S = 2, R = 2` consumer–resource instance `twoSpeciesTwoResourceEnv` jointly satisfies all
hypotheses of `env_variation_of_constants`, `env_elimination_gives_delayed_glv`, and
`consumer_resource_competitive_kernel` around its steady state. -/
theorem twoSpeciesTwoResourceEnv_witness (i j : Fin 2) (τ t : ℝ) :
    let p := twoSpeciesTwoResourceEnv
    let x : Fin 2 → ℝ → ℝ := fun k _ ↦ p.xStar k
    let y : Fin 2 → ℝ → ℝ := fun μ _ ↦ p.yStar μ
    IsLinearEnvSolution p x y ∧
      0 < effectiveGrowthRate p i ∧
      effectiveMemoryKernel p i j τ < 0 ∧
      HasDerivAt (x i)
        (effectiveGrowthRate p i * x i t *
          (1 + (effectiveGrowthRate p i)⁻¹ * ∑ k : Fin 2, p.a i k * x k t +
            ∑ k : Fin 2, ∫ s : ℝ in Set.Ioi 0,
              effectiveMemoryKernel p i k s * x k (t - s))) t := by
  intro p x y
  have hb : ∀ i' μ', 0 < p.b i' μ' := fun i' μ' ↦ by
    dsimp only [p, twoSpeciesTwoResourceEnv]; split_ifs <;> norm_num
  have hc : ∀ μ' j', p.c μ' j' < 0 := fun μ' j' ↦ by
    dsimp only [p, twoSpeciesTwoResourceEnv]; split_ifs <;> norm_num
  have hx : ∀ j', 0 < p.xStar j' := fun _ ↦ one_pos
  have hr : ∀ μ', 0 < p.rEnv μ' := fun μ' ↦ by
    dsimp only [p, twoSpeciesTwoResourceEnv]; split_ifs <;> norm_num
  obtain ⟨hr_i, hk_ij⟩ := consumer_resource_competitive_kernel p hb hc hx hr i j τ
  have hsol : IsLinearEnvSolution p x y := by
    intro μ s
    simpa [x, y] using hasDerivAt_const s (p.yStar μ)
  have hx_eq : ∀ (k : Fin 2) (s : ℝ),
      HasDerivAt (x k) (x k s * linearEnvGrowthRate p (fun m ↦ x m s) (fun μ ↦ y μ s) k) s := by
    intro k s
    simpa [x, y, linearEnvGrowthRate_apply, p, twoSpeciesTwoResourceEnv] using
      hasDerivAt_const s (p.xStar k)
  have hx_cont : ∀ k : Fin 2, Continuous (x k) := fun _ ↦ continuous_const
  have hx_bdd : ∀ k : Fin 2, ∃ M : ℝ, ∀ s : ℝ, |x k s| ≤ M :=
    fun k ↦ ⟨|p.xStar k|, fun _ ↦ le_rfl⟩
  have hy_past : ∀ μ : Fin 2,
      Tendsto (fun t₀ : ℝ ↦ Real.exp (p.rEnv μ * t₀) * (y μ t₀ - p.yStar μ))
        atBot (nhds 0) := by
    intro μ
    simp [y]
  exact ⟨hsol, hr_i, hk_ij,
    env_elimination_gives_delayed_glv p hx_eq hsol hr hx_cont hx_bdd hy_past i hr_i.ne' t⟩

/-- Normalized generalized Lotka–Volterra dynamics with distributed delay kernel `K`:
`ẋ_i(t) = x_i(t) [1 - x_i(t) + ∑_j α_{ij} ∫_0^∞ K(τ) x_j(t - τ) dτ]`. -/
def IsDistributedDelayedGLV (S : ℕ) (α : Fin S → Fin S → ℝ)
    (K : ℝ → ℝ) (x : Fin S → ℝ → ℝ) : Prop :=
  ∀ (i : Fin S) (t : ℝ),
    HasDerivAt (x i)
      (x i t * (1 - x i t +
        ∑ j : Fin S, α i j * ∫ τ : ℝ in Set.Ioi 0, K τ * x j (t - τ))) t

lemma isDistributedDelayedGLV_iff (S : ℕ) (α : Fin S → Fin S → ℝ)
    (K : ℝ → ℝ) (x : Fin S → ℝ → ℝ) :
    IsDistributedDelayedGLV S α K x ↔
      ∀ (i : Fin S) (t : ℝ),
        HasDerivAt (x i)
          (x i t * (1 - x i t +
            ∑ j : Fin S, α i j * ∫ τ : ℝ in Set.Ioi 0, K τ * x j (t - τ))) t :=
  Iff.rfl

/-- Normalized generalized Lotka–Volterra dynamics with discrete delay `τ` and zero diagonal
interactions (`α_{ii} = 0`): `ẋ_i(t) = x_i(t) [1 - x_i(t) + ∑_{j ≠ i} α_{ij} x_j(t - τ)]`. -/
def IsDiscreteDelayedGLV (S : ℕ) (α : Fin S → Fin S → ℝ)
    (τ : ℝ) (x : Fin S → ℝ → ℝ) : Prop :=
  ∀ (i : Fin S) (t : ℝ),
    HasDerivAt (x i)
      (x i t * (1 - x i t + ∑ j ∈ Finset.univ.erase i, α i j * x j (t - τ))) t

lemma isDiscreteDelayedGLV_iff (S : ℕ) (α : Fin S → Fin S → ℝ)
    (τ : ℝ) (x : Fin S → ℝ → ℝ) :
    IsDiscreteDelayedGLV S α τ x ↔
      ∀ (i : Fin S) (t : ℝ),
        HasDerivAt (x i)
          (x i t * (1 - x i t + ∑ j ∈ Finset.univ.erase i, α i j * x j (t - τ))) t :=
  Iff.rfl

/-- Low-heterogeneity dynamical mean-field dynamics for discrete delay `τ`:
`∂_t x(z, t) = x(z, t) [1 - x(z, t) + (μ + σ z) ⟨x(t - τ)⟩]`, where `⟨·⟩` is expectation
with respect to the standard Gaussian measure `gaussianReal 0 1`. -/
def IsLowHetDiscreteDMFT (μ σ τ : ℝ) (x : ℝ → ℝ → ℝ) : Prop :=
  ∀ (z t : ℝ),
    HasDerivAt (fun s : ℝ ↦ x z s)
      (x z t * (1 - x z t +
        (μ + σ * z) * ∫ w : ℝ, x w (t - τ) ∂(gaussianReal 0 1))) t

lemma isLowHetDiscreteDMFT_iff (μ σ τ : ℝ) (x : ℝ → ℝ → ℝ) :
    IsLowHetDiscreteDMFT μ σ τ x ↔
      ∀ (z t : ℝ),
        HasDerivAt (fun s : ℝ ↦ x z s)
          (x z t * (1 - x z t +
            (μ + σ * z) * ∫ w : ℝ, x w (t - τ) ∂(gaussianReal 0 1))) t :=
  Iff.rfl

/-- Quenched equilibrium abundance profile `x^*(z) = max(0, 1 + (μ + σ z) m^*)` in the
low-heterogeneity discrete-delay DMFT without delayed intraspecific interactions. -/
@[expose] def quenchedEquilibrium (μ σ mStar z : ℝ) : ℝ :=
  max 0 (1 + (μ + σ * z) * mStar)

@[simp]
lemma quenchedEquilibrium_apply (μ σ mStar z : ℝ) :
    quenchedEquilibrium μ σ mStar z = max 0 (1 + (μ + σ * z) * mStar) :=
  rfl

/-- Quenched equilibrium abundance profile `x^*_u(z) = max(0, (1 + (μ + σ z) m^*) / (1 - u))`
with delayed intraspecific interaction strength `u`. -/
@[expose] noncomputable def quenchedEquilibriumWithIntra (μ σ u mStar z : ℝ) : ℝ :=
  max 0 ((1 + (μ + σ * z) * mStar) / (1 - u))

@[simp]
lemma quenchedEquilibriumWithIntra_apply (μ σ u mStar z : ℝ) :
    quenchedEquilibriumWithIntra μ σ u mStar z = max 0 ((1 + (μ + σ * z) * mStar) / (1 - u)) :=
  rfl

/-- The quenched equilibrium `x^*(z)` is nonnegative and satisfies the stationary balance
`x^*(z) (1 - x^*(z) + (μ + σ z) m^*) = 0`. -/
lemma quenchedEquilibrium_stationary (μ σ mStar z : ℝ) :
    0 ≤ quenchedEquilibrium μ σ mStar z ∧
      quenchedEquilibrium μ σ mStar z *
        (1 - quenchedEquilibrium μ σ mStar z + (μ + σ * z) * mStar) = 0 := by
  simp only [quenchedEquilibrium_apply, le_max_iff, le_refl, true_or, true_and]
  rcases le_total (1 + (μ + σ * z) * mStar) 0 with h | h
  · simp [max_eq_left h]
  · simp [max_eq_right h]

/-- Whenever `m^*` satisfies the Gaussian self-consistency equation `m^* = ∫ z, x^*(z) Dz`, the
time-independent profile `(z, t) ↦ quenchedEquilibrium μ σ mStar z` is a stationary solution of
`IsLowHetDiscreteDMFT μ σ τ` for every delay `τ`. -/
theorem quenchedEquilibrium_isLowHetDiscreteDMFT {μ σ τ mStar : ℝ}
    (hmStar : mStar = ∫ w : ℝ, quenchedEquilibrium μ σ mStar w ∂(gaussianReal 0 1)) :
    IsLowHetDiscreteDMFT μ σ τ (fun z _ ↦ quenchedEquilibrium μ σ mStar z) := by
  intro z t
  rw [← hmStar, (quenchedEquilibrium_stationary μ σ mStar z).2]
  exact hasDerivAt_const t (quenchedEquilibrium μ σ mStar z)

end Papers.arxiv_2503_21551
