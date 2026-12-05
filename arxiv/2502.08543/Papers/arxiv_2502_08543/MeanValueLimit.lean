module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saori Morimoto, Makoto Katori, Hiraku
   Nishimori, "Interacting Particle Systems Modeling Self-Propelled Motions", arXiv:2502.08543
   (v1), https://arxiv.org/abs/2502.08543v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Mean-Value Motion, Diffusion Scaling Limit, and 1D Dynamical System

This module formalizes the mean-value continuum scaling limit and derivation of the
one-dimensional discrete dynamical system in Morimoto, Katori, and Nishimori
(`arXiv:2502.08543v1`), proved under standard Lean axioms:

1. **1D Standard Brownian Motion Transition Probability Density**:
   `bmTransitionDensity`, defined directly via `ProbabilityTheory.gaussianPDFReal`, together with
   its explicit closed form, positivity, spatial symmetry, unit total integral, and spatial
   derivative formulas.
2. **Sublimation Functions**:
   The exponential survival kernel `expSublimation` and the one-step survival kernel
   `oneStepSublimation`.
3. **Mean-Value Velocity and Diffusion Scaling Limit**:
   `meanValueVel`, `markovChainVel`, the symmetric interval-integral derivative limit
   `tendsto_symmetric_intervalIntegral_div_sq`, and the convergence theorem `tendsto_meanValueVel`
   as `Lₓ → 0⁺` with `N * β * Lₓ^2 / μ → α * ℓ`.
4. **1D Discrete Dynamical System**:
   `velUpdateMap` and the specialization theorem `markovChainVel_oneStepSublimation` showing that
   under one-step sublimation the Markov-chain velocity reduces to the autonomous nonlinear map
   `v ↦ (α * ℓ / (4 * √π * D^(3/2))) * v * exp(-v^2 / (4 * D))`.
-/

@[expose] public section

namespace Papers.arxiv_2502_08543

open Filter MeasureTheory Set Topology
open scoped Interval NNReal

/-! ## 1. 1D Standard Brownian Motion Transition Probability Density -/

/-- Transition probability density `p(t, y | x)` of one-dimensional standard Brownian motion from
initial position `x` to target position `y` over time `t > 0`, defined via
`ProbabilityTheory.gaussianPDFReal` with mean `x` and variance `t`, and extended by `0` for
`t ≤ 0`. -/
noncomputable def bmTransitionDensity (t y x : ℝ) : ℝ :=
  if ht : 0 < t then ProbabilityTheory.gaussianPDFReal x ⟨t, ht.le⟩ y else 0

@[simp]
theorem bmTransitionDensity_of_nonpos {t : ℝ} (ht : t ≤ 0) (y x : ℝ) :
    bmTransitionDensity t y x = 0 :=
  dite_eq_right (not_lt.mpr ht)

/-- Explicit Gaussian formula for the 1D standard Brownian motion transition probability density
for `t > 0`. -/
theorem bmTransitionDensity_eq {t : ℝ} (ht : 0 < t) (y x : ℝ) :
    bmTransitionDensity t y x =
      (1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-(y - x) ^ 2 / (2 * t)) := by
  rw [bmTransitionDensity, dite_eq_left ht, ProbabilityTheory.gaussianPDFReal_def x ⟨t, ht.le⟩,
    one_div]
  rfl

/-- Strict positivity of the 1D standard Brownian motion transition density for `t > 0`. -/
theorem bmTransitionDensity_pos {t : ℝ} (ht : 0 < t) (y x : ℝ) :
    0 < bmTransitionDensity t y x := by
  rw [bmTransitionDensity, dite_eq_left ht]
  exact ProbabilityTheory.gaussianPDFReal_pos x ⟨t, ht.le⟩ y (NNReal.coe_ne_zero.mp ht.ne')

/-- Nonnegativity of the 1D standard Brownian motion transition density for all `t, y, x`. -/
theorem bmTransitionDensity_nonneg (t y x : ℝ) : 0 ≤ bmTransitionDensity t y x := by
  by_cases ht : 0 < t
  · exact (bmTransitionDensity_pos ht y x).le
  · rw [bmTransitionDensity_of_nonpos (not_lt.mp ht) y x]

/-- Spatial symmetry `p(t, y | x) = p(t, x | y)` of the 1D standard Brownian motion transition
density. -/
theorem bmTransitionDensity_symm (t y x : ℝ) :
    bmTransitionDensity t y x = bmTransitionDensity t x y := by
  by_cases ht : 0 < t
  · rw [bmTransitionDensity_eq ht y x, bmTransitionDensity_eq ht x y]
    congr 2
    ring
  · rw [bmTransitionDensity_of_nonpos (not_lt.mp ht) y x,
      bmTransitionDensity_of_nonpos (not_lt.mp ht) x y]

/-- Normalization of the 1D standard Brownian motion transition density: for every `t > 0` and
`x ∈ ℝ`, `∫ y, p(t, y | x) dy = 1`. -/
theorem integral_bmTransitionDensity {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y : ℝ, bmTransitionDensity t y x) = 1 := by
  simp only [bmTransitionDensity, dite_eq_left ht]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one x (NNReal.coe_ne_zero.mp ht.ne')

private lemma bmTransitionDensity_eq_gaussianPDFReal {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (fun y ↦ bmTransitionDensity t y x) = ProbabilityTheory.gaussianPDFReal x ⟨t, ht.le⟩ := by
  funext y
  exact dite_eq_left ht

/-- Differentiability of `y ↦ p(t, y | x)` for `t > 0` with derivative
`-(y - x) / t * p(t, y | x)`. -/
theorem hasDerivAt_bmTransitionDensity {t : ℝ} (ht : 0 < t) (y x : ℝ) :
    HasDerivAt (fun z ↦ bmTransitionDensity t z x)
      (-(y - x) / t * bmTransitionDensity t y x) y := by
  rw [bmTransitionDensity_eq_gaussianPDFReal ht x]
  have h := TauCeti.Probability.hasDerivAt_gaussianPDFReal x ⟨t, ht.le⟩ y
  rw [bmTransitionDensity, dite_eq_left ht]
  exact h

/-- Spatial derivative `∂_y p(t, y | x) = -(y - x) / t * p(t, y | x)` for `t > 0`. -/
theorem deriv_bmTransitionDensity {t : ℝ} (ht : 0 < t) (y x : ℝ) :
    deriv (fun z ↦ bmTransitionDensity t z x) y =
      -(y - x) / t * bmTransitionDensity t y x :=
  (hasDerivAt_bmTransitionDensity ht y x).deriv

/-- Continuity of `y ↦ p(t, y | x)` for `t > 0`. -/
theorem continuous_bmTransitionDensity {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Continuous (fun y ↦ bmTransitionDensity t y x) :=
  Differentiable.continuous fun y ↦ (hasDerivAt_bmTransitionDensity ht y x).differentiableAt

/-- Continuity of the spatial derivative `y ↦ ∂_y p(t, y | x)` for `t > 0`. -/
theorem continuous_deriv_bmTransitionDensity {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Continuous (fun y ↦ deriv (fun z ↦ bmTransitionDensity t z x) y) := by
  have hfun :
      (fun y ↦ deriv (fun z ↦ bmTransitionDensity t z x) y) =
        fun y ↦ -(y - x) / t * bmTransitionDensity t y x := by
    funext y
    exact deriv_bmTransitionDensity ht y x
  rw [hfun]
  exact (((continuous_id.sub continuous_const).neg).div_const t).mul
    (continuous_bmTransitionDensity ht x)

/-- Exact spatial derivative at diffusion variance `t = 2 * D` for `D > 0`:
`∂_y p(2D, y | x) = -(y - x) / (4 * √π * D^(3/2)) * exp(-(y - x)^2 / (4D))`. -/
theorem deriv_bmTransitionDensity_two_mul {D : ℝ} (hD : 0 < D) (y x : ℝ) :
    deriv (fun z ↦ bmTransitionDensity (2 * D) z x) y =
      -(y - x) / (4 * Real.sqrt Real.pi * D ^ (3 / 2 : ℝ)) *
        Real.exp (-(y - x) ^ 2 / (4 * D)) := by
  have h2D : 0 < 2 * D := by positivity
  rw [deriv_bmTransitionDensity h2D, bmTransitionDensity_eq h2D]
  have hexp : -(y - x) ^ 2 / (2 * (2 * D)) = -(y - x) ^ 2 / (4 * D) := by ring
  have hsqrt : Real.sqrt (2 * Real.pi * (2 * D)) = 2 * Real.sqrt Real.pi * Real.sqrt D := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc
      Real.sqrt (2 * Real.pi * (2 * D))
          = Real.sqrt (4 * (Real.pi * D)) := by ring_nf
      _ = Real.sqrt 4 * Real.sqrt (Real.pi * D) := Real.sqrt_mul (by norm_num) _
      _ = 2 * (Real.sqrt Real.pi * Real.sqrt D) := by
          rw [h4, Real.sqrt_mul Real.pi_nonneg]
      _ = 2 * Real.sqrt Real.pi * Real.sqrt D := by ring
  have hrpow : D ^ (3 / 2 : ℝ) = D * Real.sqrt D := by
    have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add hD, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hexp, hsqrt, hrpow]
  ring

/-! ## 2. Sublimation Functions -/

/-- Exponential sublimation (survival) function `G(u) = exp(-κ * u)` modeling memory decay at
rate `κ`. -/
noncomputable def expSublimation (κ u : ℝ) : ℝ :=
  Real.exp (-κ * u)

theorem expSublimation_def (κ u : ℝ) : expSublimation κ u = Real.exp (-κ * u) := rfl

theorem expSublimation_pos (κ u : ℝ) : 0 < expSublimation κ u :=
  Real.exp_pos _

/-- One-step sublimation (survival) function `G(u) = 1` if `u = 1` and `0` otherwise, where
released Brownian particles survive for a single discrete time step before sublimating. -/
def oneStepSublimation (u : ℕ) : ℝ :=
  if u = 1 then 1 else 0

@[simp]
theorem oneStepSublimation_one : oneStepSublimation 1 = 1 := rfl

@[simp]
theorem oneStepSublimation_of_ne_one {u : ℕ} (hu : u ≠ 1) : oneStepSublimation u = 0 :=
  ite_eq_right hu

/-! ## 3. Mean-Value Velocity and Diffusion Scaling Limit -/

/-- Mean-value velocity `⟨v(t + 1)⟩` of the camphor disk of half-width `Lₓ` at discrete step `t`,
expressed as a weighted sum over past emission times `s ∈ {0, …, t - 1}` of the difference of
transition probability masses on `[x(t), x(t) + Lₓ)` and `[x(t) - Lₓ, x(t))`. -/
noncomputable def meanValueVel
    (N : ℕ) (β μ D Lₓ : ℝ) (G : ℕ → ℝ) (x : ℕ → ℝ) (t : ℕ) : ℝ :=
  -(N : ℝ) * (β / μ) *
    ∑ s ∈ Finset.range t, G (t - s) *
      ((∫ y in (x t)..(x t + Lₓ), bmTransitionDensity (2 * D * (t - s)) y (x s)) -
       (∫ y in (x t - Lₓ)..(x t), bmTransitionDensity (2 * D * (t - s)) y (x s)))

/-- Continuum Markov-chain velocity update obtained in the scaling limit `N → ∞`, `Lₓ → 0⁺`
with `N * β * Lₓ^2 / μ → α * ℓ`. -/
noncomputable def markovChainVel
    (α ℓ D : ℝ) (G : ℕ → ℝ) (x : ℕ → ℝ) (t : ℕ) : ℝ :=
  -(α * ℓ) *
    ∑ s ∈ Finset.Ico 1 t, G (t - s) *
      deriv (fun y ↦ bmTransitionDensity (2 * D * (t - s)) y (x s)) (x t)

private lemma symmetric_intervalIntegral_eq_sub
    {f : ℝ → ℝ} (hf : Continuous f) (x₀ L : ℝ) :
    (∫ y in x₀..(x₀ + L), f y) - (∫ y in (x₀ - L)..x₀, f y) =
      ∫ u in (0 : ℝ)..L, (f (x₀ + u) - f (x₀ - u)) := by
  have h1 : (∫ u in (0 : ℝ)..L, f (x₀ + u)) = ∫ y in x₀..(x₀ + L), f y := by
    simpa only [add_zero] using intervalIntegral.integral_comp_add_left f x₀ (a := 0) (b := L)
  have h2 : (∫ u in (0 : ℝ)..L, f (x₀ - u)) = ∫ y in (x₀ - L)..x₀, f y := by
    simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left f x₀ (a := 0) (b := L)
  have hi1 : IntervalIntegrable (fun u ↦ f (x₀ + u)) volume 0 L :=
    (hf.comp (continuous_const.add continuous_id)).intervalIntegrable 0 L
  have hi2 : IntervalIntegrable (fun u ↦ f (x₀ - u)) volume 0 L :=
    (hf.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 L
  rw [← h1, ← h2, intervalIntegral.integral_sub hi1 hi2]

/-- Symmetric interval-integral derivative limit: for any everywhere differentiable function
`f : ℝ → ℝ` with continuous derivative `f'`,
`((∫ y in x₀..(x₀ + L), f y) - (∫ y in (x₀ - L)..x₀, f y)) / L^2 → f' x₀` as `L → 0⁺`. -/
theorem tendsto_symmetric_intervalIntegral_div_sq {f f' : ℝ → ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : Continuous f') (x₀ : ℝ) :
    Tendsto
      (fun L ↦ ((∫ y in x₀..(x₀ + L), f y) - (∫ y in (x₀ - L)..x₀, f y)) / L ^ 2)
      (𝓝[>] 0) (𝓝 (f' x₀)) := by
  have hcont_f : Continuous f := Differentiable.continuous fun y ↦ (hf y).differentiableAt
  let g : ℝ → ℝ := fun u ↦ f (x₀ + u) - f (x₀ - u)
  let g' : ℝ → ℝ := fun u ↦ f' (x₀ + u) + f' (x₀ - u)
  have hg_deriv : ∀ u, HasDerivAt g (g' u) u := by
    intro u
    have hd1 : HasDerivAt (fun s ↦ f (x₀ + s)) (f' (x₀ + u)) u := by
      convert (hf (x₀ + u)).comp u ((hasDerivAt_id u).const_add x₀) using 1
      · ext s
        simp only [Function.comp_apply]
      · ring
    have hd2 : HasDerivAt (fun s ↦ f (x₀ - s)) (-f' (x₀ - u)) u := by
      convert (hf (x₀ - u)).comp u ((hasDerivAt_id u).const_sub x₀) using 1
      · ext s
        simp only [Function.comp_apply]
      · ring
    convert hd1.sub hd2 using 1
    ring
  have hg'_cont : Continuous g' :=
    (hf'.comp (continuous_const.add continuous_id)).add
      (hf'.comp (continuous_const.sub continuous_id))
  have hg'_zero : g' 0 = 2 * f' x₀ := by
    simp only [g', add_zero, sub_zero, two_mul]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg'_cont.continuousAt ε hε
  refine ⟨δ, hδ_pos, ?_⟩
  intro L hL_pos hL_dist
  have hL : 0 < L := hL_pos
  have hL_lt : L < δ := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hL] using hL_dist
  let h : ℝ → ℝ := fun u ↦ g u - 2 * f' x₀ * u
  have hh_zero : h 0 = 0 := by
    simp only [h, g, add_zero, sub_zero, sub_self, mul_zero]
  have hh_deriv : ∀ u, HasDerivAt h (g' u - 2 * f' x₀) u := by
    intro u
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * f' x₀ * s) (2 * f' x₀) u := by
      convert (hasDerivAt_id u).const_mul (2 * f' x₀) using 1
      · ext s
        simp only [id_eq]
      · ring
    exact (hg_deriv u).sub hlin
  have hh_cont : Continuous h :=
    Differentiable.continuous fun u ↦ (hh_deriv u).differentiableAt
  have hh_bound : ∀ u ∈ Icc (0 : ℝ) L, |h u| ≤ ε * u := by
    intro u hu
    have hbound_deriv : ∀ s ∈ Icc (0 : ℝ) u, ‖g' s - 2 * f' x₀‖ ≤ ε := by
      intro s hs
      have hs_dist : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact lt_of_le_of_lt (hs.2.trans hu.2) hL_lt
      have hds := hδ hs_dist
      rw [Real.dist_eq, hg'_zero] at hds
      exact hds.le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hh_deriv s).hasDerivWithinAt) hbound_deriv (convex_Icc (0 : ℝ) u)
      (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1)
    rw [hh_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hu.1] at hmvt
    exact hmvt
  have hint_lin : (∫ u in (0 : ℝ)..L, h u) = (∫ u in (0 : ℝ)..L, g u) - f' x₀ * L ^ 2 := by
    have hig : IntervalIntegrable g volume 0 L :=
      ((hcont_f.comp (continuous_const.add continuous_id)).sub
        (hcont_f.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 L
    have hilin : IntervalIntegrable (fun u ↦ 2 * f' x₀ * u) volume 0 L :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 L
    have hid_int : (∫ u in (0 : ℝ)..L, 2 * f' x₀ * u) = f' x₀ * L ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    rw [intervalIntegral.integral_sub hig hilin, hid_int]
  have habs_int : |∫ u in (0 : ℝ)..L, h u| ≤ ε * (L ^ 2 / 2) := by
    calc
      |∫ u in (0 : ℝ)..L, h u|
          ≤ ∫ u in (0 : ℝ)..L, |h u| := intervalIntegral.abs_integral_le_integral_abs hL.le
      _ ≤ ∫ u in (0 : ℝ)..L, ε * u :=
          intervalIntegral.integral_mono_on hL.le (hh_cont.abs.intervalIntegrable 0 L)
            ((continuous_const.mul continuous_id).intervalIntegrable 0 L) hh_bound
      _ = ε * (L ^ 2 / 2) := by
          rw [intervalIntegral.integral_const_mul, integral_id]
          ring
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL
  rw [Real.dist_eq, symmetric_intervalIntegral_eq_sub hcont_f x₀ L]
  have hdiv : ((∫ u in (0 : ℝ)..L, g u) - f' x₀ * L ^ 2) / L ^ 2 =
      (∫ u in (0 : ℝ)..L, g u) / L ^ 2 - f' x₀ := by
    field_simp [hL2_pos.ne']
  rw [← hdiv, ← hint_lin, abs_div, abs_of_pos hL2_pos]
  calc
    |∫ u in (0 : ℝ)..L, h u| / L ^ 2
        ≤ (ε * (L ^ 2 / 2)) / L ^ 2 := div_le_div_of_nonneg_right habs_int hL2_pos.le
    _ = ε / 2 := by field_simp [hL2_pos.ne']
    _ < ε := half_lt_self hε

private lemma sum_range_eq_sum_Ico_of_zero {t : ℕ} (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    ∑ s ∈ Finset.range t, f s = ∑ s ∈ Finset.Ico 1 t, f s := by
  cases t with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_eq_add_Ico f (Nat.succ_pos m), hf0, zero_add]

private lemma tendsto_finset_sum_real {ι : Type*}
    (S : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ S, f i k) atTop (𝓝 (∑ i ∈ S, a i)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert j S' hj ih =>
    have h1 := hf j (Finset.mem_insert_self j S')
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert hj] using h1.add h2

/-- Diffusion scaling limit of the mean-value velocity: as `L k → 0⁺` with
`N k * (β k * (L k)^2 / μ k) → α * ℓ`, `meanValueVel (N k) (β k) (μ k) D (L k) G x t`
converges to `markovChainVel α ℓ D G x t` (provided `G t = 0`, so the initial `s = 0` term
vanishes). -/
theorem tendsto_meanValueVel
    {N : ℕ → ℕ} {β μ L : ℕ → ℝ} {α ℓ D : ℝ} {G : ℕ → ℝ} {x : ℕ → ℝ} {t : ℕ}
    (hD : 0 < D) (hG : G t = 0)
    (hL : Tendsto L atTop (𝓝[>] 0))
    (hscale : Tendsto (fun k ↦ (N k : ℝ) * (β k * (L k) ^ 2 / μ k)) atTop (𝓝 (α * ℓ))) :
    Tendsto (fun k ↦ meanValueVel (N k) (β k) (μ k) D (L k) G x t) atTop
      (𝓝 (markovChainVel α ℓ D G x t)) := by
  have hterm :
      ∀ s ∈ Finset.Ico 1 t,
        Tendsto
          (fun k ↦
            G (t - s) *
              (((∫ y in (x t)..(x t + L k),
                    bmTransitionDensity (2 * D * ((t : ℝ) - s)) y (x s)) -
                (∫ y in (x t - L k)..(x t),
                    bmTransitionDensity (2 * D * ((t : ℝ) - s)) y (x s))) /
               (L k) ^ 2))
          atTop
          (𝓝 (G (t - s) *
            deriv (fun y ↦ bmTransitionDensity (2 * D * ((t : ℝ) - s)) y (x s)) (x t))) := by
    intro s hs
    have hst : s < t := (Finset.mem_Ico.mp hs).2
    have hts_pos : (0 : ℝ) < (t : ℝ) - s := sub_pos.mpr (Nat.cast_lt.mpr hst)
    have hvar : 0 < 2 * D * ((t : ℝ) - s) := by positivity
    let f' : ℝ → ℝ := fun y ↦
      -(y - x s) / (2 * D * ((t : ℝ) - s)) *
        bmTransitionDensity (2 * D * ((t : ℝ) - s)) y (x s)
    have hf'_cont : Continuous f' :=
      (((continuous_id.sub continuous_const).neg).div_const _).mul
        (continuous_bmTransitionDensity hvar (x s))
    have hlim := tendsto_symmetric_intervalIntegral_div_sq
      (fun y ↦ hasDerivAt_bmTransitionDensity hvar y (x s)) hf'_cont (x t)
    have hlim' :
        Tendsto
          (fun k ↦
            ((∫ y in (x t)..(x t + L k),
                  bmTransitionDensity (2 * D * ((t : ℝ) - s)) y (x s)) -
              (∫ y in (x t - L k)..(x t),
                  bmTransitionDensity (2 * D * ((t : ℝ) - s)) y (x s))) /
             (L k) ^ 2)
          atTop
          (𝓝 (deriv (fun y ↦ bmTransitionDensity (2 * D * ((t : ℝ) - s)) y (x s)) (x t))) := by
      rw [deriv_bmTransitionDensity hvar (x t) (x s)]
      exact hlim.comp hL
    exact hlim'.const_mul (G (t - s))
  have hsum := tendsto_finset_sum_real (Finset.Ico 1 t) hterm
  have hprod := hscale.neg.mul hsum
  have hev : ∀ᶠ k in atTop, 0 < L k := hL (self_mem_nhdsWithin)
  refine hprod.congr' (hev.mono fun k hkL ↦ ?_)
  have hLk2 : (L k) ^ 2 ≠ 0 := (sq_pos_of_pos hkL).ne'
  simp only [meanValueVel]
  rw [sum_range_eq_sum_Ico_of_zero _ (by simp only [Nat.sub_zero, hG, zero_mul])]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  field_simp [hLk2]

/-! ## 4. Derivation of the 1D Discrete Dynamical System -/

/-- Autonomous one-dimensional velocity update map
`v ↦ (α * ℓ / (4 * √π * D^(3/2))) * v * exp(-v^2 / (4D))` arising from one-step sublimation. -/
noncomputable def velUpdateMap (α ℓ D v : ℝ) : ℝ :=
  (α * ℓ) / (4 * Real.sqrt Real.pi * D ^ (3 / 2 : ℝ)) * v * Real.exp (-v ^ 2 / (4 * D))

theorem velUpdateMap_def (α ℓ D v : ℝ) :
    velUpdateMap α ℓ D v =
      (α * ℓ) / (4 * Real.sqrt Real.pi * D ^ (3 / 2 : ℝ)) * v * Real.exp (-v ^ 2 / (4 * D)) :=
  rfl

/-- Under the one-step sublimation function `oneStepSublimation`, the Markov-chain velocity update
at any step `t ≥ 2` reduces to `velUpdateMap α ℓ D (x t - x (t - 1))`. -/
theorem markovChainVel_oneStepSublimation
    {α ℓ D : ℝ} (hD : 0 < D) (x : ℕ → ℝ) {t : ℕ} (ht : 2 ≤ t) :
    markovChainVel α ℓ D oneStepSublimation x t = velUpdateMap α ℓ D (x t - x (t - 1)) := by
  simp only [markovChainVel]
  have hmem : t - 1 ∈ Finset.Ico 1 t := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  rw [Finset.sum_eq_single (t - 1)]
  · have hsub : t - (t - 1) = 1 := by omega
    have hcast : (t : ℝ) - ((t - 1 : ℕ) : ℝ) = 1 := by
      rw [← Nat.cast_sub (by omega : t - 1 ≤ t), hsub, Nat.cast_one]
    rw [hsub, oneStepSublimation_one, one_mul, hcast, mul_one,
      deriv_bmTransitionDensity_two_mul hD, velUpdateMap]
    ring
  · intro s hs hne
    have hst : s < t := (Finset.mem_Ico.mp hs).2
    have hsub_ne : t - s ≠ 1 := by omega
    rw [oneStepSublimation_of_ne_one hsub_ne, zero_mul]
  · intro hnotmem
    exact False.elim (hnotmem hmem)

/-- Iterative velocity equation `v(n + 2) = velUpdateMap α ℓ D (v(n + 1))` for `1 ≤ n` when
positions evolve via `x(n + 1) = x(n) + v(n + 1)` and velocities follow
`v(t + 1) = markovChainVel α ℓ D oneStepSublimation x t`. -/
theorem markovChainVel_oneStepSublimation_iter
    {α ℓ D : ℝ} (hD : 0 < D) {x v : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hx : x (n + 1) = x n + v (n + 1))
    (hv : v (n + 2) = markovChainVel α ℓ D oneStepSublimation x (n + 1)) :
    v (n + 2) = velUpdateMap α ℓ D (v (n + 1)) := by
  rw [hv, markovChainVel_oneStepSublimation hD x (by omega)]
  have hsub : n + 1 - 1 = n := by omega
  have hdiff : x (n + 1) - x n = v (n + 1) := by linarith
  rw [hsub, hdiff]

end Papers.arxiv_2502_08543
