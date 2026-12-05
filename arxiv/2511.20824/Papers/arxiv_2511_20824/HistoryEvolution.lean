module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nour G. Al Hassanieh, Alex H. Barnett,
   Leslie Greengard, "Truncated kernel windowed Fourier projection: a fast algorithm for the 3D
   free-space wave equation", arXiv:2511.20824 (v1), https://arxiv.org/abs/2511.20824. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20824.HistoryConvergence

import Mathlib.MeasureTheory.Integral.Prod

/-!
# History Coefficient Evolution ODE, Duhamel Formula, and One-Step Time-Marching

This module formalizes Section 4 (`\label{sec:histcomp}`, equations `(27)`–`(34)` and Lemma 4.1)
of Al Hassanieh, Barnett, and Greengard (`arXiv:2511.20824v1`), establishing the second-order
forced harmonic-oscillator initial value problem for the history Fourier coefficients
$\alpha(k, t)$, its Duhamel integral solution, and the exact $2 \times 2$ one-step evolution
recurrence with creation and annihilation kernels $\Psi$ and $\Psi_A$, proved in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2511_20824.creationKernel`, `Papers.arxiv_2511_20824.annihilationKernel`:
  the creation kernel $\Psi(k, \tau)$ and annihilation kernel $\Psi_A(k, \tau)$ in `(29)`,
  extended continuously to $k = 0$ via `waveSinKernel`.
* `Papers.arxiv_2511_20824.historyOdeForcing`: the local-interval forcing term $F(k, t)$ in
  `(28)` integrating over $[t - \delta, t]$.
* `Papers.arxiv_2511_20824.historyFourierCoeffDeriv`,
  `Papers.arxiv_2511_20824.historyStepForcingSin`,
  `Papers.arxiv_2511_20824.historyStepForcingCos`: the time derivative $\dot{\alpha}(k, t)$ and
  one-step quadrature forcing integrals $h(k, t)$ and $g(k, t)$ in `(32)`.
* `Papers.arxiv_2511_20824.historyFourierCoeff_eq_duhamel`: Duhamel integral formula `(30)`
  $\alpha(k, t) = \int_0^t \frac{\sin(\kappa(t - \tau))}{\kappa} F(k, \tau)\,d\tau$ for any $C^2$
  blending window $\phi$ supported on $[0, \infty)$ with $\phi \equiv 1$ on $[\delta, \infty)$ and
  $\delta \le 2\sqrt{3}$.
* `Papers.arxiv_2511_20824.hasDerivAt_historyFourierCoeff`,
  `Papers.arxiv_2511_20824.hasDerivAt_historyFourierCoeffDeriv`,
  `Papers.arxiv_2511_20824.historyFourierCoeff_ivp`: exact second-order ODE initial value
  problem `(27)` $\ddot{\alpha}(k, t) + \kappa^2 \alpha(k, t) = F(k, t)$,
  $\alpha(k, 0) = \dot{\alpha}(k, 0) = 0$.
* `Papers.arxiv_2511_20824.historyFourierCoeff_evolution`: **Lemma 4.1**
  (`\eqref{eq:alphakEvolution}`, eq. `(31)`), the exact one-step $2 \times 2$ state-transition
  formula for $(\alpha(k, t + \Delta t), \dot{\alpha}(k, t + \Delta t))$ for all
  $k \in \mathbb{R}^3$ (including $k = 0$) and all $t \ge 0, t + \Delta t \ge 0$.
* `Papers.arxiv_2511_20824.trapezoidStepForcingSin`,
  `Papers.arxiv_2511_20824.trapezoidStepForcingCos`: discrete $W$-step quadrature sums
  `(33)`–`(34)` for $h(k, t)$ and $g(k, t)$.
* `Papers.arxiv_2511_20824.kbCreationJump`, `Papers.arxiv_2511_20824.kbCreationJump_le`:
  quantitative $O(b\epsilon / (\delta(1-\epsilon^2)))$ bound on the endpoint derivative jump of
  the Kaiser–Bessel window `kbWindow b δ`.
* `Papers.arxiv_2511_20824.nonvacuous_historyEvolution_witness`: non-vacuous smooth-window
  instantiation verifying the ODE IVP `(27)`, Duhamel formula `(30)`, and one-step evolution
  `(31)` simultaneously at $k = 0$ and $k \ne 0$.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2511_20824

/-! ### Creation and Annihilation Kernels `(29)` -/

/-- The creation kernel $\Psi(k, \tau) = 2\cos(\kappa \tau)\phi'(\tau) +
\frac{\sin(\kappa \tau)}{\kappa}\phi''(\tau)$ (`\eqref{eq:alphakF}`, eq. `(29)`), defined
unconditionally for all $k \in \mathbb{R}^3$ (including $k = 0$, where
$\mathrm{waveSinKernel}\,0\,\tau = \tau$). -/
def creationKernel (φ : ℝ → ℝ) (k : Space3) (τ : ℝ) : ℝ :=
  2 * Real.cos (‖k‖ * τ) * deriv φ τ + waveSinKernel ‖k‖ τ * iteratedDeriv 2 φ τ

/-- Definitional unfolding of `creationKernel`. -/
theorem creationKernel_def (φ : ℝ → ℝ) (k : Space3) (τ : ℝ) :
    creationKernel φ k τ =
      2 * Real.cos (‖k‖ * τ) * deriv φ τ + waveSinKernel ‖k‖ τ * iteratedDeriv 2 φ τ := by
  unfold creationKernel; rfl

/-- Zero-wavenumber limit $\Psi(0, \tau) = 2\phi'(\tau) + \tau\phi''(\tau)$. -/
@[simp]
theorem creationKernel_zero (φ : ℝ → ℝ) (τ : ℝ) :
    creationKernel φ 0 τ = 2 * deriv φ τ + τ * iteratedDeriv 2 φ τ := by
  simp [creationKernel_def]

/-- The annihilation kernel $\Psi_A(k, \tau) = 2\cos(\kappa(\tau + A - \delta))\phi'(\tau) +
\frac{\sin(\kappa(\tau + A - \delta))}{\kappa}\phi''(\tau)$ (`\eqref{eq:alphakF}`, eq. `(29)`),
defined unconditionally for all $k \in \mathbb{R}^3$. -/
def annihilationKernel (φ : ℝ → ℝ) (A δ : ℝ) (k : Space3) (τ : ℝ) : ℝ :=
  2 * Real.cos (‖k‖ * (τ + A - δ)) * deriv φ τ +
    waveSinKernel ‖k‖ (τ + A - δ) * iteratedDeriv 2 φ τ

/-- Definitional unfolding of `annihilationKernel`. -/
theorem annihilationKernel_def (φ : ℝ → ℝ) (A δ : ℝ) (k : Space3) (τ : ℝ) :
    annihilationKernel φ A δ k τ =
      2 * Real.cos (‖k‖ * (τ + A - δ)) * deriv φ τ +
        waveSinKernel ‖k‖ (τ + A - δ) * iteratedDeriv 2 φ τ := by
  unfold annihilationKernel; rfl

/-- Zero-wavenumber limit $\Psi_A(0, \tau) = 2\phi'(\tau) + (\tau + A - \delta)\phi''(\tau)$. -/
@[simp]
theorem annihilationKernel_zero (φ : ℝ → ℝ) (A δ : ℝ) (τ : ℝ) :
    annihilationKernel φ A δ 0 τ = 2 * deriv φ τ + (τ + A - δ) * iteratedDeriv 2 φ τ := by
  simp [annihilationKernel_def]

private lemma deriv_eq_zero_of_const_left {φ : ℝ → ℝ} {c a : ℝ}
    (hφ : ∀ s ≤ a, φ s = c) {τ : ℝ} (hτ : τ < a) :
    deriv φ τ = 0 := by
  have hev : φ =ᶠ[nhds τ] fun _ ↦ c :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Iio a, Iio_mem_nhds hτ, fun _ hs ↦ hφ _ hs.le⟩
  rw [hev.deriv_eq, deriv_const]

private lemma deriv_eq_zero_of_const_right {φ : ℝ → ℝ} {c a : ℝ}
    (hφ : ∀ s ≥ a, φ s = c) {τ : ℝ} (hτ : a < τ) :
    deriv φ τ = 0 := by
  have hev : φ =ᶠ[nhds τ] fun _ ↦ c :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi a, Ioi_mem_nhds hτ, fun _ hs ↦ hφ _ hs.le⟩
  rw [hev.deriv_eq, deriv_const]

private lemma iteratedDeriv_two_eq_zero_of_const_left {φ : ℝ → ℝ} {c a : ℝ}
    (hφ : ∀ s ≤ a, φ s = c) {τ : ℝ} (hτ : τ < a) :
    iteratedDeriv 2 φ τ = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv φ =ᶠ[nhds τ] fun _ ↦ 0 :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Iio a, Iio_mem_nhds hτ, fun _ hs ↦ deriv_eq_zero_of_const_left hφ hs⟩
  rw [hev.deriv_eq, deriv_const]

private lemma iteratedDeriv_two_eq_zero_of_const_right {φ : ℝ → ℝ} {c a : ℝ}
    (hφ : ∀ s ≥ a, φ s = c) {τ : ℝ} (hτ : a < τ) :
    iteratedDeriv 2 φ τ = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv φ =ᶠ[nhds τ] fun _ ↦ 0 :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioi a, Ioi_mem_nhds hτ, fun _ hs ↦ deriv_eq_zero_of_const_right hφ hs⟩
  rw [hev.deriv_eq, deriv_const]

/-- Vanishing of `creationKernel` on $(-\infty, 0)$ when $\phi$ vanishes on $(-\infty, 0]$. -/
theorem creationKernel_eq_zero_of_neg {φ : ℝ → ℝ} (hφ0 : ∀ s ≤ 0, φ s = 0)
    (k : Space3) {τ : ℝ} (hτ : τ < 0) :
    creationKernel φ k τ = 0 := by
  rw [creationKernel_def, deriv_eq_zero_of_const_left hφ0 hτ,
    iteratedDeriv_two_eq_zero_of_const_left hφ0 hτ]
  ring

/-- Vanishing of `creationKernel` on $(\delta, \infty)$ when $\phi \equiv 1$ on
$[\delta, \infty)$. -/
theorem creationKernel_eq_zero_of_gt {φ : ℝ → ℝ} {δ : ℝ} (hφ1 : ∀ s ≥ δ, φ s = 1)
    (k : Space3) {τ : ℝ} (hτ : δ < τ) :
    creationKernel φ k τ = 0 := by
  rw [creationKernel_def, deriv_eq_zero_of_const_right hφ1 hτ,
    iteratedDeriv_two_eq_zero_of_const_right hφ1 hτ]
  ring

/-- Vanishing of `annihilationKernel` on $(-\infty, 0)$ when $\phi$ vanishes on $(-\infty, 0]$. -/
theorem annihilationKernel_eq_zero_of_neg {φ : ℝ → ℝ} (hφ0 : ∀ s ≤ 0, φ s = 0)
    (A δ : ℝ) (k : Space3) {τ : ℝ} (hτ : τ < 0) :
    annihilationKernel φ A δ k τ = 0 := by
  rw [annihilationKernel_def, deriv_eq_zero_of_const_left hφ0 hτ,
    iteratedDeriv_two_eq_zero_of_const_left hφ0 hτ]
  ring

/-- Vanishing of `annihilationKernel` on $(\delta, \infty)$ when $\phi \equiv 1$ on
$[\delta, \infty)$. -/
theorem annihilationKernel_eq_zero_of_gt {φ : ℝ → ℝ} {δ : ℝ} (hφ1 : ∀ s ≥ δ, φ s = 1)
    (A : ℝ) (k : Space3) {τ : ℝ} (hτ : δ < τ) :
    annihilationKernel φ A δ k τ = 0 := by
  rw [annihilationKernel_def, deriv_eq_zero_of_const_right hφ1 hτ,
    iteratedDeriv_two_eq_zero_of_const_right hφ1 hτ]
  ring

/-- Continuity of `creationKernel φ k` for any $C^2$ window $\phi$. -/
theorem continuous_creationKernel {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (k : Space3) :
    Continuous (creationKernel φ k) := by
  unfold creationKernel
  have h1 : Continuous (deriv φ) := by
    rw [← iteratedDeriv_one]
    exact hφ.continuous_iteratedDeriv 1 (by decide)
  have h2 : Continuous (iteratedDeriv 2 φ) :=
    hφ.continuous_iteratedDeriv 2 le_rfl
  fun_prop

/-- Continuity of `annihilationKernel φ A δ k` for any $C^2$ window $\phi$. -/
theorem continuous_annihilationKernel {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (A δ : ℝ) (k : Space3) :
    Continuous (annihilationKernel φ A δ k) := by
  unfold annihilationKernel
  have h1 : Continuous (deriv φ) := by
    rw [← iteratedDeriv_one]
    exact hφ.continuous_iteratedDeriv 1 (by decide)
  have h2 : Continuous (iteratedDeriv 2 φ) :=
    hφ.continuous_iteratedDeriv 2 le_rfl
  fun_prop

/-! ### History ODE Forcing `F(k, t)` `(28)` -/

/-- The history ODE forcing term
$$F(k, t) = \int_{t - \delta}^t \bigl[\Psi(k, t - \tau) S(k, \tau)
  - \Psi_A(k, t - \tau) S(k, \tau - A + \delta)\bigr]\,d\tau$$
(`\eqref{eq:alphakF}`, eq. `(28)`). -/
def historyOdeForcing (φ : ℝ → ℝ) (A δ : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (k : Space3) (t : ℝ) : ℂ :=
  ∫ τ in (t - δ)..t,
    ((creationKernel φ k (t - τ) : ℂ) * sourceSpatialFT M y σ k τ -
      (annihilationKernel φ A δ k (t - τ) : ℂ) * sourceSpatialFT M y σ k (τ - A + δ))

/-- Definitional unfolding of `historyOdeForcing`. -/
theorem historyOdeForcing_def (φ : ℝ → ℝ) (A δ : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (k : Space3) (t : ℝ) :
    historyOdeForcing φ A δ M y σ k t =
      ∫ τ in (t - δ)..t,
        ((creationKernel φ k (t - τ) : ℂ) * sourceSpatialFT M y σ k τ -
          (annihilationKernel φ A δ k (t - τ) : ℂ) * sourceSpatialFT M y σ k (τ - A + δ)) := by
  unfold historyOdeForcing; rfl

/-- Change-of-variables representation $s = t - \tau$ over $[0, \delta]$ for `historyOdeForcing`. -/
theorem historyOdeForcing_eq_integral_zero_to_delta (φ : ℝ → ℝ) (A δ : ℝ) (M : ℕ)
    (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ) (k : Space3) (t : ℝ) :
    historyOdeForcing φ A δ M y σ k t =
      ∫ s in (0 : ℝ)..δ,
        ((creationKernel φ k s : ℂ) * sourceSpatialFT M y σ k (t - s) -
          (annihilationKernel φ A δ k s : ℂ) * sourceSpatialFT M y σ k (t - s - A + δ)) := by
  rw [historyOdeForcing_def]
  let G : ℝ → ℂ := fun s ↦
    (creationKernel φ k s : ℂ) * sourceSpatialFT M y σ k (t - s) -
      (annihilationKernel φ A δ k s : ℂ) * sourceSpatialFT M y σ k (t - s - A + δ)
  have hsub := intervalIntegral.integral_comp_sub_left G t (a := t - δ) (b := t)
  simp only [sub_self, sub_sub_cancel] at hsub
  refine Eq.trans ?_ hsub
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  dsimp only [G]
  rw [sub_sub_cancel]

/-- Causal vanishing $F(k, t) = 0$ for $t \le 0$ when $\delta \ge 0$, $A \ge \delta$, and all
source signatures vanish on $(-\infty, 0]$. -/
theorem historyOdeForcing_eq_zero_of_nonpos_time (φ : ℝ → ℝ) {A δ : ℝ}
    (hδ : 0 ≤ δ) (hδA : δ ≤ A) {M : ℕ} (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ}
    (hσ0 : ∀ j : Fin M, ∀ s ≤ 0, σ j s = 0) (k : Space3) {t : ℝ} (ht : t ≤ 0) :
    historyOdeForcing φ A δ M y σ k t = 0 := by
  rw [historyOdeForcing_def]
  have hcongr : ∫ τ in (t - δ)..t,
        ((creationKernel φ k (t - τ) : ℂ) * sourceSpatialFT M y σ k τ -
          (annihilationKernel φ A δ k (t - τ) : ℂ) * sourceSpatialFT M y σ k (τ - A + δ)) =
      ∫ _ in (t - δ)..t, (0 : ℂ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le (by linarith : t - δ ≤ t)] at hτ
    have hτ_le : τ ≤ 0 := hτ.2.trans ht
    have hτ2_le : τ - A + δ ≤ 0 := by linarith
    simp [sourceSpatialFT_eq_zero_of_nonpos y hσ0 k hτ_le,
      sourceSpatialFT_eq_zero_of_nonpos y hσ0 k hτ2_le]
  rw [hcongr, intervalIntegral.integral_zero]

/-- Continuity of $t \mapsto F(k, t)$ for any $C^2$ window $\phi$ and continuous source
signatures $\sigma_j$. -/
theorem continuous_historyOdeForcing {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (A δ : ℝ) {M : ℕ}
    (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Continuous (σ j))
    (k : Space3) :
    Continuous (historyOdeForcing φ A δ M y σ k) := by
  have hfn : historyOdeForcing φ A δ M y σ k = fun t : ℝ ↦
      ∫ s in (0 : ℝ)..δ,
        ((creationKernel φ k s : ℂ) * sourceSpatialFT M y σ k (t - s) -
          (annihilationKernel φ A δ k s : ℂ) * sourceSpatialFT M y σ k (t - s - A + δ)) :=
    funext (historyOdeForcing_eq_integral_zero_to_delta φ A δ M y σ k)
  rw [hfn]
  have hΨ := Complex.continuous_ofReal.comp (continuous_creationKernel hφ k)
  have hΨA := Complex.continuous_ofReal.comp (continuous_annihilationKernel hφ A δ k)
  have hS := continuous_sourceSpatialFT y hσ k
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      (creationKernel φ k p.2 : ℂ) * sourceSpatialFT M y σ k (p.1 - p.2) -
        (annihilationKernel φ A δ k p.2 : ℂ) *
          sourceSpatialFT M y σ k (p.1 - p.2 - A + δ)) := by
    refine (hΨ.comp continuous_snd).mul (hS.comp (continuous_fst.sub continuous_snd)) |>.sub ?_
    exact (hΨA.comp continuous_snd).mul
      (hS.comp (((continuous_fst.sub continuous_snd).sub continuous_const).add continuous_const))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 δ

/-! ### Antiderivative Identities for Creation and Annihilation Kernels -/

private noncomputable def shiftKernelPrimitive (φ : ℝ → ℝ) (κ r shift s : ℝ) : ℝ :=
  waveSinKernel κ (r - s) *
      (Real.cos (κ * (s + shift)) * φ s + waveSinKernel κ (s + shift) * deriv φ s) +
    Real.cos (κ * (r - s)) * (waveSinKernel κ (s + shift) * φ s)

private lemma hasDerivAt_shiftKernelPrimitive {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (κ r shift s : ℝ) :
    HasDerivAt (shiftKernelPrimitive φ κ r shift)
      (waveSinKernel κ (r - s) *
        (2 * Real.cos (κ * (s + shift)) * deriv φ s +
          waveSinKernel κ (s + shift) * iteratedDeriv 2 φ s)) s := by
  unfold shiftKernelPrimitive
  have hK1 : HasDerivAt (fun x ↦ waveSinKernel κ (r - x)) (-Real.cos (κ * (r - s))) s := by
    have h := (hasDerivAt_waveSinKernel κ (r - s)).comp s ((hasDerivAt_id s).const_sub r)
    exact h.congr_deriv (by ring)
  have hC1 : HasDerivAt (fun x ↦ Real.cos (κ * (r - x)))
      (κ ^ 2 * waveSinKernel κ (r - s)) s := by
    have h := (hasDerivAt_cos_mul_waveSinKernel κ (r - s)).comp s ((hasDerivAt_id s).const_sub r)
    exact h.congr_deriv (by ring)
  have hC2 : HasDerivAt (fun x ↦ Real.cos (κ * (x + shift)))
      (-κ ^ 2 * waveSinKernel κ (s + shift)) s := by
    have h := (hasDerivAt_cos_mul_waveSinKernel κ (s + shift)).comp s
      ((hasDerivAt_id s).add_const shift)
    exact h.congr_deriv (by ring)
  have hK2 : HasDerivAt (fun x ↦ waveSinKernel κ (x + shift)) (Real.cos (κ * (s + shift))) s := by
    have h := (hasDerivAt_waveSinKernel κ (s + shift)).comp s ((hasDerivAt_id s).add_const shift)
    exact h.congr_deriv (by ring)
  have hdφ : HasDerivAt φ (deriv φ s) s :=
    (hφ.differentiable (by decide) s).hasDerivAt
  have hddφ : HasDerivAt (deriv φ) (iteratedDeriv 2 φ s) s := by
    have h1 : HasDerivAt (iteratedDeriv 1 φ) (iteratedDeriv 2 φ s) s := by
      rw [iteratedDeriv_succ (n := 1)]
      exact (hφ.differentiable_iteratedDeriv 1 (by decide) s).hasDerivAt
    rwa [iteratedDeriv_one] at h1
  have h1 := (hC2.mul hdφ).add (hK2.mul hddφ)
  have h2 := hK1.mul h1
  have h3 := hC1.mul (hK2.mul hdφ)
  refine (h2.add h3).congr_deriv ?_
  dsimp only [Pi.add_apply, Pi.mul_apply]
  ring

private lemma shiftKernelPrimitive_zero {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hdφ0 : deriv φ 0 = 0)
    (κ r shift : ℝ) :
    shiftKernelPrimitive φ κ r shift 0 = 0 := by
  simp [shiftKernelPrimitive, hφ0, hdφ0]

private lemma shiftKernelPrimitive_eq_at_end {φ : ℝ → ℝ} {δ : ℝ}
    (hφδ : φ δ = 1) (hdφδ : deriv φ δ = 0) (κ r shift : ℝ) :
    shiftKernelPrimitive φ κ r shift δ = waveSinKernel κ (r + shift) := by
  simp only [shiftKernelPrimitive, hφδ, hdφδ, mul_one, mul_zero, add_zero]
  conv_rhs => rw [show r + shift = (r - δ) + (δ + shift) by ring, waveSinKernel_add]

private lemma shiftKernelPrimitive_self {φ : ℝ → ℝ} (κ r shift : ℝ) :
    shiftKernelPrimitive φ κ r shift r = waveSinKernel κ (r + shift) * φ r := by
  simp [shiftKernelPrimitive]

private lemma deriv_zero_and_end_of_const {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ0 : ∀ s ≤ 0, φ s = 0) {δ : ℝ} (hφ1 : ∀ s ≥ δ, φ s = 1) :
    deriv φ 0 = 0 ∧ deriv φ δ = 0 := by
  have hcont : Continuous (deriv φ) := by
    rw [← iteratedDeriv_one]
    exact hφ.continuous_iteratedDeriv 1 (by decide)
  refine ⟨?_, ?_⟩
  · have hlim : Filter.Tendsto (deriv φ) (nhdsWithin 0 (Set.Iio 0)) (nhds (deriv φ 0)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hzero : Filter.Tendsto (deriv φ) (nhdsWithin 0 (Set.Iio 0)) (nhds 0) :=
      tendsto_const_nhds.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Iio 0, self_mem_nhdsWithin, fun _ hs ↦ (deriv_eq_zero_of_const_left hφ0 hs).symm⟩)
    exact tendsto_nhds_unique hlim hzero
  · have hlim : Filter.Tendsto (deriv φ) (nhdsWithin δ (Set.Ioi δ)) (nhds (deriv φ δ)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hzero : Filter.Tendsto (deriv φ) (nhdsWithin δ (Set.Ioi δ)) (nhds 0) :=
      tendsto_const_nhds.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Ioi δ, self_mem_nhdsWithin, fun _ hs ↦ (deriv_eq_zero_of_const_right hφ1 hs).symm⟩)
    exact tendsto_nhds_unique hlim hzero

private lemma integral_waveSinKernel_mul_creationKernel {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ0 : ∀ s ≤ 0, φ s = 0) {δ : ℝ} (_hδ : 0 < δ) (hφ1 : ∀ s ≥ δ, φ s = 1)
    (k : Space3) {r : ℝ} (_hr : 0 ≤ r) :
    ∫ s in (0 : ℝ)..min δ r, waveSinKernel ‖k‖ (r - s) * creationKernel φ k s =
      waveSinKernel ‖k‖ r * φ r := by
  obtain ⟨hd0, hdδ⟩ := deriv_zero_and_end_of_const hφ hφ0 hφ1
  have hcont_int : Continuous (fun s ↦ waveSinKernel ‖k‖ (r - s) * creationKernel φ k s) :=
    ((continuous_waveSinKernel_right ‖k‖).comp (continuous_const.sub continuous_id)).mul
      (continuous_creationKernel hφ k)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ by
      simpa [creationKernel_def] using hasDerivAt_shiftKernelPrimitive hφ ‖k‖ r 0 s)
    (hcont_int.intervalIntegrable 0 (min δ r))
  rw [hftc, shiftKernelPrimitive_zero (hφ0 0 le_rfl) hd0, sub_zero]
  rcases le_or_gt δ r with hle | hgt
  · rw [min_eq_left hle, shiftKernelPrimitive_eq_at_end (hφ1 δ le_rfl) hdδ, add_zero,
      hφ1 r hle, mul_one]
  · rw [min_eq_right hgt.le, shiftKernelPrimitive_self, add_zero]

private lemma integral_waveSinKernel_mul_annihilationKernel {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ0 : ∀ s ≤ 0, φ s = 0) {δ : ℝ} (_hδ : 0 < δ) (hφ1 : ∀ s ≥ δ, φ s = 1)
    (A : ℝ) (k : Space3) {r : ℝ} (_hr : 0 ≤ r) :
    ∫ s in (0 : ℝ)..min δ r, waveSinKernel ‖k‖ (r - s) * annihilationKernel φ A δ k s =
      waveSinKernel ‖k‖ (r + A - δ) * φ r := by
  obtain ⟨hd0, hdδ⟩ := deriv_zero_and_end_of_const hφ hφ0 hφ1
  have hcont_int : Continuous (fun s ↦ waveSinKernel ‖k‖ (r - s) * annihilationKernel φ A δ k s) :=
    ((continuous_waveSinKernel_right ‖k‖).comp (continuous_const.sub continuous_id)).mul
      (continuous_annihilationKernel hφ A δ k)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ by
      have hd := hasDerivAt_shiftKernelPrimitive hφ ‖k‖ r (A - δ) s
      simpa [annihilationKernel_def, add_sub_assoc] using hd)
    (hcont_int.intervalIntegrable 0 (min δ r))
  rw [hftc, shiftKernelPrimitive_zero (hφ0 0 le_rfl) hd0, sub_zero]
  rcases le_or_gt δ r with hle | hgt
  · rw [min_eq_left hle, shiftKernelPrimitive_eq_at_end (hφ1 δ le_rfl) hdδ,
      show r + (A - δ) = r + A - δ by ring, hφ1 r hle, mul_one]
  · rw [min_eq_right hgt.le, shiftKernelPrimitive_self, show r + (A - δ) = r + A - δ by ring]

/-! ### Duhamel Integral Formula `(30)` -/

/-- **Duhamel Integral Representation (`\eqref{alF}`, eq. `(30)`).**
For any $C^2$ blending window $\phi$ vanishing on $(-\infty, 0]$ with $\phi \equiv 1$ on
$[\delta, \infty)$ ($0 < \delta \le 2\sqrt{3}$, $A = 2\sqrt{3} + \delta$) and continuous causal
source signatures $\sigma_j$, the history Fourier coefficient $\alpha(k, t)$ satisfies
$$\alpha(k, t) = \int_0^t \frac{\sin(\kappa(t - \tau))}{\kappa} F(k, \tau)\,d\tau$$
for all $k \in \mathbb{R}^3$ (including $k = 0$) and all $t \ge 0$. -/
theorem historyFourierCoeff_eq_duhamel {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ0 : ∀ s ≤ 0, φ s = 0) {δ : ℝ} (hδ : 0 < δ) (hδle : δ ≤ 2 * Real.sqrt 3)
    (hφ1 : ∀ s ≥ δ, φ s = 1) (hφsym : ∀ s, φ (δ - s) = 1 - φ s)
    {M : ℕ} (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ}
    (hσ : ∀ j : Fin M, Continuous (σ j)) (hσ0 : ∀ j : Fin M, ∀ s ≤ 0, σ j s = 0)
    (k : Space3) {t : ℝ} (ht : 0 ≤ t) :
    historyFourierCoeff φ (truncationHorizon δ) M y σ k t =
      ∫ τ in (0 : ℝ)..t,
        (waveSinKernel ‖k‖ (t - τ) : ℂ) *
          historyOdeForcing φ (truncationHorizon δ) δ M y σ k τ := by
  set A := truncationHorizon δ
  have hS_cont : Continuous (sourceSpatialFT M y σ k) := continuous_sourceSpatialFT y hσ k
  have hK_cont : Continuous (waveSinKernel ‖k‖) := continuous_waveSinKernel_right ‖k‖
  have hΨ_cont : Continuous (creationKernel φ k) := continuous_creationKernel hφ k
  have hΨA_cont : Continuous (annihilationKernel φ A δ k) :=
    continuous_annihilationKernel hφ A δ k
  let F₁ : ℝ × ℝ → ℂ := fun p ↦
    (waveSinKernel ‖k‖ (t - p.1) : ℂ) *
      ((creationKernel φ k p.2 : ℂ) * sourceSpatialFT M y σ k (p.1 - p.2))
  let F₂ : ℝ × ℝ → ℂ := fun p ↦
    (waveSinKernel ‖k‖ (t - p.1) : ℂ) *
      ((annihilationKernel φ A δ k p.2 : ℂ) * sourceSpatialFT M y σ k (p.1 - p.2 - A + δ))
  have hF₁_cont : Continuous F₁ := by
    dsimp only [F₁]
    refine (Complex.continuous_ofReal.comp
      (hK_cont.comp (continuous_const.sub continuous_fst))).mul ?_
    exact (Complex.continuous_ofReal.comp (hΨ_cont.comp continuous_snd)).mul
      (hS_cont.comp (continuous_fst.sub continuous_snd))
  have hF₂_cont : Continuous F₂ := by
    dsimp only [F₂]
    refine (Complex.continuous_ofReal.comp
      (hK_cont.comp (continuous_const.sub continuous_fst))).mul ?_
    exact (Complex.continuous_ofReal.comp (hΨA_cont.comp continuous_snd)).mul
      (hS_cont.comp (((continuous_fst.sub continuous_snd).sub continuous_const).add
        continuous_const))
  have hδA : δ ≤ A := by simp only [A, truncationHorizon_def]; linarith
  have hF₁_int : IntegrableOn F₁ (Set.Ioc 0 t ×ˢ Set.Ioc 0 δ) (volume.prod volume) := by
    have hIcc : IntegrableOn F₁ (Set.Icc (0, 0) (t, δ)) (volume.prod volume) :=
      hF₁_cont.integrableOn_Icc
    rw [← Set.Icc_prod_Icc] at hIcc
    exact hIcc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hF₂_int : IntegrableOn F₂ (Set.Ioc 0 t ×ˢ Set.Ioc 0 δ) (volume.prod volume) := by
    have hIcc : IntegrableOn F₂ (Set.Icc (0, 0) (t, δ)) (volume.prod volume) :=
      hF₂_cont.integrableOn_Icc
    rw [← Set.Icc_prod_Icc] at hIcc
    exact hIcc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hrhs_eq :
      (∫ τ in (0 : ℝ)..t, (waveSinKernel ‖k‖ (t - τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ) =
      (∫ p in Set.Ioc 0 t ×ˢ Set.Ioc 0 δ, F₁ p ∂(volume.prod volume)) -
        (∫ p in Set.Ioc 0 t ×ˢ Set.Ioc 0 δ, F₂ p ∂(volume.prod volume)) := by
    rw [← MeasureTheory.integral_sub hF₁_int hF₂_int,
      MeasureTheory.setIntegral_prod (fun p ↦ F₁ p - F₂ p) (hF₁_int.sub hF₂_int),
      intervalIntegral.integral_of_le ht]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
    rw [historyOdeForcing_eq_integral_zero_to_delta, intervalIntegral.integral_of_le hδ.le,
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only [F₁, F₂]; ring
  have hpart1 : (∫ p in Set.Ioc 0 t ×ˢ Set.Ioc 0 δ, F₁ p ∂(volume.prod volume)) =
      ∫ u in (0 : ℝ)..t,
        (waveSinKernel ‖k‖ (t - u) : ℂ) * sourceSpatialFT M y σ k u * (φ (t - u) : ℂ) := by
    rw [MeasureTheory.setIntegral_prod F₁ hF₁_int,
      MeasureTheory.integral_integral_swap (by rwa [Measure.prod_restrict])]
    have hinner : ∀ s ∈ Set.Ioc 0 δ,
        (∫ τ in Set.Ioc 0 t, F₁ (τ, s)) =
          (creationKernel φ k s : ℂ) *
            ∫ u in (0 : ℝ)..t - s,
              (waveSinKernel ‖k‖ (t - s - u) : ℂ) * sourceSpatialFT M y σ k u := by
      intro s hs
      have hsub := intervalIntegral.integral_comp_sub_right
        (fun u : ℝ ↦ (waveSinKernel ‖k‖ (t - s - u) : ℂ) * sourceSpatialFT M y σ k u) s
        (a := 0) (b := t)
      simp only [zero_sub, sub_sub_sub_cancel_right] at hsub
      have hzero : ∫ u in (-s)..(0 : ℝ),
          (waveSinKernel ‖k‖ (t - s - u) : ℂ) * sourceSpatialFT M y σ k u = 0 := by
        rw [show ∫ u in (-s)..(0 : ℝ),
              (waveSinKernel ‖k‖ (t - s - u) : ℂ) * sourceSpatialFT M y σ k u =
            ∫ _ in (-s)..(0 : ℝ), (0 : ℂ) from
          intervalIntegral.integral_congr fun u hu ↦ by
            rw [Set.uIcc_of_le (by linarith [hs.1] : -s ≤ 0)] at hu
            simp [sourceSpatialFT_eq_zero_of_nonpos y hσ0 k hu.2],
          intervalIntegral.integral_zero]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := -s) (b := 0) (c := t - s)
        (((Complex.continuous_ofReal.comp
          (hK_cont.comp ((continuous_const (y := t - s)).sub continuous_id))).mul
          hS_cont).intervalIntegrable (-s) 0)
        (((Complex.continuous_ofReal.comp
          (hK_cont.comp ((continuous_const (y := t - s)).sub continuous_id))).mul
          hS_cont).intervalIntegrable 0 (t - s))
      dsimp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply, id_eq] at hsplit
      rw [hzero, zero_add] at hsplit
      rw [← intervalIntegral.integral_of_le ht]
      calc
        ∫ τ in (0 : ℝ)..t, F₁ (τ, s)
            = (creationKernel φ k s : ℂ) *
                ∫ τ in (0 : ℝ)..t,
                  (waveSinKernel ‖k‖ (t - τ) : ℂ) * sourceSpatialFT M y σ k (τ - s) := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun τ _ ↦ ?_
              dsimp only [F₁]; ring
        _ = (creationKernel φ k s : ℂ) *
              ∫ u in (0 : ℝ)..t - s,
                (waveSinKernel ‖k‖ (t - s - u) : ℂ) * sourceSpatialFT M y σ k u := by
              rw [hsub, hsplit]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner]
    let G₁ : ℝ × ℝ → ℂ := fun q ↦
      if q.2 ≤ t - q.1 then
        (creationKernel φ k q.1 : ℂ) *
          ((waveSinKernel ‖k‖ (t - q.1 - q.2) : ℂ) * sourceSpatialFT M y σ k q.2)
      else 0
    have hG₁_eq : ∀ s ∈ Set.Ioc 0 δ,
        ((creationKernel φ k s : ℂ) *
          ∫ u in (0 : ℝ)..t - s,
            (waveSinKernel ‖k‖ (t - s - u) : ℂ) * sourceSpatialFT M y σ k u) =
        ∫ u in Set.Ioc 0 t, G₁ (s, u) := by
      intro s hs
      rcases le_or_gt 0 (t - s) with hts | hts
      · rw [intervalIntegral.integral_of_le hts, ← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_indicator measurableSet_Ioc,
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
        congr 1; ext u
        by_cases hu : u ∈ Set.Ioc 0 t
        · simp only [G₁, Set.indicator_of_mem hu]
          split_ifs with hle
          · simp [Set.mem_Ioc.mpr ⟨hu.1, hle⟩]
          · have hnot : u ∉ Set.Ioc 0 (t - s) := fun h ↦ hle h.2
            simp [hnot]
        · have hnot : u ∉ Set.Ioc 0 (t - s) := fun h ↦ hu ⟨h.1, by linarith [h.2, hs.1]⟩
          simp [hu, hnot]
      · rw [intervalIntegral.integral_of_ge hts.le,
          MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
            (fun u hu ↦ by simp [sourceSpatialFT_eq_zero_of_nonpos y hσ0 k (Set.mem_Ioc.mp hu).2]),
          neg_zero, mul_zero,
          MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero]
        intro u hu
        simp only [G₁, ite_eq_right (by linarith [(Set.mem_Ioc.mp hu).1, hts] : ¬ u ≤ t - s)]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hG₁_eq]
    have hG₁_int : IntegrableOn G₁ (Set.Ioc 0 δ ×ˢ Set.Ioc 0 t) (volume.prod volume) := by
      have hdom : IntegrableOn (fun q : ℝ × ℝ ↦
          (creationKernel φ k q.1 : ℂ) *
            ((waveSinKernel ‖k‖ (t - q.1 - q.2) : ℂ) * sourceSpatialFT M y σ k q.2))
          (Set.Ioc 0 δ ×ˢ Set.Ioc 0 t) (volume.prod volume) := by
        have hc : Continuous (fun q : ℝ × ℝ ↦
            (creationKernel φ k q.1 : ℂ) *
              ((waveSinKernel ‖k‖ (t - q.1 - q.2) : ℂ) * sourceSpatialFT M y σ k q.2)) :=
          (Complex.continuous_ofReal.comp (hΨ_cont.comp continuous_fst)).mul
            ((Complex.continuous_ofReal.comp (hK_cont.comp
              ((continuous_const.sub continuous_fst).sub continuous_snd))).mul
              (hS_cont.comp continuous_snd))
        have hIcc : IntegrableOn (fun q : ℝ × ℝ ↦
            (creationKernel φ k q.1 : ℂ) *
              ((waveSinKernel ‖k‖ (t - q.1 - q.2) : ℂ) * sourceSpatialFT M y σ k q.2))
            (Set.Icc (0, 0) (δ, t)) (volume.prod volume) :=
          hc.integrableOn_Icc
        rw [← Set.Icc_prod_Icc] at hIcc
        exact hIcc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      refine hdom.norm.mono' (hdom.aestronglyMeasurable.indicator
        (measurableSet_le measurable_snd (measurable_const.sub measurable_fst))) ?_
      filter_upwards with q
      dsimp only [G₁]; split_ifs
      · simp
      · simp only [norm_zero, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]; positivity
    rw [MeasureTheory.integral_integral_swap (by rwa [Measure.prod_restrict]),
      intervalIntegral.integral_of_le ht]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hru : 0 ≤ t - u := by linarith [hu.2]
    have hinner_u : (∫ s in Set.Ioc 0 δ, G₁ (s, u)) =
        sourceSpatialFT M y σ k u *
          ((∫ s in (0 : ℝ)..min δ (t - u),
            waveSinKernel ‖k‖ ((t - u) - s) * creationKernel φ k s : ℝ) : ℂ) := by
      have hcoe : ((∫ s in Set.Ioc 0 (min δ (t - u)),
            waveSinKernel ‖k‖ ((t - u) - s) * creationKernel φ k s : ℝ) : ℂ) =
          ∫ s in Set.Ioc 0 (min δ (t - u)),
            ((waveSinKernel ‖k‖ ((t - u) - s) * creationKernel φ k s : ℝ) : ℂ) :=
        (integral_ofReal).symm
      rw [intervalIntegral.integral_of_le (le_min hδ.le hru),
        hcoe, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1; ext s
      by_cases hs1 : s ∈ Set.Ioc 0 δ
      · simp only [G₁, Set.indicator_of_mem hs1]
        split_ifs with hle
        · have hs2 : s ∈ Set.Ioc 0 (min δ (t - u)) := ⟨hs1.1, le_min hs1.2 (by linarith)⟩
          simp only [Set.indicator_of_mem hs2, Complex.ofReal_mul]
          rw [show t - s - u = t - u - s by ring]
          ring
        · have hs2 : s ∉ Set.Ioc 0 (min δ (t - u)) :=
            fun h ↦ hle (by linarith [(le_min_iff.mp h.2).2])
          simp [hs2]
      · have hs2 : s ∉ Set.Ioc 0 (min δ (t - u)) :=
          fun h ↦ hs1 ⟨h.1, (le_min_iff.mp h.2).1⟩
        simp [hs1, hs2]
    rw [hinner_u, integral_waveSinKernel_mul_creationKernel hφ hφ0 hδ hφ1 k hru,
      Complex.ofReal_mul]
    ring
  have hpart2 : (∫ p in Set.Ioc 0 t ×ˢ Set.Ioc 0 δ, F₂ p ∂(volume.prod volume)) =
      ∫ u in (0 : ℝ)..t,
        (waveSinKernel ‖k‖ (t - u) : ℂ) * sourceSpatialFT M y σ k u *
          (φ (t - u - A + δ) : ℂ) := by
    rw [MeasureTheory.setIntegral_prod F₂ hF₂_int,
      MeasureTheory.integral_integral_swap (by rwa [Measure.prod_restrict])]
    have hinner : ∀ s ∈ Set.Ioc 0 δ,
        (∫ τ in Set.Ioc 0 t, F₂ (τ, s)) =
          (annihilationKernel φ A δ k s : ℂ) *
            ∫ u in (0 : ℝ)..t - s - A + δ,
              (waveSinKernel ‖k‖ (t - s - A + δ - u) : ℂ) * sourceSpatialFT M y σ k u := by
      intro s hs
      let c := s + A - δ
      have hc_nonneg : 0 ≤ c := by dsimp only [c]; linarith [hs.1, hδA]
      have hsub := intervalIntegral.integral_comp_sub_right
        (fun u : ℝ ↦ (waveSinKernel ‖k‖ (t - s - A + δ - u) : ℂ) * sourceSpatialFT M y σ k u) c
        (a := 0) (b := t)
      simp only [zero_sub] at hsub
      have hzero : ∫ u in (-c)..(0 : ℝ),
          (waveSinKernel ‖k‖ (t - s - A + δ - u) : ℂ) * sourceSpatialFT M y σ k u = 0 := by
        rw [show ∫ u in (-c)..(0 : ℝ),
              (waveSinKernel ‖k‖ (t - s - A + δ - u) : ℂ) * sourceSpatialFT M y σ k u =
            ∫ _ in (-c)..(0 : ℝ), (0 : ℂ) from
          intervalIntegral.integral_congr fun u hu ↦ by
            rw [Set.uIcc_of_le (by linarith : -c ≤ 0)] at hu
            simp [sourceSpatialFT_eq_zero_of_nonpos y hσ0 k hu.2],
          intervalIntegral.integral_zero]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := -c) (b := 0) (c := t - c)
        (((Complex.continuous_ofReal.comp
          (hK_cont.comp ((continuous_const (y := t - s - A + δ)).sub continuous_id))).mul
          hS_cont).intervalIntegrable (-c) 0)
        (((Complex.continuous_ofReal.comp
          (hK_cont.comp ((continuous_const (y := t - s - A + δ)).sub continuous_id))).mul
          hS_cont).intervalIntegrable 0 (t - c))
      dsimp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply, id_eq] at hsplit
      rw [hzero, zero_add] at hsplit
      rw [← intervalIntegral.integral_of_le ht]
      calc
        ∫ τ in (0 : ℝ)..t, F₂ (τ, s)
            = (annihilationKernel φ A δ k s : ℂ) *
                ∫ τ in (0 : ℝ)..t,
                  (waveSinKernel ‖k‖ (t - τ) : ℂ) * sourceSpatialFT M y σ k (τ - c) := by
              rw [← intervalIntegral.integral_const_mul]
              refine intervalIntegral.integral_congr fun τ _ ↦ ?_
              dsimp only [F₂, c]
              rw [show τ - s - A + δ = τ - (s + A - δ) by ring]
              ring
        _ = (annihilationKernel φ A δ k s : ℂ) *
              ∫ u in (0 : ℝ)..t - s - A + δ,
                (waveSinKernel ‖k‖ (t - s - A + δ - u) : ℂ) * sourceSpatialFT M y σ k u := by
              have hsub' : (∫ x in (0 : ℝ)..t,
                  (waveSinKernel ‖k‖ (t - x) : ℂ) * sourceSpatialFT M y σ k (x - c)) =
                ∫ x in (-c)..t - c,
                  (waveSinKernel ‖k‖ (t - s - A + δ - x) : ℂ) * sourceSpatialFT M y σ k x := by
                refine Eq.trans ?_ hsub
                refine intervalIntegral.integral_congr fun x _ ↦ ?_
                rw [show t - x = t - s - A + δ - (x - c) by dsimp only [c]; ring]
              rw [hsub', ← hsplit, show t - c = t - s - A + δ by dsimp only [c]; ring]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner]
    let G₂ : ℝ × ℝ → ℂ := fun q ↦
      if q.2 ≤ t - q.1 - A + δ then
        (annihilationKernel φ A δ k q.1 : ℂ) *
          ((waveSinKernel ‖k‖ (t - q.1 - A + δ - q.2) : ℂ) * sourceSpatialFT M y σ k q.2)
      else 0
    have hG₂_eq : ∀ s ∈ Set.Ioc 0 δ,
        ((annihilationKernel φ A δ k s : ℂ) *
          ∫ u in (0 : ℝ)..t - s - A + δ,
            (waveSinKernel ‖k‖ (t - s - A + δ - u) : ℂ) * sourceSpatialFT M y σ k u) =
        ∫ u in Set.Ioc 0 t, G₂ (s, u) := by
      intro s hs
      rcases le_or_gt 0 (t - s - A + δ) with hts | hts
      · rw [intervalIntegral.integral_of_le hts, ← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_indicator measurableSet_Ioc,
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
        congr 1; ext u
        by_cases hu : u ∈ Set.Ioc 0 t
        · simp only [G₂, Set.indicator_of_mem hu]
          split_ifs with hle
          · simp [Set.mem_Ioc.mpr ⟨hu.1, hle⟩]
          · have hnot : u ∉ Set.Ioc 0 (t - s - A + δ) := fun h ↦ hle h.2
            simp [hnot]
        · have hnot : u ∉ Set.Ioc 0 (t - s - A + δ) :=
            fun h ↦ hu ⟨h.1, by linarith [h.2, hs.1, hδA]⟩
          simp [hu, hnot]
      · rw [intervalIntegral.integral_of_ge hts.le,
          MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
            (fun u hu ↦ by simp [sourceSpatialFT_eq_zero_of_nonpos y hσ0 k (Set.mem_Ioc.mp hu).2]),
          neg_zero, mul_zero,
          MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero]
        intro u hu
        simp only [G₂, ite_eq_right
          (by linarith [(Set.mem_Ioc.mp hu).1, hts] : ¬ u ≤ t - s - A + δ)]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hG₂_eq]
    have hG₂_int : IntegrableOn G₂ (Set.Ioc 0 δ ×ˢ Set.Ioc 0 t) (volume.prod volume) := by
      have hdom : IntegrableOn (fun q : ℝ × ℝ ↦
          (annihilationKernel φ A δ k q.1 : ℂ) *
            ((waveSinKernel ‖k‖ (t - q.1 - A + δ - q.2) : ℂ) * sourceSpatialFT M y σ k q.2))
          (Set.Ioc 0 δ ×ˢ Set.Ioc 0 t) (volume.prod volume) := by
        have hc : Continuous (fun q : ℝ × ℝ ↦
            (annihilationKernel φ A δ k q.1 : ℂ) *
              ((waveSinKernel ‖k‖ (t - q.1 - A + δ - q.2) : ℂ) * sourceSpatialFT M y σ k q.2)) :=
          (Complex.continuous_ofReal.comp (hΨA_cont.comp continuous_fst)).mul
            ((Complex.continuous_ofReal.comp (hK_cont.comp
              ((((continuous_const.sub continuous_fst).sub continuous_const).add
                continuous_const).sub continuous_snd))).mul
              (hS_cont.comp continuous_snd))
        have hIcc : IntegrableOn (fun q : ℝ × ℝ ↦
            (annihilationKernel φ A δ k q.1 : ℂ) *
              ((waveSinKernel ‖k‖ (t - q.1 - A + δ - q.2) : ℂ) * sourceSpatialFT M y σ k q.2))
            (Set.Icc (0, 0) (δ, t)) (volume.prod volume) :=
          hc.integrableOn_Icc
        rw [← Set.Icc_prod_Icc] at hIcc
        exact hIcc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      refine hdom.norm.mono' (hdom.aestronglyMeasurable.indicator
        (measurableSet_le measurable_snd
          (((measurable_const.sub measurable_fst).sub measurable_const).add measurable_const))) ?_
      filter_upwards with q
      dsimp only [G₂]; split_ifs
      · simp
      · simp only [norm_zero, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]; positivity
    rw [MeasureTheory.integral_integral_swap (by rwa [Measure.prod_restrict]),
      intervalIntegral.integral_of_le ht]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    set r := t - u - A + δ
    rcases le_or_gt r 0 with hr_le | hr_pos
    · have hzero_u : (∫ s in Set.Ioc 0 δ, G₂ (s, u)) = 0 :=
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
          have : ¬ u ≤ t - s - A + δ := by dsimp only [r] at hr_le; linarith [hs.1]
          simp [G₂, this]
      rw [hzero_u, hφ0 r hr_le, Complex.ofReal_zero, mul_zero]
    · have hinner_u : (∫ s in Set.Ioc 0 δ, G₂ (s, u)) =
          sourceSpatialFT M y σ k u *
            ((∫ s in (0 : ℝ)..min δ r,
              waveSinKernel ‖k‖ (r - s) * annihilationKernel φ A δ k s : ℝ) : ℂ) := by
        have hcoe : ((∫ s in Set.Ioc 0 (min δ r),
              waveSinKernel ‖k‖ (r - s) * annihilationKernel φ A δ k s : ℝ) : ℂ) =
            ∫ s in Set.Ioc 0 (min δ r),
              ((waveSinKernel ‖k‖ (r - s) * annihilationKernel φ A δ k s : ℝ) : ℂ) :=
          (integral_ofReal).symm
        rw [intervalIntegral.integral_of_le (le_min hδ.le hr_pos.le),
          hcoe, ← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_indicator measurableSet_Ioc,
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
        congr 1; ext s
        by_cases hs1 : s ∈ Set.Ioc 0 δ
        · simp only [G₂, Set.indicator_of_mem hs1]
          split_ifs with hle
          · have hs2 : s ∈ Set.Ioc 0 (min δ r) :=
              ⟨hs1.1, le_min hs1.2 (by dsimp only [r]; linarith)⟩
            simp only [Set.indicator_of_mem hs2, Complex.ofReal_mul]
            rw [show t - s - A + δ - u = r - s by dsimp only [r]; ring]
            ring
          · have hs2 : s ∉ Set.Ioc 0 (min δ r) :=
              fun h ↦ hle (by dsimp only [r] at h; linarith [(le_min_iff.mp h.2).2])
            simp [hs2]
        · have hs2 : s ∉ Set.Ioc 0 (min δ r) :=
            fun h ↦ hs1 ⟨h.1, (le_min_iff.mp h.2).1⟩
          simp [hs1, hs2]
      rw [hinner_u, integral_waveSinKernel_mul_annihilationKernel hφ hφ0 hδ hφ1 A k hr_pos.le,
        Complex.ofReal_mul]
      have hrA : r + A - δ = t - u := by dsimp only [r]; ring
      rw [hrA]
      ring
  rw [hrhs_eq, hpart1, hpart2,
    historyFourierCoeff_eq_integral_zero_to_t A y hφ0 hσ0 k ht]
  simp only [intervalIntegral.integral_of_le ht]
  rw [← MeasureTheory.integral_sub]
  · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    have hA : A = 2 * Real.sqrt 3 + δ := truncationHorizon_def δ
    have hwp : φ (t - u) * φ (A - t + u) = φ (t - u) - φ (t - u - A + δ) := by
      rcases le_or_gt (t - u) 0 with hle0 | hgt0
      · have hsub : t - u - A + δ ≤ 0 := by linarith
        rw [hφ0 (t - u) hle0, hφ0 (t - u - A + δ) hsub, zero_mul, sub_zero]
      · rcases lt_or_ge (t - u) δ with hltδ | hgeδ
        · have hA1 : δ ≤ A - t + u := by linarith
          have hsub : t - u - A + δ ≤ 0 := by linarith
          rw [hφ1 (A - t + u) hA1, hφ0 (t - u - A + δ) hsub, mul_one, sub_zero]
        · have h1 : φ (t - u) = 1 := hφ1 (t - u) hgeδ
          have hsym : φ (A - t + u) = 1 - φ (t - u - A + δ) := by
            simpa [show δ - (t - u - A + δ) = A - t + u by ring] using hφsym (t - u - A + δ)
          rw [h1, one_mul, hsym]
    have hwpC : (φ (t - u) : ℂ) * (φ (A - t + u) : ℂ) =
        (φ (t - u) : ℂ) - (φ (t - u - A + δ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub]
      exact congrArg Complex.ofReal hwp
    rw [mul_assoc, hwpC]
    ring
  · exact ((Complex.continuous_ofReal.comp (hK_cont.comp (continuous_const.sub continuous_id))).mul
      hS_cont |>.mul (Complex.continuous_ofReal.comp
        ((hφ.continuous).comp (continuous_const.sub continuous_id)))).integrableOn_Ioc
  · exact ((Complex.continuous_ofReal.comp (hK_cont.comp (continuous_const.sub continuous_id))).mul
      hS_cont |>.mul (Complex.continuous_ofReal.comp
        ((hφ.continuous).comp (((continuous_const.sub continuous_id).sub continuous_const).add
          continuous_const)))).integrableOn_Ioc

/-! ### Time Derivative $\dot{\alpha}(k, t)$, Second-Order ODE `(27)`, and Lemma 4.1 `(31)` -/

/-- The time derivative $\dot{\alpha}(k, t) = \int_0^t \cos(\kappa(t - \tau)) F(k, \tau)\,d\tau$
obtained by differentiating the Duhamel formula `(30)` (`\eqref{eq:alphakODE}`,
`\eqref{eq:alphakEvolution}`). -/
def historyFourierCoeffDeriv (φ : ℝ → ℝ) (A δ : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (k : Space3) (t : ℝ) : ℂ :=
  ∫ τ in (0 : ℝ)..t,
    (Real.cos (‖k‖ * (t - τ)) : ℂ) * historyOdeForcing φ A δ M y σ k τ

/-- Definitional unfolding of `historyFourierCoeffDeriv`. -/
theorem historyFourierCoeffDeriv_def (φ : ℝ → ℝ) (A δ : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (k : Space3) (t : ℝ) :
    historyFourierCoeffDeriv φ A δ M y σ k t =
      ∫ τ in (0 : ℝ)..t,
        (Real.cos (‖k‖ * (t - τ)) : ℂ) * historyOdeForcing φ A δ M y σ k τ := by
  unfold historyFourierCoeffDeriv; rfl

/-- Initial value $\dot{\alpha}(k, 0) = 0$ (`\eqref{eq:alphakODE}`, eq. `(27)`). -/
@[simp]
theorem historyFourierCoeffDeriv_zero (φ : ℝ → ℝ) (A δ : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (k : Space3) :
    historyFourierCoeffDeriv φ A δ M y σ k 0 = 0 := by
  simp [historyFourierCoeffDeriv_def]

/-- One-step sine-quadrature forcing integral
$h(k, t) := \int_t^{t + \Delta t} \frac{\sin(\kappa(t + \Delta t - \tau))}{\kappa}
F(k, \tau)\,d\tau$ (`\eqref{hg}`, eq. `(32)`). -/
def historyStepForcingSin (φ : ℝ → ℝ) (A δ : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (k : Space3) (t dt : ℝ) : ℂ :=
  ∫ τ in t..(t + dt),
    (waveSinKernel ‖k‖ (t + dt - τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ

/-- Definitional unfolding of `historyStepForcingSin`. -/
theorem historyStepForcingSin_def (φ : ℝ → ℝ) (A δ : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (k : Space3) (t dt : ℝ) :
    historyStepForcingSin φ A δ M y σ k t dt =
      ∫ τ in t..(t + dt),
        (waveSinKernel ‖k‖ (t + dt - τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ := by
  unfold historyStepForcingSin; rfl

/-- One-step cosine-quadrature forcing integral
$g(k, t) := \int_t^{t + \Delta t} \cos(\kappa(t + \Delta t - \tau)) F(k, \tau)\,d\tau$
(`\eqref{hg}`, eq. `(32)`). -/
def historyStepForcingCos (φ : ℝ → ℝ) (A δ : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (k : Space3) (t dt : ℝ) : ℂ :=
  ∫ τ in t..(t + dt),
    (Real.cos (‖k‖ * (t + dt - τ)) : ℂ) * historyOdeForcing φ A δ M y σ k τ

/-- Definitional unfolding of `historyStepForcingCos`. -/
theorem historyStepForcingCos_def (φ : ℝ → ℝ) (A δ : ℝ) (M : ℕ) (y : Fin M → Space3)
    (σ : Fin M → ℝ → ℝ) (k : Space3) (t dt : ℝ) :
    historyStepForcingCos φ A δ M y σ k t dt =
      ∫ τ in t..(t + dt),
        (Real.cos (‖k‖ * (t + dt - τ)) : ℂ) * historyOdeForcing φ A δ M y σ k τ := by
  unfold historyStepForcingCos; rfl

private lemma waveSinKernel_sub (κ s τ : ℝ) :
    waveSinKernel κ (s - τ) =
      waveSinKernel κ s * Real.cos (κ * τ) - Real.cos (κ * s) * waveSinKernel κ τ := by
  have h := waveSinKernel_add κ s (-τ)
  rw [← sub_eq_add_neg, mul_neg, Real.cos_neg, waveSinKernel_neg_right, mul_neg,
    ← sub_eq_add_neg] at h
  exact h

private lemma cos_mul_sub_eq_waveSinKernel (κ s τ : ℝ) :
    Real.cos (κ * (s - τ)) =
      Real.cos (κ * s) * Real.cos (κ * τ) + κ ^ 2 * waveSinKernel κ s * waveSinKernel κ τ := by
  have h := cos_mul_add_eq_waveSinKernel κ s (-τ)
  rw [← sub_eq_add_neg, mul_neg, Real.cos_neg, waveSinKernel_neg_right, mul_neg,
    sub_neg_eq_add] at h
  exact h

private lemma cos_sq_add_waveSinKernel_sq (κ s : ℝ) :
    Real.cos (κ * s) ^ 2 + κ ^ 2 * waveSinKernel κ s ^ 2 = 1 := by
  have h := cos_mul_sub_eq_waveSinKernel κ s s
  simp only [sub_self, mul_zero, Real.cos_zero] at h
  linarith [sq (Real.cos (κ * s)), sq (waveSinKernel κ s)]

private lemma duhamelIntegral_eq_separated {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (A δ : ℝ) {M : ℕ}
    (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Continuous (σ j))
    (k : Space3) (s : ℝ) :
    (∫ τ in (0 : ℝ)..s,
      (waveSinKernel ‖k‖ (s - τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ) =
    (waveSinKernel ‖k‖ s : ℂ) *
      (∫ τ in (0 : ℝ)..s, (Real.cos (‖k‖ * τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ) -
    (Real.cos (‖k‖ * s) : ℂ) *
      (∫ τ in (0 : ℝ)..s, (waveSinKernel ‖k‖ τ : ℂ) * historyOdeForcing φ A δ M y σ k τ) := by
  have hF := continuous_historyOdeForcing hφ A δ y hσ k
  have hc_int : IntervalIntegrable
      (fun τ ↦ (Real.cos (‖k‖ * τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ) volume 0 s :=
    ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).mul hF).intervalIntegrable 0 s
  have hs_int : IntervalIntegrable
      (fun τ ↦ (waveSinKernel ‖k‖ τ : ℂ) * historyOdeForcing φ A δ M y σ k τ) volume 0 s :=
    ((Complex.continuous_ofReal.comp (continuous_waveSinKernel_right ‖k‖)).mul
      hF).intervalIntegrable 0 s
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hc_int.const_mul _) (hs_int.const_mul _)]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [waveSinKernel_sub ‖k‖ s τ, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

private lemma historyFourierCoeffDeriv_eq_separated {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (A δ : ℝ)
    {M : ℕ} (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Continuous (σ j))
    (k : Space3) (s : ℝ) :
    historyFourierCoeffDeriv φ A δ M y σ k s =
    (Real.cos (‖k‖ * s) : ℂ) *
      (∫ τ in (0 : ℝ)..s, (Real.cos (‖k‖ * τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ) +
    ((‖k‖ ^ 2 : ℝ) : ℂ) * (waveSinKernel ‖k‖ s : ℂ) *
      (∫ τ in (0 : ℝ)..s, (waveSinKernel ‖k‖ τ : ℂ) * historyOdeForcing φ A δ M y σ k τ) := by
  have hF := continuous_historyOdeForcing hφ A δ y hσ k
  have hc_int : IntervalIntegrable
      (fun τ ↦ (Real.cos (‖k‖ * τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ) volume 0 s :=
    ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).mul hF).intervalIntegrable 0 s
  have hs_int : IntervalIntegrable
      (fun τ ↦ (waveSinKernel ‖k‖ τ : ℂ) * historyOdeForcing φ A δ M y σ k τ) volume 0 s :=
    ((Complex.continuous_ofReal.comp (continuous_waveSinKernel_right ‖k‖)).mul
      hF).intervalIntegrable 0 s
  rw [historyFourierCoeffDeriv_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hc_int.const_mul _) (hs_int.const_mul _)]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [cos_mul_sub_eq_waveSinKernel ‖k‖ s τ, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_mul]
  ring

/-- First time derivative of the Duhamel integral equals `historyFourierCoeffDeriv` for all
$t \in \mathbb{R}$. -/
theorem hasDerivAt_duhamelIntegral {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (A δ : ℝ) {M : ℕ}
    (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ} (hσ : ∀ j : Fin M, Continuous (σ j))
    (k : Space3) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s,
      (waveSinKernel ‖k‖ (s - τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ)
      (historyFourierCoeffDeriv φ A δ M y σ k t) t := by
  have hF := continuous_historyOdeForcing hφ A δ y hσ k
  have hc_cont : Continuous
      (fun τ ↦ (Real.cos (‖k‖ * τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ) :=
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).mul hF
  have hs_cont : Continuous
      (fun τ ↦ (waveSinKernel ‖k‖ τ : ℂ) * historyOdeForcing φ A δ M y σ k τ) :=
    (Complex.continuous_ofReal.comp (continuous_waveSinKernel_right ‖k‖)).mul hF
  have hIc : HasDerivAt
      (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s,
        (Real.cos (‖k‖ * τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ)
      ((Real.cos (‖k‖ * t) : ℂ) * historyOdeForcing φ A δ M y σ k t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc_cont.intervalIntegrable 0 t)
      hc_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hc_cont.continuousAt
  have hIs : HasDerivAt
      (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s,
        (waveSinKernel ‖k‖ τ : ℂ) * historyOdeForcing φ A δ M y σ k τ)
      ((waveSinKernel ‖k‖ t : ℂ) * historyOdeForcing φ A δ M y σ k t) t :=
    intervalIntegral.integral_hasDerivAt_right (hs_cont.intervalIntegrable 0 t)
      hs_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hs_cont.continuousAt
  have hK : HasDerivAt (fun s : ℝ ↦ (waveSinKernel ‖k‖ s : ℂ))
      ((Real.cos (‖k‖ * t) : ℝ) : ℂ) t :=
    (hasDerivAt_waveSinKernel ‖k‖ t).ofReal_comp
  have hC : HasDerivAt (fun s : ℝ ↦ (Real.cos (‖k‖ * s) : ℂ))
      ((-‖k‖ ^ 2 * waveSinKernel ‖k‖ t : ℝ) : ℂ) t :=
    (hasDerivAt_cos_mul_waveSinKernel ‖k‖ t).ofReal_comp
  have hfn : (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s,
      (waveSinKernel ‖k‖ (s - τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ) =
    (fun s : ℝ ↦
      (waveSinKernel ‖k‖ s : ℂ) *
        (∫ τ in (0 : ℝ)..s, (Real.cos (‖k‖ * τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ) -
      (Real.cos (‖k‖ * s) : ℂ) *
        (∫ τ in (0 : ℝ)..s, (waveSinKernel ‖k‖ τ : ℂ) * historyOdeForcing φ A δ M y σ k τ)) :=
    funext (duhamelIntegral_eq_separated hφ A δ y hσ k)
  rw [hfn, historyFourierCoeffDeriv_eq_separated hφ A δ y hσ k t]
  refine ((hK.mul hIc).sub (hC.mul hIs)).congr_deriv ?_
  push_cast; ring

/-- First time derivative $\dot{\alpha}(k, t)$ for $t > 0$ (`\eqref{eq:alphakODE}`, eq. `(27)`). -/
theorem hasDerivAt_historyFourierCoeff {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ0 : ∀ s ≤ 0, φ s = 0) {δ : ℝ} (hδ : 0 < δ) (hδle : δ ≤ 2 * Real.sqrt 3)
    (hφ1 : ∀ s ≥ δ, φ s = 1) (hφsym : ∀ s, φ (δ - s) = 1 - φ s)
    {M : ℕ} (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ}
    (hσ : ∀ j : Fin M, Continuous (σ j)) (hσ0 : ∀ j : Fin M, ∀ s ≤ 0, σ j s = 0)
    (k : Space3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (historyFourierCoeff φ (truncationHorizon δ) M y σ k)
      (historyFourierCoeffDeriv φ (truncationHorizon δ) δ M y σ k t) t := by
  have hev : historyFourierCoeff φ (truncationHorizon δ) M y σ k =ᶠ[nhds t]
      fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s,
        (waveSinKernel ‖k‖ (s - τ) : ℂ) *
          historyOdeForcing φ (truncationHorizon δ) δ M y σ k τ :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, Ioi_mem_nhds ht,
      fun _ hs ↦ historyFourierCoeff_eq_duhamel hφ hφ0 hδ hδle hφ1 hφsym y hσ hσ0 k hs.le⟩
  exact (hasDerivAt_duhamelIntegral hφ (truncationHorizon δ) δ y hσ k t).congr_of_eventuallyEq hev

/-- Second time derivative $\ddot{\alpha}(k, t) = -\kappa^2 \alpha(k, t) + F(k, t)$ for $t > 0$
(`\eqref{eq:alphakODE}`, eq. `(27)`). -/
theorem hasDerivAt_historyFourierCoeffDeriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ0 : ∀ s ≤ 0, φ s = 0) {δ : ℝ} (hδ : 0 < δ) (hδle : δ ≤ 2 * Real.sqrt 3)
    (hφ1 : ∀ s ≥ δ, φ s = 1) (hφsym : ∀ s, φ (δ - s) = 1 - φ s)
    {M : ℕ} (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ}
    (hσ : ∀ j : Fin M, Continuous (σ j)) (hσ0 : ∀ j : Fin M, ∀ s ≤ 0, σ j s = 0)
    (k : Space3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (historyFourierCoeffDeriv φ (truncationHorizon δ) δ M y σ k)
      (-((‖k‖ ^ 2 : ℝ) : ℂ) * historyFourierCoeff φ (truncationHorizon δ) M y σ k t +
        historyOdeForcing φ (truncationHorizon δ) δ M y σ k t) t := by
  set A := truncationHorizon δ
  have hF := continuous_historyOdeForcing hφ A δ y hσ k
  have hc_cont : Continuous
      (fun τ ↦ (Real.cos (‖k‖ * τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ) :=
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).mul hF
  have hs_cont : Continuous
      (fun τ ↦ (waveSinKernel ‖k‖ τ : ℂ) * historyOdeForcing φ A δ M y σ k τ) :=
    (Complex.continuous_ofReal.comp (continuous_waveSinKernel_right ‖k‖)).mul hF
  have hIc : HasDerivAt
      (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s,
        (Real.cos (‖k‖ * τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ)
      ((Real.cos (‖k‖ * t) : ℂ) * historyOdeForcing φ A δ M y σ k t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc_cont.intervalIntegrable 0 t)
      hc_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hc_cont.continuousAt
  have hIs : HasDerivAt
      (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s,
        (waveSinKernel ‖k‖ τ : ℂ) * historyOdeForcing φ A δ M y σ k τ)
      ((waveSinKernel ‖k‖ t : ℂ) * historyOdeForcing φ A δ M y σ k t) t :=
    intervalIntegral.integral_hasDerivAt_right (hs_cont.intervalIntegrable 0 t)
      hs_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hs_cont.continuousAt
  have hK : HasDerivAt (fun s : ℝ ↦ (waveSinKernel ‖k‖ s : ℂ))
      ((Real.cos (‖k‖ * t) : ℝ) : ℂ) t :=
    (hasDerivAt_waveSinKernel ‖k‖ t).ofReal_comp
  have hC : HasDerivAt (fun s : ℝ ↦ (Real.cos (‖k‖ * s) : ℂ))
      ((-‖k‖ ^ 2 * waveSinKernel ‖k‖ t : ℝ) : ℂ) t :=
    (hasDerivAt_cos_mul_waveSinKernel ‖k‖ t).ofReal_comp
  have hfn : historyFourierCoeffDeriv φ A δ M y σ k =
    (fun s : ℝ ↦
      (Real.cos (‖k‖ * s) : ℂ) *
        (∫ τ in (0 : ℝ)..s, (Real.cos (‖k‖ * τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ) +
      ((‖k‖ ^ 2 : ℝ) : ℂ) * (waveSinKernel ‖k‖ s : ℂ) *
        (∫ τ in (0 : ℝ)..s, (waveSinKernel ‖k‖ τ : ℂ) * historyOdeForcing φ A δ M y σ k τ)) :=
    funext (historyFourierCoeffDeriv_eq_separated hφ A δ y hσ k)
  rw [hfn, historyFourierCoeff_eq_duhamel hφ hφ0 hδ hδle hφ1 hφsym y hσ hσ0 k ht.le,
    duhamelIntegral_eq_separated hφ A δ y hσ k t]
  refine ((hC.mul hIc).add ((hK.const_mul ((‖k‖ ^ 2 : ℝ) : ℂ)).mul hIs)).congr_deriv ?_
  have hpyth : ((Real.cos (‖k‖ * t) ^ 2 + ‖k‖ ^ 2 * waveSinKernel ‖k‖ t ^ 2 : ℝ) : ℂ) = 1 := by
    rw [cos_sq_add_waveSinKernel_sq ‖k‖ t, Complex.ofReal_one]
  simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul] at hpyth
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
  calc
    (-(‖k‖ : ℂ) ^ 2 * (waveSinKernel ‖k‖ t : ℂ)) *
        (∫ τ in (0 : ℝ)..t, (Real.cos (‖k‖ * τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ) +
        (Real.cos (‖k‖ * t) : ℂ) *
          ((Real.cos (‖k‖ * t) : ℂ) * historyOdeForcing φ A δ M y σ k t) +
        ((‖k‖ : ℂ) ^ 2 * (Real.cos (‖k‖ * t) : ℂ) *
            (∫ τ in (0 : ℝ)..t, (waveSinKernel ‖k‖ τ : ℂ) * historyOdeForcing φ A δ M y σ k τ) +
          (‖k‖ : ℂ) ^ 2 * (waveSinKernel ‖k‖ t : ℂ) *
            ((waveSinKernel ‖k‖ t : ℂ) * historyOdeForcing φ A δ M y σ k t))
        = -(‖k‖ : ℂ) ^ 2 *
            ((waveSinKernel ‖k‖ t : ℂ) *
              (∫ τ in (0 : ℝ)..t, (Real.cos (‖k‖ * τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ) -
            (Real.cos (‖k‖ * t) : ℂ) *
              (∫ τ in (0 : ℝ)..t,
                (waveSinKernel ‖k‖ τ : ℂ) * historyOdeForcing φ A δ M y σ k τ)) +
          ((Real.cos (‖k‖ * t) : ℂ) ^ 2 +
            (‖k‖ : ℂ) ^ 2 * (waveSinKernel ‖k‖ t : ℂ) ^ 2) *
            historyOdeForcing φ A δ M y σ k t := by ring
    _ = -(‖k‖ : ℂ) ^ 2 *
          ((waveSinKernel ‖k‖ t : ℂ) *
            (∫ τ in (0 : ℝ)..t, (Real.cos (‖k‖ * τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ) -
          (Real.cos (‖k‖ * t) : ℂ) *
            (∫ τ in (0 : ℝ)..t,
              (waveSinKernel ‖k‖ τ : ℂ) * historyOdeForcing φ A δ M y σ k τ)) +
        historyOdeForcing φ A δ M y σ k t := by rw [hpyth, one_mul]

/-- **Forced Harmonic-Oscillator ODE Initial Value Problem (`\eqref{eq:alphakODE}`, eq. `(27)`).**
For every wavenumber $k \in \mathbb{R}^3$ (including $k = 0$), $\alpha(k, \cdot)$ satisfies
$$\ddot{\alpha}(k, t) + \kappa^2 \alpha(k, t) = F(k, t) \quad (t > 0), \qquad
  \alpha(k, 0) = \dot{\alpha}(k, 0) = 0.$$ -/
theorem historyFourierCoeff_ivp {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ0 : ∀ s ≤ 0, φ s = 0) {δ : ℝ} (hδ : 0 < δ) (hδle : δ ≤ 2 * Real.sqrt 3)
    (hφ1 : ∀ s ≥ δ, φ s = 1) (hφsym : ∀ s, φ (δ - s) = 1 - φ s)
    {M : ℕ} (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ}
    (hσ : ∀ j : Fin M, Continuous (σ j)) (hσ0 : ∀ j : Fin M, ∀ s ≤ 0, σ j s = 0)
    (k : Space3) :
    historyFourierCoeff φ (truncationHorizon δ) M y σ k 0 = 0 ∧
      historyFourierCoeffDeriv φ (truncationHorizon δ) δ M y σ k 0 = 0 ∧
      ∀ {t : ℝ}, 0 < t →
        deriv (historyFourierCoeffDeriv φ (truncationHorizon δ) δ M y σ k) t +
          ((‖k‖ ^ 2 : ℝ) : ℂ) * historyFourierCoeff φ (truncationHorizon δ) M y σ k t =
            historyOdeForcing φ (truncationHorizon δ) δ M y σ k t := by
  have hA : 0 ≤ truncationHorizon δ := (truncationHorizon_pos hδ.le).le
  refine ⟨historyFourierCoeff_eq_zero_of_nonpos_time φ hA y hσ0 k le_rfl,
    historyFourierCoeffDeriv_zero φ (truncationHorizon δ) δ M y σ k, fun {t} ht ↦ ?_⟩
  rw [(hasDerivAt_historyFourierCoeffDeriv hφ hφ0 hδ hδle hφ1 hφsym y hσ hσ0 k ht).deriv]
  ring

/-- **Lemma 4.1 (`\eqref{eq:alphakEvolution}`, eq. `(31)`): One-Step History Evolution.**
For any time step $\Delta t \in \mathbb{R}$ and $t \ge 0$ with $t + \Delta t \ge 0$, the history
Fourier coefficients $\alpha(k, t)$ and $\dot{\alpha}(k, t)$ obey the exact $2 \times 2$ update
$$\begin{aligned}
  \alpha(k, t + \Delta t) &= \alpha(k, t)\cos(\kappa \Delta t)
    + \dot{\alpha}(k, t)\,\mathrm{waveSinKernel}(\kappa, \Delta t) + h(k, t), \\
  \dot{\alpha}(k, t + \Delta t) &= -\kappa^2 \alpha(k, t)\,\mathrm{waveSinKernel}(\kappa, \Delta t)
    + \dot{\alpha}(k, t)\cos(\kappa \Delta t) + g(k, t),
\end{aligned}$$
unconditionally for all $k \in \mathbb{R}^3$ (including $k = 0$, where
$\mathrm{waveSinKernel}(0, \Delta t) = \Delta t$ and $\kappa = 0$). -/
theorem historyFourierCoeff_evolution {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφ0 : ∀ s ≤ 0, φ s = 0) {δ : ℝ} (hδ : 0 < δ) (hδle : δ ≤ 2 * Real.sqrt 3)
    (hφ1 : ∀ s ≥ δ, φ s = 1) (hφsym : ∀ s, φ (δ - s) = 1 - φ s)
    {M : ℕ} (y : Fin M → Space3) {σ : Fin M → ℝ → ℝ}
    (hσ : ∀ j : Fin M, Continuous (σ j)) (hσ0 : ∀ j : Fin M, ∀ s ≤ 0, σ j s = 0)
    (k : Space3) {t dt : ℝ} (ht : 0 ≤ t) (htdt : 0 ≤ t + dt) :
    historyFourierCoeff φ (truncationHorizon δ) M y σ k (t + dt) =
      historyFourierCoeff φ (truncationHorizon δ) M y σ k t * (Real.cos (‖k‖ * dt) : ℂ) +
        historyFourierCoeffDeriv φ (truncationHorizon δ) δ M y σ k t *
          (waveSinKernel ‖k‖ dt : ℂ) +
        historyStepForcingSin φ (truncationHorizon δ) δ M y σ k t dt ∧
    historyFourierCoeffDeriv φ (truncationHorizon δ) δ M y σ k (t + dt) =
      -((‖k‖ ^ 2 : ℝ) : ℂ) * historyFourierCoeff φ (truncationHorizon δ) M y σ k t *
          (waveSinKernel ‖k‖ dt : ℂ) +
        historyFourierCoeffDeriv φ (truncationHorizon δ) δ M y σ k t *
          (Real.cos (‖k‖ * dt) : ℂ) +
        historyStepForcingCos φ (truncationHorizon δ) δ M y σ k t dt := by
  set A := truncationHorizon δ
  have hF := continuous_historyOdeForcing hφ A δ y hσ k
  have hK := continuous_waveSinKernel_right ‖k‖
  have hC : Continuous (fun s : ℝ ↦ Real.cos (‖k‖ * s)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hα_t := historyFourierCoeff_eq_duhamel hφ hφ0 hδ hδle hφ1 hφsym y hσ hσ0 k ht
  have hα_tdt := historyFourierCoeff_eq_duhamel hφ hφ0 hδ hδle hφ1 hφsym y hσ hσ0 k htdt
  have h_int1 : IntervalIntegrable
      (fun τ ↦ (waveSinKernel ‖k‖ (t + dt - τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ)
      volume 0 t :=
    ((Complex.continuous_ofReal.comp (hK.comp (continuous_const.sub continuous_id))).mul
      hF).intervalIntegrable 0 t
  have h_int2 : IntervalIntegrable
      (fun τ ↦ (waveSinKernel ‖k‖ (t + dt - τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ)
      volume t (t + dt) :=
    ((Complex.continuous_ofReal.comp (hK.comp (continuous_const.sub continuous_id))).mul
      hF).intervalIntegrable t (t + dt)
  have h_int3 : IntervalIntegrable
      (fun τ ↦ (Real.cos (‖k‖ * (t + dt - τ)) : ℂ) * historyOdeForcing φ A δ M y σ k τ)
      volume 0 t :=
    ((Complex.continuous_ofReal.comp (hC.comp (continuous_const.sub continuous_id))).mul
      hF).intervalIntegrable 0 t
  have h_int4 : IntervalIntegrable
      (fun τ ↦ (Real.cos (‖k‖ * (t + dt - τ)) : ℂ) * historyOdeForcing φ A δ M y σ k τ)
      volume t (t + dt) :=
    ((Complex.continuous_ofReal.comp (hC.comp (continuous_const.sub continuous_id))).mul
      hF).intervalIntegrable t (t + dt)
  have h_int_sin0 : IntervalIntegrable
      (fun τ ↦ (waveSinKernel ‖k‖ (t - τ) : ℂ) * historyOdeForcing φ A δ M y σ k τ)
      volume 0 t :=
    ((Complex.continuous_ofReal.comp (hK.comp (continuous_const.sub continuous_id))).mul
      hF).intervalIntegrable 0 t
  have h_int_cos0 : IntervalIntegrable
      (fun τ ↦ (Real.cos (‖k‖ * (t - τ)) : ℂ) * historyOdeForcing φ A δ M y σ k τ)
      volume 0 t :=
    ((Complex.continuous_ofReal.comp (hC.comp (continuous_const.sub continuous_id))).mul
      hF).intervalIntegrable 0 t
  refine ⟨?_, ?_⟩
  · rw [hα_tdt, ← intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2,
      hα_t, historyFourierCoeffDeriv_def, historyStepForcingSin_def,
      ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add (h_int_sin0.mul_const _) (h_int_cos0.mul_const _)]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [show t + dt - τ = (t - τ) + dt by ring, waveSinKernel_add ‖k‖ (t - τ) dt,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  · rw [historyFourierCoeffDeriv_def,
      ← intervalIntegral.integral_add_adjacent_intervals h_int3 h_int4,
      hα_t, historyFourierCoeffDeriv_def, historyStepForcingCos_def,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add ((h_int_sin0.const_mul _).mul_const _)
        (h_int_cos0.mul_const _)]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [show t + dt - τ = (t - τ) + dt by ring, cos_mul_add_eq_waveSinKernel ‖k‖ (t - τ) dt,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
    ring

/-! ### Discrete Time-Grid Forcing Quadrature `(33)`–`(34)` and Kaiser–Bessel Endpoint Jump -/

/-- Discrete $W$-step quadrature approximation to $h(k, t)$ in `\eqref{hggrid}` (eq. `(33)`),
using precomputed quadrature weights $p_m(k), p_m^{(A)}(k)$ over $m = 0, \dots, W - 1$ (with
$S(k, \tau) = 0$ for $\tau \le 0$). -/
def trapezoidStepForcingSin (W : ℕ) (p pA : ℕ → Space3 → ℂ) (A δ dt : ℝ) (M : ℕ)
    (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ) (k : Space3) (t : ℝ) : ℂ :=
  (dt : ℂ) * ∑ m ∈ Finset.range W,
    (p m k * sourceSpatialFT M y σ k (t - (m : ℝ) * dt) -
      pA m k * sourceSpatialFT M y σ k (t - A + δ - (m : ℝ) * dt))

/-- Definitional unfolding of `trapezoidStepForcingSin`. -/
theorem trapezoidStepForcingSin_def (W : ℕ) (p pA : ℕ → Space3 → ℂ) (A δ dt : ℝ) (M : ℕ)
    (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ) (k : Space3) (t : ℝ) :
    trapezoidStepForcingSin W p pA A δ dt M y σ k t =
      (dt : ℂ) * ∑ m ∈ Finset.range W,
        (p m k * sourceSpatialFT M y σ k (t - (m : ℝ) * dt) -
          pA m k * sourceSpatialFT M y σ k (t - A + δ - (m : ℝ) * dt)) := by
  unfold trapezoidStepForcingSin; rfl

/-- Discrete $W$-step quadrature approximation to $g(k, t)$ in `\eqref{hggrid}` (eq. `(34)`). -/
def trapezoidStepForcingCos (W : ℕ) (q qA : ℕ → Space3 → ℂ) (A δ dt : ℝ) (M : ℕ)
    (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ) (k : Space3) (t : ℝ) : ℂ :=
  (dt : ℂ) * ∑ m ∈ Finset.range W,
    (q m k * sourceSpatialFT M y σ k (t - (m : ℝ) * dt) -
      qA m k * sourceSpatialFT M y σ k (t - A + δ - (m : ℝ) * dt))

/-- Definitional unfolding of `trapezoidStepForcingCos`. -/
theorem trapezoidStepForcingCos_def (W : ℕ) (q qA : ℕ → Space3 → ℂ) (A δ dt : ℝ) (M : ℕ)
    (y : Fin M → Space3) (σ : Fin M → ℝ → ℝ) (k : Space3) (t : ℝ) :
    trapezoidStepForcingCos W q qA A δ dt M y σ k t =
      (dt : ℂ) * ∑ m ∈ Finset.range W,
        (q m k * sourceSpatialFT M y σ k (t - (m : ℝ) * dt) -
          qA m k * sourceSpatialFT M y σ k (t - A + δ - (m : ℝ) * dt)) := by
  unfold trapezoidStepForcingCos; rfl

/-- Causal vanishing of the discrete quadrature forcing sums `(33)`–`(34)` for $t \le 0$ when
$0 \le \delta \le A$, $\Delta t \ge 0$, and $\sigma_j(\tau) = 0$ for $\tau \le 0$. -/
theorem trapezoidStepForcing_eq_zero_of_nonpos_time (W : ℕ) (p pA q qA : ℕ → Space3 → ℂ)
    {A δ dt : ℝ} (hδA : δ ≤ A) (hdt : 0 ≤ dt) {M : ℕ} (y : Fin M → Space3)
    {σ : Fin M → ℝ → ℝ} (hσ0 : ∀ j : Fin M, ∀ s ≤ 0, σ j s = 0) (k : Space3)
    {t : ℝ} (ht : t ≤ 0) :
    trapezoidStepForcingSin W p pA A δ dt M y σ k t = 0 ∧
      trapezoidStepForcingCos W q qA A δ dt M y σ k t = 0 := by
  have hS1 (m : ℕ) : sourceSpatialFT M y σ k (t - (m : ℝ) * dt) = 0 := by
    have hm : 0 ≤ (m : ℝ) * dt := by positivity
    exact sourceSpatialFT_eq_zero_of_nonpos y hσ0 k (by linarith)
  have hS2 (m : ℕ) : sourceSpatialFT M y σ k (t - A + δ - (m : ℝ) * dt) = 0 := by
    have hm : 0 ≤ (m : ℝ) * dt := by positivity
    exact sourceSpatialFT_eq_zero_of_nonpos y hσ0 k (by linarith)
  simp [trapezoidStepForcingSin_def, trapezoidStepForcingCos_def, hS1, hS2]

/-- The endpoint derivative jump $J_{\mathrm{KB}}(b, \delta) = \frac{b}{\delta \sinh b}$ of the
Kaiser–Bessel window `kbWindow b δ` at $t = 0$ and $t = \delta$ (`\label{sec:blending}`, item 1,
eq. `(12)`). -/
def kbCreationJump (b δ : ℝ) : ℝ := b / (δ * Real.sinh b)

/-- Definitional unfolding of `kbCreationJump`. -/
theorem kbCreationJump_def (b δ : ℝ) : kbCreationJump b δ = b / (δ * Real.sinh b) := by
  unfold kbCreationJump; rfl

/-- For $b = \ln(1/\varepsilon)$ with $0 < \varepsilon < 1$ and $\delta > 0$, the Kaiser–Bessel
derivative jump obeys $0 < J_{\mathrm{KB}}(b, \delta) \le
\frac{2 b \varepsilon}{\delta (1 - \varepsilon^2)}$, quantifying the $O(\varepsilon)$ numerical
smoothness of $\phi_{\mathrm{KB}}$ in Section 4. -/
theorem kbCreationJump_le {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < kbCreationJump (kbShape ε) δ ∧
      kbCreationJump (kbShape ε) δ ≤ 2 * kbShape ε * ε / (δ * (1 - ε ^ 2)) := by
  set b := kbShape ε
  have hb : 0 < b := kbShape_pos hε0 hε1
  have hsinh : Real.sinh b = (1 - ε ^ 2) / (2 * ε) := by
    dsimp only [b]
    rw [Real.sinh_eq, kbShape_def, Real.exp_log (one_div_pos.mpr hε0),
      Real.exp_neg, Real.exp_log (one_div_pos.mpr hε0), one_div, inv_inv]
    field_simp [hε0.ne']
  have hden : 0 < 1 - ε ^ 2 := by nlinarith
  have hsinh_pos : 0 < Real.sinh b := by rw [hsinh]; positivity
  refine ⟨by rw [kbCreationJump_def]; positivity, ?_⟩
  rw [kbCreationJump_def, hsinh]
  have heq : b / (δ * ((1 - ε ^ 2) / (2 * ε))) = 2 * b * ε / (δ * (1 - ε ^ 2)) := by
    field_simp [hδ.ne', hden.ne', hε0.ne']
  exact le_of_eq heq

/-! ### Non-Vacuity Witness for Section 4 Evolution -/

/-- **Non-vacuity witness for Section 4.**
Instantiates the smooth blending window $\phi = \mathrm{smoothBlendingWindow}\,\delta$
($\delta = 1/2$, $A = 2\sqrt{3} + 1/2$) and causal bump source $\sigma_0$ at a single source
$y_0 = 0$, verifying jointly at both $k = 0$ and a nonzero wavenumber $k_1 \ne 0$:
1. Initial conditions $\alpha(k, 0) = \dot{\alpha}(k, 0) = 0$ and the second-order ODE `(27)`
   $\ddot{\alpha}(k, t) + \kappa^2 \alpha(k, t) = F(k, t)$ at $t = 3$;
2. Duhamel integral identity `(30)` $\alpha(k, 3) = \int_0^3 K(\|k\|, 3 - \tau) F(k, \tau)\,d\tau$;
3. One-step $2 \times 2$ evolution recurrence `(31)` (Lemma 4.1) from $t = 2$ to
   $t + \Delta t = 3$. -/
theorem nonvacuous_historyEvolution_witness :
    ∃ (δ : ℝ) (φ : ℝ → ℝ) (σ : Fin 1 → ℝ → ℝ) (k₁ : Space3),
      0 < δ ∧ δ ≤ 2 * Real.sqrt 3 ∧ k₁ ≠ 0 ∧
      ContDiff ℝ 2 φ ∧ (∀ s ≤ 0, φ s = 0) ∧ (∀ s ≥ δ, φ s = 1) ∧
      (∀ s, φ (δ - s) = 1 - φ s) ∧
      (∀ j : Fin 1, Continuous (σ j)) ∧ (∀ j : Fin 1, ∀ s ≤ 0, σ j s = 0) ∧
      (∀ k ∈ ({0, k₁} : Finset Space3),
        historyFourierCoeff φ (truncationHorizon δ) 1 (fun _ ↦ (0 : Space3)) σ k 0 = 0 ∧
        historyFourierCoeffDeriv φ (truncationHorizon δ) δ 1 (fun _ ↦ (0 : Space3)) σ k 0 = 0 ∧
        deriv (historyFourierCoeffDeriv φ (truncationHorizon δ) δ 1 (fun _ ↦ (0 : Space3)) σ k) 3 +
          ((‖k‖ ^ 2 : ℝ) : ℂ) *
            historyFourierCoeff φ (truncationHorizon δ) 1 (fun _ ↦ (0 : Space3)) σ k 3 =
          historyOdeForcing φ (truncationHorizon δ) δ 1 (fun _ ↦ (0 : Space3)) σ k 3 ∧
        historyFourierCoeff φ (truncationHorizon δ) 1 (fun _ ↦ (0 : Space3)) σ k 3 =
          (∫ τ in (0 : ℝ)..3,
            (waveSinKernel ‖k‖ (3 - τ) : ℂ) *
              historyOdeForcing φ (truncationHorizon δ) δ 1 (fun _ ↦ (0 : Space3)) σ k τ) ∧
        historyFourierCoeff φ (truncationHorizon δ) 1 (fun _ ↦ (0 : Space3)) σ k (2 + 1) =
          historyFourierCoeff φ (truncationHorizon δ) 1 (fun _ ↦ (0 : Space3)) σ k 2 *
            (Real.cos (‖k‖ * 1) : ℂ) +
          historyFourierCoeffDeriv φ (truncationHorizon δ) δ 1 (fun _ ↦ (0 : Space3)) σ k 2 *
            (waveSinKernel ‖k‖ 1 : ℂ) +
          historyStepForcingSin φ (truncationHorizon δ) δ 1 (fun _ ↦ (0 : Space3)) σ k 2 1) := by
  let δ : ℝ := 1 / 2
  have hδ : 0 < δ := by norm_num [δ]
  have hδle : δ ≤ 2 * Real.sqrt 3 := by
    have hs : 1 ≤ Real.sqrt 3 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
    have h1 : (1 : ℝ) / 2 ≤ 2 * Real.sqrt 3 := by linarith
    exact h1
  let φ : ℝ → ℝ := smoothBlendingWindow δ
  have hφ : ContDiff ℝ 2 φ := (contDiff_smoothBlendingWindow δ).of_le (by decide)
  have hφ_symm : ∀ s : ℝ, φ (δ - s) = 1 - φ s := fun s ↦ by
    let b : ContDiffBump (δ / 2 : ℝ) :=
      { rIn := δ / 4, rOut := δ / 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
    let b₀ : ContDiffBump (0 : ℝ) :=
      { rIn := δ / 4, rOut := δ / 2, rIn_pos := by linarith, rIn_lt_rOut := by linarith }
    have hb_shift : ∀ x : ℝ, b x = b₀ (x - δ / 2) := fun x ↦ by
      rw [b.apply, b₀.apply]; dsimp only [b, b₀]; simp
    have hb_sym : ∀ τ : ℝ, b (δ - τ) = b τ := fun τ ↦ by
      rw [hb_shift (δ - τ), hb_shift τ,
        show (δ - τ) - δ / 2 = -(τ - δ / 2) by ring, b₀.neg]
    have hpos : 0 < ∫ τ in (0 : ℝ)..δ, b τ := by
      have hsub := intervalIntegral.integral_mono_interval (a := δ / 4) (b := 3 * δ / 4) (c := 0)
        (d := δ) (by linarith) (by linarith) (by linarith) (ae_of_all _ fun τ ↦ b.nonneg' τ)
        (b.continuous.intervalIntegrable (μ := volume) 0 δ)
      have hone : ∫ τ in (δ / 4)..(3 * δ / 4), (b τ : ℝ) = δ / 2 := by
        rw [show ∫ τ in (δ / 4)..(3 * δ / 4), (b τ : ℝ) = ∫ _ in (δ / 4)..(3 * δ / 4), (1 : ℝ) from
          intervalIntegral.integral_congr fun τ hτ ↦ by
            rw [Set.uIcc_of_le (by linarith : δ / 4 ≤ 3 * δ / 4)] at hτ
            refine b.one_of_mem_closedBall ?_
            rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
            change -(δ / 4) ≤ τ - δ / 2 ∧ τ - δ / 2 ≤ δ / 4
            exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
          intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
      linarith
    have hcomp : ∫ τ in (0 : ℝ)..δ - s, (b τ : ℝ) = ∫ u in s..δ, b u := by
      have hc := intervalIntegral.integral_comp_sub_left (fun u ↦ (b u : ℝ)) δ (a := 0) (b := δ - s)
      simp only [sub_sub_cancel, sub_zero, hb_sym] at hc
      exact hc
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (b.continuous.intervalIntegrable 0 s) (b.continuous.intervalIntegrable s δ)
    have hval : ∀ x : ℝ, φ x = (∫ τ in (0 : ℝ)..δ, b τ)⁻¹ * ∫ τ in (0 : ℝ)..x, b τ := fun x ↦ by
      dsimp only [φ]; rw [smoothBlendingWindow_def]; split_ifs; rfl
    rw [hval (δ - s), hval s, hcomp, show ∫ u in s..δ, (b u : ℝ) =
      (∫ u in (0 : ℝ)..δ, b u) - ∫ u in (0 : ℝ)..s, b u by linarith, mul_sub,
      inv_mul_cancel₀ hpos.ne']
  let sbump : ContDiffBump (2 : ℝ) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let σ : Fin 1 → ℝ → ℝ := fun _ ↦ sbump
  have hσ_causal : ∀ j : Fin 1, ∀ s ≤ 0, σ j s = 0 := fun _ s hs ↦ by
    refine sbump.zero_of_le_dist ?_
    rw [Real.dist_eq]; change (1 : ℝ) ≤ |s - 2|; rw [abs_of_neg (by linarith)]; linarith
  let k₁ : Space3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i ↦ if i = 0 then 1 else 0
  have hk₁ : k₁ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : Space3 ↦ x 0) h
    change (if (0 : Fin 3) = 0 then (1 : ℝ) else 0) = 0 at h0
    norm_num at h0
  refine ⟨δ, φ, σ, k₁, hδ, hδle, hk₁, hφ,
    fun _ hs ↦ smoothBlendingWindow_of_nonpos δ hs,
    fun _ hs ↦ smoothBlendingWindow_of_ge hδ hs,
    hφ_symm,
    fun _ ↦ sbump.continuous, hσ_causal, fun k _ ↦ ?_⟩
  obtain ⟨h0, hd0, hode⟩ := historyFourierCoeff_ivp hφ
    (fun _ hs ↦ smoothBlendingWindow_of_nonpos δ hs) hδ hδle
    (fun _ hs ↦ smoothBlendingWindow_of_ge hδ hs) hφ_symm (fun _ ↦ (0 : Space3))
    (fun _ ↦ sbump.continuous) hσ_causal k
  have hduh := historyFourierCoeff_eq_duhamel hφ
    (fun _ hs ↦ smoothBlendingWindow_of_nonpos δ hs) hδ hδle
    (fun _ hs ↦ smoothBlendingWindow_of_ge hδ hs) hφ_symm (fun _ ↦ (0 : Space3))
    (fun _ ↦ sbump.continuous) hσ_causal k (by norm_num : (0 : ℝ) ≤ 3)
  obtain ⟨hevol, _⟩ := historyFourierCoeff_evolution hφ
    (fun _ hs ↦ smoothBlendingWindow_of_nonpos δ hs) hδ hδle
    (fun _ hs ↦ smoothBlendingWindow_of_ge hδ hs) hφ_symm (fun _ ↦ (0 : Space3))
    (fun _ ↦ sbump.continuous) hσ_causal k (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 2 + 1)
  exact ⟨h0, hd0, hode (by norm_num), hduh, hevol⟩

end Papers.arxiv_2511_20824
