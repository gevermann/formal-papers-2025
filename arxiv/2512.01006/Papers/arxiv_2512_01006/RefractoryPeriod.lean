module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wilten Nicola, "The Coupling Strength Is a Scale
Parameter in Threshold Power-Law Reservoirs and Does Not Influence Training Accuracy",
arXiv:2512.01006 (v1), https://arxiv.org/abs/2512.01006. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2512_01006/README.md.
-/

public import Papers.arxiv_2512_01006.Defs

import PaperLib.Analysis.ODE.PeanoDissipative
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Threshold Power-Law Reservoirs with Refractory Periods: Transfer Function and Well-Posedness

This module formalizes threshold power-law recurrent neural networks whose firing rates saturate due
to an absolute refractory period $\tau$, adapting the refractory-period model and rescaling of
Wilten Nicola, *The Coupling Strength Is a Scale Parameter in Threshold Power-Law Reservoirs and
Does Not Influence Training Accuracy* (`arXiv:2512.01006v1`). Asymptotic weak-coupling
and strong-coupling convergence theorems are established in
`Papers.arxiv_2512_01006.RefractoryLimits`.

Given the unrefractory threshold power-law transfer function $f_k(z) = \max(z, 0)^k$, the
refractory-period transfer function is
$$f_{k,\tau}(z) = \frac{f_k(z)}{\tau f_k(z) + 1},$$
driving the $N$-neuron network $\dot{\bm{z}} = -\bm{z} + g_\tau \bm{\omega} f_{k,\tau}(\bm{z})$.
Under the coupling rescaling $\bm{y} = g_\tau^{1/(k-1)} \bm{z}$ ($g_\tau > 0$, $k \ne 1$), the
transformed dynamics take the form
$$\dot{y}_i = -y_i + \sum_{j=1}^N \omega_{ij}
  \frac{f_k(y_j)}{\tau g_\tau^{-k/(k-1)} f_k(y_j) + 1}.$$
We establish transfer-function regularity and asymptotics, coupling-rescaling conjugacy, global
Lipschitz regularity and global existence/uniqueness on $\mathbb{R}$ for $k \ge 1$ ($\tau > 0$),
and unconditional `[0, T]` solution existence for $0 < k \le 1$ ($\tau \ge 0$).

## Main declarations

- **Refractory transfer function and asymptotics**:
  - `Papers.arxiv_2512_01006.refractoryTransfer`: saturating transfer function
    $f_{k,\tau}(z) = f_k(z) / (\tau f_k(z) + 1)$.
  - `Papers.arxiv_2512_01006.refractoryDenom_pos`,
    `Papers.arxiv_2512_01006.refractoryTransfer_nonneg`,
    `Papers.arxiv_2512_01006.refractoryTransfer_lt_inv_tau`,
    `Papers.arxiv_2512_01006.refractoryTransfer_of_nonpos`,
    `Papers.arxiv_2512_01006.refractoryTransfer_zero_tau`,
    `Papers.arxiv_2512_01006.continuous_refractoryTransfer`.
  - `Papers.arxiv_2512_01006.tendsto_refractoryTransfer_atTop`,
    `Papers.arxiv_2512_01006.tendsto_refractoryTransfer_zero`,
    `Papers.arxiv_2512_01006.tendsto_refractoryTransfer_div_thresholdPowerLaw_zero`:
    large-current saturation to $1 / \tau$ ($k > 0$, $\tau > 0$) and small-current asymptotics at
    $z = 0$ ($k > 0$, $\tau \ge 0$).
- **Refractory reservoir ODE, rescaling conjugacy, and well-posedness**:
  - `Papers.arxiv_2512_01006.refractoryFiringRateVec`,
    `Papers.arxiv_2512_01006.refractoryReservoirVecField`,
    `Papers.arxiv_2512_01006.IsRefractoryReservoirSolOn`,
    `Papers.arxiv_2512_01006.IsRefractoryReservoirSol`.
  - `Papers.arxiv_2512_01006.rescaledRefractoryVecField`,
    `Papers.arxiv_2512_01006.rescaledRefractoryVecField_apply_of_pos`,
    `Papers.arxiv_2512_01006.isRefractoryReservoirSolOn_iff_rescaled`.
  - `Papers.arxiv_2512_01006.exists_lipschitzWith_refractoryTransfer`,
    `Papers.arxiv_2512_01006.existsUnique_isRefractoryReservoirSol`: global Lipschitz regularity
    and global existence/uniqueness on $\mathbb{R}$ for $k \ge 1$ and $\tau > 0$.
  - `Papers.arxiv_2512_01006.exists_isRefractoryReservoirSolOn_Icc`: unconditional `[0, T]`
    solution existence for $0 < k \le 1$, $\tau \ge 0$, and $T \ge 0$.

## Source correspondence

- Refractory transfer function `\label{ref4}` and asymptotic remarks (`openwork.tex`, lines
  133–135; Figure 2A, line 231): `Papers.arxiv_2512_01006.refractoryTransfer`,
  `Papers.arxiv_2512_01006.tendsto_refractoryTransfer_atTop`,
  `Papers.arxiv_2512_01006.tendsto_refractoryTransfer_zero`,
  `Papers.arxiv_2512_01006.tendsto_refractoryTransfer_div_thresholdPowerLaw_zero`.
- Refractory reservoir ODE `\label{ref1}` (`openwork.tex`, lines 136–138):
  `Papers.arxiv_2512_01006.refractoryFiringRateVec`,
  `Papers.arxiv_2512_01006.refractoryReservoirVecField`,
  `Papers.arxiv_2512_01006.IsRefractoryReservoirSolOn`,
  `Papers.arxiv_2512_01006.IsRefractoryReservoirSol`,
  `Papers.arxiv_2512_01006.existsUnique_isRefractoryReservoirSol`,
  `Papers.arxiv_2512_01006.exists_isRefractoryReservoirSolOn_Icc`.
- Coupling rescaling (`openwork.tex`, lines 139–143):
  `Papers.arxiv_2512_01006.rescaledRefractoryVecField`,
  `Papers.arxiv_2512_01006.rescaledRefractoryVecField_apply_of_pos`,
  `Papers.arxiv_2512_01006.isRefractoryReservoirSolOn_iff_rescaled`.

## Formalization Notes

On line 135 of `openwork.tex` (`arXiv:2512.01006v1`), the saturation limit $f_\tau(z) \to 1 / \tau$
as $z \to +\infty$ requires $\tau > 0$ (with $k > 0$). See
`Papers.arxiv_2512_01006.RefractoryLimits` and `Papers.arxiv_2512_01006.SupralinearRefractory`
for the formalization notes concerning the weak-coupling limit $g_\tau \to 0^+$ in the supralinear
regime $k > 1$.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2512_01006

/-! ## Refractory Transfer Function and Asymptotics -/

/-- Threshold power-law transfer function with absolute refractory period $\tau$:
$f_{k,\tau}(z) = f_k(z) / (\tau f_k(z) + 1)$. -/
noncomputable def refractoryTransfer (k τ z : ℝ) : ℝ :=
  thresholdPowerLaw k z / (τ * thresholdPowerLaw k z + 1)

/-- Defining formula for `Papers.arxiv_2512_01006.refractoryTransfer`. -/
theorem refractoryTransfer_def (k τ z : ℝ) :
    refractoryTransfer k τ z = thresholdPowerLaw k z / (τ * thresholdPowerLaw k z + 1) :=
  rfl

/-- For nonnegative refractory period $\tau \ge 0$, the denominator $\tau f_k(z) + 1$ of
`Papers.arxiv_2512_01006.refractoryTransfer` is strictly positive everywhere. -/
theorem refractoryDenom_pos {τ : ℝ} (hτ : 0 ≤ τ) (k z : ℝ) :
    0 < τ * thresholdPowerLaw k z + 1 := by
  have h := thresholdPowerLaw_nonneg k z
  positivity

/-- For nonnegative refractory period $\tau \ge 0$,
`Papers.arxiv_2512_01006.refractoryTransfer k τ` is everywhere nonnegative. -/
theorem refractoryTransfer_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (k z : ℝ) :
    0 ≤ refractoryTransfer k τ z :=
  div_nonneg (thresholdPowerLaw_nonneg k z) (refractoryDenom_pos hτ k z).le

/-- For strictly positive refractory period $\tau > 0$,
`Papers.arxiv_2512_01006.refractoryTransfer k τ z` is strictly bounded above by the saturation
rate $1 / \tau$. -/
theorem refractoryTransfer_lt_inv_tau {τ : ℝ} (hτ : 0 < τ) (k z : ℝ) :
    refractoryTransfer k τ z < 1 / τ := by
  rw [refractoryTransfer_def, div_lt_div_iff₀ (refractoryDenom_pos hτ.le k z) hτ]
  linarith

private lemma refractoryTransfer_le_thresholdPowerLaw {τ : ℝ} (hτ : 0 ≤ τ) (k z : ℝ) :
    refractoryTransfer k τ z ≤ thresholdPowerLaw k z := by
  rw [refractoryTransfer_def]
  have hf : 0 ≤ thresholdPowerLaw k z := thresholdPowerLaw_nonneg k z
  exact div_le_self hf (by nlinarith)

@[simp, grind =]
theorem refractoryTransfer_of_nonpos {k τ z : ℝ} (hz : z ≤ 0) :
    refractoryTransfer k τ z = 0 := by
  rw [refractoryTransfer_def, thresholdPowerLaw_of_nonpos hz, zero_div]

@[simp]
theorem refractoryTransfer_zero_tau (k z : ℝ) :
    refractoryTransfer k 0 z = thresholdPowerLaw k z := by
  rw [refractoryTransfer_def, zero_mul, zero_add, div_one]

/-- Continuity of `Papers.arxiv_2512_01006.refractoryTransfer k τ` on $\mathbb{R}$ for $k > 0$
and $\tau \ge 0$. -/
theorem continuous_refractoryTransfer {k τ : ℝ} (hk : 0 < k) (hτ : 0 ≤ τ) :
    Continuous (refractoryTransfer k τ) :=
  (continuous_thresholdPowerLaw hk).div
    ((continuous_const.mul (continuous_thresholdPowerLaw hk)).add continuous_const)
    fun z ↦ (refractoryDenom_pos hτ k z).ne'

/-- Large-current saturation: for $k > 0$ and $\tau > 0$, $f_{k,\tau}(z) \to 1 / \tau$ as
$z \to +\infty$. -/
theorem tendsto_refractoryTransfer_atTop {k τ : ℝ} (hk : 0 < k) (hτ : 0 < τ) :
    Filter.Tendsto (refractoryTransfer k τ) Filter.atTop (nhds (1 / τ)) := by
  have hf_top : Tendsto (thresholdPowerLaw k) atTop atTop := by
    refine (tendsto_rpow_atTop hk).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    exact (thresholdPowerLaw_of_pos hz).symm
  have hrat : Tendsto (fun u : ℝ ↦ u / (τ * u + 1)) atTop (𝓝 (1 / τ)) := by
    have hinv : Tendsto (fun u : ℝ ↦ (τ * (τ * u + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (((tendsto_id.const_mul_atTop hτ).atTop_add tendsto_const_nhds).const_mul_atTop hτ)
    have hsub : Tendsto (fun u : ℝ ↦ 1 / τ - (τ * (τ * u + 1))⁻¹) atTop (𝓝 (1 / τ - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hden : τ * u + 1 ≠ 0 := by positivity
    have hτ_ne : τ ≠ 0 := hτ.ne'
    field_simp
    ring
  exact hrat.comp hf_top

/-- Continuity limit at threshold: for $k > 0$ and $\tau \ge 0$,
$f_{k,\tau}(z) \to f_k(0) = 0$ as $z \to 0$. -/
theorem tendsto_refractoryTransfer_zero {k τ : ℝ} (hk : 0 < k) (hτ : 0 ≤ τ) :
    Filter.Tendsto (refractoryTransfer k τ) (nhds 0) (nhds (thresholdPowerLaw k 0)) := by
  simpa only [refractoryTransfer_of_nonpos le_rfl, thresholdPowerLaw_zero] using
    (continuous_refractoryTransfer hk hτ).tendsto 0

/-- Relative asymptotic equivalence near threshold: for $k > 0$ and $\tau \ge 0$,
$f_{k,\tau}(z) / f_k(z) \to 1$ as $z \to 0^+$. -/
theorem tendsto_refractoryTransfer_div_thresholdPowerLaw_zero {k τ : ℝ} (hk : 0 < k)
    (hτ : 0 ≤ τ) :
    Filter.Tendsto (fun z ↦ refractoryTransfer k τ z / thresholdPowerLaw k z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hcont : ContinuousAt (fun z : ℝ ↦ 1 / (τ * thresholdPowerLaw k z + 1)) 0 := by
    refine continuousAt_const.div ?_ (refractoryDenom_pos hτ k 0).ne'
    exact (continuousAt_const.mul (continuous_thresholdPowerLaw hk).continuousAt).add
      continuousAt_const
  have hlim : Tendsto (fun z : ℝ ↦ 1 / (τ * thresholdPowerLaw k z + 1)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [thresholdPowerLaw_zero, mul_zero, zero_add, div_one] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  have hf_pos : 0 < thresholdPowerLaw k z := by
    rw [thresholdPowerLaw_of_pos hz]
    exact rpow_pos_of_pos hz k
  rw [refractoryTransfer_def, div_right_comm, div_self hf_pos.ne']

/-! ## Refractory Reservoir Vector Field, Rescaling, and Well-Posedness -/

/-- Componentwise refractory firing-rate vector $f_{k,\tau}(\bm{z})_j = f_{k,\tau}(z_j)$ on
$\mathbb{R}^N$. -/
noncomputable def refractoryFiringRateVec (k τ : ℝ) {N : ℕ} (z : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ refractoryTransfer k τ (z j)

/-- Defining formula for `Papers.arxiv_2512_01006.refractoryFiringRateVec`. -/
theorem refractoryFiringRateVec_def (k τ : ℝ) {N : ℕ} (z : Fin N → ℝ) :
    refractoryFiringRateVec k τ z = fun j ↦ refractoryTransfer k τ (z j) := rfl

@[simp, grind =]
theorem refractoryFiringRateVec_apply (k τ : ℝ) {N : ℕ} (z : Fin N → ℝ) (j : Fin N) :
    refractoryFiringRateVec k τ z j = refractoryTransfer k τ (z j) := rfl

@[simp]
theorem refractoryFiringRateVec_zero (k τ : ℝ) {N : ℕ} :
    refractoryFiringRateVec k τ (0 : Fin N → ℝ) = 0 := by ext j; simp

/-- Continuity of `Papers.arxiv_2512_01006.refractoryFiringRateVec k τ` on $\mathbb{R}^N$ for
$k > 0$ and $\tau \ge 0$. -/
theorem continuous_refractoryFiringRateVec {k τ : ℝ} (hk : 0 < k) (hτ : 0 ≤ τ) {N : ℕ} :
    Continuous (refractoryFiringRateVec k τ (N := N)) :=
  continuous_pi fun j ↦ (continuous_refractoryTransfer hk hτ).comp (continuous_apply j)

/-- Autonomous vector field $-\bm{z} + g\,\bm{\omega} f_{k,\tau}(\bm{z})$ of a threshold power-law
reservoir with refractory period $\tau$. -/
noncomputable def refractoryReservoirVecField (k τ g : ℝ) {N : ℕ}
    (ω : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) : Fin N → ℝ :=
  -z + g • (ω *ᵥ refractoryFiringRateVec k τ z)

/-- Defining formula for `Papers.arxiv_2512_01006.refractoryReservoirVecField`. -/
theorem refractoryReservoirVecField_def (k τ g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin N → ℝ) :
    refractoryReservoirVecField k τ g ω z = -z + g • (ω *ᵥ refractoryFiringRateVec k τ z) := rfl

@[simp, grind =]
theorem refractoryReservoirVecField_apply (k τ g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : Fin N → ℝ) (i : Fin N) :
    refractoryReservoirVecField k τ g ω z i =
      -z i + g * ∑ j : Fin N, ω i j * refractoryTransfer k τ (z j) := by
  simp [refractoryReservoirVecField, Matrix.mulVec, dotProduct]

@[simp]
theorem refractoryReservoirVecField_zero (k τ g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) :
    refractoryReservoirVecField k τ g ω 0 = 0 := by ext i; simp

/-- Continuity of `Papers.arxiv_2512_01006.refractoryReservoirVecField k τ g ω` for $k > 0$ and
$\tau \ge 0$. -/
theorem continuous_refractoryReservoirVecField {k τ : ℝ} (hk : 0 < k) (hτ : 0 ≤ τ) (g : ℝ)
    {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (refractoryReservoirVecField k τ g ω) := by
  have hc : Continuous (refractoryTransfer k τ) := continuous_refractoryTransfer hk hτ
  refine continuous_pi fun i ↦ ?_
  simp only [refractoryReservoirVecField_apply]
  fun_prop

/-- Predicate asserting that `z : ℝ → Fin N → ℝ` solves the refractory reservoir ODE
$\dot{\bm{z}} = -\bm{z} + g\,\bm{\omega} f_{k,\tau}(\bm{z})$ within `s : Set ℝ`. -/
def IsRefractoryReservoirSolOn (k τ g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : ℝ → Fin N → ℝ) (s : Set ℝ) : Prop :=
  IsIntegralCurveOn z (fun _ ↦ refractoryReservoirVecField k τ g ω) s

/-- Predicate asserting that `z : ℝ → Fin N → ℝ` globally solves the refractory reservoir ODE
$\dot{\bm{z}} = -\bm{z} + g\,\bm{\omega} f_{k,\tau}(\bm{z})$ on all of $\mathbb{R}$. -/
def IsRefractoryReservoirSol (k τ g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : ℝ → Fin N → ℝ) : Prop :=
  IsIntegralCurve z (fun _ ↦ refractoryReservoirVecField k τ g ω)

/-- Defining equality for `Papers.arxiv_2512_01006.IsRefractoryReservoirSolOn`. -/
theorem isRefractoryReservoirSolOn_def (k τ g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : ℝ → Fin N → ℝ) (s : Set ℝ) :
    IsRefractoryReservoirSolOn k τ g ω z s =
      IsIntegralCurveOn z (fun _ ↦ refractoryReservoirVecField k τ g ω) s := rfl

/-- Defining equality for `Papers.arxiv_2512_01006.IsRefractoryReservoirSol`. -/
theorem isRefractoryReservoirSol_def (k τ g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (z : ℝ → Fin N → ℝ) :
    IsRefractoryReservoirSol k τ g ω z =
      IsIntegralCurve z (fun _ ↦ refractoryReservoirVecField k τ g ω) := rfl

@[simp, grind =]
theorem isRefractoryReservoirSolOn_iff {k τ g : ℝ} {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {z : ℝ → Fin N → ℝ} {s : Set ℝ} :
    IsRefractoryReservoirSolOn k τ g ω z s ↔
      ∀ t ∈ s, HasDerivWithinAt z (refractoryReservoirVecField k τ g ω (z t)) s t := Iff.rfl

@[simp, grind =]
theorem isRefractoryReservoirSol_iff {k τ g : ℝ} {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {z : ℝ → Fin N → ℝ} :
    IsRefractoryReservoirSol k τ g ω z ↔
      ∀ t, HasDerivAt z (refractoryReservoirVecField k τ g ω (z t)) t := Iff.rfl

/-- Every global refractory reservoir solution restricts to a solution on any time subset `s`. -/
theorem IsRefractoryReservoirSol.isRefractoryReservoirSolOn {k τ g : ℝ} {N : ℕ}
    {ω : Matrix (Fin N) (Fin N) ℝ} {z : ℝ → Fin N → ℝ}
    (h : IsRefractoryReservoirSol k τ g ω z) (s : Set ℝ) :
    IsRefractoryReservoirSolOn k τ g ω z s :=
  IsIntegralCurve.isIntegralCurveOn h s

/-- Restriction of a refractory reservoir solution on `s` to a smaller subset `s' ⊆ s`. -/
theorem IsRefractoryReservoirSolOn.mono {k τ g : ℝ} {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    {z : ℝ → Fin N → ℝ} {s s' : Set ℝ}
    (h : IsRefractoryReservoirSolOn k τ g ω z s) (hsub : s' ⊆ s) :
    IsRefractoryReservoirSolOn k τ g ω z s' :=
  IsIntegralCurveOn.mono h hsub

/-- Every refractory reservoir solution on `s` is continuous on `s`. -/
theorem IsRefractoryReservoirSolOn.continuousOn {k τ g : ℝ} {N : ℕ}
    {ω : Matrix (Fin N) (Fin N) ℝ} {z : ℝ → Fin N → ℝ} {s : Set ℝ}
    (h : IsRefractoryReservoirSolOn k τ g ω z s) :
    ContinuousOn z s :=
  IsIntegralCurveOn.continuousOn h

/-- Rescaled refractory reservoir vector field governing $\bm{y} = g^{1/(k-1)} \bm{z}$:
$-\bm{y} + g^{k/(k-1)} \bm{\omega} f_{k,\tau}(g^{-1/(k-1)} \bm{y})$. -/
noncomputable def rescaledRefractoryVecField (k τ g : ℝ) {N : ℕ}
    (ω : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) : Fin N → ℝ :=
  -y + g ^ (k / (k - 1)) • (ω *ᵥ refractoryFiringRateVec k τ (g ^ (-(1 / (k - 1))) • y))

/-- Defining formula for `Papers.arxiv_2512_01006.rescaledRefractoryVecField`. -/
theorem rescaledRefractoryVecField_def (k τ g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) :
    rescaledRefractoryVecField k τ g ω y =
      -y + g ^ (k / (k - 1)) • (ω *ᵥ refractoryFiringRateVec k τ (g ^ (-(1 / (k - 1))) • y)) :=
  rfl

/-- Exact coordinate formula for `Papers.arxiv_2512_01006.rescaledRefractoryVecField` when
$g > 0$ and $k \ne 1$, exhibiting the effective saturation coefficient $\tau g^{-k/(k-1)}$. -/
theorem rescaledRefractoryVecField_apply_of_pos {k g : ℝ} (hg : 0 < g) (hk : k ≠ 1) (τ : ℝ)
    {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) (i : Fin N) :
    rescaledRefractoryVecField k τ g ω y i =
      -y i + ∑ j : Fin N, ω i j *
        (thresholdPowerLaw k (y j) /
          (τ * g ^ (-(k / (k - 1))) * thresholdPowerLaw k (y j) + 1)) := by
  have hk1 : k - 1 ≠ 0 := sub_ne_zero.mpr hk
  have hα_pos : 0 < g ^ (-(1 / (k - 1))) := rpow_pos_of_pos hg _
  have hpow : (g ^ (-(1 / (k - 1)))) ^ k = g ^ (-(k / (k - 1))) := by
    rw [← rpow_mul hg.le]
    congr 1
    field_simp
  have hcancel : g ^ (k / (k - 1)) * g ^ (-(k / (k - 1))) = 1 := by
    rw [← rpow_add hg, add_neg_cancel, rpow_zero]
  simp only [rescaledRefractoryVecField, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, refractoryFiringRateVec_apply, refractoryTransfer_def,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [thresholdPowerLaw_mul_of_pos hα_pos, hpow]
  calc g ^ (k / (k - 1)) *
        (ω i j * (g ^ (-(k / (k - 1))) * thresholdPowerLaw k (y j) /
          (τ * (g ^ (-(k / (k - 1))) * thresholdPowerLaw k (y j)) + 1)))
    _ = ω i j *
        (((g ^ (k / (k - 1)) * g ^ (-(k / (k - 1)))) * thresholdPowerLaw k (y j)) /
          (τ * g ^ (-(k / (k - 1))) * thresholdPowerLaw k (y j) + 1)) := by ring
    _ = ω i j *
        (thresholdPowerLaw k (y j) /
          (τ * g ^ (-(k / (k - 1))) * thresholdPowerLaw k (y j) + 1)) := by
      rw [hcancel, one_mul]

private lemma rescaledRefractoryVecField_smul_of_pos {k g : ℝ} (hg : 0 < g) (hk : k ≠ 1)
    (τ : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) :
    rescaledRefractoryVecField k τ g ω (g ^ (1 / (k - 1)) • z) =
      g ^ (1 / (k - 1)) • refractoryReservoirVecField k τ g ω z := by
  have hk1 : k - 1 ≠ 0 := sub_ne_zero.mpr hk
  have hinv : g ^ (-(1 / (k - 1))) • (g ^ (1 / (k - 1)) • z) = z := by
    rw [smul_smul, ← rpow_add hg, neg_add_cancel, rpow_zero, one_smul]
  have hexp : g ^ (1 / (k - 1)) * g = g ^ (k / (k - 1)) := by
    calc g ^ (1 / (k - 1)) * g = g ^ (1 / (k - 1)) * g ^ (1 : ℝ) := by rw [rpow_one]
      _ = g ^ (1 / (k - 1) + 1) := (rpow_add hg _ _).symm
      _ = g ^ (k / (k - 1)) := by congr 1; field_simp; ring
  rw [rescaledRefractoryVecField_def, refractoryReservoirVecField_def, hinv, smul_add, smul_neg,
    smul_smul, hexp]

/-- Scale conjugacy of the refractory reservoir ODE: for $g > 0$ and $k \ne 1$, a trajectory `z`
solves `Papers.arxiv_2512_01006.IsRefractoryReservoirSolOn k τ g ω z s` if and only if its
rescaled trajectory $t \mapsto g^{1/(k-1)} \bm{z}(t)$ is an integral curve of
`Papers.arxiv_2512_01006.rescaledRefractoryVecField k τ g ω` on `s`. -/
theorem isRefractoryReservoirSolOn_iff_rescaled {k g : ℝ} (hg : 0 < g) (hk : k ≠ 1) (τ : ℝ)
    {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (z : ℝ → Fin N → ℝ) (s : Set ℝ) :
    IsRefractoryReservoirSolOn k τ g ω z s ↔
      IsIntegralCurveOn (fun t ↦ g ^ (1 / (k - 1)) • z t)
        (fun _ ↦ rescaledRefractoryVecField k τ g ω) s := by
  rw [isRefractoryReservoirSolOn_iff]
  change (∀ t ∈ s, HasDerivWithinAt z (refractoryReservoirVecField k τ g ω (z t)) s t) ↔
    ∀ t ∈ s, HasDerivWithinAt (fun t ↦ g ^ (1 / (k - 1)) • z t)
      (rescaledRefractoryVecField k τ g ω (g ^ (1 / (k - 1)) • z t)) s t
  constructor
  · intro hz t ht
    rw [rescaledRefractoryVecField_smul_of_pos hg hk]
    exact (hz t ht).const_smul (g ^ (1 / (k - 1)))
  · intro hy t ht
    have hd := (hy t ht).const_smul (g ^ (-(1 / (k - 1))))
    have hfun : (g ^ (-(1 / (k - 1))) • fun r ↦ g ^ (1 / (k - 1)) • z r) = z := by
      ext r i
      change g ^ (-(1 / (k - 1))) * (g ^ (1 / (k - 1)) * z r i) = z r i
      rw [← mul_assoc, ← rpow_add hg, neg_add_cancel, rpow_zero, one_mul]
    have hval : g ^ (-(1 / (k - 1))) •
        rescaledRefractoryVecField k τ g ω (g ^ (1 / (k - 1)) • z t) =
        refractoryReservoirVecField k τ g ω (z t) := by
      rw [rescaledRefractoryVecField_smul_of_pos hg hk, smul_smul, ← rpow_add hg,
        neg_add_cancel, rpow_zero, one_smul]
    rwa [hfun, hval] at hd

private lemma abs_apply_le_norm {N : ℕ} (x : Fin N → ℝ) (j : Fin N) : |x j| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm x j

private lemma abs_sum_mul_le_matrix_sum {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (i : Fin N)
    {ψ : Fin N → ℝ} {B : ℝ} (hB : 0 ≤ B) (hψ : ∀ j : Fin N, |ψ j| ≤ B) :
    |∑ j : Fin N, ω i j * ψ j| ≤ (∑ i' : Fin N, ∑ j : Fin N, |ω i' j|) * B := by
  calc |∑ j : Fin N, ω i j * ψ j|
    _ ≤ ∑ j : Fin N, |ω i j * ψ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin N, |ω i j| * B := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hψ j) (abs_nonneg _)
    _ = (∑ j : Fin N, |ω i j|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i' : Fin N, ∑ j : Fin N, |ω i' j|) * B :=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i' ↦ ∑ j : Fin N, |ω i' j|)
          (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)) hB

private lemma lipschitzOnWith_vecField_of_lipschitzOnWith {φ : ℝ → ℝ} {Kf : NNReal}
    {I : Set ℝ} (hφ : LipschitzOnWith Kf φ I) (g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    {U : Set (Fin N → ℝ)} (hUI : ∀ x ∈ U, ∀ j : Fin N, x j ∈ I) :
    ∃ L : NNReal,
      LipschitzOnWith L (fun x : Fin N → ℝ ↦ -x + g • (ω *ᵥ fun j ↦ φ (x j))) U := by
  let C : ℝ := 1 + |g| * (Kf : ℝ) * ∑ i : Fin N, ∑ j : Fin N, |ω i j|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨⟨C, hC⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(-x + g • (ω *ᵥ fun j ↦ φ (x j))) - (-y + g • (ω *ᵥ fun j ↦ φ (y j)))‖ ≤ C * ‖x - y‖
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg (x - y)))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  change |(-x i + g * ∑ j, ω i j * φ (x j)) - (-y i + g * ∑ j, ω i j * φ (y j))| ≤ C * ‖x - y‖
  have hsum_diff : (∑ j, ω i j * φ (x j)) - (∑ j, ω i j * φ (y j)) =
      ∑ j, ω i j * (φ (x j) - φ (y j)) :=
    (Finset.sum_sub_distrib _ _).symm.trans (Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm)
  have hsub : (-x i + g * ∑ j, ω i j * φ (x j)) - (-y i + g * ∑ j, ω i j * φ (y j)) =
      -(x i - y i) + g * ∑ j, ω i j * (φ (x j) - φ (y j)) := by
    have hg_diff : g * (∑ j, ω i j * φ (x j)) - g * (∑ j, ω i j * φ (y j)) =
        g * ∑ j, ω i j * (φ (x j) - φ (y j)) := by
      rw [← mul_sub, hsum_diff]
    linarith
  rw [hsub]
  have hxi : |x i - y i| ≤ ‖x - y‖ := abs_apply_le_norm (x - y) i
  have hsum : |∑ j : Fin N, ω i j * (φ (x j) - φ (y j))| ≤
      (∑ i' : Fin N, ∑ j : Fin N, |ω i' j|) * ((Kf : ℝ) * ‖x - y‖) :=
    abs_sum_mul_le_matrix_sum ω i (by positivity) fun j ↦ by
      have hfl := hφ.dist_le_mul (x j) (hUI x hx j) (y j) (hUI y hy j)
      rw [Real.dist_eq, Real.dist_eq] at hfl
      exact hfl.trans (mul_le_mul_of_nonneg_left (abs_apply_le_norm (x - y) j) Kf.2)
  calc |-(x i - y i) + g * ∑ j, ω i j * (φ (x j) - φ (y j))|
    _ ≤ |-(x i - y i)| + |g * ∑ j, ω i j * (φ (x j) - φ (y j))| := abs_add_le _ _
    _ = |x i - y i| + |g| * |∑ j, ω i j * (φ (x j) - φ (y j))| := by rw [abs_neg, abs_mul]
    _ ≤ ‖x - y‖ + |g| * ((∑ i', ∑ j, |ω i' j|) * ((Kf : ℝ) * ‖x - y‖)) := by gcongr
    _ = C * ‖x - y‖ := by dsimp [C]; ring

/-- Global Lipschitz continuity of `Papers.arxiv_2512_01006.refractoryTransfer k τ` on
$\mathbb{R}$ when $k \ge 1$ and $\tau > 0$. -/
theorem exists_lipschitzWith_refractoryTransfer {k τ : ℝ} (hk : 1 ≤ k) (hτ : 0 < τ) :
    ∃ K : NNReal, LipschitzWith K (refractoryTransfer k τ) := by
  rcases hk.eq_or_lt with rfl | hk_gt
  · refine ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [NNReal.coe_one, one_mul, Real.dist_eq, refractoryTransfer_def, refractoryTransfer_def]
    have hdx : 0 < τ * thresholdPowerLaw 1 x + 1 := refractoryDenom_pos hτ.le 1 x
    have hdy : 0 < τ * thresholdPowerLaw 1 y + 1 := refractoryDenom_pos hτ.le 1 y
    have hsub : thresholdPowerLaw 1 x / (τ * thresholdPowerLaw 1 x + 1) -
        thresholdPowerLaw 1 y / (τ * thresholdPowerLaw 1 y + 1) =
        (thresholdPowerLaw 1 x - thresholdPowerLaw 1 y) /
          ((τ * thresholdPowerLaw 1 x + 1) * (τ * thresholdPowerLaw 1 y + 1)) := by
      rw [div_sub_div _ _ hdx.ne' hdy.ne']
      congr 1
      ring
    have hden_ge : 1 ≤ (τ * thresholdPowerLaw 1 x + 1) * (τ * thresholdPowerLaw 1 y + 1) := by
      have hx0 : 0 ≤ τ * thresholdPowerLaw 1 x := mul_nonneg hτ.le (thresholdPowerLaw_nonneg 1 x)
      have hy0 : 0 ≤ τ * thresholdPowerLaw 1 y := mul_nonneg hτ.le (thresholdPowerLaw_nonneg 1 y)
      nlinarith
    rw [hsub, abs_div, abs_of_pos (mul_pos hdx hdy)]
    exact (div_le_self (abs_nonneg _) hden_ge).trans
      (by simpa [Real.dist_eq] using lipschitzWith_one_thresholdPowerLaw_one.dist_le_mul x y)
  · let M : ℝ := max k (k / τ ^ 2)
    have hM_nonneg : 0 ≤ M := le_max_of_le_left (zero_le_one.trans hk_gt.le)
    let K : NNReal := ⟨M, hM_nonneg⟩
    have hderiv (z : ℝ) : HasDerivAt (refractoryTransfer k τ)
        ((k * thresholdPowerLaw (k - 1) z) / (τ * thresholdPowerLaw k z + 1) ^ 2) z := by
      have hf := hasDerivAt_thresholdPowerLaw_of_gt_one hk_gt z
      refine (hf.div ((hf.const_mul τ).add_const 1)
        (refractoryDenom_pos hτ.le k z).ne').congr_deriv ?_
      congr 1
      ring
    have hbound (z : ℝ) :
        ‖(k * thresholdPowerLaw (k - 1) z) / (τ * thresholdPowerLaw k z + 1) ^ 2‖₊ ≤ K := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg
        (div_nonneg (mul_nonneg (zero_le_one.trans hk_gt.le) (thresholdPowerLaw_nonneg _ _))
          (sq_nonneg _))]
      change (k * thresholdPowerLaw (k - 1) z) / (τ * thresholdPowerLaw k z + 1) ^ 2 ≤ M
      by_cases hz : 0 < z
      · rcases le_or_gt z 1 with hz1 | hz1
        · have hf_le : thresholdPowerLaw (k - 1) z ≤ 1 := by
            rw [thresholdPowerLaw_of_pos hz]
            exact (rpow_le_rpow hz.le hz1 (sub_pos.mpr hk_gt).le).trans_eq (one_rpow _)
          have hden_ge : 1 ≤ (τ * thresholdPowerLaw k z + 1) ^ 2 := by
            have h0 : 0 ≤ τ * thresholdPowerLaw k z :=
              mul_nonneg hτ.le (thresholdPowerLaw_nonneg k z)
            nlinarith
          have hnum_nn : 0 ≤ k * thresholdPowerLaw (k - 1) z :=
            mul_nonneg (zero_le_one.trans hk_gt.le) (thresholdPowerLaw_nonneg (k - 1) z)
          calc (k * thresholdPowerLaw (k - 1) z) / (τ * thresholdPowerLaw k z + 1) ^ 2
            _ ≤ k * thresholdPowerLaw (k - 1) z := div_le_self hnum_nn hden_ge
            _ ≤ k * 1 := mul_le_mul_of_nonneg_left hf_le (zero_le_one.trans hk_gt.le)
            _ = k := mul_one k
            _ ≤ M := le_max_left _ _
        · rw [thresholdPowerLaw_of_pos hz, thresholdPowerLaw_of_pos hz]
          have hpow_le : z ^ (k - 1) ≤ (z ^ k) ^ 2 := by
            calc z ^ (k - 1) ≤ z ^ (k + k) :=
                rpow_le_rpow_of_exponent_le hz1.le (by linarith)
              _ = z ^ k * z ^ k := rpow_add hz k k
              _ = (z ^ k) ^ 2 := (sq (z ^ k)).symm
          have hzk_pos : 0 < z ^ k := rpow_pos_of_pos hz k
          have hsq_le : (τ * z ^ k) ^ 2 ≤ (τ * z ^ k + 1) ^ 2 := by nlinarith
          have hden_pos : 0 < (τ * z ^ k + 1) ^ 2 := by positivity
          have hk_nn : 0 ≤ k := zero_le_one.trans hk_gt.le
          have hdiv : (k * z ^ (k - 1)) / (τ * z ^ k + 1) ^ 2 ≤ k / τ ^ 2 := by
            rw [div_le_div_iff₀ hden_pos (sq_pos_of_pos hτ)]
            calc k * z ^ (k - 1) * τ ^ 2
              _ ≤ k * (z ^ k) ^ 2 * τ ^ 2 := by gcongr
              _ = k * (τ * z ^ k) ^ 2 := by ring
              _ ≤ k * (τ * z ^ k + 1) ^ 2 := by gcongr
          exact hdiv.trans (le_max_right _ _)
      · rw [thresholdPowerLaw_of_nonpos (le_of_not_gt hz), mul_zero, zero_div]
        exact hM_nonneg
    refine ⟨K, ?_⟩
    rw [← lipschitzOnWith_univ]
    exact Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le convex_univ
      (fun z _ ↦ (hderiv z).hasDerivWithinAt) fun z _ ↦ hbound z

/-- Global existence and uniqueness on all of $\mathbb{R}$ for the refractory reservoir ODE when
$k \ge 1$ and $\tau > 0$: for every coupling strength $g \in \mathbb{R}$, weight matrix
$\bm{\omega} \in \mathbb{R}^{N \times N}$, and initial state $\bm{z}_0 \in \mathbb{R}^N$, there
exists a unique global solution `z : ℝ → Fin N → ℝ` with `z 0 = z₀`. -/
theorem existsUnique_isRefractoryReservoirSol {k τ : ℝ} (hk : 1 ≤ k) (hτ : 0 < τ) (g : ℝ)
    {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (z₀ : Fin N → ℝ) :
    ∃! z : ℝ → Fin N → ℝ, z 0 = z₀ ∧ IsRefractoryReservoirSol k τ g ω z := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_refractoryTransfer hk hτ
  obtain ⟨L, hL_on⟩ := lipschitzOnWith_vecField_of_lipschitzOnWith (U := univ) (I := univ)
    hK.lipschitzOnWith g ω (fun _ _ _ ↦ mem_univ _)
  have hL : LipschitzWith L (refractoryReservoirVecField k τ g ω) :=
    lipschitzOnWith_univ.mp hL_on
  refine ⟨ODE.globalSolution (refractoryReservoirVecField k τ g ω) hL z₀,
    ⟨ODE.globalSolution_zero _ hL z₀, ODE.hasDerivAt_globalSolution _ hL z₀⟩, ?_⟩
  rintro z ⟨rfl, hz⟩
  exact ODE.eq_globalSolution _ hL hz

private lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {a b t : ℝ} (ht : t ∈ Ico a b)
    (hd : HasDerivWithinAt f v (Icc a b) t) :
    HasDerivWithinAt f v (Ici t) t :=
  hd.mono_of_mem_nhdsWithin <|
    mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, fun _ hs ↦ ⟨ht.1.trans hs.2, hs.1.le⟩⟩

private lemma norm_refractoryReservoirVecField_le {k τ : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1)
    (hτ : 0 ≤ τ) (g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) :
    ‖refractoryReservoirVecField k τ g ω z‖ ≤
      (1 + |g| * ∑ i : Fin N, ∑ j : Fin N, |ω i j|) * ‖z‖ +
        |g| * ∑ i : Fin N, ∑ j : Fin N, |ω i j| := by
  let W : ℝ := |g| * ∑ i : Fin N, ∑ j : Fin N, |ω i j|
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hrhs : 0 ≤ (1 + W) * ‖z‖ + W := by positivity
  refine (pi_norm_le_iff_of_nonneg hrhs).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, refractoryReservoirVecField_apply]
  have hzi : |z i| ≤ ‖z‖ := abs_apply_le_norm z i
  have hsum : |∑ j : Fin N, ω i j * refractoryTransfer k τ (z j)| ≤
      (∑ i' : Fin N, ∑ j : Fin N, |ω i' j|) * (1 + ‖z‖) :=
    abs_sum_mul_le_matrix_sum ω i (by positivity) fun j ↦ by
      rw [abs_of_nonneg (refractoryTransfer_nonneg hτ k (z j))]
      have hzj : |z j| ≤ ‖z‖ := abs_apply_le_norm z j
      exact ((refractoryTransfer_le_thresholdPowerLaw hτ k (z j)).trans
        (thresholdPowerLaw_le_one_add_abs hk₀ hk₁ (z j))).trans (by linarith)
  calc |-z i + g * ∑ j : Fin N, ω i j * refractoryTransfer k τ (z j)|
    _ ≤ |-z i| + |g * ∑ j : Fin N, ω i j * refractoryTransfer k τ (z j)| := abs_add_le _ _
    _ = |z i| + |g| * |∑ j : Fin N, ω i j * refractoryTransfer k τ (z j)| := by
      rw [abs_neg, abs_mul]
    _ ≤ ‖z‖ + |g| * ((∑ i' : Fin N, ∑ j : Fin N, |ω i' j|) * (1 + ‖z‖)) := by gcongr
    _ = (1 + W) * ‖z‖ + W := by dsimp [W]; ring

/-- Unconditional `[0, T]` solution existence for the refractory threshold power-law reservoir ODE
when $0 < k \le 1$ and $\tau \ge 0$: for every coupling strength $g \in \mathbb{R}$, weight matrix
$\bm{\omega} \in \mathbb{R}^{N \times N}$, initial state $\bm{z}_0 \in \mathbb{R}^N$, and horizon
$T \ge 0$, there exists a trajectory `z : ℝ → Fin N → ℝ` with `z 0 = z₀` solving the refractory
reservoir ODE on `[0, T]`. -/
theorem exists_isRefractoryReservoirSolOn_Icc {k τ : ℝ} (hk₀ : 0 < k) (hk₁ : k ≤ 1)
    (hτ : 0 ≤ τ) (g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (z₀ : Fin N → ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ z : ℝ → Fin N → ℝ, z 0 = z₀ ∧ IsRefractoryReservoirSolOn k τ g ω z (Set.Icc 0 T) := by
  let W : ℝ := |g| * ∑ i : Fin N, ∑ j : Fin N, |ω i j|
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let K : ℝ := 1 + W
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let R : ℝ := gronwallBound ‖z₀‖ K W T + 1
  have hgb_mono : Monotone (gronwallBound ‖z₀‖ K W) := gronwallBound_mono (norm_nonneg z₀) hW hK
  have hR_pos : 0 < R := by
    have h0 : ‖z₀‖ ≤ gronwallBound ‖z₀‖ K W T := by simpa [gronwallBound_x0] using hgb_mono hT
    have hnorm : 0 ≤ ‖z₀‖ := norm_nonneg z₀
    dsimp [R]; linarith
  let F : (Fin N → ℝ) → (Fin N → ℝ) :=
    fun z ↦ refractoryReservoirVecField k τ g ω (TauCeti.radialRetraction R z)
  have hF_cont : Continuous F :=
    (continuous_refractoryReservoirVecField hk₀ hτ g ω).comp
      (TauCeti.lipschitzWith_radialRetraction hR_pos.le).continuous
  have hF_le_min (z : Fin N → ℝ) : ‖F z‖ ≤ K * min ‖z‖ R + W := by
    simpa [F, K, W, TauCeti.norm_radialRetraction hR_pos.le] using
      norm_refractoryReservoirVecField_le hk₀.le hk₁ hτ g ω (TauCeti.radialRetraction R z)
  let L : ℝ := K * R + W
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hmul : L * max (T - 0) (0 - 0) ≤ L * T := by rw [sub_zero, sub_self, max_eq_left hT]
  obtain ⟨z, hz_cont, hz0, -, hz_deriv⟩ :=
    ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
      (f := fun _ ↦ F) (x₀ := z₀) ⟨le_rfl, hT⟩ (mul_nonneg hL hT) hL hmul
      (hF_cont.comp continuous_snd).continuousOn
      (fun _ _ x _ ↦ (hF_le_min x).trans
        (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hK) le_rfl))
  have hz_gronwall : ∀ t ∈ Icc (0 : ℝ) T, ‖z t‖ ≤ gronwallBound ‖z₀‖ K W (t - 0) :=
    norm_le_gronwallBound_of_norm_deriv_right_le hz_cont.continuousOn
      (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht (hz_deriv t (Ico_subset_Icc_self ht)))
      (by simp [hz0])
      (fun t _ ↦ (hF_le_min (z t)).trans (by gcongr; exact min_le_left _ _))
  refine ⟨z, hz0, fun t ht ↦ ?_⟩
  have hzt_le : ‖z t‖ ≤ R := by
    have h1 := hz_gronwall t ht
    rw [sub_zero] at h1
    have h2 : gronwallBound ‖z₀‖ K W t ≤ gronwallBound ‖z₀‖ K W T := hgb_mono ht.2
    dsimp [R]; linarith
  have hFz : F (z t) = refractoryReservoirVecField k τ g ω (z t) := by
    dsimp [F]; rw [TauCeti.radialRetraction_of_norm_le hzt_le]
  simpa only [hFz] using hz_deriv t ht

end Papers.arxiv_2512_01006
