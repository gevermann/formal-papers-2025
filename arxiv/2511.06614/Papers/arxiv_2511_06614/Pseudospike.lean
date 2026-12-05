module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyin Wan, George Em Karniadakis, Panos
   Stinis, "From LIF to QIF: Toward Differentiable Spiking Neurons for Scientific Machine
   Learning", arXiv:2511.06614 (v1), https://arxiv.org/abs/2511.06614. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06614.PhaseDynamics
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Pseudospike Dynamics and Smooth Transition Across the Trial Boundary

Formalizes the post-trial pseudospike dynamics of oscillatory QIF neurons beyond a finite trial
duration $T$, the one-shot normalized presynaptic rate-coupling equation, and both value
continuity and exact gradient continuity across the ordinary-to-pseudospike transition at $t = T$.

## Main declarations

- `pseudoRateTransfer`: normalized presynaptic pseudostate transfer map
  $f(V_T, u) = \Phi(V_T + u) / \phi_\Theta$ taking values in $(0, 1)$.
- `pseudoCouplingMap`, `exists_pseudoCoupling_fixedPoint`: one-shot presynaptic coupling
  sum $u = \sum_j w_j \Phi(V_j(T) + u) / \phi_\Theta$ and existence of a self-consistent fixed
  point $u \in [-\sum_j \lvert w_j\rvert, \sum_j \lvert w_j\rvert]$ for every terminal voltage
  vector and weight vector.
- `pseudoSpikeTime`: $k$-th pseudospike time
  $t_{\mathrm{ps}} = T + (k - n_{\mathrm{trial}})\phi_\Theta - H(\phi_T, u)$ and its voltage form
  `pseudoSpikeTime_qifPhase_eq`.
- `tendsto_pseudoSpikeTime_atBot`, `tendsto_pseudoSpikeTime_atTop`: boundary value continuity
  $t_{\mathrm{ps}} \to T$ as $V(T) \to -\infty$ ($n_{\mathrm{trial}} = k$) and as
  $V(T) \to +\infty$ ($n_{\mathrm{trial}} = k - 1$).
- `hasDerivAt_pseudoSpikeTime_param`: exact parameter derivative
  $\partial t_{\mathrm{ps}} / \partial p = -(H_\phi(\phi_T, u)\,\partial\phi_T/\partial p +
  H_u(\phi_T, u)\,\partial u/\partial p)$.
- `tendsto_qifPTCPhiDeriv_qifPhase_atTop`: asymptotic unit slope
  $\lim_{V_T \to +\infty} H_\phi(\Phi(V_T), u) = 1$.
- `ordinaryBoundarySpikeSlope`, `ordinary_boundary_gradient_balance`,
  `tendsto_ordinaryBoundarySpikeSlope_sub_pseudo_atTop`: exact implicit sensitivity identity for
  an ordinary spike crossing the trial boundary $T$ and convergence of the ordinary and
  pseudospike parameter derivatives as $V(T) \to +\infty$.

## Source correspondence

- `manuscript.tex` (`arXiv:2511.06614v1`), Section 3.3.4
  (`\label{eq:psedo-ini}` through `\label{eq:pseudo_r_equation}`) and Section 3.3.5
  (`\label{eq:dtps_general}`, `\label{eq:37}`, and adjacent boundary-transition displays).
-/

public section

namespace Papers.arxiv_2511_06614

open Set Filter
open scoped Topology

/-! ### Normalized Presynaptic Pseudostate Transfer and Fixed-Point Existence -/

/-- Post-trial initial pseudovoltage `V(T) + ∑ j, w j * r j` combining terminal voltage `V_T`
with normalized presynaptic pseudostates `r`. -/
noncomputable def pseudoInitVoltage {ι : Type*} [Fintype ι]
    (V_T : ℝ) (w r : ι → ℝ) : ℝ :=
  V_T + ∑ j, w j * r j

theorem pseudoInitVoltage_def {ι : Type*} [Fintype ι] (V_T : ℝ) (w r : ι → ℝ) :
    pseudoInitVoltage V_T w r = V_T + ∑ j, w j * r j := by
  unfold pseudoInitVoltage; rfl

/-- Normalized presynaptic pseudostate transfer function `f(V_T, u) = Φ(V_T + u) / phiTheta`. -/
noncomputable def pseudoRateTransfer (τₘ I₀ V_T u : ℝ) : ℝ :=
  qifPhase τₘ I₀ (V_T + u) / phiTheta τₘ I₀

theorem pseudoRateTransfer_def (τₘ I₀ V_T u : ℝ) :
    pseudoRateTransfer τₘ I₀ V_T u = qifPhase τₘ I₀ (V_T + u) / phiTheta τₘ I₀ := by
  unfold pseudoRateTransfer; rfl

/-- Every normalized presynaptic pseudostate `pseudoRateTransfer τₘ I₀ V_T u` lies strictly in
`(0, 1)` for `τₘ > 0` and `I₀ > 1 / 4`. -/
theorem pseudoRateTransfer_mem_Ioo {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀) (V_T u : ℝ) :
    pseudoRateTransfer τₘ I₀ V_T u ∈ Ioo 0 1 := by
  have hθ : 0 < phiTheta τₘ I₀ := phiTheta_pos hτ hI
  obtain ⟨h1, h2⟩ := qifPhase_mem_Ioo hτ hI (V_T + u)
  rw [pseudoRateTransfer_def]
  exact ⟨div_pos h1 hθ, (div_lt_one hθ).2 h2⟩

/-- `pseudoRateTransfer τₘ I₀ V_T` is `C^n` smooth on `ℝ` for every `n : ℕ∞`. -/
theorem contDiff_pseudoRateTransfer {n : ℕ∞} (τₘ I₀ V_T : ℝ) :
    ContDiff ℝ n (pseudoRateTransfer τₘ I₀ V_T) := by
  unfold pseudoRateTransfer
  exact ((contDiff_qifPhase τₘ I₀).comp (contDiff_const.add contDiff_id)).div_const _

/-- Total one-shot presynaptic coupling map `U(u) = ∑ j, w j * (Φ(V j + u) / phiTheta)`. -/
noncomputable def pseudoCouplingMap {ι : Type*} [Fintype ι]
    (τₘ I₀ : ℝ) (V_T w : ι → ℝ) (u : ℝ) : ℝ :=
  ∑ j, w j * pseudoRateTransfer τₘ I₀ (V_T j) u

theorem pseudoCouplingMap_def {ι : Type*} [Fintype ι]
    (τₘ I₀ : ℝ) (V_T w : ι → ℝ) (u : ℝ) :
    pseudoCouplingMap τₘ I₀ V_T w u = ∑ j, w j * pseudoRateTransfer τₘ I₀ (V_T j) u := by
  unfold pseudoCouplingMap; rfl

/-- Uniform bound `|pseudoCouplingMap τₘ I₀ V_T w u| ≤ ∑ j, |w j|` for all `u ∈ ℝ`. -/
theorem abs_pseudoCouplingMap_le {ι : Type*} [Fintype ι]
    {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀) (V_T w : ι → ℝ) (u : ℝ) :
    |pseudoCouplingMap τₘ I₀ V_T w u| ≤ ∑ j, |w j| := by
  rw [pseudoCouplingMap_def]
  calc |∑ j, w j * pseudoRateTransfer τₘ I₀ (V_T j) u|
      ≤ ∑ j, |w j * pseudoRateTransfer τₘ I₀ (V_T j) u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |w j| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        obtain ⟨hr0, hr1⟩ := pseudoRateTransfer_mem_Ioo hτ hI (V_T j) u
        rw [abs_mul, abs_of_pos hr0]
        exact mul_le_of_le_one_right (abs_nonneg _) hr1.le

/-- Existence of a self-consistent one-shot presynaptic coupling `u` and normalized rate vector
`r` solving `r_i = Φ(V_i(T) + ∑_j w_j r_j) / phiTheta` and `u = ∑_j w_j r_j`. -/
theorem exists_pseudoCoupling_fixedPoint {ι : Type*} [Fintype ι]
    {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀) (V_T w : ι → ℝ) :
    ∃ (u : ℝ) (r : ι → ℝ),
      |u| ≤ ∑ j, |w j| ∧
      u = ∑ j, w j * r j ∧
      ∀ i, r i = pseudoRateTransfer τₘ I₀ (V_T i) u := by
  let B : ℝ := ∑ j, |w j|
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ abs_nonneg (w j)
  have hcont : Continuous (pseudoCouplingMap τₘ I₀ V_T w) := by
    have hcd : ContDiff ℝ 0 (pseudoCouplingMap τₘ I₀ V_T w) := by
      unfold pseudoCouplingMap
      exact ContDiff.sum fun j _ ↦
        contDiff_const.mul (contDiff_pseudoRateTransfer (n := 0) τₘ I₀ (V_T j))
    exact hcd.continuous
  have hmaps : MapsTo (pseudoCouplingMap τₘ I₀ V_T w) (Icc (-B) B) (Icc (-B) B) := by
    intro u _
    exact abs_le.1 (abs_pseudoCouplingMap_le hτ hI V_T w u)
  obtain ⟨u, hu_mem, hu_fix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo hcont.continuousOn
    (by linarith : -B ≤ B) hmaps
  refine ⟨u, fun i ↦ pseudoRateTransfer τₘ I₀ (V_T i) u, abs_le.2 hu_mem, ?_, fun _ ↦ rfl⟩
  exact hu_fix.symm

/-! ### Pseudospike Time Definition and Boundary Value Continuity -/

/-- `k`-th pseudospike time `T + (k - n_trial) * phiTheta - H(φ_T, u)` after `n_trial` ordinary
spikes prior to trial end `T`. -/
noncomputable def pseudoSpikeTime (τₘ I₀ T : ℝ) (k nTrial : ℤ) (φ_T u : ℝ) : ℝ :=
  T + ((k : ℝ) - (nTrial : ℝ)) * phiTheta τₘ I₀ - qifPTC τₘ I₀ φ_T u

theorem pseudoSpikeTime_def (τₘ I₀ T : ℝ) (k nTrial : ℤ) (φ_T u : ℝ) :
    pseudoSpikeTime τₘ I₀ T k nTrial φ_T u =
      T + ((k : ℝ) - (nTrial : ℝ)) * phiTheta τₘ I₀ - qifPTC τₘ I₀ φ_T u := by
  unfold pseudoSpikeTime; rfl

/-- Evaluated at terminal phase `φ_T = Φ(V_T)`, the pseudospike time simplifies directly to
`T + (k - n_trial) * phiTheta - Φ(V_T + u)` without going through `Φ⁻¹` singularities. -/
theorem pseudoSpikeTime_qifPhase_eq {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (T : ℝ) (k nTrial : ℤ) (V_T u : ℝ) :
    pseudoSpikeTime τₘ I₀ T k nTrial (qifPhase τₘ I₀ V_T) u =
      T + ((k : ℝ) - (nTrial : ℝ)) * phiTheta τₘ I₀ - qifPhase τₘ I₀ (V_T + u) := by
  rw [pseudoSpikeTime_def, qifPTC_def, qifPhase_left_inv hτ hI]

/-- Joint `C^n` smoothness of `(φ_T, u) ↦ pseudoSpikeTime τₘ I₀ T k nTrial φ_T u` on
`(0, phiTheta τₘ I₀) × ℝ`. -/
theorem contDiffOn_pseudoSpikeTime {n : ℕ∞} {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (T : ℝ) (k nTrial : ℤ) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ pseudoSpikeTime τₘ I₀ T k nTrial p.1 p.2)
      (Ioo 0 (phiTheta τₘ I₀) ×ˢ univ) := by
  unfold pseudoSpikeTime
  exact contDiff_const.contDiffOn.sub (contDiffOn_qifPTC hτ hI)

/-- Value continuity from the post-reset side (`V_T → -∞`, `n_trial = k`): when the `k`-th
ordinary spike just occurred before `T` so `V(T) → -∞`, the post-reset formula with `n_trial = k`
tends to `T`. -/
theorem tendsto_pseudoSpikeTime_atBot {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (T : ℝ) (k : ℤ) (u : ℝ) :
    Tendsto (fun V_T : ℝ ↦ pseudoSpikeTime τₘ I₀ T k k (qifPhase τₘ I₀ V_T) u)
      atBot (𝓝 T) := by
  have hfun :
      (fun V_T : ℝ ↦ pseudoSpikeTime τₘ I₀ T k k (qifPhase τₘ I₀ V_T) u) =
      (fun V_T : ℝ ↦ T - qifPhase τₘ I₀ (V_T + u)) := by
    ext V_T
    rw [pseudoSpikeTime_qifPhase_eq hτ hI, sub_self, zero_mul, add_zero]
  rw [hfun]
  have hshift : Tendsto (fun V_T : ℝ ↦ V_T + u) atBot atBot :=
    tendsto_id.atBot_add (tendsto_const_nhds (x := u))
  have hph : Tendsto (fun V_T : ℝ ↦ qifPhase τₘ I₀ (V_T + u)) atBot (𝓝 0) :=
    (tendsto_qifPhase_atBot τₘ hI).comp hshift
  simpa using (tendsto_const_nhds (x := T)).sub hph

/-- Value continuity from the pre-spike side (`V_T → +∞`, `n_trial = k - 1`): when the `k`-th
spike approaches `T` from above so `n_trial = k - 1` and `V(T) → +∞`, the pseudospike time
tends to `T`. -/
theorem tendsto_pseudoSpikeTime_atTop {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (T : ℝ) (k : ℤ) (u : ℝ) :
    Tendsto (fun V_T : ℝ ↦ pseudoSpikeTime τₘ I₀ T k (k - 1) (qifPhase τₘ I₀ V_T) u)
      atTop (𝓝 T) := by
  have hfun :
      (fun V_T : ℝ ↦ pseudoSpikeTime τₘ I₀ T k (k - 1) (qifPhase τₘ I₀ V_T) u) =
      (fun V_T : ℝ ↦ (T + phiTheta τₘ I₀) - qifPhase τₘ I₀ (V_T + u)) := by
    ext V_T
    rw [pseudoSpikeTime_qifPhase_eq hτ hI]
    push_cast
    ring
  rw [hfun]
  have hshift : Tendsto (fun V_T : ℝ ↦ V_T + u) atTop atTop :=
    tendsto_id.atTop_add (tendsto_const_nhds (x := u))
  have hph : Tendsto (fun V_T : ℝ ↦ qifPhase τₘ I₀ (V_T + u)) atTop (𝓝 (phiTheta τₘ I₀)) :=
    (tendsto_qifPhase_atTop τₘ hI).comp hshift
  have hlim := (tendsto_const_nhds (x := T + phiTheta τₘ I₀)).sub hph
  simpa using hlim

/-! ### Gradient Continuity Across the Trial Boundary `t = T` -/

/-- Exact chain-rule derivative of `p ↦ pseudoSpikeTime τₘ I₀ T k nTrial (φ_T p) (u p)` with
respect to any scalar parameter `p` (weight or input spike time):
`∂t_ps / ∂p = -(H_φ(φ_T, u) * ∂φ_T/∂p + H_u(φ_T, u) * ∂u/∂p)`. -/
theorem hasDerivAt_pseudoSpikeTime_param {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (T : ℝ) (k nTrial : ℤ)
    {φ_T u : ℝ → ℝ} {p dφ du : ℝ}
    (hφ_mem : φ_T p ∈ Ioo 0 (phiTheta τₘ I₀))
    (hφ : HasDerivAt φ_T dφ p)
    (hu : HasDerivAt u du p) :
    HasDerivAt (fun q ↦ pseudoSpikeTime τₘ I₀ T k nTrial (φ_T q) (u q))
      (-(qifPTCPhiDeriv τₘ I₀ (φ_T p) (u p) * dφ +
        qifPTCWeightDeriv τₘ I₀ (φ_T p) (u p) * du)) p := by
  have hV : HasDerivAt (qifPhaseInv τₘ I₀ ∘ φ_T)
      ((1 / qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T p))) * dφ) p :=
    HasDerivAt.comp p (hasDerivAt_qifPhaseInv hτ hI hφ_mem) hφ
  have hsum : HasDerivAt (fun q ↦ qifPhaseInv τₘ I₀ (φ_T q) + u q)
      ((1 / qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T p))) * dφ + du) p :=
    hV.add hu
  have hptc : HasDerivAt
      (qifPhase τₘ I₀ ∘ fun q ↦ qifPhaseInv τₘ I₀ (φ_T q) + u q)
      (qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T p) + u p) *
        ((1 / qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T p))) * dφ + du)) p :=
    HasDerivAt.comp p (hasDerivAt_qifPhase τₘ hI (qifPhaseInv τₘ I₀ (φ_T p) + u p)) hsum
  have hsub := (hasDerivAt_const p (T + ((k : ℝ) - (nTrial : ℝ)) * phiTheta τₘ I₀)).sub hptc
  have hval :
      0 - qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T p) + u p) *
        ((1 / qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T p))) * dφ + du) =
      -(qifPTCPhiDeriv τₘ I₀ (φ_T p) (u p) * dφ +
        qifPTCWeightDeriv τₘ I₀ (φ_T p) (u p) * du) := by
    rw [qifPTCPhiDeriv_def, qifPTCWeightDeriv_def]
    ring
  rw [hval] at hsub
  have hfun :
      (fun q ↦ pseudoSpikeTime τₘ I₀ T k nTrial (φ_T q) (u q)) =
      (fun q ↦ (T + ((k : ℝ) - (nTrial : ℝ)) * phiTheta τₘ I₀) -
        qifPhase τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T q) + u q)) := by
    ext q
    rw [pseudoSpikeTime_def, qifPTC_def]
  rw [hfun]
  exact hsub

/-- Asymptotic unit PTC phase-slope `lim_{V_T → +∞} H_φ(Φ(V_T), u) = 1` as the terminal voltage
diverges at the trial boundary. -/
theorem tendsto_qifPTCPhiDeriv_qifPhase_atTop {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (u : ℝ) :
    Tendsto (fun V_T : ℝ ↦ qifPTCPhiDeriv τₘ I₀ (qifPhase τₘ I₀ V_T) u)
      atTop (𝓝 1) := by
  let c : ℝ := I₀ - 1 / 4
  have hinv : Tendsto (fun V : ℝ ↦ V⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hinv_sq : Tendsto (fun V : ℝ ↦ c * (V⁻¹) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa using (hinv.pow 2).const_mul c
  have hnum_lim : Tendsto (fun V : ℝ ↦ c * (V⁻¹) ^ 2 + (1 - (1 / 2 : ℝ) * V⁻¹) ^ 2)
      atTop (𝓝 (1 : ℝ)) := by
    have h1 : Tendsto (fun V : ℝ ↦ (1 - (1 / 2 : ℝ) * V⁻¹) ^ 2) atTop (𝓝 (1 : ℝ)) := by
      have hlin := (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul (1 / 2 : ℝ))
      simpa using hlin.pow 2
    simpa using hinv_sq.add h1
  have hden_lim : Tendsto (fun V : ℝ ↦ c * (V⁻¹) ^ 2 + (1 + (u - 1 / 2) * V⁻¹) ^ 2)
      atTop (𝓝 (1 : ℝ)) := by
    have h1 : Tendsto (fun V : ℝ ↦ (1 + (u - 1 / 2) * V⁻¹) ^ 2) atTop (𝓝 (1 : ℝ)) := by
      have hlin := (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul (u - 1 / 2))
      simpa using hlin.pow 2
    simpa using hinv_sq.add h1
  have hquot : Tendsto
      (fun V : ℝ ↦
        (c * (V⁻¹) ^ 2 + (1 - (1 / 2 : ℝ) * V⁻¹) ^ 2) /
          (c * (V⁻¹) ^ 2 + (1 + (u - 1 / 2) * V⁻¹) ^ 2))
      atTop (𝓝 (1 : ℝ)) := by
    have hdiv := hnum_lim.div hden_lim one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  have hV0 : V ≠ 0 := hV.ne'
  rw [qifPTCPhiDeriv_qifPhase hτ hI V u]
  dsimp [c]
  have hn_eq : (I₀ - 1 / 4) * (V⁻¹) ^ 2 + (1 - 1 / 2 * V⁻¹) ^ 2 =
      ((I₀ - 1 / 4) + (V - 1 / 2) ^ 2) / V ^ 2 := by
    field_simp [hV0]
  have hd_eq : (I₀ - 1 / 4) * (V⁻¹) ^ 2 + (1 + (u - 1 / 2) * V⁻¹) ^ 2 =
      ((I₀ - 1 / 4) + (V + u - 1 / 2) ^ 2) / V ^ 2 := by
    field_simp [hV0]
    ring
  rw [hn_eq, hd_eq, div_div_div_cancel_right₀ (pow_ne_zero 2 hV0)]

/-- Ordinary-side boundary parameter derivative `-(dφ + (H_u / H_φ) * du)` derived by
differentiating the implicit ordinary spike relation
`t_ord(p) = (T - ε(p)) + phiTheta - H(φ_T(p) - ε(p), u(p))` with `ε(p) = T - t_ord(p)`. -/
noncomputable def ordinaryBoundarySpikeSlope (τₘ I₀ φ_T u dφ du : ℝ) : ℝ :=
  -(dφ + (qifPTCWeightDeriv τₘ I₀ φ_T u / qifPTCPhiDeriv τₘ I₀ φ_T u) * du)

theorem ordinaryBoundarySpikeSlope_def (τₘ I₀ φ_T u dφ du : ℝ) :
    ordinaryBoundarySpikeSlope τₘ I₀ φ_T u dφ du =
      -(dφ + (qifPTCWeightDeriv τₘ I₀ φ_T u / qifPTCPhiDeriv τₘ I₀ φ_T u) * du) := by
  unfold ordinaryBoundarySpikeSlope; rfl

/-- Exact implicit differentiation of the boundary ordinary spike balance
`t_ord(q) = t_in(q) + phiTheta - H(φ_T(q) - ε(q), u(q))` with `ε(q) = T - t_ord(q)` at the
transition point `t_ord(p) = T` under the boundary arrival sensitivity
`dt_in / dp = -dε / dp = dt_ord / dp`:
`H_φ(φ_T, u) * dt_ord = -(H_φ(φ_T, u) * dφ + H_u(φ_T, u) * du)` and hence
`dt_ord = ordinaryBoundarySpikeSlope τₘ I₀ (φ_T p) (u p) dφ du`. -/
theorem ordinary_boundary_gradient_balance {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (T : ℝ) {tOrd tIn φ_T u : ℝ → ℝ} {p dtOrd dφ du : ℝ}
    (htT : tOrd p = T)
    (hφ_mem : φ_T p ∈ Ioo 0 (phiTheta τₘ I₀))
    (htOrd : HasDerivAt tOrd dtOrd p)
    (htIn : HasDerivAt tIn dtOrd p)
    (hφ : HasDerivAt φ_T dφ p)
    (hu : HasDerivAt u du p)
    (heq : ∀ᶠ q in 𝓝 p,
      tOrd q = tIn q + phiTheta τₘ I₀ -
        qifPTC τₘ I₀ (φ_T q - (T - tOrd q)) (u q)) :
    dtOrd = ordinaryBoundarySpikeSlope τₘ I₀ (φ_T p) (u p) dφ du := by
  have harg : HasDerivAt (fun q ↦ φ_T q - (T - tOrd q)) (dφ - (0 - dtOrd)) p :=
    hφ.sub ((hasDerivAt_const p T).sub htOrd)
  have harg_mem : φ_T p - (T - tOrd p) ∈ Ioo 0 (phiTheta τₘ I₀) := by
    simpa [htT] using hφ_mem
  have hV : HasDerivAt (qifPhaseInv τₘ I₀ ∘ fun q ↦ φ_T q - (T - tOrd q))
      ((1 / qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T p - (T - tOrd p)))) *
        (dφ - (0 - dtOrd))) p :=
    HasDerivAt.comp p (hasDerivAt_qifPhaseInv hτ hI harg_mem) harg
  have hsum : HasDerivAt (fun q ↦ qifPhaseInv τₘ I₀ (φ_T q - (T - tOrd q)) + u q)
      ((1 / qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T p - (T - tOrd p)))) *
        (dφ - (0 - dtOrd)) + du) p :=
    hV.add hu
  have hptc : HasDerivAt
      (qifPhase τₘ I₀ ∘ fun q ↦ qifPhaseInv τₘ I₀ (φ_T q - (T - tOrd q)) + u q)
      (qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T p - (T - tOrd p)) + u p) *
        ((1 / qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T p - (T - tOrd p)))) *
          (dφ - (0 - dtOrd)) + du)) p :=
    HasDerivAt.comp p
      (hasDerivAt_qifPhase τₘ hI (qifPhaseInv τₘ I₀ (φ_T p - (T - tOrd p)) + u p)) hsum
  have hlead : HasDerivAt (fun q ↦ tIn q + phiTheta τₘ I₀) dtOrd p :=
    htIn.add_const _
  have hrhs0 : HasDerivAt
      (fun q ↦ tIn q + phiTheta τₘ I₀ -
        qifPTC τₘ I₀ (φ_T q - (T - tOrd q)) (u q))
      (dtOrd -
        qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T p - (T - tOrd p)) + u p) *
          ((1 / qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T p - (T - tOrd p)))) *
            (dφ - (0 - dtOrd)) + du)) p := by
    have hsub := hlead.sub hptc
    have hrhs_fun :
        ((fun q ↦ tIn q + phiTheta τₘ I₀) -
          (qifPhase τₘ I₀ ∘ fun q ↦ qifPhaseInv τₘ I₀ (φ_T q - (T - tOrd q)) + u q)) =
        (fun q ↦ tIn q + phiTheta τₘ I₀ -
          qifPTC τₘ I₀ (φ_T q - (T - tOrd q)) (u q)) := by
      ext q
      dsimp [Function.comp_def]
      rw [qifPTC_def]
    rwa [hrhs_fun] at hsub
  have huniq := htOrd.unique (hrhs0.congr_of_eventuallyEq heq)
  rw [htT, sub_self, sub_zero, zero_sub, sub_neg_eq_add] at huniq
  have hHφ_ne : qifPTCPhiDeriv τₘ I₀ (φ_T p) (u p) ≠ 0 :=
    (qifPTCPhiDeriv_pos hτ hI (φ_T p) (u p)).ne'
  have hlin :
      qifPTCPhiDeriv τₘ I₀ (φ_T p) (u p) * dtOrd =
        -(qifPTCPhiDeriv τₘ I₀ (φ_T p) (u p) * dφ +
          qifPTCWeightDeriv τₘ I₀ (φ_T p) (u p) * du) := by
    rw [qifPTCPhiDeriv_def, qifPTCWeightDeriv_def]
    have hmul :
        qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T p) + u p) *
          (1 / qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T p)) * (dφ + dtOrd) + du) =
        (qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T p) + u p) /
          qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T p))) * dφ +
        (qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T p) + u p) /
          qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T p))) * dtOrd +
        qifPhaseDeriv τₘ I₀ (qifPhaseInv τₘ I₀ (φ_T p) + u p) * du := by
      ring
    linarith
  rw [ordinaryBoundarySpikeSlope_def]
  apply mul_left_cancel₀ hHφ_ne
  rw [hlin]
  have hgoal :
      -(qifPTCPhiDeriv τₘ I₀ (φ_T p) (u p) * dφ + qifPTCWeightDeriv τₘ I₀ (φ_T p) (u p) * du) =
      qifPTCPhiDeriv τₘ I₀ (φ_T p) (u p) *
        -(dφ +
          qifPTCWeightDeriv τₘ I₀ (φ_T p) (u p) / qifPTCPhiDeriv τₘ I₀ (φ_T p) (u p) * du) := by
    field_simp [hHφ_ne]
  exact hgoal

/-- Non-vacuity witness for `ordinary_boundary_gradient_balance`: on a concrete suprathreshold
QIF neuron (`τₘ = 1`, `I₀ = 5 / 4`, `T = 2`) with non-constant differentiable trajectories
`φ_T(q) = phiTheta 1 (5 / 4) / 2 + q` and `u(q) = q`, all hypotheses of
`ordinary_boundary_gradient_balance` hold simultaneously. -/
theorem ordinary_boundary_gradient_balance_witness :
    ∃ (tOrd tIn φ_T u : ℝ → ℝ) (dtOrd : ℝ),
      tOrd 0 = (2 : ℝ) ∧
      φ_T 0 ∈ Ioo 0 (phiTheta 1 (5 / 4)) ∧
      HasDerivAt tOrd dtOrd 0 ∧
      HasDerivAt tIn dtOrd 0 ∧
      HasDerivAt φ_T 1 0 ∧
      HasDerivAt u 1 0 ∧
      ∀ᶠ q in 𝓝 (0 : ℝ),
        tOrd q = tIn q + phiTheta 1 (5 / 4) -
          qifPTC 1 (5 / 4) (φ_T q - (2 - tOrd q)) (u q) := by
  have hτ : (0 : ℝ) < 1 := zero_lt_one
  have hI : (1 / 4 : ℝ) < 5 / 4 := by norm_num
  let φ₀ : ℝ := phiTheta 1 (5 / 4) / 2
  let dtOrd : ℝ := ordinaryBoundarySpikeSlope 1 (5 / 4) φ₀ 0 1 1
  let φ_T : ℝ → ℝ := fun q ↦ φ₀ + q
  let u : ℝ → ℝ := fun q ↦ q
  let tOrd : ℝ → ℝ := fun q ↦ 2 + dtOrd * q
  let tIn : ℝ → ℝ := fun q ↦
    tOrd q - phiTheta 1 (5 / 4) + qifPTC 1 (5 / 4) (φ_T q - (2 - tOrd q)) (u q)
  have hφ_mem : φ_T 0 ∈ Ioo 0 (phiTheta 1 (5 / 4)) := by
    have hθ := phiTheta_pos hτ hI
    dsimp [φ_T, φ₀]
    constructor <;> linarith
  have htOrd : HasDerivAt tOrd dtOrd 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul dtOrd).const_add (2 : ℝ)
    simpa [tOrd] using h
  have hφ : HasDerivAt φ_T 1 0 := by
    simpa [φ_T] using (hasDerivAt_id (0 : ℝ)).const_add φ₀
  have hu : HasDerivAt u 1 0 := hasDerivAt_id 0
  have harg : HasDerivAt (fun q ↦ φ_T q - (2 - tOrd q)) (1 - (0 - dtOrd)) 0 :=
    hφ.sub ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub htOrd)
  have harg_mem : φ_T 0 - (2 - tOrd 0) ∈ Ioo 0 (phiTheta 1 (5 / 4)) := by
    simpa [tOrd] using hφ_mem
  have hV : HasDerivAt (qifPhaseInv 1 (5 / 4) ∘ fun q ↦ φ_T q - (2 - tOrd q))
      ((1 / qifPhaseDeriv 1 (5 / 4) (qifPhaseInv 1 (5 / 4) (φ_T 0 - (2 - tOrd 0)))) *
        (1 - (0 - dtOrd))) 0 :=
    HasDerivAt.comp (0 : ℝ) (hasDerivAt_qifPhaseInv hτ hI harg_mem) harg
  have hsum : HasDerivAt (fun q ↦ qifPhaseInv 1 (5 / 4) (φ_T q - (2 - tOrd q)) + u q)
      ((1 / qifPhaseDeriv 1 (5 / 4) (qifPhaseInv 1 (5 / 4) (φ_T 0 - (2 - tOrd 0)))) *
        (1 - (0 - dtOrd)) + 1) 0 :=
    hV.add hu
  have hptc : HasDerivAt
      (qifPhase 1 (5 / 4) ∘ fun q ↦ qifPhaseInv 1 (5 / 4) (φ_T q - (2 - tOrd q)) + u q)
      (qifPhaseDeriv 1 (5 / 4) (qifPhaseInv 1 (5 / 4) (φ_T 0 - (2 - tOrd 0)) + u 0) *
        ((1 / qifPhaseDeriv 1 (5 / 4) (qifPhaseInv 1 (5 / 4) (φ_T 0 - (2 - tOrd 0)))) *
          (1 - (0 - dtOrd)) + 1)) 0 :=
    HasDerivAt.comp (0 : ℝ)
      (hasDerivAt_qifPhase 1 hI (qifPhaseInv 1 (5 / 4) (φ_T 0 - (2 - tOrd 0)) + u 0)) hsum
  have htIn0 := (htOrd.sub_const (phiTheta 1 (5 / 4))).add hptc
  have hHφ_ne : qifPTCPhiDeriv 1 (5 / 4) φ₀ 0 ≠ 0 :=
    (qifPTCPhiDeriv_pos hτ hI φ₀ 0).ne'
  have hslope_zero :
      qifPhaseDeriv 1 (5 / 4) (qifPhaseInv 1 (5 / 4) (φ_T 0 - (2 - tOrd 0)) + u 0) *
        ((1 / qifPhaseDeriv 1 (5 / 4) (qifPhaseInv 1 (5 / 4) (φ_T 0 - (2 - tOrd 0)))) *
          (1 - (0 - dtOrd)) + 1) = 0 := by
    have ht0 : (2 : ℝ) - tOrd 0 = 0 := by simp [tOrd]
    have hφ0 : φ_T 0 = φ₀ := by simp [φ_T]
    have hu0 : u 0 = 0 := rfl
    rw [ht0, sub_zero, hφ0, hu0]
    dsimp [dtOrd]
    rw [ordinaryBoundarySpikeSlope_def, qifPTCPhiDeriv_def, qifPTCWeightDeriv_def] at *
    have hden : qifPhaseDeriv 1 (5 / 4) (qifPhaseInv 1 (5 / 4) φ₀) ≠ 0 :=
      (qifPhaseDeriv_pos hτ hI _).ne'
    have hnum : qifPhaseDeriv 1 (5 / 4) (qifPhaseInv 1 (5 / 4) φ₀ + 0) ≠ 0 :=
      (qifPhaseDeriv_pos hτ hI _).ne'
    field_simp [hden, hnum]
    ring
  rw [hslope_zero, add_zero] at htIn0
  have htIn : HasDerivAt tIn dtOrd 0 := by
    have hfun :
        ((fun q ↦ tOrd q - phiTheta 1 (5 / 4)) +
          (qifPhase 1 (5 / 4) ∘ fun q ↦ qifPhaseInv 1 (5 / 4) (φ_T q - (2 - tOrd q)) + u q)) =
        tIn := by
      ext q
      dsimp [tIn, Function.comp_def]
      rw [qifPTC_def]
    rwa [hfun] at htIn0
  refine ⟨tOrd, tIn, φ_T, u, dtOrd, by simp [tOrd], hφ_mem, htOrd, htIn, hφ, hu, ?_⟩
  refine Eventually.of_forall fun q ↦ ?_
  dsimp [tIn]
  ring

/-- Gradient continuity at the trial boundary `t = T`: as `V_T → +∞`, the difference between
the ordinary-side parameter slope `ordinaryBoundarySpikeSlope` and the pseudospike-side parameter
slope `-(H_φ * dφ + H_u * du)` converges to `0`. -/
theorem tendsto_ordinaryBoundarySpikeSlope_sub_pseudo_atTop
    {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀) (u dφ du : ℝ) :
    Tendsto
      (fun V_T : ℝ ↦
        ordinaryBoundarySpikeSlope τₘ I₀ (qifPhase τₘ I₀ V_T) u dφ du -
          (-(qifPTCPhiDeriv τₘ I₀ (qifPhase τₘ I₀ V_T) u * dφ +
            qifPTCWeightDeriv τₘ I₀ (qifPhase τₘ I₀ V_T) u * du)))
      atTop (𝓝 0) := by
  have hHφ : Tendsto (fun V_T : ℝ ↦ qifPTCPhiDeriv τₘ I₀ (qifPhase τₘ I₀ V_T) u)
      atTop (𝓝 1) :=
    tendsto_qifPTCPhiDeriv_qifPhase_atTop hτ hI u
  have hHu : Tendsto (fun V_T : ℝ ↦ qifPTCWeightDeriv τₘ I₀ (qifPhase τₘ I₀ V_T) u)
      atTop (𝓝 0) := by
    have hfun : (fun V_T : ℝ ↦ qifPTCWeightDeriv τₘ I₀ (qifPhase τₘ I₀ V_T) u) =
        (fun V_T : ℝ ↦ τₘ / ((I₀ - 1 / 4) + (V_T + u - 1 / 2) ^ 2)) := by
      ext V_T
      rw [qifPTCWeightDeriv_def, qifPhase_left_inv hτ hI, qifPhaseDeriv_def]
    rw [hfun]
    have hshift : Tendsto (fun V_T : ℝ ↦ V_T + u - 1 / 2) atTop atTop := by
      have h1 := tendsto_id.atTop_add (tendsto_const_nhds (x := u - 1 / 2))
      exact h1.congr fun V_T ↦ by dsimp; ring
    have hsq : Tendsto (fun V_T : ℝ ↦ (V_T + u - 1 / 2) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hshift
    have hden : Tendsto (fun V_T : ℝ ↦ (I₀ - 1 / 4) + (V_T + u - 1 / 2) ^ 2) atTop atTop :=
      (tendsto_const_nhds (x := I₀ - 1 / 4)).add_atTop hsq
    have hinv := (tendsto_inv_atTop_zero.comp hden).const_mul τₘ
    rw [mul_zero] at hinv
    exact hinv.congr fun V_T ↦ by dsimp; ring
  have h1 : Tendsto
      (fun V_T : ℝ ↦ (qifPTCPhiDeriv τₘ I₀ (qifPhase τₘ I₀ V_T) u - 1) * dφ)
      atTop (𝓝 0) := by
    have hsub := (hHφ.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul_const dφ
    simpa using hsub
  have h2 : Tendsto
      (fun V_T : ℝ ↦
        (1 - 1 / qifPTCPhiDeriv τₘ I₀ (qifPhase τₘ I₀ V_T) u) *
          (qifPTCWeightDeriv τₘ I₀ (qifPhase τₘ I₀ V_T) u * du))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun V_T : ℝ ↦ 1 / qifPTCPhiDeriv τₘ I₀ (qifPhase τₘ I₀ V_T) u)
        atTop (𝓝 1) := by
      have hd := (tendsto_const_nhds (x := (1 : ℝ))).div hHφ one_ne_zero
      rw [div_one] at hd
      exact hd
    have hfac1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have hfac2 : Tendsto (fun V_T : ℝ ↦ qifPTCWeightDeriv τₘ I₀ (qifPhase τₘ I₀ V_T) u * du)
        atTop (𝓝 0) := by
      simpa using hHu.mul_const du
    simpa using hfac1.mul hfac2
  have hsum : Tendsto
      (fun V_T : ℝ ↦
        (qifPTCPhiDeriv τₘ I₀ (qifPhase τₘ I₀ V_T) u - 1) * dφ +
          (1 - 1 / qifPTCPhiDeriv τₘ I₀ (qifPhase τₘ I₀ V_T) u) *
            (qifPTCWeightDeriv τₘ I₀ (qifPhase τₘ I₀ V_T) u * du))
      atTop (𝓝 0) := by
    simpa using h1.add h2
  refine hsum.congr fun V_T ↦ ?_
  rw [ordinaryBoundarySpikeSlope_def]
  have hne : qifPTCPhiDeriv τₘ I₀ (qifPhase τₘ I₀ V_T) u ≠ 0 :=
    (qifPTCPhiDeriv_pos hτ hI _ _).ne'
  field_simp [hne]
  ring

end Papers.arxiv_2511_06614
