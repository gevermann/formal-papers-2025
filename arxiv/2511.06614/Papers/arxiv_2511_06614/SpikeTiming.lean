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

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Smoothness and Exact Sensitivities of Multi-Input Ordinary Spike Times

Formalizes the single-input and multi-input ordinary spike-time maps of an oscillatory QIF
neuron receiving instantaneous delta-coupled synaptic spikes in a fixed arrival order, together
with the recursive pre-jump and post-jump phases $(\xi_k, \psi_k)$ and closed-form partial
derivatives with respect to every synaptic weight and input arrival time.

## Main declarations

- `singleInputSpikeTime`: single-input output spike time
  $t_{\mathrm{sp}}(w, t_i) = t_i + \phi_\Theta - H(\phi_0 + t_i, w)$ and its exact partial
  derivatives (`hasDerivAt_singleInputSpikeTime_weight`, `hasDerivAt_singleInputSpikeTime_time`)
  and joint smoothness (`contDiffOn_singleInputSpikeTime`).
- `qifPrePhase`, `qifPostPhase`: recursive pre-jump phases $\xi_k$ and post-jump phases $\psi_k$
  for $m + 1$ ordered input spikes.
- `multiInputSpikeTime`: multi-input output spike time
  $t_{\mathrm{sp}}(\mathbf{w}, \mathbf{t}) = t_m + \phi_\Theta - \psi_m$.
- `qifStepGain`, `qifPartialProd`: local phase-transition slope $A_k = H_\phi(\xi_k, w_k)$ and
  partial products $P_{a:b} = \prod_{\ell = a}^b A_\ell$.
- `hasDerivAt_multiInputSpikeTime_weight`: chain-rule sensitivity
  $\partial t_{\mathrm{sp}} / \partial w_k = -P_{k+1:m} H_w(\xi_k, w_k)$.
- `hasDerivAt_qifPostPhase_last_time`, `hasDerivAt_multiInputSpikeTime_time`: exact input-time
  sensitivities $\partial \psi_m / \partial t_k = P_{k+1:m} A_k - P_{k+2:m} A_{k+1}$ (with the
  second term zero at $k = m$) and $\partial t_{\mathrm{sp}} / \partial t_k = \delta_{k,m} -
  \partial \psi_m / \partial t_k$.

## Source correspondence

- `manuscript.tex` (`arXiv:2511.06614v1`), Section 3.3.2
  (`\label{eq:tsp_single}`, `\label{eq:tsp_grad}`) and Section 3.3.3
  (`\label{eq:tsp_multi_inputs}` through `\label{eq:dtsp_dtik}`).
-/

public section

namespace Papers.arxiv_2511_06614

open Set Finset

/-! ### Single-Input Ordinary Spike Time and Exact Sensitivities -/

/-- Output spike time `tᵢ + phiTheta τₘ I₀ - qifPTC τₘ I₀ (φ₀ + tᵢ) w` for a single presynaptic
spike of weight `w` arriving at time `tᵢ` from initial phase `φ₀`. -/
noncomputable def singleInputSpikeTime (τₘ I₀ φ₀ w tᵢ : ℝ) : ℝ :=
  tᵢ + phiTheta τₘ I₀ - qifPTC τₘ I₀ (φ₀ + tᵢ) w

theorem singleInputSpikeTime_def (τₘ I₀ φ₀ w tᵢ : ℝ) :
    singleInputSpikeTime τₘ I₀ φ₀ w tᵢ =
      tᵢ + phiTheta τₘ I₀ - qifPTC τₘ I₀ (φ₀ + tᵢ) w := by
  unfold singleInputSpikeTime; rfl

/-- Threshold-crossing balance `phiTheta = H(φ₀ + tᵢ, w) + (t_sp - tᵢ)` for a single input spike. -/
theorem singleInputSpikeTime_threshold_eq (τₘ I₀ φ₀ w tᵢ : ℝ) :
    qifPTC τₘ I₀ (φ₀ + tᵢ) w + (singleInputSpikeTime τₘ I₀ φ₀ w tᵢ - tᵢ) = phiTheta τₘ I₀ := by
  rw [singleInputSpikeTime_def]
  ring

/-- Every single-input output spike occurs strictly after arrival time `tᵢ`. -/
theorem lt_singleInputSpikeTime {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀) (φ₀ w tᵢ : ℝ) :
    tᵢ < singleInputSpikeTime τₘ I₀ φ₀ w tᵢ := by
  rw [singleInputSpikeTime_def]
  have hlt := (qifPTC_mem_Ioo hτ hI (φ₀ + tᵢ) w).2
  linarith

/-- Exact weight sensitivity `∂t_sp / ∂w = -H_w(φ₀ + tᵢ, w)` for a single input spike. -/
theorem hasDerivAt_singleInputSpikeTime_weight (τₘ : ℝ) {I₀ : ℝ} (hI : 1 / 4 < I₀)
    (φ₀ w tᵢ : ℝ) :
    HasDerivAt (fun u ↦ singleInputSpikeTime τₘ I₀ φ₀ u tᵢ)
      (-qifPTCWeightDeriv τₘ I₀ (φ₀ + tᵢ) w) w := by
  have hptc := hasDerivAt_qifPTC_weight τₘ hI (φ₀ + tᵢ) w
  have hsub : HasDerivAt (fun u ↦ (tᵢ + phiTheta τₘ I₀) - qifPTC τₘ I₀ (φ₀ + tᵢ) u)
      (0 - qifPTCWeightDeriv τₘ I₀ (φ₀ + tᵢ) w) w :=
    (hasDerivAt_const w (tᵢ + phiTheta τₘ I₀)).sub hptc
  rw [zero_sub] at hsub
  unfold singleInputSpikeTime
  exact hsub

/-- Exact arrival-time sensitivity `∂t_sp / ∂tᵢ = 1 - H_φ(φ₀ + tᵢ, w)` for a single input spike
arriving while `φ₀ + tᵢ ∈ (0, phiTheta τₘ I₀)`. -/
theorem hasDerivAt_singleInputSpikeTime_time {τₘ I₀ φ₀ w tᵢ : ℝ}
    (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (hφ : φ₀ + tᵢ ∈ Ioo 0 (phiTheta τₘ I₀)) :
    HasDerivAt (fun s ↦ singleInputSpikeTime τₘ I₀ φ₀ w s)
      (1 - qifPTCPhiDeriv τₘ I₀ (φ₀ + tᵢ) w) tᵢ := by
  have hshift : HasDerivAt (fun s : ℝ ↦ φ₀ + s) 1 tᵢ :=
    (hasDerivAt_id tᵢ).const_add φ₀
  have hptc : HasDerivAt ((fun x ↦ qifPTC τₘ I₀ x w) ∘ fun s : ℝ ↦ φ₀ + s)
      (qifPTCPhiDeriv τₘ I₀ (φ₀ + tᵢ) w * 1) tᵢ :=
    HasDerivAt.comp tᵢ (hasDerivAt_qifPTC_phi hτ hI hφ w) hshift
  rw [mul_one] at hptc
  have hlin : HasDerivAt (fun s : ℝ ↦ s + phiTheta τₘ I₀) 1 tᵢ :=
    (hasDerivAt_id tᵢ).add_const (phiTheta τₘ I₀)
  have hsub : HasDerivAt
      (fun s ↦ (s + phiTheta τₘ I₀) - qifPTC τₘ I₀ (φ₀ + s) w)
      (1 - qifPTCPhiDeriv τₘ I₀ (φ₀ + tᵢ) w) tᵢ :=
    hlin.sub hptc
  unfold singleInputSpikeTime
  exact hsub

/-- Joint `C^n` smoothness of `(w, tᵢ) ↦ singleInputSpikeTime τₘ I₀ φ₀ w tᵢ` on the admissible
pre-threshold arrival region `{ (w, tᵢ) | φ₀ + tᵢ ∈ (0, phiTheta τₘ I₀) }`. -/
theorem contDiffOn_singleInputSpikeTime {n : ℕ∞} {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (φ₀ : ℝ) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ singleInputSpikeTime τₘ I₀ φ₀ p.1 p.2)
      {p : ℝ × ℝ | φ₀ + p.2 ∈ Ioo 0 (phiTheta τₘ I₀)} := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | φ₀ + p.2 ∈ Ioo 0 (phiTheta τₘ I₀)}
  have hmap : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ (φ₀ + p.2, p.1)) S :=
    (contDiff_const.add contDiff_snd).prodMk contDiff_fst |>.contDiffOn
  have hptc : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ qifPTC τₘ I₀ (φ₀ + p.2) p.1) S :=
    (contDiffOn_qifPTC hτ hI).comp hmap (fun _ hp ↦ ⟨hp, trivial⟩)
  have hlin : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ p.2 + phiTheta τₘ I₀) S :=
    (contDiff_snd.add contDiff_const).contDiffOn
  unfold singleInputSpikeTime
  exact hlin.sub hptc

/-! ### Recursive Multi-Input Phase Sequence and Partial Products -/

/-- Auxiliary recursion computing the pair `(ξ_k, ψ_k)` of pre-jump and post-jump phases for the
`k`-th spike (0-indexed) in a sequence of arrival times `t : ℕ → ℝ` and weights `w : ℕ → ℝ`. -/
noncomputable def qifPhaseStepAux (τₘ I₀ φ₀ : ℝ) (w t : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 =>
      let ξ₀ := φ₀ + t 0
      (ξ₀, qifPTC τₘ I₀ ξ₀ (w 0))
  | k + 1 =>
      let prev := qifPhaseStepAux τₘ I₀ φ₀ w t k
      let ξ := prev.2 + (t (k + 1) - t k)
      (ξ, qifPTC τₘ I₀ ξ (w (k + 1)))

/-- Pre-jump phase `ξ_k` immediately prior to the `k`-th input spike (`k : Fin (m + 1)`). -/
noncomputable def qifPrePhase {m : ℕ} (τₘ I₀ φ₀ : ℝ)
    (w t : Fin (m + 1) → ℝ) (k : Fin (m + 1)) : ℝ :=
  (qifPhaseStepAux τₘ I₀ φ₀ (fun j ↦ if hj : j < m + 1 then w ⟨j, hj⟩ else 0)
    (fun j ↦ if hj : j < m + 1 then t ⟨j, hj⟩ else 0) k.1).1

/-- Post-jump phase `ψ_k = H(ξ_k, w_k)` immediately after the `k`-th input spike. -/
noncomputable def qifPostPhase {m : ℕ} (τₘ I₀ φ₀ : ℝ)
    (w t : Fin (m + 1) → ℝ) (k : Fin (m + 1)) : ℝ :=
  (qifPhaseStepAux τₘ I₀ φ₀ (fun j ↦ if hj : j < m + 1 then w ⟨j, hj⟩ else 0)
    (fun j ↦ if hj : j < m + 1 then t ⟨j, hj⟩ else 0) k.1).2

@[simp]
theorem qifPrePhase_zero {m : ℕ} (τₘ I₀ φ₀ : ℝ) (w t : Fin (m + 1) → ℝ) :
    qifPrePhase τₘ I₀ φ₀ w t 0 = φ₀ + t 0 := by
  simp [qifPrePhase, qifPhaseStepAux]

@[simp]
theorem qifPostPhase_eq_qifPTC {m : ℕ} (τₘ I₀ φ₀ : ℝ)
    (w t : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    qifPostPhase τₘ I₀ φ₀ w t k = qifPTC τₘ I₀ (qifPrePhase τₘ I₀ φ₀ w t k) (w k) := by
  obtain ⟨kval, hk⟩ := k
  cases kval with
  | zero => simp [qifPostPhase, qifPrePhase, qifPhaseStepAux, hk]
  | succ j => simp [qifPostPhase, qifPrePhase, qifPhaseStepAux, hk]

@[simp]
theorem qifPrePhase_castSucc_succ {m : ℕ} (τₘ I₀ φ₀ : ℝ)
    (w t : Fin (m + 1) → ℝ) (j : Fin m) :
    qifPrePhase τₘ I₀ φ₀ w t j.succ =
      qifPostPhase τₘ I₀ φ₀ w t j.castSucc + (t j.succ - t j.castSucc) := by
  have hj1 : j.1 + 1 < m + 1 := Nat.succ_lt_succ j.2
  have hj0 : j.1 < m + 1 := Nat.lt_succ_of_lt j.2
  have hcs : (⟨j.1, hj0⟩ : Fin (m + 1)) = j.castSucc := Fin.ext rfl
  have hsc : (⟨j.1 + 1, hj1⟩ : Fin (m + 1)) = j.succ := Fin.ext rfl
  unfold qifPrePhase qifPostPhase
  dsimp [qifPhaseStepAux]
  simp only [hj1, hj0, ↓reduceDIte, hcs, hsc]

/-- Multi-input output spike time `t_m + phiTheta τₘ I₀ - ψ_m` after `m + 1` pre-threshold input
spikes. -/
noncomputable def multiInputSpikeTime {m : ℕ} (τₘ I₀ φ₀ : ℝ)
    (w t : Fin (m + 1) → ℝ) : ℝ :=
  t (Fin.last m) + phiTheta τₘ I₀ - qifPostPhase τₘ I₀ φ₀ w t (Fin.last m)

theorem multiInputSpikeTime_def {m : ℕ} (τₘ I₀ φ₀ : ℝ) (w t : Fin (m + 1) → ℝ) :
    multiInputSpikeTime τₘ I₀ φ₀ w t =
      t (Fin.last m) + phiTheta τₘ I₀ - qifPostPhase τₘ I₀ φ₀ w t (Fin.last m) := by
  unfold multiInputSpikeTime; rfl

/-- When `m = 0` (a single input spike), `multiInputSpikeTime` coincides with
`singleInputSpikeTime`. -/
theorem multiInputSpikeTime_zero_eq (τₘ I₀ φ₀ : ℝ) (w t : Fin 1 → ℝ) :
    multiInputSpikeTime τₘ I₀ φ₀ w t = singleInputSpikeTime τₘ I₀ φ₀ (w 0) (t 0) := by
  rw [multiInputSpikeTime_def, singleInputSpikeTime_def]
  have hlast : (Fin.last 0 : Fin 1) = 0 := Fin.ext rfl
  rw [hlast, qifPostPhase_eq_qifPTC, qifPrePhase_zero]

/-- Every multi-input output spike occurs strictly after the last input arrival `t_m`. -/
theorem lt_multiInputSpikeTime {m : ℕ} {τₘ I₀ : ℝ} (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (φ₀ : ℝ) (w t : Fin (m + 1) → ℝ) :
    t (Fin.last m) < multiInputSpikeTime τₘ I₀ φ₀ w t := by
  rw [multiInputSpikeTime_def, qifPostPhase_eq_qifPTC]
  have hlt := (qifPTC_mem_Ioo hτ hI (qifPrePhase τₘ I₀ φ₀ w t (Fin.last m)) (w (Fin.last m))).2
  linarith

/-- Iterated phase transition curve `(H_{w_r} ∘ ⋯ ∘ H_{w_0})(ξ)` for instantaneous bursts with
zero inter-spike elapsed time. -/
noncomputable def iteratedQifPTCAux (τₘ I₀ : ℝ) (w : ℕ → ℝ) (ξ : ℝ) : ℕ → ℝ
  | 0 => qifPTC τₘ I₀ ξ (w 0)
  | j + 1 => qifPTC τₘ I₀ (iteratedQifPTCAux τₘ I₀ w ξ j) (w (j + 1))

/-- Iterated phase transition curve `(H_{w_k} ∘ ⋯ ∘ H_{w_0})(ξ)` indexed by `k : Fin (m + 1)`. -/
noncomputable def iteratedQifPTC {m : ℕ} (τₘ I₀ : ℝ) (w : Fin (m + 1) → ℝ)
    (k : Fin (m + 1)) (ξ : ℝ) : ℝ :=
  iteratedQifPTCAux τₘ I₀ (fun i ↦ if hi : i < m + 1 then w ⟨i, hi⟩ else 0) ξ k.1

/-- When consecutive input arrival times coincide (`t = const`), the recursive post-jump phase
`ψ_k` reduces to the direct PTC composition `(H_{w_k} ∘ ⋯ ∘ H_{w_0})(φ₀ + t₀)`. -/
theorem qifPostPhase_eq_iteratedQifPTC_of_const {m : ℕ} (τₘ I₀ φ₀ : ℝ)
    (w : Fin (m + 1) → ℝ) (t₀ : ℝ) (k : Fin (m + 1)) :
    qifPostPhase τₘ I₀ φ₀ w (fun _ ↦ t₀) k =
      iteratedQifPTC τₘ I₀ w k (φ₀ + t₀) := by
  obtain ⟨kval, hk⟩ := k
  induction kval with
  | zero =>
      have hz : (⟨0, hk⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
      rw [hz, qifPostPhase_eq_qifPTC, qifPrePhase_zero]
      unfold iteratedQifPTC
      dsimp [iteratedQifPTCAux]
  | succ j ih =>
      let rj : Fin m := ⟨j, Nat.lt_of_succ_lt_succ hk⟩
      have hj : j < m + 1 := Nat.lt_of_succ_lt hk
      have hsc : (⟨j + 1, hk⟩ : Fin (m + 1)) = rj.succ := Fin.ext rfl
      have hcs : rj.castSucc = ⟨j, hj⟩ := Fin.ext rfl
      rw [hsc, qifPostPhase_eq_qifPTC, qifPrePhase_castSucc_succ, sub_self, add_zero, hcs, ih hj,
        ← hsc]
      unfold iteratedQifPTC
      dsimp [iteratedQifPTCAux]
      simp [hk]

/-! ### Local Phase-Transition Gains and Partial Products -/

/-- Local phase-transition slope `A_k = H_φ(ξ_k, w_k)` at the `k`-th input arrival, extended by `0`
for indices `k ≥ m + 1` (resolving the boundary index `k + 1 = m + 1` at the last input spike). -/
noncomputable def qifStepGain {m : ℕ} (τₘ I₀ φ₀ : ℝ)
    (w t : Fin (m + 1) → ℝ) (k : ℕ) : ℝ :=
  if hk : k < m + 1 then
    qifPTCPhiDeriv τₘ I₀ (qifPrePhase τₘ I₀ φ₀ w t ⟨k, hk⟩) (w ⟨k, hk⟩)
  else
    0

theorem qifStepGain_of_lt {m : ℕ} (τₘ I₀ φ₀ : ℝ)
    (w t : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    qifStepGain τₘ I₀ φ₀ w t k.1 =
      qifPTCPhiDeriv τₘ I₀ (qifPrePhase τₘ I₀ φ₀ w t k) (w k) := by
  simp [qifStepGain, k.2]

@[simp]
theorem qifStepGain_of_ge {m : ℕ} (τₘ I₀ φ₀ : ℝ)
    (w t : Fin (m + 1) → ℝ) {k : ℕ} (hk : m + 1 ≤ k) :
    qifStepGain τₘ I₀ φ₀ w t k = 0 := by
  have hnot : ¬ k < m + 1 := not_lt.2 hk
  simp [qifStepGain, hnot]

/-- Partial product `P_{a:b} = ∏_{ℓ = a}^b A_ℓ` over `Icc a b` (equal to `1` when `a > b`). -/
noncomputable def qifPartialProd {m : ℕ} (τₘ I₀ φ₀ : ℝ)
    (w t : Fin (m + 1) → ℝ) (a b : ℕ) : ℝ :=
  ∏ ℓ ∈ Finset.Icc a b, qifStepGain τₘ I₀ φ₀ w t ℓ

theorem qifPartialProd_def {m : ℕ} (τₘ I₀ φ₀ : ℝ)
    (w t : Fin (m + 1) → ℝ) (a b : ℕ) :
    qifPartialProd τₘ I₀ φ₀ w t a b =
      ∏ ℓ ∈ Finset.Icc a b, qifStepGain τₘ I₀ φ₀ w t ℓ := by
  unfold qifPartialProd; rfl

@[simp]
theorem qifPartialProd_of_gt {m : ℕ} (τₘ I₀ φ₀ : ℝ)
    (w t : Fin (m + 1) → ℝ) {a b : ℕ} (h : b < a) :
    qifPartialProd τₘ I₀ φ₀ w t a b = 1 := by
  rw [qifPartialProd_def, Finset.Icc_eq_empty (not_le.2 h), Finset.prod_empty]

private theorem qifPartialProd_split_right {m : ℕ} (τₘ I₀ φ₀ : ℝ)
    (w t : Fin (m + 1) → ℝ) {a j : ℕ} (haj : a ≤ j + 1) :
    qifPartialProd τₘ I₀ φ₀ w t a (j + 1) =
      qifPartialProd τₘ I₀ φ₀ w t a j * qifStepGain τₘ I₀ φ₀ w t (j + 1) := by
  rw [qifPartialProd_def, qifPartialProd_def, Finset.prod_Icc_succ_top haj]

/-! ### Prefix Invariance and Chain-Rule Proofs for Multi-Input Sensitivities -/

private theorem qifPhaseStepAux_congr (τₘ I₀ φ₀ : ℝ) {w₁ w₂ t₁ t₂ : ℕ → ℝ} :
    ∀ {r : ℕ}, (∀ i ≤ r, w₁ i = w₂ i) → (∀ i ≤ r, t₁ i = t₂ i) →
      qifPhaseStepAux τₘ I₀ φ₀ w₁ t₁ r = qifPhaseStepAux τₘ I₀ φ₀ w₂ t₂ r
  | 0, hw, ht => by
      simp [qifPhaseStepAux, hw 0 le_rfl, ht 0 le_rfl]
  | r + 1, hw, ht => by
      have ih := qifPhaseStepAux_congr τₘ I₀ φ₀
        (fun i hi ↦ hw i (Nat.le_succ_of_le hi))
        (fun i hi ↦ ht i (Nat.le_succ_of_le hi))
      simp [qifPhaseStepAux, ih, hw (r + 1) le_rfl, ht (r + 1) le_rfl,
        ht r (Nat.le_succ r)]

private theorem qifPrePhase_update_weight_lt {m : ℕ} (τₘ I₀ φ₀ : ℝ)
    (w t : Fin (m + 1) → ℝ) (k r : Fin (m + 1)) (hr : r.1 ≤ k.1) (u : ℝ) :
    qifPrePhase τₘ I₀ φ₀ (Function.update w k u) t r = qifPrePhase τₘ I₀ φ₀ w t r := by
  rcases eq_or_lt_of_le hr with heq | hlt
  · have hrk : r = k := Fin.ext heq
    subst hrk
    obtain ⟨kval, hk⟩ := r
    cases kval with
    | zero =>
        change (qifPhaseStepAux _ _ _ _ _ 0).1 = (qifPhaseStepAux _ _ _ _ _ 0).1
        simp [qifPhaseStepAux]
    | succ j =>
        have ih : qifPhaseStepAux τₘ I₀ φ₀
            (fun i ↦ if hi : i < m + 1 then Function.update w ⟨j + 1, hk⟩ u ⟨i, hi⟩ else 0)
            (fun i ↦ if hi : i < m + 1 then t ⟨i, hi⟩ else 0) j =
          qifPhaseStepAux τₘ I₀ φ₀
            (fun i ↦ if hi : i < m + 1 then w ⟨i, hi⟩ else 0)
            (fun i ↦ if hi : i < m + 1 then t ⟨i, hi⟩ else 0) j := by
          refine qifPhaseStepAux_congr τₘ I₀ φ₀ (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
          split_ifs with hlt_m
          · have hne : (⟨i, hlt_m⟩ : Fin (m + 1)) ≠ ⟨j + 1, hk⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            exact Function.update_of_ne hne u w
          · rfl
        unfold qifPrePhase
        dsimp [qifPhaseStepAux]
        rw [ih]
  · unfold qifPrePhase
    rw [qifPhaseStepAux_congr τₘ I₀ φ₀ (r := r.1)]
    · intro i hi
      split_ifs with hlt_m
      · have hne : (⟨i, hlt_m⟩ : Fin (m + 1)) ≠ k := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        exact Function.update_of_ne hne u w
      · rfl
    · intro _ _; rfl

/-- Exact derivative of every post-jump phase `ψ_r` (`r ≥ k`) with respect to synaptic weight `w_k`
under pre-threshold phase bounds `ξ_ℓ ∈ (0, phiTheta τₘ I₀)`. -/
theorem hasDerivAt_qifPostPhase_weight {m : ℕ} {τₘ I₀ φ₀ : ℝ}
    (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (w t : Fin (m + 1) → ℝ)
    (hξ : ∀ ℓ : Fin (m + 1), qifPrePhase τₘ I₀ φ₀ w t ℓ ∈ Ioo 0 (phiTheta τₘ I₀))
    (k r : Fin (m + 1)) (hkr : k.1 ≤ r.1) :
    HasDerivAt (fun u ↦ qifPostPhase τₘ I₀ φ₀ (Function.update w k u) t r)
      (qifPartialProd τₘ I₀ φ₀ w t (k.1 + 1) r.1 *
        qifPTCWeightDeriv τₘ I₀ (qifPrePhase τₘ I₀ φ₀ w t k) (w k)) (w k) := by
  obtain ⟨rval, hr_lt⟩ := r
  induction rval with
  | zero =>
      have hk0 : k = ⟨0, hr_lt⟩ := Fin.ext (Nat.eq_zero_of_le_zero hkr)
      subst hk0
      have hfun : (fun u ↦ qifPostPhase τₘ I₀ φ₀ (Function.update w ⟨0, hr_lt⟩ u) t ⟨0, hr_lt⟩) =
          (fun u ↦ qifPTC τₘ I₀ (qifPrePhase τₘ I₀ φ₀ w t ⟨0, hr_lt⟩) u) := by
        ext u
        rw [qifPostPhase_eq_qifPTC, qifPrePhase_update_weight_lt _ _ _ _ _ _ _ le_rfl,
          Function.update_self]
      rw [hfun, qifPartialProd_of_gt _ _ _ _ _ (Nat.lt_succ_self 0), one_mul]
      exact hasDerivAt_qifPTC_weight τₘ hI _ (w ⟨0, hr_lt⟩)
  | succ j ih =>
      rcases eq_or_lt_of_le hkr with heq | hlt
      · have hkj : k = ⟨j + 1, hr_lt⟩ := Fin.ext heq
        subst hkj
        have hfun :
            (fun u ↦ qifPostPhase τₘ I₀ φ₀ (Function.update w ⟨j + 1, hr_lt⟩ u) t ⟨j + 1, hr_lt⟩) =
            (fun u ↦ qifPTC τₘ I₀ (qifPrePhase τₘ I₀ φ₀ w t ⟨j + 1, hr_lt⟩) u) := by
          ext u
          rw [qifPostPhase_eq_qifPTC, qifPrePhase_update_weight_lt _ _ _ _ _ _ _ le_rfl,
            Function.update_self]
        rw [hfun, qifPartialProd_of_gt _ _ _ _ _ (Nat.lt_succ_self (j + 1)), one_mul]
        exact hasDerivAt_qifPTC_weight τₘ hI _ (w ⟨j + 1, hr_lt⟩)
      · have hkj_le : k.1 ≤ j := Nat.le_of_lt_succ hlt
        have hj_lt : j < m + 1 := Nat.lt_of_succ_lt hr_lt
        let rj : Fin m := ⟨j, Nat.lt_of_succ_lt_succ hr_lt⟩
        have hprev := ih hj_lt hkj_le
        have hpre_fun :
            (fun u ↦ qifPrePhase τₘ I₀ φ₀ (Function.update w k u) t ⟨j + 1, hr_lt⟩) =
            (fun u ↦ qifPostPhase τₘ I₀ φ₀ (Function.update w k u) t ⟨j, hj_lt⟩ +
              (t rj.succ - t rj.castSucc)) := by
          ext u
          have hstep := qifPrePhase_castSucc_succ τₘ I₀ φ₀ (Function.update w k u) t rj
          have hsc : rj.succ = ⟨j + 1, hr_lt⟩ := Fin.ext rfl
          have hcs : rj.castSucc = ⟨j, hj_lt⟩ := Fin.ext rfl
          rw [← hsc, hstep, hcs]
        have hpre_deriv : HasDerivAt
            (fun u ↦ qifPrePhase τₘ I₀ φ₀ (Function.update w k u) t ⟨j + 1, hr_lt⟩)
            (qifPartialProd τₘ I₀ φ₀ w t (k.1 + 1) j *
              qifPTCWeightDeriv τₘ I₀ (qifPrePhase τₘ I₀ φ₀ w t k) (w k)) (w k) := by
          rw [hpre_fun]
          exact hprev.add_const (t rj.succ - t rj.castSucc)
        have hne : (⟨j + 1, hr_lt⟩ : Fin (m + 1)) ≠ k := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hpost_fun :
            (fun u ↦ qifPostPhase τₘ I₀ φ₀ (Function.update w k u) t ⟨j + 1, hr_lt⟩) =
            ((fun x ↦ qifPTC τₘ I₀ x (w ⟨j + 1, hr_lt⟩)) ∘
              fun u ↦ qifPrePhase τₘ I₀ φ₀ (Function.update w k u) t ⟨j + 1, hr_lt⟩) := by
          ext u
          dsimp [Function.comp_def]
          rw [qifPostPhase_eq_qifPTC, Function.update_of_ne hne]
        have hbase :
            qifPrePhase τₘ I₀ φ₀ (Function.update w k (w k)) t ⟨j + 1, hr_lt⟩ =
              qifPrePhase τₘ I₀ φ₀ w t ⟨j + 1, hr_lt⟩ := by
          rw [Function.update_eq_self]
        have hptc_phi : HasDerivAt (fun x ↦ qifPTC τₘ I₀ x (w ⟨j + 1, hr_lt⟩))
            (qifPTCPhiDeriv τₘ I₀ (qifPrePhase τₘ I₀ φ₀ w t ⟨j + 1, hr_lt⟩) (w ⟨j + 1, hr_lt⟩))
            (qifPrePhase τₘ I₀ φ₀ (Function.update w k (w k)) t ⟨j + 1, hr_lt⟩) := by
          rw [hbase]
          exact hasDerivAt_qifPTC_phi hτ hI (hξ ⟨j + 1, hr_lt⟩) (w ⟨j + 1, hr_lt⟩)
        have hcomp := HasDerivAt.comp (w k) hptc_phi hpre_deriv
        have hprod :
            qifPTCPhiDeriv τₘ I₀ (qifPrePhase τₘ I₀ φ₀ w t ⟨j + 1, hr_lt⟩) (w ⟨j + 1, hr_lt⟩) *
              (qifPartialProd τₘ I₀ φ₀ w t (k.1 + 1) j *
                qifPTCWeightDeriv τₘ I₀ (qifPrePhase τₘ I₀ φ₀ w t k) (w k)) =
            qifPartialProd τₘ I₀ φ₀ w t (k.1 + 1) (j + 1) *
              qifPTCWeightDeriv τₘ I₀ (qifPrePhase τₘ I₀ φ₀ w t k) (w k) := by
          rw [qifPartialProd_split_right τₘ I₀ φ₀ w t (by omega : k.1 + 1 ≤ j + 1),
            qifStepGain_of_lt τₘ I₀ φ₀ w t ⟨j + 1, hr_lt⟩]
          ring
        rw [hpost_fun, ← hprod]
        exact hcomp

/-- Exact chain-rule sensitivity of the multi-input spike time with respect to synaptic weight
`w_k`: `∂t_sp / ∂w_k = -P_{k+1:m} H_w(ξ_k, w_k)`. -/
theorem hasDerivAt_multiInputSpikeTime_weight {m : ℕ} {τₘ I₀ φ₀ : ℝ}
    (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (w t : Fin (m + 1) → ℝ)
    (hξ : ∀ ℓ : Fin (m + 1), qifPrePhase τₘ I₀ φ₀ w t ℓ ∈ Ioo 0 (phiTheta τₘ I₀))
    (k : Fin (m + 1)) :
    HasDerivAt (fun u ↦ multiInputSpikeTime τₘ I₀ φ₀ (Function.update w k u) t)
      (-(qifPartialProd τₘ I₀ φ₀ w t (k.1 + 1) m *
        qifPTCWeightDeriv τₘ I₀ (qifPrePhase τₘ I₀ φ₀ w t k) (w k))) (w k) := by
  have hlast := hasDerivAt_qifPostPhase_weight hτ hI w t hξ k (Fin.last m) (Nat.le_of_lt_succ k.2)
  have hsub : HasDerivAt
      (fun u ↦ (t (Fin.last m) + phiTheta τₘ I₀) -
        qifPostPhase τₘ I₀ φ₀ (Function.update w k u) t (Fin.last m))
      (0 - (qifPartialProd τₘ I₀ φ₀ w t (k.1 + 1) (Fin.last m).1 *
        qifPTCWeightDeriv τₘ I₀ (qifPrePhase τₘ I₀ φ₀ w t k) (w k))) (w k) :=
    (hasDerivAt_const (w k) (t (Fin.last m) + phiTheta τₘ I₀)).sub hlast
  rw [zero_sub] at hsub
  change HasDerivAt
      (fun u ↦ (t (Fin.last m) + phiTheta τₘ I₀) -
        qifPostPhase τₘ I₀ φ₀ (Function.update w k u) t (Fin.last m))
      (-(qifPartialProd τₘ I₀ φ₀ w t (k.1 + 1) (Fin.last m).1 *
        qifPTCWeightDeriv τₘ I₀ (qifPrePhase τₘ I₀ φ₀ w t k) (w k))) (w k)
  exact hsub

/-! ### Exact Input Arrival-Time Sensitivities -/

private theorem qifPostPhase_update_time_lt {m : ℕ} (τₘ I₀ φ₀ : ℝ)
    (w t : Fin (m + 1) → ℝ) (k r : Fin (m + 1)) (hr : r.1 < k.1) (s : ℝ) :
    qifPostPhase τₘ I₀ φ₀ w (Function.update t k s) r = qifPostPhase τₘ I₀ φ₀ w t r := by
  unfold qifPostPhase
  rw [qifPhaseStepAux_congr τₘ I₀ φ₀ (r := r.1)]
  · intro _ _; rfl
  · intro i hi
    split_ifs with hlt_m
    · have hne : (⟨i, hlt_m⟩ : Fin (m + 1)) ≠ k := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      exact Function.update_of_ne hne s t
    · rfl

/-- Exact derivative of every post-jump phase `ψ_r` (`r ≥ k`) with respect to input arrival time
`t_k`:
- when `r = k`, `∂ψ_k / ∂t_k = A_k`;
- when `r ≥ k + 1`, `∂ψ_r / ∂t_k = P_{k+1:r} A_k - P_{k+2:r} A_{k+1}`. -/
theorem hasDerivAt_qifPostPhase_time {m : ℕ} {τₘ I₀ φ₀ : ℝ}
    (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (w t : Fin (m + 1) → ℝ)
    (hξ : ∀ ℓ : Fin (m + 1), qifPrePhase τₘ I₀ φ₀ w t ℓ ∈ Ioo 0 (phiTheta τₘ I₀))
    (k r : Fin (m + 1)) (hkr : k.1 ≤ r.1) :
    HasDerivAt (fun s ↦ qifPostPhase τₘ I₀ φ₀ w (Function.update t k s) r)
      (if r.1 = k.1 then
        qifStepGain τₘ I₀ φ₀ w t k.1
      else
        qifPartialProd τₘ I₀ φ₀ w t (k.1 + 1) r.1 * qifStepGain τₘ I₀ φ₀ w t k.1 -
          qifPartialProd τₘ I₀ φ₀ w t (k.1 + 2) r.1 * qifStepGain τₘ I₀ φ₀ w t (k.1 + 1))
      (t k) := by
  obtain ⟨rval, hr_lt⟩ := r
  induction rval with
  | zero =>
      have hk0 : k = ⟨0, hr_lt⟩ := Fin.ext (Nat.eq_zero_of_le_zero hkr)
      subst hk0
      have hz : (⟨0, hr_lt⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
      rw [ite_eq_left_iff.2 (fun h ↦ (h rfl).elim), qifStepGain_of_lt]
      have hfun :
          (fun s ↦ qifPostPhase τₘ I₀ φ₀ w (Function.update t ⟨0, hr_lt⟩ s) ⟨0, hr_lt⟩) =
          ((fun x ↦ qifPTC τₘ I₀ x (w ⟨0, hr_lt⟩)) ∘ fun s ↦ φ₀ + s) := by
        ext s
        dsimp [Function.comp_def]
        rw [qifPostPhase_eq_qifPTC, qifPrePhase_zero, Function.update_self]
      rw [hfun]
      have hlin : HasDerivAt (fun s : ℝ ↦ φ₀ + s) 1 (t ⟨0, hr_lt⟩) :=
        (hasDerivAt_id (t ⟨0, hr_lt⟩)).const_add φ₀
      have h0 : φ₀ + t ⟨0, hr_lt⟩ = qifPrePhase τₘ I₀ φ₀ w t ⟨0, hr_lt⟩ := by
        rw [hz, qifPrePhase_zero]
      have hptc : HasDerivAt (fun x ↦ qifPTC τₘ I₀ x (w ⟨0, hr_lt⟩))
          (qifPTCPhiDeriv τₘ I₀ (qifPrePhase τₘ I₀ φ₀ w t ⟨0, hr_lt⟩) (w ⟨0, hr_lt⟩))
          (φ₀ + t ⟨0, hr_lt⟩) := by
        rw [h0]
        exact hasDerivAt_qifPTC_phi hτ hI (hξ ⟨0, hr_lt⟩) (w ⟨0, hr_lt⟩)
      have hcomp := HasDerivAt.comp (t ⟨0, hr_lt⟩) hptc hlin
      rwa [mul_one] at hcomp
  | succ j ih =>
      let rj : Fin m := ⟨j, Nat.lt_of_succ_lt_succ hr_lt⟩
      have hj_lt : j < m + 1 := Nat.lt_of_succ_lt hr_lt
      rcases eq_or_lt_of_le hkr with heq | hlt
      · have hkj : k = ⟨j + 1, hr_lt⟩ := Fin.ext heq
        subst hkj
        rw [ite_eq_left_iff.2 (fun h ↦ (h rfl).elim), qifStepGain_of_lt]
        have hne_prev : rj.castSucc ≠ ⟨j + 1, hr_lt⟩ := by
          intro h; have := congrArg Fin.val h; dsimp [rj, Fin.castSucc] at this; omega
        have hpre_fun :
            (fun s ↦ qifPrePhase τₘ I₀ φ₀ w (Function.update t ⟨j + 1, hr_lt⟩ s) ⟨j + 1, hr_lt⟩) =
            (fun s ↦ qifPostPhase τₘ I₀ φ₀ w t rj.castSucc + (s - t rj.castSucc)) := by
          ext s
          have hstep := qifPrePhase_castSucc_succ τₘ I₀ φ₀ w (Function.update t ⟨j + 1, hr_lt⟩ s) rj
          have hprev_inv := qifPostPhase_update_time_lt τₘ I₀ φ₀ w t ⟨j + 1, hr_lt⟩ rj.castSucc
            (by simp [rj, Fin.castSucc]) s
          have hsucc_eq : rj.succ = ⟨j + 1, hr_lt⟩ := Fin.ext rfl
          rw [hsucc_eq] at hstep
          rw [hstep, hprev_inv, Function.update_self, Function.update_of_ne hne_prev]
        have hpre_deriv : HasDerivAt
            (fun s ↦ qifPrePhase τₘ I₀ φ₀ w (Function.update t ⟨j + 1, hr_lt⟩ s) ⟨j + 1, hr_lt⟩)
            1 (t ⟨j + 1, hr_lt⟩) := by
          rw [hpre_fun]
          exact ((hasDerivAt_id (t ⟨j + 1, hr_lt⟩)).sub_const (t rj.castSucc)).const_add
            (qifPostPhase τₘ I₀ φ₀ w t rj.castSucc)
        have hbase :
            qifPrePhase τₘ I₀ φ₀ w
              (Function.update t ⟨j + 1, hr_lt⟩ (t ⟨j + 1, hr_lt⟩)) ⟨j + 1, hr_lt⟩ =
            qifPrePhase τₘ I₀ φ₀ w t ⟨j + 1, hr_lt⟩ := by
          rw [Function.update_eq_self]
        have hptc : HasDerivAt (fun x ↦ qifPTC τₘ I₀ x (w ⟨j + 1, hr_lt⟩))
            (qifPTCPhiDeriv τₘ I₀ (qifPrePhase τₘ I₀ φ₀ w t ⟨j + 1, hr_lt⟩) (w ⟨j + 1, hr_lt⟩))
            (qifPrePhase τₘ I₀ φ₀ w
              (Function.update t ⟨j + 1, hr_lt⟩ (t ⟨j + 1, hr_lt⟩)) ⟨j + 1, hr_lt⟩) := by
          rw [hbase]
          exact hasDerivAt_qifPTC_phi hτ hI (hξ ⟨j + 1, hr_lt⟩) (w ⟨j + 1, hr_lt⟩)
        have hcomp := HasDerivAt.comp (t ⟨j + 1, hr_lt⟩) hptc hpre_deriv
        rw [mul_one] at hcomp
        have hpost_fun :
            (fun s ↦ qifPostPhase τₘ I₀ φ₀ w (Function.update t ⟨j + 1, hr_lt⟩ s) ⟨j + 1, hr_lt⟩) =
            ((fun x ↦ qifPTC τₘ I₀ x (w ⟨j + 1, hr_lt⟩)) ∘
              fun s ↦
                qifPrePhase τₘ I₀ φ₀ w (Function.update t ⟨j + 1, hr_lt⟩ s) ⟨j + 1, hr_lt⟩) := by
          ext s
          exact qifPostPhase_eq_qifPTC τₘ I₀ φ₀ w _ ⟨j + 1, hr_lt⟩
        rw [hpost_fun]
        exact hcomp
      · have hlt' : k.1 < j + 1 := hlt
        have hne_jk : (⟨j + 1, hr_lt⟩ : Fin (m + 1)).1 ≠ k.1 := by
          dsimp; omega
        rw [ite_eq_right_iff.2 (fun h ↦ (hne_jk h).elim)]
        have hkj_le : k.1 ≤ j := Nat.le_of_lt_succ hlt'
        have hprev := ih hj_lt hkj_le
        have hsucc_ne : (⟨j + 1, hr_lt⟩ : Fin (m + 1)) ≠ k := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hbase :
            qifPrePhase τₘ I₀ φ₀ w (Function.update t k (t k)) ⟨j + 1, hr_lt⟩ =
              qifPrePhase τₘ I₀ φ₀ w t ⟨j + 1, hr_lt⟩ := by
          rw [Function.update_eq_self]
        have hptc : HasDerivAt (fun x ↦ qifPTC τₘ I₀ x (w ⟨j + 1, hr_lt⟩))
            (qifPTCPhiDeriv τₘ I₀ (qifPrePhase τₘ I₀ φ₀ w t ⟨j + 1, hr_lt⟩) (w ⟨j + 1, hr_lt⟩))
            (qifPrePhase τₘ I₀ φ₀ w (Function.update t k (t k)) ⟨j + 1, hr_lt⟩) := by
          rw [hbase]
          exact hasDerivAt_qifPTC_phi hτ hI (hξ ⟨j + 1, hr_lt⟩) (w ⟨j + 1, hr_lt⟩)
        have hpost_fun :
            (fun s ↦ qifPostPhase τₘ I₀ φ₀ w (Function.update t k s) ⟨j + 1, hr_lt⟩) =
            ((fun x ↦ qifPTC τₘ I₀ x (w ⟨j + 1, hr_lt⟩)) ∘
              fun s ↦ qifPrePhase τₘ I₀ φ₀ w (Function.update t k s) ⟨j + 1, hr_lt⟩) := by
          ext s
          exact qifPostPhase_eq_qifPTC τₘ I₀ φ₀ w _ ⟨j + 1, hr_lt⟩
        rcases eq_or_lt_of_le hkj_le with hjk_eq | hjk_lt
        · have hcast_eq : rj.castSucc = k := Fin.ext hjk_eq.symm
          have hpre_fun :
              (fun s ↦ qifPrePhase τₘ I₀ φ₀ w (Function.update t k s) ⟨j + 1, hr_lt⟩) =
              (fun s ↦ qifPostPhase τₘ I₀ φ₀ w (Function.update t k s) ⟨j, hj_lt⟩ +
                (t ⟨j + 1, hr_lt⟩ - s)) := by
            ext s
            have hstep := qifPrePhase_castSucc_succ τₘ I₀ φ₀ w (Function.update t k s) rj
            have hsucc_eq : rj.succ = ⟨j + 1, hr_lt⟩ := Fin.ext rfl
            have hcs_eq : rj.castSucc = ⟨j, hj_lt⟩ := Fin.ext rfl
            rw [hsucc_eq] at hstep
            rw [hstep, hcast_eq, Function.update_of_ne hsucc_ne, Function.update_self,
              ← hcast_eq, hcs_eq]
          have hprev' : HasDerivAt
              (fun s ↦ qifPostPhase τₘ I₀ φ₀ w (Function.update t k s) ⟨j, hj_lt⟩)
              (qifStepGain τₘ I₀ φ₀ w t k.1) (t k) := by
            have hj_eq : (⟨j, hj_lt⟩ : Fin (m + 1)).1 = k.1 := hjk_eq.symm
            rwa [ite_eq_left_iff.2 (fun h ↦ (h hj_eq).elim)] at hprev
          have hlin : HasDerivAt (fun s : ℝ ↦ t ⟨j + 1, hr_lt⟩ - s) (0 - 1) (t k) :=
            (hasDerivAt_const (t k) (t ⟨j + 1, hr_lt⟩)).sub (hasDerivAt_id (t k))
          have hpre_deriv : HasDerivAt
              (fun s ↦ qifPrePhase τₘ I₀ φ₀ w (Function.update t k s) ⟨j + 1, hr_lt⟩)
              (qifStepGain τₘ I₀ φ₀ w t k.1 - 1) (t k) := by
            rw [hpre_fun]
            have hsum := hprev'.add hlin
            have heq_d : qifStepGain τₘ I₀ φ₀ w t k.1 + (0 - 1) =
                qifStepGain τₘ I₀ φ₀ w t k.1 - 1 := by ring
            rwa [heq_d] at hsum
          have hcomp := HasDerivAt.comp (t k) hptc hpre_deriv
          have hval :
              qifPTCPhiDeriv τₘ I₀ (qifPrePhase τₘ I₀ φ₀ w t ⟨j + 1, hr_lt⟩) (w ⟨j + 1, hr_lt⟩) *
                (qifStepGain τₘ I₀ φ₀ w t k.1 - 1) =
              qifPartialProd τₘ I₀ φ₀ w t (k.1 + 1) (j + 1) * qifStepGain τₘ I₀ φ₀ w t k.1 -
                qifPartialProd τₘ I₀ φ₀ w t (k.1 + 2) (j + 1) *
                  qifStepGain τₘ I₀ φ₀ w t (k.1 + 1) := by
            subst hjk_eq
            rw [qifPartialProd_def, Finset.Icc_self, Finset.prod_singleton,
              qifPartialProd_of_gt _ _ _ _ _ (by omega : k.1 + 1 < k.1 + 2),
              qifStepGain_of_lt τₘ I₀ φ₀ w t ⟨k.1 + 1, hr_lt⟩]
            ring
          rw [hpost_fun, ← hval]
          exact hcomp
        · have hcast_ne : rj.castSucc ≠ k := by
            intro h; have := congrArg Fin.val h; dsimp [rj, Fin.castSucc] at this; omega
          have hpre_fun :
              (fun s ↦ qifPrePhase τₘ I₀ φ₀ w (Function.update t k s) ⟨j + 1, hr_lt⟩) =
              (fun s ↦ qifPostPhase τₘ I₀ φ₀ w (Function.update t k s) ⟨j, hj_lt⟩ +
                (t ⟨j + 1, hr_lt⟩ - t ⟨j, hj_lt⟩)) := by
            ext s
            have hstep := qifPrePhase_castSucc_succ τₘ I₀ φ₀ w (Function.update t k s) rj
            have hsucc_eq : rj.succ = ⟨j + 1, hr_lt⟩ := Fin.ext rfl
            have hcs_eq : rj.castSucc = ⟨j, hj_lt⟩ := Fin.ext rfl
            rw [hsucc_eq] at hstep
            rw [hstep, Function.update_of_ne hsucc_ne, Function.update_of_ne hcast_ne, hcs_eq]
          have hjk_ne : (⟨j, hj_lt⟩ : Fin (m + 1)).1 ≠ k.1 := by dsimp; omega
          have hprev' : HasDerivAt
              (fun s ↦ qifPostPhase τₘ I₀ φ₀ w (Function.update t k s) ⟨j, hj_lt⟩)
              (qifPartialProd τₘ I₀ φ₀ w t (k.1 + 1) j * qifStepGain τₘ I₀ φ₀ w t k.1 -
                qifPartialProd τₘ I₀ φ₀ w t (k.1 + 2) j * qifStepGain τₘ I₀ φ₀ w t (k.1 + 1))
              (t k) := by
            rwa [ite_eq_right_iff.2 (fun h ↦ (hjk_ne h).elim)] at hprev
          have hpre_deriv : HasDerivAt
              (fun s ↦ qifPrePhase τₘ I₀ φ₀ w (Function.update t k s) ⟨j + 1, hr_lt⟩)
              (qifPartialProd τₘ I₀ φ₀ w t (k.1 + 1) j * qifStepGain τₘ I₀ φ₀ w t k.1 -
                qifPartialProd τₘ I₀ φ₀ w t (k.1 + 2) j * qifStepGain τₘ I₀ φ₀ w t (k.1 + 1))
              (t k) := by
            rw [hpre_fun]
            exact hprev'.add_const (t ⟨j + 1, hr_lt⟩ - t ⟨j, hj_lt⟩)
          have hcomp := HasDerivAt.comp (t k) hptc hpre_deriv
          have hval :
              qifPTCPhiDeriv τₘ I₀ (qifPrePhase τₘ I₀ φ₀ w t ⟨j + 1, hr_lt⟩) (w ⟨j + 1, hr_lt⟩) *
                (qifPartialProd τₘ I₀ φ₀ w t (k.1 + 1) j * qifStepGain τₘ I₀ φ₀ w t k.1 -
                  qifPartialProd τₘ I₀ φ₀ w t (k.1 + 2) j * qifStepGain τₘ I₀ φ₀ w t (k.1 + 1)) =
              qifPartialProd τₘ I₀ φ₀ w t (k.1 + 1) (j + 1) * qifStepGain τₘ I₀ φ₀ w t k.1 -
                qifPartialProd τₘ I₀ φ₀ w t (k.1 + 2) (j + 1) *
                  qifStepGain τₘ I₀ φ₀ w t (k.1 + 1) := by
            rw [qifPartialProd_split_right τₘ I₀ φ₀ w t (by omega : k.1 + 1 ≤ j + 1),
              qifPartialProd_split_right τₘ I₀ φ₀ w t (by omega : k.1 + 2 ≤ j + 1),
              qifStepGain_of_lt τₘ I₀ φ₀ w t ⟨j + 1, hr_lt⟩]
            ring
          rw [hpost_fun, ← hval]
          exact hcomp

/-- Unified terminal-phase derivative `∂ψ_m / ∂t_k = P_{k+1:m} A_k - P_{k+2:m} A_{k+1}` valid for
all `k : Fin (m + 1)` under the boundary convention `A_{m+1} = 0` (`qifStepGain_of_ge`). -/
theorem hasDerivAt_qifPostPhase_last_time {m : ℕ} {τₘ I₀ φ₀ : ℝ}
    (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (w t : Fin (m + 1) → ℝ)
    (hξ : ∀ ℓ : Fin (m + 1), qifPrePhase τₘ I₀ φ₀ w t ℓ ∈ Ioo 0 (phiTheta τₘ I₀))
    (k : Fin (m + 1)) :
    HasDerivAt (fun s ↦ qifPostPhase τₘ I₀ φ₀ w (Function.update t k s) (Fin.last m))
      (qifPartialProd τₘ I₀ φ₀ w t (k.1 + 1) m * qifStepGain τₘ I₀ φ₀ w t k.1 -
        qifPartialProd τₘ I₀ φ₀ w t (k.1 + 2) m * qifStepGain τₘ I₀ φ₀ w t (k.1 + 1))
      (t k) := by
  have h := hasDerivAt_qifPostPhase_time hτ hI w t hξ k (Fin.last m) (Nat.le_of_lt_succ k.2)
  have hval :
      (if (Fin.last m).1 = k.1 then
        qifStepGain τₘ I₀ φ₀ w t k.1
      else
        qifPartialProd τₘ I₀ φ₀ w t (k.1 + 1) (Fin.last m).1 * qifStepGain τₘ I₀ φ₀ w t k.1 -
          qifPartialProd τₘ I₀ φ₀ w t (k.1 + 2) (Fin.last m).1 *
            qifStepGain τₘ I₀ φ₀ w t (k.1 + 1)) =
      qifPartialProd τₘ I₀ φ₀ w t (k.1 + 1) m * qifStepGain τₘ I₀ φ₀ w t k.1 -
        qifPartialProd τₘ I₀ φ₀ w t (k.1 + 2) m * qifStepGain τₘ I₀ φ₀ w t (k.1 + 1) := by
    change (if m = k.1 then _ else _) = _
    split_ifs with hmk
    · rw [← hmk, qifPartialProd_of_gt _ _ _ _ _ (Nat.lt_succ_self m),
        qifStepGain_of_ge _ _ _ _ _ le_rfl]
      ring
    · rfl
  rwa [hval] at h

/-- Exact multi-input arrival-time sensitivity
`∂t_sp / ∂t_k = δ_{k,m} - (P_{k+1:m} A_k - P_{k+2:m} A_{k+1})` (with `A_{m+1} = 0`). -/
theorem hasDerivAt_multiInputSpikeTime_time {m : ℕ} {τₘ I₀ φ₀ : ℝ}
    (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (w t : Fin (m + 1) → ℝ)
    (hξ : ∀ ℓ : Fin (m + 1), qifPrePhase τₘ I₀ φ₀ w t ℓ ∈ Ioo 0 (phiTheta τₘ I₀))
    (k : Fin (m + 1)) :
    HasDerivAt (fun s ↦ multiInputSpikeTime τₘ I₀ φ₀ w (Function.update t k s))
      ((if k = Fin.last m then (1 : ℝ) else 0) -
        (qifPartialProd τₘ I₀ φ₀ w t (k.1 + 1) m * qifStepGain τₘ I₀ φ₀ w t k.1 -
          qifPartialProd τₘ I₀ φ₀ w t (k.1 + 2) m * qifStepGain τₘ I₀ φ₀ w t (k.1 + 1)))
      (t k) := by
  have hlast := hasDerivAt_qifPostPhase_last_time hτ hI w t hξ k
  have hlead : HasDerivAt
      (fun s ↦ Function.update t k s (Fin.last m) + phiTheta τₘ I₀)
      (if k = Fin.last m then (1 : ℝ) else 0) (t k) := by
    by_cases hk : k = Fin.last m
    · subst hk
      rw [ite_eq_left_iff.2 (fun h ↦ (h rfl).elim)]
      have hfun : (fun s ↦ Function.update t (Fin.last m) s (Fin.last m) + phiTheta τₘ I₀) =
          (fun s ↦ s + phiTheta τₘ I₀) := by
        ext s; rw [Function.update_self]
      rw [hfun]
      exact (hasDerivAt_id _).add_const _
    · have hne : Fin.last m ≠ k := Ne.symm hk
      rw [ite_eq_right_iff.2 (fun h ↦ (hk h).elim)]
      have hfun : (fun s ↦ Function.update t k s (Fin.last m) + phiTheta τₘ I₀) =
          (fun _ ↦ t (Fin.last m) + phiTheta τₘ I₀) := by
        ext s; rw [Function.update_of_ne hne]
      rw [hfun]
      exact hasDerivAt_const _ _
  have hsub := hlead.sub hlast
  unfold multiInputSpikeTime
  exact hsub

/-- Errata counterexample for the last-spike arrival sensitivity at `m = 1` (`Fin 1`): if any
nonzero value `a₁ ≠ 0` is substituted for the out-of-range term `A_{m+1}` when `k = m`, the
resulting expression `P_{m+1:m} A_m - P_{m+2:m} A_{m+1} = A_m - a₁` strictly disagrees with the
actual derivative `A_m` of `ψ_m`. -/
theorem multiInput_last_index_errata_counterexample {τₘ I₀ φ₀ : ℝ}
    (hτ : 0 < τₘ) (hI : 1 / 4 < I₀)
    (w t : Fin 1 → ℝ)
    (hξ : ∀ ℓ : Fin 1, qifPrePhase τₘ I₀ φ₀ w t ℓ ∈ Ioo 0 (phiTheta τₘ I₀))
    {a₁ : ℝ} (ha₁ : a₁ ≠ 0) :
    ¬ HasDerivAt (fun s ↦ qifPostPhase τₘ I₀ φ₀ w (Function.update t 0 s) (Fin.last 0))
        (qifPartialProd τₘ I₀ φ₀ w t 1 0 * qifStepGain τₘ I₀ φ₀ w t 0 - 1 * a₁) (t 0) := by
  intro hbad
  have htrue := hasDerivAt_qifPostPhase_last_time hτ hI w t hξ 0
  have heq := htrue.unique hbad
  have hz : (0 : Fin 1).1 = 0 := rfl
  rw [hz, qifPartialProd_of_gt _ _ _ _ _ (by decide : 0 < 1),
    qifStepGain_of_ge _ _ _ _ _ (by decide : 1 ≤ 1)] at heq
  apply ha₁
  linarith

end Papers.arxiv_2511_06614
