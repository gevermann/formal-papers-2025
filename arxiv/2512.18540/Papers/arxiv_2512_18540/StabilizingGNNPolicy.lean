module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cao, Luca Furieri, "Distributed
   Control of Network Systems in the Space of Stabilizing Graph Neural Network Policies",
   arXiv:2512.18540 (v2), https://arxiv.org/abs/2512.18540. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2512_18540.DisturbanceFeedback
public import Papers.arxiv_2512_18540.GNNSequenceOperator
public import Papers.arxiv_2512_18540.LinearRecurrentUnit
public import Papers.arxiv_2512_18540.NetworkedControl
public import Papers.arxiv_2512_18540.PPOTanhSurrogate

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stabilizing GNN–LRU Magnitude-Direction Policies (Corollary 1)

Formalizes the Recurrent Neural Network (RNN) direction module (`RNNConfig`, `rnnStep`,
`rnnState`, `rnnSeqOp`, `norm_rnnSeqOp_tanh_le_one`), the polar magnitude-direction policy
parameterizations (`polarControlNorm`, `polarControlEntry`, `polarControlAffine`), and the
closed-loop $\mathcal{L}_p$-stability guarantees of Corollary 1 across general causal plants,
open-loop $\mathcal{L}_p$-stable networked plants (`IsOpenLoopLpStable`), concrete GNN–LRU–RNN
closed-loop rollouts, almost-sure stochastic realizations, and Markov-kernel direction laws from
`arXiv:2512.18540v2` (Section 3.1, eqs. (14)–(17), and Corollary 1).

## Main declarations

- **RNN direction module and polar control parameterizations**: `RNNConfig`, `rnnStep`,
  `rnnStep_def`, `rnnStep_apply`, `rnnState`, `rnnState_zero`, `rnnState_succ`, `rnnSeqOp`,
  `rnnSeqOp_def`, `rnnSeqOp_apply`, `isStrictlyCausal_rnnState`, `isCausal_rnnState`,
  `isCausal_rnnSeqOp`, `norm_rnnSeqOp_tanh_le_one`, `polarControlNorm`, `polarControlNorm_def`,
  `polarControlNorm_apply`, `isCausal_polarControlNorm`, `polarControlEntry`,
  `polarControlEntry_def`, `polarControlEntry_apply`, `isCausal_polarControlEntry`,
  `polarControlAffine`, `polarControlAffine_def`, `polarControlAffine_apply`,
  `isCausal_polarControlAffine`.
- **Closed-loop $\mathcal{L}_p$-stability (Corollary 1)**: `hasLpGain_polarControlNorm`,
  `hasLpGain_polarControlEntry`, `corollary_1_polar`, `corollary_1_polarEntry`,
  `corollary_1_polar_gain`, `corollary_1_gnn_lru`, `corollary_1_gnn_lru_of_le_two`,
  `corollary_1_of_isOpenLoopLpStable`, `closedLoopPolarState`, `closedLoopPolarControl`,
  `closedLoopPolarState_eq`, `closedLoopPolarState_eq_plantTrajectory`,
  `isCausal_closedLoopPolarState`, `isCausal_closedLoopPolarControl`,
  `corollary_1_closedLoop_rollout`, `corollary_1_stochastic_ae`, `corollary_1_kernel_ae`.

## Source correspondence

- `arXiv:2512.18540v2`, Section 3.1 (*Separating Magnitude and Direction*, eqs. (14)–(17),
  Corollary 1 `coro_1` and its proof): `RNNConfig`, `rnnSeqOp`, `polarControlNorm`,
  `polarControlEntry`, `corollary_1_polar`, `corollary_1_gnn_lru`,
  `corollary_1_of_isOpenLoopLpStable`, `corollary_1_closedLoop_rollout`,
  `corollary_1_stochastic_ae`, `corollary_1_kernel_ae`.
-/

@[expose] public section

open scoped ENNReal Matrix MeasureTheory
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_18540

section PolarDirection

/-- Configuration for a discrete-time Recurrent Neural Network (RNN) direction module
`h_{t+1} = σ_h(W_ih v_t + W_hh h_t + b_h)`, `y_t = σ_o(W_ho h_{t+1} + b_o)`. -/
structure RNNConfig where
  /-- Input dimension `d_in`. -/
  d_in : ℕ
  /-- Hidden state dimension `d_hidden`. -/
  d_hidden : ℕ
  /-- Output dimension `d_out`. -/
  d_out : ℕ
  /-- Input-to-hidden weight matrix `W_ih`. -/
  W_ih : Matrix (Fin d_hidden) (Fin d_in) ℝ
  /-- Hidden-to-hidden weight matrix `W_hh`. -/
  W_hh : Matrix (Fin d_hidden) (Fin d_hidden) ℝ
  /-- Hidden bias vector `b_h`. -/
  b_h : Fin d_hidden → ℝ
  /-- Hidden-to-output weight matrix `W_ho`. -/
  W_ho : Matrix (Fin d_out) (Fin d_hidden) ℝ
  /-- Output bias vector `b_o`. -/
  b_o : Fin d_out → ℝ
  /-- Initial hidden state `h_0`. -/
  h₀ : Fin d_hidden → ℝ

/-- Single RNN hidden state transition `h ↦ σ_h(W_ih v + W_hh h + b_h)`. -/
def rnnStep (σ_h : ℝ → ℝ) (cfg : RNNConfig)
    (h : Fin cfg.d_hidden → ℝ) (v : Fin cfg.d_in → ℝ) : Fin cfg.d_hidden → ℝ :=
  fun i ↦ σ_h ((cfg.W_ih *ᵥ v + cfg.W_hh *ᵥ h + cfg.b_h) i)

/-- Definitional equation for `rnnStep`. -/
theorem rnnStep_def (σ_h : ℝ → ℝ) (cfg : RNNConfig)
    (h : Fin cfg.d_hidden → ℝ) (v : Fin cfg.d_in → ℝ) :
    rnnStep σ_h cfg h v = fun i ↦ σ_h ((cfg.W_ih *ᵥ v + cfg.W_hh *ᵥ h + cfg.b_h) i) := rfl

/-- Coordinatewise evaluation of `rnnStep`. -/
@[simp, grind =]
lemma rnnStep_apply (σ_h : ℝ → ℝ) (cfg : RNNConfig)
    (h : Fin cfg.d_hidden → ℝ) (v : Fin cfg.d_in → ℝ) (i : Fin cfg.d_hidden) :
    rnnStep σ_h cfg h v i = σ_h ((cfg.W_ih *ᵥ v + cfg.W_hh *ᵥ h + cfg.b_h) i) := rfl

/-- RNN hidden state trajectory `h_t` driven by input sequence `v : ℕ → Fin cfg.d_in → ℝ`. -/
def rnnState (σ_h : ℝ → ℝ) (cfg : RNNConfig)
    (v : ℕ → Fin cfg.d_in → ℝ) : ℕ → Fin cfg.d_hidden → ℝ
  | 0 => cfg.h₀
  | t + 1 => rnnStep σ_h cfg (rnnState σ_h cfg v t) (v t)

/-- Initial hidden state `rnnState σ_h cfg v 0 = cfg.h₀`. -/
@[simp]
theorem rnnState_zero (σ_h : ℝ → ℝ) (cfg : RNNConfig) (v : ℕ → Fin cfg.d_in → ℝ) :
    rnnState σ_h cfg v 0 = cfg.h₀ := rfl

/-- One-step hidden recurrence `rnnState σ_h cfg v (t + 1)`. -/
@[simp]
theorem rnnState_succ (σ_h : ℝ → ℝ) (cfg : RNNConfig)
    (v : ℕ → Fin cfg.d_in → ℝ) (t : ℕ) :
    rnnState σ_h cfg v (t + 1) = rnnStep σ_h cfg (rnnState σ_h cfg v t) (v t) := rfl

/-- RNN sequence output operator `RNN(v_{t:0}) = σ_o(W_ho h_{t+1} + b_o)`. -/
def rnnSeqOp (σ_h σ_o : ℝ → ℝ) (cfg : RNNConfig)
    (v : ℕ → Fin cfg.d_in → ℝ) (t : ℕ) : Fin cfg.d_out → ℝ :=
  fun i ↦ σ_o ((cfg.W_ho *ᵥ rnnState σ_h cfg v (t + 1) + cfg.b_o) i)

/-- Definitional equation for `rnnSeqOp`. -/
theorem rnnSeqOp_def (σ_h σ_o : ℝ → ℝ) (cfg : RNNConfig)
    (v : ℕ → Fin cfg.d_in → ℝ) :
    rnnSeqOp σ_h σ_o cfg v =
      fun t i ↦ σ_o ((cfg.W_ho *ᵥ rnnState σ_h cfg v (t + 1) + cfg.b_o) i) := rfl

/-- Coordinatewise evaluation of `rnnSeqOp`. -/
@[simp, grind =]
lemma rnnSeqOp_apply (σ_h σ_o : ℝ → ℝ) (cfg : RNNConfig)
    (v : ℕ → Fin cfg.d_in → ℝ) (t : ℕ) (i : Fin cfg.d_out) :
    rnnSeqOp σ_h σ_o cfg v t i =
      σ_o ((cfg.W_ho *ᵥ rnnState σ_h cfg v (t + 1) + cfg.b_o) i) := rfl

/-- `rnnState` is strictly causal. -/
theorem isStrictlyCausal_rnnState (σ_h : ℝ → ℝ) (cfg : RNNConfig) :
    IsStrictlyCausal (rnnState σ_h cfg) := by
  rw [isStrictlyCausal_iff]
  intro v₁ v₂ t
  induction t with
  | zero => intro _; rfl
  | succ m ih =>
    intro hv
    rw [rnnState_succ, rnnState_succ,
      ih fun s hs ↦ hv s (Nat.lt_succ_of_lt hs), hv m (Nat.lt_succ_self m)]

/-- `rnnState` is causal. -/
theorem isCausal_rnnState (σ_h : ℝ → ℝ) (cfg : RNNConfig) :
    IsCausal (rnnState σ_h cfg) :=
  (isStrictlyCausal_rnnState σ_h cfg).isCausal

/-- `rnnSeqOp` is causal. -/
theorem isCausal_rnnSeqOp (σ_h σ_o : ℝ → ℝ) (cfg : RNNConfig) :
    IsCausal (rnnSeqOp σ_h σ_o cfg) := by
  rw [isCausal_iff]
  intro v₁ v₂ t hv
  have hst : rnnState σ_h cfg v₁ (t + 1) = rnnState σ_h cfg v₂ (t + 1) :=
    isStrictlyCausal_rnnState σ_h cfg v₁ v₂ (t + 1) fun s hs ↦ hv s (Nat.lt_succ_iff.mp hs)
  ext i
  rw [rnnSeqOp_apply, rnnSeqOp_apply, hst]

/-- With `tanh` output squashing, `rnnSeqOp σ_h Real.tanh cfg v t` has sup-norm `≤ 1`. -/
theorem norm_rnnSeqOp_tanh_le_one (σ_h : ℝ → ℝ) (cfg : RNNConfig)
    (v : ℕ → Fin cfg.d_in → ℝ) (t : ℕ) :
    ‖rnnSeqOp σ_h Real.tanh cfg v t‖ ≤ 1 := by
  have heq : rnnSeqOp σ_h Real.tanh cfg v t =
      vecTanh (fun i ↦ (cfg.W_ho *ᵥ rnnState σ_h cfg v (t + 1) + cfg.b_o) i) := by
    ext i; simp only [rnnSeqOp_apply, vecTanh_apply]
  rw [heq]
  exact norm_vecTanh_le_one _

/-- Polar norm-scaled magnitude-direction control parameterization `u_t = ‖M(w)_t‖ • D(w)_t`. -/
def polarControlNorm {W V_M U : Type*} [NormedAddCommGroup V_M]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (M : (ℕ → W) → (ℕ → V_M)) (D : (ℕ → W) → (ℕ → U)) (w : ℕ → W) (t : ℕ) : U :=
  ‖M w t‖ • D w t

/-- Definitional equation for `polarControlNorm`. -/
theorem polarControlNorm_def {W V_M U : Type*} [NormedAddCommGroup V_M]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (M : (ℕ → W) → (ℕ → V_M)) (D : (ℕ → W) → (ℕ → U)) :
    polarControlNorm M D = fun w t ↦ ‖M w t‖ • D w t := rfl

/-- Pointwise evaluation of `polarControlNorm`. -/
@[simp, grind =]
lemma polarControlNorm_apply {W V_M U : Type*} [NormedAddCommGroup V_M]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (M : (ℕ → W) → (ℕ → V_M)) (D : (ℕ → W) → (ℕ → U)) (w : ℕ → W) (t : ℕ) :
    polarControlNorm M D w t = ‖M w t‖ • D w t := rfl

/-- `polarControlNorm M D` is causal whenever `M` and `D` are causal. -/
theorem isCausal_polarControlNorm {W V_M U : Type*} [NormedAddCommGroup V_M]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {M : (ℕ → W) → (ℕ → V_M)} {D : (ℕ → W) → (ℕ → U)}
    (hM : IsCausal M) (hD : IsCausal D) :
    IsCausal (polarControlNorm M D) := by
  rw [isCausal_iff]
  intro w₁ w₂ t hw
  simp only [polarControlNorm_apply, hM w₁ w₂ t hw, hD w₁ w₂ t hw]

/-- Entrywise polar magnitude-direction control parameterization
`u_{t,i} = |M(w)_{t,i}| * D(w)_{t,i}` in `PiLp (ENNReal.ofReal p) (fun _ : ι ↦ ℝ)`. -/
def polarControlEntry {p : ℝ} {W ι : Type*}
    (M : (ℕ → W) → (ℕ → PiLp (ENNReal.ofReal p) (fun _ : ι ↦ ℝ)))
    (D : (ℕ → W) → (ℕ → ι → ℝ)) (w : ℕ → W) (t : ℕ) :
    PiLp (ENNReal.ofReal p) (fun _ : ι ↦ ℝ) :=
  WithLp.toLp (ENNReal.ofReal p) fun i ↦ |M w t i| * D w t i

/-- Definitional equation for `polarControlEntry`. -/
theorem polarControlEntry_def {p : ℝ} {W ι : Type*}
    (M : (ℕ → W) → (ℕ → PiLp (ENNReal.ofReal p) (fun _ : ι ↦ ℝ)))
    (D : (ℕ → W) → (ℕ → ι → ℝ)) :
    polarControlEntry M D =
      fun w t ↦ WithLp.toLp (ENNReal.ofReal p) fun i ↦ |M w t i| * D w t i := rfl

/-- Coordinatewise evaluation of `polarControlEntry`. -/
@[simp, grind =]
lemma polarControlEntry_apply {p : ℝ} {W ι : Type*}
    (M : (ℕ → W) → (ℕ → PiLp (ENNReal.ofReal p) (fun _ : ι ↦ ℝ)))
    (D : (ℕ → W) → (ℕ → ι → ℝ)) (w : ℕ → W) (t : ℕ) (i : ι) :
    polarControlEntry M D w t i = |M w t i| * D w t i := rfl

/-- `polarControlEntry M D` is causal whenever `M` and `D` are causal. -/
theorem isCausal_polarControlEntry {p : ℝ} {W ι : Type*}
    {M : (ℕ → W) → (ℕ → PiLp (ENNReal.ofReal p) (fun _ : ι ↦ ℝ))}
    {D : (ℕ → W) → (ℕ → ι → ℝ)}
    (hM : IsCausal M) (hD : IsCausal D) :
    IsCausal (polarControlEntry M D) := by
  rw [isCausal_iff]
  intro w₁ w₂ t hw
  ext i
  simp only [polarControlEntry_apply, hM w₁ w₂ t hw, hD w₁ w₂ t hw]

/-- Affine-stabilized polar control law `u_t = uBase(w)_t + ‖M(w)_t‖ • D(w)_t` used in PPO. -/
def polarControlAffine {W V_M U : Type*} [NormedAddCommGroup V_M]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (uBase : (ℕ → W) → (ℕ → U)) (M : (ℕ → W) → (ℕ → V_M)) (D : (ℕ → W) → (ℕ → U))
    (w : ℕ → W) (t : ℕ) : U :=
  uBase w t + ‖M w t‖ • D w t

/-- Definitional equation for `polarControlAffine`. -/
theorem polarControlAffine_def {W V_M U : Type*} [NormedAddCommGroup V_M]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (uBase : (ℕ → W) → (ℕ → U)) (M : (ℕ → W) → (ℕ → V_M)) (D : (ℕ → W) → (ℕ → U)) :
    polarControlAffine uBase M D = fun w t ↦ uBase w t + ‖M w t‖ • D w t := rfl

/-- Pointwise evaluation of `polarControlAffine`. -/
@[simp, grind =]
lemma polarControlAffine_apply {W V_M U : Type*} [NormedAddCommGroup V_M]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (uBase : (ℕ → W) → (ℕ → U)) (M : (ℕ → W) → (ℕ → V_M)) (D : (ℕ → W) → (ℕ → U))
    (w : ℕ → W) (t : ℕ) :
    polarControlAffine uBase M D w t = uBase w t + ‖M w t‖ • D w t := rfl

/-- `polarControlAffine uBase M D` is causal whenever `uBase`, `M`, and `D` are causal. -/
theorem isCausal_polarControlAffine {W V_M U : Type*} [NormedAddCommGroup V_M]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {uBase : (ℕ → W) → (ℕ → U)} {M : (ℕ → W) → (ℕ → V_M)} {D : (ℕ → W) → (ℕ → U)}
    (huBase : IsCausal uBase) (hM : IsCausal M) (hD : IsCausal D) :
    IsCausal (polarControlAffine uBase M D) := by
  rw [isCausal_iff]
  intro w₁ w₂ t hw
  simp only [polarControlAffine_apply, huBase w₁ w₂ t hw, hM w₁ w₂ t hw, hD w₁ w₂ t hw]

end PolarDirection

/-! ### Closed-Loop $\mathcal{L}_p$-Stability (Corollary 1) -/

section Corollary1

/-- For `1 ≤ p`, `polarControlNorm M D` inherits `HasLpGain p _ γM` whenever `M` is causal with
`HasLpGain p M γM` and `D` is causal with `∀ w t, ‖D w t‖ ≤ 1`. -/
theorem hasLpGain_polarControlNorm {W V_M U : Type*}
    [NormedAddCommGroup W] [NormedAddCommGroup V_M]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {p : ℝ} (hp1 : 1 ≤ p)
    {M : (ℕ → W) → (ℕ → V_M)} {γM : ℝ} (hM : HasLpGain p M γM)
    {D : (ℕ → W) → (ℕ → U)} (hD_causal : IsCausal D) (hD_bd : ∀ w t, ‖D w t‖ ≤ 1) :
    HasLpGain p (polarControlNorm M D) γM := by
  rw [hasLpGain_iff] at hM ⊢
  obtain ⟨hM_causal, hγM, hM_gain⟩ := hM
  refine ⟨isCausal_polarControlNorm hM_causal hD_causal, hγM, fun w hw ↦ ?_⟩
  obtain ⟨hMw_mem, hMw_norm⟩ := hM_gain w hw
  obtain ⟨hu_mem, hu_norm⟩ := memℓp_and_lpNorm_le_of_pointwise (zero_lt_one.trans_le hp1)
    zero_le_one (polarControlNorm M D w) hMw_mem fun t ↦ by
      rw [polarControlNorm_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hD_bd w t)
  rw [one_mul] at hu_norm
  exact ⟨hu_mem, hu_norm.trans hMw_norm⟩

/-- For `1 ≤ p`, `polarControlEntry M D` inherits `HasLpGain p _ γM` whenever `M` is causal with
`HasLpGain p M γM` and `D` is causal with `∀ w t, ‖D w t‖ ≤ 1`. -/
theorem hasLpGain_polarControlEntry {W ι : Type*} [Fintype ι] [NormedAddCommGroup W]
    (p : ℝ) [hpFact : Fact (1 ≤ ENNReal.ofReal p)]
    {M : (ℕ → W) → (ℕ → PiLp (ENNReal.ofReal p) (fun _ : ι ↦ ℝ))}
    {γM : ℝ} (hM : HasLpGain p M γM)
    {D : (ℕ → W) → (ℕ → ι → ℝ)} (hD_causal : IsCausal D) (hD_bd : ∀ w t, ‖D w t‖ ≤ 1) :
    HasLpGain p (polarControlEntry M D) γM := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp hpFact.out
  rw [hasLpGain_iff] at hM ⊢
  obtain ⟨hM_causal, hγM, hM_gain⟩ := hM
  refine ⟨isCausal_polarControlEntry hM_causal hD_causal, hγM, fun w hw ↦ ?_⟩
  obtain ⟨hMw_mem, hMw_norm⟩ := hM_gain w hw
  obtain ⟨hu_mem, hu_norm⟩ := memℓp_and_lpNorm_le_of_pointwise (zero_lt_one.trans_le hp1)
    zero_le_one (polarControlEntry M D w) hMw_mem fun t ↦ by
      have hle := norm_piLp_le_of_abs_le hp1 zero_le_one
        (polarControlEntry M D w t).ofLp (M w t).ofLp fun i ↦ by
          simp only [polarControlEntry_apply, abs_mul, abs_abs, one_mul]
          have hDi : |D w t i| ≤ 1 := by
            simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (D w t) i).trans (hD_bd w t)
          exact mul_le_of_le_one_right (abs_nonneg _) hDi
      simpa only [one_mul] using hle
  rw [one_mul] at hu_norm
  exact ⟨hu_mem, hu_norm.trans hMw_norm⟩

/-- **Corollary 1 (Polar Norm Parameterization)**: for `1 ≤ p`, any causal `M` with
`HasLpGain p M γM`, any causal direction process `D` with `∀ w t, ‖D w t‖ ≤ 1`, and any
`IsLpStable p` open-loop plant operator `plantOp`, the control `u := polarControlNorm M D` has
`HasLpGain p u γM` and the closed-loop map `w ↦ (plantOp (fun s ↦ (u w s, w s)), u w)` is
`IsLpStable p`. -/
theorem corollary_1_polar {W V_M U X : Type*}
    [NormedAddCommGroup W] [NormedAddCommGroup V_M]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X]
    {p : ℝ} (hp1 : 1 ≤ p)
    {plantOp : (ℕ → U × W) → (ℕ → X)} (hPlant : IsLpStable p plantOp)
    {M : (ℕ → W) → (ℕ → V_M)} {γM : ℝ} (hM : HasLpGain p M γM)
    {D : (ℕ → W) → (ℕ → U)} (hD_causal : IsCausal D) (hD_bd : ∀ w t, ‖D w t‖ ≤ 1) :
    let u := polarControlNorm M D
    HasLpGain p u γM ∧
      IsLpStable p (fun w t ↦ (plantOp (fun s ↦ (u w s, w s)) t, u w t)) := by
  intro u
  have hu_gain : HasLpGain p u γM := hasLpGain_polarControlNorm hp1 hM hD_causal hD_bd
  exact ⟨hu_gain, hPlant.prod_pair hu_gain.isLpStable⟩

/-- **Corollary 1 (Entrywise Polar Parameterization)**: entrywise counterpart of `corollary_1_polar`
for `u := polarControlEntry M D`. -/
theorem corollary_1_polarEntry {W ι X : Type*} [Fintype ι]
    [NormedAddCommGroup W] [NormedAddCommGroup X]
    (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    {plantOp : (ℕ → PiLp (ENNReal.ofReal p) (fun _ : ι ↦ ℝ) × W) → (ℕ → X)}
    (hPlant : IsLpStable p plantOp)
    {M : (ℕ → W) → (ℕ → PiLp (ENNReal.ofReal p) (fun _ : ι ↦ ℝ))}
    {γM : ℝ} (hM : HasLpGain p M γM)
    {D : (ℕ → W) → (ℕ → ι → ℝ)} (hD_causal : IsCausal D) (hD_bd : ∀ w t, ‖D w t‖ ≤ 1) :
    let u := polarControlEntry M D
    HasLpGain p u γM ∧
      IsLpStable p (fun w t ↦ (plantOp (fun s ↦ (u w s, w s)) t, u w t)) := by
  intro u
  have hu_gain : HasLpGain p u γM := hasLpGain_polarControlEntry p hM hD_causal hD_bd
  exact ⟨hu_gain, hPlant.prod_pair hu_gain.isLpStable⟩

/-- **Corollary 1 (Finite Closed-Loop `L^p`-Gain)**: when `plantOp` has finite `L^p`-gain
`γPlant`, the closed-loop operator `w ↦ (plantOp (fun s ↦ (u w s, w s)), u w)` has finite
`L^p`-gain `γPlant * (γM + 1) + γM`. -/
theorem corollary_1_polar_gain {W V_M U X : Type*}
    [NormedAddCommGroup W] [NormedAddCommGroup V_M]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X]
    {p : ℝ} (hp1 : 1 ≤ p)
    {plantOp : (ℕ → U × W) → (ℕ → X)} {γPlant : ℝ} (hPlant : HasLpGain p plantOp γPlant)
    {M : (ℕ → W) → (ℕ → V_M)} {γM : ℝ} (hM : HasLpGain p M γM)
    {D : (ℕ → W) → (ℕ → U)} (hD_causal : IsCausal D) (hD_bd : ∀ w t, ‖D w t‖ ≤ 1) :
    let u := polarControlNorm M D
    HasLpGain p (fun w t ↦ (plantOp (fun s ↦ (u w s, w s)) t, u w t))
      (γPlant * (γM + 1) + γM) := by
  intro u
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hu_gain : HasLpGain p u γM := hasLpGain_polarControlNorm hp1 hM hD_causal hD_bd
  have hcl_stab : IsLpStable p (fun w t ↦ (plantOp (fun s ↦ (u w s, w s)) t, u w t)) :=
    hPlant.isLpStable.prod_pair hu_gain.isLpStable
  rw [hasLpGain_iff] at hPlant hu_gain ⊢
  rw [isLpStable_iff] at hcl_stab
  obtain ⟨_, hγP, hP_gain⟩ := hPlant
  obtain ⟨_, hγM, hM_gain⟩ := hu_gain
  refine ⟨hcl_stab.1, add_nonneg (mul_nonneg hγP (add_nonneg hγM zero_le_one)) hγM,
    fun w hw ↦ ⟨hcl_stab.2 w hw, ?_⟩⟩
  obtain ⟨hu_mem, hu_norm⟩ := hM_gain w hw
  let uw : ℕ → U × W := fun s ↦ (u w s, w s)
  obtain ⟨huw_mem, huw_add⟩ := lpNorm_add_const_smul_le hp1 zero_le_one zero_le_one
    hu_mem.norm hw.norm
  obtain ⟨huw_mem', huw_norm⟩ := memℓp_and_lpNorm_le_of_dom hp_pos _ huw_mem fun s ↦ by
    change ‖(u w s, w s)‖ ≤ 1 * ‖u w s‖ + 1 * ‖w s‖
    rw [Prod.norm_def, one_mul, one_mul]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have huw_le : lpNorm p uw ≤ (γM + 1) * lpNorm p w := by
    have h1 : lpNorm p (fun s ↦ ‖u w s‖) = lpNorm p (u w) := by simp only [lpNorm_def, norm_norm]
    have h2 : lpNorm p (fun s ↦ ‖w s‖) = lpNorm p w := by simp only [lpNorm_def, norm_norm]
    rw [one_mul, one_mul, h1, h2] at huw_add
    calc
      lpNorm p uw ≤ lpNorm p (u w) + lpNorm p w := huw_norm.trans huw_add
      _ ≤ γM * lpNorm p w + lpNorm p w := add_le_add hu_norm le_rfl
      _ = (γM + 1) * lpNorm p w := by ring
  obtain ⟨hx_mem, hx_norm⟩ := hP_gain uw huw_mem'
  have hx_le : lpNorm p (fun t ↦ plantOp uw t) ≤ γPlant * (γM + 1) * lpNorm p w :=
    (hx_norm.trans (mul_le_mul_of_nonneg_left huw_le hγP)).trans_eq (by ring)
  obtain ⟨hpair_mem, hpair_add⟩ := lpNorm_add_const_smul_le hp1 zero_le_one zero_le_one
    hx_mem.norm hu_mem.norm
  obtain ⟨_, hpair_norm⟩ := memℓp_and_lpNorm_le_of_dom hp_pos
    (fun t ↦ (plantOp uw t, u w t)) hpair_mem fun t ↦ by
    rw [Prod.norm_def, one_mul, one_mul]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have h1 : lpNorm p (fun t ↦ ‖plantOp uw t‖) = lpNorm p (fun t ↦ plantOp uw t) := by
    simp only [lpNorm_def, norm_norm]
  have h2 : lpNorm p (fun t ↦ ‖u w t‖) = lpNorm p (u w) := by
    simp only [lpNorm_def, norm_norm]
  rw [one_mul, one_mul, h1, h2] at hpair_add
  exact (hpair_norm.trans hpair_add).trans ((add_le_add hx_le hu_norm).trans_eq (by ring))

/-- **Corollary 1 (GNN–LRU Specialization)**: concrete specialization with
`M := lruOp σ_NN cfg ∘ flattenMatSeq p V hdim_in ∘ gnnSeqOp σ S θ`, proving `lpNorm p (u w) ≤
lruGainBound p L_NN cfg * γΦ * lpNorm p w` and closed-loop `IsLpStable p`. -/
theorem corollary_1_gnn_lru {V U X : Type*} [Fintype V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X]
    (p : ℝ) [hpFact : Fact (1 ≤ ENNReal.ofReal p)]
    (σ : ℝ → ℝ) (S : Matrix V V ℝ) {L : ℕ} {F : Fin (L + 1) → ℕ} (θ : GNNParams L F)
    {γΦ : ℝ} (hΦ : HasLpGain p (gnnSeqOp (p := p) σ S θ) γΦ)
    (σ_NN : ℝ → ℝ) {L_NN : ℝ} (hL_NN : 0 ≤ L_NN)
    (hσ0_NN : σ_NN 0 = 0) (hσ_NN : ∀ x y, |σ_NN x - σ_NN y| ≤ L_NN * |x - y|)
    (cfg : LRUConfig) (hdim_in : Fintype.card V * F (Fin.last L) = cfg.d_in)
    {D : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → U)}
    (hD_causal : IsCausal D) (hD_bd : ∀ w t, ‖D w t‖ ≤ 1)
    {plantOp : (ℕ → U × MatLp p V (Fin (F 0))) → (ℕ → X)} (hPlant : IsLpStable p plantOp) :
    let M := lruOp (p := p) σ_NN cfg ∘ flattenMatSeq p V hdim_in ∘ gnnSeqOp (p := p) σ S θ
    let u := polarControlNorm M D
    let γLRU := lruGainBound p L_NN cfg
    HasLpGain p u (γLRU * γΦ) ∧
      (∀ w, Memℓp w (ENNReal.ofReal p) → lpNorm p (u w) ≤ γLRU * γΦ * lpNorm p w) ∧
      IsLpStable p (fun w t ↦ (plantOp (fun s ↦ (u w s, w s)) t, u w t)) := by
  intro M u γLRU
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp hpFact.out
  have hM : HasLpGain p M (γLRU * γΦ) := by
    simpa only [M, one_mul] using
      (hasLpGain_lruOp p σ_NN hL_NN hσ0_NN hσ_NN cfg).comp
        ((hasLpGain_flattenMatSeq p V hdim_in).comp hΦ)
  obtain ⟨hu_gain, hcl_stab⟩ := corollary_1_polar hp1 hPlant hM hD_causal hD_bd
  refine ⟨hu_gain, fun w hw ↦ ?_, hcl_stab⟩
  rw [hasLpGain_iff] at hu_gain
  exact (hu_gain.2.2 w hw).2

/-- **Corollary 1 (Automatic GNN–LRU Specialization for `1 ≤ p ≤ 2`)**: derives `γΦ` directly
from `hasLpGain_gnnSeqOp` when `1 ≤ p ≤ 2` and `σ 0 = 0`. -/
theorem corollary_1_gnn_lru_of_le_two {V U X : Type*} [Fintype V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X]
    (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (hp2 : p ≤ 2)
    (σ : ℝ → ℝ) {L_σ : ℝ} (hL : 0 ≤ L_σ)
    (hσ0 : σ 0 = 0) (hσ : ∀ x y, |σ x - σ y| ≤ L_σ * |x - y|)
    (S : Matrix V V ℝ) {L : ℕ} {F : Fin (L + 1) → ℕ} (θ : GNNParams L F)
    (σ_NN : ℝ → ℝ) {L_NN : ℝ} (hL_NN : 0 ≤ L_NN)
    (hσ0_NN : σ_NN 0 = 0) (hσ_NN : ∀ x y, |σ_NN x - σ_NN y| ≤ L_NN * |x - y|)
    (cfg : LRUConfig) (hdim_in : Fintype.card V * F (Fin.last L) = cfg.d_in)
    {D : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → U)}
    (hD_causal : IsCausal D) (hD_bd : ∀ w t, ‖D w t‖ ≤ 1)
    {plantOp : (ℕ → U × MatLp p V (Fin (F 0))) → (ℕ → X)} (hPlant : IsLpStable p plantOp) :
    let γΦ := L_σ ^ L * gnnRhoProd p S θ
    let γLRU := lruGainBound p L_NN cfg
    let M := lruOp (p := p) σ_NN cfg ∘ flattenMatSeq p V hdim_in ∘ gnnSeqOp (p := p) σ S θ
    let u := polarControlNorm M D
    HasLpGain p u (γLRU * γΦ) ∧
      (∀ w, Memℓp w (ENNReal.ofReal p) → lpNorm p (u w) ≤ γLRU * γΦ * lpNorm p w) ∧
      IsLpStable p (fun w t ↦ (plantOp (fun s ↦ (u w s, w s)) t, u w t)) :=
  corollary_1_gnn_lru p σ S θ (hasLpGain_gnnSeqOp σ S θ hp2 hL hσ0 hσ)
    σ_NN hL_NN hσ0_NN hσ_NN cfg hdim_in hD_causal hD_bd hPlant

/-- **Corollary 1 (Open-Loop `IsOpenLoopLpStable` Plant Specialization)**: under Assumption 1
(`IsOpenLoopLpStable p F_plant`), any GNN–LRU magnitude operator and unit-bounded causal direction
process induce an `IsLpStable p` closed-loop trajectory map `w ↦ (plantTrajectory F_plant (u w) w,
u w)`. -/
theorem corollary_1_of_isOpenLoopLpStable {V U : Type*} [Fintype V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (σ : ℝ → ℝ) (S : Matrix V V ℝ) {L : ℕ} {F : Fin (L + 1) → ℕ} (θ : GNNParams L F)
    {γΦ : ℝ} (hΦ : HasLpGain p (gnnSeqOp (p := p) σ S θ) γΦ)
    (σ_NN : ℝ → ℝ) {L_NN : ℝ} (hL_NN : 0 ≤ L_NN)
    (hσ0_NN : σ_NN 0 = 0) (hσ_NN : ∀ x y, |σ_NN x - σ_NN y| ≤ L_NN * |x - y|)
    (cfg : LRUConfig) (hdim_in : Fintype.card V * F (Fin.last L) = cfg.d_in)
    {D : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → U)}
    (hD_causal : IsCausal D) (hD_bd : ∀ w t, ‖D w t‖ ≤ 1)
    {F_plant : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → U) → (ℕ → MatLp p V (Fin (F 0)))}
    (hPlant : IsOpenLoopLpStable p F_plant) :
    let M := lruOp (p := p) σ_NN cfg ∘ flattenMatSeq p V hdim_in ∘ gnnSeqOp (p := p) σ S θ
    let u := polarControlNorm M D
    let γLRU := lruGainBound p L_NN cfg
    HasLpGain p u (γLRU * γΦ) ∧
      (∀ w, Memℓp w (ENNReal.ofReal p) → lpNorm p (u w) ≤ γLRU * γΦ * lpNorm p w) ∧
      IsLpStable p (fun w t ↦ (plantTrajectory F_plant (u w) w t, u w t)) :=
  corollary_1_gnn_lru p σ S θ hΦ σ_NN hL_NN hσ0_NN hσ_NN cfg hdim_in hD_causal hD_bd
    ((isOpenLoopLpStable_iff p F_plant).mp hPlant)

/-- Constructive closed-loop state trajectory under a strictly causal plant `F_plant`, causal
disturbance-feedback magnitude operator `M`, and causal state-dependent direction operator
`D_state`. -/
def closedLoopPolarState {W V_M U : Type*} [Zero W] [Add W]
    [NormedAddCommGroup V_M] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (F_plant : (ℕ → W) → (ℕ → U) → (ℕ → W))
    (M : (ℕ → W) → (ℕ → V_M))
    (D_state : (ℕ → W) → (ℕ → U))
    (w : ℕ → W) (t : ℕ) : W :=
  let xPrev : ℕ → W := fun s ↦ if _h : s < t then closedLoopPolarState F_plant M D_state w s else 0
  let uPrev : ℕ → U := fun s ↦ ‖M w s‖ • D_state xPrev s
  F_plant xPrev uPrev t + w t
termination_by t

private lemma closedLoopPolarState_unfold {W V_M U : Type*} [Zero W] [Add W]
    [NormedAddCommGroup V_M] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (F_plant : (ℕ → W) → (ℕ → U) → (ℕ → W))
    (M : (ℕ → W) → (ℕ → V_M))
    (D_state : (ℕ → W) → (ℕ → U))
    (w : ℕ → W) (t : ℕ) :
    closedLoopPolarState F_plant M D_state w t =
      F_plant (fun s ↦ if _h : s < t then closedLoopPolarState F_plant M D_state w s else 0)
        (fun s ↦ ‖M w s‖ •
          D_state (fun r ↦ if _h : r < t then closedLoopPolarState F_plant M D_state w r else 0) s)
        t + w t := by
  rw [closedLoopPolarState]

/-- Closed-loop control trajectory associated with `closedLoopPolarState`. -/
def closedLoopPolarControl {W V_M U : Type*} [Zero W] [Add W]
    [NormedAddCommGroup V_M] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (F_plant : (ℕ → W) → (ℕ → U) → (ℕ → W))
    (M : (ℕ → W) → (ℕ → V_M))
    (D_state : (ℕ → W) → (ℕ → U))
    (w : ℕ → W) (t : ℕ) : U :=
  ‖M w t‖ • D_state (closedLoopPolarState F_plant M D_state w) t

/-- Fixed-point equation `x t = F_plant x u t + w t` for `closedLoopPolarState` when `F_plant` is
strictly causal and `D_state` is causal. -/
theorem closedLoopPolarState_eq {W V_M U : Type*} [Zero W] [Add W]
    [NormedAddCommGroup V_M] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F_plant : (ℕ → W) → (ℕ → U) → (ℕ → W)} (hF : IsStrictlyCausalPlant F_plant)
    (M : (ℕ → W) → (ℕ → V_M))
    {D_state : (ℕ → W) → (ℕ → U)} (hD : IsCausal D_state)
    (w : ℕ → W) (t : ℕ) :
    closedLoopPolarState F_plant M D_state w t =
      F_plant (closedLoopPolarState F_plant M D_state w)
        (closedLoopPolarControl F_plant M D_state w) t + w t := by
  rw [closedLoopPolarState_unfold]
  congr 1
  refine hF _ _ _ _ t (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · split_ifs; rfl
  · simp only [closedLoopPolarControl]
    congr 1
    refine hD _ _ s fun r hr ↦ ?_
    have hrt : r < t := hr.trans_lt hs
    split_ifs; rfl

/-- `closedLoopPolarState` equals `plantTrajectory F_plant` driven by
`closedLoopPolarControl F_plant M D_state w`. -/
theorem closedLoopPolarState_eq_plantTrajectory {W V_M U : Type*} [Zero W] [Add W]
    [NormedAddCommGroup V_M] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F_plant : (ℕ → W) → (ℕ → U) → (ℕ → W)} (hF : IsStrictlyCausalPlant F_plant)
    (M : (ℕ → W) → (ℕ → V_M))
    {D_state : (ℕ → W) → (ℕ → U)} (hD : IsCausal D_state)
    (w : ℕ → W) :
    closedLoopPolarState F_plant M D_state w =
      plantTrajectory F_plant (closedLoopPolarControl F_plant M D_state w) w :=
  (eq_plantTrajectory_iff hF _ w _).mp (closedLoopPolarState_eq hF M hD w)

/-- Causality of `closedLoopPolarState` with respect to the disturbance `w`. -/
theorem isCausal_closedLoopPolarState {W V_M U : Type*} [Zero W] [Add W]
    [NormedAddCommGroup V_M] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F_plant : (ℕ → W) → (ℕ → U) → (ℕ → W)} (hF : IsStrictlyCausalPlant F_plant)
    {M : (ℕ → W) → (ℕ → V_M)} (hM : IsCausal M)
    {D_state : (ℕ → W) → (ℕ → U)} (hD : IsCausal D_state) :
    IsCausal (closedLoopPolarState F_plant M D_state) := by
  rw [isCausal_iff]
  intro w₁ w₂ t
  induction t using Nat.strong_induction_on generalizing w₁ w₂ with
  | ind t ih =>
    intro hw
    rw [closedLoopPolarState_eq hF M hD, closedLoopPolarState_eq hF M hD]
    congr 1
    · refine hF _ _ _ _ t (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · exact ih s hs w₁ w₂ fun r hr ↦ hw r (hr.trans hs.le)
      · simp only [closedLoopPolarControl]
        rw [hM w₁ w₂ s fun r hr ↦ hw r (hr.trans hs.le),
          hD _ _ s fun r hr ↦ ih r (hr.trans_lt hs) w₁ w₂
            fun q hq ↦ hw q (hq.trans (hr.trans_lt hs).le)]
    · exact hw t le_rfl

/-- Causality of `closedLoopPolarControl` with respect to the disturbance `w`. -/
theorem isCausal_closedLoopPolarControl {W V_M U : Type*} [Zero W] [Add W]
    [NormedAddCommGroup V_M] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {F_plant : (ℕ → W) → (ℕ → U) → (ℕ → W)} (hF : IsStrictlyCausalPlant F_plant)
    {M : (ℕ → W) → (ℕ → V_M)} (hM : IsCausal M)
    {D_state : (ℕ → W) → (ℕ → U)} (hD : IsCausal D_state) :
    IsCausal (closedLoopPolarControl F_plant M D_state) := by
  rw [isCausal_iff]
  intro w₁ w₂ t hw
  simp only [closedLoopPolarControl]
  rw [hM w₁ w₂ t hw, hD _ _ t fun s hs ↦
    isCausal_closedLoopPolarState hF hM hD w₁ w₂ s fun r hr ↦ hw r (hr.trans hs)]

/-- **Corollary 1 (Constructive GNN–RNN Closed-Loop Rollout with `tanh` Direction)**:
given a strictly causal plant `F_plant` whose open-loop trajectory operator is `IsLpStable p`,
a GNN–LRU magnitude operator `M`, and a GNN–RNN state-feedback direction operator squashed with
`vecTanh` (using `norm_vecTanh_le_one`), the constructive closed-loop trajectories `(x w, u w)` are
causal, satisfy `x w = plantTrajectory F_plant (u w) w`, obey `lpNorm p (u w) ≤ γLRU * γΦ *
lpNorm p w`, and yield `IsLpStable p (fun w t ↦ (x w t, u w t))`. -/
theorem corollary_1_closedLoop_rollout {V : Type*} [Fintype V] {m_out : ℕ}
    (p : ℝ) [hpFact : Fact (1 ≤ ENNReal.ofReal p)]
    (σ : ℝ → ℝ) (S : Matrix V V ℝ) {L : ℕ} {F : Fin (L + 1) → ℕ} (θ : GNNParams L F)
    {γΦ : ℝ} (hΦ : HasLpGain p (gnnSeqOp (p := p) σ S θ) γΦ)
    (σ_NN : ℝ → ℝ) {L_NN : ℝ} (hL_NN : 0 ≤ L_NN)
    (hσ0_NN : σ_NN 0 = 0) (hσ_NN : ∀ x y, |σ_NN x - σ_NN y| ≤ L_NN * |x - y|)
    (cfg : LRUConfig) (hdim_in : Fintype.card V * F (Fin.last L) = cfg.d_in)
    (σ_dir : ℝ → ℝ) (S_dir : Matrix V V ℝ) {L_dir : ℕ} {F_dir : Fin (L_dir + 1) → ℕ}
    (hF0 : F_dir 0 = F 0) (θ_dir : GNNParams L_dir F_dir)
    (σ_h : ℝ → ℝ) (cfg_rnn : RNNConfig)
    (hdim_dir : Fintype.card V * F_dir (Fin.last L_dir) = cfg_rnn.d_in)
    (hdim_out : cfg_rnn.d_out = m_out)
    (ξ_noise : ℕ → Fin m_out → ℝ)
    {F_plant : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → Fin m_out → ℝ) →
      (ℕ → MatLp p V (Fin (F 0)))}
    (hF_sc : IsStrictlyCausalPlant F_plant)
    (hPlant : IsLpStable p
      (fun uw : ℕ → (Fin m_out → ℝ) × MatLp p V (Fin (F 0)) ↦
        plantTrajectory F_plant (Prod.fst ∘ uw) (Prod.snd ∘ uw))) :
    let M := lruOp (p := p) σ_NN cfg ∘ flattenMatSeq p V hdim_in ∘ gnnSeqOp (p := p) σ S θ
    let castState : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → MatLp p V (Fin (F_dir 0))) :=
      fun x r ↦ WithLp.toLp (ENNReal.ofReal p)
        fun ij : V × Fin (F_dir 0) ↦ (x r) (ij.1, Fin.cast hF0 ij.2)
    let D_state : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → Fin m_out → ℝ) := fun x t ↦
      vecTanh (fun i ↦
        rnnSeqOp σ_h id cfg_rnn
          (fun s j ↦
            flattenMatSeq p V hdim_dir (gnnSeqOp (p := p) σ_dir S_dir θ_dir (castState x)) s j)
          t (Fin.cast hdim_out.symm i) + ξ_noise t i)
    let x := closedLoopPolarState F_plant M D_state
    let u := closedLoopPolarControl F_plant M D_state
    IsCausal x ∧ IsCausal u ∧
      (∀ w, x w = plantTrajectory F_plant (u w) w) ∧
      (∀ w, Memℓp w (ENNReal.ofReal p) →
        lpNorm p (u w) ≤ lruGainBound p L_NN cfg * γΦ * lpNorm p w) ∧
      IsLpStable p (fun w t ↦ (x w t, u w t)) := by
  intro M castState D_state x u
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp hpFact.out
  have hM_gain : HasLpGain p M (lruGainBound p L_NN cfg * γΦ) := by
    simpa only [M, one_mul] using
      (hasLpGain_lruOp p σ_NN hL_NN hσ0_NN hσ_NN cfg).comp
        ((hasLpGain_flattenMatSeq p V hdim_in).comp hΦ)
  have hM_causal : IsCausal M := hM_gain.1
  have hD_causal : IsCausal D_state := by
    rw [isCausal_iff]
    intro x₁ x₂ t hx
    have hflat_eq : ∀ s ≤ t,
        (fun j ↦ flattenMatSeq p V hdim_dir
          (gnnSeqOp (p := p) σ_dir S_dir θ_dir (castState x₁)) s j) =
        (fun j ↦ flattenMatSeq p V hdim_dir
          (gnnSeqOp (p := p) σ_dir S_dir θ_dir (castState x₂)) s j) := by
      intro s hs
      have hgnn : gnnSeqOp (p := p) σ_dir S_dir θ_dir (castState x₁) s =
          gnnSeqOp (p := p) σ_dir S_dir θ_dir (castState x₂) s := by
        refine isCausal_gnnSeqOp σ_dir S_dir θ_dir _ _ s fun r hr ↦ ?_
        ext ij
        simp only [castState, hx r (hr.trans hs)]
      ext j
      simp only [flattenMatSeq_apply, hgnn]
    have hrnn_eq := isCausal_rnnSeqOp σ_h id cfg_rnn _ _ t hflat_eq
    dsimp only [D_state]
    refine congrArg vecTanh (funext fun i ↦ ?_)
    rw [congrFun hrnn_eq (Fin.cast hdim_out.symm i)]
  have hx_causal : IsCausal x := isCausal_closedLoopPolarState hF_sc hM_causal hD_causal
  have hu_causal : IsCausal u := isCausal_closedLoopPolarControl hF_sc hM_causal hD_causal
  let D_cl : (ℕ → MatLp p V (Fin (F 0))) → (ℕ → Fin m_out → ℝ) := fun w t ↦ D_state (x w) t
  obtain ⟨hu_gain, hcl_stab⟩ := corollary_1_polar hp1 hPlant hM_gain
    (hD_causal.comp hx_causal) (fun w t ↦ norm_vecTanh_le_one _)
  have hx_eq : ∀ w, x w = plantTrajectory F_plant (u w) w :=
    closedLoopPolarState_eq_plantTrajectory hF_sc M hD_causal
  have hpair_eq : (fun w' t ↦ (x w' t, u w' t)) =
      (fun w' t ↦ (plantTrajectory F_plant (u w') w' t, u w' t)) := by
    funext w' t
    exact Prod.ext (congrFun (hx_eq w') t) rfl
  refine ⟨hx_causal, hu_causal, hx_eq, fun w hw ↦ ?_, ?_⟩
  · rw [hasLpGain_iff] at hu_gain
    exact (hu_gain.2.2 w hw).2
  · rw [hpair_eq]
    exact hcl_stab

/-- **Corollary 1 (Almost-Sure Stochastic Stability)**: over a measurable space `(Ω, P)`, if
`M` has `HasLpGain p M γM`, `plantOp` is `IsLpStable p`, `D ω` is causal for all `ω`,
`∀ᵐ ω ∂P, ∀ t, ‖D ω (w ω) t‖ ≤ 1`, and `∀ᵐ ω ∂P, Memℓp (w ω) (ENNReal.ofReal p)`, then every
realization `polarControlNorm M (D ω)` is causal and `P`-almost surely `lpNorm p (u ω) ≤
γM * lpNorm p (w ω)` and `(x ω, u ω) ∈ ℓ_p`. -/
theorem corollary_1_stochastic_ae {Ω W V_M U X : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [NormedAddCommGroup W] [NormedAddCommGroup V_M]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X]
    {p : ℝ} (hp1 : 1 ≤ p)
    {plantOp : (ℕ → U × W) → (ℕ → X)} (hPlant : IsLpStable p plantOp)
    {M : (ℕ → W) → (ℕ → V_M)} {γM : ℝ} (hM : HasLpGain p M γM)
    (w : Ω → ℕ → W) (D : Ω → (ℕ → W) → (ℕ → U))
    (hD_causal : ∀ ω, IsCausal (D ω))
    (hw_mem : ∀ᵐ ω ∂P, Memℓp (w ω) (ENNReal.ofReal p))
    (hD_bd : ∀ᵐ ω ∂P, ∀ t, ‖D ω (w ω) t‖ ≤ 1) :
    (∀ ω, IsCausal (polarControlNorm M (D ω))) ∧
      ∀ᵐ ω ∂P,
        let u := polarControlNorm M (D ω) (w ω)
        let x := plantOp (fun s ↦ (u s, w ω s))
        Memℓp u (ENNReal.ofReal p) ∧
          lpNorm p u ≤ γM * lpNorm p (w ω) ∧
          Memℓp (fun t ↦ (x t, u t)) (ENNReal.ofReal p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  rw [hasLpGain_iff] at hM
  rw [isLpStable_iff] at hPlant
  obtain ⟨hM_causal, _, hM_gain⟩ := hM
  obtain ⟨_, hPlant_mem⟩ := hPlant
  refine ⟨fun ω ↦ isCausal_polarControlNorm hM_causal (hD_causal ω), ?_⟩
  filter_upwards [hw_mem, hD_bd] with ω hwω hDω
  dsimp only
  obtain ⟨hMw_mem, hMw_norm⟩ := hM_gain (w ω) hwω
  obtain ⟨hu_mem, hu_norm⟩ := memℓp_and_lpNorm_le_of_pointwise hp_pos zero_le_one
    (polarControlNorm M (D ω) (w ω)) hMw_mem
    fun t ↦ by
      rw [polarControlNorm_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hDω t)
  rw [one_mul] at hu_norm
  have huw_mem : Memℓp (fun s ↦ (polarControlNorm M (D ω) (w ω) s, w ω s)) (ENNReal.ofReal p) :=
    (hu_mem.norm.add hwω.norm).mono fun s ↦ by
      change ‖(polarControlNorm M (D ω) (w ω) s, w ω s)‖ ≤
        ‖polarControlNorm M (D ω) (w ω) s‖ + ‖w ω s‖
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hx_mem := hPlant_mem _ huw_mem
  have hpair_mem : Memℓp (fun t ↦ (plantOp (fun s ↦ (polarControlNorm M (D ω) (w ω) s, w ω s)) t,
      polarControlNorm M (D ω) (w ω) t)) (ENNReal.ofReal p) :=
    (hx_mem.norm.add hu_mem.norm).mono fun t ↦ by
      change ‖(plantOp (fun s ↦ (polarControlNorm M (D ω) (w ω) s, w ω s)) t,
          polarControlNorm M (D ω) (w ω) t)‖ ≤
        ‖plantOp (fun s ↦ (polarControlNorm M (D ω) (w ω) s, w ω s)) t‖ +
          ‖polarControlNorm M (D ω) (w ω) t‖
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact ⟨hu_mem, hu_norm.trans hMw_norm, hpair_mem⟩

/-- **Corollary 1 (Markov-Kernel Policy Support Formulation)**: if `κ t` is a Markov kernel
mapping state histories `Fin (t + 1) → X` to distributions on `U` concentrated on the unit ball
`{d : U | ‖d‖ ≤ 1}`, then `κ t (seqPrefix x t)` assigns probability `1` to `{d : U | ‖d‖ ≤ 1}`. -/
theorem corollary_1_kernel_ae {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [NormedAddCommGroup U] [OpensMeasurableSpace U]
    (κ : ∀ t : ℕ, Kernel (Fin (t + 1) → X) U) [∀ t, IsMarkovKernel (κ t)]
    (hsupp : ∀ t (hist : Fin (t + 1) → X), ∀ᵐ d ∂(κ t hist), ‖d‖ ≤ 1)
    (x : ℕ → X) (t : ℕ) :
    (κ t (seqPrefix x t)) {d : U | ‖d‖ ≤ 1} = 1 := by
  have h0 : (κ t (seqPrefix x t)) {d : U | ‖d‖ ≤ 1}ᶜ = 0 :=
    ae_iff.mp (hsupp t (seqPrefix x t))
  have hsum := measure_add_measure_compl (s := {d : U | ‖d‖ ≤ 1})
    (measurableSet_le measurable_norm measurable_const) (μ := κ t (seqPrefix x t))
  rw [h0, add_zero, measure_univ] at hsum
  exact hsum

end Corollary1

end Papers.arxiv_2512_18540
