module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biswajit Kumar Sahoo, Pedro Machado, Isibor
   Kennedy Ihianle, Andreas Oikonomou, Srinivas Boppu, "SteganoSNN: SNN-Based Audio-in-Image
   Steganography with Encryption", arXiv:2511.06573, https://arxiv.org/abs/2511.06573. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2511_06573.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leaky Integrate-and-Fire (LIF) Neuron Dynamics and Algorithm 1

Analytical formalization of the constant-current Leaky Integrate-and-Fire (LIF) neuron model
used to generate reproducible spike trains in SteganoSNN (`arXiv:2511.06573`, Section 2
`main.tex:127-129`, Section 3.2 `main.tex:222-224`, Algorithm 1 `main.tex:228-261`, and
Table 1 `main.tex:264-289`).

Under constant DC input current `I` with no synaptic pulse inputs, the membrane potential `V(t)`
obeys the linear first-order differential equation
`τ_m · V'(t) = -(V(t) - E_L) + R · I` with `R = τ_m / C_m`, resetting to `V_reset` after an
absolute refractory period `t_ref` whenever `V` crosses `V_th`.

## Main definitions

* `LIFParams.resistance`, `LIFParams.vInf`, `LIFParams.rheobaseCurrent`: input resistance,
  asymptotic steady-state potential, and critical firing threshold current.
* `LIFParams.membranePotential`: closed-form subthreshold membrane potential trajectory.
* `LIFParams.firstSpikeTime`, `LIFParams.interSpikeInterval`, `LIFParams.spikeTime`: exact
  threshold-crossing times for suprathreshold constant current.
* `LIFParams.spikeCount`: exact number of spikes emitted within `[0, T_sim]`.

## Main results

* `LIFParams.hasDerivAt_membranePotential`: verifies that `membranePotential` solves the LIF
  membrane differential equation with initial condition `V(0) = v₀`.
* `LIFParams.membranePotential_lt_vTh_of_le_rheobase` &
  `LIFParams.spikeCount_eq_zero_of_le_rheobase`: sub-rheobase currents never fire.
* `LIFParams.firstSpikeTime_strictAntiOn`, `LIFParams.interSpikeInterval_strictAntiOn`,
  `LIFParams.spikeTime_strictAntiOn`: every `k`-th spike time is strictly decreasing in input
  current `I > I_rheo` (explaining why `(timestamp, keyIndex)` uniquely identifies the current
  level and digit).
* `LIFParams.lt_spikeCount_iff` & `LIFParams.spikeCount_monotone`: exact characterization and
  monotonicity of spike count in input current.
* `LIFParams.exists_current_spikeCount_ge`: suprathreshold currents achieve every firing count
  strictly below `T_sim / t_ref`.
* `steganosnn_algorithm1_hits_every_digit_level`: under Table 1 parameters (`I_start = 370 pA`,
  `ΔI = 1 pA`), Algorithm 1's discrete current sweep hits every consecutive spike count
  `0, 1, …, 9`, proving finite termination of Algorithm 1 (`main.tex:241-256`).
-/

public section

namespace Papers.arxiv_2511_06573

namespace LIFParams

/-- Membrane input resistance `R = τ_m / C_m` (in `mV / pA` under Table 1 units). -/
noncomputable def resistance (p : LIFParams) : ℝ := p.tauM / p.cm

/-- Steady-state membrane potential `V_∞(I) = E_L + R · I` under constant current `I`. -/
noncomputable def vInf (p : LIFParams) (I : ℝ) : ℝ := p.eL + p.resistance * I

/-- Critical rheobase current `I_rheo = (V_th - E_L) / R` above which the neuron fires. -/
noncomputable def rheobaseCurrent (p : LIFParams) : ℝ := (p.vTh - p.eL) / p.resistance

/-- Subthreshold membrane potential trajectory
`V(t) = V_∞(I) + (v₀ - V_∞(I)) · exp(-t / τ_m)` starting from `V(0) = v₀`. -/
noncomputable def membranePotential (p : LIFParams) (I v₀ t : ℝ) : ℝ :=
  p.vInf I + (v₀ - p.vInf I) * Real.exp (-t / p.tauM)

/-- Exact time of the first threshold crossing from `vInit` for suprathreshold current `I`:
`t₁(I) = τ_m · ln((V_∞(I) - V_init) / (V_∞(I) - V_th))`. -/
noncomputable def firstSpikeTime (p : LIFParams) (I : ℝ) : ℝ :=
  p.tauM * Real.log ((p.vInf I - p.vInit) / (p.vInf I - p.vTh))

/-- Exact inter-spike interval `ISI(I) = t_ref + τ_m · ln((V_∞(I) - V_reset) / (V_∞(I) - V_th))`
between consecutive spikes after resetting to `V_reset`. -/
noncomputable def interSpikeInterval (p : LIFParams) (I : ℝ) : ℝ :=
  p.tRef + p.tauM * Real.log ((p.vInf I - p.vReset) / (p.vInf I - p.vTh))

/-- Exact time of the `k`-th spike (0-indexed: `k = 0` is the first spike). -/
noncomputable def spikeTime (p : LIFParams) (I : ℝ) (k : ℕ) : ℝ :=
  p.firstSpikeTime I + (k : ℝ) * p.interSpikeInterval I

/-- Total number of spikes emitted within the simulation window `[0, T_sim]` under constant
input current `I`. -/
noncomputable def spikeCount (p : LIFParams) (I : ℝ) : ℕ :=
  if p.rheobaseCurrent < I ∧ p.firstSpikeTime I ≤ p.tSim then
    1 + Nat.floor ((p.tSim - p.firstSpikeTime I) / p.interSpikeInterval I)
  else
    0

/-- Characterization of `resistance`. -/
theorem resistance_eq (p : LIFParams) : p.resistance = p.tauM / p.cm := by
  simp only [resistance]

/-- Characterization of `vInf`. -/
theorem vInf_eq (p : LIFParams) (I : ℝ) : p.vInf I = p.eL + p.resistance * I := by
  simp only [vInf]

/-- Characterization of `rheobaseCurrent`. -/
theorem rheobaseCurrent_eq (p : LIFParams) :
    p.rheobaseCurrent = (p.vTh - p.eL) / p.resistance := by
  simp only [rheobaseCurrent]

/-- Characterization of `spikeTime`. -/
theorem spikeTime_eq (p : LIFParams) (I : ℝ) (k : ℕ) :
    p.spikeTime I k = p.firstSpikeTime I + (k : ℝ) * p.interSpikeInterval I := by
  simp only [spikeTime]

/-- Membrane resistance is strictly positive for valid LIF parameters. -/
theorem resistance_pos {p : LIFParams} (hp : p.Admissible) : 0 < p.resistance :=
  div_pos hp.tauM_pos hp.cm_pos

/-- Steady-state potential strictly exceeds threshold iff input current exceeds rheobase. -/
theorem vTh_lt_vInf_iff {p : LIFParams} (hp : p.Admissible) (I : ℝ) :
    p.vTh < p.vInf I ↔ p.rheobaseCurrent < I := by
  have hR := resistance_pos hp
  rw [vInf_eq, rheobaseCurrent_eq, div_lt_iff₀ hR]
  constructor <;> intro h <;> linarith

/-- Steady-state potential is at most threshold iff input current is at most rheobase. -/
theorem vInf_le_vTh_iff {p : LIFParams} (hp : p.Admissible) (I : ℝ) :
    p.vInf I ≤ p.vTh ↔ I ≤ p.rheobaseCurrent := by
  rw [← not_lt, ← not_lt, vTh_lt_vInf_iff hp]

/-- Initial condition: `membranePotential I v₀ 0 = v₀`. -/
@[simp] theorem membranePotential_zero (p : LIFParams) (I v₀ : ℝ) :
    p.membranePotential I v₀ 0 = v₀ := by
  simp [membranePotential]

/-- The closed-form trajectory `membranePotential I v₀` satisfies the exact LIF membrane
differential equation `τ_m · V'(t) = -(V(t) - E_L) + R · I` (`main.tex:127`). -/
theorem hasDerivAt_membranePotential {p : LIFParams} (hp : p.Admissible) (I v₀ t : ℝ) :
    HasDerivAt (p.membranePotential I v₀)
      ((-(p.membranePotential I v₀ t - p.eL) + p.resistance * I) / p.tauM) t := by
  have htau : p.tauM ≠ 0 := hp.tauM_pos.ne'
  have h1 : HasDerivAt (fun s : ℝ => -s / p.tauM) (-1 / p.tauM) t := by
    simpa using ((hasDerivAt_id t).neg).div_const p.tauM
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s / p.tauM))
      (Real.exp (-t / p.tauM) * (-1 / p.tauM)) t := h1.exp
  have h3 : HasDerivAt (p.membranePotential I v₀)
      ((v₀ - p.vInf I) * (Real.exp (-t / p.tauM) * (-1 / p.tauM))) t :=
    (h2.const_mul (v₀ - p.vInf I)).const_add (p.vInf I)
  refine h3.congr_deriv ?_
  dsimp only [membranePotential, vInf]
  field_simp [htau]
  ring

/-- Below or at rheobase current, a neuron starting strictly below threshold never reaches
`V_th` for any `t ≥ 0`. -/
theorem membranePotential_lt_vTh_of_le_rheobase {p : LIFParams} (hp : p.Admissible)
    {I v₀ t : ℝ} (hv : v₀ < p.vTh) (hI : I ≤ p.rheobaseCurrent) (ht : 0 ≤ t) :
    p.membranePotential I v₀ t < p.vTh := by
  have hvInf : p.vInf I ≤ p.vTh := (vInf_le_vTh_iff hp I).mpr hI
  have hexp_pos : 0 < Real.exp (-t / p.tauM) := Real.exp_pos _
  have hexp_le : Real.exp (-t / p.tauM) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hp.tauM_pos.le
  dsimp only [membranePotential]
  have hconv : p.vInf I + (v₀ - p.vInf I) * Real.exp (-t / p.tauM) =
      (1 - Real.exp (-t / p.tauM)) * p.vInf I + Real.exp (-t / p.tauM) * v₀ := by ring
  rw [hconv]
  have h1 : (1 - Real.exp (-t / p.tauM)) * p.vInf I ≤ (1 - Real.exp (-t / p.tauM)) * p.vTh :=
    mul_le_mul_of_nonneg_left hvInf (by linarith)
  have h2 : Real.exp (-t / p.tauM) * v₀ < Real.exp (-t / p.tauM) * p.vTh :=
    mul_lt_mul_of_pos_left hv hexp_pos
  linarith

/-- Any current at or below rheobase produces zero spikes. -/
theorem spikeCount_eq_zero_of_le_rheobase {p : LIFParams} {I : ℝ}
    (hI : I ≤ p.rheobaseCurrent) : p.spikeCount I = 0 := by
  dsimp only [spikeCount]
  have hnot : ¬(p.rheobaseCurrent < I ∧ p.firstSpikeTime I ≤ p.tSim) := by
    intro ⟨hlt, _⟩; linarith
  simp only [hnot, ↓reduceIte]

/-- For suprathreshold current `I > I_rheo`, the first spike time is strictly positive. -/
theorem firstSpikeTime_pos {p : LIFParams} (hp : p.Admissible) {I : ℝ}
    (hI : p.rheobaseCurrent < I) : 0 < p.firstSpikeTime I := by
  have hvInf : p.vTh < p.vInf I := (vTh_lt_vInf_iff hp I).mpr hI
  have hden : 0 < p.vInf I - p.vTh := by linarith
  have hratio : 1 < (p.vInf I - p.vInit) / (p.vInf I - p.vTh) := by
    rw [one_lt_div hden]
    linarith [hp.vInit_lt_vTh]
  dsimp only [firstSpikeTime]
  exact mul_pos hp.tauM_pos (Real.log_pos hratio)

/-- For suprathreshold current `I > I_rheo`, the inter-spike interval strictly exceeds `t_ref`. -/
theorem interSpikeInterval_gt_tRef {p : LIFParams} (hp : p.Admissible) {I : ℝ}
    (hI : p.rheobaseCurrent < I) : p.tRef < p.interSpikeInterval I := by
  have hvInf : p.vTh < p.vInf I := (vTh_lt_vInf_iff hp I).mpr hI
  have hden : 0 < p.vInf I - p.vTh := by linarith
  have hratio : 1 < (p.vInf I - p.vReset) / (p.vInf I - p.vTh) := by
    rw [one_lt_div hden]
    linarith [hp.vReset_lt_vTh]
  have hlog : 0 < p.tauM * Real.log ((p.vInf I - p.vReset) / (p.vInf I - p.vTh)) :=
    mul_pos hp.tauM_pos (Real.log_pos hratio)
  dsimp only [interSpikeInterval]
  linarith

/-- For suprathreshold current `I > I_rheo`, the inter-spike interval is strictly positive. -/
theorem interSpikeInterval_pos {p : LIFParams} (hp : p.Admissible) {I : ℝ}
    (hI : p.rheobaseCurrent < I) : 0 < p.interSpikeInterval I :=
  lt_trans hp.tRef_pos (interSpikeInterval_gt_tRef hp hI)

/-- At `t = firstSpikeTime I`, the membrane potential reaches `V_th` exactly. -/
theorem membranePotential_firstSpikeTime {p : LIFParams} (hp : p.Admissible) {I : ℝ}
    (hI : p.rheobaseCurrent < I) :
    p.membranePotential I p.vInit (p.firstSpikeTime I) = p.vTh := by
  have hvInf : p.vTh < p.vInf I := (vTh_lt_vInf_iff hp I).mpr hI
  have hden : 0 < p.vInf I - p.vTh := by linarith
  have hnum : 0 < p.vInf I - p.vInit := by linarith [hp.vInit_lt_vTh]
  have htau : p.tauM ≠ 0 := hp.tauM_pos.ne'
  dsimp only [membranePotential, firstSpikeTime]
  have harg : -(p.tauM * Real.log ((p.vInf I - p.vInit) / (p.vInf I - p.vTh))) / p.tauM =
      Real.log ((p.vInf I - p.vTh) / (p.vInf I - p.vInit)) := by
    rw [neg_div, mul_div_cancel_left₀ _ htau, ← Real.log_inv, inv_div]
  rw [harg, Real.exp_log (div_pos hden hnum)]
  field_simp [hnum.ne']
  ring

/-- Strictly before `firstSpikeTime I`, the membrane potential remains strictly below `V_th`. -/
theorem membranePotential_lt_vTh_before_firstSpike {p : LIFParams} (hp : p.Admissible)
    {I t : ℝ} (hI : p.rheobaseCurrent < I) (ht : t < p.firstSpikeTime I) :
    p.membranePotential I p.vInit t < p.vTh := by
  have hvInf : p.vTh < p.vInf I := (vTh_lt_vInf_iff hp I).mpr hI
  have hcoeff : p.vInit - p.vInf I < 0 := by linarith [hp.vInit_lt_vTh]
  have hexp : Real.exp (-p.firstSpikeTime I / p.tauM) < Real.exp (-t / p.tauM) := by
    apply Real.exp_lt_exp.mpr
    exact div_lt_div_of_pos_right (neg_lt_neg ht) hp.tauM_pos
  have heq := membranePotential_firstSpikeTime hp hI
  dsimp only [membranePotential] at heq ⊢
  nlinarith

/-- Helper: for any `v < V_th`, `I ↦ (V_∞(I) - v) / (V_∞(I) - V_th)` is strictly decreasing
on `(I_rheo, ∞)`. -/
private lemma ratio_strictAntiOn {p : LIFParams} (hp : p.Admissible) {v : ℝ} (hv : v < p.vTh) :
    StrictAntiOn (fun I => (p.vInf I - v) / (p.vInf I - p.vTh))
      (Set.Ioi p.rheobaseCurrent) := by
  intro I₁ hI₁ I₂ hI₂ hlt
  have hR := resistance_pos hp
  have hv1 : p.vTh < p.vInf I₁ := (vTh_lt_vInf_iff hp I₁).mpr hI₁
  have hv2 : p.vTh < p.vInf I₂ := (vTh_lt_vInf_iff hp I₂).mpr hI₂
  have hstep : p.vInf I₁ < p.vInf I₂ := by
    rw [vInf_eq, vInf_eq]
    nlinarith
  have hd1 : 0 < p.vInf I₁ - p.vTh := by linarith
  have hd2 : 0 < p.vInf I₂ - p.vTh := by linarith
  have hrew1 : (p.vInf I₁ - v) / (p.vInf I₁ - p.vTh) =
      1 + (p.vTh - v) / (p.vInf I₁ - p.vTh) := by field_simp [hd1.ne']; ring
  have hrew2 : (p.vInf I₂ - v) / (p.vInf I₂ - p.vTh) =
      1 + (p.vTh - v) / (p.vInf I₂ - p.vTh) := by field_simp [hd2.ne']; ring
  dsimp only
  rw [hrew1, hrew2]
  have hdiff : 0 < p.vTh - v := by linarith
  have hinv : (p.vTh - v) / (p.vInf I₂ - p.vTh) < (p.vTh - v) / (p.vInf I₁ - p.vTh) :=
    div_lt_div_of_pos_left hdiff hd1 (by linarith)
  linarith

/-- First-spike time is strictly decreasing in suprathreshold input current `I > I_rheo`. -/
theorem firstSpikeTime_strictAntiOn {p : LIFParams} (hp : p.Admissible) :
    StrictAntiOn p.firstSpikeTime (Set.Ioi p.rheobaseCurrent) := by
  intro I₁ hI₁ I₂ hI₂ hlt
  have hratio := ratio_strictAntiOn hp hp.vInit_lt_vTh hI₁ hI₂ hlt
  have hv2 : p.vTh < p.vInf I₂ := (vTh_lt_vInf_iff hp I₂).mpr hI₂
  have hpos2 : 0 < (p.vInf I₂ - p.vInit) / (p.vInf I₂ - p.vTh) :=
    div_pos (by linarith [hp.vInit_lt_vTh]) (by linarith)
  have hlog := Real.log_lt_log hpos2 hratio
  dsimp only [firstSpikeTime]
  exact mul_lt_mul_of_pos_left hlog hp.tauM_pos

/-- Inter-spike interval is strictly decreasing in suprathreshold input current `I > I_rheo`. -/
theorem interSpikeInterval_strictAntiOn {p : LIFParams} (hp : p.Admissible) :
    StrictAntiOn p.interSpikeInterval (Set.Ioi p.rheobaseCurrent) := by
  intro I₁ hI₁ I₂ hI₂ hlt
  have hratio := ratio_strictAntiOn hp hp.vReset_lt_vTh hI₁ hI₂ hlt
  have hv2 : p.vTh < p.vInf I₂ := (vTh_lt_vInf_iff hp I₂).mpr hI₂
  have hpos2 : 0 < (p.vInf I₂ - p.vReset) / (p.vInf I₂ - p.vTh) :=
    div_pos (by linarith [hp.vReset_lt_vTh]) (by linarith)
  have hlog := Real.log_lt_log hpos2 hratio
  dsimp only [interSpikeInterval]
  linarith [mul_lt_mul_of_pos_left hlog hp.tauM_pos]

/-- Every `k`-th spike time `I ↦ spikeTime I k` is strictly decreasing on `(I_rheo, ∞)`. -/
theorem spikeTime_strictAntiOn {p : LIFParams} (hp : p.Admissible) (k : ℕ) :
    StrictAntiOn (fun I => p.spikeTime I k) (Set.Ioi p.rheobaseCurrent) := by
  intro I₁ hI₁ I₂ hI₂ hlt
  have h1 := firstSpikeTime_strictAntiOn hp hI₁ hI₂ hlt
  have h2 := interSpikeInterval_strictAntiOn hp hI₁ hI₂ hlt
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  dsimp only
  rw [spikeTime_eq, spikeTime_eq]
  nlinarith

/-- Consequence of `spikeTime_strictAntiOn`: distinct suprathreshold input currents can never
produce the same spike timestamp at the same ordinal spike index `k`. -/
theorem current_eq_of_spikeTime_eq {p : LIFParams} (hp : p.Admissible) {I₁ I₂ : ℝ} {k : ℕ}
    (hI₁ : p.rheobaseCurrent < I₁) (hI₂ : p.rheobaseCurrent < I₂)
    (heq : p.spikeTime I₁ k = p.spikeTime I₂ k) : I₁ = I₂ :=
  (spikeTime_strictAntiOn hp k).injOn hI₁ hI₂ heq

/-- Exact characterization of `spikeCount`: for suprathreshold `I`, spike index `k` occurs
within `[0, T_sim]` iff `k < p.spikeCount I`. -/
theorem lt_spikeCount_iff {p : LIFParams} (hp : p.Admissible) {I : ℝ}
    (hI : p.rheobaseCurrent < I) (k : ℕ) :
    k < p.spikeCount I ↔ p.spikeTime I k ≤ p.tSim := by
  have hisi := interSpikeInterval_pos hp hI
  dsimp only [spikeCount]
  by_cases hfirst : p.firstSpikeTime I ≤ p.tSim
  · have hcond : p.rheobaseCurrent < I ∧ p.firstSpikeTime I ≤ p.tSim := ⟨hI, hfirst⟩
    simp only [hcond, and_self, ↓reduceIte]
    rw [spikeTime_eq]
    have hnonneg : 0 ≤ (p.tSim - p.firstSpikeTime I) / p.interSpikeInterval I :=
      div_nonneg (by linarith) hisi.le
    constructor
    · intro hk
      have hle : (k : ℝ) ≤ (Nat.floor ((p.tSim - p.firstSpikeTime I) /
          p.interSpikeInterval I) : ℝ) := by
        exact_mod_cast (show k ≤ Nat.floor ((p.tSim - p.firstSpikeTime I) /
          p.interSpikeInterval I) by omega)
      have hfl := Nat.floor_le hnonneg
      have hmul : (k : ℝ) * p.interSpikeInterval I ≤ p.tSim - p.firstSpikeTime I := by
        have hstep : (k : ℝ) ≤ (p.tSim - p.firstSpikeTime I) / p.interSpikeInterval I :=
          le_trans hle hfl
        exact (le_div_iff₀ hisi).mp hstep
      linarith
    · intro hle
      have hdiv : (k : ℝ) ≤ (p.tSim - p.firstSpikeTime I) / p.interSpikeInterval I := by
        rw [le_div_iff₀ hisi]
        linarith
      have hfl : k ≤ Nat.floor ((p.tSim - p.firstSpikeTime I) / p.interSpikeInterval I) :=
        Nat.le_floor hdiv
      omega
  · have hcond : ¬(p.rheobaseCurrent < I ∧ p.firstSpikeTime I ≤ p.tSim) :=
      fun h => hfirst h.2
    simp only [hcond, ↓reduceIte]
    rw [spikeTime_eq]
    have hk : (0 : ℝ) ≤ (k : ℝ) * p.interSpikeInterval I :=
      mul_nonneg (Nat.cast_nonneg k) hisi.le
    constructor
    · intro h; omega
    · intro h; exfalso; linarith

/-- Spike count in `[0, T_sim]` is monotonically non-decreasing in input current `I`
(justifying Algorithm 1's upward current sweep, `main.tex:222-256`). -/
theorem spikeCount_monotone {p : LIFParams} (hp : p.Admissible) : Monotone p.spikeCount := by
  intro I₁ I₂ hle
  by_cases h1 : I₁ ≤ p.rheobaseCurrent
  · rw [spikeCount_eq_zero_of_le_rheobase h1]
    exact Nat.zero_le _
  · push Not at h1
    have h2 : p.rheobaseCurrent < I₂ := lt_of_lt_of_le h1 hle
    by_cases hpos : p.spikeCount I₁ = 0
    · rw [hpos]; exact Nat.zero_le _
    · have hk : p.spikeCount I₁ - 1 < p.spikeCount I₁ := by omega
      have htime1 : p.spikeTime I₁ (p.spikeCount I₁ - 1) ≤ p.tSim :=
        (lt_spikeCount_iff hp h1 _).mp hk
      have htime2 : p.spikeTime I₂ (p.spikeCount I₁ - 1) ≤
          p.spikeTime I₁ (p.spikeCount I₁ - 1) := by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact (spikeTime_strictAntiOn hp _ h1 h2 hlt).le
      have hk2 : p.spikeCount I₁ - 1 < p.spikeCount I₂ :=
        (lt_spikeCount_iff hp h2 _).mpr (le_trans htime2 htime1)
      omega

/-- Refractory upper bound on spike count: whenever `0 < spikeCount I`,
`(spikeCount I - 1) · t_ref < T_sim`. -/
theorem spikeCount_mul_tRef_lt {p : LIFParams} (hp : p.Admissible) (I : ℝ)
    (hpos : 0 < p.spikeCount I) :
    ((p.spikeCount I - 1 : ℕ) : ℝ) * p.tRef < p.tSim := by
  have hI : p.rheobaseCurrent < I := by
    by_contra h
    push Not at h
    rw [spikeCount_eq_zero_of_le_rheobase h] at hpos
    omega
  have htime : p.spikeTime I (p.spikeCount I - 1) ≤ p.tSim :=
    (lt_spikeCount_iff hp hI _).mp (by omega)
  have hf := firstSpikeTime_pos hp hI
  have hisi := interSpikeInterval_gt_tRef hp hI
  rw [spikeTime_eq] at htime
  have hnn : (0 : ℝ) ≤ ((p.spikeCount I - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Any spike count `n` satisfying `n · t_ref < T_sim` is attained or exceeded by sufficiently
large constant input current `I > I_rheo`. -/
theorem exists_current_spikeCount_ge {p : LIFParams} (hp : p.Admissible) (n : ℕ)
    (hn : (n : ℝ) * p.tRef < p.tSim) :
    ∃ I : ℝ, p.rheobaseCurrent < I ∧ n ≤ p.spikeCount I := by
  cases n with
  | zero =>
    exact ⟨p.rheobaseCurrent + 1, by linarith, Nat.zero_le _⟩
  | succ m =>
    have hR := resistance_pos hp
    have hgap : 0 < p.tSim - (m : ℝ) * p.tRef := by
      have : ((m + 1 : ℕ) : ℝ) * p.tRef = (m : ℝ) * p.tRef + p.tRef := by push_cast; ring
      linarith [hp.tRef_pos]
    let num : ℝ := p.tauM * ((p.vTh - p.vInit) + (m : ℝ) * (p.vTh - p.vReset))
    have hnum_pos : 0 < num := by
      apply mul_pos hp.tauM_pos
      have h1 : 0 < p.vTh - p.vInit := by linarith [hp.vInit_lt_vTh]
      have h2 : 0 ≤ (m : ℝ) * (p.vTh - p.vReset) :=
        mul_nonneg (Nat.cast_nonneg m) (by linarith [hp.vReset_lt_vTh])
      linarith
    let δ : ℝ := num / (p.tSim - (m : ℝ) * p.tRef) + 1
    have hδ_pos : 0 < δ := by positivity
    let I : ℝ := (p.vTh - p.eL + δ) / p.resistance
    have hvInf : p.vInf I = p.vTh + δ := by
      rw [vInf_eq]
      dsimp only [I]
      field_simp [hR.ne']
      ring
    have hI_gt : p.rheobaseCurrent < I := by
      rw [← vTh_lt_vInf_iff hp, hvInf]
      linarith
    refine ⟨I, hI_gt, ?_⟩
    have hm_lt : m < p.spikeCount I := by
      rw [lt_spikeCount_iff hp hI_gt, spikeTime_eq]
      have h1 : Real.log ((p.vInf I - p.vInit) / (p.vInf I - p.vTh)) ≤
          (p.vTh - p.vInit) / δ := by
        rw [hvInf]
        have heq : (p.vTh + δ - p.vInit) / (p.vTh + δ - p.vTh) = 1 + (p.vTh - p.vInit) / δ := by
          field_simp [hδ_pos.ne']; ring
        rw [heq]
        have hpos : 0 < 1 + (p.vTh - p.vInit) / δ := by
          have : 0 < (p.vTh - p.vInit) / δ := div_pos (by linarith [hp.vInit_lt_vTh]) hδ_pos
          linarith
        linarith [Real.log_le_sub_one_of_pos hpos]
      have h2 : Real.log ((p.vInf I - p.vReset) / (p.vInf I - p.vTh)) ≤
          (p.vTh - p.vReset) / δ := by
        rw [hvInf]
        have heq : (p.vTh + δ - p.vReset) / (p.vTh + δ - p.vTh) =
            1 + (p.vTh - p.vReset) / δ := by
          field_simp [hδ_pos.ne']; ring
        rw [heq]
        have hpos : 0 < 1 + (p.vTh - p.vReset) / δ := by
          have : 0 < (p.vTh - p.vReset) / δ := div_pos (by linarith [hp.vReset_lt_vTh]) hδ_pos
          linarith
        linarith [Real.log_le_sub_one_of_pos hpos]
      have hbound : p.firstSpikeTime I + (m : ℝ) * p.interSpikeInterval I ≤
          (m : ℝ) * p.tRef + num / δ := by
        dsimp only [firstSpikeTime, interSpikeInterval, num]
        have htau := hp.tauM_pos.le
        have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hstep1 : p.tauM * Real.log ((p.vInf I - p.vInit) / (p.vInf I - p.vTh)) ≤
            p.tauM * ((p.vTh - p.vInit) / δ) := mul_le_mul_of_nonneg_left h1 htau
        have hstep2 : (m : ℝ) * (p.tauM *
            Real.log ((p.vInf I - p.vReset) / (p.vInf I - p.vTh))) ≤
            (m : ℝ) * (p.tauM * ((p.vTh - p.vReset) / δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 htau) hm_nn
        have hsum : p.tauM * ((p.vTh - p.vInit) / δ) +
            (m : ℝ) * (p.tauM * ((p.vTh - p.vReset) / δ)) =
            p.tauM * ((p.vTh - p.vInit) + (m : ℝ) * (p.vTh - p.vReset)) / δ := by
          field_simp [hδ_pos.ne']
        linarith
      have hnum_le : num / δ ≤ p.tSim - (m : ℝ) * p.tRef := by
        rw [div_le_iff₀ hδ_pos]
        dsimp only [δ]
        have : (p.tSim - (m : ℝ) * p.tRef) * (num / (p.tSim - (m : ℝ) * p.tRef) + 1) =
            num + (p.tSim - (m : ℝ) * p.tRef) := by field_simp [hgap.ne']
        linarith
      linarith
    omega

end LIFParams

/-! ### Table 1 Calibration & Termination of Algorithm 1 (`main.tex:228-289`) -/

/-- Input resistance of Table 1's LIF neuron is `10 / 250 = 1 / 25` (`0.04 mV/pA`). -/
theorem steganosnnLIFParams_resistance : steganosnnLIFParams.resistance = 1 / 25 := by
  rw [LIFParams.resistance_eq]
  norm_num [steganosnnLIFParams_tauM, steganosnnLIFParams_cm]

/-- Rheobase current of Table 1's LIF neuron is `500 pA`. -/
theorem steganosnnLIFParams_rheobase : steganosnnLIFParams.rheobaseCurrent = 500 := by
  rw [LIFParams.rheobaseCurrent_eq, steganosnnLIFParams_resistance]
  norm_num [steganosnnLIFParams_vTh, steganosnnLIFParams_eL]

/-- At Algorithm 1's starting current `I_start = 370 pA` (`main.tex:236`, Table 1),
Table 1's LIF neuron is subthreshold and produces `0` spikes. -/
theorem steganosnnLIFParams_spikeCount_start :
    steganosnnLIFParams.spikeCount 370 = 0 := by
  apply LIFParams.spikeCount_eq_zero_of_le_rheobase
  rw [steganosnnLIFParams_rheobase]
  norm_num

private lemma exp_one_bounds : (2.71 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 2.72 := by
  exact ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

private lemma steganosnn_vInf_eq (I : ℝ) : steganosnnLIFParams.vInf I = I / 25 := by
  rw [LIFParams.vInf_eq, steganosnnLIFParams_resistance]
  simp only [steganosnnLIFParams_eL, zero_add]
  ring

private lemma steganosnn_spikeCount_506_ge_one :
    1 ≤ steganosnnLIFParams.spikeCount 506 := by
  have hp := steganosnnLIFParams_admissible
  have hI : steganosnnLIFParams.rheobaseCurrent < 506 := by
    rw [steganosnnLIFParams_rheobase]; norm_num
  have h0 : 0 < steganosnnLIFParams.spikeCount 506 := by
    rw [LIFParams.lt_spikeCount_iff hp hI, LIFParams.spikeTime_eq]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    dsimp only [LIFParams.firstSpikeTime]
    rw [steganosnn_vInf_eq]
    simp only [steganosnnLIFParams_tauM, steganosnnLIFParams_vInit, steganosnnLIFParams_vTh,
      steganosnnLIFParams_tSim]
    have hlog : Real.log ((506 / 25 - -70) / (506 / 25 - 20)) ≤ 6 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have hexp6 : Real.exp (6 : ℝ) = (Real.exp 1) ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp6]
      have hlow : (2.71 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
        pow_lt_pow_left₀ exp_one_bounds.1 (by norm_num) (by norm_num)
      linarith [show ((506 : ℝ) / 25 - -70) / (506 / 25 - 20) ≤ (2.71 : ℝ) ^ 6 by norm_num]
    linarith
  omega

private lemma steganosnn_spikeCount_507_le_one :
    steganosnnLIFParams.spikeCount 507 ≤ 1 := by
  have hp := steganosnnLIFParams_admissible
  have hI : steganosnnLIFParams.rheobaseCurrent < 507 := by
    rw [steganosnnLIFParams_rheobase]; norm_num
  by_contra hgt
  push Not at hgt
  have htime := (LIFParams.lt_spikeCount_iff hp hI 1).mp hgt
  rw [LIFParams.spikeTime_eq] at htime
  dsimp only [LIFParams.firstSpikeTime, LIFParams.interSpikeInterval] at htime
  rw [steganosnn_vInf_eq] at htime
  simp only [Nat.cast_one, one_mul, steganosnnLIFParams_tauM, steganosnnLIFParams_vInit,
    steganosnnLIFParams_vTh, steganosnnLIFParams_vReset, steganosnnLIFParams_tRef,
    steganosnnLIFParams_tSim] at htime
  have h1 : 5 < Real.log ((507 / 25 - -70) / (507 / 25 - 20)) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hexp5 : Real.exp (5 : ℝ) = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp5]
    have hhi : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ exp_one_bounds.2 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.72 : ℝ) ^ 5 < (507 / 25 - -70) / (507 / 25 - 20) by norm_num]
  have h2 : 3 < Real.log ((507 / 25 - 10) / (507 / 25 - 20)) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hexp3 : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp3]
    have hhi : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ exp_one_bounds.2 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.72 : ℝ) ^ 3 < (507 / 25 - 10) / (507 / 25 - 20) by norm_num]
  linarith

private lemma steganosnn_spikeCount_551_le_two :
    steganosnnLIFParams.spikeCount 551 ≤ 2 := by
  have hp := steganosnnLIFParams_admissible
  have hI : steganosnnLIFParams.rheobaseCurrent < 551 := by
    rw [steganosnnLIFParams_rheobase]; norm_num
  by_contra hgt
  push Not at hgt
  have htime := (LIFParams.lt_spikeCount_iff hp hI 2).mp hgt
  rw [LIFParams.spikeTime_eq] at htime
  dsimp only [LIFParams.firstSpikeTime, LIFParams.interSpikeInterval] at htime
  rw [steganosnn_vInf_eq] at htime
  simp only [Nat.cast_ofNat, steganosnnLIFParams_tauM, steganosnnLIFParams_vInit,
    steganosnnLIFParams_vTh, steganosnnLIFParams_vReset, steganosnnLIFParams_tRef,
    steganosnnLIFParams_tSim] at htime
  have h1 : 3 < Real.log ((551 / 25 - -70) / (551 / 25 - 20)) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hexp3 : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp3]
    have hhi : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ exp_one_bounds.2 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.72 : ℝ) ^ 3 < (551 / 25 - -70) / (551 / 25 - 20) by norm_num]
  have h2 : 3 < 2 * Real.log ((551 / 25 - 10) / (551 / 25 - 20)) := by
    have hsq : Real.log (((551 / 25 - 10) / (551 / 25 - 20)) ^ 2) =
        2 * Real.log ((551 / 25 - 10) / (551 / 25 - 20)) := by
      rw [Real.log_pow]; norm_num
    rw [← hsq, Real.lt_log_iff_exp_lt (by norm_num)]
    have hexp3 : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp3]
    have hhi : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ exp_one_bounds.2 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.72 : ℝ) ^ 3 < ((551 / 25 - 10) / (551 / 25 - 20)) ^ 2 by norm_num]
  linarith

private lemma log_ratio_step_bound {δ c h : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hh : 0 < h) :
    Real.log ((δ + c) / δ) - Real.log ((δ + h + c) / (δ + h)) ≤ h / δ := by
  have h1 : 0 < (δ + c) / δ := div_pos (by linarith) hδ
  have h2 : 0 < (δ + h + c) / (δ + h) := div_pos (by linarith) (by linarith)
  rw [← Real.log_div h1.ne' h2.ne']
  have hquot : ((δ + c) / δ) / ((δ + h + c) / (δ + h)) ≤ 1 + h / δ := by
    have hden : 0 < δ * (δ + h + c) := mul_pos hδ (by linarith)
    have hrew : ((δ + c) / δ) / ((δ + h + c) / (δ + h)) =
        ((δ + c) * (δ + h)) / (δ * (δ + h + c)) := by
      field_simp [hδ.ne', (by linarith : δ + h ≠ 0), (by linarith : δ + h + c ≠ 0)]
    rw [hrew, div_le_iff₀ hden]
    have hident : (1 + h / δ) * (δ * (δ + h + c)) = (δ + h) * (δ + h + c) := by
      field_simp [hδ.ne']
    rw [hident]
    nlinarith
  have hpos : 0 < ((δ + c) / δ) / ((δ + h + c) / (δ + h)) := div_pos h1 h2
  calc
    Real.log (((δ + c) / δ) / ((δ + h + c) / (δ + h))) ≤
        Real.log (1 + h / δ) := Real.log_le_log hpos hquot
    _ ≤ (1 + h / δ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = h / δ := by ring

/-- Under Table 1 parameters, a `ΔI = 1 pA` step increases the spike count by at most `1`
whenever the current spike count is `< 10`. -/
theorem steganosnn_step_spikeCount_le_add_one {I : ℝ}
    (hlt : steganosnnLIFParams.spikeCount I < 10) :
    steganosnnLIFParams.spikeCount (I + 1) ≤ steganosnnLIFParams.spikeCount I + 1 := by
  have hp := steganosnnLIFParams_admissible
  by_cases h506 : I ≤ 506
  · have hle : steganosnnLIFParams.spikeCount (I + 1) ≤ steganosnnLIFParams.spikeCount 507 :=
      LIFParams.spikeCount_monotone hp (by linarith)
    have h507 := steganosnn_spikeCount_507_le_one
    omega
  · push Not at h506
    by_cases h550 : I ≤ 550
    · have hge : 1 ≤ steganosnnLIFParams.spikeCount I :=
        le_trans steganosnn_spikeCount_506_ge_one (LIFParams.spikeCount_monotone hp h506.le)
      have hle : steganosnnLIFParams.spikeCount (I + 1) ≤ steganosnnLIFParams.spikeCount 551 :=
        LIFParams.spikeCount_monotone hp (by linarith)
      have h551 := steganosnn_spikeCount_551_le_two
      omega
    · push Not at h550
      set k := steganosnnLIFParams.spikeCount I
      have hI : steganosnnLIFParams.rheobaseCurrent < I := by
        rw [steganosnnLIFParams_rheobase]; linarith
      have hI1 : steganosnnLIFParams.rheobaseCurrent < I + 1 := by linarith
      have hk_gt : steganosnnLIFParams.tSim < steganosnnLIFParams.spikeTime I k := by
        by_contra hle
        push Not at hle
        have := (LIFParams.lt_spikeCount_iff hp hI k).mpr hle
        omega
      let δ : ℝ := I / 25 - 20
      have hδ_gt : 2 < δ := by dsimp only [δ]; linarith
      have hδ_pos : 0 < δ := by linarith
      have hf_diff : steganosnnLIFParams.firstSpikeTime I -
          steganosnnLIFParams.firstSpikeTime (I + 1) ≤ 10 * ((1 / 25) / δ) := by
        dsimp only [LIFParams.firstSpikeTime]
        rw [steganosnn_vInf_eq, steganosnn_vInf_eq]
        simp only [steganosnnLIFParams_tauM, steganosnnLIFParams_vInit, steganosnnLIFParams_vTh]
        have heq1 : (I / 25 - -70) / (I / 25 - 20) = (δ + 90) / δ := by
          dsimp only [δ]; ring
        have heq2 : ((I + 1) / 25 - -70) / ((I + 1) / 25 - 20) =
            (δ + 1 / 25 + 90) / (δ + 1 / 25) := by
          dsimp only [δ]; ring
        rw [heq1, heq2, ← mul_sub]
        have hstep := log_ratio_step_bound hδ_pos (by norm_num : (0 : ℝ) < 90)
          (by norm_num : (0 : ℝ) < 1 / 25)
        nlinarith
      have hisi_diff : steganosnnLIFParams.interSpikeInterval I -
          steganosnnLIFParams.interSpikeInterval (I + 1) ≤ 10 * ((1 / 25) / δ) := by
        dsimp only [LIFParams.interSpikeInterval]
        rw [steganosnn_vInf_eq, steganosnn_vInf_eq]
        simp only [steganosnnLIFParams_tauM, steganosnnLIFParams_vReset, steganosnnLIFParams_vTh,
          steganosnnLIFParams_tRef]
        have heq1 : (I / 25 - 10) / (I / 25 - 20) = (δ + 10) / δ := by
          dsimp only [δ]; ring
        have heq2 : ((I + 1) / 25 - 10) / ((I + 1) / 25 - 20) =
            (δ + 1 / 25 + 10) / (δ + 1 / 25) := by
          dsimp only [δ]; ring
        rw [heq1, heq2]
        have hstep := log_ratio_step_bound hδ_pos (by norm_num : (0 : ℝ) < 10)
          (by norm_num : (0 : ℝ) < 1 / 25)
        nlinarith
      have htk_diff : steganosnnLIFParams.spikeTime I k -
          steganosnnLIFParams.spikeTime (I + 1) k < 2 := by
        rw [LIFParams.spikeTime_eq, LIFParams.spikeTime_eq]
        have hk_le : (k : ℝ) + 1 ≤ 10 := by exact_mod_cast (show k + 1 ≤ 10 by omega)
        have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hsum : (steganosnnLIFParams.firstSpikeTime I +
            (k : ℝ) * steganosnnLIFParams.interSpikeInterval I) -
            (steganosnnLIFParams.firstSpikeTime (I + 1) +
            (k : ℝ) * steganosnnLIFParams.interSpikeInterval (I + 1)) =
            (steganosnnLIFParams.firstSpikeTime I -
              steganosnnLIFParams.firstSpikeTime (I + 1)) +
            (k : ℝ) * (steganosnnLIFParams.interSpikeInterval I -
              steganosnnLIFParams.interSpikeInterval (I + 1)) := by ring
        rw [hsum]
        have hbound : (steganosnnLIFParams.firstSpikeTime I -
            steganosnnLIFParams.firstSpikeTime (I + 1)) +
            (k : ℝ) * (steganosnnLIFParams.interSpikeInterval I -
            steganosnnLIFParams.interSpikeInterval (I + 1)) ≤
            ((k : ℝ) + 1) * (10 * ((1 / 25) / δ)) := by
          nlinarith
        have hlt2 : 10 * (10 * ((1 / 25) / δ)) < 2 := by
          have : 10 * (10 * ((1 / 25) / δ)) = 4 / δ := by ring
          rw [this, div_lt_iff₀ hδ_pos]
          linarith
        have hpos_factor : 0 ≤ 10 * ((1 / 25) / δ) := by positivity
        nlinarith
      have hisi_gt2 : 2 < steganosnnLIFParams.interSpikeInterval (I + 1) := by
        simpa [steganosnnLIFParams_tRef] using LIFParams.interSpikeInterval_gt_tRef hp hI1
      have hnext_gt : steganosnnLIFParams.tSim < steganosnnLIFParams.spikeTime (I + 1) (k + 1) := by
        rw [LIFParams.spikeTime_eq]
        have hrel : steganosnnLIFParams.firstSpikeTime (I + 1) +
            ((k + 1 : ℕ) : ℝ) * steganosnnLIFParams.interSpikeInterval (I + 1) =
            steganosnnLIFParams.spikeTime (I + 1) k +
              steganosnnLIFParams.interSpikeInterval (I + 1) := by
          rw [LIFParams.spikeTime_eq]; push_cast; ring
        rw [hrel]
        linarith
      by_contra hbad
      push Not at hbad
      have hbad_le := (LIFParams.lt_spikeCount_iff hp hI1 (k + 1)).mp (by omega)
      linarith

/-- Algorithm 1 discrete current sweep (`I_start = 370 pA`, `ΔI = 1 pA`, `main.tex:228-261`):
for every decimal digit `d : Digit` (`0, 1, …, 9`), there exists an integer step `m : ℕ`
such that Table 1's LIF neuron emits exactly `d.val` spikes at input current `370 + m` pA,
establishing finite termination of Algorithm 1's `while |current_spikes_values| < 10` loop. -/
theorem steganosnn_algorithm1_hits_every_digit_level (d : Digit) :
    ∃ m : ℕ, steganosnnLIFParams.spikeCount (370 + (m : ℝ)) = d.val := by
  have hp := steganosnnLIFParams_admissible
  obtain ⟨I₀, _, hI₀⟩ := LIFParams.exists_current_spikeCount_ge hp 9
    (by norm_num [steganosnnLIFParams_tRef, steganosnnLIFParams_tSim])
  obtain ⟨M, hM⟩ : ∃ M : ℕ, I₀ ≤ 370 + (M : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (I₀ - 370)
    exact ⟨n, by linarith⟩
  have hgeM : d.val ≤ steganosnnLIFParams.spikeCount (370 + (M : ℝ)) := by
    have := LIFParams.spikeCount_monotone hp hM
    omega
  have h0 : steganosnnLIFParams.spikeCount (370 + (0 : ℕ)) = 0 := by
    simpa using steganosnnLIFParams_spikeCount_start
  suffices ∀ n : ℕ, d.val ≤ steganosnnLIFParams.spikeCount (370 + (n : ℝ)) →
      ∃ m : ℕ, steganosnnLIFParams.spikeCount (370 + (m : ℝ)) = d.val from
    this M hgeM
  intro n
  induction n with
  | zero =>
    intro hle
    rw [h0] at hle
    exact ⟨0, by rw [h0]; omega⟩
  | succ k ih =>
    intro hle
    by_cases hprev : d.val ≤ steganosnnLIFParams.spikeCount (370 + (k : ℝ))
    · exact ih hprev
    · push Not at hprev
      have hlt10 : steganosnnLIFParams.spikeCount (370 + (k : ℝ)) < 10 := by omega
      have hstep := steganosnn_step_spikeCount_le_add_one hlt10
      have heq : (370 : ℝ) + ((k + 1 : ℕ) : ℝ) = (370 + (k : ℝ)) + 1 := by push_cast; ring
      rw [heq] at hle
      exact ⟨k + 1, by rw [heq]; omega⟩

end Papers.arxiv_2511_06573

end
