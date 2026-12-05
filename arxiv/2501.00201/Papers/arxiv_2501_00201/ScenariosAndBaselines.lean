module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis F. Abanto-Leon, Setareh Maghsudi,
   "Hierarchical Functionality Prioritization in Multicast ISAC: Optimal Admission Control and
   Discrete-Phase Beamforming", arXiv:2501.00201 (v1), https://arxiv.org/abs/2501.00201v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00201.SystemModel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simulation Scenarios, Mode Collapse, and Inner-Approximation Baselines

Formalization of the simulation channel, constellation, and radar models, sensing-only mode
collapse under zero or infeasible communication SNR thresholds, inner-approximation baseline
feasibility and strict suboptimality, and monotonicity with respect to angular uncertainty.

## Main declarations

- **Channel, constellation, and radar models**: `uniformPhaseGrid`,
  `constellationVec_uniformPhaseGrid_zero`, `ricianSmallScaleVec`, `ricianSmallScaleVec_zero_K`,
  `normSq_rician_weights_sum`, `ricianUserChannel`, `umaPathLossDb`,
  `umaPathLossDb_strictMono_dist`, `radarReflectionCoeff`, `radarReflectionCoeff_pos`.
- **Sensing-only formulation and mode collapse**: `IsFeasibleSensingOnly`,
  `IsOptimalSensingOnly`, `isOptimalP_zero_threshold_iff`,
  `isOptimalP_infeasible_threshold_iff`, `forall_commSNR_lt_of_channel_bound`,
  `high_threshold_beampattern_equiv_zero_threshold`.
- **Inner-approximation baseline and uncertainty monotonicity**: `ConstraintC3BL2`,
  `ConstraintC5BL2`, `IsFeasibleBL2`, `constraintC3_of_constraintC3BL2`,
  `constraintC5_of_constraintC5BL2`, `isFeasibleP_of_isFeasibleBL2`,
  `tradeoffObj_bl2_le_of_isOptimalP`, `exists_bl2_strictly_suboptimal_witness`,
  `isFeasibleP_antitone_uncertainty`, `tradeoffObj_opt_le_of_subset_uncertainty`,
  `angleUncertaintySet_zero_subset_of_odd`.

## Source correspondence

Corresponds to `sections/simulation-results.tex` in `arXiv:2501.00201v1`:
- Rician fading channel model, 3GPP UMa logarithmic path loss, `Q`-bit uniform phase
  constellation, and monostatic radar reflection coefficient.
- Impact of angular uncertainty set enlargement on feasible sets and optimal objective values.
- Collapse of joint multicast ISAC beamforming to the sensing-only beampattern when the
  communication SNR threshold is zero or exceeds the channel-capacity bound.
- Conservative convex inner approximation of constraints `C_3` and `C_5` via real-part
  inequalities, soundness, and strict suboptimality relative to global optimization.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00201

/-! ### Channel, constellation, and radar models -/

section SimulationModels

/-- Uniformly spaced `Q`-bit discrete phase grid `l ↦ 2 π l / 2^Q` for `l : Fin (2^Q)`. -/
noncomputable def uniformPhaseGrid (Q : ℕ) : Fin (2 ^ Q) → ℝ :=
  fun l ↦ 2 * Real.pi * (l.1 : ℝ) / (2 ^ Q : ℝ)

lemma uniformPhaseGrid_def (Q : ℕ) :
    uniformPhaseGrid Q = fun l ↦ 2 * Real.pi * (l.1 : ℝ) / (2 ^ Q : ℝ) := rfl

@[simp, grind =]
lemma uniformPhaseGrid_apply (Q : ℕ) (l : Fin (2 ^ Q)) :
    uniformPhaseGrid Q l = 2 * Real.pi * (l.1 : ℝ) / (2 ^ Q : ℝ) := rfl

/-- The `0`-th constellation element on the uniform `Q`-bit phase grid equals `(δ : ℂ)`. -/
theorem constellationVec_uniformPhaseGrid_zero (δ : ℝ) (Q : ℕ) :
    constellationVec δ (uniformPhaseGrid Q) 0 = (δ : ℂ) := by
  rw [constellationVec_apply, uniformPhaseGrid_apply, Fin.val_zero, Nat.cast_zero, mul_zero,
    zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]

/-- Normalized Rician small-scale fading vector
`√(K / (K + 1)) * v_LoS + √(1 / (K + 1)) * v_NLoS` for Rician factor `K`. -/
noncomputable def ricianSmallScaleVec {N : ℕ} (K : ℝ) (vLoS vNLoS : Fin N → ℂ) : Fin N → ℂ :=
  fun n ↦ (Real.sqrt (K / (K + 1)) : ℂ) * vLoS n + (Real.sqrt (1 / (K + 1)) : ℂ) * vNLoS n

lemma ricianSmallScaleVec_def {N : ℕ} (K : ℝ) (vLoS vNLoS : Fin N → ℂ) :
    ricianSmallScaleVec K vLoS vNLoS =
      fun n ↦ (Real.sqrt (K / (K + 1)) : ℂ) * vLoS n +
        (Real.sqrt (1 / (K + 1)) : ℂ) * vNLoS n := rfl

@[simp, grind =]
lemma ricianSmallScaleVec_apply {N : ℕ} (K : ℝ) (vLoS vNLoS : Fin N → ℂ) (n : Fin N) :
    ricianSmallScaleVec K vLoS vNLoS n =
      (Real.sqrt (K / (K + 1)) : ℂ) * vLoS n + (Real.sqrt (1 / (K + 1)) : ℂ) * vNLoS n := rfl

/-- When `K = 0` (Rayleigh fading limit), `ricianSmallScaleVec 0 vLoS vNLoS` reduces to
`vNLoS`. -/
theorem ricianSmallScaleVec_zero_K {N : ℕ} (vLoS vNLoS : Fin N → ℂ) :
    ricianSmallScaleVec 0 vLoS vNLoS = vNLoS := by
  ext n
  rw [ricianSmallScaleVec_apply]
  simp

/-- For any nonnegative Rician factor `0 ≤ K`, the squared LoS and NLoS weights sum to `1`. -/
theorem normSq_rician_weights_sum {K : ℝ} (hK : 0 ≤ K) :
    Real.sqrt (K / (K + 1)) ^ 2 + Real.sqrt (1 / (K + 1)) ^ 2 = 1 := by
  have hDenPos : 0 < K + 1 := by linarith
  rw [Real.sq_sqrt (div_nonneg hK hDenPos.le), Real.sq_sqrt (div_nonneg zero_le_one hDenPos.le),
    ← add_div, div_self hDenPos.ne']

/-- Rician fading user channel vector `h_u = γ * v_u` with large-scale factor `γ`, Rician factor
`K`, LoS angle `β`, and NLoS component `vNLoS`. -/
noncomputable def ricianUserChannel {N : ℕ} (γ K β : ℝ) (vNLoS : Fin N → ℂ) : Fin N → ℂ :=
  (γ : ℂ) • ricianSmallScaleVec K (steeringVec N β) vNLoS

lemma ricianUserChannel_def {N : ℕ} (γ K β : ℝ) (vNLoS : Fin N → ℂ) :
    ricianUserChannel γ K β vNLoS =
      (γ : ℂ) • ricianSmallScaleVec K (steeringVec N β) vNLoS := rfl

@[simp, grind =]
lemma ricianUserChannel_apply {N : ℕ} (γ K β : ℝ) (vNLoS : Fin N → ℂ) (n : Fin N) :
    ricianUserChannel γ K β vNLoS n =
      (γ : ℂ) * ricianSmallScaleVec K (steeringVec N β) vNLoS n := rfl

/-- Urban Macro (UMa) path loss in decibels `28 + 22 * log_10(d) + 20 * log_10(f_c)` at
distance `d` and carrier frequency `f_c`. -/
noncomputable def umaPathLossDb (d fc : ℝ) : ℝ :=
  28 + 22 * Real.logb 10 d + 20 * Real.logb 10 fc

lemma umaPathLossDb_def (d fc : ℝ) :
    umaPathLossDb d fc = 28 + 22 * Real.logb 10 d + 20 * Real.logb 10 fc := rfl

@[simp, grind =]
lemma umaPathLossDb_apply (d fc : ℝ) :
    umaPathLossDb d fc = 28 + 22 * Real.logb 10 d + 20 * Real.logb 10 fc := rfl

/-- For fixed carrier frequency `f_c`, UMa path loss is strictly increasing in distance `d > 0`. -/
theorem umaPathLossDb_strictMono_dist {d₁ d₂ fc : ℝ} (hd1 : 0 < d₁) (hd12 : d₁ < d₂) :
    umaPathLossDb d₁ fc < umaPathLossDb d₂ fc := by
  rw [umaPathLossDb_apply, umaPathLossDb_apply]
  have hlog : Real.logb 10 d₁ < Real.logb 10 d₂ := Real.logb_lt_logb (by norm_num) hd1 hd12
  linarith

/-- Monostatic radar target reflection coefficient `α = λ^2 * R / (64 * π^3 * d_tilde^4)`. -/
noncomputable def radarReflectionCoeff (wavelength rcs targetDist : ℝ) : ℝ :=
  wavelength ^ 2 * rcs / (64 * Real.pi ^ 3 * targetDist ^ 4)

lemma radarReflectionCoeff_def (wavelength rcs targetDist : ℝ) :
    radarReflectionCoeff wavelength rcs targetDist =
      wavelength ^ 2 * rcs / (64 * Real.pi ^ 3 * targetDist ^ 4) := rfl

@[simp, grind =]
lemma radarReflectionCoeff_apply (wavelength rcs targetDist : ℝ) :
    radarReflectionCoeff wavelength rcs targetDist =
      wavelength ^ 2 * rcs / (64 * Real.pi ^ 3 * targetDist ^ 4) := rfl

/-- For strictly positive wavelength, radar cross-section, and target distance, the radar
reflection coefficient is strictly positive. -/
theorem radarReflectionCoeff_pos {wavelength rcs targetDist : ℝ}
    (hw : 0 < wavelength) (hrcs : 0 < rcs) (hd : 0 < targetDist) :
    0 < radarReflectionCoeff wavelength rcs targetDist := by
  rw [radarReflectionCoeff_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

end SimulationModels

/-! ### Sensing-only problem and mode collapse -/

section SensingOnlyAndModeCollapse

/-- Feasibility of `(w, τ)` for the pure sensing problem subject to `C_1`, `C_4`, and `C_5`. -/
def IsFeasibleSensingOnly {N L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ)
    (α σSenSq : ℝ) (Θ : Set ℝ) (w : Fin N → ℂ) (τ : ℝ) : Prop :=
  ConstraintC1 (phaseMagnitude Ptx N) φ w ∧
  ConstraintC4 τ ∧
  ConstraintC5 α σSenSq Θ w τ

lemma isFeasibleSensingOnly_def {N L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ)
    (α σSenSq : ℝ) (Θ : Set ℝ) (w : Fin N → ℂ) (τ : ℝ) :
    IsFeasibleSensingOnly Ptx φ α σSenSq Θ w τ =
      (ConstraintC1 (phaseMagnitude Ptx N) φ w ∧
      ConstraintC4 τ ∧
      ConstraintC5 α σSenSq Θ w τ) := rfl

@[simp, grind =]
lemma isFeasibleSensingOnly_iff {N L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ)
    (α σSenSq : ℝ) (Θ : Set ℝ) (w : Fin N → ℂ) (τ : ℝ) :
    IsFeasibleSensingOnly Ptx φ α σSenSq Θ w τ ↔
      ConstraintC1 (phaseMagnitude Ptx N) φ w ∧
      ConstraintC4 τ ∧
      ConstraintC5 α σSenSq Θ w τ :=
  Iff.rfl

/-- Global optimality of `(w, τ)` for maximizing `senObj τ` over `IsFeasibleSensingOnly`. -/
def IsOptimalSensingOnly {N L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ)
    (α σSenSq : ℝ) (Θ : Set ℝ) (w : Fin N → ℂ) (τ : ℝ) : Prop :=
  IsFeasibleSensingOnly Ptx φ α σSenSq Θ w τ ∧
  ∀ (w' : Fin N → ℂ) (τ' : ℝ), IsFeasibleSensingOnly Ptx φ α σSenSq Θ w' τ' → senObj τ' ≤ senObj τ

lemma isOptimalSensingOnly_def {N L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ)
    (α σSenSq : ℝ) (Θ : Set ℝ) (w : Fin N → ℂ) (τ : ℝ) :
    IsOptimalSensingOnly Ptx φ α σSenSq Θ w τ =
      (IsFeasibleSensingOnly Ptx φ α σSenSq Θ w τ ∧
      ∀ (w' : Fin N → ℂ) (τ' : ℝ),
        IsFeasibleSensingOnly Ptx φ α σSenSq Θ w' τ' → senObj τ' ≤ senObj τ) := rfl

@[simp, grind =]
lemma isOptimalSensingOnly_iff {N L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ)
    (α σSenSq : ℝ) (Θ : Set ℝ) (w : Fin N → ℂ) (τ : ℝ) :
    IsOptimalSensingOnly Ptx φ α σSenSq Θ w τ ↔
      IsFeasibleSensingOnly Ptx φ α σSenSq Θ w τ ∧
      ∀ (w' : Fin N → ℂ) (τ' : ℝ),
        IsFeasibleSensingOnly Ptx φ α σSenSq Θ w' τ' → senObj τ' ≤ senObj τ :=
  Iff.rfl

private lemma isFeasibleP_zero_threshold_iff {N U L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ}
    {h : Fin U → Fin N → ℂ} {σComSq α σSenSq : ℝ} {Θ : Set ℝ}
    (hσCom : 0 ≤ σComSq) (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsFeasibleP Ptx φ h σComSq 0 α σSenSq Θ w μ τ ↔
      ConstraintC2 μ ∧ IsFeasibleSensingOnly Ptx φ α σSenSq Θ w τ := by
  rw [isFeasibleP_iff, isFeasibleSensingOnly_iff, constraintC3_iff]
  constructor
  · rintro ⟨h1, h2, hc3Unused, h4, h5⟩
    exact ⟨h2, h1, h4, h5⟩
  · rintro ⟨h2, h1, h4, h5⟩
    refine ⟨h1, h2, fun u ↦ ?_, h4, h5⟩
    rw [mul_zero]
    exact commSNR_nonneg (h u) w hσCom

private lemma constraintC2_ones {U : ℕ} : ConstraintC2 (fun _u : Fin U ↦ (1 : ℝ)) := by
  rw [constraintC2_iff]
  intro u
  exact Or.inr rfl

private lemma constraintC2_zeros {U : ℕ} : ConstraintC2 (fun _u : Fin U ↦ (0 : ℝ)) := by
  rw [constraintC2_iff]
  intro u
  exact Or.inl rfl

private lemma commObj_le_ones_of_constraintC2 {U : ℕ} {μ : Fin U → ℝ} (hμ : ConstraintC2 μ) :
    commObj μ ≤ commObj (fun _u : Fin U ↦ (1 : ℝ)) := by
  rw [commObj_eq, commObj_eq]
  refine Finset.sum_le_sum fun u _hu ↦ ?_
  rcases (constraintC2_iff μ).mp hμ u with h0 | h1
  · rw [h0]
    norm_num
  · rw [h1]

private lemma eq_ones_of_constraintC2_of_ones_le {U : ℕ} {μ : Fin U → ℝ} (hμ : ConstraintC2 μ)
    (hle : commObj (fun _u : Fin U ↦ (1 : ℝ)) ≤ commObj μ) :
    μ = fun _u ↦ 1 := by
  ext u
  by_contra hne
  have hlt : μ u < 1 := by
    rcases (constraintC2_iff μ).mp hμ u with h0 | h1
    · rw [h0]
      norm_num
    · exact absurd h1 hne
  have hsumLt : commObj μ < commObj (fun _v : Fin U ↦ (1 : ℝ)) := by
    rw [commObj_eq, commObj_eq]
    refine Finset.sum_lt_sum (fun v _hv ↦ ?_) ⟨u, Finset.mem_univ u, hlt⟩
    rcases (constraintC2_iff μ).mp hμ v with h0 | h1
    · rw [h0]
      norm_num
    · rw [h1]
  linarith

/-- When the communication SNR threshold is `Γ_th = 0` and weights satisfy `0 < ρ_com`,
`0 < ρ_sen`, every optimal solution admits all users (`μ = fun _ ↦ 1`) and maximizes the
worst-case sensing SNR over `IsFeasibleSensingOnly`. -/
theorem isOptimalP_zero_threshold_iff {N U L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ}
    {h : Fin U → Fin N → ℂ} {σComSq α σSenSq : ℝ} {Θ : Set ℝ} {ρCom ρSen : ℝ}
    (hσCom : 0 ≤ σComSq) (hρCom : 0 < ρCom) (hρSen : 0 < ρSen)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsOptimalP Ptx φ h σComSq 0 α σSenSq Θ ρCom ρSen w μ τ ↔
      (μ = fun _ ↦ 1) ∧ IsOptimalSensingOnly Ptx φ α σSenSq Θ w τ := by
  rw [isOptimalP_iff, isOptimalSensingOnly_iff]
  constructor
  · rintro ⟨hFeas, hMax⟩
    obtain ⟨hμ2, hSenFeas⟩ := (isFeasibleP_zero_threshold_iff hσCom w μ τ).mp hFeas
    have hOnesFeas : IsFeasibleP Ptx φ h σComSq 0 α σSenSq Θ w (fun _u ↦ 1) τ :=
      (isFeasibleP_zero_threshold_iff hσCom w (fun _u ↦ 1) τ).mpr ⟨constraintC2_ones, hSenFeas⟩
    have hMaxOnes := hMax w (fun _u ↦ 1) τ hOnesFeas
    rw [tradeoffObj_eq, tradeoffObj_eq] at hMaxOnes
    have hOnesLe : commObj (fun _u : Fin U ↦ (1 : ℝ)) ≤ commObj μ := by nlinarith
    have hμEq : μ = fun _u ↦ 1 := eq_ones_of_constraintC2_of_ones_le hμ2 hOnesLe
    refine ⟨hμEq, hSenFeas, fun w' τ' hSenFeas' ↦ ?_⟩
    have hFeas' : IsFeasibleP Ptx φ h σComSq 0 α σSenSq Θ w' (fun _u ↦ 1) τ' :=
      (isFeasibleP_zero_threshold_iff hσCom w' (fun _u ↦ 1) τ').mpr ⟨constraintC2_ones, hSenFeas'⟩
    have hObjLe := hMax w' (fun _u ↦ 1) τ' hFeas'
    rw [tradeoffObj_eq, tradeoffObj_eq, hμEq] at hObjLe
    nlinarith
  · rintro ⟨rfl, hSenFeas, hSenMax⟩
    refine ⟨(isFeasibleP_zero_threshold_iff hσCom w (fun _u ↦ 1) τ).mpr
      ⟨constraintC2_ones, hSenFeas⟩, ?_⟩
    rintro w' μ' τ' hFeas'
    obtain ⟨hμ2', hSenFeas'⟩ := (isFeasibleP_zero_threshold_iff hσCom w' μ' τ').mp hFeas'
    have hCommLe : commObj μ' ≤ commObj (fun _u : Fin U ↦ (1 : ℝ)) :=
      commObj_le_ones_of_constraintC2 hμ2'
    have hSenLe : senObj τ' ≤ senObj τ := hSenMax w' τ' hSenFeas'
    rw [tradeoffObj_eq, tradeoffObj_eq]
    nlinarith

private lemma isFeasibleP_infeasible_threshold_iff {N U L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ}
    {h : Fin U → Fin N → ℂ} {σComSq Γth α σSenSq : ℝ} {Θ : Set ℝ}
    (hInfeas : ∀ (u : Fin U) (w' : Fin N → ℂ),
      ConstraintC1 (phaseMagnitude Ptx N) φ w' → commSNR (h u) w' σComSq < Γth)
    (hσCom : 0 ≤ σComSq) (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w μ τ ↔
      (μ = fun _ ↦ 0) ∧ IsFeasibleSensingOnly Ptx φ α σSenSq Θ w τ := by
  rw [isFeasibleP_iff, isFeasibleSensingOnly_iff, constraintC3_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hμ0 : μ = fun _u ↦ 0 := by
      ext u
      rcases (constraintC2_iff μ).mp h2 u with h0 | h1u
      · exact h0
      · have hsn := h3 u
        rw [h1u, one_mul] at hsn
        exact absurd hsn (not_le.mpr (hInfeas u w h1))
    exact ⟨hμ0, h1, h4, h5⟩
  · rintro ⟨rfl, h1, h4, h5⟩
    refine ⟨h1, constraintC2_zeros, fun u ↦ ?_, h4, h5⟩
    rw [zero_mul]
    exact commSNR_nonneg (h u) w hσCom

/-- When no constant-modulus beamformer can achieve communication SNR `Γ_th` for any user,
every optimal solution rejects all users (`μ = fun _ ↦ 0`) and reduces to `IsOptimalSensingOnly`
whenever `0 < ρ_sen`. -/
theorem isOptimalP_infeasible_threshold_iff {N U L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ}
    {h : Fin U → Fin N → ℂ} {σComSq Γth α σSenSq : ℝ} {Θ : Set ℝ} {ρCom ρSen : ℝ}
    (hInfeas : ∀ (u : Fin U) (w' : Fin N → ℂ),
      ConstraintC1 (phaseMagnitude Ptx N) φ w' → commSNR (h u) w' σComSq < Γth)
    (hσCom : 0 ≤ σComSq) (hρSen : 0 < ρSen)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsOptimalP Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen w μ τ ↔
      (μ = fun _ ↦ 0) ∧ IsOptimalSensingOnly Ptx φ α σSenSq Θ w τ := by
  rw [isOptimalP_iff, isOptimalSensingOnly_iff]
  constructor
  · rintro ⟨hFeas, hMax⟩
    obtain ⟨rfl, hSenFeas⟩ :=
      (isFeasibleP_infeasible_threshold_iff hInfeas hσCom w μ τ).mp hFeas
    refine ⟨rfl, hSenFeas, fun w' τ' hSenFeas' ↦ ?_⟩
    have hFeas' : IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ w' (fun _u ↦ 0) τ' :=
      (isFeasibleP_infeasible_threshold_iff hInfeas hσCom w' (fun _u ↦ 0) τ').mpr
        ⟨rfl, hSenFeas'⟩
    have hObjLe := hMax w' (fun _u ↦ 0) τ' hFeas'
    rw [tradeoffObj_eq, tradeoffObj_eq] at hObjLe
    nlinarith
  · rintro ⟨rfl, hSenFeas, hSenMax⟩
    refine ⟨(isFeasibleP_infeasible_threshold_iff hInfeas hσCom w (fun _u ↦ 0) τ).mpr
      ⟨rfl, hSenFeas⟩, ?_⟩
    rintro w' μ' τ' hFeas'
    obtain ⟨rfl, hSenFeas'⟩ :=
      (isFeasibleP_infeasible_threshold_iff hInfeas hσCom w' μ' τ').mp hFeas'
    have hSenLe : senObj τ' ≤ senObj τ := hSenMax w' τ' hSenFeas'
    rw [tradeoffObj_eq, tradeoffObj_eq]
    nlinarith

/-- Sufficient channel-norm bound guaranteeing that no constant-modulus beamformer can meet the
communication SNR threshold `Γ_th` for any user. -/
theorem forall_commSNR_lt_of_channel_bound {N U L : ℕ} {Ptx : ℝ} (φ : Fin L → ℝ)
    {h : Fin U → Fin N → ℂ} {σComSq Γth : ℝ}
    (hσCom : 0 < σComSq) (hPtx : 0 ≤ Ptx) (hN : 0 < N)
    (hBound : ∀ u : Fin U, (∑ n : Fin N, ‖h u n‖ ^ 2) * Ptx / σComSq < Γth) :
    ∀ (u : Fin U) (w' : Fin N → ℂ),
      ConstraintC1 (phaseMagnitude Ptx N) φ w' → commSNR (h u) w' σComSq < Γth := by
  intro u w' hw'
  have hcs := commSNR_le_cauchySchwarz (h u) w' hσCom.le
  rw [sum_normSq_of_constraintC1 hw' hPtx hN] at hcs
  exact lt_of_le_of_lt hcs (hBound u)

/-- Exact beampattern collapse: whenever `Γ_th` exceeds the Cauchy-Schwarz channel bound for
every user, the set of optimal `(w, τ)` pairs for `Γ_th` coincides with that for `Γ_th = 0`. -/
theorem high_threshold_beampattern_equiv_zero_threshold {N U L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ}
    {h : Fin U → Fin N → ℂ} {σComSq Γth α σSenSq : ℝ} {Θ : Set ℝ} {ρCom ρSen : ℝ}
    (hσCom : 0 < σComSq) (hPtx : 0 ≤ Ptx) (hN : 0 < N)
    (hρCom : 0 < ρCom) (hρSen : 0 < ρSen)
    (hBound : ∀ u : Fin U, (∑ n : Fin N, ‖h u n‖ ^ 2) * Ptx / σComSq < Γth)
    (w : Fin N → ℂ) (τ : ℝ) :
    (∃ μ, IsOptimalP Ptx φ h σComSq Γth α σSenSq Θ ρCom ρSen w μ τ) ↔
      (∃ μ, IsOptimalP Ptx φ h σComSq 0 α σSenSq Θ ρCom ρSen w μ τ) := by
  have hInfeas := forall_commSNR_lt_of_channel_bound φ hσCom hPtx hN hBound
  constructor
  · rintro ⟨μ, hOpt⟩
    obtain ⟨hμEqUnused, hSenOpt⟩ :=
      (isOptimalP_infeasible_threshold_iff hInfeas hσCom.le hρSen w μ τ).mp hOpt
    exact ⟨fun _u ↦ 1, (isOptimalP_zero_threshold_iff hσCom.le hρCom hρSen w
      (fun _u ↦ 1) τ).mpr ⟨rfl, hSenOpt⟩⟩
  · rintro ⟨μ, hOpt⟩
    obtain ⟨hμEqUnused, hSenOpt⟩ :=
      (isOptimalP_zero_threshold_iff hσCom.le hρCom hρSen w μ τ).mp hOpt
    exact ⟨fun _u ↦ 0, (isOptimalP_infeasible_threshold_iff hInfeas hσCom.le hρSen w
      (fun _u ↦ 0) τ).mpr ⟨rfl, hSenOpt⟩⟩

end SensingOnlyAndModeCollapse

/-! ### Inner-approximation baseline and angular uncertainty monotonicity -/

section InnerApproximationAndUncertainty

/-- Conservative convex inner approximation of `C_3` via real-part inner-product inequalities
`σ_com * μ_u * √Γ_th ≤ Re(h_u^H w)`. -/
def ConstraintC3BL2 {N U : ℕ} (h : Fin U → Fin N → ℂ) (σCom Γth : ℝ)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) : Prop :=
  ∀ u : Fin U, σCom * μ u * Real.sqrt Γth ≤ (star (h u) ⬝ᵥ w).re

lemma constraintC3BL2_def {N U : ℕ} (h : Fin U → Fin N → ℂ) (σCom Γth : ℝ)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) :
    ConstraintC3BL2 h σCom Γth w μ =
      ∀ u : Fin U, σCom * μ u * Real.sqrt Γth ≤ (star (h u) ⬝ᵥ w).re := rfl

@[simp, grind =]
lemma constraintC3BL2_iff {N U : ℕ} (h : Fin U → Fin N → ℂ) (σCom Γth : ℝ)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) :
    ConstraintC3BL2 h σCom Γth w μ ↔
      ∀ u : Fin U, σCom * μ u * Real.sqrt Γth ≤ (star (h u) ⬝ᵥ w).re :=
  Iff.rfl

/-- Conservative convex inner approximation of `C_5` via real-part steering inequalities
`σ_sen * √τ ≤ √α * Re(a(θ)^H w)`. -/
def ConstraintC5BL2 {N : ℕ} (α σSen : ℝ) (Θ : Set ℝ) (w : Fin N → ℂ) (τ : ℝ) : Prop :=
  ∀ θ ∈ Θ, σSen * Real.sqrt τ ≤ Real.sqrt α * (star (steeringVec N θ) ⬝ᵥ w).re

lemma constraintC5BL2_def {N : ℕ} (α σSen : ℝ) (Θ : Set ℝ) (w : Fin N → ℂ) (τ : ℝ) :
    ConstraintC5BL2 α σSen Θ w τ =
      ∀ θ ∈ Θ, σSen * Real.sqrt τ ≤ Real.sqrt α * (star (steeringVec N θ) ⬝ᵥ w).re := rfl

@[simp, grind =]
lemma constraintC5BL2_iff {N : ℕ} (α σSen : ℝ) (Θ : Set ℝ) (w : Fin N → ℂ) (τ : ℝ) :
    ConstraintC5BL2 α σSen Θ w τ ↔
      ∀ θ ∈ Θ, σSen * Real.sqrt τ ≤ Real.sqrt α * (star (steeringVec N θ) ⬝ᵥ w).re :=
  Iff.rfl

/-- Feasibility of `(w, μ, τ)` for the inner-approximation baseline problem subject to `C_1`,
`C_2`, `C_4`, and the linearized real-part constraints `ConstraintC3BL2` and
`ConstraintC5BL2`. -/
def IsFeasibleBL2 {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σCom Γth α σSen : ℝ) (Θ : Set ℝ)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) : Prop :=
  ConstraintC1 (phaseMagnitude Ptx N) φ w ∧
  ConstraintC2 μ ∧
  ConstraintC3BL2 h σCom Γth w μ ∧
  ConstraintC4 τ ∧
  ConstraintC5BL2 α σSen Θ w τ

lemma isFeasibleBL2_def {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σCom Γth α σSen : ℝ) (Θ : Set ℝ)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsFeasibleBL2 Ptx φ h σCom Γth α σSen Θ w μ τ =
      (ConstraintC1 (phaseMagnitude Ptx N) φ w ∧
      ConstraintC2 μ ∧
      ConstraintC3BL2 h σCom Γth w μ ∧
      ConstraintC4 τ ∧
      ConstraintC5BL2 α σSen Θ w τ) := rfl

@[simp, grind =]
lemma isFeasibleBL2_iff {N U L : ℕ} (Ptx : ℝ) (φ : Fin L → ℝ) (h : Fin U → Fin N → ℂ)
    (σCom Γth α σSen : ℝ) (Θ : Set ℝ)
    (w : Fin N → ℂ) (μ : Fin U → ℝ) (τ : ℝ) :
    IsFeasibleBL2 Ptx φ h σCom Γth α σSen Θ w μ τ ↔
      ConstraintC1 (phaseMagnitude Ptx N) φ w ∧
      ConstraintC2 μ ∧
      ConstraintC3BL2 h σCom Γth w μ ∧
      ConstraintC4 τ ∧
      ConstraintC5BL2 α σSen Θ w τ :=
  Iff.rfl

private lemma re_sq_le_normSq (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg z.re) (Complex.abs_re_le_norm z) 2

/-- Soundness of the linearized communication constraint `ConstraintC3BL2`: under binary
admission `C_2`, `0 < σ_com`, and `0 ≤ Γ_th`, `ConstraintC3BL2` implies `ConstraintC3` with noise
variance `σ_com^2`. -/
theorem constraintC3_of_constraintC3BL2 {N U : ℕ} {h : Fin U → Fin N → ℂ}
    {σCom Γth : ℝ} {w : Fin N → ℂ} {μ : Fin U → ℝ}
    (hμ : ConstraintC2 μ) (hc3 : ConstraintC3BL2 h σCom Γth w μ)
    (hσCom : 0 < σCom) (hΓ : 0 ≤ Γth) :
    ConstraintC3 h (σCom ^ 2) Γth w μ := by
  rw [constraintC3_iff]
  intro u
  rcases (constraintC2_iff μ).mp hμ u with h0 | h1
  · rw [h0, zero_mul]
    exact commSNR_nonneg (h u) w (sq_nonneg σCom)
  · have hu := (constraintC3BL2_iff h σCom Γth w μ).mp hc3 u
    rw [h1, mul_one] at hu
    rw [h1, one_mul]
    have hNonneg : 0 ≤ σCom * Real.sqrt Γth := mul_nonneg hσCom.le (Real.sqrt_nonneg Γth)
    have hSq : (σCom * Real.sqrt Γth) ^ 2 ≤ (star (h u) ⬝ᵥ w).re ^ 2 :=
      pow_le_pow_left₀ hNonneg hu 2
    have hProd : σCom ^ 2 * Γth ≤ ‖star (h u) ⬝ᵥ w‖ ^ 2 := by
      calc σCom ^ 2 * Γth
          = (σCom * Real.sqrt Γth) ^ 2 := by rw [mul_pow, Real.sq_sqrt hΓ]
        _ ≤ ‖star (h u) ⬝ᵥ w‖ ^ 2 := le_trans hSq (re_sq_le_normSq _)
    rw [commSNR_eq_normSq_div, le_div_iff₀ (sq_pos_of_pos hσCom)]
    linarith

/-- Soundness of the linearized sensing constraint `ConstraintC5BL2`: under `0 ≤ τ`, `0 ≤ α`,
and `0 < σ_sen`, `ConstraintC5BL2` implies `ConstraintC5` with noise variance `σ_sen^2`. -/
theorem constraintC5_of_constraintC5BL2 {N : ℕ} {α σSen : ℝ} {Θ : Set ℝ}
    {w : Fin N → ℂ} {τ : ℝ}
    (hτ : ConstraintC4 τ) (hc5 : ConstraintC5BL2 α σSen Θ w τ)
    (hα : 0 ≤ α) (hσSen : 0 < σSen) :
    ConstraintC5 α (σSen ^ 2) Θ w τ := by
  rw [constraintC5_iff]
  intro θ hθ
  have hθIn := (constraintC5BL2_iff α σSen Θ w τ).mp hc5 θ hθ
  have hτNonneg : 0 ≤ τ := (constraintC4_iff τ).mp hτ
  have hNonneg : 0 ≤ σSen * Real.sqrt τ := mul_nonneg hσSen.le (Real.sqrt_nonneg τ)
  have hSq :
      (σSen * Real.sqrt τ) ^ 2 ≤ (Real.sqrt α * (star (steeringVec N θ) ⬝ᵥ w).re) ^ 2 :=
    pow_le_pow_left₀ hNonneg hθIn 2
  have hProd : τ * σSen ^ 2 ≤ α * ‖star (steeringVec N θ) ⬝ᵥ w‖ ^ 2 := by
    calc τ * σSen ^ 2
        = (σSen * Real.sqrt τ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hτNonneg, mul_comm]
      _ ≤ (Real.sqrt α * (star (steeringVec N θ) ⬝ᵥ w).re) ^ 2 := hSq
      _ = α * (star (steeringVec N θ) ⬝ᵥ w).re ^ 2 := by rw [mul_pow, Real.sq_sqrt hα]
      _ ≤ α * ‖star (steeringVec N θ) ⬝ᵥ w‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (re_sq_le_normSq _) hα
  rw [sensingSNR_eq_mul_normSq, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hσSen)]
  exact hProd

/-- Every feasible triple `(w, μ, τ)` of `IsFeasibleBL2` is also feasible for `IsFeasibleP`
with noise variances `σ_com^2` and `σ_sen^2`. -/
theorem isFeasibleP_of_isFeasibleBL2 {N U L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ}
    {h : Fin U → Fin N → ℂ} {σCom Γth α σSen : ℝ} {Θ : Set ℝ}
    {w : Fin N → ℂ} {μ : Fin U → ℝ} {τ : ℝ}
    (hf : IsFeasibleBL2 Ptx φ h σCom Γth α σSen Θ w μ τ)
    (hσCom : 0 < σCom) (hΓ : 0 ≤ Γth) (hα : 0 ≤ α) (hσSen : 0 < σSen) :
    IsFeasibleP Ptx φ h (σCom ^ 2) Γth α (σSen ^ 2) Θ w μ τ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (isFeasibleBL2_iff Ptx φ h σCom Γth α σSen Θ w μ τ).mp hf
  exact (isFeasibleP_iff Ptx φ h (σCom ^ 2) Γth α (σSen ^ 2) Θ w μ τ).mpr
    ⟨h1, h2, constraintC3_of_constraintC3BL2 h2 h3 hσCom hΓ, h4,
      constraintC5_of_constraintC5BL2 h4 h5 hα hσSen⟩

/-- Any globally optimal triple for `IsOptimalP` achieves a tradeoff objective value at least as
large as any feasible triple of `IsFeasibleBL2`. -/
theorem tradeoffObj_bl2_le_of_isOptimalP {N U L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ}
    {h : Fin U → Fin N → ℂ} {σCom Γth α σSen : ℝ} {Θ : Set ℝ} {ρCom ρSen : ℝ}
    {wOpt : Fin N → ℂ} {μOpt : Fin U → ℝ} {τOpt : ℝ}
    {wBl2 : Fin N → ℂ} {μBl2 : Fin U → ℝ} {τBl2 : ℝ}
    (hOpt : IsOptimalP Ptx φ h (σCom ^ 2) Γth α (σSen ^ 2) Θ ρCom ρSen wOpt μOpt τOpt)
    (hBl2 : IsFeasibleBL2 Ptx φ h σCom Γth α σSen Θ wBl2 μBl2 τBl2)
    (hσCom : 0 < σCom) (hΓ : 0 ≤ Γth) (hα : 0 ≤ α) (hσSen : 0 < σSen) :
    tradeoffObj ρCom ρSen μBl2 τBl2 ≤ tradeoffObj ρCom ρSen μOpt τOpt :=
  ((isOptimalP_iff Ptx φ h (σCom ^ 2) Γth α (σSen ^ 2) Θ ρCom ρSen wOpt μOpt τOpt).mp hOpt).2
    wBl2 μBl2 τBl2 (isFeasibleP_of_isFeasibleBL2 hBl2 hσCom hΓ hα hσSen)

/-- Concrete non-degenerate witness demonstrating that `IsFeasibleBL2` is inhabited yet every
feasible solution of `IsFeasibleBL2` achieves a strictly smaller tradeoff objective than global
optimization of the multicast ISAC problem. -/
theorem exists_bl2_strictly_suboptimal_witness :
    let Θ : Set ℝ := angleUncertaintySet (Real.pi / 2) 0 3
    let φ : Fin 2 → ℝ := ![0, Real.pi]
    let h : Fin 1 → Fin 2 → ℂ := ![ ![Complex.I, Complex.I] ]
    let ρCom : ℝ := hierarchicalCommWeight
    let ρSen : ℝ := hierarchicalSenWeight 1 1 2 2
    (∃ wB μB τB, IsFeasibleBL2 (2 : ℝ) φ h 1 4 1 1 Θ wB μB τB) ∧
      ∃ wO μO τO,
        IsOptimalP (2 : ℝ) φ h (1 ^ 2) 4 1 (1 ^ 2) Θ ρCom ρSen wO μO τO ∧
        ∀ wB μB τB, IsFeasibleBL2 (2 : ℝ) φ h 1 4 1 1 Θ wB μB τB →
          tradeoffObj ρCom ρSen μB τB < tradeoffObj ρCom ρSen μO τO := by
  intro Θ φ h ρCom ρSen
  have hC : 0 < 3 := by decide
  have hΘne : Θ.Nonempty := angleUncertaintySet_nonempty (Real.pi / 2) 0 hC
  have hΘeq : Θ = {Real.pi / 2} := angleUncertaintySet_zero_delta (Real.pi / 2) hC
  have hDelta : phaseMagnitude 2 2 = 1 := by
    rw [phaseMagnitude_def]
    norm_num
  have hEntry : ∀ w' : Fin 2 → ℂ,
      ConstraintC1 (phaseMagnitude 2 2) φ w' → ∀ n : Fin 2, w' n = 1 ∨ w' n = -1 := by
    intro w' hw' n
    rw [constraintC1_iff, hDelta] at hw'
    rcases hw' n with ⟨l, hl⟩
    fin_cases l
    · left
      simpa [constellationVec_apply, φ] using hl.symm
    · right
      have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
        rw [mul_comm]
        exact Complex.exp_pi_mul_I
      simpa [constellationVec_apply, φ, hexp] using hl.symm
  have hReZero : ∀ w' : Fin 2 → ℂ,
      (∀ n : Fin 2, w' n = 1 ∨ w' n = -1) → (star (h 0) ⬝ᵥ w').re = 0 := by
    intro w' hw'
    rw [dotProduct, Fin.sum_univ_two]
    dsimp only [Pi.star_apply]
    rcases hw' 0 with h0 | h0 <;> rcases hw' 1 with h1 | h1 <;> simp [h, h0, h1]
  let w0 : Fin 2 → ℂ := ![1, 1]
  let μ0 : Fin 1 → ℝ := ![0]
  let μ1 : Fin 1 → ℝ := ![1]
  let τ0 : ℝ := 4
  have hw0C1 : ConstraintC1 (phaseMagnitude 2 2) φ w0 := by
    rw [constraintC1_iff, hDelta]
    intro n
    refine ⟨0, ?_⟩
    fin_cases n <;> simp [constellationVec_apply, φ, w0]
  have hμ0C2 : ConstraintC2 μ0 := by
    rw [constraintC2_iff]
    intro u
    fin_cases u
    simp [μ0]
  have hμ1C2 : ConstraintC2 μ1 := by
    rw [constraintC2_iff]
    intro u
    fin_cases u
    simp [μ1]
  have hτ0C4 : ConstraintC4 τ0 := by norm_num [τ0]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hC5BL2_0 : ConstraintC5BL2 1 1 Θ w0 τ0 := by
    rw [constraintC5BL2_iff, hΘeq]
    intro θ' hθ'
    rw [Set.mem_singleton_iff] at hθ'
    subst hθ'
    rw [dotProduct, Fin.sum_univ_two]
    dsimp only [Pi.star_apply]
    have hdot :
        star (steeringVec 2 (Real.pi / 2) 0) * w0 0 +
          star (steeringVec 2 (Real.pi / 2) 1) * w0 1 = (2 : ℂ) := by
      simp [steeringVec_apply, Real.cos_pi_div_two, w0]
      norm_num
    rw [hdot]
    simp [τ0, hsqrt4]
  have hC3BL2_0 : ConstraintC3BL2 h 1 4 w0 μ0 := by
    rw [constraintC3BL2_iff, Fin.forall_fin_one]
    rw [hReZero w0 (hEntry w0 hw0C1)]
    simp [μ0]
  have hFeasBL2_0 : IsFeasibleBL2 2 φ h 1 4 1 1 Θ w0 μ0 τ0 :=
    (isFeasibleBL2_iff 2 φ h 1 4 1 1 Θ w0 μ0 τ0).mpr
      ⟨hw0C1, hμ0C2, hC3BL2_0, hτ0C4, hC5BL2_0⟩
  refine ⟨⟨w0, μ0, τ0, hFeasBL2_0⟩, w0, μ1, τ0, ?_, ?_⟩
  · have hC3Opt : ConstraintC3 h (1 ^ 2) 4 w0 μ1 := by
      rw [constraintC3_iff, Fin.forall_fin_one]
      rw [commSNR_eq_normSq_div, dotProduct, Fin.sum_univ_two]
      dsimp only [Pi.star_apply]
      have hdot : star (h 0 0) * w0 0 + star (h 0 1) * w0 1 = -(2 * Complex.I) := by
        simp only [h, w0, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
          Complex.conj_I, mul_one]
        ring
      rw [hdot, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
      norm_num [μ1]
    have hC5Opt : ConstraintC5 1 (1 ^ 2) Θ w0 τ0 :=
      constraintC5_of_constraintC5BL2 hτ0C4 hC5BL2_0 (by norm_num) (by norm_num)
    have hFeasOpt : IsFeasibleP 2 φ h (1 ^ 2) 4 1 (1 ^ 2) Θ w0 μ1 τ0 :=
      (isFeasibleP_iff 2 φ h (1 ^ 2) 4 1 (1 ^ 2) Θ w0 μ1 τ0).mpr
        ⟨hw0C1, hμ1C2, hC3Opt, hτ0C4, hC5Opt⟩
    have hOneSq : (1 : ℝ) ^ 2 = 1 := by norm_num
    rw [hOneSq] at hFeasOpt ⊢
    refine (isOptimalP_hierarchical_iff_lex hΘne (by norm_num) (by decide)
      (by norm_num) (by norm_num) w0 μ1 τ0).mpr ⟨hFeasOpt, ?_, ?_⟩
    · rintro w' μ' τ' hFeas'
      have hμ'2 := (isFeasibleP_iff 2 φ h 1 4 1 1 Θ w' μ' τ').mp hFeas' |>.2.1
      rw [commObj_eq, commObj_eq, Fin.sum_univ_one, Fin.sum_univ_one]
      rcases (constraintC2_iff μ').mp hμ'2 0 with h0 | h1
      · simp [h0, μ1]
      · simp [h1, μ1]
    · rintro w' μ' τ' hFeas' hEqUnused
      obtain ⟨hw'1, hμ'2Unused, hc3'Unused, hτ'4Unused, hw'5⟩ :=
        (isFeasibleP_iff 2 φ h 1 4 1 1 Θ w' μ' τ').mp hFeas'
      have hBound := tau_le_of_constraintC5 hw'1 (by norm_num) (by decide)
        (by norm_num) (by norm_num) hΘne hw'5
      rw [senObj_eq, senObj_eq]
      calc τ' ≤ 1 * ((2 : ℕ) : ℝ) * 2 / 1 := hBound
        _ = τ0 := by norm_num [τ0]
  · intro wB μB τB hFeasB
    obtain ⟨hwB1, hμB2, hC3B, hτB4Unused, hC5BUnused⟩ :=
      (isFeasibleBL2_iff 2 φ h 1 4 1 1 Θ wB μB τB).mp hFeasB
    have hμB0 : μB 0 = 0 := by
      have hc3 := (constraintC3BL2_iff h 1 4 wB μB).mp hC3B 0
      rw [hReZero wB (hEntry wB hwB1), hsqrt4] at hc3
      rcases (constraintC2_iff μB).mp hμB2 0 with h0 | h1
      · exact h0
      · exfalso
        rw [h1] at hc3
        linarith
    have hFeasBP := isFeasibleP_of_isFeasibleBL2 hFeasB (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hτB5 := (isFeasibleP_iff 2 φ h (1 ^ 2) 4 1 (1 ^ 2) Θ wB μB τB).mp hFeasBP |>.2.2.2.2
    have hτBLe : τB ≤ 4 := by
      have hBound := tau_le_of_constraintC5 hwB1 (by norm_num) (by decide)
        (by norm_num) (by norm_num) hΘne hτB5
      linarith
    have hObjB : tradeoffObj ρCom ρSen μB τB = (1 / 8 : ℝ) * τB := by
      rw [tradeoffObj_eq, commObj_eq, senObj_eq, Fin.sum_univ_one, hμB0]
      simp [ρCom, ρSen, hierarchicalCommWeight_eq, hierarchicalSenWeight_apply]
      norm_num
    have hObjO : tradeoffObj ρCom ρSen μ1 τ0 = 3 / 2 := by
      rw [tradeoffObj_eq, commObj_eq, senObj_eq, Fin.sum_univ_one]
      simp [ρCom, ρSen, μ1, τ0, hierarchicalCommWeight_eq, hierarchicalSenWeight_apply]
      norm_num
    rw [hObjB, hObjO]
    linarith

/-- Enlarging the angular uncertainty set `Θ₁ ⊆ Θ₂` shrinks the feasible set of the
multicast ISAC problem. -/
theorem isFeasibleP_antitone_uncertainty {N U L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ}
    {h : Fin U → Fin N → ℂ} {σComSq Γth α σSenSq : ℝ} {Θ₁ Θ₂ : Set ℝ}
    {w : Fin N → ℂ} {μ : Fin U → ℝ} {τ : ℝ} (hSub : Θ₁ ⊆ Θ₂)
    (hf : IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ₂ w μ τ) :
    IsFeasibleP Ptx φ h σComSq Γth α σSenSq Θ₁ w μ τ := by
  rw [isFeasibleP_iff, constraintC5_iff] at hf ⊢
  exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun θ hθ ↦ hf.2.2.2.2 θ (hSub hθ)⟩

/-- Enlarging the angular uncertainty set `Θ₁ ⊆ Θ₂` cannot increase the optimal tradeoff
objective value of the multicast ISAC problem. -/
theorem tradeoffObj_opt_le_of_subset_uncertainty {N U L : ℕ} {Ptx : ℝ} {φ : Fin L → ℝ}
    {h : Fin U → Fin N → ℂ} {σComSq Γth α σSenSq : ℝ} {Θ₁ Θ₂ : Set ℝ} {ρCom ρSen : ℝ}
    {w₁ w₂ : Fin N → ℂ} {μ₁ μ₂ : Fin U → ℝ} {τ₁ τ₂ : ℝ} (hSub : Θ₁ ⊆ Θ₂)
    (hOpt1 : IsOptimalP Ptx φ h σComSq Γth α σSenSq Θ₁ ρCom ρSen w₁ μ₁ τ₁)
    (hOpt2 : IsOptimalP Ptx φ h σComSq Γth α σSenSq Θ₂ ρCom ρSen w₂ μ₂ τ₂) :
    tradeoffObj ρCom ρSen μ₂ τ₂ ≤ tradeoffObj ρCom ρSen μ₁ τ₁ :=
  ((isOptimalP_iff Ptx φ h σComSq Γth α σSenSq Θ₁ ρCom ρSen w₁ μ₁ τ₁).mp hOpt1).2
    w₂ μ₂ τ₂ (isFeasibleP_antitone_uncertainty hSub
      ((isOptimalP_iff Ptx φ h σComSq Γth α σSenSq Θ₂ ρCom ρSen w₂ μ₂ τ₂).mp hOpt2).1)

/-- For any odd grid size `2 * k + 3`, the zero-uncertainty singleton
`angleUncertaintySet θ 0 (2 * k + 3)` is contained in `angleUncertaintySet θ Δ (2 * k + 3)`. -/
theorem angleUncertaintySet_zero_subset_of_odd (θ Δ : ℝ) (k : ℕ) :
    angleUncertaintySet θ 0 (2 * k + 3) ⊆ angleUncertaintySet θ Δ (2 * k + 3) := by
  intro x hx
  rw [angleUncertaintySet_zero_delta θ (by omega), Set.mem_singleton_iff] at hx
  subst x
  refine (mem_angleUncertaintySet_iff θ Δ (2 * k + 3) θ).mpr ⟨⟨k + 1, by omega⟩, ?_⟩
  rw [angleGridPoint_apply]
  have hDen : ((2 * k + 3 : ℕ) : ℝ) - 1 = 2 * ((k : ℝ) + 1) := by
    push_cast
    ring
  have hNe : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [hDen]
  field_simp
  push_cast
  ring

end InnerApproximationAndUncertainty

end Papers.arxiv_2501_00201
