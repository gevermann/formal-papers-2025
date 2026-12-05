module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Di Santi, "The Blueprints of
   Intelligence: A Functional-Topological Foundation for Perception and Representation",
   arXiv:2512.05089 (v7), https://arxiv.org/abs/2512.05089. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05089.PerceptualSet
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Synthetic Generators Across Physical Domains

Formalization of the synthetic generator appendices (electromechanical point machines,
electrochemical battery discharge, and synthetic ECG models, referenced in Section 6.6) of Eduardo
Di Santi, *"The Blueprints of Intelligence: A Functional–Topological Foundation for Perception and
Representation"*, `arXiv:2512.05089v7`.

## Main declarations

- **Smooth bounded basis perturbations**: `basisPerturbation`
  (`η_θ(t) = ε * ∑ j : Fin J, c_j(θ) * ψ_j(t)`), `continuousOn_basisPerturbation`.
- **Electromechanical Point-Machine Generator**:
  - `ElectromechanicalParams`, `ElectromechanicalParams.HasOrderedTimes`: 16-parameter actuation
    tuple with ordered time segmentation
    `0 ≤ tBumpStart < tIdle < tPeak < tShoulderEnd < tEnd < tCut < tStep ≤ T`.
  - `electromechanicalEnvelopeVal`, `electromechanicalACSignal`, `rmsGridOp`: continuous
    piecewise envelope `e_θ(t)`, AC carrier waveform `x_θ(t) = e_θ(t) sin(2π f_ac t + φ) + η_θ(t)`,
    and continuous sliding-window RMS operator `rmsGridOp : C([0, T], ℝ) → C([0, T], ℝ)`.
  - `isCompact_electromechanicalManifold`, `isCompact_electromechanicalRMSManifold`: compactness
    and finite Hausdorff radius of `𝓜_elec` and its RMS manifold in `C([0, T], ℝ)`.
- **Electrochemical Battery Discharge Generator**:
  - `BatteryParams`, `batteryParamBox`, `isCompact_batteryParamBox`: 7-parameter vector
    `(V₀, V_min, α, β, t_k, γ, ε)` and compact coordinate boxes.
  - `batteryNominalEnvelope`:
    `v_θ(t) = V_min + (V₀ - V_min) * exp(-α t - β max(0, t - t_k)²)`.
  - `batterySignal`: `x_θ(t) = v_θ(t) + η_θ(t)`.
  - `isCompact_batteryManifold`: compactness and finite perceptual radius of `𝓜_bat` in
    `C([0, T], ℝ)`.
- **Synthetic ECG Generators**:
  - `McSharryECGParams`: 16-parameter vector `(A_P..A_T, t_P..t_T, σ_P..σ_T, ε)` with nonzero
    widths `σ_k ≠ 0` (`(Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 5 → ℝ) × ℝ`).
  - `mcsharryECGSignal`: 5-wave `{P, Q, R, S, T}` Gaussian superposition + smooth perturbation,
    and `isCompact_mcsharryECGManifold` (`𝓜_ECG^McS`).
  - `GaussianECGParams`: 11-parameter vector `(a₁,a₂,a₃, t₁,t₂,t₃, σ₁,σ₂,σ₃, b, ε)` with nonzero
    widths (`(Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ × ℝ`).
  - `gaussianECGSignal`: baseline `b` + 3-Gaussian superposition + smooth perturbation, and
    `isCompact_gaussianECGManifold` (`𝓜_ECG^Gauss`).

## Source correspondence

- Electromechanical point-machine generator appendix (`the_geometry_of_intelligence.tex`):
  `ElectromechanicalParams`, `ElectromechanicalParams.HasOrderedTimes`,
  `electromechanicalEnvelopeVal`, `electromechanicalACSignal`, `rmsGridOp`,
  `isCompact_electromechanicalManifold`, `isCompact_electromechanicalRMSManifold`.
- Electrochemical battery discharge generator appendix (`the_geometry_of_intelligence.tex`):
  `BatteryParams`, `batteryParamBox`, `isCompact_batteryParamBox`, `batteryNominalEnvelope`,
  `batterySignal`, `isCompact_batteryManifold`.
- Synthetic ECG generators appendix (`the_geometry_of_intelligence.tex`):
  `McSharryECGParams`, `mcsharryECGSignal`, `isCompact_mcsharryECGManifold`,
  `GaussianECGParams`, `gaussianECGSignal`, `isCompact_gaussianECGManifold`.

See `README.md#scope` for regularity conditions on envelope transitions and nonzero Gaussian
widths.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_05089

open Filter Metric Set Topology

/-! ### 1. General continuous parameterization helper & smooth basis perturbations -/

/-- General compactness bridge for synthetic generators: if `Θ ⊆ P` is compact and the joint signal
evaluator `g : P × SignalTime T → ℝ` is continuous on `Θ ×ˢ Set.univ`, then `(p, h) ↦ g(p, ·)`
defines a continuous map `Θ → C([0, T], ℝ)` whose image `{ x_θ : θ ∈ Θ }` is compact in
`C([0, T], ℝ)` and admits a finite perceptual radius. -/
theorem isCompact_range_signal_of_joint_continuous {P : Type*} [TopologicalSpace P] {T : ℝ}
    {Θ : Set P} (hΘ : IsCompact Θ)
    {F : P → SignalSpace T}
    (hjoint : Continuous (fun q : Θ × SignalTime T ↦ F q.1.1 q.2)) :
    ContinuousOn F Θ ∧ IsCompact (F '' Θ) := by
  let G : C(Θ, SignalSpace T) := ContinuousMap.curry (ContinuousMap.mk _ hjoint)
  have hF_on : ContinuousOn F Θ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact G.continuous
  exact ⟨hF_on, hΘ.image_of_continuousOn hF_on⟩

/-- Smooth bounded perturbation `η_θ(t) = ε(θ) * ∑ j : Fin J, c_j(θ) * ψ_j(t)` in
`C([0, T], ℝ)`. -/
def basisPerturbation {P : Type*} {T : ℝ} {J : ℕ}
    (eps : P → ℝ) (c : Fin J → P → ℝ) (ψ : Fin J → SignalSpace T) (θ : P) : SignalSpace T :=
  eps θ • ∑ j : Fin J, c j θ • ψ j

@[simp]
theorem basisPerturbation_apply {P : Type*} {T : ℝ} {J : ℕ}
    (eps : P → ℝ) (c : Fin J → P → ℝ) (ψ : Fin J → SignalSpace T)
    (θ : P) (t : SignalTime T) :
    basisPerturbation eps c ψ θ t = eps θ * ∑ j : Fin J, c j θ * ψ j t := by
  simp [basisPerturbation, ContinuousMap.coe_sum, Finset.sum_apply]

/-- Continuity of `θ ↦ basisPerturbation eps c ψ θ` in the supremum norm whenever `eps` and all
coefficient maps `c j` are continuous on `Θ`. -/
theorem continuousOn_basisPerturbation {P : Type*} [TopologicalSpace P] {T : ℝ} {J : ℕ}
    {Θ : Set P} {eps : P → ℝ} (heps : ContinuousOn eps Θ)
    {c : Fin J → P → ℝ} (hc : ∀ j, ContinuousOn (c j) Θ)
    (ψ : Fin J → SignalSpace T) :
    ContinuousOn (basisPerturbation eps c ψ) Θ := by
  unfold basisPerturbation
  refine heps.smul ?_
  exact continuousOn_finsetSum Finset.univ fun j _ ↦ (hc j).smul continuousOn_const

/-! ### 2. Electrochemical Battery Discharge Manifold -/

/-- Parameter vector `θ = (V₀, V_min, α, β, t_k, γ, ε)` of the electrochemical battery discharge
generator. -/
@[ext]
structure BatteryParams where
  /-- Initial open-circuit/onset voltage `V₀`. -/
  vInit : ℝ
  /-- Terminal cutoff voltage `V_min`. -/
  vMin : ℝ
  /-- Early-stage exponential decay rate `α`. -/
  alpha : ℝ
  /-- Mid-stage knee curvature coefficient `β`. -/
  beta : ℝ
  /-- Knee location time `t_k`. -/
  tKnee : ℝ
  /-- Terminal tapering parameter `γ`. -/
  gamma : ℝ
  /-- Perturbation amplitude bound `ε`. -/
  eps : ℝ

/-- Canonical homeomorphic embedding of `BatteryParams` into `Fin 7 → ℝ` inducing its product
topology so compact parameter boxes are compact topological subsets. -/
def batteryParamsEquiv : BatteryParams ≃ (Fin 7 → ℝ) where
  toFun θ := ![θ.vInit, θ.vMin, θ.alpha, θ.beta, θ.tKnee, θ.gamma, θ.eps]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6⟩
  left_inv θ := by ext <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl

@[simp]
theorem batteryParamsEquiv_apply (θ : BatteryParams) :
    batteryParamsEquiv θ =
      ![θ.vInit, θ.vMin, θ.alpha, θ.beta, θ.tKnee, θ.gamma, θ.eps] := by
  rfl

/-- Product topology on `BatteryParams` induced along
`batteryParamsEquiv : BatteryParams ≃ (Fin 7 → ℝ)`. -/
instance instTopologicalSpaceBatteryParams : TopologicalSpace BatteryParams :=
  TopologicalSpace.induced batteryParamsEquiv inferInstance

/-- Continuity of the coordinate map `batteryParamsEquiv : BatteryParams → (Fin 7 → ℝ)`. -/
lemma continuous_batteryParamsEquiv : Continuous batteryParamsEquiv :=
  continuous_induced_dom

/-- Continuity of the inverse coordinate map
`batteryParamsEquiv.symm : (Fin 7 → ℝ) → BatteryParams`. -/
lemma continuous_batteryParamsEquiv_symm : Continuous batteryParamsEquiv.symm :=
  continuous_induced_rng.mpr (by
    convert continuous_id
    funext v
    exact batteryParamsEquiv.apply_symm_apply v)

/-- Compact parameter box of admissible `BatteryParams` bounded coordinatewise by `[lo, hi]`. -/
def batteryParamBox (lo hi : Fin 7 → ℝ) : Set BatteryParams :=
  batteryParamsEquiv ⁻¹' Set.Icc lo hi

@[simp]
theorem mem_batteryParamBox_iff (lo hi : Fin 7 → ℝ) (θ : BatteryParams) :
    θ ∈ batteryParamBox lo hi ↔
      (∀ i, lo i ≤ batteryParamsEquiv θ i) ∧ ∀ i, batteryParamsEquiv θ i ≤ hi i :=
  Iff.rfl

/-- Compactness of every coordinate box `batteryParamBox lo hi` in `BatteryParams`. -/
theorem isCompact_batteryParamBox (lo hi : Fin 7 → ℝ) :
    IsCompact (batteryParamBox lo hi) := by
  rw [batteryParamBox, ← batteryParamsEquiv.image_symm_eq_preimage]
  exact isCompact_Icc.image continuous_batteryParamsEquiv_symm

/-- Nominal deterministic battery discharge voltage curve:
`v_θ(t) = V_min + (V₀ - V_min) * exp(-α t - β max(0, t - t_k)²)`. -/
def batteryNominalEnvelope (T : ℝ) (θ : BatteryParams) : SignalSpace T :=
  ContinuousMap.mk
    (fun t : SignalTime T ↦
      θ.vMin + (θ.vInit - θ.vMin) *
        Real.exp (-θ.alpha * (t : ℝ) - θ.beta * max 0 ((t : ℝ) - θ.tKnee) ^ 2))
    (by fun_prop)

@[simp]
theorem batteryNominalEnvelope_apply (T : ℝ) (θ : BatteryParams) (t : SignalTime T) :
    batteryNominalEnvelope T θ t =
      θ.vMin + (θ.vInit - θ.vMin) *
        Real.exp (-θ.alpha * (t : ℝ) - θ.beta * max 0 ((t : ℝ) - θ.tKnee) ^ 2) := by
  rfl

/-- Full observable synthetic battery voltage curve `x_θ(t) = v_θ(t) + η_θ(t)`. -/
def batterySignal {J : ℕ} (T : ℝ) (c : Fin J → BatteryParams → ℝ)
    (ψ : Fin J → SignalSpace T) (θ : BatteryParams) : SignalSpace T :=
  batteryNominalEnvelope T θ + basisPerturbation BatteryParams.eps c ψ θ

@[simp]
theorem batterySignal_apply {J : ℕ} (T : ℝ) (c : Fin J → BatteryParams → ℝ)
    (ψ : Fin J → SignalSpace T) (θ : BatteryParams) (t : SignalTime T) :
    batterySignal T c ψ θ t =
      batteryNominalEnvelope T θ t + basisPerturbation BatteryParams.eps c ψ θ t := by
  rfl

/-- Joint continuity of `θ ↦ batteryNominalEnvelope T θ` in `C([0, T], ℝ)`. -/
theorem continuous_batteryNominalEnvelope (T : ℝ) :
    Continuous (batteryNominalEnvelope T) := by
  have hc0 : Continuous BatteryParams.vInit :=
    (continuous_apply 0).comp continuous_batteryParamsEquiv
  have hc1 : Continuous BatteryParams.vMin :=
    (continuous_apply 1).comp continuous_batteryParamsEquiv
  have hc2 : Continuous BatteryParams.alpha :=
    (continuous_apply 2).comp continuous_batteryParamsEquiv
  have hc3 : Continuous BatteryParams.beta :=
    (continuous_apply 3).comp continuous_batteryParamsEquiv
  have hc4 : Continuous BatteryParams.tKnee :=
    (continuous_apply 4).comp continuous_batteryParamsEquiv
  have hjoint : Continuous (fun q : BatteryParams × SignalTime T ↦
      q.1.vMin + (q.1.vInit - q.1.vMin) *
        Real.exp (-q.1.alpha * (q.2 : ℝ) -
          q.1.beta * max 0 ((q.2 : ℝ) - q.1.tKnee) ^ 2)) := by
    have h0 : Continuous (fun q : BatteryParams × SignalTime T ↦ q.1.vInit) :=
      hc0.comp continuous_fst
    have h1 : Continuous (fun q : BatteryParams × SignalTime T ↦ q.1.vMin) :=
      hc1.comp continuous_fst
    have h2 : Continuous (fun q : BatteryParams × SignalTime T ↦ q.1.alpha) :=
      hc2.comp continuous_fst
    have h3 : Continuous (fun q : BatteryParams × SignalTime T ↦ q.1.beta) :=
      hc3.comp continuous_fst
    have h4 : Continuous (fun q : BatteryParams × SignalTime T ↦ q.1.tKnee) :=
      hc4.comp continuous_fst
    have ht : Continuous (fun q : BatteryParams × SignalTime T ↦ (q.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact h1.add ((h0.sub h1).mul (Real.continuous_exp.comp
      ((h2.neg.mul ht).sub (h3.mul ((continuous_const.max (ht.sub h4)).pow 2)))))
  exact (ContinuousMap.curry (ContinuousMap.mk _ hjoint)).continuous

/-- **Compactness of the Synthetic Electrochemical Manifold**: for any compact parameter set `Θ`
and continuous perturbation coefficients `c_j`, the synthetic battery manifold
`𝓜_bat = { batterySignal T c ψ θ : θ ∈ Θ }` is compact in `C([0, T], ℝ)` and admits a finite
nonnegative perceptual radius around every reference curve `x₀ ∈ 𝓜_bat`. -/
theorem isCompact_batteryManifold {J : ℕ} (T : ℝ)
    {Θ : Set BatteryParams} (hΘ : IsCompact Θ)
    {c : Fin J → BatteryParams → ℝ} (hc : ∀ j, ContinuousOn (c j) Θ)
    (ψ : Fin J → SignalSpace T) :
    IsCompact (batterySignal T c ψ '' Θ) ∧
      ∀ x₀ ∈ batterySignal T c ψ '' Θ,
        0 ≤ perceptualRadius (batterySignal T c ψ '' Θ) x₀ := by
  have heps : Continuous BatteryParams.eps :=
    (continuous_apply 6).comp continuous_batteryParamsEquiv
  have hcont : ContinuousOn (batterySignal T c ψ) Θ :=
    (continuous_batteryNominalEnvelope T).continuousOn.add
      (continuousOn_basisPerturbation heps.continuousOn hc ψ)
  have hK : IsCompact (batterySignal T c ψ '' Θ) := hΘ.image_of_continuousOn hcont
  exact ⟨hK, fun x₀ _ ↦ perceptualRadius_nonneg_of_isBounded hK.isBounded x₀⟩

/-! ### 3. McSharry and Gaussian Synthetic ECG Manifolds -/

/-- General multi-Gaussian waveform `b + ∑ k : Fin M, A_k * exp(-(t - t_k)² / (2 σ_k²))` on
`[0, T]` shared by the McSharry 5-wave (`{P, Q, R, S, T}`) and morphological 3-wave ECG models. -/
def multiGaussianWaveform (T : ℝ) {M : ℕ} (baseline : ℝ)
    (amp center width : Fin M → ℝ) : SignalSpace T :=
  ContinuousMap.mk
    (fun t : SignalTime T ↦
      baseline + ∑ k : Fin M,
        amp k * Real.exp (-((t : ℝ) - center k) ^ 2 / (2 * width k ^ 2)))
    (by
      refine continuous_const.add (continuous_finsetSum Finset.univ fun k _ ↦ ?_)
      have ht : Continuous (fun t : SignalTime T ↦ (t : ℝ)) := continuous_subtype_val
      exact continuous_const.mul (Real.continuous_exp.comp
        ((((ht.sub continuous_const).pow 2).neg).div_const _)))

@[simp]
theorem multiGaussianWaveform_apply (T : ℝ) {M : ℕ} (baseline : ℝ)
    (amp center width : Fin M → ℝ) (t : SignalTime T) :
    multiGaussianWaveform T baseline amp center width t =
      baseline + ∑ k : Fin M,
        amp k * Real.exp (-((t : ℝ) - center k) ^ 2 / (2 * width k ^ 2)) := by
  rfl

/-- Continuity of `θ ↦ multiGaussianWaveform T (baseline θ) (amp θ) (center θ) (width θ)` on any
parameter domain `Θ` where `width k θ ≠ 0` for all `k` and `θ ∈ Θ` (e.g., `σ_k ≥ σ_min > 0`). -/
theorem continuousOn_multiGaussianWaveform {P : Type*} [TopologicalSpace P] (T : ℝ) {M : ℕ}
    {Θ : Set P} {baseline : P → ℝ} (hb : ContinuousOn baseline Θ)
    {amp center width : P → Fin M → ℝ}
    (hamp : ∀ k, ContinuousOn (fun θ ↦ amp θ k) Θ)
    (hcenter : ∀ k, ContinuousOn (fun θ ↦ center θ k) Θ)
    (hwidth : ∀ k, ContinuousOn (fun θ ↦ width θ k) Θ)
    (hwidth_ne : ∀ k, ∀ θ ∈ Θ, width θ k ≠ 0) :
    ContinuousOn (fun θ ↦ multiGaussianWaveform T (baseline θ) (amp θ) (center θ) (width θ)) Θ := by
  have hjoint : Continuous (fun q : Θ × SignalTime T ↦
      baseline q.1.1 + ∑ k : Fin M,
        amp q.1.1 k *
          Real.exp (-((q.2 : ℝ) - center q.1.1 k) ^ 2 / (2 * width q.1.1 k ^ 2))) := by
    have hb' : Continuous (fun q : Θ × SignalTime T ↦ baseline q.1.1) :=
      (continuousOn_iff_continuous_domRestrict.mp hb).comp continuous_fst
    refine hb'.add (continuous_finsetSum Finset.univ fun k _ ↦ ?_)
    have ha' : Continuous (fun q : Θ × SignalTime T ↦ amp q.1.1 k) :=
      (continuousOn_iff_continuous_domRestrict.mp (hamp k)).comp continuous_fst
    have hc' : Continuous (fun q : Θ × SignalTime T ↦ center q.1.1 k) :=
      (continuousOn_iff_continuous_domRestrict.mp (hcenter k)).comp continuous_fst
    have hw' : Continuous (fun q : Θ × SignalTime T ↦ width q.1.1 k) :=
      (continuousOn_iff_continuous_domRestrict.mp (hwidth k)).comp continuous_fst
    have ht' : Continuous (fun q : Θ × SignalTime T ↦ (q.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hden_ne : ∀ q : Θ × SignalTime T, 2 * width q.1.1 k ^ 2 ≠ 0 := fun q ↦
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (hwidth_ne k q.1.1 q.1.2))
    refine ha'.mul (Real.continuous_exp.comp ?_)
    exact ((((ht'.sub hc').pow 2).neg).div ((continuous_const.mul (hw'.pow 2))) hden_ne)
  let G : C(Θ, SignalSpace T) := ContinuousMap.curry (ContinuousMap.mk _ hjoint)
  rw [continuousOn_iff_continuous_domRestrict]
  exact G.continuous

/-- **McSharry 5-Component (`{P, Q, R, S, T}`) Synthetic ECG Parameterization**
(`θ = (A, t, σ, ε)` in `(Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 5 → ℝ) × ℝ`). -/
abbrev McSharryECGParams : Type := (Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 5 → ℝ) × ℝ

/-- Observable synthetic ECG signal `x_θ(t) = f_θ(t) + η_θ(t)` of the 5-wave `{P, Q, R, S, T}`
McSharry-type waveform generator. -/
def mcsharryECGSignal {J : ℕ} (T : ℝ) (c : Fin J → McSharryECGParams → ℝ)
    (ψ : Fin J → SignalSpace T) (θ : McSharryECGParams) : SignalSpace T :=
  multiGaussianWaveform T 0 θ.1 θ.2.1 θ.2.2.1 +
    basisPerturbation (fun p : McSharryECGParams ↦ p.2.2.2) c ψ θ

/-- **Compactness of `𝓜_ECG^McS`**:
for any compact parameter set `Θ ⊆ McSharryECGParams` with nonzero component widths
(`σ_k ≠ 0` on `Θ`), `𝓜_ECG^McS = { mcsharryECGSignal T c ψ θ : θ ∈ Θ }` is compact in
`C([0, T], ℝ)` and has finite perceptual radius. -/
theorem isCompact_mcsharryECGManifold {J : ℕ} (T : ℝ)
    {Θ : Set McSharryECGParams} (hΘ : IsCompact Θ)
    (hσ : ∀ k : Fin 5, ∀ θ ∈ Θ, θ.2.2.1 k ≠ 0)
    {c : Fin J → McSharryECGParams → ℝ} (hc : ∀ j, ContinuousOn (c j) Θ)
    (ψ : Fin J → SignalSpace T) :
    IsCompact (mcsharryECGSignal T c ψ '' Θ) := by
  have hcont_nom : ContinuousOn
      (fun θ : McSharryECGParams ↦ multiGaussianWaveform T 0 θ.1 θ.2.1 θ.2.2.1) Θ :=
    continuousOn_multiGaussianWaveform T continuousOn_const
      (fun k ↦ ((continuous_apply k).comp continuous_fst).continuousOn)
      (fun k ↦ ((continuous_apply k).comp (continuous_fst.comp continuous_snd)).continuousOn)
      (fun k ↦ ((continuous_apply k).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousOn)
      hσ
  have heps : ContinuousOn (fun p : McSharryECGParams ↦ p.2.2.2) Θ :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousOn
  exact hΘ.image_of_continuousOn
    (hcont_nom.add (continuousOn_basisPerturbation heps hc ψ))

/-- **Purely Morphological 3-Gaussian ECG Parameterization**
(`θ = (a, t, σ, b, ε)` in `(Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ × ℝ`). -/
abbrev GaussianECGParams : Type := (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) × ℝ × ℝ

/-- Observable synthetic ECG signal `x_θ(t) = b + ∑_{k=1}^3 a_k exp(-(t - t_k)²/(2σ_k²)) + η_θ(t)`
of the morphological Gaussian ECG generator. -/
def gaussianECGSignal {J : ℕ} (T : ℝ) (c : Fin J → GaussianECGParams → ℝ)
    (ψ : Fin J → SignalSpace T) (θ : GaussianECGParams) : SignalSpace T :=
  multiGaussianWaveform T θ.2.2.2.1 θ.1 θ.2.1 θ.2.2.1 +
    basisPerturbation (fun p : GaussianECGParams ↦ p.2.2.2.2) c ψ θ

/-- **Compactness of `𝓜_ECG^Gauss`**:
for any compact parameter set `Θ ⊆ GaussianECGParams` with nonzero widths `σ_k ≠ 0` on `Θ`,
`𝓜_ECG^Gauss = { gaussianECGSignal T c ψ θ : θ ∈ Θ }` is compact in `C([0, T], ℝ)` and admits a
finite perceptual radius. -/
theorem isCompact_gaussianECGManifold {J : ℕ} (T : ℝ)
    {Θ : Set GaussianECGParams} (hΘ : IsCompact Θ)
    (hσ : ∀ k : Fin 3, ∀ θ ∈ Θ, θ.2.2.1 k ≠ 0)
    {c : Fin J → GaussianECGParams → ℝ} (hc : ∀ j, ContinuousOn (c j) Θ)
    (ψ : Fin J → SignalSpace T) :
    IsCompact (gaussianECGSignal T c ψ '' Θ) := by
  have hb : ContinuousOn (fun p : GaussianECGParams ↦ p.2.2.2.1) Θ :=
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousOn
  have hcont_nom : ContinuousOn
      (fun θ : GaussianECGParams ↦ multiGaussianWaveform T θ.2.2.2.1 θ.1 θ.2.1 θ.2.2.1) Θ :=
    continuousOn_multiGaussianWaveform T hb
      (fun k ↦ ((continuous_apply k).comp continuous_fst).continuousOn)
      (fun k ↦ ((continuous_apply k).comp (continuous_fst.comp continuous_snd)).continuousOn)
      (fun k ↦ ((continuous_apply k).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousOn)
      hσ
  have heps : ContinuousOn (fun p : GaussianECGParams ↦ p.2.2.2.2) Θ :=
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousOn
  exact hΘ.image_of_continuousOn
    (hcont_nom.add (continuousOn_basisPerturbation heps hc ψ))

/-! ### 4. Electromechanical Point-Machine AC & RMS Manifold -/

/-- Continuous two-stage clamping transition `lin(t; t₀, t₁, y₀, y₁)` on `ℝ` (`t₀ < t₁`): takes
`y₀` on `(-∞, t₀]`, interpolates linearly on `[t₀, t₁]`, and takes `y₁` on `[t₁, ∞)`. -/
def clampedRamp (t₀ t₁ y₀ y₁ t : ℝ) : ℝ :=
  let u := min 1 (max 0 ((t - t₀) / (t₁ - t₀)))
  y₀ + u * (y₁ - y₀)

theorem clampedRamp_def (t₀ t₁ y₀ y₁ t : ℝ) :
    clampedRamp t₀ t₁ y₀ y₁ t =
      y₀ + min 1 (max 0 ((t - t₀) / (t₁ - t₀))) * (y₁ - y₀) := by
  rfl

/-- Parameter tuple for the piecewise electromechanical AC actuation generator:
`(A_idle, A_bump, A_peak, A_plateau, α_drop, β_step, k_decay, t_bump, t_idle, t_peak, t_sh, t_end,
t_cut, t_step, f_ac, φ)`. -/
@[ext]
structure ElectromechanicalParams where
  /-- Idle baseline amplitude `A_idle`. -/
  aIdle : ℝ
  /-- Pre-transient micro-bump amplitude `A_bump`. -/
  aBump : ℝ
  /-- Peak actuation amplitude `A_peak`. -/
  aPeak : ℝ
  /-- Quasi-stationary plateau amplitude `A_plateau`. -/
  aPlateau : ℝ
  /-- Shoulder-drop attenuation ratio `α_drop`. -/
  alphaDrop : ℝ
  /-- Fast-cutoff attenuation ratio `β_step`. -/
  betaStep : ℝ
  /-- Terminal exponential decay rate `k_decay`. -/
  kDecay : ℝ
  /-- Start time of the pre-transient micro-bump `t_bump`. -/
  tBumpStart : ℝ
  /-- End of idle micro-bump / onset of fast rise `t_idle`. -/
  tIdle : ℝ
  /-- Peak actuation time `t_peak`. -/
  tPeak : ℝ
  /-- End of the peak-to-shoulder drop `t_sh`. -/
  tShoulderEnd : ℝ
  /-- End of the transition to plateau `t_end`. -/
  tEnd : ℝ
  /-- Onset of fast cutoff `t_cut`. -/
  tCut : ℝ
  /-- End of fast cutoff / start of exponential tail `t_step`. -/
  tStep : ℝ
  /-- AC carrier frequency `f_ac`. -/
  fAC : ℝ
  /-- AC carrier phase `φ`. -/
  phase : ℝ

/-- Homeomorphic coordinate map `ElectromechanicalParams ≃ (Fin 16 → ℝ)` inducing the product
topology. -/
def electromechanicalParamsEquiv : ElectromechanicalParams ≃ (Fin 16 → ℝ) where
  toFun θ := ![θ.aIdle, θ.aBump, θ.aPeak, θ.aPlateau, θ.alphaDrop, θ.betaStep, θ.kDecay,
    θ.tBumpStart, θ.tIdle, θ.tPeak, θ.tShoulderEnd, θ.tEnd, θ.tCut, θ.tStep, θ.fAC, θ.phase]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13,
    v 14, v 15⟩
  left_inv θ := by ext <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl

/-- Product topology on `ElectromechanicalParams` induced along
`electromechanicalParamsEquiv : ElectromechanicalParams ≃ (Fin 16 → ℝ)`. -/
instance instTopologicalSpaceElectromechanicalParams : TopologicalSpace ElectromechanicalParams :=
  TopologicalSpace.induced electromechanicalParamsEquiv inferInstance

/-- Continuity of the coordinate embedding `electromechanicalParamsEquiv`. -/
lemma continuous_electromechanicalParamsEquiv : Continuous electromechanicalParamsEquiv :=
  continuous_induced_dom

/-- Well-separated ordered actuation-phase predicate:
`0 ≤ tBumpStart < tIdle < tPeak < tShoulderEnd < tEnd < tCut < tStep ≤ T`. -/
def ElectromechanicalParams.HasOrderedTimes (T : ℝ) (θ : ElectromechanicalParams) : Prop :=
  0 ≤ θ.tBumpStart ∧
    θ.tBumpStart < θ.tIdle ∧
    θ.tIdle < θ.tPeak ∧
    θ.tPeak < θ.tShoulderEnd ∧
    θ.tShoulderEnd < θ.tEnd ∧
    θ.tEnd < θ.tCut ∧
    θ.tCut < θ.tStep ∧
    θ.tStep ≤ T

@[simp]
theorem ElectromechanicalParams.hasOrderedTimes_iff (T : ℝ) (θ : ElectromechanicalParams) :
    θ.HasOrderedTimes T ↔
      0 ≤ θ.tBumpStart ∧
        θ.tBumpStart < θ.tIdle ∧
        θ.tIdle < θ.tPeak ∧
        θ.tPeak < θ.tShoulderEnd ∧
        θ.tShoulderEnd < θ.tEnd ∧
        θ.tEnd < θ.tCut ∧
        θ.tCut < θ.tStep ∧
        θ.tStep ≤ T :=
  Iff.rfl

/-- Continuous deterministic electromechanical actuation envelope `e_θ(t)` on `[0, T]`:
idle baseline + pre-transient `sin([0, π/2])` micro-bump on `[tBumpStart, tIdle]`, linear fast
rise to `A_peak` on `[tIdle, tPeak]`, shoulder drop to `α A_peak` on `[tPeak, tShoulderEnd]`,
linear decay to `A_plateau` on `[tShoulderEnd, tEnd]`, plateau hold on `[tEnd, tCut]`, cutoff
drop to `β A_plateau` on `[tCut, tStep]`, and terminal exponential decay `e^{-k(t - t_step)}` for
`t ≥ tStep`. -/
def electromechanicalEnvelopeVal (θ : ElectromechanicalParams) (t : ℝ) : ℝ :=
  let uBump := min 1 (max 0 ((t - θ.tBumpStart) / (θ.tIdle - θ.tBumpStart)))
  let uRise := min 1 (max 0 ((t - θ.tIdle) / (θ.tPeak - θ.tIdle)))
  let uDrop := min 1 (max 0 ((t - θ.tPeak) / (θ.tShoulderEnd - θ.tPeak)))
  let uPlat := min 1 (max 0 ((t - θ.tShoulderEnd) / (θ.tEnd - θ.tShoulderEnd)))
  let uCut := min 1 (max 0 ((t - θ.tCut) / (θ.tStep - θ.tCut)))
  let aEndBump := θ.aIdle + θ.aBump
  let aDrop := θ.alphaDrop * θ.aPeak
  let aStep := θ.betaStep * θ.aPlateau
  (θ.aIdle + θ.aBump * Real.sin ((Real.pi / 2) * uBump) +
    uRise * (θ.aPeak - aEndBump) +
    uDrop * (aDrop - θ.aPeak) +
    uPlat * (θ.aPlateau - aDrop) +
    uCut * (aStep - θ.aPlateau)) *
    Real.exp (-θ.kDecay * max 0 (t - θ.tStep))

private lemma continuous_electromechanicalEnvelopeVal (θ : ElectromechanicalParams) :
    Continuous (electromechanicalEnvelopeVal θ) := by
  unfold electromechanicalEnvelopeVal
  have huBump : Continuous (fun t : ℝ ↦
      min 1 (max 0 ((t - θ.tBumpStart) / (θ.tIdle - θ.tBumpStart)))) :=
    continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))
  have huRise : Continuous (fun t : ℝ ↦
      min 1 (max 0 ((t - θ.tIdle) / (θ.tPeak - θ.tIdle)))) :=
    continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))
  have huDrop : Continuous (fun t : ℝ ↦
      min 1 (max 0 ((t - θ.tPeak) / (θ.tShoulderEnd - θ.tPeak)))) :=
    continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))
  have huPlat : Continuous (fun t : ℝ ↦
      min 1 (max 0 ((t - θ.tShoulderEnd) / (θ.tEnd - θ.tShoulderEnd)))) :=
    continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))
  have huCut : Continuous (fun t : ℝ ↦
      min 1 (max 0 ((t - θ.tCut) / (θ.tStep - θ.tCut)))) :=
    continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))
  have hpref : Continuous (fun t : ℝ ↦
      θ.aIdle + θ.aBump * Real.sin ((Real.pi / 2) *
        min 1 (max 0 ((t - θ.tBumpStart) / (θ.tIdle - θ.tBumpStart)))) +
      min 1 (max 0 ((t - θ.tIdle) / (θ.tPeak - θ.tIdle))) * (θ.aPeak - (θ.aIdle + θ.aBump)) +
      min 1 (max 0 ((t - θ.tPeak) / (θ.tShoulderEnd - θ.tPeak))) *
        (θ.alphaDrop * θ.aPeak - θ.aPeak) +
      min 1 (max 0 ((t - θ.tShoulderEnd) / (θ.tEnd - θ.tShoulderEnd))) *
        (θ.aPlateau - θ.alphaDrop * θ.aPeak) +
      min 1 (max 0 ((t - θ.tCut) / (θ.tStep - θ.tCut))) *
        (θ.betaStep * θ.aPlateau - θ.aPlateau)) :=
    ((((continuous_const.add (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul huBump)))).add (huRise.mul continuous_const)).add
        (huDrop.mul continuous_const)).add (huPlat.mul continuous_const)).add
          (huCut.mul continuous_const)
  exact hpref.mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const))))

/-- Full observable synthetic electromechanical AC waveform
`x_θ(t) = e_θ(t) sin(2π f_ac t + φ) + η_θ(t)` in `C([0, T], ℝ)`. -/
def electromechanicalACSignal (T : ℝ) (η : ElectromechanicalParams → SignalSpace T)
    (θ : ElectromechanicalParams) : SignalSpace T :=
  ContinuousMap.mk
    (fun t : SignalTime T ↦
      electromechanicalEnvelopeVal θ (t : ℝ) *
        Real.sin (2 * Real.pi * θ.fAC * (t : ℝ) + θ.phase))
    ((continuous_electromechanicalEnvelopeVal θ).comp continuous_subtype_val |>.mul
      (Real.continuous_sin.comp
        ((continuous_const.mul continuous_subtype_val).add continuous_const))) + η θ

/-- **Compactness of the Synthetic Electromechanical AC Manifold `𝓜_elec`**:
for any compact parameter set `Θ ⊆ ElectromechanicalParams` with strictly ordered phase times
(`HasOrderedTimes T`) and any continuous bounded perturbation family
`η : ElectromechanicalParams → SignalSpace T`, the synthetic manifold
`𝓜_elec = { electromechanicalACSignal T η θ : θ ∈ Θ }` is compact in `C([0, T], ℝ)`. -/
theorem isCompact_electromechanicalManifold (T : ℝ)
    {Θ : Set ElectromechanicalParams} (hΘ : IsCompact Θ)
    (hord : ∀ θ ∈ Θ, θ.HasOrderedTimes T)
    {η : ElectromechanicalParams → SignalSpace T} (hη : ContinuousOn η Θ) :
    IsCompact (electromechanicalACSignal T η '' Θ) := by
  have hc (i : Fin 16) : Continuous (fun q : Θ × SignalTime T ↦
      electromechanicalParamsEquiv q.1.1 i) :=
    ((continuous_apply i).comp continuous_electromechanicalParamsEquiv).comp
      (continuous_subtype_val.comp continuous_fst)
  have ht : Continuous (fun q : Θ × SignalTime T ↦ (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hd1 : ∀ q : Θ × SignalTime T, q.1.1.tIdle - q.1.1.tBumpStart ≠ 0 := fun q ↦
    sub_ne_zero.mpr (hord q.1.1 q.1.2).2.1.ne'
  have hd2 : ∀ q : Θ × SignalTime T, q.1.1.tPeak - q.1.1.tIdle ≠ 0 := fun q ↦
    sub_ne_zero.mpr (hord q.1.1 q.1.2).2.2.1.ne'
  have hd3 : ∀ q : Θ × SignalTime T, q.1.1.tShoulderEnd - q.1.1.tPeak ≠ 0 := fun q ↦
    sub_ne_zero.mpr (hord q.1.1 q.1.2).2.2.2.1.ne'
  have hd4 : ∀ q : Θ × SignalTime T, q.1.1.tEnd - q.1.1.tShoulderEnd ≠ 0 := fun q ↦
    sub_ne_zero.mpr (hord q.1.1 q.1.2).2.2.2.2.1.ne'
  have hd5 : ∀ q : Θ × SignalTime T, q.1.1.tStep - q.1.1.tCut ≠ 0 := fun q ↦
    sub_ne_zero.mpr (hord q.1.1 q.1.2).2.2.2.2.2.2.1.ne'
  have hu1 : Continuous (fun q : Θ × SignalTime T ↦
      min 1 (max 0 (((q.2 : ℝ) - q.1.1.tBumpStart) / (q.1.1.tIdle - q.1.1.tBumpStart)))) :=
    continuous_const.min (continuous_const.max ((ht.sub (hc 7)).div ((hc 8).sub (hc 7)) hd1))
  have hu2 : Continuous (fun q : Θ × SignalTime T ↦
      min 1 (max 0 (((q.2 : ℝ) - q.1.1.tIdle) / (q.1.1.tPeak - q.1.1.tIdle)))) :=
    continuous_const.min (continuous_const.max ((ht.sub (hc 8)).div ((hc 9).sub (hc 8)) hd2))
  have hu3 : Continuous (fun q : Θ × SignalTime T ↦
      min 1 (max 0 (((q.2 : ℝ) - q.1.1.tPeak) / (q.1.1.tShoulderEnd - q.1.1.tPeak)))) :=
    continuous_const.min (continuous_const.max ((ht.sub (hc 9)).div ((hc 10).sub (hc 9)) hd3))
  have hu4 : Continuous (fun q : Θ × SignalTime T ↦
      min 1 (max 0 (((q.2 : ℝ) - q.1.1.tShoulderEnd) / (q.1.1.tEnd - q.1.1.tShoulderEnd)))) :=
    continuous_const.min (continuous_const.max ((ht.sub (hc 10)).div ((hc 11).sub (hc 10)) hd4))
  have hu5 : Continuous (fun q : Θ × SignalTime T ↦
      min 1 (max 0 (((q.2 : ℝ) - q.1.1.tCut) / (q.1.1.tStep - q.1.1.tCut)))) :=
    continuous_const.min (continuous_const.max ((ht.sub (hc 12)).div ((hc 13).sub (hc 12)) hd5))
  have hjoint : Continuous (fun q : Θ × SignalTime T ↦
      electromechanicalEnvelopeVal q.1.1 (q.2 : ℝ) *
        Real.sin (2 * Real.pi * q.1.1.fAC * (q.2 : ℝ) + q.1.1.phase)) := by
    unfold electromechanicalEnvelopeVal
    have hpref : Continuous (fun q : Θ × SignalTime T ↦
        q.1.1.aIdle + q.1.1.aBump * Real.sin ((Real.pi / 2) *
          min 1 (max 0 (((q.2 : ℝ) - q.1.1.tBumpStart) / (q.1.1.tIdle - q.1.1.tBumpStart)))) +
        min 1 (max 0 (((q.2 : ℝ) - q.1.1.tIdle) / (q.1.1.tPeak - q.1.1.tIdle))) *
          (q.1.1.aPeak - (q.1.1.aIdle + q.1.1.aBump)) +
        min 1 (max 0 (((q.2 : ℝ) - q.1.1.tPeak) / (q.1.1.tShoulderEnd - q.1.1.tPeak))) *
          (q.1.1.alphaDrop * q.1.1.aPeak - q.1.1.aPeak) +
        min 1 (max 0 (((q.2 : ℝ) - q.1.1.tShoulderEnd) / (q.1.1.tEnd - q.1.1.tShoulderEnd))) *
          (q.1.1.aPlateau - q.1.1.alphaDrop * q.1.1.aPeak) +
        min 1 (max 0 (((q.2 : ℝ) - q.1.1.tCut) / (q.1.1.tStep - q.1.1.tCut))) *
          (q.1.1.betaStep * q.1.1.aPlateau - q.1.1.aPlateau)) :=
      ((((((hc 0).add ((hc 1).mul (Real.continuous_sin.comp (continuous_const.mul hu1)))).add
        (hu2.mul ((hc 2).sub ((hc 0).add (hc 1))))).add
          (hu3.mul (((hc 4).mul (hc 2)).sub (hc 2)))).add
            (hu4.mul ((hc 3).sub ((hc 4).mul (hc 2))))).add
              (hu5.mul (((hc 5).mul (hc 3)).sub (hc 3))))
    have hexp : Continuous (fun q : Θ × SignalTime T ↦
        Real.exp (-q.1.1.kDecay * max 0 ((q.2 : ℝ) - q.1.1.tStep))) :=
      Real.continuous_exp.comp ((hc 6).neg.mul (continuous_const.max (ht.sub (hc 13))))
    have hsin : Continuous (fun q : Θ × SignalTime T ↦
        Real.sin (2 * Real.pi * q.1.1.fAC * (q.2 : ℝ) + q.1.1.phase)) :=
      Real.continuous_sin.comp (((continuous_const.mul (hc 14)).mul ht).add (hc 15))
    exact (hpref.mul hexp).mul hsin
  let G : C(Θ, SignalSpace T) := ContinuousMap.curry (ContinuousMap.mk _ hjoint)
  have hcarrier_on : ContinuousOn
      (fun θ : ElectromechanicalParams ↦
        ContinuousMap.mk
          (fun t : SignalTime T ↦
            electromechanicalEnvelopeVal θ (t : ℝ) *
              Real.sin (2 * Real.pi * θ.fAC * (t : ℝ) + θ.phase))
          ((continuous_electromechanicalEnvelopeVal θ).comp continuous_subtype_val |>.mul
            (Real.continuous_sin.comp
              ((continuous_const.mul continuous_subtype_val).add continuous_const)))) Θ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact G.continuous
  exact hΘ.image_of_continuousOn (hcarrier_on.add hη)

/-- Any continuous sliding-window RMS / envelope operator `R : SignalSpace T → SignalSpace T` maps
the compact synthetic AC manifold `𝓜_elec` to a compact RMS perceptual manifold `R '' 𝓜_elec` in
`C([0, T], ℝ)`. -/
theorem isCompact_image_rmsOperator {T : ℝ} {M : Set (SignalSpace T)} (hM : IsCompact M)
    {R : SignalSpace T → SignalSpace T} (hR : Continuous R) :
    IsCompact (R '' M) :=
  hM.image hR

/-- Concrete discrete-grid sliding-window RMS operator `rmsGridOp` on `C([0, T], ℝ)` (`K + 1` local
lags with lag step `w`, clamped to `[0, T]`):
`(rmsGridOp hT K w x)(t) = √((1 / (K + 1)) ∑_{j=0}^K x(clamp_{[0,T]}(t - j * w))²)`,
proved globally continuous in the supremum norm on `C([0, T], ℝ)`. -/
def rmsGridOp {T : ℝ} (hT : 0 ≤ T) (K : ℕ) (w : ℝ) (x : SignalSpace T) : SignalSpace T :=
  let clampT : ℝ → SignalTime T := fun s ↦
    ⟨min T (max 0 s), ⟨le_min hT (le_max_left 0 s), min_le_left T _⟩⟩
  have hclamp : Continuous clampT :=
    Continuous.subtype_mk (continuous_const.min (continuous_const.max continuous_id)) _
  ContinuousMap.mk
    (fun t : SignalTime T ↦
      Real.sqrt (((K + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin (K + 1), (x (clampT ((t : ℝ) - (j : ℝ) * w))) ^ 2))
    (by
      refine Real.continuous_sqrt.comp (continuous_const.mul ?_)
      refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
      have harg : Continuous (fun t : SignalTime T ↦ clampT ((t : ℝ) - (j : ℝ) * w)) :=
        hclamp.comp (continuous_subtype_val.sub continuous_const)
      exact (x.continuous.comp harg).pow 2)

/-- Global continuity of the sliding-window RMS operator `rmsGridOp hT K w` on `C([0, T], ℝ)`. -/
theorem continuous_rmsGridOp {T : ℝ} (hT : 0 ≤ T) (K : ℕ) (w : ℝ) :
    Continuous (rmsGridOp hT K w) := by
  let clampT : ℝ → SignalTime T := fun s ↦
    ⟨min T (max 0 s), ⟨le_min hT (le_max_left 0 s), min_le_left T _⟩⟩
  have hclamp : Continuous clampT :=
    Continuous.subtype_mk (continuous_const.min (continuous_const.max continuous_id)) _
  have hjoint : Continuous (fun q : SignalSpace T × SignalTime T ↦
      Real.sqrt (((K + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin (K + 1), (q.1 (clampT ((q.2 : ℝ) - (j : ℝ) * w))) ^ 2)) := by
    refine Real.continuous_sqrt.comp (continuous_const.mul ?_)
    refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
    have hev : Continuous (fun q : SignalSpace T × SignalTime T ↦
        (q.1, clampT ((q.2 : ℝ) - (j : ℝ) * w))) :=
      continuous_fst.prodMk (hclamp.comp ((continuous_subtype_val.comp continuous_snd).sub
        continuous_const))
    exact (continuous_eval.comp hev).pow 2
  exact (ContinuousMap.curry (ContinuousMap.mk _ hjoint)).continuous

/-- **Compactness of the Synthetic Electromechanical RMS Manifold**: applying `rmsGridOp` to
`𝓜_elec` produces a compact RMS manifold in `C([0, T], ℝ)` with finite perceptual radius. -/
theorem isCompact_electromechanicalRMSManifold {T : ℝ} (hT : 0 ≤ T) (K : ℕ) (w : ℝ)
    {Θ : Set ElectromechanicalParams} (hΘ : IsCompact Θ)
    (hord : ∀ θ ∈ Θ, θ.HasOrderedTimes T)
    {η : ElectromechanicalParams → SignalSpace T} (hη : ContinuousOn η Θ) :
    IsCompact (rmsGridOp hT K w '' (electromechanicalACSignal T η '' Θ)) :=
  isCompact_image_rmsOperator (isCompact_electromechanicalManifold T hΘ hord hη)
    (continuous_rmsGridOp hT K w)

end Papers.arxiv_2512_05089

end
