module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Bakary Junior Siriki, Adama Coulibaly,
   "Boundary Stabilization of a Degenerate Euler-Bernoulli Beam under Axial Force and Time
   Delay", arXiv:2512.18179 (v1), https://arxiv.org/abs/2512.18179. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18179.WellPosedness
public import Papers.arxiv_2512_18179.AuxiliaryBVP
public import Papers.arxiv_2512_18179.EnergyLyapunov

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Boundary Observability Estimate via Auxiliary Elliptic Duality (Lemma 3)

Rigorous Hilbert-space proof of the boundary observability estimate (`eq:97a`–`eq:117`, Lemma 3)
for classical solutions of the delayed degenerate Euler–Bernoulli beam system in
`arXiv:2512.18179v1`, proved under standard Lean axioms.

## Source correspondence

`a2.tex` (`arXiv:2512.18179v1`):
* `eq:100`–`eq:101`, `eq:114` (lines 1457–1474, 1637–1647): continuous linear auxiliary elliptic
  solution map `auxSolCLM` along `BeamEnergySpace`, time-differentiation along trajectories, and
  compatibility `auxSolCLM_beamOperator` with the semigroup generator `beamOperator`.
* `eq:102`–`eq:106` (lines 1476–1569): pointwise PDE–BVP duality identities
  `inner_beamOperator_v_auxSolCLM` and `obs_boundary_identity`.
* `eq:107`–`eq:117`, Lemma 3 (`\label{l3}`, `eq:97a`–`eq:99`, lines 1426–1679):
  `wRep1_sub_wRep0`, `observability_energy_drop_integral`,
  `observability_estimate_of_isClassicalSolution`, and `observability_estimate_Ioo`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2512_18179

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval NNReal Topology

local instance instFactOneLeTwoOE : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instIsFiniteMeasureIoo01OE :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩

section Observability

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} {q : W1Inf} {q₀ q₁ q₂ : ℝ}
  {hq : IsAdmissibleAxialForce q q₀ q₁ q₂} {κ_r κ_v κ_b κ_a κ_d γ τ : ℝ}
  {hκb : 0 ≤ κ_b} {hκr : 0 ≤ κ_r} {hγ : 0 < γ} {hτ : 0 < τ}

local notation "ℋ" => BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ
local notation "𝔸" => beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ

/-! ### 1. Continuous Auxiliary Elliptic Solution Map along `ℋ` (`eq:100`–`eq:101`, `eq:114`) -/

/-- Continuous linear map lifting a beam state `U ∈ ℋ` to the auxiliary elliptic solution
`y = auxBVP hq hκb hκr U.u.evalOneL U.u.derivOneL` in `H_{\sigma,0}^2(0, 1)`. -/
def auxSolCLM : ℋ →L[ℝ] BeamH2Zero hσ :=
  (auxBVPL (hσ := hσ) hq hκb hκr).comp
    ((DegenerateH2Clamped.evalOneL.comp BeamEnergySpace.uL).prod
      (DegenerateH2Clamped.derivOneL.comp BeamEnergySpace.uL))

/-- Function-level definitional identity for `auxSolCLM`. -/
theorem auxSolCLM_def :
    (auxSolCLM : ℋ →L[ℝ] BeamH2Zero hσ) =
      (auxBVPL (hσ := hσ) hq hκb hκr).comp
        ((DegenerateH2Clamped.evalOneL.comp BeamEnergySpace.uL).prod
          (DegenerateH2Clamped.derivOneL.comp BeamEnergySpace.uL)) := by rfl

/-- Evaluation formula for `auxSolCLM` in terms of `auxBVPL`. -/
@[simp, grind =] theorem auxSolCLM_apply (U : ℋ) :
    auxSolCLM U = auxBVPL (hσ := hσ) hq hκb hκr (U.u.evalOneL, U.u.derivOneL) := by
  simp only [auxSolCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    BeamEnergySpace.uL_apply]

/-- Evaluation formula for `auxSolCLM` in terms of `auxBVP`. -/
theorem auxSolCLM_apply_eq_auxBVP (U : ℋ) :
    auxSolCLM U = auxBVP (hσ := hσ) hq hκb hκr U.u.evalOneL U.u.derivOneL := by
  rw [auxSolCLM_apply, auxBVP_eq_auxBVPL]

/-- Compatibility of `auxSolCLM` with the generator `𝔸`: evaluating `auxSolCLM` at `𝔸 U` gives
the auxiliary BVP solution with right-endpoint velocity traces `(v₀(1), v₀'(1))` (`eq:114`). -/
theorem auxSolCLM_beamOperator {U : ℋ} (hU : U ∈ (𝔸).domain) :
    auxSolCLM (𝔸 ⟨U, hU⟩) =
      auxBVP (hσ := hσ) hq hκb hκr
        ((mem_beamOperator_domain_iff U).mp hU).velocityH2.evalOneL
        ((mem_beamOperator_domain_iff U).mp hU).velocityH2.derivOneL := by
  rw [auxSolCLM_apply_eq_auxBVP, beamOperator_apply_u]

/-- Chain rule for `r ↦ auxSolCLM (U r)` along any differentiable trajectory `U : ℝ → ℋ`. -/
theorem auxSolCLM_hasDerivWithinAt {U : ℝ → ℋ} {U' : ℋ} {s : Set ℝ} {t : ℝ}
    (hU : HasDerivWithinAt U U' s t) :
    HasDerivWithinAt (fun r ↦ auxSolCLM (U r)) (auxSolCLM U') s t :=
  (auxSolCLM : ℋ →L[ℝ] BeamH2Zero hσ).hasFDerivAt.comp_hasDerivWithinAt t hU

/-- Product rule for the `L²(0, 1)` velocity-auxiliary pairing along a differentiable trajectory. -/
theorem inner_v_auxSolCLM_hasDerivWithinAt {U : ℝ → ℋ} {U' : ℋ} {s : Set ℝ} {t : ℝ}
    (hU : HasDerivWithinAt U U' s t) :
    HasDerivWithinAt (fun r ↦ ⟪(U r).v, (auxSolCLM (U r)).valueL⟫_ℝ)
      (⟪U'.v, (auxSolCLM (U t)).valueL⟫_ℝ + ⟪(U t).v, (auxSolCLM U').valueL⟫_ℝ) s t := by
  have hv : HasDerivWithinAt (fun r ↦ (U r).v) U'.v s t := by
    simpa only [Function.comp_def, BeamEnergySpace.vL_apply] using
      (BeamEnergySpace.vL : ℋ →L[ℝ] _).hasFDerivAt.comp_hasDerivWithinAt t hU
  have hy : HasDerivWithinAt (fun r ↦ (auxSolCLM (U r)).valueL) (auxSolCLM U').valueL s t := by
    let valMap : ℋ →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (DegenerateH2Clamped.valueL (hσ := hσ)).comp auxSolCLM
    simpa only [Function.comp_def, valMap, ContinuousLinearMap.comp_apply,
      DegenerateH2Clamped.valueL_eq] using valMap.hasFDerivAt.comp_hasDerivWithinAt t hU
  simpa only [add_comm] using hv.inner ℝ hy

/-! ### 2. Fundamental Pointwise Duality Identity (`eq:102`–`eq:106`) -/

/-- Exact generator-auxiliary duality pairing on `D(𝔸)`:
`⟪(𝔸 U).v, y⟫_{L²} = -(u(1)² + u'(1)²) - (κ_v v₀(1) + κ_d w₀(1)) y(1) - κ_a v₀'(1) y'(1)`. -/
theorem inner_beamOperator_v_auxSolCLM {U : ℋ} (hU : U ∈ (𝔸).domain) :
    ⟪(𝔸 ⟨U, hU⟩).v, (auxSolCLM U).valueL⟫_ℝ =
      -(U.u.evalOneL ^ 2 + U.u.derivOneL ^ 2) -
        ((κ_v * ((mem_beamOperator_domain_iff U).mp hU).velocityH2.evalOneL +
            κ_d * wRep1 ((mem_beamOperator_domain_iff U).mp hU).delayH1) *
            (auxSolCLM U).evalOneL +
          κ_a * ((mem_beamOperator_domain_iff U).mp hU).velocityH2.derivOneL *
            (auxSolCLM U).derivOneL) := by
  let hU' := (mem_beamOperator_domain_iff U).mp hU
  let hu := hU'.inQSigmaQZero
  let y := auxSolCLM U
  have hv_int :
      ⟪(𝔸 ⟨U, hU⟩).v, y.valueL⟫_ℝ =
        -∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient hu.flux x * y.valueL x := by
    rw [beamOperator_apply_v, MeasureTheory.L2.inner_def, ← MeasureTheory.integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient hu.flux)] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, Pi.neg_apply]
    ring
  have hibp := hu.integral_gradient_flux_mul_valueL y
  have hvar := tripleInner_auxBVP_eq (hσ := hσ) hq hκb hκr U.u.evalOneL U.u.derivOneL U.u
  rw [tripleInner_def, ← auxSolCLM_apply_eq_auxBVP U] at hvar
  have hcomm1 :
      ∫ x in Ioo (0 : ℝ) 1, U.u.weightedSecondDerivL x * y.weightedSecondDerivL x =
        ∫ x in Ioo (0 : ℝ) 1, y.weightedSecondDerivL x * U.u.weightedSecondDerivL x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hcomm2 :
      ∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * U.u.derivL x * y.derivL x =
        ∫ x in Ioo (0 : ℝ) 1,
          qRep q (projIcc 0 1 zero_le_one x) * (y.derivL x * U.u.derivL x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hf1 := hU'.flux_trace_one
  have hm1 := hU'.moment_trace_one
  have hm1' :
      wRep1 hu.moment = -(κ_r * U.u.derivOneL + κ_a * hU'.velocityH2.derivOneL) := by
    change -wRep1 hu.moment = _ at hm1
    linarith [hm1]
  change wRep1 hu.flux = _ at hf1
  rw [hv_int, hibp, hcomm1, hcomm2, hf1, hm1']
  dsimp only [y, hU', hu] at hvar ⊢
  linarith [hvar]

/-- Pointwise PDE–BVP observability identity on `D(𝔸)` (`eq:105`–`eq:106` before time
integration). -/
theorem obs_boundary_identity {U : ℋ} (hU : U ∈ (𝔸).domain) :
    U.u.evalOneL ^ 2 + U.u.derivOneL ^ 2 =
      ⟪U.v, (auxSolCLM (𝔸 ⟨U, hU⟩)).valueL⟫_ℝ -
        (⟪(𝔸 ⟨U, hU⟩).v, (auxSolCLM U).valueL⟫_ℝ +
          ⟪U.v, (auxSolCLM (𝔸 ⟨U, hU⟩)).valueL⟫_ℝ) -
        ((κ_v * ((mem_beamOperator_domain_iff U).mp hU).velocityH2.evalOneL +
            κ_d * wRep1 ((mem_beamOperator_domain_iff U).mp hU).delayH1) *
            (auxSolCLM U).evalOneL +
          κ_a * ((mem_beamOperator_domain_iff U).mp hU).velocityH2.derivOneL *
            (auxSolCLM U).derivOneL) := by
  linarith [inner_beamOperator_v_auxSolCLM hU]

/-! ### 3. Continuous Trace Parameterization and Energy Drop via FTC (`eq:107`–`eq:117`) -/

/-- Fundamental theorem of calculus for `w ∈ H¹(0, 1)` expressed via the `L²(0, 1)` inner product
against the unit constant function. -/
theorem wRep1_sub_wRep0 (w : W1H1) :
    wRep1 w - wRep0 w =
      ⟪Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ), TauCeti.W1p.gradient w⟫_ℝ := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one w
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ ⟨1, right_mem_Icc.mpr zero_le_one⟩
  rw [← wRep0_apply, ← wRep1_apply, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at hftc
  rw [← hftc, MeasureTheory.L2.inner_def]
  refine (MeasureTheory.integral_congr_ae ?_).symm
  filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ)] with s hs
  rw [RCLike.inner_apply, conj_trivial, hs, Function.const_apply, mul_one]

private lemma integral_eq_sub_of_hasDerivWithinAt_Ici {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hf' : ContinuousOn f' (Ici 0))
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t)
    {r T : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) :
    ∫ t in r..T, f' t = f T - f r := by
  rcases hrT.eq_or_lt with rfl | hlt
  · simp
  have hsub : Icc r T ⊆ Ici 0 := fun _ hx ↦ hr.trans hx.1
  have hcont : ContinuousOn f (Icc r T) := hf.mono hsub
  have hderiv : ∀ t ∈ Ioo r T, HasDerivAt f (f' t) t := fun t ht ↦
    (hd t (hr.trans ht.1.le)).hasDerivAt (Ici_mem_nhds (hr.trans_lt ht.1))
  have hint : IntervalIntegrable f' volume r T :=
    (hf'.mono hsub).intervalIntegrable_of_Icc hrT
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrT hcont hderiv hint

private lemma beamEnergy_sub_eq_neg_integral_inner {U₀ : ℋ} {U : ℝ → ℋ}
    (hsol : TauCeti.Semigroups.IsClassicalSolution 𝔸 U₀ U) {r T : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) :
    beamEnergy (U r) - beamEnergy (U T) =
      -∫ t in r..T, ⟪if ht : 0 ≤ t then 𝔸 ⟨U t, hsol.mem_domain ht⟩ else 0, U t⟫_ℝ := by
  let U' : ℝ → ℋ := fun t ↦ if ht : 0 ≤ t then 𝔸 ⟨U t, hsol.mem_domain ht⟩ else 0
  have hf : ContinuousOn (fun t ↦ beamEnergy (U t)) (Ici 0) :=
    continuous_beamEnergy.comp_continuousOn hsol.continuousOn
  have hU'_cont : ContinuousOn U' (Ici 0) :=
    beam_classicalSolution_continuousOn_generator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ
      hsol
  have hf' : ContinuousOn (fun t ↦ ⟪U' t, U t⟫_ℝ) (Ici 0) :=
    hU'_cont.inner hsol.continuousOn
  have hd : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s ↦ beamEnergy (U s)) ⟪U' t, U t⟫_ℝ (Ici 0) t := fun t ht ↦ by
    have hderiv := beamEnergy_hasDerivWithinAt_of_hasDerivWithinAt (hsol.hasDerivWithinAt ht)
    simpa only [U', ht, ↓reduceDIte] using hderiv
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Ici hf hf' hd hr hrT
  linarith

private lemma inner_v_auxSolCLM_sub_eq_integral {U₀ : ℋ} {U : ℝ → ℋ}
    (hsol : TauCeti.Semigroups.IsClassicalSolution 𝔸 U₀ U) {r T : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) :
    ⟪(U T).v, (auxSolCLM (U T)).valueL⟫_ℝ - ⟪(U r).v, (auxSolCLM (U r)).valueL⟫_ℝ =
      ∫ t in r..T,
        (⟪(if ht : 0 ≤ t then 𝔸 ⟨U t, hsol.mem_domain ht⟩ else 0).v, (auxSolCLM (U t)).valueL⟫_ℝ +
          ⟪(U t).v, (auxSolCLM (if ht : 0 ≤ t then 𝔸 ⟨U t, hsol.mem_domain ht⟩
            else 0)).valueL⟫_ℝ) := by
  let U' : ℝ → ℋ := fun t ↦ if ht : 0 ≤ t then 𝔸 ⟨U t, hsol.mem_domain ht⟩ else 0
  let yL : ℋ →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (DegenerateH2Clamped.valueL (hσ := hσ)).comp auxSolCLM
  have hf : ContinuousOn (fun t ↦ ⟪(U t).v, (auxSolCLM (U t)).valueL⟫_ℝ) (Ici 0) := by
    have hv : ContinuousOn (fun t ↦ (U t).v) (Ici 0) := by
      simpa only [Function.comp_def, BeamEnergySpace.vL_apply] using
        BeamEnergySpace.vL.continuous.comp_continuousOn hsol.continuousOn
    have hy : ContinuousOn (fun t ↦ (auxSolCLM (U t)).valueL) (Ici 0) :=
      yL.continuous.comp_continuousOn hsol.continuousOn
    exact hv.inner hy
  have hf' : ContinuousOn (fun t ↦ ⟪(U' t).v, (auxSolCLM (U t)).valueL⟫_ℝ +
      ⟪(U t).v, (auxSolCLM (U' t)).valueL⟫_ℝ) (Ici 0) := by
    have hU' : ContinuousOn U' (Ici 0) :=
      beam_classicalSolution_continuousOn_generator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ
        hsol
    have hvU : ContinuousOn (fun t ↦ (U t).v) (Ici 0) := by
      simpa only [Function.comp_def, BeamEnergySpace.vL_apply] using
        BeamEnergySpace.vL.continuous.comp_continuousOn hsol.continuousOn
    have hvU' : ContinuousOn (fun t ↦ (U' t).v) (Ici 0) := by
      simpa only [Function.comp_def, BeamEnergySpace.vL_apply] using
        BeamEnergySpace.vL.continuous.comp_continuousOn hU'
    have hyU : ContinuousOn (fun t ↦ (auxSolCLM (U t)).valueL) (Ici 0) :=
      yL.continuous.comp_continuousOn hsol.continuousOn
    have hyU' : ContinuousOn (fun t ↦ (auxSolCLM (U' t)).valueL) (Ici 0) :=
      yL.continuous.comp_continuousOn hU'
    exact (hvU'.inner hyU).add (hvU.inner hyU')
  have hd : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s ↦ ⟪(U s).v, (auxSolCLM (U s)).valueL⟫_ℝ)
        (⟪(U' t).v, (auxSolCLM (U t)).valueL⟫_ℝ + ⟪(U t).v, (auxSolCLM (U' t)).valueL⟫_ℝ)
        (Ici 0) t := fun t ht ↦ by
    have hderiv := inner_v_auxSolCLM_hasDerivWithinAt (hσ := hσ) (hq := hq)
      (hκb := hκb) (hκr := hκr) (hγ := hγ) (hτ := hτ) (hsol.hasDerivWithinAt ht)
    simpa only [U', ht, ↓reduceDIte] using hderiv
  exact (integral_eq_sub_of_hasDerivWithinAt_Ici hf hf' hd hr hrT).symm

private lemma boundary_traces_eq_generator_eval {U₀ : ℋ} {U : ℝ → ℋ}
    (hsol : TauCeti.Semigroups.IsClassicalSolution 𝔸 U₀ U) {t : ℝ} (ht : 0 ≤ t) :
    let U' : ℋ := 𝔸 ⟨U t, hsol.mem_domain ht⟩
    let hUt := (mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)
    U'.u.evalOneL = wRep0 hUt.delayH1 ∧
      U'.u.evalOneL = hUt.velocityH2.evalOneL ∧
      U'.u.derivOneL = hUt.velocityH2.derivOneL ∧
      U'.u.evalOneL -
          τ * ⟪Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ), U'.w⟫_ℝ =
        wRep1 hUt.delayH1 := by
  dsimp only
  let hUt := (mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)
  have hu_eval : (𝔸 ⟨U t, hsol.mem_domain ht⟩).u.evalOneL = hUt.velocityH2.evalOneL := by
    rw [beamOperator_apply_u]
  have hw0 : (𝔸 ⟨U t, hsol.mem_domain ht⟩).u.evalOneL = wRep0 hUt.delayH1 :=
    hu_eval.trans hUt.delay_trace_zero.symm
  have hu_deriv : (𝔸 ⟨U t, hsol.mem_domain ht⟩).u.derivOneL = hUt.velocityH2.derivOneL := by
    rw [beamOperator_apply_u]
  have hw1 :
      (𝔸 ⟨U t, hsol.mem_domain ht⟩).u.evalOneL -
          τ * ⟪Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ),
            (𝔸 ⟨U t, hsol.mem_domain ht⟩).w⟫_ℝ =
        wRep1 hUt.delayH1 := by
    rw [hw0, beamOperator_apply_w, inner_smul_right, ← wRep1_sub_wRep0 hUt.delayH1]
    have hτne : τ ≠ 0 := hτ.ne'
    field_simp
    ring
  exact ⟨hw0, hu_eval, hu_deriv, hw1⟩

/-- Integrated boundary dissipation inequality along classical solutions via FTC (`eq:40`
integrated over `[r, T]`). -/
theorem observability_energy_drop_integral
    {U₀ : ℋ} {U : ℝ → ℋ}
    (hsol : TauCeti.Semigroups.IsClassicalSolution 𝔸 U₀ U)
    {r T : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) :
    dissipationConst κ_v κ_d κ_a γ *
        (∫ t in r..T,
          ((if ht : 0 ≤ t then
              wRep0 ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).delayH1
            else 0) ^ 2 +
           (if ht : 0 ≤ t then
              wRep1 ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).delayH1
            else 0) ^ 2 +
           (if ht : 0 ≤ t then
              ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).velocityH2.derivOneL
            else 0) ^ 2)) ≤
      beamEnergy (U r) - beamEnergy (U T) := by
  let c₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ)
  let U' : ℝ → ℋ := fun t ↦ if ht : 0 ≤ t then 𝔸 ⟨U t, hsol.mem_domain ht⟩ else 0
  let ut₁ : ℝ → ℝ := fun t ↦ (U' t).u.evalOneL
  let w₁ : ℝ → ℝ := fun t ↦ (U' t).u.evalOneL - τ * ⟪c₁, (U' t).w⟫_ℝ
  let uxt₁ : ℝ → ℝ := fun t ↦ (U' t).u.derivOneL
  let dissSq : ℝ → ℝ := fun t ↦ ut₁ t ^ 2 + w₁ t ^ 2 + uxt₁ t ^ 2
  have hU' : ContinuousOn U' (Ici 0) :=
    beam_classicalSolution_continuousOn_generator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ
      hsol
  have hut₁_cont : ContinuousOn ut₁ (Ici 0) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.uL_apply] using
      ((DegenerateH2Clamped.evalOneL (hσ := hσ)).comp
        BeamEnergySpace.uL).continuous.comp_continuousOn hU'
  have hw₁_cont : ContinuousOn w₁ (Ici 0) := by
    have h1 : ContinuousOn (fun t ↦ ⟪c₁, (U' t).w⟫_ℝ) (Ici 0) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        BeamEnergySpace.wL_apply] using
        ((innerSL ℝ c₁).comp BeamEnergySpace.wL).continuous.comp_continuousOn hU'
    exact hut₁_cont.sub (continuousOn_const.mul h1)
  have huxt₁_cont : ContinuousOn uxt₁ (Ici 0) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.uL_apply] using
      ((DegenerateH2Clamped.derivOneL (hσ := hσ)).comp
        BeamEnergySpace.uL).continuous.comp_continuousOn hU'
  have hdiss_cont : ContinuousOn dissSq (Ici 0) :=
    ((hut₁_cont.pow 2).add (hw₁_cont.pow 2)).add (huxt₁_cont.pow 2)
  have hcongr_diss :
      (fun t ↦
        ((if ht : 0 ≤ t then
            wRep0 ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).delayH1
          else 0) ^ 2 +
         (if ht : 0 ≤ t then
            wRep1 ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).delayH1
          else 0) ^ 2 +
         (if ht : 0 ≤ t then
            ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).velocityH2.derivOneL
          else 0) ^ 2)) = dissSq := by
    ext t
    by_cases ht : 0 ≤ t
    · obtain ⟨hw0, _, hu_deriv, hw1⟩ := boundary_traces_eq_generator_eval hsol ht
      simp only [ht, ↓reduceDIte]
      dsimp only [dissSq, ut₁, w₁, uxt₁, U']
      simp only [ht, ↓reduceDIte]
      rw [hw1, hw0, hu_deriv]
    · simp only [ht, ↓reduceDIte]
      dsimp only [dissSq, ut₁, w₁, uxt₁, U']
      simp only [ht, ↓reduceDIte, BeamEnergySpace.u_zero, BeamEnergySpace.w_zero, map_zero,
        inner_zero_right, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
  rw [hcongr_diss]
  have hsub : Icc r T ⊆ Ici 0 := fun _ hx ↦ hr.trans hx.1
  have hdiss_int : IntervalIntegrable (fun t ↦ dissipationConst κ_v κ_d κ_a γ * dissSq t)
      volume r T :=
    ((continuousOn_const.mul hdiss_cont).mono hsub).intervalIntegrable_of_Icc hrT
  have hneg_int : IntervalIntegrable (fun t ↦ -⟪U' t, U t⟫_ℝ) volume r T :=
    (((hU'.inner hsol.continuousOn).neg).mono hsub).intervalIntegrable_of_Icc hrT
  have hmono : ∀ t ∈ Icc r T,
      dissipationConst κ_v κ_d κ_a γ * dissSq t ≤ -⟪U' t, U t⟫_ℝ := by
    intro t ht_mem
    have ht : 0 ≤ t := hr.trans ht_mem.1
    obtain ⟨hw0, _, hu_deriv, hw1⟩ := boundary_traces_eq_generator_eval hsol ht
    dsimp only [dissSq, ut₁, w₁, uxt₁, U']
    simp only [ht, ↓reduceDIte]
    rw [hw1, hw0, hu_deriv, beamOperator_inner_self_eq ⟨U t, hsol.mem_domain ht⟩]
    linarith [boundary_dissipation_quadratic_le κ_v κ_d κ_a γ
      (wRep0 ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).delayH1)
      (wRep1 ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).delayH1)
      ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).velocityH2.derivOneL]
  have hint_mono := intervalIntegral.integral_mono_on hrT hdiss_int hneg_int hmono
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg] at hint_mono
  exact hint_mono.trans_eq (beamEnergy_sub_eq_neg_integral_inner hsol hr hrT).symm

/-! ### 4. Boundary Observability Estimate (Lemma 3, `eq:98`) -/

private lemma abs_inner_le_obsConstC3_beamEnergy
    (hq₀ : 0 < q₀) (hκb_pos : 0 < κ_b) (hκr_pos : 0 < κ_r) (U : ℋ) :
    |⟪U.v, (auxSolCLM U).valueL⟫_ℝ| ≤ obsConstC3 σ q₀ κ_b κ_r * beamEnergy U := by
  let y := auxSolCLM U
  have hip : |⟪U.v, y.valueL⟫_ℝ| ≤ (1 / 2) * (‖U.v‖ ^ 2 + ‖y.valueL‖ ^ 2) := by
    have hcs := abs_real_inner_le_norm U.v y.valueL
    nlinarith [sq_nonneg (‖U.v‖ - ‖y.valueL‖)]
  have hy : ‖y.valueL‖ ^ 2 ≤
      (1 / q₀) * (auxBoundConst σ q₀ U.u.evalOneL U.u.derivOneL) ^ 2 := by
    simpa only [y, auxSolCLM_apply_eq_auxBVP] using
      norm_valueL_auxBVP_sq_le (hσ := hσ) hq hκb hκr U.u.evalOneL U.u.derivOneL
  have hE_dom :
      (1 / 2) * ‖U.v‖ ^ 2 + (κ_b / 2) * U.u.evalOneL ^ 2 + (κ_r / 2) * U.u.derivOneL ^ 2 ≤
        beamEnergy U := by
    rw [beamEnergy_eq_norms]
    have h1 : 0 ≤ ‖U.u.weightedSecondDerivL‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖mulSqrtAxialL q hq U.u.derivL‖ ^ 2 := sq_nonneg _
    have h3 : 0 ≤ γ * τ * ‖U.w‖ ^ 2 := mul_nonneg (mul_pos hγ hτ).le (sq_nonneg _)
    linarith
  exact abs_inner_le_obsConstC3_mul σ hq₀ hκb_pos hκr_pos hip hy (sq_nonneg _) hE_dom

/-- **Lemma 3 (`\label{l3}`, `eq:98`, `a2.tex:1426–1679`)**: boundary observability estimate
bounding `∫_r^T (u(1, t)² + u_x(1, t)²) dt` on `[r, T]` (`0 ≤ r ≤ T`) for every classical
solution `U` of the delayed degenerate beam system and every `δ_tilde > 0`. -/
theorem observability_estimate_of_isClassicalSolution
    (hκb_pos : 0 < κ_b) (hκr_pos : 0 < κ_r)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ)
    {δ_tilde : ℝ} (hδt : 0 < δ_tilde)
    {U₀ : ℋ} {U : ℝ → ℋ}
    (hsol : TauCeti.Semigroups.IsClassicalSolution 𝔸 U₀ U)
    {r T : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) :
    (∫ t in r..T, ((U t).u.evalOneL ^ 2 + (U t).u.derivOneL ^ 2)) ≤
      2 * (δ_tilde * (∫ t in r..T, beamEnergy (U t)) +
        obsConstC2 σ q₀ κ_r κ_v κ_b κ_a κ_d γ δ_tilde *
          (beamEnergy (U r) - beamEnergy (U T)) +
        obsConstC3 σ q₀ κ_b κ_r * (beamEnergy (U T) + beamEnergy (U r))) := by
  let c₁ : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ)
  let U' : ℝ → ℋ := fun t ↦ if ht : 0 ≤ t then 𝔸 ⟨U t, hsol.mem_domain ht⟩ else 0
  let ut₁ : ℝ → ℝ := fun t ↦ (U' t).u.evalOneL
  let w₁ : ℝ → ℝ := fun t ↦ (U' t).u.evalOneL - τ * ⟪c₁, (U' t).w⟫_ℝ
  let uxt₁ : ℝ → ℝ := fun t ↦ (U' t).u.derivOneL
  let dissSq : ℝ → ℝ := fun t ↦ ut₁ t ^ 2 + w₁ t ^ 2 + uxt₁ t ^ 2
  let bdrySq : ℝ → ℝ := fun t ↦ (U t).u.evalOneL ^ 2 + (U t).u.derivOneL ^ 2
  let ip : ℝ → ℝ := fun t ↦ ⟪(U t).v, (auxSolCLM (U' t)).valueL⟫_ℝ
  let dtIp : ℝ → ℝ := fun t ↦
    ⟪(U' t).v, (auxSolCLM (U t)).valueL⟫_ℝ + ⟪(U t).v, (auxSolCLM (U' t)).valueL⟫_ℝ
  let bpair : ℝ → ℝ := fun t ↦
    (κ_v * ut₁ t + κ_d * w₁ t) * (auxSolCLM (U t)).evalOneL +
      κ_a * uxt₁ t * (auxSolCLM (U t)).derivOneL
  let yL : ℋ →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (DegenerateH2Clamped.valueL (hσ := hσ)).comp auxSolCLM
  have hU_cont : ContinuousOn U (Ici 0) := hsol.continuousOn
  have hU'_cont : ContinuousOn U' (Ici 0) :=
    beam_classicalSolution_continuousOn_generator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ
      hsol
  have hu_eval_cont : ContinuousOn (fun t ↦ (U t).u.evalOneL) (Ici 0) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.uL_apply] using
      ((DegenerateH2Clamped.evalOneL (hσ := hσ)).comp
        BeamEnergySpace.uL).continuous.comp_continuousOn hU_cont
  have hu_deriv_cont : ContinuousOn (fun t ↦ (U t).u.derivOneL) (Ici 0) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.uL_apply] using
      ((DegenerateH2Clamped.derivOneL (hσ := hσ)).comp
        BeamEnergySpace.uL).continuous.comp_continuousOn hU_cont
  have hbdry_cont : ContinuousOn bdrySq (Ici 0) :=
    (hu_eval_cont.pow 2).add (hu_deriv_cont.pow 2)
  have hut₁_cont : ContinuousOn ut₁ (Ici 0) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.uL_apply] using
      ((DegenerateH2Clamped.evalOneL (hσ := hσ)).comp
        BeamEnergySpace.uL).continuous.comp_continuousOn hU'_cont
  have hw₁_cont : ContinuousOn w₁ (Ici 0) := by
    have h1 : ContinuousOn (fun t ↦ ⟪c₁, (U' t).w⟫_ℝ) (Ici 0) := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        BeamEnergySpace.wL_apply] using
        ((innerSL ℝ c₁).comp BeamEnergySpace.wL).continuous.comp_continuousOn hU'_cont
    exact hut₁_cont.sub (continuousOn_const.mul h1)
  have huxt₁_cont : ContinuousOn uxt₁ (Ici 0) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, BeamEnergySpace.uL_apply] using
      ((DegenerateH2Clamped.derivOneL (hσ := hσ)).comp
        BeamEnergySpace.uL).continuous.comp_continuousOn hU'_cont
  have hdiss_cont : ContinuousOn dissSq (Ici 0) :=
    ((hut₁_cont.pow 2).add (hw₁_cont.pow 2)).add (huxt₁_cont.pow 2)
  have hvU_cont : ContinuousOn (fun t ↦ (U t).v) (Ici 0) := by
    simpa only [Function.comp_def, BeamEnergySpace.vL_apply] using
      BeamEnergySpace.vL.continuous.comp_continuousOn hU_cont
  have hvU'_cont : ContinuousOn (fun t ↦ (U' t).v) (Ici 0) := by
    simpa only [Function.comp_def, BeamEnergySpace.vL_apply] using
      BeamEnergySpace.vL.continuous.comp_continuousOn hU'_cont
  have hyU_cont : ContinuousOn (fun t ↦ (auxSolCLM (U t)).valueL) (Ici 0) :=
    yL.continuous.comp_continuousOn hU_cont
  have hyU'_cont : ContinuousOn (fun t ↦ (auxSolCLM (U' t)).valueL) (Ici 0) :=
    yL.continuous.comp_continuousOn hU'_cont
  have hip_cont : ContinuousOn ip (Ici 0) := hvU_cont.inner hyU'_cont
  have hdtIp_cont : ContinuousOn dtIp (Ici 0) :=
    (hvU'_cont.inner hyU_cont).add (hvU_cont.inner hyU'_cont)
  have hy_eval_cont : ContinuousOn (fun t ↦ (auxSolCLM (U t)).evalOneL) (Ici 0) :=
    ((DegenerateH2Clamped.evalOneL (hσ := hσ)).comp
      auxSolCLM).continuous.comp_continuousOn hU_cont
  have hy_deriv_cont : ContinuousOn (fun t ↦ (auxSolCLM (U t)).derivOneL) (Ici 0) :=
    ((DegenerateH2Clamped.derivOneL (hσ := hσ)).comp
      auxSolCLM).continuous.comp_continuousOn hU_cont
  have hbpair_cont : ContinuousOn bpair (Ici 0) :=
    (((continuousOn_const.mul hut₁_cont).add (continuousOn_const.mul hw₁_cont)).mul
      hy_eval_cont).add ((continuousOn_const.mul huxt₁_cont).mul hy_deriv_cont)
  have hE_cont : ContinuousOn (fun t ↦ beamEnergy (U t)) (Ici 0) :=
    continuous_beamEnergy.comp_continuousOn hU_cont
  have hsub : Icc r T ⊆ Ici 0 := fun _ hx ↦ hr.trans hx.1
  have hbdry_int : IntervalIntegrable bdrySq volume r T :=
    (hbdry_cont.mono hsub).intervalIntegrable_of_Icc hrT
  have hdiss_int : IntervalIntegrable dissSq volume r T :=
    (hdiss_cont.mono hsub).intervalIntegrable_of_Icc hrT
  have hip_abs_int : IntervalIntegrable (fun t ↦ |ip t|) volume r T :=
    ((hip_cont.abs).mono hsub).intervalIntegrable_of_Icc hrT
  have hdtIp_int : IntervalIntegrable dtIp volume r T :=
    (hdtIp_cont.mono hsub).intervalIntegrable_of_Icc hrT
  have hbpair_abs_int : IntervalIntegrable (fun t ↦ |bpair t|) volume r T :=
    ((hbpair_cont.abs).mono hsub).intervalIntegrable_of_Icc hrT
  have hE_int : IntervalIntegrable (fun t ↦ beamEnergy (U t)) volume r T :=
    (hE_cont.mono hsub).intervalIntegrable_of_Icc hrT
  have hpt_bdry : ∀ t ∈ Icc r T, bdrySq t ≤ |ip t| + (-dtIp t) + |bpair t| := by
    intro t ht_mem
    have ht : 0 ≤ t := hr.trans ht_mem.1
    obtain ⟨hw0, hu_eval, hu_deriv, hw1⟩ := boundary_traces_eq_generator_eval hsol ht
    have hid := obs_boundary_identity (hσ := hσ) (hq := hq) (κ_r := κ_r) (κ_v := κ_v)
      (κ_b := κ_b) (κ_a := κ_a) (κ_d := κ_d) (γ := γ) (τ := τ) (hκb := hκb) (hκr := hκr)
      (hγ := hγ) (hτ := hτ) (hsol.mem_domain ht)
    have hbdry_eq : bdrySq t = ip t - dtIp t - bpair t := by
      dsimp only [bdrySq, ip, dtIp, bpair, ut₁, w₁, uxt₁, U']
      simp only [ht, ↓reduceDIte]
      rw [hw1, hu_eval, hu_deriv]
      exact hid
    have h1 : ip t ≤ |ip t| := le_abs_self _
    have h2 : -bpair t ≤ |bpair t| := neg_le_abs _
    linarith
  have hneg_int : IntervalIntegrable (fun t ↦ -dtIp t) volume r T := hdtIp_int.neg
  have hsum_int : IntervalIntegrable (fun t ↦ |ip t| + (-dtIp t) + |bpair t|) volume r T :=
    (hip_abs_int.add hneg_int).add hbpair_abs_int
  have hbdry_mono := intervalIntegral.integral_mono_on hrT hbdry_int hsum_int hpt_bdry
  have hsum_eval :
      (∫ t in r..T, (|ip t| + (-dtIp t) + |bpair t|)) =
        (∫ t in r..T, |ip t|) - (∫ t in r..T, dtIp t) + ∫ t in r..T, |bpair t| := by
    have h1 : (∫ t in r..T, (|ip t| + (-dtIp t) + |bpair t|)) =
        (∫ t in r..T, (|ip t| + (-dtIp t))) + ∫ t in r..T, |bpair t| :=
      intervalIntegral.integral_add (hip_abs_int.add hneg_int) hbpair_abs_int
    have h2 : (∫ t in r..T, (|ip t| + (-dtIp t))) =
        (∫ t in r..T, |ip t|) + ∫ t in r..T, (-dtIp t) :=
      intervalIntegral.integral_add hip_abs_int hneg_int
    have h3 : (∫ t in r..T, (-dtIp t)) = -∫ t in r..T, dtIp t :=
      intervalIntegral.integral_neg
    linarith
  have hftc_ip :
      -(∫ t in r..T, dtIp t) ≤ obsConstC3 σ q₀ κ_b κ_r * (beamEnergy (U T) + beamEnergy (U r)) := by
    have heq := inner_v_auxSolCLM_sub_eq_integral hsol hr hrT
    have heq' : ∫ t in r..T, dtIp t =
        ⟪(U T).v, (auxSolCLM (U T)).valueL⟫_ℝ - ⟪(U r).v, (auxSolCLM (U r)).valueL⟫_ℝ := by
      simpa only [dtIp, U'] using heq.symm
    have hneg : -(∫ t in r..T, dtIp t) ≤ |∫ t in r..T, dtIp t| := neg_le_abs _
    have htri : |⟪(U T).v, (auxSolCLM (U T)).valueL⟫_ℝ -
          ⟪(U r).v, (auxSolCLM (U r)).valueL⟫_ℝ| ≤
        |⟪(U T).v, (auxSolCLM (U T)).valueL⟫_ℝ| + |⟪(U r).v, (auxSolCLM (U r)).valueL⟫_ℝ| :=
      abs_sub _ _
    have hT := abs_inner_le_obsConstC3_beamEnergy hq.q₀_pos hκb_pos hκr_pos (U T)
    have hr_bd := abs_inner_le_obsConstC3_beamEnergy hq.q₀_pos hκb_pos hκr_pos (U r)
    rw [heq'] at hneg
    linarith
  let δ := obsDeltaConst σ q₀ κ_b κ_r
  let Mb := max (κ_v ^ 2 / δ) (max (κ_d ^ 2 / δ) (κ_a ^ 2 / (2 * δ)))
  have hδ_pos : 0 < δ := obsDeltaConst_pos σ hq.q₀_pos hκb_pos hκr_pos
  have hMb_nn : 0 ≤ Mb :=
    (div_nonneg (sq_nonneg _) hδ_pos.le).trans (le_max_left _ _)
  have hbpair_pt : ∀ t ∈ Icc r T, |bpair t| ≤ Mb * dissSq t + (1 / 2) * bdrySq t := by
    intro t ht_mem
    have hy : κ_b * (auxSolCLM (U t)).evalOneL ^ 2 +
          κ_r * (auxSolCLM (U t)).derivOneL ^ 2 ≤
        (auxBoundConst σ q₀ (U t).u.evalOneL (U t).u.derivOneL) ^ 2 := by
      simpa only [auxSolCLM_apply_eq_auxBVP] using
        boundary_energy_auxBVP_le (hσ := hσ) hq hκb hκr (U t).u.evalOneL (U t).u.derivOneL
    exact obs_boundary_pairing_le σ hq.q₀_pos hκb_pos hκr_pos κ_v κ_d κ_a
      (U t).u.evalOneL (U t).u.derivOneL (ut₁ t) (w₁ t) (uxt₁ t) hy
  have hbpair_int_le :
      ∫ t in r..T, |bpair t| ≤
        Mb * (∫ t in r..T, dissSq t) + (1 / 2) * (∫ t in r..T, bdrySq t) := by
    have hmono := intervalIntegral.integral_mono_on hrT hbpair_abs_int
      ((hdiss_int.const_mul Mb).add (hbdry_int.const_mul (1 / 2))) hbpair_pt
    rwa [intervalIntegral.integral_add (hdiss_int.const_mul Mb) (hbdry_int.const_mul (1 / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  let Mv := max (1 / q₀ ^ 2) ((auxTraceConstC1 σ q₀) ^ 2 / q₀)
  have hMv_nn : 0 ≤ Mv :=
    (one_div_nonneg.mpr (sq_nonneg q₀)).trans (le_max_left _ _)
  have hip_pt : ∀ t ∈ Icc r T, |ip t| ≤ δ_tilde * beamEnergy (U t) + (Mv / δ_tilde) * dissSq t := by
    intro t ht_mem
    have ht : 0 ≤ t := hr.trans ht_mem.1
    obtain ⟨_, hu_eval, hu_deriv, _⟩ := boundary_traces_eq_generator_eval hsol ht
    have hip_young : |ip t| ≤
        (δ_tilde / 2) * ‖(U t).v‖ ^ 2 + (1 / (2 * δ_tilde)) * ‖(auxSolCLM (U' t)).valueL‖ ^ 2 := by
      have hcs := abs_real_inner_le_norm (U t).v (auxSolCLM (U' t)).valueL
      have hδne := hδt.ne'
      have hsq : 0 ≤ (δ_tilde * ‖(U t).v‖ - ‖(auxSolCLM (U' t)).valueL‖) ^ 2 / (2 * δ_tilde) := by
        positivity
      have hid : (δ_tilde / 2) * ‖(U t).v‖ ^ 2 +
            (1 / (2 * δ_tilde)) * ‖(auxSolCLM (U' t)).valueL‖ ^ 2 -
            ‖(U t).v‖ * ‖(auxSolCLM (U' t)).valueL‖ =
          (δ_tilde * ‖(U t).v‖ - ‖(auxSolCLM (U' t)).valueL‖) ^ 2 / (2 * δ_tilde) := by
        field_simp
        ring
      dsimp only [ip]
      linarith
    have hyt_bd : ‖(auxSolCLM (U' t)).valueL‖ ^ 2 ≤
        (1 / q₀) * (auxBoundConst σ q₀ (ut₁ t) (uxt₁ t)) ^ 2 := by
      have heq1 : ut₁ t = ((mem_beamOperator_domain_iff (U t)).mp
          (hsol.mem_domain ht)).velocityH2.evalOneL := by
        dsimp only [ut₁, U']
        simp only [ht, ↓reduceDIte]
        exact hu_eval
      have heq2 : uxt₁ t = ((mem_beamOperator_domain_iff (U t)).mp
          (hsol.mem_domain ht)).velocityH2.derivOneL := by
        dsimp only [uxt₁, U']
        simp only [ht, ↓reduceDIte]
        exact hu_deriv
      have heq_sol : auxSolCLM (U' t) = auxBVP (hσ := hσ) hq hκb hκr (ut₁ t) (uxt₁ t) := by
        dsimp only [U']
        simp only [ht, ↓reduceDIte]
        rw [heq1, heq2, auxSolCLM_beamOperator (hsol.mem_domain ht)]
      rw [heq_sol]
      exact norm_valueL_auxBVP_sq_le hq hκb hκr (ut₁ t) (uxt₁ t)
    have hE_bd : (1 / 2) * ‖(U t).v‖ ^ 2 ≤ beamEnergy (U t) := by
      rw [beamEnergy_eq_norms]
      have h1 : 0 ≤ ‖(U t).u.weightedSecondDerivL‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ ‖mulSqrtAxialL q hq (U t).u.derivL‖ ^ 2 := sq_nonneg _
      have h3 : 0 ≤ γ * τ * ‖(U t).w‖ ^ 2 := mul_nonneg (mul_pos hγ hτ).le (sq_nonneg _)
      have h4 : 0 ≤ κ_b * (U t).u.evalOneL ^ 2 := mul_nonneg hκb (sq_nonneg _)
      have h5 : 0 ≤ κ_r * (U t).u.derivOneL ^ 2 := mul_nonneg hκr (sq_nonneg _)
      linarith
    have hvp := obs_velocity_pairing_le σ hq.q₀_pos hδt hip_young hyt_bd hE_bd
    have hle_diss : ut₁ t ^ 2 + uxt₁ t ^ 2 ≤ dissSq t := by
      dsimp only [dissSq]
      linarith [sq_nonneg (w₁ t)]
    have hmul_diss := mul_le_mul_of_nonneg_left hle_diss (div_nonneg hMv_nn hδt.le)
    exact hvp.trans (add_le_add le_rfl hmul_diss)
  have hip_int_le :
      ∫ t in r..T, |ip t| ≤
        δ_tilde * (∫ t in r..T, beamEnergy (U t)) + (Mv / δ_tilde) * (∫ t in r..T, dissSq t) := by
    have hmono := intervalIntegral.integral_mono_on hrT hip_abs_int
      ((hE_int.const_mul δ_tilde).add (hdiss_int.const_mul (Mv / δ_tilde))) hip_pt
    rwa [intervalIntegral.integral_add (hE_int.const_mul δ_tilde)
        (hdiss_int.const_mul (Mv / δ_tilde)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hdrop := observability_energy_drop_integral hsol hr hrT
  have hcongr_diss :
      (∫ t in r..T,
        ((if ht : 0 ≤ t then
            wRep0 ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).delayH1
          else 0) ^ 2 +
         (if ht : 0 ≤ t then
            wRep1 ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).delayH1
          else 0) ^ 2 +
         (if ht : 0 ≤ t then
            ((mem_beamOperator_domain_iff (U t)).mp (hsol.mem_domain ht)).velocityH2.derivOneL
          else 0) ^ 2)) = ∫ t in r..T, dissSq t := by
    refine intervalIntegral.integral_congr fun t ht_mem ↦ ?_
    have ht : 0 ≤ t := by
      rw [uIcc_of_le hrT] at ht_mem
      exact hr.trans ht_mem.1
    obtain ⟨hw0, _, hu_deriv, hw1⟩ := boundary_traces_eq_generator_eval hsol ht
    dsimp only [dissSq, ut₁, w₁, uxt₁, U']
    simp only [ht, ↓reduceDIte]
    rw [hw1, hw0, hu_deriv]
  rw [hcongr_diss] at hdrop
  let d := dissipationConst κ_v κ_d κ_a γ
  have hd_pos : 0 < d := hg.dissipationConst_pos
  have hdiss_div : ∫ t in r..T, dissSq t ≤ (beamEnergy (U r) - beamEnergy (U T)) / d :=
    (le_div_iff₀ hd_pos).mpr (by rwa [mul_comm])
  have hMb_drop : Mb * (∫ t in r..T, dissSq t) ≤
      (Mb / d) * (beamEnergy (U r) - beamEnergy (U T)) := by
    have h1 := mul_le_mul_of_nonneg_left hdiss_div hMb_nn
    exact h1.trans_eq (by ring)
  have hMv_drop : (Mv / δ_tilde) * (∫ t in r..T, dissSq t) ≤
      (Mv / (δ_tilde * d)) * (beamEnergy (U r) - beamEnergy (U T)) := by
    have h1 := mul_le_mul_of_nonneg_left hdiss_div (div_nonneg hMv_nn hδt.le)
    exact h1.trans_eq (by rw [div_mul_eq_div_mul_one_div]; ring)
  have hC2_eq : Mb / d + Mv / (δ_tilde * d) =
      obsConstC2 σ q₀ κ_r κ_v κ_b κ_a κ_d γ δ_tilde := by
    rw [obsConstC2_apply]
  have hC2_mul :
      (Mb / d) * (beamEnergy (U r) - beamEnergy (U T)) +
          (Mv / (δ_tilde * d)) * (beamEnergy (U r) - beamEnergy (U T)) =
        obsConstC2 σ q₀ κ_r κ_v κ_b κ_a κ_d γ δ_tilde *
          (beamEnergy (U r) - beamEnergy (U T)) := by
    rw [← add_mul, hC2_eq]
  have hhalf :
      (1 / 2) * (∫ t in r..T, bdrySq t) ≤
        δ_tilde * (∫ t in r..T, beamEnergy (U t)) +
          obsConstC2 σ q₀ κ_r κ_v κ_b κ_a κ_d γ δ_tilde *
            (beamEnergy (U r) - beamEnergy (U T)) +
          obsConstC3 σ q₀ κ_b κ_r * (beamEnergy (U T) + beamEnergy (U r)) := by
    linarith [hbdry_mono, hsum_eval, hftc_ip, hbpair_int_le, hip_int_le,
      hMb_drop, hMv_drop, hC2_mul]
  change (∫ t in r..T, bdrySq t) ≤ _
  linarith

/-- Corollary of `observability_estimate_of_isClassicalSolution` on an open positive subinterval
`(r, T)` with `0 < r < T` (`eq:98`). -/
theorem observability_estimate_Ioo
    (hκb_pos : 0 < κ_b) (hκr_pos : 0 < κ_r)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ)
    {δ_tilde : ℝ} (hδt : 0 < δ_tilde)
    {U₀ : ℋ} {U : ℝ → ℋ}
    (hsol : TauCeti.Semigroups.IsClassicalSolution 𝔸 U₀ U)
    {r T : ℝ} (hr : 0 < r) (hrT : r < T) :
    (∫ t in r..T, ((U t).u.evalOneL ^ 2 + (U t).u.derivOneL ^ 2)) ≤
      2 * (δ_tilde * (∫ t in r..T, beamEnergy (U t)) +
        obsConstC2 σ q₀ κ_r κ_v κ_b κ_a κ_d γ δ_tilde *
          (beamEnergy (U r) - beamEnergy (U T)) +
        obsConstC3 σ q₀ κ_b κ_r * (beamEnergy (U T) + beamEnergy (U r))) :=
  observability_estimate_of_isClassicalSolution hκb_pos hκr_pos hg hδt hsol hr.le hrT.le

/-- Corollary of Lemma 3 specialized to the contraction semigroup orbit `beamOrbit` for any
initial datum `U₀ ∈ D(𝔸)`. -/
theorem observability_estimate_beamOrbit
    (hκb_pos : 0 < κ_b) (hκr_pos : 0 < κ_r)
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ)
    {δ_tilde : ℝ} (hδt : 0 < δ_tilde)
    {U₀ : ℋ} (hU₀ : U₀ ∈ (𝔸).domain)
    {r T : ℝ} (hr : 0 ≤ r) (hrT : r ≤ T) :
    let U := beamOrbit hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hg U₀
    (∫ t in r..T, ((U t).u.evalOneL ^ 2 + (U t).u.derivOneL ^ 2)) ≤
      2 * (δ_tilde * (∫ t in r..T, beamEnergy (U t)) +
        obsConstC2 σ q₀ κ_r κ_v κ_b κ_a κ_d γ δ_tilde *
          (beamEnergy (U r) - beamEnergy (U T)) +
        obsConstC3 σ q₀ κ_b κ_r * (beamEnergy (U T) + beamEnergy (U r))) :=
  observability_estimate_of_isClassicalSolution hκb_pos hκr_pos hg hδt
    (beam_isClassicalSolution_realOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ hg hU₀)
    hr hrT

end Observability

end Papers.arxiv_2512_18179
end
