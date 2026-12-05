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

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import Papers.arxiv_2512_18179.EnergySpace

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Beam Semigroup Generator, `m`-Dissipativity, and Density

Construction of the repaired semigroup domain `D(𝔸)` (`eq:22` with `Q_{σ,q,0}`) and closed-loop
generator `𝔸` (`eq:23`) on `BeamEnergySpace`, inner-product dissipation identity (`eq:26`–`eq:27`),
variational Lax–Milgram resolvent (`eq:28`–`eq:38`), `m`-dissipativity (Proposition 1), and domain
density for `arXiv:2512.18179v1` under standard Lean axioms. Explicit Case-1 counterexamples to
literal `Q_{σ,0}` surjectivity are proved in `ResolventDisproof`.

## Source correspondence

`a2.tex` (`arXiv:2512.18179v1`):
* `eq:22`–`eq:23` (lines 357–369): `InBeamOperatorDomain`, `beamOperatorDomain`, `beamOperator`.
* `eq:25`–`eq:27` (lines 396–431): `beamOperator_inner_self_eq`, `isDissipative_beamOperator`.
* `eq:28`–`eq:38` (lines 436–655): `resolventLambda3`, `resolventLambda4`, `resolventBilin`,
  `isCoercive_resolventBilin`, `resolventRHS`, `surjective_id_sub_beamOperator`,
  `isMDissipative_beamOperator` (Proposition 1 `\label{p1}`), and `dense_beamOperatorDomain`.

## Formalization Notes

* In `eq:22` (`a2.tex:361`) and Proposition 1 (`\label{p1}`, `a2.tex:391, 620`), claiming that the
  resolvent `(I - 𝔸) U = F` places `u ∈ Q_{σ,0}(0, 1)` (`σ u'' ∈ H^2(0, 1)`) for all `q` fails
  when `q > 0` under `(WD)` (and likewise `eq:31` prints `e^{-r}` for `e^{-τ}`). See
  `prop1_literal_surjectivity_disproof` and `prop1_literal_qsigma_disproof` in `ResolventDisproof`;
  the repaired domain uses `InQSigmaQZero q u` (`σ u'' ∈ H^1(0, 1)` and
  `(σ u'')' - q u' ∈ H^1(0, 1)`), on which `𝔸` is `m`-dissipative and densely defined.
-/

public section
noncomputable section
namespace Papers.arxiv_2512_18179

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Topology

local instance instFactOneLeTwoSS : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance instIsFiniteMeasureIoo01SS :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩

private lemma beamH2Zero_valueL_injective {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} :
    Function.Injective (DegenerateH2Clamped.valueL : BeamH2Zero hσ → _) := fun _ _ h ↦ by
  apply DegenerateH2Clamped.ext
  apply DegenerateH2.valueL_injective
  simpa only [DegenerateH2Clamped.valueL_eq] using h

private lemma w1h1_value_zero_ss : TauCeti.W1p.value (0 : W1H1) = 0 := by
  rw [← TauCeti.W1p.valueL_apply, map_zero]

private lemma w1h1_gradient_zero_ss : TauCeti.W1p.gradient (0 : W1H1) = 0 := by
  rw [← TauCeti.W1p.gradientL_apply, map_zero]

private lemma w1h1_value_add_ss (x y : W1H1) :
    TauCeti.W1p.value (x + y) = TauCeti.W1p.value x + TauCeti.W1p.value y := by
  rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]

private lemma w1h1_gradient_add_ss (x y : W1H1) :
    TauCeti.W1p.gradient (x + y) = TauCeti.W1p.gradient x + TauCeti.W1p.gradient y := by
  rw [← TauCeti.W1p.gradientL_apply, map_add, TauCeti.W1p.gradientL_apply,
    TauCeti.W1p.gradientL_apply]

private lemma w1h1_value_smul_ss (c : ℝ) (x : W1H1) :
    TauCeti.W1p.value (c • x) = c • TauCeti.W1p.value x := by
  rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]

private lemma w1h1_gradient_smul_ss (c : ℝ) (x : W1H1) :
    TauCeti.W1p.gradient (c • x) = c • TauCeti.W1p.gradient x := by
  rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]

/-! ### 1. Operator Domain `beamOperatorDomain` and Operator `beamOperator` (`eq:22`–`eq:23`) -/

section OperatorDef

variable {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) (q : W1Inf) {q₀ q₁ q₂ : ℝ}
  (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_r κ_v κ_b κ_a κ_d γ τ : ℝ)
  (hκb : 0 ≤ κ_b) (hκr : 0 ≤ κ_r) (hγ : 0 < γ) (hτ : 0 < τ)

/-- Domain membership predicate for the repaired delayed Euler–Bernoulli beam semigroup generator
`𝔸` (`eq:22` repaired with `InQSigmaQZero q U.u`). -/
def InBeamOperatorDomain
    (U : BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ) : Prop :=
  ∃ (hu : InQSigmaQZero q U.u) (v₀ : BeamH2Zero hσ) (w₀ : W1H1),
    v₀.valueL = U.v ∧
    TauCeti.W1p.value w₀ = U.w ∧
    wRep0 w₀ = v₀.evalOneL ∧
    -wRep1 hu.moment = κ_r * U.u.derivOneL + κ_a * v₀.derivOneL ∧
    wRep1 hu.flux = κ_v * v₀.evalOneL + κ_d * wRep1 w₀ + κ_b * U.u.evalOneL

/-- Domain submodule `D(𝔸)` inside `BeamEnergySpace` (`eq:22`). -/
def beamOperatorDomain :
    Submodule ℝ (BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ) where
  carrier := {U | InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U}
  zero_mem' := by
    have hu0 : InQSigmaQZero q (0 : BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ).u := by
      rw [BeamEnergySpace.u_zero, ← mem_qSigmaQZeroSubmodule_iff]
      exact (qSigmaQZeroSubmodule hσ q).zero_mem
    have hu0' : InQSigmaQZero q (0 : BeamH2Zero hσ) := by
      rw [← mem_qSigmaQZeroSubmodule_iff]
      exact (qSigmaQZeroSubmodule hσ q).zero_mem
    refine ⟨hu0, 0, 0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [map_zero, BeamEnergySpace.v_zero]
    · rw [w1h1_value_zero_ss, BeamEnergySpace.w_zero]
    · simp
    · have hmom : hu0.moment = hu0'.moment :=
        InQSigmaQZero.moment_eq (by rw [hu0.value_moment, BeamEnergySpace.u_zero])
      rw [hmom, InQSigmaQZero.moment_zero]
      simp [BeamEnergySpace.u_zero]
    · have hmom : hu0.moment = hu0'.moment :=
        InQSigmaQZero.moment_eq (by rw [hu0.value_moment, BeamEnergySpace.u_zero])
      have hflx : hu0.flux = hu0'.flux :=
        InQSigmaQZero.flux_eq (by rw [hu0.value_flux, hmom, BeamEnergySpace.u_zero])
      rw [hflx, InQSigmaQZero.flux_zero]
      simp [BeamEnergySpace.u_zero]
  add_mem' := by
    rintro U₁ U₂ ⟨hu₁, v₁, w₁, hv₁, hw₁, htr₁, hm₁, hf₁⟩
      ⟨hu₂, v₂, w₂, hv₂, hw₂, htr₂, hm₂, hf₂⟩
    have hu₁₂ : InQSigmaQZero q (U₁ + U₂).u := by
      rw [BeamEnergySpace.u_add, ← mem_qSigmaQZeroSubmodule_iff]
      exact (qSigmaQZeroSubmodule hσ q).add_mem
        ((mem_qSigmaQZeroSubmodule_iff _).mpr hu₁)
        ((mem_qSigmaQZeroSubmodule_iff _).mpr hu₂)
    have hu₁₂' : InQSigmaQZero q (U₁.u + U₂.u) := by
      simpa only [BeamEnergySpace.u_add] using hu₁₂
    refine ⟨hu₁₂, v₁ + v₂, w₁ + w₂, ?_, ?_, ?_, ?_, ?_⟩
    · rw [map_add, hv₁, hv₂, BeamEnergySpace.v_add]
    · rw [w1h1_value_add_ss, hw₁, hw₂, BeamEnergySpace.w_add]
    · simp only [wRep0_add, map_add, htr₁, htr₂]
    · have hmom : hu₁₂.moment = hu₁₂'.moment :=
        InQSigmaQZero.moment_eq (by rw [hu₁₂.value_moment, BeamEnergySpace.u_add])
      rw [hmom, InQSigmaQZero.moment_add hu₁ hu₂ hu₁₂', wRep1_add, neg_add, hm₁, hm₂,
        BeamEnergySpace.u_add, map_add, map_add]
      ring
    · have hmom : hu₁₂.moment = hu₁₂'.moment :=
        InQSigmaQZero.moment_eq (by rw [hu₁₂.value_moment, BeamEnergySpace.u_add])
      have hflx : hu₁₂.flux = hu₁₂'.flux :=
        InQSigmaQZero.flux_eq (by rw [hu₁₂.value_flux, hmom, BeamEnergySpace.u_add])
      rw [hflx, InQSigmaQZero.flux_add hu₁ hu₂ hu₁₂', wRep1_add, hf₁, hf₂, map_add, wRep1_add,
        BeamEnergySpace.u_add, map_add]
      ring
  smul_mem' := by
    rintro c U ⟨hu, v₀, w₀, hv, hw, htr, hm, hf⟩
    have huc : InQSigmaQZero q (c • U).u := by
      rw [BeamEnergySpace.u_smul, ← mem_qSigmaQZeroSubmodule_iff]
      exact (qSigmaQZeroSubmodule hσ q).smul_mem c ((mem_qSigmaQZeroSubmodule_iff _).mpr hu)
    have huc' : InQSigmaQZero q (c • U.u) := by
      simpa only [BeamEnergySpace.u_smul] using huc
    refine ⟨huc, c • v₀, c • w₀, ?_, ?_, ?_, ?_, ?_⟩
    · rw [map_smul, hv, BeamEnergySpace.v_smul]
    · rw [w1h1_value_smul_ss, hw, BeamEnergySpace.w_smul]
    · simp only [wRep0_smul, map_smul, smul_eq_mul, htr]
    · have hmom : huc.moment = huc'.moment :=
        InQSigmaQZero.moment_eq (by rw [huc.value_moment, BeamEnergySpace.u_smul])
      rw [hmom, InQSigmaQZero.moment_smul c hu huc', wRep1_smul, neg_mul_eq_mul_neg, hm,
        BeamEnergySpace.u_smul, map_smul, smul_eq_mul, map_smul, smul_eq_mul]
      ring
    · have hmom : huc.moment = huc'.moment :=
        InQSigmaQZero.moment_eq (by rw [huc.value_moment, BeamEnergySpace.u_smul])
      have hflx : huc.flux = huc'.flux :=
        InQSigmaQZero.flux_eq (by rw [huc.value_flux, hmom, BeamEnergySpace.u_smul])
      rw [hflx, InQSigmaQZero.flux_smul c hu huc', wRep1_smul, hf, map_smul, smul_eq_mul,
        wRep1_smul, BeamEnergySpace.u_smul, map_smul, smul_eq_mul]
      ring

end OperatorDef

section OperatorAPI

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ} {q : W1Inf} {q₀ q₁ q₂ : ℝ}
  {hq : IsAdmissibleAxialForce q q₀ q₁ q₂} {κ_r κ_v κ_b κ_a κ_d γ τ : ℝ}
  {hκb : 0 ≤ κ_b} {hκr : 0 ≤ κ_r} {hγ : 0 < γ} {hτ : 0 < τ}

local notation "ℋ" => BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ
local notation "𝒟" => beamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ

@[simp] theorem mem_beamOperatorDomain_iff (U : ℋ) :
    U ∈ 𝒟 ↔ InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U := by rfl

/-- Construct `InBeamOperatorDomain` from explicit `Q_{σ,q,0}`, `H_{σ,0}^2`, and `H^1` witnesses
and the three boundary feedback laws. -/
theorem InBeamOperatorDomain.intro {U : ℋ} (hu : InQSigmaQZero q U.u) (v₀ : BeamH2Zero hσ)
    (w₀ : W1H1) (hv : v₀.valueL = U.v) (hw : TauCeti.W1p.value w₀ = U.w)
    (htr : wRep0 w₀ = v₀.evalOneL)
    (hm : -wRep1 hu.moment = κ_r * U.u.derivOneL + κ_a * v₀.derivOneL)
    (hf : wRep1 hu.flux = κ_v * v₀.evalOneL + κ_d * wRep1 w₀ + κ_b * U.u.evalOneL) :
    InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U :=
  ⟨hu, v₀, w₀, hv, hw, htr, hm, hf⟩

/-- Extract `InQSigmaQZero q (U : ℋ).u` from domain membership `U ∈ 𝒟`. -/
theorem InBeamOperatorDomain.inQSigmaQZero {U : ℋ}
    (hU : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U) :
    InQSigmaQZero q U.u := hU.choose

/-- Extract the regular velocity component `v₀ ∈ H_{σ,0}^2(0, 1)` from `U ∈ 𝒟`. -/
def InBeamOperatorDomain.velocityH2 {U : ℋ}
    (hU : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U) :
    BeamH2Zero hσ := hU.choose_spec.choose

/-- Extract the regular delay transport state `w₀ ∈ H^1(0, 1)` from `U ∈ 𝒟`. -/
def InBeamOperatorDomain.delayH1 {U : ℋ}
    (hU : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U) :
    W1H1 := hU.choose_spec.choose_spec.choose

@[simp] theorem InBeamOperatorDomain.value_velocityH2 {U : ℋ}
    (hU : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U) :
    hU.velocityH2.valueL = U.v :=
  hU.choose_spec.choose_spec.choose_spec.1

@[simp] theorem InBeamOperatorDomain.value_delayH1 {U : ℋ}
    (hU : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U) :
    TauCeti.W1p.value hU.delayH1 = U.w :=
  hU.choose_spec.choose_spec.choose_spec.2.1

theorem InBeamOperatorDomain.delay_trace_zero {U : ℋ}
    (hU : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U) :
    wRep0 hU.delayH1 = hU.velocityH2.evalOneL :=
  hU.choose_spec.choose_spec.choose_spec.2.2.1

theorem InBeamOperatorDomain.moment_trace_one {U : ℋ}
    (hU : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U) :
    -wRep1 hU.inQSigmaQZero.moment =
      κ_r * U.u.derivOneL + κ_a * hU.velocityH2.derivOneL :=
  hU.choose_spec.choose_spec.choose_spec.2.2.2.1

theorem InBeamOperatorDomain.flux_trace_one {U : ℋ}
    (hU : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U) :
    wRep1 hU.inQSigmaQZero.flux =
      κ_v * hU.velocityH2.evalOneL + κ_d * wRep1 hU.delayH1 + κ_b * U.u.evalOneL :=
  hU.choose_spec.choose_spec.choose_spec.2.2.2.2

theorem InBeamOperatorDomain.velocityH2_eq {U : ℋ}
    (hU : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U)
    {v₀ : BeamH2Zero hσ} (hv : v₀.valueL = U.v) :
    hU.velocityH2 = v₀ :=
  beamH2Zero_valueL_injective (hU.value_velocityH2.trans hv.symm)

theorem InBeamOperatorDomain.delayH1_eq {U : ℋ}
    (hU : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U)
    {w₀ : W1H1} (hw : TauCeti.W1p.value w₀ = U.w) :
    hU.delayH1 = w₀ :=
  TauCeti.W1p.ext_value (hU.value_delayH1.trans hw.symm)

private lemma velocityH2_add {U₁ U₂ : ℋ}
    (hU₁ : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U₁)
    (hU₂ : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U₂)
    (hU₁₂ : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ (U₁ + U₂)) :
    hU₁₂.velocityH2 = hU₁.velocityH2 + hU₂.velocityH2 :=
  hU₁₂.velocityH2_eq (by rw [map_add, hU₁.value_velocityH2, hU₂.value_velocityH2,
    BeamEnergySpace.v_add])

private lemma delayH1_add {U₁ U₂ : ℋ}
    (hU₁ : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U₁)
    (hU₂ : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U₂)
    (hU₁₂ : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ (U₁ + U₂)) :
    hU₁₂.delayH1 = hU₁.delayH1 + hU₂.delayH1 :=
  hU₁₂.delayH1_eq (by rw [w1h1_value_add_ss, hU₁.value_delayH1, hU₂.value_delayH1,
    BeamEnergySpace.w_add])

private lemma velocityH2_smul (c : ℝ) {U : ℋ}
    (hU : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U)
    (hUc : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ (c • U)) :
    hUc.velocityH2 = c • hU.velocityH2 :=
  hUc.velocityH2_eq (by rw [map_smul, hU.value_velocityH2, BeamEnergySpace.v_smul])

private lemma delayH1_smul (c : ℝ) {U : ℋ}
    (hU : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U)
    (hUc : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ (c • U)) :
    hUc.delayH1 = c • hU.delayH1 :=
  hUc.delayH1_eq (by rw [w1h1_value_smul_ss, hU.value_delayH1, BeamEnergySpace.w_smul])

section Generator

variable (hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ)

/-- Partially defined unbounded semigroup generator `𝔸 : ℋ →ₗ.[ℝ] ℋ` (`eq:22`–`eq:23`) acting
by `𝔸 (u, v, w) = (v, (q u')' - (σ u'')'', -τ⁻¹ w')` on `beamOperatorDomain`. -/
def beamOperator :
    BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ →ₗ.[ℝ]
      BeamEnergySpace hσ q hq κ_b κ_r γ τ hκb hκr hγ hτ where
  domain := 𝒟
  toFun :=
    { toFun := fun U ↦
        ⟨U.2.velocityH2, -TauCeti.W1p.gradient U.2.inQSigmaQZero.flux,
          -(τ⁻¹) • TauCeti.W1p.gradient U.2.delayH1⟩
      map_add' := fun U₁ U₂ ↦ by
        apply BeamEnergySpace.ext
        · exact velocityH2_add U₁.2 U₂.2 (Submodule.add_mem 𝒟 U₁.2 U₂.2)
        · rw [BeamEnergySpace.v_add]
          dsimp only
          rw [InQSigmaQZero.flux_add U₁.2.inQSigmaQZero U₂.2.inQSigmaQZero
            (Submodule.add_mem 𝒟 U₁.2 U₂.2).inQSigmaQZero, w1h1_gradient_add_ss, neg_add]
        · rw [BeamEnergySpace.w_add]
          dsimp only
          rw [delayH1_add U₁.2 U₂.2 (Submodule.add_mem 𝒟 U₁.2 U₂.2), w1h1_gradient_add_ss,
            smul_add]
      map_smul' := fun c U ↦ by
        apply BeamEnergySpace.ext
        · exact velocityH2_smul c U.2 (Submodule.smul_mem 𝒟 c U.2)
        · rw [BeamEnergySpace.v_smul]
          dsimp only
          rw [RingHom.id_apply,
            InQSigmaQZero.flux_smul c U.2.inQSigmaQZero
              (Submodule.smul_mem 𝒟 c U.2).inQSigmaQZero,
            w1h1_gradient_smul_ss, smul_neg]
        · rw [BeamEnergySpace.w_smul]
          dsimp only
          rw [RingHom.id_apply, delayH1_smul c U.2 (Submodule.smul_mem 𝒟 c U.2),
            w1h1_gradient_smul_ss, smul_comm] }

end Generator

@[simp] theorem beamOperator_domain_eq :
    (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ).domain = 𝒟 := by rfl

theorem mem_beamOperator_domain_iff (U : ℋ) :
    U ∈ (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ).domain ↔
      InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U := by rfl

@[simp] theorem beamOperator_apply_u
    (U : (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ).domain) :
    (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U).u =
      ((mem_beamOperator_domain_iff (U : ℋ)).mp U.2).velocityH2 := by rfl

@[simp] theorem beamOperator_apply_v
    (U : (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ).domain) :
    (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U).v =
      -TauCeti.W1p.gradient
        ((mem_beamOperator_domain_iff (U : ℋ)).mp U.2).inQSigmaQZero.flux := by rfl

@[simp] theorem beamOperator_apply_w
    (U : (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ).domain) :
    (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U).w =
      -(τ⁻¹) • TauCeti.W1p.gradient
        ((mem_beamOperator_domain_iff (U : ℋ)).mp U.2).delayH1 := by rfl

/-! ### 2. Dissipativity Identity (`eq:26`–`eq:27`) -/

/-- Exact Hilbert inner-product dissipation identity for `beamOperator` (`eq:26`):
`⟪𝔸 U, U⟫_ℝ = -(κ_v - γ / 2) w(0)² - (γ / 2) w(1)² - κ_d w(0) w(1) - κ_a v'(1)²`. -/
theorem beamOperator_inner_self_eq
    (U : (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ).domain) :
    ⟪beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U, (U : ℋ)⟫_ℝ =
      -(κ_v - γ / 2) *
          (wRep0 ((mem_beamOperator_domain_iff (U : ℋ)).mp U.2).delayH1) ^ 2 -
        (γ / 2) * (wRep1 ((mem_beamOperator_domain_iff (U : ℋ)).mp U.2).delayH1) ^ 2 -
        κ_d * wRep0 ((mem_beamOperator_domain_iff (U : ℋ)).mp U.2).delayH1 *
          wRep1 ((mem_beamOperator_domain_iff (U : ℋ)).mp U.2).delayH1 -
        κ_a * (((mem_beamOperator_domain_iff (U : ℋ)).mp U.2).velocityH2.derivOneL) ^ 2 := by
  let hU := (mem_beamOperator_domain_iff (U : ℋ)).mp U.2
  let hu := hU.inQSigmaQZero
  let v₀ := hU.velocityH2
  let w₀ := hU.delayH1
  rw [BeamEnergySpace.inner_eq, beamOperator_apply_u, beamOperator_apply_v, beamOperator_apply_w]
  have hv_int :
      ∫ x in Ioo (0 : ℝ) 1,
          (-TauCeti.W1p.gradient hu.flux) x * (U : ℋ).v x =
        -∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient hu.flux x * v₀.valueL x := by
    rw [← MeasureTheory.integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient hu.flux)] with x hx
    rw [hx, Pi.neg_apply, neg_mul, hU.value_velocityH2]
  have hw_int :
      ∫ s in Ioo (0 : ℝ) 1, (-(τ⁻¹) • TauCeti.W1p.gradient w₀) s * (U : ℋ).w s =
        -(τ⁻¹) * ∫ s in Ioo (0 : ℝ) 1,
          TauCeti.W1p.value w₀ s * TauCeti.W1p.gradient w₀ s := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (-(τ⁻¹)) (TauCeti.W1p.gradient w₀)] with s hs
    rw [hs, Pi.smul_apply, smul_eq_mul, hU.value_delayH1]; ring
  have hibp_u := hu.integral_gradient_flux_mul_valueL v₀
  have hibp_w := integral_transport_mul_gradient w₀
  have htr : wRep0 w₀ = v₀.evalOneL := hU.delay_trace_zero
  have hm1 : -wRep1 hu.moment = κ_r * (U : ℋ).u.derivOneL + κ_a * v₀.derivOneL :=
    hU.moment_trace_one
  have hm1' : wRep1 hu.moment = -(κ_r * (U : ℋ).u.derivOneL + κ_a * v₀.derivOneL) := by
    linarith [hm1]
  have hf1 : wRep1 hu.flux = κ_v * v₀.evalOneL + κ_d * wRep1 w₀ + κ_b * (U : ℋ).u.evalOneL :=
    hU.flux_trace_one
  have hcomm1 :
      ∫ x in Ioo (0 : ℝ) 1,
          qRep q (projIcc 0 1 zero_le_one x) * (v₀.derivL x * (U : ℋ).u.derivL x) =
        ∫ x in Ioo (0 : ℝ) 1,
          qRep q (projIcc 0 1 zero_le_one x) * (U : ℋ).u.derivL x * v₀.derivL x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hcomm2 :
      ∫ x in Ioo (0 : ℝ) 1, v₀.weightedSecondDerivL x * (U : ℋ).u.weightedSecondDerivL x =
        ∫ x in Ioo (0 : ℝ) 1, (U : ℋ).u.weightedSecondDerivL x * v₀.weightedSecondDerivL x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have htau : γ * τ * (-(τ⁻¹) * (((wRep1 w₀) ^ 2 - (wRep0 w₀) ^ 2) / 2)) =
      -(γ / 2) * (wRep1 w₀) ^ 2 + (γ / 2) * (wRep0 w₀) ^ 2 := by
    have hne : τ ≠ 0 := hτ.ne'
    field_simp; ring
  rw [hv_int, hw_int, hibp_u, hibp_w, hcomm1, hcomm2, htau, hm1', hf1, htr]
  ring

/-- Dissipativity of `beamOperator` under `IsAdmissibleControlGains` (`eq:27`). -/
theorem isDissipative_beamOperator
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) :
    TauCeti.Semigroups.IsDissipative
      (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
  intro U
  rw [beamOperator_inner_self_eq]
  exact hg.boundary_dissipation_quadratic_nonpos _ _ _

/-! ### 3. Resolvent Variational Problem, `m`-Dissipativity, and Density (`eq:28`–`eq:38`) -/

section Resolvent

/-- Resolvent boundary linear functional coefficient `Λ₃(F)` (`eq:31` with `e^{-τ}` correcting the
print typo `e^{-r}`). -/
def resolventLambda3 (κ_v κ_d : ℝ) (F : ℋ) : ℝ :=
  (κ_v + κ_d * Real.exp (-τ)) * F.u.evalOneL -
    κ_d * τ * ∫ r in Ioo (0 : ℝ) 1, Real.exp ((r - 1) * τ) * F.w r

/-- Definitional formula for `resolventLambda3`. -/
theorem resolventLambda3_def (κ_v κ_d : ℝ) :
    resolventLambda3 (hσ := hσ) (q := q) (hq := hq) (κ_b := κ_b) (κ_r := κ_r)
        (γ := γ) (τ := τ) (hκb := hκb) (hκr := hκr) (hγ := hγ) (hτ := hτ) κ_v κ_d =
      fun F ↦ (κ_v + κ_d * Real.exp (-τ)) * F.u.evalOneL -
        κ_d * τ * ∫ r in Ioo (0 : ℝ) 1, Real.exp ((r - 1) * τ) * F.w r := by rfl

/-- Evaluation formula for `resolventLambda3`. -/
@[simp, grind =] theorem resolventLambda3_apply (κ_v κ_d : ℝ) (F : ℋ) :
    resolventLambda3 κ_v κ_d F =
      (κ_v + κ_d * Real.exp (-τ)) * F.u.evalOneL -
        κ_d * τ * ∫ r in Ioo (0 : ℝ) 1, Real.exp ((r - 1) * τ) * F.w r := by rfl

/-- Resolvent boundary linear functional coefficient `Λ₄(F) = κ_a f'(1)` (`eq:31`). -/
def resolventLambda4 (κ_a : ℝ) (F : ℋ) : ℝ := κ_a * F.u.derivOneL

/-- Definitional formula for `resolventLambda4`. -/
theorem resolventLambda4_def (κ_a : ℝ) :
    resolventLambda4 (hσ := hσ) (q := q) (hq := hq) (κ_b := κ_b) (κ_r := κ_r)
        (γ := γ) (τ := τ) (hκb := hκb) (hκr := hκr) (hγ := hγ) (hτ := hτ) κ_a =
      fun F ↦ κ_a * F.u.derivOneL := by rfl

/-- Evaluation formula for `resolventLambda4`. -/
@[simp, grind =] theorem resolventLambda4_apply (κ_a : ℝ) (F : ℋ) :
    resolventLambda4 κ_a F = κ_a * F.u.derivOneL := by rfl

/-- Continuous coercive resolvent bilinear form `𝔹₁` on `BeamH2Zero hσ` (`eq:34`). -/
def resolventBilin (q : W1Inf) {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_r κ_v κ_b κ_a κ_d τ : ℝ) :
    BeamH2Zero hσ →L[ℝ] BeamH2Zero hσ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun φ ↦
            ⟪u.weightedSecondDerivL, φ.weightedSecondDerivL⟫_ℝ +
              ⟪mulSqrtAxialL q hq u.derivL, mulSqrtAxialL q hq φ.derivL⟫_ℝ +
              ⟪u.valueL, φ.valueL⟫_ℝ +
              resolventLambda1 κ_v κ_b κ_d τ * (u.evalOneL * φ.evalOneL) +
              resolventLambda2 κ_r κ_a * (u.derivOneL * φ.derivOneL)
          map_add' := fun φ₁ φ₂ ↦ by
            simp only [map_add, inner_add_right, mul_add]; ring
          map_smul' := fun c φ ↦ by
            simp only [map_smul, inner_smul_right, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext φ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          inner_add_left, add_mul]
        ring
      map_smul' := fun c u ↦ by
        ext φ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          inner_smul_left, conj_trivial, smul_eq_mul, RingHom.id_apply]
        ring }
    (‖(DegenerateH2Clamped.weightedSecondDerivL (hσ := hσ))‖ ^ 2 +
      ‖(mulSqrtAxialL q hq).comp (DegenerateH2Clamped.derivL (hσ := hσ))‖ ^ 2 +
      ‖(DegenerateH2Clamped.valueL (hσ := hσ))‖ ^ 2 +
      |resolventLambda1 κ_v κ_b κ_d τ| * ‖(DegenerateH2Clamped.evalOneL (hσ := hσ))‖ ^ 2 +
      |resolventLambda2 κ_r κ_a| * ‖(DegenerateH2Clamped.derivOneL (hσ := hσ))‖ ^ 2)
    fun u φ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : |⟪u.weightedSecondDerivL, φ.weightedSecondDerivL⟫_ℝ| ≤
          (‖(DegenerateH2Clamped.weightedSecondDerivL (hσ := hσ))‖ ^ 2) * ‖u‖ * ‖φ‖ := by
        calc
          |⟪u.weightedSecondDerivL, φ.weightedSecondDerivL⟫_ℝ|
            ≤ ‖u.weightedSecondDerivL‖ * ‖φ.weightedSecondDerivL‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖(DegenerateH2Clamped.weightedSecondDerivL (hσ := hσ))‖ * ‖u‖) *
                (‖(DegenerateH2Clamped.weightedSecondDerivL (hσ := hσ))‖ * ‖φ‖) :=
              mul_le_mul (ContinuousLinearMap.le_opNorm _ u)
                (ContinuousLinearMap.le_opNorm _ φ) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have h2 : |⟪mulSqrtAxialL q hq u.derivL, mulSqrtAxialL q hq φ.derivL⟫_ℝ| ≤
          (‖(mulSqrtAxialL q hq).comp (DegenerateH2Clamped.derivL (hσ := hσ))‖ ^ 2) *
            ‖u‖ * ‖φ‖ := by
        calc
          |⟪mulSqrtAxialL q hq u.derivL, mulSqrtAxialL q hq φ.derivL⟫_ℝ|
            ≤ ‖mulSqrtAxialL q hq u.derivL‖ * ‖mulSqrtAxialL q hq φ.derivL‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (‖(mulSqrtAxialL q hq).comp (DegenerateH2Clamped.derivL (hσ := hσ))‖ * ‖u‖) *
                (‖(mulSqrtAxialL q hq).comp (DegenerateH2Clamped.derivL (hσ := hσ))‖ * ‖φ‖) :=
              mul_le_mul (ContinuousLinearMap.le_opNorm
                ((mulSqrtAxialL q hq).comp DegenerateH2Clamped.derivL) u)
                (ContinuousLinearMap.le_opNorm
                ((mulSqrtAxialL q hq).comp DegenerateH2Clamped.derivL) φ)
                (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have h3 : |⟪u.valueL, φ.valueL⟫_ℝ| ≤
          (‖(DegenerateH2Clamped.valueL (hσ := hσ))‖ ^ 2) * ‖u‖ * ‖φ‖ := by
        calc
          |⟪u.valueL, φ.valueL⟫_ℝ|
            ≤ ‖u.valueL‖ * ‖φ.valueL‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖(DegenerateH2Clamped.valueL (hσ := hσ))‖ * ‖u‖) *
                (‖(DegenerateH2Clamped.valueL (hσ := hσ))‖ * ‖φ‖) :=
              mul_le_mul (ContinuousLinearMap.le_opNorm _ u)
                (ContinuousLinearMap.le_opNorm _ φ) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have h4 : |resolventLambda1 κ_v κ_b κ_d τ * (u.evalOneL * φ.evalOneL)| ≤
          (|resolventLambda1 κ_v κ_b κ_d τ| *
            ‖(DegenerateH2Clamped.evalOneL (hσ := hσ))‖ ^ 2) * ‖u‖ * ‖φ‖ := by
        rw [abs_mul, abs_mul]
        calc
          |resolventLambda1 κ_v κ_b κ_d τ| * (‖u.evalOneL‖ * ‖φ.evalOneL‖)
            ≤ |resolventLambda1 κ_v κ_b κ_d τ| *
                ((‖(DegenerateH2Clamped.evalOneL (hσ := hσ))‖ * ‖u‖) *
                  (‖(DegenerateH2Clamped.evalOneL (hσ := hσ))‖ * ‖φ‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (ContinuousLinearMap.le_opNorm _ u)
                  (ContinuousLinearMap.le_opNorm _ φ) (norm_nonneg _) (by positivity))
                (abs_nonneg _)
          _ = _ := by ring
      have h5 : |resolventLambda2 κ_r κ_a * (u.derivOneL * φ.derivOneL)| ≤
          (|resolventLambda2 κ_r κ_a| *
            ‖(DegenerateH2Clamped.derivOneL (hσ := hσ))‖ ^ 2) * ‖u‖ * ‖φ‖ := by
        rw [abs_mul, abs_mul]
        calc
          |resolventLambda2 κ_r κ_a| * (‖u.derivOneL‖ * ‖φ.derivOneL‖)
            ≤ |resolventLambda2 κ_r κ_a| *
                ((‖(DegenerateH2Clamped.derivOneL (hσ := hσ))‖ * ‖u‖) *
                  (‖(DegenerateH2Clamped.derivOneL (hσ := hσ))‖ * ‖φ‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (ContinuousLinearMap.le_opNorm _ u)
                  (ContinuousLinearMap.le_opNorm _ φ) (norm_nonneg _) (by positivity))
                (abs_nonneg _)
          _ = _ := by ring
      have hsum :
          |⟪u.weightedSecondDerivL, φ.weightedSecondDerivL⟫_ℝ +
              ⟪mulSqrtAxialL q hq u.derivL, mulSqrtAxialL q hq φ.derivL⟫_ℝ +
              ⟪u.valueL, φ.valueL⟫_ℝ +
              resolventLambda1 κ_v κ_b κ_d τ * (u.evalOneL * φ.evalOneL) +
              resolventLambda2 κ_r κ_a * (u.derivOneL * φ.derivOneL)| ≤
            |⟪u.weightedSecondDerivL, φ.weightedSecondDerivL⟫_ℝ| +
              |⟪mulSqrtAxialL q hq u.derivL, mulSqrtAxialL q hq φ.derivL⟫_ℝ| +
              |⟪u.valueL, φ.valueL⟫_ℝ| +
              |resolventLambda1 κ_v κ_b κ_d τ * (u.evalOneL * φ.evalOneL)| +
              |resolventLambda2 κ_r κ_a * (u.derivOneL * φ.derivOneL)| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact abs_add_le _ _
      rw [Real.norm_eq_abs]
      linarith

/-- Explicit integral formula for `resolventBilin` matching `eq:34` verbatim. -/
theorem resolventBilin_apply (q : W1Inf) {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) (κ_r κ_v κ_b κ_a κ_d τ : ℝ)
    (u φ : BeamH2Zero hσ) :
    resolventBilin q hq κ_r κ_v κ_b κ_a κ_d τ u φ =
      (∫ x in Ioo (0 : ℝ) 1, u.weightedSecondDerivL x * φ.weightedSecondDerivL x) +
        (∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * (u.derivL x * φ.derivL x)) +
        (∫ x in Ioo (0 : ℝ) 1, u.valueL x * φ.valueL x) +
        resolventLambda1 κ_v κ_b κ_d τ * (u.evalOneL * φ.evalOneL) +
        resolventLambda2 κ_r κ_a * (u.derivOneL * φ.derivOneL) := by
  change ⟪u.weightedSecondDerivL, φ.weightedSecondDerivL⟫_ℝ +
      ⟪mulSqrtAxialL q hq u.derivL, mulSqrtAxialL q hq φ.derivL⟫_ℝ +
      ⟪u.valueL, φ.valueL⟫_ℝ + _ + _ = _
  rw [inner_mulSqrtAxialL q hq, L2.inner_def, L2.inner_def]
  have h1 : (∫ x in Ioo (0 : ℝ) 1, ⟪u.weightedSecondDerivL x, φ.weightedSecondDerivL x⟫_ℝ) =
      ∫ x in Ioo (0 : ℝ) 1, u.weightedSecondDerivL x * φ.weightedSecondDerivL x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  have h2 : (∫ x in Ioo (0 : ℝ) 1, ⟪u.valueL x, φ.valueL x⟫_ℝ) =
      ∫ x in Ioo (0 : ℝ) 1, u.valueL x * φ.valueL x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  rw [h1, h2]

/-- Coercivity of `resolventBilin` under `IsAdmissibleControlGains` (`min 1 q₀ > 0`). -/
theorem isCoercive_resolventBilin (q : W1Inf) {q₀ q₁ q₂ : ℝ}
    (hq : IsAdmissibleAxialForce q q₀ q₁ q₂) {κ_r κ_v κ_b κ_a κ_d τ γ : ℝ}
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) :
    IsCoercive (resolventBilin (hσ := hσ) q hq κ_r κ_v κ_b κ_a κ_d τ) := by
  refine ⟨min 1 q₀, lt_min one_pos hq.q₀_pos, fun u ↦ ?_⟩
  change min 1 q₀ * ‖u‖ * ‖u‖ ≤
    ⟪u.weightedSecondDerivL, u.weightedSecondDerivL⟫_ℝ +
      ⟪mulSqrtAxialL q hq u.derivL, mulSqrtAxialL q hq u.derivL⟫_ℝ +
      ⟪u.valueL, u.valueL⟫_ℝ +
      resolventLambda1 κ_v κ_b κ_d τ * (u.evalOneL * u.evalOneL) +
      resolventLambda2 κ_r κ_a * (u.derivOneL * u.derivOneL)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    mul_assoc, ← sq, DegenerateH2Clamped.norm_sq_eq]
  have h1 : min 1 q₀ * ‖u.weightedSecondDerivL‖ ^ 2 ≤ ‖u.weightedSecondDerivL‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)
  have h2 : min 1 q₀ * ‖u.derivL‖ ^ 2 ≤ ‖mulSqrtAxialL q hq u.derivL‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (mul_norm_sq_le_norm_mulSqrtAxialL_sq q hq u.derivL)
  have h3 : min 1 q₀ * ‖u.valueL‖ ^ 2 ≤ ‖u.valueL‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)
  have h4 : 0 ≤ resolventLambda1 κ_v κ_b κ_d τ * (u.evalOneL * u.evalOneL) :=
    mul_nonneg hg.resolventLambda1_pos.le (mul_self_nonneg _)
  have h5 : 0 ≤ resolventLambda2 κ_r κ_a * (u.derivOneL * u.derivOneL) :=
    mul_nonneg hg.resolventLambda2_pos.le (mul_self_nonneg _)
  linarith

/-- Continuous resolvent right-hand side functional `𝕃₁` on `BeamH2Zero hσ` (`eq:33`). -/
def resolventRHS (κ_v κ_a κ_d : ℝ) (F : ℋ) : StrongDual ℝ (BeamH2Zero hσ) :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        ⟪F.u.valueL + F.v, φ.valueL⟫_ℝ +
          resolventLambda3 κ_v κ_d F * φ.evalOneL +
          resolventLambda4 κ_a F * φ.derivOneL
      map_add' := fun φ₁ φ₂ ↦ by
        simp only [map_add, inner_add_right, mul_add]; ring
      map_smul' := fun c φ ↦ by
        simp only [map_smul, inner_smul_right, smul_eq_mul, RingHom.id_apply]; ring }
    (‖F.u.valueL + F.v‖ * ‖(DegenerateH2Clamped.valueL (hσ := hσ))‖ +
      |resolventLambda3 κ_v κ_d F| * ‖(DegenerateH2Clamped.evalOneL (hσ := hσ))‖ +
      |resolventLambda4 κ_a F| * ‖(DegenerateH2Clamped.derivOneL (hσ := hσ))‖)
    fun φ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : |⟪F.u.valueL + F.v, φ.valueL⟫_ℝ| ≤
          ‖F.u.valueL + F.v‖ * ‖(DegenerateH2Clamped.valueL (hσ := hσ))‖ * ‖φ‖ := by
        calc
          |⟪F.u.valueL + F.v, φ.valueL⟫_ℝ|
            ≤ ‖F.u.valueL + F.v‖ * ‖φ.valueL‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖F.u.valueL + F.v‖ * (‖(DegenerateH2Clamped.valueL (hσ := hσ))‖ * ‖φ‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ φ) (norm_nonneg _)
          _ = _ := by ring
      have h2 : |resolventLambda3 κ_v κ_d F * φ.evalOneL| ≤
          |resolventLambda3 κ_v κ_d F| *
            ‖(DegenerateH2Clamped.evalOneL (hσ := hσ))‖ * ‖φ‖ := by
        rw [abs_mul]
        calc
          |resolventLambda3 κ_v κ_d F| * ‖φ.evalOneL‖
            ≤ |resolventLambda3 κ_v κ_d F| *
                (‖(DegenerateH2Clamped.evalOneL (hσ := hσ))‖ * ‖φ‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ φ) (abs_nonneg _)
          _ = _ := by ring
      have h3 : |resolventLambda4 κ_a F * φ.derivOneL| ≤
          |resolventLambda4 κ_a F| *
            ‖(DegenerateH2Clamped.derivOneL (hσ := hσ))‖ * ‖φ‖ := by
        rw [abs_mul]
        calc
          |resolventLambda4 κ_a F| * ‖φ.derivOneL‖
            ≤ |resolventLambda4 κ_a F| *
                (‖(DegenerateH2Clamped.derivOneL (hσ := hσ))‖ * ‖φ‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ φ) (abs_nonneg _)
          _ = _ := by ring
      have hsum :
          |⟪F.u.valueL + F.v, φ.valueL⟫_ℝ + resolventLambda3 κ_v κ_d F * φ.evalOneL +
              resolventLambda4 κ_a F * φ.derivOneL| ≤
            |⟪F.u.valueL + F.v, φ.valueL⟫_ℝ| + |resolventLambda3 κ_v κ_d F * φ.evalOneL| +
              |resolventLambda4 κ_a F * φ.derivOneL| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      rw [Real.norm_eq_abs]
      linarith

/-- Explicit integral formula for `resolventRHS` matching `eq:33` verbatim. -/
theorem resolventRHS_apply (κ_v κ_a κ_d : ℝ) (F : ℋ) (φ : BeamH2Zero hσ) :
    resolventRHS κ_v κ_a κ_d F φ =
      (∫ x in Ioo (0 : ℝ) 1, (F.u.valueL + F.v) x * φ.valueL x) +
        resolventLambda3 κ_v κ_d F * φ.evalOneL +
        resolventLambda4 κ_a F * φ.derivOneL := by
  change ⟪F.u.valueL + F.v, φ.valueL⟫_ℝ + _ + _ = _
  rw [L2.inner_def]
  have h1 : (∫ x in Ioo (0 : ℝ) 1, ⟪(F.u.valueL + F.v) x, φ.valueL x⟫_ℝ) =
      ∫ x in Ioo (0 : ℝ) 1, (F.u.valueL + F.v) x * φ.valueL x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  rw [h1]

end Resolvent

/-- Every Lax–Milgram solution `u ∈ H_{σ,0}^2(0, 1)` of `eq:32` belongs to `Q_{σ,q,0}(0, 1)` and
solves `(I - 𝔸) U = F` in `beamOperatorDomain` (`eq:28`–`eq:38` repaired). -/
theorem surjective_id_sub_beamOperator
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) :
    Function.Surjective fun
        U : (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ).domain ↦
      (U : ℋ) - beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U := by
  intro F
  have hcoerc := isCoercive_resolventBilin (hσ := hσ) q hq hg
  let ℓ := resolventRHS κ_v κ_a κ_d F
  let u : BeamH2Zero hσ := hcoerc.solutionOfFunctional ℓ
  have hvar : ∀ φ : BeamH2Zero hσ,
      resolventBilin q hq κ_r κ_v κ_b κ_a κ_d τ u φ = ℓ φ :=
    hcoerc.apply_solutionOfFunctional_eq ℓ
  let rhs : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := F.u.valueL + F.v - u.valueL
  obtain ⟨S, hS⟩ := exists_w1h1_gradient_eq rhs
  obtain ⟨S₂, hS₂⟩ := exists_w1h1_gradient_eq (TauCeti.W1p.value S)
  obtain ⟨P, hP⟩ := exists_w1h1_gradient_eq (mulAxialL q u.derivL)
  have hdist : ∀ φ : 𝓓(⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ),
      ∫ x in Ioo (0 : ℝ) 1,
          (u.weightedCurvatureL - TauCeti.W1p.value P - TauCeti.W1p.value S₂) x *
            deriv (deriv (φ : ℝ → ℝ)) x = 0 := by
    intro φ
    let φ₀ := DegenerateH2Clamped.ofTestFunction hσ φ
    have hv := hvar φ₀
    rw [resolventBilin_apply, resolventRHS_apply] at hv
    simp only [φ₀, DegenerateH2Clamped.evalOneL_ofTestFunction,
      DegenerateH2Clamped.derivOneL_ofTestFunction, mul_zero, add_zero] at hv
    have hi_curv :
        ∫ x in Ioo (0 : ℝ) 1, u.weightedSecondDerivL x * φ₀.weightedSecondDerivL x =
          ∫ x in Ioo (0 : ℝ) 1, u.weightedCurvatureL x * deriv (deriv (φ : ℝ → ℝ)) x := by
      refine integral_congr_ae ?_
      filter_upwards [DegenerateH2Clamped.weightedSecondDerivL_ofTestFunction_ae hσ φ,
        DegenerateH2.weightedCurvatureL_ae_eq u.toDegenerateH2L] with x hx1 hx2
      rw [DegenerateH2Clamped.weightedCurvatureL_eq u, hx2,
        ← DegenerateH2Clamped.weightedSecondDerivL_eq u, hx1]
      ring
    have hi_q :
        ∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * (u.derivL x * φ₀.derivL x) =
          -∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value P x * deriv (deriv (φ : ℝ → ℝ)) x := by
      rw [integral_w1h1_value_mul_deriv_deriv_testFunction P φ, neg_neg, hP]
      refine integral_congr_ae ?_
      filter_upwards [DegenerateH2Clamped.derivL_ofTestFunction_ae hσ φ,
        coeFn_mulAxialL q u.derivL] with x hφ hq'
      rw [hφ, hq']; ring
    have hi_u :
        ∫ x in Ioo (0 : ℝ) 1, u.valueL x * φ₀.valueL x =
          ∫ x in Ioo (0 : ℝ) 1, u.valueL x * (φ : ℝ → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [DegenerateH2Clamped.valueL_ofTestFunction_ae hσ φ] with x hx; rw [hx]
    have hi_f :
        ∫ x in Ioo (0 : ℝ) 1, (F.u.valueL + F.v) x * φ₀.valueL x =
          ∫ x in Ioo (0 : ℝ) 1, (F.u.valueL + F.v) x * (φ : ℝ → ℝ) x := by
      refine integral_congr_ae ?_
      filter_upwards [DegenerateH2Clamped.valueL_ofTestFunction_ae hσ φ] with x hx; rw [hx]
    have hi_rhs :
        ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value S₂ x * deriv (deriv (φ : ℝ → ℝ)) x =
          ∫ x in Ioo (0 : ℝ) 1, rhs x * (φ : ℝ → ℝ) x := by
      have h1 := integral_w1h1_value_mul_deriv_deriv_testFunction S₂ φ
      have h2 := integral_w1h1_gradient_mul_testFunction S φ
      rw [hS₂] at h1
      rw [hS] at h2
      linarith
    have hsplit :
        ∫ x in Ioo (0 : ℝ) 1, rhs x * (φ : ℝ → ℝ) x =
          (∫ x in Ioo (0 : ℝ) 1, (F.u.valueL + F.v) x * (φ : ℝ → ℝ) x) -
            ∫ x in Ioo (0 : ℝ) 1, u.valueL x * (φ : ℝ → ℝ) x := by
      have hi1 : IntegrableOn (fun x ↦ (F.u.valueL + F.v) x * (φ : ℝ → ℝ) x)
          (Ioo (0 : ℝ) 1) volume :=
        (Lp.memLp (F.u.valueL + F.v)).integrable_mul (TauCeti.memLp_testFunction 2 φ)
      have hi2 : IntegrableOn (fun x ↦ u.valueL x * (φ : ℝ → ℝ) x) (Ioo (0 : ℝ) 1) volume :=
        (Lp.memLp u.valueL).integrable_mul (TauCeti.memLp_testFunction 2 φ)
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (F.u.valueL + F.v) u.valueL] with x hx
      rw [show rhs = F.u.valueL + F.v - u.valueL from rfl, hx, Pi.sub_apply, sub_mul]
    have hd2_mem : MemLp (deriv (deriv (φ : ℝ → ℝ))) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hd2_cont : Continuous (deriv (deriv (φ : ℝ → ℝ))) :=
        ((contDiff_infty_iff_deriv.mp (φ.contDiff.deriv')).2).continuous
      exact ContinuousOn.memLp_restrict_of_subset_isCompact (Continuous.continuousOn hd2_cont)
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
    have hm1 : IntegrableOn (fun x ↦ u.weightedCurvatureL x * deriv (deriv (φ : ℝ → ℝ)) x)
        (Ioo (0 : ℝ) 1) volume := (Lp.memLp u.weightedCurvatureL).integrable_mul hd2_mem
    have hm2 : IntegrableOn (fun x ↦ TauCeti.W1p.value P x * deriv (deriv (φ : ℝ → ℝ)) x)
        (Ioo (0 : ℝ) 1) volume := (Lp.memLp (TauCeti.W1p.value P)).integrable_mul hd2_mem
    have hm3 : IntegrableOn (fun x ↦ TauCeti.W1p.value S₂ x * deriv (deriv (φ : ℝ → ℝ)) x)
        (Ioo (0 : ℝ) 1) volume := (Lp.memLp (TauCeti.W1p.value S₂)).integrable_mul hd2_mem
    have hm12 : IntegrableOn
        (fun x ↦ u.weightedCurvatureL x * deriv (deriv (φ : ℝ → ℝ)) x -
          TauCeti.W1p.value P x * deriv (deriv (φ : ℝ → ℝ)) x) (Ioo (0 : ℝ) 1) volume :=
      hm1.sub hm2
    have hcomb :
        ∫ x in Ioo (0 : ℝ) 1,
            (u.weightedCurvatureL - TauCeti.W1p.value P - TauCeti.W1p.value S₂) x *
              deriv (deriv (φ : ℝ → ℝ)) x =
          ((∫ x in Ioo (0 : ℝ) 1, u.weightedCurvatureL x * deriv (deriv (φ : ℝ → ℝ)) x) -
              ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value P x * deriv (deriv (φ : ℝ → ℝ)) x) -
            ∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.value S₂ x * deriv (deriv (φ : ℝ → ℝ)) x := by
      have hsub_ae :
          ∫ x in Ioo (0 : ℝ) 1,
              (u.weightedCurvatureL - TauCeti.W1p.value P - TauCeti.W1p.value S₂) x *
                deriv (deriv (φ : ℝ → ℝ)) x =
            ∫ x in Ioo (0 : ℝ) 1,
              (u.weightedCurvatureL x * deriv (deriv (φ : ℝ → ℝ)) x -
                  TauCeti.W1p.value P x * deriv (deriv (φ : ℝ → ℝ)) x) -
                TauCeti.W1p.value S₂ x * deriv (deriv (φ : ℝ → ℝ)) x := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (u.weightedCurvatureL - TauCeti.W1p.value P)
            (TauCeti.W1p.value S₂),
          Lp.coeFn_sub u.weightedCurvatureL (TauCeti.W1p.value P)] with x hx1 hx2
        rw [hx1, Pi.sub_apply, hx2, Pi.sub_apply]
        ring
      rw [hsub_ae, integral_sub hm12 hm3, integral_sub hm1 hm2]
    linarith [hv, hcomb, hi_curv, hi_q, hi_u, hi_f, hi_rhs, hsplit]
  have hloc : LocallyIntegrableOn
      ((u.weightedCurvatureL - TauCeti.W1p.value P - TauCeti.W1p.value S₂ :
        Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) : ℝ → ℝ) (Ioo (0 : ℝ) 1) :=
    MeasureTheory.Lp.locallyIntegrableOn _ one_le_two
  obtain ⟨c₀, c₁, haff⟩ := exists_ae_eq_affine_Ioo_of_integral_deriv_deriv_mul_eq_zero hloc hdist
  let M : W1H1 := P + S₂ + w1h1Affine c₀ c₁
  let flx : W1H1 := S + w1h1Affine c₁ 0
  have hM_val : TauCeti.W1p.value M = u.weightedCurvatureL := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (TauCeti.W1p.value P + TauCeti.W1p.value S₂)
        (TauCeti.W1p.value (w1h1Affine c₀ c₁)),
      Lp.coeFn_add (TauCeti.W1p.value P) (TauCeti.W1p.value S₂),
      value_w1h1Affine_ae c₀ c₁, haff,
      Lp.coeFn_sub (u.weightedCurvatureL - TauCeti.W1p.value P) (TauCeti.W1p.value S₂),
      Lp.coeFn_sub u.weightedCurvatureL (TauCeti.W1p.value P)] with x ha1 ha2 hw ha hd1 hd2
    rw [w1h1_value_add_ss, w1h1_value_add_ss, ha1, Pi.add_apply, ha2, Pi.add_apply, hw]
    rw [hd1, Pi.sub_apply, hd2, Pi.sub_apply] at ha
    linarith
  have hflx_val : TauCeti.W1p.value flx = TauCeti.W1p.gradient M - mulAxialL q u.derivL := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (TauCeti.W1p.value S) (TauCeti.W1p.value (w1h1Affine c₁ 0)),
      value_w1h1Affine_ae c₁ 0,
      Lp.coeFn_sub (TauCeti.W1p.gradient M) (mulAxialL q u.derivL),
      Lp.coeFn_add (TauCeti.W1p.gradient P + TauCeti.W1p.gradient S₂)
        (TauCeti.W1p.gradient (w1h1Affine c₀ c₁)),
      Lp.coeFn_add (TauCeti.W1p.gradient P) (TauCeti.W1p.gradient S₂),
      gradient_w1h1Affine_ae c₀ c₁] with x ha1 hw hs hg1 hg2 hgaff
    rw [w1h1_value_add_ss, ha1, Pi.add_apply, hw, hs, Pi.sub_apply,
      show M = P + S₂ + w1h1Affine c₀ c₁ from rfl, w1h1_gradient_add_ss, w1h1_gradient_add_ss,
      hg1, Pi.add_apply, hg2, Pi.add_apply, hgaff, hP, hS₂]
    ring
  have hu_mem : InQSigmaQZero q u := InQSigmaQZero.intro M flx hM_val hflx_val
  have hM_eq : hu_mem.moment = M := hu_mem.moment_eq hM_val
  have hflx_eq : hu_mem.flux = flx := hu_mem.flux_eq (by rw [hM_eq]; exact hflx_val)
  have hflx_grad : TauCeti.W1p.gradient hu_mem.flux = rhs := by
    have hzero : Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (0 : ℝ) = 0 :=
      Lp.ext ((Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (0 : ℝ)).trans
        (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))).symm)
    rw [hflx_eq, show flx = S + w1h1Affine c₁ 0 from rfl, w1h1_gradient_add_ss,
      gradient_w1h1Affine, hzero, add_zero]
    exact hS
  let v₀ : BeamH2Zero hσ := u - F.u
  let w₀ : W1H1 := transportResolvent hτ v₀.evalOneL F.w
  have hbc : ∀ φ : BeamH2Zero hσ,
      (wRep1 hu_mem.flux - (κ_v * v₀.evalOneL + κ_d * wRep1 w₀ + κ_b * u.evalOneL)) *
          φ.evalOneL +
        (-wRep1 hu_mem.moment - (κ_r * u.derivOneL + κ_a * v₀.derivOneL)) *
          φ.derivOneL = 0 := by
    intro φ
    have h1 := hvar φ
    rw [resolventBilin_apply, resolventRHS_apply] at h1
    have hibp := hu_mem.integral_gradient_flux_mul_valueL φ
    rw [hflx_grad] at hibp
    have hsplit_φ :
        ∫ x in Ioo (0 : ℝ) 1, rhs x * φ.valueL x =
          (∫ x in Ioo (0 : ℝ) 1, (F.u.valueL + F.v) x * φ.valueL x) -
            ∫ x in Ioo (0 : ℝ) 1, u.valueL x * φ.valueL x := by
      have hi1 : IntegrableOn (fun x ↦ (F.u.valueL + F.v) x * φ.valueL x)
          (Ioo (0 : ℝ) 1) volume :=
        (Lp.memLp (F.u.valueL + F.v)).integrable_mul (Lp.memLp φ.valueL)
      have hi2 : IntegrableOn (fun x ↦ u.valueL x * φ.valueL x) (Ioo (0 : ℝ) 1) volume :=
        (Lp.memLp u.valueL).integrable_mul (Lp.memLp φ.valueL)
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (F.u.valueL + F.v) u.valueL] with x hx
      rw [show rhs = F.u.valueL + F.v - u.valueL from rfl, hx, Pi.sub_apply, sub_mul]
    have hL1 : resolventLambda1 κ_v κ_b κ_d τ * u.evalOneL - resolventLambda3 κ_v κ_d F =
        κ_v * v₀.evalOneL + κ_d * wRep1 w₀ + κ_b * u.evalOneL := by
      rw [resolventLambda1_apply, resolventLambda3, wRep1_transportResolvent]
      have hv1 : v₀.evalOneL = u.evalOneL - F.u.evalOneL := by
        rw [show v₀ = u - F.u from rfl, map_sub]
      rw [hv1]; ring
    have hL2 : resolventLambda2 κ_r κ_a * u.derivOneL - resolventLambda4 κ_a F =
        κ_r * u.derivOneL + κ_a * v₀.derivOneL := by
      rw [resolventLambda2_apply, resolventLambda4]
      have hv2 : v₀.derivOneL = u.derivOneL - F.u.derivOneL := by
        rw [show v₀ = u - F.u from rfl, map_sub]
      rw [hv2]; ring
    have hL1' :
        resolventLambda1 κ_v κ_b κ_d τ * (u.evalOneL * φ.evalOneL) -
            resolventLambda3 κ_v κ_d F * φ.evalOneL =
          (κ_v * v₀.evalOneL + κ_d * wRep1 w₀ + κ_b * u.evalOneL) * φ.evalOneL := by
      rw [← mul_assoc, ← sub_mul, hL1]
    have hL2' :
        resolventLambda2 κ_r κ_a * (u.derivOneL * φ.derivOneL) -
            resolventLambda4 κ_a F * φ.derivOneL =
          (κ_r * u.derivOneL + κ_a * v₀.derivOneL) * φ.derivOneL := by
      rw [← mul_assoc, ← sub_mul, hL2]
    have hcomm :
        ∫ x in Ioo (0 : ℝ) 1, qRep q (projIcc 0 1 zero_le_one x) * u.derivL x * φ.derivL x =
          ∫ x in Ioo (0 : ℝ) 1,
            qRep q (projIcc 0 1 zero_le_one x) * (u.derivL x * φ.derivL x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_assoc _ _ _)
    rw [sub_mul, sub_mul]
    linarith [h1, hibp, hsplit_φ, hcomm, hL1', hL2']
  let φVal : BeamH2Zero hσ :=
    DegenerateH2Clamped.ofContDiff hσ hermiteRightVal (contDiff_hermiteRightVal.of_le (by simp))
      hermiteRightVal_zero deriv_hermiteRightVal_zero
  let φSlope : BeamH2Zero hσ :=
    DegenerateH2Clamped.ofContDiff hσ hermiteRightSlope
      (contDiff_hermiteRightSlope.of_le (by simp))
      hermiteRightSlope_zero deriv_hermiteRightSlope_zero
  have hbc_val := hbc φVal
  have hbc_slope := hbc φSlope
  simp only [φVal, φSlope, DegenerateH2Clamped.evalOneL_eq, DegenerateH2Clamped.derivOneL_eq,
    DegenerateH2Clamped.toDegenerateH2L_ofContDiff, DegenerateH2.evalOneL_ofContDiff,
    DegenerateH2.derivOneL_ofContDiff] at hbc_val hbc_slope
  obtain ⟨hf_eq, hm_eq⟩ := eq_zero_of_hermiteRight_boundary_eq_zero hbc_val hbc_slope
  let U : ℋ := ⟨u, v₀.valueL, TauCeti.W1p.value w₀⟩
  have hm_eq' : -wRep1 hu_mem.moment = κ_r * U.u.derivOneL + κ_a * v₀.derivOneL := by
    rw [show U.u = u from rfl, DegenerateH2Clamped.derivOneL_eq u,
      DegenerateH2Clamped.derivOneL_eq v₀]
    exact sub_eq_zero.mp hm_eq
  have hf_eq' : wRep1 hu_mem.flux = κ_v * v₀.evalOneL + κ_d * wRep1 w₀ + κ_b * U.u.evalOneL := by
    rw [show U.u = u from rfl, DegenerateH2Clamped.evalOneL_eq u,
      DegenerateH2Clamped.evalOneL_eq v₀]
    exact sub_eq_zero.mp hf_eq
  have hU_mem : InBeamOperatorDomain hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ U :=
    InBeamOperatorDomain.intro hu_mem v₀ w₀ rfl rfl (wRep0_transportResolvent hτ v₀.evalOneL F.w)
      hm_eq' hf_eq'
  refine ⟨⟨U, (mem_beamOperator_domain_iff U).mpr hU_mem⟩, ?_⟩
  apply BeamEnergySpace.ext
  · simp only [BeamEnergySpace.u_sub, beamOperator_apply_u]
    rw [InBeamOperatorDomain.velocityH2_eq _ (rfl : v₀.valueL = U.v)]
    simp [U, v₀]
  · simp only [BeamEnergySpace.v_sub, beamOperator_apply_v]
    have hflx_mem :
        ((mem_beamOperator_domain_iff U).mp
          ((mem_beamOperator_domain_iff U).mpr hU_mem)).inQSigmaQZero.flux = hu_mem.flux :=
      rfl
    rw [show U.v = v₀.valueL from rfl, hflx_mem, hflx_grad]
    simp only [v₀, rhs, map_sub]; abel
  · simp only [BeamEnergySpace.w_sub, beamOperator_apply_w]
    rw [InBeamOperatorDomain.delayH1_eq _ (rfl : TauCeti.W1p.value w₀ = U.w),
      show U.w = TauCeti.W1p.value w₀ from rfl, neg_smul, sub_neg_eq_add]
    exact value_add_inv_smul_gradient_transportResolvent hτ v₀.evalOneL F.w

/-- **Proposition 1 (`\label{p1}`, `a2.tex:391`)**: under `(WD)` or `(SD)` and
`IsAdmissibleControlGains`, the repaired semigroup generator `beamOperator` is `m`-dissipative on
`BeamEnergySpace`. -/
theorem isMDissipative_beamOperator
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) :
    TauCeti.Semigroups.IsMDissipative
      (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ) :=
  (isDissipative_beamOperator hg).isMDissipative one_pos (by
    simpa only [one_smul] using
      surjective_id_sub_beamOperator (hσ := hσ) (q := q) (hq := hq)
        (κ_r := κ_r) (κ_v := κ_v) (κ_b := κ_b) (κ_a := κ_a) (κ_d := κ_d)
        (γ := γ) (τ := τ) (hκb := hκb) (hκr := hκr) (hγ := hγ) (hτ := hτ) hg)

/-- The repaired operator domain `(beamOperator ...).domain` is dense in `BeamEnergySpace`
(`a2.tex:370`). -/
theorem dense_beamOperatorDomain
    (hg : IsAdmissibleControlGains κ_r κ_v κ_b κ_a κ_d τ γ) :
    Dense ((beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ).domain : Set ℋ) := by
  have hcl : Submodule.topologicalClosure 𝒟 = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
    intro Y hY
    rw [Submodule.mem_bot]
    obtain ⟨X, hX⟩ :=
      surjective_id_sub_beamOperator (hσ := hσ) (q := q) (hq := hq)
        (κ_r := κ_r) (κ_v := κ_v) (κ_b := κ_b) (κ_a := κ_a) (κ_d := κ_d)
        (γ := γ) (τ := τ) (hκb := hκb) (hκr := hκr) (hγ := hγ) (hτ := hτ) hg Y
    dsimp only at hX
    have hAX : ⟪beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ X, (X : ℋ)⟫_ℝ ≤ 0 :=
      (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos _).mp
        (isDissipative_beamOperator hg) X
    have hYX : ⟪Y, (X : ℋ)⟫_ℝ = 0 := (Submodule.mem_orthogonal' _ _).mp hY (X : ℋ) X.2
    have hXnorm : ‖(X : ℋ)‖ ^ 2 = 0 := by
      have hcalc : ⟪(X : ℋ) - beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ X,
          (X : ℋ)⟫_ℝ = 0 := by rw [hX, hYX]
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at hcalc
      nlinarith [sq_nonneg ‖(X : ℋ)‖]
    have hX0 : (X : ℋ) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hXnorm)
    have hXsub : X = 0 := Subtype.ext hX0
    have hzero :
        (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ) 0 = 0 :=
      (beamOperator hσ q hq κ_r κ_v κ_b κ_a κ_d γ τ hκb hκr hγ hτ).toFun.map_zero
    rw [← hX, hXsub, Submodule.coe_zero, hzero, sub_zero]
  rw [beamOperator_domain_eq, dense_iff_closure_eq]
  simpa [hcl] using (Submodule.topologicalClosure_coe 𝒟).symm

end OperatorAPI

end Papers.arxiv_2512_18179
end
