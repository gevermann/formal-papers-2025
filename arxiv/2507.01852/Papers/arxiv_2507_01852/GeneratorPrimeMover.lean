/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Vedula, Koto Omiloli, Ayobami
   Olajube, Olugbenga Anubi, "Predictive Energy Management for Mitigating Load Altering Attacks
   for Islanded Microgrids Using Battery Energy Storage Systems", arXiv:2507.01852,
   https://arxiv.org/abs/2507.01852. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2507_01852.Preliminaries

import PaperLib.Analysis.ODE.CompactExit
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Gas-Turbine Generator Parameters, Prime-Mover PI Control, and Derivative Filter

Formalization of the first half of Section 3.1 of Vedula–Omiloli–Olajube–Anubi
(`arXiv:2507.01852`): synchronous AC generator physical parameters, adaptive gain record,
mechanical/electrical speed conversion, electrical torque, prime-mover mechanical PI speed
regulation (together with counterexamples for the printed positive-feedback improper-integral
expression), and the high-gain derivative filter of Remark 1.

## Main declarations

- `Papers.arxiv_2507_01852.GenParams`, `Papers.arxiv_2507_01852.IsPosGenParams`,
  `Papers.arxiv_2507_01852.GenCtrlGains`, `Papers.arxiv_2507_01852.IsPosGenCtrlGains`,
  `Papers.arxiv_2507_01852.ieee9Gen1Params`: generator parameters, adaptive control gains,
  positivity predicates, and benchmark generator parameters.
- `Papers.arxiv_2507_01852.genElecSpeed`, `Papers.arxiv_2507_01852.genSyncMechSpeed`,
  `Papers.arxiv_2507_01852.trueTheta`, `Papers.arxiv_2507_01852.elecTorque`,
  `Papers.arxiv_2507_01852.approxElecTorque`: speed conversion, true parameter vector, and
  electrical torque.
- `Papers.arxiv_2507_01852.IsPrimeMoverDynamics`,
  `Papers.arxiv_2507_01852.causalPIInput`,
  `Papers.arxiv_2507_01852.IsCausalPIClosedLoop`,
  `Papers.arxiv_2507_01852.causalPI_matrix_isHurwitzStable`,
  `Papers.arxiv_2507_01852.causalPI_exp_decay_and_tendsto`,
  `Papers.arxiv_2507_01852.causalP_only_exp_decay`: causal negative-feedback PI prime-mover
  speed regulator, plus counterexamples `primeMover_literalPI_diverges_witness`,
  `primeMover_ieee9_literalPI_diverges`, and `primeMover_literalPI_no_integrable_error_sol`.
- `Papers.arxiv_2507_01852.IsDerivFilterState`,
  `Papers.arxiv_2507_01852.derivFilterOutput`,
  `Papers.arxiv_2507_01852.existsUnique_derivFilterState`,
  `Papers.arxiv_2507_01852.norm_deriv_sub_derivFilterOutput_le`: high-gain derivative filter
  well-posedness and estimation error bound.

## Source correspondence

- `main.tex` (`arXiv:2507.01852`, Section 3.1, lines 110–147):
  - Eq. `\eqref{ac_dynamics}`a & `Assumption 1` (lines 112–122): `IsPrimeMoverDynamics`,
    `genElecSpeed`, `genSyncMechSpeed`, `elecTorque`, `approxElecTorque`.
  - Prime-mover PI controller (lines 124–128): `literalSourcePIInput`, `causalPIInput`,
    `IsCausalPIClosedLoop`, `causalPI_exp_decay_and_tendsto`, `causalP_only_exp_decay`.
  - `Remark 1` derivative filter (lines 140–147): `IsDerivFilterState`, `derivFilterOutput`,
    `existsUnique_derivFilterState`, `norm_deriv_sub_derivFilterOutput_le`.

## Formalization Notes

- Line 126 (prime-mover PI): printed `+k_P`, `+k_I` with `∫_0^∞` diverges when `k_P > d`,
  `k_I = 0` (`primeMover_literalPI_diverges_witness`, `primeMover_ieee9_literalPI_diverges`) and
  admits no integrable-error solution for `k_P > d`, `ω_{m_r} ≠ 0`
  (`primeMover_literalPI_no_integrable_error_sol`). Causal negative feedback `-k_P`, `-k_I` with
  running integral `∫_0^t` yields Hurwitz exponential convergence
  (`causalPI_exp_decay_and_tendsto`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2507_01852

/-! ### 1. Generator Parameters, Electrical Speed, and Torque -/

section Parameters

/-- Physical and reference parameters of a gas-turbine-driven synchronous AC generator in
dq coordinates. -/
@[ext]
structure GenParams where
  /-- Mechanical prime-mover moment of inertia `τ`. -/
  τ : ℝ
  /-- Mechanical prime-mover damping coefficient `d`. -/
  d : ℝ
  /-- Generator stator inductance `l`. -/
  l : ℝ
  /-- Generator stator resistance `r`. -/
  r : ℝ
  /-- Terminal capacitor capacitance `c`. -/
  c : ℝ
  /-- Number of magnetic poles `z`. -/
  z : ℕ
  /-- Nominal terminal capacitor voltage reference `v_{c_r}` in dq coordinates. -/
  vcr : EuclideanSpace ℝ (Fin 2)
  /-- Nominal generator reference current `i_r` in dq coordinates. -/
  ir : EuclideanSpace ℝ (Fin 2)

/-- Strict positivity condition on the physical parameters and pole count of `GenParams`. -/
def IsPosGenParams (p : GenParams) : Prop :=
  0 < p.τ ∧ 0 < p.d ∧ 0 < p.l ∧ 0 < p.r ∧ 0 < p.c ∧ 0 < p.z
theorem isPosGenParams_def (p : GenParams) :
    IsPosGenParams p = (0 < p.τ ∧ 0 < p.d ∧ 0 < p.l ∧ 0 < p.r ∧ 0 < p.c ∧ 0 < p.z) := rfl
@[simp, grind =] theorem isPosGenParams_iff {p : GenParams} :
    IsPosGenParams p ↔ 0 < p.τ ∧ 0 < p.d ∧ 0 < p.l ∧ 0 < p.r ∧ 0 < p.c ∧ 0 < p.z := Iff.rfl

theorem IsPosGenParams.τ_pos {p : GenParams} (hp : IsPosGenParams p) : 0 < p.τ := hp.1
theorem IsPosGenParams.d_pos {p : GenParams} (hp : IsPosGenParams p) : 0 < p.d := hp.2.1
theorem IsPosGenParams.l_pos {p : GenParams} (hp : IsPosGenParams p) : 0 < p.l := hp.2.2.1
theorem IsPosGenParams.r_pos {p : GenParams} (hp : IsPosGenParams p) : 0 < p.r := hp.2.2.2.1
theorem IsPosGenParams.c_pos {p : GenParams} (hp : IsPosGenParams p) : 0 < p.c := hp.2.2.2.2.1
theorem IsPosGenParams.z_pos {p : GenParams} (hp : IsPosGenParams p) : 0 < p.z := hp.2.2.2.2.2
theorem IsPosGenParams.cl_pos {p : GenParams} (hp : IsPosGenParams p) : 0 < p.c * p.l :=
  mul_pos hp.c_pos hp.l_pos
theorem IsPosGenParams.τ_ne_zero {p : GenParams} (hp : IsPosGenParams p) : p.τ ≠ 0 := hp.τ_pos.ne'
theorem IsPosGenParams.l_ne_zero {p : GenParams} (hp : IsPosGenParams p) : p.l ≠ 0 := hp.l_pos.ne'
theorem IsPosGenParams.c_ne_zero {p : GenParams} (hp : IsPosGenParams p) : p.c ≠ 0 := hp.c_pos.ne'
theorem IsPosGenParams.cl_ne_zero {p : GenParams} (hp : IsPosGenParams p) : p.c * p.l ≠ 0 :=
  hp.cl_pos.ne'

/-- Gain parameters `(α, k, γ)` for the adaptive electrical voltage controller. -/
@[ext]
structure GenCtrlGains where
  /-- Filtered error feedback gain `α`. -/
  α : ℝ
  /-- Proportional filtered-error control gain `k`. -/
  k : ℝ
  /-- Parameter adaptation gain `γ`. -/
  γ : ℝ

/-- Strict positivity of the adaptive electrical control gains `(α, k, γ)`. -/
def IsPosGenCtrlGains (g : GenCtrlGains) : Prop := 0 < g.α ∧ 0 < g.k ∧ 0 < g.γ
theorem isPosGenCtrlGains_def (g : GenCtrlGains) :
    IsPosGenCtrlGains g = (0 < g.α ∧ 0 < g.k ∧ 0 < g.γ) := rfl
@[simp, grind =] theorem isPosGenCtrlGains_iff {g : GenCtrlGains} :
    IsPosGenCtrlGains g ↔ 0 < g.α ∧ 0 < g.k ∧ 0 < g.γ := Iff.rfl

theorem IsPosGenCtrlGains.α_pos {g : GenCtrlGains} (hg : IsPosGenCtrlGains g) : 0 < g.α := hg.1
theorem IsPosGenCtrlGains.k_pos {g : GenCtrlGains} (hg : IsPosGenCtrlGains g) : 0 < g.k := hg.2.1
theorem IsPosGenCtrlGains.γ_pos {g : GenCtrlGains} (hg : IsPosGenCtrlGains g) : 0 < g.γ := hg.2.2

/-- Electrical angular velocity `ω_e = z * ω_m / 2`. -/
noncomputable def genElecSpeed (p : GenParams) (ωm : ℝ) : ℝ := (p.z : ℝ) * ωm / 2
theorem genElecSpeed_def (p : GenParams) (ωm : ℝ) : genElecSpeed p ωm = (p.z : ℝ) * ωm / 2 := rfl
@[simp, grind =] theorem genElecSpeed_apply (p : GenParams) (ωm : ℝ) :
    genElecSpeed p ωm = (p.z : ℝ) * ωm / 2 := rfl

/-- Reference mechanical synchronous speed `ω_{m_r} = 4 * π * f / z`. -/
noncomputable def genSyncMechSpeed (z : ℕ) (f : ℝ) : ℝ := 4 * Real.pi * f / (z : ℝ)
theorem genSyncMechSpeed_def (z : ℕ) (f : ℝ) :
    genSyncMechSpeed z f = 4 * Real.pi * f / (z : ℝ) := rfl
@[simp, grind =] theorem genSyncMechSpeed_apply (z : ℕ) (f : ℝ) :
    genSyncMechSpeed z f = 4 * Real.pi * f / (z : ℝ) := rfl

/-- Evaluating `genElecSpeed` at `genSyncMechSpeed p.z f` gives `2 * π * f` when `p.z ≠ 0`. -/
theorem genElecSpeed_genSyncMechSpeed {p : GenParams} (hz : p.z ≠ 0) (f : ℝ) :
    genElecSpeed p (genSyncMechSpeed p.z f) = 2 * Real.pi * f := by
  have hz' : (p.z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz
  rw [genElecSpeed_apply, genSyncMechSpeed_apply]; field_simp [hz']; ring

/-- True unknown parameter vector `θ = [r, l, l * c]ᵀ` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def trueTheta (p : GenParams) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p.r, p.l, p.l * p.c]
theorem trueTheta_def (p : GenParams) : trueTheta p = WithLp.toLp 2 ![p.r, p.l, p.l * p.c] := rfl
@[simp, grind =] theorem trueTheta_apply (p : GenParams) (j : Fin 3) :
    (trueTheta p).ofLp j = ![p.r, p.l, p.l * p.c] j := rfl

/-- Exact electrical torque `T_e = ⟪vc, i⟫_ℝ / ω_e`. -/
noncomputable def elecTorque (vc i : EuclideanSpace ℝ (Fin 2)) (ωe : ℝ) : ℝ := ⟪vc, i⟫_ℝ / ωe
theorem elecTorque_def (vc i : EuclideanSpace ℝ (Fin 2)) (ωe : ℝ) :
    elecTorque vc i ωe = ⟪vc, i⟫_ℝ / ωe := rfl
@[simp, grind =] theorem elecTorque_apply (vc i : EuclideanSpace ℝ (Fin 2)) (ωe : ℝ) :
    elecTorque vc i ωe = ⟪vc, i⟫_ℝ / ωe := rfl

/-- Nominal-voltage approximation of electrical torque `⟪v_{c_r}, i⟫_ℝ / ω_e`. -/
noncomputable def approxElecTorque (p : GenParams) (i : EuclideanSpace ℝ (Fin 2)) (ωe : ℝ) : ℝ :=
  ⟪p.vcr, i⟫_ℝ / ωe
theorem approxElecTorque_def (p : GenParams) (i : EuclideanSpace ℝ (Fin 2)) (ωe : ℝ) :
    approxElecTorque p i ωe = ⟪p.vcr, i⟫_ℝ / ωe := rfl
@[simp, grind =] theorem approxElecTorque_apply (p : GenParams) (i : EuclideanSpace ℝ (Fin 2))
    (ωe : ℝ) : approxElecTorque p i ωe = ⟪p.vcr, i⟫_ℝ / ωe := rfl

/-- `approxElecTorque` agrees with `elecTorque` at `v_{c_r}`. -/
theorem approxElecTorque_eq_elecTorque (p : GenParams) (i : EuclideanSpace ℝ (Fin 2)) (ωe : ℝ) :
    approxElecTorque p i ωe = elecTorque p.vcr i ωe := rfl

/-- Benchmark generator parameters (`τ = 2.5`, `d = 0.3`, `l = 0.03`, `r = 0.2`, `c = 1e-5`,
`z = 8`, `vcr = [12, 0]`, `ir = [6, 0]`). -/
noncomputable def ieee9Gen1Params : GenParams where
  τ := 2.5; d := 0.3; l := 0.03; r := 0.2; c := 1e-5; z := 8
  vcr := WithLp.toLp 2 ![12, 0]; ir := WithLp.toLp 2 ![6, 0]

/-- Definitional unfolding of `ieee9Gen1Params`. -/
theorem ieee9Gen1Params_def :
    ieee9Gen1Params =
      { τ := 2.5, d := 0.3, l := 0.03, r := 0.2, c := 1e-5, z := 8,
        vcr := WithLp.toLp 2 ![12, 0], ir := WithLp.toLp 2 ![6, 0] } := rfl

@[simp, grind =] theorem ieee9Gen1Params_τ : ieee9Gen1Params.τ = 2.5 := rfl
@[simp, grind =] theorem ieee9Gen1Params_d : ieee9Gen1Params.d = 0.3 := rfl
@[simp, grind =] theorem ieee9Gen1Params_l : ieee9Gen1Params.l = 0.03 := rfl
@[simp, grind =] theorem ieee9Gen1Params_r : ieee9Gen1Params.r = 0.2 := rfl
@[simp, grind =] theorem ieee9Gen1Params_c : ieee9Gen1Params.c = 1e-5 := rfl
@[simp, grind =] theorem ieee9Gen1Params_z : ieee9Gen1Params.z = 8 := rfl
@[simp, grind =] theorem ieee9Gen1Params_vcr :
    ieee9Gen1Params.vcr = WithLp.toLp 2 ![12, 0] := rfl
@[simp, grind =] theorem ieee9Gen1Params_ir :
    ieee9Gen1Params.ir = WithLp.toLp 2 ![6, 0] := rfl

/-- `ieee9Gen1Params` satisfies `IsPosGenParams`. -/
theorem isPosGenParams_ieee9Gen1Params : IsPosGenParams ieee9Gen1Params := by
  rw [isPosGenParams_iff]; norm_num

end Parameters

/-! ### 2. Prime-Mover Mechanical Dynamics and PI Frequency Regulation -/

section PrimeMover

/-- Prime-mover mechanical speed dynamics `τ ω_m' = -d ω_m + T_m - T_e` on `[0, ∞)`. -/
def IsPrimeMoverDynamics (p : GenParams) (Tm Te ωm : ℝ → ℝ) : Prop :=
  ∀ t ≥ (0 : ℝ), HasDerivWithinAt ωm ((-p.d * ωm t + Tm t - Te t) / p.τ) (Ici 0) t
theorem isPrimeMoverDynamics_def (p : GenParams) (Tm Te ωm : ℝ → ℝ) :
    IsPrimeMoverDynamics p Tm Te ωm =
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt ωm ((-p.d * ωm t + Tm t - Te t) / p.τ) (Ici 0) t) := rfl
@[simp, grind =] theorem isPrimeMoverDynamics_iff {p : GenParams} {Tm Te ωm : ℝ → ℝ} :
    IsPrimeMoverDynamics p Tm Te ωm ↔
      ∀ t ≥ (0 : ℝ), HasDerivWithinAt ωm ((-p.d * ωm t + Tm t - Te t) / p.τ) (Ici 0) t := Iff.rfl

/-- Literal positive-feedback prime-mover PI law with improper integral over `[0, ∞)`. -/
noncomputable def literalSourcePIInput (Te ωm : ℝ → ℝ) (ωmr kP kI t : ℝ) : ℝ :=
  Te t + kP * (ωm t - ωmr) + kI * ∫ ν in Ici (0 : ℝ), (ωm ν - ωmr)
theorem literalSourcePIInput_def (Te ωm : ℝ → ℝ) (ωmr kP kI t : ℝ) :
    literalSourcePIInput Te ωm ωmr kP kI t =
      Te t + kP * (ωm t - ωmr) + kI * ∫ ν in Ici (0 : ℝ), (ωm ν - ωmr) := rfl
@[simp, grind =] theorem literalSourcePIInput_apply (Te ωm : ℝ → ℝ) (ωmr kP kI t : ℝ) :
    literalSourcePIInput Te ωm ωmr kP kI t =
      Te t + kP * (ωm t - ωmr) + kI * ∫ ν in Ici (0 : ℝ), (ωm ν - ωmr) := rfl

/-- Counterexample showing that for `IsPosGenParams p` and `p.d < kP`, the literal formula with
`kI = 0` and `ωmr = 0` produces an exponentially diverging speed trajectory. -/
theorem primeMover_literalPI_diverges_witness {p : GenParams} (hp : IsPosGenParams p)
    {kP : ℝ} (hkP : p.d < kP) (Te : ℝ → ℝ) :
    let ωm : ℝ → ℝ := fun t ↦ Real.exp (((kP - p.d) / p.τ) * t)
    IsPrimeMoverDynamics p (literalSourcePIInput Te ωm 0 kP 0) Te ωm ∧
      Tendsto ωm atTop atTop ∧ ¬ Tendsto ωm atTop (𝓝 0) := by
  intro ωm
  have ha : 0 < (kP - p.d) / p.τ := div_pos (sub_pos.mpr hkP) hp.τ_pos
  have hdyn : IsPrimeMoverDynamics p (literalSourcePIInput Te ωm 0 kP 0) Te ωm := by
    intro t _
    have hd : HasDerivAt ωm (((kP - p.d) / p.τ) * ωm t) t :=
      (((hasDerivAt_id' t).const_mul ((kP - p.d) / p.τ)).exp).congr_deriv (by dsimp [ωm]; ring)
    refine hd.hasDerivWithinAt.congr_deriv ?_
    simp only [literalSourcePIInput_apply, sub_zero, zero_mul, add_zero]
    have hτ := hp.τ_ne_zero; field_simp [hτ]; ring
  have htop := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)
  exact ⟨hdyn, htop, not_tendsto_nhds_of_tendsto_atTop htop 0⟩

/-- Concrete IEEE 9-bus witness of `primeMover_literalPI_diverges_witness`. -/
theorem primeMover_ieee9_literalPI_diverges :
    let ωm : ℝ → ℝ := fun t ↦ Real.exp (((1 - ieee9Gen1Params.d) / ieee9Gen1Params.τ) * t)
    IsPrimeMoverDynamics ieee9Gen1Params (literalSourcePIInput (fun _ ↦ 0) ωm 0 1 0)
      (fun _ ↦ 0) ωm ∧ ¬ Tendsto ωm atTop (𝓝 0) := by
  have h := primeMover_literalPI_diverges_witness isPosGenParams_ieee9Gen1Params
    (by dsimp [ieee9Gen1Params]; norm_num : ieee9Gen1Params.d < 1) (fun _ ↦ 0)
  exact ⟨h.1, h.2.2⟩

private lemma integrableOn_Ici_not_tendsto_atTop {f : ℝ → ℝ} {a : ℝ}
    (hf : IntegrableOn f (Ici a) volume) : ¬ Tendsto (fun t ↦ ‖f t‖) atTop atTop := by
  intro htop
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_atTop.mp htop) 1)
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici (max a T)) volume :=
    Integrable.mono (hf.mono_set (Ici_subset_Ici.mpr (le_max_left a T)))
      aestronglyMeasurable_const ((ae_restrict_iff' measurableSet_Ici).mpr
        (Eventually.of_forall fun t ht ↦
          le_trans (by norm_num : ‖(1 : ℝ)‖ ≤ 1) (hT t ((le_max_right a T).trans ht))))
  rw [integrableOn_const_iff] at hconst
  rcases hconst with h0 | hfin
  · norm_num at h0
  · exact hfin.not_ge (by simp)

/-- For `IsPosGenParams p`, `p.d < kP`, arbitrary `kI : ℝ`, and nonzero `ωmr`, no trajectory with
Lebesgue-integrable tracking error on `[0, ∞)` satisfies the literal printed PI closed loop. -/
theorem primeMover_literalPI_no_integrable_error_sol {p : GenParams} (hp : IsPosGenParams p)
    {kP : ℝ} (hkP : p.d < kP) (kI : ℝ) {ωmr : ℝ} (hωmr : ωmr ≠ 0) (Te : ℝ → ℝ) :
    ¬ ∃ ωm : ℝ → ℝ, IsPrimeMoverDynamics p (literalSourcePIInput Te ωm ωmr kP kI) Te ωm ∧
      IntegrableOn (fun ν ↦ ωm ν - ωmr) (Ici (0 : ℝ)) volume := by
  rintro ⟨ωm, hdyn, hint⟩
  let a : ℝ := (kP - p.d) / p.τ; have ha_pos : 0 < a := div_pos (sub_pos.mpr hkP) hp.τ_pos
  let C_I : ℝ := kI * ∫ ν in Ici (0 : ℝ), (ωm ν - ωmr)
  let b : ℝ := (C_I - kP * ωmr) / (kP - p.d); let y : ℝ → ℝ := fun t ↦ ωm t + b
  have hy_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (a • y t) (Ici 0) t := fun t ht ↦ by
    refine ((hdyn t ht).add_const b).congr_deriv ?_
    have hτ := hp.τ_ne_zero; have hkd := (sub_pos.mpr hkP).ne'
    simp only [literalSourcePIInput_apply, smul_eq_mul, a, y, b, C_I]; field_simp [hτ, hkd]; ring
  have hy_eq : ∀ t ≥ (0 : ℝ), y t = Real.exp (a * t) * y 0 := fun t ht ↦ by
    have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici
      continuousOn_const hy_deriv self_mem_Ici ht
    simpa [smul_eq_mul, intervalIntegral.integral_const, sub_zero, mul_comm] using hsol
  by_cases hy0 : y 0 = 0
  · have hconst : ∀ t ≥ (0 : ℝ), ωm t - ωmr = -b - ωmr := fun t ht ↦ by
      have hyt := hy_eq t ht; rw [hy0, mul_zero] at hyt; dsimp [y] at hyt; linarith
    have hconst_int := hint.congr_fun hconst measurableSet_Ici
    rw [integrableOn_const_iff] at hconst_int
    have hb_eq : -b - ωmr = 0 :=
      hconst_int.elim eNorm_eq_zero.mp fun hfin ↦ False.elim (hfin.not_ge (by simp))
    have hI_zero : ∫ ν in Ici (0 : ℝ), (ωm ν - ωmr) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by rw [hconst t ht, hb_eq]
    have hkd : kP - p.d ≠ 0 := (sub_pos.mpr hkP).ne'
    have hb_val : b = -(kP * ωmr) / (kP - p.d) := by dsimp [b, C_I]; rw [hI_zero, mul_zero]; ring
    rw [hb_val, neg_div, neg_neg] at hb_eq
    have h1 : kP * ωmr / (kP - p.d) = ωmr := by linarith
    have h2 := congrArg (fun x ↦ x * (kP - p.d)) h1
    rw [div_mul_cancel₀ _ hkd] at h2; exact (mul_ne_zero hp.d_pos.ne' hωmr) (by linarith)
  · have htop : Tendsto (fun t ↦ ‖ωm t - ωmr‖) atTop atTop := by
      have hexp := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha_pos)
      have hy_abs : Tendsto (fun t : ℝ ↦ |Real.exp (a * t) * y 0|) atTop atTop := by
        simpa [abs_mul, abs_of_pos (Real.exp_pos _)] using hexp.atTop_mul_const (abs_pos.mpr hy0)
      have hle : ∀ᶠ t in atTop, |Real.exp (a * t) * y 0| - |b + ωmr| ≤ ‖ωm t - ωmr‖ := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have h1 : ωm t - ωmr = y t - (b + ωmr) := by dsimp [y]; ring
        rw [Real.norm_eq_abs, h1, ← hy_eq t ht]; linarith [abs_sub_abs_le_abs_sub (y t) (b + ωmr)]
      exact tendsto_atTop_mono' atTop hle (hy_abs.atTop_add tendsto_const_nhds)
    exact integrableOn_Ici_not_tendsto_atTop hint htop

/-- Causal negative-feedback PI prime-mover torque
`T_m(t) = T_e(t) - k_P (ω_m(t) - ω_{m_r}) - k_I I(t)`. -/
noncomputable def causalPIInput (Te ωm intErr : ℝ → ℝ) (ωmr kP kI t : ℝ) : ℝ :=
  Te t - kP * (ωm t - ωmr) - kI * intErr t
theorem causalPIInput_def (Te ωm intErr : ℝ → ℝ) (ωmr kP kI t : ℝ) :
    causalPIInput Te ωm intErr ωmr kP kI t = Te t - kP * (ωm t - ωmr) - kI * intErr t := rfl
@[simp, grind =] theorem causalPIInput_apply (Te ωm intErr : ℝ → ℝ) (ωmr kP kI t : ℝ) :
    causalPIInput Te ωm intErr ωmr kP kI t = Te t - kP * (ωm t - ωmr) - kI * intErr t := rfl

/-- Closed-loop prime-mover dynamics under the causal negative-feedback PI controller with
running integral state `intErr'(t) = ω_m(t) - ω_{m_r}` on `[0, ∞)`. -/
def IsCausalPIClosedLoop (p : GenParams) (Te ωm intErr : ℝ → ℝ) (ωmr kP kI : ℝ) : Prop :=
  IsPrimeMoverDynamics p (causalPIInput Te ωm intErr ωmr kP kI) Te ωm ∧
    ∀ t ≥ (0 : ℝ), HasDerivWithinAt intErr (ωm t - ωmr) (Ici 0) t
theorem isCausalPIClosedLoop_def (p : GenParams) (Te ωm intErr : ℝ → ℝ) (ωmr kP kI : ℝ) :
    IsCausalPIClosedLoop p Te ωm intErr ωmr kP kI =
      (IsPrimeMoverDynamics p (causalPIInput Te ωm intErr ωmr kP kI) Te ωm ∧
        ∀ t ≥ (0 : ℝ), HasDerivWithinAt intErr (ωm t - ωmr) (Ici 0) t) := rfl
@[simp, grind =] theorem isCausalPIClosedLoop_iff {p : GenParams} {Te ωm intErr : ℝ → ℝ}
    {ωmr kP kI : ℝ} : IsCausalPIClosedLoop p Te ωm intErr ωmr kP kI ↔
      IsPrimeMoverDynamics p (causalPIInput Te ωm intErr ωmr kP kI) Te ωm ∧
        ∀ t ≥ (0 : ℝ), HasDerivWithinAt intErr (ωm t - ωmr) (Ici 0) t := Iff.rfl

/-- `2 × 2` shifted error-state matrix `[[0, 1], [-k_I / τ, -(d + k_P) / τ]]`. -/
noncomputable def primeMoverErrMatrix (p : GenParams) (kP kI : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -kI / p.τ else -(p.d + kP) / p.τ)
theorem primeMoverErrMatrix_def (p : GenParams) (kP kI : ℝ) :
    primeMoverErrMatrix p kP kI = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then -kI / p.τ else -(p.d + kP) / p.τ)) := rfl
@[simp, grind =] theorem primeMoverErrMatrix_apply (p : GenParams) (kP kI : ℝ) (i j : Fin 2) :
    primeMoverErrMatrix p kP kI i j =
      if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then -kI / p.τ else -(p.d + kP) / p.τ) := rfl

/-- The `2 × 2` shifted error matrix `primeMoverErrMatrix p kP kI` is Hurwitz stable whenever
`IsPosGenParams p`, `0 ≤ kP`, and `0 < kI`. -/
theorem causalPI_matrix_isHurwitzStable {p : GenParams} (hp : IsPosGenParams p)
    {kP kI : ℝ} (hkP : 0 ≤ kP) (hkI : 0 < kI) :
    (primeMoverErrMatrix p kP kI).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [primeMoverErrMatrix_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  refine ⟨?_, ?_⟩
  · rw [zero_add, neg_div]
    exact neg_lt_zero.mpr (div_pos (add_pos_of_pos_of_nonneg hp.d_pos hkP) hp.τ_pos)
  · rw [show (0 : ℝ) * (-(p.d + kP) / p.τ) - 1 * (-kI / p.τ) = kI / p.τ by ring]
    exact div_pos hkI hp.τ_pos

private lemma causalPI_shifted_ode {p : GenParams} (hp : IsPosGenParams p)
    {Te ωm intErr : ℝ → ℝ} {ωmr kP kI : ℝ} (hkI : kI ≠ 0)
    (hsol : IsCausalPIClosedLoop p Te ωm intErr ωmr kP kI) :
    let e : ℝ → Fin 2 → ℝ := fun t ↦ ![intErr t + p.d * ωmr / kI, ωm t - ωmr]
    ∀ t ≥ (0 : ℝ), HasDerivWithinAt e (primeMoverErrMatrix p kP kI *ᵥ e t) (Ici 0) t := by
  intro e t ht
  have hd0 := (hsol.2 t ht).add_const (p.d * ωmr / kI)
  have hd1 := (hsol.1 t ht).sub_const ωmr
  have hpi : HasDerivWithinAt e
      ![ωm t - ωmr, (-p.d * ωm t + causalPIInput Te ωm intErr ωmr kP kI t - Te t) / p.τ]
      (Ici 0) t := by rw [hasDerivWithinAt_pi]; intro i; fin_cases i <;> assumption
  refine hpi.congr_deriv ?_
  rw [funext_iff, Fin.forall_fin_two]
  refine ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, primeMoverErrMatrix_apply, e], ?_⟩
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, primeMoverErrMatrix_apply,
    causalPIInput_apply, e, Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hτ := hp.τ_ne_zero; field_simp [hτ, hkI]; ring

/-- Global existence of a causal negative-feedback PI prime-mover solution from any initial
speed `ωm₀` and integral state `I₀`. -/
theorem causalPI_exists_sol {p : GenParams} (hp : IsPosGenParams p)
    (Te : ℝ → ℝ) (ωmr kP kI ωm₀ I₀ : ℝ) (hkI : kI ≠ 0) :
    ∃ ωm intErr : ℝ → ℝ, ωm 0 = ωm₀ ∧ intErr 0 = I₀ ∧
      IsCausalPIClosedLoop p Te ωm intErr ωmr kP kI := by
  let L := LinearMap.toContinuousLinearMap (primeMoverErrMatrix p kP kI).mulVecLin
  let e₀ : Fin 2 → ℝ := ![I₀ + p.d * ωmr / kI, ωm₀ - ωmr]
  let e := ODE.globalSolution L L.lipschitzWith e₀
  let intErr : ℝ → ℝ := fun t ↦ e t 0 - p.d * ωmr / kI
  let ωm : ℝ → ℝ := fun t ↦ e t 1 + ωmr
  refine ⟨ωm, intErr, by dsimp [ωm, e]; rw [ODE.globalSolution_zero]; simp [e₀],
    by dsimp [intErr, e]; rw [ODE.globalSolution_zero]; simp [e₀], ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩⟩
  · have hd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
      |>.comp_hasDerivAt t (ODE.hasDerivAt_globalSolution L L.lipschitzWith e₀ t)).add_const ωmr
    refine hd.hasDerivWithinAt.congr_deriv ?_
    change (primeMoverErrMatrix p kP kI *ᵥ e t) 1 = _
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, primeMoverErrMatrix_apply,
      causalPIInput_apply, ωm, intErr, Fin.isValue, one_ne_zero, ↓reduceIte]
    have hτ := hp.τ_ne_zero; field_simp [hτ, hkI]; ring
  · have hd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
      |>.comp_hasDerivAt t (ODE.hasDerivAt_globalSolution L L.lipschitzWith e₀ t)).sub_const
      (p.d * ωmr / kI)
    refine hd.hasDerivWithinAt.congr_deriv ?_
    change (primeMoverErrMatrix p kP kI *ᵥ e t) 0 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, primeMoverErrMatrix_apply, ωm]

/-- Any trajectory of the causal negative-feedback PI prime-mover closed loop with
`IsPosGenParams p`, `0 ≤ kP`, and `0 < kI` decays exponentially to equilibrium `(I_ss, ω_{m_r})`
and satisfies `Tendsto ωm atTop (𝓝 ωmr)`. -/
theorem causalPI_exp_decay_and_tendsto {p : GenParams} (hp : IsPosGenParams p)
    {Te ωm intErr : ℝ → ℝ} {ωmr kP kI : ℝ} (hkP : 0 ≤ kP) (hkI : 0 < kI)
    (hsol : IsCausalPIClosedLoop p Te ωm intErr ωmr kP kI) :
    (∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t ≥ (0 : ℝ),
      ‖![intErr t + p.d * ωmr / kI, ωm t - ωmr]‖ ≤
        K * Real.exp (-α * t) * ‖![intErr 0 + p.d * ωmr / kI, ωm 0 - ωmr]‖) ∧
      Tendsto ωm atTop (𝓝 ωmr) := by
  let M := primeMoverErrMatrix p kP kI
  have hHurwitz := causalPI_matrix_isHurwitzStable hp hkP hkI
  let L := LinearMap.toContinuousLinearMap M.mulVecLin
  let e : ℝ → Fin 2 → ℝ := fun t ↦ ![intErr t + p.d * ωmr / kI, ωm t - ωmr]
  let g := ODE.globalSolution L L.lipschitzWith (e 0)
  have he_sol : ODE.IsGlobalForwardODESol (fun x ↦ M *ᵥ x) univ (e 0) e :=
    ⟨rfl, fun _ _ ↦ trivial, fun t ht ↦ causalPI_shifted_ode hp hkI.ne' hsol t ht⟩
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (M *ᵥ g s) s := fun s ↦
    ODE.hasDerivAt_globalSolution L L.lipschitzWith (e 0) s
  have hg_sol : ODE.IsGlobalForwardODESol (fun x ↦ M *ᵥ x) univ (e 0) g :=
    ⟨ODE.globalSolution_zero _ _ _, fun _ _ ↦ trivial, fun t _ ↦ (hg_deriv t).hasDerivWithinAt⟩
  have heq : EqOn e g (Ici 0) :=
    ODE.eqOn_Ici_of_locallyLipschitzOn L.lipschitzWith.locallyLipschitz.locallyLipschitzOn
      he_sol hg_sol
  obtain ⟨K, α, hK, hα, hdecay⟩ := hHurwitz.exists_exp_decay
  have hlim_e : Tendsto e atTop (𝓝 0) := (hHurwitz.tendsto_atTop_zero hg_deriv).congr'
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (heq ht).symm)
  have hlim_err : Tendsto (fun t ↦ ωm t - ωmr) atTop (𝓝 0) := by
    simpa [Function.comp_def, e] using ((continuous_apply 1).continuousAt.tendsto.comp hlim_e)
  refine ⟨⟨K, α, hK, hα, fun t ht ↦ ?_⟩, by simpa using hlim_err.add_const ωmr⟩
  simpa [e, ← heq ht, ← heq le_rfl, ODE.globalSolution_zero] using hdecay t ht g hg_deriv

/-- Proportional-only prime-mover damping bound when `kI = 0` and `ωmr = 0` (with `0 ≤ kP`). -/
theorem causalP_only_exp_decay {p : GenParams} (hp : IsPosGenParams p)
    {Te ωm intErr : ℝ → ℝ} {kP : ℝ} (hkP : 0 ≤ kP)
    (hsol : IsCausalPIClosedLoop p Te ωm intErr 0 kP 0) :
    (∀ t ≥ (0 : ℝ), |ωm t| ≤ |ωm 0| * Real.exp (-((p.d + kP) / p.τ) * t)) ∧
      Tendsto ωm atTop (𝓝 0) := by
  let a : ℝ := (p.d + kP) / p.τ
  have ha_pos : 0 < a := div_pos (add_pos_of_pos_of_nonneg hp.d_pos hkP) hp.τ_pos
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt ωm ((-a) • ωm t) (Ici 0) t := fun t ht ↦
    (hsol.1 t ht).congr_deriv (by
      simp only [causalPIInput_apply, sub_zero, zero_mul, smul_eq_mul, a]; ring)
  have hsol_eq : ∀ t ≥ (0 : ℝ), ωm t = Real.exp (-a * t) * ωm 0 := fun t ht ↦ by
    have h1 := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici
      continuousOn_const hderiv self_mem_Ici ht
    simpa [smul_eq_mul, intervalIntegral.integral_const, sub_zero, mul_comm] using h1
  refine ⟨fun t ht ↦ by rw [hsol_eq t ht, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm], ?_⟩
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-(a * t)) * ωm 0) atTop (𝓝 (0 * ωm 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha_pos)).mul_const _
  rw [zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; rw [hsol_eq t ht, neg_mul]

end PrimeMover

/-! ### 3. High-Gain Derivative Filter -/

section DerivativeFilter

/-- Auxiliary filtered state ODE `v_f' = -k_1 v_f - k_1^2 ṽ_c` on `[0, ∞)`. -/
def IsDerivFilterState (k1 : ℝ) (vTildeC vf : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t ≥ (0 : ℝ), HasDerivWithinAt vf (-k1 • vf t - (k1 ^ 2) • vTildeC t) (Ici 0) t
theorem isDerivFilterState_def (k1 : ℝ) (vTildeC vf : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsDerivFilterState k1 vTildeC vf =
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt vf (-k1 • vf t - (k1 ^ 2) • vTildeC t) (Ici 0) t) := rfl
@[simp, grind =] theorem isDerivFilterState_iff
    {k1 : ℝ} {vTildeC vf : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsDerivFilterState k1 vTildeC vf ↔
      ∀ t ≥ (0 : ℝ), HasDerivWithinAt vf (-k1 • vf t - (k1 ^ 2) • vTildeC t) (Ici 0) t := Iff.rfl

/-- Filtered derivative estimate `ṽ_f = v_f + k_1 ṽ_c`. -/
noncomputable def derivFilterOutput (k1 : ℝ) (vf vTildeC : ℝ → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : EuclideanSpace ℝ (Fin 2) := vf t + k1 • vTildeC t
theorem derivFilterOutput_def (k1 : ℝ) (vf vTildeC : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    derivFilterOutput k1 vf vTildeC t = vf t + k1 • vTildeC t := rfl
@[simp, grind =] theorem derivFilterOutput_apply (k1 : ℝ)
    (vf vTildeC : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    derivFilterOutput k1 vf vTildeC t = vf t + k1 • vTildeC t := rfl

/-- Explicit variation-of-constants trajectory for the high-gain derivative filter state. -/
noncomputable def derivFilterExplicitSol (k1 : ℝ) (vTildeC : ℝ → EuclideanSpace ℝ (Fin 2))
    (vf₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.exp (-k1 * t) • (vf₀ - (k1 ^ 2) • ∫ s in (0 : ℝ)..t, Real.exp (k1 * s) • vTildeC s)

/-- Existence and `[0, ∞)`-uniqueness of the auxiliary derivative filter state `vf` for any
continuous signal `vTildeC` on `[0, ∞)` and initial filter state `vf₀`. -/
theorem existsUnique_derivFilterState (k1 : ℝ) {vTildeC : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hv_cont : ContinuousOn vTildeC (Ici 0)) (vf₀ : EuclideanSpace ℝ (Fin 2)) :
    IsDerivFilterState k1 vTildeC (derivFilterExplicitSol k1 vTildeC vf₀) ∧
      derivFilterExplicitSol k1 vTildeC vf₀ 0 = vf₀ ∧
      ∀ vf : ℝ → EuclideanSpace ℝ (Fin 2),
        IsDerivFilterState k1 vTildeC vf → vf 0 = vf₀ →
        EqOn vf (derivFilterExplicitSol k1 vTildeC vf₀) (Ici 0) := by
  let gExt : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ Real.exp (k1 * s) • vTildeC (max s 0)
  have hgExt_cont : Continuous gExt :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (hv_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0)
  have hsol : IsDerivFilterState k1 vTildeC (derivFilterExplicitSol k1 vTildeC vf₀) := by
    intro t ht
    have hexp_neg : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-k1 * s))
        (-k1 * Real.exp (-k1 * t)) (Ici 0) t :=
      (((hasDerivAt_id' t).const_mul (-k1)).exp).congr_deriv (by ring) |>.hasDerivWithinAt
    have hint_ext : HasDerivWithinAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, gExt s) (gExt t) (Ici 0) t :=
      (intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 0 t)
        (hgExt_cont.stronglyMeasurableAtFilter _ _) hgExt_cont.continuousAt).hasDerivWithinAt
    have hint_eq : EqOn (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, Real.exp (k1 * s) • vTildeC s)
        (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, gExt s) (Ici 0) := fun u hu ↦
      intervalIntegral.integral_congr fun s hs ↦ by
        have hs_nn : 0 ≤ s := (mem_uIcc.mp hs).elim (fun h ↦ h.1) (fun h ↦ hu.trans h.1)
        dsimp [gExt]; rw [max_eq_left hs_nn]
    have hint_deriv : HasDerivWithinAt
        (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, Real.exp (k1 * s) • vTildeC s)
        (Real.exp (k1 * t) • vTildeC t) (Ici 0) t := by
      have hg_t : gExt t = Real.exp (k1 * t) • vTildeC t := by dsimp [gExt]; rw [max_eq_left ht]
      rw [hg_t] at hint_ext; exact hint_ext.congr hint_eq (hint_eq ht)
    have hinner := (hasDerivWithinAt_const t (Ici 0) vf₀).sub (hint_deriv.const_smul (k1 ^ 2))
    refine (hexp_neg.smul hinner).congr_deriv ?_
    have hcancel : Real.exp (-k1 * t) * Real.exp (k1 * t) = 1 := by
      rw [← Real.exp_add]; simp [neg_mul]
    have hsc : Real.exp (-k1 * t) * (k1 ^ 2 * Real.exp (k1 * t)) = k1 ^ 2 := by
      calc Real.exp (-k1 * t) * (k1 ^ 2 * Real.exp (k1 * t))
          = k1 ^ 2 * (Real.exp (-k1 * t) * Real.exp (k1 * t)) := by ring
        _ = k1 ^ 2 := by rw [hcancel, mul_one]
    simp only [derivFilterExplicitSol, Pi.sub_apply, Pi.smul_apply, zero_sub, smul_neg, smul_smul]
    rw [hsc]; module
  refine ⟨hsol, by simp [derivFilterExplicitSol], fun vf hvf hvf0 t ht ↦ ?_⟩
  let diff : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ vf s - derivFilterExplicitSol k1 vTildeC vf₀ s
  have hdiff_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt diff ((-k1) • diff s) (Ici 0) s :=
    fun s hs ↦ ((hvf s hs).sub (hsol s hs)).congr_deriv (by dsimp [diff]; module)
  have hdiff_eq := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici
    continuousOn_const hdiff_deriv self_mem_Ici ht
  rw [show diff 0 = 0 by simp [diff, hvf0, derivFilterExplicitSol], smul_zero] at hdiff_eq
  exact sub_eq_zero.mp hdiff_eq

/-- Along any solution `vf` of the derivative filter, `ṽ_f = v_f + k_1 ṽ_c` satisfies
`ṽ_f' = -k_1 ṽ_f + k_1 ṽ_c'`. -/
theorem hasDerivWithinAt_derivFilterOutput {k1 : ℝ} {vTildeC vf : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hvf : IsDerivFilterState k1 vTildeC vf) {t : ℝ} (ht : 0 ≤ t)
    {vTildeC' : EuclideanSpace ℝ (Fin 2)}
    (hv : HasDerivWithinAt vTildeC vTildeC' (Ici 0) t) :
    HasDerivWithinAt (derivFilterOutput k1 vf vTildeC)
      (-k1 • derivFilterOutput k1 vf vTildeC t + k1 • vTildeC') (Ici 0) t := by
  refine ((hvf t ht).add (hv.const_smul k1)).congr_deriv ?_
  simp only [derivFilterOutput_apply, smul_add, smul_smul]; rw [sq]; module

/-- Quantitative high-gain estimation error bound on `[0, ∞)`. -/
theorem norm_deriv_sub_derivFilterOutput_le {k1 M : ℝ} (hk1 : 0 < k1)
    {vTildeC vTildeC' vTildeC'' vf : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hvf : IsDerivFilterState k1 vTildeC vf)
    (hv' : ∀ t ≥ (0 : ℝ), HasDerivWithinAt vTildeC (vTildeC' t) (Ici 0) t)
    (hv'' : ∀ t ≥ (0 : ℝ), HasDerivWithinAt vTildeC' (vTildeC'' t) (Ici 0) t)
    (hv''_cont : ContinuousOn vTildeC'' (Ici 0)) (hM : ∀ t ≥ (0 : ℝ), ‖vTildeC'' t‖ ≤ M) :
    ∀ t ≥ (0 : ℝ), ‖vTildeC' t - derivFilterOutput k1 vf vTildeC t‖ ≤
      Real.exp (-k1 * t) * ‖vTildeC' 0 - derivFilterOutput k1 vf vTildeC 0‖ +
        (M / k1) * (1 - Real.exp (-k1 * t)) := by
  intro t ht
  let e : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ vTildeC' s - derivFilterOutput k1 vf vTildeC s
  let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ Real.exp (k1 * s) • e s
  have he_deriv : ∀ s ≥ (0 : ℝ), HasDerivWithinAt e (-k1 • e s + vTildeC'' s) (Ici 0) s :=
    fun s hs ↦ ((hv'' s hs).sub (hasDerivWithinAt_derivFilterOutput hvf hs (hv' s hs))).congr_deriv
      (by dsimp [e]; module)
  have hw_deriv : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivWithinAt w (Real.exp (k1 * s) • vTildeC'' s) (Icc 0 t) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (k1 * r)) (k1 * Real.exp (k1 * s))
        (Icc 0 t) s :=
      (((hasDerivAt_id' s).const_mul k1).exp).congr_deriv (by ring) |>.hasDerivWithinAt
    exact (hexp.smul ((he_deriv s hs.1).mono Icc_subset_Ici_self)).congr_deriv (by module)
  have hg_cont : ContinuousOn (fun s ↦ Real.exp (k1 * s) • vTildeC'' s) (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).smul
      (hv''_cont.mono Icc_subset_Ici_self)
  have hg_int : IntervalIntegrable (fun s ↦ Real.exp (k1 * s) • vTildeC'' s) volume 0 t :=
    hg_cont.intervalIntegrable_of_Icc (μ := volume) ht
  have hw_sub : w t - w 0 = ∫ s in (0 : ℝ)..t, Real.exp (k1 * s) • vTildeC'' s := by
    have hw_cont : ContinuousOn w (Icc 0 t) := fun s hs ↦ (hw_deriv s hs).continuousWithinAt
    have hw_oo : ∀ s ∈ Ioo 0 t, HasDerivAt w (Real.exp (k1 * s) • vTildeC'' s) s := fun s hs ↦
      (hw_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hw_cont hw_oo hg_int).symm
  have hnorm_int : ‖∫ s in (0 : ℝ)..t, Real.exp (k1 * s) • vTildeC'' s‖ ≤
      ∫ s in (0 : ℝ)..t, Real.exp (k1 * s) * M := by
    refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
    refine intervalIntegral.integral_mono_on ht hg_int.norm
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).intervalIntegrable 0 t) fun s hs ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hM s hs.1) (Real.exp_nonneg _)
  have hint_eval : ∫ s in (0 : ℝ)..t, Real.exp (k1 * s) * M =
      (M / k1) * (Real.exp (k1 * t) - 1) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ (M / k1) * Real.exp (k1 * s)) (f' := fun s : ℝ ↦ Real.exp (k1 * s) * M)
      (fun s _ ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (k1 * r)) (k1 * Real.exp (k1 * s)) s :=
          (((hasDerivAt_id' s).const_mul k1).exp).congr_deriv (by ring)
        exact (h1.const_mul (M / k1)).congr_deriv (by field_simp [hk1.ne']))
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).intervalIntegrable 0 t)
    rw [hftc]; simp only [mul_zero, Real.exp_zero]; ring
  have hw_bound : ‖w t‖ ≤ ‖w 0‖ + (M / k1) * (Real.exp (k1 * t) - 1) := by
    calc ‖w t‖ = ‖w 0 + (w t - w 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖w 0‖ + ‖w t - w 0‖ := norm_add_le _ _
      _ ≤ ‖w 0‖ + (M / k1) * (Real.exp (k1 * t) - 1) := by
          rw [hw_sub, ← hint_eval]; exact add_le_add_right hnorm_int ‖w 0‖
  rw [show ‖w 0‖ = ‖e 0‖ by simp [w], show ‖w t‖ = Real.exp (k1 * t) * ‖e t‖ by
    simp [w, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]] at hw_bound
  have hmul := mul_le_mul_of_nonneg_left hw_bound (Real.exp_nonneg (-k1 * t))
  have hcancel : Real.exp (-k1 * t) * Real.exp (k1 * t) = 1 := by
    rw [← Real.exp_add]; simp [neg_mul]
  calc ‖e t‖ = Real.exp (-k1 * t) * (Real.exp (k1 * t) * ‖e t‖) := by
        rw [← mul_assoc, hcancel, one_mul]
    _ ≤ Real.exp (-k1 * t) * (‖e 0‖ + (M / k1) * (Real.exp (k1 * t) - 1)) := hmul
    _ = Real.exp (-k1 * t) * ‖e 0‖ + (M / k1) * (1 - Real.exp (-k1 * t)) := by
        linear_combination (M / k1) * hcancel

end DerivativeFilter

end Papers.arxiv_2507_01852
