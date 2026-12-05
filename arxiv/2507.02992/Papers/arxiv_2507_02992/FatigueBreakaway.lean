module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Chico-Vázquez and I. M. Griffiths,
   "A mathematical model for optimal breakaways in cycling: balancing energy expenditure and crash
   risk", arXiv:2507.02992 (v1), https://arxiv.org/abs/2507.02992v1. Original paper copyright (c)
   2025 J. Chico-Vázquez, I. M. Griffiths, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section
   5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2507_02992.GoverningEquations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fatigue-Driven Time-Dependent Breakaways, Constrained Optimization, and Asymptotic Regimes

This module formalizes under standard Lean axioms Section 5 of J. Chico-Vázquez and
I. M. Griffiths, *A mathematical model for optimal breakaways in cycling: balancing energy
expenditure and crash risk* (`arXiv:2507.02992v1`):

1. **Time-dependent breakaway power and cumulative energy**: exponential anaerobic fatigue decay
   from peak power `P_max` to sustainable power `P_s` at rate `μ` after `t_a`, right-hand peak
   limit at `t_a`, asymptotic relaxation to `P_s`, exact Lebesgue integral identity for
   `dimlessEnergy`, and closed-form inversion for `P_max` given energy budget `E*`.
2. **Quasi-steady velocity, exhaustion threshold, trajectory, and finish time**: post-attack
   velocity `v_i(t)` and position `x_i(t)`, satisfaction of `IsDimlessRiderTrajectory` at `ε = 0`,
   exhaustion threshold where solo speed drops below unit peloton speed, displacement sandwich
   bounds, unique finish time `t_f`, and strict monotonicity in `μ` and antitonicity in `P_max`.
3. **Constrained three-variable optimization, asymptotics, and benchmark verification**:
   compactness of capped feasible strategy sets `(x_a, t_f, P_max)` and global minimizer existence
   for `fatigueObjective`, small-fatigue `μ → 0⁺` recovery of constant-power formulas, large-fatigue
   `P_max = Θ(μ)` scaling as `μ → +∞`, and winning verification on the paper's benchmark parameters.

## Main declarations

* `Papers.arxiv_2507_02992.fatiguePowerProfile`, `Papers.arxiv_2507_02992.fatigueTotalEnergy`,
  `Papers.arxiv_2507_02992.dimlessEnergy_fatiguePowerProfile_eq`,
  `Papers.arxiv_2507_02992.maxAttackPowerGeneral`,
  `Papers.arxiv_2507_02992.maxAttackPowerTimeDep` — fatigue power profile, energy, and `P_max`
  inversion.
* `Papers.arxiv_2507_02992.fatigueVelocity`, `Papers.arxiv_2507_02992.fatigueExhaustionTime`,
  `Papers.arxiv_2507_02992.fatiguePosition`,
  `Papers.arxiv_2507_02992.isDimlessRiderTrajectory_fatigue`,
  `Papers.arxiv_2507_02992.existsUnique_fatigueFinishTime`,
  `Papers.arxiv_2507_02992.fatigueFinishTime` — quasi-steady trajectory and implicit finish time.
* `Papers.arxiv_2507_02992.IsFeasibleFatigueStrategy`,
  `Papers.arxiv_2507_02992.feasibleFatigueSet`, `Papers.arxiv_2507_02992.fatigueObjective`,
  `Papers.arxiv_2507_02992.isCompact_feasibleFatigueSet`,
  `Papers.arxiv_2507_02992.exists_min_fatigueObjective` — constrained optimization and global
  minimizer existence.
* `Papers.arxiv_2507_02992.tendsto_fatigueTotalEnergy_zero_right`,
  `Papers.arxiv_2507_02992.tendsto_maxAttackPowerTimeDep_zero_right`,
  `Papers.arxiv_2507_02992.tendsto_fatigueFinishTime_zero_right`,
  `Papers.arxiv_2507_02992.tendsto_maxAttackPowerTimeDep_div_mu_atTop`,
  `Papers.arxiv_2507_02992.isBigO_maxAttackPowerTimeDep_atTop`,
  `Papers.arxiv_2507_02992.fatigueBreakaway_paper_benchmark` — `μ → 0⁺` and `μ → +∞` regimes and
  benchmark verification.

## Source correspondence

* `cycling_project.tex`, §5.1 (lines 562–605): `fatiguePowerProfile` (eq. (33)),
  `fatigueTotalEnergy` / `dimlessEnergy_fatiguePowerProfile_eq` (eq. (34)),
  `maxAttackPowerGeneral` / `maxAttackPowerTimeDep` (eq. (35)), `fatigueVelocity` (eq. (36)),
  `fatiguePosition` (eq. (37)), `fatigueFinishTime`, `IsFeasibleFatigueStrategy`, and
  `exists_min_fatigueObjective`.
* `cycling_project.tex`, §5.2 (lines 610–645): `fatigueExhaustionTime`,
  `fatigueFinishTime_strictMono_mu`, `unitTimeAhead_fatigueFinishTime_strictAnti_mu`,
  `tendsto_maxAttackPowerTimeDep_zero_right`, `tendsto_fatigueFinishTime_zero_right`,
  `tendsto_maxAttackPowerTimeDep_div_mu_atTop`, `isBigO_maxAttackPowerTimeDep_atTop`, and
  `fatigueBreakaway_paper_benchmark` (Figures 8–9).
-/

public section

namespace Papers.arxiv_2507_02992

/-! ### Time-Dependent Fatigue Power Profile and Cumulative Energy Expenditure -/

/-- Dimensionless time-dependent breakaway power profile modeling anaerobic fatigue: constant
`pLurk` for `t ≤ t_a`, and `(pMax - pSust) * exp(-μ * (t - t_a)) + pSust` for `t > t_a`. -/
noncomputable def fatiguePowerProfile (pLurk pMax pSust μ t_a t : ℝ) : ℝ :=
  if t ≤ t_a then pLurk else (pMax - pSust) * Real.exp (-μ * (t - t_a)) + pSust

/-- Definitional unfolding of `fatiguePowerProfile`. -/
theorem fatiguePowerProfile_def (pLurk pMax pSust μ t_a t : ℝ) :
    fatiguePowerProfile pLurk pMax pSust μ t_a t =
      if t ≤ t_a then pLurk else (pMax - pSust) * Real.exp (-μ * (t - t_a)) + pSust := by rfl

/-- Prior to or at the attack time (`t ≤ t_a`), `fatiguePowerProfile` equals `pLurk`. -/
theorem fatiguePowerProfile_of_le (pLurk pMax pSust μ : ℝ) {t_a t : ℝ} (ht : t ≤ t_a) :
    fatiguePowerProfile pLurk pMax pSust μ t_a t = pLurk := by
  rw [fatiguePowerProfile]; split_ifs; rfl

/-- At the attack instant `t = t_a`, `fatiguePowerProfile` evaluates to `pLurk`. -/
@[simp]
theorem fatiguePowerProfile_at_attack (pLurk pMax pSust μ t_a : ℝ) :
    fatiguePowerProfile pLurk pMax pSust μ t_a t_a = pLurk :=
  fatiguePowerProfile_of_le pLurk pMax pSust μ le_rfl

/-- Strictly after the attack time (`t_a < t`), `fatiguePowerProfile` follows exponential decay. -/
theorem fatiguePowerProfile_of_gt (pLurk pMax pSust μ : ℝ) {t_a t : ℝ} (ht : t_a < t) :
    fatiguePowerProfile pLurk pMax pSust μ t_a t =
      (pMax - pSust) * Real.exp (-μ * (t - t_a)) + pSust := by
  rw [fatiguePowerProfile]; split_ifs with hle <;> [linarith; rfl]

/-- At zero fatigue rate (`μ = 0`), post-attack power remains constant at `pMax` for `t > t_a`. -/
@[simp]
theorem fatiguePowerProfile_zero_fatigue_of_gt (pLurk pMax pSust : ℝ) {t_a t : ℝ} (ht : t_a < t) :
    fatiguePowerProfile pLurk pMax pSust 0 t_a t = pMax := by
  rw [fatiguePowerProfile_of_gt _ _ _ _ ht]; simp

/-- Post-attack bounds `pSust ≤ fatiguePowerProfile ≤ pMax` for `t_a < t`, `pSust ≤ pMax`, and
`0 ≤ μ`. -/
theorem fatiguePowerProfile_bounds_of_gt (pLurk : ℝ) {pMax pSust μ t_a t : ℝ}
    (hpm : pSust ≤ pMax) (hμ : 0 ≤ μ) (ht : t_a < t) :
    pSust ≤ fatiguePowerProfile pLurk pMax pSust μ t_a t ∧
      fatiguePowerProfile pLurk pMax pSust μ t_a t ≤ pMax := by
  rw [fatiguePowerProfile_of_gt _ _ _ _ ht]
  have hexp_pos := Real.exp_pos (-μ * (t - t_a))
  have hexp_le : Real.exp (-μ * (t - t_a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Strict positivity of `fatiguePowerProfile` when `0 < pLurk` and `0 < pSust ≤ pMax`. -/
theorem fatiguePowerProfile_pos {pLurk pMax pSust : ℝ} (hl : 0 < pLurk) (hs : 0 < pSust)
    (hpm : pSust ≤ pMax) (μ t_a t : ℝ) :
    0 < fatiguePowerProfile pLurk pMax pSust μ t_a t := by
  rw [fatiguePowerProfile]; split_ifs
  · exact hl
  · have hexp := Real.exp_pos (-μ * (t - t_a)); nlinarith

/-- Right-hand limit of `fatiguePowerProfile` as `t → t_a⁺` equals the peak attack power `pMax`. -/
theorem tendsto_fatiguePowerProfile_nhdsWithin_Ioi (pLurk pMax pSust μ t_a : ℝ) :
    Filter.Tendsto (fatiguePowerProfile pLurk pMax pSust μ t_a)
      (nhdsWithin t_a (Set.Ioi t_a)) (nhds pMax) := by
  let g : ℝ → ℝ := fun t ↦ (pMax - pSust) * Real.exp (-μ * (t - t_a)) + pSust
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hg_at : g t_a = pMax := by simp [g]
  refine (hg_at ▸ hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (fatiguePowerProfile_of_gt pLurk pMax pSust μ ht).symm

private lemma tendsto_exp_neg_mul_sub_atTop {μ : ℝ} (hμ : 0 < μ) (t_a : ℝ) :
    Filter.Tendsto (fun t ↦ Real.exp (-μ * (t - t_a))) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ)
    (Filter.tendsto_atTop_add_const_right Filter.atTop (-t_a) Filter.tendsto_id))

private lemma tendsto_exp_neg_mul_const_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun μ ↦ Real.exp (-μ * c)) Filter.atTop (nhds 0) := by
  have h1 := Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) (Filter.tendsto_id (α := ℝ))
  have h2 : (fun μ : ℝ ↦ (-c) * μ) = fun μ ↦ -μ * c := by ext μ; ring
  exact Real.tendsto_exp_atBot.comp (h2 ▸ h1)

/-- Asymptotic relaxation of `fatiguePowerProfile` to `pSust` as `t → +∞` for `0 < μ`. -/
theorem tendsto_fatiguePowerProfile_atTop (pLurk pMax pSust : ℝ) {μ : ℝ} (hμ : 0 < μ) (t_a : ℝ) :
    Filter.Tendsto (fatiguePowerProfile pLurk pMax pSust μ t_a) Filter.atTop (nhds pSust) := by
  have hlim := ((tendsto_const_nhds (x := pMax - pSust)).mul
    (tendsto_exp_neg_mul_sub_atTop hμ t_a)).add (tendsto_const_nhds (x := pSust))
  rw [mul_zero, zero_add] at hlim; refine hlim.congr' ?_
  filter_upwards [Filter.Ioi_mem_atTop t_a] with t ht
  exact (fatiguePowerProfile_of_gt pLurk pMax pSust μ ht).symm

/-- Strict decrease of `fatiguePowerProfile` on `(t_a, ∞)` when `pSust < pMax` and `0 < μ`. -/
theorem fatiguePowerProfile_strictAntiOn_Ioi (pLurk : ℝ) {pMax pSust μ : ℝ}
    (hpm : pSust < pMax) (hμ : 0 < μ) (t_a : ℝ) :
    StrictAntiOn (fatiguePowerProfile pLurk pMax pSust μ t_a) (Set.Ioi t_a) := by
  intro t₁ ht₁ t₂ ht₂ hlt; rw [Set.mem_Ioi] at ht₁ ht₂
  rw [fatiguePowerProfile_of_gt _ _ _ _ ht₁, fatiguePowerProfile_of_gt _ _ _ _ ht₂]
  have hexp : Real.exp (-μ * (t₂ - t_a)) < Real.exp (-μ * (t₁ - t_a)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith [mul_lt_mul_of_pos_left hexp (sub_pos.mpr hpm)]

/-- Faster fatigue (`μ₁ < μ₂`) strictly reduces post-attack power for `t > t_a` and
`pSust < pMax`. -/
theorem fatiguePowerProfile_strictAnti_mu (pLurk : ℝ) {pMax pSust μ₁ μ₂ t_a t : ℝ}
    (hpm : pSust < pMax) (hμ : μ₁ < μ₂) (ht : t_a < t) :
    fatiguePowerProfile pLurk pMax pSust μ₂ t_a t <
      fatiguePowerProfile pLurk pMax pSust μ₁ t_a t := by
  rw [fatiguePowerProfile_of_gt _ _ _ _ ht, fatiguePowerProfile_of_gt _ _ _ _ ht]
  have hexp : Real.exp (-μ₂ * (t - t_a)) < Real.exp (-μ₁ * (t - t_a)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith [mul_lt_mul_of_pos_left hexp (sub_pos.mpr hpm)]

/-- Closed-form dimensionless cumulative energy expended up to finish time `t_f` under
`fatiguePowerProfile`. -/
noncomputable def fatigueTotalEnergy (pLurk pMax pSust μ t_a t_f : ℝ) : ℝ :=
  pLurk * t_a + pSust * (t_f - t_a) +
    (1 / μ) * (1 - Real.exp (-μ * (t_f - t_a))) * (pMax - pSust)

/-- Definitional unfolding of `fatigueTotalEnergy`. -/
theorem fatigueTotalEnergy_def (pLurk pMax pSust μ t_a t_f : ℝ) :
    fatigueTotalEnergy pLurk pMax pSust μ t_a t_f =
      pLurk * t_a + pSust * (t_f - t_a) +
        (1 / μ) * (1 - Real.exp (-μ * (t_f - t_a))) * (pMax - pSust) := by rfl

/-- At `t_f = t_a`, `fatigueTotalEnergy` reduces to the pre-attack lurking energy `pLurk * t_a`. -/
@[simp]
theorem fatigueTotalEnergy_at_attack (pLurk pMax pSust μ t_a : ℝ) :
    fatigueTotalEnergy pLurk pMax pSust μ t_a t_a = pLurk * t_a := by simp [fatigueTotalEnergy]

/-- Under `pLurk = pSust`, `fatigueTotalEnergy` simplifies to
`pSust * t_f + (1 / μ) * (1 - exp(-μ * (t_f - t_a))) * (pMax - pSust)`. -/
theorem fatigueTotalEnergy_same_lurk (pMax pSust μ t_a t_f : ℝ) :
    fatigueTotalEnergy pSust pMax pSust μ t_a t_f =
      pSust * t_f + (1 / μ) * (1 - Real.exp (-μ * (t_f - t_a))) * (pMax - pSust) := by
  rw [fatigueTotalEnergy]; ring

private lemma hasDerivAt_exp_neg_mul_sub (μ t_a τ : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (-μ * (u - t_a))) (Real.exp (-μ * (τ - t_a)) * (-μ)) τ := by
  have hlin : HasDerivAt (fun u ↦ -μ * (u - t_a)) (-μ) τ := by
    simpa using ((hasDerivAt_id' τ).sub_const t_a).const_mul (-μ)
  exact hlin.exp

/-- Exact Lebesgue interval-integral evaluation: for `0 ≤ t_a`, `t_a ≤ t_f`, and `μ ≠ 0`,
`dimlessEnergy (fatiguePowerProfile pLurk pMax pSust μ t_a) t_f` equals `fatigueTotalEnergy`. -/
theorem dimlessEnergy_fatiguePowerProfile_eq (pLurk pMax pSust : ℝ) {μ t_a t_f : ℝ}
    (hta0 : 0 ≤ t_a) (htaf : t_a ≤ t_f) (hμ : μ ≠ 0) :
    dimlessEnergy (fatiguePowerProfile pLurk pMax pSust μ t_a) t_f =
      fatigueTotalEnergy pLurk pMax pSust μ t_a t_f := by
  let P := fatiguePowerProfile pLurk pMax pSust μ t_a
  let g : ℝ → ℝ := fun τ ↦ (pMax - pSust) * Real.exp (-μ * (τ - t_a)) + pSust
  let G : ℝ → ℝ := fun τ ↦ -(1 / μ) * (pMax - pSust) * Real.exp (-μ * (τ - t_a)) + pSust * τ
  have heq1 : Set.EqOn (fun _ ↦ pLurk) P (Set.uIoo 0 t_a) := by
    rw [Set.uIoo_of_le hta0]; exact fun _ hτ ↦ (fatiguePowerProfile_of_le _ _ _ _ hτ.2.le).symm
  have heq2 : Set.EqOn g P (Set.uIoo t_a t_f) := by
    rw [Set.uIoo_of_le htaf]; exact fun _ hτ ↦ (fatiguePowerProfile_of_gt _ _ _ _ hτ.1).symm
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hint1 : IntervalIntegrable P MeasureTheory.volume 0 t_a :=
    intervalIntegrable_const.congr_uIoo heq1
  have hint2 : IntervalIntegrable P MeasureTheory.volume t_a t_f :=
    (hg_cont.intervalIntegrable t_a t_f).congr_uIoo heq2
  have hval1 : dimlessEnergy P t_a = pLurk * t_a := by
    rw [dimlessEnergy_def]; have hs := heq1.symm; rw [Set.uIoo_of_le hta0] at hs
    rw [intervalIntegral.integral_congr_Ioo_of_le hta0 hs]; simp [mul_comm]
  have hderivG : ∀ τ ∈ Set.uIcc t_a t_f, HasDerivAt G (g τ) τ := fun τ _ ↦ by
    have h1 := (hasDerivAt_exp_neg_mul_sub μ t_a τ).const_mul (-(1 / μ) * (pMax - pSust))
    have h2 : HasDerivAt (fun u ↦ pSust * u) pSust τ := by
      simpa using (hasDerivAt_id' τ).const_mul pSust
    have hsum := h1.add h2
    have hsimp : -(1 / μ) * (pMax - pSust) * (Real.exp (-μ * (τ - t_a)) * -μ) + pSust = g τ := by
      dsimp only [g]; field_simp [hμ]
    rwa [hsimp] at hsum
  have hval2 : ∫ τ in t_a..t_f, P τ = G t_f - G t_a := by
    have hs := heq2.symm; rw [Set.uIoo_of_le htaf] at hs
    rw [intervalIntegral.integral_congr_Ioo_of_le htaf hs,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderivG (hg_cont.intervalIntegrable t_a t_f)]
  rw [← dimlessEnergy_add_adjacent hint1 hint2, hval1, hval2, fatigueTotalEnergy]
  dsimp only [G]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one]; ring

/-- General maximum attack power `P_max` solving the energy budget constraint
`fatigueTotalEnergy pLurk pMax pSust μ t_a t_f = eBudget` for arbitrary lurking power `pLurk`. -/
noncomputable def maxAttackPowerGeneral (pLurk pSust μ eBudget t_a t_f : ℝ) : ℝ :=
  pSust + μ * Real.exp (μ * t_f) * (eBudget - pLurk * t_a - pSust * (t_f - t_a)) /
    (Real.exp (μ * t_f) - Real.exp (μ * t_a))

/-- Definitional unfolding of `maxAttackPowerGeneral`. -/
theorem maxAttackPowerGeneral_def (pLurk pSust μ eBudget t_a t_f : ℝ) :
    maxAttackPowerGeneral pLurk pSust μ eBudget t_a t_f =
      pSust + μ * Real.exp (μ * t_f) * (eBudget - pLurk * t_a - pSust * (t_f - t_a)) /
        (Real.exp (μ * t_f) - Real.exp (μ * t_a)) := by rfl

/-- Maximum attack power `P_max = P_s + μ exp(μ t_f) (E* - P_s t_f) / (exp(μ t_f) - exp(μ x_a))`
under `P_l = P_s` and `t_a = x_a`. -/
noncomputable def maxAttackPowerTimeDep (pSust μ eBudget x_a t_f : ℝ) : ℝ :=
  pSust + μ * Real.exp (μ * t_f) * (eBudget - pSust * t_f) /
    (Real.exp (μ * t_f) - Real.exp (μ * x_a))

/-- Definitional unfolding of `maxAttackPowerTimeDep`. -/
theorem maxAttackPowerTimeDep_def (pSust μ eBudget x_a t_f : ℝ) :
    maxAttackPowerTimeDep pSust μ eBudget x_a t_f =
      pSust + μ * Real.exp (μ * t_f) * (eBudget - pSust * t_f) /
        (Real.exp (μ * t_f) - Real.exp (μ * x_a)) := by rfl

/-- Specialization of `maxAttackPowerGeneral` to `pLurk = pSust` and `t_a = x_a` yields
`maxAttackPowerTimeDep`. -/
@[simp]
theorem maxAttackPowerGeneral_same_lurk (pSust μ eBudget x_a t_f : ℝ) :
    maxAttackPowerGeneral pSust pSust μ eBudget x_a t_f =
      maxAttackPowerTimeDep pSust μ eBudget x_a t_f := by
  rw [maxAttackPowerGeneral, maxAttackPowerTimeDep]; ring

private lemma exp_mul_sub_ne_zero {μ t_a t_f : ℝ} (hμ : μ ≠ 0) (ht : t_a ≠ t_f) :
    Real.exp (μ * t_f) - Real.exp (μ * t_a) ≠ 0 := fun hsub ↦
  ht (mul_left_cancel₀ hμ (Real.exp_injective (sub_eq_zero.mp hsub))).symm

private lemma one_sub_exp_neg_mul_sub_eq (μ t_a t_f : ℝ) :
    1 - Real.exp (-μ * (t_f - t_a)) =
      (Real.exp (μ * t_f) - Real.exp (μ * t_a)) / Real.exp (μ * t_f) := by
  have hexp_ne : Real.exp (μ * t_f) ≠ 0 := Real.exp_ne_zero _
  have hprod : Real.exp (-μ * (t_f - t_a)) * Real.exp (μ * t_f) = Real.exp (μ * t_a) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [sub_div, div_self hexp_ne, ← hprod, mul_div_cancel_right₀ _ hexp_ne]

/-- Exact algebraic equivalence between `fatigueTotalEnergy pLurk pMax pSust μ t_a t_f = eBudget`
and `pMax = maxAttackPowerGeneral pLurk pSust μ eBudget t_a t_f` for `μ ≠ 0` and `t_a ≠ t_f`. -/
theorem fatigueTotalEnergy_eq_iff_maxAttackPowerGeneral
    (pLurk pMax pSust : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (eBudget : ℝ) {t_a t_f : ℝ} (ht : t_a ≠ t_f) :
    fatigueTotalEnergy pLurk pMax pSust μ t_a t_f = eBudget ↔
      pMax = maxAttackPowerGeneral pLurk pSust μ eBudget t_a t_f := by
  rw [fatigueTotalEnergy, one_sub_exp_neg_mul_sub_eq, maxAttackPowerGeneral]
  have hden : Real.exp (μ * t_f) - Real.exp (μ * t_a) ≠ 0 := exp_mul_sub_ne_zero hμ ht
  have hexp_ne : Real.exp (μ * t_f) ≠ 0 := Real.exp_ne_zero _
  set Ef := Real.exp (μ * t_f); set Ea := Real.exp (μ * t_a)
  have hsub_ne : Ef - Ea ≠ 0 := hden
  refine ⟨fun hE ↦ ?_, by rintro rfl; field_simp [hμ, hexp_ne, hsub_ne]; ring⟩
  have hdiff : pMax - pSust =
      μ * Ef * (eBudget - pLurk * t_a - pSust * (t_f - t_a)) / (Ef - Ea) := by
    field_simp [hμ, hexp_ne, hsub_ne] at hE ⊢; linarith
  linarith

/-- Under `pLurk = pSust`, `fatigueTotalEnergy pSust pMax pSust μ x_a t_f = eBudget` is equivalent
to `pMax = maxAttackPowerTimeDep pSust μ eBudget x_a t_f` for `μ ≠ 0` and `x_a ≠ t_f`. -/
theorem fatigueTotalEnergy_same_lurk_eq_iff_maxAttackPowerTimeDep
    (pMax pSust : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (eBudget : ℝ) {x_a t_f : ℝ} (ht : x_a ≠ t_f) :
    fatigueTotalEnergy pSust pMax pSust μ x_a t_f = eBudget ↔
      pMax = maxAttackPowerTimeDep pSust μ eBudget x_a t_f := by
  rw [fatigueTotalEnergy_eq_iff_maxAttackPowerGeneral pSust pMax pSust hμ eBudget ht,
    maxAttackPowerGeneral_same_lurk]

/-- For `0 < μ` and `x_a < t_f`, `pSust < maxAttackPowerTimeDep` iff `pSust * t_f < eBudget`. -/
theorem pSust_lt_maxAttackPowerTimeDep_iff (pSust : ℝ) {μ : ℝ} (hμ : 0 < μ) (eBudget : ℝ)
    {x_a t_f : ℝ} (hx : x_a < t_f) :
    pSust < maxAttackPowerTimeDep pSust μ eBudget x_a t_f ↔ pSust * t_f < eBudget := by
  have hden : 0 < Real.exp (μ * t_f) - Real.exp (μ * x_a) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))
  have hcoef := div_pos (mul_pos hμ (Real.exp_pos (μ * t_f))) hden
  rw [maxAttackPowerTimeDep, mul_div_right_comm]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ by linarith [mul_pos hcoef (sub_pos.mpr hlt)]⟩
  have hmul : 0 < μ * Real.exp (μ * t_f) / (Real.exp (μ * t_f) - Real.exp (μ * x_a)) *
      (eBudget - pSust * t_f) := by linarith
  linarith [(mul_pos_iff_of_pos_left hcoef).mp hmul]

private lemma strictAntiOn_one_sub_exp_div_mu {Δ : ℝ} (hΔ : 0 < Δ) :
    StrictAntiOn (fun μ ↦ (1 - Real.exp (-μ * Δ)) / μ) (Set.Ioi 0) := by
  let φ : ℝ → ℝ := fun μ ↦ (1 - Real.exp (-μ * Δ)) / μ
  have hcont : ContinuousOn φ (Set.Ioi 0) :=
    (continuousOn_const.sub (Real.continuous_exp.comp
      (continuous_id.neg.mul continuous_const)).continuousOn).div continuousOn_id
        fun _ hμ ↦ (Set.mem_Ioi.mp hμ).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun μ hμ ↦ ?_
  rw [interior_Ioi, Set.mem_Ioi] at hμ
  have hlin : HasDerivAt (fun u ↦ -u * Δ) (-Δ) μ := by
    simpa [neg_mul] using ((hasDerivAt_id' μ).neg).mul_const Δ
  have hquot : HasDerivAt φ
      ((-(Real.exp (-μ * Δ) * -Δ) * μ - (1 - Real.exp (-μ * Δ)) * 1) / μ ^ 2) μ :=
    (hlin.exp.const_sub 1).div (hasDerivAt_id' μ) hμ.ne'
  rw [hquot.deriv]; refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hμ)
  have hexp_gt : μ * Δ + 1 < Real.exp (μ * Δ) := Real.add_one_lt_exp (mul_pos hμ hΔ).ne'
  have hprod : Real.exp (-μ * Δ) * Real.exp (μ * Δ) = 1 := by rw [← Real.exp_add]; simp
  have hmul := mul_lt_mul_of_pos_left hexp_gt (Real.exp_pos (-μ * Δ))
  rw [mul_add, mul_one, hprod] at hmul; linarith

/-- Strict increase of `maxAttackPowerTimeDep` in `μ > 0` when `x_a < t_f` and
`pSust * t_f < eBudget`. -/
theorem maxAttackPowerTimeDep_strictMonoOn_mu {pSust eBudget x_a t_f : ℝ}
    (hx : x_a < t_f) (he : pSust * t_f < eBudget) :
    StrictMonoOn (fun μ ↦ maxAttackPowerTimeDep pSust μ eBudget x_a t_f) (Set.Ioi 0) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hlt; rw [Set.mem_Ioi] at hμ₁ hμ₂; dsimp only
  have hrew : ∀ μ > 0, maxAttackPowerTimeDep pSust μ eBudget x_a t_f =
      pSust + (eBudget - pSust * t_f) / ((1 - Real.exp (-μ * (t_f - x_a))) / μ) := by
    intro μ hμ; rw [one_sub_exp_neg_mul_sub_eq, maxAttackPowerTimeDep]
    set Ef := Real.exp (μ * t_f); set Ea := Real.exp (μ * x_a)
    have hden : Ef - Ea ≠ 0 := exp_mul_sub_ne_zero hμ.ne' hx.ne
    field_simp [hμ.ne', Real.exp_ne_zero (μ * t_f), hden]
  rw [hrew μ₁ hμ₁, hrew μ₂ hμ₂]
  have hφ_anti := strictAntiOn_one_sub_exp_div_mu (sub_pos.mpr hx) hμ₁ hμ₂ hlt
  dsimp only at hφ_anti
  have hφ₂_pos : 0 < (1 - Real.exp (-μ₂ * (t_f - x_a))) / μ₂ :=
    div_pos (by linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -μ₂ * (t_f - x_a) < 0)]) hμ₂
  linarith [div_lt_div_of_pos_left (sub_pos.mpr he) hφ₂_pos hφ_anti]

/-! ### Post-Attack Quasi-Steady Velocity, Exhaustion Time, Trajectory, and Finish Time -/

/-- Quasi-steady post-attack rider velocity
`v_i(t) = (1 / cSolo^(1/3)) * (pSust + (pMax - pSust) * exp(-μ * (t - t_a)))^(1/3)`. -/
noncomputable def fatigueVelocity (cSolo pMax pSust μ t_a t : ℝ) : ℝ :=
  (1 / cSolo ^ ((1 : ℝ) / 3)) *
    (pSust + (pMax - pSust) * Real.exp (-μ * (t - t_a))) ^ ((1 : ℝ) / 3)

/-- Definitional unfolding of `fatigueVelocity`. -/
theorem fatigueVelocity_def (cSolo pMax pSust μ t_a t : ℝ) :
    fatigueVelocity cSolo pMax pSust μ t_a t =
      (1 / cSolo ^ ((1 : ℝ) / 3)) *
        (pSust + (pMax - pSust) * Real.exp (-μ * (t - t_a))) ^ ((1 : ℝ) / 3) := by rfl

/-- At `t = t_a`, `fatigueVelocity` evaluates to `(1 / cSolo^(1/3)) * pMax^(1/3)`. -/
@[simp]
theorem fatigueVelocity_at_attack (cSolo pMax pSust μ t_a : ℝ) :
    fatigueVelocity cSolo pMax pSust μ t_a t_a =
      (1 / cSolo ^ ((1 : ℝ) / 3)) * pMax ^ ((1 : ℝ) / 3) := by simp [fatigueVelocity]

/-- At zero fatigue (`μ = 0`), `fatigueVelocity` equals `(1 / cSolo^(1/3)) * pMax^(1/3)`. -/
@[simp]
theorem fatigueVelocity_zero_fatigue (cSolo pMax pSust t_a t : ℝ) :
    fatigueVelocity cSolo pMax pSust 0 t_a t =
      (1 / cSolo ^ ((1 : ℝ) / 3)) * pMax ^ ((1 : ℝ) / 3) := by simp [fatigueVelocity]

/-- Quotient representation of `fatigueVelocity` for `0 ≤ cSolo` and nonnegative power. -/
theorem fatigueVelocity_eq_div_rpow {cSolo pMax pSust μ t_a t : ℝ} (hc : 0 ≤ cSolo)
    (hp : 0 ≤ pSust + (pMax - pSust) * Real.exp (-μ * (t - t_a))) :
    fatigueVelocity cSolo pMax pSust μ t_a t =
      ((pSust + (pMax - pSust) * Real.exp (-μ * (t - t_a))) / cSolo) ^ ((1 : ℝ) / 3) := by
  rw [fatigueVelocity, Real.div_rpow hp hc]; ring

/-- Strict positivity of `fatigueVelocity` when `0 < cSolo` and `0 < pSust ≤ pMax`. -/
theorem fatigueVelocity_pos {cSolo pMax pSust : ℝ} (hc : 0 < cSolo) (hp : 0 < pSust)
    (hpm : pSust ≤ pMax) (μ t_a t : ℝ) :
    0 < fatigueVelocity cSolo pMax pSust μ t_a t := by
  rw [fatigueVelocity]
  have hu : 0 < pSust + (pMax - pSust) * Real.exp (-μ * (t - t_a)) := by
    have hexp := Real.exp_pos (-μ * (t - t_a)); nlinarith
  exact mul_pos (one_div_pos.mpr (Real.rpow_pos_of_pos hc ((1 : ℝ) / 3)))
    (Real.rpow_pos_of_pos hu ((1 : ℝ) / 3))

private lemma rpow_one_third_cubed_aux {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma continuous_fatigueIntegrand (pMax pSust μ t_a : ℝ) :
    Continuous (fun τ ↦ (pSust + (pMax - pSust) * Real.exp (-μ * (τ - t_a))) ^ ((1 : ℝ) / 3)) :=
  (continuous_const.add (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_id.sub continuous_const))))).rpow_const
      fun _ ↦ Or.inr (by norm_num)

/-- Quasi-steady cubic drag-power balance `cSolo * v_i(t)^3 = P_s + (P_max - P_s) exp(-μ (t - t_a))`
for `0 < cSolo` and nonnegative instantaneous power. -/
theorem cSolo_mul_fatigueVelocity_cubed {cSolo pMax pSust μ t_a t : ℝ} (hc : 0 < cSolo)
    (hu : 0 ≤ pSust + (pMax - pSust) * Real.exp (-μ * (t - t_a))) :
    cSolo * fatigueVelocity cSolo pMax pSust μ t_a t ^ 3 =
      pSust + (pMax - pSust) * Real.exp (-μ * (t - t_a)) := by
  rw [fatigueVelocity_eq_div_rpow hc.le hu, rpow_one_third_cubed_aux (div_nonneg hu hc.le),
    mul_div_cancel₀ _ hc.ne']

/-- Time derivative of `fatigueVelocity` wherever instantaneous power is strictly positive. -/
theorem hasDerivAt_fatigueVelocity (cSolo pMax pSust μ t_a : ℝ) {t : ℝ}
    (hu : 0 < pSust + (pMax - pSust) * Real.exp (-μ * (t - t_a))) :
    HasDerivAt (fatigueVelocity cSolo pMax pSust μ t_a)
      ((1 / cSolo ^ ((1 : ℝ) / 3)) * (((1 : ℝ) / 3) *
        (pSust + (pMax - pSust) * Real.exp (-μ * (t - t_a))) ^ ((1 : ℝ) / 3 - 1) *
        ((pMax - pSust) * Real.exp (-μ * (t - t_a)) * (-μ)))) t := by
  have hexp := ((hasDerivAt_exp_neg_mul_sub μ t_a t).const_mul (pMax - pSust)).const_add pSust
  have hmul := ((Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 3) (Or.inl hu.ne')).comp t
    hexp).const_mul (1 / cSolo ^ ((1 : ℝ) / 3))
  have hval : 1 / cSolo ^ ((1 : ℝ) / 3) * (1 / 3 *
      (pSust + (pMax - pSust) * Real.exp (-μ * (t - t_a))) ^ ((1 : ℝ) / 3 - 1) *
        ((pMax - pSust) * (Real.exp (-μ * (t - t_a)) * -μ))) =
      (1 / cSolo ^ ((1 : ℝ) / 3)) * (((1 : ℝ) / 3) *
        (pSust + (pMax - pSust) * Real.exp (-μ * (t - t_a))) ^ ((1 : ℝ) / 3 - 1) *
        ((pMax - pSust) * Real.exp (-μ * (t - t_a)) * (-μ))) := by ring
  rwa [hval] at hmul

/-- Continuity of `fatigueVelocity` as a function of time `t`. -/
theorem continuous_fatigueVelocity (cSolo pMax pSust μ t_a : ℝ) :
    Continuous (fatigueVelocity cSolo pMax pSust μ t_a) :=
  continuous_const.mul (continuous_fatigueIntegrand pMax pSust μ t_a)

/-- Global strict decrease of `fatigueVelocity` when `0 < cSolo`, `0 < pSust < pMax`, and
`0 < μ`. -/
theorem fatigueVelocity_strictAnti {cSolo pMax pSust μ : ℝ} (hc : 0 < cSolo) (hp : 0 < pSust)
    (hpm : pSust < pMax) (hμ : 0 < μ) (t_a : ℝ) :
    StrictAnti (fatigueVelocity cSolo pMax pSust μ t_a) := by
  intro t₁ t₂ hlt; rw [fatigueVelocity, fatigueVelocity]
  have hexp : Real.exp (-μ * (t₂ - t_a)) < Real.exp (-μ * (t₁ - t_a)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hu2 : 0 ≤ pSust + (pMax - pSust) * Real.exp (-μ * (t₂ - t_a)) := by
    have hpos := Real.exp_pos (-μ * (t₂ - t_a)); nlinarith
  have hu_lt : pSust + (pMax - pSust) * Real.exp (-μ * (t₂ - t_a)) <
      pSust + (pMax - pSust) * Real.exp (-μ * (t₁ - t_a)) := by
    linarith [mul_lt_mul_of_pos_left hexp (sub_pos.mpr hpm)]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hu2 hu_lt (by norm_num))
    (one_div_pos.mpr (Real.rpow_pos_of_pos hc ((1 : ℝ) / 3)))

/-- Strict decrease of `fatigueVelocity` on `[t_a, ∞)` when `0 < cSolo`, `0 < pSust < pMax`, and
`0 < μ`. -/
theorem fatigueVelocity_strictAntiOn_Ici {cSolo pMax pSust μ : ℝ} (hc : 0 < cSolo)
    (hp : 0 < pSust) (hpm : pSust < pMax) (hμ : 0 < μ) (t_a : ℝ) :
    StrictAntiOn (fatigueVelocity cSolo pMax pSust μ t_a) (Set.Ici t_a) :=
  (fatigueVelocity_strictAnti hc hp hpm hμ t_a).strictAntiOn (Set.Ici t_a)

/-- Asymptotic terminal velocity `(pSust / cSolo)^(1/3)` of `fatigueVelocity` as `t → +∞` for
`0 < cSolo`, `0 ≤ pSust`, and `0 < μ`. -/
theorem tendsto_fatigueVelocity_atTop {cSolo pSust μ : ℝ} (hc : 0 < cSolo) (hp : 0 ≤ pSust)
    (hμ : 0 < μ) (pMax t_a : ℝ) :
    Filter.Tendsto (fatigueVelocity cSolo pMax pSust μ t_a) Filter.atTop
      (nhds ((pSust / cSolo) ^ ((1 : ℝ) / 3))) := by
  have hu := (tendsto_const_nhds (x := pSust)).add
    ((tendsto_const_nhds (x := pMax - pSust)).mul (tendsto_exp_neg_mul_sub_atTop hμ t_a))
  rw [mul_zero, add_zero] at hu
  have hrpow :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)).continuousAt.tendsto.comp hu
  have hmul := (tendsto_const_nhds (x := 1 / cSolo ^ ((1 : ℝ) / 3))).mul hrpow
  have hlim_eq : (1 / cSolo ^ ((1 : ℝ) / 3)) * pSust ^ ((1 : ℝ) / 3) =
      (pSust / cSolo) ^ ((1 : ℝ) / 3) := by rw [Real.div_rpow hp hc.le]; ring
  rwa [hlim_eq] at hmul

/-- Dimensionless exhaustion time `t_a + (1 / μ) * log ((pMax - pSust) / (cSolo - pSust))` at which
a fatiguing solo rider's velocity drops back to the unit peloton speed `1`. -/
noncomputable def fatigueExhaustionTime (cSolo pMax pSust μ t_a : ℝ) : ℝ :=
  t_a + (1 / μ) * Real.log ((pMax - pSust) / (cSolo - pSust))

/-- Definitional unfolding of `fatigueExhaustionTime`. -/
theorem fatigueExhaustionTime_def (cSolo pMax pSust μ t_a : ℝ) :
    fatigueExhaustionTime cSolo pMax pSust μ t_a =
      t_a + (1 / μ) * Real.log ((pMax - pSust) / (cSolo - pSust)) := by rfl

/-- When `pSust < cSolo < pMax` and `0 < μ`, `t_a < fatigueExhaustionTime`. -/
theorem fatigueExhaustionTime_gt_attack {cSolo pMax pSust μ : ℝ}
    (hsc : pSust < cSolo) (hcm : cSolo < pMax) (hμ : 0 < μ) (t_a : ℝ) :
    t_a < fatigueExhaustionTime cSolo pMax pSust μ t_a := by
  rw [fatigueExhaustionTime]
  have hlt : cSolo - pSust < pMax - pSust := by linarith
  linarith [mul_pos (one_div_pos.mpr hμ) (Real.log_pos ((one_lt_div (sub_pos.mpr hsc)).mpr hlt))]

/-- At `t = fatigueExhaustionTime`, `fatigueVelocity` equals `1` when `0 < cSolo`,
`pSust < cSolo < pMax`, and `0 < μ`. -/
theorem fatigueVelocity_at_exhaustionTime {cSolo pMax pSust μ : ℝ} (hc : 0 < cSolo)
    (hsc : pSust < cSolo) (hcm : cSolo < pMax) (hμ : 0 < μ) (t_a : ℝ) :
    fatigueVelocity cSolo pMax pSust μ t_a
      (fatigueExhaustionTime cSolo pMax pSust μ t_a) = 1 := by
  rw [fatigueVelocity, fatigueExhaustionTime]
  have hexp_arg : -μ * (t_a + 1 / μ * Real.log ((pMax - pSust) / (cSolo - pSust)) - t_a) =
      -Real.log ((pMax - pSust) / (cSolo - pSust)) := by field_simp [hμ.ne']; ring
  rw [hexp_arg, Real.exp_neg, Real.exp_log (div_pos (by linarith) (sub_pos.mpr hsc))]
  have hpow : pSust + (pMax - pSust) * ((pMax - pSust) / (cSolo - pSust))⁻¹ = cSolo := by
    have hpm : pMax - pSust ≠ 0 := by linarith
    field_simp [hpm, (sub_pos.mpr hsc).ne']; ring
  rw [hpow]; exact one_div_mul_cancel (Real.rpow_pos_of_pos hc ((1 : ℝ) / 3)).ne'

/-- Prior to `fatigueExhaustionTime`, a solo breakaway rider with `pSust < cSolo < pMax` and
`0 < μ` moves strictly faster than `1`, whereas after `fatigueExhaustionTime` speed falls below
`1`. -/
theorem fatigueVelocity_lt_one_after_exhaustion {cSolo pMax pSust μ : ℝ} (hc : 0 < cSolo)
    (hp : 0 < pSust) (hsc : pSust < cSolo) (hcm : cSolo < pMax) (hμ : 0 < μ) (t_a : ℝ) :
    (∀ t < fatigueExhaustionTime cSolo pMax pSust μ t_a,
        1 < fatigueVelocity cSolo pMax pSust μ t_a t) ∧
      (∀ t > fatigueExhaustionTime cSolo pMax pSust μ t_a,
        fatigueVelocity cSolo pMax pSust μ t_a t < 1) := by
  have hanti := fatigueVelocity_strictAnti hc hp (hsc.trans hcm) hμ t_a
  have hat := fatigueVelocity_at_exhaustionTime hc hsc hcm hμ t_a
  exact ⟨fun _ ht ↦ hat ▸ hanti ht, fun _ ht ↦ hat ▸ hanti ht⟩

/-- For every sheltered rider `i ≥ 2` with `P_s = C_{d,i}` and solo drag `C_{d,1}`, any fatiguing
breakaway (`0 < μ`, `C_{d,1} < P_max`) drops strictly below `1` after `fatigueExhaustionTime`. -/
theorem sheltered_rider_fatigueVelocity_eventually_lt_one {cMin cMax lam pMax μ : ℝ}
    (hc0 : 0 ≤ cMin) (hc : cMin < cMax) (hlam : 0 < lam) {N i : ℕ} (hN : 1 ≤ N) (hi : 2 ≤ i)
    (hpm : dimlessDrag cMin cMax lam N 1 < pMax) (hμ : 0 < μ) (t_a : ℝ) :
    ∀ t > fatigueExhaustionTime (dimlessDrag cMin cMax lam N 1) pMax
        (dimlessDrag cMin cMax lam N i) μ t_a,
      fatigueVelocity (dimlessDrag cMin cMax lam N 1) pMax
        (dimlessDrag cMin cMax lam N i) μ t_a t < 1 :=
  (fatigueVelocity_lt_one_after_exhaustion (dimlessDrag_pos hc0 hc lam hN 1)
    (dimlessDrag_pos hc0 hc lam hN i) (dimlessDrag_lt_dimlessDrag_one hc0 hc hlam hN hi)
    hpm hμ t_a).2

/-- Quasi-steady post-attack rider position integrating `fatigueVelocity` from `(t_a, x_a)`. -/
noncomputable def fatiguePosition (cSolo pMax pSust μ x_a t_a t : ℝ) : ℝ :=
  x_a + (1 / cSolo ^ ((1 : ℝ) / 3)) *
    ∫ τ in t_a..t, (pSust + (pMax - pSust) * Real.exp (-μ * (τ - t_a))) ^ ((1 : ℝ) / 3)

/-- Definitional unfolding of `fatiguePosition`. -/
theorem fatiguePosition_def (cSolo pMax pSust μ x_a t_a t : ℝ) :
    fatiguePosition cSolo pMax pSust μ x_a t_a t =
      x_a + (1 / cSolo ^ ((1 : ℝ) / 3)) *
        ∫ τ in t_a..t,
          (pSust + (pMax - pSust) * Real.exp (-μ * (τ - t_a))) ^ ((1 : ℝ) / 3) := by rfl

/-- At `t = t_a`, `fatiguePosition` equals the attack position `x_a`. -/
@[simp]
theorem fatiguePosition_at_attack (cSolo pMax pSust μ x_a t_a : ℝ) :
    fatiguePosition cSolo pMax pSust μ x_a t_a t_a = x_a := by simp [fatiguePosition]

/-- Time derivative of `fatiguePosition` at every `t : ℝ` equals `fatigueVelocity`. -/
theorem hasDerivAt_fatiguePosition (cSolo pMax pSust μ x_a t_a t : ℝ) :
    HasDerivAt (fatiguePosition cSolo pMax pSust μ x_a t_a)
      (fatigueVelocity cSolo pMax pSust μ t_a t) t :=
  (((continuous_fatigueIntegrand pMax pSust μ t_a).integral_hasStrictDerivAt t_a t).hasDerivAt
    |>.const_mul (1 / cSolo ^ ((1 : ℝ) / 3))).const_add x_a

/-- Continuity of `fatiguePosition` as a function of time `t`. -/
theorem continuous_fatiguePosition (cSolo pMax pSust μ x_a t_a : ℝ) :
    Continuous (fatiguePosition cSolo pMax pSust μ x_a t_a) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_fatiguePosition cSolo pMax pSust μ x_a t_a t).continuousAt

/-- Joint continuity of `(pMax, pSust, μ, x_a, t_a, t) ↦ fatiguePosition` for fixed `cSolo`. -/
theorem continuous_fatiguePosition_params (cSolo : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
      fatiguePosition cSolo p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  let f : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) → ℝ → ℝ := fun p τ ↦
    (p.2.1 + (p.1 - p.2.1) * Real.exp (-p.2.2.1 * (τ - p.2.2.2.2.1))) ^ ((1 : ℝ) / 3)
  have hf_cont : Continuous f.uncurry := by
    change Continuous (fun q : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ ↦
      (q.1.2.1 + (q.1.1 - q.1.2.1) *
        Real.exp (-q.1.2.2.1 * (q.2 - q.1.2.2.2.2.1))) ^ ((1 : ℝ) / 3))
    exact (by fun_prop : Continuous fun q : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ ↦
      q.1.2.1 + (q.1.1 - q.1.2.1) *
        Real.exp (-q.1.2.2.1 * (q.2 - q.1.2.2.2.2.1))).rpow_const fun _ ↦ Or.inr (by norm_num)
  have hint_t : Continuous
      (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..p.2.2.2.2.2, f p τ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := MeasureTheory.volume) hf_cont (by fun_prop)
  have hint_ta : Continuous
      (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ ∫ τ in (0 : ℝ)..p.2.2.2.2.1, f p τ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := MeasureTheory.volume) hf_cont (by fun_prop)
  have hrew : (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
      fatiguePosition cSolo p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) =
      fun p ↦ p.2.2.2.1 + (1 / cSolo ^ ((1 : ℝ) / 3)) *
        ((∫ τ in (0 : ℝ)..p.2.2.2.2.2, f p τ) - ∫ τ in (0 : ℝ)..p.2.2.2.2.1, f p τ) := by
    ext p
    have hfp := continuous_fatigueIntegrand p.1 p.2.1 p.2.2.1 p.2.2.2.2.1
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hfp.intervalIntegrable (μ := MeasureTheory.volume) 0 p.2.2.2.2.1)
      (hfp.intervalIntegrable (μ := MeasureTheory.volume) p.2.2.2.2.1 p.2.2.2.2.2)
    rw [fatiguePosition]; dsimp only [f]; congr 2; linarith
  rw [hrew]
  exact (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.1).add
    (continuous_const.mul (hint_t.sub hint_ta))

/-- Exact satisfaction of `IsDimlessRiderTrajectory` at `ε = 0` on `(t_a, ∞)` by `fatiguePosition`
and `fatigueVelocity` under `fatiguePowerProfile` when `0 < cSolo` and `0 < pSust ≤ pMax`. -/
theorem isDimlessRiderTrajectory_fatigue {cSolo pMax pSust : ℝ} (hc : 0 < cSolo) (hp : 0 < pSust)
    (hpm : pSust ≤ pMax) (m pLurk μ x_a t_a : ℝ) :
    IsDimlessRiderTrajectory 0 m cSolo (fatiguePowerProfile pLurk pMax pSust μ t_a)
      (fatiguePosition cSolo pMax pSust μ x_a t_a)
      (fatigueVelocity cSolo pMax pSust μ t_a) (Set.Ioi t_a) := by
  rw [isDimlessRiderTrajectory_iff]; intro t ht; rw [Set.mem_Ioi] at ht
  have hu_pos : 0 < pSust + (pMax - pSust) * Real.exp (-μ * (t - t_a)) := by
    have hexp := Real.exp_pos (-μ * (t - t_a)); nlinarith
  have hv_pos := fatigueVelocity_pos hc hp hpm μ t_a t
  refine ⟨hv_pos, hasDerivAt_fatiguePosition cSolo pMax pSust μ x_a t_a t,
    _, hasDerivAt_fatigueVelocity cSolo pMax pSust μ t_a hu_pos, ?_⟩
  rw [fatiguePowerProfile_of_gt pLurk pMax pSust μ ht]
  have hpow : (pMax - pSust) * Real.exp (-μ * (t - t_a)) + pSust =
      cSolo * fatigueVelocity cSolo pMax pSust μ t_a t ^ 3 := by
    linarith [cSolo_mul_fatigueVelocity_cubed hc hu_pos.le]
  rw [hpow]; field_simp [hv_pos.ne']; ring

/-- Global strict monotonicity of `fatiguePosition` when `0 < cSolo` and `0 < pSust ≤ pMax`. -/
theorem fatiguePosition_strictMono {cSolo pMax pSust : ℝ} (hc : 0 < cSolo) (hp : 0 < pSust)
    (hpm : pSust ≤ pMax) (μ x_a t_a : ℝ) :
    StrictMono (fatiguePosition cSolo pMax pSust μ x_a t_a) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_fatiguePosition cSolo pMax pSust μ x_a t_a)
    (fatigueVelocity_pos hc hp hpm μ t_a)

/-- Strict monotonicity of `fatiguePosition` on `[t_a, ∞)` when `0 < cSolo` and
`0 < pSust ≤ pMax`. -/
theorem fatiguePosition_strictMonoOn_Ici {cSolo pMax pSust : ℝ} (hc : 0 < cSolo) (hp : 0 < pSust)
    (hpm : pSust ≤ pMax) (μ x_a t_a : ℝ) :
    StrictMonoOn (fatiguePosition cSolo pMax pSust μ x_a t_a) (Set.Ici t_a) :=
  (fatiguePosition_strictMono hc hp hpm μ x_a t_a).strictMonoOn (Set.Ici t_a)

/-- Lower displacement bound `(pSust / cSolo)^(1/3) * (t - t_a) ≤ x_i(t) - x_a` for `t_a ≤ t`,
`0 < cSolo`, and `0 ≤ pSust ≤ pMax`. -/
theorem fatiguePosition_sub_ge {cSolo pMax pSust : ℝ} (hc : 0 < cSolo) (hp : 0 ≤ pSust)
    (hpm : pSust ≤ pMax) (μ x_a : ℝ) {t_a t : ℝ} (ht : t_a ≤ t) :
    (pSust / cSolo) ^ ((1 : ℝ) / 3) * (t - t_a) ≤
      fatiguePosition cSolo pMax pSust μ x_a t_a t - x_a := by
  have hint : IntervalIntegrable _ MeasureTheory.volume t_a t :=
    (continuous_fatigueIntegrand pMax pSust μ t_a).intervalIntegrable t_a t
  have hmono : ∫ _ in t_a..t, pSust ^ ((1 : ℝ) / 3) ≤
      ∫ τ in t_a..t, (pSust + (pMax - pSust) * Real.exp (-μ * (τ - t_a))) ^ ((1 : ℝ) / 3) := by
    refine intervalIntegral.integral_mono_on ht intervalIntegrable_const hint fun τ _ ↦ ?_
    have hexp := (Real.exp_pos (-μ * (τ - t_a))).le
    exact Real.rpow_le_rpow hp (by nlinarith) (by norm_num)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono
    (one_div_pos.mpr (Real.rpow_pos_of_pos hc ((1 : ℝ) / 3))).le
  have hdiv : (1 / cSolo ^ ((1 : ℝ) / 3)) * ((t - t_a) * pSust ^ ((1 : ℝ) / 3)) =
      (pSust / cSolo) ^ ((1 : ℝ) / 3) * (t - t_a) := by rw [Real.div_rpow hp hc.le]; ring
  rw [fatiguePosition]; linarith

/-- Upper displacement bound `x_i(t) - x_a ≤ (pMax / cSolo)^(1/3) * (t - t_a)` for `t_a ≤ t`,
`0 < cSolo`, `0 ≤ pSust ≤ pMax`, and `0 ≤ μ`. -/
theorem fatiguePosition_sub_le {cSolo pMax pSust μ : ℝ} (hc : 0 < cSolo) (hp : 0 ≤ pSust)
    (hpm : pSust ≤ pMax) (hμ : 0 ≤ μ) (x_a : ℝ) {t_a t : ℝ} (ht : t_a ≤ t) :
    fatiguePosition cSolo pMax pSust μ x_a t_a t - x_a ≤
      (pMax / cSolo) ^ ((1 : ℝ) / 3) * (t - t_a) := by
  have hint : IntervalIntegrable _ MeasureTheory.volume t_a t :=
    (continuous_fatigueIntegrand pMax pSust μ t_a).intervalIntegrable t_a t
  have hmono :
      ∫ τ in t_a..t, (pSust + (pMax - pSust) * Real.exp (-μ * (τ - t_a))) ^ ((1 : ℝ) / 3) ≤
        ∫ _ in t_a..t, pMax ^ ((1 : ℝ) / 3) := by
    refine intervalIntegral.integral_mono_on ht hint intervalIntegrable_const fun τ hτ ↦ ?_
    have hτ1 := (Set.mem_Icc.mp hτ).1
    have hu_nn : 0 ≤ pSust + (pMax - pSust) * Real.exp (-μ * (τ - t_a)) := by
      have hexp := Real.exp_pos (-μ * (τ - t_a)); nlinarith
    have hexp_le : Real.exp (-μ * (τ - t_a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact Real.rpow_le_rpow hu_nn (by nlinarith) (by norm_num)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono
    (one_div_pos.mpr (Real.rpow_pos_of_pos hc ((1 : ℝ) / 3))).le
  have hdiv : (1 / cSolo ^ ((1 : ℝ) / 3)) * ((t - t_a) * pMax ^ ((1 : ℝ) / 3)) =
      (pMax / cSolo) ^ ((1 : ℝ) / 3) * (t - t_a) := by
    rw [Real.div_rpow (hp.trans hpm) hc.le]; ring
  rw [fatiguePosition]; linarith

private lemma rpow_div_mul_rpow_div_swap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b) ^ ((1 : ℝ) / 3) * (b / a) ^ ((1 : ℝ) / 3) = 1 := by
  rw [← Real.mul_rpow (div_nonneg ha.le hb.le) (div_nonneg hb.le ha.le)]
  have h1 : a / b * (b / a) = 1 := by field_simp [ha.ne', hb.ne']
  rw [h1, Real.one_rpow]

private lemma rpow_div_step_cancel {x_a a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b) ^ ((1 : ℝ) / 3) * ((x_a + (1 - x_a) * (b / a) ^ ((1 : ℝ) / 3)) - x_a) = 1 - x_a := by
  have hsub : x_a + (1 - x_a) * (b / a) ^ ((1 : ℝ) / 3) - x_a =
      (1 - x_a) * (b / a) ^ ((1 : ℝ) / 3) := by ring
  rw [hsub, mul_left_comm, rpow_div_mul_rpow_div_swap ha hb, mul_one]

/-- Existence and uniqueness of the finish time `t_f > x_a` solving
`fatiguePosition cSolo pMax pSust μ x_a x_a t_f = 1` for `x_a ∈ [0, 1)`, `0 < cSolo`, and
`0 < pSust ≤ pMax`. -/
theorem existsUnique_fatigueFinishTime {x_a cSolo pMax pSust : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (hpm : pSust ≤ pMax) (μ : ℝ) :
    ∃! t_f, x_a < t_f ∧ fatiguePosition cSolo pMax pSust μ x_a x_a t_f = 1 := by
  let F := fatiguePosition cSolo pMax pSust μ x_a x_a
  let tHi := x_a + (1 - x_a) * (cSolo / pSust) ^ ((1 : ℝ) / 3)
  have htHi_gt : x_a < tHi := by
    dsimp only [tHi]
    linarith [mul_pos (sub_pos.mpr hx.2) (Real.rpow_pos_of_pos (div_pos hc hp) ((1 : ℝ) / 3))]
  have hF_xa : F x_a ≤ 1 := by dsimp only [F]; rw [fatiguePosition_at_attack]; exact hx.2.le
  have hF_hi : 1 ≤ F tHi := by
    have hge := fatiguePosition_sub_ge hc hp.le hpm μ x_a htHi_gt.le
    rw [rpow_div_step_cancel hp hc] at hge; dsimp only [F]; linarith
  rcases intermediate_value_Icc htHi_gt.le
      (continuous_fatiguePosition cSolo pMax pSust μ x_a x_a).continuousOn ⟨hF_xa, hF_hi⟩ with
    ⟨t_f, htf_mem, hF_tf⟩
  have htf_gt : x_a < t_f := by
    rcases eq_or_lt_of_le htf_mem.1 with rfl | hlt
    · rw [fatiguePosition_at_attack] at hF_tf; linarith [hx.2]
    · exact hlt
  refine ⟨t_f, ⟨htf_gt, hF_tf⟩, fun t' ⟨_, hF_t'⟩ ↦ ?_⟩
  exact (fatiguePosition_strictMono hc hp hpm μ x_a x_a).injective (hF_t'.trans hF_tf.symm)

/-- Implicit dimensionless finish time `t_f` at which a fatiguing breakaway rider initiated at
`x_a ∈ [0, 1)` reaches `x = 1` (taking `1` outside the physical parameter domain). -/
noncomputable def fatigueFinishTime (cSolo pMax pSust μ x_a : ℝ) : ℝ :=
  if h : x_a ∈ Set.Ico 0 1 ∧ 0 < cSolo ∧ 0 < pSust ∧ pSust ≤ pMax then
    Classical.choose (existsUnique_fatigueFinishTime h.1 h.2.1 h.2.2.1 h.2.2.2 μ).exists
  else 1

/-- Definitional unfolding of `fatigueFinishTime`. -/
theorem fatigueFinishTime_def (cSolo pMax pSust μ x_a : ℝ) :
    fatigueFinishTime cSolo pMax pSust μ x_a =
      if h : x_a ∈ Set.Ico 0 1 ∧ 0 < cSolo ∧ 0 < pSust ∧ pSust ≤ pMax then
        Classical.choose (existsUnique_fatigueFinishTime h.1 h.2.1 h.2.2.1 h.2.2.2 μ).exists
      else 1 := by rfl

/-- Defining specification of `fatigueFinishTime` on `x_a ∈ [0, 1)`, `0 < cSolo`,
`0 < pSust ≤ pMax`. -/
theorem fatigueFinishTime_spec {x_a cSolo pMax pSust : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (hpm : pSust ≤ pMax) (μ : ℝ) :
    x_a < fatigueFinishTime cSolo pMax pSust μ x_a ∧
      fatiguePosition cSolo pMax pSust μ x_a x_a (fatigueFinishTime cSolo pMax pSust μ x_a) =
        1 := by
  rw [fatigueFinishTime]; split_ifs with h
  · exact Classical.choose_spec (existsUnique_fatigueFinishTime hx hc hp hpm μ).exists
  · exfalso; exact h ⟨hx, hc, hp, hpm⟩

/-- Strict inequality `x_a < fatigueFinishTime` on the physical domain. -/
theorem fatigueFinishTime_gt_attack {x_a cSolo pMax pSust : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (hpm : pSust ≤ pMax) (μ : ℝ) :
    x_a < fatigueFinishTime cSolo pMax pSust μ x_a :=
  (fatigueFinishTime_spec hx hc hp hpm μ).1

/-- Exact finish-line evaluation `fatiguePosition ... (fatigueFinishTime ...) = 1`. -/
theorem fatiguePosition_fatigueFinishTime {x_a cSolo pMax pSust : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (hpm : pSust ≤ pMax) (μ : ℝ) :
    fatiguePosition cSolo pMax pSust μ x_a x_a (fatigueFinishTime cSolo pMax pSust μ x_a) = 1 :=
  (fatigueFinishTime_spec hx hc hp hpm μ).2

/-- Uniqueness characterization: `fatigueFinishTime ... = t_f` iff `fatiguePosition ... t_f = 1`. -/
theorem fatigueFinishTime_eq_iff {x_a cSolo pMax pSust : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (hpm : pSust ≤ pMax)
    (μ t_f : ℝ) :
    fatigueFinishTime cSolo pMax pSust μ x_a = t_f ↔
      fatiguePosition cSolo pMax pSust μ x_a x_a t_f = 1 :=
  ⟨by rintro rfl; exact fatiguePosition_fatigueFinishTime hx hc hp hpm μ, fun h1 ↦
    (fatiguePosition_strictMono hc hp hpm μ x_a x_a).injective
      ((fatiguePosition_fatigueFinishTime hx hc hp hpm μ).trans h1.symm)⟩

private lemma le_fatigueFinishTime_iff {x_a cSolo pMax pSust : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (hpm : pSust ≤ pMax) (μ t : ℝ) :
    t ≤ fatigueFinishTime cSolo pMax pSust μ x_a ↔
      fatiguePosition cSolo pMax pSust μ x_a x_a t ≤ 1 := by
  rw [← (fatiguePosition_strictMono hc hp hpm μ x_a x_a).le_iff_le,
    fatiguePosition_fatigueFinishTime hx hc hp hpm μ]

private lemma fatigueFinishTime_le_iff {x_a cSolo pMax pSust : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (hpm : pSust ≤ pMax) (μ t : ℝ) :
    fatigueFinishTime cSolo pMax pSust μ x_a ≤ t ↔
      1 ≤ fatiguePosition cSolo pMax pSust μ x_a x_a t := by
  rw [← (fatiguePosition_strictMono hc hp hpm μ x_a x_a).le_iff_le,
    fatiguePosition_fatigueFinishTime hx hc hp hpm μ]

private lemma lt_fatigueFinishTime_iff {x_a cSolo pMax pSust : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (hpm : pSust ≤ pMax) (μ t : ℝ) :
    t < fatigueFinishTime cSolo pMax pSust μ x_a ↔
      fatiguePosition cSolo pMax pSust μ x_a x_a t < 1 := by
  rw [← (fatiguePosition_strictMono hc hp hpm μ x_a x_a).lt_iff_lt,
    fatiguePosition_fatigueFinishTime hx hc hp hpm μ]

private lemma fatigueFinishTime_lt_iff {x_a cSolo pMax pSust : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (hpm : pSust ≤ pMax) (μ t : ℝ) :
    fatigueFinishTime cSolo pMax pSust μ x_a < t ↔
      1 < fatiguePosition cSolo pMax pSust μ x_a x_a t := by
  rw [← (fatiguePosition_strictMono hc hp hpm μ x_a x_a).lt_iff_lt,
    fatiguePosition_fatigueFinishTime hx hc hp hpm μ]

/-- Winning finish criterion: `fatigueFinishTime < 1` iff `1 < fatiguePosition ... 1`. -/
theorem fatigueFinishTime_lt_one_iff {x_a cSolo pMax pSust : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (hpm : pSust ≤ pMax) (μ : ℝ) :
    fatigueFinishTime cSolo pMax pSust μ x_a < 1 ↔
      1 < fatiguePosition cSolo pMax pSust μ x_a x_a 1 :=
  fatigueFinishTime_lt_iff hx hc hp hpm μ 1

/-- Lower sandwich bound `x_a + (1 - x_a) * (cSolo / pMax)^(1/3) ≤ fatigueFinishTime` for
`0 ≤ μ`. -/
theorem fatigueFinishTime_ge {x_a cSolo pMax pSust μ : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (hpm : pSust ≤ pMax) (hμ : 0 ≤ μ) :
    x_a + (1 - x_a) * (cSolo / pMax) ^ ((1 : ℝ) / 3) ≤
      fatigueFinishTime cSolo pMax pSust μ x_a := by
  rw [le_fatigueFinishTime_iff hx hc hp hpm μ]; have hpMax : 0 < pMax := hp.trans_le hpm
  have htLo : x_a ≤ x_a + (1 - x_a) * (cSolo / pMax) ^ ((1 : ℝ) / 3) := by
    linarith [mul_nonneg (sub_nonneg.mpr hx.2.le)
      (Real.rpow_pos_of_pos (div_pos hc hpMax) ((1 : ℝ) / 3)).le]
  have hle := fatiguePosition_sub_le hc hp.le hpm hμ x_a htLo
  rw [rpow_div_step_cancel hpMax hc] at hle; linarith

/-- Upper sandwich bound `fatigueFinishTime ≤ x_a + (1 - x_a) * (cSolo / pSust)^(1/3)`. -/
theorem fatigueFinishTime_le {x_a cSolo pMax pSust : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (hpm : pSust ≤ pMax) (μ : ℝ) :
    fatigueFinishTime cSolo pMax pSust μ x_a ≤
      x_a + (1 - x_a) * (cSolo / pSust) ^ ((1 : ℝ) / 3) := by
  rw [fatigueFinishTime_le_iff hx hc hp hpm μ]
  have htHi : x_a ≤ x_a + (1 - x_a) * (cSolo / pSust) ^ ((1 : ℝ) / 3) := by
    linarith [mul_nonneg (sub_nonneg.mpr hx.2.le)
      (Real.rpow_pos_of_pos (div_pos hc hp) ((1 : ℝ) / 3)).le]
  have hge := fatiguePosition_sub_ge hc hp.le hpm μ x_a htHi
  rw [rpow_div_step_cancel hp hc] at hge; linarith

private lemma integral_lt_integral_of_continuous_lt_on_Ioo {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : Continuous f) (hg : Continuous g) (hlt : ∀ τ ∈ Set.Ioo a b, f τ < g τ) :
    ∫ τ in a..b, f τ < ∫ τ in a..b, g τ := by
  let H : ℝ → ℝ := fun u ↦ ∫ τ in a..u, (g τ - f τ)
  have hH_deriv : ∀ u, HasDerivAt H (g u - f u) u := fun u ↦
    ((hg.sub hf).integral_hasStrictDerivAt a u).hasDerivAt
  have hH_mono : StrictMonoOn H (Set.Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b)
      (fun u _ ↦ (hH_deriv u).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]; intro u hu; rw [(hH_deriv u).deriv]; exact sub_pos.mpr (hlt u hu)
  have h0 : H a = 0 := by simp [H]
  have hpos : 0 < H b :=
    h0 ▸ hH_mono (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab
  dsimp only [H] at hpos
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable a b) (hf.intervalIntegrable a b)] at hpos
  linarith

/-- Faster fatigue (`μ₁ < μ₂`) strictly delays `fatigueFinishTime` whenever `x_a ∈ [0, 1)`,
`0 < cSolo`, and `0 < pSust < pMax`. -/
theorem fatigueFinishTime_strictMono_mu {x_a cSolo pMax pSust μ₁ μ₂ : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (hpm : pSust < pMax)
    (hμμ : μ₁ < μ₂) :
    fatigueFinishTime cSolo pMax pSust μ₁ x_a < fatigueFinishTime cSolo pMax pSust μ₂ x_a := by
  let t₁ := fatigueFinishTime cSolo pMax pSust μ₁ x_a
  rw [lt_fatigueFinishTime_iff hx hc hp hpm.le μ₂ t₁,
    ← fatiguePosition_fatigueFinishTime hx hc hp hpm.le μ₁, fatiguePosition, fatiguePosition]
  have hint_lt := integral_lt_integral_of_continuous_lt_on_Ioo
    (fatigueFinishTime_gt_attack hx hc hp hpm.le μ₁)
    (continuous_fatigueIntegrand pMax pSust μ₂ x_a)
    (continuous_fatigueIntegrand pMax pSust μ₁ x_a) fun τ hτ ↦ by
      have hexp : Real.exp (-μ₂ * (τ - x_a)) < Real.exp (-μ₁ * (τ - x_a)) :=
        Real.exp_lt_exp.mpr (by nlinarith [sub_pos.mpr hτ.1])
      have hu2 : 0 ≤ pSust + (pMax - pSust) * Real.exp (-μ₂ * (τ - x_a)) := by
        have hpos := Real.exp_pos (-μ₂ * (τ - x_a)); nlinarith
      exact Real.rpow_lt_rpow hu2 (by linarith [mul_lt_mul_of_pos_left hexp (sub_pos.mpr hpm)])
        (by norm_num)
  have hc_pos := one_div_pos.mpr (Real.rpow_pos_of_pos hc ((1 : ℝ) / 3))
  linarith [mul_lt_mul_of_pos_left hint_lt hc_pos]

/-- Faster fatigue (`μ₁ < μ₂`) strictly reduces `unitTimeAhead` whenever `x_a ∈ [0, 1)`,
`0 < cSolo`, and `0 < pSust < pMax`. -/
theorem unitTimeAhead_fatigueFinishTime_strictAnti_mu {x_a cSolo pMax pSust μ₁ μ₂ : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (hpm : pSust < pMax)
    (hμμ : μ₁ < μ₂) :
    unitTimeAhead (fatigueFinishTime cSolo pMax pSust μ₂ x_a) <
      unitTimeAhead (fatigueFinishTime cSolo pMax pSust μ₁ x_a) := by
  rw [unitTimeAhead_eq, unitTimeAhead_eq]
  linarith [fatigueFinishTime_strictMono_mu hx hc hp hpm hμμ]

/-- Higher peak attack power (`pSust ≤ pMax₁ < pMax₂`) strictly hastens `fatigueFinishTime`
whenever `x_a ∈ [0, 1)`, `0 < cSolo`, and `0 < pSust`. -/
theorem fatigueFinishTime_strictAnti_pMax {x_a cSolo pMax₁ pMax₂ pSust : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (hpm₁ : pSust ≤ pMax₁)
    (hpp : pMax₁ < pMax₂) (μ : ℝ) :
    fatigueFinishTime cSolo pMax₂ pSust μ x_a < fatigueFinishTime cSolo pMax₁ pSust μ x_a := by
  have hpm₂ : pSust ≤ pMax₂ := hpm₁.trans hpp.le
  let t₂ := fatigueFinishTime cSolo pMax₂ pSust μ x_a
  rw [lt_fatigueFinishTime_iff hx hc hp hpm₁ μ t₂,
    ← fatiguePosition_fatigueFinishTime hx hc hp hpm₂ μ, fatiguePosition, fatiguePosition]
  have hint_lt := integral_lt_integral_of_continuous_lt_on_Ioo
    (fatigueFinishTime_gt_attack hx hc hp hpm₂ μ)
    (continuous_fatigueIntegrand pMax₁ pSust μ x_a)
    (continuous_fatigueIntegrand pMax₂ pSust μ x_a) fun τ _ ↦ by
      have hexp := Real.exp_pos (-μ * (τ - x_a))
      have hu1 : 0 ≤ pSust + (pMax₁ - pSust) * Real.exp (-μ * (τ - x_a)) := by nlinarith
      exact Real.rpow_lt_rpow hu1 (by linarith [mul_lt_mul_of_pos_right hpp hexp]) (by norm_num)
  have hc_pos := one_div_pos.mpr (Real.rpow_pos_of_pos hc ((1 : ℝ) / 3))
  linarith [mul_lt_mul_of_pos_left hint_lt hc_pos]

/-- Continuity of `pMax ↦ fatigueFinishTime cSolo pMax pSust μ x_a` on `[pSust, ∞)`. -/
theorem continuousOn_fatigueFinishTime_pMax {x_a cSolo pSust : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (μ : ℝ) :
    ContinuousOn (fun pMax ↦ fatigueFinishTime cSolo pMax pSust μ x_a) (Set.Ici pSust) := by
  intro p₀ hp₀; rw [Set.mem_Ici] at hp₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  let t₀ := fatigueFinishTime cSolo p₀ pSust μ x_a
  have hF_t0 := fatiguePosition_fatigueFinishTime hx hc hp hp₀ μ
  have hmono_t := fatiguePosition_strictMono hc hp hp₀ μ x_a x_a
  have hcont_at : ∀ u, Continuous (fun p ↦ fatiguePosition cSolo p pSust μ x_a x_a u) := fun u ↦
    (continuous_fatiguePosition_params cSolo).comp
      (by fun_prop : Continuous fun p : ℝ ↦ (p, pSust, μ, x_a, x_a, u))
  have hev_lo := (tendsto_order.mp (hcont_at (t₀ - ε / 2)).continuousAt.tendsto).2 1
    (hF_t0 ▸ hmono_t (by linarith : t₀ - ε / 2 < t₀))
  have hev_hi := (tendsto_order.mp (hcont_at (t₀ + ε / 2)).continuousAt.tendsto).1 1
    (hF_t0 ▸ hmono_t (by linarith : t₀ < t₀ + ε / 2))
  rcases Metric.eventually_nhds_iff.mp (hev_lo.and hev_hi) with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun p hp_mem hdist ↦ ?_⟩
  rw [Set.mem_Ici] at hp_mem; rcases hball hdist with ⟨hlo, hhi⟩
  have ht_gt := (lt_fatigueFinishTime_iff hx hc hp hp_mem μ (t₀ - ε / 2)).mpr hlo
  have ht_lt := (fatigueFinishTime_lt_iff hx hc hp hp_mem μ (t₀ + ε / 2)).mpr hhi
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-! ### Constrained Three-Variable Optimization and Global Minimizer Existence -/

/-- Feasibility predicate for a three-variable breakaway strategy `(x_a, t_f, pMax)`. -/
def IsFeasibleFatigueStrategy (cSolo pLurk pSust μ eBudget x_a t_f pMax : ℝ) : Prop :=
  x_a ∈ Set.Icc 0 1 ∧ x_a ≤ t_f ∧ pSust ≤ pMax ∧
    fatigueTotalEnergy pLurk pMax pSust μ x_a t_f = eBudget ∧
    fatiguePosition cSolo pMax pSust μ x_a x_a t_f = 1

/-- Definitional unfolding of `IsFeasibleFatigueStrategy`. -/
theorem isFeasibleFatigueStrategy_def (cSolo pLurk pSust μ eBudget x_a t_f pMax : ℝ) :
    IsFeasibleFatigueStrategy cSolo pLurk pSust μ eBudget x_a t_f pMax =
      (x_a ∈ Set.Icc 0 1 ∧ x_a ≤ t_f ∧ pSust ≤ pMax ∧
        fatigueTotalEnergy pLurk pMax pSust μ x_a t_f = eBudget ∧
        fatiguePosition cSolo pMax pSust μ x_a x_a t_f = 1) := by rfl

/-- Logical equivalence for `IsFeasibleFatigueStrategy`. -/
theorem isFeasibleFatigueStrategy_iff (cSolo pLurk pSust μ eBudget x_a t_f pMax : ℝ) :
    IsFeasibleFatigueStrategy cSolo pLurk pSust μ eBudget x_a t_f pMax ↔
      x_a ∈ Set.Icc 0 1 ∧ x_a ≤ t_f ∧ pSust ≤ pMax ∧
        fatigueTotalEnergy pLurk pMax pSust μ x_a t_f = eBudget ∧
        fatiguePosition cSolo pMax pSust μ x_a x_a t_f = 1 := by rfl

/-- For `x_a < 1`, any feasible triple `(x_a, t_f, pMax)` satisfies `t_f = fatigueFinishTime`. -/
theorem isFeasibleFatigueStrategy_finishTime_eq {cSolo pLurk pSust μ eBudget x_a t_f pMax : ℝ}
    (hfeas : IsFeasibleFatigueStrategy cSolo pLurk pSust μ eBudget x_a t_f pMax)
    (hx1 : x_a < 1) (hc : 0 < cSolo) (hp : 0 < pSust) :
    t_f = fatigueFinishTime cSolo pMax pSust μ x_a :=
  ((fatigueFinishTime_eq_iff ⟨hfeas.1.1, hx1⟩ hc hp hfeas.2.2.1 μ t_f).mpr hfeas.2.2.2.2).symm

/-- Capped feasible strategy set of triples `(x_a, t_f, pMax)` with `pMax ≤ pCap`. -/
def feasibleFatigueSet (cSolo pLurk pSust μ eBudget pCap : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q : ℝ × ℝ × ℝ |
    IsFeasibleFatigueStrategy cSolo pLurk pSust μ eBudget q.1 q.2.1 q.2.2 ∧ q.2.2 ≤ pCap}

/-- Definitional unfolding of `feasibleFatigueSet`. -/
theorem feasibleFatigueSet_def (cSolo pLurk pSust μ eBudget pCap : ℝ) :
    feasibleFatigueSet cSolo pLurk pSust μ eBudget pCap =
      {q : ℝ × ℝ × ℝ |
        IsFeasibleFatigueStrategy cSolo pLurk pSust μ eBudget q.1 q.2.1 q.2.2 ∧ q.2.2 ≤ pCap} := by
  rfl

/-- Membership characterization for `feasibleFatigueSet`. -/
@[simp]
theorem mem_feasibleFatigueSet_iff {cSolo pLurk pSust μ eBudget pCap : ℝ} {q : ℝ × ℝ × ℝ} :
    q ∈ feasibleFatigueSet cSolo pLurk pSust μ eBudget pCap ↔
      IsFeasibleFatigueStrategy cSolo pLurk pSust μ eBudget q.1 q.2.1 q.2.2 ∧ q.2.2 ≤ pCap := by
  rfl

/-- Closedness of `feasibleFatigueSet` in `ℝ × ℝ × ℝ`. -/
theorem isClosed_feasibleFatigueSet (cSolo pLurk pSust μ eBudget pCap : ℝ) :
    IsClosed (feasibleFatigueSet cSolo pLurk pSust μ eBudget pCap) := by
  have hE_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦
      fatigueTotalEnergy pLurk q.2.2 pSust μ q.1 q.2.1) := by unfold fatigueTotalEnergy; fun_prop
  have hX_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦
      fatiguePosition cSolo q.2.2 pSust μ q.1 q.1 q.2.1) :=
    (continuous_fatiguePosition_params cSolo).comp
      (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ ↦ (q.2.2, pSust, μ, q.1, q.1, q.2.1))
  have heq : feasibleFatigueSet cSolo pLurk pSust μ eBudget pCap =
      {q | 0 ≤ q.1} ∩ {q | q.1 ≤ 1} ∩ {q | q.1 ≤ q.2.1} ∩ {q | pSust ≤ q.2.2} ∩
        {q | fatigueTotalEnergy pLurk q.2.2 pSust μ q.1 q.2.1 = eBudget} ∩
        {q | fatiguePosition cSolo q.2.2 pSust μ q.1 q.1 q.2.1 = 1} ∩ {q | q.2.2 ≤ pCap} := by
    ext q; simp only [feasibleFatigueSet, IsFeasibleFatigueStrategy, Set.mem_Icc, Set.mem_inter_iff,
      Set.mem_ofPred_eq]; tauto
  rw [heq]
  exact ((((((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst continuous_const)).inter
      (isClosed_le continuous_fst (by fun_prop))).inter
        (isClosed_le continuous_const (by fun_prop))).inter
          (isClosed_eq hE_cont continuous_const)).inter
            (isClosed_eq hX_cont continuous_const)).inter
              (isClosed_le (by fun_prop) continuous_const)

/-- Compactness of `feasibleFatigueSet` in `ℝ × ℝ × ℝ` whenever `0 < cSolo` and `0 < pSust`. -/
theorem isCompact_feasibleFatigueSet {cSolo pSust : ℝ} (hc : 0 < cSolo) (hp : 0 < pSust)
    (pLurk μ eBudget pCap : ℝ) :
    IsCompact (feasibleFatigueSet cSolo pLurk pSust μ eBudget pCap) := by
  let tBound := 1 + (cSolo / pSust) ^ ((1 : ℝ) / 3)
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc 0 tBound ×ˢ Set.Icc pSust pCap)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine hK.of_isClosed_subset (isClosed_feasibleFatigueSet cSolo pLurk pSust μ eBudget pCap) ?_
  rintro ⟨x_a, t_f, pMax⟩ ⟨⟨hxa, hxatf, hpm, _, hpos⟩, hpcap⟩
  refine ⟨hxa, ⟨hxa.1.trans hxatf, ?_⟩, hpm, hpcap⟩
  have hge := fatiguePosition_sub_ge hc hp.le hpm μ x_a hxatf
  dsimp only at hxa hxatf hpm hpos hpcap hge ⊢; rw [hpos] at hge
  have hle1 : (pSust / cSolo) ^ ((1 : ℝ) / 3) * (t_f - x_a) ≤ 1 := by linarith [hxa.1]
  have hmul := mul_le_mul_of_nonneg_right hle1
    (Real.rpow_pos_of_pos (div_pos hc hp) ((1 : ℝ) / 3)).le
  rw [mul_right_comm, rpow_div_mul_rpow_div_swap hp hc, one_mul, one_mul] at hmul
  dsimp only [tBound]; linarith [hxa.2]

/-- Risk-weighted breakaway objective `M` for a fatiguing breakaway initiated at `x_a` from peloton
index `i` with finish time `t_f`. -/
noncomputable def fatigueObjective (β pCrash : ℝ) (N : ℕ) (ω : ℝ) (i : ℕ) (x_a t_f : ℝ) : ℝ :=
  breakawayObjective β (unitTimeAhead t_f) (simpleAttackCrashProb pCrash N ω i x_a)

/-- Definitional unfolding of `fatigueObjective`. -/
theorem fatigueObjective_def (β pCrash : ℝ) (N : ℕ) (ω : ℝ) (i : ℕ) (x_a t_f : ℝ) :
    fatigueObjective β pCrash N ω i x_a t_f =
      breakawayObjective β (unitTimeAhead t_f) (simpleAttackCrashProb pCrash N ω i x_a) := by rfl

/-- Explicit affine formula for `fatigueObjective`. -/
theorem fatigueObjective_eq (β pCrash : ℝ) (N : ℕ) (ω : ℝ) (i : ℕ) (x_a t_f : ℝ) :
    fatigueObjective β pCrash N ω i x_a t_f =
      -β * (1 - t_f) + (1 - β) * simpleAttackCrashProb pCrash N ω i x_a := by
  rw [fatigueObjective_def, breakawayObjective_def, unitTimeAhead_eq]

/-- Continuity of `fatigueObjective` in `(x_a, t_f)`. -/
theorem continuous_fatigueObjective (β pCrash : ℝ) (N : ℕ) (ω : ℝ) (i : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ fatigueObjective β pCrash N ω i p.1 p.2) := by
  have hrew : (fun p : ℝ × ℝ ↦ fatigueObjective β pCrash N ω i p.1 p.2) =
      fun p : ℝ × ℝ ↦ -β * (1 - p.2) + (1 - β) * ((pCrash / (N : ℝ)) *
        (p.1 * ((1 - Real.exp (-ω * (i : ℝ))) / (1 - Real.exp (-ω))) + 1 - p.1)) := by
    ext p; rw [fatigueObjective_eq, simpleAttackCrashProb_def]
  rw [hrew]; fun_prop

/-- Global minimizer existence for the constrained three-variable fatigue breakaway problem on any
nonempty capped feasible strategy set (`0 < cSolo`, `0 < pSust`). -/
theorem exists_min_fatigueObjective {cSolo pSust : ℝ} (hc : 0 < cSolo) (hp : 0 < pSust)
    {pLurk μ eBudget pCap : ℝ}
    (hne : (feasibleFatigueSet cSolo pLurk pSust μ eBudget pCap).Nonempty)
    (β pCrash : ℝ) (N : ℕ) (ω : ℝ) (i : ℕ) :
    ∃ q_opt ∈ feasibleFatigueSet cSolo pLurk pSust μ eBudget pCap,
      IsMinOn (fun q : ℝ × ℝ × ℝ ↦ fatigueObjective β pCrash N ω i q.1 q.2.1)
        (feasibleFatigueSet cSolo pLurk pSust μ eBudget pCap) q_opt :=
  (isCompact_feasibleFatigueSet hc hp pLurk μ eBudget pCap).exists_isMinOn hne
    ((continuous_fatigueObjective β pCrash N ω i).comp
      (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1))).continuousOn

/-! ### Small-Fatigue (`μ → 0⁺`) Recovery and Large-Fatigue (`μ → +∞`) Scaling -/

private lemma tendsto_one_sub_exp_neg_mul_div_zero_right (c : ℝ) :
    Filter.Tendsto (fun μ ↦ (1 - Real.exp (-μ * c)) / μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
  have hlin : HasDerivAt (fun μ ↦ -μ * c) (-c) 0 := by
    simpa [neg_mul] using ((hasDerivAt_id' (0 : ℝ)).neg).mul_const c
  have hd : HasDerivAt (fun μ ↦ 1 - Real.exp (-μ * c)) c 0 := by
    have h := hlin.exp.const_sub 1
    have hval : -(Real.exp (-0 * c) * -c) = c := by simp
    rwa [hval] at h
  have hslope := hd.tendsto_slope_zero
  have heq : (fun t : ℝ ↦ t⁻¹ • ((1 - Real.exp (-(0 + t) * c)) - (1 - Real.exp (-0 * c)))) =
      fun μ ↦ (1 - Real.exp (-μ * c)) / μ := by ext μ; simp [smul_eq_mul, div_eq_inv_mul]
  rw [heq] at hslope
  exact hslope.mono_left (nhdsWithin_mono 0 fun _ hμ ↦ (Set.mem_Ioi.mp hμ).ne')

private lemma tendsto_exp_mul_sub_div_zero_right (a b : ℝ) :
    Filter.Tendsto (fun μ ↦ (Real.exp (μ * a) - Real.exp (μ * b)) / μ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (a - b)) := by
  have hsub := (tendsto_one_sub_exp_neg_mul_div_zero_right (-b)).sub
    (tendsto_one_sub_exp_neg_mul_div_zero_right (-a))
  have hlim : -b - -a = a - b := by ring
  rw [hlim] at hsub; refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  have hμ0 : μ ≠ 0 := (Set.mem_Ioi.mp hμ).ne'
  have h1 : -μ * -a = μ * a := by ring
  have h2 : -μ * -b = μ * b := by ring
  rw [h1, h2]; field_simp [hμ0]; ring

/-- Small-fatigue limit `μ → 0⁺` of `fatigueTotalEnergy` recovers the constant-power cumulative
energy `pLurk * t_a + pMax * (t_f - t_a)`. -/
theorem tendsto_fatigueTotalEnergy_zero_right (pLurk pMax pSust t_a t_f : ℝ) :
    Filter.Tendsto (fun μ ↦ fatigueTotalEnergy pLurk pMax pSust μ t_a t_f)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (pLurk * t_a + pMax * (t_f - t_a))) := by
  have hfrac := tendsto_one_sub_exp_neg_mul_div_zero_right (t_f - t_a)
  have hlim := (tendsto_const_nhds (x := pLurk * t_a + pSust * (t_f - t_a))).add
    (hfrac.mul (tendsto_const_nhds (x := pMax - pSust)))
  have hval : pLurk * t_a + pSust * (t_f - t_a) + (t_f - t_a) * (pMax - pSust) =
      pLurk * t_a + pMax * (t_f - t_a) := by ring
  rw [hval] at hlim
  exact hlim.congr fun μ ↦ by rw [fatigueTotalEnergy]; ring

/-- Small-fatigue limit `μ → 0⁺` of `maxAttackPowerGeneral` for `t_a < t_f` recovers
`(eBudget - pLurk * t_a) / (t_f - t_a)`. -/
theorem tendsto_maxAttackPowerGeneral_zero_right (pLurk pSust eBudget : ℝ) {t_a t_f : ℝ}
    (ht : t_a < t_f) :
    Filter.Tendsto (fun μ ↦ maxAttackPowerGeneral pLurk pSust μ eBudget t_a t_f)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((eBudget - pLurk * t_a) / (t_f - t_a))) := by
  have hden := tendsto_exp_mul_sub_div_zero_right t_f t_a
  have hexp : Continuous (fun μ ↦ Real.exp (μ * t_f)) := by fun_prop
  have hexp_lim : Filter.Tendsto (fun μ ↦ Real.exp (μ * t_f))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h0 := (hexp.continuousAt (x := 0)).tendsto
    rw [zero_mul, Real.exp_zero] at h0
    exact h0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hnum := hexp_lim.mul (tendsto_const_nhds (x := eBudget - pLurk * t_a - pSust * (t_f - t_a)))
  rw [one_mul] at hnum
  have htf_ne : t_f - t_a ≠ 0 := (sub_pos.mpr ht).ne'
  have hcomb : Filter.Tendsto
      (fun μ ↦ pSust + (Real.exp (μ * t_f) * (eBudget - pLurk * t_a - pSust * (t_f - t_a))) /
        ((Real.exp (μ * t_f) - Real.exp (μ * t_a)) / μ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (pSust + (eBudget - pLurk * t_a - pSust * (t_f - t_a)) / (t_f - t_a))) :=
    (tendsto_const_nhds (x := pSust)).add (hnum.div hden htf_ne)
  have hval : pSust + (eBudget - pLurk * t_a - pSust * (t_f - t_a)) / (t_f - t_a) =
      (eBudget - pLurk * t_a) / (t_f - t_a) := by field_simp [htf_ne]; ring
  rw [hval] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  have hμ0 : μ ≠ 0 := (Set.mem_Ioi.mp hμ).ne'
  rw [maxAttackPowerGeneral]
  set Ef := Real.exp (μ * t_f); set Ea := Real.exp (μ * t_a)
  have hsub_ne : Ef - Ea ≠ 0 := exp_mul_sub_ne_zero hμ0 ht.ne
  field_simp [hμ0, hsub_ne]

/-- Small-fatigue limit `μ → 0⁺` of `maxAttackPowerTimeDep` for `x_a < t_f` recovers
`(eBudget - pSust * x_a) / (t_f - x_a)`. -/
theorem tendsto_maxAttackPowerTimeDep_zero_right (pSust eBudget : ℝ) {x_a t_f : ℝ}
    (hx : x_a < t_f) :
    Filter.Tendsto (fun μ ↦ maxAttackPowerTimeDep pSust μ eBudget x_a t_f)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((eBudget - pSust * x_a) / (t_f - x_a))) := by
  simpa only [maxAttackPowerGeneral_same_lurk] using
    tendsto_maxAttackPowerGeneral_zero_right pSust pSust eBudget hx

/-- At zero fatigue (`μ = 0`), `fatiguePosition` evaluates to
`x_a + (pMax / cSolo)^(1/3) * (t - t_a)` when `0 ≤ cSolo` and `0 ≤ pMax`. -/
theorem fatiguePosition_zero_fatigue {cSolo pMax : ℝ} (hc : 0 ≤ cSolo) (hpm : 0 ≤ pMax)
    (pSust x_a t_a t : ℝ) :
    fatiguePosition cSolo pMax pSust 0 x_a t_a t =
      x_a + (pMax / cSolo) ^ ((1 : ℝ) / 3) * (t - t_a) := by
  rw [fatiguePosition]
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, add_sub_cancel,
    intervalIntegral.integral_const, smul_eq_mul]
  rw [Real.div_rpow hpm hc]; ring

/-- Small-fatigue limit `μ → 0⁺` of `fatiguePosition` recovers
`x_a + (pMax / cSolo)^(1/3) * (t - t_a)`. -/
theorem tendsto_fatiguePosition_zero_right {cSolo pMax : ℝ} (hc : 0 ≤ cSolo) (hpm : 0 ≤ pMax)
    (pSust x_a t_a t : ℝ) :
    Filter.Tendsto (fun μ ↦ fatiguePosition cSolo pMax pSust μ x_a t_a t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (x_a + (pMax / cSolo) ^ ((1 : ℝ) / 3) * (t - t_a))) := by
  have hcont : Continuous (fun μ ↦ fatiguePosition cSolo pMax pSust μ x_a t_a t) :=
    (continuous_fatiguePosition_params cSolo).comp
      (by fun_prop : Continuous fun μ : ℝ ↦ (pMax, pSust, μ, x_a, t_a, t))
  rw [← fatiguePosition_zero_fatigue hc hpm pSust x_a t_a t]
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- At zero fatigue (`μ = 0`), `fatigueFinishTime` equals
`x_a + (1 - x_a) * (cSolo / pMax)^(1/3)` for `x_a ∈ [0, 1)`, `0 < cSolo`, and `0 < pSust ≤ pMax`. -/
theorem fatigueFinishTime_zero_fatigue {x_a cSolo pMax pSust : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (hpm : pSust ≤ pMax) :
    fatigueFinishTime cSolo pMax pSust 0 x_a =
      x_a + (1 - x_a) * (cSolo / pMax) ^ ((1 : ℝ) / 3) := by
  have hpMax : 0 < pMax := hp.trans_le hpm
  rw [fatigueFinishTime_eq_iff hx hc hp hpm 0, fatiguePosition_zero_fatigue hc.le hpMax.le,
    rpow_div_step_cancel hpMax hc]; ring

/-- Small-fatigue limit `μ → 0⁺` of `fatigueFinishTime` recovers
`x_a + (1 - x_a) * (cSolo / pMax)^(1/3)`. -/
theorem tendsto_fatigueFinishTime_zero_right {x_a cSolo pMax pSust : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (hpm : pSust ≤ pMax) :
    Filter.Tendsto (fun μ ↦ fatigueFinishTime cSolo pMax pSust μ x_a)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (x_a + (1 - x_a) * (cSolo / pMax) ^ ((1 : ℝ) / 3))) := by
  let t₀ := x_a + (1 - x_a) * (cSolo / pMax) ^ ((1 : ℝ) / 3)
  rw [Metric.tendsto_nhds]; intro ε hε
  have hF_t0 : fatiguePosition cSolo pMax pSust 0 x_a x_a t₀ = 1 := by
    dsimp only [t₀]; rw [← fatigueFinishTime_zero_fatigue hx hc hp hpm]
    exact fatiguePosition_fatigueFinishTime hx hc hp hpm 0
  have hcont_hi : Continuous (fun μ ↦ fatiguePosition cSolo pMax pSust μ x_a x_a (t₀ + ε / 2)) :=
    (continuous_fatiguePosition_params cSolo).comp
      (by fun_prop : Continuous fun μ : ℝ ↦ (pMax, pSust, μ, x_a, x_a, t₀ + ε / 2))
  have hev_hi := ((tendsto_order.mp (hcont_hi.continuousAt (x := 0)).tendsto).1 1
    (hF_t0 ▸ fatiguePosition_strictMono hc hp hpm 0 x_a x_a (by linarith))).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  filter_upwards [self_mem_nhdsWithin, hev_hi] with μ hμ hhi
  rw [Set.mem_Ioi] at hμ
  have hge := fatigueFinishTime_ge hx hc hp hpm hμ.le
  have hlt := (fatigueFinishTime_lt_iff hx hc hp hpm μ (t₀ + ε / 2)).mpr hhi
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Large-fatigue asymptotic slope: as `μ → +∞` with `x_a < t_f`,
`maxAttackPowerTimeDep pSust μ eBudget x_a t_f / μ → eBudget - pSust * t_f`. -/
theorem tendsto_maxAttackPowerTimeDep_div_mu_atTop (pSust eBudget : ℝ) {x_a t_f : ℝ}
    (hx : x_a < t_f) :
    Filter.Tendsto (fun μ ↦ maxAttackPowerTimeDep pSust μ eBudget x_a t_f / μ)
      Filter.atTop (nhds (eBudget - pSust * t_f)) := by
  have hden : Filter.Tendsto (fun μ ↦ 1 - Real.exp (-μ * (t_f - x_a))) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_exp_neg_mul_const_atTop (sub_pos.mpr hx))
  have hp_div := (tendsto_const_nhds (x := pSust)).div_atTop Filter.tendsto_id
  have hcomb : Filter.Tendsto
      (fun μ ↦ pSust / μ + (eBudget - pSust * t_f) / (1 - Real.exp (-μ * (t_f - x_a))))
      Filter.atTop (nhds (0 + (eBudget - pSust * t_f) / 1)) :=
    hp_div.add ((tendsto_const_nhds (x := eBudget - pSust * t_f)).div hden one_ne_zero)
  rw [div_one, zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with μ hμ
  rw [Set.mem_Ioi] at hμ
  rw [one_sub_exp_neg_mul_sub_eq, maxAttackPowerTimeDep]
  set Ef := Real.exp (μ * t_f); set Ea := Real.exp (μ * x_a)
  have hden_ne : Ef - Ea ≠ 0 := exp_mul_sub_ne_zero hμ.ne' hx.ne
  field_simp [hμ.ne', Real.exp_ne_zero (μ * t_f), hden_ne]

/-- Large-fatigue linear upper bound `maxAttackPowerTimeDep = O(μ)` as `μ → +∞` for `x_a < t_f`. -/
theorem isBigO_maxAttackPowerTimeDep_atTop (pSust eBudget : ℝ) {x_a t_f : ℝ} (hx : x_a < t_f) :
    Asymptotics.IsBigO Filter.atTop
      (fun μ ↦ maxAttackPowerTimeDep pSust μ eBudget x_a t_f) id := by
  let L := eBudget - pSust * t_f
  have hev := Metric.tendsto_nhds.mp (tendsto_maxAttackPowerTimeDep_div_mu_atTop pSust eBudget hx)
    1 zero_lt_one
  refine Asymptotics.IsBigO.of_bound (‖L‖ + 1) ?_
  filter_upwards [Filter.Ici_mem_atTop (1 : ℝ), hev] with μ hμ1 hdist
  have hμ_pos : 0 < μ := zero_lt_one.trans_le (Set.mem_Ici.mp hμ1)
  have hnorm_quot : ‖maxAttackPowerTimeDep pSust μ eBudget x_a t_f / μ‖ ≤ ‖L‖ + 1 := by
    have htri := norm_sub_norm_le (maxAttackPowerTimeDep pSust μ eBudget x_a t_f / μ) L
    rw [dist_eq_norm] at hdist; linarith
  have hmul := mul_le_mul_of_nonneg_right hnorm_quot (norm_nonneg (id μ))
  rwa [id_eq, norm_div, div_mul_cancel₀ _ (norm_pos_iff.mpr hμ_pos.ne').ne'] at hmul

/-- Sharp linear scaling `maxAttackPowerTimeDep = Θ(μ)` as `μ → +∞` whenever `x_a < t_f` and
`pSust * t_f ≠ eBudget`. -/
theorem isTheta_maxAttackPowerTimeDep_atTop (pSust eBudget : ℝ) {x_a t_f : ℝ}
    (hx : x_a < t_f) (hne : pSust * t_f ≠ eBudget) :
    Asymptotics.IsTheta Filter.atTop
      (fun μ ↦ maxAttackPowerTimeDep pSust μ eBudget x_a t_f) id := by
  refine ⟨isBigO_maxAttackPowerTimeDep_atTop pSust eBudget hx, ?_⟩
  let L := eBudget - pSust * t_f
  have hL_pos : 0 < ‖L‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hev := Metric.tendsto_nhds.mp (tendsto_maxAttackPowerTimeDep_div_mu_atTop pSust eBudget hx)
    (‖L‖ / 2) (half_pos hL_pos)
  refine Asymptotics.IsBigO.of_bound (2 / ‖L‖) ?_
  filter_upwards [Filter.Ici_mem_atTop (1 : ℝ), hev] with μ hμ1 hdist
  have hμ_pos : 0 < μ := zero_lt_one.trans_le (Set.mem_Ici.mp hμ1)
  have hlow : ‖L‖ / 2 ≤ ‖maxAttackPowerTimeDep pSust μ eBudget x_a t_f / μ‖ := by
    have htri := norm_sub_norm_le L (maxAttackPowerTimeDep pSust μ eBudget x_a t_f / μ)
    rw [dist_comm, dist_eq_norm] at hdist; linarith
  have hmul := mul_le_mul_of_nonneg_right hlow (norm_nonneg μ)
  rw [norm_div, div_mul_cancel₀ _ (norm_pos_iff.mpr hμ_pos.ne').ne'] at hmul
  have h1 : ‖id μ‖ = (2 / ‖L‖) * (‖L‖ / 2 * ‖μ‖) := by rw [id_eq]; field_simp [hL_pos.ne']
  rw [h1]; exact mul_le_mul_of_nonneg_left hmul (by positivity)

/-- Divergence `maxAttackPowerTimeDep → +∞` as `μ → +∞` when `x_a < t_f` and
`pSust * t_f < eBudget`. -/
theorem tendsto_maxAttackPowerTimeDep_atTop {pSust eBudget x_a t_f : ℝ}
    (hx : x_a < t_f) (he : pSust * t_f < eBudget) :
    Filter.Tendsto (fun μ ↦ maxAttackPowerTimeDep pSust μ eBudget x_a t_f)
      Filter.atTop Filter.atTop := by
  have hmul := Filter.Tendsto.atTop_mul_pos (sub_pos.mpr he) Filter.tendsto_id
    (tendsto_maxAttackPowerTimeDep_div_mu_atTop pSust eBudget hx)
  refine hmul.congr' ?_
  filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with μ hμ
  exact mul_div_cancel₀ _ (Set.mem_Ioi.mp hμ).ne'

/-- Large-fatigue limit of `fatiguePosition` as `μ → +∞` for fixed `pMax ≥ pSust ≥ 0`, `0 < cSolo`,
and `t_a ≤ t`: converges to `x_a + (pSust / cSolo)^(1/3) * (t - t_a)`. -/
theorem tendsto_fatiguePosition_atTop {cSolo pMax pSust : ℝ} (hc : 0 < cSolo) (hp : 0 ≤ pSust)
    (hpm : pSust ≤ pMax) (x_a : ℝ) {t_a t : ℝ} (ht : t_a ≤ t) :
    Filter.Tendsto (fun μ ↦ fatiguePosition cSolo pMax pSust μ x_a t_a t)
      Filter.atTop (nhds (x_a + (pSust / cSolo) ^ ((1 : ℝ) / 3) * (t - t_a))) := by
  let F : ℝ → ℝ → ℝ := fun μ τ ↦
    (pSust + (pMax - pSust) * Real.exp (-μ * (τ - t_a))) ^ ((1 : ℝ) / 3)
  have hdct : Filter.Tendsto (fun μ ↦ ∫ τ in t_a..t, F μ τ) Filter.atTop
      (nhds (∫ _ in t_a..t, pSust ^ ((1 : ℝ) / 3))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := MeasureTheory.volume) (fun _ ↦ pMax ^ ((1 : ℝ) / 3)) ?_ ?_ intervalIntegrable_const ?_
    · exact Filter.Eventually.of_forall fun μ ↦
        (continuous_fatigueIntegrand pMax pSust μ t_a).aestronglyMeasurable
    · filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with μ hμ
      rw [Set.mem_Ici] at hμ; refine MeasureTheory.ae_of_all _ fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le ht] at hτ
      have hu_nn : 0 ≤ pSust + (pMax - pSust) * Real.exp (-μ * (τ - t_a)) := by
        have hexp := Real.exp_pos (-μ * (τ - t_a)); nlinarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hu_nn ((1 : ℝ) / 3))]
      have hexp_le : Real.exp (-μ * (τ - t_a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hτ.1])
      exact Real.rpow_le_rpow hu_nn (by nlinarith) (by norm_num)
    · refine MeasureTheory.ae_of_all _ fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le ht] at hτ
      have hu := (tendsto_const_nhds (x := pSust)).add
        ((tendsto_const_nhds (x := pMax - pSust)).mul
          (tendsto_exp_neg_mul_const_atTop (sub_pos.mpr hτ.1)))
      rw [mul_zero, add_zero] at hu
      exact (Real.continuous_rpow_const
        (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)).continuousAt.tendsto.comp hu
  rw [intervalIntegral.integral_const, smul_eq_mul] at hdct
  have hcomb := (tendsto_const_nhds (x := x_a)).add
    ((tendsto_const_nhds (x := 1 / cSolo ^ ((1 : ℝ) / 3))).mul hdct)
  have hval : x_a + 1 / cSolo ^ ((1 : ℝ) / 3) * ((t - t_a) * pSust ^ ((1 : ℝ) / 3)) =
      x_a + (pSust / cSolo) ^ ((1 : ℝ) / 3) * (t - t_a) := by rw [Real.div_rpow hp hc.le]; ring
  rwa [hval] at hcomb

/-- Large-fatigue limit of `fatigueFinishTime` as `μ → +∞` for fixed `pMax ≥ pSust > 0`,
`0 < cSolo`, and `x_a ∈ [0, 1)`: converges to `x_a + (1 - x_a) * (cSolo / pSust)^(1/3)`. -/
theorem tendsto_fatigueFinishTime_atTop {x_a cSolo pMax pSust : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (hpm : pSust ≤ pMax) :
    Filter.Tendsto (fun μ ↦ fatigueFinishTime cSolo pMax pSust μ x_a)
      Filter.atTop (nhds (x_a + (1 - x_a) * (cSolo / pSust) ^ ((1 : ℝ) / 3))) := by
  let tHi := x_a + (1 - x_a) * (cSolo / pSust) ^ ((1 : ℝ) / 3)
  rw [Metric.tendsto_nhds]; intro ε hε
  let tMid := max x_a (tHi - ε / 2)
  have hxa_lt_hi : x_a < tHi := by
    dsimp only [tHi]
    linarith [mul_pos (sub_pos.mpr hx.2) (Real.rpow_pos_of_pos (div_pos hc hp) ((1 : ℝ) / 3))]
  have htMid_lt : tMid < tHi := max_lt hxa_lt_hi (by linarith)
  have hlim_lt : x_a + (pSust / cSolo) ^ ((1 : ℝ) / 3) * (tMid - x_a) < 1 := by
    have hmul := mul_lt_mul_of_pos_left (by linarith : tMid - x_a < tHi - x_a)
      (Real.rpow_pos_of_pos (div_pos hp hc) ((1 : ℝ) / 3))
    rw [rpow_div_step_cancel hp hc] at hmul; linarith
  have hev_lt := (tendsto_order.mp
    (tendsto_fatiguePosition_atTop hc hp.le hpm x_a (le_max_left _ _))).2 1 hlim_lt
  filter_upwards [hev_lt] with μ hlt
  have hgt := (lt_fatigueFinishTime_iff hx hc hp hpm μ tMid).mpr hlt
  have hle := fatigueFinishTime_le hx hc hp hpm μ
  have hge_sub : tHi - ε / 2 ≤ tMid := le_max_right _ _
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Fixed-power early-attack failure at large fatigue: when `pSust < cSolo`, any fixed `pMax` and
`x_a ∈ [0, 1)` eventually finishes strictly after the peloton (`1 < fatigueFinishTime`) as
`μ → +∞`. -/
theorem eventually_one_lt_fatigueFinishTime_atTop {x_a cSolo pMax pSust : ℝ}
    (hx : x_a ∈ Set.Ico 0 1) (hc : 0 < cSolo) (hp : 0 < pSust) (hsc : pSust < cSolo)
    (hpm : pSust ≤ pMax) :
    ∀ᶠ μ in Filter.atTop, 1 < fatigueFinishTime cSolo pMax pSust μ x_a := by
  have hrpow_gt : 1 < (cSolo / pSust) ^ ((1 : ℝ) / 3) := by
    simpa using Real.rpow_lt_rpow zero_le_one ((one_lt_div hp).mpr hsc)
      (by norm_num : (0 : ℝ) < (1 : ℝ) / 3)
  have hlim_gt : 1 < x_a + (1 - x_a) * (cSolo / pSust) ^ ((1 : ℝ) / 3) := by
    linarith [lt_mul_of_one_lt_right (sub_pos.mpr hx.2) hrpow_gt]
  exact (tendsto_order.mp (tendsto_fatigueFinishTime_atTop hx hc hp hpm)).1 1 hlim_gt

/-! ### Concrete Intended-Domain Benchmark Verification -/

private lemma fatigueFinishTime_benchmark_le :
    fatigueFinishTime (143 / 100) 5 (46 / 100) 1 (4 / 5) ≤ 29 / 30 := by
  have hx : (4 / 5 : ℝ) ∈ Set.Ico 0 1 := ⟨by norm_num, by norm_num⟩
  rw [fatigueFinishTime_le_iff hx (by norm_num) (by norm_num) (by norm_num) 1, fatiguePosition]
  have hint : IntervalIntegrable _ MeasureTheory.volume (4 / 5) (29 / 30) :=
    (continuous_fatigueIntegrand 5 (46 / 100) 1 (4 / 5)).intervalIntegrable (4 / 5) (29 / 30)
  let cLo := (6 / 5 : ℝ) * (143 / 100 : ℝ) ^ ((1 : ℝ) / 3)
  have hmono : ∫ _ in (4 / 5 : ℝ)..(29 / 30), cLo ≤
      ∫ τ in (4 / 5 : ℝ)..(29 / 30),
        ((46 / 100 : ℝ) + (5 - 46 / 100) * Real.exp (-1 * (τ - 4 / 5))) ^ ((1 : ℝ) / 3) := by
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hint
      fun τ hτ ↦ ?_
    have hexp_ge : (5 / 6 : ℝ) ≤ Real.exp (-1 * (τ - 4 / 5)) :=
      (by linarith [Real.add_one_le_exp (-1 / 6 : ℝ)] : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6)).trans
        (Real.exp_le_exp.mpr (by linarith [(Set.mem_Icc.mp hτ).2]))
    have hcube : cLo ^ 3 ≤ (46 / 100 : ℝ) + (5 - 46 / 100) * Real.exp (-1 * (τ - 4 / 5)) := by
      dsimp only [cLo]
      rw [mul_pow, rpow_one_third_cubed_aux (by norm_num : (0 : ℝ) ≤ 143 / 100)]; linarith
    have hcLo_nn : 0 ≤ cLo := by dsimp only [cLo]; positivity
    have hr := Real.rpow_le_rpow (pow_nonneg hcLo_nn 3) hcube (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
    have hlhs_eq : (cLo ^ 3) ^ ((1 : ℝ) / 3) = cLo := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hcLo_nn]; norm_num
    rwa [hlhs_eq] at hr
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hc_pos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 143 / 100) ((1 : ℝ) / 3)
  have hmul := mul_le_mul_of_nonneg_left hmono (one_div_pos.mpr hc_pos).le
  have hlhs_one : 1 / (143 / 100 : ℝ) ^ ((1 : ℝ) / 3) * ((29 / 30 - 4 / 5) * cLo) = 1 / 5 := by
    dsimp only [cLo]; field_simp [hc_pos.ne']; ring
  linarith

/-- Intended-domain benchmark verification on the paper's parameter set (`N = 75`, `i = 5`,
`C_{d,1} = 1.43`, `P_s = P_l = C_{d,i} = 0.46`, `μ = 1`, `E* = 1.25`, `ω = 0.5`, `P(C) = 2`):
verifies positive finish-time advantage at `(x_a, P_max) = (4 / 5, 5)`, strict degradation relative
to the endurance `μ = 0` rider, non-vacuous winning inhabitance of `feasibleFatigueSet` at exact
budget `E* = 5 / 4`, and global minimum attainment of `fatigueObjective`. -/
theorem fatigueBreakaway_paper_benchmark (β : ℝ) :
    let tFatigue := fatigueFinishTime (143 / 100) 5 (46 / 100) 1 (4 / 5)
    let tEndurance := fatigueFinishTime (143 / 100) 5 (46 / 100) 0 (4 / 5)
    tFatigue < 1 ∧ 0 < unitTimeAhead tFatigue ∧ tEndurance < tFatigue ∧
      (∃ t_f pMax,
        ((4 / 5 : ℝ), t_f, pMax) ∈
          feasibleFatigueSet (143 / 100) (46 / 100) (46 / 100) 1 (5 / 4) 20 ∧ t_f < 1) ∧
      (∃ q_opt ∈ feasibleFatigueSet (143 / 100) (46 / 100) (46 / 100) 1 (5 / 4) 20,
        IsMinOn (fun q : ℝ × ℝ × ℝ ↦ fatigueObjective β 2 75 (1 / 2) 5 q.1 q.2.1)
          (feasibleFatigueSet (143 / 100) (46 / 100) (46 / 100) 1 (5 / 4) 20) q_opt) := by
  intro tFatigue tEndurance
  have hx : (4 / 5 : ℝ) ∈ Set.Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have htle : tFatigue ≤ 29 / 30 := fatigueFinishTime_benchmark_le
  have htlt1 : tFatigue < 1 := htle.trans_lt (by norm_num)
  have hadv : 0 < unitTimeAhead tFatigue := by rw [unitTimeAhead_eq]; linarith
  have hend_lt : tEndurance < tFatigue :=
    fatigueFinishTime_strictMono_mu hx (by norm_num) (by norm_num) (by norm_num) zero_lt_one
  let E : ℝ → ℝ := fun p ↦ fatigueTotalEnergy (46 / 100) p (46 / 100) 1 (4 / 5)
    (fatigueFinishTime (143 / 100) p (46 / 100) 1 (4 / 5))
  have htf_cont : ContinuousOn
      (fun p ↦ fatigueFinishTime (143 / 100) p (46 / 100) 1 (4 / 5)) (Set.Icc 5 20) :=
    (continuousOn_fatigueFinishTime_pMax hx (by norm_num) (by norm_num) 1).mono fun p hp ↦ by
      rw [Set.mem_Ici]; linarith [hp.1]
  have hE_cont : ContinuousOn E (Set.Icc 5 20) := by
    have hrew : E = fun p ↦ (46 / 100 : ℝ) * (4 / 5) +
        (46 / 100) * (fatigueFinishTime (143 / 100) p (46 / 100) 1 (4 / 5) - 4 / 5) +
        (1 / 1) * (1 - Real.exp (-1 *
          (fatigueFinishTime (143 / 100) p (46 / 100) 1 (4 / 5) - 4 / 5))) * (p - 46 / 100) := rfl
    rw [hrew]
    exact (continuousOn_const.add (continuousOn_const.mul (htf_cont.sub continuousOn_const))).add
      ((continuousOn_const.mul (continuousOn_const.sub
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (htf_cont.sub continuousOn_const))))).mul
            (continuousOn_id.sub continuousOn_const))
  have hE5_le : E 5 ≤ 5 / 4 := by
    change 46 / 100 * (4 / 5) + 46 / 100 * (tFatigue - 4 / 5) +
      1 / 1 * (1 - Real.exp (-1 * (tFatigue - 4 / 5))) * (5 - 46 / 100) ≤ 5 / 4
    have hexp_bound : 1 - Real.exp (-1 * (tFatigue - 4 / 5)) ≤ tFatigue - 4 / 5 := by
      linarith [Real.add_one_le_exp (-1 * (tFatigue - 4 / 5))]
    nlinarith [htle]
  have hE20_ge : (5 / 4 : ℝ) ≤ E 20 := by
    let t20 := fatigueFinishTime (143 / 100) 20 (46 / 100) 1 (4 / 5)
    change 5 / 4 ≤ 46 / 100 * (4 / 5) + 46 / 100 * (t20 - 4 / 5) +
      1 / 1 * (1 - Real.exp (-1 * (t20 - 4 / 5))) * (20 - 46 / 100)
    have ht20_ge_bound : (4 / 5 : ℝ) + (1 - 4 / 5) * ((143 / 100 : ℝ) / 20) ^ ((1 : ℝ) / 3) ≤
        t20 := fatigueFinishTime_ge (cSolo := 143 / 100) (pMax := 20) (pSust := 46 / 100) (μ := 1)
          hx (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hrpow_ge : (2 / 5 : ℝ) ≤ ((143 / 100 : ℝ) / 20) ^ ((1 : ℝ) / 3) := by
      have hr := Real.rpow_le_rpow (by norm_num)
        (by norm_num : (2 / 5 : ℝ) ^ 3 ≤ (143 / 100) / 20) (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
      have hlhs : ((2 / 5 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = 2 / 5 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rwa [hlhs] at hr
    have hexp_le : Real.exp (-1 * (t20 - 4 / 5)) ≤ 25 / 27 := by
      have h1 : Real.exp (-1 * (t20 - 4 / 5)) ≤ Real.exp (-(2 / 25 : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h2 : (27 / 25 : ℝ) ≤ Real.exp (2 / 25) := by linarith [Real.add_one_le_exp (2 / 25 : ℝ)]
      exact h1.trans ((Real.exp_neg (2 / 25 : ℝ)).symm ▸
        (inv_anti₀ (by norm_num) h2).trans_eq (by norm_num))
    nlinarith
  rcases intermediate_value_Icc (by norm_num : (5 : ℝ) ≤ 20) hE_cont ⟨hE5_le, hE20_ge⟩ with
    ⟨pStar, hpStar, hE_star⟩
  let tStar := fatigueFinishTime (143 / 100) pStar (46 / 100) 1 (4 / 5)
  have htStar_le : tStar ≤ tFatigue := by
    rcases eq_or_lt_of_le hpStar.1 with rfl | hlt
    · exact le_rfl
    · exact (fatigueFinishTime_strictAnti_pMax hx (by norm_num) (by norm_num)
        (by norm_num) hlt 1).le
  have hmem_star : ((4 / 5 : ℝ), tStar, pStar) ∈
      feasibleFatigueSet (143 / 100) (46 / 100) (46 / 100) 1 (5 / 4) 20 :=
    ⟨⟨⟨by norm_num, by norm_num⟩,
      (fatigueFinishTime_gt_attack hx (by norm_num) (by norm_num) (by linarith [hpStar.1]) 1).le,
      by linarith [hpStar.1], hE_star,
      fatiguePosition_fatigueFinishTime hx (by norm_num) (by norm_num)
        (by linarith [hpStar.1]) 1⟩, hpStar.2⟩
  exact ⟨htlt1, hadv, hend_lt, ⟨tStar, pStar, hmem_star, htStar_le.trans_lt htlt1⟩,
    exists_min_fatigueObjective (by norm_num) (by norm_num) ⟨_, hmem_star⟩ β 2 75 (1 / 2) 5⟩

end Papers.arxiv_2507_02992
