module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Jafarimoghaddam, Manuel Soler, María
   Cerezo-Magaña, "A Surrogate Framework for General Cruise-Phase Optimization of Commercial
   Aircraft", arXiv:2509.00972, https://arxiv.org/abs/2509.00972. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2509_00972.SurrogateHamiltonian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Minimum-Fuel Cruise Problem: Mass Costate Bounds and Strict Convexity

Formalization of the minimum-fuel special case of the quasi-steady surrogate cruise problem
and its mass-costate ODE under standard Lean axioms. Main declarations cover the closed-form
mass costate (`massCostateSol`), Carathéodory `L∞` and classical well-posedness and bounds
(`massCostate_theorem`), minimum-fuel Hamiltonian splitting and second-derivative strict convexity
(`minFuelP`, `minFuel_theorem`), and commercial cruise witnesses (`minFuel_witness_massCostate`,
`minFuel_witness_convexity`).
-/

public section

namespace Papers.arxiv_2509_00972

open Filter MeasureTheory Set Topology

/-! ### Mass costate Carathéodory and classical ODE -/

/-- Closed-form mass costate trajectory `λ_m(t) = -exp(-∫ s in t..tf, a s)`. -/
noncomputable def massCostateSol (a : ℝ → ℝ) (tf t : ℝ) : ℝ := -Real.exp (-∫ s in t..tf, a s)

/-- Definitional unfolding of `massCostateSol`. -/
theorem massCostateSol_def (a : ℝ → ℝ) (tf : ℝ) :
    massCostateSol a tf = fun t ↦ -Real.exp (-∫ s in t..tf, a s) := by rfl

/-- Pointwise evaluation of `massCostateSol`. -/
@[simp] theorem massCostateSol_apply (a : ℝ → ℝ) (tf t : ℝ) :
    massCostateSol a tf t = -Real.exp (-∫ s in t..tf, a s) := by rfl

/-- Terminal value `massCostateSol a tf tf = -1`. -/
theorem massCostateSol_terminal (a : ℝ → ℝ) (tf : ℝ) : massCostateSol a tf tf = -1 := by
  simp only [massCostateSol_apply, intervalIntegral.integral_same, neg_zero, Real.exp_zero]

/-- Strict negativity of `massCostateSol a tf t`. -/
theorem massCostateSol_neg (a : ℝ → ℝ) (tf t : ℝ) : massCostateSol a tf t < 0 := by
  simp only [massCostateSol_apply, neg_lt_zero, Real.exp_pos]

private lemma abs_le_max_abs {x amin amax : ℝ} (h : amin ≤ x ∧ x ≤ amax) :
    |x| ≤ max |amin| |amax| :=
  abs_le.mpr ⟨(by linarith [neg_abs_le amin, le_max_left |amin| |amax|] :
    -max |amin| |amax| ≤ amin).trans h.1, h.2.trans ((le_abs_self amax).trans (le_max_right _ _))⟩

/-- Carathéodory-Lipschitz condition for `dλ_m/dt = a(t) λ_m` via
`ODE.isCaratheodoryLipschitzOn_linear`. -/
theorem massCostate_isCaratheodoryLipschitzOn_linear {a : ℝ → ℝ} {tf : ℝ} (htf : 0 ≤ tf)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc 0 tf)))
    (ha_int : IntegrableOn a (Icc 0 tf)) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ a t * x) 0 tf
      (fun t ↦ ‖a t • ContinuousLinearMap.id ℝ ℝ‖) := by
  have hA_meas : AEStronglyMeasurable (fun t ↦ a t • ContinuousLinearMap.id ℝ ℝ)
      (volume.restrict (Icc 0 tf)) := (continuous_id.smul continuous_const :
    Continuous fun c : ℝ ↦ c • ContinuousLinearMap.id ℝ ℝ).comp_aestronglyMeasurable ha_meas
  have hA_int : IntegrableOn (fun t ↦ ‖a t • ContinuousLinearMap.id ℝ ℝ‖) (Icc 0 tf) :=
    ha_int.norm.mono' hA_meas.norm <| Eventually.of_forall fun t ↦ by
      simp [norm_smul, ContinuousLinearMap.norm_id]
  simpa [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, add_zero] using
    ODE.isCaratheodoryLipschitzOn_linear (g := fun _ ↦ (0 : ℝ)) htf hA_meas hA_int
      (integrableOn_zero (μ := volume))

/-- `dλ_m/dt = a(t) λ_m` is `L¹`-Carathéodory-Lipschitz on `[0, tf]` with weight
`max |amin| |amax|`. -/
theorem massCostateCaratheodory {a : ℝ → ℝ} {tf amin amax : ℝ} (htf : 0 ≤ tf)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc 0 tf)))
    (ha_bound : ∀ᵐ t ∂volume.restrict (Icc 0 tf), amin ≤ a t ∧ a t ≤ amax) :
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ a t * x) 0 tf (fun _ ↦ max |amin| |amax|) := by
  refine ⟨htf, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ le_trans (abs_nonneg amin) (le_max_left _ _),
    fun x ↦ ha_meas.mul_const x,
    by simpa only [mul_zero] using integrableOn_zero (μ := volume), ?_⟩
  filter_upwards [ha_bound] with t ht x y
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_le_max_abs ht) (abs_nonneg _)

private lemma massCostateSol_eq_primitive {a : ℝ → ℝ} {tf t : ℝ} (htf : 0 ≤ tf)
    (ha_int : IntegrableOn a (Icc 0 tf)) (ht : t ∈ Icc 0 tf) :
    massCostateSol a tf t = -Real.exp ((∫ s in 0..t, a s) - ∫ s in 0..tf, a s) := by
  have ha_i := (intervalIntegrable_iff_integrableOn_Icc_of_le htf).mpr ha_int
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (ha_i.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le htf ▸ ht)))
    (ha_i.mono_set (uIcc_subset_uIcc (uIcc_of_le htf ▸ ht) right_mem_uIcc))
  rw [massCostateSol_apply]; congr 2; linarith

/-- Continuity of `massCostateSol a tf` on `[0, tf]` whenever `a ∈ L¹([0, tf])`. -/
theorem continuousOn_massCostateSol {a : ℝ → ℝ} {tf : ℝ} (htf : 0 ≤ tf)
    (ha_int : IntegrableOn a (Icc 0 tf)) : ContinuousOn (massCostateSol a tf) (Icc 0 tf) := by
  have hprim : ContinuousOn (fun t ↦ ∫ s in 0..t, a s) (Icc 0 tf) := by
    have h := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le htf ▸ ha_int)
    rwa [uIcc_of_le htf] at h
  exact ((Real.continuous_exp.comp_continuousOn (hprim.sub continuousOn_const)).neg).congr
    fun t ht ↦ massCostateSol_eq_primitive htf ha_int ht

/-- Absolute continuity and a.e. differentiability of `massCostateSol a tf` on `[0, tf]`. -/
theorem massCostateSol_ac_and_ae_hasDerivAt {a : ℝ → ℝ} {tf : ℝ} (htf : 0 ≤ tf)
    (ha_int : IntegrableOn a (Icc 0 tf)) :
    AbsolutelyContinuousOnInterval (massCostateSol a tf) 0 tf ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 tf),
        HasDerivAt (massCostateSol a tf) (a t * massCostateSol a tf t) t := by
  have ha_i := (intervalIntegrable_iff_integrableOn_Icc_of_le htf).mpr ha_int
  let C : ℝ := ∫ s in 0..tf, a s
  let M : ℝ → ℝ := fun t ↦ -Real.exp ((∫ s in 0..t, a s) - C)
  have hM_ac : AbsolutelyContinuousOnInterval M 0 tf :=
    (ha_i.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).comp_of_contDiffAt
      (φ := fun r ↦ -Real.exp (r - C))
      fun _ _ ↦ (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)).neg.contDiffAt
  refine ⟨hM_ac.congr fun t ht ↦
    (massCostateSol_eq_primitive htf ha_int (uIcc_of_le htf ▸ ht)).symm, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have hnetf : ∀ᵐ t : ℝ, t ≠ tf := by simp [ae_iff, measure_singleton]
  filter_upwards [ha_i.ae_hasDerivAt_integral, hne0, hnetf] with t hFt ht0 httf ht
  have hM_deriv : HasDerivAt M (a t * M t) t :=
    ((((hFt (uIcc_of_le htf ▸ ht) 0 left_mem_uIcc).sub_const C).exp).neg).congr_deriv
      (by dsimp only [M]; ring)
  have hcongr : M =ᶠ[𝓝 t] massCostateSol a tf :=
    Filter.eventually_of_mem (Ioo_mem_nhds (ht.1.lt_of_ne' ht0) (ht.2.lt_of_ne httf))
      fun s hs ↦ (massCostateSol_eq_primitive htf ha_int (Ioo_subset_Icc_self hs)).symm
  simpa only [M, C, ← massCostateSol_eq_primitive htf ha_int ht] using
    hM_deriv.congr_of_eventuallyEq hcongr.symm

/-- `massCostateSol a tf` satisfies `λ_m(t) = -1 - ∫ s in t..tf, a(s) λ_m(s)` on `[0, tf]`. -/
theorem massCostateSol_eq_sub_intervalIntegral {a : ℝ → ℝ} {tf : ℝ} (htf : 0 ≤ tf)
    (ha_int : IntegrableOn a (Icc 0 tf)) :
    ∀ t ∈ Icc 0 tf, massCostateSol a tf t = -1 - ∫ s in t..tf, a s * massCostateSol a tf s := by
  have hu := continuousOn_massCostateSol htf ha_int
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  have hku : IntegrableOn (fun s ↦ a s * massCostateSol a tf s) (Icc 0 tf) := by
    refine (ha_int.norm.mul_const (max M 0)).mono'
      (ha_int.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)
  have hiff :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right htf
      hku).mp (massCostateSol_ac_and_ae_hasDerivAt htf ha_int)
  intro t ht; simpa only [massCostateSol_terminal] using hiff t ht

/-- Identification of `massCostateSol a tf` with `hf.backwardSol (-1)` on `[0, tf]`. -/
theorem massCostateSol_eqOn_backwardSol {a : ℝ → ℝ} {tf : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ a t * x) 0 tf k)
    (ha_int : IntegrableOn a (Icc 0 tf)) :
    EqOn (massCostateSol a tf) (hf.backwardSol (-1)) (Icc 0 tf) :=
  hf.eqOn_backwardSol_of_eq_sub_intervalIntegral (continuousOn_massCostateSol hf.le ha_int)
    (massCostateSol_eq_sub_intervalIntegral hf.le ha_int)

/-- Uniqueness of continuous mild solutions of `λ_m(t) = -1 - ∫ s in t..tf, a(s) λ_m(s)`. -/
theorem eqOn_massCostateSol_of_mild {a lamM : ℝ → ℝ} {tf : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ a t * x) 0 tf k)
    (ha_int : IntegrableOn a (Icc 0 tf)) (hlam_cont : ContinuousOn lamM (Icc 0 tf))
    (hlam_sol : ∀ t ∈ Icc 0 tf, lamM t = -1 - ∫ s in t..tf, a s * lamM s) :
    EqOn lamM (massCostateSol a tf) (Icc 0 tf) :=
  (hf.eqOn_backwardSol_of_eq_sub_intervalIntegral hlam_cont hlam_sol).trans
    (massCostateSol_eqOn_backwardSol hf ha_int).symm

/-- Classical differentiability of `massCostateSol a tf` within `[0, tf]` (and `HasDerivAt` on
`(0, tf)`) when `a` is continuous on `[0, tf]`. -/
theorem massCostateSol_hasDerivWithinAt_of_continuousOn {a : ℝ → ℝ} {tf : ℝ}
    (ha_cont : ContinuousOn a (Icc 0 tf)) :
    (∀ t ∈ Ioo 0 tf, HasDerivAt (massCostateSol a tf) (a t * massCostateSol a tf t) t) ∧
      (∀ t ∈ Icc 0 tf,
        HasDerivWithinAt (massCostateSol a tf) (a t * massCostateSol a tf t) (Icc 0 tf) t) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ha_i : IntervalIntegrable a volume t tf :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2.le).mpr
        (ha_cont.integrableOn_Icc.mono_set (Icc_subset_Icc_left ht.1.le))
    have hFt := intervalIntegral.integral_hasDerivAt_left ha_i
      ⟨Icc 0 tf, Icc_mem_nhds ht.1 ht.2, ha_cont.aestronglyMeasurable measurableSet_Icc⟩
      (ha_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
    exact ((hFt.neg.exp).neg).congr_deriv (by simp only [Pi.neg_apply, massCostateSol_apply]; ring)
  · have ha_i : IntervalIntegrable a volume t tf :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (ha_cont.integrableOn_Icc.mono_set (Icc_subset_Icc_left ht.1))
    have : Fact (t ∈ Icc 0 tf) := ⟨ht⟩
    have hFt := intervalIntegral.integral_hasDerivWithinAt_left (s := Icc 0 tf) ha_i
      (ha_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (ha_cont t ht)
    exact ((hFt.neg.exp).neg).congr_deriv (by simp only [Pi.neg_apply, massCostateSol_apply]; ring)

/-- Classical uniqueness of solutions to `dλ_m/dt = a(t) λ_m(t)`, `λ_m(t_f) = -1`. -/
theorem eqOn_massCostateSol_of_classical {a lamM : ℝ → ℝ} {tf : ℝ}
    (ha_cont : ContinuousOn a (Icc 0 tf)) (hlam_cont : ContinuousOn lamM (Icc 0 tf))
    (hlam_deriv : ∀ t ∈ Ioo 0 tf, HasDerivAt lamM (a t * lamM t) t) (hlam_term : lamM tf = -1) :
    ∀ t ∈ Icc 0 tf, lamM t = massCostateSol a tf t := by
  intro t ht
  have htf : 0 ≤ tf := ht.1.trans ht.2
  rcases htf.eq_or_lt with htf0 | htf_lt
  · rw [le_antisymm ht.2 (htf0 ▸ ht.1), hlam_term, massCostateSol_terminal]
  have ha_int : IntegrableOn a (Icc 0 tf) := ha_cont.integrableOn_Icc
  let φ : ℝ → ℝ := fun r ↦ lamM r * Real.exp (∫ s in r..tf, a s)
  have hF_cont : ContinuousOn (fun r ↦ ∫ s in r..tf, a s) (Icc 0 tf) := by
    have h := intervalIntegral.continuousOn_primitive_interval_left (uIcc_of_le htf ▸ ha_int)
    rwa [uIcc_of_le htf] at h
  have hφ_cont : ContinuousOn φ (Icc 0 tf) :=
    hlam_cont.mul (Real.continuous_exp.comp_continuousOn hF_cont)
  have hφ_deriv0 : ∀ r ∈ Ioo 0 tf, HasDerivAt φ 0 r := fun r hr ↦ by
    have ha_ir : IntervalIntegrable a volume r tf :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.2.le).mpr
        (ha_int.mono_set (Icc_subset_Icc_left hr.1.le))
    have hFr := intervalIntegral.integral_hasDerivAt_left ha_ir
      ⟨Icc 0 tf, Icc_mem_nhds hr.1 hr.2, ha_cont.aestronglyMeasurable measurableSet_Icc⟩
      (ha_cont.continuousAt (Icc_mem_nhds hr.1 hr.2))
    exact ((hlam_deriv r hr).mul hFr.exp).congr_deriv (by ring)
  have hφ_const : ∀ r ∈ Ioo 0 tf, ∀ s ∈ Ioo 0 tf, φ r = φ s := fun r hr s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hφ_deriv0 u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hφ_deriv0 u hu).deriv) hr hs
  have hφ_eq : ∀ r ∈ Icc 0 tf, φ r = φ (tf / 2) := fun r hr ↦ by
    have : (𝓝[Ioo 0 tf] r).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo htf_lt.ne ▸ hr)
    exact tendsto_nhds_unique ((hφ_cont r hr).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self))
      (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
        (hφ_const u hu (tf / 2) ⟨half_pos htf_lt, half_lt_self htf_lt⟩).symm))
  have hφ_tf : φ t = -1 := by
    simpa only [φ, intervalIntegral.integral_same, Real.exp_zero, mul_one, hlam_term] using
      (hφ_eq t ht).trans (hφ_eq tf (right_mem_Icc.mpr htf)).symm
  calc lamM t = φ t * Real.exp (-∫ s in t..tf, a s) := by
        simp only [φ, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = massCostateSol a tf t := by simp only [hφ_tf, massCostateSol_apply, neg_one_mul]

/-- Sharp exponential bounds `-exp(-amin (tf - t)) ≤ λ_m(t) ≤ -exp(-amax (tf - t))` on `[0, tf]`.
-/
theorem massCostateSol_bounds_sharp {a : ℝ → ℝ} {tf amin amax : ℝ}
    (ha_int : IntegrableOn a (Icc 0 tf))
    (ha_bound : ∀ᵐ t ∂volume.restrict (Icc 0 tf), amin ≤ a t ∧ a t ≤ amax) :
    ∀ t ∈ Icc 0 tf, -Real.exp (-amin * (tf - t)) ≤ massCostateSol a tf t ∧
        massCostateSol a tf t ≤ -Real.exp (-amax * (tf - t)) := by
  intro t ht
  have ha_i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
    (ha_int.mono_set (Icc_subset_Icc_left ht.1))
  have ha_ae := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht.1) ha_bound
  have hlow : amin * (tf - t) ≤ ∫ s in t..tf, a s := by
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      intervalIntegral.integral_mono_ae_restrict ht.2 intervalIntegrable_const ha_i
        (ha_ae.mono fun _ h ↦ h.1)
  have hup : (∫ s in t..tf, a s) ≤ amax * (tf - t) := by
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      intervalIntegral.integral_mono_ae_restrict ht.2 ha_i intervalIntegrable_const
        (ha_ae.mono fun _ h ↦ h.2)
  rw [massCostateSol_apply]
  exact ⟨by linarith [Real.exp_le_exp.mpr (by linarith : -∫ s in t..tf, a s ≤ -amin * (tf - t))],
    by linarith [Real.exp_le_exp.mpr (by linarith : -amax * (tf - t) ≤ -∫ s in t..tf, a s)]⟩

/-- When `a ≥ 0` a.e. on `[0, tf]`, `massCostateSol a tf` is antitone on `[0, tf]`. -/
theorem massCostateSol_antitone {a : ℝ → ℝ} {tf : ℝ} (ha_int : IntegrableOn a (Icc 0 tf))
    (ha_nonneg : ∀ᵐ t ∂volume.restrict (Icc 0 tf), 0 ≤ a t) :
    AntitoneOn (massCostateSol a tf) (Icc 0 tf) := by
  intro t₁ ht₁ t₂ ht₂ h12
  have h12_i := (intervalIntegrable_iff_integrableOn_Icc_of_le h12).mpr
    (ha_int.mono_set (Icc_subset_Icc ht₁.1 ht₂.2))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals h12_i
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₂.2).mpr
      (ha_int.mono_set (Icc_subset_Icc_left ht₂.1)))
  have hnn : 0 ≤ ∫ s in t₁..t₂, a s := by
    simpa [intervalIntegral.integral_zero] using intervalIntegral.integral_mono_ae_restrict h12
      intervalIntegrable_const h12_i
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ht₁.1 ht₂.2) ha_nonneg)
  rw [massCostateSol_apply, massCostateSol_apply]
  linarith [Real.exp_le_exp.mpr (by linarith : -∫ s in t₁..tf, a s ≤ -∫ s in t₂..tf, a s)]

/-- Uniform global bounds `-1 ≤ λ_m(t) ≤ -exp(-amax * tf)` on `[0, tf]`. -/
theorem massCostateSol_global_bounds {a : ℝ → ℝ} {tf amin amax : ℝ}
    (htf : 0 ≤ tf) (hamin : 0 ≤ amin) (ha_int : IntegrableOn a (Icc 0 tf))
    (ha_bound : ∀ᵐ t ∂volume.restrict (Icc 0 tf), amin ≤ a t ∧ a t ≤ amax) :
    ∀ t ∈ Icc 0 tf,
      -1 ≤ massCostateSol a tf t ∧ massCostateSol a tf t ≤ -Real.exp (-amax * tf) := by
  have hanti := massCostateSol_antitone ha_int (ha_bound.mono fun _ ht ↦ hamin.trans ht.1)
  have h0 := (massCostateSol_bounds_sharp ha_int ha_bound 0 (left_mem_Icc.mpr htf)).2
  rw [sub_zero] at h0
  intro t ht
  exact ⟨by simpa only [massCostateSol_terminal] using hanti ht (right_mem_Icc.mpr htf) ht.2,
    (hanti (left_mem_Icc.mpr htf) ht ht.1).trans h0⟩

/-- Main mass-costate theorem: Carathéodory `L∞` existence/uniqueness, antitonicity, sharp
exponential bounds, and uniform bounds `-1 ≤ λ_m(t) ≤ -exp(-amax * tf)` on `[0, tf]`. -/
theorem massCostate_theorem {a : ℝ → ℝ} {tf amin amax : ℝ}
    (htf : 0 ≤ tf) (hamin : 0 < amin)
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Icc 0 tf)))
    (ha_bound : ∀ᵐ t ∂volume.restrict (Icc 0 tf), amin ≤ a t ∧ a t ≤ amax) :
    let hf := massCostateCaratheodory htf ha_meas ha_bound;
    MemLp a ⊤ (volume.restrict (Icc 0 tf)) ∧
      EqOn (massCostateSol a tf) (hf.backwardSol (-1)) (Icc 0 tf) ∧
      AbsolutelyContinuousOnInterval (massCostateSol a tf) 0 tf ∧
      massCostateSol a tf tf = -1 ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 tf),
        HasDerivAt (massCostateSol a tf) (a t * massCostateSol a tf t) t) ∧
      (∀ lamM : ℝ → ℝ, ContinuousOn lamM (Icc 0 tf) →
        (∀ t ∈ Icc 0 tf, lamM t = -1 - ∫ s in t..tf, a s * lamM s) →
        EqOn lamM (massCostateSol a tf) (Icc 0 tf)) ∧
      AntitoneOn (massCostateSol a tf) (Icc 0 tf) ∧
      (∀ t ∈ Icc 0 tf, massCostateSol a tf t < 0 ∧
        -Real.exp (-amin * (tf - t)) ≤ massCostateSol a tf t ∧
        massCostateSol a tf t ≤ -Real.exp (-amax * (tf - t)) ∧
        -1 ≤ massCostateSol a tf t ∧ massCostateSol a tf t ≤ -Real.exp (-amax * tf)) := by
  have ha_mem : MemLp a ⊤ (volume.restrict (Icc 0 tf)) := MeasureTheory.memLp_top_of_bound ha_meas
    (max |amin| |amax|)
    (ha_bound.mono fun _ ht ↦ by simpa only [Real.norm_eq_abs] using abs_le_max_abs ht)
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) tf)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_Icc_lt_top : volume (Icc (0 : ℝ) tf) < ⊤)⟩
  have ha_int : IntegrableOn a (Icc 0 tf) := ha_mem.integrable le_top
  have hf := massCostateCaratheodory htf ha_meas ha_bound
  have hac := massCostateSol_ac_and_ae_hasDerivAt htf ha_int
  have hsharp := massCostateSol_bounds_sharp ha_int ha_bound
  have hglob := massCostateSol_global_bounds htf hamin.le ha_int ha_bound
  exact ⟨ha_mem, massCostateSol_eqOn_backwardSol hf ha_int, hac.1, massCostateSol_terminal a tf,
    hac.2, fun lamM hcont hsol ↦ eqOn_massCostateSol_of_mild hf ha_int hcont hsol,
    massCostateSol_antitone ha_int (ha_bound.mono fun _ ht ↦ hamin.le.trans ht.1), fun t ht ↦
    ⟨massCostateSol_neg a tf t, (hsharp t ht).1, (hsharp t ht).2,
      (hglob t ht).1, (hglob t ht).2⟩⟩

/-! ### Minimum-fuel Hamiltonian reduction, sign analysis, and strict convexity -/

/-- Auxiliary minimum-fuel horizontal power factor
`P(t) = (λ_x / cos χ) * (v + W_x cos χ + sin χ W_y)`. -/
noncomputable def minFuelP (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (X lam : EuclideanSpace ℝ (Fin 4)) (v χ : ℝ) : ℝ :=
  (lam 0 / Real.cos χ) * (v + (W (statePos X) 0 * Real.cos χ + Real.sin χ * W (statePos X) 1))

/-- Definitional unfolding of `minFuelP`. -/
theorem minFuelP_def (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (X lam : EuclideanSpace ℝ (Fin 4)) : minFuelP W X lam = fun v χ ↦ (lam 0 / Real.cos χ) *
      (v + (W (statePos X) 0 * Real.cos χ + Real.sin χ * W (statePos X) 1)) := by rfl

/-- Pointwise evaluation of `minFuelP`. -/
@[simp] theorem minFuelP_apply (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (X lam : EuclideanSpace ℝ (Fin 4)) (v χ : ℝ) : minFuelP W X lam v χ = (lam 0 / Real.cos χ) *
      (v + (W (statePos X) 0 * Real.cos χ + Real.sin χ * W (statePos X) 1)) := by rfl

section MinimumFuelAlgebra

variable {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
  {D : ℝ → ℝ → ℝ} {Cs : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- Splitting the minimum-fuel Hamiltonian (`c_t = 0`, `F_z = 0`, `λ_y = tan χ * λ_x`) into
`P(t) + λ_m * F_m`. -/
theorem minFuel_hamiltonian_eq_add {X lam : EuclideanSpace ℝ (Fin 4)} {v χ : ℝ}
    (hg : g (statePos X) = 0) (hlam1 : lam 1 = Real.tan χ * lam 0) (hcos : Real.cos χ ≠ 0) :
    surrogateHamiltonian W D Cs g X lam (v, χ) =
      minFuelP W X lam v χ + lam 2 * (-D (X 2) v * Cs v) := by
  simp only [surrogateHamiltonian_eq, hg, mul_zero, add_zero, hlam1, minFuelP_apply,
    Real.tan_eq_sin_div_cos]
  have hpyth := Real.sin_sq_add_cos_sq χ
  field_simp [hcos]
  calc lam 0 * (Real.cos χ * (v * Real.cos χ + W (statePos X) 0) +
        Real.sin χ * (v * Real.sin χ + W (statePos X) 1)) - Real.cos χ * lam 2 * D (X 2) v * Cs v
      = lam 0 * (v * (Real.sin χ ^ 2 + Real.cos χ ^ 2) + (Real.cos χ * W (statePos X) 0 +
          Real.sin χ * W (statePos X) 1)) - Real.cos χ * lam 2 * D (X 2) v * Cs v := by ring
    _ = lam 0 * (v + (Real.cos χ * W (statePos X) 0 + Real.sin χ * W (statePos X) 1)) -
        Real.cos χ * lam 2 * D (X 2) v * Cs v := by rw [hpyth, mul_one]

/-- Speed derivative identity for the minimum-fuel Hamiltonian (`c_t = 0`, `F_z = 0`):
when `H = 0`, `∂H/∂v = λ_x / cos χ - P(t) * (F_{m,v} / F_m)`. -/
theorem minFuel_speedDeriv_eq {X lam : EuclideanSpace ℝ (Fin 4)} {v χ Fmv : ℝ}
    (hg : g (statePos X) = 0) (hcos : Real.cos χ ≠ 0) (hlam1 : lam 1 = Real.tan χ * lam 0)
    (hH : surrogateHamiltonian W D Cs g X lam (v, χ) = 0) (hFm : -D (X 2) v * Cs v ≠ 0) :
    lam 0 * Real.cos χ + lam 1 * Real.sin χ + lam 2 * Fmv =
      lam 0 / Real.cos χ - minFuelP W X lam v χ * (Fmv / (-D (X 2) v * Cs v)) := by
  have hadd := minFuel_hamiltonian_eq_add (W := W) (D := D) (Cs := Cs) (v := v) hg hlam1 hcos
  rw [hH] at hadd
  have hP : minFuelP W X lam v χ = -(lam 2 * (-D (X 2) v * Cs v)) := by linarith
  have hdiv : minFuelP W X lam v χ * (Fmv / (-D (X 2) v * Cs v)) = -lam 2 * Fmv := by
    rw [hP, neg_mul, mul_assoc, mul_div_cancel₀ Fmv hFm, neg_mul]
  calc lam 0 * Real.cos χ + lam 1 * Real.sin χ + lam 2 * Fmv
      = lam 0 * (Real.sin χ ^ 2 + Real.cos χ ^ 2) / Real.cos χ + lam 2 * Fmv := by
        rw [hlam1, Real.tan_eq_sin_div_cos]; field_simp [hcos]; ring
    _ = lam 0 / Real.cos χ - minFuelP W X lam v χ * (Fmv / (-D (X 2) v * Cs v)) := by
        rw [Real.sin_sq_add_cos_sq, mul_one, hdiv]; ring

/-- Differentiating `v' ↦ surrogateHamiltonian W D Cs g X lam (v', χ)` at a zero-Hamiltonian
minimum-fuel point yields derivative `λ_x / cos χ - P(t) * (F_{m,v} / F_m)`. -/
theorem hasDerivAt_surrogateHamiltonian_speed_minFuel
    {X lam : EuclideanSpace ℝ (Fin 4)} {v χ Fmv : ℝ} (hg : g (statePos X) = 0)
    (hcos : Real.cos χ ≠ 0) (hlam1 : lam 1 = Real.tan χ * lam 0)
    (hH : surrogateHamiltonian W D Cs g X lam (v, χ) = 0) (hFm : -D (X 2) v * Cs v ≠ 0)
    (hFm_deriv : HasDerivAt (fun v' ↦ -D (X 2) v' * Cs v') Fmv v) :
    HasDerivAt (fun v' ↦ surrogateHamiltonian W D Cs g X lam (v', χ))
      (lam 0 / Real.cos χ - minFuelP W X lam v χ * (Fmv / (-D (X 2) v * Cs v))) v := by
  rw [← minFuel_speedDeriv_eq (W := W) (D := D) (Cs := Cs) hg hcos hlam1 hH hFm]
  exact hasDerivAt_surrogateHamiltonian_speed W D Cs g X lam v χ Fmv hFm_deriv

private lemma fuelFlow_neg {D : ℝ → ℝ → ℝ} {Cs : ℝ → ℝ} {m v : ℝ}
    (hD : 0 < D m v) (hCs : 0 < Cs v) : -D m v * Cs v < 0 := by nlinarith

/-- Negativity of `minFuelP W X lam v χ` along a minimum-fuel trajectory (`H = 0`, `F_z = 0`,
`λ_m < 0`, `D > 0`, `C_s > 0`). -/
theorem minFuelP_neg {X lam : EuclideanSpace ℝ (Fin 4)} {v χ : ℝ}
    (hCs : 0 < Cs v) (hD : 0 < D (X 2) v) (hlam2 : lam 2 < 0) (hg : g (statePos X) = 0)
    (hlam1 : lam 1 = Real.tan χ * lam 0) (hcos : Real.cos χ ≠ 0)
    (hH : surrogateHamiltonian W D Cs g X lam (v, χ) = 0) : minFuelP W X lam v χ < 0 := by
  have hadd := minFuel_hamiltonian_eq_add (W := W) (D := D) (Cs := Cs) (v := v) hg hlam1 hcos
  rw [hH] at hadd; have hFm_neg := fuelFlow_neg hD hCs; nlinarith

/-- Differentiation of the reduced speed-stationarity expression with respect to `v'`. -/
theorem minFuel_reduced_secondDeriv_eq50
    (W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (D : ℝ → ℝ → ℝ) (Cs : ℝ → ℝ)
    (X lam : EuclideanSpace ℝ (Fin 4)) (Fm' : ℝ → ℝ) {v χ Fmvv : ℝ}
    (hFm_ne : -D (X 2) v * Cs v ≠ 0)
    (hFm1 : HasDerivAt (fun v' ↦ -D (X 2) v' * Cs v') (Fm' v) v) (hFm2 : HasDerivAt Fm' Fmvv v) :
    let Fm : ℝ → ℝ := fun v' ↦ -D (X 2) v' * Cs v';
    HasDerivAt (fun v' ↦ lam 0 / Real.cos χ - minFuelP W X lam v' χ * (Fm' v' / Fm v'))
      (-(lam 0 / Real.cos χ) * (Fm' v / Fm v) -
        minFuelP W X lam v χ * ((Fmvv * Fm v - Fm' v ^ 2) / Fm v ^ 2)) v := by
  intro Fm
  have hP : HasDerivAt (fun v' ↦ minFuelP W X lam v' χ) (lam 0 / Real.cos χ) v := by
    have hfun : (fun v' ↦ minFuelP W X lam v' χ) = fun v' ↦ (lam 0 / Real.cos χ) *
        (v' + (W (statePos X) 0 * Real.cos χ + Real.sin χ * W (statePos X) 1)) := by
      ext v'; exact minFuelP_apply W X lam v' χ
    rw [hfun]; simpa only [mul_one] using (((hasDerivAt_id' v).add_const _).const_mul _)
  exact ((hP.mul (hFm2.div hFm1 hFm_ne)).const_sub (lam 0 / Real.cos χ)).congr_deriv
    (by dsimp only [Fm]; simp only [Pi.div_apply]; ring)

/-- Simplification of the reduced second derivative at a stationary point to `-P(v) (F_{m,vv}/F_m)`.
-/
theorem minFuel_reduced_secondDeriv_eq51
    {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {D : ℝ → ℝ → ℝ} {Cs : ℝ → ℝ}
    {X lam : EuclideanSpace ℝ (Fin 4)} {v χ Fmv Fmvv : ℝ} (hFm_ne : -D (X 2) v * Cs v ≠ 0)
    (hstat : lam 0 / Real.cos χ - minFuelP W X lam v χ * (Fmv / (-D (X 2) v * Cs v)) = 0) :
    let Fm : ℝ := -D (X 2) v * Cs v;
    -(lam 0 / Real.cos χ) * (Fmv / Fm) -
        minFuelP W X lam v χ * ((Fmvv * Fm - Fmv ^ 2) / Fm ^ 2) =
      -minFuelP W X lam v χ * (Fmvv / Fm) := by
  intro Fm; rw [sub_eq_zero.mp hstat]
  change -(minFuelP W X lam v χ * (Fmv / Fm)) * (Fmv / Fm) -
    minFuelP W X lam v χ * ((Fmvv * Fm - Fmv ^ 2) / Fm ^ 2) = -minFuelP W X lam v χ * (Fmvv / Fm)
  have hFm : Fm ≠ 0 := hFm_ne; field_simp [hFm]; ring

/-- Equality `-P(v) * (F_{m,vv} / F_m) = λ_m * F_{m,vv}` when `H = 0` and `F_z = 0`. -/
theorem minFuel_reduced_secondDeriv_eq_fixedCostate
    {X lam : EuclideanSpace ℝ (Fin 4)} {v χ Fmvv : ℝ} (hg : g (statePos X) = 0)
    (hlam1 : lam 1 = Real.tan χ * lam 0) (hcos : Real.cos χ ≠ 0)
    (hH : surrogateHamiltonian W D Cs g X lam (v, χ) = 0) (hFm_ne : -D (X 2) v * Cs v ≠ 0) :
    -minFuelP W X lam v χ * (Fmvv / (-D (X 2) v * Cs v)) = lam 2 * Fmvv := by
  have hadd := minFuel_hamiltonian_eq_add (W := W) (D := D) (Cs := Cs) (v := v) hg hlam1 hcos
  rw [hH] at hadd
  have hP : -minFuelP W X lam v χ = lam 2 * (-D (X 2) v * Cs v) := by linarith
  rw [hP, mul_assoc, mul_div_cancel₀ _ hFm_ne]

/-- Sign discrepancy in `sgn(-P * F_{m,vv} / F_m)` vs `sgn(F_{m,vv})`: when `P < 0`, `F_m < 0`,
and `F_{m,vv} < 0`, the second derivative is positive (`+1 = -Real.sign Fmvv`). -/
theorem minFuel_secondDeriv_sign_discrepancy {P Fm Fmvv : ℝ}
    (hP : P < 0) (hFm : Fm < 0) (hFmvv : Fmvv < 0) :
    Real.sign (-P * Fmvv / Fm) = -Real.sign Fmvv ∧
      Real.sign (-P * Fmvv / Fm) ≠ Real.sign Fmvv := by
  have hpos : 0 < -P * Fmvv / Fm :=
    div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (neg_pos.mpr hP) hFmvv) hFm
  rw [Real.sign_of_pos hpos, Real.sign_of_neg hFmvv]; norm_num

/-- Exact second derivative of `v ↦ H(X, λ, (v, χ))` on `(vmin, vmax)` at fixed costate `λ`. -/
theorem minFuel_hamiltonian_hasDerivAt_second
    {X lam : EuclideanSpace ℝ (Fin 4)} {Fm' : ℝ → ℝ} {vmin vmax v χ Fmvv : ℝ}
    (hFm_d1 : ∀ v' ∈ Ioo vmin vmax, HasDerivAt (fun u ↦ -D (X 2) u * Cs u) (Fm' v') v')
    (hv : v ∈ Ioo vmin vmax) (hFm_d2 : HasDerivAt Fm' Fmvv v) :
    HasDerivAt (deriv (fun u ↦ surrogateHamiltonian W D Cs g X lam (u, χ))) (lam 2 * Fmvv) v ∧
      (deriv^[2] (fun u ↦ surrogateHamiltonian W D Cs g X lam (u, χ))) v = lam 2 * Fmvv := by
  have hderiv_eq : (fun u ↦ deriv (fun w ↦ surrogateHamiltonian W D Cs g X lam (w, χ)) u) =ᶠ[𝓝 v]
      fun u ↦ lam 0 * Real.cos χ + lam 1 * Real.sin χ + lam 2 * Fm' u :=
    Filter.eventually_of_mem (Ioo_mem_nhds hv.1 hv.2) fun u hu ↦
      (hasDerivAt_surrogateHamiltonian_speed W D Cs g X lam u χ (Fm' u) (hFm_d1 u hu)).deriv
  have hd : HasDerivAt (fun u ↦ lam 0 * Real.cos χ + lam 1 * Real.sin χ + lam 2 * Fm' u)
      (lam 2 * Fmvv) v := ((hFm_d2.const_mul (lam 2 : ℝ)).const_add _).congr_deriv (by ring)
  have hd_H := hd.congr_of_eventuallyEq hderiv_eq
  exact ⟨hd_H, hd_H.deriv⟩

/-- Strict convexity of `v ↦ H(X, λ, (v, χ))` on `[vmin, vmax]` whenever `λ_m < 0` and
`F_{m,vv} < 0` on `(vmin, vmax)`. -/
theorem minFuel_hamiltonian_strictConvexOn
    {X lam : EuclideanSpace ℝ (Fin 4)} {Fm' Fm'' : ℝ → ℝ} {vmin vmax χ : ℝ} (hlam2 : lam 2 < 0)
    (hFm_cont : ContinuousOn (fun v ↦ -D (X 2) v * Cs v) (Icc vmin vmax))
    (hFm_d1 : ∀ v ∈ Ioo vmin vmax, HasDerivAt (fun u ↦ -D (X 2) u * Cs u) (Fm' v) v)
    (hFm_d2 : ∀ v ∈ Ioo vmin vmax, HasDerivAt Fm' (Fm'' v) v)
    (hFm_conc : ∀ v ∈ Ioo vmin vmax, Fm'' v < 0) :
    StrictConvexOn ℝ (Icc vmin vmax) (fun v ↦ surrogateHamiltonian W D Cs g X lam (v, χ)) := by
  have hH_cont : ContinuousOn (fun v ↦ surrogateHamiltonian W D Cs g X lam (v, χ))
      (Icc vmin vmax) := by
    have hfun : (fun v ↦ surrogateHamiltonian W D Cs g X lam (v, χ)) = fun v ↦
        (lam 0 : ℝ) * (v * Real.cos χ + W (statePos X) 0) + (lam 1 : ℝ) * (v * Real.sin χ +
          W (statePos X) 1) + (lam 2 : ℝ) * (-D (X 2) v * Cs v) + (lam 3 : ℝ) * g (statePos X) := by
      ext v; exact surrogateHamiltonian_eq W D Cs g X lam (v, χ)
    rw [hfun]
    exact (((continuousOn_const.mul ((continuousOn_id.mul continuousOn_const).add
      continuousOn_const)).add (continuousOn_const.mul ((continuousOn_id.mul continuousOn_const).add
      continuousOn_const))).add (continuousOn_const.mul hFm_cont)).add continuousOn_const
  refine strictConvexOn_of_deriv2_pos (convex_Icc vmin vmax) hH_cont fun v hv ↦ ?_
  rw [interior_Icc] at hv
  rw [(minFuel_hamiltonian_hasDerivAt_second (W := W) (g := g) hFm_d1 hv (hFm_d2 v hv)).2]
  exact mul_pos_of_neg_of_neg hlam2 (hFm_conc v hv)

/-- An interior stationary point of a strictly convex function on `[vmin, vmax]` is its unique
strict global minimizer on `[vmin, vmax]`. -/
theorem strict_minimizer_of_strictConvexOn_hasDerivAt_zero
    {f : ℝ → ℝ} {vmin vmax vStar : ℝ} (hconv : StrictConvexOn ℝ (Icc vmin vmax) f)
    (hvStar : vStar ∈ Ioo vmin vmax) (hf' : HasDerivAt f 0 vStar) :
    ∀ v ∈ Icc vmin vmax, v ≠ vStar → f vStar < f v := by
  intro v hv hne
  have hvStar_mem : vStar ∈ Icc vmin vmax := Ioo_subset_Icc_self hvStar
  rcases hne.lt_or_gt with hlt | hgt
  · have hs := hconv.slope_lt_of_hasDerivAt hv hvStar_mem hlt hf'
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul, sub_lt_zero] at hs; exact hs
  · have hs := hconv.lt_slope_of_hasDerivAt hvStar_mem hv hgt hf'
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt), zero_mul, sub_pos] at hs; exact hs

/-- Main strict-convexity theorem for the minimum-fuel Hamiltonian (`c_t = 0`, `F_z = 0`). -/
theorem minFuel_theorem
    {W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {D : ℝ → ℝ → ℝ} {Cs : ℝ → ℝ} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {X lam : ℝ → EuclideanSpace ℝ (Fin 4)} {χ vStar a : ℝ → ℝ}
    {Fm' Fm'' : ℝ → ℝ → ℝ} {tf vmin vmax : ℝ}
    (hg : ∀ t ∈ Icc 0 tf, g (statePos (X t)) = 0)
    (hcos : ∀ t ∈ Icc 0 tf, Real.cos (χ t) ≠ 0)
    (hlam1 : ∀ t ∈ Icc 0 tf, lam t 1 = Real.tan (χ t) * lam t 0)
    (hlam2 : ∀ t ∈ Icc 0 tf, lam t 2 = massCostateSol a tf t)
    (hH : ∀ t ∈ Icc 0 tf, surrogateHamiltonian W D Cs g (X t) (lam t) (vStar t, χ t) = 0)
    (hCs : ∀ t ∈ Icc 0 tf, 0 < Cs (vStar t)) (hD : ∀ t ∈ Icc 0 tf, 0 < D (X t 2) (vStar t))
    (hFm_cont : ∀ t ∈ Icc 0 tf, ContinuousOn (fun v ↦ -D (X t 2) v * Cs v) (Icc vmin vmax))
    (hFm_d1 : ∀ t ∈ Icc 0 tf, ∀ v ∈ Ioo vmin vmax,
      HasDerivAt (fun u ↦ -D (X t 2) u * Cs u) (Fm' t v) v)
    (hFm_d2 : ∀ t ∈ Icc 0 tf, ∀ v ∈ Ioo vmin vmax, HasDerivAt (Fm' t) (Fm'' t v) v)
    (hFm_conc : ∀ t ∈ Icc 0 tf, ∀ v ∈ Ioo vmin vmax, Fm'' t v < 0)
    (hv_bounds : ∀ t ∈ Icc 0 tf, vmin < vStar t ∧ vStar t < vmax)
    (hv_stat : ∀ t ∈ Icc 0 tf,
      HasDerivAt (fun v ↦ surrogateHamiltonian W D Cs g (X t) (lam t) (v, χ t)) 0 (vStar t)) :
    ∀ t ∈ Icc 0 tf, vmin < vStar t ∧ vStar t < vmax ∧ minFuelP W (X t) (lam t) (vStar t) (χ t) < 0 ∧
      0 < -minFuelP W (X t) (lam t) (vStar t) (χ t) *
        (Fm'' t (vStar t) / (-D (X t 2) (vStar t) * Cs (vStar t))) ∧
      (deriv^[2] (fun v ↦ surrogateHamiltonian W D Cs g (X t) (lam t) (v, χ t))) (vStar t) =
        -minFuelP W (X t) (lam t) (vStar t) (χ t) *
          (Fm'' t (vStar t) / (-D (X t 2) (vStar t) * Cs (vStar t))) ∧
      StrictConvexOn ℝ (Icc vmin vmax)
        (fun v ↦ surrogateHamiltonian W D Cs g (X t) (lam t) (v, χ t)) ∧
      ∀ v ∈ Icc vmin vmax, v ≠ vStar t →
        surrogateHamiltonian W D Cs g (X t) (lam t) (vStar t, χ t) <
          surrogateHamiltonian W D Cs g (X t) (lam t) (v, χ t) := by
  intro t ht
  have hlam2_neg : lam t 2 < 0 := by rw [hlam2 t ht]; exact massCostateSol_neg a tf t
  have hP_neg := minFuelP_neg (hCs t ht) (hD t ht) hlam2_neg (hg t ht) (hlam1 t ht) (hcos t ht)
    (hH t ht)
  have hFm_ne : -D (X t 2) (vStar t) * Cs (vStar t) ≠ 0 := (fuelFlow_neg (hD t ht) (hCs t ht)).ne
  have heq_fixed := minFuel_reduced_secondDeriv_eq_fixedCostate (W := W) (D := D) (Cs := Cs)
    (Fmvv := Fm'' t (vStar t)) (hg t ht) (hlam1 t ht) (hcos t ht) (hH t ht) hFm_ne
  have h2nd := (minFuel_hamiltonian_hasDerivAt_second (W := W) (g := g) (X := X t) (lam := lam t)
    (χ := χ t) (hFm_d1 t ht) (hv_bounds t ht) (hFm_d2 t ht (vStar t) (hv_bounds t ht))).2
  have hconv := minFuel_hamiltonian_strictConvexOn (W := W) (g := g) (χ := χ t) hlam2_neg
    (hFm_cont t ht) (hFm_d1 t ht) (hFm_d2 t ht) (hFm_conc t ht)
  have hpos_d2 : 0 < lam t 2 * Fm'' t (vStar t) :=
    mul_pos_of_neg_of_neg hlam2_neg (hFm_conc t ht (vStar t) (hv_bounds t ht))
  exact ⟨(hv_bounds t ht).1, (hv_bounds t ht).2, hP_neg, by rwa [heq_fixed],
    by rw [h2nd, heq_fixed], hconv,
    strict_minimizer_of_strictConvexOn_hasDerivAt_zero hconv (hv_bounds t ht) (hv_stat t ht)⟩

end MinimumFuelAlgebra

/-! ### Intended-domain commercial cruise witness -/

/-- Benchmark physical cruise drag model `D(m, v) = 3e-6 * m * v² + 42000`. -/
noncomputable def minFuelExampleDrag (m v : ℝ) : ℝ := (3 / 1000000 : ℝ) * m * v ^ 2 + 42000

/-- Definitional unfolding of `minFuelExampleDrag`. -/
theorem minFuelExampleDrag_def :
    minFuelExampleDrag = fun m v ↦ (3 / 1000000 : ℝ) * m * v ^ 2 + 42000 := by rfl

/-- Pointwise evaluation of `minFuelExampleDrag`. -/
@[simp] theorem minFuelExampleDrag_apply (m v : ℝ) :
    minFuelExampleDrag m v = (3 / 1000000 : ℝ) * m * v ^ 2 + 42000 := by rfl

/-- Benchmark linear specific fuel consumption model `C_s(v) = 9e-6 * (1 + v / 300)`. -/
noncomputable def minFuelExampleCs (v : ℝ) : ℝ := (9 / 1000000 : ℝ) * (1 + v / 300)

/-- Definitional unfolding of `minFuelExampleCs`. -/
theorem minFuelExampleCs_def :
    minFuelExampleCs = fun v ↦ (9 / 1000000 : ℝ) * (1 + v / 300) := by rfl

/-- Pointwise evaluation of `minFuelExampleCs`. -/
@[simp] theorem minFuelExampleCs_apply (v : ℝ) :
    minFuelExampleCs v = (9 / 1000000 : ℝ) * (1 + v / 300) := by rfl

/-- Mass-rate coefficient `a(t) = C_s(v(t)) * ∂_m D(m(t), v(t))`. -/
noncomputable def minFuelExampleA (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  minFuelExampleCs (v t) * ((3 / 1000000 : ℝ) * v t ^ 2)

/-- Definitional unfolding of `minFuelExampleA`. -/
theorem minFuelExampleA_def (v : ℝ → ℝ) :
    minFuelExampleA v = fun t ↦ minFuelExampleCs (v t) * ((3 / 1000000 : ℝ) * v t ^ 2) := by rfl

/-- Pointwise evaluation of `minFuelExampleA`. -/
@[simp] theorem minFuelExampleA_apply (v : ℝ → ℝ) (t : ℝ) :
    minFuelExampleA v t = minFuelExampleCs (v t) * ((3 / 1000000 : ℝ) * v t ^ 2) := by rfl

/-- Intended-domain witness instantiating `massCostate_theorem` over `[0, 3600]`. -/
theorem minFuel_witness_massCostate :
    let vProf : ℝ → ℝ := fun t ↦ 200 + 20 * (t / 3600);
    let a := minFuelExampleA vProf;
    MemLp a ⊤ (volume.restrict (Icc (0 : ℝ) 3600)) ∧
      (∀ lamM : ℝ → ℝ, ContinuousOn lamM (Icc 0 3600) →
        (∀ t ∈ Icc 0 3600, lamM t = -1 - ∫ s in t..3600, a s * lamM s) →
        EqOn lamM (massCostateSol a 3600) (Icc 0 3600)) ∧
      (∀ t ∈ Icc 0 3600,
        -Real.exp (-(1 / 1000000 : ℝ) * (3600 - t)) ≤ massCostateSol a 3600 t ∧
        massCostateSol a 3600 t ≤ -Real.exp (-(4 / 1000000 : ℝ) * (3600 - t)) ∧
        -1 ≤ massCostateSol a 3600 t ∧
        massCostateSol a 3600 t ≤ -Real.exp (-(4 / 1000000 : ℝ) * 3600)) := by
  intro vProf a
  have ha_cont : Continuous a := by
    have hv : Continuous vProf :=
      continuous_const.add (continuous_const.mul (continuous_id.div_const 3600))
    simp only [a, minFuelExampleA_def, minFuelExampleCs_def]
    exact (continuous_const.mul (continuous_const.add (hv.div_const 300))).mul
      (continuous_const.mul (hv.pow 2))
  have ha_bound : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 3600),
      (1 / 1000000 : ℝ) ≤ a t ∧ a t ≤ (4 / 1000000 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hv_lo : 200 ≤ vProf t := by dsimp [vProf]; linarith [ht.1]
    have hv_hi : vProf t ≤ 220 := by dsimp [vProf]; linarith [ht.2]
    simp only [a, minFuelExampleA_apply, minFuelExampleCs_apply]
    constructor <;> nlinarith [sq_nonneg (vProf t)]
  have hres := massCostate_theorem (by norm_num) (by norm_num) ha_cont.aestronglyMeasurable ha_bound
  exact ⟨hres.1, hres.2.2.2.2.2.1, fun t ht ↦ ⟨(hres.2.2.2.2.2.2.2 t ht).2.1,
    (hres.2.2.2.2.2.2.2 t ht).2.2.1, (hres.2.2.2.2.2.2.2 t ht).2.2.2.1,
    (hres.2.2.2.2.2.2.2 t ht).2.2.2.2⟩⟩

/-- Intended-domain witness instantiating `minFuel_theorem` for a 150-ton commercial cruise
aircraft on `v ∈ [180, 260]` m/s with interior optimum `vStar = 200` m/s. -/
theorem minFuel_witness_convexity :
    let vProf : ℝ → ℝ := fun t ↦ 200 + 20 * (t / 3600);
    let a := minFuelExampleA vProf;
    let W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0;
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0;
    let X : ℝ → EuclideanSpace ℝ (Fin 4) := fun _ ↦ WithLp.toLp 2 ![0, 0, 150000, 0];
    let lam : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦
      WithLp.toLp 2 ![massCostateSol a 3600 t * (9 / 2000), 0, massCostateSol a 3600 t, 1];
    ∀ t ∈ Icc (0 : ℝ) 3600, minFuelP W (X t) (lam t) 200 0 < 0 ∧
      StrictConvexOn ℝ (Icc 180 260)
        (fun v ↦ surrogateHamiltonian W minFuelExampleDrag minFuelExampleCs g (X t) (lam t)
          (v, 0)) ∧
      ∀ v ∈ Icc (180 : ℝ) 260, v ≠ 200 →
        surrogateHamiltonian W minFuelExampleDrag minFuelExampleCs g (X t) (lam t) (200, 0) <
          surrogateHamiltonian W minFuelExampleDrag minFuelExampleCs g (X t) (lam t) (v, 0) := by
  intro vProf a W g X lam
  let Fm' : ℝ → ℝ → ℝ := fun _ v ↦
    -((81 / 2000000000 : ℝ) * v ^ 2 + (81 / 10000000 : ℝ) * v + 63 / 50000)
  let Fm'' : ℝ → ℝ → ℝ := fun _ v ↦ -((81 / 1000000000 : ℝ) * v + 81 / 10000000)
  have hX2 : ∀ t, X t 2 = 150000 := fun _ ↦ rfl
  have hFm_fun : (fun v ↦ -minFuelExampleDrag 150000 v * minFuelExampleCs v) = fun v ↦
      -((27 / 2000000000 : ℝ) * v ^ 3 + (81 / 20000000 : ℝ) * v ^ 2 +
        (63 / 50000 : ℝ) * v + 189 / 500) := by
    ext v; simp only [minFuelExampleDrag_apply, minFuelExampleCs_apply]; ring
  have hd_Fm : ∀ v : ℝ, HasDerivAt (fun u ↦ -minFuelExampleDrag 150000 u * minFuelExampleCs u)
      (Fm' 0 v) v := fun v ↦ by
    rw [hFm_fun]
    exact (((((hasDerivAt_pow 3 v).const_mul (27 / 2000000000 : ℝ)).add
      ((hasDerivAt_pow 2 v).const_mul (81 / 20000000 : ℝ))).add
      ((hasDerivAt_id' v).const_mul (63 / 50000 : ℝ))).add_const (189 / 500 : ℝ)).neg.congr_deriv
      (by dsimp [Fm']; norm_num; ring)
  have hres := minFuel_theorem (W := W) (D := minFuelExampleDrag) (Cs := minFuelExampleCs)
    (g := g) (X := X) (lam := lam) (χ := fun _ ↦ 0) (vStar := fun _ ↦ 200) (a := a)
    (Fm' := Fm') (Fm'' := Fm'') (tf := 3600) (vmin := 180) (vmax := 260)
    (fun _ _ ↦ rfl) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by simp [lam]) (fun _ _ ↦ rfl)
    (fun t _ ↦ by
      simp only [surrogateHamiltonian_eq, X, lam, W, g, minFuelExampleDrag_apply,
        minFuelExampleCs_apply, Real.cos_zero, Real.sin_zero, PiLp.zero_apply]
      norm_num; ring)
    (fun _ _ ↦ by simp only [minFuelExampleCs_apply]; norm_num)
    (fun _ _ ↦ by simp only [hX2, minFuelExampleDrag_apply]; norm_num)
    (fun _ _ ↦ by
      simp_rw [hX2]; rw [hFm_fun]
      exact ((((continuousOn_const.mul (continuousOn_id.pow 3)).add
        (continuousOn_const.mul (continuousOn_id.pow 2))).add
        (continuousOn_const.mul continuousOn_id)).add continuousOn_const).neg)
    (fun _ _ v _ ↦ by simp_rw [hX2]; exact hd_Fm v)
    (fun _ _ v _ ↦ by
      dsimp [Fm']
      exact ((((hasDerivAt_pow 2 v).const_mul (81 / 2000000000 : ℝ)).add
        ((hasDerivAt_id' v).const_mul (81 / 10000000 : ℝ))).add_const
        (63 / 50000 : ℝ)).neg.congr_deriv (by dsimp [Fm'']; norm_num; ring))
    (fun _ _ v hv ↦ by dsimp [Fm'']; nlinarith [hv.1, hv.2])
    (fun _ _ ↦ by norm_num)
    (fun t _ ↦ by
      have hFm1 : HasDerivAt (fun u ↦ -minFuelExampleDrag (X t 2) u * minFuelExampleCs u)
          (-(9 / 2000 : ℝ)) 200 := by
        simp_rw [hX2]; exact (hd_Fm 200).congr_deriv (by dsimp [Fm']; norm_num)
      refine (hasDerivAt_surrogateHamiltonian_speed W minFuelExampleDrag minFuelExampleCs g
        (X t) (lam t) 200 0 (-(9 / 2000 : ℝ)) hFm1).congr_deriv ?_
      simp only [lam, Real.cos_zero, Real.sin_zero]; norm_num)
  intro t ht
  exact ⟨(hres t ht).2.2.1, (hres t ht).2.2.2.2.2.1, (hres t ht).2.2.2.2.2.2⟩

end Papers.arxiv_2509_00972
