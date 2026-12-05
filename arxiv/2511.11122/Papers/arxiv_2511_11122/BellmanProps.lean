module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Huang, Dante Kalise, Hicham
   Kouhkouh, "Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence
   Rates", arXiv:2511.11122, https://arxiv.org/abs/2511.11122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2511_11122.CostAndLipschitz
public import Papers.arxiv_2511_11122.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Dynamic Programming Principle and Bellman Properties

Minimal-value characterization, Dynamic Programming Principle, Bellman monotone functional
`bellmanMonotoneFun`,
shifted Assumption `(B)` transfer and negative-minimum counterexample, and Remark 3.4
(`arXiv:2511.11122`).

## Source correspondence
- Section 2 (`main.tex:385-457`) and Appendix B (`main.tex:2253-2353`): Propositions
  `\ref{prop: min_equality}`, `\ref{prop: DPP}`, `\ref{Prop: h}`.
- Section 3 (`main.tex:465-467`, `main.tex:737-752`).

## Formalization notes
- **Section 3 (`main.tex:465-467`, Assumption `(B)`)**: `K * valueFun lam M f x ≤ f x` implies
  `K * shiftedValueFun lam M f x ≤ shiftedObj f x` when `0 ≤ globalMinVal f`
  (`HasValuePL.to_shifted`), whereas for `globalMinVal f < 0` it can fail
  (`exists_hasValuePL_not_hasShiftedValuePL`).
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2511_11122
variable {n : ℕ}

private lemma integral_interval_exp_neg_mul {lam T : ℝ} (hlam : 0 < lam) :
    ∫ s in (0 : ℝ)..T, Real.exp (-lam * s) = (1 - Real.exp (-lam * T)) / lam := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun r ↦ Real.exp (-lam * r) / (-lam)) (Real.exp (-lam * s)) s := fun s _ ↦ by
    have h1 := ((hasDerivAt_id s).const_mul (-lam)).exp.div_const (-lam)
    simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ (neg_ne_zero.2 hlam.ne')] using h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 T), mul_zero, Real.exp_zero]
  have hne := hlam.ne'; field_simp; ring

private lemma integral_Ioi_ite_le_exp {lam T c : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) :
    IntegrableOn (fun s ↦ if s ≤ T then c * Real.exp (-lam * s) else 0) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (if s ≤ T then c * Real.exp (-lam * s) else 0) =
        c * (1 - Real.exp (-lam * T)) / lam := by
  have hE0 : IntegrableOn (fun s ↦ c * Real.exp (-lam * s)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) 0).const_mul c
  have hE : IntegrableOn (fun s ↦ c * Real.exp (-lam * s)) (Ioc 0 T) :=
    hE0.mono_set (Ioc_subset_Ioi_self : Ioc 0 T ⊆ Ioi 0)
  have hEq : EqOn (fun s ↦ if s ≤ T then c * Real.exp (-lam * s) else 0)
      ((Ioc 0 T).indicator fun s ↦ c * Real.exp (-lam * s)) (Ioi 0) := fun s hs ↦ by
    dsimp only; split_ifs with hsT
    · exact (indicator_of_mem (s := Ioc (0 : ℝ) T) (⟨hs.out, hsT⟩ : s ∈ Ioc (0 : ℝ) T)
        (fun s ↦ c * Real.exp (-lam * s))).symm
    · exact (indicator_of_notMem (s := Ioc (0 : ℝ) T) (fun (h : s ∈ Ioc (0 : ℝ) T) ↦ hsT h.2)
        (fun s ↦ c * Real.exp (-lam * s))).symm
  refine ⟨(hE.integrable_indicator measurableSet_Ioc).integrableOn.congr_fun
    (fun s hs ↦ (hEq hs).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.2 (Ioc_subset_Ioi_self : Ioc 0 T ⊆ Ioi 0), ← intervalIntegral.integral_of_le hT,
    intervalIntegral.integral_const_mul, integral_interval_exp_neg_mul hlam]; ring

private lemma continuousOn_primitive_Ici {g : ℝ → ℝ}
    (hg : ∀ T ≥ 0, IntervalIntegrable g volume 0 T) :
    ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, g r) (Ici 0) := by
  intro s hs; have hT : 0 ≤ s + 1 := by linarith [mem_Ici.1 hs]
  have hc := ((hg _ hT).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn
  rw [uIcc_of_le hT] at hc
  exact (hc s ⟨mem_Ici.1 hs, le_of_lt (lt_add_one s)⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.2 ⟨Iio (s + 1), isOpen_Iio, lt_add_one s, fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩)

/-! #### Proposition 2.2 -/
/-- `fLow ≤ lam * valueFun lam M f x`. -/
theorem lam_mul_valueFun_ge {lam M fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hlam : 0 < lam) (hM : 0 ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) : fLow ≤ lam * valueFun lam M f x := by
  have h := mul_le_mul_of_nonneg_left (le_valueFun hlam hM hf x) hlam.le
  rwa [mul_div_cancel₀ _ hlam.ne'] at h
/-- `lam * valueFun lam M f x = fLow` iff
`x ∈ globalMinimizers f`. -/
theorem lam_mul_valueFun_eq_iff {lam M fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hlam : 0 < lam) (hM : 0 ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    lam * valueFun lam M f x = fLow ↔ x ∈ globalMinimizers f := by
  constructor
  · intro heq; rw [mem_globalMinimizers_iff, ← hf.low_eq_globalMinVal]; by_contra hne
    have hpos : 0 < f x - fLow :=
      lt_of_le_of_ne (sub_nonneg.2 (hf.le_apply x)) (sub_ne_zero.2 hne).symm
    set η := (f x - fLow) / 2; have hη_def : η = (f x - fLow) / 2 := by rfl
    have hη : 0 < η := by positivity
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hf.continuous.continuousAt η hη
    set T := δ / (M + 1); have hT : 0 < T := div_pos hδ (by linarith)
    have hlow : η * (1 - Real.exp (-lam * T)) / lam ≤ shiftedValueFun lam M f x := by
      rw [shiftedValueFun_def]
      refine le_valueFun_of_forall hM fun α hα ↦ ?_
      obtain ⟨hI0, hint_T⟩ := integral_Ioi_ite_le_exp (c := η) hlam hT.le
      have hmono := setIntegral_mono_on hI0
        (hα.costFunctional_integrableOn hlam hf.shiftedObj x) measurableSet_Ioi fun s hs ↦ ?_
      · rw [hint_T, ← costFunctional_apply] at hmono; exact hmono
      · split_ifs with hsT
        · have hdist : dist (ctrlTrajectory x α s) x < δ := by
            rw [dist_eq_norm]; have hnb := norm_ctrlTrajectory_sub_le x hα le_rfl hs.out.le
            rw [ctrlTrajectory_zero, sub_zero, abs_of_nonneg hs.out.le] at hnb
            calc ‖ctrlTrajectory x α s - x‖ ≤ M * s := hnb
              _ ≤ M * T := mul_le_mul_of_nonneg_left hsT hM
              _ < (M + 1) * T := by nlinarith
              _ = δ := by dsimp [T]; field_simp
          have hfx := hball hdist; rw [Real.dist_eq] at hfx
          have hf_s : η ≤ Papers.arxiv_2511_11122.shiftedObj f (ctrlTrajectory x α s) := by
            simp only [Papers.arxiv_2511_11122.shiftedObj_apply, ← hf.low_eq_globalMinVal]
            linarith [(abs_lt.1 hfx).1, hη_def]
          exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ‖α s‖]) (Real.exp_pos _).le
        · exact mul_nonneg (add_nonneg (by positivity) (hf.shiftedObj.le_apply _))
            (Real.exp_pos _).le
    have hpos_lb : 0 < η * (1 - Real.exp (-lam * T)) / lam :=
      div_pos (mul_pos hη (sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith)))) hlam
    have hsh0 : shiftedValueFun lam M f x = 0 := by
      rw [shiftedValueFun_eq_valueFun_sub hlam hM hf x, ← hf.low_eq_globalMinVal]
      field_simp; linarith
    linarith
  · intro hx; rw [mem_globalMinimizers_iff, ← hf.low_eq_globalMinVal] at hx
    have hv := mul_le_mul_of_nonneg_left (valueFun_le_div hlam hM hf x) hlam.le
    rw [mul_div_cancel₀ _ hlam.ne', hx] at hv
    exact le_antisymm hv (lam_mul_valueFun_ge hf hlam hM x)
lemma shiftedValueFun_eq_zero_iff {lam M fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hlam : 0 < lam) (hM : 0 ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) : shiftedValueFun lam M f x = 0 ↔ x ∈ globalMinimizers f := by
  rw [shiftedValueFun_eq_valueFun_sub hlam hM hf x, ← hf.low_eq_globalMinVal, sub_eq_zero,
    ← lam_mul_valueFun_eq_iff hf hlam hM x]
  exact ⟨fun h ↦ by rw [h, mul_div_cancel₀ _ hlam.ne'],
    fun h ↦ by rw [← h, mul_div_cancel_left₀ _ hlam.ne']⟩

/-! #### Dynamic Programming Principle -/
private lemma dpp_rhs_bddBelow {lam M fLow fHigh t : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hM : 0 ≤ M) (ht : 0 ≤ t) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) :
    BddBelow {v | ∃ α, IsAdmissibleCtrl M α ∧
      v = (∫ s in (0 : ℝ)..t, ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) *
        Real.exp (-lam * s)) + Real.exp (-lam * t) * valueFun lam M f (ctrlTrajectory x α t)} := by
  refine ⟨fLow / lam, ?_⟩; rintro _ ⟨α, hα, rfl⟩
  have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
    ((hα.costFunctional_integrableOn hlam hf x).mono_set (Ioc_subset_Ioi_self : Ioc 0 t ⊆ Ioi 0))
  have hc : Continuous fun s : ℝ ↦ fLow * Real.exp (-lam * s) := by fun_prop
  have h1 := intervalIntegral.integral_mono_on ht (hc.intervalIntegrable 0 t) hI fun s _ ↦
    mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ‖α s‖, hf.le_apply (ctrlTrajectory x α s)])
      (Real.exp_pos _).le
  rw [intervalIntegral.integral_const_mul, integral_interval_exp_neg_mul hlam] at h1
  linarith [mul_le_mul_of_nonneg_left (le_valueFun hlam hM hf (ctrlTrajectory x α t))
    (Real.exp_pos (-lam * t)).le, show fLow / lam = fLow * ((1 - Real.exp (-lam * t)) / lam) +
      Real.exp (-lam * t) * (fLow / lam) by ring]
/-- Dynamic Programming Principle for `valueFun`. -/
theorem valueFun_dpp {lam M fLow fHigh t : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hM : 0 ≤ M) (ht : 0 ≤ t) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) :
    valueFun lam M f x = sInf {v | ∃ α, IsAdmissibleCtrl M α ∧
      v = (∫ s in (0 : ℝ)..t,
        ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s)) +
        Real.exp (-lam * t) * valueFun lam M f (ctrlTrajectory x α t)} := by
  set S := {v | ∃ α, IsAdmissibleCtrl M α ∧ v = (∫ s in (0 : ℝ)..t,
    ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s)) +
    Real.exp (-lam * t) * valueFun lam M f (ctrlTrajectory x α t)}
  have hSne : S.Nonempty := ⟨_, fun _ ↦ 0, IsAdmissibleCtrl.zero hM, rfl⟩
  refine le_antisymm ?_ (le_valueFun_of_forall hM fun α hα ↦ ?_)
  · suffices hε : ∀ ε > 0, valueFun lam M f x ≤ sInf S + ε by
      by_contra hlt; linarith [hε ((valueFun lam M f x - sInf S) / 2) (by linarith)]
    intro ε hε
    suffices hle : ∀ α, IsAdmissibleCtrl M α → valueFun lam M f x - ε ≤ (∫ s in (0 : ℝ)..t,
        ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s)) +
        Real.exp (-lam * t) * valueFun lam M f (ctrlTrajectory x α t) by
      linarith [le_csInf hSne fun _ ⟨α, hα, hv⟩ ↦ hv ▸ hle α hα]
    intro α hα; set z := ctrlTrajectory x α t
    obtain ⟨_, ⟨αε, hαε, rfl⟩, hcostε⟩ := exists_lt_of_csInf_lt (valueFun_nonempty hM z)
      (by rw [← valueFun_def]; exact lt_add_of_pos_right (valueFun lam M f z) hε)
    have hval_le := valueFun_le_costFunctional hlam hf (x := x) (hα.piecewise hαε (T := t))
    have hpw_eq := costFunctional_piecewise hlam ht hf x hα hαε
    have hexp_le : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left hcostε.le (Real.exp_pos (-lam * t)).le]
  · rw [costFunctional_split hlam ht hf x hα]
    linarith [csInf_le (dpp_rhs_bddBelow hlam hM ht hf x) ⟨α, hα, rfl⟩,
      mul_le_mul_of_nonneg_left (valueFun_le_costFunctional hlam hf
        (x := ctrlTrajectory x α t) (hα.shift ht)) (Real.exp_pos (-lam * t)).le]
/-- Dynamic Programming Principle for `shiftedValueFun`. -/
theorem shiftedValueFun_dpp {lam M fLow fHigh t : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hM : 0 ≤ M) (ht : 0 ≤ t) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) :
    shiftedValueFun lam M f x = sInf {v | ∃ α, IsAdmissibleCtrl M α ∧
      v = (∫ s in (0 : ℝ)..t,
        ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + shiftedObj f (ctrlTrajectory x α s)) * Real.exp (-lam * s)) +
        Real.exp (-lam * t) * shiftedValueFun lam M f (ctrlTrajectory x α t)} := by
  simpa [shiftedValueFun_def] using valueFun_dpp hlam hM ht hf.shiftedObj x
/-! #### Proposition 2.4: Bellman monotone functional along trajectories -/
/-- Bellman monotone functional `h(t)` along `ctrlTrajectory x α`. -/
def bellmanMonotoneFun (lam M : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  (∫ s in Ioo (0 : ℝ) t, ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) *
    Real.exp (-lam * s)) + Real.exp (-lam * t) * valueFun lam M f (ctrlTrajectory x α t)
lemma bellmanMonotoneFun_def (lam M : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) :
    bellmanMonotoneFun lam M f x α = fun t ↦ (∫ s in Ioo (0 : ℝ) t,
      ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s)) +
      Real.exp (-lam * t) * valueFun lam M f (ctrlTrajectory x α t) := by rfl
@[simp, grind =] lemma bellmanMonotoneFun_apply (lam M : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    bellmanMonotoneFun lam M f x α t = (∫ s in Ioo (0 : ℝ) t,
      ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s)) +
      Real.exp (-lam * t) * valueFun lam M f (ctrlTrajectory x α t) := by rfl
lemma bellmanMonotoneFun_zero (lam M : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) :
    bellmanMonotoneFun lam M f x α 0 = valueFun lam M f x := by simp [bellmanMonotoneFun_apply]
private lemma bellmanMonotoneFun_eq_intervalIntegral {lam M : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    bellmanMonotoneFun lam M f x α t = (∫ s in (0 : ℝ)..t,
      ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s)) +
      Real.exp (-lam * t) * valueFun lam M f (ctrlTrajectory x α t) := by
  rw [bellmanMonotoneFun_apply, intervalIntegral.integral_of_le ht,
    setIntegral_congr_set Ioo_ae_eq_Ioc]
private lemma bellmanMonotoneFun_le_costFunctional {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hα : IsAdmissibleCtrl M α) {t : ℝ} (ht : 0 ≤ t) :
    bellmanMonotoneFun lam M f x α t ≤ costFunctional lam f x α := by
  rw [bellmanMonotoneFun_eq_intervalIntegral x α ht, costFunctional_split hlam ht hf x hα]
  linarith [mul_le_mul_of_nonneg_left
    (valueFun_le_costFunctional hlam hf (x := ctrlTrajectory x α t) (hα.shift ht))
    (Real.exp_pos (-lam * t)).le]
/-- Proposition 2.4(i): `bellmanMonotoneFun lam M f x α` is nondecreasing on
`[0, ∞)` for every `M`-admissible control `α`. -/
theorem bellmanMonotoneFun_monotoneOn {lam M fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh) (x : EuclideanSpace ℝ (Fin n))
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hα : IsAdmissibleCtrl M α) :
    MonotoneOn (bellmanMonotoneFun lam M f x α) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rw [bellmanMonotoneFun_eq_intervalIntegral x α ht₁,
    bellmanMonotoneFun_eq_intervalIntegral x α ht₂]
  have hI := hα.costFunctional_integrableOn hlam hf x
  have hI01 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁).2
    (hI.mono_set (Ioc_subset_Ioi_self : Ioc 0 t₁ ⊆ Ioi 0))
  have hI12 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).2
    (hI.mono_set fun _ hs ↦ ht₁.trans_lt hs.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals hI01 hI12]
  have hshift_int : ∫ s in t₁..t₂, ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) *
      Real.exp (-lam * s) = Real.exp (-lam * t₁) *
      ∫ s in (0 : ℝ)..(t₂ - t₁), ((1 / 2 : ℝ) * ‖α (s + t₁)‖ ^ 2 +
        f (ctrlTrajectory (ctrlTrajectory x α t₁) (fun r ↦ α (r + t₁)) s)) *
          Real.exp (-lam * s) := by
    have hc := intervalIntegral.integral_comp_add_right
      (fun r ↦ ((1 / 2 : ℝ) * ‖α r‖ ^ 2 + f (ctrlTrajectory x α r)) * Real.exp (-lam * r)) t₁
      (a := 0) (b := t₂ - t₁)
    rw [zero_add, sub_add_cancel] at hc; rw [← hc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_; filter_upwards with s hs
    rw [ctrlTrajectory_shift x hα ht₁ (uIoc_of_le (sub_nonneg.2 hle) ▸ hs).1.le,
      show -lam * (s + t₁) = -lam * t₁ + -lam * s by ring, Real.exp_add]; ring
  have hdpp_le : valueFun lam M f (ctrlTrajectory x α t₁) ≤
      (∫ s in (0 : ℝ)..(t₂ - t₁), ((1 / 2 : ℝ) * ‖α (s + t₁)‖ ^ 2 +
        f (ctrlTrajectory (ctrlTrajectory x α t₁) (fun r ↦ α (r + t₁)) s)) * Real.exp (-lam * s)) +
      Real.exp (-lam * (t₂ - t₁)) * valueFun lam M f (ctrlTrajectory x α t₂) := by
    rw [valueFun_dpp hlam hα.nonneg_bound (sub_nonneg.2 hle) hf (ctrlTrajectory x α t₁),
      ← show ctrlTrajectory (ctrlTrajectory x α t₁) (fun r ↦ α (r + t₁)) (t₂ - t₁) =
        ctrlTrajectory x α t₂ by
          rw [ctrlTrajectory_shift x hα ht₁ (sub_nonneg.2 hle), sub_add_cancel]]
    exact csInf_le (dpp_rhs_bddBelow hlam hα.nonneg_bound (sub_nonneg.2 hle) hf _)
      ⟨fun r ↦ α (r + t₁), hα.shift ht₁, rfl⟩
  have hmul := mul_le_mul_of_nonneg_left hdpp_le (Real.exp_pos (-lam * t₁)).le
  rw [hshift_int, show Real.exp (-lam * t₂) = Real.exp (-lam * t₁) * Real.exp (-lam * (t₂ - t₁)) by
    rw [← Real.exp_add]; congr 1; ring]; linarith
/-- Proposition 2.4(ii): `bellmanMonotoneFun lam M f x α` is constant on
`[0, ∞)` if and only if `α` is an optimal control at `x`. -/
theorem bellmanMonotoneFun_const_iff_isOptimalCtrl {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (x : EuclideanSpace ℝ (Fin n)) {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hα : IsAdmissibleCtrl M α) :
    (∀ t₁ ∈ Ici 0, ∀ t₂ ∈ Ici 0,
      bellmanMonotoneFun lam M f x α t₁ = bellmanMonotoneFun lam M f x α t₂) ↔
      IsOptimalCtrl lam M f x α := by
  constructor
  · intro hconst; rw [isOptimalCtrl_iff]; refine ⟨hα, ?_⟩
    have hlim_int : Tendsto (fun t ↦ ∫ s in Ioo (0 : ℝ) t,
        ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s))
        atTop (𝓝 (costFunctional lam f x α)) := by
      rw [costFunctional_apply]
      refine (intervalIntegral_tendsto_integral_Ioi 0
        (hα.costFunctional_integrableOn hlam hf x) tendsto_id).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [id_eq, intervalIntegral.integral_of_le ht, setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hlim_tail : Tendsto (fun t ↦
        Real.exp (-lam * t) * valueFun lam M f (ctrlTrajectory x α t)) atTop (𝓝 0) := by
      let B := max |fLow / lam| |fHigh / lam|
      have hB : ∀ t : ℝ, ‖Real.exp (-lam * t) * valueFun lam M f (ctrlTrajectory x α t)‖ ≤
          B * Real.exp (-lam * t) := fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hv := abs_le_max_abs_abs (le_valueFun hlam hα.nonneg_bound hf (ctrlTrajectory x α t))
          (valueFun_le_high_div hlam hα.nonneg_bound hf (ctrlTrajectory x α t))
        nlinarith [Real.exp_pos (-lam * t)]
      have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_const_nhds.neg_mul_atTop (neg_neg_of_pos hlam) tendsto_id)
      exact tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) hB (by simpa only [mul_zero] using h1.const_mul B))
    have hlim_const : Tendsto (bellmanMonotoneFun lam M f x α) atTop (𝓝 (valueFun lam M f x)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [← bellmanMonotoneFun_zero lam M f x α, hconst 0 le_rfl t ht])
    exact tendsto_nhds_unique
      (by simpa only [bellmanMonotoneFun_def, add_zero] using hlim_int.add hlim_tail) hlim_const
  · intro hopt t₁ ht₁ t₂ ht₂
    have hmono := bellmanMonotoneFun_monotoneOn hlam hf x hα
    have heq (t : ℝ) (ht : 0 ≤ t) : bellmanMonotoneFun lam M f x α t = valueFun lam M f x :=
      le_antisymm ((bellmanMonotoneFun_le_costFunctional hlam hf hα ht).trans hopt.cost_eq.le)
        (by simpa only [bellmanMonotoneFun_zero] using hmono le_rfl ht ht)
    rw [heq t₁ ht₁, heq t₂ ht₂]
/-! #### Assumption `(B)` shift lemma, erratum witness, and Remark 3.4 -/
/-- When `0 ≤ fLow`, Assumption `(B)` (`K * u_λ(x) ≤ f(x)`) implies shifted Assumption `(B)`. -/
lemma HasValuePL.to_shifted {lam M K fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hfLow : 0 ≤ fLow) (hM : 0 ≤ M)
    (hPL : HasValuePL lam M K f) : HasShiftedValuePL lam M K f := by
  rw [hasShiftedValuePL_iff]
  refine ⟨hPL.lam_pos, hPL.lam_lt_K, fun x ↦ ?_⟩
  rw [shiftedValueFun_eq_valueFun_sub hPL.lam_pos hM hf x, shiftedObj_apply,
    ← hf.low_eq_globalMinVal]
  have h2 : fLow = lam * (fLow / lam) := by field_simp [hPL.lam_pos.ne']
  nlinarith [hPL.lam_lt_K.le, div_nonneg hfLow hPL.lam_pos.le, hPL.le_obj x]
/-- Counterexample: when `globalMinVal f < 0`, Assumption `(B)` can
hold for all `x` even while `HasShiftedValuePL` fails (`n = 1, λ = 1, M = 1000, K = 10`). -/
theorem exists_hasValuePL_not_hasShiftedValuePL :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (fLow fHigh : ℝ),
      IsNiceObj f fLow fHigh ∧ HasValuePL 1 1000 10 f ∧ ¬ HasShiftedValuePL 1 1000 10 f := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ -1000 + min ‖z‖ 1
  have hf_nice : IsNiceObj f (-1000) (-999) := by
    have hb : ∀ z, -1000 ≤ f z ∧ f z ≤ -999 := fun z ↦
      ⟨by linarith [le_min (norm_nonneg z) zero_le_one], by linarith [min_le_right ‖z‖ (1 : ℝ)]⟩
    exact isNiceObj_iff.2 ⟨by fun_prop, hb, le_antisymm (le_globalMinVal fun z ↦ (hb z).1)
      (by simpa [f] using globalMinVal_le ⟨-1000, fun _ ⟨z, hz⟩ ↦ hz ▸ (hb z).1⟩ 0)⟩
  refine ⟨f, -1000, -999, hf_nice, hasValuePL_iff.2 ⟨one_pos, by norm_num, fun z ↦ by
    linarith [valueFun_le_high_div (lam := 1) (M := 1000) one_pos (by norm_num) hf_nice z,
      hf_nice.le_apply z]⟩, fun hsh ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 1) := (1000 : ℝ) • (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  have hx_norm : ‖x‖ = 1000 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num),
      (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0, mul_one]
  have hfx : shiftedObj f x = 1 := by
    simp [shiftedObj_apply, f, ← hf_nice.low_eq_globalMinVal, hx_norm]
  have hlb : 1 / 3 ≤ shiftedValueFun 1 1000 f x := by
    rw [shiftedValueFun_def]
    refine le_valueFun_of_forall (by norm_num) fun α hα ↦ ?_
    obtain ⟨hI0, hint_half⟩ :=
      integral_Ioi_ite_le_exp (lam := 1) (T := 1 / 2) (c := 1) one_pos (by norm_num)
    have hmono := setIntegral_mono_on hI0
      (hα.costFunctional_integrableOn one_pos hf_nice.shiftedObj x) measurableSet_Ioi fun s hs ↦ ?_
    · have hexp : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
        have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
        rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).2 (by linarith)
      simp only [one_mul, div_one, neg_one_mul] at hint_half hmono
      have hcost_ge : 1 - Real.exp (-(1 / 2 : ℝ)) ≤
          costFunctional 1 (Papers.arxiv_2511_11122.shiftedObj f) x α := by
        rw [costFunctional_apply]; simpa only [neg_one_mul] using hint_half ▸ hmono
      linarith
    · split_ifs with hs12
      · have hdist := norm_ctrlTrajectory_sub_le x hα le_rfl hs.out.le
        rw [ctrlTrajectory_zero, sub_zero, abs_of_nonneg hs.out.le] at hdist
        have hnorm_y : 500 ≤ ‖ctrlTrajectory x α s‖ := by
          have htri := norm_sub_norm_le x (ctrlTrajectory x α s)
          have hrev : ‖x - ctrlTrajectory x α s‖ = ‖ctrlTrajectory x α s - x‖ := norm_sub_rev _ _
          linarith
        have hf_y : Papers.arxiv_2511_11122.shiftedObj f (ctrlTrajectory x α s) = 1 := by
          rw [Papers.arxiv_2511_11122.shiftedObj_apply, ← hf_nice.low_eq_globalMinVal]
          dsimp only [f]
          rw [min_eq_right (by linarith : (1 : ℝ) ≤ ‖ctrlTrajectory x α s‖)]
          norm_num
        rw [hf_y]; nlinarith [sq_nonneg ‖α s‖, Real.exp_pos (-1 * s)]
      · exact mul_nonneg (add_nonneg (by positivity) (hf_nice.shiftedObj.le_apply _))
          (Real.exp_pos _).le
  linarith [hsh.le_shiftedObj x]
lemma IsOptimalCtrl.isEpsOptimalTrajectory {lam M : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hopt : IsOptimalCtrl lam M f x α) {ε : ℝ} (hε : 0 ≤ ε) :
    IsEpsOptimalTrajectory lam M f x α ε := by
  rw [isEpsOptimalTrajectory_iff]; exact ⟨hopt.admissible, by linarith [hopt.cost_eq]⟩
lemma IsOptimalCtrl.isQuasiOptCtrl {lam M fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh) {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hopt : IsOptimalCtrl lam M f x α) :
    IsQuasiOptCtrl lam M f x α 0 0 := by
  rw [isQuasiOptCtrl_iff]
  refine ⟨hopt.admissible, le_rfl, fun _ _ ↦ le_rfl, memLp_top_const 0, ?_⟩
  rw [ae_restrict_iff' measurableSet_Ici]; filter_upwards with t ht
  have hcon := (bellmanMonotoneFun_const_iff_isOptimalCtrl hlam hf x hopt.admissible).2
    hopt 0 le_rfl t ht
  rw [bellmanMonotoneFun_zero, bellmanMonotoneFun_eq_intervalIntegral x α ht] at hcon
  have hsp := costFunctional_split hlam ht hf x hopt.admissible
  have htail_eq : costFunctional lam f (ctrlTrajectory x α t) (fun s ↦ α (s + t)) =
      valueFun lam M f (ctrlTrajectory x α t) :=
    mul_left_cancel₀ (Real.exp_pos (-lam * t)).ne' (by linarith [hopt.cost_eq])
  rw [shiftedCostFunctional_eq_costFunctional_sub hlam hf _ (hopt.admissible.shift ht),
    shiftedValueFun_eq_valueFun_sub hlam hopt.admissible.nonneg_bound hf _, htail_eq]; simp
/-- `IsQuasiOptCtrl` implies `IsEpsOptimalTrajectory` with
explicit bound `(eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal * (fHigh - fLow) / lam + ε₀`. -/
lemma IsQuasiOptCtrl.isEpsOptimalTrajectory {lam M fLow fHigh ε₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {η : ℝ → ℝ} (hlam : 0 < lam)
    (hf : IsNiceObj f fLow fHigh) {x : EuclideanSpace ℝ (Fin n)}
    {α : ℝ → EuclideanSpace ℝ (Fin n)} (hq : IsQuasiOptCtrl lam M f x α η ε₀) :
    IsEpsOptimalTrajectory lam M f x α
      ((eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal * (fHigh - fLow) / lam + ε₀) := by
  rw [isEpsOptimalTrajectory_iff]
  refine ⟨hq.admissible, ?_⟩
  set C_eta := (eLpNorm η ⊤ (volume.restrict (Ici 0))).toReal
  have hM := hq.admissible.nonneg_bound
  have hη_le : ∀ᵐ t ∂volume.restrict (Ici 0), η t ≤ C_eta := by
    have hlt := hq.eta_memLp.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hq.eta_memLp.aestronglyMeasurable] at hlt
    rw [show C_eta = (eLpNormEssSup η (volume.restrict (Ici 0))).toReal by
      simp [C_eta, eLpNorm_exponent_top hq.eta_memLp.aestronglyMeasurable]]
    filter_upwards [ae_le_eLpNormEssSup (f := η) (μ := volume.restrict (Ici 0))] with t ht
    exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).1
      ((ENNReal.ofReal_le_ofReal (le_abs_self _)).trans
        (by simpa [Real.eNorm_eq_ofReal_abs] using ht))
  have hpt : ∀ᵐ t ∂volume.restrict (Ici 0),
      shiftedCostFunctional lam f (ctrlTrajectory x α t) (fun s ↦ α (s + t)) ≤
        shiftedValueFun lam M f (ctrlTrajectory x α t) + C_eta * (fHigh - fLow) / lam + ε₀ := by
    filter_upwards [hq.ae_cost_le, hη_le] with t hqt hηt
    have hv_le := (shiftedValueFun_le_div hlam hM hf (ctrlTrajectory x α t)).trans
      (div_le_div_of_nonneg_right (sub_le_sub_right (hf.apply_le _) fLow) hlam.le)
    have hmul := (mul_le_mul_of_nonneg_right hηt (shiftedValueFun_nonneg hlam hM hf _)).trans
      (mul_le_mul_of_nonneg_left hv_le ENNReal.toReal_nonneg)
    nlinarith [mul_div_assoc C_eta (fHigh - fLow) lam]
  have hfreq : ∀ k : ℕ, ∃ t ∈ Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)),
      shiftedCostFunctional lam f (ctrlTrajectory x α t) (fun s ↦ α (s + t)) ≤
        shiftedValueFun lam M f (ctrlTrajectory x α t) + C_eta * (fHigh - fLow) / lam + ε₀ := by
    intro k; rw [ae_iff] at hpt; by_contra hnot
    have hvol : (0 : ℝ≥0∞) < volume.restrict (Ici 0) (Ioo 0 (1 / ((k : ℝ) + 1))) := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_left.2 (fun _ (h : _ ∈ Ioo (0 : ℝ) _) ↦ h.1.le), Real.volume_Ioo, sub_zero]
      exact ENNReal.ofReal_pos.2 (by positivity)
    exact hvol.ne' (measure_mono_null (s := Ioo 0 (1 / ((k : ℝ) + 1)))
      (t := {t | ¬ shiftedCostFunctional lam f (ctrlTrajectory x α t) (fun s ↦ α (s + t)) ≤
        shiftedValueFun lam M f (ctrlTrajectory x α t) + C_eta * (fHigh - fLow) / lam + ε₀})
      (fun t ht hle ↦ hnot ⟨t, ht, hle⟩) hpt)
  choose t ht_mem ht_ineq using hfreq
  have ht_within : Tendsto t atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (.of_forall fun k ↦ (ht_mem k).1.le) (.of_forall fun k ↦ (ht_mem k).2.le))
      (.of_forall fun k ↦ (ht_mem k).1.le)
  have hL_cont : ContinuousOn (fun s ↦
      shiftedCostFunctional lam f (ctrlTrajectory x α s) (fun r ↦ α (r + s))) (Ici 0) := by
    have hEq : EqOn (fun s ↦ shiftedCostFunctional lam f (ctrlTrajectory x α s) (fun r ↦ α (r + s)))
        (fun s ↦ Real.exp (lam * s) * (shiftedCostFunctional lam f x α - ∫ r in (0 : ℝ)..s,
          ((1 / 2 : ℝ) * ‖α r‖ ^ 2 +
            Papers.arxiv_2511_11122.shiftedObj f (ctrlTrajectory x α r)) *
            Real.exp (-lam * r))) (Ici 0) := fun s hs ↦ by
      have hsp := costFunctional_split hlam hs hf.shiftedObj x hq.admissible
      simp only [← shiftedCostFunctional_def] at hsp
      dsimp only
      rw [← show Real.exp (-lam * s) *
          shiftedCostFunctional lam f (ctrlTrajectory x α s) (fun r ↦ α (r + s)) =
          shiftedCostFunctional lam f x α - ∫ r in (0 : ℝ)..s,
            ((1 / 2 : ℝ) * ‖α r‖ ^ 2 +
              Papers.arxiv_2511_11122.shiftedObj f (ctrlTrajectory x α r)) *
              Real.exp (-lam * r) by linarith, ← mul_assoc, ← Real.exp_add]; simp
    have hprim := continuousOn_primitive_Ici fun T hT ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
        ((hq.admissible.costFunctional_integrableOn hlam hf.shiftedObj x).mono_set
          (Ioc_subset_Ioi_self : Ioc 0 T ⊆ Ioi 0))
    exact ((Continuous.continuousOn (by fun_prop)).mul (continuousOn_const.sub hprim)).congr hEq
  have hR_cont : ContinuousOn (fun s ↦ shiftedValueFun lam M f (ctrlTrajectory x α s) +
      C_eta * (fHigh - fLow) / lam + ε₀) (Ici 0) := by
    simp_rw [shiftedValueFun_def]
    exact (((continuous_valueFun hlam hM hf.shiftedObj).comp_continuousOn
      (ctrlTrajectory_continuousOn x hq.admissible)).add continuousOn_const).add continuousOn_const
  have h0_ineq := le_of_tendsto_of_tendsto ((hL_cont 0 le_rfl).tendsto.comp ht_within)
    ((hR_cont 0 le_rfl).tendsto.comp ht_within) (.of_forall ht_ineq)
  simp only [ctrlTrajectory_zero, add_zero] at h0_ineq
  rw [shiftedCostFunctional_eq_costFunctional_sub hlam hf x hq.admissible,
    shiftedValueFun_eq_valueFun_sub hlam hM hf x] at h0_ineq; linarith

end Papers.arxiv_2511_11122
end
