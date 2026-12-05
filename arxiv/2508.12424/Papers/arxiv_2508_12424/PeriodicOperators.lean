module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nolbert Morales and Edward A. Turner, "Generalized Quasispecies Model with Time Delays and Periodic
Fluctuations in Replication", arXiv:2508.12424 (arXiv:2508.12424v1),
https://arxiv.org/abs/2508.12424. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_12424/README.md. -/

public import PaperLib.Analysis.ODE.PeriodicBernoulli

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Periodic Banach Space and Abstract Mawhin Coincidence Operators

Abstract functional-analytic infrastructure for Section 3.1 (`\label{sec:results}`) of Nolbert
Morales and Edward A. Turner, *Generalized Quasispecies Model with Time Delays and Periodic
Fluctuations in Replication* (`arXiv:2508.12424v1`): periodic evaluation/lifts (`periodicEval`,
`ofPeriodic`, `loopToCircle`, `circleAvg`, `circleAvgCLM`), projections (`constPair`,
`constPairCLM`, `projP`, `projPRangeEquiv`, `projQ`), compact zero-mean primitive
(`zeroMeanPrimitive`, `compIntZeroMean`, `isCompact_closure_compIntZeroMean_image`), and Mawhin
operators/homotopies (`mawhinHomotopyMap`, `mawhinOp`, `continuousOn_mawhinHomotopyMap`,
`isCompact_closure_mawhinHomotopyMap_image`, `fixedPt_mawhinHomotopyMap_pos_iff`,
`convexOpHomotopy`, `continuous_convexOpHomotopy`, `bounded_convexOpHomotopy_image_closure`).
-/

@[expose] public section

namespace Papers.arxiv_2508_12424

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Topology

/-! ### 1. Periodic space `C_T ≃ C(AddCircle T, ℝ)` and time averages -/

/-- Pull back a continuous map `θ : C(AddCircle T, ℝ)` along `ℝ → AddCircle T`. -/
def periodicEval {T : ℝ} (θ : C(AddCircle T, ℝ)) (t : ℝ) : ℝ := θ (t : AddCircle T)

theorem periodicEval_def {T : ℝ} (θ : C(AddCircle T, ℝ)) (t : ℝ) :
    periodicEval θ t = θ (t : AddCircle T) := rfl
@[simp, grind =] theorem periodicEval_apply {T : ℝ} (θ : C(AddCircle T, ℝ)) (t : ℝ) :
    periodicEval θ t = θ (t : AddCircle T) := rfl

@[continuity, fun_prop] theorem continuous_periodicEval {T : ℝ} (θ : C(AddCircle T, ℝ)) :
    Continuous (periodicEval θ) := θ.continuous.comp (AddCircle.continuous_mk' T)

/-- `periodicEval θ` is `T`-periodic on `ℝ`. -/
theorem periodic_periodicEval {T : ℝ} (θ : C(AddCircle T, ℝ)) :
    Function.Periodic (periodicEval θ) T := fun t ↦ by
  simp only [periodicEval_apply, AddCircle.coe_add_period]

@[simp] theorem periodicEval_const (T c t : ℝ) :
    periodicEval (ContinuousMap.const (AddCircle T) c) t = c := rfl
@[simp] theorem periodicEval_add {T : ℝ} (θ₁ θ₂ : C(AddCircle T, ℝ)) (t : ℝ) :
    periodicEval (θ₁ + θ₂) t = periodicEval θ₁ t + periodicEval θ₂ t := rfl
@[simp] theorem periodicEval_sub {T : ℝ} (θ₁ θ₂ : C(AddCircle T, ℝ)) (t : ℝ) :
    periodicEval (θ₁ - θ₂) t = periodicEval θ₁ t - periodicEval θ₂ t := rfl
@[simp] theorem periodicEval_smul {T : ℝ} (c : ℝ) (θ : C(AddCircle T, ℝ)) (t : ℝ) :
    periodicEval (c • θ) t = c * periodicEval θ t := rfl

/-- Lift a continuous `T`-periodic function `g : ℝ → ℝ` (`0 < T`) to `C(AddCircle T, ℝ)`. -/
noncomputable def ofPeriodic (T : ℝ) [Fact (0 < T)] (g : ℝ → ℝ) (hg_cont : Continuous g)
    (hg_per : Function.Periodic g T) : C(AddCircle T, ℝ) where
  toFun := AddCircle.liftIco T 0 g
  continuous_toFun := AddCircle.liftIco_zero_continuous
    (by simpa only [zero_add] using (hg_per 0).symm) hg_cont.continuousOn

theorem ofPeriodic_def (T : ℝ) [Fact (0 < T)] (g : ℝ → ℝ) (hg_cont : Continuous g)
    (hg_per : Function.Periodic g T) :
    ⇑(ofPeriodic T g hg_cont hg_per) = AddCircle.liftIco T 0 g := rfl
@[simp] theorem ofPeriodic_apply (T : ℝ) [Fact (0 < T)] (g : ℝ → ℝ) (hg_cont : Continuous g)
    (hg_per : Function.Periodic g T) (x : AddCircle T) :
    ofPeriodic T g hg_cont hg_per x = AddCircle.liftIco T 0 g x := rfl

/-- Evaluation of `ofPeriodic T g` at `(t : AddCircle T)` equals `g t`. -/
theorem ofPeriodic_coe {T : ℝ} [Fact (0 < T)] {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g T) (t : ℝ) :
    ofPeriodic T g hg_cont hg_per (t : AddCircle T) = g t := by
  have hT : 0 < T := Fact.out
  let r : ℝ := Int.fract (t / T) * T
  have ht_eq : r + ⌊t / T⌋ • T = t := Int.fract_div_mul_self_add_zsmul_eq T t hT.ne'
  have hcoe : (t : AddCircle T) = (r : AddCircle T) := by
    rw [← ht_eq, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  rw [ofPeriodic_apply, hcoe,
    AddCircle.liftIco_zero_coe_apply (Int.fract_div_mul_self_mem_Ico T t hT)]
  conv_rhs => rw [← ht_eq]
  exact (hg_per.zsmul ⌊t / T⌋ r).symm

@[simp] theorem ofPeriodic_periodicEval {T : ℝ} [Fact (0 < T)] (θ : C(AddCircle T, ℝ)) :
    ofPeriodic T (periodicEval θ) (continuous_periodicEval θ) (periodic_periodicEval θ) = θ := by
  ext x; obtain ⟨t, -, rfl⟩ := AddCircle.eq_coe_Ico (p := T) x
  rw [ofPeriodic_coe, periodicEval_apply]

/-- Lift a continuous function `f : C([0, T], ℝ)` with `f(0) = f(T)` to `C(AddCircle T, ℝ)`. -/
noncomputable def loopToCircle {T : ℝ} [Fact (0 < T)] (f : C(Icc (0 : ℝ) T, ℝ))
    (hf : f ⟨0, left_mem_Icc.mpr (Fact.out : 0 < T).le⟩ =
      f ⟨T, right_mem_Icc.mpr (Fact.out : 0 < T).le⟩) : C(AddCircle T, ℝ) where
  toFun := AddCircle.liftIco T 0 fun t ↦ f (projIcc 0 T (Fact.out : 0 < T).le t)
  continuous_toFun := AddCircle.liftIco_zero_continuous
    (by simpa only [projIcc_left, projIcc_right] using hf)
    (f.continuous.comp continuous_projIcc).continuousOn

theorem loopToCircle_def {T : ℝ} [Fact (0 < T)] (f : C(Icc (0 : ℝ) T, ℝ))
    (hf : f ⟨0, left_mem_Icc.mpr (Fact.out : 0 < T).le⟩ =
      f ⟨T, right_mem_Icc.mpr (Fact.out : 0 < T).le⟩) : ⇑(loopToCircle f hf) =
      AddCircle.liftIco T 0 fun t ↦ f (projIcc 0 T (Fact.out : 0 < T).le t) := rfl
@[simp] theorem loopToCircle_apply {T : ℝ} [Fact (0 < T)] (f : C(Icc (0 : ℝ) T, ℝ))
    (hf : f ⟨0, left_mem_Icc.mpr (Fact.out : 0 < T).le⟩ =
      f ⟨T, right_mem_Icc.mpr (Fact.out : 0 < T).le⟩) (x : AddCircle T) : loopToCircle f hf x =
      AddCircle.liftIco T 0 (fun t ↦ f (projIcc 0 T (Fact.out : 0 < T).le t)) x := rfl

/-- On `[0, T]`, `loopToCircle f hf` agrees with `f`. -/
theorem loopToCircle_coe_of_mem {T : ℝ} [Fact (0 < T)] (f : C(Icc (0 : ℝ) T, ℝ))
    (hf : f ⟨0, left_mem_Icc.mpr (Fact.out : 0 < T).le⟩ =
      f ⟨T, right_mem_Icc.mpr (Fact.out : 0 < T).le⟩)
    {t : ℝ} (ht : t ∈ Icc 0 T) : loopToCircle f hf (t : AddCircle T) = f ⟨t, ht⟩ := by
  rw [loopToCircle_apply]
  rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
  · have hcoe : (t : AddCircle T) = ((0 : ℝ) : AddCircle T) := by
      rw [ht_eq, AddCircle.coe_period T, AddCircle.coe_zero]
    rw [hcoe, AddCircle.liftIco_zero_coe_apply (left_mem_Ico.mpr Fact.out), projIcc_left]
    exact hf.trans (congrArg f (Subtype.ext ht_eq.symm))
  · rw [AddCircle.liftIco_zero_coe_apply ⟨ht.1, ht_lt⟩, projIcc_of_mem (Fact.out : 0 < T).le ht]

/-- Time average `circleAvg θ = T⁻¹ * ∫ t in 0..T, periodicEval θ t` on `C(AddCircle T, ℝ)`. -/
noncomputable def circleAvg {T : ℝ} (θ : C(AddCircle T, ℝ)) : ℝ :=
  ODE.periodicAverage T (periodicEval θ)

theorem circleAvg_def {T : ℝ} (θ : C(AddCircle T, ℝ)) :
    circleAvg θ = ODE.periodicAverage T (periodicEval θ) := rfl
@[simp] theorem circleAvg_apply {T : ℝ} (θ : C(AddCircle T, ℝ)) :
    circleAvg θ = ODE.periodicAverage T (periodicEval θ) := rfl

/-- Time average of a constant function on `AddCircle T` is that constant. -/
theorem circleAvg_const {T : ℝ} [Fact (0 < T)] (c : ℝ) :
    circleAvg (ContinuousMap.const (AddCircle T) c) = c := by
  rw [circleAvg_def]; exact ODE.periodicAverage_const (Fact.out : 0 < T).ne' c

/-- Additivity of `Papers.arxiv_2508_12424.circleAvg`. -/
theorem circleAvg_add {T : ℝ} (θ₁ θ₂ : C(AddCircle T, ℝ)) :
    circleAvg (θ₁ + θ₂) = circleAvg θ₁ + circleAvg θ₂ :=
  ODE.periodicAverage_add ((continuous_periodicEval θ₁).intervalIntegrable 0 T)
    ((continuous_periodicEval θ₂).intervalIntegrable 0 T)

/-- Subtractivity of `Papers.arxiv_2508_12424.circleAvg`. -/
theorem circleAvg_sub {T : ℝ} (θ₁ θ₂ : C(AddCircle T, ℝ)) :
    circleAvg (θ₁ - θ₂) = circleAvg θ₁ - circleAvg θ₂ :=
  ODE.periodicAverage_sub ((continuous_periodicEval θ₁).intervalIntegrable 0 T)
    ((continuous_periodicEval θ₂).intervalIntegrable 0 T)

/-- Scalar multiplication law for `Papers.arxiv_2508_12424.circleAvg`. -/
theorem circleAvg_smul {T : ℝ} (c : ℝ) (θ : C(AddCircle T, ℝ)) :
    circleAvg (c • θ) = c * circleAvg θ :=
  ODE.periodicAverage_const_mul T c (periodicEval θ)

/-- Pointwise bound on `periodicEval θ` by the sup-norm on `C(AddCircle T, ℝ)`. -/
theorem abs_periodicEval_le_norm {T : ℝ} [Fact (0 < T)] (θ : C(AddCircle T, ℝ)) (t : ℝ) :
    |periodicEval θ t| ≤ ‖θ‖ := θ.norm_coe_le_norm (t : AddCircle T)

/-- The time average of `θ` is bounded in absolute value by `‖θ‖`. -/
theorem abs_circleAvg_le_norm {T : ℝ} [Fact (0 < T)] (θ : C(AddCircle T, ℝ)) :
    |circleAvg θ| ≤ ‖θ‖ := by
  have hT : 0 < T := Fact.out
  rw [circleAvg_def, ODE.periodicAverage_def, abs_mul, abs_inv, abs_of_pos hT]
  have hint : |∫ t in (0 : ℝ)..T, periodicEval θ t| ≤ ‖θ‖ * T := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hT] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T)
        (f := periodicEval θ) (C := ‖θ‖) fun t _ ↦ abs_periodicEval_le_norm θ t
  exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hT.le)).trans_eq
    (by rw [mul_left_comm, inv_mul_cancel₀ hT.ne', mul_one])

/-- `Papers.arxiv_2508_12424.circleAvg` bundled as a continuous linear functional. -/
noncomputable def circleAvgCLM {T : ℝ} [Fact (0 < T)] : C(AddCircle T, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := circleAvg, map_add' := circleAvg_add
      map_smul' := fun c θ ↦ by simp only [RingHom.id_apply, smul_eq_mul, circleAvg_smul] } 1
    fun θ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Real.norm_eq_abs]; exact abs_circleAvg_le_norm θ

theorem circleAvgCLM_def {T : ℝ} [Fact (0 < T)] : ⇑(circleAvgCLM (T := T)) = circleAvg := rfl
@[simp] theorem circleAvgCLM_apply {T : ℝ} [Fact (0 < T)] (θ : C(AddCircle T, ℝ)) :
    circleAvgCLM θ = circleAvg θ := rfl

@[continuity, fun_prop] theorem continuous_circleAvg {T : ℝ} [Fact (0 < T)] :
    Continuous (circleAvg (T := T)) := circleAvgCLM.continuous

/-! ### 2. Projections `P`, `Q` and compact operator `K(I - Q)` -/

/-- Constant pair `(const x, const y)` in `C(AddCircle T, ℝ) × C(AddCircle T, ℝ)`. -/
def constPair {T : ℝ} (x y : ℝ) : C(AddCircle T, ℝ) × C(AddCircle T, ℝ) :=
  (ContinuousMap.const (AddCircle T) x, ContinuousMap.const (AddCircle T) y)

theorem constPair_def {T : ℝ} (x y : ℝ) : constPair (T := T) x y =
    (ContinuousMap.const (AddCircle T) x, ContinuousMap.const (AddCircle T) y) := rfl
@[simp] theorem constPair_apply {T : ℝ} (x y : ℝ) : constPair (T := T) x y =
    (ContinuousMap.const (AddCircle T) x, ContinuousMap.const (AddCircle T) y) := rfl
theorem constPair_fst {T : ℝ} (x y : ℝ) :
    (constPair (T := T) x y).1 = ContinuousMap.const (AddCircle T) x := rfl
theorem constPair_snd {T : ℝ} (x y : ℝ) :
    (constPair (T := T) x y).2 = ContinuousMap.const (AddCircle T) y := rfl

theorem constPair_inj {T : ℝ} {x₁ y₁ x₂ y₂ : ℝ} :
    constPair (T := T) x₁ y₁ = constPair (T := T) x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨DFunLike.congr_fun (congrArg Prod.fst h) 0,
    DFunLike.congr_fun (congrArg Prod.snd h) 0⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

theorem norm_constPair {T : ℝ} [Fact (0 < T)] (x y : ℝ) :
    ‖constPair (T := T) x y‖ = max |x| |y| := by
  have hnorm : ∀ c : ℝ, ‖ContinuousMap.const (AddCircle T) c‖ = |c| := fun c ↦
    le_antisymm ((ContinuousMap.norm_le _ (abs_nonneg c)).mpr fun _ ↦ le_rfl)
      ((ContinuousMap.const (AddCircle T) c).norm_coe_le_norm 0)
  rw [Prod.norm_def, constPair_fst, constPair_snd, hnorm, hnorm]

/-- Linear isometric embedding `ℝ × ℝ →L[ℝ] C(AddCircle T, ℝ) × C(AddCircle T, ℝ)`. -/
noncomputable def constPairCLM {T : ℝ} [Fact (0 < T)] :
    (ℝ × ℝ) →L[ℝ] (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ constPair p.1 p.2
      map_add' := fun _ _ ↦ by ext <;> rfl, map_smul' := fun _ _ ↦ by ext <;> rfl } 1
    fun p ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_constPair, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]

theorem constPairCLM_def {T : ℝ} [Fact (0 < T)] :
    ⇑(constPairCLM (T := T)) = fun p ↦ constPair p.1 p.2 := rfl
@[simp] theorem constPairCLM_apply {T : ℝ} [Fact (0 < T)] (p : ℝ × ℝ) :
    constPairCLM (T := T) p = constPair p.1 p.2 := rfl

/-- Finite-rank evaluation projection `P[x₀, x₁] = (x₀(0), x₁(0))` onto constant pairs. -/
noncomputable def projP {T : ℝ} [Fact (0 < T)] :
    (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) →L[ℝ]
      (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ constPair (x.1 0) (x.2 0)
      map_add' := fun _ _ ↦ by ext <;> rfl, map_smul' := fun _ _ ↦ by ext <;> rfl } 1
    fun x ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_constPair, Prod.norm_def]
      exact max_le_max (x.1.norm_coe_le_norm 0) (x.2.norm_coe_le_norm 0)

theorem projP_def {T : ℝ} [Fact (0 < T)] :
    ⇑(projP (T := T)) = fun x ↦ constPair (x.1 0) (x.2 0) := rfl
@[simp] theorem projP_apply {T : ℝ} [Fact (0 < T)] (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    projP x = constPair (x.1 0) (x.2 0) := rfl

/-- `Papers.arxiv_2508_12424.projP` is idempotent. -/
theorem projP_idem {T : ℝ} [Fact (0 < T)] (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    projP (projP x) = projP x := rfl

/-- Membership in `LinearMap.range projP.toLinearMap` characterizes constant pairs. -/
theorem mem_range_projP_iff {T : ℝ} [Fact (0 < T)]
    (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    x ∈ LinearMap.range (projP (T := T)).toLinearMap ↔ ∃ a b : ℝ, x = constPair a b :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨y.1 0, y.2 0, hy.symm⟩, fun ⟨a, b, hab⟩ ↦ ⟨constPair a b, hab.symm⟩⟩

/-- Continuous linear isomorphism `ℝ × ℝ ≃L[ℝ] LinearMap.range projP.toLinearMap`. -/
noncomputable def projPRangeEquiv {T : ℝ} [Fact (0 < T)] :
    (ℝ × ℝ) ≃L[ℝ] LinearMap.range (projP (T := T)).toLinearMap where
  toFun p := ⟨constPair p.1 p.2, (mem_range_projP_iff _).mpr ⟨p.1, p.2, rfl⟩⟩
  invFun y := (y.1.1 0, y.1.2 0)
  map_add' _ _ := Subtype.ext (by ext <;> rfl)
  map_smul' _ _ := Subtype.ext (by ext <;> rfl)
  left_inv _ := rfl
  right_inv y := Subtype.ext <| by
    obtain ⟨a, b, hy⟩ := (mem_range_projP_iff y.1).mp y.2; dsimp only; rw [hy]; rfl
  continuous_toFun := constPairCLM.continuous.subtype_mk _
  continuous_invFun := (((continuous_eval_const (0 : AddCircle T)).comp continuous_fst).prodMk
    ((continuous_eval_const (0 : AddCircle T)).comp continuous_snd)).comp continuous_subtype_val

theorem projPRangeEquiv_def {T : ℝ} [Fact (0 < T)] : ⇑(projPRangeEquiv (T := T)) =
    fun p ↦ ⟨constPair p.1 p.2, (mem_range_projP_iff _).mpr ⟨p.1, p.2, rfl⟩⟩ := rfl
@[simp] theorem projPRangeEquiv_apply {T : ℝ} [Fact (0 < T)] (p : ℝ × ℝ) :
    projPRangeEquiv (T := T) p =
      ⟨constPair p.1 p.2, (mem_range_projP_iff _).mpr ⟨p.1, p.2, rfl⟩⟩ := rfl
theorem projPRangeEquiv_apply_val {T : ℝ} [Fact (0 < T)] (p : ℝ × ℝ) :
    (projPRangeEquiv (T := T) p : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) =
      constPair p.1 p.2 := rfl
@[simp] theorem projPRangeEquiv_symm_apply {T : ℝ} [Fact (0 < T)]
    (y : LinearMap.range (projP (T := T)).toLinearMap) :
    (projPRangeEquiv (T := T)).symm y = (y.1.1 0, y.1.2 0) := rfl

/-- The range of `Papers.arxiv_2508_12424.projP` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalRangeProjP {T : ℝ} [Fact (0 < T)] :
    FiniteDimensional ℝ (LinearMap.range (projP (T := T)).toLinearMap) :=
  (projPRangeEquiv (T := T)).toLinearEquiv.finiteDimensional

/-- Time-averaging projection `Q[θ₀, θ₁] = (circleAvg θ₀, circleAvg θ₁)`. -/
noncomputable def projQ {T : ℝ} [Fact (0 < T)] :
    (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) →L[ℝ]
      (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ constPair (circleAvg x.1) (circleAvg x.2)
      map_add' := fun x₁ x₂ ↦ by
        change constPair (circleAvg (x₁.1 + x₂.1)) (circleAvg (x₁.2 + x₂.2)) = _
        rw [circleAvg_add, circleAvg_add]; ext <;> rfl
      map_smul' := fun c x ↦ by
        change constPair (circleAvg (c • x.1)) (circleAvg (c • x.2)) = _
        rw [circleAvg_smul, circleAvg_smul]; ext <;> rfl } 1
    fun x ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, norm_constPair, Prod.norm_def]
      exact max_le_max (abs_circleAvg_le_norm x.1) (abs_circleAvg_le_norm x.2)

theorem projQ_def {T : ℝ} [Fact (0 < T)] :
    ⇑(projQ (T := T)) = fun x ↦ constPair (circleAvg x.1) (circleAvg x.2) := rfl
@[simp] theorem projQ_apply {T : ℝ} [Fact (0 < T)] (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    projQ x = constPair (circleAvg x.1) (circleAvg x.2) := rfl

/-- `Papers.arxiv_2508_12424.projQ` is idempotent. -/
theorem projQ_idem {T : ℝ} [Fact (0 < T)] (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    projQ (projQ x) = projQ x := by
  simp only [projQ_apply, constPair_fst, constPair_snd, circleAvg_const]

/-- `Papers.arxiv_2508_12424.projQ` takes values inside `LinearMap.range projP.toLinearMap`. -/
theorem projQ_mem_range_projP {T : ℝ} [Fact (0 < T)]
    (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    projQ x ∈ LinearMap.range (projP (T := T)).toLinearMap :=
  (mem_range_projP_iff _).mpr ⟨circleAvg x.1, circleAvg x.2, projQ_apply x⟩

/-- Continuity of the zero-mean integral primitive on `ℝ`. -/
theorem continuous_zeroMeanIntegral {T : ℝ} (θ : C(AddCircle T, ℝ)) :
    Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, (periodicEval θ s - circleAvg θ)) :=
  intervalIntegral.continuous_primitive
    (fun a b ↦ ((continuous_periodicEval θ).sub continuous_const).intervalIntegrable a b) 0

/-- `T`-periodicity of the zero-mean integral primitive on `ℝ`. -/
theorem periodic_zeroMeanIntegral {T : ℝ} [Fact (0 < T)] (θ : C(AddCircle T, ℝ)) :
    Function.Periodic (fun t ↦ ∫ s in (0 : ℝ)..t, (periodicEval θ s - circleAvg θ)) T := by
  have hT : 0 < T := Fact.out
  have hcont : Continuous (fun s ↦ periodicEval θ s - circleAvg θ) :=
    (continuous_periodicEval θ).sub continuous_const
  have hper : Function.Periodic (fun s ↦ periodicEval θ s - circleAvg θ) T := fun s ↦ by
    simp only [periodic_periodicEval θ s]
  have hzero : ∫ s in (0 : ℝ)..T, (periodicEval θ s - circleAvg θ) = 0 := by
    rw [intervalIntegral.integral_sub ((continuous_periodicEval θ).intervalIntegrable 0 T)
      (intervalIntegrable_const (μ := volume)), intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, circleAvg_def, ODE.periodicAverage_def, mul_inv_cancel_left₀ hT.ne', sub_self]
  intro t; dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 t)
    (hcont.intervalIntegrable t (t + T)), hper.intervalIntegral_add_eq t 0, zero_add, hzero,
    add_zero]

/-- Periodic zero-mean primitive lifting `t ↦ ∫ s in 0..t, (periodicEval θ s - circleAvg θ)`. -/
noncomputable def zeroMeanPrimitive {T : ℝ} [Fact (0 < T)] (θ : C(AddCircle T, ℝ)) :
    C(AddCircle T, ℝ) :=
  ofPeriodic T (fun t ↦ ∫ s in (0 : ℝ)..t, (periodicEval θ s - circleAvg θ))
    (continuous_zeroMeanIntegral θ) (periodic_zeroMeanIntegral θ)

theorem zeroMeanPrimitive_def {T : ℝ} [Fact (0 < T)] (θ : C(AddCircle T, ℝ)) :
    zeroMeanPrimitive θ =
      ofPeriodic T (fun t ↦ ∫ s in (0 : ℝ)..t, (periodicEval θ s - circleAvg θ))
        (continuous_zeroMeanIntegral θ) (periodic_zeroMeanIntegral θ) := rfl
@[simp] theorem zeroMeanPrimitive_apply {T : ℝ} [Fact (0 < T)] (θ : C(AddCircle T, ℝ))
    (x : AddCircle T) : zeroMeanPrimitive θ x =
      ofPeriodic T (fun t ↦ ∫ s in (0 : ℝ)..t, (periodicEval θ s - circleAvg θ))
        (continuous_zeroMeanIntegral θ) (periodic_zeroMeanIntegral θ) x := rfl

/-- Pointwise evaluation of `zeroMeanPrimitive θ` at `t : ℝ`. -/
theorem periodicEval_zeroMeanPrimitive {T : ℝ} [Fact (0 < T)] (θ : C(AddCircle T, ℝ)) (t : ℝ) :
    periodicEval (zeroMeanPrimitive θ) t =
      ∫ s in (0 : ℝ)..t, (periodicEval θ s - circleAvg θ) := by
  rw [periodicEval_apply, zeroMeanPrimitive_def]; exact ofPeriodic_coe _ _ t

/-- Fundamental theorem of calculus for `periodicEval (zeroMeanPrimitive θ)`. -/
theorem hasDerivAt_periodicEval_zeroMeanPrimitive {T : ℝ} [Fact (0 < T)]
    (θ : C(AddCircle T, ℝ)) (t : ℝ) :
    HasDerivAt (periodicEval (zeroMeanPrimitive θ)) (periodicEval θ t - circleAvg θ) t := by
  rw [funext (periodicEval_zeroMeanPrimitive θ)]
  exact ((continuous_periodicEval θ).sub continuous_const).integral_hasStrictDerivAt 0 t
    |>.hasDerivAt

/-- `zeroMeanPrimitive θ` vanishes at `0 : AddCircle T`. -/
theorem zeroMeanPrimitive_zero {T : ℝ} [Fact (0 < T)] (θ : C(AddCircle T, ℝ)) :
    zeroMeanPrimitive θ 0 = 0 := by
  simpa only [periodicEval_apply, AddCircle.coe_zero, intervalIntegral.integral_same] using
    periodicEval_zeroMeanPrimitive θ 0

/-- Uniform Lipschitz estimate on `ℝ` for `periodicEval (zeroMeanPrimitive θ)`. -/
theorem abs_periodicEval_zeroMeanPrimitive_sub_le {T : ℝ} [Fact (0 < T)]
    (θ : C(AddCircle T, ℝ)) (t₁ t₂ : ℝ) :
    |periodicEval (zeroMeanPrimitive θ) t₁ - periodicEval (zeroMeanPrimitive θ) t₂| ≤
      2 * ‖θ‖ * |t₁ - t₂| := by
  have hint : Continuous (fun s ↦ periodicEval θ s - circleAvg θ) :=
    (continuous_periodicEval θ).sub continuous_const
  rw [periodicEval_zeroMeanPrimitive, periodicEval_zeroMeanPrimitive,
    intervalIntegral.integral_interval_sub_left (hint.intervalIntegrable 0 t₁)
      (hint.intervalIntegrable 0 t₂)]
  have hbd : ∀ s ∈ uIoc t₂ t₁, ‖periodicEval θ s - circleAvg θ‖ ≤ 2 * ‖θ‖ := fun s _ ↦
    calc ‖periodicEval θ s - circleAvg θ‖ ≤ |periodicEval θ s| + |circleAvg θ| := (abs_sub _ _ : _)
      _ ≤ ‖θ‖ + ‖θ‖ := add_le_add (abs_periodicEval_le_norm θ s) (abs_circleAvg_le_norm θ)
      _ = 2 * ‖θ‖ := by ring
  simpa only [Real.norm_eq_abs, abs_sub_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- Sup-norm bound `‖zeroMeanPrimitive θ‖ ≤ 2 * T * ‖θ‖`. -/
theorem norm_zeroMeanPrimitive_le {T : ℝ} [Fact (0 < T)] (θ : C(AddCircle T, ℝ)) :
    ‖zeroMeanPrimitive θ‖ ≤ 2 * T * ‖θ‖ := by
  have hT : 0 < T := Fact.out
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico (p := T) x
  have hdiff := abs_periodicEval_zeroMeanPrimitive_sub_le θ t 0
  rw [periodicEval_apply, periodicEval_apply, AddCircle.coe_zero, zeroMeanPrimitive_zero,
    sub_zero, sub_zero, abs_of_nonneg ht.1] at hdiff
  exact hdiff.trans (by nlinarith [ht.2, norm_nonneg θ])

/-- Additivity of `Papers.arxiv_2508_12424.zeroMeanPrimitive`. -/
theorem zeroMeanPrimitive_add {T : ℝ} [Fact (0 < T)] (θ₁ θ₂ : C(AddCircle T, ℝ)) :
    zeroMeanPrimitive (θ₁ + θ₂) = zeroMeanPrimitive θ₁ + zeroMeanPrimitive θ₂ := by
  ext x; obtain ⟨t, -, rfl⟩ := AddCircle.eq_coe_Ico (p := T) x
  change periodicEval (zeroMeanPrimitive (θ₁ + θ₂)) t =
    periodicEval (zeroMeanPrimitive θ₁) t + periodicEval (zeroMeanPrimitive θ₂) t
  rw [periodicEval_zeroMeanPrimitive, periodicEval_zeroMeanPrimitive,
    periodicEval_zeroMeanPrimitive,
    show (fun s ↦ periodicEval (θ₁ + θ₂) s - circleAvg (θ₁ + θ₂)) =
      (fun s ↦ periodicEval θ₁ s - circleAvg θ₁) + (fun s ↦ periodicEval θ₂ s - circleAvg θ₂) from
      funext fun s ↦ by simp only [Pi.add_apply, periodicEval_add, circleAvg_add]; ring]
  exact intervalIntegral.integral_add
    ((continuous_periodicEval θ₁).sub continuous_const |>.intervalIntegrable 0 t)
    ((continuous_periodicEval θ₂).sub continuous_const |>.intervalIntegrable 0 t)

/-- Scalar multiplication law for `Papers.arxiv_2508_12424.zeroMeanPrimitive`. -/
theorem zeroMeanPrimitive_smul {T : ℝ} [Fact (0 < T)] (c : ℝ) (θ : C(AddCircle T, ℝ)) :
    zeroMeanPrimitive (c • θ) = c • zeroMeanPrimitive θ := by
  ext x; obtain ⟨t, -, rfl⟩ := AddCircle.eq_coe_Ico (p := T) x
  change periodicEval (zeroMeanPrimitive (c • θ)) t = c * periodicEval (zeroMeanPrimitive θ) t
  rw [periodicEval_zeroMeanPrimitive, periodicEval_zeroMeanPrimitive,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    simp only [periodicEval_smul, circleAvg_smul]; ring

@[simp] theorem zeroMeanPrimitive_const {T : ℝ} [Fact (0 < T)] (c : ℝ) :
    zeroMeanPrimitive (ContinuousMap.const (AddCircle T) c) = 0 := by
  ext x; obtain ⟨t, -, rfl⟩ := AddCircle.eq_coe_Ico (p := T) x
  rw [← periodicEval_apply, periodicEval_zeroMeanPrimitive]
  simp only [periodicEval_const, circleAvg_const, sub_self, intervalIntegral.integral_zero]; rfl

/-- Compact operator `K(I - Q)` sending `(θ₀, θ₁)` to
`(zeroMeanPrimitive θ₀, zeroMeanPrimitive θ₁)`. -/
noncomputable def compIntZeroMean {T : ℝ} [Fact (0 < T)] :
    (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) →L[ℝ]
      (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (zeroMeanPrimitive x.1, zeroMeanPrimitive x.2)
      map_add' := fun _ _ ↦ Prod.ext (zeroMeanPrimitive_add _ _) (zeroMeanPrimitive_add _ _)
      map_smul' := fun _ _ ↦ Prod.ext (zeroMeanPrimitive_smul _ _) (zeroMeanPrimitive_smul _ _) }
      (2 * T)
    fun x ↦ by
      have hT : 0 < T := Fact.out
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.norm_def]
      exact max_le ((norm_zeroMeanPrimitive_le x.1).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
        ((norm_zeroMeanPrimitive_le x.2).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))

theorem compIntZeroMean_def {T : ℝ} [Fact (0 < T)] :
    ⇑(compIntZeroMean (T := T)) = fun x ↦ (zeroMeanPrimitive x.1, zeroMeanPrimitive x.2) := rfl
@[simp] theorem compIntZeroMean_apply {T : ℝ} [Fact (0 < T)]
    (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    compIntZeroMean x = (zeroMeanPrimitive x.1, zeroMeanPrimitive x.2) := rfl

theorem compIntZeroMean_projQ {T : ℝ} [Fact (0 < T)]
    (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    compIntZeroMean (projQ x) = 0 := by
  simp only [compIntZeroMean_apply, projQ_apply, constPair_fst, constPair_snd,
    zeroMeanPrimitive_const]; rfl

/-- `compIntZeroMean (y - projQ y) = compIntZeroMean y`, confirming `compIntZeroMean = K(I - Q)`. -/
theorem compIntZeroMean_sub_projQ {T : ℝ} [Fact (0 < T)]
    (y : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    compIntZeroMean (y - projQ y) = compIntZeroMean y := by
  rw [map_sub, compIntZeroMean_projQ, sub_zero]

private lemma exists_nonneg_norm_bound {E : Type*} [SeminormedAddCommGroup E] {S : Set E}
    (hS : Bornology.IsBounded S) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, ‖x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hS.subset_closedBall 0
  exact ⟨max C 0, le_max_right _ _, fun x hx ↦
    (mem_closedBall_zero_iff.mp (hC hx)).trans (le_max_left _ _)⟩

private lemma isCompact_closure_zeroMeanPrimitive_image {T : ℝ} [Fact (0 < T)]
    {S : Set C(AddCircle T, ℝ)} (hS : Bornology.IsBounded S) :
    IsCompact (closure (zeroMeanPrimitive '' S)) := by
  have hT : 0 < T := Fact.out
  obtain ⟨M, _, hM⟩ := exists_nonneg_norm_bound hS
  let E := ContinuousMap.linearIsometryBoundedOfCompact (AddCircle T) ℝ ℝ
  let A : Set (AddCircle T →ᵇ ℝ) := E '' (zeroMeanPrimitive '' S)
  have hrange : ∀ f ∈ A, ∀ x : AddCircle T, f x ∈ Icc (-(2 * T * M)) (2 * T * M) := by
    rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩ x
    exact abs_le.mp (((zeroMeanPrimitive θ).norm_coe_le_norm x).trans
      ((norm_zeroMeanPrimitive_le θ).trans (mul_le_mul_of_nonneg_left (hM θ hθ) (by positivity))))
  have hequi : Equicontinuous ((↑) : A → AddCircle T → ℝ) := by
    intro x₀; rw [Metric.equicontinuousAt_iff_right]; intro ε hε
    obtain ⟨t₀, -, rfl⟩ := AddCircle.eq_coe_Ico (p := T) x₀
    let δ : ℝ := ε / (2 * M + 1)
    have hden : 0 < 2 * M + 1 := by linarith
    have hδ : 0 < δ := div_pos hε hden
    refine Filter.eventually_of_mem ((QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball).mem_nhds
      ⟨t₀, Metric.mem_ball_self hδ, rfl⟩) ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨_, ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩⟩
    have hdt : |t₀ - t| < δ := by
      simpa only [Real.dist_eq, abs_sub_comm] using Metric.mem_ball.mp ht
    calc dist (E (zeroMeanPrimitive θ) (t₀ : AddCircle T))
          (E (zeroMeanPrimitive θ) (t : AddCircle T))
        = |periodicEval (zeroMeanPrimitive θ) t₀ - periodicEval (zeroMeanPrimitive θ) t| := rfl
      _ ≤ 2 * ‖θ‖ * |t₀ - t| := abs_periodicEval_zeroMeanPrimitive_sub_le θ t₀ t
      _ ≤ 2 * M * δ := mul_le_mul (mul_le_mul_of_nonneg_left (hM θ hθ) zero_le_two) hdt.le
          (abs_nonneg _) (by positivity)
      _ < (2 * M + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
      _ = ε := mul_div_cancel₀ ε hden.ne'
  have hcompA := BoundedContinuousFunction.arzela_ascoli (Icc (-(2 * T * M)) (2 * T * M))
    isCompact_Icc A (fun f x hf ↦ hrange f hf x) hequi
  have himg : zeroMeanPrimitive '' S = E.toHomeomorph.symm '' A := by
    ext θ; constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨E (zeroMeanPrimitive φ), ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩, E.toHomeomorph.symm_apply_apply _⟩
    · rintro ⟨_, ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩, rfl⟩
      exact ⟨φ, hφ, E.toHomeomorph.symm_apply_apply _⟩
  rw [himg, ← E.toHomeomorph.symm.image_closure]
  exact hcompA.image E.toHomeomorph.symm.continuous

/-- `compIntZeroMean` maps bounded subsets of `C(AddCircle T, ℝ) × C(AddCircle T, ℝ)` to
relatively compact sets. -/
theorem isCompact_closure_compIntZeroMean_image {T : ℝ} [Fact (0 < T)]
    {B : Set (C(AddCircle T, ℝ) × C(AddCircle T, ℝ))} (hB : Bornology.IsBounded B) :
    IsCompact (closure (compIntZeroMean (T := T) '' B)) := by
  obtain ⟨M, _, hM⟩ := exists_nonneg_norm_bound hB
  have hb : ∀ f : C(AddCircle T, ℝ) × C(AddCircle T, ℝ) → C(AddCircle T, ℝ),
      (∀ x, ‖f x‖ ≤ ‖x‖) → Bornology.IsBounded (f '' B) := by
    intro f hf; refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; exact (hf x).trans (hM x hx)
  refine ((isCompact_closure_zeroMeanPrimitive_image (hb Prod.fst fun _ ↦ le_max_left _ _)).prod
    (isCompact_closure_zeroMeanPrimitive_image
      (hb Prod.snd fun _ ↦ le_max_right _ _))).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (isClosed_closure.prod isClosed_closure))
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨subset_closure ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩, subset_closure ⟨x.2, ⟨x, hx, rfl⟩, rfl⟩⟩

/-! ### 3. Abstract Mawhin coincidence operator `A`, homotopy `H`, and convex homotopies -/

/-- Mawhin homotopy map `F(λ, x) = P x + Q(N x) + λ • K(I - Q)(N x)`. -/
noncomputable def mawhinHomotopyMap {T : ℝ} [Fact (0 < T)]
    (N_op : C(AddCircle T, ℝ) × C(AddCircle T, ℝ) → C(AddCircle T, ℝ) × C(AddCircle T, ℝ))
    (lam : ℝ) (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    C(AddCircle T, ℝ) × C(AddCircle T, ℝ) :=
  projP x + projQ (N_op x) + lam • compIntZeroMean (N_op x - projQ (N_op x))

theorem mawhinHomotopyMap_def {T : ℝ} [Fact (0 < T)]
    (N_op : C(AddCircle T, ℝ) × C(AddCircle T, ℝ) → C(AddCircle T, ℝ) × C(AddCircle T, ℝ))
    (lam : ℝ) (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) : mawhinHomotopyMap N_op lam x =
      projP x + projQ (N_op x) + lam • compIntZeroMean (N_op x - projQ (N_op x)) := rfl
@[simp] theorem mawhinHomotopyMap_apply {T : ℝ} [Fact (0 < T)]
    (N_op : C(AddCircle T, ℝ) × C(AddCircle T, ℝ) → C(AddCircle T, ℝ) × C(AddCircle T, ℝ))
    (lam : ℝ) (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) : mawhinHomotopyMap N_op lam x =
      projP x + projQ (N_op x) + lam • compIntZeroMean (N_op x - projQ (N_op x)) := rfl

/-- Mawhin coincidence fixed-point operator `A[x] = P x + Q(N x) + K(I - Q)(N x)`. -/
noncomputable def mawhinOp {T : ℝ} [Fact (0 < T)]
    (N_op : C(AddCircle T, ℝ) × C(AddCircle T, ℝ) → C(AddCircle T, ℝ) × C(AddCircle T, ℝ))
    (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) : C(AddCircle T, ℝ) × C(AddCircle T, ℝ) :=
  mawhinHomotopyMap N_op 1 x

theorem mawhinOp_def {T : ℝ} [Fact (0 < T)] (N_op : C(AddCircle T, ℝ) × C(AddCircle T, ℝ) →
      C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    mawhinOp N_op x = mawhinHomotopyMap N_op 1 x := rfl
@[simp] theorem mawhinOp_apply {T : ℝ} [Fact (0 < T)] (N_op : C(AddCircle T, ℝ) × C(AddCircle T,
  ℝ) →
      C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    mawhinOp N_op x = mawhinHomotopyMap N_op 1 x := rfl
theorem mawhinHomotopyMap_one {T : ℝ} [Fact (0 < T)] (N_op : C(AddCircle T, ℝ) × C(AddCircle T, ℝ) →
      C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    mawhinHomotopyMap N_op 1 x = mawhinOp N_op x := rfl
theorem mawhinHomotopyMap_zero {T : ℝ} [Fact (0 < T)]
    (N_op : C(AddCircle T, ℝ) × C(AddCircle T, ℝ) → C(AddCircle T, ℝ) × C(AddCircle T, ℝ))
    (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    mawhinHomotopyMap N_op 0 x = projP x + projQ (N_op x) := by
  simp only [mawhinHomotopyMap_apply, zero_smul, add_zero]

/-- Simplified form of `mawhinHomotopyMap` using `compIntZeroMean_sub_projQ`. -/
theorem mawhinHomotopyMap_eq {T : ℝ} [Fact (0 < T)]
    (N_op : C(AddCircle T, ℝ) × C(AddCircle T, ℝ) → C(AddCircle T, ℝ) × C(AddCircle T, ℝ))
    (lam : ℝ) (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    mawhinHomotopyMap N_op lam x = projP x + projQ (N_op x) + lam • compIntZeroMean (N_op x) := by
  simp only [mawhinHomotopyMap_apply, compIntZeroMean_sub_projQ]

/-- At `λ = 0`, `mawhinHomotopyMap N_op 0 x` lies in `LinearMap.range projP.toLinearMap`. -/
theorem mawhinHomotopyMap_zero_mem_range_projP {T : ℝ} [Fact (0 < T)]
    (N_op : C(AddCircle T, ℝ) × C(AddCircle T, ℝ) → C(AddCircle T, ℝ) × C(AddCircle T, ℝ))
    (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    mawhinHomotopyMap N_op 0 x ∈ LinearMap.range (projP (T := T)).toLinearMap :=
  mawhinHomotopyMap_zero N_op x ▸ Submodule.add_mem _ ⟨x, rfl⟩ (projQ_mem_range_projP (N_op x))

/-- Joint continuity of `mawhinHomotopyMap N_op` on `[0, 1] × closure Ω`. -/
theorem continuousOn_mawhinHomotopyMap {T : ℝ} [Fact (0 < T)]
    {N_op : C(AddCircle T, ℝ) × C(AddCircle T, ℝ) → C(AddCircle T, ℝ) × C(AddCircle T, ℝ)}
    {Ω : Set (C(AddCircle T, ℝ) × C(AddCircle T, ℝ))} (hN_cont : ContinuousOn N_op (closure Ω)) :
    ContinuousOn (fun tx : ℝ × (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) ↦
      mawhinHomotopyMap N_op tx.1 tx.2) (Icc 0 1 ×ˢ closure Ω) := by
  rw [show (fun tx : ℝ × _ ↦ mawhinHomotopyMap N_op tx.1 tx.2) =
      fun tx ↦ projP tx.2 + projQ (N_op tx.2) + tx.1 • compIntZeroMean (N_op tx.2) from
    funext fun tx ↦ mawhinHomotopyMap_eq N_op tx.1 tx.2]
  have hN_snd := hN_cont.comp continuousOn_snd fun _ (hx : _ ∈ Icc (0 : ℝ) 1 ×ˢ closure Ω) ↦ hx.2
  exact ((projP.continuous.comp continuous_snd).continuousOn.add
    (projQ.continuous.comp_continuousOn hN_snd)).add
    (continuousOn_fst.smul (compIntZeroMean.continuous.comp_continuousOn hN_snd))

/-- Compactness of the closure of the image of `[0, 1] × closure Ω` under `mawhinHomotopyMap`. -/
theorem isCompact_closure_mawhinHomotopyMap_image {T : ℝ} [Fact (0 < T)]
    {N_op : C(AddCircle T, ℝ) × C(AddCircle T, ℝ) → C(AddCircle T, ℝ) × C(AddCircle T, ℝ)}
    {Ω : Set (C(AddCircle T, ℝ) × C(AddCircle T, ℝ))}
    (hΩ : Bornology.IsBounded Ω) (hN_bd : Bornology.IsBounded (N_op '' closure Ω)) :
    IsCompact (closure ((fun tx : ℝ × (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) ↦
      mawhinHomotopyMap N_op tx.1 tx.2) '' (Icc 0 1 ×ˢ closure Ω))) := by
  obtain ⟨M₁, _, hx_bd⟩ := exists_nonneg_norm_bound hΩ.closure
  obtain ⟨M₂, _, hy_bd⟩ := exists_nonneg_norm_bound hN_bd
  have hK : IsCompact ((fun p : _ × _ ↦ p.1 + p.2) ''
      ((constPairCLM (T := T) '' (Icc (-(M₁ + M₂)) (M₁ + M₂) ×ˢ Icc (-(M₁ + M₂)) (M₁ + M₂))) ×ˢ
        ((fun p : ℝ × (C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) ↦ p.1 • p.2) ''
          (Icc (0 : ℝ) 1 ×ˢ closure (compIntZeroMean (T := T) '' (N_op '' closure Ω)))))) :=
    (((isCompact_Icc.prod isCompact_Icc).image constPairCLM.continuous).prod
      ((isCompact_Icc.prod (isCompact_closure_compIntZeroMean_image hN_bd)).image
        continuous_smul)).image continuous_add
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  rintro _ ⟨⟨lam, x⟩, ⟨hlam, hx⟩, rfl⟩; dsimp only; rw [mawhinHomotopyMap_eq]
  refine ⟨(projP x + projQ (N_op x), lam • compIntZeroMean (N_op x)),
    ⟨⟨(x.1 0 + circleAvg (N_op x).1, x.2 0 + circleAvg (N_op x).2), ⟨?_, ?_⟩,
      by simp only [constPairCLM_apply, projP_apply, projQ_apply, constPair_apply]; rfl⟩,
      ⟨(lam, compIntZeroMean (N_op x)), ⟨hlam, subset_closure ⟨N_op x, ⟨x, hx, rfl⟩, rfl⟩⟩, rfl⟩⟩,
    rfl⟩
  · exact abs_le.mp ((abs_add_le _ _).trans (add_le_add
      ((x.1.norm_coe_le_norm 0).trans ((le_max_left _ _).trans (hx_bd x hx)))
      ((abs_circleAvg_le_norm _).trans ((le_max_left _ _).trans (hy_bd _ ⟨x, hx, rfl⟩)))))
  · exact abs_le.mp ((abs_add_le _ _).trans (add_le_add
      ((x.2.norm_coe_le_norm 0).trans ((le_max_right _ _).trans (hx_bd x hx)))
      ((abs_circleAvg_le_norm _).trans ((le_max_right _ _).trans (hy_bd _ ⟨x, hx, rfl⟩)))))

/-- Fixed points of `mawhinHomotopyMap N_op lam` for `0 < lam` correspond equivalently to
periodic classical solutions of `x' = lam • N_op x`. -/
theorem fixedPt_mawhinHomotopyMap_pos_iff {T : ℝ} [Fact (0 < T)]
    (N_op : C(AddCircle T, ℝ) × C(AddCircle T, ℝ) → C(AddCircle T, ℝ) × C(AddCircle T, ℝ))
    {lam : ℝ} (hlam : 0 < lam) (x : C(AddCircle T, ℝ) × C(AddCircle T, ℝ)) :
    x = mawhinHomotopyMap N_op lam x ↔ ∀ t : ℝ,
      HasDerivAt (periodicEval x.1) (lam * periodicEval (N_op x).1 t) t ∧
        HasDerivAt (periodicEval x.2) (lam * periodicEval (N_op x).2 t) t := by
  have hT : 0 < T := Fact.out
  constructor
  · intro hfix; rw [mawhinHomotopyMap_eq] at hfix
    have h0_1 := DFunLike.congr_fun (congrArg Prod.fst hfix) 0
    have h0_2 := DFunLike.congr_fun (congrArg Prod.snd hfix) 0
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, projP_apply, projQ_apply,
      constPair_fst, constPair_snd, compIntZeroMean_apply, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, ContinuousMap.const_apply, smul_eq_mul, zeroMeanPrimitive_zero,
      mul_zero, add_zero] at h0_1 h0_2
    have havg1 : circleAvg (N_op x).1 = 0 := by linarith
    have havg2 : circleAvg (N_op x).2 = 0 := by linarith
    have hd : ∀ θ φ : C(AddCircle T, ℝ), circleAvg φ = 0 →
        (∀ u : ℝ, periodicEval θ u = θ 0 + lam * periodicEval (zeroMeanPrimitive φ) u) →
        ∀ t, HasDerivAt (periodicEval θ) (lam * periodicEval φ t) t := fun θ φ havg heq t ↦ by
      rw [funext heq]
      exact ((hasDerivAt_const t (θ 0)).add
        ((hasDerivAt_periodicEval_zeroMeanPrimitive φ t).const_mul lam)).congr_deriv
        (by rw [havg, sub_zero, zero_add])
    intro t; refine ⟨hd _ _ havg1 (fun u ↦ ?_) t, hd _ _ havg2 (fun u ↦ ?_) t⟩
    · simpa only [periodicEval_apply, Prod.fst_add, Prod.smul_fst, projP_apply, projQ_apply,
        constPair_fst, compIntZeroMean_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.const_apply, smul_eq_mul, havg1, add_zero] using
        DFunLike.congr_fun (congrArg Prod.fst hfix) (u : AddCircle T)
    · simpa only [periodicEval_apply, Prod.snd_add, Prod.smul_snd, projP_apply, projQ_apply,
        constPair_snd, compIntZeroMean_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.const_apply, smul_eq_mul, havg2, add_zero] using
        DFunLike.congr_fun (congrArg Prod.snd hfix) (u : AddCircle T)
  · intro hderiv
    have havg_zero : ∀ θ φ : C(AddCircle T, ℝ),
        (∀ t, HasDerivAt (periodicEval θ) (lam * periodicEval φ t) t) → circleAvg φ = 0 :=
      fun θ φ hd ↦ by
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
          ((continuous_const.mul (continuous_periodicEval φ)).intervalIntegrable 0 T)
        have hper := periodic_periodicEval θ 0; rw [zero_add] at hper
        rw [hper, sub_self, intervalIntegral.integral_const_mul] at hint
        exact (mul_eq_zero.mp (by rw [circleAvg_def, ODE.periodicAverage_def, mul_assoc,
          mul_inv_cancel_left₀ hT.ne']; exact hint)).resolve_left (mul_pos hlam hT).ne'
    have havg1 := havg_zero x.1 (N_op x).1 fun t ↦ (hderiv t).1
    have havg2 := havg_zero x.2 (N_op x).2 fun t ↦ (hderiv t).2
    have hcoord : ∀ θ φ : C(AddCircle T, ℝ), circleAvg φ = 0 →
        (∀ t, HasDerivAt (periodicEval θ) (lam * periodicEval φ t) t) →
        ∀ t : ℝ, periodicEval θ t = θ 0 + lam * periodicEval (zeroMeanPrimitive φ) t := by
      intro θ φ havg hd t
      have hd0 : ∀ u, HasDerivAt
          (fun u ↦ periodicEval θ u - (θ 0 + lam * periodicEval (zeroMeanPrimitive φ) u)) 0 u :=
        fun u ↦ ((hd u).sub ((hasDerivAt_const u (θ 0)).add
          ((hasDerivAt_periodicEval_zeroMeanPrimitive φ u).const_mul lam))).congr_deriv
          (by rw [havg, sub_zero, zero_add, sub_self])
      have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hd0 u).differentiableAt)
        (fun u ↦ (hd0 u).deriv) t 0
      simp only [periodicEval_apply, AddCircle.coe_zero, zeroMeanPrimitive_zero, mul_zero,
        add_zero, sub_self] at hconst
      rw [periodicEval_apply, periodicEval_apply]; linarith
    rw [mawhinHomotopyMap_eq]
    ext z <;> obtain ⟨t, -, rfl⟩ := AddCircle.eq_coe_Ico (p := T) z
    · simpa only [periodicEval_apply, Prod.fst_add, Prod.smul_fst, projP_apply, projQ_apply,
        constPair_fst, compIntZeroMean_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.const_apply, smul_eq_mul, havg1, add_zero] using
        hcoord _ _ havg1 (fun t ↦ (hderiv t).1) t
    · simpa only [periodicEval_apply, Prod.snd_add, Prod.smul_snd, projP_apply, projQ_apply,
        constPair_snd, compIntZeroMean_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.const_apply, smul_eq_mul, havg2, add_zero] using
        hcoord _ _ havg2 (fun t ↦ (hderiv t).2) t

/-- Convex homotopy `(μ, x) ↦ (1 - μ) • N₀ x + μ • N₁ x` between two operators `N₀, N₁`. -/
def convexOpHomotopy {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N₀ N₁ : E → E) (μ : ℝ) (x : E) : E := (1 - μ) • N₀ x + μ • N₁ x

theorem convexOpHomotopy_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N₀ N₁ : E → E) (μ : ℝ) (x : E) : convexOpHomotopy N₀ N₁ μ x = (1 - μ) • N₀ x + μ • N₁ x := rfl
@[simp] theorem convexOpHomotopy_apply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N₀ N₁ : E → E) (μ : ℝ) (x : E) : convexOpHomotopy N₀ N₁ μ x = (1 - μ) • N₀ x + μ • N₁ x := rfl

/-- Joint continuity of `convexOpHomotopy N₀ N₁` on `ℝ × E` when `N₀, N₁` are continuous. -/
theorem continuous_convexOpHomotopy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N₀ N₁ : E → E} (hN₀ : Continuous N₀) (hN₁ : Continuous N₁) :
    Continuous (fun tx : ℝ × E ↦ convexOpHomotopy N₀ N₁ tx.1 tx.2) :=
  ((continuous_const.sub continuous_fst).smul (hN₀.comp continuous_snd)).add
    (continuous_fst.smul (hN₁.comp continuous_snd))

/-- Boundedness of the image of `Icc 0 1 ×ˢ closure Ω` under `convexOpHomotopy N₀ N₁`. -/
theorem bounded_convexOpHomotopy_image_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N₀ N₁ : E → E} {Ω : Set E} (hN₀ : Bornology.IsBounded (N₀ '' closure Ω))
    (hN₁ : Bornology.IsBounded (N₁ '' closure Ω)) :
    Bornology.IsBounded ((fun tx : ℝ × E ↦ convexOpHomotopy N₀ N₁ tx.1 tx.2) ''
      (Icc (0 : ℝ) 1 ×ˢ closure Ω)) := by
  obtain ⟨M₀, _, hb₀⟩ := exists_nonneg_norm_bound hN₀
  obtain ⟨M₁, _, hb₁⟩ := exists_nonneg_norm_bound hN₁
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M₀ + M₁, ?_⟩
  rintro _ ⟨⟨μ, x⟩, ⟨hμ, hx⟩, rfl⟩; rw [mem_closedBall_zero_iff]
  have h1 : |1 - μ| ≤ 1 := abs_le.mpr ⟨by linarith [hμ.2], by linarith [hμ.1]⟩
  have h2 : |μ| ≤ 1 := abs_le.mpr ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
  exact (norm_add_le _ _).trans <| by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [hb₀ _ ⟨x, hx, rfl⟩, hb₁ _ ⟨x, hx, rfl⟩, norm_nonneg (N₀ x), norm_nonneg (N₁ x)]

end Papers.arxiv_2508_12424
