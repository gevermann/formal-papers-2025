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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Optimal Control Formulation and Structural Assumptions

Core definitions and structural assumptions from Yuyang Huang, Dante Kalise, and Hicham Kouhkouh,
*Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence Rates*
(`arXiv:2511.11122`, `main.tex`):

1. **Controls & trajectories** (`\eqref{admissible control set}`): `IsAdmissibleCtrl`,
   `IsUnboundedCtrl`, `ctrlTrajectory`.
2. **Cost & value functions** (`\eqref{cost function}`--`\eqref{OCP shift}`): `globalMinVal`,
   `globalMinimizers`, `costFunctional`, `valueFun`, `unboundedValueFun`, `shiftedObj`,
   `shiftedCostFunctional`, `shiftedValueFun`, `IsOptimalCtrl`, `IsEpsOptimalTrajectory`.
3. **Assumptions**: `(A1)` `IsNiceObj`, `(A1')` `IsHolderObj`, `(A2)` `HasMinimizer`, `(A3)`
   `HasEnergyGap`, `(B)` `HasValuePL` / `HasShiftedValuePL`, `(C)` `IsQuasiOptCtrl`, `(C_Δ)`
   `IsSampledQuasiOptCtrl`, `(D)` `HasQuadGrowth`, `(E)` `IsMinControllable`, `(F)`
   `HasLinearGrowth` / `HasGlobalLinearGrowth`, `(G1)` `IsLocallySmoothNearMin`, `(G2)`
   `IsStronglyConvexNearMin`.

## Source correspondence
- Section 2 (`main.tex:288-458`) and Sections 3--5 (`main.tex:464-1660`).

## Formalization notes
None in definitions.
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2511_11122
variable {n : ℕ}

/-! ### Admissible controls and trajectories -/
section ControlsAndTrajectories

/-- `M`-admissible controls: measurable `α : ℝ → ℝⁿ` with
`‖α s‖ ≤ M` for `s ≥ 0`. -/
def IsAdmissibleCtrl (M : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  Measurable α ∧ ∀ s ≥ 0, ‖α s‖ ≤ M
lemma isAdmissibleCtrl_def (M : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsAdmissibleCtrl M α = (Measurable α ∧ ∀ s ≥ 0, ‖α s‖ ≤ M) := by rfl
@[simp, grind =] lemma isAdmissibleCtrl_iff {M : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsAdmissibleCtrl M α ↔ Measurable α ∧ ∀ s ≥ 0, ‖α s‖ ≤ M := by exact Iff.rfl
namespace IsAdmissibleCtrl
variable {M : ℝ} {α α₁ α₂ : ℝ → EuclideanSpace ℝ (Fin n)}
lemma measurable (hα : IsAdmissibleCtrl M α) : Measurable α := hα.1
lemma aestronglyMeasurable (hα : IsAdmissibleCtrl M α) (μ : Measure ℝ := by volume_tac) :
    AEStronglyMeasurable α μ := hα.1.aestronglyMeasurable
lemma norm_le (hα : IsAdmissibleCtrl M α) {s : ℝ} (hs : 0 ≤ s) : ‖α s‖ ≤ M := hα.2 s hs
lemma nonneg_bound (hα : IsAdmissibleCtrl M α) : 0 ≤ M := (norm_nonneg (α 0)).trans (hα.2 0 le_rfl)
lemma const {c : EuclideanSpace ℝ (Fin n)} (hc : ‖c‖ ≤ M) : IsAdmissibleCtrl M (fun _ ↦ c) :=
  ⟨measurable_const, fun _ _ ↦ hc⟩
lemma zero (hM : 0 ≤ M) : IsAdmissibleCtrl M (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin n))) :=
  const (by simpa using hM)
lemma shift (hα : IsAdmissibleCtrl M α) {T : ℝ} (hT : 0 ≤ T) :
    IsAdmissibleCtrl M (fun s ↦ α (s + T)) :=
  ⟨hα.1.comp (measurable_id.add_const T), fun s hs ↦ hα.2 (s + T) (add_nonneg hs hT)⟩
lemma piecewise (hα₁ : IsAdmissibleCtrl M α₁) (hα₂ : IsAdmissibleCtrl M α₂) {T : ℝ} :
    IsAdmissibleCtrl M (fun s ↦ if s < T then α₁ s else α₂ (s - T)) := by
  refine ⟨Measurable.ite measurableSet_Iio hα₁.1 (hα₂.1.comp (measurable_id.sub_const T)),
    fun s hs ↦ ?_⟩
  dsimp only; split_ifs with hlt
  · exact hα₁.2 s hs
  · exact hα₂.2 (s - T) (by linarith)
lemma integrableOn_Ioc (hα : IsAdmissibleCtrl M α) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn α (Ioc a b) :=
  IntegrableOn.of_bound measure_Ioc_lt_top (hα.aestronglyMeasurable _) M
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun _ hs ↦ hα.2 _ (ha.trans hs.1.le)))
lemma intervalIntegrable (hα : IsAdmissibleCtrl M α) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable α volume a b := ⟨hα.integrableOn_Ioc ha, hα.integrableOn_Ioc hb⟩
end IsAdmissibleCtrl
/-- Discounted-$L^2$ admissible (unbounded) controls: measurable `α` with
`∫₀^∞ ‖α s‖² exp (-lam * s) < ∞`. -/
def IsUnboundedCtrl (lam : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  Measurable α ∧ IntegrableOn (fun s ↦ ‖α s‖ ^ 2 * Real.exp (-lam * s)) (Ioi 0) volume
lemma isUnboundedCtrl_def (lam : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsUnboundedCtrl lam α =
      (Measurable α ∧
        IntegrableOn (fun s ↦ ‖α s‖ ^ 2 * Real.exp (-lam * s)) (Ioi 0) volume) := by rfl
@[simp, grind =] lemma isUnboundedCtrl_iff {lam : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsUnboundedCtrl lam α ↔
      Measurable α ∧ IntegrableOn (fun s ↦ ‖α s‖ ^ 2 * Real.exp (-lam * s)) (Ioi 0) volume := by
  exact Iff.rfl
namespace IsUnboundedCtrl
variable {lam : ℝ} {α α₁ α₂ : ℝ → EuclideanSpace ℝ (Fin n)}
lemma measurable (hα : IsUnboundedCtrl lam α) : Measurable α := hα.1
lemma aestronglyMeasurable (hα : IsUnboundedCtrl lam α) (μ : Measure ℝ := by volume_tac) :
    AEStronglyMeasurable α μ := hα.1.aestronglyMeasurable
lemma integrableOn_sq_mul_exp (hα : IsUnboundedCtrl lam α) :
    IntegrableOn (fun s ↦ ‖α s‖ ^ 2 * Real.exp (-lam * s)) (Ioi 0) volume := hα.2
private lemma memLp_weighted_norm (hα : IsUnboundedCtrl lam α) {a b : ℝ} (ha : 0 ≤ a) :
    MemLp (fun s ↦ ‖α s‖ * Real.exp (-lam * s / 2)) 2 (volume.restrict (Ioc a b)) := by
  have hm : AEStronglyMeasurable (fun s ↦ ‖α s‖ * Real.exp (-lam * s / 2))
      (volume.restrict (Ioc a b)) :=
    (hα.1.norm.mul (Continuous.measurable (by fun_prop))).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq hm).2
    ((hα.2.mono_set fun _ (hs : _ ∈ Ioc a b) ↦ ha.trans_lt hs.1).congr (.of_forall fun s ↦ by
      dsimp only; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring))
private lemma memLp_exp_half {a b : ℝ} :
    MemLp (fun s ↦ Real.exp (lam * s / 2)) 2 (volume.restrict (Ioc a b)) := by
  have hc : Continuous fun s ↦ Real.exp (lam * s / 2) ^ 2 := by fun_prop
  exact (memLp_two_iff_integrable_sq ((Continuous.measurable (by fun_prop)).aestronglyMeasurable)).2
    (hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
/-- Any `IsUnboundedCtrl` is integrable on `Ioc a b` (`0 ≤ a`) via Cauchy–Schwarz. -/
lemma integrableOn_Ioc (hα : IsUnboundedCtrl lam α) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn α (Ioc a b) := by
  rw [IntegrableOn, ← integrable_norm_iff (hα.aestronglyMeasurable _)]
  refine ((hα.memLp_weighted_norm ha).integrable_mul
    (memLp_exp_half (lam := lam) (a := a) (b := b))).congr (.of_forall fun s ↦ ?_)
  simp only [Pi.mul_apply, mul_assoc, ← Real.exp_add,
    show -lam * s / 2 + lam * s / 2 = 0 by ring, Real.exp_zero, mul_one]
lemma intervalIntegrable_of_nonneg (hα : IsUnboundedCtrl lam α) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : IntervalIntegrable α volume a b :=
  ⟨hα.integrableOn_Ioc ha, hα.integrableOn_Ioc hb⟩
/-- Any `IsUnboundedCtrl` is interval-integrable on `[0, T]` (`0 ≤ T`). -/
lemma intervalIntegrable (hα : IsUnboundedCtrl lam α) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable α volume 0 T := hα.intervalIntegrable_of_nonneg le_rfl hT
/-- Quantitative Cauchy–Schwarz bound for an unbounded control on `[0, T]`. -/
lemma integral_norm_le_sqrt_mul (hα : IsUnboundedCtrl lam α) {T : ℝ} (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, ‖α s‖ ≤ √(∫ s in (0 : ℝ)..T, ‖α s‖ ^ 2 * Real.exp (-lam * s)) *
      √(∫ s in (0 : ℝ)..T, Real.exp (lam * s)) := by
  have h1 : MemLp (fun s ↦ ‖α s‖ * Real.exp (-lam * s / 2)) (ENNReal.ofReal 2)
      (volume.restrict (Ioc 0 T)) := by
    rw [ENNReal.ofReal_ofNat]; exact hα.memLp_weighted_norm le_rfl
  have h2 : MemLp (fun s ↦ Real.exp (lam * s / 2)) (ENNReal.ofReal 2)
      (volume.restrict (Ioc 0 T)) := by rw [ENNReal.ofReal_ofNat]; exact memLp_exp_half
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun s ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (.of_forall fun s ↦ (Real.exp_pos _).le) h1 h2
  rw [show (fun s ↦ ‖α s‖ * Real.exp (-lam * s / 2) * Real.exp (lam * s / 2)) = fun s ↦ ‖α s‖
        from funext fun s ↦ by rw [mul_assoc, ← Real.exp_add,
          show -lam * s / 2 + lam * s / 2 = 0 by ring, Real.exp_zero, mul_one],
    show (fun s ↦ (‖α s‖ * Real.exp (-lam * s / 2)) ^ (2 : ℝ)) = fun s ↦ ‖α s‖ ^ 2 *
        Real.exp (-lam * s) from funext fun s ↦ by
      rw [Real.rpow_two, mul_pow, ← Real.exp_nat_mul]; congr 2; ring,
    show (fun s ↦ Real.exp (lam * s / 2) ^ (2 : ℝ)) = fun s ↦ Real.exp (lam * s) from
      funext fun s ↦ by rw [Real.rpow_two, ← Real.exp_nat_mul]; congr 1; ring,
    ← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
    ← intervalIntegral.integral_of_le hT, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcs
  exact hcs
lemma const (hlam : 0 < lam) (c : EuclideanSpace ℝ (Fin n)) : IsUnboundedCtrl lam (fun _ : ℝ ↦ c) :=
  ⟨measurable_const, (integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) 0).const_mul (‖c‖ ^ 2)⟩
lemma zero (hlam : 0 < lam) : IsUnboundedCtrl lam (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin n))) :=
  const hlam 0
lemma shift (hα : IsUnboundedCtrl lam α) {T : ℝ} (hT : 0 ≤ T) :
    IsUnboundedCtrl lam (fun s ↦ α (s + T)) := by
  refine ⟨hα.1.comp (measurable_id.add_const T), ?_⟩
  have htr : IntegrableOn (fun s ↦ ‖α (s + T)‖ ^ 2 * Real.exp (-lam * (s + T))) (Ioi 0) := by
    rw [← show (fun s ↦ s + T) ⁻¹' Ioi T = Ioi 0 by ext s; simp [mem_Ioi]]
    exact (measurePreserving_add_right volume T).integrableOn_comp_preimage
      (measurableEmbedding_addRight T) |>.2 (hα.2.mono_set (Ioi_subset_Ioi hT))
  rw [show (fun s ↦ ‖α (s + T)‖ ^ 2 * Real.exp (-lam * s)) = fun s ↦ Real.exp (lam * T) *
      (‖α (s + T)‖ ^ 2 * Real.exp (-lam * (s + T))) from funext fun s ↦ by
    rw [mul_comm (Real.exp (lam * T)), mul_assoc, ← Real.exp_add]; congr 2; ring]
  exact htr.const_mul (Real.exp (lam * T))
lemma piecewise (hα₁ : IsUnboundedCtrl lam α₁) (hα₂ : IsUnboundedCtrl lam α₂) {T : ℝ}
    (hT : 0 ≤ T) : IsUnboundedCtrl lam (fun s ↦ if s < T then α₁ s else α₂ (s - T)) := by
  refine ⟨Measurable.ite measurableSet_Iio hα₁.1 (hα₂.1.comp (measurable_id.sub_const T)), ?_⟩
  let g : ℝ → ℝ := fun s ↦ ‖if s < T then α₁ s else α₂ (s - T)‖ ^ 2 * Real.exp (-lam * s)
  change IntegrableOn g (Ioi 0); rcases hT.eq_or_lt with rfl | hTpos
  · exact hα₂.2.congr_fun (fun s hs ↦ by
      simp only [g, not_lt.2 hs.out.le, ↓reduceIte, sub_zero]) measurableSet_Ioi
  have h_left : IntegrableOn g (Ioo 0 T) := (hα₁.2.mono_set Ioo_subset_Ioi_self).congr_fun
    (fun s hs ↦ by simp only [g, hs.2, ↓reduceIte]) measurableSet_Ioo
  have h_right_Ioi : IntegrableOn g (Ioi T) := by
    rw [← (measurePreserving_add_right volume T).integrableOn_comp_preimage
      (measurableEmbedding_addRight T),
      show (fun u ↦ u + T) ⁻¹' Ioi T = Ioi 0 by ext u; simp [mem_Ioi]]
    have hmul : IntegrableOn (fun u ↦ Real.exp (-lam * T) * (‖α₂ u‖ ^ 2 * Real.exp (-lam * u)))
        (Ioi 0) := hα₂.2.const_mul (Real.exp (-lam * T))
    refine hmul.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    simp only [Function.comp_apply, g, not_lt.2 (by linarith [hu.out] : T ≤ u + T), ↓reduceIte,
      add_sub_cancel_right, mul_comm (Real.exp (-lam * T)), mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [← Ioo_union_Ici_eq_Ioi hTpos]
  exact h_left.union ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 h_right_Ioi)
end IsUnboundedCtrl
/-- Every `M`-admissible control is discounted-$L^2$ admissible for any `lam > 0`. -/
lemma IsAdmissibleCtrl.isUnboundedCtrl {lam M : ℝ} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (hlam : 0 < lam) (hα : IsAdmissibleCtrl M α) : IsUnboundedCtrl lam α := by
  refine ⟨hα.1, ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) 0).const_mul (M ^ 2)).mono'
    ((hα.1.norm.pow_const 2).mul (Continuous.measurable (by fun_prop))).aestronglyMeasurable ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq' (by linarith [norm_nonneg (α s), hα.nonneg_bound]) (hα.2 s hs.out.le))
    (Real.exp_pos _).le
/-- Controlled state trajectory `ctrlTrajectory x α t = x + ∫ s in 0..t, α s`. -/
def ctrlTrajectory (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n))
    (t : ℝ) : EuclideanSpace ℝ (Fin n) := x + ∫ s in (0 : ℝ)..t, α s
lemma ctrlTrajectory_def (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) :
    ctrlTrajectory x α = fun t ↦ x + ∫ s in (0 : ℝ)..t, α s := by rfl
@[simp, grind =] lemma ctrlTrajectory_apply (x : EuclideanSpace ℝ (Fin n))
    (α : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ctrlTrajectory x α t = x + ∫ s in (0 : ℝ)..t, α s := by rfl
lemma ctrlTrajectory_zero (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) :
    ctrlTrajectory x α 0 = x := by simp
lemma ctrlTrajectory_const (x c : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ctrlTrajectory x (fun _ ↦ c) t = x + t • c := by simp
lemma ctrlTrajectory_zero_ctrl (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ctrlTrajectory x (fun _ ↦ (0 : EuclideanSpace ℝ (Fin n))) t = x := by simp
private lemma continuousOn_primitive_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ∀ T ≥ 0, IntervalIntegrable g volume 0 T) :
    ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, g r) (Ici 0) := by
  intro s hs; have hT : 0 ≤ s + 1 := by linarith [mem_Ici.1 hs]
  have hc := ((hg _ hT).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
  rw [uIcc_of_le hT] at hc
  exact (hc s ⟨mem_Ici.1 hs, le_of_lt (lt_add_one s)⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.2 ⟨Iio (s + 1), isOpen_Iio, lt_add_one s, fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩)
section TrajectoryAPI
variable {lam M : ℝ} {α α₁ α₂ : ℝ → EuclideanSpace ℝ (Fin n)} (x : EuclideanSpace ℝ (Fin n))
lemma IsUnboundedCtrl.ctrlTrajectory_continuousOn (hα : IsUnboundedCtrl lam α) :
    ContinuousOn (ctrlTrajectory x α) (Ici 0) :=
  continuousOn_const.add (continuousOn_primitive_Ici fun _ hT ↦ hα.intervalIntegrable hT)
lemma ctrlTrajectory_continuousOn (hα : IsAdmissibleCtrl M α) :
    ContinuousOn (ctrlTrajectory x α) (Ici 0) :=
  (hα.isUnboundedCtrl one_pos).ctrlTrajectory_continuousOn x
lemma IsUnboundedCtrl.ctrlTrajectory_absolutelyContinuousOnInterval (hα : IsUnboundedCtrl lam α)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    AbsolutelyContinuousOnInterval (ctrlTrajectory x α) a b := by
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ x + ∫ s in (0 : ℝ)..a, α s) a b :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  refine (hc.add ((hα.intervalIntegrable_of_nonneg ha hb)
    |>.absolutelyContinuousOnInterval_intervalIntegral'
    (left_mem_uIcc (a := a) (b := b)))).congr fun t ht ↦ ?_
  have ht0 : 0 ≤ t := (le_total a b).elim (fun h ↦ ha.trans (uIcc_of_le h ▸ ht).1)
    (fun h ↦ hb.trans (uIcc_of_ge h ▸ ht).1)
  simp only [Pi.add_apply, ctrlTrajectory_apply, add_assoc]
  rw [intervalIntegral.integral_add_adjacent_intervals (hα.intervalIntegrable ha)
    (hα.intervalIntegrable_of_nonneg ha ht0)]
lemma ctrlTrajectory_absolutelyContinuousOnInterval (hα : IsAdmissibleCtrl M α) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : AbsolutelyContinuousOnInterval (ctrlTrajectory x α) a b :=
  (hα.isUnboundedCtrl one_pos).ctrlTrajectory_absolutelyContinuousOnInterval x ha hb
lemma IsUnboundedCtrl.ctrlTrajectory_ae_hasDerivAt (hα : IsUnboundedCtrl lam α) :
    ∀ᵐ t ∂volume.restrict (Ici 0), HasDerivAt (ctrlTrajectory x α) (α t) t := by
  rw [ae_restrict_iff' measurableSet_Ici]
  have hN : ∀ k : ℕ, ∀ᵐ t, t ∈ uIcc (0 : ℝ) ((k : ℝ) + 1) →
      HasDerivAt (ctrlTrajectory x α) (α t) t := fun k ↦ by
    have hk := hα.intervalIntegrable (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
    filter_upwards [hk.ae_hasDerivAt_integral] with t ht hmem
    simpa only [ctrlTrajectory_def, zero_add] using
      (ht hmem 0 (left_mem_uIcc : (0 : ℝ) ∈ uIcc (0 : ℝ) ((k : ℝ) + 1))).const_add x
  filter_upwards [ae_all_iff.2 hN] with t ht ht0
  obtain ⟨k, hk⟩ := exists_nat_gt t
  exact ht k (uIcc_of_le (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) ▸
    ⟨ht0, hk.le.trans (by linarith)⟩)
lemma ctrlTrajectory_ae_hasDerivAt (hα : IsAdmissibleCtrl M α) :
    ∀ᵐ t ∂volume.restrict (Ici 0), HasDerivAt (ctrlTrajectory x α) (α t) t :=
  (hα.isUnboundedCtrl one_pos).ctrlTrajectory_ae_hasDerivAt x
lemma IsUnboundedCtrl.ctrlTrajectory_shift (hα : IsUnboundedCtrl lam α) {T s : ℝ}
    (hT : 0 ≤ T) (hs : 0 ≤ s) :
    ctrlTrajectory (ctrlTrajectory x α T) (fun r ↦ α (r + T)) s = ctrlTrajectory x α (s + T) := by
  simp only [ctrlTrajectory_apply]
  rw [intervalIntegral.integral_comp_add_right α T, zero_add, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals (hα.intervalIntegrable hT)
      (hα.intervalIntegrable_of_nonneg hT (add_nonneg hs hT))]
lemma ctrlTrajectory_shift (hα : IsAdmissibleCtrl M α) {T s : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s) :
    ctrlTrajectory (ctrlTrajectory x α T) (fun r ↦ α (r + T)) s = ctrlTrajectory x α (s + T) :=
  (hα.isUnboundedCtrl one_pos).ctrlTrajectory_shift x hT hs
lemma IsUnboundedCtrl.ctrlTrajectory_piecewise_left (_ : IsUnboundedCtrl lam α₁) {t T : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) :
    ctrlTrajectory x (fun s ↦ if s < T then α₁ s else α₂ (s - T)) t = ctrlTrajectory x α₁ t := by
  simp only [ctrlTrajectory_apply]; congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [volume.ae_ne T] with s hsT hsIoc
  simp only [lt_of_le_of_ne ((uIoc_of_le ht ▸ hsIoc).2.trans htT) hsT, ↓reduceIte]
lemma ctrlTrajectory_piecewise_left (hα₁ : IsAdmissibleCtrl M α₁) {t T : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) :
    ctrlTrajectory x (fun s ↦ if s < T then α₁ s else α₂ (s - T)) t = ctrlTrajectory x α₁ t :=
  (hα₁.isUnboundedCtrl one_pos).ctrlTrajectory_piecewise_left x ht htT
lemma ctrlTrajectory_piecewise_right (hα₁ : IsAdmissibleCtrl M α₁) (hα₂ : IsAdmissibleCtrl M α₂)
    {T s : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s) :
    ctrlTrajectory x (fun r ↦ if r < T then α₁ r else α₂ (r - T)) (T + s) =
      ctrlTrajectory (ctrlTrajectory x α₁ T) α₂ s := by
  rw [add_comm T s, ← ctrlTrajectory_shift x (hα₁.piecewise hα₂) hT hs,
    ctrlTrajectory_piecewise_left x hα₁ hT le_rfl]
  have hint : ∫ r in (0 : ℝ)..s, (if r + T < T then α₁ (r + T) else α₂ (r + T - T)) =
      ∫ r in (0 : ℝ)..s, α₂ r := intervalIntegral.integral_congr_ae (by
    filter_upwards with r hr; rw [uIoc_of_le hs] at hr
    simp only [not_lt.2 (by linarith [hr.1] : T ≤ r + T), ↓reduceIte, add_sub_cancel_right])
  simp only [ctrlTrajectory_apply] at *; rw [hint]
lemma norm_ctrlTrajectory_sub_le (hα : IsAdmissibleCtrl M α) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖ctrlTrajectory x α t - ctrlTrajectory x α s‖ ≤ M * |t - s| := by
  have heq : ctrlTrajectory x α t - ctrlTrajectory x α s = ∫ r in s..t, α r := by
    simp only [ctrlTrajectory_apply, add_sub_add_left_eq_sub]
    rw [← intervalIntegral.integral_interval_sub_left
      (hα.intervalIntegrable le_rfl ht) (hα.intervalIntegrable le_rfl hs)]
  rw [heq]; refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ hα.2 r ?_
  rcases le_total s t with hst | hts
  · exact hs.trans (uIoc_of_le hst ▸ hr).1.le
  · exact ht.trans (uIoc_of_ge hts ▸ hr).1.le
lemma ctrlTrajectory_lipschitzOnWith (hα : IsAdmissibleCtrl M α) :
    LipschitzOnWith ⟨M, hα.nonneg_bound⟩ (ctrlTrajectory x α) (Ici 0) := by
  let K : ℝ≥0 := ⟨M, hα.nonneg_bound⟩; change LipschitzOnWith K (ctrlTrajectory x α) (Ici 0)
  rw [lipschitzOnWith_iff_dist_le_mul]; intro t ht s hs
  have h := norm_ctrlTrajectory_sub_le x hα hs ht
  rwa [← dist_eq_norm, ← Real.dist_eq, show M = (K : ℝ) from rfl] at h
end TrajectoryAPI
end ControlsAndTrajectories

/-! ### Cost functionals, value functions, and optimality predicates -/
section CostAndValue

/-- Global infimum `\underline{f} := \inf_{\mathbb{R}^n} f` of an objective function `f`. -/
def globalMinVal (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ := sInf (Set.range f)
lemma globalMinVal_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    globalMinVal f = sInf (Set.range f) := by rfl
lemma globalMinVal_le {f : EuclideanSpace ℝ (Fin n) → ℝ} (hb : BddBelow (Set.range f))
    (x : EuclideanSpace ℝ (Fin n)) : globalMinVal f ≤ f x := csInf_le hb (mem_range_self x)
lemma le_globalMinVal {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ} (hc : ∀ x, c ≤ f x) :
    c ≤ globalMinVal f := le_csInf (Set.range_nonempty f) fun _ ⟨x, hx⟩ ↦ hx ▸ hc x
/-- Set `\mathfrak{M} := \{x \in \mathbb{R}^n : f(x) = \underline{f}\}` of global minimizers. -/
def globalMinimizers (f : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | f x = globalMinVal f}
lemma globalMinimizers_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    globalMinimizers f = {x | f x = globalMinVal f} := by rfl
@[simp, grind =] lemma mem_globalMinimizers_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ globalMinimizers f ↔ f x = globalMinVal f := by
  exact Iff.rfl
lemma isClosed_globalMinimizers {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    IsClosed (globalMinimizers f) := isClosed_eq hf continuous_const
/-- Discounted infinite-horizon running cost `\mathscr{J}(x, \alpha)`. -/
def costFunctional (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ s in Ioi (0 : ℝ), ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s)
lemma costFunctional_def (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    costFunctional lam f = fun x α ↦ ∫ s in Ioi (0 : ℝ),
      ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s) := by rfl
@[simp, grind =] lemma costFunctional_apply (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) :
    costFunctional lam f x α = ∫ s in Ioi (0 : ℝ),
      ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s) := by rfl
/-- Bounded-control value function `u_{\lambda, M}(x)`. -/
def valueFun (lam M : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {v | ∃ α, IsAdmissibleCtrl M α ∧ v = costFunctional lam f x α}
lemma valueFun_def (lam M : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    valueFun lam M f x = sInf {v | ∃ α, IsAdmissibleCtrl M α ∧ v = costFunctional lam f x α} := by
  rfl
/-- Unbounded-control value function `u_{\lambda, \infty}(x)` over discounted-$L^2$ controls. -/
def unboundedValueFun (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {v | ∃ α, IsUnboundedCtrl lam α ∧ v = costFunctional lam f x α}
lemma unboundedValueFun_def (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : unboundedValueFun lam f x =
      sInf {v | ∃ α, IsUnboundedCtrl lam α ∧ v = costFunctional lam f x α} := by rfl
/-- Shifted objective `\tilde{f}(x) := f(x) - \underline{f}`. -/
def shiftedObj (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x - globalMinVal f
lemma shiftedObj_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    shiftedObj f = fun x ↦ f x - globalMinVal f := by rfl
@[simp, grind =] lemma shiftedObj_apply (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : shiftedObj f x = f x - globalMinVal f := by rfl
lemma shiftedObj_nonneg {f : EuclideanSpace ℝ (Fin n) → ℝ} (hb : BddBelow (Set.range f))
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ shiftedObj f x := sub_nonneg.2 (globalMinVal_le hb x)
lemma shiftedObj_eq_zero_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    shiftedObj f x = 0 ↔ x ∈ globalMinimizers f := by simp [shiftedObj_apply, sub_eq_zero]
/-- Shifted cost functional `\widetilde{\mathscr{J}}(x, \alpha)`. -/
def shiftedCostFunctional (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  costFunctional lam (shiftedObj f) x α
lemma shiftedCostFunctional_def (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    shiftedCostFunctional lam f = costFunctional lam (shiftedObj f) := by rfl
@[simp, grind =] lemma shiftedCostFunctional_apply (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) :
    shiftedCostFunctional lam f x α = ∫ s in Ioi (0 : ℝ),
      ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + (f (ctrlTrajectory x α s) - globalMinVal f)) *
        Real.exp (-lam * s) := by rfl
/-- Shifted value function `\tilde{u}_\lambda(x)`. -/
def shiftedValueFun (lam M : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := valueFun lam M (shiftedObj f) x
lemma shiftedValueFun_def (lam M : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    shiftedValueFun lam M f x = valueFun lam M (shiftedObj f) x := by
  rfl
/-- Optimal control predicate: `α` is `M`-admissible and attains `valueFun lam M f x`. -/
def IsOptimalCtrl (lam M : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsAdmissibleCtrl M α ∧ costFunctional lam f x α = valueFun lam M f x
lemma isOptimalCtrl_def (lam M : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsOptimalCtrl lam M f x α =
      (IsAdmissibleCtrl M α ∧ costFunctional lam f x α = valueFun lam M f x) := by rfl
@[simp, grind =] lemma isOptimalCtrl_iff {lam M : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsOptimalCtrl lam M f x α ↔
      IsAdmissibleCtrl M α ∧ costFunctional lam f x α = valueFun lam M f x := by exact Iff.rfl
lemma IsOptimalCtrl.admissible {lam M : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsOptimalCtrl lam M f x α) : IsAdmissibleCtrl M α := by exact h.1
lemma IsOptimalCtrl.cost_eq {lam M : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    (h : IsOptimalCtrl lam M f x α) : costFunctional lam f x α = valueFun lam M f x := by
  exact h.2
/-- `α` yields an `ε`-optimal trajectory at `x`. -/
def IsEpsOptimalTrajectory (lam M : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) (ε : ℝ) : Prop :=
  IsAdmissibleCtrl M α ∧ costFunctional lam f x α ≤ valueFun lam M f x + ε
lemma isEpsOptimalTrajectory_def (lam M : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    IsEpsOptimalTrajectory lam M f x α ε =
      (IsAdmissibleCtrl M α ∧ costFunctional lam f x α ≤ valueFun lam M f x + ε) := by rfl
@[simp, grind =] lemma isEpsOptimalTrajectory_iff {lam M : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)} {ε : ℝ} :
    IsEpsOptimalTrajectory lam M f x α ε ↔
      IsAdmissibleCtrl M α ∧ costFunctional lam f x α ≤ valueFun lam M f x + ε := by exact Iff.rfl
end CostAndValue

/-! ### Structural assumptions -/
section Assumptions

/-- Assumption `(A1)`: `f` is continuous, bounded between `fLow` and `fHigh`,
and `fLow = globalMinVal f`. -/
def IsNiceObj (f : EuclideanSpace ℝ (Fin n) → ℝ) (fLow fHigh : ℝ) : Prop :=
  Continuous f ∧ (∀ x, fLow ≤ f x ∧ f x ≤ fHigh) ∧ fLow = globalMinVal f
lemma isNiceObj_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (fLow fHigh : ℝ) :
    IsNiceObj f fLow fHigh =
      (Continuous f ∧ (∀ x, fLow ≤ f x ∧ f x ≤ fHigh) ∧ fLow = globalMinVal f) := by rfl
@[simp, grind =] lemma isNiceObj_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {fLow fHigh : ℝ} :
    IsNiceObj f fLow fHigh ↔
      Continuous f ∧ (∀ x, fLow ≤ f x ∧ f x ≤ fHigh) ∧ fLow = globalMinVal f := by exact Iff.rfl
lemma isNiceObj_of_continuous_bdd {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ : ℝ}
    (hf : Continuous f) (hb : ∀ x, c₁ ≤ f x ∧ f x ≤ c₂) : IsNiceObj f (globalMinVal f) c₂ :=
  ⟨hf, fun x ↦ ⟨globalMinVal_le ⟨c₁, fun _ ⟨y, hy⟩ ↦ hy ▸ (hb y).1⟩ x, (hb x).2⟩, rfl⟩
namespace IsNiceObj
variable {f : EuclideanSpace ℝ (Fin n) → ℝ} {fLow fHigh : ℝ}
lemma le_apply (hf : IsNiceObj f fLow fHigh) (x : EuclideanSpace ℝ (Fin n)) : fLow ≤ f x :=
  (hf.2.1 x).1
lemma apply_le (hf : IsNiceObj f fLow fHigh) (x : EuclideanSpace ℝ (Fin n)) : f x ≤ fHigh :=
  (hf.2.1 x).2
lemma bddBelow (hf : IsNiceObj f fLow fHigh) : BddBelow (Set.range f) :=
  ⟨fLow, fun _ ⟨x, hx⟩ ↦ hx ▸ hf.le_apply x⟩
lemma continuous (hf : IsNiceObj f fLow fHigh) : Continuous f := by exact hf.1
lemma low_eq_globalMinVal (hf : IsNiceObj f fLow fHigh) : fLow = globalMinVal f := by
  exact hf.2.2
lemma low_le_high (hf : IsNiceObj f fLow fHigh) : fLow ≤ fHigh :=
  (hf.le_apply 0).trans (hf.apply_le 0)
lemma shiftedObj (hf : IsNiceObj f fLow fHigh) :
    IsNiceObj (Papers.arxiv_2511_11122.shiftedObj f) 0 (fHigh - fLow) := by
  have hbdd : BddBelow (Set.range (Papers.arxiv_2511_11122.shiftedObj f)) :=
    ⟨0, fun _ ⟨y, hy⟩ ↦ hy ▸ sub_nonneg.2 (hf.2.2 ▸ hf.le_apply y)⟩
  have hmin : globalMinVal (Papers.arxiv_2511_11122.shiftedObj f) = 0 := by
    refine le_antisymm ?_ (le_globalMinVal fun x ↦ sub_nonneg.2 (hf.2.2 ▸ hf.le_apply x))
    have hle : globalMinVal (Papers.arxiv_2511_11122.shiftedObj f) + globalMinVal f ≤
        globalMinVal f := le_globalMinVal fun x ↦ by
      linarith [globalMinVal_le hbdd x,
        show Papers.arxiv_2511_11122.shiftedObj f x = f x - globalMinVal f from rfl]
    linarith
  refine ⟨hf.1.sub continuous_const, fun x ↦ ⟨?_, ?_⟩, hmin.symm⟩
  · simpa [Papers.arxiv_2511_11122.shiftedObj_apply, ← hf.2.2] using hf.le_apply x
  · simp only [Papers.arxiv_2511_11122.shiftedObj_apply, ← hf.2.2]; linarith [hf.apply_le x]
end IsNiceObj
/-- Assumption `(A1')`: `f` satisfies `(A1)` and is `(L, θ)`-Hölder. -/
def IsHolderObj (f : EuclideanSpace ℝ (Fin n) → ℝ) (fLow fHigh L θ : ℝ) : Prop :=
  IsNiceObj f fLow fHigh ∧ 0 < L ∧ 0 < θ ∧ θ ≤ 1 ∧ ∀ x y, |f x - f y| ≤ L * ‖x - y‖ ^ θ
lemma isHolderObj_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (fLow fHigh L θ : ℝ) :
    IsHolderObj f fLow fHigh L θ = (IsNiceObj f fLow fHigh ∧ 0 < L ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ x y, |f x - f y| ≤ L * ‖x - y‖ ^ θ) := by rfl
@[simp, grind =] lemma isHolderObj_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {fLow fHigh L θ : ℝ} :
    IsHolderObj f fLow fHigh L θ ↔ IsNiceObj f fLow fHigh ∧ 0 < L ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ x y, |f x - f y| ≤ L * ‖x - y‖ ^ θ := by exact Iff.rfl
/-- Assumption `(A2)`: `f` attains its global minimum (`\mathfrak{M} ≠ ∅`).
-/
def HasMinimizer (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop := (globalMinimizers f).Nonempty
lemma hasMinimizer_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasMinimizer f = (globalMinimizers f).Nonempty := by rfl
@[simp, grind =] lemma hasMinimizer_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasMinimizer f ↔ (globalMinimizers f).Nonempty := by exact Iff.rfl
/-- Assumption `(A3)`: uniform energy gap `γ δ > 0` outside the `δ`-tube. -/
def HasEnergyGap (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ → ℝ) : Prop :=
  ∀ δ > 0, 0 < γ δ ∧ ∀ x, δ < Metric.infDist x (globalMinimizers f) → γ δ ≤ f x - globalMinVal f
lemma hasEnergyGap_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ → ℝ) :
    HasEnergyGap f γ = (∀ δ > 0, 0 < γ δ ∧ ∀ x, δ < Metric.infDist x (globalMinimizers f) →
      γ δ ≤ f x - globalMinVal f) := by rfl
@[simp, grind =] lemma hasEnergyGap_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ → ℝ} :
    HasEnergyGap f γ ↔ ∀ δ > 0, 0 < γ δ ∧ ∀ x, δ < Metric.infDist x (globalMinimizers f) →
      γ δ ≤ f x - globalMinVal f := by exact Iff.rfl
/-- Assumption `(B)`: `0 < lam < K` and `K * u_λ(x) ≤ f(x)`. -/
def HasValuePL (lam M K : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < lam ∧ lam < K ∧ ∀ x, K * valueFun lam M f x ≤ f x
lemma hasValuePL_def (lam M K : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasValuePL lam M K f = (0 < lam ∧ lam < K ∧ ∀ x, K * valueFun lam M f x ≤ f x) := by rfl
@[simp, grind =] lemma hasValuePL_iff {lam M K : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasValuePL lam M K f ↔ 0 < lam ∧ lam < K ∧ ∀ x, K * valueFun lam M f x ≤ f x := by
  exact Iff.rfl
lemma HasValuePL.lam_pos {lam M K : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : HasValuePL lam M K f) : 0 < lam := by exact h.1
lemma HasValuePL.lam_lt_K {lam M K : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : HasValuePL lam M K f) : lam < K := by exact h.2.1
lemma HasValuePL.le_obj {lam M K : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : HasValuePL lam M K f) (x : EuclideanSpace ℝ (Fin n)) :
    K * valueFun lam M f x ≤ f x := by exact h.2.2 x
/-- Shifted Assumption `(B)`: `0 < lam < K` and `K * shiftedValueFun lam M f x ≤ shiftedObj f x`. -/
def HasShiftedValuePL (lam M K : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < lam ∧ lam < K ∧ ∀ x, K * shiftedValueFun lam M f x ≤ shiftedObj f x
lemma hasShiftedValuePL_def (lam M K : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasShiftedValuePL lam M K f =
      (0 < lam ∧ lam < K ∧ ∀ x, K * shiftedValueFun lam M f x ≤ shiftedObj f x) := by rfl
@[simp, grind =] lemma hasShiftedValuePL_iff {lam M K : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasShiftedValuePL lam M K f ↔
      0 < lam ∧ lam < K ∧ ∀ x, K * shiftedValueFun lam M f x ≤ shiftedObj f x := by
  exact Iff.rfl
lemma HasShiftedValuePL.lam_pos {lam M K : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : HasShiftedValuePL lam M K f) : 0 < lam := by exact h.1
lemma HasShiftedValuePL.lam_lt_K {lam M K : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : HasShiftedValuePL lam M K f) : lam < K := by exact h.2.1
lemma HasShiftedValuePL.le_shiftedObj {lam M K : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : HasShiftedValuePL lam M K f) (x : EuclideanSpace ℝ (Fin n)) :
    K * shiftedValueFun lam M f x ≤ shiftedObj f x := by exact h.2.2 x
/-- Assumption `(C)`: a.e. quasi-optimality along the trajectory. -/
def IsQuasiOptCtrl (lam M : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n))
    (η : ℝ → ℝ) (ε₀ : ℝ) : Prop :=
  IsAdmissibleCtrl M α ∧ 0 ≤ ε₀ ∧ (∀ t ≥ 0, 0 ≤ η t) ∧
    MemLp η ⊤ (volume.restrict (Ici 0)) ∧ ∀ᵐ t ∂volume.restrict (Ici 0),
      shiftedCostFunctional lam f (ctrlTrajectory x α t) (fun s ↦ α (s + t)) ≤
        (1 + η t) * shiftedValueFun lam M f (ctrlTrajectory x α t) + ε₀
lemma isQuasiOptCtrl_def (lam M : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n)) (η : ℝ → ℝ) (ε₀ : ℝ) :
    IsQuasiOptCtrl lam M f x α η ε₀ = (IsAdmissibleCtrl M α ∧ 0 ≤ ε₀ ∧ (∀ t ≥ 0, 0 ≤ η t) ∧
      MemLp η ⊤ (volume.restrict (Ici 0)) ∧ ∀ᵐ t ∂volume.restrict (Ici 0),
        shiftedCostFunctional lam f (ctrlTrajectory x α t) (fun s ↦ α (s + t)) ≤
          (1 + η t) * shiftedValueFun lam M f (ctrlTrajectory x α t) + ε₀) := by rfl
@[simp, grind =] lemma isQuasiOptCtrl_iff {lam M : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)} {η : ℝ → ℝ} {ε₀ : ℝ} :
    IsQuasiOptCtrl lam M f x α η ε₀ ↔ IsAdmissibleCtrl M α ∧ 0 ≤ ε₀ ∧ (∀ t ≥ 0, 0 ≤ η t) ∧
      MemLp η ⊤ (volume.restrict (Ici 0)) ∧ ∀ᵐ t ∂volume.restrict (Ici 0),
        shiftedCostFunctional lam f (ctrlTrajectory x α t) (fun s ↦ α (s + t)) ≤
          (1 + η t) * shiftedValueFun lam M f (ctrlTrajectory x α t) + ε₀ := by
  exact Iff.rfl
namespace IsQuasiOptCtrl
variable {lam M : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
variable {α : ℝ → EuclideanSpace ℝ (Fin n)} {η : ℝ → ℝ} {ε₀ : ℝ}
lemma admissible (h : IsQuasiOptCtrl lam M f x α η ε₀) : IsAdmissibleCtrl M α := by exact h.1
lemma eps0_nonneg (h : IsQuasiOptCtrl lam M f x α η ε₀) : 0 ≤ ε₀ := by exact h.2.1
lemma eta_nonneg (h : IsQuasiOptCtrl lam M f x α η ε₀) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ η t := by
  exact h.2.2.1 t ht
lemma eta_memLp (h : IsQuasiOptCtrl lam M f x α η ε₀) :
    MemLp η ⊤ (volume.restrict (Ici 0)) := by exact h.2.2.2.1
lemma ae_cost_le (h : IsQuasiOptCtrl lam M f x α η ε₀) :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      shiftedCostFunctional lam f (ctrlTrajectory x α t) (fun s ↦ α (s + t)) ≤
        (1 + η t) * shiftedValueFun lam M f (ctrlTrajectory x α t) + ε₀ := by exact h.2.2.2.2
end IsQuasiOptCtrl
/-- Assumption `(C_\Delta)`: sampled quasi-optimality at `τ i`. -/
def IsSampledQuasiOptCtrl (lam M K : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n))
    (τ : ℕ → ℝ) (Δmin Δmax σ : ℝ) : Prop :=
  IsAdmissibleCtrl M α ∧ 0 < Δmin ∧ 0 < σ ∧ τ 0 = 0 ∧
    (∀ i : ℕ, Δmin ≤ τ (i + 1) - τ i ∧ τ (i + 1) - τ i ≤ Δmax) ∧
    ∀ i : ℕ, shiftedCostFunctional lam f (ctrlTrajectory x α (τ i)) (fun s ↦ α (s + τ i)) ≤
      (1 + (σ / 2) * Real.exp (-K * Δmax)) * shiftedValueFun lam M f (ctrlTrajectory x α (τ i))
lemma isSampledQuasiOptCtrl_def (lam M K : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (α : ℝ → EuclideanSpace ℝ (Fin n))
    (τ : ℕ → ℝ) (Δmin Δmax σ : ℝ) :
    IsSampledQuasiOptCtrl lam M K f x α τ Δmin Δmax σ =
      (IsAdmissibleCtrl M α ∧ 0 < Δmin ∧ 0 < σ ∧ τ 0 = 0 ∧
        (∀ i : ℕ, Δmin ≤ τ (i + 1) - τ i ∧ τ (i + 1) - τ i ≤ Δmax) ∧ ∀ i : ℕ,
          shiftedCostFunctional lam f (ctrlTrajectory x α (τ i)) (fun s ↦ α (s + τ i)) ≤
            (1 + (σ / 2) * Real.exp (-K * Δmax)) *
              shiftedValueFun lam M f (ctrlTrajectory x α (τ i))) := by rfl
@[simp, grind =] lemma isSampledQuasiOptCtrl_iff {lam M K : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    {τ : ℕ → ℝ} {Δmin Δmax σ : ℝ} :
    IsSampledQuasiOptCtrl lam M K f x α τ Δmin Δmax σ ↔
      IsAdmissibleCtrl M α ∧ 0 < Δmin ∧ 0 < σ ∧ τ 0 = 0 ∧
        (∀ i : ℕ, Δmin ≤ τ (i + 1) - τ i ∧ τ (i + 1) - τ i ≤ Δmax) ∧ ∀ i : ℕ,
          shiftedCostFunctional lam f (ctrlTrajectory x α (τ i)) (fun s ↦ α (s + τ i)) ≤
            (1 + (σ / 2) * Real.exp (-K * Δmax)) *
              shiftedValueFun lam M f (ctrlTrajectory x α (τ i)) := by exact Iff.rfl
lemma IsSampledQuasiOptCtrl.tau_nonneg {lam M K : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    {τ : ℕ → ℝ} {Δmin Δmax σ : ℝ}
    (h : IsSampledQuasiOptCtrl lam M K f x α τ Δmin Δmax σ) (i : ℕ) : 0 ≤ τ i := by
  induction i with | zero => exact h.2.2.2.1.ge | succ k ih => linarith [h.2.1, (h.2.2.2.2.1 k).1]
lemma IsSampledQuasiOptCtrl.strictMono_tau {lam M K : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {α : ℝ → EuclideanSpace ℝ (Fin n)}
    {τ : ℕ → ℝ} {Δmin Δmax σ : ℝ}
    (h : IsSampledQuasiOptCtrl lam M K f x α τ Δmin Δmax σ) : StrictMono τ :=
  strictMono_nat_of_lt_succ fun i ↦ by linarith [h.2.1, (h.2.2.2.2.1 i).1]
/-- Assumption `(D)`: local two-sided quadratic growth near `globalMinimizers f`. -/
def HasQuadGrowth (f : EuclideanSpace ℝ (Fin n) → ℝ) (r c₁ c₂ : ℝ) : Prop :=
  0 < r ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x, Metric.infDist x (globalMinimizers f) ≤ r →
    (c₁ / 2) * Metric.infDist x (globalMinimizers f) ^ 2 ≤ f x - globalMinVal f ∧
      f x - globalMinVal f ≤ (c₂ / 2) * Metric.infDist x (globalMinimizers f) ^ 2
lemma hasQuadGrowth_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (r c₁ c₂ : ℝ) :
    HasQuadGrowth f r c₁ c₂ = (0 < r ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ x, Metric.infDist x (globalMinimizers f) ≤ r →
        (c₁ / 2) * Metric.infDist x (globalMinimizers f) ^ 2 ≤ f x - globalMinVal f ∧
          f x - globalMinVal f ≤ (c₂ / 2) * Metric.infDist x (globalMinimizers f) ^ 2) := by rfl
@[simp, grind =] lemma hasQuadGrowth_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {r c₁ c₂ : ℝ} :
    HasQuadGrowth f r c₁ c₂ ↔ 0 < r ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ x, Metric.infDist x (globalMinimizers f) ≤ r →
        (c₁ / 2) * Metric.infDist x (globalMinimizers f) ^ 2 ≤ f x - globalMinVal f ∧
          f x - globalMinVal f ≤ (c₂ / 2) * Metric.infDist x (globalMinimizers f) ^ 2 := by
  exact Iff.rfl
/-- Assumption `(E)`: minimum controllability in time `≤ β (f x - globalMinVal f)`.
-/
def IsMinControllable (M β : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < β ∧ ∀ x, ∃ α, IsAdmissibleCtrl M α ∧ ∃ t ≥ 0,
    t ≤ β * (f x - globalMinVal f) ∧ ctrlTrajectory x α t ∈ globalMinimizers f
lemma isMinControllable_def (M β : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsMinControllable M β f = (0 < β ∧ ∀ x, ∃ α, IsAdmissibleCtrl M α ∧ ∃ t ≥ 0,
      t ≤ β * (f x - globalMinVal f) ∧ ctrlTrajectory x α t ∈ globalMinimizers f) := by rfl
@[simp, grind =] lemma isMinControllable_iff {M β : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsMinControllable M β f ↔ 0 < β ∧ ∀ x, ∃ α, IsAdmissibleCtrl M α ∧ ∃ t ≥ 0,
      t ≤ β * (f x - globalMinVal f) ∧ ctrlTrajectory x α t ∈ globalMinimizers f := by exact Iff.rfl
/-- Assumption `(F)` (local form): local linear growth near `globalMinimizers f`. -/
def HasLinearGrowth (f : EuclideanSpace ℝ (Fin n) → ℝ) (r C : ℝ) : Prop :=
  0 < r ∧ 0 < C ∧ ∀ x, Metric.infDist x (globalMinimizers f) ≤ r →
    Metric.infDist x (globalMinimizers f) ≤ C * (f x - globalMinVal f)
lemma hasLinearGrowth_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (r C : ℝ) :
    HasLinearGrowth f r C = (0 < r ∧ 0 < C ∧ ∀ x, Metric.infDist x (globalMinimizers f) ≤ r →
      Metric.infDist x (globalMinimizers f) ≤ C * (f x - globalMinVal f)) := by rfl
@[simp, grind =] lemma hasLinearGrowth_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {r C : ℝ} :
    HasLinearGrowth f r C ↔ 0 < r ∧ 0 < C ∧ ∀ x, Metric.infDist x (globalMinimizers f) ≤ r →
      Metric.infDist x (globalMinimizers f) ≤ C * (f x - globalMinVal f) := by exact Iff.rfl
/-- Global linear growth form of Assumption `(F)`. -/
def HasGlobalLinearGrowth (f : EuclideanSpace ℝ (Fin n) → ℝ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ x, Metric.infDist x (globalMinimizers f) ≤ C * (f x - globalMinVal f)
lemma hasGlobalLinearGrowth_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (C : ℝ) :
    HasGlobalLinearGrowth f C =
      (0 < C ∧ ∀ x, Metric.infDist x (globalMinimizers f) ≤ C * (f x - globalMinVal f)) := by rfl
@[simp, grind =] lemma hasGlobalLinearGrowth_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ} :
    HasGlobalLinearGrowth f C ↔
      0 < C ∧ ∀ x, Metric.infDist x (globalMinimizers f) ≤ C * (f x - globalMinVal f) := by
  exact Iff.rfl
lemma HasGlobalLinearGrowth.hasLinearGrowth {f : EuclideanSpace ℝ (Fin n) → ℝ} {C r : ℝ}
    (hf : HasGlobalLinearGrowth f C) (hr : 0 < r) : HasLinearGrowth f r C :=
  ⟨hr, hf.1, fun x _ ↦ hf.2 x⟩
/-- Assumption `(G1)`: local `L`-smoothness on `{dist(x, M) ≤ r}`. -/
def IsLocallySmoothNearMin (f : EuclideanSpace ℝ (Fin n) → ℝ) (r L : ℝ) : Prop :=
  0 < r ∧ 0 ≤ L ∧ (∀ x, Metric.infDist x (globalMinimizers f) ≤ r → DifferentiableAt ℝ f x) ∧
    (∀ x, Metric.infDist x (globalMinimizers f) ≤ r →
      ∀ y, Metric.infDist y (globalMinimizers f) ≤ r → ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
lemma isLocallySmoothNearMin_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (r L : ℝ) :
    IsLocallySmoothNearMin f r L = (0 < r ∧ 0 ≤ L ∧
      (∀ x, Metric.infDist x (globalMinimizers f) ≤ r → DifferentiableAt ℝ f x) ∧
      (∀ x, Metric.infDist x (globalMinimizers f) ≤ r → ∀ y,
        Metric.infDist y (globalMinimizers f) ≤ r →
          ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)) := by
  rfl
@[simp, grind =] lemma isLocallySmoothNearMin_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {r L : ℝ} :
    IsLocallySmoothNearMin f r L ↔ 0 < r ∧ 0 ≤ L ∧
      (∀ x, Metric.infDist x (globalMinimizers f) ≤ r → DifferentiableAt ℝ f x) ∧
      (∀ x, Metric.infDist x (globalMinimizers f) ≤ r → ∀ y,
        Metric.infDist y (globalMinimizers f) ≤ r →
          ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) := by
  exact Iff.rfl
/-- Assumption `(G2)`: `μ`-strong convexity on `{dist(x, M) ≤ r}`. -/
def IsStronglyConvexNearMin (f : EuclideanSpace ℝ (Fin n) → ℝ) (r μ : ℝ) : Prop :=
  0 < r ∧ 0 < μ ∧ StrongConvexOn {x | Metric.infDist x (globalMinimizers f) ≤ r} μ f
lemma isStronglyConvexNearMin_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (r μ : ℝ) :
    IsStronglyConvexNearMin f r μ =
      (0 < r ∧ 0 < μ ∧ StrongConvexOn {x | Metric.infDist x (globalMinimizers f) ≤ r} μ f) := by rfl
@[simp, grind =] lemma isStronglyConvexNearMin_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {r μ : ℝ} :
    IsStronglyConvexNearMin f r μ ↔
      0 < r ∧ 0 < μ ∧ StrongConvexOn {x | Metric.infDist x (globalMinimizers f) ≤ r} μ f := by
  exact Iff.rfl
end Assumptions

end Papers.arxiv_2511_11122
end
