module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, Shireen K. Manchingal,
   Fabio Cuzzolin, "Credal and Interval Deep Evidential Classifications", arXiv:2512.05526 (v1),
   https://arxiv.org/abs/2512.05526. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Classification.ConfusionMetrics
public import PaperLib.Statistics.Classification.RocAuc
public import PaperLib.Statistics.Clustering.KMeans
public import PaperLib.Statistics.GoodnessOfFit.BrierScore
public import Papers.arxiv_2512_05526.CredalSets

import Mathlib.Data.Finset.Sort

/-!
# Predictive Performance, Expected Calibration Error, and OoD Detection Metrics

This module formalizes the evaluation metrics from Section 6.2 (`sm_experiments.tex:81-260`) and
Appendix A.1–A.2 (`sm_exp_appendix.tex:6-139`, Algorithm 3 ECE and Algorithm 4 AUROC/AUPRC) of
Caprio, Manchingal, and Cuzzolin, *Credal and Interval Deep Evidential Classifications*
(`arXiv:2512.05526v1`), under standard Lean axioms.

## Main declarations

* `predConf`, `predClass`, `predictiveAccuracy`: max predicted probability, argmax predicted class,
  and top-1 accuracy bridged to `ProbabilityTheory.classificationAccuracy`.
* `multiclassBrierScore`: multi-class Brier score bridged to `Statistics.brierScore`, with `[0, 2]`
  simplex bound.
* `eceBinIndex`, `eceBinSet`, `binMeanConf`, `binEmpiricalAcc`, `expectedCalibrationError`:
  equal-width binning, ECE formula, `expectedCalibrationError_eq_sum_abs_diff`, `[0, 1]` bounds,
  and zero-ECE calibration criterion.
* `confUncertaintyScore`, `rocTpr`, `rocFpr`, `rocAucScore`, `rocTrapezoidalAuc`,
  `rocTrapezoidalAuc_eq_rocAucScore`: negated max-confidence score, ROC rates, Mann–Whitney
  AUROC, and exact equivalence with trapezoidal ROC integration.
* `precisionAt`, `auprcScore`, `auprcScore_eq_sum_delta_recall`: precision at threshold, AUPRC
  (`average_precision_score`), recall-increment identity, `[0, 1]` bounds, and strict separation.

## Source correspondence

* `sm_experiments.tex:81-86`: `predConf`, `predClass`,
  `predictiveAccuracy`, `multiclassBrierScore`, `expectedCalibrationError`.
* `sm_exp_appendix.tex:6-69` (Appendix A.1, Algorithm 3): `eceBinIndex`,
  `eceBinSet`, `binMeanConf`, `binEmpiricalAcc`, `expectedCalibrationError` theorems.
* `sm_exp_appendix.tex:71-139` (Appendix A.2, Algorithm 4):
  `confUncertaintyScore`, `rocTpr`, `rocFpr`, `rocAucScore`, `rocTrapezoidalAuc`,
  `rocTrapezoidalAuc_eq_rocAucScore`, `precisionAt`, `auprcScore`, `auprcScore_eq_sum_delta_recall`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Convexity ProbabilityTheory Statistics
open scoped NNReal

namespace Papers.arxiv_2512_05526

section PredictivePerformance

variable {Y : Type*}

/-- Predicted confidence $\max_{c \in Y} p(c)$ from predictive vector `p : Y → ℝ`. -/
def predConf [Fintype Y] [Nonempty Y] (p : Y → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty p
lemma predConf_def [Fintype Y] [Nonempty Y] (p : Y → ℝ) :
    predConf p = Finset.univ.sup' Finset.univ_nonempty p := by rfl
/-- Every class probability is bounded above by `predConf p`. -/
lemma le_predConf [Fintype Y] [Nonempty Y] (p : Y → ℝ) (c : Y) : p c ≤ predConf p :=
  Finset.le_sup' p (Finset.mem_univ c)
/-- Nonnegativity of `predConf p` when all coordinates of `p` are nonnegative. -/
lemma predConf_nonneg_of_nonneg [Fintype Y] [Nonempty Y] {p : Y → ℝ}
    (hp : ∀ c, 0 ≤ p c) : 0 ≤ predConf p :=
  (hp (Classical.arbitrary Y)).trans (le_predConf p _)
/-- Unit upper bound `predConf p ≤ 1` for `p ∈ simplexSet Y`. -/
lemma predConf_le_one_of_simplex [Fintype Y] [Nonempty Y] {p : Y → ℝ}
    (hp : p ∈ simplexSet Y) : predConf p ≤ 1 := by
  rw [predConf_def]
  have hp' := mem_simplexSet_iff.mp hp
  exact Finset.sup'_le Finset.univ_nonempty p fun c _ ↦
    hp'.2 ▸ Finset.single_le_sum (fun j _ ↦ hp'.1 j) (Finset.mem_univ c)
/-- For `p ∈ simplexSet Y`, `predConf p ∈ [0, 1]`. -/
lemma predConf_mem_Icc_of_simplex [Fintype Y] [Nonempty Y] {p : Y → ℝ}
    (hp : p ∈ simplexSet Y) : predConf p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨predConf_nonneg_of_nonneg (mem_simplexSet_iff.mp hp).1, predConf_le_one_of_simplex hp⟩
/-- Every `StdSimplex ℝ≥0 Y` casts to a probability vector in `simplexSet Y`. -/
lemma stdSimplex_coe_mem_simplexSet [Fintype Y] (π : StdSimplex ℝ≥0 Y) :
    (fun c ↦ (π.weights c : ℝ)) ∈ simplexSet Y :=
  mem_simplexSet_iff.mpr ⟨fun c ↦ (π.weights c).coe_nonneg, π.sum_coe_weights⟩
/-- For `π : StdSimplex ℝ≥0 Y`, its predicted confidence lies in `[0, 1]`. -/
lemma predConf_mem_Icc_of_stdSimplex [Fintype Y] [Nonempty Y] (π : StdSimplex ℝ≥0 Y) :
    predConf (fun c ↦ (π.weights c : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
  predConf_mem_Icc_of_simplex (stdSimplex_coe_mem_simplexSet π)

/-- Predicted class label $\arg\max_{c \in Y} p(c)$ maximizing `p` over `Y`. -/
def predClass [Fintype Y] [Nonempty Y] (p : Y → ℝ) : Y :=
  (Finset.univ.exists_max_image p Finset.univ_nonempty).choose
/-- Every class probability is bounded above by the probability at `predClass p`. -/
lemma le_predClass [Fintype Y] [Nonempty Y] (p : Y → ℝ) (c : Y) :
    p c ≤ p (predClass p) :=
  (Finset.univ.exists_max_image p Finset.univ_nonempty).choose_spec.2 c (Finset.mem_univ c)
/-- Evaluating `p` at `predClass p` equals `predConf p`. -/
theorem predClass_apply_eq_predConf [Fintype Y] [Nonempty Y] (p : Y → ℝ) :
    p (predClass p) = predConf p :=
  le_antisymm (le_predConf p (predClass p))
    (Finset.sup'_le Finset.univ_nonempty p fun c _ ↦ le_predClass p c)

/-- Top-1 predictive accuracy bridged to `ProbabilityTheory.classificationAccuracy`. -/
def predictiveAccuracy [Fintype Y] [Nonempty Y] [DecidableEq Y] {ι : Type*}
    (s : Finset ι) (p : ι → Y → ℝ) (truth : ι → Y) : ℝ :=
  ProbabilityTheory.classificationAccuracy s (fun i ↦ predClass (p i)) truth
lemma predictiveAccuracy_def [Fintype Y] [Nonempty Y] [DecidableEq Y] {ι : Type*}
    (s : Finset ι) (p : ι → Y → ℝ) (truth : ι → Y) :
    predictiveAccuracy s p truth =
      ProbabilityTheory.classificationAccuracy s (fun i ↦ predClass (p i)) truth := by rfl
/-- Nonnegativity of `predictiveAccuracy`. -/
lemma predictiveAccuracy_nonneg [Fintype Y] [Nonempty Y] [DecidableEq Y] {ι : Type*}
    (s : Finset ι) (p : ι → Y → ℝ) (truth : ι → Y) : 0 ≤ predictiveAccuracy s p truth :=
  ProbabilityTheory.classificationAccuracy_nonneg s _ truth
/-- Unit upper bound `predictiveAccuracy s p truth ≤ 1`. -/
lemma predictiveAccuracy_le_one [Fintype Y] [Nonempty Y] [DecidableEq Y] {ι : Type*}
    (s : Finset ι) (p : ι → Y → ℝ) (truth : ι → Y) : predictiveAccuracy s p truth ≤ 1 :=
  ProbabilityTheory.classificationAccuracy_le_one s _ truth
/-- On a nonempty sample `s`, `predictiveAccuracy s p truth = 1` iff every predicted class equals
`truth i`. -/
theorem predictiveAccuracy_eq_one_iff [Fintype Y] [Nonempty Y] [DecidableEq Y] {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (p : ι → Y → ℝ) (truth : ι → Y) :
    predictiveAccuracy s p truth = 1 ↔ ∀ i ∈ s, predClass (p i) = truth i :=
  ProbabilityTheory.classificationAccuracy_eq_one_iff hs _ truth

/-- Multi-class Brier score $\frac{1}{|s|} \sum_{i \in s} \sum_{c \in Y}
(p_i(c) - \mathbf{1}_{c = y_i})^2$, bridged to `Statistics.brierScore` on `s ×ˢ Finset.univ`. -/
def multiclassBrierScore [Fintype Y] [DecidableEq Y] {ι : Type*}
    (s : Finset ι) (p : ι → Y → ℝ) (truth : ι → Y) : ℝ :=
  (Fintype.card Y : ℝ) *
    Statistics.brierScore (s ×ˢ Finset.univ)
      (fun iy : ι × Y ↦ if iy.2 = truth iy.1 then (1 : ℝ) else 0)
      (fun iy : ι × Y ↦ p iy.1 iy.2)
lemma multiclassBrierScore_def [Fintype Y] [DecidableEq Y] {ι : Type*}
    (s : Finset ι) (p : ι → Y → ℝ) (truth : ι → Y) :
    multiclassBrierScore s p truth =
      (Fintype.card Y : ℝ) *
        Statistics.brierScore (s ×ˢ Finset.univ)
          (fun iy : ι × Y ↦ if iy.2 = truth iy.1 then (1 : ℝ) else 0)
          (fun iy : ι × Y ↦ p iy.1 iy.2) := by rfl
/-- Nonnegativity of `multiclassBrierScore`. -/
lemma multiclassBrierScore_nonneg [Fintype Y] [DecidableEq Y] {ι : Type*}
    (s : Finset ι) (p : ι → Y → ℝ) (truth : ι → Y) : 0 ≤ multiclassBrierScore s p truth :=
  mul_nonneg (Nat.cast_nonneg _) (Statistics.brierScore_nonneg _ _ _)

/-- Exact sum-over-samples-and-classes formula for `multiclassBrierScore`. -/
theorem multiclassBrierScore_eq_sum_div [Fintype Y] [DecidableEq Y] {ι : Type*}
    (s : Finset ι) (p : ι → Y → ℝ) (truth : ι → Y) :
    multiclassBrierScore s p truth =
      (∑ i ∈ s, ∑ c : Y, (p i c - if c = truth i then (1 : ℝ) else 0) ^ 2) /
        (s.card : ℝ) := by
  rw [multiclassBrierScore_def, Statistics.brierScore_def, Finset.card_product,
    Finset.card_univ, Nat.cast_mul, Finset.sum_product]
  have hsq :
      (∑ i ∈ s, ∑ c ∈ (Finset.univ : Finset Y),
          ((if c = truth i then (1 : ℝ) else 0) - p i c) ^ 2) =
        ∑ i ∈ s, ∑ c : Y, (p i c - if c = truth i then (1 : ℝ) else 0) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hsq]
  by_cases hY : Fintype.card Y = 0
  · have : IsEmpty Y := Fintype.card_eq_zero_iff.mp hY; simp
  · by_cases hs : s.card = 0
    · simp [hs]
    · field_simp [Nat.cast_ne_zero.mpr hY, Nat.cast_ne_zero.mpr hs]

/-- Upper bound `multiclassBrierScore s p truth ≤ 2` whenever every predictive vector `p i`
belongs to the probability simplex `simplexSet Y`. -/
theorem multiclassBrierScore_le_two [Fintype Y] [DecidableEq Y] {ι : Type*}
    {s : Finset ι} {p : ι → Y → ℝ} {truth : ι → Y} (hp : ∀ i ∈ s, p i ∈ simplexSet Y) :
    multiclassBrierScore s p truth ≤ 2 := by
  rw [multiclassBrierScore_eq_sum_div]
  by_cases hs : s.card = 0
  · simp [hs]
  · rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs))]
    refine (Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ)) fun i hi ↦ ?_).trans (by simp [mul_comm])
    have hp0 := (mem_simplexSet_iff.mp (hp i hi)).1
    have hp1 := (mem_simplexSet_iff.mp (hp i hi)).2
    have hle1 : ∀ c : Y, p i c ≤ 1 := fun c ↦
      hp1 ▸ Finset.single_le_sum (fun j _ ↦ hp0 j) (Finset.mem_univ c)
    calc
      ∑ c : Y, (p i c - if c = truth i then (1 : ℝ) else 0) ^ 2
        ≤ ∑ c : Y, (p i c + if c = truth i then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun c _ ↦ by
            have := hp0 c; have := hle1 c
            split_ifs <;> nlinarith
      _ = (∑ c : Y, p i c) + ∑ c : Y, (if c = truth i then (1 : ℝ) else 0) :=
          Finset.sum_add_distrib
      _ = 2 := by rw [hp1, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]; norm_num

/-- Upper bound `multiclassBrierScore ≤ 2` for `StdSimplex ℝ≥0 Y`-valued predictions. -/
theorem multiclassBrierScore_le_two_of_stdSimplex [Fintype Y] [DecidableEq Y] {ι : Type*}
    (s : Finset ι) (π : ι → StdSimplex ℝ≥0 Y) (truth : ι → Y) :
    multiclassBrierScore s (fun i c ↦ (π i).weights c) truth ≤ 2 :=
  multiclassBrierScore_le_two fun i _ ↦ stdSimplex_coe_mem_simplexSet (π i)

end PredictivePerformance

section CalibrationError

variable {ι Y : Type*}

/-- Equal-width bin assignment mapping `c ∈ [0, 1]` into one of `B` bins `Fin B`. -/
def eceBinIndex (B : ℕ) (hB : 0 < B) (c : ℝ) : Fin B :=
  ⟨min (Nat.floor ((B : ℝ) * c)) (B - 1),
    lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hB Nat.one_pos)⟩
lemma eceBinIndex_val (B : ℕ) (hB : 0 < B) (c : ℝ) :
    (eceBinIndex B hB c : ℕ) = min (Nat.floor ((B : ℝ) * c)) (B - 1) := by rfl

/-- Set of sample indices $S_b \subseteq s$ falling into bin `b : Fin B`. -/
def eceBinSet (s : Finset ι) (B : ℕ) (hB : 0 < B) (conf : ι → ℝ) (b : Fin B) : Finset ι :=
  s.filter fun i ↦ eceBinIndex B hB (conf i) = b
lemma eceBinSet_def (s : Finset ι) (B : ℕ) (hB : 0 < B) (conf : ι → ℝ) (b : Fin B) :
    eceBinSet s B hB conf b = s.filter fun i ↦ eceBinIndex B hB (conf i) = b := by rfl
lemma mem_eceBinSet_iff {s : Finset ι} {B : ℕ} {hB : 0 < B} {conf : ι → ℝ}
    {b : Fin B} {i : ι} : i ∈ eceBinSet s B hB conf b ↔ i ∈ s ∧ eceBinIndex B hB (conf i) = b :=
  Finset.mem_filter
/-- The bin family `eceBinSet s B hB conf` is a `ProbabilityTheory.IsClusterPartition`. -/
lemma isClusterPartition_eceBinSet [DecidableEq ι] (s : Finset ι) (B : ℕ) (hB : 0 < B)
    (conf : ι → ℝ) :
    ProbabilityTheory.IsClusterPartition s (Finset.univ : Finset (Fin B))
      (eceBinSet s B hB conf) :=
  ProbabilityTheory.isClusterPartition_voronoiCluster fun _ _ ↦ Finset.mem_univ _
/-- Sum of bin cardinalities equals `s.card`. -/
lemma sum_card_eceBinSet (s : Finset ι) (B : ℕ) (hB : 0 < B) (conf : ι → ℝ) :
    ∑ b : Fin B, (eceBinSet s B hB conf b).card = s.card := by
  classical
  exact (isClusterPartition_eceBinSet s B hB conf).card_sum

/-- Mean confidence $\widehat{\mathrm{conf}}_b = |S_b|^{-1} \sum_{i \in S_b} \mathrm{conf}_i$,
totalized to `0` when `S_b = ∅`. -/
def binMeanConf (S_b : Finset ι) (conf : ι → ℝ) : ℝ :=
  (∑ i ∈ S_b, conf i) / (S_b.card : ℝ)
lemma binMeanConf_def (S_b : Finset ι) (conf : ι → ℝ) :
    binMeanConf S_b conf = (∑ i ∈ S_b, conf i) / (S_b.card : ℝ) := by rfl
/-- Nonnegativity of `binMeanConf` when confidences on `S_b` are nonnegative. -/
lemma binMeanConf_nonneg {S_b : Finset ι} {conf : ι → ℝ} (h0 : ∀ i ∈ S_b, 0 ≤ conf i) :
    0 ≤ binMeanConf S_b conf :=
  div_nonneg (Finset.sum_nonneg h0) (Nat.cast_nonneg _)
/-- Upper bound `binMeanConf S_b conf ≤ 1` when confidences on `S_b` are at most `1`. -/
lemma binMeanConf_le_one {S_b : Finset ι} {conf : ι → ℝ} (h1 : ∀ i ∈ S_b, conf i ≤ 1) :
    binMeanConf S_b conf ≤ 1 := by
  by_cases hS : S_b.card = 0
  · simp [binMeanConf_def, hS]
  · rw [binMeanConf_def, div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS))]
    exact (Finset.sum_le_sum h1).trans (by simp)

/-- Empirical accuracy $\widehat{\mathrm{acc}}_b$ within bin `S_b`, bridged to
`ProbabilityTheory.classificationAccuracy`. -/
def binEmpiricalAcc {β : Type*} [DecidableEq β] (S_b : Finset ι) (pred truth : ι → β) : ℝ :=
  ProbabilityTheory.classificationAccuracy S_b pred truth
lemma binEmpiricalAcc_def {β : Type*} [DecidableEq β] (S_b : Finset ι) (pred truth : ι → β) :
    binEmpiricalAcc S_b pred truth = ProbabilityTheory.classificationAccuracy S_b pred truth := by
  rfl
/-- Indicator-sum formula for `binEmpiricalAcc`. -/
lemma binEmpiricalAcc_eq_sum_div {β : Type*} [DecidableEq β] (S_b : Finset ι)
    (pred truth : ι → β) :
    binEmpiricalAcc S_b pred truth =
      (∑ i ∈ S_b, if pred i = truth i then (1 : ℝ) else 0) / (S_b.card : ℝ) := by
  rw [binEmpiricalAcc_def, ProbabilityTheory.classificationAccuracy_apply, Finset.sum_boole]
/-- Nonnegativity of `binEmpiricalAcc`. -/
lemma binEmpiricalAcc_nonneg {β : Type*} [DecidableEq β] (S_b : Finset ι)
    (pred truth : ι → β) : 0 ≤ binEmpiricalAcc S_b pred truth :=
  ProbabilityTheory.classificationAccuracy_nonneg S_b pred truth
/-- Unit upper bound `binEmpiricalAcc S_b pred truth ≤ 1`. -/
lemma binEmpiricalAcc_le_one {β : Type*} [DecidableEq β] (S_b : Finset ι)
    (pred truth : ι → β) : binEmpiricalAcc S_b pred truth ≤ 1 :=
  ProbabilityTheory.classificationAccuracy_le_one S_b pred truth

/-- Expected Calibration Error (ECE) over `B` equal-width confidence bins:
$\mathrm{ECE} = \sum_{b=1}^B \frac{|S_b|}{|s|} |\widehat{\mathrm{acc}}_b -
\widehat{\mathrm{conf}}_b|$. -/
def expectedCalibrationError [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (s : Finset ι) (B : ℕ) (hB : 0 < B) (p : ι → Y → ℝ) (truth : ι → Y) : ℝ :=
  ∑ b : Fin B,
    ((eceBinSet s B hB (fun i ↦ predConf (p i)) b).card : ℝ) / (s.card : ℝ) *
      |binEmpiricalAcc (eceBinSet s B hB (fun i ↦ predConf (p i)) b)
          (fun i ↦ predClass (p i)) truth -
        binMeanConf (eceBinSet s B hB (fun i ↦ predConf (p i)) b)
          (fun i ↦ predConf (p i))|
lemma expectedCalibrationError_def [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (s : Finset ι) (B : ℕ) (hB : 0 < B) (p : ι → Y → ℝ) (truth : ι → Y) :
    expectedCalibrationError s B hB p truth =
      ∑ b : Fin B,
        ((eceBinSet s B hB (fun i ↦ predConf (p i)) b).card : ℝ) / (s.card : ℝ) *
          |binEmpiricalAcc (eceBinSet s B hB (fun i ↦ predConf (p i)) b)
              (fun i ↦ predClass (p i)) truth -
            binMeanConf (eceBinSet s B hB (fun i ↦ predConf (p i)) b)
              (fun i ↦ predConf (p i))| := by rfl

/-- Canceling empty bins and per-bin sample counts simplifies `expectedCalibrationError` to the
normalized sum of within-bin absolute residual sums. -/
theorem expectedCalibrationError_eq_sum_abs_diff [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (s : Finset ι) (B : ℕ) (hB : 0 < B) (p : ι → Y → ℝ) (truth : ι → Y) :
    expectedCalibrationError s B hB p truth =
      (∑ b : Fin B, |∑ i ∈ eceBinSet s B hB (fun i ↦ predConf (p i)) b,
        ((if predClass (p i) = truth i then (1 : ℝ) else 0) - predConf (p i))|) /
        (s.card : ℝ) := by
  rw [expectedCalibrationError_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  let S_b := eceBinSet s B hB (fun i ↦ predConf (p i)) b
  change ((S_b.card : ℝ) / (s.card : ℝ)) *
      |binEmpiricalAcc S_b (fun i ↦ predClass (p i)) truth -
        binMeanConf S_b (fun i ↦ predConf (p i))| =
    |∑ i ∈ S_b, ((if predClass (p i) = truth i then (1 : ℝ) else 0) - predConf (p i))| /
      (s.card : ℝ)
  by_cases hb : S_b.card = 0
  · have hSb : S_b = ∅ := Finset.card_eq_zero.mp hb
    rw [hSb]; simp
  · have hb_pos : (0 : ℝ) < (S_b.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
    rw [binEmpiricalAcc_eq_sum_div, binMeanConf_def, ← sub_div, abs_div, abs_of_pos hb_pos,
      ← Finset.sum_sub_distrib]
    field_simp [hb_pos.ne']

/-- Nonnegativity of `expectedCalibrationError`. -/
theorem expectedCalibrationError_nonneg [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (s : Finset ι) (B : ℕ) (hB : 0 < B) (p : ι → Y → ℝ) (truth : ι → Y) :
    0 ≤ expectedCalibrationError s B hB p truth :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (abs_nonneg _)

/-- Upper bound `expectedCalibrationError ≤ 1` when all predicted confidences lie in `[0, 1]`. -/
theorem expectedCalibrationError_le_one [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {s : Finset ι} (B : ℕ) (hB : 0 < B) {p : ι → Y → ℝ} (truth : ι → Y)
    (hconf : ∀ i ∈ s, predConf (p i) ∈ Set.Icc (0 : ℝ) 1) :
    expectedCalibrationError s B hB p truth ≤ 1 := by
  rw [expectedCalibrationError_def]
  have hterm : ∀ b : Fin B,
      ((eceBinSet s B hB (fun i ↦ predConf (p i)) b).card : ℝ) / (s.card : ℝ) *
          |binEmpiricalAcc (eceBinSet s B hB (fun i ↦ predConf (p i)) b)
              (fun i ↦ predClass (p i)) truth -
            binMeanConf (eceBinSet s B hB (fun i ↦ predConf (p i)) b)
              (fun i ↦ predConf (p i))| ≤
        ((eceBinSet s B hB (fun i ↦ predConf (p i)) b).card : ℝ) / (s.card : ℝ) := fun b ↦ by
    refine mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
    let S_b := eceBinSet s B hB (fun i ↦ predConf (p i)) b
    have hsub : ∀ i ∈ S_b, predConf (p i) ∈ Set.Icc (0 : ℝ) 1 :=
      fun i hi ↦ hconf i (Finset.filter_subset _ _ hi)
    exact abs_sub_le_iff.mpr
      ⟨by linarith [binEmpiricalAcc_le_one S_b (fun i ↦ predClass (p i)) truth,
          binMeanConf_nonneg fun i hi ↦ (hsub i hi).1],
        by linarith [binEmpiricalAcc_nonneg S_b (fun i ↦ predClass (p i)) truth,
          binMeanConf_le_one fun i hi ↦ (hsub i hi).2]⟩
  refine (Finset.sum_le_sum fun b _ ↦ hterm b).trans ?_
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_card_eceBinSet]
  by_cases hs : s.card = 0
  · simp [hs]
  · rw [div_self (Nat.cast_ne_zero.mpr hs)]

/-- Upper bound `expectedCalibrationError ≤ 1` when all predictive vectors belong to
`simplexSet Y`. -/
theorem expectedCalibrationError_le_one_of_simplex [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {s : Finset ι} (B : ℕ) (hB : 0 < B) {p : ι → Y → ℝ} (truth : ι → Y)
    (hp : ∀ i ∈ s, p i ∈ simplexSet Y) : expectedCalibrationError s B hB p truth ≤ 1 :=
  expectedCalibrationError_le_one B hB truth fun i hi ↦ predConf_mem_Icc_of_simplex (hp i hi)

/-- Upper bound `expectedCalibrationError ≤ 1` for `StdSimplex ℝ≥0 Y`-valued predictions. -/
theorem expectedCalibrationError_le_one_of_stdSimplex [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (s : Finset ι) (B : ℕ) (hB : 0 < B) (π : ι → StdSimplex ℝ≥0 Y) (truth : ι → Y) :
    expectedCalibrationError s B hB (fun i c ↦ (π i).weights c) truth ≤ 1 :=
  expectedCalibrationError_le_one B hB truth fun i _ ↦ predConf_mem_Icc_of_stdSimplex (π i)

/-- If every nonempty confidence bin has equal empirical accuracy and mean confidence, then
`expectedCalibrationError = 0`. -/
theorem expectedCalibrationError_eq_zero_of_calibrated [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {s : Finset ι} (B : ℕ) (hB : 0 < B) {p : ι → Y → ℝ} (truth : ι → Y)
    (hcal : ∀ b : Fin B,
      (eceBinSet s B hB (fun i ↦ predConf (p i)) b).Nonempty →
        binEmpiricalAcc (eceBinSet s B hB (fun i ↦ predConf (p i)) b)
            (fun i ↦ predClass (p i)) truth =
          binMeanConf (eceBinSet s B hB (fun i ↦ predConf (p i)) b)
            (fun i ↦ predConf (p i))) :
    expectedCalibrationError s B hB p truth = 0 := by
  rw [expectedCalibrationError_def]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hb : (eceBinSet s B hB (fun i ↦ predConf (p i)) b).Nonempty
  · rw [hcal b hb, sub_self, abs_zero, mul_zero]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hb]; simp

end CalibrationError

section OoDMetrics

variable {ι₁ ι₂ Y : Type*}

/-- Negated maximum-confidence uncertainty score $u(x) = -\max_c p(c \mid x)$ for
out-of-distribution ranking. -/
def confUncertaintyScore [Fintype Y] [Nonempty Y] (p : Y → ℝ) : ℝ := -predConf p
lemma confUncertaintyScore_def [Fintype Y] [Nonempty Y] (p : Y → ℝ) :
    confUncertaintyScore p = -predConf p := by rfl
/-- For any probability vector `p ∈ simplexSet Y`, `confUncertaintyScore p ∈ [-1, 0]`. -/
lemma confUncertaintyScore_mem_Icc_of_simplex [Fintype Y] [Nonempty Y] {p : Y → ℝ}
    (hp : p ∈ simplexSet Y) : confUncertaintyScore p ∈ Set.Icc (-1 : ℝ) 0 := by
  have h := predConf_mem_Icc_of_simplex hp
  rw [confUncertaintyScore_def]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private lemma filter_ge_div_le_one {α : Type*} (s : Finset α) (u : α → ℝ) (t : ℝ) :
    ((s.filter fun a ↦ t ≤ u a).card : ℝ) / (s.card : ℝ) ≤ 1 := by
  by_cases h : s.card = 0
  · simp [h]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

private lemma filter_ge_div_antitone {α : Type*} (s : Finset α) (u : α → ℝ) :
    Antitone (fun t : ℝ ↦ ((s.filter fun a ↦ t ≤ u a).card : ℝ) / (s.card : ℝ)) := by
  intro t₁ t₂ ht
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun a ha ↦ ?_))
    (Nat.cast_nonneg _)
  simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ht.trans ha.2⟩

/-- Empirical True Positive Rate (Recall) at threshold `t` for OoD samples `sOOD`. -/
def rocTpr (sOOD : Finset ι₂) (uOOD : ι₂ → ℝ) (t : ℝ) : ℝ :=
  ((sOOD.filter fun j ↦ t ≤ uOOD j).card : ℝ) / (sOOD.card : ℝ)
lemma rocTpr_def (sOOD : Finset ι₂) (uOOD : ι₂ → ℝ) (t : ℝ) :
    rocTpr sOOD uOOD t = ((sOOD.filter fun j ↦ t ≤ uOOD j).card : ℝ) / (sOOD.card : ℝ) := by rfl
/-- Nonnegativity of `rocTpr`. -/
lemma rocTpr_nonneg (sOOD : Finset ι₂) (uOOD : ι₂ → ℝ) (t : ℝ) : 0 ≤ rocTpr sOOD uOOD t :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
/-- Unit upper bound `rocTpr sOOD uOOD t ≤ 1`. -/
lemma rocTpr_le_one (sOOD : Finset ι₂) (uOOD : ι₂ → ℝ) (t : ℝ) : rocTpr sOOD uOOD t ≤ 1 :=
  filter_ge_div_le_one sOOD uOOD t
/-- `rocTpr sOOD uOOD` is antitone (nonincreasing) in threshold `t`. -/
lemma rocTpr_antitone (sOOD : Finset ι₂) (uOOD : ι₂ → ℝ) : Antitone (rocTpr sOOD uOOD) :=
  filter_ge_div_antitone sOOD uOOD
/-- On a nonempty OoD sample, `rocTpr sOOD uOOD t` equals `1 - empiricalTpr` on negated scores
at `-t`. -/
theorem rocTpr_eq_one_sub_empiricalTpr {sOOD : Finset ι₂} (hsOOD : sOOD.Nonempty)
    (uOOD : ι₂ → ℝ) (t : ℝ) :
    rocTpr sOOD uOOD t =
      1 - ProbabilityTheory.empiricalTpr (fun j : sOOD ↦ -uOOD j.1) (-t) := by
  rw [rocTpr_def, ProbabilityTheory.empiricalTpr_def, Fintype.card_coe]
  have hlt : (Finset.univ.filter fun j : sOOD ↦ -t < -uOOD j.1).card =
      (sOOD.filter fun j ↦ ¬ t ≤ uOOD j).card := by
    refine Finset.card_bij (fun j _ ↦ j.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_lt_neg_iff] at hj
      exact Finset.mem_filter.mpr ⟨j.2, not_le_of_gt hj⟩
    · intro j hj
      obtain ⟨hjs, hnot⟩ := Finset.mem_filter.mp hj
      exact ⟨⟨j, hjs⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_lt_neg (lt_of_not_ge hnot)⟩, rfl⟩
  have hcard : (sOOD.filter fun j ↦ t ≤ uOOD j).card +
      (Finset.univ.filter fun j : sOOD ↦ -t < -uOOD j.1).card = sOOD.card := by
    rw [hlt]
    exact Finset.card_filter_add_card_filter_not (p := fun j ↦ t ≤ uOOD j)
  have hpos : (sOOD.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsOOD.card_ne_zero
  have hcast_add : ((sOOD.filter fun j ↦ t ≤ uOOD j).card : ℝ) +
      ((Finset.univ.filter fun j : sOOD ↦ -t < -uOOD j.1).card : ℝ) = (sOOD.card : ℝ) := by
    exact_mod_cast hcard
  have hcast : ((sOOD.filter fun j ↦ t ≤ uOOD j).card : ℝ) =
      (sOOD.card : ℝ) - ((Finset.univ.filter fun j : sOOD ↦ -t < -uOOD j.1).card : ℝ) := by
    linarith
  rw [hcast, sub_div, div_self hpos]

/-- Empirical False Positive Rate at threshold `t` for iD samples `sID`. -/
def rocFpr (sID : Finset ι₁) (uID : ι₁ → ℝ) (t : ℝ) : ℝ :=
  ((sID.filter fun i ↦ t ≤ uID i).card : ℝ) / (sID.card : ℝ)
lemma rocFpr_def (sID : Finset ι₁) (uID : ι₁ → ℝ) (t : ℝ) :
    rocFpr sID uID t = ((sID.filter fun i ↦ t ≤ uID i).card : ℝ) / (sID.card : ℝ) := by rfl
/-- Nonnegativity of `rocFpr`. -/
lemma rocFpr_nonneg (sID : Finset ι₁) (uID : ι₁ → ℝ) (t : ℝ) : 0 ≤ rocFpr sID uID t :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
/-- Unit upper bound `rocFpr sID uID t ≤ 1`. -/
lemma rocFpr_le_one (sID : Finset ι₁) (uID : ι₁ → ℝ) (t : ℝ) : rocFpr sID uID t ≤ 1 :=
  filter_ge_div_le_one sID uID t
/-- `rocFpr sID uID` is antitone (nonincreasing) in threshold `t`. -/
lemma rocFpr_antitone (sID : Finset ι₁) (uID : ι₁ → ℝ) : Antitone (rocFpr sID uID) :=
  filter_ge_div_antitone sID uID
/-- On a nonempty iD sample, `rocFpr sID uID t` equals `1 - empiricalFpr` on negated scores
at `-t`. -/
theorem rocFpr_eq_one_sub_empiricalFpr {sID : Finset ι₁} (hsID : sID.Nonempty)
    (uID : ι₁ → ℝ) (t : ℝ) :
    rocFpr sID uID t =
      1 - ProbabilityTheory.empiricalFpr (fun i : sID ↦ -uID i.1) (-t) :=
  rocTpr_eq_one_sub_empiricalTpr hsID uID t

/-- Mann–Whitney concordance U-statistic representation of AUROC with half-credit for ties,
bridged to `ProbabilityTheory.empiricalAuc`. -/
def rocAucScore (sID : Finset ι₁) (sOOD : Finset ι₂) (uID : ι₁ → ℝ) (uOOD : ι₂ → ℝ) : ℝ :=
  ProbabilityTheory.empiricalAuc (fun j : sOOD ↦ uOOD j.1) (fun i : sID ↦ uID i.1)
lemma rocAucScore_def (sID : Finset ι₁) (sOOD : Finset ι₂) (uID : ι₁ → ℝ) (uOOD : ι₂ → ℝ) :
    rocAucScore sID sOOD uID uOOD =
      ProbabilityTheory.empiricalAuc (fun j : sOOD ↦ uOOD j.1) (fun i : sID ↦ uID i.1) := by rfl

/-- Double-sum representation of `rocAucScore` over `sID` and `sOOD` via
`ProbabilityTheory.rocIndicator`. -/
theorem rocAucScore_eq_sum_rocIndicator (sID : Finset ι₁) (sOOD : Finset ι₂)
    (uID : ι₁ → ℝ) (uOOD : ι₂ → ℝ) :
    rocAucScore sID sOOD uID uOOD =
      (∑ i ∈ sID, ∑ j ∈ sOOD, ProbabilityTheory.rocIndicator (uOOD j) (uID i)) /
        ((sID.card : ℝ) * (sOOD.card : ℝ)) := by
  rw [rocAucScore_def, ProbabilityTheory.empiricalAuc_def, Fintype.card_coe, Fintype.card_coe,
    mul_comm (sOOD.card : ℝ), Finset.sum_comm]
  congr 1
  rw [← Finset.sum_coe_sort sID fun i ↦
    ∑ j ∈ sOOD, ProbabilityTheory.rocIndicator (uOOD j) (uID i)]
  exact Finset.sum_congr rfl fun i _ ↦
    Finset.sum_coe_sort sOOD fun j ↦ ProbabilityTheory.rocIndicator (uOOD j) (uID i.1)

/-- On `Finset.univ`, `rocAucScore` coincides with `ProbabilityTheory.empiricalAuc`. -/
theorem rocAucScore_univ_eq_empiricalAuc [Fintype ι₁] [Fintype ι₂]
    (uID : ι₁ → ℝ) (uOOD : ι₂ → ℝ) :
    rocAucScore Finset.univ Finset.univ uID uOOD = ProbabilityTheory.empiricalAuc uOOD uID :=
  ProbabilityTheory.empiricalAuc_comp_equiv
    (Equiv.subtypeUnivEquiv Finset.mem_univ)
    (Equiv.subtypeUnivEquiv Finset.mem_univ) uOOD uID

/-- Nonnegativity of `rocAucScore`. -/
theorem rocAucScore_nonneg (sID : Finset ι₁) (sOOD : Finset ι₂)
    (uID : ι₁ → ℝ) (uOOD : ι₂ → ℝ) : 0 ≤ rocAucScore sID sOOD uID uOOD :=
  ProbabilityTheory.empiricalAuc_nonneg _ _

/-- Unit upper bound `rocAucScore sID sOOD uID uOOD ≤ 1`. -/
theorem rocAucScore_le_one (sID : Finset ι₁) (sOOD : Finset ι₂)
    (uID : ι₁ → ℝ) (uOOD : ι₂ → ℝ) : rocAucScore sID sOOD uID uOOD ≤ 1 :=
  ProbabilityTheory.empiricalAuc_le_one _ _

/-- Under strict score separation `uID i < uOOD j` on nonempty samples, `rocAucScore = 1`. -/
theorem rocAucScore_eq_one_of_strict_sep {sID : Finset ι₁} {sOOD : Finset ι₂}
    (hsID : sID.Nonempty) (hsOOD : sOOD.Nonempty) {uID : ι₁ → ℝ} {uOOD : ι₂ → ℝ}
    (hsep : ∀ i ∈ sID, ∀ j ∈ sOOD, uID i < uOOD j) :
    rocAucScore sID sOOD uID uOOD = 1 := by
  have : Nonempty sID := hsID.to_subtype
  have : Nonempty sOOD := hsOOD.to_subtype
  exact (ProbabilityTheory.empiricalAuc_eq_one_iff
    (fun j : sOOD ↦ uOOD j.1) (fun i : sID ↦ uID i.1)).mpr fun j i ↦ hsep i.1 i.2 j.1 j.2

/-- Auxiliary trapezoidal ROC area accumulator over descending thresholds from `(f0, r0)`. -/
def rocTrapezoidalAux (fprFn tprFn : ℝ → ℝ) : ℝ → ℝ → List ℝ → ℝ
  | _, _, [] => 0
  | f0, r0, t :: ts =>
    let f1 := fprFn t
    let r1 := tprFn t
    (f1 - f0) * (r1 + r0) / 2 + rocTrapezoidalAux fprFn tprFn f1 r1 ts
/-- Empirical trapezoidal ROC area integrated over sorted distinct thresholds starting from
`(FPR, TPR) = (0, 0)`. -/
def rocTrapezoidalAuc (sID : Finset ι₁) (sOOD : Finset ι₂)
    (uID : ι₁ → ℝ) (uOOD : ι₂ → ℝ) : ℝ :=
  rocTrapezoidalAux (rocFpr sID uID) (rocTpr sOOD uOOD) 0 0
    ((sID.image uID ∪ sOOD.image uOOD).sort (· ≥ ·))
lemma rocTrapezoidalAuc_def (sID : Finset ι₁) (sOOD : Finset ι₂)
    (uID : ι₁ → ℝ) (uOOD : ι₂ → ℝ) :
    rocTrapezoidalAuc sID sOOD uID uOOD =
      rocTrapezoidalAux (rocFpr sID uID) (rocTpr sOOD uOOD) 0 0
        ((sID.image uID ∪ sOOD.image uOOD).sort (· ≥ ·)) := by rfl

private lemma rocTrapezoidalAux_ofFn (fpr tpr : ℝ → ℝ) :
    ∀ {n : ℕ} (v : Fin n → ℝ) (f0 r0 : ℝ),
      rocTrapezoidalAux fpr tpr f0 r0 (List.ofFn v) =
        ∑ r : Fin n,
          (Fin.cases f0 (fun i ↦ fpr (v i)) r.succ -
            Fin.cases f0 (fun i ↦ fpr (v i)) r.castSucc) *
          (Fin.cases r0 (fun i ↦ tpr (v i)) r.succ +
            Fin.cases r0 (fun i ↦ tpr (v i)) r.castSucc) / 2
  | 0, _, _, _ => by simp [rocTrapezoidalAux]
  | n + 1, v, f0, r0 => by
    rw [List.ofFn_succ, rocTrapezoidalAux, Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, Fin.castSucc_zero]
    rw [rocTrapezoidalAux_ofFn fpr tpr (fun i ↦ v i.succ) (fpr (v 0)) (tpr (v 0))]
    have hf : ∀ p : Fin (n + 1),
        Fin.cases (motive := fun _ ↦ ℝ) (fpr (v 0)) (fun i ↦ fpr (v i.succ)) p =
          Fin.cases (motive := fun _ ↦ ℝ) f0 (fun i ↦ fpr (v i)) p.succ := by
      intro p; refine Fin.cases (motive := fun p ↦
        Fin.cases (motive := fun _ ↦ ℝ) (fpr (v 0)) (fun i ↦ fpr (v i.succ)) p =
          Fin.cases (motive := fun _ ↦ ℝ) f0 (fun i ↦ fpr (v i)) p.succ) rfl (fun _ ↦ rfl) p
    have hr : ∀ p : Fin (n + 1),
        Fin.cases (motive := fun _ ↦ ℝ) (tpr (v 0)) (fun i ↦ tpr (v i.succ)) p =
          Fin.cases (motive := fun _ ↦ ℝ) r0 (fun i ↦ tpr (v i)) p.succ := by
      intro p; refine Fin.cases (motive := fun p ↦
        Fin.cases (motive := fun _ ↦ ℝ) (tpr (v 0)) (fun i ↦ tpr (v i.succ)) p =
          Fin.cases (motive := fun _ ↦ ℝ) r0 (fun i ↦ tpr (v i)) p.succ) rfl (fun _ ↦ rfl) p
    have hsc : ∀ r : Fin n, r.succ.castSucc = r.castSucc.succ := fun r ↦ Fin.ext rfl
    simp only [hf, hr, hsc, Fin.cases_succ]

private lemma card_filter_ge_succ_eq_gt_castSucc {α : Type*} {m : ℕ} (g : Fin (m + 1) ↪o ℝ)
    (s : Finset α) (u : α → ℝ) (hS_range : ∀ a ∈ s, ∃ p : Fin (m + 1), g p = u a)
    (k : Fin m) :
    ((s.filter fun a ↦ g k.succ ≤ u a).card : ℝ) / (s.card : ℝ) =
      ((Finset.univ.filter fun a : s ↦ g k.castSucc < u a.1).card : ℝ) /
        (Fintype.card s : ℝ) := by
  rw [Fintype.card_coe]
  congr 2
  refine Finset.card_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).1⟩) ?_
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (g.strictMono k.castSucc_lt_succ).trans_le (Finset.mem_filter.mp ha).2⟩
  · intro a ha
    obtain ⟨p, hp⟩ := hS_range a.1 a.2
    have hlt : k.castSucc < p := g.strictMono.lt_iff_lt.mp (hp.symm ▸ (Finset.mem_filter.mp ha).2)
    have hle : k.succ ≤ p :=
      Fin.le_def.mpr (Nat.succ_le_of_lt (by simpa only [Fin.lt_def, Fin.val_castSucc] using hlt))
    exact ⟨a.1, Finset.mem_filter.mpr ⟨a.2, hp ▸ g.monotone hle⟩, rfl⟩

/-- **Exact equivalence between trapezoidal ROC integration and Mann–Whitney AUROC**:
`rocTrapezoidalAuc` computed from empirical `(FPR, TPR)` points equals `rocAucScore`. -/
theorem rocTrapezoidalAuc_eq_rocAucScore (sID : Finset ι₁) (sOOD : Finset ι₂)
    (uID : ι₁ → ℝ) (uOOD : ι₂ → ℝ) :
    rocTrapezoidalAuc sID sOOD uID uOOD = rocAucScore sID sOOD uID uOOD := by
  let pos : sOOD → ℝ := fun j ↦ uOOD j.1
  let neg : sID → ℝ := fun i ↦ uID i.1
  let S : Finset ℝ := sID.image uID ∪ sOOD.image uOOD
  let m : ℕ := S.card
  let a : ℝ := if h : S.Nonempty then S.min' h - 1 else 0
  have ha_lt : ∀ x ∈ S, a < x := fun x hx ↦ by
    have hne : S.Nonempty := ⟨x, hx⟩
    simp only [a, hne, ↓reduceDIte]
    linarith [S.min'_le x hx]
  let S' : Finset ℝ := insert a S
  have hcard : S'.card = m + 1 :=
    Finset.card_insert_of_notMem fun ha ↦ lt_irrefl a (ha_lt a ha)
  let g : Fin (m + 1) ↪o ℝ := S'.orderEmbOfFin hcard
  have hrange : ∀ x ∈ S', ∃ p : Fin (m + 1), g p = x := fun x hx ↦ by
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S' hcard] at hx
    exact hx
  have hS_range : ∀ {x : ℝ}, x ∈ S → ∃ p : Fin (m + 1), g p = x :=
    fun hx ↦ hrange _ (Finset.mem_insert_of_mem hx)
  have hg0 : g 0 = a := by
    obtain ⟨p₀, hp₀⟩ := hrange a (Finset.mem_insert_self a S)
    rcases Finset.mem_insert.mp (Finset.orderEmbOfFin_mem S' hcard 0) with h0 | h0
    · exact h0
    · exact absurd (hp₀ ▸ g.monotone (Fin.zero_le p₀)) (not_le_of_gt (ha_lt _ h0))
  have hcover : ∀ x ∈ S, g 0 < x ∧ x ≤ g (Fin.last m) := fun x hx ↦ by
    obtain ⟨px, hpx⟩ := hS_range hx
    exact ⟨hg0 ▸ ha_lt x hx, hpx ▸ g.monotone (Fin.le_last px)⟩
  have hneg_cov : ∀ i : sID, g 0 < neg i ∧ neg i ≤ g (Fin.last m) := fun i ↦
    hcover (uID i.1) (Finset.mem_union_left _ (Finset.mem_image_of_mem uID i.2))
  have hbin : ∀ (k : Fin m) {x : ℝ}, x ∈ S → g k.castSucc < x → x ≤ g k.succ →
      x = g k.succ := by
    intro k x hx hlt hle
    obtain ⟨p, rfl⟩ := hS_range hx
    have hp1 : k.val < p.val := by
      simpa only [Fin.lt_def, Fin.val_castSucc] using g.strictMono.lt_iff_lt.mp hlt
    have hp2 : p.val ≤ k.val + 1 := by
      simpa only [Fin.le_def, Fin.val_succ] using g.strictMono.le_iff_le.mp hle
    congr 1; ext; simp only [Fin.val_succ]; omega
  have hsep : ∀ k : Fin m, ∀ j : sOOD, ∀ i : sID,
      g k.castSucc < pos j → pos j ≤ g k.succ →
      g k.castSucc < neg i → neg i ≤ g k.succ → pos j = neg i :=
    fun k j i hj1 hj2 hi1 hi2 ↦
      (hbin k (Finset.mem_union_right _ (Finset.mem_image_of_mem uOOD j.2)) hj1 hj2).trans
        (hbin k (Finset.mem_union_left _ (Finset.mem_image_of_mem uID i.2)) hi1 hi2).symm
  let ts : List ℝ := S.sort (· ≥ ·)
  have hts_len : ts.length = m := S.length_sort (· ≥ ·)
  let v : Fin m → ℝ := fun r ↦ ts[r.1]'(by rw [hts_len]; exact r.2)
  have hts_ofFn : List.ofFn v = ts :=
    List.ext_getElem (by simp [hts_len]) fun i hi₁ hi₂ ↦ by simp [v]
  have hf1_eq : (fun k : Fin m ↦ g k.succ) = S.orderEmbOfFin rfl := by
    refine Finset.orderEmbOfFin_unique (s := S) rfl (fun k ↦ ?_)
      (fun a b hab ↦ g.strictMono (Fin.succ_lt_succ_iff.mpr hab))
    have hgt : a < g k.succ := hg0 ▸ g.strictMono (Fin.succ_pos k)
    rcases Finset.mem_insert.mp (Finset.orderEmbOfFin_mem S' hcard k.succ) with hmem | hmem
    · exact absurd hmem hgt.ne'
    · exact hmem
  have hf2_eq : (fun k : Fin m ↦ v k.rev) = S.orderEmbOfFin rfl := by
    refine Finset.orderEmbOfFin_unique (s := S) rfl (fun k ↦ ?_) fun k₁ k₂ hk ↦ ?_
    · exact (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)
    · have hrev : k₂.rev.1 < k₁.rev.1 := by simp only [Fin.val_rev]; omega
      exact List.pairwise_iff_getElem.mp (Finset.sortedGT_sort S).pairwise _ _
        (by rw [hts_len]; exact k₂.rev.2) (by rw [hts_len]; exact k₁.rev.2) hrev
  have hv_eq : ∀ r : Fin m, v r = g r.rev.succ := fun r ↦ by
    have h := congrFun (hf1_eq.trans hf2_eq.symm) r.rev
    simpa [Fin.rev_rev] using h.symm
  have hFpr_step : ∀ k : Fin m,
      rocFpr sID uID (g k.succ) = ProbabilityTheory.empiricalFpr neg (g k.castSucc) := fun k ↦ by
    rw [rocFpr_def, ProbabilityTheory.empiricalFpr_def]
    exact card_filter_ge_succ_eq_gt_castSucc g sID uID
      (fun i hi ↦ hS_range (Finset.mem_union_left _ (Finset.mem_image_of_mem uID hi))) k
  have hTpr_step : ∀ k : Fin m,
      rocTpr sOOD uOOD (g k.succ) = ProbabilityTheory.empiricalTpr pos (g k.castSucc) := fun k ↦ by
    rw [rocTpr_def, ProbabilityTheory.empiricalTpr_def]
    exact card_filter_ge_succ_eq_gt_castSucc g sOOD uOOD
      (fun j hj ↦ hS_range (Finset.mem_union_right _ (Finset.mem_image_of_mem uOOD hj))) k
  have hFpr_last : ProbabilityTheory.empiricalFpr neg (g (Fin.last m)) = 0 :=
    (ProbabilityTheory.empiricalFpr_eq_zero_iff neg (g (Fin.last m))).mpr
      fun i ↦ (hneg_cov i).2
  have hTpr_last : ProbabilityTheory.empiricalTpr pos (g (Fin.last m)) = 0 :=
    (ProbabilityTheory.empiricalTpr_eq_zero_iff pos (g (Fin.last m))).mpr fun j ↦
      (hcover (uOOD j.1) (Finset.mem_union_right _ (Finset.mem_image_of_mem uOOD j.2))).2
  have hFpr_cases : ∀ p : Fin (m + 1),
      Fin.cases (0 : ℝ) (fun r ↦ rocFpr sID uID (v r)) p =
        ProbabilityTheory.empiricalFpr neg (g p.rev) := by
    intro p
    cases p using Fin.cases with
    | zero =>
      have hrz : (0 : Fin (m + 1)).rev = Fin.last m := Fin.ext (by simp)
      simp [hrz, hFpr_last]
    | succ r =>
      have hrev : (r.succ : Fin (m + 1)).rev = r.rev.castSucc := Fin.ext (by simp)
      rw [Fin.cases_succ, hv_eq r, hrev]
      exact hFpr_step r.rev
  have hTpr_cases : ∀ p : Fin (m + 1),
      Fin.cases (0 : ℝ) (fun r ↦ rocTpr sOOD uOOD (v r)) p =
        ProbabilityTheory.empiricalTpr pos (g p.rev) := by
    intro p
    cases p using Fin.cases with
    | zero =>
      have hrz : (0 : Fin (m + 1)).rev = Fin.last m := Fin.ext (by simp)
      simp [hrz, hTpr_last]
    | succ r =>
      have hrev : (r.succ : Fin (m + 1)).rev = r.rev.castSucc := Fin.ext (by simp)
      rw [Fin.cases_succ, hv_eq r, hrev]
      exact hTpr_step r.rev
  have hrev_succ : ∀ r : Fin m, r.succ.rev = r.rev.castSucc := fun r ↦ Fin.ext (by simp)
  have hrev_castSucc : ∀ r : Fin m, r.castSucc.rev = r.rev.succ :=
    fun r ↦ Fin.ext (by simp; omega)
  have htrap : rocTrapezoidalAuc sID sOOD uID uOOD =
      ProbabilityTheory.trapezoidalRocArea pos neg g := by
    rw [rocTrapezoidalAuc_def]
    change rocTrapezoidalAux (rocFpr sID uID) (rocTpr sOOD uOOD) 0 0 ts = _
    rw [← hts_ofFn, rocTrapezoidalAux_ofFn]
    simp_rw [hFpr_cases, hTpr_cases, hrev_succ, hrev_castSucc]
    let eRev : Fin m ≃ Fin m := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
    rw [ProbabilityTheory.trapezoidalRocArea_def, ← Equiv.sum_comp eRev]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [eRev, Equiv.coe_fn_mk, Fin.rev_rev]
    ring
  rw [htrap, rocAucScore_def]
  exact ProbabilityTheory.trapezoidalRocArea_eq_empiricalAuc pos neg g g.strictMono hneg_cov hsep

/-- Empirical precision $\mathrm{TP} / (\mathrm{TP} + \mathrm{FP})$ at threshold `t` when OoD
samples `sOOD` are positive and iD samples `sID` are negative, bridged to
`Statistics.binaryPrecision`. -/
def precisionAt (sID : Finset ι₁) (sOOD : Finset ι₂) (uID : ι₁ → ℝ) (uOOD : ι₂ → ℝ)
    (t : ℝ) : ℝ :=
  Statistics.binaryPrecision
    ((sOOD.filter fun j ↦ t ≤ uOOD j).card : ℝ)
    ((sID.filter fun i ↦ t ≤ uID i).card : ℝ)
lemma precisionAt_def (sID : Finset ι₁) (sOOD : Finset ι₂) (uID : ι₁ → ℝ) (uOOD : ι₂ → ℝ)
    (t : ℝ) :
    precisionAt sID sOOD uID uOOD t =
      Statistics.binaryPrecision
        ((sOOD.filter fun j ↦ t ≤ uOOD j).card : ℝ)
        ((sID.filter fun i ↦ t ≤ uID i).card : ℝ) := by rfl
/-- Nonnegativity of `precisionAt`. -/
lemma precisionAt_nonneg (sID : Finset ι₁) (sOOD : Finset ι₂) (uID : ι₁ → ℝ) (uOOD : ι₂ → ℝ)
    (t : ℝ) : 0 ≤ precisionAt sID sOOD uID uOOD t := by
  rw [precisionAt_def, Statistics.binaryPrecision_def]
  positivity
/-- Unit upper bound `precisionAt sID sOOD uID uOOD t ≤ 1`. -/
lemma precisionAt_le_one (sID : Finset ι₁) (sOOD : Finset ι₂) (uID : ι₁ → ℝ) (uOOD : ι₂ → ℝ)
    (t : ℝ) : precisionAt sID sOOD uID uOOD t ≤ 1 := by
  rw [precisionAt_def, Statistics.binaryPrecision_def]
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Empirical Area Under the Precision–Recall Curve (`average_precision_score`), averaging
`precisionAt` over positive (out-of-distribution) sample scores. -/
def auprcScore (sID : Finset ι₁) (sOOD : Finset ι₂) (uID : ι₁ → ℝ) (uOOD : ι₂ → ℝ) : ℝ :=
  (∑ j ∈ sOOD, precisionAt sID sOOD uID uOOD (uOOD j)) / (sOOD.card : ℝ)
lemma auprcScore_def (sID : Finset ι₁) (sOOD : Finset ι₂) (uID : ι₁ → ℝ) (uOOD : ι₂ → ℝ) :
    auprcScore sID sOOD uID uOOD =
      (∑ j ∈ sOOD, precisionAt sID sOOD uID uOOD (uOOD j)) / (sOOD.card : ℝ) := by rfl

private lemma card_filter_le_eq_add_eq {α : Type*} (s : Finset α) (u : α → ℝ) (t : ℝ) :
    (s.filter fun a ↦ t ≤ u a).card =
      (s.filter fun a ↦ t < u a).card + (s.filter fun a ↦ u a = t).card := by
  classical
  have hpart : s.filter (fun a ↦ t ≤ u a) =
      s.filter (fun a ↦ t < u a) ∪ s.filter (fun a ↦ u a = t) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨ha, hle⟩ ↦ (lt_or_eq_of_le hle).elim (fun h ↦ Or.inl ⟨ha, h⟩)
      (fun h ↦ Or.inr ⟨ha, h.symm⟩),
      fun h ↦ h.elim (fun ⟨ha, hlt⟩ ↦ ⟨ha, hlt.le⟩) (fun ⟨ha, heq⟩ ↦ ⟨ha, heq ▸ le_rfl⟩)⟩
  have hdisj : Disjoint (s.filter fun a ↦ t < u a) (s.filter fun a ↦ u a = t) := by
    rw [Finset.disjoint_left]; intro a h1 h2
    exact (Finset.mem_filter.mp h1).2.ne' (Finset.mem_filter.mp h2).2
  rw [hpart, Finset.card_union_of_disjoint hdisj]

/-- Step-sum representation of `auprcScore` over distinct OoD score thresholds
$t \in u_{\mathrm{OOD}}(s_{\mathrm{OOD}})$, matching $\sum_t \Delta\mathrm{Recall}(t) \cdot
\mathrm{Precision}(t)$. -/
theorem auprcScore_eq_sum_delta_recall (sID : Finset ι₁) (sOOD : Finset ι₂)
    (uID : ι₁ → ℝ) (uOOD : ι₂ → ℝ) :
    auprcScore sID sOOD uID uOOD =
      ∑ t ∈ sOOD.image uOOD,
        (rocTpr sOOD uOOD t -
          ((sOOD.filter fun j ↦ t < uOOD j).card : ℝ) / (sOOD.card : ℝ)) *
          precisionAt sID sOOD uID uOOD t := by
  rw [auprcScore_def]
  have hfib : (∑ j ∈ sOOD, precisionAt sID sOOD uID uOOD (uOOD j)) =
      ∑ t ∈ sOOD.image uOOD,
        ((sOOD.filter fun j ↦ uOOD j = t).card : ℝ) * precisionAt sID sOOD uID uOOD t := by
    rw [← Finset.sum_fiberwise_of_maps_to (f := fun j ↦ precisionAt sID sOOD uID uOOD (uOOD j))
      (g := uOOD) (s := sOOD) (t := sOOD.image uOOD) fun j hj ↦ Finset.mem_image_of_mem uOOD hj]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hc : (∑ j ∈ sOOD.filter (fun j ↦ uOOD j = t), precisionAt sID sOOD uID uOOD (uOOD j)) =
        ∑ _j ∈ sOOD.filter (fun j ↦ uOOD j = t), precisionAt sID sOOD uID uOOD t :=
      Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul]
  rw [hfib, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [rocTpr_def, card_filter_le_eq_add_eq, Nat.cast_add, add_div, add_sub_cancel_left,
    div_mul_eq_mul_div]

/-- Nonnegativity of `auprcScore`. -/
theorem auprcScore_nonneg (sID : Finset ι₁) (sOOD : Finset ι₂)
    (uID : ι₁ → ℝ) (uOOD : ι₂ → ℝ) : 0 ≤ auprcScore sID sOOD uID uOOD :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ precisionAt_nonneg sID sOOD uID uOOD _)
    (Nat.cast_nonneg _)

/-- Unit upper bound `auprcScore sID sOOD uID uOOD ≤ 1`. -/
theorem auprcScore_le_one (sID : Finset ι₁) (sOOD : Finset ι₂)
    (uID : ι₁ → ℝ) (uOOD : ι₂ → ℝ) : auprcScore sID sOOD uID uOOD ≤ 1 := by
  rw [auprcScore_def]
  by_cases h : sOOD.card = 0
  · simp [h]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))]
    exact (Finset.sum_le_sum fun j _ ↦ precisionAt_le_one sID sOOD uID uOOD (uOOD j)).trans
      (by simp)

/-- Under strict score separation `uID i < uOOD j` on a nonempty OoD sample, `auprcScore = 1`. -/
theorem auprcScore_eq_one_of_strict_sep (sID : Finset ι₁) {sOOD : Finset ι₂}
    (hsOOD : sOOD.Nonempty) {uID : ι₁ → ℝ} {uOOD : ι₂ → ℝ}
    (hsep : ∀ i ∈ sID, ∀ j ∈ sOOD, uID i < uOOD j) :
    auprcScore sID sOOD uID uOOD = 1 := by
  rw [auprcScore_def]
  have hprec : ∀ j ∈ sOOD, precisionAt sID sOOD uID uOOD (uOOD j) = 1 := fun j hj ↦ by
    have hID0 : sID.filter (fun i ↦ uOOD j ≤ uID i) = ∅ := Finset.filter_eq_empty_iff.mpr
      fun i hi hle ↦ absurd (hsep i hi j hj) (not_lt_of_ge hle)
    have hOODpos : 0 < ((sOOD.filter fun k ↦ uOOD j ≤ uOOD k).card : ℝ) := by
      have hc : 0 < (sOOD.filter fun k ↦ uOOD j ≤ uOOD k).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, le_rfl⟩⟩
      positivity
    rw [precisionAt_def, Statistics.binaryPrecision_def, hID0, Finset.card_empty,
      Nat.cast_zero, add_zero, div_self hOODpos.ne']
  rw [Finset.sum_congr rfl hprec, Finset.sum_const, nsmul_eq_mul, mul_one,
    div_self (Nat.cast_ne_zero.mpr hsOOD.card_ne_zero)]

end OoDMetrics

end Papers.arxiv_2512_05526

end
