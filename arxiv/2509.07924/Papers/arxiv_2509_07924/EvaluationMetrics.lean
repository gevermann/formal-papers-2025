module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu Phu Le, Phuc Hao Do, Vo Hoang Long
   Nguyen, Nang Hung Van Nguyen, "A Non-Monotonic Relationship: An Empirical Analysis of Hybrid
   Quantum Classifiers for Unseen Ransomware Detection", arXiv:2509.07924,
   https://arxiv.org/abs/2509.07924. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification Evaluation Metrics & Empirical Table Analysis (`arXiv:2509.07924`)

Formalizes the binary classification evaluation metrics used in Algorithm 1 (`main.tex:126–151`)
and Section 4 (`main.tex:222–280`) — accuracy, precision, recall, and F1-score — together with
exact arithmetic verification of the empirical relationships reported in Table 1
(`main.tex:174–187`) and Table 2 (`main.tex:246–266`) of Le et al. (`arXiv:2509.07924`).
-/

public section

namespace Papers.arxiv_2509_07924

/-- Binary classification confusion matrix counts `(TP, FP, TN, FN)` (`main.tex:138, 147, 225`). -/
@[ext]
structure ConfusionMatrix where
  /-- True positives (correctly detected ransomware samples). -/
  tp : ℕ
  /-- False positives (benign files misclassified as ransomware). -/
  fp : ℕ
  /-- True negatives (correctly identified benign samples). -/
  tn : ℕ
  /-- False negatives (missed ransomware samples). -/
  fn : ℕ

/-- Total number of evaluated samples `TP + FP + TN + FN`. -/
def ConfusionMatrix.total (cm : ConfusionMatrix) : ℕ :=
  cm.tp + cm.fp + cm.tn + cm.fn

/-- Classification accuracy `(TP + TN) / (TP + FP + TN + FN)`. -/
noncomputable def ConfusionMatrix.accuracy (cm : ConfusionMatrix) : ℝ :=
  ((cm.tp + cm.tn : ℕ) : ℝ) / (cm.total : ℝ)

/-- Classification precision `TP / (TP + FP)`. -/
noncomputable def ConfusionMatrix.precision (cm : ConfusionMatrix) : ℝ :=
  (cm.tp : ℝ) / ((cm.tp + cm.fp : ℕ) : ℝ)

/-- Classification recall (true positive rate) `TP / (TP + FN)`. -/
noncomputable def ConfusionMatrix.recall (cm : ConfusionMatrix) : ℝ :=
  (cm.tp : ℝ) / ((cm.tp + cm.fn : ℕ) : ℝ)

/-- Classification F1-score `2 * TP / (2 * TP + FP + FN)`. -/
noncomputable def ConfusionMatrix.f1Score (cm : ConfusionMatrix) : ℝ :=
  (2 * (cm.tp : ℝ)) / ((2 * cm.tp + cm.fp + cm.fn : ℕ) : ℝ)

/-- Accuracy lies in `[0, 1]` whenever at least one sample is evaluated. -/
theorem ConfusionMatrix.accuracy_mem_Icc (cm : ConfusionMatrix) (htot : 0 < cm.total) :
    cm.accuracy ∈ Set.Icc 0 1 := by
  rw [ConfusionMatrix.accuracy, Set.mem_Icc]
  have hpos : (0 : ℝ) < (cm.total : ℝ) := Nat.cast_pos.mpr htot
  refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).mpr ?_⟩
  exact_mod_cast (show cm.tp + cm.tn ≤ cm.tp + cm.fp + cm.tn + cm.fn by omega)

/-- Precision lies in `[0, 1]` whenever at least one positive prediction is made. -/
theorem ConfusionMatrix.precision_mem_Icc (cm : ConfusionMatrix) (hpos : 0 < cm.tp + cm.fp) :
    cm.precision ∈ Set.Icc 0 1 := by
  rw [ConfusionMatrix.precision, Set.mem_Icc]
  have hden : (0 : ℝ) < ((cm.tp + cm.fp : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
  refine ⟨div_nonneg (Nat.cast_nonneg _) hden.le, (div_le_one hden).mpr ?_⟩
  exact_mod_cast (show cm.tp ≤ cm.tp + cm.fp by omega)

/-- Recall lies in `[0, 1]` whenever at least one positive ground-truth sample exists. -/
theorem ConfusionMatrix.recall_mem_Icc (cm : ConfusionMatrix) (hpos : 0 < cm.tp + cm.fn) :
    cm.recall ∈ Set.Icc 0 1 := by
  rw [ConfusionMatrix.recall, Set.mem_Icc]
  have hden : (0 : ℝ) < ((cm.tp + cm.fn : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
  refine ⟨div_nonneg (Nat.cast_nonneg _) hden.le, (div_le_one hden).mpr ?_⟩
  exact_mod_cast (show cm.tp ≤ cm.tp + cm.fn by omega)

/-- F1-score lies in `[0, 1]` whenever `2 * TP + FP + FN > 0`. -/
theorem ConfusionMatrix.f1Score_mem_Icc (cm : ConfusionMatrix)
    (hpos : 0 < 2 * cm.tp + cm.fp + cm.fn) :
    cm.f1Score ∈ Set.Icc 0 1 := by
  rw [ConfusionMatrix.f1Score, Set.mem_Icc]
  have hden : (0 : ℝ) < ((2 * cm.tp + cm.fp + cm.fn : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
  refine ⟨div_nonneg (by positivity) hden.le, (div_le_one hden).mpr ?_⟩
  push_cast
  linarith [show (0 : ℝ) ≤ (cm.fp : ℝ) from Nat.cast_nonneg _,
    show (0 : ℝ) ≤ (cm.fn : ℝ) from Nat.cast_nonneg _]

/-- Precision equals `0` whenever there are no true positives (`TP = 0`). -/
theorem ConfusionMatrix.precision_eq_zero_of_tp_zero (cm : ConfusionMatrix) (htp : cm.tp = 0) :
    cm.precision = 0 := by
  simp [ConfusionMatrix.precision, htp]

/-- Recall equals `0` whenever there are no true positives (`TP = 0`). -/
theorem ConfusionMatrix.recall_eq_zero_of_tp_zero (cm : ConfusionMatrix) (htp : cm.tp = 0) :
    cm.recall = 0 := by
  simp [ConfusionMatrix.recall, htp]

/-- Harmonic-mean identity: whenever `TP > 0`, the F1-score equals
`2 * precision * recall / (precision + recall)`. -/
theorem ConfusionMatrix.f1Score_eq_harmonicMean (cm : ConfusionMatrix) (htp : 0 < cm.tp) :
    cm.f1Score = 2 * cm.precision * cm.recall / (cm.precision + cm.recall) := by
  simp only [ConfusionMatrix.f1Score, ConfusionMatrix.precision, ConfusionMatrix.recall]
  have htp' : (0 : ℝ) < (cm.tp : ℝ) := Nat.cast_pos.mpr htp
  have hfp : (0 : ℝ) ≤ (cm.fp : ℝ) := Nat.cast_nonneg _
  have hfn : (0 : ℝ) ≤ (cm.fn : ℝ) := Nat.cast_nonneg _
  have hd1 : (0 : ℝ) < ((cm.tp + cm.fp : ℕ) : ℝ) := by push_cast; linarith
  have hd2 : (0 : ℝ) < ((cm.tp + cm.fn : ℕ) : ℝ) := by push_cast; linarith
  have hd3 : (0 : ℝ) < ((2 * cm.tp + cm.fp + cm.fn : ℕ) : ℝ) := by push_cast; linarith
  have hsum_pos : (0 : ℝ) <
      (cm.tp : ℝ) / ((cm.tp + cm.fp : ℕ) : ℝ) + (cm.tp : ℝ) / ((cm.tp + cm.fn : ℕ) : ℝ) :=
    add_pos (div_pos htp' hd1) (div_pos htp' hd2)
  rw [eq_div_iff (ne_of_gt hsum_pos)]
  push_cast
  field_simp [ne_of_gt hd1, ne_of_gt hd2, ne_of_gt hd3]
  ring

/-- The F1-score is bounded between `min precision recall` and `max precision recall`. -/
theorem ConfusionMatrix.f1Score_between_precision_recall (cm : ConfusionMatrix) (htp : 0 < cm.tp) :
    min cm.precision cm.recall ≤ cm.f1Score ∧ cm.f1Score ≤ max cm.precision cm.recall := by
  rw [cm.f1Score_eq_harmonicMean htp]
  have htp' : (0 : ℝ) < (cm.tp : ℝ) := Nat.cast_pos.mpr htp
  have hp : 0 < cm.precision := div_pos htp' (Nat.cast_pos.mpr (by omega))
  have hr : 0 < cm.recall := div_pos htp' (Nat.cast_pos.mpr (by omega))
  have hpr : 0 < cm.precision + cm.recall := add_pos hp hr
  constructor
  · rw [le_div_iff₀ hpr]
    rcases le_total cm.precision cm.recall with h | h
    · rw [min_eq_left h]
      nlinarith
    · rw [min_eq_right h]
      nlinarith
  · rw [div_le_iff₀ hpr]
    rcases le_total cm.precision cm.recall with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      nlinarith

/-- Adding false negatives strictly decreases recall whenever `TP > 0` (`main.tex:225`). -/
theorem ConfusionMatrix.recall_strictAnti_fn (tp fp tn fn₁ fn₂ : ℕ)
    (htp : 0 < tp) (hfn : fn₁ < fn₂) :
    (ConfusionMatrix.mk tp fp tn fn₂).recall < (ConfusionMatrix.mk tp fp tn fn₁).recall := by
  simp only [ConfusionMatrix.recall]
  have htp' : (0 : ℝ) < (tp : ℝ) := Nat.cast_pos.mpr htp
  have h1 : (0 : ℝ) < ((tp + fn₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : ((tp + fn₁ : ℕ) : ℝ) < ((tp + fn₂ : ℕ) : ℝ) := by
    exact_mod_cast (by omega : tp + fn₁ < tp + fn₂)
  exact div_lt_div_of_pos_left htp' h1 hlt

/-- Reported cumulative explained variance percentages in Table 1 (`main.tex:174–187`) for
`n ∈ {4, 8, 12}` PCA components (qubits). -/
noncomputable def table1ExplainedVariance : Fin 3 → ℝ
  | 0 => 19.14
  | 1 => 29.07
  | 2 => 35.50

/-- Table 1 (`main.tex:174–187`): cumulative explained variance increases strictly across
`4 → 8 → 12` components, remains well below `100%` (information bottleneck), and exhibits
diminishing marginal gain per added 4-component block (`9.93% > 6.43%`). -/
theorem table1_explainedVariance_properties :
    table1ExplainedVariance 0 < table1ExplainedVariance 1 ∧
      table1ExplainedVariance 1 < table1ExplainedVariance 2 ∧
      table1ExplainedVariance 2 < 100 ∧
      table1ExplainedVariance 2 - table1ExplainedVariance 1 <
        table1ExplainedVariance 1 - table1ExplainedVariance 0 := by
  simp only [table1ExplainedVariance]
  norm_num

/-- Reported empirical test-set recall percentages in Table 2 (`main.tex:246–266`) for the
4-, 8-, and 12-qubit hybrid VQC models. -/
noncomputable def table2VqcRecall : Fin 3 → ℝ
  | 0 => 42.60
  | 1 => 40.00
  | 2 => 55.06

/-- Reported empirical test-set AUC values in Table 2 (`main.tex:246–266`) for the 4-, 8-, and
12-qubit hybrid VQC models. -/
noncomputable def table2VqcAuc : Fin 3 → ℝ
  | 0 => 0.5994
  | 1 => 0.4624
  | 2 => 0.5374

/-- Reported empirical test-set recall percentage of the top classical baseline (Logistic
Regression) in Table 2 (`main.tex:230, 256`). -/
noncomputable def table2LogisticRecall : ℝ := 97.66

/-- Non-monotonicity of VQC recall and AUC across qubit counts `4 → 8 → 12` in Table 2
(`main.tex:242–278`), together with the >42 percentage-point recall deficit relative to
Logistic Regression (`main.tex:243`). -/
theorem table2_nonMonotonic_and_deficit :
    (table2VqcRecall 1 < table2VqcRecall 0 ∧ table2VqcRecall 1 < table2VqcRecall 2) ∧
      (table2VqcAuc 1 < table2VqcAuc 0 ∧ table2VqcAuc 1 < table2VqcAuc 2) ∧
      42 < table2LogisticRecall - table2VqcRecall 2 := by
  simp only [table2VqcRecall, table2VqcAuc, table2LogisticRecall]
  norm_num

/-- Non-degenerate test-set witness on `518` samples (`main.tex:113`) jointly satisfying all
hypotheses of `ConfusionMatrix` metric bounds and the harmonic-mean identity. -/
theorem confusionMatrix_nonvacuous_witness :
    let cm : ConfusionMatrix := ⟨376, 6, 127, 9⟩
    cm.total = 518 ∧ cm.accuracy ∈ Set.Icc 0 1 ∧ cm.precision ∈ Set.Icc 0 1 ∧
      cm.recall ∈ Set.Icc 0 1 ∧ cm.f1Score ∈ Set.Icc 0 1 ∧
      cm.f1Score = 2 * cm.precision * cm.recall / (cm.precision + cm.recall) := by
  intro cm
  refine ⟨by decide, cm.accuracy_mem_Icc (by decide), cm.precision_mem_Icc (by decide),
    cm.recall_mem_Icc (by decide), cm.f1Score_mem_Icc (by decide),
    cm.f1Score_eq_harmonicMean (by decide)⟩

end Papers.arxiv_2509_07924

end
