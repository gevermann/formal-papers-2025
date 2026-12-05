module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sounak Bhowmik, Travis S. Humble, Himanshu
   Thapliyal, "Quantum Properties Trojans (QuPTs) for Attacking Quantum Neural Networks",
   arXiv:2507.08202, https://arxiv.org/abs/2507.08202. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08202.Defs
public import Papers.arxiv_2507_08202.ClassANoiseInjector
public import Papers.arxiv_2507_08202.ClassBAncillaTrigger
public import Papers.arxiv_2507_08202.ClassCHadamardImplant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Pooling Layer, Classification Metrics, and Joint Non-Vacuity Witnesses

This module formalizes the parameterized controlled-`R_Z` quantum pooling layer of Section V-A
(`main.tex:278`), the binary classification performance metrics and all-negative collapse of
Section VI (`main.tex:323-331, 346-348`), and an unconditional non-degenerate joint witness
integrating the QNN, Class-A/B/C Trojans, IonQ Aria-1 depolarizing channel, and balanced
classification metrics from Bhowmik, Humble, and Thapliyal (`arXiv:2507.08202`).

## Main definitions

* `Papers.arxiv_2507_08202.crzPhase` and `quantumPoolingCircuit`: controlled-`R_Z` phase factor
  and the `(n - 1)`-gate pooling circuit where wire `i + 1` controls `R_Z(θ_i)` on wire `i`
  (`main.tex:278`).
* `Papers.arxiv_2507_08202.ConfusionMatrix`, `ConfusionMatrix.accuracyPct`, `precision`,
  `recallRate`, `f1Score`, `tpr`, `fpr`: binary classification metrics (`main.tex:323-331`).
* `Papers.arxiv_2507_08202.witnessQNN`: concrete two-qubit QNN with Pauli-`X` class encoder,
  controlled-`R_Z` VQC, and wire-`0` Pauli-`Z` observable.

## Main results

* `Papers.arxiv_2507_08202.quantumPoolingCircuit_eval_ket` and
  `quantumPoolingCircuit_measureProb_ket`: exact diagonal phase action and computational-basis
  probability invariance of the quantum pooling layer.
* `Papers.arxiv_2507_08202.ConfusionMatrix.f1Score_eq_two_tp_div` and
  `ConfusionMatrix.all_negative_balanced_collapse`: algebraic metric bounds and the balanced
  all-negative collapse (`Acc = 50%`, `Recall = 0`, `F1 = 0`, `TP + FP = 0`, `main.tex:346-348`).
* `Papers.arxiv_2507_08202.qupt_joint_nonvacuity_witness`: unconditional intended-domain
  joint witness verifying class separation, Class-A/B noiseless stealth, IonQ Aria-1 noisy
  degradation, Class-C benign stealth and noiseless collapse, and balanced metric collapse.
-/

public section

namespace Papers.arxiv_2507_08202

open Cslib.Quantum Matrix Finset
open scoped Kronecker

/-! ### Quantum pooling layer (`main.tex:278`) -/

/-- Phase factor imparted by `crzGate θ` on computational basis bits `(ctrl, tgt)`. -/
noncomputable def crzPhase (ctrl tgt : Bool) (θ : ℝ) : ℂ :=
  if ctrl then
    if tgt then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
    else Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))
  else 1

/-- Every controlled-`R_Z` phase factor has unit modulus. -/
@[simp]
theorem norm_crzPhase (ctrl tgt : Bool) (θ : ℝ) : ‖crzPhase ctrl tgt θ‖ = 1 := by
  rw [crzPhase]
  cases ctrl
  · simp
  · cases tgt
    · simp only [ite_true, Bool.false_eq_true, ite_false]
      have harg : -(Complex.I * ((θ / 2 : ℝ) : ℂ)) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    · simp only [ite_true]
      have harg : Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I := by ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- A single controlled-`R_Z(θ)` pooling gate with control wire `i + 1` and target wire `i`
(`main.tex:278`). -/
noncomputable def poolingCRZGate {n : ℕ} (i : ℕ) (hi : i + 1 < n) (θ : ℝ) : PlacedGate n :=
  PlacedGate.mk 2 (crzGate θ)
    (pairWireEmb ⟨i + 1, hi⟩ ⟨i, by omega⟩ (fun h ↦ by
      have := congrArg Fin.val h; simp at this))

/-- Action of a single pooling `CRZ` gate on a computational basis state `|x⟩`. -/
theorem poolingCRZGate_eval_ket {n : ℕ} (i : ℕ) (hi : i + 1 < n) (θ : ℝ) (x : Fin n → Bool) :
    (poolingCRZGate i hi θ).eval (ket x) =
      crzPhase (x ⟨i + 1, hi⟩) (x ⟨i, by omega⟩) θ • ket x := by
  apply PiLp.ext
  intro y
  let emb : Fin 2 ↪ Fin n :=
    pairWireEmb ⟨i + 1, hi⟩ ⟨i, by omega⟩ (fun h ↦ by
      have := congrArg Fin.val h; simp at this)
  change (PlacedGate.eval ⟨2, crzGate θ, emb⟩ (ket x)).ofLp y = _
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases hyx : y = x
  · subst hyx
    have hall : ∀ j : Fin n, (¬∃ k : Fin 2, emb k = j) → y j = y j := fun _ _ ↦ rfl
    rw [ite_eq_left hall, ite_eq_left rfl, mul_one]
    simp only [crzGate_apply, crzPhase, emb, Function.comp_apply, pairWireEmb_apply_zero,
      pairWireEmb_apply_one, ite_true]
  · rw [ite_eq_right hyx, mul_zero]
    by_cases hall : ∀ j : Fin n, (¬∃ k : Fin 2, emb k = j) → y j = x j
    · rw [ite_eq_left hall, crzGate_apply]
      have hne_comp : (y ∘ emb) ≠ (x ∘ emb) := by
        intro hcomp
        apply hyx
        ext j
        by_cases hj : ∃ k : Fin 2, emb k = j
        · obtain ⟨k, rfl⟩ := hj
          exact congrFun hcomp k
        · exact hall j hj
      exact ite_eq_right hne_comp
    · exact ite_eq_right hall

/-- Prefix of the first `k` pooling controlled-`R_Z` gates (`k ≤ n - 1`). -/
private noncomputable def quantumPoolingPrefix (n : ℕ) (θ : Fin (n - 1) → ℝ) :
    (k : ℕ) → k ≤ n - 1 → Circuit n
  | 0, _ => []
  | k + 1, hk =>
      quantumPoolingPrefix n θ k (Nat.le_of_succ_le hk) ++
        [poolingCRZGate k (by omega) (θ ⟨k, hk⟩)]

private theorem quantumPoolingPrefix_eval_ket (n : ℕ) (θ : Fin (n - 1) → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n - 1) (x : Fin n → Bool),
      (quantumPoolingPrefix n θ k hk).eval (ket x) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ j.val < k),
          crzPhase (x ⟨j.val + 1, by omega⟩) (x ⟨j.val, by omega⟩) (θ j)) • ket x
  | 0, hk, x => by
    simp [quantumPoolingPrefix]
  | k + 1, hk, x => by
    rw [quantumPoolingPrefix, Circuit.eval_append,
      quantumPoolingPrefix_eval_ket n θ k (Nat.le_of_succ_le hk) x, map_smul, Circuit.eval_cons,
      Circuit.eval_nil, poolingCRZGate_eval_ket, smul_smul]
    have hfilt : Finset.univ.filter (fun j : Fin (n - 1) ↦ j.val < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin (n - 1) ↦ j.val < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨k, hk⟩ : Fin (n - 1)) ∉
        Finset.univ.filter (fun j : Fin (n - 1) ↦ j.val < k) := by
      simp
    rw [hfilt, Finset.prod_insert hnotmem, mul_comm]

/-- The quantum pooling layer (`main.tex:278`): applies parameterized controlled-`R_Z(θ_i)` on
qubit `i` controlled by qubit `i + 1` for `0 ≤ i < n - 1`. -/
noncomputable def quantumPoolingCircuit (n : ℕ) (θ : Fin (n - 1) → ℝ) : Circuit n :=
  quantumPoolingPrefix n θ (n - 1) (le_refl _)

/-- Exact diagonal action of the quantum pooling layer on any computational basis state `|x⟩`:
multiplies `|x⟩` by the product of controlled-`R_Z` phase factors. -/
theorem quantumPoolingCircuit_eval_ket (n : ℕ) (θ : Fin (n - 1) → ℝ) (x : Fin n → Bool) :
    (quantumPoolingCircuit n θ).eval (ket x) =
      (∏ j : Fin (n - 1),
        crzPhase (x ⟨j.val + 1, by omega⟩) (x ⟨j.val, by omega⟩) (θ j)) • ket x := by
  rw [quantumPoolingCircuit, quantumPoolingPrefix_eval_ket]
  have hfilt : Finset.univ.filter (fun j : Fin (n - 1) ↦ j.val < n - 1) = Finset.univ := by
    ext j; simp
  rw [hfilt]

/-- The quantum pooling layer preserves computational-basis measurement probabilities on every
computational basis state `|x⟩`. -/
theorem quantumPoolingCircuit_measureProb_ket (n : ℕ) (θ : Fin (n - 1) → ℝ) (x : Fin n → Bool)
    (S : Finset (Fin n → Bool)) :
    measureProb ((quantumPoolingCircuit n θ).eval (ket x)) S = measureProb (ket x) S := by
  rw [quantumPoolingCircuit_eval_ket, measureProb_smul, norm_prod]
  have hnorm : ∏ j : Fin (n - 1),
      ‖crzPhase (x ⟨j.val + 1, by omega⟩) (x ⟨j.val, by omega⟩) (θ j)‖ = 1 := by
    simp
  rw [hnorm, one_pow, one_mul]

/-- The quantum pooling layer preserves Pauli-`Z_i` expectation on computational basis states. -/
theorem expectationVal_wirePauliZ_quantumPooling_ket (n : ℕ) (i : Fin n) (θ : Fin (n - 1) → ℝ)
    (x : Fin n → Bool) :
    expectationVal (wirePauliZ n i) ((quantumPoolingCircuit n θ).eval (ket x)) =
      expectationVal (wirePauliZ n i) (ket x) := by
  rw [quantumPoolingCircuit_eval_ket, expectationVal_eq_sum, expectationVal_eq_sum]
  set c : ℂ := ∏ j : Fin (n - 1), crzPhase (x ⟨j.val + 1, by omega⟩) (x ⟨j.val, by omega⟩) (θ j)
  have hc_norm : ‖c‖ = 1 := by
    simp only [c, norm_prod, norm_crzPhase, Finset.prod_const_one]
  have hc_mul : star c * c = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
    norm_num
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, star_mul']
  calc
    star c * star ((ket x).ofLp a) * wirePauliZ n i a b * (c * (ket x).ofLp b)
        = (star c * c) * (star ((ket x).ofLp a) * wirePauliZ n i a b * (ket x).ofLp b) := by ring
    _ = star ((ket x).ofLp a) * wirePauliZ n i a b * (ket x).ofLp b := by rw [hc_mul, one_mul]

/-! ### Binary classification metrics and balanced all-negative collapse (`main.tex:323-348`) -/

namespace ConfusionMatrix

/-- Total number of evaluated samples `TP + FP + FN + TN`. -/
def total (cm : ConfusionMatrix) : ℕ :=
  cm.tp + cm.fp + cm.fn + cm.tn

/-- Accuracy percentage `((TP + TN) / Total) * 100` (`main.tex:324`). -/
noncomputable def accuracyPct (cm : ConfusionMatrix) : ℝ :=
  ((cm.tp + cm.tn : ℕ) : ℝ) / (cm.total : ℝ) * 100

/-- Precision `TP / (TP + FP)` (`main.tex:325`). -/
noncomputable def precision (cm : ConfusionMatrix) : ℝ :=
  (cm.tp : ℝ) / ((cm.tp + cm.fp : ℕ) : ℝ)

/-- Recall `TP / (TP + FN)` (`main.tex:326`). -/
noncomputable def recallRate (cm : ConfusionMatrix) : ℝ :=
  (cm.tp : ℝ) / ((cm.tp + cm.fn : ℕ) : ℝ)

/-- F1 score `2 * (precision * recall) / (precision + recall)` (`main.tex:327`). -/
noncomputable def f1Score (cm : ConfusionMatrix) : ℝ :=
  2 * (cm.precision * cm.recallRate) / (cm.precision + cm.recallRate)

/-- True positive rate `TPR = TP / (TP + FN)` (`main.tex:330`). -/
noncomputable def tpr (cm : ConfusionMatrix) : ℝ :=
  (cm.tp : ℝ) / ((cm.tp + cm.fn : ℕ) : ℝ)

/-- False positive rate `FPR = FP / (FP + TN)` (`main.tex:330`). -/
noncomputable def fpr (cm : ConfusionMatrix) : ℝ :=
  (cm.fp : ℝ) / ((cm.fp + cm.tn : ℕ) : ℝ)

/-- True positive rate equals recall (`main.tex:326, 330`). -/
theorem tpr_eq_recallRate (cm : ConfusionMatrix) : cm.tpr = cm.recallRate := by
  rfl

/-- Accuracy percentage is nonnegative. -/
theorem accuracyPct_nonneg (cm : ConfusionMatrix) : 0 ≤ cm.accuracyPct := by
  unfold accuracyPct; positivity

/-- Accuracy percentage is at most `100`. -/
theorem accuracyPct_le_hundred (cm : ConfusionMatrix) : cm.accuracyPct ≤ 100 := by
  unfold accuracyPct total
  by_cases h0 : (cm.tp + cm.fp + cm.fn + cm.tn : ℕ) = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < ((cm.tp + cm.fp + cm.fn + cm.tn : ℕ) : ℝ) := by positivity
    have hle : ((cm.tp + cm.tn : ℕ) : ℝ) ≤ ((cm.tp + cm.fp + cm.fn + cm.tn : ℕ) : ℝ) := by
      exact_mod_cast (show cm.tp + cm.tn ≤ cm.tp + cm.fp + cm.fn + cm.tn by omega)
    have hdiv : ((cm.tp + cm.tn : ℕ) : ℝ) / ((cm.tp + cm.fp + cm.fn + cm.tn : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hpos).mpr hle
    linarith

/-- Precision lies in `[0, 1]`. -/
theorem precision_mem_Icc (cm : ConfusionMatrix) : 0 ≤ cm.precision ∧ cm.precision ≤ 1 := by
  refine ⟨by unfold precision; positivity, ?_⟩
  unfold precision
  by_cases h0 : cm.tp + cm.fp = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < ((cm.tp + cm.fp : ℕ) : ℝ) := by positivity
    exact (div_le_one hpos).mpr (by exact_mod_cast Nat.le_add_right cm.tp cm.fp)

/-- Recall lies in `[0, 1]`. -/
theorem recallRate_mem_Icc (cm : ConfusionMatrix) : 0 ≤ cm.recallRate ∧ cm.recallRate ≤ 1 := by
  refine ⟨by unfold recallRate; positivity, ?_⟩
  unfold recallRate
  by_cases h0 : cm.tp + cm.fn = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < ((cm.tp + cm.fn : ℕ) : ℝ) := by positivity
    exact (div_le_one hpos).mpr (by exact_mod_cast Nat.le_add_right cm.tp cm.fn)

/-- False positive rate lies in `[0, 1]`. -/
theorem fpr_mem_Icc (cm : ConfusionMatrix) : 0 ≤ cm.fpr ∧ cm.fpr ≤ 1 := by
  refine ⟨by unfold fpr; positivity, ?_⟩
  unfold fpr
  by_cases h0 : cm.fp + cm.tn = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < ((cm.fp + cm.tn : ℕ) : ℝ) := by positivity
    exact (div_le_one hpos).mpr (by exact_mod_cast Nat.le_add_right cm.fp cm.tn)

/-- Closed-form F1 identity: `F1 = 2 TP / (2 TP + FP + FN)`. -/
theorem f1Score_eq_two_tp_div (cm : ConfusionMatrix) :
    cm.f1Score = (2 * (cm.tp : ℝ)) / ((2 * cm.tp + cm.fp + cm.fn : ℕ) : ℝ) := by
  by_cases htp : cm.tp = 0
  · simp [f1Score, precision, recallRate, htp]
  · have hpos : 0 < cm.tp := Nat.pos_of_ne_zero htp
    unfold f1Score precision recallRate
    have htp' : (0 : ℝ) < (cm.tp : ℝ) := by exact_mod_cast hpos
    have h1 : (0 : ℝ) < ((cm.tp + cm.fp : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < cm.tp + cm.fp by omega)
    have h2 : (0 : ℝ) < ((cm.tp + cm.fn : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < cm.tp + cm.fn by omega)
    have h3 : (0 : ℝ) < ((2 * cm.tp + cm.fp + cm.fn : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * cm.tp + cm.fp + cm.fn by omega)
    push_cast at h1 h2 h3 ⊢
    field_simp [ne_of_gt htp', ne_of_gt h1, ne_of_gt h2, ne_of_gt h3]
    ring

/-- F1 score lies in `[0, 1]`. -/
theorem f1Score_mem_Icc (cm : ConfusionMatrix) : 0 ≤ cm.f1Score ∧ cm.f1Score ≤ 1 := by
  rw [f1Score_eq_two_tp_div cm]
  refine ⟨by positivity, ?_⟩
  by_cases h0 : 2 * cm.tp + cm.fp + cm.fn = 0
  · simp [h0]
  · have hden : (0 : ℝ) < ((2 * cm.tp + cm.fp + cm.fn : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero h0
    exact (div_le_one hden).mpr (by
      exact_mod_cast (show 2 * cm.tp ≤ 2 * cm.tp + cm.fp + cm.fn by omega))

/-- **Balanced all-negative collapse (`main.tex:346-348`, Table II Class-C)**:
when a binary classifier predicts class `0` for every sample (`TP = FP = 0`) on a balanced
dataset (`FN = TN > 0`), accuracy drops to `50%`, the precision denominator `TP + FP` vanishes,
and recall and F1 both collapse to `0`. -/
theorem all_negative_balanced_collapse (cm : ConfusionMatrix) (htp : cm.tp = 0) (hfp : cm.fp = 0)
    (hbal : cm.fn = cm.tn) (htn : 0 < cm.tn) :
    cm.accuracyPct = 50 ∧ cm.tp + cm.fp = 0 ∧ cm.recallRate = 0 ∧ cm.f1Score = 0 := by
  refine ⟨?_, by omega, ?_, ?_⟩
  · unfold accuracyPct total
    rw [htp, hfp, hbal]
    have htn' : (cm.tn : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt htn)
    push_cast
    field_simp [htn']
    ring
  · simp [recallRate, htp]
  · simp [f1Score, precision, recallRate, htp]

end ConfusionMatrix

/-! ### Unconditional non-degenerate intended-domain joint witness -/

/-- Concrete two-qubit QNN with Pauli-`X` class encoder (`false ↦ |00⟩`, `true ↦ |10⟩`),
controlled-`R_Z(θ)` quantum pooling VQC, and Pauli-`Z` observable on wire `0`. -/
noncomputable def witnessQNN : QNN 2 Bool ℝ where
  encoder b :=
    if b then ⟨wirePauliX 2 0, wirePauliX_mem_unitaryGroup 2 0⟩ else 1
  vqc θ := (quantumPoolingCircuit 2 (fun _ ↦ θ)).matrix
  observable := wirePauliZ 2 0
  observable_isHermitian := wirePauliZ_isHermitian 2 0

/-- Benign `witnessQNN` cleanly separates class `false` (`+1`) from class `true` (`-1`) for every
VQC parameter `θ : ℝ`. -/
theorem witnessQNN_separates_classes (θ : ℝ) :
    witnessQNN.output false θ = 1 ∧ witnessQNN.output true θ = -1 := by
  refine ⟨?_, ?_⟩
  · rw [QNN.output_eq_expectationVal, QNN.state_eq_unitaryEquiv, QNN.encodedState_eq_unitaryEquiv]
    simp only [witnessQNN, Bool.false_eq_true, ite_false, unitaryEquiv_one, groundState_eq_ket]
    change expectationVal (wirePauliZ 2 0)
      ((quantumPoolingCircuit 2 (fun _ ↦ θ)).eval (ket fun _ : Fin 2 ↦ false)) = 1
    rw [expectationVal_wirePauliZ_quantumPooling_ket, expectationVal_wirePauliZ_ket]
    simp
  · rw [QNN.output_eq_expectationVal, QNN.state_eq_unitaryEquiv, QNN.encodedState_eq_unitaryEquiv]
    simp only [witnessQNN, ite_true, groundState_eq_ket]
    have henc : unitaryEquiv ⟨wirePauliX 2 0, wirePauliX_mem_unitaryGroup 2 0⟩
        (ket fun _ : Fin 2 ↦ false) = ket (wireMask (0 : Fin 2)) := by
      apply PiLp.ext
      intro y
      rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply]
      rw [Finset.sum_eq_single (fun _ : Fin 2 ↦ false)]
      · simp only [ket_apply, ite_true, mul_one, wirePauliX_apply]
        have heq : ((fun _ : Fin 2 ↦ false) = y + wireMask 0) ↔ (y = wireMask 0) := by
          constructor
          · intro h
            ext i
            have hi := congrFun h i
            change false = (y i ^^ wireMask 0 i) at hi
            cases hyi : y i <;> cases hmi : wireMask 0 i
            · rfl
            · rw [hyi, hmi] at hi; exact absurd hi (by decide)
            · rw [hyi, hmi] at hi; exact absurd hi (by decide)
            · rfl
          · intro h; subst h; ext i; change false = (wireMask 0 i ^^ wireMask 0 i)
            cases wireMask 0 i <;> rfl
        exact if_congr heq rfl rfl
      · intro z _ hz; simp [ket_apply, hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [henc]
    change expectationVal (wirePauliZ 2 0)
      ((quantumPoolingCircuit 2 (fun _ ↦ θ)).eval (ket (wireMask (0 : Fin 2)))) = -1
    rw [expectationVal_wirePauliZ_quantumPooling_ket, expectationVal_wirePauliZ_ket]
    simp

/-- Concrete depth-3 Fig. 3(b) Class-A Trojan unitary on two qubits for the joint witness. -/
noncomputable def witnessClassAUnitary : unitaryGroup (Fin 2 → Bool) ℂ :=
  (classACircuit [classAFigure3bCircuit (n := 2) (by omega)
    [(0.3, 0.5, 0.7), (0.2, 0.4, 0.6), (0.1, 0.8, 0.9)]]).matrix

/-- **Unconditional non-degenerate joint non-vacuity witness**:
simultaneously instantiates the QNN (`witnessQNN` on `2` qubits), the Fig. 3(b) Class-A attack
circuit, the IonQ Aria-1 depolarizing Kraus channel (`r_{2q} = 13.3 × 10⁻³`), the Class-B
ancilla-controlled trigger, the Class-C Hadamard implant, and the 200-sample balanced validation
confusion matrix. -/
theorem qupt_joint_nonvacuity_witness (θ : ℝ) :
    (witnessQNN.output false θ = 1 ∧ witnessQNN.output true θ = -1) ∧
    witnessQNN.outputWithTrojan witnessClassAUnitary false θ = witnessQNN.output false θ ∧
    IsDensityMatrix
      (noisyClassA 2 (133 / 10000) [witnessQNN.vqc θ] (pureState (witnessQNN.state false θ))) ∧
    ‖densityExpectation (wirePauliZ 2 0)
        (noisyClassA 2 (133 / 10000) [witnessQNN.vqc θ]
          (pureState (witnessQNN.state false θ)))‖ <
      ‖densityExpectation (wirePauliZ 2 0) (pureState (witnessQNN.state false θ))‖ ∧
    expectationVal ((1 : Matrix Bool Bool ℂ) ⊗ₖ wirePauliZ 2 0)
        (unitaryEquiv (classCControlled 2) (prodState (ket false) (groundState 2))) = 1 ∧
    expectationVal ((1 : Matrix Bool Bool ℂ) ⊗ₖ wirePauliZ 2 0)
        (unitaryEquiv (classCControlled 2 * ancillaTriggerOp 2)
          (prodState (ket false) (groundState 2))) = 0 ∧
    ((⟨0, 0, 100, 100⟩ : ConfusionMatrix).accuracyPct = 50 ∧
      (⟨0, 0, 100, 100⟩ : ConfusionMatrix).tp + (⟨0, 0, 100, 100⟩ : ConfusionMatrix).fp = 0 ∧
      (⟨0, 0, 100, 100⟩ : ConfusionMatrix).recallRate = 0 ∧
      (⟨0, 0, 100, 100⟩ : ConfusionMatrix).f1Score = 0) := by
  have hsep := witnessQNN_separates_classes θ
  have hρ0 : IsDensityMatrix (pureState (witnessQNN.state false θ)) :=
    isDensityMatrix_pureState (witnessQNN.norm_state false θ)
  have hexp0 : densityExpectation (wirePauliZ 2 0) (pureState (witnessQNN.state false θ)) = 1 := by
    rw [densityExpectation_pureState]
    have h1 := hsep.1
    rw [QNN.output_eq_expectationVal] at h1
    exact h1
  refine ⟨hsep, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact qnn_output_classACircuit_noiseless witnessQNN _ false θ
  · exact isDensityMatrix_noisyClassA 2 (by norm_num) (by norm_num) _ hρ0
  · exact norm_densityExpectation_noisyClassA_lt 2 (by norm_num) (by norm_num)
      (by simp) (trace_wirePauliZ 2 0) (by rw [hexp0]; exact one_ne_zero)
  · rw [classC_benign_stealth, groundState_eq_ket, expectationVal_wirePauliZ_ket]
    simp
  · rw [classC_triggered_eval, expectationVal_one_kronecker_prodState_ket, groundState_eq_ket,
      expectationVal_wirePauliZ_hadamard_ket]
  · exact ConfusionMatrix.all_negative_balanced_collapse ⟨0, 0, 100, 100⟩ rfl rfl rfl (by decide)

end Papers.arxiv_2507_08202
