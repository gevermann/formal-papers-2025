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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Baseline: Logistic Regression (`arXiv:2509.07924`, §3.3 Eq. (1))

Formalizes the classical logistic regression probability model from Section 3.3, Equation (1)
(`main.tex:155–157`) of Le et al., *A Non-Monotonic Relationship: An Empirical Analysis of Hybrid
Quantum Classifiers for Unseen Ransomware Detection* (`arXiv:2509.07924`):
$$p(y = 1 \mid \vec{x}) = \frac{1}{1 + e^{-\vec{w}^T \vec{x} - b}}.$$

Built directly on Mathlib's `Real.sigmoid` and `dotProduct` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_07924

/-- The linear discriminant score `wᵀ x + b` for weight vector `w`, feature vector `x`, and
bias `b` (`main.tex:155–158`). -/
def linearScore {D : ℕ} (w x : Fin D → ℝ) (b : ℝ) : ℝ :=
  dotProduct w x + b

/-- The logistic regression probability `p(y = 1 | x) = 1 / (1 + exp(-wᵀ x - b))` from
Section 3.3, Equation (1) (`main.tex:155–157`), expressed via Mathlib's `Real.sigmoid`. -/
noncomputable def logisticProb {D : ℕ} (w x : Fin D → ℝ) (b : ℝ) : ℝ :=
  Real.sigmoid (linearScore w x b)

/-- Equation (1) (`main.tex:155–157`): `logisticProb w x b` equals
`1 / (1 + exp (-wᵀ x - b))`. -/
theorem logisticProb_eq_inv {D : ℕ} (w x : Fin D → ℝ) (b : ℝ) :
    logisticProb w x b = 1 / (1 + Real.exp (-dotProduct w x - b)) := by
  rw [logisticProb, linearScore, Real.sigmoid_def, one_div]
  rw [show -(dotProduct w x + b) = -dotProduct w x - b by ring]

/-- The logistic probability is strictly positive for all weights, features, and biases. -/
theorem logisticProb_pos {D : ℕ} (w x : Fin D → ℝ) (b : ℝ) :
    0 < logisticProb w x b :=
  Real.sigmoid_pos _

/-- The logistic probability is strictly less than `1` for all weights, features, and biases. -/
theorem logisticProb_lt_one {D : ℕ} (w x : Fin D → ℝ) (b : ℝ) :
    logisticProb w x b < 1 :=
  Real.sigmoid_lt_one _

/-- The logistic probability always lies in the open unit interval `(0, 1)`. -/
theorem logisticProb_mem_Ioo {D : ℕ} (w x : Fin D → ℝ) (b : ℝ) :
    logisticProb w x b ∈ Set.Ioo 0 1 :=
  ⟨logisticProb_pos w x b, logisticProb_lt_one w x b⟩

/-- Complementary class probability: `1 - p(y = 1 | x) = p(y = 1 | x)` under negated parameters
`(-w, -b)`. -/
theorem one_sub_logisticProb {D : ℕ} (w x : Fin D → ℝ) (b : ℝ) :
    1 - logisticProb w x b = logisticProb (-w) x (-b) := by
  rw [logisticProb, logisticProb, linearScore, linearScore, ← Real.sigmoid_neg]
  congr 1
  simp only [neg_dotProduct]
  ring

/-- Log-odds identity: `log (p / (1 - p)) = wᵀ x + b`. -/
theorem log_odds_logisticProb {D : ℕ} (w x : Fin D → ℝ) (b : ℝ) :
    Real.log (logisticProb w x b / (1 - logisticProb w x b)) = linearScore w x b := by
  have hp : 0 < logisticProb w x b := logisticProb_pos w x b
  have h1p : 0 < 1 - logisticProb w x b := sub_pos.mpr (logisticProb_lt_one w x b)
  have hratio : logisticProb w x b / (1 - logisticProb w x b) =
      Real.exp (linearScore w x b) := by
    have hmul : logisticProb w x b * Real.exp (-linearScore w x b) = 1 - logisticProb w x b := by
      rw [logisticProb, Real.sigmoid_mul_rexp_neg, Real.sigmoid_neg]
    rw [div_eq_iff (ne_of_gt h1p), ← hmul, mul_comm (logisticProb w x b), ← mul_assoc,
      ← Real.exp_add]
    simp
  rw [hratio, Real.log_exp]

/-- Half-space decision boundary: `p(y = 1 | x) ≥ 1/2` if and only if `wᵀ x + b ≥ 0`. -/
theorem half_le_logisticProb_iff {D : ℕ} (w x : Fin D → ℝ) (b : ℝ) :
    (1 / 2 : ℝ) ≤ logisticProb w x b ↔ 0 ≤ linearScore w x b := by
  rw [logisticProb, show (1 / 2 : ℝ) = Real.sigmoid 0 by rw [Real.sigmoid_zero]; norm_num,
    Real.sigmoid_le_iff]

/-- Strict monotonicity of the predicted ransomware probability in the linear score. -/
theorem logisticProb_lt_iff {D : ℕ} (w x₁ x₂ : Fin D → ℝ) (b : ℝ) :
    logisticProb w x₁ b < logisticProb w x₂ b ↔ linearScore w x₁ b < linearScore w x₂ b :=
  Real.sigmoid_lt_iff

/-- Derivative of the logistic regression probability with respect to the bias `b`:
`d/db p(y = 1 | x) = p(y = 1 | x) * (1 - p(y = 1 | x))`. -/
theorem hasDerivAt_logisticProb_bias {D : ℕ} (w x : Fin D → ℝ) (b : ℝ) :
    HasDerivAt (fun b' ↦ logisticProb w x b')
      (logisticProb w x b * (1 - logisticProb w x b)) b := by
  have hlin : HasDerivAt (fun b' ↦ linearScore w x b') 1 b := by
    simpa [linearScore] using (hasDerivAt_id b).const_add (dotProduct w x)
  have hcomp := (Real.hasDerivAt_sigmoid (linearScore w x b)).comp b hlin
  simpa [logisticProb, Function.comp_def, mul_one] using hcomp

/-- Negative log-likelihood (binary cross-entropy) loss for a single sample `(x, y)` under the
logistic regression model of Equation (1). -/
noncomputable def logisticLoss {D : ℕ} (w x : Fin D → ℝ) (b : ℝ) (y : Bool) : ℝ :=
  if y then -Real.log (logisticProb w x b) else -Real.log (1 - logisticProb w x b)

/-- The single-sample logistic cross-entropy loss is strictly positive. -/
theorem logisticLoss_pos {D : ℕ} (w x : Fin D → ℝ) (b : ℝ) (y : Bool) :
    0 < logisticLoss w x b y := by
  cases y with
  | true =>
    simp only [logisticLoss, ite_true, neg_pos]
    exact Real.log_neg (logisticProb_pos w x b) (logisticProb_lt_one w x b)
  | false =>
    simp only [logisticLoss, Bool.false_eq_true, ite_false, neg_pos]
    exact Real.log_neg (sub_pos.mpr (logisticProb_lt_one w x b))
      (sub_lt_self 1 (logisticProb_pos w x b))

/-- Non-degenerate intended-domain witness in dimension `D = 3` verifying positive/negative
half-space separation and strict probability bounds for `logisticProb`. -/
theorem logisticProb_nonvacuous_witness :
    let w : Fin 3 → ℝ := ![1, -2, 1]
    let xPos : Fin 3 → ℝ := ![2, 0, 1]
    let xNeg : Fin 3 → ℝ := ![0, 2, 0]
    logisticProb w xNeg 0 < 1 / 2 ∧ (1 / 2 : ℝ) < logisticProb w xPos 0 ∧
      logisticProb w xPos 0 ∈ Set.Ioo 0 1 := by
  intro w xPos xNeg
  have hneg : linearScore w xNeg 0 < 0 := by
    simp only [linearScore, dotProduct, Fin.sum_univ_three, w, xNeg, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hpos : 0 < linearScore w xPos 0 := by
    simp only [linearScore, dotProduct, Fin.sum_univ_three, w, xPos, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  refine ⟨?_, ?_, logisticProb_mem_Ioo w xPos 0⟩
  · rw [logisticProb, show (1 / 2 : ℝ) = Real.sigmoid 0 by rw [Real.sigmoid_zero]; norm_num,
      Real.sigmoid_lt_iff]
    exact hneg
  · rw [logisticProb, show (1 / 2 : ℝ) = Real.sigmoid 0 by rw [Real.sigmoid_zero]; norm_num,
      Real.sigmoid_lt_iff]
    exact hpos

end Papers.arxiv_2509_07924

end
