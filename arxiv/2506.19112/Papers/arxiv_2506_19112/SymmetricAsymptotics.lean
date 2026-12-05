module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rom Levy, Ari Dantus, Zitao Yu, Yizhar Or,
   "Analysis and experiments of the dissipative Twistcar: direction reversal and asymptotic
   approximations", arXiv:2506.19112 (v3), https://arxiv.org/abs/2506.19112. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19112.Defs
public import Papers.arxiv_2506_19112.Nondim
public import Papers.arxiv_2506_19112.DirectionReversal
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section IV-A and Appendix A: Symmetric Perturbation Analysis and Orientation Angle

Formalizes Section IV-A (Eqs. (28)–(33)) and Appendix A (`tab2`) of Levy, Dantus, Yu, and Or
(`arXiv:2506.19112v3`) for `φ(t) = ε cos(ω t)`:
1. Appendix A coefficients `delta1`–`delta4`, `symOdeA1`–`symOdeA4`, `symVelB2`–`symVelB4`.
2. `O(1)`, `O(ε)`, `O(ε²)` expansions of `forwardAccNondim` and `v₀ ≡ v₁ ≡ 0`.
3. Appendix A coefficient `a₃` correction: `symOdeA3Printed ≠ symOdeA3Exact`, counterexample,
   and printed ODE refutation.
4. Second-order speed `v₂(t)`, uniqueness, transient decay, and period average `b₁`.
5. Symmetric angular velocity `angVelNondim` and orientation angle `symThetaApprox`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2506_19112

open Real Asymptotics Filter
open scoped Topology

public section
noncomputable section

/-! ## 1. Appendix A Auxiliary Denominators and Coefficients -/

/-- Auxiliary denominator `Δ₁ = [6 (α + 1)²]⁻¹` (Appendix A). -/
def delta1 (np : NondimParams) : ℝ := (6 * (np.α + 1) ^ 2)⁻¹
/-- Definitional equation for `delta1`. -/
theorem delta1_def (np : NondimParams) :
    delta1 np = (6 * (np.α + 1) ^ 2)⁻¹ := by unfold delta1; rfl
/-- Positivity of `delta1` whenever `-1 < α`. -/
theorem delta1_pos (np : NondimParams) (hα : -1 < np.α) : 0 < delta1 np := by
  rw [delta1_def]; exact inv_pos.mpr (mul_pos (by norm_num) (sq_pos_of_pos (by linarith)))
/-- Non-vanishing of `delta1` whenever `α + 1 ≠ 0`. -/
theorem delta1_ne_zero (np : NondimParams) (hα : np.α + 1 ≠ 0) : delta1 np ≠ 0 := by
  rw [delta1_def]; exact inv_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hα))

/-- Auxiliary denominator `Δ₂ = (4 (κ + 1)² ω² + 9)⁻¹` (Appendix A). -/
def delta2 (np : NondimParams) (ω : ℝ) : ℝ := (4 * (np.κ + 1) ^ 2 * ω ^ 2 + 9)⁻¹
/-- Definitional equation for `delta2`. -/
theorem delta2_def (np : NondimParams) (ω : ℝ) :
    delta2 np ω = (4 * (np.κ + 1) ^ 2 * ω ^ 2 + 9)⁻¹ := by unfold delta2; rfl
/-- Unconditional positivity of `delta2`. -/
theorem delta2_pos (np : NondimParams) (ω : ℝ) : 0 < delta2 np ω := by rw [delta2_def]; positivity
/-- Unconditional non-vanishing of `delta2`. -/
theorem delta2_ne_zero (np : NondimParams) (ω : ℝ) : delta2 np ω ≠ 0 := ne_of_gt (delta2_pos np ω)

/-- Auxiliary denominator `Δ₃ = ((κ + 1)² ω² + 9)⁻¹` (Appendix A). -/
def delta3 (np : NondimParams) (ω : ℝ) : ℝ := ((np.κ + 1) ^ 2 * ω ^ 2 + 9)⁻¹
/-- Definitional equation for `delta3`. -/
theorem delta3_def (np : NondimParams) (ω : ℝ) :
    delta3 np ω = ((np.κ + 1) ^ 2 * ω ^ 2 + 9)⁻¹ := by unfold delta3; rfl
/-- Unconditional positivity of `delta3`. -/
theorem delta3_pos (np : NondimParams) (ω : ℝ) : 0 < delta3 np ω := by rw [delta3_def]; positivity
/-- Unconditional non-vanishing of `delta3`. -/
theorem delta3_ne_zero (np : NondimParams) (ω : ℝ) : delta3 np ω ≠ 0 := ne_of_gt (delta3_pos np ω)

/-- Auxiliary denominator `Δ₄ = [6 (α + 1)³]⁻¹` (Appendix A). -/
def delta4 (np : NondimParams) : ℝ := (6 * (np.α + 1) ^ 3)⁻¹
/-- Definitional equation for `delta4`. -/
theorem delta4_def (np : NondimParams) :
    delta4 np = (6 * (np.α + 1) ^ 3)⁻¹ := by unfold delta4; rfl
/-- Positivity of `delta4` whenever `-1 < α`. -/
theorem delta4_pos (np : NondimParams) (hα : -1 < np.α) : 0 < delta4 np := by
  rw [delta4_def]; exact inv_pos.mpr (mul_pos (by norm_num) (pow_pos (by linarith) 3))
/-- Non-vanishing of `delta4` whenever `α + 1 ≠ 0`. -/
theorem delta4_ne_zero (np : NondimParams) (hα : np.α + 1 ≠ 0) : delta4 np ≠ 0 := by
  rw [delta4_def]; exact inv_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hα))

/-- Linear damping coefficient `a₂ = -3 / (κ + 1)` in Eq. (29) (Appendix A). -/
def symOdeA2 (np : NondimParams) : ℝ := -3 / (np.κ + 1)
/-- Definitional equation for `symOdeA2`. -/
theorem symOdeA2_def (np : NondimParams) :
    symOdeA2 np = -3 / (np.κ + 1) := by unfold symOdeA2; rfl
/-- Negative sign of `a₂` whenever `-1 < κ` (in particular `0 ≤ κ`). -/
theorem symOdeA2_neg (np : NondimParams) (hκ : -1 < np.κ) : symOdeA2 np < 0 := by
  rw [symOdeA2_def]; exact div_neg_of_neg_of_pos (by norm_num) (by linarith)

/-- Constant forcing coefficient `a₁` in Eq. (29) (Appendix A). -/
def symOdeA1 (np : NondimParams) (ω : ℝ) : ℝ :=
  -np.α * ω ^ 2 * (np.α * np.β₁ - np.β₁ ^ 2 + np.κ * (np.α + np.β₂ - 1) - np.η₁ +
    np.α * np.κ * (np.η₂ + np.β₂ * (np.β₂ - 2))) * delta1 np * symOdeA2 np
/-- Definitional equation for `symOdeA1`. -/
theorem symOdeA1_def (np : NondimParams) (ω : ℝ) :
    symOdeA1 np ω = -np.α * ω ^ 2 * (np.α * np.β₁ - np.β₁ ^ 2 + np.κ * (np.α + np.β₂ - 1) -
      np.η₁ + np.α * np.κ * (np.η₂ + np.β₂ * (np.β₂ - 2))) * delta1 np * symOdeA2 np := by
  unfold symOdeA1; rfl

/-- Exact algebraic relation `a₁ = -b₁ a₂` linking `symOdeA1` and `steadyMeanSpeedCoeff`. -/
theorem symOdeA1_eq_neg_mul (np : NondimParams) (ω : ℝ) :
    symOdeA1 np ω = -steadyMeanSpeedCoeff np ω * symOdeA2 np := by
  rw [symOdeA1_def, steadyMeanSpeedCoeff_def, delta1_def]; ring

/-- Printed `sin(2 ω t)` forcing coefficient `a₃` in Appendix A (`tab2`)
(Appendix A coefficient `a₃` note). -/
def symOdeA3Printed (np : NondimParams) (ω : ℝ) : ℝ :=
  np.α * ω * (np.σ ^ 2 + 2 * np.α + 2) * delta1 np * symOdeA2 np / 2
/-- Definitional equation for `symOdeA3Printed`. -/
theorem symOdeA3Printed_def (np : NondimParams) (ω : ℝ) : symOdeA3Printed np ω =
    np.α * ω * (np.σ ^ 2 + 2 * np.α + 2) * delta1 np * symOdeA2 np / 2 := by
  unfold symOdeA3Printed; rfl

/-- Exact `sin(2 ω t)` forcing coefficient `a₃ = α ω (2 σ² + α + 1) Δ₁ a₂` in Eq. (29)
(Appendix A coefficient `a₃` correction). -/
def symOdeA3Exact (np : NondimParams) (ω : ℝ) : ℝ :=
  np.α * ω * (2 * np.σ ^ 2 + np.α + 1) * delta1 np * symOdeA2 np
/-- Definitional equation for `symOdeA3Exact`. -/
theorem symOdeA3Exact_def (np : NondimParams) (ω : ℝ) : symOdeA3Exact np ω =
    np.α * ω * (2 * np.σ ^ 2 + np.α + 1) * delta1 np * symOdeA2 np := by
  unfold symOdeA3Exact; rfl

/-- Cosine forcing coefficient `a₄` in Eq. (29) (Appendix A). -/
def symOdeA4 (np : NondimParams) (ω : ℝ) : ℝ :=
  np.α * ω ^ 2 * (np.α * np.β₁ + np.β₁ ^ 2 + np.κ * (np.α + np.β₂ + 1) + np.η₁ -
    np.α * np.κ * (np.η₂ + np.β₂ * (np.β₂ - 2))) * delta1 np * symOdeA2 np
/-- Definitional equation for `symOdeA4`. -/
theorem symOdeA4_def (np : NondimParams) (ω : ℝ) :
    symOdeA4 np ω = np.α * ω ^ 2 * (np.α * np.β₁ + np.β₁ ^ 2 + np.κ * (np.α + np.β₂ + 1) +
      np.η₁ - np.α * np.κ * (np.η₂ + np.β₂ * (np.β₂ - 2))) * delta1 np * symOdeA2 np := by
  unfold symOdeA4; rfl

/-- Transient exponential coefficient `b₂` in the closed-form solution Eq. (30) (Appendix A). -/
def symVelB2 (np : NondimParams) (ω : ℝ) : ℝ :=
  -2 * np.α * ω ^ 2 * (2 * np.α * np.β₁ * (np.κ + 1) ^ 2 * ω ^ 2 + np.α * np.β₂ ^ 2 * np.κ *
    (2 * (np.κ + 1) ^ 2 * ω ^ 2 + 9) + (2 * (np.κ + 1) ^ 2 * ω ^ 2 + 9) * (np.α * np.η₂ * np.κ -
    np.η₁) + 2 * np.β₂ * np.κ * (-(2 * np.α - 1) * (np.κ + 1) ^ 2 * ω ^ 2 - 9 * np.α) +
    3 * (np.α * np.κ + np.α + 2 * (np.κ + 1) * np.σ ^ 2 - 2 * np.κ + 1) + 2 * (np.α - 1) *
    np.κ * (np.κ + 1) ^ 2 * ω ^ 2 - np.β₁ ^ 2 * (2 * (np.κ + 1) ^ 2 * ω ^ 2 + 9)) *
    delta1 np * delta2 np ω
/-- Definitional equation for `symVelB2`. -/
theorem symVelB2_def (np : NondimParams) (ω : ℝ) :
    symVelB2 np ω = -2 * np.α * ω ^ 2 * (2 * np.α * np.β₁ * (np.κ + 1) ^ 2 * ω ^ 2 + np.α *
      np.β₂ ^ 2 * np.κ * (2 * (np.κ + 1) ^ 2 * ω ^ 2 + 9) + (2 * (np.κ + 1) ^ 2 * ω ^ 2 + 9) *
      (np.α * np.η₂ * np.κ - np.η₁) + 2 * np.β₂ * np.κ * (-(2 * np.α - 1) * (np.κ + 1) ^ 2 *
      ω ^ 2 - 9 * np.α) + 3 * (np.α * np.κ + np.α + 2 * (np.κ + 1) * np.σ ^ 2 - 2 * np.κ + 1) +
      2 * (np.α - 1) * np.κ * (np.κ + 1) ^ 2 * ω ^ 2 -
      np.β₁ ^ 2 * (2 * (np.κ + 1) ^ 2 * ω ^ 2 + 9)) * delta1 np * delta2 np ω := by
  unfold symVelB2; rfl

/-- Steady-state `sin(2 ω t)` amplitude `b₃` in Eq. (30) (Appendix A). -/
def symVelB3 (np : NondimParams) (ω : ℝ) : ℝ :=
  3 * np.α * ω * (2 * (np.κ + 1) * ω ^ 2 * (np.β₂ * np.κ * (np.α * np.β₂ - 2 * np.α - 1) -
    np.α * np.β₁ + np.α * np.η₂ * np.κ - np.β₁ ^ 2 - np.η₁) - 2 * (np.α + 1) * np.κ * (np.κ + 1) *
    ω ^ 2 - 3 * (np.α + 2 * np.σ ^ 2 + 1)) * delta1 np * delta2 np ω
/-- Definitional equation for `symVelB3`. -/
theorem symVelB3_def (np : NondimParams) (ω : ℝ) :
    symVelB3 np ω = 3 * np.α * ω * (2 * (np.κ + 1) * ω ^ 2 * (np.β₂ * np.κ *
      (np.α * np.β₂ - 2 * np.α - 1) - np.α * np.β₁ + np.α * np.η₂ * np.κ - np.β₁ ^ 2 - np.η₁) -
      2 * (np.α + 1) * np.κ * (np.κ + 1) * ω ^ 2 - 3 * (np.α + 2 * np.σ ^ 2 + 1)) *
      delta1 np * delta2 np ω := by unfold symVelB3; rfl

/-- Steady-state `cos(2 ω t)` amplitude `b₄` in Eq. (30) (Appendix A). -/
def symVelB4 (np : NondimParams) (ω : ℝ) : ℝ :=
  3 * np.α * ω ^ 2 * (3 * np.κ * (np.β₂ * (np.α * np.β₂ - 2 * np.α - 1) + np.α * np.η₂) -
    3 * np.α * np.β₁ - (np.α + 1) * (np.κ - 2) - 3 * np.β₁ ^ 2 - 3 * np.η₁ +
    4 * (np.κ + 1) * np.σ ^ 2) * delta1 np * delta2 np ω
/-- Definitional equation for `symVelB4`. -/
theorem symVelB4_def (np : NondimParams) (ω : ℝ) :
    symVelB4 np ω = 3 * np.α * ω ^ 2 * (3 * np.κ * (np.β₂ * (np.α * np.β₂ - 2 * np.α - 1) +
      np.α * np.η₂) - 3 * np.α * np.β₁ - (np.α + 1) * (np.κ - 2) - 3 * np.β₁ ^ 2 - 3 * np.η₁ +
      4 * (np.κ + 1) * np.σ ^ 2) * delta1 np * delta2 np ω := by unfold symVelB4; rfl

/-- Appendix A coefficient `a₃` difference identity:
`a₃_printed - a₃_exact = 3 α σ² ω / (4 (α + 1)² (κ + 1))`. -/
theorem symOdeA3Printed_sub_exact (np : NondimParams) (ω : ℝ) :
    symOdeA3Printed np ω - symOdeA3Exact np ω =
      3 * np.α * np.σ ^ 2 * ω / (4 * (np.α + 1) ^ 2 * (np.κ + 1)) := by
  rw [symOdeA3Printed_def, symOdeA3Exact_def, delta1_def, symOdeA2_def]
  by_cases hα : np.α + 1 = 0
  · simp [hα]
  · by_cases hκ : np.κ + 1 = 0 <;> [simp [hκ]; (field_simp [hα, hκ]; ring)]

/-- Appendix A coefficient `a₃` discrepancy: whenever `α ≠ 0`, `σ ≠ 0`, `ω ≠ 0`, `0 ≤ κ`, and
`-1 < α`, `symOdeA3Printed` differs strictly from `symOdeA3Exact`. -/
theorem symOdeA3Printed_ne_exact (np : NondimParams) (ω : ℝ)
    (hα0 : np.α ≠ 0) (hσ : np.σ ≠ 0) (hω : ω ≠ 0) (hκ : 0 ≤ np.κ) (hα1 : -1 < np.α) :
    symOdeA3Printed np ω ≠ symOdeA3Exact np ω := by
  rw [← sub_ne_zero, symOdeA3Printed_sub_exact]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hα0)
    (pow_ne_zero 2 hσ)) hω) (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 (by linarith))) (by linarith))

/-- Concrete counterexample for Appendix A coefficient `a₃`: at `α = 1, σ = 1, κ = 1, ω = 1`,
`a₃_printed = -5 / 32` whereas `a₃_exact = -1 / 4`. -/
theorem symOdeA3_counterexample (np : NondimParams)
    (hα : np.α = 1) (hσ : np.σ = 1) (hκ : np.κ = 1) :
    symOdeA3Printed np 1 = -5 / 32 ∧ symOdeA3Exact np 1 = -1 / 4 := by
  rw [symOdeA3Printed_def, symOdeA3Exact_def, delta1_def, symOdeA2_def, hα, hσ, hκ]; norm_num

/-! ## 2. Perturbation Expansion of `forwardAccNondim` (Eqs. (27)–(29)) -/

private lemma o_le {f : ℝ → ℝ} {m n : ℕ} (h : m ≤ n) (hf : f =O[𝓝 0] (fun ε => ε ^ n)) :
    f =O[𝓝 0] (fun ε => ε ^ m) :=
  hf.trans (by rcases h.eq_or_lt with rfl | hlt; exacts [isBigO_refl _ _,
    (isLittleO_pow_pow hlt).isBigO])
private lemma o_c0 (C : ℝ) : (fun _ : ℝ => C) =O[𝓝 0] (fun ε : ℝ => ε ^ 0) := by
  simpa using isBigO_const_one ℝ C (𝓝 0)
private lemma o_lin (C : ℝ) : (fun ε : ℝ => ε * C) =O[𝓝 0] (fun ε : ℝ => ε ^ 1) := by
  simpa [mul_comm, pow_one] using (isBigO_refl _ _).const_mul_left C
private lemma o_neg2 (a b : ℝ) : (fun ε : ℝ => -ε * a * b) =O[𝓝 0] (fun ε : ℝ => ε ^ 1) :=
  (o_lin (-a * b)).congr (fun ε => by ring) (fun _ => rfl)
private lemma o_sq2 (C : ℝ) : (fun ε : ℝ => ε ^ 2 * C) =O[𝓝 0] (fun ε : ℝ => ε ^ 2) := by
  simpa [mul_comm] using (isBigO_refl _ _).const_mul_left C
private lemma o_mul {f g : ℝ → ℝ} {m n : ℕ} (hf : f =O[𝓝 0] (fun ε => ε ^ m))
    (hg : g =O[𝓝 0] (fun ε => ε ^ n)) : (fun ε => f ε * g ε) =O[𝓝 0] (fun ε => ε ^ (m + n)) :=
  (hf.mul hg).congr (fun _ => rfl) (fun ε => (pow_add ε m n).symm)
private lemma o_sq {f : ℝ → ℝ} {m : ℕ} (hf : f =O[𝓝 0] (fun ε => ε ^ m)) :
    (fun ε => f ε ^ 2) =O[𝓝 0] (fun ε => ε ^ (2 * m)) :=
  (hf.pow 2).congr (fun _ => rfl) (fun ε => by rw [← pow_mul, mul_comm])
private lemma o_sin3 (a : ℝ) :
    (fun ε : ℝ => sin (ε * a) - ε * a) =O[𝓝 0] (fun ε : ℝ => ε ^ 3) := by
  refine IsBigO.of_bound (|a| ^ 3 / 6) (Eventually.of_forall fun ε => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
  refine (Real.abs_sub_sin_le (ε * a)).trans_eq ?_; rw [abs_mul, mul_pow, abs_pow]; ring
private lemma o_sin (a : ℝ) : (fun ε : ℝ => sin (ε * a)) =O[𝓝 0] (fun ε : ℝ => ε ^ 1) := by
  simpa using (o_le (m := 1) (n := 3) (by decide) (o_sin3 a)).add (o_lin a)
private lemma o_cos2 (a : ℝ) : (fun ε : ℝ => cos (ε * a) - 1) =O[𝓝 0] (fun ε : ℝ => ε ^ 2) := by
  refine IsBigO.of_bound (a ^ 2 / 2) (Eventually.of_forall fun ε => ?_)
  have hl := Real.one_sub_sq_div_two_le_cos (x := ε * a); have hh := Real.cos_le_one (ε * a)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs, abs_le]
  have hsq : (ε * a) ^ 2 / 2 = a ^ 2 / 2 * ε ^ 2 := by ring
  have hnn : 0 ≤ a ^ 2 / 2 * ε ^ 2 := by positivity
  exact ⟨by linarith, by linarith⟩
private lemma o_cos (a : ℝ) : (fun ε : ℝ => cos (ε * a)) =O[𝓝 0] (fun ε : ℝ => ε ^ 0) :=
  IsBigO.of_bound 1 (Eventually.of_forall fun ε => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, pow_zero, abs_one, one_mul, abs_le]
    exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
private lemma tendsto_sub_nhds {f : ℝ → ℝ} {A : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hf : (fun ε => f ε - A) =O[𝓝 0] (fun ε => ε ^ k)) : Tendsto f (𝓝 0) (𝓝 A) := by
  have h0 : Tendsto (fun ε : ℝ => ε ^ k) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow (by omega : k ≠ 0)] using
      (continuous_pow k : Continuous fun ε : ℝ => ε ^ k).tendsto 0
  simpa [sub_add_cancel] using (hf.trans_tendsto h0).add (tendsto_const_nhds (x := A))
private lemma o_sub0 {f : ℝ → ℝ} {A : ℝ} {k : ℕ}
    (hf : (fun ε => f ε - A) =O[𝓝 0] (fun ε => ε ^ k)) : f =O[𝓝 0] (fun ε => ε ^ 0) :=
  ((o_le (Nat.zero_le k) hf).add (o_c0 A)).congr (fun ε => sub_add_cancel (f ε) A) (fun _ => rfl)
private lemma o_inv0 {f : ℝ → ℝ} {A : ℝ} {k : ℕ} (hk : 1 ≤ k) (hA : A ≠ 0)
    (hf : (fun ε => f ε - A) =O[𝓝 0] (fun ε => ε ^ k)) :
    (fun ε => (f ε)⁻¹) =O[𝓝 0] (fun ε : ℝ => ε ^ 0) := by
  simpa using ((tendsto_sub_nhds hk hf).inv₀ hA).isBigO_one ℝ
private lemma o_inv {f : ℝ → ℝ} {A : ℝ} {k : ℕ} (hk : 1 ≤ k) (hA : A ≠ 0)
    (hf : (fun ε => f ε - A) =O[𝓝 0] (fun ε => ε ^ k)) :
    (fun ε => (f ε)⁻¹ - A⁻¹) =O[𝓝 0] (fun ε => ε ^ k) := by
  have hne : ∀ᶠ ε in 𝓝 0, f ε ≠ 0 := (tendsto_sub_nhds hk hf).eventually_ne hA
  have hinvA : (fun ε => (f ε)⁻¹ * A⁻¹) =O[𝓝 0] (fun ε => ε ^ 0) := by
    simpa [mul_comm] using (o_inv0 hk hA hf).const_mul_left A⁻¹
  refine (by simpa [add_zero] using o_mul hf.neg_left hinvA :
      (fun ε => -(f ε - A) * ((f ε)⁻¹ * A⁻¹)) =O[𝓝 0] (fun ε => ε ^ k)).congr'
    (hne.mono fun ε hε => by field_simp [hε, hA]; ring) EventuallyEq.rfl
private lemma o_smul {f g : ℝ → ℝ} {C₁ C₂ : ℝ} {k : ℕ}
    (hf : (fun ε => f ε - C₁) =O[𝓝 0] (fun ε => ε ^ k))
    (hg : (fun ε => g ε - C₂) =O[𝓝 0] (fun ε => ε ^ k)) :
    (fun ε => f ε * g ε - C₁ * C₂) =O[𝓝 0] (fun ε => ε ^ k) :=
  (((o_le (Nat.le_add_right k k) (o_mul hf hg)).add (hf.const_mul_left C₂)).add
    (hg.const_mul_left C₁)).congr (fun ε => by ring) (fun _ => rfl)
private lemma o_lmul {f g : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hf : (fun ε => f ε - ε * C₁) =O[𝓝 0] (fun ε => ε ^ 3))
    (hg : (fun ε => g ε - C₂) =O[𝓝 0] (fun ε => ε ^ 2)) :
    (fun ε => f ε * g ε - ε * (C₁ * C₂)) =O[𝓝 0] (fun ε => ε ^ 3) :=
  ((o_mul hf (o_sub0 hg) : (fun ε => (f ε - ε * C₁) * g ε) =O[𝓝 0] (fun ε => ε ^ 3)).add
    (o_mul (o_lin C₁) hg : (fun ε => (ε * C₁) * (g ε - C₂)) =O[𝓝 0] (fun ε => ε ^ 3))).congr
    (fun ε => by ring) (fun _ => rfl)
private lemma o_lin1 {f : ℝ → ℝ} {C₁ : ℝ}
    (hf : (fun ε => f ε - ε * C₁) =O[𝓝 0] (fun ε => ε ^ 3)) : f =O[𝓝 0] (fun ε => ε ^ 1) :=
  ((o_le (by decide) hf).add (o_lin C₁)).congr
    (fun ε => sub_add_cancel (f ε) (ε * C₁)) (fun _ => rfl)
private lemma o_lin2 {f : ℝ → ℝ} {C₁ : ℝ}
    (hf : (fun ε => f ε - ε * C₁) =O[𝓝 0] (fun ε => ε ^ 3)) :
    (fun ε => f ε ^ 2 - ε ^ 2 * C₁ ^ 2) =O[𝓝 0] (fun ε => ε ^ 4) :=
  (o_mul hf ((o_lin1 hf).add (o_lin C₁))).congr (fun ε => by ring) (fun _ => rfl)

private def accDenom (np : NondimParams) (φ : ℝ) : ℝ := np.α + cos φ
private def accS1 (np : NondimParams) (φ : ℝ) : ℝ := sin φ / accDenom np φ
private def accS2 (np : NondimParams) (φ : ℝ) : ℝ := -np.α / accDenom np φ
private def accI11 (np : NondimParams) (φ : ℝ) : ℝ := np.β₁ ^ 2 + np.η₁ +
  np.κ * (1 + np.α ^ 2 * np.β₂ ^ 2 + 2 * np.α * np.β₂ * cos φ) + np.η₂ * np.κ * np.α ^ 2
private def accI12 (np : NondimParams) (φ : ℝ) : ℝ :=
  np.κ * (np.α ^ 2 * np.β₂ ^ 2 + np.α * np.β₂ * cos φ) + np.η₂ * np.κ * np.α ^ 2
private def accM00 (np : NondimParams) (φ : ℝ) : ℝ :=
  1 + np.κ - 2 * (np.α * np.κ * np.β₂) * sin φ * accS1 np φ + accI11 np φ * accS1 np φ ^ 2
private def accM01 (np : NondimParams) (φ : ℝ) : ℝ := -(np.α * np.κ * np.β₂) * sin φ *
  (accS2 np φ + 1) + accI11 np φ * accS1 np φ * accS2 np φ + accI12 np φ * accS1 np φ
private def accB0 (np : NondimParams) (v φ φ' : ℝ) : ℝ :=
  let ωθ := accS1 np φ * v + accS2 np φ * φ'
  let α3 := ((np.α * cos φ + 1) / accDenom np φ ^ 2 * v +
    (-np.α * sin φ / accDenom np φ ^ 2) * φ') * φ'
  let h1 := np.β₁ + np.κ; let h2 := np.α * np.κ * np.β₂
  accS1 np φ * (h1 + h2 * cos φ) * ωθ * v + (accI11 np φ * accS1 np φ - h2 * sin φ) * α3 -
    h1 * ωθ ^ 2 - h2 * cos φ * (ωθ + φ') ^ 2 - accS1 np φ * (h2 * sin φ) * (2 * ωθ + φ') * φ'
private def accD0C (np : NondimParams) (φ : ℝ) : ℝ :=
  2 + 2 * np.σ ^ 2 * accS1 np φ ^ 2 + (cos φ + sin φ * accS1 np φ) ^ 2
private def accD0P (np : NondimParams) (φ : ℝ) : ℝ :=
  2 * np.σ ^ 2 * accS1 np φ * accS2 np φ + (cos φ + sin φ * accS1 np φ) * (sin φ * accS2 np φ)
private lemma forwardAccNondim_eq_acc (np : NondimParams) (v φ φ' φ'' : ℝ) :
    forwardAccNondim np v φ φ' φ'' = (-accM01 np φ * φ'' - accB0 np v φ φ' -
      (accD0C np φ * v + accD0P np φ * φ')) / accM00 np φ := by rw [forwardAccNondim_def]; rfl
private lemma accDenom_sub (np : NondimParams) (c : ℝ) :
    (fun ε => accDenom np (ε * c) - (np.α + 1)) =O[𝓝 0] (fun ε => ε ^ 2) :=
  (o_cos2 c).congr (fun ε => by simp only [accDenom]; ring) (fun _ => rfl)
private lemma accS1_sub (np : NondimParams) (c : ℝ) (hα : np.α + 1 ≠ 0) :
    (fun ε => accS1 np (ε * c) - ε * (c * (np.α + 1)⁻¹)) =O[𝓝 0] (fun ε => ε ^ 3) :=
  ((by simpa using o_mul (o_sin3 c) (o_inv0 (by decide) hα (accDenom_sub np c)) :
      (fun ε => (sin (ε * c) - ε * c) * (accDenom np (ε * c))⁻¹) =O[𝓝 0] (fun ε => ε ^ 3)).add
    (o_mul (o_lin c) (o_inv (by decide) hα (accDenom_sub np c)))).congr
    (fun ε => by simp only [accS1, div_eq_mul_inv]; ring) (fun _ => rfl)
private lemma accS2_sub (np : NondimParams) (c : ℝ) (hα : np.α + 1 ≠ 0) :
    (fun ε => accS2 np (ε * c) - (-np.α * (np.α + 1)⁻¹)) =O[𝓝 0] (fun ε => ε ^ 2) :=
  ((o_inv (by decide) hα (accDenom_sub np c)).const_mul_left (-np.α)).congr
    (fun ε => by simp only [accS2, div_eq_mul_inv]; ring) (fun _ => rfl)
private lemma accI11_sub (np : NondimParams) (c : ℝ) :
    (fun ε => accI11 np (ε * c) - accI11 np 0) =O[𝓝 0] (fun ε => ε ^ 2) :=
  ((o_cos2 c).const_mul_left (2 * np.α * np.κ * np.β₂)).congr
    (fun ε => by simp only [accI11, cos_zero]; ring) (fun _ => rfl)
private lemma accI12_sub (np : NondimParams) (c : ℝ) :
    (fun ε => accI12 np (ε * c) - accI12 np 0) =O[𝓝 0] (fun ε => ε ^ 2) :=
  ((o_cos2 c).const_mul_left (np.α * np.κ * np.β₂)).congr
    (fun ε => by simp only [accI12, cos_zero]; ring) (fun _ => rfl)
private lemma accM00_sub (np : NondimParams) (c : ℝ) (hα : np.α + 1 ≠ 0) :
    (fun ε => accM00 np (ε * c) - (np.κ + 1)) =O[𝓝 0] (fun ε => ε ^ 2) := by
  have hs1 := o_lin1 (accS1_sub np c hα)
  have ha := (o_mul (o_sin c) hs1).const_mul_left (2 * (np.α * np.κ * np.β₂))
  have hb : (fun ε => accI11 np (ε * c) * accS1 np (ε * c) ^ 2) =O[𝓝 0] (fun ε => ε ^ 2) := by
    simpa [zero_add] using o_mul (o_sub0 (accI11_sub np c)) (o_sq hs1)
  exact (ha.neg_left.add hb).congr (fun ε => by simp only [accM00]; ring) (fun _ => rfl)
private lemma accM01_sub (np : NondimParams) (c : ℝ) (hα : np.α + 1 ≠ 0) :
    (fun ε => accM01 np (ε * c) - ε * (-(np.α * np.κ * np.β₂) * c * (-np.α * (np.α + 1)⁻¹ + 1) +
      accI11 np 0 * (c * (np.α + 1)⁻¹) * (-np.α * (np.α + 1)⁻¹) +
      accI12 np 0 * (c * (np.α + 1)⁻¹))) =O[𝓝 0] (fun ε => ε ^ 3) := by
  have hs1 := accS1_sub np c hα; have hs2 := accS2_sub np c hα
  have hsin : (fun ε => -(np.α * np.κ * np.β₂) * sin (ε * c) -
      ε * (-(np.α * np.κ * np.β₂) * c)) =O[𝓝 0] (fun ε => ε ^ 3) :=
    ((o_sin3 c).const_mul_left (-(np.α * np.κ * np.β₂))).congr (fun ε => by ring) (fun _ => rfl)
  have ht2 : (fun ε => accI11 np (ε * c) * accS1 np (ε * c) * accS2 np (ε * c) -
      ε * (accI11 np 0 * (c * (np.α + 1)⁻¹) * (-np.α * (np.α + 1)⁻¹))) =O[𝓝 0] (fun ε => ε ^ 3) :=
    (o_lmul hs1 (o_smul (accI11_sub np c) hs2)).congr (fun ε => by ring) (fun _ => rfl)
  have ht3 : (fun ε => accI12 np (ε * c) * accS1 np (ε * c) -
      ε * (accI12 np 0 * (c * (np.α + 1)⁻¹))) =O[𝓝 0] (fun ε => ε ^ 3) :=
    (o_lmul hs1 (accI12_sub np c)).congr (fun ε => by ring) (fun _ => rfl)
  have hs21 : (fun ε => (accS2 np (ε * c) + 1) - (-np.α * (np.α + 1)⁻¹ + 1)) =O[𝓝 0]
      (fun ε => ε ^ 2) := hs2.congr (fun ε => by ring) (fun _ => rfl)
  exact (((o_lmul hsin hs21).add ht2).add ht3).congr
    (fun ε => by simp only [accM01]; ring) (fun _ => rfl)
private lemma accF3_sub (np : NondimParams) (c : ℝ) (hα : np.α + 1 ≠ 0) :
    (fun ε => cos (ε * c) + sin (ε * c) * accS1 np (ε * c) - 1) =O[𝓝 0] (fun ε => ε ^ 2) :=
  ((o_cos2 c).add (o_mul (o_sin c) (o_lin1 (accS1_sub np c hα)))).congr
    (fun ε => by ring) (fun _ => rfl)
private lemma accD0C_sub (np : NondimParams) (c : ℝ) (hα : np.α + 1 ≠ 0) :
    (fun ε => accD0C np (ε * c) - 3) =O[𝓝 0] (fun ε => ε ^ 2) := by
  have hf3 := accF3_sub np c hα
  have hf3sq : (fun ε => (cos (ε * c) + sin (ε * c) * accS1 np (ε * c)) ^ 2 - 1) =O[𝓝 0]
      (fun ε => ε ^ 2) := (o_smul hf3 hf3).congr (fun ε => by ring) (fun _ => rfl)
  exact (((o_sq (o_lin1 (accS1_sub np c hα))).const_mul_left (2 * np.σ ^ 2)).add hf3sq).congr
    (fun ε => by simp only [accD0C]; ring) (fun _ => rfl)
private lemma accD0P_sub (np : NondimParams) (c : ℝ) (hα : np.α + 1 ≠ 0) :
    (fun ε => accD0P np (ε * c) - ε * (2 * np.σ ^ 2 * (c * (np.α + 1)⁻¹) *
      (-np.α * (np.α + 1)⁻¹) + c * (-np.α * (np.α + 1)⁻¹))) =O[𝓝 0] (fun ε => ε ^ 3) := by
  have hs1 := accS1_sub np c hα; have hs2 := accS2_sub np c hα
  have hs1σ : (fun ε => 2 * np.σ ^ 2 * accS1 np (ε * c) -
      ε * (2 * np.σ ^ 2 * (c * (np.α + 1)⁻¹))) =O[𝓝 0] (fun ε => ε ^ 3) :=
    (hs1.const_mul_left (2 * np.σ ^ 2)).congr (fun ε => by ring) (fun _ => rfl)
  have h2 : (fun ε => (cos (ε * c) + sin (ε * c) * accS1 np (ε * c)) *
      (sin (ε * c) * accS2 np (ε * c)) - ε * (c * (-np.α * (np.α + 1)⁻¹))) =O[𝓝 0]
      (fun ε => ε ^ 3) :=
    (o_lmul (o_lmul (o_sin3 c) hs2) (accF3_sub np c hα)).congr (fun ε => by ring) (fun _ => rfl)
  exact ((o_lmul hs1σ hs2).add h2).congr (fun ε => by simp only [accD0P]; ring) (fun _ => rfl)
private lemma accB0_bound (np : NondimParams) (v : ℝ → ℝ) (c s ω : ℝ)
    (hα : np.α + 1 ≠ 0) (hv : v =O[𝓝 0] (fun ε => ε ^ 1)) :
    (fun ε => accB0 np (v ε) (ε * c) (-ε * ω * s) -
      (-(np.β₁ + np.κ) * (accS1 np (ε * c) * v ε + accS2 np (ε * c) * (-ε * ω * s)) ^ 2 -
        (np.α * np.κ * np.β₂) * cos (ε * c) * (accS1 np (ε * c) * v ε +
          accS2 np (ε * c) * (-ε * ω * s) + (-ε * ω * s)) ^ 2)) =O[𝓝 0] (fun ε => ε ^ 3) := by
  have hs1 := o_lin1 (accS1_sub np c hα); have hs2 := o_sub0 (accS2_sub np c hα)
  have hinv := o_inv0 (by decide) hα (accDenom_sub np c)
  have hcos := o_cos c; have hsin := o_sin c; have hφ' := o_neg2 ω s
  have hωθ : (fun ε => accS1 np (ε * c) * v ε + accS2 np (ε * c) * (-ε * ω * s)) =O[𝓝 0]
      (fun ε => ε ^ 1) := (o_le (by decide) (o_mul hs1 hv)).add (by simpa using o_mul hs2 hφ')
  have hds1 : (fun ε => (np.α * cos (ε * c) + 1) / accDenom np (ε * c) ^ 2) =O[𝓝 0]
      (fun ε => ε ^ 0) := by
    simpa [div_eq_mul_inv, inv_pow] using
      o_mul ((hcos.const_mul_left np.α).add (o_c0 1)) (o_sq hinv)
  have hds2 : (fun ε => -np.α * sin (ε * c) / accDenom np (ε * c) ^ 2) =O[𝓝 0]
      (fun ε => ε ^ 1) := by
    simpa [div_eq_mul_inv, inv_pow, mul_assoc] using
      o_mul (hsin.const_mul_left (-np.α)) (o_sq hinv)
  have hα3 : (fun ε => (np.α * cos (ε * c) + 1) / accDenom np (ε * c) ^ 2 * v ε +
      -np.α * sin (ε * c) / accDenom np (ε * c) ^ 2 * (-ε * ω * s)) =O[𝓝 0] (fun ε => ε ^ 1) :=
    (by simpa using o_mul hds1 hv : (fun ε => (np.α * cos (ε * c) + 1) / accDenom np (ε * c) ^ 2 *
      v ε) =O[𝓝 0] (fun ε => ε ^ 1)).add (o_le (m := 1) (n := 2) (by decide) (o_mul hds2 hφ'))
  have ht1 := o_mul (o_mul (o_mul hs1 ((o_c0 (np.β₁ + np.κ)).add
    (hcos.const_mul_left (np.α * np.κ * np.β₂)))) hωθ) hv
  have ht2a : (fun ε => accI11 np (ε * c) * accS1 np (ε * c) -
      (np.α * np.κ * np.β₂) * sin (ε * c)) =O[𝓝 0] (fun ε => ε ^ 1) :=
    (by simpa using o_mul (o_sub0 (accI11_sub np c)) hs1 : (fun ε => accI11 np (ε * c) *
      accS1 np (ε * c)) =O[𝓝 0] (fun ε => ε ^ 1)).sub (hsin.const_mul_left (np.α * np.κ * np.β₂))
  have ht2 := o_mul ht2a (o_mul hα3 hφ')
  have ht5 := o_le (m := 3) (n := 4) (by decide) (o_mul (o_mul (o_mul hs1
    (hsin.const_mul_left (np.α * np.κ * np.β₂))) ((hωθ.const_mul_left 2).add hφ')) hφ')
  exact ((ht1.add ht2).sub ht5).congr (fun ε => by simp only [accB0]; ring) (fun _ => rfl)
private lemma acc_div_m00_sub {np : NondimParams} {c N : ℝ} {k : ℕ} (hα : np.α + 1 ≠ 0)
    (hκ : np.κ + 1 ≠ 0) {num : ℝ → ℝ}
    (hnum : (fun ε => num ε - ε ^ k * N) =O[𝓝 0] (fun ε => ε ^ (k + 1))) :
    (fun ε => num ε / accM00 np (ε * c) - ε ^ k * (N * (np.κ + 1)⁻¹)) =O[𝓝 0]
      (fun ε => ε ^ (k + 1)) := by
  have h1 : (fun ε => (num ε - ε ^ k * N) * (accM00 np (ε * c))⁻¹) =O[𝓝 0]
      (fun ε => ε ^ (k + 1)) := by
    simpa using o_mul hnum (o_inv0 (by decide) hκ (accM00_sub np c hα))
  have hN : (fun ε : ℝ => ε ^ k * N) =O[𝓝 0] (fun ε => ε ^ k) := by
    simpa [mul_comm] using
      ((isBigO_refl _ _).const_mul_left N : (fun ε : ℝ => N * ε ^ k) =O[𝓝 0] _)
  have h2 := o_le (m := k + 1) (n := k + 2) (by omega)
    (o_mul hN (o_inv (by decide) hκ (accM00_sub np c hα)))
  exact (h1.add h2).congr (fun ε => by rw [div_eq_mul_inv]; ring) (fun _ => rfl)

/-- Leading-order (`O(ε⁰)`) evaluation of `forwardAccNondim`: at `φ = φ' = φ'' = 0`,
`f̃(v₀, 0, 0, 0) = a₂ v₀`. -/
theorem forwardAccNondim_at_zero (np : NondimParams) (v₀ : ℝ) :
    forwardAccNondim np v₀ 0 0 0 = symOdeA2 np * v₀ := by
  rw [forwardAccNondim_def, symOdeA2_def]
  simp only [sin_zero, cos_zero, zero_div, mul_zero, zero_mul, add_zero, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero]; ring

/-- Helper ODE uniqueness lemma: if `y 0 = 0` and `y'(t) = a y(t)` for all `t : ℝ`, then
`y(t) = 0` for all `t : ℝ`. -/
theorem linear_ode_eq_zero_of_init_zero (a : ℝ) (y : ℝ → ℝ) (hy0 : y 0 = 0)
    (hy : ∀ t, HasDerivAt y (a * y t) t) : ∀ t, y t = 0 := fun t => by
  let z : ℝ → ℝ := fun s => y s * exp (-a * s)
  have hz : ∀ s, HasDerivAt z 0 s := fun s => by
    have hexp : HasDerivAt (fun u => exp (-a * u)) (-a * exp (-a * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-a)).exp
    convert (hy s).mul hexp using 1; ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) t 0
  rw [show z 0 = 0 by simp [z, hy0]] at hconst
  exact (mul_eq_zero.mp hconst).resolve_right (exp_ne_zero _)

/-- Under zero initial velocity `v₀(0) = 0`, the leading-order (`O(1)`) ODE
`v₀'(t) = f̃(v₀(t), 0, 0, 0)` has the identically zero solution `v₀(t) = 0`
(Section IV-A, line 311). -/
theorem symVelZeroOrder_eq_zero (np : NondimParams) (v₀ : ℝ → ℝ) (hv₀0 : v₀ 0 = 0)
    (hv₀ : ∀ t, HasDerivAt v₀ (forwardAccNondim np (v₀ t) 0 0 0) t) :
    ∀ t, v₀ t = 0 :=
  linear_ode_eq_zero_of_init_zero (symOdeA2 np) v₀ hv₀0 fun t => by
    simpa only [forwardAccNondim_at_zero] using hv₀ t

/-- Under zero initial velocity `v₁(0) = 0`, the first-order (`O(ε)`) ODE
`v₁'(t) = a₂ v₁(t)` has the identically zero solution `v₁(t) = 0` (Section IV-A, line 311). -/
theorem symVelFirstOrder_eq_zero (np : NondimParams) (v₁ : ℝ → ℝ) (hv₁0 : v₁ 0 = 0)
    (hv₁ : ∀ t, HasDerivAt v₁ (symOdeA2 np * v₁ t) t) :
    ∀ t, v₁ t = 0 :=
  linear_ode_eq_zero_of_init_zero (symOdeA2 np) v₁ hv₁0 hv₁

/-- First-order (`O(ε¹)`) asymptotic expansion of `forwardAccNondim` when `v₀ = 0`:
`f̃(ε v₁, ε cos(ω t), -ε ω sin(ω t), -ε ω² cos(ω t)) = ε (a₂ v₁) + O(ε²)`. -/
theorem forwardAccNondim_order_one (np : NondimParams) (v₁ ω t : ℝ)
    (hα : np.α + 1 ≠ 0) (hκ : np.κ + 1 ≠ 0) :
    (fun ε : ℝ => forwardAccNondim np (ε * v₁) (ε * cos (ω * t))
      (-ε * ω * sin (ω * t)) (-ε * ω ^ 2 * cos (ω * t)) - ε * (symOdeA2 np * v₁)) =O[𝓝 0]
      (fun ε : ℝ => ε ^ 2) := by
  set c := cos (ω * t); set s := sin (ω * t)
  have hv := o_lin v₁; have hφ' := o_neg2 ω s; have hφ'' := o_neg2 (ω ^ 2) c
  have hs1 := o_lin1 (accS1_sub np c hα); have hs2 := o_sub0 (accS2_sub np c hα)
  have hm01 := o_mul (o_lin1 (accM01_sub np c hα)).neg_left hφ''
  have hωθ : (fun ε => accS1 np (ε * c) * (ε * v₁) + accS2 np (ε * c) * (-ε * ω * s)) =O[𝓝 0]
      (fun ε => ε ^ 1) := (o_le (by decide) (o_mul hs1 hv)).add (by simpa using o_mul hs2 hφ')
  have hb0_q2 : (fun ε => (np.α * np.κ * np.β₂) * cos (ε * c) *
      (accS1 np (ε * c) * (ε * v₁) + accS2 np (ε * c) * (-ε * ω * s) + (-ε * ω * s)) ^ 2) =O[𝓝 0]
      (fun ε => ε ^ 2) := by
    simpa [mul_assoc, zero_add] using o_mul ((o_cos c).const_mul_left (np.α * np.κ * np.β₂))
      (o_sq (hωθ.add hφ'))
  have hb0 := ((o_le (by decide) (accB0_bound np (fun ε => ε * v₁) c s ω hα hv)).add
    (((o_sq hωθ).const_mul_left (-(np.β₁ + np.κ))).sub hb0_q2)).congr
    (fun ε => by ring) (fun _ => rfl)
  have hd0 := (o_le (m := 2) (n := 3) (by decide) (o_mul (accD0C_sub np c hα) hv)).add
    (o_mul (o_lin1 (accD0P_sub np c hα)) hφ')
  have hnum : (fun ε => (-accM01 np (ε * c) * (-ε * ω ^ 2 * c) -
      accB0 np (ε * v₁) (ε * c) (-ε * ω * s) - (accD0C np (ε * c) * (ε * v₁) +
      accD0P np (ε * c) * (-ε * ω * s))) - ε ^ 1 * (-3 * v₁)) =O[𝓝 0] (fun ε => ε ^ 2) :=
    ((hm01.sub hb0).sub hd0).congr (fun ε => by ring) (fun _ => rfl)
  refine (acc_div_m00_sub (c := c) hα hκ hnum).congr (fun ε => ?_) (fun _ => rfl)
  rw [forwardAccNondim_eq_acc, symOdeA2_def]; ring

private lemma sym_order_two_alg (α σ κ β₁ β₂ η₁ η₂ ω v₂ c s : ℝ)
    (hα : α + 1 ≠ 0) (hκ : κ + 1 ≠ 0) (hs : s ^ 2 + c ^ 2 = 1) :
    let A := α + 1; let h1 := β₁ + κ; let h2 := α * κ * β₂
    let i11₀ := β₁ ^ 2 + η₁ + κ * (1 + α ^ 2 * β₂ ^ 2 + 2 * α * β₂) + η₂ * κ * α ^ 2
    let i12₀ := κ * (α ^ 2 * β₂ ^ 2 + α * β₂) + η₂ * κ * α ^ 2
    let ωθ₁ := α * ω * s * A⁻¹
    let m01₁ := -h2 * c * (-α * A⁻¹ + 1) + i11₀ * (c * A⁻¹) * (-α * A⁻¹) + i12₀ * (c * A⁻¹)
    let d0₁ := 3 * v₂ + (2 * σ ^ 2 * (c * A⁻¹) * (-α * A⁻¹) + c * (-α * A⁻¹)) * (-ω * s)
    (m01₁ * (ω ^ 2 * c) - (-h1 * ωθ₁ ^ 2 - h2 * (ωθ₁ - ω * s) ^ 2) - d0₁) * (κ + 1)⁻¹ =
      -α * ω ^ 2 * (α * β₁ - β₁ ^ 2 + κ * (α + β₂ - 1) - η₁ + α * κ * (η₂ + β₂ * (β₂ - 2))) *
        (6 * A ^ 2)⁻¹ * (-3 / (κ + 1)) + (-3 / (κ + 1)) * v₂ + α * ω * (2 * σ ^ 2 + α + 1) *
        (6 * A ^ 2)⁻¹ * (-3 / (κ + 1)) * (2 * s * c) + α * ω ^ 2 * (α * β₁ + β₁ ^ 2 +
        κ * (α + β₂ + 1) + η₁ - α * κ * (η₂ + β₂ * (β₂ - 2))) * (6 * A ^ 2)⁻¹ * (-3 / (κ + 1)) *
        (c ^ 2 - s ^ 2) := by
  dsimp only; field_simp [hα, hκ]
  linear_combination 3 * α * ω ^ 2 * (α * β₁ - β₁ ^ 2 + κ * (α + β₂ - 1) - η₁ +
    α * κ * (η₂ + β₂ * (β₂ - 2))) * hs

/-- Second-order (`O(ε²)`) symmetric asymptotic expansion of `forwardAccNondim` (`v₀ = v₁ = 0`):
`f̃(ε² v₂, ε cos(ω t), -ε ω sin(ω t), -ε ω² cos(ω t))` equals
`ε² (a₁ + a₂ v₂ + a₃ sin(2 ω t) + a₄ cos(2 ω t)) + O(ε³)` with `symOdeA3Exact` (Eq. (29)). -/
theorem forwardAccNondim_sym_order_two (np : NondimParams) (v₂ ω t : ℝ)
    (hα : np.α + 1 ≠ 0) (hκ : np.κ + 1 ≠ 0) :
    (fun ε : ℝ => forwardAccNondim np (ε ^ 2 * v₂) (ε * cos (ω * t)) (-ε * ω * sin (ω * t))
        (-ε * ω ^ 2 * cos (ω * t)) - ε ^ 2 * (symOdeA1 np ω + symOdeA2 np * v₂ +
        symOdeA3Exact np ω * sin (2 * ω * t) + symOdeA4 np ω * cos (2 * ω * t))) =O[𝓝 0]
      (fun ε : ℝ => ε ^ 3) := by
  set c := cos (ω * t); set s := sin (ω * t)
  have hv2 := o_sq2 v₂; have hφ' := o_neg2 ω s; have hφ'' := o_neg2 (ω ^ 2) c
  set ωθ₁ := np.α * ω * s * (np.α + 1)⁻¹
  have hωθ_sub : (fun ε => accS1 np (ε * c) * (ε ^ 2 * v₂) + accS2 np (ε * c) * (-ε * ω * s) -
      ε * ωθ₁) =O[𝓝 0] (fun ε => ε ^ 3) :=
    ((o_mul (o_lin1 (accS1_sub np c hα)) hv2 :
        (fun ε => accS1 np (ε * c) * (ε ^ 2 * v₂)) =O[𝓝 0] (fun ε => ε ^ 3)).add
      (o_mul (accS2_sub np c hα) hφ' : (fun ε => (accS2 np (ε * c) -
        (-np.α * (np.α + 1)⁻¹)) * (-ε * ω * s)) =O[𝓝 0] (fun ε => ε ^ 3))).congr
      (fun ε => by simp only [ωθ₁]; ring) (fun _ => rfl)
  set m01₁ := -(np.α * np.κ * np.β₂) * c * (-np.α * (np.α + 1)⁻¹ + 1) +
    accI11 np 0 * (c * (np.α + 1)⁻¹) * (-np.α * (np.α + 1)⁻¹) + accI12 np 0 * (c * (np.α + 1)⁻¹)
  have hm01 := o_le (m := 3) (n := 4) (by decide) (o_mul (accM01_sub np c hα).neg_left hφ'')
  have hb0_rem := accB0_bound np (fun ε => ε ^ 2 * v₂) c s ω hα
    (o_le (m := 1) (n := 2) (by decide) hv2)
  set h1 := np.β₁ + np.κ; set h2 := np.α * np.κ * np.β₂
  have hb0_t3 := o_le (m := 3) (n := 4) (by decide) ((o_lin2 hωθ_sub).const_mul_left h1)
  have hb0_t4 : (fun ε => h2 * cos (ε * c) * (accS1 np (ε * c) * (ε ^ 2 * v₂) +
      accS2 np (ε * c) * (-ε * ω * s) + (-ε * ω * s)) ^ 2 -
      ε ^ 2 * (h2 * (ωθ₁ - ω * s) ^ 2)) =O[𝓝 0] (fun ε => ε ^ 3) := by
    have hsum : (fun ε => accS1 np (ε * c) * (ε ^ 2 * v₂) + accS2 np (ε * c) * (-ε * ω * s) +
        (-ε * ω * s) - ε * (ωθ₁ - ω * s)) =O[𝓝 0] (fun ε => ε ^ 3) :=
      hωθ_sub.congr (fun ε => by ring) (fun _ => rfl)
    have ha := o_le (m := 3) (n := 4) (by decide)
      (o_mul ((o_cos c).const_mul_left h2) (o_lin2 hsum))
    have hb := o_le (m := 3) (n := 4) (by decide)
      (o_mul ((o_cos2 c).const_mul_left h2) (o_sq2 ((ωθ₁ - ω * s) ^ 2)))
    exact (ha.add hb).congr (fun ε => by ring) (fun _ => rfl)
  have hb0_sub : (fun ε => accB0 np (ε ^ 2 * v₂) (ε * c) (-ε * ω * s) -
      ε ^ 2 * (-h1 * ωθ₁ ^ 2 - h2 * (ωθ₁ - ω * s) ^ 2)) =O[𝓝 0] (fun ε => ε ^ 3) :=
    ((hb0_rem.sub hb0_t3).sub hb0_t4).congr (fun ε => by ring) (fun _ => rfl)
  set d0₁ := 3 * v₂ + (2 * np.σ ^ 2 * (c * (np.α + 1)⁻¹) * (-np.α * (np.α + 1)⁻¹) +
    c * (-np.α * (np.α + 1)⁻¹)) * (-ω * s)
  have hd0_sub : (fun ε => accD0C np (ε * c) * (ε ^ 2 * v₂) + accD0P np (ε * c) * (-ε * ω * s) -
      ε ^ 2 * d0₁) =O[𝓝 0] (fun ε => ε ^ 3) :=
    ((o_le (m := 3) (n := 4) (by decide) (o_mul (accD0C_sub np c hα) hv2)).add
      (o_le (m := 3) (n := 4) (by decide) (o_mul (accD0P_sub np c hα) hφ'))).congr
      (fun ε => by simp only [d0₁]; ring) (fun _ => rfl)
  set num₂ := m01₁ * (ω ^ 2 * c) - (-h1 * ωθ₁ ^ 2 - h2 * (ωθ₁ - ω * s) ^ 2) - d0₁
  have hnum_sub : (fun ε => (-accM01 np (ε * c) * (-ε * ω ^ 2 * c) -
      accB0 np (ε ^ 2 * v₂) (ε * c) (-ε * ω * s) - (accD0C np (ε * c) * (ε ^ 2 * v₂) +
      accD0P np (ε * c) * (-ε * ω * s))) - ε ^ 2 * num₂) =O[𝓝 0] (fun ε => ε ^ 3) :=
    ((hm01.sub hb0_sub).sub hd0_sub).congr (fun ε => by simp only [num₂]; ring) (fun _ => rfl)
  have halg : num₂ * (np.κ + 1)⁻¹ = symOdeA1 np ω + symOdeA2 np * v₂ +
      symOdeA3Exact np ω * sin (2 * ω * t) + symOdeA4 np ω * cos (2 * ω * t) := by
    rw [symOdeA1_def, symOdeA3Exact_def, symOdeA4_def, symOdeA2_def, delta1_def,
      show 2 * ω * t = 2 * (ω * t) by ring, Real.sin_two_mul, Real.cos_two_mul']
    simpa [num₂, m01₁, accI11, accI12, h1, h2, ωθ₁, d0₁, c, s] using
      sym_order_two_alg np.α np.σ np.κ np.β₁ np.β₂ np.η₁ np.η₂ ω v₂ c s
        hα hκ (sin_sq_add_cos_sq _)
  refine (acc_div_m00_sub (c := c) hα hκ hnum_sub).congr (fun ε => ?_) (fun _ => rfl)
  rw [forwardAccNondim_eq_acc, ← halg]

/-! ## 3. Closed-Form Second-Order Speed `v₂(t)` and Period Average (Eq. (30)) -/

/-- Closed-form second-order asymptotic forward speed `v₂(t)` under symmetric steering input
(Section IV-A, Eq. (30)). -/
def symVelSecondOrder (np : NondimParams) (ω t : ℝ) : ℝ :=
  steadyMeanSpeedCoeff np ω + symVelB2 np ω * exp (-3 * t / (1 + np.κ)) +
    symVelB3 np ω * sin (2 * ω * t) + symVelB4 np ω * cos (2 * ω * t)
/-- Definitional equation for `symVelSecondOrder`. -/
theorem symVelSecondOrder_def (np : NondimParams) (ω t : ℝ) :
    symVelSecondOrder np ω t = steadyMeanSpeedCoeff np ω +
      symVelB2 np ω * exp (-3 * t / (1 + np.κ)) + symVelB3 np ω * sin (2 * ω * t) +
      symVelB4 np ω * cos (2 * ω * t) := by unfold symVelSecondOrder; rfl

/-- Zero initial condition `v₂(0) = 0` whenever `α + 1 ≠ 0` (Section IV-A, line 311). -/
theorem symVelSecondOrder_zero (np : NondimParams) (ω : ℝ) (hα : np.α + 1 ≠ 0) :
    symVelSecondOrder np ω 0 = 0 := by
  rw [symVelSecondOrder_def, steadyMeanSpeedCoeff_def, symVelB2_def, symVelB4_def,
    delta1_def, delta2_def]
  simp only [mul_zero, zero_div, exp_zero, mul_one, sin_zero, cos_zero, add_zero]
  have hd2 : 4 * (np.κ + 1) ^ 2 * ω ^ 2 + 9 ≠ 0 := by positivity
  field_simp [hα, hd2]; ring

/-- `symVelSecondOrder` solves the exact second-order linear ODE
`v₂'(t) = a₁ + a₂ v₂(t) + a₃_exact sin(2 ω t) + a₄ cos(2 ω t)`
(Eq. (29), Appendix A coefficient `a₃` correction). -/
theorem symVelSecondOrder_hasDerivAt (np : NondimParams) (ω t : ℝ)
    (hα : np.α + 1 ≠ 0) (hκ : np.κ + 1 ≠ 0) :
    HasDerivAt (symVelSecondOrder np ω) (symOdeA1 np ω + symOdeA2 np * symVelSecondOrder np ω t +
      symOdeA3Exact np ω * sin (2 * ω * t) + symOdeA4 np ω * cos (2 * ω * t)) t := by
  have hexp : HasDerivAt (fun s => symVelB2 np ω * exp (-3 * s / (1 + np.κ)))
      (symVelB2 np ω * ((-3 / (1 + np.κ)) * exp (-3 * t / (1 + np.κ)))) t := by
    simpa [mul_comm] using
      ((((hasDerivAt_id t).const_mul (-3)).div_const (1 + np.κ)).exp).const_mul (symVelB2 np ω)
  have hsin : HasDerivAt (fun s => symVelB3 np ω * sin (2 * ω * s))
      (symVelB3 np ω * (2 * ω * cos (2 * ω * t))) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul (2 * ω)).sin).const_mul (symVelB3 np ω)
  have hcos : HasDerivAt (fun s => symVelB4 np ω * cos (2 * ω * s))
      (symVelB4 np ω * (-2 * ω * sin (2 * ω * t))) t := by
    refine ((((hasDerivAt_id t).const_mul (2 * ω)).cos).const_mul (symVelB4 np ω)).congr_deriv ?_
    simp only [id_eq]; ring
  have hsum := (((hasDerivAt_const t (steadyMeanSpeedCoeff np ω)).add hexp).add hsin).add hcos
    |>.congr_of_eventuallyEq (Eventually.of_forall fun s => symVelSecondOrder_def np ω s)
  refine hsum.congr_deriv ?_
  have hd2 : 4 * (np.κ + 1) ^ 2 * ω ^ 2 + 9 ≠ 0 := by positivity
  have hs : symOdeA2 np * symVelB3 np ω + symOdeA3Exact np ω = -2 * ω * symVelB4 np ω := by
    rw [symVelB3_def, symOdeA3Exact_def, symVelB4_def, symOdeA2_def, delta1_def, delta2_def]
    field_simp [hα, hκ, hd2]; ring
  have hcs : symOdeA2 np * symVelB4 np ω + symOdeA4 np ω = 2 * ω * symVelB3 np ω := by
    rw [symVelB4_def, symOdeA4_def, symVelB3_def, symOdeA2_def, delta1_def, delta2_def]
    field_simp [hα, hκ, hd2]; ring
  have hlin : symOdeA1 np ω + symOdeA2 np * symVelSecondOrder np ω t +
      symOdeA3Exact np ω * sin (2 * ω * t) + symOdeA4 np ω * cos (2 * ω * t) =
      symOdeA2 np * symVelB2 np ω * exp (-3 * t / (1 + np.κ)) +
      (-2 * ω * symVelB4 np ω) * sin (2 * ω * t) + (2 * ω * symVelB3 np ω) * cos (2 * ω * t) := by
    rw [symVelSecondOrder_def, ← hs, ← hcs, symOdeA1_eq_neg_mul]; ring
  rw [hlin, symOdeA2_def]; ring

/-- Uniqueness of `symVelSecondOrder`: any function `y : ℝ → ℝ` with `y 0 = 0` satisfying the
exact second-order ODE agrees with `symVelSecondOrder np ω` everywhere. -/
theorem symVelSecondOrder_unique (np : NondimParams) (ω : ℝ) (hα : np.α + 1 ≠ 0)
    (hκ : np.κ + 1 ≠ 0) (y : ℝ → ℝ) (hy0 : y 0 = 0)
    (hy : ∀ t, HasDerivAt y (symOdeA1 np ω + symOdeA2 np * y t +
      symOdeA3Exact np ω * sin (2 * ω * t) + symOdeA4 np ω * cos (2 * ω * t)) t) :
    ∀ t, y t = symVelSecondOrder np ω t := fun t => by
  let diff : ℝ → ℝ := fun s => y s - symVelSecondOrder np ω s
  have hd0 : diff 0 = 0 := by simp [diff, hy0, symVelSecondOrder_zero np ω hα]
  have hd : ∀ s, HasDerivAt diff (symOdeA2 np * diff s) s := fun s => by
    convert (hy s).sub (symVelSecondOrder_hasDerivAt np ω s hα hκ) using 1; simp only [diff]; ring
  exact sub_eq_zero.mp (linear_ode_eq_zero_of_init_zero (symOdeA2 np) diff hd0 hd t)

/-- Printed Eq. (29) ODE refutation (Appendix A coefficient `a₃` note): whenever `α ≠ 0`,
`σ ≠ 0`, `ω ≠ 0`, `-1 < α`, and `0 ≤ κ`, `symVelSecondOrder` does NOT solve the Eq. (29) ODE
with `symOdeA3Printed`. -/
theorem not_symVelSecondOrder_ode_printed (np : NondimParams) (ω : ℝ)
    (hα0 : np.α ≠ 0) (hσ : np.σ ≠ 0) (hω : ω ≠ 0) (hκ : 0 ≤ np.κ) (hα1 : -1 < np.α) :
    ¬ ∀ t, HasDerivAt (symVelSecondOrder np ω) (symOdeA1 np ω +
      symOdeA2 np * symVelSecondOrder np ω t + symOdeA3Printed np ω * sin (2 * ω * t) +
      symOdeA4 np ω * cos (2 * ω * t)) t := by
  intro hprinted
  have heq := (hprinted (π / (4 * ω))).unique
    (symVelSecondOrder_hasDerivAt np ω (π / (4 * ω)) (by linarith) (by linarith))
  rw [show 2 * ω * (π / (4 * ω)) = π / 2 by field_simp [hω]; ring,
    Real.sin_pi_div_two, mul_one, mul_one] at heq
  exact symOdeA3Printed_ne_exact np ω hα0 hσ hω hκ hα1 (by linarith)

/-- Steady-state oscillatory part `v_{2,ss}(t) = b₁ + b₃ sin(2 ω t) + b₄ cos(2 ω t)` of
`symVelSecondOrder` (Section IV-A, Eq. (30)). -/
def symVelSteady (np : NondimParams) (ω t : ℝ) : ℝ :=
  steadyMeanSpeedCoeff np ω + symVelB3 np ω * sin (2 * ω * t) + symVelB4 np ω * cos (2 * ω * t)
/-- Definitional equation for `symVelSteady`. -/
theorem symVelSteady_def (np : NondimParams) (ω t : ℝ) :
    symVelSteady np ω t = steadyMeanSpeedCoeff np ω + symVelB3 np ω * sin (2 * ω * t) +
      symVelB4 np ω * cos (2 * ω * t) := by unfold symVelSteady; rfl

/-- Exponential transient decay: `v₂(t) - v_{2,ss}(t) → 0` as `t → ∞` whenever `0 ≤ κ`. -/
theorem symVelSecondOrder_sub_steady_tendsto (np : NondimParams) (ω : ℝ) (hκ : 0 ≤ np.κ) :
    Tendsto (fun t => symVelSecondOrder np ω t - symVelSteady np ω t) atTop (𝓝 0) := by
  have hdiff : (fun t => symVelSecondOrder np ω t - symVelSteady np ω t) =
      fun t => symVelB2 np ω * exp (-3 * t / (1 + np.κ)) := by
    ext t; rw [symVelSecondOrder_def, symVelSteady_def]; ring
  have hc : 0 < 3 / (1 + np.κ) := div_pos (by norm_num) (by linarith)
  have hlin : Tendsto (fun t : ℝ => -3 * t / (1 + np.κ)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)).congr fun t => by
      simp only [Function.comp_apply, id_eq]; ring
  rw [hdiff]; simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)

/-- Period average of the steady-state speed: for `ω ≠ 0` and any `a : ℝ`, the average of
`symVelSteady np ω` over `[a, a + π / ω]` equals `steadyMeanSpeedCoeff np ω` (`b₁`). -/
theorem symVelSteady_period_avg (np : NondimParams) (ω a : ℝ) (hω : ω ≠ 0) :
    (ω / π) * ∫ t in a..(a + π / ω), symVelSteady np ω t = steadyMeanSpeedCoeff np ω := by
  have hfun : (fun t => symVelSteady np ω t) = (fun t => (steadyMeanSpeedCoeff np ω +
      symVelB3 np ω * sin (2 * ω * t)) + symVelB4 np ω * cos (2 * ω * t)) :=
    funext fun t => symVelSteady_def np ω t
  have hi : ∀ {f : ℝ → ℝ}, Continuous f →
      IntervalIntegrable f MeasureTheory.volume a (a + π / ω) :=
    fun hf => hf.intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_add ((hi continuous_const).add (hi (by fun_prop)))
      (hi (by fun_prop)), intervalIntegral.integral_add (hi continuous_const) (hi (by fun_prop)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have h2ω : 2 * ω ≠ 0 := mul_ne_zero (by norm_num) hω
  have hper : 2 * ω * (a + π / ω) = 2 * ω * a + 2 * π := by field_simp [hω]
  have hs : ∫ t in a..(a + π / ω), sin (2 * ω * t) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left sin h2ω, integral_sin, hper, Real.cos_add_two_pi,
      sub_self, smul_zero]
  have hc : ∫ t in a..(a + π / ω), cos (2 * ω * t) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left cos h2ω, integral_cos, hper, Real.sin_add_two_pi,
      sub_self, smul_zero]
  rw [hs, hc, mul_zero, mul_zero, add_zero, add_zero, smul_eq_mul]
  field_simp [hω, Real.pi_ne_zero]; ring

/-! ## 4. Symmetric Angular Velocity and Orientation Angle `θ(t)` (Eqs. (32)–(33)) -/

/-- Nondimensional body orientation angular velocity `θ'(t)` from the nonholonomic constraint
`S_r(φ)` (Section IV-A, Eq. (32)). -/
def angVelNondim (np : NondimParams) (v φ φ' : ℝ) : ℝ :=
  sin φ / (np.α + cos φ) * v - np.α / (np.α + cos φ) * φ'
/-- Definitional equation for `angVelNondim`. -/
theorem angVelNondim_def (np : NondimParams) (v φ φ' : ℝ) :
    angVelNondim np v φ φ' = sin φ / (np.α + cos φ) * v - np.α / (np.α + cos φ) * φ' := by
  unfold angVelNondim; rfl

/-- Exact equivalence between dimensional `redYawRate` (Eq. (20)) and nondimensional
`angVelNondim` (Eq. (32)) under `t_c = m₁ / c` and length scale `l₁`. -/
theorem redYawRate_eq_angVelNondim (p : TwistcarParams) (np : NondimParams)
    (v vNd φ dφ φ' : ℝ) (hvalid : p.Valid) (hm0 : p.m₀ = 0)
    (hv : v = vNd * p.l₁ / p.charTime) (hdφ : dφ = φ' / p.charTime) (hnp : np = p.toNondimExact) :
    redYawRate p φ ![v, dφ] * p.charTime = angVelNondim np vNd φ φ' := by
  obtain ⟨hl1, _, hm1, _, _, _, _, _, hc⟩ := hvalid
  have hl1_ne : p.l₁ ≠ 0 := ne_of_gt hl1
  have htc_ne : p.charTime ≠ 0 := by
    rw [TwistcarParams.charTime_def, TwistcarParams.mergedM1_def, hm0, add_zero]
    exact div_ne_zero (ne_of_gt hm1) (ne_of_gt hc)
  have hα : np.α = p.l₂ / p.l₁ := by rw [hnp, TwistcarParams.toNondimExact_def]
  rw [redYawRate_def, redS1_def, redS2_def, angVelNondim_def, hα, hv, hdφ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hden : p.l₂ / p.l₁ + cos φ = 0
  · have hden' : p.l₂ + p.l₁ * cos φ = 0 := by
      have := mul_eq_zero_of_right p.l₁ hden; rwa [mul_add, mul_div_cancel₀ _ hl1_ne] at this
    simp [hden, hden']
  · have hden' : p.l₂ + p.l₁ * cos φ ≠ 0 := fun h0 => hden <| by
      have := congrArg (· / p.l₁) h0
      rwa [zero_div, add_div, mul_div_cancel_left₀ _ hl1_ne] at this
    field_simp [hl1_ne, htc_ne, hden, hden']; ring

/-- Leading-order asymptotic orientation angle `θ(t) = -(α / (1 + α)) cos(ω t) ε`
(Section IV-A, Eq. (33)). -/
def symThetaApprox (np : NondimParams) (ε ω t : ℝ) : ℝ := -(np.α / (1 + np.α)) * cos (ω * t) * ε
/-- Definitional equation for `symThetaApprox`. -/
theorem symThetaApprox_def (np : NondimParams) (ε ω t : ℝ) :
    symThetaApprox np ε ω t = -(np.α / (1 + np.α)) * cos (ω * t) * ε := by
  unfold symThetaApprox; rfl

/-- Time derivative of `symThetaApprox`:
`d/dt [-(α / (1 + α)) cos(ω t) ε] = ε (α ω / (α + 1)) sin(ω t)`. -/
theorem symThetaApprox_hasDerivAt (np : NondimParams) (ε ω t : ℝ) :
    HasDerivAt (symThetaApprox np ε ω) (ε * (np.α * ω / (np.α + 1)) * sin (ω * t)) t := by
  have h1 := ((((hasDerivAt_id t).const_mul ω).cos).const_mul (-(np.α / (1 + np.α)))).mul_const ε
    |>.congr_of_eventuallyEq (Eventually.of_forall fun s => symThetaApprox_def np ε ω s)
  refine h1.congr_deriv ?_; simp only [id_eq]; ring

/-- Asymptotic justification of Eq. (33): substituting `v = ε² v₂` and `φ = ε cos(ω t)` into
Eq. (32) matches the time derivative of `symThetaApprox` up to `O(ε³)`. -/
theorem angVelNondim_sym_isBigO (np : NondimParams) (v₂ ω t : ℝ) (hα : np.α + 1 ≠ 0) :
    (fun ε : ℝ => angVelNondim np (ε ^ 2 * v₂) (ε * cos (ω * t)) (-ε * ω * sin (ω * t)) -
      ε * (np.α * ω / (np.α + 1)) * sin (ω * t)) =O[𝓝 0] (fun ε : ℝ => ε ^ 3) := by
  set c := cos (ω * t); set s := sin (ω * t)
  have hd : (fun ε => (np.α + cos (ε * c)) - (np.α + 1)) =O[𝓝 0] (fun ε => ε ^ 2) :=
    (o_cos2 c).congr (fun ε => by ring) (fun _ => rfl)
  have hs1 : (fun ε => sin (ε * c) / (np.α + cos (ε * c))) =O[𝓝 0] (fun ε => ε ^ 1) := by
    simpa [div_eq_mul_inv] using o_mul (o_sin c) (o_inv0 (by decide) hα hd)
  have h2 : (fun ε => -np.α / (np.α + cos (ε * c)) * (-ε * ω * s) -
      ε * (np.α * ω / (np.α + 1)) * s) =O[𝓝 0] (fun ε => ε ^ 3) :=
    (o_mul (o_lin (np.α * ω * s)) (o_inv (by decide) hα hd)).congr
      (fun ε => by rw [div_eq_mul_inv, div_eq_mul_inv]; ring) (fun _ => rfl)
  refine ((o_mul hs1 (o_sq2 v₂)).add h2).congr (fun ε => ?_) (fun _ => rfl)
  rw [angVelNondim_def]; ring

/-- Period average of `symThetaApprox` over `[a, a + 2 π / ω]` (`ω ≠ 0`) vanishes, matching the
zero-mean choice of integration constant in Section IV-A, Eq. (33) (line 346). -/
theorem symThetaApprox_period_avg (np : NondimParams) (ε ω a : ℝ) (hω : ω ≠ 0) :
    (ω / (2 * π)) * ∫ t in a..(a + 2 * π / ω), symThetaApprox np ε ω t = 0 := by
  have hfun : (fun t => symThetaApprox np ε ω t) =
      (fun t => (-(np.α / (1 + np.α)) * ε) * cos (ω * t)) := by
    ext t; rw [symThetaApprox_def]; ring
  have hper : ω * (a + 2 * π / ω) = ω * a + 2 * π := by field_simp [hω]
  have hc : ∫ t in a..(a + 2 * π / ω), cos (ω * t) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left cos hω, integral_cos, hper, Real.sin_add_two_pi,
      sub_self, smul_zero]
  rw [hfun, intervalIntegral.integral_const_mul, hc, mul_zero, mul_zero]

end
end
end Papers.arxiv_2506_19112
