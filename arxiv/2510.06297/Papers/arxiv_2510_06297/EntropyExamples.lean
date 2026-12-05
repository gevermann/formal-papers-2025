module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Chen, J. W. Sanders, "Consciousness
   As Entropy Reduction (Short Version)", arXiv:2510.06297 (v1),
   https://arxiv.org/abs/2510.06297. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06297.Entropy

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worked Entropy Calculations and Prohibited-Subset Integration Rule Examples

Concrete `ExamplePattern` Shannon entropy calculations, channel-marginal verifications,
three-decimal entropy enclosures (`main.tex:147-150`), and the prohibited-subset refusal entropy
rule example ("seeing a `house` leads to feeling `big`", `main.tex:153-154`) for the Consciousness
as Entropy Reduction (CER) model of Yifeng Chen and J. W. Sanders (`arXiv:2510.06297v1`), proved
under standard Lean axioms.

## Main declarations

- **Worked two-channel Shannon entropy and correlation bounds**: `shannonEntropy_visionDist`,
  `shannonEntropy_prodDist_vision_feel`, `correlatedVisionFeel_map_fst`,
  `correlatedVisionFeel_map_snd`, `channelMarginal_correlatedVisionFeel2_zero`,
  `channelMarginal_correlatedVisionFeel2_one`, `shannonEntropy_correlatedVisionFeel2`,
  `shannonEntropy_correlatedVisionFeel_lt`, `shannonEntropy_feelDist_bounds`,
  `shannonEntropy_prodDist_vision_feel_bounds`, and `shannonEntropy_correlatedVisionFeel_bounds`.
- **Prohibited-subset integration rule example (`main.tex:153-154`)**:
  `houseLeadsToBigProhibited`, `houseLeadsToBigProhibited_def`, `mem_houseLeadsToBigProhibited`,
  `refusalEntropy_houseLeadsToBigProhibited_eq_zero_of_allowed`, and
  `refusalEntropy_houseLeadsToBigProhibited_pos_of_prohibited`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2510_06297

open Convexity

/-! ### 1. Worked two-channel Shannon entropy and correlation bounds -/

private lemma sum_examplePattern_local (g : ExamplePattern → ℝ) :
    ∑ p : ExamplePattern, g p =
      g .void + g .house + g .face + g .small + g .big := by
  have huniv :
      (Finset.univ : Finset ExamplePattern) = {.void, .house, .face, .small, .big} := by
    ext p
    cases p <;> simp
  rw [huniv]
  simp [add_assoc]

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

private lemma log_two_ne_zero : Real.log 2 ≠ 0 := log_two_pos.ne'

/-- The worked single-channel distribution `visionDist` has Shannon entropy equal to $1$ bit. -/
theorem shannonEntropy_visionDist : shannonEntropy visionDist = 1 := by
  rw [shannonEntropy_eq_sum_mul_logb, sum_examplePattern_local]
  simp only [visionDist_weights_apply, zero_mul, zero_add, add_zero]
  have h2 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  rw [h2, Real.logb_self_eq_one one_lt_two]
  norm_num

/-- For the unintegrated product `prodDist visionDist feelDist`, Shannon entropy equals
$1 + \mathbf{H}(\mathit{feel})$. -/
theorem shannonEntropy_prodDist_vision_feel :
    shannonEntropy (prodDist visionDist feelDist) = 1 + shannonEntropy feelDist := by
  rw [shannonEntropy_prodDist, shannonEntropy_visionDist]

/-- First-channel marginal of `correlatedVisionFeel` equals `visionDist`. -/
theorem correlatedVisionFeel_map_fst :
    correlatedVisionFeel.map Prod.fst = visionDist := by
  ext p
  rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp_rw [Finsupp.single_apply, Fintype.sum_prod_type, sum_examplePattern_local]
  cases p <;> simp <;> norm_num

/-- Second-channel marginal of `correlatedVisionFeel` equals `feelDist`. -/
theorem correlatedVisionFeel_map_snd :
    correlatedVisionFeel.map Prod.snd = feelDist := by
  ext q
  rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp_rw [Finsupp.single_apply, Fintype.sum_prod_type, sum_examplePattern_local]
  cases q <;> simp <;> norm_num

/-- Channel-$0$ marginal of `correlatedVisionFeel2` equals `visionDist`. -/
theorem channelMarginal_correlatedVisionFeel2_zero :
    channelMarginal correlatedVisionFeel2 0 = visionDist := by
  ext p
  rw [channelMarginal_weights_apply,
    ← (finTwoArrowEquiv ExamplePattern).symm.sum_comp
      (fun r ↦ if r 0 = p then correlatedVisionFeel2.weights r else 0)]
  simp only [finTwoArrowEquiv_symm_apply, Fin.isValue, Matrix.cons_val_zero,
    correlatedVisionFeel2_weights_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Fintype.sum_prod_type]
  simp_rw [sum_examplePattern_local]
  cases p <;> simp <;> norm_num

/-- Channel-$1$ marginal of `correlatedVisionFeel2` equals `feelDist`. -/
theorem channelMarginal_correlatedVisionFeel2_one :
    channelMarginal correlatedVisionFeel2 1 = feelDist := by
  ext q
  rw [channelMarginal_weights_apply,
    ← (finTwoArrowEquiv ExamplePattern).symm.sum_comp
      (fun r ↦ if r 1 = q then correlatedVisionFeel2.weights r else 0)]
  simp only [finTwoArrowEquiv_symm_apply, Fin.isValue, Matrix.cons_val_zero,
    correlatedVisionFeel2_weights_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Fintype.sum_prod_type]
  simp_rw [sum_examplePattern_local]
  cases q <;> simp <;> norm_num

/-- The indexed two-channel representation `correlatedVisionFeel2` has the same Shannon entropy
as `correlatedVisionFeel`. -/
@[simp]
theorem shannonEntropy_correlatedVisionFeel2 :
    shannonEntropy correlatedVisionFeel2 = shannonEntropy correlatedVisionFeel := by
  rw [shannonEntropy_eq_sum_negMulLog_div, shannonEntropy_eq_sum_negMulLog_div]
  congr 1
  rw [← (finTwoArrowEquiv ExamplePattern).symm.sum_comp
    (fun r ↦ Real.negMulLog (correlatedVisionFeel2.weights r))]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  simp

private lemma shannonEntropy_feelDist_eq_log :
    shannonEntropy feelDist =
      ((10 : ℝ) * Real.log 10 - 7 * Real.log 7 - 3 * Real.log 3) / (10 * Real.log 2) := by
  rw [shannonEntropy_eq_sum_mul_logb, sum_examplePattern_local]
  simp only [feelDist_weights_apply, zero_mul, zero_add]
  simp_rw [← Real.log_div_log]
  have hd7 : (1 : ℝ) / (7 / 10) = 10 / 7 := by norm_num
  have hd3 : (1 : ℝ) / (3 / 10) = 10 / 3 := by norm_num
  rw [hd7, hd3, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num)]
  field_simp [log_two_ne_zero]
  ring

private lemma shannonEntropy_correlatedVisionFeel_eq_log :
    shannonEntropy correlatedVisionFeel =
      ((10 : ℝ) * Real.log 10 - 3 * Real.log 3 - 10 * Real.log 2) / (10 * Real.log 2) := by
  rw [shannonEntropy_eq_sum_mul_logb, Fintype.sum_prod_type]
  simp_rw [sum_examplePattern_local]
  simp only [correlatedVisionFeel_weights_apply, zero_mul, zero_add, add_zero]
  simp_rw [← Real.log_div_log]
  have hc3 : (1 : ℝ) / (3 / 10) = 10 / 3 := by norm_num
  have hc2 : (1 : ℝ) / (2 / 10) = 10 / 2 := by norm_num
  have hc4 : (1 : ℝ) / (4 / 10) = 10 / 4 := by norm_num
  have hc1 : (1 : ℝ) / (1 / 10) = 10 := by norm_num
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have h4eq : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4eq, Real.log_pow]
    norm_num
  rw [hc3, hc2, hc4, hc1, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num), h4]
  field_simp [log_two_ne_zero]
  ring

/-- Inter-channel correlation strictly lowers Shannon entropy: `correlatedVisionFeel` has strictly
smaller Shannon entropy than the unintegrated product `prodDist visionDist feelDist`. -/
theorem shannonEntropy_correlatedVisionFeel_lt :
    shannonEntropy correlatedVisionFeel < shannonEntropy (prodDist visionDist feelDist) := by
  rw [shannonEntropy_prodDist_vision_feel, shannonEntropy_feelDist_eq_log,
    shannonEntropy_correlatedVisionFeel_eq_log]
  have hpow : (7 : ℝ) * Real.log 7 < 20 * Real.log 2 := by
    have hlt_pow : (7 : ℝ) ^ (7 : ℕ) < (2 : ℝ) ^ (20 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by norm_num) hlt_pow
    simpa [Real.log_pow] using hlog
  have hden : (0 : ℝ) < 10 * Real.log 2 := mul_pos (by norm_num) log_two_pos
  have hrew :
      (1 : ℝ) + (10 * Real.log 10 - 7 * Real.log 7 - 3 * Real.log 3) / (10 * Real.log 2) =
        (10 * Real.log 2 + 10 * Real.log 10 - 7 * Real.log 7 - 3 * Real.log 3) /
          (10 * Real.log 2) := by
    field_simp [log_two_ne_zero]
    ring
  rw [hrew]
  exact div_lt_div_of_pos_right (by linarith) hden

/-- Three-decimal-place enclosure $0.881 < \mathbf{H}(\mathit{feel}) < 0.882$ for the worked
single-channel distribution `feelDist`. -/
theorem shannonEntropy_feelDist_bounds :
    (881 : ℝ) / 1000 < shannonEntropy feelDist ∧ shannonEntropy feelDist < 882 / 1000 := by
  rw [shannonEntropy_feelDist_eq_log]
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hden : (0 : ℝ) < 10 * Real.log 2 := mul_pos (by norm_num) log_two_pos
  have hlow : (700 : ℝ) * Real.log 7 + 300 * Real.log 3 <
      119 * Real.log 2 + 1000 * Real.log 5 := by
    have hlt : ((7 : ℝ) ^ (7 : ℕ)) ^ (100 : ℕ) * ((3 : ℝ) ^ (3 : ℕ)) ^ (100 : ℕ) <
        2 ^ (119 : ℕ) * ((5 : ℝ) ^ (10 : ℕ)) ^ (100 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hlt
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hlog
    simp only [Real.log_pow, Nat.cast_ofNat] at hlog
    linarith
  have hhigh : (118 : ℝ) * Real.log 2 + 1000 * Real.log 5 <
      700 * Real.log 7 + 300 * Real.log 3 := by
    have hlt : (2 : ℝ) ^ (118 : ℕ) * ((5 : ℝ) ^ (10 : ℕ)) ^ (100 : ℕ) <
        ((7 : ℝ) ^ (7 : ℕ)) ^ (100 : ℕ) * ((3 : ℝ) ^ (3 : ℕ)) ^ (100 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hlt
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hlog
    simp only [Real.log_pow, Nat.cast_ofNat] at hlog
    linarith
  rw [lt_div_iff₀ hden, div_lt_iff₀ hden, h10]
  exact ⟨by linarith, by linarith⟩

/-- Three-decimal-place enclosure $1.881 < \mathbf{H}(\mathit{vision} \times \mathit{feel}) <
1.882$ for the unintegrated worked two-channel product. -/
theorem shannonEntropy_prodDist_vision_feel_bounds :
    (1881 : ℝ) / 1000 < shannonEntropy (prodDist visionDist feelDist) ∧
      shannonEntropy (prodDist visionDist feelDist) < 1882 / 1000 := by
  rw [shannonEntropy_prodDist_vision_feel]
  obtain ⟨hl, hu⟩ := shannonEntropy_feelDist_bounds
  exact ⟨by linarith, by linarith⟩

/-- Three-decimal-place enclosure $1.846 < \mathbf{H}(\mathit{correlatedVisionFeel}) < 1.847$ for
the correlated worked two-channel distribution. -/
theorem shannonEntropy_correlatedVisionFeel_bounds :
    (1846 : ℝ) / 1000 < shannonEntropy correlatedVisionFeel ∧
      shannonEntropy correlatedVisionFeel < 1847 / 1000 := by
  rw [shannonEntropy_correlatedVisionFeel_eq_log]
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hden : (0 : ℝ) < 10 * Real.log 2 := mul_pos (by norm_num) log_two_pos
  have hlow : (1846 : ℝ) * Real.log 2 + 300 * Real.log 3 < 1000 * Real.log 5 := by
    have hlt :
        ((2 : ℝ) ^ (92 : ℕ)) ^ (20 : ℕ) * 2 ^ (6 : ℕ) * ((3 : ℝ) ^ (15 : ℕ)) ^ (20 : ℕ) <
          ((5 : ℝ) ^ (50 : ℕ)) ^ (20 : ℕ) := by
      norm_num
    have hlog := Real.log_lt_log (by positivity) hlt
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hlog
    simp only [Real.log_pow, Nat.cast_ofNat] at hlog
    linarith
  have hhigh : (1000 : ℝ) * Real.log 5 < 1847 * Real.log 2 + 300 * Real.log 3 := by
    have hlt : ((5 : ℝ) ^ (50 : ℕ)) ^ (20 : ℕ) <
        ((2 : ℝ) ^ (92 : ℕ)) ^ (20 : ℕ) * 2 ^ (7 : ℕ) * ((3 : ℝ) ^ (15 : ℕ)) ^ (20 : ℕ) := by
      norm_num
    have hlog := Real.log_lt_log (by positivity) hlt
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at hlog
    simp only [Real.log_pow, Nat.cast_ofNat] at hlog
    linarith
  rw [lt_div_iff₀ hden, div_lt_iff₀ hden, h10]
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Prohibited-subset integration rule example (`main.tex:153-154`) -/

/-- Prohibited scenario subset $\{(\mathtt{house}, p) \mid p \neq \mathtt{big}\}$ encoding the
integration rule that seeing `house` leads to feeling `big` (`main.tex:153-154`). -/
def houseLeadsToBigProhibited : Finset (ExamplePattern × ExamplePattern) :=
  Finset.univ.filter fun pq ↦ pq.1 = .house ∧ pq.2 ≠ .big

/-- Defining filter formula for `houseLeadsToBigProhibited`. -/
theorem houseLeadsToBigProhibited_def :
    houseLeadsToBigProhibited =
      Finset.univ.filter fun pq : ExamplePattern × ExamplePattern ↦
        pq.1 = .house ∧ pq.2 ≠ .big := by
  rfl

/-- Membership characterization of `houseLeadsToBigProhibited`. -/
@[simp, grind =]
theorem mem_houseLeadsToBigProhibited (pq : ExamplePattern × ExamplePattern) :
    pq ∈ houseLeadsToBigProhibited ↔ pq.1 = .house ∧ pq.2 ≠ .big := by
  simp [houseLeadsToBigProhibited]

/-- For every allowed scenario `StdSimplex.single (.face, p)` or `StdSimplex.single (.house, .big)`,
the prohibited-subset refusal entropy $R(x_{\{(\mathtt{house}, q) \mid q \neq \mathtt{big}\}})$
vanishes. -/
theorem refusalEntropy_houseLeadsToBigProhibited_eq_zero_of_allowed
    {x : StdSimplex ℝ (ExamplePattern × ExamplePattern)}
    (hx : (∃ p : ExamplePattern, x = StdSimplex.single (.face, p)) ∨
      x = StdSimplex.single (.house, .big)) :
    refusalEntropy (subsetProb x houseLeadsToBigProhibited) = 0 := by
  rcases hx with ⟨p, rfl⟩ | rfl
  · exact refusalEntropy_subsetProb_single_of_notMem (by simp)
  · exact refusalEntropy_subsetProb_single_of_notMem (by simp)

/-- For every prohibited scenario `StdSimplex.single (.house, p)` with `p ≠ .big`, the
prohibited-subset refusal entropy $R(x_{\{(\mathtt{house}, q) \mid q \neq \mathtt{big}\}})$ is
strictly positive. -/
theorem refusalEntropy_houseLeadsToBigProhibited_pos_of_prohibited
    {p : ExamplePattern} (hp : p ≠ .big) :
    0 < refusalEntropy
      (subsetProb (StdSimplex.single (.house, p)) houseLeadsToBigProhibited) := by
  rw [refusalEntropy_subsetProb_single_of_mem (by simp [hp])]
  exact Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)

end Papers.arxiv_2510_06297
