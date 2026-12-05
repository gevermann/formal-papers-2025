module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Araujo, Rafael Filipe, Rafael
   Miyazaki, "A note on the maximum ratio between chromatic number and clique number",
   arXiv:2512.16062v2, https://arxiv.org/abs/2512.16062v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16062.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Binary-Entropy Optimization and GNNW Numerical Bounds for `arXiv:2512.16062v2`

This module formalizes the binary-entropy calculus, critical-point optimization, and numerical
bounds for the diagonal and off-diagonal clique Ramsey growth rates studied in Igor Araujo, Rafael
Filipe, and Rafael Miyazaki, *A note on the maximum ratio between chromatic number and clique
number* (`arXiv:2512.16062v2`), proved under standard Lean axioms (with conditional off-diagonal
corollaries taking `SimpleGraph.GnnwOffDiagonalBoundHypothesis` explicitly).

## Main declarations

- `gnnwSavingConstant`, `gnnwSavingConstant_def`, `gnnwSavingConstant_pos`.
- `binaryEntropyLog2`, `binaryEntropyLog2_def`, `binaryEntropyLog2_eq_binEntropy_div_log_two`,
  `binaryEntropyLog2_zero`, `binaryEntropyLog2_one`, `binaryEntropyLog2_half`,
  `binaryEntropyLog2_one_sub`.
- `ramseyEntropyObj`, `ramseyEntropyObj_def`, `ramseyEntropyObj_eq_binEntropy`,
  `ramseyEntropyObj_pos`.
- `ramseyEntropyCrit`, `ramseyEntropyCrit_def`, `ramseyEntropyCrit_eq_log_div`.
- `logb_two_four_mul_exp_neg_gnnw_sq_lt`.
- `binaryEntropyLog2_le_two_mul_sqrt`, `offDiagRamseyMaxRatio_le_two`,
  `offDiagRamseyLimSup_le_two`.
- `hasDerivAt_ramseyEntropyObj`, `ramseyEntropyCrit_lo_pos`, `ramseyEntropyCrit_hi_neg`,
  `exists_unique_ramseyEntropyCrit_eq_zero`, `exists_ramseyEntropyCrit_eq_zero_and_isMaxOn`,
  `ramseyEntropyObj_sq_lt_of_crit_eq_zero`, `ramseyEntropyObj_sq_lt`,
  `sSup_ramseyEntropyObj_sq_lt`.
- `offDiagRamseyLimSup_le_sSup_ramseyEntropyObj`, `offDiagRamseyLimSup_sq_lt_of_gnnw`.

## Source correspondence

Corresponds to `Max_ratio_v2.tex`:
- Section 3 (Proof of Theorem 1.3): diagonal bound Eq. (10) and numerical estimate `< 3.70831`,
  GNNW off-diagonal bound Eq. (11) with $\delta = 0.14 e^{-1}$, binary-entropy reduction to
  $\varphi(x)$ across $s = o(t)$ and $x \in [\varepsilon, 1 / 2]$, and critical-point optimization
  giving $M^2 < 3.71943$.
-/

public section

open Filter Set SimpleGraph

namespace Papers.arxiv_2512_16062

/-! ### 1. Exact Entropy and Optimization Definitions -/

private lemma binEntropy_eq_sub (x : ℝ) :
    Real.binEntropy x = -x * Real.log x - (1 - x) * Real.log (1 - x) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]; ring

/-- The Gupta–Ndiaye–Norin–Wei off-diagonal exponential saving constant `δ := 0.14 / exp 1`. -/
noncomputable def gnnwSavingConstant : ℝ := 0.14 / Real.exp 1

/-- Definitional equality unfolding `gnnwSavingConstant`. -/
lemma gnnwSavingConstant_def : gnnwSavingConstant = 0.14 / Real.exp 1 := by rfl

/-- Strict positivity of `gnnwSavingConstant`. -/
theorem gnnwSavingConstant_pos : 0 < gnnwSavingConstant := by
  rw [gnnwSavingConstant_def]; positivity

/-- Base-2 binary entropy `H(x) := -x * log₂ x - (1 - x) * log₂ (1 - x)`. -/
noncomputable def binaryEntropyLog2 (x : ℝ) : ℝ :=
  -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x)

/-- Definitional equality unfolding `binaryEntropyLog2`. -/
lemma binaryEntropyLog2_def (x : ℝ) :
    binaryEntropyLog2 x = -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x) := by rfl

/-- Expresses `binaryEntropyLog2 x` as `Real.binEntropy x / Real.log 2`. -/
theorem binaryEntropyLog2_eq_binEntropy_div_log_two (x : ℝ) :
    binaryEntropyLog2 x = Real.binEntropy x / Real.log 2 := by
  rw [binaryEntropyLog2_def, binEntropy_eq_sub, ← Real.log_div_log, ← Real.log_div_log]; ring

/-- At `x = 0`, `binaryEntropyLog2 0 = 0`. -/
@[simp] theorem binaryEntropyLog2_zero : binaryEntropyLog2 0 = 0 := by
  simp [binaryEntropyLog2_eq_binEntropy_div_log_two]

/-- At `x = 1`, `binaryEntropyLog2 1 = 0`. -/
@[simp] theorem binaryEntropyLog2_one : binaryEntropyLog2 1 = 0 := by
  simp [binaryEntropyLog2_eq_binEntropy_div_log_two]

/-- At `x = 1 / 2`, `binaryEntropyLog2 (1 / 2) = 1`. -/
theorem binaryEntropyLog2_half : binaryEntropyLog2 (1 / 2) = 1 := by
  rw [binaryEntropyLog2_eq_binEntropy_div_log_two, one_div, Real.binEntropy_two_inv,
    div_self (Real.log_pos (by norm_num)).ne']

/-- Symmetry of `binaryEntropyLog2` around `1 / 2`. -/
theorem binaryEntropyLog2_one_sub (x : ℝ) : binaryEntropyLog2 (1 - x) = binaryEntropyLog2 x := by
  rw [binaryEntropyLog2_eq_binEntropy_div_log_two, Real.binEntropy_one_sub,
    ← binaryEntropyLog2_eq_binEntropy_div_log_two]

/-- Off-diagonal Ramsey binary-entropy optimization objective
`φ(x) := (binaryEntropyLog2 x - gnnwSavingConstant * x * log₂ (exp 1)) / √(x * (1 - x))`. -/
noncomputable def ramseyEntropyObj (x : ℝ) : ℝ :=
  (binaryEntropyLog2 x - gnnwSavingConstant * x * Real.logb 2 (Real.exp 1)) /
    Real.sqrt (x * (1 - x))

/-- Definitional equality unfolding `ramseyEntropyObj`. -/
lemma ramseyEntropyObj_def (x : ℝ) : ramseyEntropyObj x =
    (binaryEntropyLog2 x - gnnwSavingConstant * x * Real.logb 2 (Real.exp 1)) /
      Real.sqrt (x * (1 - x)) := by rfl

/-- Natural-logarithm representation of `ramseyEntropyObj x` in terms of `Real.binEntropy x`. -/
theorem ramseyEntropyObj_eq_binEntropy (x : ℝ) : ramseyEntropyObj x =
    (Real.binEntropy x - gnnwSavingConstant * x) / (Real.log 2 * Real.sqrt (x * (1 - x))) := by
  rw [ramseyEntropyObj_def, binaryEntropyLog2_eq_binEntropy_div_log_two,
    ← Real.log_div_log (b := 2) (x := Real.exp 1), Real.log_exp]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-- Critical-point numerator
`(1 - x) * log₂ (1 - x) - x * log₂ x - gnnwSavingConstant * x * log₂ (exp 1)` governing the
derivative sign of `ramseyEntropyObj`. -/
noncomputable def ramseyEntropyCrit (x : ℝ) : ℝ :=
  (1 - x) * Real.logb 2 (1 - x) - x * Real.logb 2 x -
    gnnwSavingConstant * x * Real.logb 2 (Real.exp 1)

/-- Definitional equality unfolding `ramseyEntropyCrit`. -/
lemma ramseyEntropyCrit_def (x : ℝ) : ramseyEntropyCrit x =
    (1 - x) * Real.logb 2 (1 - x) - x * Real.logb 2 x -
      gnnwSavingConstant * x * Real.logb 2 (Real.exp 1) := by rfl

/-- Natural-logarithm representation of `ramseyEntropyCrit x`. -/
theorem ramseyEntropyCrit_eq_log_div (x : ℝ) : ramseyEntropyCrit x =
    ((1 - x) * Real.log (1 - x) - x * Real.log x - gnnwSavingConstant * x) / Real.log 2 := by
  rw [ramseyEntropyCrit_def, ← Real.log_div_log, ← Real.log_div_log,
    ← Real.log_div_log (b := 2) (x := Real.exp 1), Real.log_exp]; ring

/-! ### 2. Diagonal Numerical Bound -/

/-- Strict numerical upper bound `(log₂ (4 * exp (-(0.14 / exp 1)))) ^ 2 < 3.70831` on the square
of the Gupta–Ndiaye–Norin–Wei diagonal Ramsey exponent. -/
theorem logb_two_four_mul_exp_neg_gnnw_sq_lt :
    (Real.logb 2 (4 * Real.exp (-(0.14 / Real.exp 1)))) ^ 2 < 3.70831 := by
  have hpos : 0 < Real.logb 2 (4 * Real.exp (-(0.14 / Real.exp 1))) :=
    Real.logb_pos (by norm_num) SimpleGraph.one_lt_four_mul_exp_neg_gnnw
  rw [SimpleGraph.logb_two_four_mul_exp_neg_gnnw] at hpos ⊢
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hprod_lt : Real.exp 1 * Real.log 2 < 2.7182818286 * 0.6931471808 :=
    mul_lt_mul'' Real.exp_one_lt_d9 Real.log_two_lt_d9 he_pos.le hlog2_pos.le
  have hdiv_gt :
      0.14 / (2.7182818286 * 0.6931471808) < 0.14 / Real.exp 1 / Real.log 2 := by
    rw [div_div]
    exact div_lt_div_of_pos_left (by norm_num) (mul_pos he_pos hlog2_pos) hprod_lt
  calc (2 - 0.14 / Real.exp 1 / Real.log 2) ^ 2
      < (2 - 0.14 / (2.7182818286 * 0.6931471808)) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) hpos.le (by decide)
    _ < 3.70831 := by norm_num

/-! ### 3. Calculus Helpers and Sharp Unconditional `δ = 0` Binary-Entropy Bound -/

private lemma le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hnonneg : ∀ x ∈ Ioo a b, 0 ≤ f' x) :
    f a ≤ f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hd x ⟨hx.1.le, hx.2.le⟩)
    have hc0 : 0 ≤ f' c := hnonneg c hc
    rw [hslope, div_nonneg_iff] at hc0
    rcases hc0 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hlt]

private lemma lt_of_hasDerivAt_neg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ Ioo a b, f' x < 0) : f b < f a := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hd x ⟨hx.1.le, hx.2.le⟩)
  have hc0 : f' c < 0 := hneg c hc
  rw [hslope, div_neg_iff] at hc0
  rcases hc0 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hab]

private noncomputable def critLog (c x : ℝ) : ℝ :=
  (1 - x) * Real.log (1 - x) - x * Real.log x - c * x

private lemma continuous_critLog (c : ℝ) : Continuous (critLog c) :=
  ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).sub
    Real.continuous_mul_log).sub (continuous_const.mul continuous_id)

private lemma hasDerivAt_critLog (c : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (critLog c) (-2 - Real.log (x * (1 - x)) - c) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id' x).const_sub 1
  have hd1 : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log (1 - y)) (-Real.log (1 - x) - 1) x :=
    (hsub.fun_mul (hsub.log hx1)).congr_deriv (by field_simp [hx1]; ring)
  exact ((hd1.fun_sub (Real.hasDerivAt_mul_log hx0)).fun_sub
    ((hasDerivAt_id' x).const_mul c)).congr_deriv (by rw [Real.log_mul hx0 hx1]; ring)

private lemma critLog_pos_of_nonneg_right {c b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / 2)
    (hcb : 0 ≤ critLog c b) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) b) : 0 < critLog c x := by
  by_contra! hle
  have hc0 : critLog c 0 = 0 := by simp [critLog]
  have hcont := continuous_critLog c
  obtain ⟨y₁, hy₁, hsl₁⟩ := exists_hasDerivAt_eq_slope (critLog c)
    (fun y ↦ -2 - Real.log (y * (1 - y)) - c) hx.1 hcont.continuousOn
    (fun y hy ↦ hasDerivAt_critLog c ⟨hy.1, hy.2.trans (hx.2.trans_le (by linarith))⟩)
  obtain ⟨y₂, hy₂, hsl₂⟩ := exists_hasDerivAt_eq_slope (critLog c)
    (fun y ↦ -2 - Real.log (y * (1 - y)) - c) hx.2 hcont.continuousOn
    (fun y hy ↦ hasDerivAt_critLog c ⟨hx.1.trans hy.1, hy.2.trans_le (by linarith)⟩)
  have hd₁ : -2 - Real.log (y₁ * (1 - y₁)) - c ≤ 0 := by
    rw [hsl₁, hc0, sub_zero, sub_zero]; exact div_nonpos_of_nonpos_of_nonneg hle hx.1.le
  have hd₂ : 0 ≤ -2 - Real.log (y₂ * (1 - y₂)) - c := by
    rw [hsl₂]; exact div_nonneg (by linarith) (sub_pos.mpr hx.2).le
  have hy_lt : y₁ < y₂ := hy₁.2.trans hy₂.1
  have hy₂_lt : y₂ < 1 / 2 := hy₂.2.trans_le hb1
  have hlog_lt : Real.log (y₁ * (1 - y₁)) < Real.log (y₂ * (1 - y₂)) :=
    Real.log_lt_log (mul_pos hy₁.1 (by linarith)) (by nlinarith [hy₁.1, hy_lt, hy₂_lt])
  linarith

private lemma hasDerivAt_binEntropy_sub_div_sqrt (c : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun y : ℝ ↦ (Real.binEntropy y - c * y) / (Real.log 2 * Real.sqrt (y * (1 - y))))
      (critLog c x / (2 * Real.log 2 * (Real.sqrt (x * (1 - x))) ^ 3)) x := by
  have hprod_pos : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hsqrt_pos : 0 < Real.sqrt (x * (1 - x)) := Real.sqrt_pos.mpr hprod_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd_ent : HasDerivAt Real.binEntropy (Real.log (1 - x) - Real.log x) x := by
    rw [← Real.deriv_binEntropy x]
    exact (Real.differentiableAt_binEntropy hx.1.ne' hx.2.ne).hasDerivAt
  have hd_num := hd_ent.fun_sub ((hasDerivAt_id' x).const_mul c)
  have hd_quad : HasDerivAt (fun y : ℝ ↦ y * (1 - y)) (1 - 2 * x) x :=
    ((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub 1)).congr_deriv (by ring)
  have hd_den := (hd_quad.sqrt hprod_pos.ne').const_mul (Real.log 2)
  refine (hd_num.fun_div hd_den (mul_pos hlog2_pos hsqrt_pos).ne').congr_deriv ?_
  have hsq : Real.sqrt (x * (1 - x)) ^ 2 = x * (1 - x) := Real.sq_sqrt hprod_pos.le
  rw [critLog, binEntropy_eq_sub]
  field_simp [hlog2_pos.ne', hsqrt_pos.ne']
  rw [hsq]; ring

/-- Sharp unconditional upper bound `binaryEntropyLog2 x ≤ 2 * √(x * (1 - x))` for all
`x ∈ [0, 1]`, achieved with equality at `x = 0, 1 / 2, 1`. -/
theorem binaryEntropyLog2_le_two_mul_sqrt {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    binaryEntropyLog2 x ≤ 2 * Real.sqrt (x * (1 - x)) := by
  have hhalf_aux : ∀ y ∈ Icc (0 : ℝ) (1 / 2),
      binaryEntropyLog2 y ≤ 2 * Real.sqrt (y * (1 - y)) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy0
    · simp
    rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
    · rw [binaryEntropyLog2_half, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; norm_num
    · set g : ℝ → ℝ := fun z ↦ binaryEntropyLog2 z / Real.sqrt (z * (1 - z))
      have hg_eq : g = fun z ↦
          (Real.binEntropy z - 0 * z) / (Real.log 2 * Real.sqrt (z * (1 - z))) := by
        ext z; simp [g, binaryEntropyLog2_eq_binEntropy_div_log_two, div_div]
      have hdg : ∀ z ∈ Icc y (1 / 2),
          HasDerivAt g (critLog 0 z / (2 * Real.log 2 * (Real.sqrt (z * (1 - z))) ^ 3)) z := by
        intro z hz; rw [hg_eq]
        exact hasDerivAt_binEntropy_sub_div_sqrt 0 ⟨hy0.trans_le hz.1, hz.2.trans_lt (by norm_num)⟩
      have hcrit_half : 0 ≤ critLog 0 (1 / 2) := by norm_num [critLog]
      have hle_g : g y ≤ g (1 / 2) := le_of_hasDerivAt_nonneg hy_lt.le hdg fun z hz ↦ by
        have hc_pos := critLog_pos_of_nonneg_right (by norm_num) le_rfl hcrit_half
          ⟨hy0.trans hz.1, hz.2⟩
        have hz_pos : 0 < z * (1 - z) := mul_pos (hy0.trans hz.1) (by linarith [hz.2])
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        positivity
      have hg_half : g (1 / 2) = 2 := by
        simp only [g, binaryEntropyLog2_half]
        rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]; norm_num
      rw [hg_half] at hle_g
      exact (div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hy0 (by linarith)))).mp hle_g
  rcases le_or_gt x (1 / 2) with hxh | hxh
  · exact hhalf_aux x ⟨hx.1, hxh⟩
  · have hsym := hhalf_aux (1 - x) ⟨by linarith [hx.2], by linarith⟩
    rwa [binaryEntropyLog2_one_sub, sub_sub_cancel, mul_comm (1 - x) x] at hsym

private lemma sum_mul_sqrt_ratio {s t : ℕ} (ht : 1 ≤ t) :
    ((s + t : ℕ) : ℝ) *
      Real.sqrt (((s : ℝ) / ((s + t : ℕ) : ℝ)) * (1 - (s : ℝ) / ((s + t : ℕ) : ℝ))) =
      Real.sqrt ((s : ℝ) * (t : ℝ)) := by
  set x : ℝ := (s : ℝ) / ((s + t : ℕ) : ℝ)
  have hst_pos : (0 : ℝ) < ((s + t : ℕ) : ℝ) := by positivity
  have h1sub : 1 - x = (t : ℝ) / ((s + t : ℕ) : ℝ) := by
    simp only [x, Nat.cast_add]; field_simp [hst_pos.ne']; ring
  have hmul : x * (1 - x) = ((s : ℝ) * (t : ℝ)) / ((s + t : ℕ) : ℝ) ^ 2 := by
    rw [h1sub]; simp only [x]; ring
  rw [hmul, Real.sqrt_div (by positivity), Real.sqrt_sq hst_pos.le]
  field_simp [hst_pos.ne']

private lemma logb_two_cliqueRamsey_le_mul_binEntropy {s t : ℕ} (hs1 : 1 ≤ s) (ht1 : 1 ≤ t) :
    Real.logb 2 (cliqueRamsey s t : ℝ) ≤
      ((s + t : ℕ) : ℝ) * (Real.binEntropy ((s : ℝ) / ((s + t : ℕ) : ℝ)) / Real.log 2) := by
  have hR_pos : (0 : ℝ) < (cliqueRamsey s t : ℝ) := by
    exact_mod_cast (cliqueRamsey_one_left le_rfl ▸ cliqueRamsey_mono hs1 ht1 : 1 ≤ cliqueRamsey s t)
  exact (Real.logb_le_logb_of_le (by norm_num) hR_pos
    (by exact_mod_cast cliqueRamsey_le_choose_sum_top hs1 ht1)).trans
    (Real.logb_two_choose_le_mul_binEntropy (by omega) (by omega))

/-- Sharp unconditional upper bound `offDiagRamseyMaxRatio t ≤ 2` for every `t : ℕ`. -/
theorem offDiagRamseyMaxRatio_le_two (t : ℕ) : offDiagRamseyMaxRatio t ≤ 2 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · obtain ⟨s, hs1, _, hmax⟩ := exists_le_offDiagRamseyMaxRatio ht
    rw [hmax, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    set x : ℝ := (s : ℝ) / ((s + t : ℕ) : ℝ)
    have hst_pos : (0 : ℝ) < ((s + t : ℕ) : ℝ) := by positivity
    have hx_mem : x ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_right s t) hst_pos.le⟩
    calc Real.logb 2 (cliqueRamsey s t : ℝ)
        ≤ ((s + t : ℕ) : ℝ) * (Real.binEntropy x / Real.log 2) :=
          logb_two_cliqueRamsey_le_mul_binEntropy hs1 ht
      _ = ((s + t : ℕ) : ℝ) * binaryEntropyLog2 x := by
          rw [binaryEntropyLog2_eq_binEntropy_div_log_two]
      _ ≤ ((s + t : ℕ) : ℝ) * (2 * Real.sqrt (x * (1 - x))) :=
          mul_le_mul_of_nonneg_left (binaryEntropyLog2_le_two_mul_sqrt hx_mem) hst_pos.le
      _ = 2 * (((s + t : ℕ) : ℝ) * Real.sqrt (x * (1 - x))) := by ring
      _ = 2 * Real.sqrt ((s : ℝ) * (t : ℝ)) := by rw [sum_mul_sqrt_ratio ht]

/-- Sharp unconditional upper bound `offDiagRamseyLimSup ≤ 2` (`M ≤ 2`). -/
theorem offDiagRamseyLimSup_le_two : offDiagRamseyLimSup ≤ 2 := by
  rw [offDiagRamseyLimSup_def]
  exact Filter.limsup_le_of_le isCoboundedUnder_le_offDiagRamseyMaxRatio
    (Eventually.of_forall offDiagRamseyMaxRatio_le_two)

/-! ### 4. Critical-Point Optimization and Numerical Upper Bound `< 3.71943` -/

/-- Derivative of `ramseyEntropyObj` on `(0, 1)` in terms of `ramseyEntropyCrit`. -/
theorem hasDerivAt_ramseyEntropyObj {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt ramseyEntropyObj
      (ramseyEntropyCrit x / (2 * (Real.sqrt (x * (1 - x))) ^ 3)) x := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [funext ramseyEntropyObj_eq_binEntropy]
  refine (hasDerivAt_binEntropy_sub_div_sqrt gnnwSavingConstant hx).congr_deriv ?_
  rw [ramseyEntropyCrit_eq_log_div, critLog]; field_simp [hlog2]

/-- Strict positivity of `ramseyEntropyObj x` on `(0, 1 / 2]`. -/
theorem ramseyEntropyObj_pos {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) :
    0 < ramseyEntropyObj x := by
  rw [ramseyEntropyObj_eq_binEntropy]
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgnnw_lt : gnnwSavingConstant < 0.07 := by
    rw [gnnwSavingConstant_def, div_lt_iff₀ (Real.exp_pos 1)]; linarith [Real.exp_one_gt_d9]
  have hlogx : Real.log x ≤ -Real.log 2 := by
    simpa [one_div, Real.log_inv] using Real.log_le_log hx.1 hx.2
  have hlog1x : Real.log (1 - x) ≤ 0 := Real.log_nonpos hx1.le (by linarith [hx.1])
  have hnum_pos : 0 < Real.binEntropy x - gnnwSavingConstant * x := by
    rw [binEntropy_eq_sub]; nlinarith [hx.1, Real.log_two_gt_d9]
  exact div_pos hnum_pos (mul_pos hlog2_pos (Real.sqrt_pos.mpr (mul_pos hx.1 hx1)))

private noncomputable def polyLogPlusLo (t : ℝ) : ℝ :=
  t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 - t ^ 6 / 6

private noncomputable def polyLogMinusHi (t : ℝ) : ℝ :=
  -(t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4 + t ^ 5 / 5 + t ^ 6 / 6)

private lemma hasDerivAt_polyLogPlusLo (s : ℝ) :
    HasDerivAt polyLogPlusLo (1 - s + s ^ 2 - s ^ 3 + s ^ 4 - s ^ 5) s := by
  unfold polyLogPlusLo
  exact ((((((hasDerivAt_id' s).fun_sub ((hasDerivAt_pow 2 s).div_const 2)).fun_add
    ((hasDerivAt_pow 3 s).div_const 3)).fun_sub ((hasDerivAt_pow 4 s).div_const 4)).fun_add
    ((hasDerivAt_pow 5 s).div_const 5)).fun_sub
    ((hasDerivAt_pow 6 s).div_const 6)).congr_deriv (by push_cast; ring)

private lemma hasDerivAt_polyLogMinusHi (s : ℝ) :
    HasDerivAt polyLogMinusHi (-(1 + s + s ^ 2 + s ^ 3 + s ^ 4 + s ^ 5)) s := by
  unfold polyLogMinusHi
  exact ((((((hasDerivAt_id' s).fun_add ((hasDerivAt_pow 2 s).div_const 2)).fun_add
    ((hasDerivAt_pow 3 s).div_const 3)).fun_add ((hasDerivAt_pow 4 s).div_const 4)).fun_add
    ((hasDerivAt_pow 5 s).div_const 5)).fun_add
    ((hasDerivAt_pow 6 s).div_const 6)).fun_neg.congr_deriv (by push_cast; ring)

private lemma polyLogPlusLo_le_log_one_add {t : ℝ} (ht : 0 ≤ t) :
    polyLogPlusLo t ≤ Real.log (1 + t) := by
  have hdg : ∀ s ∈ Icc 0 t, HasDerivAt (fun s ↦ Real.log (1 + s) - polyLogPlusLo s)
      (s ^ 6 / (1 + s)) s := fun s hs ↦ by
    have hs1 : 0 < 1 + s := by linarith [hs.1]
    exact ((((hasDerivAt_id' s).const_add 1).log hs1.ne').fun_sub
      (hasDerivAt_polyLogPlusLo s)).congr_deriv (by field_simp [hs1.ne']; ring)
  have h0 := le_of_hasDerivAt_nonneg ht hdg
    (fun s hs ↦ div_nonneg (by positivity) (by linarith [hs.1]))
  simpa [polyLogPlusLo] using h0

private lemma log_one_add_le_polyLogPlusLo_add {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ polyLogPlusLo t + t ^ 7 / 7 := by
  have hdg : ∀ s ∈ Icc 0 t, HasDerivAt (fun s ↦ polyLogPlusLo s + s ^ 7 / 7 - Real.log (1 + s))
      (s ^ 7 / (1 + s)) s := fun s hs ↦ by
    have hs1 : 0 < 1 + s := by linarith [hs.1]
    exact (((hasDerivAt_polyLogPlusLo s).fun_add ((hasDerivAt_pow 7 s).div_const 7)).fun_sub
      (((hasDerivAt_id' s).const_add 1).log hs1.ne')).congr_deriv
      (by push_cast; field_simp [hs1.ne']; ring)
  have h0 := le_of_hasDerivAt_nonneg ht hdg
    (fun s hs ↦ div_nonneg (pow_nonneg hs.1.le 7) (by linarith [hs.1]))
  linarith [show polyLogPlusLo 0 + 0 ^ 7 / 7 - Real.log (1 + 0) = 0 by simp [polyLogPlusLo]]

private lemma log_one_sub_le_polyLogMinusHi {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log (1 - t) ≤ polyLogMinusHi t := by
  have hdg : ∀ s ∈ Icc 0 t, HasDerivAt (fun s ↦ polyLogMinusHi s - Real.log (1 - s))
      (s ^ 6 / (1 - s)) s := fun s hs ↦ by
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    exact ((hasDerivAt_polyLogMinusHi s).fun_sub
      (((hasDerivAt_id' s).const_sub 1).log hs1.ne')).congr_deriv (by field_simp [hs1.ne']; ring)
  have h0 := le_of_hasDerivAt_nonneg ht0 hdg
    (fun s hs ↦ div_nonneg (by positivity) (by linarith [hs.2]))
  simpa [polyLogMinusHi] using h0

private lemma polyLogMinusHi_sub_le_log_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    polyLogMinusHi t - t ^ 7 / (7 * (1 - t)) ≤ Real.log (1 - t) := by
  have ht1_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hdg : ∀ s ∈ Icc 0 t,
      HasDerivAt (fun s ↦ Real.log (1 - s) - (polyLogMinusHi s - s ^ 7 / (7 * (1 - t))))
        (s ^ 6 * (t - s) / ((1 - s) * (1 - t))) s := fun s hs ↦ by
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    exact ((((hasDerivAt_id' s).const_sub 1).log hs1.ne').fun_sub
      ((hasDerivAt_polyLogMinusHi s).fun_sub
        ((hasDerivAt_pow 7 s).div_const (7 * (1 - t))))).congr_deriv
      (by push_cast; field_simp [hs1.ne', ht1_pos.ne']; ring)
  have h0 := le_of_hasDerivAt_nonneg ht0 hdg
    (fun s hs ↦ div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hs.2.le))
      (mul_nonneg (by linarith [hs.2]) ht1_pos.le))
  linarith [show Real.log (1 - 0) - (polyLogMinusHi 0 - 0 ^ 7 / (7 * (1 - t))) = 0 by
    simp [polyLogMinusHi]]

private lemma critLog_eq_symm {c x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) :
    critLog c x = (1 + (1 - 2 * x)) / 2 * Real.log (1 + (1 - 2 * x)) -
      (1 - (1 - 2 * x)) / 2 * Real.log (1 - (1 - 2 * x)) - (1 - 2 * x) * Real.log 2 - c * x := by
  set t : ℝ := 1 - 2 * x
  have ht1 : 0 < 1 - t := by simp only [t]; linarith [hx.1]
  have ht2 : 0 < 1 + t := by simp only [t]; linarith [hx.2]
  rw [critLog, show x = (1 - t) / 2 by simp only [t]; ring,
    show 1 - (1 - t) / 2 = (1 + t) / 2 by ring, Real.log_div ht2.ne' (by norm_num),
    Real.log_div ht1.ne' (by norm_num)]; ring

/-- Strict positivity of `ramseyEntropyCrit` at `4611704 / 10000000`. -/
theorem ramseyEntropyCrit_lo_pos : 0 < ramseyEntropyCrit (4611704 / 10000000) := by
  set x : ℝ := 4611704 / 10000000
  set t : ℝ := 1 - 2 * x
  have hx : x ∈ Ioo (0 : ℝ) (1 / 2) := by constructor <;> norm_num [x]
  have hlp := mul_le_mul_of_nonneg_left (polyLogPlusLo_le_log_one_add (t := t) (by norm_num [t, x]))
    (by norm_num [t, x] : 0 ≤ (1 + t) / 2)
  have hlm := mul_le_mul_of_nonneg_left
    (log_one_sub_le_polyLogMinusHi (t := t) (by norm_num [t, x]) (by norm_num [t, x]))
    (by norm_num [t, x] : 0 ≤ (1 - t) / 2)
  have h3 := mul_lt_mul_of_pos_left Real.log_two_lt_d9 (by norm_num [t, x] : 0 < t)
  have h4 := mul_lt_mul_of_pos_right (gnnwSavingConstant_def ▸
    div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 0.14) (by norm_num) Real.exp_one_gt_d9) hx.1
  rw [ramseyEntropyCrit_eq_log_div, ← critLog]
  refine div_pos ?_ (Real.log_pos (by norm_num))
  rw [critLog_eq_symm hx]
  have hnum : (0 : ℝ) < (1 + t) / 2 * polyLogPlusLo t - (1 - t) / 2 * polyLogMinusHi t -
      t * 0.6931471808 - (0.14 / 2.7182818283) * x := by
    norm_num [t, x, polyLogPlusLo, polyLogMinusHi]
  linarith [show 1 - 2 * x = t from rfl]

/-- Strict negativity of `ramseyEntropyCrit` at `4611705 / 10000000`. -/
theorem ramseyEntropyCrit_hi_neg : ramseyEntropyCrit (4611705 / 10000000) < 0 := by
  set x : ℝ := 4611705 / 10000000
  set t : ℝ := 1 - 2 * x
  have hx : x ∈ Ioo (0 : ℝ) (1 / 2) := by constructor <;> norm_num [x]
  have hlp := mul_le_mul_of_nonneg_left
    (log_one_add_le_polyLogPlusLo_add (t := t) (by norm_num [t, x]))
    (by norm_num [t, x] : 0 ≤ (1 + t) / 2)
  have hlm := mul_le_mul_of_nonneg_left
    (polyLogMinusHi_sub_le_log_one_sub (t := t) (by norm_num [t, x]) (by norm_num [t, x]))
    (by norm_num [t, x] : 0 ≤ (1 - t) / 2)
  have h3 := mul_lt_mul_of_pos_left Real.log_two_gt_d9 (by norm_num [t, x] : 0 < t)
  have h4 := mul_lt_mul_of_pos_right (gnnwSavingConstant_def ▸
    div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 0.14) (Real.exp_pos 1) Real.exp_one_lt_d9) hx.1
  rw [ramseyEntropyCrit_eq_log_div, ← critLog]
  refine div_neg_of_neg_of_pos ?_ (Real.log_pos (by norm_num))
  rw [critLog_eq_symm hx]
  have hnum : (1 + t) / 2 * (polyLogPlusLo t + t ^ 7 / 7) -
      (1 - t) / 2 * (polyLogMinusHi t - t ^ 7 / (7 * (1 - t))) -
      t * 0.6931471803 - (0.14 / 2.7182818286) * x < 0 := by
    norm_num [t, x, polyLogPlusLo, polyLogMinusHi]
  linarith [show 1 - 2 * x = t from rfl]

private lemma ramseyEntropyCrit_eq_fun :
    ramseyEntropyCrit = fun y ↦ critLog gnnwSavingConstant y / Real.log 2 := by
  ext y; rw [ramseyEntropyCrit_eq_log_div, critLog]

private lemma ramseyEntropyCrit_pos_on_Ioc_lo {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) (4611704 / 10000000)) : 0 < ramseyEntropyCrit x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · exact ramseyEntropyCrit_lo_pos
  · have h := ramseyEntropyCrit_lo_pos
    rw [ramseyEntropyCrit_eq_log_div, ← critLog] at h ⊢
    have hlo := (div_pos_iff_of_pos_right (Real.log_pos (by norm_num))).mp h
    exact div_pos (critLog_pos_of_nonneg_right (by norm_num) (by norm_num) hlo.le ⟨hx.1, hlt⟩)
      (Real.log_pos (by norm_num))

private lemma strictAntiOn_ramseyEntropyCrit_quarter_half :
    StrictAntiOn ramseyEntropyCrit (Icc (1 / 4 : ℝ) (1 / 2)) := by
  intro a ha b hb hab
  refine lt_of_hasDerivAt_neg
    (f' := fun x ↦ (-2 - Real.log (x * (1 - x)) - gnnwSavingConstant) / Real.log 2)
    hab (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [ramseyEntropyCrit_eq_fun]
    exact (hasDerivAt_critLog gnnwSavingConstant
      ⟨by linarith [ha.1, hx.1], by linarith [hb.2, hx.2]⟩).div_const (Real.log 2)
  · have hexp_neg2 : Real.exp (-2) < 3 / 16 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num),
        show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_gt_d9]
    have hlog_gt : -2 < Real.log (x * (1 - x)) := by
      simpa using Real.log_lt_log (Real.exp_pos (-2))
        (hexp_neg2.trans (by nlinarith [ha.1, hb.2, hx.1, hx.2]))
    exact div_neg_of_neg_of_pos (by linarith [gnnwSavingConstant_pos]) (Real.log_pos (by norm_num))

private lemma exists_root_ramseyEntropyCrit_in_bracket :
    ∃ x₀ ∈ Ioo (4611704 / 10000000 : ℝ) (4611705 / 10000000),
      ramseyEntropyCrit x₀ = 0 ∧ (∀ y ∈ Ioo (0 : ℝ) x₀, 0 < ramseyEntropyCrit y) ∧
        (∀ y ∈ Ioc x₀ (1 / 2), ramseyEntropyCrit y < 0) := by
  have hcont : Continuous ramseyEntropyCrit :=
    ramseyEntropyCrit_eq_fun ▸ (continuous_critLog gnnwSavingConstant).div_const (Real.log 2)
  obtain ⟨x₀, hx₀, hzero⟩ := intermediate_value_Icc' (by norm_num) hcont.continuousOn
    ⟨ramseyEntropyCrit_hi_neg.le, ramseyEntropyCrit_lo_pos.le⟩
  have hne_a : x₀ ≠ 4611704 / 10000000 := by rintro rfl; exact ramseyEntropyCrit_lo_pos.ne' hzero
  have hne_b : x₀ ≠ 4611705 / 10000000 := by rintro rfl; exact ramseyEntropyCrit_hi_neg.ne hzero
  have hx₀_br : x₀ ∈ Ioo (4611704 / 10000000 : ℝ) (4611705 / 10000000) :=
    ⟨lt_of_le_of_ne hx₀.1 hne_a.symm, lt_of_le_of_ne hx₀.2 hne_b⟩
  have hx₀_q : x₀ ∈ Icc (1 / 4 : ℝ) (1 / 2) := ⟨by linarith [hx₀_br.1], by linarith [hx₀_br.2]⟩
  refine ⟨x₀, hx₀_br, hzero, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rcases le_or_gt y (4611704 / 10000000) with hylo | hygt
    · exact ramseyEntropyCrit_pos_on_Ioc_lo ⟨hy.1, hylo⟩
    · linarith [strictAntiOn_ramseyEntropyCrit_quarter_half
        ⟨by linarith [hygt], by linarith [hy.2, hx₀_br.2]⟩ hx₀_q hy.2]
  · linarith [strictAntiOn_ramseyEntropyCrit_quarter_half hx₀_q
      ⟨by linarith [hx₀_br.1, hy.1], hy.2⟩ hy.1]

/-- Existence and uniqueness of the root of `ramseyEntropyCrit` in `(0, 1 / 2]`. -/
theorem exists_unique_ramseyEntropyCrit_eq_zero :
    ∃! x : ℝ, x ∈ Ioc (0 : ℝ) (1 / 2) ∧ ramseyEntropyCrit x = 0 := by
  obtain ⟨x₀, hx₀, hzero, hpos, hneg⟩ := exists_root_ramseyEntropyCrit_in_bracket
  refine ⟨x₀, ⟨⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩, hzero⟩, fun y ⟨hy_Ioc, hy_zero⟩ ↦ ?_⟩
  rcases lt_trichotomy y x₀ with hlt | rfl | hgt
  · linarith [hpos y ⟨hy_Ioc.1, hlt⟩]
  · rfl
  · linarith [hneg y ⟨hgt, hy_Ioc.2⟩]

/-- Attainment of the global maximum of `ramseyEntropyObj` on `(0, 1 / 2]` at the unique critical
point solving `ramseyEntropyCrit x₀ = 0`. -/
theorem exists_ramseyEntropyCrit_eq_zero_and_isMaxOn :
    ∃ x₀ ∈ Ioc (0 : ℝ) (1 / 2), ramseyEntropyCrit x₀ = 0 ∧
      ∀ x ∈ Ioc (0 : ℝ) (1 / 2), ramseyEntropyObj x ≤ ramseyEntropyObj x₀ := by
  obtain ⟨x₀, hx₀, hzero, hpos, hneg⟩ := exists_root_ramseyEntropyCrit_in_bracket
  have hx₀_Ioc : x₀ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  refine ⟨x₀, hx₀_Ioc, hzero, fun x hx ↦ ?_⟩
  rcases le_or_gt x x₀ with hle | hgt
  · exact le_of_hasDerivAt_nonneg hle
      (fun z hz ↦ hasDerivAt_ramseyEntropyObj ⟨hx.1.trans_le hz.1, by linarith [hz.2, hx₀.2]⟩)
      fun z hz ↦ by
        have hcz := hpos z ⟨hx.1.trans hz.1, hz.2⟩
        have hz_prod : 0 < z * (1 - z) := mul_pos (hx.1.trans hz.1) (by linarith [hz.2, hx₀.2])
        positivity
  · exact (lt_of_hasDerivAt_neg hgt
      (fun z hz ↦ hasDerivAt_ramseyEntropyObj ⟨hx₀_Ioc.1.trans_le hz.1, by linarith [hz.2, hx.2]⟩)
      fun z hz ↦ by
        have hz_prod : 0 < z * (1 - z) := mul_pos (hx₀_Ioc.1.trans hz.1) (by linarith [hz.2, hx.2])
        exact div_neg_of_neg_of_pos (hneg z ⟨hz.1, hz.2.le.trans hx.2⟩) (by positivity)).le

/-- At any critical point `x ∈ (0, 1 / 2]` satisfying `ramseyEntropyCrit x = 0`, one has
`ramseyEntropyObj x ^ 2 < 3.71943`. -/
theorem ramseyEntropyObj_sq_lt_of_crit_eq_zero {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 2))
    (hcrit : ramseyEntropyCrit x = 0) : ramseyEntropyObj x ^ 2 < 3.71943 := by
  obtain ⟨x₀, hx₀_br, hzero₀, _, _⟩ := exists_root_ramseyEntropyCrit_in_bracket
  obtain ⟨_, _, huniq⟩ := exists_unique_ramseyEntropyCrit_eq_zero
  have hx_br : x ∈ Ioo (4611704 / 10000000 : ℝ) (4611705 / 10000000) :=
    ((huniq x ⟨hx, hcrit⟩).trans (huniq x₀ ⟨⟨by linarith [hx₀_br.1], by linarith [hx₀_br.2]⟩,
      hzero₀⟩).symm) ▸ hx₀_br
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcrit_num : (1 - x) * Real.log (1 - x) - x * Real.log x - gnnwSavingConstant * x = 0 := by
    rw [ramseyEntropyCrit_eq_log_div] at hcrit
    exact (div_eq_zero_iff.mp hcrit).resolve_right hlog2_pos.ne'
  have hsq_id : ramseyEntropyObj x ^ 2 =
      4 * ((1 - x) / x) * (-Real.log (1 - x) / Real.log 2) ^ 2 := by
    have hbe : Real.binEntropy x - gnnwSavingConstant * x = -2 * (1 - x) * Real.log (1 - x) := by
      rw [binEntropy_eq_sub]; linarith
    have hsq_rt : Real.sqrt (x * (1 - x)) ^ 2 = x * (1 - x) :=
      Real.sq_sqrt (mul_nonneg hx0.le hx1.le)
    have hrt_ne : Real.sqrt (x * (1 - x)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hx0 hx1)).ne'
    rw [ramseyEntropyObj_eq_binEntropy, hbe]
    field_simp [hlog2_pos.ne', hrt_ne, hx0.ne']
    rw [hsq_rt]; ring
  set x_lo : ℝ := 4611704 / 10000000
  set t_lo : ℝ := 77659 / 1000000
  have hratio_lt : (1 - x) / x < (1 - x_lo) / x_lo := by
    rw [div_lt_div_iff₀ hx0 (by norm_num [x_lo])]; nlinarith [hx_br.1]
  have hneg_log_pos : 0 < -Real.log (1 - x) := neg_pos.mpr (Real.log_neg hx1 (by linarith))
  have hneg_log_lt : -Real.log (1 - x) < 0.6931471808 - polyLogPlusLo t_lo := by
    have hlt_arg : (1 + t_lo) / 2 < 1 - x := by
      linarith [hx_br.2, show t_lo = 77659 / 1000000 from rfl]
    have h1 := Real.log_lt_log (by norm_num [t_lo]) hlt_arg
    rw [Real.log_div (by norm_num [t_lo]) (by norm_num)] at h1
    linarith [polyLogPlusLo_le_log_one_add (by norm_num [t_lo] : 0 ≤ t_lo), Real.log_two_lt_d9]
  have hdiv_log_lt :
      -Real.log (1 - x) / Real.log 2 < (0.6931471808 - polyLogPlusLo t_lo) / 0.6931471803 :=
    (div_lt_div_of_pos_right hneg_log_lt hlog2_pos).trans
      (div_lt_div_of_pos_left (hneg_log_pos.trans hneg_log_lt) (by norm_num) Real.log_two_gt_d9)
  have hsq_log_lt :=
    pow_lt_pow_left₀ hdiv_log_lt (div_pos hneg_log_pos hlog2_pos).le (by decide : 2 ≠ 0)
  rw [hsq_id]
  calc 4 * ((1 - x) / x) * (-Real.log (1 - x) / Real.log 2) ^ 2
      < 4 * ((1 - x_lo) / x_lo) * ((0.6931471808 - polyLogPlusLo t_lo) / 0.6931471803) ^ 2 :=
        mul_lt_mul'' (by linarith) hsq_log_lt (by positivity) (by positivity)
    _ < 3.71943 := by norm_num [x_lo, t_lo, polyLogPlusLo]

/-- Pointwise numerical bound `ramseyEntropyObj x ^ 2 < 3.71943` for all `x ∈ (0, 1 / 2]`. -/
theorem ramseyEntropyObj_sq_lt {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) :
    ramseyEntropyObj x ^ 2 < 3.71943 := by
  obtain ⟨x₀, hx₀, hcrit₀, hmax⟩ := exists_ramseyEntropyCrit_eq_zero_and_isMaxOn
  exact (pow_le_pow_left₀ (ramseyEntropyObj_pos hx).le (hmax x hx) 2).trans_lt
    (ramseyEntropyObj_sq_lt_of_crit_eq_zero hx₀ hcrit₀)

private lemma bddAbove_ramseyEntropyObj_Ioc :
    BddAbove (ramseyEntropyObj '' Ioc (0 : ℝ) (1 / 2)) := by
  obtain ⟨x₀, _, _, hmax⟩ := exists_ramseyEntropyCrit_eq_zero_and_isMaxOn
  exact ⟨ramseyEntropyObj x₀, by rintro _ ⟨x, hx, rfl⟩; exact hmax x hx⟩

/-- Numerical bound `(sSup (ramseyEntropyObj '' (0, 1 / 2])) ^ 2 < 3.71943` on the supremum of
`ramseyEntropyObj` over `(0, 1 / 2]`. -/
theorem sSup_ramseyEntropyObj_sq_lt :
    (sSup (ramseyEntropyObj '' Ioc (0 : ℝ) (1 / 2))) ^ 2 < 3.71943 := by
  obtain ⟨x₀, hx₀, hcrit₀, hmax⟩ := exists_ramseyEntropyCrit_eq_zero_and_isMaxOn
  have hsup_eq : sSup (ramseyEntropyObj '' Ioc (0 : ℝ) (1 / 2)) = ramseyEntropyObj x₀ :=
    le_antisymm (csSup_le ⟨ramseyEntropyObj x₀, ⟨x₀, hx₀, rfl⟩⟩
      (by rintro _ ⟨x, hx, rfl⟩; exact hmax x hx))
      (le_csSup bddAbove_ramseyEntropyObj_Ioc ⟨x₀, hx₀, rfl⟩)
  rw [hsup_eq]
  exact ramseyEntropyObj_sq_lt_of_crit_eq_zero hx₀ hcrit₀

/-! ### 5. GNNW Off-Diagonal Asymptotic Bound on `M` -/

private lemma binEntropy_div_sqrt_le_one_of_small {x : ℝ}
    (hx0 : 0 < x) (hx_sm : x ≤ 1 / 10000) :
    Real.binEntropy x / (Real.log 2 * Real.sqrt (x * (1 - x))) ≤ 1 := by
  set q : ℝ := Real.sqrt (Real.sqrt x)
  have hrx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hq_pos : 0 < q := Real.sqrt_pos.mpr hrx_pos
  have hq_sq : q ^ 2 = Real.sqrt x := Real.sq_sqrt hrx_pos.le
  have hq_pow4 : q ^ 4 = x := by
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, hq_sq, Real.sq_sqrt hx0.le]
  have hq_le : q ≤ 1 / 10 := by
    have h1 : Real.sqrt x ≤ 1 / 100 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
    exact (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have hlog_x : -(x * Real.log x) ≤ 4 * q ^ 3 := by
    have hlog_q : -Real.log x = 4 * Real.log q⁻¹ := by
      rw [← hq_pow4, Real.log_pow, Real.log_inv]; push_cast; ring
    have hle_inv : Real.log q⁻¹ ≤ q⁻¹ := by
      linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hq_pos)]
    calc -(x * Real.log x) = q ^ 4 * (4 * Real.log q⁻¹) := by
          rw [neg_mul_eq_mul_neg, hlog_q, ← hq_pow4]
      _ ≤ q ^ 4 * (4 * q⁻¹) := by gcongr
      _ = 4 * q ^ 3 := by field_simp [hq_pos.ne']
  have hx1_pos : 0 < 1 - x := by linarith
  have hlog_1x : -((1 - x) * Real.log (1 - x)) ≤ q ^ 4 := by
    have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx1_pos)
    calc -((1 - x) * Real.log (1 - x)) = (1 - x) * Real.log (1 - x)⁻¹ := by
          rw [Real.log_inv]; ring
      _ ≤ (1 - x) * ((1 - x)⁻¹ - 1) := mul_le_mul_of_nonneg_left h2 hx1_pos.le
      _ = q ^ 4 := by field_simp [hx1_pos.ne']; linarith [hq_pow4]
  have hbe_le : Real.binEntropy x ≤ 0.41 * q ^ 2 := by
    rw [binEntropy_eq_sub]; nlinarith [sq_nonneg q, hq_pos, hq_le, hlog_x, hlog_1x]
  have hsqrt_1x : (3 / 4 : ℝ) ≤ Real.sqrt (1 - x) :=
    (Real.le_sqrt (by norm_num) hx1_pos.le).mpr (by linarith)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hden_ge : 0.5175 * q ^ 2 ≤ Real.log 2 * Real.sqrt (x * (1 - x)) := by
    rw [Real.sqrt_mul hx0.le, ← hq_sq]
    linarith [mul_le_mul hlog2_gt.le (mul_le_mul_of_nonneg_left hsqrt_1x (sq_nonneg q))
      (by positivity) (Real.log_pos (by norm_num)).le]
  rw [div_le_one (by linarith [show 0 < 0.5175 * q ^ 2 by positivity])]; linarith

/-- Under `SimpleGraph.GnnwOffDiagonalBoundHypothesis`, the asymptotic off-diagonal Ramsey growth
rate `offDiagRamseyLimSup` is bounded above by `sSup (ramseyEntropyObj '' (0, 1 / 2])`. -/
theorem offDiagRamseyLimSup_le_sSup_ramseyEntropyObj
    (hgnnw : SimpleGraph.GnnwOffDiagonalBoundHypothesis) :
    offDiagRamseyLimSup ≤ sSup (ramseyEntropyObj '' Ioc (0 : ℝ) (1 / 2)) := by
  set μ : ℝ := sSup (ramseyEntropyObj '' Ioc (0 : ℝ) (1 / 2))
  have hμ_gt_one : 1 < μ := by
    refine lt_of_lt_of_le ?_ (le_csSup bddAbove_ramseyEntropyObj_Ioc ⟨1 / 2, ⟨by norm_num, le_rfl⟩,
      rfl⟩)
    rw [ramseyEntropyObj_eq_binEntropy,
      show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), one_div, Real.binEntropy_two_inv]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hgnnw_lt : gnnwSavingConstant < 0.07 := by
      rw [gnnwSavingConstant_def, div_lt_iff₀ (Real.exp_pos 1)]; linarith [Real.exp_one_gt_d9]
    rw [lt_div_iff₀ (by positivity)]; linarith [Real.log_two_gt_d9]
  obtain ⟨err, herr, hlogR⟩ := hgnnw.logb_two_cliqueRamsey_le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [offDiagRamseyLimSup_def]
  refine Filter.limsup_le_of_le isCoboundedUnder_le_offDiagRamseyMaxRatio ?_
  filter_upwards [eventually_ge_atTop 1, herr.bound (show 0 < ε / 100 by positivity)] with t ht hbd
  obtain ⟨s, hs1, hst, hmax⟩ := exists_le_offDiagRamseyMaxRatio ht
  rw [hmax]
  set x : ℝ := (s : ℝ) / ((s + t : ℕ) : ℝ)
  have hst_pos : (0 : ℝ) < ((s + t : ℕ) : ℝ) := by positivity
  have hx0 : 0 < x := by positivity
  have hx_half : x ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hst_pos (by norm_num)]
    have hle : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    push_cast; linarith
  have hsqrt_prod := sum_mul_sqrt_ratio (s := s) ht
  have hsqrt_st_pos : 0 < Real.sqrt ((s : ℝ) * (t : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  rcases le_or_gt x (1 / 10000) with hx_sm | hx_lg
  · have hsmall : Real.logb 2 (cliqueRamsey s t : ℝ) / Real.sqrt ((s : ℝ) * (t : ℝ)) ≤ 1 := by
      calc Real.logb 2 (cliqueRamsey s t : ℝ) / Real.sqrt ((s : ℝ) * (t : ℝ))
          ≤ (((s + t : ℕ) : ℝ) * (Real.binEntropy x / Real.log 2)) /
              (((s + t : ℕ) : ℝ) * Real.sqrt (x * (1 - x))) := by
            rw [hsqrt_prod]
            exact div_le_div_of_nonneg_right (logb_two_cliqueRamsey_le_mul_binEntropy hs1 ht)
              hsqrt_st_pos.le
        _ = Real.binEntropy x / (Real.log 2 * Real.sqrt (x * (1 - x))) := by
            field_simp [hst_pos.ne']
        _ ≤ 1 := binEntropy_div_sqrt_le_one_of_small hx0 hx_sm
    linarith
  · have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have herr_le : |err t| ≤ ε / 100 * (t : ℝ) := by
      simpa [Real.norm_eq_abs, abs_of_pos ht_pos] using hbd
    have hsqrt_ge : (t : ℝ) / 100 ≤ Real.sqrt ((s : ℝ) * (t : ℝ)) := by
      rw [div_lt_div_iff₀ (by norm_num) hst_pos] at hx_lg; push_cast at hx_lg
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by nlinarith)
    have hch_le := Real.logb_two_choose_le_mul_binEntropy (n := s + t) (k := s) (by omega)
      (by omega)
    have hs_eq : (s : ℝ) = ((s + t : ℕ) : ℝ) * x := by simp only [x]; field_simp [hst_pos.ne']
    have hmain_le : Real.logb 2 (cliqueRamsey s t : ℝ) ≤
        ramseyEntropyObj x * Real.sqrt ((s : ℝ) * (t : ℝ)) + |err t| := by
      calc Real.logb 2 (cliqueRamsey s t : ℝ)
          ≤ ((s + t : ℕ) : ℝ) * (Real.binEntropy x / Real.log 2) -
              gnnwSavingConstant / Real.log 2 * (((s + t : ℕ) : ℝ) * x) + |err t| := by
            rw [← hs_eq, gnnwSavingConstant_def]
            linarith [hlogR hs1 hst, hch_le, le_abs_self (err t)]
        _ = ramseyEntropyObj x * (((s + t : ℕ) : ℝ) * Real.sqrt (x * (1 - x))) + |err t| := by
            rw [ramseyEntropyObj_eq_binEntropy]
            have hsqrt_x_ne : Real.sqrt (x * (1 - x)) ≠ 0 :=
              (Real.sqrt_pos.mpr (mul_pos hx0 (by linarith))).ne'
            have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
            field_simp [hsqrt_x_ne, hlog2_ne]
        _ = ramseyEntropyObj x * Real.sqrt ((s : ℝ) * (t : ℝ)) + |err t| := by rw [hsqrt_prod]
    have hobj_le_μ : ramseyEntropyObj x ≤ μ :=
      le_csSup bddAbove_ramseyEntropyObj_Ioc ⟨x, ⟨hx0, hx_half⟩, rfl⟩
    have herr_div_le : |err t| / Real.sqrt ((s : ℝ) * (t : ℝ)) ≤ ε :=
      (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hsqrt_ge).trans
        ((div_le_div_of_nonneg_right herr_le (by positivity)).trans
          (by field_simp [ht_pos.ne']; rfl))
    calc Real.logb 2 (cliqueRamsey s t : ℝ) / Real.sqrt ((s : ℝ) * (t : ℝ))
        ≤ (ramseyEntropyObj x * Real.sqrt ((s : ℝ) * (t : ℝ)) + |err t|) /
            Real.sqrt ((s : ℝ) * (t : ℝ)) :=
          div_le_div_of_nonneg_right hmain_le hsqrt_st_pos.le
      _ = ramseyEntropyObj x + |err t| / Real.sqrt ((s : ℝ) * (t : ℝ)) := by
          rw [add_div, mul_div_cancel_right₀ _ hsqrt_st_pos.ne']
      _ ≤ μ + ε := add_le_add hobj_le_μ herr_div_le

/-- Under `SimpleGraph.GnnwOffDiagonalBoundHypothesis`, the square of the asymptotic off-diagonal
Ramsey growth rate satisfies `offDiagRamseyLimSup ^ 2 < 3.71943` (`M ^ 2 < 3.71943`). -/
theorem offDiagRamseyLimSup_sq_lt_of_gnnw
    (hgnnw : SimpleGraph.GnnwOffDiagonalBoundHypothesis) :
    offDiagRamseyLimSup ^ 2 < 3.71943 := by
  have hM_nonneg : 0 ≤ offDiagRamseyLimSup := by linarith [half_le_offDiagRamseyLimSup]
  exact (pow_le_pow_left₀ hM_nonneg (offDiagRamseyLimSup_le_sSup_ramseyEntropyObj hgnnw)
    2).trans_lt sSup_ramseyEntropyObj_sq_lt

end Papers.arxiv_2512_16062
