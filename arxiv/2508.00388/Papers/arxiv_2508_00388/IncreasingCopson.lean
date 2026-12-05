module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikram Das, Atanu Manna, "An improved
   Copson inequality", arXiv:2508.00388, https://arxiv.org/abs/2508.00388. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00388.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Improved Discrete Copson Inequalities for Increasing Weights $q_n = n$ and $q_n = n^3$

This module formalizes Section 3.2 of Bikram Das and Atanu Manna, *An improved Copson inequality*
(`arXiv:2508.00388`), establishing strict improvements of the discrete Copson inequality for the
increasing weight sequences $q_n = n$ and $q_n = n^3$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_00388.linear_third_deriv_domination`: Lemma 3.5 (`\ref{17/50}`),
  third-derivative exponent domination on $x \in [0, 1/2]$ for $\alpha \in [17/50, 1)$.
* `Papers.arxiv_2508_00388.linearCopsonWeight_gt_of_Ico_17_50`: Lemma 3.6 (`\ref{W-grater}`),
  pointwise strict lower bound on $w_n(n, S)$ for $\alpha \in [17/50, 1)$.
* `Papers.arxiv_2508_00388.linearCopsonWeight_gt`: full-range extension of Lemma 3.6 to all
  $\alpha \in [0, 1)$ and $n \geq 1$.
* `Papers.arxiv_2508_00388.improved_linear_copson_le` and
  `Papers.arxiv_2508_00388.improved_linear_copson`: Theorem 3.4 (`\ref{COP-n}`), improved discrete
  Copson inequality for $q_n = n$ and $\alpha \in [0, 1)$.
* `Papers.arxiv_2508_00388.cubicCopsonWeight_gt`: Lemma 3.8 (`\ref{W-gater for n^3}`), pointwise
  strict lower bound on $\hat{w}_n(n^3, S)$ for $\alpha \in [0, 1/2]$.
* `Papers.arxiv_2508_00388.improved_cubic_copson_le` and
  `Papers.arxiv_2508_00388.improved_cubic_copson`: Theorem 3.7 (`\ref{COP-n3}`), improved discrete
  Copson inequality for $q_n = n^3$ and $\alpha \in [0, 1/2]$.

## Source correspondence

* Section 3.2.1 (`q_n = n`):
  * Lemma 3.5 (`\label{17/50}`, `\ref{17/50inq}`): `linear_third_deriv_domination`.
  * Lemma 3.6: `linearCopsonWeight_gt_of_Ico_17_50`, extended to $[0, 1)$ by
    `linearCopsonWeight_gt`.
  * Theorem 3.4 (`\label{COP-n}`, `\ref{COP-ninq}`): `improved_linear_copson_le`,
    `improved_linear_copson`.
* Section 3.2.2 (`q_n = n^3`):
  * Lemma 3.8: `cubicCopsonWeight_gt`.
  * Theorem 3.7 (`\label{COP-n3}`, `\ref{COP-n3inqimp}`): `improved_cubic_copson_le`,
    `improved_cubic_copson`.

## Formalization Notes

* In Section 3.2.1, Theorem 3.4 (`\ref{COP-n}`) is stated for $\alpha \in [0, 1)$, whereas Lemma
  3.5 and Lemma 3.6 restrict to $\alpha \in [17/50, 1)$. Here `linearCopsonWeight_gt` extends the
  pointwise weight lower bound to all $\alpha \in [0, 1)$, completing Theorem 3.4 on its full
  stated range.
* In Section 3.2.2, the auxiliary display for $V(n)$ in the proof of Lemma 3.8
  (`\ref{W-gater for n^3}`) contains a typographical exponent $(1 + 2/n)^\alpha$ in place of
  $(1 + 2/n)^{2\alpha}$ (compare the definition of $\hat{w}_n(n^3, S)$ in Theorem 3.7 and $V(x)$
  immediately below it).
-/

public section

namespace Papers.arxiv_2508_00388

open Real

/-! ### Elementary calculus helpers -/

private lemma hasDerivAt_one_add_rpow (p : ℝ) {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt (fun t ↦ (1 + t) ^ p) (p * (1 + x) ^ (p - 1)) x := by
  have h1 : HasDerivAt (fun t ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
  have h2 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).comp x h1
  convert h2 using 1
  · rfl
  · ring

private lemma hasDerivAt_one_sub_rpow (p : ℝ) {x : ℝ} (hx : 0 < 1 - x) :
    HasDerivAt (fun t ↦ (1 - t) ^ p) (-p * (1 - x) ^ (p - 1)) x := by
  have h1 : HasDerivAt (fun t ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have h2 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).comp x h1
  convert h2 using 1
  · rfl
  · ring

private lemma hasDerivAt_one_add_two_rpow (p : ℝ) {x : ℝ} (hx : 0 < 1 + 2 * x) :
    HasDerivAt (fun t ↦ (1 + 2 * t) ^ p) (2 * p * (1 + 2 * x) ^ (p - 1)) x := by
  have h1 : HasDerivAt (fun t ↦ 1 + 2 * t) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul 2).const_add 1
  have h2 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).comp x h1
  convert h2 using 1
  · rfl
  · ring

private lemma hasDerivAt_const_rpow_comp {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} {f' α : ℝ}
    (hf : HasDerivAt f f' α) :
    HasDerivAt (fun t ↦ a ^ f t) (a ^ f α * Real.log a * f') α := by
  have heq : (fun t ↦ a ^ f t) = Real.exp ∘ fun t ↦ Real.log a * f t := by
    ext t
    exact Real.rpow_def_of_pos ha (f t)
  rw [heq]
  have h := (Real.hasDerivAt_exp (Real.log a * f α)).comp α (hf.const_mul (Real.log a))
  convert h using 1
  rw [← Real.rpow_def_of_pos ha (f α)]
  ring

private lemma hasDerivAt_log_linear (a b : ℝ) {x : ℝ} (hx : 0 < a + b * x) :
    HasDerivAt (fun t ↦ Real.log (a + b * t)) (b / (a + b * x)) x := by
  have h1 : HasDerivAt (fun t ↦ a + b * t) b x := by
    simpa using ((hasDerivAt_id x).const_mul b).const_add a
  have h2 : HasDerivAt (Real.log ∘ fun t ↦ a + b * t) ((a + b * x)⁻¹ * b) x :=
    (Real.hasDerivAt_log hx.ne').comp x h1
  convert h2 using 1
  · rfl
  · ring

/-! ### Section 3.2.1: Improved Copson inequality for $q_n = n$ -/

private noncomputable def linearDomLogDiff (x α : ℝ) : ℝ :=
  Real.log ((8 * α * (2 - α)) / ((3 - α) * (1 + α))) - ((1 - α) / 2) * Real.log (1 + 2 * x)

private noncomputable def linearDomEndpoint (α : ℝ) : ℝ :=
  Real.log (8 * α) + Real.log (2 - α) - Real.log (3 - α) - Real.log (1 + α) -
    ((1 - α) / 2) * Real.log 2

private lemma hasDerivAt_linearDomLogDiff {x α : ℝ} (hx : -1 / 2 < x) :
    HasDerivAt (fun t ↦ linearDomLogDiff t α) (-((1 - α) / (1 + 2 * x))) x := by
  have hpos : 0 < 1 + 2 * x := by linarith
  have hlog := hasDerivAt_log_linear 1 2 hpos
  unfold linearDomLogDiff
  convert (hlog.const_mul ((1 - α) / 2)).const_sub _ using 1
  field_simp [hpos.ne']

private lemma hasDerivAt_linearDomEndpoint {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt linearDomEndpoint
      (6 * (1 - α) / (α * (1 + α) * (2 - α) * (3 - α)) + Real.log 2 / 2) α := by
  have h1 : HasDerivAt (fun t ↦ Real.log (8 * t)) (8 / (8 * α)) α := by
    simpa using hasDerivAt_log_linear 0 8 (by linarith [hα.1])
  have h2 : HasDerivAt (fun t ↦ Real.log (2 - t)) (-1 / (2 - α)) α := by
    simpa [sub_eq_add_neg] using hasDerivAt_log_linear 2 (-1) (by linarith [hα.2])
  have h3 : HasDerivAt (fun t ↦ Real.log (3 - t)) (-1 / (3 - α)) α := by
    simpa [sub_eq_add_neg] using hasDerivAt_log_linear 3 (-1) (by linarith [hα.2])
  have h4 : HasDerivAt (fun t ↦ Real.log (1 + t)) (1 / (1 + α)) α := by
    simpa using hasDerivAt_log_linear 1 1 (by linarith [hα.1])
  have h5 : HasDerivAt (fun t ↦ ((1 - t) / 2) * Real.log 2) ((-1 / 2) * Real.log 2) α := by
    have hlin : HasDerivAt (fun t ↦ (1 - t) / 2) (-1 / 2) α := by
      simpa using ((hasDerivAt_id α).const_sub 1).div_const 2
    simpa using hlin.mul_const (Real.log 2)
  unfold linearDomEndpoint
  convert (((h1.add h2).sub h3).sub h4).sub h5 using 1
  have ha0 : α ≠ 0 := hα.1.ne'
  have ha1 : 1 + α ≠ 0 := by linarith [hα.1]
  have ha2 : 2 - α ≠ 0 := by linarith [hα.2]
  have ha3 : 3 - α ≠ 0 := by linarith [hα.2]
  field_simp [ha0, ha1, ha2, ha3]
  ring

private lemma linearDomEndpoint_at_17_50_pos : 0 < linearDomEndpoint (17 / 50) := by
  unfold linearDomEndpoint
  have h1 : Real.log (8 * (17 / 50 : ℝ)) + Real.log (2 - 17 / 50) -
      Real.log (3 - 17 / 50) - Real.log (1 + 17 / 50) = Real.log (11288 / 8911) := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_div (by norm_num) (by norm_num),
      ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [h1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2 : ℝ) < (11288 / 8911 : ℝ) ^ (3 : ℕ) := by norm_num
  have hlog3 : Real.log 2 < 3 * Real.log (11288 / 8911) := by
    have hlp : ((3 : ℕ) : ℝ) * Real.log (11288 / 8911) =
        Real.log ((11288 / 8911 : ℝ) ^ (3 : ℕ)) := (Real.log_pow _ 3).symm
    have hlt := Real.log_lt_log (by norm_num) hpow
    norm_num at hlp
    linarith
  linarith

private lemma linearDomEndpoint_pos {α : ℝ} (hα : α ∈ Set.Ico (17 / 50 : ℝ) 1) :
    0 < linearDomEndpoint α := by
  rcases eq_or_lt_of_le hα.1 with rfl | hlt
  · exact linearDomEndpoint_at_17_50_pos
  · have hmono : StrictMonoOn linearDomEndpoint (Set.Icc (17 / 50 : ℝ) α) := by
      refine strictMonoOn_Icc_of_hasDerivAt_pos
        (fun t ht ↦ hasDerivAt_linearDomEndpoint ⟨by linarith [ht.1], by linarith [ht.2, hα.2]⟩)
        (fun t ht ↦ ?_)
      have ht0 : 0 < t := by linarith [ht.1]
      have ht1 : t < 1 := by linarith [ht.2, hα.2]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hfrac : 0 < 6 * (1 - t) / (t * (1 + t) * (2 - t) * (3 - t)) := by
        have : 0 < 1 - t := by linarith
        have : 0 < 1 + t := by linarith
        have : 0 < 2 - t := by linarith
        have : 0 < 3 - t := by linarith
        positivity
      linarith
    have hle := hmono (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt
    linarith [linearDomEndpoint_at_17_50_pos]

/-- Lemma 3.5 (`\ref{17/50}` / `\ref{17/50inq}`): for $\alpha \in [17/50, 1)$ and $x \in [0, 1/2]$,
$$(3 - \alpha)(1 - \alpha^2)(1 + 2x)^{(\alpha - 5)/2} <
  8\alpha(1 - \alpha)(2 - \alpha)(1 + 2x)^{\alpha - 3}.$$ -/
theorem linear_third_deriv_domination {α : ℝ} (hα : α ∈ Set.Ico (17 / 50 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (3 - α) * (1 - α ^ 2) * (1 + 2 * x) ^ ((α - 5) / 2) <
      8 * α * (1 - α) * (2 - α) * (1 + 2 * x) ^ (α - 3) := by
  have ha0 : 0 < α := by linarith [hα.1]
  have ha1 : 0 < 1 - α := by linarith [hα.2]
  have ha2 : 0 < 2 - α := by linarith [hα.2]
  have ha3 : 0 < 3 - α := by linarith [hα.2]
  have ha_p1 : 0 < 1 + α := by linarith
  have hx_pos : 0 < 1 + 2 * x := by linarith [hx.1]
  have hP_half : linearDomLogDiff (1 / 2) α = linearDomEndpoint α := by
    unfold linearDomLogDiff linearDomEndpoint
    have hnum : 1 + 2 * (1 / 2 : ℝ) = 2 := by norm_num
    rw [hnum, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul ha3.ne' ha_p1.ne']
    ring
  have hP_pos : 0 < linearDomLogDiff x α := by
    have hanti : StrictMonoOn (fun t ↦ -linearDomLogDiff t α) (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine strictMonoOn_Icc_of_hasDerivAt_pos
        (fun t ht ↦ (hasDerivAt_linearDomLogDiff (by linarith [ht.1])).neg)
        (fun t ht ↦ ?_)
      have ht_pos : 0 < 1 + 2 * t := by linarith [ht.1]
      have : 0 < (1 - α) / (1 + 2 * t) := div_pos ha1 ht_pos
      linarith
    have hge : linearDomLogDiff (1 / 2) α ≤ linearDomLogDiff x α := by
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact le_rfl
      · have h := hanti hx (Set.right_mem_Icc.mpr (by norm_num)) hlt
        linarith
    linarith [linearDomEndpoint_pos hα, hP_half]
  have hlog_lt :
      Real.log ((3 - α) * (1 - α ^ 2) * (1 + 2 * x) ^ ((α - 5) / 2)) <
        Real.log (8 * α * (1 - α) * (2 - α) * (1 + 2 * x) ^ (α - 3)) := by
    have h1 : 1 - α ^ 2 = (1 - α) * (1 + α) := by ring
    have hlhs :
        Real.log ((3 - α) * (1 - α ^ 2) * (1 + 2 * x) ^ ((α - 5) / 2)) =
          Real.log ((3 - α) * (1 + α)) + Real.log (1 - α) +
            ((α - 5) / 2) * Real.log (1 + 2 * x) := by
      rw [h1, Real.log_mul (by positivity) (rpow_pos_of_pos hx_pos _).ne',
        Real.log_rpow hx_pos]
      have hprod : (3 - α) * ((1 - α) * (1 + α)) = ((3 - α) * (1 + α)) * (1 - α) := by ring
      rw [hprod, Real.log_mul (by positivity) ha1.ne']
    have hrhs :
        Real.log (8 * α * (1 - α) * (2 - α) * (1 + 2 * x) ^ (α - 3)) =
          Real.log (8 * α * (2 - α)) + Real.log (1 - α) +
            (α - 3) * Real.log (1 + 2 * x) := by
      rw [Real.log_mul (by positivity) (rpow_pos_of_pos hx_pos _).ne',
        Real.log_rpow hx_pos]
      have hprod : 8 * α * (1 - α) * (2 - α) = (8 * α * (2 - α)) * (1 - α) := by ring
      rw [hprod, Real.log_mul (by positivity) ha1.ne']
    rw [hlhs, hrhs]
    unfold linearDomLogDiff at hP_pos
    rw [Real.log_div (by positivity) (by positivity)] at hP_pos
    linarith
  have hA_pos : 0 < (3 - α) * (1 - α ^ 2) * (1 + 2 * x) ^ ((α - 5) / 2) := by
    have : 0 < 1 - α ^ 2 := by nlinarith
    positivity
  have hB_pos : 0 < 8 * α * (1 - α) * (2 - α) * (1 + 2 * x) ^ (α - 3) := by positivity
  exact (Real.log_lt_log_iff hA_pos hB_pos).mp hlog_lt

private noncomputable def linearBoundaryT (α : ℝ) : ℝ :=
  1 + (3 ^ α - 3 ^ ((α + 1) / 2)) / 2 - (α - 1) ^ 2 / 4

private lemma hasDerivAt_linearBoundaryT (α : ℝ) :
    HasDerivAt linearBoundaryT
      ((1 - α) / 2 + (3 : ℝ) ^ α * (Real.log 3 / 4) * (2 - (3 : ℝ) ^ ((1 - α) / 2))) α := by
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have hd1 : HasDerivAt (fun t : ℝ ↦ (3 : ℝ) ^ t) ((3 : ℝ) ^ α * Real.log 3 * 1) α :=
    hasDerivAt_const_rpow_comp h3pos (hasDerivAt_id α)
  have hd2 : HasDerivAt (fun t : ℝ ↦ (3 : ℝ) ^ ((t + 1) / 2))
      ((3 : ℝ) ^ ((α + 1) / 2) * Real.log 3 * (1 / 2)) α := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (t + 1) / 2) (1 / 2) α := by
      simpa using ((hasDerivAt_id α).add_const 1).div_const 2
    exact hasDerivAt_const_rpow_comp h3pos hlin
  have hd3 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2 / 4) ((α - 1) / 2) α := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t - 1) 1 α := by simpa using (hasDerivAt_id α).sub_const 1
    convert ((hlin.pow 2).div_const 4) using 1
    ring
  unfold linearBoundaryT
  convert (((hd1.sub hd2).div_const 2).const_add 1).sub hd3 using 1
  have hsplit : (3 : ℝ) ^ ((α + 1) / 2) = (3 : ℝ) ^ α * (3 : ℝ) ^ ((1 - α) / 2) := by
    rw [← Real.rpow_add h3pos]
    congr 1
    ring
  rw [hsplit]
  ring

private lemma linearBoundaryT_pos {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    0 < linearBoundaryT α := by
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have hT0 : 0 < linearBoundaryT 0 := by
    unfold linearBoundaryT
    norm_num
    have hpow : (3 : ℝ) ^ (1 / 2 : ℝ) < 5 / 2 := by
      have hsq : ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) < (5 / 2 : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul h3pos.le]
        norm_num
      nlinarith [rpow_nonneg h3pos.le (1 / 2 : ℝ)]
    linarith
  rcases eq_or_lt_of_le hα.1 with rfl | hlt
  · exact hT0
  · have hmono : StrictMonoOn linearBoundaryT (Set.Icc (0 : ℝ) α) := by
      refine strictMonoOn_Icc_of_hasDerivAt_pos
        (fun t _ ↦ hasDerivAt_linearBoundaryT t)
        (fun t ht ↦ ?_)
      have ht1 : t < 1 := by linarith [ht.2, hα.2]
      have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hpow_lt : (3 : ℝ) ^ ((1 - t) / 2) < 2 := by
        have hle : (3 : ℝ) ^ ((1 - t) / 2) ≤ (3 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [ht.1])
        have hsq : ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) < (2 : ℝ) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast ((3 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul h3pos.le]
          norm_num
        nlinarith [rpow_nonneg h3pos.le (1 / 2 : ℝ)]
      have hterm1 : 0 < (1 - t) / 2 := by linarith
      have hterm2 : 0 < (3 : ℝ) ^ t * (Real.log 3 / 4) * (2 - (3 : ℝ) ^ ((1 - t) / 2)) := by
        have : 0 < 2 - (3 : ℝ) ^ ((1 - t) / 2) := by linarith
        positivity
      linarith
    have hle := hmono (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt
    linarith

private noncomputable def linearAuxN (α x : ℝ) : ℝ :=
  x + 1 + (1 + 2 * x) ^ α - (1 - x) ^ ((1 - α) / 2) * (1 + x) ^ ((1 + α) / 2) -
    (1 + 2 * x) ^ ((1 + α) / 2) - (1 - α) ^ 2 * x ^ 2 * (1 + x) ^ (-1 : ℝ)

private noncomputable def linearAuxN' (α x : ℝ) : ℝ :=
  1 + 2 * α * (1 + 2 * x) ^ (α - 1) +
    ((1 - α) / 2) * (1 - x) ^ ((-1 - α) / 2) * (1 + x) ^ ((1 + α) / 2) -
    ((1 + α) / 2) * (1 - x) ^ ((1 - α) / 2) * (1 + x) ^ ((α - 1) / 2) -
    (1 + α) * (1 + 2 * x) ^ ((α - 1) / 2) +
    (1 - α) ^ 2 * x ^ 2 * (1 + x) ^ (-2 : ℝ) - 2 * (1 - α) ^ 2 * x * (1 + x) ^ (-1 : ℝ)

private noncomputable def linearAuxN'' (α x : ℝ) : ℝ :=
  ((1 - α ^ 2) / 4) * (1 - x) ^ ((-3 - α) / 2) * (1 + x) ^ ((1 + α) / 2) +
    ((1 - α ^ 2) / 2) * (1 - x) ^ ((-1 - α) / 2) * (1 + x) ^ ((α - 1) / 2) +
    ((1 - α ^ 2) / 4) * (1 - x) ^ ((1 - α) / 2) * (1 + x) ^ ((α - 3) / 2) +
    (1 - α ^ 2) * (1 + 2 * x) ^ ((α - 3) / 2) - 4 * α * (1 - α) * (1 + 2 * x) ^ (α - 2) -
    2 * (1 - α) ^ 2 * (1 + x) ^ (-1 : ℝ) + 4 * (1 - α) ^ 2 * x * (1 + x) ^ (-2 : ℝ) -
    2 * (1 - α) ^ 2 * x ^ 2 * (1 + x) ^ (-3 : ℝ)

private noncomputable def linearAuxN''' (α x : ℝ) : ℝ :=
  (1 - α ^ 2) * (1 - x) ^ ((-α - 5) / 2) * (1 + x) ^ ((α - 5) / 2) * (α + 3 * x) +
    6 * (1 - α) ^ 2 * (1 + x) ^ (-4 : ℝ) +
    8 * α * (1 - α) * (2 - α) * (1 + 2 * x) ^ (α - 3) -
    (3 - α) * (1 - α ^ 2) * (1 + 2 * x) ^ ((α - 5) / 2)

private lemma hasDerivAt_linearAuxN {α x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasDerivAt (linearAuxN α) (linearAuxN' α x) x := by
  have h1m : 0 < 1 - x := by linarith [hx.2]
  have h1p : 0 < 1 + x := by linarith [hx.1]
  have h12 : 0 < 1 + 2 * x := by linarith [hx.1]
  have hd_lin : HasDerivAt (fun t ↦ t + 1) 1 x := (hasDerivAt_id x).add_const 1
  have hd_p1 := hasDerivAt_one_add_two_rpow α h12
  have hd_a := hasDerivAt_one_sub_rpow ((1 - α) / 2) h1m
  have hd_b := hasDerivAt_one_add_rpow ((1 + α) / 2) h1p
  have hd_p2 := hasDerivAt_one_add_two_rpow ((1 + α) / 2) h12
  have hd_rat := (((hasDerivAt_id x).pow 2).const_mul ((1 - α) ^ 2)).mul
    (hasDerivAt_one_add_rpow (-1 : ℝ) h1p)
  unfold linearAuxN linearAuxN'
  convert (((hd_lin.add hd_p1).sub (hd_a.mul hd_b)).sub hd_p2).sub hd_rat using 1
  · rfl
  · have he1 : (1 - α) / 2 - 1 = (-1 - α) / 2 := by ring
    have he2 : (1 + α) / 2 - 1 = (α - 1) / 2 := by ring
    have he3 : (-1 : ℝ) - 1 = -2 := by norm_num
    rw [he1, he2, he3]
    simp only [id_eq, Pi.pow_apply]
    ring

private lemma hasDerivAt_linearAuxN' {α x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasDerivAt (linearAuxN' α) (linearAuxN'' α x) x := by
  have h1m : 0 < 1 - x := by linarith [hx.2]
  have h1p : 0 < 1 + x := by linarith [hx.1]
  have h12 : 0 < 1 + 2 * x := by linarith [hx.1]
  have hd1 := (hasDerivAt_one_add_two_rpow (α - 1) h12).const_mul (2 * α)
  have hd2 := ((hasDerivAt_one_sub_rpow ((-1 - α) / 2) h1m).const_mul ((1 - α) / 2)).mul
    (hasDerivAt_one_add_rpow ((1 + α) / 2) h1p)
  have hd3 := ((hasDerivAt_one_sub_rpow ((1 - α) / 2) h1m).const_mul ((1 + α) / 2)).mul
    (hasDerivAt_one_add_rpow ((α - 1) / 2) h1p)
  have hd4 := (hasDerivAt_one_add_two_rpow ((α - 1) / 2) h12).const_mul (1 + α)
  have hd5 := (((hasDerivAt_id x).pow 2).const_mul ((1 - α) ^ 2)).mul
    (hasDerivAt_one_add_rpow (-2 : ℝ) h1p)
  have hd6 := ((hasDerivAt_id x).const_mul (2 * (1 - α) ^ 2)).mul
    (hasDerivAt_one_add_rpow (-1 : ℝ) h1p)
  unfold linearAuxN' linearAuxN''
  convert (((((hd1.const_add 1).add hd2).sub hd3).sub hd4).add hd5).sub hd6 using 1
  · rfl
  · have he1 : (-1 - α) / 2 - 1 = (-3 - α) / 2 := by ring
    have he2 : (1 + α) / 2 - 1 = (α - 1) / 2 := by ring
    have he3 : (1 - α) / 2 - 1 = (-1 - α) / 2 := by ring
    have he4 : (α - 1) / 2 - 1 = (α - 3) / 2 := by ring
    have he5 : (-2 : ℝ) - 1 = -3 := by norm_num
    have he6 : (-1 : ℝ) - 1 = -2 := by norm_num
    rw [he1, he2, he3, he4, he5, he6]
    simp only [id_eq, Pi.pow_apply]
    ring

private lemma hasDerivAt_linearAuxN'' {α x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasDerivAt (linearAuxN'' α) (linearAuxN''' α x) x := by
  have h1m : 0 < 1 - x := by linarith [hx.2]
  have h1p : 0 < 1 + x := by linarith [hx.1]
  have h12 : 0 < 1 + 2 * x := by linarith [hx.1]
  have hd1 := ((hasDerivAt_one_sub_rpow ((-3 - α) / 2) h1m).const_mul ((1 - α ^ 2) / 4)).mul
    (hasDerivAt_one_add_rpow ((1 + α) / 2) h1p)
  have hd2 := ((hasDerivAt_one_sub_rpow ((-1 - α) / 2) h1m).const_mul ((1 - α ^ 2) / 2)).mul
    (hasDerivAt_one_add_rpow ((α - 1) / 2) h1p)
  have hd3 := ((hasDerivAt_one_sub_rpow ((1 - α) / 2) h1m).const_mul ((1 - α ^ 2) / 4)).mul
    (hasDerivAt_one_add_rpow ((α - 3) / 2) h1p)
  have hd4 := (hasDerivAt_one_add_two_rpow ((α - 3) / 2) h12).const_mul (1 - α ^ 2)
  have hd5 := (hasDerivAt_one_add_two_rpow (α - 2) h12).const_mul (4 * α * (1 - α))
  have hd6 := (hasDerivAt_one_add_rpow (-1 : ℝ) h1p).const_mul (2 * (1 - α) ^ 2)
  have hd7 := ((hasDerivAt_id x).const_mul (4 * (1 - α) ^ 2)).mul
    (hasDerivAt_one_add_rpow (-2 : ℝ) h1p)
  have hd8 := (((hasDerivAt_id x).pow 2).const_mul (2 * (1 - α) ^ 2)).mul
    (hasDerivAt_one_add_rpow (-3 : ℝ) h1p)
  unfold linearAuxN'' linearAuxN'''
  convert (((((((hd1.add hd2).add hd3).add hd4).sub hd5).sub hd6).add hd7).sub hd8) using 1
  · rfl
  · have he1 : (-3 - α) / 2 - 1 = (-α - 5) / 2 := by ring
    have he2 : (1 + α) / 2 - 1 = (α - 1) / 2 := by ring
    have he3 : (-1 - α) / 2 - 1 = (-3 - α) / 2 := by ring
    have he4 : (α - 1) / 2 - 1 = (α - 3) / 2 := by ring
    have he5 : (1 - α) / 2 - 1 = (-1 - α) / 2 := by ring
    have he6 : (α - 3) / 2 - 1 = (α - 5) / 2 := by ring
    have he7 : (-1 : ℝ) - 1 = -2 := by norm_num
    have he8 : (-2 : ℝ) - 1 = -3 := by norm_num
    have he9 : (-3 : ℝ) - 1 = -4 := by norm_num
    rw [he1, he2, he3, he4, he5, he6, he7, he8, he9]
    have hs0 : (1 + x) ^ ((1 + α) / 2) = (1 + x) ^ ((α - 5) / 2) * (1 + x) ^ (3 : ℕ) := by
      conv_lhs =>
        rw [show (1 + α) / 2 = (α - 5) / 2 + ((3 : ℕ) : ℝ) by ring, Real.rpow_add h1p,
          Real.rpow_natCast]
    have hs5 : (1 - x) ^ ((1 - α) / 2) = (1 - x) ^ ((-α - 5) / 2) * (1 - x) ^ (3 : ℕ) := by
      conv_lhs =>
        rw [show (1 - α) / 2 = (-α - 5) / 2 + ((3 : ℕ) : ℝ) by ring, Real.rpow_add h1m,
          Real.rpow_natCast]
    have hs1 : (1 - x) ^ ((-3 - α) / 2) = (1 - x) ^ ((-α - 5) / 2) * (1 - x) := by
      conv_lhs =>
        rw [show (-3 - α) / 2 = (-α - 5) / 2 + 1 by ring, Real.rpow_add h1m, Real.rpow_one]
    have hs2 : (1 - x) ^ ((-1 - α) / 2) = (1 - x) ^ ((-α - 5) / 2) * (1 - x) ^ 2 := by
      conv_lhs =>
        rw [show (-1 - α) / 2 = (-α - 5) / 2 + 2 by ring, Real.rpow_add h1m, Real.rpow_two]
    have hs3 : (1 + x) ^ ((α - 1) / 2) = (1 + x) ^ ((α - 5) / 2) * (1 + x) ^ 2 := by
      conv_lhs =>
        rw [show (α - 1) / 2 = (α - 5) / 2 + 2 by ring, Real.rpow_add h1p, Real.rpow_two]
    have hs4 : (1 + x) ^ ((α - 3) / 2) = (1 + x) ^ ((α - 5) / 2) * (1 + x) := by
      conv_lhs => rw [show (α - 3) / 2 = (α - 5) / 2 + 1 by ring, Real.rpow_add h1p, Real.rpow_one]
    have hp2 : (1 + x) ^ (-2 : ℝ) = (1 + x) ^ (-4 : ℝ) * (1 + x) ^ 2 := by
      conv_lhs => rw [show (-2 : ℝ) = -4 + 2 by norm_num, Real.rpow_add h1p, Real.rpow_two]
    have hp3 : (1 + x) ^ (-3 : ℝ) = (1 + x) ^ (-4 : ℝ) * (1 + x) := by
      conv_lhs => rw [show (-3 : ℝ) = -4 + 1 by norm_num, Real.rpow_add h1p, Real.rpow_one]
    rw [hs0, hs5, hs1, hs2, hs3, hs4, hp2, hp3]
    simp only [id_eq, Pi.pow_apply]
    ring

private lemma linearAuxN'''_pos {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 0 < linearAuxN''' α x := by
  have ha1 : 0 < 1 - α := by linarith [hα.2]
  have ha2 : 0 < 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  have h1m : 0 < 1 - x := by linarith [hx.2]
  have h1p : 0 < 1 + x := by linarith [hx.1]
  have h12 : 0 < 1 + 2 * x := by linarith [hx.1]
  have hterm1 :
      0 < (1 - α ^ 2) * (1 - x) ^ ((-α - 5) / 2) * (1 + x) ^ ((α - 5) / 2) * (α + 3 * x) := by
    have : 0 < α + 3 * x := by linarith [hα.1, hx.1]
    positivity
  unfold linearAuxN'''
  by_cases hα17 : 17 / 50 ≤ α
  · have hterm2 : 0 < 6 * (1 - α) ^ 2 * (1 + x) ^ (-4 : ℝ) := by positivity
    have hdom := linear_third_deriv_domination ⟨hα17, hα.2⟩ (Set.Ioo_subset_Icc_self hx)
    linarith
  · push Not at hα17
    have hrpow_le : (1 + 2 * x) ^ ((α - 5) / 2) ≤ (81 / 64 : ℝ) * (1 + x) ^ (-4 : ℝ) := by
      have hle1 : (1 + 2 * x) ^ ((α - 5) / 2) ≤ (1 + 2 * x) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [hx.1]) (by linarith [hα.2])
      have hpoly : 64 * (1 + x) ^ (4 : ℕ) ≤ 81 * (1 + 2 * x) ^ (2 : ℕ) := by
        have hfac :
            81 * (1 + 2 * x) ^ (2 : ℕ) - 64 * (1 + x) ^ (4 : ℕ) =
              (1 - 2 * x) * (17 + 102 * x + 144 * x ^ 2 + 32 * x ^ 3) := by ring
        have hnonneg : 0 ≤ (1 - 2 * x) * (17 + 102 * x + 144 * x ^ 2 + 32 * x ^ 3) := by
          have : 0 ≤ 1 - 2 * x := by linarith [hx.2]
          have : 0 ≤ x := hx.1.le
          positivity
        linarith
      have hle2 : (1 + 2 * x) ^ (-2 : ℝ) ≤ (81 / 64 : ℝ) * (1 + x) ^ (-4 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h12.le, Real.rpow_natCast,
          show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg h1p.le, Real.rpow_natCast]
        rw [inv_le_comm₀ (pow_pos h12 2) (by positivity)]
        have hinv : ((81 / 64 : ℝ) * ((1 + x) ^ 4)⁻¹)⁻¹ = (64 / 81 : ℝ) * (1 + x) ^ 4 := by
          field_simp [h1p.ne']
        rw [hinv]
        linarith
      exact hle1.trans hle2
    by_cases hα14 : α ≤ 1 / 4
    · have hterm3 : 0 ≤ 8 * α * (1 - α) * (2 - α) * (1 + 2 * x) ^ (α - 3) := by
        have : 0 ≤ α := hα.1
        have : 0 < 2 - α := by linarith [hα.2]
        positivity
      have hcoeff_pos : 0 < (3 - α) * (1 - α ^ 2) := mul_pos (by linarith [hα.2]) ha2
      have hcoeff_lt : (3 - α) * (1 - α ^ 2) * (81 / 64 : ℝ) < 6 * (1 - α) ^ 2 := by
        have hquad : (3 - α) * (1 + α) * (81 / 64 : ℝ) < 6 * (1 - α) := by nlinarith [hα.1, hα14]
        calc
          (3 - α) * (1 - α ^ 2) * (81 / 64 : ℝ)
              = (1 - α) * ((3 - α) * (1 + α) * (81 / 64 : ℝ)) := by ring
          _ < (1 - α) * (6 * (1 - α)) := mul_lt_mul_of_pos_left hquad ha1
          _ = 6 * (1 - α) ^ 2 := by ring
      have h4_pos : 0 < (1 + x) ^ (-4 : ℝ) := by positivity
      have h24 :
          (3 - α) * (1 - α ^ 2) * (1 + 2 * x) ^ ((α - 5) / 2) <
            6 * (1 - α) ^ 2 * (1 + x) ^ (-4 : ℝ) :=
        calc
          (3 - α) * (1 - α ^ 2) * (1 + 2 * x) ^ ((α - 5) / 2)
              ≤ (3 - α) * (1 - α ^ 2) * ((81 / 64 : ℝ) * (1 + x) ^ (-4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow_le hcoeff_pos.le
          _ = (3 - α) * (1 - α ^ 2) * (81 / 64 : ℝ) * (1 + x) ^ (-4 : ℝ) := by ring
          _ < 6 * (1 - α) ^ 2 * (1 + x) ^ (-4 : ℝ) :=
            mul_lt_mul_of_pos_right hcoeff_lt h4_pos
      linarith
    · push Not at hα14
      have hbase_pos : 0 < (1 - α) * (1 + 2 * x) ^ ((α - 5) / 2) := by positivity
      have h2_gt : 3 * ((1 - α) * (1 + 2 * x) ^ ((α - 5) / 2)) <
          6 * (1 - α) ^ 2 * (1 + x) ^ (-4 : ℝ) := by
        have hc : 3 * (1 - α) < 6 * (1 - α) ^ 2 * (64 / 81 : ℝ) := by nlinarith [hα17, ha1]
        have h1 :
            3 * ((1 - α) * (1 + 2 * x) ^ ((α - 5) / 2)) ≤
              3 * (1 - α) * ((81 / 64 : ℝ) * (1 + x) ^ (-4 : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hrpow_le (by positivity : 0 ≤ 3 * (1 - α))
          linarith
        have h2 :
            3 * (1 - α) * ((81 / 64 : ℝ) * (1 + x) ^ (-4 : ℝ)) <
              6 * (1 - α) ^ 2 * (1 + x) ^ (-4 : ℝ) := by
          have h4_pos : 0 < (1 + x) ^ (-4 : ℝ) := by positivity
          have hc' : 3 * (1 - α) * (81 / 64 : ℝ) < 6 * (1 - α) ^ 2 := by linarith
          calc
            3 * (1 - α) * ((81 / 64 : ℝ) * (1 + x) ^ (-4 : ℝ))
                = 3 * (1 - α) * (81 / 64 : ℝ) * (1 + x) ^ (-4 : ℝ) := by ring
            _ < 6 * (1 - α) ^ 2 * (1 + x) ^ (-4 : ℝ) :=
              mul_lt_mul_of_pos_right hc' h4_pos
        linarith
      have h3_gt : 2 * ((1 - α) * (1 + 2 * x) ^ ((α - 5) / 2)) <
          8 * α * (1 - α) * (2 - α) * (1 + 2 * x) ^ (α - 3) := by
        have hsplit : (1 + 2 * x) ^ (α - 3) =
            (1 + 2 * x) ^ ((α - 1) / 2) * (1 + 2 * x) ^ ((α - 5) / 2) := by
          rw [← Real.rpow_add h12]
          congr 1
          ring
        have hhalf_gt : (7 / 10 : ℝ) < (1 + 2 * x) ^ ((α - 1) / 2) := by
          have hle1 : (2 : ℝ) ^ ((α - 1) / 2) ≤ (1 + 2 * x) ^ ((α - 1) / 2) :=
            Real.rpow_le_rpow_of_nonpos h12 (by linarith [hx.2]) (by linarith [hα.2])
          have hle2 : (2 : ℝ) ^ (-1 / 2 : ℝ) ≤ (2 : ℝ) ^ ((α - 1) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hα.1])
          have h710 : (7 / 10 : ℝ) < (2 : ℝ) ^ (-1 / 2 : ℝ) := by
            have hsq : (7 / 10 : ℝ) ^ (2 : ℕ) < ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ (2 : ℕ) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
              rw [show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -((1 : ℕ) : ℝ) by norm_num,
                Real.rpow_neg (by norm_num), Real.rpow_natCast]
              norm_num
            nlinarith [rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-1 / 2 : ℝ)]
          linarith
        have hc : 2 < 8 * α * (2 - α) * (7 / 10 : ℝ) := by nlinarith [hα14, hα17]
        have hc2 : 2 < 8 * α * (2 - α) * (1 + 2 * x) ^ ((α - 1) / 2) := by
          have : 0 < 8 * α * (2 - α) := by
            have : 0 < 2 - α := by linarith [hα.2]
            positivity
          nlinarith
        rw [hsplit]
        calc
          2 * ((1 - α) * (1 + 2 * x) ^ ((α - 5) / 2))
              < (8 * α * (2 - α) * (1 + 2 * x) ^ ((α - 1) / 2)) *
                  ((1 - α) * (1 + 2 * x) ^ ((α - 5) / 2)) :=
            mul_lt_mul_of_pos_right hc2 hbase_pos
          _ = 8 * α * (1 - α) * (2 - α) *
                ((1 + 2 * x) ^ ((α - 1) / 2) * (1 + 2 * x) ^ ((α - 5) / 2)) := by ring
      have h4_lt :
          (3 - α) * (1 - α ^ 2) * (1 + 2 * x) ^ ((α - 5) / 2) <
            4 * ((1 - α) * (1 + 2 * x) ^ ((α - 5) / 2)) := by
        have hc : (3 - α) * (1 + α) < 4 := by nlinarith [hα14, hα17]
        calc
          (3 - α) * (1 - α ^ 2) * (1 + 2 * x) ^ ((α - 5) / 2)
              = ((3 - α) * (1 + α)) * ((1 - α) * (1 + 2 * x) ^ ((α - 5) / 2)) := by ring
          _ < 4 * ((1 - α) * (1 + 2 * x) ^ ((α - 5) / 2)) :=
            mul_lt_mul_of_pos_right hc hbase_pos
      linarith

private lemma linearAuxN_pos {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) (1 / 2)) : 0 < linearAuxN α x := by
  have h0 : linearAuxN α 0 = 0 := by unfold linearAuxN; norm_num
  have h1 : linearAuxN' α 0 = 0 := by unfold linearAuxN'; norm_num; ring
  have h2 : linearAuxN'' α 0 = 0 := by unfold linearAuxN''; norm_num; ring
  exact pos_of_deriv3_pos (by norm_num)
    (fun t ht ↦ hasDerivAt_linearAuxN ht)
    (fun t ht ↦ hasDerivAt_linearAuxN' ht)
    (fun t ht ↦ hasDerivAt_linearAuxN'' ht)
    h0.ge h1.ge h2.ge (fun t ht ↦ linearAuxN'''_pos hα ht) x hx

private lemma linearCopsonWeight_gt_aux {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ((α - 1) ^ 2 / 4) * ((n : ℝ) / (((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - α))) <
      linearCopsonWeight α n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  set S : ℝ := (n : ℝ) * ((n : ℝ) + 1) / 2
  have hS_pos : 0 < S := by positivity
  have hpref_pos : 0 < S ^ α / (n : ℝ) := by positivity
  have hlhs_eq :
      ((α - 1) ^ 2 / 4) * ((n : ℝ) / S ^ (2 - α)) =
        (S ^ α / (n : ℝ)) * ((α - 1) ^ 2 / ((n : ℝ) + 1) ^ 2) := by
    rw [Real.rpow_sub hS_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hS_ne : S ≠ 0 := hS_pos.ne'
    have hSa_ne : S ^ α ≠ 0 := (rpow_pos_of_pos hS_pos α).ne'
    dsimp only [S]
    field_simp [hn_pos.ne', hn1_pos.ne', hS_ne, hSa_ne]
    ring
  rw [hlhs_eq, linearCopsonWeight_def]
  dsimp only [S]
  refine mul_lt_mul_of_pos_left ?_ hpref_pos
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hexp_ne : (1 - α) / 2 ≠ 0 := by linarith [hα.2]
    have hT := linearBoundaryT_pos hα
    unfold linearBoundaryT at hT
    norm_num at hT ⊢
    rw [zero_rpow hexp_ne, show (1 + α) / 2 = (α + 1) / 2 by ring]
    linarith
  · set x : ℝ := 1 / (n : ℝ)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ 1 / 2 := by
      dsimp only [x]
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      linarith
    have h1p : 0 < 1 + x := by linarith
    have h1m : 0 < 1 - x := by linarith
    have hdiv_pos : 0 < linearAuxN α x / (1 + x) := div_pos (linearAuxN_pos hα ⟨hx_pos, hx_le⟩) h1p
    have hrewrite :
        linearAuxN α x / (1 + x) =
          1 + ((n : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 2) / (n : ℝ)) ^ α -
            (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ ((1 - α) / 2) -
            ((n : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 2) / (n : ℝ)) ^ ((1 + α) / 2) -
            (α - 1) ^ 2 / ((n : ℝ) + 1) ^ 2 := by
      unfold linearAuxN
      have hq1 : (n : ℝ) / ((n : ℝ) + 1) = 1 / (1 + x) := by
        dsimp only [x]
        field_simp [hn_pos.ne', hn1_pos.ne']
      have hq2 : ((n : ℝ) + 2) / (n : ℝ) = 1 + 2 * x := by
        dsimp only [x]
        field_simp [hn_pos.ne']
      have hq3 : ((n : ℝ) - 1) / ((n : ℝ) + 1) = (1 - x) / (1 + x) := by
        dsimp only [x]
        field_simp [hn_pos.ne', hn1_pos.ne']
      have hq4 : (α - 1) ^ 2 / ((n : ℝ) + 1) ^ 2 = (1 - α) ^ 2 * x ^ 2 / (1 + x) ^ 2 := by
        dsimp only [x]
        field_simp [hn_pos.ne', hn1_pos.ne']
        ring
      have hrpow_div :
          ((1 - x) / (1 + x)) ^ ((1 - α) / 2) =
            ((1 - x) ^ ((1 - α) / 2) * (1 + x) ^ ((1 + α) / 2)) / (1 + x) := by
        rw [Real.div_rpow h1m.le h1p.le, div_eq_div_iff (rpow_pos_of_pos h1p _).ne' h1p.ne']
        have hsum : (1 + x) ^ ((1 + α) / 2) * (1 + x) ^ ((1 - α) / 2) = 1 + x := by
          rw [← Real.rpow_add h1p]
          have : (1 + α) / 2 + (1 - α) / 2 = 1 := by ring
          rw [this, Real.rpow_one]
        calc
          (1 - x) ^ ((1 - α) / 2) * (1 + x)
              = (1 - x) ^ ((1 - α) / 2) * ((1 + x) ^ ((1 + α) / 2) * (1 + x) ^ ((1 - α) / 2)) := by
            rw [hsum]
          _ = (1 - x) ^ ((1 - α) / 2) * (1 + x) ^ ((1 + α) / 2) * (1 + x) ^ ((1 - α) / 2) := by
            ring
      have hinv1 : (1 + x) ^ (-1 : ℝ) = (1 + x)⁻¹ := Real.rpow_neg_one (1 + x)
      rw [hq1, hq2, hq3, hq4, hrpow_div, hinv1]
      field_simp [h1p.ne']
      ring
    linarith

/-- Lemma 3.6 (`\ref{W-grater}`): for $\alpha \in [17/50, 1)$ and every $n \geq 1$,
$$w_n(n, S) > \frac{(\alpha - 1)^2}{4}\frac{n}{S_n^{2 - \alpha}}.$$ -/
theorem linearCopsonWeight_gt_of_Ico_17_50 {α : ℝ} (hα : α ∈ Set.Ico (17 / 50 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) :
    ((α - 1) ^ 2 / 4) * ((n : ℝ) / (((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - α))) <
      linearCopsonWeight α n :=
  linearCopsonWeight_gt_aux ⟨by linarith [hα.1], hα.2⟩ hn

/-- Full-range extension of Lemma 3.6 to all $\alpha \in [0, 1)$ and $n \geq 1$. -/
theorem linearCopsonWeight_gt {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    ((α - 1) ^ 2 / 4) * ((n : ℝ) / (((n : ℝ) * ((n : ℝ) + 1) / 2) ^ (2 - α))) <
      linearCopsonWeight α n :=
  linearCopsonWeight_gt_aux hα hn

/-- Left-hand non-strict inequality in Theorem 3.4 (`\ref{COP-n}` / `\ref{COP-ninq}`): for every
finitely supported sequence $A : \mathbb{N} \to \mathbb{C}$ with $A_0 = 0$ and $\alpha \in [0, 1)$,
$$\sum_{n=1}^{\infty} w_n(n, S)|A_n|^2 \leq
  \sum_{n=1}^{\infty} \frac{S_n^\alpha |A_n - A_{n-1}|^2}{n}.$$ -/
theorem improved_linear_copson_le {A : ℕ → ℂ} (hA : HasCompactSupport A) (hA0 : A 0 = 0)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ∑' n : ℕ, linearCopsonWeight α (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, (((n + 1 : ℝ) * ((n + 1 : ℝ) + 1) / 2) ^ α * ‖A (n + 1) - A n‖ ^ 2) /
        (n + 1 : ℝ) := by
  have h := copson_extended_hardy_le hA hA0 (q := fun k ↦ (k : ℝ))
    (fun k hk ↦ Nat.cast_pos.mpr (by omega)) hα.2
  have hlhs :
      (fun n : ℕ ↦ linearCopsonWeight α (n + 1) * ‖A (n + 1)‖ ^ 2) =
        fun n : ℕ ↦ copsonWeight (fun k ↦ (k : ℝ)) α (n + 1) * ‖A (n + 1)‖ ^ 2 := by
    ext n
    rw [linearCopsonWeight_eq_copsonWeight α (by omega)]
  have hrhs :
      (fun n : ℕ ↦ copsonPartialSum (fun k ↦ (k : ℝ)) (n + 1) ^ α * ‖A (n + 1) - A n‖ ^ 2 /
          ((n + 1 : ℕ) : ℝ)) =
        fun n : ℕ ↦ (((n + 1 : ℝ) * ((n + 1 : ℝ) + 1) / 2) ^ α * ‖A (n + 1) - A n‖ ^ 2) /
          (n + 1 : ℝ) := by
    ext n
    rw [copsonPartialSum_linear (n + 1)]
    push_cast
    rfl
  rw [hlhs, ← hrhs]
  exact h

/-- Theorem 3.4 (`\ref{COP-n}` / `\ref{COP-ninq}`): for every nontrivial finitely supported
sequence $A : \mathbb{N} \to \mathbb{C}$ with $A_0 = 0$ and every $\alpha \in [0, 1)$,
$$\frac{(\alpha - 1)^2}{4}\sum_{n=1}^{\infty}\frac{n}{S_n^{2 - \alpha}}|A_n|^2 <
  \sum_{n=1}^{\infty} w_n(n, S)|A_n|^2 \leq
  \sum_{n=1}^{\infty}\frac{S_n^\alpha |A_n - A_{n-1}|^2}{n}.$$ -/
theorem improved_linear_copson {A : ℕ → ℂ} (hA : HasCompactSupport A) (hA0 : A 0 = 0)
    (hAne : A ≠ 0) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ((α - 1) ^ 2 / 4) *
        ∑' n : ℕ, ((n + 1 : ℝ) / (((n + 1 : ℝ) * ((n + 1 : ℝ) + 1) / 2) ^ (2 - α))) *
          ‖A (n + 1)‖ ^ 2 <
      ∑' n : ℕ, linearCopsonWeight α (n + 1) * ‖A (n + 1)‖ ^ 2 ∧
    ∑' n : ℕ, linearCopsonWeight α (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, (((n + 1 : ℝ) * ((n + 1 : ℝ) + 1) / 2) ^ α * ‖A (n + 1) - A n‖ ^ 2) /
        (n + 1 : ℝ) := by
  refine ⟨?_, improved_linear_copson_le hA hA0 hα⟩
  rw [← tsum_mul_left]
  have hlt := tsum_weight_lt_of_forall_lt hA hA0 hAne (fun n hn ↦ linearCopsonWeight_gt hα hn)
  convert hlt using 2 with n
  push_cast
  ring

/-! ### Section 3.2.2: Improved Copson inequality for $q_n = n^3$ -/

private noncomputable def cubicBoundaryT (α : ℝ) : ℝ :=
  1 + (3 ^ (2 * α) - 3 ^ (α + 1)) / 8 - (α - 1) ^ 2 / 4

private lemma hasDerivAt_cubicBoundaryT (α : ℝ) :
    HasDerivAt cubicBoundaryT
      ((1 - α) / 2 + ((3 : ℝ) ^ (2 * α) * 2 - (3 : ℝ) ^ (α + 1)) * Real.log 3 / 8) α := by
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have hd1 : HasDerivAt (fun t : ℝ ↦ (3 : ℝ) ^ (2 * t))
      ((3 : ℝ) ^ (2 * α) * Real.log 3 * 2) α := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 α := by
      simpa using (hasDerivAt_id α).const_mul 2
    exact hasDerivAt_const_rpow_comp h3pos hlin
  have hd2 : HasDerivAt (fun t : ℝ ↦ (3 : ℝ) ^ (t + 1))
      ((3 : ℝ) ^ (α + 1) * Real.log 3 * 1) α :=
    hasDerivAt_const_rpow_comp h3pos ((hasDerivAt_id α).add_const 1)
  have hd3 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2 / 4) ((α - 1) / 2) α := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t - 1) 1 α := by simpa using (hasDerivAt_id α).sub_const 1
    convert ((hlin.pow 2).div_const 4) using 1
    ring
  unfold cubicBoundaryT
  convert (((hd1.sub hd2).div_const 8).const_add 1).sub hd3 using 1
  ring

private lemma cubicBoundaryT_pos {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 < cubicBoundaryT α := by
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have hT0 : 0 < cubicBoundaryT 0 := by unfold cubicBoundaryT; norm_num
  rcases eq_or_lt_of_le hα.1 with rfl | hlt
  · exact hT0
  · have hmono : StrictMonoOn cubicBoundaryT (Set.Icc (0 : ℝ) α) := by
      refine strictMonoOn_Icc_of_hasDerivAt_pos
        (fun t _ ↦ hasDerivAt_cubicBoundaryT t)
        (fun t ht ↦ ?_)
      have ht0 : 0 < t := ht.1
      have ht12 : t < 1 / 2 := by linarith [ht.2, hα.2]
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hlog3_lt : Real.log 3 < 11 / 10 := by linarith [Real.log_three_lt_d9]
      have h3pow_ge : (3 : ℝ) ^ t ≤ (3 : ℝ) ^ (2 * t) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h3pow_le : (3 : ℝ) ^ t ≤ 9 / 5 := by
        have h1 : (3 : ℝ) ^ t ≤ (3 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ht12.le
        have hsq : ((3 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) < (9 / 5 : ℝ) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast ((3 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul h3pos.le]
          norm_num
        nlinarith [rpow_nonneg h3pos.le (1 / 2 : ℝ)]
      have h3_s : (3 : ℝ) ^ (t + 1) = 3 * (3 : ℝ) ^ t := by
        rw [Real.rpow_add h3pos, Real.rpow_one]
        ring
      have hnum_ge : -(3 : ℝ) ^ t ≤ (3 : ℝ) ^ (2 * t) * 2 - (3 : ℝ) ^ (t + 1) := by linarith
      have hprod_le : (3 : ℝ) ^ t * Real.log 3 ≤ (9 / 5) * (11 / 10) := by nlinarith
      nlinarith
    have hle := hmono (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt
    linarith

private noncomputable def cubicAuxU (α x : ℝ) : ℝ :=
  (x + 1) ^ 4 + (1 + x) * (1 + 2 * x) ^ (2 * α) -
    (1 - x) ^ (1 - α) * (1 + x) ^ (3 + α) -
    (1 + x) * (1 + 2 * x) ^ (1 + α) - 4 * (1 - α) ^ 2 * x ^ 2

private noncomputable def cubicAuxU' (α x : ℝ) : ℝ :=
  4 * (x + 1) ^ 3 + 4 * α * (x + 1) * (1 + 2 * x) ^ (2 * α - 1) + (1 + 2 * x) ^ (2 * α) +
    (1 - α) * (1 + x) ^ (3 + α) * (1 - x) ^ (-α) -
    (3 + α) * (1 + x) ^ (2 + α) * (1 - x) ^ (1 - α) -
    (1 + 2 * x) ^ (1 + α) - 2 * (x + 1) * (1 + α) * (1 + 2 * x) ^ α - 8 * x * (1 - α) ^ 2

private noncomputable def cubicAuxU'' (α x : ℝ) : ℝ :=
  12 * (x + 1) ^ 2 + α * (1 - α) * (1 + x) ^ (α + 3) * (1 - x) ^ (-α - 1) +
    2 * (1 - α) * (α + 3) * (x + 1) ^ (α + 2) * (1 - x) ^ (-α) +
    8 * α * (2 * α - 1) * (x + 1) * (1 + 2 * x) ^ (2 * α - 2) +
    8 * α * (1 + 2 * x) ^ (2 * α - 1) -
    (α + 3) * (α + 2) * (x + 1) ^ (α + 1) * (1 - x) ^ (1 - α) -
    4 * α * (α + 1) * (x + 1) * (1 + 2 * x) ^ (α - 1) -
    4 * (α + 1) * (1 + 2 * x) ^ α - 8 * (1 - α) ^ 2

private noncomputable def cubicR1 (α x : ℝ) : ℝ :=
  24 * (x + 1) - 12 * α * (α + 1) * (1 + 2 * x) ^ (α - 1)

private noncomputable def cubicR2 (α x : ℝ) : ℝ :=
  3 * (1 - α) * (α + 2) * (α + 3) * (1 + x) ^ (α + 1) * (1 - x) ^ (-α) -
    (α + 1) * (α + 2) * (α + 3) * (1 + x) ^ α * (1 - x) ^ (1 - α)

private noncomputable def cubicR3 (α x : ℝ) : ℝ :=
  32 * α * (1 - 2 * α) * (1 - α) * (1 + x) * (1 + 2 * x) ^ (2 * α - 3) -
    8 * α * (1 - 2 * α) * (1 + 2 * x) ^ (2 * α - 2)

private noncomputable def cubicR4 (α x : ℝ) : ℝ :=
  α * (1 - α ^ 2) * (1 - x) ^ (-α - 2) * (1 + x) ^ (α + 3) +
    3 * α * (1 - α) * (α + 3) * (1 + x) ^ (2 + α) * (1 - x) ^ (-1 - α) +
    8 * α * (1 - α ^ 2) * (1 + x) * (1 + 2 * x) ^ (α - 2) -
    16 * α * (1 - 2 * α) * (1 + 2 * x) ^ (2 * α - 2)

private noncomputable def cubicAuxU''' (α x : ℝ) : ℝ :=
  cubicR1 α x + cubicR2 α x + cubicR3 α x + cubicR4 α x

private lemma hasDerivAt_cubicAuxU {α x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasDerivAt (cubicAuxU α) (cubicAuxU' α x) x := by
  have h1m : 0 < 1 - x := by linarith [hx.2]
  have h1p : 0 < 1 + x := by linarith [hx.1]
  have h12 : 0 < 1 + 2 * x := by linarith [hx.1]
  have hd_lin : HasDerivAt (fun t ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
  have hd1 : HasDerivAt (fun t ↦ (t + 1) ^ 4) (4 * (x + 1) ^ 3 * 1) x :=
    ((hasDerivAt_id x).add_const 1).pow 4
  have hd2 := hd_lin.mul (hasDerivAt_one_add_two_rpow (2 * α) h12)
  have hd3 := (hasDerivAt_one_sub_rpow (1 - α) h1m).mul (hasDerivAt_one_add_rpow (3 + α) h1p)
  have hd4 := hd_lin.mul (hasDerivAt_one_add_two_rpow (1 + α) h12)
  have hd5 := ((hasDerivAt_id x).pow 2).const_mul (4 * (1 - α) ^ 2)
  unfold cubicAuxU cubicAuxU'
  convert (((hd1.add hd2).sub hd3).sub hd4).sub hd5 using 1
  · rfl
  · have he1 : 1 - α - 1 = -α := by ring
    have he2 : 3 + α - 1 = 2 + α := by ring
    have he3 : 1 + α - 1 = α := by ring
    rw [he1, he2, he3]
    simp only [id_eq]
    ring

private lemma hasDerivAt_cubicAuxU' {α x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasDerivAt (cubicAuxU' α) (cubicAuxU'' α x) x := by
  have h1m : 0 < 1 - x := by linarith [hx.2]
  have h1p : 0 < 1 + x := by linarith [hx.1]
  have h12 : 0 < 1 + 2 * x := by linarith [hx.1]
  have hd_lin : HasDerivAt (fun t ↦ t + 1) 1 x := (hasDerivAt_id x).add_const 1
  have hd1 := (hd_lin.pow 3).const_mul 4
  have hd2 := (hd_lin.const_mul (4 * α)).mul (hasDerivAt_one_add_two_rpow (2 * α - 1) h12)
  have hd3 := hasDerivAt_one_add_two_rpow (2 * α) h12
  have hd4 := ((hasDerivAt_one_add_rpow (3 + α) h1p).const_mul (1 - α)).mul
    (hasDerivAt_one_sub_rpow (-α) h1m)
  have hd5 := ((hasDerivAt_one_add_rpow (2 + α) h1p).const_mul (3 + α)).mul
    (hasDerivAt_one_sub_rpow (1 - α) h1m)
  have hd6 := hasDerivAt_one_add_two_rpow (1 + α) h12
  have hd7 := (hd_lin.const_mul (2 * (1 + α))).mul (hasDerivAt_one_add_two_rpow α h12)
  have hd8 := (hasDerivAt_id x).const_mul (8 * (1 - α) ^ 2)
  unfold cubicAuxU' cubicAuxU''
  convert (((((((hd1.add hd2).add hd3).add hd4).sub hd5).sub hd6).sub hd7).sub hd8) using 1
  · funext y
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    ring
  · have he1 : 2 * α - 1 - 1 = 2 * α - 2 := by ring
    have he2 : 3 + α - 1 = 2 + α := by ring
    have he4 : 2 + α - 1 = 1 + α := by ring
    have he5 : 1 - α - 1 = -α := by ring
    have he6 : 1 + α - 1 = α := by ring
    have he7 : 3 + α = α + 3 := by ring
    have he8 : 2 + α = α + 2 := by ring
    have he9 : 1 + α = α + 1 := by ring
    rw [he1, he2, he4, he5, he6, he7, he8, he9]
    ring

private lemma hasDerivAt_cubicAuxU'' {α x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasDerivAt (cubicAuxU'' α) (cubicAuxU''' α x) x := by
  have h1m : 0 < 1 - x := by linarith [hx.2]
  have h1p : 0 < 1 + x := by linarith [hx.1]
  have h12 : 0 < 1 + 2 * x := by linarith [hx.1]
  have hd_lin : HasDerivAt (fun t ↦ t + 1) 1 x := (hasDerivAt_id x).add_const 1
  have hdp2 : HasDerivAt (fun t ↦ (t + 1) ^ (α + 2))
      ((α + 2) * (x + 1) ^ (α + 2 - 1)) x := by
    simpa [add_comm] using hasDerivAt_one_add_rpow (α + 2) h1p
  have hdp3 : HasDerivAt (fun t ↦ (t + 1) ^ (α + 1))
      ((α + 1) * (x + 1) ^ (α + 1 - 1)) x := by
    simpa [add_comm] using hasDerivAt_one_add_rpow (α + 1) h1p
  have hd1 := (hd_lin.pow 2).const_mul 12
  have hd2 := ((hasDerivAt_one_add_rpow (α + 3) h1p).const_mul (α * (1 - α))).mul
    (hasDerivAt_one_sub_rpow (-α - 1) h1m)
  have hd3 := (hdp2.const_mul (2 * (1 - α) * (α + 3))).mul (hasDerivAt_one_sub_rpow (-α) h1m)
  have hd4 := (hd_lin.const_mul (8 * α * (2 * α - 1))).mul
    (hasDerivAt_one_add_two_rpow (2 * α - 2) h12)
  have hd5 := (hasDerivAt_one_add_two_rpow (2 * α - 1) h12).const_mul (8 * α)
  have hd6 := (hdp3.const_mul ((α + 3) * (α + 2))).mul (hasDerivAt_one_sub_rpow (1 - α) h1m)
  have hd7 := (hd_lin.const_mul (4 * α * (α + 1))).mul (hasDerivAt_one_add_two_rpow (α - 1) h12)
  have hd8 := (hasDerivAt_one_add_two_rpow α h12).const_mul (4 * (α + 1))
  unfold cubicAuxU'' cubicAuxU''' cubicR1 cubicR2 cubicR3 cubicR4
  convert (((((((hd1.add hd2).add hd3).add hd4).add hd5).sub hd6).sub hd7).sub hd8).sub_const _
    using 1
  have he1 : α + 3 - 1 = α + 2 := by ring
  have he2 : -α - 1 - 1 = -α - 2 := by ring
  have he3 : α + 2 - 1 = α + 1 := by ring
  have he4 : 2 * α - 2 - 1 = 2 * α - 3 := by ring
  have he5 : 2 * α - 1 - 1 = 2 * α - 2 := by ring
  have he6 : α + 1 - 1 = α := by ring
  have he7 : 1 - α - 1 = -α := by ring
  have he8 : α - 1 - 1 = α - 2 := by ring
  have he9 : 2 + α = α + 2 := by ring
  have he10 : -1 - α = -α - 1 := by ring
  simp only [he1, he2, he3, he4, he5, he6, he7, he8, he9, he10]
  ring

private lemma cubicR1_pos {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 0 < cubicR1 α x := by
  have h12 : 1 ≤ 1 + 2 * x := by linarith [hx.1]
  have hrpow : (1 + 2 * x) ^ (α - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h12 (by linarith [hα.2])
  have hcoeff : 12 * α * (α + 1) ≤ 9 := by nlinarith [hα.1, hα.2]
  have hprod : 12 * α * (α + 1) * (1 + 2 * x) ^ (α - 1) ≤ 9 := by
    have := mul_le_mul hcoeff hrpow (rpow_nonneg (by linarith) _) (by norm_num)
    linarith
  unfold cubicR1
  linarith [hx.1]

private lemma cubicR2_nonneg {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 0 ≤ cubicR2 α x := by
  have h1p : 0 < 1 + x := by linarith [hx.1]
  have h1m : 0 < 1 - x := by linarith [hx.2]
  have hfac :
      cubicR2 α x =
        (α + 2) * (α + 3) * (1 + x) ^ α * (1 - x) ^ (-α) *
          (3 * (1 - α) * (1 + x) - (α + 1) * (1 - x)) := by
    unfold cubicR2
    have hp1 : (1 + x) ^ (α + 1) = (1 + x) ^ α * (1 + x) := by
      rw [Real.rpow_add h1p, Real.rpow_one]
    have hm1 : (1 - x) ^ (1 - α) = (1 - x) ^ (-α) * (1 - x) := by
      conv_lhs => rw [show 1 - α = -α + 1 by ring, Real.rpow_add h1m, Real.rpow_one]
    rw [hp1, hm1]
    ring
  rw [hfac]
  have hlin : 0 ≤ 3 * (1 - α) * (1 + x) - (α + 1) * (1 - x) := by nlinarith [hα.1, hα.2, hx.1]
  have hpre : 0 ≤ (α + 2) * (α + 3) * (1 + x) ^ α * (1 - x) ^ (-α) := by
    have : 0 < α + 2 := by linarith [hα.1]
    have : 0 < α + 3 := by linarith [hα.1]
    positivity
  exact mul_nonneg hpre hlin

private lemma cubicR3_nonneg {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 0 ≤ cubicR3 α x := by
  have h12 : 0 < 1 + 2 * x := by linarith [hx.1]
  have hfac :
      cubicR3 α x =
        8 * α * (1 - 2 * α) * (1 + 2 * x) ^ (2 * α - 3) *
          (4 * (1 - α) * (1 + x) - (1 + 2 * x)) := by
    unfold cubicR3
    have hp : (1 + 2 * x) ^ (2 * α - 2) = (1 + 2 * x) ^ (2 * α - 3) * (1 + 2 * x) := by
      conv_lhs => rw [show 2 * α - 2 = (2 * α - 3) + 1 by ring, Real.rpow_add h12, Real.rpow_one]
    rw [hp]
    ring
  rw [hfac]
  have hpre : 0 ≤ 8 * α * (1 - 2 * α) * (1 + 2 * x) ^ (2 * α - 3) := by
    have : 0 < α := hα.1
    have : 0 ≤ 1 - 2 * α := by linarith [hα.2]
    positivity
  have hlin : 0 ≤ 4 * (1 - α) * (1 + x) - (1 + 2 * x) := by nlinarith [hα.1, hα.2, hx.1]
  exact mul_nonneg hpre hlin

private noncomputable def cubicDomR (α x : ℝ) : ℝ :=
  α * (1 - α ^ 2) + 3 * α * (1 - α) * (α + 3) +
    8 * α * (1 - α ^ 2) * (1 + 2 * x) ^ (α - 2) -
    16 * α * (1 - 2 * α) * (1 + 2 * x) ^ (2 * α - 2)

private noncomputable def cubicDomR' (α x : ℝ) : ℝ :=
  16 * α * (1 - α ^ 2) * (2 - α) * (1 + 2 * x) ^ (α - 3) *
    ((4 * (1 - 2 * α) / ((1 + α) * (2 - α))) * (1 + 2 * x) ^ α - 1)

private lemma hasDerivAt_cubicDomR {α x : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasDerivAt (cubicDomR α) (cubicDomR' α x) x := by
  have h12 : 0 < 1 + 2 * x := by linarith [hx.1]
  have hd1 := (hasDerivAt_one_add_two_rpow (α - 2) h12).const_mul (8 * α * (1 - α ^ 2))
  have hd2 := (hasDerivAt_one_add_two_rpow (2 * α - 2) h12).const_mul (16 * α * (1 - 2 * α))
  unfold cubicDomR cubicDomR'
  convert (hd1.const_add _).sub hd2 using 1
  have he1 : α - 2 - 1 = α - 3 := by ring
  have he2 : 2 * α - 2 - 1 = 2 * α - 3 := by ring
  have hsplit : (1 + 2 * x) ^ (2 * α - 3) = (1 + 2 * x) ^ (α - 3) * (1 + 2 * x) ^ α := by
    rw [← Real.rpow_add h12]
    congr 1
    ring
  rw [he1, he2, hsplit]
  have ha1 : 1 + α ≠ 0 := by linarith [hα.1]
  have ha2 : 2 - α ≠ 0 := by linarith [hα.2]
  field_simp [ha1, ha2]
  ring

private lemma cubicR4_pos {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)) : 0 < cubicR4 α x := by
  have ha0 : 0 < α := hα.1
  have ha1 : 0 < 1 - α := by linarith [hα.2]
  have ha2 : 0 < 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  have h1p : 0 < 1 + x := by linarith [hx.1]
  have h1m : 0 < 1 - x := by linarith [hx.2]
  have h12 : 0 < 1 + 2 * x := by linarith [hx.1]
  have hinv_ge1 : 1 ≤ (1 - x)⁻¹ := (one_le_inv₀ h1m).mpr (by linarith [hx.1])
  have ht1 : α * (1 - α ^ 2) ≤ α * (1 - α ^ 2) * (1 - x) ^ (-α - 2) * (1 + x) ^ (α + 3) := by
    have hpow_m : 1 ≤ (1 - x) ^ (-α - 2) := by
      rw [show -α - 2 = -(α + 2) by ring, Real.rpow_neg h1m.le, ← inv_rpow h1m.le]
      exact Real.one_le_rpow hinv_ge1 (by linarith)
    have hpow_p : 1 ≤ (1 + x) ^ (α + 3) :=
      Real.one_le_rpow (by linarith [hx.1]) (by linarith)
    have h12_ge : 1 ≤ (1 - x) ^ (-α - 2) * (1 + x) ^ (α + 3) := by nlinarith
    have hc : 0 < α * (1 - α ^ 2) := mul_pos ha0 ha2
    calc
      α * (1 - α ^ 2) = α * (1 - α ^ 2) * 1 := (mul_one _).symm
      _ ≤ α * (1 - α ^ 2) * ((1 - x) ^ (-α - 2) * (1 + x) ^ (α + 3)) :=
        mul_le_mul_of_nonneg_left h12_ge hc.le
      _ = α * (1 - α ^ 2) * (1 - x) ^ (-α - 2) * (1 + x) ^ (α + 3) := by ring
  have ht2 :
      3 * α * (1 - α) * (α + 3) ≤
        3 * α * (1 - α) * (α + 3) * (1 + x) ^ (2 + α) * (1 - x) ^ (-1 - α) := by
    have hpow_p : 1 ≤ (1 + x) ^ (2 + α) :=
      Real.one_le_rpow (by linarith [hx.1]) (by linarith)
    have hpow_m : 1 ≤ (1 - x) ^ (-1 - α) := by
      rw [show -1 - α = -(1 + α) by ring, Real.rpow_neg h1m.le, ← inv_rpow h1m.le]
      exact Real.one_le_rpow hinv_ge1 (by linarith)
    have h12_ge : 1 ≤ (1 + x) ^ (2 + α) * (1 - x) ^ (-1 - α) := by nlinarith
    have hc : 0 < 3 * α * (1 - α) * (α + 3) := by
      have : 0 < α + 3 := by linarith
      positivity
    calc
      3 * α * (1 - α) * (α + 3) = 3 * α * (1 - α) * (α + 3) * 1 := (mul_one _).symm
      _ ≤ 3 * α * (1 - α) * (α + 3) * ((1 + x) ^ (2 + α) * (1 - x) ^ (-1 - α)) :=
        mul_le_mul_of_nonneg_left h12_ge hc.le
      _ = 3 * α * (1 - α) * (α + 3) * (1 + x) ^ (2 + α) * (1 - x) ^ (-1 - α) := by ring
  by_cases hα15 : α ≤ 1 / 5
  · have ht3 :
        8 * α * (1 - α ^ 2) * (1 + 2 * x) ^ (α - 2) ≤
          8 * α * (1 - α ^ 2) * (1 + x) * (1 + 2 * x) ^ (α - 2) := by
      have hc : 0 ≤ 8 * α * (1 - α ^ 2) * (1 + 2 * x) ^ (α - 2) := by
        have : 0 < α * (1 - α ^ 2) := mul_pos ha0 ha2
        positivity
      nlinarith [hx.1]
    have hge_R : cubicDomR α x ≤ cubicR4 α x := by unfold cubicDomR cubicR4; linarith
    have hmonoR : StrictMonoOn (cubicDomR α) (Set.Icc (0 : ℝ) (1 / 2)) := by
      refine strictMonoOn_Icc_of_hasDerivAt_pos
        (fun t ht ↦ hasDerivAt_cubicDomR hα ht)
        (fun t ht ↦ ?_)
      have ht12 : 0 < 1 + 2 * t := by linarith [ht.1]
      have hpow_gt : 1 < (1 + 2 * t) ^ α :=
        Real.one_lt_rpow (by linarith [ht.1]) ha0
      have hden_pos : 0 < (1 + α) * (2 - α) := by
        have : 0 < 1 + α := by linarith
        have : 0 < 2 - α := by linarith [hα.2]
        positivity
      have hfrac_ge : 1 ≤ 4 * (1 - 2 * α) / ((1 + α) * (2 - α)) := by
        rw [le_div_iff₀ hden_pos]
        nlinarith [ha0, hα15]
      have hmul_gt : 1 < (4 * (1 - 2 * α) / ((1 + α) * (2 - α))) * (1 + 2 * t) ^ α :=
        lt_of_le_of_lt hfrac_ge (lt_mul_of_one_lt_right (by positivity) hpow_gt)
      have hfac_pos : 0 < (4 * (1 - 2 * α) / ((1 + α) * (2 - α))) * (1 + 2 * t) ^ α - 1 :=
        sub_pos.mpr hmul_gt
      have hpre_pos : 0 < 16 * α * (1 - α ^ 2) * (2 - α) * (1 + 2 * t) ^ (α - 3) := by
        have : 0 < α * (1 - α ^ 2) := mul_pos ha0 ha2
        have : 0 < 2 - α := by linarith [hα.2]
        positivity
      exact mul_pos hpre_pos hfac_pos
    have hR0 : 0 < cubicDomR α 0 := by unfold cubicDomR; norm_num; nlinarith [ha0, hα15]
    have hRx := hmonoR (Set.left_mem_Icc.mpr (by norm_num)) (Set.Ioo_subset_Icc_self hx) hx.1
    linarith
  · push Not at hα15
    have ht3 :
        2 * α * (1 - α ^ 2) < 8 * α * (1 - α ^ 2) * (1 + x) * (1 + 2 * x) ^ (α - 2) := by
      have hpow_gt : (1 / 4 : ℝ) < (1 + 2 * x) ^ (α - 2) := by
        have hlt1 : (2 : ℝ) ^ (α - 2) < (1 + 2 * x) ^ (α - 2) :=
          Real.rpow_lt_rpow_of_neg h12 (by linarith [hx.2]) (by linarith [hα.2])
        have hlt2 : (2 : ℝ) ^ (-2 : ℝ) < (2 : ℝ) ^ (α - 2) :=
          Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num) (by linarith)
        have h2m2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
            Real.rpow_natCast]
          norm_num
        calc
          (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := h2m2.symm
          _ < (2 : ℝ) ^ (α - 2) := hlt2
          _ < (1 + 2 * x) ^ (α - 2) := hlt1
      have hc : 0 < α * (1 - α ^ 2) := mul_pos ha0 ha2
      have hbase : 2 * α * (1 - α ^ 2) < 8 * α * (1 - α ^ 2) * (1 + 2 * x) ^ (α - 2) := by
        nlinarith
      have hp_pos : 0 < 8 * α * (1 - α ^ 2) * (1 + 2 * x) ^ (α - 2) := by positivity
      nlinarith [hx.1]
    have ht4 : 16 * α * (1 - 2 * α) * (1 + 2 * x) ^ (2 * α - 2) ≤ 16 * α * (1 - 2 * α) := by
      have hpow_le : (1 + 2 * x) ^ (2 * α - 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hx.1]) (by linarith [hα.2])
      have : 0 ≤ 1 - 2 * α := by linarith [hα.2]
      nlinarith [mul_nonneg (by positivity : 0 ≤ 16 * α) this]
    have hS_pos : 0 < -24 * α ^ 3 + 104 * α ^ 2 - 16 * α := by
      have hquad : 0 < -3 * α ^ 2 + 13 * α - 2 := by nlinarith [hα15, hα.2]
      calc
        0 < 8 * α * (-3 * α ^ 2 + 13 * α - 2) := mul_pos (by positivity) hquad
        _ = -24 * α ^ 3 + 104 * α ^ 2 - 16 * α := by ring
    unfold cubicR4
    linarith

private lemma cubicAuxU_pos {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (1 / 2))
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) (1 / 2)) : 0 < cubicAuxU α x := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · unfold cubicAuxU
    have hx0 : 0 < x := hx.1
    have hpoly :
        (x + 1) ^ 4 + (1 + x) * (1 + 2 * x) ^ (2 * (0 : ℝ)) -
          (1 - x) ^ (1 - (0 : ℝ)) * (1 + x) ^ (3 + (0 : ℝ)) -
          (1 + x) * (1 + 2 * x) ^ (1 + (0 : ℝ)) - 4 * (1 - (0 : ℝ)) ^ 2 * x ^ 2 =
          2 * x ^ 4 + 6 * x ^ 3 := by
      norm_num
      ring
    rw [hpoly]
    positivity
  · have h0 : cubicAuxU α 0 = 0 := by unfold cubicAuxU; norm_num
    have h1 : cubicAuxU' α 0 = 0 := by unfold cubicAuxU'; norm_num; ring
    have h2 : cubicAuxU'' α 0 = 0 := by unfold cubicAuxU''; norm_num; ring
    refine pos_of_deriv3_pos (by norm_num)
      (fun t ht ↦ hasDerivAt_cubicAuxU ht)
      (fun t ht ↦ hasDerivAt_cubicAuxU' ht)
      (fun t ht ↦ hasDerivAt_cubicAuxU'' ht)
      h0.ge h1.ge h2.ge (fun t ht ↦ ?_) x hx
    unfold cubicAuxU'''
    linarith [cubicR1_pos ⟨hα0, hα.2⟩ ht, cubicR2_nonneg ⟨hα0, hα.2⟩ ht,
      cubicR3_nonneg ⟨hα0, hα.2⟩ ht, cubicR4_pos ⟨hα0, hα.2⟩ ht]

/-- Lemma 3.8 (`\ref{W-gater for n^3}`): for $\alpha \in [0, 1/2]$ and every $n \geq 1$,
$$\hat{w}_n(n^3, S) > \frac{(\alpha - 1)^2}{4}\frac{n^3}{\hat{S}_n^{2 - \alpha}}.$$ -/
theorem cubicCopsonWeight_gt {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (1 / 2))
    {n : ℕ} (hn : 1 ≤ n) :
    ((α - 1) ^ 2 / 4) *
        ((n : ℝ) ^ 3 / ((((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2) ^ (2 - α))) <
      cubicCopsonWeight α n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  set S : ℝ := ((n : ℝ) * ((n : ℝ) + 1) / 2) ^ 2
  have hS_pos : 0 < S := by positivity
  have hpref_pos : 0 < S ^ α / (n : ℝ) ^ 3 := by positivity
  have hlhs_eq :
      ((α - 1) ^ 2 / 4) * ((n : ℝ) ^ 3 / S ^ (2 - α)) =
        (S ^ α / (n : ℝ) ^ 3) * (4 * (α - 1) ^ 2 * (n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 4) := by
    rw [Real.rpow_sub hS_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hS_ne : S ≠ 0 := hS_pos.ne'
    have hSa_ne : S ^ α ≠ 0 := (rpow_pos_of_pos hS_pos α).ne'
    dsimp only [S]
    field_simp [hn_pos.ne', hn1_pos.ne', hS_ne, hSa_ne]
    ring
  rw [hlhs_eq, cubicCopsonWeight_def]
  dsimp only [S]
  refine mul_lt_mul_of_pos_left ?_ hpref_pos
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hexp_ne : 1 - α ≠ 0 := by linarith [hα.2]
    have hT := cubicBoundaryT_pos hα
    unfold cubicBoundaryT at hT
    norm_num at hT ⊢
    rw [zero_rpow hexp_ne, show 1 + α = α + 1 by ring]
    linarith
  · set x : ℝ := 1 / (n : ℝ)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ 1 / 2 := by
      dsimp only [x]
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      linarith
    have h1p : 0 < 1 + x := by linarith
    have h1m : 0 < 1 - x := by linarith
    have hdiv_pos : 0 < cubicAuxU α x / (1 + x) ^ 4 :=
      div_pos (cubicAuxU_pos hα ⟨hx_pos, hx_le⟩) (by positivity)
    have hrewrite :
        cubicAuxU α x / (1 + x) ^ 4 =
          1 + ((n : ℝ) / ((n : ℝ) + 1)) ^ 3 * (((n : ℝ) + 2) / (n : ℝ)) ^ (2 * α) -
            (((n : ℝ) - 1) / ((n : ℝ) + 1)) ^ (1 - α) -
            ((n : ℝ) / ((n : ℝ) + 1)) ^ 3 * (((n : ℝ) + 2) / (n : ℝ)) ^ (1 + α) -
            4 * (α - 1) ^ 2 * (n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 4 := by
      unfold cubicAuxU
      have hq1 : (n : ℝ) / ((n : ℝ) + 1) = 1 / (1 + x) := by
        dsimp only [x]
        field_simp [hn_pos.ne', hn1_pos.ne']
      have hq2 : ((n : ℝ) + 2) / (n : ℝ) = 1 + 2 * x := by
        dsimp only [x]
        field_simp [hn_pos.ne']
      have hq3 : ((n : ℝ) - 1) / ((n : ℝ) + 1) = (1 - x) / (1 + x) := by
        dsimp only [x]
        field_simp [hn_pos.ne', hn1_pos.ne']
      have hq4 : 4 * (α - 1) ^ 2 * (n : ℝ) ^ 2 / ((n : ℝ) + 1) ^ 4 =
          4 * (1 - α) ^ 2 * x ^ 2 / (1 + x) ^ 4 := by
        dsimp only [x]
        field_simp [hn_pos.ne', hn1_pos.ne']
        ring
      have hrpow_div :
          ((1 - x) / (1 + x)) ^ (1 - α) =
            ((1 - x) ^ (1 - α) * (1 + x) ^ (3 + α)) / (1 + x) ^ 4 := by
        rw [Real.div_rpow h1m.le h1p.le,
          div_eq_div_iff (rpow_pos_of_pos h1p _).ne' (pow_pos h1p 4).ne']
        have hsum : (1 + x) ^ (3 + α) * (1 + x) ^ (1 - α) = (1 + x) ^ 4 := by
          rw [← Real.rpow_add h1p]
          have : 3 + α + (1 - α) = (4 : ℕ) := by norm_num
          rw [this, Real.rpow_natCast]
        calc
          (1 - x) ^ (1 - α) * (1 + x) ^ 4
              = (1 - x) ^ (1 - α) * ((1 + x) ^ (3 + α) * (1 + x) ^ (1 - α)) := by rw [hsum]
          _ = (1 - x) ^ (1 - α) * (1 + x) ^ (3 + α) * (1 + x) ^ (1 - α) := by ring
      rw [hq1, hq2, hq3, hq4, hrpow_div]
      field_simp [h1p.ne']
      ring
    linarith

/-- Left-hand non-strict inequality in Theorem 3.7 (`\ref{COP-n3}` / `\ref{COP-n3inqimp}`): for
every finitely supported sequence $A : \mathbb{N} \to \mathbb{C}$ with $A_0 = 0$ and
$\alpha \in [0, 1/2]$,
$$\sum_{n=1}^{\infty} \hat{w}_n(n^3, S)|A_n|^2 \leq
  \sum_{n=1}^{\infty} \frac{\hat{S}_n^\alpha |A_n - A_{n-1}|^2}{n^3}.$$ -/
theorem improved_cubic_copson_le {A : ℕ → ℂ} (hA : HasCompactSupport A) (hA0 : A 0 = 0)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∑' n : ℕ, cubicCopsonWeight α (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ,
        ((((n + 1 : ℝ) * ((n + 1 : ℝ) + 1) / 2) ^ 2) ^ α * ‖A (n + 1) - A n‖ ^ 2) /
          (n + 1 : ℝ) ^ 3 := by
  have h := copson_extended_hardy_le hA hA0 (q := fun k ↦ (k : ℝ) ^ 3)
    (fun k hk ↦ pow_pos (Nat.cast_pos.mpr (by omega)) 3) (by linarith [hα.2])
  have hlhs :
      (fun n : ℕ ↦ cubicCopsonWeight α (n + 1) * ‖A (n + 1)‖ ^ 2) =
        fun n : ℕ ↦ copsonWeight (fun k ↦ (k : ℝ) ^ 3) α (n + 1) * ‖A (n + 1)‖ ^ 2 := by
    ext n
    rw [cubicCopsonWeight_eq_copsonWeight α (by omega)]
  have hrhs :
      (fun n : ℕ ↦ copsonPartialSum (fun k ↦ (k : ℝ) ^ 3) (n + 1) ^ α * ‖A (n + 1) - A n‖ ^ 2 /
          ((n + 1 : ℕ) : ℝ) ^ 3) =
        fun n : ℕ ↦
          ((((n + 1 : ℝ) * ((n + 1 : ℝ) + 1) / 2) ^ 2) ^ α * ‖A (n + 1) - A n‖ ^ 2) /
            (n + 1 : ℝ) ^ 3 := by
    ext n
    rw [copsonPartialSum_cubic (n + 1)]
    push_cast
    rfl
  rw [hlhs, ← hrhs]
  exact h

/-- Theorem 3.7 (`\ref{COP-n3}` / `\ref{COP-n3inqimp}`): for every nontrivial finitely supported
sequence $A : \mathbb{N} \to \mathbb{C}$ with $A_0 = 0$ and every $\alpha \in [0, 1/2]$,
$$\frac{(\alpha - 1)^2}{4}\sum_{n=1}^{\infty}\frac{n^3}{\hat{S}_n^{2 - \alpha}}|A_n|^2 <
  \sum_{n=1}^{\infty} \hat{w}_n(n^3, S)|A_n|^2 \leq
  \sum_{n=1}^{\infty}\frac{\hat{S}_n^\alpha |A_n - A_{n-1}|^2}{n^3}.$$ -/
theorem improved_cubic_copson {A : ℕ → ℂ} (hA : HasCompactSupport A) (hA0 : A 0 = 0)
    (hAne : A ≠ 0) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ((α - 1) ^ 2 / 4) *
        ∑' n : ℕ,
          ((n + 1 : ℝ) ^ 3 / ((((n + 1 : ℝ) * ((n + 1 : ℝ) + 1) / 2) ^ 2) ^ (2 - α))) *
            ‖A (n + 1)‖ ^ 2 <
      ∑' n : ℕ, cubicCopsonWeight α (n + 1) * ‖A (n + 1)‖ ^ 2 ∧
    ∑' n : ℕ, cubicCopsonWeight α (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ,
        ((((n + 1 : ℝ) * ((n + 1 : ℝ) + 1) / 2) ^ 2) ^ α * ‖A (n + 1) - A n‖ ^ 2) /
          (n + 1 : ℝ) ^ 3 := by
  refine ⟨?_, improved_cubic_copson_le hA hA0 hα⟩
  rw [← tsum_mul_left]
  have hlt := tsum_weight_lt_of_forall_lt hA hA0 hAne (fun n hn ↦ cubicCopsonWeight_gt hα hn)
  convert hlt using 2 with n
  push_cast
  ring

/-! ### Non-vacuity sanity checks -/

private noncomputable def basisSeqOne : ℕ → ℂ :=
  fun n ↦ if n = 1 then 1 else 0

private lemma basisSeqOne_hasCompactSupport : HasCompactSupport basisSeqOne := by
  refine HasCompactSupport.of_support_subset_isCompact (Set.finite_singleton 1).isCompact ?_
  intro n hn
  simp only [Function.mem_support, basisSeqOne, ne_eq, ite_eq_right_iff, one_ne_zero,
    imp_false, not_not] at hn
  simp [hn]

private lemma basisSeqOne_zero : basisSeqOne 0 = 0 := by simp [basisSeqOne]

private lemma basisSeqOne_ne_zero : basisSeqOne ≠ 0 := by
  intro h
  have h1 : basisSeqOne 1 = 0 := congrFun h 1
  simp [basisSeqOne] at h1

/-- Non-vacuity check for Theorem 3.4 (`improved_linear_copson`) at $\alpha = 1/2$ and
$A = \mathbf{1}_{\{1\}}$. -/
theorem improved_linear_copson_nonvacuous :
    let A : ℕ → ℂ := fun n ↦ if n = 1 then 1 else 0
    let α : ℝ := 1 / 2
    ((α - 1) ^ 2 / 4) *
        ∑' n : ℕ, ((n + 1 : ℝ) / (((n + 1 : ℝ) * ((n + 1 : ℝ) + 1) / 2) ^ (2 - α))) *
          ‖A (n + 1)‖ ^ 2 <
      ∑' n : ℕ, linearCopsonWeight α (n + 1) * ‖A (n + 1)‖ ^ 2 ∧
    ∑' n : ℕ, linearCopsonWeight α (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ, (((n + 1 : ℝ) * ((n + 1 : ℝ) + 1) / 2) ^ α * ‖A (n + 1) - A n‖ ^ 2) /
        (n + 1 : ℝ) :=
  improved_linear_copson basisSeqOne_hasCompactSupport basisSeqOne_zero basisSeqOne_ne_zero
    ⟨by norm_num, by norm_num⟩

/-- Non-vacuity check for Theorem 3.7 (`improved_cubic_copson`) at $\alpha = 1/4$ and
$A = \mathbf{1}_{\{1\}}$. -/
theorem improved_cubic_copson_nonvacuous :
    let A : ℕ → ℂ := fun n ↦ if n = 1 then 1 else 0
    let α : ℝ := 1 / 4
    ((α - 1) ^ 2 / 4) *
        ∑' n : ℕ,
          ((n + 1 : ℝ) ^ 3 / ((((n + 1 : ℝ) * ((n + 1 : ℝ) + 1) / 2) ^ 2) ^ (2 - α))) *
            ‖A (n + 1)‖ ^ 2 <
      ∑' n : ℕ, cubicCopsonWeight α (n + 1) * ‖A (n + 1)‖ ^ 2 ∧
    ∑' n : ℕ, cubicCopsonWeight α (n + 1) * ‖A (n + 1)‖ ^ 2 ≤
      ∑' n : ℕ,
        ((((n + 1 : ℝ) * ((n + 1 : ℝ) + 1) / 2) ^ 2) ^ α * ‖A (n + 1) - A n‖ ^ 2) /
          (n + 1 : ℝ) ^ 3 :=
  improved_cubic_copson basisSeqOne_hasCompactSupport basisSeqOne_zero basisSeqOne_ne_zero
    ⟨by norm_num, by norm_num⟩

end Papers.arxiv_2508_00388
