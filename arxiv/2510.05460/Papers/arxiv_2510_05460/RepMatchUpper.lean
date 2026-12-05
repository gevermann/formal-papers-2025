module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jabari Hastings, Prasanna Ramakrishnan,
   "Fair metric distortion for matching with preferences", arXiv:2510.05460,
   https://arxiv.org/abs/2510.05460. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05460.Fairness
public import Papers.arxiv_2510_05460.RepMatch
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds for RepMatch (Section 4.1, Theorem 1.1, and Appendix B)

Formalization of Section 4.1 (`main.tex:249-359`), Theorem 1.1 (`thm:main`, `main.tex:99-101`),
and Appendix B (`main.tex:659-685`) of *Fair metric distortion for matching with preferences*
(`arXiv:2510.05460`).

## Main results

* `Papers.arxiv_2510_05460.logb_two_three_superadditive` (`clm:property-of-logartihms`,
  `main.tex:660-681`): for `c = Real.logb 2 3` and `0 < x ≤ y`, `2 * x ^ c + y ^ c ≤ (x + y) ^ c`.
* `Papers.arxiv_2510_05460.pow_logb_two_three_asymptotically_optimal` (Remark at
  `main.tex:683-685`): any function `f` with `f 1 = 1` and `2 * f x + f y ≤ f (x + y)` for
  `0 < x ≤ y` satisfies `f (2 ^ m) ≥ (2 ^ m) ^ (log_2 3)` for all `m : ℕ`.
* `Papers.arxiv_2510_05460.repMatch_topKDistortion_le` (`thm:mod-rep-match-ub-topk`,
  `main.tex:251-253`): every valid output `M` of Algorithm 1 satisfies worst-case top-`k`
  distortion `≤ 4 * k ^ 2 * (n / k) ^ (log_2 3)` (hence `O(k^2 (n/k)^{log_2 3})`).
* `Papers.arxiv_2510_05460.repMatch_fairnessRatio_le` (Corollary at `main.tex:256-258`) and
  `Papers.arxiv_2510_05460.repMatch_normDistortion_le`: worst-case fairness ratio and
  monotone symmetric norm distortion `≤ 4 * n ^ 2` (`O(n^2)`).
* `Papers.arxiv_2510_05460.repMatch_maxDistortion_le` (Corollary at `main.tex:260-262`):
  worst-case max-distortion `≤ 2 * n ^ (log_2 3)` (`O(n^{log_2 3})`).
* `Papers.arxiv_2510_05460.repMatch_main_theorem` (`thm:main`, `main.tex:99-101`): combined
  max-distortion `O(n^{log_2 3}) ⊆ O(n^{1.59})` and fairness ratio `O(n^2)` guarantee, together
  with `logb_two_three_gt_and_lt` (`1.58 < log_2 3 < 1.59`) and
  `repMatch_weight_bound_counterexample` documenting the formalization notes.
-/

public section

namespace Papers.arxiv_2510_05460

open Finset
open scoped ENNReal

/-! ### Properties of `log_2 3` (Appendix B) -/

private theorem one_lt_logb_two_three : (1 : ℝ) < Real.logb 2 3 := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  norm_num

private theorem logb_two_three_lt_two : Real.logb 2 3 < (2 : ℝ) := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  norm_num

private theorem two_rpow_logb_two_three : (2 : ℝ) ^ Real.logb 2 3 = 3 :=
  Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)

/-- Numerical bracket `1.58 < log_2 3 < 1.59`. In particular, `n ^ (log_2 3)` is `O(n ^ 1.59)`
but not `O(n ^ 1.58)`, clarifying the 2-decimal truncation `O(n^{1.58})` in `thm:main`
(`main.tex:99-101`). -/
theorem logb_two_three_gt_and_lt :
    (1.58 : ℝ) < Real.logb 2 3 ∧ Real.logb 2 3 < (1.59 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · rw [Real.logb, lt_div_iff₀ hlog2_pos]
    have hpow : ((2 : ℝ) ^ (158 : ℕ)) < ((3 : ℝ) ^ (100 : ℕ)) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  · rw [Real.logb, div_lt_iff₀ hlog2_pos]
    have hpow : ((3 : ℝ) ^ (100 : ℕ)) < ((2 : ℝ) ^ (159 : ℕ)) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith

/-- Counterexample witnessing that the intermediate weight bound `w(S) ≤ k * (|S| / k)^(log_2 3)`
stated in eq. (4) (`main.tex:338`, using `|T| ≤ k * (|T| / k)^(log_2 3)` on `main.tex:351`)
fails for `k = 4`, `|S_i| = 4`, `w(S_i) = 4`, `|S_j| = 1`, `w(S_j) = 1`: merging gives
`w(S_i ∪ S_j) = 2 * 1 + 4 = 6`, whereas `4 * (5 / 4)^(log_2 3) < 6`. -/
theorem repMatch_weight_bound_counterexample :
    (4 : ℝ) * ((5 : ℝ) / 4) ^ Real.logb 2 3 < 6 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_lt : Real.logb 2 3 < (8 : ℝ) / 5 := by
    rw [Real.logb, div_lt_iff₀ hlog2_pos]
    have hpow : ((3 : ℝ) ^ (5 : ℕ)) < ((2 : ℝ) ^ (8 : ℕ)) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have h1 : ((5 : ℝ) / 4) ^ Real.logb 2 3 < ((5 : ℝ) / 4) ^ ((8 : ℝ) / 5) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hc_lt
  have h2 : ((5 : ℝ) / 4) ^ ((8 : ℝ) / 5) < (3 : ℝ) / 2 := by
    have hpow5 : (((5 : ℝ) / 4) ^ ((8 : ℝ) / 5)) ^ (5 : ℝ) < ((3 : ℝ) / 2) ^ (5 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]
      have h8 : (8 : ℝ) / 5 * 5 = (8 : ℕ) := by norm_num
      have h5 : (5 : ℝ) = (5 : ℕ) := by norm_num
      rw [h8, h5, Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    by_contra hle
    push Not at hle
    exact hpow5.not_ge (Real.rpow_le_rpow (by norm_num) hle (by norm_num))
  linarith

/-- **Claim B.1 (`clm:property-of-logartihms`, `main.tex:660-681`)**:
for `c = log_2 3` and all `0 < x ≤ y`, `2 * x ^ c + y ^ c ≤ (x + y) ^ c`. -/
theorem logb_two_three_superadditive {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    2 * x ^ Real.logb 2 3 + y ^ Real.logb 2 3 ≤ (x + y) ^ Real.logb 2 3 := by
  set c : ℝ := Real.logb 2 3
  have hc1 : 1 < c := one_lt_logb_two_three
  have hc2 : c < 2 := logb_two_three_lt_two
  have hc0 : 0 < c := by linarith
  let g : ℝ → ℝ := fun t ↦ (t + 1) ^ c - 2 * t ^ c - 1
  let g1 : ℝ → ℝ := fun t ↦ c * (t + 1) ^ (c - 1) - 2 * c * t ^ (c - 1)
  let g2 : ℝ → ℝ := fun t ↦ c * (c - 1) * (t + 1) ^ (c - 2) - 2 * c * (c - 1) * t ^ (c - 2)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ (t + 1) ^ c) (Set.Icc 0 1) :=
      (continuousOn_id.add continuousOn_const).rpow_const (fun t _ ↦ Or.inr hc0.le)
    have h2 : ContinuousOn (fun t : ℝ ↦ 2 * t ^ c) (Set.Icc 0 1) :=
      continuousOn_const.mul (continuousOn_id.rpow_const (fun t _ ↦ Or.inr hc0.le))
    exact (h1.sub h2).sub continuousOn_const
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g1 t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < t + 1 := by linarith
    have hd1 := ((hasDerivAt_id t).add_const (1 : ℝ)).rpow_const (p := c) (Or.inl ht1.ne')
    have hd2 := ((hasDerivAt_id t).rpow_const (p := c) (Or.inl ht0.ne')).const_mul (2 : ℝ)
    have hd3 := (hd1.sub hd2).sub (hasDerivAt_const t (1 : ℝ))
    refine hd3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp [g]
    · simp only [g1, id_eq]
      ring
  have hg1_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g1 (g2 t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < t + 1 := by linarith
    have hd1 := (((hasDerivAt_id t).add_const (1 : ℝ)).rpow_const (p := c - 1)
      (Or.inl ht1.ne')).const_mul c
    have hd2 := ((hasDerivAt_id t).rpow_const (p := c - 1)
      (Or.inl ht0.ne')).const_mul (2 * c)
    have hd3 := hd1.sub hd2
    refine hd3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · simp [g1]
    · simp only [g2, id_eq]
      have hsub : c - 1 - 1 = c - 2 := by ring
      rw [hsub]
      ring
  have hderiv_eq : Set.EqOn (deriv g) g1 (Set.Ioo 0 1) :=
    fun t ht ↦ (hg_deriv t ht).deriv
  have hconc : ConcaveOn ℝ (Set.Icc 0 1) g := by
    refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1) hg_cont ?_ ?_ ?_
    · rw [interior_Icc]
      exact fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      refine (DifferentiableOn.congr (f := g1) ?_ hderiv_eq)
      exact fun t ht ↦ (hg1_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have hnhds : Set.Ioo (0 : ℝ) 1 ∈ nhds t := isOpen_Ioo.mem_nhds ht
      have hderiv2 : deriv (deriv g) t = g2 t := by
        rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem hnhds hderiv_eq),
          (hg1_deriv t ht).deriv]
      change deriv (deriv g) t ≤ 0
      rw [hderiv2]
      simp only [g2]
      have ht0 : 0 < t := ht.1
      have hcoeff : 0 < c * (c - 1) := mul_pos hc0 (by linarith)
      have hpow_le : (t + 1) ^ (c - 2) ≤ t ^ (c - 2) :=
        Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
      have htpow_pos : 0 < t ^ (c - 2) := Real.rpow_pos_of_pos ht0 _
      nlinarith
  have hg0 : g 0 = 0 := by
    simp [g, Real.zero_rpow hc0.ne']
  have hg1 : g 1 = 0 := by
    simp only [g]
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h11, two_rpow_logb_two_three, Real.one_rpow]
    norm_num
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  let t : ℝ := x / y
  have ht0 : 0 ≤ t := div_nonneg hx.le hy.le
  have ht1 : t ≤ 1 := (div_le_one hy).mpr hxy
  have hgt_nonneg : 0 ≤ g t := by
    have hcomb := hconc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr ht1) ht0 (by ring)
    have hpt : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp
    rw [hpt, hg0, hg1] at hcomb
    simpa using hcomb
  have hyc_pos : 0 < y ^ c := Real.rpow_pos_of_pos hy c
  have hmul : 0 ≤ y ^ c * g t := mul_nonneg hyc_pos.le hgt_nonneg
  have hexpand : y ^ c * g t = (x + y) ^ c - 2 * x ^ c - y ^ c := by
    simp only [g, t]
    have hsum_eq : (x / y + 1) * y = x + y := by field_simp
    have h1 : y ^ c * (x / y + 1) ^ c = (x + y) ^ c := by
      rw [mul_comm, ← Real.mul_rpow (by positivity) hy.le, hsum_eq]
    have h2 : y ^ c * (x / y) ^ c = x ^ c := by
      rw [mul_comm, ← Real.mul_rpow (by positivity) hy.le, div_mul_cancel₀ _ hy.ne']
    calc
      y ^ c * ((x / y + 1) ^ c - 2 * (x / y) ^ c - 1)
          = y ^ c * (x / y + 1) ^ c - 2 * (y ^ c * (x / y) ^ c) - y ^ c := by ring
      _ = (x + y) ^ c - 2 * x ^ c - y ^ c := by rw [h1, h2]
  linarith

/-- **Remark (Appendix B, `main.tex:683-685`)**: any function `f : ℝ → ℝ` satisfying `f 1 = 1`
and `2 * f x + f y ≤ f (x + y)` for all `0 < x ≤ y` satisfies `f (2 ^ m) ≥ (2 ^ m) ^ (log_2 3)`
for every `m : ℕ` (hence for infinitely many positive integers `n`). -/
theorem pow_logb_two_three_asymptotically_optimal {f : ℝ → ℝ}
    (hf1 : f 1 = 1) (hf : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → 2 * f x + f y ≤ f (x + y)) (m : ℕ) :
    ((2 ^ m : ℕ) : ℝ) ^ Real.logb 2 3 ≤ f ((2 ^ m : ℕ) : ℝ) := by
  have hpow_eq : ((2 ^ m : ℕ) : ℝ) ^ Real.logb 2 3 = (3 : ℝ) ^ m := by
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
      mul_comm, Real.rpow_mul (by norm_num), two_rpow_logb_two_three, Real.rpow_natCast]
  rw [hpow_eq]
  clear hpow_eq
  induction m with
  | zero => simp [hf1]
  | succ m ih =>
    have hpos : (0 : ℝ) < (2 ^ m : ℕ) := by positivity
    have hstep := hf hpos le_rfl
    have hadd : ((2 ^ m : ℕ) : ℝ) + ((2 ^ m : ℕ) : ℝ) = ((2 ^ (m + 1) : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hadd] at hstep
    rw [pow_succ']
    linarith

/-! ### Weight-growth helper for Theorem 4.1 -/

private def weightScale (k : ℕ) : ℝ :=
  if k = 1 then 1 else 2

private theorem weightScale_pos (k : ℕ) : 0 < weightScale k := by
  unfold weightScale; split_ifs <;> norm_num

/-- Upper bound `w(S)` maintained inductively along Algorithm 1 merges (with constant `1` for
`k = 1` and constant `2` for `k ≥ 2` when `|S| > k`). -/
private noncomputable def weightBound (k s : ℕ) : ℝ :=
  if s ≤ k then (s : ℝ)
  else weightScale k * (k : ℝ) * ((s : ℝ) / (k : ℝ)) ^ Real.logb 2 3

private theorem weightBound_le_total {n k s : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hsn : s ≤ n) :
    weightBound k s ≤ weightScale k * (k : ℝ) * ((n : ℝ) / (k : ℝ)) ^ Real.logb 2 3 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hnk_ge1 : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := (one_le_div hk_pos).mpr (Nat.cast_le.mpr hkn)
  have hsc : 1 ≤ weightScale k := by unfold weightScale; split_ifs <;> norm_num
  unfold weightBound
  split_ifs with hsk
  · have hrpow_ge1 : (1 : ℝ) ≤ ((n : ℝ) / (k : ℝ)) ^ Real.logb 2 3 :=
      Real.one_le_rpow hnk_ge1 (by linarith [one_lt_logb_two_three])
    have hk_le : (k : ℝ) ≤ weightScale k * (k : ℝ) := by nlinarith
    have hmul : (k : ℝ) * 1 ≤
        (weightScale k * (k : ℝ)) * ((n : ℝ) / (k : ℝ)) ^ Real.logb 2 3 :=
      mul_le_mul hk_le hrpow_ge1 zero_le_one (by positivity)
    have hs_le : (s : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hsk
    linarith
  · gcongr
    linarith [one_lt_logb_two_three]

private theorem weightBound_merge {k s₁ s₂ : ℕ} {w₁ w₂ : ℕ}
    (hk1 : 1 ≤ k) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hge : s₂ ≤ s₁)
    (hw₁ : (w₁ : ℝ) ≤ weightBound k s₁) (hw₂ : (w₂ : ℝ) ≤ weightBound k s₂) :
    (if s₁ + s₂ ≤ k then (max (2 * w₂) w₁ : ℕ) else 2 * w₂ + w₁ : ℝ) ≤
      weightBound k (s₁ + s₂) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  set c : ℝ := Real.logb 2 3
  have hc1 : 1 < c := one_lt_logb_two_three
  by_cases hsum : s₁ + s₂ ≤ k
  · simp only [hsum, ↓reduceIte, weightBound]
    have h1 : s₁ ≤ k := by omega
    have h2 : s₂ ≤ k := by omega
    simp only [weightBound, h1, h2, ↓reduceIte] at hw₁ hw₂
    push_cast
    rw [max_le_iff]
    constructor
    · have : (s₂ : ℝ) ≤ (s₁ : ℝ) := Nat.cast_le.mpr hge
      linarith
    · linarith
  · simp only [hsum, ↓reduceIte, weightBound]
    push_cast
    have hsum_gt : k < s₁ + s₂ := by omega
    by_cases h1 : s₁ ≤ k
    · -- Both s₁ ≤ k and s₂ ≤ k, with s₁ + s₂ > k.
      have h2 : s₂ ≤ k := by omega
      simp only [weightBound, h1, h2, ↓reduceIte] at hw₁ hw₂
      by_cases hk_eq1 : k = 1
      · -- When k = 1, s₁ = s₂ = 1 so 2 s₂ + s₁ = 3 = 2^c.
        have hs1_eq : s₁ = 1 := by omega
        have hs2_eq : s₂ = 1 := by omega
        subst hk_eq1 hs1_eq hs2_eq
        simp only [weightScale, ↓reduceIte, Nat.cast_one, div_one, one_mul]
        simp only [Nat.cast_one] at hw₁ hw₂
        have h11 : (1 : ℝ) + 1 = 2 := by norm_num
        rw [h11, two_rpow_logb_two_three]
        linarith
      · have hsc : weightScale k = 2 := by simp [weightScale, hk_eq1]
        rw [hsc]
        have hratio_ge1 : (1 : ℝ) ≤ ((s₁ : ℝ) + (s₂ : ℝ)) / (k : ℝ) :=
          (one_le_div hk_pos).mpr (by exact_mod_cast hsum_gt.le)
        have hrpow_ge : ((s₁ : ℝ) + (s₂ : ℝ)) / (k : ℝ) ≤
            (((s₁ : ℝ) + (s₂ : ℝ)) / (k : ℝ)) ^ c := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hratio_ge1 hc1.le
        have hcancel : (k : ℝ) * (((s₁ : ℝ) + (s₂ : ℝ)) / (k : ℝ)) = (s₁ : ℝ) + (s₂ : ℝ) :=
          mul_div_cancel₀ _ hk_pos.ne'
        have h21 : 2 * (s₂ : ℝ) + (s₁ : ℝ) ≤ 2 * ((s₁ : ℝ) + (s₂ : ℝ)) := by
          have : (0 : ℝ) ≤ (s₁ : ℝ) := Nat.cast_nonneg s₁
          linarith
        nlinarith [mul_le_mul_of_nonneg_left hrpow_ge (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))]
    · -- s₁ > k.
      have h1gt : k < s₁ := by omega
      by_cases h2 : s₂ ≤ k
      · -- s₁ > k and s₂ ≤ k.
        simp only [weightBound, h1, h2, ↓reduceIte] at hw₁ hw₂
        by_cases hk_eq1 : k = 1
        · -- When k = 1, s₂ = 1, so s₂ = k * (s₂ / k)^c!
          have hs2_eq : s₂ = 1 := by omega
          subst hk_eq1 hs2_eq
          simp only [weightScale, ↓reduceIte, Nat.cast_one, div_one, one_mul] at hw₁ hw₂ ⊢
          have hsup := logb_two_three_superadditive (x := 1) (y := (s₁ : ℝ))
            (by norm_num) (by exact_mod_cast hs₁)
          rw [Real.one_rpow, add_comm (1 : ℝ) (s₁ : ℝ)] at hsup
          linarith
        · have hsc : weightScale k = 2 := by simp [weightScale, hk_eq1]
          rw [hsc] at hw₁ ⊢
          let x : ℝ := (s₂ : ℝ) / (k : ℝ)
          let y : ℝ := (s₁ : ℝ) / (k : ℝ)
          have hx_pos : 0 < x := div_pos (Nat.cast_pos.mpr (by omega)) hk_pos
          have hy_ge1 : 1 ≤ y := (one_le_div hk_pos).mpr (Nat.cast_le.mpr h1gt.le)
          have hxy_ge1 : 1 ≤ x + y := by linarith
          have hy_pow_ge1 : 1 ≤ (x + y) ^ (c - 1) :=
            Real.one_le_rpow hxy_ge1 (by linarith)
          have hy_pow_mono : y ^ (c - 1) ≤ (x + y) ^ (c - 1) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
          have hsplit : (x + y) ^ c = (x + y) * (x + y) ^ (c - 1) := by
            conv_lhs => rw [show c = 1 + (c - 1) by ring]
            rw [Real.rpow_add (by linarith), Real.rpow_one]
          have hysplit : y ^ c = y * y ^ (c - 1) := by
            conv_lhs => rw [show c = 1 + (c - 1) by ring]
            rw [Real.rpow_add (by linarith), Real.rpow_one]
          have hineq : x + y ^ c ≤ (x + y) ^ c := by
            rw [hsplit, hysplit]
            nlinarith
          have hxy_eq : x + y = ((s₁ : ℝ) + (s₂ : ℝ)) / (k : ℝ) := by
            simp only [x, y]; ring
          have hs2_eq : (s₂ : ℝ) = (k : ℝ) * x := (mul_div_cancel₀ _ hk_pos.ne').symm
          rw [← hxy_eq]
          nlinarith [mul_le_mul_of_nonneg_left hineq (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))]
      · -- Both s₁ > k and s₂ > k: direct application of Claim B.1.
        simp only [weightBound, h1, h2, ↓reduceIte] at hw₁ hw₂
        have hx_pos : 0 < (s₂ : ℝ) / (k : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hk_pos
        have hxy : (s₂ : ℝ) / (k : ℝ) ≤ (s₁ : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hge) hk_pos.le
        have hsup := logb_two_three_superadditive hx_pos hxy
        have hadd : (s₂ : ℝ) / (k : ℝ) + (s₁ : ℝ) / (k : ℝ) = ((s₁ : ℝ) + (s₂ : ℝ)) / (k : ℝ) := by
          ring
        rw [hadd] at hsup
        have hcoeff : 0 ≤ weightScale k * (k : ℝ) :=
          mul_nonneg (weightScale_pos k).le hk_pos.le
        have hmul := mul_le_mul_of_nonneg_left hsup hcoeff
        linarith

/-! ### Main RepMatch upper-bound invariant and Theorem 4.1 -/

/-- Key invariant maintained by every cluster during Algorithm 1 (`main.tex:274-276`, eq. (2),
paired with the repaired weight bound `weightBound`). -/
private def ClusterInv {n : ℕ} (k : ℕ) (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (Mopt : Equiv.Perm (Fin n)) (c : RepCluster n) : Prop :=
  ∃ w : ℕ, (w : ℝ) ≤ weightBound k c.agents.card ∧
    ∀ a ∈ c.agents,
      agentAgentDist d a c.rep + agentDist d a (Mopt a) ≤
        (w : ℝ) * restrictedTopKCost k d Mopt c.agents

private theorem rep_topItem_bound {n : ℕ} {k : ℕ} {d : PseudoMetricSpace (Fin n ⊕ Fin n)}
    {σ : Profile n} (hd : IsConsistent d σ) {Mopt : Equiv.Perm (Fin n)}
    {c : RepCluster n} {w : ℕ}
    (hinv : ∀ a ∈ c.agents,
      agentAgentDist d a c.rep + agentDist d a (Mopt a) ≤
        (w : ℝ) * restrictedTopKCost k d Mopt c.agents)
    {b : Fin n} (hb : b ∈ topItems σ c.rep c.agents.card) :
    agentDist d c.rep b ≤ (w : ℝ) * restrictedTopKCost k d Mopt c.agents := by
  refine agentDist_le_of_mem_topItems hd hb (S := c.agents.image Mopt) ?_ ?_
  · rw [Finset.card_image_of_injective _ Mopt.injective]
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    calc
      agentDist d c.rep (Mopt a)
          ≤ agentAgentDist d c.rep a + agentDist d a (Mopt a) :=
            agentDist_le_agentAgent_add d c.rep a (Mopt a)
      _ = agentAgentDist d a c.rep + agentDist d a (Mopt a) := by
            rw [agentAgentDist_comm]
      _ ≤ (w : ℝ) * restrictedTopKCost k d Mopt c.agents := hinv a ha

private theorem clusterInv_preserved {n : ℕ} {k : ℕ} (hk1 : 1 ≤ k)
    {d : PseudoMetricSpace (Fin n ⊕ Fin n)} {σ : Profile n} (hd : IsConsistent d σ)
    {Mopt : Equiv.Perm (Fin n)} {C : Finset (RepCluster n)}
    (hreach : Relation.ReflTransGen (RepMatchStep σ) (repMatchInit n) C) :
    ∀ c ∈ C, ClusterInv k d Mopt c := by
  induction hreach with
  | refl =>
    intro c hc
    rw [mem_repMatchInit_iff] at hc
    rcases hc with ⟨a, rfl⟩
    refine ⟨1, ?_, ?_⟩
    · simp only [weightBound, Finset.card_singleton, hk1, ↓reduceIte, Nat.cast_one, le_refl]
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      rw [agentAgentDist_self, zero_add, Nat.cast_one, one_mul,
        restrictedTopKCost_singleton hk1 d Mopt x]
  | tail hreach' hstep ih =>
    have hpart := isClusterPartition_of_reflTransGen (isClusterPartition_repMatchInit n) hreach'
    rw [repMatchStep_iff] at hstep
    rcases hstep with ⟨c₁, hc₁, c₂, hc₂, hne, hge, ⟨b, hb₁, hb₂⟩, rfl⟩
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_erase] at hc
    rcases hc with rfl | ⟨_, _, hcC⟩
    · obtain ⟨w₁, hw₁_bd, hw₁_inv⟩ := ih c₁ hc₁
      obtain ⟨w₂, hw₂_bd, hw₂_inv⟩ := ih c₂ hc₂
      have hdisj : Disjoint c₁.agents c₂.agents := hpart.pairwise_disjoint c₁ hc₁ c₂ hc₂ hne
      have hcard_union : (c₁.agents ∪ c₂.agents).card = c₁.agents.card + c₂.agents.card :=
        Finset.card_union_of_disjoint hdisj
      have hs₁ : 1 ≤ c₁.agents.card := Finset.card_pos.mpr ⟨c₁.rep, c₁.rep_mem⟩
      have hs₂ : 1 ≤ c₂.agents.card := Finset.card_pos.mpr ⟨c₂.rep, c₂.rep_mem⟩
      let w : ℕ :=
        if c₁.agents.card + c₂.agents.card ≤ k then max (2 * w₂) w₁ else 2 * w₂ + w₁
      refine ⟨w, ?_, ?_⟩
      · rw [mergeCluster_agents, hcard_union]
        have hbm := weightBound_merge hk1 hs₁ hs₂ hge hw₁_bd hw₂_bd
        simpa [w] using hbm
      · -- Shared lower bound on `w * cost_k(Mopt|_{S₁ ∪ S₂})`.
        have hcost_comb :
            2 * (w₂ : ℝ) * restrictedTopKCost k d Mopt c₂.agents +
              (w₁ : ℝ) * restrictedTopKCost k d Mopt c₁.agents ≤
              (w : ℝ) * restrictedTopKCost k d Mopt (c₁.agents ∪ c₂.agents) := by
          have hc1_nn := restrictedTopKCost_nonneg k d Mopt c₁.agents
          have hc2_nn := restrictedTopKCost_nonneg k d Mopt c₂.agents
          by_cases hsum : c₁.agents.card + c₂.agents.card ≤ k
          · have hw_eq : (w : ℝ) = max (2 * (w₂ : ℝ)) (w₁ : ℝ) := by
              simp only [w, hsum, ↓reduceIte]; push_cast; rfl
            rw [hw_eq, restrictedTopKCost_union_of_card_le d Mopt hdisj (by omega)]
            have hm1 : (w₁ : ℝ) ≤ max (2 * (w₂ : ℝ)) (w₁ : ℝ) := le_max_right _ _
            have hm2 : 2 * (w₂ : ℝ) ≤ max (2 * (w₂ : ℝ)) (w₁ : ℝ) := le_max_left _ _
            nlinarith
          · have hw_eq : (w : ℝ) = 2 * (w₂ : ℝ) + (w₁ : ℝ) := by
              simp only [w, hsum, ↓reduceIte]; push_cast; rfl
            rw [hw_eq]
            have hle1 : restrictedTopKCost k d Mopt c₁.agents ≤
                restrictedTopKCost k d Mopt (c₁.agents ∪ c₂.agents) :=
              restrictedTopKCost_mono k d Mopt Finset.subset_union_left
            have hle2 : restrictedTopKCost k d Mopt c₂.agents ≤
                restrictedTopKCost k d Mopt (c₁.agents ∪ c₂.agents) :=
              restrictedTopKCost_mono k d Mopt Finset.subset_union_right
            have hw1_nn : (0 : ℝ) ≤ w₁ := Nat.cast_nonneg w₁
            have hw2_nn : (0 : ℝ) ≤ w₂ := Nat.cast_nonneg w₂
            nlinarith
        have hdb₁ : agentDist d c₁.rep b ≤ (w₁ : ℝ) * restrictedTopKCost k d Mopt c₁.agents :=
          rep_topItem_bound hd hw₁_inv hb₁
        have hdb₂ : agentDist d c₂.rep b ≤ (w₂ : ℝ) * restrictedTopKCost k d Mopt c₂.agents :=
          rep_topItem_bound hd hw₂_inv hb₂
        intro a ha
        rw [mergeCluster_agents, Finset.mem_union] at ha
        rw [mergeCluster_agents, mergeCluster_rep]
        rcases ha with ha₁ | ha₂
        · have hw1_le : (w₁ : ℝ) ≤ (w : ℝ) := by
            by_cases hsum : c₁.agents.card + c₂.agents.card ≤ k
            · simp only [w, hsum, ↓reduceIte]; exact_mod_cast le_max_right (2 * w₂) w₁
            · simp only [w, hsum, ↓reduceIte]; exact_mod_cast Nat.le_add_left w₁ (2 * w₂)
          have hle1 : restrictedTopKCost k d Mopt c₁.agents ≤
              restrictedTopKCost k d Mopt (c₁.agents ∪ c₂.agents) :=
            restrictedTopKCost_mono k d Mopt Finset.subset_union_left
          calc
            agentAgentDist d a c₁.rep + agentDist d a (Mopt a)
                ≤ (w₁ : ℝ) * restrictedTopKCost k d Mopt c₁.agents := hw₁_inv a ha₁
            _ ≤ (w : ℝ) * restrictedTopKCost k d Mopt (c₁.agents ∪ c₂.agents) :=
              mul_le_mul hw1_le hle1 (restrictedTopKCost_nonneg k d Mopt c₁.agents)
                (Nat.cast_nonneg w)
        · have htri1 : agentAgentDist d a c₁.rep ≤
              agentAgentDist d a c₂.rep + agentAgentDist d c₂.rep c₁.rep :=
            agentAgentDist_triangle d a c₂.rep c₁.rep
          have htri2 : agentAgentDist d c₂.rep c₁.rep ≤
              agentDist d c₂.rep b + agentDist d c₁.rep b :=
            agentAgentDist_le_add_item d c₂.rep b c₁.rep
          have ha_inv := hw₂_inv a ha₂
          linarith
    · exact ih c hcC

/-- Pointwise bound on every agent's cost under any valid RepMatch output matching. -/
private theorem repMatch_agentDist_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {σ : Profile n} {M : Equiv.Perm (Fin n)} (hM : RepMatchOutput σ M)
    {d : PseudoMetricSpace (Fin n ⊕ Fin n)} (hd : IsConsistent d σ)
    (Mopt : Equiv.Perm (Fin n)) (a : Fin n) :
    agentDist d a (M a) ≤
      2 * weightScale k * (k : ℝ) * ((n : ℝ) / (k : ℝ)) ^ Real.logb 2 3 * topKCost k d Mopt := by
  rw [repMatchOutput_iff] at hM
  rcases hM with ⟨C, hreach, _, hassign⟩
  have hpart := isClusterPartition_of_reflTransGen (isClusterPartition_repMatchInit n) hreach
  obtain ⟨c, hcC, hac⟩ := hpart.covers a
  obtain ⟨w, hw_bd, hw_inv⟩ := clusterInv_preserved hk1 hd hreach c hcC
  have hMa : M a ∈ topItems σ c.rep c.agents.card := hassign c hcC a hac
  have h1 : agentAgentDist d a c.rep ≤ (w : ℝ) * restrictedTopKCost k d Mopt c.agents := by
    have := hw_inv a hac
    have hnn := agentDist_nonneg d a (Mopt a)
    linarith
  have h2 : agentDist d c.rep (M a) ≤ (w : ℝ) * restrictedTopKCost k d Mopt c.agents :=
    rep_topItem_bound hd hw_inv hMa
  have htri : agentDist d a (M a) ≤ agentAgentDist d a c.rep + agentDist d c.rep (M a) :=
    agentDist_le_agentAgent_add d a c.rep (M a)
  have hcard_le : c.agents.card ≤ n := by simpa using Finset.card_le_univ c.agents
  have hw_tot : (w : ℝ) ≤ weightScale k * (k : ℝ) * ((n : ℝ) / (k : ℝ)) ^ Real.logb 2 3 :=
    hw_bd.trans (weightBound_le_total hk1 hkn hcard_le)
  have hcost_le : restrictedTopKCost k d Mopt c.agents ≤ topKCost k d Mopt :=
    restrictedTopKCost_le_topKCost k d Mopt c.agents
  have hcost_nn := restrictedTopKCost_nonneg k d Mopt c.agents
  have hbound_nn : 0 ≤ weightScale k * (k : ℝ) * ((n : ℝ) / (k : ℝ)) ^ Real.logb 2 3 := by
    have := weightScale_pos k
    positivity
  have hprod : (w : ℝ) * restrictedTopKCost k d Mopt c.agents ≤
      weightScale k * (k : ℝ) * ((n : ℝ) / (k : ℝ)) ^ Real.logb 2 3 * topKCost k d Mopt :=
    mul_le_mul hw_tot hcost_le hcost_nn hbound_nn
  linarith

/-- **Theorem 4.1 (`thm:mod-rep-match-ub-topk`, `main.tex:251-253`)**:
for every `1 ≤ k ≤ n`, every ordinal instance `σ`, and every valid output matching `M` of
Algorithm 1 (`alg:rep-match`), the worst-case top-`k` distortion is at most
`4 * k ^ 2 * (n / k) ^ (log_2 3)` (hence `O(k^2 (n / k)^{log_2 3})`). -/
theorem repMatch_topKDistortion_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {σ : Profile n} {M : Equiv.Perm (Fin n)} (hM : RepMatchOutput σ M) :
    worstCaseTopKDistortion k M σ ≤
      ENNReal.ofReal (4 * (k : ℝ) ^ 2 * ((n : ℝ) / (k : ℝ)) ^ Real.logb 2 3) := by
  have hcoeff_nn : 0 ≤ 4 * (k : ℝ) ^ 2 * ((n : ℝ) / (k : ℝ)) ^ Real.logb 2 3 := by positivity
  rw [worstCaseTopKDistortion_le_ofReal_iff hcoeff_nn]
  intro d hd
  obtain ⟨Mopt, hMopt⟩ := exists_optTopKCost k d
  rw [← hMopt, topKCost_eq, topKCostOfVec_le_iff]
  intro S hS
  rw [min_eq_left hkn] at hS
  have hsc_le : weightScale k ≤ 2 := by unfold weightScale; split_ifs <;> norm_num
  have hpt : ∀ a ∈ S, costVec d M a ≤
      4 * (k : ℝ) * ((n : ℝ) / (k : ℝ)) ^ Real.logb 2 3 * topKCost k d Mopt := by
    intro a _
    rw [costVec_apply]
    refine (repMatch_agentDist_le hk1 hkn hM hd Mopt a).trans ?_
    have hnn : 0 ≤ (k : ℝ) * ((n : ℝ) / (k : ℝ)) ^ Real.logb 2 3 * topKCost k d Mopt :=
      mul_nonneg (by positivity) (topKCost_nonneg k d Mopt)
    have hrew : 2 * weightScale k * (k : ℝ) * ((n : ℝ) / (k : ℝ)) ^ Real.logb 2 3 *
        topKCost k d Mopt =
        (2 * weightScale k) * ((k : ℝ) * ((n : ℝ) / (k : ℝ)) ^ Real.logb 2 3 *
          topKCost k d Mopt) := by ring
    have hrew2 : 4 * (k : ℝ) * ((n : ℝ) / (k : ℝ)) ^ Real.logb 2 3 * topKCost k d Mopt =
        4 * ((k : ℝ) * ((n : ℝ) / (k : ℝ)) ^ Real.logb 2 3 * topKCost k d Mopt) := by ring
    rw [hrew, hrew2]
    exact mul_le_mul_of_nonneg_right (by linarith) hnn
  calc
    ∑ a ∈ S, costVec d M a
        ≤ ∑ _a ∈ S, (4 * (k : ℝ) * ((n : ℝ) / (k : ℝ)) ^ Real.logb 2 3 * topKCost k d Mopt) :=
          Finset.sum_le_sum hpt
    _ = (k : ℝ) * (4 * (k : ℝ) * ((n : ℝ) / (k : ℝ)) ^ Real.logb 2 3 * topKCost k d Mopt) := by
          simp [hS]
    _ = 4 * (k : ℝ) ^ 2 * ((n : ℝ) / (k : ℝ)) ^ Real.logb 2 3 * topKCost k d Mopt := by ring

/-- **Corollary (Section 4.1, `main.tex:260-262`)**:
for every `n ≥ 1`, every ordinal instance `σ`, and every valid output `M` of Algorithm 1,
the worst-case max-distortion is at most `2 * n ^ (log_2 3)` (`O(n^{log_2 3})`). -/
theorem repMatch_maxDistortion_le {n : ℕ} (hn : 1 ≤ n)
    {σ : Profile n} {M : Equiv.Perm (Fin n)} (hM : RepMatchOutput σ M) :
    worstCaseTopKDistortion 1 M σ ≤ ENNReal.ofReal (2 * (n : ℝ) ^ Real.logb 2 3) := by
  have hcoeff_nn : 0 ≤ 2 * (n : ℝ) ^ Real.logb 2 3 := by positivity
  rw [worstCaseTopKDistortion_le_ofReal_iff hcoeff_nn]
  intro d hd
  obtain ⟨Mopt, hMopt⟩ := exists_optTopKCost 1 d
  rw [← hMopt, topKCost_one_le_iff hn]
  intro a
  have hpt := repMatch_agentDist_le (k := 1) le_rfl hn hM hd Mopt a
  simpa [weightScale] using hpt

/-- **Corollary (Section 4.1, `main.tex:256-258`)**:
for every `n ≥ 1`, every ordinal instance `σ`, and every valid output `M` of Algorithm 1,
the worst-case fairness ratio is at most `4 * n ^ 2` (`O(n^2)`). -/
theorem repMatch_fairnessRatio_le {n : ℕ} (hn : 1 ≤ n)
    {σ : Profile n} {M : Equiv.Perm (Fin n)} (hM : RepMatchOutput σ M) :
    worstCaseFairnessRatio M σ ≤ ENNReal.ofReal (4 * (n : ℝ) ^ 2) := by
  rw [worstCaseFairnessRatio_le_iff]
  intro d hd
  rw [fairnessRatio_le_iff]
  intro k hk1 hkn
  refine (le_worstCaseTopKDistortion hd).trans ((repMatch_topKDistortion_le hk1 hkn hM).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  set c : ℝ := Real.logb 2 3
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hkn_r : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
  have hc2 : 0 ≤ 2 - c := by linarith [logb_two_three_lt_two]
  have hpow : (k : ℝ) ^ 2 * ((n : ℝ) / (k : ℝ)) ^ c = (n : ℝ) ^ c * (k : ℝ) ^ (2 - c) := by
    rw [Real.div_rpow hn_pos.le hk_pos.le,
      show (k : ℝ) ^ (2 : ℕ) = (k : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two],
      show (k : ℝ) ^ (2 - c) = (k : ℝ) ^ (2 : ℝ) / (k : ℝ) ^ c from Real.rpow_sub hk_pos 2 c]
    ring
  have hmono : (k : ℝ) ^ (2 - c) ≤ (n : ℝ) ^ (2 - c) :=
    Real.rpow_le_rpow hk_pos.le hkn_r hc2
  have hcomb : (n : ℝ) ^ c * (n : ℝ) ^ (2 - c) = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_add hn_pos, show c + (2 - c) = (2 : ℝ) by ring, Real.rpow_two]
  have hnc_nn : 0 ≤ (n : ℝ) ^ c := by positivity
  calc
    4 * (k : ℝ) ^ 2 * ((n : ℝ) / (k : ℝ)) ^ c
        = 4 * ((n : ℝ) ^ c * (k : ℝ) ^ (2 - c)) := by rw [← hpow]; ring
    _ ≤ 4 * ((n : ℝ) ^ c * (n : ℝ) ^ (2 - c)) := by
          gcongr
    _ = 4 * (n : ℝ) ^ 2 := by rw [hcomb]

/-- Every monotone symmetric norm (or seminorm) `f` has worst-case `f`-distortion at most
`4 * n ^ 2` under Algorithm 1 (combining `repMatch_fairnessRatio_le` with the
Goel–Hulett–Krishnaswamy proposition). -/
theorem repMatch_normDistortion_le {n : ℕ} (hn : 1 ≤ n)
    {f : Seminorm ℝ (Fin n → ℝ)} (hf : IsMonotoneSymmetric f)
    {σ : Profile n} {M : Equiv.Perm (Fin n)} (hM : RepMatchOutput σ M) :
    worstCaseNormDistortion f M σ ≤ ENNReal.ofReal (4 * (n : ℝ) ^ 2) :=
  worstCaseNormDistortion_le_of_fairnessRatio_le hf (repMatch_fairnessRatio_le hn hM)

/-- **Theorem 1.1 (`thm:main`, `main.tex:99-101`)**:
Algorithm 1 guarantees worst-case max-distortion `≤ 2 * n ^ (log_2 3)` (hence `≤ 2 * n ^ 1.59`,
since `1.58 < log_2 3 < 1.59`) and worst-case fairness ratio `≤ 4 * n ^ 2` (`O(n^2)`). -/
theorem repMatch_main_theorem {n : ℕ} (hn : 1 ≤ n)
    {σ : Profile n} {M : Equiv.Perm (Fin n)} (hM : RepMatchOutput σ M) :
    worstCaseTopKDistortion 1 M σ ≤ ENNReal.ofReal (2 * (n : ℝ) ^ Real.logb 2 3) ∧
    worstCaseTopKDistortion 1 M σ ≤ ENNReal.ofReal (2 * (n : ℝ) ^ (1.59 : ℝ)) ∧
    worstCaseFairnessRatio M σ ≤ ENNReal.ofReal (4 * (n : ℝ) ^ 2) := by
  have hmax := repMatch_maxDistortion_le hn hM
  have hfair := repMatch_fairnessRatio_le hn hM
  have h159 : worstCaseTopKDistortion 1 M σ ≤ ENNReal.ofReal (2 * (n : ℝ) ^ (1.59 : ℝ)) := by
    refine hmax.trans (ENNReal.ofReal_le_ofReal ?_)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpow := Real.rpow_le_rpow_of_exponent_le hn1 logb_two_three_gt_and_lt.2.le
    linarith
  exact ⟨hmax, h159, hfair⟩

end Papers.arxiv_2510_05460
