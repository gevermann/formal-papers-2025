module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sela Fried, Toufik Mansour, Mark Shattuck,
   "Counting k-ary words by number of adjacency differences of a prescribed size",
   arXiv:2504.03013, https://arxiv.org/abs/2504.03013. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03013.SetPartitionsEGFCol

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bivariate Exponential Generating Function $Q(x, y)$ and Theorem 4.3

This module formalizes the bivariate exponential generating function $Q(x, y)$, the truncated
exponential $\exp_m(z)$, the 1D integrating-factor proof of Theorem 4.3 (`\label{thqqs}`,
`main.tex`, lines 405–438), and the extracted coefficient integral
formula for $Q_k(x)$ (`main.tex`, lines 441–446).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

/-! ## Truncated exponential and bivariate EGF $Q(x, y)$ -/

/-- Truncated exponential polynomial $\exp_m(z) = \sum_{j=0}^{m} \frac{z^j}{j!}$. -/
noncomputable def truncExp (m : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), z ^ j / (j.factorial : ℝ)

theorem truncExp_def (m : ℕ) (z : ℝ) :
    truncExp m z = ∑ j ∈ Finset.range (m + 1), z ^ j / (j.factorial : ℝ) :=
  (rfl)

theorem continuous_truncExp (m : ℕ) : Continuous (truncExp m) := by
  have h : truncExp m = fun z ↦ ∑ j ∈ Finset.range (m + 1), z ^ j / (j.factorial : ℝ) :=
    funext fun z ↦ truncExp_def m z
  rw [h]
  fun_prop

private theorem hasSum_tail_exp (m : ℕ) (z : ℝ) :
    HasSum (fun k : ℕ ↦ z ^ (k + m) / ((k + m).factorial : ℝ))
      (Real.exp z - ∑ j ∈ Finset.range m, z ^ j / (j.factorial : ℝ)) := by
  have hexp : HasSum (fun j : ℕ ↦ z ^ j / (j.factorial : ℝ)) (Real.exp z) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  exact (hasSum_nat_add_iff' m (f := fun j : ℕ ↦ z ^ j / (j.factorial : ℝ))).mpr hexp

/-- Bivariate exponential generating function $Q(x, y) = \sum_{k \ge s + 1} Q_k(x) y^k$. -/
noncomputable def partEGF (s : ℕ) (x y : ℝ) : ℝ :=
  ∑' k : ℕ, partEGFCol (k + s + 1) s x * y ^ (k + s + 1)

theorem partEGF_def (s : ℕ) (x y : ℝ) :
    partEGF s x y = ∑' k : ℕ, partEGFCol (k + s + 1) s x * y ^ (k + s + 1) :=
  (rfl)

@[simp]
theorem partEGF_zero_left (s : ℕ) (y : ℝ) : partEGF s 0 y = 0 := by
  simp [partEGF_def]

theorem partEGF_eq_tsum_all (s : ℕ) (x y : ℝ) :
    partEGF s x y = ∑' k : ℕ, partEGFCol k s x * y ^ k := by
  rw [partEGF_def]
  have hsum : Summable fun k : ℕ ↦ partEGFCol k s x * y ^ k := by
    have hdom : Summable fun k : ℕ ↦
        ((Real.exp (2 * |x|) - 1) * |y|) ^ k / (k.factorial : ℝ) :=
      Real.summable_pow_div_factorial _
    refine Summable.of_norm_bounded hdom fun k ↦ ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs y, mul_pow, mul_div_right_comm]
    have hle := norm_partEGFCol_le k s (abs_nonneg x) le_rfl
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hsplit := hsum.sum_add_tsum_nat_add (s + 1)
  have hfin : (∑ i ∈ Finset.range (s + 1), partEGFCol i s x * y ^ i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [partEGFCol_eq_zero_of_le (by have := Finset.mem_range.mp hi; omega), zero_mul]
  rw [hfin, zero_add] at hsplit
  rw [← hsplit]
  refine tsum_congr fun k ↦ ?_
  have hidx : k + s + 1 = k + (s + 1) := by omega
  rw [hidx]

theorem partEGF_eq_tsum_x (s : ℕ) (x y : ℝ) :
    partEGF s x y =
      ∑' n : ℕ,
        (∑ k ∈ Finset.Icc (s + 1) n, (totalPartitionAscDiff n k s : ℝ) * y ^ k) *
          x ^ n / (n.factorial : ℝ) := by
  let f : ℕ × ℕ → ℝ := fun p ↦
    (totalPartitionAscDiff p.2 (p.1 + s + 1) s : ℝ) * x ^ p.2 / (p.2.factorial : ℝ) *
      y ^ (p.1 + s + 1)
  let g : ℕ × ℕ → ℝ := fun p ↦
    (p.2.stirlingSecond (p.1 + s + 1) : ℝ) * (2 * |x|) ^ p.2 / (p.2.factorial : ℝ) *
      |y| ^ (p.1 + s + 1)
  have hg_col : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ g (k, n))
        (((Real.exp (2 * |x|) - 1) * |y|) ^ (k + s + 1) / ((k + s + 1).factorial : ℝ)) := by
    intro k
    have h := (Real.hasSum_stirlingSecond_div_factorial (k + s + 1) (2 * |x|)).mul_right
      (|y| ^ (k + s + 1))
    refine h.trans_eq ?_
    rw [mul_pow, mul_div_right_comm]
  have hg_summable : Summable g := by
    rw [summable_prod_of_nonneg (fun p ↦ by dsimp only [g]; positivity)]
    refine ⟨fun k ↦ (hg_col k).summable, ?_⟩
    have htsum : (fun k : ℕ ↦ ∑' n : ℕ, g (k, n)) =
        fun k : ℕ ↦ ((Real.exp (2 * |x|) - 1) * |y|) ^ (k + s + 1) / ((k + s + 1).factorial : ℝ) :=
      funext fun k ↦ (hg_col k).tsum_eq
    rw [htsum]
    have h := (summable_nat_add_iff (s + 1)).mpr
      (Real.summable_pow_div_factorial ((Real.exp (2 * |x|) - 1) * |y|))
    exact h.congr fun k ↦ by rw [add_assoc]
  have hf_summable : Summable f := by
    refine Summable.of_norm_bounded hg_summable fun p ↦ ?_
    dsimp only [f, g]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_pow, Nat.abs_cast, Nat.abs_cast,
      mul_pow]
    have hq : (totalPartitionAscDiff p.2 (p.1 + s + 1) s : ℝ) ≤
        (p.2 : ℝ) * (p.2.stirlingSecond (p.1 + s + 1) : ℝ) := by
      exact_mod_cast totalPartitionAscDiff_le p.2 (p.1 + s + 1) s
    have hn : (p.2 : ℝ) ≤ (2 : ℝ) ^ p.2 := by
      have h := nat_add_one_le_two_pow p.2
      exact_mod_cast (by omega : p.2 ≤ 2 ^ p.2)
    have hnum : (totalPartitionAscDiff p.2 (p.1 + s + 1) s : ℝ) * |x| ^ p.2 ≤
        (p.2.stirlingSecond (p.1 + s + 1) : ℝ) * ((2 : ℝ) ^ p.2 * |x| ^ p.2) := by
      calc
        (totalPartitionAscDiff p.2 (p.1 + s + 1) s : ℝ) * |x| ^ p.2
            ≤ ((p.2 : ℝ) * (p.2.stirlingSecond (p.1 + s + 1) : ℝ)) * |x| ^ p.2 := by gcongr
        _ ≤ ((2 : ℝ) ^ p.2 * (p.2.stirlingSecond (p.1 + s + 1) : ℝ)) * |x| ^ p.2 := by gcongr
        _ = _ := by ring
    gcongr
  have hf_row : ∀ n : ℕ,
      HasSum (fun k : ℕ ↦ f (k, n))
        ((∑ k ∈ Finset.Icc (s + 1) n, (totalPartitionAscDiff n k s : ℝ) * y ^ k) *
          x ^ n / (n.factorial : ℝ)) := by
    intro n
    have hfin : (∑ k ∈ Finset.Icc (s + 1) n, (totalPartitionAscDiff n k s : ℝ) * y ^ k) *
          x ^ n / (n.factorial : ℝ) =
        ∑ k ∈ Finset.range (n - s), f (k, n) := by
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_bij (fun j _ ↦ j - (s + 1)) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
        (fun k hk ↦ ⟨k + s + 1, ?_, by omega⟩) (fun j hj ↦ ?_)
      · simp only [Finset.mem_Icc] at hj
        exact Finset.mem_range.mpr (by omega)
      · simp only [Finset.mem_Icc] at hj₁ hj₂
        omega
      · simp only [Finset.mem_range] at hk
        simp only [Finset.mem_Icc]
        omega
      · simp only [Finset.mem_Icc] at hj
        have hsub : j - (s + 1) + s + 1 = j := by omega
        dsimp only [f]
        rw [hsub]
        ring
    rw [hfin]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    have hlt : n < k + s + 1 := by omega
    have hle := totalPartitionAscDiff_le n (k + s + 1) s
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt, mul_zero, Nat.le_zero] at hle
    simp [f, hle]
  calc
    partEGF s x y
        = ∑' k : ℕ, ∑' n : ℕ, f (k, n) := by
          rw [partEGF_def]
          refine tsum_congr fun k ↦ ?_
          rw [partEGFCol_def, ← tsum_mul_right]
    _ = ∑' n : ℕ, ∑' k : ℕ, f (k, n) :=
          Summable.tsum_comm hf_summable.prod_symm
    _ = ∑' n : ℕ,
          (∑ k ∈ Finset.Icc (s + 1) n, (totalPartitionAscDiff n k s : ℝ) * y ^ k) *
            x ^ n / (n.factorial : ℝ) :=
          tsum_congr fun n ↦ (hf_row n).tsum_eq

theorem partEGF_one_eq_tsum (s : ℕ) (x : ℝ) :
    partEGF s x 1 =
      ∑' n : ℕ, (totalPartitionAllAscDiff n s : ℝ) * x ^ n / (n.factorial : ℝ) := by
  rw [partEGF_eq_tsum_x]
  refine tsum_congr fun n ↦ ?_
  simp only [one_pow, mul_one, ← Nat.cast_sum, ← totalPartitionAllAscDiff_eq_sum_Icc]

/-! ## Theorem 4.3 via 1D fundamental theorem of calculus -/

private theorem hasDerivAt_partEGF_x (s : ℕ) (x y : ℝ) :
    HasDerivAt (fun r : ℝ ↦ partEGF s r y)
      (∑' k : ℕ, deriv (partEGFCol (k + s + 1) s) x * y ^ (k + s + 1)) x := by
  let R : ℝ := |x| + 1
  have hRpos : 0 < R := by dsimp only [R]; positivity
  let A : ℝ := Real.exp (2 * R) - 1
  have hA : 0 ≤ A := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  let g : ℕ → ℝ → ℝ := fun k r ↦ partEGFCol (k + s + 1) s r * y ^ (k + s + 1)
  let g' : ℕ → ℝ → ℝ := fun k r ↦ deriv (partEGFCol (k + s + 1) s) r * y ^ (k + s + 1)
  let u : ℕ → ℝ := fun k ↦
    (((k + s + 1 : ℕ) : ℝ) * (A ^ (k + s + 1) / ((k + s + 1).factorial : ℝ)) +
      A ^ (k + s) / ((k + s).factorial : ℝ)) * |y| ^ (k + s + 1)
  have hu : Summable u := by
    have h1 : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (A ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        |y| ^ (m + 1) := by
      have h := (Real.summable_pow_div_factorial (A * |y|)).mul_left (A * |y|)
      refine h.congr fun m ↦ ?_
      rw [Nat.factorial_succ, pow_succ, pow_succ, mul_pow]
      push_cast
      have hm : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm]
    have h2 : Summable fun m : ℕ ↦ A ^ m / (m.factorial : ℝ) * |y| ^ (m + 1) := by
      have h := (Real.summable_pow_div_factorial (A * |y|)).mul_left |y|
      refine h.congr fun m ↦ ?_
      rw [pow_succ, mul_pow]
      ring
    have h12 := (summable_nat_add_iff s).mpr (h1.add h2)
    refine h12.congr fun k ↦ ?_
    dsimp only [u]
    ring
  have hg : ∀ k r, r ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g k) (g' k r) r := by
    intro k r _
    have hd := hasDerivAt_partEGFCol (k + s + 1) s r
    rw [← hd.deriv] at hd
    exact hd.mul_const _
  have hg' : ∀ k r, r ∈ Metric.ball (0 : ℝ) R → ‖g' k r‖ ≤ u k := by
    intro k r hr
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
    dsimp only [g', u]
    rw [norm_mul, norm_pow]
    have hle := norm_deriv_partEGFCol_le (k + s + 1) s hRpos.le hr.le
    rw [Nat.add_sub_cancel] at hle
    have hle' : ‖deriv (partEGFCol (k + s + 1) s) r‖ ≤
        ((k + s + 1 : ℕ) : ℝ) * (A ^ (k + s + 1) / ((k + s + 1).factorial : ℝ)) +
          A ^ (k + s) / ((k + s).factorial : ℝ) := hle
    rw [Real.norm_eq_abs y]
    exact mul_le_mul_of_nonneg_right hle' (by positivity)
  have hg0 : Summable fun k : ℕ ↦ g k 0 := by simp [g]
  have hxmem : x ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    dsimp only [R]; linarith
  have hfun : (fun r : ℝ ↦ partEGF s r y) = fun r : ℝ ↦ ∑' k : ℕ, g k r :=
    funext fun r ↦ partEGF_def s r y
  rw [hfun]
  exact hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hg hg' (Metric.mem_ball_self hRpos) hg0 hxmem

private noncomputable def auxH (s : ℕ) (v u : ℝ) : ℝ :=
  ∑' k : ℕ, deriv (partEGFCol (k + s + 1) s) v *
    Real.exp (-((k + s + 1 : ℕ) : ℝ) * v) * u ^ (k + s + 1)

private theorem deriv_partEGFCol_zero (k s : ℕ) : deriv (partEGFCol k s) 0 = 0 := by
  rw [(hasDerivAt_partEGFCol k s 0).deriv]
  have h0 : ∀ n : ℕ, (totalPartitionAscDiff (n + 1) k s : ℝ) * (0 : ℝ) ^ n / (n.factorial : ℝ) =
      0 := fun n ↦ by
    cases n with
    | zero => simp [totalPartitionAscDiff_one]
    | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
  simp [h0]

private theorem auxH_zero (s : ℕ) (u : ℝ) : auxH s 0 u = 0 := by
  dsimp only [auxH]
  simp [deriv_partEGFCol_zero]

private theorem hasDerivAt_auxH {s : ℕ} (hs : 2 ≤ s) (v u : ℝ) :
    HasDerivAt (fun w : ℝ ↦ auxH s w u)
      (u * Real.exp (-v) * auxH s v u +
        u * (Real.exp ((Real.exp v - 1) * Real.exp (-v) * u) -
          truncExp (s - 1) ((Real.exp v - 1) * Real.exp (-v) * u)) -
        (s : ℝ) * (Real.exp ((Real.exp v - 1) * Real.exp (-v) * u) -
          truncExp s ((Real.exp v - 1) * Real.exp (-v) * u))) v := by
  let R : ℝ := |v| + 1
  have hRpos : 0 < R := by dsimp only [R]; positivity
  let A : ℝ := Real.exp (2 * R) - 1
  have hA : 0 ≤ A := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  let B : ℝ := Real.exp R * |u|
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let g : ℕ → ℝ → ℝ := fun k w ↦
    deriv (partEGFCol (k + s + 1) s) w *
      Real.exp (-((k + s + 1 : ℕ) : ℝ) * w) * u ^ (k + s + 1)
  let g' : ℕ → ℝ → ℝ := fun k w ↦
    (deriv (deriv (partEGFCol (k + s + 1) s)) w -
      ((k + s + 1 : ℕ) : ℝ) * deriv (partEGFCol (k + s + 1) s) w) *
      Real.exp (-((k + s + 1 : ℕ) : ℝ) * w) * u ^ (k + s + 1)
  let bound : ℕ → ℝ := fun k ↦
    (3 * ((k + s + 1 : ℕ) : ℝ) ^ 2 * (A ^ (k + s + 1) / ((k + s + 1).factorial : ℝ)) +
      5 * ((k + s + 1 : ℕ) : ℝ) * (A ^ (k + s) / ((k + s).factorial : ℝ)) +
      2 * (A ^ (k + s - 1) / ((k + s - 1).factorial : ℝ))) * B ^ (k + s + 1)
  have hbound_sum : Summable bound := by
    have h1 : Summable fun m : ℕ ↦
        3 * ((m + 2 : ℕ) : ℝ) ^ 2 * (A ^ (m + 2) / ((m + 2).factorial : ℝ)) * B ^ (m + 2) := by
      have hdom : Summable fun m : ℕ ↦
          3 * ((A * B) ^ 2 * ((A * B) ^ m / (m.factorial : ℝ)) +
            (A * B) * ((A * B) ^ (m + 1) / ((m + 1).factorial : ℝ))) :=
        (((Real.summable_pow_div_factorial (A * B)).mul_left ((A * B) ^ 2)).add
          (((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (A * B))).mul_left
            (A * B))).mul_left 3
      refine hdom.of_nonneg_of_le (fun m ↦ by positivity) fun m ↦ ?_
      have hfac2 : ((m + 2).factorial : ℝ) =
          ((m : ℝ) + 2) * (((m : ℝ) + 1) * (m.factorial : ℝ)) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hfac1 : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hAB_pow : A ^ (m + 2) * B ^ (m + 2) = (A * B) ^ (m + 2) := (mul_pow A B (m + 2)).symm
      have hle : (((m + 2 : ℕ) : ℝ) ^ 2) / ((m + 2).factorial : ℝ) ≤
          1 / (m.factorial : ℝ) + 1 / ((m + 1).factorial : ℝ) := by
        rw [hfac2, hfac1]
        have hmf : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
        rw [div_add_div _ _ (ne_of_gt hmf) (by positivity)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; nlinarith [sq_nonneg (m : ℝ)]
      have hAB_nn : 0 ≤ (A * B) ^ (m + 2) := by positivity
      calc
        3 * ((m + 2 : ℕ) : ℝ) ^ 2 * (A ^ (m + 2) / ((m + 2).factorial : ℝ)) * B ^ (m + 2)
            = 3 * ((((m + 2 : ℕ) : ℝ) ^ 2 / ((m + 2).factorial : ℝ)) * (A * B) ^ (m + 2)) := by
              rw [← hAB_pow]; ring
        _ ≤ 3 * ((1 / (m.factorial : ℝ) + 1 / ((m + 1).factorial : ℝ)) * (A * B) ^ (m + 2)) := by
              gcongr
        _ = 3 * ((A * B) ^ 2 * ((A * B) ^ m / (m.factorial : ℝ)) +
              (A * B) * ((A * B) ^ (m + 1) / ((m + 1).factorial : ℝ))) := by
              rw [pow_succ (A * B) (m + 1), pow_succ (A * B) m]; ring
    have h2 : Summable fun m : ℕ ↦
        5 * ((m + 2 : ℕ) : ℝ) * (A ^ (m + 1) / ((m + 1).factorial : ℝ)) * B ^ (m + 2) := by
      have hdom : Summable fun m : ℕ ↦
          10 * B * ((A * B) * ((A * B) ^ m / (m.factorial : ℝ))) :=
        ((Real.summable_pow_div_factorial (A * B)).mul_left (A * B)).mul_left (10 * B)
      refine hdom.of_nonneg_of_le (fun m ↦ by positivity) fun m ↦ ?_
      have hfac1 : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hle : ((m + 2 : ℕ) : ℝ) / ((m + 1).factorial : ℝ) ≤ 2 / (m.factorial : ℝ) := by
        rw [hfac1]
        have hmf : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
        rw [div_le_div_iff₀ (by positivity) hmf]
        push_cast; nlinarith
      have hnn : 0 ≤ A ^ (m + 1) * B ^ (m + 2) := by positivity
      calc
        5 * ((m + 2 : ℕ) : ℝ) * (A ^ (m + 1) / ((m + 1).factorial : ℝ)) * B ^ (m + 2)
            = 5 * (((m + 2 : ℕ) : ℝ) / ((m + 1).factorial : ℝ) * (A ^ (m + 1) * B ^ (m + 2))) := by
              ring
        _ ≤ 5 * ((2 / (m.factorial : ℝ)) * (A ^ (m + 1) * B ^ (m + 2))) := by gcongr
        _ = 10 * B * ((A * B) * ((A * B) ^ m / (m.factorial : ℝ))) := by
              rw [pow_succ A m, pow_succ B (m + 1), pow_succ B m, mul_pow A B m]; ring
    have h3 : Summable fun m : ℕ ↦
        2 * (A ^ m / (m.factorial : ℝ)) * B ^ (m + 2) := by
      have h := (Real.summable_pow_div_factorial (A * B)).mul_left (2 * B ^ 2)
      refine h.congr fun m ↦ ?_
      rw [pow_add B m 2, mul_pow A B m]; ring
    have hall := (summable_nat_add_iff (s - 1)).mpr ((h1.add h2).add h3)
    refine hall.congr fun k ↦ ?_
    have h1s : k + (s - 1) + 2 = k + s + 1 := by omega
    have h2s : k + (s - 1) + 1 = k + s := by omega
    have h3s : k + (s - 1) = k + s - 1 := by omega
    dsimp only [bound]
    rw [h1s, h2s, h3s]
    ring
  have hg : ∀ k w, w ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g k) (g' k w) w := by
    intro k w _
    have hd1 := hasDerivAt_deriv_partEGFCol (k + s + 1) s w
    rw [← hd1.deriv] at hd1
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-((k + s + 1 : ℕ) : ℝ) * t))
        (Real.exp (-((k + s + 1 : ℕ) : ℝ) * w) * (-((k + s + 1 : ℕ) : ℝ))) w := by
      simpa using ((hasDerivAt_id w).const_mul (-((k + s + 1 : ℕ) : ℝ))).exp
    have hprod := (hd1.mul hd2).mul_const (u ^ (k + s + 1))
    refine hprod.congr_deriv ?_
    dsimp only [g']
    ring
  have hg' : ∀ k w, w ∈ Metric.ball (0 : ℝ) R → ‖g' k w‖ ≤ bound k := by
    intro k w hw
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hw
    dsimp only [g', bound]
    rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _),
      Real.norm_eq_abs u]
    have hexp : Real.exp (-((k + s + 1 : ℕ) : ℝ) * w) ≤ (Real.exp R) ^ (k + s + 1) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hneg : -w ≤ R := by linarith [(abs_le.mp hw.le).1]
      have hnn : (0 : ℝ) ≤ ((k + s + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    have htri :
        ‖deriv (deriv (partEGFCol (k + s + 1) s)) w -
          ((k + s + 1 : ℕ) : ℝ) * deriv (partEGFCol (k + s + 1) s) w‖ ≤
        ‖deriv (deriv (partEGFCol (k + s + 1) s)) w‖ +
          ((k + s + 1 : ℕ) : ℝ) * ‖deriv (partEGFCol (k + s + 1) s) w‖ := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_mul, Real.norm_eq_abs (((k + s + 1 : ℕ) : ℝ)), Nat.abs_cast]
    have hd2 := norm_deriv2_partEGFCol_le (k + s + 1) s hRpos.le hw.le
    have hd1 := norm_deriv_partEGFCol_le (k + s + 1) s hRpos.le hw.le
    have hsub1 : k + s + 1 - 1 = k + s := by omega
    have hsub2 : k + s + 1 - 2 = k + s - 1 := by omega
    rw [hsub1, hsub2] at hd2
    rw [hsub1] at hd1
    have hcomb :
        ‖deriv (deriv (partEGFCol (k + s + 1) s)) w -
          ((k + s + 1 : ℕ) : ℝ) * deriv (partEGFCol (k + s + 1) s) w‖ ≤
        3 * ((k + s + 1 : ℕ) : ℝ) ^ 2 * (A ^ (k + s + 1) / ((k + s + 1).factorial : ℝ)) +
          5 * ((k + s + 1 : ℕ) : ℝ) * (A ^ (k + s) / ((k + s).factorial : ℝ)) +
          2 * (A ^ (k + s - 1) / ((k + s - 1).factorial : ℝ)) := by
      have hnn : (0 : ℝ) ≤ ((k + s + 1 : ℕ) : ℝ) := by positivity
      have hd1' : ((k + s + 1 : ℕ) : ℝ) * ‖deriv (partEGFCol (k + s + 1) s) w‖ ≤
          ((k + s + 1 : ℕ) : ℝ) *
            (((k + s + 1 : ℕ) : ℝ) * (A ^ (k + s + 1) / ((k + s + 1).factorial : ℝ)) +
              A ^ (k + s) / ((k + s).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hd1 hnn
      linarith
    have hEB : Real.exp (-((k + s + 1 : ℕ) : ℝ) * w) * |u| ^ (k + s + 1) ≤ B ^ (k + s + 1) := by
      dsimp only [B]; rw [mul_pow]; gcongr
    calc
      ‖deriv (deriv (partEGFCol (k + s + 1) s)) w -
            ((k + s + 1 : ℕ) : ℝ) * deriv (partEGFCol (k + s + 1) s) w‖ *
          Real.exp (-((k + s + 1 : ℕ) : ℝ) * w) * |u| ^ (k + s + 1)
          = ‖deriv (deriv (partEGFCol (k + s + 1) s)) w -
              ((k + s + 1 : ℕ) : ℝ) * deriv (partEGFCol (k + s + 1) s) w‖ *
            (Real.exp (-((k + s + 1 : ℕ) : ℝ) * w) * |u| ^ (k + s + 1)) := by ring
      _ ≤ _ := by gcongr
  have hg0 : Summable fun k : ℕ ↦ g k 0 := by
    simp [g, deriv_partEGFCol_zero]
  have hvmem : v ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    dsimp only [R]; linarith
  have hderiv := hasDerivAt_tsum_of_isPreconnected hbound_sum Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hg hg' (Metric.mem_ball_self hRpos) hg0 hvmem
  refine hderiv.congr_deriv ?_
  let z : ℝ := (Real.exp v - 1) * Real.exp (-v) * u
  have hterm1 : HasSum (fun k : ℕ ↦
      deriv (partEGFCol (k + s) s) v *
        Real.exp (-((k + s + 1 : ℕ) : ℝ) * v) * u ^ (k + s + 1))
      (u * Real.exp (-v) * auxH s v u) := by
    have haux_sum : Summable fun k : ℕ ↦
        deriv (partEGFCol (k + s + 1) s) v *
          Real.exp (-((k + s + 1 : ℕ) : ℝ) * v) * u ^ (k + s + 1) := by
      have hdom : Summable fun k : ℕ ↦
          (((k + s + 1 : ℕ) : ℝ) * (A ^ (k + s + 1) / ((k + s + 1).factorial : ℝ)) +
            A ^ (k + s) / ((k + s).factorial : ℝ)) * B ^ (k + s + 1) := by
        refine hbound_sum.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
        dsimp only [bound]
        have hk1 : (1 : ℝ) ≤ ((k + s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + s + 1)
        have hsq : ((k + s + 1 : ℕ) : ℝ) ≤ ((k + s + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        have h1 : ((k + s + 1 : ℕ) : ℝ) * (A ^ (k + s + 1) / ((k + s + 1).factorial : ℝ)) ≤
            3 * ((k + s + 1 : ℕ) : ℝ) ^ 2 * (A ^ (k + s + 1) / ((k + s + 1).factorial : ℝ)) := by
          have hnn : 0 ≤ A ^ (k + s + 1) / ((k + s + 1).factorial : ℝ) := by positivity
          nlinarith
        have h2 : A ^ (k + s) / ((k + s).factorial : ℝ) ≤
            5 * ((k + s + 1 : ℕ) : ℝ) * (A ^ (k + s) / ((k + s).factorial : ℝ)) := by
          have hnn : 0 ≤ A ^ (k + s) / ((k + s).factorial : ℝ) := by positivity
          nlinarith
        have h3 : 0 ≤ 2 * (A ^ (k + s - 1) / ((k + s - 1).factorial : ℝ)) := by positivity
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      refine Summable.of_norm_bounded hdom fun k ↦ ?_
      rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _),
        Real.norm_eq_abs u]
      have hd1 := norm_deriv_partEGFCol_le (k + s + 1) s hRpos.le
        (by dsimp only [R]; linarith : |v| ≤ R)
      rw [Nat.add_sub_cancel] at hd1
      have hexp : Real.exp (-((k + s + 1 : ℕ) : ℝ) * v) ≤ (Real.exp R) ^ (k + s + 1) := by
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hneg : -v ≤ R := by dsimp only [R]; linarith [neg_le_abs v]
        have hnn : (0 : ℝ) ≤ ((k + s + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      have hEB : Real.exp (-((k + s + 1 : ℕ) : ℝ) * v) * |u| ^ (k + s + 1) ≤ B ^ (k + s + 1) := by
        dsimp only [B]; rw [mul_pow]; gcongr
      calc
        ‖deriv (partEGFCol (k + s + 1) s) v‖ * Real.exp (-((k + s + 1 : ℕ) : ℝ) * v) *
            |u| ^ (k + s + 1)
            = ‖deriv (partEGFCol (k + s + 1) s) v‖ *
                (Real.exp (-((k + s + 1 : ℕ) : ℝ) * v) * |u| ^ (k + s + 1)) := by ring
        _ ≤ _ := by gcongr
    have hmul := haux_sum.hasSum.mul_left (u * Real.exp (-v))
    rw [← hasSum_nat_add_iff' 1]
    have h0 : deriv (partEGFCol (0 + s) s) v *
        Real.exp (-((0 + s + 1 : ℕ) : ℝ) * v) * u ^ (0 + s + 1) = 0 := by
      have hfun0 : partEGFCol s s = fun _ ↦ 0 := funext fun x ↦ partEGFCol_eq_zero_of_le le_rfl x
      simp [hfun0]
    have hfin : (∑ i ∈ Finset.range 1, deriv (partEGFCol (i + s) s) v *
        Real.exp (-((i + s + 1 : ℕ) : ℝ) * v) * u ^ (i + s + 1)) = 0 := by
      simpa using h0
    rw [hfin, sub_zero]
    refine hmul.congr_fun fun k ↦ ?_
    have hk1 : k + 1 + s = k + s + 1 := by omega
    rw [hk1, pow_succ]
    push_cast
    have hexp : Real.exp (-((k : ℝ) + (s : ℝ) + 1 + 1) * v) =
        Real.exp (-v) * Real.exp (-((k : ℝ) + (s : ℝ) + 1) * v) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hterm2 : HasSum (fun k : ℕ ↦
      ((Real.exp v - 1) ^ (k + s) * Real.exp v / ((k + s).factorial : ℝ)) *
        Real.exp (-((k + s + 1 : ℕ) : ℝ) * v) * u ^ (k + s + 1))
      (u * (Real.exp z - truncExp (s - 1) z)) := by
    have ht := (hasSum_tail_exp s z).mul_left u
    have htr : (∑ j ∈ Finset.range s, z ^ j / (j.factorial : ℝ)) = truncExp (s - 1) z := by
      rw [truncExp_def, Nat.sub_add_cancel (by omega)]
    rw [htr] at ht
    refine ht.congr_fun fun k ↦ ?_
    dsimp only [z]
    rw [mul_pow, mul_pow, pow_succ u (k + s)]
    have hexp : Real.exp v * Real.exp (-((k + s + 1 : ℕ) : ℝ) * v) = (Real.exp (-v)) ^ (k + s) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [← hexp]
    ring
  have hterm3 : HasSum (fun k : ℕ ↦
      (s : ℝ) * ((Real.exp v - 1) ^ (k + s + 1) / ((k + s + 1).factorial : ℝ)) *
        Real.exp (-((k + s + 1 : ℕ) : ℝ) * v) * u ^ (k + s + 1))
      ((s : ℝ) * (Real.exp z - truncExp s z)) := by
    have ht := (hasSum_tail_exp (s + 1) z).mul_left (s : ℝ)
    rw [← truncExp_def] at ht
    refine ht.congr_fun fun k ↦ ?_
    dsimp only [z]
    have hks : k + (s + 1) = k + s + 1 := by omega
    rw [hks, mul_pow, mul_pow]
    have hexp : Real.exp (-((k + s + 1 : ℕ) : ℝ) * v) = (Real.exp (-v)) ^ (k + s + 1) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp]; ring
  have htotal := (hterm1.add hterm2).sub hterm3
  have hcongr : ∀ k : ℕ, g' k v =
      deriv (partEGFCol (k + s) s) v *
          Real.exp (-((k + s + 1 : ℕ) : ℝ) * v) * u ^ (k + s + 1) +
        ((Real.exp v - 1) ^ (k + s) * Real.exp v / ((k + s).factorial : ℝ)) *
          Real.exp (-((k + s + 1 : ℕ) : ℝ) * v) * u ^ (k + s + 1) -
        (s : ℝ) * ((Real.exp v - 1) ^ (k + s + 1) / ((k + s + 1).factorial : ℝ)) *
          Real.exp (-((k + s + 1 : ℕ) : ℝ) * v) * u ^ (k + s + 1) := by
    intro k
    have hode := deriv2_partEGFCol_ode hs (by omega : s + 1 ≤ k + s + 1) v
    rw [Nat.add_sub_cancel] at hode
    have hsub : deriv (deriv (partEGFCol (k + s + 1) s)) v -
        ((k + s + 1 : ℕ) : ℝ) * deriv (partEGFCol (k + s + 1) s) v =
      deriv (partEGFCol (k + s) s) v +
        (Real.exp v - 1) ^ (k + s) * Real.exp v / ((k + s).factorial : ℝ) -
        (s : ℝ) * ((Real.exp v - 1) ^ (k + s + 1) / ((k + s + 1).factorial : ℝ)) := by
      linarith
    dsimp only [g']
    rw [hsub]
    ring
  rw [tsum_congr hcongr]
  exact htotal.tsum_eq

/-- Exact derivative formula for $Q(x, y)$ with respect to $x$ (`main.tex`, lines 417–424). -/
theorem deriv_partEGF_eq {s : ℕ} (hs : 2 ≤ s) (r y : ℝ) :
    deriv (fun x : ℝ ↦ partEGF s x y) r =
      (r * y * Real.exp r - (s : ℝ) * r) * Real.exp (y * (Real.exp r - 1)) -
        ∫ t in (0 : ℝ)..r,
          Real.exp (y * (Real.exp (r - t) - 1)) *
            (y * Real.exp r * truncExp (s - 1) ((Real.exp t - 1) * Real.exp (r - t) * y) -
              (s : ℝ) * truncExp s ((Real.exp t - 1) * Real.exp (r - t) * y)) := by
  let u : ℝ := Real.exp r * y
  have hIF : ∀ w : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (u * Real.exp (-t)) * auxH s t u)
      ((u - (s : ℝ)) * Real.exp u -
        Real.exp (u * Real.exp (-w)) *
          (u * truncExp (s - 1) ((Real.exp w - 1) * Real.exp (-w) * u) -
            (s : ℝ) * truncExp s ((Real.exp w - 1) * Real.exp (-w) * u))) w := by
    intro w
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.exp (u * Real.exp (-t)))
        (Real.exp (u * Real.exp (-w)) * (u * (Real.exp (-w) * (-1)))) w :=
      (((hasDerivAt_neg w).exp).const_mul u).exp
    have hd2 := hasDerivAt_auxH hs w u
    refine (hd1.mul hd2).congr_deriv ?_
    have hexp : Real.exp (u * Real.exp (-w)) *
        Real.exp ((Real.exp w - 1) * Real.exp (-w) * u) = Real.exp u := by
      rw [← Real.exp_add]
      congr 1
      have hcancel : Real.exp w * Real.exp (-w) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        u * Real.exp (-w) + (Real.exp w - 1) * Real.exp (-w) * u
            = (Real.exp w * Real.exp (-w)) * u := by ring
        _ = u := by rw [hcancel, one_mul]
    calc
      Real.exp (u * Real.exp (-w)) * (u * (Real.exp (-w) * -1)) * auxH s w u +
          Real.exp (u * Real.exp (-w)) *
            (u * Real.exp (-w) * auxH s w u +
              u * (Real.exp ((Real.exp w - 1) * Real.exp (-w) * u) -
                truncExp (s - 1) ((Real.exp w - 1) * Real.exp (-w) * u)) -
              (s : ℝ) * (Real.exp ((Real.exp w - 1) * Real.exp (-w) * u) -
                truncExp s ((Real.exp w - 1) * Real.exp (-w) * u)))
          = (u - (s : ℝ)) *
              (Real.exp (u * Real.exp (-w)) *
                Real.exp ((Real.exp w - 1) * Real.exp (-w) * u)) -
            Real.exp (u * Real.exp (-w)) *
              (u * truncExp (s - 1) ((Real.exp w - 1) * Real.exp (-w) * u) -
                (s : ℝ) * truncExp s ((Real.exp w - 1) * Real.exp (-w) * u)) := by ring
      _ = _ := by rw [hexp]
  have hcont_sub : Continuous fun w : ℝ ↦
      Real.exp (u * Real.exp (-w)) *
        (u * truncExp (s - 1) ((Real.exp w - 1) * Real.exp (-w) * u) -
          (s : ℝ) * truncExp s ((Real.exp w - 1) * Real.exp (-w) * u)) := by
    have hc1 : Continuous fun w : ℝ ↦ Real.exp (u * Real.exp (-w)) := by fun_prop
    have harg : Continuous fun w : ℝ ↦ (Real.exp w - 1) * Real.exp (-w) * u := by fun_prop
    exact hc1.mul ((continuous_const.mul ((continuous_truncExp (s - 1)).comp harg)).sub
      (continuous_const.mul ((continuous_truncExp s).comp harg)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r)
    (fun w _ ↦ hIF w) ((continuous_const.sub hcont_sub).intervalIntegrable 0 r)
  rw [auxH_zero, mul_zero, sub_zero,
    intervalIntegral.integral_sub intervalIntegrable_const (hcont_sub.intervalIntegrable 0 r),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hftc
  have hH_eq : auxH s r u = deriv (fun x : ℝ ↦ partEGF s x y) r := by
    rw [(hasDerivAt_partEGF_x s r y).deriv]
    dsimp only [auxH, u]
    refine tsum_congr fun k ↦ ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    have hcancel : Real.exp (-((k + s + 1 : ℕ) : ℝ) * r) *
        Real.exp (((k + s + 1 : ℕ) : ℝ) * r) = 1 := by
      rw [← Real.exp_add]
      have h0 : -((k + s + 1 : ℕ) : ℝ) * r + ((k + s + 1 : ℕ) : ℝ) * r = 0 := by ring
      rw [h0, Real.exp_zero]
    calc
      deriv (partEGFCol (k + s + 1) s) r * Real.exp (-((k + s + 1 : ℕ) : ℝ) * r) *
          (Real.exp (((k + s + 1 : ℕ) : ℝ) * r) * y ^ (k + s + 1))
          = deriv (partEGFCol (k + s + 1) s) r *
              (Real.exp (-((k + s + 1 : ℕ) : ℝ) * r) *
                Real.exp (((k + s + 1 : ℕ) : ℝ) * r)) * y ^ (k + s + 1) := by ring
      _ = _ := by rw [hcancel, mul_one]
  have hmult := congrArg (fun z : ℝ ↦ Real.exp (-(u * Real.exp (-r))) * z) hftc.symm
  have hL : Real.exp (-(u * Real.exp (-r))) * (Real.exp (u * Real.exp (-r)) * auxH s r u) =
      deriv (fun x : ℝ ↦ partEGF s x y) r := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, hH_eq]
  rw [hL, mul_sub, ← intervalIntegral.integral_const_mul] at hmult
  rw [hmult]
  have hu_er : u * Real.exp (-r) = y := by
    dsimp only [u]
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hexp1 : Real.exp (-(u * Real.exp (-r))) * Real.exp u = Real.exp (y * (Real.exp r - 1)) := by
    rw [hu_er, ← Real.exp_add]
    dsimp only [u]; congr 1; ring
  have hpart1 :
      Real.exp (-(u * Real.exp (-r))) * (r * ((u - (s : ℝ)) * Real.exp u)) =
        (r * y * Real.exp r - (s : ℝ) * r) * Real.exp (y * (Real.exp r - 1)) := by
    calc
      Real.exp (-(u * Real.exp (-r))) * (r * ((u - (s : ℝ)) * Real.exp u))
          = (r * (u - (s : ℝ))) * (Real.exp (-(u * Real.exp (-r))) * Real.exp u) := by ring
      _ = (r * (Real.exp r * y - (s : ℝ))) * Real.exp (y * (Real.exp r - 1)) := by rw [hexp1]
      _ = _ := by ring
  rw [hpart1]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hexp2 : Real.exp (-(u * Real.exp (-r))) * Real.exp (u * Real.exp (-t)) =
      Real.exp (y * (Real.exp (r - t) - 1)) := by
    rw [hu_er, ← Real.exp_add]
    dsimp only [u]
    congr 1
    rw [mul_right_comm, ← Real.exp_add, ← sub_eq_add_neg]
    ring
  have harg : (Real.exp t - 1) * Real.exp (-t) * u = (Real.exp t - 1) * Real.exp (r - t) * y := by
    dsimp only [u]
    have hrt : Real.exp (-t) * Real.exp r = Real.exp (r - t) := by
      rw [← Real.exp_add, sub_eq_add_neg, add_comm]
    calc
      (Real.exp t - 1) * Real.exp (-t) * (Real.exp r * y)
          = (Real.exp t - 1) * (Real.exp (-t) * Real.exp r) * y := by ring
      _ = _ := by rw [hrt]
  rw [← mul_assoc, hexp2, harg]
  dsimp only [u]
  ring

/-- Theorem 4.3 (`\label{thqqs}`, `main.tex`, lines 431–438): closed integral representation of the
bivariate exponential generating function $Q(x, y)$ for all $s \ge 2$. -/
theorem partEGF_eq {s : ℕ} (hs : 2 ≤ s) (x y : ℝ) :
    partEGF s x y =
      x * Real.exp (y * (Real.exp x - 1)) -
        (∫ r in (0 : ℝ)..x, (1 + (s : ℝ) * r) * Real.exp (y * (Real.exp r - 1))) -
        ∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
          Real.exp (y * (Real.exp (r - t) - 1)) *
            (y * Real.exp r * truncExp (s - 1) ((Real.exp t - 1) * Real.exp (r - t) * y) -
              (s : ℝ) * truncExp s ((Real.exp t - 1) * Real.exp (r - t) * y)) := by
  let g : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r,
    Real.exp (y * (Real.exp (r - t) - 1)) *
      (y * Real.exp r * truncExp (s - 1) ((Real.exp t - 1) * Real.exp (r - t) * y) -
        (s : ℝ) * truncExp s ((Real.exp t - 1) * Real.exp (r - t) * y))
  have hQ_deriv : ∀ r : ℝ, HasDerivAt (fun w : ℝ ↦ partEGF s w y)
      ((r * y * Real.exp r - (s : ℝ) * r) * Real.exp (y * (Real.exp r - 1)) - g r) r := by
    intro r
    have hd := hasDerivAt_partEGF_x s r y
    rw [← hd.deriv] at hd
    rwa [deriv_partEGF_eq hs r y] at hd
  have hg_cont : Continuous g := by
    refine continuous_intervalIntegral_param _ ?_
    have hc1 : Continuous fun p : ℝ × ℝ ↦ Real.exp (y * (Real.exp (p.1 - p.2) - 1)) := by fun_prop
    have hc2 : Continuous fun p : ℝ × ℝ ↦ y * Real.exp p.1 := by fun_prop
    have harg : Continuous fun p : ℝ × ℝ ↦ (Real.exp p.2 - 1) * Real.exp (p.1 - p.2) * y := by
      fun_prop
    exact hc1.mul ((hc2.mul ((continuous_truncExp (s - 1)).comp harg)).sub
      (continuous_const.mul ((continuous_truncExp s).comp harg)))
  have hcont1 : Continuous fun r : ℝ ↦
      (r * y * Real.exp r - (s : ℝ) * r) * Real.exp (y * (Real.exp r - 1)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun r _ ↦ hQ_deriv r) ((hcont1.sub hg_cont).intervalIntegrable 0 x)
  rw [partEGF_zero_left, sub_zero] at hftc
  rw [← hftc, intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 x)
    (hg_cont.intervalIntegrable 0 x)]
  have hibp_deriv : ∀ r : ℝ,
      HasDerivAt (fun w : ℝ ↦ w * Real.exp (y * (Real.exp w - 1)))
        (Real.exp (y * (Real.exp r - 1)) +
          r * y * Real.exp r * Real.exp (y * (Real.exp r - 1))) r := by
    intro r
    have h1 := hasDerivAt_id r
    have h2 : HasDerivAt (fun w : ℝ ↦ Real.exp (y * (Real.exp w - 1)))
        (Real.exp (y * (Real.exp r - 1)) * (y * Real.exp r)) r := by
      simpa using (((Real.hasDerivAt_exp r).sub_const 1).const_mul y).exp
    refine (h1.mul h2).congr_deriv ?_
    simp only [id_eq]
    ring
  have hibp_cont : Continuous fun r : ℝ ↦
      Real.exp (y * (Real.exp r - 1)) +
        r * y * Real.exp r * Real.exp (y * (Real.exp r - 1)) := by fun_prop
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun r _ ↦ hibp_deriv r) (hibp_cont.intervalIntegrable 0 x)
  simp only [zero_mul, sub_zero] at hibp
  have hsplit : (∫ r in (0 : ℝ)..x,
        (r * y * Real.exp r - (s : ℝ) * r) * Real.exp (y * (Real.exp r - 1))) =
      x * Real.exp (y * (Real.exp x - 1)) -
        ∫ r in (0 : ℝ)..x, (1 + (s : ℝ) * r) * Real.exp (y * (Real.exp r - 1)) := by
    have hcomb : (∫ r in (0 : ℝ)..x,
          (r * y * Real.exp r - (s : ℝ) * r) * Real.exp (y * (Real.exp r - 1))) +
        (∫ r in (0 : ℝ)..x, (1 + (s : ℝ) * r) * Real.exp (y * (Real.exp r - 1))) =
        x * Real.exp (y * (Real.exp x - 1)) := by
      rw [← intervalIntegral.integral_add (hcont1.intervalIntegrable 0 x)
        ((by fun_prop : Continuous fun r : ℝ ↦
          (1 + (s : ℝ) * r) * Real.exp (y * (Real.exp r - 1))).intervalIntegrable 0 x)]
      rw [← hibp]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      ring
    linarith
  rw [hsplit]

/-! ## Extracted coefficient formula for $Q_k(x)$ (`main.tex`, lines 441–446) -/

private theorem choose_div_factorial_eq {k j : ℕ} (hj : j ≤ k) :
    (k.choose j : ℝ) / (k.factorial : ℝ) =
      1 / ((k - j).factorial : ℝ) * (1 / (j.factorial : ℝ)) := by
  have h := Nat.choose_mul_factorial_mul_factorial hj
  have hR : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast h
  have hch0 : (k.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
  have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hkj0 : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
  rw [← hR]
  field_simp [hch0, hj0, hkj0]

private theorem integral_finset_sum_cont {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ S, Continuous (F i)) (a b : ℝ) :
    (∑ i ∈ S, ∫ t in a..b, F i t) = ∫ t in a..b, ∑ i ∈ S, F i t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))]
    have h1 : IntervalIntegrable (F i) MeasureTheory.volume a b :=
      (hF i (Finset.mem_insert_self i s)).intervalIntegrable a b
    have h2 : Continuous fun t ↦ ∑ j ∈ s, F j t := by
      have h : ∀ j ∈ s, Continuous (F j) := fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
      fun_prop
    rw [← intervalIntegral.integral_add h1 (h2.intervalIntegrable a b)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Finset.sum_insert hi]

private theorem hasSum_double_integral_exp_mul (x y : ℝ) (f : ℝ → ℝ → ℝ)
    (hf : Continuous fun p : ℝ × ℝ ↦ f p.1 p.2) :
    HasSum (fun m : ℕ ↦
        (∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
          f r t * ((Real.exp (r - t) - 1) ^ m / (m.factorial : ℝ))) * y ^ m)
      (∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
        f r t * Real.exp (y * (Real.exp (r - t) - 1))) := by
  let K : Set (ℝ × ℝ) := Set.uIcc 0 x ×ˢ Set.uIcc 0 x
  have hK_compact : IsCompact K := isCompact_uIcc.prod isCompact_uIcc
  have hK_ne : K.Nonempty := ⟨(0, 0), Set.left_mem_uIcc, Set.left_mem_uIcc⟩
  obtain ⟨Cf, hCf_nn, hCf⟩ : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ p ∈ K, ‖f p.1 p.2‖ ≤ Cf := by
    obtain ⟨p₀, _, hp₀⟩ := hK_compact.exists_isMaxOn hK_ne hf.norm.continuousOn
    exact ⟨‖f p₀.1 p₀.2‖, norm_nonneg _, fun p hp ↦ hp₀ hp⟩
  obtain ⟨Ce, hCe_nn, hCe⟩ : ∃ Ce : ℝ, 0 ≤ Ce ∧
      ∀ p ∈ K, ‖Real.exp (p.1 - p.2) - 1‖ ≤ Ce := by
    have hcont : Continuous fun p : ℝ × ℝ ↦ ‖Real.exp (p.1 - p.2) - 1‖ := by fun_prop
    obtain ⟨p₀, _, hp₀⟩ := hK_compact.exists_isMaxOn hK_ne hcont.continuousOn
    exact ⟨‖Real.exp (p₀.1 - p₀.2) - 1‖, norm_nonneg _, fun p hp ↦ hp₀ hp⟩
  have hsub_uIcc : ∀ r ∈ Set.uIcc 0 x, Set.uIcc 0 r ⊆ Set.uIcc 0 x := by
    intro r hr t ht
    rw [Set.mem_uIcc] at hr ht ⊢
    rcases hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
    · rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
      · exact Or.inl ⟨ht1, le_trans ht2 hr2⟩
      · exact Or.inl ⟨by linarith, le_trans ht2 (by linarith)⟩
    · rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
      · exact Or.inr ⟨le_trans hr1 (by linarith), by linarith⟩
      · exact Or.inr ⟨le_trans hr1 ht1, ht2⟩
  let F_inner : ℕ → ℝ → ℝ → ℝ := fun m r t ↦
    f r t * ((Real.exp (r - t) - 1) ^ m / (m.factorial : ℝ)) * y ^ m
  have hF_bound : ∀ m r t, r ∈ Set.uIcc 0 x → t ∈ Set.uIcc 0 r →
      ‖F_inner m r t‖ ≤ Cf * (Ce * |y|) ^ m / (m.factorial : ℝ) := by
    intro m r t hr ht
    have hrtK : (r, t) ∈ K := ⟨hr, hsub_uIcc r hr ht⟩
    dsimp only [F_inner]
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow]
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    rw [mul_pow]
    have h1 := hCf (r, t) hrtK
    have h2 := hCe (r, t) hrtK
    rw [Real.norm_eq_abs] at h1 h2
    have hnum : |f r t| * |Real.exp (r - t) - 1| ^ m * |y| ^ m ≤ Cf * (Ce ^ m * |y| ^ m) := by
      calc
        |f r t| * |Real.exp (r - t) - 1| ^ m * |y| ^ m
            ≤ Cf * Ce ^ m * |y| ^ m := by gcongr
        _ = _ := by ring
    calc
      |f r t| * (|Real.exp (r - t) - 1| ^ m / (m.factorial : ℝ)) * |y| ^ m
          = |f r t| * |Real.exp (r - t) - 1| ^ m * |y| ^ m / (m.factorial : ℝ) := by ring
      _ ≤ Cf * (Ce ^ m * |y| ^ m) / (m.factorial : ℝ) := by gcongr
  have hinner_sum : ∀ r ∈ Set.uIcc 0 x,
      HasSum (fun m : ℕ ↦ ∫ t in (0 : ℝ)..r, F_inner m r t)
        (∫ t in (0 : ℝ)..r, f r t * Real.exp (y * (Real.exp (r - t) - 1))) := by
    intro r hr
    refine hasSum_intervalIntegral_of_norm_le
      (M := fun m ↦ Cf * (Ce * |y|) ^ m / (m.factorial : ℝ))
      (fun m ↦ by
        have hfr : Continuous fun t : ℝ ↦ f r t := hf.comp (continuous_const.prodMk continuous_id)
        fun_prop)
      (by
        have hfr : Continuous fun t : ℝ ↦ f r t := hf.comp (continuous_const.prodMk continuous_id)
        fun_prop)
      (fun t _ ↦ ?_)
      (((Real.summable_pow_div_factorial (Ce * |y|)).mul_left Cf).congr fun m ↦ by ring)
      (fun m t ht ↦ hF_bound m r t hr ht)
    have hexp : HasSum (fun m : ℕ ↦ (y * (Real.exp (r - t) - 1)) ^ m / (m.factorial : ℝ))
        (Real.exp (y * (Real.exp (r - t) - 1))) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    refine (hexp.mul_left (f r t)).congr_fun fun m ↦ ?_
    dsimp only [F_inner]
    rw [mul_pow]; ring
  have houter := hasSum_intervalIntegral_of_norm_le
    (F := fun m r ↦ ∫ t in (0 : ℝ)..r, F_inner m r t)
    (f := fun r ↦ ∫ t in (0 : ℝ)..r, f r t * Real.exp (y * (Real.exp (r - t) - 1)))
    (M := fun m ↦ Cf * (Ce * |y|) ^ m / (m.factorial : ℝ) * |x|)
    (a := 0) (b := x)
    (fun m ↦ continuous_intervalIntegral_param (F_inner m) (by
      dsimp only [F_inner]
      have h1 : Continuous fun p : ℝ × ℝ ↦
          (Real.exp (p.1 - p.2) - 1) ^ m / (m.factorial : ℝ) := by fun_prop
      exact (hf.mul h1).mul continuous_const))
    (continuous_intervalIntegral_param (fun r t ↦ f r t * Real.exp (y * (Real.exp (r - t) - 1)))
      (by
        have h1 : Continuous fun p : ℝ × ℝ ↦ Real.exp (y * (Real.exp (p.1 - p.2) - 1)) := by
          fun_prop
        exact hf.mul h1))
    hinner_sum
    ((((Real.summable_pow_div_factorial (Ce * |y|)).mul_left Cf).mul_right |x|).congr fun m ↦ by
      ring)
    (fun m r hr ↦ by
      have hle : ‖∫ t in (0 : ℝ)..r, F_inner m r t‖ ≤
          Cf * (Ce * |y|) ^ m / (m.factorial : ℝ) * |r - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
          hF_bound m r t hr (Set.uIoc_subset_uIcc ht)
      have hr_le : |r - 0| ≤ |x| := by
        rw [sub_zero]
        rw [Set.mem_uIcc] at hr
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]; linarith
      exact le_trans hle (mul_le_mul_of_nonneg_left hr_le (by positivity)))
  refine houter.congr_fun fun m ↦ ?_
  have h1 : ∀ r : ℝ, (∫ t in (0 : ℝ)..r, F_inner m r t) =
      (∫ t in (0 : ℝ)..r, f r t * ((Real.exp (r - t) - 1) ^ m / (m.factorial : ℝ))) * y ^ m := by
    intro r
    dsimp only [F_inner]
    rw [intervalIntegral.integral_mul_const]
  simp_rw [h1]
  rw [intervalIntegral.integral_mul_const]

/-- Extracted integral representation for $Q_k(x)$ (`main.tex`, lines 441–446), obtained by
comparing coefficients of $y^k$ in Theorem 4.3 for all $s \ge 2$ and $k \ge s + 1$. -/
theorem partEGFCol_eq_integral {k s : ℕ} (hs : 2 ≤ s) (hk : s + 1 ≤ k) (x : ℝ) :
    partEGFCol k s x =
      x * (Real.exp x - 1) ^ k / (k.factorial : ℝ) -
        (∫ r in (0 : ℝ)..x, (1 + (s : ℝ) * r) * (Real.exp r - 1) ^ k / (k.factorial : ℝ)) -
        (1 / ((k - 1).factorial : ℝ)) *
          (∑ j ∈ Finset.range s,
            ∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
              (((k - 1).choose j : ℝ) * Real.exp r *
                (Real.exp (r - t) - 1) ^ (k - 1 - j) * (Real.exp t - 1) ^ j *
                Real.exp ((j : ℝ) * (r - t)))) +
        ((s : ℝ) / (k.factorial : ℝ)) *
          (∑ j ∈ Finset.range (s + 1),
            ∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
              ((k.choose j : ℝ) * (Real.exp (r - t) - 1) ^ (k - j) *
                (Real.exp t - 1) ^ j * Real.exp ((j : ℝ) * (r - t)))) := by
  let c1 : ℕ → ℝ := fun m ↦ x * (Real.exp x - 1) ^ m / (m.factorial : ℝ)
  let c2 : ℕ → ℝ := fun m ↦
    ∫ r in (0 : ℝ)..x, (1 + (s : ℝ) * r) * (Real.exp r - 1) ^ m / (m.factorial : ℝ)
  let I1 : ℕ → ℕ → ℝ := fun j m ↦
    ∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
      Real.exp r * (Real.exp t - 1) ^ j * Real.exp ((j : ℝ) * (r - t)) / (j.factorial : ℝ) *
        ((Real.exp (r - t) - 1) ^ m / (m.factorial : ℝ))
  let I2 : ℕ → ℕ → ℝ := fun j m ↦
    ∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
      (Real.exp t - 1) ^ j * Real.exp ((j : ℝ) * (r - t)) / (j.factorial : ℝ) *
        ((Real.exp (r - t) - 1) ^ m / (m.factorial : ℝ))
  let c3 : ℕ → ℝ := fun m ↦
    ∑ j ∈ Finset.range s, if j + 1 ≤ m then I1 j (m - 1 - j) else 0
  let c4 : ℕ → ℝ := fun m ↦
    (s : ℝ) * ∑ j ∈ Finset.range (s + 1), if j ≤ m then I2 j (m - j) else 0
  have hLHS : ∀ y : ℝ, HasSum (fun m : ℕ ↦ partEGFCol m s x * y ^ m) (partEGF s x y) := by
    intro y
    rw [partEGF_eq_tsum_all]
    have hdom : Summable fun m : ℕ ↦
        ((Real.exp (2 * |x|) - 1) * |y|) ^ m / (m.factorial : ℝ) :=
      Real.summable_pow_div_factorial _
    refine (Summable.of_norm_bounded hdom fun m ↦ ?_).hasSum
    rw [norm_mul, norm_pow, Real.norm_eq_abs y, mul_pow, mul_div_right_comm]
    have hle := norm_partEGFCol_le m s (abs_nonneg x) le_rfl
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hRHS : ∀ y : ℝ, HasSum (fun m : ℕ ↦ (c1 m - c2 m - c3 m + c4 m) * y ^ m)
      (partEGF s x y) := by
    intro y
    rw [partEGF_eq hs x y]
    have h1 : HasSum (fun m : ℕ ↦ c1 m * y ^ m) (x * Real.exp (y * (Real.exp x - 1))) := by
      have hexp : HasSum (fun m : ℕ ↦ (y * (Real.exp x - 1)) ^ m / (m.factorial : ℝ))
          (Real.exp (y * (Real.exp x - 1))) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp _
      refine (hexp.mul_left x).congr_fun fun m ↦ ?_
      dsimp only [c1]; rw [mul_pow]; ring
    have h2 : HasSum (fun m : ℕ ↦ c2 m * y ^ m)
        (∫ r in (0 : ℝ)..x, (1 + (s : ℝ) * r) * Real.exp (y * (Real.exp r - 1))) := by
      obtain ⟨C1, hC1_nn, hC1⟩ : ∃ C1 : ℝ, 0 ≤ C1 ∧
          ∀ r ∈ Set.uIcc 0 x, ‖1 + (s : ℝ) * r‖ ≤ C1 := by
        have hcont : Continuous fun r : ℝ ↦ ‖1 + (s : ℝ) * r‖ := by fun_prop
        obtain ⟨r₀, _, hr₀⟩ :=
          isCompact_uIcc.exists_isMaxOn ⟨0, Set.left_mem_uIcc⟩ hcont.continuousOn
        exact ⟨‖1 + (s : ℝ) * r₀‖, norm_nonneg _, fun r hr ↦ hr₀ hr⟩
      obtain ⟨C2, hC2_nn, hC2⟩ : ∃ C2 : ℝ, 0 ≤ C2 ∧
          ∀ r ∈ Set.uIcc 0 x, ‖Real.exp r - 1‖ ≤ C2 := by
        have hcont : Continuous fun r : ℝ ↦ ‖Real.exp r - 1‖ := by fun_prop
        obtain ⟨r₀, _, hr₀⟩ :=
          isCompact_uIcc.exists_isMaxOn ⟨0, Set.left_mem_uIcc⟩ hcont.continuousOn
        exact ⟨‖Real.exp r₀ - 1‖, norm_nonneg _, fun r hr ↦ hr₀ hr⟩
      have h := hasSum_intervalIntegral_of_norm_le
        (F := fun m r ↦ (1 + (s : ℝ) * r) * (Real.exp r - 1) ^ m / (m.factorial : ℝ) * y ^ m)
        (f := fun r ↦ (1 + (s : ℝ) * r) * Real.exp (y * (Real.exp r - 1)))
        (M := fun m ↦ C1 * (C2 * |y|) ^ m / (m.factorial : ℝ))
        (a := 0) (b := x)
        (fun m ↦ by fun_prop) (by fun_prop)
        (fun r _ ↦ by
          have hexp : HasSum (fun m : ℕ ↦ (y * (Real.exp r - 1)) ^ m / (m.factorial : ℝ))
              (Real.exp (y * (Real.exp r - 1))) := by
            rw [Real.exp_eq_exp_ℝ]
            exact NormedSpace.expSeries_div_hasSum_exp _
          refine (hexp.mul_left (1 + (s : ℝ) * r)).congr_fun fun m ↦ ?_
          rw [mul_pow]; ring)
        (((Real.summable_pow_div_factorial (C2 * |y|)).mul_left C1).congr fun m ↦ by ring)
        (fun m r hr ↦ by
          rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow]
          simp only [Real.norm_eq_abs, Nat.abs_cast]
          rw [mul_pow]
          have h1' := hC1 r hr
          have h2' := hC2 r hr
          rw [Real.norm_eq_abs] at h1' h2'
          have hnum : |1 + (s : ℝ) * r| * |Real.exp r - 1| ^ m * |y| ^ m ≤
              C1 * (C2 ^ m * |y| ^ m) := by
            calc
              |1 + (s : ℝ) * r| * |Real.exp r - 1| ^ m * |y| ^ m
                  ≤ C1 * C2 ^ m * |y| ^ m := by gcongr
              _ = _ := by ring
          calc
            |1 + (s : ℝ) * r| * |Real.exp r - 1| ^ m / (m.factorial : ℝ) * |y| ^ m
                = |1 + (s : ℝ) * r| * |Real.exp r - 1| ^ m * |y| ^ m / (m.factorial : ℝ) := by ring
            _ ≤ C1 * (C2 ^ m * |y| ^ m) / (m.factorial : ℝ) := by gcongr)
      refine h.congr_fun fun m ↦ ?_
      dsimp only [c2]
      rw [intervalIntegral.integral_mul_const]
    have h3 : HasSum (fun m : ℕ ↦ c3 m * y ^ m)
        (∑ j ∈ Finset.range s,
          ∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
            Real.exp r * (Real.exp t - 1) ^ j * Real.exp ((j : ℝ) * (r - t)) / (j.factorial : ℝ) *
              Real.exp (y * (Real.exp (r - t) - 1)) * y ^ (j + 1)) := by
      have hterm : ∀ j ∈ Finset.range s,
          HasSum (fun m : ℕ ↦ (if j + 1 ≤ m then I1 j (m - 1 - j) else 0) * y ^ m)
            (∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
              Real.exp r * (Real.exp t - 1) ^ j * Real.exp ((j : ℝ) * (r - t)) / (j.factorial : ℝ) *
                Real.exp (y * (Real.exp (r - t) - 1)) * y ^ (j + 1)) := by
        intro j _
        have hdb := (hasSum_double_integral_exp_mul x y
          (fun r t ↦ Real.exp r * (Real.exp t - 1) ^ j *
            Real.exp ((j : ℝ) * (r - t)) / (j.factorial : ℝ))
          (by fun_prop)).mul_right (y ^ (j + 1))
        rw [← hasSum_nat_add_iff' (j + 1)]
        have hfin : (∑ i ∈ Finset.range (j + 1),
            (if j + 1 ≤ i then I1 j (i - 1 - j) else 0) * y ^ i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [Finset.mem_range] at hi
            simp [show ¬(j + 1 ≤ i) by omega]
        rw [hfin, sub_zero]
        have hlim : (∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
              Real.exp r * (Real.exp t - 1) ^ j * Real.exp ((j : ℝ) * (r - t)) / (j.factorial : ℝ) *
                Real.exp (y * (Real.exp (r - t) - 1))) * y ^ (j + 1) =
            ∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
              Real.exp r * (Real.exp t - 1) ^ j * Real.exp ((j : ℝ) * (r - t)) / (j.factorial : ℝ) *
                Real.exp (y * (Real.exp (r - t) - 1)) * y ^ (j + 1) := by
          rw [← intervalIntegral.integral_mul_const]
          refine intervalIntegral.integral_congr fun r _ ↦ ?_
          rw [← intervalIntegral.integral_mul_const]
        rw [hlim] at hdb
        refine hdb.congr_fun fun m ↦ ?_
        simp only [show j + 1 ≤ m + (j + 1) by omega, ↓reduceIte,
          show m + (j + 1) - 1 - j = m by omega, pow_add]
        dsimp only [I1]
        ring
      simpa only [c3, Finset.sum_mul] using hasSum_sum hterm
    have h4 : HasSum (fun m : ℕ ↦ c4 m * y ^ m)
        ((s : ℝ) * ∑ j ∈ Finset.range (s + 1),
          ∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
            (Real.exp t - 1) ^ j * Real.exp ((j : ℝ) * (r - t)) / (j.factorial : ℝ) *
              Real.exp (y * (Real.exp (r - t) - 1)) * y ^ j) := by
      have hterm : ∀ j ∈ Finset.range (s + 1),
          HasSum (fun m : ℕ ↦ (if j ≤ m then I2 j (m - j) else 0) * y ^ m)
            (∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
              (Real.exp t - 1) ^ j * Real.exp ((j : ℝ) * (r - t)) / (j.factorial : ℝ) *
                Real.exp (y * (Real.exp (r - t) - 1)) * y ^ j) := by
        intro j _
        have hdb := (hasSum_double_integral_exp_mul x y
          (fun r t ↦ (Real.exp t - 1) ^ j *
            Real.exp ((j : ℝ) * (r - t)) / (j.factorial : ℝ))
          (by fun_prop)).mul_right (y ^ j)
        rw [← hasSum_nat_add_iff' j]
        have hfin : (∑ i ∈ Finset.range j,
            (if j ≤ i then I2 j (i - j) else 0) * y ^ i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [Finset.mem_range] at hi
            simp [show ¬(j ≤ i) by omega]
        rw [hfin, sub_zero]
        have hlim : (∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
              (Real.exp t - 1) ^ j * Real.exp ((j : ℝ) * (r - t)) / (j.factorial : ℝ) *
                Real.exp (y * (Real.exp (r - t) - 1))) * y ^ j =
            ∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
              (Real.exp t - 1) ^ j * Real.exp ((j : ℝ) * (r - t)) / (j.factorial : ℝ) *
                Real.exp (y * (Real.exp (r - t) - 1)) * y ^ j := by
          rw [← intervalIntegral.integral_mul_const]
          refine intervalIntegral.integral_congr fun r _ ↦ ?_
          rw [← intervalIntegral.integral_mul_const]
        rw [hlim] at hdb
        refine hdb.congr_fun fun m ↦ ?_
        simp only [show j ≤ m + j by omega, ↓reduceIte, Nat.add_sub_cancel, pow_add]
        dsimp only [I2]
        ring
      have hsum4 := (hasSum_sum hterm).mul_left (s : ℝ)
      refine hsum4.congr_fun fun m ↦ ?_
      dsimp only [c4]
      rw [mul_assoc, Finset.sum_mul]
    have hcomb := ((h1.sub h2).sub h3).add h4
    refine (hcomb.congr_fun fun m ↦ by ring).trans_eq ?_
    have hsum3 :
        (∑ j ∈ Finset.range s,
          ∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
            Real.exp r * (Real.exp t - 1) ^ j * Real.exp ((j : ℝ) * (r - t)) / (j.factorial : ℝ) *
              Real.exp (y * (Real.exp (r - t) - 1)) * y ^ (j + 1)) =
        ∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
          Real.exp (y * (Real.exp (r - t) - 1)) *
            (y * Real.exp r * truncExp (s - 1) ((Real.exp t - 1) * Real.exp (r - t) * y)) := by
      rw [integral_finset_sum_cont _ _
        (fun j _ ↦ continuous_intervalIntegral_param _ (by fun_prop))]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [integral_finset_sum_cont _ _ (fun j _ ↦ by fun_prop)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [truncExp_def, Nat.sub_add_cancel (by omega), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, mul_pow, Real.exp_nat_mul, pow_succ y j]
      ring
    have hsum4 :
        (s : ℝ) * (∑ j ∈ Finset.range (s + 1),
          ∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
            (Real.exp t - 1) ^ j * Real.exp ((j : ℝ) * (r - t)) / (j.factorial : ℝ) *
              Real.exp (y * (Real.exp (r - t) - 1)) * y ^ j) =
        ∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
          Real.exp (y * (Real.exp (r - t) - 1)) *
            ((s : ℝ) * truncExp s ((Real.exp t - 1) * Real.exp (r - t) * y)) := by
      rw [integral_finset_sum_cont _ _
        (fun j _ ↦ continuous_intervalIntegral_param _ (by fun_prop)),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [integral_finset_sum_cont _ _ (fun j _ ↦ by fun_prop),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [truncExp_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, mul_pow, Real.exp_nat_mul]
      ring
    have h34 :
        (∑ j ∈ Finset.range s,
          ∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
            Real.exp r * (Real.exp t - 1) ^ j * Real.exp ((j : ℝ) * (r - t)) / (j.factorial : ℝ) *
              Real.exp (y * (Real.exp (r - t) - 1)) * y ^ (j + 1)) -
        (s : ℝ) * (∑ j ∈ Finset.range (s + 1),
          ∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
            (Real.exp t - 1) ^ j * Real.exp ((j : ℝ) * (r - t)) / (j.factorial : ℝ) *
              Real.exp (y * (Real.exp (r - t) - 1)) * y ^ j) =
        ∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
          Real.exp (y * (Real.exp (r - t) - 1)) *
            (y * Real.exp r * truncExp (s - 1) ((Real.exp t - 1) * Real.exp (r - t) * y) -
              (s : ℝ) * truncExp s ((Real.exp t - 1) * Real.exp (r - t) * y)) := by
      rw [hsum3, hsum4]
      have hcA : Continuous fun p : ℝ × ℝ ↦
          Real.exp (y * (Real.exp (p.1 - p.2) - 1)) *
            (y * Real.exp p.1 *
              truncExp (s - 1) ((Real.exp p.2 - 1) * Real.exp (p.1 - p.2) * y)) := by
        have hc1 : Continuous fun p : ℝ × ℝ ↦ Real.exp (y * (Real.exp (p.1 - p.2) - 1)) := by
          fun_prop
        have hc2 : Continuous fun p : ℝ × ℝ ↦ y * Real.exp p.1 := by fun_prop
        have harg : Continuous fun p : ℝ × ℝ ↦ (Real.exp p.2 - 1) * Real.exp (p.1 - p.2) * y := by
          fun_prop
        exact hc1.mul (hc2.mul ((continuous_truncExp (s - 1)).comp harg))
      have hcB : Continuous fun p : ℝ × ℝ ↦
          Real.exp (y * (Real.exp (p.1 - p.2) - 1)) *
            ((s : ℝ) * truncExp s ((Real.exp p.2 - 1) * Real.exp (p.1 - p.2) * y)) := by
        have hc1 : Continuous fun p : ℝ × ℝ ↦ Real.exp (y * (Real.exp (p.1 - p.2) - 1)) := by
          fun_prop
        have harg : Continuous fun p : ℝ × ℝ ↦ (Real.exp p.2 - 1) * Real.exp (p.1 - p.2) * y := by
          fun_prop
        exact hc1.mul (continuous_const.mul ((continuous_truncExp s).comp harg))
      rw [← intervalIntegral.integral_sub
        ((continuous_intervalIntegral_param _ hcA).intervalIntegrable 0 x)
        ((continuous_intervalIntegral_param _ hcB).intervalIntegrable 0 x)]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      have hcAr : Continuous fun t : ℝ ↦
          Real.exp (y * (Real.exp (r - t) - 1)) *
            (y * Real.exp r * truncExp (s - 1) ((Real.exp t - 1) * Real.exp (r - t) * y)) :=
        hcA.comp (continuous_const.prodMk continuous_id)
      have hcBr : Continuous fun t : ℝ ↦
          Real.exp (y * (Real.exp (r - t) - 1)) *
            ((s : ℝ) * truncExp s ((Real.exp t - 1) * Real.exp (r - t) * y)) :=
        hcB.comp (continuous_const.prodMk continuous_id)
      rw [← intervalIntegral.integral_sub (hcAr.intervalIntegrable 0 r)
        (hcBr.intervalIntegrable 0 r)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    rw [← h34]
    ring
  have hcoeff := powerSeries_coeff_unique hLHS hRHS k
  rw [hcoeff]
  dsimp only [c1, c2, c3, c4]
  have h3eq :
      (∑ j ∈ Finset.range s, if j + 1 ≤ k then I1 j (k - 1 - j) else 0) =
      (1 / ((k - 1).factorial : ℝ)) *
        ∑ j ∈ Finset.range s,
          ∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
            (((k - 1).choose j : ℝ) * Real.exp r *
              (Real.exp (r - t) - 1) ^ (k - 1 - j) * (Real.exp t - 1) ^ j *
              Real.exp ((j : ℝ) * (r - t))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : j + 1 ≤ k) h)]
    dsimp only [I1]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hch := choose_div_factorial_eq (k := k - 1) (j := j) (by omega)
    calc
      Real.exp r * (Real.exp t - 1) ^ j * Real.exp ((j : ℝ) * (r - t)) / (j.factorial : ℝ) *
          ((Real.exp (r - t) - 1) ^ (k - 1 - j) / ((k - 1 - j).factorial : ℝ))
          = (1 / ((k - 1 - j).factorial : ℝ) * (1 / (j.factorial : ℝ))) *
              (Real.exp r * (Real.exp (r - t) - 1) ^ (k - 1 - j) * (Real.exp t - 1) ^ j *
                Real.exp ((j : ℝ) * (r - t))) := by ring
      _ = (((k - 1).choose j : ℝ) / ((k - 1).factorial : ℝ)) *
            (Real.exp r * (Real.exp (r - t) - 1) ^ (k - 1 - j) * (Real.exp t - 1) ^ j *
              Real.exp ((j : ℝ) * (r - t))) := by rw [← hch]
      _ = _ := by ring
  have h4eq :
      (s : ℝ) * (∑ j ∈ Finset.range (s + 1), if j ≤ k then I2 j (k - j) else 0) =
      ((s : ℝ) / (k.factorial : ℝ)) *
        ∑ j ∈ Finset.range (s + 1),
          ∫ r in (0 : ℝ)..x, ∫ t in (0 : ℝ)..r,
            ((k.choose j : ℝ) * (Real.exp (r - t) - 1) ^ (k - j) *
              (Real.exp t - 1) ^ j * Real.exp ((j : ℝ) * (r - t))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : j ≤ k) h)]
    dsimp only [I2]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hch := choose_div_factorial_eq (k := k) (j := j) (by omega)
    calc
      (s : ℝ) * ((Real.exp t - 1) ^ j * Real.exp ((j : ℝ) * (r - t)) / (j.factorial : ℝ) *
          ((Real.exp (r - t) - 1) ^ (k - j) / ((k - j).factorial : ℝ)))
          = (s : ℝ) * (1 / ((k - j).factorial : ℝ) * (1 / (j.factorial : ℝ))) *
              ((Real.exp (r - t) - 1) ^ (k - j) * (Real.exp t - 1) ^ j *
                Real.exp ((j : ℝ) * (r - t))) := by ring
      _ = (s : ℝ) * ((k.choose j : ℝ) / (k.factorial : ℝ)) *
            ((Real.exp (r - t) - 1) ^ (k - j) * (Real.exp t - 1) ^ j *
              Real.exp ((j : ℝ) * (r - t))) := by rw [← hch]
      _ = _ := by ring
  rw [h3eq, h4eq]

end Papers.arxiv_2504_03013
