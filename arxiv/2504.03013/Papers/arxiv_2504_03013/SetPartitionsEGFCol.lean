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

public import Papers.arxiv_2504_03013.SetPartitionsGF
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Column Exponential Generating Functions $Q_k(x)$ and Bell EGF

This module formalizes the first half of the exponential generating function analysis in Section 4
(Part 2) of `main.tex` (`arXiv:2504.03013`): the total occurrences
$q_n$ across all set partitions of $[n]$, the Bell number exponential generating function
$\sum_{n \ge 0} B_n x^n / n! = e^{e^x - 1}$, analytic utilities for power series and parameter
integrals, and the column exponential generating functions $Q_k(x)$ together with their first- and
second-order differential equations (`main.tex`, lines 401–408).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

/-! ## Total occurrences across all set partitions and Bell EGF -/

/-- Total number of occurrences of $a(a+s)$ across all set partitions of `Fin n` (denoted $q_n$
for fixed $s$). -/
noncomputable def totalPartitionAllAscDiff (n s : ℕ) : ℕ :=
  ∑ P : Finpartition (Finset.univ : Finset (Fin n)), partitionAscDiffCount s P

theorem totalPartitionAllAscDiff_def (n s : ℕ) :
    totalPartitionAllAscDiff n s =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)), partitionAscDiffCount s P :=
  (rfl)

theorem totalPartitionAllAscDiff_eq_sum (n s : ℕ) :
    totalPartitionAllAscDiff n s =
      ∑ k ∈ Finset.range (n + 1), totalPartitionAscDiff n k s := by
  rw [totalPartitionAllAscDiff_def]
  have hmaps : ∀ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin n)))),
      P.parts.card ∈ Finset.range (n + 1) := by
    intro P _
    rw [Finset.mem_range]
    have hle : P.parts.card ≤ (Finset.univ : Finset (Fin n)).card := P.card_parts_le_card
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [totalPartitionAscDiff_def]

theorem totalPartitionAllAscDiff_eq_sum_Icc (n s : ℕ) :
    totalPartitionAllAscDiff n s =
      ∑ k ∈ Finset.Icc (s + 1) n, totalPartitionAscDiff n k s := by
  rw [totalPartitionAllAscDiff_eq_sum]
  symm
  refine Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)
  · simp only [Finset.mem_Icc] at hk
    exact Finset.mem_range.mpr (by omega)
  · simp only [Finset.mem_range] at hk
    simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
    exact totalPartitionAscDiff_eq_zero_of_le (by omega)

/-- Exponential generating function of the Bell numbers:
$\sum_{n=0}^{\infty} B_n \frac{x^n}{n!} = e^{e^x - 1}$. -/
theorem hasSum_bell_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ (n.bell : ℝ) * x ^ n / (n.factorial : ℝ))
      (Real.exp (Real.exp x - 1)) := by
  let f : ℕ × ℕ → ℝ := fun p ↦ (p.1.stirlingSecond p.2 : ℝ) * x ^ p.1 / (p.1.factorial : ℝ)
  let g : ℕ × ℕ → ℝ := fun p ↦ (p.1.stirlingSecond p.2 : ℝ) * |x| ^ p.1 / (p.1.factorial : ℝ)
  have hg_nonneg : ∀ p : ℕ × ℕ, 0 ≤ g p := fun p ↦ by dsimp only [g]; positivity
  have hg_col : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ g (n, k)) ((Real.exp |x| - 1) ^ k / (k.factorial : ℝ)) :=
    fun k ↦ Real.hasSum_stirlingSecond_div_factorial k |x|
  have hg_swap_summable : Summable (fun p : ℕ × ℕ ↦ g (p.2, p.1)) := by
    rw [summable_prod_of_nonneg (fun p ↦ hg_nonneg (p.2, p.1))]
    refine ⟨fun k ↦ (hg_col k).summable, ?_⟩
    have htsum : (fun k : ℕ ↦ ∑' n : ℕ, g (n, k)) =
        fun k : ℕ ↦ (Real.exp |x| - 1) ^ k / (k.factorial : ℝ) :=
      funext fun k ↦ (hg_col k).tsum_eq
    rw [htsum]
    exact Real.summable_pow_div_factorial (Real.exp |x| - 1)
  have hg_summable : Summable g := hg_swap_summable.prod_symm
  have hf_summable : Summable f := by
    refine Summable.of_norm_bounded hg_summable fun p ↦ ?_
    dsimp only [f, g]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
  have hf_row : ∀ n : ℕ,
      HasSum (fun k : ℕ ↦ f (n, k)) ((n.bell : ℝ) * x ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [Nat.bell_eq_sum_stirlingSecond, Nat.cast_sum, Finset.sum_mul, Finset.sum_div]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    dsimp only [f]
    rw [Finset.mem_range, not_lt] at hk
    rw [Nat.stirlingSecond_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_div]
  have hrow_sum : Summable (fun n : ℕ ↦ (n.bell : ℝ) * x ^ n / (n.factorial : ℝ)) := by
    have hdom : Summable fun n : ℕ ↦ ∑' k : ℕ, g (n, k) :=
      ((summable_prod_of_nonneg hg_nonneg).mp hg_summable).2
    refine Summable.of_norm_bounded hdom fun n ↦ ?_
    rw [← (hf_row n).tsum_eq]
    have hgn : Summable fun k : ℕ ↦ g (n, k) :=
      ((summable_prod_of_nonneg hg_nonneg).mp hg_summable).1 n
    have hfn_norm : ∀ k : ℕ, ‖f (n, k)‖ ≤ g (n, k) := fun k ↦ by
      dsimp only [f, g]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    have hfn_sum : Summable fun k : ℕ ↦ ‖f (n, k)‖ :=
      hgn.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hfn_norm
    exact le_trans (norm_tsum_le_tsum_norm hfn_sum) (hfn_sum.tsum_le_tsum hfn_norm hgn)
  have htsum_eq :
      (∑' n : ℕ, (n.bell : ℝ) * x ^ n / (n.factorial : ℝ)) = Real.exp (Real.exp x - 1) := by
    calc
      (∑' n : ℕ, (n.bell : ℝ) * x ^ n / (n.factorial : ℝ))
          = ∑' n : ℕ, ∑' k : ℕ, f (n, k) :=
            tsum_congr fun n ↦ (hf_row n).tsum_eq.symm
      _ = ∑' k : ℕ, ∑' n : ℕ, f (n, k) :=
            Summable.tsum_comm hf_summable.prod_symm
      _ = ∑' k : ℕ, (Real.exp x - 1) ^ k / (k.factorial : ℝ) :=
            tsum_congr fun k ↦ (Real.hasSum_stirlingSecond_div_factorial k x).tsum_eq
      _ = Real.exp (Real.exp x - 1) := by
            rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [← htsum_eq]
  exact hrow_sum.hasSum

/-! ## General analytic utilities for power series and interval integrals -/

/-- Uniqueness of globally convergent real power series coefficients. -/
theorem powerSeries_coeff_unique {a b : ℕ → ℝ} {f : ℝ → ℝ}
    (ha : ∀ x : ℝ, HasSum (fun n : ℕ ↦ a n * x ^ n) (f x))
    (hb : ∀ x : ℝ, HasSum (fun n : ℕ ↦ b n * x ^ n) (f x)) (n : ℕ) :
    a n = b n := by
  have hpa : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simpa [zero_add, smul_eq_mul, mul_comm, FormalMultilinearSeries.coeff_ofScalars] using ha x
  have hpb : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ b) 0 := by
    rw [hasFPowerSeriesAt_iff]
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simpa [zero_add, smul_eq_mul, mul_comm, FormalMultilinearSeries.coeff_ofScalars] using hb x
  have heq := hpa.eq_formalMultilinearSeries hpb
  have hc := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p.coeff n) heq
  simpa [FormalMultilinearSeries.coeff_ofScalars] using hc

/-- Uniqueness of globally convergent real exponential generating function coefficients. -/
theorem egf_coeff_unique {a b : ℕ → ℝ} {f : ℝ → ℝ}
    (ha : ∀ x : ℝ, HasSum (fun n : ℕ ↦ a n * x ^ n / (n.factorial : ℝ)) (f x))
    (hb : ∀ x : ℝ, HasSum (fun n : ℕ ↦ b n * x ^ n / (n.factorial : ℝ)) (f x)) (n : ℕ) :
    a n = b n := by
  have h := powerSeries_coeff_unique
    (a := fun m ↦ a m / (m.factorial : ℝ))
    (b := fun m ↦ b m / (m.factorial : ℝ))
    (fun x ↦ (ha x).congr_fun fun m ↦ by ring)
    (fun x ↦ (hb x).congr_fun fun m ↦ by ring) n
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (div_left_inj₀ hfac).mp h

/-- Termwise differentiation of an everywhere-convergent exponential power series on `ℝ`. -/
theorem hasDerivAt_tsum_div_factorial {a : ℕ → ℝ}
    (hdom : ∀ R : ℝ, 0 ≤ R → Summable fun n : ℕ ↦ |a (n + 1)| * R ^ n / (n.factorial : ℝ))
    (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∑' n : ℕ, a n * t ^ n / (n.factorial : ℝ))
      (∑' n : ℕ, a (n + 1) * x ^ n / (n.factorial : ℝ)) x := by
  let R : ℝ := |x| + 1
  have hRpos : 0 < R := by dsimp only [R]; positivity
  let g : ℕ → ℝ → ℝ := fun n t ↦ a n * t ^ n / (n.factorial : ℝ)
  let g' : ℕ → ℝ → ℝ := fun n t ↦
    if n = 0 then 0 else a n * t ^ (n - 1) / ((n - 1).factorial : ℝ)
  let u : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else |a n| * R ^ (n - 1) / ((n - 1).factorial : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using hdom R hRpos.le
  have hg : ∀ n y, y ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    cases n with
    | zero =>
      simpa [g, g'] using hasDerivAt_const y (a 0)
    | succ m =>
      simp only [g, g', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have h1 : HasDerivAt (fun t : ℝ ↦ a (m + 1) * t ^ (m + 1) / ((m + 1).factorial : ℝ))
          (a (m + 1) * (((m + 1 : ℕ) : ℝ) * y ^ m) / ((m + 1).factorial : ℝ)) y :=
        ((hasDerivAt_pow (m + 1) y).const_mul (a (m + 1))).div_const ((m + 1).factorial : ℝ)
      refine h1.congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm1]
  have hg' : ∀ n y, y ∈ Metric.ball (0 : ℝ) R → ‖g' n y‖ ≤ u n := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    cases n with
    | zero => simp [g', u]
    | succ m =>
      simp only [g', u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast]
      gcongr
  have hg0 : Summable fun n : ℕ ↦ g n 0 := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    simp [g, zero_pow hn]
  have hxmem : x ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    dsimp only [R]; linarith
  have h0mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) R := Metric.mem_ball_self hRpos
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hg hg' h0mem hg0 hxmem
  refine hderiv.congr_deriv ?_
  have hg'sum : Summable fun n : ℕ ↦ g' n x := hu.of_norm_bounded fun n ↦ hg' n x hxmem
  rw [hg'sum.tsum_eq_zero_add]
  simp [g']

private theorem intervalIntegral_finset_sum_cont {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℝ)
    (hF : ∀ i ∈ S, Continuous (F i)) (a b : ℝ) :
    (∑ i ∈ S, ∫ t in a..b, F i t) = ∫ t in a..b, ∑ i ∈ S, F i t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))]
    have h1 : IntervalIntegrable (F i) MeasureTheory.volume a b :=
      (hF i (Finset.mem_insert_self i s)).intervalIntegrable a b
    have h2 : Continuous (fun t ↦ ∑ j ∈ s, F j t) := by
      have h : ∀ j ∈ s, Continuous (F j) := fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)
      fun_prop
    rw [← intervalIntegral.integral_add h1 (h2.intervalIntegrable a b)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Finset.sum_insert hi]

/-- Termwise interval integration of a uniformly dominated series of continuous functions. -/
theorem hasSum_intervalIntegral_of_norm_le {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {M : ℕ → ℝ} {a b : ℝ}
    (hF_cont : ∀ n, Continuous (F n)) (hf_cont : Continuous f)
    (hsum : ∀ t ∈ Set.uIcc a b, HasSum (fun n ↦ F n t) (f t))
    (hM_sum : Summable M) (hbound : ∀ n, ∀ t ∈ Set.uIcc a b, ‖F n t‖ ≤ M n) :
    HasSum (fun n ↦ ∫ t in a..b, F n t) (∫ t in a..b, f t) := by
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  have hM_nonneg : ∀ n, 0 ≤ M n := fun n ↦
    le_trans (norm_nonneg (F n a)) (hbound n a Set.left_mem_uIcc)
  have hM_fin : Filter.Tendsto (fun S : Finset ℕ ↦ (∑' n, M n) - ∑ n ∈ S, M n)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := ∑' n, M n)).sub hM_sum.hasSum
  have hscaled : Filter.Tendsto (fun S : Finset ℕ ↦ |b - a| * ((∑' n, M n) - ∑ n ∈ S, M n))
      Filter.atTop (nhds 0) := by
    simpa using hM_fin.const_mul |b - a|
  filter_upwards [(Metric.tendsto_nhds.mp hscaled) ε hε] with S hS
  rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hS
  · rw [Real.dist_eq, ← Real.norm_eq_abs]
    have hsum_int : (∑ n ∈ S, ∫ t in a..b, F n t) = ∫ t in a..b, ∑ n ∈ S, F n t :=
      intervalIntegral_finset_sum_cont S F (fun n _ ↦ hF_cont n) a b
    have hcont_S : Continuous fun t ↦ ∑ n ∈ S, F n t := by fun_prop
    rw [hsum_int, ← intervalIntegral.integral_sub (hcont_S.intervalIntegrable a b)
      (hf_cont.intervalIntegrable a b)]
    have hC : ∀ t ∈ Set.uIcc a b,
        ‖(∑ n ∈ S, F n t) - f t‖ ≤ (∑' n, M n) - ∑ n ∈ S, M n := by
      intro t ht
      have hFt_sum : Summable (fun n ↦ F n t) := (hsum t ht).summable
      have hF_split := hFt_sum.sum_add_tsum_compl (s := S)
      rw [(hsum t ht).tsum_eq] at hF_split
      have hM_split := hM_sum.sum_add_tsum_compl (s := S)
      have hdiff_eq : (∑ n ∈ S, F n t) - f t = -(∑' x : ↑(S : Set ℕ)ᶜ, F x.1 t) := by
        linarith
      have hM_tail : (∑' x : ↑(S : Set ℕ)ᶜ, M x.1) = (∑' n, M n) - ∑ n ∈ S, M n := by
        linarith
      rw [hdiff_eq, norm_neg, ← hM_tail]
      have hM_sub : Summable fun x : ↑(S : Set ℕ)ᶜ ↦ M x.1 := hM_sum.subtype _
      have hF_norm_sub : Summable fun x : ↑(S : Set ℕ)ᶜ ↦ ‖F x.1 t‖ :=
        hM_sub.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ hbound x.1 t ht)
      exact le_trans (norm_tsum_le_tsum_norm hF_norm_sub)
        (hF_norm_sub.tsum_le_tsum (fun x ↦ hbound x.1 t ht) hM_sub)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := (∑' n, M n) - ∑ n ∈ S, M n)
      (fun t ht ↦ hC t (Set.uIoc_subset_uIcc ht))
    linarith
  · refine mul_nonneg (abs_nonneg _) ?_
    have hle : ∑ n ∈ S, M n ≤ ∑' n, M n := hM_sum.sum_le_tsum S (fun n _ ↦ hM_nonneg n)
    linarith

/-- Continuity of parameter-dependent interval integrals $r \mapsto \int_0^r G(r, t)\,dt$ for a
jointly continuous integrand $G$. -/
theorem continuous_intervalIntegral_param (G : ℝ → ℝ → ℝ)
    (hG : Continuous fun p : ℝ × ℝ ↦ G p.1 p.2) :
    Continuous fun r : ℝ ↦ ∫ t in (0 : ℝ)..r, G r t := by
  refine continuous_iff_continuousAt.mpr fun r₀ ↦ ?_
  let a0 : ℝ := min 0 (r₀ - 1)
  let b0 : ℝ := max 0 (r₀ + 1)
  let B : Set (ℝ × ℝ) := Set.Icc a0 b0 ×ˢ Set.Icc a0 b0
  have hB_cpt : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hB_uc : UniformContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) B :=
    hB_cpt.uniformContinuousOn_of_continuous hG.continuousOn
  obtain ⟨MG, hMG_nn, hMG⟩ : ∃ MG : ℝ, 0 ≤ MG ∧ ∀ p ∈ B, ‖G p.1 p.2‖ ≤ MG := by
    have hne : B.Nonempty := ⟨(0, 0),
      ⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_left _ _, le_max_left _ _⟩⟩
    obtain ⟨p₀, _, hp₀⟩ := hB_cpt.exists_isMaxOn hne hG.norm.continuousOn
    exact ⟨‖G p₀.1 p₀.2‖, norm_nonneg _, fun p hp ↦ hp₀ hp⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let L : ℝ := |r₀| + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  have hε1 : 0 < ε / (2 * L) := by positivity
  rw [Metric.uniformContinuousOn_iff] at hB_uc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hB_uc (ε / (2 * L)) hε1
  let δ : ℝ := min (min 1 δ₁) (ε / (2 * (MG + 1)))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    exact lt_min (lt_min one_pos hδ₁_pos) (by positivity)
  refine ⟨δ, hδ_pos, fun r hr ↦ ?_⟩
  have hr1 : |r - r₀| < 1 := by
    have hle : δ ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
    rw [Real.dist_eq] at hr; linarith
  have hrδ₁ : |r - r₀| < δ₁ := by
    have hle : δ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_right _ _)
    rw [Real.dist_eq] at hr; linarith
  have hrM : |r - r₀| < ε / (2 * (MG + 1)) := by
    have hle : δ ≤ ε / (2 * (MG + 1)) := min_le_right _ _
    rw [Real.dist_eq] at hr; linarith
  have hr_in : r ∈ Set.Icc a0 b0 := by
    rw [abs_lt] at hr1
    exact ⟨le_trans (min_le_right _ _) (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
  have hr0_in : r₀ ∈ Set.Icc a0 b0 :=
    ⟨le_trans (min_le_right _ _) (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
  have hsub_B : ∀ w ∈ Set.Icc a0 b0, Set.uIcc 0 w ⊆ Set.Icc a0 b0 := by
    intro w hw t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 hw.2⟩
    · exact ⟨le_trans hw.1 h1, le_trans h2 (le_max_left _ _)⟩
  have hcont_r : Continuous fun t ↦ G r t := hG.comp (continuous_const.prodMk continuous_id)
  have hcont_r0 : Continuous fun t ↦ G r₀ t := hG.comp (continuous_const.prodMk continuous_id)
  have hsplit_int :
      (∫ t in (0 : ℝ)..r, G r t) - (∫ t in (0 : ℝ)..r₀, G r₀ t) =
      (∫ t in (0 : ℝ)..r₀, (G r t - G r₀ t)) + (∫ t in r₀..r, G r t) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hcont_r.intervalIntegrable (μ := MeasureTheory.volume) 0 r₀)
      (hcont_r.intervalIntegrable (μ := MeasureTheory.volume) r₀ r)
    rw [← hadd, intervalIntegral.integral_sub (hcont_r.intervalIntegrable 0 r₀)
      (hcont_r0.intervalIntegrable 0 r₀)]
    ring
  rw [Real.dist_eq, ← Real.norm_eq_abs, hsplit_int]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  have hpart1 : ‖∫ t in (0 : ℝ)..r₀, (G r t - G r₀ t)‖ ≤ (ε / (2 * L)) * |r₀ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    have htB : t ∈ Set.Icc a0 b0 := hsub_B r₀ hr0_in (Set.uIoc_subset_uIcc ht)
    have hdist : dist (r, t) (r₀, t) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      exact hrδ₁
    have hlt := hδ₁ (r, t) ⟨hr_in, htB⟩ (r₀, t) ⟨hr0_in, htB⟩ hdist
    rw [Real.dist_eq, ← Real.norm_eq_abs] at hlt
    exact hlt.le
  have hpart1' : ‖∫ t in (0 : ℝ)..r₀, (G r t - G r₀ t)‖ < ε / 2 := by
    rw [sub_zero] at hpart1
    have hlt : |r₀| < L := by dsimp only [L]; linarith
    calc
      ‖∫ t in (0 : ℝ)..r₀, (G r t - G r₀ t)‖ ≤ (ε / (2 * L)) * |r₀| := hpart1
      _ < (ε / (2 * L)) * L := mul_lt_mul_of_pos_left hlt hε1
      _ = ε / 2 := by field_simp [ne_of_gt hL]
  have hpart2 : ‖∫ t in r₀..r, G r t‖ ≤ MG * |r - r₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    have htB : t ∈ Set.Icc a0 b0 := by
      have hmem := Set.uIoc_subset_uIcc ht
      rw [Set.mem_uIcc] at hmem
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨le_trans hr0_in.1 h1, le_trans h2 hr_in.2⟩
      · exact ⟨le_trans hr_in.1 h1, le_trans h2 hr0_in.2⟩
    exact hMG (r, t) ⟨hr_in, htB⟩
  have hpart2' : ‖∫ t in r₀..r, G r t‖ < ε / 2 := by
    calc
      ‖∫ t in r₀..r, G r t‖ ≤ MG * |r - r₀| := hpart2
      _ ≤ (MG + 1) * |r - r₀| := by gcongr; linarith
      _ < (MG + 1) * (ε / (2 * (MG + 1))) := mul_lt_mul_of_pos_left hrM (by positivity)
      _ = ε / 2 := by field_simp [show MG + 1 ≠ 0 by positivity]
  linarith

/-! ## Column exponential generating functions $Q_k(x)$ and column ODE -/

/-- Exponential generating function $Q_k(x) = \sum_{n \ge 0} q_{n,k} \frac{x^n}{n!}$ for the total
number of occurrences of $a(a+s)$ across all $k$-block set partitions of $[n]$. -/
noncomputable def partEGFCol (k s : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, (totalPartitionAscDiff n k s : ℝ) * x ^ n / (n.factorial : ℝ)

theorem partEGFCol_def (k s : ℕ) (x : ℝ) :
    partEGFCol k s x =
      ∑' n : ℕ, (totalPartitionAscDiff n k s : ℝ) * x ^ n / (n.factorial : ℝ) :=
  (rfl)

theorem partEGFCol_eq_zero_of_le {k s : ℕ} (hk : k ≤ s) (x : ℝ) :
    partEGFCol k s x = 0 := by
  simp [partEGFCol_def, totalPartitionAscDiff_eq_zero_of_le hk]

theorem totalPartitionAscDiff_zero (k s : ℕ) : totalPartitionAscDiff 0 k s = 0 := by
  rw [totalPartitionAscDiff_def]
  refine Finset.sum_eq_zero fun P _ ↦ ?_
  rw [partitionAscDiffCount_def, rgfAscDiffCount_zero]

theorem totalPartitionAscDiff_one (k s : ℕ) : totalPartitionAscDiff 1 k s = 0 := by
  rw [totalPartitionAscDiff_def]
  refine Finset.sum_eq_zero fun P _ ↦ ?_
  rw [partitionAscDiffCount_def, rgfAscDiffCount_one]

@[simp]
theorem partEGFCol_zero (k s : ℕ) : partEGFCol k s 0 = 0 := by
  rw [partEGFCol_def]
  have h0 : ∀ n : ℕ, (totalPartitionAscDiff n k s : ℝ) * (0 : ℝ) ^ n / (n.factorial : ℝ) = 0 := by
    intro n
    cases n with
    | zero => simp [totalPartitionAscDiff_zero]
    | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
  simp [h0]

theorem totalPartitionAscDiff_le (n k s : ℕ) :
    totalPartitionAscDiff n k s ≤ n * n.stirlingSecond k := by
  rw [totalPartitionAscDiff_def]
  have hcard :
      (Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦ P.parts.card = k)).card =
      n.stirlingSecond k := by
    simpa using Finpartition.card_filter_card_parts_eq (Finset.univ : Finset (Fin n)) k
  calc
    ∑ P ∈ Finset.univ.filter
        (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦ P.parts.card = k),
        partitionAscDiffCount s P
        ≤ ∑ _P ∈ Finset.univ.filter
            (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦ P.parts.card = k), n := by
          refine Finset.sum_le_sum fun P _ ↦ ?_
          rw [partitionAscDiffCount_def, rgfAscDiffCount_def]
          have hle : (Finset.univ.filter (fun i : Fin (n - 1) ↦
              (Finpartition.equivRestrictedGrowthSeq n P) ⟨i.1 + 1, by omega⟩ =
              (Finpartition.equivRestrictedGrowthSeq n P) ⟨i.1, by omega⟩ + s)).card ≤
              (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_filter_le _ _
          simp only [Finset.card_univ, Fintype.card_fin] at hle
          omega
    _ = (Finset.univ.filter
          (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦ P.parts.card = k)).card * n := by
          rw [Finset.sum_const, smul_eq_mul]
    _ = n * n.stirlingSecond k := by rw [hcard, mul_comm]

theorem nat_add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    omega

private theorem stirlingSecond_succ_le (n k : ℕ) :
    (n + 1).stirlingSecond k ≤ k * n.stirlingSecond k + n.stirlingSecond (k - 1) := by
  cases k with
  | zero => simp
  | succ j =>
    rw [Nat.stirlingSecond_succ_succ, Nat.add_sub_cancel]

private theorem stirlingSecond_succ_succ_le (n k : ℕ) :
    (n + 2).stirlingSecond k ≤
      k * k * n.stirlingSecond k + (2 * k) * n.stirlingSecond (k - 1) +
        n.stirlingSecond (k - 2) := by
  have h1 := stirlingSecond_succ_le (n + 1) k
  have h2 := stirlingSecond_succ_le n k
  have h3 := stirlingSecond_succ_le n (k - 1)
  have hsub : k - 1 - 1 = k - 2 := by omega
  rw [hsub] at h3
  have hk1 : k - 1 ≤ k := Nat.sub_le k 1
  nlinarith

private theorem summable_stirling_mul_two_pow (k : ℕ) (R : ℝ) :
    Summable fun n : ℕ ↦ (n.stirlingSecond k : ℝ) * (2 * R) ^ n / (n.factorial : ℝ) :=
  (Real.hasSum_stirlingSecond_div_factorial k (2 * R)).summable

theorem summable_partEGFCol_term (k s : ℕ) (x : ℝ) :
    Summable fun n : ℕ ↦ (totalPartitionAscDiff n k s : ℝ) * x ^ n / (n.factorial : ℝ) := by
  refine Summable.of_norm_bounded (summable_stirling_mul_two_pow k |x|) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast, mul_pow]
  have hq : (totalPartitionAscDiff n k s : ℝ) ≤ (n : ℝ) * (n.stirlingSecond k : ℝ) := by
    exact_mod_cast totalPartitionAscDiff_le n k s
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    have h := nat_add_one_le_two_pow n
    exact_mod_cast (by omega : n ≤ 2 ^ n)
  have hnum : (totalPartitionAscDiff n k s : ℝ) * |x| ^ n ≤
      (n.stirlingSecond k : ℝ) * ((2 : ℝ) ^ n * |x| ^ n) := by
    calc
      (totalPartitionAscDiff n k s : ℝ) * |x| ^ n
          ≤ ((n : ℝ) * (n.stirlingSecond k : ℝ)) * |x| ^ n := by gcongr
      _ ≤ ((2 : ℝ) ^ n * (n.stirlingSecond k : ℝ)) * |x| ^ n := by gcongr
      _ = _ := by ring
  gcongr

private theorem summable_partEGFCol_deriv_dom (k s : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦
      |(totalPartitionAscDiff (n + 1) k s : ℝ)| * R ^ n / (n.factorial : ℝ) := by
  have hsum : Summable fun n : ℕ ↦
      (k : ℝ) * ((n.stirlingSecond k : ℝ) * (2 * R) ^ n / (n.factorial : ℝ)) +
        (n.stirlingSecond (k - 1) : ℝ) * (2 * R) ^ n / (n.factorial : ℝ) :=
    ((summable_stirling_mul_two_pow k R).mul_left (k : ℝ)).add
      (summable_stirling_mul_two_pow (k - 1) R)
  refine hsum.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  rw [Nat.abs_cast]
  have hq : (totalPartitionAscDiff (n + 1) k s : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * ((n + 1).stirlingSecond k : ℝ) := by
    exact_mod_cast totalPartitionAscDiff_le (n + 1) k s
  have hst : ((n + 1).stirlingSecond k : ℝ) ≤
      (k : ℝ) * (n.stirlingSecond k : ℝ) + (n.stirlingSecond (k - 1) : ℝ) := by
    exact_mod_cast stirlingSecond_succ_le n k
  have hn : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast nat_add_one_le_two_pow n
  have hnum : (totalPartitionAscDiff (n + 1) k s : ℝ) * R ^ n ≤
      (k : ℝ) * ((n.stirlingSecond k : ℝ) * (2 * R) ^ n) +
        (n.stirlingSecond (k - 1) : ℝ) * (2 * R) ^ n := by
    rw [mul_pow]
    calc
      (totalPartitionAscDiff (n + 1) k s : ℝ) * R ^ n
          ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1).stirlingSecond k : ℝ) * R ^ n := by gcongr
      _ ≤ (2 : ℝ) ^ n * ((k : ℝ) * (n.stirlingSecond k : ℝ) + (n.stirlingSecond (k - 1) : ℝ)) *
            R ^ n := by gcongr
      _ = _ := by ring
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right hnum hfac.le

private theorem summable_partEGFCol_deriv2_dom (k s : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n : ℕ ↦
      |(totalPartitionAscDiff (n + 2) k s : ℝ)| * R ^ n / (n.factorial : ℝ) := by
  have hsum : Summable fun n : ℕ ↦
      2 * ((k : ℝ) ^ 2 * ((n.stirlingSecond k : ℝ) * (2 * R) ^ n / (n.factorial : ℝ)) +
        (2 * (k : ℝ)) * ((n.stirlingSecond (k - 1) : ℝ) * (2 * R) ^ n / (n.factorial : ℝ)) +
        ((n.stirlingSecond (k - 2) : ℝ) * (2 * R) ^ n / (n.factorial : ℝ))) :=
    ((((summable_stirling_mul_two_pow k R).mul_left ((k : ℝ) ^ 2)).add
      ((summable_stirling_mul_two_pow (k - 1) R).mul_left (2 * (k : ℝ)))).add
      (summable_stirling_mul_two_pow (k - 2) R)).mul_left 2
  refine hsum.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  rw [Nat.abs_cast]
  have hq : (totalPartitionAscDiff (n + 2) k s : ℝ) ≤
      ((n + 2 : ℕ) : ℝ) * ((n + 2).stirlingSecond k : ℝ) := by
    exact_mod_cast totalPartitionAscDiff_le (n + 2) k s
  have hst : ((n + 2).stirlingSecond k : ℝ) ≤
      (k : ℝ) ^ 2 * (n.stirlingSecond k : ℝ) + (2 * (k : ℝ)) * (n.stirlingSecond (k - 1) : ℝ) +
        (n.stirlingSecond (k - 2) : ℝ) := by
    have h' : ((n + 2).stirlingSecond k : ℝ) ≤
        (k : ℝ) * (k : ℝ) * (n.stirlingSecond k : ℝ) +
          (2 * (k : ℝ)) * (n.stirlingSecond (k - 1) : ℝ) + (n.stirlingSecond (k - 2) : ℝ) := by
      exact_mod_cast stirlingSecond_succ_succ_le n k
    linarith [sq (k : ℝ)]
  have hn : ((n + 2 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
    have h := nat_add_one_le_two_pow n
    exact_mod_cast (by omega : n + 2 ≤ 2 * 2 ^ n)
  have hnum : (totalPartitionAscDiff (n + 2) k s : ℝ) * R ^ n ≤
      2 * ((k : ℝ) ^ 2 * ((n.stirlingSecond k : ℝ) * (2 * R) ^ n) +
        (2 * (k : ℝ)) * ((n.stirlingSecond (k - 1) : ℝ) * (2 * R) ^ n) +
        (n.stirlingSecond (k - 2) : ℝ) * (2 * R) ^ n) := by
    rw [mul_pow]
    calc
      (totalPartitionAscDiff (n + 2) k s : ℝ) * R ^ n
          ≤ ((n + 2 : ℕ) : ℝ) * ((n + 2).stirlingSecond k : ℝ) * R ^ n := by gcongr
      _ ≤ (2 * (2 : ℝ) ^ n) *
            ((k : ℝ) ^ 2 * (n.stirlingSecond k : ℝ) +
              (2 * (k : ℝ)) * (n.stirlingSecond (k - 1) : ℝ) +
              (n.stirlingSecond (k - 2) : ℝ)) * R ^ n := by gcongr
      _ = _ := by ring
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hrhs :
      2 * ((k : ℝ) ^ 2 * ((n.stirlingSecond k : ℝ) * (2 * R) ^ n / (n.factorial : ℝ)) +
        (2 * (k : ℝ)) * ((n.stirlingSecond (k - 1) : ℝ) * (2 * R) ^ n / (n.factorial : ℝ)) +
        (n.stirlingSecond (k - 2) : ℝ) * (2 * R) ^ n / (n.factorial : ℝ)) =
      2 * ((k : ℝ) ^ 2 * ((n.stirlingSecond k : ℝ) * (2 * R) ^ n) +
        (2 * (k : ℝ)) * ((n.stirlingSecond (k - 1) : ℝ) * (2 * R) ^ n) +
        (n.stirlingSecond (k - 2) : ℝ) * (2 * R) ^ n) / (n.factorial : ℝ) := by
    ring
  rw [hrhs]
  exact div_le_div_of_nonneg_right hnum hfac.le

theorem hasDerivAt_partEGFCol (k s : ℕ) (x : ℝ) :
    HasDerivAt (partEGFCol k s)
      (∑' n : ℕ, (totalPartitionAscDiff (n + 1) k s : ℝ) * x ^ n / (n.factorial : ℝ)) x := by
  have hfun : partEGFCol k s =
      fun t : ℝ ↦ ∑' n : ℕ, (totalPartitionAscDiff n k s : ℝ) * t ^ n / (n.factorial : ℝ) :=
    funext fun t ↦ partEGFCol_def k s t
  rw [hfun]
  exact hasDerivAt_tsum_div_factorial
    (a := fun n ↦ (totalPartitionAscDiff n k s : ℝ))
    (fun R hR ↦ summable_partEGFCol_deriv_dom k s hR) x

theorem hasDerivAt_deriv_partEGFCol (k s : ℕ) (x : ℝ) :
    HasDerivAt (deriv (partEGFCol k s))
      (∑' n : ℕ, (totalPartitionAscDiff (n + 2) k s : ℝ) * x ^ n / (n.factorial : ℝ)) x := by
  have hfun : deriv (partEGFCol k s) =
      fun t : ℝ ↦ ∑' n : ℕ, (totalPartitionAscDiff (n + 1) k s : ℝ) * t ^ n / (n.factorial : ℝ) :=
    funext fun t ↦ (hasDerivAt_partEGFCol k s t).deriv
  rw [hfun]
  exact hasDerivAt_tsum_div_factorial
    (a := fun n ↦ (totalPartitionAscDiff (n + 1) k s : ℝ))
    (fun R hR ↦ summable_partEGFCol_deriv2_dom k s hR) x

theorem norm_partEGFCol_le (k s : ℕ) {R x : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) :
    ‖partEGFCol k s x‖ ≤ (Real.exp (2 * R) - 1) ^ k / (k.factorial : ℝ) := by
  rw [partEGFCol_def, ← (Real.hasSum_stirlingSecond_div_factorial k (2 * R)).tsum_eq]
  have hsum := summable_stirling_mul_two_pow k R
  have hbound : ∀ n : ℕ, ‖(totalPartitionAscDiff n k s : ℝ) * x ^ n / (n.factorial : ℝ)‖ ≤
      (n.stirlingSecond k : ℝ) * (2 * R) ^ n / (n.factorial : ℝ) := by
    intro n
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast, mul_pow]
    have hq : (totalPartitionAscDiff n k s : ℝ) ≤ (n : ℝ) * (n.stirlingSecond k : ℝ) := by
      exact_mod_cast totalPartitionAscDiff_le n k s
    have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      have h := nat_add_one_le_two_pow n
      exact_mod_cast (by omega : n ≤ 2 ^ n)
    have hnum : (totalPartitionAscDiff n k s : ℝ) * |x| ^ n ≤
        (n.stirlingSecond k : ℝ) * ((2 : ℝ) ^ n * R ^ n) := by
      calc
        (totalPartitionAscDiff n k s : ℝ) * |x| ^ n
            ≤ ((n : ℝ) * (n.stirlingSecond k : ℝ)) * R ^ n := by gcongr
        _ ≤ ((2 : ℝ) ^ n * (n.stirlingSecond k : ℝ)) * R ^ n := by gcongr
        _ = _ := by ring
    gcongr
  have hnsum : Summable fun n : ℕ ↦
      ‖(totalPartitionAscDiff n k s : ℝ) * x ^ n / (n.factorial : ℝ)‖ :=
    hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  exact le_trans (norm_tsum_le_tsum_norm hnsum) (hnsum.tsum_le_tsum hbound hsum)

theorem norm_deriv_partEGFCol_le (k s : ℕ) {R x : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) :
    ‖deriv (partEGFCol k s) x‖ ≤
      (k : ℝ) * ((Real.exp (2 * R) - 1) ^ k / (k.factorial : ℝ)) +
        (Real.exp (2 * R) - 1) ^ (k - 1) / ((k - 1).factorial : ℝ) := by
  rw [(hasDerivAt_partEGFCol k s x).deriv]
  have h1 := Real.hasSum_stirlingSecond_div_factorial k (2 * R)
  have h2 := Real.hasSum_stirlingSecond_div_factorial (k - 1) (2 * R)
  have hsum := (h1.mul_left (k : ℝ)).add h2
  rw [← hsum.tsum_eq]
  have hbound : ∀ n : ℕ, ‖(totalPartitionAscDiff (n + 1) k s : ℝ) * x ^ n / (n.factorial : ℝ)‖ ≤
      (k : ℝ) * ((n.stirlingSecond k : ℝ) * (2 * R) ^ n / (n.factorial : ℝ)) +
        (n.stirlingSecond (k - 1) : ℝ) * (2 * R) ^ n / (n.factorial : ℝ) := by
    intro n
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    have hq : (totalPartitionAscDiff (n + 1) k s : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) * ((n + 1).stirlingSecond k : ℝ) := by
      exact_mod_cast totalPartitionAscDiff_le (n + 1) k s
    have hst : ((n + 1).stirlingSecond k : ℝ) ≤
        (k : ℝ) * (n.stirlingSecond k : ℝ) + (n.stirlingSecond (k - 1) : ℝ) := by
      exact_mod_cast stirlingSecond_succ_le n k
    have hn : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast nat_add_one_le_two_pow n
    have hnum : (totalPartitionAscDiff (n + 1) k s : ℝ) * |x| ^ n ≤
        (k : ℝ) * ((n.stirlingSecond k : ℝ) * (2 * R) ^ n) +
          (n.stirlingSecond (k - 1) : ℝ) * (2 * R) ^ n := by
      rw [mul_pow]
      calc
        (totalPartitionAscDiff (n + 1) k s : ℝ) * |x| ^ n
            ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1).stirlingSecond k : ℝ) * R ^ n := by gcongr
        _ ≤ (2 : ℝ) ^ n *
              ((k : ℝ) * (n.stirlingSecond k : ℝ) + (n.stirlingSecond (k - 1) : ℝ)) * R ^ n := by
              gcongr
        _ = _ := by ring
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right hnum hfac.le
  have hnsum : Summable fun n : ℕ ↦
      ‖(totalPartitionAscDiff (n + 1) k s : ℝ) * x ^ n / (n.factorial : ℝ)‖ :=
    hsum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  exact le_trans (norm_tsum_le_tsum_norm hnsum) (hnsum.tsum_le_tsum hbound hsum.summable)

theorem norm_deriv2_partEGFCol_le (k s : ℕ) {R x : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) :
    ‖deriv (deriv (partEGFCol k s)) x‖ ≤
      2 * ((k : ℝ) ^ 2 * ((Real.exp (2 * R) - 1) ^ k / (k.factorial : ℝ)) +
        (2 * (k : ℝ)) * ((Real.exp (2 * R) - 1) ^ (k - 1) / ((k - 1).factorial : ℝ)) +
        (Real.exp (2 * R) - 1) ^ (k - 2) / ((k - 2).factorial : ℝ)) := by
  rw [(hasDerivAt_deriv_partEGFCol k s x).deriv]
  have h1 := Real.hasSum_stirlingSecond_div_factorial k (2 * R)
  have h2 := Real.hasSum_stirlingSecond_div_factorial (k - 1) (2 * R)
  have h3 := Real.hasSum_stirlingSecond_div_factorial (k - 2) (2 * R)
  have hsum := (((h1.mul_left ((k : ℝ) ^ 2)).add (h2.mul_left (2 * (k : ℝ)))).add h3).mul_left 2
  rw [← hsum.tsum_eq]
  have hbound : ∀ n : ℕ, ‖(totalPartitionAscDiff (n + 2) k s : ℝ) * x ^ n / (n.factorial : ℝ)‖ ≤
      2 * ((k : ℝ) ^ 2 * ((n.stirlingSecond k : ℝ) * (2 * R) ^ n / (n.factorial : ℝ)) +
        (2 * (k : ℝ)) * ((n.stirlingSecond (k - 1) : ℝ) * (2 * R) ^ n / (n.factorial : ℝ)) +
        (n.stirlingSecond (k - 2) : ℝ) * (2 * R) ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    have hq : (totalPartitionAscDiff (n + 2) k s : ℝ) ≤
        ((n + 2 : ℕ) : ℝ) * ((n + 2).stirlingSecond k : ℝ) := by
      exact_mod_cast totalPartitionAscDiff_le (n + 2) k s
    have hst : ((n + 2).stirlingSecond k : ℝ) ≤
        (k : ℝ) ^ 2 * (n.stirlingSecond k : ℝ) + (2 * (k : ℝ)) * (n.stirlingSecond (k - 1) : ℝ) +
          (n.stirlingSecond (k - 2) : ℝ) := by
      have h' : ((n + 2).stirlingSecond k : ℝ) ≤
          (k : ℝ) * (k : ℝ) * (n.stirlingSecond k : ℝ) +
            (2 * (k : ℝ)) * (n.stirlingSecond (k - 1) : ℝ) + (n.stirlingSecond (k - 2) : ℝ) := by
        exact_mod_cast stirlingSecond_succ_succ_le n k
      linarith [sq (k : ℝ)]
    have hn : ((n + 2 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
      have h := nat_add_one_le_two_pow n
      exact_mod_cast (by omega : n + 2 ≤ 2 * 2 ^ n)
    have hnum : (totalPartitionAscDiff (n + 2) k s : ℝ) * |x| ^ n ≤
        2 * ((k : ℝ) ^ 2 * ((n.stirlingSecond k : ℝ) * (2 * R) ^ n) +
          (2 * (k : ℝ)) * ((n.stirlingSecond (k - 1) : ℝ) * (2 * R) ^ n) +
          (n.stirlingSecond (k - 2) : ℝ) * (2 * R) ^ n) := by
      rw [mul_pow]
      calc
        (totalPartitionAscDiff (n + 2) k s : ℝ) * |x| ^ n
            ≤ ((n + 2 : ℕ) : ℝ) * ((n + 2).stirlingSecond k : ℝ) * R ^ n := by gcongr
        _ ≤ (2 * (2 : ℝ) ^ n) *
              ((k : ℝ) ^ 2 * (n.stirlingSecond k : ℝ) +
                (2 * (k : ℝ)) * (n.stirlingSecond (k - 1) : ℝ) +
                (n.stirlingSecond (k - 2) : ℝ)) * R ^ n := by gcongr
        _ = _ := by ring
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hrhs :
        2 * ((k : ℝ) ^ 2 * ((n.stirlingSecond k : ℝ) * (2 * R) ^ n / (n.factorial : ℝ)) +
          (2 * (k : ℝ)) * ((n.stirlingSecond (k - 1) : ℝ) * (2 * R) ^ n / (n.factorial : ℝ)) +
          (n.stirlingSecond (k - 2) : ℝ) * (2 * R) ^ n / (n.factorial : ℝ)) =
        2 * ((k : ℝ) ^ 2 * ((n.stirlingSecond k : ℝ) * (2 * R) ^ n) +
          (2 * (k : ℝ)) * ((n.stirlingSecond (k - 1) : ℝ) * (2 * R) ^ n) +
          (n.stirlingSecond (k - 2) : ℝ) * (2 * R) ^ n) / (n.factorial : ℝ) := by
      ring
    rw [hrhs]
    exact div_le_div_of_nonneg_right hnum hfac.le
  have hnsum : Summable fun n : ℕ ↦
      ‖(totalPartitionAscDiff (n + 2) k s : ℝ) * x ^ n / (n.factorial : ℝ)‖ :=
    hsum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  exact le_trans (norm_tsum_le_tsum_norm hnsum) (hnsum.tsum_le_tsum hbound hsum.summable)

private theorem totalPartitionAscDiff_recurrence {k s : ℕ} (hs : 2 ≤ s) (hk : s + 1 ≤ k) (n : ℕ) :
    (totalPartitionAscDiff (n + 1) k s : ℝ) - (k : ℝ) * (totalPartitionAscDiff n k s : ℝ) -
        (totalPartitionAscDiff n (k - 1) s : ℝ) =
      (n.stirlingSecond k : ℝ) -
        (s : ℝ) * (if n = 0 then 0 else ((n - 1).stirlingSecond k : ℝ)) := by
  have hgf := one_sub_mul_totalPartitionAscGenFun_sub ℝ hs hk
  have hc := congrArg (PowerSeries.coeff (n + 1)) hgf
  have hsmul : ∀ (c : ℝ) (f : PowerSeries ℝ),
      PowerSeries.coeff (n + 1) ((1 - c • PowerSeries.X) * f) =
        PowerSeries.coeff (n + 1) f - c * PowerSeries.coeff n f := by
    intro c f
    rw [sub_mul, one_mul, map_sub, Algebra.smul_mul_assoc, map_smul, smul_eq_mul,
      PowerSeries.coeff_succ_X_mul]
  rw [map_sub, hsmul, PowerSeries.coeff_succ_X_mul, coeff_totalPartitionAscGenFun,
    coeff_totalPartitionAscGenFun, coeff_totalPartitionAscGenFun] at hc
  have hrhs :
      PowerSeries.coeff (n + 1)
        ((1 - (s : ℝ) • PowerSeries.X) * PowerSeries.X *
          PowerSeries.stirlingSecondOrdSeries ℝ k) =
      (n.stirlingSecond k : ℝ) -
        (s : ℝ) * (if n = 0 then 0 else ((n - 1).stirlingSecond k : ℝ)) := by
    rw [mul_assoc, hsmul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_stirlingSecondOrdSeries]
    cases n with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ m => simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_stirlingSecondOrdSeries]
  rw [hrhs] at hc
  exact hc

private theorem hasSum_integral_exp_sub_one_pow_div_factorial (k : ℕ) (x : ℝ) :
    HasSum (fun n : ℕ ↦
        (if n = 0 then (0 : ℝ) else ((n - 1).stirlingSecond k : ℝ)) * x ^ n / (n.factorial : ℝ))
      (∫ t in (0 : ℝ)..x, (Real.exp t - 1) ^ k / (k.factorial : ℝ)) := by
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 0 else ((n - 1).stirlingSecond k : ℝ)
  let F : ℝ → ℝ := fun t ↦ ∑' n : ℕ, a n * t ^ n / (n.factorial : ℝ)
  have hdom : ∀ R : ℝ, 0 ≤ R → Summable fun n : ℕ ↦ |a (n + 1)| * R ^ n / (n.factorial : ℝ) := by
    intro R _
    exact (Real.hasSum_stirlingSecond_div_factorial k R).summable.congr fun n ↦ by simp [a]
  have hF_deriv : ∀ t : ℝ, HasDerivAt F ((Real.exp t - 1) ^ k / (k.factorial : ℝ)) t := by
    intro t
    have h := hasDerivAt_tsum_div_factorial hdom t
    refine h.congr_deriv ?_
    simpa [a] using (Real.hasSum_stirlingSecond_div_factorial k t).tsum_eq
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    have h0 : ∀ n : ℕ, a n * (0 : ℝ) ^ n / (n.factorial : ℝ) = 0 := fun n ↦ by
      cases n with
      | zero => simp [a]
      | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
    simp [h0]
  have hint : (∫ t in (0 : ℝ)..x, (Real.exp t - 1) ^ k / (k.factorial : ℝ)) = F x := by
    have hcont : Continuous (fun t : ℝ ↦ (Real.exp t - 1) ^ k / (k.factorial : ℝ)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t)
      (hcont.intervalIntegrable 0 x), hF0, sub_zero]
  rw [hint]
  have hF_sum : Summable fun n : ℕ ↦ a n * x ^ n / (n.factorial : ℝ) := by
    rw [← summable_nat_add_iff 1]
    have h := (Real.hasSum_stirlingSecond_div_factorial k |x|).summable.mul_right |x|
    refine Summable.of_norm_bounded h fun n ↦ ?_
    simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, pow_succ, Nat.factorial_succ]
    push_cast
    have hle : (n.factorial : ℝ) ≤ ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      have hpos : (0 : ℝ) ≤ (n.factorial : ℝ) := by positivity
      nlinarith
    calc
      (n.stirlingSecond k : ℝ) * (|x| ^ n * |x|) / (((n : ℝ) + 1) * (n.factorial : ℝ))
          ≤ (n.stirlingSecond k : ℝ) * (|x| ^ n * |x|) / (n.factorial : ℝ) := by gcongr
      _ = (n.stirlingSecond k : ℝ) * |x| ^ n / (n.factorial : ℝ) * |x| := by ring
  exact hF_sum.hasSum

/-- Column differential equation for $Q_k(x)$ (`main.tex`, line 402):
$Q_k'(x) - k Q_k(x) - Q_{k-1}(x) = \frac{(e^x - 1)^k}{k!} - s \int_0^x \frac{(e^t - 1)^k}{k!}\,dt$
for $s \ge 2$ and $k \ge s + 1$. -/
theorem deriv_partEGFCol_sub_mul_sub {k s : ℕ} (hs : 2 ≤ s) (hk : s + 1 ≤ k) (x : ℝ) :
    deriv (partEGFCol k s) x - (k : ℝ) * partEGFCol k s x - partEGFCol (k - 1) s x =
      (Real.exp x - 1) ^ k / (k.factorial : ℝ) -
        (s : ℝ) * ∫ t in (0 : ℝ)..x, (Real.exp t - 1) ^ k / (k.factorial : ℝ) := by
  have h1 : HasSum (fun n : ℕ ↦
      (totalPartitionAscDiff (n + 1) k s : ℝ) * x ^ n / (n.factorial : ℝ))
      (deriv (partEGFCol k s) x) := by
    rw [(hasDerivAt_partEGFCol k s x).deriv]
    exact ((summable_partEGFCol_deriv_dom k s (abs_nonneg x)).of_norm_bounded fun n ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]).hasSum
  have h2 : HasSum (fun n : ℕ ↦
      (k : ℝ) * ((totalPartitionAscDiff n k s : ℝ) * x ^ n / (n.factorial : ℝ)))
      ((k : ℝ) * partEGFCol k s x) :=
    (summable_partEGFCol_term k s x).hasSum.mul_left (k : ℝ)
  have h3 : HasSum (fun n : ℕ ↦
      (totalPartitionAscDiff n (k - 1) s : ℝ) * x ^ n / (n.factorial : ℝ))
      (partEGFCol (k - 1) s x) :=
    (summable_partEGFCol_term (k - 1) s x).hasSum
  have hLHS := (h1.sub h2).sub h3
  have hRHS := (Real.hasSum_stirlingSecond_div_factorial k x).sub
    ((hasSum_integral_exp_sub_one_pow_div_factorial k x).mul_left (s : ℝ))
  refine hLHS.unique (hRHS.congr_fun fun n ↦ ?_)
  have hrec := totalPartitionAscDiff_recurrence hs hk n
  calc
    (totalPartitionAscDiff (n + 1) k s : ℝ) * x ^ n / (n.factorial : ℝ) -
        (k : ℝ) * ((totalPartitionAscDiff n k s : ℝ) * x ^ n / (n.factorial : ℝ)) -
        (totalPartitionAscDiff n (k - 1) s : ℝ) * x ^ n / (n.factorial : ℝ)
        = ((totalPartitionAscDiff (n + 1) k s : ℝ) - (k : ℝ) * (totalPartitionAscDiff n k s : ℝ) -
            (totalPartitionAscDiff n (k - 1) s : ℝ)) * x ^ n / (n.factorial : ℝ) := by ring
    _ = ((n.stirlingSecond k : ℝ) -
          (s : ℝ) * (if n = 0 then (0 : ℝ) else ((n - 1).stirlingSecond k : ℝ))) * x ^ n /
        (n.factorial : ℝ) := by rw [hrec]
    _ = _ := by ring

/-- Differentiated column differential equation for $Q_k''(v)$ (`main.tex`, line 408). -/
theorem deriv2_partEGFCol_ode {k s : ℕ} (hs : 2 ≤ s) (hk : s + 1 ≤ k) (v : ℝ) :
    deriv (deriv (partEGFCol k s)) v - (k : ℝ) * deriv (partEGFCol k s) v -
        deriv (partEGFCol (k - 1) s) v =
      (Real.exp v - 1) ^ (k - 1) * Real.exp v / ((k - 1).factorial : ℝ) -
        (s : ℝ) * ((Real.exp v - 1) ^ k / (k.factorial : ℝ)) := by
  have hfun : (fun x : ℝ ↦ deriv (partEGFCol k s) x - (k : ℝ) * partEGFCol k s x -
        partEGFCol (k - 1) s x) =
      fun x : ℝ ↦ (Real.exp x - 1) ^ k / (k.factorial : ℝ) -
        (s : ℝ) * ∫ t in (0 : ℝ)..x, (Real.exp t - 1) ^ k / (k.factorial : ℝ) :=
    funext fun x ↦ deriv_partEGFCol_sub_mul_sub hs hk x
  have hL : HasDerivAt (fun x : ℝ ↦ deriv (partEGFCol k s) x - (k : ℝ) * partEGFCol k s x -
        partEGFCol (k - 1) s x)
      (deriv (deriv (partEGFCol k s)) v - (k : ℝ) * deriv (partEGFCol k s) v -
        deriv (partEGFCol (k - 1) s) v) v := by
    have hd1 : HasDerivAt (deriv (partEGFCol k s)) (deriv (deriv (partEGFCol k s)) v) v := by
      have h := hasDerivAt_deriv_partEGFCol k s v
      rwa [h.deriv]
    have hd2 : HasDerivAt (partEGFCol k s) (deriv (partEGFCol k s) v) v := by
      have h := hasDerivAt_partEGFCol k s v
      rwa [h.deriv]
    have hd3 : HasDerivAt (partEGFCol (k - 1) s) (deriv (partEGFCol (k - 1) s) v) v := by
      have h := hasDerivAt_partEGFCol (k - 1) s v
      rwa [h.deriv]
    exact (hd1.sub (hd2.const_mul (k : ℝ))).sub hd3
  have hR1 : HasDerivAt (fun x : ℝ ↦ (Real.exp x - 1) ^ k / (k.factorial : ℝ))
      ((Real.exp v - 1) ^ (k - 1) * Real.exp v / ((k - 1).factorial : ℝ)) v := by
    have hk0n : k ≠ 0 := by omega
    have hpow : HasDerivAt (fun x : ℝ ↦ (Real.exp x - 1) ^ k)
        ((k : ℝ) * (Real.exp v - 1) ^ (k - 1) * Real.exp v) v :=
      (hasDerivAt_pow k (Real.exp v - 1)).comp v ((Real.hasDerivAt_exp v).sub_const 1)
    refine (hpow.div_const (k.factorial : ℝ)).congr_deriv ?_
    have hkfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred hk0n).symm
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0n
    rw [hkfac]
    field_simp [hk0]
  have hR2 : HasDerivAt (fun x : ℝ ↦
        (s : ℝ) * ∫ t in (0 : ℝ)..x, (Real.exp t - 1) ^ k / (k.factorial : ℝ))
      ((s : ℝ) * ((Real.exp v - 1) ^ k / (k.factorial : ℝ))) v := by
    have hcont : Continuous (fun t : ℝ ↦ (Real.exp t - 1) ^ k / (k.factorial : ℝ)) := by fun_prop
    exact (intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 v)
      (hcont.stronglyMeasurableAtFilter _ _)
      hcont.continuousAt).const_mul (s : ℝ)
  have hR : HasDerivAt (fun x : ℝ ↦ (Real.exp x - 1) ^ k / (k.factorial : ℝ) -
        (s : ℝ) * ∫ t in (0 : ℝ)..x, (Real.exp t - 1) ^ k / (k.factorial : ℝ))
      ((Real.exp v - 1) ^ (k - 1) * Real.exp v / ((k - 1).factorial : ℝ) -
        (s : ℝ) * ((Real.exp v - 1) ^ k / (k.factorial : ℝ))) v :=
    hR1.sub hR2
  rw [← hfun] at hR
  exact hL.unique hR

end Papers.arxiv_2504_03013
