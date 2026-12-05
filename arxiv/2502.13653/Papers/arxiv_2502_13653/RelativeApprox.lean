module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Fotakis, Andreas Kalavas, Ioannis
   Psarros, "A Query-Driven Approach to Space-Efficient Range Searching", arXiv:2502.13653,
   https://arxiv.org/abs/2502.13653. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.PACLearning.DoubleSample
public import CslibFrontier.MachineLearning.PACLearning.GrowthFunction
public import CslibFrontier.MachineLearning.PACLearning.VCDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2502_13653.Defs

import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.MachineLearning.PACLearning.HausslerPacking
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product.MapMeasure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative Approximations for VC Classes (Section 2 & Appendix A)

This module proves the statistical learning foundations of Section 2 (`\label{section:prel}`,
`main.tex:166-198`) and Appendix A (`\label{app:corapproxfunctions}`, `main.tex:647-678`)
unconditionally under standard Lean axioms:

- **Theorem 2.1**: Li–Long–Srinivasan `(η, ε)`-relative
  approximation for Boolean VC classes via double-sample symmetrization, Chebyshev ghost-sample
  bounds, dyadic shell decomposition, Haussler sphere packing, and finite Hoeffding chaining
  (`etaEpsilonApprox_of_measurable`, `etaEpsilonApprox_functions`,
  `etaEpsilonApprox_functions_of_le_half`).
- **Corollary 2.2**: Relative `3/8`-error
  approximation (`relativeApprox_of_measurable`, `relativeApprox_functions`), obtained by setting
  `ε = 1/9` via the exact algebraic reduction of Appendix A (`relativeApprox_of_dEta`).
- **Boundary formalization notes**: Disproofs (`etaEpsilonApprox_literal_counterexample`,
  `relativeApprox_literal_counterexample`) showing that for `η ∈ (0, 1)` arbitrarily close to `1`,
  the literal `log (1 / η)` factor vanishes and allows `m < D / 2` where every sample fails on an
  unsampled concept of a shattered `D`-point set, motivating `log (2 / η)` (or `η ≤ 1 / 2`).

## Main results

- `Papers.arxiv_2502_13653.etaEpsilonApprox_of_measurable`
- `Papers.arxiv_2502_13653.etaEpsilonApprox_functions`
- `Papers.arxiv_2502_13653.etaEpsilonApprox_functions_of_le_half`
- `Papers.arxiv_2502_13653.etaEpsilonApprox_literal_counterexample`
- `Papers.arxiv_2502_13653.relativeApprox_of_dEta`
- `Papers.arxiv_2502_13653.relativeApprox_of_measurable`
- `Papers.arxiv_2502_13653.relativeApprox_functions`
- `Papers.arxiv_2502_13653.relativeApprox_literal_counterexample`
-/

public section

open MeasureTheory Set
open Cslib.MachineLearning.PACLearning Cslib.BitString
open scoped ENNReal NNReal Finset BigOperators

namespace Papers.arxiv_2502_13653

/-! ### Elementary Numerical and Combinatorial Helpers -/

/-- Exact identity for the weighted geometric sum `∑_{k < K} (k + 1) / 2^k ≤ 4`. -/
private lemma sum_range_succ_div_two_pow_le (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 1) / 2 ^ k ≤ 4 := by
  have hid : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((k : ℝ) + 1) / 2 ^ k =
      4 - (2 * (n : ℝ) + 4) / 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      field_simp
      ring
  rw [hid K]
  have hnonneg : (0 : ℝ) ≤ (2 * (K : ℝ) + 4) / 2 ^ K := by positivity
  linarith

/-- Geometric tail bound `∑_{j < L} 1 / 2^j ≤ 2`. -/
private lemma sum_range_inv_two_pow_le (L : ℕ) :
    ∑ j ∈ Finset.range L, (1 : ℝ) / 2 ^ j ≤ 2 := by
  have hid : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 : ℝ) / 2 ^ j = 2 - 2 / 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp
      ring
  rw [hid L]
  have hnonneg : (0 : ℝ) ≤ 2 / (2 : ℝ) ^ L := by positivity
  linarith

/-- For every natural number `j`, `(j : ℝ) ≤ 2 ^ j`. -/
private lemma natCast_le_two_pow (j : ℕ) : (j : ℝ) ≤ (2 : ℝ) ^ j := by
  exact_mod_cast Nat.lt_two_pow_self.le

/-- Hoeffding tail bound for weighted sign sums with an upper bound `S` on `∑ i, a i ^ 2`. -/
private lemma card_filter_le_abs_sum_mul_signVal_le_of_sq_le {m : ℕ} (a : Fin m → ℝ) {S t : ℝ}
    (ha : ∑ i, a i ^ 2 ≤ S) (ht : 0 < t) :
    (#{x : Fin m → Bool | t ≤ |∑ i, a i * signVal (x i)|} : ℝ) ≤
      2 * 2 ^ m * Real.exp (-(t ^ 2 / (2 * S))) := by
  have hsq_nonneg : 0 ≤ ∑ i : Fin m, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases eq_or_lt_of_le hsq_nonneg with hzero | hpos
  · have ha0 : ∀ i : Fin m, a i = 0 := fun i => by
      have hle : a i ^ 2 ≤ 0 := by
        have := Finset.single_le_sum (f := fun j : Fin m => a j ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        linarith
      exact sq_eq_zero_iff.1 (le_antisymm hle (sq_nonneg _))
    have hemp : Finset.univ.filter (fun x : Fin m → Bool =>
        t ≤ |∑ i, a i * signVal (x i)|) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_le]
      simp [ha0, ht]
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hbase := card_filter_le_abs_sum_mul_signVal_le a ht.le
    rw [Fintype.card_fin] at hbase
    refine hbase.trans ?_
    gcongr

/-! ### Chebyshev Ghost-Sample Inequality for i.i.d. Bernoulli Indicators -/

/-- Exact variance of a sum of `m` i.i.d. Bernoulli indicators under `PMF.pi`. -/
private lemma sum_pi_bool_sq_sub_mean_le (q : PMF Bool) (m : ℕ) :
    ∑ b : Fin m → Bool, (Cslib.Probability.PMF.pi (fun _ : Fin m => q) b).toReal *
      (((Finset.univ.filter fun i : Fin m => b i = true).card : ℝ) -
        m * (q true).toReal) ^ 2 ≤ m * (q true).toReal := by
  set p := (q true).toReal
  have hp_nonneg : 0 ≤ p := ENNReal.toReal_nonneg
  have hqsum : (q false).toReal + (q true).toReal = 1 := by
    have h := Cslib.Probability.PMF.sum_toReal q
    rw [Fintype.sum_bool, add_comm] at h
    exact h
  have hp_le_one : p ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := q false)]
  let g : Bool → ℝ := fun c => (if c = true then (1 : ℝ) else 0) - p
  have hg_mean : ∑ c : Bool, (q c).toReal * g c = 0 := by
    rw [Fintype.sum_bool]
    simp only [g, ite_true, Bool.false_eq_true, ite_false]
    nlinarith [hqsum]
  have hg_sq : ∑ c : Bool, (q c).toReal * g c ^ 2 ≤ p := by
    rw [Fintype.sum_bool]
    simp only [g, ite_true, Bool.false_eq_true, ite_false]
    have h1 : (q false).toReal = 1 - p := by linarith
    rw [h1]
    nlinarith [sq_nonneg p]
  have hdiff (b : Fin m → Bool) :
      ((Finset.univ.filter fun i : Fin m => b i = true).card : ℝ) - m * p =
        ∑ i : Fin m, g (b i) := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [hdiff, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∀ i : Fin m,
      ∑ b : Fin m → Bool, ∑ j : Fin m,
        (Cslib.Probability.PMF.pi (fun _ : Fin m => q) b).toReal * (g (b i) * g (b j)) =
      ∑ j : Fin m, ∑ b : Fin m → Bool,
        (Cslib.Probability.PMF.pi (fun _ : Fin m => q) b).toReal * (g (b i) * g (b j)) :=
    fun i => Finset.sum_comm
  simp_rw [hswap]
  have hcross : ∀ i j : Fin m, i ≠ j →
      ∑ b : Fin m → Bool,
        (Cslib.Probability.PMF.pi (fun _ : Fin m => q) b).toReal * (g (b i) * g (b j)) = 0 := by
    intro i j hij
    let factor : Fin m → Bool → ℝ :=
      fun k x => (q x).toReal * (if k = i then g x else if k = j then g x else 1)
    have hfact (b : Fin m → Bool) :
        (Cslib.Probability.PMF.pi (fun _ : Fin m => q) b).toReal * (g (b i) * g (b j)) =
          ∏ k : Fin m, factor k (b k) := by
      simp only [factor, Finset.prod_mul_distrib, Cslib.Probability.PMF.pi_apply,
        ENNReal.toReal_prod]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)]
      simp only [↓reduceIte, hij.symm]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
          (if k = i then g (b k) else if k = j then g (b k) else 1) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
          have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
          simp [hki, hkj]
      rw [hrest, mul_one]
    simp_rw [hfact]
    rw [← Fintype.prod_sum factor]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simpa only [factor, ↓reduceIte] using hg_mean
  have hdiag (i : Fin m) :
      ∑ b : Fin m → Bool,
        (Cslib.Probability.PMF.pi (fun _ : Fin m => q) b).toReal * (g (b i) * g (b i)) ≤ p := by
    have h1 := Cslib.Probability.PMF.sum_pi_mul_eval (fun _ : Fin m => q) i (fun c => g c ^ 2)
    simpa only [sq] using h1.le.trans hg_sq
  calc ∑ i : Fin m, ∑ j : Fin m, ∑ b : Fin m → Bool,
        (Cslib.Probability.PMF.pi (fun _ : Fin m => q) b).toReal * (g (b i) * g (b j))
      = ∑ i : Fin m, ∑ b : Fin m → Bool,
          (Cslib.Probability.PMF.pi (fun _ : Fin m => q) b).toReal * (g (b i) * g (b i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i (fun j _ hji => hcross i j hji.symm) (by simp)]
    _ ≤ ∑ _i : Fin m, p := Finset.sum_le_sum fun i _ => hdiag i
    _ = m * p := by simp

/-- Chebyshev tail bound for the empirical mean of an i.i.d. sample of any measurable Boolean
function `f : Z → Bool` under a probability measure `μ`. -/
private lemma measure_pi_chebyshev_bernoulli {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {f : Z → Bool} (hf : Measurable f)
    {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    Measure.pi (fun _ : Fin m => μ)
        {T | t < |empiricalMean f T - (μ {z | f z = true}).toReal|} ≤
      ENNReal.ofReal ((μ {z | f z = true}).toReal / (m * t ^ 2)) := by
  classical
  set q : PMF Bool := (μ.map f).toPMF
  have hmap : (Measure.pi fun _ : Fin m => μ).map (fun T i => f (T i)) =
      (Cslib.Probability.PMF.pi fun _ : Fin m => q).toMeasure :=
    Cslib.Probability.PMF.map_measurePi_eq_toMeasure_pi _ fun _ => hf.aemeasurable
  have hfm : Measurable fun (T : Fin m → Z) i => f (T i) :=
    measurable_pi_iff.2 fun i => hf.comp (measurable_pi_apply i)
  have hqt : q true = μ {z | f z = true} :=
    (Measure.toPMF_apply _ _).trans (Measure.map_apply hf (measurableSet_singleton true))
  set p := (μ {z | f z = true}).toReal
  have hp_eq : (q true).toReal = p := congrArg ENNReal.toReal hqt
  set E : Set (Fin m → Bool) :=
    {b | t < |((Finset.univ.filter fun i : Fin m => b i = true).card : ℝ) / m - p|}
  have hpre : {T : Fin m → Z | t < |empiricalMean f T - p|} =
      (fun (T : Fin m → Z) i => f (T i)) ⁻¹' E := by
    ext T; simp [E, empiricalMean_eq]
  rw [hpre, ← Measure.map_apply hfm (Set.toFinite E).measurableSet, hmap,
    PMF.toMeasure_apply_fintype]
  set EF : Finset (Fin m → Bool) := Finset.univ.filter fun b => b ∈ E
  have hsum_eq : ∑ b : Fin m → Bool, E.indicator (Cslib.Probability.PMF.pi fun _ => q) b =
      ENNReal.ofReal (∑ b ∈ EF, (Cslib.Probability.PMF.pi (fun _ : Fin m => q) b).toReal) := by
    simp_rw [Set.indicator_apply]
    rw [← Finset.sum_filter (p := fun b => b ∈ E),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm
  rw [hsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hmarkov : (m * t) ^ 2 * ∑ b ∈ EF, (Cslib.Probability.PMF.pi (fun _ : Fin m => q) b).toReal ≤
      m * p := by
    calc (m * t) ^ 2 * ∑ b ∈ EF, (Cslib.Probability.PMF.pi (fun _ : Fin m => q) b).toReal
        = ∑ b ∈ EF, (Cslib.Probability.PMF.pi (fun _ : Fin m => q) b).toReal * (m * t) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => mul_comm _ _
      _ ≤ ∑ b ∈ EF, (Cslib.Probability.PMF.pi (fun _ : Fin m => q) b).toReal *
            (((Finset.univ.filter fun i : Fin m => b i = true).card : ℝ) -
              m * (q true).toReal) ^ 2 := by
          refine Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hbE : t < |((Finset.univ.filter fun i : Fin m => b i = true).card : ℝ) / m - p| :=
            (Finset.mem_filter.1 hb).2
          have hmul : m * t < |((Finset.univ.filter fun i : Fin m => b i = true).card : ℝ) -
              m * p| := by
            have h1 := mul_lt_mul_of_pos_left hbE hmR
            have hrhs : (m : ℝ) * |((Finset.univ.filter fun i : Fin m => b i = true).card : ℝ) /
                m - p| = |((Finset.univ.filter fun i : Fin m => b i = true).card : ℝ) - m * p| := by
              rw [← abs_of_pos hmR, ← abs_mul, mul_sub, abs_of_pos hmR,
                mul_div_cancel₀ _ hmR.ne']
            linarith
          rw [hp_eq]
          have hmt : 0 ≤ (m : ℝ) * t := by positivity
          have hsq := sq_le_sq' (by linarith [abs_nonneg (((Finset.univ.filter fun i : Fin m =>
            b i = true).card : ℝ) - m * p)]) hmul.le
          rwa [sq_abs] at hsq
      _ ≤ ∑ b : Fin m → Bool, (Cslib.Probability.PMF.pi (fun _ : Fin m => q) b).toReal *
            (((Finset.univ.filter fun i : Fin m => b i = true).card : ℝ) -
              m * (q true).toReal) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun b => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      _ ≤ m * (q true).toReal := sum_pi_bool_sq_sub_mean_le q m
      _ = m * p := by rw [hp_eq]
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-! ### Double-Sample Relative-Deviation Symmetrization & Chaining -/

/-- The double-sample relative-deviation event for `G`: some `f ∈ G` exhibits empirical means on
the two samples differing by more than `(ε / 4) * (η + μ₁ + μ₂)`. -/
def doubleSampleDEtaEvent {Z : Type*} (G : ConceptClass Z Bool) (m : ℕ) (η ε : ℝ) :
    Set ((Fin m → Z) × (Fin m → Z)) :=
  {z | ∃ f ∈ G, (ε / 4) * (η + empiricalMean f z.1 + empiricalMean f z.2) <
    |empiricalMean f z.1 - empiricalMean f z.2|}

/-- Membership characterization for `doubleSampleDEtaEvent`. -/
lemma mem_doubleSampleDEtaEvent {Z : Type*} {G : ConceptClass Z Bool} {m : ℕ} {η ε : ℝ}
    {z : (Fin m → Z) × (Fin m → Z)} :
    z ∈ doubleSampleDEtaEvent G m η ε ↔
      ∃ f ∈ G, (ε / 4) * (η + empiricalMean f z.1 + empiricalMean f z.2) <
        |empiricalMean f z.1 - empiricalMean f z.2| := by
  unfold doubleSampleDEtaEvent; rfl

/-- Algebraic triangle inequality for the ghost-sample reduction of `d_η`. -/
private lemma ghost_triangle_dEta {η ε p p1 p2 : ℝ} (hη : 0 < η) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hp : 0 ≤ p) (hp1 : 0 ≤ p1)
    (h1 : ε * (η + p + p1) < |p1 - p|)
    (h2 : |p2 - p| ≤ (ε / 4) * (η + 2 * p)) :
    (ε / 4) * (η + p1 + p2) < |p1 - p2| := by
  have h2_lo : -(ε / 4 * (η + 2 * p)) ≤ p2 - p := (abs_le.1 h2).1
  have h2_hi : p2 - p ≤ ε / 4 * (η + 2 * p) := (abs_le.1 h2).2
  have hp2_ub : p2 ≤ p + (1 / 4) * (η + 2 * p) := by nlinarith
  rcases le_total p p1 with hle | hlt
  · rw [abs_of_nonneg (sub_nonneg.2 hle)] at h1
    have hdiff : p1 - p2 > ε * (η + p + p1) - (ε / 4) * (η + 2 * p) := by linarith
    have hlt_abs : (ε / 4) * (η + p1 + p2) < p1 - p2 := by nlinarith
    exact hlt_abs.trans_le (le_abs_self _)
  · rw [abs_of_nonpos (sub_nonpos.2 hlt), neg_sub] at h1
    have hdiff : p2 - p1 > ε * (η + p + p1) - (ε / 4) * (η + 2 * p) := by linarith
    have hlt_abs : (ε / 4) * (η + p1 + p2) < p2 - p1 := by nlinarith
    exact hlt_abs.trans_le (by rw [abs_sub_comm]; exact le_abs_self _)

/-- Pure algebraic log bound factored out of `card_filter_shell_chaining_le` for fast
elaboration. -/
private lemma chaining_log_bound {d k : ℕ} {η β Mval : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hMpos : 0 < Mval)
    (hlogM : Real.log Mval ≤ 1 + (d : ℝ) + (d : ℝ) * (4 + Real.log (2 / η) + 2 * (k : ℝ))) :
    2 * Real.log (2 * Mval ^ 2 * (2 : ℝ) ^ (k + 1) / β) ≤
      64 * ((k : ℝ) + 1) * (d * Real.log (2 / η) + Real.log (2 / β)) := by
  set A : ℝ := d * Real.log (2 / η) + Real.log (2 / β)
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog_eta : (1 : ℝ) / 2 ≤ Real.log (2 / η) :=
    hlog2_ge.trans (Real.log_le_log two_pos (by rw [le_div_iff₀ hη0]; linarith))
  have hlog_beta : (1 : ℝ) / 2 ≤ Real.log (2 / β) :=
    hlog2_ge.trans (Real.log_le_log two_pos (by rw [le_div_iff₀ hβ0]; linarith))
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA_ge : (1 : ℝ) / 2 ≤ A := by simp only [A]; nlinarith
  have hd_le : (d : ℝ) ≤ 2 * A := by simp only [A]; nlinarith
  have hlog_beta_le : Real.log (2 / β) ≤ A := by simp only [A]; nlinarith
  have hdlog_le : (d : ℝ) * Real.log (2 / η) ≤ A := by simp only [A]; linarith
  have hlog_inv_beta : -Real.log β ≤ Real.log (2 / β) := by
    rw [Real.log_div two_ne_zero hβ0.ne']; linarith
  rw [Real.log_div (by positivity) hβ0.ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul two_ne_zero (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  have hterm1 : (k : ℝ) * (d : ℝ) ≤ 2 * (k : ℝ) * A := by
    calc (k : ℝ) * (d : ℝ) ≤ (k : ℝ) * (2 * A) := mul_le_mul_of_nonneg_left hd_le hk
      _ = 2 * (k : ℝ) * A := by ring
  have hterm2 : (k : ℝ) ≤ 2 * (k : ℝ) * A := by
    calc (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
      _ ≤ (k : ℝ) * (2 * A) := mul_le_mul_of_nonneg_left (by linarith) hk
      _ = 2 * (k : ℝ) * A := by ring
  have hlog2k : ((k : ℝ) + 1) * Real.log 2 ≤ (k : ℝ) + 1 := by nlinarith
  have hsub : Real.log 2 + 2 * Real.log Mval + ((k : ℝ) + 1) * Real.log 2 - Real.log β ≤
      32 * ((k : ℝ) + 1) * A := by
    have hM2 : 2 * Real.log Mval ≤ 2 + 10 * (d : ℝ) + 2 * ((d : ℝ) * Real.log (2 / η)) +
        4 * ((k : ℝ) * (d : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hlogM zero_le_two
      linarith
    linarith [show 32 * ((k : ℝ) + 1) * A = 32 * A + 32 * ((k : ℝ) * A) by ring]
  linarith

/-- Chaining tail bound on a single dyadic shell `V` of realized labelings on a double sample
`x : Fin (m + m) → Z`. -/
private lemma card_filter_shell_chaining_le {Z : Type*} {G : ConceptClass Z Bool} {d m : ℕ}
    (hG : ∀ W : Finset Z, SetShatters G ↑W → W.card ≤ d) (x : Fin (m + m) → Z) (hm : 0 < m)
    {η R β : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 0 < R) (hR_le : R ^ 2 ≤ 4 * m)
    (hR_ge : 2 * m * η ≤ R ^ 2) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {V : Finset (Fin (m + m) → Bool)} (hVG : ∀ v ∈ V, v ∈ restriction G x)
    (hVR : ∀ v ∈ V, ((Finset.univ.filter fun j : Fin (m + m) => v j = true).card : ℝ) ≤ R ^ 2) :
    let a : (Fin (m + m) → Bool) → Fin m → ℝ :=
      fun v i => ((v (Fin.castAdd m i)).toNat : ℝ) - (v (Fin.natAdd m i)).toNat
    (#{σ : Fin m → Bool | ∃ v ∈ V,
        64 * R * Real.sqrt (d * Real.log (2 / η) + Real.log (2 / β)) <
          |∑ i : Fin m, a v i * signVal (σ i)|} : ℝ) ≤ 2 ^ m * β := by
  classical
  intro a
  set A : ℝ := d * Real.log (2 / η) + Real.log (2 / β) with hAdef
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  -- Squared norm and Hamming-distance relations for `a`.
  have ha_sq : ∀ v ∈ V, ∑ i : Fin m, a v i ^ 2 ≤ R ^ 2 := fun v hv => by
    have h1 : ∑ i : Fin m, a v i ^ 2 ≤
        ((Finset.univ.filter fun j : Fin (m + m) => v j = true).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum, Fin.sum_univ_add, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [a]
      cases v (Fin.castAdd m i) <;> cases v (Fin.natAdd m i) <;> norm_num
    exact h1.trans (hVR v hv)
  have ha_dist : ∀ u v : Fin (m + m) → Bool,
      ∑ i : Fin m, (a u i - a v i) ^ 2 ≤ 2 * (hammingDist u v : ℝ) := fun u v => by
    rw [hammingDist, Finset.card_filter, Nat.cast_sum, Fin.sum_univ_add, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [a]
    cases u (Fin.castAdd m i) <;> cases v (Fin.castAdd m i) <;>
      cases u (Fin.natAdd m i) <;> cases v (Fin.natAdd m i) <;> norm_num
  let s : ℕ → ℝ := fun k => (R / (2 : ℝ) ^ k) ^ 2 / (4 * m)
  have hs_pos (k : ℕ) : 0 < s k := by simp only [s]; positivity
  have hs_le_one (k : ℕ) : s k ≤ 1 := by
    simp only [s]
    rw [div_le_one (by positivity), div_pow]
    calc R ^ 2 / ((2 : ℝ) ^ k) ^ 2 ≤ R ^ 2 / 1 := by
          gcongr
          exact one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      _ = R ^ 2 := div_one _
      _ ≤ 4 * m := hR_le
  set K : ℕ := m + 1
  have hK_exact : s K * ((m + m : ℕ) : ℝ) < 1 := by
    simp only [s, Nat.cast_add]
    have h4K : (2 * m : ℝ) < ((2 : ℝ) ^ K) ^ 2 := by
      have hpow : 2 * m < 4 ^ K := by
        have h1 : m < 2 ^ m := Nat.lt_two_pow_self
        have h2 : 4 ^ (m + 1) = 4 * (2 ^ m) ^ 2 := by
          rw [pow_succ, show (4 : ℕ) ^ m = (2 ^ 2) ^ m by norm_num, pow_right_comm]; ring
        have h3 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        nlinarith
      calc (2 * m : ℝ) < ((4 ^ K : ℕ) : ℝ) := by exact_mod_cast hpow
        _ = ((2 : ℝ) ^ K) ^ 2 := by push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsimp : (R / (2 : ℝ) ^ K) ^ 2 / (4 * m) * ((m : ℝ) + m) =
        R ^ 2 / (2 * ((2 : ℝ) ^ K) ^ 2) := by
      field_simp; ring
    rw [hsimp, div_lt_one (by positivity)]
    nlinarith
  have hnet (k : ℕ) : ∃ N : Finset (Fin (m + m) → Bool),
      (∀ u ∈ N, u ∈ restriction G x) ∧
      (N.card : ℝ) ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 / s k) ^ d ∧
      ∀ u ∈ restriction G x, ∃ v ∈ N, (hammingDist v u : ℝ) ≤ s k * ((m + m : ℕ) : ℝ) :=
    exists_covering_haussler hG x (hs_pos k) (hs_le_one k)
  choose N hNG hNcard hNcov using hnet
  have hpick (k : ℕ) (v : Fin (m + m) → Bool) :
      ∃ u : Fin (m + m) → Bool, v ∈ V →
        u ∈ N k ∧ (hammingDist u v : ℝ) ≤ s k * ((m + m : ℕ) : ℝ) := by
    by_cases hv : v ∈ V
    · obtain ⟨u, huN, hud⟩ := hNcov k v (hVG v hv)
      exact ⟨u, fun _ => ⟨huN, hud⟩⟩
    · exact ⟨fun _ => false, fun h => absurd h hv⟩
  choose π hπ using hpick
  have hπK (v : Fin (m + m) → Bool) (hv : v ∈ V) : π K v = v := by
    have hd1 : (hammingDist (π K v) v : ℝ) < 1 := ((hπ K v hv).2).trans_lt hK_exact
    have hd0 : hammingDist (π K v) v = 0 := by
      have : hammingDist (π K v) v < 1 := by exact_mod_cast hd1
      omega
    exact hammingDist_eq_zero.1 hd0
  let b : ℕ → (Fin (m + m) → Bool) → Fin m → ℝ :=
    fun k v => if k = 0 then 0 else a (π k v)
  have hbK (v : Fin (m + m) → Bool) (hv : v ∈ V) : b K v = a v := by
    simp only [b, K, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hπK v hv]
  let Δ : ℕ → (Fin (m + m) → Bool) → Fin m → ℝ :=
    fun k v i => b (k + 1) v i - b k v i
  have htelescope (v : Fin (m + m) → Bool) (hv : v ∈ V) (σ : Fin m → Bool) :
      ∑ i : Fin m, a v i * signVal (σ i) =
        ∑ k ∈ Finset.range K, ∑ i : Fin m, Δ k v i * signVal (σ i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsum : ∑ k ∈ Finset.range K, Δ k v i = b K v i - b 0 v i :=
      Finset.sum_range_sub (fun k => b k v i) K
    rw [← Finset.sum_mul, hsum, hbK v hv]
    simp [b]
  have hΔ_sq (k : ℕ) (v : Fin (m + m) → Bool) (hv : v ∈ V) :
      ∑ i : Fin m, Δ k v i ^ 2 ≤ (2 * R / (2 : ℝ) ^ k) ^ 2 := by
    have happrox (j : ℕ) : ∑ i : Fin m, (a (π j v) i - a v i) ^ 2 ≤ (R / (2 : ℝ) ^ j) ^ 2 := by
      calc ∑ i : Fin m, (a (π j v) i - a v i) ^ 2
          ≤ 2 * (hammingDist (π j v) v : ℝ) := ha_dist (π j v) v
        _ ≤ 2 * (s j * ((m + m : ℕ) : ℝ)) := by gcongr; exact (hπ j v hv).2
        _ = (R / (2 : ℝ) ^ j) ^ 2 := by simp only [s, Nat.cast_add]; field_simp; ring
    rcases k with _ | k
    · simp only [Δ, b, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Pi.zero_apply,
        sub_zero, pow_zero, div_one]
      calc ∑ i : Fin m, a (π 1 v) i ^ 2
          ≤ ∑ i : Fin m, (2 * (a (π 1 v) i - a v i) ^ 2 + 2 * a v i ^ 2) :=
            Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a (π 1 v) i - 2 * a v i)]
        _ = 2 * ∑ i : Fin m, (a (π 1 v) i - a v i) ^ 2 + 2 * ∑ i : Fin m, a v i ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * (R / (2 : ℝ) ^ 1) ^ 2 + 2 * R ^ 2 := by
            gcongr
            · exact happrox 1
            · exact ha_sq v hv
        _ ≤ (2 * R) ^ 2 := by nlinarith [sq_nonneg R]
    · simp only [Δ, b, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      calc ∑ i : Fin m, (a (π (k + 2) v) i - a (π (k + 1) v) i) ^ 2
          ≤ ∑ i : Fin m, (2 * (a (π (k + 2) v) i - a v i) ^ 2 +
              2 * (a (π (k + 1) v) i - a v i) ^ 2) :=
            Finset.sum_le_sum fun i _ => by
              nlinarith [sq_nonneg ((a (π (k + 2) v) i - a v i) + (a (π (k + 1) v) i - a v i))]
        _ = 2 * ∑ i : Fin m, (a (π (k + 2) v) i - a v i) ^ 2 +
              2 * ∑ i : Fin m, (a (π (k + 1) v) i - a v i) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * (R / (2 : ℝ) ^ (k + 2)) ^ 2 + 2 * (R / (2 : ℝ) ^ (k + 1)) ^ 2 := by
            gcongr
            · exact happrox (k + 2)
            · exact happrox (k + 1)
        _ ≤ (2 * R / (2 : ℝ) ^ (k + 1)) ^ 2 := by
            rw [pow_succ (2 : ℝ) (k + 1)]
            have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
            have h1 : (R / ((2 : ℝ) ^ (k + 1) * 2)) ^ 2 = (R / (2 : ℝ) ^ (k + 1)) ^ 2 / 4 := by
              field_simp; ring
            have h2 : (2 * R / (2 : ℝ) ^ (k + 1)) ^ 2 = 4 * (R / (2 : ℝ) ^ (k + 1)) ^ 2 := by
              field_simp; ring
            rw [h1, h2]
            nlinarith [sq_nonneg (R / (2 : ℝ) ^ (k + 1))]
  let M : ℕ → ℝ := fun k => Real.exp 1 * (d + 1) * (2 * Real.exp 1 / s k) ^ d
  have hM_ge_one (k : ℕ) : 1 ≤ M k := by
    simp only [M]
    have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 : (1 : ℝ) ≤ d + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have h3 : 1 ≤ (2 * Real.exp 1 / s k) ^ d :=
      one_le_pow₀ (by rw [le_div_iff₀ (hs_pos k)]; linarith [hs_le_one k])
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 / s k) ^ d := by gcongr
  have hs_antitone (k : ℕ) : s (k + 1) ≤ s k := by
    simp only [s]
    gcongr
    · norm_num
    · exact Nat.le_succ k
  have hM_mono (k : ℕ) : M k ≤ M (k + 1) := by
    simp only [M]
    gcongr
    exact hs_antitone k
  let L : ℕ → Finset (Fin m → ℝ) := fun k => V.image (Δ k)
  have hL_card (k : ℕ) : ((L k).card : ℝ) ≤ M (k + 1) ^ 2 := by
    rcases k with _ | k
    · have hsub : L 0 ⊆ (N 1).image a := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
        refine Finset.mem_image.2 ⟨π 1 v, (hπ 1 v hv).1, ?_⟩
        ext i; simp [Δ, b]
      calc ((L 0).card : ℝ) ≤ ((N 1).image a).card := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ (N 1).card := by exact_mod_cast Finset.card_image_le
        _ ≤ M 1 := hNcard 1
        _ ≤ M 1 ^ 2 := by nlinarith [hM_ge_one 1]
    · have hsub : L (k + 1) ⊆ ((N (k + 2) ×ˢ N (k + 1)).image
          fun uv i => a uv.1 i - a uv.2 i) := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
        refine Finset.mem_image.2 ⟨(π (k + 2) v, π (k + 1) v),
          Finset.mem_product.2 ⟨(hπ (k + 2) v hv).1, (hπ (k + 1) v hv).1⟩, ?_⟩
        ext i; simp [Δ, b]
      calc ((L (k + 1)).card : ℝ)
          ≤ (((N (k + 2) ×ˢ N (k + 1)).image fun uv i => a uv.1 i - a uv.2 i).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ ((N (k + 2) ×ˢ N (k + 1)).card : ℝ) := by exact_mod_cast Finset.card_image_le
        _ = (N (k + 2)).card * (N (k + 1)).card := by rw [Finset.card_product, Nat.cast_mul]
        _ ≤ M (k + 2) * M (k + 1) := by
            gcongr
            · exact hNcard (k + 2)
            · exact hNcard (k + 1)
        _ ≤ M (k + 2) * M (k + 2) := by gcongr; exact hM_mono (k + 1)
        _ = M (k + 2) ^ 2 := (sq _).symm
  let t : ℕ → ℝ := fun k =>
    (2 * R / (2 : ℝ) ^ k) * Real.sqrt (2 * Real.log (2 * M (k + 1) ^ 2 * 2 ^ (k + 1) / β))
  have harg_ge (k : ℕ) : 2 ≤ 2 * M (k + 1) ^ 2 * (2 : ℝ) ^ (k + 1) / β := by
    rw [le_div_iff₀ hβ0]
    have h1 : 1 ≤ M (k + 1) ^ 2 := one_le_pow₀ (hM_ge_one (k + 1))
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos k)
    nlinarith
  have ht_pos (k : ℕ) : 0 < t k := by
    simp only [t]
    have hlog : 0 < Real.log (2 * M (k + 1) ^ 2 * (2 : ℝ) ^ (k + 1) / β) :=
      Real.log_pos (by linarith [harg_ge k])
    positivity
  have hlog_bound (k : ℕ) :
      2 * Real.log (2 * M (k + 1) ^ 2 * (2 : ℝ) ^ (k + 1) / β) ≤
        64 * ((k : ℝ) + 1) * A := by
    have hinv_s : 2 * Real.exp 1 / s (k + 1) ≤ (32 * (2 / η)) * (4 : ℝ) ^ k := by
      simp only [s]
      have hpow : ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * (4 : ℝ) ^ k := by
        rw [pow_succ (2 : ℝ) k, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num; ring
      have he_lt : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      calc 2 * Real.exp 1 / ((R / (2 : ℝ) ^ (k + 1)) ^ 2 / (4 * m))
          = 8 * Real.exp 1 * m * ((2 : ℝ) ^ (k + 1)) ^ 2 / R ^ 2 := by field_simp; ring
        _ = 32 * Real.exp 1 * m * (4 : ℝ) ^ k / R ^ 2 := by rw [hpow]; ring
        _ ≤ 32 * Real.exp 1 * m * (4 : ℝ) ^ k / (2 * m * η) := by gcongr
        _ = 16 * Real.exp 1 / η * (4 : ℝ) ^ k := by field_simp; ring
        _ ≤ 32 * (2 / η) * (4 : ℝ) ^ k := by
            have : 16 * Real.exp 1 / η ≤ 32 * (2 / η) := by
              rw [show 32 * (2 / η) = 64 / η by ring]
              exact div_le_div_of_nonneg_right (by linarith) hη0.le
            gcongr
    have hlogM : Real.log (M (k + 1)) ≤
        1 + (d : ℝ) + (d : ℝ) * (4 + Real.log (2 / η) + 2 * (k : ℝ)) := by
      have hlog_d1 : Real.log ((d : ℝ) + 1) ≤ d :=
        (Real.log_le_iff_le_exp (by positivity)).2 (by linarith [Real.add_one_le_exp (d : ℝ)])
      have hlog32 : Real.log 32 ≤ 4 := by
        rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
        push_cast; linarith [Real.log_two_lt_d9]
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast; linarith [Real.log_two_lt_d9]
      have hlog_inv : Real.log (2 * Real.exp 1 / s (k + 1)) ≤
          4 + Real.log (2 / η) + 2 * (k : ℝ) := by
        calc Real.log (2 * Real.exp 1 / s (k + 1))
            ≤ Real.log ((32 * (2 / η)) * (4 : ℝ) ^ k) :=
              Real.log_le_log (by positivity) hinv_s
          _ = Real.log 32 + Real.log (2 / η) + (k : ℝ) * Real.log 4 := by
              rw [Real.log_mul (by positivity) (by positivity),
                Real.log_mul (by positivity) (by positivity), Real.log_pow]
          _ ≤ 4 + Real.log (2 / η) + 2 * (k : ℝ) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) k]
      simp only [M]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow]
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    exact chaining_log_bound hη0 hη1 hβ0 hβ1 (by linarith [hM_ge_one (k + 1)]) hlogM
  have hsum_t : ∑ k ∈ Finset.range K, t k ≤ 64 * R * Real.sqrt A := by
    calc ∑ k ∈ Finset.range K, t k
        ≤ ∑ k ∈ Finset.range K, (2 * R / (2 : ℝ) ^ k) * (8 * ((k : ℝ) + 1) * Real.sqrt A) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc Real.sqrt (2 * Real.log (2 * M (k + 1) ^ 2 * (2 : ℝ) ^ (k + 1) / β))
              ≤ Real.sqrt (64 * ((k : ℝ) + 1) * A) := Real.sqrt_le_sqrt (hlog_bound k)
            _ = 8 * Real.sqrt ((k : ℝ) + 1) * Real.sqrt A := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
                  show Real.sqrt 64 = 8 by
                    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            _ ≤ 8 * ((k : ℝ) + 1) * Real.sqrt A := by
                gcongr
                have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
                exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
      _ = 16 * R * Real.sqrt A * ∑ k ∈ Finset.range K, ((k : ℝ) + 1) / (2 : ℝ) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 16 * R * Real.sqrt A * 4 := by
          gcongr
          exact sum_range_succ_div_two_pow_le K
      _ = 64 * R * Real.sqrt A := by ring
  have hcover : (Finset.univ.filter fun σ : Fin m → Bool =>
        ∃ v ∈ V, 64 * R * Real.sqrt A < |∑ i : Fin m, a v i * signVal (σ i)|) ⊆
      (Finset.range K).biUnion fun k =>
        (L k).biUnion fun w =>
          Finset.univ.filter fun σ : Fin m → Bool =>
            t k ≤ |∑ i : Fin m, w i * signVal (σ i)| := by
    intro σ hσ
    obtain ⟨v, hv, hbig⟩ := (Finset.mem_filter.1 hσ).2
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, not_exists, not_and, not_le] at hnot
    have hle : |∑ i : Fin m, a v i * signVal (σ i)| ≤ ∑ k ∈ Finset.range K, t k := by
      rw [htelescope v hv σ]
      calc |∑ k ∈ Finset.range K, ∑ i : Fin m, Δ k v i * signVal (σ i)|
          ≤ ∑ k ∈ Finset.range K, |∑ i : Fin m, Δ k v i * signVal (σ i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range K, t k :=
            Finset.sum_le_sum fun k hk =>
              (hnot k (Finset.mem_range.1 hk) (Δ k v) (Finset.mem_image_of_mem _ hv)).le
    linarith [hle.trans hsum_t]
  have hlink_tail (k : ℕ) (w : Fin m → ℝ) (hw : w ∈ L k) :
      (#{σ : Fin m → Bool | t k ≤ |∑ i : Fin m, w i * signVal (σ i)|} : ℝ) ≤
        2 ^ m * (β / (M (k + 1) ^ 2 * (2 : ℝ) ^ (k + 1))) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    have hbase := card_filter_le_abs_sum_mul_signVal_le_of_sq_le (Δ k v)
      (S := (2 * R / (2 : ℝ) ^ k) ^ 2) (hΔ_sq k v hv) (ht_pos k)
    refine hbase.trans_eq ?_
    have hlog_nn : 0 ≤ Real.log (2 * M (k + 1) ^ 2 * (2 : ℝ) ^ (k + 1) / β) :=
      Real.log_nonneg (by linarith [harg_ge k])
    have hexp_arg : -(t k ^ 2 / (2 * (2 * R / (2 : ℝ) ^ k) ^ 2)) =
        -Real.log (2 * M (k + 1) ^ 2 * (2 : ℝ) ^ (k + 1) / β) := by
      simp only [t, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log _)]
      have hpos : (0 : ℝ) < (2 * R / (2 : ℝ) ^ k) ^ 2 := by positivity
      field_simp
    rw [hexp_arg, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  calc (#{σ : Fin m → Bool | ∃ v ∈ V,
          64 * R * Real.sqrt A < |∑ i : Fin m, a v i * signVal (σ i)|} : ℝ)
      ≤ ∑ k ∈ Finset.range K, ∑ w ∈ L k,
          (#{σ : Fin m → Bool | t k ≤ |∑ i : Fin m, w i * signVal (σ i)|} : ℝ) := by
        have h1 := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
        have h2 : ∑ k ∈ Finset.range K,
            ((L k).biUnion fun w => Finset.univ.filter fun σ : Fin m → Bool =>
              t k ≤ |∑ i : Fin m, w i * signVal (σ i)|).card ≤
            ∑ k ∈ Finset.range K, ∑ w ∈ L k,
              (Finset.univ.filter fun σ : Fin m → Bool =>
                t k ≤ |∑ i : Fin m, w i * signVal (σ i)|).card :=
          Finset.sum_le_sum fun k _ => Finset.card_biUnion_le
        exact_mod_cast h1.trans h2
    _ ≤ ∑ k ∈ Finset.range K, ∑ _w ∈ L k,
          2 ^ m * (β / (M (k + 1) ^ 2 * (2 : ℝ) ^ (k + 1))) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun w hw => hlink_tail k w hw
    _ = ∑ k ∈ Finset.range K,
          ((L k).card : ℝ) * (2 ^ m * (β / (M (k + 1) ^ 2 * (2 : ℝ) ^ (k + 1)))) := by
        refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range K,
          M (k + 1) ^ 2 * (2 ^ m * (β / (M (k + 1) ^ 2 * (2 : ℝ) ^ (k + 1)))) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hL_card k) (by positivity)
    _ = (2 ^ m * β / 2) * ∑ k ∈ Finset.range K, (1 : ℝ) / (2 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hMne : M (k + 1) ≠ 0 := by linarith [hM_ge_one (k + 1)]
        have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
        rw [pow_succ (2 : ℝ) k]
        field_simp [hMne, h2ne]
    _ ≤ (2 ^ m * β / 2) * 2 := by
        gcongr
        exact sum_range_inv_two_pow_le K
    _ = 2 ^ m * β := by ring

/-- Explicit universal sample-complexity threshold for Theorem 2.1:
`(786432 / (η * ε²)) * (d * log (2 / η) + log (2 / δ))`. -/
noncomputable def llsSampleSize (d : ℕ) (η ε δ : ℝ) : ℝ :=
  786432 / (η * ε ^ 2) * (d * Real.log (2 / η) + Real.log (2 / δ))

/-- Equation lemma for `llsSampleSize`. -/
lemma llsSampleSize_eq (d : ℕ) (η ε δ : ℝ) :
    llsSampleSize d η ε δ =
      786432 / (η * ε ^ 2) * (d * Real.log (2 / η) + Real.log (2 / δ)) := by
  unfold llsSampleSize; rfl

/-- Positivity of `llsSampleSize` for `η, ε, δ ∈ (0, 1)`. -/
lemma llsSampleSize_pos (d : ℕ) {η ε δ : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < llsSampleSize d η ε δ := by
  rw [llsSampleSize_eq]
  have hlog_eta : 0 < Real.log (2 / η) := Real.log_pos (by rw [one_lt_div hη0]; linarith)
  have hlog_delta : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hd_nn : 0 ≤ (d : ℝ) * Real.log (2 / η) := mul_nonneg (Nat.cast_nonneg d) hlog_eta.le
  exact mul_pos (by positivity) (by linarith)

/-- Shell threshold comparison factored out for clean elaboration. -/
private lemma shell_threshold_le {d m j : ℕ} {η ε δ : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hm : 0 < m)
    (hm_eta_eps : 786432 * (d * Real.log (2 / η) + Real.log (2 / δ)) ≤ m * (η * ε ^ 2)) :
    64 * Real.sqrt ((2 : ℝ) ^ (j + 1) * m * η) *
      Real.sqrt (d * Real.log (2 / η) + Real.log (2 / (δ / (8 * (2 : ℝ) ^ j)))) ≤
    (ε / 4) * ((2 : ℝ) ^ j * m * η) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog2_le_delta : Real.log 2 ≤ Real.log (2 / δ) :=
    Real.log_le_log two_pos (by rw [le_div_iff₀ hδ0]; linarith)
  have hlog_eta : (1 : ℝ) / 2 ≤ Real.log (2 / η) :=
    hlog2_ge.trans (Real.log_le_log two_pos (by rw [le_div_iff₀ hη0]; linarith))
  have hlog_delta : (1 : ℝ) / 2 ≤ Real.log (2 / δ) := hlog2_ge.trans hlog2_le_delta
  have hpow_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hlog_beta : Real.log (2 / (δ / (8 * (2 : ℝ) ^ j))) ≤ 4 * Real.log (2 / δ) + j := by
    have hrew : 2 / (δ / (8 * (2 : ℝ) ^ j)) = (2 / δ) * (2 ^ 3 * (2 : ℝ) ^ j) := by
      field_simp; ring
    rw [hrew, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have h1_nn : 0 ≤ d * Real.log (2 / η) + Real.log (2 / (δ / (8 * (2 : ℝ) ^ j))) := by
    have harg : 1 ≤ 2 / (δ / (8 * (2 : ℝ) ^ j)) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      calc δ / (8 * (2 : ℝ) ^ j) ≤ 1 / 8 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        _ ≤ 2 := by norm_num
    have := Real.log_nonneg harg
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have hsq :
      (64 * Real.sqrt ((2 : ℝ) ^ (j + 1) * m * η) *
        Real.sqrt (d * Real.log (2 / η) + Real.log (2 / (δ / (8 * (2 : ℝ) ^ j))))) ^ 2 ≤
      ((ε / 4) * ((2 : ℝ) ^ j * m * η)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h1_nn]
    have h2j_j : (j : ℝ) ≤ (2 : ℝ) ^ j * (2 * Real.log (2 / δ)) := by
      have hnat : (j : ℝ) ≤ (2 : ℝ) ^ j := natCast_le_two_pow j
      nlinarith
    have hA : (d : ℝ) * Real.log (2 / η) + (4 * Real.log (2 / δ) + j) ≤
        (2 : ℝ) ^ j * (6 * ((d : ℝ) * Real.log (2 / η) + Real.log (2 / δ))) := by
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hterm1 : (d : ℝ) * Real.log (2 / η) + 4 * Real.log (2 / δ) ≤
          (2 : ℝ) ^ j * ((d : ℝ) * Real.log (2 / η) + 4 * Real.log (2 / δ)) :=
        le_mul_of_one_le_left (by nlinarith) hpow_ge_one
      have hterm2 : (2 : ℝ) ^ j * ((d : ℝ) * Real.log (2 / η) + 4 * Real.log (2 / δ)) +
          (2 : ℝ) ^ j * (2 * Real.log (2 / δ)) ≤
          (2 : ℝ) ^ j * (6 * ((d : ℝ) * Real.log (2 / η) + Real.log (2 / δ))) := by
        have hinner : (d : ℝ) * Real.log (2 / η) + 4 * Real.log (2 / δ) + 2 * Real.log (2 / δ) ≤
            6 * ((d : ℝ) * Real.log (2 / η) + Real.log (2 / δ)) := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)
        linarith
      linarith
    have hkey : 131072 * ((d : ℝ) * Real.log (2 / η) +
        Real.log (2 / (δ / (8 * (2 : ℝ) ^ j)))) ≤ (2 : ℝ) ^ j * (m * (η * ε ^ 2)) := by
      calc 131072 * ((d : ℝ) * Real.log (2 / η) + Real.log (2 / (δ / (8 * (2 : ℝ) ^ j))))
          ≤ 131072 * ((d : ℝ) * Real.log (2 / η) + (4 * Real.log (2 / δ) + j)) := by gcongr
        _ ≤ 131072 * ((2 : ℝ) ^ j * (6 * ((d : ℝ) * Real.log (2 / η) + Real.log (2 / δ)))) := by
            gcongr
        _ = (2 : ℝ) ^ j * (786432 * ((d : ℝ) * Real.log (2 / η) + Real.log (2 / δ))) := by ring
        _ ≤ (2 : ℝ) ^ j * (m * (η * ε ^ 2)) := by gcongr
    have hmul := mul_le_mul_of_nonneg_left hkey
      (show (0 : ℝ) ≤ (1 / 16) * ((2 : ℝ) ^ j * m * η) by positivity)
    have hlhs : 64 ^ 2 * ((2 : ℝ) ^ (j + 1) * m * η) *
        (d * Real.log (2 / η) + Real.log (2 / (δ / (8 * (2 : ℝ) ^ j)))) =
        (1 / 16) * ((2 : ℝ) ^ j * m * η) *
          (131072 * (d * Real.log (2 / η) + Real.log (2 / (δ / (8 * (2 : ℝ) ^ j))))) := by
      rw [pow_succ (2 : ℝ) j]; ring
    have hrhs : ((ε / 4) * ((2 : ℝ) ^ j * m * η)) ^ 2 =
        (1 / 16) * ((2 : ℝ) ^ j * m * η) * ((2 : ℝ) ^ j * (m * (η * ε ^ 2))) := by ring
    rw [hlhs, hrhs]
    exact hmul
  exact le_of_sq_le_sq hsq (by positivity)

/-- Swap-counting bound for `doubleSampleDEtaEvent`: at most a `δ / 4` fraction of the `2 ^ m`
swaps land in `doubleSampleDEtaEvent`. -/
private lemma ncard_swapSamples_mem_doubleSampleDEtaEvent_le {Z : Type*}
    {G : ConceptClass Z Bool} {d m : ℕ}
    (hG : ∀ W : Finset Z, SetShatters G ↑W → W.card ≤ d)
    {η ε δ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hε0 : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hm : llsSampleSize d η ε δ ≤ m)
    (z : (Fin m → Z) × (Fin m → Z)) :
    ({σ : Fin m → Bool | swapSamples σ z ∈ doubleSampleDEtaEvent G m η ε}.ncard : ℝ) ≤
      2 ^ m * (δ / 4) := by
  classical
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_eta : Real.log 2 ≤ Real.log (2 / η) :=
    Real.log_le_log two_pos (by rw [le_div_iff₀ hη0]; linarith)
  have hlog_delta : Real.log 2 ≤ Real.log (2 / δ) :=
    Real.log_le_log two_pos (by rw [le_div_iff₀ hδ0]; linarith)
  have hm_eta_eps : 786432 * (d * Real.log (2 / η) + Real.log (2 / δ)) ≤ m * (η * ε ^ 2) := by
    unfold llsSampleSize at hm
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hm
    linarith
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm_pos
  set x : Fin (m + m) → Z := Fin.append z.1 z.2
  set allV : Finset (Fin (m + m) → Bool) := (Set.toFinite (restriction G x)).toFinset
  let a : (Fin (m + m) → Bool) → Fin m → ℝ :=
    fun v i => ((v (Fin.castAdd m i)).toNat : ℝ) - (v (Fin.natAdd m i)).toNat
  let Kcount : (Fin (m + m) → Bool) → ℕ :=
    fun v => (Finset.univ.filter fun j : Fin (m + m) => v j = true).card
  have hsum_swap (f : Z → Bool) (σ : Fin m → Bool) :
      m * (empiricalMean f (swapSamples σ z).1 + empiricalMean f (swapSamples σ z).2) =
        (Kcount (fun j => f (x j)) : ℝ) := by
    simp only [empiricalMean_eq, Kcount]
    rw [mul_add, mul_div_cancel₀ _ hmR.ne', mul_div_cancel₀ _ hmR.ne',
      Finset.card_filter, Finset.card_filter, Finset.card_filter,
      Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, Fin.sum_univ_add, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [x, Fin.append_left, Fin.append_right, fst_swapSamples_apply, snd_swapSamples_apply]
    cases σ i
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte, add_comm]
  have hdiff_swap (f : Z → Bool) (σ : Fin m → Bool) :
      m * (empiricalMean f (swapSamples σ z).1 - empiricalMean f (swapSamples σ z).2) =
        ∑ i : Fin m, a (fun j => f (x j)) i * signVal (σ i) := by
    simp only [empiricalMean_eq, a]
    rw [mul_sub, mul_div_cancel₀ _ hmR.ne', mul_div_cancel₀ _ hmR.ne',
      Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [x, Fin.append_left, Fin.append_right, fst_swapSamples_apply, snd_swapSamples_apply]
    cases σ i
    · simp only [Bool.false_eq_true, ↓reduceIte, signVal]
      cases f (z.1 i) <;> cases f (z.2 i) <;> simp
    · simp only [↓reduceIte, signVal]
      cases f (z.1 i) <;> cases f (z.2 i) <;> simp
  set L : ℕ := ⌈2 / η⌉₊ + 1
  have h2L : 2 ≤ (2 : ℝ) ^ L * η := by
    have h1 : 2 / η ≤ (L : ℝ) := by
      have := Nat.le_ceil (2 / η)
      push_cast [L]; linarith
    have h2 : (L : ℝ) ≤ (2 : ℝ) ^ L := natCast_le_two_pow L
    rw [div_le_iff₀ hη0] at h1
    nlinarith
  let shell : ℕ → Finset (Fin (m + m) → Bool) := fun j =>
    if j = 0 then allV.filter fun v => (Kcount v : ℝ) ≤ 2 * m * η
    else allV.filter fun v =>
      (2 : ℝ) ^ j * m * η < (Kcount v : ℝ) ∧ (Kcount v : ℝ) ≤ (2 : ℝ) ^ (j + 1) * m * η
  have hmem_shell : ∀ v ∈ allV, ∃ j < L, v ∈ shell j ∧
      (2 : ℝ) ^ j * m * η ≤ m * η + (Kcount v : ℝ) := by
    intro v hv
    by_cases h0 : (Kcount v : ℝ) ≤ 2 * m * η
    · refine ⟨0, Nat.succ_pos _, ?_, ?_⟩
      · simp [shell, hv, h0]
      · simp only [pow_zero, one_mul]
        linarith [Nat.cast_nonneg (α := ℝ) (Kcount v)]
    · push Not at h0
      have hKv_le : (Kcount v : ℝ) ≤ 2 * m := by
        have hle : Kcount v ≤ m + m := (Finset.card_filter_le _ _).trans_eq (by simp)
        have hleR : (Kcount v : ℝ) ≤ ((m + m : ℕ) : ℝ) := by exact_mod_cast hle
        push_cast at hleR; linarith
      have hex : ∃ j, (Kcount v : ℝ) ≤ (2 : ℝ) ^ (j + 1) * m * η := by
        refine ⟨L, ?_⟩
        have h2L1 : (2 : ℝ) ≤ (2 : ℝ) ^ (L + 1) * η := by
          rw [pow_succ (2 : ℝ) L]; nlinarith
        have := mul_le_mul_of_nonneg_right h2L1 hmR.le
        linarith
      let j := Nat.find hex
      have hj_le : (Kcount v : ℝ) ≤ (2 : ℝ) ^ (j + 1) * m * η := Nat.find_spec hex
      have hj_ne0 : j ≠ 0 := by
        intro hj0
        rw [hj0, zero_add, pow_one] at hj_le
        linarith
      have hj_gt : (2 : ℝ) ^ j * m * η < (Kcount v : ℝ) := by
        have hpred : j - 1 < j := Nat.sub_lt (Nat.pos_of_ne_zero hj_ne0) Nat.one_pos
        have hnot := Nat.find_min hex hpred
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj_ne0)] at hnot
        exact lt_of_not_ge hnot
      have hj_lt_L : j < L := by
        by_contra hge
        push Not at hge
        have hpow : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hge
        have h2j : (2 : ℝ) ≤ (2 : ℝ) ^ j * η := h2L.trans (mul_le_mul_of_nonneg_right hpow hη0.le)
        have h2jm : 2 * (m : ℝ) ≤ (2 : ℝ) ^ j * m * η := by
          have := mul_le_mul_of_nonneg_right h2j hmR.le
          linarith
        linarith
      refine ⟨j, hj_lt_L, ?_, by linarith [mul_nonneg hmR.le hη0.le]⟩
      simp [shell, hj_ne0, hv, hj_gt, hj_le]
  have hcover : (Finset.univ.filter fun σ : Fin m → Bool =>
        swapSamples σ z ∈ doubleSampleDEtaEvent G m η ε) ⊆
      (Finset.range L).biUnion fun j =>
        Finset.univ.filter fun σ : Fin m → Bool =>
          ∃ v ∈ shell j,
            64 * Real.sqrt ((2 : ℝ) ^ (j + 1) * m * η) *
              Real.sqrt (d * Real.log (2 / η) + Real.log (2 / (δ / (8 * (2 : ℝ) ^ j)))) <
            |∑ i : Fin m, a v i * signVal (σ i)| := by
    intro σ hσ
    obtain ⟨f, hf, hgap⟩ := (Finset.mem_filter.1 hσ).2
    set v : Fin (m + m) → Bool := fun j => f (x j)
    have hv : v ∈ allV := (Set.Finite.mem_toFinset _).2 (mem_restriction.2 ⟨f, hf, fun _ => rfl⟩)
    obtain ⟨j, hjL, hvs, hlb⟩ := hmem_shell v hv
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hjL,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, v, hvs, ?_⟩⟩
    have hmul := mul_lt_mul_of_pos_left hgap hmR
    have hmul_rhs : m * |empiricalMean f (swapSamples σ z).1 -
        empiricalMean f (swapSamples σ z).2| = |∑ i : Fin m, a v i * signVal (σ i)| := by
      rw [← abs_of_pos hmR, ← abs_mul, hdiff_swap f σ]
    rw [hmul_rhs] at hmul
    have hrhs : m * ((ε / 4) * (η + empiricalMean f (swapSamples σ z).1 +
        empiricalMean f (swapSamples σ z).2)) =
        (ε / 4) * (m * η + (Kcount v : ℝ)) := by
      have hs := hsum_swap f σ
      have hm_sum : (m : ℝ) * (η + empiricalMean f (swapSamples σ z).1 +
          empiricalMean f (swapSamples σ z).2) = m * η + (Kcount v : ℝ) := by
        linarith [show (m : ℝ) * (η + empiricalMean f (swapSamples σ z).1 +
            empiricalMean f (swapSamples σ z).2) =
          m * η + m * (empiricalMean f (swapSamples σ z).1 +
            empiricalMean f (swapSamples σ z).2) by ring]
      rw [mul_left_comm, hm_sum]
    rw [hrhs] at hmul
    have h1 : (ε / 4) * ((2 : ℝ) ^ j * m * η) ≤ (ε / 4) * (m * η + (Kcount v : ℝ)) :=
      mul_le_mul_of_nonneg_left hlb (by positivity)
    exact (shell_threshold_le hη0 hη1 hε0 hδ0 hδ1 hm_pos hm_eta_eps).trans_lt (h1.trans_lt hmul)
  have hshell_bound (j : ℕ) :
      (#{σ : Fin m → Bool | ∃ v ∈ shell j,
          64 * Real.sqrt ((2 : ℝ) ^ (j + 1) * m * η) *
            Real.sqrt (d * Real.log (2 / η) + Real.log (2 / (δ / (8 * (2 : ℝ) ^ j)))) <
          |∑ i : Fin m, a v i * signVal (σ i)|} : ℝ) ≤
        2 ^ m * (δ / (8 * (2 : ℝ) ^ j)) := by
    rcases (shell j).eq_empty_or_nonempty with hemp | ⟨v₀, hv₀⟩
    · simp only [hemp, Finset.notMem_empty, false_and, exists_false, Finset.filter_false,
        Finset.card_empty, Nat.cast_zero]
      positivity
    · have hR_le : (Real.sqrt ((2 : ℝ) ^ (j + 1) * m * η)) ^ 2 ≤ 4 * m := by
        rw [Real.sq_sqrt (by positivity)]
        by_cases hj0 : j = 0
        · subst hj0; simp only [zero_add, pow_one]; nlinarith
        · have hv₀_in : v₀ ∈ allV.filter fun v =>
              (2 : ℝ) ^ j * m * η < (Kcount v : ℝ) ∧
              (Kcount v : ℝ) ≤ (2 : ℝ) ^ (j + 1) * m * η := by
            simpa [shell, hj0] using hv₀
          have hv₀_gt : (2 : ℝ) ^ j * m * η < (Kcount v₀ : ℝ) := (Finset.mem_filter.1 hv₀_in).2.1
          have hKv_le : (Kcount v₀ : ℝ) ≤ 2 * m := by
            have hle : Kcount v₀ ≤ m + m := (Finset.card_filter_le _ _).trans_eq (by simp)
            have hleR : (Kcount v₀ : ℝ) ≤ ((m + m : ℕ) : ℝ) := by exact_mod_cast hle
            push_cast at hleR; linarith
          rw [pow_succ (2 : ℝ) j]
          nlinarith
      have hR_ge : 2 * m * η ≤ (Real.sqrt ((2 : ℝ) ^ (j + 1) * m * η)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
          calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos j)
        have := mul_le_mul_of_nonneg_right hpow (show (0 : ℝ) ≤ m * η by positivity)
        linarith
      have hβ1 : δ / (8 * (2 : ℝ) ^ j) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have hVG : ∀ v ∈ shell j, v ∈ restriction G x := fun v hv => by
        have hvall : v ∈ allV := by
          by_cases hj0 : j = 0
          · subst hj0
            simp only [shell, ↓reduceIte, Finset.mem_filter] at hv
            exact hv.1
          · simp only [shell, hj0, ↓reduceIte, Finset.mem_filter] at hv
            exact hv.1
        exact (Set.Finite.mem_toFinset _).1 hvall
      have hVR : ∀ v ∈ shell j,
          (Kcount v : ℝ) ≤ (Real.sqrt ((2 : ℝ) ^ (j + 1) * m * η)) ^ 2 := fun v hv => by
        rw [Real.sq_sqrt (by positivity)]
        by_cases hj0 : j = 0
        · subst hj0
          simp only [shell, ↓reduceIte, Finset.mem_filter] at hv
          simpa using hv.2
        · simp only [shell, hj0, ↓reduceIte, Finset.mem_filter] at hv
          exact hv.2.2
      exact card_filter_shell_chaining_le hG x hm_pos hη0 hη1.le (by positivity) hR_le hR_ge
        (by positivity) hβ1 hVG hVR
  have hncard_eq :
      ({σ : Fin m → Bool | swapSamples σ z ∈ doubleSampleDEtaEvent G m η ε}.ncard : ℝ) =
      (#{σ : Fin m → Bool | swapSamples σ z ∈ doubleSampleDEtaEvent G m η ε} : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 2
    ext σ; simp
  rw [hncard_eq]
  calc (#{σ : Fin m → Bool | swapSamples σ z ∈ doubleSampleDEtaEvent G m η ε} : ℝ)
      ≤ ∑ j ∈ Finset.range L,
          (#{σ : Fin m → Bool | ∃ v ∈ shell j,
              64 * Real.sqrt ((2 : ℝ) ^ (j + 1) * m * η) *
                Real.sqrt (d * Real.log (2 / η) + Real.log (2 / (δ / (8 * (2 : ℝ) ^ j)))) <
              |∑ i : Fin m, a v i * signVal (σ i)|} : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range L, 2 ^ m * (δ / (8 * (2 : ℝ) ^ j)) :=
        Finset.sum_le_sum fun j _ => hshell_bound j
    _ = (2 ^ m * δ / 8) * ∑ j ∈ Finset.range L, (1 : ℝ) / (2 : ℝ) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ (2 ^ m * δ / 8) * 2 := by
        gcongr
        exact sum_range_inv_two_pow_le L
    _ = 2 ^ m * (δ / 4) := by ring

/-! ### Theorem 2.1: General Measurable-Space and Countable-Domain Versions -/

/-- **General measurable-space Li–Long–Srinivasan `(η, ε)`-relative approximation**:
for any probability measure `μ` on a measurable space `Z` and measurable concept class `G` whose
shattered finite sets have cardinality at most `d` and whose double-sample event is measurable,
`m ≥ llsSampleSize d η ε δ` i.i.d. samples satisfy `d_η(μ_f(S), μ(f)) ≤ ε` for all `f ∈ G` with
failure probability at most `δ`. -/
theorem etaEpsilonApprox_of_measurable {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {G : ConceptClass Z Bool} {d m : ℕ}
    (hG : ∀ W : Finset Z, SetShatters G ↑W → W.card ≤ d)
    (hmeas : ∀ f ∈ G, Measurable f)
    {η ε δ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hm : llsSampleSize d η ε δ ≤ m)
    (hJ : MeasurableSet (doubleSampleDEtaEvent G m η ε)) :
    Measure.pi (fun _ : Fin m => μ)
        {S | ∃ f ∈ G, ε < dEta η (empiricalMean f S) (μ {z | f z = true}).toReal} ≤
      ENNReal.ofReal δ := by
  classical
  set ν := Measure.pi (fun _ : Fin m => μ)
  set B := {S : Fin m → Z | ∃ f ∈ G, ε < dEta η (empiricalMean f S) (μ {z | f z = true}).toReal}
  set J := doubleSampleDEtaEvent G m η ε
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_eta : Real.log 2 ≤ Real.log (2 / η) :=
    Real.log_le_log two_pos (by rw [le_div_iff₀ hη0]; linarith)
  have hlog_delta : Real.log 2 ≤ Real.log (2 / δ) :=
    Real.log_le_log two_pos (by rw [le_div_iff₀ hδ0]; linarith)
  have hm_eta_eps : 786432 * (d * Real.log (2 / η) + Real.log (2 / δ)) ≤ m * (η * ε ^ 2) := by
    unfold llsSampleSize at hm
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hm
    linarith
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have hm_ge4 : 4 ≤ m * (η * ε ^ 2) := by
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have hfib : ∀ S ∈ B, (1 / 2 : ℝ≥0∞) ≤ ν (Prod.mk S ⁻¹' J) := by
    rintro S ⟨f, hf, hfS⟩
    set p := (μ {z | f z = true}).toReal
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    have hp1 : 0 ≤ empiricalMean f S := empiricalMean_nonneg f S
    have hfS' : ε * (η + p + empiricalMean f S) < |empiricalMean f S - p| := by
      have hpos : 0 < η + empiricalMean f S + p := by linarith
      rw [dEta_eq, lt_div_iff₀ hpos] at hfS
      linarith
    set t := (ε / 4) * (η + 2 * p)
    have ht : 0 < t := by positivity
    set A := {T : Fin m → Z | t < |empiricalMean f T - p|}
    have hA_meas : MeasurableSet A := by
      have hmeas_emp : Measurable fun T : Fin m → Z => empiricalMean f T := by
        have hcast : (fun T : Fin m → Z => empiricalMean f T) =
            fun T => (∑ i : Fin m, if f (T i) = true then (1 : ℝ) else 0) / m := by
          ext T
          rw [empiricalMean_eq, Finset.card_filter, Nat.cast_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
        rw [hcast]
        refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
        have hcomp : Measurable fun T : Fin m → Z => f (T i) :=
          (hmeas f hf).comp (measurable_pi_apply i)
        exact Measurable.ite (hcomp (measurableSet_singleton true))
          measurable_const measurable_const
      exact measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (hmeas_emp.sub measurable_const))
    have hA : ν A ≤ 1 / 2 := by
      refine (measure_pi_chebyshev_bernoulli μ (hmeas f hf) hm_pos ht).trans ?_
      rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
        rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ (by positivity)]
      have hamgm : 8 * η * p ≤ (η + 2 * p) ^ 2 := by nlinarith [sq_nonneg (η - 2 * p)]
      have h1 : (m : ℝ) * t ^ 2 = m * (ε ^ 2 / 16) * (η + 2 * p) ^ 2 := by simp only [t]; ring
      rw [h1]
      nlinarith
    have hsub : Aᶜ ⊆ Prod.mk S ⁻¹' J := fun T hT => by
      simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hT
      exact ⟨f, hf, ghost_triangle_dEta hη0 hε0 hε1.le hp0 hp1 hfS' hT⟩
    calc (1 / 2 : ℝ≥0∞) = 1 - 1 / 2 := by rw [one_div, ENNReal.one_sub_inv_two]
      _ ≤ 1 - ν A := tsub_le_tsub_left hA 1
      _ = ν Aᶜ := (prob_compl_eq_one_sub hA_meas).symm
      _ ≤ ν (Prod.mk S ⁻¹' J) := measure_mono hsub
  have hK : ∀ z, ((Finset.univ.filter fun σ : Fin m → Bool => swapSamples σ z ∈ J).card : ℝ≥0∞) ≤
      2 ^ m * ENNReal.ofReal (δ / 4) := fun z => by
    rw [← ENNReal.ofReal_natCast, show (2 : ℝ≥0∞) ^ m = ENNReal.ofReal (2 ^ m) by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnc := ncard_swapSamples_mem_doubleSampleDEtaEvent_le hG hη0 hη1 hε0 hδ0 hδ1 hm z
    have heq : ({σ : Fin m → Bool | swapSamples σ z ∈ J}.ncard : ℝ) =
        ((Finset.univ.filter fun σ : Fin m → Bool => swapSamples σ z ∈ J).card : ℝ) := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      congr 2; ext σ; simp
    linarith
  calc ν B ≤ 2 * ν.prod ν J := measure_le_two_mul_measure_prod ν ν B hJ hfib
    _ ≤ 2 * ENNReal.ofReal (δ / 4) := by
        gcongr
        exact measure_prod_le_of_card_filter_swapSamples_mem_le μ hJ _ hK
    _ = ENNReal.ofReal (δ / 2) := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (by linarith)

/-- **Theorem 2.1 (`\label{theo:etaepsilonapproxfunctions}`, `main.tex:174-180`)**,
Li–Long–Srinivasan `(η, ε)`-relative approximation on a countable domain (repaired with
`log (2 / η)` and `log (2 / δ)` for all `η, ε, δ ∈ (0, 1)`). -/
theorem etaEpsilonApprox_functions {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] (μ : Measure X) [IsProbabilityMeasure μ] {ℱ : ConceptClass X Bool} {D m : ℕ}
    (hℱ : ∀ W : Finset X, SetShatters ℱ ↑W → W.card ≤ D)
    {η ε δ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hm : llsSampleSize D η ε δ ≤ m) :
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => μ)
      {S | ∀ f ∈ ℱ, dEta η (empiricalMean f S) (μ {x | f x = true}).toReal ≤ ε} := by
  set Good := {S : Fin m → X | ∀ f ∈ ℱ,
    dEta η (empiricalMean f S) (μ {x | f x = true}).toReal ≤ ε}
  set Bad := {S : Fin m → X | ∃ f ∈ ℱ,
    ε < dEta η (empiricalMean f S) (μ {x | f x = true}).toReal}
  have hcompl : Bad = Goodᶜ := by ext S; simp [Bad, Good]
  have hbad : Measure.pi (fun _ : Fin m => μ) Bad ≤ ENNReal.ofReal δ :=
    etaEpsilonApprox_of_measurable μ hℱ (fun f _ => measurable_of_countable f)
      hη0 hη1 hε0 hε1 hδ0 hδ1 hm .of_discrete
  rw [hcompl, prob_compl_eq_one_sub .of_discrete] at hbad
  have h1 : ENNReal.ofReal (1 - δ) = 1 - ENNReal.ofReal δ := by
    rw [ENNReal.ofReal_sub _ hδ0.le, ENNReal.ofReal_one]
  rw [h1]
  exact tsub_le_iff_right.2 (by
    have hle := tsub_le_iff_right.1 hbad
    rw [add_comm] at hle
    exact hle)

/-- **Theorem 2.1 with the literal `log (1 / η)` and
`log (1 / δ)` threshold** when `η, δ ∈ (0, 1 / 2]` (where `log (2 / η) ≤ 2 log (1 / η)`). -/
theorem etaEpsilonApprox_functions_of_le_half {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] (μ : Measure X) [IsProbabilityMeasure μ]
    {ℱ : ConceptClass X Bool} {D m : ℕ}
    (hℱ : ∀ W : Finset X, SetShatters ℱ ↑W → W.card ≤ D)
    {η ε δ : ℝ} (hη0 : 0 < η) (hηh : η ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδh : δ ≤ 1 / 2)
    (hm : 1572864 / (η * ε ^ 2) * (D * Real.log (1 / η) + Real.log (1 / δ)) ≤ m) :
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => μ)
      {S | ∀ f ∈ ℱ, dEta η (empiricalMean f S) (μ {x | f x = true}).toReal ≤ ε} := by
  have hlog_eta : Real.log (2 / η) ≤ 2 * Real.log (1 / η) := by
    have h1 : Real.log 2 ≤ Real.log (1 / η) :=
      Real.log_le_log two_pos (by rw [le_div_iff₀ hη0]; linarith)
    rw [show 2 / η = 2 * (1 / η) by ring, Real.log_mul two_ne_zero (by positivity)]
    linarith
  have hlog_delta : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
    have h1 : Real.log 2 ≤ Real.log (1 / δ) :=
      Real.log_le_log two_pos (by rw [le_div_iff₀ hδ0]; linarith)
    rw [show 2 / δ = 2 * (1 / δ) by ring, Real.log_mul two_ne_zero (by positivity)]
    linarith
  refine etaEpsilonApprox_functions μ hℱ hη0 (by linarith) hε0 hε1 hδ0 (by linarith) ?_
  unfold llsSampleSize
  have hbound : 786432 / (η * ε ^ 2) * (D * Real.log (2 / η) + Real.log (2 / δ)) ≤
      1572864 / (η * ε ^ 2) * (D * Real.log (1 / η) + Real.log (1 / δ)) := by
    have hpos : (0 : ℝ) ≤ 786432 / (η * ε ^ 2) := by positivity
    have hmul : (D : ℝ) * Real.log (2 / η) + Real.log (2 / δ) ≤
        2 * ((D : ℝ) * Real.log (1 / η) + Real.log (1 / δ)) := by
      have hd : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      nlinarith
    have hstep := mul_le_mul_of_nonneg_left hmul hpos
    calc 786432 / (η * ε ^ 2) * (D * Real.log (2 / η) + Real.log (2 / δ))
        ≤ 786432 / (η * ε ^ 2) * (2 * (D * Real.log (1 / η) + Real.log (1 / δ))) := hstep
      _ = 1572864 / (η * ε ^ 2) * (D * Real.log (1 / η) + Real.log (1 / δ)) := by ring
  exact hbound.trans hm

/-! ### Corollary 2.2: Relative `3 / 8` Approximation (Appendix A) -/

/-- **Appendix A algebraic reduction (`main.tex:651-678`)**: `d_η(μ, p) ≤ 1 / 9` implies
`|μ - p| ≤ (3 / 8) * max p η`. -/
theorem relativeApprox_of_dEta {η p μ : ℝ} (hη : 0 < η) (hp : 0 ≤ p) (hμ : 0 ≤ μ)
    (hd : dEta η μ p ≤ 1 / 9) :
    |μ - p| ≤ (3 / 8) * max p η := by
  have hpos : 0 < η + μ + p := by linarith
  have h1 : |μ - p| ≤ (1 / 9) * (η + μ + p) := (dEta_le_iff hpos).1 hd
  rcases le_total p η with hpη | hηp
  · rw [max_eq_right hpη]
    rcases le_total μ p with hμp | hpμ
    · rw [abs_of_nonpos (sub_nonpos.2 hμp)] at h1 ⊢; linarith
    · rw [abs_of_nonneg (sub_nonneg.2 hpμ)] at h1 ⊢; linarith
  · rw [max_eq_left hηp]
    rcases le_total μ p with hμp | hpμ
    · rw [abs_of_nonpos (sub_nonpos.2 hμp)] at h1 ⊢; linarith
    · rw [abs_of_nonneg (sub_nonneg.2 hpμ)] at h1 ⊢; linarith

/-- Explicit universal sample-complexity threshold for Corollary 2.2 (`ε = 1 / 9`). -/
noncomputable def relativeSampleSize (d : ℕ) (η δ : ℝ) : ℝ :=
  llsSampleSize d η (1 / 9) δ

/-- Equation lemma for `relativeSampleSize`. -/
lemma relativeSampleSize_eq (d : ℕ) (η δ : ℝ) :
    relativeSampleSize d η δ = llsSampleSize d η (1 / 9) δ := by
  unfold relativeSampleSize; rfl

/-- Positivity of `relativeSampleSize` for `η, δ ∈ (0, 1)`. -/
lemma relativeSampleSize_pos (d : ℕ) {η δ : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : 0 < relativeSampleSize d η δ := by
  rw [relativeSampleSize_eq]
  exact llsSampleSize_pos d hη0 hη1 (by norm_num) hδ0 hδ1

/-- **Corollary 2.2 (`\label{theo:etaepsilonapproxfunctionsrelative}`, `main.tex:183-198`)**,
general measurable-space version. -/
theorem relativeApprox_of_measurable {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {G : ConceptClass Z Bool} {d m : ℕ}
    (hG : ∀ W : Finset Z, SetShatters G ↑W → W.card ≤ d)
    (hmeas : ∀ f ∈ G, Measurable f)
    {η δ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : relativeSampleSize d η δ ≤ m)
    (hJ : MeasurableSet (doubleSampleDEtaEvent G m η (1 / 9))) :
    Measure.pi (fun _ : Fin m => μ)
        {S | ∃ f ∈ G, (3 / 8) * max (μ {z | f z = true}).toReal η <
          |empiricalMean f S - (μ {z | f z = true}).toReal|} ≤
      ENNReal.ofReal δ := by
  refine (measure_mono ?_).trans
    (etaEpsilonApprox_of_measurable μ hG hmeas hη0 hη1 (by norm_num) (by norm_num)
      hδ0 hδ1 hm hJ)
  rintro S ⟨f, hf, hbig⟩
  refine ⟨f, hf, ?_⟩
  by_contra hle
  push Not at hle
  have hrel := relativeApprox_of_dEta hη0 ENNReal.toReal_nonneg (empiricalMean_nonneg f S) hle
  linarith

/-- **Corollary 2.2 (`\label{theo:etaepsilonapproxfunctionsrelative}`, `main.tex:183-198`)** on a
countable domain. -/
theorem relativeApprox_functions {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] (μ : Measure X) [IsProbabilityMeasure μ] {ℱ : ConceptClass X Bool} {D m : ℕ}
    (hℱ : ∀ W : Finset X, SetShatters ℱ ↑W → W.card ≤ D)
    {η δ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : relativeSampleSize D η δ ≤ m) :
    ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin m => μ)
      {S | ∀ f ∈ ℱ, |empiricalMean f S - (μ {x | f x = true}).toReal| ≤
        (3 / 8) * max (μ {x | f x = true}).toReal η} := by
  refine (etaEpsilonApprox_functions μ hℱ hη0 hη1 (by norm_num) (by norm_num)
    hδ0 hδ1 hm).trans (measure_mono fun S hS f hf => ?_)
  exact relativeApprox_of_dEta hη0 ENNReal.toReal_nonneg (empiricalMean_nonneg f S) (hS f hf)

/-! ### Formalization Note Witnesses: Literal `log (1 / η)` Boundary as `η → 1` -/

/-- Shared unsampled-concept construction for boundary disproofs when `2 * m < D`: on `ℕ` with the
uniform distribution on `{0, ..., D - 1}` and all Boolean functions vanishing off `{0, ..., D - 1}`,
every `m`-sample misses a concept of probability strictly greater than `1 / 2`. -/
private lemma exists_unsampled_heavy_concept {D m : ℕ} (hD : 0 < D) (h2m : 2 * m < D) :
    ∃ (ℱ : ConceptClass ℕ Bool) (μ : Measure ℕ) (_ : IsProbabilityMeasure μ),
      (∀ W : Finset ℕ, SetShatters ℱ ↑W → W.card ≤ D) ∧
      ∀ S : Fin m → ℕ, ∃ f ∈ ℱ, empiricalMean f S = 0 ∧
        (1 : ℝ) / 2 < (μ {x | f x = true}).toReal ∧ (μ {x | f x = true}).toReal ≤ 1 := by
  classical
  set ℱ : ConceptClass ℕ Bool := {f | ∀ k, D ≤ k → f k = false}
  set p : PMF ℕ :=
    Cslib.Probability.PMF.uniformOfFinset (Finset.range D) (Finset.nonempty_range_iff.2 hD.ne')
  set μ : Measure ℕ := p.toMeasure
  have hℱ_vc : ∀ W : Finset ℕ, SetShatters ℱ ↑W → W.card ≤ D := by
    intro W hW
    have hsub : W ⊆ Finset.range D := by
      intro k hk
      rw [Finset.mem_range]
      by_contra hge
      push Not at hge
      obtain ⟨f, hf, hfk⟩ := hW {k} (Set.singleton_subset_iff.2 hk)
      have hmem : k ∈ f ⁻¹' {true} ∩ ↑W := hfk.symm ▸ Set.mem_singleton k
      have htrue : f k = true := hmem.1
      rw [hf k hge] at htrue
      exact Bool.noConfusion htrue
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range D)
  refine ⟨ℱ, μ, inferInstance, hℱ_vc, fun S => ?_⟩
  let f : ℕ → Bool := fun k => decide (k < D ∧ k ∉ Finset.univ.image S)
  have hf : f ∈ ℱ := fun k hk => by simp [f, not_lt.2 hk]
  have hemp_zero : empiricalMean f S = 0 := by
    rw [empiricalMean_eq]
    have hf0 : Finset.univ.filter (fun i : Fin m => f (S i) = true) = ∅ := by
      ext i; simp [f]
    simp [hf0]
  set U : Finset ℕ := (Finset.range D) \ (Finset.univ.image S) with hU_def
  have hU_card : D - m ≤ U.card := by
    have h1 : (Finset.univ.image S).card ≤ m :=
      Finset.card_image_le.trans_eq (by simp)
    have h2 := Finset.le_card_sdiff (Finset.univ.image S) (Finset.range D)
    rw [Finset.card_range, ← hU_def] at h2
    omega
  have hset : {x : ℕ | f x = true} = (U : Set ℕ) := by ext k; simp [f, U]
  have hμf : (μ {x | f x = true}).toReal = (U.card : ℝ) / D := by
    rw [hset, PMF.toMeasure_apply_finset]
    have hsum : ∑ x ∈ U, p x = (U.card : ℝ≥0∞) / D := by
      have hmem : ∀ x ∈ U, p x = (D : ℝ≥0∞)⁻¹ := fun x hx => by
        have hxR : x ∈ Finset.range D := (Finset.mem_sdiff.1 hx).1
        simp only [p, Cslib.Probability.PMF.uniformOfFinset_apply, hxR, ↓reduceIte,
          Finset.card_range]
      rw [Finset.sum_congr rfl hmem, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hsum, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hprob_gt : (1 : ℝ) / 2 < (μ {x | f x = true}).toReal := by
    rw [hμf, lt_div_iff₀ (Nat.cast_pos.2 hD)]
    have h2U : D < 2 * U.card := by omega
    have h2UR : (D : ℝ) < 2 * (U.card : ℝ) := by exact_mod_cast h2U
    linarith
  have hprob_le : (μ {x | f x = true}).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ))
  exact ⟨f, hf, hemp_zero, hprob_gt, hprob_le⟩

/-- Counterexample showing that in Theorem 2.1 (`\label{theo:etaepsilonapproxfunctions}`,
`main.tex:176`), the literal threshold `(c / (η * ε²)) * (D * log (1 / η) + log (1 / δ))` fails
without bounding `η` away from `1` (e.g. `η ≤ 1 / 2` or `log (2 / η)`). -/
theorem etaEpsilonApprox_literal_counterexample (c : ℝ) :
    ∃ (ℱ : ConceptClass ℕ Bool) (D : ℕ) (μ : Measure ℕ) (_ : IsProbabilityMeasure μ)
      (ε δ η : ℝ) (m : ℕ),
      (∀ W : Finset ℕ, SetShatters ℱ ↑W → W.card ≤ D) ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < η ∧ η < 1 ∧
      c / (η * ε ^ 2) * (D * Real.log (1 / η) + Real.log (1 / δ)) ≤ m ∧
      Measure.pi (fun _ : Fin m => μ)
        {S | ∀ f ∈ ℱ, dEta η (empiricalMean f S) (μ {x | f x = true}).toReal ≤ ε} = 0 := by
  set c' : ℝ := max c 1
  set D : ℕ := ⌈200 * c'⌉₊ + 4
  set η : ℝ := Real.exp (-(1 : ℝ) / D)
  set m : ℕ := ⌈64 * c'⌉₊
  have hc'_ge1 : 1 ≤ c' := le_max_right c 1
  have hD_pos : 0 < D := by omega
  have hD_ge4 : (4 : ℝ) ≤ D := by exact_mod_cast (show 4 ≤ D by omega)
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_lt1 : η < 1 :=
    Real.exp_lt_one_iff.2 (by rw [neg_div]; exact neg_lt_zero.2 (by positivity))
  have hη_ge_half : (1 : ℝ) / 2 ≤ η := by
    have h1 := Real.add_one_le_exp (-(1 : ℝ) / D)
    rw [neg_div] at h1
    have h2 : (1 : ℝ) / D ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    change (1 : ℝ) / 2 ≤ Real.exp (-(1 : ℝ) / D)
    rw [neg_div]
    linarith
  have hlog_inv : Real.log (1 / η) = 1 / D := by
    simp only [η, one_div, ← Real.exp_neg, neg_div, neg_neg, Real.log_exp]
  have hm_ge : c / (η * (1 / 4 : ℝ) ^ 2) * (D * Real.log (1 / η) + Real.log (1 / (1 / 2 : ℝ))) ≤
      m := by
    have hDlog : (D : ℝ) * Real.log (1 / η) = 1 := by rw [hlog_inv]; field_simp
    have hlog2 : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
      rw [one_div_one_div]; linarith [Real.log_two_lt_d9]
    have hfac_nn : 0 ≤ 1 + Real.log (1 / (1 / 2 : ℝ)) := by
      rw [one_div_one_div]; linarith [Real.log_two_gt_d9]
    have hdiv : c / (η * (1 / 4 : ℝ) ^ 2) ≤ 32 * c' := by
      rw [div_le_iff₀ (by positivity)]
      have hden : (1 : ℝ) / 32 ≤ η * (1 / 4 : ℝ) ^ 2 := by nlinarith
      have hc_le : c ≤ c' := le_max_left c 1
      nlinarith
    have hthr : c / (η * (1 / 4 : ℝ) ^ 2) * (D * Real.log (1 / η) + Real.log (1 / (1 / 2 : ℝ))) ≤
        64 * c' := by
      rw [hDlog]
      calc c / (η * (1 / 4 : ℝ) ^ 2) * (1 + Real.log (1 / (1 / 2 : ℝ)))
          ≤ (32 * c') * (1 + Real.log (1 / (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hdiv hfac_nn
        _ ≤ (32 * c') * 2 := by nlinarith
        _ = 64 * c' := by ring
    exact hthr.trans (Nat.le_ceil _)
  have h2m_lt : 2 * m < D := by
    have hceil1 : (m : ℝ) < 64 * c' + 1 := Nat.ceil_lt_add_one (by positivity)
    have hceil2 : 200 * c' ≤ (⌈200 * c'⌉₊ : ℝ) := Nat.le_ceil _
    have hR : (2 * m : ℝ) < D := by push_cast [D]; linarith
    exact_mod_cast hR
  obtain ⟨ℱ, μ, hμ, hℱ_vc, hmiss⟩ := exists_unsampled_heavy_concept hD_pos h2m_lt
  refine ⟨ℱ, D, μ, hμ, 1 / 4, 1 / 2, η, m, hℱ_vc,
    by norm_num, by norm_num, by norm_num, by norm_num, hη_pos, hη_lt1, hm_ge, ?_⟩
  have hemp : {S : Fin m → ℕ | ∀ f ∈ ℱ,
      dEta η (empiricalMean f S) (μ {x | f x = true}).toReal ≤ 1 / 4} = ∅ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨f, hf, hemp0, hgt, _⟩ := hmiss S
    refine ⟨f, hf, ?_⟩
    rw [hemp0, dEta_eq, zero_sub, abs_neg, abs_of_pos (by linarith), add_zero,
      lt_div_iff₀ (by linarith)]
    linarith
  rw [hemp, measure_empty]

/-- Counterexample showing that in Corollary 2.2 (`\label{theo:etaepsilonapproxfunctionsrelative}`,
`main.tex:185`), the literal threshold `(c / η) * (D * log (1 / η) + log (1 / δ))` also fails as
`η → 1⁻`. -/
theorem relativeApprox_literal_counterexample (c : ℝ) :
    ∃ (ℱ : ConceptClass ℕ Bool) (D : ℕ) (μ : Measure ℕ) (_ : IsProbabilityMeasure μ)
      (δ η : ℝ) (m : ℕ),
      (∀ W : Finset ℕ, SetShatters ℱ ↑W → W.card ≤ D) ∧
      0 < δ ∧ δ < 1 ∧ 0 < η ∧ η < 1 ∧
      c / η * (D * Real.log (1 / η) + Real.log (1 / δ)) ≤ m ∧
      Measure.pi (fun _ : Fin m => μ)
        {S | ∀ f ∈ ℱ, |empiricalMean f S - (μ {x | f x = true}).toReal| ≤
          (3 / 8) * max (μ {x | f x = true}).toReal η} = 0 := by
  set c' : ℝ := max c 1
  set D : ℕ := ⌈16 * c'⌉₊ + 4
  set η : ℝ := Real.exp (-(1 : ℝ) / D)
  set m : ℕ := ⌈4 * c'⌉₊
  have hc'_ge1 : 1 ≤ c' := le_max_right c 1
  have hD_pos : 0 < D := by omega
  have hD_ge4 : (4 : ℝ) ≤ D := by exact_mod_cast (show 4 ≤ D by omega)
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_lt1 : η < 1 :=
    Real.exp_lt_one_iff.2 (by rw [neg_div]; exact neg_lt_zero.2 (by positivity))
  have hη_ge_half : (1 : ℝ) / 2 ≤ η := by
    have h1 := Real.add_one_le_exp (-(1 : ℝ) / D)
    rw [neg_div] at h1
    have h2 : (1 : ℝ) / D ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    change (1 : ℝ) / 2 ≤ Real.exp (-(1 : ℝ) / D)
    rw [neg_div]
    linarith
  have hlog_inv : Real.log (1 / η) = 1 / D := by
    simp only [η, one_div, ← Real.exp_neg, neg_div, neg_neg, Real.log_exp]
  have hm_ge : c / η * (D * Real.log (1 / η) + Real.log (1 / (1 / 2 : ℝ))) ≤ m := by
    have hDlog : (D : ℝ) * Real.log (1 / η) = 1 := by rw [hlog_inv]; field_simp
    have hlog2 : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
      rw [one_div_one_div]; linarith [Real.log_two_lt_d9]
    have hfac_nn : 0 ≤ 1 + Real.log (1 / (1 / 2 : ℝ)) := by
      rw [one_div_one_div]; linarith [Real.log_two_gt_d9]
    have hdiv : c / η ≤ 2 * c' := by
      rw [div_le_iff₀ hη_pos]
      have hc_le : c ≤ c' := le_max_left c 1
      nlinarith
    have hthr : c / η * (D * Real.log (1 / η) + Real.log (1 / (1 / 2 : ℝ))) ≤ 4 * c' := by
      rw [hDlog]
      calc c / η * (1 + Real.log (1 / (1 / 2 : ℝ)))
          ≤ (2 * c') * (1 + Real.log (1 / (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hdiv hfac_nn
        _ ≤ (2 * c') * 2 := by nlinarith
        _ = 4 * c' := by ring
    exact hthr.trans (Nat.le_ceil _)
  have h2m_lt : 2 * m < D := by
    have hceil1 : (m : ℝ) < 4 * c' + 1 := Nat.ceil_lt_add_one (by positivity)
    have hceil2 : 16 * c' ≤ (⌈16 * c'⌉₊ : ℝ) := Nat.le_ceil _
    have hR : (2 * m : ℝ) < D := by push_cast [D]; linarith
    exact_mod_cast hR
  obtain ⟨ℱ, μ, hμ, hℱ_vc, hmiss⟩ := exists_unsampled_heavy_concept hD_pos h2m_lt
  refine ⟨ℱ, D, μ, hμ, 1 / 2, η, m, hℱ_vc,
    by norm_num, by norm_num, hη_pos, hη_lt1, hm_ge, ?_⟩
  have hemp : {S : Fin m → ℕ | ∀ f ∈ ℱ,
      |empiricalMean f S - (μ {x | f x = true}).toReal| ≤
        (3 / 8) * max (μ {x | f x = true}).toReal η} = ∅ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨f, hf, hemp0, hgt, hle1⟩ := hmiss S
    refine ⟨f, hf, ?_⟩
    rw [hemp0, zero_sub, abs_neg, abs_of_pos (by linarith)]
    have hmax : max (μ {x | f x = true}).toReal η ≤ 1 := max_le hle1 hη_lt1.le
    linarith
  rw [hemp, measure_empty]

end Papers.arxiv_2502_13653
