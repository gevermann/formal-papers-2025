module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finn Rudolph, "Choosing iteration maps for
   the parallel Pollard rho method", arXiv:2506.12844, https://arxiv.org/abs/2506.12844, DOI:
   https://doi.org/10.1007/s10623-026-01865-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Papers.arxiv_2506_12844.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Papers.arxiv_2506_12844.RayleighApprox

/-!
# Multidimensional Rayleigh Sum Asymptotics for Parallel Pollard Rho

This module establishes the multidimensional Rayleigh sum-vs-integral estimate and the explicit
asymptotic formula for the Rayleigh-approximated running time $T_{d, \lambda}(n)$ from Section 3
(`\label{lemma:ryl-approximated-formula}`) of Finn Rudolph, *Choosing iteration maps for the
parallel Pollard rho method* (`arXiv:2506.12844v1`).

We exploit the unimodality of the Rayleigh density $Q_q$ around $\sqrt{q}$ together with the
layer-cake representation
$$\sum_{s \in \mathbb{N}^M} \Bigl(\prod_{i=1}^M Q_{q_i}(s_i)\Bigr) \min_{i=1}^M (\lambda_i s_i)
  = \int_0^\infty \prod_{i=1}^M \Bigl(\sum_{k : \lambda_i k > t} Q_{q_i}(k)\Bigr)\,dt.$$
Comparing each discrete tail sum against the continuous Rayleigh survival function
$e^{-t^2 / (2 q_i \lambda_i^2)}$ yields a uniform $O(1)$ error bound across all $q_i \ge 1$ and
reduces the leading term to a one-dimensional Gaussian integral.

## Main declarations

* `Papers.«arxiv-2506.12844».rayleighDensity_monoOn_Icc`,
  `Papers.«arxiv-2506.12844».rayleighDensity_antiOn_Ici`: unimodality of $Q_q$ on $[0, \sqrt{q}]$
  and $[\sqrt{q}, \infty)$.
* `Papers.«arxiv-2506.12844».abs_tsum_rayleighDensity_sub_exp_le`,
  `Papers.«arxiv-2506.12844».tsum_rayleighDensity_le`,
  `Papers.«arxiv-2506.12844».isBigO_tsum_rayleighDensity_sub_one`,
  `Papers.«arxiv-2506.12844».tsum_mul_rayleighDensity_le`: uniform tail sum-vs-integral bounds,
  total mass bound, and first-moment upper bound for $Q_q$.
* `Papers.«arxiv-2506.12844».summable_rayleighApproxTime_term`,
  `Papers.«arxiv-2506.12844».tsum_prod_rayleighDensity_mul_tupleMin_eq_integral`,
  `Papers.«arxiv-2506.12844».integral_prod_exp_neg_sq_eq`,
  `Papers.«arxiv-2506.12844».abs_rayleighMultiSum_sub_mean_le`: summability of the multi-indexed
  Rayleigh sum, exact layer-cake integral identity, exact minimum-Rayleigh mean integral, and
  uniform $O(1)$ multi-sum approximation for all $q_i \ge 1$.
* `Papers.«arxiv-2506.12844».neBot_divisibleAtTop`,
  `Papers.«arxiv-2506.12844».rayleighApproxTime_nonneg`,
  `Papers.«arxiv-2506.12844».rayleighApproxTime_sub_asymptotic_bound`,
  `Papers.«arxiv-2506.12844».rayleighApproxTime_sub_isBigO_one`,
  `Papers.«arxiv-2506.12844».rayleighApproxTime_sub_isBigO_one_divisibleAtTop`,
  `Papers.«arxiv-2506.12844».rayleighApproxTime_isEquivalent`,
  `Papers.«arxiv-2506.12844».rayleighApproxTime_isEquivalent_divisibleAtTop`,
  `Papers.«arxiv-2506.12844».rayleighApproxTime_isBigO_sqrt`: asymptotic formula, big-$O$ error
  bound, and equivalence for $T_{d, \lambda}(n)$ along `atTop` and `divisibleAtTop d`.

## Source correspondence

* `rho-k-formula.tex` (`arXiv:2506.12844v1`):
  * Section 3, `\label{eq:sum-int-err-bound}`: `isBigO_tsum_rayleighDensity_sub_one`,
    `tsum_rayleighDensity_le`.
  * Section 3, `\label{lemma:ryl-approximated-formula}` (`\label{eq:ryl-approximated-formula}`):
    `rayleighApproxTime_sub_asymptotic_bound`, `rayleighApproxTime_sub_isBigO_one`,
    `rayleighApproxTime_sub_isBigO_one_divisibleAtTop`, `rayleighApproxTime_isEquivalent`,
    `rayleighApproxTime_isEquivalent_divisibleAtTop`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_12844

open Finset Filter MeasureTheory Set
open scoped Asymptotics BigOperators ENNReal Topology

/-! ### 1. Unimodality of `rayleighDensity` and Tail Sum-vs-Integral Bounds -/

private lemma continuous_rayleighDensity (q : ℝ) : Continuous (rayleighDensity q) := by
  have hfun : rayleighDensity q = fun s : ℝ ↦ (s / q) * Real.exp (-s ^ 2 / (2 * q)) :=
    funext (rayleighDensity_apply q)
  rw [hfun]
  fun_prop

/-- The Rayleigh density $Q_q$ is monotone increasing on $[0, \sqrt{q}]$ for $q > 0$. -/
theorem rayleighDensity_monoOn_Icc {q : ℝ} (hq : 0 < q) :
    MonotoneOn (rayleighDensity q) (Set.Icc 0 (Real.sqrt q)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.sqrt q))
    (continuous_rayleighDensity q).continuousOn
    (fun s _ ↦ (hasDerivAt_rayleighDensity hq.ne' s).differentiableAt.differentiableWithinAt) ?_
  intro s hs
  rw [interior_Icc, Set.mem_Ioo] at hs
  rw [(hasDerivAt_rayleighDensity hq.ne' s).deriv]
  have hsq : s ^ 2 ≤ q := by
    have hle : s ^ 2 ≤ Real.sqrt q ^ 2 :=
      sq_le_sq' (by linarith [hs.1, Real.sqrt_nonneg q]) hs.2.le
    rwa [Real.sq_sqrt hq.le] at hle
  have hcoeff : 0 ≤ 1 / q - s ^ 2 / q ^ 2 := by
    rw [show 1 / q - s ^ 2 / q ^ 2 = (q - s ^ 2) / q ^ 2 by field_simp [hq.ne']]
    exact div_nonneg (sub_nonneg.mpr hsq) (sq_nonneg q)
  exact mul_nonneg hcoeff (Real.exp_pos _).le

/-- The Rayleigh density $Q_q$ is antitone decreasing on $[\sqrt{q}, \infty)$ for $q > 0$. -/
theorem rayleighDensity_antiOn_Ici {q : ℝ} (hq : 0 < q) :
    AntitoneOn (rayleighDensity q) (Set.Ici (Real.sqrt q)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici (Real.sqrt q))
    (continuous_rayleighDensity q).continuousOn
    (fun s _ ↦ (hasDerivAt_rayleighDensity hq.ne' s).differentiableAt.differentiableWithinAt) ?_
  intro s hs
  rw [interior_Ici, Set.mem_Ioi] at hs
  rw [(hasDerivAt_rayleighDensity hq.ne' s).deriv]
  have hsq : q ≤ s ^ 2 := by
    have hle : Real.sqrt q ^ 2 ≤ s ^ 2 :=
      sq_le_sq' (by linarith [Real.sqrt_nonneg q]) hs.le
    rwa [Real.sq_sqrt hq.le] at hle
  have hcoeff : 1 / q - s ^ 2 / q ^ 2 ≤ 0 := by
    rw [show 1 / q - s ^ 2 / q ^ 2 = (q - s ^ 2) / q ^ 2 by field_simp [hq.ne']]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) (sq_nonneg q)
  exact mul_nonpos_of_nonpos_of_nonneg hcoeff (Real.exp_pos _).le

private lemma integral_Ioc_le_const {f : ℝ → ℝ} {a b c : ℝ} (hf : Continuous f) (hab : a ≤ b)
    (h : ∀ s ∈ Set.Ioc a b, f s ≤ c) :
    ∫ s in Set.Ioc a b, f s ≤ (b - a) * c := by
  calc ∫ s in Set.Ioc a b, f s
      ≤ ∫ _s in Set.Ioc a b, c :=
        setIntegral_mono_on hf.integrableOn_Ioc
          (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc h
    _ = (b - a) * c := by
        rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma const_le_integral_Ioc {f : ℝ → ℝ} {a b c : ℝ} (hf : Continuous f) (hab : a ≤ b)
    (h : ∀ s ∈ Set.Ioc a b, c ≤ f s) :
    (b - a) * c ≤ ∫ s in Set.Ioc a b, f s := by
  calc (b - a) * c
      = ∫ _s in Set.Ioc a b, c := by
        rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    _ ≤ ∫ s in Set.Ioc a b, f s :=
        setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc]))
          hf.integrableOn_Ioc measurableSet_Ioc h

private lemma integral_rayleighDensity_Ioc_eq_sub_exp {q a b : ℝ} (hq : 0 < q) (hab : a ≤ b) :
    ∫ s in Set.Ioc a b, rayleighDensity q s =
      Real.exp (-a ^ 2 / (2 * q)) - Real.exp (-b ^ 2 / (2 * q)) := by
  have hint : Integrable (rayleighDensity q) := by
    have hi := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / (2 * q)) (by positivity)
      (s := (1 : ℝ)) (by norm_num)).const_mul (1 / q)
    refine hi.congr (Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [rayleighDensity_apply, Real.rpow_one]; ring_nf
  have hsplit : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := by
    ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun h ↦ (le_or_gt s b).imp (fun h' ↦ ⟨h, h'⟩) id,
      fun h ↦ h.elim And.left hab.trans_lt⟩
  have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hadd : ∫ s in Set.Ioi a, rayleighDensity q s =
      (∫ s in Set.Ioc a b, rayleighDensity q s) + ∫ s in Set.Ioi b, rayleighDensity q s := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  rw [integral_rayleighDensity_Ioi hq, integral_rayleighDensity_Ioi hq] at hadd
  linarith

private lemma tailSum_bounds_of_sqrt_le {q : ℝ} (hq : 0 < q) {a : ℕ} (ha : Real.sqrt q ≤ (a : ℝ)) :
    Real.exp (-(a : ℝ) ^ 2 / (2 * q)) ≤
      ∑' k : ℕ, rayleighDensity q ((a + k : ℕ) : ℝ) ∧
    ∑' k : ℕ, rayleighDensity q ((a + k : ℕ) : ℝ) ≤
      Real.exp (-(a : ℝ) ^ 2 / (2 * q)) + rayleighDensity q (a : ℝ) := by
  have hsum : Summable (fun k : ℕ ↦ rayleighDensity q ((a + k : ℕ) : ℝ)) :=
    (summable_rayleighDensity hq).comp_injective (add_right_injective a)
  have hsum_succ : Summable (fun k : ℕ ↦ rayleighDensity q ((a + (k + 1) : ℕ) : ℝ)) :=
    (summable_rayleighDensity hq).comp_injective fun _ _ h ↦ by omega
  have hpartial : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, rayleighDensity q ((a + (k + 1) : ℕ) : ℝ) ≤
        Real.exp (-(a : ℝ) ^ 2 / (2 * q)) - Real.exp (-((a + N : ℕ) : ℝ) ^ 2 / (2 * q)) ∧
      Real.exp (-(a : ℝ) ^ 2 / (2 * q)) - Real.exp (-((a + N : ℕ) : ℝ) ^ 2 / (2 * q)) ≤
        ∑ k ∈ Finset.range N, rayleighDensity q ((a + k : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hstep_r : ((a + N : ℕ) : ℝ) ≤ ((a + (N + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      have hge : Real.sqrt q ≤ ((a + N : ℕ) : ℝ) :=
        ha.trans (Nat.cast_le.mpr (Nat.le_add_right a N))
      have hlen : ((a + (N + 1) : ℕ) : ℝ) - ((a + N : ℕ) : ℝ) = 1 := by push_cast; ring
      have hI := integral_rayleighDensity_Ioc_eq_sub_exp hq hstep_r
      have hlo := const_le_integral_Ioc (continuous_rayleighDensity q) hstep_r fun s hs ↦
        rayleighDensity_antiOn_Ici hq (hge.trans hs.1.le) (hge.trans hstep_r) hs.2
      have hhi := integral_Ioc_le_const (continuous_rayleighDensity q) hstep_r fun s hs ↦
        rayleighDensity_antiOn_Ici hq hge (hge.trans hs.1.le) hs.1.le
      rw [hlen, one_mul, hI] at hlo hhi
      exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
  have hexp_lim : Tendsto (fun N : ℕ ↦ Real.exp (-((a + N : ℕ) : ℝ) ^ 2 / (2 * q)))
      atTop (𝓝 0) := by
    have hnat : Tendsto (fun N : ℕ ↦ ((a + N : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        ((tendsto_add_atTop_nat a).congr fun N ↦ Nat.add_comm N a)
    have hpow := ((tendsto_pow_atTop two_ne_zero).comp hnat).const_mul_atTop
      (by positivity : 0 < 1 / (2 * q))
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hpow).congr fun N ↦ ?_
    dsimp only [Function.comp_apply]; ring_nf
  have hdiff_lim : Tendsto
      (fun N : ℕ ↦ Real.exp (-(a : ℝ) ^ 2 / (2 * q)) -
        Real.exp (-((a + N : ℕ) : ℝ) ^ 2 / (2 * q)))
      atTop (𝓝 (Real.exp (-(a : ℝ) ^ 2 / (2 * q)))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hexp_lim
  have hlo := le_of_tendsto_of_tendsto hdiff_lim hsum.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ (hpartial N).2)
  have hhi_succ := le_of_tendsto_of_tendsto hsum_succ.hasSum.tendsto_sum_nat hdiff_lim
    (Eventually.of_forall fun N ↦ (hpartial N).1)
  have hsplit : ∑' k : ℕ, rayleighDensity q ((a + k : ℕ) : ℝ) =
      rayleighDensity q (a : ℝ) + ∑' k : ℕ, rayleighDensity q ((a + (k + 1) : ℕ) : ℝ) := by
    simpa [Nat.add_zero] using hsum.tsum_eq_zero_add
  exact ⟨hlo, by linarith⟩

private lemma mono_range_sum_bounds {q : ℝ} (hq : 0 < q) (a r : ℕ)
    (hr : ((a + r : ℕ) : ℝ) ≤ Real.sqrt q) :
    ∑ k ∈ Finset.range r, rayleighDensity q ((a + k : ℕ) : ℝ) ≤
      Real.exp (-(a : ℝ) ^ 2 / (2 * q)) - Real.exp (-((a + r : ℕ) : ℝ) ^ 2 / (2 * q)) ∧
    Real.exp (-(a : ℝ) ^ 2 / (2 * q)) - Real.exp (-((a + r : ℕ) : ℝ) ^ 2 / (2 * q)) ≤
      ∑ k ∈ Finset.range r, rayleighDensity q ((a + (k + 1) : ℕ) : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have ihr := ih ((Nat.cast_le.mpr (by omega)).trans hr)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep : ((a + r : ℕ) : ℝ) ≤ ((a + (r + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hlen : ((a + (r + 1) : ℕ) : ℝ) - ((a + r : ℕ) : ℝ) = 1 := by push_cast; ring
    have hI := integral_rayleighDensity_Ioc_eq_sub_exp hq hstep
    have hlo := const_le_integral_Ioc (continuous_rayleighDensity q) hstep fun s hs ↦
      rayleighDensity_monoOn_Icc hq ⟨Nat.cast_nonneg (a + r), hstep.trans hr⟩
        ⟨(Nat.cast_nonneg (a + r)).trans hs.1.le, hs.2.trans hr⟩ hs.1.le
    have hhi := integral_Ioc_le_const (continuous_rayleighDensity q) hstep fun s hs ↦
      rayleighDensity_monoOn_Icc hq ⟨(Nat.cast_nonneg (a + r)).trans hs.1.le, hs.2.trans hr⟩
        ⟨Nat.cast_nonneg (a + (r + 1)), hr⟩ hs.2
    rw [hlen, one_mul, hI] at hlo hhi
    exact ⟨by linarith [ihr.1], by linarith [ihr.2]⟩

/-- Uniform tail sum-vs-integral bound for the Rayleigh density: for every $q > 0$ and
$a \in \mathbb{N}$,
$\lvert \sum_{k=0}^\infty Q_q(a + k) - e^{-a^2 / (2q)} \rvert \le 6 / \sqrt{q}$. -/
theorem abs_tsum_rayleighDensity_sub_exp_le {q : ℝ} (hq : 0 < q) (a : ℕ) :
    |(∑' k : ℕ, rayleighDensity q ((a + k : ℕ) : ℝ)) - Real.exp (-(a : ℝ) ^ 2 / (2 * q))| ≤
      6 / Real.sqrt q := by
  have h6eq : 6 / Real.sqrt q = 3 / Real.sqrt q + 3 / Real.sqrt q := by ring
  by_cases ha : Real.sqrt q ≤ (a : ℝ)
  · have hb := tailSum_bounds_of_sqrt_le hq ha
    have hpt := rayleighDensity_le_three_div_sqrt hq (Nat.cast_nonneg a)
    have hpos : 0 ≤ 3 / Real.sqrt q := by positivity
    rw [abs_le]; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · push Not at ha
    set m : ℕ := ⌈Real.sqrt q⌉₊
    have hsqrt_le_m : Real.sqrt q ≤ (m : ℝ) := Nat.le_ceil (Real.sqrt q)
    have ham_lt : a < m := by exact_mod_cast ha.trans_le hsqrt_le_m
    have hm_pos : 0 < m := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hq)
    set r : ℕ := m - 1 - a
    have har : a + r = m - 1 := by omega
    have har1 : a + (r + 1) = m := by omega
    have hpred : ((a + r : ℕ) : ℝ) ≤ Real.sqrt q := by
      rw [har]; exact (Nat.lt_ceil.mp (Nat.sub_lt hm_pos Nat.one_pos)).le
    have hsum_a : Summable (fun k : ℕ ↦ rayleighDensity q ((a + k : ℕ) : ℝ)) :=
      (summable_rayleighDensity hq).comp_injective (add_right_injective a)
    have hsplit_sum : ∑' k : ℕ, rayleighDensity q ((a + k : ℕ) : ℝ) =
        (∑ k ∈ Finset.range (r + 1), rayleighDensity q ((a + k : ℕ) : ℝ)) +
          ∑' k : ℕ, rayleighDensity q ((m + k : ℕ) : ℝ) := by
      rw [← hsum_a.sum_add_tsum_nat_add (r + 1)]
      congr 1; exact tsum_congr fun k ↦ by congr 2; omega
    have hmono := mono_range_sum_bounds hq a r hpred
    have htail := tailSum_bounds_of_sqrt_le hq hsqrt_le_m
    have hsum_succ : ∑ k ∈ Finset.range (r + 1), rayleighDensity q ((a + k : ℕ) : ℝ) =
        (∑ k ∈ Finset.range r, rayleighDensity q ((a + k : ℕ) : ℝ)) +
          rayleighDensity q ((a + r : ℕ) : ℝ) := Finset.sum_range_succ _ r
    have hsum_succ' : ∑ k ∈ Finset.range (r + 1), rayleighDensity q ((a + k : ℕ) : ℝ) =
        (∑ k ∈ Finset.range r, rayleighDensity q ((a + (k + 1) : ℕ) : ℝ)) +
          rayleighDensity q (a : ℝ) := by
      simpa [Nat.add_zero] using
        Finset.sum_range_succ' (fun k ↦ rayleighDensity q ((a + k : ℕ) : ℝ)) r
    have hgap_eq : Real.exp (-((a + r : ℕ) : ℝ) ^ 2 / (2 * q)) - Real.exp (-(m : ℝ) ^ 2 / (2 * q)) =
        ∫ s in Set.Ioc ((a + r : ℕ) : ℝ) (m : ℝ), rayleighDensity q s :=
      (integral_rayleighDensity_Ioc_eq_sub_exp hq (Nat.cast_le.mpr (by omega))).symm
    have hgap_nn : 0 ≤ ∫ s in Set.Ioc ((a + r : ℕ) : ℝ) (m : ℝ), rayleighDensity q s :=
      setIntegral_nonneg measurableSet_Ioc fun s hs ↦
        rayleighDensity_nonneg hq ((Nat.cast_nonneg (a + r)).trans hs.1.le)
    have hgap_le : ∫ s in Set.Ioc ((a + r : ℕ) : ℝ) (m : ℝ), rayleighDensity q s ≤
        3 / Real.sqrt q := by
      have hlen : (m : ℝ) - ((a + r : ℕ) : ℝ) = 1 := by
        rw [har, Nat.cast_sub hm_pos]; push_cast; ring
      have hle : a + r ≤ m := by omega
      have h := integral_Ioc_le_const (continuous_rayleighDensity q) (Nat.cast_le.mpr hle)
        fun s hs ↦ rayleighDensity_le_three_div_sqrt hq ((Nat.cast_nonneg (a + r)).trans hs.1.le)
      rwa [hlen, one_mul] at h
    have hfa_nn := rayleighDensity_nonneg hq (Nat.cast_nonneg a)
    have hfar_le := rayleighDensity_le_three_div_sqrt hq (Nat.cast_nonneg (a + r))
    have hfm_le := rayleighDensity_le_three_div_sqrt hq (Nat.cast_nonneg m)
    have hpos : 0 ≤ 3 / Real.sqrt q := by positivity
    rw [hsplit_sum, abs_le]
    exact ⟨by linarith [hmono.2, htail.1], by linarith [hmono.1, htail.2]⟩

/-- Upper bound $\sum_{s=0}^\infty Q_q(s) \le 1 + 6 / \sqrt{q}$ for every $q > 0$. -/
theorem tsum_rayleighDensity_le {q : ℝ} (hq : 0 < q) :
    ∑' s : ℕ, rayleighDensity q (s : ℝ) ≤ 1 + 6 / Real.sqrt q := by
  have h0 := abs_tsum_rayleighDensity_sub_exp_le hq 0
  simp only [Nat.zero_add, Nat.cast_zero, zero_pow two_ne_zero, neg_zero, zero_div,
    Real.exp_zero] at h0
  linarith [(abs_le.mp h0).2]

/-- Uniform boundedness $\sum_{s=0}^\infty Q_q(s) - 1 = O(1)$ as $q \to \infty$. -/
theorem isBigO_tsum_rayleighDensity_sub_one :
    (fun q : ℝ ↦ (∑' s : ℕ, rayleighDensity q (s : ℝ)) - 1) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨6, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
  have h0 := abs_tsum_rayleighDensity_sub_exp_le (by linarith : 0 < q) 0
  simp only [Nat.zero_add, Nat.cast_zero, zero_pow two_ne_zero, neg_zero, zero_div,
    Real.exp_zero] at h0
  rw [Real.norm_eq_abs, norm_one, mul_one]
  exact h0.trans (div_le_self (by norm_num) (Real.one_le_sqrt.mpr hq))

/-- Uniform first-moment upper bound: there exists $C \ge 0$ such that
$\sum_{s=0}^\infty s Q_q(s) \le C \sqrt{q}$ for all $q \ge 1$. -/
theorem tsum_mul_rayleighDensity_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℝ}, 1 ≤ q →
      ∑' s : ℕ, (s : ℝ) * rayleighDensity q (s : ℝ) ≤ C * Real.sqrt q := by
  have hpl : IsPiecewiseLinearOn (Set.Ici 0) (fun s : ℝ ↦ s) :=
    ⟨∅, fun _ _ ↦ ⟨1, 0, Eventually.of_forall fun y ↦ by ring⟩⟩
  obtain ⟨C₀, hC₀, hbd⟩ := rayleighSumOn_sub_rayleighIntegralOn_bound hpl
  refine ⟨Real.sqrt (Real.pi / 2) + C₀, by positivity, fun {q} hq ↦ ?_⟩
  have hq0 : 0 < q := by linarith
  have hspec := hbd hq 0 ⊤ (by simp)
  rw [rayleighSumOn_top, rayleighIntegralOn_def, intervalDomain_top,
    MeasureTheory.integral_Ici_eq_integral_Ioi] at hspec
  simp only [Nat.zero_add, Nat.cast_zero] at hspec
  rw [integral_mul_rayleighDensity_Ioi hq0] at hspec
  have hsqrt_eq : Real.sqrt (Real.pi * q / 2) = Real.sqrt (Real.pi / 2) * Real.sqrt q := by
    rw [show Real.pi * q / 2 = (Real.pi / 2) * q by ring, Real.sqrt_mul (by positivity)]
  have hC0_le : C₀ ≤ C₀ * Real.sqrt q := le_mul_of_one_le_right hC₀ (Real.one_le_sqrt.mpr hq)
  linarith [(abs_le.mp hspec).2]

/-! ### 2. Multi-Indexed Summability, Layer-Cake Identity, and Gaussian Integral -/

private def finSuccPiEquiv (M : ℕ) : (Fin (M + 1) → ℕ) ≃ ℕ × (Fin M → ℕ) where
  toFun s := (s 0, fun i ↦ s i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv s := by funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  right_inv p := Prod.ext rfl (funext fun _ ↦ rfl)

private lemma summable_pi_prod_of_nonneg {M : ℕ} {f : Fin M → ℕ → ℝ}
    (hf_nn : ∀ i k, 0 ≤ f i k) (hf_sum : ∀ i, Summable (f i)) :
    Summable (fun s : Fin M → ℕ ↦ ∏ i : Fin M, f i (s i)) := by
  induction M with
  | zero => exact (hasSum_fintype _).summable
  | succ M ih =>
    rw [← (finSuccPiEquiv M).symm.summable_iff]
    have hcomp : ((fun s : Fin (M + 1) → ℕ ↦ ∏ i : Fin (M + 1), f i (s i)) ∘
        (finSuccPiEquiv M).symm) =
        fun p : ℕ × (Fin M → ℕ) ↦ f 0 p.1 * ∏ i : Fin M, f i.succ (p.2 i) := by
      funext ⟨k, s⟩
      dsimp only [Function.comp_apply, finSuccPiEquiv]
      rw [Fin.prod_univ_succ]; rfl
    rw [hcomp]
    exact (hf_sum 0).mul_of_nonneg
      (ih (fun i k ↦ hf_nn i.succ k) (fun i ↦ hf_sum i.succ))
      (fun k ↦ hf_nn 0 k)
      (fun s ↦ Finset.prod_nonneg fun i _ ↦ hf_nn i.succ (s i))

/-- Summability of the multi-indexed Rayleigh-weighted minimum term over `Fin M → ℕ` whenever
$M \ge 1$, $q_i > 0$, and $\lambda_i \ge 0$ for all $i$. -/
theorem summable_rayleighApproxTime_term {M : ℕ} (hM : 0 < M) {q lam : Fin M → ℝ}
    (hq : ∀ i, 0 < q i) (hlam : ∀ i, 0 ≤ lam i) :
    Summable (fun s : Fin M → ℕ ↦
      (∏ i : Fin M, rayleighDensity (q i) (s i : ℝ)) *
        tupleMin (fun i ↦ lam i * (s i : ℝ))) := by
  let i₀ : Fin M := ⟨0, hM⟩
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let g : Fin M → ℕ → ℝ := fun i k ↦
    if i = i₀ then (k : ℝ) * rayleighDensity (q i) (k : ℝ) else rayleighDensity (q i) (k : ℝ)
  have hg_nn : ∀ i k, 0 ≤ g i k := fun i k ↦ by
    dsimp only [g]; split_ifs
    · exact mul_nonneg (Nat.cast_nonneg k) (rayleighDensity_nonneg (hq i) (Nat.cast_nonneg k))
    · exact rayleighDensity_nonneg (hq i) (Nat.cast_nonneg k)
  have hg_sum : ∀ i, Summable (g i) := fun i ↦ by
    dsimp only [g]; split_ifs
    · exact summable_mul_rayleighDensity (hq i)
    · exact summable_rayleighDensity (hq i)
  refine Summable.of_nonneg_of_le (fun s ↦ ?_) (fun s ↦ ?_)
    ((summable_pi_prod_of_nonneg hg_nn hg_sum).mul_left (lam i₀))
  · refine mul_nonneg
      (Finset.prod_nonneg fun i _ ↦ rayleighDensity_nonneg (hq i) (Nat.cast_nonneg (s i))) ?_
    rw [tupleMin_eq_inf' hne]
    exact Finset.le_inf' hne _ fun i _ ↦ mul_nonneg (hlam i) (Nat.cast_nonneg (s i))
  · have hmin_le : tupleMin (fun i ↦ lam i * (s i : ℝ)) ≤ lam i₀ * (s i₀ : ℝ) := by
      rw [tupleMin_eq_inf' hne]
      exact Finset.inf'_le (fun i ↦ lam i * (s i : ℝ)) (Finset.mem_univ i₀)
    have hprod_nn : 0 ≤ ∏ i : Fin M, rayleighDensity (q i) (s i : ℝ) :=
      Finset.prod_nonneg fun i _ ↦ rayleighDensity_nonneg (hq i) (Nat.cast_nonneg (s i))
    calc (∏ i : Fin M, rayleighDensity (q i) (s i : ℝ)) * tupleMin (fun i ↦ lam i * (s i : ℝ))
        ≤ (∏ i : Fin M, rayleighDensity (q i) (s i : ℝ)) * (lam i₀ * (s i₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hmin_le hprod_nn
      _ = lam i₀ * ((s i₀ : ℝ) * ∏ i : Fin M, rayleighDensity (q i) (s i : ℝ)) := by ring
      _ = lam i₀ * ∏ i : Fin M, g i (s i) := by
          congr 1
          rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ rayleighDensity (q i) (s i : ℝ))
            (Finset.mem_univ i₀), ← Finset.mul_prod_erase Finset.univ (fun i ↦ g i (s i))
            (Finset.mem_univ i₀)]
          have h0 : g i₀ (s i₀) = (s i₀ : ℝ) * rayleighDensity (q i₀) (s i₀ : ℝ) := by simp [g]
          rw [h0, mul_assoc]
          congr 2
          exact Finset.prod_congr rfl fun i hi ↦ by simp [g, (Finset.mem_erase.mp hi).1]

private lemma ennreal_tsum_pi_prod {M : ℕ} (f : Fin M → ℕ → ℝ≥0∞) :
    ∑' s : Fin M → ℕ, ∏ i : Fin M, f i (s i) = ∏ i : Fin M, ∑' k : ℕ, f i k := by
  induction M with
  | zero => rw [tsum_fintype]; simp
  | succ M ih =>
    rw [← (finSuccPiEquiv M).symm.tsum_eq]
    have hcomp : (fun p : ℕ × (Fin M → ℕ) ↦
        ∏ i : Fin (M + 1), f i ((finSuccPiEquiv M).symm p i)) =
        fun p : ℕ × (Fin M → ℕ) ↦ f 0 p.1 * ∏ i : Fin M, f i.succ (p.2 i) := by
      funext ⟨k, s⟩
      rw [Fin.prod_univ_succ]; rfl
    rw [hcomp, tsum_prod', Fin.prod_univ_succ]
    simp_rw [ENNReal.tsum_mul_left, ih (fun i ↦ f i.succ), ENNReal.tsum_mul_right]

private lemma summable_tailTerm {q lam t : ℝ} (hq : 0 < q) :
    Summable (fun k : ℕ ↦ if t < lam * (k : ℝ) then rayleighDensity q (k : ℝ) else 0) :=
  Summable.of_nonneg_of_le
    (fun k ↦ by
      split_ifs
      · exact rayleighDensity_nonneg hq (Nat.cast_nonneg k)
      · exact le_rfl)
    (fun k ↦ by
      split_ifs
      · exact le_rfl
      · exact rayleighDensity_nonneg hq (Nat.cast_nonneg k))
    (summable_rayleighDensity hq)

private lemma antitone_tailTerm {q lam : ℝ} (hq : 0 < q) :
    Antitone (fun t : ℝ ↦
      ∑' k : ℕ, if t < lam * (k : ℝ) then rayleighDensity q (k : ℝ) else 0) :=
  fun _ _ ht ↦ (summable_tailTerm hq).tsum_le_tsum (fun k ↦ by
    split_ifs with h2 h1
    · exact le_rfl
    · exact False.elim (h1 (ht.trans_lt h2))
    · exact rayleighDensity_nonneg hq (Nat.cast_nonneg k)
    · exact le_rfl) (summable_tailTerm hq)

/-- Layer-cake integral representation of the multi-indexed Rayleigh-weighted minimum sum for
$M \ge 1$, $q_i > 0$, and $\lambda_i > 0$. -/
theorem tsum_prod_rayleighDensity_mul_tupleMin_eq_integral {M : ℕ} (hM : 0 < M)
    {q lam : Fin M → ℝ} (hq : ∀ i, 0 < q i) (hlam : ∀ i, 0 < lam i) :
    ∑' s : Fin M → ℕ,
      (∏ i : Fin M, rayleighDensity (q i) (s i : ℝ)) * tupleMin (fun i ↦ lam i * (s i : ℝ)) =
      ∫ t in Set.Ioi (0 : ℝ),
        ∏ i : Fin M,
          ∑' k : ℕ, if t < lam i * (k : ℝ) then rayleighDensity (q i) (k : ℝ) else 0 := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let tailF : Fin M → ℝ → ℝ := fun i t ↦
    ∑' k : ℕ, if t < lam i * (k : ℝ) then rayleighDensity (q i) (k : ℝ) else 0
  let w : (Fin M → ℕ) → ℝ := fun s ↦ ∏ i : Fin M, rayleighDensity (q i) (s i : ℝ)
  let m : (Fin M → ℕ) → ℝ := fun s ↦ tupleMin (fun i ↦ lam i * (s i : ℝ))
  let F : (Fin M → ℕ) → ℝ → ℝ≥0∞ := fun s t ↦
    (Set.Iio (m s)).indicator (fun _ ↦ ENNReal.ofReal (w s)) t
  have hw_nn : ∀ s, 0 ≤ w s := fun s ↦
    Finset.prod_nonneg fun i _ ↦ rayleighDensity_nonneg (hq i) (Nat.cast_nonneg (s i))
  have hm_nn : ∀ s, 0 ≤ m s := fun s ↦ by
    dsimp only [m]; rw [tupleMin_eq_inf' hne]
    exact Finset.le_inf' hne _ fun i _ ↦ mul_nonneg (hlam i).le (Nat.cast_nonneg (s i))
  have htail_nn : ∀ i t, 0 ≤ tailF i t := fun i t ↦
    tsum_nonneg fun k ↦ by
      split_ifs
      · exact rayleighDensity_nonneg (hq i) (Nat.cast_nonneg k)
      · exact le_rfl
  have hprod_meas : Measurable (fun t : ℝ ↦ ∏ i : Fin M, tailF i t) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ (antitone_tailTerm (hq i)).measurable
  have hpt : ∀ t : ℝ, ENNReal.ofReal (∏ i : Fin M, tailF i t) = ∑' s : Fin M → ℕ, F s t := by
    intro t
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ htail_nn i t)]
    have h1 : ∀ i : Fin M, ENNReal.ofReal (tailF i t) =
        ∑' k : ℕ, ENNReal.ofReal
          (if t < lam i * (k : ℝ) then rayleighDensity (q i) (k : ℝ) else 0) := fun i ↦
      ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ by
          split_ifs
          · exact rayleighDensity_nonneg (hq i) (Nat.cast_nonneg k)
          · exact le_rfl)
        (summable_tailTerm (hq i))
    simp_rw [h1]
    rw [← ennreal_tsum_pi_prod]
    refine tsum_congr fun s ↦ ?_
    have hiff : t ∈ Set.Iio (m s) ↔ ∀ i : Fin M, t < lam i * (s i : ℝ) := by
      simp only [Set.mem_Iio, m, tupleMin_eq_inf' hne, Finset.lt_inf'_iff, Finset.mem_univ,
        forall_true_left]
    by_cases hall : ∀ i : Fin M, t < lam i * (s i : ℝ)
    · dsimp only [F]
      rw [Set.indicator_of_mem (hiff.mpr hall),
        ENNReal.ofReal_prod_of_nonneg fun i _ ↦ rayleighDensity_nonneg (hq i) (Nat.cast_nonneg _)]
      exact Finset.prod_congr rfl fun i _ ↦ by simp only [hall i, ↓reduceIte]
    · dsimp only [F]
      rw [Set.indicator_of_notMem (mt hiff.mp hall)]
      push Not at hall
      obtain ⟨j, hj⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp only [not_lt.mpr hj, ↓reduceIte, ENNReal.ofReal_zero]
  have hlint : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (∏ i : Fin M, tailF i t) =
      ENNReal.ofReal (∑' s : Fin M → ℕ, w s * m s) := by
    simp_rw [hpt]
    rw [lintegral_tsum (f := F) fun s ↦ (measurable_const.indicator measurableSet_Iio).aemeasurable]
    have hterm : ∀ s : Fin M → ℕ,
        ∫⁻ t in Set.Ioi (0 : ℝ), F s t = ENNReal.ofReal (w s * m s) := fun s ↦ by
      dsimp only [F]
      rw [lintegral_indicator measurableSet_Iio, lintegral_const,
        Measure.restrict_restrict measurableSet_Iio]
      have hinter : Set.Iio (m s) ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) (m s) := by
        ext t; simp [and_comm]
      rw [hinter, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ENNReal.ofReal_mul (hw_nn s)]
    simp_rw [hterm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun s ↦ mul_nonneg (hw_nn s) (hm_nn s))
      (summable_rayleighApproxTime_term hM hq fun i ↦ (hlam i).le)).symm
  have hint_eq := MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (Eventually.of_forall fun t ↦ Finset.prod_nonneg fun i _ ↦ htail_nn i t)
    hprod_meas.aestronglyMeasurable
  rw [hint_eq, hlint, ENNReal.toReal_ofReal (tsum_nonneg fun s ↦ mul_nonneg (hw_nn s) (hm_nn s))]

private lemma prod_exp_neg_sq_eq {M : ℕ} (q lam : Fin M → ℝ) (t : ℝ) :
    ∏ i : Fin M, Real.exp (-t ^ 2 / (2 * q i * (lam i) ^ 2)) =
      Real.exp (-((∑ i : Fin M, 1 / (q i * (lam i) ^ 2)) / 2) * t ^ 2) := by
  rw [← Real.exp_sum]
  congr 1
  rw [show -((∑ i : Fin M, 1 / (q i * (lam i) ^ 2)) / 2) * t ^ 2 =
    (∑ i : Fin M, 1 / (q i * (lam i) ^ 2)) * (-t ^ 2 / 2) by ring, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact integral of the product of $M \ge 1$ Rayleigh survival functions on $(0, \infty)$:
$$\int_0^\infty \prod_{i=1}^M e^{-t^2 / (2 q_i \lambda_i^2)}\,dt
  = \sqrt{\frac{\pi}{2}} \Bigl(\sum_{i=1}^M \frac{1}{q_i \lambda_i^2}\Bigr)^{-1/2}.$$ -/
theorem integral_prod_exp_neg_sq_eq {M : ℕ} (hM : 0 < M) {q lam : Fin M → ℝ}
    (hq : ∀ i, 0 < q i) (hlam : ∀ i, 0 < lam i) :
    ∫ t in Set.Ioi (0 : ℝ), ∏ i : Fin M, Real.exp (-t ^ 2 / (2 * q i * (lam i) ^ 2)) =
      Real.sqrt (Real.pi / 2) * (∑ i : Fin M, 1 / (q i * (lam i) ^ 2)) ^ (-(1 / 2 : ℝ)) := by
  set A : ℝ := ∑ i : Fin M, 1 / (q i * (lam i) ^ 2)
  have hA_pos : 0 < A := Finset.sum_pos
    (fun i _ ↦ by have := hq i; have := hlam i; positivity)
    ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  simp_rw [prod_exp_neg_sq_eq]
  rw [integral_gaussian_Ioi (A / 2)]
  have harg : Real.pi / (A / 2) = 4 * (Real.pi / 2) * A⁻¹ := by
    field_simp [hA_pos.ne']; ring
  rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    Real.sqrt_inv, Real.rpow_neg hA_pos.le, ← Real.sqrt_eq_rpow]
  ring

/-! ### 3. Uniform Multi-Sum Approximation and Asymptotic Formula -/

private lemma abs_tailSum_sub_exp_le_of_pos {q lam t : ℝ} (hq : 0 < q) (hlam : 0 < lam)
    (ht : 0 < t) :
    |(∑' k : ℕ, if t < lam * (k : ℝ) then rayleighDensity q (k : ℝ) else 0) -
        Real.exp (-t ^ 2 / (2 * q * lam ^ 2))| ≤
      (Set.Ioc 0 (lam * Real.sqrt q)).indicator (fun _ ↦ 9 / Real.sqrt q) t +
        rayleighDensity q (t / lam) := by
  set x : ℝ := t / lam
  set a : ℕ := ⌊x⌋₊ + 1
  have hx_nn : 0 ≤ x := div_nonneg ht.le hlam.le
  have hshift : (∑' k : ℕ, if t < lam * (k : ℝ) then rayleighDensity q (k : ℝ) else 0) =
      ∑' k : ℕ, rayleighDensity q ((a + k : ℕ) : ℝ) := by
    have hiff : ∀ k : ℕ, t < lam * (k : ℝ) ↔ a ≤ k := fun k ↦ by
      rw [← div_lt_iff₀' hlam, ← Nat.floor_lt hx_nn]
      dsimp only [a, x]; omega
    let g : ℕ → ℝ := fun k ↦ if a ≤ k then rayleighDensity q (k : ℝ) else 0
    have hg_sum : Summable g := (summable_tailTerm hq).congr fun k ↦ if_congr (hiff k) rfl rfl
    calc (∑' k : ℕ, if t < lam * (k : ℝ) then rayleighDensity q (k : ℝ) else 0)
        = ∑' k : ℕ, g k := tsum_congr fun k ↦ if_congr (hiff k) rfl rfl
      _ = (∑ k ∈ Finset.range a, g k) + ∑' k : ℕ, g (k + a) := (hg_sum.sum_add_tsum_nat_add a).symm
      _ = ∑' k : ℕ, rayleighDensity q ((a + k : ℕ) : ℝ) := by
          have hzero : ∑ k ∈ Finset.range a, g k = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by simp [g, not_le.mpr (Finset.mem_range.mp hk)]
          rw [hzero, zero_add]
          exact tsum_congr fun k ↦ by simp [g, Nat.le_add_left a k, Nat.add_comm]
  rw [hshift]
  have hxa : x < (a : ℝ) := by dsimp only [a]; push_cast; exact Nat.lt_floor_add_one x
  have hax1 : (a : ℝ) - x ≤ 1 := by dsimp only [a]; push_cast; linarith [Nat.floor_le hx_nn]
  have hexp_eq : Real.exp (-t ^ 2 / (2 * q * lam ^ 2)) = Real.exp (-x ^ 2 / (2 * q)) := by
    congr 1; dsimp only [x]; field_simp [hlam.ne']
  rw [hexp_eq]
  have hgap : Real.exp (-x ^ 2 / (2 * q)) - Real.exp (-(a : ℝ) ^ 2 / (2 * q)) =
      ∫ s in Set.Ioc x (a : ℝ), rayleighDensity q s :=
    (integral_rayleighDensity_Ioc_eq_sub_exp hq hxa.le).symm
  have hgap_nn : 0 ≤ ∫ s in Set.Ioc x (a : ℝ), rayleighDensity q s :=
    setIntegral_nonneg measurableSet_Ioc fun s hs ↦ rayleighDensity_nonneg hq (hx_nn.trans hs.1.le)
  by_cases hcase : Real.sqrt q ≤ x
  · have ha_ge : Real.sqrt q ≤ (a : ℝ) := hcase.trans hxa.le
    have hb := tailSum_bounds_of_sqrt_le hq ha_ge
    have hfa_le := rayleighDensity_antiOn_Ici hq hcase ha_ge hxa.le
    have hgap_le : ∫ s in Set.Ioc x (a : ℝ), rayleighDensity q s ≤ rayleighDensity q x := by
      have h1 := integral_Ioc_le_const (continuous_rayleighDensity q) hxa.le fun s hs ↦
        rayleighDensity_antiOn_Ici hq hcase (hcase.trans hs.1.le) hs.1.le
      have h2 := mul_le_mul_of_nonneg_right hax1 (rayleighDensity_nonneg hq hx_nn)
      linarith
    have hind_nn : 0 ≤ (Set.Ioc 0 (lam * Real.sqrt q)).indicator (fun _ ↦ 9 / Real.sqrt q) t :=
      Set.indicator_nonneg (fun _ _ ↦ by positivity) t
    have habs : |(∑' k : ℕ, rayleighDensity q ((a + k : ℕ) : ℝ)) - Real.exp (-x ^ 2 / (2 * q))| ≤
        rayleighDensity q x := by
      rw [abs_le]; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    exact habs.trans (le_add_of_nonneg_left hind_nn)
  · push Not at hcase
    have h1 := abs_le.mp (abs_tsum_rayleighDensity_sub_exp_le hq a)
    have hgap_le : ∫ s in Set.Ioc x (a : ℝ), rayleighDensity q s ≤ 3 / Real.sqrt q := by
      have hle := integral_Ioc_le_const (continuous_rayleighDensity q) hxa.le fun s hs ↦
        rayleighDensity_le_three_div_sqrt hq (hx_nn.trans hs.1.le)
      have h2 := mul_le_mul_of_nonneg_right hax1 (by positivity : 0 ≤ 3 / Real.sqrt q)
      linarith
    have h9eq : 9 / Real.sqrt q = 6 / Real.sqrt q + 3 / Real.sqrt q := by ring
    have habs : |(∑' k : ℕ, rayleighDensity q ((a + k : ℕ) : ℝ)) - Real.exp (-x ^ 2 / (2 * q))| ≤
        9 / Real.sqrt q := by
      rw [abs_le]; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have ht_lt : t < lam * Real.sqrt q := by rwa [div_lt_iff₀' hlam] at hcase
    rw [Set.indicator_of_mem (⟨ht, ht_lt.le⟩ : t ∈ Set.Ioc (0 : ℝ) (lam * Real.sqrt q))]
    exact habs.trans (le_add_of_nonneg_right (rayleighDensity_nonneg hq hx_nn))

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    {B : ℝ} (hB : 1 ≤ B) (hf : ∀ i ∈ s, |f i| ≤ B) (hg : ∀ i ∈ s, |g i| ≤ B) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ B ^ s.card * ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.card_insert_of_notMem ha]
    have hfa : |f a| ≤ B := hf a (Finset.mem_insert_self a s)
    have hga : |g a| ≤ B := hg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, |f i| ≤ B := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, |g i| ≤ B := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hprod_f : |∏ i ∈ s, f i| ≤ B ^ s.card := by
      clear ih ha hf hg hfa hga hgs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        rw [Finset.prod_insert hb, abs_mul, Finset.card_insert_of_notMem hb, pow_succ']
        exact mul_le_mul (hfs b (Finset.mem_insert_self b t))
          (iht fun i hi ↦ hfs i (Finset.mem_insert_of_mem hi)) (abs_nonneg _) (by linarith)
    have hih := ih hfs hgs
    have hB_pow : B ^ s.card ≤ B ^ (s.card + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hB
    calc |f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i|
        = |(f a - g a) * (∏ i ∈ s, f i) + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| := by ring_nf
      _ ≤ |(f a - g a) * (∏ i ∈ s, f i)| + |g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| :=
          abs_add_le _ _
      _ = |f a - g a| * |∏ i ∈ s, f i| + |g a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| := by
          rw [abs_mul, abs_mul]
      _ ≤ |f a - g a| * B ^ s.card + B * (B ^ s.card * ∑ i ∈ s, |f i - g i|) := by gcongr
      _ ≤ |f a - g a| * B ^ (s.card + 1) + B ^ (s.card + 1) * ∑ i ∈ s, |f i - g i| := by
          rw [← mul_assoc, ← pow_succ']; gcongr
      _ = B ^ (s.card + 1) * (|f a - g a| + ∑ i ∈ s, |f i - g i|) := by ring

private lemma integrableOn_rayleighDensity_div {q lam : ℝ} (hq : 0 < q) (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ ↦ rayleighDensity q (t / lam)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), rayleighDensity q (t / lam) = lam := by
  have hint : IntegrableOn (fun t : ℝ ↦ rayleighDensity q (t / lam)) (Set.Ioi 0) := by
    have hi := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / (2 * q * lam ^ 2)) (by positivity)
      (s := (1 : ℝ)) (by norm_num)).const_mul (1 / (q * lam))
    refine (hi.congr (Eventually.of_forall fun t ↦ ?_)).integrableOn
    dsimp only; rw [rayleighDensity_apply, Real.rpow_one]; field_simp [hq.ne', hlam.ne']
  refine ⟨hint, ?_⟩
  have hcomp_eq : (fun t : ℝ ↦ rayleighDensity q (t / lam)) =
      fun t : ℝ ↦ rayleighDensity q (lam⁻¹ * t) := funext fun t ↦ by rw [div_eq_inv_mul]
  rw [hcomp_eq]
  have hval := integral_comp_mul_left_Ioi (rayleighDensity q) 0 (inv_pos.mpr hlam)
  simp only [mul_zero, smul_eq_mul, inv_inv] at hval
  rw [hval, integral_rayleighDensity_Ioi_eq_one hq, mul_one]

/-- Uniform multi-dimensional Rayleigh sum-vs-integral bound: for $M \ge 1$ and positive
$\lambda_1, \dots, \lambda_M$, there exists $C \ge 0$ such that for all $q_1, \dots, q_M \ge 1$,
$$\Bigl\lvert \sum_{s \in \mathbb{N}^M} \Bigl(\prod_{i=1}^M Q_{q_i}(s_i)\Bigr)
  \min_{i=1}^M (\lambda_i s_i)
  - \sqrt{\frac{\pi}{2}} \Bigl(\sum_{i=1}^M \frac{1}{q_i \lambda_i^2}\Bigr)^{-1/2} \Bigr\rvert
  \le C.$$ -/
theorem abs_rayleighMultiSum_sub_mean_le {M : ℕ} (hM : 0 < M) {lam : Fin M → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : Fin M → ℝ}, (∀ i, 1 ≤ q i) →
      |∑' s : Fin M → ℕ,
          (∏ i : Fin M, rayleighDensity (q i) (s i : ℝ)) * tupleMin (fun i ↦ lam i * (s i : ℝ)) -
        Real.sqrt (Real.pi / 2) * (∑ i : Fin M, 1 / (q i * (lam i) ^ 2)) ^ (-(1 / 2 : ℝ))| ≤
          C := by
  refine ⟨(7 : ℝ) ^ M * ∑ i : Fin M, (10 * lam i),
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by linarith [hlam i]),
    fun {q} hq ↦ ?_⟩
  have hq0 : ∀ i, 0 < q i := fun i ↦ by linarith [hq i]
  rw [tsum_prod_rayleighDensity_mul_tupleMin_eq_integral hM hq0 hlam,
    ← integral_prod_exp_neg_sq_eq hM hq0 hlam]
  let tailF : Fin M → ℝ → ℝ := fun i t ↦
    ∑' k : ℕ, if t < lam i * (k : ℝ) then rayleighDensity (q i) (k : ℝ) else 0
  let expF : Fin M → ℝ → ℝ := fun i t ↦ Real.exp (-t ^ 2 / (2 * q i * (lam i) ^ 2))
  let domI : Fin M → ℝ → ℝ := fun i t ↦
    (Set.Ioc 0 (lam i * Real.sqrt (q i))).indicator (fun _ ↦ 9 / Real.sqrt (q i)) t +
      rayleighDensity (q i) (t / lam i)
  have hind_int : ∀ i, IntegrableOn
      ((Set.Ioc 0 (lam i * Real.sqrt (q i))).indicator (fun _ ↦ 9 / Real.sqrt (q i)))
      (Set.Ioi 0) := fun i ↦
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by simp [Real.volume_Ioc]))).integrableOn
  have hdomI_int : ∀ i, IntegrableOn (domI i) (Set.Ioi 0) := fun i ↦
    (hind_int i).add (integrableOn_rayleighDensity_div (hq0 i) (hlam i)).1
  have hdomI_val : ∀ i, ∫ t in Set.Ioi (0 : ℝ), domI i t = 10 * lam i := fun i ↦ by
    have h2 := integrableOn_rayleighDensity_div (hq0 i) (hlam i)
    rw [MeasureTheory.integral_add (hind_int i) h2.1, h2.2,
      MeasureTheory.setIntegral_indicator measurableSet_Ioc]
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 (lam i * Real.sqrt (q i)) =
        Set.Ioc 0 (lam i * Real.sqrt (q i)) := Set.inter_eq_right.mpr fun _ hx ↦ hx.1
    rw [hinter, setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal (by have := hlam i; positivity)]
    have hsq_ne : Real.sqrt (q i) ≠ 0 := (Real.sqrt_pos.mpr (hq0 i)).ne'
    field_simp [hsq_ne]; ring
  have htail_le7 : ∀ i t, 0 ≤ tailF i t ∧ tailF i t ≤ 7 := fun i t ↦ by
    refine ⟨tsum_nonneg fun k ↦ by
      split_ifs
      · exact rayleighDensity_nonneg (hq0 i) (Nat.cast_nonneg k)
      · exact le_rfl, ?_⟩
    have hle_tot : tailF i t ≤ ∑' k : ℕ, rayleighDensity (q i) (k : ℝ) :=
      (summable_tailTerm (hq0 i)).tsum_le_tsum (fun k ↦ by
        split_ifs
        · exact le_rfl
        · exact rayleighDensity_nonneg (hq0 i) (Nat.cast_nonneg k))
        (summable_rayleighDensity (hq0 i))
    have hdiv : 6 / Real.sqrt (q i) ≤ 6 := div_le_self (by norm_num) (Real.one_le_sqrt.mpr (hq i))
    linarith [tsum_rayleighDensity_le (hq0 i)]
  have hexp_le7 : ∀ i t, 0 ≤ expF i t ∧ expF i t ≤ 7 := fun i t ↦ by
    refine ⟨(Real.exp_pos _).le, ?_⟩
    have hle1 : expF i t ≤ 1 := by
      dsimp only [expF]
      rw [show -t ^ 2 / (2 * q i * (lam i) ^ 2) = -(t ^ 2 / (2 * q i * (lam i) ^ 2)) by ring,
        Real.exp_neg, inv_le_one_iff₀]
      exact Or.inr (Real.one_le_exp (by have := hq0 i; positivity))
    linarith
  have hprod_exp_int : IntegrableOn (fun t : ℝ ↦ ∏ i : Fin M, expF i t) (Set.Ioi 0) := by
    have hA_pos : 0 < ∑ i : Fin M, 1 / (q i * (lam i) ^ 2) := Finset.sum_pos
      (fun i _ ↦ by have := hq0 i; have := hlam i; positivity) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    have hcongr : (fun t : ℝ ↦ ∏ i : Fin M, expF i t) =
        fun t : ℝ ↦ Real.exp (-((∑ i : Fin M, 1 / (q i * (lam i) ^ 2)) / 2) * t ^ 2) :=
      funext fun t ↦ prod_exp_neg_sq_eq q lam t
    rw [hcongr]
    exact (integrable_exp_neg_mul_sq (by positivity)).integrableOn
  have hdom_all_int : IntegrableOn (fun t : ℝ ↦ (7 : ℝ) ^ M * ∑ i : Fin M, domI i t)
      (Set.Ioi 0) :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hdomI_int i).const_mul ((7 : ℝ) ^ M)
  have hpt_diff : ∀ t ∈ Set.Ioi (0 : ℝ),
      |(∏ i : Fin M, tailF i t) - (∏ i : Fin M, expF i t)| ≤
        (7 : ℝ) ^ M * ∑ i : Fin M, domI i t := fun t ht ↦ by
    have htel := abs_prod_sub_prod_le Finset.univ (f := fun i ↦ tailF i t)
      (g := fun i ↦ expF i t) (B := 7) (by norm_num)
      (fun i _ ↦ by rw [abs_of_nonneg (htail_le7 i t).1]; exact (htail_le7 i t).2)
      (fun i _ ↦ by rw [abs_of_nonneg (hexp_le7 i t).1]; exact (hexp_le7 i t).2)
    rw [Finset.card_univ, Fintype.card_fin] at htel
    exact htel.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ abs_tailSum_sub_exp_le_of_pos (hq0 i) (hlam i) ht)
      (by positivity))
  have hprod_tail_meas : AEStronglyMeasurable (fun t : ℝ ↦ ∏ i : Fin M, tailF i t)
      (volume.restrict (Set.Ioi 0)) :=
    (Finset.measurable_prod Finset.univ fun i _ ↦
      (antitone_tailTerm (hq0 i)).measurable).aestronglyMeasurable
  have hprod_tail_int : IntegrableOn (fun t : ℝ ↦ ∏ i : Fin M, tailF i t) (Set.Ioi 0) := by
    refine (hprod_exp_int.add hdom_all_int).mono' hprod_tail_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (htail_le7 i t).1)]
    dsimp only [Pi.add_apply]
    linarith [(abs_le.mp (hpt_diff t ht)).2]
  rw [← MeasureTheory.integral_sub hprod_tail_int hprod_exp_int]
  calc |∫ t in Set.Ioi (0 : ℝ), ((∏ i : Fin M, tailF i t) - (∏ i : Fin M, expF i t))|
      ≤ ∫ t in Set.Ioi (0 : ℝ), |(∏ i : Fin M, tailF i t) - (∏ i : Fin M, expF i t)| :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), (7 : ℝ) ^ M * ∑ i : Fin M, domI i t :=
        setIntegral_mono_on (hprod_tail_int.sub hprod_exp_int).abs hdom_all_int
          measurableSet_Ioi hpt_diff
    _ = (7 : ℝ) ^ M * ∑ i : Fin M, ∫ t in Set.Ioi (0 : ℝ), domI i t := by
        rw [MeasureTheory.integral_const_mul,
          integral_finsetSum Finset.univ fun i _ ↦ hdomI_int i]
    _ = (7 : ℝ) ^ M * ∑ i : Fin M, (10 * lam i) := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ hdomI_val i

private lemma sum_sub_one_div_sq_pos {M : ℕ} (hM : 0 < M) {d : Fin M → ℕ} {lam : Fin M → ℝ}
    (hd : ∀ i, 2 ≤ d i) (hlam : ∀ i, 0 < lam i) :
    0 < ∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2 :=
  Finset.sum_pos (fun i _ ↦ by
    have hdi : (1 : ℝ) < (d i : ℝ) := by exact_mod_cast (by have := hd i; omega : 1 < d i)
    exact div_pos (sub_pos.mpr hdi) (sq_pos_of_pos (hlam i)))
    ⟨⟨0, hM⟩, Finset.mem_univ _⟩

/-- Non-triviality of `divisibleAtTop d` whenever every $d_i \ge 1$. -/
theorem neBot_divisibleAtTop {M : ℕ} {d : Fin M → ℕ} (hd : ∀ i, 1 ≤ d i) :
    NeBot (divisibleAtTop d) := by
  rw [divisibleAtTop_def, Filter.inf_principal_neBot_iff]
  intro S hS
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hS
  let L : ℕ := Finset.univ.lcm d
  have hL_pos : 0 < L := Nat.pos_of_ne_zero fun h0 ↦ by
    obtain ⟨i, _, hi⟩ := (Finset.lcm_eq_zero_iff (s := Finset.univ) (f := d)).mp h0
    exact absurd hi (by have := hd i; omega)
  exact ⟨(N + 1) * L, hN _ (by nlinarith), Nat.mul_pos (Nat.succ_pos N) hL_pos,
    fun i ↦ dvd_mul_of_dvd_right (Finset.dvd_lcm (Finset.mem_univ i)) (N + 1)⟩

/-- Nonnegativity of $T_{d, \lambda}(n)$ whenever $d_i \ge 2$ and $\lambda_i \ge 0$ for all $i$. -/
theorem rayleighApproxTime_nonneg {M : ℕ} {d : Fin M → ℕ} {lam : Fin M → ℝ}
    (hd : ∀ i, 2 ≤ d i) (hlam : ∀ i, 0 ≤ lam i) (n : ℕ) :
    0 ≤ rayleighApproxTime d lam n := by
  rw [rayleighApproxTime_def]
  refine tsum_nonneg fun s ↦ ?_
  by_cases hM : M = 0
  · subst hM
    have hne : ¬ (Finset.univ : Finset (Fin 0)).Nonempty := by simp
    have hmin0 : tupleMin (fun i : Fin 0 ↦ lam i * (s i : ℝ)) = 0 := dite_eq_right hne
    rw [hmin0, mul_zero]
  · have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hM⟩, Finset.mem_univ _⟩
    have hmin_nn : 0 ≤ tupleMin (fun i ↦ lam i * (s i : ℝ)) := by
      rw [tupleMin_eq_inf' hne]
      exact Finset.le_inf' hne _ fun i _ ↦ mul_nonneg (hlam i) (Nat.cast_nonneg (s i))
    refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) hmin_nn
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [effParam_apply, rayleighDensity_apply]
    · have hdi : (1 : ℝ) < (d i : ℝ) := by exact_mod_cast (by have := hd i; omega : 1 < d i)
      exact rayleighDensity_nonneg
        (by rw [effParam_apply]; exact div_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr hdi))
        (Nat.cast_nonneg (s i))

/-- Explicit finite-$n$ bound for the Rayleigh-approximated multi-sum: for $M \ge 1$,
$d_i \ge 2$, and $\lambda_i > 0$, there exists $C \ge 0$ such that for all $n \in \mathbb{N}$
with $d_i - 1 \le n$ for every $i$,
$$\Bigl\lvert T_{d, \lambda}(n) - \sqrt{\frac{\pi n}{2}}
  \Bigl(\sum_{i=1}^M \frac{d_i - 1}{\lambda_i^2}\Bigr)^{-1/2} \Bigr\rvert \le C.$$ -/
theorem rayleighApproxTime_sub_asymptotic_bound {M : ℕ} (hM : 0 < M) {d : Fin M → ℕ}
    {lam : Fin M → ℝ} (hd : ∀ i, 2 ≤ d i) (hlam : ∀ i, 0 < lam i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (∀ i, d i - 1 ≤ n) →
      |rayleighApproxTime d lam n -
        Real.sqrt (Real.pi * (n : ℝ) / 2) *
          (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ))| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := abs_rayleighMultiSum_sub_mean_le hM hlam
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have h0 := hn ⟨0, hM⟩; have hd0 := hd ⟨0, hM⟩
    exact_mod_cast (by omega : 0 < n)
  have hq1 : ∀ i, 1 ≤ effParam n (d i) := fun i ↦ by
    rw [effParam_apply]
    have hdi : (0 : ℝ) < (d i : ℝ) - 1 := by
      have : (1 : ℝ) < (d i : ℝ) := by exact_mod_cast (by have := hd i; omega : 1 < d i)
      linarith
    rw [one_le_div hdi]
    have hle : ((d i - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (hn i)
    rwa [Nat.cast_sub (by have := hd i; omega), Nat.cast_one] at hle
  have hS_pos := sum_sub_one_div_sq_pos hM hd hlam
  have hmean_eq :
      Real.sqrt (Real.pi / 2) *
          (∑ i : Fin M, 1 / (effParam n (d i) * (lam i) ^ 2)) ^ (-(1 / 2 : ℝ)) =
        Real.sqrt (Real.pi * (n : ℝ) / 2) *
          (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ)) := by
    have hsum_eq : ∑ i : Fin M, 1 / (effParam n (d i) * (lam i) ^ 2) =
        (n : ℝ)⁻¹ * ∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [effParam_apply]
      have hdi_ne : (d i : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < (d i : ℝ) := by exact_mod_cast (by have := hd i; omega : 1 < d i)
        linarith
      field_simp [hn_pos.ne', hdi_ne, (hlam i).ne']
    rw [hsum_eq, Real.mul_rpow (inv_nonneg.mpr hn_pos.le) hS_pos.le,
      Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le, inv_inv, ← Real.sqrt_eq_rpow,
      ← mul_assoc, ← Real.sqrt_mul (by positivity)]
    congr 2; ring
  rw [rayleighApproxTime_def, ← hmean_eq]
  exact hbd hq1

/-- Asymptotic $O(1)$ error bound for $T_{d, \lambda}(n)$ along `atTop`:
$$T_{d, \lambda}(n) - \sqrt{\frac{\pi n}{2}}
  \Bigl(\sum_{i=1}^M \frac{d_i - 1}{\lambda_i^2}\Bigr)^{-1/2} = O(1)$$
as $n \to \infty$ for $M \ge 1$, $d_i \ge 2$, and $\lambda_i > 0$. -/
theorem rayleighApproxTime_sub_isBigO_one {M : ℕ} (hM : 0 < M) {d : Fin M → ℕ}
    {lam : Fin M → ℝ} (hd : ∀ i, 2 ≤ d i) (hlam : ∀ i, 0 < lam i) :
    (fun n : ℕ ↦ rayleighApproxTime d lam n -
      Real.sqrt (Real.pi * (n : ℝ) / 2) *
        (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ))) =O[atTop]
      (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨C, _, hbd⟩ := rayleighApproxTime_sub_asymptotic_bound hM hd hlam
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (Finset.univ.sup fun i : Fin M ↦ d i - 1)] with n hn
  rw [Real.norm_eq_abs, norm_one, mul_one]
  exact hbd n fun i ↦
    le_trans (Finset.le_sup (f := fun j : Fin M ↦ d j - 1) (Finset.mem_univ i)) hn

/-- Asymptotic $O(1)$ error bound for $T_{d, \lambda}(n)$ along `divisibleAtTop d`. -/
theorem rayleighApproxTime_sub_isBigO_one_divisibleAtTop {M : ℕ} (hM : 0 < M) {d : Fin M → ℕ}
    {lam : Fin M → ℝ} (hd : ∀ i, 2 ≤ d i) (hlam : ∀ i, 0 < lam i) :
    (fun n : ℕ ↦ rayleighApproxTime d lam n -
      Real.sqrt (Real.pi * (n : ℝ) / 2) *
        (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ))) =O[divisibleAtTop d]
      (fun _ ↦ (1 : ℝ)) :=
  (rayleighApproxTime_sub_isBigO_one hM hd hlam).mono inf_le_left

/-- Asymptotic equivalence
$$T_{d, \lambda}(n) \sim \sqrt{\frac{\pi n}{2}}
  \Bigl(\sum_{i=1}^M \frac{d_i - 1}{\lambda_i^2}\Bigr)^{-1/2}$$
as $n \to \infty$ for $M \ge 1$, $d_i \ge 2$, and $\lambda_i > 0$. -/
theorem rayleighApproxTime_isEquivalent {M : ℕ} (hM : 0 < M) {d : Fin M → ℕ}
    {lam : Fin M → ℝ} (hd : ∀ i, 2 ≤ d i) (hlam : ∀ i, 0 < lam i) :
    rayleighApproxTime d lam ~[atTop]
      (fun n : ℕ ↦ Real.sqrt (Real.pi * (n : ℝ) / 2) *
        (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ))) := by
  change (fun n : ℕ ↦ rayleighApproxTime d lam n -
    Real.sqrt (Real.pi * (n : ℝ) / 2) *
      (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ))) =o[atTop]
    (fun n : ℕ ↦ Real.sqrt (Real.pi * (n : ℝ) / 2) *
      (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ)))
  have hO := rayleighApproxTime_sub_isBigO_one hM hd hlam
  have hconst_pos : 0 < Real.sqrt (Real.pi / 2) *
      (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ)) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity))
      (Real.rpow_pos_of_pos (sum_sub_one_div_sq_pos hM hd hlam) _)
  have htend : Tendsto (fun n : ℕ ↦
      Real.sqrt (Real.pi * (n : ℝ) / 2) *
        (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ))) atTop atTop := by
    have hsqrt_top := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine (hsqrt_top.const_mul_atTop hconst_pos).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [show Real.pi * (n : ℝ) / 2 = (Real.pi / 2) * (n : ℝ) by ring,
      Real.sqrt_mul (by positivity)]
    ring
  exact hO.trans_isLittleO
    (Asymptotics.isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp htend)))

/-- Asymptotic equivalence for $T_{d, \lambda}(n)$ along `divisibleAtTop d`. -/
theorem rayleighApproxTime_isEquivalent_divisibleAtTop {M : ℕ} (hM : 0 < M) {d : Fin M → ℕ}
    {lam : Fin M → ℝ} (hd : ∀ i, 2 ≤ d i) (hlam : ∀ i, 0 < lam i) :
    rayleighApproxTime d lam ~[divisibleAtTop d]
      (fun n : ℕ ↦ Real.sqrt (Real.pi * (n : ℝ) / 2) *
        (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ))) :=
  (rayleighApproxTime_isEquivalent hM hd hlam).mono inf_le_left

/-- Order bound $T_{d, \lambda}(n) = O(\sqrt{n})$ as $n \to \infty$ for $M \ge 1$, $d_i \ge 2$,
and $\lambda_i > 0$. -/
theorem rayleighApproxTime_isBigO_sqrt {M : ℕ} (hM : 0 < M) {d : Fin M → ℕ}
    {lam : Fin M → ℝ} (hd : ∀ i, 2 ≤ d i) (hlam : ∀ i, 0 < lam i) :
    rayleighApproxTime d lam =O[atTop] (fun n : ℕ ↦ Real.sqrt (n : ℝ)) := by
  have heq := (rayleighApproxTime_isEquivalent hM hd hlam).isBigO
  let c : ℝ := Real.sqrt (Real.pi / 2) *
    (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ))
  have hlead : (fun n : ℕ ↦ Real.sqrt (Real.pi * (n : ℝ) / 2) *
      (∑ i : Fin M, ((d i : ℝ) - 1) / (lam i) ^ 2) ^ (-(1 / 2 : ℝ))) =O[atTop]
      (fun n : ℕ ↦ Real.sqrt (n : ℝ)) := by
    refine (Asymptotics.isBigO_const_mul_self c _ atTop).congr'
      (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
    dsimp only [c]
    rw [show Real.pi * (n : ℝ) / 2 = (Real.pi / 2) * (n : ℝ) by ring,
      Real.sqrt_mul (by positivity)]
    ring
  exact heq.trans hlead

end Papers.arxiv_2506_12844
