module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bart Rosenzweig and Jonathan Stanfill,
"An elementary approach to integral inequalities involving higher order derivatives",
arXiv:2509.14513 (v1), https://arxiv.org/abs/2509.14513. Original paper copyright (c) 2025
Bart Rosenzweig, Jonathan Stanfill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_14513.BoundaryDistBesselRefinements

import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexample to the Unguarded Distance-to-Boundary Bessel Inequality

This file formalizes the lower bound `3 < λ_{2, 1, 0, 1}` on the first positive zero of the
Robin-type Bessel function `G_{2, 1, 0}` and constructs an explicit smooth compactly supported
test function `f ∈ C_c^∞((0, 2))` showing that Eq. `\label{4.20a}` (line 828) of Rosenzweig
and Stanfill (`arXiv:2509.14513v1`) fails without the non-oscillation condition
`0 < 1 - γ + (2 + μ - γ) * ν`.

## Main declarations

* `three_lt_firstBesselRobinZero_two_one_zero`: lower bound `3 < λ_{2, 1, 0, 1}` at
  `(γ, μ, ν) = (2, 1, 0)` where `1 - γ + (2 + μ - γ) * ν = -1 ≤ 0`.
* `exists_counterexample_boundaryDist_bessel_ineq`: explicit smooth compactly supported
  counterexample on `(0, 2)` at `(γ, μ, ν) = (2, 1, 0)` satisfying `0 ≤ ν < |1 - γ| / (2 + μ - γ)`
  and `0 < 2 + μ - γ` while strictly violating Eq. `\label{4.20a}`.

## Source correspondence

* `RS-Factorizations1D.tex` (`arXiv:2509.14513v1`):
  * Example `\label{ex4.3}`, Eq. `\label{4.20a}` (line 828) and line 838
    (`three_lt_firstBesselRobinZero_two_one_zero`, `exists_counterexample_boundaryDist_bessel_ineq`)
-/

public section

open scoped ContDiff Topology

namespace Papers.arxiv_2509_14513

open MeasureTheory Real

/-! ### Lower bound `3 < λ_{2, 1, 0, 1}` and counterexample to unguarded Eq. `(4.20a)` -/

private lemma continuousOn_besselRobinFunc_pos (γ μ ν : ℝ) :
    ContinuousOn (besselRobinFunc γ μ ν) (Set.Ioi 0) := by
  refine ContinuousOn.congr ?_ (fun _ hz ↦ besselRobinFunc_eq_sub_besselJ_add_one γ μ ν hz)
  exact (continuousOn_const.mul (Real.contDiffOn_besselJ ν).continuousOn).sub
    ((continuousOn_const.mul continuousOn_id).mul
      (Real.contDiffOn_besselJ (ν + 1)).continuousOn)

private lemma summable_subseq_of_strictMono {g : ℕ → ℝ} (hg : Summable g)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) : Summable (fun k ↦ g (σ k)) := by
  refine Summable.of_abs (summable_of_sum_range_le (fun _ ↦ abs_nonneg _)
    (c := ∑' n : ℕ, |g n|) fun N ↦ ?_)
  have h_eq : ∑ k ∈ Finset.range N, |g (σ k)| =
      ∑ i ∈ (Finset.range N).image σ, |g i| :=
    (Finset.sum_image (f := fun i ↦ |g i|) (g := σ)
      (fun _ _ _ _ hab ↦ hσ.injective hab)).symm
  rw [h_eq]
  exact hg.abs.sum_le_tsum ((Finset.range N).image σ) (fun _ _ ↦ abs_nonneg _)

private lemma tsum_eq_tsum_even_add_odd {g : ℕ → ℝ} (hg : Summable g) :
    ∑' k : ℕ, g k = ∑' k : ℕ, (g (2 * k) + g (2 * k + 1)) := by
  have hse : Summable (fun k ↦ g (2 * k)) :=
    summable_subseq_of_strictMono hg fun _ _ hab ↦ by omega
  have hso : Summable (fun k ↦ g (2 * k + 1)) :=
    summable_subseq_of_strictMono hg fun _ _ hab ↦ by omega
  have hpartial : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (g (2 * k) + g (2 * k + 1)) = ∑ i ∈ Finset.range (2 * N), g i := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
  have ht1 := (hse.add hso).hasSum.tendsto_sum_nat
  have h2N : Filter.Tendsto (fun N : ℕ ↦ 2 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have ht2 := hg.hasSum.tendsto_sum_nat.comp h2N
  have hfun : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (g (2 * k) + g (2 * k + 1))) =
      (fun n ↦ ∑ i ∈ Finset.range n, g i) ∘ (fun N ↦ 2 * N) := funext hpartial
  have ht2' : Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (g (2 * k) + g (2 * k + 1)))
      Filter.atTop (nhds (∑' k : ℕ, g k)) := by
    rw [hfun]
    exact ht2
  exact tendsto_nhds_unique ht2' ht1

private lemma besselJ_natCast_partial_sum_le (n : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz3 : z ≤ 3) :
    ∑ j ∈ Finset.range 4,
      (-1 : ℝ) ^ j * (z / 2) ^ (2 * j + n) / (j.factorial * (j + n).factorial) ≤
      Real.besselJ (n : ℝ) z := by
  let t : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * (z / 2) ^ (2 * j + n) / (j.factorial * (j + n).factorial)
  have hsum : HasSum t (Real.besselJ (n : ℝ) z) := Real.hasSum_besselJ_natCast n z
  have htail_nn : 0 ≤ ∑' k : ℕ, (t (2 * (k + 2)) + t (2 * (k + 2) + 1)) := by
    refine tsum_nonneg fun k ↦ ?_
    dsimp only [t]
    set m := 2 * (k + 2)
    have hpow : (z / 2) ^ (2 * (m + 1) + n) = (z / 2) ^ (2 * m + n) * (z / 2) ^ 2 := by
      rw [← pow_add]; congr 1; ring
    have heven : (-1 : ℝ) ^ m = 1 := Even.neg_one_pow (even_two_mul (k + 2))
    have hodd : (-1 : ℝ) ^ (m + 1) = -1 := by rw [pow_succ, heven]; ring
    have hm1 : (m.factorial : ℝ) ≠ 0 := by positivity
    have hm2 : ((m + n).factorial : ℝ) ≠ 0 := by positivity
    have hm3 : ((m + 1 : ℝ)) ≠ 0 := by positivity
    have hm4 : ((m + 1 + n : ℝ)) ≠ 0 := by positivity
    have hpair :
        (1 : ℝ) * (z / 2) ^ (2 * m + n) / (m.factorial * (m + n).factorial) +
          (-1 : ℝ) * ((z / 2) ^ (2 * m + n) * (z / 2) ^ 2) /
            ((m + 1).factorial * (m + 1 + n).factorial) =
        ((z / 2) ^ (2 * m + n) / (m.factorial * (m + n).factorial)) *
          (1 - (z / 2) ^ 2 / (((m : ℝ) + 1) * ((m : ℝ) + 1 + n))) := by
      rw [Nat.factorial_succ m, show m + 1 + n = (m + n) + 1 by omega,
        Nat.factorial_succ (m + n)]
      push_cast
      field_simp [hm1, hm2, hm3, hm4]
      ring
    rw [heven, hodd, hpow, hpair]
    refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
    have hm_ge : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hz_sq : (z / 2) ^ 2 ≤ 9 / 4 := by nlinarith
    have hden : 25 ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1 + n) := by nlinarith
    rw [div_le_one (by linarith)]
    linarith
  have hsplit := hsum.summable.sum_add_tsum_nat_add 4
  rw [hsum.tsum_eq] at hsplit
  have htail_eq : ∑' k : ℕ, t (k + 4) =
      ∑' k : ℕ, (t (2 * (k + 2)) + t (2 * (k + 2) + 1)) := by
    have hg4 : Summable (fun k ↦ t (k + 4)) :=
      summable_subseq_of_strictMono hsum.summable fun _ _ hab ↦ by omega
    rw [tsum_eq_tsum_even_add_odd hg4]
    refine tsum_congr fun k ↦ ?_
    congr 2
  linarith

private lemma besselJ_zero_ge_poly {z : ℝ} (hz0 : 0 ≤ z) (hz3 : z ≤ 3) :
    1 - z ^ 2 / 4 + z ^ 4 / 64 - z ^ 6 / 2304 ≤ Real.besselJ 0 z := by
  have h := besselJ_natCast_partial_sum_le 0 hz0 hz3
  rw [Nat.cast_zero] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  have h_id : (0 : ℝ) + (-1) ^ 0 * (z / 2) ^ (2 * 0 + 0) / (1 * (0 + 0).factorial) +
      (-1) ^ 1 * (z / 2) ^ (2 * 1 + 0) / (1 * (1 + 0).factorial) +
      (-1) ^ 2 * (z / 2) ^ (2 * 2 + 0) / ((1 + 1) * (2 + 0).factorial) +
      (-1) ^ 3 * (z / 2) ^ (2 * 3 + 0) / ((2 + 1) * 2 * (3 + 0).factorial) =
      1 - z ^ 2 / 4 + z ^ 4 / 64 - z ^ 6 / 2304 := by
    norm_num [Nat.factorial]
    ring
  linarith

private lemma besselJ_one_ge_poly {z : ℝ} (hz0 : 0 ≤ z) (hz3 : z ≤ 3) :
    z / 2 - z ^ 3 / 16 + z ^ 5 / 384 - z ^ 7 / 18432 ≤ Real.besselJ 1 z := by
  have h := besselJ_natCast_partial_sum_le 1 hz0 hz3
  rw [Nat.cast_one] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  have h_id : (0 : ℝ) + (-1) ^ 0 * (z / 2) ^ (2 * 0 + 1) / (1 * (0 + 1).factorial) +
      (-1) ^ 1 * (z / 2) ^ (2 * 1 + 1) / (1 * (1 + 1).factorial) +
      (-1) ^ 2 * (z / 2) ^ (2 * 2 + 1) / ((1 + 1) * (2 + 1).factorial) +
      (-1) ^ 3 * (z / 2) ^ (2 * 3 + 1) / ((2 + 1) * 2 * (3 + 1).factorial) =
      z / 2 - z ^ 3 / 16 + z ^ 5 / 384 - z ^ 7 / 18432 := by
    norm_num [Nat.factorial]
    ring
  linarith

private lemma besselRobinFunc_two_one_zero_neg_of_mem_Ioc {z : ℝ} (hz : z ∈ Set.Ioc 0 3) :
    besselRobinFunc 2 1 0 z < 0 := by
  have h0 := besselJ_zero_ge_poly hz.1.le hz.2
  have h1 := besselJ_one_ge_poly hz.1.le hz.2
  rw [besselRobinFunc_def, Real.deriv_besselJ_zero_eq_neg_besselJ_one]
  have hz_sq_le : z ^ 2 ≤ 9 := by nlinarith [hz.1, hz.2]
  have hpoly : 0 < (1 - z ^ 2 / 4 + z ^ 4 / 64 - z ^ 6 / 2304) +
      z * (z / 2 - z ^ 3 / 16 + z ^ 5 / 384 - z ^ 7 / 18432) := by
    have heq : (1 - z ^ 2 / 4 + z ^ 4 / 64 - z ^ 6 / 2304) +
        z * (z / 2 - z ^ 3 / 16 + z ^ 5 / 384 - z ^ 7 / 18432) =
      1 + z ^ 2 / 4 - 3 * z ^ 4 / 64 + 5 * z ^ 6 / 2304 - z ^ 8 / 18432 := by ring
    rw [heq]
    by_cases hu : z ^ 2 ≤ 1
    · have h4 : z ^ 4 ≤ 1 := by nlinarith [sq_nonneg z]
      have h8 : z ^ 8 ≤ z ^ 6 := by
        have h6_nn : 0 ≤ z ^ 6 := by positivity
        have : z ^ 8 = z ^ 6 * z ^ 2 := by ring
        nlinarith
      have h6 : 0 ≤ z ^ 6 := by positivity
      linarith [sq_nonneg z]
    · push Not at hu
      set u := z ^ 2
      have hfac : 0 ≤ (9 - u) * (u ^ 3 - 31 * u ^ 2 + 585 * u + 657) := by
        refine mul_nonneg (by linarith) ?_
        have hsq : u ^ 3 - 31 * u ^ 2 + 585 * u + 657 =
            u * (u - 31 / 2) ^ 2 + (1379 / 4) * u + 657 := by ring
        nlinarith [sq_nonneg (u - 31 / 2)]
      have hid : 1 + z ^ 2 / 4 - 3 * z ^ 4 / 64 + 5 * z ^ 6 / 2304 - z ^ 8 / 18432 =
          12519 / 18432 + (9 - u) * (u ^ 3 - 31 * u ^ 2 + 585 * u + 657) / 18432 := by
        dsimp only [u]; ring
      linarith
  nlinarith [hz.1]

private lemma besselJ_zero_neg_of_mem_Ioo {r : ℝ}
    (hr : r ∈ Set.Ioo (Real.besselJOrderZero 0 1) (Real.besselJOrderZero 0 2)) :
    Real.besselJ 0 r < 0 := by
  set j₁ := Real.besselJOrderZero 0 1
  set j₂ := Real.besselJOrderZero 0 2
  have hj₁_pos : 0 < j₁ := Real.besselJOrderZero_pos (by norm_num) le_rfl
  have hj₁_zero : Real.besselJ 0 j₁ = 0 := Real.besselJ_besselJOrderZero (by norm_num) le_rfl
  have hderiv_le : deriv (Real.besselJ 0) j₁ ≤ 0 := by
    refine le_of_tendsto
      (hasDerivAt_iff_tendsto_slope_left_right.mp
        (Real.hasDerivAt_besselJ 0 hj₁_pos).differentiableAt.hasDerivAt).1 ?_
    filter_upwards [Ioo_mem_nhdsLT hj₁_pos] with x hx
    rw [slope_def_field, hj₁_zero, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos
      (besselJ_pos_of_mem_Ioo_first_zero (by norm_num) hx).le (sub_nonpos.mpr hx.2.le)
  have hderiv_lt : deriv (Real.besselJ 0) j₁ < 0 :=
    lt_of_le_of_ne hderiv_le (Real.deriv_besselJ_besselJOrderZero_ne_zero (by norm_num) le_rfl)
  have hright := (hasDerivAt_iff_tendsto_slope_left_right.mp
    (Real.hasDerivAt_besselJ 0 hj₁_pos).differentiableAt.hasDerivAt).2
  have hev_neg : ∀ᶠ x in 𝓝[>] j₁, Real.besselJ 0 x < 0 := by
    filter_upwards [hright.eventually (gt_mem_nhds hderiv_lt),
      self_mem_nhdsWithin] with x hx_sl hx_gt
    have hx_sub : 0 < x - j₁ := sub_pos.mpr (Set.mem_Ioi.mp hx_gt)
    have hlt0 : slope (Real.besselJ 0) j₁ x < 0 := hx_sl
    rw [slope_def_field, hj₁_zero, sub_zero, div_lt_iff₀ hx_sub, zero_mul] at hlt0
    exact hlt0
  obtain ⟨c, hc_neg, hc_mem⟩ :=
    (hev_neg.and (Ioo_mem_nhdsGT hr.1)).exists
  have hne : ∀ x ∈ Set.Ioo j₁ j₂, Real.besselJ 0 x ≠ 0 := by
    intro x hx hx0
    obtain ⟨m, hm1, rfl⟩ :=
      (Real.besselJ_eq_zero_iff_exists_besselJOrderZero (by norm_num)
        (hj₁_pos.trans hx.1)).mp hx0
    have hlt1 : 1 < m := (Real.strictMono_besselJOrderZero (by norm_num)).lt_iff_lt.mp hx.1
    have hle2 : Real.besselJOrderZero 0 2 ≤ Real.besselJOrderZero 0 m :=
      (Real.strictMono_besselJOrderZero (by norm_num)).monotone (by omega)
    linarith [hx.2]
  by_contra! hr_nonneg
  have hcont : ContinuousOn (Real.besselJ 0) (Set.Ioo j₁ j₂) :=
    (Real.contDiffOn_besselJ 0).continuousOn.mono fun _ hx ↦ hj₁_pos.trans hx.1
  obtain ⟨w, hw_mem, hw0⟩ := isPreconnected_Ioo.intermediate_value
    ⟨hc_mem.1, hc_mem.2.trans hr.2⟩ hr hcont ⟨hc_neg.le, hr_nonneg⟩
  exact hne w hw_mem hw0

/-- Lower bound `3 < firstBesselRobinZero 2 1 0` (at `(γ, μ, ν) = (2, 1, 0)` where
`1 - γ + (2 + μ - γ) * ν = -1 ≤ 0`). -/
theorem three_lt_firstBesselRobinZero_two_one_zero :
    3 < firstBesselRobinZero 2 1 0 := by
  set S : Set ℝ := {z : ℝ | 0 < z ∧ besselRobinFunc 2 1 0 z = 0}
  set j₁₁ := Real.besselJOrderZero 1 1
  have hj₁₁_pos : 0 < j₁₁ := Real.besselJOrderZero_pos (by norm_num) le_rfl
  have hint := Real.besselJOrderZero_lt_add_one_lt_succ (by norm_num : (-1 : ℝ) < 0) le_rfl
  rw [zero_add] at hint
  have hJ0_neg : Real.besselJ 0 j₁₁ < 0 := besselJ_zero_neg_of_mem_Ioo hint
  have hJ1_zero : Real.besselJ 1 j₁₁ = 0 := Real.besselJ_besselJOrderZero (by norm_num) le_rfl
  have hG_pos : 0 < besselRobinFunc 2 1 0 j₁₁ := by
    rw [besselRobinFunc_def, Real.deriv_besselJ_zero_eq_neg_besselJ_one, hJ1_zero]
    linarith
  have hG3_neg : besselRobinFunc 2 1 0 3 < 0 :=
    besselRobinFunc_two_one_zero_neg_of_mem_Ioc ⟨by norm_num, le_rfl⟩
  have h3_lt_j₁₁ : 3 < j₁₁ := by
    by_contra! hle
    have hlt := besselRobinFunc_two_one_zero_neg_of_mem_Ioc ⟨hj₁₁_pos, hle⟩
    linarith
  have hcont : ContinuousOn (besselRobinFunc 2 1 0) (Set.Icc 3 j₁₁) :=
    (continuousOn_besselRobinFunc_pos 2 1 0).mono fun _ hz ↦ by
      simp only [Set.mem_Ioi]
      linarith [hz.1]
  obtain ⟨z₁, hz₁_mem, hz₁_zero⟩ :=
    intermediate_value_Icc h3_lt_j₁₁.le hcont ⟨hG3_neg.le, hG_pos.le⟩
  have hz₁_in_S : z₁ ∈ S := ⟨by linarith [hz₁_mem.1], hz₁_zero⟩
  have hS_ne : S.Nonempty := ⟨z₁, hz₁_in_S⟩
  have h3_lb : ∀ z ∈ S, 3 ≤ z := by
    intro z hz
    by_contra! hlt
    exact (besselRobinFunc_two_one_zero_neg_of_mem_Ioc ⟨hz.1, hlt.le⟩).ne hz.2
  have hS_bdd : BddBelow S := ⟨3, h3_lb⟩
  have h3_le : 3 ≤ firstBesselRobinZero 2 1 0 := by
    rw [firstBesselRobinZero_def]
    exact le_csInf hS_ne h3_lb
  have hS_eq : S = {z ∈ Set.Ici 3 | besselRobinFunc 2 1 0 z = 0} := by
    ext z
    simp only [S, Set.mem_ofPred_eq, Set.mem_Ici]
    exact ⟨fun ⟨hz0, hGz⟩ ↦ ⟨h3_lb z ⟨hz0, hGz⟩, hGz⟩, fun ⟨hz3, hGz⟩ ↦ ⟨by linarith, hGz⟩⟩
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact ((continuousOn_besselRobinFunc_pos 2 1 0).mono fun z hz ↦ by
      simp only [Set.mem_Ici] at hz
      simp only [Set.mem_Ioi]
      linarith).preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hmem := hS_closed.csInf_mem hS_ne hS_bdd
  have hne3 : firstBesselRobinZero 2 1 0 ≠ 3 := fun h ↦ by
    have hGz := hmem.2
    rw [← firstBesselRobinZero_def, h] at hGz
    linarith
  exact lt_of_le_of_ne h3_le hne3.symm

private lemma intervalIntegral_rpow_of_pos {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : p ≠ -1) :
    ∫ x in a..b, x ^ p = b ^ (p + 1) / (p + 1) - a ^ (p + 1) / (p + 1) := by
  have hp1 : p + 1 ≠ 0 := by intro h; exact hp (by linarith)
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact fun x hx ↦
      (Real.continuousAt_rpow_const x p (Or.inl (ha.trans_le hx.1).ne')).continuousWithinAt
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ x ^ (p + 1) / (p + 1)) (fun x hx ↦ ?_) hcont.intervalIntegrable
  rw [Set.uIcc_of_le hab] at hx
  have hx_pos : 0 < x := ha.trans_le hx.1
  refine ((Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl hx_pos.ne')).div_const
    (p + 1)).congr_deriv ?_
  rw [show p + 1 - 1 = p by ring]
  field_simp [hp1]

private lemma model_integrals_on_Icc {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    16 / 15 - 4 * ε - 2 * √ε ≤
      ∫ x in ε..(1 - ε), |x ^ (-1 / 4 : ℝ) * (1 - x)| ^ 2 ∧
    16 / 105 - 3 * ε ≤
      ∫ x in ε..(1 - ε), x * |x ^ (-1 / 4 : ℝ) * (1 - x)| ^ 2 ∧
    ∫ x in ε..(1 - ε), x ^ 2 *
        |(-1 / 4 : ℝ) * x ^ (-5 / 4 : ℝ) * (1 - x) - x ^ (-1 / 4 : ℝ)| ^ 2 ≤ 3 / 5 := by
  have hle : ε ≤ 1 - ε := by linarith
  have h1e_pos : 0 < 1 - ε := by linarith
  have h1e_le1 : 1 - ε ≤ 1 := by linarith
  have hε_le1 : ε ≤ 1 := by linarith
  have h_rpow_half (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      t ≤ t ^ (1 / 2 : ℝ) ∧ t ^ (1 / 2 : ℝ) ≤ 1 := by
    rw [← Real.sqrt_eq_rpow]
    exact ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith⟩⟩
  have h_rpow_three_half (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      0 ≤ t ^ (3 / 2 : ℝ) ∧ t ^ (3 / 2 : ℝ) ≤ 1 :=
    ⟨Real.rpow_nonneg ht0 _, Real.rpow_le_one ht0 ht1 (by norm_num)⟩
  have h_rpow_five_half (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      t ^ (3 : ℝ) ≤ t ^ (5 / 2 : ℝ) ∧ t ^ (5 / 2 : ℝ) ≤ t := by
    rcases ht0.eq_or_lt with rfl | ht_pos
    · simp
    · refine ⟨Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by norm_num), ?_⟩
      have h := Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by norm_num : (1 : ℝ) ≤ 5 / 2)
      rwa [Real.rpow_one] at h
  have h_rpow_seven_half (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      t ^ (4 : ℝ) ≤ t ^ (7 / 2 : ℝ) ∧ t ^ (7 / 2 : ℝ) ≤ t := by
    rcases ht0.eq_or_lt with rfl | ht_pos
    · simp
    · refine ⟨Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by norm_num), ?_⟩
      have h := Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by norm_num : (1 : ℝ) ≤ 7 / 2)
      rwa [Real.rpow_one] at h
  have hcont_p (p : ℝ) : IntervalIntegrable (fun x : ℝ ↦ x ^ p) volume ε (1 - ε) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hle]
    exact fun x hx ↦ (Real.continuousAt_rpow_const x p
      (Or.inl (hε0.trans_le hx.1).ne')).continuousWithinAt
  have hint_m12 : ∫ x in ε..(1 - ε), x ^ (-1 / 2 : ℝ) =
      2 * (1 - ε) ^ (1 / 2 : ℝ) - 2 * ε ^ (1 / 2 : ℝ) := by
    rw [intervalIntegral_rpow_of_pos hε0 hle (by norm_num)]
    norm_num; ring
  have hint_12 : ∫ x in ε..(1 - ε), x ^ (1 / 2 : ℝ) =
      (2 / 3) * (1 - ε) ^ (3 / 2 : ℝ) - (2 / 3) * ε ^ (3 / 2 : ℝ) := by
    rw [intervalIntegral_rpow_of_pos hε0 hle (by norm_num)]
    norm_num; ring
  have hint_32 : ∫ x in ε..(1 - ε), x ^ (3 / 2 : ℝ) =
      (2 / 5) * (1 - ε) ^ (5 / 2 : ℝ) - (2 / 5) * ε ^ (5 / 2 : ℝ) := by
    rw [intervalIntegral_rpow_of_pos hε0 hle (by norm_num)]
    norm_num; ring
  have hint_52 : ∫ x in ε..(1 - ε), x ^ (5 / 2 : ℝ) =
      (2 / 7) * (1 - ε) ^ (7 / 2 : ℝ) - (2 / 7) * ε ^ (7 / 2 : ℝ) := by
    rw [intervalIntegral_rpow_of_pos hε0 hle (by norm_num)]
    norm_num; ring
  have hid1 : Set.EqOn (fun x : ℝ ↦ |x ^ (-1 / 4 : ℝ) * (1 - x)| ^ 2)
      (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ) - 2 * x ^ (1 / 2 : ℝ) + x ^ (3 / 2 : ℝ))
      (Set.uIcc ε (1 - ε)) := by
    rw [Set.uIcc_of_le hle]
    intro x hx
    dsimp only
    have hx_pos : 0 < x := hε0.trans_le hx.1
    rw [sq_abs, mul_pow, ← Real.rpow_natCast (x ^ (-1 / 4 : ℝ)) 2, ← Real.rpow_mul hx_pos.le,
      show (-1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = -1 / 2 by norm_num]
    have hp1 : x ^ (-1 / 2 : ℝ) * x = x ^ (1 / 2 : ℝ) := by
      nth_rw 2 [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hp2 : x ^ (-1 / 2 : ℝ) * x ^ 2 = x ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx_pos]; congr 1; ring
    calc
      x ^ (-1 / 2 : ℝ) * (1 - x) ^ 2 =
          x ^ (-1 / 2 : ℝ) - 2 * (x ^ (-1 / 2 : ℝ) * x) + x ^ (-1 / 2 : ℝ) * x ^ 2 := by ring
      _ = x ^ (-1 / 2 : ℝ) - 2 * x ^ (1 / 2 : ℝ) + x ^ (3 / 2 : ℝ) := by rw [hp1, hp2]
  have hid2 : Set.EqOn (fun x : ℝ ↦ x * |x ^ (-1 / 4 : ℝ) * (1 - x)| ^ 2)
      (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) - 2 * x ^ (3 / 2 : ℝ) + x ^ (5 / 2 : ℝ))
      (Set.uIcc ε (1 - ε)) := by
    intro x hx
    dsimp only
    have h1 := hid1 hx
    dsimp only at h1
    rw [h1]
    rw [Set.uIcc_of_le hle] at hx
    have hx_pos : 0 < x := hε0.trans_le hx.1
    have hp1 : x * x ^ (-1 / 2 : ℝ) = x ^ (1 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hp2 : x * x ^ (1 / 2 : ℝ) = x ^ (3 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hp3 : x * x ^ (3 / 2 : ℝ) = x ^ (5 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    calc
      x * (x ^ (-1 / 2 : ℝ) - 2 * x ^ (1 / 2 : ℝ) + x ^ (3 / 2 : ℝ)) =
          x * x ^ (-1 / 2 : ℝ) - 2 * (x * x ^ (1 / 2 : ℝ)) + x * x ^ (3 / 2 : ℝ) := by ring
      _ = x ^ (1 / 2 : ℝ) - 2 * x ^ (3 / 2 : ℝ) + x ^ (5 / 2 : ℝ) := by rw [hp1, hp2, hp3]
  have hid3 : Set.EqOn
      (fun x : ℝ ↦ x ^ 2 * |(-1 / 4 : ℝ) * x ^ (-5 / 4 : ℝ) * (1 - x) - x ^ (-1 / 4 : ℝ)| ^ 2)
      (fun x : ℝ ↦ (1 / 16 : ℝ) * x ^ (-1 / 2 : ℝ) + (3 / 8 : ℝ) * x ^ (1 / 2 : ℝ) +
        (9 / 16 : ℝ) * x ^ (3 / 2 : ℝ)) (Set.uIcc ε (1 - ε)) := by
    rw [Set.uIcc_of_le hle]
    intro x hx
    dsimp only
    have hx_pos : 0 < x := hε0.trans_le hx.1
    have hrew : (-1 / 4 : ℝ) * x ^ (-5 / 4 : ℝ) * (1 - x) - x ^ (-1 / 4 : ℝ) =
        (-1 / 4 : ℝ) * x ^ (-5 / 4 : ℝ) * (1 + 3 * x) := by
      have hp : x ^ (-5 / 4 : ℝ) * x = x ^ (-1 / 4 : ℝ) := by
        nth_rw 2 [← Real.rpow_one x]
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      linear_combination hp
    rw [hrew, sq_abs, mul_pow, mul_pow, ← Real.rpow_natCast (x ^ (-5 / 4 : ℝ)) 2,
      ← Real.rpow_mul hx_pos.le, show (-5 / 4 : ℝ) * ((2 : ℕ) : ℝ) = -5 / 2 by norm_num]
    have hp0 : x ^ 2 * x ^ (-5 / 2 : ℝ) = x ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx_pos]; congr 1; ring
    have hp1 : x ^ (-1 / 2 : ℝ) * x = x ^ (1 / 2 : ℝ) := by
      nth_rw 2 [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]; congr 1; ring
    have hp2 : x ^ (-1 / 2 : ℝ) * x ^ 2 = x ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx_pos]; congr 1; ring
    calc
      x ^ 2 * (((-1 / 4 : ℝ) ^ 2 * x ^ (-5 / 2 : ℝ)) * (1 + 3 * x) ^ 2) =
          (1 / 16 : ℝ) * (x ^ 2 * x ^ (-5 / 2 : ℝ)) * (1 + 6 * x + 9 * x ^ 2) := by ring
      _ = (1 / 16 : ℝ) * x ^ (-1 / 2 : ℝ) + (3 / 8 : ℝ) * (x ^ (-1 / 2 : ℝ) * x) +
            (9 / 16 : ℝ) * (x ^ (-1 / 2 : ℝ) * x ^ 2) := by rw [hp0]; ring
      _ = (1 / 16 : ℝ) * x ^ (-1 / 2 : ℝ) + (3 / 8 : ℝ) * x ^ (1 / 2 : ℝ) +
            (9 / 16 : ℝ) * x ^ (3 / 2 : ℝ) := by rw [hp1, hp2]
  have h1e_pow3 : (1 - 3 * ε) ≤ (1 - ε) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    have h3 : (1 - ε) ^ 3 = 1 - 3 * ε + 3 * ε ^ 2 - ε ^ 3 := by ring
    nlinarith [sq_nonneg ε]
  have h1e_pow4 : (1 - 4 * ε) ≤ (1 - ε) ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    have h4 : (1 - ε) ^ 4 - (1 - 4 * ε) = ε ^ 2 * (6 - 4 * ε + ε ^ 2) := by ring
    have hpos : 0 ≤ ε ^ 2 * (6 - 4 * ε + ε ^ 2) :=
      mul_nonneg (sq_nonneg ε) (by nlinarith [sq_nonneg ε])
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_congr hid1,
      intervalIntegral.integral_add ((hcont_p (-1 / 2)).sub ((hcont_p (1 / 2)).const_mul 2))
        (hcont_p (3 / 2)),
      intervalIntegral.integral_sub (hcont_p (-1 / 2)) ((hcont_p (1 / 2)).const_mul 2),
      intervalIntegral.integral_const_mul, hint_m12, hint_12, hint_32, Real.sqrt_eq_rpow]
    have h1 := (h_rpow_half (1 - ε) h1e_pos.le h1e_le1).1
    have h2 := (h_rpow_three_half (1 - ε) h1e_pos.le h1e_le1).2
    have h3 := (h_rpow_three_half ε hε0.le hε_le1).1
    have h4 := (h_rpow_five_half (1 - ε) h1e_pos.le h1e_le1).1
    have h5 := (h_rpow_five_half ε hε0.le hε_le1).2
    linarith
  · rw [intervalIntegral.integral_congr hid2,
      intervalIntegral.integral_add ((hcont_p (1 / 2)).sub ((hcont_p (3 / 2)).const_mul 2))
        (hcont_p (5 / 2)),
      intervalIntegral.integral_sub (hcont_p (1 / 2)) ((hcont_p (3 / 2)).const_mul 2),
      intervalIntegral.integral_const_mul, hint_12, hint_32, hint_52]
    have h1 := (h_rpow_three_half (1 - ε) h1e_pos.le h1e_le1).1
    have h2 := (h_rpow_three_half ε hε0.le hε_le1).2
    have h3 := (h_rpow_five_half (1 - ε) h1e_pos.le h1e_le1).2
    have h4 := (h_rpow_five_half ε hε0.le hε_le1).1
    have h5 := (h_rpow_seven_half (1 - ε) h1e_pos.le h1e_le1).1
    have h6 := (h_rpow_seven_half ε hε0.le hε_le1).2
    have h1_low : 1 - 2 * ε ≤ (1 - ε) ^ (3 / 2 : ℝ) := by
      have hp : (1 - ε) ^ (2 : ℝ) ≤ (1 - ε) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge h1e_pos h1e_le1 (by norm_num)
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp
      push_cast at hp
      nlinarith [sq_nonneg ε]
    have h2_up : ε ^ (3 / 2 : ℝ) ≤ ε := by
      have hp := Real.rpow_le_rpow_of_exponent_ge hε0 hε_le1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
      rwa [Real.rpow_one] at hp
    have hε3_nn : 0 ≤ ε ^ (3 : ℝ) := Real.rpow_nonneg hε0.le _
    linarith [hε3_nn]
  · rw [intervalIntegral.integral_congr hid3,
      intervalIntegral.integral_add
        (((hcont_p (-1 / 2)).const_mul (1 / 16)).add ((hcont_p (1 / 2)).const_mul (3 / 8)))
        ((hcont_p (3 / 2)).const_mul (9 / 16)),
      intervalIntegral.integral_add
        ((hcont_p (-1 / 2)).const_mul (1 / 16)) ((hcont_p (1 / 2)).const_mul (3 / 8)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hint_m12, hint_12, hint_32]
    have h1 := (h_rpow_half (1 - ε) h1e_pos.le h1e_le1).2
    have h2 : 0 ≤ ε ^ (1 / 2 : ℝ) := Real.rpow_nonneg hε0.le _
    have h3 := (h_rpow_three_half (1 - ε) h1e_pos.le h1e_le1).2
    have h4 := (h_rpow_three_half ε hε0.le hε_le1).1
    have h5 := (h_rpow_five_half (1 - ε) h1e_pos.le h1e_le1).2
    have h6 : 0 ≤ ε ^ (5 / 2 : ℝ) := Real.rpow_nonneg hε0.le _
    linarith [hε0.le]

/-- **Counterexample to unguarded Eq. `\label{4.20a}`**: at `γ = 2`, `μ = 1`, `ν = 0`, `a = 0`,
`b = 2`, all stated hypotheses of Eq. `(4.20a)` and line 838 hold (`0 ≤ ν`, `0 < 2 + μ - γ`,
`a < b`, and `0 ≤ ν < |1 - γ| / (2 + μ - γ)`), yet `1 - γ + (2 + μ - γ) * ν = -1 ≤ 0`, and there
exists `f ∈ C_c^∞((0, 2))` strictly violating Eq. `(4.20a)`. -/
theorem exists_counterexample_boundaryDist_bessel_ineq :
    ∃ (a b γ μ ν : ℝ) (f : ℝ → ℝ),
      a < b ∧ 0 ≤ ν ∧ 0 < 2 + μ - γ ∧ ν < |1 - γ| / (2 + μ - γ) ∧
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Set.Ioo a b ∧
      ∫ x in Set.Ioo a b, boundaryDist a b x ^ γ * |deriv f x| ^ 2 <
        (((1 - γ) ^ 2 - (2 + μ - γ) ^ 2 * ν ^ 2) / 4) *
            (∫ x in Set.Ioo a b, boundaryDist a b x ^ (γ - 2) * |f x| ^ 2) +
          (((b - a) / 2) ^ (γ - μ - 2) * ((2 + μ - γ) ^ 2 / 4) *
            (firstBesselRobinZero γ μ ν) ^ 2) *
            (∫ x in Set.Ioo a b, boundaryDist a b x ^ μ * |f x| ^ 2) := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hψ_diff : Differentiable ℝ (ψ : ℝ → ℝ) := (contDiff_infty_iff_deriv.mp ψ.contDiff).1
  have hdψ_cont : Continuous (deriv (ψ : ℝ → ℝ)) :=
    (contDiff_infty_iff_deriv.mp ψ.contDiff).2.continuous
  obtain ⟨M₀, hM₀⟩ := isCompact_closedBall (0 : ℝ) 2 |>.exists_bound_of_continuousOn
    hdψ_cont.continuousOn
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdψ_bound : ∀ t : ℝ, |deriv (ψ : ℝ → ℝ) t| ≤ M := by
    intro t
    by_cases ht : t ∈ Metric.closedBall (0 : ℝ) 2
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM₀ t ht) (le_max_left _ _)
    · have hev : (ψ : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
        refine notMem_tsupport_iff_eventuallyEq.mp ?_
        rwa [ψ.tsupport_eq]
      have hd0 : deriv (ψ : ℝ → ℝ) t = 0 := by simpa using hev.deriv_eq
      rw [hd0, abs_zero]
      exact hM_pos.le
  set K : ℝ := 32 * M ^ 2 + 16
  have hK_pos : 0 < K := by positivity
  set δ : ℝ := min (1 / 16) (1 / (500 * K) ^ 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt_16 : δ < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h2δ_lt_quarter : 2 * δ < 1 / 4 := by linarith
  have hsqrt_bound : K * √(2 * δ) ≤ 1 / 250 := by
    have hle : δ ≤ 1 / (500 * K) ^ 2 := min_le_right _ _
    have h2 : 2 * δ ≤ (1 / (250 * K)) ^ 2 := by
      have : 2 * (1 / (500 * K) ^ 2) ≤ (1 / (250 * K)) ^ 2 := by
        have hK_ne : K ≠ 0 := hK_pos.ne'
        field_simp [hK_ne]; norm_num
      linarith
    have hsq : √(2 * δ) ≤ 1 / (250 * K) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, h2⟩
    calc
      K * √(2 * δ) ≤ K * (1 / (250 * K)) := mul_le_mul_of_nonneg_left hsq hK_pos.le
      _ = 1 / 250 := by field_simp [hK_pos.ne']
  obtain ⟨χ, hχ_def⟩ :
      ∃ χ : ℝ → ℝ, χ = fun x ↦ (1 - ψ (x / δ)) * (1 - ψ ((1 - x) / δ)) := ⟨_, rfl⟩
  obtain ⟨g, hg_def⟩ : ∃ g : ℝ → ℝ, g = fun x ↦ x ^ (-1 / 4 : ℝ) * (1 - x) := ⟨_, rfl⟩
  obtain ⟨f, hf_def⟩ :
      ∃ f : ℝ → ℝ, f = fun x ↦ if x ∈ Set.Ioo (0 : ℝ) 1 then χ x * g x else 0 := ⟨_, rfl⟩
  have hχ_cd : ContDiff ℝ ∞ χ := by
    rw [hχ_def]
    have h1 : ContDiff ℝ ∞ (fun x : ℝ ↦ x / δ) := contDiff_id.div_const δ
    have h2 : ContDiff ℝ ∞ (fun x : ℝ ↦ (1 - x) / δ) :=
      (contDiff_const.sub contDiff_id).div_const δ
    exact (contDiff_const.sub (ψ.contDiff.comp h1)).mul (contDiff_const.sub (ψ.contDiff.comp h2))
  have hχ_zero_Icc_left : ∀ x ∈ Set.Icc (0 : ℝ) δ, χ x = 0 := fun x hx ↦ by
    rw [hχ_def]
    dsimp only
    have hb : x / δ ∈ Metric.closedBall (0 : ℝ) 1 := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hx.1 hδ_pos.le)]
      exact (div_le_one hδ_pos).mpr hx.2
    rw [ψ.one_of_mem_closedBall hb, sub_self, zero_mul]
  have hχ_zero_Icc_right : ∀ x ∈ Set.Icc (1 - δ) 1, χ x = 0 := fun x hx ↦ by
    rw [hχ_def]
    dsimp only
    have hb : (1 - x) / δ ∈ Metric.closedBall (0 : ℝ) 1 := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr hx.2) hδ_pos.le)]
      exact (div_le_one hδ_pos).mpr (by linarith [hx.1])
    rw [ψ.one_of_mem_closedBall hb, sub_self, mul_zero]
  have hψ_zero_ge2 : ∀ t : ℝ, 2 ≤ t → ψ t = 0 := fun t ht ↦ by
    refine ψ.zero_of_le_dist ?_
    change 2 ≤ dist t 0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]
    exact ht
  have hχ_one_mid : ∀ x ∈ Set.Icc (2 * δ) (1 - 2 * δ), χ x = 1 := fun x hx ↦ by
    rw [hχ_def]
    dsimp only
    have ht1 : 2 ≤ x / δ := (le_div_iff₀ hδ_pos).mpr (by linarith [hx.1])
    have ht2 : 2 ≤ (1 - x) / δ := (le_div_iff₀ hδ_pos).mpr (by linarith [hx.2])
    rw [hψ_zero_ge2 _ ht1, hψ_zero_ge2 _ ht2]
    ring
  have hχ_bounds : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ χ x ∧ χ x ≤ 1 := fun x _ ↦ by
    rw [hχ_def]
    dsimp only
    have h1 := ψ.nonneg' (x / δ)
    have h2 : ψ (x / δ) ≤ 1 := ψ.le_one
    have h3 := ψ.nonneg' ((1 - x) / δ)
    have h4 : ψ ((1 - x) / δ) ≤ 1 := ψ.le_one
    exact ⟨mul_nonneg (by linarith) (by linarith), by nlinarith⟩
  have hf_zero_outside : ∀ x : ℝ, x ∉ Set.Ioo δ (1 - δ) → f x = 0 := by
    intro x hx
    rw [hf_def]
    dsimp only
    split_ifs with hx01
    · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
      rcases hx with hle | hge
      · rw [hχ_zero_Icc_left x ⟨hx01.1.le, hle⟩, zero_mul]
      · rw [hχ_zero_Icc_right x ⟨hge, hx01.2.le⟩, zero_mul]
    · rfl
  have hf_tsupp : tsupport f ⊆ Set.Icc δ (1 - δ) := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
    by_contra hnot
    have hnot_open : x ∉ Set.Ioo δ (1 - δ) := fun h ↦ hnot ⟨h.1.le, h.2.le⟩
    exact hx (hf_zero_outside x hnot_open)
  have hf_tsupp_02 : tsupport f ⊆ Set.Ioo (0 : ℝ) 2 :=
    hf_tsupp.trans fun _ hx ↦ ⟨hδ_pos.trans_le hx.1, by linarith [hx.2]⟩
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (subset_tsupport f |>.trans hf_tsupp)
  have hf_cd : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · have hg_cd : ContDiffAt ℝ ∞ g x := by
        rw [hg_def]
        exact ((contDiffAt_id.rpow_const_of_ne hx.1.ne').mul
          (contDiffAt_const.sub contDiffAt_id))
      refine ((hχ_cd.contDiffAt).mul hg_cd).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [hf_def]
      dsimp only
      exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
    · have hnot : x ∉ Set.Icc δ (1 - δ) := fun h ↦ hx ⟨hδ_pos.trans_le h.1, by linarith [h.2]⟩
      have hev : f =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot] with y hy
        exact hf_zero_outside y fun hmem ↦ hy ⟨hmem.1.le, hmem.2.le⟩
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- Now prove the strict inequality at (a, b, γ, μ, ν) = (0, 2, 2, 1, 0)
  refine ⟨0, 2, 2, 1, 0, f, by norm_num, le_rfl, by norm_num, by norm_num,
    hf_cd, hf_supp, hf_tsupp_02, ?_⟩
  have h_coeff1 : (((1 - (2 : ℝ)) ^ 2 - (2 + 1 - 2) ^ 2 * 0 ^ 2) / 4) = 1 / 4 := by norm_num
  have h_coeff2 : (((2 - (0 : ℝ)) / 2) ^ ((2 : ℝ) - 1 - 2) * ((2 + 1 - 2) ^ 2 / 4) *
      (firstBesselRobinZero 2 1 0) ^ 2) = (1 / 4) * (firstBesselRobinZero 2 1 0) ^ 2 := by
    norm_num
  have hlam3 : 3 < firstBesselRobinZero 2 1 0 := three_lt_firstBesselRobinZero_two_one_zero
  have hlam_sq : 9 / 4 < (1 / 4) * (firstBesselRobinZero 2 1 0) ^ 2 := by nlinarith
  rw [h_coeff1, h_coeff2]
  -- Reduce the three integrals on Set.Ioo 0 2 to interval integrals on δ..(1 - δ)
  have hδ_le_1δ : δ ≤ 1 - δ := by linarith
  have hIcc_02 : Set.Icc δ (1 - δ) ⊆ Set.Ioo (0 : ℝ) 2 :=
    fun _ hx ↦ ⟨hδ_pos.trans_le hx.1, by linarith [hx.2]⟩
  have h_int1_eq : ∫ x in Set.Ioo (0 : ℝ) 2, |f x| ^ 2 =
      ∫ x in δ..(1 - δ), |f x| ^ 2 := by
    rw [intervalIntegral.integral_of_le hδ_le_1δ]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (Set.Ioc_subset_Icc_self.trans hIcc_02) fun x hx ↦ ?_
    have hnot : x ∉ Set.Ioo δ (1 - δ) := fun h ↦ hx.2 ⟨h.1, h.2.le⟩
    simp [hf_zero_outside x hnot]
  have h_int1_congr : ∫ x in Set.Ioo (0 : ℝ) 2, boundaryDist 0 2 x ^ ((2 : ℝ) - 2) * |f x| ^ 2 =
      ∫ x in δ..(1 - δ), |f x| ^ 2 := by
    have hc : Set.EqOn (fun x ↦ boundaryDist 0 2 x ^ ((2 : ℝ) - 2) * |f x| ^ 2)
        (fun x ↦ |f x| ^ 2) (Set.Ioo 0 2) := fun x _ ↦ by
      dsimp only; rw [show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero, one_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hc, h_int1_eq]
  have h_int2_congr : ∫ x in Set.Ioo (0 : ℝ) 2, boundaryDist 0 2 x ^ (1 : ℝ) * |f x| ^ 2 =
      ∫ x in δ..(1 - δ), x * |f x| ^ 2 := by
    rw [intervalIntegral.integral_of_le hδ_le_1δ]
    have hc : Set.EqOn (fun x ↦ boundaryDist 0 2 x ^ (1 : ℝ) * |f x| ^ 2)
        (fun x ↦ x * |f x| ^ 2) (Set.Ioo 0 2) := fun x hx ↦ by
      dsimp only
      rw [Real.rpow_one, boundaryDist_def]
      split_ifs with h
      · simp
      · have hnot : x ∉ Set.Ioo δ (1 - δ) := fun hm ↦ h (by linarith [hm.2])
        simp [hf_zero_outside x hnot]
    rw [setIntegral_congr_fun measurableSet_Ioo hc]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (Set.Ioc_subset_Icc_self.trans hIcc_02) fun x hx ↦ ?_
    have hnot : x ∉ Set.Ioo δ (1 - δ) := fun h ↦ hx.2 ⟨h.1, h.2.le⟩
    simp [hf_zero_outside x hnot]
  have h_int3_congr : ∫ x in Set.Ioo (0 : ℝ) 2, boundaryDist 0 2 x ^ (2 : ℝ) * |deriv f x| ^ 2 =
      ∫ x in δ..(1 - δ), x ^ 2 * |deriv f x| ^ 2 := by
    rw [intervalIntegral.integral_of_le hδ_le_1δ]
    have hc : Set.EqOn (fun x ↦ boundaryDist 0 2 x ^ (2 : ℝ) * |deriv f x| ^ 2)
        (fun x ↦ x ^ 2 * |deriv f x| ^ 2) (Set.Ioo 0 2) := fun x hx ↦ by
      dsimp only
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, boundaryDist_def]
      split_ifs with h
      · simp
      · have hnot : x ∉ Set.Icc δ (1 - δ) := fun hm ↦ h (by linarith [hm.2])
        have hev : f =ᶠ[𝓝 x] 0 := by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot] with y hy
          exact hf_zero_outside y fun hm ↦ hy ⟨hm.1.le, hm.2.le⟩
        have hd0 : deriv f x = 0 := by simpa using hev.deriv_eq
        simp [hd0]
    rw [setIntegral_congr_fun measurableSet_Ioo hc, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      hIcc_02 fun x hx ↦ ?_
    have hnot : x ∉ Set.Icc δ (1 - δ) := hx.2
    have hev : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hnot] with y hy
      exact hf_zero_outside y fun hm ↦ hy ⟨hm.1.le, hm.2.le⟩
    have hd0 : deriv f x = 0 := by simpa using hev.deriv_eq
    simp [hd0]
  rw [h_int1_congr, h_int2_congr, h_int3_congr]
  -- Lower bounds on LHS integrals on δ..(1 - δ) via subinterval (2 * δ)..(1 - 2 * δ)
  have h2δ_le : 2 * δ ≤ 1 - 2 * δ := by linarith
  have hδ_le_2δ : δ ≤ 2 * δ := by linarith
  have h12δ_le_1δ : 1 - 2 * δ ≤ 1 - δ := by linarith
  have h_model := model_integrals_on_Icc (mul_pos two_pos hδ_pos) h2δ_lt_quarter
  have h_lhs1_ge : 16 / 15 - 8 * δ - 2 * √(2 * δ) ≤ ∫ x in δ..(1 - δ), |f x| ^ 2 := by
    have hcont_f2 : Continuous (fun x : ℝ ↦ |f x| ^ 2) := hf_cd.continuous.abs.pow 2
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_f2.intervalIntegrable (μ := volume) δ (2 * δ))
      (hcont_f2.intervalIntegrable (μ := volume) (2 * δ) (1 - δ))
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_f2.intervalIntegrable (μ := volume) (2 * δ) (1 - 2 * δ))
      (hcont_f2.intervalIntegrable (μ := volume) (1 - 2 * δ) (1 - δ))
    have hnn1 : 0 ≤ ∫ x in δ..(2 * δ), |f x| ^ 2 :=
      intervalIntegral.integral_nonneg hδ_le_2δ fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∫ x in (1 - 2 * δ)..(1 - δ), |f x| ^ 2 :=
      intervalIntegral.integral_nonneg h12δ_le_1δ fun _ _ ↦ sq_nonneg _
    have hmid_eq : ∫ x in (2 * δ)..(1 - 2 * δ), |f x| ^ 2 =
        ∫ x in (2 * δ)..(1 - 2 * δ), |x ^ (-1 / 4 : ℝ) * (1 - x)| ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le h2δ_le] at hx
      have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [hf_def, hg_def]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx01 h, hχ_one_mid x hx, one_mul]
    linarith only [hsp1, hsp2, hnn1, hnn2, hmid_eq, h_model.1]
  have h_lhs2_ge : 16 / 105 - 6 * δ ≤ ∫ x in δ..(1 - δ), x * |f x| ^ 2 := by
    have hcont_xf2 : Continuous (fun x : ℝ ↦ x * |f x| ^ 2) :=
      continuous_id.mul (hf_cd.continuous.abs.pow 2)
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_xf2.intervalIntegrable (μ := volume) δ (2 * δ))
      (hcont_xf2.intervalIntegrable (μ := volume) (2 * δ) (1 - δ))
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_xf2.intervalIntegrable (μ := volume) (2 * δ) (1 - 2 * δ))
      (hcont_xf2.intervalIntegrable (μ := volume) (1 - 2 * δ) (1 - δ))
    have hnn1 : 0 ≤ ∫ x in δ..(2 * δ), x * |f x| ^ 2 :=
      intervalIntegral.integral_nonneg hδ_le_2δ fun x hx ↦
        mul_nonneg (hδ_pos.trans_le hx.1).le (sq_nonneg _)
    have hnn2 : 0 ≤ ∫ x in (1 - 2 * δ)..(1 - δ), x * |f x| ^ 2 :=
      intervalIntegral.integral_nonneg h12δ_le_1δ fun x hx ↦
        mul_nonneg (by linarith [hx.1]) (sq_nonneg _)
    have hmid_eq : ∫ x in (2 * δ)..(1 - 2 * δ), x * |f x| ^ 2 =
        ∫ x in (2 * δ)..(1 - 2 * δ), x * |x ^ (-1 / 4 : ℝ) * (1 - x)| ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le h2δ_le] at hx
      have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [hf_def, hg_def]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx01 h, hχ_one_mid x hx, one_mul]
    linarith only [hsp1, hsp2, hnn1, hnn2, hmid_eq, h_model.2.1]
  -- Upper bound on RHS integral on δ..(1 - δ) by splitting at 2 * δ and 1 - 2 * δ
  have hcont_rhs : Continuous (fun x : ℝ ↦ x ^ 2 * |deriv f x| ^ 2) :=
    (continuous_pow 2).mul ((contDiff_infty_iff_deriv.mp hf_cd).2.continuous.abs.pow 2)
  have hrsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_rhs.intervalIntegrable (μ := volume) δ (2 * δ))
    (hcont_rhs.intervalIntegrable (μ := volume) (2 * δ) (1 - δ))
  have hrsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_rhs.intervalIntegrable (μ := volume) (2 * δ) (1 - 2 * δ))
    (hcont_rhs.intervalIntegrable (μ := volume) (1 - 2 * δ) (1 - δ))
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g ((-1 / 4 : ℝ) * x ^ (-5 / 4 : ℝ) * (1 - x) - x ^ (-1 / 4 : ℝ)) x := by
    intro x hx
    rw [hg_def]
    have hp := Real.hasDerivAt_rpow_const (p := (-1 / 4 : ℝ)) (Or.inl hx.1.ne')
    rw [show (-1 / 4 : ℝ) - 1 = (-5 / 4 : ℝ) by norm_num] at hp
    refine (hp.mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x))).congr_deriv ?_
    dsimp only [Pi.sub_apply]
    ring
  have h_rhs_mid : ∫ x in (2 * δ)..(1 - 2 * δ), x ^ 2 * |deriv f x| ^ 2 ≤ 3 / 5 := by
    have h_ae : ∀ x ∈ Set.Ioo (2 * δ) (1 - 2 * δ),
        x ^ 2 * |deriv f x| ^ 2 =
          x ^ 2 * |(-1 / 4 : ℝ) * x ^ (-5 / 4 : ℝ) * (1 - x) - x ^ (-1 / 4 : ℝ)| ^ 2 := by
      intro x hx
      have hev : f =ᶠ[𝓝 x] g := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        have hy01 : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        rw [hf_def]
        dsimp only
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hy01 h,
          hχ_one_mid y ⟨hy.1.le, hy.2.le⟩, one_mul]
      rw [hev.deriv_eq, (hg_deriv x ⟨by linarith [hx.1], by linarith [hx.2]⟩).deriv]
    rw [intervalIntegral.integral_of_le h2δ_le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo h_ae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le h2δ_le]
    exact h_model.2.2
  have hdψ_zero_gt2 : ∀ t : ℝ, 2 < t → deriv (ψ : ℝ → ℝ) t = 0 := fun t ht ↦ by
    have hnot : t ∉ tsupport (ψ : ℝ → ℝ) := by
      rw [ψ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero,
        abs_of_pos (by linarith)]
      linarith
    exact (notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq.trans (by simp)
  have hχ_deriv_bound : ∀ x ∈ Set.Icc δ (1 - δ), |deriv χ x| ≤ M / δ := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - ψ (y / δ))
        (-(1 / δ) * deriv (ψ : ℝ → ℝ) (x / δ)) x := by
      have hd := (hψ_diff (x / δ)).hasDerivAt.comp x ((hasDerivAt_id' x).div_const δ)
      refine ((hasDerivAt_const x (1 : ℝ)).sub hd).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun y : ℝ ↦ 1 - ψ ((1 - y) / δ))
        ((1 / δ) * deriv (ψ : ℝ → ℝ) ((1 - x) / δ)) x := by
      have hd := (hψ_diff ((1 - x) / δ)).hasDerivAt.comp x
        (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).div_const δ)
      refine ((hasDerivAt_const x (1 : ℝ)).sub hd).congr_deriv ?_
      ring
    have hprod : deriv χ x =
        (-(1 / δ) * deriv (ψ : ℝ → ℝ) (x / δ)) * (1 - ψ ((1 - x) / δ)) +
          (1 - ψ (x / δ)) * ((1 / δ) * deriv (ψ : ℝ → ℝ) ((1 - x) / δ)) := by
      rw [hχ_def]
      exact (h1.mul h2).deriv
    rw [hprod]
    by_cases hx_left : x ≤ 2 * δ
    · have ht2 : 2 < (1 - x) / δ := (lt_div_iff₀ hδ_pos).mpr (by linarith)
      rw [hψ_zero_ge2 _ ht2.le, hdψ_zero_gt2 _ ht2, sub_zero, mul_one, mul_zero, mul_zero,
        add_zero, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hδ_pos), one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (hdψ_bound _) hδ_pos.le
    · push Not at hx_left
      have ht1 : 2 < x / δ := (lt_div_iff₀ hδ_pos).mpr hx_left
      rw [hdψ_zero_gt2 _ ht1, hψ_zero_ge2 _ ht1.le, mul_zero, zero_mul, zero_add,
        sub_zero, one_mul, abs_mul, abs_of_pos (one_div_pos.mpr hδ_pos), one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (hdψ_bound _) hδ_pos.le
  have hf_deriv_bound : ∀ x ∈ Set.Icc δ (1 - δ),
      x ^ 2 * |deriv f x| ^ 2 ≤
        2 * x ^ 2 * (M / δ) ^ 2 * g x ^ 2 +
          (1 / 8 : ℝ) * (x ^ (-1 / 2 : ℝ) + 6 * x ^ (1 / 2 : ℝ) + 9 * x ^ (3 / 2 : ℝ)) := by
    intro x hx
    have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ_pos.trans_le hx.1, by linarith [hx.2]⟩
    have hx_pos : 0 < x := hx01.1
    have hev : f =ᶠ[𝓝 x] fun y ↦ χ y * g y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx01] with y hy
      rw [hf_def]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    have hg_cd_at : DifferentiableAt ℝ g x := (hg_deriv x hx01).differentiableAt
    have hχ_cd_at : DifferentiableAt ℝ χ x := (contDiff_infty_iff_deriv.mp hχ_cd).1.differentiableAt
    rw [hev.deriv_eq, deriv_fun_mul hχ_cd_at hg_cd_at]
    have hsq : |deriv χ x * g x + χ x * deriv g x| ^ 2 ≤
        2 * (M / δ) ^ 2 * g x ^ 2 + 2 * (deriv g x) ^ 2 := by
      rw [sq_abs]
      have h1 : (deriv χ x) ^ 2 ≤ (M / δ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hχ_deriv_bound x hx) 2
      have h2 : (χ x) ^ 2 ≤ 1 := by
        have hb := hχ_bounds x hx01
        nlinarith only [hb.1, hb.2]
      have h3 : (deriv χ x * g x + χ x * deriv g x) ^ 2 ≤
          2 * ((deriv χ x) ^ 2 * g x ^ 2) + 2 * ((χ x) ^ 2 * (deriv g x) ^ 2) := by
        have hid : 2 * ((deriv χ x) ^ 2 * g x ^ 2) + 2 * ((χ x) ^ 2 * (deriv g x) ^ 2) -
            (deriv χ x * g x + χ x * deriv g x) ^ 2 =
            (deriv χ x * g x - χ x * deriv g x) ^ 2 := by ring
        linarith only [hid, sq_nonneg (deriv χ x * g x - χ x * deriv g x)]
      have h4 : (deriv χ x) ^ 2 * g x ^ 2 ≤ (M / δ) ^ 2 * g x ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      have h5 : (χ x) ^ 2 * (deriv g x) ^ 2 ≤ (deriv g x) ^ 2 := by
        simpa using mul_le_mul_of_nonneg_right h2 (sq_nonneg (deriv g x))
      linarith only [h3, h4, h5]
    have hdg_sq : 2 * x ^ 2 * (deriv g x) ^ 2 =
        (1 / 8 : ℝ) * (x ^ (-1 / 2 : ℝ) + 6 * x ^ (1 / 2 : ℝ) + 9 * x ^ (3 / 2 : ℝ)) := by
      rw [(hg_deriv x hx01).deriv]
      have hrew : (-1 / 4 : ℝ) * x ^ (-5 / 4 : ℝ) * (1 - x) - x ^ (-1 / 4 : ℝ) =
          (-1 / 4 : ℝ) * x ^ (-5 / 4 : ℝ) * (1 + 3 * x) := by
        have hp : x ^ (-5 / 4 : ℝ) * x = x ^ (-1 / 4 : ℝ) := by
          nth_rw 2 [← Real.rpow_one x]
          rw [← Real.rpow_add hx_pos]; congr 1; ring
        linear_combination hp
      rw [hrew, mul_pow, mul_pow, ← Real.rpow_natCast (x ^ (-5 / 4 : ℝ)) 2,
        ← Real.rpow_mul hx_pos.le, show (-5 / 4 : ℝ) * ((2 : ℕ) : ℝ) = -5 / 2 by norm_num]
      have hp0 : x ^ 2 * x ^ (-5 / 2 : ℝ) = x ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx_pos]; congr 1; ring
      have hp1 : x ^ (-1 / 2 : ℝ) * x = x ^ (1 / 2 : ℝ) := by
        nth_rw 2 [← Real.rpow_one x]
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      have hp2 : x ^ (-1 / 2 : ℝ) * x ^ 2 = x ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx_pos]; congr 1; ring
      calc
        2 * x ^ 2 * (((-1 / 4 : ℝ) ^ 2 * x ^ (-5 / 2 : ℝ)) * (1 + 3 * x) ^ 2) =
            (1 / 8 : ℝ) * (x ^ 2 * x ^ (-5 / 2 : ℝ)) * (1 + 6 * x + 9 * x ^ 2) := by ring
        _ = (1 / 8 : ℝ) * x ^ (-1 / 2 : ℝ) + (3 / 4 : ℝ) * (x ^ (-1 / 2 : ℝ) * x) +
              (9 / 8 : ℝ) * (x ^ (-1 / 2 : ℝ) * x ^ 2) := by rw [hp0]; ring
        _ = (1 / 8 : ℝ) * (x ^ (-1 / 2 : ℝ) + 6 * x ^ (1 / 2 : ℝ) + 9 * x ^ (3 / 2 : ℝ)) := by
          rw [hp1, hp2]; ring
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg x)
    linarith only [hmul, hdg_sq]
  have h_rhs_left_tail :
      ∫ x in δ..(2 * δ), x ^ 2 * |deriv f x| ^ 2 ≤ (16 * M ^ 2 + 4) * √(2 * δ) := by
    have hpt : ∀ x ∈ Set.Icc δ (2 * δ),
        x ^ 2 * |deriv f x| ^ 2 ≤ (8 * M ^ 2 + 2) * x ^ (-1 / 2 : ℝ) := by
      intro x hx
      have hx_pos : 0 < x := hδ_pos.trans_le hx.1
      have hx_lt1 : x < 1 := by linarith only [hx.2, h2δ_lt_quarter]
      have hfb := hf_deriv_bound x ⟨hx.1, by linarith only [hx.2, h2δ_lt_quarter]⟩
      have hg_sq : g x ^ 2 ≤ x ^ (-1 / 2 : ℝ) := by
        rw [hg_def, mul_pow, ← Real.rpow_natCast (x ^ (-1 / 4 : ℝ)) 2, ← Real.rpow_mul hx_pos.le,
          show (-1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = -1 / 2 by norm_num]
        have h1x : (1 - x) ^ 2 ≤ 1 := by nlinarith only [hx_pos, hx_lt1]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hx_pos.le _) h1x
      have hx2_le : x ^ 2 ≤ 4 * δ ^ 2 := by nlinarith only [hx_pos, hx.2]
      have hterm1 : 2 * x ^ 2 * (M / δ) ^ 2 * g x ^ 2 ≤ 8 * M ^ 2 * x ^ (-1 / 2 : ℝ) := by
        have h1 : 2 * x ^ 2 * (M / δ) ^ 2 ≤ 8 * M ^ 2 := by
          calc
            2 * x ^ 2 * (M / δ) ^ 2 ≤ 2 * (4 * δ ^ 2) * (M / δ) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hx2_le zero_le_two) (sq_nonneg _)
            _ = 8 * M ^ 2 := by field_simp [hδ_pos.ne']; norm_num
        exact mul_le_mul h1 hg_sq (sq_nonneg _) (by positivity)
      have hterm2 : x ^ (1 / 2 : ℝ) ≤ x ^ (-1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx_pos hx_lt1.le (by norm_num)
      have hterm3 : x ^ (3 / 2 : ℝ) ≤ x ^ (-1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx_pos hx_lt1.le (by norm_num)
      linarith only [hfb, hterm1, hterm2, hterm3]
    have hcont_m12 : IntervalIntegrable (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) volume δ (2 * δ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hδ_le_2δ]
      exact fun x hx ↦ (Real.continuousAt_rpow_const x (-1 / 2 : ℝ)
        (Or.inl (hδ_pos.trans_le hx.1).ne')).continuousWithinAt
    calc
      ∫ x in δ..(2 * δ), x ^ 2 * |deriv f x| ^ 2 ≤
          ∫ x in δ..(2 * δ), (8 * M ^ 2 + 2) * x ^ (-1 / 2 : ℝ) :=
        intervalIntegral.integral_mono_on hδ_le_2δ
          (hcont_rhs.intervalIntegrable (μ := volume) _ _)
          (hcont_m12.const_mul _) hpt
      _ = (8 * M ^ 2 + 2) * (2 * (2 * δ) ^ (1 / 2 : ℝ) - 2 * δ ^ (1 / 2 : ℝ)) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral_rpow_of_pos hδ_pos hδ_le_2δ (by norm_num),
          show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
        ring
      _ ≤ (16 * M ^ 2 + 4) * √(2 * δ) := by
        rw [Real.sqrt_eq_rpow]
        have hexp : (8 * M ^ 2 + 2) * (2 * (2 * δ) ^ (1 / 2 : ℝ) - 2 * δ ^ (1 / 2 : ℝ)) =
            (16 * M ^ 2 + 4) * (2 * δ) ^ (1 / 2 : ℝ) -
              2 * ((8 * M ^ 2 + 2) * δ ^ (1 / 2 : ℝ)) := by ring
        have hsub : 0 ≤ (8 * M ^ 2 + 2) * δ ^ (1 / 2 : ℝ) :=
          mul_nonneg (by positivity) (Real.rpow_nonneg hδ_pos.le _)
        linarith only [hexp, hsub]
  have h_rhs_right_tail :
      ∫ x in (1 - 2 * δ)..(1 - δ), x ^ 2 * |deriv f x| ^ 2 ≤ (16 * M ^ 2 + 3) * δ := by
    have hpt : ∀ x ∈ Set.Icc (1 - 2 * δ) (1 - δ),
        x ^ 2 * |deriv f x| ^ 2 ≤ 16 * M ^ 2 + 3 := by
      intro x hx
      have hx_pos : 0 < x := by linarith only [hx.1, h2δ_lt_quarter]
      have hx_le1 : x ≤ 1 := by linarith only [hx.2, hδ_pos]
      have hfb := hf_deriv_bound x ⟨by linarith only [hx.1, h2δ_lt_quarter, hδ_pos], hx.2⟩
      have hm12 : x ^ (-1 / 2 : ℝ) ≤ 2 := by
        have hx_ge : (1 / 2 : ℝ) ≤ x := by linarith only [hx.1, h2δ_lt_quarter]
        have h1 : x ^ (-1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hx_ge (by norm_num)
        have h2 : (1 / 2 : ℝ) ^ (-1 / 2 : ℝ) ≤ 2 := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
            ← Real.rpow_neg zero_le_two,
            show -(-1 / 2 : ℝ) = (1 / 2 : ℝ) by ring, ← Real.sqrt_eq_rpow]
          exact Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
        linarith only [h1, h2]
      have hg_sq : g x ^ 2 ≤ 8 * δ ^ 2 := by
        rw [hg_def, mul_pow, ← Real.rpow_natCast (x ^ (-1 / 4 : ℝ)) 2, ← Real.rpow_mul hx_pos.le,
          show (-1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = -1 / 2 by norm_num]
        have h1x : (1 - x) ^ 2 ≤ 4 * δ ^ 2 := by
          have h0 : 0 ≤ 1 - x := sub_nonneg.mpr hx_le1
          have h2 : 1 - x ≤ 2 * δ := by linarith only [hx.1]
          nlinarith only [h0, h2]
        have hmul := mul_le_mul_of_nonneg_left h1x (Real.rpow_nonneg hx_pos.le (-1 / 2 : ℝ))
        have h2_nn : 0 ≤ 4 * δ ^ 2 := by positivity
        nlinarith only [hmul, hm12, h2_nn]
      have hterm1 : 2 * x ^ 2 * (M / δ) ^ 2 * g x ^ 2 ≤ 16 * M ^ 2 := by
        have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith only [hx_pos, hx_le1]
        have h1 : 2 * x ^ 2 * (M / δ) ^ 2 ≤ 2 * (M / δ) ^ 2 := by
          nlinarith only [hx2_le1, sq_nonneg (M / δ)]
        calc
          2 * x ^ 2 * (M / δ) ^ 2 * g x ^ 2 ≤
              2 * (M / δ) ^ 2 * (8 * δ ^ 2) := mul_le_mul h1 hg_sq (sq_nonneg _) (by positivity)
          _ = 16 * M ^ 2 := by field_simp [hδ_pos.ne']; norm_num
      have h12 : x ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hx_pos.le hx_le1 (by norm_num)
      have h32 : x ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hx_pos.le hx_le1 (by norm_num)
      linarith only [hfb, hm12, hterm1, h12, h32]
    calc
      ∫ x in (1 - 2 * δ)..(1 - δ), x ^ 2 * |deriv f x| ^ 2 ≤
          ∫ _ in (1 - 2 * δ)..(1 - δ), (16 * M ^ 2 + 3) :=
        intervalIntegral.integral_mono_on h12δ_le_1δ
          (hcont_rhs.intervalIntegrable (μ := volume) _ _)
          intervalIntegrable_const hpt
      _ = (16 * M ^ 2 + 3) * δ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
  have hδ_le_sqrt : δ ≤ √(2 * δ) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hδ_pos, h2δ_lt_quarter])
  have h_rhs_le : ∫ x in δ..(1 - δ), x ^ 2 * |deriv f x| ^ 2 ≤ 3 / 5 + K * √(2 * δ) := by
    have h1 : (16 * M ^ 2 + 3) * δ ≤ (16 * M ^ 2 + 3) * √(2 * δ) :=
      mul_le_mul_of_nonneg_left hδ_le_sqrt (by positivity)
    have hsum_tails :
        (16 * M ^ 2 + 4) * √(2 * δ) + (16 * M ^ 2 + 3) * √(2 * δ) ≤ K * √(2 * δ) := by
      have hc : (16 * M ^ 2 + 4) + (16 * M ^ 2 + 3) ≤ K := by
        dsimp only [K]; linarith only
      have hmul := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (2 * δ))
      linarith only [hmul]
    linarith only [hrsp1, hrsp2, h_rhs_mid, h_rhs_left_tail, h_rhs_right_tail, h1, hsum_tails]
  have h_lhs_ge : 64 / 105 - 16 * √(2 * δ) ≤
      (1 / 4 : ℝ) * (∫ x in δ..(1 - δ), |f x| ^ 2) +
        (1 / 4 : ℝ) * (firstBesselRobinZero 2 1 0) ^ 2 *
          (∫ x in δ..(1 - δ), x * |f x| ^ 2) := by
    have h_int2_nn : 0 ≤ ∫ x in δ..(1 - δ), x * |f x| ^ 2 :=
      intervalIntegral.integral_nonneg hδ_le_1δ fun x hx ↦
        mul_nonneg (hδ_pos.trans_le hx.1).le (sq_nonneg _)
    have h_lam_term : (9 / 4 : ℝ) * (16 / 105 - 6 * δ) ≤
        (1 / 4 : ℝ) * (firstBesselRobinZero 2 1 0) ^ 2 *
          (∫ x in δ..(1 - δ), x * |f x| ^ 2) := by
      have h1 : (9 / 4 : ℝ) * (16 / 105 - 6 * δ) ≤
          (9 / 4 : ℝ) * (∫ x in δ..(1 - δ), x * |f x| ^ 2) :=
        mul_le_mul_of_nonneg_left h_lhs2_ge (by norm_num)
      have h2 : (9 / 4 : ℝ) * (∫ x in δ..(1 - δ), x * |f x| ^ 2) ≤
          (1 / 4 : ℝ) * (firstBesselRobinZero 2 1 0) ^ 2 *
            (∫ x in δ..(1 - δ), x * |f x| ^ 2) :=
        mul_le_mul_of_nonneg_right hlam_sq.le h_int2_nn
      linarith only [h1, h2]
    linarith only [h_lhs1_ge, h_lam_term, hδ_le_sqrt]
  have hK16 : (K + 16) * √(2 * δ) ≤ 2 * (K * √(2 * δ)) := by
    have hK_ge : 16 ≤ K := by dsimp only [K]; nlinarith only [sq_nonneg M]
    have hmul := mul_le_mul_of_nonneg_right hK_ge (Real.sqrt_nonneg (2 * δ))
    linarith only [hmul]
  linarith only [h_rhs_le, h_lhs_ge, hK16, hsqrt_bound]

end Papers.arxiv_2509_14513
