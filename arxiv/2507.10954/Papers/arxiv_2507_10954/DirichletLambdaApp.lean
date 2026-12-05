module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Hang Yang, "Extension of a complete
   monotonicity theorem with applications", arXiv:2507.10954, https://arxiv.org/abs/2507.10954v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2507_10954.HurwitzZetaApp
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Dirichlet Lambda, Riemann Zeta Ratios, Bernoulli Ratios, and Reciprocal Zeta Convexity

This module formalizes the second half of Section 4.1 (lines 783–875) of Zhen-Hang Yang,
*Extension of a complete monotonicity theorem with applications* (`arXiv:2507.10954v1`):

1. **Dirichlet's lambda function**: `dirichletLambda`, series expansions `dirichletLambda_eq_tsum`
   and `dirichletLambda_eq_tsum_one_div`, Riemann zeta relation `dirichletLambda_eq_riemannZeta`,
   limit at infinity `tendsto_dirichletLambda_atTop`, strict log-convexity of `λ(p)` and strict
   log-concavity of `(p - 1) λ(p)` on `(1, ∞)`, monotonicity and limits at infinity of the shift
   ratios `λ(p + r) / λ(p)` and `((p + r - 1) λ(p + r)) / ((p - 1) λ(p))`, and the ratio double
   inequality `dirichletLambda_ratio_bounds`.
2. **Riemann zeta and even Bernoulli number ratio bounds**: `riemannZeta_ratio_bounds` and
`bernoulli_ratio_bounds`.
3. **Reciprocal Riemann zeta convexity inequality**:
   `inv_riemannZeta_add_ineq_sharp` and `inv_riemannZeta_add_ineq`.

## Main declarations

* `Papers.arxiv_2507_10954.dirichletLambda`,
  `Papers.arxiv_2507_10954.dirichletLambda_def`,
  `Papers.arxiv_2507_10954.dirichletLambda_pos`,
  `Papers.arxiv_2507_10954.dirichletLambda_eq_tsum`,
  `Papers.arxiv_2507_10954.dirichletLambda_eq_tsum_one_div`,
  `Papers.arxiv_2507_10954.dirichletLambda_eq_riemannZeta`,
  `Papers.arxiv_2507_10954.tendsto_dirichletLambda_atTop`,
  `Papers.arxiv_2507_10954.strictMonoOn_dirichletLambda_div_shift`,
  `Papers.arxiv_2507_10954.strictAntiOn_sub_one_mul_dirichletLambda_div_shift`,
  `Papers.arxiv_2507_10954.tendsto_dirichletLambda_div_shift_atTop`,
  `Papers.arxiv_2507_10954.tendsto_sub_one_mul_dirichletLambda_div_shift_atTop`,
  `Papers.arxiv_2507_10954.dirichletLambda_ratio_bounds`,
  `Papers.arxiv_2507_10954.not_antitoneOn_sub_one_mul_dirichletLambda_add_one_div_shift`
* `Papers.arxiv_2507_10954.riemannZeta_ratio_bounds`,
  `Papers.arxiv_2507_10954.bernoulli_ratio_bounds`
* `Papers.arxiv_2507_10954.inv_riemannZeta_add_ineq_sharp`,
  `Papers.arxiv_2507_10954.inv_riemannZeta_add_ineq`

## Source correspondence

Read against `An_extension_of_the_complete_monotonicity_theorem.tex`
(`arXiv:2507.10954v1`):

* Section 4.1, Dirichlet lambda properties (lines 783–813): `dirichletLambda`,
  `dirichletLambda_eq_tsum`, `dirichletLambda_eq_tsum_one_div`, `dirichletLambda_eq_riemannZeta`,
  `tendsto_dirichletLambda_atTop`, `strictMonoOn_dirichletLambda_div_shift`,
  `strictAntiOn_sub_one_mul_dirichletLambda_div_shift`,
  `tendsto_dirichletLambda_div_shift_atTop`,
  `tendsto_sub_one_mul_dirichletLambda_div_shift_atTop`, `dirichletLambda_ratio_bounds`.
* Section 4.1, `\label{zp+r/zp<>}` (lines 815–823): `riemannZeta_ratio_bounds`.
* Section 4.1, `\label{B2n+2/B2n<>}` (lines 825–843): `bernoulli_ratio_bounds`.
* Section 4.1, `\label{1/zp+q<}` (lines 848–875): `inv_riemannZeta_add_ineq_sharp`,
  `inv_riemannZeta_add_ineq`.

## Formalization notes

In `arXiv:2507.10954v1` Section 4.1 (lines 797 and 803–804), the numerator of the second shift
ratio is printed with `\lambda(p + r + 1)` instead of `\lambda(p + r)` in
`((p + r - 1) \lambda(p + r + 1)) / ((p - 1) \lambda(p))`. At `r = 1 / 20`, the literally printed
expression fails to be decreasing on `(1, ∞)` (see
`not_antitoneOn_sub_one_mul_dirichletLambda_add_one_div_shift`), whereas strict log-concavity of
`p ↦ (p - 1) \lambda(p)` yields strict decrease of
`p ↦ ((p + r - 1) \lambda(p + r)) / ((p - 1) \lambda(p))`
(`strictAntiOn_sub_one_mul_dirichletLambda_div_shift`), which tends to `1` as `p → ∞` and yields
the paper's downstream inequality `(p - 1) / (p + r - 1) < \lambda(p + r) / \lambda(p)`.
-/

@[expose] public section

namespace Papers.arxiv_2507_10954

open Set Filter
open scoped Topology Nat

section DirichletLambdaAndRiemannZeta

/-- Dirichlet's lambda function `λ(p) = 2 ^ (-p) * ζ(p, 1 / 2)`. -/
noncomputable def dirichletLambda (p : ℝ) : ℝ :=
  2 ^ (-p) * hurwitzZeta p (1 / 2)

/-- Unfolding lemma for `dirichletLambda`. -/
theorem dirichletLambda_def (p : ℝ) :
    dirichletLambda p = 2 ^ (-p) * hurwitzZeta p (1 / 2) := rfl

/-- Positivity of `dirichletLambda p` for `p > 1`. -/
theorem dirichletLambda_pos {p : ℝ} (hp : 1 < p) : 0 < dirichletLambda p := by
  rw [dirichletLambda_def]
  exact mul_pos (Real.rpow_pos_of_pos zero_lt_two (-p)) (hurwitzZeta_pos hp (by norm_num))

/-- Series representation `λ(p) = ∑_{k=0}^∞ (2k + 1) ^ (-p)`. -/
theorem dirichletLambda_eq_tsum (p : ℝ) :
    dirichletLambda p = ∑' k : ℕ, (2 * k + 1 : ℝ) ^ (-p) := by
  rw [dirichletLambda_def, hurwitzZeta_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [← Real.mul_rpow zero_le_two (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1 / 2)]
  congr 1
  ring

/-- Reciprocal-power odd series representation `λ(p) = ∑_{k=0}^∞ 1 / (2k + 1) ^ p`. -/
theorem dirichletLambda_eq_tsum_one_div (p : ℝ) :
    dirichletLambda p = ∑' k : ℕ, 1 / (2 * k + 1 : ℝ) ^ p := by
  rw [dirichletLambda_eq_tsum p]
  exact tsum_congr fun k ↦ by rw [one_div, Real.rpow_neg (by positivity)]

private lemma tsum_even_add_odd_of_summable {f : ℕ → ℝ} (hf : Summable f) :
    (∑' n : ℕ, f n) = (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) := by
  have he : Summable (fun k : ℕ ↦ f (2 * k)) := hf.comp_injective fun _ _ h ↦ by omega
  have ho : Summable (fun k : ℕ ↦ f (2 * k + 1)) := hf.comp_injective fun _ _ h ↦ by omega
  have hfin : ∀ N : ℕ, (∑ n ∈ Finset.range (2 * N), f n) =
      (∑ k ∈ Finset.range N, f (2 * k)) + ∑ k ∈ Finset.range N, f (2 * k + 1) := fun N ↦ by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring
  have h2N : Filter.Tendsto (fun N : ℕ ↦ 2 * N) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hlim1 := hf.hasSum.tendsto_sum_nat.comp h2N
  have hlim2 := he.hasSum.tendsto_sum_nat.add ho.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hlim1 (hlim2.congr fun N ↦ (hfin N).symm)

/-- Relation to the Riemann zeta function: `λ(p) = (1 - 2 ^ (-p)) * (riemannZeta p).re` for
`p > 1`. -/
theorem dirichletLambda_eq_riemannZeta {p : ℝ} (hp : 1 < p) :
    dirichletLambda p = (1 - 2 ^ (-p)) * (riemannZeta p).re := by
  have hsplit := tsum_even_add_odd_of_summable (summable_hurwitzZeta hp zero_lt_one)
  have hz_eq : (∑' n : ℕ, (n + 1 : ℝ) ^ (-p)) = (riemannZeta p).re := by
    rw [← hurwitzZeta_def, hurwitzZeta_one_eq_riemannZeta hp]
  have heven : (∑' k : ℕ, ((2 * k : ℕ) + 1 : ℝ) ^ (-p)) = dirichletLambda p := by
    rw [dirichletLambda_eq_tsum p]
    exact tsum_congr fun k ↦ by push_cast; rfl
  have hodd : (∑' k : ℕ, ((2 * k + 1 : ℕ) + 1 : ℝ) ^ (-p)) =
      2 ^ (-p) * (riemannZeta p).re := by
    rw [← hz_eq, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [← Real.mul_rpow zero_le_two (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    congr 1
    push_cast
    ring
  rw [hz_eq, heven, hodd] at hsplit
  linarith

private lemma summable_dirichletLambda_series {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ ↦ (2 * k + 1 : ℝ) ^ (-p)) := by
  rw [← summable_nat_add_iff 1]
  have hbase :=
    (summable_nat_add_iff 1).mpr (summable_hurwitzZeta hp (by norm_num : (0 : ℝ) < 1 / 2))
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hbase
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by push_cast; linarith : ((k + 1 : ℕ) + (1 / 2 : ℝ)) ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1)
    (by linarith)

private lemma summable_odd_tail_two : Summable (fun k : ℕ ↦ (2 * k + 3 : ℝ) ^ (-2 : ℝ)) := by
  have hk_sum : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-2 : ℝ)) :=
    (Real.summable_one_div_nat_rpow.mpr one_lt_two).congr fun k ↦ by
      rw [one_div, Real.rpow_neg (Nat.cast_nonneg k)]
  have hbase : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) :=
    (summable_nat_add_iff 1).mpr hk_sum
  exact Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦
    Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by norm_num)) hbase

private lemma dirichletLambda_le_one_add_tail {p : ℝ} (hp : 2 < p) :
    dirichletLambda p ≤
      1 + (3 : ℝ) ^ (-(p - 2)) * ∑' k : ℕ, (2 * k + 3 : ℝ) ^ (-2 : ℝ) := by
  have hsum := summable_dirichletLambda_series (by linarith : 1 < p)
  rw [dirichletLambda_eq_tsum p, hsum.tsum_eq_zero_add, Nat.cast_zero, mul_zero, zero_add,
    Real.one_rpow]
  have htail_le : (∑' k : ℕ, (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ (-p)) ≤
      (3 : ℝ) ^ (-(p - 2)) * ∑' k : ℕ, (2 * k + 3 : ℝ) ^ (-2 : ℝ) := by
    rw [← tsum_mul_left]
    refine ((summable_nat_add_iff 1).mpr hsum).tsum_le_tsum (fun k ↦ ?_)
      (summable_odd_tail_two.mul_left _)
    have heq_base : (2 * ((k + 1 : ℕ) : ℝ) + 1) = (2 * k + 3 : ℝ) := by push_cast; ring
    rw [heq_base, show -p = -(p - 2) + (-2 : ℝ) by ring, Real.rpow_add (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (3 : ℝ) ≤ 2 * k + 3) (by linarith))
      (by positivity)
  linarith

/-- Limit at infinity: `λ(p) → 1` as `p → ∞`. -/
theorem tendsto_dirichletLambda_atTop :
    Filter.Tendsto dirichletLambda Filter.atTop (nhds 1) := by
  let C : ℝ := ∑' k : ℕ, (2 * k + 3 : ℝ) ^ (-2 : ℝ)
  have hup_lim : Filter.Tendsto (fun p : ℝ ↦ 1 + (3 : ℝ) ^ (-(p - 2)) * C)
      Filter.atTop (nhds 1) := by
    have hpow : Filter.Tendsto (fun p : ℝ ↦ (3 : ℝ) ^ (-(p - 2))) Filter.atTop (nhds 0) := by
      have h2 := tendsto_rpow_atTop_of_base_lt_one (1 / 3 : ℝ) (by norm_num) (by norm_num)
      have hsh : Filter.Tendsto (fun p : ℝ ↦ p - 2) Filter.atTop Filter.atTop :=
        tendsto_id.atTop_add (tendsto_const_nhds (x := (-2 : ℝ)))
      refine (h2.comp hsh).congr fun p ↦ ?_
      dsimp only [Function.comp_apply]
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    simpa using tendsto_const_nhds.add (hpow.mul_const C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with p hp
    have hsum := summable_dirichletLambda_series (by linarith : 1 < p)
    rw [dirichletLambda_eq_tsum p, hsum.tsum_eq_zero_add, Nat.cast_zero, mul_zero, zero_add,
      Real.one_rpow]
    have hnn : (0 : ℝ) ≤ ∑' k : ℕ, (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ (-p) :=
      tsum_nonneg fun k ↦ by positivity
    linarith
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with p hp
    exact dirichletLambda_le_one_add_tail hp

/-- Strict log-convexity of `dirichletLambda` on `(1, ∞)`. -/
theorem strictLogConvexOnSet_dirichletLambda :
    StrictLogConvexOnSet (Set.Ioi 1) dirichletLambda := by
  have h := strictLogConvexOnSet_rpow_mul_hurwitzZeta (by norm_num : (0 : ℝ) < 1 / 2) 1 0
  have heq : (fun u : ℝ ↦ (1 / 2 : ℝ) ^ (1 * u + 0) * hurwitzZeta u (1 / 2)) =
      dirichletLambda := by
    ext u
    rw [dirichletLambda_def, one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
      one_mul, add_zero]
  rwa [heq] at h

/-- Strict log-concavity of `p ↦ (p - 1) * dirichletLambda p` on `(1, ∞)`. -/
theorem strictLogConcaveOnSet_sub_one_mul_dirichletLambda :
    StrictLogConcaveOnSet (Set.Ioi 1) (fun u ↦ (u - 1) * dirichletLambda u) := by
  have h := strictLogConcaveOnSet_sub_one_mul_rpow_mul_hurwitzZeta
    (by norm_num : (0 : ℝ) < 1 / 2) 1 0
  have heq : (fun u : ℝ ↦ (u - 1) * (1 / 2 : ℝ) ^ (1 * u + 0) * hurwitzZeta u (1 / 2)) =
      fun u ↦ (u - 1) * dirichletLambda u := by
    ext u
    rw [dirichletLambda_def, one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
      one_mul, add_zero, mul_assoc]
  rwa [heq] at h

/-- For `r > 0`, `p ↦ λ(p + r) / λ(p)` is strictly increasing on `(1, ∞)`. -/
theorem strictMonoOn_dirichletLambda_div_shift {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun p ↦ dirichletLambda (p + r) / dirichletLambda p) (Set.Ioi 1) :=
  strictLogConvexOnSet_dirichletLambda.strictMonoOn_div_shift hr

/-- For `r > 0`, `p ↦ ((p + r - 1) * λ(p + r)) / ((p - 1) * λ(p))` is strictly decreasing on
`(1, ∞)`. -/
theorem strictAntiOn_sub_one_mul_dirichletLambda_div_shift {r : ℝ} (hr : 0 < r) :
    StrictAntiOn
      (fun p ↦ ((p + r - 1) * dirichletLambda (p + r)) / ((p - 1) * dirichletLambda p))
      (Set.Ioi 1) :=
  strictLogConcaveOnSet_sub_one_mul_dirichletLambda.strictAntiOn_div_shift hr

/-- Limit at infinity of the shift ratio: `λ(p + r) / λ(p) → 1` as `p → ∞`. -/
theorem tendsto_dirichletLambda_div_shift_atTop (r : ℝ) :
    Filter.Tendsto (fun p : ℝ ↦ dirichletLambda (p + r) / dirichletLambda p)
      Filter.atTop (nhds 1) := by
  have hnum : Filter.Tendsto (fun p : ℝ ↦ dirichletLambda (p + r)) Filter.atTop (nhds 1) :=
    tendsto_dirichletLambda_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
  simpa [Pi.div_def] using hnum.div tendsto_dirichletLambda_atTop one_ne_zero

private lemma tendsto_shift_linear_div_atTop (r : ℝ) :
    Filter.Tendsto (fun u : ℝ ↦ (u + r - 1) / (u - 1)) Filter.atTop (nhds 1) := by
  have hsub : Filter.Tendsto (fun u : ℝ ↦ u - 1) Filter.atTop Filter.atTop :=
    tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  have hinv : Filter.Tendsto (fun u : ℝ ↦ 1 + r * (u - 1)⁻¹) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_inv_atTop_zero.comp hsub).const_mul r)
  refine hinv.congr' (eventually_gt_atTop (1 : ℝ) |>.mono fun u hu ↦ ?_)
  dsimp only
  field_simp [sub_ne_zero.mpr hu.ne']
  ring

/-- Limit at infinity of the weighted shift ratio:
`((p + r - 1) * λ(p + r)) / ((p - 1) * λ(p)) → 1` as `p → ∞`. -/
theorem tendsto_sub_one_mul_dirichletLambda_div_shift_atTop (r : ℝ) :
    Filter.Tendsto
      (fun p : ℝ ↦ ((p + r - 1) * dirichletLambda (p + r)) / ((p - 1) * dirichletLambda p))
      Filter.atTop (nhds 1) := by
  have hprod : Filter.Tendsto
      (fun u : ℝ ↦ ((u + r - 1) / (u - 1)) * (dirichletLambda (u + r) / dirichletLambda u))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_shift_linear_div_atTop r).mul (tendsto_dirichletLambda_div_shift_atTop r)
  refine hprod.congr' (eventually_gt_atTop (1 : ℝ) |>.mono fun u hu ↦ ?_)
  dsimp only
  field_simp [sub_ne_zero.mpr hu.ne']

/-- Ratio bounds for Dirichlet's lambda function: for `p > 1` and `r > 0`,
`(p - 1) / (p + r - 1) < λ(p + r) / λ(p) < 1`. -/
theorem dirichletLambda_ratio_bounds {p r : ℝ} (hp : 1 < p) (hr : 0 < r) :
    (p - 1) / (p + r - 1) < dirichletLambda (p + r) / dirichletLambda p ∧
      dirichletLambda (p + r) / dirichletLambda p < 1 := by
  have hmono := strictMonoOn_dirichletLambda_div_shift hr
  have hanti := strictAntiOn_sub_one_mul_dirichletLambda_div_shift hr
  have hlim1 := tendsto_dirichletLambda_div_shift_atTop r
  have hlim2 := tendsto_sub_one_mul_dirichletLambda_div_shift_atTop r
  have hp1_mem : p + 1 ∈ Set.Ioi (1 : ℝ) := by simp only [Set.mem_Ioi]; linarith
  have hup : dirichletLambda (p + r) / dirichletLambda p < 1 := by
    refine lt_of_lt_of_le (hmono hp hp1_mem (lt_add_one p)) ?_
    exact ge_of_tendsto hlim1 (eventually_atTop.mpr ⟨p + 1, fun u hu ↦
      hmono.monotoneOn hp1_mem (by simp only [Set.mem_Ioi]; linarith) hu⟩)
  have hgt1 : 1 < ((p + r - 1) * dirichletLambda (p + r)) / ((p - 1) * dirichletLambda p) := by
    refine lt_of_le_of_lt ?_ (hanti hp hp1_mem (lt_add_one p))
    exact le_of_tendsto hlim2 (eventually_atTop.mpr ⟨p + 1, fun u hu ↦
      hanti.antitoneOn hp1_mem (by simp only [Set.mem_Ioi]; linarith) hu⟩)
  have hfac : (p - 1) / (p + r - 1) < dirichletLambda (p + r) / dirichletLambda p := by
    have hmul := mul_lt_mul_of_pos_left hgt1 (div_pos (by linarith) (by linarith) :
      0 < (p - 1) / (p + r - 1))
    rw [mul_one] at hmul
    have heq : ((p - 1) / (p + r - 1)) *
        (((p + r - 1) * dirichletLambda (p + r)) / ((p - 1) * dirichletLambda p)) =
        dirichletLambda (p + r) / dirichletLambda p := by
      field_simp [(by linarith : p - 1 ≠ 0), (by linarith : p + r - 1 ≠ 0)]
    rwa [heq] at hmul
  exact ⟨hfac, hup⟩

/-- Genuine-carrier counterexample to the display typo on line 797 of `arXiv:2507.10954v1`:
for `r = 1 / 20 > 0`, the literally printed ratio
`p ↦ ((p + r - 1) * λ(p + r + 1)) / ((p - 1) * λ(p))` is not antitone on `(1, ∞)`. -/
theorem not_antitoneOn_sub_one_mul_dirichletLambda_add_one_div_shift :
    ∃ r > (0 : ℝ),
      ¬ AntitoneOn
        (fun p ↦ ((p + r - 1) * dirichletLambda (p + r + 1)) / ((p - 1) * dirichletLambda p))
        (Set.Ioi 1) := by
  refine ⟨1 / 20, by norm_num, fun hanti ↦ ?_⟩
  set g : ℝ → ℝ := fun p ↦
    ((p + 1 / 20 - 1) * dirichletLambda (p + 1 / 20 + 1)) / ((p - 1) * dirichletLambda p)
  have hlim : Filter.Tendsto g Filter.atTop (nhds 1) := by
    have hprod : Filter.Tendsto
        (fun u : ℝ ↦ ((u + (1 / 20 : ℝ) - 1) / (u - 1)) *
          (dirichletLambda (u + (21 / 20)) / dirichletLambda u))
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_shift_linear_div_atTop (1 / 20)).mul
        (tendsto_dirichletLambda_div_shift_atTop (21 / 20))
    refine hprod.congr' (eventually_gt_atTop (1 : ℝ) |>.mono fun u hu ↦ ?_)
    dsimp only [g]
    rw [show u + 1 / 20 + 1 = u + 21 / 20 by ring]
    field_simp [sub_ne_zero.mpr hu.ne']
  have hge1 : 1 ≤ g 2 := le_of_tendsto hlim
    (eventually_atTop.mpr ⟨2, fun u hu ↦
      hanti one_lt_two (by simp only [Set.mem_Ioi]; linarith) hu⟩)
  set C : ℝ := ∑' k : ℕ, (2 * k + 3 : ℝ) ^ (-2 : ℝ)
  have hL2_eq : dirichletLambda 2 = 1 + C := by
    have hs := summable_dirichletLambda_series one_lt_two
    rw [dirichletLambda_eq_tsum 2, hs.tsum_eq_zero_add, Nat.cast_zero, mul_zero, zero_add,
      Real.one_rpow]
    congr 1
    exact tsum_congr fun k ↦ by push_cast; ring_nf
  have hC_ge : (1 / 9 : ℝ) ≤ C := by
    have hsplit := summable_odd_tail_two.tsum_eq_zero_add
    change C = _ at hsplit
    have htail_nn : 0 ≤ ∑' k : ℕ, (2 * ((k + 1 : ℕ) : ℝ) + 3) ^ (-2 : ℝ) :=
      tsum_nonneg fun k ↦ by positivity
    have h0 : (2 * ((0 : ℕ) : ℝ) + 3) ^ (-2 : ℝ) = 1 / 9 := by norm_num
    rw [h0] at hsplit
    linarith
  have hL2_ge : (10 / 9 : ℝ) ≤ dirichletLambda 2 := by linarith
  have hL3_le : dirichletLambda 3 ≤ (dirichletLambda 2 + 2) / 3 := by
    have h3 := dirichletLambda_le_one_add_tail (by norm_num : (2 : ℝ) < 3)
    have hpow3 : (3 : ℝ) ^ (-(3 - 2 : ℝ)) = 1 / 3 := by norm_num
    change dirichletLambda 3 ≤ 1 + (3 : ℝ) ^ (-(3 - 2 : ℝ)) * C at h3
    rw [hpow3] at h3
    linarith
  have h61_lt : dirichletLambda (61 / 20) < dirichletLambda 3 := by
    have hb := (dirichletLambda_ratio_bounds (by norm_num : (1 : ℝ) < 3)
      (by norm_num : (0 : ℝ) < 1 / 20)).2
    rw [show (3 : ℝ) + 1 / 20 = 61 / 20 by norm_num,
      div_lt_one (dirichletLambda_pos (by norm_num))] at hb
    exact hb
  have hg2_lt : g 2 < 1 := by
    dsimp only [g]
    rw [show (2 : ℝ) + 1 / 20 - 1 = 21 / 20 by norm_num,
      show (2 : ℝ) + 1 / 20 + 1 = 61 / 20 by norm_num,
      show ((2 : ℝ) - 1) * dirichletLambda 2 = dirichletLambda 2 by ring,
      div_lt_one (dirichletLambda_pos one_lt_two)]
    linarith
  linarith

private lemma riemannZeta_re_pos {p : ℝ} (hp : 1 < p) : 0 < (riemannZeta p).re := by
  have h1 : 0 < dirichletLambda p := dirichletLambda_pos hp
  have h2 : 0 < 1 - (2 : ℝ) ^ (-p) := by
    rw [sub_pos, Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by linarith))
  rw [dirichletLambda_eq_riemannZeta hp] at h1
  exact (mul_pos_iff_of_pos_left h2).mp h1

/-- Ratio bounds for the Riemann zeta function: for `p > 1` and `r > 0`,
`((p - 1) / (p + r - 1)) * (((2 ^ p - 1) * 2 ^ r) / (2 ^ (p + r) - 1)) < ζ(p + r) / ζ(p)` and
`< ((2 ^ p - 1) * 2 ^ r) / (2 ^ (p + r) - 1)`. -/
theorem riemannZeta_ratio_bounds {p r : ℝ} (hp : 1 < p) (hr : 0 < r) :
    ((p - 1) / (p + r - 1)) * (((2 ^ p - 1) * 2 ^ r) / (2 ^ (p + r) - 1)) <
      (riemannZeta (p + r)).re / (riemannZeta p).re ∧
    (riemannZeta (p + r)).re / (riemannZeta p).re <
      ((2 ^ p - 1) * 2 ^ r) / (2 ^ (p + r) - 1) := by
  have hpr : 1 < p + r := by linarith
  have h2p_gt : (1 : ℝ) < 2 ^ p := Real.one_lt_rpow one_lt_two (by linarith)
  have h2pr_gt : (1 : ℝ) < 2 ^ (p + r) := Real.one_lt_rpow one_lt_two (by linarith)
  have h2p_pos : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos zero_lt_two p
  have h2r_pos : (0 : ℝ) < 2 ^ r := Real.rpow_pos_of_pos zero_lt_two r
  have h2pr_pos : (0 : ℝ) < 2 ^ (p + r) := Real.rpow_pos_of_pos zero_lt_two (p + r)
  have hc_pos : 0 < (((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ r) / ((2 : ℝ) ^ (p + r) - 1) :=
    div_pos (mul_pos (by linarith) h2r_pos) (by linarith)
  have hratio_eq : (riemannZeta (p + r)).re / (riemannZeta p).re =
      (dirichletLambda (p + r) / dirichletLambda p) *
        (((2 ^ p - 1) * 2 ^ r) / (2 ^ (p + r) - 1)) := by
    have hl1 := dirichletLambda_eq_riemannZeta hp
    have hl2 := dirichletLambda_eq_riemannZeta hpr
    have h1m1 : 1 - (2 : ℝ) ^ (-p) = (2 ^ p - 1) / 2 ^ p := by
      rw [Real.rpow_neg zero_le_two]; field_simp [h2p_pos.ne']
    have h1m2 : 1 - (2 : ℝ) ^ (-(p + r)) = (2 ^ (p + r) - 1) / 2 ^ (p + r) := by
      rw [Real.rpow_neg zero_le_two]; field_simp [h2pr_pos.ne']
    have hpow_add : (2 : ℝ) ^ (p + r) = 2 ^ p * 2 ^ r := Real.rpow_add zero_lt_two p r
    rw [← Complex.ofReal_add, hl1, hl2, h1m1, h1m2, hpow_add]
    have hzp : (riemannZeta p).re ≠ 0 := (riemannZeta_re_pos hp).ne'
    have h2p1 : (2 : ℝ) ^ p - 1 ≠ 0 := by linarith
    have h2pr1 : (2 : ℝ) ^ p * (2 : ℝ) ^ r - 1 ≠ 0 := by linarith [hpow_add]
    field_simp [hzp, h2p_pos.ne', h2r_pos.ne', h2p1, h2pr1]
  obtain ⟨hlow, hup⟩ := dirichletLambda_ratio_bounds hp hr
  rw [hratio_eq]
  refine ⟨mul_lt_mul_of_pos_right hlow hc_pos, ?_⟩
  simpa only [one_mul] using mul_lt_mul_of_pos_right hup hc_pos

/-- Bernoulli number ratio bounds: for `n ≥ 1`,
`((2n + 2) * (2n - 1) / π^2) * ((2^(2n) - 1) / (2^(2n + 2) - 1)) < |B_{2n+2}| / |B_{2n}|` and
`< ((2n + 2) * (2n + 1) / π^2) * ((2^(2n) - 1) / (2^(2n + 2) - 1))`. -/
theorem bernoulli_ratio_bounds {n : ℕ} (hn : 1 ≤ n) :
    ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) - 1) / Real.pi ^ 2) *
      ((2 ^ (2 * n) - 1 : ℝ) / (2 ^ (2 * n + 2) - 1 : ℝ)) <
      |bernoulli (2 * n + 2)| / |bernoulli (2 * n)| ∧
    |bernoulli (2 * n + 2)| / |bernoulli (2 * n)| <
      ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) / Real.pi ^ 2) *
        ((2 ^ (2 * n) - 1 : ℝ) / (2 ^ (2 * n + 2) - 1 : ℝ)) := by
  have hn_ne : n ≠ 0 := by omega
  have hn1_ne : n + 1 ≠ 0 := Nat.succ_ne_zero n
  have hp : (1 : ℝ) < 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨hlow, hup⟩ := riemannZeta_ratio_bounds hp zero_lt_two
  have hzeta_even : ∀ k : ℕ, k ≠ 0 →
      (riemannZeta ((2 * k : ℕ) : ℝ)).re =
        2 ^ (2 * k - 1) * Real.pi ^ (2 * k) * |(bernoulli (2 * k) : ℝ)| /
          ((2 * k)! : ℝ) := fun k hk ↦ by
    have hk_pos : (1 : ℝ) < ((2 * k : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      push_cast
      linarith
    have hpos_re : 0 < (riemannZeta ((2 * k : ℕ) : ℝ)).re := riemannZeta_re_pos hk_pos
    have hz := congrArg Complex.re (riemannZeta_two_mul_nat hk)
    have harg : (((2 * k : ℕ) : ℝ) : ℂ) = 2 * (k : ℂ) := by push_cast; rfl
    rw [← harg] at hz
    have hre_val : (riemannZeta ((2 * k : ℕ) : ℝ)).re =
        (-1 : ℝ) ^ (k + 1) * 2 ^ (2 * k - 1) * Real.pi ^ (2 * k) *
          (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) := by
      rw [hz]; norm_cast
    rw [← abs_of_pos hpos_re, hre_val]
    simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hfac_abs : |((2 * k)! : ℝ)| = ((2 * k)! : ℝ) :=
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos (2 * k)))
    rw [abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, hfac_abs]
  have hz1 := hzeta_even n hn_ne
  have hz2 := hzeta_even (n + 1) hn1_ne
  have hcast1 : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; rfl
  have hcast2 : ((2 * (n + 1) : ℕ) : ℝ) = 2 * (n : ℝ) + 2 := by push_cast; ring
  rw [hcast1] at hz1
  rw [hcast2, show 2 * (n + 1) = 2 * n + 2 by ring,
    show 2 * n + 2 - 1 = 2 * n + 1 by omega] at hz2
  have hfac : ((2 * n + 2)! : ℝ) = (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) * ((2 * n)! : ℝ) := by
    rw [show 2 * n + 2 = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hpow2 : (2 : ℝ) ^ (2 * n + 1) = 4 * (2 : ℝ) ^ (2 * n - 1) := by
    rw [show 2 * n + 1 = (2 * n - 1) + 2 by omega, pow_add]; ring
  have hpowpi : Real.pi ^ (2 * n + 2) = Real.pi ^ 2 * Real.pi ^ (2 * n) := by
    rw [pow_add]; ring
  have hzeta_ratio :
      (riemannZeta (((2 * (n : ℝ) : ℝ) : ℂ) + ((2 : ℝ) : ℂ))).re /
          (riemannZeta ((2 * (n : ℝ) : ℝ) : ℂ)).re =
        (4 * Real.pi ^ 2 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) *
          (((|bernoulli (2 * n + 2)| : ℚ) : ℝ) / ((|bernoulli (2 * n)| : ℚ) : ℝ)) := by
    rw [show (((2 * (n : ℝ) : ℝ) : ℂ) + ((2 : ℝ) : ℂ)) =
        ((2 * (n : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl,
      hz2, hz1, hfac, hpow2, hpowpi, Rat.cast_abs, Rat.cast_abs]
    have hpi_ne : Real.pi ^ (2 * n) ≠ 0 := (pow_pos Real.pi_pos _).ne'
    have h2_ne : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := by positivity
    have hfac_ne : ((2 * n)! : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    field_simp [hpi_ne, h2_ne, hfac_ne, (by positivity : (2 * (n : ℝ) + 1) ≠ 0),
      (by positivity : (2 * (n : ℝ) + 2) ≠ 0)]
  have hrpow1 : (2 : ℝ) ^ (2 * (n : ℝ)) = (2 ^ (2 * n) : ℝ) := by
    rw [← Real.rpow_natCast (2 : ℝ) (2 * n)]; push_cast; rfl
  have hrpow2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  have hrpow3 : (2 : ℝ) ^ (2 * (n : ℝ) + 2) = (2 ^ (2 * n + 2) : ℝ) := by
    rw [← Real.rpow_natCast (2 : ℝ) (2 * n + 2)]; push_cast; rfl
  rw [hzeta_ratio, hrpow1, hrpow2, hrpow3] at hlow hup
  have hmult_pos : 0 < ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) / (4 * Real.pi ^ 2) := by
    positivity
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hn1_ne' : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hlow' := mul_lt_mul_of_pos_right hlow hmult_pos
  have hup' := mul_lt_mul_of_pos_right hup hmult_pos
  have hmid_simp :
      (4 * Real.pi ^ 2 / ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1))) *
          (((|bernoulli (2 * n + 2)| : ℚ) : ℝ) / ((|bernoulli (2 * n)| : ℚ) : ℝ)) *
        (((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) / (4 * Real.pi ^ 2)) =
      (((|bernoulli (2 * n + 2)| : ℚ) : ℝ) / ((|bernoulli (2 * n)| : ℚ) : ℝ)) := by
    field_simp [hpi_ne, hn1_ne', show (2 * (n : ℝ) + 2) ≠ 0 by positivity]
  have hlow_simp :
      ((2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 2 - 1)) *
          (((2 ^ (2 * n) - 1 : ℝ) * 4) / (2 ^ (2 * n + 2) - 1 : ℝ)) *
        (((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) / (4 * Real.pi ^ 2)) =
      ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) - 1) / Real.pi ^ 2) *
        ((2 ^ (2 * n) - 1 : ℝ) / (2 ^ (2 * n + 2) - 1 : ℝ)) := by
    rw [show 2 * (n : ℝ) + 2 - 1 = 2 * (n : ℝ) + 1 by ring]
    field_simp [hpi_ne, hn1_ne']
  have hup_simp :
      (((2 ^ (2 * n) - 1 : ℝ) * 4) / (2 ^ (2 * n + 2) - 1 : ℝ)) *
        (((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) / (4 * Real.pi ^ 2)) =
      ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) / Real.pi ^ 2) *
        ((2 ^ (2 * n) - 1 : ℝ) / (2 ^ (2 * n + 2) - 1 : ℝ)) := by
    field_simp [hpi_ne]
  rw [hlow_simp, hmid_simp] at hlow'
  rw [hmid_simp, hup_simp] at hup'
  exact ⟨hlow', hup'⟩

/-- Sharper midpoint convexity inequality for the reciprocal Riemann zeta function: for `p > 1` and
`q > 0`, `1 / ζ(p + q) < alpha / ζ(p) + beta / ζ(p + 2q)`. -/
theorem inv_riemannZeta_add_ineq_sharp {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    1 / (riemannZeta (p + q)).re <
      (((p + q - 1) / (p - 1)) * ((2 ^ (p + q) - 1) / (2 ^ (q + 1) * (2 ^ p - 1)))) /
        (riemannZeta p).re +
      (((p + q - 1) / (p + 2 * q - 1)) *
        ((2 ^ (q - 1) * (2 ^ (p + q) - 1)) / (2 ^ (p + 2 * q) - 1))) /
        (riemannZeta (p + 2 * q)).re := by
  have hconv := strictLogConcaveOnSet_sub_one_mul_dirichletLambda.inv.strictConvexOn
  have hp2q : 1 < p + 2 * q := by linarith
  have hpq : 1 < p + q := by linarith
  have hmid := hconv.2 (hp : p ∈ Set.Ioi 1) (hp2q : p + 2 * q ∈ Set.Ioi 1)
    (by linarith : p ≠ p + 2 * q) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • (p + 2 * q) = p + q by simp; ring] at hmid
  simp only [smul_eq_mul] at hmid
  have h2p_pos : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos zero_lt_two p
  have h2q_pos : (0 : ℝ) < 2 ^ q := Real.rpow_pos_of_pos zero_lt_two q
  have h2pq_pos : (0 : ℝ) < 2 ^ (p + q) := Real.rpow_pos_of_pos zero_lt_two (p + q)
  have h2p_gt : (1 : ℝ) < 2 ^ p := Real.one_lt_rpow one_lt_two (by linarith)
  have h2pq_gt : (1 : ℝ) < 2 ^ (p + q) := Real.one_lt_rpow one_lt_two (by linarith)
  have h2p2q_gt : (1 : ℝ) < 2 ^ (p + 2 * q) := Real.one_lt_rpow one_lt_two (by linarith)
  have hzp_pos : 0 < (riemannZeta p).re := riemannZeta_re_pos hp
  have hzp2q_pos : 0 < (riemannZeta ((p + 2 * q : ℝ) : ℂ)).re := riemannZeta_re_pos hp2q
  have hinv_lam : ∀ u > (1 : ℝ),
      ((u - 1) * dirichletLambda u)⁻¹ =
        (2 ^ u / ((u - 1) * (2 ^ u - 1))) * (1 / (riemannZeta u).re) := fun u hu ↦ by
    rw [dirichletLambda_eq_riemannZeta hu, Real.rpow_neg zero_le_two]
    have h2u_pos : (0 : ℝ) < 2 ^ u := Real.rpow_pos_of_pos zero_lt_two u
    have h2u_gt : (1 : ℝ) < 2 ^ u := Real.one_lt_rpow one_lt_two (by linarith)
    field_simp [h2u_pos.ne', (by linarith : u - 1 ≠ 0), (by linarith : (2 : ℝ) ^ u - 1 ≠ 0),
      (riemannZeta_re_pos hu).ne']
  rw [hinv_lam (p + q) hpq, hinv_lam p hp, hinv_lam (p + 2 * q) hp2q] at hmid
  have hmult_pos : 0 < ((p + q - 1) * (2 ^ (p + q) - 1)) / 2 ^ (p + q) :=
    div_pos (mul_pos (by linarith) (by linarith)) h2pq_pos
  have hmul := mul_lt_mul_of_pos_left hmid hmult_pos
  have hcast_pq : ((p + q : ℝ) : ℂ) = (p : ℂ) + (q : ℂ) := by push_cast; rfl
  have hcast_p2q : ((p + 2 * q : ℝ) : ℂ) = (p : ℂ) + 2 * (q : ℂ) := by push_cast; rfl
  rw [hcast_pq, hcast_p2q] at hmul
  rw [hcast_p2q] at hzp2q_pos
  have hlhs :
      (((p + q - 1) * (2 ^ (p + q) - 1)) / 2 ^ (p + q)) *
        ((2 ^ (p + q) / ((p + q - 1) * (2 ^ (p + q) - 1))) *
          (1 / (riemannZeta ((p : ℂ) + (q : ℂ))).re)) =
      1 / (riemannZeta ((p : ℂ) + (q : ℂ))).re := by
    field_simp [h2pq_pos.ne', (by linarith : p + q - 1 ≠ 0),
      (by linarith : (2 : ℝ) ^ (p + q) - 1 ≠ 0)]
  have hpow_pq : (2 : ℝ) ^ (p + q) = 2 ^ p * 2 ^ q := Real.rpow_add zero_lt_two p q
  have hpow_q1 : (2 : ℝ) ^ (q + 1) = 2 ^ q * 2 := by simpa using Real.rpow_add zero_lt_two q 1
  have hpow_qsub1 : (2 : ℝ) ^ (q - 1) = 2 ^ q / 2 := by
    rw [sub_eq_add_neg, Real.rpow_add zero_lt_two q (-1), Real.rpow_neg_one, div_eq_mul_inv]
  have hpow_p2q : (2 : ℝ) ^ (p + 2 * q) = 2 ^ p * (2 ^ q) ^ 2 := by
    rw [show p + 2 * q = p + (q + q) by ring, Real.rpow_add zero_lt_two p (q + q),
      Real.rpow_add zero_lt_two q q, sq]
  have hrhs :
      (((p + q - 1) * (2 ^ (p + q) - 1)) / 2 ^ (p + q)) *
        ((1 / 2) * ((2 ^ p / ((p - 1) * (2 ^ p - 1))) * (1 / (riemannZeta p).re)) +
          (1 / 2) *
            ((2 ^ (p + 2 * q) / ((p + 2 * q - 1) * (2 ^ (p + 2 * q) - 1))) *
              (1 / (riemannZeta ((p : ℂ) + 2 * (q : ℂ))).re))) =
      (((p + q - 1) / (p - 1)) * ((2 ^ (p + q) - 1) / (2 ^ (q + 1) * (2 ^ p - 1)))) /
        (riemannZeta p).re +
      (((p + q - 1) / (p + 2 * q - 1)) *
        ((2 ^ (q - 1) * (2 ^ (p + q) - 1)) / (2 ^ (p + 2 * q) - 1))) /
        (riemannZeta ((p : ℂ) + 2 * (q : ℂ))).re := by
    rw [hpow_q1, hpow_qsub1, hpow_pq, hpow_p2q]
    have h2p2q1_ne : (2 : ℝ) ^ p * ((2 : ℝ) ^ q) ^ 2 - 1 ≠ 0 := by rw [← hpow_p2q]; linarith
    field_simp [h2p_pos.ne', h2q_pos.ne', (by linarith : p - 1 ≠ 0),
      (by linarith : p + 2 * q - 1 ≠ 0), (by linarith : (2 : ℝ) ^ p - 1 ≠ 0), h2p2q1_ne,
      hzp_pos.ne', hzp2q_pos.ne']
  rwa [hlhs, hrhs] at hmul

/-- Reciprocal Riemann zeta convexity inequality: for `p > 1` and `q > 0`,
`1 / ζ(p + q) < alpha / ζ(p + 2q) + beta / ζ(p)` where
`alpha = ((p + q - 1) / (p - 1)) * ((2 ^ (p + q) - 1) / (2 ^ (q + 1) * (2 ^ p - 1)))` and
`beta = ((p + q - 1) / (p + 2q - 1)) * ((2 ^ (q - 1) * (2 ^ (p + q) - 1)) / (2 ^ (p + 2q) - 1))`.
-/
theorem inv_riemannZeta_add_ineq {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    1 / (riemannZeta (p + q)).re <
      (((p + q - 1) / (p - 1)) * ((2 ^ (p + q) - 1) / (2 ^ (q + 1) * (2 ^ p - 1)))) /
        (riemannZeta (p + 2 * q)).re +
      (((p + q - 1) / (p + 2 * q - 1)) *
        ((2 ^ (q - 1) * (2 ^ (p + q) - 1)) / (2 ^ (p + 2 * q) - 1))) /
        (riemannZeta p).re := by
  set alpha : ℝ :=
    ((p + q - 1) / (p - 1)) * ((2 ^ (p + q) - 1) / (2 ^ (q + 1) * (2 ^ p - 1)))
  set beta : ℝ :=
    ((p + q - 1) / (p + 2 * q - 1)) *
      ((2 ^ (q - 1) * (2 ^ (p + q) - 1)) / (2 ^ (p + 2 * q) - 1))
  have hsharp := inv_riemannZeta_add_ineq_sharp hp hq
  change 1 / (riemannZeta (p + q)).re <
    alpha / (riemannZeta p).re + beta / (riemannZeta (p + 2 * q)).re at hsharp
  have h2p_pos : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos zero_lt_two p
  have h2q_pos : (0 : ℝ) < 2 ^ q := Real.rpow_pos_of_pos zero_lt_two q
  have h2q_gt : (1 : ℝ) < 2 ^ q := Real.one_lt_rpow one_lt_two hq
  have h2p_gt : (1 : ℝ) < 2 ^ p := Real.one_lt_rpow one_lt_two (by linarith)
  have h2pq_gt : (1 : ℝ) < 2 ^ (p + q) := Real.one_lt_rpow one_lt_two (by linarith)
  have h2p2q_gt : (1 : ℝ) < 2 ^ (p + 2 * q) := Real.one_lt_rpow one_lt_two (by linarith)
  have hbeta_pos : 0 < beta := by
    dsimp [beta]
    have hpq1 : 0 < p + q - 1 := by linarith
    have hp2q1 : 0 < p + 2 * q - 1 := by linarith
    have h1 : 0 < (2 : ℝ) ^ (p + q) - 1 := sub_pos.mpr h2pq_gt
    have h2 : 0 < (2 : ℝ) ^ (p + 2 * q) - 1 := sub_pos.mpr h2p2q_gt
    have h3 : (0 : ℝ) < 2 ^ (q - 1) := Real.rpow_pos_of_pos zero_lt_two (q - 1)
    positivity
  have hratio_gt : 1 < alpha / beta := by
    have hpow_q1 : (2 : ℝ) ^ (q + 1) = 2 ^ q * 2 := by simpa using Real.rpow_add zero_lt_two q 1
    have hpow_qsub1 : (2 : ℝ) ^ (q - 1) = 2 ^ q / 2 := by
      rw [sub_eq_add_neg, Real.rpow_add zero_lt_two q (-1), Real.rpow_neg_one, div_eq_mul_inv]
    have hpow_p2q : (2 : ℝ) ^ (p + 2 * q) = 2 ^ p * (2 ^ q) ^ 2 := by
      rw [show p + 2 * q = p + (q + q) by ring, Real.rpow_add zero_lt_two p (q + q),
        Real.rpow_add zero_lt_two q q, sq]
    have hdiv_eq : alpha / beta =
        ((p + 2 * q - 1) / (p - 1)) *
          (((2 : ℝ) ^ p * ((2 : ℝ) ^ q) ^ 2 - 1) / (((2 : ℝ) ^ q) ^ 2 * ((2 : ℝ) ^ p - 1))) := by
      dsimp [alpha, beta]
      rw [hpow_q1, hpow_qsub1, hpow_p2q]
      have h2p2q1_ne : (2 : ℝ) ^ p * ((2 : ℝ) ^ q) ^ 2 - 1 ≠ 0 := by rw [← hpow_p2q]; linarith
      field_simp [h2p_pos.ne', h2q_pos.ne', (by linarith : p - 1 ≠ 0),
        (by linarith : p + q - 1 ≠ 0), (by linarith : p + 2 * q - 1 ≠ 0),
        (by linarith : (2 : ℝ) ^ p - 1 ≠ 0), (by linarith : (2 : ℝ) ^ (p + q) - 1 ≠ 0),
        h2p2q1_ne]
    rw [hdiv_eq]
    have hf1 : 1 < (p + 2 * q - 1) / (p - 1) := (one_lt_div (by linarith)).mpr (by linarith)
    have h2q_sq_gt : (1 : ℝ) < ((2 : ℝ) ^ q) ^ 2 := by nlinarith
    have hf2 : 1 < ((2 : ℝ) ^ p * ((2 : ℝ) ^ q) ^ 2 - 1) /
        (((2 : ℝ) ^ q) ^ 2 * ((2 : ℝ) ^ p - 1)) :=
      (one_lt_div (mul_pos (sq_pos_of_pos h2q_pos) (by linarith))).mpr (by linarith)
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ < _ := mul_lt_mul'' hf1 hf2 zero_le_one zero_le_one
  have halpha_gt : beta < alpha := (one_lt_div hbeta_pos).mp hratio_gt
  have hzeta_lt : (riemannZeta (p + 2 * q)).re < (riemannZeta p).re := by
    have hz_rat := (riemannZeta_ratio_bounds hp (by positivity : 0 < 2 * q)).2
    rw [show ((2 * q : ℝ) : ℂ) = 2 * (q : ℂ) by push_cast; rfl] at hz_rat
    have hpow_p2q : (2 : ℝ) ^ (p + 2 * q) = 2 ^ p * 2 ^ (2 * q) :=
      Real.rpow_add zero_lt_two p (2 * q)
    have h2_2q_gt : (1 : ℝ) < 2 ^ (2 * q) := Real.one_lt_rpow one_lt_two (by positivity)
    have hbound_lt : (((2 : ℝ) ^ p - 1) * (2 : ℝ) ^ (2 * q)) / ((2 : ℝ) ^ (p + 2 * q) - 1) < 1 := by
      rw [div_lt_one (by linarith), hpow_p2q]
      linarith
    exact (div_lt_one (riemannZeta_re_pos hp)).mp (lt_trans hz_rat hbound_lt)
  have hzp2q_pos : 0 < (riemannZeta ((p + 2 * q : ℝ) : ℂ)).re :=
    riemannZeta_re_pos (by linarith)
  rw [show ((p + 2 * q : ℝ) : ℂ) = (p : ℂ) + 2 * (q : ℂ) by push_cast; rfl] at hzp2q_pos
  have hdiff : 0 < (alpha - beta) * (1 / (riemannZeta (p + 2 * q)).re - 1 / (riemannZeta p).re) :=
    mul_pos (sub_pos.mpr halpha_gt)
      (sub_pos.mpr (one_div_lt_one_div_of_lt hzp2q_pos hzeta_lt))
  have hid :
      (alpha / (riemannZeta (p + 2 * q)).re + beta / (riemannZeta p).re) -
        (alpha / (riemannZeta p).re + beta / (riemannZeta (p + 2 * q)).re) =
      (alpha - beta) * (1 / (riemannZeta (p + 2 * q)).re - 1 / (riemannZeta p).re) := by
    ring
  linarith

end DirichletLambdaAndRiemannZeta

end Papers.arxiv_2507_10954
