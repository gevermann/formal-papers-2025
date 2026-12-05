module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamanth Sreekanth, "Contraction Mapping:
   Case Studies", arXiv:2512.01050 (v1), https://arxiv.org/abs/2512.01050v1. Dedicated to the
   public domain (2025) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see Section 4(b) of
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2512_01050.PicardIterates
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Picard–Lindelöf Theorem via Uniform Convergence and Grönwall's Inequality

This module completes the formalization of Section 1 ("The Picard-Lindelof Theorem") of Shamanth
Sreekanth, *"Contraction Mapping: Case Studies"* (`arXiv:2512.01050v1`, lines 132–156, 317–425),
building on `Papers.arxiv_2512_01050.PicardIterates` to prove Cauchy convergence in
`C(Icc (x₀ - h) (x₀ + h), ℝ)`, uniform limit existence, integral Grönwall's inequality,
uniqueness, and a concrete nonlinear benchmark.

## Main declarations

* `Papers.arxiv_2512_01050.supNormIcc`,
  `Papers.arxiv_2512_01050.supNormIcc_eq_norm_continuousMap`: supremum norm on `[u, v]` and
  agreement with the Banach-space norm on `C(Icc u v, ℝ)`.
* `Papers.arxiv_2512_01050.abs_picardIterate_sub_picardIterate_le`,
  `Papers.arxiv_2512_01050.picard_tail_sum_eq_div_mul`,
  `Papers.arxiv_2512_01050.picardIterateCMap`,
  `Papers.arxiv_2512_01050.cauchySeq_picardIterateCMap`,
  `Papers.arxiv_2512_01050.picardLimit`, `Papers.arxiv_2512_01050.continuous_picardLimit`,
  `Papers.arxiv_2512_01050.tendstoUniformlyOn_picardIterate`,
  `Papers.arxiv_2512_01050.isPicardSolutionOn_picardLimit`: Cauchy sequence of Picard iterates in
  `C(Icc (x₀ - h) (x₀ + h), ℝ)`, uniform limit `φ`, and solution property.
* `Papers.arxiv_2512_01050.gronwall_le_exp_integral`,
  `Papers.arxiv_2512_01050.eq_zero_of_le_integral_mul`: integral Grönwall inequality and
  homogeneous corollary.
* `Papers.arxiv_2512_01050.eqOn_of_isPicardSolutionOn`,
  `Papers.arxiv_2512_01050.existsUnique_picardLindelof`,
  `Papers.arxiv_2512_01050.existsUnique_picardLindelof_subtype`,
  `Papers.arxiv_2512_01050.picardLindelof_nonlinear_benchmark`: uniqueness, local existence and
  uniqueness (ambient and domain-subtype forms), and concrete nonlinear benchmark `dy/dx = x + y²`.

## Source correspondence

* Section 1, Definitions 4 & 5 and Equation `(5)` (`\label{powertail}`, lines 317–373):
  `Papers.arxiv_2512_01050.supNormIcc`,
  `Papers.arxiv_2512_01050.abs_picardIterate_sub_picardIterate_le`,
  `Papers.arxiv_2512_01050.picard_tail_sum_eq_div_mul`,
  `Papers.arxiv_2512_01050.cauchySeq_picardIterateCMap`,
  `Papers.arxiv_2512_01050.tendstoUniformlyOn_picardIterate`,
  `Papers.arxiv_2512_01050.isPicardSolutionOn_picardLimit`.
* Section 1, Lemma 1 (lines 406–415) and Theorem (lines 132–156, 375–421):
  `Papers.arxiv_2512_01050.gronwall_le_exp_integral`,
  `Papers.arxiv_2512_01050.eq_zero_of_le_integral_mul`,
  `Papers.arxiv_2512_01050.eqOn_of_isPicardSolutionOn`,
  `Papers.arxiv_2512_01050.existsUnique_picardLindelof`,
  `Papers.arxiv_2512_01050.existsUnique_picardLindelof_subtype`.

## Formalization Notes

In `arXiv:2512.01050v1` Section 1 (lines 346, 350, 353), Equation `(5)`
sums `k = n` to `m - 1` with unparenthesized `Lh^k` and `L^{k-1} M h^k / k!`; for
`|φₘ(x) - φₙ(x)|`, the sharp tail sum is
`∑ k ∈ Finset.Ico n m, L^k M h^{k+1} / (k + 1)! = (M / L) ∑ k ∈ Finset.Ico (n + 1) (m + 1),
(L h)^k / k!` (the latter when `0 < L`), matching the indexed step bound from
`Papers.arxiv_2512_01050.PicardIterates`.
-/

@[expose] public section

namespace Papers.arxiv_2512_01050

open Filter intervalIntegral MeasureTheory Metric Set
open scoped Topology NNReal

private lemma abs_sub_le_of_mem_Icc_symm {x₀ h x : ℝ} (hx : x ∈ Icc (x₀ - h) (x₀ + h)) :
    |x - x₀| ≤ h := abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma hasDerivWithinAt_const_add_integral_Icc {u v x₀ y₀ : ℝ} {g : ℝ → ℝ}
    (hx₀ : x₀ ∈ Icc u v) (hg : ContinuousOn g (Icc u v)) {x : ℝ} (hx : x ∈ Icc u v) :
    HasDerivWithinAt (fun s ↦ y₀ + ∫ t in x₀..s, g t) (g x) (Icc u v) x := by
  have hFact : Fact (x ∈ Icc u v) := ⟨hx⟩
  exact (intervalIntegral.integral_hasDerivWithinAt_right
    (hg.mono (uIcc_subset_Icc hx₀ hx)).intervalIntegrable
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hg x hx)).const_add y₀

/-! ### Supremum norm, exponential tail bound, Cauchy convergence, and uniform limit -/

/-- Supremum (uniform) norm `sup_{x ∈ [u, v]} |g(x)|` of `g : ℝ → ℝ` on `Icc u v`. -/
noncomputable def supNormIcc (u v : ℝ) (g : ℝ → ℝ) : ℝ := sSup ((fun x ↦ |g x|) '' Icc u v)
lemma supNormIcc_def (u v : ℝ) (g : ℝ → ℝ) :
    supNormIcc u v g = sSup ((fun x ↦ |g x|) '' Icc u v) := rfl

/-- `supNormIcc u v g` is nonnegative whenever `u ≤ v`. -/
theorem supNormIcc_nonneg {u v : ℝ} (huv : u ≤ v) (g : ℝ → ℝ) : 0 ≤ supNormIcc u v g := by
  by_cases hbdd : BddAbove ((fun x ↦ |g x|) '' Icc u v)
  · exact (abs_nonneg (g u)).trans (le_csSup hbdd (mem_image_of_mem _ (left_mem_Icc.mpr huv)))
  · rw [supNormIcc, Real.sSup_of_not_bddAbove hbdd]

/-- Pointwise bound `|g x| ≤ supNormIcc u v g` for continuous `g` on `Icc u v`. -/
theorem abs_apply_le_supNormIcc {u v : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc u v))
    {x : ℝ} (hx : x ∈ Icc u v) : |g x| ≤ supNormIcc u v g :=
  le_csSup ((isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn hg)).bddAbove)
    (mem_image_of_mem _ hx)

/-- `supNormIcc u v g` agrees with the Banach-space norm on `C(Icc u v, ℝ)` for `u ≤ v`. -/
theorem supNormIcc_eq_norm_continuousMap {u v : ℝ} (huv : u ≤ v) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc u v)) :
    supNormIcc u v g = ‖(⟨(Icc u v).domRestrict g, hg.domRestrict⟩ : C(Icc u v, ℝ))‖ := by
  set G : C(Icc u v, ℝ) := ⟨(Icc u v).domRestrict g, hg.domRestrict⟩
  refine le_antisymm (csSup_le ((nonempty_Icc.mpr huv).image _) ?_)
    ((ContinuousMap.norm_le G (supNormIcc_nonneg huv g)).mpr fun x ↦ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have hle : ‖G ⟨x, hx⟩‖ ≤ ‖G‖ := G.norm_coe_le_norm ⟨x, hx⟩
    rwa [Real.norm_eq_abs] at hle
  · rw [Real.norm_eq_abs]; exact abs_apply_le_supNormIcc hg x.2

section Convergence

variable {f : EuclideanSpace ℝ (Fin 2) → ℝ} {D : Set (EuclideanSpace ℝ (Fin 2))}
  {x₀ y₀ a b L : ℝ}

/-- Exponential power-series tail bound between Picard iterates `n ≤ m`:
`|φₘ(x) - φₙ(x)| ≤ ∑ k ∈ Finset.Ico n m, L^k * M * h^{k+1} / (k + 1)!`. -/
theorem abs_picardIterate_sub_picardIterate_le (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D)
    (hLip : IsYLipschitzOnWith f D L) (hL : 0 ≤ L) {n m : ℕ} (hnm : n ≤ m) {x : ℝ}
    (hx : x ∈ Icc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
      (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b))) :
    |picardIterate f x₀ y₀ m x - picardIterate f x₀ y₀ n x| ≤
      ∑ k ∈ Finset.Ico n m, L ^ k * picardMaxAbs f x₀ y₀ a b *
        picardStep a b (picardMaxAbs f x₀ y₀ a b) ^ (k + 1) / (k + 1).factorial := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    rw [Finset.sum_Ico_succ_top hnm]
    calc
      |picardIterate f x₀ y₀ (m + 1) x - picardIterate f x₀ y₀ n x|
        = |(picardIterate f x₀ y₀ m x - picardIterate f x₀ y₀ n x) +
            (picardIterate f x₀ y₀ (m + 1) x - picardIterate f x₀ y₀ m x)| := by ring_nf
      _ ≤ |picardIterate f x₀ y₀ m x - picardIterate f x₀ y₀ n x| +
            |picardIterate f x₀ y₀ (m + 1) x - picardIterate f x₀ y₀ m x| := abs_add_le _ _
      _ ≤ _ := add_le_add ih (abs_picardIterate_succ_sub_le_step ha hb hR hf hLip hL m hx)

/-- When `0 < L`, the exponential tail sum reindexes to
`(M / L) * ∑ k ∈ Finset.Ico (n + 1) (m + 1), (L * h)^k / k!`. -/
theorem picard_tail_sum_eq_div_mul {M h : ℝ} (hL : 0 < L) (n m : ℕ) :
    (∑ k ∈ Finset.Ico n m, L ^ k * M * h ^ (k + 1) / (k + 1).factorial) =
      (M / L) * ∑ k ∈ Finset.Ico (n + 1) (m + 1), (L * h) ^ k / k.factorial := by
  rw [Finset.sum_congr rfl fun k _ ↦ picardIterate_step_bound_eq_div_mul hL k, ← Finset.mul_sum,
    ← Finset.sum_Ico_add' (fun k ↦ (L * h) ^ k / k.factorial) n m 1]

/-- The `n`-th Picard iterate bundled in the Banach space `C(Icc (x₀ - h) (x₀ + h), ℝ)`. -/
noncomputable def picardIterateCMap (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D) (n : ℕ) :
    C(Icc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
      (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b)), ℝ) :=
  ⟨(Icc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
      (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b))).domRestrict (picardIterate f x₀ y₀ n),
    (continuousOn_picardIterate ha hb hR hf n).domRestrict⟩
lemma picardIterateCMap_def (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D) (n : ℕ) :
    picardIterateCMap ha hb hR hf n =
      ⟨(Icc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
          (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b))).domRestrict (picardIterate f x₀ y₀ n),
        (continuousOn_picardIterate ha hb hR hf n).domRestrict⟩ := rfl
@[simp, grind =] lemma picardIterateCMap_apply (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D) (n : ℕ)
    (x : Icc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
      (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b))) :
    picardIterateCMap ha hb hR hf n x = picardIterate f x₀ y₀ n x.1 := rfl

/-- Under `IsYLipschitzOnWith f D L` (`0 ≤ L`), `picardIterateCMap` is a Cauchy sequence in
`C(Icc (x₀ - h) (x₀ + h), ℝ)`. -/
theorem cauchySeq_picardIterateCMap (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D)
    (hLip : IsYLipschitzOnWith f D L) (hL : 0 ≤ L) :
    CauchySeq (picardIterateCMap ha hb hR hf) := by
  set M := picardMaxAbs f x₀ y₀ a b; set h := picardStep a b M
  have hM0 : 0 ≤ M := picardMaxAbs_nonneg ha.le hb.le
  have hh0 : 0 ≤ h := (picardStep_pos M ha hb).le
  let d : ℕ → ℝ := fun n ↦ L ^ n * M * h ^ (n + 1) / (n + 1).factorial
  refine cauchySeq_of_dist_le_of_summable d (fun n ↦ ?_) ?_
  · rw [ContinuousMap.dist_le (by positivity)]
    intro x; rw [Real.dist_eq, abs_sub_comm]
    exact abs_picardIterate_succ_sub_le_step ha hb hR hf hLip hL n x.2
  · refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (L * h)).mul_left (M * h))
    have hfac : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) :=
      by exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    have hfac_pos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    calc
      d n = (M * h) * ((L * h) ^ n / (n + 1).factorial) := by
        dsimp [d]; rw [mul_pow, pow_succ]; ring
      _ ≤ (M * h) * ((L * h) ^ n / n.factorial) := by gcongr

/-- Uniform limit `φ : ℝ → ℝ` of Picard's iterates on `Icc (x₀ - h) (x₀ + h)`, extended
continuously to `ℝ` via projection onto `Icc (x₀ - h) (x₀ + h)`. -/
noncomputable def picardLimit (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D) (x : ℝ) : ℝ :=
  (limUnder Filter.atTop (picardIterateCMap ha hb hR hf))
    (Set.projIcc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
      (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b))
      (sub_picardStep_le_add (picardMaxAbs f x₀ y₀ a b) ha hb) x)
lemma picardLimit_def (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D) (x : ℝ) :
    picardLimit ha hb hR hf x =
      (limUnder Filter.atTop (picardIterateCMap ha hb hR hf))
        (Set.projIcc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
          (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b))
          (sub_picardStep_le_add (picardMaxAbs f x₀ y₀ a b) ha hb) x) := rfl

/-- `picardLimit ha hb hR hf` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_picardLimit (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D) :
    Continuous (picardLimit ha hb hR hf) :=
  (limUnder Filter.atTop (picardIterateCMap ha hb hR hf)).continuous.comp continuous_projIcc

/-- Picard's iterates converge uniformly to `picardLimit` on `Icc (x₀ - h) (x₀ + h)`. -/
theorem tendstoUniformlyOn_picardIterate (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D)
    (hLip : IsYLipschitzOnWith f D L) (hL : 0 ≤ L) :
    TendstoUniformlyOn (picardIterate f x₀ y₀) (picardLimit ha hb hR hf) Filter.atTop
      (Icc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
        (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b))) := by
  set Φ := limUnder Filter.atTop (picardIterateCMap ha hb hR hf)
  have htend := (cauchySeq_picardIterateCMap ha hb hR hf hLip hL).tendsto_limUnder
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp htend ε hε] with n hn x hx
  let xSub : Icc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
      (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b)) := ⟨x, hx⟩
  have hφ : picardLimit ha hb hR hf x = Φ xSub := by rw [picardLimit_def, Set.projIcc_of_mem]
  calc
    dist (picardLimit ha hb hR hf x) (picardIterate f x₀ y₀ n x)
      = dist (picardIterateCMap ha hb hR hf n xSub) (Φ xSub) := by
          rw [hφ, picardIterateCMap_apply, dist_comm]
    _ ≤ dist (picardIterateCMap ha hb hR hf n) Φ := ContinuousMap.dist_apply_le_dist xSub
    _ < ε := hn

/-- `picardLimit` solves the IVP on `Icc (x₀ - h) (x₀ + h)` with values in `Icc (y₀ - b) (y₀ + b)`
and graph inside `picardRect x₀ y₀ a b`. -/
theorem isPicardSolutionOn_picardLimit (ha : 0 < a) (hb : 0 < b)
    (hR : picardRect x₀ y₀ a b ⊆ D) (hf : ContinuousOn f D)
    (hLip : IsYLipschitzOnWith f D L) (hL : 0 ≤ L) :
    let M := picardMaxAbs f x₀ y₀ a b; let h := picardStep a b M
    IsPicardSolutionOn f D x₀ y₀ (Icc (x₀ - h) (x₀ + h)) (picardLimit ha hb hR hf) ∧
      (∀ x ∈ Icc (x₀ - h) (x₀ + h), picardLimit ha hb hR hf x ∈ Icc (y₀ - b) (y₀ + b)) ∧
      ∀ x ∈ Icc (x₀ - h) (x₀ + h),
        euclid2 x (picardLimit ha hb hR hf x) ∈ picardRect x₀ y₀ a b := by
  set M := picardMaxAbs f x₀ y₀ a b; set h := picardStep a b M
  set φ := picardLimit ha hb hR hf
  set Φ := limUnder Filter.atTop (picardIterateCMap ha hb hR hf)
  have hh_pos : 0 < h := picardStep_pos M ha hb
  have hunif := tendstoUniformlyOn_picardIterate ha hb hR hf hLip hL
  have htend_cmap := (cauchySeq_picardIterateCMap ha hb hR hf hLip hL).tendsto_limUnder
  have hrect : ∀ x ∈ Icc (x₀ - h) (x₀ + h), euclid2 x (φ x) ∈ picardRect x₀ y₀ a b := fun x hx ↦
    have habs : |φ x - y₀| ≤ b := le_of_tendsto (((hunif.tendsto_at hx).sub_const y₀).abs)
      (Eventually.of_forall fun n ↦ (abs_picardIterate_sub_le ha hb hR hf n hx).2)
    ⟨(abs_sub_le_of_mem_Icc_symm hx).trans (picardStep_le_left a b M), habs⟩
  have hyIcc : ∀ x ∈ Icc (x₀ - h) (x₀ + h), φ x ∈ Icc (y₀ - b) (y₀ + b) := fun x hx ↦ by
    have habs : |φ x - y₀| ≤ b := (hrect x hx).2
    obtain ⟨h1, h2⟩ := abs_le.mp habs; exact ⟨by linarith, by linarith⟩
  have hφ_cont : ContinuousOn φ (Icc (x₀ - h) (x₀ + h)) :=
    (continuous_picardLimit ha hb hR hf).continuousOn
  have hgφ_cont : ContinuousOn (fun t ↦ f (euclid2 t (φ t))) (Icc (x₀ - h) (x₀ + h)) :=
    hf.comp (continuousOn_euclid2_graph hφ_cont) fun t ht ↦ hR (hrect t ht)
  have hint_eq : ∀ x ∈ Icc (x₀ - h) (x₀ + h), φ x = y₀ + ∫ t in x₀..x, f (euclid2 t (φ t)) := by
    intro x hx
    have hpt_succ : Tendsto (fun n ↦ picardIterate f x₀ y₀ (n + 1) x) Filter.atTop (𝓝 (φ x)) :=
      (hunif.tendsto_at hx).comp (tendsto_add_atTop_nat 1)
    have hint_φ : IntervalIntegrable (fun t ↦ f (euclid2 t (φ t))) volume x₀ x :=
      (hgφ_cont.mono (uIcc_subset_Icc ⟨by linarith, by linarith⟩ hx)).intervalIntegrable
    have hdiff_zero : Tendsto (fun n ↦
        |(∫ t in x₀..x, f (euclid2 t (picardIterate f x₀ y₀ n t))) -
          ∫ t in x₀..x, f (euclid2 t (φ t))|) Filter.atTop (𝓝 0) := by
      have hdist0 : Tendsto (fun n ↦ (L * dist (picardIterateCMap ha hb hR hf n) Φ) * |x - x₀|)
          Filter.atTop (𝓝 0) := by
        simpa using ((tendsto_iff_dist_tendsto_zero.mp htend_cmap).const_mul L).mul_const |x - x₀|
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hdist0
      rw [← intervalIntegral.integral_sub
        (intervalIntegrable_comp_picardIterate ha hb hR hf n hx) hint_φ, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      have htI := uIcc_subset_Icc ⟨by linarith, by linarith⟩ hx (uIoc_subset_uIcc ht)
      let tSub : Icc (x₀ - picardStep a b (picardMaxAbs f x₀ y₀ a b))
          (x₀ + picardStep a b (picardMaxAbs f x₀ y₀ a b)) := ⟨t, htI⟩
      have hφt : φ t = Φ tSub := by
        change picardLimit ha hb hR hf t = Φ tSub; rw [picardLimit_def, Set.projIcc_of_mem]
      rw [Real.norm_eq_abs]
      calc
        |f (euclid2 t (picardIterate f x₀ y₀ n t)) - f (euclid2 t (φ t))|
          ≤ L * |picardIterate f x₀ y₀ n t - φ t| :=
            hLip t _ _ (hR (euclid2_picardIterate_mem_picardRect ha hb hR hf n htI))
              (hR (hrect t htI))
        _ = L * dist (picardIterateCMap ha hb hR hf n tSub) (Φ tSub) := by
            rw [hφt, ← picardIterateCMap_apply ha hb hR hf n tSub, Real.dist_eq]
        _ ≤ L * dist (picardIterateCMap ha hb hR hf n) Φ :=
            mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist tSub) hL
    exact tendsto_nhds_unique hpt_succ (tendsto_const_nhds.add
      (tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using hdiff_zero)))
  exact ⟨(isPicardSolutionOn_iff_integral hh_pos hf).mpr ⟨hφ_cont, fun t ht ↦ hR (hrect t ht),
    hint_eq⟩, hyIcc, hrect⟩

end Convergence

/-! ### Integral Grönwall's inequality -/

/-- Integral Grönwall's inequality: if `z, A : ℝ → ℝ` are continuous and nonnegative on `Icc a b`
(`a ≤ b`), `0 ≤ C`, and `z x ≤ C + ∫ t in a..x, A t * z t` on `Icc a b`, then
`z x ≤ C * Real.exp (∫ t in a..x, A t)` on `Icc a b`. -/
theorem gronwall_le_exp_integral {a b C : ℝ} {z A : ℝ → ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hz_cont : ContinuousOn z (Icc a b)) (hz_nonneg : ∀ x ∈ Icc a b, 0 ≤ z x)
    (hA_cont : ContinuousOn A (Icc a b)) (hA_nonneg : ∀ x ∈ Icc a b, 0 ≤ A x)
    (h_ineq : ∀ x ∈ Icc a b, z x ≤ C + ∫ t in a..x, A t * z t) :
    ∀ x ∈ Icc a b, z x ≤ C * Real.exp (∫ t in a..x, A t) := by
  have hAz_cont : ContinuousOn (fun t ↦ A t * z t) (Icc a b) := hA_cont.mul hz_cont
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  have h_eps : ∀ ε > 0, ∀ x ∈ Icc a b, z x ≤ (C + ε) * Real.exp (∫ t in a..x, A t) := by
    intro ε hε x hx
    let V : ℝ → ℝ := fun s ↦ (C + ε) + ∫ t in a..s, A t * z t
    have hCε_pos : 0 < C + ε := add_pos_of_nonneg_of_pos hC hε
    have hV_pos : ∀ s ∈ Icc a b, 0 < V s := fun s hs ↦ by
      have hint_nonneg : 0 ≤ ∫ t in a..s, A t * z t :=
        intervalIntegral.integral_nonneg hs.1 fun t ht ↦
          mul_nonneg (hA_nonneg t ⟨ht.1, ht.2.trans hs.2⟩) (hz_nonneg t ⟨ht.1, ht.2.trans hs.2⟩)
      linarith
    have hV_deriv : ∀ s ∈ Icc a b, HasDerivWithinAt V (A s * z s) (Icc a b) s :=
      fun s hs ↦ hasDerivWithinAt_const_add_integral_Icc ha_mem hAz_cont hs
    have hlog_deriv : ∀ s ∈ Icc a b,
        HasDerivWithinAt (fun u ↦ Real.log (V u)) (A s * z s / V s) (Icc a b) s := fun s hs ↦
      ((Real.hasDerivAt_log (hV_pos s hs).ne').comp_hasDerivWithinAt s
        (hV_deriv s hs)).congr_deriv (by ring)
    have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
    have hquot_int : IntervalIntegrable (fun t ↦ A t * z t / V t) volume a x :=
      ((hAz_cont.mono hsub).div ((HasDerivWithinAt.continuousOn hV_deriv).mono hsub)
        fun t ht ↦ (hV_pos t (hsub ht)).ne').intervalIntegrable_of_Icc hx.1
    have hA_int : IntervalIntegrable A volume a x :=
      (hA_cont.mono hsub).intervalIntegrable_of_Icc hx.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx.1
      ((HasDerivWithinAt.continuousOn hlog_deriv).mono hsub)
      (fun t ht ↦ ((hlog_deriv t ⟨ht.1.le, ht.2.le.trans hx.2⟩).hasDerivAt
        (Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hx.2))).hasDerivWithinAt) hquot_int
    have hmono : ∫ t in a..x, A t * z t / V t ≤ ∫ t in a..x, A t :=
      intervalIntegral.integral_mono_on hx.1 hquot_int hA_int fun t ht ↦
        (div_le_iff₀ (hV_pos t (hsub ht))).mpr (mul_le_mul_of_nonneg_left
          ((h_ineq t (hsub ht)).trans (by dsimp [V]; linarith)) (hA_nonneg t (hsub ht)))
    have hVa : V a = C + ε := by simp [V]
    have hlog_le : Real.log (V x) ≤ Real.log (C + ε) + ∫ t in a..x, A t := by
      linarith [hftc, hmono, congrArg Real.log hVa]
    have hexp_le : V x ≤ (C + ε) * Real.exp (∫ t in a..x, A t) := by
      have hexp := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (hV_pos x hx), Real.exp_add, Real.exp_log hCε_pos] at hexp
    exact ((h_ineq x hx).trans (by dsimp [V]; linarith)).trans hexp_le
  intro x hx; by_contra! hlt
  set E := Real.exp (∫ t in a..x, A t)
  have hE_pos : 0 < E := Real.exp_pos _
  let ε : ℝ := (z x - C * E) / (2 * E)
  have hbound := h_eps ε (div_pos (sub_pos.mpr hlt) (by positivity)) x hx
  have hcalc : (C + ε) * E = (z x + C * E) / 2 := by dsimp [ε]; field_simp; ring
  linarith

/-- Homogeneous Grönwall corollary (`C = 0`): if `0 ≤ z x ≤ ∫ t in a..x, A t * z t` on `Icc a b`
with `z, A` continuous and nonnegative, then `z` vanishes identically on `Icc a b`. -/
theorem eq_zero_of_le_integral_mul {a b : ℝ} {z A : ℝ → ℝ} (hab : a ≤ b)
    (hz_cont : ContinuousOn z (Icc a b)) (hz_nonneg : ∀ x ∈ Icc a b, 0 ≤ z x)
    (hA_cont : ContinuousOn A (Icc a b)) (hA_nonneg : ∀ x ∈ Icc a b, 0 ≤ A x)
    (h_ineq : ∀ x ∈ Icc a b, z x ≤ ∫ t in a..x, A t * z t) :
    ∀ x ∈ Icc a b, z x = 0 := fun x hx ↦ by
  have hle := gronwall_le_exp_integral hab le_rfl hz_cont hz_nonneg hA_cont hA_nonneg
    (fun s hs ↦ by simpa only [zero_add] using h_ineq s hs) x hx
  rw [zero_mul] at hle; exact le_antisymm hle (hz_nonneg x hx)

/-! ### Uniqueness and the Picard–Lindelöf Theorem -/

/-- Uniqueness of solutions to `dy/dx = f(x, y), y(x₀) = y₀` on `Icc (x₀ - h) (x₀ + h)` (`0 < h`)
under continuity of `f` on `D` and `IsYLipschitzOnWith f D L` (`0 ≤ L`). -/
theorem eqOn_of_isPicardSolutionOn {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 2))} {x₀ y₀ h L : ℝ}
    (hh : 0 < h) (hf : ContinuousOn f D) (hLip : IsYLipschitzOnWith f D L) (hL : 0 ≤ L)
    {y₁ y₂ : ℝ → ℝ}
    (hy₁ : IsPicardSolutionOn f D x₀ y₀ (Icc (x₀ - h) (x₀ + h)) y₁)
    (hy₂ : IsPicardSolutionOn f D x₀ y₀ (Icc (x₀ - h) (x₀ + h)) y₂) :
    Set.EqOn y₁ y₂ (Icc (x₀ - h) (x₀ + h)) := by
  obtain ⟨hy₁_cont, hy₁_mem, hy₁_int⟩ := (isPicardSolutionOn_iff_integral hh hf).mp hy₁
  obtain ⟨hy₂_cont, hy₂_mem, hy₂_int⟩ := (isPicardSolutionOn_iff_integral hh hf).mp hy₂
  have hg₁_cont : ContinuousOn (fun t ↦ f (euclid2 t (y₁ t))) (Icc (x₀ - h) (x₀ + h)) :=
    hf.comp (continuousOn_euclid2_graph hy₁_cont) hy₁_mem
  have hg₂_cont : ContinuousOn (fun t ↦ f (euclid2 t (y₂ t))) (Icc (x₀ - h) (x₀ + h)) :=
    hf.comp (continuousOn_euclid2_graph hy₂_cont) hy₂_mem
  have hsub_int : ∀ x ∈ Icc (x₀ - h) (x₀ + h),
      y₁ x - y₂ x = ∫ t in x₀..x, (f (euclid2 t (y₁ t)) - f (euclid2 t (y₂ t))) := fun x hx ↦ by
    have hsub : uIcc x₀ x ⊆ Icc (x₀ - h) (x₀ + h) :=
      uIcc_subset_Icc ⟨by linarith, by linarith⟩ hx
    rw [hy₁_int x hx, hy₂_int x hx, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hg₁_cont.mono hsub).intervalIntegrable
        (hg₂_cont.mono hsub).intervalIntegrable]
  intro x hx; rcases le_total x₀ x with hle | hle
  · let z : ℝ → ℝ := fun s ↦ |y₁ s - y₂ s|
    have hz_cont : ContinuousOn z (Icc x₀ (x₀ + h)) :=
      ((hy₁_cont.sub hy₂_cont).abs).mono fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
    have hz_zero := eq_zero_of_le_integral_mul (a := x₀) (b := x₀ + h) (A := fun _ ↦ L)
      (by linarith) hz_cont (fun _ _ ↦ abs_nonneg _) continuousOn_const (fun _ _ ↦ hL)
      (fun s hs ↦ by
        have hmaj_int : IntervalIntegrable (fun t ↦ L * z t) volume x₀ s :=
          (continuousOn_const.mul
            (hz_cont.mono (Icc_subset_Icc_right hs.2))).intervalIntegrable_of_Icc hs.1
        dsimp [z]; rw [hsub_int s ⟨by linarith [hs.1], hs.2⟩, ← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le hs.1 ?_ hmaj_int
        filter_upwards with t ht
        have htI : t ∈ Icc (x₀ - h) (x₀ + h) := ⟨by linarith [ht.1], ht.2.trans hs.2⟩
        rw [Real.norm_eq_abs]; exact hLip t _ _ (hy₁_mem t htI) (hy₂_mem t htI))
      x ⟨hle, hx.2⟩
    exact sub_eq_zero.mp (abs_eq_zero.mp hz_zero)
  · let z : ℝ → ℝ := fun u ↦ |y₁ (x₀ - u) - y₂ (x₀ - u)|
    have hmap : MapsTo (fun u ↦ x₀ - u) (Icc 0 h) (Icc (x₀ - h) (x₀ + h)) :=
      fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hz_cont : ContinuousOn z (Icc 0 h) :=
      ((hy₁_cont.sub hy₂_cont).abs).comp (continuous_const.sub continuous_id).continuousOn hmap
    have hz_zero := eq_zero_of_le_integral_mul (a := 0) (b := h) (A := fun _ ↦ L)
      hh.le hz_cont (fun _ _ ↦ abs_nonneg _) continuousOn_const (fun _ _ ↦ hL)
      (fun u hu ↦ by
        have hmaj_int : IntervalIntegrable (fun v ↦ L * z v) volume 0 u :=
          (continuousOn_const.mul
            (hz_cont.mono (Icc_subset_Icc_right hu.2))).intervalIntegrable_of_Icc hu.1
        have hchg : ∫ v in (0 : ℝ)..u,
            (f (euclid2 (x₀ - v) (y₁ (x₀ - v))) - f (euclid2 (x₀ - v) (y₂ (x₀ - v)))) =
            ∫ t in (x₀ - u)..x₀, (f (euclid2 t (y₁ t)) - f (euclid2 t (y₂ t))) := by
          simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left
            (fun t ↦ f (euclid2 t (y₁ t)) - f (euclid2 t (y₂ t))) x₀ (a := 0) (b := u)
        dsimp [z]
        rw [hsub_int (x₀ - u) (hmap hu), intervalIntegral.integral_symm, abs_neg, ← hchg,
          ← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le hu.1 ?_ hmaj_int
        filter_upwards with v hv
        have hvI : x₀ - v ∈ Icc (x₀ - h) (x₀ + h) := hmap ⟨hv.1.le, hv.2.trans hu.2⟩
        rw [Real.norm_eq_abs]; exact hLip (x₀ - v) _ _ (hy₁_mem _ hvI) (hy₂_mem _ hvI))
      (x₀ - x) ⟨sub_nonneg.mpr hle, by linarith [hx.1]⟩
    simpa only [sub_sub_cancel] using sub_eq_zero.mp (abs_eq_zero.mp hz_zero)

/-- **Picard–Lindelöf local existence and uniqueness theorem** (ambient `EuclideanSpace ℝ (Fin 2)`
form): if `f` is continuous on `D` and `y`-Lipschitz on `D` with constant `L ≥ 0`, `(x₀, y₀)` is an
interior point of `D`, and `R = picardRect x₀ y₀ a b ⊆ D` (`a > 0`, `b > 0`), then `picardLimit`
solves the IVP on `Icc (x₀ - h) (x₀ + h)`, has two-sided derivative `f(x₀, y₀)` at `x₀`, keeps
`(x, y x)` in `R`, and is unique on `Icc (x₀ - h) (x₀ + h)` among all solutions in `D`. -/
theorem existsUnique_picardLindelof {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin 2))} {x₀ y₀ a b L : ℝ}
    (hf : ContinuousOn f D) (hLip : IsYLipschitzOnWith f D L) (hL : 0 ≤ L)
    (h₀ : euclid2 x₀ y₀ ∈ interior D)
    (ha : 0 < a) (hb : 0 < b) (hR : picardRect x₀ y₀ a b ⊆ D) :
    let M := picardMaxAbs f x₀ y₀ a b; let h := picardStep a b M
    IsPicardSolutionOn f D x₀ y₀ (Icc (x₀ - h) (x₀ + h)) (picardLimit ha hb hR hf) ∧
      HasDerivAt (picardLimit ha hb hR hf) (f (euclid2 x₀ y₀)) x₀ ∧
      (∀ x ∈ Icc (x₀ - h) (x₀ + h),
        euclid2 x (picardLimit ha hb hR hf x) ∈ picardRect x₀ y₀ a b) ∧
      ∀ y : ℝ → ℝ, IsPicardSolutionOn f D x₀ y₀ (Icc (x₀ - h) (x₀ + h)) y →
        Set.EqOn y (picardLimit ha hb hR hf) (Icc (x₀ - h) (x₀ + h)) := by
  set M := picardMaxAbs f x₀ y₀ a b; set h := picardStep a b M
  set φ := picardLimit ha hb hR hf
  have hh_pos : 0 < h := picardStep_pos M ha hb
  obtain ⟨hsol, _, hrect⟩ := isPicardSolutionOn_picardLimit ha hb hR hf hLip hL
  obtain ⟨_, _, hint_eq⟩ := (isPicardSolutionOn_iff_integral hh_pos hf).mp hsol
  have hf_at : ContinuousAt f (euclid2 x₀ y₀) := hf.continuousAt (mem_interior_iff_mem_nhds.mp h₀)
  have hφ_cont : Continuous φ := continuous_picardLimit ha hb hR hf
  have hφ₀ : φ x₀ = y₀ := hsol.1
  have hg_at : ContinuousAt (fun t ↦ f (euclid2 t (φ t))) x₀ := by
    have heuclid_cont := continuous_euclid2.comp (continuous_id.prodMk hφ_cont)
    have hcenter : euclid2 x₀ (φ x₀) = euclid2 x₀ y₀ := by rw [hφ₀]
    exact ContinuousAt.comp (hcenter ▸ hf_at) heuclid_cont.continuousAt
  have hg_contOn := hf.comp (continuousOn_euclid2_graph hφ_cont.continuousOn)
    fun t ht ↦ hR (hrect t ht)
  have hIcc_nhds : Icc (x₀ - h) (x₀ + h) ∈ 𝓝 x₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hmeas : StronglyMeasurableAtFilter (fun t ↦ f (euclid2 t (φ t))) (𝓝 x₀) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
      (hg_contOn.mono Ioo_subset_Icc_self) x₀ ⟨by linarith, by linarith⟩
  have hderiv_int : HasDerivAt (fun s ↦ y₀ + ∫ t in x₀..s, f (euclid2 t (φ t)))
      (f (euclid2 x₀ y₀)) x₀ := by
    have hd := (intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl hmeas
      hg_at).const_add y₀
    rwa [hφ₀] at hd
  exact ⟨hsol, hderiv_int.congr_of_eventuallyEq
    (Filter.eventually_of_mem hIcc_nhds fun s hs ↦ hint_eq s hs), hrect,
    fun y hy ↦ eqOn_of_isPicardSolutionOn hh_pos hf hLip hL hy hsol⟩

/-- **Picard–Lindelöf local existence and uniqueness theorem** (domain-subtype `f : D → ℝ` form):
extending `f : D → ℝ` by `0` outside `D` produces a solution on `Icc (x₀ - h) (x₀ + h)` that stays
in `R` and is unique on `Icc (x₀ - h) (x₀ + h)` among all domain-valued solutions. -/
theorem existsUnique_picardLindelof_subtype {D : Set (EuclideanSpace ℝ (Fin 2))}
    (f : D → ℝ) {x₀ y₀ a b L : ℝ} (hf : Continuous f)
    (hLip : ∀ (x y₁ y₂ : ℝ) (h₁ : euclid2 x y₁ ∈ D) (h₂ : euclid2 x y₂ ∈ D),
      |f ⟨euclid2 x y₁, h₁⟩ - f ⟨euclid2 x y₂, h₂⟩| ≤ L * |y₁ - y₂|)
    (hL : 0 ≤ L) (h₀ : euclid2 x₀ y₀ ∈ interior D)
    (ha : 0 < a) (hb : 0 < b) (hR : picardRect x₀ y₀ a b ⊆ D) :
    let fExt : EuclideanSpace ℝ (Fin 2) → ℝ := Function.extend Subtype.val f 0
    let M := picardMaxAbs fExt x₀ y₀ a b; let h := picardStep a b M
    ∃ y : ℝ → ℝ, y x₀ = y₀ ∧ HasDerivAt y (f ⟨euclid2 x₀ y₀, interior_subset h₀⟩) x₀ ∧
      (∀ x ∈ Icc (x₀ - h) (x₀ + h), euclid2 x (y x) ∈ picardRect x₀ y₀ a b) ∧
      (∀ x ∈ Icc (x₀ - h) (x₀ + h), ∀ (hxD : euclid2 x (y x) ∈ D),
        HasDerivWithinAt y (f ⟨euclid2 x (y x), hxD⟩) (Icc (x₀ - h) (x₀ + h)) x) ∧
      ∀ z : ℝ → ℝ, z x₀ = y₀ → (∀ x ∈ Icc (x₀ - h) (x₀ + h), euclid2 x (z x) ∈ D) →
        (∀ x ∈ Icc (x₀ - h) (x₀ + h), ∀ (hxD : euclid2 x (z x) ∈ D),
          HasDerivWithinAt z (f ⟨euclid2 x (z x), hxD⟩) (Icc (x₀ - h) (x₀ + h)) x) →
        Set.EqOn z y (Icc (x₀ - h) (x₀ + h)) := by
  classical
  let fExt : EuclideanSpace ℝ (Fin 2) → ℝ := Function.extend Subtype.val f 0
  have hfExt_eq : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ D), fExt p = f ⟨p, hp⟩ :=
    fun p hp ↦ Subtype.val_injective.extend_apply f 0 ⟨p, hp⟩
  have hfExt_cont : ContinuousOn fExt D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hdom : D.domRestrict fExt = f := funext fun q ↦ hfExt_eq q.1 q.2
    rwa [hdom]
  have hfExt_lip : IsYLipschitzOnWith fExt D L := fun x y₁ y₂ h₁ h₂ ↦ by
    rw [hfExt_eq _ h₁, hfExt_eq _ h₂]; exact hLip x y₁ y₂ h₁ h₂
  obtain ⟨hsol, hderiv₀, hrect, huniq⟩ :=
    existsUnique_picardLindelof hfExt_cont hfExt_lip hL h₀ ha hb hR
  refine ⟨picardLimit ha hb hR hfExt_cont, hsol.1, ?_, hrect, fun x hx hxD ↦ ?_,
    fun z hz₀ hzD hz_deriv ↦ huniq z ⟨hz₀, hzD, fun x hx ↦ ?_⟩⟩
  · rwa [hfExt_eq _ (interior_subset h₀)] at hderiv₀
  · have hd := hsol.2.2 x hx; rwa [hfExt_eq _ hxD] at hd
  · rw [hfExt_eq _ (hzD x hx)]; exact hz_deriv x hx (hzD x hx)

/-! ### Concrete nonlinear benchmark (`dy/dx = x + y²`) -/

/-- Non-degenerate nonlinear benchmark verifying all hypotheses and computed step constants of
`existsUnique_picardLindelof` simultaneously for `f(x, y) = x + y²` on `D = (-2, 2)²` around
`(x₀, y₀) = (0, 0)` with `R = [-1, 1]²`, `L = 4`, `M = 2`, and `h = 1/2`. -/
theorem picardLindelof_nonlinear_benchmark :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := {p | |p.ofLp 0| < 2 ∧ |p.ofLp 1| < 2}
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ p.ofLp 0 + p.ofLp 1 ^ 2
    ContinuousOn f D ∧ IsYLipschitzOnWith f D 4 ∧ euclid2 0 0 ∈ interior D ∧
      picardRect 0 0 1 1 ⊆ D ∧ picardMaxAbs f 0 0 1 1 = 2 ∧
      picardStep 1 1 (picardMaxAbs f 0 0 1 1) = 1 / 2 ∧
      ∃ y : ℝ → ℝ, IsPicardSolutionOn f D 0 0 (Icc (-(1 / 2)) (1 / 2)) y ∧
        ∀ z : ℝ → ℝ, IsPicardSolutionOn f D 0 0 (Icc (-(1 / 2)) (1 / 2)) z →
          Set.EqOn z y (Icc (-(1 / 2)) (1 / 2)) := by
  let D : Set (EuclideanSpace ℝ (Fin 2)) := {p | |p.ofLp 0| < 2 ∧ |p.ofLp 1| < 2}
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ p.ofLp 0 + p.ofLp 1 ^ 2
  have hf_cont : ContinuousOn f D :=
    ((PiLp.continuous_apply 2 _ 0).add ((PiLp.continuous_apply 2 _ 1).pow 2)).continuousOn
  have hLip : IsYLipschitzOnWith f D 4 := fun x y₁ y₂ h₁ h₂ ↦ by
    have hy₁ : |y₁| < 2 := h₁.2; have hy₂ : |y₂| < 2 := h₂.2
    have hsum : |y₁ + y₂| ≤ 4 := (abs_add_le y₁ y₂).trans (by linarith)
    calc
      |f (euclid2 x y₁) - f (euclid2 x y₂)| = |(y₁ + y₂) * (y₁ - y₂)| := by dsimp [f]; ring_nf
      _ = |y₁ + y₂| * |y₁ - y₂| := abs_mul (y₁ + y₂) (y₁ - y₂)
      _ ≤ 4 * |y₁ - y₂| := mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  have hD_open : IsOpen D :=
    (isOpen_lt (PiLp.continuous_apply 2 _ 0).abs continuous_const).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 1).abs continuous_const)
  have h₀ : euclid2 0 0 ∈ interior D := by rw [hD_open.interior_eq]; dsimp [D]; norm_num
  have hR : picardRect 0 0 1 1 ⊆ D := fun p hp ↦
    ⟨by simpa using lt_of_le_of_lt (mem_picardRect_iff.mp hp).1 (by norm_num),
      by simpa using lt_of_le_of_lt (mem_picardRect_iff.mp hp).2 (by norm_num)⟩
  have hM : picardMaxAbs f 0 0 1 1 = 2 := by
    refine le_antisymm (csSup_le ((nonempty_picardRect (by norm_num) (by norm_num)).image _) ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩
      have hp0 : |p.ofLp 0| ≤ 1 := by simpa using (mem_picardRect_iff.mp hp).1
      obtain ⟨hp1a, hp1b⟩ :=
        abs_le.mp (by simpa using (mem_picardRect_iff.mp hp).2 : |p.ofLp 1| ≤ 1)
      have hsq : p.ofLp 1 ^ 2 ≤ 1 := by nlinarith
      calc
        |f p| ≤ |p.ofLp 0| + |p.ofLp 1 ^ 2| := abs_add_le _ _
        _ = |p.ofLp 0| + p.ofLp 1 ^ 2 := by rw [abs_of_nonneg (sq_nonneg (p.ofLp 1))]
        _ ≤ 2 := by linarith
    · have hval : |f (euclid2 1 1)| = 2 := by dsimp [f]; norm_num
      exact hval ▸ abs_apply_le_picardMaxAbs (hf_cont.mono hR) (by simp)
  have hh : picardStep 1 1 (picardMaxAbs f 0 0 1 1) = 1 / 2 := by
    rw [hM, picardStep_of_pos (by norm_num)]; norm_num
  obtain ⟨hsol, _, _, huniq⟩ := existsUnique_picardLindelof hf_cont hLip (by norm_num) h₀
    (by norm_num) (by norm_num) hR
  refine ⟨hf_cont, hLip, h₀, hR, hM, hh, picardLimit (by norm_num) (by norm_num) hR hf_cont,
    by simpa only [hh, zero_sub, zero_add] using hsol, fun z hz ↦ ?_⟩
  simpa only [hh, zero_sub, zero_add] using
    huniq z (by simpa only [hh, zero_sub, zero_add] using hz)

end Papers.arxiv_2512_01050
