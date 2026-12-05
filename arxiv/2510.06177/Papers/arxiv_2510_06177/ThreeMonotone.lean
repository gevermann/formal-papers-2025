module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan R. Pearse, Howard Bondell,
   "Power-divergence copulas: A new class of Archimedean copulas, with an insurance
   application", arXiv:2510.06177 (v1), https://arxiv.org/abs/2510.06177. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06177.Multivariate

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.Continuous

/-!
# Three-Monotonicity, Trivariate Power-Divergence Copulas, and Sharp `d ≥ 3` Threshold

This module formalizes the convexity phase transition of $-(\phi_\lambda^{[-1]})'$ at
$\lambda = -1 / 2$ (`lem_fails_to_be_convex`: antitone on $(0, \infty)$ for $-1 < \lambda \le 0$,
convex on $(0, \infty)$ for $-1 < \lambda \le -1 / 2$, and non-convex for $-1 / 2 < \lambda \le 0$),
proves that `pdMultiOp lam 3` defines a valid trivariate copula (`thm_three_monotone`,
`pdThreeCopula`) for $-1 < \lambda \le -1 / 2$, extends $3$-monotonicity and trivariate copula
validity to $\lambda < -1$ and hence all $\lambda \le -1 / 2$
(`convexOn_neg_deriv_pdPseudoInv_of_lt_neg_one`, `isMultivariateCopula_pdMultiOp_three_of_le`),
and proves that for every $\lambda > -1 / 2$ and every dimension $d \ge 3$, `pdMultiOp lam d`
fails to be a multivariate $d$-copula (`not_isMultivariateCopula_pdMultiOp_of_gt_neg_half`),
yielding the sharp trivariate characterization `isMultivariateCopula_pdMultiOp_three_iff`.

## Main declarations

* `Papers.«arxiv-2510.06177».lem_fails_to_be_convex`:
  antitonicity of $-(\phi_\lambda^{[-1]})'$ on $(0, \infty)$ for $-1 < \lambda \le 0$, convexity on
  $(0, \infty)$ for $-1 < \lambda \le -1 / 2$, and failure of convexity for
  $-1 / 2 < \lambda \le 0$.
* `Papers.«arxiv-2510.06177».thm_three_monotone`:
  proof that `pdMultiOp lam 3` is a valid $3$-dimensional copula for $-1 < \lambda \le -1 / 2$.
* `Papers.«arxiv-2510.06177».pdThreeCopula`, `Papers.«arxiv-2510.06177».pdThreeCopula_apply`:
  bundled $3$-dimensional power-divergence copula and pointwise evaluation.
* `Papers.«arxiv-2510.06177».antitoneOn_neg_deriv_pdPseudoInv_of_lt_neg_one`,
  `Papers.«arxiv-2510.06177».convexOn_neg_deriv_pdPseudoInv_of_lt_neg_one`,
  `Papers.«arxiv-2510.06177».isMultivariateCopula_pdMultiOp_three_of_le`:
  extension of $3$-monotonicity to $\lambda < -1$ and trivariate copula validity for all
  $\lambda \le -1 / 2$.
* `Papers.«arxiv-2510.06177».not_isMultivariateCopula_pdMultiOp_of_gt_neg_half`,
  `Papers.«arxiv-2510.06177».isMultivariateCopula_pdMultiOp_three_iff`:
  non-existence of multivariate $d$-copulas ($d \ge 3$) for all $\lambda > -1 / 2$ and sharp
  equivalence `IsMultivariateCopula 3 (pdMultiOp lam 3) ↔ lam ≤ -1 / 2`.

## Source correspondence

Source file: `PearseBondell_ArchCopula_Arxiv.tex`:

* Section 3.8 (`\label{sec:multivariate}`) and Supplement S7 (`\label{sec:proofs}`):
  - Lemma 3.3 (`\label{lem:fails_to_be_convex}`): `lem_fails_to_be_convex`.
  - Theorem 3.6 (`\label{thm:three_monotone}`): `thm_three_monotone`, `pdThreeCopula`.
  - Section 3.8 line 406 (restriction of $\lambda > -0.5$ to $d = 2$ only):
    `not_isMultivariateCopula_pdMultiOp_of_gt_neg_half`, `isMultivariateCopula_pdMultiOp_three_iff`.
  - Section 3.8 line 408 (extension of $3$-monotonicity to $\lambda < -1$):
    `antitoneOn_neg_deriv_pdPseudoInv_of_lt_neg_one`,
    `convexOn_neg_deriv_pdPseudoInv_of_lt_neg_one`,
    `isMultivariateCopula_pdMultiOp_three_of_le`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_06177

/-! ### 1. Convexity Phase Transition at `λ = -1 / 2` -/

private lemma one_lt_rpow_of_mem_Ioo_of_neg {x lam : ℝ} (hx : x ∈ Set.Ioo 0 1)
    (hlam : lam < 0) : 1 < x ^ lam := by
  have hlt1 : x ^ (-lam) < 1 := Real.rpow_lt_one hx.1.le hx.2 (neg_pos.mpr hlam)
  have hpos1 : 0 < x ^ (-lam) := Real.rpow_pos_of_pos hx.1 (-lam)
  rw [← neg_neg lam, Real.rpow_neg hx.1.le]
  exact (one_lt_inv₀ hpos1).mpr hlt1

private lemma hasDerivAt_neg_deriv_pdPseudoInv_of_neg {lam : ℝ} (h1 : -1 < lam) (h2 : lam < 0)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (1 / (lam + 1))) :
    let x := pdPseudoInv lam t
    HasDerivAt (fun y ↦ -deriv (pdPseudoInv lam) y)
      (lam ^ 3 * x ^ (lam - 1) / (x ^ lam - 1) ^ 3) t := by
  intro x
  have h0 : lam ≠ 0 := h2.ne
  have h1' : lam ≠ -1 := by linarith
  have hx : x ∈ Set.Ioo 0 1 := pdPseudoInv_mem_Ioo_of_mem_Ioo h1 ht
  have hx_deriv : HasDerivAt (pdPseudoInv lam) (lam / (x ^ lam - 1)) t := by
    have hd := hasDerivAt_pdPseudoInv_of_mem_Ioo h1 ht
    rwa [pdGenDeriv_of_ne h0 h1', inv_div] at hd
  have hsub_pos : 0 < x ^ lam - 1 := sub_pos.mpr (one_lt_rpow_of_mem_Ioo_of_neg hx h2)
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ lam) (lam * x ^ (lam - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
  have hinv : HasDerivAt (fun y : ℝ ↦ (y ^ lam - 1)⁻¹)
      (-(lam * x ^ (lam - 1)) / (x ^ lam - 1) ^ 2) x :=
    (hpow.sub_const (1 : ℝ)).inv hsub_pos.ne'
  have houter : HasDerivAt (fun y : ℝ ↦ -lam / (y ^ lam - 1))
      (lam ^ 2 * x ^ (lam - 1) / (x ^ lam - 1) ^ 2) x := by
    convert hinv.const_mul (-lam) using 1
    · ext y; rw [div_eq_mul_inv]
    · ring
  have hcomp := houter.comp t hx_deriv
  have hev : (fun y ↦ -deriv (pdPseudoInv lam) y) =ᶠ[𝓝 t]
      (fun y ↦ -lam / ((pdPseudoInv lam y) ^ lam - 1)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    rw [(hasDerivAt_pdPseudoInv_of_mem_Ioo h1 hy).deriv, pdGenDeriv_of_ne h0 h1', inv_div]
    ring
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [div_mul_div_comm, ← pow_succ]
  have hnum_eq : lam ^ 2 * x ^ (lam - 1) * lam = lam ^ 3 * x ^ (lam - 1) := by ring
  rw [hnum_eq]

private lemma hasDerivAt_second_neg_deriv_pdPseudoInv_of_neg {lam : ℝ} (h1 : -1 < lam)
    (h2 : lam < 0) {t : ℝ} (ht : t ∈ Set.Ioo 0 (1 / (lam + 1))) :
    let x := pdPseudoInv lam t
    HasDerivAt (fun y ↦ lam ^ 3 * (pdPseudoInv lam y) ^ (lam - 1) /
        ((pdPseudoInv lam y) ^ lam - 1) ^ 3)
      (lam ^ 4 * x ^ (lam - 2) * ((-2 * lam - 1) * x ^ lam + (1 - lam)) /
        (x ^ lam - 1) ^ 5) t := by
  intro x
  have h0 : lam ≠ 0 := h2.ne
  have h1' : lam ≠ -1 := by linarith
  have hx : x ∈ Set.Ioo 0 1 := pdPseudoInv_mem_Ioo_of_mem_Ioo h1 ht
  have hx_deriv : HasDerivAt (pdPseudoInv lam) (lam / (x ^ lam - 1)) t := by
    have hd := hasDerivAt_pdPseudoInv_of_mem_Ioo h1 ht
    rwa [pdGenDeriv_of_ne h0 h1', inv_div] at hd
  have hsub_pos : 0 < x ^ lam - 1 := sub_pos.mpr (one_lt_rpow_of_mem_Ioo_of_neg hx h2)
  have hnum : HasDerivAt (fun y : ℝ ↦ y ^ (lam - 1)) ((lam - 1) * x ^ (lam - 2)) x := by
    refine (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).congr_deriv ?_
    ring_nf
  have hden : HasDerivAt (fun y : ℝ ↦ (y ^ lam - 1) ^ 3)
      (3 * (x ^ lam - 1) ^ 2 * (lam * x ^ (lam - 1))) x :=
    ((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).sub_const (1 : ℝ)).pow 3
  have hne : x ^ lam - 1 ≠ 0 := hsub_pos.ne'
  have hquot : HasDerivAt (fun y : ℝ ↦ lam ^ 3 * y ^ (lam - 1) / (y ^ lam - 1) ^ 3)
      (lam ^ 3 * x ^ (lam - 2) * ((-2 * lam - 1) * x ^ lam + (1 - lam)) /
        (x ^ lam - 1) ^ 4) x := by
    have hq := (hnum.const_mul (lam ^ 3)).div hden (pow_ne_zero 3 hne)
    refine hq.congr_deriv ?_
    have hpow_eq : x ^ (lam - 1) * x ^ (lam - 1) = x ^ (lam - 2) * x ^ lam := by
      rw [← Real.rpow_add hx.1, ← Real.rpow_add hx.1]
      congr 1
      ring
    have hnum_eq : lam ^ 3 * ((lam - 1) * x ^ (lam - 2)) * (x ^ lam - 1) ^ 3 -
        3 * lam ^ 4 * (x ^ (lam - 2) * x ^ lam) * (x ^ lam - 1) ^ 2 =
        lam ^ 3 * x ^ (lam - 2) * ((-2 * lam - 1) * x ^ lam + (1 - lam)) * (x ^ lam - 1) ^ 2 := by
      ring
    calc (lam ^ 3 * ((lam - 1) * x ^ (lam - 2)) * (x ^ lam - 1) ^ 3 -
            lam ^ 3 * x ^ (lam - 1) * (3 * (x ^ lam - 1) ^ 2 * (lam * x ^ (lam - 1)))) /
          ((x ^ lam - 1) ^ 3) ^ 2
        = (lam ^ 3 * ((lam - 1) * x ^ (lam - 2)) * (x ^ lam - 1) ^ 3 -
            3 * lam ^ 4 * (x ^ (lam - 1) * x ^ (lam - 1)) * (x ^ lam - 1) ^ 2) /
          ((x ^ lam - 1) ^ 3) ^ 2 := by ring
      _ = (lam ^ 3 * ((lam - 1) * x ^ (lam - 2)) * (x ^ lam - 1) ^ 3 -
            3 * lam ^ 4 * (x ^ (lam - 2) * x ^ lam) * (x ^ lam - 1) ^ 2) /
          ((x ^ lam - 1) ^ 3) ^ 2 := by rw [hpow_eq]
      _ = (lam ^ 3 * x ^ (lam - 2) * ((-2 * lam - 1) * x ^ lam + (1 - lam)) *
            (x ^ lam - 1) ^ 2) / ((x ^ lam - 1) ^ 3) ^ 2 := by rw [hnum_eq]
      _ = lam ^ 3 * x ^ (lam - 2) * ((-2 * lam - 1) * x ^ lam + (1 - lam)) /
            (x ^ lam - 1) ^ 4 := by
          field_simp [hne]
  refine (hquot.comp t hx_deriv).congr_deriv ?_
  rw [div_mul_div_comm, ← pow_succ]
  have hnum_eq : lam ^ 3 * x ^ (lam - 2) * ((-2 * lam - 1) * x ^ lam + (1 - lam)) * lam =
      lam ^ 4 * x ^ (lam - 2) * ((-2 * lam - 1) * x ^ lam + (1 - lam)) := by ring
  rw [hnum_eq]

private lemma convexOn_of_supporting_lines {s : Set ℝ} (hs : Convex ℝ s) (f : ℝ → ℝ)
    (hsupp : ∀ y ∈ s, ∃ m : ℝ, ∀ x ∈ s, f y + m * (x - y) ≤ f x) :
    ConvexOn ℝ s f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain ⟨m, hm⟩ := hsupp (a • x + b • y) (hs hx hy ha hb hab)
  have h1 : a * (f (a * x + b * y) + m * (x - (a * x + b * y))) ≤ a * f x := by
    simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left (hm x hx) ha
  have h2 : b * (f (a * x + b * y) + m * (y - (a * x + b * y))) ≤ b * f y := by
    simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left (hm y hy) hb
  simp only [smul_eq_mul]
  calc f (a * x + b * y)
      = (a + b) * f (a * x + b * y) := by rw [hab, one_mul]
    _ = a * (f (a * x + b * y) + m * (x - (a * x + b * y))) +
          b * (f (a * x + b * y) + m * (y - (a * x + b * y))) := by
        have hzero : m * (a * x + b * y - (a + b) * (a * x + b * y)) = 0 := by rw [hab]; ring
        linear_combination -hzero
    _ ≤ a * f x + b * f y := add_le_add h1 h2

private lemma tangent_le_of_convexOn {s : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ s f) {x y f' : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) (hd : HasDerivAt f f' x) :
    f x + f' * (y - x) ≤ f y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hsl : f' ≤ slope f x y := hf.le_slope_of_hasDerivAt hx hy hxy hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hsl
    linarith
  · simp
  · have hsl : slope f y x ≤ f' := hf.slope_le_of_hasDerivAt hy hx hyx hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyx)] at hsl
    linarith

private lemma antitoneOn_neg_deriv_pdPseudoInv {lam : ℝ} (h1 : -1 < lam) (h2 : lam ≤ 0) :
    AntitoneOn (fun t ↦ -deriv (pdPseudoInv lam) t) (Set.Ioi 0) := by
  set t₀ : ℝ := 1 / (lam + 1)
  have hnonneg := (lem_derivative_exists h1 h2).2.2
  have hd0 := (lem_derivative_exists h1 h2).2.1
  have hge_zero : ∀ t, t₀ ≤ t → -deriv (pdPseudoInv lam) t = 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hgt
    · rw [hd0, neg_zero]
    · have hzero : pdPseudoInv lam =ᶠ[𝓝 t] fun _ : ℝ ↦ 0 := by
        filter_upwards [eventually_gt_nhds hgt] with y hy
        exact pdPseudoInv_eq_zero_of_ge h1 hy.le
      rw [hzero.deriv_eq, deriv_const, neg_zero]
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  rcases le_or_gt t₀ t₁ with ht₁_ge | ht₁_lt
  · rw [hge_zero t₁ ht₁_ge, hge_zero t₂ (ht₁_ge.trans hle)]
  · rcases le_or_gt t₀ t₂ with ht₂_ge | ht₂_lt
    · rw [hge_zero t₂ ht₂_ge]
      exact hnonneg t₁ ht₁
    · have hx₁ : pdPseudoInv lam t₁ ∈ Set.Ioo 0 1 :=
        pdPseudoInv_mem_Ioo_of_mem_Ioo h1 ⟨ht₁, ht₁_lt⟩
      have hx₂ : pdPseudoInv lam t₂ ∈ Set.Ioo 0 1 :=
        pdPseudoInv_mem_Ioo_of_mem_Ioo h1 ⟨ht₂, ht₂_lt⟩
      have hx_le : pdPseudoInv lam t₂ ≤ pdPseudoInv lam t₁ :=
        antitoneOn_pdPseudoInv lam (le_of_lt ht₁) (le_of_lt ht₂) hle
      have hd_le : pdGenDeriv lam (pdPseudoInv lam t₂) ≤ pdGenDeriv lam (pdPseudoInv lam t₁) := by
        rcases eq_or_lt_of_le hx_le with heq | hlt
        · rw [heq]
        · refine (strictMonoOn_of_deriv_pos (convex_Ioi 0)
            (fun _ hx ↦ (hasDerivAt_pdGenDeriv lam hx).continuousAt.continuousWithinAt)
            (fun y hy ↦ by
              rw [interior_Ioi] at hy
              rw [deriv_pdGenDeriv lam hy]
              exact pdGenSecondDeriv_pos lam hy) hx₂.1 hx₁.1 hlt).le
      have hpos₁ : 0 < -pdGenDeriv lam (pdPseudoInv lam t₁) :=
        neg_pos.mpr (pdGenDeriv_neg_of_mem_Ioo lam hx₁)
      have hinv_le : (-pdGenDeriv lam (pdPseudoInv lam t₂))⁻¹ ≤
          (-pdGenDeriv lam (pdPseudoInv lam t₁))⁻¹ :=
        inv_anti₀ hpos₁ (neg_le_neg hd_le)
      rw [(hasDerivAt_pdPseudoInv_of_mem_Ioo h1 ⟨ht₁, ht₁_lt⟩).deriv,
        (hasDerivAt_pdPseudoInv_of_mem_Ioo h1 ⟨ht₂, ht₂_lt⟩).deriv]
      simpa only [neg_inv] using hinv_le

private lemma convexOn_neg_deriv_pdPseudoInv {lam : ℝ} (h1 : -1 < lam) (h2 : lam ≤ -1 / 2) :
    ConvexOn ℝ (Set.Ioi 0) (fun t ↦ -deriv (pdPseudoInv lam) t) := by
  have hlam_neg : lam < 0 := by linarith
  have h0 : lam ≠ 0 := hlam_neg.ne
  have h1' : lam ≠ -1 := by linarith
  set t₀ : ℝ := 1 / (lam + 1)
  have ht₀_pos : 0 < t₀ := one_div_pos.mpr (by linarith)
  let g : ℝ → ℝ := fun t ↦ -deriv (pdPseudoInv lam) t
  let g₁ : ℝ → ℝ :=
    fun t ↦ lam ^ 3 * (pdPseudoInv lam t) ^ (lam - 1) / ((pdPseudoInv lam t) ^ lam - 1) ^ 3
  let g₂ : ℝ → ℝ := fun t ↦
    lam ^ 4 * (pdPseudoInv lam t) ^ (lam - 2) *
      ((-2 * lam - 1) * (pdPseudoInv lam t) ^ lam + (1 - lam)) /
      ((pdPseudoInv lam t) ^ lam - 1) ^ 5
  have hg_eq : ∀ t ∈ Set.Ioo 0 t₀, g t = -lam / ((pdPseudoInv lam t) ^ lam - 1) := by
    intro t ht
    dsimp [g]
    rw [(hasDerivAt_pdPseudoInv_of_mem_Ioo h1 ht).deriv, pdGenDeriv_of_ne h0 h1', inv_div]
    ring
  have hcont_Ioo : ContinuousOn g (Set.Ioo 0 t₀) := by
    have hcont_rhs : ContinuousOn (fun t ↦ -lam / ((pdPseudoInv lam t) ^ lam - 1))
        (Set.Ioo 0 t₀) := by
      refine ContinuousOn.div continuousOn_const ?_ fun t ht ↦ ?_
      · refine (ContinuousOn.rpow_const ?_ fun t ht ↦
          Or.inl (pdPseudoInv_mem_Ioo_of_mem_Ioo h1 ht).1.ne').sub continuousOn_const
        exact (continuousOn_pdPseudoInv lam).mono fun t ht ↦ ht.1.le
      · have hx := pdPseudoInv_mem_Ioo_of_mem_Ioo h1 ht
        exact (sub_pos.mpr (one_lt_rpow_of_mem_Ioo_of_neg hx hlam_neg)).ne'
    exact hcont_rhs.congr fun t ht ↦ hg_eq t ht
  have hg_t0 : g t₀ = 0 := by
    dsimp [g]
    rw [(lem_derivative_exists h1 (by linarith)).2.1, neg_zero]
  have hcont_Ioc : ContinuousOn g (Set.Ioc 0 t₀) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hsub : Set.Ioc (0 : ℝ) t₀ ⊆ insert t₀ (Set.Ioo 0 t₀) := by
        intro y hy
        rcases eq_or_lt_of_le hy.2 with rfl | hlt'
        · exact Or.inl rfl
        · exact Or.inr ⟨hy.1, hlt'⟩
      refine Tendsto.mono_left ?_ (nhdsWithin_mono t₀ hsub)
      rw [nhdsWithin_insert, tendsto_sup]
      refine ⟨tendsto_pure_left.mpr (by rw [hg_t0]; exact pure_le_nhds 0), ?_⟩
      refine Tendsto.mono_left ?_ (nhdsWithin_mono t₀ Set.Ioo_subset_Iio_self)
      rw [hg_t0]
      have hlim_rhs : Tendsto (fun y ↦ -lam / ((pdPseudoInv lam y) ^ lam - 1))
          (𝓝[<] t₀) (𝓝 0) := by
        have hinv_lim := tendsto_inv_pdGenDeriv_nhdsLT h1 (by linarith)
        have hfun : (fun y : ℝ ↦ (pdGenDeriv lam (pdPseudoInv lam y))⁻¹) =
            fun y : ℝ ↦ lam / ((pdPseudoInv lam y) ^ lam - 1) := by
          ext y; rw [pdGenDeriv_of_ne h0 h1', inv_div]
        rw [hfun] at hinv_lim
        dsimp [t₀]
        simpa [neg_div] using hinv_lim.neg
      refine hlim_rhs.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with y hy
      exact (hg_eq y hy).symm
    · exact ((hcont_Ioo t ⟨ht.1, hlt⟩).continuousAt
        (isOpen_Ioo.mem_nhds ⟨ht.1, hlt⟩)).continuousWithinAt
  have hderiv1 : ∀ t ∈ Set.Ioo 0 t₀, HasDerivAt g (g₁ t) t :=
    fun t ht ↦ hasDerivAt_neg_deriv_pdPseudoInv_of_neg h1 hlam_neg ht
  have hderiv2 : ∀ t ∈ Set.Ioo 0 t₀, HasDerivAt g₁ (g₂ t) t :=
    fun t ht ↦ hasDerivAt_second_neg_deriv_pdPseudoInv_of_neg h1 hlam_neg ht
  have hconv_Ioc : ConvexOn ℝ (Set.Ioc 0 t₀) g := by
    refine convexOn_of_deriv2_nonneg (convex_Ioc 0 t₀) hcont_Ioc ?_ ?_ ?_
    · rw [interior_Ioc]
      exact fun t ht ↦ (hderiv1 t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      have heq : Set.EqOn (deriv g) g₁ (Set.Ioo 0 t₀) := fun t ht ↦ (hderiv1 t ht).deriv
      rw [differentiableOn_congr heq]
      exact fun t ht ↦ (hderiv2 t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro t ht
      have heq : deriv g =ᶠ[𝓝 t] g₁ := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
        exact (hderiv1 y hy).deriv
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
        heq.deriv_eq, (hderiv2 t ht).deriv]
      have hx := pdPseudoInv_mem_Ioo_of_mem_Ioo h1 ht
      have hlam4 : 0 ≤ lam ^ 4 := by positivity
      have hrpow1 : 0 ≤ (pdPseudoInv lam t) ^ (lam - 2) := (Real.rpow_pos_of_pos hx.1 _).le
      have hrpow2 : 0 ≤ (pdPseudoInv lam t) ^ lam := (Real.rpow_pos_of_pos hx.1 _).le
      have hfac : 0 ≤ (-2 * lam - 1) * (pdPseudoInv lam t) ^ lam + (1 - lam) :=
        add_nonneg (mul_nonneg (by linarith) hrpow2) (by linarith)
      have hden : 0 < ((pdPseudoInv lam t) ^ lam - 1) ^ 5 :=
        pow_pos (sub_pos.mpr (one_lt_rpow_of_mem_Ioo_of_neg hx hlam_neg)) 5
      exact div_nonneg (mul_nonneg (mul_nonneg hlam4 hrpow1) hfac) hden.le
  have hg_zero_ge : ∀ t, t₀ ≤ t → g t = 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hgt
    · exact hg_t0
    · have hzero : pdPseudoInv lam =ᶠ[𝓝 t] fun _ : ℝ ↦ 0 := by
        filter_upwards [eventually_gt_nhds hgt] with y hy
        exact pdPseudoInv_eq_zero_of_ge h1 hy.le
      simp [g, hzero.deriv_eq]
  have hg_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t := (lem_derivative_exists h1 (by linarith)).2.2
  refine convexOn_of_supporting_lines (convex_Ioi 0) g fun y hy ↦ ?_
  rcases lt_or_ge y t₀ with hy_lt | hy_ge
  · have hm_neg : g₁ y < 0 := by
      have hx := pdPseudoInv_mem_Ioo_of_mem_Ioo h1 ⟨hy, hy_lt⟩
      have hlam3 : lam ^ 3 < 0 := Odd.pow_neg (by decide) hlam_neg
      have hrpow : 0 < (pdPseudoInv lam y) ^ (lam - 1) := Real.rpow_pos_of_pos hx.1 _
      have hden : 0 < ((pdPseudoInv lam y) ^ lam - 1) ^ 3 :=
        pow_pos (sub_pos.mpr (one_lt_rpow_of_mem_Ioo_of_neg hx hlam_neg)) 3
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlam3 hrpow) hden
    refine ⟨g₁ y, fun x hx ↦ ?_⟩
    rcases le_or_gt x t₀ with hx_le | hx_gt
    · exact tangent_le_of_convexOn hconv_Ioc ⟨hy, hy_lt.le⟩ ⟨hx, hx_le⟩ (hderiv1 y ⟨hy, hy_lt⟩)
    · have htang := tangent_le_of_convexOn hconv_Ioc ⟨hy, hy_lt.le⟩ ⟨ht₀_pos, le_rfl⟩
        (hderiv1 y ⟨hy, hy_lt⟩)
      rw [hg_zero_ge t₀ le_rfl] at htang
      rw [hg_zero_ge x hx_gt.le]
      have hmul : g₁ y * (x - y) ≤ g₁ y * (t₀ - y) :=
        mul_le_mul_of_nonpos_left (by linarith) hm_neg.le
      linarith
  · exact ⟨0, fun x hx ↦ by rw [hg_zero_ge y hy_ge, zero_mul, add_zero]; exact hg_nn x hx⟩

private lemma not_convexOn_of_hasDerivAt2_neg {g g₁ : ℝ → ℝ} {t₀ t g'' : ℝ}
    (ht : t ∈ Set.Ioo 0 t₀) (hg₁ : ∀ y ∈ Set.Ioo 0 t₀, HasDerivAt g (g₁ y) y)
    (hg₂ : HasDerivAt g₁ g'' t) (hg'' : g'' < 0) :
    ¬ ConvexOn ℝ (Set.Ioi 0) g := by
  intro hconv
  have hslope_nn : ∀ᶠ b in 𝓝[>] t, 0 ≤ slope g₁ t b := by
    filter_upwards [Ioo_mem_nhdsGT ht.2] with b hb
    have hb_mem : b ∈ Set.Ioo 0 t₀ := ⟨ht.1.trans hb.1, hb.2⟩
    have h1 : g₁ t ≤ slope g t b := hconv.le_slope_of_hasDerivAt ht.1 hb_mem.1 hb.1 (hg₁ t ht)
    have h2 : slope g t b ≤ g₁ b := hconv.slope_le_of_hasDerivAt ht.1 hb_mem.1 hb.1 (hg₁ b hb_mem)
    rw [slope_def_field]
    exact div_nonneg (by linarith) (sub_pos.mpr hb.1).le
  have htend : Tendsto (slope g₁ t) (𝓝[>] t) (𝓝 g'') :=
    hg₂.tendsto_slope.mono_left (nhdsWithin_mono t fun _ hy ↦ ne_of_gt hy)
  have hge : 0 ≤ g'' := ge_of_tendsto htend hslope_nn
  linarith

private lemma hasDerivAt_neg_deriv_pdPseudoInv_zero {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    let x := pdPseudoInv 0 y
    HasDerivAt (fun t ↦ -deriv (pdPseudoInv 0) t) (x * Real.log x ^ 3)⁻¹ y := by
  intro x
  have hlt_neg1 : (-1 : ℝ) < 0 := by norm_num
  have hy' : y ∈ Set.Ioo (0 : ℝ) (1 / ((0 : ℝ) + 1)) := by simpa using hy
  have hx := pdPseudoInv_mem_Ioo_of_mem_Ioo hlt_neg1 hy'
  have hlog_neg : Real.log x < 0 := Real.log_neg hx.1 hx.2
  have hx_deriv : HasDerivAt (pdPseudoInv 0) (Real.log x)⁻¹ y := by
    have hd := hasDerivAt_pdPseudoInv_of_mem_Ioo hlt_neg1 hy'
    rwa [pdGenDeriv_zero_param] at hd
  have houter : HasDerivAt (fun z : ℝ ↦ -(Real.log z)⁻¹) (x⁻¹ / Real.log x ^ 2) x := by
    have hinv := (Real.hasDerivAt_log hx.1.ne').inv hlog_neg.ne
    convert hinv.neg using 1
    ring
  have hev : (fun t ↦ -deriv (pdPseudoInv 0) t) =ᶠ[𝓝 y]
      fun z ↦ -(Real.log (pdPseudoInv 0 z))⁻¹ := by
    filter_upwards [isOpen_Ioo.mem_nhds hy'] with z hz
    rw [(hasDerivAt_pdPseudoInv_of_mem_Ioo hlt_neg1 hz).deriv, pdGenDeriv_zero_param]
  refine ((houter.comp y hx_deriv).congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp [x]
  field_simp [hx.1.ne', hlog_neg.ne]

private lemma hasDerivAt_second_neg_deriv_pdPseudoInv_zero {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    let x := pdPseudoInv 0 y
    HasDerivAt (fun t ↦ (pdPseudoInv 0 t * Real.log (pdPseudoInv 0 t) ^ 3)⁻¹)
      (-(Real.log x + 3) / (x ^ 2 * Real.log x ^ 5)) y := by
  intro x
  have hlt_neg1 : (-1 : ℝ) < 0 := by norm_num
  have hy' : y ∈ Set.Ioo (0 : ℝ) (1 / ((0 : ℝ) + 1)) := by simpa using hy
  have hx := pdPseudoInv_mem_Ioo_of_mem_Ioo hlt_neg1 hy'
  have hlog_neg : Real.log x < 0 := Real.log_neg hx.1 hx.2
  have hx_deriv : HasDerivAt (pdPseudoInv 0) (Real.log x)⁻¹ y := by
    have hd := hasDerivAt_pdPseudoInv_of_mem_Ioo hlt_neg1 hy'
    rwa [pdGenDeriv_zero_param] at hd
  have hden_deriv : HasDerivAt (fun z : ℝ ↦ z * Real.log z ^ 3)
      (1 * Real.log x ^ 3 + x * (3 * Real.log x ^ 2 * x⁻¹)) x :=
    (hasDerivAt_id x).mul ((Real.hasDerivAt_log hx.1.ne').pow 3)
  have hden_ne : x * Real.log x ^ 3 ≠ 0 := mul_ne_zero hx.1.ne' (pow_ne_zero 3 hlog_neg.ne)
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hk : HasDerivAt (fun z : ℝ ↦ (z * Real.log z ^ 3)⁻¹)
      (-(Real.log x + 3) / (x ^ 2 * Real.log x ^ 4)) x := by
    refine (hden_deriv.inv hden_ne).congr_deriv ?_
    field_simp [hx_ne, hlog_neg.ne]
  refine (hk.comp y hx_deriv).congr_deriv ?_
  dsimp [x]
  field_simp [hx_ne, hlog_neg.ne]

private lemma not_convexOn_neg_deriv_pdPseudoInv_zero :
    ¬ ConvexOn ℝ (Set.Ioi 0) (fun t ↦ -deriv (pdPseudoInv 0) t) := by
  have hlt_neg1 : (-1 : ℝ) < 0 := by norm_num
  let x₀ : ℝ := Real.exp (-4)
  have hx₀_mem : x₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos (-4), Real.exp_lt_one_iff.mpr (by norm_num)⟩
  let t : ℝ := pdGen 0 x₀
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := by
    have h1 : pdGen 0 1 < pdGen 0 x₀ :=
      strictAntiOn_pdGen_Ioc 0 ⟨hx₀_mem.1, hx₀_mem.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hx₀_mem.2
    have h2 : pdGen 0 x₀ < pdGen 0 0 :=
      strictAntiOn_pdGen_Icc hlt_neg1 ⟨le_rfl, zero_le_one⟩ ⟨hx₀_mem.1.le, hx₀_mem.2.le⟩ hx₀_mem.1
    rw [pdGen_one] at h1
    rw [pdGen_zero_eq hlt_neg1] at h2
    norm_num at h2
    exact ⟨h1, h2⟩
  have hx_val : pdPseudoInv 0 t = x₀ := pdPseudoInv_pdGen ⟨hx₀_mem.1, hx₀_mem.2.le⟩
  have hg₂ := hasDerivAt_second_neg_deriv_pdPseudoInv_zero ht_mem
  dsimp only at hg₂
  rw [hx_val] at hg₂
  have hlog₀ : Real.log x₀ = -4 := Real.log_exp (-4)
  have hg''_neg : -(Real.log x₀ + 3) / (x₀ ^ 2 * Real.log x₀ ^ 5) < 0 := by
    rw [hlog₀]
    exact div_neg_of_pos_of_neg (by norm_num)
      (mul_neg_of_pos_of_neg (sq_pos_of_pos hx₀_mem.1) (by norm_num))
  exact not_convexOn_of_hasDerivAt2_neg ht_mem
    (fun y hy ↦ hasDerivAt_neg_deriv_pdPseudoInv_zero hy) hg₂ hg''_neg

private lemma not_convexOn_neg_deriv_pdPseudoInv_of_Ioo {lam : ℝ} (h1 : -1 / 2 < lam)
    (h2 : lam < 0) :
    ¬ ConvexOn ℝ (Set.Ioi 0) (fun t ↦ -deriv (pdPseudoInv lam) t) := by
  have hgt_neg1 : -1 < lam := by linarith
  set t₀ : ℝ := 1 / (lam + 1)
  let g : ℝ → ℝ := fun t ↦ -deriv (pdPseudoInv lam) t
  let g₁ : ℝ → ℝ :=
    fun t ↦ lam ^ 3 * (pdPseudoInv lam t) ^ (lam - 1) / ((pdPseudoInv lam t) ^ lam - 1) ^ 3
  have hg₁ : ∀ y ∈ Set.Ioo 0 t₀, HasDerivAt g (g₁ y) y :=
    fun y hy ↦ hasDerivAt_neg_deriv_pdPseudoInv_of_neg hgt_neg1 h2 hy
  set q : ℝ := (1 + 2 * lam) / (2 * (1 - lam))
  have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
  have hq_lt_one : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  set x₀ : ℝ := q ^ (1 / (-lam))
  have hexp_pos : 0 < 1 / (-lam) := one_div_pos.mpr (neg_pos.mpr h2)
  have hx₀_mem : x₀ ∈ Set.Ioo 0 1 :=
    ⟨Real.rpow_pos_of_pos hq_pos _, Real.rpow_lt_one hq_pos.le hq_lt_one hexp_pos⟩
  set t : ℝ := pdGen lam x₀
  have ht_mem : t ∈ Set.Ioo 0 t₀ := by
    have ha : pdGen lam 1 < pdGen lam x₀ :=
      strictAntiOn_pdGen_Ioc lam ⟨hx₀_mem.1, hx₀_mem.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hx₀_mem.2
    have hb : pdGen lam x₀ < pdGen lam 0 :=
      strictAntiOn_pdGen_Icc hgt_neg1 ⟨le_rfl, zero_le_one⟩ ⟨hx₀_mem.1.le, hx₀_mem.2.le⟩ hx₀_mem.1
    rw [pdGen_one] at ha
    rw [pdGen_zero_eq hgt_neg1] at hb
    exact ⟨ha, hb⟩
  have hx_val : pdPseudoInv lam t = x₀ := pdPseudoInv_pdGen ⟨hx₀_mem.1, hx₀_mem.2.le⟩
  have hg₂ := hasDerivAt_second_neg_deriv_pdPseudoInv_of_neg hgt_neg1 h2 ht_mem
  rw [hx_val] at hg₂
  have hx₀_pow : x₀ ^ lam = 2 * (1 - lam) / (1 + 2 * lam) := by
    dsimp [x₀]
    rw [← Real.rpow_mul hq_pos.le,
      show (1 / (-lam)) * lam = -1 by field_simp [h2.ne],
      Real.rpow_neg_one, inv_div]
  have hg''_neg : lam ^ 4 * x₀ ^ (lam - 2) * ((-2 * lam - 1) * x₀ ^ lam + (1 - lam)) /
      (x₀ ^ lam - 1) ^ 5 < 0 := by
    have hlam4 : 0 < lam ^ 4 := Even.pow_pos (by decide) h2.ne
    have hrpow : 0 < x₀ ^ (lam - 2) := Real.rpow_pos_of_pos hx₀_mem.1 _
    have hden : 0 < (x₀ ^ lam - 1) ^ 5 :=
      pow_pos (sub_pos.mpr (one_lt_rpow_of_mem_Ioo_of_neg hx₀_mem h2)) 5
    have hfac_neg : (-2 * lam - 1) * x₀ ^ lam + (1 - lam) < 0 := by
      rw [hx₀_pow]
      have hpos12 : (0 : ℝ) < 1 + 2 * lam := by linarith
      have heq : (-2 * lam - 1) * (2 * (1 - lam) / (1 + 2 * lam)) + (1 - lam) = -(1 - lam) := by
        field_simp [hpos12.ne']
        ring
      rw [heq]
      linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hlam4 hrpow) hfac_neg) hden
  exact not_convexOn_of_hasDerivAt2_neg ht_mem hg₁ hg₂ hg''_neg

/-- Antitonicity and convexity phase transition of $-(\phi_\lambda^{[-1]})'$ on $(0, \infty)$:
for $-1 < \lambda \le 0$ it is non-increasing on $(0, \infty)$; for $-1 < \lambda \le -1 / 2$ it
is convex on $(0, \infty)$; and for $-1 / 2 < \lambda \le 0$ it fails to be convex on $(0, \infty)$.
-/
theorem lem_fails_to_be_convex :
    (∀ {lam : ℝ}, -1 < lam → lam ≤ 0 →
      AntitoneOn (fun t ↦ -deriv (pdPseudoInv lam) t) (Set.Ioi 0)) ∧
    (∀ {lam : ℝ}, -1 < lam → lam ≤ -1 / 2 →
      ConvexOn ℝ (Set.Ioi 0) (fun t ↦ -deriv (pdPseudoInv lam) t)) ∧
    (∀ {lam : ℝ}, -1 / 2 < lam → lam ≤ 0 →
      ¬ ConvexOn ℝ (Set.Ioi 0) (fun t ↦ -deriv (pdPseudoInv lam) t)) := by
  refine ⟨fun h1 h2 ↦ antitoneOn_neg_deriv_pdPseudoInv h1 h2,
    fun h1 h2 ↦ convexOn_neg_deriv_pdPseudoInv h1 h2, fun h1 h2 ↦ ?_⟩
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · exact not_convexOn_neg_deriv_pdPseudoInv_zero
  · exact not_convexOn_neg_deriv_pdPseudoInv_of_Ioo h1 hlt

/-! ### 2. Trivariate Copula Validity for `-1 < λ ≤ -1 / 2` -/

private lemma convex_four_point_nonneg {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {z h₀ h₁ : ℝ} (hz : 0 < z) (hh₀ : 0 ≤ h₀) (hh₁ : 0 ≤ h₁) :
    0 ≤ f z - f (z + h₀) - f (z + h₁) + f (z + h₀ + h₁) := by
  rcases eq_or_lt_of_le hh₀ with rfl | hh₀_pos
  · simp
  · rcases eq_or_lt_of_le hh₁ with rfl | hh₁_pos
    · simp
    · have hz0 : z + h₀ ∈ Set.Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
      have hz1 : z + h₁ ∈ Set.Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
      have hz01 : z + h₀ + h₁ ∈ Set.Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
      have hs1 := hf.secant_mono hz hz0 hz01 (by linarith) (by linarith) (by linarith)
      have hs2 := hf.secant_mono hz01 hz hz1 (by linarith) (by linarith) (by linarith)
      have heq1 : (f (z + h₀ + h₁) - f z) / (z + h₀ + h₁ - z) =
          (f z - f (z + h₀ + h₁)) / (z - (z + h₀ + h₁)) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      have heq2 : (f (z + h₁) - f (z + h₀ + h₁)) / (z + h₁ - (z + h₀ + h₁)) =
          (f (z + h₀ + h₁) - f (z + h₁)) / h₀ := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      have heq3 : (f (z + h₀) - f z) / (z + h₀ - z) = (f (z + h₀) - f z) / h₀ := by
        congr 1; ring
      have hsl : (f (z + h₀) - f z) / h₀ ≤ (f (z + h₀ + h₁) - f (z + h₁)) / h₀ :=
        heq3 ▸ hs1.trans (heq1 ▸ hs2.trans_eq heq2)
      rw [div_le_div_iff_of_pos_right hh₀_pos] at hsl
      linarith

private lemma psi_hyperrectVol_nonneg_of_convex {lam : ℝ}
    (hdiff : DifferentiableOn ℝ (pdPseudoInv lam) (Set.Ioi 0))
    (hconv : ConvexOn ℝ (Set.Ioi 0) (fun t ↦ -deriv (pdPseudoInv lam) t))
    {s h₀ h₁ h₂ : ℝ} (hs : 0 ≤ s) (hh₀ : 0 ≤ h₀) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) :
    let ψ := pdPseudoInv lam
    0 ≤ ψ s - ψ (s + h₀) - ψ (s + h₁) - ψ (s + h₂) +
      ψ (s + h₀ + h₁) + ψ (s + h₀ + h₂) + ψ (s + h₁ + h₂) - ψ (s + h₀ + h₁ + h₂) := by
  intro ψ
  let f : ℝ → ℝ := fun t ↦ -deriv ψ t
  have hcont_f : ContinuousOn f (Set.Ioi 0) := hconv.continuousOn isOpen_Ioi
  have hint_fn : ∀ {c : ℝ}, 0 < c → IntervalIntegrable (fun u : ℝ ↦ f (c + u)) volume 0 h₂ := by
    intro c hc
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hh₂]
    exact hcont_f.comp (by fun_prop) fun u hu ↦ mem_Ioi.mpr (by linarith [hu.1])
  have hftc : ∀ {c : ℝ}, 0 < c → ψ c - ψ (c + h₂) = ∫ u in (0 : ℝ)..h₂, f (c + u) := by
    intro c hc
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) h₂, HasDerivAt (fun x : ℝ ↦ -ψ (c + x)) (f (c + u)) u := by
      intro u hu
      rw [uIcc_of_le hh₂] at hu
      have hcu : 0 < c + u := by linarith [hu.1]
      have hψ_at : HasDerivAt ψ (deriv ψ (c + u)) (c + u) :=
        (hdiff (c + u) hcu).differentiableAt (isOpen_Ioi.mem_nhds hcu) |>.hasDerivAt
      refine ((hψ_at.comp u ((hasDerivAt_id u).const_add c)).neg).congr_deriv ?_
      dsimp [f]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_fn hc), add_zero]
    ring
  have hpos_case : ∀ {s' : ℝ}, 0 < s' →
      0 ≤ ψ s' - ψ (s' + h₀) - ψ (s' + h₁) - ψ (s' + h₂) +
        ψ (s' + h₀ + h₁) + ψ (s' + h₀ + h₂) + ψ (s' + h₁ + h₂) - ψ (s' + h₀ + h₁ + h₂) := by
    intro s' hs'
    have hI0 := hftc hs'
    have hI1 := hftc (by linarith : 0 < s' + h₀)
    have hI2 := hftc (by linarith : 0 < s' + h₁)
    have hI3 := hftc (by linarith : 0 < s' + h₀ + h₁)
    have hi0 := hint_fn hs'
    have hi1 := hint_fn (by linarith : 0 < s' + h₀)
    have hi2 := hint_fn (by linarith : 0 < s' + h₁)
    have hi3 := hint_fn (by linarith : 0 < s' + h₀ + h₁)
    have hcomb : ψ s' - ψ (s' + h₀) - ψ (s' + h₁) - ψ (s' + h₂) +
        ψ (s' + h₀ + h₁) + ψ (s' + h₀ + h₂) + ψ (s' + h₁ + h₂) - ψ (s' + h₀ + h₁ + h₂) =
        ∫ u in (0 : ℝ)..h₂,
          (f (s' + u) - f (s' + h₀ + u) - f (s' + h₁ + u) + f (s' + h₀ + h₁ + u)) := by
      have hlin : (∫ u in (0 : ℝ)..h₂, f (s' + u)) -
          (∫ u in (0 : ℝ)..h₂, f (s' + h₀ + u)) -
          (∫ u in (0 : ℝ)..h₂, f (s' + h₁ + u)) +
          (∫ u in (0 : ℝ)..h₂, f (s' + h₀ + h₁ + u)) =
          ∫ u in (0 : ℝ)..h₂,
            (f (s' + u) - f (s' + h₀ + u) - f (s' + h₁ + u) + f (s' + h₀ + h₁ + u)) := by
        rw [← intervalIntegral.integral_sub hi0 hi1,
          ← intervalIntegral.integral_sub (hi0.sub hi1) hi2,
          ← intervalIntegral.integral_add ((hi0.sub hi1).sub hi2) hi3]
      rw [← hlin, ← hI0, ← hI1, ← hI2, ← hI3]
      ring
    rw [hcomb]
    refine intervalIntegral.integral_nonneg hh₂ fun u hu ↦ ?_
    have hsu : 0 < s' + u := by linarith [hu.1]
    have h4 := convex_four_point_nonneg hconv hsu hh₀ hh₁
    have ha1 : s' + u + h₀ = s' + h₀ + u := by ring
    have ha2 : s' + u + h₁ = s' + h₁ + u := by ring
    have ha3 : s' + h₀ + u + h₁ = s' + h₀ + h₁ + u := by ring
    rwa [ha1, ha2, ha3] at h4
  let Δ : ℝ → ℝ := fun t ↦ ψ t - ψ (t + h₀) - ψ (t + h₁) - ψ (t + h₂) +
    ψ (t + h₀ + h₁) + ψ (t + h₀ + h₂) + ψ (t + h₁ + h₂) - ψ (t + h₀ + h₁ + h₂)
  change 0 ≤ Δ s
  have hcont_Δ : ContinuousOn Δ (Set.Ici 0) := by
    have hc : ∀ {c : ℝ}, 0 ≤ c → ContinuousOn (fun t : ℝ ↦ ψ (t + c)) (Set.Ici 0) :=
      fun {c} hc_nn ↦ (continuousOn_pdPseudoInv lam).comp (by fun_prop)
        fun t ht ↦ mem_Ici.mpr (by linarith [mem_Ici.mp ht])
    have hc2 : ∀ {c₁ c₂ : ℝ}, 0 ≤ c₁ → 0 ≤ c₂ →
        ContinuousOn (fun t : ℝ ↦ ψ (t + c₁ + c₂)) (Set.Ici 0) :=
      fun {c₁ c₂} hc₁ hc₂ ↦ (continuousOn_pdPseudoInv lam).comp (by fun_prop)
        fun t ht ↦ mem_Ici.mpr (by linarith [mem_Ici.mp ht])
    have hc3 : ContinuousOn (fun t : ℝ ↦ ψ (t + h₀ + h₁ + h₂)) (Set.Ici 0) :=
      (continuousOn_pdPseudoInv lam).comp (by fun_prop)
        fun t ht ↦ mem_Ici.mpr (by linarith [mem_Ici.mp ht])
    exact (((((((continuousOn_pdPseudoInv lam).sub (hc hh₀)).sub (hc hh₁)).sub (hc hh₂)).add
      (hc2 hh₀ hh₁)).add (hc2 hh₀ hh₂)).add (hc2 hh₁ hh₂)).sub hc3
  have htend_s : Tendsto (fun n : ℕ ↦ s + 1 / ((n : ℝ) + 1)) atTop (𝓝[Set.Ici 0] s) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hlim0 : Tendsto (fun n : ℕ ↦ s + 1 / ((n : ℝ) + 1)) atTop (𝓝 (s + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using hlim0
    · exact Eventually.of_forall fun n ↦ mem_Ici.mpr (by positivity)
  have hlim_Δ : Tendsto (fun n : ℕ ↦ Δ (s + 1 / ((n : ℝ) + 1))) atTop (𝓝 (Δ s)) :=
    (hcont_Δ s (mem_Ici.mpr hs)).tendsto.comp htend_s
  exact ge_of_tendsto hlim_Δ (Eventually.of_forall fun n ↦ hpos_case (by positivity))

private lemma psi_hyperrectVol_nonneg {lam : ℝ} (h1 : -1 < lam) (h2 : lam ≤ -1 / 2)
    {s h₀ h₁ h₂ : ℝ} (hs : 0 ≤ s) (hh₀ : 0 ≤ h₀) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) :
    let ψ := pdPseudoInv lam
    0 ≤ ψ s - ψ (s + h₀) - ψ (s + h₁) - ψ (s + h₂) +
      ψ (s + h₀ + h₁) + ψ (s + h₀ + h₂) + ψ (s + h₁ + h₂) - ψ (s + h₀ + h₁ + h₂) :=
  psi_hyperrectVol_nonneg_of_convex (lem_derivative_exists h1 (by linarith)).1
    (lem_fails_to_be_convex.2.1 h1 h2) hs hh₀ hh₁ hh₂

/-- For $-1 < \lambda \le -1 / 2$, `pdMultiOp lam 3` is a valid $3$-dimensional copula. -/
theorem thm_three_monotone {lam : ℝ} (h1 : -1 < lam) (h2 : lam ≤ -1 / 2) :
    IsMultivariateCopula 3 (pdMultiOp lam 3) := by
  rw [isMultivariateCopula_iff]
  refine ⟨fun u hu ↦ ?_, fun i t ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hu
    rw [pdMultiOp_def, ite_eq_left ⟨i, by simp [hi]⟩]
  · by_cases ht0 : t = 0
    · subst ht0
      rw [pdMultiOp_def, ite_eq_left ⟨i, by simp⟩]
      rfl
    · have ht_pos : 0 < (t : ℝ) :=
        lt_of_le_of_ne' (unitInterval.nonneg t) (Subtype.coe_ne_coe.mpr ht0)
      have hne : ¬ ∃ j : Fin 3, ((Function.update (1 : Fin 3 → unitInterval) i t j :
          unitInterval) : ℝ) = 0 := by
        rintro ⟨j, hj⟩
        rcases eq_or_ne j i with rfl | hji
        · simp [ht0] at hj
        · simp [hji] at hj
      rw [pdMultiOp_def, ite_eq_right hne]
      have hsum : (∑ j : Fin 3,
          pdGen lam ((Function.update (1 : Fin 3 → unitInterval) i t j :
            unitInterval) : ℝ)) = pdGen lam t := by
        refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
          (fun hi ↦ False.elim (hi (Finset.mem_univ i)))).trans (by simp)
        simp [hji]
      rw [hsum, pdPseudoInv_pdGen ⟨ht_pos, t.2.2⟩]
  · set x₀ : ℝ := pdGen lam (b 0)
    set y₀ : ℝ := pdGen lam (a 0)
    set x₁ : ℝ := pdGen lam (b 1)
    set y₁ : ℝ := pdGen lam (a 1)
    set x₂ : ℝ := pdGen lam (b 2)
    set y₂ : ℝ := pdGen lam (a 2)
    have hx₀_nn : 0 ≤ x₀ := pdGen_nonneg_of_lt h1 (b 0).2.1
    have hy₀_nn : 0 ≤ y₀ := pdGen_nonneg_of_lt h1 (a 0).2.1
    have hx₁_nn : 0 ≤ x₁ := pdGen_nonneg_of_lt h1 (b 1).2.1
    have hy₁_nn : 0 ≤ y₁ := pdGen_nonneg_of_lt h1 (a 1).2.1
    have hx₂_nn : 0 ≤ x₂ := pdGen_nonneg_of_lt h1 (b 2).2.1
    have hy₂_nn : 0 ≤ y₂ := pdGen_nonneg_of_lt h1 (a 2).2.1
    have hanti := (strictAntiOn_pdGen_Icc h1).antitoneOn
    have hxy₀ : x₀ ≤ y₀ := hanti (a 0).2 (b 0).2 (hab 0)
    have hxy₁ : x₁ ≤ y₁ := hanti (a 1).2 (b 1).2 (hab 1)
    have hxy₂ : x₂ ≤ y₂ := hanti (a 2).2 (b 2).2 (hab 2)
    let mkU : ∀ {t : ℝ}, 0 ≤ t → unitInterval :=
      fun {t} ht ↦ ⟨pdPseudoInv lam t, pdPseudoInv_mem_Icc ht⟩
    have ha_eq : a = ![mkU hy₀_nn, mkU hy₁_nn, mkU hy₂_nn] := by
      ext i
      fin_cases i
      · exact (pdPseudoInv_pdGen_of_lt h1 (a 0).2).symm
      · exact (pdPseudoInv_pdGen_of_lt h1 (a 1).2).symm
      · exact (pdPseudoInv_pdGen_of_lt h1 (a 2).2).symm
    have hb_eq : b = ![mkU hx₀_nn, mkU hx₁_nn, mkU hx₂_nn] := by
      ext i
      fin_cases i
      · exact (pdPseudoInv_pdGen_of_lt h1 (b 0).2).symm
      · exact (pdPseudoInv_pdGen_of_lt h1 (b 1).2).symm
      · exact (pdPseudoInv_pdGen_of_lt h1 (b 2).2).symm
    rw [ha_eq, hb_eq, hyperrectVol_three_eq]
    dsimp
    rw [pdMultiOp_three_mkU h1 hx₀_nn hx₁_nn hx₂_nn,
      pdMultiOp_three_mkU h1 hy₀_nn hx₁_nn hx₂_nn,
      pdMultiOp_three_mkU h1 hx₀_nn hy₁_nn hx₂_nn,
      pdMultiOp_three_mkU h1 hx₀_nn hx₁_nn hy₂_nn,
      pdMultiOp_three_mkU h1 hy₀_nn hy₁_nn hx₂_nn,
      pdMultiOp_three_mkU h1 hy₀_nn hx₁_nn hy₂_nn,
      pdMultiOp_three_mkU h1 hx₀_nn hy₁_nn hy₂_nn,
      pdMultiOp_three_mkU h1 hy₀_nn hy₁_nn hy₂_nn]
    set s : ℝ := x₀ + x₁ + x₂
    set h₀ : ℝ := y₀ - x₀
    set h₁ : ℝ := y₁ - x₁
    set h₂ : ℝ := y₂ - x₂
    have hs_nn : 0 ≤ s := add_nonneg (add_nonneg hx₀_nn hx₁_nn) hx₂_nn
    have hh₀_nn : 0 ≤ h₀ := sub_nonneg.mpr hxy₀
    have hh₁_nn : 0 ≤ h₁ := sub_nonneg.mpr hxy₁
    have hh₂_nn : 0 ≤ h₂ := sub_nonneg.mpr hxy₂
    have hv := psi_hyperrectVol_nonneg h1 h2 hs_nn hh₀_nn hh₁_nn hh₂_nn
    dsimp only at hv
    have e100 : y₀ + x₁ + x₂ = s + h₀ := by simp [s, h₀]; ring
    have e010 : x₀ + y₁ + x₂ = s + h₁ := by simp [s, h₁]; ring
    have e001 : x₀ + x₁ + y₂ = s + h₂ := by simp [s, h₂]
    have e110 : y₀ + y₁ + x₂ = s + h₀ + h₁ := by simp [s, h₀, h₁]; ring
    have e101 : y₀ + x₁ + y₂ = s + h₀ + h₂ := by simp [s, h₀, h₂]; ring
    have e011 : x₀ + y₁ + y₂ = s + h₁ + h₂ := by simp [s, h₁, h₂]; ring
    have e111 : y₀ + y₁ + y₂ = s + h₀ + h₁ + h₂ := by simp [s, h₀, h₁, h₂]; ring
    rw [e100, e010, e001, e110, e101, e011, e111]
    exact hv

/-- Bundled $3$-dimensional power-divergence copula for $-1 < \lambda \le -1 / 2$. -/
def pdThreeCopula (lam : ℝ) (h1 : -1 < lam) (h2 : lam ≤ -1 / 2) : MultivariateCopula 3 :=
  MultivariateCopula.ofIsMultivariateCopula (pdMultiOp lam 3) (thm_three_monotone h1 h2)

/-- Pointwise evaluation of `pdThreeCopula`. -/
@[simp, grind =]
theorem pdThreeCopula_apply (lam : ℝ) (h1 : -1 < lam) (h2 : lam ≤ -1 / 2)
    (u : Fin 3 → unitInterval) :
    pdThreeCopula lam h1 h2 u = pdMultiOp lam 3 u := by
  simp [pdThreeCopula]

/-! ### 3. Extension of 3-Monotonicity and Trivariate Validity to `λ < -1` (All `λ ≤ -1 / 2`) -/

private lemma pdPseudoInv_mem_Ioo_of_le_neg_one {lam : ℝ} (hlam : lam ≤ -1)
    {t : ℝ} (ht : 0 < t) : pdPseudoInv lam t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hltE : (t : EReal) < pdGenZero lam := by
    rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top t
  have hmem := pdPseudoInv_mem_Ioc ht.le hltE
  refine ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h1 ↦ ?_⟩
  have hgen := pdGen_pdPseudoInv ht.le hltE
  rw [h1, pdGen_one] at hgen
  linarith

private lemma hasDerivAt_pdPseudoInv_of_le_neg_one {lam : ℝ} (hlam : lam ≤ -1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (pdPseudoInv lam) (pdGenDeriv lam (pdPseudoInv lam t))⁻¹ t := by
  have hx := pdPseudoInv_mem_Ioo_of_le_neg_one hlam ht
  have hcont : ContinuousAt (pdPseudoInv lam) t :=
    (continuousOn_pdPseudoInv lam).continuousAt (Ici_mem_nhds ht)
  have hf : HasDerivAt (pdGen lam) (pdGenDeriv lam (pdPseudoInv lam t)) (pdPseudoInv lam t) :=
    hasDerivAt_pdGen lam hx.1
  have hf' : pdGenDeriv lam (pdPseudoInv lam t) ≠ 0 := (pdGenDeriv_neg_of_mem_Ioo lam hx).ne
  have hfg : ∀ᶠ y in 𝓝 t, pdGen lam (pdPseudoInv lam y) = y := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact pdGen_pdPseudoInv hy.le (by rw [pdGenZero_of_le hlam]; exact EReal.coe_lt_top y)
  exact hf.of_local_left_inverse hcont hf' hfg

private lemma hasDerivAt_neg_deriv_pdPseudoInv_of_lt_neg_one {lam : ℝ} (hlam : lam < -1)
    {t : ℝ} (ht : 0 < t) :
    let x := pdPseudoInv lam t
    HasDerivAt (fun y ↦ -deriv (pdPseudoInv lam) y)
      (lam ^ 3 * x ^ (lam - 1) / (x ^ lam - 1) ^ 3) t := by
  intro x
  have hlam_neg : lam < 0 := by linarith
  have h0 : lam ≠ 0 := hlam_neg.ne
  have h1' : lam ≠ -1 := hlam.ne
  have hx : x ∈ Set.Ioo 0 1 := pdPseudoInv_mem_Ioo_of_le_neg_one hlam.le ht
  have hx_deriv : HasDerivAt (pdPseudoInv lam) (lam / (x ^ lam - 1)) t := by
    have hd := hasDerivAt_pdPseudoInv_of_le_neg_one hlam.le ht
    rwa [pdGenDeriv_of_ne h0 h1', inv_div] at hd
  have hsub_pos : 0 < x ^ lam - 1 := sub_pos.mpr (one_lt_rpow_of_mem_Ioo_of_neg hx hlam_neg)
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ lam) (lam * x ^ (lam - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
  have hinv : HasDerivAt (fun y : ℝ ↦ (y ^ lam - 1)⁻¹)
      (-(lam * x ^ (lam - 1)) / (x ^ lam - 1) ^ 2) x :=
    (hpow.sub_const (1 : ℝ)).inv hsub_pos.ne'
  have houter : HasDerivAt (fun y : ℝ ↦ -lam / (y ^ lam - 1))
      (lam ^ 2 * x ^ (lam - 1) / (x ^ lam - 1) ^ 2) x := by
    convert hinv.const_mul (-lam) using 1
    · ext y; rw [div_eq_mul_inv]
    · ring
  have hcomp := houter.comp t hx_deriv
  have hev : (fun y ↦ -deriv (pdPseudoInv lam) y) =ᶠ[𝓝 t]
      (fun y ↦ -lam / ((pdPseudoInv lam y) ^ lam - 1)) := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    rw [(hasDerivAt_pdPseudoInv_of_le_neg_one hlam.le hy).deriv, pdGenDeriv_of_ne h0 h1', inv_div]
    ring
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [div_mul_div_comm, ← pow_succ]
  have hnum_eq : lam ^ 2 * x ^ (lam - 1) * lam = lam ^ 3 * x ^ (lam - 1) := by ring
  rw [hnum_eq]

private lemma hasDerivAt_second_neg_deriv_pdPseudoInv_of_lt_neg_one {lam : ℝ} (hlam : lam < -1)
    {t : ℝ} (ht : 0 < t) :
    let x := pdPseudoInv lam t
    HasDerivAt (fun y ↦ lam ^ 3 * (pdPseudoInv lam y) ^ (lam - 1) /
        ((pdPseudoInv lam y) ^ lam - 1) ^ 3)
      (lam ^ 4 * x ^ (lam - 2) * ((-2 * lam - 1) * x ^ lam + (1 - lam)) /
        (x ^ lam - 1) ^ 5) t := by
  intro x
  have hlam_neg : lam < 0 := by linarith
  have h0 : lam ≠ 0 := hlam_neg.ne
  have h1' : lam ≠ -1 := hlam.ne
  have hx : x ∈ Set.Ioo 0 1 := pdPseudoInv_mem_Ioo_of_le_neg_one hlam.le ht
  have hx_deriv : HasDerivAt (pdPseudoInv lam) (lam / (x ^ lam - 1)) t := by
    have hd := hasDerivAt_pdPseudoInv_of_le_neg_one hlam.le ht
    rwa [pdGenDeriv_of_ne h0 h1', inv_div] at hd
  have hsub_pos : 0 < x ^ lam - 1 := sub_pos.mpr (one_lt_rpow_of_mem_Ioo_of_neg hx hlam_neg)
  have hnum : HasDerivAt (fun y : ℝ ↦ y ^ (lam - 1)) ((lam - 1) * x ^ (lam - 2)) x := by
    refine (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).congr_deriv ?_
    ring_nf
  have hden : HasDerivAt (fun y : ℝ ↦ (y ^ lam - 1) ^ 3)
      (3 * (x ^ lam - 1) ^ 2 * (lam * x ^ (lam - 1))) x :=
    ((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).sub_const (1 : ℝ)).pow 3
  have hne : x ^ lam - 1 ≠ 0 := hsub_pos.ne'
  have hquot : HasDerivAt (fun y : ℝ ↦ lam ^ 3 * y ^ (lam - 1) / (y ^ lam - 1) ^ 3)
      (lam ^ 3 * x ^ (lam - 2) * ((-2 * lam - 1) * x ^ lam + (1 - lam)) /
        (x ^ lam - 1) ^ 4) x := by
    have hq := (hnum.const_mul (lam ^ 3)).div hden (pow_ne_zero 3 hne)
    refine hq.congr_deriv ?_
    have hpow_eq : x ^ (lam - 1) * x ^ (lam - 1) = x ^ (lam - 2) * x ^ lam := by
      rw [← Real.rpow_add hx.1, ← Real.rpow_add hx.1]
      congr 1; ring
    have hnum_eq : lam ^ 3 * ((lam - 1) * x ^ (lam - 2)) * (x ^ lam - 1) ^ 3 -
        3 * lam ^ 4 * (x ^ (lam - 2) * x ^ lam) * (x ^ lam - 1) ^ 2 =
        lam ^ 3 * x ^ (lam - 2) * ((-2 * lam - 1) * x ^ lam + (1 - lam)) * (x ^ lam - 1) ^ 2 := by
      ring
    calc (lam ^ 3 * ((lam - 1) * x ^ (lam - 2)) * (x ^ lam - 1) ^ 3 -
            lam ^ 3 * x ^ (lam - 1) * (3 * (x ^ lam - 1) ^ 2 * (lam * x ^ (lam - 1)))) /
          ((x ^ lam - 1) ^ 3) ^ 2
        = (lam ^ 3 * ((lam - 1) * x ^ (lam - 2)) * (x ^ lam - 1) ^ 3 -
            3 * lam ^ 4 * (x ^ (lam - 1) * x ^ (lam - 1)) * (x ^ lam - 1) ^ 2) /
          ((x ^ lam - 1) ^ 3) ^ 2 := by ring
      _ = (lam ^ 3 * ((lam - 1) * x ^ (lam - 2)) * (x ^ lam - 1) ^ 3 -
            3 * lam ^ 4 * (x ^ (lam - 2) * x ^ lam) * (x ^ lam - 1) ^ 2) /
          ((x ^ lam - 1) ^ 3) ^ 2 := by rw [hpow_eq]
      _ = (lam ^ 3 * x ^ (lam - 2) * ((-2 * lam - 1) * x ^ lam + (1 - lam)) *
            (x ^ lam - 1) ^ 2) / ((x ^ lam - 1) ^ 3) ^ 2 := by rw [hnum_eq]
      _ = lam ^ 3 * x ^ (lam - 2) * ((-2 * lam - 1) * x ^ lam + (1 - lam)) /
            (x ^ lam - 1) ^ 4 := by
          field_simp [hne]
  refine (hquot.comp t hx_deriv).congr_deriv ?_
  rw [div_mul_div_comm, ← pow_succ]
  have hnum_eq : lam ^ 3 * x ^ (lam - 2) * ((-2 * lam - 1) * x ^ lam + (1 - lam)) * lam =
      lam ^ 4 * x ^ (lam - 2) * ((-2 * lam - 1) * x ^ lam + (1 - lam)) := by ring
  rw [hnum_eq]

/-- For every $\lambda < -1$, $-(\phi_\lambda^{-1})'$ is antitone on $(0, \infty)$. -/
theorem antitoneOn_neg_deriv_pdPseudoInv_of_lt_neg_one {lam : ℝ} (hlam : lam < -1) :
    AntitoneOn (fun t ↦ -deriv (pdPseudoInv lam) t) (Set.Ioi 0) := by
  have hlam_neg : lam < 0 := by linarith
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
  · exact fun t ht ↦
      (hasDerivAt_neg_deriv_pdPseudoInv_of_lt_neg_one hlam ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun t ht ↦
      (hasDerivAt_neg_deriv_pdPseudoInv_of_lt_neg_one hlam ht)
        |>.differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro t ht
    rw [(hasDerivAt_neg_deriv_pdPseudoInv_of_lt_neg_one hlam ht).deriv]
    have hx := pdPseudoInv_mem_Ioo_of_le_neg_one hlam.le ht
    have hlam3 : lam ^ 3 < 0 := Odd.pow_neg (by decide) hlam_neg
    have hrpow : 0 < (pdPseudoInv lam t) ^ (lam - 1) := Real.rpow_pos_of_pos hx.1 _
    have hden : 0 < ((pdPseudoInv lam t) ^ lam - 1) ^ 3 :=
      pow_pos (sub_pos.mpr (one_lt_rpow_of_mem_Ioo_of_neg hx hlam_neg)) 3
    exact (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlam3 hrpow) hden).le

/-- For every $\lambda < -1$, $-(\phi_\lambda^{-1})'$ is convex on $(0, \infty)$ (hence
$\phi_\lambda^{-1}$ is at least $3$-monotone on $[0, \infty)$). -/
theorem convexOn_neg_deriv_pdPseudoInv_of_lt_neg_one {lam : ℝ} (hlam : lam < -1) :
    ConvexOn ℝ (Set.Ioi 0) (fun t ↦ -deriv (pdPseudoInv lam) t) := by
  have hlam_neg : lam < 0 := by linarith
  let g : ℝ → ℝ := fun t ↦ -deriv (pdPseudoInv lam) t
  let g₁ : ℝ → ℝ :=
    fun t ↦ lam ^ 3 * (pdPseudoInv lam t) ^ (lam - 1) / ((pdPseudoInv lam t) ^ lam - 1) ^ 3
  have hderiv1 : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g₁ t) t :=
    fun t ht ↦ hasDerivAt_neg_deriv_pdPseudoInv_of_lt_neg_one hlam ht
  have hderiv2 := fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦
    hasDerivAt_second_neg_deriv_pdPseudoInv_of_lt_neg_one hlam ht
  refine convexOn_of_deriv2_nonneg (convex_Ioi 0) ?_ ?_ ?_ ?_
  · exact fun t ht ↦ (hderiv1 t ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun t ht ↦ (hderiv1 t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    have heq : Set.EqOn (deriv g) g₁ (Set.Ioi 0) := fun t ht ↦ (hderiv1 t ht).deriv
    rw [differentiableOn_congr heq]
    exact fun t ht ↦ (hderiv2 t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro t ht
    have heq : deriv g =ᶠ[𝓝 t] g₁ := by
      filter_upwards [Ioi_mem_nhds ht] with y hy
      exact (hderiv1 y hy).deriv
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
      heq.deriv_eq, (hderiv2 t ht).deriv]
    have hx := pdPseudoInv_mem_Ioo_of_le_neg_one hlam.le ht
    have hlam4 : 0 ≤ lam ^ 4 := by positivity
    have hrpow1 : 0 ≤ (pdPseudoInv lam t) ^ (lam - 2) := (Real.rpow_pos_of_pos hx.1 _).le
    have hrpow2 : 0 ≤ (pdPseudoInv lam t) ^ lam := (Real.rpow_pos_of_pos hx.1 _).le
    have hfac : 0 ≤ (-2 * lam - 1) * (pdPseudoInv lam t) ^ lam + (1 - lam) :=
      add_nonneg (mul_nonneg (by linarith) hrpow2) (by linarith)
    have hden : 0 < ((pdPseudoInv lam t) ^ lam - 1) ^ 5 :=
      pow_pos (sub_pos.mpr (one_lt_rpow_of_mem_Ioo_of_neg hx hlam_neg)) 5
    exact div_nonneg (mul_nonneg (mul_nonneg hlam4 hrpow1) hfac) hden.le

private lemma pdMultiOp_three_pos_vol_nonneg_of_lt_neg_one {lam : ℝ} (hlam : lam < -1)
    {a b : Fin 3 → unitInterval} (hab : a ≤ b) (ha : ∀ i, 0 < (a i : ℝ)) :
    0 ≤ hyperrectVol (pdMultiOp lam 3) a b := by
  have hb : ∀ i, 0 < (b i : ℝ) := fun i ↦ (ha i).trans_le (hab i)
  set x₀ : ℝ := pdGen lam (b 0)
  set y₀ : ℝ := pdGen lam (a 0)
  set x₁ : ℝ := pdGen lam (b 1)
  set y₁ : ℝ := pdGen lam (a 1)
  set x₂ : ℝ := pdGen lam (b 2)
  set y₂ : ℝ := pdGen lam (a 2)
  have hx₀_nn : 0 ≤ x₀ := pdGen_nonneg lam (hb 0)
  have hy₀_nn : 0 ≤ y₀ := pdGen_nonneg lam (ha 0)
  have hx₁_nn : 0 ≤ x₁ := pdGen_nonneg lam (hb 1)
  have hy₁_nn : 0 ≤ y₁ := pdGen_nonneg lam (ha 1)
  have hx₂_nn : 0 ≤ x₂ := pdGen_nonneg lam (hb 2)
  have hy₂_nn : 0 ≤ y₂ := pdGen_nonneg lam (ha 2)
  have hanti := (strictAntiOn_pdGen_Ioc lam).antitoneOn
  have hxy₀ : x₀ ≤ y₀ := hanti ⟨ha 0, (a 0).2.2⟩ ⟨hb 0, (b 0).2.2⟩ (hab 0)
  have hxy₁ : x₁ ≤ y₁ := hanti ⟨ha 1, (a 1).2.2⟩ ⟨hb 1, (b 1).2.2⟩ (hab 1)
  have hxy₂ : x₂ ≤ y₂ := hanti ⟨ha 2, (a 2).2.2⟩ ⟨hb 2, (b 2).2.2⟩ (hab 2)
  have heval : ∀ (u₀ u₁ u₂ : unitInterval), 0 < (u₀ : ℝ) → 0 < (u₁ : ℝ) → 0 < (u₂ : ℝ) →
      pdMultiOp lam 3 ![u₀, u₁, u₂] =
        pdPseudoInv lam (pdGen lam u₀ + pdGen lam u₁ + pdGen lam u₂) := by
    intro u₀ u₁ u₂ hu₀ hu₁ hu₂
    have hne : ¬ ∃ i : Fin 3, ((![u₀, u₁, u₂] i : unitInterval) : ℝ) = 0 := by
      rintro ⟨i, hi⟩
      fin_cases i
      · exact hu₀.ne' hi
      · exact hu₁.ne' hi
      · exact hu₂.ne' hi
    rw [pdMultiOp_def, ite_eq_right hne, Fin.sum_univ_three]
    rfl
  rw [hyperrectVol_three_eq,
    heval (b 0) (b 1) (b 2) (hb 0) (hb 1) (hb 2),
    heval (a 0) (b 1) (b 2) (ha 0) (hb 1) (hb 2),
    heval (b 0) (a 1) (b 2) (hb 0) (ha 1) (hb 2),
    heval (b 0) (b 1) (a 2) (hb 0) (hb 1) (ha 2),
    heval (a 0) (a 1) (b 2) (ha 0) (ha 1) (hb 2),
    heval (a 0) (b 1) (a 2) (ha 0) (hb 1) (ha 2),
    heval (b 0) (a 1) (a 2) (hb 0) (ha 1) (ha 2),
    heval (a 0) (a 1) (a 2) (ha 0) (ha 1) (ha 2)]
  set s : ℝ := x₀ + x₁ + x₂
  set h₀ : ℝ := y₀ - x₀
  set h₁ : ℝ := y₁ - x₁
  set h₂ : ℝ := y₂ - x₂
  have hs_nn : 0 ≤ s := add_nonneg (add_nonneg hx₀_nn hx₁_nn) hx₂_nn
  have hh₀_nn : 0 ≤ h₀ := sub_nonneg.mpr hxy₀
  have hh₁_nn : 0 ≤ h₁ := sub_nonneg.mpr hxy₁
  have hh₂_nn : 0 ≤ h₂ := sub_nonneg.mpr hxy₂
  have hdiff : DifferentiableOn ℝ (pdPseudoInv lam) (Set.Ioi 0) :=
    fun t ht ↦
      (hasDerivAt_pdPseudoInv_of_le_neg_one hlam.le ht).differentiableAt.differentiableWithinAt
  have hv := psi_hyperrectVol_nonneg_of_convex hdiff
    (convexOn_neg_deriv_pdPseudoInv_of_lt_neg_one hlam) hs_nn hh₀_nn hh₁_nn hh₂_nn
  dsimp only at hv
  have e100 : y₀ + x₁ + x₂ = s + h₀ := by simp [s, h₀]; ring
  have e010 : x₀ + y₁ + x₂ = s + h₁ := by simp [s, h₁]; ring
  have e001 : x₀ + x₁ + y₂ = s + h₂ := by simp [s, h₂]
  have e110 : y₀ + y₁ + x₂ = s + h₀ + h₁ := by simp [s, h₀, h₁]; ring
  have e101 : y₀ + x₁ + y₂ = s + h₀ + h₂ := by simp [s, h₀, h₂]; ring
  have e011 : x₀ + y₁ + y₂ = s + h₁ + h₂ := by simp [s, h₁, h₂]; ring
  have e111 : y₀ + y₁ + y₂ = s + h₀ + h₁ + h₂ := by simp [s, h₀, h₁, h₂]; ring
  change 0 ≤ pdPseudoInv lam (x₀ + x₁ + x₂) - pdPseudoInv lam (y₀ + x₁ + x₂) -
    pdPseudoInv lam (x₀ + y₁ + x₂) - pdPseudoInv lam (x₀ + x₁ + y₂) +
    pdPseudoInv lam (y₀ + y₁ + x₂) + pdPseudoInv lam (y₀ + x₁ + y₂) +
    pdPseudoInv lam (x₀ + y₁ + y₂) - pdPseudoInv lam (y₀ + y₁ + y₂)
  rw [e100, e010, e001, e110, e101, e011, e111]
  exact hv

private lemma continuous_pdMultiOp_of_le_neg_one {lam : ℝ} (hlam : lam ≤ -1) (d : ℕ) :
    Continuous (pdMultiOp lam d) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hzero : ∃ i : Fin d, (u i : ℝ) = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    rw [ContinuousAt, pdMultiOp_def, ite_eq_left ⟨i₀, hi₀⟩, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_pdPseudoInv_atTop lam) ε hε
    have hM' : ∀ t, max M 0 ≤ t → pdPseudoInv lam t < ε := fun t ht ↦ by
      have hdist := hM t ((le_max_left M 0).trans ht)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (pdPseudoInv_mem_Icc ((le_max_right M 0).trans ht)).1] at hdist
      exact hdist
    have hev : ∀ᶠ x : ℝ in 𝓝[>] 0, max M 0 ≤ pdGen lam x :=
      (tendsto_atTop.mp (tendsto_pdGen_nhdsGT_zero_of_le hlam)) (max M 0)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
    have hopen : IsOpen {v : Fin d → unitInterval | (v i₀ : ℝ) < δ} :=
      isOpen_lt (continuous_subtype_val.comp (continuous_apply i₀)) continuous_const
    have hmem : u ∈ {v : Fin d → unitInterval | (v i₀ : ℝ) < δ} := by
      change (u i₀ : ℝ) < δ; rw [hi₀]; exact hδ_pos
    filter_upwards [hopen.mem_nhds hmem] with v hv
    rw [Real.dist_eq, sub_zero, pdMultiOp_def]
    split_ifs with hv0
    · simpa using hε
    · push Not at hv0
      have hv_pos : ∀ i, 0 < (v i : ℝ) := fun i ↦
        lt_of_le_of_ne' (unitInterval.nonneg (v i)) (hv0 i)
      have hsum_nn : 0 ≤ ∑ i : Fin d, pdGen lam (v i) :=
        Finset.sum_nonneg fun i _ ↦ pdGen_nonneg lam (hv_pos i)
      have hge : max M 0 ≤ pdGen lam (v i₀) := by
        apply hδ
        refine ⟨?_, hv_pos i₀⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hv_pos i₀)]
        exact hv
      have hsum_ge : max M 0 ≤ ∑ i : Fin d, pdGen lam (v i) :=
        hge.trans (Finset.single_le_sum (fun i _ ↦ pdGen_nonneg lam (hv_pos i))
          (Finset.mem_univ i₀))
      rw [abs_of_nonneg (pdPseudoInv_mem_Icc hsum_nn).1]
      exact hM' _ hsum_ge
  · push Not at hzero
    have hu_pos : ∀ i, 0 < (u i : ℝ) := fun i ↦
      lt_of_le_of_ne' (unitInterval.nonneg (u i)) (hzero i)
    have hopen : IsOpen {v : Fin d → unitInterval | ∀ i, 0 < (v i : ℝ)} := by
      have heq : {v : Fin d → unitInterval | ∀ i, 0 < (v i : ℝ)} =
          ⋂ i : Fin d, {v : Fin d → unitInterval | 0 < (v i : ℝ)} := by
        ext v; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_apply i))
    have hcont_sum : ContinuousAt (fun v : Fin d → unitInterval ↦
        ∑ i : Fin d, pdGen lam (v i)) u := by
      have hterm : ∀ i : Fin d, ContinuousAt (fun v : Fin d → unitInterval ↦ pdGen lam (v i)) u :=
        fun i ↦ ContinuousAt.comp
          (g := pdGen lam) (f := fun v : Fin d → unitInterval ↦ (v i : ℝ))
          (hasDerivAt_pdGen lam (hu_pos i)).continuousAt
          (continuous_subtype_val.comp (continuous_apply i)).continuousAt
      exact Finset.induction_on (s := Finset.univ)
        (by simpa using continuousAt_const)
        (fun a s ha ih ↦ ((hterm a).add ih).congr
          (Eventually.of_forall fun v ↦ by simp [Finset.sum_insert ha]))
    have hsum_nn : 0 ≤ ∑ i : Fin d, pdGen lam (u i) :=
      Finset.sum_nonneg fun i _ ↦ pdGen_nonneg lam (hu_pos i)
    have hcont_inv : ContinuousWithinAt (pdPseudoInv lam) (Set.Ici 0)
        (∑ i : Fin d, pdGen lam (u i)) :=
      continuousOn_pdPseudoInv lam _ hsum_nn
    have hcont_comp : ContinuousAt
        (fun v : Fin d → unitInterval ↦ pdPseudoInv lam (∑ i : Fin d, pdGen lam (v i))) u := by
      rw [ContinuousAt]
      refine hcont_inv.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hcont_sum.tendsto ?_)
      filter_upwards [hopen.mem_nhds hu_pos] with v hv
      exact Finset.sum_nonneg fun i _ ↦ pdGen_nonneg lam (hv i)
    refine hcont_comp.congr ?_
    filter_upwards [hopen.mem_nhds hu_pos] with v hv
    have hne : ¬ ∃ i : Fin d, (v i : ℝ) = 0 := by
      rintro ⟨i, hi⟩; exact (hv i).ne' hi
    rw [pdMultiOp_def, ite_eq_right hne]

private lemma isMultivariateCopula_pdMultiOp_three_of_lt_neg_one {lam : ℝ} (hlam : lam < -1) :
    IsMultivariateCopula 3 (pdMultiOp lam 3) := by
  rw [isMultivariateCopula_iff]
  refine ⟨fun u hu ↦ ?_, fun i t ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hu
    rw [pdMultiOp_def, ite_eq_left ⟨i, by simp [hi]⟩]
  · by_cases ht0 : t = 0
    · subst ht0
      rw [pdMultiOp_def, ite_eq_left ⟨i, by simp⟩]
      rfl
    · have ht_pos : 0 < (t : ℝ) :=
        lt_of_le_of_ne' (unitInterval.nonneg t) (Subtype.coe_ne_coe.mpr ht0)
      have hne : ¬ ∃ j : Fin 3, ((Function.update (1 : Fin 3 → unitInterval) i t j :
          unitInterval) : ℝ) = 0 := by
        rintro ⟨j, hj⟩
        rcases eq_or_ne j i with rfl | hji
        · simp [ht0] at hj
        · simp [hji] at hj
      rw [pdMultiOp_def, ite_eq_right hne]
      have hsum : (∑ j : Fin 3,
          pdGen lam ((Function.update (1 : Fin 3 → unitInterval) i t j :
            unitInterval) : ℝ)) = pdGen lam t := by
        refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_)
          (fun hi ↦ False.elim (hi (Finset.mem_univ i)))).trans (by simp)
        simp [hji]
      rw [hsum, pdPseudoInv_pdGen ⟨ht_pos, t.2.2⟩]
  · let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    have heps_mem : ∀ n : ℕ, eps n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦
      ⟨by dsimp [eps]; positivity,
        (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    let aSeq : ℕ → Fin 3 → unitInterval := fun n i ↦
      ⟨(1 - eps n) * (a i : ℝ) + eps n * (1 / 2 : ℝ), by
        have hε := heps_mem n
        constructor
        · nlinarith [(a i).2.1, hε.1, hε.2]
        · nlinarith [(a i).2.2, hε.1, hε.2]⟩
    let bSeq : ℕ → Fin 3 → unitInterval := fun n i ↦
      ⟨(1 - eps n) * (b i : ℝ) + eps n * (1 / 2 : ℝ), by
        have hε := heps_mem n
        constructor
        · nlinarith [(b i).2.1, hε.1, hε.2]
        · nlinarith [(b i).2.2, hε.1, hε.2]⟩
    have haSeq_pos : ∀ n i, 0 < (aSeq n i : ℝ) := fun n i ↦ by
      have hε := heps_mem n
      change 0 < (1 - eps n) * (a i : ℝ) + eps n * (1 / 2 : ℝ)
      nlinarith [(a i).2.1, hε.1, hε.2]
    have habSeq : ∀ n, aSeq n ≤ bSeq n := fun n i ↦ by
      have hε := heps_mem n
      change (1 - eps n) * (a i : ℝ) + eps n * (1 / 2 : ℝ) ≤
        (1 - eps n) * (b i : ℝ) + eps n * (1 / 2 : ℝ)
      have hle : (a i : ℝ) ≤ (b i : ℝ) := hab i
      nlinarith [hε.2]
    have heps_tend : Tendsto eps atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := h1.comp (tendsto_add_atTop_nat 1)
      refine h2.congr fun n ↦ ?_
      dsimp [eps, Function.comp_def]
      push_cast
      ring_nf
    have ha_tend : Tendsto aSeq atTop (𝓝 a) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_subtype_rng]
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub heps_tend).mul
        (tendsto_const_nhds (x := (a i : ℝ)))).add
        (heps_tend.mul (tendsto_const_nhds (x := (1 / 2 : ℝ))))
      simpa [aSeq] using h
    have hb_tend : Tendsto bSeq atTop (𝓝 b) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_subtype_rng]
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub heps_tend).mul
        (tendsto_const_nhds (x := (b i : ℝ)))).add
        (heps_tend.mul (tendsto_const_nhds (x := (1 / 2 : ℝ))))
      simpa [bSeq] using h
    have hcont : Continuous (pdMultiOp lam 3) := continuous_pdMultiOp_of_le_neg_one hlam.le 3
    have hvol_tend : Tendsto (fun n : ℕ ↦ hyperrectVol (pdMultiOp lam 3) (aSeq n) (bSeq n))
        atTop (𝓝 (hyperrectVol (pdMultiOp lam 3) a b)) := by
      have hv : ∀ (p q r : ℕ → unitInterval) (p₀ q₀ r₀ : unitInterval),
          Tendsto p atTop (𝓝 p₀) → Tendsto q atTop (𝓝 q₀) → Tendsto r atTop (𝓝 r₀) →
          Tendsto (fun n ↦ pdMultiOp lam 3 ![p n, q n, r n]) atTop
            (𝓝 (pdMultiOp lam 3 ![p₀, q₀, r₀])) := fun p q r p₀ q₀ r₀ hp hq hr ↦ by
        refine (hcont.tendsto ![p₀, q₀, r₀]).comp ?_
        rw [tendsto_pi_nhds]
        intro i
        fin_cases i
        · exact hp
        · exact hq
        · exact hr
      have ha0 := (tendsto_pi_nhds.mp ha_tend) 0
      have ha1 := (tendsto_pi_nhds.mp ha_tend) 1
      have ha2 := (tendsto_pi_nhds.mp ha_tend) 2
      have hb0 := (tendsto_pi_nhds.mp hb_tend) 0
      have hb1 := (tendsto_pi_nhds.mp hb_tend) 1
      have hb2 := (tendsto_pi_nhds.mp hb_tend) 2
      simp_rw [hyperrectVol_three_eq]
      exact (((((((hv _ _ _ _ _ _ hb0 hb1 hb2).sub (hv _ _ _ _ _ _ ha0 hb1 hb2)).sub
        (hv _ _ _ _ _ _ hb0 ha1 hb2)).sub (hv _ _ _ _ _ _ hb0 hb1 ha2)).add
        (hv _ _ _ _ _ _ ha0 ha1 hb2)).add (hv _ _ _ _ _ _ ha0 hb1 ha2)).add
        (hv _ _ _ _ _ _ hb0 ha1 ha2)).sub (hv _ _ _ _ _ _ ha0 ha1 ha2)
    exact ge_of_tendsto hvol_tend
      (Eventually.of_forall fun n ↦
        pdMultiOp_three_pos_vol_nonneg_of_lt_neg_one hlam (habSeq n) (haSeq_pos n))

/-- For every $\lambda \le -1 / 2$, `pdMultiOp lam 3` is a valid $3$-dimensional copula. -/
theorem isMultivariateCopula_pdMultiOp_three_of_le {lam : ℝ} (hlam : lam ≤ -1 / 2) :
    IsMultivariateCopula 3 (pdMultiOp lam 3) := by
  rcases lt_trichotomy lam (-1) with hlt | rfl | hgt
  · exact isMultivariateCopula_pdMultiOp_three_of_lt_neg_one hlt
  · exact (thm_completely_monotone_cases 3).1
  · exact thm_three_monotone hgt hlam

/-! ### 4. Non-Existence of Multivariate PD Copulas for All `λ > -1 / 2` and `d ≥ 3` -/

private lemma exists_neg_third_diff_of_deriv2_neg {ψ g g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hψ : ∀ y ∈ Set.Ioo a b, HasDerivAt ψ (-g y) y)
    (hg₁ : ∀ y ∈ Set.Ioo a b, HasDerivAt g (g₁ y) y)
    (hg₂ : ∀ y ∈ Set.Ioo a b, HasDerivAt g₁ (g₂ y) y)
    (hg₂_neg : ∀ y ∈ Set.Ioo a b, g₂ y < 0) :
    ∃ t h : ℝ, a < t ∧ 0 < h ∧ t + 3 * h < b ∧
      ψ t - 3 * ψ (t + h) + 3 * ψ (t + 2 * h) - ψ (t + 3 * h) < 0 := by
  set t : ℝ := a + (b - a) / 8
  set h : ℝ := (b - a) / 8
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hat : a < t := by dsimp [t]; linarith
  have htb : t + 3 * h < b := by dsimp [t, h]; linarith
  refine ⟨t, h, hat, hh_pos, htb, ?_⟩
  have hsub : Set.Icc t (t + 3 * h) ⊆ Set.Ioo a b := fun y hy ↦
    ⟨hat.trans_le hy.1, hy.2.trans_lt htb⟩
  have hcont_ψ : ContinuousOn ψ (Set.Icc t (t + 3 * h)) :=
    fun y hy ↦ (hψ y (hsub hy)).continuousAt.continuousWithinAt
  have hcont_g : ContinuousOn g (Set.Icc t (t + 3 * h)) :=
    fun y hy ↦ (hg₁ y (hsub hy)).continuousAt.continuousWithinAt
  have hF_deriv : ∀ y ∈ Set.Ioo t (t + h),
      HasDerivAt (fun x ↦ ψ x - 2 * ψ (x + h) + ψ (x + 2 * h))
        (-(g y - 2 * g (y + h) + g (y + 2 * h))) y := fun y hy ↦ by
    have hd0 := hψ y (hsub ⟨hy.1.le, by linarith [hy.2]⟩)
    have hd1 := (hψ (y + h) (hsub ⟨by linarith [hy.1], by linarith [hy.2]⟩)).comp y
      ((hasDerivAt_id y).add_const h)
    have hd2 := (hψ (y + 2 * h) (hsub ⟨by linarith [hy.1], by linarith [hy.2]⟩)).comp y
      ((hasDerivAt_id y).add_const (2 * h))
    refine ((hd0.sub (hd1.const_mul 2)).add hd2).congr_deriv ?_
    ring
  have hF_cont : ContinuousOn (fun x ↦ ψ x - 2 * ψ (x + h) + ψ (x + 2 * h))
      (Set.Icc t (t + h)) := by
    have hc0 : ContinuousOn ψ (Set.Icc t (t + h)) :=
      hcont_ψ.mono fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩
    have hc1 : ContinuousOn (fun x ↦ ψ (x + h)) (Set.Icc t (t + h)) :=
      hcont_ψ.comp (by fun_prop) fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hc2 : ContinuousOn (fun x ↦ ψ (x + 2 * h)) (Set.Icc t (t + h)) :=
      hcont_ψ.comp (by fun_prop) fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact (hc0.sub (hc1.const_mul 2)).add hc2
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope
    (fun x ↦ ψ x - 2 * ψ (x + h) + ψ (x + 2 * h))
    (fun y ↦ -(g y - 2 * g (y + h) + g (y + 2 * h)))
    (by linarith : t < t + h) hF_cont hF_deriv
  have hvol_eq : ψ t - 3 * ψ (t + h) + 3 * ψ (t + 2 * h) - ψ (t + 3 * h) =
      h * (g ξ - 2 * g (ξ + h) + g (ξ + 2 * h)) := by
    have hmul : ((ψ (t + h) - 2 * ψ (t + h + h) + ψ (t + h + 2 * h)) -
        (ψ t - 2 * ψ (t + h) + ψ (t + 2 * h))) =
        -(g ξ - 2 * g (ξ + h) + g (ξ + 2 * h)) * ((t + h) - t) := by
      rw [hξ_eq, div_mul_cancel₀ _ (by linarith : t + h - t ≠ 0)]
    have e1 : t + h + h = t + 2 * h := by ring
    have e2 : t + h + 2 * h = t + 3 * h := by ring
    rw [e1, e2] at hmul
    linarith
  have hG_deriv : ∀ y ∈ Set.Ioo ξ (ξ + h),
      HasDerivAt (fun x ↦ g (x + h) - g x) (g₁ (y + h) - g₁ y) y := fun y hy ↦ by
    have hd0 := hg₁ y (hsub ⟨hξ.1.le.trans hy.1.le, by linarith [hy.2, hξ.2]⟩)
    have hd1 := (hg₁ (y + h) (hsub ⟨by linarith [hy.1, hξ.1], by linarith [hy.2, hξ.2]⟩)).comp y
      ((hasDerivAt_id y).add_const h)
    refine (hd1.sub hd0).congr_deriv ?_
    ring
  have hG_cont : ContinuousOn (fun x ↦ g (x + h) - g x) (Set.Icc ξ (ξ + h)) := by
    have hc0 : ContinuousOn g (Set.Icc ξ (ξ + h)) :=
      hcont_g.mono fun y hy ↦ ⟨hξ.1.le.trans hy.1, by linarith [hy.2, hξ.2]⟩
    have hc1 : ContinuousOn (fun x ↦ g (x + h)) (Set.Icc ξ (ξ + h)) :=
      hcont_g.comp (by fun_prop) fun y hy ↦ ⟨by linarith [hy.1, hξ.1], by linarith [hy.2, hξ.2]⟩
    exact hc1.sub hc0
  obtain ⟨η, hη, hη_eq⟩ := exists_hasDerivAt_eq_slope
    (fun x ↦ g (x + h) - g x) (fun y ↦ g₁ (y + h) - g₁ y)
    (by linarith : ξ < ξ + h) hG_cont hG_deriv
  have hg2_eq : g ξ - 2 * g (ξ + h) + g (ξ + 2 * h) = h * (g₁ (η + h) - g₁ η) := by
    have hmul : (g (ξ + h + h) - g (ξ + h)) - (g (ξ + h) - g ξ) =
        (g₁ (η + h) - g₁ η) * ((ξ + h) - ξ) := by
      rw [hη_eq, div_mul_cancel₀ _ (by linarith : ξ + h - ξ ≠ 0)]
    have e1 : ξ + h + h = ξ + 2 * h := by ring
    rw [e1] at hmul
    linarith
  have hanti : StrictAntiOn g₁ (Set.Ioo a b) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo a b)
      (fun y hy ↦ (hg₂ y hy).continuousAt.continuousWithinAt) fun y hy ↦ ?_
    rw [interior_Ioo] at hy
    rw [(hg₂ y hy).deriv]
    exact hg₂_neg y hy
  have hη_mem : η ∈ Set.Ioo a b := hsub ⟨hξ.1.le.trans hη.1.le, by linarith [hη.2, hξ.2]⟩
  have hηh_mem : η + h ∈ Set.Ioo a b := hsub ⟨by linarith [hξ.1, hη.1], by linarith [hη.2, hξ.2]⟩
  have hneg : g₁ (η + h) < g₁ η := hanti hη_mem hηh_mem (by linarith)
  rw [hvol_eq, hg2_eq]
  exact mul_neg_of_pos_of_neg hh_pos (mul_neg_of_pos_of_neg hh_pos (sub_neg.mpr hneg))

private lemma not_isMultivariateCopula_three_of_neg_third_diff {lam t h : ℝ}
    (h1 : -1 < lam) (ht : 0 ≤ t) (hh : 0 ≤ h)
    (hneg : pdPseudoInv lam t - 3 * pdPseudoInv lam (t + h) +
        3 * pdPseudoInv lam (t + 2 * h) - pdPseudoInv lam (t + 3 * h) < 0) :
    ¬ IsMultivariateCopula 3 (pdMultiOp lam 3) := by
  intro hC
  let mkU : ∀ {z : ℝ}, 0 ≤ z → unitInterval :=
    fun {z} hz ↦ ⟨pdPseudoInv lam z, pdPseudoInv_mem_Icc hz⟩
  have hth_nn : 0 ≤ t + h := by linarith
  have h0_nn : (0 : ℝ) ≤ 0 := le_rfl
  let a : Fin 3 → unitInterval := ![mkU hth_nn, mkU hh, mkU hh]
  let b : Fin 3 → unitInterval := ![mkU ht, mkU h0_nn, mkU h0_nn]
  have hab : a ≤ b := by
    intro i
    fin_cases i
    · exact antitoneOn_pdPseudoInv lam ht hth_nn (by linarith)
    · exact antitoneOn_pdPseudoInv lam h0_nn hh hh
    · exact antitoneOn_pdPseudoInv lam h0_nn hh hh
  have hvol_nn : 0 ≤ hyperrectVol (pdMultiOp lam 3) a b :=
    (isMultivariateCopula_iff.mp hC).2.2 hab
  rw [hyperrectVol_three_eq] at hvol_nn
  dsimp [a, b] at hvol_nn
  rw [pdMultiOp_three_mkU h1 ht h0_nn h0_nn,
    pdMultiOp_three_mkU h1 hth_nn h0_nn h0_nn,
    pdMultiOp_three_mkU h1 ht hh h0_nn,
    pdMultiOp_three_mkU h1 ht h0_nn hh,
    pdMultiOp_three_mkU h1 hth_nn hh h0_nn,
    pdMultiOp_three_mkU h1 hth_nn h0_nn hh,
    pdMultiOp_three_mkU h1 ht hh hh,
    pdMultiOp_three_mkU h1 hth_nn hh hh] at hvol_nn
  simp only [add_zero] at hvol_nn
  have e2 : t + h + h = t + 2 * h := by ring
  have e3 : t + h + h + h = t + 3 * h := by ring
  rw [e3, e2] at hvol_nn
  linarith

private lemma pdMultiOp_three_not_copula_of_Ioc {lam : ℝ} (h1 : -1 / 2 < lam) (h2 : lam ≤ 0) :
    ¬ IsMultivariateCopula 3 (pdMultiOp lam 3) := by
  have hgt_neg1 : -1 < lam := by linarith
  rcases eq_or_lt_of_le h2 with rfl | hlam_neg
  · let g : ℝ → ℝ := fun t ↦ -deriv (pdPseudoInv 0) t
    let g₂ : ℝ → ℝ := fun t ↦
      -(Real.log (pdPseudoInv 0 t) + 3) /
        (pdPseudoInv 0 t ^ 2 * Real.log (pdPseudoInv 0 t) ^ 5)
    have hψ : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (pdPseudoInv 0) (-g y) y := by
      intro y hy
      have hy' : y ∈ Set.Ioo (0 : ℝ) (1 / ((0 : ℝ) + 1)) := by simpa using hy
      have hd := hasDerivAt_pdPseudoInv_of_mem_Ioo hgt_neg1 hy'
      simpa [g, hd.deriv] using hd
    set a : ℝ := pdGen 0 (Real.exp (-4))
    have hx₀_mem : Real.exp (-4) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos (-4), Real.exp_lt_one_iff.mpr (by norm_num)⟩
    have ha_mem : a ∈ Set.Ioo (0 : ℝ) 1 := by
      have ha1 : pdGen 0 1 < pdGen 0 (Real.exp (-4)) :=
        strictAntiOn_pdGen_Ioc 0 ⟨hx₀_mem.1, hx₀_mem.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hx₀_mem.2
      have ha2 : pdGen 0 (Real.exp (-4)) < pdGen 0 0 :=
        strictAntiOn_pdGen_Icc hgt_neg1 ⟨le_rfl, zero_le_one⟩ ⟨hx₀_mem.1.le, hx₀_mem.2.le⟩
          hx₀_mem.1
      rw [pdGen_one] at ha1
      rw [pdGen_zero_eq hgt_neg1] at ha2
      norm_num at ha2
      exact ⟨ha1, ha2⟩
    have hg₂_neg : ∀ y ∈ Set.Ioo a 1, g₂ y < 0 := by
      intro y hy
      have hy01 : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha_mem.1.trans hy.1, hy.2⟩
      have hy' : y ∈ Set.Ioo (0 : ℝ) (1 / ((0 : ℝ) + 1)) := by simpa using hy01
      have hx := pdPseudoInv_mem_Ioo_of_mem_Ioo hgt_neg1 hy'
      have hx_le : pdPseudoInv 0 y ≤ Real.exp (-4) := by
        calc pdPseudoInv 0 y ≤ pdPseudoInv 0 a :=
              antitoneOn_pdPseudoInv 0 ha_mem.1.le hy01.1.le hy.1.le
          _ = Real.exp (-4) := pdPseudoInv_pdGen ⟨hx₀_mem.1, hx₀_mem.2.le⟩
      have hlog_le : Real.log (pdPseudoInv 0 y) ≤ -4 := by
        calc Real.log (pdPseudoInv 0 y) ≤ Real.log (Real.exp (-4)) :=
              Real.log_le_log hx.1 hx_le
          _ = -4 := Real.log_exp (-4)
      have hlog_neg : Real.log (pdPseudoInv 0 y) < 0 := by linarith
      have hnum_pos : 0 < -(Real.log (pdPseudoInv 0 y) + 3) := by linarith
      have hden_neg : pdPseudoInv 0 y ^ 2 * Real.log (pdPseudoInv 0 y) ^ 5 < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_pos hx.1) (Odd.pow_neg (by decide) hlog_neg)
      exact div_neg_of_pos_of_neg hnum_pos hden_neg
    obtain ⟨t, h, hat, hh_pos, _, hneg⟩ := exists_neg_third_diff_of_deriv2_neg ha_mem.2
      (fun y hy ↦ hψ y ⟨ha_mem.1.trans hy.1, hy.2⟩)
      (fun y hy ↦ hasDerivAt_neg_deriv_pdPseudoInv_zero ⟨ha_mem.1.trans hy.1, hy.2⟩)
      (fun y hy ↦ hasDerivAt_second_neg_deriv_pdPseudoInv_zero ⟨ha_mem.1.trans hy.1, hy.2⟩)
      hg₂_neg
    exact not_isMultivariateCopula_three_of_neg_third_diff hgt_neg1
      (ha_mem.1.trans hat).le hh_pos.le hneg
  · set t₀ : ℝ := 1 / (lam + 1)
    let g : ℝ → ℝ := fun t ↦ -deriv (pdPseudoInv lam) t
    let g₁ : ℝ → ℝ :=
      fun t ↦ lam ^ 3 * (pdPseudoInv lam t) ^ (lam - 1) / ((pdPseudoInv lam t) ^ lam - 1) ^ 3
    let g₂ : ℝ → ℝ := fun t ↦
      lam ^ 4 * (pdPseudoInv lam t) ^ (lam - 2) *
        ((-2 * lam - 1) * (pdPseudoInv lam t) ^ lam + (1 - lam)) /
        ((pdPseudoInv lam t) ^ lam - 1) ^ 5
    have hψ : ∀ y ∈ Set.Ioo 0 t₀, HasDerivAt (pdPseudoInv lam) (-g y) y := by
      intro y hy
      have hd := hasDerivAt_pdPseudoInv_of_mem_Ioo hgt_neg1 hy
      simpa [g, hd.deriv] using hd
    have hg₁ : ∀ y ∈ Set.Ioo 0 t₀, HasDerivAt g (g₁ y) y :=
      fun y hy ↦ hasDerivAt_neg_deriv_pdPseudoInv_of_neg hgt_neg1 hlam_neg hy
    have hg₂ : ∀ y ∈ Set.Ioo 0 t₀, HasDerivAt g₁ (g₂ y) y :=
      fun y hy ↦ hasDerivAt_second_neg_deriv_pdPseudoInv_of_neg hgt_neg1 hlam_neg hy
    set q : ℝ := (1 + 2 * lam) / (2 * (1 - lam))
    have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
    have hq_lt_one : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    set x₀ : ℝ := q ^ (1 / (-lam))
    have hexp_pos : 0 < 1 / (-lam) := one_div_pos.mpr (neg_pos.mpr hlam_neg)
    have hx₀_mem : x₀ ∈ Set.Ioo 0 1 :=
      ⟨Real.rpow_pos_of_pos hq_pos _, Real.rpow_lt_one hq_pos.le hq_lt_one hexp_pos⟩
    have hx₀_pow : x₀ ^ lam = 2 * (1 - lam) / (1 + 2 * lam) := by
      dsimp [x₀]
      rw [← Real.rpow_mul hq_pos.le,
        show (1 / (-lam)) * lam = -1 by field_simp [hlam_neg.ne],
        Real.rpow_neg_one, inv_div]
    set a : ℝ := pdGen lam x₀
    have ha_mem : a ∈ Set.Ioo 0 t₀ := by
      have ha1 : pdGen lam 1 < pdGen lam x₀ :=
        strictAntiOn_pdGen_Ioc lam ⟨hx₀_mem.1, hx₀_mem.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hx₀_mem.2
      have ha2 : pdGen lam x₀ < pdGen lam 0 :=
        strictAntiOn_pdGen_Icc hgt_neg1 ⟨le_rfl, zero_le_one⟩ ⟨hx₀_mem.1.le, hx₀_mem.2.le⟩
          hx₀_mem.1
      rw [pdGen_one] at ha1
      rw [pdGen_zero_eq hgt_neg1] at ha2
      exact ⟨ha1, ha2⟩
    have hg₂_neg : ∀ y ∈ Set.Ioo a t₀, g₂ y < 0 := by
      intro y hy
      have hy0 : y ∈ Set.Ioo 0 t₀ := ⟨ha_mem.1.trans hy.1, hy.2⟩
      have hx := pdPseudoInv_mem_Ioo_of_mem_Ioo hgt_neg1 hy0
      have hx_le : pdPseudoInv lam y ≤ x₀ := by
        calc pdPseudoInv lam y ≤ pdPseudoInv lam a :=
              antitoneOn_pdPseudoInv lam ha_mem.1.le hy0.1.le hy.1.le
          _ = x₀ := pdPseudoInv_pdGen ⟨hx₀_mem.1, hx₀_mem.2.le⟩
      have hpow_ge : x₀ ^ lam ≤ (pdPseudoInv lam y) ^ lam := by
        have h1pow : x₀ ^ lam = (x₀ ^ (-lam))⁻¹ := by
          rw [← Real.rpow_neg hx₀_mem.1.le, neg_neg]
        have h2pow : (pdPseudoInv lam y) ^ lam = ((pdPseudoInv lam y) ^ (-lam))⁻¹ := by
          rw [← Real.rpow_neg hx.1.le, neg_neg]
        rw [h1pow, h2pow]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx.1 (-lam))
          (Real.rpow_le_rpow hx.1.le hx_le (neg_pos.mpr hlam_neg).le)
      have hlam4 : 0 < lam ^ 4 := Even.pow_pos (by decide) hlam_neg.ne
      have hrpow : 0 < (pdPseudoInv lam y) ^ (lam - 2) := Real.rpow_pos_of_pos hx.1 _
      have hden : 0 < ((pdPseudoInv lam y) ^ lam - 1) ^ 5 :=
        pow_pos (sub_pos.mpr (one_lt_rpow_of_mem_Ioo_of_neg hx hlam_neg)) 5
      have hfac_neg : (-2 * lam - 1) * (pdPseudoInv lam y) ^ lam + (1 - lam) < 0 := by
        have hmul_le : (-2 * lam - 1) * (pdPseudoInv lam y) ^ lam ≤
            (-2 * lam - 1) * x₀ ^ lam :=
          mul_le_mul_of_nonpos_left hpow_ge (by linarith)
        have hpos12 : (0 : ℝ) < 1 + 2 * lam := by linarith
        have heq : (-2 * lam - 1) * (2 * (1 - lam) / (1 + 2 * lam)) + (1 - lam) = -(1 - lam) := by
          field_simp [hpos12.ne']
          ring
        rw [hx₀_pow] at hmul_le
        linarith
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hlam4 hrpow) hfac_neg) hden
    obtain ⟨t, h, hat, hh_pos, _, hneg⟩ := exists_neg_third_diff_of_deriv2_neg ha_mem.2
      (fun y hy ↦ hψ y ⟨ha_mem.1.trans hy.1, hy.2⟩)
      (fun y hy ↦ hg₁ y ⟨ha_mem.1.trans hy.1, hy.2⟩)
      (fun y hy ↦ hg₂ y ⟨ha_mem.1.trans hy.1, hy.2⟩)
      hg₂_neg
    exact not_isMultivariateCopula_three_of_neg_third_diff hgt_neg1
      (ha_mem.1.trans hat).le hh_pos.le hneg

/-- For every $\lambda > -1 / 2$ and every dimension $d \ge 3$, `pdMultiOp lam d` fails to be a
multivariate $d$-copula. -/
theorem not_isMultivariateCopula_pdMultiOp_of_gt_neg_half {lam : ℝ} (hlam : -1 / 2 < lam)
    {d : ℕ} (hd : 3 ≤ d) : ¬ IsMultivariateCopula d (pdMultiOp lam d) := by
  rcases lt_or_ge 0 lam with hpos | hle
  · exact thm_no_pd_copulas_d_geq_3_lambda_above_0 hpos hd
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    intro hC
    have hind : ∀ m : ℕ, ∀ C : MultivariateCopula (3 + m),
        (∀ u, C u = pdMultiOp lam (3 + m) u) → False := by
      intro m
      induction m with
      | zero =>
        intro C hCeq
        have heq : (C : (Fin 3 → unitInterval) → ℝ) = pdMultiOp lam 3 := funext hCeq
        exact pdMultiOp_three_not_copula_of_Ioc hlam hle (heq ▸ C.isMultivariateCopula)
      | succ m ih =>
        intro C hCeq
        refine ih C.marginalLast fun u ↦ ?_
        rw [C.marginalLast_apply, hCeq]
        exact pdMultiOp_snoc_one lam (3 + m) u
    exact hind k (MultivariateCopula.ofIsMultivariateCopula (pdMultiOp lam (3 + k)) hC)
      fun u ↦ MultivariateCopula.ofIsMultivariateCopula_apply (pdMultiOp lam (3 + k)) hC u

/-- Sharp trivariate characterization: `pdMultiOp lam 3` is a valid $3$-dimensional copula if and
only if $\lambda \le -1 / 2$. -/
theorem isMultivariateCopula_pdMultiOp_three_iff (lam : ℝ) :
    IsMultivariateCopula 3 (pdMultiOp lam 3) ↔ lam ≤ -1 / 2 :=
  ⟨fun hC ↦ by
    by_contra hlt
    push Not at hlt
    exact not_isMultivariateCopula_pdMultiOp_of_gt_neg_half hlt le_rfl hC,
    isMultivariateCopula_pdMultiOp_three_of_le⟩

end Papers.arxiv_2510_06177
