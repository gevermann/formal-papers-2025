module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinling Wang, Xiaoyu Shen, Fang Fang, "A
   Note on the Conditions for COS Convergence", arXiv:2512.02745 (v1),
   https://arxiv.org/abs/2512.02745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2512_02745.MomentBound1DTail

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Generalized One-Dimensional Moment Bound for COS Convergence

This module formalizes Proposition 1 and Corollary 1 in Section 3 of Wang, Shen, and Fang
(`arXiv:2512.02745v1`), combining the positive and negative tail-block bounds from
`MomentBound1DTail` to establish modewise summability, the main and tail-sensitive $L^{-p}$ rate
bounds, asymptotic decay, and COS-admissibility under a weighted $L^2$ moment condition, together
with the corollary for bounded densities possessing a finite $(1 + \varepsilon)$-moment.

## Main declarations

* `summableCosTailEnergy1D_of_moment_bound`, `cosTailEnergy1D_le_mainBound`,
  `cosTailEnergy1D_le_tailRate`, `cosTailEnergy1D_le_uniformRate`: modewise summability of $B(L)$,
  the main moment inequality, tail-sensitive rate bound, and uniform $L^{-p}$ rate bound.
* `isCosAdmissible1D_of_moment_bound`, `cosTailEnergy1D_isBigO_rpow_neg`,
  `cosTailEnergy1D_le_two_mul_zeta_add_isLittleO`: COS-admissibility, $O(L^{-p})$ decay, and
  sharpened $2\zeta(p) L^{-p} \int |x|^p f(x)^2\,dx + o(L^{-p})$ asymptotic upper bound.
* `memLp_two_of_bounded_integrable`, `integrable_abs_rpow_mul_sq_of_bounded`,
  `isCosAdmissible1D_of_bounded_moment`, `cosTailEnergy1D_le_of_bounded_moment`: bounded
  nonnegative density results with finite $(1 + \varepsilon)$-moment.

## Source correspondence

* `main.tex` (`arXiv:2512.02745v1`, Section 3):
  * Proposition 1 (`\label{prop:moment}`, lines 141–207):
    * Equation `\label{eq:mainBound}` (line 144): `summableCosTailEnergy1D_of_moment_bound`,
      `cosTailEnergy1D_le_mainBound`.
    * Equation `\label{eq:tailRate}` (line 148): `cosTailEnergy1D_le_tailRate`.
    * Equation `\label{eq:uniformRate}` (line 152): `cosTailEnergy1D_le_uniformRate`.
    * COS-admissibility and asymptotics (lines 142, 154–157):
      `isCosAdmissible1D_of_moment_bound`, `cosTailEnergy1D_isBigO_rpow_neg`,
      `cosTailEnergy1D_le_two_mul_zeta_add_isLittleO`.
  * Corollary 1 (lines 211–234): `memLp_two_of_bounded_integrable`,
    `integrable_abs_rpow_mul_sq_of_bounded`, `isCosAdmissible1D_of_bounded_moment`,
    `cosTailEnergy1D_le_of_bounded_moment`.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2512_02745

section MainMomentBounds

private lemma compl_Icc_eq_Iio_union_Ioi (L : ℝ) :
    (Icc (-L) L)ᶜ = Iio (-L) ∪ Ioi L := by
  ext x
  simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]

private lemma disjoint_Iio_Ioi_of_pos {L : ℝ} (hL : 0 < L) :
    Disjoint (Iio (-L)) (Ioi L) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  linarith [mem_Iio.mp hx1, mem_Ioi.mp hx2]

private lemma setIntegral_compl_Icc_eq_add {g : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hg : Integrable g volume) :
    ∫ x in (Icc (-L) L)ᶜ, g x = (∫ x in Iio (-L), g x) + ∫ x in Ici L, g x := by
  rw [compl_Icc_eq_Iio_union_Ioi,
    setIntegral_union (disjoint_Iio_Ioi_of_pos hL) measurableSet_Ioi hg.integrableOn
      hg.integrableOn,
    setIntegral_congr_set Ioi_ae_eq_Ici]

/-- Modewise summability of the tail cosine energy series $B(L)$ for every $L > 0$ under the
weighted $L^2$ moment condition ($p > 1$). -/
theorem summableCosTailEnergy1D_of_moment_bound {f : ℝ → ℝ} {p L : ℝ} (hp : 1 < p) (hL : 0 < L)
    (hf_int : Integrable f volume) (hf_L2 : MemLp f 2 volume)
    (hm : Integrable (fun x : ℝ ↦ |x| ^ p * f x ^ 2) volume) :
    SummableCosTailEnergy1D f L := by
  rw [summableCosTailEnergy1D_iff]
  obtain ⟨hsumm_pos, _⟩ := tsum_cosPosTailIntegral_sq_le hp hL hf_int hf_L2 hm
  obtain ⟨hsumm_neg, _⟩ := tsum_cosNegTailIntegral_sq_le hp hL hf_int hf_L2 hm
  have hsplit_k : ∀ k : ℕ,
      ∫ x in (Icc (-L) L)ᶜ, f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L)) =
        cosNegTailIntegral f L k + cosPosTailIntegral f L k := by
    intro k
    have hmeas : Measurable fun x : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L)) := by
      fun_prop
    have hint : Integrable
        (fun x : ℝ ↦ f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) volume := by
      refine hf_int.mono (hf_int.aestronglyMeasurable.mul hmeas.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg (f x)) (Real.abs_cos_le_one _)
    rw [setIntegral_compl_Icc_eq_add hL hint, cosNegTailIntegral_def, cosPosTailIntegral_def]
  have hterm_le : ∀ k : ℕ,
      (1 / L) * (∫ x in (Icc (-L) L)ᶜ,
          f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2 ≤
        2 * ((1 / L) * cosNegTailIntegral f L k ^ 2) +
          2 * ((1 / L) * cosPosTailIntegral f L k ^ 2) := by
    intro k
    rw [hsplit_k k]
    have hsq : (cosNegTailIntegral f L k + cosPosTailIntegral f L k) ^ 2 ≤
        2 * cosNegTailIntegral f L k ^ 2 + 2 * cosPosTailIntegral f L k ^ 2 := by
      have hsub : 0 ≤ (cosNegTailIntegral f L k - cosPosTailIntegral f L k) ^ 2 := sq_nonneg _
      linarith
    have h1L : 0 ≤ 1 / L := one_div_nonneg.mpr hL.le
    calc
      (1 / L) * (cosNegTailIntegral f L k + cosPosTailIntegral f L k) ^ 2
        ≤ (1 / L) * (2 * cosNegTailIntegral f L k ^ 2 + 2 * cosPosTailIntegral f L k ^ 2) :=
          mul_le_mul_of_nonneg_left hsq h1L
      _ = 2 * ((1 / L) * cosNegTailIntegral f L k ^ 2) +
            2 * ((1 / L) * cosPosTailIntegral f L k ^ 2) := by ring
  exact Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (one_div_nonneg.mpr hL.le) (sq_nonneg _))
    hterm_le ((hsumm_neg.mul_left 2).add (hsumm_pos.mul_left 2))

/-- Main moment-based COS tail energy inequality: for $p > 1$ and $L > 0$,
$B(L) \le 2\zeta(p)\left(L^{-p}\int_{|x| > L}|x|^p f(x)^2\,dx + \int_{|x| > L} f(x)^2\,dx\right)$.
-/
theorem cosTailEnergy1D_le_mainBound {f : ℝ → ℝ} {p L : ℝ} (hp : 1 < p) (hL : 0 < L)
    (hf_int : Integrable f volume) (hf_L2 : MemLp f 2 volume)
    (hm : Integrable (fun x : ℝ ↦ |x| ^ p * f x ^ 2) volume) :
    cosTailEnergy1D f L ≤
      2 * (riemannZeta (p : ℂ)).re *
        (L ^ (-p) * (∫ x in (Icc (-L) L)ᶜ, |x| ^ p * f x ^ 2) +
          ∫ x in (Icc (-L) L)ᶜ, f x ^ 2) := by
  rw [cosTailEnergy1D_def]
  obtain ⟨hsumm_pos, hle_pos⟩ := tsum_cosPosTailIntegral_sq_le hp hL hf_int hf_L2 hm
  obtain ⟨hsumm_neg, hle_neg⟩ := tsum_cosNegTailIntegral_sq_le hp hL hf_int hf_L2 hm
  have hsplit_k : ∀ k : ℕ,
      ∫ x in (Icc (-L) L)ᶜ, f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L)) =
        cosNegTailIntegral f L k + cosPosTailIntegral f L k := by
    intro k
    have hmeas : Measurable fun x : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L)) := by
      fun_prop
    have hint : Integrable
        (fun x : ℝ ↦ f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) volume := by
      refine hf_int.mono (hf_int.aestronglyMeasurable.mul hmeas.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg (f x)) (Real.abs_cos_le_one _)
    rw [setIntegral_compl_Icc_eq_add hL hint, cosNegTailIntegral_def, cosPosTailIntegral_def]
  have hterm_le : ∀ k : ℕ,
      (1 / L) * (∫ x in (Icc (-L) L)ᶜ,
          f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2 ≤
        2 * ((1 / L) * cosNegTailIntegral f L k ^ 2) +
          2 * ((1 / L) * cosPosTailIntegral f L k ^ 2) := by
    intro k
    rw [hsplit_k k]
    have hsq : (cosNegTailIntegral f L k + cosPosTailIntegral f L k) ^ 2 ≤
        2 * cosNegTailIntegral f L k ^ 2 + 2 * cosPosTailIntegral f L k ^ 2 := by
      have hsub : 0 ≤ (cosNegTailIntegral f L k - cosPosTailIntegral f L k) ^ 2 := sq_nonneg _
      linarith
    have h1L : 0 ≤ 1 / L := one_div_nonneg.mpr hL.le
    calc
      (1 / L) * (cosNegTailIntegral f L k + cosPosTailIntegral f L k) ^ 2
        ≤ (1 / L) * (2 * cosNegTailIntegral f L k ^ 2 + 2 * cosPosTailIntegral f L k ^ 2) :=
          mul_le_mul_of_nonneg_left hsq h1L
      _ = 2 * ((1 / L) * cosNegTailIntegral f L k ^ 2) +
            2 * ((1 / L) * cosPosTailIntegral f L k ^ 2) := by ring
  have hsumm_rhs : Summable fun k : ℕ ↦
      2 * ((1 / L) * cosNegTailIntegral f L k ^ 2) +
        2 * ((1 / L) * cosPosTailIntegral f L k ^ 2) :=
    (hsumm_neg.mul_left 2).add (hsumm_pos.mul_left 2)
  have hsumm_lhs : Summable fun k : ℕ ↦
      (1 / L) * (∫ x in (Icc (-L) L)ᶜ,
        f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2 :=
    summableCosTailEnergy1D_iff.mp (summableCosTailEnergy1D_of_moment_bound hp hL hf_int hf_L2 hm)
  have hf_sq : Integrable (fun x : ℝ ↦ f x ^ 2) volume := hf_L2.integrable_sq
  calc
    ∑' k : ℕ, (1 / L) * (∫ x in (Icc (-L) L)ᶜ,
        f x * Real.cos ((k : ℝ) * Real.pi * (x + L) / (2 * L))) ^ 2
      ≤ ∑' k : ℕ, (2 * ((1 / L) * cosNegTailIntegral f L k ^ 2) +
          2 * ((1 / L) * cosPosTailIntegral f L k ^ 2)) :=
        Summable.tsum_le_tsum hterm_le hsumm_lhs hsumm_rhs
    _ = 2 * (∑' k : ℕ, (1 / L) * cosNegTailIntegral f L k ^ 2) +
          2 * (∑' k : ℕ, (1 / L) * cosPosTailIntegral f L k ^ 2) := by
        rw [(hsumm_neg.mul_left 2).tsum_add (hsumm_pos.mul_left 2)]
        congr 1 <;> exact tsum_mul_left
    _ ≤ 2 * ((riemannZeta (p : ℂ)).re *
          (L ^ (-p) * (∫ x in Iio (-L), |x| ^ p * f x ^ 2) + ∫ x in Iio (-L), f x ^ 2)) +
        2 * ((riemannZeta (p : ℂ)).re *
          (L ^ (-p) * (∫ x in Ici L, |x| ^ p * f x ^ 2) + ∫ x in Ici L, f x ^ 2)) := by
        gcongr
    _ = 2 * (riemannZeta (p : ℂ)).re *
          (L ^ (-p) * ((∫ x in Iio (-L), |x| ^ p * f x ^ 2) + ∫ x in Ici L, |x| ^ p * f x ^ 2) +
            ((∫ x in Iio (-L), f x ^ 2) + ∫ x in Ici L, f x ^ 2)) := by ring
    _ = 2 * (riemannZeta (p : ℂ)).re *
          (L ^ (-p) * (∫ x in (Icc (-L) L)ᶜ, |x| ^ p * f x ^ 2) +
            ∫ x in (Icc (-L) L)ᶜ, f x ^ 2) := by
        rw [← setIntegral_compl_Icc_eq_add hL hm, ← setIntegral_compl_Icc_eq_add hL hf_sq]

private lemma setIntegral_sq_compl_Icc_le_rpow_neg_mul {f : ℝ → ℝ} {p L : ℝ} (hp : 0 ≤ p)
    (hL : 0 < L) (hf_L2 : MemLp f 2 volume)
    (hm : Integrable (fun x : ℝ ↦ |x| ^ p * f x ^ 2) volume) :
    ∫ x in (Icc (-L) L)ᶜ, f x ^ 2 ≤ L ^ (-p) * ∫ x in (Icc (-L) L)ᶜ, |x| ^ p * f x ^ 2 := by
  rw [← integral_const_mul]
  refine setIntegral_mono_on hf_L2.integrable_sq.integrableOn
    (hm.integrableOn.const_mul (L ^ (-p))) measurableSet_Icc.compl fun x hx ↦ ?_
  have habs_gt : L < |x| := by
    rw [compl_Icc_eq_Iio_union_Ioi] at hx
    rcases hx with hx_neg | hx_pos
    · rw [abs_of_neg ((mem_Iio.mp hx_neg).trans (neg_lt_zero.mpr hL))]
      linarith [mem_Iio.mp hx_neg]
    · rw [abs_of_pos (hL.trans (mem_Ioi.mp hx_pos))]
      exact mem_Ioi.mp hx_pos
  have hLp_le : L ^ p ≤ |x| ^ p := Real.rpow_le_rpow hL.le habs_gt.le hp
  have hone_le : 1 ≤ L ^ (-p) * |x| ^ p := by
    rw [Real.rpow_neg hL.le]
    exact (one_le_inv_mul₀ (Real.rpow_pos_of_pos hL p)).mpr hLp_le
  calc
    f x ^ 2 = 1 * f x ^ 2 := (one_mul _).symm
    _ ≤ (L ^ (-p) * |x| ^ p) * f x ^ 2 := mul_le_mul_of_nonneg_right hone_le (sq_nonneg _)
    _ = L ^ (-p) * (|x| ^ p * f x ^ 2) := by ring

/-- Tail-sensitive moment rate bound for $p > 1$ and $L > 0$:
$B(L) \le 4\zeta(p)\,L^{-p}\int_{|x| > L} |x|^p f(x)^2\,dx$. -/
theorem cosTailEnergy1D_le_tailRate {f : ℝ → ℝ} {p L : ℝ} (hp : 1 < p) (hL : 0 < L)
    (hf_int : Integrable f volume) (hf_L2 : MemLp f 2 volume)
    (hm : Integrable (fun x : ℝ ↦ |x| ^ p * f x ^ 2) volume) :
    cosTailEnergy1D f L ≤
      4 * (riemannZeta (p : ℂ)).re * L ^ (-p) * ∫ x in (Icc (-L) L)ᶜ, |x| ^ p * f x ^ 2 := by
  have hmain := cosTailEnergy1D_le_mainBound hp hL hf_int hf_L2 hm
  have htail := setIntegral_sq_compl_Icc_le_rpow_neg_mul (by linarith : 0 ≤ p) hL hf_L2 hm
  have hzeta_nn := re_riemannZeta_nonneg hp
  calc
    cosTailEnergy1D f L
      ≤ 2 * (riemannZeta (p : ℂ)).re *
          (L ^ (-p) * (∫ x in (Icc (-L) L)ᶜ, |x| ^ p * f x ^ 2) +
            ∫ x in (Icc (-L) L)ᶜ, f x ^ 2) := hmain
    _ ≤ 2 * (riemannZeta (p : ℂ)).re *
          (L ^ (-p) * (∫ x in (Icc (-L) L)ᶜ, |x| ^ p * f x ^ 2) +
            L ^ (-p) * (∫ x in (Icc (-L) L)ᶜ, |x| ^ p * f x ^ 2)) := by
        gcongr
    _ = 4 * (riemannZeta (p : ℂ)).re * L ^ (-p) * ∫ x in (Icc (-L) L)ᶜ, |x| ^ p * f x ^ 2 := by
        ring

/-- Uniform moment rate bound for $p > 1$ and $L > 0$:
$B(L) \le 4\zeta(p)\,L^{-p}\int_{\mathbb{R}} |x|^p f(x)^2\,dx$. -/
theorem cosTailEnergy1D_le_uniformRate {f : ℝ → ℝ} {p L : ℝ} (hp : 1 < p) (hL : 0 < L)
    (hf_int : Integrable f volume) (hf_L2 : MemLp f 2 volume)
    (hm : Integrable (fun x : ℝ ↦ |x| ^ p * f x ^ 2) volume) :
    cosTailEnergy1D f L ≤
      4 * (riemannZeta (p : ℂ)).re * L ^ (-p) * ∫ x : ℝ, |x| ^ p * f x ^ 2 := by
  have htail := cosTailEnergy1D_le_tailRate hp hL hf_int hf_L2 hm
  have hle_full : ∫ x in (Icc (-L) L)ᶜ, |x| ^ p * f x ^ 2 ≤ ∫ x : ℝ, |x| ^ p * f x ^ 2 :=
    setIntegral_le_integral hm (Filter.Eventually.of_forall fun x ↦ by positivity)
  have hcoeff_nn : 0 ≤ 4 * (riemannZeta (p : ℂ)).re * L ^ (-p) :=
    mul_nonneg (mul_nonneg (by norm_num) (re_riemannZeta_nonneg hp)) (by positivity)
  exact htail.trans (mul_le_mul_of_nonneg_left hle_full hcoeff_nn)

end MainMomentBounds

section AsymptoticsAndAdmissibility

private lemma tendsto_tail_moment_integral_zero {f : ℝ → ℝ} {p : ℝ}
    (hm : Integrable (fun x : ℝ ↦ |x| ^ p * f x ^ 2) volume) :
    Tendsto (fun L : ℝ ↦ ∫ x in (Icc (-L) L)ᶜ, |x| ^ p * f x ^ 2) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun x ↦ |x| ^ p * f x ^ 2
  have hg_nn : ∀ x, 0 ≤ g x :=
    fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg x) p) (sq_nonneg _)
  have heq : (fun L : ℝ ↦ ∫ x in (Icc (-L) L)ᶜ, g x) =
      fun L : ℝ ↦ ∫ x : ℝ, (Icc (-L) L)ᶜ.indicator g x := by
    ext L
    exact (integral_indicator measurableSet_Icc.compl).symm
  rw [heq]
  have hlim : Tendsto (fun L : ℝ ↦ ∫ x : ℝ, (Icc (-L) L)ᶜ.indicator g x)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence g
      (Filter.Eventually.of_forall fun L ↦
        hm.aestronglyMeasurable.indicator measurableSet_Icc.compl)
      (Filter.Eventually.of_forall fun L ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      hm (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (hg_nn x))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop |x|] with L hL
      have hx_mem : x ∈ Icc (-L) L := abs_le.mp hL
      exact (indicator_of_notMem (not_not.mpr hx_mem) g).symm
  simpa using hlim

/-- Asymptotic $O(L^{-p})$ decay of the tail cosine energy $B(L)$ as $L \to \infty$. -/
theorem cosTailEnergy1D_isBigO_rpow_neg {f : ℝ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf_int : Integrable f volume) (hf_L2 : MemLp f 2 volume)
    (hm : Integrable (fun x : ℝ ↦ |x| ^ p * f x ^ 2) volume) :
    cosTailEnergy1D f =O[atTop] fun L : ℝ ↦ L ^ (-p) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * (riemannZeta (p : ℂ)).re * ∫ x : ℝ, |x| ^ p * f x ^ 2, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [Real.norm_of_nonneg (cosTailEnergy1D_nonneg f hL.le),
    Real.norm_of_nonneg (Real.rpow_nonneg hL.le (-p))]
  have hunif := cosTailEnergy1D_le_uniformRate hp hL hf_int hf_L2 hm
  linarith

/-- Sharpened asymptotic upper bound
$B(L) \le 2\zeta(p)\,L^{-p}\int_{\mathbb{R}} |x|^p f(x)^2\,dx + o(L^{-p})$ as $L \to \infty$. -/
theorem cosTailEnergy1D_le_two_mul_zeta_add_isLittleO {f : ℝ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf_int : Integrable f volume) (hf_L2 : MemLp f 2 volume)
    (hm : Integrable (fun x : ℝ ↦ |x| ^ p * f x ^ 2) volume) :
    ∃ r : ℝ → ℝ, r =o[atTop] (fun L : ℝ ↦ L ^ (-p)) ∧
      ∀ᶠ L in atTop,
        cosTailEnergy1D f L ≤
          2 * (riemannZeta (p : ℂ)).re * L ^ (-p) * (∫ x : ℝ, |x| ^ p * f x ^ 2) + r L := by
  let r : ℝ → ℝ := fun L ↦ 2 * (riemannZeta (p : ℂ)).re * ∫ x in (Icc (-L) L)ᶜ, f x ^ 2
  refine ⟨r, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    let φ : ℝ → ℝ := fun L ↦
      2 * (riemannZeta (p : ℂ)).re * ∫ x in (Icc (-L) L)ᶜ, |x| ^ p * f x ^ 2
    have hφ_lim : Tendsto φ atTop (𝓝 0) := by
      simpa [φ, mul_zero] using
        (tendsto_tail_moment_integral_zero hm).const_mul (2 * (riemannZeta (p : ℂ)).re)
    have hφ_ev : ∀ᶠ L in atTop, φ L < c := (tendsto_order.mp hφ_lim).2 c hc
    filter_upwards [eventually_gt_atTop (0 : ℝ), hφ_ev] with L hL hφL
    have hr_nn : 0 ≤ r L := mul_nonneg (mul_nonneg zero_le_two (re_riemannZeta_nonneg hp))
      (setIntegral_nonneg measurableSet_Icc.compl fun _ _ ↦ sq_nonneg _)
    have hr_le : r L ≤ φ L * L ^ (-p) := by
      dsimp only [r, φ]
      have htail := setIntegral_sq_compl_Icc_le_rpow_neg_mul (by linarith : 0 ≤ p) hL hf_L2 hm
      have h2z : 0 ≤ 2 * (riemannZeta (p : ℂ)).re :=
        mul_nonneg zero_le_two (re_riemannZeta_nonneg hp)
      calc
        2 * (riemannZeta (p : ℂ)).re * ∫ x in (Icc (-L) L)ᶜ, f x ^ 2
          ≤ 2 * (riemannZeta (p : ℂ)).re *
              (L ^ (-p) * ∫ x in (Icc (-L) L)ᶜ, |x| ^ p * f x ^ 2) :=
            mul_le_mul_of_nonneg_left htail h2z
        _ = (2 * (riemannZeta (p : ℂ)).re * ∫ x in (Icc (-L) L)ᶜ, |x| ^ p * f x ^ 2) *
              L ^ (-p) := by ring
    rw [Real.norm_of_nonneg hr_nn, Real.norm_of_nonneg (Real.rpow_nonneg hL.le (-p))]
    exact hr_le.trans (mul_le_mul_of_nonneg_right hφL.le (Real.rpow_nonneg hL.le (-p)))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hmain := cosTailEnergy1D_le_mainBound hp hL hf_int hf_L2 hm
    have hle_full : ∫ x in (Icc (-L) L)ᶜ, |x| ^ p * f x ^ 2 ≤ ∫ x : ℝ, |x| ^ p * f x ^ 2 :=
      setIntegral_le_integral hm (Filter.Eventually.of_forall fun x ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg x) p) (sq_nonneg _))
    have hcoeff_nn : 0 ≤ 2 * (riemannZeta (p : ℂ)).re * L ^ (-p) :=
      mul_nonneg (mul_nonneg zero_le_two (re_riemannZeta_nonneg hp)) (by positivity)
    calc
      cosTailEnergy1D f L
        ≤ 2 * (riemannZeta (p : ℂ)).re *
            (L ^ (-p) * (∫ x in (Icc (-L) L)ᶜ, |x| ^ p * f x ^ 2) +
              ∫ x in (Icc (-L) L)ᶜ, f x ^ 2) := hmain
      _ = 2 * (riemannZeta (p : ℂ)).re * L ^ (-p) *
            (∫ x in (Icc (-L) L)ᶜ, |x| ^ p * f x ^ 2) + r L := by ring
      _ ≤ 2 * (riemannZeta (p : ℂ)).re * L ^ (-p) * (∫ x : ℝ, |x| ^ p * f x ^ 2) + r L := by
          gcongr

/-- One-dimensional COS-admissibility for any $f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ with
$\int_{\mathbb{R}} |x|^p f(x)^2\,dx < \infty$ ($p > 1$). -/
theorem isCosAdmissible1D_of_moment_bound {f : ℝ → ℝ} {p : ℝ} (hp : 1 < p)
    (hf_int : Integrable f volume) (hf_L2 : MemLp f 2 volume)
    (hm : Integrable (fun x : ℝ ↦ |x| ^ p * f x ^ 2) volume) :
    IsCosAdmissible1D f := by
  rw [isCosAdmissible1D_iff]
  refine ⟨hf_int, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact summableCosTailEnergy1D_of_moment_bound hp hL hf_int hf_L2 hm
  · have hrpow_lim : Tendsto (fun L : ℝ ↦ L ^ (-p)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < p)
    have hupper_lim :
        Tendsto (fun L : ℝ ↦ 4 * (riemannZeta (p : ℂ)).re * L ^ (-p) * ∫ x : ℝ, |x| ^ p * f x ^ 2)
          atTop (𝓝 0) := by
      have h1 := (hrpow_lim.const_mul (4 * (riemannZeta (p : ℂ)).re)).mul_const
        (∫ x : ℝ, |x| ^ p * f x ^ 2)
      simpa using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
      exact cosTailEnergy1D_nonneg f hL
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      exact cosTailEnergy1D_le_uniformRate hp hL hf_int hf_L2 hm

end AsymptoticsAndAdmissibility

section BoundedDensityCorollary

/-- Every integrable nonnegative function bounded above by $M$ belongs to $L^2(\mathbb{R})$. -/
theorem memLp_two_of_bounded_integrable {f : ℝ → ℝ} {M : ℝ}
    (hf_int : Integrable f volume) (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ M) :
    MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq hf_int.aestronglyMeasurable]
  refine (hf_int.const_mul M).mono' (hf_int.aestronglyMeasurable.pow 2)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hf_le x) (hf_nn x)

/-- Boundedness $0 \le f \le M$ upgrades a finite $(1 + \varepsilon)$-moment
$\int_{\mathbb{R}} |x|^{1 + \varepsilon} f(x)\,dx < \infty$ to the square-integrable moment
condition $\int_{\mathbb{R}} |x|^{1 + \varepsilon} f(x)^2\,dx < \infty$. -/
theorem integrable_abs_rpow_mul_sq_of_bounded {f : ℝ → ℝ} {M ε : ℝ} (hε : 0 < ε)
    (hf_int : Integrable f volume) (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ M)
    (hm_int : Integrable (fun x : ℝ ↦ |x| ^ (1 + ε) * f x) volume) :
    Integrable (fun x : ℝ ↦ |x| ^ (1 + ε) * f x ^ 2) volume := by
  have hmeas_pow : Measurable fun x : ℝ ↦ |x| ^ (1 + ε) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).measurable
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ (1 + ε) * f x ^ 2) volume :=
    hmeas_pow.aestronglyMeasurable.mul (hf_int.aestronglyMeasurable.pow 2)
  refine (hm_int.const_mul M).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  have hw_nn : 0 ≤ |x| ^ (1 + ε) := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg hw_nn (sq_nonneg _))]
  calc
    |x| ^ (1 + ε) * f x ^ 2 = |x| ^ (1 + ε) * (f x * f x) := by ring
    _ ≤ |x| ^ (1 + ε) * (M * f x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hf_le x) (hf_nn x)) hw_nn
    _ = M * (|x| ^ (1 + ε) * f x) := by ring

/-- COS-admissibility of a bounded nonnegative integrable density with finite
$(1 + \varepsilon)$-moment ($\varepsilon > 0$). -/
theorem isCosAdmissible1D_of_bounded_moment {f : ℝ → ℝ} {M ε : ℝ} (hε : 0 < ε)
    (hf_int : Integrable f volume) (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ M)
    (hm_int : Integrable (fun x : ℝ ↦ |x| ^ (1 + ε) * f x) volume) :
    IsCosAdmissible1D f :=
  isCosAdmissible1D_of_moment_bound (by linarith : 1 < 1 + ε) hf_int
    (memLp_two_of_bounded_integrable hf_int hf_nn hf_le)
    (integrable_abs_rpow_mul_sq_of_bounded hε hf_int hf_nn hf_le hm_int)

/-- Explicit COS tail energy decay rate for a bounded nonnegative integrable density with finite
$(1 + \varepsilon)$-moment:
$B(L) \le 4\zeta(1 + \varepsilon) M \left(\int_{\mathbb{R}} |x|^{1 + \varepsilon} f(x)\,dx\right)
L^{-(1 + \varepsilon)}$ for all $L > 0$. -/
theorem cosTailEnergy1D_le_of_bounded_moment {f : ℝ → ℝ} {M ε L : ℝ} (hε : 0 < ε)
    (hL : 0 < L) (hf_int : Integrable f volume) (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ M)
    (hm_int : Integrable (fun x : ℝ ↦ |x| ^ (1 + ε) * f x) volume) :
    cosTailEnergy1D f L ≤
      4 * (riemannZeta ((1 + ε : ℝ) : ℂ)).re * M *
        (∫ x : ℝ, |x| ^ (1 + ε) * f x) * L ^ (-(1 + ε)) := by
  have hp : 1 < 1 + ε := by linarith
  have hM_nn : 0 ≤ M := (hf_nn 0).trans (hf_le 0)
  have hf_L2 := memLp_two_of_bounded_integrable hf_int hf_nn hf_le
  have hm_sq := integrable_abs_rpow_mul_sq_of_bounded hε hf_int hf_nn hf_le hm_int
  have htail := cosTailEnergy1D_le_tailRate hp hL hf_int hf_L2 hm_sq
  have hpt_le : ∀ x : ℝ, |x| ^ (1 + ε) * f x ^ 2 ≤ M * (|x| ^ (1 + ε) * f x) := by
    intro x
    have hw_nn : 0 ≤ |x| ^ (1 + ε) := by positivity
    calc
      |x| ^ (1 + ε) * f x ^ 2 = |x| ^ (1 + ε) * (f x * f x) := by ring
      _ ≤ |x| ^ (1 + ε) * (M * f x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hf_le x) (hf_nn x)) hw_nn
      _ = M * (|x| ^ (1 + ε) * f x) := by ring
  have htail_le_M :
      ∫ x in (Icc (-L) L)ᶜ, |x| ^ (1 + ε) * f x ^ 2 ≤
        M * ∫ x in (Icc (-L) L)ᶜ, |x| ^ (1 + ε) * f x := by
    rw [← integral_const_mul]
    exact setIntegral_mono hm_sq.integrableOn (hm_int.integrableOn.const_mul M) hpt_le
  have hset_le_full :
      ∫ x in (Icc (-L) L)ᶜ, |x| ^ (1 + ε) * f x ≤ ∫ x : ℝ, |x| ^ (1 + ε) * f x :=
    setIntegral_le_integral hm_int
      (Filter.Eventually.of_forall fun x ↦ mul_nonneg (by positivity) (hf_nn x))
  have hzeta_nn := re_riemannZeta_nonneg hp
  have hcoeff_nn : 0 ≤ 4 * (riemannZeta ((1 + ε : ℝ) : ℂ)).re * L ^ (-(1 + ε)) :=
    mul_nonneg (mul_nonneg (by norm_num) hzeta_nn) (by positivity)
  calc
    cosTailEnergy1D f L
      ≤ 4 * (riemannZeta ((1 + ε : ℝ) : ℂ)).re * L ^ (-(1 + ε)) *
          ∫ x in (Icc (-L) L)ᶜ, |x| ^ (1 + ε) * f x ^ 2 := htail
    _ ≤ 4 * (riemannZeta ((1 + ε : ℝ) : ℂ)).re * L ^ (-(1 + ε)) *
          (M * ∫ x in (Icc (-L) L)ᶜ, |x| ^ (1 + ε) * f x) :=
        mul_le_mul_of_nonneg_left htail_le_M hcoeff_nn
    _ ≤ 4 * (riemannZeta ((1 + ε : ℝ) : ℂ)).re * L ^ (-(1 + ε)) *
          (M * ∫ x : ℝ, |x| ^ (1 + ε) * f x) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hset_le_full hM_nn) hcoeff_nn
    _ = 4 * (riemannZeta ((1 + ε : ℝ) : ℂ)).re * M *
          (∫ x : ℝ, |x| ^ (1 + ε) * f x) * L ^ (-(1 + ε)) := by ring

end BoundedDensityCorollary

end Papers.arxiv_2512_02745
