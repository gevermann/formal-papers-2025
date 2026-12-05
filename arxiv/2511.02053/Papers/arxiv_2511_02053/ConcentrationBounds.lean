module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Charles Kulick, Sui Tang,
   "Data-driven Learning of Interaction Laws in Multispecies Particle Systems with Gaussian
   Processes: Convergence Theory and Applications", arXiv:2511.02053 (v1),
   https://arxiv.org/abs/2511.02053. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.HansonWright.Decoupling
public import PaperLib.Probability.Moments.OrliczPsiNorm
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Hilbert-Space Bernstein and Sub-Gaussian Hanson–Wright Concentration Inequalities

This module formalizes Appendix C Lemma C.2 (`\label{coninequality2}`, lines 1869–1872) and
Theorem C.3 (`\label{HAnson}`, lines 1876–1881) of Jinchao Feng, Charles Kulick, and Sui Tang,
*Data-driven Learning of Interaction Laws in Multispecies Particle Systems with Gaussian Processes:
Convergence Theory and Applications* (`arXiv:2511.02053v1`).

## Main declarations

* `Papers.arxiv_2511_02053.hilbert_bernstein_bound`,
  `Papers.arxiv_2511_02053.hilbert_bernstein_confidence`:
  Lemma C.2, Hilbert-space Bernstein tail and confidence bounds for
  empirical averages of independent bounded random vectors.
* `Papers.arxiv_2511_02053.hansonWrightConst`,
  `Papers.arxiv_2511_02053.hansonWrightConst_pos`,
  `Papers.arxiv_2511_02053.subgaussian_hansonWright_bound`,
  `Papers.arxiv_2511_02053.orliczHansonWrightConst`,
  `Papers.arxiv_2511_02053.orliczHansonWrightConst_pos`,
  `Papers.arxiv_2511_02053.orliczPsi2_hansonWright_bound`,
  `Papers.arxiv_2511_02053.gaussian_hansonWright_bound`,
  `Papers.arxiv_2511_02053.gaussian_hansonWright_confidence`:
  Theorem C.3, sub-Gaussian Hanson–Wright quadratic-form concentration
  inequality in both sub-Gaussian MGF form (`HasSubgaussianMGF`) and $\psi_2$-Orlicz norm form
  (`psiOrliczNorm 2`), together with the sharpened Gaussian tail and confidence specializations.

## Source correspondence

* Appendix C, Lemma C.2:
  `hilbert_bernstein_bound`, `hilbert_bernstein_confidence`.
* Appendix C, Theorem C.3:
  `hansonWrightConst`, `hansonWrightConst_pos`, `subgaussian_hansonWright_bound`,
  `orliczHansonWrightConst`, `orliczHansonWrightConst_pos`, `orliczPsi2_hansonWright_bound`,
  `gaussian_hansonWright_bound`, `gaussian_hansonWright_confidence`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2511_02053

/-! ### Appendix C: Hilbert-Space Bernstein and Sub-Gaussian Hanson–Wright Bounds -/

section AppendixCConcentration

private lemma probReal_compl_ge_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : NullMeasurableSet s P) {δ : ℝ}
    (hle : P.real s ≤ δ) : 1 - δ ≤ P.real sᶜ := by
  have hadd : P s + P sᶜ = 1 := by rw [measure_add_measure_compl₀ hs, measure_univ]
  have hreal : P.real s + P.real sᶜ = 1 := by
    simp only [Measure.real, ← ENNReal.toReal_add (measure_ne_top P s) (measure_ne_top P sᶜ),
      hadd, ENNReal.toReal_one]
  linarith

private lemma cosh_add_le_cosh_mul_exp (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    Real.cosh (a + b) ≤ Real.cosh a * Real.exp b := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add, neg_add, Real.exp_add]
  have hb1 : 1 ≤ Real.exp b := Real.one_le_exp hb
  have hb2 : Real.exp (-b) ≤ 1 := by rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ hb1
  linarith [mul_nonneg (Real.exp_pos (-a)).le (show 0 ≤ Real.exp b - Real.exp (-b) by linarith)]

private lemma sinh_le_self_mul_cosh {u : ℝ} (hu : 0 ≤ u) :
    Real.sinh u ≤ u * Real.cosh u := by
  have h_anti : AntitoneOn (fun t ↦ Real.sinh t - t * Real.cosh t) (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (Real.continuous_sinh.sub (continuous_id.mul Real.continuous_cosh)).continuousOn
      (fun t _ ↦ by
        convert ((Real.hasDerivAt_sinh t).sub
          ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t))).hasDerivWithinAt using 1)
      (fun t ht ↦ by
        have ht₀ : 0 ≤ t := interior_subset ht
        linarith [mul_nonneg ht₀ (Real.sinh_nonneg_iff.2 ht₀)])
  have hle := h_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  simpa only [Real.sinh_zero, zero_mul, sub_zero, sub_nonpos] using hle

private lemma nonpos_one_of_hasDerivAt_two {h h' h'' : ℝ → ℝ}
    (hh0 : h 0 = 0) (hh'0 : h' 0 = 0)
    (hh : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' t) t)
    (hh' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h' (h'' t) t)
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, h'' t ≤ 0) : h 1 ≤ 0 := by
  have hh'_anti : AntitoneOn h' (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hh' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hh' t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hle t (interior_subset ht))
  have hh_anti : AntitoneOn h (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hh t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hh t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦
        (hh'_anti ⟨le_rfl, zero_le_one⟩ (interior_subset ht) (interior_subset ht).1).trans_eq hh'0)
  exact (hh_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one).trans_eq hh0

private noncomputable def gradCosh {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (l : ℝ) (x : E) : E →L[ℝ] ℝ := by
  classical exact if x = 0 then 0 else (l * Real.sinh (l * ‖x‖) / ‖x‖) • innerSL ℝ x

private lemma gradCosh_apply_of_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l : ℝ} {x : E} (hx : x ≠ 0) (y : E) :
    gradCosh l x y = l * Real.sinh (l * ‖x‖) / ‖x‖ * inner ℝ x y := by
  classical simp only [gradCosh, hx, ↓reduceIte, smul_apply, smul_eq_mul]; rfl

private lemma gradCosh_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (l : ℝ) : gradCosh l (0 : E) = 0 := by classical simp [gradCosh]

private lemma cosh_norm_add_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l : ℝ} (hl : 0 ≤ l) (x y : E) :
    Real.cosh (l * ‖x + y‖) ≤ Real.cosh (l * ‖x‖) + gradCosh l x y +
      Real.cosh (l * ‖x‖) * (Real.exp (l * ‖y‖) - 1 - l * ‖y‖) := by
  by_cases hly : l * ‖y‖ = 0
  · rcases mul_eq_zero.1 hly with rfl | hy0
    · by_cases hx : x = 0
      · subst hx; simp [gradCosh_zero]
      · simp [gradCosh_apply_of_ne hx]
    · simp [norm_eq_zero.1 hy0]
  · have hl_pos : 0 < l := lt_of_le_of_ne hl (fun h ↦ hly (by simp [← h]))
    have hy_ne : y ≠ 0 := fun h ↦ hly (by simp [h])
    let c : ℝ := l * ‖y‖
    have hc_pos : 0 < c := mul_pos hl_pos (norm_pos_iff.2 hy_ne)
    let g : ℝ → ℝ := fun t ↦ Real.cosh (l * ‖x + t • y‖)
    let g' : ℝ → ℝ := fun t ↦ gradCosh l (x + t • y) y
    let ψ : ℝ → ℝ := fun t ↦ Real.cosh (l * ‖x‖) * (Real.exp (t * c) - 1 - t * c)
    let ψ' : ℝ → ℝ := fun t ↦ Real.cosh (l * ‖x‖) * c * (Real.exp (t * c) - 1)
    let ψ'' : ℝ → ℝ := fun t ↦ Real.cosh (l * ‖x‖) * c ^ 2 * Real.exp (t * c)
    have hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := fun t _ ↦ by
      have hd := (((hasDerivAt_id' t).mul_const c).exp.sub_const 1).sub
        ((hasDerivAt_id' t).mul_const c)
      convert hd.const_mul (Real.cosh (l * ‖x‖)) using 1; dsimp [ψ']; ring
    have hψ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ' (ψ'' t) t := fun t _ ↦ by
      convert (((hasDerivAt_id' t).mul_const c).exp.sub_const 1).const_mul
        (Real.cosh (l * ‖x‖) * c) using 1
      dsimp [ψ'']; ring
    have h_step (g'' : ℝ → ℝ) (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
        (hg' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t)
        (hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, g'' t ≤ ψ'' t) :
        Real.cosh (l * ‖x + y‖) ≤ Real.cosh (l * ‖x‖) + gradCosh l x y +
          Real.cosh (l * ‖x‖) * (Real.exp (l * ‖y‖) - 1 - l * ‖y‖) := by
      have h1 := nonpos_one_of_hasDerivAt_two (h := fun t ↦ (g t - g 0 - t * g' 0) - ψ t)
        (h' := fun t ↦ (g' t - g' 0) - ψ' t) (h'' := fun t ↦ g'' t - ψ'' t)
        (by simp [ψ]) (by simp [ψ'])
        (fun t ht ↦ by
          convert (((hg t ht).sub_const (g 0)).sub
            ((hasDerivAt_id' t).mul_const (g' 0))).sub (hψ t ht) using 1
          ring)
        (fun t ht ↦ ((hg' t ht).sub_const (g' 0)).sub (hψ' t ht))
        (fun t ht ↦ sub_nonpos.2 (hle t ht))
      have hg1 : g 1 = Real.cosh (l * ‖x + y‖) := by simp [g]
      have hg0 : g 0 = Real.cosh (l * ‖x‖) := by simp [g]
      have hg'0 : g' 0 = gradCosh l x y := by simp [g']
      have hψ1 : ψ 1 = Real.cosh (l * ‖x‖) * (Real.exp (l * ‖y‖) - 1 - l * ‖y‖) := by simp [ψ, c]
      linarith
    have h_exp_bound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        Real.cosh (l * ‖x + t • y‖) ≤ Real.cosh (l * ‖x‖) * Real.exp (t * c) := by
      have htri : ‖x + t • y‖ ≤ ‖x‖ + t * ‖y‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg ht.1])
      have hle : l * ‖x + t • y‖ ≤ l * ‖x‖ + t * c :=
        (mul_le_mul_of_nonneg_left htri hl).trans_eq (by dsimp [c]; ring)
      exact (Real.cosh_le_cosh.2 (by
        rw [abs_of_nonneg (mul_nonneg hl (norm_nonneg _)),
          abs_of_nonneg (add_nonneg (mul_nonneg hl (norm_nonneg _)) (mul_nonneg ht.1 hc_pos.le))]
        exact hle)).trans (cosh_add_le_cosh_mul_exp (l * ‖x‖) (mul_nonneg ht.1 hc_pos.le))
    by_cases hcoll : ∃ t₀ : ℝ, x + t₀ • y = 0
    · obtain ⟨t₀, ht₀⟩ := hcoll
      have hshift (t : ℝ) : x + t • y = (t - t₀) • y := by
        rw [eq_neg_of_add_eq_zero_left ht₀]; module
      have hg_eq : g = fun t ↦ Real.cosh ((t - t₀) * c) := by
        ext t; simp only [g, hshift, norm_smul, Real.norm_eq_abs, c]
        rw [show l * (|t - t₀| * ‖y‖) = |((t - t₀) * (l * ‖y‖))| by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hl (norm_nonneg y))]; ring]
        exact Real.cosh_abs _
      have hg'_eq : g' = fun t ↦ c * Real.sinh ((t - t₀) * c) := by
        ext t; dsimp [g']; rw [hshift]
        by_cases htt : t = t₀
        · subst htt; simp [gradCosh_zero]
        · have hsub_ne : t - t₀ ≠ 0 := sub_ne_zero.2 htt
          rw [gradCosh_apply_of_ne (smul_ne_zero hsub_ne hy_ne), inner_smul_left,
            real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs]
          have hsinh_abs : Real.sinh (l * (|t - t₀| * ‖y‖)) * ((t - t₀) / |t - t₀|) =
              Real.sinh ((t - t₀) * c) := by
            rcases lt_or_gt_of_ne hsub_ne with hneg | hpos
            · rw [abs_of_neg hneg, div_neg_self hsub_ne, mul_neg_one,
                show l * (-(t - t₀) * ‖y‖) = -((t - t₀) * c) by dsimp [c]; ring,
                Real.sinh_neg, neg_neg]
            · rw [abs_of_pos hpos, div_self hsub_ne, mul_one]; congr 1; dsimp [c]; ring
          have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy_ne
          have habs : |t - t₀| ≠ 0 := abs_ne_zero.2 hsub_ne
          calc l * Real.sinh (l * (|t - t₀| * ‖y‖)) / (|t - t₀| * ‖y‖) * ((t - t₀) * ‖y‖ ^ 2)
              = (l * ‖y‖) * (Real.sinh (l * (|t - t₀| * ‖y‖)) * ((t - t₀) / |t - t₀|)) := by
                field_simp
            _ = c * Real.sinh ((t - t₀) * c) := by rw [hsinh_abs]
      refine h_step (fun t ↦ c ^ 2 * Real.cosh ((t - t₀) * c))
        (fun t _ ↦ by
          rw [hg_eq]
          convert (((hasDerivAt_id' t).sub_const t₀).mul_const c).cosh using 1
          rw [hg'_eq]; ring)
        (fun t _ ↦ by
          rw [hg'_eq]
          convert ((((hasDerivAt_id' t).sub_const t₀).mul_const c).sinh).const_mul c using 1
          ring)
        (fun t ht ↦ by
          dsimp [ψ'']; rw [(congr_fun hg_eq t).symm]
          exact (mul_le_mul_of_nonneg_left (h_exp_bound t ht) (sq_nonneg c)).trans_eq (by ring))
    · push Not at hcoll
      let q : ℝ → ℝ := fun t ↦ ‖x‖ ^ 2 + 2 * t * inner ℝ x y + t ^ 2 * ‖y‖ ^ 2
      let r : ℝ → ℝ := fun t ↦ ‖x + t • y‖
      let a : ℝ → ℝ := fun t ↦ inner ℝ x y + t * ‖y‖ ^ 2
      have hq_eq (t : ℝ) : q t = r t ^ 2 := by
        dsimp [q, r]
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hr_pos (t : ℝ) : 0 < r t := norm_pos_iff.2 (hcoll t)
      have hr_eq (t : ℝ) : r t = Real.sqrt (q t) := by rw [hq_eq, Real.sqrt_sq (hr_pos t).le]
      have ha_eq (t : ℝ) : a t = inner ℝ (x + t • y) y := by
        dsimp [a]; rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq]
      have hq_deriv (t : ℝ) : HasDerivAt q (2 * a t) t := by
        convert (((hasDerivAt_id' t).const_mul (2 * inner ℝ x y)).const_add (‖x‖ ^ 2)).add
          ((hasDerivAt_pow 2 t).mul_const (‖y‖ ^ 2)) using 1
        · ext s; dsimp [q]; ring
        · dsimp [a]; ring
      have hr_deriv (t : ℝ) : HasDerivAt r (a t / r t) t := by
        have hd' : HasDerivAt r (2 * a t / (2 * Real.sqrt (q t))) t := by
          convert (hq_deriv t).sqrt (by rw [hq_eq]; exact pow_ne_zero 2 (hr_pos t).ne') using 1
          ext s; exact hr_eq s
        rw [← hr_eq] at hd'; convert hd' using 1; field_simp [(hr_pos t).ne']
      have ha_deriv (t : ℝ) : HasDerivAt a (‖y‖ ^ 2) t := by
        convert ((hasDerivAt_id' t).mul_const (‖y‖ ^ 2)).const_add (inner ℝ x y) using 1
        ring
      have hg'_eq (t : ℝ) : g' t = l * Real.sinh (l * r t) * (a t / r t) := by
        dsimp [g']; rw [gradCosh_apply_of_ne (hcoll t), ← ha_eq]; dsimp [r]; ring
      let g'' : ℝ → ℝ := fun t ↦
        l ^ 2 * Real.cosh (l * r t) * (a t / r t) ^ 2 +
          l * Real.sinh (l * r t) * ((‖y‖ ^ 2 * r t - a t * (a t / r t)) / r t ^ 2)
      refine h_step g''
        (fun t _ ↦ by
          rw [hg'_eq]; convert ((hr_deriv t).const_mul l).cosh using 1; ring)
        (fun t _ ↦ by
          rw [show g' = fun s ↦ l * Real.sinh (l * r s) * (a s / r s) from funext hg'_eq]
          convert ((((hr_deriv t).const_mul l).sinh).const_mul l).mul
            ((ha_deriv t).div (hr_deriv t) (hr_pos t).ne') using 1
          dsimp [g'']; ring)
        (fun t ht ↦ ?_)
      have hr_ne : r t ≠ 0 := (hr_pos t).ne'
      have hcs : (a t / r t) ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [div_pow, div_le_iff₀ (sq_pos_of_pos (hr_pos t))]
        have habs : |a t| ≤ r t * ‖y‖ := by
          rw [ha_eq]; exact abs_real_inner_le_norm (x + t • y) y
        have hsq := pow_le_pow_left₀ (abs_nonneg (a t)) habs 2
        rw [sq_abs] at hsq; nlinarith
      have hsinh : l * Real.sinh (l * r t) / r t ≤ l ^ 2 * Real.cosh (l * r t) := by
        rw [div_le_iff₀ (hr_pos t)]
        have h1 := sinh_le_self_mul_cosh (mul_nonneg hl_pos.le (hr_pos t).le)
        nlinarith [mul_le_mul_of_nonneg_left h1 hl_pos.le]
      have hquot : (‖y‖ ^ 2 * r t - a t * (a t / r t)) / r t ^ 2 =
          (‖y‖ ^ 2 - (a t / r t) ^ 2) / r t := by field_simp [hr_ne]
      have hg''_le : g'' t ≤ (l * ‖y‖) ^ 2 * Real.cosh (l * r t) := by
        dsimp [g'']
        rw [hquot, show l * Real.sinh (l * r t) * ((‖y‖ ^ 2 - (a t / r t) ^ 2) / r t) =
            (l * Real.sinh (l * r t) / r t) * (‖y‖ ^ 2 - (a t / r t) ^ 2) by ring]
        have hmul := mul_le_mul_of_nonneg_right hsinh (sub_nonneg.2 hcs)
        linarith [show l ^ 2 * Real.cosh (l * r t) * (a t / r t) ^ 2 +
            l ^ 2 * Real.cosh (l * r t) * (‖y‖ ^ 2 - (a t / r t) ^ 2) =
            (l * ‖y‖) ^ 2 * Real.cosh (l * r t) by ring]
      calc g'' t ≤ c ^ 2 * Real.cosh (l * r t) := hg''_le
        _ ≤ c ^ 2 * (Real.cosh (l * ‖x‖) * Real.exp (t * c)) :=
            mul_le_mul_of_nonneg_left (h_exp_bound t ht) (sq_nonneg c)
        _ = ψ'' t := by dsimp [ψ'']; ring

private lemma integrable_cosh_mul_norm_of_norm_le_const {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] {X : Ω → E}
    (hX : AEStronglyMeasurable X P) {M : ℝ} (hM : ∀ᵐ ω ∂P, ‖X ω‖ ≤ M) (l : ℝ) :
    Integrable (fun ω ↦ Real.cosh (l * ‖X ω‖)) P := by
  have h_cont : Continuous (fun x : E ↦ Real.cosh (l * ‖x‖)) :=
    Real.continuous_cosh.comp (continuous_const.mul continuous_norm)
  refine (integrable_const (Real.cosh (|l| * max M 0))).mono'
    (h_cont.comp_aestronglyMeasurable hX) ?_
  filter_upwards [hM] with ω hω
  have hnn : 0 ≤ |l| * max M 0 := mul_nonneg (abs_nonneg l) (le_max_right M 0)
  rw [Real.norm_of_nonneg (Real.cosh_pos _).le, Real.cosh_le_cosh,
    abs_of_nonneg hnn, abs_mul, abs_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hω.trans (le_max_left M 0)) (abs_nonneg l)

private lemma ae_norm_finset_sum_le {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {X : ι → Ω → E} {s : Finset ι} {μ : ℝ}
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ μ) :
    ∀ᵐ ω ∂P, ‖∑ i ∈ s, X i ω‖ ≤ (#s : ℝ) * μ := by
  have hae : ∀ᵐ ω ∂P, ∀ i ∈ s, ‖X i ω‖ ≤ μ :=
    (ae_ball_iff (Finset.countable_toSet s)).2 h_bound
  filter_upwards [hae] with ω hω
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hω).trans_eq (by simp))

private lemma integral_cosh_norm_add_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Y : Ω → E} (hY : AEMeasurable Y P) (hY_mean : ∫ ω, Y ω ∂P = 0) {μ σ : ℝ}
    (hY_bound : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ μ) (hY_sq : ∫ ω, ‖Y ω‖ ^ 2 ∂P ≤ σ ^ 2)
    {l : ℝ} (hl₀ : 0 ≤ l) (hl₁ : l * μ < 3) (x : E) :
    ∫ ω, Real.cosh (l * ‖x + Y ω‖) ∂P ≤
      Real.cosh (l * ‖x‖) * Real.exp (l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3))) := by
  obtain ⟨ω₀, hω₀⟩ := hY_bound.exists
  have hμ₀ : 0 ≤ μ := (norm_nonneg _).trans hω₀
  have h_denom_pos : 0 < 2 * (1 - l * μ / 3) := by linarith
  have hY_int : Integrable Y P := Integrable.of_bound hY.aestronglyMeasurable μ hY_bound
  have hY_sq_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P :=
    Integrable.of_bound (hY.norm.pow_const 2).aestronglyMeasurable (μ ^ 2)
      (hY_bound.mono fun _ hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
  set k : ℝ := Real.cosh (l * ‖x‖) * l ^ 2 / (2 * (1 - l * μ / 3))
  have hk_nn : 0 ≤ k := mul_nonneg (mul_nonneg (Real.cosh_pos _).le (sq_nonneg l))
    (inv_nonneg.2 h_denom_pos.le)
  have h_ae : ∀ᵐ ω ∂P, Real.cosh (l * ‖x + Y ω‖) ≤
      Real.cosh (l * ‖x‖) + gradCosh l x (Y ω) + k * ‖Y ω‖ ^ 2 := by
    filter_upwards [hY_bound] with ω hω
    have hq := Real.exp_le_one_add_add_sq_div_of_le
      (mul_le_mul_of_nonneg_left hω hl₀) (mul_nonneg hl₀ hμ₀) hl₁
    have hquad : Real.cosh (l * ‖x‖) * (Real.exp (l * ‖Y ω‖) - 1 - l * ‖Y ω‖) ≤
        k * ‖Y ω‖ ^ 2 := by
      calc Real.cosh (l * ‖x‖) * (Real.exp (l * ‖Y ω‖) - 1 - l * ‖Y ω‖)
          ≤ Real.cosh (l * ‖x‖) * ((l * ‖Y ω‖) ^ 2 / (2 * (1 - l * μ / 3))) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.cosh_pos _).le
        _ = k * ‖Y ω‖ ^ 2 := by dsimp [k]; ring
    linarith [cosh_norm_add_le hl₀ x (Y ω)]
  have h_int_lhs : Integrable (fun ω ↦ Real.cosh (l * ‖x + Y ω‖)) P :=
    integrable_cosh_mul_norm_of_norm_le_const
      (aestronglyMeasurable_const.add hY.aestronglyMeasurable)
      (hY_bound.mono fun _ hω ↦ (norm_add_le x _).trans (add_le_add_right hω ‖x‖)) l
  have h_int_lin : Integrable (fun ω ↦ gradCosh l x (Y ω)) P :=
    (gradCosh l x).integrable_comp hY_int
  have h_int_1 : Integrable (fun ω ↦ Real.cosh (l * ‖x‖) + gradCosh l x (Y ω)) P :=
    (integrable_const _).add h_int_lin
  have h_int_rhs :
      Integrable (fun ω ↦ Real.cosh (l * ‖x‖) + gradCosh l x (Y ω) + k * ‖Y ω‖ ^ 2) P :=
    h_int_1.add (hY_sq_int.const_mul k)
  have h_lin_zero : ∫ ω, gradCosh l x (Y ω) ∂P = 0 := by
    rw [(gradCosh l x).integral_comp_comm hY_int, hY_mean, map_zero]
  calc ∫ ω, Real.cosh (l * ‖x + Y ω‖) ∂P
      ≤ ∫ ω, (Real.cosh (l * ‖x‖) + gradCosh l x (Y ω) + k * ‖Y ω‖ ^ 2) ∂P :=
        integral_mono_ae h_int_lhs h_int_rhs h_ae
    _ = Real.cosh (l * ‖x‖) + 0 + k * ∫ ω, ‖Y ω‖ ^ 2 ∂P := by
        rw [integral_add h_int_1 (hY_sq_int.const_mul k),
          integral_add (integrable_const _) h_int_lin, integral_const, smul_eq_mul,
          probReal_univ, one_mul, h_lin_zero, integral_const_mul]
    _ ≤ Real.cosh (l * ‖x‖) * (1 + l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3))) := by
        have hmul := mul_le_mul_of_nonneg_left hY_sq hk_nn
        linarith [show k * σ ^ 2 =
          Real.cosh (l * ‖x‖) * (l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3))) by dsimp [k]; ring]
    _ ≤ Real.cosh (l * ‖x‖) * Real.exp (l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3))) :=
        mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3)))])
          (Real.cosh_pos _).le

private lemma iIndepFun_integral_cosh_norm_sum_le
    {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ι → Ω → E} (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P)
    {s : Finset ι} {μ σ : ℝ}
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ μ)
    (h_sq : ∀ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    {l : ℝ} (hl₀ : 0 ≤ l) (hl₁ : l * μ < 3) :
    ∫ ω, Real.cosh (l * ‖∑ i ∈ s, X i ω‖) ∂P ≤
      Real.exp ((#s : ℝ) * l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    let V : Ω → E := ∑ i ∈ t, X i
    have hV_eq (ω : Ω) : V ω = ∑ i ∈ t, X i ω := Finset.sum_apply ω t X
    have hV_meas : AEMeasurable V P := t.aemeasurable_sum fun i _ ↦ h_meas i
    have hV_bound : ∀ᵐ ω ∂P, ‖V ω‖ ≤ (#t : ℝ) * μ := by
      simpa [hV_eq] using ae_norm_finset_sum_le fun i hi ↦ h_bound i (mem_insert_of_mem hi)
    have hUV : IndepFun (X a) V P :=
      (h_indep.indepFun_finsetSum_of_notMem₀ h_meas ha).symm
    have h_sum_bound : ∀ᵐ ω ∂P, ‖X a ω + V ω‖ ≤ μ + (#t : ℝ) * μ := by
      filter_upwards [h_bound a (mem_insert_self a t), hV_bound] with ω h1 h2
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    let g : E × E → ℝ := fun p ↦ Real.cosh (l * ‖p.2 + p.1‖)
    have hg_cont : Continuous g :=
      Real.continuous_cosh.comp (continuous_const.mul (continuous_snd.add continuous_fst).norm)
    have h_sum_int : Integrable (fun ω ↦ Real.cosh (l * ‖X a ω + V ω‖)) P :=
      integrable_cosh_mul_norm_of_norm_le_const
        ((h_meas a).aestronglyMeasurable.add hV_meas.aestronglyMeasurable) h_sum_bound l
    have h_prod_int : Integrable g ((P.map (X a)).prod (P.map V)) := by
      have h_comp : Integrable (fun ω ↦ g (X a ω, V ω)) P := by
        simpa [g, add_comm] using h_sum_int
      rwa [← hUV.map_prod_eq_prod_map_map (h_meas a) hV_meas,
        integrable_map_measure hg_cont.aestronglyMeasurable ((h_meas a).prodMk hV_meas)]
    have h_inner_eq (v : E) :
        ∫ u, Real.cosh (l * ‖v + u‖) ∂(P.map (X a)) = ∫ ω, Real.cosh (l * ‖v + X a ω‖) ∂P :=
      integral_map (h_meas a)
        (Real.continuous_cosh.comp
          (continuous_const.mul (continuous_const.add continuous_id).norm)).aestronglyMeasurable
    have h_right := h_prod_int.integral_prod_right
    have h_fub : ∫ ω, Real.cosh (l * ‖X a ω + V ω‖) ∂P =
        ∫ ω₂, (∫ ω₁, Real.cosh (l * ‖V ω₂ + X a ω₁‖) ∂P) ∂P := by
      calc ∫ ω, Real.cosh (l * ‖X a ω + V ω‖) ∂P
          = ∫ p, g p ∂(P.map (fun ω ↦ (X a ω, V ω))) := by
            have := (integral_map ((h_meas a).prodMk hV_meas) hg_cont.aestronglyMeasurable).symm
            simpa [g, add_comm] using this
        _ = ∫ p, g p ∂((P.map (X a)).prod (P.map V)) := by
            rw [hUV.map_prod_eq_prod_map_map (h_meas a) hV_meas]
        _ = ∫ v, (∫ u, Real.cosh (l * ‖v + u‖) ∂(P.map (X a))) ∂(P.map V) :=
            integral_prod_symm g h_prod_int
        _ = ∫ ω₂, (∫ u, Real.cosh (l * ‖V ω₂ + u‖) ∂(P.map (X a))) ∂P :=
            integral_map hV_meas h_right.aestronglyMeasurable
        _ = ∫ ω₂, (∫ ω₁, Real.cosh (l * ‖V ω₂ + X a ω₁‖) ∂P) ∂P := by
            simp_rw [h_inner_eq]
    have h_left_P : Integrable (fun ω₂ ↦ ∫ ω₁, Real.cosh (l * ‖V ω₂ + X a ω₁‖) ∂P) P :=
      ((integrable_map_measure h_right.aestronglyMeasurable hV_meas).mp h_right).congr
        (Eventually.of_forall fun ω₂ ↦ h_inner_eq (V ω₂))
    have hV_cosh_int : Integrable (fun ω ↦ Real.cosh (l * ‖V ω‖)) P :=
      integrable_cosh_mul_norm_of_norm_le_const hV_meas.aestronglyMeasurable hV_bound l
    have ih_t : ∫ ω₂, Real.cosh (l * ‖V ω₂‖) ∂P ≤
        Real.exp ((#t : ℝ) * l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3))) := by
      simpa [hV_eq] using ih (fun i hi ↦ h_mean i (mem_insert_of_mem hi))
        (fun i hi ↦ h_bound i (mem_insert_of_mem hi))
        (fun i hi ↦ h_sq i (mem_insert_of_mem hi))
    set c_step : ℝ := l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3))
    simp_rw [Finset.sum_insert ha, ← hV_eq, Finset.card_insert_of_notMem ha, Nat.cast_add,
      Nat.cast_one]
    calc ∫ ω, Real.cosh (l * ‖X a ω + V ω‖) ∂P
        = ∫ ω₂, (∫ ω₁, Real.cosh (l * ‖V ω₂ + X a ω₁‖) ∂P) ∂P := h_fub
      _ ≤ ∫ ω₂, Real.cosh (l * ‖V ω₂‖) * Real.exp c_step ∂P :=
          integral_mono h_left_P (hV_cosh_int.mul_const _) fun ω₂ ↦
            integral_cosh_norm_add_le (h_meas a) (h_mean a (mem_insert_self a t))
              (h_bound a (mem_insert_self a t)) (h_sq a (mem_insert_self a t)) hl₀ hl₁ (V ω₂)
      _ = (∫ ω₂, Real.cosh (l * ‖V ω₂‖) ∂P) * Real.exp c_step := integral_mul_const _ _
      _ ≤ Real.exp ((#t : ℝ) * l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3))) * Real.exp c_step :=
          mul_le_mul_of_nonneg_right ih_t (Real.exp_pos _).le
      _ = Real.exp (((#t : ℝ) + 1) * l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3))) := by
          rw [← Real.exp_add]; congr 1; dsimp [c_step]; ring

private theorem iIndepFun_measureReal_norm_sum_ge_le_bernstein
    {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X : ι → Ω → E} (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P)
    {s : Finset ι} {μ σ t : ℝ}
    (h_mean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    (h_bound : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ μ)
    (h_sq : ∀ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (hV : 0 < (#s : ℝ) * σ ^ 2) (ht₀ : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      2 * Real.exp (-(t ^ 2) / (2 * ((#s : ℝ) * σ ^ 2 + μ * t / 3))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨i₀, hi₀⟩ : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by rintro rfl; simp at hV)
  obtain ⟨ω₀, hω₀⟩ := (h_bound i₀ hi₀).exists
  have hμ₀ : 0 ≤ μ := (norm_nonneg _).trans hω₀
  set V : ℝ := (#s : ℝ) * σ ^ 2
  have hD_pos : 0 < V + μ * t / 3 := by positivity
  set l : ℝ := t / (V + μ * t / 3)
  have hl₀ : 0 ≤ l := div_nonneg ht₀ hD_pos.le
  have hl₁ : l * μ < 3 := by rw [div_mul_eq_mul_div, div_lt_iff₀ hD_pos]; nlinarith
  have hS_meas : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
    (s.aemeasurable_sum fun i _ ↦ h_meas i).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω ↦ Finset.sum_apply ω s X)
  have hS_bound := ae_norm_finset_sum_le h_bound
  have h_exp_int : Integrable (fun ω ↦ Real.exp (l * ‖∑ i ∈ s, X i ω‖)) P := by
    refine (integrable_const (Real.exp (l * ((#s : ℝ) * μ)))).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable
        hS_meas) ?_
    filter_upwards [hS_bound] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left hω hl₀
  have h_cosh_int : Integrable (fun ω ↦ Real.cosh (l * ‖∑ i ∈ s, X i ω‖)) P :=
    integrable_cosh_mul_norm_of_norm_le_const hS_meas hS_bound l
  have h_mgf : mgf (fun ω ↦ ‖∑ i ∈ s, X i ω‖) P l ≤
      2 * Real.exp (V * l ^ 2 / (2 * (1 - l * μ / 3))) := by
    have h_half : ∫ ω, Real.exp (l * ‖∑ i ∈ s, X i ω‖) ∂P ≤
        2 * ∫ ω, Real.cosh (l * ‖∑ i ∈ s, X i ω‖) ∂P := by
      rw [← integral_const_mul]
      refine integral_mono h_exp_int (h_cosh_int.const_mul 2) fun ω ↦ ?_
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(l * ‖∑ i ∈ s, X i ω‖))]
    have h_eq : (#s : ℝ) * l ^ 2 * σ ^ 2 / (2 * (1 - l * μ / 3)) =
        V * l ^ 2 / (2 * (1 - l * μ / 3)) := by dsimp [V]; ring
    exact h_half.trans
      (mul_le_mul_of_nonneg_left
        ((iIndepFun_integral_cosh_norm_sum_le h_indep h_meas h_mean h_bound h_sq hl₀ hl₁).trans_eq
          (by rw [h_eq])) zero_le_two)
  calc P.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖}
      ≤ Real.exp (-l * t) * mgf (fun ω ↦ ‖∑ i ∈ s, X i ω‖) P l :=
        measure_ge_le_exp_mul_mgf t hl₀ h_exp_int
    _ ≤ Real.exp (-l * t) * (2 * Real.exp (V * l ^ 2 / (2 * (1 - l * μ / 3)))) :=
        mul_le_mul_of_nonneg_left h_mgf (Real.exp_pos _).le
    _ = 2 * Real.exp (-(t ^ 2) / (2 * (V + μ * t / 3))) := by
        rw [← mul_assoc, mul_comm (Real.exp (-l * t)) 2, mul_assoc, ← Real.exp_add]
        congr 2
        have h1 : 1 - l * μ / 3 = V / (V + μ * t / 3) := by dsimp [l]; field_simp; ring
        rw [h1]; dsimp [l]; field_simp; ring

/-- **Lemma C.2 (`\label{coninequality2}`, failure probability)**: for mutually independent random
vectors $\xi_m$ in a separable real Hilbert space with $\|\xi_m\| \le S$ a.s. and
$\mathbb{E}\|\xi_m\|^2 \le \sigma^2$, the empirical mean deviates from its expectation by more than
$\frac{4 S \log(2/\delta)}{M} + \sqrt{\frac{2 \sigma^2 \log(2/\delta)}{M}}$ with probability at
most $\delta$. -/
theorem hilbert_bernstein_bound {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {M : ℕ} (hM : 0 < M) {ξ : Fin M → Ω → E}
    (h_indep : iIndepFun ξ P) (h_meas : ∀ m, AEMeasurable (ξ m) P)
    {S σ : ℝ} (h_bound : ∀ m, ∀ᵐ ω ∂P, ‖ξ m ω‖ ≤ S)
    (h_sq : ∀ m, ∫ ω, ‖ξ m ω‖ ^ 2 ∂P ≤ σ ^ 2)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    P.real {ω | 4 * S * Real.log (2 / δ) / M +
        Real.sqrt (2 * σ ^ 2 * Real.log (2 / δ) / M) <
      ‖(M : ℝ)⁻¹ • ∑ m : Fin M, (ξ m ω - ∫ ω', ξ m ω' ∂P)‖} ≤ δ := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  obtain ⟨ω₀, hω₀⟩ := (h_bound ⟨0, hM⟩).exists
  have hS : 0 ≤ S := (norm_nonneg _).trans hω₀
  have hL : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ₀).2 (by linarith))
  set L : ℝ := Real.log (2 / δ)
  set V : ℝ := (M : ℝ) * σ ^ 2
  by_cases hV0 : V = 0
  · have hσ0 : σ ^ 2 = 0 := (mul_eq_zero.1 hV0).resolve_left hM_pos.ne'
    have hae_m (m : Fin M) : ∀ᵐ ω ∂P, ξ m ω = 0 := by
      have hint_sq : Integrable (fun ω ↦ ‖ξ m ω‖ ^ 2) P :=
        Integrable.of_bound ((h_meas m).norm.pow_const 2).aestronglyMeasurable (S ^ 2)
          ((h_bound m).mono fun _ hω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
      have hint_zero : ∫ ω, ‖ξ m ω‖ ^ 2 ∂P = 0 :=
        le_antisymm ((h_sq m).trans_eq hσ0) (integral_nonneg fun _ ↦ sq_nonneg _)
      exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).1 hint_zero).mono
        fun _ hω ↦ norm_eq_zero.1 (sq_eq_zero_iff.1 hω)
    have hae_all : ∀ᵐ ω ∂P, ∀ m : Fin M, ξ m ω = 0 := ae_all_iff.2 hae_m
    have hmean_zero (m : Fin M) : ∫ ω', ξ m ω' ∂P = 0 := by
      rw [integral_congr_ae (hae_m m), integral_zero]
    have hnull : P {ω | 4 * S * L / M + Real.sqrt (2 * σ ^ 2 * L / M) <
        ‖(M : ℝ)⁻¹ • ∑ m : Fin M, (ξ m ω - ∫ ω', ξ m ω' ∂P)‖} = 0 := by
      rw [ae_iff] at hae_all
      refine measure_mono_null (fun ω hω ↦ ?_) hae_all
      by_cases h_all : ∀ m : Fin M, ξ m ω = 0
      · exfalso
        simp only [Set.mem_ofPred_eq, h_all, hmean_zero, sub_self, Finset.sum_const_zero,
          smul_zero, norm_zero, hσ0, mul_zero, zero_mul, zero_div, Real.sqrt_zero, add_zero] at hω
        linarith [show 0 ≤ 4 * S * L / M by positivity]
      · exact h_all
    rw [Measure.real, hnull, ENNReal.toReal_zero]; exact hδ₀.le
  · have hV : 0 < V := lt_of_le_of_ne (by positivity) (Ne.symm hV0)
    let X : Fin M → Ω → E := fun m ω ↦ ξ m ω - ∫ ω', ξ m ω' ∂P
    have hX_indep : iIndepFun X P :=
      h_indep.comp (fun m v ↦ v - ∫ ω', ξ m ω' ∂P) fun _ ↦ by fun_prop
    have hX_meas (m : Fin M) : AEMeasurable (X m) P := (h_meas m).sub aemeasurable_const
    have hξ_int (m : Fin M) : Integrable (ξ m) P :=
      Integrable.of_bound (h_meas m).aestronglyMeasurable S (h_bound m)
    have hX_mean (m : Fin M) : ∫ ω, X m ω ∂P = 0 := by
      simp only [X]; rw [integral_sub (hξ_int m) (integrable_const _), integral_const,
        probReal_univ, one_smul, sub_self]
    have hmean_norm (m : Fin M) : ‖∫ ω', ξ m ω' ∂P‖ ≤ S :=
      (norm_integral_le_integral_norm _).trans
        ((integral_mono_ae (hξ_int m).norm (integrable_const S) (h_bound m)).trans_eq (by simp))
    have hX_bound (m : Fin M) : ∀ᵐ ω ∂P, ‖X m ω‖ ≤ 2 * S :=
      (h_bound m).mono fun ω hω ↦ by linarith [norm_sub_le (ξ m ω) (∫ ω', ξ m ω' ∂P), hmean_norm m]
    have hX_sq (m : Fin M) : ∫ ω, ‖X m ω‖ ^ 2 ∂P ≤ σ ^ 2 := by
      have hint_sq : Integrable (fun ω ↦ ‖ξ m ω‖ ^ 2) P :=
        Integrable.of_bound ((h_meas m).norm.pow_const 2).aestronglyMeasurable (S ^ 2)
          ((h_bound m).mono fun _ hω ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
      have hint_in : Integrable (fun ω ↦ 2 * inner ℝ (ξ m ω) (∫ ω', ξ m ω' ∂P)) P :=
        (((innerSL ℝ (∫ ω', ξ m ω' ∂P)).integrable_comp (hξ_int m)).congr
          (.of_forall fun ω ↦ real_inner_comm _ _)).const_mul 2
      have hint_sub : Integrable
          (fun ω ↦ ‖ξ m ω‖ ^ 2 - 2 * inner ℝ (ξ m ω) (∫ ω', ξ m ω' ∂P)) P := hint_sq.sub hint_in
      have h_int_in : ∫ ω, inner ℝ (ξ m ω) (∫ ω', ξ m ω' ∂P) ∂P = ‖∫ ω', ξ m ω' ∂P‖ ^ 2 := by
        simpa [real_inner_comm, real_inner_self_eq_norm_sq] using
          (innerSL ℝ (∫ ω', ξ m ω' ∂P)).integral_comp_comm (hξ_int m)
      rw [show (fun ω ↦ ‖X m ω‖ ^ 2) = fun ω ↦
            (‖ξ m ω‖ ^ 2 - 2 * inner ℝ (ξ m ω) (∫ ω', ξ m ω' ∂P)) + ‖∫ ω', ξ m ω' ∂P‖ ^ 2 by
          simp only [X, norm_sub_sq_real],
        integral_add hint_sub (integrable_const _),
        integral_sub hint_sq hint_in, integral_const_mul, h_int_in, integral_const,
        smul_eq_mul, probReal_univ, one_mul]
      linarith [sq_nonneg ‖∫ ω', ξ m ω' ∂P‖, h_sq m]
    set u : ℝ := Real.sqrt (2 * V * L) + 4 * S * L
    have hbern := iIndepFun_measureReal_norm_sum_ge_le_bernstein hX_indep hX_meas
      (s := Finset.univ) (μ := 2 * S) (σ := σ) (t := u)
      (fun m _ ↦ hX_mean m) (fun m _ ↦ hX_bound m) (fun m _ ↦ hX_sq m)
      (by simpa [V] using hV) (by positivity)
    simp only [Finset.card_univ, Fintype.card_fin] at hbern
    have hsub : {ω | 4 * S * L / M + Real.sqrt (2 * σ ^ 2 * L / M) <
        ‖(M : ℝ)⁻¹ • ∑ m : Fin M, X m ω‖} ⊆ {ω | u ≤ ‖∑ m : Fin M, X m ω‖} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM_pos.le)] at hω ⊢
      have hmul : (M : ℝ) * (4 * S * L / M + Real.sqrt (2 * σ ^ 2 * L / M)) <
          ‖∑ m : Fin M, X m ω‖ := by
        simpa [← mul_assoc, mul_inv_cancel₀ hM_pos.ne'] using mul_lt_mul_of_pos_left hω hM_pos
      have hsqrt_eq : (M : ℝ) * Real.sqrt (2 * σ ^ 2 * L / M) = Real.sqrt (2 * V * L) := by
        rw [show (M : ℝ) * Real.sqrt (2 * σ ^ 2 * L / M) =
            Real.sqrt ((M : ℝ) ^ 2) * Real.sqrt (2 * σ ^ 2 * L / M) by rw [Real.sqrt_sq hM_pos.le],
          ← Real.sqrt_mul (sq_nonneg _)]
        congr 1; dsimp [V]; field_simp [hM_pos.ne']
      rw [mul_add, show (M : ℝ) * (4 * S * L / M) = 4 * S * L by field_simp [hM_pos.ne'],
        hsqrt_eq] at hmul
      dsimp [u]; linarith
    refine (measureReal_mono hsub).trans (hbern.trans ?_)
    have hexp_le : -(u ^ 2) / (2 * (V + 2 * S * u / 3)) ≤ -L := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : Real.sqrt (2 * V * L) ^ 2 = 2 * V * L := Real.sq_sqrt (by positivity)
      have hnn : 0 ≤ (5 / 3 : ℝ) * Real.sqrt (2 * V * L) * (4 * S * L) +
          (2 / 3 : ℝ) * (4 * S * L) ^ 2 := by positivity
      dsimp [u] at *; rw [add_sq]; nlinarith
    calc 2 * Real.exp (-(u ^ 2) / (2 * (V + 2 * S * u / 3)))
        ≤ 2 * Real.exp (-L) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_le) zero_le_two
      _ = δ := by dsimp [L]; rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ₀)]; field_simp

/-- **Lemma C.2 (`\label{coninequality2}`, confidence form)**: with probability at least
$1 - \delta$, $\|\frac{1}{M}\sum_{m=1}^M (\xi_m - \mathbb{E}[\xi_m])\| \le
\frac{4 S \log(2/\delta)}{M} + \sqrt{\frac{2 \sigma^2 \log(2/\delta)}{M}}$. -/
theorem hilbert_bernstein_confidence {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {M : ℕ} (hM : 0 < M) {ξ : Fin M → Ω → E}
    (h_indep : iIndepFun ξ P) (h_meas : ∀ m, AEMeasurable (ξ m) P)
    {S σ : ℝ} (h_bound : ∀ m, ∀ᵐ ω ∂P, ‖ξ m ω‖ ≤ S)
    (h_sq : ∀ m, ∫ ω, ‖ξ m ω‖ ^ 2 ∂P ≤ σ ^ 2)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 - δ ≤ P.real {ω | ‖(M : ℝ)⁻¹ • ∑ m : Fin M, (ξ m ω - ∫ ω', ξ m ω' ∂P)‖ ≤
      4 * S * Real.log (2 / δ) / M + Real.sqrt (2 * σ ^ 2 * Real.log (2 / δ) / M)} := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hnull : NullMeasurableSet {ω | 4 * S * Real.log (2 / δ) / M +
      Real.sqrt (2 * σ ^ 2 * Real.log (2 / δ) / M) <
    ‖(M : ℝ)⁻¹ • ∑ m : Fin M, (ξ m ω - ∫ ω', ξ m ω' ∂P)‖} P :=
    (((Finset.aemeasurable_fun_sum Finset.univ fun m _ ↦
      (h_meas m).sub aemeasurable_const).const_smul ((M : ℝ)⁻¹)).norm).nullMeasurable
      measurableSet_Ioi
  rw [show {ω | ‖(M : ℝ)⁻¹ • ∑ m : Fin M, (ξ m ω - ∫ ω', ξ m ω' ∂P)‖ ≤
        4 * S * Real.log (2 / δ) / M + Real.sqrt (2 * σ ^ 2 * Real.log (2 / δ) / M)} =
      {ω | 4 * S * Real.log (2 / δ) / M + Real.sqrt (2 * σ ^ 2 * Real.log (2 / δ) / M) <
        ‖(M : ℝ)⁻¹ • ∑ m : Fin M, (ξ m ω - ∫ ω', ξ m ω' ∂P)‖}ᶜ by ext ω; simp [not_lt]]
  exact probReal_compl_ge_of_le hnull
    (hilbert_bernstein_bound hM h_indep h_meas h_bound h_sq hδ₀ hδ₁)

/-- Universal positive constant $c = 1 / 2048$ in the sub-Gaussian MGF Hanson–Wright inequality
(Theorem C.3). -/
noncomputable def hansonWrightConst : ℝ := (1 : ℝ) / 2048

/-- Unfolding equation for `hansonWrightConst`. -/
theorem hansonWrightConst_def : hansonWrightConst = (1 : ℝ) / 2048 := by
  unfold hansonWrightConst; rfl

/-- Positivity of `hansonWrightConst`. -/
theorem hansonWrightConst_pos : 0 < hansonWrightConst := by
  rw [hansonWrightConst_def]; positivity

/-- **Theorem C.3 (`\label{HAnson}`, sub-Gaussian MGF form)**: for mutually independent centered
sub-Gaussian random variables $X_1, \dots, X_n$ with variance proxy $S_0^2$ ($S_0 \ge 0$), any
$n \times n$ matrix $A$, and every $\varepsilon \ge 0$,
$\mathbb{P}\{|X^T A X - \mathbb{E}[X^T A X]| \ge \varepsilon\} \le
2 \exp(-c \min\{\varepsilon^2 / (S_0^4 \|A\|_{\mathrm{HS}}^2),
\varepsilon / (S_0^2 \|A\|)\})$ with $c = 1 / 2048$. -/
theorem subgaussian_hansonWright_bound {Ω n : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {P : Measure Ω} {X : n → Ω → ℝ}
    (hindep : iIndepFun X P) {S₀ : ℝ} (hS₀ : 0 ≤ S₀)
    (hX : ∀ i, HasSubgaussianMGF (X i) (Real.toNNReal (S₀ ^ 2)) P)
    (A : Matrix n n ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |quadForm A X ω - ∫ ω', quadForm A X ω' ∂P|} ≤
      2 * Real.exp (-hansonWrightConst *
        min (ε ^ 2 / (S₀ ^ 4 * ∑ i : n, ∑ j : n, A i j ^ 2)) (ε / (S₀ ^ 2 * ‖A‖))) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, min_self,
      mul_zero, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  · by_cases hA : A = 0
    · subst hA
      have hemp : {ω : Ω | ε ≤ |quadForm 0 X ω - ∫ ω', quadForm 0 X ω' ∂P|} = ∅ := by
        ext ω; simp [hε_pos.not_ge]
      rw [hemp, measureReal_empty]; positivity
    · rcases eq_or_lt_of_le hS₀ with rfl | hS₀_pos
      · have hX0 (i : n) : X i =ᵐ[P] 0 := by
          have h0 : Real.toNNReal ((0 : ℝ) ^ 2) = 0 := by simp
          exact (h0 ▸ hX i).ae_eq_zero_of_hasSubgaussianMGF_zero
        have hall : ∀ᵐ ω ∂P, ∀ i : n, X i ω = 0 := ae_all_iff.2 hX0
        have hqf0 : ∀ᵐ ω ∂P, quadForm A X ω = 0 :=
          hall.mono fun ω hω ↦ by simp [quadForm_def, hω]
        have hint0 : ∫ ω', quadForm A X ω' ∂P = 0 := by
          rw [integral_congr_ae hqf0, integral_zero]
        have hnull : P {ω | ε ≤ |quadForm A X ω - ∫ ω', quadForm A X ω' ∂P|} = 0 := by
          rw [ae_iff] at hqf0
          refine measure_mono_null (fun ω hω ↦ ?_) hqf0
          intro h0; simp only [Set.mem_ofPred_eq, hint0, sub_zero, h0, abs_zero] at hω
          linarith
        rw [Measure.real, hnull, ENNReal.toReal_zero]; positivity
      · have hK_coe : ((Real.toNNReal (S₀ ^ 2) : ℝ≥0) : ℝ) = S₀ ^ 2 :=
          Real.coe_toNNReal _ (sq_nonneg S₀)
        have hK_pos : 0 < ((Real.toNNReal (S₀ ^ 2) : ℝ≥0) : ℝ) := by
          rw [hK_coe]; positivity
        refine (hindep.measureReal_abs_quadForm_sub_integral_ge_le_of_hasSubgaussianMGF hX hK_pos
          hA hε).trans_eq ?_
        rw [hansonWrightConst_def, hK_coe, show (S₀ ^ 2) ^ 2 = S₀ ^ 4 by ring]

private lemma exp_le_one_add_add_sq_mul_exp_sq (w : ℝ) :
    Real.exp w ≤ 1 + w + w ^ 2 * Real.exp (w ^ 2) := by
  by_cases hw : w ≤ 1
  · have h1 := Real.exp_le_one_add_add_sq_div_of_le hw zero_le_one (by norm_num : (1 : ℝ) < 3)
    have hden : w ^ 2 / (2 * (1 - 1 / 3)) = (3 / 4 : ℝ) * w ^ 2 := by ring
    nlinarith [Real.one_le_exp (sq_nonneg w), sq_nonneg w]
  · push Not at hw
    have hw1 : 1 ≤ w ^ 2 := by nlinarith
    have hexp : Real.exp w ≤ Real.exp (w ^ 2) := Real.exp_le_exp.2 (by nlinarith)
    nlinarith [Real.exp_pos (w ^ 2)]

private lemma exp_mul_le_one_add_add_two_mul_psi {t S₀ x : ℝ} (hS₀ : 0 < S₀)
    (ht : t ^ 2 * S₀ ^ 2 ≤ 1 / 2) :
    Real.exp (t * x) ≤ 1 + t * x + 2 * (t ^ 2 * S₀ ^ 2) * (Real.exp ((x / S₀) ^ 2) - 1) := by
  set α : ℝ := t ^ 2 * S₀ ^ 2
  set u : ℝ := (x / S₀) ^ 2
  have hα0 : 0 ≤ α := by positivity
  have hw2 : (t * x) ^ 2 = α * u := by dsimp [α, u]; field_simp [hS₀.ne']
  have hexp_le : Real.exp (α * u) ≤ Real.exp (u / 2) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg (x / S₀)])
  have hu_le : u ≤ 2 * (Real.exp (u / 2) - 1) := by linarith [Real.add_one_le_exp (u / 2)]
  have hue_le : u * Real.exp (u / 2) ≤ 2 * (Real.exp u - 1) := by
    have hmul : (Real.exp (u / 2) - 1) * Real.exp (u / 2) = Real.exp u - Real.exp (u / 2) := by
      rw [sub_mul, one_mul, ← Real.exp_add, add_halves]
    nlinarith [Real.one_le_exp (show 0 ≤ u / 2 by positivity),
      mul_le_mul_of_nonneg_right hu_le (Real.exp_pos (u / 2)).le]
  have hprod : (t * x) ^ 2 * Real.exp ((t * x) ^ 2) ≤ 2 * α * (Real.exp u - 1) := by
    rw [hw2]
    calc α * u * Real.exp (α * u)
        ≤ α * (u * Real.exp (u / 2)) :=
          (mul_le_mul_of_nonneg_left hexp_le
            (mul_nonneg hα0 (sq_nonneg _))).trans_eq (mul_assoc _ _ _)
      _ ≤ 2 * α * (Real.exp u - 1) :=
          (mul_le_mul_of_nonneg_left hue_le hα0).trans_eq (by ring)
  linarith [exp_le_one_add_add_sq_mul_exp_sq (t * x)]

private lemma hasSubgaussianMGF_of_psiOrliczNorm_two_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hmean : ∫ ω, X ω ∂P = 0)
    (hmem : MemOrliczPsi 2 X P) {S₀ : ℝ} (hpsi : psiOrliczNorm 2 X P ≤ S₀) :
    HasSubgaussianMGF X (Real.toNNReal ((3 * S₀) ^ 2)) P := by
  have hX_aesm : AEStronglyMeasurable X P := hX.aestronglyMeasurable
  rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 2 X P) with hpsi0 | hpsi_pos
  · have he0 : eOrliczPsiNorm 2 X P = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hpsi0.symm |>.resolve_right hmem
    have hzero : HasSubgaussianMGF X 0 P :=
      HasSubgaussianMGF.zero.congr ((eOrliczPsiNorm_eq_zero_iff two_pos hX_aesm).mp he0).symm
    rw [← hasTwoSidedSubGammaMGF_zero_right_iff] at hzero ⊢
    exact hzero.mono zero_le le_rfl
  · have hS₀ : 0 < S₀ := hpsi_pos.trans_le hpsi
    have hlint_psi : ∫⁻ ω, ENNReal.ofReal (Real.exp ((X ω / S₀) ^ 2) - 1) ∂P ≤ 1 := by
      refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_).trans
        (lintegral_psiOrlicz_div_psiOrliczNorm_le_one two_pos hX_aesm hmem hpsi_pos)
      have hmono := psiOrlicz_mono two_pos (div_nonneg (abs_nonneg (X ω)) hS₀.le)
        (div_le_div_of_nonneg_left (abs_nonneg (X ω)) hpsi_pos hpsi)
      rwa [psiOrlicz_def, Real.rpow_two, div_pow, sq_abs, ← div_pow] at hmono
    have hint_psi : Integrable (fun ω ↦ Real.exp ((X ω / S₀) ^ 2) - 1) P :=
      ⟨(((hX.div_const S₀).pow_const 2).exp.sub aemeasurable_const).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal
          (Eventually.of_forall fun _ ↦ sub_nonneg.2 (Real.one_le_exp (sq_nonneg _)))]
        exact hlint_psi.trans_lt ENNReal.one_lt_top⟩
    have hint_psi_le : ∫ ω, (Real.exp ((X ω / S₀) ^ 2) - 1) ∂P ≤ 1 := by
      rw [← ENNReal.ofReal_le_one, ofReal_integral_eq_lintegral_ofReal hint_psi
        (Eventually.of_forall fun _ ↦ sub_nonneg.2 (Real.one_le_exp (sq_nonneg _)))]
      exact hlint_psi
    have hint_exp_sq : Integrable (fun ω ↦ Real.exp ((X ω / S₀) ^ 2)) P :=
      (hint_psi.add (integrable_const (1 : ℝ))).congr
        (Eventually.of_forall fun _ ↦ by dsimp; ring)
    have hint_exp_sq_le : ∫ ω, Real.exp ((X ω / S₀) ^ 2) ∂P ≤ 2 := by
      rw [show (fun ω ↦ Real.exp ((X ω / S₀) ^ 2)) = fun ω ↦ (Real.exp ((X ω / S₀) ^ 2) - 1) + 1
          from funext fun _ ↦ by ring,
        integral_add hint_psi (integrable_const 1), integral_const, smul_eq_mul,
        probReal_univ, one_mul]
      linarith
    have hint_X : Integrable X P := hmem.integrable two_pos hX_aesm
    have hquad (t : ℝ) (ω : Ω) : t * X ω ≤ t ^ 2 * S₀ ^ 2 / 4 + (X ω / S₀) ^ 2 := by
      have hid : (t * S₀ / 2 - X ω / S₀) ^ 2 = t ^ 2 * S₀ ^ 2 / 4 + (X ω / S₀) ^ 2 - t * X ω := by
        field_simp [hS₀.ne']; ring
      linarith [sq_nonneg (t * S₀ / 2 - X ω / S₀)]
    have hint_exp (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * X ω)) P := by
      refine (hint_exp_sq.const_mul (Real.exp (t ^ 2 * S₀ ^ 2 / 4))).mono'
        ((hX.const_mul t).exp).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
      exact hquad t ω
    refine ⟨hint_exp, fun t ↦ ?_⟩
    rw [mgf, Real.coe_toNNReal _ (sq_nonneg _)]
    by_cases ht : t ^ 2 * S₀ ^ 2 ≤ 1 / 2
    · have hint12 : Integrable (fun ω ↦ (1 : ℝ) + t * X ω) P :=
        (integrable_const (1 : ℝ)).add (hint_X.const_mul t)
      have hint3 :
          Integrable (fun ω ↦ 2 * (t ^ 2 * S₀ ^ 2) * (Real.exp ((X ω / S₀) ^ 2) - 1)) P :=
        hint_psi.const_mul (2 * (t ^ 2 * S₀ ^ 2))
      have hint_rhs : Integrable
          (fun ω ↦ ((1 : ℝ) + t * X ω) +
            2 * (t ^ 2 * S₀ ^ 2) * (Real.exp ((X ω / S₀) ^ 2) - 1)) P :=
        hint12.add hint3
      calc ∫ ω, Real.exp (t * X ω) ∂P
          ≤ ∫ ω, (((1 : ℝ) + t * X ω) +
              2 * (t ^ 2 * S₀ ^ 2) * (Real.exp ((X ω / S₀) ^ 2) - 1)) ∂P :=
            integral_mono (hint_exp t) hint_rhs fun ω ↦
              exp_mul_le_one_add_add_two_mul_psi hS₀ ht (x := X ω)
        _ = 1 + t * (∫ ω, X ω ∂P) +
              2 * (t ^ 2 * S₀ ^ 2) * ∫ ω, (Real.exp ((X ω / S₀) ^ 2) - 1) ∂P := by
            rw [integral_add hint12 hint3, integral_add (integrable_const (1 : ℝ))
              (hint_X.const_mul t), integral_const, smul_eq_mul, probReal_univ, one_mul,
              integral_const_mul, integral_const_mul]
        _ ≤ 1 + 2 * (t ^ 2 * S₀ ^ 2) := by
            rw [hmean, mul_zero, add_zero]; nlinarith [sq_nonneg (t * S₀)]
        _ ≤ Real.exp (2 * (t ^ 2 * S₀ ^ 2)) := by
            linarith [Real.add_one_le_exp (2 * (t ^ 2 * S₀ ^ 2))]
        _ ≤ Real.exp ((3 * S₀) ^ 2 * t ^ 2 / 2) :=
            Real.exp_le_exp.2 (by nlinarith [sq_nonneg (t * S₀)])
    · push Not at ht
      have h2_le : (2 : ℝ) ≤ Real.exp (2 * (t ^ 2 * S₀ ^ 2)) :=
        (by linarith [Real.add_one_le_exp 1] : (2 : ℝ) ≤ Real.exp 1).trans
          (Real.exp_le_exp.2 (by linarith))
      calc ∫ ω, Real.exp (t * X ω) ∂P
          ≤ ∫ ω, Real.exp (t ^ 2 * S₀ ^ 2 / 4) * Real.exp ((X ω / S₀) ^ 2) ∂P :=
            integral_mono (hint_exp t) (hint_exp_sq.const_mul _) fun ω ↦ by
              rw [← Real.exp_add, Real.exp_le_exp]; exact hquad t ω
        _ = Real.exp (t ^ 2 * S₀ ^ 2 / 4) * ∫ ω, Real.exp ((X ω / S₀) ^ 2) ∂P :=
            integral_const_mul _ _
        _ ≤ Real.exp (t ^ 2 * S₀ ^ 2 / 4) * 2 :=
            mul_le_mul_of_nonneg_left hint_exp_sq_le (Real.exp_pos _).le
        _ ≤ Real.exp (t ^ 2 * S₀ ^ 2 / 4) * Real.exp (2 * (t ^ 2 * S₀ ^ 2)) :=
            mul_le_mul_of_nonneg_left h2_le (Real.exp_pos _).le
        _ = Real.exp (9 / 4 * (t ^ 2 * S₀ ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((3 * S₀) ^ 2 * t ^ 2 / 2) :=
            Real.exp_le_exp.2 (by nlinarith [sq_nonneg (t * S₀)])

/-- Universal positive constant $c = 1 / 165888$ in the $\psi_2$-Orlicz Hanson–Wright inequality
(Theorem C.3). -/
noncomputable def orliczHansonWrightConst : ℝ := (1 : ℝ) / 165888

/-- Unfolding equation for `orliczHansonWrightConst`. -/
theorem orliczHansonWrightConst_def : orliczHansonWrightConst = (1 : ℝ) / 165888 := by
  unfold orliczHansonWrightConst; rfl

/-- Positivity of `orliczHansonWrightConst`. -/
theorem orliczHansonWrightConst_pos : 0 < orliczHansonWrightConst := by
  rw [orliczHansonWrightConst_def]; positivity

/-- **Theorem C.3 (`\label{HAnson}`, $\psi_2$-Orlicz norm form)**: for mutually independent
random variables $X_1, \dots, X_n$ satisfying $\mathbb{E}[X_i] = 0$ and
$\|X_i\|_{\psi_2} \le S_0$, any $n \times n$ matrix $A$, and every $\varepsilon \ge 0$,
$\mathbb{P}\{|X^T A X - \mathbb{E}[X^T A X]| \ge \varepsilon\} \le
2 \exp(-c \min\{\varepsilon^2 / (S_0^4 \|A\|_{\mathrm{HS}}^2),
\varepsilon / (S_0^2 \|A\|)\})$ with $c = 1 / 165888$. -/
theorem orliczPsi2_hansonWright_bound {Ω n : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {P : Measure Ω} {X : n → Ω → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hmem : ∀ i, MemOrliczPsi 2 (X i) P)
    {S₀ : ℝ} (hpsi : ∀ i, psiOrliczNorm 2 (X i) P ≤ S₀) (A : Matrix n n ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |quadForm A X ω - ∫ ω', quadForm A X ω' ∂P|} ≤
      2 * Real.exp (-orliczHansonWrightConst *
        min (ε ^ 2 / (S₀ ^ 4 * ∑ i : n, ∑ j : n, A i j ^ 2)) (ε / (S₀ ^ 2 * ‖A‖))) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, min_self,
      mul_zero, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)
  · by_cases hA : A = 0
    · subst hA
      have hemp : {ω : Ω | ε ≤ |quadForm 0 X ω - ∫ ω', quadForm 0 X ω' ∂P|} = ∅ := by
        ext ω; simp [hε_pos.not_ge]
      rw [hemp, measureReal_empty]; positivity
    · obtain ⟨i₀, _, _⟩ : ∃ i j, A i j ≠ 0 := by contrapose! hA; ext i j; exact hA i j
      have hS₀ : 0 ≤ S₀ := (psiOrliczNorm_nonneg 2 (X i₀) P).trans (hpsi i₀)
      have hsub := subgaussian_hansonWright_bound hindep (mul_nonneg (by norm_num) hS₀)
        (fun i ↦ hasSubgaussianMGF_of_psiOrliczNorm_two_le (hmeas i)
          (hmean i) (hmem i) (hpsi i)) A hε
      refine hsub.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two)
      rw [hansonWrightConst_def, orliczHansonWrightConst_def]
      set F2 : ℝ := ∑ i : n, ∑ j : n, A i j ^ 2
      have hF2_nn : 0 ≤ F2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h1 : (1 / 81 : ℝ) * (ε ^ 2 / (S₀ ^ 4 * F2)) = ε ^ 2 / ((3 * S₀) ^ 4 * F2) := by ring
      have h2 : (1 / 81 : ℝ) * (ε / (S₀ ^ 2 * ‖A‖)) ≤ ε / ((3 * S₀) ^ 2 * ‖A‖) := by
        have hnn : 0 ≤ ε / (S₀ ^ 2 * ‖A‖) := div_nonneg hε (by positivity)
        have heq : ε / ((3 * S₀) ^ 2 * ‖A‖) = (1 / 9 : ℝ) * (ε / (S₀ ^ 2 * ‖A‖)) := by ring
        rw [heq]; linarith
      have hmin : (1 / 81 : ℝ) * min (ε ^ 2 / (S₀ ^ 4 * F2)) (ε / (S₀ ^ 2 * ‖A‖)) ≤
          min (ε ^ 2 / ((3 * S₀) ^ 4 * F2)) (ε / ((3 * S₀) ^ 2 * ‖A‖)) := by
        rw [mul_min_of_nonneg _ _ (by norm_num), h1]; exact min_le_min_left _ h2
      linarith

/-- **Theorem C.3 (`\label{HAnson}`, Gaussian failure probability)**: for mutually independent
standard Gaussian random variables $Z_1, \dots, Z_n \sim \mathcal{N}(0, 1)$, any $n \times n$
matrix $A$, and $\delta \in (0, 1)$, $|\mathbf{Z}^T A \mathbf{Z} - \mathrm{Tr}(A)|$ exceeds
$8 \sqrt{\|A\|_{\mathrm{HS}}^2 \log(2/\delta)} + 16 \|A\| \log(2/\delta)$ with probability at
most $\delta$. -/
theorem gaussian_hansonWright_bound {Ω n : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {P : Measure Ω} {Z : n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (A : Matrix n n ℝ) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    P.real {ω | 8 * Real.sqrt (∑ i : n, ∑ j : n, A i j ^ 2 * Real.log (2 / δ)) +
        16 * ‖A‖ * Real.log (2 / δ) <
      |quadForm A Z ω - A.trace|} ≤ δ := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hL : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ₀).2 (by linarith))
  set L : ℝ := Real.log (2 / δ)
  set F2 : ℝ := ∑ i : n, ∑ j : n, A i j ^ 2
  have hF2_nn : 0 ≤ F2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hA0 : A = 0
  · subst hA0
    have hemp : {ω : Ω | 8 * Real.sqrt (∑ i : n, ∑ j : n, (0 : Matrix n n ℝ) i j ^ 2 * L) +
        16 * ‖(0 : Matrix n n ℝ)‖ * L < |quadForm 0 Z ω - (0 : Matrix n n ℝ).trace|} = ∅ := by
      ext ω; simp
    rw [hemp, measureReal_empty]; exact hδ₀.le
  · have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.2 hA0
    set t : ℝ := 8 * Real.sqrt (F2 * L) + 16 * ‖A‖ * L
    have ht_pos : 0 < t := by positivity
    have hhw := measureReal_abs_quadForm_sub_trace_ge_le_gaussian hindep hZ A ht_pos.le
    have hF_sum : (∑ i : n, ∑ j : n, A i j ^ 2 * L) = F2 * L := by
      dsimp [F2]; simp_rw [← Finset.sum_mul]
    rw [show 8 * Real.sqrt (∑ i : n, ∑ j : n, A i j ^ 2 * L) + 16 * ‖A‖ * L = t by
      dsimp [t]; rw [hF_sum]]
    refine (measureReal_mono fun _ hω ↦ ?_).trans (hhw.trans ?_)
    · simp only [Set.mem_ofPred_eq] at hω ⊢; exact hω.le
    have hexp_le : -(t ^ 2) / (2 * (32 * F2 + 8 * ‖A‖ * t)) ≤ -L := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : Real.sqrt (F2 * L) ^ 2 = F2 * L := Real.sq_sqrt (by positivity)
      have hnn : 0 ≤ (8 * Real.sqrt (F2 * L)) * (16 * ‖A‖ * L) := by positivity
      dsimp [t] at *; rw [add_sq]; nlinarith
    calc 2 * Real.exp (-(t ^ 2) / (2 * (32 * F2 + 8 * ‖A‖ * t)))
        ≤ 2 * Real.exp (-L) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_le) zero_le_two
      _ = δ := by dsimp [L]; rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ₀)]; field_simp

/-- **Theorem C.3 (`\label{HAnson}`, Gaussian confidence form)**: with probability at least
$1 - \delta$, $|\mathbf{Z}^T A \mathbf{Z} - \mathrm{Tr}(A)| \le
8 \sqrt{\|A\|_{\mathrm{HS}}^2 \log(2/\delta)} + 16 \|A\| \log(2/\delta)$. -/
theorem gaussian_hansonWright_confidence {Ω n : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {P : Measure Ω} {Z : n → Ω → ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (A : Matrix n n ℝ) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 - δ ≤ P.real {ω | |quadForm A Z ω - A.trace| ≤
      8 * Real.sqrt (∑ i : n, ∑ j : n, A i j ^ 2 * Real.log (2 / δ)) +
        16 * ‖A‖ * Real.log (2 / δ)} := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hq_meas : AEMeasurable (fun ω ↦ |quadForm A Z ω - A.trace|) P := by
    simp_rw [quadForm_def]
    exact ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        ((hZ i).aemeasurable.const_mul (A i j)).mul (hZ j).aemeasurable).sub
      aemeasurable_const).norm
  rw [show {ω | |quadForm A Z ω - A.trace| ≤
        8 * Real.sqrt (∑ i : n, ∑ j : n, A i j ^ 2 * Real.log (2 / δ)) +
          16 * ‖A‖ * Real.log (2 / δ)} =
      {ω | 8 * Real.sqrt (∑ i : n, ∑ j : n, A i j ^ 2 * Real.log (2 / δ)) +
        16 * ‖A‖ * Real.log (2 / δ) < |quadForm A Z ω - A.trace|}ᶜ by ext ω; simp [not_lt]]
  exact probReal_compl_ge_of_le (hq_meas.nullMeasurable measurableSet_Ioi)
    (gaussian_hansonWright_bound hindep hZ A hδ₀ hδ₁)

end AppendixCConcentration

end Papers.arxiv_2511_02053
