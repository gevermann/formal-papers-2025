module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, "Improvement of
   Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and
   their theoretical analysis", arXiv:2503.11569 (v3), https://arxiv.org/abs/2503.11569v3, DOI:
   https://doi.org/10.1016/j.cam.2025.117055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.SincQuadrature
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Two-Point Compactification of the Strip Domain and Strip Hardy-Continuous Space

This module defines the two-point compactification `StripClosure d` of
`Quadrature.closedStrip d` (adjoining `left` at $\mathrm{Re}\,\zeta \to -\infty$ and
`right` at $\mathrm{Re}\,\zeta \to +\infty$), equips it with a `MetricSpace` and
`compactSpace_stripClosure` (`0 < d`), characterizes `Continuous` on `StripClosure d`, and
constructs the Banach space `StripHCSpace d` ($\mathbf{HC}(\psi^{\mathrm{DE}}(\mathscr{D}_d))$)
of functions holomorphic on `Quadrature.openStrip d` and continuous on `StripClosure d`.

## Main definitions and results

* `Papers.arxiv_2503_11569.StripClosure`, `Papers.arxiv_2503_11569.stripPt`,
  `Papers.arxiv_2503_11569.stripOpenPt`, `Papers.arxiv_2503_11569.stripEmbed`,
  `Papers.arxiv_2503_11569.compactSpace_stripClosure`,
  `Papers.arxiv_2503_11569.continuous_stripClosure_iff`.
* `Papers.arxiv_2503_11569.stripEval`, `Papers.arxiv_2503_11569.IsMemStripHC`,
  `Papers.arxiv_2503_11569.stripHCSubmodule`, `Papers.arxiv_2503_11569.StripHCSpace`,
  `Papers.arxiv_2503_11569.completeSpace_stripHCSpace`,
  `Papers.arxiv_2503_11569.mkStripHCSpace`.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`):
* Section 2.1, Definition 1 (`\HC(\domD)`, lines 408–415) for the Riemann-surface domain
  $\psi^{\mathrm{DE}}(\mathscr{D}_d)$.
-/

public section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction

namespace Papers.arxiv_2503_11569

/-! ### 1. Two-Point Compactification `StripClosure d` -/

/-- Two-point compactification of `Quadrature.closedStrip d`, adjoining `left`
($\mathrm{Re}\,\zeta \to -\infty$, projecting to $a$) and `right`
($\mathrm{Re}\,\zeta \to +\infty$, projecting to $b$). -/
inductive StripClosure (d : ℝ) : Type
  | left : StripClosure d
  | right : StripClosure d
  | pt (ζ : Quadrature.closedStrip d) : StripClosure d

/-- Inclusion of `Quadrature.closedStrip d` into `StripClosure d`. -/
@[expose] def stripPt (d : ℝ) (ζ : Quadrature.closedStrip d) : StripClosure d := StripClosure.pt ζ

@[simp]
theorem stripPt_eq (d : ℝ) (ζ : Quadrature.closedStrip d) : stripPt d ζ = .pt ζ := rfl

/-- Inclusion of `Quadrature.openStrip d` into `StripClosure d`. -/
def stripOpenPt {d : ℝ} (ζ : Quadrature.openStrip d) : StripClosure d :=
  StripClosure.pt ⟨ζ.1, Quadrature.openStrip_subset_closedStrip d ζ.2⟩

private lemma tanh_eq_one_sub (x : ℝ) :
    Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have he : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h2x : Real.exp x * Real.exp x = Real.exp (2 * x) := by rw [← Real.exp_add, two_mul]
  have hmul : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hden : Real.exp (2 * x) + 1 ≠ 0 := by positivity
  rw [div_div_div_cancel_right₀ two_ne_zero]
  calc (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))
      = ((Real.exp x - Real.exp (-x)) * Real.exp x) /
          ((Real.exp x + Real.exp (-x)) * Real.exp x) := (mul_div_mul_right _ _ he).symm
    _ = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by rw [sub_mul, add_mul, h2x, hmul]
    _ = 1 - 2 / (Real.exp (2 * x) + 1) := by field_simp [hden]; ring

private lemma tanh_eq_neg_one_add (x : ℝ) :
    Real.tanh x = -1 + 2 / (Real.exp (-2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have he : Real.exp (-x) ≠ 0 := (Real.exp_pos (-x)).ne'
  have h2x : Real.exp (-x) * Real.exp (-x) = Real.exp (-2 * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hden : Real.exp (-2 * x) + 1 ≠ 0 := by positivity
  rw [div_div_div_cancel_right₀ two_ne_zero]
  calc (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))
      = ((Real.exp x - Real.exp (-x)) * Real.exp (-x)) /
          ((Real.exp x + Real.exp (-x)) * Real.exp (-x)) := (mul_div_mul_right _ _ he).symm
    _ = (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by rw [sub_mul, add_mul, h2x, hmul]
    _ = -1 + 2 / (Real.exp (-2 * x) + 1) := by field_simp [hden]; ring

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [tanh_eq_one_sub, abs_lt]
  have hpos : 0 < Real.exp (2 * x) := Real.exp_pos _
  have h1 : 0 < 2 / (Real.exp (2 * x) + 1) := by positivity
  have h2 : 2 / (Real.exp (2 * x) + 1) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
  constructor <;> linarith

private lemma strictMono_tanh : StrictMono Real.tanh := by
  intro x₁ x₂ hx
  rw [tanh_eq_one_sub, tanh_eq_one_sub]
  have h1 : Real.exp (2 * x₁) < Real.exp (2 * x₂) := Real.exp_lt_exp.mpr (by linarith)
  have h2 : 2 / (Real.exp (2 * x₂) + 1) < 2 / (Real.exp (2 * x₁) + 1) :=
    div_lt_div_of_pos_left zero_lt_two (by positivity) (by linarith)
  linarith

/-- Embedding of `StripClosure d` into `ℝ × ℝ` sending `left ↦ (-1, 0)`, `right ↦ (1, 0)`, and
`pt ζ ↦ (tanh ζ.re, sech ζ.re * ζ.im)`. -/
noncomputable def stripEmbed (d : ℝ) : StripClosure d → ℝ × ℝ
  | .left => (-1, 0)
  | .right => (1, 0)
  | .pt ζ => (Real.tanh ζ.1.re, (Real.cosh ζ.1.re)⁻¹ * ζ.1.im)

/-- Injectivity of `stripEmbed d` for all `d : ℝ`. -/
theorem stripEmbed_injective (d : ℝ) : Function.Injective (stripEmbed d) := by
  intro p₁ p₂ hp
  cases p₁ with
  | left =>
    cases p₂ with
    | left => rfl
    | right => exfalso; have := congrArg Prod.fst hp; norm_num [stripEmbed] at this
    | pt ζ =>
      exfalso; have hfst := congrArg Prod.fst hp; simp only [stripEmbed] at hfst
      linarith [(abs_lt.mp (abs_tanh_lt_one ζ.1.re)).1]
  | right =>
    cases p₂ with
    | left => exfalso; have := congrArg Prod.fst hp; norm_num [stripEmbed] at this
    | right => rfl
    | pt ζ =>
      exfalso; have hfst := congrArg Prod.fst hp; simp only [stripEmbed] at hfst
      linarith [(abs_lt.mp (abs_tanh_lt_one ζ.1.re)).2]
  | pt ζ₁ =>
    cases p₂ with
    | left =>
      exfalso; have hfst := congrArg Prod.fst hp; simp only [stripEmbed] at hfst
      linarith [(abs_lt.mp (abs_tanh_lt_one ζ₁.1.re)).1]
    | right =>
      exfalso; have hfst := congrArg Prod.fst hp; simp only [stripEmbed] at hfst
      linarith [(abs_lt.mp (abs_tanh_lt_one ζ₁.1.re)).2]
    | pt ζ₂ =>
      have hfst := congrArg Prod.fst hp
      have hsnd := congrArg Prod.snd hp
      simp only [stripEmbed] at hfst hsnd
      have hre : ζ₁.1.re = ζ₂.1.re := strictMono_tanh.injective hfst
      have him : ζ₁.1.im = ζ₂.1.im := by
        rw [hre] at hsnd
        exact mul_left_cancel₀ (inv_ne_zero (Real.cosh_pos ζ₂.1.re).ne') hsnd
      exact congrArg StripClosure.pt (Subtype.ext (Complex.ext hre him))

/-- Canonical metric structure on `StripClosure d` pulled back from `ℝ × ℝ` along `stripEmbed d`. -/
noncomputable instance instMetricSpaceStripClosure (d : ℝ) : MetricSpace (StripClosure d) :=
  MetricSpace.induced (stripEmbed d) (stripEmbed_injective d) inferInstance

private lemma range_stripEmbed {d : ℝ} (hd0 : 0 < d) :
    Set.range (stripEmbed d) = {p : ℝ × ℝ | p.1 ^ 2 + (p.2 / d) ^ 2 ≤ 1} := by
  ext ⟨u, v⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp⟩; rw [← hp]
    cases p with
    | left => simp [stripEmbed]
    | right => simp [stripEmbed]
    | pt ζ =>
      simp only [stripEmbed, Set.mem_ofPred]
      have hy : |ζ.1.im| ≤ d := Quadrature.mem_closedStrip_iff.mp ζ.2
      have hyd : (ζ.1.im / d) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (sq_pos_of_pos hd0), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      have hcosh_ne : Real.cosh ζ.1.re ≠ 0 := (Real.cosh_pos _).ne'
      have htrig : Real.tanh ζ.1.re ^ 2 + (Real.cosh ζ.1.re)⁻¹ ^ 2 = 1 := by
        rw [Real.tanh_eq_sinh_div_cosh, div_pow, inv_eq_one_div, div_pow, one_pow, ← add_div,
          div_eq_one_iff_eq (pow_ne_zero 2 hcosh_ne)]
        linarith [Real.cosh_sq_sub_sinh_sq ζ.1.re]
      have hmul : ((Real.cosh ζ.1.re)⁻¹ * ζ.1.im / d) ^ 2 =
          (Real.cosh ζ.1.re)⁻¹ ^ 2 * (ζ.1.im / d) ^ 2 := by ring
      rw [hmul]; nlinarith [sq_nonneg ((Real.cosh ζ.1.re)⁻¹)]
  · intro huv; simp only [Set.mem_ofPred] at huv
    have hu_abs : |u| ≤ 1 := abs_le.mpr (abs_le_of_sq_le_sq'
      (by nlinarith [sq_nonneg (v / d)]) zero_le_one)
    obtain ⟨hu_lb, hu_ub⟩ := abs_le.mp hu_abs
    rcases eq_or_lt_of_le hu_lb with rfl | hu_gt
    · have hv0 : v = 0 := by
        have hsq : (v / d) ^ 2 ≤ 0 := by linarith
        exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))).resolve_right
          hd0.ne'
      exact ⟨.left, by simp [stripEmbed, hv0]⟩
    rcases eq_or_lt_of_le hu_ub with rfl | hu_lt
    · have hv0 : v = 0 := by
        have hsq : (v / d) ^ 2 ≤ 0 := by linarith
        exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))).resolve_right
          hd0.ne'
      exact ⟨.right, by simp [stripEmbed, hv0]⟩
    · have h1mu : 0 < 1 - u := sub_pos.mpr hu_lt
      have h1pu : 0 < 1 + u := by linarith
      have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith
      set r : ℝ := (1 + u) / (1 - u)
      set s : ℝ := Real.sqrt r
      have hr : 0 < r := div_pos h1pu h1mu
      have hs : 0 < s := Real.sqrt_pos.mpr hr
      have hs2 : s ^ 2 = r := Real.sq_sqrt hr.le
      set x : ℝ := Real.log s
      have hex : Real.exp x = s := Real.exp_log hs
      have hexn : Real.exp (-x) = s⁻¹ := by rw [Real.exp_neg, hex]
      have htanh : Real.tanh x = u := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
          div_div_div_cancel_right₀ two_ne_zero, hex, hexn]
        have hs1 : s ≠ 0 := hs.ne'
        have h1mu_ne : 1 - u ≠ 0 := h1mu.ne'
        have hstep : (s - s⁻¹) / (s + s⁻¹) = (s ^ 2 - 1) / (s ^ 2 + 1) := by
          calc (s - s⁻¹) / (s + s⁻¹)
              = ((s - s⁻¹) * s) / ((s + s⁻¹) * s) := (mul_div_mul_right _ _ hs1).symm
            _ = (s ^ 2 - 1) / (s ^ 2 + 1) := by rw [sub_mul, add_mul, ← sq, inv_mul_cancel₀ hs1]
        rw [hstep, hs2]
        dsimp [r]; field_simp [h1mu_ne]; ring
      have hsech : (Real.cosh x)⁻¹ = Real.sqrt (1 - u ^ 2) := by
        have hpos_sech : 0 < (Real.cosh x)⁻¹ := inv_pos.mpr (Real.cosh_pos x)
        have hsq_sech : ((Real.cosh x)⁻¹) ^ 2 = 1 - u ^ 2 := by
          have hcosh_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
          have htr : Real.tanh x ^ 2 + (Real.cosh x)⁻¹ ^ 2 = 1 := by
            rw [Real.tanh_eq_sinh_div_cosh, div_pow, inv_eq_one_div, div_pow, one_pow, ← add_div,
              div_eq_one_iff_eq (pow_ne_zero 2 hcosh_ne)]
            linarith [Real.cosh_sq_sub_sinh_sq x]
          rw [htanh] at htr; linarith
        rw [← hsq_sech, Real.sqrt_sq hpos_sech.le]
      set y : ℝ := v / Real.sqrt (1 - u ^ 2)
      have hy : |y| ≤ d := by
        rw [← abs_of_pos hd0, ← sq_le_sq]
        dsimp [y]; rw [div_pow, Real.sq_sqrt h1mu2.le, div_le_iff₀ h1mu2]
        have hvd : v ^ 2 / d ^ 2 ≤ 1 - u ^ 2 := by rw [← div_pow]; linarith
        have hmul := (div_le_iff₀ (sq_pos_of_pos hd0)).mp hvd; linarith
      refine ⟨.pt ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa [Quadrature.mem_closedStrip_iff]⟩, ?_⟩
      simp only [stripEmbed, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, mul_one, zero_add]
      have hsq_pos : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1mu2).ne'
      exact Prod.ext htanh (by rw [hsech]; dsimp [y]; exact mul_div_cancel₀ v hsq_pos)

/-- Compactness of `StripClosure d` whenever `0 < d`. -/
theorem compactSpace_stripClosure {d : ℝ} (hd0 : 0 < d) : CompactSpace (StripClosure d) := by
  have hind : IsInducing (stripEmbed d) := ⟨rfl⟩
  have hcl : IsClosed (Set.range (stripEmbed d)) := by
    rw [range_stripEmbed hd0]
    exact isClosed_le (continuous_fst.pow 2 |>.add ((continuous_snd.div_const d).pow 2))
      continuous_const
  have hbd : Bornology.IsBounded (Set.range (stripEmbed d)) := by
    rw [range_stripEmbed hd0, Metric.isBounded_iff_subset_closedBall (0, 0)]
    refine ⟨max 1 d, fun ⟨u, v⟩ huv ↦ ?_⟩
    simp only [Set.mem_ofPred] at huv
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    have hu : |u| ≤ 1 := abs_le.mpr (abs_le_of_sq_le_sq'
      (by nlinarith [sq_nonneg (v / d)]) zero_le_one)
    have hv2 : v ^ 2 ≤ d ^ 2 := by
      have : (v / d) ^ 2 ≤ 1 := le_trans (le_add_of_nonneg_left (sq_nonneg _)) huv
      rw [div_pow, div_le_one (sq_pos_of_pos hd0)] at this; exact this
    have hv : |v| ≤ d := by rw [← abs_of_pos hd0, ← sq_le_sq]; exact hv2
    exact max_le (hu.trans (le_max_left 1 d)) (hv.trans (le_max_right 1 d))
  have hcomp : IsCompact (Set.range (stripEmbed d)) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hcl, hbd⟩
  have huniv : IsCompact (Set.univ : Set (StripClosure d)) :=
    hind.isCompact_iff.mpr (by simpa using hcomp)
  exact ⟨huniv⟩

/-- Continuity of `stripPt d : Quadrature.closedStrip d → StripClosure d`. -/
theorem continuous_stripPt (d : ℝ) : Continuous (stripPt d) := by
  have hind : IsInducing (stripEmbed d) := ⟨rfl⟩
  rw [hind.continuous_iff]
  have htanh_cont : Continuous Real.tanh :=
    (Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne').congr
      fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm
  refine Continuous.prodMk ?_ ?_
  · exact htanh_cont.comp (Complex.continuous_re.comp continuous_subtype_val)
  · exact ((Real.continuous_cosh.comp (Complex.continuous_re.comp continuous_subtype_val)).inv₀
      fun ζ ↦ (Real.cosh_pos _).ne').mul (Complex.continuous_im.comp continuous_subtype_val)

private lemma continuousOn_stripEmbed_inv :
    ContinuousOn (fun p : ℝ × ℝ ↦
      ((Real.log (Real.sqrt ((1 + p.1) / (1 - p.1))) : ℂ) +
        (p.2 / Real.sqrt (1 - p.1 ^ 2) : ℝ) * Complex.I))
      {p : ℝ × ℝ | -1 < p.1 ∧ p.1 < 1} := by
  intro p hp
  have h1pu : 0 < 1 + p.1 := by linarith [hp.1]
  have h1mu : 0 < 1 - p.1 := by linarith [hp.2]
  have h1mu2 : 0 < 1 - p.1 ^ 2 := by nlinarith [hp.1, hp.2]
  have hrat : 0 < (1 + p.1) / (1 - p.1) := div_pos h1pu h1mu
  have hnum : ContinuousAt (fun q : ℝ × ℝ ↦ 1 + q.1) p :=
    continuousAt_const.add continuousAt_fst
  have hden : ContinuousAt (fun q : ℝ × ℝ ↦ 1 - q.1) p :=
    continuousAt_const.sub continuousAt_fst
  have hlog : ContinuousAt (fun q : ℝ × ℝ ↦ Real.log (Real.sqrt ((1 + q.1) / (1 - q.1)))) p :=
    ((hnum.div hden h1mu.ne').sqrt).log (Real.sqrt_pos.mpr hrat).ne'
  have him : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 / Real.sqrt (1 - q.1 ^ 2)) p :=
    continuousAt_snd.div
      ((continuousAt_const.sub (continuousAt_fst.pow 2)).sqrt)
      (Real.sqrt_pos.mpr h1mu2).ne'
  exact ((Complex.continuous_ofReal.continuousAt.comp hlog).add
    ((Complex.continuous_ofReal.continuousAt.comp him).mul continuousAt_const)).continuousWithinAt

private lemma stripEmbed_inv_apply {d : ℝ} (ζ : Quadrature.closedStrip d) :
    ((Real.log (Real.sqrt ((1 + Real.tanh ζ.1.re) / (1 - Real.tanh ζ.1.re))) : ℂ) +
      (((Real.cosh ζ.1.re)⁻¹ * ζ.1.im) / Real.sqrt (1 - Real.tanh ζ.1.re ^ 2) : ℝ) *
        Complex.I) = ζ.1 := by
  set x := ζ.1.re
  have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
  have h1 : (1 + Real.tanh x) / (1 - Real.tanh x) = Real.exp (2 * x) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      div_div_div_cancel_right₀ two_ne_zero]
    have hc : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
    rw [one_add_div hc, one_sub_div hc, div_div_div_cancel_right₀ hc]
    calc (Real.exp x + Real.exp (-x) + (Real.exp x - Real.exp (-x))) /
          (Real.exp x + Real.exp (-x) - (Real.exp x - Real.exp (-x)))
        = (2 * Real.exp x) / (2 * Real.exp (-x)) := by ring_nf
      _ = Real.exp x / Real.exp (-x) := mul_div_mul_left _ _ two_ne_zero
      _ = Real.exp (2 * x) := by rw [← Real.exp_sub, sub_neg_eq_add, two_mul]
  have h2 : Real.sqrt (Real.exp (2 * x)) = Real.exp x := by
    rw [two_mul, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos x).le]
  have h3 : Real.sqrt (1 - Real.tanh x ^ 2) = (Real.cosh x)⁻¹ := by
    have hsq : 1 - Real.tanh x ^ 2 = ((Real.cosh x)⁻¹) ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 hcosh_pos.ne'),
        Real.cosh_sq_sub_sinh_sq, one_div, inv_pow]
    rw [hsq, Real.sqrt_sq (inv_pos.mpr hcosh_pos).le]
  rw [h1, h2, Real.log_exp, h3, mul_div_cancel_left₀ _ (inv_ne_zero hcosh_pos.ne')]
  exact Complex.re_add_im ζ.1

theorem dist_stripPt_left_le {d : ℝ} {ζ : Quadrature.closedStrip d} (hre : ζ.1.re ≤ 0) :
    dist (stripPt d ζ) .left ≤ (2 * (1 + |d|)) * Real.exp ζ.1.re := by
  change dist (stripEmbed d (.pt ζ)) (stripEmbed d .left) ≤ _
  rw [Prod.dist_eq]
  have hd_le : |ζ.1.im| ≤ |d| := (Quadrature.mem_closedStrip_iff.mp ζ.2).trans (le_abs_self d)
  have h1 : dist (Real.tanh ζ.1.re) (-1) ≤ 2 * Real.exp ζ.1.re := by
    rw [Real.dist_eq, tanh_eq_neg_one_add, show -1 + 2 / (Real.exp (-2 * ζ.1.re) + 1) - -1 =
      2 / (Real.exp (-2 * ζ.1.re) + 1) by ring, abs_of_pos (by positivity)]
    have hden : Real.exp (-2 * ζ.1.re) ≤ Real.exp (-2 * ζ.1.re) + 1 := by linarith
    calc 2 / (Real.exp (-2 * ζ.1.re) + 1) ≤ 2 / Real.exp (-2 * ζ.1.re) :=
          div_le_div_of_nonneg_left zero_le_two (Real.exp_pos _) hden
      _ = 2 * Real.exp (2 * ζ.1.re) := by rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
      _ ≤ 2 * Real.exp ζ.1.re := by gcongr; linarith
  have h2 : dist ((Real.cosh ζ.1.re)⁻¹ * ζ.1.im) 0 ≤ 2 * |d| * Real.exp ζ.1.re := by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    have hc : Real.exp (-ζ.1.re) / 2 ≤ Real.cosh ζ.1.re := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos ζ.1.re]
    have hci : (Real.cosh ζ.1.re)⁻¹ ≤ 2 * Real.exp ζ.1.re := by
      rw [inv_le_comm₀ (Real.cosh_pos _) (by positivity)]
      calc (2 * Real.exp ζ.1.re)⁻¹ = Real.exp (-ζ.1.re) / 2 := by
            rw [mul_inv, Real.exp_neg]; ring
        _ ≤ Real.cosh ζ.1.re := hc
    calc (Real.cosh ζ.1.re)⁻¹ * |ζ.1.im| ≤ (2 * Real.exp ζ.1.re) * |d| :=
          mul_le_mul hci hd_le (abs_nonneg _) (by positivity)
      _ = 2 * |d| * Real.exp ζ.1.re := by ring
  exact max_le (h1.trans (by nlinarith [Real.exp_pos ζ.1.re, abs_nonneg d]))
    (h2.trans (by nlinarith [Real.exp_pos ζ.1.re]))

theorem dist_stripPt_right_le {d : ℝ} {ζ : Quadrature.closedStrip d} (hre : 0 ≤ ζ.1.re) :
    dist (stripPt d ζ) .right ≤ (2 * (1 + |d|)) * Real.exp (-ζ.1.re) := by
  change dist (stripEmbed d (.pt ζ)) (stripEmbed d .right) ≤ _
  rw [Prod.dist_eq]
  have hd_le : |ζ.1.im| ≤ |d| := (Quadrature.mem_closedStrip_iff.mp ζ.2).trans (le_abs_self d)
  have h1 : dist (Real.tanh ζ.1.re) 1 ≤ 2 * Real.exp (-ζ.1.re) := by
    rw [Real.dist_eq, tanh_eq_one_sub, show 1 - 2 / (Real.exp (2 * ζ.1.re) + 1) - 1 =
      -(2 / (Real.exp (2 * ζ.1.re) + 1)) by ring, abs_neg, abs_of_pos (by positivity)]
    calc 2 / (Real.exp (2 * ζ.1.re) + 1) ≤ 2 / Real.exp (2 * ζ.1.re) :=
          div_le_div_of_nonneg_left zero_le_two (Real.exp_pos _) (by linarith)
      _ = 2 * Real.exp (-2 * ζ.1.re) := by rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
      _ ≤ 2 * Real.exp (-ζ.1.re) := by gcongr; linarith
  have h2 : dist ((Real.cosh ζ.1.re)⁻¹ * ζ.1.im) 0 ≤ 2 * |d| * Real.exp (-ζ.1.re) := by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
    have hc : Real.exp ζ.1.re / 2 ≤ Real.cosh ζ.1.re := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-ζ.1.re)]
    have hci : (Real.cosh ζ.1.re)⁻¹ ≤ 2 * Real.exp (-ζ.1.re) := by
      rw [inv_le_comm₀ (Real.cosh_pos _) (by positivity)]
      calc (2 * Real.exp (-ζ.1.re))⁻¹ = Real.exp ζ.1.re / 2 := by
            rw [mul_inv, ← Real.exp_neg, neg_neg]; ring
        _ ≤ Real.cosh ζ.1.re := hc
    calc (Real.cosh ζ.1.re)⁻¹ * |ζ.1.im| ≤ (2 * Real.exp (-ζ.1.re)) * |d| :=
          mul_le_mul hci hd_le (abs_nonneg _) (by positivity)
      _ = 2 * |d| * Real.exp (-ζ.1.re) := by ring
  exact max_le (h1.trans (by nlinarith [Real.exp_pos (-ζ.1.re), abs_nonneg d]))
    (h2.trans (by nlinarith [Real.exp_pos (-ζ.1.re)]))

/-- `Continuous F` on `StripClosure d` in terms of `F ∘ stripPt d` and uniform horizontal limits
as `ζ.re → ±∞`. -/
theorem continuous_stripClosure_iff {d : ℝ} {F : StripClosure d → ℂ} :
    Continuous F ↔
      Continuous (fun ζ : Quadrature.closedStrip d ↦ F (stripPt d ζ)) ∧
        (∀ ε > 0, ∃ R : ℝ, ∀ ζ : Quadrature.closedStrip d, ζ.1.re ≤ -R →
          ‖F (stripPt d ζ) - F .left‖ < ε) ∧
        (∀ ε > 0, ∃ R : ℝ, ∀ ζ : Quadrature.closedStrip d, R ≤ ζ.1.re →
          ‖F (stripPt d ζ) - F .right‖ < ε) := by
  refine ⟨fun hF ↦ ⟨hF.comp (continuous_stripPt d), fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩, ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hF .left ε hε
    let M : ℝ := 2 * (1 + |d|)
    have hM : 0 < M := by dsimp [M]; positivity
    let R : ℝ := max 0 (-Real.log (δ / (2 * M)))
    refine ⟨R, fun ζ hζ ↦ ?_⟩
    have hre0 : ζ.1.re ≤ 0 :=
      hζ.trans (by dsimp [R]; linarith [le_max_left 0 (-Real.log (δ / (2 * M)))])
    have hlog_le : ζ.1.re ≤ Real.log (δ / (2 * M)) := by
      have h1 := le_max_right (0 : ℝ) (-Real.log (δ / (2 * M)))
      dsimp [R] at hζ; linarith
    have hexp_le : Real.exp ζ.1.re ≤ δ / (2 * M) :=
      (Real.exp_le_exp.mpr hlog_le).trans_eq (Real.exp_log (div_pos hδ (by positivity)))
    have hdist : dist (stripPt d ζ) .left < δ := by
      refine (dist_stripPt_left_le hre0).trans_lt ?_
      calc M * Real.exp ζ.1.re ≤ M * (δ / (2 * M)) := mul_le_mul_of_nonneg_left hexp_le hM.le
        _ = δ / 2 := by field_simp [hM.ne']
        _ < δ := half_lt_self hδ
    simpa [dist_eq_norm] using hball (stripPt d ζ) hdist
  · obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hF .right ε hε
    let M : ℝ := 2 * (1 + |d|)
    have hM : 0 < M := by dsimp [M]; positivity
    let R : ℝ := max 0 (-Real.log (δ / (2 * M)))
    refine ⟨R, fun ζ hζ ↦ ?_⟩
    have hre0 : 0 ≤ ζ.1.re := (le_max_left 0 (-Real.log (δ / (2 * M)))).trans hζ
    have hlog_le : -ζ.1.re ≤ Real.log (δ / (2 * M)) := by
      have h1 := le_max_right (0 : ℝ) (-Real.log (δ / (2 * M)))
      dsimp [R] at hζ; linarith
    have hexp_le : Real.exp (-ζ.1.re) ≤ δ / (2 * M) :=
      (Real.exp_le_exp.mpr hlog_le).trans_eq (Real.exp_log (div_pos hδ (by positivity)))
    have hdist : dist (stripPt d ζ) .right < δ := by
      refine (dist_stripPt_right_le hre0).trans_lt ?_
      calc M * Real.exp (-ζ.1.re) ≤ M * (δ / (2 * M)) :=
            mul_le_mul_of_nonneg_left hexp_le hM.le
        _ = δ / 2 := by field_simp [hM.ne']
        _ < δ := half_lt_self hδ
    simpa [dist_eq_norm] using hball (stripPt d ζ) hdist
  · rintro ⟨hcont, hL, hR⟩
    rw [Metric.continuous_iff]
    intro p₀ ε hε
    cases p₀ with
    | left =>
      obtain ⟨R, hRb⟩ := hL ε hε
      let R₀ := max R 0
      let δ := min 1 (Real.tanh (-R₀) + 1)
      have hδ : 0 < δ := lt_min zero_lt_one (by linarith [(abs_lt.mp (abs_tanh_lt_one (-R₀))).1])
      refine ⟨δ, hδ, fun p hp ↦ ?_⟩
      cases p with
      | left => simpa using hε
      | right =>
        exfalso
        have h2 : (2 : ℝ) ≤ dist (StripClosure.right : StripClosure d) .left := by
          change 2 ≤ dist (stripEmbed d .right) (stripEmbed d .left)
          calc (2 : ℝ) = dist (1 : ℝ) (-1) := by rw [Real.dist_eq]; norm_num
            _ ≤ dist (stripEmbed d .right) (stripEmbed d .left) := le_max_left _ _
        linarith [hp.trans_le (min_le_left _ _)]
      | pt ζ =>
        have h1 : dist (Real.tanh ζ.1.re) (-1) < Real.tanh (-R₀) + 1 := by
          have hle : dist (Real.tanh ζ.1.re) (-1) ≤ dist (StripClosure.pt ζ) .left :=
            le_max_left _ _
          exact hle.trans_lt (hp.trans_le (min_le_right _ _))
        rw [Real.dist_eq, sub_neg_eq_add,
          abs_of_pos (by linarith [(abs_lt.mp (abs_tanh_lt_one ζ.1.re)).1])] at h1
        have hre : ζ.1.re < -R := by
          have ht : Real.tanh ζ.1.re < Real.tanh (-R₀) := by linarith
          exact (strictMono_tanh.lt_iff_lt.mp ht).trans_le
            (by dsimp [R₀]; linarith [le_max_left R 0])
        simpa [dist_eq_norm, stripPt] using hRb ζ hre.le
    | right =>
      obtain ⟨R, hRb⟩ := hR ε hε
      let R₀ := max R 0
      let δ := min 1 (1 - Real.tanh R₀)
      have hδ : 0 < δ := lt_min zero_lt_one (by linarith [(abs_lt.mp (abs_tanh_lt_one R₀)).2])
      refine ⟨δ, hδ, fun p hp ↦ ?_⟩
      cases p with
      | left =>
        exfalso
        have h2 : (2 : ℝ) ≤ dist (StripClosure.left : StripClosure d) .right := by
          change 2 ≤ dist (stripEmbed d .left) (stripEmbed d .right)
          calc (2 : ℝ) = dist (-1 : ℝ) 1 := by rw [Real.dist_eq]; norm_num
            _ ≤ dist (stripEmbed d .left) (stripEmbed d .right) := le_max_left _ _
        linarith [hp.trans_le (min_le_left _ _)]
      | right => simpa using hε
      | pt ζ =>
        have h1 : dist (Real.tanh ζ.1.re) 1 < 1 - Real.tanh R₀ := by
          have hle : dist (Real.tanh ζ.1.re) 1 ≤ dist (StripClosure.pt ζ) .right :=
            le_max_left _ _
          exact hle.trans_lt (hp.trans_le (min_le_right _ _))
        rw [Real.dist_eq, abs_of_neg (by linarith [(abs_lt.mp (abs_tanh_lt_one ζ.1.re)).2])] at h1
        have hre : R < ζ.1.re := by
          have ht : Real.tanh R₀ < Real.tanh ζ.1.re := by linarith
          exact (le_max_left R 0).trans_lt (strictMono_tanh.lt_iff_lt.mp ht)
        simpa [dist_eq_norm, stripPt] using hRb ζ hre.le
    | pt ζ₀ =>
      obtain ⟨δ₁, hδ₁, hpt⟩ := Metric.continuous_iff.mp hcont ζ₀ ε hε
      have hp0_mem : stripEmbed d (.pt ζ₀) ∈ {q : ℝ × ℝ | -1 < q.1 ∧ q.1 < 1} :=
        abs_lt.mp (abs_tanh_lt_one ζ₀.1.re)
      have hopen : IsOpen {q : ℝ × ℝ | -1 < q.1 ∧ q.1 < 1} :=
        (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const)
      have hinv_cont := continuousOn_stripEmbed_inv.continuousAt (hopen.mem_nhds hp0_mem)
      obtain ⟨δ₂, hδ₂, hinv_ball⟩ := Metric.continuousAt_iff.mp hinv_cont δ₁ hδ₁
      let r : ℝ := (1 - |Real.tanh ζ₀.1.re|) / 2
      have hr : 0 < r := half_pos (sub_pos.mpr (abs_tanh_lt_one ζ₀.1.re))
      refine ⟨min r δ₂, lt_min hr hδ₂, fun p hp ↦ ?_⟩
      cases p with
      | left =>
        exfalso
        have hle : dist (-1 : ℝ) (Real.tanh ζ₀.1.re) ≤
          dist (StripClosure.left : StripClosure d)
            (.pt ζ₀) := le_max_left _ _
        have habs : |-1 - Real.tanh ζ₀.1.re| = 1 + Real.tanh ζ₀.1.re := by
          have hneg : -1 - Real.tanh ζ₀.1.re < 0 := by
            linarith [(abs_lt.mp (abs_tanh_lt_one ζ₀.1.re)).1]
          rw [abs_of_neg hneg]; ring
        have hge : 1 - |Real.tanh ζ₀.1.re| ≤ dist (-1 : ℝ) (Real.tanh ζ₀.1.re) := by
          rw [Real.dist_eq, habs]; linarith [neg_abs_le (Real.tanh ζ₀.1.re)]
        have hlt_r : dist (StripClosure.left : StripClosure d) (.pt ζ₀) <
            (1 - |Real.tanh ζ₀.1.re|) / 2 := hp.trans_le (min_le_left _ _)
        linarith [sub_pos.mpr (abs_tanh_lt_one ζ₀.1.re)]
      | right =>
        exfalso
        have hle : dist (1 : ℝ) (Real.tanh ζ₀.1.re) ≤
          dist (StripClosure.right : StripClosure d)
            (.pt ζ₀) := le_max_left _ _
        have habs : |1 - Real.tanh ζ₀.1.re| = 1 - Real.tanh ζ₀.1.re :=
          abs_of_pos (by linarith [(abs_lt.mp (abs_tanh_lt_one ζ₀.1.re)).2])
        have hge : 1 - |Real.tanh ζ₀.1.re| ≤ dist (1 : ℝ) (Real.tanh ζ₀.1.re) := by
          rw [Real.dist_eq, habs]; linarith [le_abs_self (Real.tanh ζ₀.1.re)]
        have hlt_r : dist (StripClosure.right : StripClosure d) (.pt ζ₀) <
            (1 - |Real.tanh ζ₀.1.re|) / 2 := hp.trans_le (min_le_left _ _)
        linarith [sub_pos.mpr (abs_tanh_lt_one ζ₀.1.re)]
      | pt ζ =>
        have hdist_emb : dist (stripEmbed d (.pt ζ)) (stripEmbed d (.pt ζ₀)) < δ₂ :=
          hp.trans_le (min_le_right _ _)
        have hζ_dist : dist ζ ζ₀ < δ₁ := by
          change dist ζ.1 ζ₀.1 < δ₁
          rw [← stripEmbed_inv_apply ζ, ← stripEmbed_inv_apply ζ₀]
          exact hinv_ball hdist_emb
        exact hpt ζ hζ_dist

/-! ### 2. `IsMemStripHC` and the Banach Space `StripHCSpace` -/

/-- Evaluation of `F : StripClosure d → ℂ` on `ℂ` via `stripPt d`, returning `0` outside
`Quadrature.closedStrip d`. -/
noncomputable def stripEval {d : ℝ} (F : StripClosure d → ℂ) (ζ : ℂ) : ℂ := by
  classical exact if hζ : ζ ∈ Quadrature.closedStrip d then F (.pt ⟨ζ, hζ⟩) else 0

@[simp] theorem stripEval_pt {d : ℝ} (F : StripClosure d → ℂ) (ζ : Quadrature.closedStrip d) :
    stripEval F ζ.1 = F (.pt ζ) := by unfold stripEval; simp [ζ.2]

theorem stripEval_of_mem {d : ℝ} (F : StripClosure d → ℂ) {ζ : ℂ}
    (hζ : ζ ∈ Quadrature.closedStrip d) : stripEval F ζ = F (.pt ⟨ζ, hζ⟩) := by
  unfold stripEval; simp [hζ]

@[simp] theorem stripEval_of_notMem {d : ℝ} (F : StripClosure d → ℂ) {ζ : ℂ}
    (hζ : ζ ∉ Quadrature.closedStrip d) : stripEval F ζ = 0 := by unfold stripEval; simp [hζ]

@[simp] theorem stripEval_zero (d : ℝ) (ζ : ℂ) : stripEval (0 : StripClosure d → ℂ) ζ = 0 := by
  by_cases h : ζ ∈ Quadrature.closedStrip d <;> simp [stripEval_of_mem, h]

@[simp] theorem stripEval_add {d : ℝ} (F G : StripClosure d → ℂ) (ζ : ℂ) :
    stripEval (F + G) ζ = stripEval F ζ + stripEval G ζ := by
  by_cases h : ζ ∈ Quadrature.closedStrip d <;> simp [stripEval_of_mem, h]

@[simp] theorem stripEval_sub {d : ℝ} (F G : StripClosure d → ℂ) (ζ : ℂ) :
    stripEval (F - G) ζ = stripEval F ζ - stripEval G ζ := by
  by_cases h : ζ ∈ Quadrature.closedStrip d <;> simp [stripEval_of_mem, h]

@[simp] theorem stripEval_neg {d : ℝ} (F : StripClosure d → ℂ) (ζ : ℂ) :
    stripEval (-F) ζ = -stripEval F ζ := by
  by_cases h : ζ ∈ Quadrature.closedStrip d <;> simp [stripEval_of_mem, h]

@[simp] theorem stripEval_smul {d : ℝ} (c : ℂ) (F : StripClosure d → ℂ) (ζ : ℂ) :
    stripEval (fun p ↦ c * F p) ζ = c * stripEval F ζ := by
  by_cases h : ζ ∈ Quadrature.closedStrip d <;> simp [stripEval_of_mem, h]

/-- Riemann-surface membership in $\mathbf{HC}(\psi^{\mathrm{DE}}(\mathscr{D}_d))$: `F` is
continuous on `StripClosure d` and `ζ ↦ F (pt ζ)` is complex differentiable on
`Quadrature.openStrip d`. -/
def IsMemStripHC (d : ℝ) (F : StripClosure d → ℂ) : Prop :=
  DifferentiableOn ℂ (stripEval F) (Quadrature.openStrip d) ∧ Continuous F

theorem IsMemStripHC.differentiableOn {d : ℝ} {F : StripClosure d → ℂ} (hF : IsMemStripHC d F) :
    DifferentiableOn ℂ (stripEval F) (Quadrature.openStrip d) := hF.1

theorem IsMemStripHC.continuous {d : ℝ} {F : StripClosure d → ℂ} (hF : IsMemStripHC d F) :
    Continuous F := hF.2

theorem IsMemStripHC.mk {d : ℝ} {F : StripClosure d → ℂ}
    (hd : DifferentiableOn ℂ (stripEval F) (Quadrature.openStrip d)) (hc : Continuous F) :
    IsMemStripHC d F :=
  ⟨hd, hc⟩

theorem isMemStripHC_iff {d : ℝ} {F : StripClosure d → ℂ} :
    IsMemStripHC d F ↔ DifferentiableOn ℂ (stripEval F) (Quadrature.openStrip d) ∧ Continuous F :=
  Iff.rfl

theorem IsMemStripHC.const (d : ℝ) (c : ℂ) : IsMemStripHC d (fun _ ↦ c) := by
  refine ⟨(differentiableOn_const c).congr fun ζ hζ ↦ ?_, continuous_const⟩
  exact stripEval_of_mem _ (Quadrature.openStrip_subset_closedStrip d hζ)

theorem IsMemStripHC.add {d : ℝ} {F G : StripClosure d → ℂ}
    (hF : IsMemStripHC d F) (hG : IsMemStripHC d G) : IsMemStripHC d (F + G) :=
  ⟨(hF.1.add hG.1).congr (fun ζ _ ↦ stripEval_add F G ζ), hF.2.add hG.2⟩

theorem IsMemStripHC.sub {d : ℝ} {F G : StripClosure d → ℂ}
    (hF : IsMemStripHC d F) (hG : IsMemStripHC d G) : IsMemStripHC d (F - G) :=
  ⟨(hF.1.sub hG.1).congr (fun ζ _ ↦ stripEval_sub F G ζ), hF.2.sub hG.2⟩

theorem IsMemStripHC.smul {d : ℝ} (c : ℂ) {F : StripClosure d → ℂ} (hF : IsMemStripHC d F) :
    IsMemStripHC d (fun p ↦ c * F p) :=
  ⟨((differentiableOn_const c).mul hF.1).congr (fun ζ _ ↦ stripEval_smul c F ζ),
    continuous_const.mul hF.2⟩

theorem IsMemStripHC.mul {d : ℝ} {F G : StripClosure d → ℂ}
    (hF : IsMemStripHC d F) (hG : IsMemStripHC d G) : IsMemStripHC d (fun p ↦ F p * G p) :=
  ⟨(hF.1.mul hG.1).congr (fun ζ hζ ↦ by
      have hc := Quadrature.openStrip_subset_closedStrip d hζ
      simp [stripEval_of_mem _ hc]), hF.2.mul hG.2⟩

/-- The `ℂ`-linear submodule of `StripClosure d →ᵇ ℂ` of functions holomorphic on
`Quadrature.openStrip d`. -/
noncomputable def stripHCSubmodule (d : ℝ) : Submodule ℂ (StripClosure d →ᵇ ℂ) where
  carrier := {F : StripClosure d →ᵇ ℂ | DifferentiableOn ℂ (stripEval F) (Quadrature.openStrip d)}
  zero_mem' := by
    change DifferentiableOn ℂ (stripEval (0 : StripClosure d →ᵇ ℂ)) (Quadrature.openStrip d)
    have h0 : stripEval (0 : StripClosure d →ᵇ ℂ) = 0 := by ext ζ; simp [stripEval_zero]
    rw [h0]; exact differentiableOn_const 0
  add_mem' {F G} hF hG := by
    change DifferentiableOn ℂ (stripEval (F + G)) (Quadrature.openStrip d)
    have hadd : stripEval (F + G) = fun ζ ↦ stripEval F ζ + stripEval G ζ := by
      ext ζ; exact stripEval_add (⇑F) (⇑G) ζ
    rw [hadd]; exact hF.add hG
  smul_mem' c {F} hF := by
    change DifferentiableOn ℂ (stripEval (c • F)) (Quadrature.openStrip d)
    have hsm : stripEval (c • F) = fun ζ ↦ c * stripEval F ζ := by
      ext ζ; exact stripEval_smul c (⇑F) ζ
    rw [hsm]; exact hF.const_mul c

theorem mem_stripHCSubmodule_iff {d : ℝ} {F : StripClosure d →ᵇ ℂ} :
    F ∈ stripHCSubmodule d ↔ DifferentiableOn ℂ (stripEval F) (Quadrature.openStrip d) := by rfl

/-- Closedness of `stripHCSubmodule d` in `StripClosure d →ᵇ ℂ` by Weierstrass locally uniform
convergence. -/
theorem isClosed_stripHCSubmodule (d : ℝ) :
    IsClosed (stripHCSubmodule d : Set (StripClosure d →ᵇ ℂ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro F f hF hf
  rw [SetLike.mem_coe, mem_stripHCSubmodule_iff]
  have hunif : TendstoUniformlyOn (fun n ζ ↦ stripEval (F n) ζ) (stripEval f) atTop
      (Quadrature.openStrip d) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hf) ε hε] with n hn ζ hζ
    have hc := Quadrature.openStrip_subset_closedStrip d hζ
    rw [stripEval_of_mem _ hc, stripEval_of_mem _ hc]
    exact (BoundedContinuousFunction.dist_coe_le_dist (StripClosure.pt ⟨ζ, hc⟩)).trans_lt
      (by simpa [dist_comm] using hn)
  exact hunif.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n ↦ mem_stripHCSubmodule_iff.mp (hF n))
    (Quadrature.isOpen_openStrip d)

/-- The Riemann-surface Banach space $\mathbf{HC}(\psi^{\mathrm{DE}}(\mathscr{D}_d))$ realized on
the two-point strip compactification `StripClosure d`. -/
abbrev StripHCSpace (d : ℝ) : Type := ↥(stripHCSubmodule d)

/-- Completeness of `StripHCSpace d` for any `d : ℝ`. -/
theorem completeSpace_stripHCSpace (d : ℝ) : CompleteSpace (StripHCSpace d) :=
  (isClosed_stripHCSubmodule d).completeSpace_coe

/-- Construct `u : StripHCSpace d` from `F : StripClosure d → ℂ` satisfying `IsMemStripHC d F`
(`0 < d`). -/
noncomputable def mkStripHCSpace {d : ℝ} (hd0 : 0 < d) {F : StripClosure d → ℂ}
    (hF : IsMemStripHC d F) : StripHCSpace d :=
  let _ : CompactSpace (StripClosure d) := compactSpace_stripClosure hd0
  ⟨BoundedContinuousFunction.mkOfCompact ⟨F, hF.continuous⟩, hF.differentiableOn⟩

@[simp] theorem mkStripHCSpace_apply {d : ℝ} (hd0 : 0 < d) {F : StripClosure d → ℂ}
    (hF : IsMemStripHC d F) (p : StripClosure d) :
    (mkStripHCSpace hd0 hF : StripClosure d →ᵇ ℂ) p = F p := by
  unfold mkStripHCSpace; rfl

theorem isMemStripHC_coe {d : ℝ} (u : StripHCSpace d) :
    IsMemStripHC d (⇑(u : StripClosure d →ᵇ ℂ)) :=
  ⟨u.2, (u : StripClosure d →ᵇ ℂ).continuous⟩

theorem norm_stripHCSpace_le_iff {d : ℝ} {u : StripHCSpace d} {M : ℝ} (hM : 0 ≤ M) :
    ‖u‖ ≤ M ↔ ∀ p : StripClosure d, ‖(u : StripClosure d →ᵇ ℂ) p‖ ≤ M :=
  BoundedContinuousFunction.norm_le hM

theorem norm_stripEval_le {d : ℝ} (u : StripHCSpace d) (ζ : ℂ) :
    ‖stripEval (⇑(u : StripClosure d →ᵇ ℂ)) ζ‖ ≤ ‖u‖ := by
  by_cases hζ : ζ ∈ Quadrature.closedStrip d
  · rw [stripEval_of_mem _ hζ]; exact (u : StripClosure d →ᵇ ℂ).norm_coe_le_norm _
  · simp [hζ]

theorem norm_mkStripHCSpace_le {d : ℝ} (hd0 : 0 < d) {F : StripClosure d → ℂ}
    (hF : IsMemStripHC d F) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ p : StripClosure d, ‖F p‖ ≤ M) :
    ‖mkStripHCSpace hd0 hF‖ ≤ M :=
  (norm_stripHCSpace_le_iff hM).mpr hbd

theorem stripHCSpace_ext {d : ℝ} {u v : StripHCSpace d}
    (h : ∀ p : StripClosure d, (u : StripClosure d →ᵇ ℂ) p = (v : StripClosure d →ᵇ ℂ) p) :
    u = v :=
  Subtype.ext (BoundedContinuousFunction.ext h)

@[simp] theorem stripEval_mkStripHCSpace {d : ℝ} (hd0 : 0 < d) {F : StripClosure d → ℂ}
    (hF : IsMemStripHC d F) (ζ : ℂ) :
    stripEval (⇑(mkStripHCSpace hd0 hF : StripClosure d →ᵇ ℂ)) ζ = stripEval F ζ := by
  rw [show ⇑(mkStripHCSpace hd0 hF : StripClosure d →ᵇ ℂ) = F from
    funext (mkStripHCSpace_apply hd0 hF)]

end Papers.arxiv_2503_11569
