module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirone Mallick, Gabriel Téllez, Frédéric
   van Wijland, "Weakly universal dynamical correlations between eigenvalues of large random
   matrices", arXiv:2511.05727 (v1), https://arxiv.org/abs/2511.05727. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05727.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# Appendix A: Equilibrium Resolvent Correlation via Contour Integration

Formalization of the equilibrium resolvent correlation calculation (`arXiv:2511.05727v1`):
hyperbolic uniformization, analyticity and diagonal limit of `eqResolventCorr`, exact residue
calculation and factor-of-2 repair, Abel–Chebyshev evaluation, and Stieltjes–Perron recovery.

## Source correspondence
* `mainNPB.tex` (v1, lines 279, 476–482, 711–757):
  Eqs. `eq:PerronStieltjes`, `eq:correl-resolv-eq`, and Appendix A (`app:corr`).
-/

public section
namespace Papers.arxiv_2511_05727
open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

/-! ### Section 1: Analyticity, symmetry, and hyperbolic equivalence of `eqResolventCorr` -/

/-- The outer Joukowsky inverse `joukowskyOuter` is analytic off `[-1, 1] ⊂ ℂ`. -/
theorem analyticOnNhd_joukowskyOuter :
    AnalyticOnNhd ℂ joukowskyOuter (Complex.ofReal '' Icc (-1 : ℝ) 1)ᶜ := by
  refine (analyticOnNhd_iff_differentiableOn
    (isCompact_Icc.image continuous_ofReal).isClosed.isOpen_compl).2 fun w₀ hw₀ ↦ ?_
  set u₀ := joukowskyOuter w₀
  have hu₀ : 1 < ‖u₀‖ := by simpa using one_lt_norm_joukowskyOuter_of_notMem_Icc one_pos hw₀
  have hj_d : HasStrictDerivAt joukowsky ((1 + -(u₀ ^ 2)⁻¹) / 2) u₀ := by
    rw [funext joukowsky_def]; exact ((hasStrictDerivAt_id u₀).add
      (hasStrictDerivAt_inv (norm_ne_zero_iff.mp (zero_lt_one.trans hu₀).ne'))).div_const 2
  have hd_ne : (1 + -(u₀ ^ 2)⁻¹) / 2 ≠ 0 := fun h0 ↦ by nlinarith [(by rw [← norm_pow,
    inv_eq_one.mp (by linear_combination -2 * h0 : (u₀ ^ 2)⁻¹ = 1), norm_one] : ‖u₀‖ ^ 2 = 1)]
  let g := hj_d.localInverse joukowsky ((1 + -(u₀ ^ 2)⁻¹) / 2) u₀ hd_ne
  have hg_d := joukowsky_joukowskyOuter w₀ ▸ hj_d.to_localInverse hd_ne
  refine (hg_d.hasDerivAt.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hg_d.hasDerivAt.continuousAt.norm.eventually (isOpen_Ioi.mem_nhds
    ((joukowsky_joukowskyOuter w₀ ▸ (hj_d.eventually_left_inverse hd_ne).self_of_nhds :
      g w₀ = u₀).symm ▸ hu₀)),
    joukowsky_joukowskyOuter w₀ ▸ hj_d.eventually_right_inverse hd_ne] with w h1 h2
  conv_lhs => rw [← h2]; exact joukowskyOuter_joukowsky h1

/-- `cutSqrt a` is analytic off `[-a, a]` when `0 < a`. -/
theorem analyticAt_cutSqrt {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Icc (-a) a) : AnalyticAt ℂ (cutSqrt a) z := by
  have hw : z / (a : ℂ) ∉ Complex.ofReal '' Icc (-1 : ℝ) 1 := fun ⟨t, ht, htz⟩ ↦
    hz ⟨a * t, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, by
      rw [ofReal_mul, htz, mul_div_cancel₀ _ (ofReal_ne_zero.mpr ha.ne')]⟩
  have hc := (analyticOnNhd_joukowskyOuter _ hw).comp (f := fun w ↦ w / (a : ℂ)) (by fun_prop)
  rw [funext (cutSqrt_def a)]
  exact (analyticAt_const.mul (hc.sub (hc.inv (joukowskyOuter_ne_zero _)))).div_const (c := 2)

/-- Symmetry of `eqResolventCorr` in `(z, z')`. -/
theorem eqResolventCorr_symm (β N a : ℝ) (z z' : ℂ) :
    eqResolventCorr β N a z z' = eqResolventCorr β N a z' z := by
  rw [eqResolventCorr_def, eqResolventCorr_def, mul_comm z z', mul_comm (cutSqrt a z),
    sub_sq_comm]

private lemma norm_exp_neg_lt_one {χ : ℂ} (hχ : 0 < χ.re) : ‖exp (-χ)‖ < 1 := by
  rw [norm_exp, neg_re]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hχ)
private lemma one_lt_norm_exp {χ : ℂ} (hχ : 0 < χ.re) : 1 < ‖exp χ‖ := by
  rw [norm_exp]; exact Real.one_lt_exp_iff.mpr hχ
private lemma sinh_ne_zero_of_re_pos {χ : ℂ} (hχ : 0 < χ.re) : sinh χ ≠ 0 := fun h0 ↦ by
  have hn := congrArg norm (sub_eq_zero.mp (by simpa [h0] using (two_sinh χ).symm))
  rw [norm_exp, norm_exp, neg_re] at hn; linarith [Real.exp_injective hn]
private lemma sinh_half_add_ne_zero {χ χ' : ℂ} (hχ : 0 < χ.re) (hχ' : 0 < χ'.re) :
    sinh ((χ + χ') / 2) ≠ 0 := sinh_ne_zero_of_re_pos (by rw [div_ofNat_re, add_re]; linarith)
private lemma sinh_eq_exp_inv (z : ℂ) : sinh z = (exp z - exp (-z)) / 2 := by
  linear_combination two_sinh z / 2

/-- Hyperbolic uniformization of `eqResolventCorr` to `eqResolventCorrAngle`. -/
theorem eqResolventCorr_cosh_eq_angle {β N a : ℝ} (ha : 0 < a) {χ χ' : ℂ}
    (hχ : 0 < χ.re) (hχ' : 0 < χ'.re) (hne : cosh χ ≠ cosh χ') :
    eqResolventCorr β N a ((a : ℂ) * cosh χ) ((a : ℂ) * cosh χ') =
      eqResolventCorrAngle β N a χ χ' := by
  have hdiff : cosh χ - cosh χ' = 2 * sinh ((χ + χ') / 2) * sinh ((χ - χ') / 2) := by
    rw [show χ = (χ + χ') / 2 + (χ - χ') / 2 by ring,
      show χ' = (χ + χ') / 2 - (χ - χ') / 2 by ring, cosh_add, cosh_sub]; ring
  have hid : 1 - cosh χ * cosh χ' + sinh χ * sinh χ' = -2 * sinh ((χ - χ') / 2) ^ 2 := by
    have hcs := cosh_sub χ χ'; rw [show χ - χ' = 2 * ((χ - χ') / 2) by ring, cosh_two_mul] at hcs
    linear_combination hcs - cosh_sq_sub_sinh_sq ((χ - χ') / 2)
  rw [eqResolventCorr_def, eqResolventCorrAngle_def, cutSqrt_cosh ha.ne' hχ,
    cutSqrt_cosh ha.ne' hχ']
  push_cast; (by_cases hβ : (β : ℂ) = 0; · simp [hβ]); (by_cases hN : (N : ℂ) = 0; · simp [hN])
  have hne' : (a : ℂ) * cosh χ - (a : ℂ) * cosh χ' ≠ 0 :=
    fun h0 ↦ hne (mul_left_cancel₀ (ofReal_ne_zero.mpr ha.ne') (sub_eq_zero.mp h0))
  field_simp [ofReal_ne_zero.mpr ha.ne', sinh_ne_zero_of_re_pos hχ,
    sinh_ne_zero_of_re_pos hχ', sinh_half_add_ne_zero hχ hχ', hne', hβ, hN]; rw [hid, hdiff]; ring

/-- Analyticity of `z ↦ eqResolventCorr β N a z z'` away from `[-a, a] ∪ {z'}`. -/
theorem analyticAt_eqResolventCorr (β N : ℝ) {a : ℝ} (ha : 0 < a) {z z' : ℂ}
    (hz : z ∉ Complex.ofReal '' Icc (-a) a) (hzz' : z ≠ z') :
    AnalyticAt ℂ (fun w ↦ eqResolventCorr β N a w z') z := by
  simp_rw [eqResolventCorr_def]; by_cases hcz' : cutSqrt a z' = 0; · simp [hcz', analyticAt_const]
  have hcut := analyticAt_cutSqrt ha hz
  exact (analyticAt_const.mul ((analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).add
    (hcut.mul analyticAt_const))).div ((hcut.mul analyticAt_const).mul
    ((analyticAt_id.sub analyticAt_const).pow 2)) (mul_ne_zero (mul_ne_zero
    (cutSqrt_ne_zero_of_notMem_Icc ha hz) hcz') (pow_ne_zero 2 (sub_ne_zero.mpr hzz')))

/-- Diagonal limit `z' → z` of `eqResolventCorr` off `[-a, a]`. -/
theorem tendsto_eqResolventCorr_diag (β N : ℝ) {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Icc (-a) a) :
    Tendsto (fun z' ↦ eqResolventCorr β N a z z') (𝓝[≠] z)
      (𝓝 (((2 * β * N ^ 2 : ℝ) : ℂ)⁻¹ * (a : ℂ) ^ 2 / (z ^ 2 - (a : ℂ) ^ 2) ^ 2)) := by
  have hcont := (analyticAt_cutSqrt ha hz).continuousAt
  have hcz := cutSqrt_ne_zero_of_notMem_Icc ha hz; have hsq := cutSqrt_sq ha.ne' z
  have hdeq : (a : ℂ) ^ 2 - z * z - cutSqrt a z * cutSqrt a z = -2 * cutSqrt a z ^ 2 := by
    linear_combination hsq
  have hd0 := hdeq ▸ mul_ne_zero (by norm_num) (pow_ne_zero 2 hcz)
  have ht : Tendsto (fun z' ↦ (a : ℂ) ^ 2 - z * z' - cutSqrt a z * cutSqrt a z') (𝓝 z) (𝓝 _) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)).sub
      (tendsto_const_nhds.mul hcont)
  convert (((tendsto_const_nhds (x := -((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (a : ℂ) ^ 2)).div
    ((tendsto_const_nhds.mul hcont).mul ht) (mul_ne_zero (mul_ne_zero hcz hcz) hd0)).mono_left
    nhdsWithin_le_nhds).congr' ?_ using 2
  · rw [hdeq, ← sq (cutSqrt a z), hsq]; push_cast; (by_cases hβ : (β : ℂ) = 0; · simp [hβ])
    (by_cases hN : (N : ℂ) = 0; · simp [hN]); field_simp [hβ, hN, hsq ▸ pow_ne_zero 2 hcz]
  · filter_upwards [(ht.mono_left nhdsWithin_le_nhds).eventually_ne hd0, self_mem_nhdsWithin]
      with z' hd hne; simp only [Pi.div_apply]
    by_cases hcz' : cutSqrt a z' = 0; · rw [eqResolventCorr_def, hcz']; simp
    rw [eqResolventCorr_def, mul_div_assoc, mul_div_assoc]; congr 1
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hcz hcz') hd) (mul_ne_zero (mul_ne_zero hcz hcz')
      (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hne))))]
    linear_combination (cutSqrt a z * cutSqrt a z') *
      (cutSqrt a z' ^ 2 * hsq + (z ^ 2 - (a : ℂ) ^ 2) * cutSqrt_sq ha.ne' z')

private lemma mul_cosh_notMem_Icc {a : ℝ} (ha : 0 < a) {χ : ℂ} (hχ : 0 < χ.re) :
    (a : ℂ) * cosh χ ∉ Complex.ofReal '' Icc (-a) a := by
  rintro ⟨t, ⟨ht1, ht2⟩, ht⟩
  have hm : joukowsky (exp χ) ∈ Complex.ofReal '' Icc (-1 : ℝ) 1 := ⟨t / a, ⟨(le_div_iff₀ ha).mpr
    (by linarith), (div_le_iff₀ ha).mpr (by linarith)⟩, by
    rw [show joukowsky (exp χ) = cosh χ by rw [joukowsky_def, ← exp_neg, ← two_cosh]; ring,
      ofReal_div, ht]; field_simp [ofReal_ne_zero.mpr ha.ne']⟩
  rcases (image_joukowsky_sphere_one ▸ hm) with ⟨u, hu, hu_eq⟩
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  rcases (joukowsky_eq_joukowsky_iff (norm_ne_zero_iff.mp (by rw [hu1]; norm_num))
    (exp_ne_zero χ)).mp hu_eq with rfl | hmul <;>
    [linarith [one_lt_norm_exp hχ]; nlinarith [one_lt_norm_exp hχ, hu1,
      show ‖u‖ * ‖exp χ‖ = 1 by rw [← norm_mul, hmul, norm_one]]]

/-- Diagonal limit at `z = a cosh χ` (`0 < χ.re`) recovers `eqResolventCorrAngle`. -/
theorem tendsto_eqResolventCorr_diag_cosh (β N : ℝ) {a : ℝ} (ha : 0 < a) {χ : ℂ}
    (hχ : 0 < χ.re) : Tendsto (fun z' ↦ eqResolventCorr β N a ((a : ℂ) * cosh χ) z')
      (𝓝[≠] ((a : ℂ) * cosh χ)) (𝓝 (eqResolventCorrAngle β N a χ χ)) := by
  convert tendsto_eqResolventCorr_diag β N ha (mul_cosh_notMem_Icc ha hχ) using 2
  rw [show ((a : ℂ) * cosh χ) ^ 2 - (a : ℂ) ^ 2 = (a : ℂ) ^ 2 * sinh χ ^ 2 by
      linear_combination (a : ℂ) ^ 2 * cosh_sq_sub_sinh_sq χ, eqResolventCorrAngle_def,
    show (χ + χ) / 2 = χ by ring]; push_cast
  (by_cases hβ : (β : ℂ) = 0; · simp [hβ]); (by_cases hN : (N : ℂ) = 0; · simp [hN])
  field_simp [ofReal_ne_zero.mpr ha.ne', sinh_ne_zero_of_re_pos hχ, hβ, hN]

/-! ### Section 2: Appendix A contour integrand, exact residues, and typo repair -/

/-- Rational contour integrand `h(u')` in the double circle integral representation. -/
noncomputable def appendixAContourIntegrand (χ χ' u u' : ℂ) : ℂ := u * u' *
  ((u ^ 2 + 1) * (u' ^ 2 + 1) - 4 * u * u') / ((u - u') ^ 2 * (u * u' - 1) ^ 2 *
    (u - exp χ) * (u - exp (-χ)) * (u' - exp χ') * (u' - exp (-χ')))
theorem appendixAContourIntegrand_def (χ χ' u u' : ℂ) : appendixAContourIntegrand χ χ' u u' =
    u * u' * ((u ^ 2 + 1) * (u' ^ 2 + 1) - 4 * u * u') / ((u - u') ^ 2 * (u * u' - 1) ^ 2 *
      (u - exp χ) * (u - exp (-χ)) * (u' - exp χ') * (u' - exp (-χ'))) := (rfl)
/-- Residue of `u' ↦ appendixAContourIntegrand χ χ' u u'` at `u' = u`. -/
noncomputable def appendixAResAtU (χ χ' u : ℂ) : ℂ := u * (1 - u ^ 2) /
  ((u - exp χ) * (u - exp (-χ)) * (u - exp χ') ^ 2 * (u - exp (-χ')) ^ 2)
theorem appendixAResAtU_def (χ χ' u : ℂ) : appendixAResAtU χ χ' u = u * (1 - u ^ 2) /
    ((u - exp χ) * (u - exp (-χ)) * (u - exp χ') ^ 2 * (u - exp (-χ')) ^ 2) := (rfl)
/-- Residue of `u' ↦ appendixAContourIntegrand χ χ' u u'` at `u' = exp χ'`. -/
noncomputable def appendixAResAtExp (χ χ' u : ℂ) : ℂ := (sinh χ')⁻¹ * (u * ((u ^ 2 + 1) *
  cosh χ' - 2 * u) / ((u - exp χ) * (u - exp (-χ)) * (u - exp χ') ^ 2 * (u - exp (-χ')) ^ 2))
theorem appendixAResAtExp_def (χ χ' u : ℂ) : appendixAResAtExp χ χ' u = (sinh χ')⁻¹ * (u *
    ((u ^ 2 + 1) * cosh χ' - 2 * u) / ((u - exp χ) * (u - exp (-χ)) *
      (u - exp χ') ^ 2 * (u - exp (-χ')) ^ 2)) := (rfl)
/-- Simplified inner-residue sum for `‖u‖ < 1` (with the corrected unit prefactor). -/
noncomputable def appendixAInnerResidueSum (χ χ' u : ℂ) : ℂ :=
  -(u * (1 + cosh χ' / sinh χ') / ((exp χ' - u) ^ 2 * (u - exp χ) * (u - exp (-χ))))
theorem appendixAInnerResidueSum_def (χ χ' u : ℂ) : appendixAInnerResidueSum χ χ' u =
    -(u * (1 + cosh χ' / sinh χ') / ((exp χ' - u) ^ 2 * (u - exp χ) * (u - exp (-χ)))) := (rfl)
/-- The true inner residue sum is `2` times the expression with an extra factor `2` in denom. -/
theorem appendixAInnerResidueSum_eq_two_mul_typo (χ χ' u : ℂ) :
    appendixAInnerResidueSum χ χ' u = 2 * -(u * (1 + cosh χ' / sinh χ') /
      (2 * (exp χ' - u) ^ 2 * (u - exp χ) * (u - exp (-χ)))) := by
  rw [appendixAInnerResidueSum_def, mul_neg, mul_div_assoc', mul_assoc 2, mul_assoc 2,
    mul_div_mul_left _ _ two_ne_zero]

private lemma sq_ne_one_of_norm_ne_one {u : ℂ} (h : ‖u‖ ≠ 1) : u ^ 2 ≠ 1 := fun h0 ↦ by
  rcases lt_or_gt_of_ne h <;> nlinarith [norm_nonneg u,
    (by rw [← norm_pow, h0, norm_one] : ‖u‖ ^ 2 = 1)]
private lemma exp_sub_exp_neg_sq (u v : ℂ) :
    (exp u - exp (-v)) ^ 2 = 4 * exp u * exp (-v) * sinh ((u + v) / 2) ^ 2 := by
  rw [show exp u - exp (-v) = 2 * exp ((u - v) / 2) * sinh ((u + v) / 2) by
    rw [sinh_eq_exp_inv]; ring_nf; rw [← exp_add, ← exp_add]; congr 2 <;> ring, mul_pow,
    mul_pow, ← exp_nat_mul]; simp only [Nat.cast_ofNat]
  rw [show (2 : ℂ) * ((u - v) / 2) = u + -v by ring, exp_add]; ring
private lemma cosh_sub_joukowsky_eq {u : ℂ} (hu : u ≠ 0) (χ : ℂ) :
    cosh χ - joukowsky u = -(u - exp χ) * (u - exp (-χ)) / (2 * u) := by
  rw [show cosh χ = (exp χ + exp (-χ)) / 2 by linear_combination two_cosh χ / 2,
    joukowsky_def, exp_neg]; field_simp [hu, exp_ne_zero χ]; ring
private lemma one_add_cosh_div_sinh {z : ℂ} (hz : sinh z ≠ 0) :
    1 + cosh z / sinh z = exp z / sinh z := by field_simp [hz]; rw [add_comm, cosh_add_sinh]
private lemma circleIntegral_div_eq_residue_sum {r : ℝ} (hr : 0 < r) (num den : ℂ → ℂ)
    (hnum : AnalyticOnNhd ℂ num (closedBall 0 r)) (hden : AnalyticOnNhd ℂ den (closedBall 0 r))
    (S : Finset ℂ) (hS : (S : Set ℂ) ⊆ ball 0 r) (hd : ∀ z ∈ closedBall (0 : ℂ) r, z ∉ S →
      den z ≠ 0) : (∮ z in C(0, r), num z / den z) =
      2 * Real.pi * I * ∑ s ∈ S, TauCeti.Contour.residue (fun z ↦ num z / den z) s :=
  TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hr S
    (hnum.meromorphicOn.div hden.meromorphicOn) hS fun z hz hn ↦ by_contra fun hzS ↦
      ((hnum z hz).div (hden z hz) (hd z hz hzS)).meromorphicOrderAt_nonneg.not_gt hn
private lemma residue_div_mul_sub {P Q : ℂ → ℂ} {c : ℂ} (hP : AnalyticAt ℂ P c)
    (hQ : AnalyticAt ℂ Q c) (hQc : Q c ≠ 0) :
    TauCeti.Contour.residue (fun u ↦ P u / (Q u * (u - c))) c = P c / Q c := by
  simpa [div_div] using TauCeti.Contour.residue_div_sub_pow_of_analyticAt (hP.div hQ hQc) 0
private lemma circleIntegral_simple_pole {r : ℝ} (hr : 0 < r) {c : ℂ} (hc : ‖c‖ < r)
    {P Q : ℂ → ℂ} (hP : AnalyticOnNhd ℂ P (closedBall 0 r))
    (hQ : AnalyticOnNhd ℂ Q (closedBall 0 r)) (hQ0 : ∀ z ∈ closedBall (0 : ℂ) r, Q z ≠ 0) :
    (∮ u in C(0, r), P u / (Q u * (u - c))) = 2 * Real.pi * I * (P c / Q c) := by
  have hcB := ball_subset_closedBall (mem_ball_zero_iff.mpr hc)
  simpa [residue_div_mul_sub (hP c hcB) (hQ c hcB) (hQ0 c hcB)] using
    circleIntegral_div_eq_residue_sum hr P (fun u ↦ Q u * (u - c)) hP
      (fun z hz ↦ (hQ z hz).mul (analyticAt_id.sub analyticAt_const)) {c} (by simpa)
      fun z hz hzS ↦ mul_ne_zero (hQ0 z hz) (sub_ne_zero.mpr (by simpa using hzS))
private lemma mul_exp_sub_one_ne_zero {u z : ℂ} (h : u ≠ exp (-z)) : u * exp z - 1 ≠ 0 :=
  fun h0 ↦ h (by rw [exp_neg]; exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h0))

/-- Equivalence of trigonometric/Joukowsky kernel and `-4 u u' appendixAContourIntegrand`. -/
theorem trig_integrand_eq_appendixAContourIntegrand {χ χ' u u' : ℂ} (hu0 : u ≠ 0) (hu'0 : u' ≠ 0)
    (huu' : u ≠ u') (hprod : u * u' ≠ 1) (h1 : u ≠ exp χ) (h2 : u ≠ exp (-χ))
    (h3 : u' ≠ exp χ') (h4 : u' ≠ exp (-χ')) :
    (1 - joukowsky u * joukowsky u') / ((cosh χ - joukowsky u) * (cosh χ' - joukowsky u') *
        (joukowsky u - joukowsky u') ^ 2) =
      4 * (-u * u' * appendixAContourIntegrand χ χ' u u') := by
  rw [appendixAContourIntegrand_def, cosh_sub_joukowsky_eq hu0 χ, cosh_sub_joukowsky_eq hu'0 χ',
    show joukowsky u - joukowsky u' = (u - u') * (u * u' - 1) / (2 * u * u') by
      rw [joukowsky_def, joukowsky_def]; field_simp [hu0, hu'0]; ring,
    joukowsky_def, joukowsky_def]
  field_simp [hu0, hu'0, sub_ne_zero.mpr huu', sub_ne_zero.mpr hprod, sub_ne_zero.mpr h1,
    sub_ne_zero.mpr h2, sub_ne_zero.mpr h3, sub_ne_zero.mpr h4]; ring

/-- Residue of `u' ↦ appendixAContourIntegrand χ χ' u u'` at `u' = u`. -/
theorem residue_appendixAContourIntegrand_self {χ χ' u : ℂ} (hu_sq : u ^ 2 ≠ 1)
    (h1 : u ≠ exp χ) (h2 : u ≠ exp (-χ)) (h3 : u ≠ exp χ') (h4 : u ≠ exp (-χ')) :
    TauCeti.Contour.residue (fun u' ↦ appendixAContourIntegrand χ χ' u u') u =
      appendixAResAtU χ χ' u := by
  let N : ℂ → ℂ := fun u' ↦ u * u' * ((u ^ 2 + 1) * (u' ^ 2 + 1) - 4 * u * u')
  let Q : ℂ → ℂ := fun u' ↦ (u * u' - 1) ^ 2 * (u' - exp χ') * (u' - exp (-χ'))
  have dsq : u * u - 1 ≠ 0 := fun h0 ↦ hu_sq (by linear_combination h0)
  have hQ0 : Q u ≠ 0 := by dsimp [Q]; simp [dsq, sub_ne_zero.mpr h3, sub_ne_zero.mpr h4]
  have hNd := ((hasDerivAt_id' u).const_mul u).mul ((((hasDerivAt_pow 2 u).add_const 1).const_mul
    (u ^ 2 + 1)).sub ((hasDerivAt_id' u).const_mul (4 * u)))
  have hQd := ((((((hasDerivAt_id' u).const_mul u).sub_const 1).pow 2).mul
    ((hasDerivAt_id' u).sub_const (exp χ'))).mul ((hasDerivAt_id' u).sub_const (exp (-χ'))))
  have hrw : (fun u' ↦ appendixAContourIntegrand χ χ' u u') = fun u' ↦
      ((u - exp χ) * (u - exp (-χ)))⁻¹ * ((N / Q) u' / (u' - u) ^ (1 + 1)) := funext fun u' ↦ by
    rw [appendixAContourIntegrand_def]; dsimp [N, Q]
    rw [div_div, inv_mul_eq_div, div_div]; congr 1; ring
  rw [hrw, TauCeti.Contour.residue_const_mul, TauCeti.Contour.residue_div_sub_pow_of_analyticAt
      ((by dsimp [N]; fun_prop : AnalyticAt ℂ N u).div (by dsimp [Q]; fun_prop) hQ0) 1,
    Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one,
    show deriv (N / Q) u = _ from (hNd.div hQd hQ0).deriv, appendixAResAtU_def]; dsimp [N, Q]
  simp only [mul_one, pow_one]; field_simp [sub_ne_zero.mpr h1, sub_ne_zero.mpr h2,
    sub_ne_zero.mpr h3, sub_ne_zero.mpr h4, dsq]
  linear_combination (u ^ 7 - 3 * u ^ 5 + 3 * u ^ 3 - u) *
    (by rw [← exp_add, add_neg_cancel, exp_zero] : exp χ' * exp (-χ') = 1)

/-- Residue of `u' ↦ appendixAContourIntegrand χ χ' u u'` at `u' = u⁻¹`. -/
theorem residue_appendixAContourIntegrand_inv {χ χ' u : ℂ} (hu0 : u ≠ 0) (hu_sq : u ^ 2 ≠ 1)
    (h1 : u ≠ exp χ) (h2 : u ≠ exp (-χ)) (h3 : u ≠ exp χ') (h4 : u ≠ exp (-χ')) :
    TauCeti.Contour.residue (fun u' ↦ appendixAContourIntegrand χ χ' u u') u⁻¹ =
      -appendixAResAtU χ χ' u := by
  have hex := exp_ne_zero χ; have hex' := exp_ne_zero χ'
  have hni {w : ℂ} (hw : u ≠ w⁻¹) : u⁻¹ ≠ w := fun h0 ↦ hw (by rw [← h0, inv_inv])
  have hrw : (fun u' ↦ appendixAContourIntegrand χ χ' u u') =
      fun u' ↦ u ^ (-2 : ℤ) * appendixAContourIntegrand χ χ' u⁻¹ u' := funext fun u' ↦ by
    rw [appendixAContourIntegrand_def, appendixAContourIntegrand_def, mul_div_assoc']
    conv_rhs => rw [← mul_div_mul_right _ _ (pow_ne_zero 6 hu0)]
    congr 1 <;> [rw [zpow_neg, zpow_two]; rw [exp_neg]] <;> field_simp [hu0, hex] <;> ring
  rw [hrw, TauCeti.Contour.residue_const_mul, residue_appendixAContourIntegrand_self
      (fun h0 ↦ hu_sq (by rwa [inv_pow, inv_eq_one] at h0)) (hni (exp_neg χ ▸ h2))
      (hni (by simpa [exp_neg] using h1)) (hni (exp_neg χ' ▸ h4))
      (hni (by simpa [exp_neg] using h3)), appendixAResAtU_def, appendixAResAtU_def, zpow_neg,
    zpow_two, exp_neg, exp_neg]
  have h_ie (w : ℂ) (hw : w ≠ 0) : u⁻¹ - w⁻¹ = -(u - w) / (u * w) := by field_simp [hu0, hw]; ring
  have h_se (w : ℂ) (hw : w ≠ 0) : u - w⁻¹ = (u * w - 1) / w := by field_simp [hw]
  have h_is (w : ℂ) : u⁻¹ - w = -(u * w - 1) / u := by field_simp [hu0]; ring
  rw [h_is (exp χ), h_is (exp χ'), h_ie (exp χ) hex, h_ie (exp χ') hex', h_se (exp χ) hex,
    h_se (exp χ') hex']; field_simp [hu0, hex, hex', sub_ne_zero.mpr h1, sub_ne_zero.mpr h3,
    mul_exp_sub_one_ne_zero h2, mul_exp_sub_one_ne_zero h4]; ring

private lemma res_exp_aux {χ χ' u : ℂ} (hsh : sinh χ' ≠ 0) (h1 : u ≠ exp χ) (h2 : u ≠ exp (-χ))
    (h3 : u ≠ exp χ') (h4 : u ≠ exp (-χ')) :
    TauCeti.Contour.residue (fun u' ↦ appendixAContourIntegrand χ χ' u u') (exp χ') =
      appendixAResAtExp χ χ' u := by
  have hde : exp χ' - exp (-χ') ≠ 0 := by rw [← two_sinh χ']; exact mul_ne_zero two_ne_zero hsh
  have hp := mul_exp_sub_one_ne_zero h4; have he := exp_ne_zero χ'
  let P : ℂ → ℂ := fun u' ↦ u * u' * ((u ^ 2 + 1) * (u' ^ 2 + 1) - 4 * u * u')
  let Q : ℂ → ℂ := fun u' ↦
    (u - u') ^ 2 * (u * u' - 1) ^ 2 * (u - exp χ) * (u - exp (-χ)) * (u' - exp (-χ'))
  have hrw : (fun u' ↦ appendixAContourIntegrand χ χ' u u') =
      fun u' ↦ P u' / (Q u' * (u' - exp χ')) := funext fun u' ↦ by
    rw [appendixAContourIntegrand_def]; dsimp [P, Q]; ring
  rw [hrw, residue_div_mul_sub (P := P) (Q := Q) (by dsimp [P]; fun_prop) (by dsimp [Q]; fun_prop)
      (by dsimp [Q]; simp [sub_ne_zero, h1, h2, h3, hp, hde]), appendixAResAtExp_def,
    show cosh χ' = (exp χ' + exp (-χ')) / 2 by linear_combination two_cosh χ' / 2,
    sinh_eq_exp_inv χ']; dsimp [P, Q]; simp_rw [exp_neg]
  field_simp [he, (fun h0 ↦ hde (by rw [exp_neg]; field_simp [he]; linear_combination h0) :
    exp χ' ^ 2 - 1 ≠ 0), sub_ne_zero.mpr h3, hp, sub_ne_zero.mpr h1, sub_ne_zero.mpr h2]; ring
/-- Residue of `u' ↦ appendixAContourIntegrand χ χ' u u'` at `u' = exp χ'`. -/
theorem residue_appendixAContourIntegrand_exp {χ χ' u : ℂ} (hχ' : 0 < χ'.re) (h1 : u ≠ exp χ)
    (h2 : u ≠ exp (-χ)) (h3 : u ≠ exp χ') (h4 : u ≠ exp (-χ')) :
    TauCeti.Contour.residue (fun u' ↦ appendixAContourIntegrand χ χ' u u') (exp χ') =
      appendixAResAtExp χ χ' u := res_exp_aux (sinh_ne_zero_of_re_pos hχ') h1 h2 h3 h4
/-- Residue of `u' ↦ appendixAContourIntegrand χ χ' u u'` at `u' = exp (-χ')`. -/
theorem residue_appendixAContourIntegrand_exp_neg {χ χ' u : ℂ} (hχ' : 0 < χ'.re)
    (h1 : u ≠ exp χ) (h2 : u ≠ exp (-χ)) (h3 : u ≠ exp χ') (h4 : u ≠ exp (-χ')) :
    TauCeti.Contour.residue (fun u' ↦ appendixAContourIntegrand χ χ' u u') (exp (-χ')) =
      -appendixAResAtExp χ χ' u := by
  have hrw : (fun u' ↦ appendixAContourIntegrand χ χ' u u') =
      fun u' ↦ appendixAContourIntegrand χ (-χ') u u' := funext fun u' ↦ by
    simp only [appendixAContourIntegrand_def, neg_neg]; ring
  rw [hrw, res_exp_aux (by simpa [sinh_neg] using neg_ne_zero.mpr (sinh_ne_zero_of_re_pos hχ'))
      h1 h2 (by simpa using h4) (by simpa using h3), appendixAResAtExp_def, appendixAResAtExp_def,
    sinh_neg, cosh_neg, neg_neg]; ring

/-- Inner contour integral over `sphere 0 1` for `‖u‖ < 1`. -/
theorem circleIntegral_appendixAContourIntegrand_inner {χ χ' u : ℂ} (hχ' : 0 < χ'.re)
    (hu_lt : ‖u‖ < 1) (h1 : u ≠ exp χ) (h2 : u ≠ exp (-χ)) (h4 : u ≠ exp (-χ')) :
    (∮ u' in C(0, 1), appendixAContourIntegrand χ χ' u u') =
      2 * Real.pi * I * appendixAInnerResidueSum χ χ' u := by
  have h3 : u ≠ exp χ' := fun h ↦ by linarith [h ▸ hu_lt, one_lt_norm_exp hχ']
  have hsh' := sinh_ne_zero_of_re_pos hχ'; have hres := circleIntegral_div_eq_residue_sum one_pos
    (fun u' ↦ u * u' * ((u ^ 2 + 1) * (u' ^ 2 + 1) - 4 * u * u'))
    (fun u' ↦ (u - u') ^ 2 * (u * u' - 1) ^ 2 * (u - exp χ) * (u - exp (-χ)) *
      (u' - exp χ') * (u' - exp (-χ'))) (by fun_prop) (by fun_prop) {u, exp (-χ')}
    (by simp [Set.insert_subset_iff, hu_lt, norm_exp_neg_lt_one hχ']) fun z hz hzS h0 ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzS
      simp only [mul_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true,
        sub_eq_zero, h1, h2, Ne.symm hzS.1, hzS.2, or_false, false_or] at h0
      rcases h0 with h0 | rfl <;> [nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg u,
        show ‖u‖ * ‖z‖ = 1 by rw [← norm_mul, h0, norm_one]];
        linarith [mem_closedBall_zero_iff.mp hz, one_lt_norm_exp hχ']]
  simp only [← appendixAContourIntegrand_def, Finset.sum_pair h4] at hres
  rw [hres, residue_appendixAContourIntegrand_self (sq_ne_one_of_norm_ne_one hu_lt.ne) h1 h2 h3
      h4, residue_appendixAContourIntegrand_exp_neg hχ' h1 h2 h3 h4, appendixAResAtU_def,
    appendixAResAtExp_def, appendixAInnerResidueSum_def, one_add_cosh_div_sinh hsh',
    sub_sq_comm (exp χ') u]; congr 1
  field_simp [hsh', sub_ne_zero.mpr h1, sub_ne_zero.mpr h2, sub_ne_zero.mpr h3,
    sub_ne_zero.mpr h4]; rw [← cosh_add_sinh χ', ← cosh_sub_sinh χ']
  linear_combination (u * (cosh χ' - sinh χ') - 2 * u ^ 2) * cosh_sq_sub_sinh_sq χ'

/-- Outer `u`-contour integral for the inner regularization `r < 1`. -/
theorem circleIntegral_appendixAInnerResidueSum {χ χ' : ℂ} (hχ : 0 < χ.re) (hχ' : 0 < χ'.re)
    {r : ℝ} (hr1 : Real.exp (-χ.re) < r) (hr2 : r < 1) :
    (∮ u in C(0, r), appendixAInnerResidueSum χ χ' u) =
      2 * Real.pi * I * (8 * sinh χ * sinh χ' * sinh ((χ + χ') / 2) ^ 2)⁻¹ := by
  have hsh' := sinh_ne_zero_of_re_pos hχ'
  have hlt {w : ℂ} (hw : 1 < ‖w‖) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) : z ≠ w :=
    fun h0 ↦ by linarith [mem_closedBall_zero_iff.mp hz, h0 ▸ hr2.trans hw]
  have hrw : appendixAInnerResidueSum χ χ' = fun u ↦ -(u * (1 + cosh χ' / sinh χ')) /
      ((exp χ' - u) ^ 2 * (u - exp χ) * (u - exp (-χ))) := funext fun u ↦ by
    rw [appendixAInnerResidueSum_def, neg_div, mul_assoc]
  rw [hrw, circleIntegral_simple_pole (lt_trans (Real.exp_pos _) hr1)
      (by rw [norm_exp, neg_re]; exact hr1) (P := fun u ↦ -(u * (1 + cosh χ' / sinh χ')))
      (Q := fun u ↦ (exp χ' - u) ^ 2 * (u - exp χ)) (fun _ _ ↦ by fun_prop)
      (fun _ _ ↦ by fun_prop) (fun z hz ↦ mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr
        (hlt (one_lt_norm_exp hχ') hz).symm)) (sub_ne_zero.mpr (hlt (one_lt_norm_exp hχ) hz))),
    one_add_cosh_div_sinh hsh', exp_sub_exp_neg_sq χ' χ, add_comm χ' χ,
    show exp (-χ) - exp χ = -(2 * sinh χ) by rw [sinh_eq_exp_inv]; ring]
  congr 1; field_simp [hsh', sinh_ne_zero_of_re_pos hχ, sinh_half_add_ne_zero hχ hχ',
    exp_ne_zero χ', exp_ne_zero (-χ)]; ring

/-- Double contour integral of `appendixAContourIntegrand` (`r < 1`) gives `eqResolventCorrAngle`.
-/
theorem appendixADoubleContour_eq_eqResolventCorrAngle {β N a r : ℝ} (ha : a ≠ 0)
    {χ χ' : ℂ} (hχ : 0 < χ.re) (hχ' : 0 < χ'.re)
    (hr1 : Real.exp (-χ.re) < r) (hr2 : r < 1) (hr3 : r ≠ Real.exp (-χ'.re)) :
    -((β * N ^ 2 * Real.pi ^ 2 * a ^ 2 : ℝ) : ℂ)⁻¹ *
        (∮ u in C(0, r), ∮ u' in C(0, 1), appendixAContourIntegrand χ χ' u u') =
      eqResolventCorrAngle β N a χ χ' := by
  rw [circleIntegral.integral_congr (lt_trans (Real.exp_pos _) hr1).le (fun u hu ↦ by
        have hnu : ‖u‖ = r := mem_sphere_zero_iff_norm.mp hu
        exact circleIntegral_appendixAContourIntegrand_inner hχ' (hnu ▸ hr2)
          (fun h ↦ by linarith [h ▸ hnu, one_lt_norm_exp hχ])
          (fun h ↦ by rw [h, norm_exp, neg_re] at hnu; linarith)
          (fun h ↦ by rw [h, norm_exp, neg_re] at hnu; exact hr3 hnu.symm)),
    circleIntegral.integral_const_mul, circleIntegral_appendixAInnerResidueSum hχ hχ' hr1 hr2,
    eqResolventCorrAngle_def]; push_cast; (by_cases hβ : (β : ℂ) = 0; · simp [hβ])
  (by_cases hN : (N : ℂ) = 0; · simp [hN]); field_simp [ofReal_ne_zero.mpr ha,
    ofReal_ne_zero.mpr Real.pi_ne_zero, sinh_ne_zero_of_re_pos hχ, sinh_ne_zero_of_re_pos hχ',
    sinh_half_add_ne_zero hχ hχ', hβ, hN, I_ne_zero]; rw [I_sq]; ring

/-- Double contour integral for `r < 1` recovers `eqResolventCorr`. -/
theorem appendixADoubleContour_eq_eqResolventCorr {β N a r : ℝ} (ha : 0 < a)
    {χ χ' : ℂ} (hχ : 0 < χ.re) (hχ' : 0 < χ'.re) (hne : cosh χ ≠ cosh χ')
    (hr1 : Real.exp (-χ.re) < r) (hr2 : r < 1) (hr3 : r ≠ Real.exp (-χ'.re)) :
    -((β * N ^ 2 * Real.pi ^ 2 * a ^ 2 : ℝ) : ℂ)⁻¹ *
        (∮ u in C(0, r), ∮ u' in C(0, 1), appendixAContourIntegrand χ χ' u u') =
      eqResolventCorr β N a ((a : ℂ) * cosh χ) ((a : ℂ) * cosh χ') := by
  rw [appendixADoubleContour_eq_eqResolventCorrAngle ha.ne' hχ hχ' hr1 hr2 hr3,
    eqResolventCorr_cosh_eq_angle ha hχ hχ' hne]

/-- Bridge between the `r`-regularized double contour integral and `[0, 2π]^2` trig integral. -/
theorem circleIntegral_appendixA_eq_trig {χ χ' : ℂ} (hχ : 0 < χ.re) (hχ' : 0 < χ'.re)
    {r : ℝ} (hr1 : Real.exp (-χ.re) < r) (hr2 : r < 1) :
    (∮ u in C(0, r), ∮ u' in C(0, 1), appendixAContourIntegrand χ χ' u u') =
      (4 : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ θ' in (0 : ℝ)..(2 * Real.pi),
        (1 - joukowsky (circleMap 0 r θ) * (Real.cos θ' : ℂ)) /
          ((cosh χ - joukowsky (circleMap 0 r θ)) * (cosh χ' - (Real.cos θ' : ℂ)) *
            (joukowsky (circleMap 0 r θ) - (Real.cos θ' : ℂ)) ^ 2) := by
  have hr_pos := lt_trans (Real.exp_pos _) hr1
  have hnu (θ : ℝ) : ‖circleMap 0 r θ‖ = r := by simp [abs_of_pos hr_pos]
  have hnu' (θ' : ℝ) : ‖circleMap 0 1 θ'‖ = 1 := by simp
  have hlt {z w : ℂ} (h : ‖z‖ < ‖w‖) : z ≠ w := ne_of_apply_ne norm h.ne
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul]; congr 1; funext θ
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1; funext θ'
  rw [← (by simp [circleMap] : joukowsky (circleMap 0 1 θ') = (Real.cos θ' : ℂ)),
    trig_integrand_eq_appendixAContourIntegrand (by simp [circleMap, hr_pos.ne', exp_ne_zero])
      (by simp [circleMap, exp_ne_zero]) (hlt (by rw [hnu, hnu']; exact hr2))
      (hlt (by rw [norm_mul, hnu, hnu', mul_one, norm_one]; exact hr2))
      (hlt (by rw [hnu]; exact hr2.trans (one_lt_norm_exp hχ)))
      (hlt (by rw [hnu, norm_exp, neg_re]; exact hr1)).symm
      (hlt (by rw [hnu']; exact one_lt_norm_exp hχ'))
      (hlt (by rw [hnu']; exact norm_exp_neg_lt_one hχ')).symm]; ring_nf; rw [I_sq]; ring

/-- Letting `r → 1⁻` in the regularized trig double integral yields `eqResolventCorrAngle`. -/
theorem tendsto_trigCircleRegularized_eq_eqResolventCorrAngle {β N a : ℝ} (ha : a ≠ 0)
    {χ χ' : ℂ} (hχ : 0 < χ.re) (hχ' : 0 < χ'.re) :
    Tendsto (fun r : ℝ ↦ -((4 * β * N ^ 2 * Real.pi ^ 2 * a ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          (1 - joukowsky (circleMap 0 r θ) * (Real.cos θ' : ℂ)) /
            ((cosh χ - joukowsky (circleMap 0 r θ)) * (cosh χ' - (Real.cos θ' : ℂ)) *
              (joukowsky (circleMap 0 r θ) - (Real.cos θ' : ℂ)) ^ 2))
      (𝓝[<] 1) (𝓝 (eqResolventCorrAngle β N a χ χ')) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (max_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hχ))
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hχ')))] with r ⟨hr1, hr2⟩
  rw [← appendixADoubleContour_eq_eqResolventCorrAngle (β := β) (N := N) ha hχ hχ'
      ((le_max_left _ _).trans_lt hr1) hr2 ((le_max_right _ _).trans_lt hr1).ne',
    circleIntegral_appendixA_eq_trig hχ hχ' ((le_max_left _ _).trans_lt hr1) hr2]; push_cast; ring

/-! ### Section 3: Trigonometric and Abel–Chebyshev regularized evaluation -/

private lemma norm_cosh_sub_cos_ge {χ : ℂ} (hχ : 0 < χ.re) (θ : ℝ) :
    (Real.exp χ.re - 1) * (1 - Real.exp (-χ.re)) / 2 ≤ ‖cosh χ - (Real.cos θ : ℂ)‖ := by
  let u := circleMap 0 1 θ; have hu1 : ‖u‖ = 1 := by simp [u]
  rw [show (Real.cos θ : ℂ) = joukowsky u by simp [u, circleMap], cosh_sub_joukowsky_eq
    (by simp [u, circleMap, exp_ne_zero]) χ, norm_div, norm_mul, norm_neg, norm_mul, norm_ofNat,
    hu1, mul_one]
  exact div_le_div_of_nonneg_right (mul_le_mul ((by rw [norm_exp, hu1] : Real.exp χ.re - 1 =
      ‖exp χ‖ - ‖u‖).trans_le ((norm_sub_norm_le _ _).trans_eq (norm_sub_rev _ _)))
    ((by rw [norm_exp, neg_re, hu1] : 1 - Real.exp (-χ.re) = ‖u‖ - ‖exp (-χ)‖).trans_le
      (norm_sub_norm_le _ _)) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    (norm_nonneg _)) (by norm_num)
private lemma cosh_sub_cos_lb_pos {χ : ℂ} (hχ : 0 < χ.re) :
    0 < (Real.exp χ.re - 1) * (1 - Real.exp (-χ.re)) / 2 := div_pos (mul_pos (sub_pos.mpr
  (Real.one_lt_exp_iff.mpr hχ)) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))) two_pos
private lemma cosh_sub_cos_ne_zero {χ : ℂ} (hχ : 0 < χ.re) (θ : ℝ) :
    cosh χ - (Real.cos θ : ℂ) ≠ 0 :=
  norm_pos_iff.mp ((cosh_sub_cos_lb_pos hχ).trans_le (norm_cosh_sub_cos_ge hχ θ))
private lemma summable_coe_mul_abs_pow {r : ℝ} (hr : |r| < 1) :
    Summable fun k : ℕ ↦ (k : ℝ) * |r| ^ k :=
  (hasSum_coe_mul_geometric_of_norm_lt_one (r := |r|) (by simpa using hr)).summable

/-- Fourier-cosine Stieltjes moment `∫_0^π cos(kθ) / (cosh χ - cos θ) dθ = π e^{-kχ} / sinh χ`. -/
theorem intervalIntegral_cos_mul_div_cosh_sub_cos {χ : ℂ} (hχ : 0 < χ.re) (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, (Real.cos ((k : ℝ) * θ) : ℂ) / (cosh χ - (Real.cos θ : ℂ)) =
      (Real.pi : ℂ) * exp (-(k : ℂ) * χ) / sinh χ := by
  let E : ℂ → ℝ → ℂ := fun s θ ↦ exp (s * ((k : ℂ) * (θ : ℂ) * I)) / (cosh χ - (Real.cos θ : ℂ))
  have hc : (∮ u in C(0, 1), 2 * I * u ^ k / ((u - exp χ) * (u - exp (-χ)))) =
      2 * (Real.pi : ℂ) * exp (-(k : ℂ) * χ) / sinh χ := by
    rw [circleIntegral_simple_pole one_pos (norm_exp_neg_lt_one hχ) (P := fun u ↦ 2 * I * u ^ k)
        (Q := fun u ↦ u - exp χ) (fun _ _ ↦ by fun_prop) (fun _ _ ↦ by fun_prop) fun z hz h0 ↦
          by linarith [mem_closedBall_zero_iff.mp hz, sub_eq_zero.mp h0 ▸ one_lt_norm_exp hχ],
      show exp (-χ) - exp χ = -(2 * sinh χ) by rw [sinh_eq_exp_inv]; ring,
      show (exp (-χ)) ^ k = exp (-(k : ℂ) * χ) by rw [← exp_nat_mul, mul_neg, ← neg_mul]]
    field_simp [sinh_ne_zero_of_re_pos hχ]; linear_combination -I_sq
  have hci : (∮ u in C(0, 1), 2 * I * u ^ k / ((u - exp χ) * (u - exp (-χ)))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), E 1 θ := by
    simp only [circleIntegral, deriv_circleMap, smul_eq_mul]; congr 1; funext θ
    let u := circleMap 0 1 θ; dsimp [E]
    rw [one_mul, show (Real.cos θ : ℂ) = joukowsky u by simp [u, circleMap],
      cosh_sub_joukowsky_eq (by simp [u, circleMap, exp_ne_zero]) χ, show exp ((k : ℂ) *
        (θ : ℂ) * I) = u ^ k by simp [u, circleMap, ← exp_nat_mul, mul_assoc],
      mul_div_assoc', div_div_eq_mul_div, neg_mul, div_neg, ← neg_div]
    congr 1; linear_combination 2 * u * u ^ k * I_sq
  have hI (s : ℂ) (a b : ℝ) : IntervalIntegrable (E s) volume a b :=
    ((continuous_exp.comp (by fun_prop)).div (continuous_const.sub (continuous_ofReal.comp
      Real.continuous_cos)) (cosh_sub_cos_ne_zero hχ)).intervalIntegrable a b
  have hpi : ∫ θ in Real.pi..(2 * Real.pi), E 1 θ = ∫ θ in (0 : ℝ)..Real.pi, E (-1) θ := by
    have hs := intervalIntegral.integral_comp_sub_left (E 1) (2 * Real.pi) (a := 0) (b := Real.pi)
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at hs; rw [← hs]; congr 1
    funext θ; dsimp [E]; rw [Real.cos_two_pi_sub, show (1 : ℂ) * ((k : ℂ) *
      ((2 * Real.pi - θ : ℝ) : ℂ) * I) = ((k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * I) + (-1 : ℂ) *
      ((k : ℂ) * (θ : ℂ) * I) by push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I (k : ℤ),
      one_mul]
  refine mul_left_cancel₀ two_ne_zero ?_
  rw [← intervalIntegral.integral_const_mul, show (fun θ ↦ (2 : ℂ) * ((Real.cos ((k : ℝ) * θ) :
      ℂ) / (cosh χ - (Real.cos θ : ℂ)))) = fun θ ↦ E 1 θ + E (-1) θ from funext fun θ ↦ by
        dsimp [E]; rw [one_mul, neg_one_mul, ← add_div, mul_div_assoc', ofReal_cos, ofReal_mul,
          ofReal_natCast, two_cos]; ring_nf, intervalIntegral.integral_add (hI 1 _ _)
    (hI (-1) _ _), ← hpi, intervalIntegral.integral_add_adjacent_intervals (hI 1 _ _)
    (hI 1 _ _), ← hci, hc]; ring

/-- Chebyshev-polynomial Stieltjes moment `∫_0^π T_k(cos θ) / (cosh χ - cos θ) dθ`. -/
theorem intervalIntegral_chebyshevT_div_cosh_sub_cos {χ : ℂ} (hχ : 0 < χ.re) (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, (((Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (Real.cos θ) : ℝ) : ℂ) /
        (cosh χ - (Real.cos θ : ℂ)) = (Real.pi : ℂ) * exp (-(k : ℂ) * χ) / sinh χ := by
  simp_rw [Polynomial.Chebyshev.T_real_cos _ (k : ℤ), Int.cast_natCast]
  exact intervalIntegral_cos_mul_div_cosh_sub_cos hχ k

/-- Trigonometric parameterization `λ = a cos θ`, `λ' = a cos θ'` of `brezinZeeKernel`. -/
theorem brezinZeeKernel_cos (β N : ℝ) {a θ θ' : ℝ} (ha : 0 < a)
    (hθ : θ ∈ Ioo 0 Real.pi) (hθ' : θ' ∈ Ioo 0 Real.pi) : (a * Real.sin θ) * (a * Real.sin θ') *
      brezinZeeKernel β N a (a * Real.cos θ) (a * Real.cos θ') = -(β * N ^ 2 * Real.pi ^ 2)⁻¹ *
      (1 - Real.cos θ * Real.cos θ') / (Real.cos θ - Real.cos θ') ^ 2 := by
  have hs {φ} (hφ : φ ∈ Ioo 0 Real.pi) :
      Real.sqrt (a ^ 2 - (a * Real.cos φ) ^ 2) = a * Real.sin φ :=
    (congrArg Real.sqrt (by linear_combination -a ^ 2 * Real.sin_sq_add_cos_sq φ)).trans
      (Real.sqrt_sq (mul_nonneg ha.le (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).le))
  rw [brezinZeeKernel_def, hs hθ, hs hθ', ← mul_sub]; (by_cases hβ : β = 0; · simp [hβ])
  (by_cases hN : N = 0; · simp [hN]); by_cases hc : Real.cos θ - Real.cos θ' = 0; · simp [hc]
  field_simp [ha.ne', (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne',
    (Real.sin_pos_of_pos_of_lt_pi hθ'.1 hθ'.2).ne', hβ, hN, hc]

/-- Abel-regularized Chebyshev kernel `2 ∑_{k=1}^∞ k r^k cos(kθ) cos(kθ')`. -/
noncomputable def abelChebyshevKernel (r θ θ' : ℝ) : ℝ :=
  2 * ∑' k : ℕ, (k : ℝ) * r ^ k * Real.cos ((k : ℝ) * θ) * Real.cos ((k : ℝ) * θ')
theorem abelChebyshevKernel_def (r θ θ' : ℝ) : abelChebyshevKernel r θ θ' =
    2 * ∑' k : ℕ, (k : ℝ) * r ^ k * Real.cos ((k : ℝ) * θ) * Real.cos ((k : ℝ) * θ') := (rfl)
/-- Chebyshev-polynomial series form of `abelChebyshevKernel`. -/
theorem abelChebyshevKernel_eq_tsum_chebyshevT (r θ θ' : ℝ) : abelChebyshevKernel r θ θ' =
    2 * ∑' k : ℕ, (k : ℝ) * r ^ k * (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (Real.cos θ) *
      (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (Real.cos θ') := by
  simp_rw [abelChebyshevKernel_def, Polynomial.Chebyshev.T_real_cos _ (_ : ℤ), Int.cast_natCast]

private lemma intervalIntegral_tsum_cos_mul_div_cosh_sub_cos {χ : ℂ} (hχ : 0 < χ.re)
    {r C : ℝ} (hr : |r| < 1) (hC : 0 ≤ C) (a : ℕ → ℂ)
    (ha : ∀ k : ℕ, ‖a k‖ ≤ C * ((k : ℝ) * |r| ^ k)) : (∫ θ in (0 : ℝ)..Real.pi,
        (∑' k : ℕ, a k * (Real.cos ((k : ℝ) * θ) : ℂ)) / (cosh χ - (Real.cos θ : ℂ))) =
      ∑' k : ℕ, a k * ((Real.pi : ℂ) * exp (-(k : ℂ) * χ) / sinh χ) := by
  let c := (Real.exp χ.re - 1) * (1 - Real.exp (-χ.re)) / 2
  let μ : Measure ℝ := volume.restrict (Ioc 0 Real.pi); have hk := summable_coe_mul_abs_pow hr
  let F : ℕ → ℝ → ℂ :=
    fun k θ ↦ a k * ((Real.cos ((k : ℝ) * θ) : ℂ) / (cosh χ - (Real.cos θ : ℂ)))
  have hFs (θ : ℝ) : (∑' k : ℕ, a k * (Real.cos ((k : ℝ) * θ) : ℂ)) /
      (cosh χ - (Real.cos θ : ℂ)) = ∑' k : ℕ, F k θ := by
    have hs : Summable fun k : ℕ ↦ a k * (Real.cos ((k : ℝ) * θ) : ℂ) :=
      (hk.mul_left C).of_norm_bounded fun k ↦ by
        rw [norm_mul, norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans (ha k)
    rw [div_eq_mul_inv, ← hs.tsum_mul_right]; congr 1; funext k; dsimp [F]; ring
  have hFi (k : ℕ) : Integrable (F k) μ := ((continuous_const.mul ((continuous_ofReal.comp
    (Real.continuous_cos.comp (by fun_prop))).div (continuous_const.sub (continuous_ofReal.comp
    Real.continuous_cos)) (cosh_sub_cos_ne_zero hχ))).intervalIntegrable 0 Real.pi).1
  have hFn : Summable fun k : ℕ ↦ ∫ θ : ℝ, ‖F k θ‖ ∂μ :=
    (hk.mul_left (Real.pi * (C / c))).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦
      norm_nonneg _) fun k ↦ (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (integrable_const (C * ((k : ℝ) * |r| ^ k) / c)) (ae_of_all _ fun θ ↦ by
        dsimp [F]; rw [norm_mul, norm_div, norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (ha k) (div_le_div₀ (by positivity) (Real.abs_cos_le_one _)
          (cosh_sub_cos_lb_pos hχ) (norm_cosh_sub_cos_ge hχ θ)) (by positivity)
          (by positivity)).trans_eq (by ring))).trans_eq (by
      simp [μ, Measure.real_def, Real.pi_pos.le]; ring)
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]; simp_rw [hFs]
  rw [← integral_tsum_of_summable_integral_norm hFi hFn]; congr 1; funext k; dsimp [F]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral_cos_mul_div_cosh_sub_cos hχ k]

/-- Exact evaluation of the Abel–Chebyshev `[0, π]^2` double integral for `|r| < 1`. -/
theorem doubleIntegral_abelChebyshevKernel_eq {β N a r : ℝ} (ha : a ≠ 0)
    {χ χ' : ℂ} (hχ : 0 < χ.re) (hχ' : 0 < χ'.re) (hr : |r| < 1) :
    ((β * N ^ 2 * Real.pi ^ 2 * a ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, ∫ θ' in (0 : ℝ)..Real.pi, (abelChebyshevKernel r θ θ' : ℂ) /
          ((cosh χ - (Real.cos θ : ℂ)) * (cosh χ' - (Real.cos θ' : ℂ))) =
      ((β * N ^ 2 * a ^ 2 : ℝ) : ℂ)⁻¹ * (2 * (sinh χ * sinh χ')⁻¹ *
        ((r : ℂ) * exp (-(χ + χ')) / (1 - (r : ℂ) * exp (-(χ + χ'))) ^ 2)) := by
  have hlin (θ θ' : ℝ) : (abelChebyshevKernel r θ θ' : ℂ) = ∑' k : ℕ,
      ((2 * (k : ℝ) * r ^ k * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) *
        (Real.cos ((k : ℝ) * θ') : ℂ) := by
    have hsr : Summable fun k : ℕ ↦
        (k : ℝ) * r ^ k * Real.cos ((k : ℝ) * θ) * Real.cos ((k : ℝ) * θ') :=
      (summable_coe_mul_abs_pow hr).of_norm_bounded fun k ↦ by
        simpa [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast] using
          (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
            (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
    rw [abelChebyshevKernel_def, ← hsr.tsum_mul_left 2, ofReal_tsum]; congr 1; funext k
    push_cast; ring
  let A : ℕ → ℂ :=
    fun k ↦ 2 * (k : ℂ) * (r : ℂ) ^ k * ((Real.pi : ℂ) * exp (-(k : ℂ) * χ') / sinh χ')
  have hinner (θ : ℝ) : (∫ θ' in (0 : ℝ)..Real.pi, (abelChebyshevKernel r θ θ' : ℂ) /
        ((cosh χ - (Real.cos θ : ℂ)) * (cosh χ' - (Real.cos θ' : ℂ)))) =
      (∑' k : ℕ, A k * (Real.cos ((k : ℝ) * θ) : ℂ)) / (cosh χ - (Real.cos θ : ℂ)) := by
    simp_rw [hlin, show ∀ x y z : ℂ, x / (y * z) = y⁻¹ * (x / z) from fun _ _ _ ↦ by ring,
      intervalIntegral.integral_const_mul]
    rw [intervalIntegral_tsum_cos_mul_div_cosh_sub_cos hχ' hr (C := 2) (by norm_num) _ fun k ↦ by
        simp only [norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_two, Nat.abs_cast]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans_eq (by ring),
      mul_comm, ← div_eq_mul_inv]; congr 2; funext k; dsimp [A]; push_cast; ring
  simp_rw [hinner]
  rw [intervalIntegral_tsum_cos_mul_div_cosh_sub_cos hχ hr (C := 2 * Real.pi / ‖sinh χ'‖)
      (by positivity) A fun k ↦ by
    simp only [A, norm_mul, norm_div, norm_pow, Complex.norm_natCast, norm_real,
      Complex.norm_ofNat, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
    exact (by gcongr; simpa [norm_exp] using mul_nonneg (Nat.cast_nonneg k) hχ'.le :
      _ ≤ 2 * (k : ℝ) * |r| ^ k * (Real.pi * 1 / ‖sinh χ'‖)).trans_eq (by ring)]
  let z := (r : ℂ) * exp (-(χ + χ')); have hz_norm : ‖z‖ < 1 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_exp, neg_re, add_re]
    nlinarith [abs_nonneg r, Real.exp_pos (-(χ.re + χ'.re)),
      Real.exp_lt_one_iff.mpr (by linarith : -(χ.re + χ'.re) < 0)]
  have hsum := hasSum_coe_mul_geometric_of_norm_lt_one hz_norm
  rw [show (∑' k : ℕ, A k * ((Real.pi : ℂ) * exp (-(k : ℂ) * χ) / sinh χ)) =
      (2 * (Real.pi : ℂ) ^ 2 / (sinh χ * sinh χ')) * ∑' k : ℕ, (k : ℂ) * z ^ k by
      rw [← hsum.summable.tsum_mul_left]; congr 1; funext k; dsimp [A, z]
      rw [mul_pow, ← exp_nat_mul, mul_neg, mul_add, neg_add, exp_add]; ring, hsum.tsum_eq]
  dsimp [z]; push_cast
  (by_cases hβ : (β : ℂ) = 0; · simp [hβ]); (by_cases hN : (N : ℂ) = 0; · simp [hN])
  field_simp [hβ, hN, ofReal_ne_zero.mpr Real.pi_ne_zero, ofReal_ne_zero.mpr ha,
    sinh_ne_zero_of_re_pos hχ, sinh_ne_zero_of_re_pos hχ']

/-- Taking `r → 1⁻` in the Abel–Chebyshev `[0, π]^2` integral recovers `eqResolventCorrAngle`. -/
theorem tendsto_doubleIntegral_abelChebyshevKernel_eq_eqResolventCorrAngle {β N a : ℝ}
    (ha : a ≠ 0) {χ χ' : ℂ} (hχ : 0 < χ.re) (hχ' : 0 < χ'.re) :
    Tendsto (fun r : ℝ ↦ ((β * N ^ 2 * Real.pi ^ 2 * a ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, ∫ θ' in (0 : ℝ)..Real.pi, (abelChebyshevKernel r θ θ' : ℂ) /
          ((cosh χ - (Real.cos θ : ℂ)) * (cosh χ' - (Real.cos θ' : ℂ))))
      (𝓝[<] 1) (𝓝 (eqResolventCorrAngle β N a χ χ')) := by
  let g : ℝ → ℂ := fun r ↦ ((β * N ^ 2 * a ^ 2 : ℝ) : ℂ)⁻¹ * (2 * (sinh χ * sinh χ')⁻¹ *
    ((r : ℂ) * exp (-(χ + χ')) / (1 - (r : ℂ) * exp (-(χ + χ'))) ^ 2))
  have h1e : 1 - exp (-(χ + χ')) ≠ 0 := fun h0 ↦ by
    have hre : 0 < (χ + χ').re := by rw [add_re]; linarith
    linarith [sub_eq_zero.mp h0 ▸ (norm_one : ‖(1 : ℂ)‖ = 1), norm_exp_neg_lt_one hre]
  have hg_cont : ContinuousAt g 1 := continuousAt_const.mul (continuousAt_const.mul
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using pow_ne_zero 2 h1e)))
  have hg1 : g 1 = eqResolventCorrAngle β N a χ χ' := by
    let w := exp (-((χ + χ') / 2))
    have hw2 : exp (-(χ + χ')) = w ^ 2 := by rw [sq, ← exp_add]; congr 1; ring
    dsimp [g]; rw [one_mul, eqResolventCorrAngle_def, hw2, show sinh ((χ + χ') / 2) =
      (w⁻¹ - w) / 2 by rw [sinh_eq_exp_inv]; dsimp [w]; rw [exp_neg, inv_inv]]
    push_cast; (by_cases hβ : (β : ℂ) = 0; · simp [hβ]); (by_cases hN : (N : ℂ) = 0; · simp [hN])
    field_simp [ofReal_ne_zero.mpr ha, hβ, hN, sinh_ne_zero_of_re_pos hχ,
      sinh_ne_zero_of_re_pos hχ', exp_ne_zero _, show 1 - w ^ 2 ≠ 0 by rwa [← hw2]]
  rw [← hg1]; refine (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with r hr
  exact (doubleIntegral_abelChebyshevKernel_eq ha hχ hχ' (abs_lt.mpr hr)).symm

/-! ### Section 4: Real-axis boundary limits and Stieltjes–Perron recovery -/

private lemma im_mul_cutSqrt_im_pos {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z.im ≠ 0) :
    0 < z.im * (cutSqrt a z).im := by
  set u := joukowskyOuter (z / (a : ℂ))
  have hzdiv : z / (a : ℂ) ∉ Complex.ofReal '' Icc (-1 : ℝ) 1 := fun ⟨_, _, h⟩ ↦
    hz (by rw [← mul_div_cancel₀ z (ofReal_ne_zero.mpr ha.ne'), ← h]; simp [← ofReal_mul])
  have hu : 1 < ‖u‖ := by simpa using one_lt_norm_joukowskyOuter_of_notMem_Icc one_pos hzdiv
  have hns : 1 < normSq u := by rw [normSq_eq_norm_sq]; nlinarith
  have hz_im : z.im = a / 2 * (1 - (normSq u)⁻¹) * u.im := by
    have hj := joukowsky_joukowskyOuter (z / (a : ℂ)); rw [joukowsky_def] at hj
    conv_lhs => rw [← mul_div_cancel₀ z (ofReal_ne_zero.mpr ha.ne'), ← hj]
    rw [im_ofReal_mul, div_ofNat_im, add_im, inv_im]; ring
  have hc_im : (cutSqrt a z).im = a / 2 * (1 + (normSq u)⁻¹) * u.im := by
    rw [cutSqrt_def]; dsimp [u]; rw [div_ofNat_im, im_ofReal_mul, sub_im, inv_im]; ring
  have huim : u.im ≠ 0 := fun h0 ↦ hz (by rw [hz_im, h0, mul_zero])
  rw [hz_im, hc_im]; nlinarith [mul_pos (mul_pos (half_pos ha) (sub_pos.mpr
    ((inv_lt_one₀ (by linarith)).mpr hns))) (mul_pos (half_pos ha) (add_pos one_pos
    (inv_pos.mpr (zero_lt_one.trans hns)))), sq_pos_of_ne_zero huim]

private lemma tendsto_cutSqrt_boundary {a lam s : ℝ} (ha : 0 < a)
    (hlam : lam ∈ Ioo (-a) a) (hs : s = 1 ∨ s = -1) :
    Tendsto (fun ε : ℝ ↦ cutSqrt a ((lam : ℂ) + (s * ε : ℂ) * I)) (𝓝[>] 0)
      (𝓝 ((s : ℂ) * I * (Real.sqrt (a ^ 2 - lam ^ 2) : ℂ))) := by
  have hd : 0 < a ^ 2 - lam ^ 2 := by nlinarith [hlam.1, hlam.2]
  have hsq := Real.sqrt_pos.mpr hd; let L : ℂ := (s : ℂ) * I * (Real.sqrt (a ^ 2 - lam ^ 2) : ℂ)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hL2 : L ^ 2 = (lam : ℂ) ^ 2 - (a : ℂ) ^ 2 := by dsimp [L]; rw [mul_pow, mul_pow, I_sq,
    ← ofReal_pow, ← ofReal_pow, Real.sq_sqrt hd.le, hs2]; push_cast; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
    simpa using (by fun_prop : ContinuousAt (fun ε : ℝ ↦ ‖((lam : ℂ) + (s * ε : ℂ) * I) ^ 2 -
      (lam : ℂ) ^ 2‖ / Real.sqrt (a ^ 2 - lam ^ 2)) 0).tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  let zε : ℂ := (lam : ℂ) + (s * ε : ℂ) * I
  have hden : Real.sqrt (a ^ 2 - lam ^ 2) ≤ ‖cutSqrt a zε + L‖ := by
    have him : zε.im = s * ε := by simp [zε, add_im, mul_im]
    have hm := im_mul_cutSqrt_im_pos ha (by rw [him]; rcases hs with rfl | rfl <;> simp [hε.ne'])
    rw [him] at hm; have hs_im : 0 < s * (cutSqrt a zε).im := by nlinarith
    have hle : Real.sqrt (a ^ 2 - lam ^ 2) ≤ s * (cutSqrt a zε + L).im := by
      rw [add_im, show L.im = s * Real.sqrt (a ^ 2 - lam ^ 2) by simp [L, mul_im]]
      nlinarith [hs2]
    rcases hs with rfl | rfl <;> exact (hle.trans (by
      first | simpa using le_abs_self ((cutSqrt a zε + L).im) |
        simpa using neg_le_abs ((cutSqrt a zε + L).im))).trans (abs_im_le_norm _)
  rw [show cutSqrt a zε - L = (zε ^ 2 - (lam : ℂ) ^ 2) / (cutSqrt a zε + L) by
    rw [eq_div_iff (norm_pos_iff.mp (hsq.trans_le hden))]
    linear_combination cutSqrt_sq ha.ne' zε - hL2, norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hsq hden

/-- Upper-half-plane boundary limit `cutSqrt a (λ + i ε) → i √(a^2 - λ^2)` on `(-a, a)`. -/
theorem tendsto_cutSqrt_ofReal_add_mul_I {a lam : ℝ} (ha : 0 < a) (hlam : lam ∈ Ioo (-a) a) :
    Tendsto (fun ε : ℝ ↦ cutSqrt a ((lam : ℂ) + (ε : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (I * (Real.sqrt (a ^ 2 - lam ^ 2) : ℂ))) := by
  simpa using tendsto_cutSqrt_boundary ha hlam (Or.inl rfl)
/-- Lower-half-plane boundary limit `cutSqrt a (λ - i ε) → -i √(a^2 - λ^2)` on `(-a, a)`. -/
theorem tendsto_cutSqrt_ofReal_sub_mul_I {a lam : ℝ} (ha : 0 < a) (hlam : lam ∈ Ioo (-a) a) :
    Tendsto (fun ε : ℝ ↦ cutSqrt a ((lam : ℂ) - (ε : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (-I * (Real.sqrt (a ^ 2 - lam ^ 2) : ℂ))) := by
  simpa [sub_eq_add_neg] using tendsto_cutSqrt_boundary ha hlam (Or.inr rfl)

private lemma sqrt_diff_sq_ne_zero {a lam : ℝ} (hlam : lam ∈ Ioo (-a) a) :
    (Real.sqrt (a ^ 2 - lam ^ 2) : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by nlinarith [hlam.1, hlam.2])).ne'

/-- Real-axis boundary limit of `eqResolventCorr` across `(λ + s₁ i ε, λ' + s₂ i ε)`. -/
theorem tendsto_eqResolventCorr_boundary (β N : ℝ) {a lam lamp : ℝ} (ha : 0 < a)
    (hlam : lam ∈ Ioo (-a) a) (hlamp : lamp ∈ Ioo (-a) a) (hne : lam ≠ lamp)
    {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    Tendsto (fun ε : ℝ ↦ eqResolventCorr β N a ((lam : ℂ) + (s₁ * ε : ℂ) * I)
        ((lamp : ℂ) + (s₂ * ε : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (((β * N ^ 2 : ℝ) : ℂ)⁻¹ * ((s₁ * s₂ : ℂ) * ((a : ℂ) ^ 2 - (lam : ℂ) * (lamp : ℂ)) /
          ((Real.sqrt (a ^ 2 - lam ^ 2) : ℂ) * (Real.sqrt (a ^ 2 - lamp ^ 2) : ℂ) *
            ((lam : ℂ) - (lamp : ℂ)) ^ 2) - (((lam : ℂ) - (lamp : ℂ)) ^ 2)⁻¹))) := by
  have hz (x s : ℝ) : Tendsto (fun ε : ℝ ↦ (x : ℂ) + (s * ε : ℂ) * I) (𝓝[>] 0) (𝓝 (x : ℂ)) :=
    ((Continuous.continuousAt (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds).trans (by simp)
  have hsq₁ := sqrt_diff_sq_ne_zero hlam; have hsq₂ := sqrt_diff_sq_ne_zero hlamp
  have hlam_ne : (lam : ℂ) - (lamp : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
  have hs0 {s : ℝ} (hs : s = 1 ∨ s = -1) : (s : ℂ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  let t₁ := tendsto_cutSqrt_boundary ha hlam hs₁; let t₂ := tendsto_cutSqrt_boundary ha hlamp hs₂
  simp_rw [eqResolventCorr_def]
  convert ((tendsto_const_nhds.mul ((tendsto_const_nhds.sub ((hz lam s₁).mul (hz lamp s₂))).add
      (t₁.mul t₂))).div ((t₁.mul t₂).mul (((hz lam s₁).sub (hz lamp s₂)).pow 2))
      (by simp [hs0 hs₁, hs0 hs₂, I_ne_zero, hsq₁, hsq₂, hlam_ne])) using 2
  (by_cases hβ : (β : ℂ) = 0; · simp [hβ]); (by_cases hN : (N : ℂ) = 0; · simp [hN])
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
    (field_simp [hsq₁, hsq₂, hlam_ne, hβ, hN]; simp only [mul_assoc]; ring_nf; simp [I_sq]; ring)

private lemma stieltjesPerron_alg (β N a lam lamp : ℝ) (hlam : lam ∈ Ioo (-a) a)
    (hlamp : lamp ∈ Ioo (-a) a) (hne : lam ≠ lamp) : -((2 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
      (((β * N ^ 2 : ℝ) : ℂ)⁻¹ * ((2 : ℂ) * ((a : ℂ) ^ 2 - (lam : ℂ) * (lamp : ℂ)) /
        ((Real.sqrt (a ^ 2 - lam ^ 2) : ℂ) * (Real.sqrt (a ^ 2 - lamp ^ 2) : ℂ) *
          ((lam : ℂ) - (lamp : ℂ)) ^ 2))) = (brezinZeeKernel β N a lam lamp : ℂ) := by
  rw [brezinZeeKernel_def]; push_cast
  (by_cases hβ : (β : ℂ) = 0; · simp [hβ]); (by_cases hN : (N : ℂ) = 0; · simp [hN])
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, hβ, hN, sqrt_diff_sq_ne_zero hlam,
    sqrt_diff_sq_ne_zero hlamp, ofReal_sub lam lamp ▸ ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)]

/-- Double Stieltjes–Perron discontinuity across `(-a, a)` recovers `brezinZeeKernel`. -/
theorem tendsto_stieltjesPerron_eqResolventCorr_eq_brezinZeeKernel (β N : ℝ) {a lam lamp : ℝ}
    (ha : 0 < a) (hlam : lam ∈ Ioo (-a) a) (hlamp : lamp ∈ Ioo (-a) a) (hne : lam ≠ lamp) :
    Tendsto (fun ε : ℝ ↦ ((2 * Real.pi * I) ^ 2)⁻¹ *
          (eqResolventCorr β N a ((lam : ℂ) - (ε : ℂ) * I) ((lamp : ℂ) - (ε : ℂ) * I) -
            eqResolventCorr β N a ((lam : ℂ) + (ε : ℂ) * I) ((lamp : ℂ) - (ε : ℂ) * I) -
            eqResolventCorr β N a ((lam : ℂ) - (ε : ℂ) * I) ((lamp : ℂ) + (ε : ℂ) * I) +
            eqResolventCorr β N a ((lam : ℂ) + (ε : ℂ) * I) ((lamp : ℂ) + (ε : ℂ) * I)))
      (𝓝[>] 0) (𝓝 (brezinZeeKernel β N a lam lamp : ℂ)) := by
  have b {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :=
    tendsto_eqResolventCorr_boundary β N ha hlam hlamp hne hs₁ hs₂
  have hmm := b (Or.inr rfl) (Or.inr rfl); have hpm := b (Or.inl rfl) (Or.inr rfl)
  have hmp := b (Or.inr rfl) (Or.inl rfl); have hpp := b (Or.inl rfl) (Or.inl rfl)
  simp only [one_mul, ofReal_neg, ofReal_one, neg_mul, ← sub_eq_add_neg] at hmm hpm hmp hpp
  convert (tendsto_const_nhds (x := ((2 * Real.pi * I) ^ 2)⁻¹)).mul
    (((hmm.sub hpm).sub hmp).add hpp) using 2
  rw [← stieltjesPerron_alg β N a lam lamp hlam hlamp hne, show ((2 * (Real.pi : ℂ) * I) ^ 2)⁻¹ =
    -((4 * (Real.pi : ℂ) ^ 2)⁻¹) by rw [mul_pow, mul_pow, I_sq]; ring]; push_cast; ring

/-- Two-term real-axis jump across `λ ± i 0⁺` at `λ' - i 0⁺` also recovers `brezinZeeKernel`. -/
theorem tendsto_stieltjesPerron_jump_eqResolventCorr_eq_brezinZeeKernel (β N : ℝ)
    {a lam lamp : ℝ} (ha : 0 < a) (hlam : lam ∈ Ioo (-a) a) (hlamp : lamp ∈ Ioo (-a) a)
    (hne : lam ≠ lamp) : Tendsto (fun ε : ℝ ↦ -((2 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
          (eqResolventCorr β N a ((lam : ℂ) - (ε : ℂ) * I) ((lamp : ℂ) - (ε : ℂ) * I) -
            eqResolventCorr β N a ((lam : ℂ) + (ε : ℂ) * I) ((lamp : ℂ) - (ε : ℂ) * I)))
      (𝓝[>] 0) (𝓝 (brezinZeeKernel β N a lam lamp : ℂ)) := by
  have hmm := tendsto_eqResolventCorr_boundary β N ha hlam hlamp hne (Or.inr rfl) (Or.inr rfl)
  have hpm := tendsto_eqResolventCorr_boundary β N ha hlam hlamp hne (Or.inl rfl) (Or.inr rfl)
  simp only [one_mul, ofReal_neg, ofReal_one, neg_mul, ← sub_eq_add_neg] at hmm hpm
  convert (tendsto_const_nhds (x := -((2 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹)).mul (hmm.sub hpm) using 2
  rw [← stieltjesPerron_alg β N a lam lamp hlam hlamp hne]; ring

end Papers.arxiv_2511_05727
