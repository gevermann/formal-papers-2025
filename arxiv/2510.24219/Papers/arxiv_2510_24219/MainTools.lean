module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Khartov, "Denseness in total
   variation and the class of rational-infinitely divisible distributions", arXiv:2510.24219,
   https://arxiv.org/abs/2510.24219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24219.Defs

import PaperLib.Analysis.Analytic.ZeroSet
import PaperLib.Probability.LevyProcess.DiscreteQuasiPillar
import PaperLib.Probability.LevyProcess.MixtureQuasiCriteria
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Cardinality

/-!
# Fourier-Analytic Membership Criteria and Support-Shift Nonvanishing

Formalizes the lattice and lattice-plus-absolutely-continuous membership criteria for
rational-infinitely divisible distribution functions together with Khartov's refinement of
Ibragimov's nonvanishing lemma for mixtures with a point mass under standard Lean axioms:

1. `fact_discL`: Lindner–Pan–Sato nonvanishing criterion on `DFdiscLat`.
2. `fact_discLabs`: Berger's nonvanishing criterion for convex combinations
   `c_d * F_d + (1 - c_d) * F_a` with `F_d ∈ DFdiscLat`, `F_a ∈ DFabs`, and `c_d ∈ (0, 1]`.
3. `lm_key`: for `F₀ ∈ DF` with bounded support and `γ₀ ≠ cext F₀` when `F₀` is shift-symmetric,
   the set of weights `δ ∈ (0, 1)` for which `δ * exp(i t γ₀) + (1 - δ) * f₀(t)` vanishes at some
   `t ∈ ℝ` is countable; hence every interval `(0, τ)` (`τ ∈ (0, 1]`) contains a weight `δ` with a
   nowhere-vanishing mixture characteristic function.

## Source correspondence

- `arXiv:2510.24219v2`, `\label{fact_discL}` (`DensenessQ_Arxiv_v2.tex`): `fact_discL`.
- `arXiv:2510.24219v2`, `\label{fact_discLabs}` (`DensenessQ_Arxiv_v2.tex`): `fact_discLabs`.
- `arXiv:2510.24219v2`, `\label{lm_key,lm_key_conc}` (`DensenessQ_Arxiv_v2.tex`): `lm_key`.
-/

public section

namespace Papers.arxiv_2510_24219

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory NNReal

/-! ### Lattice and mixture criteria for rational-infinitely divisible distributions -/

/-- **Lattice criterion for rational-infinite divisibility**: a discrete lattice distribution
function `F ∈ DFdiscLat` belongs to `RID` if and only if its characteristic function vanishes
nowhere on `ℝ`. -/
theorem fact_discL {F : ℝ → ℝ} (hF : F ∈ DFdiscLat) :
    F ∈ RID ↔ ∀ t : ℝ, cdfCharFun F t ≠ 0 := by
  obtain ⟨hF_disc, a, b, hb, hsub⟩ := mem_DFdiscLat_iff.mp hF
  have hF_df : F ∈ DF := (mem_DFdisc_iff.mp hF_disc).1
  have hlat : cdfMeasure F {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}ᶜ = 0 :=
    (cdfSupp_subset_lattice_iff hF_df a hb).mp hsub
  rw [mem_RID_iff, and_iff_right hF_df, isQuasiInfinitelyDivisible_lattice_iff hb hlat]
  simp only [cdfCharFun_apply]

/-- **Berger's criterion for lattice plus absolutely continuous mixtures**: for
`F = c_d * F_d + (1 - c_d) * F_a` with `F_d ∈ DFdiscLat`, `F_a ∈ DFabs`, and `c_d ∈ (0, 1]`,
`F ∈ RID` if and only if neither the characteristic function of `F_d` nor that of `F` vanishes at
any `t ∈ ℝ`. -/
theorem fact_discLabs {F F_d F_a : ℝ → ℝ} {c_d : ℝ}
    (hF_d : F_d ∈ DFdiscLat) (hF_a : F_a ∈ DFabs) (hc : c_d ∈ Set.Ioc (0 : ℝ) 1)
    (hF : ∀ x : ℝ, F x = c_d * F_d x + (1 - c_d) * F_a x) :
    F ∈ RID ↔ (∀ t : ℝ, cdfCharFun F_d t ≠ 0) ∧ (∀ t : ℝ, cdfCharFun F t ≠ 0) := by
  obtain ⟨hFd_disc, a, b, hb, hsub⟩ := mem_DFdiscLat_iff.mp hF_d
  have hFd_df : F_d ∈ DF := (mem_DFdisc_iff.mp hFd_disc).1
  obtain ⟨hFa_df, habs⟩ := mem_DFabs_iff.mp hF_a
  have hlat : cdfMeasure F_d {x : ℝ | ∃ k : ℤ, x = a + b * (k : ℝ)}ᶜ = 0 :=
    (cdfSupp_subset_lattice_iff hFd_df a hb).mp hsub
  have hc_icc : c_d ∈ Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2⟩
  have hF_eq : F = fun x ↦ c_d * F_d x + (1 - c_d) * F_a x := funext hF
  have hF_df : F ∈ DF := hF_eq ▸ convexComb_mem_DF hFd_df hFa_df hc_icc
  have hmeas : cdfMeasure F =
      ENNReal.ofReal c_d • cdfMeasure F_d + ENNReal.ofReal (1 - c_d) • cdfMeasure F_a :=
    hF_eq ▸ cdfMeasure_convexComb hFd_df hFa_df hc_icc
  rw [mem_RID_iff, and_iff_right hF_df, hmeas,
    isQuasiInfinitelyDivisible_lattice_add_absCont_iff hb hlat habs hc, forall_and]
  simp only [cdfCharFun_apply, hmeas]

/-! ### Entire characteristic function of a compactly supported distribution and `lm_key` -/

private lemma shiftCdf_mem_DF_and_measure {F₀ : ℝ → ℝ} (hF₀ : F₀ ∈ DF) (γ₀ : ℝ) :
    (fun x ↦ F₀ (x + γ₀)) ∈ DF ∧
      cdfMeasure (fun x ↦ F₀ (x + γ₀)) = (cdfMeasure F₀).map (fun y ↦ y - γ₀) := by
  let μ₁ : Measure ℝ := (cdfMeasure F₀).map (fun y ↦ y - γ₀)
  let : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sub_const γ₀).aemeasurable).mpr inferInstance
  have hF₁_eq : (fun x ↦ F₀ (x + γ₀)) = (cdf μ₁ : ℝ → ℝ) := by
    ext x
    rw [cdf_eq_real, map_measureReal_apply (measurable_sub_const γ₀) measurableSet_Iic,
      show (fun y : ℝ ↦ y - γ₀) ⁻¹' Iic x = Iic (x + γ₀) by ext y; simp,
      ← apply_eq_cdfMeasure_real_Iic hF₀]
  exact ⟨hF₁_eq ▸ cdf_mem_DF μ₁, hF₁_eq ▸ cdfMeasure_cdf μ₁⟩

private lemma shiftCdf_charFun {F₀ : ℝ → ℝ} (hF₀ : F₀ ∈ DF) (γ₀ t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ) * (γ₀ : ℂ)) * cdfCharFun (fun x ↦ F₀ (x + γ₀)) t =
      cdfCharFun F₀ t := by
  have hμ₁ := (shiftCdf_mem_DF_and_measure hF₀ γ₀).2
  rw [cdfCharFun_apply, cdfCharFun_apply, hμ₁, charFun_apply_real, charFun_apply_real,
    integral_map (measurable_sub_const γ₀).aemeasurable (by fun_prop), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ae_abs_le_of_bounded_cdfSupp {F : ℝ → ℝ} (hF : F ∈ DF)
    (hb : Bornology.IsBounded (cdfSupp F)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂(cdfMeasure F), |x| ≤ R := by
  obtain ⟨R₀, hR₀⟩ := hb.subset_closedBall (0 : ℝ)
  refine ⟨max 0 R₀, le_max_left 0 R₀, ?_⟩
  have hae : ∀ᵐ x ∂(cdfMeasure F), x ∈ cdfSupp F :=
    ae_iff.mpr (cdfMeasure_compl_cdfSupp hF)
  filter_upwards [hae] with x hx
  have hball := hR₀ hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
  exact hball.trans (le_max_right 0 R₀)

private lemma analyticOnNhd_complexCharFun {F : ℝ → ℝ} (hF : F ∈ DF)
    (hb : Bornology.IsBounded (cdfSupp F)) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∫ x : ℝ, Complex.exp (Complex.I * z * (x : ℂ)) ∂(cdfMeasure F))
      Set.univ := by
  obtain ⟨R, hR_nn, hae_R⟩ := ae_abs_le_of_bounded_cdfSupp hF hb
  refine DifferentiableOn.analyticOnNhd (fun z₀ _ ↦ ?_) isOpen_univ
  let C : ℝ := R * Real.exp ((‖z₀‖ + 1) * R)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := cdfMeasure F) (x₀ := z₀) (s := Metric.ball z₀ 1)
    (F := fun z x ↦ Complex.exp (Complex.I * z * (x : ℂ)))
    (F' := fun z x ↦ Complex.I * (x : ℂ) * Complex.exp (Complex.I * z * (x : ℂ)))
    (bound := fun _ ↦ C)
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (.of_forall fun _ ↦ by fun_prop)
    (Integrable.of_bound (by fun_prop) (Real.exp ((‖z₀‖ + 1) * R)) ?_)
    (by fun_prop)
    ?_
    (integrable_const C)
    ?_).2
  · exact hderiv.differentiableAt.differentiableWithinAt
  · filter_upwards [hae_R] with x hx
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc (Complex.I * z₀ * (x : ℂ)).re
        ≤ |(Complex.I * z₀ * (x : ℂ)).re| := le_abs_self _
      _ ≤ ‖Complex.I * z₀ * (x : ℂ)‖ := Complex.abs_re_le_norm _
      _ = ‖z₀‖ * |x| := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (‖z₀‖ + 1) * R := mul_le_mul (by linarith) hx (abs_nonneg x) (by positivity)
  · filter_upwards [hae_R] with x hx z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hznorm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have htri : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by simpa using norm_add_le z₀ (z - z₀)
      linarith
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp]
    have hexp_le : Real.exp ((Complex.I * z * (x : ℂ)).re) ≤ Real.exp ((‖z₀‖ + 1) * R) := by
      apply Real.exp_le_exp.mpr
      calc (Complex.I * z * (x : ℂ)).re
          ≤ |(Complex.I * z * (x : ℂ)).re| := le_abs_self _
        _ ≤ ‖Complex.I * z * (x : ℂ)‖ := Complex.abs_re_le_norm _
        _ = ‖z‖ * |x| := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (‖z₀‖ + 1) * R := mul_le_mul hznorm hx (abs_nonneg x) (by positivity)
    exact mul_le_mul hx hexp_le (Real.exp_nonneg _) hR_nn
  · refine ae_of_all _ fun x z _ ↦ ?_
    have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * w * (x : ℂ)) (Complex.I * (x : ℂ)) z := by
      simpa using ((hasDerivAt_id z).const_mul Complex.I).mul_const (x : ℂ)
    exact ((Complex.hasDerivAt_exp (Complex.I * z * (x : ℂ))).comp z hlin).congr_deriv
      (by ring)

/-- **Khartov's support-shift nonvanishing lemma**: if `F₀ ∈ DF` has bounded support and
`γ₀ ≠ cext F₀` whenever `F₀` is shift-symmetric, then for all `δ ∈ (0, 1)` outside a countable
set, `δ * exp(i t γ₀) + (1 - δ) * f₀(t) ≠ 0` for every `t ∈ ℝ`. In particular, every interval
`(0, τ)` with `τ ∈ (0, 1]` contains such a weight `δ`. -/
theorem lm_key {F₀ : ℝ → ℝ} (hF₀ : F₀ ∈ DF) (hb : Bornology.IsBounded (cdfSupp F₀))
    {γ₀ : ℝ} (hγ₀ : IsShiftSymmetricCdf F₀ → γ₀ ≠ cext F₀) :
    Set.Countable {δ : ℝ | δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ t : ℝ, (δ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (γ₀ : ℂ)) +
        (1 - (δ : ℂ)) * cdfCharFun F₀ t = 0} ∧
    ∀ {τ : ℝ}, τ ∈ Set.Ioc (0 : ℝ) 1 →
      ∃ δ ∈ Set.Ioo (0 : ℝ) τ, ∀ t : ℝ,
        (δ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (γ₀ : ℂ)) +
          (1 - (δ : ℂ)) * cdfCharFun F₀ t ≠ 0 := by
  let F₁ : ℝ → ℝ := fun x ↦ F₀ (x + γ₀)
  have hF₁ : F₁ ∈ DF := (shiftCdf_mem_DF_and_measure hF₀ γ₀).1
  have hb₁ : Bornology.IsBounded (cdfSupp F₁) := by
    obtain ⟨R₀, hR₀⟩ := hb.subset_closedBall (0 : ℝ)
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R₀ + |γ₀|)).subset fun y hy ↦ ?_
    have hy₀ : y + γ₀ ∈ cdfSupp F₀ := by
      simpa [F₁, mem_cdfSupp_iff, add_right_comm, sub_add_eq_add_sub] using hy
    have hball := hR₀ hy₀
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball ⊢
    calc |y| = |(y + γ₀) - γ₀| := by ring_nf
      _ ≤ |y + γ₀| + |γ₀| := abs_sub _ _
      _ ≤ R₀ + |γ₀| := add_le_add_left hball _
  have hnot_sym : ¬ IsSymmetricCdf F₁ := by
    intro hsym
    have hshift : IsShiftSymmetricCdf F₀ := isShiftSymmetricCdf_iff.mpr ⟨hF₀, γ₀, hsym⟩
    exact hγ₀ hshift (eq_cext_of_isSymmetricCdf_shift hF₀ hb hsym)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, (cdfCharFun F₁ t₀).im ≠ 0 := by
    by_contra h
    push Not at h
    exact hnot_sym ((isSymmetricCdf_iff_cdfCharFun_im_eq_zero hF₁).mpr h)
  let fTil : ℂ → ℂ := fun z ↦ ∫ x : ℝ, Complex.exp (Complex.I * z * (x : ℂ)) ∂(cdfMeasure F₁)
  let g : ℂ → ℂ := fun z ↦ (fTil z - fTil (-z)) / (2 * Complex.I)
  have hfTil_an : AnalyticOnNhd ℂ fTil Set.univ := analyticOnNhd_complexCharFun hF₁ hb₁
  have hg_an : AnalyticOnNhd ℂ g Set.univ := by
    intro z _
    have hneg : AnalyticAt ℂ (fun w : ℂ ↦ fTil (-w)) z :=
      (hfTil_an (-z) (mem_univ _)).comp (analyticAt_id.neg)
    exact ((hfTil_an z (mem_univ _)).sub hneg).div_const
  have hfTil_real (t : ℝ) : fTil (t : ℂ) = cdfCharFun F₁ t := by
    rw [cdfCharFun_apply, charFun_apply_real]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [fTil]
    congr 1
    ring
  have hg_real (t : ℝ) : g (t : ℂ) = ((cdfCharFun F₁ t).im : ℂ) := by
    have hneg : fTil (-(t : ℂ)) = starRingEnd ℂ (cdfCharFun F₁ t) := by
      have hcast : -(t : ℂ) = ((-t : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, hfTil_real (-t), cdfCharFun_apply, charFun_neg, ← cdfCharFun_apply]
    dsimp only [g]
    rw [hfTil_real t, hneg, Complex.sub_conj]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [h2I]
    push_cast
    rfl
  have hg_ne : ∃ z ∈ (Set.univ : Set ℂ), g z ≠ 0 := by
    refine ⟨(t₀ : ℂ), mem_univ _, ?_⟩
    rw [hg_real t₀]
    exact Complex.ofReal_ne_zero.mpr ht₀
  have hZ_ctbl : {z ∈ (Set.univ : Set ℂ) | g z = 0}.Countable :=
    hg_an.countable_setOf_eq_zero isPreconnected_univ hg_ne
  let T : Set ℝ := {t : ℝ | (cdfCharFun F₁ t).im = 0}
  have hT_ctbl : T.Countable :=
    (hZ_ctbl.preimage (f := fun t : ℝ ↦ (t : ℂ)) Complex.ofReal_injective).mono fun t ht ↦ by
      have him0 : (cdfCharFun F₁ t).im = 0 := ht
      simp only [mem_preimage, mem_ofPred_eq, mem_univ, true_and, hg_real t, him0,
        Complex.ofReal_zero]
  let E : Set ℝ := {δ : ℝ | δ ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∃ t : ℝ, (δ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (γ₀ : ℂ)) +
      (1 - (δ : ℂ)) * cdfCharFun F₀ t = 0}
  let φ : ℝ → ℝ := fun t ↦ -(cdfCharFun F₁ t).re / (1 - (cdfCharFun F₁ t).re)
  have hE_sub : E ⊆ φ '' T := by
    rintro δ ⟨hδ, t, ht⟩
    have hshift_eq : (δ : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (γ₀ : ℂ)) +
        (1 - (δ : ℂ)) * cdfCharFun F₀ t =
        Complex.exp (Complex.I * (t : ℂ) * (γ₀ : ℂ)) *
          ((δ : ℂ) + (1 - (δ : ℂ)) * cdfCharFun F₁ t) := by
      rw [← shiftCdf_charFun hF₀ γ₀ t]
      ring
    rw [hshift_eq] at ht
    have h1 : (δ : ℂ) + (1 - (δ : ℂ)) * cdfCharFun F₁ t = 0 :=
      (mul_eq_zero.mp ht).resolve_left (Complex.exp_ne_zero _)
    have him := congrArg Complex.im h1
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.sub_im, Complex.one_im,
      sub_self, zero_mul, zero_add, Complex.sub_re, Complex.one_re, Complex.ofReal_re, add_zero,
      Complex.zero_im] at him
    have h1δ : 1 - δ ≠ 0 := sub_ne_zero.mpr hδ.2.ne'
    have htT : t ∈ T := mul_eq_zero.mp him |>.resolve_left h1δ
    have hre := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.sub_re,
      Complex.one_re, Complex.sub_im, Complex.one_im, sub_self, zero_mul, sub_zero,
      Complex.zero_re] at hre
    have hden : 1 - (cdfCharFun F₁ t).re ≠ 0 := by
      intro hden0
      have hre1 : (cdfCharFun F₁ t).re = 1 := sub_eq_zero.mp hden0 |>.symm
      rw [hre1, mul_one, add_sub_cancel] at hre
      exact one_ne_zero hre
    refine ⟨t, htT, ?_⟩
    dsimp only [φ]
    rw [div_eq_iff hden]
    linarith
  have hE_ctbl : E.Countable := (hT_ctbl.image φ).mono hE_sub
  refine ⟨hE_ctbl, fun {τ} hτ ↦ ?_⟩
  have hunctbl : ¬ (Set.Ioo (0 : ℝ) τ).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff]
    exact not_le.mpr hτ.1
  have hnot_sub : ¬ Set.Ioo (0 : ℝ) τ ⊆ E := fun hsub ↦ hunctbl (hE_ctbl.mono hsub)
  obtain ⟨δ, hδ_tau, hδ_notE⟩ := Set.not_subset.mp hnot_sub
  refine ⟨δ, hδ_tau, fun t ht ↦ hδ_notE ?_⟩
  exact ⟨⟨hδ_tau.1, hδ_tau.2.trans_le hτ.2⟩, t, ht⟩

end Papers.arxiv_2510_24219
