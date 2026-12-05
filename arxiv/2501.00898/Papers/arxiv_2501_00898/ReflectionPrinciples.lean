module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lloyd N. Trefethen, "Numerical computation
   of the Schwarz function", arXiv:2501.00898, https://arxiv.org/abs/2501.00898. Original paper
   copyright (c) 2025 Lloyd N. Trefethen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SchwarzFunction

import PaperLib.Analysis.Complex.RungePeakSeries
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# The Schwarz Function and Reflection Principles Across Analytic Curves

This module formalizes Section 2 and the sub-arc invariance principle of Section 3 of Lloyd N.
Trefethen, *Numerical computation of the Schwarz function* (`arXiv:2501.00898`):

1. **Real-axis Schwarz reflection**: analytic continuation via `TauCeti.schwarzReflection` and
   uniqueness on preconnected symmetric open sets meeting `ℝ`.
2. **Analytic Jordan curves and arcs, and local Schwarz functions**: circular arcs
   `Complex.unitCircleArc`, analytic Jordan curves and arcs (`Complex.IsAnalyticJordanCurve`,
   `Complex.IsAnalyticJordanArc`, `Complex.IsAnalyticJordanCurveOrArc`), local reflection-domain
   and Schwarz-function existence, uniqueness, sub-arc invariance, unit modulus of `deriv S`,
   isometric real differential of `z ↦ conj (S z)`, and persistence of `conj (S (conj (S z))) = z`.
3. **Curve reflection, imaginary variant, and unit-circle maximality**: continuation across `Γ`
   via `Complex.schwarzFunctionReflection`, imaginary boundary reflection
   `Complex.schwarzFunctionImagReflection` (`F (conj (S z)) = conj (-F z)`), and maximality of
   `ℂ \ {0}` among preconnected reflection domains for `Metric.sphere 0 1`.

## Main declarations

* `Papers.arxiv_2501_00898.analyticOnNhd_schwarzReflection_interior`,
  `Papers.arxiv_2501_00898.exists_unique_analyticOnNhd_conj_of_connected`: real-axis Schwarz
  reflection.
* `Papers.arxiv_2501_00898.unitCircleArc`, `Papers.arxiv_2501_00898.injOn_exp_I_Ioo`,
  `Papers.arxiv_2501_00898.IsAnalyticJordanCurve`, `Papers.arxiv_2501_00898.IsAnalyticJordanArc`,
  `Papers.arxiv_2501_00898.IsAnalyticJordanCurveOrArc`: unit-circle arcs and analytic Jordan
  curves/arcs.
* `Papers.arxiv_2501_00898.IsAnalyticJordanCurveOrArc.exists_isReflectionDomain`,
  `Papers.arxiv_2501_00898.IsAnalyticJordanCurveOrArc.exists_analyticOnNhd_schwarzFunction`:
  local existence.
* `Papers.arxiv_2501_00898.eqOn_of_schwarzFunction_on_regularAnalyticCurve`,
  `Papers.arxiv_2501_00898.eqOn_schwarzFunction_of_subset`,
  `Papers.arxiv_2501_00898.norm_deriv_eq_one_of_schwarzFunction`,
  `Papers.arxiv_2501_00898.norm_fderiv_real_reflect_apply_of_schwarzFunction`,
  `Papers.arxiv_2501_00898.conj_comp_conj_eq_self_of_schwarzFunction`: uniqueness, differential,
  and involution.
* `Papers.arxiv_2501_00898.IsReflectionDomain.nonempty_pos_of_nonempty_curve`,
  `Papers.arxiv_2501_00898.IsReflectionDomain.nonempty_neg_of_nonempty_curve`,
  `Papers.arxiv_2501_00898.analyticOnNhd_schwarzFunctionReflection_interior`,
  `Papers.arxiv_2501_00898.exists_unique_analyticOnNhd_reflectionDomain`: curve reflection and
  uniqueness.
* `Papers.arxiv_2501_00898.schwarzFunctionImagReflection`,
  `Papers.arxiv_2501_00898.differentiableOn_schwarzFunctionImagReflection`,
  `Papers.arxiv_2501_00898.analyticOnNhd_schwarzFunctionImagReflection`,
  `Papers.arxiv_2501_00898.schwarzFunctionImagReflection_reflect`,
  `Papers.arxiv_2501_00898.eqOn_schwarzFunctionImagReflection_of_connected`,
  `Papers.arxiv_2501_00898.analyticOnNhd_schwarzFunctionImagReflection_unitCircle_witness`:
  imaginary variant.
* `Papers.arxiv_2501_00898.isAnalyticJordanCurve_unitCircle`,
  `Papers.arxiv_2501_00898.isReflectionDomain_unitCircle_puncturedPlane`,
  `Papers.arxiv_2501_00898.subset_compl_zero_of_isReflectionDomain_unitCircle`: unit-circle
  maximality.

## Source correspondence

Corresponds to `p.tex` (`arXiv:2501.00898`, Sections 2 and 3):
* Eq. (1) (`p.tex` lines 78–105):
  `Papers.arxiv_2501_00898.analyticOnNhd_schwarzReflection_interior`,
  `Papers.arxiv_2501_00898.exists_unique_analyticOnNhd_conj_of_connected`.
* Eq. (2) (`p.tex` lines 129–155, 353–354): `Papers.arxiv_2501_00898.unitCircleArc`,
  `Papers.arxiv_2501_00898.IsAnalyticJordanCurve`, `Papers.arxiv_2501_00898.IsAnalyticJordanArc`,
  `Papers.arxiv_2501_00898.IsAnalyticJordanCurveOrArc`,
  `Papers.arxiv_2501_00898.IsAnalyticJordanCurveOrArc.exists_analyticOnNhd_schwarzFunction`,
  `Papers.arxiv_2501_00898.eqOn_of_schwarzFunction_on_regularAnalyticCurve`,
  `Papers.arxiv_2501_00898.eqOn_schwarzFunction_of_subset`,
  `Papers.arxiv_2501_00898.norm_deriv_eq_one_of_schwarzFunction`,
  `Papers.arxiv_2501_00898.norm_fderiv_real_reflect_apply_of_schwarzFunction`.
* Eq. (3) (`p.tex` lines 157–168):
  `Papers.arxiv_2501_00898.conj_comp_conj_eq_self_of_schwarzFunction`.
* Definition 1, Eqs. (4)–(5) (`p.tex` lines 172–190):
  `Papers.arxiv_2501_00898.IsAnalyticJordanCurveOrArc.exists_isReflectionDomain`,
  `Papers.arxiv_2501_00898.IsReflectionDomain.nonempty_pos_of_nonempty_curve`,
  `Papers.arxiv_2501_00898.IsReflectionDomain.nonempty_neg_of_nonempty_curve`.
* Theorem 2, Eq. (6) (`p.tex` lines 195–211):
  `Papers.arxiv_2501_00898.analyticOnNhd_schwarzFunctionReflection_interior`,
  `Papers.arxiv_2501_00898.exists_unique_analyticOnNhd_reflectionDomain`.
* Eq. (7) (`p.tex` lines 215–221): `Papers.arxiv_2501_00898.schwarzFunctionImagReflection`,
  `Papers.arxiv_2501_00898.differentiableOn_schwarzFunctionImagReflection`,
  `Papers.arxiv_2501_00898.analyticOnNhd_schwarzFunctionImagReflection`,
  `Papers.arxiv_2501_00898.schwarzFunctionImagReflection_reflect`,
  `Papers.arxiv_2501_00898.eqOn_schwarzFunctionImagReflection_of_connected`,
  `Papers.arxiv_2501_00898.analyticOnNhd_schwarzFunctionImagReflection_unitCircle_witness`.
* Unit-circle maximality (`p.tex` lines 231–238):
  `Papers.arxiv_2501_00898.isAnalyticJordanCurve_unitCircle`,
  `Papers.arxiv_2501_00898.isReflectionDomain_unitCircle_puncturedPlane`,
  `Papers.arxiv_2501_00898.subset_compl_zero_of_isReflectionDomain_unitCircle`.
-/

@[expose] public section

namespace Papers.arxiv_2501_00898

open Filter Metric Set Topology Complex
open scoped ComplexConjugate

/-! ### Real-Axis Schwarz Reflection Principle -/

section RealAxisReflection

private lemma union_upper_axis_eq_im_nonneg (Ω : Set ℂ) :
    (Ω ∩ {z : ℂ | 0 < z.im}) ∪ (Ω ∩ {z : ℂ | z.im = 0}) = Ω ∩ {z : ℂ | 0 ≤ z.im} := by
  ext z; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]; constructor
  · rintro (⟨hz, hpos⟩ | ⟨hz, hzero⟩)
    · exact ⟨hz, hpos.le⟩
    · exact ⟨hz, hzero.symm.le⟩
  · rintro ⟨hz, hnonneg⟩
    exact (eq_or_lt_of_le hnonneg).elim (fun h ↦ Or.inr ⟨hz, h.symm⟩) (fun h ↦ Or.inl ⟨hz, h⟩)

private lemma nonempty_upper_of_isOpen_of_nonempty_axis {Ω : Set ℂ} (hΩopen : IsOpen Ω)
    (hΓne : (Ω ∩ {z : ℂ | z.im = 0}).Nonempty) : (Ω ∩ {z : ℂ | 0 < z.im}).Nonempty := by
  obtain ⟨z₀, hz₀Ω, hz₀im⟩ := hΓne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩopen z₀ hz₀Ω
  refine ⟨z₀ + ((r / 2 : ℝ) : ℂ) * Complex.I, hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  · rw [Set.mem_ofPred_eq] at hz₀im ⊢; simp [hz₀im, half_pos hr]

/-- **Schwarz reflection principle across the real axis.** Analytic continuation across
`Ω ∩ {z | z.im = 0}` via `TauCeti.schwarzReflection` on conjugation-symmetric open `Ω`. -/
theorem analyticOnNhd_schwarzReflection_interior {Ω : Set ℂ} {f : ℂ → ℂ}
    (hΩopen : IsOpen Ω) (hΩsymm : Set.MapsTo (starRingEnd ℂ) Ω Ω)
    (hf_an : AnalyticOnNhd ℂ f (interior (Ω ∩ {z : ℂ | 0 < z.im})))
    (hf_cont : ContinuousOn f ((Ω ∩ {z : ℂ | 0 < z.im}) ∪ (Ω ∩ {z : ℂ | z.im = 0})))
    (hf_real : ∀ z ∈ Ω ∩ {z : ℂ | z.im = 0}, (f z).im = 0) :
    AnalyticOnNhd ℂ (TauCeti.schwarzReflection f) Ω ∧
      Set.EqOn (TauCeti.schwarzReflection f) f
        ((Ω ∩ {z : ℂ | 0 < z.im}) ∪ (Ω ∩ {z : ℂ | z.im = 0})) ∧
      ∀ z ∈ Ω, TauCeti.schwarzReflection f (starRingEnd ℂ z) =
        starRingEnd ℂ (TauCeti.schwarzReflection f z) := by
  have hpos_open : IsOpen (Ω ∩ {z : ℂ | 0 < z.im}) :=
    hΩopen.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hf_holo : DifferentiableOn ℂ f (Ω ∩ {z : ℂ | 0 < z.im}) :=
    (hpos_open.interior_eq ▸ hf_an).differentiableOn
  have hf_cont' : ContinuousOn f (Ω ∩ {z : ℂ | 0 ≤ z.im}) :=
    union_upper_axis_eq_im_nonneg Ω ▸ hf_cont
  have hf_real' : ∀ z ∈ Ω, z.im = 0 → (f z).im = 0 := fun z hz hzim ↦ hf_real z ⟨hz, hzim⟩
  refine ⟨(TauCeti.differentiableOn_schwarzReflection_of_symmetric hΩopen hΩsymm hf_cont'
      hf_holo hf_real').analyticOnNhd hΩopen, ?_,
    fun z hz ↦ TauCeti.schwarzReflection_conj_of_real_on_axis hf_real' hz⟩
  rw [union_upper_axis_eq_im_nonneg]
  exact TauCeti.eqOn_schwarzReflection_of_subset_im_nonneg fun _ hz ↦ hz.2

/-- **Existence and uniqueness of real-axis Schwarz reflection** on preconnected symmetric open `Ω`
with `(Ω ∩ {z | z.im = 0}).Nonempty`. -/
theorem exists_unique_analyticOnNhd_conj_of_connected {Ω : Set ℂ} {f : ℂ → ℂ}
    (hΩopen : IsOpen Ω) (hΩconn : IsPreconnected Ω) (hΩsymm : Set.MapsTo (starRingEnd ℂ) Ω Ω)
    (hΓne : (Ω ∩ {z : ℂ | z.im = 0}).Nonempty)
    (hf_an : AnalyticOnNhd ℂ f (interior (Ω ∩ {z : ℂ | 0 < z.im})))
    (hf_cont : ContinuousOn f ((Ω ∩ {z : ℂ | 0 < z.im}) ∪ (Ω ∩ {z : ℂ | z.im = 0})))
    (hf_real : ∀ z ∈ Ω ∩ {z : ℂ | z.im = 0}, (f z).im = 0) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F Ω ∧
      Set.EqOn F f ((Ω ∩ {z : ℂ | 0 < z.im}) ∪ (Ω ∩ {z : ℂ | z.im = 0})) ∧
      (∀ z ∈ Ω, F (starRingEnd ℂ z) = starRingEnd ℂ (F z)) ∧
      ∀ G : ℂ → ℂ, AnalyticOnNhd ℂ G Ω →
        Set.EqOn G f (Ω ∩ {z : ℂ | 0 < z.im}) → Set.EqOn G F Ω := by
  obtain ⟨hF_an, hF_eq, hF_conj⟩ :=
    analyticOnNhd_schwarzReflection_interior hΩopen hΩsymm hf_an hf_cont hf_real
  refine ⟨TauCeti.schwarzReflection f, hF_an, hF_eq, hF_conj, fun G hG_an hG_eq ↦ ?_⟩
  obtain ⟨z₁, hz₁⟩ := nonempty_upper_of_isOpen_of_nonempty_axis hΩopen hΓne
  have hpos_open : IsOpen (Ω ∩ {z : ℂ | 0 < z.im}) :=
    hΩopen.inter (isOpen_lt continuous_const Complex.continuous_im)
  refine hG_an.eqOn_of_preconnected_of_frequently_eq hF_an hΩconn hz₁.1 ?_
  have hev : ∀ᶠ z in 𝓝[≠] z₁, G z = TauCeti.schwarzReflection f z := by
    filter_upwards [nhdsWithin_le_nhds (hpos_open.mem_nhds hz₁)] with z hz
    rw [hG_eq hz, hF_eq (Or.inl hz)]
  exact hev.frequently

end RealAxisReflection

/-! ### Analytic Jordan Curves and Arcs, and Local Schwarz Function -/

section AnalyticJordanCurvesAndArcs

/-- The open arc of the unit circle `{exp (I * t) | t ∈ Set.Ioo a b}` parametrized by `(a, b)`. -/
noncomputable def unitCircleArc (a b : ℝ) : Set ℂ :=
  (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) '' Set.Ioo a b

/-- Unfolded definition of `unitCircleArc`. -/
theorem unitCircleArc_def (a b : ℝ) :
    unitCircleArc a b = (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) '' Set.Ioo a b := rfl

@[simp, grind =] theorem mem_unitCircleArc {a b : ℝ} {z : ℂ} :
    z ∈ unitCircleArc a b ↔ ∃ t ∈ Set.Ioo a b, Complex.exp (Complex.I * (t : ℂ)) = z := Iff.rfl

/-- Every open unit-circle arc lies on `Metric.sphere 0 1`. -/
theorem unitCircleArc_subset_sphere (a b : ℝ) : unitCircleArc a b ⊆ Metric.sphere (0 : ℂ) 1 := by
  rintro _ ⟨t, _, rfl⟩; rw [mem_sphere_zero_iff_norm]; exact Complex.norm_exp_I_mul_ofReal t

/-- For `a < b`, `unitCircleArc a b` is nonempty. -/
theorem unitCircleArc_nonempty {a b : ℝ} (hab : a < b) : (unitCircleArc a b).Nonempty :=
  (Set.nonempty_Ioo.mpr hab).image _

/-- `t ↦ exp (I * t)` is injective on `(a, b)` whenever `b - a ≤ 2 * Real.pi`. -/
theorem injOn_exp_I_Ioo {a b : ℝ} (hlen : b - a ≤ 2 * Real.pi) :
    Set.InjOn (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) (Set.Ioo a b) := by
  intro t₁ ht₁ t₂ ht₂ h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hdiff_c : ((t₁ - t₂ : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi) :=
    mul_left_cancel₀ Complex.I_ne_zero (by push_cast; linear_combination hk)
  have hdiff_r : t₁ - t₂ = (k : ℝ) * (2 * Real.pi) := by exact_mod_cast congrArg Complex.re hdiff_c
  have habs_lt : |t₁ - t₂| < 2 * Real.pi :=
    abs_lt.mpr ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.2, ht₂.1]⟩
  have hk0 : k = 0 := by
    by_contra hk_ne
    have hk_one : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
    rw [hdiff_r, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at habs_lt
    nlinarith [Real.pi_pos]
  have hsub0 : t₁ - t₂ = 0 := by simp [hdiff_r, hk0]
  linarith

/-- Image of `Metric.sphere 0 1` under an injective complex-analytic map `φ` with nonvanishing
derivative on an open neighborhood of `Metric.sphere 0 1`. -/
def IsAnalyticJordanCurve (Γ : Set ℂ) : Prop :=
  ∃ (U : Set ℂ) (φ : ℂ → ℂ),
    IsOpen U ∧ Metric.sphere (0 : ℂ) 1 ⊆ U ∧ AnalyticOnNhd ℂ φ U ∧ Set.InjOn φ U ∧
      (∀ w ∈ Metric.sphere (0 : ℂ) 1, deriv φ w ≠ 0) ∧ Γ = φ '' Metric.sphere (0 : ℂ) 1

/-- Unfolded characterization of `IsAnalyticJordanCurve`. -/
theorem isAnalyticJordanCurve_def (Γ : Set ℂ) :
    IsAnalyticJordanCurve Γ ↔ ∃ (U : Set ℂ) (φ : ℂ → ℂ),
      IsOpen U ∧ Metric.sphere (0 : ℂ) 1 ⊆ U ∧ AnalyticOnNhd ℂ φ U ∧ Set.InjOn φ U ∧
        (∀ w ∈ Metric.sphere (0 : ℂ) 1, deriv φ w ≠ 0) ∧ Γ = φ '' Metric.sphere (0 : ℂ) 1 := Iff.rfl

/-- Image of `unitCircleArc a b` (`a < b`, `b - a ≤ 2 * Real.pi`) under an injective
complex-analytic map `φ` with nonvanishing derivative on an open neighborhood of the arc. -/
def IsAnalyticJordanArc (Γ : Set ℂ) : Prop :=
  ∃ (a b : ℝ) (U : Set ℂ) (φ : ℂ → ℂ),
    a < b ∧ b - a ≤ 2 * Real.pi ∧ IsOpen U ∧ unitCircleArc a b ⊆ U ∧ AnalyticOnNhd ℂ φ U ∧
      Set.InjOn φ U ∧ (∀ w ∈ unitCircleArc a b, deriv φ w ≠ 0) ∧ Γ = φ '' unitCircleArc a b

/-- Unfolded characterization of `IsAnalyticJordanArc`. -/
theorem isAnalyticJordanArc_def (Γ : Set ℂ) :
    IsAnalyticJordanArc Γ ↔ ∃ (a b : ℝ) (U : Set ℂ) (φ : ℂ → ℂ),
      a < b ∧ b - a ≤ 2 * Real.pi ∧ IsOpen U ∧ unitCircleArc a b ⊆ U ∧ AnalyticOnNhd ℂ φ U ∧
        Set.InjOn φ U ∧ (∀ w ∈ unitCircleArc a b, deriv φ w ≠ 0) ∧ Γ = φ '' unitCircleArc a b :=
  Iff.rfl

/-- Analytic Jordan curve or analytic Jordan arc in `ℂ`. -/
def IsAnalyticJordanCurveOrArc (Γ : Set ℂ) : Prop :=
  IsAnalyticJordanCurve Γ ∨ IsAnalyticJordanArc Γ

/-- Unfolded characterization of `IsAnalyticJordanCurveOrArc`. -/
theorem isAnalyticJordanCurveOrArc_def (Γ : Set ℂ) :
    IsAnalyticJordanCurveOrArc Γ ↔ IsAnalyticJordanCurve Γ ∨ IsAnalyticJordanArc Γ := Iff.rfl

/-- Every analytic Jordan curve is nonempty. -/
theorem IsAnalyticJordanCurve.nonempty {Γ : Set ℂ} (hΓ : IsAnalyticJordanCurve Γ) : Γ.Nonempty := by
  obtain ⟨_, φ, _, _, _, _, _, rfl⟩ := hΓ; exact ⟨φ 1, 1, by simp, rfl⟩

/-- Every analytic Jordan arc is nonempty. -/
theorem IsAnalyticJordanArc.nonempty {Γ : Set ℂ} (hΓ : IsAnalyticJordanArc Γ) : Γ.Nonempty := by
  obtain ⟨a, b, _, φ, hab, _, _, _, _, _, _, rfl⟩ := hΓ; exact (unitCircleArc_nonempty hab).image φ

/-- Every analytic Jordan curve or arc is nonempty. -/
theorem IsAnalyticJordanCurveOrArc.nonempty {Γ : Set ℂ} (hΓ : IsAnalyticJordanCurveOrArc Γ) :
    Γ.Nonempty := hΓ.elim IsAnalyticJordanCurve.nonempty IsAnalyticJordanArc.nonempty

/-- Every analytic Jordan curve is a regular analytic curve. -/
theorem IsAnalyticJordanCurve.isRegularAnalyticCurve {Γ : Set ℂ} (hΓ : IsAnalyticJordanCurve Γ) :
    IsRegularAnalyticCurve Γ := by
  obtain ⟨U, φ, hU, hSU, hφ, hinj, hderiv, rfl⟩ := hΓ
  exact isRegularAnalyticCurve_of_circle_image hU hSU hφ.differentiableOn hinj hderiv

/-- Every analytic Jordan arc is a regular analytic curve. -/
theorem IsAnalyticJordanArc.isRegularAnalyticCurve {Γ : Set ℂ} (hΓ : IsAnalyticJordanArc Γ) :
    IsRegularAnalyticCurve Γ := by
  obtain ⟨a, b, U, φ, _, _, hU, hAU, hφ, hinj, hderiv, rfl⟩ := hΓ
  exact isRegularAnalyticCurve_of_circle_arc_image hU hAU hφ.differentiableOn hinj
    fun t ht ↦ hderiv _ ⟨t, ht, rfl⟩

/-- Every analytic Jordan curve or arc is a regular analytic curve. -/
theorem IsAnalyticJordanCurveOrArc.isRegularAnalyticCurve {Γ : Set ℂ}
    (hΓ : IsAnalyticJordanCurveOrArc Γ) : IsRegularAnalyticCurve Γ :=
  hΓ.elim IsAnalyticJordanCurve.isRegularAnalyticCurve IsAnalyticJordanArc.isRegularAnalyticCurve

private lemma exists_isOpen_inter_sphere_eq_unitCircleArc {a b : ℝ}
    (hab : a < b) (hlen : b - a ≤ 2 * Real.pi) :
    ∃ W : Set ℂ, IsOpen W ∧ unitCircleArc a b = W ∩ Metric.sphere (0 : ℂ) 1 := by
  let m : ℝ := (a + b) / 2
  let h : ℝ := (b - a) / 2
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hh_le : h ≤ Real.pi := by dsimp [h]; linarith
  let W : Set ℂ := {z : ℂ | Real.cos h < (z * Complex.exp (-Complex.I * (m : ℂ))).re}
  refine ⟨W, isOpen_lt continuous_const
    (Complex.continuous_re.comp (continuous_id.mul continuous_const)), ?_⟩
  ext z; constructor
  · intro hz; refine ⟨?_, unitCircleArc_subset_sphere a b hz⟩
    obtain ⟨t, ht, rfl⟩ := hz
    change Real.cos h <
      (Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (m : ℂ))).re
    have hprod : Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (m : ℂ)) =
        Complex.exp (((t - m : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hprod, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs (t - m)]
    have habs_lt : |t - m| < h := by
      rw [abs_lt]; dsimp [m, h]; constructor <;> linarith [ht.1, ht.2]
    exact Real.strictAntiOn_cos ⟨abs_nonneg _, habs_lt.le.trans hh_le⟩ ⟨hh_pos.le, hh_le⟩ habs_lt
  · rintro ⟨hzW, hzS⟩; rw [mem_sphere_zero_iff_norm] at hzS
    let u : ℂ := z * Complex.exp (-Complex.I * (m : ℂ))
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_mul, hzS, one_mul,
        show -Complex.I * (m : ℂ) = Complex.I * ((-m : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal]
    let s : ℝ := Complex.arg u
    have hs_abs : |s| ≤ Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg u).le, Complex.arg_le_pi u⟩
    have hu_eq : Complex.exp ((s : ℂ) * Complex.I) = u := by
      have harg := Complex.norm_mul_exp_arg_mul_I u; rwa [hu_norm, ofReal_one, one_mul] at harg
    have hcos_lt : Real.cos h < Real.cos |s| := by
      have hre : u.re = Real.cos s := by rw [← hu_eq, Complex.exp_ofReal_mul_I_re]
      rw [Real.cos_abs, ← hre]; exact hzW
    have hs_lt : |s| < h := by
      by_contra hge; push Not at hge
      linarith [Real.strictAntiOn_cos.antitoneOn ⟨hh_pos.le, hh_le⟩ ⟨abs_nonneg s, hs_abs⟩ hge]
    rw [abs_lt] at hs_lt
    refine ⟨m + s, by dsimp [m, h] at hs_lt ⊢; constructor <;> linarith [hs_lt.1, hs_lt.2], ?_⟩
    have hexp : Complex.exp (Complex.I * ((m + s : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ)) * u := by
      rw [← hu_eq, mul_comm (s : ℂ) Complex.I, ← Complex.exp_add]; congr 1; push_cast; ring
    dsimp only; rw [hexp]; dsimp [u]
    rw [mul_comm z _, ← mul_assoc, ← Complex.exp_add,
      show Complex.I * (m : ℂ) + -Complex.I * (m : ℂ) = 0 by ring, Complex.exp_zero, one_mul]

private lemma exists_reflectionDomain_of_open_inter_sphere {A W U : Set ℂ} {φ : ℂ → ℂ}
    (hReg : IsRegularAnalyticCurve (φ '' A))
    (hW : IsOpen W) (hAW : A = W ∩ Metric.sphere (0 : ℂ) 1)
    (hU : IsOpen U) (hAU : A ⊆ U) (hφ : AnalyticOnNhd ℂ φ U) (hinj : Set.InjOn φ U) :
    ∃ (Ω Ωpos Ωneg : Set ℂ) (S : ℂ → ℂ),
      IsReflectionDomain Ω Ωpos Ωneg (φ '' A) S ∧ AnalyticOnNhd ℂ S Ω := by
  let ι : ℂ → ℂ := fun w ↦ (starRingEnd ℂ w)⁻¹
  have hι_inv : Function.Involutive ι := fun w ↦ by simp [ι]
  have hι_sphere : ∀ w ∈ Metric.sphere (0 : ℂ) 1, ι w = w := fun w hw ↦ by
    have hnorm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have hmul : w * starRingEnd ℂ w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, ofReal_one]
    exact (eq_inv_of_mul_eq_one_left hmul).symm
  let U₀ : Set ℂ := (U ∩ W) ∩ {0}ᶜ
  have hU₀_open : IsOpen U₀ := (hU.inter hW).inter isOpen_compl_singleton
  have hι_cont : ContinuousOn ι {0}ᶜ :=
    continuousOn_inv₀.comp Complex.continuous_conj.continuousOn
      fun w hw ↦ (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hw
  let U₁ : Set ℂ := U₀ ∩ ({0}ᶜ ∩ ι ⁻¹' U₀)
  have hU₁_open : IsOpen U₁ :=
    hU₀_open.inter (hι_cont.isOpen_inter_preimage isOpen_compl_singleton hU₀_open)
  have hU₁_sub_U : U₁ ⊆ U := fun _ hw ↦ hw.1.1.1
  have hU₁_ne_zero : ∀ w ∈ U₁, w ≠ 0 := fun _ hw ↦ hw.1.2
  have hι_maps : Set.MapsTo ι U₁ U₁ := fun w hw ↦
    ⟨hw.2.2, inv_ne_zero ((map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hw.1.2),
      show ι (ι w) ∈ U₀ by rw [hι_inv w]; exact hw.1⟩
  have hU₁_sphere : U₁ ∩ Metric.sphere (0 : ℂ) 1 = A := by
    ext w; constructor
    · rintro ⟨hwU₁, hwS⟩; rw [hAW]; exact ⟨hwU₁.1.1.2, hwS⟩
    · intro hwA
      have hwS : w ∈ Metric.sphere (0 : ℂ) 1 := (hAW ▸ hwA).2
      have hw0 : w ≠ 0 := norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hwS) ▸ zero_lt_one)
      have hwU₀ : w ∈ U₀ := ⟨⟨hAU hwA, (hAW ▸ hwA).1⟩, hw0⟩
      exact ⟨⟨hwU₀, hw0, show ι w ∈ U₀ by rwa [hι_sphere w hwS]⟩, hwS⟩
  let U₁_pos : Set ℂ := U₁ ∩ {w : ℂ | ‖w‖ < 1}
  let U₁_neg : Set ℂ := U₁ ∩ {w : ℂ | 1 < ‖w‖}
  have hφ_diff₁ : DifferentiableOn ℂ φ U₁ := hφ.differentiableOn.mono hU₁_sub_U
  have hinj₁ : Set.InjOn φ U₁ := hinj.mono hU₁_sub_U
  let Ω : Set ℂ := φ '' U₁
  let Ω_pos : Set ℂ := φ '' U₁_pos
  let Ω_neg : Set ℂ := φ '' U₁_neg
  have hΩ_open : IsOpen Ω :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hU₁_open hφ_diff₁ hinj₁
  have hΩ_pos_open : IsOpen Ω_pos :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn
      (hU₁_open.inter (isOpen_lt continuous_norm continuous_const))
      (hφ_diff₁.mono inter_subset_left) (hinj₁.mono inter_subset_left)
  have hΩ_neg_open : IsOpen Ω_neg :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn
      (hU₁_open.inter (isOpen_lt continuous_const continuous_norm))
      (hφ_diff₁.mono inter_subset_left) (hinj₁.mono inter_subset_left)
  let ψ : ℂ → ℂ := Function.invFunOn φ U₁
  have hψ_diff : DifferentiableOn ℂ ψ Ω := hφ_diff₁.invFunOn hU₁_open hinj₁
  let S : ℂ → ℂ := fun z ↦ starRingEnd ℂ (φ (ι (ψ z)))
  have hS_diff : DifferentiableOn ℂ S Ω := by
    rintro _ ⟨w, hw, rfl⟩
    have hw_left : ψ (φ w) = w := hinj₁.leftInvOn_invFunOn hw
    have hψ_at : DifferentiableAt ℂ ψ (φ w) :=
      hψ_diff.differentiableAt (hΩ_open.mem_nhds ⟨w, hw, rfl⟩)
    have hcw_ne : starRingEnd ℂ w ≠ 0 :=
      (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr (hU₁_ne_zero w hw)
    have hφ_inv_at : DifferentiableAt ℂ (fun ζ ↦ φ ζ⁻¹) (starRingEnd ℂ w) :=
      (hφ_diff₁.differentiableAt (hU₁_open.mem_nhds (hι_maps hw))).comp (starRingEnd ℂ w)
        (differentiableAt_inv hcw_ne)
    have hg_at : DifferentiableAt ℂ
        (starRingEnd ℂ ∘ (fun ζ ↦ φ ζ⁻¹) ∘ starRingEnd ℂ) (ψ (φ w)) :=
      hw_left.symm ▸ (differentiableAt_conj_conj_iff (f := fun ζ ↦ φ ζ⁻¹) (x := w)).mpr hφ_inv_at
    exact (hg_at.comp (φ w) hψ_at).differentiableWithinAt
  have hrefl_φ : ∀ w ∈ U₁, starRingEnd ℂ (S (φ w)) = φ (ι w) := fun w hw ↦ by
    dsimp [S, ψ]; rw [hinj₁.leftInvOn_invFunOn hw, starRingEnd_self_apply]
  have hι_pos_neg : ι '' U₁_pos = U₁_neg := by
    ext u; constructor
    · rintro ⟨w, ⟨hwU₁, hw1⟩, rfl⟩; refine ⟨hι_maps hwU₁, ?_⟩
      rw [Set.mem_ofPred_eq] at hw1 ⊢; dsimp [ι]; rw [norm_inv, Complex.norm_conj]
      exact (one_lt_inv₀ (norm_pos_iff.mpr (hU₁_ne_zero w hwU₁))).mpr hw1
    · rintro ⟨huU₁, hu1⟩; refine ⟨ι u, ⟨hι_maps huU₁, ?_⟩, hι_inv u⟩
      rw [Set.mem_ofPred_eq] at hu1 ⊢; dsimp [ι]; rw [norm_inv, Complex.norm_conj]
      exact inv_lt_one_of_one_lt₀ hu1
  have hι_neg_pos : ι '' U₁_neg = U₁_pos := by
    rw [← hι_pos_neg, ← image_comp, hι_inv.comp_self, image_id]
  refine ⟨Ω, Ω_pos, Ω_neg, S, ?_, hS_diff.analyticOnNhd hΩ_open⟩
  refine {
    isOpen_domain := hΩ_open, isOpen_pos := hΩ_pos_open, isOpen_neg := hΩ_neg_open,
    isRegularAnalyticCurve := hReg, subset_domain := hU₁_sphere ▸ image_mono inter_subset_left,
    pos_subset := image_mono inter_subset_left, neg_subset := image_mono inter_subset_left,
    differentiableOn_S := hS_diff, union_eq := ?_, disjoint_pos_neg := ?_, disjoint_pos_curve := ?_,
    disjoint_neg_curve := ?_, S_eq_conj_on_curve := ?_, reflect_pos_eq_neg := ?_,
    reflect_neg_eq_pos := ?_, reflect_involutive := ?_ }
  · rw [← hU₁_sphere, ← image_union, ← image_union]; congr 1; ext w
    simp only [U₁_pos, U₁_neg, mem_union, mem_inter_iff, mem_ofPred_eq, mem_sphere_zero_iff_norm]
    exact ⟨by rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw, fun hw ↦
      (lt_trichotomy ‖w‖ 1).elim (fun h ↦ Or.inl (Or.inl ⟨hw, h⟩))
        fun h ↦ h.elim (fun h ↦ Or.inl (Or.inr ⟨hw, h⟩)) fun h ↦ Or.inr ⟨hw, h⟩⟩
  · refine Set.disjoint_left.mpr ?_; rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
    exact lt_asymm (show ‖w₁‖ < 1 from hw₁.2) ((hinj₁ hw₁.1 hw₂.1 heq.symm) ▸ hw₂.2)
  · rw [← hU₁_sphere]; refine Set.disjoint_left.mpr ?_; rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
    exact (show ‖w₁‖ < 1 from hw₁.2).ne
      ((hinj₁ hw₁.1 hw₂.1 heq.symm) ▸ mem_sphere_zero_iff_norm.mp hw₂.2)
  · rw [← hU₁_sphere]; refine Set.disjoint_left.mpr ?_; rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
    exact (show 1 < ‖w₁‖ from hw₁.2).ne'
      ((hinj₁ hw₁.1 hw₂.1 heq.symm) ▸ mem_sphere_zero_iff_norm.mp hw₂.2)
  · rw [← hU₁_sphere]; rintro _ ⟨w, ⟨hwU₁, hwS⟩, rfl⟩
    have hfix := hrefl_φ w hwU₁; rw [hι_sphere w hwS] at hfix
    simpa using congrArg (starRingEnd ℂ) hfix
  · ext z; refine ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; dsimp only [Ω_neg]
                      rw [hrefl_φ w hw.1, ← hι_pos_neg]; exact ⟨ι w, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨u, hu, rfl⟩; rw [← hι_pos_neg] at hu
    obtain ⟨w, hw, rfl⟩ := hu; exact ⟨φ w, ⟨w, hw, rfl⟩, hrefl_φ w hw.1⟩
  · ext z; refine ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; dsimp only [Ω_pos]
                      rw [hrefl_φ w hw.1, ← hι_neg_pos]; exact ⟨ι w, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨u, hu, rfl⟩; rw [← hι_neg_pos] at hu
    obtain ⟨w, hw, rfl⟩ := hu; exact ⟨φ w, ⟨w, hw, rfl⟩, hrefl_φ w hw.1⟩
  · rintro _ ⟨w, hw, rfl⟩; rw [hrefl_φ w hw, hrefl_φ (ι w) (hι_maps hw), hι_inv w]

/-- **Existence of a local reflection domain and complex-analytic Schwarz function.** -/
theorem IsAnalyticJordanCurveOrArc.exists_isReflectionDomain {Γ : Set ℂ}
    (hΓ : IsAnalyticJordanCurveOrArc Γ) :
    ∃ (Ω Ωpos Ωneg : Set ℂ) (S : ℂ → ℂ),
      IsReflectionDomain Ω Ωpos Ωneg Γ S ∧ AnalyticOnNhd ℂ S Ω := by
  have hReg : IsRegularAnalyticCurve Γ := hΓ.isRegularAnalyticCurve
  rcases hΓ with ⟨U, φ, hU, hSU, hφ, hinj, _, rfl⟩ |
    ⟨a, b, U, φ, hab, hlen, hU, hAU, hφ, hinj, _, rfl⟩
  · exact exists_reflectionDomain_of_open_inter_sphere hReg isOpen_univ
      (univ_inter _).symm hU hSU hφ hinj
  · obtain ⟨W, hW, hAW⟩ := exists_isOpen_inter_sphere_eq_unitCircleArc hab hlen
    exact exists_reflectionDomain_of_open_inter_sphere hReg hW hAW hU hAU hφ hinj

/-- **Local existence of the Schwarz function** `S z = conj z` on an open neighborhood of `Γ`. -/
theorem IsAnalyticJordanCurveOrArc.exists_analyticOnNhd_schwarzFunction {Γ : Set ℂ}
    (hΓ : IsAnalyticJordanCurveOrArc Γ) :
    ∃ (Ω : Set ℂ) (S : ℂ → ℂ),
      IsOpen Ω ∧ Γ ⊆ Ω ∧ AnalyticOnNhd ℂ S Ω ∧ ∀ z ∈ Γ, S z = starRingEnd ℂ z := by
  obtain ⟨Ω, _, _, S, hdom, hS_an⟩ := hΓ.exists_isReflectionDomain
  exact ⟨Ω, S, hdom.isOpen_domain, hdom.subset_domain, hS_an, hdom.S_eq_conj_on_curve⟩

private lemma eqOn_of_analyticOnNhd_of_eq_on_regularAnalyticCurve {Γ B : Set ℂ} {f₁ f₂ : ℂ → ℂ}
    (hΓ : IsRegularAnalyticCurve Γ) (hBopen : IsOpen B) (hBconn : IsPreconnected B)
    (hBΓ : (B ∩ Γ).Nonempty) (hf₁ : AnalyticOnNhd ℂ f₁ B) (hf₂ : AnalyticOnNhd ℂ f₂ B)
    (heq : ∀ z ∈ B ∩ Γ, f₁ z = f₂ z) : Set.EqOn f₁ f₂ B := by
  obtain ⟨z₀, hz₀B, hz₀Γ⟩ := hBΓ
  obtain ⟨r, V, φ, hr, _, _, hφ_diff, hφ0, _, hφ_bij, hVΓ⟩ :=
    (isRegularAnalyticCurve_def Γ).mp hΓ z₀ hz₀Γ
  refine hf₁.eqOn_of_preconnected_of_frequently_eq hf₂ hBconn hz₀B ?_
  rw [Filter.frequently_iff]; intro s hs
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.mp hs
  have hφ_cont : ContinuousAt φ 0 := hφ_diff.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hr)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem (Metric.ball_mem_nhds 0 hr) (hφ_cont.preimage_mem_nhds
      (by rw [hφ0]; exact Filter.inter_mem (hBopen.mem_nhds hz₀B) (Metric.ball_mem_nhds z₀ hε)))
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ
  have ht_δ : (t : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact half_lt_self hδ
  have ht_r : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := (hδ_sub ht_δ).1
  have hφt_Bε : φ (t : ℂ) ∈ B ∩ Metric.ball z₀ ε := (hδ_sub ht_δ).2
  have hφt_ne : φ (t : ℂ) ≠ z₀ := fun h_eq ↦ by
    have ht0 : (t : ℂ) = 0 := hφ_bij.injOn ht_r (Metric.mem_ball_self hr) (h_eq.trans hφ0.symm)
    exact absurd (congrArg Complex.re ht0) (by simpa using ht_pos.ne')
  have hφt_Γ : φ (t : ℂ) ∈ Γ :=
    (show φ (t : ℂ) ∈ V ∩ Γ by rw [hVΓ]; exact ⟨(t : ℂ), ⟨ht_r, Complex.ofReal_im t⟩, rfl⟩).2
  exact ⟨φ (t : ℂ), hεs ⟨hφt_Bε.2, hφt_ne⟩, heq _ ⟨hφt_Bε.1, hφt_Γ⟩⟩

/-- **Uniqueness of the Schwarz function** on preconnected open sets meeting `Γ`. -/
theorem eqOn_of_schwarzFunction_on_regularAnalyticCurve {Γ B : Set ℂ} {S₁ S₂ : ℂ → ℂ}
    (hΓ : IsRegularAnalyticCurve Γ) (hBopen : IsOpen B) (hBconn : IsPreconnected B)
    (hBΓ : (B ∩ Γ).Nonempty) (hS₁ : AnalyticOnNhd ℂ S₁ B) (hS₂ : AnalyticOnNhd ℂ S₂ B)
    (heq₁ : ∀ z ∈ B ∩ Γ, S₁ z = starRingEnd ℂ z) (heq₂ : ∀ z ∈ B ∩ Γ, S₂ z = starRingEnd ℂ z) :
    Set.EqOn S₁ S₂ B :=
  eqOn_of_analyticOnNhd_of_eq_on_regularAnalyticCurve hΓ hBopen hBconn hBΓ hS₁ hS₂
    fun z hz ↦ (heq₁ z hz).trans (heq₂ z hz).symm

/-- **Sub-arc invariance of the Schwarz function** when `Γ₁ ⊆ Γ₂` with `Γ₁` regular analytic. -/
theorem eqOn_schwarzFunction_of_subset {Γ₁ Γ₂ B : Set ℂ} {S₁ S₂ : ℂ → ℂ}
    (hΓ₁ : IsRegularAnalyticCurve Γ₁) (hsub : Γ₁ ⊆ Γ₂) (hBopen : IsOpen B)
    (hBconn : IsPreconnected B) (hBΓ₁ : (B ∩ Γ₁).Nonempty)
    (hS₁ : AnalyticOnNhd ℂ S₁ B) (hS₂ : AnalyticOnNhd ℂ S₂ B)
    (heq₁ : ∀ z ∈ B ∩ Γ₁, S₁ z = starRingEnd ℂ z) (heq₂ : ∀ z ∈ B ∩ Γ₂, S₂ z = starRingEnd ℂ z) :
    Set.EqOn S₁ S₂ B :=
  eqOn_of_schwarzFunction_on_regularAnalyticCurve hΓ₁ hBopen hBconn hBΓ₁ hS₁ hS₂ heq₁
    fun z hz ↦ heq₂ z ⟨hz.1, hsub hz.2⟩

/-- **Unit modulus `‖deriv S z₀‖ = 1` of the Schwarz function along `Γ`.** -/
theorem norm_deriv_eq_one_of_schwarzFunction {Γ B : Set ℂ} {S : ℂ → ℂ} {z₀ : ℂ}
    (hΓ : IsRegularAnalyticCurve Γ) (hBopen : IsOpen B) (hS : AnalyticOnNhd ℂ S B)
    (heq : ∀ z ∈ B ∩ Γ, S z = starRingEnd ℂ z) (hz₀ : z₀ ∈ B ∩ Γ) : ‖deriv S z₀‖ = 1 := by
  obtain ⟨r, V, φ, hr, _, _, hφ_diff, hφ0, hφ'0, _, hVΓ⟩ :=
    (isRegularAnalyticCurve_def Γ).mp hΓ z₀ hz₀.2
  have hφ_cont : ContinuousAt φ 0 := hφ_diff.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hr)
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem (Metric.ball_mem_nhds 0 hr)
      (hφ_cont.preimage_mem_nhds (by rw [hφ0]; exact hBopen.mem_nhds hz₀.1))
  have hφ_ρ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) ρ) := hφ_diff.mono fun w hw ↦ (hρ_sub hw).1
  let G₁ : ℂ → ℂ := S ∘ φ
  let G₂ : ℂ → ℂ := starRingEnd ℂ ∘ φ ∘ starRingEnd ℂ
  have hG₁_diff : DifferentiableOn ℂ G₁ (Metric.ball (0 : ℂ) ρ) :=
    hS.differentiableOn.comp hφ_ρ fun w hw ↦ (hρ_sub hw).2
  have hG₂_diff : DifferentiableOn ℂ G₂ (Metric.ball (0 : ℂ) ρ) := fun w hw ↦ by
    have hconj_mem : starRingEnd ℂ w ∈ Metric.ball (0 : ℂ) ρ := by
      rwa [mem_ball, ← map_zero (starRingEnd ℂ), Complex.dist_conj_conj]
    exact (differentiableAt_conj_conj_iff.mpr
      (hφ_ρ.differentiableAt (Metric.isOpen_ball.mem_nhds hconj_mem))).differentiableWithinAt
  have hG_eq : Set.EqOn G₁ G₂ (Metric.ball (0 : ℂ) ρ) := by
    refine (hG₁_diff.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      (hG₂_diff.analyticOnNhd Metric.isOpen_ball) (convex_ball (0 : ℂ) ρ).isPreconnected
      (Metric.mem_ball_self hρ) ?_
    rw [Filter.frequently_iff]; intro s hs
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.mp hs
    let t : ℝ := min ε ρ / 2
    have ht_pos : 0 < t := half_pos (lt_min hε hρ)
    have ht_ρ : (t : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      dsimp [t]; linarith [min_le_right ε ρ]
    have ht_ε : (t : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      dsimp [t]; linarith [min_le_left ε ρ]
    refine ⟨(t : ℂ), hεs ⟨ht_ε, by simpa using ht_pos.ne'⟩, ?_⟩
    have hφt_Γ : φ (t : ℂ) ∈ Γ :=
      (show φ (t : ℂ) ∈ V ∩ Γ by
        rw [hVΓ]; exact ⟨(t : ℂ), ⟨(hρ_sub ht_ρ).1, Complex.ofReal_im t⟩, rfl⟩).2
    dsimp [G₁, G₂]; rw [Complex.conj_ofReal, heq (φ (t : ℂ)) ⟨(hρ_sub ht_ρ).2, hφt_Γ⟩]
  have hderiv_eq : deriv G₁ 0 = deriv G₂ 0 :=
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hρ) hG_eq)
  have hS_at : DifferentiableAt ℂ S (φ 0) := by
    rw [hφ0]; exact hS.differentiableOn.differentiableAt (hBopen.mem_nhds hz₀.1)
  have hdG₁ : deriv G₁ 0 = deriv S z₀ * deriv φ 0 := by
    rw [← hφ0]; exact deriv_comp 0 hS_at (hφ_diff.differentiableAt (Metric.ball_mem_nhds 0 hr))
  have hdG₂ : deriv G₂ 0 = starRingEnd ℂ (deriv φ 0) := by simp [G₂]
  have hnorm_eq : ‖deriv S z₀‖ * ‖deriv φ 0‖ = 1 * ‖deriv φ 0‖ := by
    rw [← norm_mul, ← hdG₁, hderiv_eq, hdG₂, Complex.norm_conj, one_mul]
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hφ'0) hnorm_eq

/-- **Euclidean isometric real differential of `z ↦ conj (S z)` along `Γ`.** -/
theorem norm_fderiv_real_reflect_apply_of_schwarzFunction {Γ B : Set ℂ} {S : ℂ → ℂ} {z₀ : ℂ}
    (hΓ : IsRegularAnalyticCurve Γ) (hBopen : IsOpen B) (hS : AnalyticOnNhd ℂ S B)
    (heq : ∀ z ∈ B ∩ Γ, S z = starRingEnd ℂ z) (hz₀ : z₀ ∈ B ∩ Γ) (v : ℂ) :
    ‖fderiv ℝ (fun z ↦ starRingEnd ℂ (S z)) z₀ v‖ = ‖v‖ := by
  have hS_deriv : HasDerivAt S (deriv S z₀) z₀ :=
    (hS.differentiableOn.differentiableAt (hBopen.mem_nhds hz₀.1)).hasDerivAt
  have hrefl_fderiv : HasFDerivAt (fun z ↦ starRingEnd ℂ (S z))
      (Complex.conjCLE.toContinuousLinearMap.comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv S z₀)).restrictScalars ℝ)) z₀ :=
    Complex.conjCLE.hasFDerivAt.comp z₀ (hS_deriv.hasFDerivAt.restrictScalars ℝ)
  rw [hrefl_fderiv.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.norm_conj, norm_mul]
  rw [mul_comm ‖v‖, norm_deriv_eq_one_of_schwarzFunction hΓ hBopen hS heq hz₀, one_mul]

/-- **Involution persistence `conj (S (conj (S z))) = z`** when `S` continues to `B` and `B'`. -/
theorem conj_comp_conj_eq_self_of_schwarzFunction {Γ B B' : Set ℂ} {S : ℂ → ℂ}
    (hΓ : IsRegularAnalyticCurve Γ) (hBopen : IsOpen B) (hBconn : IsPreconnected B)
    (hBΓ : (B ∩ Γ).Nonempty) (hB'open : IsOpen B')
    (hmaps : (fun z ↦ starRingEnd ℂ (S z)) '' B ⊆ B')
    (hSB : AnalyticOnNhd ℂ S B) (hSB' : AnalyticOnNhd ℂ S B')
    (heq : ∀ z ∈ B ∩ Γ, S z = starRingEnd ℂ z) :
    ∀ z ∈ B, starRingEnd ℂ (S (starRingEnd ℂ (S z))) = z := by
  let F : ℂ → ℂ := fun z ↦ starRingEnd ℂ (S (starRingEnd ℂ (S z)))
  have hF_diff : DifferentiableOn ℂ F B := fun z hz ↦ by
    have hS_z : DifferentiableAt ℂ S z :=
      hSB.differentiableOn.differentiableAt (hBopen.mem_nhds hz)
    have hS_w : DifferentiableAt ℂ S (starRingEnd ℂ (S z)) :=
      hSB'.differentiableOn.differentiableAt (hB'open.mem_nhds (hmaps ⟨z, hz, rfl⟩))
    exact ((differentiableAt_conj_conj_iff.mpr hS_w).comp z hS_z).differentiableWithinAt
  have hF_eq : Set.EqOn F id B :=
    eqOn_of_analyticOnNhd_of_eq_on_regularAnalyticCurve hΓ hBopen hBconn hBΓ
      (hF_diff.analyticOnNhd hBopen) analyticOnNhd_id fun z hz ↦ by
        dsimp [F]; have hfix : starRingEnd ℂ (S z) = z := by rw [heq z hz, starRingEnd_self_apply]
        rw [hfix, heq z hz, starRingEnd_self_apply]
  exact fun z hz ↦ hF_eq hz

end AnalyticJordanCurvesAndArcs

/-! ### Reflection Across an Analytic Curve, Imaginary Variant, and Unit Circle Maximality -/

section CurveReflectionAndImaginaryVariant

/-- On any reflection domain whose separating curve `Γ` is nonempty, `Ωpos` is nonempty. -/
theorem IsReflectionDomain.nonempty_pos_of_nonempty_curve {Ω Ωpos Ωneg Γ : Set ℂ} {S : ℂ → ℂ}
    (hdom : IsReflectionDomain Ω Ωpos Ωneg Γ S) (hΓ : Γ.Nonempty) : Ωpos.Nonempty := by
  obtain ⟨z₀, hz₀⟩ := hΓ
  obtain ⟨r, V, φ, hr, _, _, hφ_diff, hφ0, _, hφ_bij, hVΓ⟩ :=
    (isRegularAnalyticCurve_def Γ).mp hdom.isRegularAnalyticCurve z₀ hz₀
  have hφ_cont : ContinuousAt φ 0 := hφ_diff.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hr)
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp <|
    Filter.inter_mem (Metric.ball_mem_nhds 0 hr) (hφ_cont.preimage_mem_nhds
      (by rw [hφ0]; exact hdom.isOpen_domain.mem_nhds (hdom.subset_domain hz₀)))
  let w₁ : ℂ := ((ρ / 2 : ℝ) : ℂ) * Complex.I
  have hw₁_ρ : w₁ ∈ Metric.ball (0 : ℂ) ρ := by
    rw [mem_ball, dist_zero_right]; dsimp [w₁]
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (half_pos hρ).le]
    exact half_lt_self hρ
  have hw₁_r : w₁ ∈ Metric.ball (0 : ℂ) r := (hρ_sub hw₁_ρ).1
  have hφw₁_Ω : φ w₁ ∈ Ω := (hρ_sub hw₁_ρ).2
  have hφw₁_not_Γ : φ w₁ ∉ Γ := fun hmemΓ ↦ by
    have hmem : φ w₁ ∈ V ∩ Γ := ⟨hφ_bij.mapsTo hw₁_r, hmemΓ⟩
    rw [hVΓ] at hmem; obtain ⟨u, ⟨hu_r, hu_im⟩, hu_eq⟩ := hmem
    have hw₁_im : 0 < w₁.im := by dsimp [w₁]; simp [half_pos hρ]
    rw [Set.mem_ofPred_eq, hφ_bij.injOn hu_r hw₁_r hu_eq] at hu_im; exact hw₁_im.ne' hu_im
  rw [← hdom.union_eq] at hφw₁_Ω
  rcases hφw₁_Ω with (hpos | hcurve) | hneg
  · exact ⟨φ w₁, hpos⟩
  · exact absurd hcurve hφw₁_not_Γ
  · exact ⟨starRingEnd ℂ (S (φ w₁)), hdom.reflect_mem_pos hneg⟩

/-- On any reflection domain whose separating curve `Γ` is nonempty, `Ωneg` is nonempty. -/
theorem IsReflectionDomain.nonempty_neg_of_nonempty_curve {Ω Ωpos Ωneg Γ : Set ℂ} {S : ℂ → ℂ}
    (hdom : IsReflectionDomain Ω Ωpos Ωneg Γ S) (hΓ : Γ.Nonempty) : Ωneg.Nonempty := by
  obtain ⟨z, hz⟩ := IsReflectionDomain.nonempty_pos_of_nonempty_curve hdom hΓ
  exact ⟨starRingEnd ℂ (S z), hdom.reflect_mem_neg hz⟩

/-- **Schwarz reflection principle across an analytic curve** via `schwarzFunctionReflection`. -/
theorem analyticOnNhd_schwarzFunctionReflection_interior {Ω Ωpos Ωneg Γ : Set ℂ} {S f : ℂ → ℂ}
    (hdom : IsReflectionDomain Ω Ωpos Ωneg Γ S) (hf_an : AnalyticOnNhd ℂ f (interior Ωpos))
    (hf_cont : ContinuousOn f (Ωpos ∪ Γ)) (hf_real : ∀ z ∈ Γ, (f z).im = 0) :
    AnalyticOnNhd ℂ (schwarzFunctionReflection Ωpos Γ S f) Ω ∧
      Set.EqOn (schwarzFunctionReflection Ωpos Γ S f) f (Ωpos ∪ Γ) ∧
      ∀ z ∈ Ω, schwarzFunctionReflection Ωpos Γ S f (starRingEnd ℂ (S z)) =
        starRingEnd ℂ (schwarzFunctionReflection Ωpos Γ S f z) := by
  have hf_holo : DifferentiableOn ℂ f Ωpos :=
    (hdom.isOpen_pos.interior_eq ▸ hf_an).differentiableOn
  exact ⟨analyticOnNhd_schwarzFunctionReflection hdom hf_holo hf_cont hf_real,
    eqOn_schwarzFunctionReflection_pos_union_curve Ωpos Γ S f,
    fun _ hz ↦ schwarzFunctionReflection_reflect hdom hf_real hz⟩

/-- **Existence and uniqueness of Schwarz reflection** across a nonempty curve `Γ` on a
preconnected reflection domain. -/
theorem exists_unique_analyticOnNhd_reflectionDomain {Ω Ωpos Ωneg Γ : Set ℂ} {S f : ℂ → ℂ}
    (hdom : IsReflectionDomain Ω Ωpos Ωneg Γ S) (hΩconn : IsPreconnected Ω) (hΓne : Γ.Nonempty)
    (hf_an : AnalyticOnNhd ℂ f (interior Ωpos)) (hf_cont : ContinuousOn f (Ωpos ∪ Γ))
    (hf_real : ∀ z ∈ Γ, (f z).im = 0) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F Ω ∧ Set.EqOn F f (Ωpos ∪ Γ) ∧
      (∀ z ∈ Ω, F (starRingEnd ℂ (S z)) = starRingEnd ℂ (F z)) ∧
      ∀ G : ℂ → ℂ, AnalyticOnNhd ℂ G Ω → Set.EqOn G f Ωpos → Set.EqOn G F Ω := by
  obtain ⟨hF_an, hF_eq, hF_refl⟩ :=
    analyticOnNhd_schwarzFunctionReflection_interior hdom hf_an hf_cont hf_real
  have hf_holo : DifferentiableOn ℂ f Ωpos :=
    (hdom.isOpen_pos.interior_eq ▸ hf_an).differentiableOn
  refine ⟨schwarzFunctionReflection Ωpos Γ S f, hF_an, hF_eq, hF_refl, fun G hG_an hG_eq ↦
    eqOn_schwarzFunctionReflection_of_connected hdom hΩconn
      (IsReflectionDomain.nonempty_pos_of_nonempty_curve hdom hΓne) hf_holo hf_cont hf_real
      hG_an.differentiableOn hG_eq⟩

/-- The Schwarz reflection extension of `f` taking purely imaginary values on `Γ`: equal to `f z`
on `Ωpos ∪ Γ` and `-conj (f (conj (S z)))` elsewhere. -/
noncomputable def schwarzFunctionImagReflection (Ωpos Γ : Set ℂ) (S f : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical exact if z ∈ Ωpos ∪ Γ then f z else -starRingEnd ℂ (f (starRingEnd ℂ (S z)))

/-- Piecewise formula for `schwarzFunctionImagReflection`. -/
theorem schwarzFunctionImagReflection_def (Ωpos Γ : Set ℂ) (S f : ℂ → ℂ) (z : ℂ) :
    schwarzFunctionImagReflection Ωpos Γ S f z = by
      classical exact if z ∈ Ωpos ∪ Γ then f z else -starRingEnd ℂ (f (starRingEnd ℂ (S z))) := rfl

@[simp, grind =] theorem schwarzFunctionImagReflection_of_mem (Ωpos Γ : Set ℂ) (S f : ℂ → ℂ)
    {z : ℂ} (hz : z ∈ Ωpos ∪ Γ) : schwarzFunctionImagReflection Ωpos Γ S f z = f z := by
  classical simp [schwarzFunctionImagReflection, hz]

@[simp, grind =] theorem schwarzFunctionImagReflection_of_not_mem (Ωpos Γ : Set ℂ) (S f : ℂ → ℂ)
    {z : ℂ} (hz : z ∉ Ωpos ∪ Γ) :
    schwarzFunctionImagReflection Ωpos Γ S f z = -starRingEnd ℂ (f (starRingEnd ℂ (S z))) := by
  classical simp [schwarzFunctionImagReflection, hz]

/-- On `Ωpos`, `schwarzFunctionImagReflection` agrees with `f`. -/
theorem schwarzFunctionImagReflection_of_mem_pos (Ωpos Γ : Set ℂ) (S f : ℂ → ℂ) {z : ℂ}
    (hz : z ∈ Ωpos) : schwarzFunctionImagReflection Ωpos Γ S f z = f z :=
  schwarzFunctionImagReflection_of_mem Ωpos Γ S f (Or.inl hz)

/-- On `Γ`, `schwarzFunctionImagReflection` agrees with `f`. -/
theorem schwarzFunctionImagReflection_of_mem_curve (Ωpos Γ : Set ℂ) (S f : ℂ → ℂ) {z : ℂ}
    (hz : z ∈ Γ) : schwarzFunctionImagReflection Ωpos Γ S f z = f z :=
  schwarzFunctionImagReflection_of_mem Ωpos Γ S f (Or.inr hz)

/-- On `Ωneg`, `schwarzFunctionImagReflection` equals `-conj (f (conj (S z)))`. -/
theorem schwarzFunctionImagReflection_of_mem_neg {Ω Ωpos Ωneg Γ : Set ℂ} {S : ℂ → ℂ}
    (hdom : IsReflectionDomain Ω Ωpos Ωneg Γ S) (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ Ωneg) :
    schwarzFunctionImagReflection Ωpos Γ S f z = -starRingEnd ℂ (f (starRingEnd ℂ (S z))) :=
  schwarzFunctionImagReflection_of_not_mem Ωpos Γ S f (hdom.not_mem_pos_union_curve_of_mem_neg hz)

/-- On `Ωpos ∪ Γ`, `schwarzFunctionImagReflection` agrees with `f`. -/
theorem eqOn_schwarzFunctionImagReflection_pos_union_curve (Ωpos Γ : Set ℂ) (S f : ℂ → ℂ) :
    Set.EqOn (schwarzFunctionImagReflection Ωpos Γ S f) f (Ωpos ∪ Γ) :=
  fun _ hz ↦ schwarzFunctionImagReflection_of_mem Ωpos Γ S f hz

/-- Reduction of `schwarzFunctionImagReflection` to `schwarzFunctionReflection` via `Complex.I`. -/
theorem schwarzFunctionImagReflection_eq_mul_I_reflection (Ωpos Γ : Set ℂ) (S f : ℂ → ℂ) (z : ℂ) :
    schwarzFunctionImagReflection Ωpos Γ S f z =
      -Complex.I * schwarzFunctionReflection Ωpos Γ S (fun w ↦ Complex.I * f w) z := by
  by_cases hz : z ∈ Ωpos ∪ Γ
  · rw [schwarzFunctionImagReflection_of_mem Ωpos Γ S f hz,
      schwarzFunctionReflection_of_mem Ωpos Γ S _ hz, ← mul_assoc]; simp
  · rw [schwarzFunctionImagReflection_of_not_mem Ωpos Γ S f hz,
      schwarzFunctionReflection_of_not_mem Ωpos Γ S _ hz, map_mul, Complex.conj_I, ← mul_assoc]
    simp

/-- **Schwarz reflection for purely imaginary boundary values (holomorphic form).** -/
theorem differentiableOn_schwarzFunctionImagReflection {Ω Ωpos Ωneg Γ : Set ℂ} {S f : ℂ → ℂ}
    (hdom : IsReflectionDomain Ω Ωpos Ωneg Γ S) (hf_holo : DifferentiableOn ℂ f Ωpos)
    (hf_cont : ContinuousOn f (Ωpos ∪ Γ)) (hf_imag : ∀ z ∈ Γ, (f z).re = 0) :
    DifferentiableOn ℂ (schwarzFunctionImagReflection Ωpos Γ S f) Ω := by
  rw [funext (schwarzFunctionImagReflection_eq_mul_I_reflection Ωpos Γ S f)]
  exact (differentiableOn_schwarzFunctionReflection hdom (hf_holo.const_mul Complex.I)
    (continuousOn_const.mul hf_cont) fun z hz ↦ by simp [hf_imag z hz]).const_mul (-Complex.I)

/-- **Schwarz reflection for purely imaginary boundary values (complex-analytic form).** -/
theorem analyticOnNhd_schwarzFunctionImagReflection {Ω Ωpos Ωneg Γ : Set ℂ} {S f : ℂ → ℂ}
    (hdom : IsReflectionDomain Ω Ωpos Ωneg Γ S) (hf_holo : DifferentiableOn ℂ f Ωpos)
    (hf_cont : ContinuousOn f (Ωpos ∪ Γ)) (hf_imag : ∀ z ∈ Γ, (f z).re = 0) :
    AnalyticOnNhd ℂ (schwarzFunctionImagReflection Ωpos Γ S f) Ω :=
  (differentiableOn_schwarzFunctionImagReflection hdom hf_holo hf_cont hf_imag).analyticOnNhd
    hdom.isOpen_domain

/-- **Reflection functional equation `F (conj (S z)) = conj (-F z)` for imaginary boundary
values.** -/
theorem schwarzFunctionImagReflection_reflect {Ω Ωpos Ωneg Γ : Set ℂ} {S f : ℂ → ℂ}
    (hdom : IsReflectionDomain Ω Ωpos Ωneg Γ S) (hf_imag : ∀ z ∈ Γ, (f z).re = 0)
    {z : ℂ} (hz : z ∈ Ω) :
    schwarzFunctionImagReflection Ωpos Γ S f (starRingEnd ℂ (S z)) =
      starRingEnd ℂ (-schwarzFunctionImagReflection Ωpos Γ S f z) := by
  rw [schwarzFunctionImagReflection_eq_mul_I_reflection,
    schwarzFunctionImagReflection_eq_mul_I_reflection,
    schwarzFunctionReflection_reflect hdom (fun w hw ↦ by simp [hf_imag w hw]) hz]
  simp [Complex.conj_I]

/-- **Uniqueness of imaginary-valued Schwarz reflection on preconnected domains.** -/
theorem eqOn_schwarzFunctionImagReflection_of_connected {Ω Ωpos Ωneg Γ : Set ℂ} {S f G : ℂ → ℂ}
    (hdom : IsReflectionDomain Ω Ωpos Ωneg Γ S) (hΩconn : IsPreconnected Ω)
    (hpos_ne : Ωpos.Nonempty) (hf_holo : DifferentiableOn ℂ f Ωpos)
    (hf_cont : ContinuousOn f (Ωpos ∪ Γ)) (hf_imag : ∀ z ∈ Γ, (f z).re = 0)
    (hG : DifferentiableOn ℂ G Ω) (hG_eq : Set.EqOn G f Ωpos) :
    Set.EqOn G (schwarzFunctionImagReflection Ωpos Γ S f) Ω := by
  have hIG := eqOn_schwarzFunctionReflection_of_connected hdom hΩconn hpos_ne
    (hf_holo.const_mul Complex.I) (continuousOn_const.mul hf_cont)
    (fun z hz ↦ by simp [hf_imag z hz]) (hG.const_mul Complex.I)
    (fun z hz ↦ congrArg (Complex.I * ·) (hG_eq hz))
  intro z hz; rw [schwarzFunctionImagReflection_eq_mul_I_reflection, ← hIG hz, ← mul_assoc]; simp

end CurveReflectionAndImaginaryVariant

/-! ### Unit Circle Punctured-Plane Reflection Domain and Maximality -/

section UnitCircleMaximality

/-- The unit circle `Metric.sphere 0 1` is an analytic Jordan curve. -/
theorem isAnalyticJordanCurve_unitCircle : IsAnalyticJordanCurve (Metric.sphere (0 : ℂ) 1) :=
  ⟨Set.univ, id, isOpen_univ, subset_univ _, analyticOnNhd_id, injOn_id univ,
    fun _ _ ↦ by simp, (image_id _).symm⟩

/-- **Punctured-plane reflection domain for `Metric.sphere 0 1` with `S(z) = z⁻¹`.** -/
theorem isReflectionDomain_unitCircle_puncturedPlane :
    IsReflectionDomain {z : ℂ | z ≠ 0} {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} {z : ℂ | 1 < ‖z‖}
      (Metric.sphere (0 : ℂ) 1) Inv.inv where
  isOpen_domain := isOpen_ne
  isOpen_pos := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  isOpen_neg := isOpen_lt continuous_const continuous_norm
  isRegularAnalyticCurve := isAnalyticJordanCurve_unitCircle.isRegularAnalyticCurve
  subset_domain := fun z hz ↦ norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hz) ▸ zero_lt_one)
  pos_subset := fun _ hz ↦ norm_pos_iff.mp hz.1
  neg_subset := fun _ hz ↦ norm_pos_iff.mp (zero_lt_one.trans hz)
  union_eq := by
    ext z; simp only [mem_union, mem_ofPred_eq, mem_sphere_zero_iff_norm]; constructor
    · rintro ((⟨h0, _⟩ | h1) | h1)
      · exact norm_pos_iff.mp h0
      · exact norm_pos_iff.mp (h1 ▸ zero_lt_one)
      · exact norm_pos_iff.mp (zero_lt_one.trans h1)
    · intro hz; exact (lt_trichotomy ‖z‖ 1).elim (fun h ↦ Or.inl (Or.inl ⟨norm_pos_iff.mpr hz, h⟩))
        fun h ↦ h.elim (fun h ↦ Or.inl (Or.inr h)) Or.inr
  disjoint_pos_neg := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    lt_asymm (show ‖_‖ < 1 from h₁.2) (show 1 < ‖_‖ from h₂)
  disjoint_pos_curve := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    (show ‖_‖ < 1 from h₁.2).ne (mem_sphere_zero_iff_norm.mp h₂)
  disjoint_neg_curve := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    (show 1 < ‖_‖ from h₁).ne' (mem_sphere_zero_iff_norm.mp h₂)
  differentiableOn_S := fun _ hz ↦ (differentiableAt_inv hz).differentiableWithinAt
  S_eq_conj_on_curve := isReflectionDomain_unitCircle.S_eq_conj_on_curve
  reflect_pos_eq_neg := by
    ext w; simp only [mem_image, mem_ofPred_eq, map_inv₀]; constructor
    · rintro ⟨z, ⟨hz0, hz1⟩, rfl⟩; rw [norm_inv, Complex.norm_conj]; exact (one_lt_inv₀ hz0).mpr hz1
    · intro hw1; refine ⟨(starRingEnd ℂ w)⁻¹, ?_, by simp⟩; rw [norm_inv, Complex.norm_conj]
      exact ⟨inv_pos.mpr (zero_lt_one.trans hw1), inv_lt_one_of_one_lt₀ hw1⟩
  reflect_neg_eq_pos := by
    ext w; simp only [mem_image, mem_ofPred_eq, map_inv₀]; constructor
    · rintro ⟨z, hz1, rfl⟩; rw [norm_inv, Complex.norm_conj]
      exact ⟨inv_pos.mpr (zero_lt_one.trans hz1), inv_lt_one_of_one_lt₀ hz1⟩
    · rintro ⟨hw0, hw1⟩; refine ⟨(starRingEnd ℂ w)⁻¹, ?_, by simp⟩
      rw [norm_inv, Complex.norm_conj]; exact (one_lt_inv₀ hw0).mpr hw1
  reflect_involutive := fun _ _ ↦ by simp

private lemma eqOn_inv_of_unitCircle_schwarz {B : Set ℂ} {S : ℂ → ℂ}
    (hBopen : IsOpen B) (hBconn : IsPreconnected B) (hB0 : ∀ z ∈ B, z ≠ 0)
    (hS1 : Metric.sphere (0 : ℂ) 1 ⊆ B) (hS : DifferentiableOn ℂ S B)
    (heq : ∀ z ∈ Metric.sphere (0 : ℂ) 1, S z = starRingEnd ℂ z) : Set.EqOn S Inv.inv B := by
  have hinv_diff : DifferentiableOn ℂ Inv.inv B :=
    fun z hz ↦ (differentiableAt_inv (hB0 z hz)).differentiableWithinAt
  exact eqOn_of_schwarzFunction_on_regularAnalyticCurve
    isAnalyticJordanCurve_unitCircle.isRegularAnalyticCurve hBopen hBconn
    ⟨1, hS1 (by simp), by simp⟩ (hS.analyticOnNhd hBopen) (hinv_diff.analyticOnNhd hBopen)
    (fun z hz ↦ heq z hz.2)
    (fun z hz ↦ isReflectionDomain_unitCircle_puncturedPlane.S_eq_conj_on_curve z hz.2)

/-- **Maximality of `ℂ \ {0}` for `Metric.sphere 0 1`.** Every preconnected reflection domain for
the unit circle satisfies `Ω ⊆ {z | z ≠ 0}` and `Set.EqOn S Inv.inv Ω`. -/
theorem subset_compl_zero_of_isReflectionDomain_unitCircle {Ω Ωpos Ωneg : Set ℂ} {S : ℂ → ℂ}
    (hdom : IsReflectionDomain Ω Ωpos Ωneg (Metric.sphere (0 : ℂ) 1) S)
    (hΩconn : IsPreconnected Ω) : Ω ⊆ {z : ℂ | z ≠ 0} ∧ Set.EqOn S Inv.inv Ω := by
  have h0_not_mem : (0 : ℂ) ∉ Ω := by
    intro h0
    let Ω' : Set ℂ := Ω \ {0}
    have hΩ'open : IsOpen Ω' := hdom.isOpen_domain.sdiff isClosed_singleton
    have hΩ'conn : IsPreconnected Ω' :=
      PaperLib.Complex.isPreconnected_sdiff_singleton_of_isOpen hdom.isOpen_domain hΩconn h0
    have hS1_sub : Metric.sphere (0 : ℂ) 1 ⊆ Ω' := fun z hz ↦
      ⟨hdom.subset_domain hz, norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hz) ▸ zero_lt_one)⟩
    have heq_Ω' : Set.EqOn S Inv.inv Ω' :=
      eqOn_inv_of_unitCircle_schwarz hΩ'open hΩ'conn (fun _ hz ↦ hz.2) hS1_sub
        (hdom.differentiableOn_S.mono sdiff_subset) hdom.S_eq_conj_on_curve
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp
      (hdom.differentiableOn_S.continuousOn.continuousAt (hdom.isOpen_domain.mem_nhds h0)) 1
      zero_lt_one
    obtain ⟨r, hr, hr_Ω⟩ := Metric.isOpen_iff.mp hdom.isOpen_domain 0 h0
    let M : ℝ := max (‖S 0‖ + 2) ((min δ r)⁻¹ + 1)
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity : 0 < ‖S 0‖ + 2) (le_max_left _ _)
    let t : ℝ := M⁻¹
    have ht_pos : 0 < t := inv_pos.mpr hM_pos
    have ht_lt_min : t < min δ r :=
      (inv_lt_comm₀ (lt_min hδ hr) hM_pos).mp (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
    have ht_δ : dist (t : ℂ) 0 < δ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact ht_lt_min.trans_le (min_le_left _ _)
    have ht_Ω : (t : ℂ) ∈ Ω := hr_Ω <| by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact ht_lt_min.trans_le (min_le_right _ _)
    have hSt_norm : ‖S 0‖ + 2 ≤ ‖S (t : ℂ)‖ := by
      rw [heq_Ω' ⟨ht_Ω, ofReal_ne_zero.mpr ht_pos.ne'⟩, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le]
      dsimp [t]; rw [inv_inv]; exact le_max_left _ _
    have hd : ‖S (t : ℂ) - S 0‖ < 1 := by simpa [dist_eq_norm] using hδ_lt ht_δ
    have hSt_ub : ‖S (t : ℂ)‖ < ‖S 0‖ + 1 :=
      calc ‖S (t : ℂ)‖ = ‖(S (t : ℂ) - S 0) + S 0‖ := by ring_nf
        _ ≤ ‖S (t : ℂ) - S 0‖ + ‖S 0‖ := norm_add_le _ _
        _ < 1 + ‖S 0‖ := by linarith
        _ = ‖S 0‖ + 1 := add_comm _ _
    linarith
  have hsub : Ω ⊆ {z : ℂ | z ≠ 0} := fun z hz h ↦ h0_not_mem (h ▸ hz)
  exact ⟨hsub, eqOn_inv_of_unitCircle_schwarz hdom.isOpen_domain hΩconn hsub hdom.subset_domain
    hdom.differentiableOn_S hdom.S_eq_conj_on_curve⟩

/-- Concrete non-vacuous witness: `f(z) = z - z⁻¹` takes purely imaginary values on
`Metric.sphere 0 1` and extends analytically across it to `{z | z ≠ 0}` via
`schwarzFunctionImagReflection`. -/
theorem analyticOnNhd_schwarzFunctionImagReflection_unitCircle_witness :
    AnalyticOnNhd ℂ (schwarzFunctionImagReflection {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}
        (Metric.sphere (0 : ℂ) 1) Inv.inv (fun z : ℂ ↦ z - z⁻¹)) {z : ℂ | z ≠ 0} ∧
      ∀ z : ℂ, z ≠ 0 →
        schwarzFunctionImagReflection {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} (Metric.sphere (0 : ℂ) 1)
          Inv.inv (fun z : ℂ ↦ z - z⁻¹) (starRingEnd ℂ z⁻¹) =
        starRingEnd ℂ (-schwarzFunctionImagReflection {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}
          (Metric.sphere (0 : ℂ) 1) Inv.inv (fun z : ℂ ↦ z - z⁻¹) z) := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z - z⁻¹)
      ({z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} ∪ Metric.sphere (0 : ℂ) 1) := by
    rintro z (hz | hz)
    · exact (differentiableAt_id.sub
        (differentiableAt_inv (norm_pos_iff.mp hz.1))).differentiableWithinAt
    · exact (differentiableAt_id.sub (differentiableAt_inv
        (norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hz) ▸ zero_lt_one)))).differentiableWithinAt
  have himag : ∀ z ∈ Metric.sphere (0 : ℂ) 1, (z - z⁻¹).re = 0 := fun z hz ↦ by
    rw [isReflectionDomain_unitCircle_puncturedPlane.S_eq_conj_on_curve z hz]; simp
  refine ⟨analyticOnNhd_schwarzFunctionImagReflection isReflectionDomain_unitCircle_puncturedPlane
      (hdiff.mono subset_union_left) hdiff.continuousOn himag,
    fun z hz ↦ schwarzFunctionImagReflection_reflect
      isReflectionDomain_unitCircle_puncturedPlane himag hz⟩

end UnitCircleMaximality

end Papers.arxiv_2501_00898
