module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
"On the Constructive Theory of Jordan Curves", arXiv:2502.09784 (v1),
https://arxiv.org/abs/2502.09784. Original paper copyright (c) 14 February 2025
Douglas S. Bridges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2502_09784.AcuteAngles
public import Papers.arxiv_2502_09784.BordersAndLinks
public import TauCeti.Analysis.Contour.Winding.Number.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Integrability
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.LocallyConstant
import TauCeti.Analysis.Contour.Winding.Integer
import TauCeti.Analysis.Contour.Winding.Number.AbsolutelyContinuous

/-!
# Contour Integral Estimates and Winding Number Vanishing (`arXiv:2502.09784v1`)

Contour integrals along piecewise differentiable paths, canonical bridges to
`TauCeti.Contour.windingNumber`, opposite-sides intermediate value crossing (`\label{oct30l1}`),
circle-tangent acute angle bounds (`\label{jul28l1}`), contour-integral perturbation bounds
(`\label{jan09l1}`, `\label{jan09l2}`), invariance of winding number along paths in the carrier
complement (`\label{oct31p1}`), and vanishing of the winding number at infinity, outside an
enclosing open ball, and on `curveOut` of a piecewise differentiable Jordan curve
(`\label{oct31l2}`, `\label{jan06l1}`, `\label{feb06l1}`) from Section 5 of Douglas S. Bridges,
*On the Constructive Theory of Jordan Curves* (`arXiv:2502.09784v1`), proved under standard Lean
axioms on canonical `Mathlib` and `TauCeti` carriers.

## Source correspondence

- `main.tex` (`arXiv:2502.09784v1`), Section 5 (lines 2243–2658):
  `\label{oct30l1}`, `\label{jul28l1}`, `\label{jan09l1}`, `\label{jan09l2}`, `\label{oct31p1}`,
  `\label{oct31l2}`, `\label{jan06l1}`, and `\label{feb06l1}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09784

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate

/-! ### 0. Canonical contour integral, supremum norm, and winding-number bridge -/

section ContourAndWindingBridge

/-- Contour integral $\int_\gamma f(z)\,dz = \int_a^b f(\gamma(t))\,\gamma'(t)\,dt$ of
`f : ℂ → ℂ` along `γ : ℝ → ℂ` on `[a, b]`. -/
def contourIntegral (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∫ t in a..b, f (γ t) * deriv γ t

/-- Definitional equation for `contourIntegral`. -/
theorem contourIntegral_def (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    contourIntegral f γ a b = ∫ t in a..b, f (γ t) * deriv γ t := by rfl

/-- Supremum norm `‖g‖_S = sSup {‖g t‖ : t ∈ S}` of `g : ℝ → ℂ` on `S ⊆ ℝ`. -/
def supNormOn (g : ℝ → ℂ) (S : Set ℝ) : ℝ :=
  sSup ((fun t ↦ ‖g t‖) '' S)

/-- Definitional equation for `supNormOn`. -/
theorem supNormOn_def (g : ℝ → ℂ) (S : Set ℝ) :
    supNormOn g S = sSup ((fun t ↦ ‖g t‖) '' S) := by rfl

/-- `supNormOn g S` is always nonnegative. -/
theorem supNormOn_nonneg (g : ℝ → ℂ) (S : Set ℝ) : 0 ≤ supNormOn g S :=
  Real.sSup_nonneg fun _ ⟨_, _, ht⟩ ↦ ht ▸ norm_nonneg _

private lemma metricCompl_pathCarrier_eq_compl_image_uIcc {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsParamPath γ a b) : metricCompl (pathCarrier γ a b) = (γ '' uIcc a b)ᶜ := by
  rw [metricCompl_eq_compl_closure, (isClosed_pathCarrier γ a b).closure_eq,
    hγ.pathCarrier_eq_image, uIcc_of_le hγ.lt.le]

private lemma notMem_image_uIcc_of_mem_metricCompl {γ : ℝ → ℂ} {a b : ℝ} {ζ : ℂ}
    (hγ : IsParamPath γ a b) (hζ : ζ ∈ metricCompl (pathCarrier γ a b)) :
    ζ ∉ γ '' uIcc a b := by
  rw [metricCompl_pathCarrier_eq_compl_image_uIcc hγ] at hζ; exact hζ

/-- Every piecewise differentiable path on `[a, b]` is absolutely continuous on `[a, b]`. -/
theorem IsPiecewiseDiffPath.absolutelyContinuousOnInterval
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseDiffPath γ a b) :
    AbsolutelyContinuousOnInterval γ a b :=
  (isPiecewiseDiffPath_iff_isPiecewiseC1On.mp hγ).2.absolutelyContinuousOnInterval

/-- Along a piecewise differentiable path `γ` on `[a, b]`, the contour integrand
`t ↦ f (γ t) * deriv γ t` is interval-integrable whenever `f` is continuous on
`pathCarrier γ a b`. -/
theorem IsPiecewiseDiffPath.intervalIntegrable_contourIntegrand
    {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseDiffPath γ a b)
    (hf : ContinuousOn f (pathCarrier γ a b)) :
    IntervalIntegrable (fun t ↦ f (γ t) * deriv γ t) MeasureTheory.volume a b := by
  obtain ⟨hab, hpw⟩ := isPiecewiseDiffPath_iff_isPiecewiseC1On.mp hγ
  have hf' : ContinuousOn f (γ '' uIcc a b) := by
    rwa [uIcc_of_le hab.le, ← hγ.isParamPath.pathCarrier_eq_image]
  simpa only [smul_eq_mul, mul_comm] using hpw.intervalIntegrable_deriv_smul_comp hf'

/-- For a piecewise differentiable path `γ` on `[a, b]` and `ζ ∈ metricCompl (pathCarrier γ a b)`,
`TauCeti.Contour.windingNumber γ a b ζ` equals `(2πi)⁻¹` times the contour integral of
`z ↦ (z - ζ)⁻¹` along `γ`. -/
theorem IsPiecewiseDiffPath.windingNumber_eq_contourIntegral
    {γ : ℝ → ℂ} {a b : ℝ} {ζ : ℂ} (hγ : IsPiecewiseDiffPath γ a b)
    (hζ : ζ ∈ metricCompl (pathCarrier γ a b)) :
    TauCeti.Contour.windingNumber γ a b ζ =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * contourIntegral (fun z ↦ (z - ζ)⁻¹) γ a b :=
  hγ.absolutelyContinuousOnInterval.windingNumber_eq_integral
    (notMem_image_uIcc_of_mem_metricCompl hγ.isParamPath hζ)

/-- The winding number of a closed piecewise differentiable path around any point of the metric
complement of its carrier is an integer. -/
theorem IsPiecewiseDiffPath.exists_int_windingNumber
    {γ : ℝ → ℂ} {a b : ℝ} {ζ : ℂ} (hγ : IsPiecewiseDiffPath γ a b)
    (hclosed : γ a = γ b) (hζ : ζ ∈ metricCompl (pathCarrier γ a b)) :
    ∃ n : ℤ, TauCeti.Contour.windingNumber γ a b ζ = n :=
  (isPiecewiseDiffPath_iff_isPiecewiseC1On.mp hγ).2.exists_int_windingNumber hclosed
    fun t ht htz ↦ notMem_image_uIcc_of_mem_metricCompl hγ.isParamPath hζ ⟨t, ht, htz⟩

/-- Additivity of `contourIntegral` under path concatenation `pathSum`. -/
theorem IsPiecewiseDiffPath.contourIntegral_pathSum
    {f : ℂ → ℂ} {γ₁ γ₂ : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : IsPiecewiseDiffPath γ₁ a₁ b₁) (h₂ : IsPiecewiseDiffPath γ₂ a₂ b₂)
    (hjoin : γ₁ b₁ = γ₂ a₂)
    (hf₁ : ContinuousOn f (pathCarrier γ₁ a₁ b₁))
    (hf₂ : ContinuousOn f (pathCarrier γ₂ a₂ b₂)) :
    contourIntegral f (arxiv_2502_09784.pathSum γ₁ b₁ γ₂ a₂) a₁ (b₁ + b₂ - a₂) =
      contourIntegral f γ₁ a₁ b₁ + contourIntegral f γ₂ a₂ b₂ := by
  have h₁lt : a₁ < b₁ := h₁.isParamPath.lt
  have h₂lt : a₂ < b₂ := h₂.isParamPath.lt
  have hfη : ContinuousOn f (pathCarrier (arxiv_2502_09784.pathSum γ₁ b₁ γ₂ a₂) a₁
      (b₁ + b₂ - a₂)) := by
    rw [pathCarrier_pathSum h₁lt.le h₂lt.le hjoin]
    exact hf₁.union_of_isClosed hf₂ (isClosed_pathCarrier γ₁ a₁ b₁)
      (isClosed_pathCarrier γ₂ a₂ b₂)
  have hintη := (h₁.pathSum h₂ hjoin).intervalIntegrable_contourIntegrand hfη
  have hsub₁ : uIcc a₁ b₁ ⊆ uIcc a₁ (b₁ + b₂ - a₂) := by
    rw [uIcc_of_le h₁lt.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right (by linarith)
  have hsub₂ : uIcc b₁ (b₁ + b₂ - a₂) ⊆ uIcc a₁ (b₁ + b₂ - a₂) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left h₁lt.le
  rw [contourIntegral_def, contourIntegral_def, contourIntegral_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hintη.mono_set hsub₁) (hintη.mono_set hsub₂)]
  congr 1
  · refine intervalIntegral.integral_congr_ae ?_
    have hne_b₁ : ∀ᵐ t ∂volume, t ≠ b₁ := by
      simp only [ae_iff, not_not, Set.ofPred_eq_eq_singleton]; exact measure_singleton b₁
    filter_upwards [hne_b₁] with t ht_ne ht
    rw [uIoc_of_le h₁lt.le] at ht
    have hev : (arxiv_2502_09784.pathSum γ₁ b₁ γ₂ a₂) =ᶠ[𝓝 t] γ₁ :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds (lt_of_le_of_ne ht.2 ht_ne))
        fun s hs ↦ pathSum_apply_of_le hs.le
    rw [hev.eq_of_nhds, hev.deriv_eq]
  · have hshift :
        ∫ t in b₁..(b₁ + b₂ - a₂),
          f (arxiv_2502_09784.pathSum γ₁ b₁ γ₂ a₂ t) *
            deriv (arxiv_2502_09784.pathSum γ₁ b₁ γ₂ a₂) t =
          ∫ t in b₁..(b₁ + b₂ - a₂),
            f (γ₂ (t + (a₂ - b₁))) * deriv γ₂ (t + (a₂ - b₁)) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le (by linarith)] at ht
      have hev : (arxiv_2502_09784.pathSum γ₁ b₁ γ₂ a₂) =ᶠ[𝓝 t] fun s ↦ γ₂ (s + (a₂ - b₁)) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht.1) fun s hs ↦ by
          rw [pathSum_apply_of_gt hs]; congr 1; ring
      rw [hev.eq_of_nhds, hev.deriv_eq, deriv_comp_add_const]
    rw [hshift,
      intervalIntegral.integral_comp_add_right (fun u ↦ f (γ₂ u) * deriv γ₂ u) (a₂ - b₁)]
    congr 1 <;> ring

/-- Reversing the parameterization of `γ` on `[a, b]` via `t ↦ γ (a + b - t)` negates the
contour integral. -/
theorem contourIntegral_rev (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    contourIntegral f (fun t ↦ γ (a + b - t)) a b = -contourIntegral f γ a b := by
  rw [contourIntegral_def, contourIntegral_def]
  simp_rw [deriv_comp_const_sub, mul_neg]
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (fun u ↦ f (γ u) * deriv γ u) (a + b)]
  congr 1; congr 1 <;> ring

/-- Reversing a piecewise differentiable path on `[a, b]` via `t ↦ γ (a + b - t)` yields a
piecewise differentiable path on `[a, b]`. -/
theorem IsPiecewiseDiffPath.rev {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseDiffPath γ a b) :
    IsPiecewiseDiffPath (fun t ↦ γ (a + b - t)) a b := by
  obtain ⟨hab, hpw⟩ := isPiecewiseDiffPath_iff_isPiecewiseC1On.mp hγ
  rw [isPiecewiseDiffPath_iff_isPiecewiseC1On]
  have hrev := (hpw.comp_const_sub (a + b)).symm
  rw [show a + b - b = a by ring, show a + b - a = b by ring] at hrev
  exact ⟨hab, hrev⟩

private lemma IsPiecewiseDiffPath.ae_mem_Ioo_and_differentiableAt
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseDiffPath γ a b) :
    ∀ᵐ t ∂volume, t ∈ uIoc a b → t ∈ Ioo a b ∧ DifferentiableAt ℝ γ t := by
  obtain ⟨hab, hpw⟩ := isPiecewiseDiffPath_iff_isPiecewiseC1On.mp hγ
  obtain ⟨p, hp⟩ := hpw.exists_finset_differentiableAt
  rw [min_eq_left hab.le, max_eq_right hab.le] at hp
  have hae : ∀ᵐ t ∂volume, t ∉ ({b} : Set ℝ) ∪ (p : Set ℝ) := by
    simp only [ae_iff, not_not, Set.ofPred_mem_eq]
    exact ((Set.finite_singleton b).union p.finite_toSet).countable.measure_zero volume
  filter_upwards [hae] with t htnot ht
  rw [uIoc_of_le hab.le] at ht
  have htIoo : t ∈ Ioo a b := ⟨ht.1, lt_of_le_of_ne ht.2 fun h ↦ htnot (Or.inl h)⟩
  exact ⟨htIoo, hp t ⟨htIoo, fun h ↦ htnot (Or.inr h)⟩⟩

private lemma IsPiecewiseDiffPath.exists_pos_norm_deriv_le_on_Icc
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseDiffPath γ a b) :
    ∃ C > 0, ∀ t ∈ Icc a b, ‖deriv γ t‖ ≤ C := by
  obtain ⟨hab, hpw⟩ := isPiecewiseDiffPath_iff_isPiecewiseC1On.mp hγ
  obtain ⟨C, hC_pos, hC⟩ := hpw.isBounded_image_deriv.exists_pos_norm_le
  exact ⟨C, hC_pos, fun t ht ↦ hC (deriv γ t) ⟨t, by rwa [uIcc_of_le hab.le], rfl⟩⟩

/-- For every piecewise differentiable path `γ` on `[a, b]`, there exists `M > 0` strictly bounding
`‖deriv γ t‖` at every differentiable interior point `t ∈ (a, b)` and bounding `‖deriv γ t‖`
almost everywhere on `(a, b]`. -/
theorem IsPiecewiseDiffPath.exists_deriv_bound
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseDiffPath γ a b) :
    ∃ M > 0, (∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ γ t → ‖deriv γ t‖ < M) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioc a b), ‖deriv γ t‖ ≤ M) := by
  obtain ⟨C, hC_pos, hC⟩ := hγ.exists_pos_norm_deriv_le_on_Icc
  refine ⟨C + 1, by linarith, fun t ht _ ↦ (hC t (Ioo_subset_Icc_self ht)).trans_lt (by linarith),
    ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (hC t (Ioc_subset_Icc_self ht)).trans (by linarith)

end ContourAndWindingBridge

/-! ### 1. Opposite-sides intermediate value lemma (`\label{oct30l1}`) -/

section OppositeSidesCrossing

/-- **Lemma `\label{oct30l1}`** (exact intersection form): if `f : ℝ → ℂ` is continuous on
`[a, b]` and `f a, f b` lie on opposite sides of a planar line `N`, then there exists
`x ∈ (a, b)` with `f x ∈ N`. -/
theorem exists_mem_Ioo_mem_line_of_oppositeSidesOfLine
    {f : ℝ → ℂ} {a b : ℝ} {N : Set ℂ} (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (hN : IsLine N) (hopp : OppositeSidesOfLine N (f a) (f b)) :
    ∃ x ∈ Set.Ioo a b, f x ∈ N := by
  rcases isLine_iff.mp hN with ⟨z₀, v, hv, rfl⟩
  let g : ℝ → ℝ := fun t ↦ ((f t - z₀) * star v).im
  have hprod : g a * g b < 0 := (oppositeSidesOfLine_lineThrough_iff hv).mp hopp
  have hg : ContinuousOn g (Icc a b) :=
    Complex.continuous_im.comp_continuousOn ((hf.sub continuousOn_const).mul continuousOn_const)
  have hex : ∃ x ∈ Icc a b, g x = 0 := by
    rcases mul_neg_iff.mp hprod with ⟨hga, hgb⟩ | ⟨hga, hgb⟩
    · exact intermediate_value_Icc' hab hg ⟨hgb.le, hga.le⟩
    · exact intermediate_value_Icc hab hg ⟨hga.le, hgb.le⟩
  obtain ⟨x, hxIcc, hgx⟩ := hex
  exact ⟨x,
    ⟨lt_of_le_of_ne hxIcc.1 fun h ↦ by rw [h, hgx, zero_mul] at hprod; exact lt_irrefl _ hprod,
     lt_of_le_of_ne hxIcc.2 fun h ↦ by rw [← h, hgx, mul_zero] at hprod; exact lt_irrefl _ hprod⟩,
    (mem_lineThrough_iff_im_mul_star_eq_zero hv).mpr hgx⟩

/-- **Lemma `\label{oct30l1}`**: if `f : ℝ → ℂ` is continuous on `[a, b]` and `f a, f b` lie on
opposite sides of a planar line `N`, then for every `ε > 0` there exists `x ∈ (a, b)` with
`Metric.infDist (f x) N < ε`. -/
theorem exists_mem_Ioo_infDist_line_lt_of_oppositeSidesOfLine
    {f : ℝ → ℂ} {a b ε : ℝ} {N : Set ℂ} (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (hN : IsLine N) (hopp : OppositeSidesOfLine N (f a) (f b)) (hε : 0 < ε) :
    ∃ x ∈ Set.Ioo a b, Metric.infDist (f x) N < ε := by
  obtain ⟨x, hx, hfx⟩ := exists_mem_Ioo_mem_line_of_oppositeSidesOfLine hab hf hN hopp
  exact ⟨x, hx, by rwa [Metric.infDist_zero_of_mem hfx]⟩

end OppositeSidesCrossing

/-! ### 2. Circle-tangent acute angle bounds (`\label{jul28l1}`) -/

section CircleTangentAngle

private lemma arcsin_sin_acuteAngle (u v : ℂ) :
    Real.arcsin (Real.sin (acuteAngle u v)) = acuteAngle u v :=
  Real.arcsin_sin (by linarith [acuteAngle_nonneg u v, Real.pi_pos])
    (acuteAngle_le_pi_div_two u v)

private lemma sin_acuteAngle_nonneg (u v : ℂ) : 0 ≤ Real.sin (acuteAngle u v) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (acuteAngle_nonneg u v)
    ((acuteAngle_le_pi_div_two u v).trans (by linarith [Real.pi_pos]))

private lemma disk_angle_sin_sq_diff {O A P : ℂ} {r : ℝ} (hr : 0 < r) (hOA : r < ‖A - O‖)
    (hP : ‖P - O‖ ≤ r) :
    0 < ‖A - O‖ ^ 2 * ‖P - A‖ ^ 2 ∧
      (r / ‖O - A‖) ^ 2 - Real.sin (acuteAngle (O - A) (P - A)) ^ 2 =
        ((r ^ 2 - ‖P - O‖ ^ 2) * (‖A - O‖ ^ 2 - r ^ 2) +
          (((P - O) * star (A - O)).re - r ^ 2) ^ 2) / (‖A - O‖ ^ 2 * ‖P - A‖ ^ 2) := by
  have hPA_ne : P - A ≠ 0 := fun h0 ↦ by
    have hEq : P = A := sub_eq_zero.mp h0; subst hEq; exact not_lt_of_ge hP hOA
  set u := P - O; set v := A - O; set x := (u * star v).re; set y := (u * star v).im
  have hv_pos : 0 < ‖v‖ := hr.trans hOA
  have hOA_ne : O - A ≠ 0 := by rw [← norm_pos_iff, norm_sub_rev]; exact hv_pos
  have hPA_pos : 0 < ‖P - A‖ := norm_pos_iff.mpr hPA_ne
  have hPA_eq : P - A = u - v := by simp [u, v]
  have him : ((O - A) * star (P - A)).im = y := by
    have h1 : (O - A) * star (P - A) = v * star v - v * star u := by
      rw [show O - A = -v by simp [v], hPA_eq, star_sub]; ring
    have hv_im : (v * star v).im = 0 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
    have hvu_im : (v * star u).im = -y := by
      have hconj : star (u * star v) = v * star u := by simp [mul_comm]
      rw [← hconj, Complex.star_def, Complex.conj_im, ← Complex.star_def]
    rw [h1, Complex.sub_im, hv_im, hvu_im, zero_sub, neg_neg]
  have hsq_uv : ‖v‖ ^ 2 * ‖P - A‖ ^ 2 = (x - ‖v‖ ^ 2) ^ 2 + y ^ 2 := by
    have hmul : (u - v) * star v = (u * star v) - ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_mul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm : ‖(u - v) * star v‖ ^ 2 = (x - ‖v‖ ^ 2) ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hmul, Complex.sub_re,
        Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]; ring
    rwa [← hPA_eq, norm_mul, norm_star, mul_pow, mul_comm (‖P - A‖ ^ 2)] at hnorm
  have hsq_xy : x ^ 2 + y ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    have hnorm : ‖u * star v‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [norm_mul, norm_star, mul_pow] at hnorm; exact hnorm.symm
  have hnum : r ^ 2 * ‖P - A‖ ^ 2 - y ^ 2 =
      (r ^ 2 - ‖u‖ ^ 2) * (‖v‖ ^ 2 - r ^ 2) + (x - r ^ 2) ^ 2 :=
    mul_left_cancel₀ (sq_pos_of_pos hv_pos).ne'
      (by linear_combination r ^ 2 * hsq_uv - (‖v‖ ^ 2 - r ^ 2) * hsq_xy)
  refine ⟨by positivity, ?_⟩
  rw [sin_acuteAngle hOA_ne hPA_ne, him, norm_sub_rev O A, div_pow, div_pow, sq_abs, mul_pow,
    show r ^ 2 / ‖v‖ ^ 2 - y ^ 2 / (‖v‖ ^ 2 * ‖P - A‖ ^ 2) =
      (r ^ 2 * ‖P - A‖ ^ 2 - y ^ 2) / (‖v‖ ^ 2 * ‖P - A‖ ^ 2) by
      field_simp [(sq_pos_of_pos hv_pos).ne', (sq_pos_of_pos hPA_pos).ne'], hnum]

/-- **Lemma `\label{jul28l1}`** (disk bound): if `0 < r < ‖A - O‖` and `‖P - O‖ ≤ r`, then
`acuteAngle (O - A) (P - A) ≤ Real.arcsin (r / ‖O - A‖)`. -/
theorem acuteAngle_le_arcsin_of_norm_sub_le
    {O A P : ℂ} {r : ℝ} (hr : 0 < r) (hOA : r < ‖A - O‖) (hP : ‖P - O‖ ≤ r) :
    acuteAngle (O - A) (P - A) ≤ Real.arcsin (r / ‖O - A‖) := by
  obtain ⟨hden_pos, hdiff⟩ := disk_angle_sin_sq_diff hr hOA hP
  have hsq_nn : 0 ≤ (r / ‖O - A‖) ^ 2 - Real.sin (acuteAngle (O - A) (P - A)) ^ 2 := by
    rw [hdiff]
    exact div_nonneg (add_nonneg (mul_nonneg
      (sub_nonneg.mpr (sq_le_sq' (by linarith [norm_nonneg (P - O)]) hP))
      (sub_nonneg.mpr (sq_le_sq' (by linarith [norm_nonneg (A - O)]) hOA.le)))
      (sq_nonneg _)) hden_pos.le
  rw [← arcsin_sin_acuteAngle (O - A) (P - A)]
  exact Real.arcsin_le_arcsin (by
    nlinarith [sin_acuteAngle_nonneg (O - A) (P - A), div_nonneg hr.le (norm_nonneg (O - A))])

/-- **Lemma `\label{jul28l1}`** (strict disk bound): if `0 < r < ‖A - O‖` and `‖P - O‖ < r`, then
`acuteAngle (O - A) (P - A) < Real.arcsin (r / ‖O - A‖)`. -/
theorem acuteAngle_lt_arcsin_of_norm_sub_lt
    {O A P : ℂ} {r : ℝ} (hr : 0 < r) (hOA : r < ‖A - O‖) (hP : ‖P - O‖ < r) :
    acuteAngle (O - A) (P - A) < Real.arcsin (r / ‖O - A‖) := by
  obtain ⟨hden_pos, hdiff⟩ := disk_angle_sin_sq_diff hr hOA hP.le
  have hsq_pos : 0 < (r / ‖O - A‖) ^ 2 - Real.sin (acuteAngle (O - A) (P - A)) ^ 2 := by
    rw [hdiff]
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos
      (sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg (P - O)]) hP))
      (sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg (A - O)]) hOA)))
      (sq_nonneg _)) hden_pos
  have hsin_lt : Real.sin (acuteAngle (O - A) (P - A)) < r / ‖O - A‖ := by
    nlinarith [sin_acuteAngle_nonneg (O - A) (P - A), div_nonneg hr.le (norm_nonneg (O - A))]
  rw [← arcsin_sin_acuteAngle (O - A) (P - A)]
  exact Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) hsin_lt
    (by rw [norm_sub_rev O A]; exact ((div_lt_one (hr.trans hOA)).mpr hOA).le)

/-- **Lemma `\label{jul28l1}`** (tangent equality & comparison): if `0 < r < ‖A - O‖`, `T` is a
tangent point on `sphere O r` from `A` (`‖T - O‖ = r` and `((T - O) * star (T - A)).re = 0`), and
`‖P - O‖ ≤ r`, then `acuteAngle (O - A) (T - A) = Real.arcsin (r / ‖O - A‖)` and
`acuteAngle (O - A) (P - A) ≤ acuteAngle (O - A) (T - A)`. -/
theorem acuteAngle_le_tangent_and_eq_arcsin
    {O A T P : ℂ} {r : ℝ} (hr : 0 < r) (hOA : r < ‖A - O‖)
    (hT_sphere : ‖T - O‖ = r) (hT_perp : ((T - O) * star (T - A)).re = 0)
    (hP : ‖P - O‖ ≤ r) :
    acuteAngle (O - A) (P - A) ≤ acuteAngle (O - A) (T - A) ∧
      acuteAngle (O - A) (T - A) = Real.arcsin (r / ‖O - A‖) := by
  obtain ⟨-, hdiff⟩ := disk_angle_sin_sq_diff hr hOA hT_sphere.le
  have hre : ((T - O) * star (A - O)).re = r ^ 2 := by
    have hdecomp : (T - O) * star (T - A) =
        ((‖T - O‖ ^ 2 : ℝ) : ℂ) - (T - O) * star (A - O) := by
      rw [show T - A = (T - O) - (A - O) by ring, star_sub, mul_sub, Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hdecomp, Complex.sub_re, Complex.ofReal_re, hT_sphere] at hT_perp; linarith
  have hsq_eq : Real.sin (acuteAngle (O - A) (T - A)) ^ 2 = (r / ‖O - A‖) ^ 2 := by
    rw [hT_sphere, hre, sub_self, zero_mul, zero_pow two_ne_zero, add_zero, zero_div] at hdiff
    linarith
  have hT_eq : acuteAngle (O - A) (T - A) = Real.arcsin (r / ‖O - A‖) := by
    rw [← arcsin_sin_acuteAngle (O - A) (T - A),
      (sq_eq_sq₀ (sin_acuteAngle_nonneg (O - A) (T - A))
        (div_nonneg hr.le (norm_nonneg (O - A)))).mp hsq_eq]
  exact ⟨hT_eq.symm ▸ acuteAngle_le_arcsin_of_norm_sub_le hr hOA hP, hT_eq⟩

end CircleTangentAngle

/-! ### 3. Contour-integral perturbation bounds (`\label{jan09l1}`, `\label{jan09l2}`) -/

section ContourPerturbation

/-- **Lemma `\label{jan09l1}`** (explicit derivative-bound form): for piecewise differentiable
paths `γ₁, γ₂` on `[0, 1]` with carriers in a compact set `K` and `f` continuous on `K`, if
`‖γ₁' - γ₂'‖ ≤ M₁` on common differentiable interior points and `‖γ₂'‖ ≤ M₂` on differentiable
interior points of `γ₂`, then
`‖∫_{γ₁} f - ∫_{γ₂} f‖ ≤ ‖f‖_K * M₁ + M₂ * ‖f ∘ γ₁ - f ∘ γ₂‖_{[0, 1]}`. -/
theorem norm_contourIntegral_sub_le_of_bounds
    {γ₁ γ₂ : ℝ → ℂ} {f : ℂ → ℂ} {K : Set ℂ} {M₁ M₂ : ℝ}
    (hK : IsCompact K) (h₁ : IsPiecewiseDiffPath γ₁ 0 1) (h₂ : IsPiecewiseDiffPath γ₂ 0 1)
    (h₁K : pathCarrier γ₁ 0 1 ⊆ K) (h₂K : pathCarrier γ₂ 0 1 ⊆ K)
    (hf : ContinuousOn f K)
    (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂)
    (hM₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ₁ t → DifferentiableAt ℝ γ₂ t →
      ‖deriv γ₁ t - deriv γ₂ t‖ ≤ M₁)
    (hM₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ₂ t → ‖deriv γ₂ t‖ ≤ M₂) :
    ‖contourIntegral f γ₁ 0 1 - contourIntegral f γ₂ 0 1‖ ≤
      compactSupNorm f K * M₁ + M₂ * supNormOn (fun t ↦ f (γ₁ t) - f (γ₂ t)) (Set.Icc 0 1) := by
  have hf₁ : ContinuousOn f (pathCarrier γ₁ 0 1) := hf.mono h₁K
  have hf₂ : ContinuousOn f (pathCarrier γ₂ 0 1) := hf.mono h₂K
  have hK_bdd : BddAbove ((fun z ↦ ‖f z‖) '' K) :=
    (hK.image_of_continuousOn (continuous_norm.comp_continuousOn hf)).bddAbove
  have hdiff_bdd : BddAbove ((fun t ↦ ‖f (γ₁ t) - f (γ₂ t)‖) '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn (continuous_norm.comp_continuousOn
      ((hf₁.comp h₁.isParamPath.continuousOn fun _ ht ↦ mem_pathCarrier_of_mem_Icc ht).sub
        (hf₂.comp h₂.isParamPath.continuousOn fun _ ht ↦ mem_pathCarrier_of_mem_Icc ht)))).bddAbove
  rw [contourIntegral_def, contourIntegral_def,
    ← intervalIntegral.integral_sub (h₁.intervalIntegrable_contourIntegrand hf₁)
      (h₂.intervalIntegrable_contourIntegrand hf₂)]
  set C : ℝ :=
    compactSupNorm f K * M₁ + M₂ * supNormOn (fun t ↦ f (γ₁ t) - f (γ₂ t)) (Icc 0 1)
  have hbound : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      ‖f (γ₁ t) * deriv γ₁ t - f (γ₂ t) * deriv γ₂ t‖ ≤ C := by
    filter_upwards [h₁.ae_mem_Ioo_and_differentiableAt,
      h₂.ae_mem_Ioo_and_differentiableAt] with t h1t h2t ht
    obtain ⟨htIoo, hd₁⟩ := h1t ht
    obtain ⟨_, hd₂⟩ := h2t ht
    have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self htIoo
    have hf_le : ‖f (γ₁ t)‖ ≤ compactSupNorm f K :=
      compactSupNorm_def f K ▸ le_csSup hK_bdd ⟨γ₁ t, h₁K (mem_pathCarrier_of_mem_Icc htIcc), rfl⟩
    have hfd_le : ‖f (γ₁ t) - f (γ₂ t)‖ ≤ supNormOn (fun s ↦ f (γ₁ s) - f (γ₂ s)) (Icc 0 1) :=
      supNormOn_def _ _ ▸ le_csSup hdiff_bdd ⟨t, htIcc, rfl⟩
    rw [show f (γ₁ t) * deriv γ₁ t - f (γ₂ t) * deriv γ₂ t =
      (deriv γ₁ t - deriv γ₂ t) * f (γ₁ t) + deriv γ₂ t * (f (γ₁ t) - f (γ₂ t)) by ring]
    calc
      ‖(deriv γ₁ t - deriv γ₂ t) * f (γ₁ t) + deriv γ₂ t * (f (γ₁ t) - f (γ₂ t))‖
          ≤ ‖(deriv γ₁ t - deriv γ₂ t) * f (γ₁ t)‖ +
              ‖deriv γ₂ t * (f (γ₁ t) - f (γ₂ t))‖ := norm_add_le _ _
      _ = ‖deriv γ₁ t - deriv γ₂ t‖ * ‖f (γ₁ t)‖ +
            ‖deriv γ₂ t‖ * ‖f (γ₁ t) - f (γ₂ t)‖ := by rw [norm_mul, norm_mul]
      _ ≤ M₁ * compactSupNorm f K +
            M₂ * supNormOn (fun s ↦ f (γ₁ s) - f (γ₂ s)) (Icc 0 1) :=
        add_le_add (mul_le_mul (hM₁ t htIoo hd₁ hd₂) hf_le (norm_nonneg _) hM₁_nn)
          (mul_le_mul (hM₂ t htIoo hd₂) hfd_le (norm_nonneg _) hM₂_nn)
      _ = C := by rw [mul_comm M₁ (compactSupNorm f K)]
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const_ae hbound

/-- **Lemma `\label{jan09l1}`** (supremum-norm form on differentiable interior points). -/
theorem norm_contourIntegral_sub_le
    {γ₁ γ₂ : ℝ → ℂ} {f : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (h₁ : IsPiecewiseDiffPath γ₁ 0 1) (h₂ : IsPiecewiseDiffPath γ₂ 0 1)
    (h₁K : pathCarrier γ₁ 0 1 ⊆ K) (h₂K : pathCarrier γ₂ 0 1 ⊆ K)
    (hf : ContinuousOn f K) :
    ‖contourIntegral f γ₁ 0 1 - contourIntegral f γ₂ 0 1‖ ≤
      compactSupNorm f K *
        supNormOn (fun t ↦ deriv γ₁ t - deriv γ₂ t)
          {t ∈ Set.Ioo (0 : ℝ) 1 | DifferentiableAt ℝ γ₁ t ∧ DifferentiableAt ℝ γ₂ t} +
      supNormOn (deriv γ₂) {t ∈ Set.Ioo (0 : ℝ) 1 | DifferentiableAt ℝ γ₂ t} *
        supNormOn (fun t ↦ f (γ₁ t) - f (γ₂ t)) (Set.Icc 0 1) := by
  obtain ⟨C₁, -, hC₁⟩ := h₁.exists_pos_norm_deriv_le_on_Icc
  obtain ⟨C₂, -, hC₂⟩ := h₂.exists_pos_norm_deriv_le_on_Icc
  have hbdd₁ : BddAbove ((fun t ↦ ‖deriv γ₁ t - deriv γ₂ t‖) ''
      {t ∈ Ioo (0 : ℝ) 1 | DifferentiableAt ℝ γ₁ t ∧ DifferentiableAt ℝ γ₂ t}) :=
    ⟨C₁ + C₂, by
      rintro _ ⟨t, ht, rfl⟩
      exact (norm_sub_le _ _).trans
        (add_le_add (hC₁ t (Ioo_subset_Icc_self ht.1)) (hC₂ t (Ioo_subset_Icc_self ht.1)))⟩
  have hbdd₂ : BddAbove ((fun t ↦ ‖deriv γ₂ t‖) ''
      {t ∈ Ioo (0 : ℝ) 1 | DifferentiableAt ℝ γ₂ t}) :=
    ⟨C₂, by rintro _ ⟨t, ht, rfl⟩; exact hC₂ t (Ioo_subset_Icc_self ht.1)⟩
  exact norm_contourIntegral_sub_le_of_bounds hK h₁ h₂ h₁K h₂K hf
    (supNormOn_nonneg _ _) (supNormOn_nonneg _ _)
    (fun t ht hd₁ hd₂ ↦ supNormOn_def _ _ ▸ le_csSup hbdd₁ ⟨t, ⟨ht, hd₁, hd₂⟩, rfl⟩)
    (fun t ht hd₂ ↦ supNormOn_def _ _ ▸ le_csSup hbdd₂ ⟨t, ⟨ht, hd₂⟩, rfl⟩)

/-- **Lemma `\label{jan09l2}`**: for compact `K ⊆ ℂ`, two linear paths `linPath a₁ b₁` and
`linPath a₂ b₂` in `K`, and `z₁ ∈ metricCompl K`,
`‖∫_{γ₁} dz/(z - z₁) - ∫_{γ₂} dz/(z - z₁)‖ ≤
  (‖γ₁ - γ₂‖_{[0,1]} / infDist z₁ K) * (2 + ‖b₂ - a₂‖ / infDist z₁ K)`. -/
theorem norm_contourIntegral_inv_sub_linPath_sub_le
    {K : Set ℂ} {a₁ b₁ a₂ b₂ z₁ : ℂ} (hK : IsCompact K)
    (h₁ : pathCarrier (linPath a₁ b₁) 0 1 ⊆ K) (h₂ : pathCarrier (linPath a₂ b₂) 0 1 ⊆ K)
    (hz₁ : z₁ ∈ metricCompl K) :
    ‖contourIntegral (fun z ↦ (z - z₁)⁻¹) (linPath a₁ b₁) 0 1 -
        contourIntegral (fun z ↦ (z - z₁)⁻¹) (linPath a₂ b₂) 0 1‖ ≤
      (supNormOn (fun t ↦ linPath a₁ b₁ t - linPath a₂ b₂ t) (Set.Icc 0 1) / Metric.infDist z₁ K) *
        (2 + ‖b₂ - a₂‖ / Metric.infDist z₁ K) := by
  set γ₁ := linPath a₁ b₁; set γ₂ := linPath a₂ b₂; set f : ℂ → ℂ := fun z ↦ (z - z₁)⁻¹
  set d : ℝ := Metric.infDist z₁ K; set δ : ℝ := supNormOn (fun t ↦ γ₁ t - γ₂ t) (Icc 0 1)
  have hγ₁ : IsPiecewiseDiffPath γ₁ 0 1 := (isDiffPath_linPath a₁ b₁).isPiecewiseDiffPath
  have hγ₂ : IsPiecewiseDiffPath γ₂ 0 1 := (isDiffPath_linPath a₂ b₂).isPiecewiseDiffPath
  have hK_ne : K.Nonempty := hγ₁.isParamPath.nonempty_pathCarrier.mono h₁
  have hd_pos : 0 < d := (mem_metricCompl_iff_infDist_pos hK_ne).mp hz₁
  have hd_le : ∀ z ∈ K, d ≤ ‖z - z₁‖ := fun z hz ↦ by
    have hle := Metric.infDist_le_dist_of_mem (x := z₁) hz; rwa [dist_comm, dist_eq_norm] at hle
  have hne_z₁ : ∀ z ∈ K, z - z₁ ≠ 0 := fun z hz ↦ norm_pos_iff.mp (hd_pos.trans_le (hd_le z hz))
  have hf : ContinuousOn f K := (continuousOn_id.sub continuousOn_const).inv₀ hne_z₁
  have hf_sup : compactSupNorm f K ≤ d⁻¹ := by
    rw [compactSupNorm_def]
    refine csSup_le (hK_ne.image _) fun _ ⟨z, hzK, hzeq⟩ ↦ ?_
    rw [← hzeq]; dsimp only [f]; rw [norm_inv]; exact inv_anti₀ hd_pos (hd_le z hzK)
  have hγ_diff_bdd : BddAbove ((fun t ↦ ‖γ₁ t - γ₂ t‖) '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn (continuous_norm.comp_continuousOn
      (hγ₁.isParamPath.continuousOn.sub hγ₂.isParamPath.continuousOn))).bddAbove
  have hγ_le_δ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ₁ t - γ₂ t‖ ≤ δ := fun t ht ↦ by
    rw [show δ = sSup ((fun s ↦ ‖γ₁ s - γ₂ s‖) '' Icc 0 1) from supNormOn_def _ _]
    exact le_csSup hγ_diff_bdd ⟨t, ht, rfl⟩
  have hf_diff_le : supNormOn (fun t ↦ f (γ₁ t) - f (γ₂ t)) (Icc 0 1) ≤ δ / d ^ 2 := by
    rw [supNormOn_def]
    refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) fun _ ⟨t, ht, hteq⟩ ↦ ?_
    rw [← hteq]
    have h1K : γ₁ t ∈ K := h₁ (mem_pathCarrier_of_mem_Icc ht)
    have h2K : γ₂ t ∈ K := h₂ (mem_pathCarrier_of_mem_Icc ht)
    have hsub_eq : f (γ₁ t) - f (γ₂ t) = -(γ₁ t - γ₂ t) / ((γ₁ t - z₁) * (γ₂ t - z₁)) := by
      dsimp only [f]; field_simp [hne_z₁ _ h1K, hne_z₁ _ h2K]; ring
    dsimp only
    rw [hsub_eq, norm_div, norm_neg, norm_mul]
    exact div_le_div₀ (supNormOn_nonneg _ _) (hγ_le_δ t ht) (sq_pos_of_pos hd_pos)
      (by rw [sq]; exact mul_le_mul (hd_le _ h1K) (hd_le _ h2K) hd_pos.le (norm_nonneg _))
  have hderiv_diff : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ₁ t → DifferentiableAt ℝ γ₂ t →
      ‖deriv γ₁ t - deriv γ₂ t‖ ≤ 2 * δ := fun t _ _ _ ↦ by
    rw [deriv_linPath, deriv_linPath, show (b₁ - a₁) - (b₂ - a₂) = (b₁ - b₂) - (a₁ - a₂) by ring]
    have h0 : ‖a₁ - a₂‖ ≤ δ := by
      simpa only [γ₁, γ₂, linPath_zero] using hγ_le_δ 0 ⟨le_rfl, zero_le_one⟩
    have h1 : ‖b₁ - b₂‖ ≤ δ := by
      simpa only [γ₁, γ₂, linPath_one] using hγ_le_δ 1 ⟨zero_le_one, le_rfl⟩
    exact (norm_sub_le _ _).trans (by linarith)
  have hmain := norm_contourIntegral_sub_le_of_bounds hK hγ₁ hγ₂ h₁ h₂ hf
    (mul_nonneg zero_le_two (supNormOn_nonneg _ _)) (norm_nonneg _) hderiv_diff
    (fun t _ _ ↦ by rw [deriv_linPath])
  refine (hmain.trans (add_le_add
    (mul_le_mul_of_nonneg_right hf_sup (mul_nonneg zero_le_two (supNormOn_nonneg _ _)))
    (mul_le_mul_of_nonneg_left hf_diff_le (norm_nonneg _)))).trans_eq ?_
  change d⁻¹ * (2 * δ) + ‖b₂ - a₂‖ * (δ / d ^ 2) = (δ / d) * (2 + ‖b₂ - a₂‖ / d)
  field_simp [hd_pos.ne']

end ContourPerturbation

/-! ### 4. Winding number invariance and vanishing (`\label{oct31p1}`–`\label{feb06l1}`) -/

section WindingVanishing

/-- **Proposition `\label{oct31p1}`** (general continuous-path form): if `γ` is a piecewise
differentiable closed path and `μ` is a parameterized path in `metricCompl (pathCarrier γ a b)`
joining `z₁` to `z₂`, then `windingNumber γ a b z₁ = windingNumber γ a b z₂`. -/
theorem IsPiecewiseDiffPath.windingNumber_eq_of_isParamPath
    {γ μ : ℝ → ℂ} {a b c d : ℝ} {z₁ z₂ : ℂ}
    (hγ : IsPiecewiseDiffPath γ a b) (hclosed : γ a = γ b)
    (hμ : IsParamPath μ c d) (hμ₀ : μ c = z₁) (hμ₁ : μ d = z₂)
    (hsub : pathCarrier μ c d ⊆ metricCompl (pathCarrier γ a b)) :
    TauCeti.Contour.windingNumber γ a b z₁ = TauCeti.Contour.windingNumber γ a b z₂ := by
  have hpre : IsPreconnected (pathCarrier μ c d) :=
    hμ.pathCarrier_eq_image ▸ isPreconnected_Icc.image μ hμ.continuousOn
  have hz₁ : z₁ ∈ pathCarrier μ c d :=
    hμ₀ ▸ mem_pathCarrier_of_mem_Icc (left_mem_Icc.mpr hμ.lt.le)
  have hz₂ : z₂ ∈ pathCarrier μ c d :=
    hμ₁ ▸ mem_pathCarrier_of_mem_Icc (right_mem_Icc.mpr hμ.lt.le)
  have hz₂_comp : z₂ ∈ connectedComponentIn ((γ '' uIcc a b)ᶜ) z₁ :=
    hpre.subset_connectedComponentIn hz₁
      (metricCompl_pathCarrier_eq_compl_image_uIcc hγ.isParamPath ▸ hsub) hz₂
  exact (hγ.absolutelyContinuousOnInterval.windingNumber_eq_of_mem_connectedComponentIn
    hclosed hz₂_comp).symm

/-- **Proposition `\label{oct31p1}`** (piecewise differentiable path form). -/
theorem IsPiecewiseDiffPath.windingNumber_eq_of_isPiecewiseDiffPath
    {γ μ : ℝ → ℂ} {a b c d : ℝ} {z₁ z₂ : ℂ}
    (hγ : IsPiecewiseDiffPath γ a b) (hclosed : γ a = γ b)
    (hμ : IsPiecewiseDiffPath μ c d) (hμ₀ : μ c = z₁) (hμ₁ : μ d = z₂)
    (hsub : pathCarrier μ c d ⊆ metricCompl (pathCarrier γ a b)) :
    TauCeti.Contour.windingNumber γ a b z₁ = TauCeti.Contour.windingNumber γ a b z₂ :=
  hγ.windingNumber_eq_of_isParamPath hclosed hμ.isParamPath hμ₀ hμ₁ hsub

/-- **Lemma `\label{oct31l2}`**: for any piecewise differentiable closed path `γ : [a, b] → ℂ`,
there exists `R > 0` such that `windingNumber γ a b ζ = 0` whenever `R < ‖ζ‖`. -/
theorem IsPiecewiseDiffPath.exists_windingNumber_eq_zero_of_norm_gt
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsPiecewiseDiffPath γ a b) (hclosed : γ a = γ b) :
    ∃ R > 0, ∀ ζ : ℂ, R < ‖ζ‖ → TauCeti.Contour.windingNumber γ a b ζ = 0 := by
  have hab : a < b := hγ.isParamPath.lt
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  obtain ⟨M, hM_pos, -, hM_ae⟩ := hγ.exists_deriv_bound
  obtain ⟨C, hC_pos, hC⟩ := hγ.isParamPath.isCompact_pathCarrier.isBounded.exists_pos_norm_le
  set L : ℝ := (b - a) * (1 + M) / (2 * Real.pi)
  have hL_pos : 0 < L := by positivity
  refine ⟨C + L, by linarith, fun ζ hζ ↦ ?_⟩
  have hdist_gt : ∀ z ∈ pathCarrier γ a b, L < ‖z - ζ‖ := fun z hz ↦ by
    have htri : ‖ζ‖ ≤ ‖z - ζ‖ + ‖z‖ := by
      simpa only [norm_sub_rev] using norm_le_norm_sub_add ζ z
    linarith [hC z hz]
  have hζ_compl : ζ ∈ metricCompl (pathCarrier γ a b) := by
    rw [mem_metricCompl_iff_infDist_pos hγ.isParamPath.nonempty_pathCarrier]
    exact hL_pos.trans_le ((Metric.le_infDist hγ.isParamPath.nonempty_pathCarrier).mpr
      fun z hz ↦ by rw [dist_comm, dist_eq_norm]; exact (hdist_gt z hz).le)
  have hnorm_lt : ‖TauCeti.Contour.windingNumber γ a b ζ‖ < 1 := by
    rw [hγ.windingNumber_eq_contourIntegral hζ_compl, contourIntegral_def, norm_mul, norm_inv,
      norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg
        Real.pi_pos.le, Complex.norm_I, mul_one]
    have hae_bound : ∀ᵐ t ∂volume, t ∈ uIoc a b → ‖(γ t - ζ)⁻¹ * deriv γ t‖ ≤ M / L := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hM_ae] with t htM ht
      rw [uIoc_of_le hab.le] at ht; rw [norm_mul, norm_inv, inv_mul_eq_div]
      exact div_le_div₀ hM_pos.le (htM ht) hL_pos
        (hdist_gt (γ t) (mem_pathCarrier_of_mem_Icc (Ioc_subset_Icc_self ht))).le
    have hint_le : ‖∫ t in a..b, (γ t - ζ)⁻¹ * deriv γ t‖ ≤ M / L * (b - a) := by
      simpa only [abs_of_pos hba_pos] using
        intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_bound
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    calc
      (2 * Real.pi)⁻¹ * ‖∫ t in a..b, (γ t - ζ)⁻¹ * deriv γ t‖
          ≤ (2 * Real.pi)⁻¹ * (M / L * (b - a)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h2pi_pos.le)
      _ = M / (1 + M) := by
        dsimp only [L]
        field_simp [h2pi_pos.ne', hba_pos.ne', (show (0 : ℝ) < 1 + M by linarith).ne']
      _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨n, hn⟩ := hγ.exists_int_windingNumber hclosed hζ_compl
  rw [hn] at hnorm_lt ⊢
  rw [Complex.norm_intCast, ← Int.cast_abs, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num,
    Int.cast_lt] at hnorm_lt
  have hbounds := abs_lt.mp hnorm_lt
  have hn0 : n = 0 := by omega
  simp [hn0]

/-- **Lemma `\label{jan06l1}`**: if `γ : [a, b] → ℂ` is a piecewise differentiable closed path
with `pathCarrier γ a b ⊆ Metric.ball c r` (`r > 0`), then `windingNumber γ a b ζ = 0` for all
`ζ ∈ metricCompl (Metric.ball c r)`. -/
theorem IsPiecewiseDiffPath.windingNumber_eq_zero_of_subset_ball
    {γ : ℝ → ℂ} {a b r : ℝ} {c ζ : ℂ} (hγ : IsPiecewiseDiffPath γ a b) (hclosed : γ a = γ b)
    (hr : 0 < r) (hsub : pathCarrier γ a b ⊆ Metric.ball c r)
    (hζ : ζ ∈ metricCompl (Metric.ball c r)) :
    TauCeti.Contour.windingNumber γ a b ζ = 0 := by
  obtain ⟨R, -, hR⟩ := hγ.exists_windingNumber_eq_zero_of_norm_gt hclosed
  by_cases hgt : R < ‖ζ‖
  · exact hR ζ hgt
  · push Not at hgt
    have hr_lt : r < ‖ζ - c‖ := by
      rwa [mem_metricCompl_iff_notMem_closure, closure_ball c hr.ne', Metric.mem_closedBall,
        dist_eq_norm, not_le] at hζ
    have hζc_pos : 0 < ‖ζ - c‖ := hr.trans hr_lt
    set s : ℝ := (R + ‖c‖ + 1) / ‖ζ - c‖
    have hs_gt : 1 < s := by rw [one_lt_div hζc_pos]; linarith [norm_sub_le ζ c]
    set ζ₁ : ℂ := c + s • (ζ - c)
    have hζ₁_norm : R < ‖ζ₁‖ := by
      have hsub_norm : ‖ζ₁ - c‖ = R + ‖c‖ + 1 := by
        rw [show ζ₁ - c = s • (ζ - c) by simp [ζ₁], norm_smul,
          Real.norm_of_nonneg (zero_le_one.trans hs_gt.le), div_mul_cancel₀ _ hζc_pos.ne']
      linarith [norm_sub_le ζ₁ c]
    have hseg_sub : pathCarrier (linPath ζ ζ₁) 0 1 ⊆ metricCompl (pathCarrier γ a b) := by
      refine Subset.trans ?_ (metricCompl_anti hsub)
      rw [pathCarrier_linPath, segment_eq_image_Icc]
      rintro _ ⟨t, ⟨ht₀, _⟩, rfl⟩
      rw [mem_metricCompl_iff_notMem_closure, closure_ball c hr.ne', Metric.mem_closedBall,
        dist_eq_norm, not_le]
      have hfactor : 1 ≤ 1 + t * (s - 1) := by nlinarith
      have hdiff : ((1 - t) • ζ + t • ζ₁) - c = (1 + t * (s - 1)) • (ζ - c) := by
        simp only [ζ₁, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_add,
          Complex.ofReal_mul, Complex.ofReal_one]; ring
      rw [hdiff, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hfactor)]
      exact hr_lt.trans_le (le_mul_of_one_le_left hζc_pos.le hfactor)
    exact (hγ.windingNumber_eq_of_isParamPath hclosed (isPolygonalPath_linPath ζ ζ₁).isParamPath
      (linPath_zero ζ ζ₁) (linPath_one ζ ζ₁) hseg_sub).trans (hR ζ₁ hζ₁_norm)

/-- **Lemma `\label{feb06l1}`** (generalized to any piecewise differentiable Jordan curve): if
`γ : [a, b] → ℂ` is a piecewise differentiable Jordan curve, then `windingNumber γ a b ζ = 0` for
every `ζ ∈ curveOut γ a b`. -/
theorem IsParamJordanCurve.windingNumber_eq_zero_of_mem_curveOut
    {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsParamJordanCurve γ a b) (hpw : IsPiecewiseDiffPath γ a b)
    {ζ : ℂ} (hζ : ζ ∈ curveOut γ a b) :
    TauCeti.Contour.windingNumber γ a b ζ = 0 := by
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := hpw.exists_windingNumber_eq_zero_of_norm_gt hγ.eq_endpoints
  obtain ⟨R₂, -, hR₂⟩ := hγ.exists_norm_gt_index_eq_zero
  obtain ⟨R₃, -, hR₃⟩ := hγ.isParamPath.isCompact_pathCarrier.isBounded.exists_pos_norm_le
  set R : ℝ := max (max R₁ R₂) R₃ + 1
  have hR_pos : 0 < R := by linarith [le_max_left R₁ R₂, le_max_left (max R₁ R₂) R₃]
  set ζ₁ : ℂ := (R : ℂ)
  have hζ₁_norm : ‖ζ₁‖ = R := by simp only [ζ₁, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  have hζ₁_gt₁ : R₁ < ‖ζ₁‖ := by
    rw [hζ₁_norm]; linarith [le_max_left R₁ R₂, le_max_left (max R₁ R₂) R₃]
  have hζ₁_gt₂ : R₂ < ‖ζ₁‖ := by
    rw [hζ₁_norm]; linarith [le_max_right R₁ R₂, le_max_left (max R₁ R₂) R₃]
  have hζ₁_gt₃ : R₃ < ‖ζ₁‖ := by rw [hζ₁_norm]; linarith [le_max_right (max R₁ R₂) R₃]
  have hζ₁_compl : ζ₁ ∈ metricCompl (pathCarrier γ a b) := by
    rw [mem_metricCompl_iff_notMem_closure, (isClosed_pathCarrier γ a b).closure_eq]
    exact fun hmem ↦ not_lt_of_ge (hR₃ ζ₁ hmem) hζ₁_gt₃
  have hζ_compl : ζ ∈ metricCompl (pathCarrier γ a b) := (curveOut_def γ a b ▸ hζ).1
  have hind_eq : jordanCurveIndex γ a b ζ = jordanCurveIndex γ a b ζ₁ :=
    (curveOut_def γ a b ▸ hζ).2.trans (hR₂ ζ₁ hζ₁_gt₂).symm
  obtain ⟨μ, hμ, hμ₀, hμ₁, c, -, hbd⟩ :=
    (hγ.jordanCurveIndex_eq_iff_exists_polygonalPath hζ_compl hζ₁_compl).mp hind_eq
  exact (hpw.windingNumber_eq_of_isPiecewiseDiffPath hγ.eq_endpoints hμ.isPiecewiseDiffPath
    hμ₀ hμ₁ hbd.subset_metricCompl).trans (hR₁ ζ₁ hζ₁_gt₁)

end WindingVanishing

end Papers.arxiv_2502_09784

end

end
