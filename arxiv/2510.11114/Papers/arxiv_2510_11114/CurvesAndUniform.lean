module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Alan P Jose, "Rough
   isometry between Gromov hyperbolic spaces and unbounded uniformization", arXiv:2510.11114,
   https://arxiv.org/abs/2510.11114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GromovHyperbolicDomains.UniformDomains
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.UniformSpace.Completion
public import TauCeti.Topology.MetricSpace.Length

/-!
# Rectifiable Curves, Arclength Parametrization, and Uniform Metric Spaces

This module formalizes the foundational metric-space curve and uniformity definitions of
Vasudevarao Allu and Alan P Jose, *Rough isometry between Gromov hyperbolic spaces and unbounded
uniformization* (`arXiv:2510.11114v1`):

- **Rectifiable curves and curve length (`IsRectifiableOn`, `curveLength`)**: curves
  $\gamma : \mathbb{R} \to X$ of finite total variation `eVariationOn γ (Set.Icc a b)`, with
  nonnegativity, endpoint distance bounds, concatenation additivity (`curveLength_add`), and
  invariance under monotone reparametrization (`curveLength_comp_monotoneOn`).
- **Arclength parametrization and reparametrization (`IsArclengthParam`,
  `exists_arclengthReparam`)**: unit-speed curves on $[0, L]$, arclength reparametrization of
  geodesic segments (`IsArclengthParam.isGeodesicSegment_arclength`), and existence of a
  continuous arclength reparametrization $\gamma_{\mathrm{arc}} : [0, L] \to X$ via the
  right-continuous generalized inverse of cumulative arclength $s(t) = l(\gamma|_{[0, t]})$ for
  any continuous rectifiable curve joining two points in a metric space.
- **Metric completion boundary and uniform metric spaces (`completionEmbed`, `metricBoundary`,
  `boundaryDistCompletion`, `IsUniformCurveInSpace`, `IsUniformMetricSpace`)**: Definition 2.1
  of locally compact, non-complete $A$-uniform metric spaces
  $(X, d_X)$ relative to the metric boundary $\partial X = \overline{X} \setminus \iota(X)$ in
  `UniformSpace.Completion X`, together with the equivalence
  `isUniformCurveInSpace_iff_isUniformCurve` and the embedding theorem
  `IsUniformMetricSpace.isUniformDomain` into `Metric.IsUniformDomain`.

## Main declarations

- `Papers.arxiv_2510_11114.IsRectifiableOn`, `Papers.arxiv_2510_11114.curveLength`:
  finite-variation predicate and real-valued curve length on $[a, b]$.
- `Papers.arxiv_2510_11114.curveLength_add`,
  `Papers.arxiv_2510_11114.curveLength_comp_monotoneOn`: additivity and monotone
  reparametrization invariance of curve length.
- `Papers.arxiv_2510_11114.IsArclengthParam`,
  `Papers.arxiv_2510_11114.IsArclengthParam.isGeodesicSegment_arclength`,
  `Papers.arxiv_2510_11114.exists_arclengthReparam`: arclength parametrization and existence of
  arclength reparametrizations for continuous rectifiable curves.
- `Papers.arxiv_2510_11114.completionEmbed`, `Papers.arxiv_2510_11114.metricBoundary`,
  `Papers.arxiv_2510_11114.boundaryDistCompletion`: isometric embedding into the metric
  completion, metric boundary $\partial X$, and boundary distance $\delta_X$.
- `Papers.arxiv_2510_11114.IsUniformCurveInSpace`,
  `Papers.arxiv_2510_11114.IsUniformMetricSpace`,
  `Papers.arxiv_2510_11114.isUniformCurveInSpace_iff_isUniformCurve`,
  `Papers.arxiv_2510_11114.IsUniformMetricSpace.isUniformDomain`: $A$-uniform curves and
  $A$-uniform metric spaces, and equivalence with `Metric.IsUniformDomain` on the completion
  image.

## Source correspondence

Read against the compiled TeX source in `arXiv:2510.11114v1`:

- Section 2, arclength parametrization convention (Section 3,
  line 315): `IsRectifiableOn`, `curveLength`, `curveLength_add`, `curveLength_comp_monotoneOn`,
  `IsArclengthParam`, `IsArclengthParam.isGeodesicSegment_arclength`, `exists_arclengthReparam`.
- Definition 2.1 (`\label{allu_jose_004_001ab}`, equations `\eqref{allu_jose_004_001a}` and
  `\eqref{allu_jose_004_001b}`): `completionEmbed`, `metricBoundary`, `boundaryDistCompletion`,
  `IsUniformCurveInSpace`, `IsUniformMetricSpace`, `isUniformCurveInSpace_iff_isUniformCurve`,
  `IsUniformMetricSpace.isUniformDomain`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_11114

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### Rectifiable curves and curve length -/

section RectifiableCurves

variable {X : Type*} [PseudoMetricSpace X]

/-- A curve $\gamma : \mathbb{R} \to X$ in a pseudometric space is **rectifiable on $[a, b]$** if
its total variation `eVariationOn γ (Set.Icc a b)` is finite. -/
def IsRectifiableOn (γ : ℝ → X) (a b : ℝ) : Prop :=
  eVariationOn γ (Icc a b) ≠ ⊤

/-- Definitional unfolding of `IsRectifiableOn`. -/
lemma isRectifiableOn_def (γ : ℝ → X) (a b : ℝ) :
    IsRectifiableOn γ a b = (eVariationOn γ (Icc a b) ≠ ⊤) := rfl

/-- Characterization of `IsRectifiableOn`. -/
@[simp, grind =]
lemma isRectifiableOn_iff {γ : ℝ → X} {a b : ℝ} :
    IsRectifiableOn γ a b ↔ eVariationOn γ (Icc a b) ≠ ⊤ := Iff.rfl

/-- A curve rectifiable on $[a, d]$ is rectifiable on every subinterval
$[b, c] \subseteq [a, d]$. -/
lemma IsRectifiableOn.mono {γ : ℝ → X} {a b c d : ℝ} (h : IsRectifiableOn γ a d)
    (hab : a ≤ b) (hcd : c ≤ d) : IsRectifiableOn γ b c :=
  ne_top_of_le_ne_top h (eVariationOn.mono γ (Icc_subset_Icc hab hcd))

/-- The **length** $l(\gamma|_{[a, b]})$ of a curve $\gamma : \mathbb{R} \to X$ on $[a, b]$,
defined as `(eVariationOn γ (Set.Icc a b)).toReal` (totalized to $0$ when the variation is
infinite). -/
noncomputable def curveLength (γ : ℝ → X) (a b : ℝ) : ℝ :=
  (eVariationOn γ (Icc a b)).toReal

/-- Definitional unfolding of `curveLength`. -/
lemma curveLength_def (γ : ℝ → X) (a b : ℝ) :
    curveLength γ a b = (eVariationOn γ (Icc a b)).toReal := rfl

/-- The length of any curve on $[a, b]$ is nonnegative. -/
lemma curveLength_nonneg (γ : ℝ → X) (a b : ℝ) : 0 ≤ curveLength γ a b :=
  ENNReal.toReal_nonneg

/-- The length of a curve on a degenerate interval $[a, a]$ vanishes. -/
@[simp, grind =]
lemma curveLength_self (γ : ℝ → X) (a : ℝ) : curveLength γ a a = 0 := by
  simp [curveLength_def]

/-- For a rectifiable curve on $[a, b]$, `ENNReal.ofReal (curveLength γ a b)` recovers the extended
variation `eVariationOn γ (Set.Icc a b)`. -/
lemma IsRectifiableOn.ofReal_curveLength {γ : ℝ → X} {a b : ℝ} (h : IsRectifiableOn γ a b) :
    ENNReal.ofReal (curveLength γ a b) = eVariationOn γ (Icc a b) :=
  ENNReal.ofReal_toReal h

/-- The distance between the endpoints of a rectifiable curve on $[a, b]$ ($a \le b$) is at most
its length. -/
theorem dist_le_curveLength {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hrect : IsRectifiableOn γ a b) :
    dist (γ a) (γ b) ≤ curveLength γ a b := by
  have hbv : BoundedVariationOn γ (Icc a b) := hrect
  exact hbv.dist_le (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)

/-- Monotonicity of `curveLength` on subintervals of a rectifiable curve. -/
theorem curveLength_mono {γ : ℝ → X} {a b c d : ℝ} (hrect : IsRectifiableOn γ a d)
    (hab : a ≤ b) (hcd : c ≤ d) : curveLength γ b c ≤ curveLength γ a d :=
  ENNReal.toReal_mono hrect (eVariationOn.mono γ (Icc_subset_Icc hab hcd))

/-- Additivity of curve length under concatenation at $b \in [a, c]$ for rectifiable curves. -/
theorem curveLength_add {γ : ℝ → X} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hrect : IsRectifiableOn γ a c) :
    curveLength γ a b + curveLength γ b c = curveLength γ a c := by
  have hsum : eVariationOn γ (Icc a b) + eVariationOn γ (Icc b c) = eVariationOn γ (Icc a c) := by
    simpa only [univ_inter] using eVariationOn.Icc_add_Icc γ (s := univ) hab hbc (mem_univ b)
  have hne : eVariationOn γ (Icc a b) ≠ ⊤ ∧ eVariationOn γ (Icc b c) ≠ ⊤ :=
    ENNReal.add_ne_top.mp (hsum.symm ▸ hrect)
  rw [curveLength_def, curveLength_def, curveLength_def, ← hsum,
    ENNReal.toReal_add hne.1 hne.2]

/-- Reparametrizing a curve by a monotone map sending $[a, b]$ onto $[c, d]$ preserves curve
length. -/
theorem curveLength_comp_monotoneOn (γ : ℝ → X) {φ : ℝ → ℝ} {a b c d : ℝ}
    (hφ : MonotoneOn φ (Icc a b)) (him : φ '' Icc a b = Icc c d) :
    curveLength (γ ∘ φ) a b = curveLength γ c d := by
  rw [curveLength_def, curveLength_def, eVariationOn.comp_eq_of_monotoneOn γ φ hφ, him]

end RectifiableCurves

/-! ### Arclength parametrization and reparametrization -/

section ArclengthParam

/-- A curve $\gamma : \mathbb{R} \to X$ is **parametrized by arclength** on $[0, L]$ if $0 \le L$,
$\gamma$ is continuous on $[0, L]$, and the total variation of $\gamma$ on every subinterval
$[s, t] \subseteq [0, L]$ equals $t - s$. -/
def IsArclengthParam {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) (L : ℝ) : Prop :=
  0 ≤ L ∧ ContinuousOn γ (Icc 0 L) ∧
    ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L, s ≤ t →
      eVariationOn γ (Icc s t) = ENNReal.ofReal (t - s)

/-- Definitional unfolding of `IsArclengthParam`. -/
lemma isArclengthParam_def {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) (L : ℝ) :
    IsArclengthParam γ L = (0 ≤ L ∧ ContinuousOn γ (Icc 0 L) ∧
      ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L, s ≤ t →
        eVariationOn γ (Icc s t) = ENNReal.ofReal (t - s)) := rfl

/-- Characterization of `IsArclengthParam`. -/
@[simp, grind =]
lemma isArclengthParam_iff {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {L : ℝ} :
    IsArclengthParam γ L ↔ 0 ≤ L ∧ ContinuousOn γ (Icc 0 L) ∧
      ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L, s ≤ t →
        eVariationOn γ (Icc s t) = ENNReal.ofReal (t - s) := Iff.rfl

section ArclengthLemmas

variable {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {L : ℝ}

/-- The length parameter $L$ of an arclength-parametrized curve satisfies $0 \le L$. -/
lemma IsArclengthParam.nonneg (h : IsArclengthParam γ L) : 0 ≤ L := h.1

/-- An arclength-parametrized curve on $[0, L]$ is continuous on $[0, L]$. -/
lemma IsArclengthParam.continuousOn (h : IsArclengthParam γ L) : ContinuousOn γ (Icc 0 L) := h.2.1

/-- An arclength-parametrized curve on $[0, L]$ is $1$-Lipschitz on $[0, L]$. -/
theorem IsArclengthParam.dist_le (h : IsArclengthParam γ L) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) L)
    (ht : t ∈ Icc (0 : ℝ) L) : dist (γ s) (γ t) ≤ |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]
    exact this ht hs (le_of_not_ge hst)
  have hed : ENNReal.ofReal (dist (γ s) (γ t)) ≤ ENNReal.ofReal (t - s) := by
    rw [← edist_dist, ← h.2.2 s hs t ht hst]
    exact eVariationOn.edist_le γ (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
  rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hst)).mp hed

/-- Along an arclength-parametrized curve on $[0, L]$, the length of $[s, t] \subseteq [0, L]$
equals $t - s$. -/
theorem IsArclengthParam.curveLength_eq (h : IsArclengthParam γ L) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) L) (ht : t ∈ Icc (0 : ℝ) L) (hst : s ≤ t) :
    curveLength γ s t = t - s := by
  rw [curveLength_def, h.2.2 s hs t ht hst, ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]

/-- Every subsegment $[s, t] \subseteq [0, L]$ of an arclength-parametrized curve is
rectifiable. -/
theorem IsArclengthParam.isRectifiableOn (h : IsArclengthParam γ L) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) L) (ht : t ∈ Icc (0 : ℝ) L) (hst : s ≤ t) :
    IsRectifiableOn γ s t := by
  rw [isRectifiableOn_iff, h.2.2 s hs t ht hst]
  exact ENNReal.ofReal_ne_top

/-- A constant curve is parametrized by arclength on $[0, 0]$. -/
theorem isArclengthParam_const (x : X) : IsArclengthParam (fun _ : ℝ ↦ x) 0 := by
  refine ⟨le_rfl, continuousOn_const, fun s hs t ht hst ↦ ?_⟩
  have hs0 : s = 0 := le_antisymm hs.2 hs.1
  have ht0 : t = 0 := le_antisymm ht.2 ht.1
  subst hs0 ht0
  simp

/-- Rescaling a geodesic segment $\gamma : [0, 1] \to X$ from $x$ to $y$ by $s \mapsto
\gamma(s / \mathrm{dist}(x, y))$ produces an arclength parametrization on
$[0, \mathrm{dist}(x, y)]$ (reducing to the constant curve at $x$ on $[0, 0]$ when
$\mathrm{dist}(x, y) = 0$). -/
theorem IsArclengthParam.isGeodesicSegment_arclength {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) :
    IsArclengthParam (fun s ↦ γ (s / dist x y)) (dist x y) := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hd_pos
  · have hconst : (fun s : ℝ ↦ γ (s / dist x y)) = fun _ ↦ x := by
      ext s
      rw [← hd0, div_zero, hγ.source]
    rw [hconst, ← hd0]
    exact isArclengthParam_const x
  · let L : ℝ := dist x y
    let φ : ℝ → ℝ := fun s ↦ s / L
    have hφ_mono : Monotone φ := fun a b hab ↦ div_le_div_of_nonneg_right hab hd_pos.le
    have hmaps : MapsTo φ (Icc 0 L) (Icc 0 1) := fun s hs ↦
      ⟨div_nonneg hs.1 hd_pos.le, (div_le_one hd_pos).mpr hs.2⟩
    have hφ_cont : ContinuousOn φ (Icc 0 L) := (continuous_id.div_const L).continuousOn
    refine ⟨hd_pos.le, hγ.continuousOn.comp hφ_cont hmaps, fun s hs t ht hst ↦ ?_⟩
    have him : φ '' Icc s t = Icc (s / L) (t / L) := by
      refine Subset.antisymm ?_
        (intermediate_value_Icc hst (hφ_cont.mono (Icc_subset_Icc hs.1 ht.2)))
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨div_le_div_of_nonneg_right hu.1 hd_pos.le,
        div_le_div_of_nonneg_right hu.2 hd_pos.le⟩
    change eVariationOn (γ ∘ φ) (Icc s t) = ENNReal.ofReal (t - s)
    rw [eVariationOn.comp_eq_of_monotoneOn γ φ (hφ_mono.monotoneOn _), him,
      hγ.eVariationOn_eq_edist (hmaps hs) (hmaps ht) (hφ_mono hst), edist_dist,
      hγ.dist_eq _ (hmaps hs) _ (hmaps ht), abs_of_nonpos (sub_nonpos.mpr (hφ_mono hst)),
      neg_sub]
    change ENNReal.ofReal ((t / L - s / L) * L) = ENNReal.ofReal (t - s)
    rw [← sub_div, div_mul_cancel₀ _ hd_pos.ne']

end ArclengthLemmas

section ArclengthReparam

private lemma continuousOn_curveLength_zero {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    (hcont : ContinuousOn γ (Icc 0 1)) (hrect : IsRectifiableOn γ 0 1) :
    ContinuousOn (fun t : ℝ ↦ curveLength γ 0 t) (Icc 0 1) := by
  have hbv : BoundedVariationOn γ (Icc 0 1) := hrect
  intro x hx
  have hleft : Tendsto (fun y : ℝ ↦ curveLength γ 0 y) (𝓝[Icc 0 1 ∩ Iio x] x)
      (𝓝 (curveLength γ 0 x)) := by
    have ht := hbv.tendsto_eVariationOn_Icc_left
      ((hcont x hx).mono inter_subset_left) hx
    rw [edist_self] at ht
    have hreal : Tendsto (fun y : ℝ ↦ (eVariationOn γ (Icc y x)).toReal)
        (𝓝[Icc 0 1 ∩ Iio x] x) (𝓝 0) := by
      have h0 : (0 : ℝ≥0∞).toReal = 0 := rfl
      rw [← h0]
      refine (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ht.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hsub : Icc (0 : ℝ) 1 ∩ Icc y x = Icc y x :=
        inter_eq_right.mpr (Icc_subset_Icc hy.1.1 hx.2)
      rw [hsub]
    have hdiff : Tendsto (fun y : ℝ ↦ curveLength γ 0 x - curveLength γ y x)
        (𝓝[Icc 0 1 ∩ Iio x] x) (𝓝 (curveLength γ 0 x - 0)) :=
      tendsto_const_nhds.sub hreal
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hadd := curveLength_add hy.1.1 hy.2.le (hrect.mono le_rfl hx.2)
    linarith
  have hright : Tendsto (fun y : ℝ ↦ curveLength γ 0 y) (𝓝[Icc 0 1 ∩ Ioi x] x)
      (𝓝 (curveLength γ 0 x)) := by
    have ht := hbv.tendsto_eVariationOn_Icc_right
      ((hcont x hx).mono inter_subset_left) hx
    rw [edist_self] at ht
    have hreal : Tendsto (fun y : ℝ ↦ (eVariationOn γ (Icc x y)).toReal)
        (𝓝[Icc 0 1 ∩ Ioi x] x) (𝓝 0) := by
      have h0 : (0 : ℝ≥0∞).toReal = 0 := rfl
      rw [← h0]
      refine (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ht.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hsub : Icc (0 : ℝ) 1 ∩ Icc x y = Icc x y :=
        inter_eq_right.mpr (Icc_subset_Icc hx.1 hy.1.2)
      rw [hsub]
    have hsum : Tendsto (fun y : ℝ ↦ curveLength γ 0 x + curveLength γ x y)
        (𝓝[Icc 0 1 ∩ Ioi x] x) (𝓝 (curveLength γ 0 x + 0)) :=
      tendsto_const_nhds.add hreal
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact curveLength_add hx.1 hy.2.le (hrect.mono le_rfl hy.1.2)
  have hunion : Icc (0 : ℝ) 1 = (Icc 0 1 ∩ Iio x) ∪ ({x} ∪ (Icc 0 1 ∩ Ioi x)) := by
    ext y
    simp only [mem_Icc, mem_union, mem_inter_iff, mem_Iio, mem_singleton_iff, mem_Ioi]
    constructor
    · rintro ⟨hy0, hy1⟩
      rcases lt_trichotomy y x with hlt | rfl | hgt
      · exact Or.inl ⟨⟨hy0, hy1⟩, hlt⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨⟨hy0, hy1⟩, hgt⟩)
    · rintro (⟨hy, _⟩ | rfl | ⟨hy, _⟩)
      · exact hy
      · exact hx
      · exact hy
  rw [ContinuousWithinAt, hunion, nhdsWithin_union, nhdsWithin_union, nhdsWithin_singleton,
    tendsto_sup, tendsto_sup]
  exact ⟨hleft, tendsto_pure_nhds _ _, hright⟩

private lemma eq_of_curveLength_zero_eq {X : Type*} [MetricSpace X] {γ : ℝ → X}
    (hrect : IsRectifiableOn γ 0 1) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (0 : ℝ) 1)
    (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) (hs : curveLength γ 0 t₁ = curveLength γ 0 t₂) :
    γ t₁ = γ t₂ := by
  wlog h₁₂ : t₁ ≤ t₂ generalizing t₁ t₂
  · exact (this ht₂ ht₁ hs.symm (le_of_not_ge h₁₂)).symm
  have hadd := curveLength_add ht₁.1 h₁₂ (hrect.mono le_rfl ht₂.2)
  have hlen0 : curveLength γ t₁ t₂ = 0 := by linarith
  have hvar0 : eVariationOn γ (Icc t₁ t₂) = 0 := by
    rw [curveLength_def, ENNReal.toReal_eq_zero_iff] at hlen0
    rcases hlen0 with h0 | htop
    · exact h0
    · exact absurd htop (hrect.mono ht₁.1 ht₂.2)
  have hed : edist (γ t₁) (γ t₂) = 0 :=
    le_antisymm (hvar0 ▸ eVariationOn.edist_le γ (left_mem_Icc.mpr h₁₂) (right_mem_Icc.mpr h₁₂))
      zero_le
  exact eq_of_edist_eq_zero hed

/-- **Arclength reparametrization**: every continuous rectifiable curve $\gamma : \mathbb{R} \to X$
joining $x$ to $y$ in a metric space admits a unit-speed reparametrization
$\gamma_{\mathrm{arc}} : \mathbb{R} \to X$ on $[0, L]$ ($L = l(\gamma|_{[0, 1]})$) and a
monotone reparametrization $\tau : \mathbb{R} \to \mathbb{R}$ mapping $[0, 1]$ into $[0, L]$
with $\tau(0) = 0$, $\tau(1) = L$, $\gamma_{\mathrm{arc}}(0) = x$, $\gamma_{\mathrm{arc}}(L) = y$,
and $\gamma_{\mathrm{arc}}(\tau(t)) = \gamma(t)$ for all $t \in [0, 1]$. -/
theorem exists_arclengthReparam {X : Type*} [MetricSpace X] {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsCurveJoining γ x y) (hrect : IsRectifiableOn γ 0 1) :
    ∃ (γ_arc : ℝ → X) (τ : ℝ → ℝ),
      Monotone τ ∧ τ 0 = 0 ∧ τ 1 = curveLength γ 0 1 ∧
      MapsTo τ (Icc 0 1) (Icc 0 (curveLength γ 0 1)) ∧
      IsArclengthParam γ_arc (curveLength γ 0 1) ∧
      γ_arc 0 = x ∧ γ_arc (curveLength γ 0 1) = y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ_arc (τ t) = γ t := by
  let L : ℝ := curveLength γ 0 1
  have hL : 0 ≤ L := curveLength_nonneg γ 0 1
  let s : ℝ → ℝ := fun t ↦ curveLength γ 0 t
  have hs0 : s 0 = 0 := curveLength_self γ 0
  have hs1 : s 1 = L := rfl
  have hs_monoOn : MonotoneOn s (Icc 0 1) := fun a ha b hb hab ↦ by
    have hadd := curveLength_add ha.1 hab (hrect.mono le_rfl hb.2)
    have hnonneg := curveLength_nonneg γ a b
    dsimp [s]
    linarith
  have hs_maps : MapsTo s (Icc 0 1) (Icc 0 L) := fun t ht ↦
    ⟨hs0 ▸ hs_monoOn (left_mem_Icc.mpr zero_le_one) ht ht.1,
     hs1 ▸ hs_monoOn ht (right_mem_Icc.mpr zero_le_one) ht.2⟩
  have hs_cont : ContinuousOn s (Icc 0 1) := continuousOn_curveLength_zero hγ.continuousOn hrect
  let S : ℝ → Set ℝ := fun u ↦ {t ∈ Icc (0 : ℝ) 1 | u ≤ s t}
  let φ : ℝ → ℝ := fun u ↦ sInf (S u)
  have hS_closed : ∀ u : ℝ, IsClosed (S u) := fun u ↦ by
    have heq : S u = Icc (0 : ℝ) 1 ∩ s ⁻¹' Ici u := by
      ext t
      simp [S]
    rw [heq]
    exact hs_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : ∀ u : ℝ, BddBelow (S u) := fun _ ↦ ⟨0, fun _ ht ↦ ht.1.1⟩
  have hS_ne : ∀ u ∈ Icc (0 : ℝ) L, (S u).Nonempty := fun u hu ↦
    ⟨1, right_mem_Icc.mpr zero_le_one, hs1 ▸ hu.2⟩
  have hφ_mem_S : ∀ u ∈ Icc (0 : ℝ) L, φ u ∈ S u := fun u hu ↦
    (hS_closed u).csInf_mem (hS_ne u hu) (hS_bdd u)
  have hφ_mem : ∀ u ∈ Icc (0 : ℝ) L, φ u ∈ Icc (0 : ℝ) 1 := fun u hu ↦ (hφ_mem_S u hu).1
  have hs_φ_eq : ∀ u ∈ Icc (0 : ℝ) L, s (φ u) = u := by
    intro u hu
    refine le_antisymm ?_ (hφ_mem_S u hu).2
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · have h0S : (0 : ℝ) ∈ S 0 := ⟨left_mem_Icc.mpr zero_le_one, by simp [hs0]⟩
      have hφ0 : φ 0 = 0 := le_antisymm (csInf_le (hS_bdd 0) h0S) (hφ_mem 0 hu).1
      rw [hφ0, hs0]
    · have hφ_pos : 0 < φ u := by
        refine lt_of_le_of_ne (hφ_mem u hu).1 fun h0 ↦ ?_
        have hle := (hφ_mem_S u hu).2
        rw [← h0, hs0] at hle
        linarith
      have hneBot : (𝓝[<] (φ u)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hφ_pos⟩
      have hle_nhds : 𝓝[<] (φ u) ≤ 𝓝[Icc 0 1] (φ u) :=
        nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hφ_pos) fun t ht ↦
          ⟨ht.1.le, ht.2.le.trans (hφ_mem u hu).2⟩)
      have htend : Tendsto s (𝓝[<] (φ u)) (𝓝 (s (φ u))) :=
        (hs_cont (φ u) (hφ_mem u hu)).tendsto.mono_left hle_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT hφ_pos] with t ht
      have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans (hφ_mem u hu).2⟩
      by_contra! hgt
      exact not_lt_of_ge (csInf_le (hS_bdd u) ⟨htIcc, hgt.le⟩) ht.2
  have hφ_mono : MonotoneOn φ (Icc 0 L) := fun u₁ hu₁ u₂ hu₂ hu₁₂ ↦
    csInf_le_csInf (hS_bdd u₁) (hS_ne u₂ hu₂) fun _ ht ↦ ⟨ht.1, hu₁₂.trans ht.2⟩
  let τ : ℝ → ℝ := fun t ↦ s (projIcc 0 1 zero_le_one t)
  have hτ_mono : Monotone τ := fun a b hab ↦
    hs_monoOn (projIcc 0 1 zero_le_one a).2 (projIcc 0 1 zero_le_one b).2
      (monotone_projIcc zero_le_one hab)
  have hτ_eq_s : ∀ t ∈ Icc (0 : ℝ) 1, τ t = s t := fun t ht ↦ by
    dsimp [τ]
    rw [projIcc_of_mem zero_le_one ht]
  have hτ0 : τ 0 = 0 := by rw [hτ_eq_s 0 (left_mem_Icc.mpr zero_le_one), hs0]
  have hτ1 : τ 1 = L := by rw [hτ_eq_s 1 (right_mem_Icc.mpr zero_le_one), hs1]
  have hτ_maps : MapsTo τ (Icc 0 1) (Icc 0 L) := fun t ht ↦ by
    rw [hτ_eq_s t ht]
    exact hs_maps ht
  let γ_arc : ℝ → X := γ ∘ φ
  have hreparam : ∀ t ∈ Icc (0 : ℝ) 1, γ_arc (τ t) = γ t := fun t ht ↦ by
    rw [hτ_eq_s t ht]
    have hst : s t ∈ Icc 0 L := hs_maps ht
    exact eq_of_curveLength_zero_eq hrect (hφ_mem (s t) hst) ht (hs_φ_eq (s t) hst)
  have hvar_arc : ∀ u₁ ∈ Icc (0 : ℝ) L, ∀ u₂ ∈ Icc (0 : ℝ) L, u₁ ≤ u₂ →
      eVariationOn γ_arc (Icc u₁ u₂) = ENNReal.ofReal (u₂ - u₁) := by
    intro u₁ hu₁ u₂ hu₂ hu₁₂
    have hsub : Icc u₁ u₂ ⊆ Icc 0 L := Icc_subset_Icc hu₁.1 hu₂.2
    have him_sub : φ '' Icc u₁ u₂ ⊆ Icc (φ u₁) (φ u₂) := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨hφ_mono hu₁ (hsub hu) hu.1, hφ_mono (hsub hu) hu₂ hu.2⟩
    have hφ12 : φ u₁ ≤ φ u₂ := hφ_mono hu₁ hu₂ hu₁₂
    have hadd_len := curveLength_add (hφ_mem u₁ hu₁).1 hφ12
      (hrect.mono le_rfl (hφ_mem u₂ hu₂).2)
    have hlen_eq : curveLength γ (φ u₁) (φ u₂) = u₂ - u₁ := by
      have h1 : curveLength γ 0 (φ u₁) = u₁ := hs_φ_eq u₁ hu₁
      have h2 : curveLength γ 0 (φ u₂) = u₂ := hs_φ_eq u₂ hu₂
      linarith
    have hvar_γ : eVariationOn γ (Icc (φ u₁) (φ u₂)) = ENNReal.ofReal (u₂ - u₁) := by
      rw [← hlen_eq]
      exact (hrect.mono (hφ_mem u₁ hu₁).1 (hφ_mem u₂ hu₂).2).ofReal_curveLength.symm
    refine le_antisymm ?_ ?_
    · rw [eVariationOn.comp_eq_of_monotoneOn γ φ ((hφ_mono.mono hsub))]
      exact (eVariationOn.mono γ him_sub).trans_eq hvar_γ
    · rw [← hvar_γ, eVariationOn.eVariationOn_eq_strictMonoOn]
      refine iSup_le fun ⟨n, v, hv_mono, hv_mem⟩ ↦ ?_
      let w : ℕ → ℝ := fun i ↦ s (v i)
      have hv_Icc : ∀ i ∈ Iic n, v i ∈ Icc (0 : ℝ) 1 := fun i hi ↦
        Icc_subset_Icc (hφ_mem u₁ hu₁).1 (hφ_mem u₂ hu₂).2 (hv_mem i hi)
      have hw_mono : MonotoneOn w (Iic n) := fun i hi j hj hij ↦
        hs_monoOn (hv_Icc i hi) (hv_Icc j hj) (hv_mono.monotoneOn hi hj hij)
      have hw_mem : ∀ i ≤ n, w i ∈ Icc u₁ u₂ := fun i hi ↦ by
        have hvi := hv_mem i hi
        refine ⟨?_, ?_⟩
        · rw [← hs_φ_eq u₁ hu₁]
          exact hs_monoOn (hφ_mem u₁ hu₁) (hv_Icc i hi) hvi.1
        · rw [← hs_φ_eq u₂ hu₂]
          exact hs_monoOn (hv_Icc i hi) (hφ_mem u₂ hu₂) hvi.2
      have hcongr : ∑ i ∈ Finset.range n, edist (γ (v (i + 1))) (γ (v i)) =
          ∑ i ∈ Finset.range n, edist (γ_arc (w (i + 1))) (γ_arc (w i)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : i + 1 ∈ Iic n := Finset.mem_range.mp hi
        have hi0 : i ∈ Iic n := Nat.le_of_lt hi1
        dsimp only [w]
        rw [← hτ_eq_s (v (i + 1)) (hv_Icc (i + 1) hi1), hreparam _ (hv_Icc (i + 1) hi1),
          ← hτ_eq_s (v i) (hv_Icc i hi0), hreparam _ (hv_Icc i hi0)]
      rw [hcongr]
      exact eVariationOn.sum_le_of_monotoneOn_Iic hw_mono hw_mem
  have harc_cont : ContinuousOn γ_arc (Icc 0 L) := by
    rw [Metric.continuousOn_iff]
    intro u hu ε hε
    refine ⟨ε, hε, fun v hv huv ↦ ?_⟩
    wlog huv_le : u ≤ v generalizing u v
    · rw [dist_comm]
      exact this v hv u hu (by rwa [Real.dist_eq, abs_sub_comm, ← Real.dist_eq])
        (le_of_not_ge huv_le)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv_le)] at huv
    have hed : ENNReal.ofReal (dist (γ_arc u) (γ_arc v)) ≤ ENNReal.ofReal (v - u) := by
      rw [← edist_dist, ← hvar_arc u hu v hv huv_le]
      exact eVariationOn.edist_le γ_arc (left_mem_Icc.mpr huv_le) (right_mem_Icc.mpr huv_le)
    have hdist_le : dist (γ_arc u) (γ_arc v) ≤ v - u :=
      (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr huv_le)).mp hed
    rw [dist_comm]
    linarith
  have harc0 : γ_arc 0 = x := by
    have h0 : τ 0 = 0 := hτ0
    rw [← h0, hreparam 0 (left_mem_Icc.mpr zero_le_one), hγ.source]
  have harcL : γ_arc L = y := by
    have h1 : τ 1 = L := hτ1
    rw [← h1, hreparam 1 (right_mem_Icc.mpr zero_le_one), hγ.target]
  exact ⟨γ_arc, τ, hτ_mono, hτ0, hτ1, hτ_maps, ⟨hL, harc_cont, hvar_arc⟩, harc0, harcL, hreparam⟩

end ArclengthReparam

end ArclengthParam

/-! ### Metric completion boundary and uniform metric spaces -/

section UniformMetricSpaces

/-- The canonical isometric embedding $\iota : X \hookrightarrow \overline{X}$ of a metric space
into its metric completion `UniformSpace.Completion X`. -/
def completionEmbed (X : Type*) [MetricSpace X] : X → UniformSpace.Completion X :=
  fun x ↦ (x : UniformSpace.Completion X)

/-- Definitional unfolding of `completionEmbed`. -/
lemma completionEmbed_def (X : Type*) [MetricSpace X] :
    completionEmbed X = fun x : X ↦ (x : UniformSpace.Completion X) := rfl

/-- The completion embedding `completionEmbed X` is an isometry. -/
theorem isometry_completionEmbed (X : Type*) [MetricSpace X] : Isometry (completionEmbed X) :=
  UniformSpace.Completion.coe_isometry

/-- The completion embedding preserves distances. -/
@[simp, grind =]
lemma completionEmbed_dist {X : Type*} [MetricSpace X] (x y : X) :
    dist (completionEmbed X x) (completionEmbed X y) = dist x y :=
  UniformSpace.Completion.dist_eq x y

/-- The completion embedding preserves extended distances. -/
@[simp, grind =]
lemma completionEmbed_edist {X : Type*} [MetricSpace X] (x y : X) :
    edist (completionEmbed X x) (completionEmbed X y) = edist x y :=
  UniformSpace.Completion.edist_eq x y

/-- The completion embedding is injective. -/
lemma completionEmbed_injective {X : Type*} [MetricSpace X] :
    Function.Injective (completionEmbed X) :=
  (isometry_completionEmbed X).injective

/-- The **metric boundary** $\partial X := \overline{X} \setminus \iota(X)$ of a metric space
$X$, realized as the complement of the image of $X$ in its metric completion
`UniformSpace.Completion X`. -/
def metricBoundary (X : Type*) [MetricSpace X] : Set (UniformSpace.Completion X) :=
  (Set.range (completionEmbed X))ᶜ

/-- Definitional unfolding of `metricBoundary`. -/
lemma metricBoundary_def (X : Type*) [MetricSpace X] :
    metricBoundary X = (Set.range (completionEmbed X))ᶜ := rfl

/-- The metric boundary $\partial X = \overline{X} \setminus \iota(X)$ is nonempty if and only if
$X$ is not complete. -/
theorem metricBoundary_nonempty_iff (X : Type*) [MetricSpace X] :
    (metricBoundary X).Nonempty ↔ ¬ CompleteSpace X := by
  have hiff : CompleteSpace X ↔ IsComplete (Set.range (completionEmbed X)) := by
    rw [completeSpace_iff_isComplete_univ, ← Set.image_univ (f := completionEmbed X),
      (isometry_completionEmbed X).isUniformInducing.isComplete_iff]
  rw [metricBoundary_def, nonempty_compl, ne_univ_iff_exists_notMem]
  constructor
  · rintro ⟨z, hz⟩ hcomp
    have hclosed : IsClosed (Set.range (completionEmbed X)) := (hiff.mp hcomp).isClosed
    have hclosure : closure (Set.range (completionEmbed X)) = Set.univ :=
      (UniformSpace.Completion.denseRange_coe (α := X)).closure_eq
    rw [hclosed.closure_eq] at hclosure
    exact hz (hclosure.symm ▸ mem_univ z)
  · intro hncomp
    by_contra! hmem
    have hsurj : Function.Surjective (completionEmbed X) := hmem
    have huniv : IsComplete (Set.range (completionEmbed X)) := by
      rw [Set.range_eq_univ.mpr hsurj]
      exact isComplete_univ
    exact hncomp (hiff.mpr huniv)

/-- The **boundary distance** $\delta_X(x) := \mathrm{dist}(\iota(x), \partial X)$ of a point
$x \in X$ to the metric boundary $\partial X = \overline{X} \setminus \iota(X)$ in the metric
completion $\overline{X}$. -/
noncomputable def boundaryDistCompletion {X : Type*} [MetricSpace X] (x : X) : ℝ :=
  Metric.boundaryDist (Set.range (completionEmbed X)) (completionEmbed X x)

/-- Definitional unfolding of `boundaryDistCompletion`. -/
lemma boundaryDistCompletion_def {X : Type*} [MetricSpace X] (x : X) :
    boundaryDistCompletion x =
      Metric.boundaryDist (Set.range (completionEmbed X)) (completionEmbed X x) := rfl

/-- The boundary distance $\delta_X(x)$ in the metric completion is always nonnegative. -/
lemma boundaryDistCompletion_nonneg {X : Type*} [MetricSpace X] (x : X) :
    0 ≤ boundaryDistCompletion x :=
  Metric.boundaryDist_nonneg _ _

/-- The boundary distance function $x \mapsto \delta_X(x)$ is $1$-Lipschitz. -/
lemma abs_boundaryDistCompletion_sub_le {X : Type*} [MetricSpace X] (x y : X) :
    |boundaryDistCompletion x - boundaryDistCompletion y| ≤ dist x y := by
  simpa only [boundaryDistCompletion_def, completionEmbed_dist] using
    Metric.abs_boundaryDist_sub_le (Set.range (completionEmbed X))
      (completionEmbed X x) (completionEmbed X y)

/-- A curve $\gamma : \mathbb{R} \to X$ is an **$A$-uniform curve** joining $x$ to $y$ in a
metric space $X$ if $1 \le A$, $\gamma$ continuously joins $x$ to $y$ on $[0, 1]$, $\gamma$ is
rectifiable on $[0, 1]$ with $l(\gamma) \le A\,\mathrm{dist}(x, y)$, and
$\min(l(\gamma|_{[0, t]}), l(\gamma|_{[t, 1]})) \le A\,\delta_X(\gamma(t))$ for all
$t \in [0, 1]$. -/
def IsUniformCurveInSpace {X : Type*} [MetricSpace X] (A : ℝ) (γ : ℝ → X) (x y : X) : Prop :=
  1 ≤ A ∧ TauCeti.IsCurveJoining γ x y ∧ IsRectifiableOn γ 0 1 ∧
    curveLength γ 0 1 ≤ A * dist x y ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      min (curveLength γ 0 t) (curveLength γ t 1) ≤ A * boundaryDistCompletion (γ t)

/-- Definitional unfolding of `IsUniformCurveInSpace`. -/
lemma isUniformCurveInSpace_def {X : Type*} [MetricSpace X] (A : ℝ) (γ : ℝ → X) (x y : X) :
    IsUniformCurveInSpace A γ x y = (1 ≤ A ∧ TauCeti.IsCurveJoining γ x y ∧
      IsRectifiableOn γ 0 1 ∧ curveLength γ 0 1 ≤ A * dist x y ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        min (curveLength γ 0 t) (curveLength γ t 1) ≤ A * boundaryDistCompletion (γ t)) := rfl

/-- Characterization of `IsUniformCurveInSpace`. -/
@[simp, grind =]
lemma isUniformCurveInSpace_iff {X : Type*} [MetricSpace X] {A : ℝ} {γ : ℝ → X} {x y : X} :
    IsUniformCurveInSpace A γ x y ↔ 1 ≤ A ∧ TauCeti.IsCurveJoining γ x y ∧
      IsRectifiableOn γ 0 1 ∧ curveLength γ 0 1 ≤ A * dist x y ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        min (curveLength γ 0 t) (curveLength γ t 1) ≤ A * boundaryDistCompletion (γ t) := Iff.rfl

/-- Monotonicity of `IsUniformCurveInSpace` in the uniformity constant $A$. -/
theorem IsUniformCurveInSpace.mono {X : Type*} [MetricSpace X] {A₁ A₂ : ℝ} {γ : ℝ → X} {x y : X}
    (hA : A₁ ≤ A₂) (h : IsUniformCurveInSpace A₁ γ x y) : IsUniformCurveInSpace A₂ γ x y :=
  ⟨h.1.trans hA, h.2.1, h.2.2.1,
    h.2.2.2.1.trans (mul_le_mul_of_nonneg_right hA dist_nonneg),
    fun t ht ↦ (h.2.2.2.2 t ht).trans
      (mul_le_mul_of_nonneg_right hA (boundaryDistCompletion_nonneg (γ t)))⟩

/-- A metric space $(X, d_X)$ is an **$A$-uniform metric space** (Definition 2.1 of Allu--Jose)
if $X$ is locally compact, non-complete, $1 \le A$, and every pair of points $x, y \in X$ can be
joined by an $A$-uniform curve in $X$. -/
def IsUniformMetricSpace (X : Type*) [MetricSpace X] (A : ℝ) : Prop :=
  LocallyCompactSpace X ∧ ¬ CompleteSpace X ∧ 1 ≤ A ∧
    ∀ x y : X, ∃ γ : ℝ → X, IsUniformCurveInSpace A γ x y

/-- Definitional unfolding of `IsUniformMetricSpace`. -/
lemma isUniformMetricSpace_def (X : Type*) [MetricSpace X] (A : ℝ) :
    IsUniformMetricSpace X A = (LocallyCompactSpace X ∧ ¬ CompleteSpace X ∧ 1 ≤ A ∧
      ∀ x y : X, ∃ γ : ℝ → X, IsUniformCurveInSpace A γ x y) := rfl

/-- Characterization of `IsUniformMetricSpace`. -/
@[simp, grind =]
lemma isUniformMetricSpace_iff {X : Type*} [MetricSpace X] {A : ℝ} :
    IsUniformMetricSpace X A ↔ LocallyCompactSpace X ∧ ¬ CompleteSpace X ∧ 1 ≤ A ∧
      ∀ x y : X, ∃ γ : ℝ → X, IsUniformCurveInSpace A γ x y := Iff.rfl

/-- Monotonicity of `IsUniformMetricSpace` in the uniformity constant $A$. -/
theorem IsUniformMetricSpace.mono {X : Type*} [MetricSpace X] {A₁ A₂ : ℝ} (hA : A₁ ≤ A₂)
    (h : IsUniformMetricSpace X A₁) : IsUniformMetricSpace X A₂ :=
  ⟨h.1, h.2.1, h.2.2.1.trans hA, fun x y ↦
    let ⟨γ, hγ⟩ := h.2.2.2 x y; ⟨γ, hγ.mono hA⟩⟩

private lemma eVariationOn_completionEmbed_comp {X : Type*} [MetricSpace X]
    (γ : ℝ → X) (s : Set ℝ) :
    eVariationOn (completionEmbed X ∘ γ) s = eVariationOn γ s := by
  dsimp only [eVariationOn]
  congr 1 with p : 1
  congr 1 with i : 1
  exact completionEmbed_edist _ _

/-- A curve $\gamma : \mathbb{R} \to X$ is an $A$-uniform curve in $X$ from $x$ to $y$ if and
only if its pushforward $\iota \circ \gamma$ into the metric completion $\overline{X}$ is an
$A$-uniform curve in the range $\iota(X) \subseteq \overline{X}$ from $\iota(x)$ to
$\iota(y)$. -/
theorem isUniformCurveInSpace_iff_isUniformCurve {X : Type*} [MetricSpace X] {A : ℝ}
    {γ : ℝ → X} {x y : X} :
    IsUniformCurveInSpace A γ x y ↔
      Metric.IsUniformCurve (Set.range (completionEmbed X)) A
        (completionEmbed X ∘ γ) (completionEmbed X x) (completionEmbed X y) := by
  rw [isUniformCurveInSpace_iff, Metric.isUniformCurve_iff]
  simp only [eVariationOn_completionEmbed_comp, completionEmbed_dist]
  constructor
  · rintro ⟨hA, hγ, hrect, hlen, hcone⟩
    have hA_nonneg : 0 ≤ A := zero_le_one.trans hA
    refine ⟨hA,
      ⟨(isometry_completionEmbed X).continuous.comp_continuousOn hγ.continuousOn,
        congrArg _ hγ.source, congrArg _ hγ.target⟩,
      fun t _ ↦ ⟨γ t, rfl⟩, ?_, fun t ht ↦ ?_⟩
    · rw [← hrect.ofReal_curveLength]
      exact ENNReal.ofReal_le_ofReal hlen
    · have hrect0t : IsRectifiableOn γ 0 t := hrect.mono le_rfl ht.2
      have hrectt1 : IsRectifiableOn γ t 1 := hrect.mono ht.1 le_rfl
      rw [← hrect0t.ofReal_curveLength, ← hrectt1.ofReal_curveLength, ← ENNReal.ofReal_min]
      exact ENNReal.ofReal_le_ofReal (hcone t ht)
  · rintro ⟨hA, hγ, -, hvar, hcone⟩
    have hA_nonneg : 0 ≤ A := zero_le_one.trans hA
    have hrect : IsRectifiableOn γ 0 1 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvar
    refine ⟨hA,
      ⟨(isometry_completionEmbed X).isUniformInducing.isInducing.continuousOn_iff.mpr
          hγ.continuousOn,
        completionEmbed_injective hγ.source, completionEmbed_injective hγ.target⟩,
      hrect,
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg hA_nonneg dist_nonneg) hvar,
      fun t ht ↦ ?_⟩
    have hcone_t := hcone t ht
    rw [min_le_iff] at hcone_t ⊢
    rcases hcone_t with h0t | ht1
    · left
      exact ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg hA_nonneg (boundaryDistCompletion_nonneg (γ t))) h0t
    · right
      exact ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg hA_nonneg (boundaryDistCompletion_nonneg (γ t))) ht1

/-- Any $A$-uniform metric space $(X, d_X)$ embeds isometrically onto an $A$-uniform domain
$\iota(X) \subseteq \overline{X}$ in its metric completion. -/
theorem IsUniformMetricSpace.isUniformDomain {X : Type*} [MetricSpace X] {A : ℝ}
    (hX : IsUniformMetricSpace X A) :
    Metric.IsUniformDomain (Set.range (completionEmbed X)) A := by
  refine Metric.isUniformDomain_iff.mpr ⟨hX.2.2.1, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  obtain ⟨γ, hγ⟩ := hX.2.2.2 x y
  exact ⟨completionEmbed X ∘ γ, isUniformCurveInSpace_iff_isUniformCurve.mp hγ⟩

end UniformMetricSpaces

end Papers.arxiv_2510_11114
