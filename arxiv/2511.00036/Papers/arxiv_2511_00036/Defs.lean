module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatella Bongiornoa, Alireza Khalili
   Golmankhanehb, "Exact Solutions for Classes of Nonlinear Differential Equations on Fractal
   Supports", arXiv:2511.00036 (v1), https://arxiv.org/abs/2511.00036. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Foundations of $F^\alpha$-Calculus on Fractal Supports

Core definitions and elementary properties of $F^\alpha$-calculus on compact $\alpha$-perfect
fractal subsets $F \subset \mathbb{R}$, reusing `MeasureTheory.Measure.hausdorffMeasure` and
`FractalCurveCalculus` (`HasFLimitAt`, `IsFContinuousAt`, `IsFContinuousOn`, `HasFDerivCurveAt`,
`fDerivCurve`).

## Main declarations

- `Papers.arxiv_2511_00036.IsAlphaPerfectOn`: compact $\alpha$-perfect fractal support
  $F \subset \mathbb{R}$ on $[a, b]$ with $\alpha \in (0, 1]$, $F \cap [a, b] \neq \emptyset$,
  finite total $\mathcal{H}^\alpha$-measure, and positive $\mathcal{H}^\alpha$-measure on every
  fractal neighborhood.
- `Papers.arxiv_2511_00036.staircase`: the staircase function $S_F^\alpha(t)$ anchored at
  $p \in [a, b]$, together with monotonicity, continuity, and non-degeneracy lemmas.
- `Papers.arxiv_2511_00036.fractalNeighborhood`, `Papers.arxiv_2511_00036.IsFContinuousAtOn`,
  `Papers.arxiv_2511_00036.IsFContinuousOnIcc`: fractal neighborhoods $V_F(t, r)$ and
  $F$-continuity $\mathcal{C}(F \cap [a, b])$.
- `Papers.arxiv_2511_00036.HasFractalDerivAt`, `Papers.arxiv_2511_00036.fractalDeriv`,
  `Papers.arxiv_2511_00036.IsFractalDerivableOn`: the $F^\alpha$-derivative $D_F^\alpha f(t)$
  and derivability on $[a, b]$.
- `Papers.arxiv_2511_00036.charFun`, `Papers.arxiv_2511_00036.IsFractalC1On`,
  `Papers.arxiv_2511_00036.fractalDeriv2`, `Papers.arxiv_2511_00036.IsFractalPrimitive`,
  `Papers.arxiv_2511_00036.setOfChange`, `Papers.arxiv_2511_00036.indefiniteFractalIntegral`:
  the characteristic function $\chi_F$, space $C^1(F \cap [a, b])$, second-order derivative
  $D_F^{2\alpha}$, fractal-primitives, set of change $\mathrm{Sch}(f)$, and indefinite
  $F^\alpha$-integral.

## Source correspondence

Corresponds to Section 2 of `arXiv:2511.00036v1`:
- Definition 1: `MeasureTheory.Measure.hausdorffMeasure`, `dimH`,
  `Papers.arxiv_2511_00036.IsAlphaPerfectOn.dimH_inter`.
- Definition 2: `Papers.arxiv_2511_00036.staircase`.
- Definition 3: `Papers.arxiv_2511_00036.fractalNeighborhood`.
- Definition 4 & Remark 2.1: `Papers.arxiv_2511_00036.IsFContinuousAtOn`,
  `Papers.arxiv_2511_00036.IsFContinuousOnIcc`,
  `Papers.arxiv_2511_00036.continuousOn_imp_isFContinuousOnIcc`.
- Definition 5: `Papers.arxiv_2511_00036.HasFractalDerivAt`,
  `Papers.arxiv_2511_00036.fractalDeriv`, `Papers.arxiv_2511_00036.IsFractalDerivableOn`.
- Definition 6 & Remark 2.2: `Papers.arxiv_2511_00036.charFun`,
  `Papers.arxiv_2511_00036.isFContinuousOnIcc_charFun`,
  `Papers.arxiv_2511_00036.fractalDeriv_staircase_eq_charFun`.
- Definition 7 & Remark 2.3: `Papers.arxiv_2511_00036.IsFractalC1On`,
  `Papers.arxiv_2511_00036.fractalDeriv2`, `Papers.arxiv_2511_00036.fractalDeriv2_staircase`.
- Definition 8, Definition 9, Definition 10: `Papers.arxiv_2511_00036.IsFractalPrimitive`,
  `Papers.arxiv_2511_00036.setOfChange`, `Papers.arxiv_2511_00036.indefiniteFractalIntegral`.

## Formalization notes

See `Papers/arxiv_2511_00036/README.md` (`## Formalization Notes`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2511_00036

namespace FractalCurveCalculus

def HasFLimitAt (s : Set ℝ) (f : ℝ → ℝ) (t l : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y ∈ s, ‖y - t‖ < δ → ‖f y - l‖ < ε

theorem hasFLimitAt_iff {s : Set ℝ} {f : ℝ → ℝ} {t l : ℝ} :
    HasFLimitAt s f t l ↔ ∀ ε > 0, ∃ δ > 0, ∀ y ∈ s, ‖y - t‖ < δ → ‖f y - l‖ < ε :=
  Iff.rfl

def IsFContinuousAt (s : Set ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  HasFLimitAt s f t (f t)

theorem isFContinuousAt_iff {s : Set ℝ} {f : ℝ → ℝ} {t : ℝ} :
    IsFContinuousAt s f t ↔ HasFLimitAt s f t (f t) :=
  Iff.rfl

def IsFContinuousOn (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t ∈ s, IsFContinuousAt s f t

theorem isFContinuousOn_iff {s : Set ℝ} {f : ℝ → ℝ} :
    IsFContinuousOn s f ↔ ∀ t ∈ s, IsFContinuousAt s f t :=
  Iff.rfl

theorem isFContinuousOn_iff_continuousOn {s : Set ℝ} {f : ℝ → ℝ} :
    IsFContinuousOn s f ↔ ContinuousOn f s := by
  simp only [isFContinuousOn_iff, isFContinuousAt_iff, hasFLimitAt_iff,
    ContinuousOn, ContinuousWithinAt]
  exact forall₂_congr fun t _ ↦ by
    rw [Metric.tendsto_nhdsWithin_nhds]
    simp only [dist_eq_norm]

def HasFDerivCurveAt (s : Set ℝ) (S f : ℝ → ℝ) (t d : ℝ) : Prop :=
  Tendsto (fun y ↦ (S y - S t)⁻¹ • (f y - f t)) (𝓝[{y ∈ s | S y ≠ S t}] t) (𝓝 d)

theorem hasFDerivCurveAt_iff_tendsto {s : Set ℝ} {S f : ℝ → ℝ} {t d : ℝ} :
    HasFDerivCurveAt s S f t d ↔
      Tendsto (fun y ↦ (S y - S t)⁻¹ • (f y - f t))
        (𝓝[{y ∈ s | S y ≠ S t}] t) (𝓝 d) :=
  Iff.rfl

theorem hasFDerivCurveAt_iff {s : Set ℝ} {S f : ℝ → ℝ} {t d : ℝ} :
    HasFDerivCurveAt s S f t d ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y ∈ s, S y ≠ S t → ‖y - t‖ < δ →
        ‖(S y - S t)⁻¹ • (f y - f t) - d‖ < ε := by
  rw [hasFDerivCurveAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]
  simp only [mem_sep_iff, and_imp, Real.dist_eq, Real.norm_eq_abs]

noncomputable def fDerivCurve (s : Set ℝ) (S f : ℝ → ℝ) (t : ℝ) : ℝ :=
  limUnder (𝓝[{y ∈ s | S y ≠ S t}] t) (fun y ↦ (S y - S t)⁻¹ • (f y - f t))

theorem HasFDerivCurveAt.fDerivCurve_eq {s : Set ℝ} {S f : ℝ → ℝ} {t d : ℝ}
    [(𝓝[{y ∈ s | S y ≠ S t}] t).NeBot] (h : HasFDerivCurveAt s S f t d) :
    fDerivCurve s S f t = d :=
  Tendsto.limUnder_eq h

theorem hasFDerivCurveAt_const (s : Set ℝ) (S : ℝ → ℝ) (c t : ℝ) :
    HasFDerivCurveAt s S (fun _ ↦ c) t 0 := by
  simpa [HasFDerivCurveAt] using tendsto_const_nhds

theorem hasFDerivCurveAt_staircase (s : Set ℝ) (S : ℝ → ℝ) (t : ℝ) :
    HasFDerivCurveAt s S S t 1 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [smul_eq_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hy.2)]

theorem HasFDerivCurveAt.add {s : Set ℝ} {S f g : ℝ → ℝ} {t df dg : ℝ}
    (hf : HasFDerivCurveAt s S f t df) (hg : HasFDerivCurveAt s S g t dg) :
    HasFDerivCurveAt s S (fun y ↦ f y + g y) t (df + dg) := by
  have heq : (fun y ↦ (S y - S t)⁻¹ • ((f y + g y) - (f t + g t))) =
      (fun y ↦ (S y - S t)⁻¹ • (f y - f t) + (S y - S t)⁻¹ • (g y - g t)) := by
    ext y
    simp only [smul_eq_mul]
    ring
  rw [HasFDerivCurveAt, heq]
  exact Filter.Tendsto.add hf hg

theorem HasFDerivCurveAt.sub {s : Set ℝ} {S f g : ℝ → ℝ} {t df dg : ℝ}
    (hf : HasFDerivCurveAt s S f t df) (hg : HasFDerivCurveAt s S g t dg) :
    HasFDerivCurveAt s S (fun y ↦ f y - g y) t (df - dg) := by
  have heq : (fun y ↦ (S y - S t)⁻¹ • ((f y - g y) - (f t - g t))) =
      (fun y ↦ (S y - S t)⁻¹ • (f y - f t) - (S y - S t)⁻¹ • (g y - g t)) := by
    ext y
    simp only [smul_eq_mul]
    ring
  rw [HasFDerivCurveAt, heq]
  exact Filter.Tendsto.sub hf hg

theorem HasFDerivCurveAt.neg {s : Set ℝ} {S f : ℝ → ℝ} {t df : ℝ}
    (hf : HasFDerivCurveAt s S f t df) :
    HasFDerivCurveAt s S (fun y ↦ -f y) t (-df) := by
  have heq : (fun y ↦ (S y - S t)⁻¹ • (-f y - -f t)) =
      (fun y ↦ -((S y - S t)⁻¹ • (f y - f t))) := by
    ext y
    simp only [smul_eq_mul]
    ring
  rw [HasFDerivCurveAt, heq]
  exact Filter.Tendsto.neg hf

theorem HasFDerivCurveAt.const_smul {s : Set ℝ} {S f : ℝ → ℝ} {t df : ℝ}
    (hf : HasFDerivCurveAt s S f t df) (c : ℝ) :
    HasFDerivCurveAt s S (fun y ↦ c • f y) t (c • df) := by
  have heq : (fun y ↦ (S y - S t)⁻¹ • (c • f y - c • f t)) =
      (fun y ↦ c • ((S y - S t)⁻¹ • (f y - f t))) := by
    ext y
    simp only [smul_eq_mul]
    ring
  rw [HasFDerivCurveAt, heq]
  exact tendsto_const_nhds.smul hf

theorem HasFDerivCurveAt.congr {s : Set ℝ} {S f₁ f₂ : ℝ → ℝ} {t d : ℝ}
    (hf : HasFDerivCurveAt s S f₁ t d) (h₁ : ∀ y ∈ s, f₁ y = f₂ y) (h₂ : f₁ t = f₂ t) :
    HasFDerivCurveAt s S f₂ t d := by
  refine hf.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [h₁ y hy.1, h₂]

theorem hasFDerivCurveAt_comp_staircase {s : Set ℝ} {S g : ℝ → ℝ} {t dg : ℝ}
    (hg : HasDerivAt g dg (S t)) (hS : ContinuousWithinAt S s t) :
    HasFDerivCurveAt s S (g ∘ S) t dg := by
  have hslope : Tendsto (fun z ↦ (z - S t)⁻¹ • (g z - g (S t))) (𝓝[≠] (S t)) (𝓝 dg) :=
    (hasDerivAt_iff_tendsto_slope.mp hg).congr
      (fun z ↦ by rw [slope_def_field, div_eq_inv_mul, smul_eq_mul])
  have hS_tend : Tendsto S (𝓝[{y ∈ s | S y ≠ S t}] t) (𝓝[≠] (S t)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hS.mono_left (nhdsWithin_mono t fun _ hy ↦ hy.1),
        eventually_nhdsWithin_of_forall fun _ hy ↦ hy.2⟩
  exact hslope.comp hS_tend

end FractalCurveCalculus

/-! ### Fractal support and staircase function -/

/-- A compact $\alpha$-perfect fractal support $F \subset \mathbb{R}$ on $[a, b]$ with fractal
dimension $\alpha \in (0, 1]$, $F \cap [a, b] \neq \emptyset$, finite total
$\mathcal{H}^\alpha$-measure on $F \cap [a, b]$, and strictly positive $\mathcal{H}^\alpha$-measure
on every fractal neighborhood $(t - r, t + r) \cap (F \cap [a, b])$. -/
structure IsAlphaPerfectOn (F : Set ℝ) (α a b : ℝ) : Prop where
  /-- Positivity of the fractal dimension $\alpha$. -/
  alpha_pos : 0 < α
  /-- Upper bound $\alpha \le 1$ on the real line. -/
  alpha_le_one : α ≤ 1
  /-- Compactness of $F \cap [a, b]$. -/
  isCompact_inter : IsCompact (F ∩ Icc a b)
  /-- Nonemptiness of $F \cap [a, b]$. -/
  nonempty_inter : (F ∩ Icc a b).Nonempty
  /-- Finiteness of the $\alpha$-dimensional Hausdorff measure of $F \cap [a, b]$. -/
  measure_ne_top : μH[α] (F ∩ Icc a b) ≠ ⊤
  /-- Strictly positive $\mathcal{H}^\alpha$-measure on every fractal neighborhood. -/
  measure_nhd_pos : ∀ t ∈ F ∩ Icc a b, ∀ r > 0,
    0 < μH[α] (Ioo (t - r) (t + r) ∩ (F ∩ Icc a b))

theorem IsAlphaPerfectOn.le_endpoints {F : Set ℝ} {α a b : ℝ} (hF : IsAlphaPerfectOn F α a b) :
    a ≤ b := by
  obtain ⟨t, _, ht⟩ := hF.nonempty_inter
  exact ht.1.trans ht.2

theorem IsAlphaPerfectOn.gamma_pos {F : Set ℝ} {α a b : ℝ} (hF : IsAlphaPerfectOn F α a b) :
    0 < Real.Gamma (α + 1) :=
  Real.Gamma_pos_of_pos (by linarith [hF.alpha_pos])

theorem IsAlphaPerfectOn.measure_inter_subset_ne_top {F : Set ℝ} {α a b : ℝ}
    (hF : IsAlphaPerfectOn F α a b) {s : Set ℝ} (hs : s ⊆ Icc a b) :
    μH[α] (F ∩ s) ≠ ⊤ :=
  ne_top_of_le_ne_top hF.measure_ne_top (measure_mono (inter_subset_inter_right F hs))

/-- Definition 1: on an $\alpha$-perfect support $F \cap [a, b]$, the Hausdorff
dimension `dimH (F ∩ Icc a b)` equals $\alpha$. -/
theorem IsAlphaPerfectOn.dimH_inter {F : Set ℝ} {α a b : ℝ}
    (hF : IsAlphaPerfectOn F α a b) :
    dimH (F ∩ Icc a b) = ENNReal.ofReal α := by
  obtain ⟨t, ht⟩ := hF.nonempty_inter
  have hpos : 0 < μH[(⟨α, hF.alpha_pos.le⟩ : NNReal)] (F ∩ Icc a b) :=
    lt_of_lt_of_le (hF.measure_nhd_pos t ht 1 zero_lt_one)
      (measure_mono inter_subset_right)
  exact (dimH_of_hausdorffMeasure_ne_zero_ne_top (d := ⟨α, hF.alpha_pos.le⟩)
    hpos.ne' hF.measure_ne_top).trans (ENNReal.ofReal_eq_coe_nnreal hF.alpha_pos.le).symm

/-- Definition 2: the staircase function $S_F^\alpha(t)$ of order $\alpha$ associated with the
fractal set $F \subset \mathbb{R}$ and anchored at $p \in [a, b]$. -/
noncomputable def staircase (F : Set ℝ) (α p t : ℝ) : ℝ :=
  if p ≤ t then
    Real.Gamma (α + 1) * (μH[α] (F ∩ Icc p t)).toReal
  else
    -(Real.Gamma (α + 1) * (μH[α] (F ∩ Icc t p)).toReal)

/-- Explicit unfolding of `staircase`. -/
theorem staircase_def (F : Set ℝ) (α p t : ℝ) :
    staircase F α p t =
      if p ≤ t then
        Real.Gamma (α + 1) * (μH[α] (F ∩ Icc p t)).toReal
      else
        -(Real.Gamma (α + 1) * (μH[α] (F ∩ Icc t p)).toReal) := by rfl

/-- Evaluation of `staircase` for `p ≤ t`. -/
theorem staircase_of_le (F : Set ℝ) (α : ℝ) {p t : ℝ} (h : p ≤ t) :
    staircase F α p t = Real.Gamma (α + 1) * (μH[α] (F ∩ Icc p t)).toReal := by
  simp [staircase_def, h]

/-- Evaluation of `staircase` for `t < p`. -/
theorem staircase_of_lt (F : Set ℝ) (α : ℝ) {p t : ℝ} (h : t < p) :
    staircase F α p t = -(Real.Gamma (α + 1) * (μH[α] (F ∩ Icc t p)).toReal) := by
  simp [staircase_def, not_le.mpr h]

/-- At the anchor point `p`, `staircase F α p p = 0` for `0 < α`. -/
@[simp]
theorem staircase_base (F : Set ℝ) {α : ℝ} (hα : 0 < α) (p : ℝ) :
    staircase F α p p = 0 := by
  have : NullSingletonClass (μH[α] : Measure ℝ) := Measure.nullSingletonClass_hausdorff ℝ hα
  rw [staircase_of_le F α le_rfl, Icc_self]
  have hsub : F ∩ {p} ⊆ {p} := inter_subset_right
  have hzero : μH[α] (F ∩ {p}) = 0 := measure_mono_null hsub (measure_singleton p)
  simp [hzero]

private lemma IsAlphaPerfectOn.measurableSet_inter_Icc {F : Set ℝ} {α a b x y : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hsub : Icc x y ⊆ Icc a b) :
    MeasurableSet (F ∩ Icc x y) := by
  have heq : F ∩ Icc x y = (F ∩ Icc a b) ∩ Icc x y := by
    ext z
    simp only [mem_inter_iff]
    exact ⟨fun ⟨hf, hxy⟩ ↦ ⟨⟨hf, hsub hxy⟩, hxy⟩, fun ⟨⟨hf, _⟩, hxy⟩ ↦ ⟨hf, hxy⟩⟩
  rw [heq]
  exact (hF.isCompact_inter.inter_right isClosed_Icc).measurableSet

private lemma measure_inter_Icc_split {F : Set ℝ} {α a b x y : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    μH[α] (F ∩ Icc a y) = μH[α] (F ∩ Icc a x) + μH[α] (F ∩ Icc x y) := by
  have : NullSingletonClass (μH[α] : Measure ℝ) :=
    Measure.nullSingletonClass_hausdorff ℝ hF.alpha_pos
  have hdisj : Disjoint (F ∩ Icc a x) (F ∩ Ioc x y) := by
    rw [disjoint_left]
    intro z hz1 hz2
    exact not_lt_of_ge hz1.2.2 hz2.2.1
  have hunion : F ∩ Icc a y = (F ∩ Icc a x) ∪ (F ∩ Ioc x y) := by
    rw [← inter_union_distrib_left, Icc_union_Ioc_eq_Icc hx.1 hxy]
  have hmeas : MeasurableSet (F ∩ Ioc x y) := by
    have hmeas_icc : MeasurableSet (F ∩ Icc x y) :=
      hF.measurableSet_inter_Icc (Icc_subset_Icc hx.1 hy.2)
    have heq : F ∩ Ioc x y = (F ∩ Icc x y) \ {x} := by
      ext z
      simp only [mem_inter_iff, mem_Ioc, Set.mem_sdiff]
      constructor
      · rintro ⟨hzF, hxz, hzy⟩; exact ⟨⟨hzF, hxz.le, hzy⟩, hxz.ne'⟩
      · rintro ⟨⟨hzF, hxz, hzy⟩, hne⟩; exact ⟨hzF, lt_of_le_of_ne hxz (Ne.symm hne), hzy⟩
    rw [heq]
    exact hmeas_icc.diff (measurableSet_singleton x)
  have hioc : μH[α] (F ∩ Ioc x y) = μH[α] (F ∩ Icc x y) := by
    have hsub1 : F ∩ Ioc x y ⊆ F ∩ Icc x y := inter_subset_inter_right F Ioc_subset_Icc_self
    have hsub2 : F ∩ Icc x y ⊆ (F ∩ Ioc x y) ∪ {x} := by
      intro z ⟨hzF, hxz, hzy⟩
      rcases eq_or_lt_of_le hxz with rfl | hlt
      · exact Or.inr (mem_singleton _)
      · exact Or.inl ⟨hzF, hlt, hzy⟩
    refine le_antisymm (measure_mono hsub1) ?_
    calc
      μH[α] (F ∩ Icc x y) ≤ μH[α] ((F ∩ Ioc x y) ∪ {x}) := measure_mono hsub2
      _ ≤ μH[α] (F ∩ Ioc x y) + μH[α] {x} := measure_union_le _ _
      _ = μH[α] (F ∩ Ioc x y) := by simp
  rw [hunion, measure_union hdisj hmeas, hioc]

private lemma measure_inter_Icc_add {F : Set ℝ} {α a b x y z : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hx : x ∈ Icc a b) (hz : z ∈ Icc a b)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    μH[α] (F ∩ Icc x z) = μH[α] (F ∩ Icc x y) + μH[α] (F ∩ Icc y z) := by
  have hy : y ∈ Icc a b := ⟨hx.1.trans hxy, hyz.trans hz.2⟩
  have h1 := measure_inter_Icc_split hF hx hz (hxy.trans hyz)
  have h2 := measure_inter_Icc_split hF hx hy hxy
  have h3 := measure_inter_Icc_split hF hy hz hyz
  have hfin : μH[α] (F ∩ Icc a x) ≠ ⊤ :=
    hF.measure_inter_subset_ne_top (Icc_subset_Icc_right hx.2)
  rw [h1, h2, add_assoc] at h3
  exact (ENNReal.add_right_inj hfin).mp h3

/-- Increment formula
`S_F^\alpha(y) - S_F^\alpha(x) = \Gamma(\alpha + 1) \mathcal{H}^\alpha(F \cap [x, y])`
for `a \le x \le y \le b` and anchor `p \in [a, b]`. -/
theorem staircase_sub_of_le {F : Set ℝ} {α a b p x y : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxy : x ≤ y) :
    staircase F α p y - staircase F α p x =
      Real.Gamma (α + 1) * (μH[α] (F ∩ Icc x y)).toReal := by
  have hfin : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → μH[α] (F ∩ Icc u v) ≠ ⊤ := by
    intro u v hu hv
    exact hF.measure_inter_subset_ne_top (Icc_subset_Icc hu.1 hv.2)
  by_cases hpx : p ≤ x
  · have hpy : p ≤ y := hpx.trans hxy
    rw [staircase_of_le F α hpy, staircase_of_le F α hpx]
    have hadd := measure_inter_Icc_add hF hp hy hpx hxy
    have htoReal : (μH[α] (F ∩ Icc p y)).toReal =
        (μH[α] (F ∩ Icc p x)).toReal + (μH[α] (F ∩ Icc x y)).toReal := by
      rw [hadd, ENNReal.toReal_add (hfin hp hx) (hfin hx hy)]
    rw [htoReal]
    ring
  · push Not at hpx
    by_cases hpy : p ≤ y
    · rw [staircase_of_le F α hpy, staircase_of_lt F α hpx]
      have hadd := measure_inter_Icc_add hF hx hy hpx.le hpy
      have htoReal : (μH[α] (F ∩ Icc x y)).toReal =
          (μH[α] (F ∩ Icc x p)).toReal + (μH[α] (F ∩ Icc p y)).toReal := by
        rw [hadd, ENNReal.toReal_add (hfin hx hp) (hfin hp hy)]
      rw [htoReal]
      ring
    · push Not at hpy
      rw [staircase_of_lt F α hpy, staircase_of_lt F α hpx]
      have hadd := measure_inter_Icc_add hF hx hp hxy hpy.le
      have htoReal : (μH[α] (F ∩ Icc x p)).toReal =
          (μH[α] (F ∩ Icc x y)).toReal + (μH[α] (F ∩ Icc y p)).toReal := by
        rw [hadd, ENNReal.toReal_add (hfin hx hy) (hfin hy hp)]
      rw [htoReal]
      ring

/-- Monotonicity of `staircase F α p` on `[a, b]`. -/
theorem monotoneOn_staircase {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) :
    MonotoneOn (staircase F α p) (Icc a b) := by
  intro x hx y hy hxy
  have hsub := staircase_sub_of_le hF hp hx hy hxy
  have hnonneg : 0 ≤ Real.Gamma (α + 1) * (μH[α] (F ∩ Icc x y)).toReal :=
    mul_nonneg hF.gamma_pos.le ENNReal.toReal_nonneg
  linarith

/-- Continuity of `staircase F α p` on `[a, b]`. -/
theorem continuousOn_staircase {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) :
    ContinuousOn (staircase F α p) (Icc a b) := by
  have : NullSingletonClass (μH[α] : Measure ℝ) :=
    Measure.nullSingletonClass_hausdorff ℝ hF.alpha_pos
  have hfin : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → μH[α] (F ∩ Icc u v) ≠ ⊤ := by
    intro u v hu hv
    exact hF.measure_inter_subset_ne_top (Icc_subset_Icc hu.1 hv.2)
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hΓ := hF.gamma_pos
  have hright : ∃ δ₁ > 0, ∀ y ∈ Icc a b, t ≤ y → y - t < δ₁ →
      staircase F α p y - staircase F α p t < ε := by
    let E : ℕ → Set ℝ := fun n ↦ F ∩ Icc t (min b (t + 1 / ((n : ℝ) + 1)))
    have hE_meas : ∀ n, NullMeasurableSet (E n) μH[α] := fun n ↦
      (hF.measurableSet_inter_Icc (Icc_subset_Icc ht.1 (min_le_left _ _))).nullMeasurableSet
    have hE_anti : Antitone E := fun m n hmn ↦ by
      refine inter_subset_inter_right F (Icc_subset_Icc_right ?_)
      gcongr
    have hE_fin : μH[α] (E 0) ≠ ⊤ := by
      refine ne_top_of_le_ne_top hF.measure_ne_top (measure_mono ?_)
      refine inter_subset_inter_right F (Icc_subset_Icc ht.1 (min_le_left _ _))
    have hE_inter : (⋂ n, E n) ⊆ {t} := by
      intro z hz
      rw [mem_singleton_iff]
      have hz0 := (mem_iInter.mp hz 0).2.1
      refine le_antisymm ?_ hz0
      by_contra! htz
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (z - t))
      have hzn := (mem_iInter.mp hz n).2.2.trans (min_le_right _ _)
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : 1 / ((n : ℝ) + 1) < z - t := by
        rw [div_lt_iff₀ hpos]
        have h2 : 1 < (n : ℝ) * (z - t) := (div_lt_iff₀ (sub_pos.mpr htz)).mp hn
        nlinarith [sub_pos.mpr htz]
      linarith
    have hE_null : μH[α] (⋂ n, E n) = 0 := measure_mono_null hE_inter (measure_singleton t)
    have htend : Tendsto (fun n ↦ (μH[α] (E n)).toReal) atTop (𝓝 0) := by
      have h1 := tendsto_measure_iInter_atTop hE_meas hE_anti ⟨0, hE_fin⟩
      rw [hE_null] at h1
      have hcont : ContinuousAt ENNReal.toReal 0 := ENNReal.continuousAt_toReal ENNReal.zero_ne_top
      rw [← ENNReal.toReal_zero]
      exact hcont.tendsto.comp h1
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / Real.Gamma (α + 1)) (div_pos hε hΓ)
    refine ⟨1 / ((N : ℝ) + 1), by positivity, fun y hy hty hlt ↦ ?_⟩
    rw [staircase_sub_of_le hF hp ht hy hty]
    have hy_le : y ≤ min b (t + 1 / ((N : ℝ) + 1)) := le_min hy.2 (by linarith)
    have hmono : μH[α] (F ∩ Icc t y) ≤ μH[α] (E N) :=
      measure_mono (inter_subset_inter_right F (Icc_subset_Icc_right hy_le))
    have htoReal_le : (μH[α] (F ∩ Icc t y)).toReal ≤ (μH[α] (E N)).toReal :=
      ENNReal.toReal_mono
        (ne_top_of_le_ne_top hE_fin (measure_mono (hE_anti (Nat.zero_le N)))) hmono
    have hN' : (μH[α] (E N)).toReal < ε / Real.Gamma (α + 1) := by
      simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hN N le_rfl
    calc
      Real.Gamma (α + 1) * (μH[α] (F ∩ Icc t y)).toReal
        ≤ Real.Gamma (α + 1) * (μH[α] (E N)).toReal := by gcongr
      _ < Real.Gamma (α + 1) * (ε / Real.Gamma (α + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ ε hΓ.ne'
  have hleft : ∃ δ₂ > 0, ∀ x ∈ Icc a b, x ≤ t → t - x < δ₂ →
      staircase F α p t - staircase F α p x < ε := by
    let E : ℕ → Set ℝ := fun n ↦ F ∩ Icc (max a (t - 1 / ((n : ℝ) + 1))) t
    have hE_meas : ∀ n, NullMeasurableSet (E n) μH[α] := fun n ↦
      (hF.measurableSet_inter_Icc (Icc_subset_Icc (le_max_left _ _) ht.2)).nullMeasurableSet
    have hE_anti : Antitone E := fun m n hmn ↦ by
      refine inter_subset_inter_right F (Icc_subset_Icc_left ?_)
      gcongr
    have hE_fin : μH[α] (E 0) ≠ ⊤ := by
      refine ne_top_of_le_ne_top hF.measure_ne_top (measure_mono ?_)
      refine inter_subset_inter_right F (Icc_subset_Icc (le_max_left _ _) ht.2)
    have hE_inter : (⋂ n, E n) ⊆ {t} := by
      intro z hz
      rw [mem_singleton_iff]
      have hz0 := (mem_iInter.mp hz 0).2.2
      refine le_antisymm hz0 ?_
      by_contra! hzt
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (t - z))
      have hzn := (le_max_right a (t - 1 / ((n : ℝ) + 1))).trans (mem_iInter.mp hz n).2.1
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : 1 / ((n : ℝ) + 1) < t - z := by
        rw [div_lt_iff₀ hpos]
        have h2 : 1 < (n : ℝ) * (t - z) := (div_lt_iff₀ (sub_pos.mpr hzt)).mp hn
        nlinarith [sub_pos.mpr hzt]
      linarith
    have hE_null : μH[α] (⋂ n, E n) = 0 := measure_mono_null hE_inter (measure_singleton t)
    have htend : Tendsto (fun n ↦ (μH[α] (E n)).toReal) atTop (𝓝 0) := by
      have h1 := tendsto_measure_iInter_atTop hE_meas hE_anti ⟨0, hE_fin⟩
      rw [hE_null] at h1
      have hcont : ContinuousAt ENNReal.toReal 0 := ENNReal.continuousAt_toReal ENNReal.zero_ne_top
      rw [← ENNReal.toReal_zero]
      exact hcont.tendsto.comp h1
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (ε / Real.Gamma (α + 1)) (div_pos hε hΓ)
    refine ⟨1 / ((N : ℝ) + 1), by positivity, fun x hx hxt hlt ↦ ?_⟩
    rw [staircase_sub_of_le hF hp hx ht hxt]
    have hx_ge : max a (t - 1 / ((N : ℝ) + 1)) ≤ x := max_le hx.1 (by linarith)
    have hmono : μH[α] (F ∩ Icc x t) ≤ μH[α] (E N) :=
      measure_mono (inter_subset_inter_right F (Icc_subset_Icc_left hx_ge))
    have htoReal_le : (μH[α] (F ∩ Icc x t)).toReal ≤ (μH[α] (E N)).toReal :=
      ENNReal.toReal_mono
        (ne_top_of_le_ne_top hE_fin (measure_mono (hE_anti (Nat.zero_le N)))) hmono
    have hN' : (μH[α] (E N)).toReal < ε / Real.Gamma (α + 1) := by
      simpa [Real.dist_eq, abs_of_nonneg ENNReal.toReal_nonneg] using hN N le_rfl
    calc
      Real.Gamma (α + 1) * (μH[α] (F ∩ Icc x t)).toReal
        ≤ Real.Gamma (α + 1) * (μH[α] (E N)).toReal := by gcongr
      _ < Real.Gamma (α + 1) * (ε / Real.Gamma (α + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ ε hΓ.ne'
  obtain ⟨δ₁, hδ₁, hr⟩ := hright
  obtain ⟨δ₂, hδ₂, hl⟩ := hleft
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rcases le_total t y with hty | hyt
  · have hdiff : 0 ≤ staircase F α p y - staircase F α p t :=
      sub_nonneg.mpr (monotoneOn_staircase hF hp ht hy hty)
    rw [abs_of_nonneg hdiff]
    exact hr y hy hty (by linarith [abs_lt.mp hdist, min_le_left δ₁ δ₂])
  · have hdiff : 0 ≤ staircase F α p t - staircase F α p y :=
      sub_nonneg.mpr (monotoneOn_staircase hF hp hy ht hyt)
    rw [abs_sub_comm, abs_of_nonneg hdiff]
    exact hl y hy hyt (by linarith [abs_lt.mp hdist, min_le_right δ₁ δ₂])

/-- On an $\alpha$-perfect support, every point $t \in F \cap [a, b]$ is an accumulation point of
`{y ∈ F ∩ [a, b] | staircase F α p y ≠ staircase F α p t}`. -/
theorem nhdsWithin_staircase_ne_neBot {F : Set ℝ} {α a b p t : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (ht : t ∈ F ∩ Icc a b) :
    (𝓝[{y ∈ F ∩ Icc a b | staircase F α p y ≠ staircase F α p t}] t).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro r hr
  by_contra! hall
  have hr2 : 0 < r / 2 := half_pos hr
  have hpos := hF.measure_nhd_pos t ht (r / 2) hr2
  let E_left := (F ∩ Icc a b) ∩ Icc (t - r / 2) t
  let E_right := (F ∩ Icc a b) ∩ Icc t (t + r / 2)
  have hL_comp : IsCompact E_left := hF.isCompact_inter.inter_right isClosed_Icc
  have hR_comp : IsCompact E_right := hF.isCompact_inter.inter_right isClosed_Icc
  have htL : t ∈ E_left := ⟨ht, ⟨by linarith, le_rfl⟩⟩
  have htR : t ∈ E_right := ⟨ht, ⟨le_rfl, by linarith⟩⟩
  have hxmin_mem : sInf E_left ∈ E_left := hL_comp.sInf_mem ⟨t, htL⟩
  have hxmax_mem : sSup E_right ∈ E_right := hR_comp.sSup_mem ⟨t, htR⟩
  have hxmin_eq : staircase F α p (sInf E_left) = staircase F α p t := by
    by_contra hne
    have hdist : r ≤ dist t (sInf E_left) := hall (sInf E_left) ⟨hxmin_mem.1, hne⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxmin_mem.2.2)] at hdist
    linarith [hxmin_mem.2.1]
  have hxmax_eq : staircase F α p (sSup E_right) = staircase F α p t := by
    by_contra hne
    have hdist : r ≤ dist t (sSup E_right) := hall (sSup E_right) ⟨hxmax_mem.1, hne⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxmax_mem.2.1)] at hdist
    linarith [hxmax_mem.2.2]
  have hL_null : μH[α] (F ∩ Icc (sInf E_left) t) = 0 := by
    have hdiff := staircase_sub_of_le hF hp hxmin_mem.1.2 ht.2 hxmin_mem.2.2
    rw [hxmin_eq, sub_self] at hdiff
    have htoReal : (μH[α] (F ∩ Icc (sInf E_left) t)).toReal = 0 :=
      (mul_eq_zero.mp hdiff.symm).resolve_left hF.gamma_pos.ne'
    have hfin := hF.measure_inter_subset_ne_top (Icc_subset_Icc hxmin_mem.1.2.1 ht.2.2)
    rcases eq_or_ne (μH[α] (F ∩ Icc (sInf E_left) t)) 0 with h0 | hne0
    · exact h0
    · exfalso
      have hpos_m : 0 < (μH[α] (F ∩ Icc (sInf E_left) t)).toReal := ENNReal.toReal_pos hne0 hfin
      linarith
  have hR_null : μH[α] (F ∩ Icc t (sSup E_right)) = 0 := by
    have hdiff := staircase_sub_of_le hF hp ht.2 hxmax_mem.1.2 hxmax_mem.2.1
    rw [hxmax_eq, sub_self] at hdiff
    have htoReal : (μH[α] (F ∩ Icc t (sSup E_right))).toReal = 0 :=
      (mul_eq_zero.mp hdiff.symm).resolve_left hF.gamma_pos.ne'
    have hfin := hF.measure_inter_subset_ne_top (Icc_subset_Icc ht.2.1 hxmax_mem.1.2.2)
    rcases eq_or_ne (μH[α] (F ∩ Icc t (sSup E_right))) 0 with h0 | hne0
    · exact h0
    · exfalso
      have hpos_m : 0 < (μH[α] (F ∩ Icc t (sSup E_right))).toReal := ENNReal.toReal_pos hne0 hfin
      linarith
  have hU_sub : Ioo (t - r / 2) (t + r / 2) ∩ (F ∩ Icc a b) ⊆
      (F ∩ Icc (sInf E_left) t) ∪ (F ∩ Icc t (sSup E_right)) := by
    intro x ⟨hx_ioo, hx_F⟩
    rcases le_total x t with hxt | htx
    · left
      have hxL : x ∈ E_left := ⟨hx_F, ⟨hx_ioo.1.le, hxt⟩⟩
      exact ⟨hx_F.1, ⟨csInf_le hL_comp.bddBelow hxL, hxt⟩⟩
    · right
      have hxR : x ∈ E_right := ⟨hx_F, ⟨htx, hx_ioo.2.le⟩⟩
      exact ⟨hx_F.1, ⟨htx, le_csSup hR_comp.bddAbove hxR⟩⟩
  have hunion_null : μH[α] ((F ∩ Icc (sInf E_left) t) ∪ (F ∩ Icc t (sSup E_right))) = 0 := by
    rw [measure_union_null_iff]
    exact ⟨hL_null, hR_null⟩
  exact hpos.ne' (measure_mono_null hU_sub hunion_null)

/-! ### Fractal neighborhoods, $F$-continuity, and $F^\alpha$-differentiation -/

/-- Definition 3: the fractal neighborhood $V_F(t, r) = (t - r, t + r) \cap (F \cap [a, b])$. -/
def fractalNeighborhood (F : Set ℝ) (a b t r : ℝ) : Set ℝ :=
  Ioo (t - r) (t + r) ∩ (F ∩ Icc a b)

theorem fractalNeighborhood_def (F : Set ℝ) (a b t r : ℝ) :
    fractalNeighborhood F a b t r = Ioo (t - r) (t + r) ∩ (F ∩ Icc a b) := by rfl

@[simp, grind =]
theorem mem_fractalNeighborhood_iff {F : Set ℝ} {a b t r y : ℝ} :
    y ∈ fractalNeighborhood F a b t r ↔ t - r < y ∧ y < t + r ∧ y ∈ F ∧ a ≤ y ∧ y ≤ b := by
  simp only [fractalNeighborhood_def, mem_inter_iff, mem_Ioo, mem_Icc]
  tauto

/-- Definition 4 (pointwise): $f$ is $F$-continuous at $t$ along $F \cap [a, b]$. -/
def IsFContinuousAtOn (F : Set ℝ) (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  FractalCurveCalculus.IsFContinuousAt (F ∩ Icc a b) f t

theorem isFContinuousAtOn_def (F : Set ℝ) (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    IsFContinuousAtOn F a b f t = FractalCurveCalculus.IsFContinuousAt (F ∩ Icc a b) f t := by rfl

/-- Definition 4 (on $F \cap [a, b]$): $f \in \mathcal{C}(F \cap [a, b])$. -/
def IsFContinuousOnIcc (F : Set ℝ) (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  FractalCurveCalculus.IsFContinuousOn (F ∩ Icc a b) f

theorem isFContinuousOnIcc_def (F : Set ℝ) (a b : ℝ) (f : ℝ → ℝ) :
    IsFContinuousOnIcc F a b f = FractalCurveCalculus.IsFContinuousOn (F ∩ Icc a b) f := by rfl

theorem isFContinuousOnIcc_iff {F : Set ℝ} {a b : ℝ} {f : ℝ → ℝ} :
    IsFContinuousOnIcc F a b f ↔ ∀ t ∈ F ∩ Icc a b, IsFContinuousAtOn F a b f t := by
  rw [isFContinuousOnIcc_def, FractalCurveCalculus.isFContinuousOn_iff]
  rfl

/-- Remark 2.1: classical continuity on $[a, b]$ implies $F$-continuity on $F \cap [a, b]$. -/
theorem continuousOn_imp_isFContinuousOnIcc (F : Set ℝ) {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : IsFContinuousOnIcc F a b f := by
  rw [isFContinuousOnIcc_def, FractalCurveCalculus.isFContinuousOn_iff_continuousOn]
  exact hf.mono inter_subset_right

/-- Definition 5 (predicate): `HasFractalDerivAt F α p a b f t d` states that `d` is the
$F^\alpha$-derivative of `f` at `t` on `[a, b]` with respect to `staircase F α p`. -/
def HasFractalDerivAt (F : Set ℝ) (α p a b : ℝ) (f : ℝ → ℝ) (t d : ℝ) : Prop :=
  (t ∈ F ∩ Icc a b →
      FractalCurveCalculus.HasFDerivCurveAt (F ∩ Icc a b) (staircase F α p) f t d) ∧
    (t ∉ F ∩ Icc a b → d = 0)

theorem hasFractalDerivAt_def (F : Set ℝ) (α p a b : ℝ) (f : ℝ → ℝ) (t d : ℝ) :
    HasFractalDerivAt F α p a b f t d =
      ((t ∈ F ∩ Icc a b →
          FractalCurveCalculus.HasFDerivCurveAt (F ∩ Icc a b) (staircase F α p) f t d) ∧
        (t ∉ F ∩ Icc a b → d = 0)) := by rfl

theorem hasFractalDerivAt_of_mem {F : Set ℝ} {α p a b : ℝ} {f : ℝ → ℝ} {t d : ℝ}
    (ht : t ∈ F ∩ Icc a b) :
    HasFractalDerivAt F α p a b f t d ↔
      FractalCurveCalculus.HasFDerivCurveAt (F ∩ Icc a b) (staircase F α p) f t d := by
  rw [hasFractalDerivAt_def]
  exact ⟨fun h ↦ h.1 ht, fun h ↦ ⟨fun _ ↦ h, fun hnot ↦ absurd ht hnot⟩⟩

theorem hasFractalDerivAt_of_notMem {F : Set ℝ} {α p a b : ℝ} {f : ℝ → ℝ} {t d : ℝ}
    (ht : t ∉ F ∩ Icc a b) :
    HasFractalDerivAt F α p a b f t d ↔ d = 0 := by
  rw [hasFractalDerivAt_def]
  exact ⟨fun h ↦ h.2 ht, fun h ↦ ⟨fun hmem ↦ absurd hmem ht, fun _ ↦ h⟩⟩

/-- Definition 5 (value): the $F^\alpha$-derivative $D_F^\alpha f(t)$ at $t \in [a, b]$. -/
noncomputable def fractalDeriv (F : Set ℝ) (α p a b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (F ∩ Icc a b).indicator
    (FractalCurveCalculus.fDerivCurve (F ∩ Icc a b) (staircase F α p) f) t

theorem fractalDeriv_def (F : Set ℝ) (α p a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    fractalDeriv F α p a b f t =
      (F ∩ Icc a b).indicator
        (FractalCurveCalculus.fDerivCurve (F ∩ Icc a b) (staircase F α p) f) t := by rfl

theorem fractalDeriv_of_mem {F : Set ℝ} {α p a b : ℝ} (f : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ F ∩ Icc a b) :
    fractalDeriv F α p a b f t =
      FractalCurveCalculus.fDerivCurve (F ∩ Icc a b) (staircase F α p) f t := by
  rw [fractalDeriv_def, indicator_of_mem ht]

@[simp]
theorem fractalDeriv_of_notMem {F : Set ℝ} {α p a b : ℝ} (f : ℝ → ℝ) {t : ℝ}
    (ht : t ∉ F ∩ Icc a b) :
    fractalDeriv F α p a b f t = 0 := by
  rw [fractalDeriv_def, indicator_of_notMem ht]

/-- Definition 5 (derivability on $[a, b]$): $f$ has an $F^\alpha$-derivative at every point of
$[a, b]$. -/
def IsFractalDerivableOn (F : Set ℝ) (α p a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∃ d : ℝ, HasFractalDerivAt F α p a b f t d

theorem isFractalDerivableOn_def (F : Set ℝ) (α p a b : ℝ) (f : ℝ → ℝ) :
    IsFractalDerivableOn F α p a b f =
      (∀ t ∈ Icc a b, ∃ d : ℝ, HasFractalDerivAt F α p a b f t d) := by rfl

/-- When `HasFractalDerivAt F α p a b f t d` holds on an $\alpha$-perfect support,
`fractalDeriv F α p a b f t = d`. -/
theorem HasFractalDerivAt.fractalDeriv_eq {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) {f : ℝ → ℝ} {t d : ℝ}
    (h : HasFractalDerivAt F α p a b f t d) :
    fractalDeriv F α p a b f t = d := by
  by_cases ht : t ∈ F ∩ Icc a b
  · rw [fractalDeriv_of_mem f ht]
    have : (𝓝[{y ∈ F ∩ Icc a b | staircase F α p y ≠ staircase F α p t}] t).NeBot :=
      nhdsWithin_staircase_ne_neBot hF hp ht
    exact ((hasFractalDerivAt_of_mem ht).mp h).fDerivCurve_eq
  · rw [fractalDeriv_of_notMem f ht]
    exact ((hasFractalDerivAt_of_notMem ht).mp h).symm

/-- Constant functions have `HasFractalDerivAt` equal to `0` everywhere. -/
theorem hasFractalDerivAt_const (F : Set ℝ) (α p a b c t : ℝ) :
    HasFractalDerivAt F α p a b (fun _ ↦ c) t 0 := by
  by_cases ht : t ∈ F ∩ Icc a b
  · exact (hasFractalDerivAt_of_mem ht).mpr
      (FractalCurveCalculus.hasFDerivCurveAt_const (F ∩ Icc a b) (staircase F α p) c t)
  · exact (hasFractalDerivAt_of_notMem ht).mpr rfl

/-- Constant functions have $F^\alpha$-derivative `0` everywhere. -/
@[simp]
theorem fractalDeriv_const {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (c t : ℝ) :
    fractalDeriv F α p a b (fun _ ↦ c) t = 0 :=
  (hasFractalDerivAt_const F α p a b c t).fractalDeriv_eq hF hp

/-- Definition 6: the characteristic function $\chi_F : \mathbb{R} \to \mathbb{R}$
of $F \cap [a, b]$. -/
noncomputable def charFun (F : Set ℝ) (a b t : ℝ) : ℝ :=
  (F ∩ Icc a b).indicator (fun _ ↦ (1 : ℝ)) t

theorem charFun_def (F : Set ℝ) (a b t : ℝ) :
    charFun F a b t = (F ∩ Icc a b).indicator (fun _ ↦ (1 : ℝ)) t := by rfl

@[simp]
theorem charFun_of_mem {F : Set ℝ} {a b t : ℝ} (ht : t ∈ F ∩ Icc a b) :
    charFun F a b t = 1 := by
  rw [charFun_def, indicator_of_mem ht]

@[simp]
theorem charFun_of_notMem {F : Set ℝ} {a b t : ℝ} (ht : t ∉ F ∩ Icc a b) :
    charFun F a b t = 0 := by
  rw [charFun_def, indicator_of_notMem ht]

/-- Remark 2.2 (first part): $\chi_F \in \mathcal{C}(F \cap [a, b])$. -/
theorem isFContinuousOnIcc_charFun (F : Set ℝ) (a b : ℝ) :
    IsFContinuousOnIcc F a b (charFun F a b) := by
  rw [isFContinuousOnIcc_iff]
  intro t ht
  rw [isFContinuousAtOn_def, FractalCurveCalculus.isFContinuousAt_iff,
    FractalCurveCalculus.hasFLimitAt_iff]
  intro ε hε
  refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
  rw [charFun_of_mem hy, charFun_of_mem ht, sub_self, norm_zero]
  exact hε

/-- Remark 2.2 (second part): $D_F^\alpha S_F^\alpha(t) = \chi_F(t)$ for all $t \in [a, b]$. -/
theorem fractalDeriv_staircase_eq_charFun {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (t : ℝ) :
    fractalDeriv F α p a b (staircase F α p) t = charFun F a b t := by
  by_cases ht : t ∈ F ∩ Icc a b
  · rw [charFun_of_mem ht]
    have hderiv : HasFractalDerivAt F α p a b (staircase F α p) t 1 :=
      (hasFractalDerivAt_of_mem ht).mpr
        (FractalCurveCalculus.hasFDerivCurveAt_staircase (F ∩ Icc a b) (staircase F α p) t)
    exact hderiv.fractalDeriv_eq hF hp
  · rw [fractalDeriv_of_notMem _ ht, charFun_of_notMem ht]

/-- Definition 7 (first part): $f \in C^1(F \cap [a, b])$ when $f$ is $F^\alpha$-derivable on
$[a, b]$ and $D_F^\alpha f$ is $F$-continuous on $F \cap [a, b]$. -/
def IsFractalC1On (F : Set ℝ) (α p a b : ℝ) (f : ℝ → ℝ) : Prop :=
  IsFractalDerivableOn F α p a b f ∧ IsFContinuousOnIcc F a b (fractalDeriv F α p a b f)

theorem isFractalC1On_def (F : Set ℝ) (α p a b : ℝ) (f : ℝ → ℝ) :
    IsFractalC1On F α p a b f =
      (IsFractalDerivableOn F α p a b f ∧ IsFContinuousOnIcc F a b (fractalDeriv F α p a b f)) := by
  rfl

/-- Definition 7 (second part): the second-order fractal derivative
$D_F^{2\alpha} f(t) := D_F^\alpha (D_F^\alpha f)(t)$. -/
noncomputable def fractalDeriv2 (F : Set ℝ) (α p a b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  fractalDeriv F α p a b (fractalDeriv F α p a b f) t

theorem fractalDeriv2_def (F : Set ℝ) (α p a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    fractalDeriv2 F α p a b f t = fractalDeriv F α p a b (fractalDeriv F α p a b f) t := by rfl

/-- Remark 2.3: $D_F^{2\alpha} S_F^\alpha(t) = 0$ for all $t \in [a, b]$. -/
theorem fractalDeriv2_staircase {F : Set ℝ} {α a b p : ℝ}
    (hF : IsAlphaPerfectOn F α a b) (hp : p ∈ Icc a b) (t : ℝ) :
    fractalDeriv2 F α p a b (staircase F α p) t = 0 := by
  rw [fractalDeriv2_def]
  have hcongr : fractalDeriv F α p a b (staircase F α p) = charFun F a b :=
    funext (fractalDeriv_staircase_eq_charFun hF hp)
  rw [hcongr]
  have hzero : HasFractalDerivAt F α p a b (charFun F a b) t 0 := by
    by_cases ht : t ∈ F ∩ Icc a b
    · rw [hasFractalDerivAt_of_mem ht, FractalCurveCalculus.hasFDerivCurveAt_iff]
      refine fun ε hε ↦ ⟨1, zero_lt_one, fun y hy _ _ ↦ ?_⟩
      rw [charFun_of_mem hy, charFun_of_mem ht, sub_self, smul_zero, sub_self, norm_zero]
      exact hε
    · exact (hasFractalDerivAt_of_notMem ht).mpr rfl
  exact hzero.fractalDeriv_eq hF hp

/-- Definition 8: $\Psi$ is a fractal-primitive of $f$ on $[a, b]$ if $\Psi$ is
$F^\alpha$-derivable on $[a, b]$ and $D_F^\alpha \Psi(t) = \chi_F(t) f(t)$ for all
$t \in [a, b]$. -/
def IsFractalPrimitive (F : Set ℝ) (α p a b : ℝ) (f Ψ : ℝ → ℝ) : Prop :=
  IsFractalDerivableOn F α p a b Ψ ∧
    ∀ t ∈ Icc a b, fractalDeriv F α p a b Ψ t = (F ∩ Icc a b).indicator f t

theorem isFractalPrimitive_def (F : Set ℝ) (α p a b : ℝ) (f Ψ : ℝ → ℝ) :
    IsFractalPrimitive F α p a b f Ψ =
      (IsFractalDerivableOn F α p a b Ψ ∧
        ∀ t ∈ Icc a b,
          fractalDeriv F α p a b Ψ t = (F ∩ Icc a b).indicator f t) := by
  rfl

/-- Definition 9: the set of change $\mathrm{Sch}(f)$ of $f$ on $[a, b]$. -/
def setOfChange (a b : ℝ) (f : ℝ → ℝ) : Set ℝ :=
  {t ∈ Icc a b | ∀ δ > 0, ∃ y₁ ∈ Ioo (t - δ) (t + δ) ∩ Icc a b,
    ∃ y₂ ∈ Ioo (t - δ) (t + δ) ∩ Icc a b, f y₁ ≠ f y₂}

theorem setOfChange_def (a b : ℝ) (f : ℝ → ℝ) :
    setOfChange a b f =
      {t ∈ Icc a b | ∀ δ > 0, ∃ y₁ ∈ Ioo (t - δ) (t + δ) ∩ Icc a b,
        ∃ y₂ ∈ Ioo (t - δ) (t + δ) ∩ Icc a b, f y₁ ≠ f y₂} := by rfl

@[simp, grind =]
theorem mem_setOfChange_iff {a b : ℝ} {f : ℝ → ℝ} {t : ℝ} :
    t ∈ setOfChange a b f ↔
      t ∈ Icc a b ∧ ∀ δ > 0, ∃ y₁ ∈ Ioo (t - δ) (t + δ) ∩ Icc a b,
        ∃ y₂ ∈ Ioo (t - δ) (t + δ) ∩ Icc a b, f y₁ ≠ f y₂ := by rfl

/-- Definition 10: the indefinite $F^\alpha$-integral $\int f(t)\,d_F^\alpha t$, defined as the set
of all fractal-primitives of $f$ on $F \cap [a, b]$. -/
def indefiniteFractalIntegral (F : Set ℝ) (α p a b : ℝ) (f : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {Ψ | IsFractalPrimitive F α p a b f Ψ}

theorem indefiniteFractalIntegral_def (F : Set ℝ) (α p a b : ℝ) (f : ℝ → ℝ) :
    indefiniteFractalIntegral F α p a b f = {Ψ | IsFractalPrimitive F α p a b f Ψ} := by rfl

@[simp, grind =]
theorem mem_indefiniteFractalIntegral_iff {F : Set ℝ} {α p a b : ℝ} {f Ψ : ℝ → ℝ} :
    Ψ ∈ indefiniteFractalIntegral F α p a b f ↔ IsFractalPrimitive F α p a b f Ψ := by rfl

end Papers.arxiv_2511_00036
