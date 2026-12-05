module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Warren, Anton Afanassiev, Forest
   Kobayashi, Young-Heon Kim, Geoffrey Schiebinger, "Principal Curves In Metric Spaces And The
   Space Of Probability Measures", arXiv:2505.04168, https://arxiv.org/abs/2505.04168v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2505_04168.PrincipalCurves
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.HausdorffMeasure
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.ConstantSpeed
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-! # Seriation Consistency and Projection Pseudotimes
Section 4.1, Section 4.2, and Appendix C.3 (`arXiv:2505.04168`, `main.tex:1420-1683`,
`3015-3217`): 1D curve pushforward length/concentration bounds (`prop:lengthbound-1d`),
repaired seriation consistency with constant speed (`thm:seriation-consistency`), Erratum #1
counterexamples without constant speed, unconditional projection-pseudotime consistency
(`prop:pseudotimes-consistency`), and normalized Kendall's tau seriation error. Standard Lean
axioms only. -/

public section
namespace Papers.arxiv_2505_04168

open MeasureTheory Set Filter Function Real
open scoped NNReal ENNReal unitInterval Topology

private lemma tendsto_eval_pt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : ℕ → C(X, Y)} {f₀ : C(X, Y)} (h : Tendsto f atTop (𝓝 f₀)) (x : X) :
    Tendsto (fun n ↦ f n x) atTop (𝓝 (f₀ x)) :=
  (continuous_eval_const x).tendsto f₀ |>.comp h

private lemma eVariationOn_Icc_add_Icc {X : Type*} [PseudoEMetricSpace X] (g : I → X)
    {a b c : I} (hab : a ≤ b) (hbc : b ≤ c) :
    eVariationOn g (Icc a b) + eVariationOn g (Icc b c) = eVariationOn g (Icc a c) := by
  simpa using eVariationOn.Icc_add_Icc g (s := univ) hab hbc trivial

private lemma unitInterval_measure_pos_of_nonempty_isOpen {U : Set I} (hU : IsOpen U)
    (hne : U.Nonempty) : 0 < (volume : Measure I) U := by
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
  let a : I := ⟨max 0 ((t₀ : ℝ) - r / 2), le_max_left _ _,
    max_le zero_le_one (by linarith [t₀.2.2])⟩
  let b : I := ⟨min 1 ((t₀ : ℝ) + r / 2), le_min zero_le_one (by linarith [t₀.2.1]),
    min_le_left _ _⟩
  have hab : (a : ℝ) < (b : ℝ) := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith [t₀.2.2]⟩, by linarith [t₀.2.1], by linarith⟩
  have hsub : Icc a b ⊆ U := fun s hs ↦ hball <| by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have ha : (t₀ : ℝ) - r / 2 ≤ s := (le_max_right _ _).trans (Subtype.coe_le_coe.mpr hs.1)
    have hb : (s : ℝ) ≤ (t₀ : ℝ) + r / 2 := (Subtype.coe_le_coe.mpr hs.2).trans (min_le_right _ _)
    constructor <;> linarith
  have hpos : 0 < (volume : Measure I) (Icc a b) := by
    rw [unitInterval.volume_Icc, ENNReal.ofReal_pos]
    linarith
  exact hpos.trans_le (measure_mono hsub)

section CurvePushforward

/-- Canonical 1D pushforward probability measure `ρ_# Leb_[0,1]` associated to `ρ : C(I, X)`. -/
noncomputable def curvePushforward {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (ρ : C(I, X)) : ProbabilityMeasure X :=
  ⟨(volume : Measure I).map ρ,
    (Measure.isProbabilityMeasure_map_iff ρ.continuous.measurable.aemeasurable).mpr inferInstance⟩

theorem curvePushforward_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (ρ : C(I, X)) :
    curvePushforward ρ = ⟨(volume : Measure I).map ρ,
      (Measure.isProbabilityMeasure_map_iff ρ.continuous.measurable.aemeasurable).mpr
        inferInstance⟩ := by
  rfl

@[simp] theorem coe_curvePushforward {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (ρ : C(I, X)) :
    ((curvePushforward ρ : ProbabilityMeasure X) : Measure X) = (volume : Measure I).map ρ := by
  rfl

theorem integral_curvePushforward {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (ρ : C(I, X)) {f : X → ℝ}
    (hf : AEStronglyMeasurable f ((curvePushforward ρ : ProbabilityMeasure X) : Measure X)) :
    ∫ x, f x ∂((curvePushforward ρ : ProbabilityMeasure X) : Measure X) =
      ∫ t : I, f (ρ t) ∂(volume : Measure I) := by
  rw [coe_curvePushforward]
  exact integral_map ρ.continuous.measurable.aemeasurable
    (by simpa [coe_curvePushforward] using hf)

theorem ppcFit_curvePushforward_eq {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (ρ γ : C(I, X)) :
    ppcFit (curvePushforward ρ) γ =
      ∫ t : I, Metric.infDist (ρ t) (Set.range γ) ^ 2 ∂(volume : Measure I) := by
  rw [ppcFit_def]
  exact integral_curvePushforward ρ
    ((Metric.continuous_infDist_pt (s := Set.range γ)).pow 2).measurable.aestronglyMeasurable

@[simp] theorem ppcFit_curvePushforward_self {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (ρ : C(I, X)) : ppcFit (curvePushforward ρ) ρ = 0 := by
  rw [ppcFit_curvePushforward_eq]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
  simp [Metric.infDist_zero_of_mem (Set.mem_range_self t)]

end CurvePushforward

section LengthAndConcentration

/-- Length bound and fit bound for principal curves of a 1D pushforward measure
(`prop:lengthbound-1d` (i)). -/
theorem curveLen_le_of_isPPCMinimizer_curvePushforward {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {ρ γ_star : C(I, X)} {β : ℝ} (hβ : 0 < β)
    (hρ : IsACCurve ρ) (hmin : IsPPCMinimizer (curvePushforward ρ) β γ_star) :
    curveLen γ_star ≤ curveLen ρ ∧ ppcFit (curvePushforward ρ) γ_star ≤ β * curveLen ρ := by
  have hle : ppc (curvePushforward ρ) β γ_star ≤ ppc (curvePushforward ρ) β ρ :=
    ((isPPCMinimizer_iff _ _ _).mp hmin).2 ρ hρ
  rw [ppc_def, ppc_def, ppcFit_curvePushforward_self, zero_add] at hle
  have hfit_nn : 0 ≤ ppcFit (curvePushforward ρ) γ_star := ppcFit_nonneg _ _
  have hlen_nn : 0 ≤ curveLen γ_star := curveLen_nonneg γ_star
  have hmul : β * curveLen γ_star ≤ β * curveLen ρ := by linarith
  have hlen_le : curveLen γ_star ≤ curveLen ρ := (mul_le_mul_iff_right₀ hβ).mp hmul
  have hfit_le : ppcFit (curvePushforward ρ) γ_star ≤ β * curveLen ρ := by
    nlinarith [mul_nonneg hβ.le hlen_nn]
  exact ⟨hlen_le, hfit_le⟩

/-- Concentration estimate around a 1D pushforward curve (`prop:lengthbound-1d` (ii)). -/
theorem volume_infDist_sq_ge_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {ρ γ_star : C(I, X)} {β α : ℝ} (hβ : 0 < β) (hα : 0 < α)
    (hρ : IsACCurve ρ) (hmin : IsPPCMinimizer (curvePushforward ρ) β γ_star) :
    (volume : Measure I).real {t : I | α ≤ Metric.infDist (ρ t) (Set.range γ_star) ^ 2} ≤
      β * curveLen ρ / α := by
  have hcont : Continuous (fun t : I ↦ Metric.infDist (ρ t) (Set.range γ_star) ^ 2) :=
    ((Metric.continuous_infDist_pt (s := Set.range γ_star)).comp ρ.continuous).pow 2
  have hint : Integrable (fun t : I ↦ Metric.infDist (ρ t) (Set.range γ_star) ^ 2)
      (volume : Measure I) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := (volume : Measure I))
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hint α
  have hfit_eq := ppcFit_curvePushforward_eq ρ γ_star
  have hfit_le := (curveLen_le_of_isPPCMinimizer_curvePushforward hβ hρ hmin).2
  rw [le_div_iff₀' hα]
  linarith

end LengthAndConcentration

section RangeAndMonotonicity

private lemma exists_three_nonmonotone_aux {α γ : Type*} [LinearOrder α] [LinearOrder γ]
    {g : α → γ} {x₁ y₁ x₂ y₂ : α} (hx : x₁ ≤ x₂) (hxy₁ : x₁ < y₁) (hg₁ : g y₁ < g x₁)
    (hxy₂ : x₂ < y₂) (hg₂ : g x₂ < g y₂) :
    ∃ a b c : α, a < b ∧ b < c ∧ ((g a < g b ∧ g c < g b) ∨ (g b < g a ∧ g b < g c)) := by
  rcases lt_or_ge (g x₂) (g x₁) with hgx | hgx
  · have hxlt : x₁ < x₂ := hx.lt_of_ne (fun e ↦ by subst e; exact lt_irrefl _ hgx)
    exact ⟨x₁, x₂, y₂, hxlt, hxy₂, .inr ⟨hgx, hg₂⟩⟩
  · rcases lt_trichotomy y₁ x₂ with hyx | rfl | hyx
    · exact ⟨x₁, y₁, x₂, hxy₁, hyx, .inr ⟨hg₁, hg₁.trans_le hgx⟩⟩
    · exact absurd (hg₁.trans_le hgx) (lt_irrefl _)
    · rcases lt_trichotomy y₁ y₂ with hyy | rfl | hyy
      · exact ⟨x₁, y₁, y₂, hxy₁, hyy, .inr ⟨hg₁, (hg₁.trans_le hgx).trans hg₂⟩⟩
      · exact absurd ((hg₁.trans_le hgx).trans hg₂) (lt_irrefl _)
      · exact ⟨x₂, y₂, y₁, hxy₂, hyy, .inl ⟨hg₂, hg₁.trans_le (hgx.trans hg₂.le)⟩⟩

private lemma exists_three_nonmonotone {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hnm : ¬ Monotone f) (hna : ¬ Antitone f) :
    ∃ a b c : α, a < b ∧ b < c ∧ ((f a < f b ∧ f c < f b) ∨ (f b < f a ∧ f b < f c)) := by
  have h1 : ∃ a₁ b₁, a₁ < b₁ ∧ f b₁ < f a₁ := by
    simp only [Monotone, not_forall, not_le] at hnm
    obtain ⟨a₁, b₁, hab, hfa⟩ := hnm
    exact ⟨a₁, b₁, hab.lt_of_ne (fun e ↦ by subst e; exact lt_irrefl _ hfa), hfa⟩
  have h2 : ∃ a₂ b₂, a₂ < b₂ ∧ f a₂ < f b₂ := by
    simp only [Antitone, not_forall, not_le] at hna
    obtain ⟨a₂, b₂, hab, hfa⟩ := hna
    exact ⟨a₂, b₂, hab.lt_of_ne (fun e ↦ by subst e; exact lt_irrefl _ hfa), hfa⟩
  obtain ⟨a₁, b₁, hab₁, hfa₁⟩ := h1
  obtain ⟨a₂, b₂, hab₂, hfa₂⟩ := h2
  rcases le_total a₁ a₂ with ha | ha
  · exact exists_three_nonmonotone_aux ha hab₁ hfa₁ hab₂ hfa₂
  · obtain ⟨a, b, c, hab, hbc, hpat⟩ := exists_three_nonmonotone_aux (g := OrderDual.toDual ∘ f)
      ha hab₂ (OrderDual.toDual_lt_toDual.mpr hfa₂) hab₁ (OrderDual.toDual_lt_toDual.mpr hfa₁)
    exact ⟨a, b, c, hab, hbc, hpat.symm⟩

/-- If an injective AC curve `ρ` and a continuous curve `γ₀` satisfy `eVariationOn γ₀ ≤ len ρ`
and zero squared distance integral from `ρ` to `range γ₀`, then `range γ₀ = range ρ`,
`eVariationOn γ₀ univ = ofReal (curveLen ρ)`, and the lifted map `γ₀ = ρ ∘ ψ` is monotone or
antitone and surjective. -/
theorem range_eq_of_curveLen_le_and_fit_zero {X : Type*} [MetricSpace X] {ρ γ₀ : C(I, X)}
    (hρ : IsACCurve ρ) (hρ_inj : Injective ρ)
    (hvar : eVariationOn (γ₀ : I → X) Set.univ ≤ ENNReal.ofReal (curveLen ρ))
    (hfit : ∫ t : I, Metric.infDist (ρ t) (Set.range γ₀) ^ 2 ∂(volume : Measure I) = 0) :
    Set.range γ₀ = Set.range ρ ∧
      eVariationOn (γ₀ : I → X) Set.univ = ENNReal.ofReal (curveLen ρ) ∧
      ∃ ψ : C(I, I), (Monotone ψ ∨ Antitone ψ) ∧ Surjective ψ ∧ γ₀ = ρ.comp ψ := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have hP_closed : IsClosed (Set.range ρ) := (isCompact_range ρ.continuous).isClosed
  have hΓ_closed : IsClosed (Set.range γ₀) := (isCompact_range γ₀.continuous).isClosed
  have hsub_PR : Set.range ρ ⊆ Set.range γ₀ := by
    rintro _ ⟨t, rfl⟩
    by_contra hnot
    let U : Set I := {s : I | ρ s ∉ Set.range γ₀}
    have hU_open : IsOpen U := hΓ_closed.isOpen_compl.preimage ρ.continuous
    have hU_pos : 0 < (volume : Measure I) U :=
      unitInterval_measure_pos_of_nonempty_isOpen hU_open ⟨t, hnot⟩
    have hcont : Continuous (fun s : I ↦ Metric.infDist (ρ s) (Set.range γ₀) ^ 2) :=
      ((Metric.continuous_infDist_pt (s := Set.range γ₀)).comp ρ.continuous).pow 2
    have hint : Integrable (fun s : I ↦ Metric.infDist (ρ s) (Set.range γ₀) ^ 2)
        (volume : Measure I) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hae : (fun s : I ↦ Metric.infDist (ρ s) (Set.range γ₀) ^ 2) =ᵐ[(volume : Measure I)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hfit
    have hU_zero : (volume : Measure I) U = 0 := by
      refine measure_mono_null (fun s hs ↦ ?_) hae
      have hd : 0 < Metric.infDist (ρ s) (Set.range γ₀) :=
        (hΓ_closed.notMem_iff_infDist_pos (Set.range_nonempty γ₀)).mp hs
      exact ne_of_gt (sq_pos_of_pos hd)
    exact hU_pos.ne' hU_zero
  have hμρ : μH[1] (Set.range ρ) = ENNReal.ofReal (curveLen ρ) :=
    hausdorffMeasure_range_eq_curveLen hρ hρ_inj
  have hμΓ : μH[1] (Set.range γ₀) = ENNReal.ofReal (curveLen ρ) := by
    refine le_antisymm ?_ (hμρ ▸ measure_mono hsub_PR)
    have hle := eVariationOn.hausdorffMeasure_image_le (γ₀ : I → X) Set.univ
    rw [image_univ] at hle
    exact hle.trans hvar
  have hvar_eq : eVariationOn (γ₀ : I → X) Set.univ = ENNReal.ofReal (curveLen ρ) := by
    refine le_antisymm hvar ?_
    have hle := eVariationOn.hausdorffMeasure_image_le (γ₀ : I → X) Set.univ
    rw [image_univ, hμΓ] at hle
    exact hle
  have hrange : Set.range γ₀ = Set.range ρ := by
    refine Subset.antisymm (fun y hy ↦ ?_) hsub_PR
    by_contra hyP
    obtain ⟨k₀, rfl⟩ := hy
    let S : Set I := {t : I | γ₀ t ∈ Set.range ρ}
    have hS_closed : IsClosed S := hP_closed.preimage γ₀.continuous
    have hS_ne : S.Nonempty := by
      obtain ⟨t, ht⟩ := hsub_PR (Set.mem_range_self (0 : I))
      exact ⟨t, by change γ₀ t ∈ Set.range ρ; rw [ht]; exact Set.mem_range_self 0⟩
    have hk₀S : k₀ ∉ S := hyP
    let T₀ : Set I := S ∩ Iio k₀
    let T₁ : Set I := S ∩ Ioi k₀
    have hT₀_eq : T₀ = S ∩ Iic k₀ :=
      Subset.antisymm (inter_subset_inter_right _ Iio_subset_Iic_self)
        fun t ⟨htS, htk⟩ ↦ ⟨htS, htk.lt_of_ne (fun e ↦ hk₀S (Subtype.ext e ▸ htS))⟩
    have hT₁_eq : T₁ = S ∩ Ici k₀ :=
      Subset.antisymm (inter_subset_inter_right _ Ioi_subset_Ici_self)
        fun t ⟨htS, htk⟩ ↦ ⟨htS, htk.lt_of_ne (fun e ↦ hk₀S (Subtype.ext e.symm ▸ htS))⟩
    have hT₀_cpt : IsCompact T₀ := hT₀_eq ▸ (hS_closed.inter isClosed_Iic).isCompact
    have hT₁_cpt : IsCompact T₁ := hT₁_eq ▸ (hS_closed.inter isClosed_Ici).isCompact
    have huniv : Icc (0 : I) 1 = Set.univ := eq_univ_iff_forall.mpr fun x ↦ x.2
    have htop : ENNReal.ofReal (curveLen ρ) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hS_cov : S = T₀ ∪ T₁ := Subset.antisymm (fun t htS ↦ by
      rcases lt_trichotomy t k₀ with h | rfl | h
      · exact .inl ⟨htS, h⟩
      · exact (hk₀S htS).elim
      · exact .inr ⟨htS, h⟩) (union_subset inter_subset_left inter_subset_left)
    by_cases hT₀_ne : T₀.Nonempty <;> by_cases hT₁_ne : T₁.Nonempty
    · obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hT₀_cpt.exists_isGreatest hT₀_ne
      obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := hT₁_cpt.exists_isLeast hT₁_ne
      have hP_sub : Set.range ρ ⊆ γ₀ '' Icc 0 t₀ ∪ γ₀ '' Icc t₁ 1 := by
        rintro _ ⟨s, rfl⟩
        obtain ⟨t, ht⟩ := hsub_PR (Set.mem_range_self s)
        have htS : t ∈ S := by change γ₀ t ∈ Set.range ρ; rw [ht]; exact Set.mem_range_self s
        rcases (hS_cov ▸ htS) with h0 | h1
        · exact .inl ⟨t, ⟨t.2.1, ht₀_max h0⟩, ht⟩
        · exact .inr ⟨t, ⟨ht₁_min h1, t.2.2⟩, ht⟩
      have hμ_le : ENNReal.ofReal (curveLen ρ) ≤
          eVariationOn (γ₀ : I → X) (Icc 0 t₀) + eVariationOn (γ₀ : I → X) (Icc t₁ 1) := by
        calc ENNReal.ofReal (curveLen ρ) = μH[1] (Set.range ρ) := hμρ.symm
          _ ≤ μH[1] (γ₀ '' Icc 0 t₀ ∪ γ₀ '' Icc t₁ 1) := measure_mono hP_sub
          _ ≤ μH[1] (γ₀ '' Icc 0 t₀) + μH[1] (γ₀ '' Icc t₁ 1) := measure_union_le _ _
          _ ≤ eVariationOn (γ₀ : I → X) (Icc 0 t₀) + eVariationOn (γ₀ : I → X) (Icc t₁ 1) :=
              add_le_add (eVariationOn.hausdorffMeasure_image_le _ _)
                (eVariationOn.hausdorffMeasure_image_le _ _)
      have hsplit : eVariationOn (γ₀ : I → X) (Icc 0 t₀) + eVariationOn (γ₀ : I → X) (Icc t₀ k₀) +
          eVariationOn (γ₀ : I → X) (Icc k₀ t₁) + eVariationOn (γ₀ : I → X) (Icc t₁ 1) =
          ENNReal.ofReal (curveLen ρ) := by
        rw [eVariationOn_Icc_add_Icc (γ₀ : I → X) t₀.2.1 ht₀_mem.2.le,
          eVariationOn_Icc_add_Icc (γ₀ : I → X) (t₀.2.1.trans ht₀_mem.2.le) ht₁_mem.2.le,
          eVariationOn_Icc_add_Icc (γ₀ : I → X)
            ((t₀.2.1.trans ht₀_mem.2.le).trans ht₁_mem.2.le) t₁.2.2,
          huniv, hvar_eq]
      have hpos : 0 < eVariationOn (γ₀ : I → X) (Icc t₀ k₀) := by
        have hne : γ₀ t₀ ≠ γ₀ k₀ := fun e ↦ hk₀S (by simpa [S, ← e] using ht₀_mem.1)
        exact (edist_pos.mpr hne).trans_le (eVariationOn.edist_le (γ₀ : I → X)
          (left_mem_Icc.mpr ht₀_mem.2.le) (right_mem_Icc.mpr ht₀_mem.2.le))
      have hle_sum : ENNReal.ofReal (curveLen ρ) + eVariationOn (γ₀ : I → X) (Icc t₀ k₀) ≤
          ENNReal.ofReal (curveLen ρ) := by
        calc ENNReal.ofReal (curveLen ρ) + eVariationOn (γ₀ : I → X) (Icc t₀ k₀)
            ≤ (eVariationOn (γ₀ : I → X) (Icc 0 t₀) + eVariationOn (γ₀ : I → X) (Icc t₁ 1)) +
                eVariationOn (γ₀ : I → X) (Icc t₀ k₀) := add_le_add hμ_le le_rfl
          _ = eVariationOn (γ₀ : I → X) (Icc 0 t₀) + eVariationOn (γ₀ : I → X) (Icc t₀ k₀) +
                eVariationOn (γ₀ : I → X) (Icc t₁ 1) := by abel
          _ ≤ eVariationOn (γ₀ : I → X) (Icc 0 t₀) + eVariationOn (γ₀ : I → X) (Icc t₀ k₀) +
                eVariationOn (γ₀ : I → X) (Icc k₀ t₁) + eVariationOn (γ₀ : I → X) (Icc t₁ 1) := by
              rw [add_assoc (eVariationOn (γ₀ : I → X) (Icc 0 t₀) + _)]
              exact add_le_add le_rfl (le_add_of_nonneg_left zero_le)
          _ = ENNReal.ofReal (curveLen ρ) := hsplit
      exact absurd ((ENNReal.add_le_add_iff_left htop).mp
        (hle_sum.trans_eq (add_zero _).symm)) (not_le_of_gt hpos)
    · obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := hT₀_cpt.exists_isGreatest hT₀_ne
      have hP_sub : Set.range ρ ⊆ γ₀ '' Icc 0 t₀ := by
        rintro _ ⟨s, rfl⟩
        obtain ⟨t, ht⟩ := hsub_PR (Set.mem_range_self s)
        have htS : t ∈ S := by change γ₀ t ∈ Set.range ρ; rw [ht]; exact Set.mem_range_self s
        rcases (hS_cov ▸ htS) with h0 | h1
        · exact ⟨t, ⟨t.2.1, ht₀_max h0⟩, ht⟩
        · exact (hT₁_ne ⟨t, h1⟩).elim
      have hμ_le : ENNReal.ofReal (curveLen ρ) ≤ eVariationOn (γ₀ : I → X) (Icc 0 t₀) :=
        (hμρ ▸ measure_mono hP_sub).trans (eVariationOn.hausdorffMeasure_image_le _ _)
      have hsplit : eVariationOn (γ₀ : I → X) (Icc 0 t₀) + eVariationOn (γ₀ : I → X) (Icc t₀ k₀) +
          eVariationOn (γ₀ : I → X) (Icc k₀ 1) = ENNReal.ofReal (curveLen ρ) := by
        rw [eVariationOn_Icc_add_Icc (γ₀ : I → X) t₀.2.1 ht₀_mem.2.le,
          eVariationOn_Icc_add_Icc (γ₀ : I → X) (t₀.2.1.trans ht₀_mem.2.le) k₀.2.2,
          huniv, hvar_eq]
      have hpos : 0 < eVariationOn (γ₀ : I → X) (Icc t₀ k₀) := by
        have hne : γ₀ t₀ ≠ γ₀ k₀ := fun e ↦ hk₀S (by simpa [S, ← e] using ht₀_mem.1)
        exact (edist_pos.mpr hne).trans_le (eVariationOn.edist_le (γ₀ : I → X)
          (left_mem_Icc.mpr ht₀_mem.2.le) (right_mem_Icc.mpr ht₀_mem.2.le))
      have hle_sum : ENNReal.ofReal (curveLen ρ) + eVariationOn (γ₀ : I → X) (Icc t₀ k₀) ≤
          ENNReal.ofReal (curveLen ρ) := by
        calc ENNReal.ofReal (curveLen ρ) + eVariationOn (γ₀ : I → X) (Icc t₀ k₀)
            ≤ eVariationOn (γ₀ : I → X) (Icc 0 t₀) + eVariationOn (γ₀ : I → X) (Icc t₀ k₀) :=
                add_le_add hμ_le le_rfl
          _ ≤ eVariationOn (γ₀ : I → X) (Icc 0 t₀) + eVariationOn (γ₀ : I → X) (Icc t₀ k₀) +
                eVariationOn (γ₀ : I → X) (Icc k₀ 1) := le_add_of_nonneg_right zero_le
          _ = ENNReal.ofReal (curveLen ρ) := hsplit
      exact absurd ((ENNReal.add_le_add_iff_left htop).mp
        (hle_sum.trans_eq (add_zero _).symm)) (not_le_of_gt hpos)
    · obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := hT₁_cpt.exists_isLeast hT₁_ne
      have hP_sub : Set.range ρ ⊆ γ₀ '' Icc t₁ 1 := by
        rintro _ ⟨s, rfl⟩
        obtain ⟨t, ht⟩ := hsub_PR (Set.mem_range_self s)
        have htS : t ∈ S := by change γ₀ t ∈ Set.range ρ; rw [ht]; exact Set.mem_range_self s
        rcases (hS_cov ▸ htS) with h0 | h1
        · exact (hT₀_ne ⟨t, h0⟩).elim
        · exact ⟨t, ⟨ht₁_min h1, t.2.2⟩, ht⟩
      have hμ_le : ENNReal.ofReal (curveLen ρ) ≤ eVariationOn (γ₀ : I → X) (Icc t₁ 1) :=
        (hμρ ▸ measure_mono hP_sub).trans (eVariationOn.hausdorffMeasure_image_le _ _)
      have hsplit : eVariationOn (γ₀ : I → X) (Icc 0 k₀) + eVariationOn (γ₀ : I → X) (Icc k₀ t₁) +
          eVariationOn (γ₀ : I → X) (Icc t₁ 1) = ENNReal.ofReal (curveLen ρ) := by
        rw [eVariationOn_Icc_add_Icc (γ₀ : I → X) k₀.2.1 ht₁_mem.2.le,
          eVariationOn_Icc_add_Icc (γ₀ : I → X) (k₀.2.1.trans ht₁_mem.2.le) t₁.2.2,
          huniv, hvar_eq]
      have hpos : 0 < eVariationOn (γ₀ : I → X) (Icc k₀ t₁) := by
        have hne : γ₀ k₀ ≠ γ₀ t₁ := fun e ↦ hk₀S (by simpa [S, e] using ht₁_mem.1)
        exact (edist_pos.mpr hne).trans_le (eVariationOn.edist_le (γ₀ : I → X)
          (left_mem_Icc.mpr ht₁_mem.2.le) (right_mem_Icc.mpr ht₁_mem.2.le))
      have hle_sum : ENNReal.ofReal (curveLen ρ) + eVariationOn (γ₀ : I → X) (Icc k₀ t₁) ≤
          ENNReal.ofReal (curveLen ρ) := by
        calc ENNReal.ofReal (curveLen ρ) + eVariationOn (γ₀ : I → X) (Icc k₀ t₁)
            ≤ eVariationOn (γ₀ : I → X) (Icc t₁ 1) + eVariationOn (γ₀ : I → X) (Icc k₀ t₁) :=
                add_le_add hμ_le le_rfl
          _ = eVariationOn (γ₀ : I → X) (Icc k₀ t₁) + eVariationOn (γ₀ : I → X) (Icc t₁ 1) :=
                add_comm _ _
          _ ≤ eVariationOn (γ₀ : I → X) (Icc 0 k₀) +
                (eVariationOn (γ₀ : I → X) (Icc k₀ t₁) + eVariationOn (γ₀ : I → X) (Icc t₁ 1)) :=
                le_add_of_nonneg_left zero_le
          _ = ENNReal.ofReal (curveLen ρ) := by rw [← add_assoc]; exact hsplit
      exact absurd ((ENNReal.add_le_add_iff_left htop).mp
        (hle_sum.trans_eq (add_zero _).symm)) (not_le_of_gt hpos)
    · obtain ⟨t, ht⟩ := hS_ne
      rcases (hS_cov ▸ ht) with h0 | h1
      · exact hT₀_ne ⟨t, h0⟩
      · exact hT₁_ne ⟨t, h1⟩
  let e := homeomorphRangeOfCompactT2 ρ.continuous hρ_inj
  let ψ : C(I, I) :=
    ⟨fun t ↦ e.symm ⟨γ₀ t, hrange ▸ Set.mem_range_self t⟩,
      e.continuous_symm.comp (γ₀.continuous.subtype_mk _)⟩
  have hcomp : γ₀ = ρ.comp ψ := by
    ext t
    have he := congrArg Subtype.val
      (e.apply_symm_apply ⟨γ₀ t, hrange ▸ Set.mem_range_self t⟩)
    rw [homeomorphRangeOfCompactT2_apply] at he
    exact he.symm
  have hsurj : Surjective ψ := by
    intro s
    obtain ⟨t, ht⟩ := hrange.symm ▸ Set.mem_range_self s
    exact ⟨t, hρ_inj (by simpa [← ht] using (congrArg (fun f : C(I, X) ↦ f t) hcomp).symm)⟩
  have hmono : Monotone ψ ∨ Antitone ψ := by
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨a, b, c, hab, hbc, hpat⟩ := exists_three_nonmonotone hnot.1 hnot.2
    have huv : ∃ u₀ v₀ : I, u₀ < v₀ ∧ Icc u₀ v₀ ⊆ uIcc (ψ a) (ψ b) ∩ uIcc (ψ b) (ψ c) := by
      rcases hpat with ⟨ha, hc⟩ | ⟨ha, hc⟩
      · refine ⟨max (ψ a) (ψ c), ψ b, max_lt ha hc, fun w hw ↦ ⟨?_, ?_⟩⟩
        · rw [uIcc_of_le ha.le]; exact ⟨(le_max_left _ _).trans hw.1, hw.2⟩
        · rw [uIcc_comm, uIcc_of_le hc.le]; exact ⟨(le_max_right _ _).trans hw.1, hw.2⟩
      · refine ⟨ψ b, min (ψ a) (ψ c), lt_min ha hc, fun w hw ↦ ⟨?_, ?_⟩⟩
        · rw [uIcc_comm, uIcc_of_le ha.le]; exact ⟨hw.1, hw.2.trans (min_le_left _ _)⟩
        · rw [uIcc_of_le hc.le]; exact ⟨hw.1, hw.2.trans (min_le_right _ _)⟩
    obtain ⟨u₀, v₀, huv_lt, huv_sub⟩ := huv
    let S₁ := γ₀ '' Icc 0 a
    let S₂ := γ₀ '' Icc a b
    let S₃ := γ₀ '' Icc b c
    let S₄ := γ₀ '' Icc c 1
    have hcov : Set.range ρ ⊆ S₁ ∪ (S₂ ∪ S₃) ∪ S₄ := by
      intro y hy
      obtain ⟨u, rfl⟩ := hrange ▸ hy
      rcases le_or_gt u a with h1 | h1
      · exact .inl (.inl ⟨u, ⟨u.2.1, h1⟩, rfl⟩)
      rcases le_or_gt u b with h2 | h2
      · exact .inl (.inr (.inl ⟨u, ⟨h1.le, h2⟩, rfl⟩))
      rcases le_or_gt u c with h3 | h3
      · exact .inl (.inr (.inr ⟨u, ⟨h2.le, h3⟩, rfl⟩))
      · exact .inr ⟨u, ⟨h3.le, u.2.2⟩, rfl⟩
    have hB_sub : ρ '' Icc u₀ v₀ ⊆ S₂ ∩ S₃ := by
      rintro _ ⟨w, hw, rfl⟩
      have h12 := huv_sub hw
      have iv {x y : I} (hxy : x ≤ y) (hmem : w ∈ uIcc (ψ x) (ψ y)) : ρ w ∈ γ₀ '' Icc x y := by
        obtain ⟨s, hs, e_s⟩ := intermediate_value_uIcc ψ.continuous.continuousOn hmem
        refine ⟨s, uIcc_of_le hxy ▸ hs, ?_⟩
        have hcomp_s := congrArg (fun f : C(I, X) ↦ f s) hcomp
        dsimp at hcomp_s
        rw [hcomp_s, e_s]
      exact ⟨iv hab.le h12.1, iv hbc.le h12.2⟩
    have huniv : Icc (0 : I) 1 = Set.univ := eq_univ_iff_forall.mpr fun x ↦ x.2
    have hsum_le : μH[1] (Set.range ρ) + μH[1] (ρ '' Icc u₀ v₀) ≤ μH[1] (Set.range ρ) := by
      refine ((add_le_add (measure_mono hcov) (measure_mono hB_sub)).trans
        (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
          le_rfl)).trans ?_
      rw [show μH[1] S₁ + μH[1] (S₂ ∪ S₃) + μH[1] S₄ + μH[1] (S₂ ∩ S₃) =
          μH[1] S₁ + (μH[1] (S₂ ∪ S₃) + μH[1] (S₂ ∩ S₃)) + μH[1] S₄ by abel,
        measure_union_add_inter S₂ (isCompact_Icc.image γ₀.continuous).isClosed.measurableSet]
      refine (add_le_add (add_le_add (eVariationOn.hausdorffMeasure_image_le _ _)
        (add_le_add (eVariationOn.hausdorffMeasure_image_le _ _)
          (eVariationOn.hausdorffMeasure_image_le _ _)))
        (eVariationOn.hausdorffMeasure_image_le _ _)).trans_eq ?_
      rw [eVariationOn_Icc_add_Icc (γ₀ : I → X) hab.le hbc.le,
        eVariationOn_Icc_add_Icc (γ₀ : I → X) a.2.1 (hab.le.trans hbc.le),
        eVariationOn_Icc_add_Icc (γ₀ : I → X) (a.2.1.trans (hab.le.trans hbc.le)) c.2.2,
        huniv, hvar_eq, hμρ]
    have hBz : μH[1] (ρ '' Icc u₀ v₀) = 0 := le_antisymm ((ENNReal.add_le_add_iff_left
      (hμρ ▸ ENNReal.ofReal_ne_top)).mp (hsum_le.trans_eq (add_zero _).symm)) zero_le
    exact huv_lt.ne (hρ_inj (edist_eq_zero.mp <| le_antisymm (hBz ▸
      (isPreconnected_Icc.image ρ ρ.continuous.continuousOn).edist_le_hausdorffMeasure
        (mem_image_of_mem ρ (left_mem_Icc.mpr huv_lt.le))
        (mem_image_of_mem ρ (right_mem_Icc.mpr huv_lt.le))) zero_le))
  exact ⟨hrange, hvar_eq, ψ, hmono, hsurj, hcomp⟩

end RangeAndMonotonicity

section SeriationConsistency

private lemma isACCurve_reverse_comp {φ : C(I, I)} (hφ : IsACCurve φ) :
    IsACCurve ((⟨unitInterval.symm, unitInterval.continuous_symm⟩ : C(I, I)).comp φ) := by
  let g : C(I, I) := (⟨unitInterval.symm, unitInterval.continuous_symm⟩ : C(I, I)).comp φ
  rw [isACCurve_iff]
  have hval : AbsolutelyContinuousOnInterval
      (IccExtend zero_le_one (fun t : I ↦ (φ t : ℝ))) 0 1 :=
    LipschitzWith.comp_absolutelyContinuousOnInterval (K := 1) (f := (Subtype.val : I → ℝ))
      (fun _ _ ↦ by simp [Subtype.edist_eq]) ((isACCurve_iff φ).mp hφ)
  have hrev : LipschitzWith 1 (fun x : ℝ ↦ 1 - x) := fun x y ↦ by
    simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq, sub_sub_sub_cancel_left,
      abs_sub_comm]
    exact le_rfl
  have hsub : AbsolutelyContinuousOnInterval
      (fun x : ℝ ↦ 1 - IccExtend zero_le_one (fun t : I ↦ (φ t : ℝ)) x) 0 1 :=
    hrev.comp_absolutelyContinuousOnInterval hval
  refine isometry_subtype_coe.absolutelyContinuousOnInterval_comp_iff.mp ?_
  refine hsub.congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp only [Function.comp_apply, IccExtend_of_mem zero_le_one _ hx, ContinuousMap.coe_mk,
    ContinuousMap.comp_apply, unitInterval.coe_symm_eq]

/-- Consistency of constant-speed principal curves for 1D pushforward along any uniformly
convergent subsequence (`thm:seriation-consistency`, convergence branch). -/
theorem seriation_consistency_of_tendsto {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ρ : C(I, X)} (hρ : IsACCurve ρ) (hρ_inj : Injective ρ)
    {β : ℕ → ℝ} (hβ_pos : ∀ n, 0 < β n) (hβ_lim : Tendsto β atTop (𝓝 0))
    {γ_star : ℕ → C(I, X)} (hmin : ∀ n, IsPPCMinimizer (curvePushforward ρ) (β n) (γ_star n))
    (hcs : ∀ n, HasConstSpeed (γ_star n)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {γ₀ : C(I, X)}
    (hlim : Tendsto (γ_star ∘ φ) atTop (𝓝 γ₀)) :
    HasConstSpeed γ₀ ∧
      Tendsto (fun k ↦ curveLen (γ_star (φ k))) atTop (𝓝 (curveLen ρ)) ∧
      (γ₀ = constSpeedReparam ρ ∨ γ₀ = reverseCurve (constSpeedReparam ρ)) ∧
      (∃ ψ : C(I, I), Bijective ψ ∧ (StrictMono ψ ∨ StrictAnti ψ) ∧ γ₀ = ρ.comp ψ) ∧
      (∃ χ : C(I, I), Bijective χ ∧ IsACCurve χ ∧ (StrictMono χ ∨ StrictAnti χ) ∧
        ρ = γ₀.comp χ) := by
  have hbd : ∀ n, curveLen (γ_star n) ≤ curveLen ρ ∧
      ppcFit (curvePushforward ρ) (γ_star n) ≤ β n * curveLen ρ :=
    fun n ↦ curveLen_le_of_isPPCMinimizer_curvePushforward (hβ_pos n) hρ (hmin n)
  have hLip (n : ℕ) : LipschitzWith (curveLen ρ).toNNReal (γ_star n) :=
    (hcs n).lipschitzWith.weaken (Real.toNNReal_le_toNNReal (hbd n).1)
  have hLip₀ : LipschitzWith (curveLen ρ).toNNReal γ₀ := fun s t ↦ le_of_tendsto
    ((tendsto_eval_pt hlim s).edist (tendsto_eval_pt hlim t))
    (Eventually.of_forall fun k ↦ hLip (φ k) s t)
  have hac₀ : IsACCurve γ₀ := isACCurve_of_lipschitzWith hLip₀
  have hlen₀_le : curveLen γ₀ ≤ curveLen ρ :=
    (curveLen_le_lipschitz hLip₀).trans (Real.coe_toNNReal _ (curveLen_nonneg ρ)).le
  have hvar₀ : eVariationOn (γ₀ : I → X) Set.univ ≤ ENNReal.ofReal (curveLen ρ) := by
    rw [← curveLength_def, ← ofReal_curveLen_eq_curveLength hac₀]
    exact ENNReal.ofReal_le_ofReal hlen₀_le
  have hfit_lim : Tendsto (fun k ↦ ppcFit (curvePushforward ρ) (γ_star (φ k))) atTop
      (𝓝 (ppcFit (curvePushforward ρ) γ₀)) :=
    ppcFit_tendsto tendsto_const_nhds hlim
  have hfit_zero_lim : Tendsto (fun k ↦ ppcFit (curvePushforward ρ) (γ_star (φ k))) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k ↦ ppcFit_nonneg _ _) (fun k ↦ (hbd (φ k)).2)
    simpa using (hβ_lim.comp hφ.tendsto_atTop).mul_const (curveLen ρ)
  have hfit_zero : ppcFit (curvePushforward ρ) γ₀ = 0 :=
    tendsto_nhds_unique hfit_lim hfit_zero_lim
  have hint_zero : ∫ t : I, Metric.infDist (ρ t) (Set.range γ₀) ^ 2 ∂(volume : Measure I) = 0 :=
    (ppcFit_curvePushforward_eq ρ γ₀).symm.trans hfit_zero
  obtain ⟨hrange, hvar_eq, ψ, _, hψ_surj, hcomp_ψ⟩ :=
    range_eq_of_curveLen_le_and_fit_zero hρ hρ_inj hvar₀ hint_zero
  have hlen₀_eq : curveLen γ₀ = curveLen ρ := by
    rw [curveLen_def, curveLength_def, hvar_eq, ENNReal.toReal_ofReal (curveLen_nonneg ρ)]
  have hlen_lim : Tendsto (fun k ↦ curveLen (γ_star (φ k))) atTop (𝓝 (curveLen ρ)) := by
    have hac_φ : ∀ k, IsACCurve (γ_star (φ k)) := fun k ↦ (hcs (φ k)).isACCurve
    have hbdd_up : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ curveLen (γ_star (φ k))) :=
      ⟨curveLen ρ, eventually_map.mpr (Eventually.of_forall fun k ↦ (hbd (φ k)).1)⟩
    have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ curveLen (γ_star (φ k))) :=
      ⟨0, eventually_map.mpr (Eventually.of_forall fun k ↦ curveLen_nonneg _)⟩
    have hlsc : curveLen ρ ≤ liminf (fun k ↦ curveLen (γ_star (φ k))) atTop :=
      hlen₀_eq ▸ curveLen_lsc (γ_star ∘ φ) γ₀ hac_φ hac₀ hlim hbdd_up.isCoboundedUnder_ge
    have hsup : limsup (fun k ↦ curveLen (γ_star (φ k))) atTop ≤ curveLen ρ :=
      limsup_le_of_le hbdd_ge.isCoboundedUnder_le (Eventually.of_forall fun k ↦ (hbd (φ k)).1)
    exact tendsto_of_le_liminf_of_limsup_le hlsc hsup hbdd_up
  have hcs₀ : HasConstSpeed γ₀ :=
    hasConstSpeed_of_tendsto_of_tendsto_curveLen (γ_star ∘ φ) γ₀ (fun k ↦ hcs (φ k))
      (tendsto_eval_pt hlim) (hlen₀_eq ▸ hlen_lim)
  obtain ⟨_, hinj_iff, hform⟩ := arclen_most_efficient hρ hρ_inj hcs₀ hrange
  have hγ₀_inj : Injective γ₀ := hinj_iff.mp hlen₀_eq
  have hγ₀_eq : γ₀ = constSpeedReparam ρ ∨ γ₀ = reverseCurve (constSpeedReparam ρ) :=
    hform hlen₀_eq
  have hψ_inj : Injective ψ := fun a b hab ↦ hγ₀_inj <| by
    have h1 := congrArg (fun f : C(I, X) ↦ f a) hcomp_ψ
    have h2 := congrArg (fun f : C(I, X) ↦ f b) hcomp_ψ
    dsimp at h1 h2
    rw [h1, h2, hab]
  have hψ_ord : StrictMono ψ ∨ StrictAnti ψ :=
    strictMono_or_strictAnti_of_continuous_inj ψ.continuous hψ_inj
  obtain ⟨χ₀, _, hχ₀_mono, hχ₀_ac, hχ₀_0, hχ₀_1, _, _, hcomp_χ₀, rfl⟩ :=
    const_speed_reparam hρ
  have hχ₀_inj : Injective χ₀ := fun a b hab ↦ hρ_inj <| by
    rw [hcomp_χ₀ a, hcomp_χ₀ b, hab]
  have hχ₀_sm : StrictMono χ₀ := hχ₀_mono.strictMono_of_injective hχ₀_inj
  have hχ₀_surj : Surjective χ₀ := by
    intro s
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1)
      χ₀.continuous.continuousOn (by rw [hχ₀_0, hχ₀_1]; exact s.2)
    exact ⟨t, ht⟩
  have hχ_exists : ∃ χ : C(I, I),
      Bijective χ ∧ IsACCurve χ ∧ (StrictMono χ ∨ StrictAnti χ) ∧ ρ = γ₀.comp χ := by
    rcases hγ₀_eq with rfl | rfl
    · refine ⟨χ₀, ⟨hχ₀_inj, hχ₀_surj⟩, hχ₀_ac, .inl hχ₀_sm, ?_⟩
      ext t
      exact hcomp_χ₀ t
    · let χ : C(I, I) := (⟨unitInterval.symm, unitInterval.continuous_symm⟩ : C(I, I)).comp χ₀
      have hχ_inj : Injective χ := unitInterval.symm_bijective.1.comp hχ₀_inj
      have hχ_surj : Surjective χ := unitInterval.symm_bijective.2.comp hχ₀_surj
      have hχ_sa : StrictAnti χ := unitInterval.strictAnti_symm.comp_strictMono hχ₀_sm
      refine ⟨χ, ⟨hχ_inj, hχ_surj⟩, isACCurve_reverse_comp hχ₀_ac, .inr hχ_sa, ?_⟩
      ext t
      simp [χ, reverseCurve_apply, hcomp_χ₀ t]
  exact ⟨hcs₀, hlen_lim, hγ₀_eq, ⟨ψ, ⟨hψ_inj, hψ_surj⟩, hψ_ord, hcomp_ψ⟩, hχ_exists⟩

/-- Subsequential consistency of constant-speed principal curves for 1D pushforward
(`thm:seriation-consistency`). -/
theorem seriation_consistency_subseq {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ρ : C(I, X)} (hρ : IsACCurve ρ) (hρ_inj : Injective ρ)
    {β : ℕ → ℝ} (hβ_pos : ∀ n, 0 < β n) (hβ_lim : Tendsto β atTop (𝓝 0))
    {γ_star : ℕ → C(I, X)} (hmin : ∀ n, IsPPCMinimizer (curvePushforward ρ) (β n) (γ_star n))
    (hcs : ∀ n, HasConstSpeed (γ_star n)) :
    ∃ (φ : ℕ → ℕ) (γ₀ : C(I, X)),
      StrictMono φ ∧ Tendsto (γ_star ∘ φ) atTop (𝓝 γ₀) ∧
      HasConstSpeed γ₀ ∧
      Tendsto (fun k ↦ curveLen (γ_star (φ k))) atTop (𝓝 (curveLen ρ)) ∧
      (γ₀ = constSpeedReparam ρ ∨ γ₀ = reverseCurve (constSpeedReparam ρ)) ∧
      (∃ ψ : C(I, I), Bijective ψ ∧ (StrictMono ψ ∨ StrictAnti ψ) ∧ γ₀ = ρ.comp ψ) ∧
      (∃ χ : C(I, I), Bijective χ ∧ IsACCurve χ ∧ (StrictMono χ ∨ StrictAnti χ) ∧
        ρ = γ₀.comp χ) := by
  have hbdd : BddAbove (Set.range (curveLen ∘ γ_star)) := by
    refine ⟨curveLen ρ, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (curveLen_le_of_isPPCMinimizer_curvePushforward (hβ_pos n) hρ (hmin n)).1
  obtain ⟨φ, γ₀, hφ, _, hlim, _⟩ := curveLen_compact_of_constSpeed_bdd γ_star hcs hbdd
  obtain ⟨hcs₀, hlen_lim, hγ₀_eq, hψ, hχ⟩ :=
    seriation_consistency_of_tendsto hρ hρ_inj hβ_pos hβ_lim hmin hcs hφ hlim
  exact ⟨φ, γ₀, hφ, hlim, hcs₀, hlen_lim, hγ₀_eq, hψ, hχ⟩

end SeriationConsistency

section ErratumCounterexamples

private lemma sqrt_lt_half {β : ℝ} (hβ4 : β < 1 / 4) : √β < 1 / 2 :=
  Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num; exact hβ4)

private lemma abs_max_zero_sub_max_zero (x y : ℝ) : |max 0 x - max 0 y| ≤ |x - y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · simp only [max_eq_right hx, max_eq_right hy, le_rfl]
  · simp only [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx]
    exact le_trans (by linarith) (le_abs_self _)
  · simp only [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy]
    exact le_trans (by linarith) (neg_le_abs _)
  · simp only [max_eq_left hx, max_eq_left hy, sub_self, abs_zero, abs_nonneg]

private lemma convex_combo_mem_I {β u : ℝ} (hβ0 : 0 < β) (hβ4 : β < 1 / 4)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : √β + (1 - 2 * √β) * u ∈ Icc (0 : ℝ) 1 := by
  have hs0 : 0 < √β := Real.sqrt_pos.mpr hβ0
  have hs2 : √β < 1 / 2 := sqrt_lt_half hβ4
  have h12 : 0 < 1 - 2 * √β := by linarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma integral_unitInterval_eq_intervalIntegral {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x : I, f x ∂(volume : Measure I)) = ∫ x in (0 : ℝ)..1, f x := by
  have hmap := unitInterval.measurePreserving_coe.map_eq
  have hint : ∫ y : ℝ, f y ∂((volume : Measure I).map ((↑) : I → ℝ)) =
      ∫ x : I, f x ∂(volume : Measure I) :=
    integral_map measurable_subtype_coe.aemeasurable
      (hmap.symm ▸ hf.aestronglyMeasurable)
  rw [← hint, hmap, show (I : Set ℝ) = Icc 0 1 from rfl, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma intervalIntegral_max_sub_sq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ x in (0 : ℝ)..1, (max (a - x) 0) ^ 2 = a ^ 3 / 3 := by
  have hcont : Continuous (fun x : ℝ ↦ (max (a - x) 0) ^ 2) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a 1)]
  have h1 : ∫ x in (0 : ℝ)..a, (max (a - x) 0) ^ 2 = ∫ x in (0 : ℝ)..a, (a - x) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le ha0] at hx
    rw [max_eq_left (sub_nonneg.mpr hx.2)]
  have h2 : ∫ x in a..1, (max (a - x) 0) ^ 2 = ∫ _ in a..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le ha1] at hx
    rw [max_eq_right (sub_nonpos.mpr hx.1), sq_eq_zero_iff]
  have hftc : ∫ x in (0 : ℝ)..a, (a - x) ^ 2 = a ^ 3 / 3 := by
    have hd : ∀ x ∈ uIcc 0 a,
        HasDerivAt (fun t : ℝ ↦ -(a - t) ^ 3 / 3) ((a - x) ^ 2) x := by
      intro x _
      have h := ((hasDerivAt_id x).const_sub a).fun_pow 3
      convert (h.neg.div_const 3) using 1
      · ext t; simp
      · norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦ (a - x) ^ 2).intervalIntegrable 0 a)]
    ring
  rw [h1, h2, hftc, intervalIntegral.integral_zero, add_zero]

private lemma intervalIntegral_sub_max_sq {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∫ x in (0 : ℝ)..1, (max (x - b) 0) ^ 2 = (1 - b) ^ 3 / 3 := by
  have hcont : Continuous (fun x : ℝ ↦ (max (x - b) 0) ^ 2) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 b) (hcont.intervalIntegrable b 1)]
  have h1 : ∫ x in (0 : ℝ)..b, (max (x - b) 0) ^ 2 = ∫ _ in (0 : ℝ)..b, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hb0] at hx
    rw [max_eq_right (sub_nonpos.mpr hx.2), sq_eq_zero_iff]
  have h2 : ∫ x in b..1, (max (x - b) 0) ^ 2 = ∫ x in b..1, (x - b) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hb1] at hx
    rw [max_eq_left (sub_nonneg.mpr hx.1)]
  have hftc : ∫ x in b..1, (x - b) ^ 2 = (1 - b) ^ 3 / 3 := by
    have hd : ∀ x ∈ uIcc b 1,
        HasDerivAt (fun t : ℝ ↦ (t - b) ^ 3 / 3) ((x - b) ^ 2) x := by
      intro x _
      have h := ((hasDerivAt_id x).sub_const b).fun_pow 3
      convert (h.div_const 3) using 1
      · ext t; simp
      · norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - b) ^ 2).intervalIntegrable b 1)]
    ring
  rw [h1, h2, hftc, intervalIntegral.integral_zero, zero_add]

private lemma ppcFit_id_eq_coe (η : C(I, I)) :
    ppcFit (curvePushforward (ContinuousMap.id I)) η =
      ∫ x : I, Metric.infDist x (Set.range η) ^ 2 ∂(volume : Measure I) := by
  rw [ppcFit_curvePushforward_eq]
  rfl

private lemma curveLen_eq_of_monotone (γ : C(I, I)) (hγ : Monotone γ) :
    curveLen γ = (γ 1 : ℝ) - (γ 0 : ℝ) := by
  let f : ℝ → ℝ := IccExtend zero_le_one (fun t : I ↦ (γ t : ℝ))
  have hf_mono : MonotoneOn f (Icc 0 1) := fun x hx y hy hxy ↦ by
    simpa [f, IccExtend_of_mem zero_le_one _ hx, IccExtend_of_mem zero_le_one _ hy] using
      Subtype.coe_le_coe.mpr (hγ (Subtype.mk_le_mk.mpr hxy))
  have hvar_eq : curveLength (γ : I → I) = eVariationOn f (Icc 0 1) := by
    rw [← isometry_subtype_coe.curveLength_comp (γ : I → I), ← eVariationOn_IccExtend]
    rfl
  have hmon_var := hf_mono.eVariationOn_eq (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  rw [inter_self] at hmon_var
  have hf0 : f 0 = (γ 0 : ℝ) := IccExtend_of_mem zero_le_one _ (left_mem_Icc.mpr zero_le_one)
  have hf1 : f 1 = (γ 1 : ℝ) := IccExtend_of_mem zero_le_one _ (right_mem_Icc.mpr zero_le_one)
  rw [curveLen_def, hvar_eq, hmon_var, hf0, hf1]
  exact ENNReal.toReal_ofReal (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (hγ zero_le_one)))

private lemma ppc_id_lower_bound {β : ℝ} (hβ0 : 0 < β) {η : C(I, I)} (hη : IsACCurve η) :
    (2 / 3 : ℝ) * β * √β + β * (1 - 2 * √β) ≤
      ppc (curvePushforward (ContinuousMap.id I)) β η := by
  obtain ⟨t_min, _, ht_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_subtype_val.comp η.continuous).continuousOn
  obtain ⟨t_max, _, ht_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_subtype_val.comp η.continuous).continuousOn
  let a : ℝ := η t_min
  let b : ℝ := η t_max
  have ha0 : 0 ≤ a := (η t_min).2.1
  have hb1 : b ≤ 1 := (η t_max).2.2
  have hab : a ≤ b := ht_min (Set.mem_univ t_max)
  have hlen : b - a ≤ curveLen η := by
    have hdist : b - a ≤ dist (η t_max) (η t_min) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      exact le_abs_self _
    exact hdist.trans (dist_le_curveLen hη t_max t_min)
  have hpt : ∀ x : I, (max (a - (x : ℝ)) 0) ^ 2 + (max ((x : ℝ) - b) 0) ^ 2 ≤
      Metric.infDist x (Set.range η) ^ 2 := by
    intro x
    rcases le_or_gt (x : ℝ) a with hxa | hxa
    · have hxb : (x : ℝ) - b ≤ 0 := by linarith
      rw [max_eq_right hxb, zero_pow two_ne_zero, add_zero, max_eq_left (sub_nonneg.mpr hxa)]
      have hinf : a - (x : ℝ) ≤ Metric.infDist x (Set.range η) := by
        refine (Metric.le_infDist (Set.range_nonempty η)).mpr ?_
        rintro _ ⟨t, rfl⟩
        rw [Subtype.dist_eq, Real.dist_eq]
        have hat : a ≤ (η t : ℝ) := ht_min (Set.mem_univ t)
        exact le_trans (by linarith) (neg_le_abs _)
      exact pow_le_pow_left₀ (sub_nonneg.mpr hxa) hinf 2
    · rw [max_eq_right (sub_nonpos.mpr hxa.le), zero_pow two_ne_zero, zero_add]
      rcases le_or_gt b (x : ℝ) with hbx | hbx
      · rw [max_eq_left (sub_nonneg.mpr hbx)]
        have hinf : (x : ℝ) - b ≤ Metric.infDist x (Set.range η) := by
          refine (Metric.le_infDist (Set.range_nonempty η)).mpr ?_
          rintro _ ⟨t, rfl⟩
          rw [Subtype.dist_eq, Real.dist_eq]
          have htb : (η t : ℝ) ≤ b := ht_max (Set.mem_univ t)
          exact le_trans (by linarith) (le_abs_self _)
        exact pow_le_pow_left₀ (sub_nonneg.mpr hbx) hinf 2
      · rw [max_eq_right (sub_nonpos.mpr hbx.le), zero_pow two_ne_zero]
        exact sq_nonneg _
  have hc1 : Continuous (fun x : ℝ ↦ (max (a - x) 0) ^ 2 + (max (x - b) 0) ^ 2) := by fun_prop
  have hint1 : Integrable (fun x : I ↦ (max (a - (x : ℝ)) 0) ^ 2 + (max ((x : ℝ) - b) 0) ^ 2)
      (volume : Measure I) :=
    (hc1.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun x : I ↦ Metric.infDist x (Set.range η) ^ 2)
      (volume : Measure I) :=
    ((Metric.continuous_infDist_pt (s := Set.range η)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfit_le : a ^ 3 / 3 + (1 - b) ^ 3 / 3 ≤
      ppcFit (curvePushforward (ContinuousMap.id I)) η := by
    rw [ppcFit_id_eq_coe]
    refine le_trans ?_ (integral_mono hint1 hint2 hpt)
    rw [integral_unitInterval_eq_intervalIntegral hc1,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ ↦ (max (a - x) 0) ^ 2).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun x : ℝ ↦ (max (x - b) 0) ^ 2).intervalIntegrable 0 1),
      intervalIntegral_max_sub_sq ha0 (hab.trans hb1),
      intervalIntegral_sub_max_sq (ha0.trans hab) hb1]
  have hcubic (u : ℝ) (hu : 0 ≤ u) : -(2 / 3 : ℝ) * β * √β ≤ u ^ 3 / 3 - β * u := by
    have hsq : √β ^ 2 = β := Real.sq_sqrt hβ0.le
    have hpos : 0 ≤ (u - √β) ^ 2 * (u + 2 * √β) / 3 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [Real.sqrt_nonneg β])) (by norm_num)
    have hid : u ^ 3 / 3 - β * u + (2 / 3 : ℝ) * β * √β =
        (u - √β) ^ 2 * (u + 2 * √β) / 3 := by
      calc u ^ 3 / 3 - β * u + (2 / 3 : ℝ) * β * √β
          = u ^ 3 / 3 - √β ^ 2 * u + (2 / 3 : ℝ) * √β ^ 2 * √β := by rw [hsq]
        _ = (u - √β) ^ 2 * (u + 2 * √β) / 3 := by ring
    linarith
  have h1 := hcubic a ha0
  have h2 := hcubic (1 - b) (sub_nonneg.mpr hb1)
  rw [ppc_def]
  have hmul : β * (b - a) ≤ β * curveLen η := mul_le_mul_of_nonneg_left hlen hβ0.le
  linarith

private lemma isPPCMinimizer_unitInterval_id_of_monotone {β : ℝ} (hβ0 : 0 < β) (hβ4 : β < 1 / 4)
    {γ : C(I, I)} (hγ_ac : IsACCurve γ) (hγ_mono : Monotone γ)
    (hγ0 : (γ 0 : ℝ) = √β) (hγ1 : (γ 1 : ℝ) = 1 - √β) :
    IsPPCMinimizer (curvePushforward (ContinuousMap.id I)) β γ := by
  rw [isPPCMinimizer_iff]
  refine ⟨hγ_ac, fun η hη ↦ ?_⟩
  have hs0 : 0 ≤ √β := Real.sqrt_nonneg β
  have hs2 : √β < 1 / 2 := sqrt_lt_half hβ4
  have hpt : ∀ x : I, Metric.infDist x (Set.range γ) ^ 2 =
      (max (√β - (x : ℝ)) 0) ^ 2 + (max ((x : ℝ) - (1 - √β)) 0) ^ 2 := by
    intro x
    rcases le_or_gt (x : ℝ) √β with hx0 | hx0
    · have hx1 : (x : ℝ) - (1 - √β) ≤ 0 := by linarith
      rw [max_eq_right hx1, zero_pow two_ne_zero, add_zero, max_eq_left (sub_nonneg.mpr hx0)]
      have heq : Metric.infDist x (Set.range γ) = √β - (x : ℝ) := by
        refine le_antisymm ?_ ?_
        · refine (Metric.infDist_le_dist_of_mem (Set.mem_range_self 0)).trans_eq ?_
          rw [Subtype.dist_eq, Real.dist_eq, hγ0, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr hx0)]
        · refine (Metric.le_infDist (Set.range_nonempty γ)).mpr ?_
          rintro _ ⟨t, rfl⟩
          rw [Subtype.dist_eq, Real.dist_eq]
          have hgt : √β ≤ (γ t : ℝ) := hγ0 ▸ Subtype.coe_le_coe.mpr (hγ_mono t.2.1)
          exact le_trans (by linarith) (neg_le_abs _)
      rw [heq]
    · rw [max_eq_right (sub_nonpos.mpr hx0.le), zero_pow two_ne_zero, zero_add]
      rcases le_or_gt (1 - √β) (x : ℝ) with hx1 | hx1
      · rw [max_eq_left (sub_nonneg.mpr hx1)]
        have heq : Metric.infDist x (Set.range γ) = (x : ℝ) - (1 - √β) := by
          refine le_antisymm ?_ ?_
          · refine (Metric.infDist_le_dist_of_mem (Set.mem_range_self 1)).trans_eq ?_
            rw [Subtype.dist_eq, Real.dist_eq, hγ1, abs_of_nonneg (sub_nonneg.mpr hx1)]
          · refine (Metric.le_infDist (Set.range_nonempty γ)).mpr ?_
            rintro _ ⟨t, rfl⟩
            rw [Subtype.dist_eq, Real.dist_eq]
            have hlt : (γ t : ℝ) ≤ 1 - √β := hγ1 ▸ Subtype.coe_le_coe.mpr (hγ_mono t.2.2)
            exact le_trans (by linarith) (le_abs_self _)
        rw [heq]
      · rw [max_eq_right (sub_nonpos.mpr hx1.le), zero_pow two_ne_zero]
        have hxmem : x ∈ Set.range γ := by
          have hiv : x ∈ Icc (γ 0) (γ 1) :=
            ⟨Subtype.mk_le_mk.mpr (hγ0 ▸ hx0.le), Subtype.mk_le_mk.mpr (hγ1 ▸ hx1.le)⟩
          exact Set.image_subset_range _ _
            (intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1) γ.continuous.continuousOn hiv)
        rw [Metric.infDist_zero_of_mem hxmem, zero_pow two_ne_zero]
  have hc : Continuous (fun x : ℝ ↦ (max (√β - x) 0) ^ 2 + (max (x - (1 - √β)) 0) ^ 2) := by
    fun_prop
  have hfit_eq : ppcFit (curvePushforward (ContinuousMap.id I)) γ = (2 / 3 : ℝ) * β * √β := by
    rw [ppcFit_id_eq_coe, integral_congr_ae (Eventually.of_forall hpt),
      integral_unitInterval_eq_intervalIntegral hc,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ ↦ (max (√β - x) 0) ^ 2).intervalIntegrable 0 1)
        ((by fun_prop :
          Continuous fun x : ℝ ↦ (max (x - (1 - √β)) 0) ^ 2).intervalIntegrable 0 1),
      intervalIntegral_max_sub_sq hs0 (by linarith),
      intervalIntegral_sub_max_sq (by linarith) (by linarith)]
    have hsq : √β * √β = β := Real.mul_self_sqrt hβ0.le
    calc (√β) ^ 3 / 3 + (1 - (1 - √β)) ^ 3 / 3
        = 2 * ((√β * √β) * √β) / 3 := by ring
      _ = (2 / 3 : ℝ) * β * √β := by rw [hsq]; ring
  have hlen_eq : curveLen γ = 1 - 2 * √β := by
    rw [curveLen_eq_of_monotone γ hγ_mono, hγ0, hγ1]
    ring
  have hppc_eq : ppc (curvePushforward (ContinuousMap.id I)) β γ =
      (2 / 3 : ℝ) * β * √β + β * (1 - 2 * √β) := by
    rw [ppc_def, hfit_eq, hlen_eq]
  exact hppc_eq.symm ▸ ppc_id_lower_bound hβ0 hη

/-- Power-curve family `t ↦ √β + (1 - 2√β) t^{1/β}` used in Erratum #1. -/
noncomputable def γPow {β : ℝ} (hβ0 : 0 < β) (hβ4 : β < 1 / 4) : C(I, I) :=
  ⟨fun t ↦ ⟨√β + (1 - 2 * √β) * (t : ℝ) ^ (1 / β),
    convex_combo_mem_I hβ0 hβ4 (Real.rpow_nonneg t.2.1 _)
      (Real.rpow_le_one t.2.1 t.2.2 (by positivity))⟩,
    Continuous.subtype_mk
      (continuous_const.add (continuous_const.mul
        (continuous_subtype_val.rpow_const fun _ ↦ .inr (by positivity)))) _⟩

@[simp] theorem γPow_apply {β : ℝ} (hβ0 : 0 < β) (hβ4 : β < 1 / 4) (t : I) :
    ((γPow hβ0 hβ4 t : I) : ℝ) = √β + (1 - 2 * √β) * (t : ℝ) ^ (1 / β) := by
  rfl

private lemma isACCurve_γPow {β : ℝ} (hβ0 : 0 < β) (hβ4 : β < 1 / 4) :
    IsACCurve (γPow hβ0 hβ4) := by
  have hp : 1 ≤ 1 / β := (one_le_div hβ0).mpr (by linarith)
  have hLip_pow : LipschitzOnWith (1 / β).toNNReal (fun x : ℝ ↦ x ^ (1 / β)) (Icc 0 1) := by
    refine (convex_Icc 0 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x _ ↦ (Real.hasDerivAt_rpow_const (.inr hp)).hasDerivWithinAt) fun x hx ↦ ?_
    have hx_nn : 0 ≤ (1 / β) * x ^ (1 / β - 1) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hx.1 _)
    have hx_le : (1 / β) * x ^ (1 / β - 1) ≤ 1 / β := by
      simpa using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one hx.1 hx.2 (sub_nonneg.mpr hp)) (by positivity)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg hx_nn,
      Real.coe_toNNReal _ (by positivity)]
    exact hx_le
  have hs0 : 0 ≤ √β := Real.sqrt_nonneg β
  have hs2 : √β < 1 / 2 := sqrt_lt_half hβ4
  have hc_nn : 0 ≤ 1 - 2 * √β := by linarith
  have hc_le : 1 - 2 * √β ≤ 1 := by linarith
  have hLip : LipschitzWith (1 / β).toNNReal (γPow hβ0 hβ4) := by
    intro s t
    rw [edist_dist, edist_dist, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    have hsub : ((γPow hβ0 hβ4 s : I) : ℝ) - (γPow hβ0 hβ4 t : I) =
        (1 - 2 * √β) * ((s : ℝ) ^ (1 / β) - (t : ℝ) ^ (1 / β)) := by
      simp only [γPow_apply]
      ring
    have hpow : |(s : ℝ) ^ (1 / β) - (t : ℝ) ^ (1 / β)| ≤ (1 / β).toNNReal * |(s : ℝ) - t| := by
      simpa [Real.dist_eq] using hLip_pow.dist_le_mul (s : ℝ) s.2 (t : ℝ) t.2
    have hle : |((γPow hβ0 hβ4 s : I) : ℝ) - (γPow hβ0 hβ4 t : I)| ≤
        (1 / β).toNNReal * |(s : ℝ) - t| := by
      rw [hsub, abs_mul, abs_of_nonneg hc_nn]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc_le).trans hpow
    simpa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul (NNReal.coe_nonneg _)] using
      ENNReal.ofReal_le_ofReal hle
  exact isACCurve_of_lipschitzWith hLip

/-- Erratum #1 counterexample 1: without `HasConstSpeed`, minimizers for `β_n = 1/(n+5) → 0`
need not have any uniformly convergent subsequence. -/
theorem seriation_noConstSpeed_noSubseq_counterexample :
    ∃ (β : ℕ → ℝ) (γ_star : ℕ → C(I, I)),
      (∀ n, 0 < β n) ∧ Tendsto β atTop (𝓝 0) ∧
      (∀ n, IsPPCMinimizer (curvePushforward (ContinuousMap.id I)) (β n) (γ_star n)) ∧
      ¬ ∃ (φ : ℕ → ℕ) (γ₀ : C(I, I)), StrictMono φ ∧ Tendsto (γ_star ∘ φ) atTop (𝓝 γ₀) := by
  let β : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 5)
  have hβ0 (n : ℕ) : 0 < β n := by positivity
  have hβ4 (n : ℕ) : β n < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let γ_star : ℕ → C(I, I) := fun n ↦ γPow (hβ0 n) (hβ4 n)
  have hβ_lim : Tendsto β atTop (𝓝 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 5)).congr
      (fun n ↦ by dsimp [β]; push_cast; rfl)
  have hmin (n : ℕ) :
      IsPPCMinimizer (curvePushforward (ContinuousMap.id I)) (β n) (γ_star n) := by
    refine isPPCMinimizer_unitInterval_id_of_monotone (hβ0 n) (hβ4 n) (isACCurve_γPow _ _)
      (fun s t hst ↦ ?_) ?_ ?_
    · rw [← Subtype.coe_le_coe, γPow_apply, γPow_apply]
      have hs2 : √(β n) < 1 / 2 := sqrt_lt_half (hβ4 n)
      have hpow : (s : ℝ) ^ (1 / β n) ≤ (t : ℝ) ^ (1 / β n) :=
        Real.rpow_le_rpow s.2.1 (Subtype.coe_le_coe.mpr hst)
          (div_nonneg zero_le_one (hβ0 n).le)
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hpow (show 0 ≤ 1 - 2 * √(β n) by linarith))
    · simp [γ_star, γPow_apply, Real.zero_rpow (inv_ne_zero (hβ0 n).ne')]
    · simp [γ_star, γPow_apply]; ring
  refine ⟨β, γ_star, hβ0, hβ_lim, hmin, ?_⟩
  rintro ⟨φ, γ₀, hφ, hlim⟩
  have hsqrt_lim : Tendsto (fun n ↦ √(β n)) atTop (𝓝 0) := by
    simpa using hβ_lim.sqrt
  have h1 : γ₀ 1 = 1 := by
    have hval1 : Tendsto (fun k ↦ ((γ_star (φ k) 1 : I) : ℝ)) atTop (𝓝 1) := by
      have hseq : (fun k ↦ ((γ_star (φ k) 1 : I) : ℝ)) = fun k ↦ 1 - √(β (φ k)) := by
        ext k
        simp [γ_star, γPow_apply]
        ring
      rw [hseq]
      simpa using tendsto_const_nhds.sub (hsqrt_lim.comp hφ.tendsto_atTop)
    have hval2 : Tendsto (fun k ↦ ((γ_star (φ k) 1 : I) : ℝ)) atTop (𝓝 ((γ₀ 1 : I) : ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp (tendsto_eval_pt hlim 1)
    exact Subtype.ext (tendsto_nhds_unique hval2 hval1)
  have hlt1 (t : I) (ht : t < 1) : ((γ₀ t : I) : ℝ) = 0 := by
    have hpow : Tendsto (fun n : ℕ ↦ (t : ℝ) ^ (n + 5)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one t.2.1 ht).comp (tendsto_add_atTop_nat 5)
    have hrpow : ∀ n : ℕ, (t : ℝ) ^ (β n)⁻¹ = (t : ℝ) ^ (n + 5) := fun n ↦ by
      have he : (β n)⁻¹ = ((n + 5 : ℕ) : ℝ) := by simp [β]
      rw [he, Real.rpow_natCast]
    have hval1 : Tendsto (fun k ↦ ((γ_star (φ k) t : I) : ℝ)) atTop (𝓝 0) := by
      have hseq : (fun k ↦ ((γ_star (φ k) t : I) : ℝ)) =
          fun k ↦ √(β (φ k)) + (1 - 2 * √(β (φ k))) * (t : ℝ) ^ (φ k + 5) := by
        ext k
        simp only [γ_star, γPow_apply, one_div, hrpow]
      rw [hseq]
      simpa using (hsqrt_lim.comp hφ.tendsto_atTop).add
        ((tendsto_const_nhds.sub (tendsto_const_nhds.mul (hsqrt_lim.comp hφ.tendsto_atTop))).mul
          (hpow.comp hφ.tendsto_atTop))
    have hval2 : Tendsto (fun k ↦ ((γ_star (φ k) t : I) : ℝ)) atTop (𝓝 ((γ₀ t : I) : ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp (tendsto_eval_pt hlim t)
    exact tendsto_nhds_unique hval2 hval1
  let tk : ℕ → I := fun k ↦ ⟨1 - 1 / ((k : ℝ) + 2),
    sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)),
    sub_le_self _ (by positivity)⟩
  have htk_lt (k : ℕ) : tk k < 1 := by
    rw [← Subtype.coe_lt_coe]
    dsimp [tk]
    linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  have htk_lim : Tendsto tk atTop (𝓝 1) := by
    rw [tendsto_subtype_rng]
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 2)).congr
        (fun k ↦ by dsimp; push_cast; rfl)
    simpa [tk] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have h0_lim : Tendsto (fun k ↦ ((γ₀ (tk k) : I) : ℝ)) atTop (𝓝 0) := by
    simp_rw [fun k ↦ hlt1 (tk k) (htk_lt k)]
    exact tendsto_const_nhds
  have h1_lim : Tendsto (fun k ↦ ((γ₀ (tk k) : I) : ℝ)) atTop (𝓝 1) := by
    have h := (continuous_subtype_val.comp γ₀.continuous).continuousAt.tendsto.comp htk_lim
    change Tendsto (fun k ↦ ((γ₀ (tk k) : I) : ℝ)) atTop (𝓝 ((γ₀ 1 : I) : ℝ)) at h
    rwa [h1] at h
  exact zero_ne_one (tendsto_nhds_unique h0_lim h1_lim)

/-- Stalling curve `t ↦ √β + (1 - 2√β) max 0 (2t - 1)` used in Erratum #1. -/
noncomputable def γStall {β : ℝ} (hβ0 : 0 < β) (hβ4 : β < 1 / 4) : C(I, I) :=
  ⟨fun t ↦ ⟨√β + (1 - 2 * √β) * max 0 (2 * (t : ℝ) - 1),
    convex_combo_mem_I hβ0 hβ4 (le_max_left _ _) (max_le zero_le_one (by linarith [t.2.2]))⟩,
    by fun_prop⟩

@[simp] theorem γStall_apply {β : ℝ} (hβ0 : 0 < β) (hβ4 : β < 1 / 4) (t : I) :
    ((γStall hβ0 hβ4 t : I) : ℝ) = √β + (1 - 2 * √β) * max 0 (2 * (t : ℝ) - 1) := by
  rfl

/-- Limiting non-injective stalling curve `t ↦ max 0 (2t - 1)`. -/
noncomputable def γLim : C(I, I) :=
  ⟨fun t ↦ ⟨max 0 (2 * (t : ℝ) - 1), le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩,
    by fun_prop⟩

@[simp] theorem γLim_apply (t : I) : ((γLim t : I) : ℝ) = max 0 (2 * (t : ℝ) - 1) := by
  rfl

/-- Erratum #1 counterexample 2: without `HasConstSpeed`, uniformly convergent AC minimizers can
converge to a non-injective AC curve `γLim`. -/
theorem seriation_noConstSpeed_nonInj_counterexample :
    ∃ (β : ℕ → ℝ) (γ_star : ℕ → C(I, I)) (γ₀ : C(I, I)),
      (∀ n, 0 < β n) ∧ Tendsto β atTop (𝓝 0) ∧
      (∀ n, IsPPCMinimizer (curvePushforward (ContinuousMap.id I)) (β n) (γ_star n)) ∧
      Tendsto γ_star atTop (𝓝 γ₀) ∧ IsACCurve γ₀ ∧ ¬ Injective γ₀ := by
  let β : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 5)
  have hβ0 (n : ℕ) : 0 < β n := by positivity
  have hβ4 (n : ℕ) : β n < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let γ_star : ℕ → C(I, I) := fun n ↦ γStall (hβ0 n) (hβ4 n)
  have hβ_lim : Tendsto β atTop (𝓝 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 5)).congr
      (fun n ↦ by dsimp [β]; push_cast; rfl)
  have hLip_stall (n : ℕ) : LipschitzWith 2 (γ_star n) := by
    intro s t
    rw [edist_dist, edist_dist, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    have hs0 : 0 ≤ √(β n) := Real.sqrt_nonneg _
    have hs2 : √(β n) < 1 / 2 := sqrt_lt_half (hβ4 n)
    have hsub : ((γ_star n s : I) : ℝ) - (γ_star n t : I) =
        (1 - 2 * √(β n)) * (max 0 (2 * (s : ℝ) - 1) - max 0 (2 * (t : ℝ) - 1)) := by
      simp only [γ_star, γStall_apply]
      ring
    have hmax : |max 0 (2 * (s : ℝ) - 1) - max 0 (2 * (t : ℝ) - 1)| ≤ 2 * |(s : ℝ) - t| := by
      refine (abs_max_zero_sub_max_zero _ _).trans_eq ?_
      rw [show (2 * (s : ℝ) - 1) - (2 * (t : ℝ) - 1) = 2 * ((s : ℝ) - t) by ring, abs_mul,
        abs_of_nonneg zero_le_two]
    have hle : |((γ_star n s : I) : ℝ) - (γ_star n t : I)| ≤ (2 : ℝ≥0) * |(s : ℝ) - t| := by
      rw [hsub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * √(β n))]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hmax
    simpa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul zero_le_two] using
      ENNReal.ofReal_le_ofReal hle
  have hmin (n : ℕ) :
      IsPPCMinimizer (curvePushforward (ContinuousMap.id I)) (β n) (γ_star n) := by
    refine isPPCMinimizer_unitInterval_id_of_monotone (hβ0 n) (hβ4 n)
      (isACCurve_of_lipschitzWith (hLip_stall n)) (fun s t hst ↦ ?_) ?_ ?_
    · rw [← Subtype.coe_le_coe, γStall_apply, γStall_apply]
      have hs2 : √(β n) < 1 / 2 := sqrt_lt_half (hβ4 n)
      have hst' : (s : ℝ) ≤ t := Subtype.coe_le_coe.mpr hst
      gcongr
      linarith
    · simp [γ_star, γStall_apply]
    · simp [γ_star, γStall_apply]; ring
  have hlim : Tendsto γ_star atTop (𝓝 γLim) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsqrt : Tendsto (fun n ↦ √(β n)) atTop (𝓝 0) := by simpa using hβ_lim.sqrt
    filter_upwards [hsqrt.eventually (gt_mem_nhds hε)] with n hn
    rw [dist_comm, ContinuousMap.dist_lt_iff hε]
    intro t
    rw [Subtype.dist_eq, Real.dist_eq, γLim_apply, γStall_apply]
    have hrew : max 0 (2 * (t : ℝ) - 1) - (√(β n) + (1 - 2 * √(β n)) * max 0 (2 * (t : ℝ) - 1)) =
        √(β n) * (2 * max 0 (2 * (t : ℝ) - 1) - 1) := by ring
    have hbd : |2 * max 0 (2 * (t : ℝ) - 1) - 1| ≤ 1 := by
      have hm0 : 0 ≤ max 0 (2 * (t : ℝ) - 1) := le_max_left _ _
      have hm1 : max 0 (2 * (t : ℝ) - 1) ≤ 1 := max_le zero_le_one (by linarith [t.2.2])
      rw [abs_le]
      constructor <;> linarith
    rw [hrew, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hbd).trans_lt hn
  have hLip_lim : LipschitzWith 2 γLim := by
    intro s t
    rw [edist_dist, edist_dist, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
      γLim_apply, γLim_apply]
    have hle : |max 0 (2 * (s : ℝ) - 1) - max 0 (2 * (t : ℝ) - 1)| ≤
        (2 : ℝ≥0) * |(s : ℝ) - t| := by
      refine (abs_max_zero_sub_max_zero _ _).trans_eq ?_
      rw [show (2 * (s : ℝ) - 1) - (2 * (t : ℝ) - 1) = 2 * ((s : ℝ) - t) by ring, abs_mul,
        abs_of_nonneg zero_le_two]
      rfl
    simpa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul zero_le_two] using
      ENNReal.ofReal_le_ofReal hle
  have hnoninj : ¬ Injective γLim := by
    intro hinj
    let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have heq : γLim 0 = γLim half := by
      ext
      simp [γLim_apply, half]
    have h0h : (0 : I) = half := hinj heq
    have hval := congrArg Subtype.val h0h
    norm_num [half] at hval
  exact ⟨β, γ_star, γLim, hβ0, hβ_lim, hmin, hlim, isACCurve_of_lipschitzWith hLip_lim, hnoninj⟩

end ErratumCounterexamples

section PseudotimesAndKendall

/-- Consistency of projection pseudotimes up to global time reversal, holding unconditionally
without `HasConstSpeed` (`prop:pseudotimes-consistency`). -/
theorem pseudotimes_consistency_oriented {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ρ : C(I, X)} (hρ : IsACCurve ρ) (hρ_inj : Injective ρ)
    {β : ℕ → ℝ} (hβ_pos : ∀ j, 0 < β j) (hβ_lim : Tendsto β atTop (𝓝 0))
    {γ_star : ℕ → C(I, X)} (hmin : ∀ j, IsPPCMinimizer (curvePushforward ρ) (β j) (γ_star j))
    {γ₀ : C(I, X)} (hlim : Tendsto γ_star atTop (𝓝 γ₀)) {T : ℕ} {τ : Fin T → I}
    (hτ_inj : Injective τ) {τ_hat : ℕ → Fin T → I}
    (hproj : ∀ j i t, dist (ρ (τ i)) (γ_star j (τ_hat j i)) ≤ dist (ρ (τ i)) (γ_star j t)) :
    (∀ᶠ j in atTop, ∀ i i', τ i < τ i' ↔ τ_hat j i < τ_hat j i') ∨
      (∀ᶠ j in atTop, ∀ i i', τ i < τ i' ↔ τ_hat j i' < τ_hat j i) := by
  have hbd : ∀ j, curveLen (γ_star j) ≤ curveLen ρ ∧
      ppcFit (curvePushforward ρ) (γ_star j) ≤ β j * curveLen ρ :=
    fun j ↦ curveLen_le_of_isPPCMinimizer_curvePushforward (hβ_pos j) hρ (hmin j)
  have hlen_le_ev : ∀ᶠ j in atTop, curveLength (γ_star j : I → X) ≤ ENNReal.ofReal (curveLen ρ) :=
    Eventually.of_forall fun j ↦ by
      have hacj : IsACCurve (γ_star j) := ((isPPCMinimizer_iff _ _ _).mp (hmin j)).1
      rw [← ofReal_curveLen_eq_curveLength hacj]
      exact ENNReal.ofReal_le_ofReal (hbd j).1
  have hvar₀ : eVariationOn (γ₀ : I → X) Set.univ ≤ ENNReal.ofReal (curveLen ρ) := by
    rw [← curveLength_def]
    exact curveLength_le_of_tendsto_of_eventually_curveLength_le hlen_le_ev (tendsto_eval_pt hlim)
  have hfit_lim : Tendsto (fun j ↦ ppcFit (curvePushforward ρ) (γ_star j)) atTop
      (𝓝 (ppcFit (curvePushforward ρ) γ₀)) :=
    ppcFit_tendsto tendsto_const_nhds hlim
  have hfit_zero_lim : Tendsto (fun j ↦ ppcFit (curvePushforward ρ) (γ_star j)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun j ↦ ppcFit_nonneg _ _) (fun j ↦ (hbd j).2)
    simpa using hβ_lim.mul_const (curveLen ρ)
  have hint_zero : ∫ t : I, Metric.infDist (ρ t) (Set.range γ₀) ^ 2 ∂(volume : Measure I) = 0 :=
    (ppcFit_curvePushforward_eq ρ γ₀).symm.trans (tendsto_nhds_unique hfit_lim hfit_zero_lim)
  obtain ⟨hrange, _, ψ, hψ_ord, hψ_surj, hcomp_ψ⟩ :=
    range_eq_of_curveLen_le_and_fit_zero hρ hρ_inj hvar₀ hint_zero
  let e := homeomorphRangeOfCompactT2 ρ.continuous hρ_inj
  have hψ_tend (i : Fin T) : Tendsto (fun j ↦ ψ (τ_hat j i)) atTop (𝓝 (τ i)) := by
    obtain ⟨ti, hti⟩ := hψ_surj (τ i)
    have hγ₀_ti : γ₀ ti = ρ (τ i) := by
      have h := congrArg (fun f : C(I, X) ↦ f ti) hcomp_ψ
      dsimp at h
      rw [h, hti]
    have hdist_lim : Tendsto (fun j ↦ dist (γ_star j) γ₀) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hlim
    have hdist_pt : Tendsto (fun j ↦ dist (ρ (ψ (τ_hat j i))) (ρ (τ i))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hdist_lim.const_mul 2) (fun _ ↦ dist_nonneg) (fun j ↦ ?_)
      have hγ₀_eval : ρ (ψ (τ_hat j i)) = γ₀ (τ_hat j i) :=
        (congrArg (fun f : C(I, X) ↦ f (τ_hat j i)) hcomp_ψ).symm
      rw [hγ₀_eval]
      calc dist (γ₀ (τ_hat j i)) (ρ (τ i))
          ≤ dist (γ₀ (τ_hat j i)) (γ_star j (τ_hat j i)) +
              dist (γ_star j (τ_hat j i)) (ρ (τ i)) := dist_triangle _ _ _
        _ ≤ dist (γ_star j) γ₀ + dist (ρ (τ i)) (γ_star j (τ_hat j i)) := by
            rw [dist_comm (γ₀ (τ_hat j i)) _, dist_comm (γ_star j (τ_hat j i)) (ρ (τ i))]
            exact add_le_add (ContinuousMap.dist_apply_le_dist (τ_hat j i)) le_rfl
        _ ≤ dist (γ_star j) γ₀ + dist (ρ (τ i)) (γ_star j ti) :=
            add_le_add le_rfl (hproj j i ti)
        _ ≤ dist (γ_star j) γ₀ + dist (γ_star j) γ₀ := by
            refine add_le_add le_rfl ?_
            rw [← hγ₀_ti, dist_comm]
            exact ContinuousMap.dist_apply_le_dist ti
        _ = 2 * dist (γ_star j) γ₀ := by ring
    have hrange_tend : Tendsto (fun j ↦ (⟨ρ (ψ (τ_hat j i)), Set.mem_range_self _⟩ : Set.range ρ))
        atTop (𝓝 ⟨ρ (τ i), Set.mem_range_self _⟩) :=
      tendsto_iff_dist_tendsto_zero.mpr (by simpa [Subtype.dist_eq] using hdist_pt)
    have he_val (u : I) : e u = ⟨ρ u, Set.mem_range_self u⟩ :=
      Subtype.ext (homeomorphRangeOfCompactT2_apply ρ.continuous hρ_inj u)
    have he_symm_eq (u : I) : e.symm ⟨ρ u, Set.mem_range_self u⟩ = u := by
      rw [← he_val u, e.symm_apply_apply u]
    have he_tend := e.symm.continuous.continuousAt.tendsto.comp hrange_tend
    change Tendsto (fun j ↦ e.symm ⟨ρ (ψ (τ_hat j i)), Set.mem_range_self _⟩) atTop
      (𝓝 (e.symm ⟨ρ (τ i), Set.mem_range_self _⟩)) at he_tend
    simpa only [he_symm_eq] using he_tend
  have hlt_ev : ∀ᶠ j in atTop, ∀ i i' : Fin T, τ i < τ i' → ψ (τ_hat j i) < ψ (τ_hat j i') := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro i'
    by_cases h : τ i < τ i'
    · exact ((hψ_tend i).eventually_lt (hψ_tend i') h).mono fun j hj _ ↦ hj
    · exact Eventually.of_forall fun _ hlt ↦ (h hlt).elim
  rcases hψ_ord with hmono | hanti
  · refine .inl (hlt_ev.mono fun j hj i i' ↦ ?_)
    have hfwd : ∀ a b : Fin T, τ a < τ b → τ_hat j a < τ_hat j b := fun a b hab ↦ by
      by_contra! hle
      exact (hj a b hab).not_ge (hmono hle)
    refine ⟨hfwd i i', fun hhat ↦ ?_⟩
    have hne : i ≠ i' := fun e ↦ by subst e; exact lt_irrefl _ hhat
    have hτne : τ i ≠ τ i' := hτ_inj.ne hne
    rcases lt_or_gt_of_ne hτne with hlt | hgt
    · exact hlt
    · exact ((hfwd i' i hgt).trans hhat |> lt_irrefl _).elim
  · refine .inr (hlt_ev.mono fun j hj i i' ↦ ?_)
    have hfwd : ∀ a b : Fin T, τ a < τ b → τ_hat j b < τ_hat j a := fun a b hab ↦ by
      by_contra! hle
      exact (hj a b hab).not_ge (hanti hle)
    refine ⟨hfwd i i', fun hhat ↦ ?_⟩
    have hne : i ≠ i' := fun e ↦ by subst e; exact lt_irrefl _ hhat
    have hτne : τ i ≠ τ i' := hτ_inj.ne hne
    rcases lt_or_gt_of_ne hτne with hlt | hgt
    · exact hlt
    · exact ((hfwd i' i hgt).trans' hhat |> lt_irrefl _).elim

/-- Consistency of projection pseudotimes up to global time reversal
(`prop:pseudotimes-consistency`), holding without `HasConstSpeed`. -/
theorem pseudotimes_consistency {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ρ : C(I, X)} (hρ : IsACCurve ρ) (hρ_inj : Injective ρ)
    {β : ℕ → ℝ} (hβ_pos : ∀ j, 0 < β j) (hβ_lim : Tendsto β atTop (𝓝 0))
    {γ_star : ℕ → C(I, X)} (hmin : ∀ j, IsPPCMinimizer (curvePushforward ρ) (β j) (γ_star j))
    {γ₀ : C(I, X)} (hlim : Tendsto γ_star atTop (𝓝 γ₀)) {T : ℕ} {τ : Fin T → I}
    (hτ_inj : Injective τ) {τ_hat : ℕ → Fin T → I}
    (hproj : ∀ j i t, dist (ρ (τ i)) (γ_star j (τ_hat j i)) ≤ dist (ρ (τ i)) (γ_star j t)) :
    ∀ᶠ j in atTop,
      (∀ i i', τ i < τ i' ↔ τ_hat j i < τ_hat j i') ∨
      (∀ i i', τ i < τ i' ↔ τ_hat j i' < τ_hat j i) := by
  rcases pseudotimes_consistency_oriented hρ hρ_inj hβ_pos hβ_lim hmin hlim hτ_inj hproj with
    h | h
  · exact h.mono fun _ hj ↦ .inl hj
  · exact h.mono fun _ hj ↦ .inr hj

/-- Normalized Kendall's tau seriation error counting inverted pairs `(i, j)` with
`τ i < τ j` and `τ_hat j < τ_hat i`, guarded to `0` when `T ≤ 1` (`main.tex:1673-1680`). -/
noncomputable def kendallTauError {T : ℕ} (τ τ_hat : Fin T → ℝ) : ℝ :=
  if T ≤ 1 then 0 else
    (2 : ℝ) / ((T : ℝ) * ((T : ℝ) - 1)) *
      (((Finset.univ : Finset (Fin T × Fin T)).filter
        fun p ↦ τ p.1 < τ p.2 ∧ τ_hat p.2 < τ_hat p.1).card : ℝ)

theorem kendallTauError_def {T : ℕ} (τ τ_hat : Fin T → ℝ) :
    kendallTauError τ τ_hat =
      if T ≤ 1 then 0 else
        (2 : ℝ) / ((T : ℝ) * ((T : ℝ) - 1)) *
          (((Finset.univ : Finset (Fin T × Fin T)).filter
            fun p ↦ τ p.1 < τ p.2 ∧ τ_hat p.2 < τ_hat p.1).card : ℝ) := by
  rfl

theorem kendallTauError_eq_of_strictMono {T : ℕ} {τ : Fin T → ℝ} (hτ : StrictMono τ)
    (τ_hat : Fin T → ℝ) :
    kendallTauError τ τ_hat =
      if T ≤ 1 then 0 else
        (2 : ℝ) / ((T : ℝ) * ((T : ℝ) - 1)) *
          (((Finset.univ : Finset (Fin T × Fin T)).filter
            fun p ↦ p.1 < p.2 ∧ τ_hat p.2 < τ_hat p.1).card : ℝ) := by
  rw [kendallTauError_def]
  simp only [hτ.lt_iff_lt]

theorem kendallTauError_eq_zero_of_le_one {T : ℕ} (hT : T ≤ 1) (τ τ_hat : Fin T → ℝ) :
    kendallTauError τ τ_hat = 0 := by
  rw [kendallTauError_def, ite_eq_left_iff.mpr fun h ↦ (h hT).elim]

theorem kendallTauError_nonneg {T : ℕ} (τ τ_hat : Fin T → ℝ) : 0 ≤ kendallTauError τ τ_hat := by
  rw [kendallTauError_def]
  split_ifs with hT
  · exact le_rfl
  · have h2 : (1 : ℝ) < T := by exact_mod_cast (not_le.mp hT)
    positivity

theorem kendallTauError_eq_zero_of_orderPreserving {T : ℕ} {τ τ_hat : Fin T → ℝ}
    (h : ∀ i i', τ i < τ i' → τ_hat i < τ_hat i') : kendallTauError τ τ_hat = 0 := by
  rw [kendallTauError_def]
  split_ifs with hT
  · rfl
  · have hemp : (Finset.univ : Finset (Fin T × Fin T)).filter
        (fun p ↦ τ p.1 < τ p.2 ∧ τ_hat p.2 < τ_hat p.1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro ⟨i, j⟩ _ ⟨hij, hji⟩
      exact absurd hji (not_lt_of_gt (h i j hij))
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]

private lemma card_lt_pairs_of_injective {T : ℕ} {τ : Fin T → ℝ} (hτ : Injective τ) :
    2 * ((Finset.univ : Finset (Fin T × Fin T)).filter fun p ↦ τ p.1 < τ p.2).card =
      T * (T - 1) := by
  let A := (Finset.univ : Finset (Fin T × Fin T)).filter fun p ↦ τ p.1 < τ p.2
  let B := (Finset.univ : Finset (Fin T × Fin T)).filter fun p ↦ τ p.2 < τ p.1
  let off := (Finset.univ : Finset (Fin T × Fin T)).filter fun p ↦ p.1 ≠ p.2
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  have hunion : A ∪ B = off := by
    ext p
    simp only [A, B, off, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h) <;> exact fun e ↦ by rw [e] at h; exact lt_irrefl _ h
    · intro hne
      exact lt_or_gt_of_ne (hτ.ne hne)
  have hswap : A.card = B.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p _ q _ hpq
      ext <;> simp_all
    · intro p hp
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(p.2, p.1), hp, rfl⟩
  have hoff : off.card + T = T * T := by
    let diag := (Finset.univ : Finset (Fin T × Fin T)).filter fun p ↦ p.1 = p.2
    have hd_off : Disjoint off diag := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact h1 h2
    have hd_un : off ∪ diag = Finset.univ := by
      ext p
      by_cases h : p.1 = p.2 <;> simp [off, diag, h]
    have hd_card : diag.card = T := by
      refine (Finset.card_bij (fun i _ ↦ (i, i)) ?_ ?_ ?_).symm.trans (Finset.card_fin T)
      · intro i _
        simp [diag]
      · intro i _ j _ hij
        exact congrArg Prod.fst hij
      · intro p hp
        simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp⟩
    have hsum := Finset.card_union_of_disjoint hd_off
    rw [hd_un, hd_card, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsum
    omega
  have hmul : T * T = T * (T - 1) + T := by
    cases T with
    | zero => simp
    | succ k => simp [Nat.mul_succ]
  have hoff_eq : off.card = T * (T - 1) := by omega
  rw [← hoff_eq, ← hunion, Finset.card_union_of_disjoint hdisj, ← hswap, two_mul]

private lemma card_lt_pairs_real_eq {T : ℕ} (hT : 1 ≤ T) {τ : Fin T → ℝ} (hτ : Injective τ) :
    (2 : ℝ) * (((Finset.univ : Finset (Fin T × Fin T)).filter
      fun p ↦ τ p.1 < τ p.2).card : ℝ) = (T : ℝ) * ((T : ℝ) - 1) := by
  have hcard := card_lt_pairs_of_injective hτ
  calc (2 : ℝ) * (((Finset.univ : Finset (Fin T × Fin T)).filter
        fun p ↦ τ p.1 < τ p.2).card : ℝ)
      = ((2 * ((Finset.univ : Finset (Fin T × Fin T)).filter
          fun p ↦ τ p.1 < τ p.2).card : ℕ) : ℝ) := by push_cast; rfl
    _ = ((T * (T - 1) : ℕ) : ℝ) := by rw [hcard]
    _ = (T : ℝ) * ((T : ℝ) - 1) := by rw [Nat.cast_mul, Nat.cast_sub hT, Nat.cast_one]

theorem kendallTauError_eq_one_of_orderReversing {T : ℕ} (hT : 2 ≤ T) {τ τ_hat : Fin T → ℝ}
    (hτ : Injective τ) (h : ∀ i i', τ i < τ i' → τ_hat i' < τ_hat i) :
    kendallTauError τ τ_hat = 1 := by
  rw [kendallTauError_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' (by omega)]
  have hfilt : (Finset.univ : Finset (Fin T × Fin T)).filter
      (fun p ↦ τ p.1 < τ p.2 ∧ τ_hat p.2 < τ_hat p.1) =
      (Finset.univ : Finset (Fin T × Fin T)).filter fun p ↦ τ p.1 < τ p.2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    exact h p.1 p.2
  rw [hfilt]
  have hcardR := card_lt_pairs_real_eq (by omega : 1 ≤ T) hτ
  have hdenom : (T : ℝ) * ((T : ℝ) - 1) ≠ 0 := by
    have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
    nlinarith
  rw [div_mul_eq_mul_div, hcardR, div_self hdenom]

theorem kendallTauError_le_one {T : ℕ} {τ : Fin T → ℝ} (hτ : Injective τ) (τ_hat : Fin T → ℝ) :
    kendallTauError τ τ_hat ≤ 1 := by
  rw [kendallTauError_def]
  split_ifs with hT
  · exact zero_le_one
  · have hT2 : 2 ≤ T := by omega
    have hsub : ((Finset.univ : Finset (Fin T × Fin T)).filter
        fun p ↦ τ p.1 < τ p.2 ∧ τ_hat p.2 < τ_hat p.1).card ≤
        ((Finset.univ : Finset (Fin T × Fin T)).filter fun p ↦ τ p.1 < τ p.2).card :=
      Finset.card_le_card fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.1
    have hT2R : (2 : ℝ) ≤ T := by exact_mod_cast hT2
    have hdenom_pos : 0 < (T : ℝ) * ((T : ℝ) - 1) := by nlinarith
    have hsubR : (((Finset.univ : Finset (Fin T × Fin T)).filter
        fun p ↦ τ p.1 < τ p.2 ∧ τ_hat p.2 < τ_hat p.1).card : ℝ) ≤
        (((Finset.univ : Finset (Fin T × Fin T)).filter
          fun p ↦ τ p.1 < τ p.2).card : ℝ) := by exact_mod_cast hsub
    have hcardR := card_lt_pairs_real_eq (by omega : 1 ≤ T) hτ
    have hnum_le : (2 : ℝ) * (((Finset.univ : Finset (Fin T × Fin T)).filter
        fun p ↦ τ p.1 < τ p.2 ∧ τ_hat p.2 < τ_hat p.1).card : ℝ) ≤
        (T : ℝ) * ((T : ℝ) - 1) := by nlinarith
    rw [div_mul_eq_mul_div, div_le_one hdenom_pos]
    exact hnum_le

/-- Eventually the normalized Kendall's tau error (up to global sign reversal) vanishes for
projection pseudotimes (`prop:pseudotimes-consistency` + `main.tex:1673-1680`). -/
theorem kendallTauError_eq_zero_eventually {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {ρ : C(I, X)} (hρ : IsACCurve ρ) (hρ_inj : Injective ρ)
    {β : ℕ → ℝ} (hβ_pos : ∀ j, 0 < β j) (hβ_lim : Tendsto β atTop (𝓝 0))
    {γ_star : ℕ → C(I, X)} (hmin : ∀ j, IsPPCMinimizer (curvePushforward ρ) (β j) (γ_star j))
    {γ₀ : C(I, X)} (hlim : Tendsto γ_star atTop (𝓝 γ₀)) {T : ℕ} {τ : Fin T → I}
    (hτ_inj : Injective τ) {τ_hat : ℕ → Fin T → I}
    (hproj : ∀ j i t, dist (ρ (τ i)) (γ_star j (τ_hat j i)) ≤ dist (ρ (τ i)) (γ_star j t)) :
    ∀ᶠ j in atTop,
      min (kendallTauError (fun i ↦ (τ i : ℝ)) (fun i ↦ (τ_hat j i : ℝ)))
          (kendallTauError (fun i ↦ (τ i : ℝ)) (-(fun i ↦ (τ_hat j i : ℝ)))) = 0 := by
  have hcons := pseudotimes_consistency hρ hρ_inj hβ_pos hβ_lim hmin hlim hτ_inj hproj
  filter_upwards [hcons] with j hj
  rcases hj with hfwd | hrev
  · have h0 : kendallTauError (fun i ↦ (τ i : ℝ)) (fun i ↦ (τ_hat j i : ℝ)) = 0 :=
      kendallTauError_eq_zero_of_orderPreserving fun i i' hlt ↦
        Subtype.coe_lt_coe.mpr ((hfwd i i').mp (Subtype.coe_lt_coe.mp hlt))
    rw [h0]
    exact min_eq_left (kendallTauError_nonneg _ _)
  · have h0 : kendallTauError (fun i ↦ (τ i : ℝ)) (-(fun i ↦ (τ_hat j i : ℝ))) = 0 :=
      kendallTauError_eq_zero_of_orderPreserving fun i i' hlt ↦ by
        simp only [Pi.neg_apply, neg_lt_neg_iff]
        exact Subtype.coe_lt_coe.mpr ((hrev i i').mp (Subtype.coe_lt_coe.mp hlt))
    rw [h0]
    exact min_eq_right (kendallTauError_nonneg _ _)

end PseudotimesAndKendall

end Papers.arxiv_2505_04168
