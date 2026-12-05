module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mary Chriselda Antony Oliver, Emmanuel
   Hartman, Tom Needham, "Conic Formulations of Transport Metrics for Unbalanced Measure
   Networks and Hypernetworks", arXiv:2508.10888 (v2), https://arxiv.org/abs/2508.10888. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_10888/README.md.
-/

public import Papers.arxiv_2508_10888.Defs

import PaperLib.MeasureTheory.OptimalTransport.ConicTransport.SemiCouplingGluing
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Gluing Lemma for Semi-Couplings and Cone-Integral Estimates

Formalizes Lemma 3 and Lemma 4 of `arXiv:2508.10888v2` under standard Lean axioms.

## Source correspondence

- `CGW_arXiv_revised.tex` (`arXiv:2508.10888v2`):
  - Section 3.2, Lemma 3 (`\label{lem:gluing_lemma}`, lines 391–409):
    `gluing_lemma_semiCouplings`.
  - Section 3.2, Lemma 4 (`\label{lem:gluing_lemma_estimates}`, lines 496–508):
    `gluing_lemma_estimates`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_10888

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

universe u v w

/-! ### 1. Measure-Theoretic Helpers for Gluing and Product Pushforwards -/

private lemma withDensity_add_left_eq {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) (f : α → ℝ≥0∞) :
    (μ + ν).withDensity f = μ.withDensity f + ν.withDensity f := by
  ext s hs
  rw [add_apply, withDensity_apply _ hs, withDensity_apply _ hs, withDensity_apply _ hs,
    Measure.restrict_add, lintegral_add_measure]

private lemma map_withDensity_map {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) {g : α → β} (hg : Measurable g) {f : β → ℝ≥0∞} (hf : Measurable f)
    {h : β → γ} (hh : Measurable h) :
    ((μ.map g).withDensity f).map h = (μ.withDensity (f ∘ g)).map (h ∘ g) := by
  ext s hs
  rw [Measure.map_apply hh hs, withDensity_apply _ (hh hs),
    setLIntegral_map (hh hs) hf hg, Measure.map_apply (hh.comp hg) hs,
    withDensity_apply _ ((hh.comp hg) hs)]
  rfl

private lemma map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {g : α → β} (hg : Measurable g) {f : β → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f := by
  simpa [Function.comp_def] using (map_withDensity_map μ hg hf measurable_id).symm

private lemma map_withDensity_add3 {α₁ α₂ α₃ Q β : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace α₃]
    [MeasurableSpace Q] [MeasurableSpace β]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (μ₃ : Measure α₃)
    {i₁ : α₁ → Q} {i₂ : α₂ → Q} {i₃ : α₃ → Q}
    (hi₁ : Measurable i₁) (hi₂ : Measurable i₂) (hi₃ : Measurable i₃)
    {f : Q → ℝ≥0∞} (hf : Measurable f) {π : Q → β} (hπ : Measurable π) :
    ((μ₁.map i₁ + μ₂.map i₂ + μ₃.map i₃).withDensity f).map π =
      (μ₁.withDensity (f ∘ i₁)).map (π ∘ i₁) +
        (μ₂.withDensity (f ∘ i₂)).map (π ∘ i₂) +
        (μ₃.withDensity (f ∘ i₃)).map (π ∘ i₃) := by
  rw [withDensity_add_left_eq, withDensity_add_left_eq,
    Measure.map_add _ _ hπ, Measure.map_add _ _ hπ,
    map_withDensity_map _ hi₁ hf hπ, map_withDensity_map _ hi₂ hf hπ,
    map_withDensity_map _ hi₃ hf hπ]

private lemma withDensity_sq_div_eq_restrict {α : Type*} [MeasurableSpace α]
    {μ₀ μ₁ γ : Measure α} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁] [IsFiniteMeasure γ]
    (h₀ : μ₀ ≪ γ) (h₁ : μ₁ ≪ γ) :
    μ₁.withDensity (fun p ↦ ENNReal.ofReal
      ((if 0 < (μ₁.rnDeriv γ p).toReal then
        Real.sqrt ((μ₀.rnDeriv γ p).toReal / (μ₁.rnDeriv γ p).toReal) else 0) ^ 2)) =
      μ₀.restrict {p | 0 < (μ₁.rnDeriv γ p).toReal} := by
  set S : Set α := {p | 0 < (μ₁.rnDeriv γ p).toReal}
  have hS : MeasurableSet S :=
    (Measure.measurable_rnDeriv μ₁ γ).ennreal_toReal measurableSet_Ioi
  let f : α → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
    ((if 0 < (μ₁.rnDeriv γ p).toReal then
      Real.sqrt ((μ₀.rnDeriv γ p).toReal / (μ₁.rnDeriv γ p).toReal) else 0) ^ 2)
  have hf : Measurable f := by
    have hq : Measurable fun p ↦
        Real.sqrt ((μ₀.rnDeriv γ p).toReal / (μ₁.rnDeriv γ p).toReal) :=
      ((Measure.measurable_rnDeriv μ₀ γ).ennreal_toReal.div
        (Measure.measurable_rnDeriv μ₁ γ).ennreal_toReal).sqrt
    exact ((hq.ite hS measurable_const).pow_const 2).ennreal_ofReal
  have hwd : μ₁.withDensity f = (γ.withDensity (μ₁.rnDeriv γ)).withDensity f :=
    congrArg (·.withDensity f) (Measure.withDensity_rnDeriv_eq μ₁ γ h₁).symm
  change μ₁.withDensity f = _
  rw [hwd, ← withDensity_mul γ (Measure.measurable_rnDeriv μ₁ γ) hf]
  have hae : (μ₁.rnDeriv γ * f) =ᵐ[γ] S.indicator (μ₀.rnDeriv γ) := by
    filter_upwards [Measure.rnDeriv_lt_top μ₀ γ, Measure.rnDeriv_lt_top μ₁ γ] with p hp0 hp1
    by_cases hpS : p ∈ S
    · have hpos : 0 < (μ₁.rnDeriv γ p).toReal := hpS
      rw [indicator_of_mem hpS]
      dsimp only [Pi.mul_apply, f]
      set u := (μ₀.rnDeriv γ p).toReal
      set v := (μ₁.rnDeriv γ p).toReal
      have hv_eq : μ₁.rnDeriv γ p = ENNReal.ofReal v := (ENNReal.ofReal_toReal hp1.ne).symm
      have hu_eq : μ₀.rnDeriv γ p = ENNReal.ofReal u := (ENNReal.ofReal_toReal hp0.ne).symm
      rw [hv_eq, hu_eq, ite_eq_left_iff.mpr fun h ↦ absurd hpos h,
        Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg hpos.le),
        ← ENNReal.ofReal_mul hpos.le, mul_div_cancel₀ _ hpos.ne']
    · have hnot : ¬ 0 < (μ₁.rnDeriv γ p).toReal := hpS
      rw [indicator_of_notMem hpS]
      dsimp only [Pi.mul_apply, f]
      simp [hnot]
  rw [withDensity_congr_ae hae]
  ext s hs
  rw [withDensity_apply _ hs, Measure.restrict_apply hs]
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq μ₀ γ h₀]
  rw [withDensity_apply _ (hs.inter hS),
    ← lintegral_indicator (hs.inter hS), ← lintegral_indicator hs]
  exact lintegral_congr fun p ↦ by
    by_cases hps : p ∈ s <;> by_cases hpS : p ∈ S <;> simp [hps, hpS]

private lemma withDensity_sqrt_div_eq {α : Type*} [MeasurableSpace α]
    {μ₀ μ₁ γ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure γ]
    (h₁ : μ₁ ≪ γ) :
    μ₁.withDensity (fun p ↦ ENNReal.ofReal
      (if 0 < (μ₁.rnDeriv γ p).toReal then
        Real.sqrt ((μ₀.rnDeriv γ p).toReal / (μ₁.rnDeriv γ p).toReal) else 0)) =
      γ.withDensity (fun p ↦ ENNReal.ofReal
        (Real.sqrt ((μ₀.rnDeriv γ p).toReal * (μ₁.rnDeriv γ p).toReal))) := by
  set S : Set α := {p | 0 < (μ₁.rnDeriv γ p).toReal}
  have hS : MeasurableSet S :=
    (Measure.measurable_rnDeriv μ₁ γ).ennreal_toReal measurableSet_Ioi
  let f : α → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
    (if 0 < (μ₁.rnDeriv γ p).toReal then
      Real.sqrt ((μ₀.rnDeriv γ p).toReal / (μ₁.rnDeriv γ p).toReal) else 0)
  have hf : Measurable f := by
    have hq : Measurable fun p ↦
        Real.sqrt ((μ₀.rnDeriv γ p).toReal / (μ₁.rnDeriv γ p).toReal) :=
      ((Measure.measurable_rnDeriv μ₀ γ).ennreal_toReal.div
        (Measure.measurable_rnDeriv μ₁ γ).ennreal_toReal).sqrt
    exact (hq.ite hS measurable_const).ennreal_ofReal
  have hwd : μ₁.withDensity f = (γ.withDensity (μ₁.rnDeriv γ)).withDensity f :=
    congrArg (·.withDensity f) (Measure.withDensity_rnDeriv_eq μ₁ γ h₁).symm
  change μ₁.withDensity f = _
  rw [hwd, ← withDensity_mul γ (Measure.measurable_rnDeriv μ₁ γ) hf]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top μ₁ γ] with p hp1
  by_cases hpos : 0 < (μ₁.rnDeriv γ p).toReal
  · dsimp only [Pi.mul_apply, f]
    set u := (μ₀.rnDeriv γ p).toReal
    set v := (μ₁.rnDeriv γ p).toReal
    have hv_eq : μ₁.rnDeriv γ p = ENNReal.ofReal v := (ENNReal.ofReal_toReal hp1.ne).symm
    rw [hv_eq, ite_eq_left_iff.mpr fun h ↦ absurd hpos h, ← ENNReal.ofReal_mul hpos.le]
    congr 1
    calc v * Real.sqrt (u / v)
        = Real.sqrt (v ^ 2) * Real.sqrt (u / v) := by rw [Real.sqrt_sq hpos.le]
      _ = Real.sqrt (v ^ 2 * (u / v)) := (Real.sqrt_mul (sq_nonneg v) _).symm
      _ = Real.sqrt (u * v) := by
          congr 1; rw [sq, mul_assoc, mul_div_cancel₀ _ hpos.ne', mul_comm]
  · have hzero : (μ₁.rnDeriv γ p).toReal = 0 :=
      le_antisymm (not_lt.1 hpos) ENNReal.toReal_nonneg
    have hμ1 : μ₁.rnDeriv γ p = 0 := by
      rw [← ENNReal.ofReal_toReal hp1.ne, hzero, ENNReal.ofReal_zero]
    dsimp only [Pi.mul_apply, f]
    simp [hμ1]

/-! ### 2. Lemma 3: Gluing Lemma for Semi-Couplings -/

/-- **Gluing Lemma for Semi-Couplings**: given semi-couplings `(γ₀XY, γ₁XY)` from `μX` to `μY`
and `(γ₀YZ, γ₁YZ)` from `μY` to `μZ` dominated by finite reference measures `γXY` and `γYZ`,
there exist a Polish Borel space `Q`, a finite Borel measure `lam` on `Q`, measurable
projections `pX, pY, pZ`, and measurable nonnegative densities `a, b, c : Q → ℝ` recovering
both semi-couplings and their geometric-mean density measures simultaneously. -/
theorem gluing_lemma_semiCouplings
    {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
    [Nonempty X]
    {Y : Type v} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [PolishSpace Y]
    {Z : Type w} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [PolishSpace Z]
    [Nonempty Z]
    {μX : Measure X} {μY : Measure Y} {μZ : Measure Z}
    [IsFiniteMeasure μX] [IsFiniteMeasure μY] [IsFiniteMeasure μZ]
    {γ₀XY γ₁XY γXY : Measure (X × Y)} [IsFiniteMeasure γXY]
    {γ₀YZ γ₁YZ γYZ : Measure (Y × Z)} [IsFiniteMeasure γYZ]
    (hXY : IsHeteroSemiCoupling γ₀XY γ₁XY μX μY)
    (hYZ : IsHeteroSemiCoupling γ₀YZ γ₁YZ μY μZ)
    (h0XY : γ₀XY ≪ γXY) (h1XY : γ₁XY ≪ γXY)
    (h0YZ : γ₀YZ ≪ γYZ) (h1YZ : γ₁YZ ≪ γYZ) :
    ∃ (Q : Type (max u v w)) (_ : TopologicalSpace Q) (_ : MeasurableSpace Q)
      (_ : BorelSpace Q) (_ : PolishSpace Q)
      (lam : Measure Q) (_ : IsFiniteMeasure lam)
      (pX : Q → X) (pY : Q → Y) (pZ : Q → Z) (a b c : Q → ℝ),
      Measurable pX ∧ Measurable pY ∧ Measurable pZ ∧
      Measurable a ∧ Measurable b ∧ Measurable c ∧
      (∀ q, 0 ≤ a q) ∧ (∀ q, 0 ≤ b q) ∧ (∀ q, 0 ≤ c q) ∧
      (lam.withDensity (fun q ↦ ENNReal.ofReal (a q ^ 2))).map (fun q ↦ (pX q, pY q)) = γ₀XY ∧
      (lam.withDensity (fun q ↦ ENNReal.ofReal (b q ^ 2))).map (fun q ↦ (pX q, pY q)) = γ₁XY ∧
      (lam.withDensity (fun q ↦ ENNReal.ofReal (a q * b q))).map (fun q ↦ (pX q, pY q)) =
        γXY.withDensity (fun p ↦ ENNReal.ofReal
          (Real.sqrt ((γ₀XY.rnDeriv γXY p).toReal * (γ₁XY.rnDeriv γXY p).toReal))) ∧
      (lam.withDensity (fun q ↦ ENNReal.ofReal (b q ^ 2))).map (fun q ↦ (pY q, pZ q)) = γ₀YZ ∧
      (lam.withDensity (fun q ↦ ENNReal.ofReal (c q ^ 2))).map (fun q ↦ (pY q, pZ q)) = γ₁YZ ∧
      (lam.withDensity (fun q ↦ ENNReal.ofReal (b q * c q))).map (fun q ↦ (pY q, pZ q)) =
        γYZ.withDensity (fun p ↦ ENNReal.ofReal
          (Real.sqrt ((γ₀YZ.rnDeriv γYZ p).toReal * (γ₁YZ.rnDeriv γYZ p).toReal))) := by
  have : IsFiniteMeasure γ₀XY := hXY.isFiniteMeasure_fst
  have : IsFiniteMeasure γ₁XY := hXY.isFiniteMeasure_snd
  have : IsFiniteMeasure γ₀YZ := hYZ.isFiniteMeasure_fst
  have : IsFiniteMeasure γ₁YZ := hYZ.isFiniteMeasure_snd
  obtain ⟨τ, hfinτ, hτ₁₂, hτ₂₃⟩ := exists_semiCoupling_glue hXY hYZ
  let x₀ : X := Classical.arbitrary X
  let z₀ : Z := Classical.arbitrary Z
  let T := X × Y × Z
  let Q := Fin 3 × T
  set SXY : Set (X × Y) := {p | 0 < (γ₁XY.rnDeriv γXY p).toReal}
  set SYZ : Set (Y × Z) := {p | 0 < (γ₀YZ.rnDeriv γYZ p).toReal}
  have hSXY : MeasurableSet SXY :=
    (Measure.measurable_rnDeriv γ₁XY γXY).ennreal_toReal measurableSet_Ioi
  have hSYZ : MeasurableSet SYZ :=
    (Measure.measurable_rnDeriv γ₀YZ γYZ).ennreal_toReal measurableSet_Ioi
  let i₁ : T → Q := fun t ↦ (0, t)
  let i₂ : X × Y → Q := fun p ↦ (1, (p.1, p.2, z₀))
  let i₃ : Y × Z → Q := fun p ↦ (2, (x₀, p.1, p.2))
  have hi₁ : Measurable i₁ := measurable_const.prodMk measurable_id
  have hi₂ : Measurable i₂ :=
    measurable_const.prodMk (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hi₃ : Measurable i₃ :=
    measurable_const.prodMk (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  let lam : Measure Q :=
    τ.map i₁ + (γ₀XY.restrict SXYᶜ).map i₂ + (γ₁YZ.restrict SYZᶜ).map i₃
  have hfin_lam : IsFiniteMeasure lam := inferInstance
  let pX : Q → X := fun q ↦ q.2.1
  let pY : Q → Y := fun q ↦ q.2.2.1
  let pZ : Q → Z := fun q ↦ q.2.2.2
  have hpX : Measurable pX := measurable_fst.comp measurable_snd
  have hpY : Measurable pY := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hpZ : Measurable pZ := measurable_snd.comp (measurable_snd.comp measurable_snd)
  let a₀ : X × Y → ℝ := fun p ↦
    if 0 < (γ₁XY.rnDeriv γXY p).toReal then
      Real.sqrt ((γ₀XY.rnDeriv γXY p).toReal / (γ₁XY.rnDeriv γXY p).toReal)
    else 0
  let c₀ : Y × Z → ℝ := fun p ↦
    if 0 < (γ₀YZ.rnDeriv γYZ p).toReal then
      Real.sqrt ((γ₁YZ.rnDeriv γYZ p).toReal / (γ₀YZ.rnDeriv γYZ p).toReal)
    else 0
  have ha₀_meas : Measurable a₀ :=
    (((Measure.measurable_rnDeriv γ₀XY γXY).ennreal_toReal.div
      (Measure.measurable_rnDeriv γ₁XY γXY).ennreal_toReal).sqrt).ite hSXY measurable_const
  have hc₀_meas : Measurable c₀ :=
    (((Measure.measurable_rnDeriv γ₁YZ γYZ).ennreal_toReal.div
      (Measure.measurable_rnDeriv γ₀YZ γYZ).ennreal_toReal).sqrt).ite hSYZ measurable_const
  let π₁₂ : T → X × Y := fun t ↦ (t.1, t.2.1)
  have hπ₁₂ : Measurable π₁₂ := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hQ0 : MeasurableSet {q : Q | q.1 = 0} := measurable_fst (measurableSet_singleton 0)
  have hQ1 : MeasurableSet {q : Q | q.1 = 1} := measurable_fst (measurableSet_singleton 1)
  have hQ2 : MeasurableSet {q : Q | q.1 = 2} := measurable_fst (measurableSet_singleton 2)
  let a : Q → ℝ := fun q ↦ if q.1 = 0 then a₀ (π₁₂ q.2) else if q.1 = 1 then 1 else 0
  let b : Q → ℝ := fun q ↦ if q.1 = 0 then 1 else 0
  let c : Q → ℝ := fun q ↦ if q.1 = 0 then c₀ q.2.2 else if q.1 = 2 then 1 else 0
  have ha_meas : Measurable a :=
    (ha₀_meas.comp (hπ₁₂.comp measurable_snd)).ite hQ0
      (measurable_const.ite hQ1 measurable_const)
  have hb_meas : Measurable b := measurable_const.ite hQ0 measurable_const
  have hc_meas : Measurable c :=
    (hc₀_meas.comp (measurable_snd.comp measurable_snd)).ite hQ0
      (measurable_const.ite hQ2 measurable_const)
  have ha_nn : ∀ q, 0 ≤ a q := fun q ↦ by
    dsimp only [a]; split_ifs
    · dsimp only [a₀]; split_ifs <;> positivity
    · exact zero_le_one
    · exact le_rfl
  have hb_nn : ∀ q, 0 ≤ b q := fun q ↦ by
    dsimp only [b]; split_ifs
    · exact zero_le_one
    · exact le_rfl
  have hc_nn : ∀ q, 0 ≤ c q := fun q ↦ by
    dsimp only [c]; split_ifs
    · dsimp only [c₀]; split_ifs <;> positivity
    · exact zero_le_one
    · exact le_rfl
  have hπXY : Measurable (fun q ↦ (pX q, pY q)) := hpX.prodMk hpY
  have hπYZ : Measurable (fun q ↦ (pY q, pZ q)) := hpY.prodMk hpZ
  have hma2 : Measurable (fun q ↦ ENNReal.ofReal (a q ^ 2)) := (ha_meas.pow_const 2).ennreal_ofReal
  have hmb2 : Measurable (fun q ↦ ENNReal.ofReal (b q ^ 2)) := (hb_meas.pow_const 2).ennreal_ofReal
  have hmc2 : Measurable (fun q ↦ ENNReal.ofReal (c q ^ 2)) := (hc_meas.pow_const 2).ennreal_ofReal
  have hmab : Measurable (fun q ↦ ENNReal.ofReal (a q * b q)) :=
    (ha_meas.mul hb_meas).ennreal_ofReal
  have hmbc : Measurable (fun q ↦ ENNReal.ofReal (b q * c q)) :=
    (hb_meas.mul hc_meas).ennreal_ofReal
  refine ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance,
    lam, hfin_lam, pX, pY, pZ, a, b, c,
    hpX, hpY, hpZ, ha_meas, hb_meas, hc_meas, ha_nn, hb_nn, hc_nn,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_withDensity_add3 τ (γ₀XY.restrict SXYᶜ) (γ₁YZ.restrict SYZᶜ) hi₁ hi₂ hi₃ hma2 hπXY]
    have h1 : (τ.withDensity ((fun q ↦ ENNReal.ofReal (a q ^ 2)) ∘ i₁)).map
        ((fun q ↦ (pX q, pY q)) ∘ i₁) = γ₀XY.restrict SXY := by
      have hf1 : ((fun q ↦ ENNReal.ofReal (a q ^ 2)) ∘ i₁) =
          (fun p ↦ ENNReal.ofReal (a₀ p ^ 2)) ∘ π₁₂ := by
        funext t; simp [a, i₁, π₁₂]
      rw [hf1]
      change (τ.withDensity ((fun p ↦ ENNReal.ofReal (a₀ p ^ 2)) ∘ π₁₂)).map π₁₂ = _
      rw [map_withDensity_comp τ hπ₁₂ ((ha₀_meas.pow_const 2).ennreal_ofReal), hτ₁₂]
      exact withDensity_sq_div_eq_restrict h0XY h1XY
    have h2 : ((γ₀XY.restrict SXYᶜ).withDensity ((fun q ↦ ENNReal.ofReal (a q ^ 2)) ∘ i₂)).map
        ((fun q ↦ (pX q, pY q)) ∘ i₂) = γ₀XY.restrict SXYᶜ := by
      have hf2 : ((fun q ↦ ENNReal.ofReal (a q ^ 2)) ∘ i₂) = 1 := by
        funext p; simp [a, i₂]
      have hp2 : ((fun q ↦ (pX q, pY q)) ∘ i₂) = id := by
        funext ⟨x, y⟩; rfl
      rw [hf2, hp2, withDensity_one, Measure.map_id]
    have h3 : ((γ₁YZ.restrict SYZᶜ).withDensity ((fun q ↦ ENNReal.ofReal (a q ^ 2)) ∘ i₃)).map
        ((fun q ↦ (pX q, pY q)) ∘ i₃) = 0 := by
      have hf3 : ((fun q ↦ ENNReal.ofReal (a q ^ 2)) ∘ i₃) = 0 := by
        funext p; simp [a, i₃]
      rw [hf3, withDensity_zero, Measure.map_zero]
    rw [h1, h2, h3, add_zero, Measure.restrict_add_restrict_compl hSXY]
  · rw [map_withDensity_add3 τ (γ₀XY.restrict SXYᶜ) (γ₁YZ.restrict SYZᶜ) hi₁ hi₂ hi₃ hmb2 hπXY]
    have h1 : (τ.withDensity ((fun q ↦ ENNReal.ofReal (b q ^ 2)) ∘ i₁)).map
        ((fun q ↦ (pX q, pY q)) ∘ i₁) = γ₁XY := by
      have hf1 : ((fun q ↦ ENNReal.ofReal (b q ^ 2)) ∘ i₁) = 1 := by
        funext t; simp [b, i₁]
      rw [hf1, withDensity_one]
      exact hτ₁₂
    have h2 : ((γ₀XY.restrict SXYᶜ).withDensity ((fun q ↦ ENNReal.ofReal (b q ^ 2)) ∘ i₂)).map
        ((fun q ↦ (pX q, pY q)) ∘ i₂) = 0 := by
      have hf2 : ((fun q ↦ ENNReal.ofReal (b q ^ 2)) ∘ i₂) = 0 := by
        funext p; simp [b, i₂]
      rw [hf2, withDensity_zero, Measure.map_zero]
    have h3 : ((γ₁YZ.restrict SYZᶜ).withDensity ((fun q ↦ ENNReal.ofReal (b q ^ 2)) ∘ i₃)).map
        ((fun q ↦ (pX q, pY q)) ∘ i₃) = 0 := by
      have hf3 : ((fun q ↦ ENNReal.ofReal (b q ^ 2)) ∘ i₃) = 0 := by
        funext p; simp [b, i₃]
      rw [hf3, withDensity_zero, Measure.map_zero]
    rw [h1, h2, h3, add_zero, add_zero]
  · rw [map_withDensity_add3 τ (γ₀XY.restrict SXYᶜ) (γ₁YZ.restrict SYZᶜ) hi₁ hi₂ hi₃ hmab hπXY]
    have h1 : (τ.withDensity ((fun q ↦ ENNReal.ofReal (a q * b q)) ∘ i₁)).map
        ((fun q ↦ (pX q, pY q)) ∘ i₁) =
        γXY.withDensity (fun p ↦ ENNReal.ofReal
          (Real.sqrt ((γ₀XY.rnDeriv γXY p).toReal * (γ₁XY.rnDeriv γXY p).toReal))) := by
      have hf1 : ((fun q ↦ ENNReal.ofReal (a q * b q)) ∘ i₁) =
          (fun p ↦ ENNReal.ofReal (a₀ p)) ∘ π₁₂ := by
        funext t; simp [a, b, i₁, π₁₂]
      rw [hf1]
      change (τ.withDensity ((fun p ↦ ENNReal.ofReal (a₀ p)) ∘ π₁₂)).map π₁₂ = _
      rw [map_withDensity_comp τ hπ₁₂ ha₀_meas.ennreal_ofReal, hτ₁₂]
      exact withDensity_sqrt_div_eq h1XY
    have h2 : ((γ₀XY.restrict SXYᶜ).withDensity ((fun q ↦ ENNReal.ofReal (a q * b q)) ∘ i₂)).map
        ((fun q ↦ (pX q, pY q)) ∘ i₂) = 0 := by
      have hf2 : ((fun q ↦ ENNReal.ofReal (a q * b q)) ∘ i₂) = 0 := by
        funext p; simp [b, i₂]
      rw [hf2, withDensity_zero, Measure.map_zero]
    have h3 : ((γ₁YZ.restrict SYZᶜ).withDensity ((fun q ↦ ENNReal.ofReal (a q * b q)) ∘ i₃)).map
        ((fun q ↦ (pX q, pY q)) ∘ i₃) = 0 := by
      have hf3 : ((fun q ↦ ENNReal.ofReal (a q * b q)) ∘ i₃) = 0 := by
        funext p; simp [b, i₃]
      rw [hf3, withDensity_zero, Measure.map_zero]
    rw [h1, h2, h3, add_zero, add_zero]
  · rw [map_withDensity_add3 τ (γ₀XY.restrict SXYᶜ) (γ₁YZ.restrict SYZᶜ) hi₁ hi₂ hi₃ hmb2 hπYZ]
    have h1 : (τ.withDensity ((fun q ↦ ENNReal.ofReal (b q ^ 2)) ∘ i₁)).map
        ((fun q ↦ (pY q, pZ q)) ∘ i₁) = γ₀YZ := by
      have hf1 : ((fun q ↦ ENNReal.ofReal (b q ^ 2)) ∘ i₁) = 1 := by
        funext t; simp [b, i₁]
      rw [hf1, withDensity_one]
      exact hτ₂₃
    have h2 : ((γ₀XY.restrict SXYᶜ).withDensity ((fun q ↦ ENNReal.ofReal (b q ^ 2)) ∘ i₂)).map
        ((fun q ↦ (pY q, pZ q)) ∘ i₂) = 0 := by
      have hf2 : ((fun q ↦ ENNReal.ofReal (b q ^ 2)) ∘ i₂) = 0 := by
        funext p; simp [b, i₂]
      rw [hf2, withDensity_zero, Measure.map_zero]
    have h3 : ((γ₁YZ.restrict SYZᶜ).withDensity ((fun q ↦ ENNReal.ofReal (b q ^ 2)) ∘ i₃)).map
        ((fun q ↦ (pY q, pZ q)) ∘ i₃) = 0 := by
      have hf3 : ((fun q ↦ ENNReal.ofReal (b q ^ 2)) ∘ i₃) = 0 := by
        funext p; simp [b, i₃]
      rw [hf3, withDensity_zero, Measure.map_zero]
    rw [h1, h2, h3, add_zero, add_zero]
  · rw [map_withDensity_add3 τ (γ₀XY.restrict SXYᶜ) (γ₁YZ.restrict SYZᶜ) hi₁ hi₂ hi₃ hmc2 hπYZ]
    have h1 : (τ.withDensity ((fun q ↦ ENNReal.ofReal (c q ^ 2)) ∘ i₁)).map
        ((fun q ↦ (pY q, pZ q)) ∘ i₁) = γ₁YZ.restrict SYZ := by
      have hf1 : ((fun q ↦ ENNReal.ofReal (c q ^ 2)) ∘ i₁) =
          (fun p ↦ ENNReal.ofReal (c₀ p ^ 2)) ∘ Prod.snd := by
        funext t; simp [c, i₁]
      rw [hf1]
      change (τ.withDensity ((fun p ↦ ENNReal.ofReal (c₀ p ^ 2)) ∘ Prod.snd)).map Prod.snd = _
      rw [map_withDensity_comp τ measurable_snd ((hc₀_meas.pow_const 2).ennreal_ofReal), hτ₂₃]
      exact withDensity_sq_div_eq_restrict h1YZ h0YZ
    have h2 : ((γ₀XY.restrict SXYᶜ).withDensity ((fun q ↦ ENNReal.ofReal (c q ^ 2)) ∘ i₂)).map
        ((fun q ↦ (pY q, pZ q)) ∘ i₂) = 0 := by
      have hf2 : ((fun q ↦ ENNReal.ofReal (c q ^ 2)) ∘ i₂) = 0 := by
        funext p; simp [c, i₂]
      rw [hf2, withDensity_zero, Measure.map_zero]
    have h3 : ((γ₁YZ.restrict SYZᶜ).withDensity ((fun q ↦ ENNReal.ofReal (c q ^ 2)) ∘ i₃)).map
        ((fun q ↦ (pY q, pZ q)) ∘ i₃) = γ₁YZ.restrict SYZᶜ := by
      have hf3 : ((fun q ↦ ENNReal.ofReal (c q ^ 2)) ∘ i₃) = 1 := by
        funext p; simp [c, i₃]
      have hp3 : ((fun q ↦ (pY q, pZ q)) ∘ i₃) = id := by
        funext ⟨y, z⟩; rfl
      rw [hf3, hp3, withDensity_one, Measure.map_id]
    rw [h1, h2, h3, add_zero, Measure.restrict_add_restrict_compl hSYZ]
  · rw [map_withDensity_add3 τ (γ₀XY.restrict SXYᶜ) (γ₁YZ.restrict SYZᶜ) hi₁ hi₂ hi₃ hmbc hπYZ]
    have h1 : (τ.withDensity ((fun q ↦ ENNReal.ofReal (b q * c q)) ∘ i₁)).map
        ((fun q ↦ (pY q, pZ q)) ∘ i₁) =
        γYZ.withDensity (fun p ↦ ENNReal.ofReal
          (Real.sqrt ((γ₀YZ.rnDeriv γYZ p).toReal * (γ₁YZ.rnDeriv γYZ p).toReal))) := by
      have hf1 : ((fun q ↦ ENNReal.ofReal (b q * c q)) ∘ i₁) =
          (fun p ↦ ENNReal.ofReal (c₀ p)) ∘ Prod.snd := by
        funext t; simp [b, c, i₁]
      rw [hf1]
      change (τ.withDensity ((fun p ↦ ENNReal.ofReal (c₀ p)) ∘ Prod.snd)).map Prod.snd = _
      rw [map_withDensity_comp τ measurable_snd hc₀_meas.ennreal_ofReal, hτ₂₃]
      refine (withDensity_sqrt_div_eq h0YZ).trans (withDensity_congr_ae ?_)
      exact Eventually.of_forall fun p ↦ by dsimp only; rw [mul_comm]
    have h2 : ((γ₀XY.restrict SXYᶜ).withDensity ((fun q ↦ ENNReal.ofReal (b q * c q)) ∘ i₂)).map
        ((fun q ↦ (pY q, pZ q)) ∘ i₂) = 0 := by
      have hf2 : ((fun q ↦ ENNReal.ofReal (b q * c q)) ∘ i₂) = 0 := by
        funext p; simp [b, i₂]
      rw [hf2, withDensity_zero, Measure.map_zero]
    have h3 : ((γ₁YZ.restrict SYZᶜ).withDensity ((fun q ↦ ENNReal.ofReal (b q * c q)) ∘ i₃)).map
        ((fun q ↦ (pY q, pZ q)) ∘ i₃) = 0 := by
      have hf3 : ((fun q ↦ ENNReal.ofReal (b q * c q)) ∘ i₃) = 0 := by
        funext p; simp [b, i₃]
      rw [hf3, withDensity_zero, Measure.map_zero]
    rw [h1, h2, h3, add_zero, add_zero]

/-! ### 3. Helpers for Lemma 4: Cone-Integral Expansion and Pushforward Bounds -/

private lemma integrable_sq_and_integral_eq {Q α : Type*} [MeasurableSpace Q] [MeasurableSpace α]
    {lam : Measure Q} {u : Q → ℝ} (hu_meas : Measurable u)
    {φ : Q → α} (hφ : Measurable φ) {η : Measure α} [IsFiniteMeasure η]
    (hmap : (lam.withDensity (fun q ↦ ENNReal.ofReal (u q ^ 2))).map φ = η) :
    IsFiniteMeasure (lam.withDensity (fun q ↦ ENNReal.ofReal (u q ^ 2))) ∧
    Integrable (fun q ↦ u q ^ 2) lam ∧
    ∫ q, u q ^ 2 ∂lam = η.real univ := by
  have huniv : (lam.withDensity (fun q ↦ ENNReal.ofReal (u q ^ 2))) univ = η univ := by
    rw [← hmap, Measure.map_apply hφ .univ, preimage_univ]
  have hfin : IsFiniteMeasure (lam.withDensity (fun q ↦ ENNReal.ofReal (u q ^ 2))) :=
    ⟨huniv.symm ▸ measure_lt_top η univ⟩
  have hlint : ∫⁻ q, ENNReal.ofReal (u q ^ 2) ∂lam = η univ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ .univ, huniv]
  have hint : Integrable (fun q ↦ u q ^ 2) lam := by
    refine ⟨(hu_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q ↦ sq_nonneg (u q)), hlint]
    exact measure_lt_top η univ
  have heq : ∫ q, u q ^ 2 ∂lam = η.real univ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun q ↦ sq_nonneg (u q))
      (hu_meas.pow_const 2).aestronglyMeasurable, hlint, Measure.real_def]
  exact ⟨hfin, hint, heq⟩

private lemma integrable_mul_of_integrable_sq {Q : Type*} [MeasurableSpace Q]
    {lam : Measure Q} {u v : Q → ℝ} (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu_nn : ∀ q, 0 ≤ u q) (hv_nn : ∀ q, 0 ≤ v q)
    (hu2 : Integrable (fun q ↦ u q ^ 2) lam) (hv2 : Integrable (fun q ↦ v q ^ 2) lam) :
    Integrable (fun q ↦ u q * v q) lam :=
  ((hu2.add hv2).div_const 2).mono' (hu_meas.mul hv_meas).aestronglyMeasurable
    (Eventually.of_forall fun q ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hu_nn q) (hv_nn q))]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (u q - v q)])

private lemma prod_withDensity_eq_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (τ : Measure α) (τ' : Measure β) [IsFiniteMeasure τ] [IsFiniteMeasure τ']
    {u : α → ℝ≥0∞} {v : β → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v)
    [IsFiniteMeasure (τ.withDensity u)] [IsFiniteMeasure (τ'.withDensity v)] :
    IsFiniteMeasure ((τ.prod τ').withDensity fun p ↦ u p.1 * v p.2) ∧
      ((τ.prod τ').withDensity fun p ↦ u p.1 * v p.2) =
        (τ.withDensity u).prod (τ'.withDensity v) := by
  have hfin : IsFiniteMeasure ((τ.prod τ').withDensity fun p ↦ u p.1 * v p.2) := ⟨by
    rw [withDensity_apply _ .univ, setLIntegral_univ,
      lintegral_prod_mul (f := u) (g := v) hu.aemeasurable hv.aemeasurable,
      show ∫⁻ x, u x ∂τ = (τ.withDensity u) univ by
        rw [withDensity_apply _ .univ, setLIntegral_univ],
      show ∫⁻ y, v y ∂τ' = (τ'.withDensity v) univ by
        rw [withDensity_apply _ .univ, setLIntegral_univ]]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
  refine ⟨hfin, Measure.ext_prod fun {s t} hs ht ↦ ?_⟩
  have hf : Measurable fun p : α × β ↦ u p.1 * v p.2 :=
    (hu.comp measurable_fst).mul (hv.comp measurable_snd)
  rw [withDensity_apply _ (hs.prod ht),
    setLIntegral_prod (fun p : α × β ↦ u p.1 * v p.2) hf.aemeasurable,
    Measure.prod_prod, withDensity_apply _ hs, withDensity_apply _ ht]
  have hin : ∀ x, ∫⁻ y in t, u x * v y ∂τ' = u x * ∫⁻ y in t, v y ∂τ' :=
    fun x ↦ lintegral_const_mul (u x) (f := v) hv
  simp_rw [hin]
  exact lintegral_mul_const _ (f := u) hu

private lemma integral_genConeDist_sq_eq {Q : Type*} [MeasurableSpace Q] (lam : Measure Q)
    [IsFiniteMeasure lam] (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {u v : Q → ℝ} (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu_nn : ∀ q, 0 ≤ u q) (hv_nn : ∀ q, 0 ≤ v q)
    (hu2 : Integrable (fun q ↦ u q ^ 2) lam) (hv2 : Integrable (fun q ↦ v q ^ 2) lam)
    {w₁ w₂ : Q × Q → ℝ} (hw₁ : Measurable w₁) (hw₂ : Measurable w₂) :
    ∫ q : Q × Q, genConeDist δ Ω (.mkPoint (w₁ q) (u q.1 * u q.2))
        (.mkPoint (w₂ q) (v q.1 * v q.2)) ^ 2 ∂(lam.prod lam) =
      4 * δ ^ 2 * ((∫ q, u q ^ 2 ∂lam) ^ 2 + (∫ q, v q ^ 2 ∂lam) ^ 2) -
        8 * δ ^ 2 * ∫ q : Q × Q, Ω (|w₁ q - w₂ q| / (2 * δ)) *
          ((u q.1 * v q.1) * (u q.2 * v q.2)) ∂(lam.prod lam) := by
  have huv : Integrable (fun q ↦ u q * v q) lam :=
    integrable_mul_of_integrable_sq hu_meas hv_meas hu_nn hv_nn hu2 hv2
  have hΦm : Measurable fun q : Q × Q ↦ Ω (|w₁ q - w₂ q| / (2 * δ)) :=
    hΩ.measurable.comp ((continuous_abs.measurable.comp (hw₁.sub hw₂)).div_const _)
  have hcr : Integrable (fun q : Q × Q ↦ Ω (|w₁ q - w₂ q| / (2 * δ)) *
      ((u q.1 * v q.1) * (u q.2 * v q.2))) (lam.prod lam) := by
    refine (huv.mul_prod huv).mono' (hΦm.mul
      (((hu_meas.comp measurable_fst).mul (hv_meas.comp measurable_fst)).mul
        ((hu_meas.comp measurable_snd).mul (hv_meas.comp measurable_snd)))).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    have hnn : 0 ≤ (u q.1 * v q.1) * (u q.2 * v q.2) :=
      mul_nonneg (mul_nonneg (hu_nn q.1) (hv_nn q.1)) (mul_nonneg (hu_nn q.2) (hv_nn q.2))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΩ.nonneg _), abs_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (hΩ.le_one _)
  have hrew : ∀ q : Q × Q, genConeDist δ Ω (.mkPoint (w₁ q) (u q.1 * u q.2))
      (.mkPoint (w₂ q) (v q.1 * v q.2)) ^ 2 =
      4 * δ ^ 2 * (u q.1 ^ 2 * u q.2 ^ 2 + v q.1 ^ 2 * v q.2 ^ 2) -
        8 * δ ^ 2 * (Ω (|w₁ q - w₂ q| / (2 * δ)) * ((u q.1 * v q.1) * (u q.2 * v q.2))) := by
    intro q
    rw [genConeDist_mkPoint_sq hΩ δ (w₁ q) (w₂ q) (mul_nonneg (hu_nn q.1) (hu_nn q.2))
      (mul_nonneg (hv_nn q.1) (hv_nn q.2)), Real.dist_eq]
    ring
  simp_rw [hrew]
  rw [integral_sub (((hu2.mul_prod hu2).fun_add (hv2.mul_prod hv2)).const_mul _)
      (hcr.const_mul _),
    integral_const_mul, integral_const_mul, integral_add (hu2.mul_prod hu2) (hv2.mul_prod hv2),
    integral_prod_mul (fun q ↦ u q ^ 2) (fun q ↦ u q ^ 2),
    integral_prod_mul (fun q ↦ v q ^ 2) (fun q ↦ v q ^ 2), ← sq, ← sq]

private lemma prodHellingerPairing_eq_integral_of_map_withDensity
    {Q A B : Type*} [MeasurableSpace Q] [MeasurableSpace A] [MeasurableSpace B]
    {lam : Measure Q} [IsFiniteMeasure lam]
    {Φ : (A × B) × (A × B) → ℝ} (hΦ_meas : Measurable Φ) (hΦ_nn : ∀ p, 0 ≤ Φ p)
    {γ₀ γ₁ γ : Measure (A × B)} [IsFiniteMeasure γ₀] [IsFiniteMeasure γ₁] [IsFiniteMeasure γ]
    (h0 : γ₀ ≪ γ) (h1 : γ₁ ≪ γ)
    {φ : Q → A × B} (hφ : Measurable φ)
    {u v : Q → ℝ} (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu_nn : ∀ q, 0 ≤ u q) (hv_nn : ∀ q, 0 ≤ v q)
    (hu2 : Integrable (fun q ↦ u q ^ 2) lam) (hv2 : Integrable (fun q ↦ v q ^ 2) lam)
    (huv_map : (lam.withDensity (fun q ↦ ENNReal.ofReal (u q * v q))).map φ =
      γ.withDensity (fun p ↦ ENNReal.ofReal
        (Real.sqrt ((γ₀.rnDeriv γ p).toReal * (γ₁.rnDeriv γ p).toReal)))) :
    prodHellingerPairing Φ γ₀ γ₁ γ₀ γ₁ =
      ∫ q : Q × Q, Φ (φ q.1, φ q.2) * ((u q.1 * v q.1) * (u q.2 * v q.2)) ∂(lam.prod lam) := by
  have huv : Integrable (fun q ↦ u q * v q) lam :=
    integrable_mul_of_integrable_sq hu_meas hv_meas hu_nn hv_nn hu2 hv2
  let fQ : Q → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (u q * v q)
  let fAB : A × B → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
    (Real.sqrt ((γ₀.rnDeriv γ p).toReal * (γ₁.rnDeriv γ p).toReal))
  have hfQ : Measurable fQ := (hu_meas.mul hv_meas).ennreal_ofReal
  have hfAB : Measurable fAB :=
    (((Measure.measurable_rnDeriv γ₀ γ).ennreal_toReal.mul
      (Measure.measurable_rnDeriv γ₁ γ).ennreal_toReal).sqrt).ennreal_ofReal
  have hfinQ : IsFiniteMeasure (lam.withDensity fQ) := ⟨by
    rw [withDensity_apply _ .univ, setLIntegral_univ,
      ← hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun q ↦ mul_nonneg (hu_nn q) (hv_nn q))]
    exact huv.hasFiniteIntegral⟩
  have hfinAB : IsFiniteMeasure (γ.withDensity fAB) := by
    rw [← huv_map]; infer_instance
  obtain ⟨_, hprodQ⟩ := prod_withDensity_eq_prod lam lam hfQ hfQ
  obtain ⟨_, hprodAB⟩ := prod_withDensity_eq_prod γ γ hfAB hfAB
  have hmap_prod : ((lam.withDensity fQ).prod (lam.withDensity fQ)).map (Prod.map φ φ) =
      (γ.withDensity fAB).prod (γ.withDensity fAB) := by
    rw [← Measure.map_prod_map _ _ hφ hφ, huv_map]
  have hfAB2 : Measurable (fun p : (A × B) × (A × B) ↦ fAB p.1 * fAB p.2) :=
    (hfAB.comp measurable_fst).mul (hfAB.comp measurable_snd)
  have hfQ2 : Measurable (fun q : Q × Q ↦ fQ q.1 * fQ q.2) :=
    (hfQ.comp measurable_fst).mul (hfQ.comp measurable_snd)
  have hAB_eq : ∫ p, Φ p ∂((γ.withDensity fAB).prod (γ.withDensity fAB)) =
      prodHellingerPairing Φ γ₀ γ₁ γ₀ γ₁ := by
    rw [← hprodAB, integral_withDensity_eq_integral_toReal_smul hfAB2
      (Eventually.of_forall fun p ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top),
      prodHellingerPairing_eq_of_ac hΦ_meas hΦ_nn h0 h1 h0 h1]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only [fAB, smul_eq_mul]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]
    ring
  have hQ_eq : ∫ p, Φ p ∂((γ.withDensity fAB).prod (γ.withDensity fAB)) =
      ∫ q : Q × Q, Φ (φ q.1, φ q.2) * ((u q.1 * v q.1) * (u q.2 * v q.2)) ∂(lam.prod lam) := by
    rw [← hmap_prod, integral_map (hφ.prodMap hφ).aemeasurable hΦ_meas.aestronglyMeasurable,
      ← hprodQ, integral_withDensity_eq_integral_toReal_smul hfQ2
      (Eventually.of_forall fun q ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only [fQ, smul_eq_mul]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (hu_nn q.1) (hv_nn q.1)),
      ENNReal.toReal_ofReal (mul_nonneg (hu_nn q.2) (hv_nn q.2)), mul_comm, Prod.map_apply]
  exact hAB_eq.symm.trans hQ_eq

private lemma integral_le_prodHellingerPairing_map_sq
    {Q A B : Type*} [MeasurableSpace Q] [MeasurableSpace A] [MeasurableSpace B]
    {lam : Measure Q} [IsFiniteMeasure lam]
    {Φ : (A × B) × (A × B) → ℝ} (hΦ_meas : Measurable Φ) (hΦ_nn : ∀ p, 0 ≤ Φ p)
    (hΦ_bdd : ∀ p, |Φ p| ≤ 1)
    {φ : Q → A × B} (hφ : Measurable φ)
    {u v : Q → ℝ} (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu_nn : ∀ q, 0 ≤ u q) (hv_nn : ∀ q, 0 ≤ v q)
    (hu2 : Integrable (fun q ↦ u q ^ 2) lam) (hv2 : Integrable (fun q ↦ v q ^ 2) lam)
    [IsFiniteMeasure (lam.withDensity (fun q ↦ ENNReal.ofReal (u q ^ 2)))]
    [IsFiniteMeasure (lam.withDensity (fun q ↦ ENNReal.ofReal (v q ^ 2)))] :
    ∫ q : Q × Q, Φ (φ q.1, φ q.2) * ((u q.1 * v q.1) * (u q.2 * v q.2)) ∂(lam.prod lam) ≤
      prodHellingerPairing Φ
        ((lam.withDensity (fun q ↦ ENNReal.ofReal (u q ^ 2))).map φ)
        ((lam.withDensity (fun q ↦ ENNReal.ofReal (v q ^ 2))).map φ)
        ((lam.withDensity (fun q ↦ ENNReal.ofReal (u q ^ 2))).map φ)
        ((lam.withDensity (fun q ↦ ENNReal.ofReal (v q ^ 2))).map φ) := by
  set μ₀ := lam.withDensity (fun q ↦ ENNReal.ofReal (u q ^ 2))
  set μ₁ := lam.withDensity (fun q ↦ ENNReal.ofReal (v q ^ 2))
  set g : Q × Q → (A × B) × (A × B) := Prod.map φ φ
  have hg : Measurable g := hφ.prodMap hφ
  let fu : Q → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (u q ^ 2)
  let fv : Q → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (v q ^ 2)
  have hfu : Measurable fu := (hu_meas.pow_const 2).ennreal_ofReal
  have hfv : Measurable fv := (hv_meas.pow_const 2).ennreal_ofReal
  let f₀ : Q × Q → ℝ≥0∞ := fun q ↦ fu q.1 * fu q.2
  let f₁ : Q × Q → ℝ≥0∞ := fun q ↦ fv q.1 * fv q.2
  have hf₀ : Measurable f₀ := (hfu.comp measurable_fst).mul (hfu.comp measurable_snd)
  have hf₁ : Measurable f₁ := (hfv.comp measurable_fst).mul (hfv.comp measurable_snd)
  set P₀ := (lam.prod lam).withDensity f₀
  set P₁ := (lam.prod lam).withDensity f₁
  obtain ⟨hfinP₀, hP₀_eq⟩ := prod_withDensity_eq_prod lam lam hfu hfu
  obtain ⟨hfinP₁, hP₁_eq⟩ := prod_withDensity_eq_prod lam lam hfv hfv
  have hP₀_ac : P₀ ≪ lam.prod lam := withDensity_absolutelyContinuous _ _
  have hP₁_ac : P₁ ≪ lam.prod lam := withDensity_absolutelyContinuous _ _
  have hlin := lintegral_sqrt_rnDeriv_mul_le_map hP₀_ac hP₁_ac hg hΦ_meas.ennreal_ofReal
  have huv : Integrable (fun q ↦ u q * v q) lam :=
    integrable_mul_of_integrable_sq hu_meas hv_meas hu_nn hv_nn hu2 hv2
  have h_int_lhs : Integrable (fun q : Q × Q ↦
      Φ (g q) * ((u q.1 * v q.1) * (u q.2 * v q.2))) (lam.prod lam) := by
    refine (huv.mul_prod huv).mono' ((hΦ_meas.comp hg).mul
      (((hu_meas.comp measurable_fst).mul (hv_meas.comp measurable_fst)).mul
        ((hu_meas.comp measurable_snd).mul (hv_meas.comp measurable_snd)))).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    have hnn : 0 ≤ (u q.1 * v q.1) * (u q.2 * v q.2) :=
      mul_nonneg (mul_nonneg (hu_nn q.1) (hv_nn q.1)) (mul_nonneg (hu_nn q.2) (hv_nn q.2))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (hΦ_bdd (g q))
  have hlhs_eq : ENNReal.ofReal (∫ q : Q × Q,
      Φ (g q) * ((u q.1 * v q.1) * (u q.2 * v q.2)) ∂(lam.prod lam)) =
      ∫⁻ q, ENNReal.ofReal (Real.sqrt (P₀.rnDeriv (lam.prod lam) q).toReal *
        Real.sqrt (P₁.rnDeriv (lam.prod lam) q).toReal) * ENNReal.ofReal (Φ (g q))
        ∂(lam.prod lam) := by
    rw [ofReal_integral_eq_lintegral_ofReal h_int_lhs (Eventually.of_forall fun q ↦
      mul_nonneg (hΦ_nn (g q))
        (mul_nonneg (mul_nonneg (hu_nn q.1) (hv_nn q.1)) (mul_nonneg (hu_nn q.2) (hv_nn q.2))))]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_withDensity (lam.prod lam) hf₀,
      Measure.rnDeriv_withDensity (lam.prod lam) hf₁] with q h0q h1q
    rw [h0q, h1q]
    have h0q' : Real.sqrt (f₀ q).toReal = u q.1 * u q.2 := by
      dsimp only [f₀, fu]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
        ENNReal.toReal_ofReal (sq_nonneg _), ← mul_pow,
        Real.sqrt_sq (mul_nonneg (hu_nn q.1) (hu_nn q.2))]
    have h1q' : Real.sqrt (f₁ q).toReal = v q.1 * v q.2 := by
      dsimp only [f₁, fv]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
        ENNReal.toReal_ofReal (sq_nonneg _), ← mul_pow,
        Real.sqrt_sq (mul_nonneg (hv_nn q.1) (hv_nn q.2))]
    rw [h0q', h1q', ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hu_nn q.1) (hu_nn q.2))
      (mul_nonneg (hv_nn q.1) (hv_nn q.2)))]
    congr 1; ring
  have hrhs_eq : ENNReal.ofReal (∫ p : (A × B) × (A × B),
      Φ p * Real.sqrt ((P₀.map g).rnDeriv ((lam.prod lam).map g) p).toReal *
        Real.sqrt ((P₁.map g).rnDeriv ((lam.prod lam).map g) p).toReal
        ∂((lam.prod lam).map g)) =
      ∫⁻ p, ENNReal.ofReal (Real.sqrt ((P₀.map g).rnDeriv ((lam.prod lam).map g) p).toReal *
        Real.sqrt ((P₁.map g).rnDeriv ((lam.prod lam).map g) p).toReal) * ENNReal.ofReal (Φ p)
        ∂((lam.prod lam).map g) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (integrable_hellinger_integrand hΦ_meas hΦ_bdd (P₀.map g) (P₁.map g) ((lam.prod lam).map g))
      (Eventually.of_forall fun p ↦
        mul_nonneg (mul_nonneg (hΦ_nn p) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))]
    refine lintegral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [mul_assoc, ENNReal.ofReal_mul (hΦ_nn p), mul_comm]
  have hle : ∫ q : Q × Q, Φ (g q) * ((u q.1 * v q.1) * (u q.2 * v q.2)) ∂(lam.prod lam) ≤
      ∫ p : (A × B) × (A × B),
        Φ p * Real.sqrt ((P₀.map g).rnDeriv ((lam.prod lam).map g) p).toReal *
          Real.sqrt ((P₁.map g).rnDeriv ((lam.prod lam).map g) p).toReal
          ∂((lam.prod lam).map g) := by
    refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun p ↦
      mul_nonneg (mul_nonneg (hΦ_nn p) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).1 ?_
    rw [hlhs_eq, hrhs_eq]
    exact hlin
  have hpair : ∫ p : (A × B) × (A × B),
      Φ p * Real.sqrt ((P₀.map g).rnDeriv ((lam.prod lam).map g) p).toReal *
        Real.sqrt ((P₁.map g).rnDeriv ((lam.prod lam).map g) p).toReal
        ∂((lam.prod lam).map g) =
      prodHellingerPairing Φ (μ₀.map φ) (μ₁.map φ) (μ₀.map φ) (μ₁.map φ) := by
    have hmapP₀ : P₀.map g = (μ₀.map φ).prod (μ₀.map φ) := by
      dsimp only [P₀, f₀]
      rw [hP₀_eq, Measure.map_prod_map _ _ hφ hφ]
    have hmapP₁ : P₁.map g = (μ₁.map φ).prod (μ₁.map φ) := by
      dsimp only [P₁, f₁]
      rw [hP₁_eq, Measure.map_prod_map _ _ hφ hφ]
    rw [← hellingerPairing_eq_of_ac hΦ_meas hΦ_nn (hP₀_ac.map hg) (hP₁_ac.map hg),
      hmapP₀, hmapP₁, prodHellingerPairing_eq_hellingerPairing_prod hΦ_meas hΦ_nn]
  exact hle.trans_eq hpair

/-! ### 4. Lemma 4: Gluing Lemma Cone-Integral Estimates -/

/-- **Gluing Lemma Cone-Integral Estimates**: for any common parametrization
`(Q, lam, pX, pY, pZ, a, b, c)` satisfying the six gluing identities of
`gluing_lemma_semiCouplings`, the pushed-forward pair `(γ₀XZ, γ₁XZ)` is a semi-coupling
between `NX.μ` and `NZ.μ`, the `CGW` losses for `(NX, NY)` and `(NY, NZ)` equal their
cone-distance squared integrals over `(Q × Q, lam.prod lam)`, and the `CGW` loss for
`(NX, NZ)` is bounded above by the corresponding cone-distance squared integral. -/
theorem gluing_lemma_estimates
    (δ : ℝ) {Ω : ℝ → ℝ} (hΩ : IsConeKernel Ω)
    {NX : MeasureNetwork.{u}} {NY : MeasureNetwork.{v}} {NZ : MeasureNetwork.{w}}
    {γ₀XY γ₁XY γXY : Measure (NX.Carrier × NY.Carrier)} [IsFiniteMeasure γXY]
    {γ₀YZ γ₁YZ γYZ : Measure (NY.Carrier × NZ.Carrier)} [IsFiniteMeasure γYZ]
    (hXY : IsHeteroSemiCoupling γ₀XY γ₁XY NX.μ NY.μ)
    (hYZ : IsHeteroSemiCoupling γ₀YZ γ₁YZ NY.μ NZ.μ)
    (h0XY : γ₀XY ≪ γXY) (h1XY : γ₁XY ≪ γXY)
    (h0YZ : γ₀YZ ≪ γYZ) (h1YZ : γ₁YZ ≪ γYZ)
    {Q : Type*} [MeasurableSpace Q] {lam : Measure Q} [IsFiniteMeasure lam]
    {pX : Q → NX.Carrier} {pY : Q → NY.Carrier} {pZ : Q → NZ.Carrier}
    (hpX : Measurable pX) (hpY : Measurable pY) (hpZ : Measurable pZ)
    {a b c : Q → ℝ} (ha_meas : Measurable a) (hb_meas : Measurable b) (hc_meas : Measurable c)
    (ha_nn : ∀ q, 0 ≤ a q) (hb_nn : ∀ q, 0 ≤ b q) (hc_nn : ∀ q, 0 ≤ c q)
    (h1 : (lam.withDensity (fun q ↦ ENNReal.ofReal (a q ^ 2))).map (fun q ↦ (pX q, pY q)) = γ₀XY)
    (h2 : (lam.withDensity (fun q ↦ ENNReal.ofReal (b q ^ 2))).map (fun q ↦ (pX q, pY q)) = γ₁XY)
    (h3 : (lam.withDensity (fun q ↦ ENNReal.ofReal (a q * b q))).map (fun q ↦ (pX q, pY q)) =
      γXY.withDensity (fun p ↦ ENNReal.ofReal
        (Real.sqrt ((γ₀XY.rnDeriv γXY p).toReal * (γ₁XY.rnDeriv γXY p).toReal))))
    (h4 : (lam.withDensity (fun q ↦ ENNReal.ofReal (b q ^ 2))).map (fun q ↦ (pY q, pZ q)) = γ₀YZ)
    (h5 : (lam.withDensity (fun q ↦ ENNReal.ofReal (c q ^ 2))).map (fun q ↦ (pY q, pZ q)) = γ₁YZ)
    (h6 : (lam.withDensity (fun q ↦ ENNReal.ofReal (b q * c q))).map (fun q ↦ (pY q, pZ q)) =
      γYZ.withDensity (fun p ↦ ENNReal.ofReal
        (Real.sqrt ((γ₀YZ.rnDeriv γYZ p).toReal * (γ₁YZ.rnDeriv γYZ p).toReal)))) :
    let γ₀XZ := (lam.withDensity (fun q ↦ ENNReal.ofReal (a q ^ 2))).map (fun q ↦ (pX q, pZ q))
    let γ₁XZ := (lam.withDensity (fun q ↦ ENNReal.ofReal (c q ^ 2))).map (fun q ↦ (pX q, pZ q))
    IsHeteroSemiCoupling γ₀XZ γ₁XZ NX.μ NZ.μ ∧
    cgwLoss δ Ω NX NY γ₀XY γ₁XY =
      ∫ q : Q × Q, genConeDist δ Ω (.mkPoint (NX.ω (pX q.1, pX q.2)) (a q.1 * a q.2))
        (.mkPoint (NY.ω (pY q.1, pY q.2)) (b q.1 * b q.2)) ^ 2 ∂(lam.prod lam) ∧
    cgwLoss δ Ω NY NZ γ₀YZ γ₁YZ =
      ∫ q : Q × Q, genConeDist δ Ω (.mkPoint (NY.ω (pY q.1, pY q.2)) (b q.1 * b q.2))
        (.mkPoint (NZ.ω (pZ q.1, pZ q.2)) (c q.1 * c q.2)) ^ 2 ∂(lam.prod lam) ∧
    cgwLoss δ Ω NX NZ γ₀XZ γ₁XZ ≤
      ∫ q : Q × Q, genConeDist δ Ω (.mkPoint (NX.ω (pX q.1, pX q.2)) (a q.1 * a q.2))
        (.mkPoint (NZ.ω (pZ q.1, pZ q.2)) (c q.1 * c q.2)) ^ 2 ∂(lam.prod lam) := by
  intro γ₀XZ γ₁XZ
  have : IsFiniteMeasure γ₀XY := hXY.isFiniteMeasure_fst
  have : IsFiniteMeasure γ₁XY := hXY.isFiniteMeasure_snd
  have : IsFiniteMeasure γ₀YZ := hYZ.isFiniteMeasure_fst
  have : IsFiniteMeasure γ₁YZ := hYZ.isFiniteMeasure_snd
  have hπXY : Measurable (fun q ↦ (pX q, pY q)) := hpX.prodMk hpY
  have hπYZ : Measurable (fun q ↦ (pY q, pZ q)) := hpY.prodMk hpZ
  have hπXZ : Measurable (fun q ↦ (pX q, pZ q)) := hpX.prodMk hpZ
  obtain ⟨hfin_a, ha2, hint_a⟩ := integrable_sq_and_integral_eq ha_meas hπXY h1
  obtain ⟨_, hb2, hint_b_XY⟩ := integrable_sq_and_integral_eq hb_meas hπXY h2
  obtain ⟨_, _, hint_b_YZ⟩ := integrable_sq_and_integral_eq hb_meas hπYZ h4
  obtain ⟨hfin_c, hc2, hint_c⟩ := integrable_sq_and_integral_eq hc_meas hπYZ h5
  have hXZ : IsHeteroSemiCoupling γ₀XZ γ₁XZ NX.μ NZ.μ := by
    refine ⟨?_, ?_⟩
    · dsimp only [γ₀XZ]
      rw [Measure.map_map measurable_fst hπXZ,
        show Prod.fst ∘ (fun q ↦ (pX q, pZ q)) = Prod.fst ∘ (fun q ↦ (pX q, pY q)) from rfl,
        ← Measure.map_map measurable_fst hπXY, h1, hXY.fst_eq]
    · dsimp only [γ₁XZ]
      rw [Measure.map_map measurable_snd hπXZ,
        show Prod.snd ∘ (fun q ↦ (pX q, pZ q)) = Prod.snd ∘ (fun q ↦ (pY q, pZ q)) from rfl,
        ← Measure.map_map measurable_snd hπYZ, h5, hYZ.snd_eq]
  have hwX : Measurable (fun q : Q × Q ↦ NX.ω (pX q.1, pX q.2)) :=
    NX.measurable_ω.comp ((hpX.comp measurable_fst).prodMk (hpX.comp measurable_snd))
  have hwY : Measurable (fun q : Q × Q ↦ NY.ω (pY q.1, pY q.2)) :=
    NY.measurable_ω.comp ((hpY.comp measurable_fst).prodMk (hpY.comp measurable_snd))
  have hwZ : Measurable (fun q : Q × Q ↦ NZ.ω (pZ q.1, pZ q.2)) :=
    NZ.measurable_ω.comp ((hpZ.comp measurable_fst).prodMk (hpZ.comp measurable_snd))
  refine ⟨hXZ, ?_, ?_, ?_⟩
  · rw [integral_genConeDist_sq_eq lam δ hΩ ha_meas hb_meas ha_nn hb_nn ha2 hb2 hwX hwY,
      hint_a, hint_b_XY, hXY.real_univ_left, hXY.real_univ_right,
      cgwLoss_eq_prodHellingerPairing δ hΩ hXY,
      prodHellingerPairing_eq_integral_of_map_withDensity
        (measurable_cgwDistortionKernel δ NX NY hΩ)
        (fun q ↦ cgwDistortionKernel_apply .. ▸ hΩ.nonneg _) h0XY h1XY hπXY
        ha_meas hb_meas ha_nn hb_nn ha2 hb2 h3]
    simp_rw [cgwDistortionKernel_apply]
  · rw [integral_genConeDist_sq_eq lam δ hΩ hb_meas hc_meas hb_nn hc_nn hb2 hc2 hwY hwZ,
      hint_b_YZ, hint_c, hYZ.real_univ_left, hYZ.real_univ_right,
      cgwLoss_eq_prodHellingerPairing δ hΩ hYZ,
      prodHellingerPairing_eq_integral_of_map_withDensity
        (measurable_cgwDistortionKernel δ NY NZ hΩ)
        (fun q ↦ cgwDistortionKernel_apply .. ▸ hΩ.nonneg _) h0YZ h1YZ hπYZ
        hb_meas hc_meas hb_nn hc_nn hb2 hc2 h6]
    simp_rw [cgwDistortionKernel_apply]
  · rw [integral_genConeDist_sq_eq lam δ hΩ ha_meas hc_meas ha_nn hc_nn ha2 hc2 hwX hwZ,
      hint_a, hint_c, hXY.real_univ_left, hYZ.real_univ_right,
      cgwLoss_eq_prodHellingerPairing δ hΩ hXZ]
    have hle := integral_le_prodHellingerPairing_map_sq
      (measurable_cgwDistortionKernel δ NX NZ hΩ)
      (fun q ↦ cgwDistortionKernel_apply .. ▸ hΩ.nonneg _)
      (fun q ↦ (abs_of_nonneg (cgwDistortionKernel_apply .. ▸ hΩ.nonneg _)).trans_le
        (cgwDistortionKernel_apply .. ▸ hΩ.le_one _))
      hπXZ ha_meas hc_meas ha_nn hc_nn ha2 hc2
    simp_rw [cgwDistortionKernel_apply] at hle
    have h8 : 0 ≤ 8 * δ ^ 2 := by positivity
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hle h8) _

end Papers.arxiv_2508_10888
