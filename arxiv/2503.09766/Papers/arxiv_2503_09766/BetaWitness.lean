/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo O. De Carvalho, Fábio P. Machado,
   "Frog model on Z with random survival parameter", arXiv:2503.09766,
   https://arxiv.org/abs/2503.09766, DOI: https://doi.org/10.1016/j.spa.2025.104856. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.09766/README.md.
-/

public import Papers.arxiv_2503_09766.Defs
public import Papers.arxiv_2503_09766.EulerBetaLimits
import Papers.arxiv_2503_09766.GeomWalkDisp
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Canonical Beta Frog Process Witness and Particle-Count Examples

This module constructs the canonical product probability space `BetaFrogSpace` and measure
`betaFrogMeasure α β μ_η` satisfying `IsBetaFrogProcess`, together with concrete initial
particle-count distributions (`Measure.dirac 1` with `E(η) = 1` and `heavyTailNatMeasure` with
`E(η) = ∞` and `P(η = 0) = 1 / 2`) and the boundary evaluation `frogBetaCritAlpha 1 < 2` for
`arXiv:2503.09766` (`beta-ressubmissao_SPA-02Out.tex`).

## Main declarations

- **Geometric lifetime Markov kernel**:
  - `geomLifetimeKernel`, `geomLifetimeKernel_apply`, `instIsMarkovKernelGeomLifetimeKernel`.
- **Canonical product space and Beta frog process**:
  - `BetaFrogSpace`, `betaFrogSiteMeasure`, `betaFrogMeasure`, `betaFrogPi`, `betaFrogLifetime`,
    `betaFrogEta`, `betaFrogWalk`, `hasLaw_betaFrogEta`, `isBetaFrogProcess_betaFrogMeasure`.
- **Concrete initial particle-count witnesses and Beta boundary check**:
  - `lintegral_betaFrogEta_diracOne`, `prob_betaFrogEta_zero_diracOne_lt_one`,
    `heavyTailNatMeasure`, `instIsProbabilityMeasureHeavyTailNatMeasure`,
    `lintegral_betaFrogEta_heavyTail`, `prob_betaFrogEta_zero_heavyTail_lt_one`,
    `frogBetaCritAlpha_one_lt_two`.

## Source correspondence

- Geometric and Beta frog model existence (`beta-ressubmissao_SPA-02Out.tex`, lines 135–158):
  `geomLifetimeKernel`, `BetaFrogSpace`, `betaFrogMeasure`, `isBetaFrogProcess_betaFrogMeasure`.
- Finite vs. infinite mean particle-count regimes (Remark 1.4 / Theorem 1.5, lines 160–182):
  `lintegral_betaFrogEta_diracOne`, `prob_betaFrogEta_zero_diracOne_lt_one`,
  `heavyTailNatMeasure`, `lintegral_betaFrogEta_heavyTail`,
  `prob_betaFrogEta_zero_heavyTail_lt_one`, `frogBetaCritAlpha_one_lt_two`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_09766

/-! ### Geometric lifetime Markov kernel -/

private lemma measurable_geomLifetimeMeasure_singleton (l : ℕ∞) :
    Measurable fun p : ℝ ↦ geomLifetimeMeasure p {l} := by
  have h_atom : (fun p : ℝ ↦ geomLifetimeMeasure p {l}) =
      fun p : ℝ ↦
        if p ∈ Set.Ioo (0 : ℝ) 1 then
          ENNReal.ofReal ((1 - p) * p ^ l.toNat) * (if l = ⊤ then 0 else 1)
        else if p = 1 then (if l = ⊤ then 1 else 0) else (if l = 0 then 1 else 0) := by
    ext p
    by_cases h1 : p ∈ Set.Ioo (0 : ℝ) 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      cases l with
      | top => simpa using geomLifetimeMeasure_top_singleton h1.1 h1.2
      | coe k => simpa using geomLifetimeMeasure_singleton_natCast h1.1 h1.2 k
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      by_cases h2 : p = 1
      · subst h2
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, geomLifetimeMeasure_one,
          Measure.dirac_apply' _ MeasurableSet.of_discrete]
        simp [Pi.single_apply, eq_comm]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, geomLifetimeMeasure_def]
        split_ifs with h0 h0' <;>
          simp_all [Measure.dirac_apply' _ MeasurableSet.of_discrete, eq_comm]
  rw [h_atom]
  refine Measurable.ite measurableSet_Ioo (by fun_prop)
    (Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const)

private lemma measurable_geomLifetimeMeasure :
    Measurable (geomLifetimeMeasure : ℝ → Measure ℕ∞) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have hs_eq : ∀ p : ℝ,
      geomLifetimeMeasure p s =
        ∑' l : ℕ∞, if l ∈ s then geomLifetimeMeasure p {l} else 0 := by
    intro p
    let f : ℕ∞ → Set ℕ∞ := fun l ↦ if l ∈ s then {l} else ∅
    have hf_union : s = ⋃ l : ℕ∞, f l := by
      ext l
      simp only [Set.mem_iUnion, f]
      refine ⟨fun hl ↦ ⟨l, by simp [hl]⟩, ?_⟩
      rintro ⟨l', hl'⟩
      by_cases h : l' ∈ s
      · simp only [h, ↓reduceIte, Set.mem_singleton_iff] at hl'
        exact hl' ▸ h
      · simp [h] at hl'
    have hf_disj : Pairwise fun a b ↦ Disjoint (f a) (f b) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro x hxa hxb
      dsimp only [f] at hxa hxb
      split_ifs at hxa <;> split_ifs at hxb
      · exact hab ((Set.mem_singleton_iff.mp hxa).symm.trans (Set.mem_singleton_iff.mp hxb))
      all_goals exact Set.notMem_empty x ‹_›
    conv_lhs => rw [hf_union]
    rw [measure_iUnion hf_disj fun _ ↦ MeasurableSet.of_discrete]
    refine tsum_congr fun l ↦ ?_
    by_cases hl : l ∈ s <;> simp [f, hl]
  simp_rw [hs_eq]
  refine Measurable.tsum fun l ↦ ?_
  by_cases hl : l ∈ s
  · simpa [hl] using measurable_geomLifetimeMeasure_singleton l
  · simp [hl]

/-- Markov kernel `p ↦ geomLifetimeMeasure p` from `ℝ` to `ℕ∞`. -/
noncomputable def geomLifetimeKernel : Kernel ℝ ℕ∞ :=
  Kernel.mk geomLifetimeMeasure measurable_geomLifetimeMeasure

/-- Pointwise evaluation of `geomLifetimeKernel`. -/
@[simp]
theorem geomLifetimeKernel_apply (p : ℝ) :
    geomLifetimeKernel p = geomLifetimeMeasure p := by
  rw [geomLifetimeKernel, Kernel.coe_mk]

/-- `geomLifetimeKernel` is a Markov kernel on `ℝ → Measure ℕ∞`. -/
instance instIsMarkovKernelGeomLifetimeKernel : IsMarkovKernel geomLifetimeKernel where
  isProbabilityMeasure p := by
    rw [geomLifetimeKernel_apply]
    infer_instance

/-! ### Canonical product space and Beta frog process -/

/-- Canonical product sample space pairing `(π, L)` and `(η, S)`. -/
abbrev BetaFrogSpace : Type :=
  (ℤ × ℕ → ℝ × ℕ∞) × ((ℤ → ℕ) × (ℤ × ℕ → ℕ → ℤ))

/-- Joint single-site distribution of `(π_{x,i}, L_{x,i})` under `Beta(α, β)` survival parameter
and geometric lifetime kernel. -/
noncomputable def betaFrogSiteMeasure (α β : ℝ) : Measure (ℝ × ℕ∞) :=
  betaMeasure α β ⊗ₘ geomLifetimeKernel

private noncomputable abbrev walkLaw0 : Measure (ℕ → ℤ) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
    (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩)

private noncomputable abbrev sitePiMeasure (α β : ℝ) : Measure (ℤ × ℕ → ℝ × ℕ∞) :=
  Measure.infinitePi (fun _ : ℤ × ℕ ↦ betaFrogSiteMeasure α β)

private noncomputable abbrev etaPiMeasure (μ_η : Measure ℕ) : Measure (ℤ → ℕ) :=
  Measure.infinitePi (fun _ : ℤ ↦ μ_η)

private noncomputable abbrev walkPiMeasure : Measure (ℤ × ℕ → ℕ → ℤ) :=
  Measure.infinitePi (fun _ : ℤ × ℕ ↦ walkLaw0)

/-- Canonical product probability measure for the Beta frog model with initial particle
distribution `μ_η`. -/
noncomputable def betaFrogMeasure (α β : ℝ) (μ_η : Measure ℕ) : Measure BetaFrogSpace :=
  (sitePiMeasure α β).prod ((etaPiMeasure μ_η).prod walkPiMeasure)

/-- Survival parameter `π_{x,i}` on `BetaFrogSpace`. -/
def betaFrogPi (ω : BetaFrogSpace) (x : ℤ) (i : ℕ) : ℝ :=
  (ω.1 (x, i)).1

/-- Definitional unfolding of `betaFrogPi`. -/
theorem betaFrogPi_def :
    betaFrogPi = fun (ω : BetaFrogSpace) (x : ℤ) (i : ℕ) ↦ (ω.1 (x, i)).1 := by
  ext ω x i; rw [betaFrogPi]

/-- Evaluation of `betaFrogPi` at a sample point. -/
@[simp]
theorem betaFrogPi_apply (ω : BetaFrogSpace) (x : ℤ) (i : ℕ) :
    betaFrogPi ω x i = (ω.1 (x, i)).1 := by
  rw [betaFrogPi]

/-- Particle lifetime `L_{x,i}` on `BetaFrogSpace`. -/
def betaFrogLifetime (ω : BetaFrogSpace) (x : ℤ) (i : ℕ) : ℕ∞ :=
  (ω.1 (x, i)).2

/-- Definitional unfolding of `betaFrogLifetime`. -/
theorem betaFrogLifetime_def :
    betaFrogLifetime = fun (ω : BetaFrogSpace) (x : ℤ) (i : ℕ) ↦ (ω.1 (x, i)).2 := by
  ext ω x i; rw [betaFrogLifetime]

/-- Evaluation of `betaFrogLifetime` at a sample point. -/
@[simp]
theorem betaFrogLifetime_apply (ω : BetaFrogSpace) (x : ℤ) (i : ℕ) :
    betaFrogLifetime ω x i = (ω.1 (x, i)).2 := by
  rw [betaFrogLifetime]

/-- Initial particle count `η_x` at vertex `x` on `BetaFrogSpace`. -/
def betaFrogEta (ω : BetaFrogSpace) (x : ℤ) : ℕ :=
  ω.2.1 x

/-- Definitional unfolding of `betaFrogEta`. -/
theorem betaFrogEta_def :
    betaFrogEta = fun (ω : BetaFrogSpace) (x : ℤ) ↦ ω.2.1 x := by
  ext ω x; rw [betaFrogEta]

/-- Evaluation of `betaFrogEta` at a sample point. -/
@[simp]
theorem betaFrogEta_apply (ω : BetaFrogSpace) (x : ℤ) :
    betaFrogEta ω x = ω.2.1 x := by
  rw [betaFrogEta]

/-- Random walk trajectory `S_{x,i}(n)` starting pointwise at `x` on `BetaFrogSpace`. -/
def betaFrogWalk (ω : BetaFrogSpace) (x : ℤ) (i n : ℕ) : ℤ :=
  x + (ω.2.2 (x, i) n - ω.2.2 (x, i) 0)

/-- Definitional unfolding of `betaFrogWalk`. -/
theorem betaFrogWalk_def :
    betaFrogWalk =
      fun (ω : BetaFrogSpace) (x : ℤ) (i n : ℕ) ↦ x + (ω.2.2 (x, i) n - ω.2.2 (x, i) 0) := by
  ext ω x i n; rw [betaFrogWalk]

/-- Evaluation of `betaFrogWalk` at a sample point. -/
@[simp]
theorem betaFrogWalk_apply (ω : BetaFrogSpace) (x : ℤ) (i n : ℕ) :
    betaFrogWalk ω x i n = x + (ω.2.2 (x, i) n - ω.2.2 (x, i) 0) := by
  rw [betaFrogWalk]

private lemma isProbabilityMeasure_site {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (betaFrogSiteMeasure α β) := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  rw [betaFrogSiteMeasure]
  infer_instance

private lemma mp_sitePi {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ_η : Measure ℕ)
    [IsProbabilityMeasure μ_η] :
    MeasurePreserving (Prod.fst : BetaFrogSpace → ℤ × ℕ → ℝ × ℕ∞)
      (betaFrogMeasure α β μ_η) (sitePiMeasure α β) := by
  let _ : IsProbabilityMeasure (betaFrogSiteMeasure α β) := isProbabilityMeasure_site hα hβ
  rw [betaFrogMeasure]
  exact measurePreserving_fst

private lemma mp_etaPi {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ_η : Measure ℕ)
    [IsProbabilityMeasure μ_η] :
    MeasurePreserving (fun ω : BetaFrogSpace ↦ ω.2.1)
      (betaFrogMeasure α β μ_η) (etaPiMeasure μ_η) := by
  let _ : IsProbabilityMeasure (betaFrogSiteMeasure α β) := isProbabilityMeasure_site hα hβ
  rw [betaFrogMeasure]
  exact (measurePreserving_fst (μ := etaPiMeasure μ_η) (ν := walkPiMeasure)).comp
    measurePreserving_snd

private lemma mp_walkPi {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ_η : Measure ℕ)
    [IsProbabilityMeasure μ_η] :
    MeasurePreserving (fun ω : BetaFrogSpace ↦ ω.2.2)
      (betaFrogMeasure α β μ_η) walkPiMeasure := by
  let _ : IsProbabilityMeasure (betaFrogSiteMeasure α β) := isProbabilityMeasure_site hα hβ
  rw [betaFrogMeasure]
  exact (measurePreserving_snd (μ := etaPiMeasure μ_η) (ν := walkPiMeasure)).comp
    measurePreserving_snd

private lemma mp_site_at {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ_η : Measure ℕ)
    [IsProbabilityMeasure μ_η] (x : ℤ) (i : ℕ) :
    MeasurePreserving (fun ω : BetaFrogSpace ↦ ω.1 (x, i))
      (betaFrogMeasure α β μ_η) (betaFrogSiteMeasure α β) := by
  let _ : IsProbabilityMeasure (betaFrogSiteMeasure α β) := isProbabilityMeasure_site hα hβ
  exact (measurePreserving_eval_infinitePi _ (x, i)).comp (mp_sitePi hα hβ μ_η)

private lemma hasLaw_betaFrogPi_at {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ_η : Measure ℕ)
    [IsProbabilityMeasure μ_η] (x : ℤ) (i : ℕ) :
    HasLaw (fun ω ↦ betaFrogPi ω x i) (betaMeasure α β) (betaFrogMeasure α β μ_η) := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have hfst : MeasurePreserving Prod.fst (betaFrogSiteMeasure α β) (betaMeasure α β) :=
    ⟨measurable_fst, by rw [betaFrogSiteMeasure, ← Measure.fst, Measure.fst_compProd]⟩
  have hmp := hfst.comp (mp_site_at hα hβ μ_η x i)
  have heq : (fun ω : BetaFrogSpace ↦ betaFrogPi ω x i) = fun ω ↦ (ω.1 (x, i)).1 := by
    ext ω; rw [betaFrogPi_apply]
  rw [heq]
  exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩

private lemma hasLaw_betaFrogEta_at {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ_η : Measure ℕ)
    [IsProbabilityMeasure μ_η] (x : ℤ) :
    HasLaw (fun ω ↦ betaFrogEta ω x) μ_η (betaFrogMeasure α β μ_η) := by
  have hmp := (measurePreserving_eval_infinitePi (fun _ : ℤ ↦ μ_η) x).comp
    (mp_etaPi hα hβ μ_η)
  have heq : (fun ω : BetaFrogSpace ↦ betaFrogEta ω x) = fun ω ↦ ω.2.1 x := by
    ext ω; rw [betaFrogEta_apply]
  rw [heq]
  exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩

/-- Under `betaFrogMeasure α β μ_η`, the origin particle count `betaFrogEta · 0` has law `μ_η`. -/
theorem hasLaw_betaFrogEta {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ_η : Measure ℕ)
    [IsProbabilityMeasure μ_η] :
    HasLaw (fun ω ↦ betaFrogEta ω 0) μ_η (betaFrogMeasure α β μ_η) :=
  hasLaw_betaFrogEta_at hα hβ μ_η 0

private lemma measurePreserving_iIndepFun {ι Ω₁ Ω₂ : Type*} {β : ι → Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [∀ i, MeasurableSpace (β i)]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {φ : Ω₁ → Ω₂} (hφ : MeasurePreserving φ P₁ P₂)
    {X : ∀ i, Ω₂ → β i} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P₂) :
    iIndepFun (fun i ω ↦ X i (φ ω)) P₁ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hmeas : ∀ i ∈ S, MeasurableSet (X i ⁻¹' sets i) := fun i hi ↦ hX i (hsets i hi)
  have hbi := hφ.measure_preimage (Finset.measurableSet_biInter S hmeas).nullMeasurableSet
  have hpre : (⋂ i ∈ S, (fun ω ↦ X i (φ ω)) ⁻¹' sets i) =
      φ ⁻¹' (⋂ i ∈ S, X i ⁻¹' sets i) := by
    ext ω; simp
  rw [hpre, hbi, hind.measure_inter_preimage_eq_mul S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  exact (hφ.measure_preimage (hX i (hsets i hi)).nullMeasurableSet).symm

private lemma measurePreserving_indepFun {Ω₁ Ω₂ β γ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace β] [MeasurableSpace γ]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {φ : Ω₁ → Ω₂} (hφ : MeasurePreserving φ P₁ P₂)
    {X : Ω₂ → β} {Y : Ω₂ → γ} (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y P₂) :
    IndepFun (X ∘ φ) (Y ∘ φ) P₁ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [Set.preimage_comp, Set.preimage_comp, ← Set.preimage_inter,
    hφ.measure_preimage ((hX hs).inter (hY ht)).nullMeasurableSet,
    hφ.measure_preimage (hX hs).nullMeasurableSet,
    hφ.measure_preimage (hY ht).nullMeasurableSet]
  exact hind.measure_inter_preimage_eq_mul s t hs ht

private def shiftWalk (x : ℤ) (w : ℕ → ℤ) : ℕ → ℤ :=
  fun n ↦ x + (w n - w 0)

private lemma measurable_shiftWalk (x : ℤ) : Measurable (shiftWalk x) :=
  measurable_pi_iff.mpr fun n ↦
    measurable_const.add ((measurable_pi_apply n).sub (measurable_pi_apply 0))

/-- The canonical product measure `betaFrogMeasure α β μ_η` realizes `IsBetaFrogProcess`. -/
theorem isBetaFrogProcess_betaFrogMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ_η : Measure ℕ)
    [IsProbabilityMeasure μ_η] :
    IsBetaFrogProcess (betaFrogMeasure α β μ_η)
      betaFrogEta betaFrogLifetime betaFrogWalk betaFrogPi α β := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  let _ : IsProbabilityMeasure (betaFrogSiteMeasure α β) := isProbabilityMeasure_site hα hβ
  let P := betaFrogMeasure α β μ_η
  have hP_prob : IsProbabilityMeasure P := by
    dsimp [P]
    rw [betaFrogMeasure]
    infer_instance
  have hmeas_η : ∀ x, Measurable (fun ω ↦ betaFrogEta ω x) := fun x ↦ by
    simp_rw [betaFrogEta_apply]; fun_prop
  have hmeas_π : ∀ x i, Measurable (fun ω ↦ betaFrogPi ω x i) := fun x i ↦ by
    simp_rw [betaFrogPi_apply]; fun_prop
  have hmeas_L : ∀ x i, Measurable (fun ω ↦ betaFrogLifetime ω x i) := fun x i ↦ by
    simp_rw [betaFrogLifetime_apply]; fun_prop
  have hmeas_S : ∀ x i n, Measurable (fun ω ↦ betaFrogWalk ω x i n) := fun x i n ↦ by
    simp_rw [betaFrogWalk_apply]; fun_prop
  have hiIndep_η : iIndepFun (fun x ω ↦ betaFrogEta ω x) P := by
    rw [show (fun x (ω : BetaFrogSpace) ↦ betaFrogEta ω x) = fun x ω ↦ ω.2.1 x by
      ext x ω; rw [betaFrogEta_apply]]
    exact measurePreserving_iIndepFun (mp_etaPi hα hβ μ_η) (fun x ↦ measurable_pi_apply x)
      (iIndepFun_infinitePi fun _ ↦ measurable_id)
  have hiIndep_π : iIndepFun (fun p : ℤ × ℕ ↦ fun ω ↦ betaFrogPi ω p.1 p.2) P := by
    rw [show (fun (p : ℤ × ℕ) (ω : BetaFrogSpace) ↦ betaFrogPi ω p.1 p.2) =
        fun p ω ↦ (ω.1 p).1 by
      ext p ω; rw [betaFrogPi_apply]]
    exact measurePreserving_iIndepFun (mp_sitePi hα hβ μ_η)
      (fun p ↦ measurable_fst.comp (measurable_pi_apply p))
      (iIndepFun_infinitePi fun _ ↦ measurable_fst)
  have hiIndep_L : iIndepFun (fun p : ℤ × ℕ ↦ fun ω ↦ betaFrogLifetime ω p.1 p.2) P := by
    rw [show (fun (p : ℤ × ℕ) (ω : BetaFrogSpace) ↦ betaFrogLifetime ω p.1 p.2) =
        fun p ω ↦ (ω.1 p).2 by
      ext p ω; rw [betaFrogLifetime_apply]]
    exact measurePreserving_iIndepFun (mp_sitePi hα hβ μ_η)
      (fun p ↦ measurable_snd.comp (measurable_pi_apply p))
      (iIndepFun_infinitePi fun _ ↦ measurable_snd)
  have hiIndep_S : iIndepFun (fun p : ℤ × ℕ ↦ fun ω n ↦ betaFrogWalk ω p.1 p.2 n) P := by
    rw [show (fun (p : ℤ × ℕ) (ω : BetaFrogSpace) n ↦ betaFrogWalk ω p.1 p.2 n) =
        fun p ω ↦ shiftWalk p.1 (ω.2.2 p) by
      ext p ω n; rw [betaFrogWalk_apply]; rfl]
    exact measurePreserving_iIndepFun (mp_walkPi hα hβ μ_η)
      (fun p ↦ (measurable_shiftWalk p.1).comp (measurable_pi_apply p))
      (iIndepFun_infinitePi fun p ↦ measurable_shiftWalk p.1)
  have hindep_πL_ηS :
      IndepFun (fun ω ↦ (betaFrogPi ω, betaFrogLifetime ω))
        (fun ω ↦ (betaFrogEta ω, betaFrogWalk ω)) P := by
    let fπL : (ℤ × ℕ → ℝ × ℕ∞) → (ℤ → ℕ → ℝ) × (ℤ → ℕ → ℕ∞) :=
      fun u ↦ (fun x i ↦ (u (x, i)).1, fun x i ↦ (u (x, i)).2)
    let fηS : (ℤ → ℕ) × (ℤ × ℕ → ℕ → ℤ) → (ℤ → ℕ) × (ℤ → ℕ → ℕ → ℤ) :=
      fun v ↦ (v.1, fun x i n ↦ x + (v.2 (x, i) n - v.2 (x, i) 0))
    have hfπL : Measurable fπL := by fun_prop
    have hfηS : Measurable fηS := by fun_prop
    have h1 : (fun ω : BetaFrogSpace ↦ (betaFrogPi ω, betaFrogLifetime ω)) =
        fun ω ↦ fπL ω.1 := by
      ext ω x i <;> simp [fπL]
    have h2 : (fun ω : BetaFrogSpace ↦ (betaFrogEta ω, betaFrogWalk ω)) =
        fun ω ↦ fηS ω.2 := by
      ext ω x i n <;> simp [fηS]
    rw [h1, h2]
    exact indepFun_prod (μ := sitePiMeasure α β) (ν := (etaPiMeasure μ_η).prod walkPiMeasure)
      hfπL hfηS
  have hindep_ηL_S :
      IndepFun (fun ω ↦ (betaFrogEta ω, betaFrogLifetime ω)) (fun ω ↦ betaFrogWalk ω) P := by
    let gηL : (ℤ × ℕ → ℝ × ℕ∞) × (ℤ → ℕ) → (ℤ → ℕ) × (ℤ → ℕ → ℕ∞) :=
      fun p ↦ (p.2, fun x i ↦ (p.1 (x, i)).2)
    let gS : (ℤ × ℕ → ℕ → ℤ) → (ℤ → ℕ → ℕ → ℤ) :=
      fun q x i n ↦ x + (q (x, i) n - q (x, i) 0)
    have hgηL : Measurable gηL := by fun_prop
    have hgS : Measurable gS := by fun_prop
    have hmp_assoc : MeasurePreserving MeasurableEquiv.prodAssoc.symm P
        (((sitePiMeasure α β).prod (etaPiMeasure μ_η)).prod walkPiMeasure) := by
      rw [show P = (sitePiMeasure α β).prod ((etaPiMeasure μ_η).prod walkPiMeasure) by
        dsimp [P]; rw [betaFrogMeasure]]
      exact (measurePreserving_prodAssoc (sitePiMeasure α β) (etaPiMeasure μ_η)
        walkPiMeasure).symm
    have h1 : (fun ω : BetaFrogSpace ↦ (betaFrogEta ω, betaFrogLifetime ω)) =
        (gηL ∘ Prod.fst) ∘ MeasurableEquiv.prodAssoc.symm := by
      ext ω x i <;>
        simp only [Function.comp_apply, betaFrogEta_apply, betaFrogLifetime_apply, gηL] <;> rfl
    have h2 : (fun ω : BetaFrogSpace ↦ betaFrogWalk ω) =
        (gS ∘ Prod.snd) ∘ MeasurableEquiv.prodAssoc.symm := by
      ext ω x i n
      simp only [Function.comp_apply, betaFrogWalk_apply, gS]
      rfl
    rw [h1, h2]
    exact measurePreserving_indepFun hmp_assoc
      (hgηL.comp measurable_fst) (hgS.comp measurable_snd) (indepFun_prod hgηL hgS)
  refine
    { isProbabilityMeasure := hP_prob
      measurable_η := hmeas_η
      measurable_L := hmeas_L
      measurable_S := hmeas_S
      start_at := fun ω x i ↦ by simp
      iIndepFun_η := hiIndep_η
      identDistrib_η := fun x ↦
        (hasLaw_betaFrogEta_at hα hβ μ_η x).identDistrib (hasLaw_betaFrogEta_at hα hβ μ_η 0)
      iIndepFun_L := hiIndep_L
      identDistrib_L := fun x i ↦ by
        have hL : ∀ z j, HasLaw (fun ω ↦ betaFrogLifetime ω z j)
            (betaFrogSiteMeasure α β).snd P := fun z j ↦ by
          have hsnd : MeasurePreserving Prod.snd (betaFrogSiteMeasure α β)
              (betaFrogSiteMeasure α β).snd := ⟨measurable_snd, rfl⟩
          have hmp := hsnd.comp (mp_site_at hα hβ μ_η z j)
          have heq : (fun ω : BetaFrogSpace ↦ betaFrogLifetime ω z j) =
              fun ω ↦ (ω.1 (z, j)).2 := by
            ext ω; rw [betaFrogLifetime_apply]
          rw [heq]
          exact ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
        exact (hL x i).identDistrib (hL 0 0)
      iIndepFun_S := hiIndep_S
      hasLaw_S := fun x i ↦ by
        have hmp_w : MeasurePreserving (fun ω : BetaFrogSpace ↦ ω.2.2 (x, i)) P walkLaw0 :=
          (measurePreserving_eval_infinitePi _ (x, i)).comp (mp_walkPi hα hβ μ_η)
        have hae : shiftWalk x =ᵐ[walkLaw0] fun (w : ℕ → ℤ) (n : ℕ) ↦ w n + x := by
          filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
            (TauCeti.Probability.integerWalk ⟨1 / 2, by norm_num, by norm_num⟩) 0] with w hw0
          ext n
          simp [shiftWalk, hw0, add_comm]
        refine ⟨(by simp_rw [betaFrogWalk_apply]; fun_prop :
          Measurable fun ω n ↦ betaFrogWalk ω x i n).aemeasurable, ?_⟩
        rw [show (fun (ω : BetaFrogSpace) (n : ℕ) ↦ betaFrogWalk ω x i n) =
            shiftWalk x ∘ fun ω : BetaFrogSpace ↦ ω.2.2 (x, i) by
          ext ω n; rw [betaFrogWalk_apply]; rfl]
        rw [← Measure.map_map (measurable_shiftWalk x) hmp_w.measurable, hmp_w.map_eq,
          Measure.map_congr hae]
        simpa [walkLaw0] using walkLaw_map_add 0 x
      indep_η_L := (hindep_πL_ηS.symm).comp measurable_fst measurable_snd
      indep_ηL_S := hindep_ηL_S
      measurable_π := hmeas_π
      ae_mem_Ioc_π := fun x i ↦ by
        have hlaw := hasLaw_betaFrogPi_at hα hβ μ_η x i
        rw [ae_iff, show {a : BetaFrogSpace | ¬ betaFrogPi a x i ∈ Ioc 0 1} =
            (fun a ↦ betaFrogPi a x i) ⁻¹' (Ioc 0 1)ᶜ by ext ω; simp,
          ← Measure.map_apply (hmeas_π x i) measurableSet_Ioc.compl, hlaw.map_eq]
        exact ae_iff.mp ((TauCeti.Probability.ae_mem_Ioo_betaMeasure α β).mono fun p hp ↦
          ⟨hp.1, hp.2.le⟩)
      iIndepFun_π := hiIndep_π
      identDistrib_π := fun x i ↦
        (hasLaw_betaFrogPi_at hα hβ μ_η x i).identDistrib (hasLaw_betaFrogPi_at hα hβ μ_η 0 0)
      indep_πL_ηS := hindep_πL_ηS
      condLaw_L_π := fun x i {B A} hB hA ↦ by
        have hmp := mp_site_at hα hβ μ_η x i
        have hlaw := hasLaw_betaFrogPi_at hα hβ μ_η x i
        have hlhs :
            P ({ω | betaFrogPi ω x i ∈ B} ∩ {ω | betaFrogLifetime ω x i ∈ A}) =
              (betaMeasure α β ⊗ₘ geomLifetimeKernel) (B ×ˢ A) := by
          rw [show ({ω | betaFrogPi ω x i ∈ B} ∩ {ω | betaFrogLifetime ω x i ∈ A}) =
              (fun ω : BetaFrogSpace ↦ ω.1 (x, i)) ⁻¹' (B ×ˢ A) by
            ext ω; simp [betaFrogPi_apply, betaFrogLifetime_apply]]
          rw [← Measure.map_apply hmp.measurable (hB.prod hA), hmp.map_eq, betaFrogSiteMeasure]
        have hrhs :
            (∫⁻ ω in {ω | betaFrogPi ω x i ∈ B}, geomLifetimeMeasure (betaFrogPi ω x i) A ∂P) =
              ∫⁻ p in B, geomLifetimeKernel p A ∂betaMeasure α β := by
          have hg : Measurable fun p : ℝ ↦ geomLifetimeKernel p A :=
            Kernel.measurable_coe geomLifetimeKernel hA
          change ∫⁻ ω in (fun ω ↦ betaFrogPi ω x i) ⁻¹' B,
            geomLifetimeKernel (betaFrogPi ω x i) A ∂P = _
          rw [← lintegral_indicator ((hmeas_π x i) hB), ← lintegral_indicator hB,
            ← hlaw.map_eq, lintegral_map (hg.indicator hB) (hmeas_π x i)]
          rfl
        rw [hlhs, hrhs, Measure.compProd_apply_prod hB hA]
      alpha_pos := hα
      beta_pos := hβ
      hasLaw_π := hasLaw_betaFrogPi_at hα hβ μ_η 0 0 }

/-! ### Concrete initial particle-count examples and Beta boundary check -/

/-- For the deterministic `1`-frog-per-vertex measure, `E(η_0) = 1`. -/
theorem lintegral_betaFrogEta_diracOne {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∫⁻ ω, (betaFrogEta ω 0 : ℝ≥0∞) ∂betaFrogMeasure α β (Measure.dirac 1)) = 1 := by
  have hlaw := hasLaw_betaFrogEta hα hβ (Measure.dirac 1)
  have hm : Measurable (fun k : ℕ ↦ (k : ℝ≥0∞)) := Measurable.of_discrete
  have hm_eta : Measurable (fun ω : BetaFrogSpace ↦ betaFrogEta ω 0) := by
    simp_rw [betaFrogEta_apply]; fun_prop
  rw [← lintegral_map hm hm_eta, hlaw.map_eq, lintegral_dirac' _ hm, Nat.cast_one]

/-- For the deterministic `1`-frog-per-vertex measure, `P(η_0 = 0) < 1`. -/
theorem prob_betaFrogEta_zero_diracOne_lt_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaFrogMeasure α β (Measure.dirac 1) {ω | betaFrogEta ω 0 = 0} < 1 := by
  have hlaw := hasLaw_betaFrogEta hα hβ (Measure.dirac 1)
  have hm_eta : Measurable (fun ω : BetaFrogSpace ↦ betaFrogEta ω 0) := by
    simp_rw [betaFrogEta_apply]; fun_prop
  rw [show {ω | betaFrogEta ω 0 = 0} = (fun ω ↦ betaFrogEta ω 0) ⁻¹' {0} by rfl,
    ← Measure.map_apply hm_eta (measurableSet_singleton 0), hlaw.map_eq]
  simp

/-- Heavy-tailed distribution on `ℕ` with `P(η = k) = 1 / ((k + 1)(k + 2))`, giving
`P(η = 0) = 1 / 2` and `E(η) = ∞`. -/
noncomputable def heavyTailNatMeasure : Measure ℕ :=
  Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) • Measure.dirac k

private lemma heavyTail_partial_sum (N : ℕ) :
    (∑ k ∈ Finset.range N, 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring

/-- `heavyTailNatMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureHeavyTailNatMeasure :
    IsProbabilityMeasure heavyTailNatMeasure := by
  refine ⟨?_⟩
  rw [heavyTailNatMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  have hlim0 : Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / ((N : ℝ) + 1)) atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) atTop (nhds 1) :=
    hlim0.congr fun N ↦ (heavyTail_partial_sum N).symm
  have hhas : HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity) 1).mpr hlim
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hhas.summable, hhas.tsum_eq,
    ENNReal.ofReal_one]

/-- Under `heavyTailNatMeasure`, the expected initial particle count at `0` is `∞`. -/
theorem lintegral_betaFrogEta_heavyTail {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∫⁻ ω, (betaFrogEta ω 0 : ℝ≥0∞) ∂betaFrogMeasure α β heavyTailNatMeasure) = ⊤ := by
  have hlaw := hasLaw_betaFrogEta hα hβ heavyTailNatMeasure
  have hm : Measurable (fun k : ℕ ↦ (k : ℝ≥0∞)) := Measurable.of_discrete
  have hm_eta : Measurable (fun ω : BetaFrogSpace ↦ betaFrogEta ω 0) := by
    simp_rw [betaFrogEta_apply]; fun_prop
  rw [← lintegral_map hm hm_eta, hlaw.map_eq, heavyTailNatMeasure, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]
  by_contra hne
  have hsum : Summable fun k : ℕ ↦
      ((k : ℝ≥0∞) * ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)))).toReal :=
    ENNReal.summable_toReal hne
  have hsum_real : Summable fun k : ℕ ↦ (k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    refine hsum.congr fun k ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
      mul_one_div]
  have hnot_harm : ¬ Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := by
    intro hharm
    have hd : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1)) atTop
        (nhds (∑' k : ℕ, 1 / ((k : ℝ) + 1))) :=
      hharm.hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hd (1 / 4) (by norm_num)
    have hdiff1 := abs_lt.mp (by simpa [Real.dist_eq, one_div] using hN (2 * N + 2) (by omega))
    have hdiff0 := abs_lt.mp (by simpa [Real.dist_eq, one_div] using hN (N + 1) (by omega))
    have hsub : (∑ k ∈ Finset.range (2 * N + 2), ((k : ℝ) + 1)⁻¹) -
        (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1)⁻¹) =
        ∑ k ∈ Finset.Ico (N + 1) (2 * N + 2), ((k : ℝ) + 1)⁻¹ :=
      (Finset.sum_Ico_eq_sub _ (by omega)).symm
    have hlower : (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Ico (N + 1) (2 * N + 2), ((k : ℝ) + 1)⁻¹ := by
      have hterm : ∀ k ∈ Finset.Ico (N + 1) (2 * N + 2),
          (2 * ((N : ℝ) + 1))⁻¹ ≤ ((k : ℝ) + 1)⁻¹ := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        refine inv_anti₀ (by positivity) ?_
        have hk_le : (k : ℝ) ≤ 2 * (N : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ 2 * N + 1)
        linarith
      calc
        (1 / 2 : ℝ) = ((N + 1 : ℕ) : ℝ) * (2 * ((N : ℝ) + 1))⁻¹ := by
          push_cast; field_simp
        _ ≤ ∑ _k ∈ Finset.Ico (N + 1) (2 * N + 2), (2 * ((N : ℝ) + 1))⁻¹ := by
          rw [Finset.sum_const, Nat.card_Ico, show 2 * N + 2 - (N + 1) = N + 1 by omega,
            nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hterm
    linarith
  apply hnot_harm
  have hsum_shift :
      Summable fun k : ℕ ↦
        ((k + 1 : ℕ) : ℝ) / ((((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 2)) :=
    (summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1).mpr
      hsum_real
  have hshift : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 3) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (hsum_shift.const_smul (2 : ℝ))
    have hpos3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    have hpos2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    push_cast
    rw [smul_eq_mul, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
      show (k : ℝ) + 1 + 2 = (k : ℝ) + 3 by ring,
      mul_div_assoc', div_le_div_iff₀ hpos3 (mul_pos hpos2 hpos3)]
    nlinarith
  exact (summable_nat_add_iff (f := fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) 2).mp
    (by simpa [Nat.cast_add, add_assoc, show (2 : ℝ) + 1 = 3 by norm_num] using hshift)

/-- Under `heavyTailNatMeasure`, `P(η_0 = 0) = 1 / 2 < 1`. -/
theorem prob_betaFrogEta_zero_heavyTail_lt_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaFrogMeasure α β heavyTailNatMeasure {ω | betaFrogEta ω 0 = 0} < 1 := by
  have hlaw := hasLaw_betaFrogEta hα hβ heavyTailNatMeasure
  have hm_eta : Measurable (fun ω : BetaFrogSpace ↦ betaFrogEta ω 0) := by
    simp_rw [betaFrogEta_apply]; fun_prop
  rw [show {ω | betaFrogEta ω 0 = 0} = (fun ω ↦ betaFrogEta ω 0) ⁻¹' {0} by rfl,
    ← Measure.map_apply hm_eta (measurableSet_singleton 0),
    hlaw.map_eq, heavyTailNatMeasure, Measure.sum_apply _ (measurableSet_singleton 0)]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton 0),
    Set.indicator_singleton, Pi.one_apply]
  rw [tsum_eq_single 0]
  · norm_num [ENNReal.ofReal_lt_one]
  · intro k hk
    simp [hk]

/-- Boundary evaluation at `m = 1` for critical `β = 1 / 2`: `frogBetaCritAlpha 1 < 2`, because
`B(2, 1 / 2) = 4 / 3 < √2`. -/
theorem frogBetaCritAlpha_one_lt_two : frogBetaCritAlpha 1 < 2 := by
  rw [frogBetaCritAlpha_lt_iff one_ne_zero two_pos, one_mul,
    ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr two_pos)]
  have hval : ProbabilityTheory.beta 2 (1 / 2) = 4 / 3 := by
    have hgamma_half : Real.Gamma (1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne'
    have h2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        mul_one]
    have h32 : Real.Gamma (1 / 2 + 1) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have h52 : Real.Gamma (2 + 1 / 2) = (3 / 4 : ℝ) * Real.Gamma (1 / 2) := by
      rw [show (2 : ℝ) + 1 / 2 = (1 / 2 + 1) + 1 by ring,
        Real.Gamma_add_one (by norm_num), h32]
      ring
    change Real.Gamma 2 * Real.Gamma (1 / 2) / Real.Gamma (2 + 1 / 2) = 4 / 3
    rw [h2, h52]
    field_simp [hgamma_half]
  rw [hval]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

end Papers.arxiv_2503_09766
