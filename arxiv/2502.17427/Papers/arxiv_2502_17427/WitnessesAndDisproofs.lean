module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Noarov, Riccardo Fogliato, Martin
   Bertran, Aaron Roth, "Stronger Neyman Regret Guarantees for Adaptive Experimental Design",
   arXiv:2502.17427 (v1), https://arxiv.org/abs/2502.17427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17427.ConfidenceIntervals
public import Papers.arxiv_2502_17427.ProbabilityConvergence
public import Papers.arxiv_2502_17427.MgateDesign

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Process.Adapted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.CondExp

/-!
# Non-Vacuity Witnesses and Source-Claim Disproofs

This module constructs unconditional non-degenerate probability space instantiations showing
joint satisfiability of the standing non-contextual and multigroup hypotheses of *Stronger Neyman
Regret Guarantees for Adaptive Experimental Design* (`arXiv:2502.17427v1`,
`arXiv:2502.17427`), and proves concrete real-carrier disproofs of three literal
source claims under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_17427.nonvacuity_standing_hypotheses`: simultaneous instantiation of
  `OutcomeBounds`, `ClippingSchedule`, `CorrelationBound`, `IsAdaptiveDesign`,
  `IsClippedDesign`, and `IsFirstOrderNeymanAlgorithm` on an infinite i.i.d. uniform product
  probability space with non-constant potential outcomes.
- `Papers.arxiv_2502_17427.nonvacuity_multigroup_hypotheses`: simultaneous instantiation of
  overlapping contextual groups, alternating covariates, `OutcomeBounds`, `ClippingSchedule`,
  all hypotheses of `generalMultigroupRegret_le`, and an adaptive MGATE realization satisfying
  the per-group second-moment lower bound.
- `Papers.arxiv_2502_17427.disproof_claim5_literal_exponent`: real-carrier disproof of the
  literal $(C h(t))^5$ exponent in Claim 5.
- `Papers.arxiv_2502_17427.disproof_lemma1_literal_h_squared`: asymptotic real-carrier
  disproof of the literal $O(h(T)^2 \log T / T)$ term in Lemma 1.
- `Papers.arxiv_2502_17427.disproof_thm3_without_groupwise_moment_bound`: asymptotic
  real-carrier disproof showing that global `OutcomeBounds` alone do not
  imply the $O(\sqrt{|\mathcal{G}|} h(T)^5 \sqrt{T})$ MGATE bound.

## Source correspondence

- `arxiv_version.tex`: Assumptions 1--2, Lemma 1, Section 4, and Theorem 3.
- `appendix.tex`: Claim 5,
  Appendix A.2, and Definition C.5.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_17427

section WitnessesAndDisproofs

/-! ### Common I.I.D. Uniform Product Probability Space and Adaptive Simulations -/

private abbrev UniformSampleSpace := ℕ → ℝ

private noncomputable def unitUniformMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)

private instance instIsProbabilityMeasureUnitUniform :
    IsProbabilityMeasure unitUniformMeasure where
  measure_univ := by
    simp [unitUniformMeasure, Real.volume_Ioc]

private noncomputable def unitUniformProductMeasure : Measure UniformSampleSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ unitUniformMeasure)

private instance instIsProbabilityMeasureUnitUniformProduct :
    IsProbabilityMeasure unitUniformProductMeasure := by
  dsimp only [unitUniformProductMeasure]
  infer_instance

private def uniformDraw (t : ℕ) (ω : UniformSampleSpace) : ℝ :=
  ω t

private lemma uniformDraw_measurable (t : ℕ) : Measurable (uniformDraw t) :=
  measurable_pi_apply t

private lemma uniformDraw_stronglyMeasurable (t : ℕ) : StronglyMeasurable (uniformDraw t) :=
  (uniformDraw_measurable t).stronglyMeasurable

private noncomputable def uniformFiltration :
    Filtration ℕ (MeasurableSpace.pi (X := fun _ : ℕ ↦ ℝ)) where
  seq
    | 0 => ⊥
    | t + 1 => Filtration.natural uniformDraw uniformDraw_stronglyMeasurable t
  mono' a b hab := by
    cases a with
    | zero => exact bot_le
    | succ k =>
        cases b with
        | zero => omega
        | succ m =>
            exact (Filtration.natural uniformDraw uniformDraw_stronglyMeasurable).mono
              (Nat.succ_le_succ_iff.mp hab)
  le' t := by
    cases t with
    | zero => exact bot_le
    | succ k => exact (Filtration.natural uniformDraw uniformDraw_stronglyMeasurable).le k

private lemma uniformDraw_filtration_measurable (t : ℕ) :
    Measurable[uniformFiltration (t + 1)] (uniformDraw t) :=
  (Filtration.stronglyAdapted_natural uniformDraw_stronglyMeasurable t).measurable

private lemma uniformDraw_indep_filtration (t : ℕ) :
    Indep (MeasurableSpace.comap (uniformDraw t) inferInstance)
      (uniformFiltration t) unitUniformProductMeasure := by
  cases t with
  | zero => exact indep_bot_right _
  | succ k =>
      have hi : iIndepFun uniformDraw unitUniformProductMeasure :=
        iIndepFun_infinitePi (P := fun _ : ℕ ↦ unitUniformMeasure)
          (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
      exact hi.indep_comap_natural_of_lt uniformDraw_stronglyMeasurable (Nat.lt_succ_self k)

private lemma measurable_decide {Ω : Type*} {m : MeasurableSpace Ω} (p : Ω → Prop)
    [DecidablePred p] (hp : MeasurableSet[m] {ω | p ω}) :
    Measurable[m] (fun ω ↦ decide (p ω)) := by
  intro s _
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have hs_univ : s = Set.univ := by ext b; cases b <;> simp [ht, hf]
    rw [hs_univ, Set.preimage_univ]; exact MeasurableSet.univ
  · have hs_t : s = {true} := by ext b; cases b <;> simp [ht, hf]
    have hpre : (fun ω ↦ decide (p ω)) ⁻¹' s = {ω | p ω} := by ext ω; simp [hs_t]
    rw [hpre]; exact hp
  · have hs_f : s = {false} := by ext b; cases b <;> simp [ht, hf]
    have hpre : (fun ω ↦ decide (p ω)) ⁻¹' s = {ω | p ω}ᶜ := by ext ω; simp [hs_f]
    rw [hpre]; exact hp.compl
  · have hs_emp : s = ∅ := by ext b; cases b <;> simp [ht, hf]
    rw [hs_emp, Set.preimage_empty]; exact MeasurableSet.empty

private noncomputable def bernoulliFromUniform (p : ℕ → UniformSampleSpace → ℝ)
    (t : ℕ) (ω : UniformSampleSpace) : Bool :=
  decide (uniformDraw t ω ≤ p t ω)

private lemma bernoulliFromUniform_isAdaptiveDesign {p : ℕ → UniformSampleSpace → ℝ}
    (hp_sm : ∀ t : ℕ, StronglyMeasurable[uniformFiltration t] (p t))
    (hp_Ioo : ∀ (t : ℕ) (ω : UniformSampleSpace), p t ω ∈ Set.Ioo (0 : ℝ) 1) :
    IsAdaptiveDesign uniformFiltration unitUniformProductMeasure p
      (bernoulliFromUniform p) := by
  refine ⟨hp_sm, hp_Ioo, ?_, ?_⟩
  · intro t
    have hp_m : Measurable[uniformFiltration (t + 1)] (p t) :=
      ((hp_sm t).mono (uniformFiltration.mono (Nat.le_succ t))).measurable
    exact measurable_decide _ (measurableSet_le (uniformDraw_filtration_measurable t) hp_m)
  · intro t
    let f : ℝ × ℝ → ℝ := fun q ↦ if q.2 ≤ q.1 then (1 : ℝ) else 0
    have hf_set : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hf_sm : StronglyMeasurable f := by
      have heq : f = ({q : ℝ × ℝ | q.2 ≤ q.1}).indicator (fun _ ↦ (1 : ℝ)) := by
        ext q; by_cases hq : q.2 ≤ q.1 <;> simp [f, hq]
      rw [heq]; exact stronglyMeasurable_const.indicator hf_set
    have hind_eq : {ω : UniformSampleSpace | bernoulliFromUniform p t ω = true}.indicator
        (fun _ ↦ (1 : ℝ)) = fun ω ↦ f (p t ω, uniformDraw t ω) := by
      ext ω; by_cases hω : uniformDraw t ω ≤ p t ω <;> simp [bernoulliFromUniform, f, hω]
    have hp_m : Measurable[uniformFiltration t] (p t) := (hp_sm t).measurable
    have hcomp_m : Measurable (fun ω ↦ f (p t ω, uniformDraw t ω)) :=
      hf_sm.measurable.comp ((hp_m.mono (uniformFiltration.le t) le_rfl).prodMk
        (uniformDraw_measurable t))
    have hint : Integrable (fun ω ↦ f (p t ω, uniformDraw t ω)) unitUniformProductMeasure :=
      Integrable.of_bound hcomp_m.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [f]; split_ifs <;> norm_num)
    rw [hind_eq]
    have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      (uniformFiltration.le t) hp_m (uniformDraw_measurable t)
      (uniformDraw_indep_filtration t) hf_sm hint
    refine hce.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have hmap : unitUniformProductMeasure.map (uniformDraw t) = unitUniformMeasure :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ unitUniformMeasure) t
    rw [hmap]
    have hx0 : 0 < p t ω := (hp_Ioo t ω).1
    have hx1 : p t ω < 1 := (hp_Ioo t ω).2
    have hf_slice : (fun y : ℝ ↦ f (p t ω, y)) =
        (Set.Iic (p t ω)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext y; by_cases hy : y ≤ p t ω <;> simp [f, hy]
    rw [hf_slice, integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one]
    have hinter : Set.Iic (p t ω) ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (p t ω) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro ⟨hy1, hy2, _⟩; exact ⟨hy2, hy1⟩
      · rintro ⟨hy1, hy2⟩; exact ⟨hy2, hy1, le_trans hy2 hx1.le⟩
    rw [Measure.real, unitUniformMeasure, Measure.restrict_apply measurableSet_Iic, hinter,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hx0.le]

private lemma clipOgdIterates_congr (y : ℕ → Bool → ℝ) (η δ : ℕ → ℝ) (Z₁ Z₂ : ℕ → Bool)
    (t : ℕ) (hZ : ∀ s < t, Z₁ s = Z₂ s) :
    clipOgdIterates y η δ Z₁ t = clipOgdIterates y η δ Z₂ t := by
  induction t with
  | zero => rw [clipOgdIterates_zero, clipOgdIterates_zero]
  | succ k ih =>
      rw [clipOgdIterates_succ, clipOgdIterates_succ, clipOgdGradient_def, clipOgdGradient_def,
        hZ k (Nat.lt_succ_self k),
        ih (fun s hs ↦ hZ s (Nat.lt_trans hs (Nat.lt_succ_self k)))]

private noncomputable def clipOgdIteratesSimZ (y : ℕ → Bool → ℝ) (η δ : ℕ → ℝ)
    (ω : UniformSampleSpace) : ℕ → Bool
  | 0 => decide (uniformDraw 0 ω ≤ clipOgdIterates y η δ (fun _ ↦ false) 0)
  | t + 1 =>
      let Zprev : ℕ → Bool := fun s ↦ if s ≤ t then clipOgdIteratesSimZ y η δ ω s else false
      decide (uniformDraw (t + 1) ω ≤ clipOgdIterates y η δ Zprev (t + 1))

private lemma clipOgdIteratesSim_isAdaptiveDesign (y : ℕ → Bool → ℝ) (η δ : ℕ → ℝ)
    (hδ : ∀ t : ℕ, 0 < δ (t + 1) ∧ δ (t + 1) ≤ 1 - δ (t + 1)) :
    IsAdaptiveDesign uniformFiltration unitUniformProductMeasure
      (fun t ω ↦ clipOgdIterates y η δ (fun s ↦ clipOgdIteratesSimZ y η δ ω s) t)
      (fun t ω ↦ clipOgdIteratesSimZ y η δ ω t) := by
  let p : ℕ → UniformSampleSpace → ℝ :=
    fun t ω ↦ clipOgdIterates y η δ (fun s ↦ clipOgdIteratesSimZ y η δ ω s) t
  have hZ_eq : (fun t ω ↦ clipOgdIteratesSimZ y η δ ω t) = bernoulliFromUniform p := by
    ext t ω
    cases t with
    | zero =>
        simp only [clipOgdIteratesSimZ, bernoulliFromUniform, p, clipOgdIterates_zero]
    | succ k =>
        simp only [clipOgdIteratesSimZ, bernoulliFromUniform, p]
        congr 2
        exact clipOgdIterates_congr y η δ _ _ (k + 1) fun s hs ↦ by
          simp [Nat.lt_succ_iff.mp hs]
  have hp_Ioo : ∀ (t : ℕ) (ω : UniformSampleSpace), p t ω ∈ Set.Ioo (0 : ℝ) 1 := fun t ω ↦ by
    have hm := clipOgdIterates_mem_clipped y η δ (fun s ↦ clipOgdIteratesSimZ y η δ ω s)
      (fun s ↦ (hδ s).2) t
    exact ⟨lt_of_lt_of_le (hδ t).1 hm.1, lt_of_le_of_lt hm.2 (by linarith [(hδ t).1])⟩
  have hboth : ∀ t : ℕ,
      StronglyMeasurable[uniformFiltration t] (p t) ∧
        Measurable[uniformFiltration (t + 1)] (fun ω ↦ clipOgdIteratesSimZ y η δ ω t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
        let Ztr : ℕ → UniformSampleSpace → Bool :=
          fun s ω ↦ if s < t then clipOgdIteratesSimZ y η δ ω s else false
        have hZtr : ∀ s : ℕ, Measurable[uniformFiltration (s + 1)] (Ztr s) := fun s ↦ by
          by_cases hst : s < t
          · simpa [Ztr, hst] using (ih s hst).2
          · simp [Ztr, hst]
        have hp_eq : p t = fun ω ↦ clipOgdIterates y η δ (fun s ↦ Ztr s ω) t := by
          ext ω; exact clipOgdIterates_congr y η δ _ _ t fun s hs ↦ by simp [Ztr, hs]
        have hp_t : StronglyMeasurable[uniformFiltration t] (p t) := by
          rw [hp_eq]; exact clipOgdIterates_stronglyMeasurable y η δ hZtr t
        refine ⟨hp_t, ?_⟩
        have hp_m : Measurable[uniformFiltration (t + 1)] (p t) :=
          (hp_t.mono (uniformFiltration.mono (Nat.le_succ t))).measurable
        rw [congrFun hZ_eq t]
        exact measurable_decide _ (measurableSet_le (uniformDraw_filtration_measurable t) hp_m)
  rw [hZ_eq]
  exact bernoulliFromUniform_isAdaptiveDesign (fun t ↦ (hboth t).1) hp_Ioo

private noncomputable def clipOgdSimZ (y : ℕ → Bool → ℝ) (c : ℝ) (h : ℝ → ℝ)
    (ω : UniformSampleSpace) : ℕ → Bool :=
  clipOgdIteratesSimZ y (fun s ↦ 1 / (2 * c ^ 2 * (s : ℝ))) (fun s ↦ 1 / h (s : ℝ)) ω

private lemma clipOgdSim_isAdaptiveDesign (y : ℕ → Bool → ℝ) (c : ℝ) {h : ℝ → ℝ}
    (hh : ∀ t : ℕ, 2 ≤ h ((t : ℝ) + 1)) :
    IsAdaptiveDesign uniformFiltration unitUniformProductMeasure
      (fun t ω ↦ clipOgdSC y c h (fun s ↦ clipOgdSimZ y c h ω s) t)
      (fun t ω ↦ clipOgdSimZ y c h ω t) := by
  have hδ : ∀ t : ℕ, 0 < 1 / h (((t + 1 : ℕ) : ℝ)) ∧
      1 / h (((t + 1 : ℕ) : ℝ)) ≤ 1 - 1 / h (((t + 1 : ℕ) : ℝ)) := fun t ↦ by
    have hh2 : 2 ≤ h ((t : ℝ) + 1) := hh t
    have hpos : 0 < h ((t : ℝ) + 1) := by linarith
    have hle : 1 / h ((t : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hh2
    push_cast
    exact ⟨one_div_pos.mpr hpos, by linarith⟩
  simpa only [clipOgdSC_def, clipOgdSimZ] using
    clipOgdIteratesSim_isAdaptiveDesign y (fun s ↦ 1 / (2 * c ^ 2 * (s : ℝ)))
      (fun s ↦ 1 / h (s : ℝ)) hδ

private lemma mgate_congr_all {𝒳 : Type*} {d : ℕ} (G : Fin d → Set 𝒳) (x : ℕ → 𝒳)
    (y : ℕ → Bool → ℝ) (c : ℝ) (h : ℝ → ℝ) (Z₁ Z₂ : ℕ → Bool) (t : ℕ)
    (hZ : ∀ s < t, Z₁ s = Z₂ s) :
    mgateGroupProb G x y c h Z₁ t = mgateGroupProb G x y c h Z₂ t ∧
    mgateFtrlWeights G x y c h Z₁ t = mgateFtrlWeights G x y c h Z₂ t ∧
    mgateWeights G x y c h Z₁ t = mgateWeights G x y c h Z₂ t ∧
    mgateDesign G x y c h Z₁ t = mgateDesign G x y c h Z₂ t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      cases t with
      | zero =>
          refine ⟨by rw [mgateGroupProb_zero, mgateGroupProb_zero],
            by rw [mgateFtrlWeights_zero, mgateFtrlWeights_zero],
            by rw [mgateWeights_def, mgateWeights_def, mgateFtrlWeights_zero,
              mgateFtrlWeights_zero],
            by rw [mgateDesign_def, mgateDesign_def, mgateWeights_def, mgateWeights_def,
              mgateFtrlWeights_zero, mgateFtrlWeights_zero, mgateGroupProb_zero,
              mgateGroupProb_zero]⟩
      | succ k =>
          have ih_le : ∀ s ≤ k,
              mgateGroupProb G x y c h Z₁ s = mgateGroupProb G x y c h Z₂ s ∧
              mgateFtrlWeights G x y c h Z₁ s = mgateFtrlWeights G x y c h Z₂ s ∧
              mgateWeights G x y c h Z₁ s = mgateWeights G x y c h Z₂ s ∧
              mgateDesign G x y c h Z₁ s = mgateDesign G x y c h Z₂ s :=
            fun s hs ↦ ih s (Nat.lt_succ_of_le hs) fun r hr ↦
              hZ r (Nat.lt_of_lt_of_le hr (Nat.le_succ_of_le hs))
          have hpg : mgateGroupProb G x y c h Z₁ (k + 1) =
              mgateGroupProb G x y c h Z₂ (k + 1) := by
            ext i
            rw [mgateGroupProb_succ, mgateGroupProb_succ, (ih_le k le_rfl).1,
              (ih_le k le_rfl).2.2.2, hZ k (Nat.lt_succ_self k)]
          have hloss : ∀ s ∈ Finset.range (k + 1),
              mgateLoss G x y c h Z₁ s = mgateLoss G x y c h Z₂ s := fun s hs ↦ by
            have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            ext i
            rw [mgateLoss_def, mgateLoss_def, (ih_le s hs_le).1, (ih_le s hs_le).2.2.2,
              hZ s (Finset.mem_range.mp hs)]
          have hftrl : mgateFtrlWeights G x y c h Z₁ (k + 1) =
              mgateFtrlWeights G x y c h Z₂ (k + 1) := by
            ext i
            rw [mgateFtrlWeights_def, mgateFtrlWeights_def, soloFtrlIterate_def,
              soloFtrlIterate_def]
            have hsurr : ∀ s ∈ Finset.range (k + 1),
                oloToSleepingExpertsSurrogateLoss (groupActiveIndicator G x s)
                  (mgateLoss G x y c h Z₁ s) (mgateWeights G x y c h Z₁ s) =
                oloToSleepingExpertsSurrogateLoss (groupActiveIndicator G x s)
                  (mgateLoss G x y c h Z₂ s) (mgateWeights G x y c h Z₂ s) := fun s hs ↦ by
              rw [hloss s hs, (ih_le s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))).2.2.1]
            have hq : (∑ s ∈ Finset.range (k + 1),
                ‖WithLp.toLp 2 (oloToSleepingExpertsSurrogateLoss (groupActiveIndicator G x s)
                  (mgateLoss G x y c h Z₁ s) (mgateWeights G x y c h Z₁ s))‖ ^ 2) =
                ∑ s ∈ Finset.range (k + 1),
                ‖WithLp.toLp 2 (oloToSleepingExpertsSurrogateLoss (groupActiveIndicator G x s)
                  (mgateLoss G x y c h Z₂ s) (mgateWeights G x y c h Z₂ s))‖ ^ 2 :=
              Finset.sum_congr rfl fun s hs ↦ by rw [hsurr s hs]
            have hL : (∑ s ∈ Finset.range (k + 1),
                oloToSleepingExpertsSurrogateLoss (groupActiveIndicator G x s)
                  (mgateLoss G x y c h Z₁ s) (mgateWeights G x y c h Z₁ s) i) =
                ∑ s ∈ Finset.range (k + 1),
                oloToSleepingExpertsSurrogateLoss (groupActiveIndicator G x s)
                  (mgateLoss G x y c h Z₂ s) (mgateWeights G x y c h Z₂ s) i :=
              Finset.sum_congr rfl fun s hs ↦ by rw [hsurr s hs]
            simp only [hq, hL]
          have hw : mgateWeights G x y c h Z₁ (k + 1) = mgateWeights G x y c h Z₂ (k + 1) := by
            rw [mgateWeights_def, mgateWeights_def, hftrl]
          have hd : mgateDesign G x y c h Z₁ (k + 1) = mgateDesign G x y c h Z₂ (k + 1) := by
            rw [mgateDesign_def, mgateDesign_def, hw, hpg]
          exact ⟨hpg, hftrl, hw, hd⟩

private noncomputable def mgateSimZ {𝒳 : Type*} {d : ℕ} (G : Fin d → Set 𝒳) (x : ℕ → 𝒳)
    (y : ℕ → Bool → ℝ) (c : ℝ) (h : ℝ → ℝ) (ω : UniformSampleSpace) : ℕ → Bool
  | 0 => decide (uniformDraw 0 ω ≤ mgateDesign G x y c h (fun _ ↦ false) 0)
  | t + 1 =>
      let Zprev : ℕ → Bool := fun s ↦ if s ≤ t then mgateSimZ G x y c h ω s else false
      decide (uniformDraw (t + 1) ω ≤ mgateDesign G x y c h Zprev (t + 1))

private lemma mgateSim_isAdaptiveDesign {𝒳 : Type*} {d : ℕ} (G : Fin d → Set 𝒳) (x : ℕ → 𝒳)
    (y : ℕ → Bool → ℝ) (c : ℝ) {h : ℝ → ℝ}
    (hh_gt2 : ∀ s : ℝ, 1 ≤ s → 2 < h s) (hh_mono : StrictMonoOn h (Set.Ici 1)) :
    IsAdaptiveDesign uniformFiltration unitUniformProductMeasure
      (fun t ω ↦ mgateDesign G x y c h (fun s ↦ mgateSimZ G x y c h ω s) t)
      (fun t ω ↦ mgateSimZ G x y c h ω t) := by
  let p : ℕ → UniformSampleSpace → ℝ :=
    fun t ω ↦ mgateDesign G x y c h (fun s ↦ mgateSimZ G x y c h ω s) t
  have hZ_eq : (fun t ω ↦ mgateSimZ G x y c h ω t) = bernoulliFromUniform p := by
    ext t ω
    cases t with
    | zero =>
        simp only [mgateSimZ, bernoulliFromUniform, p]
        congr 2
        exact (mgate_congr_all G x y c h _ _ 0 (fun _ hs ↦ by omega)).2.2.2
    | succ k =>
        simp only [mgateSimZ, bernoulliFromUniform, p]
        congr 2
        exact (mgate_congr_all G x y c h _ _ (k + 1) fun s hs ↦ by
          simp [Nat.lt_succ_iff.mp hs]).2.2.2
  have hclip := mgate_isClipped G x y c hh_gt2 hh_mono (fun t ω ↦ mgateSimZ G x y c h ω t)
  rw [isClippedDesign_def] at hclip
  have hp_Ioo : ∀ (t : ℕ) (ω : UniformSampleSpace), p t ω ∈ Set.Ioo (0 : ℝ) 1 := fun t ω ↦ by
    have hh2 := hh_gt2 ((t : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) t])
    have hinv_pos : 0 < 1 / h ((t : ℝ) + 1) := one_div_pos.mpr (by linarith)
    exact ⟨lt_of_lt_of_le hinv_pos (hclip t ω).1, lt_of_le_of_lt (hclip t ω).2 (by linarith)⟩
  have hboth : ∀ t : ℕ,
      StronglyMeasurable[uniformFiltration t] (p t) ∧
        Measurable[uniformFiltration (t + 1)] (fun ω ↦ mgateSimZ G x y c h ω t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
        let Ztr : ℕ → UniformSampleSpace → Bool :=
          fun s ω ↦ if s < t then mgateSimZ G x y c h ω s else false
        have hZtr : ∀ s : ℕ, Measurable[uniformFiltration (s + 1)] (Ztr s) := fun s ↦ by
          by_cases hst : s < t
          · simpa [Ztr, hst] using (ih s hst).2
          · simp [Ztr, hst]
        have hp_eq : p t = fun ω ↦ mgateDesign G x y c h (fun s ↦ Ztr s ω) t := by
          ext ω; exact (mgate_congr_all G x y c h _ _ t fun s hs ↦ by simp [Ztr, hs]).2.2.2
        have hp_t : StronglyMeasurable[uniformFiltration t] (p t) := by
          rw [hp_eq]; exact mgateDesign_stronglyMeasurable G x y c h hZtr t
        refine ⟨hp_t, ?_⟩
        have hp_m : Measurable[uniformFiltration (t + 1)] (p t) :=
          (hp_t.mono (uniformFiltration.mono (Nat.le_succ t))).measurable
        rw [congrFun hZ_eq t]
        exact measurable_decide _ (measurableSet_le (uniformDraw_filtration_measurable t) hp_m)
  rw [hZ_eq]
  exact bernoulliFromUniform_isAdaptiveDesign (fun t ↦ (hboth t).1) hp_Ioo

/-! ### Non-Vacuity Witnesses -/

private def witnessOutcomes : ℕ → Bool → ℝ :=
  fun _ b ↦ if b then 2 else 1

private def witnessClip (x : ℝ) : ℝ :=
  x + 2

private def witnessClipInv (y : ℝ) : ℝ :=
  max 1 (y - 2)

private lemma witnessOutcomeBounds : OutcomeBounds witnessOutcomes 1 2 where
  c_pos := by norm_num
  c_le_C := by norm_num
  abs_le _ b := by cases b <;> simp [witnessOutcomes]
  round_sq_ge _ := by simp only [witnessOutcomes, ↓reduceIte, Bool.false_eq_true]; norm_num
  avg_sq_ge T b hT := by
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    cases b <;>
    · simp only [secondRawMoment_def, witnessOutcomes, ↓reduceIte, Bool.false_eq_true,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hT_pos.ne']
      norm_num

private lemma witnessClippingSchedule : ClippingSchedule witnessClip witnessClipInv where
  h_gt_two x hx := by dsimp only [witnessClip]; linarith
  h_strictMono x _ y _ hxy := by dsimp only [witnessClip]; linarith
  left_inv x hx := by
    dsimp only [witnessClip, witnessClipInv]
    rw [max_eq_right (show (1 : ℝ) ≤ x + 2 - 2 by linarith)]; ring
  right_inv y hy := by
    dsimp only [witnessClip, witnessClipInv] at hy ⊢
    rw [max_eq_right (show (1 : ℝ) ≤ y - 2 by linarith)]; ring
  hInv_ge_one y := le_max_left 1 (y - 2)

private lemma witnessCorrelationBound : CorrelationBound witnessOutcomes (9 / 5) where
  cRho_pos := by norm_num
  corr_ge T hT := by
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    have hm1 : secondRawMoment witnessOutcomes true T = 4 := by
      simp only [secondRawMoment_def, witnessOutcomes, ↓reduceIte, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      field_simp [hT_pos.ne']; norm_num
    have hm0 : secondRawMoment witnessOutcomes false T = 1 := by
      simp only [secondRawMoment_def, witnessOutcomes, Bool.false_eq_true, ↓reduceIte,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hT_pos.ne']
    have hcross : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        witnessOutcomes t true * witnessOutcomes t false = 2 := by
      simp only [witnessOutcomes, ↓reduceIte, Bool.false_eq_true, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      field_simp [hT_pos.ne']
    rw [runningCorrelation_def, hm1, hm0, hcross, Real.sqrt_one,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

private lemma witnessConstDesign_isClipped :
    IsClippedDesign witnessClip (fun (_ : ℕ) (_ : UniformSampleSpace) ↦ (1 / 2 : ℝ)) := by
  rw [isClippedDesign_def]
  intro t _
  have hgt : 3 ≤ witnessClip ((t : ℝ) + 1) := by
    dsimp only [witnessClip]; linarith [Nat.cast_nonneg (α := ℝ) t]
  have hle : 1 / witnessClip ((t : ℝ) + 1) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) hgt
  constructor <;> linarith

private lemma witnessConstDesign_isAdaptive :
    IsAdaptiveDesign uniformFiltration unitUniformProductMeasure
      (fun _ _ ↦ (1 / 2 : ℝ)) (bernoulliFromUniform (fun _ _ ↦ (1 / 2 : ℝ))) :=
  bernoulliFromUniform_isAdaptiveDesign (fun _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)

/-- Unconditional non-degenerate joint-hypothesis witness for the non-contextual setting:
on the infinite i.i.d. `Uniform(0, 1)` product probability space with non-constant potential
outcomes `y t true = 2`, `y t false = 1`, clipping schedule `h x = x + 2`, and constant-`1/2`
adaptive design, `OutcomeBounds`, `ClippingSchedule`, `CorrelationBound`, `IsAdaptiveDesign`,
`IsClippedDesign`, and `IsFirstOrderNeymanAlgorithm` all hold simultaneously. -/
theorem nonvacuity_standing_hypotheses :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (ℱ : Filtration ℕ m0) (P : Measure Ω),
      IsProbabilityMeasure P ∧
      ∃ (y : ℕ → Bool → ℝ) (c C cRho : ℝ) (h hInv : ℝ → ℝ)
        (p gTilde : ℕ → Ω → ℝ) (Z : ℕ → Ω → Bool),
        (∃ t : ℕ, y t true ≠ y t false) ∧
        OutcomeBounds y c C ∧
        ClippingSchedule h hInv ∧
        CorrelationBound y cRho ∧
        IsAdaptiveDesign ℱ P p Z ∧
        IsClippedDesign h p ∧
        IsFirstOrderNeymanAlgorithm ℱ P y h p gTilde := by
  let p0 : ℕ → UniformSampleSpace → ℝ := fun _ _ ↦ (1 / 2 : ℝ)
  let Z0 : ℕ → UniformSampleSpace → Bool := bernoulliFromUniform p0
  refine ⟨UniformSampleSpace, MeasurableSpace.pi, uniformFiltration, unitUniformProductMeasure,
    inferInstance, witnessOutcomes, 1, 2, 9 / 5, witnessClip, witnessClipInv, p0,
    fun t ω ↦ clipOgdGradient witnessOutcomes (fun _ ↦ (1 / 2 : ℝ)) (fun s ↦ Z0 s ω) t,
    Z0, ⟨0, by simp [witnessOutcomes]⟩,
    witnessOutcomeBounds, witnessClippingSchedule, witnessCorrelationBound,
    witnessConstDesign_isAdaptive, witnessConstDesign_isClipped, ?_⟩
  have hD := witnessConstDesign_isAdaptive
  refine ⟨hD.prob_stronglyMeasurable, hD.prob_mem_Ioo, witnessConstDesign_isClipped, ?_, ?_⟩
  · intro t
    let _ : MeasurableSpace UniformSampleSpace := uniformFiltration (t + 1)
    have heq : (fun ω ↦ clipOgdGradient witnessOutcomes (fun _ ↦ (1 / 2 : ℝ))
        (fun s ↦ Z0 s ω) t) =
        fun ω ↦ if Z0 t ω then -(witnessOutcomes t true ^ 2 / (1 / 2 : ℝ) ^ 3)
          else witnessOutcomes t false ^ 2 / (1 - (1 / 2 : ℝ)) ^ 3 := by
      ext ω; rw [clipOgdGradient_def]
    rw [heq]
    exact StronglyMeasurable.ite (hD.treatment_measurable t (measurableSet_singleton true))
      stronglyMeasurable_const stronglyMeasurable_const
  · intro t
    have heq : (fun ω ↦ clipOgdGradient witnessOutcomes (fun _ ↦ (1 / 2 : ℝ))
        (fun s ↦ Z0 s ω) t) =
        fun ω ↦ if Z0 t ω then -(witnessOutcomes t true ^ 2 / (1 / 2 : ℝ) ^ 3)
          else witnessOutcomes t false ^ 2 / (1 - (1 / 2 : ℝ)) ^ 3 := by
      ext ω; rw [clipOgdGradient_def]
    rw [heq]
    have hce := hD.condExp_ite_treatment (t := t)
      (a := fun _ ↦ -(witnessOutcomes t true ^ 2 / (1 / 2 : ℝ) ^ 3))
      (b := fun _ ↦ witnessOutcomes t false ^ 2 / (1 - (1 / 2 : ℝ)) ^ 3)
      stronglyMeasurable_const stronglyMeasurable_const
      (Ba := |-(witnessOutcomes t true ^ 2 / (1 / 2 : ℝ) ^ 3)|)
      (Bb := |witnessOutcomes t false ^ 2 / (1 - (1 / 2 : ℝ)) ^ 3|)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    refine hce.trans (Filter.Eventually.of_forall fun _ ↦ ?_)
    dsimp only
    rw [neymanObjectiveDeriv_def]
    ring

private def witnessGroups : Fin 2 → Set (Fin 2)
  | 0 => Set.univ
  | 1 => {1}

private def witnessCovariates (t : ℕ) : Fin 2 :=
  ⟨t % 2, Nat.mod_lt t (by norm_num)⟩

/-- Unconditional non-degenerate joint-hypothesis witness for the multigroup setting:
on the infinite i.i.d. `Uniform(0, 1)` product space with overlapping groups `G 0 = Set.univ`,
`G 1 = {1}` and alternating covariates `x t = t mod 2`, `OutcomeBounds`, `ClippingSchedule`,
all hypotheses of `generalMultigroupRegret_le`, and an adaptive MGATE realization satisfying
the per-group second-moment lower bound all hold simultaneously. -/
theorem nonvacuity_multigroup_hypotheses :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (ℱ : Filtration ℕ m0) (P : Measure Ω),
      IsProbabilityMeasure P ∧
      ∃ (G : Fin 2 → Set (Fin 2)) (x : ℕ → Fin 2) (y : ℕ → Bool → ℝ)
        (c C : ℝ) (h hInv : ℝ → ℝ) (w pGroup : ℕ → Ω → Fin 2 → ℝ)
        (Z Z_mgate : ℕ → Ω → Bool),
        (G 0 ∩ G 1).Nonempty ∧
        G 0 ≠ G 1 ∧
        OutcomeBounds y c C ∧
        ClippingSchedule h hInv ∧
        (∀ t : ℕ, 2 ≤ h ((t : ℝ) + 1)) ∧
        (∀ t i, StronglyMeasurable[ℱ t] (fun ω ↦ w t ω i)) ∧
        (∀ t ω i, 0 ≤ w t ω i) ∧
        (∀ t ω i, groupActiveIndicator G x t i = false → w t ω i = 0) ∧
        (∀ t ω, (∃ i, groupActiveIndicator G x t i = true) → ∑ i : Fin 2, w t ω i = 1) ∧
        (∀ t i, StronglyMeasurable[ℱ t] (fun ω ↦ pGroup t ω i)) ∧
        (∀ (t : ℕ) (ω : Ω) (i : Fin 2), 1 / h ((t : ℝ) + 1) ≤ pGroup t ω i ∧
          pGroup t ω i ≤ 1 - 1 / h ((t : ℝ) + 1)) ∧
        IsAdaptiveDesign ℱ P
          (fun t ω ↦ generalMultigroupProb (groupActiveIndicator G x t) (w t ω)
            (pGroup t ω)) Z ∧
        IsAdaptiveDesign ℱ P
          (fun t ω ↦ mgateDesign G x y c h (fun s ↦ Z_mgate s ω) t) Z_mgate ∧
        (∀ (T : ℕ), 0 < T → ∀ (j : Fin 2) (b : Bool),
          c ^ 2 * (∑ t ∈ Finset.range T, if groupActiveIndicator G x t j then (1 : ℝ) else 0) ≤
            ∑ t ∈ Finset.range T, if groupActiveIndicator G x t j then y t b ^ 2 else 0) := by
  let w0 : ℕ → UniformSampleSpace → Fin 2 → ℝ :=
    fun t _ ↦ oloToSleepingExpertsWeights (groupActiveIndicator witnessGroups witnessCovariates t)
      (fun _ ↦ 0)
  let pG0 : ℕ → UniformSampleSpace → Fin 2 → ℝ := fun _ _ _ ↦ (1 / 2 : ℝ)
  let Zm : ℕ → UniformSampleSpace → Bool :=
    fun t ω ↦ mgateSimZ witnessGroups witnessCovariates witnessOutcomes 1 witnessClip ω t
  have hact0 : ∀ t : ℕ, groupActiveIndicator witnessGroups witnessCovariates t 0 = true := fun t ↦
    (groupActiveIndicator_eq_true witnessGroups witnessCovariates t 0).mpr (Set.mem_univ _)
  have hw_sum : ∀ t ω, (∃ i, groupActiveIndicator witnessGroups witnessCovariates t i = true) →
      ∑ i : Fin 2, w0 t ω i = 1 := fun t _ ha ↦
    sum_oloToSleepingExpertsWeights_eq_one (fun _ ↦ 0) ha
  have hpEff_eq : ∀ t ω,
      generalMultigroupProb (groupActiveIndicator witnessGroups witnessCovariates t)
        (w0 t ω) (pG0 t ω) = (1 / 2 : ℝ) := fun t ω ↦ by
    rw [generalMultigroupProb_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨0, hact0 t⟩)),
      multigroupEffectiveProb_def]
    have hsum_act : (∑ i : Fin 2,
        if groupActiveIndicator witnessGroups witnessCovariates t i then w0 t ω i else 0) = 1 := by
      rw [← hw_sum t ω ⟨0, hact0 t⟩]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases hai : groupActiveIndicator witnessGroups witnessCovariates t i
      · simp [w0, oloToSleepingExpertsWeights_eq_zero_of_not_active (fun _ ↦ 0) hai]
      · simp
    calc
      (∑ i : Fin 2, if groupActiveIndicator witnessGroups witnessCovariates t i then
          w0 t ω i * pG0 t ω i else 0)
        = (∑ i : Fin 2, if groupActiveIndicator witnessGroups witnessCovariates t i then
            w0 t ω i else 0) * (1 / 2 : ℝ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp [pG0]
      _ = 1 / 2 := by rw [hsum_act, one_mul]
  have hclip_pt := witnessConstDesign_isClipped
  rw [isClippedDesign_def] at hclip_pt
  refine ⟨UniformSampleSpace, MeasurableSpace.pi, uniformFiltration, unitUniformProductMeasure,
    inferInstance, witnessGroups, witnessCovariates, witnessOutcomes, 1, 2,
    witnessClip, witnessClipInv, w0, pG0, bernoulliFromUniform (fun _ _ ↦ (1 / 2 : ℝ)), Zm,
    ⟨1, by simp [witnessGroups]⟩,
    fun heq ↦ by
      have h0 : (0 : Fin 2) ∈ witnessGroups 0 := Set.mem_univ 0
      rw [heq] at h0; simp [witnessGroups] at h0,
    witnessOutcomeBounds, witnessClippingSchedule,
    fun t ↦ le_of_lt (witnessClippingSchedule.h_gt_two ((t : ℝ) + 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) t])),
    fun _ _ ↦ stronglyMeasurable_const,
    fun t _ i ↦ oloToSleepingExpertsWeights_nonneg (fun _ ↦ le_rfl) i,
    fun t _ i hi ↦ oloToSleepingExpertsWeights_eq_zero_of_not_active (fun _ ↦ 0) hi,
    hw_sum,
    fun _ _ ↦ stronglyMeasurable_const,
    fun t ω _ ↦ hclip_pt t ω,
    ?_,
    mgateSim_isAdaptiveDesign witnessGroups witnessCovariates witnessOutcomes 1
      witnessClippingSchedule.h_gt_two witnessClippingSchedule.h_strictMono,
    ?_⟩
  · have hfun : (fun t ω ↦ generalMultigroupProb
        (groupActiveIndicator witnessGroups witnessCovariates t) (w0 t ω) (pG0 t ω)) =
        fun _ _ ↦ (1 / 2 : ℝ) := by
      ext t ω; exact hpEff_eq t ω
    rw [hfun]
    exact witnessConstDesign_isAdaptive
  · intro T _ j b
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    split_ifs
    · cases b <;> simp [witnessOutcomes]
    · simp

/-! ### Disproof 1: Literal Exponent in Claim 5 -/

/-- Real-carrier disproof of the literal $(C h(t))^5$ exponent in Claim 5: on
`UniformSampleSpace` with $y_t(b) = 1/10$, $c = C = 1/10$,
$h(x) = x + 2$, $\eta \equiv 1/1000$, and $p^* = 1/2$, all standing hypotheses hold with
$h(1) > 1 + C/c$ (so the boundary indicator vanishes), yet the literal Claim 5 upper bound with
$(C h(1))^5$ is strictly smaller than $\mathbb{E}[f_0(p_0) - f_0(p^*)] = 0$. -/
theorem disproof_claim5_literal_exponent :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (ℱ : Filtration ℕ m0) (P : Measure Ω),
      IsProbabilityMeasure P ∧
      ∃ (y : ℕ → Bool → ℝ) (c C : ℝ) (h hInv : ℝ → ℝ) (η : ℕ → ℝ) (pStar : ℝ)
        (Z : ℕ → Ω → Bool),
        OutcomeBounds y c C ∧
        ClippingSchedule h hInv ∧
        (∀ s : ℕ, 0 < η (s + 1)) ∧
        IsAdaptiveDesign ℱ P
          (fun t ω ↦ clipOgdIterates y η (fun s ↦ 1 / h (s : ℝ)) (fun s ↦ Z s ω) t) Z ∧
        (1 / (1 + C / c) ≤ pStar ∧ pStar ≤ 1 - 1 / (1 + C / c)) ∧
        ¬ (h 1 ≤ 1 + C / c) ∧
        let p : ℕ → Ω → ℝ :=
          fun t ω ↦ clipOgdIterates y η (fun s ↦ 1 / h (s : ℝ)) (fun s ↦ Z s ω) t
        (1 / (2 * η 2) - c ^ 2) * ∫ ω, (p 0 ω - pStar) ^ 2 ∂P -
            (1 / (2 * η 2)) * ∫ ω, (p 1 ω - pStar) ^ 2 ∂P + η 2 * (C * h 1) ^ 5 <
          ∫ ω, (neymanObjective y 0 (p 0 ω) - neymanObjective y 0 pStar) ∂P := by
  let y10 : ℕ → Bool → ℝ := fun _ _ ↦ (1 / 10 : ℝ)
  let η0 : ℕ → ℝ := fun _ ↦ (1 / 1000 : ℝ)
  let δ0 : ℕ → ℝ := fun s ↦ 1 / witnessClip (s : ℝ)
  let Z0 : ℕ → UniformSampleSpace → Bool := fun t ω ↦ clipOgdIteratesSimZ y10 η0 δ0 ω t
  have hB : OutcomeBounds y10 (1 / 10) (1 / 10) := {
    c_pos := by norm_num
    c_le_C := le_rfl
    abs_le := fun _ _ ↦ by simp only [y10]; norm_num
    round_sq_ge := fun _ ↦ by simp only [y10]; norm_num
    avg_sq_ge := fun T _ hT ↦ by
      have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
      simp only [secondRawMoment_def, y10, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hT_pos.ne']; norm_num
  }
  have hδ : ∀ t : ℕ, 0 < δ0 (t + 1) ∧ δ0 (t + 1) ≤ 1 - δ0 (t + 1) := fun t ↦ by
    have hge : 3 ≤ witnessClip (((t + 1 : ℕ) : ℝ)) := by
      dsimp only [witnessClip]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) t]
    have hle : δ0 (t + 1) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hge
    exact ⟨one_div_pos.mpr (by linarith), by linarith⟩
  have hD := clipOgdIteratesSim_isAdaptiveDesign y10 η0 δ0 hδ
  have hp0 : ∀ ω : UniformSampleSpace,
      clipOgdIterates y10 η0 δ0 (fun s ↦ Z0 s ω) 0 = 1 / 2 := fun _ ↦ by
    rw [clipOgdIterates_zero, clipToInterval_def]
    have h1 : δ0 1 = 1 / 3 := by dsimp only [δ0, witnessClip]; norm_num
    rw [h1]; norm_num
  have hp1_sq : ∀ ω : UniformSampleSpace,
      (clipOgdIterates y10 η0 δ0 (fun s ↦ Z0 s ω) 1 - 1 / 2) ^ 2 =
        4 / 625000000 := fun ω ↦ by
    rw [clipOgdIterates_succ, clipOgdStep_def, clipOgdGradient_def, hp0 ω, clipToInterval_def]
    have h2 : δ0 2 = 1 / 4 := by dsimp only [δ0, witnessClip]; norm_num
    rw [h2]
    by_cases hω : Z0 0 ω = true <;> simp [hω, y10, η0] <;> norm_num
  refine ⟨UniformSampleSpace, MeasurableSpace.pi, uniformFiltration, unitUniformProductMeasure,
    inferInstance, y10, 1 / 10, 1 / 10, witnessClip, witnessClipInv, η0, 1 / 2, Z0,
    hB, witnessClippingSchedule, fun _ ↦ by norm_num, hD,
    ⟨by norm_num, by norm_num⟩,
    by dsimp only [witnessClip]; norm_num, ?_⟩
  dsimp only
  have h0_eq : (fun ω ↦ (clipOgdIterates y10 (fun _ ↦ (1 / 1000 : ℝ))
      (fun s ↦ 1 / witnessClip (s : ℝ)) (fun s ↦ Z0 s ω) 0 - 1 / 2) ^ 2) =
      fun _ ↦ 0 := by
    ext ω; dsimp only [δ0, η0] at hp0; rw [hp0 ω]; norm_num
  have hp1_eq : (fun ω ↦ (clipOgdIterates y10 (fun _ ↦ (1 / 1000 : ℝ))
      (fun s ↦ 1 / witnessClip (s : ℝ)) (fun s ↦ Z0 s ω) 1 - 1 / 2) ^ 2) =
      fun _ ↦ 4 / 625000000 := by
    ext ω; dsimp only [δ0, η0] at hp1_sq; exact hp1_sq ω
  have hobj_eq : (fun ω ↦ neymanObjective y10 0 (clipOgdIterates y10 (fun _ ↦ (1 / 1000 : ℝ))
      (fun s ↦ 1 / witnessClip (s : ℝ)) (fun s ↦ Z0 s ω) 0) -
      neymanObjective y10 0 (1 / 2)) = fun _ ↦ 0 := by
    ext ω; dsimp only [δ0, η0] at hp0; rw [hp0 ω, sub_self]
  rw [h0_eq, hp1_eq, hobj_eq]
  simp only [integral_const, probReal_univ, one_smul]
  dsimp only [witnessClip]
  norm_num

/-! ### Disproof 2: Asymptotic Refutation of Literal Lemma 1 -/

private noncomputable def rpowClip (x : ℝ) : ℝ :=
  4 * x ^ ((2 : ℝ) / 5)

private noncomputable def rpowClipInv (v : ℝ) : ℝ :=
  max 1 ((v / 4) ^ ((5 : ℝ) / 2))

private lemma rpowClippingSchedule : ClippingSchedule rpowClip rpowClipInv where
  h_gt_two x hx := by
    have h1 : (1 : ℝ) ≤ x ^ ((2 : ℝ) / 5) := Real.one_le_rpow hx (by norm_num)
    dsimp only [rpowClip]; linarith
  h_strictMono x hx y _ hxy := by
    have hx0 : 0 ≤ x := le_trans zero_le_one hx
    dsimp only [rpowClip]
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx0 hxy (by norm_num)) (by norm_num)
  left_inv x hx := by
    have hx0 : 0 ≤ x := le_trans zero_le_one hx
    have hpow : (rpowClip x / 4) ^ ((5 : ℝ) / 2) = x := by
      dsimp only [rpowClip]
      rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), ← Real.rpow_mul hx0]
      norm_num
    dsimp only [rpowClipInv]
    rw [hpow, max_eq_right hx]
  right_inv y hy := by
    have h1 : rpowClip 1 = 4 := by dsimp only [rpowClip]; norm_num
    have hy4 : 4 ≤ y := h1 ▸ hy
    have hq1 : 1 ≤ y / 4 := by linarith
    have hmax : max 1 ((y / 4) ^ ((5 : ℝ) / 2)) = (y / 4) ^ ((5 : ℝ) / 2) :=
      max_eq_right (Real.one_le_rpow hq1 (by norm_num))
    dsimp only [rpowClip, rpowClipInv]
    rw [hmax, ← Real.rpow_mul (by linarith : 0 ≤ y / 4)]
    norm_num
    ring
  hInv_ge_one v := le_max_left 1 _

private lemma rpowClip_step_diff_le {t : ℕ} (ht : 1 ≤ t) :
    1 / rpowClip ((t : ℝ) + 1) - 1 / rpowClip ((t : ℝ) + 2) ≤ 1 / (2 * ((t : ℝ) + 2)) := by
  set a : ℝ := (t : ℝ) + 1
  set b : ℝ := (t : ℝ) + 2
  have ha1 : 1 ≤ a := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) t]
  have hb1 : 1 ≤ b := by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) t]
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  set u : ℝ := a ^ ((1 : ℝ) / 5)
  set v : ℝ := b ^ ((1 : ℝ) / 5)
  have hu1 : 1 ≤ u := Real.one_le_rpow ha1 (by norm_num)
  have hv1 : 1 ≤ v := Real.one_le_rpow hb1 (by norm_num)
  have huv : u ≤ v := Real.rpow_le_rpow (by linarith) hab (by norm_num)
  have hu5 : u ^ 5 = a := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hv5 : v ^ 5 = b := by
    dsimp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hha : rpowClip a = 4 * u ^ 2 := by
    dsimp only [rpowClip, u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hhb : rpowClip b = 4 * v ^ 2 := by
    dsimp only [rpowClip, v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hdiff5 : v ^ 5 - u ^ 5 = 1 := by rw [hv5, hu5]; dsimp only [a, b]; ring
  have hpoly : (v ^ 2 - u ^ 2) * v ^ 3 ≤ 2 * u ^ 2 := by
    have hfac : (v - u) * (v ^ 4 + v ^ 3 * u + v ^ 2 * u ^ 2 + v * u ^ 3 + u ^ 4) = 1 := by
      linarith [show (v - u) * (v ^ 4 + v ^ 3 * u + v ^ 2 * u ^ 2 + v * u ^ 3 + u ^ 4) =
        v ^ 5 - u ^ 5 by ring, hdiff5]
    have hcmp : v ^ 4 + u * v ^ 3 ≤
        2 * u ^ 2 * (v ^ 4 + v ^ 3 * u + v ^ 2 * u ^ 2 + v * u ^ 3 + u ^ 4) := by
      have h1 : 0 ≤ (2 * u ^ 2 - 1) * v ^ 4 := mul_nonneg (by nlinarith) (by positivity)
      have h2 : 0 ≤ (2 * u ^ 3 - u) * v ^ 3 := mul_nonneg (by nlinarith) (by positivity)
      have h3 : 0 ≤ 2 * u ^ 4 * v ^ 2 + 2 * u ^ 5 * v + 2 * u ^ 6 := by positivity
      linarith [show 2 * u ^ 2 * (v ^ 4 + v ^ 3 * u + v ^ 2 * u ^ 2 + v * u ^ 3 + u ^ 4) -
        (v ^ 4 + u * v ^ 3) = (2 * u ^ 2 - 1) * v ^ 4 + (2 * u ^ 3 - u) * v ^ 3 +
          (2 * u ^ 4 * v ^ 2 + 2 * u ^ 5 * v + 2 * u ^ 6) by ring]
    have hmul := mul_le_mul_of_nonneg_left hcmp (sub_nonneg.mpr huv)
    have hlhs : (v - u) * (v ^ 4 + u * v ^ 3) = (v ^ 2 - u ^ 2) * v ^ 3 := by ring
    have hrhs : (v - u) * (2 * u ^ 2 * (v ^ 4 + v ^ 3 * u + v ^ 2 * u ^ 2 + v * u ^ 3 + u ^ 4)) =
        2 * u ^ 2 := by
      calc _ = 2 * u ^ 2 * ((v - u) * (v ^ 4 + v ^ 3 * u + v ^ 2 * u ^ 2 + v * u ^ 3 + u ^ 4)) :=
              by ring
        _ = 2 * u ^ 2 := by rw [hfac, mul_one]
    linarith
  rw [hha, hhb, ← hv5]
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  rw [show 1 / (4 * u ^ 2) - 1 / (4 * v ^ 2) =
      ((v ^ 2 - u ^ 2) * v ^ 3) / (4 * u ^ 2 * v ^ 5) by
        field_simp [hu_pos.ne', hv_pos.ne'],
    show 1 / (2 * v ^ 5) = (2 * u ^ 2) / (4 * u ^ 2 * v ^ 5) by
        field_simp [hu_pos.ne', hv_pos.ne']; norm_num]
  exact div_le_div_of_nonneg_right hpoly (by positivity)

private lemma rpowClip_bounce_boundary (Z : ℕ → Bool) {t : ℕ} (ht : 1 ≤ t) :
    clipOgdSC (fun _ _ ↦ 1) 1 rpowClip Z t = 1 / rpowClip ((t : ℝ) + 1) ∨
      clipOgdSC (fun _ _ ↦ 1) 1 rpowClip Z t = 1 - 1 / rpowClip ((t : ℝ) + 1) := by
  induction t, ht using Nat.le_induction with
  | base =>
      have hp0 : clipOgdSC (fun _ _ ↦ 1) 1 rpowClip Z 0 = 1 / 2 := by
        rw [clipOgdSC_def, clipOgdIterates_zero, clipToInterval_def]
        have h1 : rpowClip ((1 : ℕ) : ℝ) = 4 := by dsimp only [rpowClip]; norm_num
        rw [h1]; norm_num
      have h2_gt2 : 2 < rpowClip ((2 : ℕ) : ℝ) :=
        rpowClippingSchedule.h_gt_two _ (by norm_num)
      have hδ2_pos : 0 < 1 / rpowClip ((2 : ℕ) : ℝ) := one_div_pos.mpr (by linarith)
      have hδ2_le : 1 / rpowClip ((2 : ℕ) : ℝ) ≤ 1 - 1 / rpowClip ((2 : ℕ) : ℝ) := by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2_gt2.le; linarith
      rw [clipOgdSC_def, clipOgdIterates_succ, clipOgdStep_def, clipOgdGradient_def,
        show clipOgdIterates (fun _ _ ↦ 1) (fun s ↦ 1 / (2 * 1 ^ 2 * (s : ℝ)))
          (fun s ↦ 1 / rpowClip (s : ℝ)) Z 0 = 1 / 2 from
          (clipOgdSC_def _ _ _ _ _).symm.trans hp0,
        clipToInterval_def]
      cases hZ0 : Z 0
      · left
        simp only [Bool.false_eq_true, ↓reduceIte]
        push_cast; norm_num
        right; linarith [show 0 < (rpowClip 2)⁻¹ by simpa using hδ2_pos]
      · right
        simp only [↓reduceIte]
        push_cast; norm_num
        rw [min_eq_left (by linarith [show 0 < (rpowClip 2)⁻¹ by simpa using hδ2_pos]),
          max_eq_right (by simpa using hδ2_le)]
  | succ k hk ih =>
      set a : ℝ := (k : ℝ) + 1
      set b : ℝ := (k : ℝ) + 2
      have ha1 : 1 ≤ a := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hb1 : 1 ≤ b := by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hha_ge4 : 4 ≤ rpowClip a := by
        dsimp only [rpowClip]; linarith [Real.one_le_rpow ha1 (by norm_num : (0 : ℝ) ≤ 2 / 5)]
      have hhb_ge4 : 4 ≤ rpowClip b := by
        dsimp only [rpowClip]; linarith [Real.one_le_rpow hb1 (by norm_num : (0 : ℝ) ≤ 2 / 5)]
      set δ1 : ℝ := 1 / rpowClip a
      set δ2 : ℝ := 1 / rpowClip b
      have hδ1_pos : 0 < δ1 := one_div_pos.mpr (by linarith)
      have hδ1_le : δ1 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hha_ge4
      have hδ2_pos : 0 < δ2 := one_div_pos.mpr (by linarith)
      have hδ2_le : δ2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hhb_ge4
      have hstep : δ1 - δ2 ≤ 1 / (2 * b) := rpowClip_step_diff_le hk
      have hjump : 1 < 1 / (2 * b) * (1 / δ1 ^ 3) := by
        have hha_pow : rpowClip a ^ 3 = 64 * a ^ ((6 : ℝ) / 5) := by
          dsimp only [rpowClip]
          rw [mul_pow, ← Real.rpow_natCast (a ^ ((2 : ℝ) / 5)) 3, ← Real.rpow_mul (by linarith)]
          norm_num
        have ha_le : a ≤ a ^ ((6 : ℝ) / 5) := by
          simpa using Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num : (1 : ℝ) ≤ 6 / 5)
        have hb_le : b ≤ 2 * a := by dsimp only [a, b]; linarith
        have h1 : 1 / δ1 ^ 3 = rpowClip a ^ 3 := by dsimp only [δ1]; field_simp
        rw [h1, hha_pow]
        have hpos_b : 0 < 2 * b := by linarith
        rw [one_div_mul_eq_div, lt_div_iff₀ hpos_b]
        nlinarith
      have hsmall : 1 < 1 / (1 - δ1) ^ 3 := by
        have h1d_pos : 0 < 1 - δ1 := by linarith
        rw [lt_div_iff₀ (pow_pos h1d_pos 3), one_mul]
        exact pow_lt_one₀ h1d_pos.le (by linarith) (by norm_num)
      have hcast_k2 : ((k + 2 : ℕ) : ℝ) = b := by dsimp only [b]; push_cast; ring
      have hcast_k1 : ((k + 1 : ℕ) : ℝ) + 1 = b := by dsimp only [b]; push_cast; ring
      rw [hcast_k1]
      rw [clipOgdSC_def, clipOgdIterates_succ, clipOgdStep_def, clipOgdGradient_def,
        hcast_k2, clipToInterval_def]
      have hpk_eq : clipOgdIterates (fun _ _ ↦ 1) (fun s ↦ 1 / (2 * 1 ^ 2 * (s : ℝ)))
          (fun s ↦ 1 / rpowClip (s : ℝ)) Z k = clipOgdSC (fun _ _ ↦ 1) 1 rpowClip Z k :=
        (clipOgdSC_def _ _ _ _ _).symm
      rw [hpk_eq]
      have hη_eq : (1 : ℝ) / (2 * 1 ^ 2 * b) = 1 / (2 * b) := by ring
      rw [hη_eq]
      rcases ih with hpk | hpk <;> rw [hpk] <;> cases hZk : Z k
      · left
        simp only [Bool.false_eq_true, ↓reduceIte, one_pow]
        have harg : δ1 - 1 / (2 * b) * (1 / (1 - δ1) ^ 3) ≤ δ2 := by
          have := mul_lt_mul_of_pos_left hsmall (show 0 < 1 / (2 * b) by positivity)
          linarith
        rw [min_eq_right (by linarith), max_eq_left harg]
      · right
        simp only [↓reduceIte, one_pow]
        have harg : 1 - δ2 ≤ δ1 - 1 / (2 * b) * -(1 / δ1 ^ 3) := by linarith
        rw [min_eq_left harg, max_eq_right (by linarith)]
      · left
        simp only [Bool.false_eq_true, ↓reduceIte, one_pow, sub_sub_cancel]
        have harg : 1 - δ1 - 1 / (2 * b) * (1 / δ1 ^ 3) ≤ δ2 := by linarith
        rw [min_eq_right (by linarith), max_eq_left harg]
      · right
        simp only [↓reduceIte, one_pow]
        have harg : 1 - δ2 ≤ 1 - δ1 - 1 / (2 * b) * -(1 / (1 - δ1) ^ 3) := by
          have := mul_lt_mul_of_pos_left hsmall (show 0 < 1 / (2 * b) by positivity)
          linarith
        rw [min_eq_left harg, max_eq_right (by linarith)]

private lemma const_neymanRegret_nonneg (p : ℕ → ℝ) (hp : ∀ t, p t ∈ Set.Ioo (0 : ℝ) 1)
    (T : ℕ) :
    0 ≤ neymanRegret (fun _ _ ↦ (1 : ℝ)) p T := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsum : ∑ t ∈ Finset.range T, (neymanObjective (fun _ _ ↦ (1 : ℝ)) t (p t) -
      neymanObjective (fun _ _ ↦ (1 : ℝ)) t (1 / 2)) ≤
      neymanRegret (fun _ _ ↦ (1 : ℝ)) p T := by
    rw [neymanRegret_def]
    refine le_csSup ?_ ⟨1 / 2, h12, rfl⟩
    refine ⟨∑ t ∈ Finset.range T, neymanObjective (fun _ _ ↦ (1 : ℝ)) t (p t) -
        (T : ℝ) * (Real.sqrt (secondRawMoment (fun _ _ ↦ (1 : ℝ)) true T) +
          Real.sqrt (secondRawMoment (fun _ _ ↦ (1 : ℝ)) false T)) ^ 2, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    dsimp only; rw [Finset.sum_sub_distrib]
    linarith [sum_neymanObjective_sub_min_sq (fun _ _ ↦ (1 : ℝ)) T hq]
  have hnn : 0 ≤ ∑ t ∈ Finset.range T, (neymanObjective (fun _ _ ↦ (1 : ℝ)) t (p t) -
      neymanObjective (fun _ _ ↦ (1 : ℝ)) t (1 / 2)) := by
    refine Finset.sum_nonneg fun t _ ↦ ?_
    rw [neymanObjective_def, neymanObjective_def]
    have hp0 := (hp t).1; have hp1 := sub_pos.mpr (hp t).2
    have hdiff : 1 ^ 2 / p t + 1 ^ 2 / (1 - p t) - (1 ^ 2 / (1 / 2 : ℝ) +
        1 ^ 2 / (1 - (1 / 2 : ℝ))) = (2 * p t - 1) ^ 2 / (p t * (1 - p t)) := by
      field_simp [hp0.ne', hp1.ne']; ring
    have hq : 0 ≤ (2 * p t - 1) ^ 2 / (p t * (1 - p t)) := by positivity
    linarith
  exact hnn.trans hsum

/-- Asymptotic real-carrier disproof of the literal $O(h(T)^2 \log T / T)$ term in Lemma 1: for
$y_t(b) = 1$, $c = C = 1$, and $h(x) = 4 x^{2/5}$,
`ClipOGD`$^ {\mathrm{SC}}$ has nonnegative expected Neyman regret for all $T \ge 1$ and
$h(T)^2 (\log(T + 1) + 1) / T \to 0$, yet every iterate $p_t$ ($t \ge 1$) lies on the clipping
boundary $\{1/h(t+1), 1 - 1/h(t+1)\}$, keeping $\mathbb{E}[(p_T - p^*_T)^2] \ge 1/16$ and
refuting the literal $h(T)^2$ bound for every pair of constants $K_1, K_2 \ge 0$. -/
theorem disproof_lemma1_literal_h_squared :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (ℱ : Filtration ℕ m0) (P : Measure Ω),
      IsProbabilityMeasure P ∧
      ∃ (y : ℕ → Bool → ℝ) (c C : ℝ) (h hInv : ℝ → ℝ) (Z : ℕ → Ω → Bool),
        OutcomeBounds y c C ∧
        ClippingSchedule h hInv ∧
        IsAdaptiveDesign ℱ P (fun t ω ↦ clipOgdSC y c h (fun s ↦ Z s ω) t) Z ∧
        let p : ℕ → Ω → ℝ := fun t ω ↦ clipOgdSC y c h (fun s ↦ Z s ω) t
        (∀ T : ℕ, 0 < T → 0 ≤ ∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) ∧
        (∀ t : ℕ, 1 ≤ t → ∀ ω : Ω,
          p t ω = 1 / h ((t : ℝ) + 1) ∨ p t ω = 1 - 1 / h ((t : ℝ) + 1)) ∧
        (∀ T : ℕ, 1 ≤ T → (1 / 16 : ℝ) ≤ ∫ ω, (p T ω - optimalPropensity y T) ^ 2 ∂P) ∧
        Filter.Tendsto
          (fun T : ℕ ↦ h (T : ℝ) ^ 2 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ))
          Filter.atTop (nhds 0) ∧
        (∀ K₁ K₂ : ℝ, 0 ≤ K₁ → 0 ≤ K₂ → ∃ T : ℕ, 0 < T ∧
          -K₁ * ((∫ ω, neymanRegret y (fun t ↦ p t ω) T ∂P) / (T : ℝ)) +
              K₂ * (h (T : ℝ) ^ 2 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ)) <
            ∫ ω, (p T ω - optimalPropensity y T) ^ 2 ∂P) ∧
        ¬ Filter.Tendsto (fun T : ℕ ↦ ∫ ω, (p T ω - optimalPropensity y T) ^ 2 ∂P)
            Filter.atTop (nhds 0) := by
  let y1 : ℕ → Bool → ℝ := fun _ _ ↦ 1
  let Z1 : ℕ → UniformSampleSpace → Bool := fun t ω ↦ clipOgdSimZ y1 1 rpowClip ω t
  let p1 : ℕ → UniformSampleSpace → ℝ := fun t ω ↦ clipOgdSC y1 1 rpowClip (fun s ↦ Z1 s ω) t
  have hB : OutcomeBounds y1 1 1 := {
    c_pos := by norm_num
    c_le_C := le_rfl
    abs_le := fun _ _ ↦ by simp [y1]
    round_sq_ge := fun _ ↦ by simp only [y1]; norm_num
    avg_sq_ge := fun T _ hT ↦ by
      have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
      simp only [secondRawMoment_def, y1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hT_pos.ne']; norm_num
  }
  have hD : IsAdaptiveDesign uniformFiltration unitUniformProductMeasure p1 Z1 :=
    clipOgdSim_isAdaptiveDesign y1 1 fun t ↦ le_of_lt (rpowClippingSchedule.h_gt_two _
      (by linarith [Nat.cast_nonneg (α := ℝ) t]))
  have hreg_nn : ∀ T : ℕ, 0 < T → 0 ≤ ∫ ω, neymanRegret y1 (fun t ↦ p1 t ω) T ∂
      unitUniformProductMeasure := fun T _ ↦
    integral_nonneg fun ω ↦ const_neymanRegret_nonneg (fun t ↦ p1 t ω)
      (fun t ↦ hD.prob_mem_Ioo t ω) T
  have hbnd : ∀ t : ℕ, 1 ≤ t → ∀ ω : UniformSampleSpace,
      p1 t ω = 1 / rpowClip ((t : ℝ) + 1) ∨ p1 t ω = 1 - 1 / rpowClip ((t : ℝ) + 1) :=
    fun t ht ω ↦ rpowClip_bounce_boundary (fun s ↦ Z1 s ω) ht
  have hl2_ge : ∀ T : ℕ, 1 ≤ T → (1 / 16 : ℝ) ≤
      ∫ ω, (p1 T ω - optimalPropensity y1 T) ^ 2 ∂unitUniformProductMeasure := fun T hT ↦ by
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    have hpStar : optimalPropensity y1 T = 1 / 2 := by
      have hm : ∀ b, secondRawMoment y1 b T = 1 := fun _ ↦ by
        simp only [secondRawMoment_def, y1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hT_pos.ne']
      rw [optimalPropensity_def, hm true, hm false, Real.sqrt_one]; norm_num
    have hpt : ∀ ω : UniformSampleSpace, (1 / 16 : ℝ) ≤ (p1 T ω - optimalPropensity y1 T) ^ 2 :=
      fun ω ↦ by
        rw [hpStar]
        have hge4 : 4 ≤ rpowClip ((T : ℝ) + 1) := by
          dsimp only [rpowClip]
          linarith [Real.one_le_rpow (by linarith : (1 : ℝ) ≤ (T : ℝ) + 1)
            (by norm_num : (0 : ℝ) ≤ 2 / 5)]
        have hδ : 1 / rpowClip ((T : ℝ) + 1) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) hge4
        rcases hbnd T hT ω with h | h <;> rw [h] <;> nlinarith
    have hint : Integrable (fun ω ↦ (p1 T ω - optimalPropensity y1 T) ^ 2)
        unitUniformProductMeasure :=
      hD.integrable_of_bounded (((hD.prob_stronglyMeasurable T).sub stronglyMeasurable_const).pow 2)
        (B := 1) fun ω ↦ by
          rw [hpStar, abs_pow]
          have h1 : |p1 T ω - 1 / 2| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [(hD.prob_mem_Ioo T ω).1, (hD.prob_mem_Ioo T ω).2]
          simpa using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hmono := integral_mono (integrable_const (1 / 16 : ℝ)) hint hpt
    simpa only [integral_const, probReal_univ, one_smul] using hmono
  have htend : Filter.Tendsto
      (fun T : ℕ ↦ rpowClip (T : ℝ) ^ 2 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ))
      Filter.atTop (nhds 0) := by
    have hub : Filter.Tendsto (fun T : ℕ ↦ (320 : ℝ) / (T : ℝ) ^ ((1 : ℝ) / 10))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
        tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with T hT
      have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
      have hlog_nn : 0 ≤ Real.log ((T : ℝ) + 1) := Real.log_nonneg (by linarith)
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 1] with T hT
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
      have hT_pos : 0 < (T : ℝ) := by linarith
      have hT1_pos : 0 < (T : ℝ) + 1 := by linarith
      have hlog_le : Real.log ((T : ℝ) + 1) + 1 ≤ 20 * (T : ℝ) ^ ((1 : ℝ) / 10) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT1_pos ((1 : ℝ) / 10))
        rw [Real.log_rpow hT1_pos] at h1
        have h2 : ((T : ℝ) + 1) ^ ((1 : ℝ) / 10) ≤ 2 * (T : ℝ) ^ ((1 : ℝ) / 10) := by
          have hle2 : (T : ℝ) + 1 ≤ 2 * (T : ℝ) := by linarith
          calc ((T : ℝ) + 1) ^ ((1 : ℝ) / 10)
            _ ≤ (2 * (T : ℝ)) ^ ((1 : ℝ) / 10) :=
                Real.rpow_le_rpow hT1_pos.le hle2 (by norm_num)
            _ = (2 : ℝ) ^ ((1 : ℝ) / 10) * (T : ℝ) ^ ((1 : ℝ) / 10) :=
                Real.mul_rpow (by norm_num) hT_pos.le
            _ ≤ 2 * (T : ℝ) ^ ((1 : ℝ) / 10) := by
                have h2p : (2 : ℝ) ^ ((1 : ℝ) / 10) ≤ 2 := by
                  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                    (by norm_num : (1 : ℝ) / 10 ≤ 1)
                exact mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hT_pos.le _)
        linarith
      have hh2_eq : rpowClip (T : ℝ) ^ 2 = 16 * (T : ℝ) ^ ((4 : ℝ) / 5) := by
        dsimp only [rpowClip]
        rw [mul_pow, ← Real.rpow_natCast ((T : ℝ) ^ ((2 : ℝ) / 5)) 2, ← Real.rpow_mul hT_pos.le]
        norm_num
      have hmul_pow : (T : ℝ) ^ ((4 : ℝ) / 5) * (T : ℝ) ^ ((1 : ℝ) / 10) / (T : ℝ) =
          1 / (T : ℝ) ^ ((1 : ℝ) / 10) := by
        have h1 : (T : ℝ) ^ ((4 : ℝ) / 5) * (T : ℝ) ^ ((1 : ℝ) / 10) *
            (T : ℝ) ^ ((1 : ℝ) / 10) = (T : ℝ) := by
          rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; norm_num
        have hp0 : (T : ℝ) ^ ((1 : ℝ) / 10) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
        rw [div_eq_div_iff hT_pos.ne' hp0, one_mul, h1]
      rw [hh2_eq]
      calc 16 * (T : ℝ) ^ ((4 : ℝ) / 5) * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ)
        _ ≤ 16 * (T : ℝ) ^ ((4 : ℝ) / 5) * (20 * (T : ℝ) ^ ((1 : ℝ) / 10)) / (T : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by positivity))
              hT_pos.le
        _ = 320 * ((T : ℝ) ^ ((4 : ℝ) / 5) * (T : ℝ) ^ ((1 : ℝ) / 10) / (T : ℝ)) := by ring
        _ = 320 / (T : ℝ) ^ ((1 : ℝ) / 10) := by rw [hmul_pow]; ring
  refine ⟨UniformSampleSpace, MeasurableSpace.pi, uniformFiltration, unitUniformProductMeasure,
    inferInstance, y1, 1, 1, rpowClip, rpowClipInv, Z1,
    hB, rpowClippingSchedule, hD, hreg_nn, hbnd, hl2_ge, htend, ?_, ?_⟩
  · intro K₁ K₂ hK₁ hK₂
    have hev : ∀ᶠ T : ℕ in Filter.atTop,
        K₂ * (rpowClip (T : ℝ) ^ 2 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ)) < 1 / 16 := by
      have hK2_t : Filter.Tendsto (fun T : ℕ ↦
          K₂ * (rpowClip (T : ℝ) ^ 2 * (Real.log ((T : ℝ) + 1) + 1) / (T : ℝ)))
          Filter.atTop (nhds 0) := by simpa using htend.const_mul K₂
      exact hK2_t.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
    obtain ⟨T, hT_ge, hT_lt⟩ := (Filter.eventually_ge_atTop 1 |>.and hev).exists
    refine ⟨T, hT_ge, ?_⟩
    have hterm1 : -K₁ * ((∫ ω, neymanRegret y1 (fun t ↦ p1 t ω) T ∂unitUniformProductMeasure) /
        (T : ℝ)) ≤ 0 := by
      have hdiv : 0 ≤ (∫ ω, neymanRegret y1 (fun t ↦ p1 t ω) T ∂unitUniformProductMeasure) /
          (T : ℝ) := div_nonneg (hreg_nn T hT_ge) (Nat.cast_nonneg T)
      nlinarith
    linarith [hl2_ge T hT_ge]
  · intro hconv
    have hev := hconv.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
    obtain ⟨T, hT_ge, hT_lt⟩ := (Filter.eventually_ge_atTop 1 |>.and hev).exists
    linarith [hl2_ge T hT_ge]

/-! ### Disproof 3: Necessity of Per-Group Moment Lower Bounds in Theorem 3 -/

private def mgDisproofCovariates (t : ℕ) : Fin 2 :=
  if t = 0 then 0 else if t % 2 = 1 then 1 else 0

private def mgDisproofOutcomes (t : ℕ) (b : Bool) : ℝ :=
  if t = 0 then 2 else if t % 2 = 1 then (if b then 2 else 0) else (if b then 0 else 2)

private noncomputable def logClip (s : ℝ) : ℝ :=
  3 + Real.log s

private noncomputable def logClipInv (v : ℝ) : ℝ :=
  Real.exp (max 0 (v - 3))

private lemma logClippingSchedule : ClippingSchedule logClip logClipInv where
  h_gt_two s hs := by
    have := Real.log_nonneg hs; dsimp only [logClip]; linarith
  h_strictMono x hx y _ hxy := by
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (Set.mem_Ici.mp hx)
    dsimp only [logClip]; linarith [Real.log_lt_log hx_pos hxy]
  left_inv x hx := by
    have hnn := Real.log_nonneg hx
    dsimp only [logClip, logClipInv]
    rw [show 3 + Real.log x - 3 = Real.log x by ring, max_eq_right hnn,
      Real.exp_log (by linarith)]
  right_inv v hv := by
    have h3 : 3 ≤ v := by dsimp only [logClip] at hv; simpa using hv
    dsimp only [logClip, logClipInv]
    rw [max_eq_right (by linarith), Real.log_exp]; ring
  hInv_ge_one v := Real.one_le_exp (le_max_left 0 _)

private lemma mgDisproofOutcomeBounds : OutcomeBounds mgDisproofOutcomes 1 2 where
  c_pos := by norm_num
  c_le_C := by norm_num
  abs_le t b := by
    dsimp only [mgDisproofOutcomes]; split_ifs <;> norm_num
  round_sq_ge t := by
    by_cases ht0 : t = 0
    · simp [mgDisproofOutcomes, ht0]; norm_num
    · by_cases hm : t % 2 = 1 <;> simp [mgDisproofOutcomes, ht0, hm]
  avg_sq_ge T b hT := by
    have hsum_ge : ∀ n : ℕ, (n : ℝ) ≤ ∑ t ∈ Finset.range n, mgDisproofOutcomes t b ^ 2 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
          match n with
          | 0 => simp
          | 1 => simp [mgDisproofOutcomes]
          | 2 =>
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
              cases b <;> simp [mgDisproofOutcomes] <;> norm_num
          | k + 3 =>
              have hk : ((k + 1 : ℕ) : ℝ) ≤
                  ∑ t ∈ Finset.range (k + 1), mgDisproofOutcomes t b ^ 2 := ih (k + 1) (by omega)
              rw [Finset.sum_range_succ, Finset.sum_range_succ]
              have hpair : mgDisproofOutcomes (k + 1) b ^ 2 +
                  mgDisproofOutcomes (k + 2) b ^ 2 = 4 := by
                have hmod : (k + 1) % 2 = 1 ∨ (k + 1) % 2 = 0 := by omega
                rcases hmod with hm | hm
                · have hm2 : (k + 2) % 2 = 0 := by omega
                  cases b <;> simp [mgDisproofOutcomes, hm, hm2] <;> norm_num
                · have hm1 : (k + 1) % 2 ≠ 1 := by omega
                  have hm2 : (k + 2) % 2 = 1 := by omega
                  cases b <;> simp [mgDisproofOutcomes, hm1, hm2] <;> norm_num
              push_cast at hk ⊢; linarith
    have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
    rw [secondRawMoment_def, one_div_mul_eq_div, le_div_iff₀ hT_pos]
    simpa using hsum_ge T

private lemma sum_odd_indicator (T : ℕ) :
    (∑ t ∈ Finset.range T, if t % 2 = 1 then (1 : ℝ) else 0) = ((T / 2 : ℕ) : ℝ) := by
  induction T with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hn : n % 2 = 1
      · have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
        simp only [hn, ↓reduceIte, hdiv]; push_cast; ring
      · have hdiv : (n + 1) / 2 = n / 2 := by omega
        simp only [hn, ↓reduceIte, hdiv, add_zero]

private lemma mgDisproof_group1_regret_eq (p : ℕ → ℝ) (T : ℕ) :
    groupSubsequenceRegret (witnessGroups 1) mgDisproofCovariates mgDisproofOutcomes p T =
      (∑ t ∈ Finset.range T, if t % 2 = 1 then 4 / p t else 0) - 4 * ((T / 2 : ℕ) : ℝ) := by
  have hmem : ∀ t : ℕ, mgDisproofCovariates t ∈ witnessGroups 1 ↔ t % 2 = 1 := fun t ↦ by
    dsimp only [mgDisproofCovariates, witnessGroups]
    by_cases ht0 : t = 0
    · subst ht0; simp
    · by_cases hmod : t % 2 = 1 <;> simp [ht0, hmod]
  have hterm : ∀ (t : ℕ) (q : ℝ), (witnessGroups 1).indicator
      (fun _ ↦ neymanObjective mgDisproofOutcomes t (p t) - neymanObjective mgDisproofOutcomes t q)
      (mgDisproofCovariates t) = if t % 2 = 1 then 4 / p t - 4 / q else 0 := fun t q ↦ by
    by_cases hm : t % 2 = 1
    · have ht0 : t ≠ 0 := by omega
      rw [Set.indicator_of_mem ((hmem t).mpr hm), neymanObjective_def, neymanObjective_def]
      simp [mgDisproofOutcomes, ht0, hm]; ring
    · rw [Set.indicator_of_notMem (mt (hmem t).mp hm)]; simp [hm]
  have hsum_q : ∀ q : ℝ, (∑ t ∈ Finset.range T, (witnessGroups 1).indicator
      (fun _ ↦ neymanObjective mgDisproofOutcomes t (p t) - neymanObjective mgDisproofOutcomes t q)
      (mgDisproofCovariates t)) =
      (∑ t ∈ Finset.range T, if t % 2 = 1 then 4 / p t else 0) -
        (4 / q) * ((T / 2 : ℕ) : ℝ) := fun q ↦ by
    simp_rw [hterm]
    have hsplit : (∑ t ∈ Finset.range T, if t % 2 = 1 then 4 / p t - 4 / q else 0) =
        (∑ t ∈ Finset.range T, if t % 2 = 1 then 4 / p t else 0) -
          (∑ t ∈ Finset.range T, if t % 2 = 1 then 4 / q else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
    have hq_sum : (∑ t ∈ Finset.range T, if t % 2 = 1 then 4 / q else 0) =
        (4 / q) * ((T / 2 : ℕ) : ℝ) := by
      rw [← sum_odd_indicator T, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
    rw [hsplit, hq_sum]
  refine le_antisymm ?_ ?_
  · refine groupSubsequenceRegret_le fun q hq ↦ ?_
    rw [hsum_q q]
    have h4q : 4 ≤ 4 / q := by rw [le_div_iff₀ hq.1]; linarith [hq.2]
    have hmul := mul_le_mul_of_nonneg_right h4q (Nat.cast_nonneg (α := ℝ) (T / 2))
    linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let M : ℝ := 4 * ((T / 2 : ℕ) : ℝ) + 1
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min (1 / 2 : ℝ) (ε / (2 * M))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hq_Ioo : 1 - δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hle := le_groupSubsequenceRegret (witnessGroups 1) mgDisproofCovariates
      mgDisproofOutcomes p T hq_Ioo
    rw [hsum_q (1 - δ)] at hle
    have hdiff : (4 / (1 - δ) - 4) * ((T / 2 : ℕ) : ℝ) ≤ ε := by
      have h1 : 4 / (1 - δ) - 4 = 4 * δ / (1 - δ) := by
        field_simp [(by linarith : (1 : ℝ) - δ ≠ 0)]; ring
      have h2 : 4 * δ / (1 - δ) ≤ 8 * δ := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have h3 : (8 * δ) * ((T / 2 : ℕ) : ℝ) = 2 * (4 * ((T / 2 : ℕ) : ℝ)) * δ := by ring
      have h4 : 2 * (4 * ((T / 2 : ℕ) : ℝ)) * δ ≤ 2 * M * (ε / (2 * M)) :=
        mul_le_mul (by dsimp only [M]; linarith) (min_le_right _ _) hδ_pos.le (by positivity)
      have h5 : 2 * M * (ε / (2 * M)) = ε := by field_simp [hM_pos.ne']
      calc (4 / (1 - δ) - 4) * ((T / 2 : ℕ) : ℝ)
        _ ≤ (8 * δ) * ((T / 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (h1 ▸ h2) (Nat.cast_nonneg _)
        _ ≤ ε := by linarith
    linarith

/-- Asymptotic real-carrier disproof showing that under global `OutcomeBounds` alone (without
per-group moment lower bounds), MGATE's multigroup Neyman
regret can grow as $\Omega(T / h(T))$ and exceed $K \sqrt{|\mathcal{G}|} h(T)^5 \sqrt{T}$ for
every constant $K \ge 0$, refuting the literal Theorem 3 bound without
per-group moment assumptions. -/
theorem disproof_thm3_without_groupwise_moment_bound :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (ℱ : Filtration ℕ m0) (P : Measure Ω),
      IsProbabilityMeasure P ∧
      ∃ (G : Fin 2 → Set (Fin 2)) (x : ℕ → Fin 2) (y : ℕ → Bool → ℝ)
        (c C : ℝ) (h hInv : ℝ → ℝ) (Z : ℕ → Ω → Bool),
        OutcomeBounds y c C ∧
        ClippingSchedule h hInv ∧
        IsAdaptiveDesign ℱ P (fun t ω ↦ mgateDesign G x y c h (fun s ↦ Z s ω) t) Z ∧
        (∀ T : ℕ, 2 ≤ T →
          2 * ((T / 2 : ℕ) : ℝ) / h (T : ℝ) ≤
            multigroupNeymanRegret P G x y
              (fun t ω ↦ mgateDesign G x y c h (fun s ↦ Z s ω) t) T) ∧
        (∀ K : ℝ, 0 ≤ K → ∃ T : ℕ, 0 < T ∧
          K * Real.sqrt (2 : ℝ) * h (T : ℝ) ^ 5 * Real.sqrt (T : ℝ) <
            multigroupNeymanRegret P G x y
              (fun t ω ↦ mgateDesign G x y c h (fun s ↦ Z s ω) t) T) := by
  let Zm : ℕ → UniformSampleSpace → Bool :=
    fun t ω ↦ mgateSimZ witnessGroups mgDisproofCovariates mgDisproofOutcomes 1 logClip ω t
  let pm : ℕ → UniformSampleSpace → ℝ :=
    fun t ω ↦ mgateDesign witnessGroups mgDisproofCovariates mgDisproofOutcomes 1 logClip
      (fun s ↦ Zm s ω) t
  have hD : IsAdaptiveDesign uniformFiltration unitUniformProductMeasure pm Zm :=
    mgateSim_isAdaptiveDesign witnessGroups mgDisproofCovariates mgDisproofOutcomes 1
      logClippingSchedule.h_gt_two logClippingSchedule.h_strictMono
  have hclip := mgate_isClipped witnessGroups mgDisproofCovariates mgDisproofOutcomes 1
    logClippingSchedule.h_gt_two logClippingSchedule.h_strictMono Zm
  rw [isClippedDesign_def] at hclip
  have hlb : ∀ T : ℕ, 2 ≤ T →
      2 * ((T / 2 : ℕ) : ℝ) / logClip (T : ℝ) ≤
        multigroupNeymanRegret unitUniformProductMeasure witnessGroups mgDisproofCovariates
          mgDisproofOutcomes pm T := fun T hT ↦ by
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr (by omega)
    set H : ℝ := logClip (T : ℝ)
    have hH_gt2 : 2 < H := logClippingSchedule.h_gt_two (T : ℝ) hT1
    have hH_pos : 0 < H := by linarith
    have hpt_eq : ∀ ω : UniformSampleSpace,
        groupSubsequenceRegret (witnessGroups 1) mgDisproofCovariates mgDisproofOutcomes
          (fun t ↦ pm t ω) T =
        (∑ t ∈ Finset.range T, if t % 2 = 1 then 4 / pm t ω else 0) - 4 * ((T / 2 : ℕ) : ℝ) :=
      fun ω ↦ mgDisproof_group1_regret_eq (fun t ↦ pm t ω) T
    have hpt_le : ∀ ω : UniformSampleSpace,
        2 * ((T / 2 : ℕ) : ℝ) / H ≤
          groupSubsequenceRegret (witnessGroups 1) mgDisproofCovariates mgDisproofOutcomes
            (fun t ↦ pm t ω) T := fun ω ↦ by
      rw [hpt_eq ω]
      have hterm_ge : ∀ t ∈ Finset.range T,
          (if t % 2 = 1 then 4 + 2 / H else 0) ≤ if t % 2 = 1 then 4 / pm t ω else 0 :=
        fun t ht ↦ by
          split_ifs
          · have ht_lt : t < T := Finset.mem_range.mp ht
            have ht1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
            have hht_pos : 0 < logClip ((t : ℝ) + 1) := by
              linarith [logClippingSchedule.h_gt_two _ ht1]
            have hinv : 1 / H ≤ 1 / logClip ((t : ℝ) + 1) :=
              one_div_le_one_div_of_le hht_pos
                (logClippingSchedule.h_strictMono.monotoneOn ht1 hT1
                  (by exact_mod_cast Nat.succ_le_of_lt ht_lt))
            have hp_hi : pm t ω ≤ 1 - 1 / H := (hclip t ω).2.trans (by linarith)
            have hp_pos : 0 < pm t ω := hD.prob_pos t ω
            have h1H_pos : 0 < 1 - 1 / H := by
              have : 1 / H < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hH_gt2; linarith
            have h1 : 4 / (1 - 1 / H) ≤ 4 / pm t ω :=
              div_le_div_of_nonneg_left (by norm_num) hp_pos hp_hi
            have h2 : 4 + 2 / H ≤ 4 / (1 - 1 / H) := by
              rw [le_div_iff₀ h1H_pos]
              have hident : (4 + 2 / H) * (1 - 1 / H) = 4 - (2 / H) * (1 + 1 / H) := by ring
              have hpos_term : 0 < (2 / H) * (1 + 1 / H) := by positivity
              linarith
            exact h2.trans h1
          · exact le_rfl
      have hsum_ge := Finset.sum_le_sum hterm_ge
      have hsum_val : (∑ t ∈ Finset.range T, if t % 2 = 1 then 4 + 2 / H else 0) =
          (4 + 2 / H) * ((T / 2 : ℕ) : ℝ) := by
        rw [← sum_odd_indicator T, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
      rw [hsum_val] at hsum_ge
      linarith [show (4 + 2 / H) * ((T / 2 : ℕ) : ℝ) - 4 * ((T / 2 : ℕ) : ℝ) =
        2 * ((T / 2 : ℕ) : ℝ) / H by ring]
    have hsm : StronglyMeasurable[uniformFiltration T] (fun ω ↦
        groupSubsequenceRegret (witnessGroups 1) mgDisproofCovariates mgDisproofOutcomes
          (fun t ↦ pm t ω) T) := by
      simp_rw [hpt_eq]
      refine (Finset.stronglyMeasurable_fun_sum (Finset.range T) fun t ht ↦ ?_).sub
        stronglyMeasurable_const
      by_cases hm : t % 2 = 1
      · simp only [hm, ↓reduceIte]
        exact stronglyMeasurable_const.div ((hD.prob_stronglyMeasurable t).mono
          (uniformFiltration.mono (le_of_lt (Finset.mem_range.mp ht))))
      · simp only [hm, ↓reduceIte]; exact stronglyMeasurable_const
    have hint : Integrable (fun ω ↦
        groupSubsequenceRegret (witnessGroups 1) mgDisproofCovariates mgDisproofOutcomes
          (fun t ↦ pm t ω) T) unitUniformProductMeasure :=
      hD.integrable_of_bounded hsm
        (B := (T : ℝ) * (4 * H) + 4 * ((T / 2 : ℕ) : ℝ)) fun ω ↦ by
          rw [hpt_eq ω]
          have hsum_nn : 0 ≤ ∑ t ∈ Finset.range T, if t % 2 = 1 then 4 / pm t ω else 0 :=
            Finset.sum_nonneg fun t _ ↦ by
              split_ifs
              · exact div_nonneg (by norm_num) (hD.prob_pos t ω).le
              · exact le_rfl
          have hsum_le : (∑ t ∈ Finset.range T, if t % 2 = 1 then 4 / pm t ω else 0) ≤
              (T : ℝ) * (4 * H) := by
            refine (Finset.sum_le_sum (g := fun _ ↦ 4 * H) fun t ht ↦ ?_).trans_eq (by simp)
            split_ifs
            · have ht1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
              have hht_pos : 0 < logClip ((t : ℝ) + 1) := by
                linarith [logClippingSchedule.h_gt_two _ ht1]
              have hlo : 1 / H ≤ pm t ω :=
                (one_div_le_one_div_of_le hht_pos (logClippingSchedule.h_strictMono.monotoneOn ht1
                  hT1 (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp ht)))).trans
                  (hclip t ω).1
              have hinv_le : 1 / pm t ω ≤ H :=
                (div_le_iff₀ (hD.prob_pos t ω)).mpr
                  (by have := (div_le_iff₀ hH_pos).mp hlo; linarith)
              linarith [show 4 / pm t ω = 4 * (1 / pm t ω) by ring]
            · positivity
          rw [abs_le]; constructor <;> linarith [show 0 ≤ (T : ℝ) * (4 * H) by positivity,
            show 0 ≤ 4 * ((T / 2 : ℕ) : ℝ) by positivity]
    have hint_le : 2 * ((T / 2 : ℕ) : ℝ) / H ≤
        groupConditionalNeymanRegret unitUniformProductMeasure (witnessGroups 1)
          mgDisproofCovariates mgDisproofOutcomes pm T := by
      rw [groupConditionalNeymanRegret_def]
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono (integrable_const (2 * ((T / 2 : ℕ) : ℝ) / H)) hint hpt_le
    rw [multigroupNeymanRegret_def]
    exact hint_le.trans (le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨1, rfl⟩)
  refine ⟨UniformSampleSpace, MeasurableSpace.pi, uniformFiltration, unitUniformProductMeasure,
    inferInstance, witnessGroups, mgDisproofCovariates, mgDisproofOutcomes, 1, 2,
    logClip, logClipInv, Zm,
    mgDisproofOutcomeBounds, logClippingSchedule, hD, hlb, ?_⟩
  intro K hK
  let B : ℝ := K * 2 * (24 : ℝ) ^ 6 + 1
  have hB_pos : 0 < B := by positivity
  let m : ℕ := Nat.ceil (B ^ 4) + 1
  let T : ℕ := 2 * m
  have hT_ge2 : 2 ≤ T := by dsimp only [T, m]; omega
  have hT_pos_nat : 0 < T := by omega
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT_pos_nat
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT_pos_nat
  have hH_pos : 0 < logClip (T : ℝ) := by linarith [logClippingSchedule.h_gt_two (T : ℝ) hT_ge1]
  have hT_half : 2 * ((T / 2 : ℕ) : ℝ) = (T : ℝ) := by
    have : T / 2 = m := by dsimp only [T]; omega
    rw [this]; dsimp only [T]; push_cast; ring
  have hT_gt_B4 : B ^ 4 < (T : ℝ) := by
    have hm_gt : B ^ 4 < (m : ℝ) := by
      have hceil : B ^ 4 ≤ (Nat.ceil (B ^ 4) : ℝ) := Nat.le_ceil _
      dsimp only [m]; push_cast; linarith
    dsimp only [T]; push_cast; linarith [pow_pos hB_pos 4]
  have hB_lt_T14 : B < (T : ℝ) ^ ((1 : ℝ) / 4) := by
    have hpow : B ^ 4 < ((T : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by
      rw [← Real.rpow_natCast ((T : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hT_pos.le]
      norm_num; exact hT_gt_B4
    by_contra hle; push Not at hle
    exact not_lt_of_ge (pow_le_pow_left₀ (Real.rpow_nonneg hT_pos.le _) hle 4) hpow
  have hlog_le : logClip (T : ℝ) ≤ 24 * (T : ℝ) ^ ((1 : ℝ) / 24) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT_pos ((1 : ℝ) / 24))
    rw [Real.log_rpow hT_pos] at h1
    dsimp only [logClip]; linarith
  have hh6_le : logClip (T : ℝ) ^ 6 ≤ (24 : ℝ) ^ 6 * (T : ℝ) ^ ((1 : ℝ) / 4) := by
    calc logClip (T : ℝ) ^ 6
      _ ≤ (24 * (T : ℝ) ^ ((1 : ℝ) / 24)) ^ 6 := pow_le_pow_left₀ hH_pos.le hlog_le 6
      _ = (24 : ℝ) ^ 6 * ((T : ℝ) ^ ((1 : ℝ) / 24)) ^ 6 := by ring
      _ = (24 : ℝ) ^ 6 * (T : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast ((T : ℝ) ^ ((1 : ℝ) / 24)) 6, ← Real.rpow_mul hT_pos.le]
          norm_num
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]; norm_num
  have hT14_sq : (T : ℝ) ^ ((1 : ℝ) / 4) * (T : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (T : ℝ) := by
    rw [← Real.rpow_add hT_pos, Real.sqrt_eq_rpow]; norm_num
  have hstrict : K * Real.sqrt 2 * logClip (T : ℝ) ^ 6 < Real.sqrt (T : ℝ) := by
    have h1 : K * Real.sqrt 2 * logClip (T : ℝ) ^ 6 ≤
        K * 2 * ((24 : ℝ) ^ 6 * (T : ℝ) ^ ((1 : ℝ) / 4)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt2_le hK) hh6_le (pow_nonneg hH_pos.le 6)
        (by positivity)
    have h2 : K * 2 * ((24 : ℝ) ^ 6 * (T : ℝ) ^ ((1 : ℝ) / 4)) <
        B * (T : ℝ) ^ ((1 : ℝ) / 4) := by
      have hpos14 : 0 < (T : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hT_pos _
      dsimp only [B]; nlinarith
    have h3 : B * (T : ℝ) ^ ((1 : ℝ) / 4) < Real.sqrt (T : ℝ) := by
      rw [← hT14_sq]
      exact mul_lt_mul_of_pos_right hB_lt_T14 (Real.rpow_pos_of_pos hT_pos _)
    linarith
  have hfinal : K * Real.sqrt 2 * logClip (T : ℝ) ^ 5 * Real.sqrt (T : ℝ) <
      (T : ℝ) / logClip (T : ℝ) := by
    rw [lt_div_iff₀ hH_pos]
    have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
    have hmul := mul_lt_mul_of_pos_right hstrict hsqrt_pos
    rw [Real.mul_self_sqrt hT_pos.le] at hmul
    linarith [show K * Real.sqrt 2 * logClip (T : ℝ) ^ 5 * Real.sqrt (T : ℝ) * logClip (T : ℝ) =
      K * Real.sqrt 2 * logClip (T : ℝ) ^ 6 * Real.sqrt (T : ℝ) by ring]
  refine ⟨T, hT_pos_nat, ?_⟩
  have hlbT := hlb T hT_ge2
  rw [hT_half] at hlbT
  linarith

end WitnessesAndDisproofs

end Papers.arxiv_2502_17427
