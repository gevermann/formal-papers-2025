/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar, "Active
   Nonparametric Two-Sample Testing by Betting on Heterogeneous Data Sources", arXiv:2512.22403,
   https://arxiv.org/abs/2512.22403v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22403.SelectionBounds
public import Papers.arxiv_2512_22403.PowerOne
public import Papers.arxiv_2512_22403.ConcentrationEvents
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.InfinitePi

/-!
# Canonical Active Two-Sample Testing Space and Joint Intended-Domain Non-Vacuity

Constructs a canonical infinite-product sequential probability space realizing active nonparametric
two-sample testing for arbitrary source counts `K ≥ 1` and paired source laws, together with a
reusable standard two-source instance (`stdTwoSource`) and the joint intended-domain non-vacuity
witness `exists_joint_activeTwoSample_witness` satisfying all standing assumptions and main-theorem
hypotheses simultaneously.

## Main declarations

- `Papers.arxiv_2512_22403.CanonStep`, `Papers.arxiv_2512_22403.CanonSpace`
- `Papers.arxiv_2512_22403.canonMeas`, `Papers.arxiv_2512_22403.canonFiltration`
- `Papers.arxiv_2512_22403.canonX₁`, `Papers.arxiv_2512_22403.canonX₂`,
  `Papers.arxiv_2512_22403.canonPred`, `Papers.arxiv_2512_22403.canonSel`
- `Papers.arxiv_2512_22403.isConditionalPairedSource_canon`,
  `Papers.arxiv_2512_22403.isVanishingGreedyPolicy_canon`,
  `Papers.arxiv_2512_22403.isConditionalPairedSource_const`
- `Papers.arxiv_2512_22403.exists_joint_activeTwoSample_witness`

## Source correspondence

- `arXiv:2512.22403` (`arXiv_v0.tex`): Section II (`\label{sec:problem_form}`), Definition 1
  (`\label{def:ASN2T}`), Section IV-A (`\label{sec:main_results}`), and Theorem 1
  (`\label{thm:main_thm}`).
-/

@[expose] public section

namespace Papers.arxiv_2512_22403

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Reusable Canonical Sequential Active Testing Probability Space -/

section CanonicalSpace

/-- Uniform discrete probability measure on `Fin K`. -/
noncomputable def unifFin (K : ℕ) : Measure (Fin K) :=
  (K : ℝ≥0∞)⁻¹ • ∑ k : Fin K, Measure.dirac k

lemma unifFin_apply {K : ℕ} (S : Set (Fin K)) (hS : MeasurableSet S) :
    unifFin K S = (K : ℝ≥0∞)⁻¹ * ∑ j : Fin K, S.indicator 1 j := by
  simp [unifFin, Measure.dirac_apply' _ hS]

instance instIsProbabilityMeasureUnifFin (K : ℕ) [NeZero K] :
    IsProbabilityMeasure (unifFin K) :=
  ⟨by
    rw [unifFin_apply Set.univ MeasurableSet.univ]
    simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne K)) (ENNReal.natCast_ne_top K)]⟩

lemma unifFin_real_singleton {K : ℕ} (k : Fin K) :
    (unifFin K).real {k} = 1 / (K : ℝ) := by
  classical
  have hs : unifFin K {k} = (K : ℝ≥0∞)⁻¹ := by
    rw [unifFin_apply {k} (measurableSet_singleton k)]; simp [Set.indicator_apply]
  rw [Measure.real, hs, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- Bernoulli coin at round `s` selecting exploration (`true`) with probability
`exploreRate C s`. -/
noncomputable def exploreCoin (C : ℝ) (hC : 0 ≤ C) (s : ℕ) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false
    ⟨exploreRate C s, ⟨exploreRate_nonneg hC s, exploreRate_le_one C s⟩⟩

instance instIsProbabilityMeasureExploreCoin (C : ℝ) (hC : 0 ≤ C) (s : ℕ) :
    IsProbabilityMeasure (exploreCoin C hC s) := by dsimp only [exploreCoin]; infer_instance

lemma exploreCoin_real_true {C : ℝ} (hC : 0 ≤ C) (s : ℕ) :
    (exploreCoin C hC s).real {true} = exploreRate C s := by simp [exploreCoin]

lemma exploreCoin_real_false {C : ℝ} (hC : 0 ≤ C) (s : ℕ) :
    (exploreCoin C hC s).real {false} = 1 - exploreRate C s := by simp [exploreCoin]

/-- Single-round outcome space storing the exploration coin, uniform source draw, and `K` pairs. -/
abbrev CanonStep (K : ℕ) (𝒳 : Type*) := (Bool × Fin K) × (Fin K → 𝒳 × 𝒳)

/-- Infinite-horizon sequential outcome space for `K`-source active two-sample testing. -/
abbrev CanonSpace (K : ℕ) (𝒳 : Type*) := ℕ → CanonStep K 𝒳

/-- Control distribution `(exploreCoin C hC s) × (unifFin K)` at round `s`. -/
noncomputable def ctrlMeas (C : ℝ) (hC : 0 ≤ C) (K s : ℕ) : Measure (Bool × Fin K) :=
  (exploreCoin C hC s).prod (unifFin K)

/-- Product observation measure across all `K` paired sources at a single round. -/
noncomputable def obsMeas {K : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P₁ P₂ : Fin K → Measure 𝒳) : Measure (Fin K → 𝒳 × 𝒳) :=
  Measure.pi fun k ↦ (P₁ k).prod (P₂ k)

/-- Joint single-round step measure on `CanonStep K 𝒳`. -/
noncomputable def stepMeas {K : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (C : ℝ) (hC : 0 ≤ C) (P₁ P₂ : Fin K → Measure 𝒳) (s : ℕ) : Measure (CanonStep K 𝒳) :=
  (ctrlMeas C hC K s).prod (obsMeas P₁ P₂)

/-- Infinite-product probability measure `canonMeas` on `CanonSpace K 𝒳`. -/
noncomputable def canonMeas {K : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (C : ℝ) (hC : 0 ≤ C) (P₁ P₂ : Fin K → Measure 𝒳) : Measure (CanonSpace K 𝒳) :=
  Measure.infinitePi (stepMeas C hC P₁ P₂)

lemma ctrlMeas_def (C : ℝ) (hC : 0 ≤ C) (K s : ℕ) :
    ctrlMeas C hC K s = (exploreCoin C hC s).prod (unifFin K) := rfl

lemma obsMeas_def {K : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] (P₁ P₂ : Fin K → Measure 𝒳) :
    obsMeas P₁ P₂ = Measure.pi fun k ↦ (P₁ k).prod (P₂ k) := rfl

lemma stepMeas_def {K : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (C : ℝ) (hC : 0 ≤ C) (P₁ P₂ : Fin K → Measure 𝒳) (s : ℕ) :
    stepMeas C hC P₁ P₂ s = (ctrlMeas C hC K s).prod (obsMeas P₁ P₂) := rfl

lemma canonMeas_def {K : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (C : ℝ) (hC : 0 ≤ C) (P₁ P₂ : Fin K → Measure 𝒳) :
    canonMeas C hC P₁ P₂ = Measure.infinitePi (stepMeas C hC P₁ P₂) := rfl

lemma isProbabilityMeasure_ctrlMeas {K : ℕ} [NeZero K] {C : ℝ} (hC : 0 ≤ C) (s : ℕ) :
    IsProbabilityMeasure (ctrlMeas C hC K s) := by dsimp only [ctrlMeas]; infer_instance

lemma isProbabilityMeasure_obsMeas {K : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P₁ P₂ : Fin K → Measure 𝒳} (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k))
    (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) : IsProbabilityMeasure (obsMeas P₁ P₂) := by
  have _ := hP₁; have _ := hP₂; dsimp only [obsMeas]; infer_instance

lemma isProbabilityMeasure_stepMeas {K : ℕ} [NeZero K] {𝒳 : Type*} [MeasurableSpace 𝒳]
    {C : ℝ} (hC : 0 ≤ C) {P₁ P₂ : Fin K → Measure 𝒳}
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (s : ℕ) :
    IsProbabilityMeasure (stepMeas C hC P₁ P₂ s) := by
  have _ := isProbabilityMeasure_ctrlMeas (K := K) hC s
  have _ := isProbabilityMeasure_obsMeas hP₁ hP₂; dsimp only [stepMeas]; infer_instance

lemma isProbabilityMeasure_canonMeas {K : ℕ} [NeZero K] {𝒳 : Type*} [MeasurableSpace 𝒳]
    {C : ℝ} (hC : 0 ≤ C) {P₁ P₂ : Fin K → Measure 𝒳}
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) :
    IsProbabilityMeasure (canonMeas C hC P₁ P₂) := by
  have _ := isProbabilityMeasure_stepMeas hC hP₁ hP₂; dsimp only [canonMeas]; infer_instance

/-- Canonical natural filtration `ℱ t = σ(ω 0, ..., ω (t - 1))` on `CanonSpace K 𝒳`. -/
def canonFiltration (K : ℕ) (𝒳 : Type*) [MeasurableSpace 𝒳] :
    Filtration ℕ (inferInstance : MeasurableSpace (CanonSpace K 𝒳)) where
  seq t := TauCeti.Probability.blockSigma (fun i (ω : CanonSpace K 𝒳) ↦ ω i) (Set.Iio t)
  mono' _ _ hst := TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio hst)
  le' _ := TauCeti.Probability.blockSigma_le _ fun i _ ↦ measurable_pi_apply i

lemma measurable_eval_canonFiltration {K : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {s t : ℕ} (hst : s < t) : Measurable[canonFiltration K 𝒳 t] (fun ω : CanonSpace K 𝒳 ↦ ω s) :=
  TauCeti.Probability.measurable_blockSigma_of_mem
    (Z := fun i (ω : CanonSpace K 𝒳) ↦ ω i) (S := Set.Iio t) hst

/-- First-population observation at round `s` and source `k` on `CanonSpace K 𝒳`. -/
def canonX₁ {K : ℕ} {𝒳 : Type*} (s : ℕ) (k : Fin K) (ω : CanonSpace K 𝒳) : 𝒳 :=
  ((ω s).2 k).1

/-- Second-population observation at round `s` and source `k` on `CanonSpace K 𝒳`. -/
def canonX₂ {K : ℕ} {𝒳 : Type*} (s : ℕ) (k : Fin K) (ω : CanonSpace K 𝒳) : 𝒳 :=
  ((ω s).2 k).2

/-- Time- and history-independent prediction strategy generated by a source map `gPred`. -/
def canonPred {K : ℕ} {𝒳 Ω : Type*} (gPred : Fin K → 𝒳 → ℝ) :
    ℕ → Fin K → Ω → 𝒳 → ℝ := fun _ k _ ↦ gPred k

lemma canonPred_apply {K : ℕ} {𝒳 Ω : Type*} (gPred : Fin K → 𝒳 → ℝ) (t : ℕ) (k : Fin K)
    (ω : Ω) (x : 𝒳) : canonPred gPred t k ω x = gPred k x := rfl

/-- Deterministic tie-broken greedy index given empirical counts `cnt` and cumulative sums `tot`. -/
noncomputable def canonGreedyIdx {K : ℕ} [NeZero K] (cnt : Fin K → ℕ)
    (tot : Fin K → ℝ) : Fin K :=
  let μ : Fin K → WithBot ℝ := fun k ↦
    if cnt k = 0 then ⊥ else (((tot k / (cnt k : ℝ)) : ℝ) : WithBot ℝ)
  let M : WithBot ℝ := (Finset.univ : Finset (Fin K)).sup' Finset.univ_nonempty μ
  ((Finset.univ : Finset (Fin K)).filter fun k ↦ μ k = M).min' (by
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty μ
    exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀.symm⟩⟩)

/-- Running empirical source count and cumulative difference-sum state for `canonSel`. -/
noncomputable def canonState {K : ℕ} [NeZero K] {𝒳 : Type*} (gPred : Fin K → 𝒳 → ℝ) :
    ℕ → CanonSpace K 𝒳 → (Fin K → ℕ) × (Fin K → ℝ)
  | 0, _ => (0, 0)
  | s + 1, ω =>
    let st := canonState gPred s ω
    let chosen : Fin K := if (ω s).1.1 then (ω s).1.2 else canonGreedyIdx st.1 st.2
    (fun k ↦ st.1 k + if chosen = k then 1 else 0,
     fun k ↦ st.2 k + if chosen = k then gPred k ((ω s).2 k).1 - gPred k ((ω s).2 k).2 else 0)

/-- Vanishing greedy source selector `canonSel gPred s ω` on `CanonSpace K 𝒳`. -/
noncomputable def canonSel {K : ℕ} [NeZero K] {𝒳 : Type*} (gPred : Fin K → 𝒳 → ℝ)
    (s : ℕ) (ω : CanonSpace K 𝒳) : Fin K :=
  if (ω s).1.1 then (ω s).1.2
  else canonGreedyIdx (canonState gPred s ω).1 (canonState gPred s ω).2

lemma canonSel_eq_ite {K : ℕ} [NeZero K] {𝒳 : Type*} (gPred : Fin K → 𝒳 → ℝ)
    (s : ℕ) (ω : CanonSpace K 𝒳) :
    canonSel gPred s ω = if (ω s).1.1 then (ω s).1.2
      else exploitSource (canonSel gPred) (canonPred gPred) canonX₁ canonX₂ s ω := by
  have hst : (∀ k, (canonState gPred s ω).1 k = sourceCount (canonSel gPred) k s ω) ∧
      ∀ k, (canonState gPred s ω).2 k = ∑ r ∈ Finset.range s,
        if canonSel gPred r ω = k then
          roundDiff (canonPred gPred) canonX₁ canonX₂ r k ω else 0 := by
    induction s with
    | zero => simp [canonState]
    | succ s ih =>
      exact ⟨fun k ↦ by simp only [canonState, sourceCount_succ, ih.1 k, canonSel]; rfl,
        fun k ↦ by simp only [canonState, Finset.sum_range_succ, ih.2 k, canonSel, roundDiff_def,
          canonPred, canonX₁, canonX₂]; rfl⟩
  have hμ : ∀ k : Fin K,
      (if (canonState gPred s ω).1 k = 0 then (⊥ : WithBot ℝ)
       else ((((canonState gPred s ω).2 k / ((canonState gPred s ω).1 k : ℝ)) : ℝ) : WithBot ℝ)) =
      sourceEmpiricalMean (canonSel gPred) (canonPred gPred) canonX₁ canonX₂ k s ω :=
    fun k ↦ by simp only [sourceEmpiricalMean_def, hst.1 k, hst.2 k]
  simp only [canonSel, canonGreedyIdx, exploitSource_def, hμ]

private lemma measurable_canonGreedyIdx_comp {α : Type*} {m : MeasurableSpace α} {K : ℕ}
    [NeZero K] {cnt : α → Fin K → ℕ} {tot : α → Fin K → ℝ}
    (hcnt : ∀ k, Measurable[m] (fun a ↦ cnt a k)) (htot : ∀ k, Measurable[m] (fun a ↦ tot a k)) :
    Measurable[m] (fun a ↦ canonGreedyIdx (cnt a) (tot a)) := by
  let μ : Fin K → α → WithBot ℝ := fun k a ↦
    if cnt a k = 0 then ⊥ else (((tot a k / (cnt a k : ℝ)) : ℝ) : WithBot ℝ)
  have hle_m : ∀ i j : Fin K, MeasurableSet[m] {a | μ i a ≤ μ j a} := fun i j ↦ by
    rw [show {a | μ i a ≤ μ j a} = {a | cnt a i = 0} ∪ ({a | cnt a i ≠ 0} ∩ {a | cnt a j ≠ 0} ∩
        {a | tot a i / (cnt a i : ℝ) ≤ tot a j / (cnt a j : ℝ)}) by
      ext a; simp only [μ, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
      split_ifs with hi hj hj <;> simp [hi, hj, WithBot.coe_ne_bot]]
    have hi0 := hcnt i (measurableSet_singleton 0)
    have hj0 := hcnt j (measurableSet_singleton 0)
    have hdiv : ∀ k, Measurable[m] (fun a ↦ tot a k / (cnt a k : ℝ)) := fun k ↦
      (htot k).div (measurable_from_top.comp (hcnt k))
    exact hi0.union ((hi0.compl.inter hj0.compl).inter (measurableSet_le (hdiv i) (hdiv j)))
  let maxSet : Fin K → Set α := fun k ↦ ⋂ i : Fin K, {a | μ i a ≤ μ k a}
  have hmax_m : ∀ k, MeasurableSet[m] (maxSet k) := fun k ↦ MeasurableSet.iInter fun i ↦ hle_m i k
  intro U _
  rw [show (fun a ↦ canonGreedyIdx (cnt a) (tot a)) ⁻¹' U =
      ⋃ j ∈ U, {a | canonGreedyIdx (cnt a) (tot a) = j} by ext a; simp]
  refine MeasurableSet.biUnion (Set.toFinite U).countable fun j _ ↦ ?_
  rw [show {a | canonGreedyIdx (cnt a) (tot a) = j} =
      maxSet j ∩ ⋂ i : Fin K, if i < j then (maxSet i)ᶜ else Set.univ by
    ext a
    let M : WithBot ℝ := (Finset.univ : Finset (Fin K)).sup' Finset.univ_nonempty (μ · a)
    let S : Finset (Fin K) := (Finset.univ : Finset (Fin K)).filter fun k ↦ μ k a = M
    have hSne : S.Nonempty := by
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (μ · a)
      exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀.symm⟩⟩
    have hmS : ∀ k : Fin K, k ∈ S ↔ a ∈ maxSet k := fun k ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, maxSet, Set.mem_iInter,
        Set.mem_ofPred_eq]
      exact ⟨fun hk i ↦ hk ▸ Finset.le_sup' (μ · a) (Finset.mem_univ i), fun hk ↦ le_antisymm
        (Finset.le_sup' (μ · a) (Finset.mem_univ k)) (Finset.sup'_le _ _ fun i _ ↦ hk i)⟩
    change S.min' hSne = j ↔ a ∈ maxSet j ∧ a ∈ ⋂ i : Fin K, if i < j then (maxSet i)ᶜ else univ
    simp only [Set.mem_iInter]
    refine ⟨fun hmin ↦ ⟨(hmS j).mp (hmin ▸ Finset.min'_mem S hSne), fun i ↦ ?_⟩, fun ⟨hjm, hlt⟩ ↦
      le_antisymm (Finset.min'_le S j ((hmS j).mpr hjm)) (Finset.le_min' S hSne j fun i hiS ↦ ?_)⟩
    · split_ifs with hij
      · exact fun hi ↦ hij.not_ge (hmin ▸ Finset.min'_le S i ((hmS i).mpr hi))
      · trivial
    · by_contra hij; push Not at hij
      have hi := hlt i; simp only [hij, ↓reduceIte] at hi; exact hi ((hmS i).mp hiS)]
  refine (hmax_m j).inter (MeasurableSet.iInter fun i ↦ ?_)
  split_ifs; exacts [(hmax_m i).compl, .univ]

private lemma measurable_canonState_and_sel {K : ℕ} [NeZero K] {𝒳 : Type*} [MeasurableSpace 𝒳]
    {gPred : Fin K → 𝒳 → ℝ} (hg : ∀ k, Measurable (gPred k)) :
    (∀ s, Measurable[canonFiltration K 𝒳 s] (canonState gPred s)) ∧
      ∀ s, Measurable[canonFiltration K 𝒳 (s + 1)] (canonSel gPred s) := by
  have hst : ∀ s, Measurable[canonFiltration K 𝒳 s] (canonState gPred s) := fun s ↦ by
    induction s with
    | zero => exact measurable_const
    | succ s ih =>
      have ih' := ih.mono ((canonFiltration K 𝒳).mono (Nat.le_succ s)) le_rfl
      have hωs := measurable_eval_canonFiltration (K := K) (𝒳 := 𝒳) (Nat.lt_succ_self s)
      have hcnt := fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp ih')
      have htot := fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp ih')
      have hch : Measurable[canonFiltration K 𝒳 (s + 1)]
          (fun ω : CanonSpace K 𝒳 ↦ if (ω s).1.1 then (ω s).1.2
            else canonGreedyIdx (canonState gPred s ω).1 (canonState gPred s ω).2) :=
        Measurable.ite ((measurable_fst.comp (measurable_fst.comp hωs))
          (measurableSet_singleton true)) (measurable_snd.comp (measurable_fst.comp hωs))
          (measurable_canonGreedyIdx_comp hcnt htot)
      let _ : MeasurableSpace (CanonSpace K 𝒳) := canonFiltration K 𝒳 (s + 1)
      refine Measurable.prodMk (measurable_pi_iff.mpr fun k ↦ (hcnt k).add
          (Measurable.ite (hch (measurableSet_singleton k)) measurable_const measurable_const))
        (measurable_pi_iff.mpr fun k ↦ ?_)
      have hpair := (measurable_pi_apply k).comp (measurable_snd.comp hωs)
      exact (htot k).add (Measurable.ite (hch (measurableSet_singleton k))
        (((hg k).comp (measurable_fst.comp hpair)).sub ((hg k).comp (measurable_snd.comp hpair)))
        measurable_const)
  refine ⟨hst, fun s ↦ ?_⟩
  have ih' := (hst s).mono ((canonFiltration K 𝒳).mono (Nat.le_succ s)) le_rfl
  have hωs := measurable_eval_canonFiltration (K := K) (𝒳 := 𝒳) (Nat.lt_succ_self s)
  exact Measurable.ite
    ((measurable_fst.comp (measurable_fst.comp hωs)) (measurableSet_singleton true))
    (measurable_snd.comp (measurable_fst.comp hωs))
    (measurable_canonGreedyIdx_comp (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp ih'))
      (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp ih')))

private lemma map_prodAssoc_symm_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ₀ : Measure α) (μ₁ : Measure β) (μ₂ : Measure γ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    (μ₀.prod (μ₁.prod μ₂)).map (fun p : α × (β × γ) ↦ ((p.1, p.2.1), p.2.2)) =
      (μ₀.prod μ₁).prod μ₂ := by
  let φ : α × (β × γ) → (α × β) × γ := fun p ↦ ((p.1, p.2.1), p.2.2)
  have hm : Measurable φ := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)
  refine (Measure.prod_eq fun R T hR hT ↦ ?_).symm
  rw [Measure.map_apply hm (hR.prod hT), Measure.prod_apply (hm (hR.prod hT)),
    lintegral_congr fun x ↦ show (μ₁.prod μ₂) (Prod.mk x ⁻¹' (φ ⁻¹' (R ×ˢ T))) =
      μ₁ (Prod.mk x ⁻¹' R) * μ₂ T by
      rw [show Prod.mk x ⁻¹' (φ ⁻¹' (R ×ˢ T)) = (Prod.mk x ⁻¹' R) ×ˢ T by ext yz; simp [φ],
        Measure.prod_prod],
    lintegral_mul_const (μ₂ T) (measurable_measure_prodMk_left hR), Measure.prod_apply hR]

lemma canonMeas_map_past_step {K : ℕ} [NeZero K] {𝒳 : Type*} [MeasurableSpace 𝒳]
    {C : ℝ} (hC : 0 ≤ C) {P₁ P₂ : Fin K → Measure 𝒳}
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (s : ℕ) :
    (canonMeas C hC P₁ P₂).map (fun ω ↦ ((Set.Iio s).domRestrict ω, ω s)) =
      ((canonMeas C hC P₁ P₂).map (Set.Iio s).domRestrict).prod (stepMeas C hC P₁ P₂ s) := by
  have _ := isProbabilityMeasure_stepMeas hC hP₁ hP₂
  have _ := isProbabilityMeasure_canonMeas hC hP₁ hP₂
  have hind : IndepFun (Set.Iio s).domRestrict (fun ω : CanonSpace K 𝒳 ↦ ω s)
      (canonMeas C hC P₁ P₂) :=
    (TauCeti.Probability.indepFun_domRestrict_infinitePi (stepMeas C hC P₁ P₂)
      (Set.disjoint_singleton_right.mpr Set.self_notMem_Iio)).comp measurable_id
      (measurable_pi_apply (⟨s, rfl⟩ : ({s} : Set ℕ)))
  rw [hind.map_prod_eq_prod_map_map (Set.measurable_restrict (Set.Iio s)).aemeasurable
    (measurable_pi_apply s).aemeasurable, canonMeas,
    Measure.infinitePi_map_eval (μ := stepMeas C hC P₁ P₂) s]

lemma ae_canonPair_mem {K : ℕ} [NeZero K] {𝒳 : Type*} [MeasurableSpace 𝒳]
    {C : ℝ} (hC : 0 ≤ C) {P₁ P₂ : Fin K → Measure 𝒳}
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    (k : Fin K) {S : Set (𝒳 × 𝒳)} (hS : MeasurableSet S)
    (hfull : ((P₁ k).prod (P₂ k)) Sᶜ = 0) :
    ∀ᵐ ω ∂canonMeas C hC P₁ P₂, ∀ s : ℕ, (canonX₁ s k ω, canonX₂ s k ω) ∈ S := by
  have _ := isProbabilityMeasure_stepMeas hC hP₁ hP₂
  have _ := isProbabilityMeasure_obsMeas hP₁ hP₂; have _ := hP₁; have _ := hP₂
  refine ae_all_iff.mpr fun s ↦ ?_
  have _ := isProbabilityMeasure_ctrlMeas (K := K) hC s
  have hpair : Measurable (fun ω : CanonSpace K 𝒳 ↦ (ω s).2 k) :=
    (measurable_pi_apply k).comp (measurable_snd.comp (measurable_pi_apply s))
  have hm : Measurable (fun ω : CanonSpace K 𝒳 ↦ (canonX₁ s k ω, canonX₂ s k ω)) :=
    (measurable_fst.comp hpair).prodMk (measurable_snd.comp hpair)
  have hmap : (canonMeas C hC P₁ P₂).map (fun ω ↦ (canonX₁ s k ω, canonX₂ s k ω)) =
      (P₁ k).prod (P₂ k) := by
    calc (canonMeas C hC P₁ P₂).map (fun ω ↦ (canonX₁ s k ω, canonX₂ s k ω))
        = (((canonMeas C hC P₁ P₂).map (fun ω ↦ ω s)).map Prod.snd).map (fun o ↦ o k) := by
          rw [Measure.map_map (measurable_pi_apply k) measurable_snd,
            Measure.map_map ((measurable_pi_apply k).comp measurable_snd) (measurable_pi_apply s)]
          rfl
      _ = (obsMeas P₁ P₂).map (fun o ↦ o k) := by
          rw [canonMeas, Measure.infinitePi_map_eval, stepMeas]; simp
      _ = (P₁ k).prod (P₂ k) :=
          (MeasureTheory.measurePreserving_eval (fun j ↦ (P₁ j).prod (P₂ j)) k).map_eq
  rw [ae_iff, show {ω : CanonSpace K 𝒳 | ¬ (canonX₁ s k ω, canonX₂ s k ω) ∈ S} =
      (fun ω ↦ (canonX₁ s k ω, canonX₂ s k ω)) ⁻¹' Sᶜ by rfl,
    ← Measure.map_apply hm hS.compl, hmap]
  exact hfull

lemma isConditionalPairedSource_canon {K : ℕ} [NeZero K] {𝒳 : Type*} [MeasurableSpace 𝒳]
    {C : ℝ} (hC : 0 ≤ C) {P₁ P₂ : Fin K → Measure 𝒳}
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    {gPred : Fin K → 𝒳 → ℝ} (hg : ∀ k, Measurable (gPred k)) :
    IsConditionalPairedSource (canonMeas C hC P₁ P₂) (canonFiltration K 𝒳)
      P₁ P₂ (canonSel gPred) canonX₁ canonX₂ := by
  have _ := isProbabilityMeasure_canonMeas hC hP₁ hP₂
  obtain ⟨hst_m, hsel_m⟩ := measurable_canonState_and_sel hg
  refine ⟨hsel_m, fun s k ↦ measurable_fst.comp ((measurable_pi_apply k).comp (measurable_snd.comp
      (measurable_eval_canonFiltration (Nat.lt_succ_self s)))),
    fun s k ↦ measurable_snd.comp ((measurable_pi_apply k).comp (measurable_snd.comp
      (measurable_eval_canonFiltration (Nat.lt_succ_self s)))), fun s k A S hA hS ↦ ?_⟩
  have _ := isProbabilityMeasure_ctrlMeas (K := K) hC s
  have _ := isProbabilityMeasure_obsMeas hP₁ hP₂; have _ := hP₁; have _ := hP₂
  let P := canonMeas C hC P₁ P₂
  let U : CanonSpace K 𝒳 → (∀ i : Set.Iio s, CanonStep K 𝒳) × (Bool × Fin K) :=
    fun ω ↦ ((Set.Iio s).domRestrict ω, (ω s).1)
  let V : CanonSpace K 𝒳 → 𝒳 × 𝒳 := fun ω ↦ (canonX₁ s k ω, canonX₂ s k ω)
  have hFil_le : canonFiltration K 𝒳 s ≤ MeasurableSpace.comap U inferInstance := by
    change TauCeti.Probability.blockSigma _ (Set.Iio s) ≤ _
    rw [TauCeti.Probability.blockSigma_eq_comap_restrict]
    rintro E ⟨E₀, hE₀, rfl⟩
    exact ⟨E₀ ×ˢ Set.univ, hE₀.prod MeasurableSet.univ, by ext ω; simp [U]; rfl⟩
  have hB_comap : MeasurableSet[MeasurableSpace.comap U inferInstance]
      (A ∩ {ω | canonSel gPred s ω = k}) := by
    refine (hFil_le A hA).inter ?_
    have hc1 : Measurable[MeasurableSpace.comap U inferInstance] (fun ω ↦ (ω s).1) :=
      measurable_snd.comp (Measurable.of_comap_le le_rfl)
    have hstU := (hst_m s).mono hFil_le le_rfl
    exact (Measurable.ite ((measurable_fst.comp hc1) (measurableSet_singleton true))
      (measurable_snd.comp hc1) (measurable_canonGreedyIdx_comp
        (fun j ↦ (measurable_pi_apply j).comp (measurable_fst.comp hstU))
        (fun j ↦ (measurable_pi_apply j).comp (measurable_snd.comp hstU))))
      (measurableSet_singleton k)
  rcases hB_comap with ⟨W, hW, hUW⟩
  have _ : IsProbabilityMeasure (P.map (Set.Iio s).domRestrict) :=
    ⟨by rw [Measure.map_apply (Set.measurable_restrict (Set.Iio s)) MeasurableSet.univ]; simp⟩
  let Φ : CanonSpace K 𝒳 → (∀ i : Set.Iio s, CanonStep K 𝒳) × CanonStep K 𝒳 :=
    fun ω ↦ ((Set.Iio s).domRestrict ω, ω s)
  have hΦ_m : Measurable Φ := (Set.measurable_restrict (Set.Iio s)).prodMk (measurable_pi_apply s)
  let ψ : (∀ i : Set.Iio s, CanonStep K 𝒳) × CanonStep K 𝒳 →
      ((∀ i : Set.Iio s, CanonStep K 𝒳) × (Bool × Fin K)) × (Fin K → 𝒳 × 𝒳) :=
    fun p ↦ ((p.1, p.2.1), p.2.2)
  have hψ_m : Measurable ψ :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have heval : ∀ T : Set (𝒳 × 𝒳), MeasurableSet T → P (U ⁻¹' W ∩ V ⁻¹' T) =
      ((P.map (Set.Iio s).domRestrict).prod (ctrlMeas C hC K s)) W *
        ((P₁ k).prod (P₂ k)) T := fun T hT ↦ by
    have hT' : MeasurableSet ((fun o : Fin K → 𝒳 × 𝒳 ↦ o k) ⁻¹' T) :=
      hT.preimage (measurable_pi_apply k)
    have hobs : obsMeas P₁ P₂ ((fun o : Fin K → 𝒳 × 𝒳 ↦ o k) ⁻¹' T) = ((P₁ k).prod (P₂ k)) T := by
      dsimp only [obsMeas]; rw [← Measure.map_apply (measurable_pi_apply k) hT]
      exact congrArg (· T)
        (MeasureTheory.measurePreserving_eval (fun j ↦ (P₁ j).prod (P₂ j)) k).map_eq
    rw [show U ⁻¹' W ∩ V ⁻¹' T =
          Φ ⁻¹' (ψ ⁻¹' (W ×ˢ ((fun o : Fin K → 𝒳 × 𝒳 ↦ o k) ⁻¹' T))) from rfl,
      ← Measure.map_apply hΦ_m (hψ_m (hW.prod hT')),
      show P.map Φ = (P.map (Set.Iio s).domRestrict).prod (stepMeas C hC P₁ P₂ s) from
        canonMeas_map_past_step hC hP₁ hP₂ s,
      stepMeas, ← Measure.map_apply hψ_m (hW.prod hT'),
      map_prodAssoc_symm_prod (P.map (Set.Iio s).domRestrict) (ctrlMeas C hC K s) (obsMeas P₁ P₂),
      Measure.prod_prod, hobs]
  have h1 := heval S hS; have h2 := heval Set.univ MeasurableSet.univ
  simp only [Set.preimage_univ, Set.inter_univ, measure_univ, mul_one] at h2
  change P (A ∩ {ω | canonSel gPred s ω = k} ∩ V ⁻¹' S) =
    P (A ∩ {ω | canonSel gPred s ω = k}) * ((P₁ k).prod (P₂ k)) S
  rw [← hUW, h1, ← h2]

lemma isPredStrategy_canonPred {K : ℕ} {𝒳 Ω : Type*} [MeasurableSpace 𝒳]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) {𝒢 : Set (𝒳 → ℝ)}
    (h𝒢 : IsBoundedTestClass 𝒢) {gPred : Fin K → 𝒳 → ℝ} (hg : ∀ k, gPred k ∈ 𝒢) :
    IsPredStrategy ℱ 𝒢 (canonPred gPred) := fun s k ↦
  ⟨fun _ ↦ hg k, by
    let _ : MeasurableSpace Ω := ℱ s; exact (h𝒢.measurable_of_mem (hg k)).comp measurable_snd⟩

lemma isVanishingGreedyPolicy_canon {K : ℕ} [NeZero K] {𝒳 : Type*} [MeasurableSpace 𝒳]
    {C : ℝ} (hC : 0 ≤ C) {P₁ P₂ : Fin K → Measure 𝒳}
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k))
    {𝒢 : Set (𝒳 → ℝ)} (h𝒢 : IsBoundedTestClass 𝒢) {gPred : Fin K → 𝒳 → ℝ}
    (hg : ∀ k, gPred k ∈ 𝒢) :
    IsVanishingGreedyPolicy (canonMeas C hC P₁ P₂) (canonFiltration K 𝒳)
      (canonSel gPred) (canonPred gPred) canonX₁ canonX₂ C := by
  let P := canonMeas C hC P₁ P₂; let ℱ := canonFiltration K 𝒳
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_canonMeas hC hP₁ hP₂
  have _ := isProbabilityMeasure_stepMeas hC hP₁ hP₂
  have hSrc := isConditionalPairedSource_canon hC hP₁ hP₂ fun k ↦ h𝒢.measurable_of_mem (hg k)
  have hpred := isPredStrategy_canonPred ℱ h𝒢 hg
  intro s k
  have _ := isProbabilityMeasure_ctrlMeas (K := K) hC s
  have _ := isProbabilityMeasure_obsMeas hP₁ hP₂
  have hmC_le : TauCeti.Probability.blockSigma (fun i (ω : CanonSpace K 𝒳) ↦ ω i) {s} ≤
      MeasurableSpace.pi :=
    TauCeti.Probability.blockSigma_le {s} fun i _ ↦ measurable_pi_apply i
  have hωs_mC : Measurable[TauCeti.Probability.blockSigma
      (fun i (ω : CanonSpace K 𝒳) ↦ ω i) {s}] (fun ω : CanonSpace K 𝒳 ↦ ω s) :=
    TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun i (ω : CanonSpace K 𝒳) ↦ ω i) (Set.mem_singleton s)
  have hmC_m : Measurable (fun ω : CanonSpace K 𝒳 ↦ (ω s).1) :=
    measurable_fst.comp (measurable_pi_apply s)
  have hind : ProbabilityTheory.Indep
      (TauCeti.Probability.blockSigma (fun i (ω : CanonSpace K 𝒳) ↦ ω i) {s}) (ℱ s) P :=
    TauCeti.Probability.indep_blockSigma_of_disjoint
      (TauCeti.Probability.iIndepFun_eval_infinitePi (stepMeas C hC P₁ P₂))
      (fun i ↦ measurable_pi_apply i)
      (Set.disjoint_singleton_left.mpr Set.self_notMem_Iio)
  have hmap_ctrl : P.map (fun ω ↦ (ω s).1) = ctrlMeas C hC K s := by
    calc P.map (fun ω ↦ (ω s).1) = (P.map (fun ω ↦ ω s)).map Prod.fst := by
          rw [Measure.map_map measurable_fst (measurable_pi_apply s)]; rfl
      _ = ctrlMeas C hC K s := by
          dsimp only [P]
          rw [canonMeas, Measure.infinitePi_map_eval, stepMeas]; simp
  let S₁ : Set (Bool × Fin K) := ({true} : Set Bool) ×ˢ ({k} : Set (Fin K))
  let S₂ : Set (Bool × Fin K) := ({false} : Set Bool) ×ˢ (Set.univ : Set (Fin K))
  have hS₁ : MeasurableSet S₁ := (measurableSet_singleton true).prod (measurableSet_singleton k)
  have hS₂ : MeasurableSet S₂ := (measurableSet_singleton false).prod MeasurableSet.univ
  let f₁ : CanonSpace K 𝒳 → ℝ := fun ω ↦ S₁.indicator 1 (ω s).1
  let f₂ : CanonSpace K 𝒳 → ℝ := fun ω ↦ S₂.indicator 1 (ω s).1
  let h₂ : CanonSpace K 𝒳 → ℝ := fun ω ↦
    if exploitSource (canonSel gPred) (canonPred gPred) canonX₁ canonX₂ s ω = k then 1 else 0
  have hf₁_sm : StronglyMeasurable[TauCeti.Probability.blockSigma
      (fun i (ω : CanonSpace K 𝒳) ↦ ω i) {s}] f₁ :=
    (stronglyMeasurable_const.indicator hS₁).comp_measurable (measurable_fst.comp hωs_mC)
  have hf₂_sm : StronglyMeasurable[TauCeti.Probability.blockSigma
      (fun i (ω : CanonSpace K 𝒳) ↦ ω i) {s}] f₂ :=
    (stronglyMeasurable_const.indicator hS₂).comp_measurable (measurable_fst.comp hωs_mC)
  have hh₂_sm : StronglyMeasurable[ℱ s] h₂ := by
    rw [show h₂ = {ω | exploitSource (canonSel gPred) (canonPred gPred) canonX₁ canonX₂ s ω =
        k}.indicator 1 by ext ω; simp [h₂, Set.indicator_apply]]
    exact stronglyMeasurable_const.indicator
      ((measurable_exploitSource hSrc hpred s) (measurableSet_singleton k))
  have hf₁_int : Integrable f₁ P := (integrable_const (1 : ℝ)).indicator (hS₁.preimage hmC_m)
  have hf₂_int : Integrable f₂ P := (integrable_const (1 : ℝ)).indicator (hS₂.preimage hmC_m)
  have hf₂h₂_int : Integrable (f₂ * h₂) P :=
    Integrable.of_bound (((hf₂_sm.mono hmC_le).mul (hh₂_sm.mono (ℱ.le s))).aestronglyMeasurable) 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, Pi.mul_apply]; dsimp only [f₂, h₂]
        by_cases h1 : (ω s).1 ∈ S₂
        · by_cases h2 :
              exploitSource (canonSel gPred) (canonPred gPred) canonX₁ canonX₂ s ω = k <;>
            simp [h1, h2]
        · by_cases h2 :
              exploitSource (canonSel gPred) (canonPred gPred) canonX₁ canonX₂ s ω = k <;>
            simp [h1, h2])
  have hint₁ : ∫ ω, f₁ ω ∂P = exploreRate C s / (K : ℝ) := by
    rw [show f₁ = ((fun ω ↦ (ω s).1) ⁻¹' S₁).indicator 1 from rfl,
      integral_indicator_one (hS₁.preimage hmC_m), Measure.real, ← Measure.map_apply hmC_m hS₁,
      hmap_ctrl, ctrlMeas, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
      exploreCoin_real_true, unifFin_real_singleton, mul_one_div]
  have hint₂ : ∫ ω, f₂ ω ∂P = 1 - exploreRate C s := by
    rw [show f₂ = ((fun ω ↦ (ω s).1) ⁻¹' S₂).indicator 1 from rfl,
      integral_indicator_one (hS₂.preimage hmC_m), Measure.real, ← Measure.map_apply hmC_m hS₂,
      hmap_ctrl, ctrlMeas, Measure.prod_prod, measure_univ, mul_one, ← Measure.real,
      exploreCoin_real_false]
  rw [show {ω | canonSel gPred s ω = k}.indicator (fun _ ↦ (1 : ℝ)) = f₁ + f₂ * h₂ by
    ext ω; dsimp only [f₁, f₂, h₂, S₁, S₂, Pi.add_apply, Pi.mul_apply]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_univ, and_true, canonSel_eq_ite]
    by_cases hb : (ω s).1.1 = true <;> by_cases hc : (ω s).1.2 = k <;>
      by_cases he : exploitSource (canonSel gPred) (canonPred gPred) canonX₁ canonX₂ s ω = k <;>
      simp [hb, hc, he]]
  filter_upwards [condExp_add hf₁_int hf₂h₂_int (ℱ s),
    condExp_mul_of_stronglyMeasurable_right hh₂_sm hf₂h₂_int hf₂_int,
    MeasureTheory.condExp_indep_eq hmC_le (ℱ.le s) hf₁_sm hind,
    MeasureTheory.condExp_indep_eq hmC_le (ℱ.le s) hf₂_sm hind] with ω hadd hmul h1 h2
  simp only [Pi.add_apply, Pi.mul_apply] at hadd hmul ⊢
  rw [hadd, hmul, h1, h2, hint₁, hint₂]; dsimp only [h₂]; ring

lemma isConditionalPairedSource_const {K : ℕ} [NeZero K] {𝒳 : Type*} [MeasurableSpace 𝒳]
    {C : ℝ} (hC : 0 ≤ C) {P₁ P₂ : Fin K → Measure 𝒳}
    (hP₁ : ∀ k, IsProbabilityMeasure (P₁ k)) (hP₂ : ∀ k, IsProbabilityMeasure (P₂ k)) (k₀ : Fin K) :
    IsConditionalPairedSource (canonMeas C hC P₁ P₂) (canonFiltration K 𝒳)
      P₁ P₂ (fun _ _ ↦ k₀) canonX₁ canonX₂ := by
  have _ := isProbabilityMeasure_canonMeas hC hP₁ hP₂
  have _ := isProbabilityMeasure_stepMeas hC hP₁ hP₂
  have _ := isProbabilityMeasure_ctrlMeas (K := K) hC
  have _ := isProbabilityMeasure_obsMeas hP₁ hP₂
  refine ⟨fun _ ↦ measurable_const,
    fun s k ↦ measurable_fst.comp ((measurable_pi_apply k).comp (measurable_snd.comp
      (measurable_eval_canonFiltration (Nat.lt_succ_self s)))),
    fun s k ↦ measurable_snd.comp ((measurable_pi_apply k).comp (measurable_snd.comp
      (measurable_eval_canonFiltration (Nat.lt_succ_self s)))), fun s k A S hA hS ↦ ?_⟩
  by_cases hk : k₀ = k
  · subst hk; simp only [Set.ofPred_true, Set.inter_univ]
    have hA' : MeasurableSet[MeasurableSpace.comap (Set.Iio s).domRestrict inferInstance] A := by
      change MeasurableSet[TauCeti.Probability.blockSigma _ (Set.Iio s)] A at hA
      rwa [TauCeti.Probability.blockSigma_eq_comap_restrict] at hA
    rcases hA' with ⟨W, hW, rfl⟩
    let Φ : CanonSpace K 𝒳 → (∀ i : Set.Iio s, CanonStep K 𝒳) × CanonStep K 𝒳 :=
      fun ω ↦ ((Set.Iio s).domRestrict ω, ω s)
    let T : Set (CanonStep K 𝒳) := Set.univ ×ˢ ((fun o : Fin K → 𝒳 × 𝒳 ↦ o k₀) ⁻¹' S)
    have hT : MeasurableSet T := MeasurableSet.univ.prod (hS.preimage (measurable_pi_apply k₀))
    have hstepT : stepMeas C hC P₁ P₂ s T = ((P₁ k₀).prod (P₂ k₀)) S := by
      dsimp only [stepMeas, T, obsMeas]
      rw [Measure.prod_prod, measure_univ, one_mul, ← Measure.map_apply (measurable_pi_apply k₀) hS]
      exact congrArg (· S)
        (MeasureTheory.measurePreserving_eval (fun j ↦ (P₁ j).prod (P₂ j)) k₀).map_eq
    rw [show (Set.Iio s).domRestrict ⁻¹' W ∩ {ω | (canonX₁ s k₀ ω, canonX₂ s k₀ ω) ∈ S} =
          Φ ⁻¹' (W ×ˢ T) by ext ω; simp [Φ, T, canonX₁, canonX₂],
      ← Measure.map_apply ((Set.measurable_restrict (Set.Iio s)).prodMk (measurable_pi_apply s))
        (hW.prod hT),
      show (canonMeas C hC P₁ P₂).map Φ =
        ((canonMeas C hC P₁ P₂).map (Set.Iio s).domRestrict).prod (stepMeas C hC P₁ P₂ s) from
        canonMeas_map_past_step hC hP₁ hP₂ s,
      Measure.prod_prod, ← Measure.map_apply (Set.measurable_restrict (Set.Iio s)) hW, hstepT]
  · simp [hk]

end CanonicalSpace

/-! ### Standard Two-Source Instance and Joint Non-Vacuity Witness -/

section JointNonVacuity

/-- Balanced symmetric witness `Bool → ℝ` mapping `true ↦ 1 / 2` and `false ↦ -1 / 2`. -/
noncomputable def boolTestG : Bool → ℝ := fun b ↦ if b then 1 / 2 else -1 / 2

lemma boolTestG_apply (b : Bool) : boolTestG b = if b then (1 / 2 : ℝ) else -1 / 2 := rfl

/-- Symmetric bounded two-element test-function class `{boolTestG, -boolTestG}` on `Bool`. -/
noncomputable def boolTestClass : Set (Bool → ℝ) := {boolTestG, -boolTestG}

lemma boolTestClass_def : boolTestClass = {boolTestG, -boolTestG} := rfl

lemma isBoundedTestClass_boolTestClass : IsBoundedTestClass boolTestClass := by
  refine ⟨⟨boolTestG, Set.mem_insert _ _⟩, ?_⟩
  rintro f (rfl | rfl) <;>
    exact ⟨Measurable.of_discrete, fun b ↦ by cases b <;> simp [boolTestG] <;> norm_num⟩

lemma isSymmetricTestClass_boolTestClass : IsSymmetricTestClass boolTestClass := by
  rintro f (rfl | rfl); exacts [Or.inr rfl, by rw [neg_neg]; exact Set.mem_insert _ _]

/-- First-population laws of the standard two-source instance (`true` on source `0`,
`false` on `1`). -/
noncomputable def stdTwoSourceP₁ : Fin 2 → Measure Bool
  | 0 => Measure.dirac true
  | 1 => Measure.dirac false

lemma stdTwoSourceP₁_apply (k : Fin 2) :
    stdTwoSourceP₁ k = if k = 0 then Measure.dirac true else Measure.dirac false := by
  fin_cases k <;> rfl

/-- Second-population laws of the standard two-source instance (`false` on both sources). -/
noncomputable def stdTwoSourceP₂ : Fin 2 → Measure Bool
  | 0 => Measure.dirac false
  | 1 => Measure.dirac false

lemma stdTwoSourceP₂_apply (k : Fin 2) : stdTwoSourceP₂ k = Measure.dirac false := by
  fin_cases k <;> rfl

lemma isProbabilityMeasure_stdTwoSource :
    (∀ k, IsProbabilityMeasure (stdTwoSourceP₁ k)) ∧
      ∀ k, IsProbabilityMeasure (stdTwoSourceP₂ k) :=
  ⟨fun k ↦ by fin_cases k <;> dsimp [stdTwoSourceP₁] <;> infer_instance,
   fun k ↦ by fin_cases k <;> dsimp [stdTwoSourceP₂] <;> infer_instance⟩

lemma stdTwoSource_metrics :
    discrepancy stdTwoSourceP₁ stdTwoSourceP₂ boolTestClass 0 = 1 ∧
      discrepancy stdTwoSourceP₁ stdTwoSourceP₂ boolTestClass 1 = 0 ∧
      IsWitnessFunc stdTwoSourceP₁ stdTwoSourceP₂ boolTestClass 0 boolTestG ∧
      IsOptimalSource stdTwoSourceP₁ stdTwoSourceP₂ boolTestClass 0 ∧
      suboptGap stdTwoSourceP₁ stdTwoSourceP₂ boolTestClass 0 = 1 := by
  have hm0g : pairMean stdTwoSourceP₁ stdTwoSourceP₂ 0 boolTestG = 1 := by
    simp [pairMean_def, stdTwoSourceP₁, stdTwoSourceP₂, boolTestG]; norm_num
  have hD0 : discrepancy stdTwoSourceP₁ stdTwoSourceP₂ boolTestClass 0 = 1 := by
    rw [discrepancy_def, boolTestClass, Set.image_pair, hm0g, pairMean_neg, hm0g, csSup_pair,
      max_eq_left]; norm_num
  have hD1 : discrepancy stdTwoSourceP₁ stdTwoSourceP₂ boolTestClass 1 = 0 :=
    discrepancy_eq_zero_of_eq isBoundedTestClass_boolTestClass rfl
  have hgap : suboptGap stdTwoSourceP₁ stdTwoSourceP₂ boolTestClass 0 = 1 := by
    rw [suboptGap_def, hD0, show {k : Fin 2 | k ≠ 0} = {1} by ext k; fin_cases k <;> simp,
      Set.image_singleton, csSup_singleton, hD1, sub_zero]
  exact ⟨hD0, hD1, ⟨Set.mem_insert _ _, hm0g.trans hD0.symm⟩,
    fun k ↦ by fin_cases k <;> simp [hD0, hD1], hgap⟩

/-- Shared setup lemma for canonical two-source Boolean instances with constant exploration `C` and
fixed oracle predictor `gPred ≡ boolTestG`. -/
lemma stdTwoSource_canon_setup {C : ℝ} (hC_nn : 0 ≤ C) :
    let P := canonMeas C hC_nn stdTwoSourceP₁ stdTwoSourceP₂
    let ℱ := canonFiltration 2 Bool
    let δ := canonSel (fun _ : Fin 2 ↦ boolTestG)
    let pred : ℕ → Fin 2 → CanonSpace 2 Bool → Bool → ℝ := canonPred (fun _ ↦ boolTestG)
    IsProbabilityMeasure P ∧ (∀ k, IsProbabilityMeasure (stdTwoSourceP₁ k)) ∧
      (∀ k, IsProbabilityMeasure (stdTwoSourceP₂ k)) ∧
      IsConditionalPairedSource P ℱ stdTwoSourceP₁ stdTwoSourceP₂ δ canonX₁ canonX₂ ∧
      IsPredStrategy ℱ boolTestClass pred ∧
      IsVanishingGreedyPolicy P ℱ δ pred canonX₁ canonX₂ C := by
  obtain ⟨hP₁, hP₂⟩ := isProbabilityMeasure_stdTwoSource
  let gPred : Fin 2 → Bool → ℝ := fun _ ↦ boolTestG
  exact ⟨isProbabilityMeasure_canonMeas hC_nn hP₁ hP₂, hP₁, hP₂,
    isConditionalPairedSource_canon (gPred := gPred) hC_nn hP₁ hP₂ fun _ ↦ Measurable.of_discrete,
    isPredStrategy_canonPred (gPred := gPred) (canonFiltration 2 Bool)
      isBoundedTestClass_boolTestClass fun _ ↦ Set.mem_insert _ _,
    isVanishingGreedyPolicy_canon (gPred := gPred) hC_nn hP₁ hP₂
      isBoundedTestClass_boolTestClass fun _ ↦ Set.mem_insert _ _⟩

lemma ae_tendsto_subopt_sourceCount_div_zero {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒳] {K : ℕ} [NeZero K] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {P₁ P₂ : Fin K → Measure 𝒳} {𝒢 : Set (𝒳 → ℝ)}
    {δ : ℕ → Ω → Fin K} {pred : ℕ → Fin K → Ω → 𝒳 → ℝ} {X₁ X₂ : ℕ → Fin K → Ω → 𝒳} {C : ℝ}
    (hC_nn : 0 ≤ C) (hSrc : IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂)
    (hPol : IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C) (hpred : IsPredStrategy ℱ 𝒢 pred)
    {aStar : Fin K} (hmis_sum : Summable fun s : ℕ ↦ P.real {ω | ∃ k : Fin K, k ≠ aStar ∧
      sourceEmpiricalMean δ pred X₁ X₂ aStar s ω ≤ sourceEmpiricalMean δ pred X₁ X₂ k s ω}) :
    (∀ k : Fin K, k ≠ aStar → ∀ᵐ ω ∂P,
      Tendsto (fun t : ℕ ↦ (sourceCount δ k t ω : ℝ) / (t : ℝ)) atTop (𝓝 0)) ∧
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ (sourceCount δ aStar t ω : ℝ) / (t : ℝ)) atTop (𝓝 1) := by
  let Mis : ℕ → Set Ω := fun s ↦ {ω | ∃ k : Fin K, k ≠ aStar ∧
    sourceEmpiricalMean δ pred X₁ X₂ aStar s ω ≤ sourceEmpiricalMean δ pred X₁ X₂ k s ω}
  have hbc : ∀ᵐ ω ∂P, ∀ᶠ s in atTop, ω ∉ Mis s := MeasureTheory.ae_eventually_notMem (by
    rw [show (∑' s : ℕ, P (Mis s)) = ENNReal.ofReal (∑' s : ℕ, P.real (Mis s)) by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hmis_sum]
      exact tsum_congr fun s ↦ (ENNReal.ofReal_toReal (measure_ne_top P (Mis s))).symm]
    exact ENNReal.ofReal_ne_top)
  have hsub : ∀ k : Fin K, k ≠ aStar → ∀ᵐ ω ∂P,
      Tendsto (fun t : ℕ ↦ (sourceCount δ k t ω : ℝ) / (t : ℝ)) atTop (𝓝 0) := fun k hk ↦ by
    filter_upwards [hbc, ae_tendsto_nonExploit_selection_avg_zero hSrc hpred hC_nn hPol k]
      with ω hnot hne
    obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp hnot
    have hexp : ∀ s ≥ S₀, exploitSource δ pred X₁ X₂ s ω = aStar := fun s hs ↦
      exploitSource_eq_of_strict_max fun m hm ↦ not_le.mp fun hle ↦ hS₀ s hs ⟨m, hm, hle⟩
    have hle : ∀ t : ℕ, 1 ≤ t → (sourceCount δ k t ω : ℝ) / (t : ℝ) ≤
        (S₀ : ℝ) * (t : ℝ)⁻¹ + (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t,
          if δ s ω = k ∧ exploitSource δ pred X₁ X₂ s ω ≠ k then (1 : ℝ) else 0 := fun t ht ↦ by
      have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
      rw [div_eq_inv_mul, mul_comm (S₀ : ℝ), ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht_pos.le)
      rw [sourceCount_def, Nat.cast_sum]
      have h1 : ∑ s ∈ Finset.range t, ((if δ s ω = k then 1 else 0 : ℕ) : ℝ) ≤
          (∑ s ∈ Finset.range t, if s < S₀ then (1 : ℝ) else 0) + ∑ s ∈ Finset.range t,
            if δ s ω = k ∧ exploitSource δ pred X₁ X₂ s ω ≠ k then (1 : ℝ) else 0 := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun s _ ↦ ?_
        by_cases hs : s < S₀
        · by_cases hd : δ s ω = k <;> by_cases he : exploitSource δ pred X₁ X₂ s ω = k <;>
            simp [hs, hd, he]
        · have he : exploitSource δ pred X₁ X₂ s ω ≠ k := by
            rw [hexp s (not_lt.mp hs)]; exact hk.symm
          by_cases hd : δ s ω = k <;> simp [hs, hd, he]
      have h2 : ∑ s ∈ Finset.range t, (if s < S₀ then (1 : ℝ) else 0) ≤ (S₀ : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (Finset.card_le_card (t := Finset.range S₀) fun s hs ↦
          Finset.mem_range.mpr (Finset.mem_filter.mp hs).2).trans_eq (Finset.card_range S₀)
      linarith
    have hS0_tend : Tendsto (fun t : ℕ ↦ (S₀ : ℝ) * (t : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (S₀ : ℝ)
    exact squeeze_zero' (eventually_atTop.mpr ⟨1, fun _ _ ↦ by positivity⟩)
      (eventually_atTop.mpr ⟨1, hle⟩) (by simpa only [add_zero] using hS0_tend.add hne)
  refine ⟨hsub, ?_⟩
  filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.univ.erase aStar))).mpr
    fun k hk ↦ hsub k (Finset.mem_erase.mp hk).1] with ω hω
  have hsum0 : Tendsto (fun t : ℕ ↦
      ∑ k ∈ Finset.univ.erase aStar, (sourceCount δ k t ω : ℝ) / (t : ℝ)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.univ.erase aStar) hω
  have h1sub : Tendsto (fun t : ℕ ↦ 1 -
      ∑ k ∈ Finset.univ.erase aStar, (sourceCount δ k t ω : ℝ) / (t : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum0
  refine h1sub.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have htot : (sourceCount δ aStar t ω : ℝ) +
      ∑ k ∈ Finset.univ.erase aStar, (sourceCount δ k t ω : ℝ) = (t : ℝ) := by
    exact_mod_cast (Finset.add_sum_erase Finset.univ (fun k ↦ sourceCount δ k t ω)
      (Finset.mem_univ aStar)).trans (sum_sourceCount_eq δ t ω)
  rw [← Finset.sum_div]; field_simp [ht_pos.ne']; linarith

/-- Joint intended-domain non-vacuity witness: there exists a genuine 2-source sequential
probability space satisfying all standing assumptions and main-theorem hypotheses simultaneously
(alternative hypothesis, bounded symmetric test class, conditional paired sampling, predictable
zero-regret prediction strategy, vanishing greedy selection with proposed exploration constant,
positive optimal discrepancy and sub-optimality gap, square-root regret control, summable regret
tail, and almost-sure power-one drift condition). -/
theorem exists_joint_activeTwoSample_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
      (P₁ P₂ : Fin 2 → Measure Bool) (𝒢 : Set (Bool → ℝ))
      (δ : ℕ → Ω → Fin 2) (pred : ℕ → Fin 2 → Ω → Bool → ℝ)
      (X₁ X₂ : ℕ → Fin 2 → Ω → Bool) (aStar : Fin 2) (gStar : Bool → ℝ) (C : ℝ),
      IsProbabilityMeasure P ∧ (∀ k, IsProbabilityMeasure (P₁ k)) ∧
      (∀ k, IsProbabilityMeasure (P₂ k)) ∧ GlobalAlt P₁ P₂ ∧
      IsBoundedTestClass 𝒢 ∧ IsSymmetricTestClass 𝒢 ∧
      IsConditionalPairedSource P ℱ P₁ P₂ δ X₁ X₂ ∧ IsPredStrategy ℱ 𝒢 pred ∧
      C = proposedExploreConst 2 (suboptGap P₁ P₂ 𝒢 aStar) ∧
      IsVanishingGreedyPolicy P ℱ δ pred X₁ X₂ C ∧
      IsWitnessFunc P₁ P₂ 𝒢 aStar gStar ∧ IsOptimalSource P₁ P₂ 𝒢 aStar ∧
      0 < discrepancy P₁ P₂ 𝒢 aStar ∧ 0 < suboptGap P₁ P₂ 𝒢 aStar ∧
      (∀ t, ∀ᵐ ω ∂P, indivRegret 𝒢 δ pred X₁ X₂ aStar t ω ≤
        1 * Real.sqrt (sourceCount δ aStar t ω)) ∧
      Summable (fun t : ℕ ↦ P.real (regretBoundedEvent 𝒢 δ pred X₁ X₂ aStar (fun _ ↦ 0) t)ᶜ) ∧
      ∀ᵐ ω ∂P, Filter.limsup
        (fun t : ℕ ↦ indivRegret 𝒢 δ pred X₁ X₂ aStar t ω / (t : ℝ) -
          discrepancy P₁ P₂ 𝒢 aStar * ((sourceCount δ aStar t ω : ℝ) / (t : ℝ)))
        atTop < 0 := by
  obtain ⟨hD0, _, hgStar, hOpt, hgap⟩ := stdTwoSource_metrics
  let h𝒢 := isBoundedTestClass_boolTestClass
  let C : ℝ := proposedExploreConst 2 (suboptGap stdTwoSourceP₁ stdTwoSourceP₂ boolTestClass 0)
  have hC_nn : 0 ≤ C := by
    linarith [(proposedExploreConst_ge (K := 2) (by norm_num) (by linarith : 0 < suboptGap _ _ _ 0)
      le_rfl le_rfl).2.1]
  obtain ⟨_, hP₁, hP₂, hSrc, hpred, hPol⟩ := stdTwoSource_canon_setup hC_nn
  let P := canonMeas C hC_nn stdTwoSourceP₁ stdTwoSourceP₂
  let ℱ := canonFiltration 2 Bool
  let δ := canonSel (fun _ : Fin 2 ↦ boolTestG)
  let pred : ℕ → Fin 2 → CanonSpace 2 Bool → Bool → ℝ := canonPred (fun _ ↦ boolTestG)
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_canonMeas hC_nn hP₁ hP₂
  have hreg0 : ∀ᵐ ω ∂P, ∀ t : ℕ, indivRegret boolTestClass δ pred canonX₁ canonX₂ 0 t ω = 0 := by
    filter_upwards [ae_canonPair_mem hC_nn hP₁ hP₂ 0 (measurableSet_singleton (true, false))
      (by simp [stdTwoSourceP₁, stdTwoSourceP₂, Measure.dirac_prod_dirac])] with ω hω t
    refine le_antisymm (csSup_le ⟨_, boolTestG, Set.mem_insert _ _, rfl⟩ ?_)
      (by simpa [roundDiff_def, pred, canonPred] using
        sub_sum_le_indivRegret h𝒢 δ hpred canonX₁ canonX₂ 0 t ω (Set.mem_insert _ _))
    rintro _ ⟨f, rfl | rfl, rfl⟩
    · simp [roundDiff_def, pred, canonPred]
    · refine sub_nonpos.mpr (Finset.sum_le_sum fun s _ ↦ ?_)
      obtain ⟨hx1, hx2⟩ : canonX₁ s 0 ω = true ∧ canonX₂ s 0 ω = false := by simpa using hω s
      split_ifs <;> simp [roundDiff_def, pred, canonPred, hx1, hx2, boolTestG]; norm_num
  have hReg_sqrt : ∀ t : ℕ, ∀ᵐ ω ∂P, indivRegret boolTestClass δ pred canonX₁ canonX₂ 0 t ω ≤
      1 * Real.sqrt (sourceCount δ 0 t ω) := fun t ↦ hreg0.mono fun ω hω ↦ by rw [hω t]; positivity
  have hReg_sum : Summable (fun t : ℕ ↦
      P.real (regretBoundedEvent boolTestClass δ pred canonX₁ canonX₂ 0 (fun _ ↦ 0) t)ᶜ) := by
    convert summable_zero (α := ℝ) (β := ℕ) using 1
    ext t
    have hnull : P (regretBoundedEvent boolTestClass δ pred canonX₁ canonX₂ 0 (fun _ ↦ 0) t)ᶜ =
        0 := by
      refine measure_mono_null (fun ω hbad ↦ ?_) (ae_iff.mp (hreg0.mono fun ω hω ↦ hω t))
      simp only [Set.mem_compl_iff, regretBoundedEvent_def, Set.mem_ofPred_eq] at hbad
      intro h0
      by_cases ht0 : t = 0
      · subst ht0; simp [indivRegret_zero h𝒢.nonempty] at hbad
      · exact hbad (by simp [h0])
    simp only [Measure.real, hnull, ENNReal.toReal_zero]
  let c₁ : ℝ := 2560 / suboptGap stdTwoSourceP₁ stdTwoSourceP₂ boolTestClass 0 ^ 2
  let T₂ : ℝ := empiricalMeanThresholdT2 2 1
    (suboptGap stdTwoSourceP₁ stdTwoSourceP₂ boolTestClass 0) c₁ C
  have hmis_sum : Summable fun s : ℕ ↦ P.real {ω | ∃ k : Fin 2, k ≠ 0 ∧
      sourceEmpiricalMean δ pred canonX₁ canonX₂ 0 s ω ≤
        sourceEmpiricalMean δ pred canonX₁ canonX₂ k s ω} := by
    let N₀ : ℕ := Nat.floor T₂ + 1; rw [← summable_nat_add_iff N₀]
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      ((summable_nat_add_iff N₀).mpr
        ((Real.summable_nat_pow_inv.mpr (by decide : 1 < 5)).mul_left
          ((2 : ℝ) * (3 + 512 / suboptGap stdTwoSourceP₁ stdTwoSourceP₂ boolTestClass 0 ^ 2))))
    exact ((empiricalMean_misordering_prob_le (by norm_num) hSrc hP₁ hP₂ h𝒢 hpred hPol hgStar
      (by linarith) zero_lt_one (hReg_sqrt _) le_rfl le_rfl (by
        dsimp only [N₀]; push_cast
        linarith [Nat.lt_floor_add_one T₂, show (0 : ℝ) ≤ n by positivity])).2).trans_eq (by ring)
  obtain ⟨_, hfreq0⟩ := ae_tendsto_subopt_sourceCount_div_zero hC_nn hSrc hPol hpred hmis_sum
  refine ⟨CanonSpace 2 Bool, inferInstance, P, ℱ, stdTwoSourceP₁, stdTwoSourceP₂, boolTestClass,
    δ, pred, canonX₁, canonX₂, 0, boolTestG, C, inferInstance, hP₁, hP₂,
    globalAlt_of_discrepancy_pos h𝒢 ⟨0, by linarith⟩, h𝒢, isSymmetricTestClass_boolTestClass,
    hSrc, hpred, rfl, hPol, hgStar, hOpt, by linarith, by linarith, hReg_sqrt, hReg_sum, ?_⟩
  filter_upwards [hreg0, hfreq0] with ω hreg hfr
  have hlim : Tendsto
      (fun t : ℕ ↦ indivRegret boolTestClass δ pred canonX₁ canonX₂ 0 t ω / (t : ℝ) -
        discrepancy stdTwoSourceP₁ stdTwoSourceP₂ boolTestClass 0 *
          ((sourceCount δ 0 t ω : ℝ) / (t : ℝ)))
      atTop (𝓝 (-1)) := by
    have hsub : Tendsto
        (fun t : ℕ ↦ 0 - 1 * ((sourceCount δ 0 t ω : ℝ) / (t : ℝ))) atTop (𝓝 (-1)) := by
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).sub (hfr.const_mul 1)
    exact hsub.congr fun t ↦ by simp [hreg t, hD0]
  rw [hlim.limsup_eq]; norm_num

end JointNonVacuity

end Papers.arxiv_2512_22403

end
