module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Como, Fabio Fagnani, and Anton
   Proskurnikov, "Wisdom of Crowds Through Myopic Self-Confidence Adaptation", arXiv:2506.18195
   (2025-06-22, centrality-game-main.tex), https://arxiv.org/abs/2506.18195.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2506_18195.BestResponseNash
public import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Asynchronous Best-Response Transition Kernel and Path Law

Formalization of the asynchronous best-response Markov chain `Z(t)` on `[0, 1]^V` from Section 5
(`\label{sec:dynam}`, lines 747–754) of Como, Fagnani, and Proskurnikov, *Wisdom of Crowds
Through Myopic Self-Confidence Adaptation* (`arXiv:2506.18195`, `centrality-game-main.tex`),
together with almost-sure step validity and almost-sure full `|V|`-step activation blocks.

## Main declarations

* `Papers.arxiv_2506_18195.SelfConfProfile`: the compact measurable hypercube `[0, 1]^V` of
  self-confidence profiles.
* `Papers.arxiv_2506_18195.updateProfile`,
  `Papers.arxiv_2506_18195.bestResponseActionMeasure`,
  `Papers.arxiv_2506_18195.asyncBestResponseKernel`,
  `Papers.arxiv_2506_18195.asyncBestResponseLaw`:
  uniform best-response action selection, single-step asynchronous transition kernel, and path
  law of the asynchronous best-response Markov chain `Z(t)`.
* `Papers.arxiv_2506_18195.IsValidAsyncStep`,
  `Papers.arxiv_2506_18195.ae_forall_isValidAsyncStep`,
  `Papers.arxiv_2506_18195.interiorCube_invariant_of_isValidAsyncStep`:
  almost-sure validity of every transition step and forward invariance of `[0, 1)^V`.
* `Papers.arxiv_2506_18195.IsFullActivationBlock`,
  `Papers.arxiv_2506_18195.ae_frequently_fullActivationBlock`:
  almost-sure recurrence of `|V|`-step blocks activating every agent in `V`.

## Source correspondence

* Section 5 (`\label{sec:dynam}`, lines 747–754):
  `SelfConfProfile`, `bestResponseActionMeasure`, `asyncBestResponseKernel`,
  `asyncBestResponseLaw`, `IsValidAsyncStep`, `ae_forall_isValidAsyncStep`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2506_18195

/-! ### 1. Compact state space `[0, 1]^V` and best-response action distributions -/

/-- The state space `[0, 1]^V` of self-confidence profiles as a subtype of `V → ℝ`. -/
abbrev SelfConfProfile (V : Type*) := {z : V → ℝ // z ∈ selfConfCube V}

section StateAndAction

variable {V : Type*}

/-- Updating coordinate `k` of a profile `z ∈ [0, 1]^V` by clamping `a` into `[0, 1]`. -/
def updateProfile [DecidableEq V] (z : SelfConfProfile V) (k : V) (a : ℝ) : SelfConfProfile V :=
  ⟨Function.update z.1 k (max 0 (min 1 a)), mem_selfConfCube_iff.mpr fun j ↦ by
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self]
      exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 a)⟩
    · rw [Function.update_of_ne hj]
      exact mem_selfConfCube_iff.mp z.2 j⟩

@[simp] theorem updateProfile_apply [DecidableEq V] (z : SelfConfProfile V) (k : V) (a : ℝ)
    (j : V) :
    (updateProfile z k a).1 j = Function.update z.1 k (max 0 (min 1 a)) j := rfl

theorem updateProfile_val_of_mem_Icc [DecidableEq V] (z : SelfConfProfile V) (k : V)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (updateProfile z k a).1 = Function.update z.1 k a := by
  ext j
  by_cases hj : j = k
  · subst hj
    simp only [updateProfile, Function.update_self, min_eq_right ha.2, max_eq_right ha.1]
  · simp [updateProfile, hj]

lemma measurable_updateProfile [DecidableEq V] (k : V) :
    Measurable (fun p : SelfConfProfile V × ℝ ↦ updateProfile p.1 k p.2) := by
  refine Measurable.subtype_mk (measurable_pi_iff.mpr fun j ↦ ?_)
  by_cases hj : j = k
  · subst hj
    simpa [updateProfile] using
      (measurable_const : Measurable (fun _ : SelfConfProfile V × ℝ ↦ (0 : ℝ))).max
        ((measurable_const : Measurable (fun _ : SelfConfProfile V × ℝ ↦ (1 : ℝ))).min
          measurable_snd)
  · have hfun : (fun p : SelfConfProfile V × ℝ ↦
        Function.update p.1.1 k (max (0 : ℝ) (min 1 p.2)) j) =
        (fun w : V → ℝ ↦ w j) ∘ Subtype.val ∘ Prod.fst :=
      funext fun p ↦ by simp [hj]
    rw [hfun]
    exact (measurable_pi_apply j).comp (measurable_subtype_coe.comp measurable_fst)

/-- Uniform probability distribution on agent `k`'s best-response set `B_k(z_{-k})`:
Dirac at `interiorBestResponse` when `S(z_{-k}) = ∅`, Dirac at `1` when `B_k(z_{-k}) = {1}`,
and Lebesgue measure restricted to `[0, 1]` when `B_k(z_{-k}) ∈ {[0, 1), [0, 1]}`. -/
noncomputable def bestResponseActionMeasure [Fintype V] [DecidableEq V] [Nontrivial V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) (k : V) : Measure ℝ := by
  classical
  exact if otherStubbornSet z k = ∅ then
    Measure.dirac (interiorBestResponse P σSq z k)
  else if bestResponseSet P σSq z k = {1} then
    Measure.dirac (1 : ℝ)
  else
    volume.restrict (Set.Icc (0 : ℝ) 1)

theorem bestResponseActionMeasure_def [Fintype V] [DecidableEq V] [Nontrivial V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) (k : V) :
    bestResponseActionMeasure P σSq z k = by
      classical
      exact if otherStubbornSet z k = ∅ then
        Measure.dirac (interiorBestResponse P σSq z k)
      else if bestResponseSet P σSq z k = {1} then
        Measure.dirac (1 : ℝ)
      else
        volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

instance isProbabilityMeasure_bestResponseActionMeasure [Fintype V] [DecidableEq V] [Nontrivial V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) (k : V) :
    IsProbabilityMeasure (bestResponseActionMeasure P σSq z k) := by
  classical
  refine ⟨?_⟩
  dsimp only [bestResponseActionMeasure]
  split_ifs <;> simp

theorem bestResponseActionMeasure_apply_bestResponseSet [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) (k : V) :
    bestResponseActionMeasure P σSq z k (bestResponseSet P σSq z k) = 1 := by
  classical
  dsimp only [bestResponseActionMeasure]
  by_cases hSe : otherStubbornSet z k = ∅
  · rw [ite_eq_left hSe,
      (bestResponseSet_eq_singleton_of_otherStubbornSet_eq_empty hSto hIrr hσ hz k hSe).1,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl, Pi.one_apply]
  · rw [ite_eq_right hSe]
    by_cases h1 : bestResponseSet P σSq z k = {1}
    · rw [ite_eq_left h1, h1, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem rfl, Pi.one_apply]
    · rw [ite_eq_right h1]
      have hSne : (otherStubbornSet z k).Nonempty := Set.nonempty_iff_ne_empty.mpr hSe
      rcases bestResponseSet_cases_of_otherStubbornSet_nonempty hSto hIrr hAp σSq hz hSne with
        hIco | hIcc | hOne
      · rw [hIco, Measure.restrict_apply measurableSet_Ico,
          Set.inter_eq_left.mpr Set.Ico_subset_Icc_self, Real.volume_Ico, sub_zero,
          ENNReal.ofReal_one]
      · rw [hIcc, Measure.restrict_apply measurableSet_Icc, Set.inter_self,
          Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
      · exact absurd hOne h1

theorem bestResponseActionMeasure_apply_Ico_eq_one_of_le [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) (k : V)
    (hmax : ∀ j ∈ otherStubbornSet z k, σSq j ≤ σSq k) :
    bestResponseActionMeasure P σSq z k (Set.Ico (0 : ℝ) 1) = 1 := by
  classical
  dsimp only [bestResponseActionMeasure]
  by_cases hSe : otherStubbornSet z k = ∅
  · rw [ite_eq_left hSe, Measure.dirac_apply' _ measurableSet_Ico,
      Set.indicator_of_mem (interiorBestResponse_mem_Ico hSto hIrr hσ hz hSe), Pi.one_apply]
  · rw [ite_eq_right hSe]
    have hSne : (otherStubbornSet z k).Nonempty := Set.nonempty_iff_ne_empty.mpr hSe
    have hne1 : bestResponseSet P σSq z k ≠ {1} := by
      rcases bestResponseSet_cases_of_le_of_otherStubbornSet_nonempty hSto hIrr hAp hσ hz hSne hmax
        with hIco | hIcc
      · intro heq
        exact zero_ne_one (show (0 : ℝ) ∈ ({1} : Set ℝ) from by
          rw [← heq, hIco]; exact ⟨le_rfl, zero_lt_one⟩)
      · intro heq
        exact zero_ne_one (show (0 : ℝ) ∈ ({1} : Set ℝ) from by
          rw [← heq, hIcc]; exact ⟨le_rfl, zero_le_one⟩)
    rw [ite_eq_right hne1, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr Set.Ico_subset_Icc_self, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

theorem bestResponseActionMeasure_apply_singleton_one_eq_zero_of_le
    [Fintype V] [DecidableEq V] [Nontrivial V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) (k : V)
    (hmax : ∀ j ∈ otherStubbornSet z k, σSq j ≤ σSq k) :
    bestResponseActionMeasure P σSq z k {(1 : ℝ)} = 0 := by
  have hIco := bestResponseActionMeasure_apply_Ico_eq_one_of_le hSto hIrr hAp hσ hz k hmax
  have hdisj : Disjoint (Set.Ico (0 : ℝ) 1) {(1 : ℝ)} :=
    Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl (1 : ℝ) h.2
  have huniv : bestResponseActionMeasure P σSq z k (Set.Ico (0 : ℝ) 1 ∪ {(1 : ℝ)}) ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans (by rw [measure_univ])
  rw [measure_union hdisj (measurableSet_singleton _), hIco] at huniv
  have hle0 : bestResponseActionMeasure P σSq z k {(1 : ℝ)} ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact not_lt_of_ge huniv (ENNReal.lt_add_right ENNReal.one_ne_top hpos.ne')
  exact le_antisymm hle0 bot_le

end StateAndAction

/-! ### 2. Asynchronous best-response Markov kernel and path law -/

section AsyncKernel

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

theorem bestResponseSet_eq_of_otherStubbornSet_eq
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (σSq : V → ℝ) {z₁ z₂ : SelfConfProfile V} (k : V)
    (heq : otherStubbornSet z₁.1 k = otherStubbornSet z₂.1 k)
    (hne : (otherStubbornSet z₁.1 k).Nonempty) :
    bestResponseSet P σSq z₁.1 k = bestResponseSet P σSq z₂.1 k := by
  ext a
  simp only [mem_bestResponseSet_iff]
  refine and_congr_right fun ha ↦ forall₂_congr fun b hb ↦ ?_
  have hstep : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      estVariance P σSq (Function.update z₁.1 k x) k =
        estVariance P σSq (Function.update z₂.1 k x) k := fun x hx ↦ by
    by_cases hx1 : x = 1
    · subst hx1
      rw [estVariance_of_mem_stubbornSet P σSq (by simp [mem_stubbornSet_iff]),
        estVariance_of_mem_stubbornSet P σSq (by simp [mem_stubbornSet_iff])]
    · have hx_lt : x < 1 := lt_of_le_of_ne hx.2 hx1
      have hS1 : stubbornSet (Function.update z₁.1 k x) = otherStubbornSet z₁.1 k := by
        ext j; rw [mem_stubbornSet_iff, mem_otherStubbornSet_iff]
        by_cases hj : j = k <;> simp [hj, hx_lt.ne]
      have hS2 : stubbornSet (Function.update z₂.1 k x) = otherStubbornSet z₂.1 k := by
        ext j; rw [mem_stubbornSet_iff, mem_otherStubbornSet_iff]
        by_cases hj : j = k <;> simp [hj, hx_lt.ne]
      have hSeq : stubbornSet (Function.update z₁.1 k x) =
          stubbornSet (Function.update z₂.1 k x) := hS1.trans (heq.trans hS2.symm)
      have hSne' : (stubbornSet (Function.update z₁.1 k x)).Nonempty := by rwa [hS1]
      have hc1 : Function.update z₁.1 k x ∈ selfConfCube V := by
        rw [← updateProfile_val_of_mem_Icc z₁ k hx]; exact (updateProfile z₁ k x).2
      have hc2 : Function.update z₂.1 k x ∈ selfConfCube V := by
        rw [← updateProfile_val_of_mem_Icc z₂ k hx]; exact (updateProfile z₂ k x).2
      exact congrFun (estVariance_eq_of_stubbornSet_eq hSto hIrr hAp σSq hc1 hc2 hSeq hSne') k
  rw [hstep a ha, hstep b hb]

lemma measurable_interiorBestResponse (P : Matrix V V ℝ)
    (σSq : V → ℝ) (k : V) :
    Measurable (fun z : SelfConfProfile V ↦ interiorBestResponse P σSq z.1 k) := by
  have hA : Measurable (fun z : SelfConfProfile V ↦ otherAggSum P z.1 k) := by
    simp only [otherAggSum_def]
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    exact measurable_const.div (measurable_const.sub
      ((measurable_pi_apply j).comp measurable_subtype_coe))
  have hB : Measurable (fun z : SelfConfProfile V ↦ otherAggSqSum P σSq z.1 k) := by
    simp only [otherAggSqSum_def]
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    exact measurable_const.div ((measurable_const.sub
      ((measurable_pi_apply j).comp measurable_subtype_coe)).pow_const 2)
  have hnum : Measurable (fun z : SelfConfProfile V ↦
      otherAggSum P z.1 k * centralityVec P k * σSq k) :=
    (hA.mul_const (centralityVec P k)).mul_const (σSq k)
  simp only [interiorBestResponse_def]
  exact measurable_const.max (measurable_const.sub (hnum.div hB))

omit [Fintype V] [DecidableEq V] [Nontrivial V] in
lemma measurableSet_coord_eq_one (j : V) :
    MeasurableSet {z : SelfConfProfile V | z.1 j = 1} := by
  change MeasurableSet (((fun f : V → ℝ ↦ f j) ∘ Subtype.val) ⁻¹' {(1 : ℝ)})
  exact ((measurable_pi_apply j).comp measurable_subtype_coe) (measurableSet_singleton (1 : ℝ))

omit [Fintype V] [DecidableEq V] [Nontrivial V] in
lemma measurableSet_otherStubbornSet_eq_empty [Finite V] (k : V) :
    MeasurableSet {z : SelfConfProfile V | otherStubbornSet z.1 k = ∅} := by
  cases nonempty_fintype V
  classical
  have heq : {z : SelfConfProfile V | otherStubbornSet z.1 k = ∅} =
      ⋂ j ∈ Finset.univ.erase k, {z : SelfConfProfile V | z.1 j = 1}ᶜ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.eq_empty_iff_forall_notMem, mem_otherStubbornSet_iff,
      not_and, Set.mem_iInter, Finset.mem_erase, Finset.mem_univ, and_true, Set.mem_compl_iff]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun j _ ↦ (measurableSet_coord_eq_one j).compl

lemma measurableSet_otherStubbornSet_nonempty_and_bestResponseSet_eq
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (σSq : V → ℝ) (k : V) (T : Set ℝ) :
    MeasurableSet {z : SelfConfProfile V |
      (otherStubbornSet z.1 k).Nonempty ∧ bestResponseSet P σSq z.1 k = T} := by
  classical
  let ind : SelfConfProfile V → (V → Bool) := fun z j ↦ decide (j ≠ k ∧ z.1 j = 1)
  have hind_meas : Measurable ind := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases hjk : j = k
    · subst hjk
      have hconst : (fun z : SelfConfProfile V ↦ ind z j) = fun _ ↦ false := funext fun _ ↦ by
        simp [ind]
      rw [hconst]; exact measurable_const
    · have hite : (fun z : SelfConfProfile V ↦ ind z j) =
          fun z ↦ if z.1 j = 1 then true else false := funext fun z ↦ by
        simp [ind, hjk]
      rw [hite]
      exact measurable_const.ite (measurableSet_coord_eq_one j) measurable_const
  have hcell_meas : ∀ q : V → Bool, MeasurableSet {z : SelfConfProfile V | ind z = q} := fun q ↦
    hind_meas (measurableSet_singleton q)
  have hset_eq : {z : SelfConfProfile V |
      (otherStubbornSet z.1 k).Nonempty ∧ bestResponseSet P σSq z.1 k = T} =
      ⋃ q ∈ Finset.univ.filter (fun q : V → Bool ↦
        ∃ z₀ : SelfConfProfile V, ind z₀ = q ∧
          (otherStubbornSet z₀.1 k).Nonempty ∧ bestResponseSet P σSq z₀.1 k = T),
        {z : SelfConfProfile V | ind z = q} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop]
    constructor
    · rintro ⟨hSne, hBT⟩
      exact ⟨ind z, ⟨z, rfl, hSne, hBT⟩, rfl⟩
    · rintro ⟨q, ⟨z₀, hq0, hSne0, hBT0⟩, hqz⟩
      have hOeq : otherStubbornSet z.1 k = otherStubbornSet z₀.1 k := by
        ext j
        have hj := congrFun (hqz.trans hq0.symm) j
        simp only [ind] at hj
        exact decide_eq_decide.mp hj
      refine ⟨hOeq ▸ hSne0, ?_⟩
      rw [bestResponseSet_eq_of_otherStubbornSet_eq hSto hIrr hAp σSq k hOeq (hOeq ▸ hSne0), hBT0]
  rw [hset_eq]
  exact Finset.measurableSet_biUnion _ fun q _ ↦ hcell_meas q

/-- Single-step asynchronous best-response transition kernel on `[0, 1]^V` (Section 5,
lines 749–752). -/
noncomputable def asyncBestResponseKernel
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (σSq : V → ℝ) :
    Kernel (SelfConfProfile V) (SelfConfProfile V) where
  toFun z := ((Fintype.card V : ℝ≥0∞)⁻¹) •
    Measure.sum fun k : V ↦ (bestResponseActionMeasure P σSq z.1 k).map (updateProfile z k)
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    simp only [smul_apply, Measure.sum_apply _ hS, tsum_fintype, smul_eq_mul]
    refine (Finset.measurable_sum Finset.univ fun k _ ↦ ?_).const_mul ((Fintype.card V : ℝ≥0∞)⁻¹)
    let E₀ := {z : SelfConfProfile V | otherStubbornSet z.1 k = ∅}
    let E₁ := {z : SelfConfProfile V |
      (otherStubbornSet z.1 k).Nonempty ∧ bestResponseSet P σSq z.1 k = {1}}
    have hE₀ : MeasurableSet E₀ := measurableSet_otherStubbornSet_eq_empty k
    have hE₁ : MeasurableSet E₁ :=
      measurableSet_otherStubbornSet_nonempty_and_bestResponseSet_eq hSto hIrr hAp σSq k {1}
    let f₀ : SelfConfProfile V → ℝ≥0∞ :=
      fun z ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (updateProfile z k (interiorBestResponse P σSq z.1 k))
    let f₁ : SelfConfProfile V → ℝ≥0∞ :=
      fun z ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (updateProfile z k 1)
    let f₂ : SelfConfProfile V → ℝ≥0∞ :=
      fun z ↦ ∫⁻ a in Set.Icc (0 : ℝ) 1,
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (updateProfile z k a) ∂volume
    have hf₀ : Measurable f₀ :=
      (measurable_const.indicator hS).comp
        ((measurable_updateProfile k).comp
          (measurable_id.prodMk (measurable_interiorBestResponse P σSq k)))
    have hf₁ : Measurable f₁ :=
      (measurable_const.indicator hS).comp
        ((measurable_updateProfile k).comp
          (measurable_id.prodMk
            (measurable_const : Measurable (fun _ : SelfConfProfile V ↦ (1 : ℝ)))))
    have hf₂ : Measurable f₂ :=
      ((measurable_const.indicator hS).comp (measurable_updateProfile k)).lintegral_prod_right'
    have heq : (fun z : SelfConfProfile V ↦
        ((bestResponseActionMeasure P σSq z.1 k).map (updateProfile z k)) S) =
        fun z ↦ if z ∈ E₀ then f₀ z else if z ∈ E₁ then f₁ z else f₂ z := by
      ext z
      have hm_upd : Measurable (updateProfile z k) :=
        (measurable_updateProfile k).comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hm_upd hS]
      dsimp only [bestResponseActionMeasure]
      by_cases h0 : otherStubbornSet z.1 k = ∅
      · have hz0 : z ∈ E₀ := h0
        rw [ite_eq_left h0, ite_eq_left hz0, Measure.dirac_apply' _ (hm_upd hS)]
        simp [f₀, Set.indicator_apply]
      · have hz0 : z ∉ E₀ := h0
        rw [ite_eq_right h0, ite_eq_right hz0]
        by_cases h1 : bestResponseSet P σSq z.1 k = {1}
        · have hz1 : z ∈ E₁ := ⟨Set.nonempty_iff_ne_empty.mpr h0, h1⟩
          rw [ite_eq_left h1, ite_eq_left hz1, Measure.dirac_apply' _ (hm_upd hS)]
          simp [f₁, Set.indicator_apply]
        · have hz1 : z ∉ E₁ := fun h ↦ h1 h.2
          rw [ite_eq_right h1, ite_eq_right hz1]
          dsimp only [f₂]
          rw [Measure.restrict_apply (hm_upd hS),
            ← lintegral_indicator_one ((hm_upd hS).inter measurableSet_Icc),
            ← lintegral_indicator measurableSet_Icc]
          congr 1; ext a
          by_cases haS : updateProfile z k a ∈ S <;> by_cases haI : a ∈ Set.Icc (0 : ℝ) 1 <;>
            simp [haS, haI]
    rw [heq]
    exact hf₀.ite hE₀ (hf₁.ite hE₁ hf₂)

instance isMarkovKernel_asyncBestResponseKernel
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (σSq : V → ℝ) :
    IsMarkovKernel (asyncBestResponseKernel hSto hIrr hAp σSq) := by
  refine ⟨fun z ↦ ⟨?_⟩⟩
  change (((Fintype.card V : ℝ≥0∞)⁻¹) •
    Measure.sum fun k : V ↦ (bestResponseActionMeasure P σSq z.1 k).map (updateProfile z k))
    Set.univ = 1
  rw [smul_apply, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, smul_eq_mul]
  have hsum : (∑ k : V,
      ((bestResponseActionMeasure P σSq z.1 k).map (updateProfile z k)) Set.univ) =
      (Fintype.card V : ℝ≥0∞) := by
    have hterm : ∀ k : V,
        ((bestResponseActionMeasure P σSq z.1 k).map (updateProfile z k)) Set.univ = 1 :=
      fun k ↦ by
        have hm : Measurable (updateProfile z k) :=
          (measurable_updateProfile k).comp (measurable_const.prodMk measurable_id)
        rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hsum]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- Path measure `P_ν` of the asynchronous best-response Markov chain `Z(t)` started from
initial distribution `ν` on `[0, 1]^V` (Section 5, lines 749–752). -/
noncomputable def asyncBestResponseLaw
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (σSq : V → ℝ) (ν : Measure (SelfConfProfile V)) :
    Measure (ℕ → SelfConfProfile V) :=
  TauCeti.Probability.markovChainLaw ν (asyncBestResponseKernel hSto hIrr hAp σSq)

/-! ### 3. Step measurability, valid asynchronous trajectories, and full activation blocks -/

/-- Transition pair set where agent `k` updates to a best response. -/
def agentUpdatePairSet (P : Matrix V V ℝ) (σSq : V → ℝ) (k : V) :
    Set (SelfConfProfile V × SelfConfProfile V) :=
  {p | ∃ a ∈ bestResponseSet P σSq p.1.1 k, p.2.1 = Function.update p.1.1 k a}

/-- Valid single-step asynchronous best-response transition relation on `[0, 1]^V`. -/
def IsValidAsyncStep (P : Matrix V V ℝ) (σSq : V → ℝ) (z z' : SelfConfProfile V) : Prop :=
  ∃ k : V, (z, z') ∈ agentUpdatePairSet P σSq k

theorem measurableSet_agentUpdatePairSet
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) (k : V) :
    MeasurableSet (agentUpdatePairSet P σSq k) := by
  have heq : agentUpdatePairSet P σSq k =
      ({p : SelfConfProfile V × SelfConfProfile V |
          otherStubbornSet p.1.1 k = ∅ ∧
          p.2 = updateProfile p.1 k (interiorBestResponse P σSq p.1.1 k)} ∪
       {p : SelfConfProfile V × SelfConfProfile V |
          ((otherStubbornSet p.1.1 k).Nonempty ∧ bestResponseSet P σSq p.1.1 k = {1}) ∧
          p.2 = updateProfile p.1 k 1} ∪
       {p : SelfConfProfile V × SelfConfProfile V |
          (((otherStubbornSet p.1.1 k).Nonempty ∧ bestResponseSet P σSq p.1.1 k = Set.Ico 0 1) ∧
          (∀ i ≠ k, p.2.1 i = p.1.1 i)) ∧ p.2.1 k < 1} ∪
       {p : SelfConfProfile V × SelfConfProfile V |
          ((otherStubbornSet p.1.1 k).Nonempty ∧ bestResponseSet P σSq p.1.1 k = Set.Icc 0 1) ∧
          ∀ i ≠ k, p.2.1 i = p.1.1 i}) := by
    ext ⟨z, z'⟩
    simp only [agentUpdatePairSet, Set.mem_ofPred_eq, Set.mem_union]
    by_cases hSe : otherStubbornSet z.1 k = ∅
    · have hb :=
        (bestResponseSet_eq_singleton_of_otherStubbornSet_eq_empty hSto hIrr hσ z.2 k hSe).1
      have hmem := interiorBestResponse_mem_Ico hSto hIrr hσ z.2 hSe
      simp only [hSe, Set.not_nonempty_empty, false_and, or_false, true_and, hb,
        Set.mem_singleton_iff, exists_eq_left]
      constructor
      · intro hz'
        exact Subtype.ext (hz'.trans (updateProfile_val_of_mem_Icc z k ⟨hmem.1, hmem.2.le⟩).symm)
      · rintro rfl
        exact updateProfile_val_of_mem_Icc z k ⟨hmem.1, hmem.2.le⟩
    · have hSne : (otherStubbornSet z.1 k).Nonempty := Set.nonempty_iff_ne_empty.mpr hSe
      rcases bestResponseSet_cases_of_otherStubbornSet_nonempty hSto hIrr hAp σSq z.2 hSne with
        hIco | hIcc | hOne
      · have hne1 : Set.Ico (0 : ℝ) 1 ≠ {1} := fun h ↦
          zero_ne_one (show (0 : ℝ) ∈ ({1} : Set ℝ) from h ▸ ⟨le_rfl, zero_lt_one⟩)
        have hneIcc : Set.Ico (0 : ℝ) 1 ≠ Set.Icc (0 : ℝ) 1 := fun h ↦
          lt_irrefl (1 : ℝ) (show (1 : ℝ) ∈ Set.Ico (0 : ℝ) 1 from h ▸ ⟨zero_le_one, le_rfl⟩).2
        simp only [hSe, hSne, hIco, hne1, hneIcc, false_and, true_and, Set.mem_Ico,
          or_false, false_or]
        constructor
        · rintro ⟨a, ha, hz'⟩
          exact ⟨fun i hik ↦ by rw [hz', Function.update_of_ne hik],
            by rw [hz', Function.update_self]; exact ha.2⟩
        · rintro ⟨hother, hlt⟩
          refine ⟨z'.1 k, ⟨(mem_selfConfCube_iff.mp z'.2 k).1, hlt⟩, ?_⟩
          ext i; by_cases hik : i = k <;> simp [hik, hother]
      · have hne1 : Set.Icc (0 : ℝ) 1 ≠ {1} := fun h ↦
          zero_ne_one (show (0 : ℝ) ∈ ({1} : Set ℝ) from h ▸ ⟨le_rfl, zero_le_one⟩)
        have hneIco : Set.Icc (0 : ℝ) 1 ≠ Set.Ico (0 : ℝ) 1 := fun h ↦
          lt_irrefl (1 : ℝ) (show (1 : ℝ) ∈ Set.Ico (0 : ℝ) 1 from h ▸ ⟨zero_le_one, le_rfl⟩).2
        simp only [hSe, hSne, hIcc, hne1, hneIco, false_and, true_and, Set.mem_Icc,
          or_false, false_or]
        constructor
        · rintro ⟨a, _, hz'⟩ i hik; rw [hz', Function.update_of_ne hik]
        · intro hother
          refine ⟨z'.1 k, mem_selfConfCube_iff.mp z'.2 k, ?_⟩
          ext i; by_cases hik : i = k <;> simp [hik, hother]
      · have hneIco : ({1} : Set ℝ) ≠ Set.Ico (0 : ℝ) 1 := fun h ↦
          zero_ne_one (show (0 : ℝ) ∈ ({1} : Set ℝ) from h.symm ▸ ⟨le_rfl, zero_lt_one⟩)
        have hneIcc : ({1} : Set ℝ) ≠ Set.Icc (0 : ℝ) 1 := fun h ↦
          zero_ne_one (show (0 : ℝ) ∈ ({1} : Set ℝ) from h.symm ▸ ⟨le_rfl, zero_le_one⟩)
        simp only [hSe, hSne, hOne, hneIco, hneIcc, false_and, true_and, Set.mem_singleton_iff,
          exists_eq_left, or_false, false_or]
        constructor
        · intro hz'
          exact Subtype.ext
            (hz'.trans (updateProfile_val_of_mem_Icc z k ⟨zero_le_one, le_rfl⟩).symm)
        · rintro rfl
          exact updateProfile_val_of_mem_Icc z k ⟨zero_le_one, le_rfl⟩
  rw [heq]
  have hcell : ∀ P_ind : Set (SelfConfProfile V), MeasurableSet P_ind →
      MeasurableSet {p : SelfConfProfile V × SelfConfProfile V | p.1 ∈ P_ind} :=
    fun _ hP ↦ hP.preimage measurable_fst
  have hother_meas : MeasurableSet {p : SelfConfProfile V × SelfConfProfile V |
      ∀ i ≠ k, p.2.1 i = p.1.1 i} := by
    have heq_o : {p : SelfConfProfile V × SelfConfProfile V |
        ∀ i ≠ k, p.2.1 i = p.1.1 i} =
        ⋂ i ∈ Finset.univ.erase k,
          {p : SelfConfProfile V × SelfConfProfile V | p.2.1 i = p.1.1 i} := by
      ext p; simp [Finset.mem_erase]
    rw [heq_o]
    exact Finset.measurableSet_biInter _ fun i _ ↦ measurableSet_eq_fun
      ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd))
      ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_fst))
  have h0_m : MeasurableSet {p : SelfConfProfile V × SelfConfProfile V |
      otherStubbornSet p.1.1 k = ∅ ∧
      p.2 = updateProfile p.1 k (interiorBestResponse P σSq p.1.1 k)} :=
    (hcell _ (measurableSet_otherStubbornSet_eq_empty k)).inter
      ((measurable_snd.prodMk ((measurable_updateProfile k).comp
        (measurable_fst.prodMk ((measurable_interiorBestResponse P σSq k).comp measurable_fst))))
        (measurableSet_eq_fun measurable_fst measurable_snd))
  have h1_m : MeasurableSet {p : SelfConfProfile V × SelfConfProfile V |
      ((otherStubbornSet p.1.1 k).Nonempty ∧ bestResponseSet P σSq p.1.1 k = {1}) ∧
      p.2 = updateProfile p.1 k 1} :=
    (hcell _ (measurableSet_otherStubbornSet_nonempty_and_bestResponseSet_eq
      hSto hIrr hAp σSq k {1})).inter
      ((measurable_snd.prodMk ((measurable_updateProfile k).comp
        (measurable_fst.prodMk
          (measurable_const :
            Measurable (fun _ : SelfConfProfile V × SelfConfProfile V ↦ (1 : ℝ))))))
        (measurableSet_eq_fun measurable_fst measurable_snd))
  have hlt_m : MeasurableSet {p : SelfConfProfile V × SelfConfProfile V | p.2.1 k < 1} :=
    ((measurable_pi_apply k).comp (measurable_subtype_coe.comp measurable_snd)) measurableSet_Iio
  have h2_m : MeasurableSet {p : SelfConfProfile V × SelfConfProfile V |
      (((otherStubbornSet p.1.1 k).Nonempty ∧ bestResponseSet P σSq p.1.1 k = Set.Ico 0 1) ∧
      (∀ i ≠ k, p.2.1 i = p.1.1 i)) ∧ p.2.1 k < 1} :=
    ((hcell _ (measurableSet_otherStubbornSet_nonempty_and_bestResponseSet_eq
      hSto hIrr hAp σSq k (Set.Ico 0 1))).inter hother_meas).inter hlt_m
  have h3_m : MeasurableSet {p : SelfConfProfile V × SelfConfProfile V |
      ((otherStubbornSet p.1.1 k).Nonempty ∧ bestResponseSet P σSq p.1.1 k = Set.Icc 0 1) ∧
      ∀ i ≠ k, p.2.1 i = p.1.1 i} :=
    (hcell _ (measurableSet_otherStubbornSet_nonempty_and_bestResponseSet_eq
      hSto hIrr hAp σSq k (Set.Icc 0 1))).inter hother_meas
  exact ((h0_m.union h1_m).union h2_m).union h3_m

private lemma asyncBestResponseKernel_apply_agentUpdatePairSet_ge
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V)
    (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)
    (z : SelfConfProfile V) (k : V) :
    ((Fintype.card V : ℝ≥0∞)⁻¹) ≤
      asyncBestResponseKernel hSto hIrr hAp σSq z
        {z' : SelfConfProfile V | (z, z') ∈ agentUpdatePairSet P σSq k} := by
  have hsec : MeasurableSet {z' : SelfConfProfile V | (z, z') ∈ agentUpdatePairSet P σSq k} :=
    (measurableSet_agentUpdatePairSet hSto hIrr hAp hσ k).preimage
      (measurable_const.prodMk measurable_id)
  change ((Fintype.card V : ℝ≥0∞)⁻¹) ≤
    (((Fintype.card V : ℝ≥0∞)⁻¹) •
      Measure.sum fun k : V ↦ (bestResponseActionMeasure P σSq z.1 k).map (updateProfile z k))
      {z' : SelfConfProfile V | (z, z') ∈ agentUpdatePairSet P σSq k}
  rw [smul_apply, Measure.sum_apply _ hsec, tsum_fintype, smul_eq_mul]
  have hk_le : ((bestResponseActionMeasure P σSq z.1 k).map (updateProfile z k))
      {z' : SelfConfProfile V | (z, z') ∈ agentUpdatePairSet P σSq k} ≤
      ∑ j : V, ((bestResponseActionMeasure P σSq z.1 j).map (updateProfile z j))
        {z' : SelfConfProfile V | (z, z') ∈ agentUpdatePairSet P σSq k} :=
    Finset.single_le_sum
      (f := fun j : V ↦ ((bestResponseActionMeasure P σSq z.1 j).map (updateProfile z j))
        {z' : SelfConfProfile V | (z, z') ∈ agentUpdatePairSet P σSq k})
      (fun _ _ ↦ bot_le) (Finset.mem_univ k)
  have hk_eq : ((bestResponseActionMeasure P σSq z.1 k).map (updateProfile z k))
      {z' : SelfConfProfile V | (z, z') ∈ agentUpdatePairSet P σSq k} = 1 := by
    have hm : Measurable (updateProfile z k) :=
      (measurable_updateProfile k).comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hm hsec]
    have hsub : bestResponseSet P σSq z.1 k ⊆
        updateProfile z k ⁻¹' {z' : SelfConfProfile V | (z, z') ∈ agentUpdatePairSet P σSq k} :=
      fun a ha ↦ ⟨a, ha, updateProfile_val_of_mem_Icc z k ha.1⟩
    exact le_antisymm prob_le_one
      ((bestResponseActionMeasure_apply_bestResponseSet hSto hIrr hAp hσ z.2 k) ▸ measure_mono hsub)
  rw [hk_eq] at hk_le
  simpa [mul_one] using mul_le_mul_of_nonneg_left hk_le

private lemma markovChainLaw_apply_pair_compl_eq_zero
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V)
    (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic) (σSq : V → ℝ)
    (ν : Measure (SelfConfProfile V)) [IsProbabilityMeasure ν]
    {E : Set (SelfConfProfile V × SelfConfProfile V)} (hE : MeasurableSet E)
    (hfull : ∀ z : SelfConfProfile V,
      asyncBestResponseKernel hSto hIrr hAp σSq z {z' | (z, z') ∈ E} = 1) (t : ℕ) :
    asyncBestResponseLaw hSto hIrr hAp σSq ν
      {ω : ℕ → SelfConfProfile V | (ω t, ω (t + 1)) ∉ E} = 0 := by
  let η := asyncBestResponseKernel hSto hIrr hAp σSq
  let law := asyncBestResponseLaw hSto hIrr hAp σSq ν
  have hlaw_prob : IsProbabilityMeasure law := by
    dsimp only [law, asyncBestResponseLaw]; infer_instance
  let lastT : (Fin (t + 1) → SelfConfProfile V) → SelfConfProfile V :=
    fun f ↦ f (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1))
  have hlastT_m : Measurable lastT := measurable_pi_apply (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1))
  let G : Set ((Fin (t + 1) → SelfConfProfile V) × (ℕ → SelfConfProfile V)) :=
    {p | (lastT p.1, p.2 1) ∈ Eᶜ}
  have hG : MeasurableSet G :=
    ((hlastT_m.comp measurable_fst).prodMk ((measurable_pi_apply 1).comp measurable_snd)) hE.compl
  have hshift_m : Measurable (fun ω : ℕ → SelfConfProfile V ↦
      ((fun i : Fin (t + 1) ↦ ω i.1), (TauCeti.Probability.shift (SelfConfProfile V))^[t] ω)) :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk
      (TauCeti.Probability.measurable_shift_iterate t)
  have hpre : {ω : ℕ → SelfConfProfile V | (ω t, ω (t + 1)) ∉ E} =
      (fun ω : ℕ → SelfConfProfile V ↦
        ((fun i : Fin (t + 1) ↦ ω i.1),
          (TauCeti.Probability.shift (SelfConfProfile V))^[t] ω)) ⁻¹' G := by
    ext ω; simp [G, lastT, TauCeti.Probability.shift_iterate_apply, add_comm]
  have hcp : (law.map fun ω : ℕ → SelfConfProfile V ↦
      ((fun i : Fin (t + 1) ↦ ω i.1), (TauCeti.Probability.shift (SelfConfProfile V))^[t] ω)) =
      (law.map fun ω : ℕ → SelfConfProfile V ↦ fun i : Fin (t + 1) ↦ ω i.1) ⊗ₘ
        η.markovChainKernel.comap lastT hlastT_m :=
    Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd ν η t
  have : IsFiniteMeasure (law.map fun ω : ℕ → SelfConfProfile V ↦
      fun i : Fin (t + 1) ↦ ω i.1) := Measure.isFiniteMeasure_map law _
  rw [hpre, ← Measure.map_apply hshift_m hG, hcp, Measure.compProd_apply hG]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun f ↦ ?_)
  dsimp only
  have hsec_eq : Prod.mk f ⁻¹' G =
      (fun w : ℕ → SelfConfProfile V ↦ w 1) ⁻¹' {z' | (lastT f, z') ∈ E}ᶜ := rfl
  have hsec_m : MeasurableSet {z' : SelfConfProfile V | (lastT f, z') ∈ E} :=
    hE.preimage (measurable_const.prodMk measurable_id)
  rw [hsec_eq, Kernel.comap_apply, ← Kernel.map_apply' _ (measurable_pi_apply 1) _ hsec_m.compl,
    Kernel.markovChainKernel_map_eval, pow_one]
  exact (prob_compl_eq_zero_iff hsec_m).mpr (hfull (lastT f))

/-- Almost surely under `asyncBestResponseLaw`, every step is a valid asynchronous
best-response update. -/
theorem ae_forall_isValidAsyncStep
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)
    (ν : Measure (SelfConfProfile V)) [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂asyncBestResponseLaw hSto hIrr hAp σSq ν,
      ∀ t : ℕ, IsValidAsyncStep P σSq (ω t) (ω (t + 1)) := by
  let E : Set (SelfConfProfile V × SelfConfProfile V) :=
    ⋃ k : V, agentUpdatePairSet P σSq k
  have hE : MeasurableSet E :=
    MeasurableSet.iUnion fun k ↦ measurableSet_agentUpdatePairSet hSto hIrr hAp hσ k
  have hfull : ∀ z : SelfConfProfile V,
      asyncBestResponseKernel hSto hIrr hAp σSq z {z' | (z, z') ∈ E} = 1 := fun z ↦ by
    have hEsec : MeasurableSet {z' : SelfConfProfile V | (z, z') ∈ E} :=
      hE.preimage (measurable_const.prodMk measurable_id)
    change (((Fintype.card V : ℝ≥0∞)⁻¹) •
      Measure.sum fun k : V ↦ (bestResponseActionMeasure P σSq z.1 k).map (updateProfile z k))
      {z' | (z, z') ∈ E} = 1
    rw [smul_apply, Measure.sum_apply _ hEsec, tsum_fintype, smul_eq_mul]
    have hterm : ∀ k : V,
        ((bestResponseActionMeasure P σSq z.1 k).map (updateProfile z k))
          {z' | (z, z') ∈ E} = 1 := fun k ↦ by
      have hm : Measurable (updateProfile z k) :=
        (measurable_updateProfile k).comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hm hEsec]
      have hsub : bestResponseSet P σSq z.1 k ⊆
          updateProfile z k ⁻¹' {z' | (z, z') ∈ E} := fun a ha ↦
        Set.mem_iUnion.mpr ⟨k, a, ha, updateProfile_val_of_mem_Icc z k ha.1⟩
      exact le_antisymm prob_le_one
        ((bestResponseActionMeasure_apply_bestResponseSet hSto hIrr hAp hσ z.2 k) ▸
          measure_mono hsub)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  have hunion : {ω : ℕ → SelfConfProfile V |
      ¬ ∀ t : ℕ, IsValidAsyncStep P σSq (ω t) (ω (t + 1))} =
      ⋃ t : ℕ, {ω : ℕ → SelfConfProfile V | (ω t, ω (t + 1)) ∉ E} := by
    ext ω
    simp [E, IsValidAsyncStep]
  rw [ae_iff, hunion]
  exact measure_iUnion_null (markovChainLaw_apply_pair_compl_eq_zero hSto hIrr hAp σSq ν hE hfull)

theorem interiorCube_invariant_of_isValidAsyncStep
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) {z z' : SelfConfProfile V}
    (hz : z.1 ∈ interiorCube V) (hstep : IsValidAsyncStep P σSq z z') :
    z'.1 ∈ interiorCube V := by
  rcases hstep with ⟨k, hmem⟩
  rcases hmem with ⟨a, ha, hz'⟩
  have hSe : otherStubbornSet z.1 k = ∅ := by
    ext j; rw [mem_otherStubbornSet_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, h1⟩
    exact (mem_interiorCube_iff.mp hz j).2.ne h1
  rw [(bestResponseSet_eq_singleton_of_otherStubbornSet_eq_empty hSto hIrr hσ z.2 k hSe).1,
    Set.mem_singleton_iff] at ha
  subst ha
  rw [hz']
  exact mem_interiorCube_iff.mpr fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simpa using interiorBestResponse_mem_Ico hSto hIrr hσ z.2 hSe
    · simpa [hjk] using mem_interiorCube_iff.mp hz j

/-- A `|V|`-step activation block starting at time `s` under `e : Fin (Fintype.card V) ≃ V`. -/
def IsFullActivationBlock (P : Matrix V V ℝ) (σSq : V → ℝ)
    (e : Fin (Fintype.card V) ≃ V) (ω : ℕ → SelfConfProfile V) (s : ℕ) : Prop :=
  ∀ l : Fin (Fintype.card V), (ω (s + l.1), ω (s + l.1 + 1)) ∈ agentUpdatePairSet P σSq (e l)

/-- Almost surely under `asyncBestResponseLaw`, for every `N : ℕ` there exists `s ≥ N` at which
a full `|V|`-step activation block occurs. -/
theorem ae_frequently_fullActivationBlock
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)
    (ν : Measure (SelfConfProfile V)) [IsProbabilityMeasure ν]
    (e : Fin (Fintype.card V) ≃ V) :
    ∀ᵐ ω ∂asyncBestResponseLaw hSto hIrr hAp σSq ν,
      ∀ N : ℕ, ∃ s ≥ N, IsFullActivationBlock P σSq e ω s := by
  let η := asyncBestResponseKernel hSto hIrr hAp σSq
  let law := asyncBestResponseLaw hSto hIrr hAp σSq ν
  have hlaw_prob : IsProbabilityMeasure law := by
    dsimp only [law, asyncBestResponseLaw]; infer_instance
  have hstep_meas : ∀ k : V, MeasurableSet (agentUpdatePairSet P σSq k) :=
    measurableSet_agentUpdatePairSet hSto hIrr hAp hσ
  let p_block : ℝ≥0 := ((Fintype.card V : ℝ≥0)⁻¹) ^ Fintype.card V
  have hp_pos : 0 < p_block :=
    pow_pos (inv_pos.mpr (by exact_mod_cast Fintype.card_pos)) (Fintype.card V)
  have hblock_cond : ∀ (s : ℕ) (B : Set (ℕ → SelfConfProfile V)),
      MeasurableSet[Filtration.piLE s] B →
      (p_block : ℝ≥0∞) * law B ≤
        law (B ∩ {ω : ℕ → SelfConfProfile V | IsFullActivationBlock P σSq e ω s}) := by
    intro s B hB
    have hprefix : ∀ r : ℕ, r ≤ Fintype.card V →
        (((Fintype.card V : ℝ≥0)⁻¹) ^ r : ℝ≥0∞) * law B ≤
          law (B ∩ ⋂ l ∈ Finset.univ.filter (fun l : Fin (Fintype.card V) ↦ l.1 < r),
            {ω : ℕ → SelfConfProfile V |
              (ω (s + l.1), ω (s + l.1 + 1)) ∈ agentUpdatePairSet P σSq (e l)}) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        let B_r := B ∩ ⋂ l ∈ Finset.univ.filter (fun l : Fin (Fintype.card V) ↦ l.1 < r),
          {ω : ℕ → SelfConfProfile V |
            (ω (s + l.1), ω (s + l.1 + 1)) ∈ agentUpdatePairSet P σSq (e l)}
        let l₀ : Fin (Fintype.card V) := ⟨r, hr⟩
        have hB_r : MeasurableSet[Filtration.piLE (s + r)] B_r := by
          refine MeasurableSet.inter (Filtration.mono _ (Nat.le_add_right s r) B hB) ?_
          refine Finset.measurableSet_biInter _ fun l hl ↦ ?_
          have hlt : l.1 < r := (Finset.mem_filter.mp hl).2
          have hle1 : s + l.1 ≤ s + r := by omega
          have hle2 : s + l.1 + 1 ≤ s + r := by omega
          have hm1 : Measurable[Filtration.piLE (s + r)]
              (fun ω : ℕ → SelfConfProfile V ↦ ω (s + l.1)) :=
            (Filtration.adapted_piLE (X := fun _ : ℕ ↦ SelfConfProfile V) (s + l.1)).mono
              (Filtration.mono _ hle1) le_rfl
          have hm2 : Measurable[Filtration.piLE (s + r)]
              (fun ω : ℕ → SelfConfProfile V ↦ ω (s + l.1 + 1)) :=
            (Filtration.adapted_piLE (X := fun _ : ℕ ↦ SelfConfProfile V)
              (s + l.1 + 1)).mono (Filtration.mono _ hle2) le_rfl
          exact (hm1.prodMk hm2) (hstep_meas (e l))
        have hsplit : B ∩ ⋂ l ∈ Finset.univ.filter (fun l : Fin (Fintype.card V) ↦ l.1 < r + 1),
            {ω : ℕ → SelfConfProfile V |
              (ω (s + l.1), ω (s + l.1 + 1)) ∈ agentUpdatePairSet P σSq (e l)} =
            B_r ∩ {ω : ℕ → SelfConfProfile V |
              (ω (s + r), ω (s + r + 1)) ∈ agentUpdatePairSet P σSq (e l₀)} := by
          ext ω
          simp only [B_r, l₀, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ,
            true_and, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hBω, hall⟩
            exact ⟨⟨hBω, fun l hl ↦ hall l (by omega)⟩, hall ⟨r, hr⟩ (Nat.lt_succ_self r)⟩
          · rintro ⟨⟨hBω, hall⟩, hcur⟩
            refine ⟨hBω, fun l hl ↦ ?_⟩
            by_cases hlr : l.1 = r
            · have heql : l = l₀ := Fin.ext hlr; subst heql; exact hcur
            · exact hall l (by omega)
        rw [hsplit]
        rw [Filtration.piLE_eq_comap_prefix] at hB_r
        rcases hB_r with ⟨A₀, hA₀, hB_eq_A₀⟩
        let lastSR : (Fin (s + r + 1) → SelfConfProfile V) → SelfConfProfile V :=
          fun f ↦ f (⟨s + r, Nat.lt_succ_self (s + r)⟩ : Fin (s + r + 1))
        have hlastSR_m : Measurable lastSR :=
          measurable_pi_apply (⟨s + r, Nat.lt_succ_self (s + r)⟩ : Fin (s + r + 1))
        let G₀ : Set ((Fin (s + r + 1) → SelfConfProfile V) × (ℕ → SelfConfProfile V)) :=
          {q | q.1 ∈ A₀ ∧ (lastSR q.1, q.2 1) ∈ agentUpdatePairSet P σSq (e l₀)}
        have hG₀ : MeasurableSet G₀ := by
          have h1 : MeasurableSet {q : (Fin (s + r + 1) → SelfConfProfile V) ×
              (ℕ → SelfConfProfile V) | q.1 ∈ A₀} := hA₀.preimage measurable_fst
          have h2 : MeasurableSet {q : (Fin (s + r + 1) → SelfConfProfile V) ×
              (ℕ → SelfConfProfile V) |
              (lastSR q.1, q.2 1) ∈ agentUpdatePairSet P σSq (e l₀)} :=
            ((hlastSR_m.comp measurable_fst).prodMk ((measurable_pi_apply 1).comp measurable_snd))
              (hstep_meas (e l₀))
          exact h1.inter h2
        have hshift_m' : Measurable (fun ω : ℕ → SelfConfProfile V ↦
            ((fun i : Fin (s + r + 1) ↦ ω i.1),
              (TauCeti.Probability.shift (SelfConfProfile V))^[s + r] ω)) :=
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk
            (TauCeti.Probability.measurable_shift_iterate (s + r))
        have hpre_G₀ : B_r ∩ {ω : ℕ → SelfConfProfile V |
            (ω (s + r), ω (s + r + 1)) ∈ agentUpdatePairSet P σSq (e l₀)} =
            (fun ω : ℕ → SelfConfProfile V ↦
              ((fun i : Fin (s + r + 1) ↦ ω i.1),
                (TauCeti.Probability.shift (SelfConfProfile V))^[s + r] ω)) ⁻¹' G₀ := by
          ext ω
          simp only [G₀, lastSR, ← hB_eq_A₀, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
            TauCeti.Probability.shift_iterate_apply, add_comm]
        have hcp' : (law.map fun ω : ℕ → SelfConfProfile V ↦
            ((fun i : Fin (s + r + 1) ↦ ω i.1),
              (TauCeti.Probability.shift (SelfConfProfile V))^[s + r] ω)) =
            (law.map fun ω : ℕ → SelfConfProfile V ↦ fun i : Fin (s + r + 1) ↦ ω i.1) ⊗ₘ
              η.markovChainKernel.comap lastSR hlastSR_m :=
          Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd ν η (s + r)
        have : IsFiniteMeasure (law.map fun ω : ℕ → SelfConfProfile V ↦
            fun i : Fin (s + r + 1) ↦ ω i.1) := Measure.isFiniteMeasure_map law _
        rw [hpre_G₀, ← Measure.map_apply hshift_m' hG₀, hcp', Measure.compProd_apply hG₀]
        have hlint_ge : ∫⁻ f in A₀, ((Fintype.card V : ℝ≥0)⁻¹ : ℝ≥0∞)
            ∂(law.map fun ω : ℕ → SelfConfProfile V ↦ fun i : Fin (s + r + 1) ↦ ω i.1) ≤
            ∫⁻ f, (η.markovChainKernel.comap lastSR hlastSR_m) f (Prod.mk f ⁻¹' G₀)
            ∂(law.map fun ω : ℕ → SelfConfProfile V ↦ fun i : Fin (s + r + 1) ↦ ω i.1) := by
          rw [← lintegral_indicator hA₀]
          refine lintegral_mono fun f ↦ ?_
          by_cases hf : f ∈ A₀
          · rw [Set.indicator_of_mem hf]
            have hsec_z : MeasurableSet {z' : SelfConfProfile V |
                (lastSR f, z') ∈ agentUpdatePairSet P σSq (e l₀)} :=
              (hstep_meas (e l₀)).preimage (measurable_const.prodMk measurable_id)
            have hsec_eq : Prod.mk f ⁻¹' G₀ =
                (fun w : ℕ → SelfConfProfile V ↦ w 1) ⁻¹'
                  {z' | (lastSR f, z') ∈ agentUpdatePairSet P σSq (e l₀)} := by
              ext w; simp [G₀, hf]
            rw [hsec_eq, Kernel.comap_apply,
              ← Kernel.map_apply' _ (measurable_pi_apply 1) _ hsec_z,
              Kernel.markovChainKernel_map_eval, pow_one]
            exact asyncBestResponseKernel_apply_agentUpdatePairSet_ge hSto hIrr hAp hσ
              (lastSR f) (e l₀)
          · simp [hf]
        rw [setLIntegral_const, Measure.map_apply
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) hA₀, hB_eq_A₀,
          mul_comm] at hlint_ge
        calc (((Fintype.card V : ℝ≥0)⁻¹) ^ (r + 1) : ℝ≥0∞) * law B
            = (((Fintype.card V : ℝ≥0)⁻¹ : ℝ≥0∞)) *
                ((((Fintype.card V : ℝ≥0)⁻¹) ^ r : ℝ≥0∞) * law B) := by
              rw [pow_succ', mul_assoc,
                ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast]
          _ ≤ (((Fintype.card V : ℝ≥0)⁻¹ : ℝ≥0∞)) * law B_r :=
              mul_le_mul_of_nonneg_left (ih (by omega)) bot_le
          _ ≤ _ := by rw [mul_comm]; exact hlint_ge
    have heq_block : {ω : ℕ → SelfConfProfile V | IsFullActivationBlock P σSq e ω s} =
        ⋂ l ∈ Finset.univ.filter (fun l : Fin (Fintype.card V) ↦ l.1 < Fintype.card V),
          {ω : ℕ → SelfConfProfile V |
            (ω (s + l.1), ω (s + l.1 + 1)) ∈ agentUpdatePairSet P σSq (e l)} := by
      ext ω; simp [IsFullActivationBlock]
    rw [heq_block]
    exact hprefix (Fintype.card V) le_rfl
  have hfail_decay : ∀ (N M : ℕ),
      law {ω : ℕ → SelfConfProfile V |
        ∀ m < M, ¬ IsFullActivationBlock P σSq e ω (N + m * Fintype.card V)} ≤
        ((1 - p_block : ℝ≥0) : ℝ≥0∞) ^ M := by
    intro N M
    induction M with
    | zero => simp [law, asyncBestResponseLaw]
    | succ M ih =>
      let B_M : Set (ℕ → SelfConfProfile V) :=
        {ω | ∀ m < M, ¬ IsFullActivationBlock P σSq e ω (N + m * Fintype.card V)}
      let F_M : Set (ℕ → SelfConfProfile V) :=
        {ω | IsFullActivationBlock P σSq e ω (N + M * Fintype.card V)}
      have hB_M : MeasurableSet[Filtration.piLE (N + M * Fintype.card V)] B_M := by
        have heqB : B_M = ⋂ m ∈ Finset.range M,
            (⋂ l : Fin (Fintype.card V), {ω : ℕ → SelfConfProfile V |
              (ω (N + m * Fintype.card V + l.1), ω (N + m * Fintype.card V + l.1 + 1)) ∈
                agentUpdatePairSet P σSq (e l)})ᶜ := by
          ext ω; simp [B_M, IsFullActivationBlock]
        rw [heqB]
        refine Finset.measurableSet_biInter _ fun m hm ↦ MeasurableSet.compl ?_
        have hm_lt : m < M := Finset.mem_range.mp hm
        refine MeasurableSet.iInter fun l ↦ ?_
        have hmul : (m + 1) * Fintype.card V ≤ M * Fintype.card V :=
          Nat.mul_le_mul_right _ hm_lt
        have hsucc : N + m * Fintype.card V + l.1 + 1 ≤ N + (m + 1) * Fintype.card V := by
          have hln : l.1 + 1 ≤ Fintype.card V := l.2
          rw [Nat.succ_mul]; omega
        have hle1 : N + m * Fintype.card V + l.1 ≤ N + M * Fintype.card V := by omega
        have hle2 : N + m * Fintype.card V + l.1 + 1 ≤ N + M * Fintype.card V := by omega
        have hm1 : Measurable[Filtration.piLE (N + M * Fintype.card V)]
            (fun ω : ℕ → SelfConfProfile V ↦ ω (N + m * Fintype.card V + l.1)) :=
          (Filtration.adapted_piLE (X := fun _ : ℕ ↦ SelfConfProfile V)
            (N + m * Fintype.card V + l.1)).mono (Filtration.mono _ hle1) le_rfl
        have hm2 : Measurable[Filtration.piLE (N + M * Fintype.card V)]
            (fun ω : ℕ → SelfConfProfile V ↦ ω (N + m * Fintype.card V + l.1 + 1)) :=
          (Filtration.adapted_piLE (X := fun _ : ℕ ↦ SelfConfProfile V)
            (N + m * Fintype.card V + l.1 + 1)).mono (Filtration.mono _ hle2) le_rfl
        exact (hm1.prodMk hm2) (hstep_meas (e l))
      have hF_M : MeasurableSet F_M := by
        have heqF : F_M = ⋂ l : Fin (Fintype.card V),
            {ω : ℕ → SelfConfProfile V |
              (ω (N + M * Fintype.card V + l.1), ω (N + M * Fintype.card V + l.1 + 1)) ∈
                agentUpdatePairSet P σSq (e l)} := by
          ext ω; simp [F_M, IsFullActivationBlock]
        rw [heqF]
        exact MeasurableSet.iInter fun l ↦
          ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) (hstep_meas (e l))
      have hsplit_M : {ω : ℕ → SelfConfProfile V |
          ∀ m < M + 1, ¬ IsFullActivationBlock P σSq e ω (N + m * Fintype.card V)} = B_M \ F_M := by
        ext ω
        simp only [B_M, F_M, Set.mem_ofPred_eq, Set.mem_sdiff]
        constructor
        · intro h
          exact ⟨fun m hm ↦ h m (Nat.lt_succ_of_lt hm), h M (Nat.lt_succ_self M)⟩
        · rintro ⟨h1, h2⟩ m hm
          rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
          · exact h1 m hlt
          · exact h2
      rw [hsplit_M]
      have hadd := measure_inter_add_sdiff B_M hF_M (μ := law)
      have hbc := hblock_cond (N + M * Fintype.card V) B_M hB_M
      have hfin : law B_M ≠ ⊤ := measure_ne_top _ _
      have hdiff_le : law (B_M \ F_M) ≤ ((1 - p_block : ℝ≥0) : ℝ≥0∞) * law B_M := by
        rw [ENNReal.coe_sub, ENNReal.coe_one, ENNReal.sub_mul (fun _ _ ↦ hfin), one_mul]
        exact ENNReal.le_sub_of_add_le_left (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin)
          ((add_le_add_left hbc (law (B_M \ F_M))).trans_eq hadd)
      calc law (B_M \ F_M)
          ≤ ((1 - p_block : ℝ≥0) : ℝ≥0∞) * law B_M := hdiff_le
        _ ≤ ((1 - p_block : ℝ≥0) : ℝ≥0∞) * (((1 - p_block : ℝ≥0) : ℝ≥0∞) ^ M) :=
            mul_le_mul_of_nonneg_left ih bot_le
        _ = ((1 - p_block : ℝ≥0) : ℝ≥0∞) ^ (M + 1) := (pow_succ' _ M).symm
  have hnull_N : ∀ N : ℕ,
      law {ω : ℕ → SelfConfProfile V |
        ¬ ∃ s ≥ N, IsFullActivationBlock P σSq e ω s} = 0 := by
    intro N
    have hsub : ∀ M : ℕ, {ω : ℕ → SelfConfProfile V |
        ¬ ∃ s ≥ N, IsFullActivationBlock P σSq e ω s} ⊆
        {ω : ℕ → SelfConfProfile V |
          ∀ m < M, ¬ IsFullActivationBlock P σSq e ω (N + m * Fintype.card V)} :=
      fun M ω hnot m _ hact ↦ hnot ⟨N + m * Fintype.card V, Nat.le_add_right N _, hact⟩
    have hlt1 : ((1 - p_block : ℝ≥0) : ℝ≥0∞) < 1 := by
      have hsub_lt : 1 - p_block < 1 := tsub_lt_self zero_lt_one hp_pos
      exact_mod_cast hsub_lt
    have htend : Tendsto (fun M : ℕ ↦ ((1 - p_block : ℝ≥0) : ℝ≥0∞) ^ M) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1
    exact le_antisymm
      (ge_of_tendsto htend
        (Eventually.of_forall fun M ↦ (measure_mono (hsub M)).trans (hfail_decay N M)))
      bot_le
  have hunion : {ω : ℕ → SelfConfProfile V |
      ¬ ∀ N : ℕ, ∃ s ≥ N, IsFullActivationBlock P σSq e ω s} =
      ⋃ N : ℕ, {ω : ℕ → SelfConfProfile V | ¬ ∃ s ≥ N, IsFullActivationBlock P σSq e ω s} := by
    ext ω; simp
  rw [ae_iff, hunion]
  exact measure_iUnion_null hnull_N

end AsyncKernel

end Papers.arxiv_2506_18195
