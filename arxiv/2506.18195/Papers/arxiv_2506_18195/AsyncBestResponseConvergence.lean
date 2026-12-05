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

public import Papers.arxiv_2506_18195.AsyncBestResponseKernel

import TauCeti.Probability.MarkovChain.FiniteEntrance
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Finite-Time Interior Entry and Almost-Sure Convergence of Asynchronous Best-Response Dynamics

Formalization of Lemma 3, the a-priori upper bound (`\eqref{apriori-bound}`),
and Theorem 3 in Section 5 (`\label{sec:dynam}`, lines 756–833) of
Como, Fagnani, and Proskurnikov, *Wisdom of Crowds Through Myopic Self-Confidence Adaptation*
(`arXiv:2506.18195`, `centrality-game-main.tex`):

* `Papers.arxiv_2506_18195.stubbornIndicator`,
  `Papers.arxiv_2506_18195.stubbornIndicatorKernel`:
  the lumped stubbornness Markov chain `Q_i(t) = ⌊Z_i(t)⌋` on `{0, 1}^V` (`\eqref{absorbingQ}`–
  `\eqref{Pq-1}`).
* `Papers.arxiv_2506_18195.ae_exists_time_forall_ge_mem_interiorCube`:
  **Lemma 3**: for every initial distribution `ν` on `[0, 1]^V`, almost
  surely under `asyncBestResponseLaw`, there exists a finite time `T` such that `Z(t) ∈ [0, 1)^V`
  for all `t ≥ T`.
* `Papers.arxiv_2506_18195.maxScaledInvSlack`,
  `Papers.arxiv_2506_18195.maxScaledInvSlack_antitone_of_isValidAsyncStep`,
  `Papers.arxiv_2506_18195.apriori_upper_bound_of_interior_steps`,
  `Papers.arxiv_2506_18195.invariantCompactBox`:
  monotonicity of `M(t) = max_j π_j σ_j^2 / (1 - Z_j(t))` on `[0, 1)^V` and the a-priori upper
  bound `Z_j(t) ≤ 1 - π_j σ_j^2 / M(T)` (`\eqref{apriori-bound}`).
* `Papers.arxiv_2506_18195.commonCost_sub_update_interiorBestResponse_ge`,
  `Papers.arxiv_2506_18195.ae_tendsto_paretoSet_asyncBestResponse`:
  quadratic Lyapunov drop of `V(Z(t))` on `invariantCompactBox` and **Theorem 3**: for every
  initial distribution `ν` on `[0, 1]^V`, almost surely
  under `asyncBestResponseLaw`, `Z(t)` converges to the internal Nash / Pareto set `Z*`.

## Source correspondence

* Section 5 (`\label{sec:dynam}`, lines 756–795): `stubbornIndicator`, `stubbornIndicatorKernel`,
  `ae_exists_time_forall_ge_mem_interiorCube` (Lemma 3).
* Section 5 (`\label{sec:dynam}`, lines 800–833): `maxScaledInvSlack`,
  `apriori_upper_bound_of_interior_steps` (`\eqref{apriori-bound}`),
  `ae_tendsto_paretoSet_asyncBestResponse` (Theorem 3).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2506_18195

/-! ### 1. Lumped stubborn-indicator Markov chain `Q(t)` and Lemma 3 -/

section Lemma3

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- Binary stubbornness indicator `q_i(z) = 1_{z_i = 1}` (`Q_i(t) = ⌊Z_i(t)⌋`, line 762). -/
noncomputable def stubbornIndicator (z : SelfConfProfile V) : V → Bool :=
  fun i ↦ decide (z.1 i = 1)

omit [Fintype V] [DecidableEq V] [Nontrivial V] in
theorem stubbornIndicator_eq_false_iff (z : SelfConfProfile V) :
    stubbornIndicator z = (fun _ : V ↦ false) ↔ z.1 ∈ interiorCube V := by
  rw [mem_interiorCube_iff]
  constructor
  · intro h i
    have hi : decide (z.1 i = 1) = false := congrFun h i
    simp only [decide_eq_false_iff_not] at hi
    exact ⟨(mem_selfConfCube_iff.mp z.2 i).1,
      lt_of_le_of_ne (mem_selfConfCube_iff.mp z.2 i).2 hi⟩
  · intro h
    ext i
    simp only [stubbornIndicator, decide_eq_false_iff_not]
    exact (h i).2.ne

omit [Fintype V] [DecidableEq V] [Nontrivial V] in
private lemma measurable_stubbornIndicator :
    Measurable (stubbornIndicator (V := V)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have heq : (fun z : SelfConfProfile V ↦ stubbornIndicator z i) =
      fun z ↦ if z.1 i = 1 then true else false := funext fun z ↦ by
    simp [stubbornIndicator]
  have hpre : {z : SelfConfProfile V | z.1 i = 1} =
      ((fun f : V → ℝ ↦ f i) ∘ Subtype.val) ⁻¹' {(1 : ℝ)} := rfl
  rw [heq]
  refine measurable_const.ite ?_ measurable_const
  rw [hpre]
  exact ((measurable_pi_apply i).comp measurable_subtype_coe) (measurableSet_singleton (1 : ℝ))

private def repProfileOfIndicator (q : V → Bool) : SelfConfProfile V :=
  ⟨fun i ↦ if q i then 1 else 0, mem_selfConfCube_iff.mpr fun i ↦ by
    cases q i <;> simp⟩

omit [Fintype V] [DecidableEq V] [Nontrivial V] in
private lemma stubbornIndicator_repProfile (q : V → Bool) :
    stubbornIndicator (repProfileOfIndicator q) = q := by
  ext i
  cases h : q i <;> simp [stubbornIndicator, repProfileOfIndicator, h]

/-- Induced Markov transition kernel on `{0, 1}^V` for the stubborn-agent indicator process
`Q(t) = q(Z(t))` (line 787). -/
noncomputable def stubbornIndicatorKernel
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (σSq : V → ℝ) :
    Kernel (V → Bool) (V → Bool) where
  toFun q := (asyncBestResponseKernel hSto hIrr hAp σSq (repProfileOfIndicator q)).map
    stubbornIndicator
  measurable' := Measurable.of_discrete

private instance isMarkovKernel_stubbornIndicatorKernel
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V)
    (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic) (σSq : V → ℝ) :
    IsMarkovKernel (stubbornIndicatorKernel hSto hIrr hAp σSq) := by
  refine ⟨fun q ↦ ⟨?_⟩⟩
  change ((asyncBestResponseKernel hSto hIrr hAp σSq (repProfileOfIndicator q)).map
    stubbornIndicator) Set.univ = 1
  rw [Measure.map_apply measurable_stubbornIndicator MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

private lemma bestResponseSet_eq_of_otherStubbornSet_eq_aux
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

private lemma map_asyncBestResponseKernel_stubbornIndicator
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V)
    (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)
    (z : SelfConfProfile V) :
    (asyncBestResponseKernel hSto hIrr hAp σSq z).map stubbornIndicator =
      stubbornIndicatorKernel hSto hIrr hAp σSq (stubbornIndicator z) := by
  classical
  let z₀ := repProfileOfIndicator (stubbornIndicator z)
  have hOeq : ∀ k : V, otherStubbornSet z.1 k = otherStubbornSet z₀.1 k := fun k ↦ by
    ext j
    simp only [mem_otherStubbornSet_iff, z₀, repProfileOfIndicator, stubbornIndicator]
    by_cases hjk : j = k
    · simp [hjk]
    · by_cases hzj : z.1 j = 1 <;> simp [hjk, hzj]
  have hm1 : Measurable (fun a : ℝ ↦ decide (max (0 : ℝ) (min 1 a) = 1)) := by
    have heq : (fun a : ℝ ↦ decide (max (0 : ℝ) (min 1 a) = 1)) =
        fun a ↦ if max (0 : ℝ) (min 1 a) = 1 then true else false := funext fun a ↦ by
      simp
    rw [heq]
    exact measurable_const.ite
      ((measurable_const.max (measurable_const.min measurable_id)) (measurableSet_singleton 1))
      measurable_const
  have haction_eq : ∀ k : V,
      (bestResponseActionMeasure P σSq z.1 k).map (fun a ↦ decide (max 0 (min 1 a) = 1)) =
        (bestResponseActionMeasure P σSq z₀.1 k).map (fun a ↦ decide (max 0 (min 1 a) = 1)) := by
    intro k
    rw [bestResponseActionMeasure_def, bestResponseActionMeasure_def]
    by_cases hSe : otherStubbornSet z.1 k = ∅
    · have hSe0 : otherStubbornSet z₀.1 k = ∅ := hOeq k ▸ hSe
      rw [ite_eq_left hSe, ite_eq_left hSe0, Measure.map_dirac' hm1, Measure.map_dirac' hm1]
      have hlt1 := (interiorBestResponse_mem_Ico hSto hIrr hσ z.2 hSe).2
      have hlt2 := (interiorBestResponse_mem_Ico hSto hIrr hσ z₀.2 hSe0).2
      have hge1 := (interiorBestResponse_mem_Ico hSto hIrr hσ z.2 hSe).1
      have hge2 := (interiorBestResponse_mem_Ico hSto hIrr hσ z₀.2 hSe0).1
      simp [min_eq_right hlt1.le, max_eq_right hge1, hlt1.ne,
        min_eq_right hlt2.le, max_eq_right hge2, hlt2.ne]
    · have hSe0 : otherStubbornSet z₀.1 k ≠ ∅ := by rwa [← hOeq k]
      rw [ite_eq_right hSe, ite_eq_right hSe0,
        bestResponseSet_eq_of_otherStubbornSet_eq_aux hSto hIrr hAp σSq k (hOeq k)
          (Set.nonempty_iff_ne_empty.mpr hSe)]
  ext S hS
  change ((asyncBestResponseKernel hSto hIrr hAp σSq z).map stubbornIndicator) S =
    ((asyncBestResponseKernel hSto hIrr hAp σSq z₀).map stubbornIndicator) S
  rw [Measure.map_apply measurable_stubbornIndicator hS,
    Measure.map_apply measurable_stubbornIndicator hS]
  change (((Fintype.card V : ℝ≥0∞)⁻¹) •
      Measure.sum fun k : V ↦ (bestResponseActionMeasure P σSq z.1 k).map (updateProfile z k))
      (stubbornIndicator ⁻¹' S) =
    (((Fintype.card V : ℝ≥0∞)⁻¹) •
      Measure.sum fun k : V ↦ (bestResponseActionMeasure P σSq z₀.1 k).map (updateProfile z₀ k))
      (stubbornIndicator ⁻¹' S)
  simp only [smul_apply, Measure.sum_apply _ (measurable_stubbornIndicator hS), tsum_fintype,
    smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomp : ∀ w : SelfConfProfile V,
      ((bestResponseActionMeasure P σSq w.1 k).map (updateProfile w k))
        (stubbornIndicator ⁻¹' S) =
      ((bestResponseActionMeasure P σSq w.1 k).map (fun a ↦ decide (max 0 (min 1 a) = 1)))
        {b : Bool | Function.update (stubbornIndicator w) k b ∈ S} := fun w ↦ by
    have hm_upd : Measurable (updateProfile w k) :=
      (measurable_updateProfile k).comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hm_upd (measurable_stubbornIndicator hS),
      Measure.map_apply hm1 MeasurableSet.of_discrete]
    congr 1
    ext a
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hupd : stubbornIndicator (updateProfile w k a) =
        Function.update (stubbornIndicator w) k (decide (max 0 (min 1 a) = 1)) := by
      ext j
      rw [stubbornIndicator, updateProfile_apply]
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj, stubbornIndicator]
    rw [hupd]
  rw [hcomp z, hcomp z₀, haction_eq k, stubbornIndicator_repProfile]

private lemma stubbornIndicatorKernel_reaches_allFalse
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V)
    (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) :
    ∀ q₀ : V → Bool, ∃ m : ℕ,
      0 < ((stubbornIndicatorKernel hSto hIrr hAp σSq ^ m) q₀) {(fun _ : V ↦ false)} := by
  classical
  let κ := stubbornIndicatorKernel hSto hIrr hAp σSq
  have hstep : ∀ (q : V → Bool) (k : V),
      (∀ j : V, q j = true → j ≠ k → σSq j ≤ σSq k) →
      ((Fintype.card V : ℝ≥0∞)⁻¹) ≤ κ q {Function.update q k false} := fun q k hmax ↦ by
    let z := repProfileOfIndicator q
    have hOmax : ∀ j ∈ otherStubbornSet z.1 k, σSq j ≤ σSq k := fun j hj ↦ by
      have hqj : q j = true := by
        have h1 : z.1 j = 1 := hj.2
        cases h : q j <;> simp [z, repProfileOfIndicator, h] at h1 ⊢
      exact hmax j hqj hj.1
    have hIco := bestResponseActionMeasure_apply_Ico_eq_one_of_le hSto hIrr hAp hσ z.2 k hOmax
    have hpre_m : MeasurableSet
        (stubbornIndicator ⁻¹' ({Function.update q k false} : Set (V → Bool))) :=
      measurable_stubbornIndicator (measurableSet_singleton _)
    change ((Fintype.card V : ℝ≥0∞)⁻¹) ≤
      ((asyncBestResponseKernel hSto hIrr hAp σSq z).map stubbornIndicator)
        {Function.update q k false}
    rw [Measure.map_apply measurable_stubbornIndicator (measurableSet_singleton _)]
    change ((Fintype.card V : ℝ≥0∞)⁻¹) ≤
      (((Fintype.card V : ℝ≥0∞)⁻¹) •
        Measure.sum fun i : V ↦ (bestResponseActionMeasure P σSq z.1 i).map (updateProfile z i))
        (stubbornIndicator ⁻¹' {Function.update q k false})
    rw [smul_apply, Measure.sum_apply _ hpre_m, tsum_fintype, smul_eq_mul]
    have hk_le : ((bestResponseActionMeasure P σSq z.1 k).map (updateProfile z k))
        (stubbornIndicator ⁻¹' {Function.update q k false}) ≤
        ∑ i : V, ((bestResponseActionMeasure P σSq z.1 i).map (updateProfile z i))
          (stubbornIndicator ⁻¹' {Function.update q k false}) :=
      Finset.single_le_sum
        (f := fun i : V ↦ ((bestResponseActionMeasure P σSq z.1 i).map (updateProfile z i))
          (stubbornIndicator ⁻¹' {Function.update q k false}))
        (fun _ _ ↦ bot_le) (Finset.mem_univ k)
    have hk_eq : ((bestResponseActionMeasure P σSq z.1 k).map (updateProfile z k))
        (stubbornIndicator ⁻¹' {Function.update q k false}) = 1 := by
      have hm_upd : Measurable (updateProfile z k) :=
        (measurable_updateProfile k).comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hm_upd hpre_m]
      have hsub : Set.Ico (0 : ℝ) 1 ⊆
          updateProfile z k ⁻¹' (stubbornIndicator ⁻¹' {Function.update q k false}) := by
        intro a ha
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        ext j
        rw [stubbornIndicator, updateProfile_apply]
        by_cases hj : j = k
        · subst hj
          simp [min_eq_right ha.2.le, max_eq_right ha.1, ha.2.ne]
        · have hqj : stubbornIndicator z j = q j := congrFun (stubbornIndicator_repProfile q) j
          rw [stubbornIndicator] at hqj
          simp only [Function.update_of_ne hj] at hqj ⊢
          exact hqj
      exact le_antisymm prob_le_one (hIco ▸ measure_mono hsub)
    rw [hk_eq] at hk_le
    simpa [mul_one] using mul_le_mul_of_nonneg_left hk_le
  have hind : ∀ (c : ℕ) (q : V → Bool),
      (Finset.univ.filter (fun j : V ↦ q j = true)).card = c →
      ∃ m : ℕ, 0 < ((κ ^ m) q) {(fun _ : V ↦ false)} := fun c ↦ by
    induction c with
    | zero =>
      intro q hc
      have hq : q = fun _ : V ↦ false := by
        ext j
        have hnot : j ∉ Finset.univ.filter (fun i : V ↦ q i = true) := by
          rw [Finset.card_eq_zero.mp hc]; exact Finset.notMem_empty j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hnot
        exact hnot
      subst hq
      refine ⟨0, ?_⟩
      rw [pow_zero, Kernel.one_def, Kernel.id_apply,
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl, Pi.one_apply]
      exact zero_lt_one
    | succ c ih =>
      intro q hc
      let S := Finset.univ.filter (fun j : V ↦ q j = true)
      have hSne : S.Nonempty := Finset.card_pos.mp (hc ▸ Nat.succ_pos c)
      obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image S σSq hSne
      let q' := Function.update q k false
      have hc' : (Finset.univ.filter (fun j : V ↦ q' j = true)).card = c := by
        have hfilt : Finset.univ.filter (fun j : V ↦ q' j = true) = S.erase k := by
          ext j
          simp only [q', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hjk : j = k <;> simp [hjk]
        rw [hfilt, Finset.card_erase_of_mem hkS, hc, Nat.add_sub_cancel]
      obtain ⟨m, hm⟩ := ih q' hc'
      refine ⟨m + 1, ?_⟩
      rw [pow_succ]
      change 0 < (((κ ^ m) ∘ₖ κ) q) {(fun _ : V ↦ false)}
      rw [Kernel.comp_apply,
        Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _)]
      have hpos1 : 0 < κ q {q'} := by
        refine lt_of_lt_of_le ?_
          (hstep q k fun j hqj _ ↦ hkmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hqj⟩))
        exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
      have hle_lint : κ q {q'} * ((κ ^ m) q') {(fun _ : V ↦ false)} ≤
          ∫⁻ y, ((κ ^ m) y) {(fun _ : V ↦ false)} ∂κ q := by
        calc κ q {q'} * ((κ ^ m) q') {(fun _ : V ↦ false)}
            = ∫⁻ _ in ({q'} : Set (V → Bool)), ((κ ^ m) q') {(fun _ : V ↦ false)} ∂κ q := by
              rw [setLIntegral_const, mul_comm]
          _ = ∫⁻ y in ({q'} : Set (V → Bool)), ((κ ^ m) y) {(fun _ : V ↦ false)} ∂κ q :=
              setLIntegral_congr_fun (measurableSet_singleton _) fun y hy ↦ by
                rw [Set.mem_singleton_iff.mp hy]
          _ ≤ ∫⁻ y, ((κ ^ m) y) {(fun _ : V ↦ false)} ∂κ q := setLIntegral_le_lintegral _ _
      exact lt_of_lt_of_le (ENNReal.mul_pos hpos1.ne' hm.ne') hle_lint
  exact fun q₀ ↦ hind _ q₀ rfl

/-- **Lemma 3**: For every initial distribution `ν` on `[0, 1]^V`,
almost surely under `asyncBestResponseLaw`, there exists a finite time `T` such that
`Z(t) ∈ [0, 1)^V` for all `t ≥ T` (`\eqref{Z<1}`). -/
theorem ae_exists_time_forall_ge_mem_interiorCube
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)
    (ν : Measure (SelfConfProfile V)) [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂asyncBestResponseLaw hSto hIrr hAp σSq ν,
      ∃ T : ℕ, ∀ t ≥ T, (ω t).1 ∈ interiorCube V := by
  let η := asyncBestResponseKernel hSto hIrr hAp σSq
  let κ := stubbornIndicatorKernel hSto hIrr hAp σSq
  let law := asyncBestResponseLaw hSto hIrr hAp σSq ν
  have hlump : law.map (fun ω n ↦ stubbornIndicator (ω n)) =
      TauCeti.Probability.markovChainLaw (ν.map stubbornIndicator) κ :=
    Measure.markovChainLaw_map_comp ν η κ measurable_stubbornIndicator
      (map_asyncBestResponseKernel_stubbornIndicator hSto hIrr hAp hσ)
  have hhit_q := κ.ae_hittingAfter_ne_top_of_finite (measurableSet_singleton (fun _ : V ↦ false))
    (stubbornIndicatorKernel_reaches_allFalse hSto hIrr hAp hσ) (ν.map stubbornIndicator)
  have hm_hit : MeasurableSet
      {w : ℕ → (V → Bool) | hittingAfter (fun n w ↦ w n) {(fun _ : V ↦ false)} 0 w ≠ ⊤} := by
    convert MeasurableSet.iUnion (fun n : ℕ ↦
      (measurableSet_singleton (fun _ : V ↦ false)).preimage (measurable_pi_apply n)) using 1
    ext w; simp [hittingAfter_eq_top_iff]
  have hhit_z : ∀ᵐ ω ∂law,
      hittingAfter (fun n w ↦ w n) {(fun _ : V ↦ false)} 0
        (fun n ↦ stubbornIndicator (ω n)) ≠ ⊤ := by
    rw [ae_iff] at hhit_q ⊢
    have hma : (law.map (fun ω n ↦ stubbornIndicator (ω n)))
        {w : ℕ → (V → Bool) | hittingAfter (fun n w ↦ w n) {(fun _ : V ↦ false)} 0 w ≠ ⊤}ᶜ =
        law ((fun ω n ↦ stubbornIndicator (ω n)) ⁻¹'
          {w : ℕ → (V → Bool) | hittingAfter (fun n w ↦ w n) {(fun _ : V ↦ false)} 0 w ≠ ⊤}ᶜ) :=
      Measure.map_apply
        (measurable_pi_iff.mpr fun n ↦ measurable_stubbornIndicator.comp (measurable_pi_apply n))
        hm_hit.compl
    have hpre : {ω : ℕ → SelfConfProfile V |
        ¬ hittingAfter (fun n w ↦ w n) {(fun _ : V ↦ false)} 0
          (fun n ↦ stubbornIndicator (ω n)) ≠ ⊤} =
        (fun ω n ↦ stubbornIndicator (ω n)) ⁻¹'
          {w : ℕ → (V → Bool) |
            hittingAfter (fun n w ↦ w n) {(fun _ : V ↦ false)} 0 w ≠ ⊤}ᶜ := rfl
    rw [hpre, ← hma, hlump]
    exact hhit_q
  filter_upwards [hhit_z, ae_forall_isValidAsyncStep hSto hIrr hAp hσ ν] with ω hhit hvalid
  have hex : ∃ T : ℕ, stubbornIndicator (ω T) = fun _ : V ↦ false := by
    simpa [hittingAfter_eq_top_iff] using hhit
  obtain ⟨T, hT⟩ := hex
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero =>
    simpa using (stubbornIndicator_eq_false_iff (ω T)).mp hT
  | succ k ih =>
    rw [← add_assoc]
    exact interiorCube_invariant_of_isValidAsyncStep hSto hIrr hσ (ih (by omega)) (hvalid (T + k))

end Lemma3

/-! ### 2. Monotonicity of `M(t)` and a-priori upper bound (`\eqref{apriori-bound}`) -/

section AprioriBound

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Maximal scaled inverse slack `M(z) = max_{j ∈ V} π_j σ_j^2 / (1 - z_j)` (line 808). -/
noncomputable def maxScaledInvSlack (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : V ↦ centralityVec P j * σSq j / (1 - z j)

theorem le_maxScaledInvSlack (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) (j : V) :
    centralityVec P j * σSq j / (1 - z j) ≤ maxScaledInvSlack P σSq z :=
  Finset.le_sup' (fun i : V ↦ centralityVec P i * σSq i / (1 - z i)) (Finset.mem_univ j)

theorem maxScaledInvSlack_pos {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V)
    (hIrr : P.IsIrreducible) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)
    {z : V → ℝ} (hz : z ∈ interiorCube V) :
    0 < maxScaledInvSlack P σSq z := by
  obtain ⟨j₀⟩ := ‹Nonempty V›
  have h1z : 0 < 1 - z j₀ := sub_pos.mpr (mem_interiorCube_iff.mp hz j₀).2
  exact lt_of_lt_of_le
    (div_pos (mul_pos (centralityVec_pos hSto hIrr j₀) (hσ j₀)) h1z)
    (le_maxScaledInvSlack P σSq z j₀)

theorem scaledInvSlack_interiorBestResponse_le [Nontrivial V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) {z : V → ℝ} (hz : z ∈ interiorCube V) (k : V) :
    centralityVec P k * σSq k / (1 - interiorBestResponse P σSq z k) ≤
      maxScaledInvSlack P σSq z := by
  have hπk : 0 < centralityVec P k := centralityVec_pos hSto hIrr k
  have hσk : 0 < σSq k := hσ k
  have hA_pos : 0 < otherAggSum P z k := by
    rw [otherAggSum_def]
    obtain ⟨j₀, hj₀⟩ := exists_ne k
    have hmem : j₀ ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ j₀⟩
    exact Finset.sum_pos'
      (fun j _ ↦ div_nonneg (centralityVec_pos hSto hIrr j).le
        (sub_nonneg.mpr (mem_interiorCube_iff.mp hz j).2.le))
      ⟨j₀, hmem, div_pos (centralityVec_pos hSto hIrr j₀)
        (sub_pos.mpr (mem_interiorCube_iff.mp hz j₀).2)⟩
  have hB_le : otherAggSqSum P σSq z k ≤ otherAggSum P z k * maxScaledInvSlack P σSq z := by
    rw [otherAggSqSum_def, otherAggSum_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1j : 0 < 1 - z j := sub_pos.mpr (mem_interiorCube_iff.mp hz j).2
    have hmj := le_maxScaledInvSlack P σSq z j
    calc (centralityVec P j) ^ 2 * σSq j / (1 - z j) ^ 2
        = (centralityVec P j / (1 - z j)) * (centralityVec P j * σSq j / (1 - z j)) := by
          field_simp [h1j.ne']
      _ ≤ (centralityVec P j / (1 - z j)) * maxScaledInvSlack P σSq z :=
          mul_le_mul_of_nonneg_left hmj
            (div_nonneg (centralityVec_pos hSto hIrr j).le h1j.le)
  have h1k_pos : 0 < 1 - z k := sub_pos.mpr (mem_interiorCube_iff.mp hz k).2
  have h1k_le1 : 1 - z k ≤ 1 := by linarith [(mem_interiorCube_iff.mp hz k).1]
  have hbase : centralityVec P k * σSq k ≤ maxScaledInvSlack P σSq z := by
    calc centralityVec P k * σSq k
        = centralityVec P k * σSq k / 1 := (div_one _).symm
      _ ≤ centralityVec P k * σSq k / (1 - z k) :=
          div_le_div_of_nonneg_left (mul_pos hπk hσk).le h1k_pos h1k_le1
      _ ≤ maxScaledInvSlack P σSq z := le_maxScaledInvSlack P σSq z k
  rw [interiorBestResponse_def]
  by_cases hle0 : 1 - otherAggSum P z k * centralityVec P k * σSq k / otherAggSqSum P σSq z k ≤ 0
  · rw [max_eq_left hle0, sub_zero, div_one]
    exact hbase
  · push Not at hle0
    rw [max_eq_right hle0.le]
    have hsub : 1 - (1 - otherAggSum P z k * centralityVec P k * σSq k / otherAggSqSum P σSq z k) =
        otherAggSum P z k * centralityVec P k * σSq k / otherAggSqSum P σSq z k := by ring
    rw [hsub, div_div_eq_mul_div, mul_comm (centralityVec P k * σSq k),
      mul_assoc (otherAggSum P z k), mul_div_mul_right _ _ (mul_pos hπk hσk).ne']
    exact (div_le_iff₀ hA_pos).mpr (by simpa [mul_comm] using hB_le)

theorem maxScaledInvSlack_antitone_of_isValidAsyncStep [Nontrivial V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) {z z' : SelfConfProfile V}
    (hz : z.1 ∈ interiorCube V) (hstep : IsValidAsyncStep P σSq z z') :
    maxScaledInvSlack P σSq z'.1 ≤ maxScaledInvSlack P σSq z.1 := by
  rcases hstep with ⟨k, a, ha, hz'⟩
  have hSe : otherStubbornSet z.1 k = ∅ := by
    ext j; rw [mem_otherStubbornSet_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, h1⟩
    exact (mem_interiorCube_iff.mp hz j).2.ne h1
  rw [(bestResponseSet_eq_singleton_of_otherStubbornSet_eq_empty hSto hIrr hσ z.2 k hSe).1,
    Set.mem_singleton_iff] at ha
  subst ha
  refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
  rw [hz']
  by_cases hjk : j = k
  · subst hjk
    simpa using scaledInvSlack_interiorBestResponse_le hSto hIrr hσ hz j
  · simpa [hjk] using le_maxScaledInvSlack P σSq z.1 j

/-- **A-priori upper bound (`\eqref{apriori-bound}`)**: once `z(t)` enters `[0, 1)^V` at time `T`
and follows valid asynchronous best-response steps, `z_j(t) ≤ 1 - π_j σ_j^2 / M(z(T))` for all
`j ∈ V` and `t ≥ T`. -/
theorem apriori_upper_bound_of_interior_steps [Nontrivial V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) {z : ℕ → SelfConfProfile V} {T : ℕ}
    (hT : (z T).1 ∈ interiorCube V)
    (hvalid : ∀ t ≥ T, IsValidAsyncStep P σSq (z t) (z (t + 1)))
    (j : V) {t : ℕ} (ht : T ≤ t) :
    (z t).1 j ≤
      1 - centralityVec P j * σSq j / maxScaledInvSlack P σSq (z T).1 := by
  have hint_and_mono : ∀ k : ℕ,
      (z (T + k)).1 ∈ interiorCube V ∧
        maxScaledInvSlack P σSq (z (T + k)).1 ≤ maxScaledInvSlack P σSq (z T).1 := by
    intro k
    induction k with
    | zero => exact ⟨hT, le_rfl⟩
    | succ k ih =>
      rw [← add_assoc]
      refine ⟨interiorCube_invariant_of_isValidAsyncStep hSto hIrr hσ ih.1
        (hvalid (T + k) (by omega)), ?_⟩
      exact (maxScaledInvSlack_antitone_of_isValidAsyncStep hSto hIrr hσ ih.1
        (hvalid (T + k) (by omega))).trans ih.2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  obtain ⟨hTk_int, hTk_le⟩ := hint_and_mono k
  have hM_pos : 0 < maxScaledInvSlack P σSq (z T).1 := maxScaledInvSlack_pos hSto hIrr hσ hT
  have h1j : 0 < 1 - (z (T + k)).1 j := sub_pos.mpr (mem_interiorCube_iff.mp hTk_int j).2
  have hdiv : centralityVec P j * σSq j / (1 - (z (T + k)).1 j) ≤
      maxScaledInvSlack P σSq (z T).1 :=
    (le_maxScaledInvSlack P σSq (z (T + k)).1 j).trans hTk_le
  have hmul :
      centralityVec P j * σSq j / maxScaledInvSlack P σSq (z T).1 ≤ 1 - (z (T + k)).1 j := by
    rw [div_le_iff₀ hM_pos]
    have hmul' := (div_le_iff₀ h1j).mp hdiv
    linarith
  linarith

/-- Closed, compact invariant box `[0, 1 - π_j σ_j^2 / M₀]^V ⊆ [0, 1)^V` induced by the
a-priori bound (`\eqref{apriori-bound}`). -/
noncomputable def invariantCompactBox (P : Matrix V V ℝ) (σSq : V → ℝ) (M₀ : ℝ) :
    Set (SelfConfProfile V) :=
  {z : SelfConfProfile V |
    ∀ j : V, 0 ≤ z.1 j ∧ z.1 j ≤ 1 - centralityVec P j * σSq j / M₀}

theorem invariantCompactBox_subset_interiorCube
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) {M₀ : ℝ} (hM₀ : 0 < M₀) :
    invariantCompactBox P σSq M₀ ⊆ {z : SelfConfProfile V | z.1 ∈ interiorCube V} := by
  intro z hz
  refine mem_interiorCube_iff.mpr fun j ↦ ⟨(hz j).1, ?_⟩
  have hpos : 0 < centralityVec P j * σSq j / M₀ :=
    div_pos (mul_pos (centralityVec_pos hSto hIrr j) (hσ j)) hM₀
  linarith [(hz j).2]

theorem isCompact_invariantCompactBox (P : Matrix V V ℝ) (σSq : V → ℝ) (M₀ : ℝ) :
    IsCompact (invariantCompactBox P σSq M₀) := by
  have hclosed_val : IsClosed (Subtype.val '' invariantCompactBox P σSq M₀) := by
    have heq : Subtype.val '' invariantCompactBox P σSq M₀ =
        Set.univ.pi fun j : V ↦ Set.Icc (0 : ℝ) (min 1 (1 - centralityVec P j * σSq j / M₀)) := by
      ext x
      simp only [Set.mem_image, invariantCompactBox, Set.mem_ofPred_eq, Set.mem_pi,
        Set.mem_univ, forall_true_left, Set.mem_Icc, le_min_iff]
      constructor
      · rintro ⟨z, hz, rfl⟩ j
        exact ⟨(hz j).1, ⟨(mem_selfConfCube_iff.mp z.2 j).2, (hz j).2⟩⟩
      · intro hx
        refine ⟨⟨x, mem_selfConfCube_iff.mpr fun j ↦ ⟨(hx j).1, (hx j).2.1⟩⟩,
          fun j ↦ ⟨(hx j).1, (hx j).2.2⟩, rfl⟩
    rw [heq]
    exact isClosed_set_pi fun _ _ ↦ isClosed_Icc
  have hcomp_cube : IsCompact (selfConfCube V) := by
    have heq : selfConfCube V = Set.univ.pi fun _ : V ↦ Set.Icc (0 : ℝ) 1 := by
      ext x
      simp only [mem_selfConfCube_iff, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
    rw [heq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub_cube : Subtype.val '' invariantCompactBox P σSq M₀ ⊆ selfConfCube V := by
    rintro _ ⟨z, _, rfl⟩; exact z.2
  have hcomp_val : IsCompact (Subtype.val '' invariantCompactBox P σSq M₀) :=
    hcomp_cube.of_isClosed_subset hclosed_val hsub_cube
  exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr hcomp_val

end AprioriBound

/-! ### 3. Quadratic Lyapunov drop and Theorem 3 -/

section Theorem3

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- Exact quadratic Lyapunov drop of `commonCost P σSq` under an interior best-response update
on `invariantCompactBox P σSq M₀`. -/
theorem commonCost_sub_update_interiorBestResponse_ge
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) {M₀ : ℝ} (hM₀ : 0 < M₀) :
    ∃ κ_drop > 0, ∀ z ∈ invariantCompactBox P σSq M₀, ∀ k : V,
      κ_drop * (z.1 k - interiorBestResponse P σSq z.1 k) ^ 2 ≤
        commonCost P σSq z.1 -
          commonCost P σSq (Function.update z.1 k (interiorBestResponse P σSq z.1 k)) := by
  let π_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j : V ↦ centralityVec P j
  let σ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j : V ↦ σSq j
  have hπ_min : 0 < π_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ centralityVec_pos hSto hIrr j
  have hσ_min : 0 < σ_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hσ j
  let Y_max : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun j : V ↦ M₀ / (centralityVec P j * σSq j)
  have hY_max_pos : 0 < Y_max := by
    obtain ⟨j₀⟩ := ‹Nontrivial V›.to_nonempty
    exact lt_of_lt_of_le (div_pos hM₀ (mul_pos (centralityVec_pos hSto hIrr j₀) (hσ j₀)))
      (Finset.le_sup' (fun j : V ↦ M₀ / (centralityVec P j * σSq j)) (Finset.mem_univ j₀))
  let κ_drop : ℝ := π_min ^ 3 * σ_min / Y_max ^ 3
  have hκ_pos : 0 < κ_drop :=
    div_pos (mul_pos (pow_pos hπ_min 3) hσ_min) (pow_pos hY_max_pos 3)
  refine ⟨κ_drop, hκ_pos, fun z hz k ↦ ?_⟩
  have hz_int : z.1 ∈ interiorCube V :=
    invariantCompactBox_subset_interiorCube hSto hIrr hσ hM₀ hz
  have hSe : otherStubbornSet z.1 k = ∅ := by
    ext j; rw [mem_otherStubbornSet_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, h1⟩
    exact (mem_interiorCube_iff.mp hz_int j).2.ne h1
  let zStar := interiorBestResponse P σSq z.1 k
  have hzStar_mem := interiorBestResponse_mem_Ico hSto hIrr hσ z.2 hSe
  let y := zToY z.1
  let t : ℝ := y k
  let tStar : ℝ := (1 - zStar)⁻¹
  have hy_pos : ∀ j : V, 0 < y j := fun j ↦
    inv_pos.mpr (sub_pos.mpr (mem_interiorCube_iff.mp hz_int j).2)
  have hy_ge1 : ∀ j : V, 1 ≤ y j := fun j ↦ by
    have h1j : 0 < 1 - z.1 j := sub_pos.mpr (mem_interiorCube_iff.mp hz_int j).2
    have hle1 : 1 - z.1 j ≤ 1 := by linarith [(mem_interiorCube_iff.mp hz_int j).1]
    exact one_le_inv₀ h1j |>.mpr hle1
  have hy_le_Y : ∀ j : V, y j ≤ Y_max := fun j ↦ by
    have hpos_j : 0 < centralityVec P j * σSq j / M₀ :=
      div_pos (mul_pos (centralityVec_pos hSto hIrr j) (hσ j)) hM₀
    have h1j_ge : centralityVec P j * σSq j / M₀ ≤ 1 - z.1 j := by linarith [(hz j).2]
    have hinv_le : y j ≤ (centralityVec P j * σSq j / M₀)⁻¹ :=
      inv_anti₀ hpos_j h1j_ge
    rw [inv_div] at hinv_le
    exact hinv_le.trans
      (Finset.le_sup' (fun i : V ↦ M₀ / (centralityVec P i * σSq i)) (Finset.mem_univ j))
  have htStar_pos : 0 < tStar := inv_pos.mpr (sub_pos.mpr hzStar_mem.2)
  have htStar_ge1 : 1 ≤ tStar :=
    one_le_inv₀ (sub_pos.mpr hzStar_mem.2) |>.mpr (by linarith [hzStar_mem.1])
  have htStar_le_Y : tStar ≤ Y_max := by
    have hscaled := scaledInvSlack_interiorBestResponse_le hSto hIrr hσ hz_int k
    have hM_le : maxScaledInvSlack P σSq z.1 ≤ M₀ := by
      refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
      have hpos_j : 0 < centralityVec P j * σSq j / M₀ :=
        div_pos (mul_pos (centralityVec_pos hSto hIrr j) (hσ j)) hM₀
      have h1j_ge : centralityVec P j * σSq j / M₀ ≤ 1 - z.1 j := by linarith [(hz j).2]
      calc centralityVec P j * σSq j / (1 - z.1 j)
          ≤ centralityVec P j * σSq j / (centralityVec P j * σSq j / M₀) :=
            div_le_div_of_nonneg_left (mul_pos (centralityVec_pos hSto hIrr j) (hσ j)).le
              hpos_j h1j_ge
        _ = M₀ := by
            have hne : centralityVec P j * σSq j ≠ 0 :=
              (mul_pos (centralityVec_pos hSto hIrr j) (hσ j)).ne'
            rw [div_div_eq_mul_div, mul_comm (centralityVec P j * σSq j)]
            exact mul_div_cancel_right₀ M₀ hne
    have hmul : centralityVec P k * σSq k * tStar ≤ M₀ := by
      have h1 : centralityVec P k * σSq k / (1 - zStar) ≤ M₀ := hscaled.trans hM_le
      simpa [tStar, div_eq_mul_inv] using h1
    have hπσ_pos : 0 < centralityVec P k * σSq k :=
      mul_pos (centralityVec_pos hSto hIrr k) (hσ k)
    have hle_div : tStar ≤ M₀ / (centralityVec P k * σSq k) := by
      rw [le_div_iff₀ hπσ_pos]; linarith
    exact hle_div.trans
      (Finset.le_sup' (fun i : V ↦ M₀ / (centralityVec P i * σSq i)) (Finset.mem_univ k))
  have hy_upd : zToY (Function.update z.1 k zStar) = Function.update y k tStar := by
    ext j; by_cases hjk : j = k <;> simp [zToY_def, y, tStar, hjk]
  have hy_self : Function.update y k t = y := Function.update_eq_self k y
  rw [commonCost_eq_commonCostY, commonCost_eq_commonCostY, hy_upd]
  change κ_drop * (z.1 k - zStar) ^ 2 ≤
    commonCostY P σSq y - commonCostY P σSq (Function.update y k tStar)
  conv_rhs => arg 1; rw [← hy_self]
  rw [commonCostY_update_eq, commonCostY_update_eq]
  let c : ℝ := centralityVec P k
  let s : ℝ := σSq k
  let A : ℝ := otherAggSumY P y k
  let B : ℝ := otherAggSqSumY P σSq y k
  have hc_pos : 0 < c := centralityVec_pos hSto hIrr k
  have hs_pos : 0 < s := hσ k
  have hA_pos : 0 < A := by
    dsimp only [A]
    rw [otherAggSumY_def]
    obtain ⟨j₀, hj₀⟩ := exists_ne k
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (centralityVec_pos hSto hIrr j).le (hy_pos j).le)
      ⟨j₀, Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ j₀⟩,
        mul_pos (centralityVec_pos hSto hIrr j₀) (hy_pos j₀)⟩
  have hD_pos : 0 < c * t + A := add_pos (mul_pos hc_pos (hy_pos k)) hA_pos
  have hDs_pos : 0 < c * tStar + A := add_pos (mul_pos hc_pos htStar_pos) hA_pos
  have hfirst_nonneg :
      0 ≤ c * (t - tStar) * (A * c * s * tStar - B) * (c * t + c * tStar + 2 * A) := by
    have hA_eq : A = otherAggSum P z.1 k := (otherAggSum_eq_otherAggSumY P z.1 k).symm
    have hB_eq : B = otherAggSqSum P σSq z.1 k := (otherAggSqSum_eq_otherAggSqSumY P σSq z.1 k).symm
    by_cases hbr : 1 ≤ B / (A * c * s)
    · have htStar_val : tStar = B / (A * c * s) := by
        have h1 : 1 - zStar = A * c * s / B := by
          have hacs_pos : 0 < A * c * s := mul_pos (mul_pos hA_pos hc_pos) hs_pos
          have hB_ge : A * c * s ≤ B := by
            simpa [one_mul] using (le_div_iff₀ hacs_pos).mp hbr
          have hB_pos' : 0 < B := lt_of_lt_of_le hacs_pos hB_ge
          have hge0 : 0 ≤ 1 - A * c * s / B := by
            have hle1 : A * c * s / B ≤ 1 := (div_le_one hB_pos').mpr hB_ge
            linarith
          have hzStar_eq : zStar = 1 - A * c * s / B := by
            dsimp [zStar]
            rw [interiorBestResponse_def, ← hA_eq, ← hB_eq, max_eq_right hge0]
          rw [hzStar_eq]; ring
        simp only [tStar, h1, inv_div]
      have hzero : A * c * s * tStar - B = 0 := by
        rw [htStar_val]
        have hne : A * c * s ≠ 0 := (mul_pos (mul_pos hA_pos hc_pos) hs_pos).ne'
        calc A * c * s * (B / (A * c * s)) - B = B - B := by rw [mul_div_cancel₀ _ hne]
          _ = 0 := sub_self B
      rw [hzero, mul_zero, zero_mul]
    · push Not at hbr
      have hlt_acs : B < A * c * s := (div_lt_one (mul_pos (mul_pos hA_pos hc_pos) hs_pos)).mp hbr
      have hzStar_eq : zStar = 0 := by
        dsimp [zStar]
        rw [interiorBestResponse_def, ← hA_eq, ← hB_eq, max_eq_left]
        have hB_pos' : 0 < B := by
          dsimp only [B]
          rw [otherAggSqSumY_def]
          obtain ⟨j₀, hj₀⟩ := exists_ne k
          exact Finset.sum_pos'
            (fun j _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (hσ j).le) (sq_nonneg _))
            ⟨j₀, Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ j₀⟩,
              mul_pos (mul_pos (sq_pos_of_pos (centralityVec_pos hSto hIrr j₀)) (hσ j₀))
                (sq_pos_of_pos (hy_pos j₀))⟩
        have hgt1 : 1 ≤ A * c * s / B := (one_le_div hB_pos').mpr hlt_acs.le
        have hgt1' : 1 ≤ otherAggSum P z.1 k * centralityVec P k * σSq k /
            otherAggSqSum P σSq z.1 k := by
          rw [← hA_eq, ← hB_eq]; exact hgt1
        linarith
      have htStar_val : tStar = 1 := by simp [tStar, hzStar_eq]
      rw [htStar_val]
      have ht_ge1 : 0 ≤ t - 1 := sub_nonneg.mpr (hy_ge1 k)
      have hterm2 : 0 ≤ A * c * s * 1 - B := by linarith
      have hterm3 : 0 ≤ c * t + c * 1 + 2 * A := by linarith [mul_pos hc_pos (hy_pos k)]
      exact mul_nonneg (mul_nonneg (mul_nonneg hc_pos.le ht_ge1) hterm2) hterm3
  have hpoly : (c ^ 2 * s * t ^ 2 + B) * (c * tStar + A) ^ 2 -
      (c * t + A) ^ 2 * (c ^ 2 * s * tStar ^ 2 + B) =
      c * (t - tStar) * (A * c * s * tStar - B) * (c * t + c * tStar + 2 * A) +
        c ^ 2 * s * A * (c * tStar + A) * (t - tStar) ^ 2 := by ring
  have hdiff_ge : c ^ 2 * s * A / ((c * t + A) ^ 2 * (c * tStar + A)) * (t - tStar) ^ 2 ≤
      (c ^ 2 * s * t ^ 2 + B) / (c * t + A) ^ 2 -
        (c ^ 2 * s * tStar ^ 2 + B) / (c * tStar + A) ^ 2 := by
    rw [div_sub_div _ _ (pow_ne_zero 2 hD_pos.ne') (pow_ne_zero 2 hDs_pos.ne'), hpoly]
    have hsplit : (c * (t - tStar) * (A * c * s * tStar - B) * (c * t + c * tStar + 2 * A) +
        c ^ 2 * s * A * (c * tStar + A) * (t - tStar) ^ 2) /
        ((c * t + A) ^ 2 * (c * tStar + A) ^ 2) =
        c * (t - tStar) * (A * c * s * tStar - B) * (c * t + c * tStar + 2 * A) /
          ((c * t + A) ^ 2 * (c * tStar + A) ^ 2) +
        c ^ 2 * s * A / ((c * t + A) ^ 2 * (c * tStar + A)) * (t - tStar) ^ 2 := by
      field_simp [hD_pos.ne', hDs_pos.ne']
    rw [hsplit]
    exact le_add_of_nonneg_left
      (div_nonneg hfirst_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hdt_ge : (z.1 k - zStar) ^ 2 ≤ (t - tStar) ^ 2 := by
    have h1z : 0 < 1 - z.1 k := sub_pos.mpr (mem_interiorCube_iff.mp hz_int k).2
    have h1zs : 0 < 1 - zStar := sub_pos.mpr hzStar_mem.2
    have hprod_le1 : (1 - z.1 k) * (1 - zStar) ≤ 1 := by
      nlinarith [(mem_interiorCube_iff.mp hz_int k).1, hzStar_mem.1]
    have htdiff : t - tStar = (z.1 k - zStar) / ((1 - z.1 k) * (1 - zStar)) := by
      dsimp [t, y, tStar]
      rw [zToY_def]
      field_simp [h1z.ne', h1zs.ne']
      ring
    rw [htdiff, div_pow]
    exact le_div_iff₀ (sq_pos_of_pos (mul_pos h1z h1zs)) |>.mpr
      (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (mul_nonneg h1z.le h1zs.le) hprod_le1))
  have hnum_ge : π_min ^ 3 * σ_min ≤ c ^ 2 * s * A := by
    obtain ⟨j₀, hj₀⟩ := exists_ne k
    have hc_ge : π_min ≤ c :=
      Finset.inf'_le (fun j : V ↦ centralityVec P j) (Finset.mem_univ k)
    have hs_ge : σ_min ≤ s := Finset.inf'_le (fun j : V ↦ σSq j) (Finset.mem_univ k)
    have hA_ge : π_min ≤ A := by
      have hj₀_mem : j₀ ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ j₀⟩
      calc π_min
          ≤ centralityVec P j₀ :=
            Finset.inf'_le (fun j : V ↦ centralityVec P j) (Finset.mem_univ j₀)
        _ = centralityVec P j₀ * 1 := (mul_one _).symm
        _ ≤ centralityVec P j₀ * y j₀ :=
            mul_le_mul_of_nonneg_left (hy_ge1 j₀) (centralityVec_pos hSto hIrr j₀).le
        _ ≤ A := Finset.single_le_sum
            (f := fun j : V ↦ centralityVec P j * y j)
            (fun j _ ↦ mul_nonneg (centralityVec_pos hSto hIrr j).le (hy_pos j).le) hj₀_mem
    have h1 : π_min ^ 2 * σ_min ≤ c ^ 2 * s :=
      mul_le_mul (pow_le_pow_left₀ hπ_min.le hc_ge 2) hs_ge hσ_min.le (sq_nonneg c)
    calc π_min ^ 3 * σ_min
        = (π_min ^ 2 * σ_min) * π_min := by ring
      _ ≤ (c ^ 2 * s) * A :=
          mul_le_mul h1 hA_ge hπ_min.le (mul_nonneg (sq_nonneg c) hs_pos.le)
  have hden_le : (c * t + A) ^ 2 * (c * tStar + A) ≤ Y_max ^ 3 := by
    have hsum1 : ∑ j : V, centralityVec P j = 1 := sum_centralityVec hSto hIrr
    have hD1 : c * t + A ≤ Y_max := by
      have heq_sum : c * t + A = ∑ j : V, centralityVec P j * y j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]; rfl
      rw [heq_sum]
      calc ∑ j : V, centralityVec P j * y j
          ≤ ∑ j : V, centralityVec P j * Y_max := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hy_le_Y j) (centralityVec_pos hSto hIrr j).le
        _ = (∑ j : V, centralityVec P j) * Y_max := (Finset.sum_mul _ _ _).symm
        _ = Y_max := by rw [hsum1, one_mul]
    have hD2 : c * tStar + A ≤ Y_max := by
      have heq_sum : c * tStar + A =
          ∑ j : V, centralityVec P j * Function.update y k tStar j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [heq_sum]
      calc ∑ j : V, centralityVec P j * Function.update y k tStar j
          ≤ ∑ j : V, centralityVec P j * Y_max := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
              (centralityVec_pos hSto hIrr j).le
            by_cases hjk : j = k
            · subst hjk; simpa using htStar_le_Y
            · simpa [hjk] using hy_le_Y j
        _ = (∑ j : V, centralityVec P j) * Y_max := (Finset.sum_mul _ _ _).symm
        _ = Y_max := by rw [hsum1, one_mul]
    calc (c * t + A) ^ 2 * (c * tStar + A)
        ≤ Y_max ^ 2 * Y_max :=
          mul_le_mul (pow_le_pow_left₀ hD_pos.le hD1 2) hD2 hDs_pos.le (sq_nonneg Y_max)
      _ = Y_max ^ 3 := by ring
  have hcoef : κ_drop ≤ c ^ 2 * s * A / ((c * t + A) ^ 2 * (c * tStar + A)) :=
    div_le_div₀ (mul_nonneg (mul_nonneg (sq_nonneg c) hs_pos.le) hA_pos.le) hnum_ge
      (mul_pos (sq_pos_of_pos hD_pos) hDs_pos) hden_le
  calc κ_drop * (z.1 k - zStar) ^ 2
      ≤ (c ^ 2 * s * A / ((c * t + A) ^ 2 * (c * tStar + A))) * (t - tStar) ^ 2 :=
        mul_le_mul hcoef hdt_ge (sq_nonneg _)
          (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg c) hs_pos.le) hA_pos.le)
            (mul_nonneg (sq_nonneg _) hDs_pos.le))
    _ ≤ _ := hdiff_ge

private lemma continuousOn_sum_finset {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) (f : ι → α → ℝ) (S : Set α) (hf : ∀ j ∈ s, ContinuousOn (f j) S) :
    ContinuousOn (fun x ↦ ∑ j ∈ s, f j x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ j ∈ insert a s, f j x) = fun x ↦ f a x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Open upper half-box `{z : V → ℝ | ∀ j, z j < 1}`, containing `[0, 1)^V` and `Z*`. -/
private def openHalfBox (V : Type*) : Set (V → ℝ) :=
  Set.univ.pi fun _ : V ↦ Set.Iio (1 : ℝ)

omit [Fintype V] [DecidableEq V] [Nontrivial V] in
private lemma isOpen_openHalfBox [Finite V] : IsOpen (openHalfBox V) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Iio

omit [Fintype V] [DecidableEq V] [Nontrivial V] in
private lemma interiorCube_subset_openHalfBox : interiorCube V ⊆ openHalfBox V := by
  intro z hz j _
  exact (mem_interiorCube_iff.mp hz j).2

private lemma continuousOn_interiorBestResponse
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) (k : V) :
    ContinuousOn (fun z : V → ℝ ↦ interiorBestResponse P σSq z k) (openHalfBox V) := by
  have hA_cont : ContinuousOn (fun z : V → ℝ ↦ otherAggSum P z k) (openHalfBox V) := by
    simp only [otherAggSum_def]
    refine continuousOn_sum_finset _ _ _ fun j _ ↦ ContinuousOn.div continuousOn_const
      (continuousOn_const.sub (continuous_apply j).continuousOn) fun z hz ↦ ?_
    exact (sub_pos.mpr (hz j trivial)).ne'
  have hB_cont : ContinuousOn (fun z : V → ℝ ↦ otherAggSqSum P σSq z k) (openHalfBox V) := by
    simp only [otherAggSqSum_def]
    refine continuousOn_sum_finset _ _ _ fun j _ ↦ ContinuousOn.div continuousOn_const
      ((continuousOn_const.sub (continuous_apply j).continuousOn).pow 2) fun z hz ↦ ?_
    exact pow_ne_zero 2 (sub_pos.mpr (hz j trivial)).ne'
  have hB_ne : ∀ z ∈ openHalfBox V, otherAggSqSum P σSq z k ≠ 0 := fun z hz ↦ by
    rw [otherAggSqSum_def]
    obtain ⟨j₀, hj₀⟩ := exists_ne k
    exact (Finset.sum_pos'
      (fun j _ ↦ div_nonneg (mul_nonneg (sq_nonneg (centralityVec P j)) (hσ j).le)
        (sq_nonneg (1 - z j)))
      ⟨j₀, Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ j₀⟩,
        div_pos (mul_pos (sq_pos_of_pos (centralityVec_pos hSto hIrr j₀)) (hσ j₀))
          (sq_pos_of_pos (sub_pos.mpr (hz j₀ trivial)))⟩).ne'
  simp only [interiorBestResponse_def]
  exact ContinuousOn.sup continuousOn_const
    (continuousOn_const.sub
      (((hA_cont.mul continuousOn_const).mul continuousOn_const).div hB_cont hB_ne))

private lemma continuousOn_commonCost
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (σSq : V → ℝ) :
    ContinuousOn (commonCost P σSq) (openHalfBox V) := by
  have hγ_cont : ContinuousOn (gammaScale P) (openHalfBox V) := by
    have heq_γ : gammaScale P = fun z ↦ ∑ j : V, centralityVec P j / (1 - z j) :=
      funext fun z ↦ gammaScale_def P z
    rw [heq_γ]
    refine continuousOn_sum_finset _ _ _ fun j _ ↦ ContinuousOn.div continuousOn_const
      (continuousOn_const.sub (continuous_apply j).continuousOn) fun z hz ↦ ?_
    exact (sub_pos.mpr (hz j trivial)).ne'
  have hnum_cont : ContinuousOn
      (fun z : V → ℝ ↦ ∑ j : V, (centralityVec P j) ^ 2 * σSq j / (1 - z j) ^ 2)
      (openHalfBox V) := by
    refine continuousOn_sum_finset _ _ _ fun j _ ↦ ContinuousOn.div continuousOn_const
      ((continuousOn_const.sub (continuous_apply j).continuousOn).pow 2) fun z hz ↦ ?_
    exact pow_ne_zero 2 (sub_pos.mpr (hz j trivial)).ne'
  have hγ_ne : ∀ z ∈ openHalfBox V, (gammaScale P z) ^ 2 ≠ 0 := fun z hz ↦ by
    refine pow_ne_zero 2 (Finset.sum_pos'
      (fun j _ ↦ div_nonneg (centralityVec_pos hSto hIrr j).le (sub_pos.mpr (hz j trivial)).le)
      ⟨Classical.arbitrary V, Finset.mem_univ _,
        div_pos (centralityVec_pos hSto hIrr _) (sub_pos.mpr (hz _ trivial))⟩).ne'
  have heq : commonCost P σSq =
      fun z : V → ℝ ↦ (∑ j : V, (centralityVec P j) ^ 2 * σSq j / (1 - z j) ^ 2) /
        (gammaScale P z) ^ 2 := by
    ext z
    rw [commonCost_def, div_eq_mul_inv, mul_comm]
  rw [heq]
  exact hnum_cont.div (hγ_cont.pow 2) hγ_ne

private noncomputable def interiorLimitMatrix (P : Matrix V V ℝ) (z : V → ℝ) : Matrix V V ℝ :=
  Matrix.vecMulVec (fun _ ↦ 1) (socialPowerVec P z)

private lemma continuousOn_interiorLimitMatrix
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible) :
    ContinuousOn (interiorLimitMatrix P) (openHalfBox V) := by
  have hγ_cont : ContinuousOn (gammaScale P) (openHalfBox V) := by
    have heq_γ : gammaScale P = fun z ↦ ∑ j : V, centralityVec P j / (1 - z j) :=
      funext fun z ↦ gammaScale_def P z
    rw [heq_γ]
    refine continuousOn_sum_finset _ _ _ fun j _ ↦ ContinuousOn.div continuousOn_const
      (continuousOn_const.sub (continuous_apply j).continuousOn) fun z hz ↦ ?_
    exact (sub_pos.mpr (hz j trivial)).ne'
  have hγ_ne : ∀ z ∈ openHalfBox V, gammaScale P z ≠ 0 := fun z hz ↦
    (Finset.sum_pos'
      (fun j _ ↦ div_nonneg (centralityVec_pos hSto hIrr j).le (sub_pos.mpr (hz j trivial)).le)
      ⟨Classical.arbitrary V, Finset.mem_univ _,
        div_pos (centralityVec_pos hSto hIrr _) (sub_pos.mpr (hz _ trivial))⟩).ne'
  refine continuousOn_pi.mpr fun x ↦ continuousOn_pi.mpr fun j ↦ ?_
  have heq : (fun z : V → ℝ ↦ interiorLimitMatrix P z x j) =
      fun z ↦ centralityVec P j / (1 - z j) / gammaScale P z := funext fun z ↦ by
    simp only [interiorLimitMatrix, Matrix.vecMulVec_apply, one_mul, socialPowerVec_def,
      div_eq_mul_inv, mul_comm]
  rw [heq]
  exact (ContinuousOn.div continuousOn_const
    (continuousOn_const.sub (continuous_apply j).continuousOn) fun (z : V → ℝ)
      (hz : z ∈ openHalfBox V) ↦ (sub_pos.mpr (hz j trivial)).ne').div hγ_cont hγ_ne

/-- **Theorem 3**: For every initial distribution `ν` on `[0, 1]^V`,
almost surely under `asyncBestResponseLaw`, the asynchronous best-response trajectory `Z(t)`
converges to the internal Nash / Pareto set `Z*`:
1. every open neighborhood of `Z*` eventually contains `Z(t)`;
2. every cluster point of `Z(t)` belongs to `Z*`;
3. `V(Z(t)) → V_min` and `H(Z(t)) → 1 (μ^*)^T` as `t → ∞`. -/
theorem ae_tendsto_paretoSet_asyncBestResponse
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)
    (ν : Measure (SelfConfProfile V)) [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂asyncBestResponseLaw hSto hIrr hAp σSq ν,
      (∀ U : Set (V → ℝ), IsOpen U → paretoSet P σSq ⊆ U → ∀ᶠ t in atTop, (ω t).1 ∈ U) ∧
      (∀ (φ : ℕ → ℕ) (zBar : V → ℝ), StrictMono φ →
        Tendsto (fun m ↦ (ω (φ m)).1) atTop (𝓝 zBar) → zBar ∈ paretoSet P σSq) ∧
      Tendsto (fun t ↦ commonCost P σSq (ω t).1) atTop (𝓝 (minEstVariance σSq)) ∧
      Tendsto (fun t ↦ limitMatrix P (ω t).1) atTop
        (𝓝 (Matrix.vecMulVec (fun _ ↦ 1) (optWeights σSq))) := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  filter_upwards [ae_exists_time_forall_ge_mem_interiorCube hSto hIrr hAp hσ ν,
    ae_forall_isValidAsyncStep hSto hIrr hAp hσ ν,
    ae_frequently_fullActivationBlock hSto hIrr hAp hσ ν e] with ω hT_ex hvalid hblocks
  obtain ⟨T, hT_int⟩ := hT_ex
  let M₀ : ℝ := maxScaledInvSlack P σSq (ω T).1
  have hM₀_pos : 0 < M₀ := maxScaledInvSlack_pos hSto hIrr hσ (hT_int T le_rfl)
  let K : Set (SelfConfProfile V) := invariantCompactBox P σSq M₀
  have hK_comp : IsCompact K := isCompact_invariantCompactBox P σSq M₀
  have hK_sub_int : K ⊆ {z : SelfConfProfile V | z.1 ∈ interiorCube V} :=
    invariantCompactBox_subset_interiorCube hSto hIrr hσ hM₀_pos
  have hmem_K : ∀ t ≥ T, ω t ∈ K := fun t ht j ↦
    ⟨(mem_selfConfCube_iff.mp (ω t).2 j).1,
      apriori_upper_bound_of_interior_steps hSto hIrr hσ (hT_int T le_rfl)
        (fun s _ ↦ hvalid s) j ht⟩
  obtain ⟨κ_drop, hκ_pos, hdrop⟩ :=
    commonCost_sub_update_interiorBestResponse_ge hSto hIrr hσ hM₀_pos
  have hstep_det : ∀ t ≥ T, ∃ k : V,
      (ω (t + 1)).1 = Function.update (ω t).1 k (interiorBestResponse P σSq (ω t).1 k) := by
    intro t ht
    obtain ⟨k, a, ha, hupd⟩ := hvalid t
    have hSe : otherStubbornSet (ω t).1 k = ∅ := by
      ext j; rw [mem_otherStubbornSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, h1⟩
      exact (mem_interiorCube_iff.mp (hT_int t ht) j).2.ne h1
    rw [(bestResponseSet_eq_singleton_of_otherStubbornSet_eq_empty hSto hIrr hσ (ω t).2 k hSe).1,
      Set.mem_singleton_iff] at ha
    exact ⟨k, ha ▸ hupd⟩
  have hV_anti : Antitone (fun m : ℕ ↦ commonCost P σSq (ω (T + m)).1) := by
    refine antitone_nat_of_succ_le fun m ↦ ?_
    obtain ⟨k, hk_eq⟩ := hstep_det (T + m) (by omega)
    have h1 := hdrop (ω (T + m)) (hmem_K (T + m) (by omega)) k
    rw [← add_assoc, hk_eq]
    have hsq :
        0 ≤ κ_drop * ((ω (T + m)).1 k - interiorBestResponse P σSq (ω (T + m)).1 k) ^ 2 :=
      mul_nonneg hκ_pos.le (sq_nonneg _)
    linarith
  have hV_bdd : BddBelow (Set.range fun m : ℕ ↦ commonCost P σSq (ω (T + m)).1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only
    rw [commonCost_def]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (Finset.sum_nonneg fun j _ ↦ div_nonneg (mul_nonneg (sq_nonneg _) (hσ j).le) (sq_nonneg _))
  let V_inf : ℝ := ⨅ m : ℕ, commonCost P σSq (ω (T + m)).1
  have hV_tendsto : Tendsto (fun t : ℕ ↦ commonCost P σSq (ω t).1) atTop (𝓝 V_inf) := by
    rw [← tendsto_add_atTop_iff_nat T]
    have hcomm : (fun n : ℕ ↦ commonCost P σSq (ω (n + T)).1) =
        fun m : ℕ ↦ commonCost P σSq (ω (T + m)).1 := funext fun n ↦ by rw [add_comm]
    rw [hcomm]
    exact tendsto_atTop_ciInf hV_anti hV_bdd
  have hV_diff_tendsto :
      Tendsto (fun t : ℕ ↦ commonCost P σSq (ω t).1 - commonCost P σSq (ω (t + 1)).1)
        atTop (𝓝 0) := by
    simpa using hV_tendsto.sub (hV_tendsto.comp (tendsto_add_atTop_nat 1))
  have hstep_zero : ∀ j : V,
      Tendsto (fun t : ℕ ↦ |(ω (t + 1)).1 j - (ω t).1 j|) atTop (𝓝 0) := fun j ↦ by
    have hsq_tendsto : Tendsto (fun t : ℕ ↦ |(ω (t + 1)).1 j - (ω t).1 j| ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hV_diff_tendsto.div_const κ_drop)
        (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      filter_upwards [eventually_ge_atTop T] with t ht
      obtain ⟨k, hk_eq⟩ := hstep_det t ht
      have h1 := hdrop (ω t) (hmem_K t ht) k
      rw [← hk_eq] at h1
      by_cases hjk : j = k
      · subst hjk
        have habs : |(ω (t + 1)).1 j - (ω t).1 j| ^ 2 =
            ((ω t).1 j - interiorBestResponse P σSq (ω t).1 j) ^ 2 := by
          rw [sq_abs, hk_eq, Function.update_self]; ring
        rw [habs, le_div_iff₀ hκ_pos]
        linarith
      · have hzero : |(ω (t + 1)).1 j - (ω t).1 j| ^ 2 = 0 := by
          simp [hk_eq, hjk]
        rw [hzero, le_div_iff₀ hκ_pos, zero_mul]
        have hsq :
            0 ≤ κ_drop * ((ω t).1 k - interiorBestResponse P σSq (ω t).1 k) ^ 2 :=
          mul_nonneg hκ_pos.le (sq_nonneg _)
        linarith
    have heq_sqrt : (fun t : ℕ ↦ |(ω (t + 1)).1 j - (ω t).1 j|) =
        (fun x ↦ √x) ∘ fun t ↦ |(ω (t + 1)).1 j - (ω t).1 j| ^ 2 :=
      funext fun t ↦ (Real.sqrt_sq (abs_nonneg _)).symm
    rw [heq_sqrt, ← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  let s : ℕ → ℕ := fun m ↦ Classical.choose (hblocks (T + m))
  have hs_ge : ∀ m : ℕ, T + m ≤ s m := fun m ↦ (Classical.choose_spec (hblocks (T + m))).1
  have hs_block : ∀ m : ℕ, IsFullActivationBlock P σSq e ω (s m) :=
    fun m ↦ (Classical.choose_spec (hblocks (T + m))).2
  have hs_tendsto : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by dsimp only [id]; have := hs_ge m; omega) tendsto_id
  have hoffset_zero : ∀ (r : ℕ) (j : V),
      Tendsto (fun m : ℕ ↦ (ω (s m + r)).1 j - (ω (s m)).1 j) atTop (𝓝 0) := by
    intro r j
    induction r with
    | zero => simp
    | succ r ih =>
      have hsr_tendsto : Tendsto (fun m : ℕ ↦ s m + r) atTop atTop :=
        tendsto_atTop_mono (fun m ↦ Nat.le_add_right (s m) r) hs_tendsto
      have hstep_r : Tendsto (fun m : ℕ ↦ (ω (s m + r + 1)).1 j - (ω (s m + r)).1 j)
          atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr ((hstep_zero j).comp hsr_tendsto)
      have heq : (fun m : ℕ ↦ (ω (s m + (r + 1))).1 j - (ω (s m)).1 j) =
          fun m ↦ ((ω (s m + r + 1)).1 j - (ω (s m + r)).1 j) +
            ((ω (s m + r)).1 j - (ω (s m)).1 j) := funext fun m ↦ by
        rw [← add_assoc]; ring
      rw [heq]
      simpa using hstep_r.add ih
  have hV_eq_min : V_inf = minEstVariance σSq := by
    obtain ⟨z₀, hz₀_K, φ, hφ_mono, hφ_tendsto⟩ :=
      hK_comp.tendsto_subseq fun m ↦ hmem_K (s m) (by have := hs_ge m; omega)
    let zBar : V → ℝ := z₀.1
    have hzBar_int : zBar ∈ interiorCube V := hK_sub_int hz₀_K
    have hzBar_open : zBar ∈ openHalfBox V := interiorCube_subset_openHalfBox hzBar_int
    have hφ_val : Tendsto (fun m ↦ (ω (s (φ m))).1) atTop (𝓝 zBar) :=
      (continuous_subtype_val.tendsto z₀).comp hφ_tendsto
    have hφ_shift : ∀ r : ℕ, Tendsto (fun m ↦ (ω (s (φ m) + r)).1) atTop (𝓝 zBar) := fun r ↦ by
      rw [tendsto_pi_nhds] at hφ_val ⊢
      intro j
      have heq : (fun m ↦ (ω (s (φ m) + r)).1 j) =
          fun m ↦ (ω (s (φ m))).1 j + ((ω (s (φ m) + r)).1 j - (ω (s (φ m))).1 j) :=
        funext fun m ↦ by ring
      rw [heq]
      simpa using (hφ_val j).add ((hoffset_zero r j).comp hφ_mono.tendsto_atTop)
    have hzBar_br : ∀ j : V, zBar j = interiorBestResponse P σSq zBar j := fun j ↦ by
      let l : Fin (Fintype.card V) := e.symm j
      have hel : e l = j := e.apply_symm_apply j
      have hupd_m : ∀ m : ℕ,
          (ω (s (φ m) + l.1 + 1)).1 j =
            interiorBestResponse P σSq (ω (s (φ m) + l.1)).1 j := fun m ↦ by
        obtain ⟨a, ha, hupd⟩ := hs_block (φ m) l
        rw [hel] at ha hupd
        have ht_ge : T ≤ s (φ m) + l.1 := by have := hs_ge (φ m); omega
        have hSe : otherStubbornSet (ω (s (φ m) + l.1)).1 j = ∅ := by
          ext i; rw [mem_otherStubbornSet_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, h1⟩
          exact (mem_interiorCube_iff.mp (hT_int _ ht_ge) i).2.ne h1
        rw [(bestResponseSet_eq_singleton_of_otherStubbornSet_eq_empty hSto hIrr hσ
          (ω (s (φ m) + l.1)).2 j hSe).1, Set.mem_singleton_iff] at ha
        rw [hupd, ha, Function.update_self]
      have hlhs : Tendsto (fun m ↦ (ω (s (φ m) + l.1 + 1)).1 j) atTop (𝓝 (zBar j)) := by
        convert ((continuous_apply j).continuousAt.tendsto.comp (hφ_shift (l.1 + 1))) using 1
        ext m; simp [add_assoc]
      have hrhs : Tendsto (fun m ↦ interiorBestResponse P σSq (ω (s (φ m) + l.1)).1 j)
          atTop (𝓝 (interiorBestResponse P σSq zBar j)) :=
        ((continuousOn_interiorBestResponse hSto hIrr hσ j).continuousAt
          (isOpen_openHalfBox.mem_nhds hzBar_open)).tendsto.comp (hφ_shift l.1)
      have heq_fn : (fun m ↦ (ω (s (φ m) + l.1 + 1)).1 j) =
          fun m ↦ interiorBestResponse P σSq (ω (s (φ m) + l.1)).1 j := funext hupd_m
      rw [heq_fn] at hlhs
      exact tendsto_nhds_unique hlhs hrhs
    have hzBar_nash : zBar ∈ nashEqSet P σSq ∩ interiorCube V := by
      refine ⟨?_, hzBar_int⟩
      rw [mem_nashEqSet_iff, isNashEq_iff]
      refine ⟨interiorCube_subset_selfConfCube hzBar_int, fun j ↦ ?_⟩
      have hSe : otherStubbornSet zBar j = ∅ := by
        ext i; rw [mem_otherStubbornSet_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, h1⟩
        exact (mem_interiorCube_iff.mp hzBar_int i).2.ne h1
      have hmem_br : zBar j ∈ bestResponseSet P σSq zBar j := by
        rw [(bestResponseSet_eq_singleton_of_otherStubbornSet_eq_empty hSto hIrr hσ
          (interiorCube_subset_selfConfCube hzBar_int) j hSe).1, Set.mem_singleton_iff]
        exact hzBar_br j
      simpa only [Function.update_eq_self] using (mem_bestResponseSet_iff.mp hmem_br).2
    rw [(nashEqSet_inter_interiorCube_eq_paretoSet hSto hIrr hAp hσ).1] at hzBar_nash
    have hV_sub1 : Tendsto (fun m ↦ commonCost P σSq (ω (s (φ m))).1)
        atTop (𝓝 (minEstVariance σSq)) := by
      rw [← (paretoFrontier_eq_paretoSet_and_subset_strictNashEqSet hSto hIrr hσ hAp).2.2
        zBar hzBar_nash |>.2.1]
      exact ((continuousOn_commonCost hSto hIrr σSq).continuousAt
        (isOpen_openHalfBox.mem_nhds hzBar_open)).tendsto.comp hφ_val
    have hV_sub2 : Tendsto (fun m ↦ commonCost P σSq (ω (s (φ m))).1) atTop (𝓝 V_inf) :=
      hV_tendsto.comp (hs_tendsto.comp hφ_mono.tendsto_atTop)
    exact tendsto_nhds_unique hV_sub2 hV_sub1
  have hV_min_tendsto : Tendsto (fun t ↦ commonCost P σSq (ω t).1) atTop (𝓝 (minEstVariance σSq)) :=
    hV_eq_min ▸ hV_tendsto
  have hcluster : ∀ (φ : ℕ → ℕ) (zBar : V → ℝ), StrictMono φ →
      Tendsto (fun m ↦ (ω (φ m)).1) atTop (𝓝 zBar) → zBar ∈ paretoSet P σSq := by
    intro φ zBar hφ_mono hφ_val
    have hK_val_closed : IsClosed (Subtype.val '' K) :=
      (hK_comp.image continuous_subtype_val).isClosed
    have hzBar_K : zBar ∈ Subtype.val '' K := by
      refine hK_val_closed.mem_of_tendsto hφ_val ?_
      filter_upwards [eventually_ge_atTop T] with m hm
      exact ⟨ω (φ m), hmem_K (φ m) (hm.trans (hφ_mono.id_le m)), rfl⟩
    rcases hzBar_K with ⟨z₀, hz₀_K, rfl⟩
    have hz₀_int : z₀.1 ∈ interiorCube V := hK_sub_int hz₀_K
    have hz₀_open : z₀.1 ∈ openHalfBox V := interiorCube_subset_openHalfBox hz₀_int
    have hV_z₀ : commonCost P σSq z₀.1 = minEstVariance σSq :=
      tendsto_nhds_unique
        (((continuousOn_commonCost hSto hIrr σSq).continuousAt
          (isOpen_openHalfBox.mem_nhds hz₀_open)).tendsto.comp hφ_val)
        (hV_min_tendsto.comp hφ_mono.tendsto_atTop)
    have hH : limitMatrix P z₀.1 = Matrix.vecMulVec (fun _ ↦ 1) (optWeights σSq) := by
      ext i j
      have hest : estVariance P σSq z₀.1 i = minEstVariance σSq := by
        rw [estVariance_eq_commonCost P σSq hz₀_int i, hV_z₀]
      have hrow := (estVariance_eq_minEstVariance_iff hSto hIrr hAp hσ z₀.2 i).mp hest
      simpa [Matrix.vecMulVec_apply] using congrFun hrow j
    exact (limitMatrix_eq_optWeights_iff hSto hIrr hσ z₀.2).mp hH
  have hnbhd : ∀ U : Set (V → ℝ), IsOpen U → paretoSet P σSq ⊆ U → ∀ᶠ t in atTop, (ω t).1 ∈ U := by
    intro U hU hsub
    by_contra hnot
    rw [not_eventually] at hnot
    have hfreq : ∃ᶠ t in atTop, T ≤ t ∧ (ω t).1 ∈ Uᶜ :=
      (eventually_ge_atTop T).and_frequently hnot
    obtain ⟨ψ, hψ_mono, hψ_prop⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨z₀, hz₀_K, θ, hθ_mono, hθ_tendsto⟩ :=
      hK_comp.tendsto_subseq fun m ↦ hmem_K (ψ m) (hψ_prop m).1
    have hz₀_par : z₀.1 ∈ paretoSet P σSq :=
      hcluster (ψ ∘ θ) z₀.1 (hψ_mono.comp hθ_mono)
        ((continuous_subtype_val.tendsto z₀).comp hθ_tendsto)
    have hz₀_Uc : z₀.1 ∈ Uᶜ :=
      hU.isClosed_compl.mem_of_tendsto ((continuous_subtype_val.tendsto z₀).comp hθ_tendsto)
        (Eventually.of_forall fun m ↦ (hψ_prop (θ m)).2)
    exact hz₀_Uc (hsub hz₀_par)
  refine ⟨hnbhd, hcluster, hV_min_tendsto, ?_⟩
  rw [tendsto_nhds]
  intro W hW hmemW
  let U : Set (V → ℝ) := openHalfBox V ∩ (interiorLimitMatrix P) ⁻¹' W
  have hU_open : IsOpen U :=
    (continuousOn_interiorLimitMatrix hSto hIrr).isOpen_inter_preimage isOpen_openHalfBox hW
  have hpar_sub : paretoSet P σSq ⊆ U := fun z hz ↦ by
    have hz_int : z ∈ interiorCube V := paretoSet_subset_interiorCube hSto hIrr hσ hz
    have hSe : stubbornSet z = ∅ :=
      (mem_interiorCube_iff_selfConf_and_stubbornSet_empty.mp hz_int).2
    refine ⟨interiorCube_subset_openHalfBox hz_int, ?_⟩
    rw [Set.mem_preimage]
    have heq_lim : interiorLimitMatrix P z = limitMatrix P z :=
      (limitMatrix_eq_vecMulVec_of_stubbornSet_eq_empty P hSe).symm
    rw [heq_lim,
      (limitMatrix_eq_optWeights_iff hSto hIrr hσ
        (paretoSet_subset_selfConfCube hSto hIrr hσ hz)).mpr hz]
    exact hmemW
  filter_upwards [eventually_ge_atTop T, hnbhd U hU_open hpar_sub] with t ht htU
  have hSe : stubbornSet (ω t).1 = ∅ :=
    (mem_interiorCube_iff_selfConf_and_stubbornSet_empty.mp (hT_int t ht)).2
  have heq_lim : limitMatrix P (ω t).1 = interiorLimitMatrix P (ω t).1 :=
    limitMatrix_eq_vecMulVec_of_stubbornSet_eq_empty P hSe
  change limitMatrix P (ω t).1 ∈ W
  rw [heq_lim]
  exact htU.2

end Theorem3

end Papers.arxiv_2506_18195
