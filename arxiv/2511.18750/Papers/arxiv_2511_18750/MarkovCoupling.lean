module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Praharaj, Koulik Khamaru, "On
   Instability of Minimax Optimal Optimism-Based Bandit Algorithms", arXiv:2511.18750 (v1),
   https://arxiv.org/abs/2511.18750. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18750.OptimismRule
public import TauCeti.Probability.Process.MarkovChain
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Markov Graph Coupling and Extended Bandit State Markov Property

This module formalizes deterministic graph coupling of discrete-time Markov chains and the
Markov property of the optimism bandit state and extended pseudo-UCB process from
`arXiv:2511.18750v1` (`main.tex`):

1. **Deterministic Graph Coupling (`lemma-mc-couple`)**: `coupledMarkovKernel` and
   `lemma_mc_couple` (plus Euclidean-space and coordinate-space specializations).
2. **Bandit State and Extended Pseudo-UCB Markov Property (`lemma-MC`)**: `banditStateKernel`,
   `hasLaw_runOptimismState_markovChainLaw`, `extendedBanditProcess`, `pseudoUCBProjection`, and
   `lemma_MC`.

## Main declarations

* `Papers.«arxiv-2511.18750».coupledMarkovKernel`, `Papers.«arxiv-2511.18750».lemma_mc_couple`,
  `Papers.«arxiv-2511.18750».lemma_mc_couple_fin`,
  `Papers.«arxiv-2511.18750».lemma_mc_couple_euclidean`
* `Papers.«arxiv-2511.18750».banditStateKernel`,
  `Papers.«arxiv-2511.18750».measurable_runOptimismState`,
  `Papers.«arxiv-2511.18750».hasLaw_runOptimismState_markovChainLaw`,
  `Papers.«arxiv-2511.18750».extendedBanditProcess`,
  `Papers.«arxiv-2511.18750».pseudoUCBProjection`,
  `Papers.«arxiv-2511.18750».measurable_pseudoUCBProjection`,
  `Papers.«arxiv-2511.18750».lemma_MC`

## Source correspondence

* `lemma-mc-couple` (`main.tex:2057-2065, 2126-2189`): `coupledMarkovKernel`, `lemma_mc_couple`
* `defn:Z`, `lemma-MC` (`main.tex:1034, 1065-1067, 1116, 1991-2084`): `banditStateKernel`,
  `hasLaw_runOptimismState_markovChainLaw`, `extendedBanditProcess`, `lemma_MC`

## Formalization notes

None in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_18750

section GraphCoupling

/-- Markov transition kernel of the graph-coupled process `t ↦ (ψ (Q t), Q t)` obtained by
pulling `κ` back along `Prod.snd` and pushing forward via `q ↦ (ψ q, q)`. -/
noncomputable def coupledMarkovKernel {S F : Type*} [MeasurableSpace S] [MeasurableSpace F]
    (κ : Kernel S S) (ψ : S → F) (_hψ : Measurable ψ) : Kernel (F × S) (F × S) :=
  (κ.comap Prod.snd measurable_snd).map fun q ↦ (ψ q, q)

theorem coupledMarkovKernel_def {S F : Type*} [MeasurableSpace S] [MeasurableSpace F]
    (κ : Kernel S S) (ψ : S → F) (hψ : Measurable ψ) :
    coupledMarkovKernel κ ψ hψ = (κ.comap Prod.snd measurable_snd).map fun q ↦ (ψ q, q) := by
  rfl

instance instIsMarkovKernelCoupledMarkovKernel {S F : Type*} [MeasurableSpace S]
    [MeasurableSpace F] (κ : Kernel S S) [IsMarkovKernel κ] (ψ : S → F) (hψ : Measurable ψ) :
    IsMarkovKernel (coupledMarkovKernel κ ψ hψ) := by
  rw [coupledMarkovKernel_def]
  exact Kernel.IsMarkovKernel.map _ (hψ.prodMk measurable_id)

@[simp]
theorem coupledMarkovKernel_apply {S F : Type*} [MeasurableSpace S] [MeasurableSpace F]
    (κ : Kernel S S) (ψ : S → F) (hψ : Measurable ψ) (p : F × S) :
    coupledMarkovKernel κ ψ hψ p = (κ p.2).map fun q ↦ (ψ q, q) := by
  rw [coupledMarkovKernel_def, Kernel.map_apply _ (by fun_prop), Kernel.comap_apply]

/-- **Deterministic graph coupling of a Markov chain (`lemma-mc-couple`,
`main.tex:2057-2065, 2126-2189`)**: if `Q` is a discrete-time Markov chain with initial law `ν`
and kernel `κ`, then `t ↦ (ψ (Q t), Q t)` is a Markov chain with initial law
`ν.map (fun q ↦ (ψ q, q))` and transition kernel `coupledMarkovKernel κ ψ hψ`. -/
theorem lemma_mc_couple {S F Ω : Type*} [MeasurableSpace S] [MeasurableSpace F]
    [MeasurableSpace Ω] {ν : Measure S} [IsFiniteMeasure ν] {κ : Kernel S S} [IsMarkovKernel κ]
    {P : Measure Ω} {Q : ℕ → Ω → S}
    (hQ : HasLaw (fun ω t ↦ Q t ω) (markovChainLaw ν κ) P)
    {ψ : S → F} (hψ : Measurable ψ) :
    HasLaw (fun ω t ↦ (ψ (Q t ω), Q t ω))
      (markovChainLaw (ν.map fun q ↦ (ψ q, q)) (coupledMarkovKernel κ ψ hψ)) P := by
  let f : S → F × S := fun q ↦ (ψ q, q)
  have hf : Measurable f := hψ.prodMk measurable_id
  have hlaw_f : HasLaw (fun x t ↦ f (x t))
      (markovChainLaw (ν.map f) (coupledMarkovKernel κ ψ hψ)) (markovChainLaw ν κ) :=
    { aemeasurable := (measurable_pi_iff.mpr fun t ↦ hf.comp (measurable_pi_apply t)).aemeasurable
      map_eq := Measure.markovChainLaw_map_comp ν κ (coupledMarkovKernel κ ψ hψ) hf
        fun s ↦ by simp [f] }
  simpa [Function.comp_def, f] using hlaw_f.comp hQ

/-- Coordinate-space specialization `ℝ^d → ℝ^k` of `lemma_mc_couple` (`main.tex:2058`). -/
theorem lemma_mc_couple_fin {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure (Fin d → ℝ)} [IsFiniteMeasure ν]
    {κ : Kernel (Fin d → ℝ) (Fin d → ℝ)} [IsMarkovKernel κ]
    {P : Measure Ω} {Q : ℕ → Ω → (Fin d → ℝ)}
    (hQ : HasLaw (fun ω t ↦ Q t ω) (markovChainLaw ν κ) P)
    {ψ : (Fin d → ℝ) → (Fin k → ℝ)} (hψ : Measurable ψ) :
    HasLaw (fun ω t ↦ (ψ (Q t ω), Q t ω))
      (markovChainLaw (ν.map fun q ↦ (ψ q, q)) (coupledMarkovKernel κ ψ hψ)) P :=
  lemma_mc_couple hQ hψ

/-- Euclidean-space specialization `EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)` of
`lemma_mc_couple` (`main.tex:2058`). -/
theorem lemma_mc_couple_euclidean {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    {P : Measure Ω} {Q : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hQ : HasLaw (fun ω t ↦ Q t ω) (markovChainLaw ν κ) P)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)} (hψ : Measurable ψ) :
    HasLaw (fun ω t ↦ (ψ (Q t ω), Q t ω))
      (markovChainLaw (ν.map fun q ↦ (ψ q, q)) (coupledMarkovKernel κ ψ hψ)) P :=
  lemma_mc_couple hQ hψ

end GraphCoupling

section BanditStateMarkov

variable {K : ℕ}

private theorem measurable_banditStep [NeZero K]
    {ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ} (hmeas : IsMeasurableUCB ucb) (T : ℕ) :
    Measurable fun q : ((Fin K → ℝ) × (Fin K → ℕ)) × TiePriority K × ℝ ↦
      stepBanditState q.1 (chooseOptimismArm ucb T q.1.1 q.1.2 q.2.1.toPerm) q.2.2 := by
  have hact : Measurable fun q : ((Fin K → ℝ) × (Fin K → ℕ)) × TiePriority K × ℝ ↦
      chooseOptimismArm ucb T q.1.1 q.1.2 q.2.1.toPerm :=
    (measurable_chooseOptimismArm hmeas T).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))
  exact measurable_stepBanditState.comp
    (measurable_fst.prodMk (hact.prodMk (measurable_snd.comp measurable_snd)))

/-- One-step transition kernel on bandit states `(m, n) : (Fin K → ℝ) × (Fin K → ℕ)` under
policy `ucb` at horizon `T`, uniform random tie-breaking, and reward distribution `ν`. -/
noncomputable def banditStateKernel [NeZero K]
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (_hmeas : IsMeasurableUCB ucb)
    (T : ℕ) (ν : Measure ℝ) :
    Kernel ((Fin K → ℝ) × (Fin K → ℕ)) ((Fin K → ℝ) × (Fin K → ℕ)) :=
  (Kernel.id ×ₖ Kernel.const ((Fin K → ℝ) × (Fin K → ℕ)) ((unifPermMeasure K).prod ν)).map
    fun q ↦ stepBanditState q.1 (chooseOptimismArm ucb T q.1.1 q.1.2 q.2.1.toPerm) q.2.2

theorem banditStateKernel_def [NeZero K]
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (hmeas : IsMeasurableUCB ucb)
    (T : ℕ) (ν : Measure ℝ) :
    banditStateKernel ucb hmeas T ν =
      (Kernel.id ×ₖ Kernel.const ((Fin K → ℝ) × (Fin K → ℕ)) ((unifPermMeasure K).prod ν)).map
        fun q ↦ stepBanditState q.1 (chooseOptimismArm ucb T q.1.1 q.1.2 q.2.1.toPerm) q.2.2 := by
  rfl

instance instIsMarkovKernelBanditStateKernel [NeZero K]
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (hmeas : IsMeasurableUCB ucb)
    (T : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsMarkovKernel (banditStateKernel ucb hmeas T ν) := by
  rw [banditStateKernel_def]
  exact Kernel.IsMarkovKernel.map _ (measurable_banditStep hmeas T)

@[simp]
theorem banditStateKernel_apply [NeZero K]
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (hmeas : IsMeasurableUCB ucb)
    (T : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (st : (Fin K → ℝ) × (Fin K → ℕ)) :
    banditStateKernel ucb hmeas T ν st =
      ((unifPermMeasure K).prod ν).map
        fun px ↦ stepBanditState st (chooseOptimismArm ucb T st.1 st.2 px.1.toPerm) px.2 := by
  rw [banditStateKernel_def, Kernel.map_apply _ (measurable_banditStep hmeas T),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  exact Measure.map_map (measurable_banditStep hmeas T) (measurable_const.prodMk measurable_id)

theorem measurable_runOptimismState [NeZero K] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ} (hmeas : IsMeasurableUCB ucb) (T : ℕ)
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htape : ∀ b j, Measurable[mΩ] (tape b j)) (htie : ∀ s, Measurable[mΩ] (tie s)) (t : ℕ) :
    Measurable[mΩ] (runOptimismState ucb T tape tie t) := by
  induction t with
  | zero =>
    rw [show runOptimismState ucb T tape tie 0 = fun _ ↦ (0, 0) from
      funext (runOptimismState_zero ucb T tape tie)]
    exact measurable_const
  | succ t ih =>
    have hact_t := measurable_runOptimismAct hmeas T htape htie t
    have ha_eq : (fun ω ↦ chooseOptimismArm ucb T (runOptimismState ucb T tape tie t ω).1
        (runOptimismState ucb T tape tie t ω).2 (tie t ω).toPerm) =
        runOptimismAct ucb T tape tie t := by
      ext ω; simp [runOptimismAct_apply, runOptimismState_fst, runOptimismState_snd]
    have hx_t : Measurable[mΩ] fun ω ↦
        let s := runOptimismState ucb T tape tie t ω
        let a := chooseOptimismArm ucb T s.1 s.2 (tie t ω).toPerm
        tape a (s.2 a) ω := by
      have heq : (fun ω ↦
          let s := runOptimismState ucb T tape tie t ω
          let a := chooseOptimismArm ucb T s.1 s.2 (tie t ω).toPerm
          tape a (s.2 a) ω) =
          obsReward tape (runOptimismAct ucb T tape tie) t := by
        ext ω; dsimp only; rw [congrFun ha_eq ω, obsReward_def, runOptimismState_snd]
      rw [heq]
      exact measurable_obsReward htape t fun s _ ↦ measurable_runOptimismAct hmeas T htape htie s
    rw [show runOptimismState ucb T tape tie (t + 1) = fun ω ↦
        let s := runOptimismState ucb T tape tie t ω
        let a := chooseOptimismArm ucb T s.1 s.2 (tie t ω).toPerm
        stepBanditState s a (tape a (s.2 a) ω) from
      funext (runOptimismState_succ ucb T tape tie t)]
    exact measurable_stepBanditState.comp (ih.prodMk ((ha_eq ▸ hact_t).prodMk hx_t))

private theorem indep_sup_of_indep_right {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P] {m1 m2 m3 : MeasurableSpace Ω}
    (hm1 : m1 ≤ mΩ) (hm2 : m2 ≤ mΩ) (hm3 : m3 ≤ mΩ)
    (h123 : @Indep Ω m1 (m2 ⊔ m3) mΩ P) (h23 : @Indep Ω m2 m3 mΩ P) :
    @Indep Ω (m1 ⊔ m2) m3 mΩ P := by
  let p12 : Set (Set Ω) := {s | ∃ a b, MeasurableSet[m1] a ∧ MeasurableSet[m2] b ∧ s = a ∩ b}
  have hp12_pi : IsPiSystem p12 := by
    rintro _ ⟨a1, b1, ha1, hb1, rfl⟩ _ ⟨a2, b2, ha2, hb2, rfl⟩ _
    exact ⟨a1 ∩ a2, b1 ∩ b2, ha1.inter ha2, hb1.inter hb2, by ext ω; simp; tauto⟩
  have hgen12 : m1 ⊔ m2 = MeasurableSpace.generateFrom p12 := by
    refine le_antisymm (@sup_le _ _ m1 m2 (MeasurableSpace.generateFrom p12) ?_ ?_)
      (MeasurableSpace.generateFrom_le fun _ ⟨a, b, ha, hb, h⟩ ↦ h ▸
        ((@le_sup_left _ _ m1 m2) _ ha).inter ((@le_sup_right _ _ m1 m2) _ hb))
    · exact fun s hs ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨s, Set.univ, hs, @MeasurableSet.univ _ m2, by simp⟩
    · exact fun s hs ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, s, @MeasurableSet.univ _ m1, hs, by simp⟩
  refine @IndepSets.indep Ω (m1 ⊔ m2) m3 mΩ P _ p12 {s | MeasurableSet[m3] s}
    (@sup_le _ _ m1 m2 mΩ hm1 hm2) hm3 hp12_pi (fun _ hs _ ht _ ↦ hs.inter ht) hgen12
    (@MeasurableSpace.generateFrom_measurableSet Ω m3).symm ?_
  rw [@IndepSets_iff Ω mΩ]
  rintro _ c ⟨a, b, ha, hb, rfl⟩ hc
  have hc' : MeasurableSet[m3] c := hc
  rw [Set.inter_assoc,
    (@Indep_iff Ω m1 (m2 ⊔ m3) mΩ P).mp h123 a (b ∩ c) ha
      (((@le_sup_left _ _ m2 m3) _ hb).inter ((@le_sup_right _ _ m2 m3) _ hc')),
    (@Indep_iff Ω m2 m3 mΩ P).mp h23 b c hb hc',
    (@Indep_iff Ω m1 (m2 ⊔ m3) mΩ P).mp h123 a b ha ((@le_sup_left _ _ m2 m3) _ hb), mul_assoc]

private theorem runOptimismState_eq_of_tie_lt [NeZero K] {Ω : Type*}
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (T : ℕ)
    (tape : Fin K → ℕ → Ω → ℝ) {tie tie' : ℕ → Ω → TiePriority K} (n : ℕ)
    (hagree : ∀ s < n, tie' s = tie s) :
    ∀ t ≤ n, runOptimismState ucb T tape tie' t = runOptimismState ucb T tape tie t := by
  intro t ht
  induction t with
  | zero => ext ω <;> simp
  | succ t ih =>
    ext ω <;> simp only [runOptimismState_succ, ih (Nat.le_of_succ_le ht), hagree t ht]

private theorem measurable_runOptimismState_histFiltration [NeZero K] {Ω : Type*}
    [mΩ : MeasurableSpace Ω]
    {ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ} (hmeas : IsMeasurableUCB ucb) (T : ℕ)
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htape : ∀ b j, Measurable[mΩ] (tape b j)) (htie : ∀ s, Measurable[mΩ] (tie s)) (t : ℕ) :
    Measurable[histFiltration (mΩ := mΩ) tie (runOptimismAct ucb T tape tie)
      (obsReward tape (runOptimismAct ucb T tape tie)) t]
      (runOptimismState ucb T tape tie t) := by
  let act := runOptimismAct ucb T tape tie
  have hact_lt : ∀ s < t, Measurable[mΩ] (act s) := fun s _ ↦
    measurable_runOptimismAct hmeas T htape htie s
  have hm1 : Measurable[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t]
      fun ω a ↦ empMean tape act a t ω :=
    @Measurable.of_eval Ω (Fin K) (fun _ ↦ ℝ)
      (histFiltration (mΩ := mΩ) tie act (obsReward tape act) t) _ _ fun a ↦
      measurable_empMean_histFiltration tie htape t hact_lt a
  have hm2 : Measurable[histFiltration (mΩ := mΩ) tie act (obsReward tape act) t]
      fun ω a ↦ pullCount act a t ω :=
    @Measurable.of_eval Ω (Fin K) (fun _ ↦ ℕ)
      (histFiltration (mΩ := mΩ) tie act (obsReward tape act) t) _ _ fun a ↦
      measurable_pullCount_histFiltration tie _ t hact_lt a
  rw [show runOptimismState ucb T tape tie t =
      fun ω ↦ ((fun a ↦ empMean tape act a t ω), (fun a ↦ pullCount act a t ω)) from
    funext (runOptimismState_eq_empMean_pullCount ucb T tape tie t)]
  exact hm1.prodMk hm2

@[instance_reducible]
private def tiePastSigma {K : ℕ} {Ω : Type*} (tie : ℕ → Ω → TiePriority K) (n : ℕ) :
    MeasurableSpace Ω :=
  ⨆ s ∈ Set.Iio n, MeasurableSpace.comap (tie s) inferInstance

@[instance_reducible]
private def tapeAllSigma {K : ℕ} {Ω : Type*} (tape : Fin K → ℕ → Ω → ℝ) : MeasurableSpace Ω :=
  ⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance

private theorem indep_past_tieN {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htape : ∀ b j, Measurable[mΩ] (tape b j)) (htie : ∀ s, Measurable[mΩ] (tie s))
    (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (n : ℕ) :
    @Indep Ω (tiePastSigma tie n ⊔ tapeAllSigma tape)
      (MeasurableSpace.comap (tie n) inferInstance) mΩ P := by
  have hind_tie :
      @Indep Ω (tiePastSigma tie n) (MeasurableSpace.comap (tie n) inferInstance) mΩ P :=
    indep_of_indep_of_le_right
      (indep_iSup_of_disjoint (fun s ↦ measurable_iff_comap_le.mp (htie s)) htie_indep
        (Set.disjoint_singleton_right.mpr (lt_irrefl n)))
      (le_iSup₂ (f := fun s (_ : s ∈ ({n} : Set ℕ)) ↦
        MeasurableSpace.comap (tie s) inferInstance) n rfl)
  have h12 : @Indep Ω (tapeAllSigma tape)
      (tiePastSigma tie n ⊔ MeasurableSpace.comap (tie n) inferInstance) mΩ P :=
    indep_of_indep_of_le_right hjoint_indep.symm
      (@sup_le _ _ (tiePastSigma tie n) (MeasurableSpace.comap (tie n) inferInstance) _
        (iSup₂_le fun s _ ↦ le_iSup (fun r ↦ MeasurableSpace.comap (tie r) inferInstance) s)
        (le_iSup (fun r ↦ MeasurableSpace.comap (tie r) inferInstance) n))
  rw [sup_comm (tiePastSigma tie n) (tapeAllSigma tape)]
  exact indep_sup_of_indep_right
    (iSup_le fun p ↦ measurable_iff_comap_le.mp (htape p.1 p.2))
    (iSup₂_le fun s _ ↦ measurable_iff_comap_le.mp (htie s))
    (measurable_iff_comap_le.mp (htie n)) h12 hind_tie

/-- **Markov property of `runOptimismState` (`lemma-MC`, `main.tex:1991-2084`)**: under
i.i.d. arm reward tapes and independent i.i.d. uniform tie-breaking priorities, the state
trajectory `t ↦ (m_t, n_t)` has law `markovChainLaw (Measure.dirac (0, 0)) (banditStateKernel
ucb hmeas T ν)`. -/
theorem hasLaw_runOptimismState_markovChainLaw [NeZero K] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ} (hmeas : IsMeasurableUCB ucb) (T : ℕ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htape : ∀ b j, Measurable[mΩ] (tape b j)) (htie : ∀ s, Measurable[mΩ] (tie s))
    (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P) :
    HasLaw (fun ω t ↦ runOptimismState ucb T tape tie t ω)
      (markovChainLaw (Measure.dirac (0, 0)) (banditStateKernel ucb hmeas T ν)) P := by
  let X := runOptimismState ucb T tape tie
  have hXm : ∀ t, Measurable (X t) := measurable_runOptimismState hmeas T htape htie
  refine (hasLaw_markovChainLaw_iff (Measure.dirac (0, 0)) (banditStateKernel ucb hmeas T ν)
    fun t ↦ (hXm t).aemeasurable).2 ⟨?_, fun n ↦ ?_⟩
  · rw [show X 0 = fun _ ↦ (0, 0) from funext (runOptimismState_zero ucb T tape tie),
      Measure.map_const, measure_univ, one_smul]
  · refine Measure.ext_prod fun {A C} hA hC ↦ ?_
    rw [prefixLaw_compProd_apply_prod (banditStateKernel ucb hmeas T ν) hXm n hA hC,
      Measure.map_apply
        ((measurable_pi_iff.mpr fun i ↦ hXm i.1).prodMk (hXm (n + 1))) (hA.prod hC)]
    let tie' : ℕ → Ω → TiePriority K := fun s ω ↦
      if s < n then tie s ω else ⟨id, Function.injective_id⟩
    have hmPast : tiePastSigma tie n ⊔ tapeAllSigma tape ≤ mΩ :=
      sup_le (iSup₂_le fun s _ ↦ measurable_iff_comap_le.mp (htie s))
        (iSup_le fun p ↦ measurable_iff_comap_le.mp (htape p.1 p.2))
    have htie'_comap : (⨆ s, MeasurableSpace.comap (tie' s) inferInstance) ≤
        tiePastSigma tie n := by
      refine iSup_le fun s ↦ ?_
      by_cases hs : s < n
      · have : tie' s = tie s := funext fun ω ↦ ite_eq_left hs
        exact this ▸ le_iSup₂ (f := fun r (_ : r ∈ Set.Iio n) ↦
          MeasurableSpace.comap (tie r) inferInstance) s hs
      · have : tie' s = fun _ ↦ ⟨id, Function.injective_id⟩ :=
          funext fun ω ↦ ite_eq_right hs
        rw [this, MeasurableSpace.comap_const]; exact bot_le
    have htie' : ∀ s, Measurable[tiePastSigma tie n ⊔ tapeAllSigma tape] (tie' s) := fun s ↦
      measurable_iff_comap_le.mpr <|
        (le_iSup (fun r ↦ MeasurableSpace.comap (tie' r) inferInstance) s).trans
          (htie'_comap.trans le_sup_left)
    have htape' : ∀ b j, Measurable[tiePastSigma tie n ⊔ tapeAllSigma tape] (tape b j) :=
      fun b j ↦ measurable_iff_comap_le.mpr <| (le_iSup (fun q : Fin K × ℕ ↦
        MeasurableSpace.comap (tape q.1 q.2) inferInstance) (b, j)).trans le_sup_right
    have htie'_m : ∀ s, Measurable[mΩ] (tie' s) := fun s ↦ (htie' s).mono hmPast le_rfl
    have hInd_past_tieN := indep_past_tieN htape htie htie_indep hjoint_indep n
    have htie'_indep : Indep (⨆ s, MeasurableSpace.comap (tie' s) inferInstance)
        (tapeAllSigma tape) P :=
      indep_of_indep_of_le_left hjoint_indep (htie'_comap.trans (iSup₂_le fun s _ ↦
        le_iSup (fun r ↦ MeasurableSpace.comap (tie r) inferInstance) s))
    let act' := runOptimismAct ucb T tape tie'
    let X' := runOptimismState ucb T tape tie'
    let ℱ' := histFiltration (mΩ := mΩ) tie' act' (obsReward tape act')
    have hX'_eq : ∀ t ≤ n, X' t = X t :=
      runOptimismState_eq_of_tie_lt ucb T tape n fun s hs ↦ funext fun ω ↦ ite_eq_left hs
    have hX'_hist : ∀ t ≤ n, Measurable[ℱ' t] (X' t) := fun t _ ↦
      measurable_runOptimismState_histFiltration hmeas T htape htie'_m t
    have hX'_past : ∀ t, Measurable[tiePastSigma tie n ⊔ tapeAllSigma tape] (X' t) :=
      @measurable_runOptimismState K _ Ω (tiePastSigma tie n ⊔ tapeAllSigma tape)
        ucb hmeas T tape tie' htape' htie'
    let histE : Set Ω := (fun ω (i : Fin (n + 1)) ↦ X i ω) ⁻¹' A
    have hhistE_eq : histE = (fun ω (i : Fin (n + 1)) ↦ X' i ω) ⁻¹' A := by
      ext ω; simp [histE, hX'_eq _ (Nat.le_of_lt_succ (Fin.isLt _))]
    have hhistE_past : MeasurableSet[ℱ' n] histE := hhistE_eq ▸ hA.preimage
      (@Measurable.of_eval Ω (Fin (n + 1)) (fun _ ↦ (Fin K → ℝ) × (Fin K → ℕ)) (ℱ' n) _ _
        fun i ↦ (hX'_hist i.1 (Nat.le_of_lt_succ i.2)).mono
          (ℱ'.mono (Nat.le_of_lt_succ i.2)) le_rfl)
    have hhistE_mPast : MeasurableSet[tiePastSigma tie n ⊔ tapeAllSigma tape] histE :=
      hhistE_eq ▸ (@Measurable.of_eval Ω (Fin (n + 1)) (fun _ ↦ (Fin K → ℝ) × (Fin K → ℕ))
        (tiePastSigma tie n ⊔ tapeAllSigma tape) _ _ fun i ↦ hX'_past i.1) hA
    have hhistE_m : MeasurableSet[mΩ] histE := histFiltration_le _ _ _ n _ hhistE_past
    have hch_m : ∀ (m' : MeasurableSpace Ω), Measurable[m'] (X n) → ∀ π : TiePriority K,
        Measurable[m'] fun ω ↦ chooseOptimismArm ucb T (X n ω).1 (X n ω).2 π.toPerm :=
      fun m' hXn π ↦ @Measurable.comp _ _ _ m' _ _ _ _ (measurable_chooseOptimismArm hmeas T)
        ((@Measurable.fst _ _ _ m' _ _ _ hXn).prodMk
          ((@Measurable.snd _ _ _ m' _ _ _ hXn).prodMk
            (@measurable_const (TiePriority K) Ω _ m' π)))
    have hpiece : ∀ (a : Fin K) (k : ℕ) (π : TiePriority K),
        let Bπ := histE ∩ {ω | chooseOptimismArm ucb T (X n ω).1 (X n ω).2 π.toPerm = a} ∩
          {ω | (X n ω).2 a = k}
        P (Bπ ∩ {ω | tie n ω = π} ∩ {ω | stepBanditState (X n ω) a (tape a k ω) ∈ C}) =
          (unifPermMeasure K {π}) * ∫⁻ ω in Bπ, ν {x | stepBanditState (X n ω) a x ∈ C} ∂P := by
      intro a k π Bπ
      have hX_n_past : Measurable[ℱ' n] (X n) := hX'_eq n le_rfl ▸ hX'_hist n le_rfl
      have hX_n_mPast : Measurable[tiePastSigma tie n ⊔ tapeAllSigma tape] (X n) :=
        hX'_eq n le_rfl ▸ hX'_past n
      have hXn_rs : ∀ S, MeasurableSet S →
          MeasurableSet[readSigma (mΩ := mΩ) tie' tape a k] (Bπ ∩ X n ⁻¹' S) := by
        intro S hS
        have hx : ∀ ω, (X n ω).2 a = pullCount act' a n ω := fun ω ↦ by
          have h1 := congrArg (fun f : Ω → (Fin K → ℝ) × (Fin K → ℕ) ↦ (f ω).2 a)
            (hX'_eq n le_rfl).symm
          simpa [X', runOptimismState_snd, act'] using h1
        have hpre : Bπ ∩ X n ⁻¹' S =
            ((histE ∩ {ω | chooseOptimismArm ucb T (X n ω).1 (X n ω).2 π.toPerm = a}) ∩
              X n ⁻¹' S) ∩ {ω | pullCount act' a n ω = k} := by
          ext ω; simp only [Bπ, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, hx]; tauto
        rw [hpre]
        exact (measurableSet_inter_pullCount_eq_readSigma htie'_m htape
          (measurable_runOptimismAct_histFiltration hmeas T htape htie'_m) a n k).2 _
          ((hhistE_past.inter ((hch_m (ℱ' n) hX_n_past π) (measurableSet_singleton a))).inter
            (hX_n_past hS))
      have hprod_eq : (P.restrict (Bπ ∩ {ω | tie n ω = π})).map (fun ω ↦ (X n ω, tape a k ω)) =
          ((unifPermMeasure K {π}) • ((P.restrict Bπ).map (X n))).prod ν := by
        refine Measure.ext_prod fun {S U} hS hU ↦ ?_
        have hpre1 : ((fun ω ↦ (X n ω, tape a k ω)) ⁻¹' (S ×ˢ U)) ∩ (Bπ ∩ {ω | tie n ω = π}) =
            (Bπ ∩ X n ⁻¹' S) ∩ tape a k ⁻¹' U ∩ tie n ⁻¹' {π} := by
          ext ω; simp [and_assoc, and_comm, and_left_comm]
        have hBS_past : MeasurableSet[tiePastSigma tie n ⊔ tapeAllSigma tape] (Bπ ∩ X n ⁻¹' S) :=
          ((hhistE_mPast.inter
              ((hch_m _ hX_n_mPast π) (measurableSet_singleton a))).inter
            ((@Measurable.comp _ _ _ (tiePastSigma tie n ⊔ tapeAllSigma tape) _ _ _ _
              (measurable_pi_apply a) (@Measurable.snd _ _ _ _ _ _ _ hX_n_mPast))
              (measurableSet_singleton k))).inter (hX_n_mPast hS)
        have hmul1 := (@Indep_iff Ω _ _ mΩ P).mp
          (indep_readSigma_tape htie'_m htape htape_indep htie'_indep a k)
          _ _ (hXn_rs S hS) ⟨U, hU, rfl⟩
        have hmul2 := (@Indep_iff Ω (tiePastSigma tie n ⊔ tapeAllSigma tape) _ mΩ P).mp
          hInd_past_tieN _ _ (hBS_past.inter (htape' a k hU))
          ⟨{π}, measurableSet_singleton π, rfl⟩
        rw [Measure.map_apply ((hXm n).prodMk (htape a k)) (hS.prod hU),
          Measure.restrict_apply ((hS.prod hU).preimage ((hXm n).prodMk (htape a k))), hpre1,
          hmul2, hmul1, ← Measure.map_apply (htie n) (measurableSet_singleton π),
          (htie_law n).map_eq, ← Measure.map_apply (htape a k) hU, (htape_law a k).map_eq,
          Measure.prod_prod, smul_apply, smul_eq_mul, Measure.map_apply (hXm n) hS,
          Measure.restrict_apply (hS.preimage (hXm n)), Set.inter_comm (X n ⁻¹' S) Bπ]
        ring
      let E : Set (((Fin K → ℝ) × (Fin K → ℕ)) × ℝ) := {q | stepBanditState q.1 a q.2 ∈ C}
      have hE : MeasurableSet E := hC.preimage (measurable_stepBanditState.comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      have hpre_E : Bπ ∩ {ω | tie n ω = π} ∩ {ω | stepBanditState (X n ω) a (tape a k ω) ∈ C} =
          ((fun ω ↦ (X n ω, tape a k ω)) ⁻¹' E) ∩ (Bπ ∩ {ω | tie n ω = π}) := by
        ext ω; simp [E, and_comm]
      have hmap_E := congrArg (fun μ : Measure (((Fin K → ℝ) × (Fin K → ℕ)) × ℝ) ↦ μ E) hprod_eq
      rw [Measure.map_apply ((hXm n).prodMk (htape a k)) hE,
        Measure.restrict_apply (hE.preimage ((hXm n).prodMk (htape a k))), ← hpre_E] at hmap_E
      rw [hmap_E, Measure.prod_apply hE, lintegral_smul_measure, smul_eq_mul,
        lintegral_map (measurable_measure_prodMk_left hE) (hXm n)]
      rfl
    have hsplit_fin : (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), X (n + 1) ω)) ⁻¹' (A ×ˢ C) =
        ⋃ p : Fin K × Fin (n + 1) × TiePriority K,
          (histE ∩ {ω | chooseOptimismArm ucb T (X n ω).1 (X n ω).2 p.2.2.toPerm = p.1} ∩
            {ω | (X n ω).2 p.1 = p.2.1.1}) ∩ {ω | tie n ω = p.2.2} ∩
            {ω | stepBanditState (X n ω) p.1 (tape p.1 p.2.1.1 ω) ∈ C} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Prod.exists, histE]
      refine ⟨fun ⟨hAω, hCω⟩ ↦ ?_, fun ⟨a, ⟨k, _⟩, π, ⟨⟨⟨⟨hAω, ha⟩, hk⟩, hπ⟩, hCω⟩⟩ ↦ ⟨hAω, ?_⟩⟩
      · let a := chooseOptimismArm ucb T (X n ω).1 (X n ω).2 (tie n ω).toPerm
        have hk_le : (X n ω).2 a ≤ n := by
          simpa [X, runOptimismState_snd] using pullCount_le (runOptimismAct ucb T tape tie) a n ω
        exact ⟨a, ⟨(X n ω).2 a, Nat.lt_succ_of_le hk_le⟩, tie n ω, ⟨⟨⟨⟨hAω, rfl⟩, rfl⟩, rfl⟩,
          by simpa [X, a, runOptimismState_succ] using hCω⟩⟩
      · rw [show X (n + 1) ω = stepBanditState (X n ω)
            (chooseOptimismArm ucb T (X n ω).1 (X n ω).2 (tie n ω).toPerm)
            (tape (chooseOptimismArm ucb T (X n ω).1 (X n ω).2 (tie n ω).toPerm)
              ((X n ω).2 (chooseOptimismArm ucb T (X n ω).1 (X n ω).2 (tie n ω).toPerm)) ω)
          from runOptimismState_succ ucb T tape tie n ω]
        simpa [hπ, ha, hk] using hCω
    have hdisj : Pairwise (Function.onFun Disjoint fun p : Fin K × Fin (n + 1) × TiePriority K ↦
        (histE ∩ {ω | chooseOptimismArm ucb T (X n ω).1 (X n ω).2 p.2.2.toPerm = p.1} ∩
          {ω | (X n ω).2 p.1 = p.2.1.1}) ∩ {ω | tie n ω = p.2.2} ∩
          {ω | stepBanditState (X n ω) p.1 (tape p.1 p.2.1.1 ω) ∈ C}) := by
      rintro ⟨a₁, k₁, π₁⟩ ⟨a₂, k₂, π₂⟩ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨⟨⟨⟨_, ha₁⟩, hk₁⟩, hπ₁⟩, _⟩ ⟨⟨⟨⟨_, ha₂⟩, hk₂⟩, hπ₂⟩, _⟩
      apply hne
      cases hπ₁.symm.trans hπ₂; cases ha₁.symm.trans ha₂
      exact congrArg (fun k ↦ (a₁, k, π₁)) (Fin.ext (hk₁.symm.trans hk₂))
    have hmeas_piece : ∀ p : Fin K × Fin (n + 1) × TiePriority K, MeasurableSet[mΩ]
          ((histE ∩ {ω | chooseOptimismArm ucb T (X n ω).1 (X n ω).2 p.2.2.toPerm = p.1} ∩
            {ω | (X n ω).2 p.1 = p.2.1.1}) ∩ {ω | tie n ω = p.2.2} ∩
            {ω | stepBanditState (X n ω) p.1 (tape p.1 p.2.1.1 ω) ∈ C}) := by
      rintro ⟨a, k, π⟩
      have hn_a : Measurable[mΩ] fun ω ↦ (X n ω).2 a :=
        (measurable_pi_apply a).comp (measurable_snd.comp (hXm n))
      have hst : Measurable[mΩ] fun ω ↦ stepBanditState (X n ω) a (tape a k.1 ω) :=
        measurable_stepBanditState.comp ((hXm n).prodMk (measurable_const.prodMk (htape a k.1)))
      exact (((hhistE_m.inter ((measurableSet_singleton a).preimage (hch_m mΩ (hXm n) π))).inter
        ((measurableSet_singleton k.1).preimage hn_a)).inter
        ((measurableSet_singleton π).preimage (htie n))).inter (hC.preimage hst)
    have hLHS : P ((fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), X (n + 1) ω)) ⁻¹' (A ×ˢ C)) =
        ∑ π : TiePriority K, unifPermMeasure K {π} * ∑ a : Fin K, ∑ k : Fin (n + 1),
          ∫⁻ ω in histE ∩ {ω | chooseOptimismArm ucb T (X n ω).1 (X n ω).2 π.toPerm = a} ∩
              {ω | (X n ω).2 a = k.1}, ν {x | stepBanditState (X n ω) a x ∈ C} ∂P := by
      rw [hsplit_fin, measure_iUnion hdisj hmeas_piece, tsum_fintype]
      simp_rw [hpiece, Fintype.sum_prod_type]
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun k π ↦ unifPermMeasure K {π} * _)]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun π _ ↦ by simp_rw [← Finset.mul_sum]
    have hRHS : ∫⁻ ω in histE, banditStateKernel ucb hmeas T ν (X n ω) C ∂P =
        ∑ π : TiePriority K, unifPermMeasure K {π} * ∑ a : Fin K, ∑ k : Fin (n + 1),
          ∫⁻ ω in histE ∩ {ω | chooseOptimismArm ucb T (X n ω).1 (X n ω).2 π.toPerm = a} ∩
              {ω | (X n ω).2 a = k.1}, ν {x | stepBanditState (X n ω) a x ∈ C} ∂P := by
      have hker_apply : ∀ ω, banditStateKernel ucb hmeas T ν (X n ω) C =
          ∑ π : TiePriority K, unifPermMeasure K {π} *
            ν {x | stepBanditState (X n ω)
              (chooseOptimismArm ucb T (X n ω).1 (X n ω).2 π.toPerm) x ∈ C} := by
        intro ω
        have hf : Measurable fun px : TiePriority K × ℝ ↦ stepBanditState (X n ω)
            (chooseOptimismArm ucb T (X n ω).1 (X n ω).2 px.1.toPerm) px.2 :=
          measurable_stepBanditState.comp (measurable_const.prodMk
            (((measurable_chooseOptimismArm hmeas T).comp
              (measurable_const.prodMk (measurable_const.prodMk measurable_fst))).prodMk
                measurable_snd))
        rw [banditStateKernel_apply, Measure.map_apply hf hC, Measure.prod_apply (hf hC),
          lintegral_fintype]
        exact Finset.sum_congr rfl fun π _ ↦ by rw [mul_comm]; rfl
      have hmeas_sum : ∀ π : TiePriority K, Measurable[mΩ] fun ω ↦
          ν {x | stepBanditState (X n ω)
            (chooseOptimismArm ucb T (X n ω).1 (X n ω).2 π.toPerm) x ∈ C} := fun π ↦
        (measurable_measure_prodMk_left (hC.preimage (measurable_stepBanditState.comp
          (measurable_fst.prodMk (((measurable_chooseOptimismArm hmeas T).comp
            ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_snd.comp measurable_fst).prodMk measurable_const))).prodMk
            measurable_snd))))).comp (hXm n)
      simp_rw [hker_apply]
      rw [lintegral_finsetSum Finset.univ fun π _ ↦ (hmeas_sum π).const_mul _]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      rw [lintegral_const_mul _ (hmeas_sum π)]
      congr 1
      have hpart : histE = ⋃ (p : Fin K × Fin (n + 1)),
          (histE ∩ {ω | chooseOptimismArm ucb T (X n ω).1 (X n ω).2 π.toPerm = p.1} ∩
            {ω | (X n ω).2 p.1 = p.2.1}) := by
        ext ω
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.exists]
        refine ⟨fun hω ↦ ?_, fun ⟨_, _, ⟨hω, _⟩, _⟩ ↦ hω⟩
        let a := chooseOptimismArm ucb T (X n ω).1 (X n ω).2 π.toPerm
        have hk : (X n ω).2 a ≤ n := by
          simpa [X, runOptimismState_snd] using pullCount_le (runOptimismAct ucb T tape tie) a n ω
        exact ⟨a, ⟨(X n ω).2 a, Nat.lt_succ_of_le hk⟩, ⟨hω, rfl⟩, rfl⟩
      have hdisj_p : Pairwise (Function.onFun Disjoint fun p : Fin K × Fin (n + 1) ↦
          histE ∩ {ω | chooseOptimismArm ucb T (X n ω).1 (X n ω).2 π.toPerm = p.1} ∩
            {ω | (X n ω).2 p.1 = p.2.1}) := by
        rintro ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ hne
        rw [Function.onFun, Set.disjoint_left]
        rintro ω ⟨⟨_, ha₁⟩, hk₁⟩ ⟨⟨_, ha₂⟩, hk₂⟩
        apply hne; cases ha₁.symm.trans ha₂
        exact congrArg (Prod.mk a₁) (Fin.ext (hk₁.symm.trans hk₂))
      have hmeas_p : ∀ p : Fin K × Fin (n + 1), MeasurableSet[mΩ]
          (histE ∩ {ω | chooseOptimismArm ucb T (X n ω).1 (X n ω).2 π.toPerm = p.1} ∩
            {ω | (X n ω).2 p.1 = p.2.1}) := fun ⟨a, k⟩ ↦
        (hhistE_m.inter ((measurableSet_singleton a).preimage (hch_m mΩ (hXm n) π))).inter
          ((measurableSet_singleton k.1).preimage
            ((measurable_pi_apply a).comp (measurable_snd.comp (hXm n))))
      conv_lhs => rw [hpart]
      rw [lintegral_iUnion hmeas_p hdisj_p, tsum_fintype, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      exact setLIntegral_congr_fun (hmeas_p (a, k)) fun ω hω ↦ by rw [hω.1.2]
    exact hLHS.trans hRHS.symm

/-- Extended bandit Markov process `Z_t(γ)` (`defn:Z`, `main.tex:1034, 1116`), pairing the
pseudo-UCB vector `a ↦ V_{a,γ_a}(t)` with the state `(m_t, n_t)`. -/
noncomputable def extendedBanditProcess [NeZero K] {Ω : Type*}
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (T : ℕ)
    (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K)
    (γ : Fin K → ℝ) (t : ℕ) (ω : Ω) :
    (Fin K → ℝ) × ((Fin K → ℝ) × (Fin K → ℕ)) :=
  (fun a ↦ pseudoUCB tape (runOptimismAct ucb T tape tie) a (γ a) t ω,
   runOptimismState ucb T tape tie t ω)

theorem extendedBanditProcess_def [NeZero K] {Ω : Type*}
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (T : ℕ)
    (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K)
    (γ : Fin K → ℝ) (t : ℕ) (ω : Ω) :
    extendedBanditProcess ucb T tape tie γ t ω =
      (fun a ↦ pseudoUCB tape (runOptimismAct ucb T tape tie) a (γ a) t ω,
       runOptimismState ucb T tape tie t ω) := by rfl

@[simp]
theorem extendedBanditProcess_fst [NeZero K] {Ω : Type*}
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (T : ℕ)
    (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K)
    (γ : Fin K → ℝ) (t : ℕ) (ω : Ω) :
    (extendedBanditProcess ucb T tape tie γ t ω).1 =
      fun a ↦ pseudoUCB tape (runOptimismAct ucb T tape tie) a (γ a) t ω := by rfl

@[simp]
theorem extendedBanditProcess_snd [NeZero K] {Ω : Type*}
    (ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ) (T : ℕ)
    (tape : Fin K → ℕ → Ω → ℝ) (tie : ℕ → Ω → TiePriority K)
    (γ : Fin K → ℝ) (t : ℕ) (ω : Ω) :
    (extendedBanditProcess ucb T tape tie γ t ω).2 =
      runOptimismState ucb T tape tie t ω := by rfl

/-- State-to-pseudo-UCB projection `st ↦ (a ↦ st.1 a + γ a / √(∑ b, st.2 b))`. -/
noncomputable def pseudoUCBProjection (γ : Fin K → ℝ)
    (st : (Fin K → ℝ) × (Fin K → ℕ)) : Fin K → ℝ :=
  fun a ↦ st.1 a + γ a / √((∑ b : Fin K, st.2 b : ℕ) : ℝ)

theorem pseudoUCBProjection_def (γ : Fin K → ℝ)
    (st : (Fin K → ℝ) × (Fin K → ℕ)) :
    pseudoUCBProjection γ st =
      fun a ↦ st.1 a + γ a / √((∑ b : Fin K, st.2 b : ℕ) : ℝ) := by rfl

@[simp]
theorem pseudoUCBProjection_apply (γ : Fin K → ℝ)
    (st : (Fin K → ℝ) × (Fin K → ℕ)) (a : Fin K) :
    pseudoUCBProjection γ st a = st.1 a + γ a / √((∑ b : Fin K, st.2 b : ℕ) : ℝ) := by rfl

theorem measurable_pseudoUCBProjection (γ : Fin K → ℝ) :
    Measurable (pseudoUCBProjection (K := K) γ) := by
  refine measurable_pi_iff.mpr fun a ↦ ((measurable_pi_apply a).comp measurable_fst).add ?_
  have hsum : Measurable fun st : (Fin K → ℝ) × (Fin K → ℕ) ↦ ∑ b : Fin K, st.2 b :=
    Finset.measurable_fun_sum Finset.univ fun b _ ↦ (measurable_pi_apply b).comp measurable_snd
  exact measurable_const.div ((measurable_from_top.comp hsum).sqrt)

/-- **Extended process Markov property (`lemma-MC`, `main.tex:1065-1067, 1991-2084`)**:
`extendedBanditProcess ucb T tape tie γ` is a discrete-time Markov chain obtained by deterministic
graph coupling of `runOptimismState`. -/
theorem lemma_MC [NeZero K] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ucb : ℕ → Fin K → (Fin K → ℝ) → (Fin K → ℕ) → ℝ} (hmeas : IsMeasurableUCB ucb) (T : ℕ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {tape : Fin K → ℕ → Ω → ℝ} {tie : ℕ → Ω → TiePriority K}
    (htape : ∀ b j, Measurable[mΩ] (tape b j)) (htie : ∀ s, Measurable[mΩ] (tie s))
    (htape_law : ∀ b j, HasLaw (tape b j) ν P)
    (htie_law : ∀ s, HasLaw (tie s) (unifPermMeasure K) P)
    (htape_indep : iIndepFun (fun p : Fin K × ℕ ↦ tape p.1 p.2) P)
    (htie_indep : iIndepFun tie P)
    (hjoint_indep : Indep (⨆ s, MeasurableSpace.comap (tie s) inferInstance)
      (⨆ p : Fin K × ℕ, MeasurableSpace.comap (tape p.1 p.2) inferInstance) P)
    (γ : Fin K → ℝ) :
    HasLaw (fun ω t ↦ extendedBanditProcess ucb T tape tie γ t ω)
      (markovChainLaw
        ((Measure.dirac ((0, 0) : (Fin K → ℝ) × (Fin K → ℕ))).map
          fun st ↦ (pseudoUCBProjection γ st, st))
        (coupledMarkovKernel (banditStateKernel ucb hmeas T ν)
          (pseudoUCBProjection γ) (measurable_pseudoUCBProjection γ))) P := by
  have hcp := lemma_mc_couple (hasLaw_runOptimismState_markovChainLaw hmeas T htape htie htape_law
    htie_law htape_indep htie_indep hjoint_indep) (measurable_pseudoUCBProjection γ)
  have heq : (fun ω t ↦ (pseudoUCBProjection γ (runOptimismState ucb T tape tie t ω),
      runOptimismState ucb T tape tie t ω)) =
      fun ω t ↦ extendedBanditProcess ucb T tape tie γ t ω := by
    ext ω t a <;> simp [extendedBanditProcess_def, pseudoUCB_def, runOptimismState_fst,
      runOptimismState_snd, sum_pullCount]
  rwa [← heq]

end BanditStateMarkov

end Papers.arxiv_2511_18750
