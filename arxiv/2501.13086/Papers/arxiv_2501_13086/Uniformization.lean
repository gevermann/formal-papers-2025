module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh
   Srivastava, and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_13086.PoissonTools

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.OccurrenceTime.Basic
import TauCeti.Probability.PointProcess.Poisson.Finite

/-!
# Poisson Point Process Discrete Uniformization and Power-Series Uniqueness

This module builds on `PoissonTools.lean` to reduce continuous-time Poisson point-process
expectations to discrete uniformized jump chains and convergent Poisson power series:

1. **Generic channel stream extraction & Dirac-sum equivalence**:
   - `collectChannelEventsOn`, `orderedChannelEventsOn`, `orderedChannelEventsOn_fwdEdge_eq`,
     `orderedChannelEventsOn_unifToChannels_eq`.
2. **Discrete uniformization theorem (`integral_orderedChannelEventsOn_poissonPiMeasure`)**:
   - `discreteJumpCoeff`: discrete jump-chain expectation over `m` i.i.d. `channelMarkMeasure`
     draws on canonical strictly increasing timestamps `1, ..., m`.
   - `integral_orderedChannelEventsOn_poissonPiMeasure`: exact reduction of continuous-time
     Poisson point-process expectations to convergent Poisson power series.
3. **Forward quality series & coefficient uniqueness**:
   - `forwardDiscreteQualityCoeff`, `forwardQualityProb_eq_tsum_poisson`,
     `eq_of_poisson_series_eq`.
-/

public section

namespace Papers.arxiv_2501_13086

open Finset MeasureTheory Set SimpleGraph ProbabilityTheory
open _root_.TauCeti _root_.TauCeti.Probability
open scoped BigOperators ENNReal NNReal Nat

/-! ### 1. Generic Channel Stream Extraction, Interpolation, and Discrete Reduction -/

section StreamAndDiscreteReduction

variable {ι : Type*} [Fintype ι]

/-- Collects all occurrence times `(τ, e)` of `η : ι → Measure ℝ≥0` inside `Ioc a b` via
`Measure.occurrenceTime`. -/
noncomputable def collectChannelEventsOn (a b : ℝ≥0) (η : ι → Measure ℝ≥0) :
    List (ℝ≥0 × ι) :=
  (Finset.univ : Finset ι).toList.flatMap fun e ↦
    let μ := (η e).restrict (Ioc a b)
    let N := ⌊(μ Set.univ).toNNReal⌋₊
    (List.range N).map fun k ↦ ((μ.occurrenceTime k).toNNReal, e)

lemma collectChannelEventsOn_def (a b : ℝ≥0) (η : ι → Measure ℝ≥0) :
    collectChannelEventsOn a b η =
      (Finset.univ : Finset ι).toList.flatMap fun e ↦
        let μ := (η e).restrict (Ioc a b)
        let N := ⌊(μ Set.univ).toNNReal⌋₊
        (List.range N).map fun k ↦ ((μ.occurrenceTime k).toNNReal, e) := (rfl)

/-- Chronologically sorted arrival stream of `(time, channel)` events in `Ioc a b`. -/
noncomputable def orderedChannelEventsOn (a b : ℝ≥0) (η : ι → Measure ℝ≥0) :
    List (ℝ≥0 × ι) :=
  (collectChannelEventsOn a b η).mergeSort (fun p q ↦ decide (p.1 ≤ q.1))

lemma orderedChannelEventsOn_def (a b : ℝ≥0) (η : ι → Measure ℝ≥0) :
    orderedChannelEventsOn a b η =
      (collectChannelEventsOn a b η).mergeSort (fun p q ↦ decide (p.1 ≤ q.1)) := (rfl)

lemma orderedChannelEventsOn_fwdEdge_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : ℝ≥0) (η : FwdEdge G → Measure ℝ≥0) :
    orderedChannelEventsOn a b η = orderedTimedEventsOn G a b η := by
  rw [orderedChannelEventsOn_def, collectChannelEventsOn_def, orderedTimedEventsOn_def,
    collectTimedEventsOn_def]

lemma orderedChannelEventsOn_restrict_Ioc (t : ℝ≥0) (η : ι → Measure ℝ≥0) :
    orderedChannelEventsOn 0 t (fun e ↦ (η e).restrict (Ioc 0 t)) =
      orderedChannelEventsOn 0 t η := by
  simp only [orderedChannelEventsOn_def, collectChannelEventsOn_def,
    Measure.restrict_restrict measurableSet_Ioc, Set.inter_self]

lemma orderedChannelEventsOn_zero (η : ι → Measure ℝ≥0) :
    orderedChannelEventsOn 0 0 η = [] := by
  have hc : collectChannelEventsOn 0 0 η = [] := by
    simp [collectChannelEventsOn_def, List.flatMap_eq_nil_iff]
  simp [orderedChannelEventsOn_def, hc]

private lemma list_map_flatMap {α β γ : Type*} (l : List α) (f : α → List β) (g : β → γ) :
    (l.flatMap f).map g = l.flatMap fun a ↦ (f a).map g := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [List.flatMap_cons, List.map_append, ih]

private lemma list_perm_flatMap_right {α β : Type*} (l : List α) {f g : α → List β}
    (h : ∀ a ∈ l, (f a).Perm (g a)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    exact (h a (by simp)).append (ih fun b hb ↦ h b (by simp [hb]))

private lemma sum_dirac_univ (S : Finset ℝ≥0) :
    (∑ τ ∈ S, Measure.dirac τ) Set.univ = (S.card : ℝ≥0∞) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, Finset.card_insert_eq_ite, ite_eq_right ha,
      Nat.cast_add, Nat.cast_one, add_comm]

private lemma sum_dirac_Iic (S : Finset ℝ≥0) (s : ℝ≥0) :
    (∑ τ ∈ S, Measure.dirac τ) (Iic s) = ((S.filter (· ≤ s)).card : ℝ≥0∞) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.filter_insert]
    split_ifs with has
    · have hnot : a ∉ S.filter (· ≤ s) := by simp [ha]
      rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem has, Pi.one_apply,
        Finset.card_insert_eq_ite, ite_eq_right hnot, Nat.cast_add, Nat.cast_one, add_comm]
    · rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem has, zero_add]

private lemma occurrenceTime_sum_dirac (S : Finset ℝ≥0) {k : ℕ} (hk : k < S.card) :
    (∑ τ ∈ S, Measure.dirac τ).occurrenceTime k =
      ((S.orderEmbOfFin rfl ⟨k, hk⟩ : ℝ≥0) : ℝ≥0∞) := by
  let μ : Measure ℝ≥0 := ∑ τ ∈ S, Measure.dirac τ
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [show μ Set.univ = (S.card : ℝ≥0∞) from sum_dirac_univ S]
    exact ENNReal.natCast_lt_top S.card
  refine ENNReal.eq_of_forall_le_nnreal_iff fun s ↦ ?_
  rw [μ.occurrenceTime_le_iff k s, sum_dirac_Iic S s]
  norm_cast
  let emb := S.orderEmbOfFin rfl
  constructor
  · intro hcard
    by_contra hlt
    rw [not_le] at hlt
    let img : Finset (Fin S.card) :=
      Finset.univ.filter fun j : Fin S.card ↦ emb j ≤ s
    have hsub : S.filter (· ≤ s) ⊆ img.image emb := by
      intro τ hτ
      rcases Finset.mem_filter.mp hτ with ⟨hτS, hτs⟩
      have hmem_range : τ ∈ Set.range emb := by
        simpa [emb, Finset.range_orderEmbOfFin] using hτS
      rcases hmem_range with ⟨j, rfl⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hτs⟩, rfl⟩
    have himg_sub : img ⊆ Finset.univ.filter fun j : Fin S.card ↦ j.1 < k := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ j, ?_⟩
      have hlt_emb : emb j < emb ⟨k, hk⟩ := hj.2.trans_lt hlt
      exact (emb.lt_iff_lt.mp hlt_emb)
    have hcard_le : (S.filter (· ≤ s)).card ≤ k := by
      calc (S.filter (· ≤ s)).card
          ≤ (img.image emb).card := Finset.card_le_card hsub
        _ ≤ img.card := Finset.card_image_le
        _ ≤ (Finset.univ.filter fun j : Fin S.card ↦ j.1 < k).card := Finset.card_le_card himg_sub
        _ = k := by
          let f : Fin k → Fin S.card := fun m ↦ ⟨m.1, m.2.trans hk⟩
          have hf_inj : Function.Injective f := fun a b hab ↦
            Fin.ext (Fin.mk.inj hab)
          have hflt : (Finset.univ.filter fun j : Fin S.card ↦ j.1 < k) =
              Finset.univ.image f := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
            constructor
            · intro hj; exact ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
            · rintro ⟨m, _, rfl⟩; exact m.2
          rw [hflt, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    omega
  · intro hle
    let f : Fin (k + 1) → ℝ≥0 := fun j ↦ emb ⟨j.1, Nat.lt_of_lt_of_le j.isLt hk⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      exact Fin.ext (Fin.mk.inj (emb.injective hab))
    have himg : Finset.univ.image f ⊆ S.filter (· ≤ s) := by
      intro τ hτ
      rcases Finset.mem_image.mp hτ with ⟨j, _, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.orderEmbOfFin_mem S rfl _, ?_⟩
      have hjk : (⟨j.1, Nat.lt_of_lt_of_le j.isLt hk⟩ : Fin S.card) ≤ ⟨k, hk⟩ :=
        Nat.le_of_lt_succ j.isLt
      exact (emb.monotone hjk).trans hle
    have hcard_ge := Finset.card_le_card himg
    rwa [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hcard_ge

private lemma list_eq_of_perm_of_sorted_fst {α : Type*} :
    ∀ (l₁ l₂ : List (ℝ≥0 × α)),
      l₁.Perm l₂ →
      l₁.Pairwise (fun a b ↦ a.1 ≤ b.1) →
      l₂.Pairwise (fun a b ↦ a.1 ≤ b.1) →
      (l₁.map Prod.fst).Nodup →
      l₁ = l₂
  | [], l₂, hperm, _, _, _ => hperm.nil_eq
  | _ :: _, [], hperm, _, _, _ => absurd hperm.symm.nil_eq (by simp)
  | a :: as, b :: bs, hperm, hp₁, hp₂, hnd => by
    have ha_in : a ∈ b :: bs := hperm.mem_iff.mp (List.mem_cons_self)
    have hb_in : b ∈ a :: as := hperm.mem_iff.mpr (List.mem_cons_self)
    have hab : b.1 ≤ a.1 := by
      rcases List.mem_cons.mp ha_in with rfl | ha_bs
      · exact le_rfl
      · exact (List.pairwise_cons.mp hp₂).1 a ha_bs
    have hba : a.1 ≤ b.1 := by
      rcases List.mem_cons.mp hb_in with rfl | hb_as
      · exact le_rfl
      · exact (List.pairwise_cons.mp hp₁).1 b hb_as
    have hfst : a.1 = b.1 := le_antisymm hba hab
    have hab_eq : a = b := by
      rcases List.mem_cons.mp hb_in with h | hb_as
      · exact h.symm
      · have hmem : a.1 ∈ as.map Prod.fst := List.mem_map.mpr ⟨b, hb_as, hfst.symm⟩
        rw [List.map_cons, List.nodup_cons] at hnd
        exact False.elim (hnd.1 hmem)
    subst hab_eq
    congr 1
    exact list_eq_of_perm_of_sorted_fst as bs hperm.cons_inv
      (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2
      (List.nodup_cons.mp (by simpa using hnd)).2

private lemma restrict_finset_sum_measure {X : Type*} [MeasurableSpace X] (s : Finset ℕ)
    (μ : ℕ → Measure X) (A : Set X) :
    (∑ j ∈ s, μ j).restrict A = ∑ j ∈ s, (μ j).restrict A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Measure.restrict_add, ih, Finset.sum_insert ha]

private lemma map_finset_sum_measure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset ℕ) (μ : ℕ → Measure X) {f : X → Y} (hf : Measurable f) :
    (∑ j ∈ s, μ j).map f = ∑ j ∈ s, (μ j).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.map_add _ _ hf, ih, Finset.sum_insert ha]

/-- **Dirac-Sum Sorted Stream Equivalence**:
given `m` pairwise-distinct uniform arrival times in `(0, 1]` paired with channels in `ι`,
sorting `orderedChannelEventsOn 0 t (unifToChannels t ξ)` yields the exact same ordered list
as rescaling the raw `(time, channel)` pairs by `t` and merge-sorting on timestamps. -/
theorem orderedChannelEventsOn_unifToChannels_eq
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {t : ℝ≥0} (ht : 0 < t) (m : ℕ) (p : ℕ → ℝ≥0 × ι)
    (hp_mem : ∀ j ∈ Finset.range m, 0 < (p j).1 ∧ (p j).1 ≤ 1)
    (hp_inj : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, i ≠ j → (p i).1 ≠ (p j).1) :
    orderedChannelEventsOn 0 t
        (unifToChannels (ι := ι) t (∑ j ∈ Finset.range m, Measure.dirac (p j))) =
      (((List.range m).map p).mergeSort (fun a b ↦ decide (a.1 ≤ b.1))).map
        (fun q ↦ (t * q.1, q.2)) := by
  classical
  let ξ : Measure (ℝ≥0 × ι) := ∑ j ∈ Finset.range m, Measure.dirac (p j)
  let leq : (ℝ≥0 × ι) → (ℝ≥0 × ι) → Bool := fun a b ↦ decide (a.1 ≤ b.1)
  have hcompat : ∀ x y : ℝ≥0 × ι, leq (t * x.1, x.2) (t * y.1, y.2) = leq x y := by
    intro x y
    simp [leq, mul_le_mul_iff_right₀ ht]
  rw [← list_mergeSort_map leq leq (fun q ↦ (t * q.1, q.2)) hcompat, List.map_map]
  change (collectChannelEventsOn 0 t (unifToChannels t ξ)).mergeSort leq =
    ((List.range m).map (fun j ↦ (t * (p j).1, (p j).2))).mergeSort leq
  have hcollect_perm :
      (collectChannelEventsOn 0 t (unifToChannels t ξ)).Perm
        ((List.range m).map (fun j ↦ (t * (p j).1, (p j).2))) := by
    let idxOfEdge : ι → List ℕ := fun e ↦ ((Finset.range m).filter fun j ↦ (p j).2 = e).toList
    have hidx_perm :
        ((Finset.univ : Finset ι).toList.flatMap idxOfEdge).Perm (List.range m) := by
      have hnd_flat : ((Finset.univ : Finset ι).toList.flatMap idxOfEdge).Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun e _ ↦ Finset.nodup_toList _, ?_⟩
        refine List.Pairwise.imp (fun {e₁ e₂} hne ↦ ?_)
          (Finset.nodup_toList (Finset.univ : Finset ι))
        intro j h1 h2
        rw [Finset.mem_toList, Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
      refine List.perm_of_nodup_nodup_toFinset_eq hnd_flat List.nodup_range ?_
      ext j
      simp only [List.mem_toFinset, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
        true_and, Finset.mem_filter, Finset.mem_range, List.mem_range, idxOfEdge]
      constructor
      · rintro ⟨_, hj, _⟩; exact hj
      · intro hj; exact ⟨(p j).2, hj, rfl⟩
    have hperm_flat :
        (((Finset.univ : Finset ι).toList.flatMap idxOfEdge).map
            fun j ↦ (t * (p j).1, (p j).2)).Perm
          ((List.range m).map fun j ↦ (t * (p j).1, (p j).2)) :=
      hidx_perm.map _
    refine List.Perm.trans ?_ hperm_flat
    rw [collectChannelEventsOn_def, list_map_flatMap]
    refine list_perm_flatMap_right _ fun e _ ↦ ?_
    let J : Finset ℕ := (Finset.range m).filter fun j ↦ (p j).2 = e
    let S : Finset ℝ≥0 := J.image fun j ↦ t * (p j).1
    have hinj_J : Set.InjOn (fun j ↦ t * (p j).1) J := by
      intro i hi j hj heq
      have hi' := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
      have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      by_contra hne
      exact hp_inj i hi'.1 j hj'.1 hne (mul_left_cancel₀ ht.ne' heq)
    have hμ_eq : ((unifToChannels t ξ e).restrict (Ioc 0 t)) = ∑ τ ∈ S, Measure.dirac τ := by
      have hres1 :
          (ξ.restrict {q : ℝ≥0 × ι | q.2 = e}) = ∑ j ∈ J, Measure.dirac (p j) := by
        rw [restrict_finset_sum_measure]
        have hcongr : ∀ j ∈ Finset.range m,
            (Measure.dirac (p j)).restrict {q : ℝ≥0 × ι | q.2 = e} =
              if (p j).2 = e then Measure.dirac (p j) else 0 := by
          intro j _
          rw [MeasureTheory.restrict_dirac]
          simp
        rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
      have hmap1 :
          unifToChannels t ξ e = ∑ j ∈ J, Measure.dirac (t * (p j).1) := by
        rw [unifToChannels_def, hres1,
          map_finset_sum_measure (f := fun q : ℝ≥0 × ι ↦ t * q.1) _ _
            (measurable_const.mul measurable_fst)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact Measure.map_dirac' (f := fun q : ℝ≥0 × ι ↦ t * q.1)
          (measurable_const.mul measurable_fst) _
      rw [hmap1, restrict_finset_sum_measure]
      have hcongr2 : ∀ j ∈ J,
          (Measure.dirac (t * (p j).1)).restrict (Ioc 0 t) = Measure.dirac (t * (p j).1) := by
        intro j hj
        have hmem := hp_mem j (Finset.mem_filter.mp hj).1
        have hIoc : t * (p j).1 ∈ Ioc 0 t :=
          ⟨mul_pos ht hmem.1, by simpa using mul_le_mul_of_nonneg_left hmem.2 t.coe_nonneg⟩
        rw [MeasureTheory.restrict_dirac, ite_eq_left hIoc]
      rw [Finset.sum_congr rfl hcongr2, Finset.sum_image hinj_J]
    rw [hμ_eq]
    dsimp only
    rw [sum_dirac_univ S]
    simp only [ENNReal.toNNReal_natCast, Nat.floor_natCast]
    have hcard_eq : (List.range S.card).map
        (fun k ↦ (((∑ τ ∈ S, Measure.dirac τ).occurrenceTime k).toNNReal, e)) =
        (List.finRange S.card).map fun k : Fin S.card ↦ (S.orderEmbOfFin rfl k, e) := by
      apply List.ext_getElem
      · simp
      · intro k hk₁ hk₂
        simp only [List.length_map, List.length_range] at hk₁
        simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
        rw [occurrenceTime_sum_dirac S hk₁, ENNReal.toNNReal_coe]
        rfl
    rw [hcard_eq]
    have hperm_S :
        ((List.finRange S.card).map (fun k : Fin S.card ↦ (S.orderEmbOfFin rfl k : ℝ≥0))).Perm
          (J.toList.map fun j ↦ t * (p j).1) := by
      refine List.perm_of_nodup_nodup_toFinset_eq ?_ ?_ ?_
      · rw [List.nodup_map_iff]
        · exact List.nodup_finRange S.card
        · exact (S.orderEmbOfFin rfl).injective
      · rw [List.nodup_map_iff_inj_on (Finset.nodup_toList J)]
        intro a ha b hb hab
        exact hinj_J (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) hab
      · ext τ
        simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, Finset.mem_toList, S]
        constructor
        · rintro ⟨k, _, rfl⟩
          exact Finset.mem_image.mp (Finset.orderEmbOfFin_mem S rfl k)
        · rintro ⟨j, hj, rfl⟩
          have hmem : t * (p j).1 ∈ S := Finset.mem_image.mpr ⟨j, hj, rfl⟩
          have hrange : t * (p j).1 ∈ Set.range (S.orderEmbOfFin rfl) := by
            simpa [Finset.range_orderEmbOfFin] using hmem
          rcases hrange with ⟨k, hk⟩
          exact ⟨k, trivial, hk⟩
    have hperm_pair := hperm_S.map (fun τ : ℝ≥0 ↦ (τ, e))
    rw [List.map_map] at hperm_pair
    refine hperm_pair.trans ?_
    have hcongr_list :
        J.toList.map (fun j ↦ (t * (p j).1, e)) =
          J.toList.map (fun j ↦ (t * (p j).1, (p j).2)) := by
      refine List.map_congr_left fun j hj ↦ ?_
      have hej : (p j).2 = e := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
      rw [hej]
    rw [List.map_map]
    exact (List.Perm.of_eq hcongr_list)
  have hperm_sorted :
      ((collectChannelEventsOn 0 t (unifToChannels t ξ)).mergeSort leq).Perm
        (((List.range m).map (fun j ↦ (t * (p j).1, (p j).2))).mergeSort leq) :=
    (List.mergeSort_perm _ _).trans (hcollect_perm.trans (List.mergeSort_perm _ _).symm)
  have hpair1 : ((collectChannelEventsOn 0 t (unifToChannels t ξ)).mergeSort leq).Pairwise
      (fun a b ↦ a.1 ≤ b.1) := by
    simpa [leq] using
      (List.pairwise_mergeSort' (r := fun a b : ℝ≥0 × ι ↦ a.1 ≤ b.1)
        (collectChannelEventsOn 0 t (unifToChannels t ξ)))
  have hpair2 : (((List.range m).map (fun j ↦ (t * (p j).1, (p j).2))).mergeSort leq).Pairwise
      (fun a b ↦ a.1 ≤ b.1) := by
    simpa [leq] using
      (List.pairwise_mergeSort' (r := fun a b : ℝ≥0 × ι ↦ a.1 ≤ b.1)
        ((List.range m).map fun j ↦ (t * (p j).1, (p j).2)))
  have hnodup1 :
      (((collectChannelEventsOn 0 t (unifToChannels t ξ)).mergeSort leq).map Prod.fst).Nodup := by
    have hperm_fst :
        (((collectChannelEventsOn 0 t (unifToChannels t ξ)).mergeSort leq).map Prod.fst).Perm
          ((List.range m).map fun j ↦ t * (p j).1) := by
      have hp := ((List.mergeSort_perm _ leq).trans hcollect_perm).map Prod.fst
      simpa [List.map_map, Function.comp_def] using hp
    refine (hperm_fst.nodup_iff).mpr ?_
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    by_contra hne
    exact hp_inj i (Finset.mem_range.mpr (List.mem_range.mp hi))
      j (Finset.mem_range.mpr (List.mem_range.mp hj)) hne (mul_left_cancel₀ ht.ne' heq)
  exact list_eq_of_perm_of_sorted_fst _ _ hperm_sorted hpair1 hpair2 hnodup1

private lemma ae_distinct_mem_Ioc_infinitePi [Nonempty ι]
    [MeasurableSpace ι] (r : ι → ℝ) (hr : ∀ e, 0 < r e) :
    ∀ᵐ p : ℕ → ℝ≥0 × ι ∂Measure.infinitePi (fun _ ↦ unifSpaceMeasure r hr),
      (∀ j : ℕ, 0 < (p j).1 ∧ (p j).1 ≤ 1) ∧
        (∀ i j : ℕ, i ≠ j → (p i).1 ≠ (p j).1) := by
  let P_inf : Measure (ℕ → ℝ≥0 × ι) := Measure.infinitePi fun _ ↦ unifSpaceMeasure r hr
  have h1 : ∀ᵐ p ∂P_inf, ∀ j : ℕ, 0 < (p j).1 ∧ (p j).1 ≤ 1 := by
    rw [ae_all_iff]
    intro j
    have hmap : P_inf.map (fun p : ℕ → ℝ≥0 × ι ↦ (p j).1) = unifTimeMeasure := by
      have hm1 : P_inf.map (fun p : ℕ → ℝ≥0 × ι ↦ p j) = unifSpaceMeasure r hr :=
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ unifSpaceMeasure r hr) j
      change P_inf.map (Prod.fst ∘ fun p : ℕ → ℝ≥0 × ι ↦ p j) = unifTimeMeasure
      rw [← Measure.map_map measurable_fst (measurable_pi_apply j), hm1, unifSpaceMeasure_def,
        Measure.map_fst_prod, measure_univ, one_smul]
    have hmem : ∀ᵐ u ∂unifTimeMeasure, 0 < u ∧ u ≤ 1 := ae_mem_Ioc_unifTimeMeasure
    rw [← hmap] at hmem
    exact ae_of_ae_map (measurable_fst.comp (measurable_pi_apply j)).aemeasurable hmem
  have h2 : ∀ᵐ p ∂P_inf, ∀ i j : ℕ, i ≠ j → (p i).1 ≠ (p j).1 := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · subst hij; exact ae_of_all _ fun _ h ↦ False.elim (h rfl)
    · have hpair : P_inf.map (fun p : ℕ → ℝ≥0 × ι ↦ ((p i).1, (p j).1)) =
          unifTimeMeasure.prod unifTimeMeasure := by
        have hm := Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ unifSpaceMeasure r hr) hij
        have hcomp : P_inf.map (fun p : ℕ → ℝ≥0 × ι ↦ ((p i).1, (p j).1)) =
            (P_inf.map (fun p ↦ (p i, p j))).map (Prod.map Prod.fst Prod.fst) := by
          rw [Measure.map_map (measurable_fst.prodMap measurable_fst)
            ((measurable_pi_apply i).prodMk (measurable_pi_apply j))]
          rfl
        rw [hcomp, hm, unifSpaceMeasure_def,
          ← Measure.map_prod_map (unifTimeMeasure.prod (channelMarkMeasure r hr))
            (unifTimeMeasure.prod (channelMarkMeasure r hr)) measurable_fst measurable_fst,
          Measure.map_fst_prod, measure_univ, one_smul]
      have hdiag : (unifTimeMeasure.prod unifTimeMeasure) {z : ℝ≥0 × ℝ≥0 | z.1 = z.2} = 0 := by
        have hs : MeasurableSet {z : ℝ≥0 × ℝ≥0 | z.1 = z.2} :=
          measurableSet_eq_fun measurable_fst measurable_snd
        rw [Measure.prod_apply hs]
        refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ ?_)
        have hpre : Prod.mk x ⁻¹' {z : ℝ≥0 × ℝ≥0 | z.1 = z.2} = {x} := by
          ext y; simp [eq_comm]
        change unifTimeMeasure (Prod.mk x ⁻¹' {z : ℝ≥0 × ℝ≥0 | z.1 = z.2}) = 0
        rw [hpre, unifTimeMeasure_def, Measure.restrict_apply (measurableSet_singleton x)]
        exact measure_mono_null Set.inter_subset_left (NullSingletonClass.measure_singleton x)
      have hm_pair : Measurable (fun p : ℕ → ℝ≥0 × ι ↦ ((p i).1, (p j).1)) :=
        (measurable_fst.comp (measurable_pi_apply i)).prodMk
          (measurable_fst.comp (measurable_pi_apply j))
      rw [← hpair, Measure.map_apply hm_pair
        (measurableSet_eq_fun measurable_fst measurable_snd)] at hdiag
      have hnull : P_inf {p | (p i).1 = (p j).1} = 0 := hdiag
      filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp _
      exact hp
  exact h1.and h2

private noncomputable def canonicalTimeInterp (m : ℕ) (a : Fin m → ℝ≥0) (x : ℝ≥0) : ℝ≥0 :=
  if hm : m = 0 then x else
  let prev : Fin m → ℝ≥0 := fun k ↦ if hk : k.1 = 0 then 0 else a ⟨k.1 - 1, by omega⟩
  (∑ k : Fin m,
    if x ≤ prev k then 0
    else if x ≤ a k then (x - prev k) / (a k - prev k)
    else 1) +
  if x ≤ a ⟨m - 1, by omega⟩ then 0 else x - a ⟨m - 1, by omega⟩

private lemma canonicalTimeInterp_zero (m : ℕ) (a : Fin m → ℝ≥0) :
    canonicalTimeInterp m a 0 = 0 := by
  by_cases hm : m = 0
  · simp [canonicalTimeInterp, hm]
  · simp [canonicalTimeInterp, hm]

private lemma canonicalTimeInterp_apply (m : ℕ) (a : Fin m → ℝ≥0) (ha0 : ∀ j, 0 < a j)
    (ha : StrictMono a) (j : Fin m) :
    canonicalTimeInterp m a (a j) = (j.1 : ℝ≥0) + 1 := by
  have hm : m ≠ 0 := Nat.ne_of_gt (Fin.pos j)
  simp only [canonicalTimeInterp, hm, ↓reduceDIte]
  let prev : Fin m → ℝ≥0 := fun k ↦ if hk : k.1 = 0 then 0 else a ⟨k.1 - 1, by omega⟩
  have hprev_lt : ∀ k : Fin m, prev k < a k := fun k ↦ by
    dsimp only [prev]
    split_ifs with hk
    · exact ha0 k
    · exact ha (by simp [Fin.lt_def]; omega)
  have htail : a j ≤ a ⟨m - 1, by omega⟩ := ha.monotone (by simp [Fin.le_def]; omega)
  rw [ite_eq_left htail, add_zero]
  have hterm : ∀ k : Fin m,
      (if a j ≤ prev k then (0 : ℝ≥0)
        else if a j ≤ a k then (a j - prev k) / (a k - prev k)
        else 1) = if k ≤ j then 1 else 0 := by
    intro k
    by_cases hkj : k < j
    · have hjle : ¬ a j ≤ prev k := not_le.mpr ((hprev_lt k).trans (ha hkj))
      have hjle2 : ¬ a j ≤ a k := not_le.mpr (ha hkj)
      rw [ite_eq_right hjle, ite_eq_right hjle2, ite_eq_left hkj.le]
    · by_cases heq : k = j
      · subst heq
        have hnot : ¬ a k ≤ prev k := not_le.mpr (hprev_lt k)
        rw [ite_eq_right hnot, ite_eq_left le_rfl, ite_eq_left le_rfl,
          div_self (tsub_pos_of_lt (hprev_lt k)).ne']
      · have hjk : j < k := lt_of_le_of_ne (not_lt.mp hkj) (Ne.symm heq)
        have hj_prev : a j ≤ prev k := by
          dsimp only [prev]
          split_ifs with hk0
          · omega
          · exact ha.monotone (by simp [Fin.le_def]; omega)
        rw [ite_eq_left hj_prev, ite_eq_right (not_le.mpr hjk)]
  rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_boole]
  have hcard : (Finset.univ.filter fun k : Fin m ↦ k ≤ j).card = j.1 + 1 := by
    let f : Fin (j.1 + 1) → Fin m := fun r ↦ ⟨r.1, Nat.lt_of_lt_of_le r.isLt j.isLt⟩
    have hf_inj : Function.Injective f := fun a b h ↦ Fin.ext (Fin.mk.inj h)
    have hset : (Finset.univ.filter fun k : Fin m ↦ k ≤ j) = Finset.univ.image f := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      constructor
      · intro hk; exact ⟨⟨k.1, Nat.lt_succ_of_le hk⟩, Fin.ext rfl⟩
      · rintro ⟨r, _, rfl⟩; exact Nat.le_of_lt_succ r.isLt
    rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  norm_cast

private lemma strictMono_canonicalTimeInterp (m : ℕ) (a : Fin m → ℝ≥0) (ha0 : ∀ j, 0 < a j)
    (ha : StrictMono a) :
    StrictMono (canonicalTimeInterp m a) := by
  by_cases hm : m = 0
  · intro x y hxy; simp [canonicalTimeInterp, hm, hxy]
  · intro x y hxy
    simp only [canonicalTimeInterp, hm, ↓reduceDIte]
    let prev : Fin m → ℝ≥0 := fun k ↦ if hk : k.1 = 0 then 0 else a ⟨k.1 - 1, by omega⟩
    have hprev_lt : ∀ k : Fin m, prev k < a k := fun k ↦ by
      dsimp only [prev]
      split_ifs with hk
      · exact ha0 k
      · exact ha (by simp [Fin.lt_def]; omega)
    let g : Fin m → ℝ≥0 → ℝ≥0 := fun k z ↦
      if z ≤ prev k then 0 else if z ≤ a k then (z - prev k) / (a k - prev k) else 1
    have hg_mono : ∀ k : Fin m, Monotone (g k) := by
      intro k u v huv
      dsimp only [g]
      by_cases hu1 : u ≤ prev k <;> by_cases hv1 : v ≤ prev k
      · rw [ite_eq_left hu1, ite_eq_left hv1]
      · rw [ite_eq_left hu1, ite_eq_right hv1]; split_ifs <;> simp
      · exact False.elim (hu1 (huv.trans hv1))
      · rw [ite_eq_right hu1, ite_eq_right hv1]
        by_cases hu2 : u ≤ a k <;> by_cases hv2 : v ≤ a k
        · rw [ite_eq_left hu2, ite_eq_left hv2]
          exact div_le_div_of_nonneg_right (tsub_le_tsub_right huv _) zero_le
        · rw [ite_eq_left hu2, ite_eq_right hv2, div_le_one (tsub_pos_of_lt (hprev_lt k))]
          exact tsub_le_tsub_right hu2 _
        · exact False.elim (hu2 (huv.trans hv2))
        · rw [ite_eq_right hu2, ite_eq_right hv2]
    let htail : ℝ≥0 → ℝ≥0 := fun z ↦
      if z ≤ a ⟨m - 1, by omega⟩ then 0 else z - a ⟨m - 1, by omega⟩
    have htail_mono : Monotone htail := by
      intro u v huv
      dsimp only [htail]
      split_ifs with hu hv hv
      · exact le_rfl
      · exact zero_le
      · exact False.elim (hu (huv.trans hv))
      · exact tsub_le_tsub_right huv _
    have hsum_le : ∑ k : Fin m, g k x ≤ ∑ k : Fin m, g k y :=
      Finset.sum_le_sum fun k _ ↦ hg_mono k hxy.le
    by_cases hy_tail : a ⟨m - 1, by omega⟩ < y
    · have htail_lt : htail x < htail y := by
        dsimp only [htail]
        rw [ite_eq_right (not_le.mpr hy_tail)]
        by_cases hx_tail : x ≤ a ⟨m - 1, by omega⟩
        · rw [ite_eq_left hx_tail]
          exact tsub_pos_of_lt hy_tail
        · rw [ite_eq_right hx_tail]
          exact tsub_lt_tsub_right_of_le (not_lt.mp (fun h ↦ hx_tail h.le)) hxy
      exact add_lt_add_of_le_of_lt hsum_le htail_lt
    · have hy_le_last : y ≤ a ⟨m - 1, by omega⟩ := not_lt.mp hy_tail
      have hne_set : (Finset.univ.filter fun k : Fin m ↦ y ≤ a k).Nonempty :=
        ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_le_last⟩⟩
      let k₀ : Fin m := (Finset.univ.filter fun k : Fin m ↦ y ≤ a k).min' hne_set
      have hk₀_mem := Finset.min'_mem (Finset.univ.filter fun k : Fin m ↦ y ≤ a k) hne_set
      have hy_le_k₀ : y ≤ a k₀ := (Finset.mem_filter.mp hk₀_mem).2
      have hprev_lt_y : prev k₀ < y := by
        dsimp only [prev]
        split_ifs with hk0
        · exact hxy.trans_le' zero_le
        · have hlt_k₀ : (⟨k₀.1 - 1, by omega⟩ : Fin m) < k₀ := by
            simp [Fin.lt_def]; omega
          by_contra hle
          have hmem' : (⟨k₀.1 - 1, by omega⟩ : Fin m) ∈
              Finset.univ.filter fun k : Fin m ↦ y ≤ a k :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩
          exact not_le_of_gt hlt_k₀ (Finset.min'_le _ _ hmem')
      have hk₀_lt : g k₀ x < g k₀ y := by
        dsimp only [g]
        have hden : 0 < a k₀ - prev k₀ := tsub_pos_of_lt (hprev_lt k₀)
        rw [ite_eq_right (not_le.mpr hprev_lt_y), ite_eq_left hy_le_k₀]
        by_cases hx_prev : x ≤ prev k₀
        · rw [ite_eq_left hx_prev]
          exact div_pos (tsub_pos_of_lt hprev_lt_y) hden
        · rw [ite_eq_right hx_prev, ite_eq_left (hxy.le.trans hy_le_k₀)]
          exact div_lt_div_of_pos_right
            (tsub_lt_tsub_right_of_le (not_lt.mp (fun h ↦ hx_prev h.le)) hxy) hden
      have hsum_lt : ∑ k : Fin m, g k x < ∑ k : Fin m, g k y :=
        Finset.sum_lt_sum (fun k _ ↦ hg_mono k hxy.le) ⟨k₀, Finset.mem_univ _, hk₀_lt⟩
      exact add_lt_add_of_lt_of_le hsum_lt (htail_mono hxy.le)

private lemma orderedChannelEventsOn_unif_canonical
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (f : List (ℝ≥0 × ι) → ℝ)
    (hf_scale : ∀ gtime : ℝ≥0 → ℝ≥0, gtime 0 = 0 → StrictMono gtime →
      ∀ l, f (l.map fun p ↦ (gtime p.1, p.2)) = f l)
    {t : ℝ≥0} (ht : 0 < t) (m : ℕ) (p : ℕ → ℝ≥0 × ι)
    (hp_mem : ∀ j ∈ Finset.range m, 0 < (p j).1 ∧ (p j).1 ≤ 1)
    (hp_inj : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m, i ≠ j → (p i).1 ≠ (p j).1) :
    f (orderedChannelEventsOn 0 t
        (unifToChannels (ι := ι) t (∑ j ∈ Finset.range m, Measure.dirac (p j)))) =
      f (List.ofFn fun k : Fin m ↦
        (((k.1 : ℝ≥0) + 1),
          (p (((List.finRange m).mergeSort
            (fun a b ↦ decide ((p a.1).1 ≤ (p b.1).1)))[k.1]'(by simp)).1).2)) := by
  rw [orderedChannelEventsOn_unifToChannels_eq ht m p hp_mem hp_inj]
  have hmul0 : (fun u : ℝ≥0 ↦ t * u) 0 = 0 := mul_zero t
  have hmul_sm : StrictMono (fun u : ℝ≥0 ↦ t * u) := strictMono_mul_left_of_pos ht
  rw [hf_scale _ hmul0 hmul_sm]
  have hr_eq : (List.range m).map p = (List.finRange m).map (fun j : Fin m ↦ p j.1) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp
  rw [hr_eq]
  let leqP : (ℝ≥0 × ι) → (ℝ≥0 × ι) → Bool := fun a b ↦ decide (a.1 ≤ b.1)
  let leqI : Fin m → Fin m → Bool := fun a b ↦ decide ((p a.1).1 ≤ (p b.1).1)
  rw [list_mergeSort_map leqI leqP (fun j : Fin m ↦ p j.1) (fun _ _ ↦ rfl)]
  let σ : List (Fin m) := (List.finRange m).mergeSort leqI
  have hσ_len : σ.length = m := by simp [σ]
  let a : Fin m → ℝ≥0 := fun k ↦ (p (σ[k.1]'(hσ_len.symm ▸ k.isLt)).1).1
  have ha0 : ∀ k : Fin m, 0 < a k := fun k ↦
    (hp_mem _ (Finset.mem_range.mpr (σ[k.1]'(hσ_len.symm ▸ k.isLt)).isLt)).1
  have hσ_perm : σ.Perm (List.finRange m) := List.mergeSort_perm _ _
  have hσ_nodup : σ.Nodup := hσ_perm.nodup_iff.mpr (List.nodup_finRange m)
  have hσ_sorted : σ.Pairwise (fun u v ↦ (p u.1).1 ≤ (p v.1).1) := by
    simpa [σ, leqI] using
      (List.pairwise_mergeSort' (r := fun u v : Fin m ↦ (p u.1).1 ≤ (p v.1).1)
        (List.finRange m))
  have ha_sm : StrictMono a := by
    intro j₁ j₂ hj
    have hle : a j₁ ≤ a j₂ :=
      List.pairwise_iff_getElem.mp hσ_sorted j₁.1 j₂.1
        (by simp [hσ_len]) (by simp [hσ_len]) hj
    have hne : a j₁ ≠ a j₂ := by
      intro heq
      have hidx_ne :
          (σ[j₁.1]'(hσ_len.symm ▸ j₁.isLt)).1 ≠ (σ[j₂.1]'(hσ_len.symm ▸ j₂.isLt)).1 := by
        intro hveq
        have hfin_eq : σ[j₁.1]'(hσ_len.symm ▸ j₁.isLt) = σ[j₂.1]'(hσ_len.symm ▸ j₂.isLt) :=
          Fin.ext hveq
        have hfin_idx : (⟨j₁.1, hσ_len.symm ▸ j₁.isLt⟩ : Fin σ.length) =
            ⟨j₂.1, hσ_len.symm ▸ j₂.isLt⟩ :=
          List.nodup_iff_injective_getElem.mp hσ_nodup hfin_eq
        exact (Fin.ne_of_lt hj) (Fin.ext (Fin.mk.inj hfin_idx))
      exact hp_inj _ (Finset.mem_range.mpr (σ[j₁.1]'(hσ_len.symm ▸ j₁.isLt)).isLt)
        _ (Finset.mem_range.mpr (σ[j₂.1]'(hσ_len.symm ▸ j₂.isLt)).isLt) hidx_ne heq
    exact lt_of_le_of_ne hle hne
  rw [← hf_scale (canonicalTimeInterp m a) (canonicalTimeInterp_zero m a)
    (strictMono_canonicalTimeInterp m a ha0 ha_sm), List.map_map]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hkm : k < m := by simpa using hk1
    simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply]
    refine Prod.ext ?_ rfl
    change canonicalTimeInterp m a (a ⟨k, hkm⟩) = (k : ℝ≥0) + 1
    exact canonicalTimeInterp_apply m a ha0 ha_sm ⟨k, hkm⟩

/-- Exact discrete uniformized expectation of a path-based observable `f` over `m` i.i.d.
`channelMarkMeasure r hr` draws, evaluated on canonical strictly increasing timestamps
`1, 2, ..., m`. -/
noncomputable def discreteJumpCoeff (r : ι → ℝ)
    (f : List (ℝ≥0 × ι) → ℝ) (m : ℕ) : ℝ :=
  ∑ es : Fin m → ι,
    (∏ j : Fin m, r (es j) / ∑ e : ι, r e) *
      f (List.ofFn fun j : Fin m ↦ (((j.1 : ℝ≥0) + 1), es j))

lemma discreteJumpCoeff_def (r : ι → ℝ)
    (f : List (ℝ≥0 × ι) → ℝ) (m : ℕ) :
    discreteJumpCoeff r f m =
      ∑ es : Fin m → ι,
        (∏ j : Fin m, r (es j) / ∑ e : ι, r e) *
          f (List.ofFn fun j : Fin m ↦ (((j.1 : ℝ≥0) + 1), es j)) := (rfl)

lemma discreteJumpCoeff_zero (r : ι → ℝ) (f : List (ℝ≥0 × ι) → ℝ) :
    discreteJumpCoeff r f 0 = f [] := by
  rw [discreteJumpCoeff_def, Fintype.sum_eq_single (fun j : Fin 0 ↦ Fin.elim0 j)]
  · simp [List.ofFn_zero]
  · intro es hes
    exact absurd (funext fun j ↦ Fin.elim0 j) hes

lemma discreteJumpCoeff_abs_le [Nonempty ι] (r : ι → ℝ)
    (hr : ∀ e, 0 < r e) (f : List (ℝ≥0 × ι) → ℝ) (C : ℝ) (hf : ∀ l, |f l| ≤ C) (m : ℕ) :
    |discreteJumpCoeff r f m| ≤ C := by
  let R : ℝ := ∑ e : ι, r e
  have hR : 0 < R := Finset.sum_pos (fun e _ ↦ hr e) Finset.univ_nonempty
  have hw_nn : ∀ es : Fin m → ι, 0 ≤ ∏ j : Fin m, r (es j) / R := fun es ↦
    Finset.prod_nonneg fun j _ ↦ div_nonneg (hr (es j)).le hR.le
  have hw_sum : ∑ es : Fin m → ι, (∏ j : Fin m, r (es j) / R) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) (e : ι) ↦ r e / R)]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [← Finset.sum_div]
    exact div_self hR.ne'
  have hC_nn : 0 ≤ C := (abs_nonneg (f [])).trans (hf [])
  rw [discreteJumpCoeff_def]
  calc |∑ es : Fin m → ι, (∏ j : Fin m, r (es j) / R) *
          f (List.ofFn fun j : Fin m ↦ (((j.1 : ℝ≥0) + 1), es j))|
      ≤ ∑ es : Fin m → ι,
          |(∏ j : Fin m, r (es j) / R) *
            f (List.ofFn fun j : Fin m ↦ (((j.1 : ℝ≥0) + 1), es j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ es : Fin m → ι, (∏ j : Fin m, r (es j) / R) *
          |f (List.ofFn fun j : Fin m ↦ (((j.1 : ℝ≥0) + 1), es j))| := by
        refine Finset.sum_congr rfl fun es _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hw_nn es)]
    _ ≤ ∑ es : Fin m → ι, (∏ j : Fin m, r (es j) / R) * C :=
        Finset.sum_le_sum fun es _ ↦ mul_le_mul_of_nonneg_left (hf _) (hw_nn es)
    _ = C := by rw [← Finset.sum_mul, hw_sum, one_mul]

end StreamAndDiscreteReduction

section PiHelpers

private lemma measure_pi_prod_eq_pi {m : ℕ} {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (U : Measure ℝ≥0) [IsProbabilityMeasure U]
    (ν : Measure ι) [IsProbabilityMeasure ν] :
    ((Measure.pi fun _ : Fin m ↦ U).prod (Measure.pi fun _ : Fin m ↦ ν)).map
        (fun p : (Fin m → ℝ≥0) × (Fin m → ι) ↦ fun j : Fin m ↦ (p.1 j, p.2 j)) =
      Measure.pi fun _ : Fin m ↦ U.prod ν := by
  cases nonempty_fintype ι
  symm
  refine Measure.pi_eq fun S hS ↦ ?_
  have hm : Measurable
      (fun p : (Fin m → ℝ≥0) × (Fin m → ι) ↦ fun j : Fin m ↦ (p.1 j, p.2 j)) :=
    measurable_pi_iff.mpr fun j ↦
      ((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  have hpre :
      (fun p : (Fin m → ℝ≥0) × (Fin m → ι) ↦ fun j : Fin m ↦ (p.1 j, p.2 j)) ⁻¹'
          Set.univ.pi S =
        {p : (Fin m → ℝ≥0) × (Fin m → ι) | ∀ j : Fin m, (p.1 j, p.2 j) ∈ S j} := by
    ext p; simp
  have hset_meas : MeasurableSet
      {p : (Fin m → ℝ≥0) × (Fin m → ι) | ∀ j : Fin m, (p.1 j, p.2 j) ∈ S j} :=
    hpre ▸ hm (MeasurableSet.univ_pi hS)
  rw [hpre, Measure.prod_apply_symm hset_meas]
  have hslice : ∀ e : Fin m → ι,
      (Measure.pi fun _ : Fin m ↦ U)
          ((fun x : Fin m → ℝ≥0 ↦ (x, e)) ⁻¹' {p | ∀ j, (p.1 j, p.2 j) ∈ S j}) =
        ∏ j : Fin m, U {u : ℝ≥0 | (u, e j) ∈ S j} := by
    intro e
    have hset : ((fun x : Fin m → ℝ≥0 ↦ (x, e)) ⁻¹' {p | ∀ j, (p.1 j, p.2 j) ∈ S j}) =
        Set.univ.pi fun j : Fin m ↦ {u : ℝ≥0 | (u, e j) ∈ S j} := by
      ext τ; simp
    rw [hset, Measure.pi_pi]
  simp_rw [hslice, lintegral_fintype, Measure.pi_singleton]
  have hswap :
      (∑ e : Fin m → ι, (∏ j : Fin m, U {u : ℝ≥0 | (u, e j) ∈ S j}) * ∏ j : Fin m, ν {e j}) =
        ∏ j : Fin m, ∑ a : ι, U {u : ℝ≥0 | (u, a) ∈ S j} * ν {a} := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun j a ↦ U {u : ℝ≥0 | (u, a) ∈ S j} * ν {a})).symm
  rw [hswap]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Measure.prod_apply_symm (hS j), lintegral_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1

private lemma map_perm_measure_pi {m : ℕ} {ι : Type*} [MeasurableSpace ι]
    (ν : Measure ι) [IsProbabilityMeasure ν] (π : Equiv.Perm (Fin m)) :
    (Measure.pi fun _ : Fin m ↦ ν).map (fun e : Fin m → ι ↦ fun j : Fin m ↦ e (π j)) =
      Measure.pi fun _ : Fin m ↦ ν := by
  symm
  refine Measure.pi_eq fun S hS ↦ ?_
  have hm : Measurable (fun e : Fin m → ι ↦ fun j : Fin m ↦ e (π j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (π j)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  have hpre : (fun e : Fin m → ι ↦ fun j : Fin m ↦ e (π j)) ⁻¹' Set.univ.pi S =
      Set.univ.pi fun k : Fin m ↦ S (π.symm k) := by
    ext e
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h k ↦ by simpa using h (π.symm k), fun h j ↦ by simpa using h (π j)⟩
  rw [hpre, Measure.pi_pi]
  exact Equiv.prod_comp π.symm (fun j ↦ ν (S j))

end PiHelpers

section DiscreteReduction

variable {ι : Type*} [Fintype ι]

/-- **Generic Poisson Uniformization Power-Series Theorem**:
for any finite positive-rate channel system `r : ι → ℝ`, any bounded observable `f` on event
streams that is invariant under strictly monotone time rescalings fixing `0` and measurable as a
function of `orderedChannelEventsOn 0 t η`, its continuous-time expectation under
`poissonPiMeasure r` at time `t : ℝ≥0` equals the convergent Poisson power series with
time-independent discrete uniformized coefficients `discreteJumpCoeff r f m`. -/
theorem integral_orderedChannelEventsOn_poissonPiMeasure
    [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (r : ι → ℝ) (hr : ∀ e, 0 < r e) (f : List (ℝ≥0 × ι) → ℝ)
    (C : ℝ) (hf_bound : ∀ l, |f l| ≤ C)
    (hf_scale : ∀ gtime : ℝ≥0 → ℝ≥0, gtime 0 = 0 → StrictMono gtime →
      ∀ l, f (l.map fun p ↦ (gtime p.1, p.2)) = f l)
    (hf_meas : ∀ t : ℝ≥0, Measurable fun η : ι → Measure ℝ≥0 ↦ f (orderedChannelEventsOn 0 t η))
    (t : ℝ≥0) :
    (∫ η : ι → Measure ℝ≥0, f (orderedChannelEventsOn 0 t η) ∂(poissonPiMeasure r)) =
      ∑' m : ℕ,
        Real.exp (-((∑ e : ι, r e) * (t : ℝ))) *
          (((∑ e : ι, r e) * (t : ℝ)) ^ m / (m ! : ℝ)) *
          discreteJumpCoeff r f m := by
  let R : ℝ := ∑ e : ι, r e
  have hR_pos : 0 < R := Finset.sum_pos (fun e _ ↦ hr e) Finset.univ_nonempty
  by_cases ht : t = 0
  · subst ht
    simp_rw [orderedChannelEventsOn_zero, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, one_mul, NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero,
      one_mul]
    rw [tsum_eq_single 0]
    · simp [discreteJumpCoeff_zero]
    · intro m hm
      simp [hm]
  · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht
    have hres_eq :
        (fun η : ι → Measure ℝ≥0 ↦ f (orderedChannelEventsOn 0 t η)) =
          (fun η : ι → Measure ℝ≥0 ↦ f (orderedChannelEventsOn 0 t η)) ∘
            (fun η e ↦ (η e).restrict (Ioc 0 t)) := by
      funext η; simp [orderedChannelEventsOn_restrict_Ioc]
    have hident := identDistrib_restrict_Ioc_unifChannelMeasure r hr ht_pos
    have hmap_poi :
        (∫ η : ι → Measure ℝ≥0, f (orderedChannelEventsOn 0 t η) ∂(poissonPiMeasure r)) =
          ∫ ξ : Measure (ℝ≥0 × ι), f (orderedChannelEventsOn 0 t (unifToChannels t ξ))
            ∂(unifChannelMeasure r hr t) := by
      conv_lhs => rw [hres_eq]
      exact (hident.comp (hf_meas t)).integral_eq
    rw [hmap_poi, unifChannelMeasure_def, finitePoissonLaw_eq_map_prod_infinitePi]
    let Φ : ℕ × (ℕ → ℝ≥0 × ι) → Measure (ℝ≥0 × ι) :=
      fun mp ↦ ∑ j ∈ Finset.range mp.1, Measure.dirac (mp.2 j)
    have hΦ_meas : Measurable Φ :=
      measurable_from_prod_countable_right fun n ↦
        Finset.measurable_sum (Finset.range n) fun j _ ↦
          Measure.measurable_dirac.comp (measurable_pi_apply j)
    let g_unif : Measure (ℝ≥0 × ι) → ℝ :=
      fun ξ ↦ f (orderedChannelEventsOn 0 t (unifToChannels t ξ))
    have hg_unif_meas : Measurable g_unif := (hf_meas t).comp (measurable_unifToChannels t)
    rw [integral_map hΦ_meas.aemeasurable hg_unif_meas.aestronglyMeasurable]
    let P_inf : Measure (ℕ → ℝ≥0 × ι) := Measure.infinitePi fun _ ↦ unifSpaceMeasure r hr
    have hC_nn : 0 ≤ C := (abs_nonneg (f [])).trans (hf_bound [])
    have hg_int : Integrable (fun mp : ℕ × (ℕ → ℝ≥0 × ι) ↦ g_unif (Φ mp))
        ((poissonMeasure (unifTotalRate r hr t)).prod P_inf) := by
      refine Integrable.of_bound (hg_unif_meas.comp hΦ_meas).aestronglyMeasurable C ?_
      exact ae_of_all _ fun mp ↦ by rw [Real.norm_eq_abs]; exact hf_bound _
    rw [integral_prod _ hg_int]
    have hinner : ∀ m : ℕ,
        (∫ p : ℕ → ℝ≥0 × ι, g_unif (Φ (m, p)) ∂P_inf) = discreteJumpCoeff r f m := by
      intro m
      let idxSort : (Fin m → ℝ≥0) → List (Fin m) :=
        fun τ ↦ (List.finRange m).mergeSort (fun a b ↦ decide (τ a ≤ τ b))
      let cellIdx := Fin m → Fin m → Bool
      let h_canon : (Fin m → ℝ≥0 × ι) → ℝ := fun q ↦
        f (List.ofFn fun k : Fin m ↦
          (((k.1 : ℝ≥0) + 1), (q ((idxSort (fun j ↦ (q j).1))[k.1]'(by simp [idxSort]))).2))
      have hh_canon_meas : Measurable h_canon := by
        let cell : cellIdx → Set (Fin m → ℝ≥0 × ι) := fun cmp ↦
          {q | ∀ i j : Fin m, decide ((q i).1 ≤ (q j).1) = cmp i j}
        have hcell_meas : ∀ c : cellIdx, MeasurableSet (cell c) := by
          intro c
          have heq : cell c = ⋂ i : Fin m, ⋂ j : Fin m,
              {q : Fin m → ℝ≥0 × ι | decide ((q i).1 ≤ (q j).1) = c i j} := by
            ext q; simp [cell]
          rw [heq]
          refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
          have hle : MeasurableSet {q : Fin m → ℝ≥0 × ι | (q i).1 ≤ (q j).1} :=
            measurableSet_le (measurable_fst.comp (measurable_pi_apply i))
              (measurable_fst.comp (measurable_pi_apply j))
          cases hcij : c i j
          · convert hle.compl using 1; ext q; simp
          · convert hle using 1; ext q; simp
        have hcell_cov : ⋃ c : cellIdx, cell c = Set.univ := by
          ext q
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          exact ⟨fun i j ↦ decide ((q i).1 ≤ (q j).1), fun _ _ ↦ rfl⟩
        refine measurable_of_countable_cover cell hcell_meas hcell_cov h_canon
          (fun c q ↦ f (List.ofFn fun k : Fin m ↦
            (((k.1 : ℝ≥0) + 1),
              (q (((List.finRange m).mergeSort (fun a b ↦ c a b))[k.1]'(by simp))).2)))
          (fun c ↦ ?_) (fun c q hq ↦ ?_)
        · let π : List (Fin m) := (List.finRange m).mergeSort (fun a b ↦ c a b)
          let idxMap : (Fin m → ℝ≥0 × ι) → (Fin m → ι) := fun q k ↦
            (q (π[k.1]'(by simp [π]))).2
          have hm_idx : Measurable idxMap :=
            measurable_pi_iff.mpr fun k ↦ measurable_snd.comp (measurable_pi_apply _)
          let g : (Fin m → ι) → ℝ :=
            fun es ↦ f (List.ofFn fun k : Fin m ↦ (((k.1 : ℝ≥0) + 1), es k))
          have hm_f : Measurable g := by
            classical
            intro s _
            let F : Finset (Fin m → ι) := Finset.univ.filter fun es ↦ g es ∈ s
            have hpre : g ⁻¹' s = ⋃ es ∈ F, ({es} : Set (Fin m → ι)) := by
              ext es; simp [F]
            rw [hpre]
            exact Finset.measurableSet_biUnion F fun es _ ↦ measurableSet_singleton es
          exact hm_f.comp hm_idx
        · have hsort_eq : idxSort (fun j ↦ (q j).1) =
              (List.finRange m).mergeSort (fun a b ↦ c a b) := by
            dsimp only [idxSort]
            congr 1
            funext a b
            exact hq a b
          simp only [h_canon, hsort_eq]
      have hae_eq :
          (fun p : ℕ → ℝ≥0 × ι ↦ g_unif (Φ (m, p))) =ᵐ[P_inf]
            (fun p : ℕ → ℝ≥0 × ι ↦ h_canon (fun j : Fin m ↦ p j.1)) := by
        filter_upwards [ae_distinct_mem_Ioc_infinitePi r hr] with p ⟨hp1, hp2⟩
        dsimp only [g_unif, Φ, h_canon]
        exact orderedChannelEventsOn_unif_canonical f hf_scale ht_pos m p
          (fun j _ ↦ hp1 j) (fun i _ j _ hne ↦ hp2 i j hne)
      rw [integral_congr_ae hae_eq]
      have hm_proj : Measurable (fun p : ℕ → ℝ≥0 × ι ↦ fun j : Fin m ↦ p j.1) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1
      have hmap_proj : P_inf.map (fun p : ℕ → ℝ≥0 × ι ↦ fun j : Fin m ↦ p j.1) =
          Measure.pi fun _ : Fin m ↦ unifSpaceMeasure r hr := by
        rw [← Measure.infinitePi_eq_pi]
        exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
      rw [← integral_map hm_proj.aemeasurable hh_canon_meas.aestronglyMeasurable, hmap_proj,
        unifSpaceMeasure_def, ← measure_pi_prod_eq_pi]
      let P_τ : Measure (Fin m → ℝ≥0) := Measure.pi fun _ : Fin m ↦ unifTimeMeasure
      let P_e : Measure (Fin m → ι) := Measure.pi fun _ : Fin m ↦ channelMarkMeasure r hr
      let ψ : (Fin m → ℝ≥0) × (Fin m → ι) → (Fin m → ℝ≥0 × ι) :=
        fun q j ↦ (q.1 j, q.2 j)
      have hψ_meas : Measurable ψ :=
        measurable_pi_iff.mpr fun j ↦
          ((measurable_pi_apply j).comp measurable_fst).prodMk
            ((measurable_pi_apply j).comp measurable_snd)
      have hh_int : Integrable (fun q : (Fin m → ℝ≥0) × (Fin m → ι) ↦ h_canon (ψ q))
          (P_τ.prod P_e) := by
        refine Integrable.of_bound (hh_canon_meas.comp hψ_meas).aestronglyMeasurable C ?_
        exact ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hf_bound _
      rw [integral_map hψ_meas.aemeasurable hh_canon_meas.aestronglyMeasurable,
        integral_prod _ hh_int]
      have hinner_e : ∀ τ : Fin m → ℝ≥0,
          (∫ e : Fin m → ι, h_canon (ψ (τ, e)) ∂P_e) = discreteJumpCoeff r f m := by
        intro τ
        let σ := idxSort τ
        have hσ_perm : σ.Perm (List.finRange m) := List.mergeSort_perm _ _
        have hσ_len : σ.length = m := by simp [σ, idxSort]
        let getIdx : Fin m → Fin m := fun k ↦ σ[k.1]'(hσ_len.symm ▸ k.isLt)
        have hgetIdx_inj : Function.Injective getIdx := by
          intro k₁ k₂ heq
          have hnd : σ.Nodup := hσ_perm.nodup_iff.mpr (List.nodup_finRange m)
          have hfin_idx : (⟨k₁.1, hσ_len.symm ▸ k₁.isLt⟩ : Fin σ.length) =
              ⟨k₂.1, hσ_len.symm ▸ k₂.isLt⟩ :=
            List.nodup_iff_injective_getElem.mp hnd heq
          exact Fin.ext (Fin.mk.inj hfin_idx)
        have hgetIdx_bij : Function.Bijective getIdx :=
          (Fintype.bijective_iff_injective_and_card getIdx).mpr ⟨hgetIdx_inj, rfl⟩
        let π : Equiv.Perm (Fin m) := Equiv.ofBijective getIdx hgetIdx_bij
        let g : (Fin m → ι) → ℝ :=
          fun e' ↦ f (List.ofFn fun k : Fin m ↦ (((k.1 : ℝ≥0) + 1), e' k))
        have hg_meas : Measurable g := by
          classical
          intro s _
          let F : Finset (Fin m → ι) := Finset.univ.filter fun e' ↦ g e' ∈ s
          have hpre : g ⁻¹' s = ⋃ e' ∈ F, ({e'} : Set (Fin m → ι)) := by
            ext e'; simp [F]
          rw [hpre]
          exact Finset.measurableSet_biUnion F fun e' _ ↦ measurableSet_singleton e'
        have hperm_canon : (fun e : Fin m → ι ↦ h_canon (ψ (τ, e))) =
            fun e : Fin m → ι ↦ g (fun k : Fin m ↦ e (π k)) := by
          funext e
          dsimp only [g, h_canon, ψ, σ, π, Equiv.ofBijective_apply, getIdx]
        have hm_perm : Measurable (fun e : Fin m → ι ↦ fun k : Fin m ↦ e (π k)) :=
          measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (π k)
        rw [hperm_canon, ← integral_map hm_perm.aemeasurable hg_meas.aestronglyMeasurable,
          map_perm_measure_pi _ π, integral_fintype Integrable.of_finite]
        rw [discreteJumpCoeff_def]
        refine Finset.sum_congr rfl fun es _ ↦ ?_
        simp only [Measure.real, Measure.pi_singleton, channelMarkMeasure_singleton,
          smul_eq_mul]
        rw [ENNReal.toReal_prod]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        exact ENNReal.toReal_ofReal (div_nonneg (hr (es j)).le hR_pos.le)
      simp_rw [hinner_e, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, one_mul]
    have houter_congr :
        (fun m : ℕ ↦ ∫ p : ℕ → ℝ≥0 × ι, g_unif (Φ (m, p)) ∂P_inf) =
          fun m : ℕ ↦ discreteJumpCoeff r f m := funext hinner
    rw [houter_congr, integral_poissonMeasure]
    refine tsum_congr fun m ↦ ?_
    rw [unifTotalRate_coe, smul_eq_mul, mul_div_assoc]

end DiscreteReduction

/-! ### 2. Forward Quality Series Representation & Poisson Generating-Function Uniqueness -/

section ForwardSeriesAndUniqueness

/-- Exact discrete uniformized probability coefficient of state `q : Option (Fin k)` at node `i`
after `m` jumps in the continuous-time fresh-packet ($\lambda_e = \infty$) forward gossip chain. -/
noncomputable def forwardDiscreteQualityCoeff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} [NeZero k]
    (rate : ℝ) (M : QualityChain k) (i : V) (q : Option (Fin k)) (m : ℕ) : ℝ :=
  discreteJumpCoeff (fwdEdgeRate G rate)
    (fun l ↦ ((freshQualityStatePMF G M l).map (· i) q).toReal) m

lemma forwardDiscreteQualityCoeff_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} [NeZero k]
    (rate : ℝ) (M : QualityChain k) (i : V) (q : Option (Fin k)) (m : ℕ) :
    forwardDiscreteQualityCoeff G rate M i q m =
      discreteJumpCoeff (fwdEdgeRate G rate)
        (fun l ↦ ((freshQualityStatePMF G M l).map (· i) q).toReal) m := (rfl)

/-- **Poisson Power-Series Expansion of `forwardQualityProb`**:
under `forwardPoissonMeasure G rate` ($\lambda > 0$), for every node `i`, horizon `t ≥ 0`, and
quality state `q : Option (Fin k)`,
$$\mathbb{P}_{\mathrm{fwd}}[S_i(t) = q] = \sum_{m = 0}^{\infty} e^{-R t} \frac{(R t)^m}{m!}
  \cdot \mathrm{forwardDiscreteQualityCoeff}\, G\, \mathrm{rate}\, M\, i\, q\, m.$$ -/
theorem forwardQualityProb_eq_tsum_poisson {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} [NeZero k]
    {rate : ℝ} (hrate : 0 < rate) (M : QualityChain k) (i : V) (t : ℝ≥0)
    (q : Option (Fin k)) :
    forwardQualityProb G rate M i t q =
      ∑' m : ℕ,
        Real.exp (-(fwdTotalRate G rate * (t : ℝ))) *
          ((fwdTotalRate G rate * (t : ℝ)) ^ m / (m ! : ℝ)) *
          forwardDiscreteQualityCoeff G rate M i q m := by
  let f : List (ℝ≥0 × FwdEdge G) → ℝ :=
    fun l ↦ ((freshQualityStatePMF G M l).map (· i) q).toReal
  have hf_bound : ∀ l, |f l| ≤ 1 := fun l ↦ by
    have hnn : 0 ≤ f l := ENNReal.toReal_nonneg
    have hle : f l ≤ 1 := by
      have h1 : (freshQualityStatePMF G M l).map (· i) q ≤ 1 := PMF.coe_le_one _ q
      exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one
    rw [abs_of_nonneg hnn]
    exact hle
  have hf_scale : ∀ gtime : ℝ≥0 → ℝ≥0, gtime 0 = 0 → StrictMono gtime →
      ∀ l, f (l.map fun p ↦ (gtime p.1, p.2)) = f l := by
    intro gtime hg0 hg l
    dsimp only [f]
    rw [freshQualityStatePMF_map_time G M gtime hg0 hg l i]
  have hf_meas : ∀ s : ℝ≥0,
      Measurable fun η : FwdEdge G → Measure ℝ≥0 ↦ f (orderedChannelEventsOn 0 s η) := by
    intro s
    have hcongr : (fun η : FwdEdge G → Measure ℝ≥0 ↦ f (orderedChannelEventsOn 0 s η)) =
        fun η ↦ forwardQualityCondProb G M i s η q := by
      funext η
      dsimp only [f]
      rw [orderedChannelEventsOn_fwdEdge_eq, ← orderedTimedEvents_def]
      rfl
    rw [hcongr]
    exact measurable_forwardQualityCondProb G M i s q
  have : Nonempty (FwdEdge G) := ⟨FwdEdge.fromSource G (Classical.arbitrary V)⟩
  have hmain := integral_orderedChannelEventsOn_poissonPiMeasure
    (fwdEdgeRate G rate) (fwdEdgeRate_pos G hrate) f 1 hf_bound hf_scale hf_meas t
  have hlhs : (∫ η : FwdEdge G → Measure ℝ≥0, f (orderedChannelEventsOn 0 t η)
      ∂(poissonPiMeasure (fwdEdgeRate G rate))) = forwardQualityProb G rate M i t q := by
    rw [← forwardPoissonMeasure_eq_poissonPiMeasure, forwardQualityProb_def]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    dsimp only [f]
    rw [orderedChannelEventsOn_fwdEdge_eq, ← orderedTimedEvents_def]
    rfl
  rw [hlhs] at hmain
  have hcoeff : ∀ m : ℕ, discreteJumpCoeff (fwdEdgeRate G rate) f m =
      forwardDiscreteQualityCoeff G rate M i q m := fun _ ↦ rfl
  simp_rw [← fwdTotalRate_def, hcoeff] at hmain
  exact hmain

private lemma factorial_le_factorial_add (k j : ℕ) : (j ! : ℝ) ≤ ((j + (k + 1)) ! : ℝ) := by
  exact_mod_cast Nat.factorial_le (by omega)

/-- **Poisson Generating-Function Uniqueness**:
if two bounded sequences `a, b : ℕ → ℝ` produce equal Poisson-weighted series
$\sum_{m \ge 0} e^{-R t} \frac{(R t)^m}{m!} a(m) = \sum_{m \ge 0} e^{-R t} \frac{(R t)^m}{m!} b(m)$
for all sufficiently small `t > 0` (in particular, for all `t : ℝ≥0` with `0 < t`), where `R > 0`,
then `a m = b m` for every `m : ℕ`. -/
theorem eq_of_poisson_series_eq {R C : ℝ} (hR : 0 < R) (a b : ℕ → ℝ)
    (ha : ∀ m, |a m| ≤ C) (hb : ∀ m, |b m| ≤ C)
    (heq : ∀ t : ℝ≥0, 0 < t →
      (∑' m : ℕ, Real.exp (-(R * (t : ℝ))) * ((R * (t : ℝ)) ^ m / (m ! : ℝ)) * a m) =
        ∑' m : ℕ, Real.exp (-(R * (t : ℝ))) * ((R * (t : ℝ)) ^ m / (m ! : ℝ)) * b m) :
    ∀ m : ℕ, a m = b m := by
  let d : ℕ → ℝ := fun m ↦ a m - b m
  have hd_bound : ∀ m, |d m| ≤ 2 * C := fun m ↦ by
    calc |a m - b m| ≤ |a m| + |b m| := abs_sub _ _
      _ ≤ C + C := add_le_add (ha m) (hb m)
      _ = 2 * C := by ring
  have hC_nn : 0 ≤ C := (abs_nonneg (a 0)).trans (ha 0)
  have hsum_d : ∀ x : ℝ, 0 < x → (∑' m : ℕ, d m * (x ^ m / (m ! : ℝ))) = 0 := by
    intro x hx
    let t : ℝ≥0 := ⟨x / R, div_nonneg hx.le hR.le⟩
    have ht : 0 < t := NNReal.coe_pos.mp (div_pos hx hR)
    have hRt : R * (t : ℝ) = x := mul_div_cancel₀ x hR.ne'
    have hts := heq t ht
    rw [hRt] at hts
    have hsum_a : Summable (fun m : ℕ ↦ Real.exp (-x) * (x ^ m / (m ! : ℝ)) * a m) := by
      refine Summable.of_norm_bounded (g := fun m : ℕ ↦ (Real.exp (-x) * C) * (x ^ m / (m ! : ℝ)))
        ((Real.summable_pow_div_factorial x).mul_left _) fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-x)),
        abs_of_nonneg (div_nonneg (pow_nonneg hx.le m) (Nat.cast_nonneg _))]
      calc Real.exp (-x) * (x ^ m / (m ! : ℝ)) * |a m|
          ≤ Real.exp (-x) * (x ^ m / (m ! : ℝ)) * C :=
            mul_le_mul_of_nonneg_left (ha m) (mul_nonneg (Real.exp_pos _).le
              (div_nonneg (pow_nonneg hx.le m) (Nat.cast_nonneg _)))
        _ = (Real.exp (-x) * C) * (x ^ m / (m ! : ℝ)) := by ring
    have hsum_b : Summable (fun m : ℕ ↦ Real.exp (-x) * (x ^ m / (m ! : ℝ)) * b m) := by
      refine Summable.of_norm_bounded (g := fun m : ℕ ↦ (Real.exp (-x) * C) * (x ^ m / (m ! : ℝ)))
        ((Real.summable_pow_div_factorial x).mul_left _) fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-x)),
        abs_of_nonneg (div_nonneg (pow_nonneg hx.le m) (Nat.cast_nonneg _))]
      calc Real.exp (-x) * (x ^ m / (m ! : ℝ)) * |b m|
          ≤ Real.exp (-x) * (x ^ m / (m ! : ℝ)) * C :=
            mul_le_mul_of_nonneg_left (hb m) (mul_nonneg (Real.exp_pos _).le
              (div_nonneg (pow_nonneg hx.le m) (Nat.cast_nonneg _)))
        _ = (Real.exp (-x) * C) * (x ^ m / (m ! : ℝ)) := by ring
    have hsub := congrArg (Real.exp x * ·) (sub_eq_zero.mpr hts)
    rw [mul_zero, ← hsum_a.tsum_sub hsum_b] at hsub
    have hterm : (fun m : ℕ ↦ d m * (x ^ m / (m ! : ℝ))) =
        fun m : ℕ ↦ Real.exp x * (Real.exp (-x) * (x ^ m / (m ! : ℝ)) * a m -
          Real.exp (-x) * (x ^ m / (m ! : ℝ)) * b m) := by
      funext m
      have hexp : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      dsimp only [d]
      calc (a m - b m) * (x ^ m / (m ! : ℝ))
          = (Real.exp x * Real.exp (-x)) * ((a m - b m) * (x ^ m / (m ! : ℝ))) := by
            rw [hexp, one_mul]
        _ = Real.exp x * (Real.exp (-x) * (x ^ m / (m ! : ℝ)) * a m -
              Real.exp (-x) * (x ^ m / (m ! : ℝ)) * b m) := by ring
    rw [hterm, tsum_mul_left]
    exact hsub
  suffices hd0 : ∀ k : ℕ, d k = 0 by
    intro m
    exact sub_eq_zero.mp (hd0 m)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_contra hne
    let M : ℝ := 2 * C * Real.exp 1
    have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg zero_le_two hC_nn) (Real.exp_pos 1).le
    have hdk_pos : 0 < |d k / (k ! : ℝ)| :=
      abs_pos.mpr (div_ne_zero hne (Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'))
    let x : ℝ := min 1 (|d k / (k ! : ℝ)| / (2 * M + 1))
    have hx_pos : 0 < x := lt_min zero_lt_one (div_pos hdk_pos (by linarith))
    have hx_le_one : x ≤ 1 := min_le_left _ _
    have hx_le_frac : x ≤ |d k / (k ! : ℝ)| / (2 * M + 1) := min_le_right _ _
    have hsumm : Summable (fun m : ℕ ↦ d m * (x ^ m / (m ! : ℝ))) := by
      refine Summable.of_norm_bounded (g := fun m : ℕ ↦ (2 * C) * (x ^ m / (m ! : ℝ)))
        ((Real.summable_pow_div_factorial x).mul_left _) fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hx_pos.le m)
        (Nat.cast_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hd_bound m)
        (div_nonneg (pow_nonneg hx_pos.le m) (Nat.cast_nonneg _))
    have hsplit := hsumm.sum_add_tsum_nat_add (k + 1)
    rw [hsum_d x hx_pos] at hsplit
    have hprefix : (∑ m ∈ Finset.range (k + 1), d m * (x ^ m / (m ! : ℝ))) =
        d k * (x ^ k / (k ! : ℝ)) := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
      intro j hj
      rw [ih j (Finset.mem_range.mp hj), zero_mul]
    rw [hprefix] at hsplit
    have htail_eq :
        (∑' j : ℕ, d (j + (k + 1)) * (x ^ (j + (k + 1)) / ((j + (k + 1)) ! : ℝ))) =
          x ^ k * (x * ∑' j : ℕ, d (j + (k + 1)) * (x ^ j / ((j + (k + 1)) ! : ℝ))) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      rw [show j + (k + 1) = k + (j + 1) by omega, pow_add, pow_add, pow_one]
      ring
    rw [htail_eq] at hsplit
    have hdiv :
        d k / (k ! : ℝ) + x * ∑' j : ℕ, d (j + (k + 1)) * (x ^ j / ((j + (k + 1)) ! : ℝ)) = 0 := by
      have hxk : x ^ k ≠ 0 := (pow_pos hx_pos k).ne'
      apply mul_left_cancel₀ hxk
      rw [mul_zero]
      calc x ^ k * (d k / (k ! : ℝ) +
              x * ∑' j : ℕ, d (j + (k + 1)) * (x ^ j / ((j + (k + 1)) ! : ℝ)))
          = d k * (x ^ k / (k ! : ℝ)) +
              x ^ k * (x * ∑' j : ℕ, d (j + (k + 1)) * (x ^ j / ((j + (k + 1)) ! : ℝ))) := by ring
        _ = 0 := hsplit
    have htail_summ :
        Summable (fun j : ℕ ↦ d (j + (k + 1)) * (x ^ j / ((j + (k + 1)) ! : ℝ))) := by
      refine Summable.of_norm_bounded (g := fun j : ℕ ↦ (2 * C) * ((1 : ℝ) ^ j / (j ! : ℝ)))
        ((Real.summable_pow_div_factorial 1).mul_left _) fun j ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hx_pos.le j)
        (Nat.cast_nonneg _))]
      have hpow : x ^ j ≤ (1 : ℝ) ^ j := pow_le_pow_left₀ hx_pos.le hx_le_one j
      have hdiv_le : x ^ j / ((j + (k + 1)) ! : ℝ) ≤ (1 : ℝ) ^ j / (j ! : ℝ) :=
        div_le_div₀ (by positivity) hpow (by positivity) (factorial_le_factorial_add k j)
      exact mul_le_mul (hd_bound _) hdiv_le (by positivity) (mul_nonneg zero_le_two hC_nn)
    have htail_abs :
        |∑' j : ℕ, d (j + (k + 1)) * (x ^ j / ((j + (k + 1)) ! : ℝ))| ≤ M := by
      calc |∑' j : ℕ, d (j + (k + 1)) * (x ^ j / ((j + (k + 1)) ! : ℝ))|
          ≤ ∑' j : ℕ, |d (j + (k + 1)) * (x ^ j / ((j + (k + 1)) ! : ℝ))| :=
            norm_tsum_le_tsum_norm htail_summ.norm
        _ ≤ ∑' j : ℕ, (2 * C) * ((1 : ℝ) ^ j / (j ! : ℝ)) := by
            refine htail_summ.norm.tsum_le_tsum (fun j ↦ ?_)
              ((Real.summable_pow_div_factorial 1).mul_left _)
            rw [abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hx_pos.le j) (Nat.cast_nonneg _))]
            have hpow : x ^ j ≤ (1 : ℝ) ^ j := pow_le_pow_left₀ hx_pos.le hx_le_one j
            have hdiv_le : x ^ j / ((j + (k + 1)) ! : ℝ) ≤ (1 : ℝ) ^ j / (j ! : ℝ) :=
              div_le_div₀ (by positivity) hpow (by positivity) (factorial_le_factorial_add k j)
            exact mul_le_mul (hd_bound _) hdiv_le (by positivity) (mul_nonneg zero_le_two hC_nn)
        _ = 2 * C * ∑' j : ℕ, (1 : ℝ) ^ j / (j ! : ℝ) := tsum_mul_left
        _ = M := by
            have hexp1 : (∑' j : ℕ, (1 : ℝ) ^ j / (j ! : ℝ)) = Real.exp 1 := by
              simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).tsum_eq
            rw [hexp1]
    have hdk_eq :
        d k / (k ! : ℝ) = -(x * ∑' j : ℕ, d (j + (k + 1)) * (x ^ j / ((j + (k + 1)) ! : ℝ))) :=
      eq_neg_of_add_eq_zero_left hdiv
    have hcontr : |d k / (k ! : ℝ)| ≤ |d k / (k ! : ℝ)| / 2 := by
      calc |d k / (k ! : ℝ)|
          = |-(x * ∑' j : ℕ, d (j + (k + 1)) * (x ^ j / ((j + (k + 1)) ! : ℝ)))| := by
              rw [hdk_eq]
        _ = x * |∑' j : ℕ, d (j + (k + 1)) * (x ^ j / ((j + (k + 1)) ! : ℝ))| := by
            rw [abs_neg, abs_mul, abs_of_pos hx_pos]
        _ ≤ x * M := mul_le_mul_of_nonneg_left htail_abs hx_pos.le
        _ ≤ (|d k / (k ! : ℝ)| / (2 * M + 1)) * M := mul_le_mul_of_nonneg_right hx_le_frac hM_nn
        _ ≤ |d k / (k ! : ℝ)| / 2 := by
            rw [div_mul_eq_mul_div]
            rw [div_le_div_iff₀ (by positivity) zero_lt_two]
            nlinarith [hdk_pos, hM_nn]
    linarith [hdk_pos]

end ForwardSeriesAndUniqueness

end Papers.arxiv_2501_13086
