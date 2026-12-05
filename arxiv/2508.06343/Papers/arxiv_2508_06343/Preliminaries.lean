module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Václav Blažej, Michał Dębski, Zbigniew
   Lonc, Marta Piecyk, Paweł Rzążewski, "On Approximate MMS Allocations on Restricted Graph
   Classes", arXiv:2508.06343, https://arxiv.org/abs/2508.06343. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06343.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Section 2: Packings, Partitions, and Heavy-Item Reduction

This module formalizes Section 2 (`Preliminaries`) of Blažej, Dębski, Lonc, Piecyk, and
Rzążewski, *On Approximate MMS Allocations on Restricted Graph Classes* (`arXiv:2508.06343`):

- **Lemma 1 (`\label{prop_old}`, Lonc 2023)**:
  - `exists_partition_extending_packing`: on a connected graph `G`, every `(G, n)`-packing extends
    to a `(G, n)`-partition by absorbing uncovered vertices along edges.
  - `pmms_eq_mms_of_connected`: `pmms^{(n)}(G, u) = mms^{(n)}(G, u)` for every connected `G`.
  - `exists_approxMMSAllocation_iff_approxPMMSAllocation`: an `α`-mms-allocation exists iff an
    `α`-pmms-allocation exists on a connected graph `G`.
- **Lemma 2 & Algorithm 1**:
  - `heavy_reduction_claim`: the inner Claim (`main.tex:381-383`) establishing `α`-mms-boundedness
    on each connected component `G_j` of `G - X`.
  - `exists_approxPMMSAllocation_of_bounded_atMostTypes` and
    `exists_approxPMMSAllocation_of_bounded`: reducing arbitrary instances on `G` to
    `α`-mms-bounded instances on connected induced subgraphs of `G` (with or without a bound on
    agent types).
-/

public section

namespace Papers.arxiv_2508_06343

open Finset

section Lemma1

variable {V : Type*} {G : SimpleGraph V}

/-- In a connected graph, any nonempty proper subset `U ⊂ Finset.univ` has an edge crossing from
`U` to `Uᶜ`. -/
private lemma exists_adj_of_nonempty_of_ne_univ [Fintype V]
    (hG : G.Connected) {U : Finset V} (hU : U.Nonempty) (hU' : U ≠ Finset.univ) :
    ∃ x ∈ U, ∃ y ∉ U, G.Adj x y := by
  classical
  obtain ⟨u, hu⟩ := hU
  have hmiss : ∃ w : V, w ∉ U := by
    by_contra h
    push Not at h
    exact hU' (Finset.eq_univ_iff_forall.mpr h)
  obtain ⟨w, hw⟩ := hmiss
  obtain ⟨p⟩ := hG u w
  clear hU' hG
  induction p with
  | nil => exact absurd hu hw
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ U
    · exact ih hb hw
    · exact ⟨a, hu, b, hb, hab⟩

/-- Extending a `(G, n)`-packing with at least one nonempty bundle to a `(G, n)`-partition on a
connected graph `G`, preserving containment `P.bundle j ⊆ Q.bundle j`. -/
private lemma exists_partition_extending_nonempty_packing [Finite V]
    (hG : G.Connected) {n : ℕ} (P : GraphPacking G n)
    (hne : ∃ j : Fin n, (P.bundle j).Nonempty) :
    ∃ Q : GraphPartition G n, ∀ j : Fin n, P.bundle j ⊆ Q.bundle j := by
  classical
  let _ := Fintype.ofFinite V
  suffices ∀ (k : ℕ) (P : GraphPacking G n),
      (∃ j : Fin n, (P.bundle j).Nonempty) →
      (Finset.univ \ Finset.univ.biUnion P.bundle).card = k →
      ∃ Q : GraphPartition G n, ∀ j : Fin n, P.bundle j ⊆ Q.bundle j by
    exact this _ P hne rfl
  intro k
  induction k with
  | zero =>
    intro P _ hcard
    have hcov : ∀ v : V, ∃ j : Fin n, v ∈ P.bundle j := by
      intro v
      have hsub : Finset.univ \ Finset.univ.biUnion P.bundle = ∅ :=
        Finset.card_eq_zero.mp hcard
      have hv : v ∈ Finset.univ.biUnion P.bundle := by
        by_contra hnot
        have : v ∈ Finset.univ \ Finset.univ.biUnion P.bundle :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩
        rw [hsub] at this
        exact Finset.notMem_empty v this
      simpa using hv
    exact ⟨⟨P, hcov⟩, fun _ ↦ Subset.rfl⟩
  | succ k ih =>
    intro P hneP hcard
    set U := Finset.univ.biUnion P.bundle
    have hU_ne : U.Nonempty := by
      obtain ⟨j, x, hx⟩ := hneP
      exact ⟨x, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩⟩
    have hU_ne_univ : U ≠ Finset.univ := by
      intro heq
      rw [heq, Finset.sdiff_self, Finset.card_empty] at hcard
      omega
    obtain ⟨x, hxU, y, hyU, hxy⟩ := exists_adj_of_nonempty_of_ne_univ hG hU_ne hU_ne_univ
    obtain ⟨j₀, _, hxj₀⟩ := Finset.mem_biUnion.mp hxU
    have hy_all : ∀ j : Fin n, y ∉ P.bundle j := fun j hyj ↦
      hyU (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hyj⟩)
    let P' : GraphPacking G n :=
      { bundle := fun j ↦ if j = j₀ then insert y (P.bundle j₀) else P.bundle j
        isBundle := fun j ↦ by
          split_ifs with h
          · exact (P.isBundle j₀).insert_of_adj hxj₀ hxy
          · exact P.isBundle j
        pairwiseDisjoint := fun a b hab ↦ by
          by_cases ha : a = j₀ <;> by_cases hb : b = j₀
          · exact absurd (ha.trans hb.symm) hab
          · simp only [ha, hb, ↓reduceIte]
            exact Finset.disjoint_insert_left.mpr ⟨hy_all b, ha ▸ P.pairwiseDisjoint hab⟩
          · simp only [ha, hb, ↓reduceIte]
            exact Finset.disjoint_insert_right.mpr ⟨hy_all a, hb ▸ P.pairwiseDisjoint hab⟩
          · simp only [ha, hb, ↓reduceIte]
            exact P.pairwiseDisjoint hab }
    have hneP' : ∃ j : Fin n, (P'.bundle j).Nonempty :=
      ⟨j₀, ⟨y, by simp [P']⟩⟩
    have hU' : Finset.univ.biUnion P'.bundle = insert y U := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, P']
      constructor
      · rintro ⟨j, hj⟩
        split_ifs at hj with h
        · rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact Or.inl rfl
          · exact Or.inr (Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, hj'⟩)
        · exact Or.inr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hj⟩)
      · rintro (rfl | hzU)
        · exact ⟨j₀, by simp⟩
        · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hzU
          by_cases h : j = j₀
          · exact ⟨j₀, by simp [h ▸ hj]⟩
          · exact ⟨j, by simp [h, hj]⟩
    have hcard' : (Finset.univ \ Finset.univ.biUnion P'.bundle).card = k := by
      rw [hU']
      have hysdiff : y ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyU⟩
      have hEq : Finset.univ \ insert y U = (Finset.univ \ U).erase y := by
        ext z; simp [Finset.mem_sdiff, Finset.mem_erase]
      rw [hEq, Finset.card_erase_of_mem hysdiff, hcard]
      omega
    obtain ⟨Q, hQ⟩ := ih P' hneP' hcard'
    refine ⟨Q, fun j ↦ ?_⟩
    have hsub : P.bundle j ⊆ P'.bundle j := by
      dsimp only [P']
      split_ifs with h
      · subst h; exact Finset.subset_insert y _
      · exact Subset.rfl
    exact hsub.trans (hQ j)

/-- On a connected finite graph `G` with `n > 0`, every `(G, n)`-packing extends to a
`(G, n)`-partition containing each original bundle. -/
theorem exists_partition_extending_packing [Finite V] (hG : G.Connected) {n : ℕ} (hn : 0 < n)
    (P : GraphPacking G n) :
    ∃ Q : GraphPartition G n, ∀ j : Fin n, P.bundle j ⊆ Q.bundle j := by
  classical
  let _ := Fintype.ofFinite V
  by_cases hne : ∃ j : Fin n, (P.bundle j).Nonempty
  · exact exists_partition_extending_nonempty_packing hG P hne
  · push Not at hne
    refine ⟨GraphPartition.trivial hG hn, fun j ↦ ?_⟩
    rw [hne j]
    exact Finset.empty_subset _

/-- **Lemma 1(i)** (`\label{prop_old}`, Lonc 2023): for every connected graph `G`, positive
integer `n`, and nonnegative utility function `u`, `pmms^{(n)}(G, u) = mms^{(n)}(G, u)`. -/
theorem pmms_eq_mms_of_connected [Finite V] (hG : G.Connected) {n : ℕ} (hn : 0 < n)
    {u : V → ℝ} (hu : ∀ v, 0 ≤ u v) :
    pmms G hn u = mms G hn u := by
  apply le_antisymm
  · obtain ⟨P, hP⟩ := exists_mmsPacking G hn u
    obtain ⟨Q, hPQ⟩ := exists_partition_extending_packing hG hn P
    rw [← hP]
    have hle : minBundleUtility hn P u ≤ minBundleUtility hn Q.toGraphPacking u :=
      (le_minBundleUtility_iff hn Q.toGraphPacking u _).mpr fun j ↦
        (minBundleUtility_le hn P u j).trans (bundleUtility_mono hu (hPQ j))
    exact hle.trans (le_mms_of_partition hn u Q)
  · exact mms_le_pmms G hn u (nonempty_graphPartition_of_connected hG hn)

/-- **Lemma 1(ii)** (`\label{prop_old}`, Lonc 2023): for a connected graph `G`, `α > 0`, and `n ≥ 1`
agents with nonnegative utilities, an `α`-mms-allocation exists iff an `α`-pmms-allocation
exists. -/
theorem exists_approxMMSAllocation_iff_approxPMMSAllocation [Finite V] (hG : G.Connected)
    {n : ℕ} (hn : 0 < n) {u : Fin n → V → ℝ} (hu : ∀ i v, 0 ≤ u i v) (α : ℝ) :
    (∃ A : GraphPartition G n, IsApproxMMSAllocation G hn u α A) ↔
      (∃ A : GraphPacking G n, IsApproxPMMSAllocation G hn u α A) := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A.toGraphPacking, isApproxPMMSAllocation_iff.mpr fun i ↦ ?_⟩
    rw [pmms_eq_mms_of_connected hG hn (hu i)]
    exact isApproxMMSAllocation_iff.mp hA i
  · rintro ⟨A, hA⟩
    obtain ⟨Q, hAQ⟩ := exists_partition_extending_packing hG hn A
    refine ⟨Q, isApproxMMSAllocation_iff.mpr fun i ↦ ?_⟩
    rw [← pmms_eq_mms_of_connected hG hn (hu i)]
    exact (isApproxPMMSAllocation_iff.mp hA i).trans (bundleUtility_mono (hu i) (hAQ i))

end Lemma1

section Lemma2

variable {V : Type*}

/-- **Inner Claim in the proof of Lemma 2** (`main.tex:381-383`): if `G_j = G.induce C` is a
connected induced subgraph and each agent `i ∈ I_j` has at least `|I_j|` bundles of value at least
`τ i` inside `C` with `u i v < α * τ i` for every `v ∈ C`, then every agent in `I_j` is
`α`-mms-bounded on `(G_j, |I_j|)` and `τ i ≤ mms^{(|I_j|)}(G_j, u_i)`. -/
theorem heavy_reduction_claim [Finite V] {G : SimpleGraph V} {C : Set V}
    (hC : (G.induce C).Connected) {k : ℕ} (hk : 0 < k)
    {u : Fin k → V → ℝ} (hu : ∀ i v, 0 ≤ u i v)
    {τ : Fin k → ℝ} {α : ℝ} (hα : 0 < α)
    (hbound : ∀ i : Fin k, ∀ v : C, u i v.1 < α * τ i)
    (hpack : ∀ i : Fin k, ∃ m : ℕ, k ≤ m ∧
      ∃ P : GraphPacking (G.induce C) m,
        ∀ r : Fin m, τ i ≤ bundleUtility (fun v : C ↦ u i v.1) (P.bundle r)) :
    (∀ i : Fin k, IsMMSBounded (G.induce C) hk (fun v : C ↦ u i v.1) α) ∧
      (∀ i : Fin k, τ i ≤ mms (G.induce C) hk (fun v : C ↦ u i v.1)) := by
  have htau_le : ∀ i : Fin k, τ i ≤ mms (G.induce C) hk (fun v : C ↦ u i v.1) := by
    intro i
    obtain ⟨m, hkm, P, hP⟩ := hpack i
    have hm : 0 < m := lt_of_lt_of_le hk hkm
    have h1 : τ i ≤ minBundleUtility hm P (fun v : C ↦ u i v.1) :=
      (le_minBundleUtility_iff hm P _ _).mpr hP
    have h2 : minBundleUtility hm P (fun v : C ↦ u i v.1) ≤
        pmms (G.induce C) hm (fun v : C ↦ u i v.1) :=
      le_pmms_of_packing hm _ P
    have h3 : pmms (G.induce C) hm (fun v : C ↦ u i v.1) ≤
        pmms (G.induce C) hk (fun v : C ↦ u i v.1) :=
      pmms_le_pmms_of_le (G.induce C) hk hkm _
    rw [pmms_eq_mms_of_connected hC hk (fun v ↦ hu i v.1)] at h3
    exact h1.trans (h2.trans h3)
  refine ⟨fun i ↦ isMMSBounded_iff.mpr fun v ↦ ?_, htau_le⟩
  calc u i v.1 < α * τ i := hbound i v
    _ ≤ α * mms (G.induce C) hk (fun w : C ↦ u i w.1) :=
        mul_le_mul_of_nonneg_left (htau_le i) hα.le

/-- Existence of a maximal-size matching between a subset of agents `N₀` and vertices of `G` where
each matched pair `(i, x)` satisfies `α * τ i ≤ u i x`. -/
private lemma exists_maximal_heavy_matching [Finite V] {n : ℕ}
    (N₀ : Finset (Fin n)) (u : Fin n → V → ℝ) (τ : Fin n → ℝ) (α : ℝ) :
    ∃ (I : Finset (Fin n)) (matchV : I → V),
      I ⊆ N₀ ∧
      Function.Injective matchV ∧
      (∀ i : I, α * τ i.1 ≤ u i.1 (matchV i)) ∧
      (∀ i ∈ N₀ \ I, ∀ v : V, (∀ j : I, matchV j ≠ v) → u i v < α * τ i) := by
  classical
  let _ := Fintype.ofFinite V
  let Valid (M : Finset (Fin n × V)) : Prop :=
    (∀ p ∈ M, p.1 ∈ N₀ ∧ α * τ p.1 ≤ u p.1 p.2) ∧
    (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧
    (∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q)
  let validSet : Finset (Finset (Fin n × V)) := Finset.univ.filter Valid
  have hempty : ∅ ∈ validSet := by
    simp [validSet, Valid]
  obtain ⟨M, hM_mem, hM_max⟩ :=
    Finset.exists_max_image validSet Finset.card ⟨∅, hempty⟩
  have hM : Valid M := (Finset.mem_filter.mp hM_mem).2
  let I : Finset (Fin n) := M.image Prod.fst
  have hI_sub : I ⊆ N₀ := by
    intro i hi
    obtain ⟨⟨i', v⟩, hpM, rfl⟩ := Finset.mem_image.mp hi
    exact (hM.1 _ hpM).1
  have hex : ∀ i : I, ∃ v : V, (i.1, v) ∈ M := by
    intro i
    obtain ⟨⟨i', v⟩, hpM, hfst⟩ := Finset.mem_image.mp i.2
    exact ⟨v, by rwa [← hfst]⟩
  let matchV : I → V := fun i ↦ (hex i).choose
  have hpair : ∀ i : I, (i.1, matchV i) ∈ M := fun i ↦ (hex i).choose_spec
  refine ⟨I, matchV, hI_sub, ?_, ?_, ?_⟩
  · intro i j hij
    have heq := hM.2.2 _ (hpair i) _ (hpair j) hij
    exact Subtype.ext (congrArg Prod.fst heq)
  · intro i
    exact (hM.1 _ (hpair i)).2
  · intro i hi v hv
    by_contra hle
    push Not at hle
    have hiN₀ : i ∈ N₀ := (Finset.mem_sdiff.mp hi).1
    have hiI : i ∉ I := (Finset.mem_sdiff.mp hi).2
    have hnotM : (i, v) ∉ M := fun h ↦ hiI (Finset.mem_image.mpr ⟨(i, v), h, rfl⟩)
    have hValid' : Valid (insert (i, v) M) := by
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact ⟨hiN₀, hle⟩
        · exact hM.1 p hp'
      · intro p hp q hq hpq
        rcases Finset.mem_insert.mp hp with rfl | hp' <;>
          rcases Finset.mem_insert.mp hq with rfl | hq'
        · rfl
        · exact absurd (Finset.mem_image.mpr ⟨q, hq', hpq.symm⟩) hiI
        · exact absurd (Finset.mem_image.mpr ⟨p, hp', hpq⟩) hiI
        · exact hM.2.1 p hp' q hq' hpq
      · intro p hp q hq hpq
        rcases Finset.mem_insert.mp hp with rfl | hp' <;>
          rcases Finset.mem_insert.mp hq with rfl | hq'
        · rfl
        · exfalso
          have hq1 : q.1 ∈ I := Finset.mem_image.mpr ⟨q, hq', rfl⟩
          have hqeq : q = (q.1, matchV ⟨q.1, hq1⟩) :=
            hM.2.1 q hq' _ (hpair ⟨q.1, hq1⟩) rfl
          have hveq : matchV ⟨q.1, hq1⟩ = v := (congrArg Prod.snd hqeq).symm.trans hpq.symm
          exact hv ⟨q.1, hq1⟩ hveq
        · exfalso
          have hp1 : p.1 ∈ I := Finset.mem_image.mpr ⟨p, hp', rfl⟩
          have hpeq : p = (p.1, matchV ⟨p.1, hp1⟩) :=
            hM.2.1 p hp' _ (hpair ⟨p.1, hp1⟩) rfl
          have hveq : matchV ⟨p.1, hp1⟩ = v := (congrArg Prod.snd hpeq).symm.trans hpq
          exact hv ⟨p.1, hp1⟩ hveq
        · exact hM.2.2 p hp' q hq' hpq
    have hmem' : insert (i, v) M ∈ validSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hValid'⟩
    have hcard := hM_max _ hmem'
    rw [Finset.card_insert_of_notMem hnotM] at hcard
    omega

/-- Greedy selection step in Algorithm 1 (`\label{alg1}`, lines 3–5): given a finite set `T` of
agents and integer keys `f : Fin n → ℕ`, there exists a subset `I ⊆ T` such that every `i ∈ I`
satisfies `I.card ≤ f i` and every `i ∈ T \ I` satisfies `f i ≤ I.card`. -/
private lemma exists_greedy_component_subset {n : ℕ} (T : Finset (Fin n)) (f : Fin n → ℕ) :
    ∃ I ⊆ T, (∀ i ∈ I, I.card ≤ f i) ∧ (∀ i ∈ T \ I, f i ≤ I.card) := by
  classical
  let S : ℕ → Finset (Fin n) := fun p ↦ T.filter fun i ↦ p ≤ f i
  let validP : Finset ℕ := (Finset.range (T.card + 1)).filter fun p ↦ p ≤ (S p).card
  have h0 : 0 ∈ validP := by
    simp [validP, S]
  obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image validP id ⟨0, h0⟩
  have hk_range : k < T.card + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
  have hk_le : k ≤ (S k).card := (Finset.mem_filter.mp hk_mem).2
  have hk1_lt : (S (k + 1)).card ≤ k := by
    by_contra hgt
    push Not at hgt
    have hk1_le : k + 1 ≤ (S (k + 1)).card := hgt
    have hk1_card : k + 1 ≤ T.card := hk1_le.trans (Finset.card_filter_le _ _)
    have hk1_mem : k + 1 ∈ validP :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk1_le⟩
    have := hk_max (k + 1) hk1_mem
    dsimp only [id] at this
    omega
  have hsub : S (k + 1) ⊆ S k := by
    intro i hi
    simp only [S, Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, by omega⟩
  have hdiff_card : k - (S (k + 1)).card ≤ (S k \ S (k + 1)).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq hdiff_card
  let I : Finset (Fin n) := S (k + 1) ∪ D
  have hdisj_D : Disjoint (S (k + 1)) D :=
    Finset.disjoint_of_subset_right hD_sub Finset.disjoint_sdiff
  have hI_card_eq : I.card = k := by
    rw [Finset.card_union_of_disjoint hdisj_D, hD_card]
    omega
  have hI_Sk : I ⊆ S k := Finset.union_subset hsub (hD_sub.trans Finset.sdiff_subset)
  refine ⟨I, hI_Sk.trans (Finset.filter_subset _ T), ?_, ?_⟩
  · intro i hi
    rw [hI_card_eq]
    exact (Finset.mem_filter.mp (hI_Sk hi)).2
  · intro i hi
    rw [hI_card_eq]
    have hiT : i ∈ T := (Finset.mem_sdiff.mp hi).1
    have hiI : i ∉ I := (Finset.mem_sdiff.mp hi).2
    have hiSk1 : i ∉ S (k + 1) := fun h ↦ hiI (Finset.mem_union_left D h)
    simp only [S, Finset.mem_filter, hiT, true_and, not_le] at hiSk1
    omega

/-- Component-loop invariant of Algorithm 1: given a duplicate-free list `L` of
connected components of `G' = G.induce S`, a pool `T_all` of eligible agents, a remaining subset
`T ⊆ T_all`, and a per-component allocation oracle for every nonempty `I ⊆ T_all` with
`I.card ≤ f i C`, Algorithm 1 allocates pairwise disjoint bundles inside `⋃ C ∈ L, C.supp` to a
subset `done ⊆ T` such that every remaining agent `i ∈ T \ done` satisfies
`∑ C ∈ L, f i C ≤ done.card`. -/
private lemma allocate_loop_components {G : SimpleGraph V}
    {S : Set V} {n : ℕ} (T_all : Finset (Fin n))
    (f : Fin n → (G.induce S).ConnectedComponent → ℕ)
    (P_good : Fin n → Finset V → Prop)
    (hstep_good : ∀ (C : (G.induce S).ConnectedComponent) (I : Finset (Fin n)),
      I ⊆ T_all → I.Nonempty → (∀ i ∈ I, I.card ≤ f i C) →
      ∃ B : Fin n → Finset V,
        (∀ i ∈ I, IsBundle G (B i) ∧ (B i : Set V) ⊆ Subtype.val '' C.supp ∧ P_good i (B i)) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))) :
    ∀ (L : List ((G.induce S).ConnectedComponent)) (_hL : L.Nodup) (T : Finset (Fin n)),
      T ⊆ T_all →
      ∃ (done : Finset (Fin n)) (B : Fin n → Finset V),
        done ⊆ T ∧
        (∀ i ∈ done, IsBundle G (B i) ∧
          (∃ C ∈ L, (B i : Set V) ⊆ Subtype.val '' C.supp) ∧ P_good i (B i)) ∧
        (∀ i ∈ done, ∀ j ∈ done, i ≠ j → Disjoint (B i) (B j)) ∧
        (∀ i ∈ T \ done, (L.map fun C ↦ f i C).sum ≤ done.card) := by
  classical
  intro L
  induction L with
  | nil =>
    intro _ T _
    exact ⟨∅, fun _ ↦ ∅, Finset.empty_subset _, by simp, by simp, by simp⟩
  | cons C rest ih =>
    intro hL T hT_all
    rw [List.nodup_cons] at hL
    obtain ⟨hC_not_rest, hrest_nodup⟩ := hL
    obtain ⟨I, hIT, hI_ge, hI_le⟩ := exists_greedy_component_subset T (fun i ↦ f i C)
    obtain ⟨done', B', hdone'_sub, hdone'_ok, hdone'_disj, hdone'_rem⟩ :=
      ih hrest_nodup (T \ I) (Finset.sdiff_subset.trans hT_all)
    have hdisj_I_done' : Disjoint I done' :=
      Finset.disjoint_of_subset_right hdone'_sub Finset.disjoint_sdiff
    by_cases hI_ne : I.Nonempty
    · obtain ⟨B_C, hBC_ok, hBC_disj⟩ := hstep_good C I (hIT.trans hT_all) hI_ne hI_ge
      refine ⟨I ∪ done', fun i ↦ if i ∈ I then B_C i else B' i, ?_, ?_, ?_, ?_⟩
      · exact Finset.union_subset hIT (hdone'_sub.trans Finset.sdiff_subset)
      · intro i hi
        rcases Finset.mem_union.mp hi with hiI | hid'
        · simp only [ite_eq_left hiI]
          obtain ⟨hbund, hsub, hpg⟩ := hBC_ok i hiI
          exact ⟨hbund, ⟨C, List.mem_cons_self, hsub⟩, hpg⟩
        · have hi_not_I : i ∉ I := Finset.disjoint_right.mp hdisj_I_done' hid'
          simp only [ite_eq_right hi_not_I]
          obtain ⟨hbund, ⟨C', hC'mem, hsub⟩, hpg⟩ := hdone'_ok i hid'
          exact ⟨hbund, ⟨C', List.mem_cons_of_mem C hC'mem, hsub⟩, hpg⟩
      · intro i hi j hj hij
        rcases Finset.mem_union.mp hi with hiI | hid' <;>
          rcases Finset.mem_union.mp hj with hjI | hjd'
        · simp only [ite_eq_left hiI, ite_eq_left hjI]
          exact hBC_disj i hiI j hjI hij
        · have hj_not_I : j ∉ I := Finset.disjoint_right.mp hdisj_I_done' hjd'
          simp only [ite_eq_left hiI, ite_eq_right hj_not_I]
          obtain ⟨_, hsubi, _⟩ := hBC_ok i hiI
          obtain ⟨_, ⟨C', hC'mem, hsubj⟩, _⟩ := hdone'_ok j hjd'
          have hCC' : C ≠ C' := fun h ↦ hC_not_rest (h ▸ hC'mem)
          refine Finset.disjoint_left.mpr fun v hvi hvj ↦ ?_
          obtain ⟨x, hxC, rfl⟩ := hsubi hvi
          obtain ⟨y, hyC', hxy⟩ := hsubj hvj
          have hxy' : y = x := Subtype.ext hxy
          have : C = C' := by rw [← hxC, ← hyC', hxy']
          exact hCC' this
        · have hi_not_I : i ∉ I := Finset.disjoint_right.mp hdisj_I_done' hid'
          simp only [ite_eq_right hi_not_I, ite_eq_left hjI]
          obtain ⟨_, ⟨C', hC'mem, hsubi⟩, _⟩ := hdone'_ok i hid'
          obtain ⟨_, hsubj, _⟩ := hBC_ok j hjI
          have hCC' : C ≠ C' := fun h ↦ hC_not_rest (h ▸ hC'mem)
          refine Finset.disjoint_left.mpr fun v hvi hvj ↦ ?_
          obtain ⟨x, hxC', rfl⟩ := hsubi hvi
          obtain ⟨y, hyC, hxy⟩ := hsubj hvj
          have hxy' : y = x := Subtype.ext hxy
          have : C = C' := by rw [← hyC, ← hxC', hxy']
          exact hCC' this
        · have hi_not_I : i ∉ I := Finset.disjoint_right.mp hdisj_I_done' hid'
          have hj_not_I : j ∉ I := Finset.disjoint_right.mp hdisj_I_done' hjd'
          simp only [ite_eq_right hi_not_I, ite_eq_right hj_not_I]
          exact hdone'_disj i hid' j hjd' hij
      · intro i hi
        have hiT : i ∈ T := (Finset.mem_sdiff.mp hi).1
        have hiNot : i ∉ I ∪ done' := (Finset.mem_sdiff.mp hi).2
        have hiNotI : i ∉ I := fun h ↦ hiNot (Finset.mem_union_left done' h)
        have hiNotD : i ∉ done' := fun h ↦ hiNot (Finset.mem_union_right I h)
        have h1 : f i C ≤ I.card := hI_le i (Finset.mem_sdiff.mpr ⟨hiT, hiNotI⟩)
        have h2 : (rest.map fun D ↦ f i D).sum ≤ done'.card :=
          hdone'_rem i (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hiT, hiNotI⟩, hiNotD⟩)
        rw [List.map_cons, List.sum_cons, Finset.card_union_of_disjoint hdisj_I_done']
        omega
    · have hI_empty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI_ne
      subst hI_empty
      simp only [Finset.sdiff_empty] at hdone'_sub hdone'_rem
      refine ⟨done', B', hdone'_sub, ?_, hdone'_disj, ?_⟩
      · intro i hi
        obtain ⟨hbund, ⟨C', hC'mem, hsub⟩, hpg⟩ := hdone'_ok i hi
        exact ⟨hbund, ⟨C', List.mem_cons_of_mem C hC'mem, hsub⟩, hpg⟩
      · intro i hi
        have h1 : f i C ≤ 0 := hI_le i (by simpa using (Finset.mem_sdiff.mp hi).1)
        have h2 : (rest.map fun D ↦ f i D).sum ≤ done'.card := hdone'_rem i hi
        rw [List.map_cons, List.sum_cons]
        omega

/-- **Lemma 2 (`\label{obs:heavy}`, bounded-types version)**: let `G` be a finite graph and
`α > 0`. If every connected induced subgraph `G.induce S` of `G` admits an `α`-mms-allocation for
every nonempty set of `α`-mms-bounded agents of at most `t` types, then `G` admits an
`α`-pmms-allocation for every nonempty set of agents of at most `t` types. -/
theorem exists_approxPMMSAllocation_of_bounded_atMostTypes [Finite V] {G : SimpleGraph V}
    {α : ℝ} (hα : 0 < α) {t : ℕ}
    (hsub : ∀ (S : Set V), (G.induce S).Connected →
      ∀ {m : ℕ} (hm : 0 < m) (v : Fin m → S → ℝ),
        (∀ i x, 0 ≤ v i x) →
        HasAtMostTypes v t →
        (∀ i : Fin m, IsMMSBounded (G.induce S) hm (v i) α) →
        ∃ A : GraphPartition (G.induce S) m, IsApproxMMSAllocation (G.induce S) hm v α A)
    {n : ℕ} (hn : 0 < n) {u : Fin n → V → ℝ} (hu : ∀ i v, 0 ≤ u i v)
    (ht : HasAtMostTypes u t) :
    ∃ A : GraphPacking G n, IsApproxPMMSAllocation G hn u α A := by
  classical
  let _ := Fintype.ofFinite V
  let τ : Fin n → ℝ := fun i ↦ pmms G hn (u i)
  let Npos : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < τ i
  -- Step 1: Take a maximal heavy matching `X = matchV '' I_heavy` on `Npos`.
  obtain ⟨I_heavy, matchV, hI_sub, hmatch_inj, hmatch_val, hmatch_max⟩ :=
    exists_maximal_heavy_matching Npos u τ α
  let N' : Finset (Fin n) := Npos \ I_heavy
  let X : Finset V := I_heavy.attach.image matchV
  let S : Set V := (X : Set V)ᶜ
  have : Finite (G.induce S).ConnectedComponent :=
    Finite.of_surjective (G.induce S).connectedComponentMk fun C ↦
      ⟨C.nonempty_supp.some, C.nonempty_supp.some_mem⟩
  let _ := Fintype.ofFinite (G.induce S).ConnectedComponent
  -- Step 2: Pick an mms-packing `P_mms i` for each agent `i` and count bundles per component.
  have hP_ex : ∀ i : Fin n, ∃ P : GraphPacking G n, minBundleUtility hn P (u i) = τ i :=
    fun i ↦ exists_mmsPacking G hn (u i)
  let P_mms : Fin n → GraphPacking G n := fun i ↦ (hP_ex i).choose
  have hP_spec : ∀ i : Fin n, ∀ r : Fin n, τ i ≤ bundleUtility (u i) ((P_mms i).bundle r) := by
    intro i r
    rw [← (hP_ex i).choose_spec]
    exact minBundleUtility_le hn (P_mms i) (u i) r
  have hP_nonempty : ∀ i ∈ N', ∀ r : Fin n, ((P_mms i).bundle r).Nonempty := by
    intro i hi r
    have hpos : 0 < τ i := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hle := hP_spec i r
    rw [hempty, bundleUtility_empty] at hle
    linarith
  let slotsIn (i : Fin n) (C : (G.induce S).ConnectedComponent) : Finset (Fin n) :=
    Finset.univ.filter fun r ↦
      ((P_mms i).bundle r).Nonempty ∧ ((P_mms i).bundle r : Set V) ⊆ Subtype.val '' C.supp
  let f (i : Fin n) (C : (G.induce S).ConnectedComponent) : ℕ := (slotsIn i C).card
  have hsum_f : ∀ i ∈ N',
      N'.card ≤ ∑ C : (G.induce S).ConnectedComponent, f i C := by
    intro i hi
    let hitSlots : Finset (Fin n) := Finset.univ.filter fun r ↦ ¬ Disjoint ((P_mms i).bundle r) X
    let freeSlots : Finset (Fin n) := Finset.univ.filter fun r ↦ Disjoint ((P_mms i).bundle r) X
    have hhit_le : hitSlots.card ≤ X.card := by
      have hex_x : ∀ r : hitSlots, ∃ x ∈ X, x ∈ (P_mms i).bundle r.1 := by
        intro r
        have hnd := (Finset.mem_filter.mp r.2).2
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨x, hxr, hxX⟩ := hnd
        exact ⟨x, hxX, hxr⟩
      let pick : hitSlots → X := fun r ↦ ⟨(hex_x r).choose, (hex_x r).choose_spec.1⟩
      have hpick_inj : Function.Injective pick := by
        intro r₁ r₂ heq
        have h1 : (pick r₁).1 ∈ (P_mms i).bundle r₁.1 := (hex_x r₁).choose_spec.2
        have h2 : (pick r₂).1 ∈ (P_mms i).bundle r₂.1 := (hex_x r₂).choose_spec.2
        have hval : (pick r₁).1 = (pick r₂).1 := congrArg Subtype.val heq
        rw [hval] at h1
        exact Subtype.ext ((P_mms i).eq_of_mem_bundle h1 h2)
      have := Fintype.card_le_of_injective pick hpick_inj
      simpa only [Fintype.card_coe] using this
    have hX_card : X.card = I_heavy.card := by
      rw [Finset.card_image_of_injective _ hmatch_inj, Finset.card_attach]
    have hfree_ge : N'.card ≤ freeSlots.card := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun r ↦ Disjoint ((P_mms i).bundle r) X)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      have hN'_le : N'.card + I_heavy.card ≤ n := by
        have hdisj : Disjoint N' I_heavy := Finset.sdiff_disjoint
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
      change freeSlots.card + hitSlots.card = n at hpart
      omega
    have hcover : freeSlots ⊆ Finset.univ.biUnion (fun C ↦ slotsIn i C) := by
      intro r hr
      have hdisjX : Disjoint ((P_mms i).bundle r) X := (Finset.mem_filter.mp hr).2
      have hsubS : ((P_mms i).bundle r : Set V) ⊆ S := by
        intro v hv
        exact Finset.disjoint_left.mp hdisjX hv
      obtain ⟨v₀, hv₀⟩ := hP_nonempty i hi r
      let C := (G.induce S).connectedComponentMk ⟨v₀, hsubS hv₀⟩
      refine Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, hP_nonempty i hi r, ?_⟩
      intro v hv
      have hbund := (isBundle_iff _).mp ((P_mms i).isBundle r)
      obtain ⟨w⟩ := hbund ⟨v₀, hv₀⟩ ⟨v, hv⟩
      have hreach : (G.induce S).Reachable ⟨v₀, hsubS hv₀⟩ ⟨v, hsubS hv⟩ := by
        let φ : G.induce ((P_mms i).bundle r : Set V) →g G.induce S :=
          { toFun := fun x ↦ ⟨x.1, hsubS x.2⟩, map_rel' := fun h ↦ h }
        exact ⟨w.map φ⟩
      refine ⟨⟨v, hsubS hv⟩, ?_, rfl⟩
      exact SimpleGraph.ConnectedComponent.eq.mpr hreach.symm
    calc N'.card ≤ freeSlots.card := hfree_ge
      _ ≤ (Finset.univ.biUnion fun C ↦ slotsIn i C).card := Finset.card_le_card hcover
      _ ≤ ∑ C : (G.induce S).ConnectedComponent, f i C := Finset.card_biUnion_le
  -- Step 3: Per-component allocation oracle using the inner Claim and `hsub`.
  have hstep_good : ∀ (C : (G.induce S).ConnectedComponent) (I : Finset (Fin n)),
      I ⊆ N' → I.Nonempty → (∀ i ∈ I, I.card ≤ f i C) →
      ∃ B : Fin n → Finset V,
        (∀ i ∈ I, IsBundle G (B i) ∧ (B i : Set V) ⊆ Subtype.val '' C.supp ∧
          α * τ i ≤ bundleUtility (u i) (B i)) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) := by
    intro C I hIN' hI_ne hI_ge
    let CV : Set V := Subtype.val '' C.supp
    have hCV_conn : (G.induce CV).Connected := by
      have hC_conn : ((G.induce S).induce C.supp).Connected := C.connected_toSimpleGraph
      let eCV : (G.induce S).induce C.supp ≃g G.induce CV :=
        { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦
            ⟨⟨y.1, by obtain ⟨⟨w, hwS⟩, _, hweq⟩ := y.2; exact hweq ▸ hwS⟩,
              by
                obtain ⟨⟨w, hwS⟩, hwC, hweq⟩ := y.2
                have heq :
                    (⟨y.1, by obtain ⟨⟨w', hwS'⟩, _, hweq'⟩ := y.2; exact hweq' ▸ hwS'⟩ : S) =
                      ⟨w, hwS⟩ := Subtype.ext hweq.symm
                rw [heq]; exact hwC⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl
          map_rel_iff' := fun {_ _} ↦ Iff.rfl }
      exact hC_conn.map eCV.toHom eCV.surjective
    let eI : Fin I.card ≃ I := I.equivFin.symm
    have hk : 0 < I.card := Finset.card_pos.mpr hI_ne
    let uI : Fin I.card → V → ℝ := fun a ↦ u (eI a).1
    let τI : Fin I.card → ℝ := fun a ↦ τ (eI a).1
    have hbound : ∀ a : Fin I.card, ∀ v : CV, uI a v.1 < α * τI a := by
      intro a v
      have haN' : (eI a).1 ∈ N' := hIN' (eI a).2
      have hvS : v.1 ∈ S := by
        obtain ⟨x, _, hxv⟩ := v.2
        exact hxv ▸ x.2
      have hv_notX : ∀ j : I_heavy, matchV j ≠ v.1 := by
        intro j heq
        exact hvS (Finset.mem_image.mpr ⟨j, Finset.mem_attach _ j, heq⟩)
      exact hmatch_max (eI a).1 haN' v.1 hv_notX
    have hpack : ∀ a : Fin I.card, ∃ m : ℕ, I.card ≤ m ∧
        ∃ P : GraphPacking (G.induce CV) m,
          ∀ r : Fin m, τI a ≤ bundleUtility (fun v : CV ↦ uI a v.1) (P.bundle r) := by
      intro a
      let i := (eI a).1
      refine ⟨f i C, hI_ge i (eI a).2, ?_⟩
      let eSlots : Fin (f i C) ≃ slotsIn i C := (slotsIn i C).equivFin.symm
      refine ⟨{
        bundle := fun r ↦
          ((P_mms i).bundle (eSlots r).1).preimage Subtype.val
            (Set.injOn_of_injective Subtype.val_injective)
        isBundle := fun r ↦ by
          have hsubCV : (((P_mms i).bundle (eSlots r).1 : Finset V) : Set V) ⊆ CV :=
            (Finset.mem_filter.mp (eSlots r).2).2.2
          exact ((P_mms i).isBundle _).preimage_subtype hsubCV
        pairwiseDisjoint := fun r₁ r₂ hr ↦ by
          have hne : (eSlots r₁).1 ≠ (eSlots r₂).1 := fun h ↦ hr (eSlots.injective (Subtype.ext h))
          refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
          exact Finset.disjoint_left.mp ((P_mms i).pairwiseDisjoint hne)
            (Finset.mem_preimage.mp hx₁) (Finset.mem_preimage.mp hx₂)
      }, fun r ↦ ?_⟩
      have hsubCV : (((P_mms i).bundle (eSlots r).1 : Finset V) : Set V) ⊆ CV :=
        (Finset.mem_filter.mp (eSlots r).2).2.2
      let preB : Finset CV :=
        ((P_mms i).bundle (eSlots r).1).preimage (Subtype.val : CV → V)
          (Set.injOn_of_injective Subtype.val_injective)
      have hmap_eq : preB.map ⟨Subtype.val, Subtype.val_injective⟩ =
          (P_mms i).bundle (eSlots r).1 := by
        ext v
        simp only [preB, Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨w, _⟩, hw, rfl⟩; exact hw
        · intro hv; exact ⟨⟨v, hsubCV hv⟩, hv, rfl⟩
      have hutil : bundleUtility (fun v : CV ↦ uI a v.1) preB =
          bundleUtility (u i) ((P_mms i).bundle (eSlots r).1) := by
        rw [← hmap_eq, bundleUtility_map]
        rfl
      change τI a ≤ bundleUtility (fun v : CV ↦ uI a v.1) preB
      rw [hutil]
      exact hP_spec i (eSlots r).1
    obtain ⟨hb_claim, htau_claim⟩ :=
      heavy_reduction_claim hCV_conn hk (fun a v ↦ hu (eI a).1 v) hα hbound hpack
    have htI : HasAtMostTypes (fun a (v : CV) ↦ uI a v.1) t :=
      ht.comp_and_restrict (fun a ↦ (eI a).1) Subtype.val
    obtain ⟨A_C, hAC⟩ := hsub CV hCV_conn hk (fun a v ↦ uI a v.1) (fun a v ↦ hu (eI a).1 v.1)
      htI hb_claim
    let B : Fin n → Finset V := fun i ↦
      if hi : i ∈ I then
        (A_C.bundle (eI.symm ⟨i, hi⟩)).map ⟨Subtype.val, Subtype.val_injective⟩
      else ∅
    refine ⟨B, ?_, ?_⟩
    · intro i hi
      simp only [B, dite_eq_left hi]
      refine ⟨(A_C.isBundle _).map_subtype, ?_, ?_⟩
      · intro v hv
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
        exact x.2
      · rw [bundleUtility_map]
        have h1 : α * τI (eI.symm ⟨i, hi⟩) ≤
            α * mms (G.induce CV) hk (fun v : CV ↦ uI (eI.symm ⟨i, hi⟩) v.1) :=
          mul_le_mul_of_nonneg_left (htau_claim (eI.symm ⟨i, hi⟩)) hα.le
        have h2 := isApproxMMSAllocation_iff.mp hAC (eI.symm ⟨i, hi⟩)
        have htau_eq : τI (eI.symm ⟨i, hi⟩) = τ i := by simp [τI]
        have hu_eq : (fun v : CV ↦ uI (eI.symm ⟨i, hi⟩) v.1) = (fun v : CV ↦ u i v.1) := by
          ext v; simp [uI]
        rw [htau_eq, hu_eq] at h1
        rw [hu_eq] at h2
        exact h1.trans h2
    · intro i hi j hj hij
      simp only [B, dite_eq_left hi, dite_eq_left hj]
      have hne : eI.symm ⟨i, hi⟩ ≠ eI.symm ⟨j, hj⟩ := fun h ↦
        hij (congrArg Subtype.val (eI.symm.injective h))
      exact (Finset.disjoint_map _).mpr (A_C.pairwiseDisjoint hne)
  -- Step 4: Execute Algorithm 1 over all connected components of `G - X`.
  let allComps : List ((G.induce S).ConnectedComponent) := Finset.univ.toList
  have hComps_nodup : allComps.Nodup := Finset.nodup_toList _
  obtain ⟨done, B_comp, hdone_sub, hdone_ok, hdone_disj, hdone_rem⟩ :=
    allocate_loop_components N' f (fun i Y ↦ α * τ i ≤ bundleUtility (u i) Y)
      hstep_good allComps hComps_nodup N' Subset.rfl
  -- Step 5: Show `done = N'` (Algorithm 1 terminates with `T = ∅`).
  have hdone_eq : done = N' := by
    by_contra hne
    have hdiff_ne : (N' \ done).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub'
      exact hne (Finset.Subset.antisymm hdone_sub hsub')
    obtain ⟨i, hi⟩ := hdiff_ne
    have hiN' : i ∈ N' := (Finset.mem_sdiff.mp hi).1
    have h1 : N'.card ≤ ∑ C : (G.induce S).ConnectedComponent, f i C := hsum_f i hiN'
    have h2 : (allComps.map fun C ↦ f i C).sum ≤ done.card := hdone_rem i hi
    have hsum_eq : (allComps.map fun C ↦ f i C).sum =
        ∑ C : (G.induce S).ConnectedComponent, f i C := by
      change ((Finset.univ.toList).map fun C ↦ f i C).sum = _
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    have hdone_lt : done.card < N'.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hdone_sub, hne⟩)
    omega
  -- Step 6: Assemble the final `(G, n)`-packing combining `I_heavy`, `N'`, and zero-pmms agents.
  let finalBundle : Fin n → Finset V := fun i ↦
    if h : i ∈ I_heavy then {matchV ⟨i, h⟩}
    else if i ∈ N' then B_comp i
    else ∅
  have hB_in_S : ∀ i ∈ N', (B_comp i : Set V) ⊆ S := by
    intro i hi
    have hid : i ∈ done := hdone_eq ▸ hi
    obtain ⟨_, ⟨C, _, hsubC⟩, _⟩ := hdone_ok i hid
    intro v hv
    obtain ⟨x, _, rfl⟩ := hsubC hv
    exact x.2
  refine ⟨{
    bundle := finalBundle
    isBundle := fun i ↦ by
      dsimp only [finalBundle]
      split_ifs with h1 h2
      · exact isBundle_singleton _
      · exact (hdone_ok i (hdone_eq ▸ h2)).1
      · exact isBundle_empty
    pairwiseDisjoint := fun i j hij ↦ by
      dsimp only [finalBundle]
      by_cases hi1 : i ∈ I_heavy <;> by_cases hj1 : j ∈ I_heavy
      · simp only [dite_eq_left hi1, dite_eq_left hj1, Finset.disjoint_singleton]
        exact fun h ↦ hij (congrArg Subtype.val (hmatch_inj h))
      · by_cases hj2 : j ∈ N'
        · simp only [dite_eq_left hi1, dite_eq_right hj1, ite_eq_left hj2,
            Finset.disjoint_singleton_left]
          intro hmem
          have hS := hB_in_S j hj2 hmem
          exact hS (Finset.mem_image.mpr ⟨⟨i, hi1⟩, Finset.mem_attach _ _, rfl⟩)
        · simp [hi1, hj1, hj2]
      · by_cases hi2 : i ∈ N'
        · simp only [dite_eq_right hi1, ite_eq_left hi2, dite_eq_left hj1,
            Finset.disjoint_singleton_right]
          intro hmem
          have hS := hB_in_S i hi2 hmem
          exact hS (Finset.mem_image.mpr ⟨⟨j, hj1⟩, Finset.mem_attach _ _, rfl⟩)
        · simp [hi1, hi2, hj1]
      · by_cases hi2 : i ∈ N' <;> by_cases hj2 : j ∈ N'
        · simp only [dite_eq_right hi1, ite_eq_left hi2, dite_eq_right hj1, ite_eq_left hj2]
          exact hdone_disj i (hdone_eq ▸ hi2) j (hdone_eq ▸ hj2) hij
        · simp [hi1, hi2, hj1, hj2]
        · simp [hi1, hi2, hj1, hj2]
        · simp [hi1, hi2, hj1, hj2]
  }, isApproxPMMSAllocation_iff.mpr fun i ↦ ?_⟩
  change α * τ i ≤ bundleUtility (u i) (finalBundle i)
  dsimp only [finalBundle]
  by_cases hi1 : i ∈ I_heavy
  · simp only [dite_eq_left hi1, bundleUtility_singleton]
    exact hmatch_val ⟨i, hi1⟩
  · by_cases hi2 : i ∈ N'
    · simp only [dite_eq_right hi1, ite_eq_left hi2]
      exact (hdone_ok i (hdone_eq ▸ hi2)).2.2
    · simp only [dite_eq_right hi1, ite_eq_right hi2, bundleUtility_empty]
      have hnotpos : ¬ 0 < τ i := by
        intro hpos
        have hiPos : i ∈ Npos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
        exact hi2 (Finset.mem_sdiff.mpr ⟨hiPos, hi1⟩)
      have hnonneg : 0 ≤ τ i := pmms_nonneg G hn (u i)
      have hzero : τ i = 0 := le_antisymm (not_lt.mp hnotpos) hnonneg
      rw [hzero, mul_zero]

/-- **Lemma 2 (`\label{obs:heavy}`, unrestricted-types version)**: if every connected induced
subgraph of `G` admits an `α`-mms-allocation for every nonempty set of `α`-mms-bounded agents,
then `G` admits an `α`-pmms-allocation for every nonempty set of agents. -/
theorem exists_approxPMMSAllocation_of_bounded [Finite V] {G : SimpleGraph V}
    {α : ℝ} (hα : 0 < α)
    (hsub : ∀ (S : Set V), (G.induce S).Connected →
      ∀ {m : ℕ} (hm : 0 < m) (v : Fin m → S → ℝ),
        (∀ i x, 0 ≤ v i x) →
        (∀ i : Fin m, IsMMSBounded (G.induce S) hm (v i) α) →
        ∃ A : GraphPartition (G.induce S) m, IsApproxMMSAllocation (G.induce S) hm v α A)
    {n : ℕ} (hn : 0 < n) {u : Fin n → V → ℝ} (hu : ∀ i v, 0 ≤ u i v) :
    ∃ A : GraphPacking G n, IsApproxPMMSAllocation G hn u α A := by
  have ht : HasAtMostTypes u n := by
    rw [hasAtMostTypes_iff]
    calc (Set.range u).ncard ≤ (Set.univ : Set (Fin n)).ncard := by
          rw [← Set.image_univ]
          exact Set.ncard_image_le Set.finite_univ
      _ = n := by simp
  exact exists_approxPMMSAllocation_of_bounded_atMostTypes hα
    (fun S hS {_m} hm v hv _ hb ↦ hsub S hS hm v hv hb) hn hu ht

/-- Combined Lemmas 1 and 2 on a connected graph `G` (unrestricted agent types): to prove existence
of an `α`-mms-allocation on `G`, it suffices to prove existence on every connected induced subgraph
of `G` for `α`-mms-bounded agents. -/
theorem exists_approxMMSAllocation_of_bounded [Finite V] {G : SimpleGraph V} (hG : G.Connected)
    {α : ℝ} (hα : 0 < α)
    (hsub : ∀ (S : Set V), (G.induce S).Connected →
      ∀ {m : ℕ} (hm : 0 < m) (v : Fin m → S → ℝ),
        (∀ i x, 0 ≤ v i x) →
        (∀ i : Fin m, IsMMSBounded (G.induce S) hm (v i) α) →
        ∃ A : GraphPartition (G.induce S) m, IsApproxMMSAllocation (G.induce S) hm v α A)
    {n : ℕ} (hn : 0 < n) {u : Fin n → V → ℝ} (hu : ∀ i v, 0 ≤ u i v) :
    ∃ A : GraphPartition G n, IsApproxMMSAllocation G hn u α A :=
  (exists_approxMMSAllocation_iff_approxPMMSAllocation hG hn hu α).mpr
    (exists_approxPMMSAllocation_of_bounded hα hsub hn hu)

/-- Combined Lemmas 1 and 2 on a connected graph `G` with at most `t` agent types. -/
theorem exists_approxMMSAllocation_of_bounded_atMostTypes [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {α : ℝ} (hα : 0 < α) {t : ℕ}
    (hsub : ∀ (S : Set V), (G.induce S).Connected →
      ∀ {m : ℕ} (hm : 0 < m) (v : Fin m → S → ℝ),
        (∀ i x, 0 ≤ v i x) →
        HasAtMostTypes v t →
        (∀ i : Fin m, IsMMSBounded (G.induce S) hm (v i) α) →
        ∃ A : GraphPartition (G.induce S) m, IsApproxMMSAllocation (G.induce S) hm v α A)
    {n : ℕ} (hn : 0 < n) {u : Fin n → V → ℝ} (hu : ∀ i v, 0 ≤ u i v)
    (ht : HasAtMostTypes u t) :
    ∃ A : GraphPartition G n, IsApproxMMSAllocation G hn u α A :=
  (exists_approxMMSAllocation_iff_approxPMMSAllocation hG hn hu α).mpr
    (exists_approxPMMSAllocation_of_bounded_atMostTypes hα hsub hn hu ht)

end Lemma2

end Papers.arxiv_2508_06343
