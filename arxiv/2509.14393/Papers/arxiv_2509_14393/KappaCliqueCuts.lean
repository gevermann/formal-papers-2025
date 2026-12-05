module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richter Jordaan, "Ideally connected
   cographs and chordal graphs", arXiv:2509.14393, https://arxiv.org/abs/2509.14393, DOI:
   https://doi.org/10.1016/j.disc.2025.114819. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14393.Defs

import Mathlib.Data.Set.Card

/-!
# Ideally Connected Graphs with $\kappa$-Clique Cuts

This module formalizes Section 3 (`kcliquecut.tex`) of Richter Jordaan, *Ideally connected
cographs and chordal graphs* (`arXiv:2509.14393`), establishing the structural decomposition of
ideally connected graphs admitting a $\kappa$-clique cut under standard Lean axioms:

1. **Component degree bound (`kcliquecut.tex` Lemma 3.1)**:
   `subsingleton_components_degree_gt` and `min_ncard_neighborSet_eq_of_ne_component`.
2. **Cross-cut vertex–clique degree & connectivity (`kcliquecut.tex` Lemma 3.2)**:
`ncard_neighborSet_le_of_notMem_of_mem` and
   `sSubgraph_degree_and_localConnectivity_of_notMem_of_mem`.
3. **Uniqueness of $\kappa$-clique cuts & maximum degree (`kcliquecut.tex` Corollary 3.1)**:
   `eq_of_isKappaCliqueCut` and `maxDegree_eq_sup_of_isKappaCliqueCut`.
4. **Clique-pair $S$-subgraph connectivity (`kcliquecut.tex` Lemma 3.3) &
   source discrepancy counterexample**: `sSubgraph_min_degree_and_localConnectivity_of_mem` and
   `cutDegreeOrderCounterexampleGraph` (`cutDegreeOrderCounterexampleGraph_refutes_unguarded`).
5. **Hereditary ideal connectedness of $S$-subgraphs (`kcliquecut.tex` Lemma 3.4)**:
`isIdeallyConnected_sSubgraph` and
   `isVertexConnected_sSubgraph`.
6. **Structure theorem (`kcliquecut.tex` Theorem 3.1) & non-vacuity**:
   `isIdeallyConnected_iff_sSubgraph_conditions` and `kappaCliqueCutWitnessGraph_nonvacuous`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2509_14393

/-! ### Internal walk, separator, and path-family helpers -/

private theorem hasInternallyDisjointPaths_of_fintype {V ι : Type*} [Fintype ι]
    {G : SimpleGraph V} {u v : V} {k : ℕ} (hk : k ≤ Fintype.card ι) (Q : ι → G.Walk u v)
    (hinj : Function.Injective Q) (hpath : ∀ a, (Q a).IsPath)
    (hdisj : Pairwise fun a b ↦ (Q a).InternallyDisjoint (Q b)) :
    HasInternallyDisjointPaths G u v k := by
  let emb : Fin k ↪ ι := (Fin.castLEEmb hk).trans (Fintype.equivFin ι).symm.toEmbedding
  exact hasInternallyDisjointPaths_iff.mpr ⟨Q ∘ emb, hinj.comp emb.injective,
    fun i ↦ hpath (emb i), fun i j hij ↦ hdisj (emb.injective.ne hij)⟩

private theorem injective_of_internallyDisjoint {V ι : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) {Q : ι → G.Walk u v} (hpath : ∀ a, (Q a).IsPath)
    (hdisj : Pairwise fun a b ↦ (Q a).InternallyDisjoint (Q b))
    (h1 : ∀ a b, (Q a).length = 1 → (Q b).length = 1 → a = b) :
    Function.Injective Q := by
  intro a b heq
  by_contra hab
  have hmem_a : (Q a).getVert 1 ∈ (Q a).support := getVert_one_mem_support hne (Q a)
  have hmem_b : (Q a).getVert 1 ∈ (Q b).support := heq ▸ hmem_a
  have hadj : G.Adj u ((Q a).getVert 1) := getVert_one_mem_neighborSet hne (Q a)
  rcases Walk.internallyDisjoint_def.mp (hdisj hab) _ hmem_a hmem_b with hu | hv
  · exact hadj.ne' hu
  · rcases eq_toWalk_of_getVert_one_eq hne (hpath a) hv with ⟨_, hQa⟩
    have hlen_a : (Q a).length = 1 := by rw [hQa]; rfl
    exact hab (h1 a b hlen_a (heq ▸ hlen_a))

private theorem hasInternallyDisjointPaths_induce_of_subset {V : Type*} {G : SimpleGraph V}
    {U : Set V} {u v : U} {k : ℕ} {P : Fin k → G.Walk u.1 v.1}
    (hinj : Function.Injective P) (hpath : ∀ i, (P i).IsPath)
    (hdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j))
    (hsub : ∀ i, ∀ w ∈ (P i).support, w ∈ U) :
    HasInternallyDisjointPaths (G.induce U) u v k := by
  refine hasInternallyDisjointPaths_iff.mpr ⟨fun i ↦ (P i).induce U (hsub i), ?_, ?_, ?_⟩
  · intro i j hij
    apply hinj
    have h := congrArg (Walk.map (Embedding.induce U).toHom) hij
    rwa [Walk.map_induce, Walk.map_induce] at h
  · intro i
    rw [Walk.isPath_def]
    have hsup := congrArg Walk.support (Walk.map_induce (P i) (hsub i))
    rw [Walk.support_map] at hsup
    exact List.Nodup.of_map _ (hsup ▸ (hpath i).support_nodup)
  · intro i j hij
    rw [Walk.internallyDisjoint_def]
    intro x hx₁ hx₂
    have hmem : ∀ r, x ∈ ((P r).induce U (hsub r)).support → x.1 ∈ (P r).support := by
      intro r hx
      have hsup := congrArg Walk.support (Walk.map_induce (P r) (hsub r))
      rw [Walk.support_map] at hsup
      exact hsup ▸ List.mem_map_of_mem hx
    rcases Walk.internallyDisjoint_def.mp (hdisj hij) x.1 (hmem i hx₁) (hmem j hx₂) with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

private theorem exists_min_length_paths {V : Type*} {G : SimpleGraph V} {u v : V} {k : ℕ}
    (h : HasInternallyDisjointPaths G u v k) :
    ∃ P : Fin k → G.Walk u v,
      (Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
        Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) ∧
      ∀ P' : Fin k → G.Walk u v,
        Function.Injective P' → (∀ i, (P' i).IsPath) →
        (Pairwise fun i j ↦ (P' i).InternallyDisjoint (P' j)) →
        ∑ i, (P i).length ≤ ∑ i, (P' i).length := by
  rcases hasInternallyDisjointPaths_iff.mp h with ⟨P₀, hP₀⟩
  let S_len : Set ℕ := {n | ∃ P : Fin k → G.Walk u v,
    (Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
      Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) ∧ ∑ i, (P i).length = n}
  have hne : S_len.Nonempty := ⟨∑ i, (P₀ i).length, P₀, hP₀, rfl⟩
  rcases Nat.sInf_mem hne with ⟨P, hP, hsum⟩
  exact ⟨P, hP, fun P' hinj' hpath' hdisj' ↦ hsum ▸ Nat.sInf_le ⟨P', ⟨hinj', hpath', hdisj'⟩, rfl⟩⟩

private theorem isVertexSep_of_ne_component {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : ↑Sᶜ}
    (hne : (G.induce Sᶜ).connectedComponentMk u ≠ (G.induce Sᶜ).connectedComponentMk v) :
    G.IsVertexSep u.1 v.1 S := by
  rw [isVertexSep_iff_not_reachable_induce_compl]
  exact ⟨u.2, v.2, fun hr ↦ hne (ConnectedComponent.eq.mpr hr)⟩

private theorem walk_mem_component_of_disjoint_cut {V : Type*} {G : SimpleGraph V} {S : Set V}
    {C : (G.induce Sᶜ).ConnectedComponent} {b : V} :
    ∀ {a : V} (p : G.Walk a b), a ∈ Subtype.val '' C.supp →
      (∀ w ∈ p.support, w ∉ S) → b ∈ Subtype.val '' C.supp
  | _, .nil, ha, _ => ha
  | _, @Walk.cons _ _ _ c _ hadj q, ha, hp => by
    rcases ha with ⟨z, hz, rfl⟩
    have hcS : c ∉ S := hp c (by rw [Walk.support_cons]; simp [q.start_mem_support])
    have hadj' : (G.induce Sᶜ).Adj z ⟨c, hcS⟩ := induce_adj.mpr hadj
    have hcC : (⟨c, hcS⟩ : ↑Sᶜ) ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hz ⊢
      exact (ConnectedComponent.sound ⟨hadj'.toWalk⟩).symm.trans hz
    refine walk_mem_component_of_disjoint_cut q ⟨⟨c, hcS⟩, hcC, rfl⟩ fun w hw ↦ hp w ?_
    rw [Walk.support_cons]
    exact List.mem_cons_of_mem _ hw

private theorem exists_mem_cut_of_walk_exit {V : Type*} {G : SimpleGraph V} {S : Set V}
    {C : (G.induce Sᶜ).ConnectedComponent} {a b : V} (p : G.Walk a b)
    (ha : a ∈ Subtype.val '' C.supp) (hb : b ∉ Subtype.val '' C.supp) :
    ∃ s ∈ p.support, s ∈ S := by
  by_contra! hno
  exact hb (walk_mem_component_of_disjoint_cut p ha hno)

private theorem stay_in_sSubgraphSet_of_min_length {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hcliq : G.IsClique S) {C : (G.induce Sᶜ).ConnectedComponent} {a b : V}
    (ha : a ∈ Subtype.val '' C.supp) (hb : b ∈ sSubgraphSet S C) {k : ℕ}
    {P : Fin k → G.Walk a b} (hinj : Function.Injective P) (hpath : ∀ i, (P i).IsPath)
    (hdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j))
    (hmin : ∀ P' : Fin k → G.Walk a b, Function.Injective P' → (∀ i, (P' i).IsPath) →
      (Pairwise fun i j ↦ (P' i).InternallyDisjoint (P' j)) →
      ∑ i, (P i).length ≤ ∑ i, (P' i).length) :
    ∀ i, ∀ z ∈ (P i).support, z ∈ sSubgraphSet S C := by
  classical
  intro i z hz
  by_contra hz_out
  have hz_not_C : z ∉ Subtype.val '' C.supp := fun h ↦ hz_out (Or.inl h)
  have hz_not_S : z ∉ S := fun h ↦ hz_out (Or.inr h)
  have hz_ne_b : z ≠ b := fun h ↦ hz_out (h ▸ hb)
  have ha_not_S : a ∉ S := by rcases ha with ⟨y, _, rfl⟩; exact y.2
  set p₁ := (P i).takeUntil z hz
  set p₂ := (P i).dropUntil z hz
  have hp_dec : p₁.append p₂ = P i := (P i).take_spec hz
  have hp₁_path : p₁.IsPath := (hpath i).takeUntil hz
  have hp₂_path : p₂.IsPath := (hpath i).dropUntil hz
  obtain ⟨s₁, hs₁_p₁, hs₁S⟩ := exists_mem_cut_of_walk_exit p₁ ha hz_not_C
  obtain ⟨s₂, hs₂_p₂, hs₂S⟩ : ∃ s₂ ∈ p₂.support, s₂ ∈ S := by
    rcases hb with hbC | hbS
    · obtain ⟨s₂, hs₂_rev, hs₂S⟩ := exists_mem_cut_of_walk_exit p₂.reverse hbC hz_not_C
      rw [Walk.support_reverse, List.mem_reverse] at hs₂_rev
      exact ⟨s₂, hs₂_rev, hs₂S⟩
    · exact ⟨b, p₂.end_mem_support, hbS⟩
  set A₁ := p₁.takeUntil s₁ hs₁_p₁
  set B₁ := p₁.dropUntil s₁ hs₁_p₁
  set B₂ := p₂.takeUntil s₂ hs₂_p₂
  set A₂ := p₂.dropUntil s₂ hs₂_p₂
  have hp₁_dec : A₁.append B₁ = p₁ := p₁.take_spec hs₁_p₁
  have hp₂_dec : B₂.append A₂ = p₂ := p₂.take_spec hs₂_p₂
  have hs₁_ne_z : s₁ ≠ z := fun h ↦ hz_not_S (h ▸ hs₁S)
  have hz_ne_s₂ : z ≠ s₂ := fun h ↦ hz_not_S (h.symm ▸ hs₂S)
  have hs₁_ne_a : s₁ ≠ a := fun h ↦ ha_not_S (h ▸ hs₁S)
  have hmem_tail : ∀ {y}, y ∈ p₂.support → y ≠ z → y ∈ p₂.support.tail := by
    intro y hy hyz
    rcases hp₂ : p₂ with _ | ⟨_, _⟩
    · exact (hz_ne_b rfl).elim
    · rw [hp₂, Walk.support_cons, List.mem_cons] at hy
      exact hy.resolve_left hyz
  have hdisj_p₁_p₂ : ∀ x ∈ p₁.support, ∀ y ∈ p₂.support.tail, x ≠ y := by
    have hp_path : (p₁.append p₂).IsPath := by rw [hp_dec]; exact hpath i
    have hnodup := hp_path.support_nodup
    rw [Walk.support_append, List.nodup_append] at hnodup
    exact hnodup.2.2
  have hs₁_ne_b : s₁ ≠ b := fun h ↦ by
    have hs₁_p₂ : s₁ ∈ p₂.support.tail := h ▸ hmem_tail p₂.end_mem_support hz_ne_b.symm
    exact hdisj_p₁_p₂ s₁ hs₁_p₁ s₁ hs₁_p₂ rfl
  have hs₁_ne_s₂ : s₁ ≠ s₂ := fun h ↦ by
    have hs₁_p₂ : s₁ ∈ p₂.support.tail := h ▸ hmem_tail hs₂_p₂ hz_ne_s₂.symm
    exact hdisj_p₁_p₂ s₁ hs₁_p₁ s₁ hs₁_p₂ rfl
  have hadj_s : G.Adj s₁ s₂ := hcliq hs₁S hs₂S hs₁_ne_s₂
  let Q_i : G.Walk a b := A₁.append (Walk.cons hadj_s A₂)
  have hA₁_sub : ∀ x ∈ A₁.support, x ∈ p₁.support :=
    fun x hx ↦ Walk.support_takeUntil_subset_support p₁ hs₁_p₁ hx
  have hA₂_sub : ∀ x ∈ A₂.support, x ∈ p₂.support ∧ x ≠ z := by
    intro x hx
    refine ⟨Walk.support_dropUntil_subset_support p₂ hs₂_p₂ hx, ?_⟩
    rintro rfl
    have hp₂_path' : (B₂.append A₂).IsPath := by rw [hp₂_dec]; exact hp₂_path
    have hnodup₂ := hp₂_path'.support_nodup
    rw [Walk.support_append, List.nodup_append] at hnodup₂
    rcases hA₂ : A₂ with _ | ⟨_, _⟩
    · rw [hA₂, Walk.support_nil, List.mem_singleton] at hx
      exact hz_ne_s₂ hx
    · rw [hA₂, Walk.support_cons, List.mem_cons] at hx
      rcases hx with hxs₂ | htail
      · exact hz_ne_s₂ hxs₂
      · rw [hA₂, Walk.support_cons, List.tail_cons] at hnodup₂
        exact hnodup₂.2.2 _ B₂.start_mem_support _ htail rfl
  have hQ_sup : Q_i.support = A₁.support ++ A₂.support := by
    change (A₁.append (Walk.cons hadj_s A₂)).support = _
    rw [Walk.support_append, Walk.support_cons, List.tail_cons]
  have hQ_path : Q_i.IsPath := by
    rw [Walk.isPath_def, hQ_sup, List.nodup_append]
    refine ⟨(hp₁_path.takeUntil hs₁_p₁).support_nodup,
      (hp₂_path.dropUntil hs₂_p₂).support_nodup, fun x hx₁ y hx₂ hxy ↦ ?_⟩
    subst hxy
    rcases hA₂_sub x hx₂ with ⟨hxp₂, hxz⟩
    exact hdisj_p₁_p₂ x (hA₁_sub x hx₁) x (hmem_tail hxp₂ hxz) rfl
  have hQ_sub : ∀ w ∈ Q_i.support, w ∈ (P i).support := by
    intro w hw
    rw [hQ_sup, List.mem_append] at hw
    rcases hw with hw₁ | hw₂
    · exact Walk.support_takeUntil_subset_support (P i) hz (hA₁_sub w hw₁)
    · exact Walk.support_dropUntil_subset_support (P i) hz (hA₂_sub w hw₂).1
  have hB₁_pos : 1 ≤ B₁.length := by
    cases B₁ with | nil => exact (hs₁_ne_z rfl).elim | cons _ _ => simp
  have hB₂_pos : 1 ≤ B₂.length := by
    cases B₂ with | nil => exact (hz_ne_s₂ rfl).elim | cons _ _ => simp
  have hQ_lt : Q_i.length < (P i).length := by
    have hlen_p : (P i).length = A₁.length + B₁.length + (B₂.length + A₂.length) := by
      rw [← hp_dec, ← hp₁_dec, ← hp₂_dec, Walk.length_append, Walk.length_append,
        Walk.length_append]
    have hlen_q : Q_i.length = A₁.length + (A₂.length + 1) := by
      change (A₁.append (Walk.cons hadj_s A₂)).length = _
      rw [Walk.length_append, Walk.length_cons]
    omega
  let P' : Fin k → G.Walk a b := Function.update P i Q_i
  have hdisj' : Pairwise fun j₁ j₂ ↦ (P' j₁).InternallyDisjoint (P' j₂) := by
    intro j₁ j₂ hj
    rw [Walk.internallyDisjoint_def]
    intro w hw₁ hw₂
    have hw₁' : w ∈ (P j₁).support := by
      by_cases h1 : j₁ = i
      · subst h1; simp only [P', Function.update_self] at hw₁; exact hQ_sub w hw₁
      · simp only [P', Function.update_of_ne h1] at hw₁; exact hw₁
    have hw₂' : w ∈ (P j₂).support := by
      by_cases h2 : j₂ = i
      · subst h2; simp only [P', Function.update_self] at hw₂; exact hQ_sub w hw₂
      · simp only [P', Function.update_of_ne h2] at hw₂; exact hw₂
    exact Walk.internallyDisjoint_def.mp (hdisj hj) w hw₁' hw₂'
  have hinj' : Function.Injective P' := by
    intro j₁ j₂ heq
    by_contra hj_ne
    have hji : j₂ ≠ j₁ := fun h ↦ hj_ne h.symm
    have hs₁_Q : s₁ ∈ Q_i.support := by rw [hQ_sup]; exact List.mem_append_left _ A₁.end_mem_support
    have hs₁_Pi : s₁ ∈ (P i).support := hQ_sub s₁ hs₁_Q
    by_cases h1 : j₁ = i
    · subst h1
      simp only [P', Function.update_self, Function.update_of_ne hji] at heq
      rcases Walk.internallyDisjoint_def.mp (hdisj hj_ne) s₁ hs₁_Pi (heq ▸ hs₁_Q) with h | h
      · exact hs₁_ne_a h
      · exact hs₁_ne_b h
    · by_cases h2 : j₂ = i
      · subst h2
        simp only [P', Function.update_self, Function.update_of_ne h1] at heq
        rcases Walk.internallyDisjoint_def.mp (hdisj h1) s₁ (heq.symm ▸ hs₁_Q) hs₁_Pi with h | h
        · exact hs₁_ne_a h
        · exact hs₁_ne_b h
      · simp only [P', Function.update_of_ne h1, Function.update_of_ne h2] at heq
        exact hj_ne (hinj heq)
  have hpath' : ∀ j, (P' j).IsPath := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp [P', hQ_path]
    · simp [P', Function.update_of_ne hj, hpath j]
  have hsum_lt : ∑ j, (P' j).length < ∑ j, (P j).length := by
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · by_cases hj : j = i
      · subst hj; simp [P', hQ_lt.le]
      · simp [P', Function.update_of_ne hj]
    · simp [P', hQ_lt]
  exact hsum_lt.not_ge (hmin P' hinj' hpath' hdisj')

private theorem support_tail_stay_in_component {V : Type*} {G : SimpleGraph V} {S : Set V}
    {C : (G.induce Sᶜ).ConnectedComponent} {s₂ : V} (hs₂ : s₂ ∈ S) :
    ∀ {w : V} (q : G.Walk w s₂), q.IsPath → w ∈ Subtype.val '' C.supp →
      (∀ x ∈ q.support, x ≠ s₂ → x ∉ S) →
      ∀ x ∈ q.support, x ∈ sSubgraphSet S C ∧ (x ≠ s₂ → x ∈ Subtype.val '' C.supp)
  | _, .nil, _, _, _, x, hx => by
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨Or.inr hs₂, fun hne ↦ (hne rfl).elim⟩
  | _, @Walk.cons _ _ _ w' _ hadj q', hq, hw, hnoS, x, hx => by
    rcases hw with ⟨z, hz, rfl⟩
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨Or.inl ⟨z, hz, rfl⟩, fun _ ↦ ⟨z, hz, rfl⟩⟩
    · rw [Walk.cons_isPath_iff] at hq
      by_cases hw' : w' = s₂
      · subst hw'
        cases q' with
        | nil =>
          simp only [Walk.support_nil, List.mem_singleton] at hx'
          subst hx'
          exact ⟨Or.inr hs₂, fun hne ↦ (hne rfl).elim⟩
        | cons _ r =>
          rw [Walk.cons_isPath_iff] at hq
          exact (hq.1.2 r.end_mem_support).elim
      · have hw'S : w' ∉ S :=
          hnoS w' (by rw [Walk.support_cons]; simp [q'.start_mem_support]) hw'
        have hadj' : (G.induce Sᶜ).Adj z ⟨w', hw'S⟩ := induce_adj.mpr hadj
        have hw'C : (⟨w', hw'S⟩ : ↑Sᶜ) ∈ C.supp := by
          rw [ConnectedComponent.mem_supp_iff] at hz ⊢
          exact (ConnectedComponent.sound ⟨hadj'.toWalk⟩).symm.trans hz
        refine support_tail_stay_in_component hs₂ q' hq.1 ⟨⟨w', hw'S⟩, hw'C, rfl⟩
          (fun y hy hne ↦ hnoS y ?_ hne) x hx'
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem _ hy

private theorem internal_avoid_clique_of_saturates {W : Type*} [Finite W] {H : SimpleGraph W}
    {S₀ : Set W} (hcliq : H.IsClique S₀) {s₁ s₂ : W} (hs₁ : s₁ ∈ S₀) (hs₂ : s₂ ∈ S₀)
    (hne : s₁ ≠ s₂) {P : Fin (H.neighborSet s₁).ncard → H.Walk s₁ s₂}
    (hinj : Function.Injective P) (hpath : ∀ i, (P i).IsPath)
    (hdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j))
    {i : Fin (H.neighborSet s₁).ncard} (hi : (P i).getVert 1 ∉ S₀) :
    2 ≤ (P i).length ∧ ∀ x ∈ (P i).support, x ∈ S₀ → x = s₁ ∨ x = s₂ := by
  have h1_ne : (P i).getVert 1 ≠ s₂ := fun h ↦ hi (h.symm ▸ hs₂)
  refine ⟨two_le_length_of_getVert_one_ne hne h1_ne, fun x hx hxS ↦ ?_⟩
  by_contra! hne_end
  have hadj : H.Adj s₁ x := hcliq hs₁ hxS hne_end.1.symm
  have hx_mem : x ∈ H.neighborSet s₁ \ {s₂} := ⟨hadj, hne_end.2⟩
  have hval :=
    (mem_support_iff_eq_getVert_one_of_eq_ncard_neighborSet hne hinj hpath hdisj i hx_mem).mp hx
  exact hi (hval ▸ hxS)

private theorem card_sdiff_pair_of_mem {V : Type*} [Finite V] {S : Set V} {s₁ s₂ : V}
    [Fintype ↑(S \ {s₁, s₂})] (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hne : s₁ ≠ s₂) :
    Fintype.card ↑(S \ {s₁, s₂}) = S.ncard - 2 ∧ 2 ≤ S.ncard := by
  refine ⟨?_, ?_⟩
  · rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hdiff : S \ {s₁, s₂} = (S \ {s₁}) \ {s₂} := by ext x; simp [and_assoc]
    have hs₂' : s₂ ∈ S \ {s₁} := ⟨hs₂, hne.symm⟩
    rw [hdiff, Set.ncard_sdiff_singleton_of_mem hs₂', Set.ncard_sdiff_singleton_of_mem hs₁]
    omega
  · calc
      2 = ({s₁, s₂} : Set V).ncard := (Set.ncard_pair hne).symm
      _ ≤ S.ncard :=
        Set.ncard_le_ncard (by rintro x (rfl | rfl) <;> assumption) (Set.toFinite _)

private theorem ncard_neighborSet_sSubgraph_split {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hcliq : G.IsClique S) (C : (G.induce Sᶜ).ConnectedComponent) {s : V}
    (hs : s ∈ S) :
    ((sSubgraph G S C).neighborSet ⟨s, Or.inr hs⟩).ncard =
      (G.neighborSet s ∩ Subtype.val '' C.supp).ncard + (S.ncard - 1) ∧
    ({x : sSubgraphSet S C | (sSubgraph G S C).Adj ⟨s, Or.inr hs⟩ x ∧ x.1 ∉ S}).ncard =
      (G.neighborSet s ∩ Subtype.val '' C.supp).ncard := by
  have himg_all : Subtype.val '' ((sSubgraph G S C).neighborSet ⟨s, Or.inr hs⟩) =
      (G.neighborSet s ∩ Subtype.val '' C.supp) ∪ (S \ {s}) := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨y, hyC | hyS⟩, hadj, rfl⟩
      · exact Or.inl ⟨induce_adj.mp hadj, hyC⟩
      · exact Or.inr ⟨hyS, (induce_adj.mp hadj).ne'⟩
    · rintro (⟨hadj, hxC⟩ | ⟨hxS, hxs⟩)
      · exact ⟨⟨x, Or.inl hxC⟩, induce_adj.mpr hadj, rfl⟩
      · exact ⟨⟨x, Or.inr hxS⟩, induce_adj.mpr (hcliq hs hxS (Ne.symm hxs)), rfl⟩
  have himg_out : Subtype.val ''
      {x : sSubgraphSet S C | (sSubgraph G S C).Adj ⟨s, Or.inr hs⟩ x ∧ x.1 ∉ S} =
      G.neighborSet s ∩ Subtype.val '' C.supp := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨y, hyC | hyS⟩, ⟨hadj, hy_not⟩, rfl⟩
      · exact ⟨induce_adj.mp hadj, hyC⟩
      · exact (hy_not hyS).elim
    · rintro ⟨hadj, z, hzC, rfl⟩
      exact ⟨⟨z.1, Or.inl ⟨z, hzC, rfl⟩⟩, ⟨induce_adj.mpr hadj, z.2⟩, rfl⟩
  have hdisj : Disjoint (G.neighborSet s ∩ Subtype.val '' C.supp) (S \ {s}) := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨_, z, _, rfl⟩ ⟨hzS, _⟩
    exact z.2 hzS
  refine ⟨?_, ?_⟩
  · rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg_all,
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem hs]
  · rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg_out]

/-! ### 1. Lemma 3.1: Component degree upper bound -/

/-- For any vertex subset `S` of a finite ideally connected graph `G` (and in particular any
`κ`-clique cut), at most one connected component of `G - S` contains a vertex of degree strictly
greater than `S.ncard` in `G`. -/
theorem subsingleton_components_degree_gt {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hIC : IsIdeallyConnected G) :
    {C : (G.induce Sᶜ).ConnectedComponent |
      ∃ v : ↑Sᶜ, v ∈ C.supp ∧ S.ncard < (G.neighborSet v.1).ncard}.Subsingleton := by
  rintro C₁ ⟨v₁, hv₁, hgt₁⟩ C₂ ⟨v₂, hv₂, hgt₂⟩
  by_contra hne
  rw [ConnectedComponent.mem_supp_iff] at hv₁ hv₂
  have hcv : (G.induce Sᶜ).connectedComponentMk v₁ ≠ (G.induce Sᶜ).connectedComponentMk v₂ :=
    fun h ↦ hne (hv₁.symm.trans (h.trans hv₂))
  have hsep : G.IsVertexSep v₁.1 v₂.1 S := isVertexSep_of_ne_component hcv
  have hle : localConnectivity G v₁.1 v₂.1 ≤ S.ncard :=
    localConnectivity_le_ncard_of_isVertexSep hsep
  rw [isIdeallyConnected_iff.mp hIC hsep.ne] at hle
  omega

/-- For vertices `u, v` in distinct connected components of `G - S` in a finite ideally connected
graph `G` with a `κ`-clique cut `S`, both `min (G.neighborSet u.1).ncard (G.neighborSet v.1).ncard`
and `localConnectivity G u.1 v.1` equal `S.ncard`. -/
theorem min_ncard_neighborSet_eq_of_ne_component {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : IsKappaCliqueCut G S) (hIC : IsIdeallyConnected G) {u v : ↑Sᶜ}
    (hne : (G.induce Sᶜ).connectedComponentMk u ≠ (G.induce Sᶜ).connectedComponentMk v) :
    min (G.neighborSet u.1).ncard (G.neighborSet v.1).ncard = S.ncard ∧
      localConnectivity G u.1 v.1 = S.ncard := by
  have hsep := isVertexSep_of_ne_component hne
  have hle := localConnectivity_le_ncard_of_isVertexSep hsep
  have hge_u := hS.ncard_le_ncard_neighborSet u.1
  have hge_v := hS.ncard_le_ncard_neighborSet v.1
  have heq_ic := isIdeallyConnected_iff.mp hIC hsep.ne
  omega

/-! ### 2. Lemma 3.2: Cross-cut vertex–clique degree & connectivity -/

/-- In a finite ideally connected graph `G` with a `κ`-clique cut `S`, every vertex `u ∉ S` has
degree at most `(G.neighborSet s).ncard` for every `s ∈ S`. -/
theorem ncard_neighborSet_le_of_notMem_of_mem {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : IsKappaCliqueCut G S) (hIC : IsIdeallyConnected G) {u s : V}
    (hu : u ∉ S) (hs : s ∈ S) :
    (G.neighborSet u).ncard ≤ (G.neighborSet s).ncard := by
  by_contra! hlt
  have hne : s ≠ u := fun h ↦ hu (h ▸ hs)
  rcases hasInternallyDisjointPaths_iff.mp
    ((isIdeallyConnected_iff_forall_le.mp hIC) hne hlt.le) with ⟨P, hinj, hpath, hdisj⟩
  let C := (G.induce Sᶜ).connectedComponentMk ⟨u, hu⟩
  have _ : Nontrivial (G.induce Sᶜ).ConnectedComponent := hS.nontrivial_connectedComponent
  obtain ⟨C', hC'⟩ := exists_ne C
  obtain ⟨z, hzC', hadj_sz⟩ := hS.exists_adj_mem_component hs C'
  have hzu : z.1 ≠ u := fun heq ↦ by
    have hzu' : z = ⟨u, hu⟩ := Subtype.ext heq
    subst hzu'
    rw [ConnectedComponent.mem_supp_iff] at hzC'
    exact hC' hzC'.symm
  have hz_mem : z.1 ∈ G.neighborSet s \ {u} := ⟨hadj_sz, hzu⟩
  obtain ⟨i, hi_mem, -⟩ :=
    (saturates_iff.mp (saturates_of_eq_ncard_neighborSet hne hinj hpath hdisj)) z.1 hz_mem
  have hi_vert : z.1 = (P i).getVert 1 :=
    (mem_support_iff_eq_getVert_one_of_eq_ncard_neighborSet hne hinj hpath hdisj i hz_mem).mp
      hi_mem
  cases hp_eq : P i with
  | nil => exact hne rfl
  | @cons _ w _ hadj_sw q =>
    have hwz : w = z.1 := by
      have h1 : (P i).getVert 1 = w := by simp [hp_eq]
      exact h1.symm.trans hi_vert.symm
    subst hwz
    have hq_path : (Walk.cons hadj_sw q).IsPath := hp_eq ▸ hpath i
    rw [Walk.cons_isPath_iff] at hq_path
    have hno_S : ∀ x ∈ q.support, x ∉ S := by
      intro x hx hxS
      have hxs : x ≠ s := fun h ↦ hq_path.2 (h ▸ hx)
      have hxu : x ≠ u := fun h ↦ hu (h ▸ hxS)
      have hx_nbr : x ∈ G.neighborSet s \ {u} := ⟨hS.isClique hs hxS hxs.symm, hxu⟩
      have hx_pi : x ∈ (P i).support := by
        rw [hp_eq, Walk.support_cons]; exact List.mem_cons_of_mem _ hx
      have hx_eq : x = (P i).getVert 1 :=
        (mem_support_iff_eq_getVert_one_of_eq_ncard_neighborSet hne hinj hpath hdisj i hx_nbr).mp
          hx_pi
      exact z.2 (hx_eq.trans hi_vert.symm ▸ hxS)
    rcases walk_mem_component_of_disjoint_cut q ⟨z, hzC', rfl⟩ hno_S with ⟨y, hyC', hyu⟩
    have hyu' : y = ⟨u, hu⟩ := Subtype.ext hyu
    subst hyu'
    rw [ConnectedComponent.mem_supp_iff] at hyC'
    exact hC' hyC'.symm

/-- For a vertex `u ∉ S` of an `S`-subgraph `H = sSubgraph G S C` and any `s ∈ S` in an ideally
connected graph `G` with `κ`-clique cut `S`, `deg_H(u) = deg_G(u) ≤ deg_H(s) < deg_G(s)` and
`κ_H(u, s) = κ_G(u, s) = deg_H(u)`. -/
theorem sSubgraph_degree_and_localConnectivity_of_notMem_of_mem {V : Type*} [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsKappaCliqueCut G S) (hIC : IsIdeallyConnected G)
    (C : (G.induce Sᶜ).ConnectedComponent) {u : sSubgraphSet S C} (hu : u.1 ∉ S)
    {s : V} (hs : s ∈ S) :
    let s' : sSubgraphSet S C := ⟨s, Or.inr hs⟩
    ((sSubgraph G S C).neighborSet u).ncard = (G.neighborSet u.1).ncard ∧
      (G.neighborSet u.1).ncard ≤ ((sSubgraph G S C).neighborSet s').ncard ∧
      ((sSubgraph G S C).neighborSet s').ncard < (G.neighborSet s).ncard ∧
      localConnectivity (sSubgraph G S C) u s' = ((sSubgraph G S C).neighborSet u).ncard ∧
      localConnectivity G u.1 s = ((sSubgraph G S C).neighborSet u).ncard := by
  dsimp only
  set s' : sSubgraphSet S C := ⟨s, Or.inr hs⟩
  have hne_val : u.1 ≠ s := fun h ↦ hu (h ▸ hs)
  have hne_sub : u ≠ s' := fun h ↦ hne_val (congrArg Subtype.val h)
  have hdeg_eq := ncard_neighborSet_sSubgraph_of_notMem C hu
  have hdeg_lt := hS.ncard_neighborSet_sSubgraph_lt_of_mem C hs
  have hdeg_le_G := ncard_neighborSet_le_of_notMem_of_mem hS hIC hu hs
  have hpaths_G : HasInternallyDisjointPaths G u.1 s (G.neighborSet u.1).ncard :=
    (isIdeallyConnected_iff_forall_le.mp hIC) hne_val hdeg_le_G
  obtain ⟨P, ⟨hinj, hpath, hdisj⟩, hmin⟩ := exists_min_length_paths hpaths_G
  have huC : u.1 ∈ Subtype.val '' C.supp := u.2.resolve_right hu
  have hstay := stay_in_sSubgraphSet_of_min_length hS.isClique huC (Or.inr hs) hinj hpath hdisj hmin
  have hpaths_H : HasInternallyDisjointPaths (sSubgraph G S C) u s' (G.neighborSet u.1).ncard :=
    hasInternallyDisjointPaths_induce_of_subset hinj hpath hdisj hstay
  have hle_s' : (G.neighborSet u.1).ncard ≤ ((sSubgraph G S C).neighborSet s').ncard :=
    hpaths_H.le_ncard_neighborSet_right hne_sub
  have hloc_H : localConnectivity (sSubgraph G S C) u s' =
      ((sSubgraph G S C).neighborSet u).ncard := by
    apply le_antisymm
    · exact (localConnectivity_le_min_ncard_neighborSet hne_sub).trans (min_le_left _ _)
    · rw [hdeg_eq]; exact (le_localConnectivity_iff hne_sub).mpr hpaths_H
  have hloc_G : localConnectivity G u.1 s = ((sSubgraph G S C).neighborSet u).ncard := by
    rw [isIdeallyConnected_iff.mp hIC hne_val, min_eq_left hdeg_le_G, hdeg_eq]
  exact ⟨hdeg_eq, hle_s', hdeg_lt, hloc_H, hloc_G⟩

/-! ### 3. Corollary 3.3: Uniqueness of $\kappa$-clique cuts & maximum degree -/

/-- An ideally connected finite graph `G` has at most one `κ`-clique cut. -/
theorem eq_of_isKappaCliqueCut {V : Type*} [Finite V] {G : SimpleGraph V} {S S' : Set V}
    (hIC : IsIdeallyConnected G) (hS : IsKappaCliqueCut G S) (hS' : IsKappaCliqueCut G S') :
    S = S' := by
  have hcard : S.ncard = S'.ncard := by
    have heq : (S.ncard : ℕ∞) = (S'.ncard : ℕ∞) :=
      hS.ncard_eq_vertexConnectivity.trans hS'.ncard_eq_vertexConnectivity.symm
    exact_mod_cast heq
  by_contra hne
  have hnsub₁ : ¬ S ⊆ S' := fun hsub ↦
    hne (Set.eq_of_subset_of_ncard_le hsub hcard.symm.le (Set.toFinite _))
  have hnsub₂ : ¬ S' ⊆ S := fun hsub ↦
    hne (Set.eq_of_subset_of_ncard_le hsub hcard.le (Set.toFinite _)).symm
  obtain ⟨s, hsS, hs_not_S'⟩ := Set.not_subset.mp hnsub₁
  obtain ⟨s', hs'S', hs'_not_S⟩ := Set.not_subset.mp hnsub₂
  let C := (G.induce Sᶜ).connectedComponentMk ⟨s', hs'_not_S⟩
  let u : sSubgraphSet S C := ⟨s', Or.inl ⟨⟨s', hs'_not_S⟩, rfl, rfl⟩⟩
  have h1 := sSubgraph_degree_and_localConnectivity_of_notMem_of_mem hS hIC C (u := u) hs'_not_S hsS
  let C' := (G.induce S'ᶜ).connectedComponentMk ⟨s, hs_not_S'⟩
  let u' : sSubgraphSet S' C' := ⟨s, Or.inl ⟨⟨s, hs_not_S'⟩, rfl, rfl⟩⟩
  have h2 :=
    sSubgraph_degree_and_localConnectivity_of_notMem_of_mem hS' hIC C' (u := u') hs_not_S' hs'S'
  have hlt₁ : (G.neighborSet s').ncard < (G.neighborSet s).ncard := h1.2.1.trans_lt h1.2.2.1
  have hlt₂ : (G.neighborSet s).ncard < (G.neighborSet s').ncard := h2.2.1.trans_lt h2.2.2.1
  omega

/-- In a finite ideally connected graph `G` with a `κ`-clique cut `S`, the maximum degree
`G.maxDegree` equals the maximum of `G.degree` over `S` and is at least `S.ncard + 1`. -/
theorem maxDegree_eq_sup_of_isKappaCliqueCut {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Set V} [Fintype S] (hS : IsKappaCliqueCut G S)
    (hIC : IsIdeallyConnected G) :
    G.maxDegree =
        S.toFinset.sup' (Set.toFinset_nonempty.mpr hS.nonempty_cut) (fun v ↦ G.degree v) ∧
      S.ncard + 1 ≤ G.maxDegree := by
  have _ : Nonempty V := hS.connected.nonempty
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  have hv₀S : v₀ ∈ S := by
    by_contra hv₀_not
    obtain ⟨s, hs⟩ := hS.nonempty_cut
    let C := (G.induce Sᶜ).connectedComponentMk ⟨v₀, hv₀_not⟩
    let u : sSubgraphSet S C := ⟨v₀, Or.inl ⟨⟨v₀, hv₀_not⟩, rfl, rfl⟩⟩
    have hlem :=
      sSubgraph_degree_and_localConnectivity_of_notMem_of_mem hS hIC C (u := u) hv₀_not hs
    have hlt : G.degree v₀ < G.degree s := by
      rw [← ncard_neighborSet_eq_degree, ← ncard_neighborSet_eq_degree]
      exact hlem.2.1.trans_lt hlem.2.2.1
    exact (hlt.trans_le (G.degree_le_maxDegree s)).ne' hv₀
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · rw [hv₀]
    exact Finset.le_sup' (fun v ↦ G.degree v) (Set.mem_toFinset.mpr hv₀S)
  · exact Finset.sup'_le _ _ fun s _ ↦ G.degree_le_maxDegree s
  · obtain ⟨s, hs⟩ := hS.nonempty_cut
    have _ : Nontrivial (G.induce Sᶜ).ConnectedComponent := hS.nontrivial_connectedComponent
    let C : (G.induce Sᶜ).ConnectedComponent := Classical.arbitrary _
    have hge := hS.ncard_neighborSet_sSubgraph_ge_of_mem C hs
    have hlt := hS.ncard_neighborSet_sSubgraph_lt_of_mem C hs
    have hmax : (G.neighborSet s).ncard ≤ G.maxDegree := by
      rw [ncard_neighborSet_eq_degree]; exact G.degree_le_maxDegree s
    omega

/-! ### 4. Clique-pair $S$-subgraph degree order & unguarded counterexample -/

/-- In a finite ideally connected graph `G` with a `κ`-clique cut `S`, for distinct `s₁, s₂ ∈ S`
with `(G.neighborSet s₁).ncard ≤ (G.neighborSet s₂).ncard` and every component `C` of `G - S`, both
`min deg_H(s₁) deg_H(s₂)` and `κ_H(s₁, s₂)` in `H = sSubgraph G S C` equal `deg_H(s₁)`. -/
theorem sSubgraph_min_degree_and_localConnectivity_of_mem {V : Type*} [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsKappaCliqueCut G S) (hIC : IsIdeallyConnected G)
    {s₁ s₂ : V} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hne : s₁ ≠ s₂)
    (hle : (G.neighborSet s₁).ncard ≤ (G.neighborSet s₂).ncard)
    (C : (G.induce Sᶜ).ConnectedComponent) :
    let s₁' : sSubgraphSet S C := ⟨s₁, Or.inr hs₁⟩
    let s₂' : sSubgraphSet S C := ⟨s₂, Or.inr hs₂⟩
    min ((sSubgraph G S C).neighborSet s₁').ncard ((sSubgraph G S C).neighborSet s₂').ncard =
        ((sSubgraph G S C).neighborSet s₁').ncard ∧
      localConnectivity (sSubgraph G S C) s₁' s₂' =
        ((sSubgraph G S C).neighborSet s₁').ncard := by
  classical
  dsimp only
  set s₁' : sSubgraphSet S C := ⟨s₁, Or.inr hs₁⟩
  set s₂' : sSubgraphSet S C := ⟨s₂, Or.inr hs₂⟩
  have hne' : s₁' ≠ s₂' := fun h ↦ hne (congrArg Subtype.val h)
  let _ := Fintype.ofFinite V
  rcases hasInternallyDisjointPaths_iff.mp
    ((isIdeallyConnected_iff_forall_le.mp hIC) hne hle) with ⟨P, hinj, hpath, hdisj⟩
  let c := (G.neighborSet s₁).ncard
  let I_C := {i : Fin c // (P i).getVert 1 ∈ Subtype.val '' C.supp}
  have hstay_I : ∀ x : I_C, ∀ w ∈ (P x.1).support,
      w ∈ sSubgraphSet S C ∧ (w ≠ s₁ → w ≠ s₂ → w ∈ Subtype.val '' C.supp) := by
    intro ⟨i, hiC⟩ w hw
    have hi_not_S : (P i).getVert 1 ∉ S := by rcases hiC with ⟨z, _, h⟩; exact h ▸ z.2
    have hno := internal_avoid_clique_of_saturates hS.isClique hs₁ hs₂ hne hinj hpath hdisj
      hi_not_S
    cases hp_eq : P i with
    | nil => exact (hne rfl).elim
    | @cons _ v₁ _ hadj₁ q =>
      have hv₁ : v₁ = (P i).getVert 1 := by simp [hp_eq]
      have hq_path : (Walk.cons hadj₁ q).IsPath := hp_eq ▸ hpath i
      rw [Walk.cons_isPath_iff] at hq_path
      have hq_noS : ∀ y ∈ q.support, y ≠ s₂ → y ∉ S := by
        intro y hy hy₂ hyS
        have hy_pi : y ∈ (P i).support := by
          rw [hp_eq, Walk.support_cons]; exact List.mem_cons_of_mem _ hy
        rcases hno.2 y hy_pi hyS with rfl | rfl
        · exact hq_path.2 hy
        · exact hy₂ rfl
      rw [hp_eq, Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hwq
      · exact ⟨Or.inr hs₁, fun h ↦ (h rfl).elim⟩
      · have hres := support_tail_stay_in_component hs₂ q hq_path.1 (hv₁ ▸ hiC) hq_noS w hwq
        exact ⟨hres.1, fun _ hw₂ ↦ hres.2 hw₂⟩
  have hadj_12 : (sSubgraph G S C).Adj s₁' s₂' := induce_adj.mpr (hS.isClique hs₁ hs₂ hne)
  let ι := I_C ⊕ ↑(S \ {s₁, s₂}) ⊕ Unit
  let Q : ι → (sSubgraph G S C).Walk s₁' s₂'
    | .inl x => (P x.1).induce (sSubgraphSet S C) fun w hw ↦ (hstay_I x w hw).1
    | .inr (.inl s') =>
      Walk.cons (v := ⟨s'.1, Or.inr s'.2.1⟩)
        (induce_adj.mpr (hS.isClique hs₁ s'.2.1 (fun h ↦ s'.2.2 (Or.inl h.symm))))
        (Walk.cons (induce_adj.mpr (hS.isClique s'.2.1 hs₂ (fun h ↦ s'.2.2 (Or.inr h)))) .nil)
    | .inr (.inr ()) => hadj_12.toWalk
  have hQ_len_inl : ∀ x : I_C, 2 ≤ (Q (.inl x)).length := by
    intro ⟨i, hiC⟩
    have hi_not_S : (P i).getVert 1 ∉ S := by rcases hiC with ⟨z, _, h⟩; exact h ▸ z.2
    have h2 := (internal_avoid_clique_of_saturates hS.isClique hs₁ hs₂ hne hinj hpath hdisj
      hi_not_S).1
    have hmap := congrArg Walk.length
      (Walk.map_induce (s := sSubgraphSet S C) (P i)
        (fun w hw ↦ (hstay_I ⟨i, hiC⟩ w hw).1))
    rw [Walk.length_map] at hmap
    rw [hmap]
    exact h2
  have hQ_path : ∀ a : ι, (Q a).IsPath := by
    rintro (x | s' | ⟨⟩)
    · rw [Walk.isPath_def]
      have hsup := congrArg Walk.support
        (Walk.map_induce (s := sSubgraphSet S C) (P x.1)
          (fun w hw ↦ (hstay_I x w hw).1))
      rw [Walk.support_map] at hsup
      exact List.Nodup.of_map _ (hsup ▸ (hpath x.1).support_nodup)
    · rw [Walk.isPath_def]
      have h1 : s₁' ≠ ⟨s'.1, Or.inr s'.2.1⟩ :=
        fun h ↦ s'.2.2 (Or.inl (congrArg Subtype.val h).symm)
      have h2 : (⟨s'.1, Or.inr s'.2.1⟩ : sSubgraphSet S C) ≠ s₂' :=
        fun h ↦ s'.2.2 (Or.inr (congrArg Subtype.val h))
      simp [Q, Walk.support_cons, h1, h2, hne']
    · exact Walk.IsPath.cons (by simp) (by simp [hne'])
  have hQ_int : ∀ a : ι, ∀ w ∈ (Q a).support, w ≠ s₁' → w ≠ s₂' →
      match a with
      | .inl x => w.1 ∈ (P x.1).support ∧ w.1 ∈ Subtype.val '' C.supp
      | .inr (.inl s') => w.1 = s'.1
      | .inr (.inr ()) => False := by
    rintro (x | s' | ⟨⟩) w hw hw₁ hw₂
    · have hsup := congrArg Walk.support
        (Walk.map_induce (s := sSubgraphSet S C) (P x.1)
          (fun w hw ↦ (hstay_I x w hw).1))
      rw [Walk.support_map] at hsup
      have hw_P : w.1 ∈ (P x.1).support := hsup ▸ List.mem_map_of_mem hw
      exact ⟨hw_P, (hstay_I x w.1 hw_P).2
        (fun h ↦ hw₁ (Subtype.ext h)) (fun h ↦ hw₂ (Subtype.ext h))⟩
    · simp only [Q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact (hw₁ rfl).elim
      · rfl
      · exact (hw₂ rfl).elim
    · simp only [Q, Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hw₁ rfl
      · exact hw₂ rfl
  have hQ_disj : Pairwise fun a b ↦ (Q a).InternallyDisjoint (Q b) := by
    intro a b hab
    rw [Walk.internallyDisjoint_def]
    intro w hw_a hw_b
    by_contra! hne_end
    have ha := hQ_int a w hw_a hne_end.1 hne_end.2
    have hb := hQ_int b w hw_b hne_end.1 hne_end.2
    rcases a with x | s_a | ⟨⟩ <;> rcases b with y | s_b | ⟨⟩
    · have hxy : x.1 ≠ y.1 := fun h ↦ hab (congrArg Sum.inl (Subtype.ext h))
      rcases Walk.internallyDisjoint_def.mp (hdisj hxy) w.1 ha.1 hb.1 with h | h
      · exact hne_end.1 (Subtype.ext h)
      · exact hne_end.2 (Subtype.ext h)
    · rcases ha.2 with ⟨z, _, hz⟩; exact z.2 (hz.trans hb ▸ s_b.2.1)
    · exact hb
    · rcases hb.2 with ⟨z, _, hz⟩; exact z.2 (hz.trans ha ▸ s_a.2.1)
    · exact hab (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (ha.symm.trans hb)))
    · exact hb
    · exact ha
    · exact ha
    · exact hab rfl
  have hQ_inj : Function.Injective Q :=
    injective_of_internallyDisjoint hne' hQ_path hQ_disj fun a b ha hb ↦ by
      have hnot1 : ∀ z : ι, (Q z).length = 1 → z = .inr (.inr ()) := by
        rintro (x | s' | ⟨⟩) hz
        · have h2 := hQ_len_inl x; omega
        · change 2 = 1 at hz; omega
        · rfl
      exact (hnot1 a ha).trans (hnot1 b hb).symm
  let e_nbr : Fin c ≃ G.neighborSet s₁ :=
    Equiv.ofBijective _ (bijective_getVert_one_of_eq_ncard_neighborSet hne hinj hpath hdisj)
  have hcard_IC : Fintype.card I_C = (G.neighborSet s₁ ∩ Subtype.val '' C.supp).ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨(e_nbr x.1).1, (e_nbr x.1).2, x.2⟩
        invFun := fun y ↦ ⟨e_nbr.symm ⟨y.1, y.2.1⟩, by
          have h : (P (e_nbr.symm ⟨y.1, y.2.1⟩)).getVert 1 = y.1 :=
            congrArg (fun z : G.neighborSet s₁ ↦ z.1) (e_nbr.apply_symm_apply ⟨y.1, y.2.1⟩)
          rw [h]; exact y.2.2⟩
        left_inv := fun x ↦ Subtype.ext (e_nbr.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext
          (congrArg (fun z : G.neighborSet s₁ ↦ z.1) (e_nbr.apply_symm_apply _)) }
  rcases card_sdiff_pair_of_mem hs₁ hs₂ hne with ⟨hcard_S2, hS_ge2⟩
  have hdeg_s₁' : ((sSubgraph G S C).neighborSet s₁').ncard =
      (G.neighborSet s₁ ∩ Subtype.val '' C.supp).ncard + (S.ncard - 1) :=
    (ncard_neighborSet_sSubgraph_split hS.isClique C hs₁).1
  have hcard_ι : ((sSubgraph G S C).neighborSet s₁').ncard ≤ Fintype.card ι := by
    simp only [ι, Fintype.card_sum, Fintype.card_unique, hcard_IC, hcard_S2]
    omega
  have hpaths_H := hasInternallyDisjointPaths_of_fintype hcard_ι Q hQ_inj hQ_path hQ_disj
  have hloc_le := localConnectivity_le_min_ncard_neighborSet (G := sSubgraph G S C) hne'
  have hloc_ge := (le_localConnectivity_iff hne').mpr hpaths_H
  have hmin_le : min ((sSubgraph G S C).neighborSet s₁').ncard
      ((sSubgraph G S C).neighborSet s₂').ncard ≤
      ((sSubgraph G S C).neighborSet s₁').ncard := min_le_left _ _
  omega

/-- Six-vertex graph (`2`-connected chorded `6`-cycle) showing that degree order on a `κ`-clique
cut `{0, 1}` separating `{2, 3}` from `{4, 5}` need not be preserved in every `S`-subgraph when
`IsIdeallyConnected G` is omitted. -/
def cutDegreeOrderCounterexampleGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 4 ∨ v = 5)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3)) ∨
    (u = 3 ∧ (v = 0 ∨ v = 2)) ∨
    (u = 4 ∧ (v = 0 ∨ v = 1 ∨ v = 5)) ∨
    (u = 5 ∧ (v = 1 ∨ v = 4))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelCutDegreeOrderCounterexampleGraph :
    DecidableRel cutDegreeOrderCounterexampleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
     (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 4 ∨ v = 5)) ∨
     (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3)) ∨
     (u = 3 ∧ (v = 0 ∨ v = 2)) ∨
     (u = 4 ∧ (v = 0 ∨ v = 1 ∨ v = 5)) ∨
     (u = 5 ∧ (v = 1 ∨ v = 4))))

/-- Explicit adjacency characterization of `cutDegreeOrderCounterexampleGraph`. -/
theorem cutDegreeOrderCounterexampleGraph_adj {u v : Fin 6} :
    cutDegreeOrderCounterexampleGraph.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4)) ∨
      (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 4 ∨ v = 5)) ∨
      (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3)) ∨
      (u = 3 ∧ (v = 0 ∨ v = 2)) ∨
      (u = 4 ∧ (v = 0 ∨ v = 1 ∨ v = 5)) ∨
      (u = 5 ∧ (v = 1 ∨ v = 4)) :=
  Iff.rfl

/-- Refutation of `S`-subgraph cut-vertex degree preservation without `IsIdeallyConnected G`:
`S = {0, 1}` is a `κ`-clique cut of `cutDegreeOrderCounterexampleGraph` (`κ = 2`) with
`deg(0) = 4 ≤ 4 = deg(1)`, yet on the `{2, 3}` `S`-subgraph `H₁`,
`deg_{H₁}(0) = 3 > 2 = deg_{H₁}(1)`. -/
theorem cutDegreeOrderCounterexampleGraph_refutes_unguarded :
    let G := cutDegreeOrderCounterexampleGraph
    let S : Set (Fin 6) := {0, 1}
    IsKappaCliqueCut G S ∧
      (G.neighborSet 0).ncard ≤ (G.neighborSet 1).ncard ∧
      ∃ (C : (G.induce Sᶜ).ConnectedComponent) (hs₀ : (0 : Fin 6) ∈ S) (hs₁ : (1 : Fin 6) ∈ S),
        ((sSubgraph G S C).neighborSet ⟨1, Or.inr hs₁⟩).ncard <
          ((sSubgraph G S C).neighborSet ⟨0, Or.inr hs₀⟩).ncard := by
  dsimp only
  set G := cutDegreeOrderCounterexampleGraph
  set S : Set (Fin 6) := {0, 1}
  have h2conn : G.IsVertexConnected 2 := by
    rw [isVertexConnected_iff]
    refine ⟨by simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat]; decide,
      fun T hT ↦ ?_⟩
    have hT_lt : T.ncard < 2 := by
      rw [← (Set.toFinite T).cast_ncard_eq] at hT; exact_mod_cast hT
    have hT_le : T.ncard ≤ 1 := by omega
    let cyc : Fin 6 → Fin 6 := ![0, 3, 2, 1, 5, 4]
    have hcyc_surj : Function.Surjective cyc := by decide
    have hstep_ne : ∀ (i : Fin 6) (j : Fin 5),
        cyc (i + 1 + ⟨j.1, by omega⟩) ≠ cyc i := by
      clear * - cyc; decide +revert
    have hstep_adj : ∀ (i : Fin 6) (j : Fin 4),
        G.Adj (cyc (i + 1 + ⟨j.1, by omega⟩))
          (cyc (i + 1 + ⟨j.1 + 1, by omega⟩)) := by
      clear * - G cyc; decide +revert
    have hadj₀ : ∀ i : Fin 6, G.Adj (cyc (i + 1 + ⟨0, by omega⟩)) (cyc i) := by
      clear * - G cyc; decide +revert
    have hcover : ∀ (i x : Fin 6), x ≠ cyc i →
        ∃ j : Fin 5, cyc (i + 1 + ⟨j.1, by omega⟩) = x := by
      clear * - cyc; decide +revert
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 6, T ⊆ {cyc i₀} := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT_le with h0 | h1
      · rw [Set.ncard_eq_zero (Set.toFinite T)] at h0
        exact ⟨0, h0 ▸ Set.empty_subset _⟩
      · obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp h1
        obtain ⟨i₀, rfl⟩ := hcyc_surj v
        exact ⟨i₀, Set.Subset.rfl⟩
    let step (j : Fin 5) : Fin 6 := cyc (i₀ + 1 + ⟨j.1, by omega⟩)
    have hstep_T : ∀ j : Fin 5, step j ∉ T := fun j h ↦ hstep_ne i₀ j (hi₀ h)
    let base : ↑Tᶜ := ⟨step 0, hstep_T 0⟩
    have hreach_step : ∀ j : Fin 5, (G.induce Tᶜ).Reachable base ⟨step j, hstep_T j⟩ := by
      intro ⟨m, hm⟩
      induction m with
      | zero => exact Reachable.rfl
      | succ k ih =>
        exact (ih (by omega)).trans
          ⟨Walk.cons (induce_adj.mpr (hstep_adj i₀ ⟨k, by omega⟩)) .nil⟩
    have hreach_all : ∀ x : ↑Tᶜ, (G.induce Tᶜ).Reachable base x := by
      intro x
      by_cases hx : x.1 = cyc i₀
      · have hxeq : x = ⟨cyc i₀, hx ▸ x.2⟩ := Subtype.ext hx
        rw [hxeq]
        exact ⟨Walk.cons (G := G.induce Tᶜ) (u := base) (v := ⟨cyc i₀, hx ▸ x.2⟩)
          (induce_adj.mpr (hadj₀ i₀)) .nil⟩
      · obtain ⟨j, hj⟩ := hcover i₀ x.1 hx
        have hxeq : x = ⟨step j, hstep_T j⟩ := Subtype.ext hj.symm
        exact hxeq ▸ hreach_step j
    exact fun x y ↦ (hreach_all x).symm.trans (hreach_all y)
  have h1conn : G.IsVertexConnected 1 := h2conn.anti (by decide)
  have hconn : G.Connected := (isVertexConnected_one.mp h1conn).1
  have hreach_lt4 : ∀ {a b : ↑Sᶜ}, (G.induce Sᶜ).Reachable a b → a.1.val < 4 → b.1.val < 4 := by
    rintro a b ⟨p⟩ ha
    induction p with
    | nil => exact ha
    | @cons u c _ hadj q ih =>
      apply ih
      rcases u with ⟨u, huS⟩; rcases c with ⟨c, hcS⟩
      have hadj' : G.Adj u c := induce_adj.mp hadj
      simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at huS hcS
      clear * - huS hcS hadj' ha
      revert u c huS hcS hadj' ha; decide
  have hnreach_24 : ¬ (G.induce Sᶜ).Reachable ⟨2, by simp [S]⟩ ⟨4, by simp [S]⟩ :=
    fun hr ↦ absurd (hreach_lt4 hr (by decide)) (by decide)
  have hnpre : ¬ (G.induce Sᶜ).Preconnected := fun hpre ↦ hnreach_24 (hpre _ _)
  have hcliq : G.IsClique S := by
    rintro x (rfl | rfl) y (rfl | rfl) hne <;> first | exact (hne rfl).elim | decide
  have hne_top : G ≠ ⊤ := fun htop ↦
    absurd (htop ▸ (by decide : (⊤ : SimpleGraph (Fin 6)).Adj 3 5)) (by decide)
  have hS_ncard : S.ncard = 2 := by simp [S]
  have hvc : G.vertexConnectivity = 2 := by
    apply le_antisymm
    · by_contra! hgt
      have h3 : G.IsVertexConnected 3 :=
        (isVertexConnected_iff_le_vertexConnectivity 3).mpr (Order.add_one_le_of_lt hgt)
      have hlt : S.encard < 3 := by
        rw [← (Set.toFinite S).cast_ncard_eq, hS_ncard]; decide
      exact hnreach_24 ((isVertexConnected_iff.mp h3).2 hlt _ _)
    · exact (isVertexConnected_iff_le_vertexConnectivity 2).mp h2conn
  have hkappa : IsKappaCliqueCut G S :=
    isKappaCliqueCut_iff.mpr ⟨isCliqueCut_iff.mpr ⟨hconn, hnpre, hcliq⟩, hne_top,
      by rw [hS_ncard, hvc]; rfl⟩
  have hdeg01 : (G.neighborSet 0).ncard ≤ (G.neighborSet 1).ncard := by
    rw [ncard_neighborSet_eq_degree, ncard_neighborSet_eq_degree]; decide
  let C₁ := (G.induce Sᶜ).connectedComponentMk ⟨2, by simp [S]⟩
  have hs₀ : (0 : Fin 6) ∈ S := by simp [S]
  have hs₁ : (1 : Fin 6) ∈ S := by simp [S]
  refine ⟨hkappa, hdeg01, C₁, hs₀, hs₁, ?_⟩
  have hsupp : sSubgraphSet S C₁ = ({0, 1, 2, 3} : Set (Fin 6)) := by
    ext x
    rw [mem_sSubgraphSet_iff]
    fin_cases x
    · exact iff_of_true (Or.inr (by simp [S])) (by decide)
    · exact iff_of_true (Or.inr (by simp [S])) (by decide)
    · exact iff_of_true (Or.inl ⟨by simp [S], (ConnectedComponent.mem_supp_iff C₁ _).mpr rfl⟩)
        (by decide)
    · refine iff_of_true (Or.inl ⟨by simp [S], (ConnectedComponent.mem_supp_iff C₁ _).mpr ?_⟩)
        (by decide)
      exact ConnectedComponent.sound ⟨Walk.cons (G := G.induce Sᶜ)
        (u := ⟨3, by simp [S]⟩) (v := ⟨2, by simp [S]⟩)
        (induce_adj.mpr (by decide)) .nil⟩
    · refine iff_of_false ?_ (by decide)
      rintro (⟨_, hcomp⟩ | hx)
      · exact hnreach_24 (ConnectedComponent.exact
          ((ConnectedComponent.mem_supp_iff C₁ _).mp hcomp).symm)
      · simp [S] at hx
    · refine iff_of_false ?_ (by decide)
      rintro (⟨_, hcomp⟩ | hx)
      · exact hnreach_24 ((ConnectedComponent.exact
          ((ConnectedComponent.mem_supp_iff C₁ _).mp hcomp).symm).trans
          ⟨Walk.cons (G := G.induce Sᶜ) (u := ⟨5, by simp [S]⟩) (v := ⟨4, by simp [S]⟩)
            (induce_adj.mpr (by decide)) .nil⟩)
      · simp [S] at hx
  have hdeg_c1 : ∀ (s : Fin 6) (hs : s ∈ S),
      ((sSubgraph G S C₁).neighborSet ⟨s, Or.inr hs⟩).ncard =
        ({x : Fin 6 | x ∈ ({0, 1, 2, 3} : Set (Fin 6)) ∧ G.Adj s x}).ncard := by
    intro s hs
    have himg : Subtype.val '' ((sSubgraph G S C₁).neighborSet ⟨s, Or.inr hs⟩) =
        {x : Fin 6 | x ∈ ({0, 1, 2, 3} : Set (Fin 6)) ∧ G.Adj s x} := by
      ext x
      simp only [Set.mem_image, Subtype.exists, mem_neighborSet, induce_adj, Set.mem_ofPred_eq]
      rw [hsupp]
      exact ⟨fun ⟨y, hy, hadj, hyx⟩ ↦ hyx ▸ ⟨hy, hadj⟩, fun ⟨hx, hadj⟩ ↦ ⟨x, hx, hadj, rfl⟩⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
  rw [hdeg_c1 1 hs₁, hdeg_c1 0 hs₀]
  have h1_set : {x : Fin 6 | x ∈ ({0, 1, 2, 3} : Set (Fin 6)) ∧ G.Adj 1 x} = {0, 2} := by
    ext x; fin_cases x <;> decide
  have h0_set : {x : Fin 6 | x ∈ ({0, 1, 2, 3} : Set (Fin 6)) ∧ G.Adj 0 x} = {1, 2, 3} := by
    ext x; fin_cases x <;> decide
  rw [h1_set, h0_set]
  simp

/-! ### 5. Lemma 3.5: Hereditary ideal connectedness & $t$-connectivity of $S$-subgraphs -/

/-- Every `S`-subgraph of a finite ideally connected graph `G` with `κ`-clique cut `S` is ideally
connected. -/
theorem isIdeallyConnected_sSubgraph {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : IsKappaCliqueCut G S) (hIC : IsIdeallyConnected G)
    (C : (G.induce Sᶜ).ConnectedComponent) :
    IsIdeallyConnected (sSubgraph G S C) := by
  rw [isIdeallyConnected_iff]
  intro u v hne
  have hne_val : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr hne
  by_cases huS : u.1 ∈ S <;> by_cases hvS : v.1 ∈ S
  · rcases le_total (G.neighborSet u.1).ncard (G.neighborSet v.1).ncard with hle | hle
    · have hlem := sSubgraph_min_degree_and_localConnectivity_of_mem hS hIC huS hvS hne_val hle C
      have hu_eq : u = ⟨u.1, Or.inr huS⟩ := Subtype.ext rfl
      have hv_eq : v = ⟨v.1, Or.inr hvS⟩ := Subtype.ext rfl
      rw [hu_eq, hv_eq, hlem.2, hlem.1]
    · have hlem :=
        sSubgraph_min_degree_and_localConnectivity_of_mem hS hIC hvS huS hne_val.symm hle C
      have hu_eq : u = ⟨u.1, Or.inr huS⟩ := Subtype.ext rfl
      have hv_eq : v = ⟨v.1, Or.inr hvS⟩ := Subtype.ext rfl
      rw [localConnectivity_comm, min_comm, hu_eq, hv_eq, hlem.2, hlem.1]
  · have hlem := sSubgraph_degree_and_localConnectivity_of_notMem_of_mem hS hIC C hvS huS
    have hu_eq : u = ⟨u.1, Or.inr huS⟩ := Subtype.ext rfl
    rw [localConnectivity_comm, min_comm, hu_eq, hlem.2.2.2.1,
      min_eq_left (hlem.1.trans_le hlem.2.1)]
  · have hlem := sSubgraph_degree_and_localConnectivity_of_notMem_of_mem hS hIC C huS hvS
    have hv_eq : v = ⟨v.1, Or.inr hvS⟩ := Subtype.ext rfl
    rw [hv_eq, hlem.2.2.2.1, min_eq_left (hlem.1.trans_le hlem.2.1)]
  · apply le_antisymm (localConnectivity_le_min_ncard_neighborSet hne)
    rw [ncard_neighborSet_sSubgraph_of_notMem C huS, ncard_neighborSet_sSubgraph_of_notMem C hvS]
    set c := min (G.neighborSet u.1).ncard (G.neighborSet v.1).ncard
    have hpaths_G : HasInternallyDisjointPaths G u.1 v.1 c := by
      refine (le_localConnectivity_iff hne_val).mp ?_
      rw [isIdeallyConnected_iff.mp hIC hne_val]
    obtain ⟨P, ⟨hinj, hpath, hdisj⟩, hmin⟩ := exists_min_length_paths hpaths_G
    have hstay := stay_in_sSubgraphSet_of_min_length hS.isClique (u.2.resolve_right huS)
      (Or.inl (v.2.resolve_right hvS)) hinj hpath hdisj hmin
    exact (le_localConnectivity_iff hne).mpr
      (hasInternallyDisjointPaths_induce_of_subset hinj hpath hdisj hstay)

/-- Every `S`-subgraph of a finite ideally connected graph `G` with `κ`-clique cut `S` is
`S.ncard`-vertex-connected (hence `S.ncard ≤ (sSubgraph G S C).vertexConnectivity`). -/
theorem isVertexConnected_sSubgraph {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : IsKappaCliqueCut G S) (hIC : IsIdeallyConnected G)
    (C : (G.induce Sᶜ).ConnectedComponent) :
    (sSubgraph G S C).IsVertexConnected S.ncard ∧
      (S.ncard : ℕ∞) ≤ (sSubgraph G S C).vertexConnectivity := by
  have hIC_H := isIdeallyConnected_sSubgraph hS hIC C
  obtain ⟨z, hzC⟩ := C.nonempty_supp
  have hk_lt : S.ncard < Nat.card (sSubgraphSet S C) := by
    rw [Nat.card_coe_set_eq]
    have hsub : insert z.1 S ⊆ sSubgraphSet S C := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxS
      · exact Or.inl ⟨z, hzC, rfl⟩
      · exact Or.inr hxS
    have hcard : (insert z.1 S).ncard = S.ncard + 1 :=
      Set.ncard_insert_of_notMem z.2 (Set.toFinite _)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  have hdeg_ge : ∀ x : sSubgraphSet S C, S.ncard ≤ ((sSubgraph G S C).neighborSet x).ncard := by
    intro x
    by_cases hxS : x.1 ∈ S
    · have hx_eq : x = ⟨x.1, Or.inr hxS⟩ := Subtype.ext rfl
      rw [hx_eq]; exact hS.ncard_neighborSet_sSubgraph_ge_of_mem C hxS
    · rw [ncard_neighborSet_sSubgraph_of_notMem C hxS]
      exact hS.ncard_le_ncard_neighborSet x.1
  have hconn : (sSubgraph G S C).IsVertexConnected S.ncard := by
    refine (isVertexConnected_iff_forall_exists_paths hk_lt).mpr fun x y hxy ↦ ?_
    have hmin : S.ncard ≤
        min ((sSubgraph G S C).neighborSet x).ncard ((sSubgraph G S C).neighborSet y).ncard :=
      le_min (hdeg_ge x) (hdeg_ge y)
    rw [← isIdeallyConnected_iff.mp hIC_H hxy] at hmin
    exact hasInternallyDisjointPaths_iff.mp ((le_localConnectivity_iff hxy).mp hmin)
  have _ : Nonempty (sSubgraphSet S C) := ⟨⟨z.1, Or.inl ⟨z, hzC, rfl⟩⟩⟩
  exact ⟨hconn, (isVertexConnected_iff_le_vertexConnectivity S.ncard).mp hconn⟩

/-! ### 6. Theorem 3.6: Structure theorem & non-vacuity witness -/

private theorem hasInternallyDisjointPaths_glued_clique_pair {V : Type*} [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsKappaCliqueCut G S)
    (h1 : ∀ C : (G.induce Sᶜ).ConnectedComponent,
      IsIdeallyConnected (sSubgraph G S C) ∧ (sSubgraph G S C).IsVertexConnected S.ncard)
    {s₁ s₂ : V} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hne : s₁ ≠ s₂)
    (h3 : ∀ C : (G.induce Sᶜ).ConnectedComponent,
      ((sSubgraph G S C).neighborSet ⟨s₁, Or.inr hs₁⟩).ncard ≤
        ((sSubgraph G S C).neighborSet ⟨s₂, Or.inr hs₂⟩).ncard) :
    HasInternallyDisjointPaths G s₁ s₂ (G.neighborSet s₁).ncard := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (G.induce Sᶜ).ConnectedComponent
  let s₁C (C : (G.induce Sᶜ).ConnectedComponent) : sSubgraphSet S C := ⟨s₁, Or.inr hs₁⟩
  let s₂C (C : (G.induce Sᶜ).ConnectedComponent) : sSubgraphSet S C := ⟨s₂, Or.inr hs₂⟩
  have hneC : ∀ C, s₁C C ≠ s₂C C := fun _ h ↦ hne (congrArg Subtype.val h)
  let d (C : (G.induce Sᶜ).ConnectedComponent) : ℕ :=
    ((sSubgraph G S C).neighborSet (s₁C C)).ncard
  have hex_P : ∀ C : (G.induce Sᶜ).ConnectedComponent,
      ∃ P : Fin (d C) → (sSubgraph G S C).Walk (s₁C C) (s₂C C),
        Function.Injective P ∧ (∀ i, (P i).IsPath) ∧
          Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) :=
    fun C ↦ hasInternallyDisjointPaths_iff.mp
      ((isIdeallyConnected_iff_forall_le.mp (h1 C).1) (hneC C) (h3 C))
  choose P hP_inj hP_path hP_disj using hex_P
  let S_sub (C : (G.induce Sᶜ).ConnectedComponent) : Set (sSubgraphSet S C) := {x | x.1 ∈ S}
  have hcliq_sub : ∀ C, (sSubgraph G S C).IsClique (S_sub C) :=
    fun _ _ hx _ hy hxy ↦ induce_adj.mpr (hS.isClique hx hy (Subtype.coe_ne_coe.mpr hxy))
  let J (C : (G.induce Sᶜ).ConnectedComponent) := {i : Fin (d C) // ((P C i).getVert 1).1 ∉ S}
  have hint_C : ∀ (C : (G.induce Sᶜ).ConnectedComponent) (x : J C),
      2 ≤ (P C x.1).length ∧
        ∀ w ∈ (P C x.1).support, w ≠ s₁C C → w ≠ s₂C C → w.1 ∈ Subtype.val '' C.supp := by
    intro C ⟨i, hi⟩
    have hno := internal_avoid_clique_of_saturates (hcliq_sub C) hs₁ hs₂ (hneC C)
      (hP_inj C) (hP_path C) (hP_disj C) hi
    refine ⟨hno.1, fun w hw hw₁ hw₂ ↦ w.2.resolve_right fun hwS ↦ ?_⟩
    rcases hno.2 w hw hwS with h | h
    · exact hw₁ h
    · exact hw₂ h
  have hadj_12 : G.Adj s₁ s₂ := hS.isClique hs₁ hs₂ hne
  let ι := (Σ C : (G.induce Sᶜ).ConnectedComponent, J C) ⊕ ↑(S \ {s₁, s₂}) ⊕ Unit
  let Q : ι → G.Walk s₁ s₂
    | .inl ⟨C, x⟩ => (P C x.1).map (Embedding.induce (sSubgraphSet S C)).toHom
    | .inr (.inl s') =>
      Walk.cons (hS.isClique hs₁ s'.2.1 (fun h ↦ s'.2.2 (Or.inl h.symm)))
        (Walk.cons (hS.isClique s'.2.1 hs₂ (fun h ↦ s'.2.2 (Or.inr h))) .nil)
    | .inr (.inr ()) => hadj_12.toWalk
  have hQ_path : ∀ a : ι, (Q a).IsPath := by
    rintro (⟨C, x⟩ | s' | ⟨⟩)
    · change ((P C x.1).map (Embedding.induce (sSubgraphSet S C)).toHom).IsPath
      rw [Walk.isPath_def, Walk.support_map]
      exact (hP_path C x.1).support_nodup.map Subtype.val_injective
    · rw [Walk.isPath_def]
      have h1 : s₁ ≠ s'.1 := fun h ↦ s'.2.2 (Or.inl h.symm)
      have h2 : s'.1 ≠ s₂ := fun h ↦ s'.2.2 (Or.inr h)
      simp [Q, Walk.support_cons, h1, h2, hne]
    · exact Walk.IsPath.cons (by simp) (by simp [hne])
  have hQ_int : ∀ a : ι, ∀ w ∈ (Q a).support, w ≠ s₁ → w ≠ s₂ →
      match a with
      | .inl ⟨C, x⟩ =>
        (∃ w' : sSubgraphSet S C, w'.1 = w ∧ w' ∈ (P C x.1).support) ∧
          w ∈ Subtype.val '' C.supp
      | .inr (.inl s') => w = s'.1
      | .inr (.inr ()) => False := by
    rintro (⟨C, x⟩ | s' | ⟨⟩) w hw hw₁ hw₂
    · change w ∈ ((P C x.1).map (Embedding.induce (sSubgraphSet S C)).toHom).support at hw
      rw [Walk.support_map, List.mem_map] at hw
      rcases hw with ⟨w', hw'_mem, rfl⟩
      exact ⟨⟨w', rfl, hw'_mem⟩, (hint_C C x).2 w' hw'_mem
        (fun h ↦ hw₁ (congrArg Subtype.val h)) (fun h ↦ hw₂ (congrArg Subtype.val h))⟩
    · simp only [Q, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact (hw₁ rfl).elim
      · rfl
      · exact (hw₂ rfl).elim
    · simp only [Q, Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hw₁ rfl
      · exact hw₂ rfl
  have hQ_disj : Pairwise fun a b ↦ (Q a).InternallyDisjoint (Q b) := by
    intro a b hab
    rw [Walk.internallyDisjoint_def]
    intro w hw_a hw_b
    by_contra! hne_end
    have ha := hQ_int a w hw_a hne_end.1 hne_end.2
    have hb := hQ_int b w hw_b hne_end.1 hne_end.2
    rcases a with ⟨C₁, x₁⟩ | s_a | ⟨⟩ <;> rcases b with ⟨C₂, x₂⟩ | s_b | ⟨⟩
    · by_cases hC : C₁ = C₂
      · subst hC
        have hx_ne : x₁.1 ≠ x₂.1 :=
          fun h ↦ hab (congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Subtype.ext h))))
        rcases ha.1 with ⟨w₁, hw₁_eq, hw₁_mem⟩
        rcases hb.1 with ⟨w₂, hw₂_eq, hw₂_mem⟩
        obtain rfl : w₁ = w₂ := Subtype.ext (hw₁_eq.trans hw₂_eq.symm)
        rcases Walk.internallyDisjoint_def.mp (hP_disj C₁ hx_ne) w₁ hw₁_mem hw₂_mem with h | h
        · exact hne_end.1 (hw₁_eq ▸ congrArg Subtype.val h)
        · exact hne_end.2 (hw₁_eq ▸ congrArg Subtype.val h)
      · rcases ha.2 with ⟨z₁, hz₁, heq₁⟩
        rcases hb.2 with ⟨z₂, hz₂, heq₂⟩
        obtain rfl : z₁ = z₂ := Subtype.ext (heq₁.trans heq₂.symm)
        rw [ConnectedComponent.mem_supp_iff] at hz₁ hz₂
        exact hC (hz₁.symm.trans hz₂)
    · rcases ha.2 with ⟨z, _, hz⟩; exact z.2 (hz.trans hb ▸ s_b.2.1)
    · exact hb
    · rcases hb.2 with ⟨z, _, hz⟩; exact z.2 (hz.trans ha ▸ s_a.2.1)
    · exact hab (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (ha.symm.trans hb)))
    · exact hb
    · exact ha
    · exact ha
    · exact hab rfl
  have hQ_inj : Function.Injective Q :=
    injective_of_internallyDisjoint hne hQ_path hQ_disj fun a b ha hb ↦ by
      have hnot1 : ∀ z : ι, (Q z).length = 1 → z = .inr (.inr ()) := by
        rintro (⟨C, x⟩ | s' | ⟨⟩) hz
        · have h2 : 2 ≤ ((P C x.1).map (Embedding.induce (sSubgraphSet S C)).toHom).length := by
            rw [Walk.length_map]; exact (hint_C C x).1
          change ((P C x.1).map (Embedding.induce (sSubgraphSet S C)).toHom).length = 1 at hz
          omega
        · change 2 = 1 at hz; omega
        · rfl
      exact (hnot1 a ha).trans (hnot1 b hb).symm
  have hcard_J : ∀ C : (G.induce Sᶜ).ConnectedComponent,
      Fintype.card (J C) = d C - (S.ncard - 1) := by
    intro C
    let eC : Fin (d C) ≃ (sSubgraph G S C).neighborSet (s₁C C) :=
      Equiv.ofBijective _ (bijective_getVert_one_of_eq_ncard_neighborSet (hneC C)
        (hP_inj C) (hP_path C) (hP_disj C))
    have hcard_eq : Fintype.card (J C) =
        ({x : sSubgraphSet S C | (sSubgraph G S C).Adj (s₁C C) x ∧ x.1 ∉ S}).ncard := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      exact Fintype.card_congr
        { toFun := fun i ↦ ⟨(eC i.1).1, (eC i.1).2, i.2⟩
          invFun := fun y ↦ ⟨eC.symm ⟨y.1, y.2.1⟩, by
            have h : ((P C (eC.symm ⟨y.1, y.2.1⟩)).getVert 1).1 = y.1.1 :=
              congrArg (fun z : (sSubgraph G S C).neighborSet (s₁C C) ↦ z.1.1)
                (eC.apply_symm_apply ⟨y.1, y.2.1⟩)
            rw [h]; exact y.2.2⟩
          left_inv := fun i ↦ Subtype.ext (eC.symm_apply_apply i.1)
          right_inv := fun y ↦ Subtype.ext
            (congrArg (fun z : (sSubgraph G S C).neighborSet (s₁C C) ↦ z.1)
              (eC.apply_symm_apply _)) }
    rcases ncard_neighborSet_sSubgraph_split hS.isClique C hs₁ with ⟨hd_split, hout_split⟩
    rw [hcard_eq, hout_split]
    dsimp only [d, s₁C]
    omega
  rcases card_sdiff_pair_of_mem hs₁ hs₂ hne with ⟨hcard_S2, hS_ge2⟩
  have hsum_G := hS.ncard_neighborSet_eq_sum_sSubgraph hs₁
  have hcard_ι : (G.neighborSet s₁).ncard ≤ Fintype.card ι := by
    simp only [ι, Fintype.card_sum, Fintype.card_sigma, Fintype.card_unique, hcard_J, hcard_S2]
    rw [hsum_G]
    dsimp only [d, s₁C]
    omega
  exact hasInternallyDisjointPaths_of_fintype hcard_ι Q hQ_inj hQ_path hQ_disj

/-- Structure theorem for ideally connected graphs with a `κ`-clique cut: a finite graph `G` with
a `κ`-clique cut `S` is ideally connected if and only if (1) every `S`-subgraph is ideally
connected and `S.ncard`-connected, (2) at most one component of `G - S` has a vertex of degree
`> S.ncard` in `G` and in any such component `deg_H(u) ≤ deg_H(s) < deg_G(s)` for all
`u ∉ S, s ∈ S`, and (3) degree order on `S` in `G` is preserved in every `S`-subgraph. -/
theorem isIdeallyConnected_iff_sSubgraph_conditions {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : IsKappaCliqueCut G S) :
    IsIdeallyConnected G ↔
      (∀ C : (G.induce Sᶜ).ConnectedComponent,
        IsIdeallyConnected (sSubgraph G S C) ∧ (sSubgraph G S C).IsVertexConnected S.ncard) ∧
      ({C : (G.induce Sᶜ).ConnectedComponent |
          ∃ v : ↑Sᶜ, v ∈ C.supp ∧ S.ncard < (G.neighborSet v.1).ncard}.Subsingleton ∧
        ∀ (C : (G.induce Sᶜ).ConnectedComponent),
          (∃ v : ↑Sᶜ, v ∈ C.supp ∧ S.ncard < (G.neighborSet v.1).ncard) →
          ∀ (u : sSubgraphSet S C), u.1 ∉ S → ∀ (s : V) (hs : s ∈ S),
            ((sSubgraph G S C).neighborSet u).ncard ≤
                ((sSubgraph G S C).neighborSet ⟨s, Or.inr hs⟩).ncard ∧
              ((sSubgraph G S C).neighborSet ⟨s, Or.inr hs⟩).ncard < (G.neighborSet s).ncard) ∧
      (∀ ⦃s₁ s₂ : V⦄ (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S), s₁ ≠ s₂ →
        (G.neighborSet s₁).ncard ≤ (G.neighborSet s₂).ncard →
        ∀ C : (G.induce Sᶜ).ConnectedComponent,
          ((sSubgraph G S C).neighborSet ⟨s₁, Or.inr hs₁⟩).ncard ≤
            ((sSubgraph G S C).neighborSet ⟨s₂, Or.inr hs₂⟩).ncard) := by
  refine ⟨fun hIC ↦ ⟨fun C ↦ ⟨isIdeallyConnected_sSubgraph hS hIC C,
      (isVertexConnected_sSubgraph hS hIC C).1⟩,
    ⟨subsingleton_components_degree_gt hIC, fun C _ u hu s hs ↦ ?_⟩,
    fun s₁ s₂ hs₁ hs₂ hne hle C ↦ ?_⟩, ?_⟩
  · have hlem := sSubgraph_degree_and_localConnectivity_of_notMem_of_mem hS hIC C hu hs
    exact ⟨hlem.1.trans_le hlem.2.1, hlem.2.2.1⟩
  · exact min_eq_left_iff.mp
      (sSubgraph_min_degree_and_localConnectivity_of_mem hS hIC hs₁ hs₂ hne hle C).1
  · rintro ⟨h1, ⟨h2_sub, h2_deg⟩, h3⟩
    have hcross : ∀ {x y : V}, x ∉ S → y ∈ S →
        min (G.neighborSet x).ncard (G.neighborSet y).ncard ≤ localConnectivity G x y := by
      intro x y hxS hyS
      have hxy : x ≠ y := fun h ↦ hxS (h ▸ hyS)
      let Cx := (G.induce Sᶜ).connectedComponentMk ⟨x, hxS⟩
      by_cases hex : ∃ z : ↑Sᶜ, z ∈ Cx.supp ∧ S.ncard < (G.neighborSet z.1).ncard
      · let x' : sSubgraphSet S Cx := ⟨x, Or.inl ⟨⟨x, hxS⟩, rfl, rfl⟩⟩
        let y' : sSubgraphSet S Cx := ⟨y, Or.inr hyS⟩
        have hne' : x' ≠ y' := fun h ↦ hxy (congrArg Subtype.val h)
        have hdeg := h2_deg Cx hex x' hxS y hyS
        have hdx := ncard_neighborSet_sSubgraph_of_notMem Cx (u := x') hxS
        have hxy_le : (G.neighborSet x).ncard ≤ (G.neighborSet y).ncard := by
          change ((sSubgraph G S Cx).neighborSet x').ncard = (G.neighborSet x).ncard at hdx
          omega
        rw [min_eq_left hxy_le, ← hdx, ← min_eq_left hdeg.1,
          ← isIdeallyConnected_iff.mp (h1 Cx).1 hne']
        exact localConnectivity_induce_le hne'
      · push Not at hex
        have hdx : (G.neighborSet x).ncard = S.ncard :=
          le_antisymm (hex ⟨x, hxS⟩ rfl) (hS.ncard_le_ncard_neighborSet x)
        have hloc_S : S.ncard ≤ localConnectivity G x y := by
          exact_mod_cast hS.ncard_eq_vertexConnectivity.trans_le
            (vertexConnectivity_le_localConnectivity hxy)
        exact ((min_le_left _ _).trans hdx.le).trans hloc_S
    rw [isIdeallyConnected_iff]
    intro u v hne
    apply le_antisymm (localConnectivity_le_min_ncard_neighborSet hne)
    by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
    · rcases le_total (G.neighborSet u).ncard (G.neighborSet v).ncard with hle | hle
      · rw [min_eq_left hle]
        exact (le_localConnectivity_iff hne).mpr
          (hasInternallyDisjointPaths_glued_clique_pair hS h1 huS hvS hne (h3 huS hvS hne hle))
      · rw [min_eq_right hle, localConnectivity_comm]
        exact (le_localConnectivity_iff hne.symm).mpr
          (hasInternallyDisjointPaths_glued_clique_pair hS h1 hvS huS hne.symm
            (h3 hvS huS hne.symm hle))
    · rw [min_comm, localConnectivity_comm]; exact hcross hvS huS
    · exact hcross huS hvS
    · have hloc_S : S.ncard ≤ localConnectivity G u v := by
        exact_mod_cast hS.ncard_eq_vertexConnectivity.trans_le
          (vertexConnectivity_le_localConnectivity hne)
      let Cu := (G.induce Sᶜ).connectedComponentMk ⟨u, huS⟩
      let Cv := (G.induce Sᶜ).connectedComponentMk ⟨v, hvS⟩
      by_cases hC : Cu = Cv
      · let u' : sSubgraphSet S Cu := ⟨u, Or.inl ⟨⟨u, huS⟩, rfl, rfl⟩⟩
        let v' : sSubgraphSet S Cu := ⟨v, Or.inl ⟨⟨v, hvS⟩, hC.symm, rfl⟩⟩
        have hne' : u' ≠ v' := fun h ↦ hne (congrArg Subtype.val h)
        have hdu := ncard_neighborSet_sSubgraph_of_notMem Cu (u := u') huS
        have hdv := ncard_neighborSet_sSubgraph_of_notMem Cu (u := v') hvS
        change _ = (G.neighborSet u).ncard at hdu
        change _ = (G.neighborSet v).ncard at hdv
        rw [← hdu, ← hdv, ← isIdeallyConnected_iff.mp (h1 Cu).1 hne']
        exact localConnectivity_induce_le hne'
      · by_cases hex_u : ∃ z : ↑Sᶜ, z ∈ Cu.supp ∧ S.ncard < (G.neighborSet z.1).ncard
        · have hex_v : ¬ ∃ z : ↑Sᶜ, z ∈ Cv.supp ∧ S.ncard < (G.neighborSet z.1).ncard :=
            fun hv ↦ hC (h2_sub hex_u hv)
          push Not at hex_v
          exact ((min_le_right _ _).trans (hex_v ⟨v, hvS⟩ rfl)).trans hloc_S
        · push Not at hex_u
          exact ((min_le_left _ _).trans (hex_u ⟨u, huS⟩ rfl)).trans hloc_S

/-- Five-vertex graph (`K₄` on `{0, 1, 2, 3}` glued to `K₃` on `{0, 1, 4}` along `S = {0, 1}`)
serving as a non-vacuity witness with a `κ`-clique cut of size `2` and a component of degree
`3 > 2 = |S|`. -/
def kappaCliqueCutWitnessGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ (u.val < 4 ∧ v.val < 4 ∨ u.val < 2 ∨ v.val < 2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by omega⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelKappaCliqueCutWitnessGraph :
    DecidableRel kappaCliqueCutWitnessGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (u.val < 4 ∧ v.val < 4 ∨ u.val < 2 ∨ v.val < 2)))

/-- Non-vacuity witness: `kappaCliqueCutWitnessGraph` has `κ`-clique cut `S = {0, 1}` of size `2`,
is ideally connected, and has a component `{2, 3}` of `G - S` containing vertices of degree
`3 > 2 = |S|`. -/
theorem kappaCliqueCutWitnessGraph_nonvacuous :
    let G := kappaCliqueCutWitnessGraph
    let S : Set (Fin 5) := {0, 1}
    IsKappaCliqueCut G S ∧ IsIdeallyConnected G ∧
      ∃ v : ↑Sᶜ, S.ncard < (G.neighborSet v.1).ncard := by
  dsimp only
  set G := kappaCliqueCutWitnessGraph
  set S : Set (Fin 5) := {0, 1}
  have h2conn : G.IsVertexConnected 2 := by
    rw [isVertexConnected_iff]
    refine ⟨by simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat]; decide,
      fun T hT ↦ ?_⟩
    have hT_lt : T.ncard < 2 := by
      rw [← (Set.toFinite T).cast_ncard_eq] at hT; exact_mod_cast hT
    have hT_le : T.ncard ≤ 1 := by omega
    obtain ⟨u₀, hu₀T, hu₀_lt⟩ : ∃ u₀ : Fin 5, u₀ ∉ T ∧ u₀.val < 2 := by
      by_contra! hall
      have hsub : ({0, 1} : Set (Fin 5)) ⊆ T := by
        rintro x (rfl | rfl)
        · by_contra h0; exact absurd (hall 0 h0) (by decide)
        · by_contra h1; exact absurd (hall 1 h1) (by decide)
      have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
      simp at h2; omega
    let base : ↑Tᶜ := ⟨u₀, hu₀T⟩
    have hreach : ∀ x : ↑Tᶜ, (G.induce Tᶜ).Reachable base x := fun x ↦ by
      by_cases hx : x = base
      · exact hx ▸ Reachable.rfl
      · exact ⟨Walk.cons (G := G.induce Tᶜ) (u := base) (v := x) (induce_adj.mpr
          ⟨Subtype.coe_ne_coe.mpr (Ne.symm hx), Or.inr (Or.inl hu₀_lt)⟩) .nil⟩
    exact fun x y ↦ (hreach x).symm.trans (hreach y)
  have h1conn : G.IsVertexConnected 1 := h2conn.anti (by decide)
  have hconn : G.Connected := (isVertexConnected_one.mp h1conn).1
  have hreach_lt4 : ∀ {a b : ↑Sᶜ}, (G.induce Sᶜ).Reachable a b → a.1.val < 4 → b.1.val < 4 := by
    rintro a b ⟨p⟩ ha
    induction p with
    | nil => exact ha
    | @cons u c _ hadj q ih =>
      apply ih
      rcases u with ⟨u, huS⟩; rcases c with ⟨c, hcS⟩
      have hadj' : G.Adj u c := induce_adj.mp hadj
      simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at huS hcS
      clear * - huS hcS hadj' ha
      revert u c huS hcS hadj' ha; decide
  have hnreach : ¬ (G.induce Sᶜ).Reachable ⟨2, by simp [S]⟩ ⟨4, by simp [S]⟩ :=
    fun hr ↦ absurd (hreach_lt4 hr (by decide)) (by decide)
  have hnpre : ¬ (G.induce Sᶜ).Preconnected := fun hpre ↦ hnreach (hpre _ _)
  have hcliq : G.IsClique S := by
    rintro x (rfl | rfl) y (rfl | rfl) hne <;> first | exact (hne rfl).elim | decide
  have hne_top : G ≠ ⊤ := fun htop ↦
    absurd (htop ▸ (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 2 4)) (by decide)
  have hS_ncard : S.ncard = 2 := by simp [S]
  have hvc : G.vertexConnectivity = 2 := by
    apply le_antisymm
    · by_contra! hgt
      have h3 : G.IsVertexConnected 3 :=
        (isVertexConnected_iff_le_vertexConnectivity 3).mpr (Order.add_one_le_of_lt hgt)
      have hlt : S.encard < 3 := by
        rw [← (Set.toFinite S).cast_ncard_eq, hS_ncard]; decide
      exact hnreach ((isVertexConnected_iff.mp h3).2 hlt _ _)
    · exact (isVertexConnected_iff_le_vertexConnectivity 2).mp h2conn
  have hkappa : IsKappaCliqueCut G S :=
    isKappaCliqueCut_iff.mpr ⟨isCliqueCut_iff.mpr ⟨hconn, hnpre, hcliq⟩, hne_top,
      by rw [hS_ncard, hvc]; rfl⟩
  have htop_C : ∀ C : (G.induce Sᶜ).ConnectedComponent, sSubgraph G S C = ⊤ := by
    intro C
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [induce_adj, top_adj, ne_eq]
    refine ⟨fun h ↦ Subtype.coe_ne_coe.mp h.1, fun hxy ↦ ⟨Subtype.coe_ne_coe.mpr hxy, ?_⟩⟩
    by_cases hx2 : x.val < 2
    · exact Or.inr (Or.inl hx2)
    · by_cases hy2 : y.val < 2
      · exact Or.inr (Or.inr hy2)
      · left
        have hxS : x ∉ S := by fin_cases x <;> simp_all [S]
        have hyS : y ∉ S := by fin_cases y <;> simp_all [S]
        rcases (hx.resolve_right hxS) with ⟨zx, hzx, hzx_eq⟩
        rcases (hy.resolve_right hyS) with ⟨zy, hzy, hzy_eq⟩
        rw [ConnectedComponent.mem_supp_iff] at hzx hzy
        have hr : (G.induce Sᶜ).Reachable zx zy := ConnectedComponent.exact (hzx.trans hzy.symm)
        have hzx_ne_zy : zx ≠ zy := fun h ↦ by
          have hval : x = y := hzx_eq ▸ hzy_eq ▸ congrArg Subtype.val h
          exact hxy (Subtype.ext hval)
        have hlt4 : zx.1.val < 4 := by
          by_contra! hge4
          rcases hr with ⟨p⟩
          cases p with
          | nil => exact hzx_ne_zy rfl
          | @cons _ w _ hadj _ =>
            have hadj' : G.Adj zx.1 w.1 := induce_adj.mp hadj
            have hzxS := zx.2; have hwS := w.2
            rcases zx with ⟨zx, _⟩; rcases w with ⟨w, _⟩
            simp only [S, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hzxS hwS
            clear * - hzxS hwS hadj' hge4
            revert zx w hzxS hwS hadj' hge4; decide
        exact ⟨hzx_eq ▸ hlt4, hzy_eq ▸ hreach_lt4 hr hlt4⟩
  have hdeg_sSub : ∀ (C : (G.induce Sᶜ).ConnectedComponent) (a b : sSubgraphSet S C),
      ((sSubgraph G S C).neighborSet a).ncard = ((sSubgraph G S C).neighborSet b).ncard := by
    intro C a b
    rw [htop_C C, neighborSet_top, neighborSet_top]
    have ha := Set.ncard_add_ncard_compl ({a} : Set ↑(sSubgraphSet S C))
    have hb := Set.ncard_add_ncard_compl ({b} : Set ↑(sSubgraphSet S C))
    rw [Set.ncard_singleton] at ha hb
    omega
  have hIC : IsIdeallyConnected G := by
    rw [isIdeallyConnected_iff_sSubgraph_conditions hkappa]
    refine ⟨fun C ↦ ?_, ⟨?_, fun C _ u _ s hs ↦ ?_⟩, fun _ _ _ _ _ _ C ↦ ?_⟩
    · obtain ⟨z, hzC⟩ := C.nonempty_supp
      have _ : Nonempty (sSubgraphSet S C) := ⟨⟨z.1, Or.inl ⟨z, hzC, rfl⟩⟩⟩
      have hcard3 : 3 ≤ Nat.card (sSubgraphSet S C) := by
        rw [Nat.card_coe_set_eq]
        have hsub : insert z.1 S ⊆ sSubgraphSet S C := by
          rintro x (rfl | hxS)
          · exact Or.inl ⟨z, hzC, rfl⟩
          · exact Or.inr hxS
        have hc : (insert z.1 S).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem z.2 (Set.toFinite _), hS_ncard]
        exact hc ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [htop_C C]
      refine ⟨isIdeallyConnected_top, (isVertexConnected_iff_le_vertexConnectivity _).mpr ?_⟩
      rw [vertexConnectivity_top, hS_ncard, ENat.card_eq_coe_natCard]
      exact_mod_cast (by omega : 2 ≤ Nat.card (sSubgraphSet S C) - 1)
    · rintro C₁ ⟨v₁, hv₁, hgt₁⟩ C₂ ⟨v₂, hv₂, hgt₂⟩
      rw [hS_ncard, ncard_neighborSet_eq_degree] at hgt₁ hgt₂
      have hv₁_lt : v₁.1.val < 4 := by
        rcases v₁ with ⟨v₁, hv₁S⟩
        clear * - hgt₁; revert v₁ hgt₁; decide
      have hv₂_lt : v₂.1.val < 4 := by
        rcases v₂ with ⟨v₂, hv₂S⟩
        clear * - hgt₂; revert v₂ hgt₂; decide
      have hr : (G.induce Sᶜ).Reachable v₁ v₂ := by
        by_cases heq : v₁ = v₂
        · exact heq ▸ Reachable.rfl
        · exact ⟨Walk.cons (induce_adj.mpr
            ⟨Subtype.coe_ne_coe.mpr heq, Or.inl ⟨hv₁_lt, hv₂_lt⟩⟩) .nil⟩
      rw [ConnectedComponent.mem_supp_iff] at hv₁ hv₂
      exact hv₁.symm.trans ((ConnectedComponent.sound hr).trans hv₂)
    · refine ⟨le_of_eq (hdeg_sSub C u ⟨s, Or.inr hs⟩),
        hkappa.ncard_neighborSet_sSubgraph_lt_of_mem C hs⟩
    · exact le_of_eq (hdeg_sSub C _ _)
  refine ⟨hkappa, hIC, ⟨2, by simp [S]⟩, ?_⟩
  rw [hS_ncard, ncard_neighborSet_eq_degree]
  decide

end Papers.arxiv_2509_14393
