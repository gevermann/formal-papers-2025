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

import PaperLib.Combinatorics.SimpleGraph.VertexCritical
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Set.Card

/-!
# Ideally Connected Cographs, Safe Cotrees, and Threshold Graphs

This module formalizes Section 2 (`cograph.tex`) and the cograph characterization announced in
Section 1 (`intro.tex`) of Richter Jordaan, *Ideally connected
cographs and chordal graphs* (`arXiv:2509.14393`), proved under standard Lean axioms:

1. **Degree formulas and $2K_2$-freeness on disjoint sums and complete joins**:
   `neighborSet_join_inl`, `neighborSet_join_inr`, `ncard_neighborSet_sum_inl`,
   `ncard_neighborSet_sum_inr`, `ncard_neighborSet_join_inl`, `ncard_neighborSet_join_inr`,
   `isEmpty_twoK2Graph_sum_iff`, and `isEmpty_twoK2Graph_join_iff`.
2. **Ideal connectedness under complete joins**:
   `isIdeallyConnected_join_iff`, establishing that `G₁.join G₂` is ideally connected if and only
   if both `G₁` and `G₂` are ideally connected via explicit internally disjoint path families of
   lengths `1`, `2`, and `3` and saturation projection.
3. **Safe disjoint sums and the $2K_2$-free characterization**:
   `IsSafeSum`, `isIdeallyConnected_sum_iff`, `isIdeallyConnected_iff_twoK2_free_of_isCograph`,
   and `isCograph_and_isIdeallyConnected_iff_forbidden`.
4. **Safe cotrees, trivially perfect complements, and threshold graphs**: `IsSafeCotree`,
   `isCograph_and_isIdeallyConnected_iff_isSafeCotree`, `IsTriviallyPerfect`,
   `isIdeallyConnected_cograph_iff_isTriviallyPerfect_compl`,
   `isThresholdGraph_iff_isCograph_and_isIdeallyConnected_and_compl`,
   `isIdeallyConnected_of_isThresholdGraph`, and four-vertex sharpness/non-vacuity witnesses.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2509_14393

/-! ### 1. Degree formulas and $2K_2$-freeness on disjoint sums and complete joins -/

/-- The neighborhood of `.inl u` in `G₁.join G₂` consists of `.inl`-images of neighbors of `u` in
`G₁` together with all `.inr`-vertices of `G₂`. -/
theorem neighborSet_join_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u : V₁) :
    (G₁.join G₂).neighborSet (.inl u) = Sum.inl '' G₁.neighborSet u ∪ Set.range Sum.inr := by
  ext (u' | v) <;> simp

/-- The neighborhood of `.inr v` in `G₁.join G₂` consists of all `.inl`-vertices of `G₁` together
with `.inr`-images of neighbors of `v` in `G₂`. -/
theorem neighborSet_join_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v : V₂) :
    (G₁.join G₂).neighborSet (.inr v) = Set.range Sum.inl ∪ Sum.inr '' G₂.neighborSet v := by
  ext (u | v') <;> simp

/-- Cardinality of the neighborhood of `.inl u` in a disjoint sum `G₁ ⊕g G₂`. -/
theorem ncard_neighborSet_sum_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u : V₁) :
    ((G₁ ⊕g G₂).neighborSet (.inl u)).ncard = (G₁.neighborSet u).ncard := by
  rw [neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]

/-- Cardinality of the neighborhood of `.inr v` in a disjoint sum `G₁ ⊕g G₂`. -/
theorem ncard_neighborSet_sum_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v : V₂) :
    ((G₁ ⊕g G₂).neighborSet (.inr v)).ncard = (G₂.neighborSet v).ncard := by
  rw [neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective]

/-- Cardinality of the neighborhood of `.inl u` in a complete join `G₁.join G₂`. -/
theorem ncard_neighborSet_join_inl {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : V₁) :
    ((G₁.join G₂).neighborSet (.inl u)).ncard = (G₁.neighborSet u).ncard + Nat.card V₂ := by
  rw [neighborSet_join_inl]
  have hdisj : Disjoint (Sum.inl '' G₁.neighborSet u) (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, _, rfl⟩ ⟨_, h⟩; cases h
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ]

/-- Cardinality of the neighborhood of `.inr v` in a complete join `G₁.join G₂`. -/
theorem ncard_neighborSet_join_inr {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (v : V₂) :
    ((G₁.join G₂).neighborSet (.inr v)).ncard = (G₂.neighborSet v).ncard + Nat.card V₁ := by
  rw [neighborSet_join_inr]
  have hdisj : Disjoint (Set.range (Sum.inl : V₁ → V₁ ⊕ V₂)) (Sum.inr '' G₂.neighborSet v) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, rfl⟩ ⟨_, _, h⟩; cases h
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ,
    Set.ncard_image_of_injective _ Sum.inr_injective, add_comm]

private noncomputable def embeddingOfForallInlSum {V₁ V₂ W : Type*} {H : SimpleGraph W}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : H ↪g G₁ ⊕g G₂)
    (h : ∀ x : W, ∃ u : V₁, f x = .inl u) : H ↪g G₁ :=
  { toEmbedding :=
      { toFun := fun x ↦ (h x).choose
        inj' := fun x y hxy ↦ f.injective
          (((h x).choose_spec.trans (congrArg Sum.inl hxy)).trans (h y).choose_spec.symm) }
    map_rel_iff' := @fun x y ↦ by
      change G₁.Adj (h x).choose (h y).choose ↔ H.Adj x y
      rw [← sum_adj_inl (G := G₁) (H := G₂), ← (h x).choose_spec, ← (h y).choose_spec,
        f.map_rel_iff] }

private noncomputable def embeddingOfForallInlJoin {V₁ V₂ W : Type*} {H : SimpleGraph W}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : H ↪g G₁.join G₂)
    (h : ∀ x : W, ∃ u : V₁, f x = .inl u) : H ↪g G₁ :=
  { toEmbedding :=
      { toFun := fun x ↦ (h x).choose
        inj' := fun x y hxy ↦ f.injective
          (((h x).choose_spec.trans (congrArg Sum.inl hxy)).trans (h y).choose_spec.symm) }
    map_rel_iff' := @fun x y ↦ by
      change G₁.Adj (h x).choose (h y).choose ↔ H.Adj x y
      rw [← join_adj_inl (G := G₁) (H := G₂), ← (h x).choose_spec, ← (h y).choose_spec,
        f.map_rel_iff] }

private theorem exists_adj_of_ne_bot {V : Type*} {G : SimpleGraph V} (hG : G ≠ ⊥) :
    ∃ u v : V, G.Adj u v := by
  by_contra! hno
  apply hG; ext u v; simp [hno u v]

private theorem forall_inl_of_sum_bot {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    (f : twoK2Graph ↪g G₁ ⊕g (⊥ : SimpleGraph V₂)) (x : Fin 2 ⊕ Fin 2) :
    ∃ u : V₁, f x = .inl u := by
  have hadj_pair : ∃ y : Fin 2 ⊕ Fin 2, twoK2Graph.Adj x y := by
    rcases x with i | i <;> fin_cases i
    · exact ⟨.inl 1, by decide⟩
    · exact ⟨.inl 0, by decide⟩
    · exact ⟨.inr 1, by decide⟩
    · exact ⟨.inr 0, by decide⟩
  rcases hadj_pair with ⟨y, hxy⟩
  have hfxy : (G₁ ⊕g (⊥ : SimpleGraph V₂)).Adj (f x) (f y) := f.map_rel_iff.mpr hxy
  rcases hx : f x with u | v
  · exact ⟨u, rfl⟩
  · rcases hy : f y with u' | v' <;> simp [hx, hy] at hfxy

private theorem forall_inl_of_join_inl_zero {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (f : twoK2Graph ↪g G₁.join G₂) {u₀ : V₁} (h0 : f (.inl 0) = .inl u₀)
    (x : Fin 2 ⊕ Fin 2) : ∃ u : V₁, f x = .inl u := by
  have hnr : ∀ j : Fin 2, ∃ u : V₁, f (.inr j) = .inl u := fun j ↦ by
    rcases hr : f (.inr j) with u | v
    · exact ⟨u, rfl⟩
    · exfalso
      have hadj : (G₁.join G₂).Adj (f (.inl 0)) (f (.inr j)) := by
        rw [h0, hr]; exact join_adj_inl_inr u₀ v
      exact not_twoK2Graph_adj_inl_inr 0 j (f.map_rel_iff.mp hadj)
  have hnl1 : ∃ u : V₁, f (.inl 1) = .inl u := by
    rcases hr : f (.inl 1) with u | v
    · exact ⟨u, rfl⟩
    · exfalso
      rcases hnr 0 with ⟨u', hu'⟩
      have hadj : (G₁.join G₂).Adj (f (.inl 1)) (f (.inr 0)) := by
        rw [hr, hu']; exact join_adj_inr_inl v u'
      exact not_twoK2Graph_adj_inl_inr 1 0 (f.map_rel_iff.mp hadj)
  rcases x with i | i <;> fin_cases i
  · exact ⟨u₀, h0⟩
  · exact hnl1
  · exact hnr 0
  · exact hnr 1

/-- A disjoint sum `G₁ ⊕g G₂` is `2K₂`-free if and only if both `G₁` and `G₂` are `2K₂`-free and
at least one of `G₁` or `G₂` is edgeless (`⊥`). -/
theorem isEmpty_twoK2Graph_sum_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} :
    IsEmpty (twoK2Graph ↪g G₁ ⊕g G₂) ↔
      IsEmpty (twoK2Graph ↪g G₁) ∧ IsEmpty (twoK2Graph ↪g G₂) ∧ (G₁ = ⊥ ∨ G₂ = ⊥) := by
  refine ⟨fun h ↦ ⟨⟨fun f ↦ h.false (f.trans Embedding.sumInl)⟩,
      ⟨fun f ↦ h.false (f.trans Embedding.sumInr)⟩, ?_⟩, ?_⟩
  · by_contra! hne
    obtain ⟨u₀, u₁, hu⟩ := exists_adj_of_ne_bot hne.1
    obtain ⟨v₀, v₁, hv⟩ := exists_adj_of_ne_bot hne.2
    exact h.false (twoK2GraphEmbedding (sum_adj_inl.mpr hu) (sum_adj_inr.mpr hv)
      (by simp) (by simp) (by simp) (by simp))
  · rintro ⟨h₁, h₂, rfl | rfl⟩
    · exact ⟨fun f ↦ h₂.false (embeddingOfForallInlSum (f.trans Iso.sumComm.toEmbedding)
        (forall_inl_of_sum_bot _))⟩
    · exact ⟨fun f ↦ h₁.false (embeddingOfForallInlSum f (forall_inl_of_sum_bot f))⟩

/-- A complete join `G₁.join G₂` is `2K₂`-free if and only if both `G₁` and `G₂` are
`2K₂`-free. -/
theorem isEmpty_twoK2Graph_join_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} :
    IsEmpty (twoK2Graph ↪g G₁.join G₂) ↔
      IsEmpty (twoK2Graph ↪g G₁) ∧ IsEmpty (twoK2Graph ↪g G₂) := by
  refine ⟨fun h ↦ ⟨⟨fun f ↦ h.false (f.trans Embedding.joinInl)⟩,
      ⟨fun f ↦ h.false (f.trans Embedding.joinInr)⟩⟩, fun ⟨h₁, h₂⟩ ↦ ⟨fun f ↦ ?_⟩⟩
  rcases h0 : f (.inl 0) with u₀ | v₀
  · exact h₁.false (embeddingOfForallInlJoin f (forall_inl_of_join_inl_zero f h0))
  · let f' : twoK2Graph ↪g G₂.join G₁ := f.trans Iso.joinComm.toEmbedding
    have h0' : f' (.inl 0) = .inl v₀ := by simp [f', h0]
    exact h₂.false (embeddingOfForallInlJoin f' (forall_inl_of_join_inl_zero f' h0'))

/-! ### 2. Ideal connectedness of complete joins -/

private abbrev joinInlHom {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁ →g G₁.join G₂ where
  toFun := Sum.inl
  map_rel' h := join_adj_inl.mpr h

private abbrev sumInlHom {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁ →g G₁ ⊕g G₂ where
  toFun := Sum.inl
  map_rel' h := sum_adj_inl.mpr h

private abbrev sumInrHom {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₂ →g G₁ ⊕g G₂ where
  toFun := Sum.inr
  map_rel' h := sum_adj_inr.mpr h

private theorem walk_map_injective_of_inj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) :
    ∀ {u v : V} {p q : G.Walk u v}, p.map f = q.map f → p = q
  | _, _, .nil, .nil, _ => rfl
  | _, _, .nil, .cons _ _, h => nomatch h
  | _, _, .cons _ _, .nil, h => nomatch h
  | _, _, .cons _ p, .cons _ q, h => by
    have h1 : f (p.getVert 0) = f (q.getVert 0) := by
      simpa using congrArg (fun r ↦ r.getVert 1) h
    simp only [Walk.getVert_zero] at h1
    obtain rfl := hf h1
    simp only [Walk.map_cons, Walk.cons.injEq, true_and] at h
    rw [walk_map_injective_of_inj f hf (eq_of_heq h)]

private theorem support_eq_map_of_walk_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : G →g H} {u v : V} {p : G.Walk u v} {q : H.Walk (f u) (f v)} (h : p.map f = q) :
    q.support = p.support.map f := by
  rw [← h, Walk.support_map]

private theorem internallyDisjoint_symm {V : Type*} {G : SimpleGraph V} {u v : V}
    {p q : G.Walk u v} (h : p.InternallyDisjoint q) : q.InternallyDisjoint p :=
  Walk.internallyDisjoint_def.mpr fun w hw₁ hw₂ ↦
    Walk.internallyDisjoint_def.mp h w hw₂ hw₁

private theorem hasInternallyDisjointPaths_of_fintype {V ι : Type*} [Fintype ι]
    {G : SimpleGraph V} {u v : V} {k : ℕ} (hk : Fintype.card ι = k) (P : ι → G.Walk u v)
    (hinj : Function.Injective P) (hpath : ∀ i, (P i).IsPath)
    (hdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) :
    HasInternallyDisjointPaths G u v k := by
  let e : Fin k ≃ ι := (finCongr hk.symm).trans (Fintype.equivFin ι).symm
  exact hasInternallyDisjointPaths_iff.mpr
    ⟨P ∘ e, hinj.comp e.injective, fun i ↦ hpath (e i),
      fun i j hij ↦ hdisj (e.injective.ne hij)⟩

private theorem hasInternallyDisjointPaths_of_map_pullback {V W ι : Type*} [Fintype ι]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    {u v : V} {k : ℕ} (hk : Fintype.card ι = k) (P : ι → H.Walk (f u) (f v))
    (hinj : Function.Injective P) (hpath : ∀ i, (P i).IsPath)
    (hdisj : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j))
    (hex : ∀ i, ∃ q : G.Walk u v, q.map f = P i) :
    HasInternallyDisjointPaths G u v k := by
  let Q : ι → G.Walk u v := fun i ↦ (hex i).choose
  have hQ : ∀ i, (Q i).map f = P i := fun i ↦ (hex i).choose_spec
  refine hasInternallyDisjointPaths_of_fintype hk Q ?_ ?_ ?_
  · intro i j hij; exact hinj (by rw [← hQ i, ← hQ j, hij])
  · intro i
    rw [Walk.isPath_def]
    have hnodup := (hpath i).support_nodup
    rw [support_eq_map_of_walk_map (hQ i)] at hnodup
    exact List.Nodup.of_map _ hnodup
  · intro i j hij
    rw [Walk.internallyDisjoint_def]
    intro z hz₁ hz₂
    have hz₁' : f z ∈ (P i).support := by
      rw [support_eq_map_of_walk_map (hQ i)]; exact List.mem_map_of_mem hz₁
    have hz₂' : f z ∈ (P j).support := by
      rw [support_eq_map_of_walk_map (hQ j)]; exact List.mem_map_of_mem hz₂
    exact (Walk.internallyDisjoint_def.mp (hdisj hij) (f z) hz₁' hz₂').imp
      (fun h ↦ hf h) (fun h ↦ hf h)

private theorem hasInternallyDisjointPaths_join_inl_inl {V₁ V₂ : Type*} [Finite V₂]
    {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂) {u u' : V₁} (hne : u ≠ u')
    (hp : HasInternallyDisjointPaths G₁ u u' (G₁.neighborSet u).ncard) :
    HasInternallyDisjointPaths (G₁.join G₂) (.inl u) (.inl u')
      ((G₁.neighborSet u).ncard + Nat.card V₂) := by
  classical
  let _ := Fintype.ofFinite V₂
  rcases hasInternallyDisjointPaths_iff.mp hp with ⟨P₁, hinj₁, hpath₁, hdisj₁⟩
  let Q₁ : Fin (G₁.neighborSet u).ncard → (G₁.join G₂).Walk (.inl u) (.inl u') :=
    fun i ↦ (P₁ i).map (joinInlHom G₁ G₂)
  let Q₂ : V₂ → (G₁.join G₂).Walk (.inl u) (.inl u') :=
    fun v ↦ Walk.cons (join_adj_inl_inr u v) (Walk.cons (join_adj_inr_inl v u') Walk.nil)
  let Q : Fin (G₁.neighborSet u).ncard ⊕ V₂ → (G₁.join G₂).Walk (.inl u) (.inl u') :=
    Sum.elim Q₁ Q₂
  have hcard : Fintype.card (Fin (G₁.neighborSet u).ncard ⊕ V₂) =
      (G₁.neighborSet u).ncard + Nat.card V₂ := by
    rw [Fintype.card_sum, Fintype.card_fin, Nat.card_eq_fintype_card]
  have hQ₁_get1 : ∀ i, (Q₁ i).getVert 1 = .inl ((P₁ i).getVert 1) := fun i ↦ by
    rcases hP : P₁ i with _ | ⟨_, _⟩
    · exact (hne rfl).elim
    · simp [Q₁, joinInlHom, hP]
  have hcross : ∀ (i : Fin (G₁.neighborSet u).ncard) (v : V₂),
      (Q₁ i).InternallyDisjoint (Q₂ v) := fun i v ↦ by
    rw [Walk.internallyDisjoint_def]
    intro z hz₁ hz₂
    dsimp only [Q₁, Q₂] at hz₁ hz₂
    rw [Walk.support_map] at hz₁
    change z ∈ List.map Sum.inl (P₁ i).support at hz₁
    rcases List.mem_map.mp hz₁ with ⟨x₁, _, rfl⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz₂
    rcases hz₂ with h | h | h <;> first | exact Or.inl h | exact Or.inr h | cases h
  refine hasInternallyDisjointPaths_of_fintype hcard Q ?_ ?_ ?_
  · rintro (i | v) (j | w) hij
    · exact congrArg Sum.inl
        (hinj₁ (walk_map_injective_of_inj (joinInlHom G₁ G₂) Sum.inl_injective hij))
    · have h1 := congrArg (fun p ↦ p.getVert 1) hij
      dsimp only [Q, Sum.elim_inl, Sum.elim_inr] at h1
      rw [hQ₁_get1 i] at h1; simp [Q₂] at h1
    · have h1 := congrArg (fun p ↦ p.getVert 1) hij
      dsimp only [Q, Sum.elim_inl, Sum.elim_inr] at h1
      rw [hQ₁_get1 j] at h1; simp [Q₂] at h1
    · have h1 := congrArg (fun p ↦ p.getVert 1) hij
      simp only [Q, Sum.elim_inr, Q₂, Walk.getVert_cons_succ, Walk.getVert_zero,
        Sum.inr.injEq] at h1
      exact congrArg Sum.inr h1
  · rintro (i | v)
    · rw [Walk.isPath_def]; dsimp only [Q, Sum.elim_inl, Q₁]; rw [Walk.support_map]
      exact (hpath₁ i).support_nodup.map Sum.inl_injective
    · rw [Walk.isPath_def]; simp [Q, Q₂, hne]
  · rintro (i | v) (j | w) hij
    · rw [Walk.internallyDisjoint_def]; intro z hz₁ hz₂
      dsimp only [Q, Sum.elim_inl, Q₁] at hz₁ hz₂; rw [Walk.support_map] at hz₁ hz₂
      change z ∈ List.map Sum.inl (P₁ i).support at hz₁
      change z ∈ List.map Sum.inl (P₁ j).support at hz₂
      rcases List.mem_map.mp hz₁ with ⟨x₁, hx₁, rfl⟩
      rcases List.mem_map.mp hz₂ with ⟨x₂, hx₂, hxeq⟩
      obtain rfl := Sum.inl_injective hxeq
      exact (Walk.internallyDisjoint_def.mp (hdisj₁ fun h ↦ hij (congrArg Sum.inl h))
        x₂ hx₁ hx₂).imp (congrArg Sum.inl) (congrArg Sum.inl)
    · exact hcross i w
    · exact internallyDisjoint_symm (hcross j v)
    · rw [Walk.internallyDisjoint_def]; intro z hz₁ hz₂
      simp only [Q, Sum.elim_inr, Q₂, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz₁ hz₂
      rcases hz₁ with rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases hz₂ with h | h | h
        · cases h
        · exact (hij (congrArg Sum.inr (Sum.inr_injective h))).elim
        · cases h
      · exact Or.inr rfl

private theorem hasInternallyDisjointPaths_join_inl_inr {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : V₁) (v : V₂)
    (hle : (G₁.neighborSet u).ncard + Nat.card V₂ ≤ (G₂.neighborSet v).ncard + Nat.card V₁) :
    HasInternallyDisjointPaths (G₁.join G₂) (.inl u) (.inr v)
      ((G₁.neighborSet u).ncard + Nat.card V₂) := by
  classical
  let _ := Fintype.ofFinite V₁; let _ := Fintype.ofFinite V₂
  let N₁c : Set V₁ := (insert u (G₁.neighborSet u))ᶜ
  let N₂c : Set V₂ := (insert v (G₂.neighborSet v))ᶜ
  have hc₁ : (G₁.neighborSet u).ncard + 1 + N₁c.ncard = Nat.card V₁ := by
    have hadd := Set.ncard_add_ncard_compl (insert u (G₁.neighborSet u))
    rw [Set.ncard_insert_of_notMem (G₁.loopless.irrefl u) (Set.toFinite _)] at hadd; omega
  have hc₂ : (G₂.neighborSet v).ncard + 1 + N₂c.ncard = Nat.card V₂ := by
    have hadd := Set.ncard_add_ncard_compl (insert v (G₂.neighborSet v))
    rw [Set.ncard_insert_of_notMem (G₂.loopless.irrefl v) (Set.toFinite _)] at hadd; omega
  have hncard_le : N₂c.ncard ≤ N₁c.ncard := by omega
  have heq₁ : N₁c.ncard = Fintype.card N₁c := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have heq₂ : N₂c.ncard = Fintype.card N₂c := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  let e₁ : Fin N₁c.ncard ≃ N₁c := (finCongr heq₁).trans (Fintype.equivFin N₁c).symm
  let e₂ : N₂c ≃ Fin N₂c.ncard := (Fintype.equivFin N₂c).trans (finCongr heq₂.symm)
  let ι : N₂c → N₁c := e₁ ∘ Fin.castLE hncard_le ∘ e₂
  have hι_inj : Function.Injective ι :=
    e₁.injective.comp ((Fin.castLE_injective hncard_le).comp e₂.injective)
  let P_left : G₁.neighborSet u → (G₁.join G₂).Walk (.inl u) (.inr v) := fun y ↦
    Walk.cons (join_adj_inl.mpr y.2) (Walk.cons (join_adj_inl_inr y.1 v) Walk.nil)
  let P_right : V₂ → (G₁.join G₂).Walk (.inl u) (.inr v) := fun x ↦
    if hxv : x = v then Walk.cons (join_adj_inl_inr u v) Walk.nil
    else if hadj : G₂.Adj v x then
      Walk.cons (join_adj_inl_inr u x) (Walk.cons (join_adj_inr.mpr hadj.symm) Walk.nil)
    else
      let y := ι ⟨x, fun hm ↦ (Set.mem_insert_iff.mp hm).elim hxv hadj⟩
      Walk.cons (join_adj_inl_inr u x)
        (Walk.cons (join_adj_inr_inl x y.1) (Walk.cons (join_adj_inl_inr y.1 v) Walk.nil))
  let P : G₁.neighborSet u ⊕ V₂ → (G₁.join G₂).Walk (.inl u) (.inr v) := Sum.elim P_left P_right
  have hcard : Fintype.card (G₁.neighborSet u ⊕ V₂) =
      (G₁.neighborSet u).ncard + Nat.card V₂ := by
    rw [Fintype.card_sum, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
  have hget_right : ∀ x : V₂, (P_right x).getVert 1 = .inr x := fun x ↦ by
    dsimp only [P_right]; split_ifs with hxv _ <;> first | (subst hxv; rfl) | rfl
  have hmem_classify : ∀ (x : V₂) (z : V₁ ⊕ V₂), z ∈ (P_right x).support →
      z = .inl u ∨ z = .inr v ∨ z = .inr x ∨ ∃ hx : x ∈ N₂c, z = .inl (ι ⟨x, hx⟩).1 := by
    intro x z hz; dsimp only [P_right] at hz
    split_ifs at hz with hxv hadj <;>
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
    · exact hz.elim Or.inl (Or.inr ∘ Or.inl)
    · rcases hz with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
    · set hx : x ∈ N₂c := fun hm ↦ (Set.mem_insert_iff.mp hm).elim hxv hadj
      rcases hz with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr ⟨hx, rfl⟩))
      · exact Or.inr (Or.inl rfl)
  have hcross : ∀ (y : G₁.neighborSet u) (x : V₂),
      (P_left y).InternallyDisjoint (P_right x) := fun y x ↦ by
    rw [Walk.internallyDisjoint_def]; intro z hz₁ hz₂
    simp only [P_left, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hz₁
    rcases hz₁ with rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hmem_classify x (.inl y.1) hz₂ with h | h | h | ⟨hx, h⟩ <;> try cases h
      · exact Or.inl h
      · exact ((ι ⟨x, hx⟩).2 (Set.mem_insert_of_mem _ (Sum.inl_injective h ▸ y.2))).elim
    · exact Or.inr rfl
  refine hasInternallyDisjointPaths_of_fintype hcard P ?_ ?_ ?_
  · rintro (y₁ | x₁) (y₂ | x₂) hij
    · exact congrArg Sum.inl
        (Subtype.ext (Sum.inl_injective (congrArg (fun p ↦ p.getVert 1) hij)))
    · have h1 := congrArg (fun p ↦ p.getVert 1) hij; simp [P, P_left, hget_right] at h1
    · have h1 := congrArg (fun p ↦ p.getVert 1) hij; simp [P, P_left, hget_right] at h1
    · have h1 := congrArg (fun p ↦ p.getVert 1) hij
      simp only [P, Sum.elim_inr, hget_right, Sum.inr.injEq] at h1
      exact congrArg Sum.inr h1
  · rintro (y | x)
    · rw [Walk.isPath_def]; simp [P, P_left, y.2.ne]
    · dsimp only [P, Sum.elim_inr, P_right]
      split_ifs with hxv hadj
      · rw [Walk.isPath_def]; simp
      · rw [Walk.isPath_def]; simp [hxv]
      · set hx : x ∈ N₂c := fun hm ↦ (Set.mem_insert_iff.mp hm).elim hxv hadj
        have hy_ne : (ι ⟨x, hx⟩).1 ≠ u := fun h ↦
          (ι ⟨x, hx⟩).2 (h ▸ Set.mem_insert u (G₁.neighborSet u))
        rw [Walk.isPath_def]; simp [hxv, hy_ne.symm]
  · rintro (y₁ | x₁) (y₂ | x₂) hij
    · rw [Walk.internallyDisjoint_def]; intro z hz₁ hz₂
      simp only [P, Sum.elim_inl, P_left, Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hz₁ hz₂
      rcases hz₁ with rfl | rfl | rfl
      · exact Or.inl rfl
      · rcases hz₂ with h | h | h <;> try cases h
        · exact Or.inl h
        · exact (hij (congrArg Sum.inl (Subtype.ext (Sum.inl_injective h)))).elim
      · exact Or.inr rfl
    · exact hcross y₁ x₂
    · exact internallyDisjoint_symm (hcross y₂ x₁)
    · rw [Walk.internallyDisjoint_def]; intro z hz₁ hz₂
      have hx_ne : x₁ ≠ x₂ := fun h ↦ hij (congrArg Sum.inr h)
      rcases hmem_classify x₁ z hz₁ with rfl | rfl | rfl | ⟨hx₁, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rcases hmem_classify x₂ (.inr x₁) hz₂ with h | h | h | ⟨_, h⟩
        · cases h
        · exact Or.inr h
        · exact (hx_ne (Sum.inr_injective h)).elim
        · cases h
      · rcases hmem_classify x₂ (.inl (ι ⟨x₁, hx₁⟩).1) hz₂ with h | h | h | ⟨hx₂, h⟩
        · exact Or.inl h
        · cases h
        · cases h
        · exact (hx_ne (congrArg Subtype.val
            (hι_inj (Subtype.ext (Sum.inl_injective h))))).elim

private theorem exists_walk_inl_of_join {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {x y : V₁ ⊕ V₂} (q : (G₁.join G₂).Walk x y) :
    ∀ {a b : V₁} (hx : x = .inl a) (hy : y = .inl b),
      (∀ v : V₂, .inr v ∉ q.support) →
      ∃ p : G₁.Walk a b, hx ▸ hy ▸ p.map (joinInlHom G₁ G₂) = q := by
  induction q with
  | nil =>
    intro a b hx hy _
    obtain rfl := Sum.inl_injective (hx.symm.trans hy); subst hx; exact ⟨.nil, rfl⟩
  | @cons _ z _ hadj r ih =>
    intro a b hx hy hno; subst hx
    rcases z with c | v
    · rcases ih rfl hy (fun v hv ↦
        hno v (Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ hv)) with ⟨p', hp'⟩
      subst hy
      exact ⟨.cons (join_adj_inl.mp hadj) p', by simpa [joinInlHom] using hp'⟩
    · exact (hno v (Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ r.start_mem_support)).elim

private theorem isIdeallyConnected_left_of_join {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (h : IsIdeallyConnected (G₁.join G₂)) :
    IsIdeallyConnected G₁ := by
  classical
  let _ := Fintype.ofFinite V₁
  rw [isIdeallyConnected_iff_forall_le]
  intro u u' hne hle
  have hne' : (.inl u : V₁ ⊕ V₂) ≠ .inl u' := Sum.inl_injective.ne hne
  have hle' : ((G₁.join G₂).neighborSet (.inl u)).ncard ≤
      ((G₁.join G₂).neighborSet (.inl u')).ncard := by
    rw [ncard_neighborSet_join_inl, ncard_neighborSet_join_inl]; omega
  rcases hasInternallyDisjointPaths_iff.mp
      ((isIdeallyConnected_iff_forall_le.mp h) hne' hle') with ⟨P, hinj, hpath, hdisj⟩
  have hbij := bijective_getVert_one_of_eq_ncard_neighborSet hne' hinj hpath hdisj
  have hsat := saturates_of_eq_ncard_neighborSet hne' hinj hpath hdisj
  let eFirst := Equiv.ofBijective _ hbij
  let idx : G₁.neighborSet u → Fin ((G₁.join G₂).neighborSet (.inl u)).ncard := fun y ↦
    eFirst.symm ⟨.inl y.1, (join_adj_inl (G := G₁) (H := G₂)).mpr y.2⟩
  have hidx_inj : Function.Injective idx := fun y₁ y₂ h_eq ↦
    Subtype.ext (Sum.inl_injective (congrArg Subtype.val (eFirst.symm.injective h_eq)))
  have hidx_get : ∀ y : G₁.neighborSet u, (P (idx y)).getVert 1 = .inl y.1 := fun y ↦
    congrArg Subtype.val
      (eFirst.apply_symm_apply ⟨.inl y.1, (join_adj_inl (G := G₁) (H := G₂)).mpr y.2⟩)
  have hno_inr : ∀ (y : G₁.neighborSet u) (v : V₂), .inr v ∉ (P (idx y)).support := by
    intro y v hmem
    let iv := eFirst.symm ⟨.inr v, join_adj_inl_inr (G := G₁) (H := G₂) u v⟩
    have hiv_get : (P iv).getVert 1 = .inr v :=
      congrArg Subtype.val
        (eFirst.apply_symm_apply ⟨.inr v, join_adj_inl_inr (G := G₁) (H := G₂) u v⟩)
    have hiv_mem : .inr v ∈ (P iv).support :=
      hiv_get ▸ getVert_one_mem_support hne' (P iv)
    have hw : (.inr v : V₁ ⊕ V₂) ∈ (G₁.join G₂).neighborSet (.inl u) \ {.inl u'} :=
      ⟨join_adj_inl_inr (G := G₁) (H := G₂) u v, by simp⟩
    rcases saturates_iff.mp hsat (.inr v) hw with ⟨_, _, huniq⟩
    have heq_idx : idx y = iv := (huniq (idx y) hmem).trans (huniq iv hiv_mem).symm
    cases (hidx_get y).symm.trans ((congrArg (fun j ↦ (P j).getVert 1) heq_idx).trans hiv_get)
  have hcard : Fintype.card (G₁.neighborSet u) = (G₁.neighborSet u).ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact hasInternallyDisjointPaths_of_map_pullback (joinInlHom G₁ G₂) Sum.inl_injective hcard
    (P ∘ idx) (hinj.comp hidx_inj) (fun y ↦ hpath (idx y))
    (fun y₁ y₂ hy ↦ hdisj (hidx_inj.ne hy))
    (fun y ↦ exists_walk_inl_of_join (P (idx y)) rfl rfl (hno_inr y))

/-- A complete join `G₁.join G₂` of finite graphs is ideally connected if and only if both `G₁`
and `G₂` are ideally connected. -/
theorem isIdeallyConnected_join_iff {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    IsIdeallyConnected (G₁.join G₂) ↔ IsIdeallyConnected G₁ ∧ IsIdeallyConnected G₂ := by
  refine ⟨fun h ↦ ⟨isIdeallyConnected_left_of_join h,
      isIdeallyConnected_left_of_join ((Iso.isIdeallyConnected_iff Iso.joinComm).mpr h)⟩, ?_⟩
  rintro ⟨h₁, h₂⟩
  rw [isIdeallyConnected_iff_forall_le]
  rintro (u | v) (u' | v') hne hle
  · have hne_u : u ≠ u' := fun h ↦ hne (congrArg Sum.inl h)
    rw [ncard_neighborSet_join_inl, ncard_neighborSet_join_inl] at hle
    rw [ncard_neighborSet_join_inl]
    exact hasInternallyDisjointPaths_join_inl_inl G₂ hne_u
      ((isIdeallyConnected_iff_forall_le.mp h₁) hne_u (by omega))
  · rw [ncard_neighborSet_join_inl, ncard_neighborSet_join_inr] at hle
    rw [ncard_neighborSet_join_inl]
    exact hasInternallyDisjointPaths_join_inl_inr G₁ G₂ u v' hle
  · rw [ncard_neighborSet_join_inr, ncard_neighborSet_join_inl] at hle
    rw [ncard_neighborSet_join_inr]
    exact (Iso.hasInternallyDisjointPaths_iff
      (Iso.joinComm : G₂.join G₁ ≃g G₁.join G₂)).mpr
      (hasInternallyDisjointPaths_join_inl_inr G₂ G₁ v u' hle)
  · have hne_v : v ≠ v' := fun h ↦ hne (congrArg Sum.inr h)
    rw [ncard_neighborSet_join_inr, ncard_neighborSet_join_inr] at hle
    rw [ncard_neighborSet_join_inr]
    exact (Iso.hasInternallyDisjointPaths_iff
      (Iso.joinComm : G₂.join G₁ ≃g G₁.join G₂)).mpr
      (hasInternallyDisjointPaths_join_inl_inl G₁ hne_v
        ((isIdeallyConnected_iff_forall_le.mp h₂) hne_v (by omega)))

/-! ### 3. Safe disjoint sums and the $2K_2$-free characterization of cographs -/

/-- The disjoint sum `G₁ ⊕g G₂` is a safe union if at least one of `G₁` or `G₂` is edgeless. -/
def IsSafeSum {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : Prop :=
  G₁ = ⊥ ∨ G₂ = ⊥

/-- Definitional expansion of `IsSafeSum`. -/
theorem isSafeSum_def {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    IsSafeSum G₁ G₂ = (G₁ = ⊥ ∨ G₂ = ⊥) := by rfl

/-- Logical characterization of `IsSafeSum`. -/
@[simp, grind =]
theorem isSafeSum_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    IsSafeSum G₁ G₂ ↔ G₁ = ⊥ ∨ G₂ = ⊥ := by rfl

private theorem not_walk_sum_inl_inr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {x y : V₁ ⊕ V₂} (q : (G₁ ⊕g G₂).Walk x y) :
    ∀ (u : V₁) (v : V₂), x = .inl u → y = .inr v → False := by
  induction q with
  | nil => intro _ _ hx hy; cases hx.symm.trans hy
  | @cons _ z _ hadj _ ih =>
    intro u v hx hy; subst hx
    rcases z with u' | _
    · exact ih u' v rfl hy
    · simp at hadj

private theorem exists_walk_inl_of_sum {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {x y : V₁ ⊕ V₂} (q : (G₁ ⊕g G₂).Walk x y) :
    ∀ {a b : V₁} (hx : x = .inl a) (hy : y = .inl b),
      ∃ p : G₁.Walk a b, hx ▸ hy ▸ p.map (sumInlHom G₁ G₂) = q := by
  induction q with
  | nil =>
    intro a b hx hy
    obtain rfl := Sum.inl_injective (hx.symm.trans hy); subst hx; exact ⟨.nil, rfl⟩
  | @cons _ z _ hadj _ ih =>
    intro a b hx hy; subst hx
    rcases z with c | _
    · rcases ih rfl hy with ⟨p', hp'⟩
      subst hy
      exact ⟨.cons (sum_adj_inl.mp hadj) p', by simpa [sumInlHom] using hp'⟩
    · simp at hadj

private theorem hasInternallyDisjointPaths_sum_inl_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {u u' : V₁} {k : ℕ} :
    HasInternallyDisjointPaths (G₁ ⊕g G₂) (.inl u) (.inl u') k ↔
      HasInternallyDisjointPaths G₁ u u' k := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_injective (sumInlHom G₁ G₂) Sum.inl_injective⟩
  rcases hasInternallyDisjointPaths_iff.mp h with ⟨P, hinj, hpath, hdisj⟩
  exact hasInternallyDisjointPaths_of_map_pullback (sumInlHom G₁ G₂) Sum.inl_injective
    (Fintype.card_fin k) P hinj hpath hdisj (fun i ↦ exists_walk_inl_of_sum (P i) rfl rfl)

private theorem isIdeallyConnected_left_of_sum {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (h : IsIdeallyConnected (G₁ ⊕g G₂)) :
    IsIdeallyConnected G₁ := by
  rw [isIdeallyConnected_iff_forall_le]
  intro u u' hne hle
  have hne' : (.inl u : V₁ ⊕ V₂) ≠ .inl u' := Sum.inl_injective.ne hne
  have hle' : ((G₁ ⊕g G₂).neighborSet (.inl u)).ncard ≤
      ((G₁ ⊕g G₂).neighborSet (.inl u')).ncard := by
    simpa [ncard_neighborSet_sum_inl] using hle
  have hp := (isIdeallyConnected_iff_forall_le.mp h) hne' hle'
  rw [ncard_neighborSet_sum_inl] at hp
  exact hasInternallyDisjointPaths_sum_inl_iff.mp hp

/-- A disjoint sum `G₁ ⊕g G₂` of finite graphs is ideally connected if and only if both `G₁` and
`G₂` are ideally connected and `IsSafeSum G₁ G₂` holds. -/
theorem isIdeallyConnected_sum_iff {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    IsIdeallyConnected (G₁ ⊕g G₂) ↔
      IsIdeallyConnected G₁ ∧ IsIdeallyConnected G₂ ∧ IsSafeSum G₁ G₂ := by
  refine ⟨fun h ↦ ⟨isIdeallyConnected_left_of_sum h,
      isIdeallyConnected_left_of_sum ((Iso.isIdeallyConnected_iff Iso.sumComm).mpr h), ?_⟩, ?_⟩
  · rw [isSafeSum_iff]
    by_contra! hne_bot
    obtain ⟨u, u', hu⟩ := exists_adj_of_ne_bot hne_bot.1
    obtain ⟨v, v', hv⟩ := exists_adj_of_ne_bot hne_bot.2
    have hu_pos : 1 ≤ (G₁.neighborSet u).ncard := by
      simpa using Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hu) (Set.toFinite _)
    have hv_pos : 1 ≤ (G₂.neighborSet v).ncard := by
      simpa using Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hv) (Set.toFinite _)
    have hne_uv : (.inl u : V₁ ⊕ V₂) ≠ .inr v := by simp
    have hconn : 1 ≤ localConnectivity (G₁ ⊕g G₂) (.inl u) (.inr v) := by
      rw [isIdeallyConnected_iff.mp h hne_uv, ncard_neighborSet_sum_inl,
        ncard_neighborSet_sum_inr]
      exact le_min hu_pos hv_pos
    rcases hasInternallyDisjointPaths_iff.mp ((le_localConnectivity_iff hne_uv).mp hconn) with
      ⟨P, _, _, _⟩
    exact not_walk_sum_inl_inr (P 0) u v rfl rfl
  · rintro ⟨h₁, h₂, hsafe⟩
    rw [isIdeallyConnected_iff_forall_le]
    rintro (u | v) (u' | v') hne hle
    · have hne_u : u ≠ u' := fun h ↦ hne (congrArg Sum.inl h)
      rw [ncard_neighborSet_sum_inl, ncard_neighborSet_sum_inl] at hle
      rw [ncard_neighborSet_sum_inl]
      exact hasInternallyDisjointPaths_sum_inl_iff.mpr
        ((isIdeallyConnected_iff_forall_le.mp h₁) hne_u hle)
    · rw [ncard_neighborSet_sum_inl, ncard_neighborSet_sum_inr] at hle
      rw [ncard_neighborSet_sum_inl]
      rcases isSafeSum_iff.mp hsafe with rfl | rfl
      · simp
      · simp only [neighborSet_bot, Set.ncard_empty, nonpos_iff_eq_zero] at hle
        rw [hle]; exact hasInternallyDisjointPaths_zero _ _ _
    · rw [ncard_neighborSet_sum_inr, ncard_neighborSet_sum_inl] at hle
      rw [ncard_neighborSet_sum_inr]
      rcases isSafeSum_iff.mp hsafe with rfl | rfl
      · simp only [neighborSet_bot, Set.ncard_empty, nonpos_iff_eq_zero] at hle
        rw [hle]; exact hasInternallyDisjointPaths_zero _ _ _
      · simp
    · have hne_v : v ≠ v' := fun h ↦ hne (congrArg Sum.inr h)
      rw [ncard_neighborSet_sum_inr, ncard_neighborSet_sum_inr] at hle
      rw [ncard_neighborSet_sum_inr]
      exact ((isIdeallyConnected_iff_forall_le.mp h₂) hne_v hle).map_injective
        (sumInrHom G₁ G₂) Sum.inr_injective

universe u

private theorem isIdeallyConnected_iff_twoK2_free_of_isCotree {V : Type u}
    {G : SimpleGraph V} (hcot : G.IsCotree) :
    ∀ [Finite V], IsIdeallyConnected G ↔ IsEmpty (twoK2Graph ↪g G) := by
  induction hcot with
  | of_subsingleton G =>
    intro _
    refine ⟨fun _ ↦ ⟨fun f ↦ ?_⟩, fun _ ↦ isIdeallyConnected_of_subsingleton G⟩
    exact absurd (f.injective (Subsingleton.elim (f (.inl 0)) (f (.inl 1)))) (by decide)
  | @sum V₁ V₂ _ _ _ _ ih₁ ih₂ =>
    intro _
    have _ : Finite V₁ := Finite.of_injective (Sum.inl : V₁ → V₁ ⊕ V₂) Sum.inl_injective
    have _ : Finite V₂ := Finite.of_injective (Sum.inr : V₂ → V₁ ⊕ V₂) Sum.inr_injective
    rw [isIdeallyConnected_sum_iff, isEmpty_twoK2Graph_sum_iff, ih₁, ih₂, isSafeSum_iff]
  | @join V₁ V₂ _ _ _ _ ih₁ ih₂ =>
    intro _
    have _ : Finite V₁ := Finite.of_injective (Sum.inl : V₁ → V₁ ⊕ V₂) Sum.inl_injective
    have _ : Finite V₂ := Finite.of_injective (Sum.inr : V₂ → V₁ ⊕ V₂) Sum.inr_injective
    rw [isIdeallyConnected_join_iff, isEmpty_twoK2Graph_join_iff, ih₁, ih₂]
  | @of_iso V₁ V₂ _ _ e _ ih =>
    intro _
    have _ : Finite V₁ := Finite.of_equiv V₂ e.toEquiv.symm
    exact (Iso.isIdeallyConnected_iff e).trans (ih.trans
      ⟨fun h ↦ ⟨fun f ↦ h.false (f.trans e.symm.toEmbedding)⟩,
        fun h ↦ ⟨fun f ↦ h.false (f.trans e.toEmbedding)⟩⟩)

/-- A finite cograph `G` is ideally connected if and only if `G` is `2K₂`-free. -/
theorem isIdeallyConnected_iff_twoK2_free_of_isCograph {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsCograph) :
    IsIdeallyConnected G ↔ IsEmpty (twoK2Graph ↪g G) :=
  isIdeallyConnected_iff_twoK2_free_of_isCotree hG.isCotree

/-- On finite vertex types, the ideally connected cographs are precisely the `{P₄, 2K₂}`-free
graphs. -/
theorem isCograph_and_isIdeallyConnected_iff_forbidden {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    (G.IsCograph ∧ IsIdeallyConnected G) ↔
      IsEmpty (pathGraph 4 ↪g G) ∧ IsEmpty (twoK2Graph ↪g G) := by
  refine ⟨fun ⟨hG, hic⟩ ↦ ⟨isCograph_iff.mp hG,
      (isIdeallyConnected_iff_twoK2_free_of_isCograph hG).mp hic⟩,
    fun ⟨hp4, h2k2⟩ ↦ ?_⟩
  have hG : G.IsCograph := isCograph_iff.mpr hp4
  exact ⟨hG, (isIdeallyConnected_iff_twoK2_free_of_isCograph hG).mpr h2k2⟩

/-! ### 4. Safe cotrees, trivially perfect complements, and threshold graphs -/

/-- Universe-polymorphic inductive predicate generating graphs constructible from subsingleton
graphs by safe disjoint sums (`IsSafeSum`), complete joins, and graph isomorphisms. -/
inductive IsSafeCotree : ∀ {V : Type u}, SimpleGraph V → Prop
  | of_subsingleton {V : Type u} [Subsingleton V] (G : SimpleGraph V) : IsSafeCotree G
  | safe_sum {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} :
      IsSafeCotree G → IsSafeCotree H → IsSafeSum G H → IsSafeCotree (G ⊕g H)
  | join {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} :
      IsSafeCotree G → IsSafeCotree H → IsSafeCotree (G.join H)
  | of_iso {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
      IsSafeCotree G → IsSafeCotree H

/-- Invariance of `IsSafeCotree` under graph isomorphism within the same universe. -/
theorem Iso.isSafeCotree_iff {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    IsSafeCotree G ↔ IsSafeCotree H :=
  ⟨.of_iso e, .of_iso e.symm⟩

/-- Every safe-cotree-generated graph is cotree-generated. -/
theorem IsSafeCotree.isCotree {V : Type u} {G : SimpleGraph V} (h : IsSafeCotree G) :
    G.IsCotree := by
  induction h with
  | of_subsingleton G => exact .of_subsingleton G
  | safe_sum _ _ _ ihG ihH => exact .sum ihG ihH
  | join _ _ ihG ihH => exact .join ihG ihH
  | of_iso e _ ih => exact .of_iso e ih

/-- Every safe-cotree-generated graph is a cograph. -/
theorem IsSafeCotree.isCograph {V : Type u} {G : SimpleGraph V} (h : IsSafeCotree G) :
    G.IsCograph :=
  h.isCotree.isCograph

private theorem isIdeallyConnected_of_isSafeCotree_aux {V : Type u} {G : SimpleGraph V}
    (h : IsSafeCotree G) : ∀ [Finite V], IsIdeallyConnected G := by
  induction h with
  | of_subsingleton G => intro _; exact isIdeallyConnected_of_subsingleton G
  | @safe_sum V₁ V₂ _ _ _ _ hsafe ihG ihH =>
    intro _
    have _ : Finite V₁ := Finite.of_injective (Sum.inl : V₁ → V₁ ⊕ V₂) Sum.inl_injective
    have _ : Finite V₂ := Finite.of_injective (Sum.inr : V₂ → V₁ ⊕ V₂) Sum.inr_injective
    exact isIdeallyConnected_sum_iff.mpr ⟨ihG, ihH, hsafe⟩
  | @join V₁ V₂ _ _ _ _ ihG ihH =>
    intro _
    have _ : Finite V₁ := Finite.of_injective (Sum.inl : V₁ → V₁ ⊕ V₂) Sum.inl_injective
    have _ : Finite V₂ := Finite.of_injective (Sum.inr : V₂ → V₁ ⊕ V₂) Sum.inr_injective
    exact isIdeallyConnected_join_iff.mpr ⟨ihG, ihH⟩
  | @of_iso V₁ V₂ _ _ e _ ih =>
    intro _
    have _ : Finite V₁ := Finite.of_equiv V₂ e.toEquiv.symm
    exact (Iso.isIdeallyConnected_iff e).mpr ih

/-- Every finite safe-cotree-generated graph is ideally connected. -/
theorem IsSafeCotree.isIdeallyConnected {V : Type u} [Finite V] {G : SimpleGraph V}
    (h : IsSafeCotree G) :
    IsIdeallyConnected G :=
  isIdeallyConnected_of_isSafeCotree_aux h

private theorem isSafeCotree_of_isCotree_of_isIdeallyConnected {V : Type u} {G : SimpleGraph V}
    (hcot : G.IsCotree) : ∀ [Finite V], IsIdeallyConnected G → IsSafeCotree G := by
  induction hcot with
  | of_subsingleton G => intro _ _; exact .of_subsingleton G
  | @sum V₁ V₂ _ _ _ _ ih₁ ih₂ =>
    intro _ hic
    have _ : Finite V₁ := Finite.of_injective (Sum.inl : V₁ → V₁ ⊕ V₂) Sum.inl_injective
    have _ : Finite V₂ := Finite.of_injective (Sum.inr : V₂ → V₁ ⊕ V₂) Sum.inr_injective
    rcases isIdeallyConnected_sum_iff.mp hic with ⟨hic₁, hic₂, hsafe⟩
    exact .safe_sum (ih₁ hic₁) (ih₂ hic₂) hsafe
  | @join V₁ V₂ _ _ _ _ ih₁ ih₂ =>
    intro _ hic
    have _ : Finite V₁ := Finite.of_injective (Sum.inl : V₁ → V₁ ⊕ V₂) Sum.inl_injective
    have _ : Finite V₂ := Finite.of_injective (Sum.inr : V₂ → V₁ ⊕ V₂) Sum.inr_injective
    rcases isIdeallyConnected_join_iff.mp hic with ⟨hic₁, hic₂⟩
    exact .join (ih₁ hic₁) (ih₂ hic₂)
  | @of_iso V₁ V₂ _ _ e _ ih =>
    intro _ hic
    have _ : Finite V₁ := Finite.of_equiv V₂ e.toEquiv.symm
    exact .of_iso e (ih ((Iso.isIdeallyConnected_iff e).mp hic))

/-- A finite graph is an ideally connected cograph if and only if it can be constructed from
subsingleton graphs by a finite sequence of complete joins and safe disjoint sums. -/
theorem isCograph_and_isIdeallyConnected_iff_isSafeCotree {V : Type u} [Finite V]
    {G : SimpleGraph V} :
    (G.IsCograph ∧ IsIdeallyConnected G) ↔ IsSafeCotree G :=
  ⟨fun ⟨hG, hic⟩ ↦ isSafeCotree_of_isCotree_of_isIdeallyConnected hG.isCotree hic,
    fun h ↦ ⟨h.isCograph, h.isIdeallyConnected⟩⟩

/-- A graph `G` is trivially perfect if it is `{P₄, C₄}`-free. -/
def IsTriviallyPerfect {V : Type*} (G : SimpleGraph V) : Prop :=
  IsEmpty (pathGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G)

/-- Definitional expansion of `IsTriviallyPerfect`. -/
theorem isTriviallyPerfect_def {V : Type*} (G : SimpleGraph V) :
    IsTriviallyPerfect G = (IsEmpty (pathGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G)) := by rfl

/-- Logical characterization of `IsTriviallyPerfect`. -/
@[simp, grind =]
theorem isTriviallyPerfect_iff {V : Type*} {G : SimpleGraph V} :
    IsTriviallyPerfect G ↔ IsEmpty (pathGraph 4 ↪g G) ∧ IsEmpty (cycleGraph 4 ↪g G) := by rfl

/-- A finite graph `G` is an ideally connected cograph if and only if its complement `Gᶜ` is
trivially perfect. -/
theorem isIdeallyConnected_cograph_iff_isTriviallyPerfect_compl {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    (G.IsCograph ∧ IsIdeallyConnected G) ↔ IsTriviallyPerfect Gᶜ := by
  rw [isCograph_and_isIdeallyConnected_iff_forbidden, isTriviallyPerfect_iff,
    ← isCograph_iff, ← isCograph_iff, isCograph_compl,
    isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl]

/-- Dual complementation form: a finite graph `G` is trivially perfect if and only if `Gᶜ` is an
ideally connected cograph. -/
theorem isTriviallyPerfect_iff_isCograph_and_isIdeallyConnected_compl {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    IsTriviallyPerfect G ↔ Gᶜ.IsCograph ∧ IsIdeallyConnected Gᶜ := by
  simpa [compl_compl] using
    (isIdeallyConnected_cograph_iff_isTriviallyPerfect_compl (G := Gᶜ)).symm

/-- A finite graph `G` is a threshold graph if and only if `G` is an ideally connected cograph
whose complement `Gᶜ` is also ideally connected. -/
theorem isThresholdGraph_iff_isCograph_and_isIdeallyConnected_and_compl {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    G.IsThresholdGraph ↔ G.IsCograph ∧ IsIdeallyConnected G ∧ IsIdeallyConnected Gᶜ := by
  rw [isThresholdGraph_iff_forbidden]
  refine ⟨fun ⟨hp4, hc4, h2k2⟩ ↦ ?_, fun ⟨hG, hic, hic_c⟩ ↦ ?_⟩
  · have hG : G.IsCograph := isCograph_iff.mpr hp4
    have h2k2_c : IsEmpty (twoK2Graph ↪g Gᶜ) := by
      rwa [isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl, compl_compl]
    exact ⟨hG, (isIdeallyConnected_iff_twoK2_free_of_isCograph hG).mpr h2k2,
      (isIdeallyConnected_iff_twoK2_free_of_isCograph hG.compl).mpr h2k2_c⟩
  · have h2k2 : IsEmpty (twoK2Graph ↪g G) :=
      (isIdeallyConnected_iff_twoK2_free_of_isCograph hG).mp hic
    have h2k2_c : IsEmpty (twoK2Graph ↪g Gᶜ) :=
      (isIdeallyConnected_iff_twoK2_free_of_isCograph hG.compl).mp hic_c
    rw [isEmpty_twoK2Graph_embedding_iff_isEmpty_cycleGraph_four_compl, compl_compl] at h2k2_c
    exact ⟨isCograph_iff.mp hG, h2k2_c, h2k2⟩

/-- Every finite threshold graph is ideally connected. -/
theorem isIdeallyConnected_of_isThresholdGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsThresholdGraph) :
    IsIdeallyConnected G :=
  (isThresholdGraph_iff_isCograph_and_isIdeallyConnected_and_compl.mp hG).2.1

/-! ### 5. Four-vertex concrete witnesses and sharpness separations -/

/-- The diamond graph on `Fin 4` is an ideally connected cograph whose complement is also ideally
connected. -/
theorem isCograph_and_isIdeallyConnected_diamondGraph :
    diamondGraph.IsCograph ∧ IsIdeallyConnected diamondGraph ∧
      IsIdeallyConnected diamondGraphᶜ :=
  isThresholdGraph_iff_isCograph_and_isIdeallyConnected_and_compl.mp
    isThresholdGraph_diamondGraph

/-- The four-cycle `cycleGraph 4` is an ideally connected cograph whose complement
`(cycleGraph 4)ᶜ` is not ideally connected (separating ideally connected cographs from threshold
graphs). -/
theorem isIdeallyConnected_and_not_compl_cycleGraph_four :
    (cycleGraph 4).IsCograph ∧ IsIdeallyConnected (cycleGraph 4) ∧
      ¬ IsIdeallyConnected (cycleGraph 4)ᶜ := by
  refine ⟨isCograph_cycleGraph_four,
    (isIdeallyConnected_iff_twoK2_free_of_isCograph isCograph_cycleGraph_four).mpr
      isEmpty_twoK2Graph_embedding_cycleGraph_four, fun hic_c ↦ ?_⟩
  exact not_isThresholdGraph_cycleGraph_four
    (isThresholdGraph_iff_isCograph_and_isIdeallyConnected_and_compl.mpr
      ⟨isCograph_cycleGraph_four,
        (isIdeallyConnected_iff_twoK2_free_of_isCograph isCograph_cycleGraph_four).mpr
          isEmpty_twoK2Graph_embedding_cycleGraph_four, hic_c⟩)

/-- The matching `twoK₂` (`twoK2Graph`) is a trivially perfect cograph that is not ideally
connected. -/
theorem isTriviallyPerfect_and_not_isIdeallyConnected_twoK2Graph :
    twoK2Graph.IsCograph ∧ IsTriviallyPerfect twoK2Graph ∧ ¬ IsIdeallyConnected twoK2Graph := by
  refine ⟨isCograph_twoK2Graph,
    ⟨isCograph_iff.mp isCograph_twoK2Graph, isEmpty_cycleGraph_four_embedding_twoK2Graph⟩,
    fun hic ↦ ?_⟩
  exact ((isIdeallyConnected_iff_twoK2_free_of_isCograph isCograph_twoK2Graph).mp hic).false
    Embedding.refl

private theorem not_path_one_two_getVert_zero {u v : Fin 4} (p : (pathGraph 4).Walk u v)
    (hu : u = 1) (hv : v = 2) (hp : p.IsPath) (hg : p.getVert 1 = 0) : False := by
  cases p with
  | nil => exact absurd (hu.symm.trans hv) (by decide)
  | @cons _ w _ _ q =>
    subst hu
    simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at hg; subst hg
    cases q with
    | nil => exact absurd hv (by decide)
    | @cons _ z _ hadj₂ r =>
      have hz : z = 1 := by fin_cases z <;> first | rfl | exact absurd hadj₂ (by decide)
      subst hz
      rw [Walk.cons_isPath_iff] at hp
      exact hp.2 (Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ r.start_mem_support)

/-- The four-vertex path `pathGraph 4` is `2K₂`-free yet neither a cograph nor ideally connected,
witnessing sharpness of the `IsCograph` hypothesis in
`isIdeallyConnected_iff_twoK2_free_of_isCograph`. -/
theorem twoK2_free_and_not_isIdeallyConnected_pathGraph_four :
    IsEmpty (twoK2Graph ↪g pathGraph 4) ∧ ¬ (pathGraph 4).IsCograph ∧
      ¬ IsIdeallyConnected (pathGraph 4) := by
  refine ⟨isSplit_pathGraph_four.isEmpty_twoK2Graph_embedding, not_isCograph_pathGraph_four,
    fun hic ↦ ?_⟩
  have hn1 : ((pathGraph 4).neighborSet 1).ncard = 2 := by
    have heq : (pathGraph 4).neighborSet 1 = ({0, 2} : Set (Fin 4)) := by
      ext x; fin_cases x <;> decide
    rw [heq, Set.ncard_pair (by decide)]
  have hn2 : ((pathGraph 4).neighborSet 2).ncard = 2 := by
    have heq : (pathGraph 4).neighborSet 2 = ({1, 3} : Set (Fin 4)) := by
      ext x; fin_cases x <;> decide
    rw [heq, Set.ncard_pair (by decide)]
  have hne : (1 : Fin 4) ≠ 2 := by decide
  rcases hasInternallyDisjointPaths_iff.mp
      ((isIdeallyConnected_iff_forall_le.mp hic) hne (by omega)) with ⟨P, hinj, hpath, hdisj⟩
  have hsat := saturates_of_eq_ncard_neighborSet hne hinj hpath hdisj
  have h0_mem : (0 : Fin 4) ∈ (pathGraph 4).neighborSet 1 \ {2} := ⟨by decide, by decide⟩
  rcases saturates_iff.mp hsat 0 h0_mem with ⟨i, hi_mem, _⟩
  have hget1 : (0 : Fin 4) = (P i).getVert 1 :=
    (mem_support_iff_eq_getVert_one_of_eq_ncard_neighborSet hne hinj hpath hdisj i h0_mem).mp
      hi_mem
  exact not_path_one_two_getVert_zero (P i) rfl rfl (hpath i) hget1.symm

end Papers.arxiv_2509_14393
