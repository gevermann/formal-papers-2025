module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keevash, Peleg Michaeli, "A
   generalised Ramsey--Turán problem for matchings", arXiv:2509.10679 (v1),
   https://arxiv.org/abs/2509.10679. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FactorCritical
public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
public import Papers.arxiv_2509_10679.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Gallai–Edmonds Decompositions and $CAD$-Completion

Formalizes Subsection 2.1 ($\mathsf{GE}(G) = (C, A, D)$, Theorem 2.1, Lemmas 2.2–2.3,
`monomatch.tex:728-790`) and the $CAD$-completion part of Subsection 2.2 (Algorithm 1,
Lemmas 2.4–2.6, Corollary 2.7, `monomatch.tex:1008-1124`) from `arXiv:2509.10679v1`.

Includes `maxMatchedOn`/`maxMatchingSize` bridges
`maxMatchedOn_eq_two_mul_maxMatchingSize_induce`, `maxMatchingSize_induce_mul_two`, and
`two_mul_maxMatchingSize_eq_maxMatchedOn_of_adj_mem`.
-/

public section

namespace Papers.arxiv_2509_10679

open SimpleGraph Finset
open scoped BigOperators

variable {V : Type*}

/-! ### 1. Bridges Between `IsMatchOn`/`maxMatchedOn` and `IsMatchingSet`/`maxMatchingSize` -/

/-- Converts an edge finset `M : Finset (Sym2 V)` into a partial matching `V → Option V`. -/
noncomputable def matchOnOfMatchingSet (M : Finset (Sym2 V)) (u : V) : Option V := by
  classical exact if h : ∃ v, s(u, v) ∈ M then some (Classical.choose h) else none

theorem matchOnOfMatchingSet_def (M : Finset (Sym2 V)) (u : V) :
    matchOnOfMatchingSet M u = @dite _ (∃ v, s(u, v) ∈ M) (Classical.dec _)
      (fun h ↦ some (Classical.choose h)) (fun _ ↦ none) := by classical rw [matchOnOfMatchingSet]

/-- Converts a partial matching `m : V → Option V` on `S` into an edge finset. -/
noncomputable def matchingSetOfMatchOn (S : Finset V) (m : V → Option V) : Finset (Sym2 V) := by
  classical exact S.biUnion fun u ↦ match m u with | none => ∅ | some v => {s(u, v)}

theorem matchingSetOfMatchOn_def [DecidableEq V] (S : Finset V) (m : V → Option V) :
    matchingSetOfMatchOn S m =
      S.biUnion fun u ↦ match m u with | none => ∅ | some v => {s(u, v)} := by
  rw [matchingSetOfMatchOn]; congr!

@[simp, grind =] theorem mem_matchingSetOfMatchOn {S : Finset V} {m : V → Option V} {e : Sym2 V} :
    e ∈ matchingSetOfMatchOn S m ↔ ∃ u ∈ S, ∃ v, m u = some v ∧ e = s(u, v) := by
  classical
  simp only [matchingSetOfMatchOn_def, mem_biUnion]
  refine ⟨fun ⟨u, huS, he⟩ ↦ ?_, fun ⟨u, huS, v, huv, he⟩ ↦ ⟨u, huS, by subst he; simp [huv]⟩⟩
  cases hmu : m u with
  | none => simp [hmu] at he
  | some v => exact ⟨u, huS, v, hmu, by simpa [hmu] using he⟩

section MatchBridges
variable {G : SimpleGraph V} {S : Finset V} {M : Finset (Sym2 V)}

theorem matchOnOfMatchingSet_eq_some_iff (hM : G.IsMatchingSet (M : Set (Sym2 V))) {u v : V} :
    matchOnOfMatchingSet M u = some v ↔ s(u, v) ∈ M := by
  classical
  rw [matchOnOfMatchingSet]; split_ifs with h
  · simp only [Option.some.injEq]; have hc := Classical.choose_spec h
    exact ⟨(· ▸ hc), fun huv ↦ (Sym2.eq_iff.mp (hM.eq_of_mem hc huv (Sym2.mem_mk_left _ _)
      (Sym2.mem_mk_left _ _))).elim And.right fun ⟨h1, h2⟩ ↦ h2.trans h1⟩
  · exact ⟨nofun, fun huv ↦ (h ⟨v, huv⟩).elim⟩

theorem isSome_matchOnOfMatchingSet_iff [DecidableEq V]
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) {u : V} :
    (matchOnOfMatchingSet M u).isSome ↔ u ∈ edgeMatchingVerts M := by
  rw [Option.isSome_iff_exists, mem_edgeMatchingVerts_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨s(u, v), (matchOnOfMatchingSet_eq_some_iff hM).mp hv,
    Sym2.mem_mk_left u v⟩, fun ⟨e, heM, hue⟩ ↦ ?_⟩
  induction e using Sym2.ind with | _ a b =>
  rcases Sym2.mem_iff.mp hue with rfl | rfl
  · exact ⟨b, (matchOnOfMatchingSet_eq_some_iff hM).mpr heM⟩
  · exact ⟨a, (matchOnOfMatchingSet_eq_some_iff hM).mpr (Sym2.eq_swap ▸ heM)⟩

theorem matchOnOfMatchingSet_eq_none_iff [DecidableEq V]
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) {u : V} :
    matchOnOfMatchingSet M u = none ↔ u ∉ edgeMatchingVerts M := by
  rw [← Option.not_isSome_iff_eq_none, isSome_matchOnOfMatchingSet_iff hM]

theorem isMatchOn_matchOnOfMatchingSet [DecidableEq V]
    (hM : G.IsMatchingSet (M : Set (Sym2 V))) (hsub : edgeMatchingVerts M ⊆ S) :
    G.IsMatchOn S (matchOnOfMatchingSet M) ∧
      matchedOn S (matchOnOfMatchingSet M) = 2 * M.card := by
  refine ⟨⟨fun u v huv ↦ ?_, fun u v huv ↦ (matchOnOfMatchingSet_eq_some_iff hM).mpr
    (Sym2.eq_swap ▸ (matchOnOfMatchingSet_eq_some_iff hM).mp huv)⟩, ?_⟩
  · have he := (matchOnOfMatchingSet_eq_some_iff hM).mp huv
    exact ⟨hsub (mem_edgeMatchingVerts_iff.mpr ⟨_, he, Sym2.mem_mk_left u v⟩),
      hsub (mem_edgeMatchingVerts_iff.mpr ⟨_, he, Sym2.mem_mk_right u v⟩), hM.1 he⟩
  · rw [matchedOn_def, show S.filter (fun v ↦ (matchOnOfMatchingSet M v).isSome) =
      edgeMatchingVerts M from ext fun v ↦ by
        simp only [mem_filter, isSome_matchOnOfMatchingSet_iff hM]
        exact ⟨And.right, fun hv ↦ ⟨hsub hv, hv⟩⟩, hM.card_edgeMatchingVerts]

theorem isMatchingSet_matchingSetOfMatchOn {m : V → Option V} (hm : G.IsMatchOn S m) :
    G.IsMatchingSet (matchingSetOfMatchOn S m : Set (Sym2 V)) := by
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_⟩
  · obtain ⟨u, _, v, huv, rfl⟩ := mem_matchingSetOfMatchOn.mp he; exact (hm.1 u v huv).2.2
  · have aux : ∀ e ∈ matchingSetOfMatchOn S m, w ∈ e → ∃ z, m w = some z ∧ e = s(w, z) := by
      intro e he hwe; obtain ⟨u, _, v, huv, rfl⟩ := mem_matchingSetOfMatchOn.mp he
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact ⟨v, huv, rfl⟩
      · exact ⟨u, hm.2 u w huv, Sym2.eq_swap⟩
    obtain ⟨z₁, hz₁, rfl⟩ := aux e₁ he₁ hw₁; obtain ⟨z₂, hz₂, rfl⟩ := aux e₂ he₂ hw₂
    exact congrArg (s(w, ·)) (Option.some.inj (hz₁.symm.trans hz₂))

theorem edgeMatchingVerts_matchingSetOfMatchOn [DecidableEq V] {m : V → Option V}
    (hm : G.IsMatchOn S m) :
    edgeMatchingVerts (matchingSetOfMatchOn S m) = S.filter fun v ↦ (m v).isSome := by
  ext w; simp only [mem_edgeMatchingVerts_iff, mem_matchingSetOfMatchOn, mem_filter,
    Option.isSome_iff_exists]
  refine ⟨fun ⟨_, ⟨u, _, v, huv, rfl⟩, hw⟩ ↦ ?_,
    fun ⟨hwS, v, hwv⟩ ↦ ⟨s(w, v), ⟨w, hwS, v, hwv, rfl⟩, Sym2.mem_mk_left w v⟩⟩
  rcases Sym2.mem_iff.mp hw with rfl | rfl
  · exact ⟨(hm.1 w v huv).1, v, huv⟩
  · exact ⟨(hm.1 u w huv).2.1, u, hm.2 u w huv⟩

theorem matchedOn_eq_two_mul_card_matchingSetOfMatchOn {m : V → Option V}
    (hm : G.IsMatchOn S m) : matchedOn S m = 2 * (matchingSetOfMatchOn S m).card := by
  classical
  rw [matchedOn_def, ← edgeMatchingVerts_matchingSetOfMatchOn hm,
    (isMatchingSet_matchingSetOfMatchOn hm).card_edgeMatchingVerts]

theorem exists_isMatchOn_iff_exists_isMatchingSet [DecidableEq V] {k : ℕ} :
    (∃ m, G.IsMatchOn S m ∧ matchedOn S m = 2 * k) ↔ ∃ M : Finset (Sym2 V),
      G.IsMatchingSet (M : Set (Sym2 V)) ∧ edgeMatchingVerts M ⊆ S ∧ M.card = k := by
  refine ⟨fun ⟨m, hm, hcard⟩ ↦ ⟨matchingSetOfMatchOn S m, isMatchingSet_matchingSetOfMatchOn hm,
    edgeMatchingVerts_matchingSetOfMatchOn hm ▸ filter_subset _ S, ?_⟩,
    fun ⟨M, hM, hsub, hk⟩ ↦ hk ▸ ⟨matchOnOfMatchingSet M, isMatchOn_matchOnOfMatchingSet hM hsub⟩⟩
  have := matchedOn_eq_two_mul_card_matchingSetOfMatchOn hm; omega

private lemma verts_erase_sub [DecidableEq V] (hM : G.IsMatchingSet (M : Set (Sym2 V)))
    (hsub : edgeMatchingVerts M ⊆ S) {u v : V} (he : s(u, v) ∈ M) :
    edgeMatchingVerts (M.erase s(u, v)) ⊆ S.erase u := fun x hx ↦ by
  obtain ⟨e, he', hxe⟩ := mem_edgeMatchingVerts_iff.mp hx; obtain ⟨hne, heM⟩ := mem_erase.mp he'
  exact mem_erase.mpr ⟨fun hxu ↦ hne (hM.eq_of_mem heM he (hxu ▸ hxe) (Sym2.mem_mk_left u v)),
    hsub (mem_edgeMatchingVerts_iff.mpr ⟨e, heM, hxe⟩)⟩

private noncomputable def liftMatch {s : Set V} (m₀ : s → Option s) (u : V) : Option V := by
  classical exact if hu : u ∈ s then (m₀ ⟨u, hu⟩).map Subtype.val else none

private lemma isMatchOn_lift {s : Set V} [Fintype s] (hs : ∀ x, x ∈ S ↔ x ∈ s)
    {m₀ : s → Option s} (hm₀ : (G.induce s).IsMatchOn univ m₀) :
    G.IsMatchOn S (liftMatch m₀) ∧ matchedOn S (liftMatch m₀) = matchedOn univ m₀ := by
  classical
  have hsome : ∀ u v, liftMatch m₀ u = some v ↔
      ∃ (hu : u ∈ s) (hv : v ∈ s), m₀ ⟨u, hu⟩ = some ⟨v, hv⟩ := fun u v ↦ by
    simp only [liftMatch]; split_ifs with hu
    · simp only [Option.map_eq_some_iff]; exact ⟨fun ⟨⟨w, hw⟩, hm, hwv⟩ ↦
        ⟨hu, hwv ▸ hw, by subst hwv; exact hm⟩, fun ⟨_, hv, hm⟩ ↦ ⟨⟨v, hv⟩, hm, rfl⟩⟩
    · simp [hu]
  refine ⟨⟨fun u v huv ↦ by obtain ⟨hu, hv, hm⟩ := (hsome u v).mp huv; exact
      ⟨(hs u).mpr hu, (hs v).mpr hv, (hm₀.1 _ _ hm).2.2⟩,
    fun u v huv ↦ by obtain ⟨hu, hv, hm⟩ := (hsome u v).mp huv; exact
      (hsome v u).mpr ⟨hv, hu, hm₀.2 _ _ hm⟩⟩, ?_⟩
  have hmap : (univ.filter fun x : s ↦ (m₀ x).isSome).map (Function.Embedding.subtype _) =
      S.filter fun u ↦ (liftMatch m₀ u).isSome := by
    ext u; simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype, hs]
    exact ⟨fun ⟨⟨w, hw⟩, hms, hwu⟩ ↦ by subst hwu; simp [liftMatch, hw, hms],
      fun ⟨hu, hms⟩ ↦ ⟨⟨u, hu⟩, by simpa [liftMatch, hu] using hms, rfl⟩⟩
  rw [matchedOn_def, matchedOn_def, ← hmap, card_map]

private def restrictMatch {s : Set V} (hs : ∀ x, x ∈ S ↔ x ∈ s) {m : V → Option V}
    (hm : G.IsMatchOn S m) (x : s) : Option s :=
  match h : m x.1 with | none => none | some y => some ⟨y, (hs y).mp (hm.1 x.1 y h).2.1⟩

private lemma isMatchOn_restrict {s : Set V} [Fintype s] (hs : ∀ x, x ∈ S ↔ x ∈ s)
    {m : V → Option V} (hm : G.IsMatchOn S m) :
    (G.induce s).IsMatchOn univ (restrictMatch hs hm) ∧
      matchedOn univ (restrictMatch hs hm) = matchedOn S m := by
  have hsome : ∀ x y : s, restrictMatch hs hm x = some y ↔ m x.1 = some y.1 := fun x y ↦ by
    dsimp only [restrictMatch]; split
    · next h => simp [h]
    · next z h => simp only [Option.some.injEq, Subtype.ext_iff]; exact
        ⟨(· ▸ h), fun hxy ↦ Option.some.inj (h.symm.trans hxy)⟩
  have hm₀ : (G.induce s).IsMatchOn univ (restrictMatch hs hm) :=
    ⟨fun x y hxy ↦ ⟨mem_univ x, mem_univ y, (hm.1 x.1 y.1 ((hsome x y).mp hxy)).2.2⟩,
      fun x y hxy ↦ (hsome y x).mpr (hm.2 x.1 y.1 ((hsome x y).mp hxy))⟩
  have hlr : liftMatch (restrictMatch hs hm) = m := funext fun u ↦ by
    classical simp only [liftMatch, restrictMatch]; split_ifs with hu
    · split <;> simp_all
    · exact (isMatchOn_none_of_notMem hm (mt (hs u).mp hu)).symm
  exact ⟨hm₀, (hlr ▸ (isMatchOn_lift hs hm₀).2).symm⟩

private lemma maxMatchedOn_induce_s {s : Set V} [Fintype s] (hs : ∀ x, x ∈ S ↔ x ∈ s) :
    (G.induce s).maxMatchedOn univ = G.maxMatchedOn S := le_antisymm
  (by obtain ⟨m₀, hm₀, hmax₀⟩ := (G.induce s).exists_isMatchOn_maxMatchedOn univ; exact hmax₀ ▸
      (isMatchOn_lift hs hm₀).2 ▸ matchedOn_le_maxMatchedOn (isMatchOn_lift hs hm₀).1)
  (by obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn S; exact hmax ▸
      (isMatchOn_restrict hs hm).2 ▸ matchedOn_le_maxMatchedOn (isMatchOn_restrict hs hm).1)

end MatchBridges

theorem maxMatchedOn_univ_eq_two_mul_maxMatchingSize [Fintype V] (G : SimpleGraph V) :
    G.maxMatchedOn univ = 2 * G.maxMatchingSize := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn univ
    rw [← hmax, matchedOn_eq_two_mul_card_matchingSetOfMatchOn hm]
    exact Nat.mul_le_mul_left 2 (isMatchingSet_matchingSetOfMatchOn hm).card_le_maxMatchingSize
  · obtain ⟨M, hM, hcard⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
    obtain ⟨hm, hmcard⟩ := isMatchOn_matchOnOfMatchingSet hM (subset_univ _)
    exact hcard ▸ hmcard ▸ matchedOn_le_maxMatchedOn hm

theorem maxMatchedOn_induce_univ (G : SimpleGraph V) (S : Finset V) :
    (G.induce (S : Set V)).maxMatchedOn univ = G.maxMatchedOn S :=
  maxMatchedOn_induce_s fun _ ↦ Iff.rfl
theorem maxMatchedOn_eq_two_mul_maxMatchingSize_induce (G : SimpleGraph V) (S : Finset V) :
    G.maxMatchedOn S = 2 * (G.induce (S : Set V)).maxMatchingSize := by
  rw [← maxMatchedOn_induce_univ, maxMatchedOn_univ_eq_two_mul_maxMatchingSize]
theorem maxMatchingSize_induce_mul_two (G : SimpleGraph V) (S : Finset V) :
    (G.induce (S : Set V)).maxMatchingSize * 2 = G.maxMatchedOn S := by
  rw [mul_comm, maxMatchedOn_eq_two_mul_maxMatchingSize_induce]

theorem mem_gallaiEdmondsD_univ_iff_exists_isMatchingSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} : v ∈ G.gallaiEdmondsD univ ↔ ∃ M : Finset (Sym2 V),
      G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = G.maxMatchingSize ∧
        v ∉ edgeMatchingVerts M := by
  rw [mem_gallaiEdmondsD]
  simp only [mem_univ, true_and, maxMatchedOn_univ_eq_two_mul_maxMatchingSize]
  refine ⟨fun ⟨m, hm, hmax, hmv⟩ ↦ ⟨matchingSetOfMatchOn univ m,
    isMatchingSet_matchingSetOfMatchOn hm, ?_, ?_⟩, fun ⟨M, hM, hcard, hv⟩ ↦ ?_⟩
  · have := matchedOn_eq_two_mul_card_matchingSetOfMatchOn hm; omega
  · rw [edgeMatchingVerts_matchingSetOfMatchOn hm]; simp [hmv]
  · obtain ⟨hm, hmcard⟩ := isMatchOn_matchOnOfMatchingSet hM (subset_univ _)
    exact ⟨matchOnOfMatchingSet M, hm, by omega, (matchOnOfMatchingSet_eq_none_iff hM).mpr hv⟩

/-! ### 2. Full-Graph & Subset-Parametric GE Decomposition and Isolated-Vertex Invariance -/

/-- Residual set `C(G, S) = S \ (D ∪ A)` of the Gallai–Edmonds decomposition on `S`. -/
noncomputable def gallaiEdmondsC (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical exact S \ (G.gallaiEdmondsD S ∪ G.gallaiEdmondsA S)

@[simp, grind =] theorem mem_gallaiEdmondsC {G : SimpleGraph V} {S : Finset V} {v : V} :
    v ∈ gallaiEdmondsC G S ↔ v ∈ S ∧ v ∉ G.gallaiEdmondsD S ∧ v ∉ G.gallaiEdmondsA S := by
  classical simp [gallaiEdmondsC, not_or, and_assoc]

section SubsetGE
variable (G : SimpleGraph V) (S : Finset V)

theorem gallaiEdmondsC_def [DecidableEq V] :
    gallaiEdmondsC G S = S \ (G.gallaiEdmondsD S ∪ G.gallaiEdmondsA S) := by
  ext v; classical simp [gallaiEdmondsC]
theorem gallaiEdmondsC_subset : gallaiEdmondsC G S ⊆ S := fun _ hv ↦ (mem_gallaiEdmondsC.mp hv).1
theorem disjoint_gallaiEdmondsC_gallaiEdmondsD :
    Disjoint (gallaiEdmondsC G S) (G.gallaiEdmondsD S) :=
  disjoint_left.mpr fun _ hvC hvD ↦ (mem_gallaiEdmondsC.mp hvC).2.1 hvD
theorem disjoint_gallaiEdmondsC_gallaiEdmondsA :
    Disjoint (gallaiEdmondsC G S) (G.gallaiEdmondsA S) :=
  disjoint_left.mpr fun _ hvC hvA ↦ (mem_gallaiEdmondsC.mp hvC).2.2 hvA
theorem gallaiEdmondsC_union_A_union_D [DecidableEq V] :
    gallaiEdmondsC G S ∪ G.gallaiEdmondsA S ∪ G.gallaiEdmondsD S = S := by
  ext v; simp only [mem_union, mem_gallaiEdmondsC]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim And.left fun hv ↦ G.gallaiEdmondsA_subset S hv)
    fun hv ↦ G.gallaiEdmondsD_subset S hv, fun hvS ↦
    if hvD : v ∈ G.gallaiEdmondsD S then Or.inr hvD
    else if hvA : v ∈ G.gallaiEdmondsA S then Or.inl (Or.inr hvA)
    else Or.inl (Or.inl ⟨hvS, hvD, hvA⟩)⟩
theorem card_gallaiEdmondsC_add_A_add_D :
    (gallaiEdmondsC G S).card + (G.gallaiEdmondsA S).card +
      (G.gallaiEdmondsD S).card = S.card := by
  classical
  rw [← card_union_of_disjoint (disjoint_gallaiEdmondsC_gallaiEdmondsA G S),
    ← card_union_of_disjoint (disjoint_union_left.mpr ⟨disjoint_gallaiEdmondsC_gallaiEdmondsD G S,
      (G.disjoint_gallaiEdmondsD_gallaiEdmondsA S).symm⟩), gallaiEdmondsC_union_A_union_D]

end SubsetGE

theorem not_adj_of_mem_gallaiEdmondsC_of_mem_gallaiEdmondsD {G : SimpleGraph V} {S : Finset V}
    {u v : V} (hu : u ∈ gallaiEdmondsC G S) (hv : v ∈ G.gallaiEdmondsD S) : ¬ G.Adj u v :=
  fun hadj ↦ (mem_gallaiEdmondsC.mp hu).2.2
    (mem_gallaiEdmondsA.mpr ⟨(mem_gallaiEdmondsC.mp hu).1, (mem_gallaiEdmondsC.mp hu).2.1,
      v, hv, hadj.symm⟩)

private lemma mem_comps_closed {G : SimpleGraph V} {S K : Finset V} :
    K ∈ G.gallaiEdmondsComps S ↔ K.Nonempty ∧ K ⊆ G.gallaiEdmondsD S ∧
      (G.induce (K : Set V)).Connected ∧
      ∀ u ∈ K, ∀ v ∈ G.gallaiEdmondsD S, G.Adj u v → v ∈ K := by
  classical
  obtain ⟨hbasic, hclosed, _, hun⟩ := G.gallaiEdmondsComps_props S
  refine ⟨fun hK ↦ ⟨(hbasic K hK).1, (hbasic K hK).2.1, (hbasic K hK).2.2, hclosed K hK⟩, ?_⟩
  rintro ⟨⟨u, huK⟩, hKD, hconn, hKcl⟩; obtain ⟨K', hK', huK'⟩ := mem_biUnion.mp (hun ▸ hKD huK)
  have hsub : ∀ {A B : Finset V}, A ⊆ G.gallaiEdmondsD S → (G.induce (A : Set V)).Connected →
      (∀ x ∈ B, ∀ y ∈ G.gallaiEdmondsD S, G.Adj x y → y ∈ B) → u ∈ A → u ∈ B → A ⊆ B := by
    intro A B hAD hcA hBcl huA huB v hvA; obtain ⟨p⟩ := hcA ⟨u, huA⟩ ⟨v, hvA⟩
    have hw : ∀ {a b : ↥(A : Set V)}, (G.induce (A : Set V)).Walk a b → a.1 ∈ B → b.1 ∈ B := by
      intro a b q; induction q with
      | nil => exact id
      | @cons a b _ hab _ ih => exact fun haB ↦ ih (hBcl a.1 haB b.1 (hAD b.2) hab)
    exact hw p huB
  exact Subset.antisymm (hsub hKD hconn (hclosed K' hK') huK huK')
    (hsub (hbasic K' hK').2.1 (hbasic K' hK').2.2 hKcl huK' huK) ▸ hK'

section FullGE
variable [Fintype V]

/-- Full-graph inessential vertex set $D$ of $\mathsf{GE}(G) = (C, A, D)$. -/
noncomputable def geD (G : SimpleGraph V) : Finset V := G.gallaiEdmondsD univ
/-- Full-graph neighbourhood set $A$ of $\mathsf{GE}(G) = (C, A, D)$. -/
noncomputable def geA (G : SimpleGraph V) : Finset V := G.gallaiEdmondsA univ
/-- Full-graph residual set $C = V \setminus (D \cup A)$ of $\mathsf{GE}(G) = (C, A, D)$. -/
noncomputable def geC (G : SimpleGraph V) : Finset V := gallaiEdmondsC G univ
/-- Connected components of $G[D]$ for a finite graph $G$. -/
noncomputable def geComps (G : SimpleGraph V) : Finset (Finset V) := G.gallaiEdmondsComps univ

section FullGEDefs
variable (G : SimpleGraph V)
theorem geD_def : geD G = G.gallaiEdmondsD univ := by rw [geD]
theorem geA_def : geA G = G.gallaiEdmondsA univ := by rw [geA]
theorem geC_def : geC G = gallaiEdmondsC G univ := by rw [geC]
theorem geComps_def : geComps G = G.gallaiEdmondsComps univ := by rw [geComps]
theorem disjoint_geC_geD : Disjoint (geC G) (geD G) := disjoint_gallaiEdmondsC_gallaiEdmondsD G _
theorem disjoint_geC_geA : Disjoint (geC G) (geA G) := disjoint_gallaiEdmondsC_gallaiEdmondsA G _
theorem disjoint_geD_geA : Disjoint (geD G) (geA G) := G.disjoint_gallaiEdmondsD_gallaiEdmondsA _
theorem geC_union_geA_union_geD [DecidableEq V] : geC G ∪ geA G ∪ geD G = univ :=
  gallaiEdmondsC_union_A_union_D G univ
theorem card_geC_add_geA_add_geD :
    (geC G).card + (geA G).card + (geD G).card = Fintype.card V := by
  rw [geC_def, geA_def, geD_def, card_gallaiEdmondsC_add_A_add_D, card_univ]
theorem geComps_props [DecidableEq V] :
    (∀ K ∈ geComps G, K.Nonempty ∧ K ⊆ geD G ∧ (G.induce (K : Set V)).Connected) ∧
      (∀ K ∈ geComps G, ∀ u ∈ K, ∀ v ∈ geD G, G.Adj u v → v ∈ K) ∧
      (geComps G : Set (Finset V)).PairwiseDisjoint id ∧ (geComps G).biUnion id = geD G :=
  G.gallaiEdmondsComps_props univ
end FullGEDefs

@[simp, grind =] theorem mem_geD {G : SimpleGraph V} {v : V} : v ∈ geD G ↔
    ∃ m, G.IsMatchOn univ m ∧ matchedOn univ m = G.maxMatchedOn univ ∧ m v = none := by
  simp [geD_def]
theorem mem_geD_iff_exists_isMatchingSet [DecidableEq V] {G : SimpleGraph V} {v : V} :
    v ∈ geD G ↔ ∃ M : Finset (Sym2 V), G.IsMatchingSet (M : Set (Sym2 V)) ∧
      M.card = G.maxMatchingSize ∧ v ∉ edgeMatchingVerts M :=
  mem_gallaiEdmondsD_univ_iff_exists_isMatchingSet
@[simp, grind =] theorem mem_geA {G : SimpleGraph V} {v : V} :
    v ∈ geA G ↔ v ∉ geD G ∧ ∃ u ∈ geD G, G.Adj u v := by simp [geA_def, geD_def]
@[simp, grind =] theorem mem_geC {G : SimpleGraph V} {v : V} :
    v ∈ geC G ↔ v ∉ geD G ∧ v ∉ geA G := by simp [geC_def, geD_def, geA_def]
@[simp, grind =] theorem mem_geComps {G : SimpleGraph V} {K : Finset V} :
    K ∈ geComps G ↔ ∃ u ∈ geD G, ∀ v, v ∈ K ↔ ∃ (hu : u ∈ geD G) (hv : v ∈ geD G),
      (G.induce (geD G : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := mem_gallaiEdmondsComps_iff
theorem not_adj_of_mem_geC_of_mem_geD {G : SimpleGraph V} {u v : V}
    (hu : u ∈ geC G) (hv : v ∈ geD G) : ¬ G.Adj u v :=
  not_adj_of_mem_gallaiEdmondsC_of_mem_gallaiEdmondsD hu hv

end FullGE

private def induceMapIso (G : SimpleGraph V) {s : Set V} {K₀ : Finset s} {K : Finset V}
    (hKs : ∀ v ∈ K, v ∈ s) (hiff : ∀ x : s, x ∈ K₀ ↔ x.1 ∈ K) :
    (G.induce s).induce (K₀ : Set s) ≃g G.induce (K : Set V) where
  toEquiv := { toFun := fun x ↦ ⟨x.1.1, (hiff x.1).mp x.2⟩
               invFun := fun y ↦ ⟨⟨y.1, hKs y.1 y.2⟩, (hiff ⟨y.1, hKs y.1 y.2⟩).mpr y.2⟩
               left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl

private lemma induce_set_bridges {G : SimpleGraph V} {S : Finset V} {s : Set V} [Fintype s]
    (hs : ∀ x, x ∈ S ↔ x ∈ s) :
    (geD (G.induce s)).map (Function.Embedding.subtype _) = G.gallaiEdmondsD S ∧
      (geA (G.induce s)).map (Function.Embedding.subtype _) = G.gallaiEdmondsA S ∧
      (geC (G.induce s)).map (Function.Embedding.subtype _) = gallaiEdmondsC G S ∧
      ∀ [DecidableEq V],
        (geComps (G.induce s)).image (Finset.map (Function.Embedding.subtype _)) =
          G.gallaiEdmondsComps S := by
  let emb := Function.Embedding.subtype (· ∈ s)
  have hD : ∀ x : s, x ∈ geD (G.induce s) ↔ x.1 ∈ G.gallaiEdmondsD S := fun x ↦ by
    rw [mem_geD, mem_gallaiEdmondsD, maxMatchedOn_induce_s hs]
    refine ⟨fun ⟨m₀, hm₀, hmax₀, hmx⟩ ↦ ⟨(hs x.1).mpr x.2, liftMatch m₀,
      (isMatchOn_lift hs hm₀).1, (isMatchOn_lift hs hm₀).2.trans hmax₀,
      by classical simp [liftMatch, x.2, hmx]⟩,
      fun ⟨_, m, hm, hmax, hmx⟩ ↦ ⟨restrictMatch hs hm, (isMatchOn_restrict hs hm).1,
        (isMatchOn_restrict hs hm).2.trans hmax, ?_⟩⟩
    dsimp only [restrictMatch]; split
    · rfl
    · next _ h => rw [hmx] at h; cases h
  have hA : ∀ x : s, x ∈ geA (G.induce s) ↔ x.1 ∈ G.gallaiEdmondsA S := fun x ↦ by
    rw [mem_geA, mem_gallaiEdmondsA]; simp only [hD, induce_adj, Subtype.exists]
    exact ⟨fun ⟨hxD, u, _, huD, hadj⟩ ↦ ⟨(hs x.1).mpr x.2, hxD, u, huD, hadj⟩,
      fun ⟨_, hxD, u, huD, hadj⟩ ↦ ⟨hxD, u, (hs u).mp (G.gallaiEdmondsD_subset S huD), huD, hadj⟩⟩
  have hC : ∀ x : s, x ∈ geC (G.induce s) ↔ x.1 ∈ gallaiEdmondsC G S := fun x ↦ by
    rw [mem_geC, mem_gallaiEdmondsC, hD, hA]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hs x.1).mpr x.2, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
  have mk_eq : ∀ (F₁ : Finset s) (F₂ : Finset V), F₂ ⊆ S → (∀ x : s, x ∈ F₁ ↔ x.1 ∈ F₂) →
      F₁.map emb = F₂ := fun F₁ F₂ hF₂ hiff ↦ ext fun v ↦ by
    simp only [emb, mem_map, Function.Embedding.coe_subtype, hiff]
    exact ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ hx, fun hv ↦ ⟨⟨v, (hs v).mp (hF₂ hv)⟩, hv, rfl⟩⟩
  refine ⟨mk_eq _ _ (G.gallaiEdmondsD_subset S) hD, mk_eq _ _ (G.gallaiEdmondsA_subset S) hA,
    mk_eq _ _ (gallaiEdmondsC_subset G S) hC, fun [_] ↦ ext fun K ↦ ?_⟩
  rw [mem_image, mem_comps_closed]; constructor
  · rintro ⟨K₀, hK₀, rfl⟩; obtain ⟨hne₀, hsub₀, hconn₀, hcl₀⟩ := mem_comps_closed.mp hK₀
    have hKD : K₀.map emb ⊆ G.gallaiEdmondsD S := fun v hv ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hv; exact (hD x).mp (hsub₀ hx)
    have hKs : ∀ v ∈ K₀.map emb, v ∈ s :=
      fun v hv ↦ (hs v).mp (G.gallaiEdmondsD_subset S (hKD hv))
    refine ⟨hne₀.map, hKD, (induceMapIso G hKs (by simp [emb])).connected_iff.mp hconn₀,
      fun u hu v hvD hadj ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hu
    exact mem_map.mpr ⟨_, hcl₀ x hx ⟨v, (hs v).mp (G.gallaiEdmondsD_subset S hvD)⟩
      ((hD _).mpr hvD) hadj, rfl⟩
  · rintro ⟨⟨v₀, hv₀⟩, hsub, hconn, hcl⟩
    have hKs : ∀ v ∈ K, v ∈ s := fun v hv ↦ (hs v).mp (G.gallaiEdmondsD_subset S (hsub hv))
    let K₀ : Finset s := univ.filter (·.1 ∈ K)
    refine ⟨K₀, ?_, mk_eq K₀ K (hsub.trans (G.gallaiEdmondsD_subset S)) (by simp [K₀])⟩
    rw [geComps_def, mem_comps_closed, ← geD_def]
    exact ⟨⟨⟨v₀, hKs v₀ hv₀⟩, by simp [K₀, hv₀]⟩,
      fun x hx ↦ (hD x).mpr (hsub (mem_filter.mp hx).2),
      (induceMapIso G hKs (by simp [K₀])).symm.connected_iff.mp hconn,
      fun x hx y hyD hadj ↦ mem_filter.mpr ⟨mem_univ _,
        hcl x.1 (mem_filter.mp hx).2 y.1 ((hD y).mp hyD) hadj⟩⟩

section InduceBridges
variable (G : SimpleGraph V) (S : Finset V)
theorem map_geD_induce :
    (geD (G.induce (S : Set V))).map (Function.Embedding.subtype _) = G.gallaiEdmondsD S :=
  (induce_set_bridges fun _ ↦ Iff.rfl).1
theorem map_geA_induce :
    (geA (G.induce (S : Set V))).map (Function.Embedding.subtype _) = G.gallaiEdmondsA S :=
  (induce_set_bridges fun _ ↦ Iff.rfl).2.1
theorem map_geC_induce :
    (geC (G.induce (S : Set V))).map (Function.Embedding.subtype _) = gallaiEdmondsC G S :=
  (induce_set_bridges fun _ ↦ Iff.rfl).2.2.1
theorem image_map_geComps_induce [DecidableEq V] :
    (geComps (G.induce (S : Set V))).image (Finset.map (Function.Embedding.subtype _)) =
      G.gallaiEdmondsComps S := (induce_set_bridges fun _ ↦ Iff.rfl).2.2.2
theorem card_geComps_induce :
    (geComps (G.induce (S : Set V))).card = (G.gallaiEdmondsComps S).card := by
  classical
  rw [← image_map_geComps_induce G S,
    card_image_of_injective _ (Finset.map_injective (Function.Embedding.subtype _))]
end InduceBridges

section IsolatedOutside
variable [Fintype V] {G : SimpleGraph V} {S : Finset V}

private lemma isMatchOn_univ_iff_adj (hiso : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ S ∧ v ∈ S)
    {m : V → Option V} : G.IsMatchOn univ m ↔ G.IsMatchOn S m :=
  ⟨fun hm ↦ ⟨fun u v h ↦ ⟨(hiso (hm.1 u v h).2.2).1, (hiso (hm.1 u v h).2.2).2,
    (hm.1 u v h).2.2⟩, hm.2⟩, fun hm ↦ isMatchOn_mono hm (subset_univ S)⟩

theorem maxMatchedOn_univ_eq_of_adj_mem (hiso : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ S ∧ v ∈ S) :
    G.maxMatchedOn univ = G.maxMatchedOn S := le_antisymm
  (by obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn univ
      have hmS := (isMatchOn_univ_iff_adj hiso).mp hm
      exact hmax ▸ (matchedOn_eq_of_isMatchOn hmS (subset_univ S)).symm ▸
        matchedOn_le_maxMatchedOn hmS)
  (by obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn S
      exact hmax ▸ matchedOn_eq_of_isMatchOn hm (subset_univ S) ▸
        matchedOn_le_maxMatchedOn (isMatchOn_mono hm (subset_univ S)))

theorem two_mul_maxMatchingSize_eq_maxMatchedOn_of_adj_mem
    (hiso : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ S ∧ v ∈ S) :
    2 * G.maxMatchingSize = G.maxMatchedOn S := by
  rw [← maxMatchedOn_univ_eq_two_mul_maxMatchingSize, maxMatchedOn_univ_eq_of_adj_mem hiso]

theorem maxMatchingSize_eq_induce_of_adj_mem (hiso : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ S ∧ v ∈ S) :
    G.maxMatchingSize = (G.induce (S : Set V)).maxMatchingSize := by
  have := two_mul_maxMatchingSize_eq_maxMatchedOn_of_adj_mem hiso
  have := maxMatchedOn_eq_two_mul_maxMatchingSize_induce G S; omega

theorem geD_eq_of_adj_mem [DecidableEq V] (hiso : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ S ∧ v ∈ S) :
    geD G = G.gallaiEdmondsD S ∪ (univ \ S) := by
  ext v; simp only [mem_geD, mem_union, mem_gallaiEdmondsD, mem_sdiff, mem_univ, true_and,
    maxMatchedOn_univ_eq_of_adj_mem hiso, isMatchOn_univ_iff_adj hiso]
  refine ⟨fun ⟨m, hmS, hmax, hmv⟩ ↦ if hvS : v ∈ S then Or.inl ⟨hvS, m, hmS,
    (matchedOn_eq_of_isMatchOn hmS (subset_univ S)).trans hmax, hmv⟩ else Or.inr hvS, ?_⟩
  rintro (⟨_, m, hmS, hmax, hmv⟩ | hvNotS)
  · exact ⟨m, hmS, (matchedOn_eq_of_isMatchOn hmS (subset_univ S)).symm.trans hmax, hmv⟩
  · obtain ⟨m, hmS, hmax⟩ := G.exists_isMatchOn_maxMatchedOn S
    exact ⟨m, hmS, (matchedOn_eq_of_isMatchOn hmS (subset_univ S)).symm.trans hmax,
      isMatchOn_none_of_notMem hmS hvNotS⟩

theorem geA_eq_of_adj_mem (hiso : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ S ∧ v ∈ S) :
    geA G = G.gallaiEdmondsA S := by
  classical
  ext v; simp only [mem_geA, geD_eq_of_adj_mem hiso, mem_union, mem_sdiff, mem_univ, true_and,
    not_or, not_not, mem_gallaiEdmondsA]
  exact ⟨fun ⟨⟨hvD, hvS⟩, u, h, hadj⟩ ↦ ⟨hvS, hvD, u, h.resolve_right (fun hn ↦ hn (hiso hadj).1),
    hadj⟩, fun ⟨hvS, hvD, u, huD, hadj⟩ ↦ ⟨⟨hvD, hvS⟩, u, Or.inl huD, hadj⟩⟩

theorem geC_eq_of_adj_mem (hiso : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ S ∧ v ∈ S) :
    geC G = gallaiEdmondsC G S := by
  classical
  ext v; simp only [mem_geC, geD_eq_of_adj_mem hiso, geA_eq_of_adj_mem hiso, mem_union,
    mem_sdiff, mem_univ, true_and, not_or, not_not, mem_gallaiEdmondsC]; tauto

theorem geComps_eq_of_adj_mem [DecidableEq V] (hiso : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ S ∧ v ∈ S) :
    geComps G = G.gallaiEdmondsComps S ∪ (univ \ S).image (fun v ↦ ({v} : Finset V)) := by
  ext K; rw [geComps_def, mem_comps_closed, ← geD_def, mem_union, mem_comps_closed, mem_image]
  constructor
  · rintro ⟨⟨u, huK⟩, hKD, hconn, hcl⟩; by_cases huS : u ∈ S
    · refine Or.inl ⟨⟨u, huK⟩, fun w hwK ↦ ?_, hconn, fun x hx y hyD hadj ↦
        hcl x hx y (by rw [geD_eq_of_adj_mem hiso]; exact mem_union_left _ hyD) hadj⟩
      have hwD := hKD hwK; rw [geD_eq_of_adj_mem hiso, mem_union, mem_sdiff] at hwD
      refine hwD.resolve_right fun ⟨_, hwNotS⟩ ↦ ?_
      obtain ⟨p⟩ := (hconn ⟨u, huK⟩ ⟨w, hwK⟩).symm
      cases p with | nil => exact hwNotS huS | cons hab _ => exact hwNotS (hiso hab).1
    · refine Or.inr ⟨u, mem_sdiff.mpr ⟨mem_univ u, huS⟩, ext fun w ↦ ?_⟩
      simp only [mem_singleton]; refine ⟨(· ▸ huK), fun hwK ↦ ?_⟩
      obtain ⟨p⟩ := hconn ⟨u, huK⟩ ⟨w, hwK⟩
      cases p with | nil => rfl | cons hab _ => exact (huS (hiso hab).1).elim
  · rintro (⟨hne, hKD, hconn, hcl⟩ | ⟨u, hu, rfl⟩)
    · refine ⟨hne, hKD.trans (by rw [geD_eq_of_adj_mem hiso]; exact subset_union_left), hconn,
        fun x hx y hy hadj ↦ hcl x hx y ?_ hadj⟩
      rw [geD_eq_of_adj_mem hiso, mem_union, mem_sdiff] at hy
      exact hy.resolve_right fun h ↦ h.2 (hiso hadj).2
    · obtain ⟨_, huNotS⟩ := mem_sdiff.mp hu
      refine ⟨⟨u, mem_singleton_self u⟩, fun w hw ↦ ?_,
        (connected_iff_exists_forall_reachable _).mpr ⟨⟨u, mem_singleton_self u⟩,
          fun ⟨w, hw⟩ ↦ by cases mem_singleton.mp hw; exact .refl _⟩,
        fun x hx _ _ hadj ↦ (huNotS (hiso (mem_singleton.mp hx ▸ hadj)).1).elim⟩
      rw [mem_singleton.mp hw, geD_eq_of_adj_mem hiso]; exact mem_union_right _ hu

theorem filter_card_ge_two_geComps_eq_of_adj_mem (hiso : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ S ∧ v ∈ S) :
    (geComps G).filter (fun K ↦ 2 ≤ K.card) =
      (G.gallaiEdmondsComps S).filter (fun K ↦ 2 ≤ K.card) := by
  classical
  ext K; simp only [mem_filter, geComps_eq_of_adj_mem hiso, mem_union, mem_image]
  refine ⟨fun ⟨h, h2⟩ ↦ ⟨h.resolve_right ?_, h2⟩, fun ⟨h, h2⟩ ↦ ⟨Or.inl h, h2⟩⟩
  rintro ⟨v, -, rfl⟩; simp at h2

end IsolatedOutside

/-! ### 3. Theorem 2.1 — Gallai–Edmonds Structure Theorem (`\label{thm:GE}`) -/

theorem isFactorCritical_induce_of_mem_gallaiEdmondsComps {G : SimpleGraph V} {S K : Finset V}
    (hK : K ∈ G.gallaiEdmondsComps S) : (G.induce (K : Set V)).IsFactorCritical := by
  classical
  obtain ⟨hbasic, -, -, -⟩ := G.gallaiEdmondsComps_props S; intro ⟨v, hvK⟩
  obtain ⟨_, m, hm, hmax, hmv⟩ := mem_gallaiEdmondsD.mp ((hbasic K hK).2.1 hvK)
  obtain ⟨x₀, _, hx₀_uniq⟩ := (G.gallai_edmonds_tightness hm hmax).2 K hK
  have hv_eq : x₀ = v := (hx₀_uniq v ⟨hvK, Or.inl hmv⟩).symm; subst hv_eq
  refine ⟨{ verts := Set.univ, Adj := fun a b ↦ m a.1.1 = some b.1.1
            adj_sub := fun hab ↦ (hm.1 _ _ hab).2.2, edge_vert := fun _ ↦ Set.mem_univ _
            symm := ⟨fun _ _ hab ↦ hm.2 _ _ hab⟩ }, fun a _ ↦ ?_, fun a ↦ Set.mem_univ a⟩
  have ha_ne : a.1.1 ≠ x₀ := fun h ↦ a.2 (Subtype.ext h)
  have hnot : ¬ (m a.1.1 = none ∨ ∃ y, m a.1.1 = some y ∧ y ∉ K) :=
    fun hc ↦ ha_ne (hx₀_uniq a.1.1 ⟨a.1.2, hc⟩)
  push Not at hnot; obtain ⟨y, hay⟩ := Option.ne_none_iff_exists'.mp hnot.1
  have hyx : y ≠ x₀ := fun h ↦ by have := hm.2 a.1.1 y hay; rw [h, hmv] at this; cases this
  exact ⟨⟨⟨y, hnot.2 y hay⟩, fun h ↦ hyx (congrArg Subtype.val h)⟩, hay, fun z haz ↦ Subtype.ext
    (Subtype.ext (Option.some.inj ((show m a.1.1 = some z.1.1 from haz).symm.trans hay)))⟩

theorem card_gallaiEdmondsA_le_card_gallaiEdmondsComps (G : SimpleGraph V) (S : Finset V) :
    (G.gallaiEdmondsA S).card ≤ (G.gallaiEdmondsComps S).card := by
  have := (G.gallai_edmonds_structure S).2; have := G.maxMatchedOn_le_card S; omega

section StructureThm
variable [Fintype V]

theorem isFactorCritical_induce_of_mem_geComps {G : SimpleGraph V} {K : Finset V}
    (hK : K ∈ geComps G) : (G.induce (K : Set V)).IsFactorCritical :=
  isFactorCritical_induce_of_mem_gallaiEdmondsComps hK
theorem odd_card_of_mem_geComps {G : SimpleGraph V} {K : Finset V} (hK : K ∈ geComps G) :
    Odd K.card := (G.gallai_edmonds_structure univ).1 K hK
theorem card_geA_le_card_geComps (G : SimpleGraph V) : (geA G).card ≤ (geComps G).card :=
  card_gallaiEdmondsA_le_card_gallaiEdmondsComps G univ
theorem card_add_card_geA_eq (G : SimpleGraph V) :
    Fintype.card V + (geA G).card = 2 * G.maxMatchingSize + (geComps G).card := by
  have h := (G.gallai_edmonds_structure univ).2
  rwa [card_univ, ← geA_def, ← geComps_def, maxMatchedOn_univ_eq_two_mul_maxMatchingSize] at h
theorem card_sub_two_mul_maxMatchingSize_eq (G : SimpleGraph V) :
    Fintype.card V - 2 * G.maxMatchingSize = (geComps G).card - (geA G).card := by
  have := card_add_card_geA_eq G; have := G.two_mul_maxMatchingSize_le_card; omega

/-- **Theorem 2.1 (Gallai–Edmonds Structure)** (`\label{thm:GE}`, `monomatch.tex:749-757`). -/
theorem thm_gallai_edmonds [DecidableEq V] (G : SimpleGraph V) :
    (∀ K ∈ geComps G, (G.induce (K : Set V)).IsFactorCritical ∧ Odd K.card) ∧
      (∀ M : Finset (Sym2 V), G.IsMatchingSet (M : Set (Sym2 V)) → M.card = G.maxMatchingSize →
        edgeMatchingVerts (M.filter fun e ↦ e.toFinset ⊆ geC G) = geC G ∧
        (∀ K ∈ geComps G, (M.filter fun e ↦ e.toFinset ⊆ K).card * 2 + 1 = K.card) ∧
        (∀ a ∈ geA G, ∃ v ∈ geD G, s(a, v) ∈ M) ∧
        (∀ a₁ ∈ geA G, ∀ a₂ ∈ geA G, ∀ K ∈ geComps G, ∀ v₁ ∈ K, ∀ v₂ ∈ K,
          s(a₁, v₁) ∈ M → s(a₂, v₂) ∈ M → a₁ = a₂) ∧
        (univ \ edgeMatchingVerts M).card = (geComps G).card - (geA G).card) ∧
      Fintype.card V - 2 * G.maxMatchingSize = (geComps G).card - (geA G).card := by
  refine ⟨fun _ hK ↦ ⟨isFactorCritical_induce_of_mem_geComps hK, odd_card_of_mem_geComps hK⟩,
    fun M hM hmax ↦ ?_, card_sub_two_mul_maxMatchingSize_eq G⟩
  obtain ⟨hm, hmcard⟩ := isMatchOn_matchOnOfMatchingSet hM (subset_univ _)
  obtain ⟨hA_to_D, huniq⟩ := G.gallai_edmonds_tightness hm
    (by rw [hmcard, hmax, maxMatchedOn_univ_eq_two_mul_maxMatchingSize])
  have hC_step : ∀ x y : V, s(x, y) ∈ M → x ∈ geC G → y ∈ geC G := fun x y hxy hxC ↦ by
    refine mem_geC.mpr ⟨fun hyD ↦ not_adj_of_mem_geC_of_mem_geD hxC hyD (hM.1 hxy), fun hyA ↦ ?_⟩
    obtain ⟨d, hdD, hyd⟩ := hA_to_D y hyA
    have hyx := (matchOnOfMatchingSet_eq_some_iff hM).mpr (Sym2.eq_swap ▸ hxy)
    exact (mem_geC.mp hxC).1 (Option.some.inj (hyx.symm.trans hyd) ▸ hdD)
  refine ⟨?_, fun K hK ↦ ?_, fun a ha ↦ ?_,
    fun a₁ ha₁ a₂ ha₂ K hK v₁ hv₁ v₂ hv₂ he₁ he₂ ↦ ?_, ?_⟩
  · ext u; simp only [mem_edgeMatchingVerts_iff, mem_filter]
    refine ⟨fun ⟨e, ⟨_, heC⟩, hue⟩ ↦ heC (Sym2.mem_toFinset.mpr hue), fun huC ↦ ?_⟩
    have huCov : u ∈ edgeMatchingVerts M := by_contra fun hnot ↦
      (mem_geC.mp huC).1 (mem_geD_iff_exists_isMatchingSet.mpr ⟨M, hM, hmax, hnot⟩)
    obtain ⟨e, heM, hue⟩ := mem_edgeMatchingVerts_iff.mp huCov
    refine ⟨e, ⟨heM, fun w hw ↦ ?_⟩, hue⟩; induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hue with rfl | rfl <;>
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw) with rfl | rfl
    · exact huC
    · exact hC_step _ _ heM huC
    · exact hC_step _ _ (Sym2.eq_swap ▸ heM) huC
    · exact huC
  · obtain ⟨_, _⟩ := odd_card_of_mem_geComps hK; obtain ⟨x₀, ⟨hx₀K, _⟩, hx₀uniq⟩ := huniq K hK
    set MK := M.filter fun e ↦ e.toFinset ⊆ K
    have hMK : G.IsMatchingSet (MK : Set (Sym2 V)) := hM.mono (coe_subset.mpr (filter_subset _ M))
    have hsub₁ : K.erase x₀ ⊆ edgeMatchingVerts MK := fun u hu ↦ by
      obtain ⟨hux, huK⟩ := mem_erase.mp hu
      have hnot : ¬ (matchOnOfMatchingSet M u = none ∨
          ∃ y, matchOnOfMatchingSet M u = some y ∧ y ∉ K) := fun hc ↦ hux (hx₀uniq u ⟨huK, hc⟩)
      push Not at hnot; obtain ⟨y, huy⟩ := Option.ne_none_iff_exists'.mp hnot.1
      refine mem_edgeMatchingVerts_iff.mpr ⟨s(u, y), mem_filter.mpr
        ⟨(matchOnOfMatchingSet_eq_some_iff hM).mp huy, fun w hw ↦ ?_⟩, Sym2.mem_mk_left u y⟩
      exact (Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw)).elim (· ▸ huK) (· ▸ hnot.2 y huy)
    have hsub₂ : edgeMatchingVerts MK ⊆ K := fun u hu ↦ by
      obtain ⟨e, he, hue⟩ := mem_edgeMatchingVerts_iff.mp hu
      exact (mem_filter.mp he).2 (Sym2.mem_toFinset.mpr hue)
    have := card_le_card hsub₁; have := card_le_card hsub₂
    have := hMK.card_edgeMatchingVerts; have := card_erase_add_one hx₀K; omega
  · obtain ⟨v, hvD, hav⟩ := hA_to_D a ha
    exact ⟨v, hvD, (matchOnOfMatchingSet_eq_some_iff hM).mp hav⟩
  · have hKsub := ((geComps_props G).1 K hK).2.1
    have ha₁ : a₁ ∉ K := fun h ↦ disjoint_left.mp (disjoint_geD_geA G) (hKsub h) ha₁
    have ha₂ : a₂ ∉ K := fun h ↦ disjoint_left.mp (disjoint_geD_geA G) (hKsub h) ha₂
    have hm₁ := (matchOnOfMatchingSet_eq_some_iff hM).mpr (Sym2.eq_swap ▸ he₁)
    have hm₂ := (matchOnOfMatchingSet_eq_some_iff hM).mpr (Sym2.eq_swap ▸ he₂)
    obtain ⟨x₀, -, hx₀uniq⟩ := huniq K hK
    have hv₁₂ : v₁ = v₂ := (hx₀uniq v₁ ⟨hv₁, Or.inr ⟨a₁, hm₁, ha₁⟩⟩).trans
      (hx₀uniq v₂ ⟨hv₂, Or.inr ⟨a₂, hm₂, ha₂⟩⟩).symm
    subst hv₁₂; exact Option.some.inj (hm₁.symm.trans hm₂)
  · have h1 := card_sdiff_add_card_eq_card (subset_univ (edgeMatchingVerts M))
    rw [card_univ, hM.card_edgeMatchingVerts, hmax] at h1
    rw [← card_sub_two_mul_maxMatchingSize_eq G]; omega

theorem even_card_geC (G : SimpleGraph V) : Even (geC G).card := by
  classical
  obtain ⟨M, hM, hmax⟩ := G.exists_isMatchingSet_card_eq_maxMatchingSize
  have hMC : G.IsMatchingSet ((M.filter fun e ↦ e.toFinset ⊆ geC G : Finset _) : Set (Sym2 V)) :=
    hM.mono (coe_subset.mpr (filter_subset _ M))
  rw [← ((thm_gallai_edmonds G).2.1 M hM hmax).1, hMC.card_edgeMatchingVerts]; exact ⟨_, by ring⟩

end StructureThm

/-! ### 4. Lemma 2.2 — Stability (`\label{lem:stab}`) -/

private lemma matchedOn_add_comps_le [DecidableEq V] {H : SimpleGraph V} {T D B : Finset V}
    {comps : Finset (Finset V)} {m : V → Option V} (hm : H.IsMatchOn T m) (hDT : D ⊆ T)
    (hdisj : (comps : Set (Finset V)).PairwiseDisjoint id) (hun : comps.biUnion id = D)
    (hodd : ∀ K ∈ comps, Odd K.card)
    (hclosed : ∀ K ∈ comps, ∀ u ∈ K, ∀ y ∈ T, H.Adj u y → y ∈ K ∨ y ∈ B) :
    matchedOn T m + comps.card ≤ T.card + B.card ∧
      (matchedOn T m + comps.card = T.card + B.card → ∀ x ∈ T, m x = none → x ∈ D) := by
  let outK (K : Finset V) := K.filter fun x ↦ ∃ y ∈ B, m x = some y
  have hcomp : ∀ K ∈ comps, (K.filter fun x ↦ (m x).isSome).card + 1 ≤
      K.card + (outK K).card := fun K hK ↦ by
    let mK (x : V) : Option V := if x ∈ K then (m x).filter (· ∈ K) else none
    have hsome : ∀ x y, mK x = some y ↔ x ∈ K ∧ y ∈ K ∧ m x = some y := fun x y ↦ by
      simp only [mK]; split_ifs with hx <;> cases hmx : m x <;> simp [hx, And.comm]
    have hmK : H.IsMatchOn K mK := ⟨fun x y h ↦ ⟨((hsome x y).mp h).1, ((hsome x y).mp h).2.1,
      (hm.1 x y ((hsome x y).mp h).2.2).2.2⟩, fun x y h ↦ (hsome y x).mpr
      ⟨((hsome x y).mp h).2.1, ((hsome x y).mp h).1, hm.2 x y ((hsome x y).mp h).2.2⟩⟩
    have hsub : (K.filter fun x ↦ (m x).isSome) ⊆
        (K.filter fun x ↦ (mK x).isSome) ∪ outK K := fun x hx ↦ by
      obtain ⟨hxK, hms⟩ := mem_filter.mp hx; obtain ⟨y, hxy⟩ := Option.isSome_iff_exists.mp hms
      exact (hclosed K hK x hxK y (hm.1 x y hxy).2.1 (hm.1 x y hxy).2.2).elim
        (fun hyK ↦ mem_union_left _ (mem_filter.mpr ⟨hxK, Option.isSome_iff_exists.mpr
          ⟨y, (hsome x y).mpr ⟨hxK, hyK, hxy⟩⟩⟩))
        fun hyB ↦ mem_union_right _ (mem_filter.mpr ⟨hxK, y, hyB, hxy⟩)
    obtain ⟨_, _⟩ := even_matchedOn hmK; obtain ⟨_, _⟩ := hodd K hK
    have := matchedOn_le_card K mK; rw [matchedOn_def] at *; have := card_le_card hsub
    have := card_union_le (K.filter fun x ↦ (mK x).isSome) (outK K); omega
  have hD_card : D.card = ∑ K ∈ comps, K.card := by rw [← hun, card_biUnion hdisj]; rfl
  have hD_filt : (D.filter fun x ↦ (m x).isSome).card =
      ∑ K ∈ comps, (K.filter fun x ↦ (m x).isSome).card := by
    conv_lhs => rw [← hun]
    rw [filter_biUnion, card_biUnion fun _ h₁ _ h₂ hne ↦
      disjoint_filter_filter (hdisj h₁ h₂ hne)]; rfl
  have hU : (comps.biUnion outK).card = ∑ K ∈ comps, (outK K).card :=
    card_biUnion fun _ h₁ _ h₂ hne ↦ disjoint_filter_filter (hdisj h₁ h₂ hne)
  have hout_le : ∑ K ∈ comps, (outK K).card ≤ B.card := by
    rw [← hU]; refine (card_le_card (t := B.image fun b ↦ (m b).getD b) fun x hx ↦ ?_).trans
      card_image_le
    obtain ⟨_, _, hxO⟩ := mem_biUnion.mp hx; obtain ⟨_, b, hbB, hxb⟩ := mem_filter.mp hxO
    exact mem_image.mpr ⟨b, hbB, by simp [hm.2 x b hxb]⟩
  have hstep : (∑ K ∈ comps, (K.filter fun x ↦ (m x).isSome).card) + comps.card ≤
      (∑ K ∈ comps, K.card) + ∑ K ∈ comps, (outK K).card := by
    rw [show comps.card = ∑ _K ∈ comps, 1 by simp, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum hcomp
  have hsplit : matchedOn T m = ((T \ D).filter fun z ↦ (m z).isSome).card +
      (D.filter fun z ↦ (m z).isSome).card := by
    conv_lhs => rw [matchedOn_def, ← sdiff_union_of_subset hDT]
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint)]
  have := card_sdiff_add_card_eq_card hDT; have := card_filter_le (T \ D) (fun z ↦ (m z).isSome)
  refine ⟨by omega, fun heq x hxT hmx ↦ by_contra fun hxNotD ↦ ?_⟩
  have hfeq : (T \ D).filter (fun z ↦ (m z).isSome) = T \ D :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hx : x ∈ (T \ D).filter (fun z ↦ (m z).isSome) := hfeq.symm ▸ mem_sdiff.mpr ⟨hxT, hxNotD⟩
  exact Option.not_isSome_iff_eq_none.mpr hmx (mem_filter.mp hx).2

section EraseA
variable [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {v : V}

private lemma erase_edge_matchOn {m : V → Option V} (hm : G.IsMatchOn S m) {w : V}
    (hvw : m v = some w) : ∃ m', G.IsMatchOn (S.erase v) m' ∧
      matchedOn (S.erase v) m' + 2 = matchedOn S m ∧ ∀ x, m x = none → m' x = none := by
  have hc1 := matchedOn_eq_two_mul_card_matchingSetOfMatchOn hm
  set M := matchingSetOfMatchOn S m; have hM := isMatchingSet_matchingSetOfMatchOn hm
  have heM : s(v, w) ∈ M := mem_matchingSetOfMatchOn.mpr ⟨v, (hm.1 v w hvw).1, w, hvw, rfl⟩
  have hc2 := card_erase_add_one heM; set M' := M.erase s(v, w)
  have hM' : G.IsMatchingSet (M' : Set (Sym2 V)) := hM.mono (coe_subset.mpr (erase_subset _ M))
  have hsub := verts_erase_sub hM
    (edgeMatchingVerts_matchingSetOfMatchOn hm ▸ filter_subset _ S) heM
  obtain ⟨hm', hmc'⟩ := isMatchOn_matchOnOfMatchingSet hM' hsub
  refine ⟨matchOnOfMatchingSet M', hm', by omega, fun x hmx ↦
    (matchOnOfMatchingSet_eq_none_iff hM').mpr fun hx ↦ ?_⟩
  obtain ⟨e, he, hxe⟩ := mem_edgeMatchingVerts_iff.mp hx
  have hxCov := mem_edgeMatchingVerts_iff.mpr ⟨e, mem_of_mem_erase he, hxe⟩
  rw [edgeMatchingVerts_matchingSetOfMatchOn hm] at hxCov; simp [hmx] at hxCov

theorem maxMatchedOn_erase_of_mem_gallaiEdmondsA (hv : v ∈ G.gallaiEdmondsA S) :
    G.maxMatchedOn (S.erase v) + 2 = G.maxMatchedOn S := by
  have hvS := (mem_gallaiEdmondsA.mp hv).1; have hvNotD := (mem_gallaiEdmondsA.mp hv).2.1
  obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn S
  obtain ⟨w, _, hvw⟩ := (G.gallai_edmonds_tightness hm hmax).1 v hv
  obtain ⟨m', hm', hcard', _⟩ := erase_edge_matchOn hm hvw
  have := matchedOn_le_maxMatchedOn hm'
  obtain ⟨m₁, hm₁, hm₁max⟩ := G.exists_isMatchOn_maxMatchedOn (S.erase v)
  have hm₁S := isMatchOn_mono hm₁ (erase_subset v S)
  have hmeq := matchedOn_eq_of_isMatchOn hm₁ (erase_subset v S)
  have hlt : G.maxMatchedOn (S.erase v) < G.maxMatchedOn S := lt_of_le_of_ne
    (hm₁max ▸ hmeq ▸ matchedOn_le_maxMatchedOn hm₁S) fun heq ↦ hvNotD (mem_gallaiEdmondsD.mpr
      ⟨hvS, m₁, hm₁S, hmeq.symm.trans (hm₁max.trans heq),
        isMatchOn_none_of_notMem hm₁ (notMem_erase v S)⟩)
  obtain ⟨_, _⟩ := G.even_maxMatchedOn S; obtain ⟨_, _⟩ := G.even_maxMatchedOn (S.erase v); omega

theorem gallaiEdmondsD_erase_of_mem_gallaiEdmondsA (hv : v ∈ G.gallaiEdmondsA S) :
    G.gallaiEdmondsD (S.erase v) = G.gallaiEdmondsD S := by
  have hmax_eq := maxMatchedOn_erase_of_mem_gallaiEdmondsA hv
  obtain ⟨hCbasic, hCclosed, hCdisj, hCun⟩ := G.gallaiEdmondsComps_props S
  obtain ⟨hodd, hform⟩ := G.gallai_edmonds_structure S
  have hDT : G.gallaiEdmondsD S ⊆ S.erase v := fun z hz ↦ mem_erase.mpr
    ⟨fun hzv ↦ disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA S) (hzv ▸ hz) hv,
      G.gallaiEdmondsD_subset S hz⟩
  refine le_antisymm (fun x hx ↦ ?_) (fun x hxD ↦ ?_)
  · obtain ⟨hxEr, m, hm, hmmax, hmx⟩ := mem_gallaiEdmondsD.mp hx
    have hclosed : ∀ K ∈ G.gallaiEdmondsComps S, ∀ u ∈ K, ∀ y ∈ S.erase v,
        G.Adj u y → y ∈ K ∨ y ∈ (G.gallaiEdmondsA S).erase v := fun K hK u huK y hyEr hadj ↦
      if hyD : y ∈ G.gallaiEdmondsD S then Or.inl (hCclosed K hK u huK y hyD hadj)
      else Or.inr (mem_erase.mpr ⟨(mem_erase.mp hyEr).1, mem_gallaiEdmondsA.mpr
        ⟨(mem_erase.mp hyEr).2, hyD, u, (hCbasic K hK).2.1 huK, hadj⟩⟩)
    have := card_erase_add_one (mem_gallaiEdmondsA.mp hv).1; have := card_erase_add_one hv
    exact (matchedOn_add_comps_le hm hDT hCdisj hCun hodd hclosed).2 (by omega) x hxEr hmx
  · obtain ⟨_, m, hm, hmmax, hmx⟩ := mem_gallaiEdmondsD.mp hxD
    obtain ⟨w, _, hvw⟩ := (G.gallai_edmonds_tightness hm hmmax).1 v hv
    obtain ⟨m', hm', hcard', hnone'⟩ := erase_edge_matchOn hm hvw
    exact mem_gallaiEdmondsD.mpr ⟨hDT hxD, m', hm', by omega, hnone' x hmx⟩

theorem gallaiEdmondsA_erase_of_mem_gallaiEdmondsA (hv : v ∈ G.gallaiEdmondsA S) :
    G.gallaiEdmondsA (S.erase v) = (G.gallaiEdmondsA S).erase v := by
  ext x; simp only [mem_gallaiEdmondsA, mem_erase, gallaiEdmondsD_erase_of_mem_gallaiEdmondsA hv]
  tauto

theorem gallaiEdmondsC_erase_of_mem_gallaiEdmondsA (hv : v ∈ G.gallaiEdmondsA S) :
    gallaiEdmondsC G (S.erase v) = gallaiEdmondsC G S := by
  ext x; simp only [mem_gallaiEdmondsC, mem_erase, gallaiEdmondsD_erase_of_mem_gallaiEdmondsA hv,
    gallaiEdmondsA_erase_of_mem_gallaiEdmondsA hv]
  exact ⟨fun ⟨⟨hxv, hxS⟩, hxD, hxA⟩ ↦ ⟨hxS, hxD, fun hA ↦ hxA ⟨hxv, hA⟩⟩,
    fun ⟨hxS, hxD, hxA⟩ ↦ ⟨⟨fun hxv ↦ hxA (hxv ▸ hv), hxS⟩, hxD, fun h ↦ hxA h.2⟩⟩

theorem gallaiEdmondsComps_erase_of_mem_gallaiEdmondsA (hv : v ∈ G.gallaiEdmondsA S) :
    G.gallaiEdmondsComps (S.erase v) = G.gallaiEdmondsComps S := by
  ext K; simp only [mem_comps_closed, gallaiEdmondsD_erase_of_mem_gallaiEdmondsA hv]

end EraseA

theorem gallaiEdmonds_sdiff_gallaiEdmondsA [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    G.gallaiEdmondsD (S \ G.gallaiEdmondsA S) = G.gallaiEdmondsD S ∧
      G.gallaiEdmondsA (S \ G.gallaiEdmondsA S) = ∅ ∧
      gallaiEdmondsC G (S \ G.gallaiEdmondsA S) = gallaiEdmondsC G S ∧
      G.gallaiEdmondsComps (S \ G.gallaiEdmondsA S) = G.gallaiEdmondsComps S ∧
      G.maxMatchedOn (S \ G.gallaiEdmondsA S) + 2 * (G.gallaiEdmondsA S).card =
        G.maxMatchedOn S := by
  generalize hcard : (G.gallaiEdmondsA S).card = k; induction k generalizing S with
  | zero => simp [card_eq_zero.mp hcard]
  | succ k ih =>
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (G.gallaiEdmondsA S).card)
    have hA_er := gallaiEdmondsA_erase_of_mem_gallaiEdmondsA hv
    have hsdiff : (S.erase v) \ G.gallaiEdmondsA (S.erase v) = S \ G.gallaiEdmondsA S := by
      rw [hA_er]; ext x; simp only [mem_sdiff, mem_erase]
      exact ⟨fun ⟨⟨hxv, hxT⟩, hx⟩ ↦ ⟨hxT, fun hA ↦ hx ⟨hxv, hA⟩⟩,
        fun ⟨hxT, hxA⟩ ↦ ⟨⟨fun hxv ↦ hxA (hxv ▸ hv), hxT⟩, fun h ↦ hxA h.2⟩⟩
    obtain ⟨hD, hA, hC, hK, hm⟩ := ih (S.erase v) (by rw [hA_er, card_erase_of_mem hv]; omega)
    rw [hsdiff, gallaiEdmondsD_erase_of_mem_gallaiEdmondsA hv] at hD; rw [hsdiff] at hA hm
    rw [hsdiff, gallaiEdmondsC_erase_of_mem_gallaiEdmondsA hv] at hC
    rw [hsdiff, gallaiEdmondsComps_erase_of_mem_gallaiEdmondsA hv] at hK
    have := maxMatchedOn_erase_of_mem_gallaiEdmondsA hv; exact ⟨hD, hA, hC, hK, by omega⟩

/-- **Lemma 2.2 (Stability)** (`\label{lem:stab}`, `monomatch.tex:760-764`). -/
theorem lem_ge_stability [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v : V} (hv : v ∈ geA G) :
    let G' := G.induce ({v}ᶜ : Set V)
    (geC G').map (Function.Embedding.subtype _) = geC G ∧
      (geA G').map (Function.Embedding.subtype _) = (geA G).erase v ∧
      (geD G').map (Function.Embedding.subtype _) = geD G ∧
      (geComps G').image (Finset.map (Function.Embedding.subtype _)) = geComps G ∧
      G'.maxMatchingSize + 1 = G.maxMatchingSize := by
  have hs : ∀ x : V, x ∈ univ.erase v ↔ x ∈ ({v}ᶜ : Set V) := by simp
  obtain ⟨hD, hA, hC, hK⟩ := induce_set_bridges (G := G) hs
  have hm := (maxMatchedOn_induce_s (G := G) hs).symm.trans
    (maxMatchedOn_univ_eq_two_mul_maxMatchingSize _)
  have := maxMatchedOn_erase_of_mem_gallaiEdmondsA hv
  have := maxMatchedOn_univ_eq_two_mul_maxMatchingSize G
  exact ⟨hC.trans (gallaiEdmondsC_erase_of_mem_gallaiEdmondsA hv),
    hA.trans (gallaiEdmondsA_erase_of_mem_gallaiEdmondsA hv),
    hD.trans (gallaiEdmondsD_erase_of_mem_gallaiEdmondsA hv),
    hK.trans (gallaiEdmondsComps_erase_of_mem_gallaiEdmondsA hv), by omega⟩

/-! ### 5. Lemma 2.3 — Covers (`\label{lem:cover}`) -/

section Covers
variable [Fintype V]

private lemma card_le_add_inter_cover [DecidableEq V] {G F : SimpleGraph V} {T : Finset V}
    (hcov : F.IsVertexCover (T : Set V)) {M : Finset (Sym2 V)}
    (hM : (G ⊔ F).IsMatchingSet (M : Set (Sym2 V))) :
    M.card ≤ G.maxMatchingSize + (T ∩ edgeMatchingVerts M).card := by
  classical
  let MG := M.filter (· ∈ G.edgeSet); let MF := M \ MG
  have hMG : G.IsMatchingSet (MG : Set (Sym2 V)) :=
    ⟨fun _ he ↦ (mem_filter.mp he).2, hM.2.mono (coe_subset.mpr (filter_subset _ M))⟩
  have h1 : MF.card ≤ ∑ e ∈ MF, (T ∩ e.toFinset).card := by
    rw [show MF.card = ∑ _e ∈ MF, 1 by simp]; refine sum_le_sum fun e heMF ↦ card_pos.mpr ?_
    obtain ⟨heM, heNotG⟩ := mem_sdiff.mp heMF
    have heF : e ∈ F.edgeSet := (edgeSet_sup G F ▸ hM.1 heM).resolve_left fun h ↦
      heNotG (mem_filter.mpr ⟨heM, h⟩)
    induction e using Sym2.ind with | _ a b =>
    exact (hcov heF).elim (fun ha ↦ ⟨a, mem_inter.mpr ⟨ha, by simp⟩⟩)
      fun hb ↦ ⟨b, mem_inter.mpr ⟨hb, by simp⟩⟩
  have hdisj : (MF : Set (Sym2 V)).PairwiseDisjoint (fun e ↦ T ∩ e.toFinset) :=
    fun e₁ he₁ e₂ he₂ hne ↦ disjoint_left.mpr fun u hu₁ hu₂ ↦ Set.disjoint_left.mp
      (hM.2 (sdiff_subset he₁) (sdiff_subset he₂) hne)
      (Sym2.mem_toFinset.mp (mem_inter.mp hu₁).2) (Sym2.mem_toFinset.mp (mem_inter.mp hu₂).2)
  have hsub : MF.biUnion (fun e ↦ T ∩ e.toFinset) ⊆ T ∩ edgeMatchingVerts M := fun u hu ↦ by
    obtain ⟨e, heMF, huI⟩ := mem_biUnion.mp hu; obtain ⟨huT, hue⟩ := mem_inter.mp huI
    exact mem_inter.mpr ⟨huT, mem_edgeMatchingVerts_iff.mpr ⟨e, sdiff_subset heMF,
      Sym2.mem_toFinset.mp hue⟩⟩
  have hMF_le := h1.trans ((card_biUnion hdisj).symm ▸ card_le_card hsub)
  have hsum : MF.card + MG.card = M.card := card_sdiff_add_card_eq_card (filter_subset _ M)
  have := hMG.card_le_maxMatchingSize; omega

theorem maxMatchingSize_sup_le_add_card_of_isVertexCover {G F : SimpleGraph V} {T : Finset V}
    (hcov : F.IsVertexCover (T : Set V)) :
    (G ⊔ F).maxMatchingSize ≤ G.maxMatchingSize + T.card := by
  classical
  rw [maxMatchingSize_le_iff]; intro M hM
  exact (card_le_add_inter_cover hcov hM).trans
    (Nat.add_le_add_left (card_le_card inter_subset_left) _)

theorem maxMatchingSize_sup_le_add_vertexCoverNum (G F : SimpleGraph V) :
    (G ⊔ F).maxMatchingSize ≤ G.maxMatchingSize + F.vertexCoverNum.toNat := by
  classical
  obtain ⟨s, hs_card, hs_cov⟩ := F.vertexCoverNum_exists
  have hfin : (s.toFinset.card : ℕ∞) = F.vertexCoverNum := by
    rw [← hs_card, ← Set.ncard_eq_toFinset_card', Set.Finite.cast_ncard_eq s.toFinite]
  have hnat : F.vertexCoverNum.toNat = s.toFinset.card := by rw [← hfin]; rfl
  rw [hnat]; exact maxMatchingSize_sup_le_add_card_of_isVertexCover (by simpa using hs_cov)

theorem subset_edgeMatchingVerts_of_maxMatchingSize_sup_eq [DecidableEq V] {G F : SimpleGraph V}
    {T : Finset V} (hcov : F.IsVertexCover (T : Set V))
    (heq : (G ⊔ F).maxMatchingSize = G.maxMatchingSize + T.card) {M : Finset (Sym2 V)}
    (hM : (G ⊔ F).IsMatchingSet (M : Set (Sym2 V))) (hmax : M.card = (G ⊔ F).maxMatchingSize) :
    T ⊆ edgeMatchingVerts M := by
  have := card_le_add_inter_cover hcov hM
  have : (T ∩ edgeMatchingVerts M).card ≤ T.card := card_le_card inter_subset_left
  exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega))

theorem disjoint_geD_of_maxMatchingSize_sup_eq {G F : SimpleGraph V} {T : Finset V}
    (hcov : F.IsVertexCover (T : Set V))
    (heq : (G ⊔ F).maxMatchingSize = G.maxMatchingSize + T.card) : Disjoint T (geD (G ⊔ F)) := by
  classical
  refine disjoint_left.mpr fun v hvT hvD ↦ ?_
  obtain ⟨M, hM, hmax, hvNot⟩ := mem_geD_iff_exists_isMatchingSet.mp hvD
  exact hvNot (subset_edgeMatchingVerts_of_maxMatchingSize_sup_eq hcov heq hM hmax hvT)

/-- **Lemma 2.3 (Covers)** (`\label{lem:cover}`, `monomatch.tex:773-790`), proved for arbitrary
`F` without requiring edge-disjointness of `G` and `F`. -/
theorem lem_cover [DecidableEq V] (G F : SimpleGraph V) :
    (G ⊔ F).maxMatchingSize ≤ G.maxMatchingSize + F.vertexCoverNum.toNat ∧
      ∀ T : Finset V, F.IsVertexCover (T : Set V) → T.card = F.vertexCoverNum.toNat →
        (G ⊔ F).maxMatchingSize = G.maxMatchingSize + F.vertexCoverNum.toNat →
        Disjoint T (geD (G ⊔ F)) ∧
          ∀ M : Finset (Sym2 V), (G ⊔ F).IsMatchingSet (M : Set (Sym2 V)) →
            M.card = (G ⊔ F).maxMatchingSize → T ⊆ edgeMatchingVerts M :=
  ⟨maxMatchingSize_sup_le_add_vertexCoverNum G F,
    fun _ hcov hT heq ↦ ⟨disjoint_geD_of_maxMatchingSize_sup_eq hcov (hT ▸ heq),
      fun _ hM hmax ↦ subset_edgeMatchingVerts_of_maxMatchingSize_sup_eq hcov (hT ▸ heq) hM hmax⟩⟩

end Covers

/-! ### 6. Algorithm 1 ($CAD$-Completion), Lemmas 2.4–2.6, and Corollary 2.7 -/

/-- Subset-parametric $CAD$-completion of `G` on `S : Finset V`. -/
noncomputable def cadCompleteOn (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ ((u ∈ gallaiEdmondsC G S ∧ v ∈ gallaiEdmondsC G S) ∨
    (u ∈ G.gallaiEdmondsA S ∧ v ∈ S) ∨ (v ∈ G.gallaiEdmondsA S ∧ u ∈ S) ∨
    ∃ K ∈ G.gallaiEdmondsComps S, u ∈ K ∧ v ∈ K))
  symm := ⟨fun _ _ h ↦ h.elim (Or.inl ∘ Adj.symm) fun ⟨hne, h2⟩ ↦ Or.inr ⟨hne.symm, by
    rcases h2 with ⟨h1, h2⟩ | h1 | h1 | ⟨K, hK, h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr ⟨K, hK, h2, h1⟩))⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (G.loopless.irrefl _) fun ⟨hne, _⟩ ↦ hne rfl⟩

theorem cadCompleteOn_def (G : SimpleGraph V) (S : Finset V) :
    (cadCompleteOn G S).Adj = fun u v ↦
      G.Adj u v ∨ (u ≠ v ∧ ((u ∈ gallaiEdmondsC G S ∧ v ∈ gallaiEdmondsC G S) ∨
        (u ∈ G.gallaiEdmondsA S ∧ v ∈ S) ∨ (v ∈ G.gallaiEdmondsA S ∧ u ∈ S) ∨
        ∃ K ∈ G.gallaiEdmondsComps S, u ∈ K ∧ v ∈ K)) := by ext u v; rw [cadCompleteOn]
@[simp, grind =] theorem cadCompleteOn_adj {G : SimpleGraph V} {S : Finset V} {u v : V} :
    (cadCompleteOn G S).Adj u v ↔
      G.Adj u v ∨ (u ≠ v ∧ ((u ∈ gallaiEdmondsC G S ∧ v ∈ gallaiEdmondsC G S) ∨
        (u ∈ G.gallaiEdmondsA S ∧ v ∈ S) ∨ (v ∈ G.gallaiEdmondsA S ∧ u ∈ S) ∨
        ∃ K ∈ G.gallaiEdmondsComps S, u ∈ K ∧ v ∈ K)) := by rw [cadCompleteOn]
theorem le_cadCompleteOn (G : SimpleGraph V) (S : Finset V) : G ≤ cadCompleteOn G S :=
  fun _ _ h ↦ cadCompleteOn_adj.mpr (Or.inl h)

/-- Algorithm 1 (`\label{alg:CAD:comp}`, `monomatch.tex:1013-1026`): $CAD$-completion of `G`. -/
noncomputable def cadComplete [Fintype V] (G : SimpleGraph V) : SimpleGraph V :=
  cadCompleteOn G univ
theorem cadComplete_def [Fintype V] (G : SimpleGraph V) :
    cadComplete G = cadCompleteOn G univ := by rw [cadComplete]
@[simp, grind =] theorem cadComplete_adj [Fintype V] {G : SimpleGraph V} {u v : V} :
    (cadComplete G).Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧ ((u ∈ geC G ∧ v ∈ geC G) ∨ u ∈ geA G ∨
      v ∈ geA G ∨ ∃ K ∈ geComps G, u ∈ K ∧ v ∈ K)) := by
  simp [cadComplete_def, geC_def, geA_def, geComps_def]
theorem le_cadComplete [Fintype V] (G : SimpleGraph V) : G ≤ cadComplete G :=
  le_cadCompleteOn G univ

/-- Subset-parametric $CAD$-completeness predicate (`cadCompleteOn G S = G`). -/
def IsCADCompleteOn (G : SimpleGraph V) (S : Finset V) : Prop := cadCompleteOn G S = G
theorem isCADCompleteOn_def (G : SimpleGraph V) (S : Finset V) :
    IsCADCompleteOn G S ↔ cadCompleteOn G S = G := by rw [IsCADCompleteOn]
/-- Full-graph $CAD$-completeness predicate (`cadComplete G = G`). -/
def IsCADComplete [Fintype V] (G : SimpleGraph V) : Prop := cadComplete G = G
theorem isCADComplete_def [Fintype V] (G : SimpleGraph V) :
    IsCADComplete G ↔ cadComplete G = G := by rw [IsCADComplete]

theorem isCADCompleteOn_iff_cliques {G : SimpleGraph V} {S : Finset V} :
    IsCADCompleteOn G S ↔ G.IsClique (gallaiEdmondsC G S : Set V) ∧
      (∀ a ∈ G.gallaiEdmondsA S, ∀ v ∈ S, a ≠ v → G.Adj a v) ∧
      ∀ K ∈ G.gallaiEdmondsComps S, G.IsClique (K : Set V) := by
  rw [isCADCompleteOn_def, le_antisymm_iff]
  simp only [le_cadCompleteOn G S, and_true, le_iff_adj, cadCompleteOn_adj, IsClique,
    Set.Pairwise, mem_coe]
  refine ⟨fun h ↦ ⟨fun u hu v hv hne ↦ @h u v (Or.inr ⟨hne, Or.inl ⟨hu, hv⟩⟩),
    fun a ha v hv hne ↦ @h a v (Or.inr ⟨hne, Or.inr (Or.inl ⟨ha, hv⟩)⟩),
    fun K hK u hu v hv hne ↦ @h u v (Or.inr ⟨hne, Or.inr (Or.inr (Or.inr ⟨K, hK, hu, hv⟩))⟩)⟩,
    fun ⟨hC, hA, hK⟩ u v huv ↦ huv.elim id fun ⟨hne, h⟩ ↦ ?_⟩
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩ | ⟨K, hKm, hu, hv⟩
  · exact hC hu hv hne
  · exact hA u hu v hv hne
  · exact (hA v hv u hu hne.symm).symm
  · exact hK K hKm hu hv hne

theorem isCADComplete_iff_cliques [Fintype V] {G : SimpleGraph V} :
    IsCADComplete G ↔ G.IsClique (geC G : Set V) ∧ (∀ a ∈ geA G, ∀ v : V, a ≠ v → G.Adj a v) ∧
      ∀ K ∈ geComps G, G.IsClique (K : Set V) := by
  rw [isCADComplete_def, cadComplete_def, ← isCADCompleteOn_def, isCADCompleteOn_iff_cliques]
  simp [geC_def, geA_def, geComps_def]

theorem maxMatchedOn_sup_fromEdgeSet_of_notMem_D {G : SimpleGraph V} {S : Finset V} {u v : V}
    (huS : u ∈ S) (huNotD : u ∉ G.gallaiEdmondsD S) :
    (G ⊔ fromEdgeSet {s(u, v)}).maxMatchedOn S = G.maxMatchedOn S := by
  classical
  set G' := G ⊔ fromEdgeSet {s(u, v)}
  refine le_antisymm ?_ (by
    obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn S
    exact hmax ▸ matchedOn_le_maxMatchedOn
      ⟨fun a b h ↦ ⟨(hm.1 a b h).1, (hm.1 a b h).2.1, Or.inl (hm.1 a b h).2.2⟩, hm.2⟩)
  by_contra hgt; push Not at hgt; obtain ⟨m', hm', hmax'⟩ := G'.exists_isMatchOn_maxMatchedOn S
  set M' := matchingSetOfMatchOn S m'; have hM' := isMatchingSet_matchingSetOfMatchOn hm'
  have hc' : matchedOn S m' = 2 * M'.card := matchedOn_eq_two_mul_card_matchingSetOfMatchOn hm'
  have hsub' : edgeMatchingVerts M' ⊆ S :=
    edgeMatchingVerts_matchingSetOfMatchOn hm' ▸ filter_subset _ S
  set M := M'.erase s(u, v)
  have hMG : G.IsMatchingSet (M : Set (Sym2 V)) :=
    ⟨fun e heM ↦ by
      obtain ⟨hne, heM'⟩ := mem_erase.mp heM; induction e using Sym2.ind with | _ a b =>
      exact (show G'.Adj a b from hM'.1 heM').resolve_right fun hF ↦
        hne (Set.mem_singleton_iff.mp ((fromEdgeSet_adj _).mp hF).1),
      hM'.2.mono (coe_subset.mpr (erase_subset _ _))⟩
  by_cases he : s(u, v) ∈ M'
  · have hc1 : M.card + 1 = M'.card := card_erase_add_one he
    have hsubE := verts_erase_sub hM' hsub' he
    obtain ⟨hm, hmc⟩ := isMatchOn_matchOnOfMatchingSet hMG (hsubE.trans (erase_subset u S))
    have := matchedOn_le_maxMatchedOn hm; obtain ⟨_, _⟩ := G.even_maxMatchedOn S
    exact huNotD (mem_gallaiEdmondsD.mpr ⟨huS, matchOnOfMatchingSet M, hm, by omega,
      (matchOnOfMatchingSet_eq_none_iff hMG).mpr fun hx ↦ notMem_erase u S (hsubE hx)⟩)
  · have hMM' : M = M' := erase_eq_of_notMem he
    obtain ⟨hm, hmc⟩ := isMatchOn_matchOnOfMatchingSet hMG (hMM' ▸ hsub')
    have := matchedOn_le_maxMatchedOn hm; have : M.card = M'.card := congrArg card hMM'; omega

/-- **Lemma 2.4 (Essential vertices)** (`\label{lem:ess}`, `monomatch.tex:1033-1049`). -/
theorem lem_essential_add_edge [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u : V}
    (hu : u ∈ geC G ∪ geA G) (v : V) :
    (G ⊔ fromEdgeSet {s(u, v)}).maxMatchingSize = G.maxMatchingSize := by
  have huNotD : u ∉ G.gallaiEdmondsD univ :=
    (mem_union.mp hu).elim (fun h ↦ (mem_geC.mp h).1) fun h ↦ (mem_geA.mp h).1
  have h := maxMatchedOn_sup_fromEdgeSet_of_notMem_D (mem_univ u) huNotD (v := v)
  rw [maxMatchedOn_univ_eq_two_mul_maxMatchingSize,
    maxMatchedOn_univ_eq_two_mul_maxMatchingSize] at h; omega

theorem gallaiEdmonds_eq_of_between_cadCompleteOn {G H : SimpleGraph V} {S : Finset V}
    (hle : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → H.Adj u v)
    (hub : ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → (cadCompleteOn G S).Adj u v) :
    H.maxMatchedOn S = G.maxMatchedOn S ∧ H.gallaiEdmondsD S = G.gallaiEdmondsD S ∧
      H.gallaiEdmondsA S = G.gallaiEdmondsA S ∧ gallaiEdmondsC H S = gallaiEdmondsC G S ∧
      H.gallaiEdmondsComps S = G.gallaiEdmondsComps S := by
  classical
  obtain ⟨hbasic, hclG, hdisj, hCun⟩ := G.gallaiEdmondsComps_props S
  obtain ⟨hodd, hform⟩ := G.gallai_edmonds_structure S; have hDT := G.gallaiEdmondsD_subset S
  have hclosed : ∀ K ∈ G.gallaiEdmondsComps S, ∀ u ∈ K, ∀ y ∈ S,
      H.Adj u y → y ∈ K ∨ y ∈ G.gallaiEdmondsA S := fun K hK x hxK y hyS hadj ↦ by
    have hxD := (hbasic K hK).2.1 hxK
    rcases cadCompleteOn_adj.mp (hub x (hDT hxD) y hyS hadj) with
      hG | ⟨_, ⟨hxC, _⟩ | ⟨hxA, _⟩ | ⟨hyA, _⟩ | ⟨K₀, hK₀, hxK₀, hyK₀⟩⟩
    · exact if hyD : y ∈ G.gallaiEdmondsD S then Or.inl (hclG K hK x hxK y hyD hG)
        else Or.inr (mem_gallaiEdmondsA.mpr ⟨hyS, hyD, x, hxD, hG⟩)
    · exact (disjoint_left.mp (disjoint_gallaiEdmondsC_gallaiEdmondsD G S) hxC hxD).elim
    · exact (disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA S) hxD hxA).elim
    · exact Or.inr hyA
    · exact Or.inl ((by_contra fun hne ↦ disjoint_left.mp (hdisj hK hK₀ hne) hxK hxK₀ :
        K = K₀) ▸ hyK₀)
  have hliftG : ∀ {m}, G.IsMatchOn S m → H.IsMatchOn S m := fun hm ↦
    ⟨fun u v h ↦ ⟨(hm.1 u v h).1, (hm.1 u v h).2.1,
      hle u (hm.1 u v h).1 v (hm.1 u v h).2.1 (hm.1 u v h).2.2⟩, hm.2⟩
  have hmax_eq : H.maxMatchedOn S = G.maxMatchedOn S := le_antisymm
    (by obtain ⟨m, hm, hmax⟩ := H.exists_isMatchOn_maxMatchedOn S
        have := (matchedOn_add_comps_le hm hDT hdisj hCun hodd hclosed).1; omega)
    (by obtain ⟨m, hm, hmax⟩ := G.exists_isMatchOn_maxMatchedOn S
        exact hmax ▸ matchedOn_le_maxMatchedOn (hliftG hm))
  have hD_eq : H.gallaiEdmondsD S = G.gallaiEdmondsD S := le_antisymm
    (fun x hx ↦ by obtain ⟨hxS, m, hm, hmmax, hmx⟩ := mem_gallaiEdmondsD.mp hx; exact
      (matchedOn_add_comps_le hm hDT hdisj hCun hodd hclosed).2 (by omega) x hxS hmx)
    (fun x hx ↦ by obtain ⟨hxS, m, hm, hmmax, hmx⟩ := mem_gallaiEdmondsD.mp hx; exact
      mem_gallaiEdmondsD.mpr ⟨hxS, m, hliftG hm, hmmax.trans hmax_eq.symm, hmx⟩)
  have hA_eq : H.gallaiEdmondsA S = G.gallaiEdmondsA S := le_antisymm
    (fun y hy ↦ by
      obtain ⟨hyS, hyNotD, u, huD, hadj⟩ := mem_gallaiEdmondsA.mp hy; rw [hD_eq] at hyNotD huD
      obtain ⟨K, hK, huK⟩ := mem_biUnion.mp (hCun ▸ huD)
      exact (hclosed K hK u huK y hyS hadj).resolve_left fun hyK ↦ hyNotD ((hbasic K hK).2.1 hyK))
    (fun y hy ↦ by
      obtain ⟨hyS, hyNotD, u, huD, hadj⟩ := mem_gallaiEdmondsA.mp hy
      exact mem_gallaiEdmondsA.mpr ⟨hyS, hD_eq ▸ hyNotD, u, hD_eq ▸ huD,
        hle u (hDT huD) y hyS hadj⟩)
  have hC_eq : gallaiEdmondsC H S = gallaiEdmondsC G S := by
    ext x; simp only [mem_gallaiEdmondsC, hD_eq, hA_eq]
  refine ⟨hmax_eq, hD_eq, hA_eq, hC_eq, ?_⟩
  have hsub : G.gallaiEdmondsComps S ⊆ H.gallaiEdmondsComps S := fun K hK ↦ by
    rw [mem_comps_closed, hD_eq]; obtain ⟨hne, hKD, hconn, _⟩ := mem_comps_closed.mp hK
    have hKS := hKD.trans hDT
    exact ⟨hne, hKD, hconn.mono (fun a b hab ↦ hle a.1 (hKS a.2) b.1 (hKS b.2) hab),
      fun u hu v hvD hadj ↦ (hclosed K hK u hu v (hDT hvD) hadj).resolve_right
        fun hvA ↦ disjoint_left.mp (G.disjoint_gallaiEdmondsD_gallaiEdmondsA S) hvD hvA⟩
  refine Subset.antisymm (fun K' hK' ↦ ?_) hsub
  obtain ⟨hHbasic, _, hHdisj, _⟩ := H.gallaiEdmondsComps_props S
  obtain ⟨x, hxK'⟩ := (hHbasic K' hK').1
  obtain ⟨K, hK, hxK⟩ := mem_biUnion.mp (hCun ▸ hD_eq ▸ (hHbasic K' hK').2.1 hxK')
  exact by_contra fun hne ↦
    disjoint_left.mp (hHdisj hK' (hsub hK) (fun h ↦ hne (h ▸ hK))) hxK' hxK

theorem gallaiEdmonds_sup_fromEdgeSet_of_ca {G : SimpleGraph V} {S : Finset V} {u v : V}
    (hca : (u ∈ gallaiEdmondsC G S ∧ v ∈ gallaiEdmondsC G S) ∨
      u ∈ G.gallaiEdmondsA S ∨ v ∈ G.gallaiEdmondsA S) :
    let G' := G ⊔ fromEdgeSet {s(u, v)}
    G'.maxMatchedOn S = G.maxMatchedOn S ∧ G'.gallaiEdmondsD S = G.gallaiEdmondsD S ∧
      G'.gallaiEdmondsA S = G.gallaiEdmondsA S ∧ gallaiEdmondsC G' S = gallaiEdmondsC G S ∧
      G'.gallaiEdmondsComps S = G.gallaiEdmondsComps S := by
  refine gallaiEdmonds_eq_of_between_cadCompleteOn (fun _ _ _ _ h ↦ Or.inl h)
    fun x hxS y hyS hadj ↦ cadCompleteOn_adj.mpr (hadj.imp id fun hF ↦ ?_)
  obtain ⟨hs, hne⟩ := (fromEdgeSet_adj _).mp hF; refine ⟨hne, ?_⟩
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hs) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hca.imp id fun h ↦ h.elim (fun huA ↦ Or.inl ⟨huA, hyS⟩)
      fun hvA ↦ Or.inr (Or.inl ⟨hvA, hxS⟩)
  · exact hca.imp And.symm fun h ↦ h.elim (fun huA ↦ Or.inr (Or.inl ⟨huA, hxS⟩))
      fun hvA ↦ Or.inl ⟨hvA, hyS⟩

/-- **Lemma 2.5 ($C/A$-edges)** (`\label{lem:CA}`, `monomatch.tex:1051-1082`). -/
theorem lem_ca_add_edge [Fintype V] {G : SimpleGraph V} {u v : V}
    (hca : (u ∈ geC G ∧ v ∈ geC G) ∨ u ∈ geA G ∨ v ∈ geA G) :
    let G' := G ⊔ fromEdgeSet {s(u, v)}
    geC G' = geC G ∧ geA G' = geA G ∧ geD G' = geD G ∧ geComps G' = geComps G ∧
      G'.maxMatchingSize = G.maxMatchingSize := by
  obtain ⟨hm, hD, hA, hC, hK⟩ := gallaiEdmonds_sup_fromEdgeSet_of_ca hca
  rw [maxMatchedOn_univ_eq_two_mul_maxMatchingSize,
    maxMatchedOn_univ_eq_two_mul_maxMatchingSize] at hm
  exact ⟨hC, hA, hD, hK, by omega⟩

theorem gallaiEdmonds_sup_fromEdgeSet_of_mem_comp {G : SimpleGraph V} {S K : Finset V}
    (hK : K ∈ G.gallaiEdmondsComps S) {u v : V} (hu : u ∈ K) (hv : v ∈ K) :
    let G' := G ⊔ fromEdgeSet {s(u, v)}
    G'.maxMatchedOn S = G.maxMatchedOn S ∧ G'.gallaiEdmondsD S = G.gallaiEdmondsD S ∧
      G'.gallaiEdmondsA S = G.gallaiEdmondsA S ∧ gallaiEdmondsC G' S = gallaiEdmondsC G S ∧
      G'.gallaiEdmondsComps S = G.gallaiEdmondsComps S := by
  refine gallaiEdmonds_eq_of_between_cadCompleteOn (fun _ _ _ _ h ↦ Or.inl h)
    fun x _ y _ hadj ↦ cadCompleteOn_adj.mpr (hadj.imp id fun hF ↦ ?_)
  obtain ⟨hs, hne⟩ := (fromEdgeSet_adj _).mp hF
  exact ⟨hne, Or.inr (Or.inr (Or.inr ⟨K, hK, (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hs)).elim
    (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ hu, h2 ▸ hv⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ hv, h2 ▸ hu⟩)⟩))⟩

/-- **Lemma 2.6 ($D$-edges)** (`\label{lem:D}`, `monomatch.tex:1084-1113`). -/
theorem lem_d_add_edge [Fintype V] {G : SimpleGraph V} {K : Finset V} (hK : K ∈ geComps G)
    {u v : V} (hu : u ∈ K) (hv : v ∈ K) :
    let G' := G ⊔ fromEdgeSet {s(u, v)}
    geC G' = geC G ∧ geA G' = geA G ∧ geD G' = geD G ∧ geComps G' = geComps G ∧
      G'.maxMatchingSize = G.maxMatchingSize := by
  obtain ⟨hm, hD, hA, hC, hKc⟩ := gallaiEdmonds_sup_fromEdgeSet_of_mem_comp hK hu hv
  rw [maxMatchedOn_univ_eq_two_mul_maxMatchingSize,
    maxMatchedOn_univ_eq_two_mul_maxMatchingSize] at hm
  exact ⟨hC, hA, hD, hKc, by omega⟩

section CadProps
variable (G : SimpleGraph V) (S : Finset V)

private lemma cadCompleteOn_aux :
    (cadCompleteOn G S).maxMatchedOn S = G.maxMatchedOn S ∧
      (cadCompleteOn G S).gallaiEdmondsD S = G.gallaiEdmondsD S ∧
      (cadCompleteOn G S).gallaiEdmondsA S = G.gallaiEdmondsA S ∧
      gallaiEdmondsC (cadCompleteOn G S) S = gallaiEdmondsC G S ∧
      (cadCompleteOn G S).gallaiEdmondsComps S = G.gallaiEdmondsComps S :=
  gallaiEdmonds_eq_of_between_cadCompleteOn
    (fun _ _ _ _ h ↦ cadCompleteOn_adj.mpr (Or.inl h)) (fun _ _ _ _ h ↦ h)

@[simp, grind =] theorem maxMatchedOn_cadCompleteOn :
    (cadCompleteOn G S).maxMatchedOn S = G.maxMatchedOn S := (cadCompleteOn_aux G S).1
@[simp, grind =] theorem gallaiEdmondsD_cadCompleteOn :
    (cadCompleteOn G S).gallaiEdmondsD S = G.gallaiEdmondsD S := (cadCompleteOn_aux G S).2.1
@[simp, grind =] theorem gallaiEdmondsA_cadCompleteOn :
    (cadCompleteOn G S).gallaiEdmondsA S = G.gallaiEdmondsA S := (cadCompleteOn_aux G S).2.2.1
@[simp, grind =] theorem gallaiEdmondsC_cadCompleteOn :
    gallaiEdmondsC (cadCompleteOn G S) S = gallaiEdmondsC G S := (cadCompleteOn_aux G S).2.2.2.1
@[simp, grind =] theorem gallaiEdmondsComps_cadCompleteOn :
    (cadCompleteOn G S).gallaiEdmondsComps S = G.gallaiEdmondsComps S :=
  (cadCompleteOn_aux G S).2.2.2.2
@[simp, grind =] theorem cadCompleteOn_idem :
    cadCompleteOn (cadCompleteOn G S) S = cadCompleteOn G S := by
  ext u v; simp only [cadCompleteOn_adj, gallaiEdmondsC_cadCompleteOn,
    gallaiEdmondsA_cadCompleteOn, gallaiEdmondsComps_cadCompleteOn, or_assoc, or_self]
theorem isCADCompleteOn_cadCompleteOn : IsCADCompleteOn (cadCompleteOn G S) S :=
  cadCompleteOn_idem G S
theorem cor_cadCompleteOn :
    G ≤ cadCompleteOn G S ∧ gallaiEdmondsC (cadCompleteOn G S) S = gallaiEdmondsC G S ∧
      (cadCompleteOn G S).gallaiEdmondsA S = G.gallaiEdmondsA S ∧
      (cadCompleteOn G S).gallaiEdmondsD S = G.gallaiEdmondsD S ∧
      (cadCompleteOn G S).gallaiEdmondsComps S = G.gallaiEdmondsComps S ∧
      (cadCompleteOn G S).maxMatchedOn S = G.maxMatchedOn S ∧
      IsCADCompleteOn (cadCompleteOn G S) S :=
  ⟨le_cadCompleteOn G S, gallaiEdmondsC_cadCompleteOn G S, gallaiEdmondsA_cadCompleteOn G S,
    gallaiEdmondsD_cadCompleteOn G S, gallaiEdmondsComps_cadCompleteOn G S,
    maxMatchedOn_cadCompleteOn G S, isCADCompleteOn_cadCompleteOn G S⟩

end CadProps

theorem cadCompleteOn_adj_mem_of_adj_mem {G : SimpleGraph V} {S : Finset V}
    (hiso : ∀ ⦃u v : V⦄, G.Adj u v → u ∈ S ∧ v ∈ S) :
    ∀ ⦃u v : V⦄, (cadCompleteOn G S).Adj u v → u ∈ S ∧ v ∈ S := by
  classical
  intro u v hadj; rcases cadCompleteOn_adj.mp hadj with hG | ⟨_, hadd⟩
  · exact hiso hG
  · rcases hadd with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩ | ⟨K, hK, hu, hv⟩
    · exact ⟨gallaiEdmondsC_subset G S hu, gallaiEdmondsC_subset G S hv⟩
    · exact ⟨G.gallaiEdmondsA_subset S hu, hv⟩
    · exact ⟨hu, G.gallaiEdmondsA_subset S hv⟩
    · have hKS := (((G.gallaiEdmondsComps_props S).1 K hK).2.1).trans (G.gallaiEdmondsD_subset S)
      exact ⟨hKS hu, hKS hv⟩

section FullCAD
variable [Fintype V] (G : SimpleGraph V)

@[simp, grind =] theorem geD_cadComplete : geD (cadComplete G) = geD G :=
  gallaiEdmondsD_cadCompleteOn G univ
@[simp, grind =] theorem geA_cadComplete : geA (cadComplete G) = geA G :=
  gallaiEdmondsA_cadCompleteOn G univ
@[simp, grind =] theorem geC_cadComplete : geC (cadComplete G) = geC G :=
  gallaiEdmondsC_cadCompleteOn G univ
@[simp, grind =] theorem geComps_cadComplete : geComps (cadComplete G) = geComps G :=
  gallaiEdmondsComps_cadCompleteOn G univ
@[simp, grind =] theorem maxMatchingSize_cadComplete :
    (cadComplete G).maxMatchingSize = G.maxMatchingSize := by
  have h := maxMatchedOn_cadCompleteOn G univ
  rw [← cadComplete_def, maxMatchedOn_univ_eq_two_mul_maxMatchingSize,
    maxMatchedOn_univ_eq_two_mul_maxMatchingSize] at h; omega
@[simp, grind =] theorem cadComplete_idem : cadComplete (cadComplete G) = cadComplete G :=
  cadCompleteOn_idem G univ
theorem isCADComplete_cadComplete : IsCADComplete (cadComplete G) := cadComplete_idem G

/-- **Corollary 2.7 ($CAD$-completion)** (`\label{cor:CAD:comp}`, `monomatch.tex:1117-1124`). -/
theorem cor_cadComplete :
    G ≤ cadComplete G ∧ geC (cadComplete G) = geC G ∧ geA (cadComplete G) = geA G ∧
      geD (cadComplete G) = geD G ∧ geComps (cadComplete G) = geComps G ∧
      (cadComplete G).maxMatchingSize = G.maxMatchingSize ∧ IsCADComplete (cadComplete G) :=
  ⟨le_cadComplete G, geC_cadComplete G, geA_cadComplete G, geD_cadComplete G,
    geComps_cadComplete G, maxMatchingSize_cadComplete G, isCADComplete_cadComplete G⟩

end FullCAD

end Papers.arxiv_2509_10679
