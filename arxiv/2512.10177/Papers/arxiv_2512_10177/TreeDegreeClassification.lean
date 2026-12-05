module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, "Bell coloring graphs: realizability and reconstruction", arXiv:2512.10177 (v1),
   https://arxiv.org/abs/2512.10177. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2512_10177.Defs
public import Papers.arxiv_2512_10177.TreeBipartitions
public import Papers.arxiv_2512_10177.TreeDegrees
public import Mathlib.Data.Multiset.Sort
import Papers.arxiv_2512_10177.TreeStars

/-!
# Degree Classification of Tree Bell 3-Coloring Graphs (`lem:degree-classification`)

This module formalizes Section 5's degree-sequence classification (`lem:degree-classification` of
`arXiv:2512.10177v1`) for finite trees `T` of order `n ≥ 6`:

1. `degreeSequence`: the descending degree sequence `d₁ ≥ d₂ ≥ ⋯ ≥ d_{|V|}` of a finite graph,
   together with isomorphism invariance (`degreeSequence_eq_of_iso`) and multiplicity/extremal
   entry characterizations.
2. Structural characterization of `|X| = 2` trees (double brooms): unique common neighbor `v ∈ Y`
   of the two vertices of `X` and degree-`1` leaves in `Y \ {v}`, plus the exact neighbor degree
   `deg(Z_x) = n - 1` for a leaf `x ∈ Y \ {v}` and bound `deg(Z_w) ≤ n - 2` for `w ∈ X`.
3. `degree_classification` and the three isomorphism-invariant classification theorems
   (`card_treeSmallerPart_eq_one_iff_of_bellGraph_iso`,
   `card_treeSmallerPart_eq_two_iff_of_bellGraph_iso`,
   `three_le_card_treeSmallerPart_iff_of_bellGraph_iso`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_10177

open SimpleGraph

/-! ### Internal Helpers -/

private theorem degree_eq_ncard_neighborSet {W : Type*} {G : SimpleGraph W} (v : W)
    [Fintype (G.neighborSet v)] : G.degree v = (G.neighborSet v).ncard := by
  rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]

private theorem multiset_count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (m : Multiset α) (f : α → β) (d : β) [DecidablePred (fun a : α ↦ f a = d)] :
    (m.map f).count d = (m.filter (fun a ↦ f a = d)).card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.filter_cons, Multiset.count_cons, ih]
    by_cases ha : f a = d
    · simp [ha, add_comm]
    · simp [ha, Ne.symm ha]

private theorem pairwise_ge_le_head {l : List ℕ} (hp : l.Pairwise (· ≥ ·)) {a : ℕ}
    (ha : l.head? = some a) : ∀ x ∈ l, x ≤ a := by
  cases l with
  | nil => simp at ha
  | cons b t =>
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact le_rfl
    · exact (List.pairwise_cons.mp hp).1 x hxt

private theorem pairwise_ge_getLast_le {l : List ℕ} (hp : l.Pairwise (· ≥ ·)) (hne : l ≠ []) :
    ∀ x ∈ l, l.getLast hne ≤ x := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    intro x hx
    cases t with
    | nil =>
      rcases List.mem_cons.mp hx with rfl | hm
      · simp
      · exact False.elim (List.not_mem_nil hm)
    | cons b u =>
      have hp' := (List.pairwise_cons.mp hp).2
      have hne' : b :: u ≠ [] := List.cons_ne_nil _ _
      change (b :: u).getLast hne' ≤ x
      rcases List.mem_cons.mp hx with rfl | hxb
      · exact (ih hp' hne' b List.mem_cons_self).trans
          ((List.pairwise_cons.mp hp).1 b List.mem_cons_self)
      · exact ih hp' hne' x hxb

private theorem list_getElem_zero_of_eq {a : ℕ} {t l : List ℕ} (hl : l = a :: t)
    (h : 0 < l.length) : l[0]'h = a := by
  subst hl; rfl

private theorem list_getElem_one_of_eq {a b : ℕ} {t l : List ℕ} (hl : l = a :: b :: t)
    (h : 1 < l.length) : l[1]'h = b := by
  subst hl; rfl

private theorem list_getElem_congr_idx {l : List ℕ} {i j : ℕ} (hij : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst hij; rfl

/-! ### Descending Degree Sequence `degreeSequence` -/

private local instance instTransNatGe : IsTrans ℕ (· ≥ ·) where
  trans _ _ _ h1 h2 := le_trans h2 h1

private local instance instAntisymmNatGe : Std.Antisymm (· ≥ · : ℕ → ℕ → Prop) where
  antisymm _ _ h1 h2 := le_antisymm h2 h1

private local instance instTotalNatGe : Std.Total (· ≥ · : ℕ → ℕ → Prop) where
  total a b := le_total b a

/-- The descending degree sequence `d₁ ≥ d₂ ≥ ⋯ ≥ d_{|V|}` of a finite simple graph `G`. -/
def degreeSequence {W : Type*} [Fintype W] (G : SimpleGraph W)
    [∀ v, Fintype (G.neighborSet v)] : List ℕ :=
  ((Finset.univ : Finset W).val.map fun v ↦ G.degree v).sort (· ≥ ·)

/-- Unfolded definition of `degreeSequence`. -/
theorem degreeSequence_def {W : Type*} [Fintype W] (G : SimpleGraph W)
    [∀ v, Fintype (G.neighborSet v)] :
    degreeSequence G = ((Finset.univ : Finset W).val.map fun v ↦ G.degree v).sort (· ≥ ·) := by
  rfl

/-- The length of `degreeSequence G` equals `Fintype.card W`. -/
@[simp]
theorem length_degreeSequence {W : Type*} [Fintype W] (G : SimpleGraph W)
    [∀ v, Fintype (G.neighborSet v)] : (degreeSequence G).length = Fintype.card W := by
  simp [degreeSequence_def]

/-- `degreeSequence G` is sorted in descending order (`≥`). -/
theorem pairwise_degreeSequence {W : Type*} [Fintype W] (G : SimpleGraph W)
    [∀ v, Fintype (G.neighborSet v)] : (degreeSequence G).Pairwise (· ≥ ·) := by
  rw [degreeSequence_def]
  exact Multiset.pairwise_sort _ _

/-- Membership characterization for `degreeSequence G`. -/
@[simp]
theorem mem_degreeSequence_iff {W : Type*} [Fintype W] (G : SimpleGraph W)
    [∀ v, Fintype (G.neighborSet v)] {d : ℕ} :
    d ∈ degreeSequence G ↔ ∃ v : W, G.degree v = d := by
  simp [degreeSequence_def]

/-- Multiplicity of `d` in `degreeSequence G` equals the number of vertices of degree `d`. -/
theorem count_degreeSequence {W : Type*} [Fintype W] (G : SimpleGraph W)
    [∀ v, Fintype (G.neighborSet v)] (d : ℕ) :
    (degreeSequence G).count d = (Finset.univ.filter (fun v : W ↦ G.degree v = d)).card := by
  rw [degreeSequence_def, ← Multiset.coe_count, Multiset.sort_eq,
    multiset_count_map_eq_card_filter, Finset.card_def, Finset.filter_val]

/-- Isomorphic finite graphs have equal descending degree sequences. -/
theorem degreeSequence_eq_of_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    [∀ v, Fintype (G₁.neighborSet v)] [∀ w, Fintype (G₂.neighborSet w)]
    (e : G₁ ≃g G₂) : degreeSequence G₁ = degreeSequence G₂ := by
  rw [degreeSequence_def, degreeSequence_def]
  have huniv : (Finset.univ : Finset W₂) = (Finset.univ : Finset W₁).map e.toEquiv.toEmbedding :=
    (Finset.map_univ_equiv e.toEquiv).symm
  have hm : ((Finset.univ : Finset W₁).val.map fun v ↦ G₁.degree v) =
      ((Finset.univ : Finset W₂).val.map fun w ↦ G₂.degree w) := by
    rw [huniv, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun v _ ↦ (e.degree_eq v).symm
  rw [hm]

/-- Every vertex degree is bounded above by the first entry `d₁ = (degreeSequence G)[0]`. -/
theorem degree_le_degreeSequence_zero {W : Type*} [Fintype W] (G : SimpleGraph W)
    [∀ v, Fintype (G.neighborSet v)] (hpos : 0 < Fintype.card W) (v : W) :
    G.degree v ≤ (degreeSequence G)[0]'(by rw [length_degreeSequence]; exact hpos) := by
  have hmem : G.degree v ∈ degreeSequence G := (mem_degreeSequence_iff G).mpr ⟨v, rfl⟩
  have hne : degreeSequence G ≠ [] :=
    List.ne_nil_of_length_pos (by rw [length_degreeSequence]; exact hpos)
  have hhd : (degreeSequence G).head? =
      some ((degreeSequence G)[0]'(by rw [length_degreeSequence]; exact hpos)) := by
    obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil hne
    simp [ht]
  exact pairwise_ge_le_head (pairwise_degreeSequence G) hhd (G.degree v) hmem

/-- The last entry `d_{|V|} = (degreeSequence G)[|V| - 1]` bounds every vertex degree below. -/
theorem degreeSequence_last_le_degree {W : Type*} [Fintype W] (G : SimpleGraph W)
    [∀ v, Fintype (G.neighborSet v)] (hpos : 0 < Fintype.card W) (v : W) :
    (degreeSequence G)[Fintype.card W - 1]'(by rw [length_degreeSequence]; omega) ≤ G.degree v := by
  have hmem : G.degree v ∈ degreeSequence G := (mem_degreeSequence_iff G).mpr ⟨v, rfl⟩
  have hne : degreeSequence G ≠ [] :=
    List.ne_nil_of_length_pos (by rw [length_degreeSequence]; exact hpos)
  have hlast : (degreeSequence G).getLast hne =
      (degreeSequence G)[Fintype.card W - 1]'(by rw [length_degreeSequence]; omega) := by
    rw [List.getLast_eq_getElem]; exact list_getElem_congr_idx (by simp) _ _
  rw [← hlast]
  exact pairwise_ge_getLast_le (pairwise_degreeSequence G) hne (G.degree v) hmem

/-- Characterization of the maximum degree entry `d₁ = (degreeSequence G)[0]`. -/
theorem degreeSequence_zero_eq_iff {W : Type*} [Fintype W] (G : SimpleGraph W)
    [∀ v, Fintype (G.neighborSet v)] (hpos : 0 < Fintype.card W) (d : ℕ) :
    (degreeSequence G)[0]'(by rw [length_degreeSequence]; exact hpos) = d ↔
      (∃ v : W, G.degree v = d) ∧ ∀ v : W, G.degree v ≤ d := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := (mem_degreeSequence_iff G).mp (h ▸ List.getElem_mem _)
    exact ⟨⟨v, hv⟩, fun w ↦ (degree_le_degreeSequence_zero G hpos w).trans (le_of_eq h)⟩
  · rintro ⟨⟨v, hv⟩, hmax⟩
    obtain ⟨w, hw⟩ := (mem_degreeSequence_iff G).mp
      (List.getElem_mem (by rw [length_degreeSequence]; exact hpos))
    exact le_antisymm (hw ▸ hmax w) (hv ▸ degree_le_degreeSequence_zero G hpos v)

/-- `d₁ = d_{|V|}` holds if and only if all vertices of `G` have the same degree. -/
theorem degreeSequence_zero_eq_last_iff {W : Type*} [Fintype W] (G : SimpleGraph W)
    [∀ v, Fintype (G.neighborSet v)] (hpos : 0 < Fintype.card W) :
    (degreeSequence G)[0]'(by rw [length_degreeSequence]; exact hpos) =
        (degreeSequence G)[Fintype.card W - 1]'(by rw [length_degreeSequence]; omega) ↔
      ∀ u v : W, G.degree u = G.degree v := by
  constructor
  · intro heq u v
    have hu1 := degreeSequence_last_le_degree G hpos u
    have hu2 := degree_le_degreeSequence_zero G hpos u
    have hv1 := degreeSequence_last_le_degree G hpos v
    have hv2 := degree_le_degreeSequence_zero G hpos v
    omega
  · intro hconst
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
    have hd0 : (degreeSequence G)[0]'(by rw [length_degreeSequence]; exact hpos) = G.degree v₀ :=
      (degreeSequence_zero_eq_iff G hpos (G.degree v₀)).mpr
        ⟨⟨v₀, rfl⟩, fun v ↦ le_of_eq (hconst v v₀)⟩
    obtain ⟨w, hw⟩ := (mem_degreeSequence_iff G).mp
      (List.getElem_mem (by rw [length_degreeSequence]; omega :
        Fintype.card W - 1 < (degreeSequence G).length))
    exact hd0.trans ((hconst v₀ w).trans hw)

private theorem degreeSequence_exists_cons_cons {W : Type*} [Fintype W] (G : SimpleGraph W)
    [∀ v, Fintype (G.neighborSet v)] (h2 : 2 ≤ Fintype.card W) :
    ∃ a b : ℕ, ∃ t : List ℕ, degreeSequence G = a :: b :: t := by
  have hlen : 2 ≤ (degreeSequence G).length := by rw [length_degreeSequence]; exact h2
  match h : degreeSequence G with
  | [] => simp [h] at hlen
  | [_] => simp [h] at hlen
  | a :: b :: t => exact ⟨a, b, t, rfl⟩

/-- If `2 ≤ |V|`, then `d₁ = d₂` holds iff two distinct vertices achieve the maximum degree `d₁`. -/
theorem degreeSequence_zero_eq_one_iff {W : Type*} [Fintype W] (G : SimpleGraph W)
    [∀ v, Fintype (G.neighborSet v)] (h2 : 2 ≤ Fintype.card W) :
    (degreeSequence G)[0]'(by rw [length_degreeSequence]; omega) =
        (degreeSequence G)[1]'(by rw [length_degreeSequence]; omega) ↔
      ∃ u v : W, u ≠ v ∧
        G.degree u = (degreeSequence G)[0]'(by rw [length_degreeSequence]; omega) ∧
        G.degree v = (degreeSequence G)[0]'(by rw [length_degreeSequence]; omega) := by
  obtain ⟨a, b, t, hlist⟩ := degreeSequence_exists_cons_cons G h2
  have hp : (a :: b :: t).Pairwise (· ≥ ·) := hlist ▸ pairwise_degreeSequence G
  rw [list_getElem_zero_of_eq hlist, list_getElem_one_of_eq hlist]
  have hcount := count_degreeSequence G a
  rw [hlist] at hcount
  have hba : b ≤ a := (List.pairwise_cons.mp hp).1 b List.mem_cons_self
  constructor
  · intro hab
    subst hab
    have hge2 : 2 ≤ (a :: a :: t).count a := by
      rw [List.count_cons_self, List.count_cons_self]; omega
    rw [hcount] at hge2
    have hlt1 : 1 < (Finset.univ.filter (fun z : W ↦ G.degree z = a)).card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hlt1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact ⟨u, v, huv, hu, hv⟩
  · rintro ⟨u, v, huv, hu, hv⟩
    have hge2 : 2 ≤ (Finset.univ.filter (fun z : W ↦ G.degree z = a)).card := by
      refine Finset.one_lt_card.mpr ⟨u, ?_, v, ?_, huv⟩ <;> simp [hu, hv]
    rw [← hcount] at hge2
    by_contra hne
    have hlt : b < a := lt_of_le_of_ne hba (Ne.symm hne)
    have hpbt := (List.pairwise_cons.mp hp).2
    have hnot : a ∉ b :: t := fun hm ↦ by
      rcases List.mem_cons.mp hm with rfl | hmt
      · exact absurd rfl (ne_of_lt hlt)
      · have hxb := (List.pairwise_cons.mp hpbt).1 a hmt
        omega
    rw [List.count_cons_self, List.count_eq_zero.mpr hnot] at hge2
    omega

/-- For `2 ≤ |V|`, the second entry `d₂` is always at most the first entry `d₁`. -/
theorem degreeSequence_one_le_zero {W : Type*} [Fintype W] (G : SimpleGraph W)
    [∀ v, Fintype (G.neighborSet v)] (h2 : 2 ≤ Fintype.card W) :
    (degreeSequence G)[1]'(by rw [length_degreeSequence]; omega) ≤
      (degreeSequence G)[0]'(by rw [length_degreeSequence]; omega) := by
  obtain ⟨a, b, t, hlist⟩ := degreeSequence_exists_cons_cons G h2
  have hp : (a :: b :: t).Pairwise (· ≥ ·) := hlist ▸ pairwise_degreeSequence G
  rw [list_getElem_zero_of_eq hlist, list_getElem_one_of_eq hlist]
  exact (List.pairwise_cons.mp hp).1 b List.mem_cons_self

/-! ### Structural Lemma for `|X| = 2` Trees and Neighbor Degrees -/

private theorem treeBipartition_partOf_ne_singleton {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hX : 2 ≤ (treeSmallerPart hT).card) (z : V) :
    (treeBipartition hT).partOf z ≠ {z} := by
  classical
  intro h
  have hle := treeSmallerPart_card_le hT
  rw [treeBipartition_partOf_eq hT z] at h
  split_ifs at h <;> have hc := congr_arg Set.ncard h <;>
    rw [Set.ncard_coe_finset, Set.ncard_singleton] at hc <;> omega

private theorem parts_treeBipartitionNeighbor_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 2 ≤ Fintype.card V)
    (hX : 2 ≤ (treeSmallerPart hT).card) (z : V) :
    (treeBipartitionNeighbor hT z).parts =
      ((treeBipartition hT).partOf z \ {z}) ::ₘ ({z} : Set V) ::ₘ
        (if z ∈ treeSmallerPart hT then (treeLargerPart hT : Set V)
         else (treeSmallerPart hT : Set V)) ::ₘ 0 := by
  let Z := treeBipartition hT
  let Zz := treeBipartitionNeighbor hT z
  let other : Set V :=
    if z ∈ treeSmallerPart hT then (treeLargerPart hT : Set V) else (treeSmallerPart hT : Set V)
  have hadj : AdjAt T 3 z Z Zz :=
    (adjAt_treeBipartitionNeighbor_iff hT z).mpr (treeBipartition_partOf_ne_singleton hT hX z)
  obtain ⟨V₁, V₂, M, _, hz₁, _, hZ, hZz⟩ := adjAt_iff_exists_parts.mp hadj
  have hZpart : Z.partOf z = insert z V₁ :=
    Z.partOf_eq_of_mem (hZ ▸ Multiset.mem_cons_self _ _) (Set.mem_insert z V₁)
  have hV1 : V₁ = Z.partOf z \ {z} := by
    rw [hZpart, Set.insert_sdiff_self_of_notMem hz₁]
  have hZ_split : Z.parts = Z.partOf z ::ₘ other ::ₘ (∅ : Set V) ::ₘ 0 := by
    rw [treeBipartition_parts_eq hT, treeBipartition_partOf_eq hT z]
    dsimp only [other]
    split_ifs
    · rfl
    · rw [Multiset.cons_swap]
  have hV2M : V₂ ::ₘ M = other ::ₘ (∅ : Set V) ::ₘ 0 := by
    refine (Multiset.cons_inj_right (Z.partOf z)).mp ?_
    calc
      Z.partOf z ::ₘ V₂ ::ₘ M = insert z V₁ ::ₘ V₂ ::ₘ M := by rw [hZpart]
      _ = Z.parts := hZ.symm
      _ = Z.partOf z ::ₘ other ::ₘ (∅ : Set V) ::ₘ 0 := hZ_split
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hwz⟩ := exists_ne z
  obtain ⟨p, _⟩ := hT.connected.exists_isPath z w
  have hzw : T.Adj z p.snd := p.adj_snd (Walk.not_nil_of_ne hwz.symm)
  have hnbr_not_part : p.snd ∉ Z.partOf z := fun hm ↦
    Z.not_adj_of_mem_same_part (Z.partOf_mem z) (Z.mem_partOf_self z) hm hzw
  have hnbr_other : p.snd ∈ other := by
    obtain ⟨s, hs, hms⟩ := Z.exists_mem p.snd
    rw [hZ_split, Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_cons] at hs
    rcases hs with rfl | rfl | rfl | hs
    · exact (hnbr_not_part hms).elim
    · exact hms
    · exact (Set.notMem_empty _ hms).elim
    · exact (Multiset.notMem_zero _ hs).elim
  have hV2_mem := hV2M ▸ Multiset.mem_cons_self V₂ M
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hV2_mem
  have hV2_empty : V₂ = ∅ := hV2_mem.resolve_left fun hV2 ↦ by
    have hmem_Zz : insert z V₂ ∈ Zz.parts :=
      hZz ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    exact Zz.not_adj_of_mem_same_part hmem_Zz (Set.mem_insert z V₂)
      (Set.mem_insert_of_mem z (hV2 ▸ hnbr_other)) hzw
  have hM : M = other ::ₘ 0 := (Multiset.cons_inj_right (∅ : Set V)).mp <| by
    calc
      (∅ : Set V) ::ₘ M = V₂ ::ₘ M := by rw [hV2_empty]
      _ = other ::ₘ (∅ : Set V) ::ₘ 0 := hV2M
      _ = (∅ : Set V) ::ₘ other ::ₘ 0 := Multiset.cons_swap _ _ _
  have hsing : insert z (∅ : Set V) = {z} := by ext x; simp
  rw [hZz, hV1, hV2_empty, hsing, hM]

private theorem not_adjAt_of_parts_three_adj {V : Type*} {T : SimpleGraph V}
    {P : StablePartition T 3} {A B C : Set V} {z a b : V}
    (hP : P.parts = A ::ₘ B ::ₘ C ::ₘ 0) (hPz : P.partOf z = C)
    (ha : a ∈ A) (hb : b ∈ B) (hza : T.Adj z a) (hzb : T.Adj z b)
    (R : StablePartition T 3) : ¬ AdjAt T 3 z P R := by
  intro hR
  obtain ⟨V₁, V₂, M, _, _, _, hPM, hRM⟩ := adjAt_iff_exists_parts.mp hR
  have hV1 : insert z V₁ = C :=
    (P.partOf_eq_of_mem (hPM ▸ Multiset.mem_cons_self _ _) (Set.mem_insert z V₁)).symm.trans hPz
  have hV2_mem : V₂ ∈ A ::ₘ B ::ₘ 0 := by
    have hadd : C ::ₘ (V₂ ::ₘ M) = C ::ₘ (A ::ₘ B ::ₘ 0) := by
      calc
        C ::ₘ (V₂ ::ₘ M) = insert z V₁ ::ₘ V₂ ::ₘ M := by rw [hV1]
        _ = P.parts := hPM.symm
        _ = A ::ₘ B ::ₘ C ::ₘ 0 := hP
        _ = C ::ₘ (A ::ₘ B ::ₘ 0) := by
          rw [Multiset.cons_swap B C 0, Multiset.cons_swap A C (B ::ₘ 0)]
    exact (Multiset.cons_inj_right C).mp hadd ▸ Multiset.mem_cons_self V₂ M
  have hRmem : insert z V₂ ∈ R.parts :=
    hRM ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  rcases Multiset.mem_cons.mp hV2_mem with h2 | h2
  · rw [h2] at hRmem
    exact R.not_adj_of_mem_same_part hRmem (Set.mem_insert z A) (Set.mem_insert_of_mem z ha) hza
  · rw [Multiset.mem_singleton.mp h2] at hRmem
    exact R.not_adj_of_mem_same_part hRmem (Set.mem_insert z B) (Set.mem_insert_of_mem z hb) hzb

/-- Structural lemma for trees with `|X| = 2`: if `X = {u, w}` (`u ≠ w`), there is a unique
common neighbor `v ∈ Y` of `u` and `w`, and every `y ∈ Y \ {v}` is a degree-`1` leaf adjacent to a
unique endpoint in `{u, w}`. -/
theorem existsUnique_common_adj_of_card_treeSmallerPart_eq_two {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {u w : V} (huw : u ≠ w)
    (hX : (treeSmallerPart hT : Set V) = {u, w}) :
    ∃ v ∈ treeLargerPart hT,
      T.Adj u v ∧ T.Adj w v ∧
      (∀ v' : V, T.Adj u v' ∧ T.Adj w v' → v' = v) ∧
      (∀ y ∈ treeLargerPart hT, y ≠ v →
        (T.Adj y u ∧ ¬ T.Adj y w ∧ ∀ z : V, T.Adj y z ↔ z = u) ∨
        (T.Adj y w ∧ ¬ T.Adj y u ∧ ∀ z : V, T.Adj y z ↔ z = w)) := by
  have huX : u ∈ treeSmallerPart hT := by
    rw [← Finset.mem_coe, hX]; exact Set.mem_insert u _
  have hwX : w ∈ treeSmallerPart hT := by
    rw [← Finset.mem_coe, hX]; exact Set.mem_insert_of_mem u rfl
  have hdisj := Finset.disjoint_left.mp (disjoint_treeSmallerPart_treeLargerPart hT)
  have hmem_X_of_adj_Y : ∀ {a b : V}, a ∈ treeLargerPart hT → T.Adj a b → b = u ∨ b = w := by
    intro a b ha hadj
    rcases (isBipartiteWith_treeParts hT).mem_of_adj hadj with ⟨hb, _⟩ | ⟨_, hb⟩
    · exact False.elim (hdisj hb ha)
    · exact Set.mem_insert_iff.mp (hX ▸ Finset.mem_coe.mpr hb)
  have hmem_Y_of_adj_X : ∀ {a b : V}, a ∈ treeSmallerPart hT → T.Adj a b →
      b ∈ treeLargerPart hT := by
    intro a b ha hadj
    rcases (isBipartiteWith_treeParts hT).mem_of_adj hadj with ⟨_, hb⟩ | ⟨ha', _⟩
    · exact hb
    · exact False.elim (hdisj ha ha')
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath u w
  rcases p with _ | @⟨_, v, _, huv, p₁⟩
  · exact (huw rfl).elim
  have hvY : v ∈ treeLargerPart hT := hmem_Y_of_adj_X huX huv
  have hvw_ne : v ≠ w := fun h ↦ hdisj hwX (h ▸ hvY)
  rcases p₁ with _ | @⟨_, w', _, hvw', p₂⟩
  · exact (hvw_ne rfl).elim
  have hw'X : w' = u ∨ w' = w := hmem_X_of_adj_Y hvY hvw'
  have huw' : u ≠ w' := by
    have hnodup := hp.support_nodup
    rw [Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnodup
    intro heq
    exact hnodup.1 (List.mem_cons_of_mem v (heq ▸ p₂.start_mem_support))
  have hw'eq : w' = w := hw'X.resolve_left huw'.symm
  have hwv : T.Adj w v := (hw'eq ▸ hvw').symm
  have huniq : ∀ v' : V, T.Adj u v' ∧ T.Adj w v' → v' = v := by
    intro v' ⟨huv', hwv'⟩
    have huv_ne : u ≠ v := huv.ne
    have hvw_ne' : v ≠ w := hwv.symm.ne
    have huv'_ne : u ≠ v' := huv'.ne
    have hv'w_ne : v' ≠ w := hwv'.symm.ne
    let q₁ : T.Path u w :=
      ⟨Walk.cons huv (Walk.cons hwv.symm Walk.nil), by
        rw [Walk.isPath_def]; simp [huv_ne, huw, hvw_ne']⟩
    let q₂ : T.Path u w :=
      ⟨Walk.cons huv' (Walk.cons hwv'.symm Walk.nil), by
        rw [Walk.isPath_def]; simp [huv'_ne, huw, hv'w_ne]⟩
    exact (congr_arg Walk.snd
      (Subtype.mk.inj ((hT.isAcyclic.subsingleton_path u w).elim q₁ q₂))).symm
  refine ⟨v, hvY, huv, hwv, huniq, fun y hyY hyv ↦ ?_⟩
  have hyu_ne : y ≠ u := fun h ↦ hdisj (h ▸ huX) hyY
  obtain ⟨q, _⟩ := hT.connected.exists_isPath y u
  have hq_adj : T.Adj y q.snd := q.adj_snd (Walk.not_nil_of_ne hyu_ne)
  rcases hmem_X_of_adj_Y hyY hq_adj with hqu | hqw
  · have hyu : T.Adj y u := hqu ▸ hq_adj
    have hyw : ¬ T.Adj y w := fun h ↦ hyv (huniq y ⟨hyu.symm, h.symm⟩)
    exact Or.inl ⟨hyu, hyw, fun z ↦ ⟨fun hyz ↦
      (hmem_X_of_adj_Y hyY hyz).resolve_right fun hzw ↦ hyw (hzw ▸ hyz), fun hzu ↦ hzu ▸ hyu⟩⟩
  · have hyw : T.Adj y w := hqw ▸ hq_adj
    by_cases hyu : T.Adj y u
    · exact False.elim (hyv (huniq y ⟨hyu.symm, hyw.symm⟩))
    · exact Or.inr ⟨hyw, hyu, fun z ↦ ⟨fun hyz ↦
        (hmem_X_of_adj_Y hyY hyz).resolve_left fun hzu ↦ hyu (hzu ▸ hyz),
        fun hzw ↦ hzw ▸ hyw⟩⟩

/-- Exact degree `(bellGraph T 3).degree (treeBipartitionNeighbor hT x) = n - 1` for a leaf
`x ∈ Y \ {v}` adjacent to `u` when `X = {u, w}` and `6 ≤ n`. -/
theorem degree_treeBipartitionNeighbor_leaf_eq {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 6 ≤ Fintype.card V)
    {u w v x : V} (huw : u ≠ w) (hX : (treeSmallerPart hT : Set V) = {u, w})
    (hvY : v ∈ treeLargerPart hT) (huv : T.Adj u v) (hwv : T.Adj w v)
    (hxY : x ∈ treeLargerPart hT) (hxv : x ≠ v) (hxu : T.Adj x u) (hxw : ¬ T.Adj x w)
    [Fintype ((bellGraph T 3).neighborSet (treeBipartitionNeighbor hT x))] :
    (bellGraph T 3).degree (treeBipartitionNeighbor hT x) = Fintype.card V - 1 := by
  rw [degree_eq_ncard_neighborSet]
  classical
  let Z := treeBipartition hT
  let Zx := treeBipartitionNeighbor hT x
  have hXcard : (treeSmallerPart hT).card = 2 := by
    rw [← Set.ncard_coe_finset, hX, Set.ncard_pair huw]
  have hsum := card_treeSmallerPart_add_treeLargerPart hT
  have hYcard : 4 ≤ (treeLargerPart hT).card := by omega
  have hdisj := Finset.disjoint_left.mp (disjoint_treeSmallerPart_treeLargerPart hT)
  have hxX : x ∉ treeSmallerPart hT := fun h ↦ hdisj h hxY
  have huX : u ∈ treeSmallerPart hT := by rw [← Finset.mem_coe, hX]; exact Set.mem_insert u _
  have hwX : w ∈ treeSmallerPart hT := by
    rw [← Finset.mem_coe, hX]; exact Set.mem_insert_of_mem u rfl
  have hwx_ne : w ≠ x := fun h ↦ hxX (h ▸ hwX)
  have hux_ne : u ≠ x := fun h ↦ hxX (h ▸ huX)
  have hZxparts : Zx.parts =
      ((treeLargerPart hT : Set V) \ {x}) ::ₘ ({x} : Set V) ::ₘ
        (treeSmallerPart hT : Set V) ::ₘ 0 := by
    dsimp only [Zx]
    rw [parts_treeBipartitionNeighbor_eq hT (by omega) (by omega) x,
      treeBipartition_partOf_eq hT x, ite_eq_right hxX, ite_eq_right hxX]
  have hx_part_mem : ({x} : Set V) ∈ Zx.parts :=
    hZxparts ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  have hZx_partOf_w : Zx.partOf w = (treeSmallerPart hT : Set V) :=
    Zx.partOf_eq_of_mem (hZxparts ▸ Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))) hwX
  have hZx_partOf_u : Zx.partOf u = (treeSmallerPart hT : Set V) :=
    Zx.partOf_eq_of_mem (hZxparts ▸ Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))) huX
  have hZx_partOf_y : ∀ {y : V}, y ∈ treeLargerPart hT → y ≠ x →
      Zx.partOf y = (treeLargerPart hT : Set V) \ {x} := fun hyY hyx ↦
    Zx.partOf_eq_of_mem (hZxparts ▸ Multiset.mem_cons_self _ _) ⟨hyY, hyx⟩
  have hindY : T.IsIndepSet (treeLargerPart hT : Set V) :=
    Z.isIndepSet_of_mem ((treeBipartition_parts_eq hT).symm ▸
      Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hw_indep : T.IsIndepSet (insert w ({x} : Set V)) := by
    intro a ha b hb hne hadj
    rcases Set.mem_insert_iff.mp ha with rfl | hax <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbx
    · exact hne rfl
    · exact hxw ((Set.mem_singleton_iff.mp hbx ▸ hadj).symm)
    · exact hxw (Set.mem_singleton_iff.mp hax ▸ hadj)
    · exact hne ((Set.mem_singleton_iff.mp hax).trans (Set.mem_singleton_iff.mp hbx).symm)
  let Rw : StablePartition T 3 :=
    Zx.moveVertex w {x} hx_part_mem (Set.mem_singleton_iff.not.mpr hwx_ne) hw_indep
  have hRw_adj : AdjAt T 3 w Zx Rw := by
    rw [Zx.adjAt_moveVertex_iff]
    intro h
    have hu_mem : u ∈ Zx.partOf w \ {w} := ⟨hZx_partOf_w ▸ huX, huw⟩
    rw [h, Set.mem_singleton_iff] at hu_mem
    exact hux_ne hu_mem
  have hy_indep : ∀ y ∈ treeLargerPart hT, T.IsIndepSet (insert y ({x} : Set V)) := by
    intro y hyY a ha b hb hne hadj
    have haY : a ∈ (treeLargerPart hT : Set V) :=
      (Set.mem_insert_iff.mp ha).elim (fun h ↦ h ▸ hyY) (fun h ↦ Set.mem_singleton_iff.mp h ▸ hxY)
    have hbY : b ∈ (treeLargerPart hT : Set V) :=
      (Set.mem_insert_iff.mp hb).elim (fun h ↦ h ▸ hyY) (fun h ↦ Set.mem_singleton_iff.mp h ▸ hxY)
    exact hindY haY hbY hne hadj
  let Ry : ∀ y ∈ (treeLargerPart hT).erase x, StablePartition T 3 := fun y hy ↦
    Zx.moveVertex y {x} hx_part_mem
      (Set.mem_singleton_iff.not.mpr (Finset.mem_erase.mp hy).1)
      (hy_indep y (Finset.mem_erase.mp hy).2)
  have hRy_adj : ∀ y (hy : y ∈ (treeLargerPart hT).erase x), AdjAt T 3 y Zx (Ry y hy) := by
    intro y hy
    rw [Zx.adjAt_moveVertex_iff]
    intro h
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hyY : y ∈ treeLargerPart hT := (Finset.mem_erase.mp hy).2
    rw [hZx_partOf_y hyY hyx] at h
    have hcard_eq := congr_arg Set.ncard h
    have hcoe : ((((treeLargerPart hT).erase x).erase y : Finset V) : Set V) =
        ((treeLargerPart hT : Set V) \ {x}) \ {y} := by
      ext z; simp [and_comm]
    rw [← hcoe, Set.ncard_coe_finset, Finset.card_erase_of_mem hy,
      Finset.card_erase_of_mem hxY, Set.ncard_singleton] at hcard_eq
    omega
  have hZ_adj : AdjAt T 3 x Zx Z :=
    ((adjAt_treeBipartitionNeighbor_iff hT x).mpr
      (treeBipartition_partOf_ne_singleton hT (by omega) x)).symm
  have hu_nadj :=
    not_adjAt_of_parts_three_adj hZxparts hZx_partOf_u ⟨hvY, hxv.symm⟩ rfl huv hxu.symm
  let imgFinset : Finset (StablePartition T 3) :=
    ((treeLargerPart hT).erase x).attach.image fun y ↦ Ry y.1 y.2
  have hZp : Z.partOf x = (treeLargerPart hT : Set V) := by
    rw [treeBipartition_partOf_eq hT x, ite_eq_right hxX]
  have hZ_nmem_img : Z ∉ imgFinset := by
    intro hm
    obtain ⟨⟨y, hy⟩, _, heq⟩ := Finset.mem_image.mp hm
    have hpx := congr_arg (fun S : StablePartition T 3 ↦ (S.partOf x).ncard) heq
    have hRp : (Ry y hy).partOf x = insert y ({x} : Set V) :=
      Zx.partOf_moveVertex_of_mem_target _ _ _ _ _ (Set.mem_singleton x)
    rw [hZp, hRp, Set.ncard_coe_finset, Set.ncard_pair (Finset.mem_erase.mp hy).1] at hpx
    omega
  have hZ_ne_Rw : Z ≠ Rw := by
    intro heq
    have hpx := congr_arg (fun S : StablePartition T 3 ↦ (S.partOf x).ncard) heq
    have hRp : Rw.partOf x = insert w ({x} : Set V) :=
      Zx.partOf_moveVertex_of_mem_target _ _ _ _ _ (Set.mem_singleton x)
    rw [hZp, hRp, Set.ncard_coe_finset, Set.ncard_pair hwx_ne] at hpx
    omega
  have hRw_nmem_img : Rw ∉ imgFinset := by
    intro hm
    obtain ⟨⟨y, hy⟩, _, heq⟩ := Finset.mem_image.mp hm
    have hpart_Rw : Rw.partOf u = Zx.partOf w \ {w} :=
      Zx.partOf_moveVertex_of_mem_partOf w {x} hx_part_mem
        (Set.mem_singleton_iff.not.mpr hwx_ne) hw_indep (hZx_partOf_w ▸ huX) huw
    have hu_nmem_y : u ∉ Zx.partOf y := by
      rw [hZx_partOf_y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1]
      exact fun h ↦ hdisj huX h.1
    have hpart_Ry : (Ry y hy).partOf u = Zx.partOf u :=
      Zx.partOf_moveVertex_of_notMem y {x} hx_part_mem
        (Set.mem_singleton_iff.not.mpr (Finset.mem_erase.mp hy).1)
        (hy_indep y (Finset.mem_erase.mp hy).2) hu_nmem_y (Set.mem_singleton_iff.not.mpr hux_ne)
    have hpu := congr_arg (fun S : StablePartition T 3 ↦ w ∈ S.partOf u) heq
    rw [hpart_Rw, hpart_Ry, hZx_partOf_u] at hpu
    exact ((eq_iff_iff.mp hpu).mp (Finset.mem_coe.mpr hwX)).2 rfl
  have hRy_inj : Function.Injective (fun y : {y : V // y ∈ (treeLargerPart hT).erase x} ↦
      Ry y.1 y.2) := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
    have hpx := congr_arg (fun S : StablePartition T 3 ↦ S.partOf x) heq
    have hp1 : (Ry y₁ hy₁).partOf x = insert y₁ ({x} : Set V) :=
      Zx.partOf_moveVertex_of_mem_target _ _ _ _ _ (Set.mem_singleton x)
    have hp2 : (Ry y₂ hy₂).partOf x = insert y₂ ({x} : Set V) :=
      Zx.partOf_moveVertex_of_mem_target _ _ _ _ _ (Set.mem_singleton x)
    rw [hp1, hp2] at hpx
    have hy12 : y₁ = y₂ := (Set.mem_insert_iff.mp (hpx ▸ Set.mem_insert y₁ _)).resolve_right
      (Finset.mem_erase.mp hy₁).1
    exact Subtype.ext hy12
  have hnf : (bellGraph T 3).neighborSet Zx =
      ((insert Z (insert Rw imgFinset) : Finset (StablePartition T 3)) :
        Set (StablePartition T 3)) := by
    ext R
    simp only [mem_neighborSet, bellGraph_adj, Finset.coe_insert, Set.mem_insert_iff,
      Finset.mem_coe, imgFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨z, hz⟩
      have hcov := Finset.mem_union.mp ((treeSmallerPart_union_treeLargerPart hT).symm ▸
        Finset.mem_univ z)
      rcases hcov with hzX | hzY
      · have hz_uw : z = u ∨ z = w := Set.mem_insert_iff.mp (hX ▸ Finset.mem_coe.mpr hzX)
        rcases hz_uw with rfl | hzw
        · exact False.elim (hu_nadj R hz)
        · exact Or.inr (Or.inl (subsingleton_adjAt_tree hT Zx w (hzw ▸ hz) hRw_adj))
      · by_cases hzx : z = x
        · subst hzx
          exact Or.inl (subsingleton_adjAt_tree hT Zx z hz hZ_adj)
        · have hz_er : z ∈ (treeLargerPart hT).erase x := Finset.mem_erase.mpr ⟨hzx, hzY⟩
          exact Or.inr (Or.inr
            ⟨z, hz_er, (subsingleton_adjAt_tree hT Zx z hz (hRy_adj z hz_er)).symm⟩)
    · rintro (rfl | rfl | ⟨y, hy, rfl⟩)
      · exact ⟨x, hZ_adj⟩
      · exact ⟨w, hRw_adj⟩
      · exact ⟨y, hRy_adj y hy⟩
  rw [hnf, Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [hZ_ne_Rw, hZ_nmem_img]),
    Finset.card_insert_of_notMem hRw_nmem_img, Finset.card_image_of_injective _ hRy_inj,
    Finset.card_attach, Finset.card_erase_of_mem hxY]
  omega

/-- Upper bound `(bellGraph T 3).degree (treeBipartitionNeighbor hT w) ≤ n - 2` when `X = {u, w}`
and `6 ≤ n`. -/
theorem degree_treeBipartitionNeighbor_smallerPart_le {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 6 ≤ Fintype.card V)
    {u w v : V} (huw : u ≠ w) (hX : (treeSmallerPart hT : Set V) = {u, w})
    (hvY : v ∈ treeLargerPart hT) (huv : T.Adj u v) (hwv : T.Adj w v)
    [Fintype ((bellGraph T 3).neighborSet (treeBipartitionNeighbor hT w))] :
    (bellGraph T 3).degree (treeBipartitionNeighbor hT w) ≤ Fintype.card V - 2 := by
  rw [degree_eq_ncard_neighborSet]
  classical
  let Z := treeBipartition hT
  let Zw := treeBipartitionNeighbor hT w
  have hXcard : (treeSmallerPart hT).card = 2 := by
    rw [← Set.ncard_coe_finset, hX, Set.ncard_pair huw]
  have hsum := card_treeSmallerPart_add_treeLargerPart hT
  have hYcard : 4 ≤ (treeLargerPart hT).card := by omega
  have huX : u ∈ treeSmallerPart hT := by rw [← Finset.mem_coe, hX]; exact Set.mem_insert u _
  have hwX : w ∈ treeSmallerPart hT := by
    rw [← Finset.mem_coe, hX]; exact Set.mem_insert_of_mem u rfl
  have hZwparts : Zw.parts =
      ((treeSmallerPart hT : Set V) \ {w}) ::ₘ ({w} : Set V) ::ₘ
        (treeLargerPart hT : Set V) ::ₘ 0 := by
    dsimp only [Zw]
    rw [parts_treeBipartitionNeighbor_eq hT (by omega) (by omega) w,
      treeBipartition_partOf_eq hT w, ite_eq_left hwX, ite_eq_left hwX]
  have hZw_partOf_v : Zw.partOf v = (treeLargerPart hT : Set V) :=
    Zw.partOf_eq_of_mem (hZwparts ▸ Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))) hvY
  have hv_nadj :=
    not_adjAt_of_parts_three_adj hZwparts hZw_partOf_v ⟨huX, huw⟩ rfl huv.symm hwv.symm
  have hZ_adj_w : AdjAt T 3 w Zw Z :=
    ((adjAt_treeBipartitionNeighbor_iff hT w).mpr
      (treeBipartition_partOf_ne_singleton hT (by omega) w)).symm
  have hZ_adj_u : AdjAt T 3 u Zw Z := by
    have heq : treeBipartitionNeighbor hT u = Zw :=
      (treeBipartitionNeighbor_eq_iff hT (by omega)).mpr (Or.inr ⟨huX, hwX, hXcard⟩)
    rw [← heq]
    exact ((adjAt_treeBipartitionNeighbor_iff hT u).mpr
      (treeBipartition_partOf_ne_singleton hT (by omega) u)).symm
  let S : Finset (StablePartition T 3) := (Set.toFinite ((bellGraph T 3).neighborSet Zw)).toFinset
  have hS_eq : (S : Set (StablePartition T 3)) = (bellGraph T 3).neighborSet Zw :=
    Set.Finite.coe_toFinset _
  rw [← hS_eq, Set.ncard_coe_finset]
  have hmem_erase : ∀ R ∈ S.erase Z, ∃ z ∈ (treeLargerPart hT).erase v, AdjAt T 3 z Zw R := by
    intro R hR
    have hRZ : R ≠ Z := (Finset.mem_erase.mp hR).1
    have hRS : (bellGraph T 3).Adj Zw R := by
      have hm := (Finset.mem_erase.mp hR).2
      rw [← Finset.mem_coe, hS_eq] at hm
      exact hm
    obtain ⟨z, hz⟩ := (bellGraph_adj).mp hRS
    have hcov := Finset.mem_union.mp ((treeSmallerPart_union_treeLargerPart hT).symm ▸
      Finset.mem_univ z)
    rcases hcov with hzX | hzY
    · have hz_uw : z = u ∨ z = w := Set.mem_insert_iff.mp (hX ▸ Finset.mem_coe.mpr hzX)
      rcases hz_uw with hzu | hzw
      · exact False.elim (hRZ (subsingleton_adjAt_tree hT Zw u (hzu ▸ hz) hZ_adj_u))
      · exact False.elim (hRZ (subsingleton_adjAt_tree hT Zw w (hzw ▸ hz) hZ_adj_w))
    · exact ⟨z, Finset.mem_erase.mpr ⟨fun h ↦ hv_nadj R (h ▸ hz), hzY⟩, hz⟩
  let f : {R : StablePartition T 3 // R ∈ S.erase Z} →
      {z : V // z ∈ (treeLargerPart hT).erase v} := fun R ↦
    ⟨(hmem_erase R.1 R.2).choose, (hmem_erase R.1 R.2).choose_spec.1⟩
  have hinj : Function.Injective f := fun R₁ R₂ heq ↦ by
    have h₁ : AdjAt T 3 (f R₁).1 Zw R₁.1 := (hmem_erase R₁.1 R₁.2).choose_spec.2
    have h₂ : AdjAt T 3 (f R₁).1 Zw R₂.1 := by
      have hval : (f R₁).1 = (f R₂).1 := congr_arg Subtype.val heq
      rw [hval]
      exact (hmem_erase R₂.1 R₂.2).choose_spec.2
    exact Subtype.ext (subsingleton_adjAt_tree hT Zw (f R₁).1 h₁ h₂)
  have hle_er : (S.erase Z).card ≤ ((treeLargerPart hT).erase v).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  have hle_S : S.card ≤ (S.erase Z).card + 1 := by
    have hsub : S ⊆ insert Z (S.erase Z) := fun R hR ↦ by
      by_cases hRZ : R = Z
      · rw [hRZ]; exact Finset.mem_insert_self Z _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hRZ, hR⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le Z (S.erase Z))
  rw [Finset.card_erase_of_mem hvY] at hle_er
  omega

/-! ### Degree Classification (`lem:degree-classification`) and Isomorphism Invariance -/

private theorem card_bellGraph_tree_ge_sixteen {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 6 ≤ Fintype.card V) [Fintype (StablePartition T 3)] :
    16 ≤ Fintype.card (StablePartition T 3) := by
  rw [card_stablePartition_tree hT (by omega)]
  have hpow : 4 ≤ Fintype.card V - 2 := by omega
  calc
    16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ (Fintype.card V - 2) := Nat.pow_le_pow_right (by omega) hpow

private theorem card_treeSmallerPart_eq_one_imp {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 6 ≤ Fintype.card V)
    [Fintype (StablePartition T 3)] [∀ P, Fintype ((bellGraph T 3).neighborSet P)]
    (hX1 : (treeSmallerPart hT).card = 1) :
    (degreeSequence (bellGraph T 3))[0]'(by
        simp [card_stablePartition_tree hT (by omega)]) =
      (degreeSequence (bellGraph T 3))[2 ^ (Fintype.card V - 2) - 1]'(by
        simp [card_stablePartition_tree hT (by omega)]) := by
  have hcard : Fintype.card (StablePartition T 3) = 2 ^ (Fintype.card V - 2) :=
    card_stablePartition_tree hT (by omega)
  have hpos : 0 < Fintype.card (StablePartition T 3) := by rw [hcard]; exact Nat.two_pow_pos _
  have heq_idx :
      (degreeSequence (bellGraph T 3))[2 ^ (Fintype.card V - 2) - 1]'(by simp [hcard]) =
      (degreeSequence (bellGraph T 3))[Fintype.card (StablePartition T 3) - 1]'(by
        rw [length_degreeSequence]; omega) := by
    congr 1; rw [hcard]
  rw [heq_idx, degreeSequence_zero_eq_last_iff _ hpos]
  intro P Q
  obtain ⟨c, rfl⟩ := exists_eq_starGraph_of_card_treeSmallerPart_eq_one hT (by omega) hX1
  have hreg := isRegularOfDegree_bellGraph_star c (by omega)
  rw [hreg P, hreg Q]

private theorem card_treeSmallerPart_eq_two_imp {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 6 ≤ Fintype.card V)
    [Fintype (StablePartition T 3)] [∀ P, Fintype ((bellGraph T 3).neighborSet P)]
    (hX2 : (treeSmallerPart hT).card = 2) :
    (degreeSequence (bellGraph T 3))[0]'(by
        simp [card_stablePartition_tree hT (by omega)]) =
      (degreeSequence (bellGraph T 3))[1]'(by
        have := card_bellGraph_tree_ge_sixteen hT hn; rw [length_degreeSequence]; omega) ∧
     (degreeSequence (bellGraph T 3))[2 ^ (Fintype.card V - 2) - 1]'(by
        simp [card_stablePartition_tree hT (by omega)]) <
      (degreeSequence (bellGraph T 3))[0]'(by
        simp [card_stablePartition_tree hT (by omega)]) := by
  classical
  have hcard : Fintype.card (StablePartition T 3) = 2 ^ (Fintype.card V - 2) :=
    card_stablePartition_tree hT (by omega)
  have h16 := card_bellGraph_tree_ge_sixteen hT hn
  have hpos : 0 < Fintype.card (StablePartition T 3) := by omega
  have h2 : 2 ≤ Fintype.card (StablePartition T 3) := by omega
  have hsum := card_treeSmallerPart_add_treeLargerPart hT
  obtain ⟨u₀, w₀, huw₀, hXeq⟩ := Finset.card_eq_two.mp hX2
  have hXset₀ : (treeSmallerPart hT : Set V) = {u₀, w₀} := by rw [hXeq]; simp
  obtain ⟨v, hvY, huv₀, hwv₀, _, hleaf⟩ :=
    existsUnique_common_adj_of_card_treeSmallerPart_eq_two hT huw₀ hXset₀
  have hYer : ((treeLargerPart hT).erase v).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvY]; omega)
  obtain ⟨x, hx_er⟩ := hYer
  have hxv : x ≠ v := (Finset.mem_erase.mp hx_er).1
  have hxY : x ∈ treeLargerPart hT := (Finset.mem_erase.mp hx_er).2
  obtain ⟨u, w, huw, hXset, huv, hwv, hxu, hxw⟩ :
      ∃ u w : V, u ≠ w ∧ (treeSmallerPart hT : Set V) = {u, w} ∧
        T.Adj u v ∧ T.Adj w v ∧ T.Adj x u ∧ ¬ T.Adj x w := by
    rcases hleaf x hxY hxv with ⟨hxu, hxw, _⟩ | ⟨hxw, hxu, _⟩
    · exact ⟨u₀, w₀, huw₀, hXset₀, huv₀, hwv₀, hxu, hxw⟩
    · exact ⟨w₀, u₀, huw₀.symm, by rw [hXset₀, Set.pair_comm], hwv₀, huv₀, hxw, hxu⟩
  have hmax : ∀ P : StablePartition T 3, (bellGraph T 3).degree P ≤ Fintype.card V - 1 := by
    intro P
    by_cases hPZ : P = treeBipartition hT
    · subst hPZ; rw [degree_treeBipartition_eq hT hn, ite_eq_right (by omega)]
    · exact degree_bellGraph_tree_le_sub_one_of_empty_notMem hT
        (fun hm ↦ hPZ (eq_treeBipartition_of_empty_mem hT hm))
  have hZ_deg : (bellGraph T 3).degree (treeBipartition hT) = Fintype.card V - 1 := by
    rw [degree_treeBipartition_eq hT hn, ite_eq_right (by omega)]
  have hZx_deg : (bellGraph T 3).degree (treeBipartitionNeighbor hT x) = Fintype.card V - 1 := by
    let _ : Fintype ((bellGraph T 3).neighborSet (treeBipartitionNeighbor hT x)) :=
      Fintype.ofFinite _
    rw [degree_eq_ncard_neighborSet, ← degree_eq_ncard_neighborSet]
    exact degree_treeBipartitionNeighbor_leaf_eq hT hn huw hXset hvY huv hwv hxY hxv hxu hxw
  have hZ_ne_Zx : treeBipartition hT ≠ treeBipartitionNeighbor hT x :=
    ((adjAt_treeBipartitionNeighbor_iff hT x).mpr
      (treeBipartition_partOf_ne_singleton hT (by omega) x)).ne
  have hd0 : (degreeSequence (bellGraph T 3))[0]'(by simp [hcard]) = Fintype.card V - 1 :=
    (degreeSequence_zero_eq_iff _ hpos (Fintype.card V - 1)).mpr
      ⟨⟨treeBipartition hT, hZ_deg⟩, hmax⟩
  have h01 : (degreeSequence (bellGraph T 3))[0]'(by simp [hcard]) =
      (degreeSequence (bellGraph T 3))[1]'(by rw [length_degreeSequence]; omega) :=
    (degreeSequence_zero_eq_one_iff _ h2).mpr
      ⟨treeBipartition hT, treeBipartitionNeighbor hT x, hZ_ne_Zx,
        hZ_deg.trans hd0.symm, hZx_deg.trans hd0.symm⟩
  have hZw_le : (bellGraph T 3).degree (treeBipartitionNeighbor hT w) ≤ Fintype.card V - 2 := by
    let _ : Fintype ((bellGraph T 3).neighborSet (treeBipartitionNeighbor hT w)) :=
      Fintype.ofFinite _
    rw [degree_eq_ncard_neighborSet, ← degree_eq_ncard_neighborSet]
    exact degree_treeBipartitionNeighbor_smallerPart_le hT hn huw hXset hvY huv hwv
  have hidx : (degreeSequence (bellGraph T 3))[2 ^ (Fintype.card V - 2) - 1]'(by simp [hcard]) =
      (degreeSequence (bellGraph T 3))[Fintype.card (StablePartition T 3) - 1]'(by
        rw [length_degreeSequence]; omega) := by
    congr 1; rw [hcard]
  have hlast_le := degreeSequence_last_le_degree (bellGraph T 3) hpos (treeBipartitionNeighbor hT w)
  rw [← hidx] at hlast_le
  exact ⟨h01, by omega⟩

private theorem three_le_card_treeSmallerPart_imp {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 6 ≤ Fintype.card V)
    [Fintype (StablePartition T 3)] [∀ P, Fintype ((bellGraph T 3).neighborSet P)]
    (hX3 : 3 ≤ (treeSmallerPart hT).card) :
    (degreeSequence (bellGraph T 3))[1]'(by
        have := card_bellGraph_tree_ge_sixteen hT hn; rw [length_degreeSequence]; omega) <
      (degreeSequence (bellGraph T 3))[0]'(by
        simp [card_stablePartition_tree hT (by omega)]) := by
  have h16 := card_bellGraph_tree_ge_sixteen hT hn
  have h2 : 2 ≤ Fintype.card (StablePartition T 3) := by omega
  have hle10 := degreeSequence_one_le_zero (bellGraph T 3) h2
  by_contra hnot
  have h01 : (degreeSequence (bellGraph T 3))[0]'(by rw [length_degreeSequence]; omega) =
      (degreeSequence (bellGraph T 3))[1]'(by rw [length_degreeSequence]; omega) := by omega
  have hZ_deg : (bellGraph T 3).degree (treeBipartition hT) = Fintype.card V := by
    rw [degree_treeBipartition_eq hT hn, ite_eq_left hX3]
  have hd0 : (degreeSequence (bellGraph T 3))[0]'(by rw [length_degreeSequence]; omega) =
      Fintype.card V :=
    (degreeSequence_zero_eq_iff _ (by omega) (Fintype.card V)).mpr
      ⟨⟨treeBipartition hT, hZ_deg⟩, fun P ↦ degree_bellGraph_tree_le hT P⟩
  obtain ⟨P, Q, hPQ, hPdeg, hQdeg⟩ := (degreeSequence_zero_eq_one_iff _ h2).mp h01
  rw [hd0] at hPdeg hQdeg
  have hPZ : P = treeBipartition hT := by
    by_contra hne
    have hP_le := degree_bellGraph_tree_le_sub_one_of_empty_notMem hT
      (fun hm ↦ hne (eq_treeBipartition_of_empty_mem hT hm))
    omega
  have hQZ : Q = treeBipartition hT := by
    by_contra hne
    have hQ_le := degree_bellGraph_tree_le_sub_one_of_empty_notMem hT
      (fun hm ↦ hne (eq_treeBipartition_of_empty_mem hT hm))
    omega
  exact hPQ (hPZ.trans hQZ.symm)

private theorem degreeSequence_last_le_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 6 ≤ Fintype.card V)
    [Fintype (StablePartition T 3)] [∀ P, Fintype ((bellGraph T 3).neighborSet P)] :
    (degreeSequence (bellGraph T 3))[2 ^ (Fintype.card V - 2) - 1]'(by
        simp [card_stablePartition_tree hT (by omega)]) ≤
      (degreeSequence (bellGraph T 3))[1]'(by
        have := card_bellGraph_tree_ge_sixteen hT hn; rw [length_degreeSequence]; omega) := by
  have h16 := card_bellGraph_tree_ge_sixteen hT hn
  have hcard := card_stablePartition_tree hT (by omega)
  have hidx : (degreeSequence (bellGraph T 3))[2 ^ (Fintype.card V - 2) - 1]'(by simp [hcard]) =
      (degreeSequence (bellGraph T 3))[Fintype.card (StablePartition T 3) - 1]'(by
        rw [length_degreeSequence]; omega) := by
    congr 1; rw [hcard]
  obtain ⟨P, hP⟩ := (mem_degreeSequence_iff (bellGraph T 3)).mp
    (List.getElem_mem (by rw [length_degreeSequence]; omega :
      1 < (degreeSequence (bellGraph T 3)).length))
  rw [hidx, ← hP]
  exact degreeSequence_last_le_degree _ (by omega) P

private theorem card_treeSmallerPart_trichotomy {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 6 ≤ Fintype.card V) :
    (treeSmallerPart hT).card = 1 ∨ (treeSmallerPart hT).card = 2 ∨
      3 ≤ (treeSmallerPart hT).card := by
  have hpos : 1 ≤ (treeSmallerPart hT).card :=
    Finset.card_pos.mpr (treeSmallerPart_nonempty hT (by omega))
  omega

/-- `lem:degree-classification` (i): for a finite tree `T` of order `n ≥ 6`, `|X| = 1` iff
`d₁ = d_{2^{n-2}}` in `B_3(T)`. -/
theorem card_treeSmallerPart_eq_one_iff_degreeSequence {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 6 ≤ Fintype.card V)
    [Fintype (StablePartition T 3)] [∀ P, Fintype ((bellGraph T 3).neighborSet P)] :
    (treeSmallerPart hT).card = 1 ↔
      (degreeSequence (bellGraph T 3))[0]'(by
          simp [card_stablePartition_tree hT (by omega)]) =
        (degreeSequence (bellGraph T 3))[2 ^ (Fintype.card V - 2) - 1]'(by
          simp [card_stablePartition_tree hT (by omega)]) := by
  refine ⟨card_treeSmallerPart_eq_one_imp hT hn, fun heq ↦ ?_⟩
  rcases card_treeSmallerPart_trichotomy hT hn with h1 | h2 | h3
  · exact h1
  · have := (card_treeSmallerPart_eq_two_imp hT hn h2).2; omega
  · have hlt := three_le_card_treeSmallerPart_imp hT hn h3
    have hle := degreeSequence_last_le_one hT hn
    omega

/-- `lem:degree-classification` (ii): for a finite tree `T` of order `n ≥ 6`, `|X| = 2` iff
`d₁ = d₂ > d_{2^{n-2}}` in `B_3(T)`. -/
theorem card_treeSmallerPart_eq_two_iff_degreeSequence {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 6 ≤ Fintype.card V)
    [Fintype (StablePartition T 3)] [∀ P, Fintype ((bellGraph T 3).neighborSet P)] :
    (treeSmallerPart hT).card = 2 ↔
      ((degreeSequence (bellGraph T 3))[0]'(by
          simp [card_stablePartition_tree hT (by omega)]) =
        (degreeSequence (bellGraph T 3))[1]'(by
          have := card_bellGraph_tree_ge_sixteen hT hn; rw [length_degreeSequence]; omega) ∧
       (degreeSequence (bellGraph T 3))[2 ^ (Fintype.card V - 2) - 1]'(by
          simp [card_stablePartition_tree hT (by omega)]) <
        (degreeSequence (bellGraph T 3))[0]'(by
          simp [card_stablePartition_tree hT (by omega)])) := by
  refine ⟨card_treeSmallerPart_eq_two_imp hT hn, fun ⟨h01, hlt⟩ ↦ ?_⟩
  rcases card_treeSmallerPart_trichotomy hT hn with h1 | h2 | h3
  · have := card_treeSmallerPart_eq_one_imp hT hn h1; omega
  · exact h2
  · have := three_le_card_treeSmallerPart_imp hT hn h3; omega

/-- `lem:degree-classification` (iii): for a finite tree `T` of order `n ≥ 6`, `3 ≤ |X|` iff
`d₁ > d₂` in `B_3(T)`. -/
theorem three_le_card_treeSmallerPart_iff_degreeSequence {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : 6 ≤ Fintype.card V)
    [Fintype (StablePartition T 3)] [∀ P, Fintype ((bellGraph T 3).neighborSet P)] :
    3 ≤ (treeSmallerPart hT).card ↔
      (degreeSequence (bellGraph T 3))[1]'(by
          have := card_bellGraph_tree_ge_sixteen hT hn; rw [length_degreeSequence]; omega) <
        (degreeSequence (bellGraph T 3))[0]'(by
          simp [card_stablePartition_tree hT (by omega)]) := by
  refine ⟨three_le_card_treeSmallerPart_imp hT hn, fun hlt ↦ ?_⟩
  rcases card_treeSmallerPart_trichotomy hT hn with h1 | h2 | h3
  · have heq := card_treeSmallerPart_eq_one_imp hT hn h1
    have hle := degreeSequence_last_le_one hT hn
    omega
  · have := (card_treeSmallerPart_eq_two_imp hT hn h2).1; omega
  · exact h3

/-- Combined degree classification (`lem:degree-classification`) for finite trees of order
`n ≥ 6`. -/
theorem degree_classification {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 6 ≤ Fintype.card V)
    [Fintype (StablePartition T 3)] [∀ P, Fintype ((bellGraph T 3).neighborSet P)] :
    ((treeSmallerPart hT).card = 1 ↔
        (degreeSequence (bellGraph T 3))[0]'(by
            simp [card_stablePartition_tree hT (by omega)]) =
          (degreeSequence (bellGraph T 3))[2 ^ (Fintype.card V - 2) - 1]'(by
            simp [card_stablePartition_tree hT (by omega)])) ∧
      ((treeSmallerPart hT).card = 2 ↔
        ((degreeSequence (bellGraph T 3))[0]'(by
            simp [card_stablePartition_tree hT (by omega)]) =
          (degreeSequence (bellGraph T 3))[1]'(by
            have := card_bellGraph_tree_ge_sixteen hT hn; rw [length_degreeSequence]; omega) ∧
         (degreeSequence (bellGraph T 3))[2 ^ (Fintype.card V - 2) - 1]'(by
            simp [card_stablePartition_tree hT (by omega)]) <
          (degreeSequence (bellGraph T 3))[0]'(by
            simp [card_stablePartition_tree hT (by omega)]))) ∧
      (3 ≤ (treeSmallerPart hT).card ↔
        (degreeSequence (bellGraph T 3))[1]'(by
            have := card_bellGraph_tree_ge_sixteen hT hn; rw [length_degreeSequence]; omega) <
          (degreeSequence (bellGraph T 3))[0]'(by
            simp [card_stablePartition_tree hT (by omega)])) :=
  ⟨card_treeSmallerPart_eq_one_iff_degreeSequence hT hn,
    card_treeSmallerPart_eq_two_iff_degreeSequence hT hn,
    three_le_card_treeSmallerPart_iff_degreeSequence hT hn⟩

/-- If `T₁` and `T₂` are finite trees with `3 ≤ |V(T₁)|` and `bellGraph T₁ 3 ≃g bellGraph T₂ 3`,
then `T₁` and `T₂` have the same order. -/
theorem card_eq_of_bellGraph_tree_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (hn₁ : 3 ≤ Fintype.card V₁)
    (e : bellGraph T₁ 3 ≃g bellGraph T₂ 3) :
    Fintype.card V₁ = Fintype.card V₂ := by
  have hnc1 := natCard_stablePartition_tree hT₁ (by omega)
  have hnc_eq : Nat.card (StablePartition T₁ 3) = Nat.card (StablePartition T₂ 3) :=
    Nat.card_congr e.toEquiv
  have hpos2 : 1 ≤ Fintype.card V₂ := Fintype.card_pos_iff.mpr hT₂.connected.nonempty
  rcases eq_or_lt_of_le hpos2 with h1 | h2
  · have hnc2 := natCard_stablePartition_tree_of_card_eq_one hT₂ h1.symm
    have hpow : 2 ≤ 2 ^ (Fintype.card V₁ - 2) := by
      calc
        2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (Fintype.card V₁ - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have hnc2 := natCard_stablePartition_tree hT₂ h2
    have hpow_eq : 2 ^ (Fintype.card V₁ - 2) = 2 ^ (Fintype.card V₂ - 2) := by omega
    have hsub := Nat.pow_right_injective (by omega : 2 ≤ 2) hpow_eq
    omega

private theorem treeSmallerPart_classification_iff_of_bellGraph_iso {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (hn₁ : 6 ≤ Fintype.card V₁)
    (e : bellGraph T₁ 3 ≃g bellGraph T₂ 3) :
    ((treeSmallerPart hT₁).card = 1 ↔ (treeSmallerPart hT₂).card = 1) ∧
      ((treeSmallerPart hT₁).card = 2 ↔ (treeSmallerPart hT₂).card = 2) ∧
      (3 ≤ (treeSmallerPart hT₁).card ↔ 3 ≤ (treeSmallerPart hT₂).card) := by
  classical
  let _ : Fintype (StablePartition T₁ 3) := Fintype.ofFinite _
  let _ : Fintype (StablePartition T₂ 3) := Fintype.ofFinite _
  let _ : ∀ P, Fintype ((bellGraph T₁ 3).neighborSet P) := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ Q, Fintype ((bellGraph T₂ 3).neighborSet Q) := fun _ ↦ Fintype.ofFinite _
  have hcard_eq := card_eq_of_bellGraph_tree_iso hT₁ hT₂ (by omega) e
  have hn₂ : 6 ≤ Fintype.card V₂ := hcard_eq ▸ hn₁
  have hseq := degreeSequence_eq_of_iso e
  have h₁ := degree_classification hT₁ hn₁
  have h₂ := degree_classification hT₂ hn₂
  simp only [hseq, hcard_eq] at h₁
  exact ⟨h₁.1.trans h₂.1.symm, h₁.2.1.trans h₂.2.1.symm, h₁.2.2.trans h₂.2.2.symm⟩

/-- Invariance of `|X| = 1` (star category) under isomorphism of Bell `3`-coloring graphs. -/
theorem card_treeSmallerPart_eq_one_iff_of_bellGraph_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (hn₁ : 6 ≤ Fintype.card V₁)
    (e : bellGraph T₁ 3 ≃g bellGraph T₂ 3) :
    (treeSmallerPart hT₁).card = 1 ↔ (treeSmallerPart hT₂).card = 1 :=
  (treeSmallerPart_classification_iff_of_bellGraph_iso hT₁ hT₂ hn₁ e).1

/-- Invariance of `|X| = 2` (double-broom category) under isomorphism of Bell `3`-coloring
graphs. -/
theorem card_treeSmallerPart_eq_two_iff_of_bellGraph_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (hn₁ : 6 ≤ Fintype.card V₁)
    (e : bellGraph T₁ 3 ≃g bellGraph T₂ 3) :
    (treeSmallerPart hT₁).card = 2 ↔ (treeSmallerPart hT₂).card = 2 :=
  (treeSmallerPart_classification_iff_of_bellGraph_iso hT₁ hT₂ hn₁ e).2.1

/-- Invariance of `3 ≤ |X|` (generic tree category) under isomorphism of Bell `3`-coloring
graphs. -/
theorem three_le_card_treeSmallerPart_iff_of_bellGraph_iso {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (hn₁ : 6 ≤ Fintype.card V₁)
    (e : bellGraph T₁ 3 ≃g bellGraph T₂ 3) :
    3 ≤ (treeSmallerPart hT₁).card ↔ 3 ≤ (treeSmallerPart hT₂).card :=
  (treeSmallerPart_classification_iff_of_bellGraph_iso hT₁ hT₂ hn₁ e).2.2

end Papers.arxiv_2512_10177
