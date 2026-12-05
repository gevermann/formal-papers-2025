module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micha Christoph, Raphael Steiner, "Proof of
   the KAMAK tree conjecture", arXiv:2505.21367, https://arxiv.org/abs/2505.21367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2505_21367.Defs

import Mathlib.Tactic

/-!
# Necessity of Groundedness via High-Girth Arborescence Blowups (Theorem 1.1)

This module proves **Theorem 1.1** (`\label{thm:hons}`, `main.tex` L112–L114; originally due to
Hons, Klimošová, Kucheriya, Mikšaník, Tkadlec, and Tyomkyn) directly from standard Lean axioms:
every finite $\delta^+$-enforcible digraph is a grounded forest
(`isGroundedForest_of_isDeltaPlusEnforcible`).

The proof constructs, for arbitrary `d ≥ 2` and `M ≥ 3`:
1. A finite nonempty `k`-out-regular oriented digraph (`k = d ^ M`) whose underlying undirected
   simple graph has girth strictly greater than `M`, obtained by iterating the universal
   `Sym2`-edge-flipping 2-cover on the regular circulant digraph on `Fin (2 * k + 1)`.
2. A layered `d`-ary out-arborescence blowup `D` of constant out-degree `d`, in which every arc
   advances a canonical $\mathbb{Z}/M\mathbb{Z}$ layer by `+1 (mod M)`, only layer-`0` vertices
   have in-degree at least `2`, and every undirected cycle has length strictly greater than `M`.

Embedding a $\delta^+$-enforcible digraph `F` into `D` with `M = Fintype.card U + 3` forces `F` to
be an oriented forest whose high-in-degree vertices all lie at congruent heights modulo `M`, and
hence at identical integer heights on every connected component.

## Main declarations

- `Papers.arxiv_2505_21367.isGroundedForest_of_isDeltaPlusEnforcible`

## Source correspondence

- `main.tex` (`arXiv:2505.21367`):
  - Theorem `\label{thm:hons}` (L112–L114).

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2505_21367

section HighGirthCover

private lemma list_tail_map {α β : Type*} (g : α → β) (L : List α) :
    (L.map g).tail = L.tail.map g := by
  cases L <;> rfl

private lemma list_sum_toFinset_count_eq_length {α : Type*} [DecidableEq α] (L : List α) :
    ∑ x ∈ L.toFinset, L.count x = L.length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    by_cases ha : a ∈ tl
    · have hfin : (a :: tl).toFinset = tl.toFinset := by
        ext x; simp only [List.mem_toFinset, List.mem_cons]
        exact ⟨fun h ↦ h.elim (fun hxa ↦ hxa ▸ ha) id, fun h ↦ .inr h⟩
      have ha_fin : a ∈ tl.toFinset := List.mem_toFinset.mpr ha
      rw [hfin]
      have hsplit : ∀ x ∈ tl.toFinset,
          (a :: tl).count x = tl.count x + if x = a then 1 else 0 := by
        intro x _
        by_cases hxa : x = a
        · subst x; simp [List.count_cons_self]
        · simp [List.count_cons_of_ne (Ne.symm hxa), hxa]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih]
      simp [ha_fin, List.length_cons]
    · have ha_nfin : a ∉ tl.toFinset := mt List.mem_toFinset.mp ha
      rw [List.toFinset_cons, Finset.sum_insert ha_nfin, List.count_cons_self,
        List.count_eq_zero.mpr ha]
      have hrest : ∀ x ∈ tl.toFinset, (a :: tl).count x = tl.count x := by
        intro x hx
        have hxa : a ≠ x := fun heq ↦ ha_nfin (heq ▸ hx)
        exact List.count_cons_of_ne hxa
      rw [Finset.sum_congr rfl hrest, ih, List.length_cons]
      omega

/-- Subgraph of `G` retaining only edges in `E : Set (Sym2 α)`. -/
private def subgraphOfEdges {α : Type*} (G : SimpleGraph α) (E : Set (Sym2 α)) :
    SimpleGraph α where
  Adj a b := G.Adj a b ∧ s(a, b) ∈ E
  symm := ⟨fun _ _ ⟨h, he⟩ ↦ ⟨h.symm, Sym2.eq_swap ▸ he⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h.ne rfl⟩

private lemma subgraphOfEdges_le {α : Type*} (G : SimpleGraph α) (E : Set (Sym2 α)) :
    subgraphOfEdges G E ≤ G :=
  fun _ _ h ↦ h.1

private def liftWalkSubgraphOfEdges {α : Type*} {G : SimpleGraph α} {E : Set (Sym2 α)} :
    ∀ {a b : α} (p : G.Walk a b), (∀ e ∈ p.edges, e ∈ E) → (subgraphOfEdges G E).Walk a b
  | _, _, .nil, _ => .nil
  | _, _, @SimpleGraph.Walk.cons _ _ a c _ h q, hall =>
    have he : s(a, c) ∈ E := hall s(a, c) (List.mem_cons_self ..)
    SimpleGraph.Walk.cons ⟨h, he⟩
      (liftWalkSubgraphOfEdges q fun e he' ↦ hall e (List.mem_cons_of_mem _ he'))

private lemma edges_liftWalkSubgraphOfEdges {α : Type*} {G : SimpleGraph α} {E : Set (Sym2 α)} :
    ∀ {a b : α} (p : G.Walk a b) (hall : ∀ e ∈ p.edges, e ∈ E),
      (liftWalkSubgraphOfEdges p hall).edges = p.edges
  | _, _, .nil, _ => rfl
  | _, _, @SimpleGraph.Walk.cons _ _ a c _ _ q, hall => by
    simp only [liftWalkSubgraphOfEdges, SimpleGraph.Walk.edges_cons]
    exact congrArg (s(a, c) :: ·)
      (edges_liftWalkSubgraphOfEdges q fun e he' ↦ hall e (List.mem_cons_of_mem _ he'))

private lemma isCycle_map_le {α : Type*} {G₁ G₂ : SimpleGraph α} (hle : G₁ ≤ G₂) {v : α}
    {q : G₁.Walk v v} (hq : q.IsCycle) :
    (q.map (SimpleGraph.Hom.ofLE hle)).IsCycle := by
  have h3 := hq.three_le_length
  rw [SimpleGraph.Walk.isCycle_def] at hq ⊢
  have hsupp : (q.map (SimpleGraph.Hom.ofLE hle)).support = q.support := by
    rw [SimpleGraph.Walk.support_map]; exact List.map_id _
  have hedges : (q.map (SimpleGraph.Hom.ofLE hle)).edges = q.edges := by
    rw [SimpleGraph.Walk.edges_map]
    change List.map (Sym2.map id) q.edges = q.edges
    simp
  refine ⟨⟨hedges ▸ hq.1.edges_nodup⟩, ?_, hsupp ▸ hq.2.2⟩
  intro hnil
  have hlen : (q.map (SimpleGraph.Hom.ofLE hle)).length = 0 := by rw [hnil]; rfl
  rw [SimpleGraph.Walk.length_map] at hlen
  omega

/-- Regular `k`-out-degree circulant oriented digraph on `Fin (2 * k + 1)`. -/
private def circulantDigraph (k : ℕ) : Digraph (Fin (2 * k + 1)) where
  Adj x y := ∃ s : Fin k, y.1 = (x.1 + s.1 + 1) % (2 * k + 1)

private lemma circulantDigraph_isOriented {k : ℕ} : (circulantDigraph k).IsOriented := by
  rintro x y ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
  have hx := x.2; have hy := y.2; have h1 := s₁.2; have h2 := s₂.2
  by_cases hlt₁ : x.1 + s₁.1 + 1 < 2 * k + 1
  · rw [Nat.mod_eq_of_lt hlt₁] at hs₁
    by_cases hlt₂ : y.1 + s₂.1 + 1 < 2 * k + 1
    · rw [Nat.mod_eq_of_lt hlt₂] at hs₂; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hs₂; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hs₁
    by_cases hlt₂ : y.1 + s₂.1 + 1 < 2 * k + 1
    · rw [Nat.mod_eq_of_lt hlt₂] at hs₂; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hs₂; omega

private lemma circulantDigraph_outDegree {k : ℕ} (x : Fin (2 * k + 1)) :
    (circulantDigraph k).outDegree x = k := by
  classical
  rw [Digraph.outDegree_def, ← Set.coe_toFinset ((circulantDigraph k).outNeighborSet x),
    Set.ncard_coe_finset]
  let step : Fin k → Fin (2 * k + 1) := fun s ↦
    ⟨(x.1 + s.1 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective step := by
    intro s₁ s₂ heq
    have hval : (x.1 + s₁.1 + 1) % (2 * k + 1) = (x.1 + s₂.1 + 1) % (2 * k + 1) :=
      congrArg Fin.val heq
    have hx := x.2; have h1 := s₁.2; have h2 := s₂.2
    by_cases hlt₁ : x.1 + s₁.1 + 1 < 2 * k + 1 <;>
      by_cases hlt₂ : x.1 + s₂.1 + 1 < 2 * k + 1
    · rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hval; ext; omega
    · rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at hval; ext; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hlt₂] at hval; ext; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; ext; omega
  have himg : Finset.univ.image step = ((circulantDigraph k).outNeighborSet x).toFinset := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_toFinset,
      Digraph.mem_outNeighborSet_iff]
    dsimp only [circulantDigraph]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, (congrArg Fin.val hs).symm⟩,
      fun ⟨s, hs⟩ ↦ ⟨s, Fin.ext hs.symm⟩⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Flipping coordinate `e : Sym2 B` of a Boolean edge labeling. -/
private def flipSym2 {B : Type*} [DecidableEq B] (σ : Sym2 B → Bool) (e : Sym2 B) :
    Sym2 B → Bool :=
  Function.update σ e (!σ e)

private lemma flipSym2_invol {B : Type*} [DecidableEq B] (σ : Sym2 B → Bool) (e : Sym2 B) :
    flipSym2 (flipSym2 σ e) e = σ := by
  ext a; by_cases ha : a = e <;> simp [flipSym2, ha]

/-- Universal `Sym2`-edge-flipping cover of `H`, doubling undirected girth while preserving
orientation and out-degrees. -/
private def girthDouble {B : Type*} [DecidableEq B] (H : Digraph B) :
    Digraph (B × (Sym2 B → Bool)) where
  Adj x y := H.Adj x.1 y.1 ∧ y.2 = flipSym2 x.2 s(x.1, y.1)

private lemma girthDouble_isOriented {B : Type*} [DecidableEq B] {H : Digraph B}
    (hOr : H.IsOriented) : (girthDouble H).IsOriented :=
  fun _ _ h₁ h₂ ↦ hOr h₁.1 h₂.1

private lemma girthDouble_outDegree {B : Type*} [Fintype B] [DecidableEq B] (H : Digraph B)
    (x : B × (Sym2 B → Bool)) :
    (girthDouble H).outDegree x = H.outDegree x.1 := by
  classical
  rw [Digraph.outDegree_def, Digraph.outDegree_def,
    ← Set.coe_toFinset ((girthDouble H).outNeighborSet x),
    ← Set.coe_toFinset (H.outNeighborSet x.1),
    Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact Finset.card_bij (fun y _ ↦ y.1)
    (fun y hy ↦ Set.mem_toFinset.mpr (Set.mem_toFinset.mp hy).1)
    (fun y₁ hy₁ y₂ hy₂ h1 ↦ by
      have h21 := (Set.mem_toFinset.mp hy₁).2
      have h22 := (Set.mem_toFinset.mp hy₂).2
      exact Prod.ext h1 (by rw [h21, h22, h1]))
    (fun b hb ↦ ⟨(b, flipSym2 x.2 s(x.1, b)),
      Set.mem_toFinset.mpr ⟨Set.mem_toFinset.mp hb, rfl⟩, rfl⟩)

private lemma girthDouble_toSimpleGraphInclusive_adj {B : Type*} [DecidableEq B] {H : Digraph B}
    (hOr : H.IsOriented) {x y : B × (Sym2 B → Bool)}
    (h : (girthDouble H).toSimpleGraphInclusive.Adj x y) :
    H.toSimpleGraphInclusive.Adj x.1 y.1 ∧ y.2 = flipSym2 x.2 s(x.1, y.1) := by
  rcases h.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨⟨fun heq ↦ hOr (heq ▸ h₁) (heq ▸ h₁), .inl h₁⟩, h₂⟩
  · refine ⟨⟨fun heq ↦ hOr (heq ▸ h₁) (heq ▸ h₁), .inr h₁⟩, ?_⟩
    rw [Sym2.eq_swap] at h₂
    rw [h₂, flipSym2_invol]

private def girthDoubleProjHom {B : Type*} [DecidableEq B] {H : Digraph B} (hOr : H.IsOriented) :
    (girthDouble H).toSimpleGraphInclusive →g H.toSimpleGraphInclusive where
  toFun := Prod.fst
  map_rel' h := (girthDouble_toSimpleGraphInclusive_adj hOr h).1

private lemma snd_eq_of_notMem_edges {B : Type*} [DecidableEq B] {H : Digraph B}
    (hOr : H.IsOriented) {x y : B × (Sym2 B → Bool)}
    (p : (girthDouble H).toSimpleGraphInclusive.Walk x y) {e : Sym2 B}
    (he : e ∉ (p.map (girthDoubleProjHom hOr)).edges) : y.2 e = x.2 e := by
  induction p with
  | nil => rfl
  | @cons u w _ h q ih =>
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.edges_cons, List.mem_cons,
      not_or] at he
    have hstep := (girthDouble_toSimpleGraphInclusive_adj hOr h).2
    have hwe : w.2 e = u.2 e := by
      rw [hstep]
      exact Function.update_of_ne he.1 _ _
    exact (ih he.2).trans hwe

private lemma snd_eq_not_of_count_eq_one {B : Type*} [DecidableEq B] {H : Digraph B}
    (hOr : H.IsOriented) {x y : B × (Sym2 B → Bool)}
    (p : (girthDouble H).toSimpleGraphInclusive.Walk x y) {e : Sym2 B}
    (hc : (p.map (girthDoubleProjHom hOr)).edges.count e = 1) : y.2 e = !x.2 e := by
  induction p with
  | nil => simp at hc
  | @cons u w _ h q ih =>
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.edges_cons] at hc
    have hstep := (girthDouble_toSimpleGraphInclusive_adj hOr h).2
    change (s(u.1, w.1) :: (q.map (girthDoubleProjHom hOr)).edges).count e = 1 at hc
    by_cases he : s(u.1, w.1) = e
    · subst e
      rw [List.count_cons_self] at hc
      have h0 : (q.map (girthDoubleProjHom hOr)).edges.count s(u.1, w.1) = 0 := by omega
      have hnotMem : s(u.1, w.1) ∉ (q.map (girthDoubleProjHom hOr)).edges :=
        List.count_eq_zero.mp h0
      rw [snd_eq_of_notMem_edges hOr q hnotMem, hstep]
      simp [flipSym2]
    · rw [List.count_cons_of_ne he] at hc
      have hwe : w.2 e = u.2 e := by
        rw [hstep]
        exact Function.update_of_ne (Ne.symm he) _ _
      rw [ih hc, hwe]

private lemma isChain_edges_map_of_edges_nodup {B : Type*} [DecidableEq B] {H : Digraph B}
    (hOr : H.IsOriented) {x y : B × (Sym2 B → Bool)}
    (p : (girthDouble H).toSimpleGraphInclusive.Walk x y) (hnodup : p.edges.Nodup) :
    List.IsChain (· ≠ ·) (p.map (girthDoubleProjHom hOr)).edges := by
  induction p with
  | nil => simp
  | @cons u w _ h₁ q ih =>
    cases q with
    | nil => simp
    | @cons _ z _ h₂ r =>
      rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
      have hne_uw_wz : s(u, w) ≠ s(w, z) := fun heq ↦ hnodup.1 (List.mem_cons.mpr (.inl heq))
      have hchain_tail := ih hnodup.2
      simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.edges_cons] at hchain_tail ⊢
      refine List.isChain_cons_cons.mpr ⟨?_, hchain_tail⟩
      intro heq_fst
      change s(u.1, w.1) = s(w.1, z.1) at heq_fst
      have hs₁ := girthDouble_toSimpleGraphInclusive_adj hOr h₁
      have hs₂ := girthDouble_toSimpleGraphInclusive_adj hOr h₂
      have huz1 : u.1 = z.1 := by
        rcases Sym2.eq_iff.mp heq_fst with ⟨huw, _⟩ | ⟨huz, _⟩
        · exact (hs₁.1.ne huw).elim
        · exact huz
      have huz2 : u.2 = z.2 := by
        rw [hs₂.2, ← heq_fst, hs₁.2, flipSym2_invol]
      have huz : u = z := Prod.ext huz1 huz2
      exact hne_uw_wz (huz ▸ Sym2.eq_swap)

private lemma two_mul_le_cycle_length_girthDouble {B : Type*} [DecidableEq B] {H : Digraph B}
    (hOr : H.IsOriented) {g₀ : ℕ}
    (hgirth : ∀ (b : B) (q : H.toSimpleGraphInclusive.Walk b b), q.IsCycle → g₀ ≤ q.length)
    (x₀ : B × (Sym2 B → Bool))
    (c' : (girthDouble H).toSimpleGraphInclusive.Walk x₀ x₀) (hc' : c'.IsCycle) :
    2 * g₀ ≤ c'.length := by
  let π := girthDoubleProjHom hOr
  let c := c'.map π
  have hc_len : c.length = c'.length := by simp [c]
  have hcount_ge2 : ∀ e ∈ c.edges, 2 ≤ c.edges.count e := by
    intro e he
    have hge1 : 1 ≤ c.edges.count e := List.one_le_count_iff.mpr he
    have hne1 : c.edges.count e ≠ 1 := by
      intro h1
      have hflip := snd_eq_not_of_count_eq_one hOr c' h1
      cases x₀.2 e <;> simp_all
    omega
  have hchain : List.IsChain (· ≠ ·) c.edges :=
    isChain_edges_map_of_edges_nodup hOr c' hc'.edges_nodup
  let E_c : Set (Sym2 B) := {e | e ∈ c.edges}
  let G_c : SimpleGraph B := subgraphOfEdges H.toSimpleGraphInclusive E_c
  have hGc_le : G_c ≤ H.toSimpleGraphInclusive := subgraphOfEdges_le _ _
  have hnot_acyc : ¬ G_c.IsAcyclic := by
    intro hAcyc
    let c_sub := liftWalkSubgraphOfEdges c (E := E_c) fun _ he ↦ he
    have hc_sub_edges : c_sub.edges = c.edges := edges_liftWalkSubgraphOfEdges c _
    have hc_sub_path : c_sub.IsPath :=
      (hAcyc.isPath_iff_isChain c_sub).mpr (hc_sub_edges ▸ hchain)
    cases hc_sub_eq : c_sub with
    | nil =>
      rw [hc_sub_eq] at hc_sub_edges
      have hlen0 : c.edges.length = 0 := by rw [← hc_sub_edges]; rfl
      rw [SimpleGraph.Walk.length_edges, hc_len] at hlen0
      have h3 := hc'.three_le_length
      omega
    | cons h_step rest =>
      rw [hc_sub_eq] at hc_sub_path
      exact ((SimpleGraph.Walk.cons_isPath_iff h_step rest).mp hc_sub_path).2
        rest.end_mem_support
  unfold SimpleGraph.IsAcyclic at hnot_acyc
  push Not at hnot_acyc
  obtain ⟨v, q_sub, hq_sub⟩ := hnot_acyc
  have hq_girth : g₀ ≤ q_sub.length := by
    have hq_map := isCycle_map_le hGc_le hq_sub
    have := hgirth v _ hq_map
    rwa [SimpleGraph.Walk.length_map] at this
  have hq_sub_fin : q_sub.edges.toFinset ⊆ c.edges.toFinset := by
    intro e he
    rcases e with ⟨a, b⟩
    have hab : G_c.Adj a b := q_sub.edges_subset_edgeSet (List.mem_toFinset.mp he)
    exact List.mem_toFinset.mpr hab.2
  have hq_card : q_sub.edges.toFinset.card = q_sub.length := by
    rw [List.toFinset_card_of_nodup hq_sub.edges_nodup, SimpleGraph.Walk.length_edges]
  have hsum_le : 2 * q_sub.edges.toFinset.card ≤ c.edges.length := by
    calc 2 * q_sub.edges.toFinset.card
        = ∑ _ ∈ q_sub.edges.toFinset, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ e ∈ q_sub.edges.toFinset, c.edges.count e :=
        Finset.sum_le_sum fun e he ↦ hcount_ge2 e (List.mem_toFinset.mp (hq_sub_fin he))
      _ ≤ ∑ e ∈ c.edges.toFinset, c.edges.count e :=
        Finset.sum_le_sum_of_subset hq_sub_fin
      _ = c.edges.length := list_sum_toFinset_count_eq_length c.edges
  rw [SimpleGraph.Walk.length_edges, hc_len] at hsum_le
  omega

/-- For any `k, g : ℕ`, there exists a finite nonempty `k`-out-regular oriented digraph
whose undirected simple graph has girth strictly greater than `g`. -/
private theorem exists_highGirth_regular_oriented (k g : ℕ) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (_ : Nonempty B) (H : Digraph B),
      H.IsOriented ∧ (∀ b : B, H.outDegree b = k) ∧
      (∀ (b : B) (q : H.toSimpleGraphInclusive.Walk b b), q.IsCycle → g < q.length) := by
  have hiter : ∀ t : ℕ,
      ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (_ : Nonempty B) (H : Digraph B),
        H.IsOriented ∧ (∀ b : B, H.outDegree b = k) ∧
        (∀ (b : B) (q : H.toSimpleGraphInclusive.Walk b b),
          q.IsCycle → 3 * 2 ^ t ≤ q.length) := by
    intro t
    induction t with
    | zero =>
      refine ⟨Fin (2 * k + 1), inferInstance, inferInstance, ⟨⟨0, by omega⟩⟩,
        circulantDigraph k, circulantDigraph_isOriented, circulantDigraph_outDegree,
        fun _ q hq ↦ by simpa using hq.three_le_length⟩
    | succ t ih =>
      obtain ⟨B, _, _, ⟨b₀⟩, H, hOr, hdeg, hgirth⟩ := ih
      refine ⟨B × (Sym2 B → Bool), inferInstance, inferInstance, ⟨(b₀, fun _ ↦ false)⟩,
        girthDouble H, girthDouble_isOriented hOr,
        fun x ↦ (girthDouble_outDegree H x).trans (hdeg x.1),
        fun x₀ c' hc' ↦ ?_⟩
      have h2 := two_mul_le_cycle_length_girthDouble hOr hgirth x₀ c' hc'
      calc 3 * 2 ^ (t + 1)
          = 2 * (3 * 2 ^ t) := by ring
        _ ≤ c'.length := h2
  obtain ⟨B, hF, hD, hN, H, hOr, hdeg, hgirth⟩ := hiter g
  refine ⟨B, hF, hD, hN, H, hOr, hdeg, fun b q hq ↦ ?_⟩
  have hlt : g < 3 * 2 ^ g := by
    have hpow : g < 2 ^ g := Nat.lt_pow_self (by norm_num : 1 < 2)
    have hpos : 1 ≤ 2 ^ g := Nat.one_le_pow g 2 (by norm_num)
    omega
  exact hlt.trans_le (hgirth b q hq)

end HighGirthCover

section LayeredBlowup

/-- Vertex type of a balanced `d`-ary out-arborescence of height `M - 1`. -/
private abbrev ArbNode (M d : ℕ) : Type := Σ i : Fin M, (Fin i.1 → Fin d)

private def treeAdj (M d : ℕ) (u v : ArbNode M d) : Prop :=
  ∃ h : v.1.1 = u.1.1 + 1, ∀ t : Fin u.1.1, v.2 ⟨t.1, by have := t.2; omega⟩ = u.2 t

private lemma treeAdj_parent_unique {M d : ℕ} {u₁ u₂ v : ArbNode M d}
    (h₁ : treeAdj M d u₁ v) (h₂ : treeAdj M d u₂ v) : u₁ = u₂ := by
  rcases u₁ with ⟨i₁, w₁⟩
  rcases u₂ with ⟨i₂, w₂⟩
  obtain ⟨h1_eq, h1_fn⟩ := h₁
  obtain ⟨h2_eq, h2_fn⟩ := h₂
  dsimp only at h1_eq h2_eq
  have hi : i₁ = i₂ := Fin.ext (by omega)
  subst hi
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext t
  exact (h1_fn t).symm.trans (h2_fn t)

private def treeSimpleGraph (M d : ℕ) : SimpleGraph (ArbNode M d) :=
  SimpleGraph.fromRel (treeAdj M d)

private lemma treeSimpleGraph_isAcyclic (M d : ℕ) : (treeSimpleGraph M d).IsAcyclic := by
  classical
  intro v₀ c hc
  have hc_ne : c.support.toFinset.Nonempty :=
    ⟨v₀, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨y, hy_fin, hy_max⟩ :=
    Finset.exists_max_image c.support.toFinset (fun u : ArbNode M d ↦ u.1.1) hc_ne
  have hy_supp : y ∈ c.support := List.mem_toFinset.mp hy_fin
  let c₁ := c.rotate y hy_supp
  have hc₁ : c₁.IsCycle := hc.rotate hy_supp
  have hc₁_sub : ∀ z ∈ c₁.support, z.1.1 ≤ y.1.1 := by
    intro z hz
    rcases List.eq_or_mem_of_mem_cons
      (List.cons_head_tail c₁.support_ne_nil ▸ hz) with hzy | hzt
    · rw [c₁.head_support] at hzy; rw [hzy]
    · have hperm := (SimpleGraph.Walk.support_rotate c y hy_supp).perm
      have hzt_c : z ∈ c.support.tail := hperm.mem_iff.mp hzt
      exact hy_max z (List.mem_toFinset.mpr (List.mem_of_mem_tail hzt_c))
  have hsnd_adj : (treeSimpleGraph M d).Adj y c₁.snd := c₁.adj_snd hc₁.not_nil
  have hpen_adj : (treeSimpleGraph M d).Adj c₁.penultimate y := c₁.adj_penultimate hc₁.not_nil
  have hsnd_le : c₁.snd.1.1 ≤ y.1.1 :=
    hc₁_sub c₁.snd (List.mem_of_mem_tail (c₁.snd_mem_tail_support hc₁.not_nil))
  have hpen_le : c₁.penultimate.1.1 ≤ y.1.1 :=
    hc₁_sub c₁.penultimate (c₁.getVert_mem_support (c₁.length - 1))
  have htree₁ : treeAdj M d c₁.snd y := by
    rcases hsnd_adj.2 with ⟨hdir, _⟩ | hrev
    · omega
    · exact hrev
  have htree₂ : treeAdj M d c₁.penultimate y := by
    rcases hpen_adj.2 with hdir | ⟨hrev, _⟩
    · exact hdir
    · omega
  exact hc₁.snd_ne_penultimate (treeAdj_parent_unique htree₁ htree₂)

/-- Layered `d`-ary out-arborescence blowup of `H` with height `M - 1`. -/
private def blowupDigraph {B : Type*} {H : Digraph B} {M d : ℕ} (hM : 1 ≤ M)
    (outEquiv : ∀ b : B, ((Fin (M - 1) → Fin d) × Fin d) ≃ {b' : B // H.Adj b b'}) :
    Digraph (B × ArbNode M d) where
  Adj x y :=
    (x.1 = y.1 ∧ treeAdj M d x.2 y.2) ∨
    (∃ hleaf : x.2.1.1 + 1 = M, y.2 = ⟨⟨0, hM⟩, Fin.elim0⟩ ∧
      ∃ c : Fin d,
        y.1 = (outEquiv x.1 (fun t : Fin (M - 1) ↦
          x.2.2 ⟨t.1, by have := t.2; omega⟩, c)).1)

private lemma blowupDigraph_layer_step {B : Type*} {H : Digraph B} {M d : ℕ} (hM : 3 ≤ M)
    (outEquiv : ∀ b : B, ((Fin (M - 1) → Fin d) × Fin d) ≃ {b' : B // H.Adj b b'})
    {x y : B × ArbNode M d}
    (hxy : (blowupDigraph (by omega : 1 ≤ M) outEquiv).Adj x y) :
    y.2.1.1 = (x.2.1.1 + 1) % M := by
  rcases hxy with ⟨_, htr, _⟩ | ⟨hleaf, hy0, _⟩
  · have hy_lt : y.2.1.1 < M := y.2.1.2
    rw [htr, Nat.mod_eq_of_lt (by omega)]
  · have hy_val : y.2.1.1 = 0 := congrArg (fun u : ArbNode M d ↦ u.1.1) hy0
    rw [hy_val, hleaf, Nat.mod_self]

private lemma blowupDigraph_isOriented {B : Type*} {H : Digraph B} {M d : ℕ} (hM : 3 ≤ M)
    (outEquiv : ∀ b : B, ((Fin (M - 1) → Fin d) × Fin d) ≃ {b' : B // H.Adj b b'}) :
    (blowupDigraph (by omega : 1 ≤ M) outEquiv).IsOriented := by
  intro x y h₁ h₂
  have hl₁ := blowupDigraph_layer_step hM outEquiv h₁
  have hl₂ := blowupDigraph_layer_step hM outEquiv h₂
  have hx_lt : x.2.1.1 < M := x.2.1.2
  have hy_lt : y.2.1.1 < M := y.2.1.2
  by_cases hx1 : x.2.1.1 + 1 < M <;> by_cases hy1 : y.2.1.1 + 1 < M
  · rw [Nat.mod_eq_of_lt hx1] at hl₁; rw [Nat.mod_eq_of_lt hy1] at hl₂; omega
  · have heq : y.2.1.1 + 1 = M := by omega
    rw [Nat.mod_eq_of_lt hx1] at hl₁; rw [heq, Nat.mod_self] at hl₂; omega
  · have heq : x.2.1.1 + 1 = M := by omega
    rw [heq, Nat.mod_self] at hl₁; rw [Nat.mod_eq_of_lt hy1] at hl₂; omega
  · have heqx : x.2.1.1 + 1 = M := by omega
    have heqy : y.2.1.1 + 1 = M := by omega
    rw [heqx, Nat.mod_self] at hl₁; omega

private lemma blowupDigraph_outDegree {B : Type*} [Fintype B] {H : Digraph B}
    {M d : ℕ} (hM : 3 ≤ M)
    (outEquiv : ∀ b : B, ((Fin (M - 1) → Fin d) × Fin d) ≃ {b' : B // H.Adj b b'})
    (x : B × ArbNode M d) :
    (blowupDigraph (by omega : 1 ≤ M) outEquiv).outDegree x = d := by
  classical
  let D := blowupDigraph (by omega : 1 ≤ M) outEquiv
  rw [Digraph.outDegree_def, ← Set.coe_toFinset (D.outNeighborSet x), Set.ncard_coe_finset]
  have hx_lt : x.2.1.1 < M := x.2.1.2
  by_cases hleaf : x.2.1.1 + 1 < M
  · let mkChild : Fin d → B × ArbNode M d := fun c ↦
      (x.1, ⟨⟨x.2.1.1 + 1, hleaf⟩,
        fun s : Fin (x.2.1.1 + 1) ↦ if hs : s.1 < x.2.1.1 then x.2.2 ⟨s.1, hs⟩ else c⟩)
    have hinj : Function.Injective mkChild := by
      intro c₁ c₂ heq
      have h2 := Sigma.mk.inj_iff.mp (Prod.mk.inj heq).2
      have hfn : (mkChild c₁).2.2 ⟨x.2.1.1, Nat.lt_succ_self _⟩ =
          (mkChild c₂).2.2 ⟨x.2.1.1, Nat.lt_succ_self _⟩ :=
        congrFun (eq_of_heq h2.2) ⟨x.2.1.1, Nat.lt_succ_self _⟩
      simpa [mkChild] using hfn
    have himg : Finset.univ.image mkChild = (D.outNeighborSet x).toFinset := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_toFinset,
        Digraph.mem_outNeighborSet_iff]
      constructor
      · rintro ⟨c, rfl⟩
        exact .inl ⟨rfl, rfl, fun t ↦ by simp [mkChild, t.2]⟩
      · rintro (⟨hb, hj, hw⟩ | ⟨heqM, _⟩)
        · rcases y with ⟨b', ⟨j, w'⟩⟩
          dsimp only at hb hj hw
          have hj_eq : j = ⟨x.2.1.1 + 1, hleaf⟩ := Fin.ext hj
          subst hj_eq
          refine ⟨w' ⟨x.2.1.1, Nat.lt_succ_self _⟩, ?_⟩
          refine Prod.ext hb (Sigma.ext rfl (heq_of_eq ?_))
          dsimp only [mkChild]
          funext s
          split_ifs with hs
          · exact (hw ⟨s.1, hs⟩).symm
          · have hs_eq : s = ⟨x.2.1.1, Nat.lt_succ_self _⟩ := by
              ext; dsimp only; have := s.2; omega
            rw [hs_eq]
        · omega
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · have hleaf_eq : x.2.1.1 + 1 = M := by omega
    let w_cast : Fin (M - 1) → Fin d := fun t ↦ x.2.2 ⟨t.1, by have := t.2; omega⟩
    let mkCross : Fin d → B × ArbNode M d := fun c ↦
      ((outEquiv x.1 (w_cast, c)).1, ⟨⟨0, by omega⟩, Fin.elim0⟩)
    have hinj : Function.Injective mkCross := by
      intro c₁ c₂ heq
      have hb_eq : (outEquiv x.1 (w_cast, c₁)).1 = (outEquiv x.1 (w_cast, c₂)).1 :=
        congrArg Prod.fst heq
      have hpair := (outEquiv x.1).injective (Subtype.ext hb_eq)
      exact congrArg Prod.snd hpair
    have himg : Finset.univ.image mkCross = (D.outNeighborSet x).toFinset := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_toFinset,
        Digraph.mem_outNeighborSet_iff]
      constructor
      · rintro ⟨c, rfl⟩
        exact .inr ⟨hleaf_eq, rfl, c, rfl⟩
      · rintro (⟨_, hj, _⟩ | ⟨_, hy2, c, hy1⟩)
        · have hy_lt : y.2.1.1 < M := y.2.1.2
          omega
        · exact ⟨c, Prod.ext hy1.symm hy2.symm⟩
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma blowupDigraph_highInDeg_layer_zero {B : Type*} {H : Digraph B} {M d : ℕ}
    (hM : 3 ≤ M)
    (outEquiv : ∀ b : B, ((Fin (M - 1) → Fin d) × Fin d) ≃ {b' : B // H.Adj b b'})
    {y : B × ArbNode M d}
    (hy : y ∈ highInDegSet (blowupDigraph (by omega : 1 ≤ M) outEquiv)) :
    y.2.1.1 = 0 := by
  by_contra hne0
  obtain ⟨u₁, u₂, hne, h₁, h₂⟩ := mem_highInDegSet_iff.mp hy
  rcases h₁ with ⟨hb₁, htr₁⟩ | ⟨_, hy0, _⟩
  · rcases h₂ with ⟨hb₂, htr₂⟩ | ⟨_, hy0, _⟩
    · exact hne (Prod.ext (hb₁.trans hb₂.symm) (treeAdj_parent_unique htr₁ htr₂))
    · exact hne0 (congrArg (fun u : ArbNode M d ↦ u.1.1) hy0)
  · exact hne0 (congrArg (fun u : ArbNode M d ↦ u.1.1) hy0)

/-- Unique cross-edge lemma: at most one undirected edge of `blowupDigraph` projects to a given
edge of `H.toSimpleGraphInclusive`. -/
private lemma blowupDigraph_cross_edge_unique {B : Type*} {H : Digraph B}
    (hOr : H.IsOriented) {M d : ℕ} (hM : 3 ≤ M)
    (outEquiv : ∀ b : B, ((Fin (M - 1) → Fin d) × Fin d) ≃ {b' : B // H.Adj b b'})
    {x₁ w₁ x₂ w₂ : B × ArbNode M d}
    (h₁ : (blowupDigraph (by omega : 1 ≤ M) outEquiv).toSimpleGraphInclusive.Adj x₁ w₁)
    (h₂ : (blowupDigraph (by omega : 1 ≤ M) outEquiv).toSimpleGraphInclusive.Adj x₂ w₂)
    (hne₁ : x₁.1 ≠ w₁.1) (heq_fst : s(x₁.1, w₁.1) = s(x₂.1, w₂.1)) :
    s(x₁, w₁) = s(x₂, w₂) := by
  have hdir : ∀ a b : B × ArbNode M d,
      (blowupDigraph (by omega : 1 ≤ M) outEquiv).Adj a b → a.1 ≠ b.1 →
      H.Adj a.1 b.1 ∧
      ∃ hleaf : a.2.1.1 + 1 = M, b.2 = ⟨⟨0, by omega⟩, Fin.elim0⟩ ∧
      ∃ c : Fin d,
        b.1 = (outEquiv a.1 (fun t : Fin (M - 1) ↦
          a.2.2 ⟨t.1, by have := t.2; omega⟩, c)).1 := by
    intro a b hab hne
    rcases hab with ⟨heq, _⟩ | ⟨hleaf, hb0, c, hcross⟩
    · exact (hne heq).elim
    · refine ⟨?_, hleaf, hb0, c, hcross⟩
      rw [hcross]
      exact (outEquiv a.1 _).2
  have hex₁ : ∃ u₁ v₁ : B × ArbNode M d, s(x₁, w₁) = s(u₁, v₁) ∧ s(x₁.1, w₁.1) = s(u₁.1, v₁.1) ∧
      (blowupDigraph (by omega : 1 ≤ M) outEquiv).Adj u₁ v₁ ∧ u₁.1 ≠ v₁.1 := by
    rcases h₁.2 with hdir₁ | hrev₁
    · exact ⟨x₁, w₁, rfl, rfl, hdir₁, hne₁⟩
    · exact ⟨w₁, x₁, Sym2.eq_swap, Sym2.eq_swap, hrev₁, hne₁.symm⟩
  have hne₂ : x₂.1 ≠ w₂.1 := by
    intro heq₂
    rw [heq₂, Sym2.eq_iff] at heq_fst
    rcases heq_fst with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hne₁ (h1.trans h2.symm)
  have hex₂ : ∃ u₂ v₂ : B × ArbNode M d, s(x₂, w₂) = s(u₂, v₂) ∧ s(x₂.1, w₂.1) = s(u₂.1, v₂.1) ∧
      (blowupDigraph (by omega : 1 ≤ M) outEquiv).Adj u₂ v₂ ∧ u₂.1 ≠ v₂.1 := by
    rcases h₂.2 with hdir₂ | hrev₂
    · exact ⟨x₂, w₂, rfl, rfl, hdir₂, hne₂⟩
    · exact ⟨w₂, x₂, Sym2.eq_swap, Sym2.eq_swap, hrev₂, hne₂.symm⟩
  obtain ⟨u₁, v₁, hs₁, hsf₁, hadj₁, hne_u₁⟩ := hex₁
  obtain ⟨u₂, v₂, hs₂, hsf₂, hadj₂, hne_u₂⟩ := hex₂
  obtain ⟨hH₁, hleaf₁, hv₁0, c₁, hc₁⟩ := hdir u₁ v₁ hadj₁ hne_u₁
  obtain ⟨hH₂, hleaf₂, hv₂0, c₂, hc₂⟩ := hdir u₂ v₂ hadj₂ hne_u₂
  have hsym_eq : s(u₁.1, v₁.1) = s(u₂.1, v₂.1) := hsf₁.symm.trans (heq_fst.trans hsf₂)
  obtain ⟨hb12, hv12⟩ : u₁.1 = u₂.1 ∧ v₁.1 = v₂.1 := by
    rcases Sym2.eq_iff.mp hsym_eq with hsame | hswap
    · exact hsame
    · exfalso; exact hOr hH₁ (hswap.1 ▸ hswap.2 ▸ hH₂)
  have hv_eq : v₁ = v₂ := Prod.ext hv12 (hv₁0.trans hv₂0.symm)
  have hu_eq : u₁ = u₂ := by
    rcases u₁ with ⟨b₁, ⟨i₁, f₁⟩⟩
    rcases u₂ with ⟨b₂, ⟨i₂, f₂⟩⟩
    dsimp only at hb12 hleaf₁ hleaf₂ hc₁ hc₂
    subst hb12
    have hi : i₁ = i₂ := Fin.ext (by omega)
    subst hi
    refine Prod.ext rfl (Sigma.ext rfl (heq_of_eq ?_))
    have hout_eq : outEquiv b₁ (fun t ↦ f₁ ⟨t.1, by have := t.2; omega⟩, c₁) =
        outEquiv b₁ (fun t ↦ f₂ ⟨t.1, by have := t.2; omega⟩, c₂) :=
      Subtype.ext (hc₁.symm.trans (hv12.trans hc₂))
    have hfn_eq := congrArg Prod.fst ((outEquiv b₁).injective hout_eq)
    funext s
    have hs_lt : s.1 < M - 1 := by have := s.2; omega
    exact congrFun hfn_eq ⟨s.1, hs_lt⟩
  rw [hs₁, hs₂, hu_eq, hv_eq]

/-- Compressing consecutive same-fiber steps of a walk in `blowupDigraph` yields a walk in `H`. -/
private def compressBlowupWalk {B : Type*} [DecidableEq B] {H : Digraph B} {M d : ℕ}
    (hM : 3 ≤ M)
    (outEquiv : ∀ b : B, ((Fin (M - 1) → Fin d) × Fin d) ≃ {b' : B // H.Adj b b'}) :
    ∀ {x y : B × ArbNode M d},
      (blowupDigraph (by omega : 1 ≤ M) outEquiv).toSimpleGraphInclusive.Walk x y →
      H.toSimpleGraphInclusive.Walk x.1 y.1
  | _, _, .nil => .nil
  | x, _, @SimpleGraph.Walk.cons _ _ _ w _ h q =>
    if hsame : x.1 = w.1 then
      (compressBlowupWalk hM outEquiv q).copy hsame.symm rfl
    else
      have hH : H.toSimpleGraphInclusive.Adj x.1 w.1 := by
        rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        refine ⟨hsame, ?_⟩
        rcases h.2 with (⟨heq, _⟩ | ⟨_, _, c, hc⟩) | (⟨heq, _⟩ | ⟨_, _, c, hc⟩)
        · exact (hsame heq).elim
        · exact .inl (hc ▸ (outEquiv x.1 _).2)
        · exact (hsame heq.symm).elim
        · exact .inr (hc ▸ (outEquiv w.1 _).2)
      SimpleGraph.Walk.cons hH (compressBlowupWalk hM outEquiv q)

private lemma edges_compressBlowupWalk {B : Type*} [DecidableEq B] {H : Digraph B} {M d : ℕ}
    (hM : 3 ≤ M)
    (outEquiv : ∀ b : B, ((Fin (M - 1) → Fin d) × Fin d) ≃ {b' : B // H.Adj b b'}) :
    ∀ {x y : B × ArbNode M d}
      (p : (blowupDigraph (by omega : 1 ≤ M) outEquiv).toSimpleGraphInclusive.Walk x y),
      (compressBlowupWalk hM outEquiv p).edges =
        (p.edges.map (Sym2.map Prod.fst)).filter (fun e ↦ decide (¬ e.IsDiag)) := by
  intro x y p
  induction p with
  | nil => rfl
  | @cons u w _ h q ih =>
    dsimp only [compressBlowupWalk]
    split_ifs with hsame
    · rw [SimpleGraph.Walk.edges_copy, ih]
      simp [SimpleGraph.Walk.edges_cons, hsame]
    · rw [SimpleGraph.Walk.edges_cons, ih]
      have hnd : ¬ (s(u.1, w.1) : Sym2 B).IsDiag := Sym2.mk_isDiag_iff.not.mpr hsame
      simp [SimpleGraph.Walk.edges_cons, hnd]

private def walkToArbTree {B : Type*} {H : Digraph B} (hOr : H.IsOriented) {M d : ℕ}
    (hM : 3 ≤ M)
    (outEquiv : ∀ b : B, ((Fin (M - 1) → Fin d) × Fin d) ≃ {b' : B // H.Adj b b'}) :
    ∀ {u v : B × ArbNode M d}
      (p : (blowupDigraph (by omega : 1 ≤ M) outEquiv).toSimpleGraphInclusive.Walk u v),
      (∀ e ∈ p.edges, (Sym2.map Prod.fst e).IsDiag) →
      (treeSimpleGraph M d).Walk u.2 v.2
  | _, _, .nil, _ => .nil
  | _, _, @SimpleGraph.Walk.cons _ _ a b _ h q, hp =>
    have hab_fst : a.1 = b.1 :=
      Sym2.mk_isDiag_iff.mp (hp s(a, b) (List.mem_cons_self ..))
    have hab_tr : (treeSimpleGraph M d).Adj a.2 b.2 := by
      rw [treeSimpleGraph, SimpleGraph.fromRel_adj]
      refine ⟨fun heq2 ↦ h.1 (Prod.ext hab_fst heq2), ?_⟩
      rcases h.2 with (⟨_, htr⟩ | ⟨_, _, c₀, hc₀⟩) | (⟨_, htr⟩ | ⟨_, _, c₀, hc₀⟩)
      · exact .inl htr
      · exfalso
        have hH : H.Adj a.1 b.1 := by rw [hc₀]; exact (outEquiv a.1 _).2
        rw [hab_fst] at hH; exact hOr hH hH
      · exact .inr htr
      · exfalso
        have hH : H.Adj b.1 a.1 := by rw [hc₀]; exact (outEquiv b.1 _).2
        rw [hab_fst] at hH; exact hOr hH hH
    SimpleGraph.Walk.cons hab_tr
      (walkToArbTree hOr hM outEquiv q fun e he ↦ hp e (List.mem_cons_of_mem _ he))

private lemma support_and_edges_walkToArbTree {B : Type*} {H : Digraph B} (hOr : H.IsOriented)
    {M d : ℕ} (hM : 3 ≤ M)
    (outEquiv : ∀ b : B, ((Fin (M - 1) → Fin d) × Fin d) ≃ {b' : B // H.Adj b b'}) :
    ∀ {u v : B × ArbNode M d}
      (p : (blowupDigraph (by omega : 1 ≤ M) outEquiv).toSimpleGraphInclusive.Walk u v)
      (hp : ∀ e ∈ p.edges, (Sym2.map Prod.fst e).IsDiag),
      (walkToArbTree hOr hM outEquiv p hp).support = p.support.map Prod.snd ∧
      (walkToArbTree hOr hM outEquiv p hp).edges = p.edges.map (Sym2.map Prod.snd) ∧
      (∀ z ∈ p.support, z.1 = u.1)
  | _, _, .nil, _ =>
    ⟨rfl, rfl, fun z hz ↦ by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact congrArg Prod.fst hz⟩
  | _, _, @SimpleGraph.Walk.cons _ _ a b _ _ q, hp => by
    have hab_fst : a.1 = b.1 :=
      Sym2.mk_isDiag_iff.mp (hp s(a, b) (List.mem_cons_self ..))
    obtain ⟨hs, he, hall⟩ :=
      support_and_edges_walkToArbTree hOr hM outEquiv q
        fun e he' ↦ hp e (List.mem_cons_of_mem _ he')
    refine ⟨?_, ?_, fun z hz ↦ ?_⟩
    · simp only [walkToArbTree, SimpleGraph.Walk.support_cons, List.map_cons]
      exact congrArg (a.2 :: ·) hs
    · simp only [walkToArbTree, SimpleGraph.Walk.edges_cons, List.map_cons]
      exact congrArg (s(a.2, b.2) :: ·) he
    · rcases List.mem_cons.mp hz with rfl | hz'
      · rfl
      · exact (hall z hz').trans hab_fst.symm

private lemma blowupDigraph_cycle_length_gt {B : Type*} {H : Digraph B}
    (hOr : H.IsOriented) {M d : ℕ} (hM : 3 ≤ M)
    (hgirth : ∀ (b : B) (q : H.toSimpleGraphInclusive.Walk b b), q.IsCycle → M < q.length)
    (outEquiv : ∀ b : B, ((Fin (M - 1) → Fin d) × Fin d) ≃ {b' : B // H.Adj b b'})
    (x₀ : B × ArbNode M d)
    (c : (blowupDigraph (by omega : 1 ≤ M) outEquiv).toSimpleGraphInclusive.Walk x₀ x₀)
    (hc : c.IsCycle) : M < c.length := by
  classical
  let c_H := compressBlowupWalk hM outEquiv c
  have hc_H_edges :
      c_H.edges = (c.edges.map (Sym2.map Prod.fst)).filter (fun e ↦ decide (¬ e.IsDiag)) :=
    edges_compressBlowupWalk hM outEquiv c
  have hc_H_len_le : c_H.length ≤ c.length := by
    rw [← SimpleGraph.Walk.length_edges, ← SimpleGraph.Walk.length_edges c, hc_H_edges]
    exact (List.length_filter_le _ _).trans (by simp)
  have hc_H_nodup : c_H.edges.Nodup := by
    rw [hc_H_edges]
    have hfilt_eq :
        (c.edges.map (Sym2.map Prod.fst)).filter (fun e ↦ decide (¬ e.IsDiag)) =
        (c.edges.filter (fun e ↦ decide (¬ (Sym2.map Prod.fst e).IsDiag))).map
          (Sym2.map Prod.fst) := by
      rw [List.filter_map]; rfl
    rw [hfilt_eq]
    refine List.Nodup.map_on ?_ (hc.edges_nodup.filter _)
    intro e₁ he₁ e₂ he₂ heq_map
    obtain ⟨he₁_mem, he₁_nd⟩ := List.mem_filter.mp he₁
    obtain ⟨he₂_mem, _⟩ := List.mem_filter.mp he₂
    rcases e₁ with ⟨x₁, w₁⟩
    rcases e₂ with ⟨x₂, w₂⟩
    have h₁ := c.adj_of_mem_edges he₁_mem
    have h₂ := c.adj_of_mem_edges he₂_mem
    have hnd₁ : ¬ (s(x₁.1, w₁.1) : Sym2 B).IsDiag := of_decide_eq_true he₁_nd
    have hne₁ : x₁.1 ≠ w₁.1 := Sym2.mk_isDiag_iff.not.mp hnd₁
    exact blowupDigraph_cross_edge_unique hOr hM outEquiv h₁ h₂ hne₁ heq_map
  rcases Nat.eq_zero_or_pos c_H.length with hlen0 | hlen_pos
  · exfalso
    have hall_same : ∀ e ∈ c.edges, (Sym2.map Prod.fst e).IsDiag := by
      intro e he
      by_contra hnd
      have hmem : Sym2.map Prod.fst e ∈ c_H.edges := by
        rw [hc_H_edges]
        exact List.mem_filter.mpr ⟨List.mem_map_of_mem he, decide_eq_true hnd⟩
      have hpos : 0 < c_H.edges.length := List.length_pos_of_mem hmem
      rw [SimpleGraph.Walk.length_edges] at hpos
      omega
    let c_tree := walkToArbTree hOr hM outEquiv c hall_same
    obtain ⟨hsupp_tr, hedges_tr, hall_fst⟩ :=
      support_and_edges_walkToArbTree hOr hM outEquiv c hall_same
    have hc_tree : c_tree.IsCycle := by
      have h3 := hc.three_le_length
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨⟨?_⟩, ?_, ?_⟩
      · rw [hedges_tr]
        refine List.Nodup.map_on ?_ hc.edges_nodup
        intro e₁ he₁ e₂ he₂ heq_snd
        rcases e₁ with ⟨a₁, b₁⟩
        rcases e₂ with ⟨a₂, b₂⟩
        have ha₁ : a₁.1 = x₀.1 := hall_fst a₁ (c.fst_mem_support_of_mem_edges he₁)
        have hb₁ : b₁.1 = x₀.1 := hall_fst b₁ (c.snd_mem_support_of_mem_edges he₁)
        have ha₂ : a₂.1 = x₀.1 := hall_fst a₂ (c.fst_mem_support_of_mem_edges he₂)
        have hb₂ : b₂.1 = x₀.1 := hall_fst b₂ (c.snd_mem_support_of_mem_edges he₂)
        rcases Sym2.eq_iff.mp heq_snd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Sym2.eq_iff.mpr (.inl ⟨Prod.ext (ha₁.trans ha₂.symm) h1,
            Prod.ext (hb₁.trans hb₂.symm) h2⟩)
        · exact Sym2.eq_iff.mpr (.inr ⟨Prod.ext (ha₁.trans hb₂.symm) h1,
            Prod.ext (hb₁.trans ha₂.symm) h2⟩)
      · intro hnil
        have hlen : c_tree.edges.length = 0 := by rw [hnil]; rfl
        rw [hedges_tr, List.length_map, SimpleGraph.Walk.length_edges] at hlen
        omega
      · rw [hsupp_tr, list_tail_map]
        refine List.Nodup.map_on ?_ hc.support_nodup
        intro z₁ hz₁ z₂ hz₂ heq2
        have h1 : z₁.1 = x₀.1 := hall_fst z₁ (List.mem_of_mem_tail hz₁)
        have h2 : z₂.1 = x₀.1 := hall_fst z₂ (List.mem_of_mem_tail hz₂)
        exact Prod.ext (h1.trans h2.symm) heq2
    exact treeSimpleGraph_isAcyclic M d c_tree hc_tree
  · let E_H : Set (Sym2 B) := {e | e ∈ c_H.edges}
    let G_H_sub : SimpleGraph B := subgraphOfEdges H.toSimpleGraphInclusive E_H
    have hGH_le : G_H_sub ≤ H.toSimpleGraphInclusive := subgraphOfEdges_le _ _
    have hnot_acyc : ¬ G_H_sub.IsAcyclic := by
      intro hAcyc
      let c_sub := liftWalkSubgraphOfEdges c_H (E := E_H) fun _ he ↦ he
      have hc_sub_edges : c_sub.edges = c_H.edges := edges_liftWalkSubgraphOfEdges c_H _
      have hc_sub_trail : c_sub.IsTrail := ⟨hc_sub_edges ▸ hc_H_nodup⟩
      have hc_sub_path : c_sub.IsPath := (hAcyc.isPath_iff_isTrail c_sub).mpr hc_sub_trail
      cases hc_sub_eq : c_sub with
      | nil =>
        rw [hc_sub_eq] at hc_sub_edges
        have h0 : c_H.edges.length = 0 := by rw [← hc_sub_edges]; rfl
        rw [SimpleGraph.Walk.length_edges] at h0; omega
      | cons h_step rest =>
        rw [hc_sub_eq] at hc_sub_path
        exact ((SimpleGraph.Walk.cons_isPath_iff h_step rest).mp hc_sub_path).2
          rest.end_mem_support
    unfold SimpleGraph.IsAcyclic at hnot_acyc
    push Not at hnot_acyc
    obtain ⟨v, q_sub, hq_sub⟩ := hnot_acyc
    have hq_gt : M < q_sub.length := by
      have hq_map := isCycle_map_le hGH_le hq_sub
      have := hgirth v _ hq_map
      rwa [SimpleGraph.Walk.length_map] at this
    have hq_sub_fin : q_sub.edges.toFinset ⊆ c_H.edges.toFinset := by
      intro e he
      rcases e with ⟨a, b⟩
      have hab : G_H_sub.Adj a b := q_sub.edges_subset_edgeSet (List.mem_toFinset.mp he)
      exact List.mem_toFinset.mpr hab.2
    have hle_cards : q_sub.length ≤ c_H.length := by
      rw [← SimpleGraph.Walk.length_edges, ← List.toFinset_card_of_nodup hq_sub.edges_nodup,
        ← SimpleGraph.Walk.length_edges c_H, ← List.toFinset_card_of_nodup hc_H_nodup]
      exact Finset.card_le_card hq_sub_fin
    omega

/-- **Theorem 1.1** (`\label{thm:hons}`, `main.tex` L112–L114; Hons, Klimošová, Kucheriya,
Mikšaník, Tkadlec, and Tyomkyn 2025): Every finite $\delta^+$-enforcible digraph is a grounded
forest. -/
theorem isGroundedForest_of_isDeltaPlusEnforcible {U : Type*} [Finite U] {F : Digraph U}
    (hEnf : IsDeltaPlusEnforcible F) : IsGroundedForest F := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  obtain ⟨d₀, _, hd₀⟩ := hEnf.exists_threshold_forall
  let d : ℕ := max d₀ 2
  let M : ℕ := Fintype.card U + 3
  have hM_ge3 : 3 ≤ M := by omega
  obtain ⟨B, _, _, ⟨b₀⟩, H, hOr_H, hdeg_H, hgirth_H⟩ :=
    exists_highGirth_regular_oriented (d ^ M) M
  have houtEquiv_ex : ∀ b : B,
      Nonempty (((Fin (M - 1) → Fin d) × Fin d) ≃ {b' : B // H.Adj b b'}) := by
    intro b
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hcard_out : Fintype.card {b' : B // H.Adj b b'} = H.outDegree b := by
      rw [Digraph.outDegree_def, ← Set.coe_toFinset (H.outNeighborSet b),
        Set.ncard_coe_finset, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩
          invFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mp x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard_out, hdeg_H b]
    have hM_pred : M - 1 + 1 = M := by omega
    rw [← pow_succ, hM_pred]
  let outEquiv : ∀ b : B, ((Fin (M - 1) → Fin d) × Fin d) ≃ {b' : B // H.Adj b b'} :=
    fun b ↦ (houtEquiv_ex b).some
  let W : Type := B × ArbNode M d
  have _ : Nonempty W := ⟨(b₀, ⟨⟨0, by omega⟩, Fin.elim0⟩)⟩
  let D : Digraph W := blowupDigraph (by omega : 1 ≤ M) outEquiv
  have hD_or : D.IsOriented := blowupDigraph_isOriented hM_ge3 outEquiv
  have hD_loop : D.IsLoopless := fun x hxx ↦ hD_or hxx hxx
  have hD_min : d₀ ≤ D.minOutDegree := by
    rw [Digraph.le_minOutDegree_iff]
    intro x
    rw [blowupDigraph_outDegree hM_ge3 outEquiv x]
    exact le_max_left d₀ 2
  obtain ⟨f⟩ := hd₀ D hD_loop hD_min
  have hF_or : F.IsOriented := fun _ _ h₁ h₂ ↦ hD_or (f.map_adj h₁) (f.map_adj h₂)
  let f_sg : F.toSimpleGraphInclusive →g D.toSimpleGraphInclusive :=
    { toFun := f
      map_rel' := @fun a b hab ↦ ⟨f.injective.ne hab.1, by
        rcases hab.2 with h₁ | h₂
        · exact .inl (f.map_adj h₁)
        · exact .inr (f.map_adj h₂)⟩ }
  have hF_acyc : F.toSimpleGraphInclusive.IsAcyclic := by
    intro u c hc
    let c_D := c.map f_sg
    have hc_D : c_D.IsCycle := by
      have h3 := hc.three_le_length
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨⟨?_⟩, ?_, ?_⟩
      · rw [SimpleGraph.Walk.edges_map]
        exact hc.edges_nodup.map (Sym2.map.injective f.injective)
      · intro hnil
        have hlen : c_D.length = 0 := by rw [hnil]; rfl
        rw [SimpleGraph.Walk.length_map] at hlen; omega
      · rw [SimpleGraph.Walk.support_map, list_tail_map]
        exact hc.support_nodup.map f.injective
    have hgt : M < c_D.length :=
      blowupDigraph_cycle_length_gt hOr_H hM_ge3 hgirth_H outEquiv _ c_D hc_D
    rw [SimpleGraph.Walk.length_map] at hgt
    have hle_U : c.support.tail.toFinset.card ≤ Fintype.card U := Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,
      SimpleGraph.Walk.length_support] at hle_U
    omega
  have hF_forest : F.IsOrientedForest := ⟨hF_or, hF_acyc⟩
  obtain ⟨h₀, hh₀⟩ := exists_isHeightFunction_of_isOrientedForest hF_forest
  let hasHigh : F.WCC → Prop := fun C ↦ ∃ r : U, F.toWCC r = C ∧ r ∈ highInDegSet F
  let shift : F.WCC → ℤ := fun C ↦
    if hC : hasHigh C then -h₀ hC.choose else 0
  let h : U → ℤ := fun u ↦ h₀ u + shift (F.toWCC u)
  have hh : IsHeightFunction F h := by
    intro a b hab
    have hwcc : F.toWCC a = F.toWCC b := Digraph.toWCC_eq_of_adj hab
    dsimp only [h]
    rw [hwcc, hh₀ hab]
    ring
  refine ⟨hF_forest, h, hh, fun u v hu hv ↦ ?_⟩
  have hh_zero : ∀ x ∈ highInDegSet F, h x = 0 := by
    intro x hx
    have hC : hasHigh (F.toWCC x) := ⟨x, rfl, hx⟩
    let r := hC.choose
    have hr_wcc : F.toWCC r = F.toWCC x := hC.choose_spec.1
    have hr_high : r ∈ highInDegSet F := hC.choose_spec.2
    have hhr : h r = 0 := by
      dsimp only [h, shift]
      simp only [hr_wcc, hC, ↓reduceDIte]
      ring
    have hlayer_zero : ∀ z ∈ highInDegSet F, (f z).2.1.1 = 0 := by
      intro z hz
      obtain ⟨a₁, a₂, hne, h₁, h₂⟩ := mem_highInDegSet_iff.mp hz
      have hfz : f z ∈ highInDegSet D := mem_highInDegSet_iff.mpr
        ⟨f a₁, f a₂, f.injective.ne hne, f.map_adj h₁, f.map_adj h₂⟩
      exact blowupDigraph_highInDeg_layer_zero hM_ge3 outEquiv hfz
    have hmod_step : ∀ {a b : U}, F.toSimpleGraphInclusive.Adj a b →
        (h b - ((f b).2.1.1 : ℤ)) % (M : ℤ) = (h a - ((f a).2.1.1 : ℤ)) % (M : ℤ) := by
      intro a b hab
      have hdir_mod : ∀ {p q : U}, F.Adj p q →
          (h q - ((f q).2.1.1 : ℤ)) % (M : ℤ) = (h p - ((f p).2.1.1 : ℤ)) % (M : ℤ) := by
        intro p q hpq
        have hhq : h q = h p + 1 := hh hpq
        have hlay := blowupDigraph_layer_step hM_ge3 outEquiv (f.map_adj hpq)
        have hfp_lt : (f p).2.1.1 < M := (f p).2.1.2
        by_cases hwrap : (f p).2.1.1 + 1 < M
        · rw [Nat.mod_eq_of_lt hwrap] at hlay
          have hdiff : h q - ((f q).2.1.1 : ℤ) = h p - ((f p).2.1.1 : ℤ) := by
            rw [hhq, hlay]; push_cast; ring
          rw [hdiff]
        · have heqM : (f p).2.1.1 + 1 = M := by omega
          rw [heqM, Nat.mod_self] at hlay
          have hdiff : h q - ((f q).2.1.1 : ℤ) = (h p - ((f p).2.1.1 : ℤ)) + (M : ℤ) := by
            rw [hhq, hlay]; omega
          rw [hdiff, Int.add_emod_right]
      rcases hab.2 with hpq | hqp
      · exact hdir_mod hpq
      · exact (hdir_mod hqp).symm
    obtain ⟨p, hp⟩ :=
      (Digraph.toWCC_eq_iff_reachable.mp hr_wcc).exists_isPath
    have hwalk_bounds : ∀ {a b : U} (q : F.toSimpleGraphInclusive.Walk a b),
        (h b - ((f b).2.1.1 : ℤ)) % (M : ℤ) = (h a - ((f a).2.1.1 : ℤ)) % (M : ℤ) ∧
        |h b - h a| ≤ (q.length : ℤ) := by
      intro a b q
      induction q with
      | nil => simp
      | @cons a w b haw q' ih =>
        refine ⟨ih.1.trans (hmod_step haw), ?_⟩
        have hstep_abs : |h w - h a| ≤ 1 := by
          rcases haw.2 with h1 | h2
          · rw [hh h1]; norm_num
          · rw [hh h2]; norm_num
        have htri : |h b - h a| ≤ |h b - h w| + |h w - h a| := by
          have heq_sub : h b - h a = (h b - h w) + (h w - h a) := by ring
          rw [heq_sub]; exact abs_add_le _ _
        rw [SimpleGraph.Walk.length_cons]; push_cast; linarith [ih.2]
    obtain ⟨hmod_rx, habs_rx⟩ := hwalk_bounds p
    rw [hlayer_zero x hx, hlayer_zero r hr_high, hhr] at hmod_rx
    simp only [Nat.cast_zero, sub_zero, Int.zero_emod] at hmod_rx
    have hp_len_lt : p.length < M := by
      have hcard_le : p.support.toFinset.card ≤ Fintype.card U := Finset.card_le_univ _
      rw [List.toFinset_card_of_nodup hp.support_nodup,
        SimpleGraph.Walk.length_support] at hcard_le
      omega
    have habs_lt : |h x| < (M : ℤ) := by
      rw [hhr, sub_zero] at habs_rx
      exact habs_rx.trans_lt (by exact_mod_cast hp_len_lt)
    obtain ⟨c, hc⟩ := Int.dvd_iff_emod_eq_zero.mpr hmod_rx
    rw [hc] at habs_lt ⊢
    rcases eq_or_ne c 0 with rfl | hc_ne
    · simp
    · exfalso
      have hc_abs : (1 : ℤ) ≤ |c| := Int.one_le_abs hc_ne
      have hM_pos_int : (0 : ℤ) < (M : ℤ) := by positivity
      have hmul_ge : (M : ℤ) ≤ |(M : ℤ) * c| := by
        rw [abs_mul, abs_of_pos hM_pos_int]
        nlinarith
      linarith
  rw [hh_zero u hu, hh_zero v hv]

end LayeredBlowup

end Papers.arxiv_2505_21367
