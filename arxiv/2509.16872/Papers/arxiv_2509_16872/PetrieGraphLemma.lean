module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saintan Wu, Sen-Peng Eu, Kuo-Han Ku,
   Yu-Sheng Shih, "Combinatorial proofs of Petrie Pieri rule and Plethystic Pieri rule",
   arXiv:2509.16872, https://arxiv.org/abs/2509.16872v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16872.PetrieGraph

/-!
# Full Equivalence and Directedness for Lemma 3.3 of Petrie Graphs

Completes the full bidirectional characterization and directedness properties of rooted
outdegree-1 orientations (`\label{lemma:graph}`, §3 Lemma 3.3 of `Rev1-Petri.tex`), extending the
forward decomposition and tree/unicyclic counting lemmas from `PetrieGraph.lean`.

## Main definitions

* `signedHead`: the head vertex of an edge under a reference orientation and sign vector.
* `IsDirectedWalk`: existence of a finite directed walk along an orientation `(ref, σ)`.

## Main results

* `card_rootedOutOne_eq_of_isTree_and_unicyclic`, `card_rootedOutOne_ne_zero_iff`: converse count
  `2 ^ (G.componentCount - 1)` and full `↔` characterization of
  `Nat.card (RootedOutOneOrientation ref r) ≠ 0`.
* `card_goodOrientation_eq_of_isTree_and_unicyclic`, `card_goodOrientation_ne_zero_iff`:
  specializations to `GoodOrientation ep`.
* `rootedOutOne_signedTail_ne_root`: the root `r` has no outgoing edge under `V = E + 1`.
* `rootedOutOne_exists_directedWalk_root`: every vertex in the root component has a directed walk
  to `r`.
* `rootedOutOne_nonroot_directedCycle_and_walk`: every non-root component has a directed cycle and
  every vertex in it has a directed walk to a vertex on that directed cycle.

## Source correspondence

Source: `Rev1-Petri.tex` (`arXiv:2509.16872v2`):
* `\label{lemma:graph}` (§3 L713–L717): full biconditional, `2 ^ (c(G) - 1)` formula, and
  directedness toward `r` or the unique directed cycle in each non-root component.
-/

public section

namespace Papers.arxiv_2509_16872

open Finset
open scoped Graph

section DefinitionsAndCounts
/-! ### Signed Heads, Directed Walks, and Biconditional Counts -/

/-- The chosen head vertex (in ambient `α`) of edge `e : E(G)` under `ref` and sign `σ`. -/
def signedHead {α β : Type*} {G : Graph α β} (ref : G.Orientation) (σ : E(G) → Bool)
    (e : E(G)) : α := if σ e then (ref.tail e).1 else (ref.head e).1

/-- Definitional unfolding of `signedHead`. -/
theorem signedHead_def {α β : Type*} {G : Graph α β} (ref : G.Orientation) (σ : E(G) → Bool)
    (e : E(G)) : signedHead ref σ e = if σ e then (ref.tail e).1 else (ref.head e).1 := by
  rw [signedHead]

/-- Every edge links its `signedTail` to its `signedHead`. -/
theorem isLink_signedTail_signedHead {α β : Type*} {G : Graph α β} (ref : G.Orientation)
    (σ : E(G) → Bool) (e : E(G)) :
    G.IsLink e.1 (signedTail ref σ e) (signedHead ref σ e) := by
  rw [signedTail_def, signedHead]; cases σ e <;> [exact ref.isLink e; exact (ref.isLink e).symm]

/-- A finite directed walk from `u` to `w` along orientation `(ref, σ)` in `G`: edges
`e₀, ..., e_{k-1}` and vertices `v₀, ..., v_k` with `v₀ = u`, `v_k = w`, `signedTail (e i) = v_i`,
and `signedHead (e i) = v_{i+1}`. -/
def IsDirectedWalk {α β : Type*} {G : Graph α β} (ref : G.Orientation) (σ : E(G) → Bool)
    (u w : α) : Prop :=
  ∃ (k : ℕ) (es : Fin k → E(G)) (vs : Fin (k + 1) → α),
    vs 0 = u ∧ vs (Fin.last k) = w ∧
    (∀ i : Fin k, signedTail ref σ (es i) = vs i.castSucc ∧ signedHead ref σ (es i) = vs i.succ)

/-- Unfolding characterization of `IsDirectedWalk`. -/
theorem isDirectedWalk_iff {α β : Type*} {G : Graph α β} (ref : G.Orientation) (σ : E(G) → Bool)
    (u w : α) :
    IsDirectedWalk ref σ u w ↔
      ∃ (k : ℕ) (es : Fin k → E(G)) (vs : Fin (k + 1) → α),
        vs 0 = u ∧ vs (Fin.last k) = w ∧
        (∀ i : Fin k, signedTail ref σ (es i) = vs i.castSucc ∧
          signedHead ref σ (es i) = vs i.succ) := Iff.rfl

/-- **Lemma 3.3 (Converse Formula)**: if `r`'s component is a tree and all other components are
unicyclic (`cyclomaticNumber = 1`, `|V| = |E|`), then there are `2 ^ (G.componentCount - 1)`
rooted good orientations. -/
theorem card_rootedOutOne_eq_of_isTree_and_unicyclic {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (ref : G.Orientation) (r : V(G))
    (hCr : (G.connectedComponentOf r.1 r.2).1.IsTree)
    (hother : ∀ C : G.ConnectedComponent, C ≠ G.connectedComponentOf r.1 r.2 →
      C.1.cyclomaticNumber = 1 ∧ V(C.1).ncard = E(C.1).ncard) :
    Nat.card (RootedOutOneOrientation ref r) = 2 ^ (G.componentCount - 1) := by
  classical
  let Cr := G.connectedComponentOf r.1 r.2
  have : ∀ C : G.ConnectedComponent, Finite V(C.1) :=
    fun C ↦ Set.Finite.to_subtype ((Set.toFinite V(G)).subset C.property.le.vertexSet_mono)
  have : ∀ C : G.ConnectedComponent, Finite E(C.1) :=
    fun C ↦ Set.Finite.to_subtype ((Set.toFinite E(G)).subset C.property.le.edgeSet_mono)
  have := Fintype.ofFinite G.ConnectedComponent
  rw [Nat.card_congr (rootedOutOneCompEquiv G ref r), Nat.card_prod, Nat.card_pi,
    card_rootedOutOne_eq_one_of_isTree _ _ _ hCr, one_mul,
    prod_congr rfl fun C _ ↦ card_allOutOne_unicyclic _ C.1.property.connected (hother C.1 C.2).2,
    prod_const, card_univ, Fintype.card_subtype_compl, Graph.componentCount_def,
    Nat.card_eq_fintype_card, Fintype.card_eq_one_iff.mpr
      ⟨(⟨Cr, rfl⟩ : {C : G.ConnectedComponent // C = Cr}), fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩]

/-- **Lemma 3.3 (Full Equivalence)**: for a finite graph `G` with `V(G).ncard = E(G).ncard + 1`,
`G` admits a good orientation rooted at `r` if and only if `r`'s component is a tree and every
other component is unicyclic (`cyclomaticNumber = 1`, `|V| = |E|`). -/
theorem card_rootedOutOne_ne_zero_iff {α β : Type*} (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (ref : G.Orientation) (r : V(G)) (hcard : V(G).ncard = E(G).ncard + 1) :
    Nat.card (RootedOutOneOrientation ref r) ≠ 0 ↔
      (G.connectedComponentOf r.1 r.2).1.IsTree ∧
        ∀ C : G.ConnectedComponent, C ≠ G.connectedComponentOf r.1 r.2 →
          C.1.cyclomaticNumber = 1 ∧ V(C.1).ncard = E(C.1).ncard := by
  constructor
  · intro hne; obtain ⟨h1, h2, -⟩ :=
    card_rootedOutOne_ne_zero_spec G ref r hcard hne; exact ⟨h1, h2⟩
  · rintro ⟨hCr, hother⟩
    rw [card_rootedOutOne_eq_of_isTree_and_unicyclic G ref r hCr hother]
    exact pow_ne_zero _ (by decide)

/-- Specialization of `card_rootedOutOne_eq_of_isTree_and_unicyclic` to `GoodOrientation ep`. -/
theorem card_goodOrientation_eq_of_isTree_and_unicyclic {n : ℕ}
    (ep : Fin n → Fin (n + 1) × Fin (n + 1))
    (hCr : ((petrieGraphOfEndpoints ep).connectedComponentOf (Fin.last n)
      (vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ (Fin.last n))).1.IsTree)
    (hother : ∀ C : (petrieGraphOfEndpoints ep).ConnectedComponent,
      C ≠ (petrieGraphOfEndpoints ep).connectedComponentOf (Fin.last n)
        (vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ (Fin.last n)) →
        C.1.cyclomaticNumber = 1 ∧ V(C.1).ncard = E(C.1).ncard) :
    Fintype.card (GoodOrientation ep) = 2 ^ ((petrieGraphOfEndpoints ep).componentCount - 1) := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (goodOrientationEquivRootedOutOne ep)]
  exact card_rootedOutOne_eq_of_isTree_and_unicyclic _ _ _ hCr hother

/-- Specialization of `card_rootedOutOne_ne_zero_iff` to `GoodOrientation ep`. -/
theorem card_goodOrientation_ne_zero_iff {n : ℕ} (ep : Fin n → Fin (n + 1) × Fin (n + 1)) :
    Fintype.card (GoodOrientation ep) ≠ 0 ↔
      ((petrieGraphOfEndpoints ep).connectedComponentOf (Fin.last n)
        (vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ (Fin.last n))).1.IsTree ∧
      ∀ C : (petrieGraphOfEndpoints ep).ConnectedComponent,
        C ≠ (petrieGraphOfEndpoints ep).connectedComponentOf (Fin.last n)
          (vertexSet_petrieGraphOfEndpoints ep ▸ Set.mem_univ (Fin.last n)) →
          C.1.cyclomaticNumber = 1 ∧ V(C.1).ncard = E(C.1).ncard := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (goodOrientationEquivRootedOutOne ep)]
  exact card_rootedOutOne_ne_zero_iff _ _ _ (by simp [Set.ncard_univ])

end DefinitionsAndCounts

section DirectednessHelpers
/-! ### Private Orbit, Walk, and Subgraph-Lifting Helpers -/

private theorem card_fiber_val_eq' {α β : Type*} {G : Graph α β} (ref : G.Orientation)
    (σ : E(G) → Bool) (hmem : ∀ e : E(G), signedTail ref σ e ∈ V(G)) (v : V(G)) :
    Nat.card {e : E(G) // (⟨signedTail ref σ e, hmem e⟩ : V(G)) = v} =
      Nat.card {e : E(G) // signedTail ref σ e = v.1} :=
  Nat.card_congr ⟨fun ⟨e, he⟩ ↦ ⟨e, congrArg Subtype.val he⟩, fun ⟨e, he⟩ ↦ ⟨e, Subtype.ext he⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem isDirectedWalk_mapLe {α β : Type*} {G H : Graph α β} (hle : H ≤ G)
    (ref : G.Orientation) (refH : H.Orientation) (hagree : ∀ e : E(H),
      (refH.tail e).1 = (ref.tail ⟨e.1, hle.edgeSet_mono e.2⟩).1 ∧
      (refH.head e).1 = (ref.head ⟨e.1, hle.edgeSet_mono e.2⟩).1)
    {σ : E(G) → Bool} {σH : E(H) → Bool}
    (hσ : ∀ e : E(H), σH e = σ ⟨e.1, hle.edgeSet_mono e.2⟩) {u w : α}
    (hw : IsDirectedWalk refH σH u w) : IsDirectedWalk ref σ u w := by
  obtain ⟨k, es, vs, h0, hlast, hstep⟩ := hw
  refine ⟨k, fun i ↦ ⟨(es i).1, hle.edgeSet_mono (es i).2⟩, vs, h0, hlast, fun i ↦ ?_⟩
  have htail : signedTail ref σ ⟨(es i).1, hle.edgeSet_mono (es i).2⟩ =
      signedTail refH σH (es i) := by
    rw [signedTail_def, signedTail_def, hσ (es i)]
    cases σ ⟨(es i).1, hle.edgeSet_mono (es i).2⟩
    · exact (hagree (es i)).1.symm
    · exact (hagree (es i)).2.symm
  have hhead : signedHead ref σ ⟨(es i).1, hle.edgeSet_mono (es i).2⟩ =
      signedHead refH σH (es i) := by
    rw [signedHead_def, signedHead_def, hσ (es i)]
    cases σ ⟨(es i).1, hle.edgeSet_mono (es i).2⟩
    · exact (hagree (es i)).2.symm
    · exact (hagree (es i)).1.symm
  exact ⟨htail.trans (hstep i).1, hhead.trans (hstep i).2⟩

private noncomputable def iterWalk {α β : Type*} {H : Graph α β} (f : V(H) → V(H))
    (P : V(H) → Prop) (eOf : ∀ w, P w → E(H))
    (hlink : ∀ w (hw : P w), H.IsLink (eOf w hw).1 w.1 (f w).1) :
    ∀ (d : ℕ) (v : V(H)), (∀ i < d, P (f^[i] v)) → H.Walk v.1 (f^[d] v).1
  | 0, _, _ => Graph.Walk.nil
  | d + 1, v, hd =>
    let w := iterWalk f P eOf hlink d (f v) fun i hi ↦ by
      rw [← Function.iterate_succ_apply f i v]; exact hd (i + 1) (Nat.succ_lt_succ hi)
    (Graph.Walk.cons (eOf v (Function.iterate_zero_apply f v ▸ hd 0 (Nat.zero_lt_succ d))).1
      (hlink v (Function.iterate_zero_apply f v ▸ hd 0 (Nat.zero_lt_succ d))) w).copy
      rfl (congrArg Subtype.val (Function.iterate_succ_apply f d v)).symm

private theorem iterWalk_support {α β : Type*} {H : Graph α β} (f : V(H) → V(H))
    (P : V(H) → Prop) (eOf : ∀ w, P w → E(H))
    (hlink : ∀ w (hw : P w), H.IsLink (eOf w hw).1 w.1 (f w).1)
    (d : ℕ) (v : V(H)) (hd : ∀ i < d, P (f^[i] v)) :
    (iterWalk f P eOf hlink d v hd).support = List.ofFn (fun i : Fin (d + 1) ↦ (f^[i.1] v).1) := by
  induction d generalizing v with
  | zero => simp [iterWalk]
  | succ d ih =>
    rw [iterWalk, Graph.Walk.support_copy, Graph.Walk.support_cons, ih]
    simp only [List.ofFn_succ, Fin.val_zero, Function.iterate_zero_apply, Fin.val_succ,
      Function.iterate_succ_apply]

private theorem iterWalk_edges {α β : Type*} {H : Graph α β} (f : V(H) → V(H))
    (P : V(H) → Prop) (eOf : ∀ w, P w → E(H))
    (hlink : ∀ w (hw : P w), H.IsLink (eOf w hw).1 w.1 (f w).1)
    (d : ℕ) (v : V(H)) (hd : ∀ i < d, P (f^[i] v)) :
    (iterWalk f P eOf hlink d v hd).edges =
      List.ofFn (fun i : Fin d ↦ (eOf (f^[i.1] v) (hd i.1 i.2)).1) := by
  have he_eq : ∀ w₁ w₂, w₁ = w₂ → ∀ (p₁ : P w₁) (p₂ : P w₂), eOf w₁ p₁ = eOf w₂ p₂ := by
    rintro w _ rfl _ _; rfl
  induction d generalizing v with
  | zero => simp [iterWalk]
  | succ d ih =>
    rw [iterWalk, Graph.Walk.edges_copy, Graph.Walk.edges_cons, ih, List.ofFn_succ]
    refine congrArg₂ List.cons (congrArg Subtype.val (he_eq _ _ rfl _ _)) (congrArg List.ofFn
      (funext fun i ↦ congrArg Subtype.val
        (he_eq _ _ (Function.iterate_succ_apply f i.1 v).symm _ _)))

private theorem orbit_first_repeat {V : Type*} [Finite V] (f : V → V) (v : V) :
    ∃ (a d : ℕ), 0 < d ∧ f^[d] (f^[a] v) = f^[a] v ∧
      ∀ i j, i < d → j < d → f^[i] (f^[a] v) = f^[j] (f^[a] v) → i = j := by
  classical
  have := Fintype.ofFinite V
  have hex : ∃ b : ℕ, ∃ a < b, f^[a] v = f^[b] v := by
    obtain ⟨i, j, hne, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card V + 1) ↦ f^[i.1] v) (by simp)
    rcases lt_or_gt_of_ne (Fin.ext_iff.not.mp hne) with hlt | hlt
    · exact ⟨j.1, i.1, hlt, heq⟩
    · exact ⟨i.1, j.1, hlt, heq.symm⟩
  let b := Nat.find hex
  obtain ⟨a, hab, heq⟩ := Nat.find_spec hex
  let d := b - a
  have hd_pos : 0 < d := by omega
  have hd_eq : f^[d] (f^[a] v) = f^[a] v := by
    rw [← Function.iterate_add_apply, show d + a = b by omega]; exact heq.symm
  refine ⟨a, d, hd_pos, hd_eq, fun i j hi hj hij ↦ ?_⟩
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    have hmin := Nat.find_min hex (show a + j < b by omega)
    refine hmin ⟨a + i, by omega, ?_⟩
    rw [Nat.add_comm a i, Function.iterate_add_apply, Nat.add_comm a j,
      Function.iterate_add_apply, hij]
  · rfl
  · exfalso
    have hmin := Nat.find_min hex (show a + i < b by omega)
    refine hmin ⟨a + j, by omega, ?_⟩
    rw [Nat.add_comm a j, Function.iterate_add_apply, Nat.add_comm a i,
      Function.iterate_add_apply, hij]

private theorem iter_cycle {α β : Type*} {H : Graph α β} (f : V(H) → V(H))
    (P : V(H) → Prop) (eOf : ∀ w, P w → E(H))
    (hlink : ∀ w (hw : P w), H.IsLink (eOf w hw).1 w.1 (f w).1)
    (htail_inj : ∀ w₁ w₂ hw₁ hw₂, (eOf w₁ hw₁).1 = (eOf w₂ hw₂).1 → w₁ = w₂)
    (u : V(H)) (d : ℕ) (hd_pos : 0 < d) (hd_eq : f^[d] u = u) (hd_P : ∀ i < d, P (f^[i] u))
    (hdist : ∀ i j, i < d → j < d → f^[i] u = f^[j] u → i = j) :
    ∃ c : H.Walk u.1 u.1,
      c.IsCycle ∧ (eOf u (Function.iterate_zero_apply f u ▸ hd_P 0 hd_pos)).1 ∈ c.edges := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  let e₀ := eOf u (Function.iterate_zero_apply f u ▸ hd_P 0 hd_pos)
  let p₀ := iterWalk f P eOf hlink m (f u) fun i hi ↦ by
    rw [← Function.iterate_succ_apply f i u]; exact hd_P (i + 1) (Nat.succ_lt_succ hi)
  let p : H.Walk (f u).1 u.1 :=
    p₀.copy rfl (congrArg Subtype.val ((Function.iterate_succ_apply f m u).trans hd_eq))
  let c : H.Walk u.1 u.1 := Graph.Walk.cons e₀.1 (hlink u _) p
  have hp_path : p.IsPath := by
    rw [Graph.Walk.isPath_def, Graph.Walk.support_copy, iterWalk_support, List.nodup_ofFn]
    intro i j hij
    let idx (k : Fin (m + 1)) : ℕ := if k.1 < m then k.1 + 1 else 0
    have hidx_lt : ∀ k : Fin (m + 1), idx k < m + 1 := fun k ↦ by
      dsimp only [idx]; split_ifs <;> omega
    have hidx_eq : ∀ k : Fin (m + 1), f^[k.1] (f u) = f^[idx k] u := fun k ↦ by
      dsimp only [idx]; split_ifs with hk
      · exact (Function.iterate_succ_apply f k.1 u).symm
      · have hkm : k.1 = m := by omega
        rw [hkm, ← Function.iterate_succ_apply f m u, hd_eq, Function.iterate_zero_apply]
    have hij' : f^[idx i] u = f^[idx j] u := by
      rw [← hidx_eq i, ← hidx_eq j]; exact Subtype.ext hij
    have hidx_eq_ij := hdist (idx i) (idx j) (hidx_lt i) (hidx_lt j) hij'
    dsimp only [idx] at hidx_eq_ij; apply Fin.ext
    split_ifs at hidx_eq_ij <;> omega
  have he0_not_mem : e₀.1 ∉ p.edges := by
    rw [Graph.Walk.edges_copy, iterWalk_edges, List.mem_ofFn]
    rintro ⟨i, hi⟩
    have hwu : f^[i.1] (f u) = u := htail_inj _ _ _ _ hi
    rw [← Function.iterate_succ_apply f i.1 u] at hwu
    have heq0 := hdist (i.1 + 1) 0 (Nat.succ_lt_succ i.2) hd_pos
      (hwu.trans (Function.iterate_zero_apply f u).symm)
    omega
  exact ⟨c, (Graph.Walk.cons_isCycle_iff e₀.1 (hlink u _) p).mpr ⟨hp_path, he0_not_mem⟩,
    by dsimp only [c, e₀]; simp⟩

private theorem tree_directedWalk_root {α β : Type*} {T : Graph α β} [Finite V(T)]
    (hT : T.IsTree) (refT : T.Orientation) (rT : V(T)) (σT : RootedOutOneOrientation refT rT)
    (v : V(T)) : IsDirectedWalk refT σT.1 v.1 rT.1 := by
  classical
  have := Fintype.ofFinite V(T)
  have hex_out : ∀ w : V(T), w ≠ rT → ∃ e : E(T), signedTail refT σT.1 e = w.1 := fun w hw ↦
    let ⟨e⟩ := (Nat.card_ne_zero.mp
      (((isRootedOutOneOrientation_iff refT rT σT.1).mp σT.2 w hw) ▸ one_ne_zero)).1
    ⟨e.1, e.2⟩
  let outEdge (w : V(T)) (hw : w ≠ rT) : E(T) := Classical.choose (hex_out w hw)
  have hout_tail : ∀ w (hw : w ≠ rT), signedTail refT σT.1 (outEdge w hw) = w.1 :=
    fun w hw ↦ Classical.choose_spec (hex_out w hw)
  let f : V(T) → V(T) := fun w ↦ if hw : w = rT then rT else
    ⟨signedHead refT σT.1 (outEdge w hw), (isLink_signedTail_signedHead refT σT.1 _).right_mem⟩
  let P : V(T) → Prop := fun w ↦ w ≠ rT
  have hex_r : ∃ m : ℕ, f^[m] v = rT := by
    by_contra hno; push Not at hno
    obtain ⟨a, d, hd_pos, hd_eq, hdist⟩ := orbit_first_repeat f v
    let u := f^[a] v
    have hd_P : ∀ i < d, P (f^[i] u) := fun i _ ↦ by
      dsimp only [u, P]; rw [← Function.iterate_add_apply]; exact hno (i + a)
    let eOf (w : V(T)) (hw : P w) : E(T) := outEdge w hw
    have hlink : ∀ w (hw : P w), T.IsLink (eOf w hw).1 w.1 (f w).1 := fun w hw ↦ by
      have hf : f w = ⟨signedHead refT σT.1 (outEdge w hw),
          (isLink_signedTail_signedHead refT σT.1 _).right_mem⟩ := by
        dsimp only [f]; split_ifs with h; exacts [(hw h).elim, rfl]
      rw [hf, ← hout_tail w hw]; exact isLink_signedTail_signedHead refT σT.1 (outEdge w hw)
    have htail_inj : ∀ w₁ w₂ hw₁ hw₂, (eOf w₁ hw₁).1 = (eOf w₂ hw₂).1 → w₁ = w₂ :=
      fun w₁ w₂ hw₁ hw₂ h ↦ Subtype.ext <| by
        dsimp only [eOf] at h; rw [← hout_tail w₁ hw₁, ← hout_tail w₂ hw₂, Subtype.ext h]
    obtain ⟨c, hc, -⟩ := iter_cycle f P eOf hlink htail_inj u d hd_pos hd_eq hd_P hdist
    exact (Graph.isForest_def.mp hT.isForest c) hc
  let k := Nat.find hex_r
  have hk_eq : f^[k] v = rT := Nat.find_spec hex_r
  have hk_min : ∀ i < k, f^[i] v ≠ rT := fun i hi ↦ Nat.find_min hex_r hi
  refine ⟨k, fun i ↦ outEdge (f^[i.1] v) (hk_min i.1 i.2), fun i ↦ (f^[i.1] v).1,
    rfl, congrArg Subtype.val hk_eq, fun i ↦ ⟨hout_tail _ (hk_min i.1 i.2), ?_⟩⟩
  have hf : f (f^[i.1] v) = ⟨signedHead refT σT.1 (outEdge _ (hk_min i.1 i.2)),
      (isLink_signedTail_signedHead refT σT.1 _).right_mem⟩ := by
    dsimp only [f]; split_ifs with h; exacts [(hk_min i.1 i.2 h).elim, rfl]
  dsimp only; rw [Fin.val_succ, Function.iterate_succ_apply']
  exact (congrArg Subtype.val hf).symm

private theorem deleteEdges_isTree_of_not_isBridge {α β : Type*} {U : Graph α β}
    [Finite V(U)] [Finite E(U)] (hconn : U.Connected) (hcard : V(U).ncard = E(U).ncard)
    {e₀ : β} (he₀ : e₀ ∈ E(U)) (hnb : ¬ U.IsBridge e₀) :
    (U.deleteEdges {e₀}).IsTree := by
  have : Finite V(U.deleteEdges {e₀}) := by rw [Graph.vertexSet_deleteEdges]; infer_instance
  have : Finite E(U.deleteEdges {e₀}) :=
    Set.Finite.to_subtype ((Set.toFinite E(U)).subset Graph.deleteEdges_le.edgeSet_mono)
  have hTconn : (U.deleteEdges {e₀}).Connected := by
    rw [← Graph.componentCount_eq_one_iff, Graph.componentCount_deleteEdges_of_not_isBridge hnb,
      Graph.componentCount_eq_one_iff]
    exact hconn
  have hTcard : V(U.deleteEdges {e₀}).ncard = E(U.deleteEdges {e₀}).ncard + 1 := by
    rw [Graph.vertexSet_deleteEdges, Graph.edgeSet_deleteEdges]
    have := Set.ncard_sdiff_singleton_add_one he₀ (Set.toFinite E(U)); omega
  exact Graph.isTree_iff_connected_and_ncard_vertexSet_eq.mpr ⟨hTconn, hTcard⟩

private noncomputable def restrictAllOutOneDeleteEdges {α β : Type*} {U : Graph α β}
    (refU : U.Orientation) (σU : AllOutOneOrientation refU)
    (e₀ : E(U)) :
    RootedOutOneOrientation
      (restrictOrientation (@Graph.deleteEdges_le _ _ U {e₀.1}) refU
        fun _ ↦ ⟨(refU.tail _).2, (refU.head _).2⟩)
      (⟨signedTail refU σU.1 e₀, (isLink_signedTail_signedHead refU σU.1 e₀).left_mem⟩ :
        V(U.deleteEdges {e₀.1})) :=
  let T := U.deleteEdges {e₀.1}
  let refT : T.Orientation := restrictOrientation (@Graph.deleteEdges_le _ _ U {e₀.1}) refU
    fun _ ↦ ⟨(refU.tail _).2, (refU.head _).2⟩
  ⟨fun f : E(T) ↦ σU.1 ⟨f.1, (@Graph.deleteEdges_le _ _ U {e₀.1}).edgeSet_mono f.2⟩,
    (isRootedOutOneOrientation_iff refT _ _).mpr fun v hv ↦ by
      have hcov : ∀ e : E(U), e ≠ e₀ → e.1 ∈ E(T) := fun e hne ↦ by
        rw [Graph.edgeSet_deleteEdges]; exact ⟨e.2, fun h ↦ hne (Subtype.ext h)⟩
      have hne : signedTail refU σU.1 e₀ ≠ v.1 := fun h ↦ hv (Subtype.ext h.symm)
      have hfib := card_fiber_sdiff_singleton (@Graph.deleteEdges_le _ _ U {e₀.1}) refU refT
        (fun _ ↦ ⟨restrictOrientation_tail _ _ _ _, restrictOrientation_head _ _ _ _⟩)
        hcov σU.1 v.1 hne
      exact hfib.symm.trans ((isAllOutOneOrientation_iff refU σU.1).mp σU.2
        ⟨v.1, (@Graph.deleteEdges_le _ _ U {e₀.1}).vertexSet_mono v.2⟩)⟩

end DirectednessHelpers

section DirectednessTheorems
/-! ### Directedness Theorems for Lemma 3.3 -/

/-- **Lemma 3.3 (Root Outdegree Zero)**: on a finite graph `G` with `V(G).ncard = E(G).ncard + 1`,
in any good orientation rooted at `r`, no edge has tail `r.1`. -/
theorem rootedOutOne_signedTail_ne_root {α β : Type*} (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (ref : G.Orientation) (r : V(G)) (hcard : V(G).ncard = E(G).ncard + 1)
    (σ : RootedOutOneOrientation ref r) (e : E(G)) :
    signedTail ref σ.1 e ≠ r.1 := by
  have := Fintype.ofFinite V(G); have := Fintype.ofFinite E(G)
  let hmem : ∀ f : E(G), signedTail ref σ.1 f ∈ V(G) :=
    fun f ↦ (isLink_signedTail_signedHead ref σ.1 f).left_mem
  have hemp := fiber_isEmpty_of_card_add_one
    (fun f : E(G) ↦ (⟨signedTail ref σ.1 f, hmem f⟩ : V(G))) r
    (by rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard]; exact hcard.symm)
    fun w hw ↦ (card_fiber_val_eq' ref σ.1 hmem w).trans
      ((isRootedOutOneOrientation_iff ref r σ.1).mp σ.2 w hw)
  exact fun he ↦ hemp.false ⟨e, Subtype.ext he⟩

/-- **Lemma 3.3 (Root Component Directedness)**: on a finite graph `G` with
`V(G).ncard = E(G).ncard + 1` and a good orientation `σ` rooted at `r`, every vertex in `r`'s
component admits a finite directed walk along `σ` ending at `r.1`. -/
theorem rootedOutOne_exists_directedWalk_root {α β : Type*} (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (ref : G.Orientation) (r : V(G)) (hcard : V(G).ncard = E(G).ncard + 1)
    (σ : RootedOutOneOrientation ref r) {v : α}
    (hv : v ∈ V((G.connectedComponentOf r.1 r.2).1)) :
    IsDirectedWalk ref σ.1 v r.1 := by
  let Cr := G.connectedComponentOf r.1 r.2
  have hne : Nat.card (RootedOutOneOrientation ref r) ≠ 0 := by
    have : Nonempty (RootedOutOneOrientation ref r) := ⟨σ⟩; exact Nat.card_pos.ne'
  obtain ⟨hCr, -, -⟩ := card_rootedOutOne_ne_zero_spec G ref r hcard hne
  have : Finite V(Cr.1) :=
    Set.Finite.to_subtype ((Set.toFinite V(G)).subset Cr.property.le.vertexSet_mono)
  let σCr := (rootedOutOneCompEquiv G ref r σ).1
  have hw := tree_directedWalk_root hCr (compRefOrientation ref Cr)
    ⟨r.1, G.mem_vertexSet_connectedComponentOf_self r.2⟩ σCr ⟨v, hv⟩
  exact isDirectedWalk_mapLe Cr.property.le ref (compRefOrientation ref Cr)
    (fun e ↦ ⟨compRefOrientation_tail ref Cr e, compRefOrientation_head ref Cr e⟩)
    (fun e ↦ rootedOutOneCompEquiv_fst_apply G ref r σ e) hw

/-- **Lemma 3.3 (Non-Root Component Directedness and Cycle)**: on a finite graph `G` with
`V(G).ncard = E(G).ncard + 1` and a good orientation `σ` rooted at `r`, every non-root component
`C ≠ G.connectedComponentOf r.1 r.2` admits a directed cycle along `σ`, and every vertex in
`V(C.1)` admits a directed walk along `σ` to a vertex on that directed cycle. -/
theorem rootedOutOne_nonroot_directedCycle_and_walk {α β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (ref : G.Orientation) (r : V(G))
    (hcard : V(G).ncard = E(G).ncard + 1) (σ : RootedOutOneOrientation ref r)
    (C : G.ConnectedComponent) (hC : C ≠ G.connectedComponentOf r.1 r.2) :
    ∃ (k : ℕ) (hk : 0 < k) (es : Fin k → E(G)),
      Function.Injective es ∧
      (∀ i : Fin k, (es i).1 ∈ E(C.1)) ∧
      (∀ i : Fin k, signedHead ref σ.1 (es i) =
        signedTail ref σ.1 (es ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩)) ∧
      (∀ v : α, v ∈ V(C.1) →
        ∃ j : Fin k, IsDirectedWalk ref σ.1 v (signedTail ref σ.1 (es j))) := by
  classical
  have hne : Nat.card (RootedOutOneOrientation ref r) ≠ 0 := by
    have : Nonempty (RootedOutOneOrientation ref r) := ⟨σ⟩; exact Nat.card_pos.ne'
  obtain ⟨-, hother, -⟩ := card_rootedOutOne_ne_zero_spec G ref r hcard hne
  have hVC_eq_EC := (hother C hC).2
  have : Finite V(C.1) :=
    Set.Finite.to_subtype ((Set.toFinite V(G)).subset C.property.le.vertexSet_mono)
  have : Finite E(C.1) :=
    Set.Finite.to_subtype ((Set.toFinite E(G)).subset C.property.le.edgeSet_mono)
  have := Fintype.ofFinite V(C.1)
  let refC := compRefOrientation ref C
  let σC : AllOutOneOrientation refC := (rootedOutOneCompEquiv G ref r σ).2 ⟨C, hC⟩
  have hσC_eq : ∀ e : E(C.1), σC.1 e = σ.1 ⟨e.1, C.property.le.edgeSet_mono e.2⟩ :=
    fun e ↦ rootedOutOneCompEquiv_snd_apply G ref r σ ⟨C, hC⟩ e
  have hex_out : ∀ w : V(C.1), ∃ e : E(C.1), signedTail refC σC.1 e = w.1 := fun w ↦
    let ⟨e⟩ := (Nat.card_ne_zero.mp
      (((isAllOutOneOrientation_iff refC σC.1).mp σC.2 w) ▸ one_ne_zero)).1
    ⟨e.1, e.2⟩
  let outEdge (w : V(C.1)) : E(C.1) := Classical.choose (hex_out w)
  have hout_tail : ∀ w : V(C.1), signedTail refC σC.1 (outEdge w) = w.1 :=
    fun w ↦ Classical.choose_spec (hex_out w)
  let f : V(C.1) → V(C.1) := fun w ↦
    ⟨signedHead refC σC.1 (outEdge w), (isLink_signedTail_signedHead refC σC.1 _).right_mem⟩
  obtain ⟨v₀, hv₀⟩ := C.property.connected.nonempty
  obtain ⟨a, k, hk, hk_eq, hdist⟩ := orbit_first_repeat f ⟨v₀, hv₀⟩
  let u := f^[a] ⟨v₀, hv₀⟩
  let esC : Fin k → E(C.1) := fun i ↦ outEdge (f^[i.1] u)
  let es : Fin k → E(G) := fun i ↦ ⟨(esC i).1, C.property.le.edgeSet_mono (esC i).2⟩
  have htailG : ∀ e : E(C.1), signedTail ref σ.1 ⟨e.1, C.property.le.edgeSet_mono e.2⟩ =
      signedTail refC σC.1 e := fun e ↦ by
    rw [signedTail_def, signedTail_def, hσC_eq e]
    cases σ.1 ⟨e.1, C.property.le.edgeSet_mono e.2⟩
    · exact (compRefOrientation_tail ref C e).symm
    · exact (compRefOrientation_head ref C e).symm
  have hheadG : ∀ e : E(C.1), signedHead ref σ.1 ⟨e.1, C.property.le.edgeSet_mono e.2⟩ =
      signedHead refC σC.1 e := fun e ↦ by
    rw [signedHead_def, signedHead_def, hσC_eq e]
    cases σ.1 ⟨e.1, C.property.le.edgeSet_mono e.2⟩
    · exact (compRefOrientation_head ref C e).symm
    · exact (compRefOrientation_tail ref C e).symm
  have hes_inj : Function.Injective es := fun i j hij ↦ Fin.ext <| by
    have hesC : esC i = esC j := Subtype.ext (congrArg (fun e : E(G) ↦ e.1) hij)
    have hvu : f^[i.1] u = f^[j.1] u := Subtype.ext <| by
      rw [← hout_tail (f^[i.1] u), ← hout_tail (f^[j.1] u)]
      exact congrArg (signedTail refC σC.1) hesC
    exact hdist i.1 j.1 i.2 j.2 hvu
  have hcyc_step : ∀ i : Fin k, signedHead ref σ.1 (es i) =
      signedTail ref σ.1 (es ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩) := fun i ↦ by
    rw [hheadG (esC i), htailG (esC ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩), hout_tail]
    change (f (f^[i.1] u)).1 = (f^[((i.1 + 1) % k)] u).1
    rw [← Function.iterate_succ_apply' f i.1 u]
    rcases Nat.lt_or_eq_of_le (show i.1 + 1 ≤ k from i.2) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt]
    · rw [heq, Nat.mod_self, show (i.1).succ = k from heq, hk_eq, Function.iterate_zero_apply]
  let e₀ := esC ⟨0, hk⟩
  have hlink : ∀ w (_ : True), C.1.IsLink (outEdge w).1 w.1 (f w).1 := fun w _ ↦ by
    rw [← hout_tail w]; exact isLink_signedTail_signedHead refC σC.1 (outEdge w)
  have htail_inj : ∀ w₁ w₂ (_ : True) (_ : True), (outEdge w₁).1 = (outEdge w₂).1 → w₁ = w₂ :=
    fun w₁ w₂ _ _ h ↦ Subtype.ext <| by
      rw [← hout_tail w₁, ← hout_tail w₂, Subtype.ext h]
  obtain ⟨c, hc, he₀_mem⟩ := iter_cycle f (fun _ ↦ True) (fun w _ ↦ outEdge w)
    hlink htail_inj u k hk hk_eq (fun _ _ ↦ trivial) hdist
  have hnb : ¬ C.1.IsBridge e₀.1 := Graph.Walk.IsCycle.not_isBridge_of_le le_rfl hc he₀_mem
  let T := C.1.deleteEdges {e₀.1}
  have hT : T.IsTree := deleteEdges_isTree_of_not_isBridge C.property.connected hVC_eq_EC e₀.2 hnb
  have : Finite V(T) :=
    Set.Finite.to_subtype ((Set.toFinite V(C.1)).subset Graph.deleteEdges_le.vertexSet_mono)
  let refT : T.Orientation := restrictOrientation Graph.deleteEdges_le refC
    fun _ ↦ ⟨(refC.tail _).2, (refC.head _).2⟩
  let uT : V(T) := ⟨signedTail refC σC.1 e₀, (isLink_signedTail_signedHead refC σC.1 e₀).left_mem⟩
  let σT := restrictAllOutOneDeleteEdges refC σC e₀
  refine ⟨k, hk, es, hes_inj, fun i ↦ (esC i).2, hcyc_step, fun v hv ↦ ⟨⟨0, hk⟩, ?_⟩⟩
  have hu_eq : signedTail ref σ.1 (es ⟨0, hk⟩) = uT.1 := htailG (esC ⟨0, hk⟩)
  rw [hu_eq]
  have hwT := tree_directedWalk_root hT refT uT σT ⟨v, hv⟩
  have hwC := isDirectedWalk_mapLe (@Graph.deleteEdges_le _ _ C.1 {e₀.1}) refC refT
    (fun e ↦ ⟨restrictOrientation_tail _ _ _ _, restrictOrientation_head _ _ _ _⟩)
    (fun _ ↦ rfl) hwT
  exact isDirectedWalk_mapLe C.property.le ref refC
    (fun e ↦ ⟨compRefOrientation_tail ref C e, compRefOrientation_head ref C e⟩)
    hσC_eq hwC

end DirectednessTheorems

end Papers.arxiv_2509_16872
