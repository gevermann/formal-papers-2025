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
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2512_10177.Defs
public import Papers.arxiv_2512_10177.MatchingGraphs
import Papers.arxiv_2512_10177.DoubleEdgesAndExamples
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.FinCases

/-!
# Even Cycles via Near-Perfect Matchings of Ear Graphs

This module formalizes Section 4.2 (`def:ear-graph` and `lem:even-cycles`) of the paper,
establishing that every even cycle `cycleGraph (2 * k)` (`k ≥ 2`) and hence every cycle
`cycleGraph m` (`m ≥ 3`) is realizable as a finite-base Bell coloring graph. All results are
proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_10177

open SimpleGraph

/-! ### Special Case `C₄`: `bellGraph (K₂ ⊔ K̄₂) 2 ≃g cycleGraph 4` -/

/-- The `4`-vertex graph `K₂ ⊔ K̄₂` on `Fin 4` with a single edge between `0` and `1` and two
isolated vertices `2` and `3`. -/
def k2SumBot2 : SimpleGraph (Fin 4) where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩)
    (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨h0, h1⟩ ↦ by cases h0.symm.trans h1)
    (fun ⟨h1, h0⟩ ↦ by cases h1.symm.trans h0)⟩

/-- Unfolded definition of `k2SumBot2`. -/
theorem k2SumBot2_def :
    k2SumBot2 =
      { Adj := fun x y ↦ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
        symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩)
          (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩
        loopless := ⟨fun _ h ↦ h.elim (fun ⟨h0, h1⟩ ↦ by cases h0.symm.trans h1)
          (fun ⟨h1, h0⟩ ↦ by cases h1.symm.trans h0)⟩ } := by rfl

/-- Adjacency characterization for `k2SumBot2`. -/
@[simp]
theorem k2SumBot2_adj {x y : Fin 4} :
    k2SumBot2.Adj x y ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := Iff.rfl

private local instance instDecidableRelK2SumBot2Adj : DecidableRel k2SumBot2.Adj := fun x y ↦
  inferInstanceAs (Decidable ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))

private def ofFinsetList {V : Type*} {G : SimpleGraph V} (L : List (Finset V)) {k : ℕ}
    (hk : L.length = k) (hdisj : L.Pairwise Disjoint) (hcov : ∀ v : V, ∃ s ∈ L, v ∈ s)
    (hind : ∀ s ∈ L, G.IsIndepSet (s : Set V)) : StablePartition G k where
  parts := (L.map (fun s : Finset V ↦ (s : Set V)) : List (Set V))
  card_parts := by simp [hk]
  pairwise_disjoint := ⟨L.map (fun s : Finset V ↦ (s : Set V)), rfl,
    hdisj.map _ fun _ _ h ↦ Finset.disjoint_coe.mpr h⟩
  exists_mem v := by
    obtain ⟨s, hs, hv⟩ := hcov v
    exact ⟨(s : Set V), Multiset.mem_coe.mpr (List.mem_map_of_mem hs), Finset.mem_coe.mpr hv⟩
  isIndepSet_of_mem := by
    intro t ht; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ht)
    exact hind s hs

private theorem ofFinsetList_eq_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {L₁ L₂ : List (Finset V)} {hk₁ : L₁.length = k} {hk₂ : L₂.length = k}
    {hd₁ hd₂ hc₁ hc₂ hi₁ hi₂} :
    ofFinsetList (G := G) L₁ hk₁ hd₁ hc₁ hi₁ = ofFinsetList L₂ hk₂ hd₂ hc₂ hi₂ ↔ L₁.Perm L₂ := by
  rw [← StablePartition.parts_inj]
  change Multiset.map (fun s : Finset V ↦ (s : Set V)) (L₁ : Multiset (Finset V)) =
    Multiset.map (fun s : Finset V ↦ (s : Set V)) (L₂ : Multiset (Finset V)) ↔ L₁.Perm L₂
  rw [(Multiset.map_injective Finset.coe_injective).eq_iff, Multiset.coe_eq_coe]

private theorem eraseVertex_ofFinsetList_eq_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {v : V} {L₁ L₂ : List (Finset V)} {hk₁ : L₁.length = k} {hk₂ : L₂.length = k}
    {hd₁ hd₂ hc₁ hc₂ hi₁ hi₂} :
    (ofFinsetList (G := G) L₁ hk₁ hd₁ hc₁ hi₁).eraseVertex v =
      (ofFinsetList (G := G) L₂ hk₂ hd₂ hc₂ hi₂).eraseVertex v ↔
        (L₁.map (·.erase v)).Perm (L₂.map (·.erase v)) := by
  have her : ∀ (L : List (Finset V)) (hk : L.length = k) hd hc hi,
      (ofFinsetList (G := G) L hk hd hc hi).eraseVertex v =
        Multiset.map (fun s : Finset V ↦ (s : Set V)) (L.map (·.erase v) : Multiset (Finset V)) :=
    fun L _ _ _ _ ↦ by
      rw [StablePartition.eraseVertex_def]
      change ((L.map (fun s : Finset V ↦ (s : Set V)) : List (Set V)) : Multiset (Set V)).map
          (· \ {v}) =
        Multiset.map (fun s : Finset V ↦ (s : Set V))
          ((L.map (·.erase v) : List (Finset V)) : Multiset (Finset V))
      simp only [Multiset.map_coe, Multiset.coe_eq_coe, List.map_map]
      have hfn : ((· \ {v}) ∘ fun s : Finset V ↦ (s : Set V)) =
          ((fun s : Finset V ↦ (s : Set V)) ∘ (·.erase v)) := by
        funext s; simp [Finset.coe_erase]
      rw [hfn]
  rw [her, her, (Multiset.map_injective Finset.coe_injective).eq_iff, Multiset.coe_eq_coe]

private def k2SumBot2Table : Fin 4 → List (Finset (Fin 4))
  | 0 => [{0, 2, 3}, {1}]
  | 1 => [{0, 2}, {1, 3}]
  | 2 => [{0}, {1, 2, 3}]
  | 3 => [{0, 3}, {1, 2}]

private theorem k2SumBot2Table_len (a : Fin 4) : (k2SumBot2Table a).length = 2 := by
  fin_cases a <;> rfl

private theorem k2SumBot2Table_disj (a : Fin 4) : (k2SumBot2Table a).Pairwise Disjoint := by
  fin_cases a <;> decide

private theorem k2SumBot2Table_cov (a : Fin 4) (v : Fin 4) : ∃ s ∈ k2SumBot2Table a, v ∈ s := by
  fin_cases a <;> revert v <;> decide

private theorem k2SumBot2Table_indep (a : Fin 4) :
    ∀ s ∈ k2SumBot2Table a, k2SumBot2.IsIndepSet (s : Set (Fin 4)) := by
  fin_cases a <;> decide

private theorem stablePartition_k2SumBot2_cases (P : StablePartition k2SumBot2 2) :
    ∃ a : Fin 4, P = ofFinsetList (k2SumBot2Table a) (k2SumBot2Table_len a)
      (k2SumBot2Table_disj a) (k2SumBot2Table_cov a) (k2SumBot2Table_indep a) := by
  have h01 : P.partOf 0 ≠ P.partOf 1 := P.partOf_ne_of_adj (by simp)
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem (P.partOf_mem 0)
  have h1R : P.partOf 1 ∈ R :=
    (Multiset.mem_cons.mp (hR ▸ P.partOf_mem 1)).resolve_left h01.symm
  obtain ⟨R', hR'⟩ := Multiset.exists_cons_of_mem h1R
  have hcard0 : R'.card = 0 := by
    have hc := P.card_parts
    rw [hR, hR', Multiset.card_cons, Multiset.card_cons] at hc; omega
  have hparts : P.parts = P.partOf 0 ::ₘ P.partOf 1 ::ₘ 0 := by
    rw [hR, hR', Multiset.card_eq_zero.mp hcard0]
  have hmem_or : ∀ v : Fin 4, P.partOf v = P.partOf 0 ∨ P.partOf v = P.partOf 1 := fun v ↦ by
    have hm := P.partOf_mem v
    rw [hparts, Multiset.mem_cons, Multiset.mem_cons] at hm
    exact hm.elim Or.inl fun h ↦ Or.inr (h.resolve_right (Multiset.notMem_zero _))
  have hQ : ∀ (a : Fin 4) (s : Finset (Fin 4)) (v : Fin 4),
      s ∈ k2SumBot2Table a → v ∈ s →
      (ofFinsetList (k2SumBot2Table a) (k2SumBot2Table_len a)
        (k2SumBot2Table_disj a) (k2SumBot2Table_cov a) (k2SumBot2Table_indep a)).partOf v =
        (s : Set (Fin 4)) := fun a s v hs hv ↦
    StablePartition.partOf_eq_of_mem _
      (by simp only [ofFinsetList, Multiset.mem_coe, List.mem_map]; exact ⟨s, hs, rfl⟩) hv
  have hsplit : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x ↦ by fin_cases x <;> simp
  rcases hmem_or 2 with h2 | h2 <;> rcases hmem_or 3 with h3 | h3
  · have h21 : P.partOf 2 ≠ P.partOf 1 := fun h ↦ h01 (h2.symm.trans h)
    have h31 : P.partOf 3 ≠ P.partOf 1 := fun h ↦ h01 (h3.symm.trans h)
    refine ⟨0, StablePartition.eq_of_forall_partOf_eq fun v ↦ ?_⟩
    rcases hsplit v with rfl | rfl | rfl | rfl
    · rw [hQ 0 {0, 2, 3} 0 (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, h01.symm, h2, h3]
    · rw [hQ 0 {1} 1 (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, h01, h21, h31]
    · rw [hQ 0 {0, 2, 3} 2 (by decide) (by decide), h2]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, h01.symm, h2, h3]
    · rw [hQ 0 {0, 2, 3} 3 (by decide) (by decide), h3]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, h01.symm, h2, h3]
  · have h21 : P.partOf 2 ≠ P.partOf 1 := fun h ↦ h01 (h2.symm.trans h)
    have h30 : P.partOf 3 ≠ P.partOf 0 := fun h ↦ h01 (h.symm.trans h3)
    refine ⟨1, StablePartition.eq_of_forall_partOf_eq fun v ↦ ?_⟩
    rcases hsplit v with rfl | rfl | rfl | rfl
    · rw [hQ 1 {0, 2} 0 (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, h01.symm, h2, h30]
    · rw [hQ 1 {1, 3} 1 (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, h01, h21, h3]
    · rw [hQ 1 {0, 2} 2 (by decide) (by decide), h2]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, h01.symm, h2, h30]
    · rw [hQ 1 {1, 3} 3 (by decide) (by decide), h3]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, h01, h21, h3]
  · have h20 : P.partOf 2 ≠ P.partOf 0 := fun h ↦ h01 (h.symm.trans h2)
    have h31 : P.partOf 3 ≠ P.partOf 1 := fun h ↦ h01 (h3.symm.trans h)
    refine ⟨3, StablePartition.eq_of_forall_partOf_eq fun v ↦ ?_⟩
    rcases hsplit v with rfl | rfl | rfl | rfl
    · rw [hQ 3 {0, 3} 0 (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, h01.symm, h20, h3]
    · rw [hQ 3 {1, 2} 1 (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, h01, h2, h31]
    · rw [hQ 3 {1, 2} 2 (by decide) (by decide), h2]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, h01, h2, h31]
    · rw [hQ 3 {0, 3} 3 (by decide) (by decide), h3]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, h01.symm, h20, h3]
  · have h20 : P.partOf 2 ≠ P.partOf 0 := fun h ↦ h01 (h.symm.trans h2)
    have h30 : P.partOf 3 ≠ P.partOf 0 := fun h ↦ h01 (h.symm.trans h3)
    refine ⟨2, StablePartition.eq_of_forall_partOf_eq fun v ↦ ?_⟩
    rcases hsplit v with rfl | rfl | rfl | rfl
    · rw [hQ 2 {0} 0 (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, h01.symm, h20, h30]
    · rw [hQ 2 {1, 2, 3} 1 (by decide) (by decide)]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, h01, h2, h3]
    · rw [hQ 2 {1, 2, 3} 2 (by decide) (by decide), h2]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, h01, h2, h3]
    · rw [hQ 2 {1, 2, 3} 3 (by decide) (by decide), h3]
      ext x; rcases hsplit x with rfl | rfl | rfl | rfl <;>
        simp [StablePartition.mem_partOf_iff, h01, h2, h3]

/-- The Bell `2`-coloring graph of `K₂ ⊔ K̄₂` is isomorphic to the `4`-cycle `C₄`. -/
noncomputable def bellGraphK2SumBot2TwoIsoCycleFour :
    bellGraph k2SumBot2 2 ≃g cycleGraph 4 := by
  have hinj_perm : ∀ a b : Fin 4, (k2SumBot2Table a).Perm (k2SumBot2Table b) → a = b := by
    decide
  have hadj : ∀ a b : Fin 4,
      (∃ v : Fin 4, ¬ (k2SumBot2Table a).Perm (k2SumBot2Table b) ∧
        ((k2SumBot2Table a).map (·.erase v)).Perm ((k2SumBot2Table b).map (·.erase v))) ↔
        (cycleGraph 4).Adj a b := by decide
  classical
  let f : Fin 4 → StablePartition k2SumBot2 2 := fun a ↦
    ofFinsetList (k2SumBot2Table a) (k2SumBot2Table_len a) (k2SumBot2Table_disj a)
      (k2SumBot2Table_cov a) (k2SumBot2Table_indep a)
  have hinj : Function.Injective f := fun a b h ↦ hinj_perm a b (ofFinsetList_eq_iff.mp h)
  have hsurj : Function.Surjective f := fun P ↦ by
    obtain ⟨a, rfl⟩ := stablePartition_k2SumBot2_cases P; exact ⟨a, rfl⟩
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine { toEquiv := e.symm, map_rel_iff' := fun {P Q} ↦ ?_ }
  obtain ⟨a, rfl⟩ := e.surjective P
  obtain ⟨b, rfl⟩ := e.surjective Q
  change (cycleGraph 4).Adj (e.symm (e a)) (e.symm (e b)) ↔ (bellGraph k2SumBot2 2).Adj (f a) (f b)
  rw [e.symm_apply_apply, e.symm_apply_apply, ← hadj a b]
  simp only [bellGraph_adj, adjAt_iff, f, ne_eq, ofFinsetList_eq_iff,
    eraseVertex_ofFinsetList_eq_iff]

/-- The `4`-cycle `cycleGraph 4` is realizable as a finite-base Bell coloring graph. -/
theorem isBellRealizable_cycleGraph_four : IsBellRealizableFinite (cycleGraph 4) := by
  rw [isBellRealizableFinite_iff]
  exact ⟨4, k2SumBot2, 2, ⟨bellGraphK2SumBot2TwoIsoCycleFour⟩⟩

/-! ### Ear Graphs `G_{2k}` (`def:ear-graph`) -/

/-- Definition `def:ear-graph`: the ear graph `G_{2k}` on `2 * k + 1` vertices
`Fin 2 ⊕ Fin (2 * k - 1)`, where `.inl 0 = u`, `.inl 1 = w`, and `.inr i = v_{i + 1}`. -/
def earGraph (k : ℕ) : SimpleGraph (Fin 2 ⊕ Fin (2 * k - 1)) where
  Adj
    | .inl _, .inr i => i.1 = 0 ∨ i.1 = 2 * k - 2
    | .inr i, .inl _ => i.1 = 0 ∨ i.1 = 2 * k - 2
    | .inr i, .inr j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    | .inl _, .inl _ => False
  symm := ⟨fun x y h ↦ match x, y with
    | .inl _, .inr _ => h
    | .inr _, .inl _ => h
    | .inr _, .inr _ => h.symm
    | .inl _, .inl _ => h⟩
  loopless := ⟨fun x h ↦ match x with
    | .inl _ => h
    | .inr i => by dsimp only at h; omega⟩

/-- Unfolded definition of `earGraph`. -/
theorem earGraph_def (k : ℕ) :
    earGraph k =
      { Adj := fun x y ↦ match x, y with
          | .inl _, .inr i => i.1 = 0 ∨ i.1 = 2 * k - 2
          | .inr i, .inl _ => i.1 = 0 ∨ i.1 = 2 * k - 2
          | .inr i, .inr j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
          | .inl _, .inl _ => False
        symm := ⟨fun x y h ↦ match x, y with
          | .inl _, .inr _ => h
          | .inr _, .inl _ => h
          | .inr _, .inr _ => h.symm
          | .inl _, .inl _ => h⟩
        loopless := ⟨fun x h ↦ match x with
          | .inl _ => h
          | .inr i => by dsimp only at h; omega⟩ } := by rfl

/-- No edges exist between the ear vertices `.inl a` and `.inl b` in `earGraph k`. -/
@[simp]
theorem not_earGraph_adj_inl_inl (k : ℕ) (a b : Fin 2) :
    ¬ (earGraph k).Adj (.inl a) (.inl b) := fun h ↦ h

/-- Adjacency between `.inl a` and `.inr i` in `earGraph k`. -/
@[simp]
theorem earGraph_adj_inl_inr (k : ℕ) (a : Fin 2) (i : Fin (2 * k - 1)) :
    (earGraph k).Adj (.inl a) (.inr i) ↔ i.1 = 0 ∨ i.1 = 2 * k - 2 := Iff.rfl

/-- Adjacency between `.inr i` and `.inl a` in `earGraph k`. -/
@[simp]
theorem earGraph_adj_inr_inl (k : ℕ) (i : Fin (2 * k - 1)) (a : Fin 2) :
    (earGraph k).Adj (.inr i) (.inl a) ↔ i.1 = 0 ∨ i.1 = 2 * k - 2 := Iff.rfl

/-- Adjacency between `.inr i` and `.inr j` in `earGraph k`. -/
@[simp]
theorem earGraph_adj_inr_inr (k : ℕ) (i j : Fin (2 * k - 1)) :
    (earGraph k).Adj (.inr i) (.inr j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := Iff.rfl

private theorem earGraph_card {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Fin 2 ⊕ Fin (2 * k - 1)) = 2 * k + 1 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega

/-- For `1 ≤ k`, `earGraph k` is `2`-colorable and hence triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_earGraph_three {k : ℕ} (hk : 1 ≤ k) : (earGraph k).CliqueFree 3 := by
  let colFn : Fin 2 ⊕ Fin (2 * k - 1) → Fin 2
    | .inl _ => 0
    | .inr i => ⟨(i.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩
  have hcol : ∀ {x y}, (earGraph k).Adj x y → colFn x ≠ colFn y := by
    intro x y hadj
    match x, y with
    | .inl _, .inl _ => exact False.elim hadj
    | .inl _, .inr i =>
      rw [earGraph_adj_inl_inr] at hadj
      intro heq
      have hv := congr_arg Fin.val heq
      dsimp only [colFn, Fin.val_zero] at hv
      rcases hadj with h0 | hmax <;> omega
    | .inr i, .inl _ =>
      rw [earGraph_adj_inr_inl] at hadj
      intro heq
      have hv := congr_arg Fin.val heq
      dsimp only [colFn, Fin.val_zero] at hv
      rcases hadj with h0 | hmax <;> omega
    | .inr i, .inr j =>
      rw [earGraph_adj_inr_inr] at hadj
      intro heq
      have hv := congr_arg Fin.val heq
      dsimp only [colFn] at hv
      rcases hadj with hij | hji <;> omega
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht.2
  have cxy : colFn x ≠ colFn y := hcol (ht.1 (by simp) (by simp) hxy)
  have cxz : colFn x ≠ colFn z := hcol (ht.1 (by simp) (by simp) hxz)
  have cyz : colFn y ≠ colFn z := hcol (ht.1 (by simp) (by simp) hyz)
  omega

/-! ### Near-Perfect Matchings of `earGraph k` (`lem:even-cycles`) -/

private def earSwapFun (k : ℕ) : Fin 2 ⊕ Fin (2 * k - 1) → Fin 2 ⊕ Fin (2 * k - 1)
  | .inl a => .inl (a + 1)
  | .inr i => .inr i

private theorem earSwapFun_invol (k : ℕ) (x : Fin 2 ⊕ Fin (2 * k - 1)) :
    earSwapFun k (earSwapFun k x) = x := by
  cases x with
  | inl a => fin_cases a <;> rfl
  | inr i => rfl

private def earSwap (k : ℕ) : earGraph k ≃g earGraph k where
  toFun := earSwapFun k
  invFun := earSwapFun k
  left_inv := earSwapFun_invol k
  right_inv := earSwapFun_invol k
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp [earSwapFun]

private def earC1 (k : ℕ) (hk : 2 ≤ k) (r : Fin k) : Fin 2 ⊕ Fin (2 * k - 1) :=
  .inr ⟨2 * r.1, by have := r.isLt; omega⟩

private def earC0 (k : ℕ) (hk : 2 ≤ k) (q : Fin (k + 1)) : Fin 2 ⊕ Fin (2 * k - 1) :=
  if h0 : q.1 = 0 then .inl 0
  else if hk_eq : q.1 = k then .inl 1
  else .inr ⟨2 * q.1 - 1, by have := q.isLt; omega⟩

private theorem earSwapFun_earC1 (k : ℕ) (hk : 2 ≤ k) (r : Fin k) :
    earSwapFun k (earC1 k hk r) = earC1 k hk r := rfl

private theorem earC1_inj {k : ℕ} (hk : 2 ≤ k) : Function.Injective (earC1 k hk) := by
  intro r₁ r₂ h
  have hv := congr_arg Fin.val (Sum.inr.inj h)
  dsimp only at hv
  exact Fin.ext (by omega)

private theorem earC0_eq_inl_zero_iff {k : ℕ} (hk : 2 ≤ k) {q : Fin (k + 1)} :
    earC0 k hk q = .inl 0 ↔ q.1 = 0 := by
  dsimp only [earC0]
  split_ifs with h0 hk_eq
  · simp [h0]
  · simp [hk_eq, show k ≠ 0 by omega]
  · simp [h0]

private theorem earC0_eq_inl_one_iff {k : ℕ} (hk : 2 ≤ k) {q : Fin (k + 1)} :
    earC0 k hk q = .inl 1 ↔ q.1 = k := by
  dsimp only [earC0]
  split_ifs with h0 hk_eq
  · simp only [Sum.inl.injEq, zero_ne_one, false_iff]; omega
  · simp [hk_eq]
  · simp [hk_eq]

private theorem earC0_of_pos_of_lt {k : ℕ} (hk : 2 ≤ k) {q : Fin (k + 1)}
    (h0 : 0 < q.1) (hk_lt : q.1 < k) :
    earC0 k hk q = .inr ⟨2 * q.1 - 1, by omega⟩ := by
  dsimp only [earC0]
  rw [dite_eq_right (fun h ↦ by omega), dite_eq_right (fun h ↦ by omega)]

private theorem earC0_inj {k : ℕ} (hk : 2 ≤ k) : Function.Injective (earC0 k hk) := by
  intro q₁ q₂ h
  rcases eq_or_lt_of_le (Nat.zero_le q₁.1) with h10 | h1pos
  · have hq1 : earC0 k hk q₁ = .inl 0 := (earC0_eq_inl_zero_iff hk).mpr h10.symm
    have hq2 := (earC0_eq_inl_zero_iff hk).mp (h.symm.trans hq1)
    exact Fin.ext (h10.symm.trans hq2.symm)
  · rcases eq_or_lt_of_le (show q₁.1 ≤ k by have := q₁.isLt; omega) with h1k | h1lt
    · have hq1 : earC0 k hk q₁ = .inl 1 := (earC0_eq_inl_one_iff hk).mpr h1k
      have hq2 := (earC0_eq_inl_one_iff hk).mp (h.symm.trans hq1)
      exact Fin.ext (h1k.trans hq2.symm)
    · have hq1 : earC0 k hk q₁ = .inr ⟨2 * q₁.1 - 1, by omega⟩ :=
        earC0_of_pos_of_lt hk h1pos h1lt
      have h20 : q₂.1 ≠ 0 := fun h0 ↦ by
        have hz : earC0 k hk q₂ = .inl 0 := (earC0_eq_inl_zero_iff hk).mpr h0
        rw [hq1, hz] at h; cases h
      have h2k : q₂.1 ≠ k := fun hk_eq ↦ by
        have ho : earC0 k hk q₂ = .inl 1 := (earC0_eq_inl_one_iff hk).mpr hk_eq
        rw [hq1, ho] at h; cases h
      have hq2 : earC0 k hk q₂ = .inr ⟨2 * q₂.1 - 1, by have := q₂.isLt; omega⟩ :=
        earC0_of_pos_of_lt hk (by omega) (by have := q₂.isLt; omega)
      rw [hq1, hq2] at h
      have hv := congr_arg Fin.val (Sum.inr.inj h)
      dsimp only at hv
      exact Fin.ext (by omega)

private theorem earC1_ne_earC0 {k : ℕ} (hk : 2 ≤ k) (r : Fin k) (q : Fin (k + 1)) :
    earC1 k hk r ≠ earC0 k hk q := by
  dsimp only [earC1, earC0]
  split_ifs with h0 hk_eq
  · simp
  · simp
  · intro h
    have hv := congr_arg Fin.val (Sum.inr.inj h)
    dsimp only at hv
    omega

private theorem earC1_ne_earSwap_earC0 {k : ℕ} (hk : 2 ≤ k) (r : Fin k) (q : Fin (k + 1)) :
    earC1 k hk r ≠ earSwapFun k (earC0 k hk q) := by
  intro h
  have h' := congr_arg (earSwapFun k) h
  rw [earSwapFun_earC1, earSwapFun_invol] at h'
  exact earC1_ne_earC0 hk r q h'

private theorem earC0_zero {k : ℕ} (hk : 2 ≤ k) : earC0 k hk 0 = .inl 0 := by
  simp [earC0]

private theorem earC0_last {k : ℕ} (hk : 2 ≤ k) : earC0 k hk ⟨k, by omega⟩ = .inl 1 := by
  simp [earC0, show k ≠ 0 by omega]

private theorem earGraph_adj_earC1_castSucc {k : ℕ} (hk : 2 ≤ k) (r : Fin k) :
    (earGraph k).Adj (earC1 k hk r) (earC0 k hk r.castSucc) := by
  dsimp only [earC1, earC0]
  have hr := r.isLt
  have hcs : r.castSucc.1 = r.1 := Fin.val_castSucc r
  split_ifs with h0 hk_eq
  · rw [earGraph_adj_inr_inl]; left; dsimp only; omega
  · omega
  · rw [earGraph_adj_inr_inr]; dsimp only; right; omega

private theorem earGraph_adj_earC1_succ {k : ℕ} (hk : 2 ≤ k) (r : Fin k) :
    (earGraph k).Adj (earC1 k hk r) (earC0 k hk r.succ) := by
  dsimp only [earC1, earC0]
  have hr := r.isLt
  have hs : r.succ.1 = r.1 + 1 := Fin.val_succ r
  split_ifs with h0 hk_eq
  · omega
  · rw [earGraph_adj_inr_inl]; right; dsimp only; omega
  · rw [earGraph_adj_inr_inr]; dsimp only; left; omega

private def earPartner0 (k : ℕ) (hk : 2 ≤ k) (s : Fin (k + 1)) (r : Fin k) :
    Fin 2 ⊕ Fin (2 * k - 1) :=
  if r.1 < s.1 then earC0 k hk r.castSucc else earC0 k hk r.succ

private theorem earPartner0_adj {k : ℕ} (hk : 2 ≤ k) (s : Fin (k + 1)) (r : Fin k) :
    (earGraph k).Adj (earC1 k hk r) (earPartner0 k hk s r) := by
  dsimp only [earPartner0]
  split_ifs
  · exact earGraph_adj_earC1_castSucc hk r
  · exact earGraph_adj_earC1_succ hk r

private theorem earPartner0_inj {k : ℕ} (hk : 2 ≤ k) (s : Fin (k + 1)) :
    Function.Injective (earPartner0 k hk s) := by
  intro r₁ r₂ h
  dsimp only [earPartner0] at h
  split_ifs at h with h1 h2 h2'
  · have he := congr_arg Fin.val (earC0_inj hk h)
    simp only [Fin.val_castSucc] at he; exact Fin.ext he
  · have he := congr_arg Fin.val (earC0_inj hk h)
    simp only [Fin.val_castSucc, Fin.val_succ] at he; omega
  · have he := congr_arg Fin.val (earC0_inj hk h)
    simp only [Fin.val_castSucc, Fin.val_succ] at he; omega
  · have he := congr_arg Fin.val (earC0_inj hk h)
    simp only [Fin.val_succ] at he; exact Fin.ext (by omega)

private theorem earPartner0_ne_earC0_self {k : ℕ} (hk : 2 ≤ k) (s : Fin (k + 1)) (r : Fin k) :
    earPartner0 k hk s r ≠ earC0 k hk s := by
  dsimp only [earPartner0]
  split_ifs with hlt <;> intro h <;> have hv := congr_arg Fin.val (earC0_inj hk h)
  · simp only [Fin.val_castSucc] at hv; omega
  · simp only [Fin.val_succ] at hv; omega

private theorem earC1_ne_earPartner0 {k : ℕ} (hk : 2 ≤ k) (r₁ r₂ : Fin k) (s : Fin (k + 1)) :
    earC1 k hk r₁ ≠ earPartner0 k hk s r₂ := by
  dsimp only [earPartner0]; split_ifs <;> exact earC1_ne_earC0 hk _ _

private def earBaseMatch (k : ℕ) (hk : 2 ≤ k) (s : Fin (k + 1)) : Matching (earGraph k) k :=
  Matching.ofEdgeFinset
    (Finset.univ.image fun r : Fin k ↦ s(earC1 k hk r, earPartner0 k hk s r))
    (fun _ he ↦ by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he
      exact earPartner0_adj hk s r)
    (fun v e₁ e₂ he₁ hv₁ he₂ hv₂ ↦ by
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp he₂
      rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hv₂ with h2 | h2
      · rw [earC1_inj hk h2]
      · exact False.elim (earC1_ne_earPartner0 hk r₁ r₂ s h2)
      · exact False.elim (earC1_ne_earPartner0 hk r₂ r₁ s h2.symm)
      · rw [earPartner0_inj hk s h2])
    (by
      rw [Finset.card_image_of_injective _ fun r₁ r₂ h ↦ by
        have hm : earC1 k hk r₁ ∈ s(earC1 k hk r₂, earPartner0 k hk s r₂) := by
          rw [← h]; exact Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hm with h1 | h2
        · exact earC1_inj hk h1
        · exact False.elim (earC1_ne_earPartner0 hk r₁ r₂ s h2),
        Finset.card_univ, Fintype.card_fin])

private theorem mem_edgeSet_earBaseMatch_iff {k : ℕ} (hk : 2 ≤ k) (s : Fin (k + 1))
    (e : Sym2 (Fin 2 ⊕ Fin (2 * k - 1))) :
    e ∈ (earBaseMatch k hk s).1.edgeSet ↔
      ∃ r : Fin k, s(earC1 k hk r, earPartner0 k hk s r) = e := by
  rw [earBaseMatch, Matching.edgeSet_ofEdgeFinset, Finset.mem_coe, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]

private theorem notMem_verts_earBaseMatch {k : ℕ} (hk : 2 ≤ k) (s : Fin (k + 1)) :
    earC0 k hk s ∉ (earBaseMatch k hk s).1.verts := by
  intro hv
  obtain ⟨e, he, hve⟩ := Set.mem_iUnion₂.mp
    ((earBaseMatch k hk s).2.1.verts_eq_biUnion_edgeSet ▸ hv)
  obtain ⟨r, rfl⟩ := (mem_edgeSet_earBaseMatch_iff hk s e).mp he
  rcases Sym2.mem_iff.mp hve with h1 | h2
  · exact earC1_ne_earC0 hk r s h1.symm
  · exact earPartner0_ne_earC0_self hk s r h2.symm

private def earCyclePartner (k : ℕ) (hk : 2 ≤ k) (i : Fin (2 * k + 2)) (r : Fin k) :
    Fin 2 ⊕ Fin (2 * k - 1) :=
  if h : i.1 ≤ k then earPartner0 k hk ⟨i.1, by omega⟩ r
  else earSwapFun k (earPartner0 k hk ⟨2 * k + 1 - i.1, by omega⟩ r)

private def earCycleUnmatched (k : ℕ) (hk : 2 ≤ k) (i : Fin (2 * k + 2)) :
    Fin 2 ⊕ Fin (2 * k - 1) :=
  if h : i.1 ≤ k then earC0 k hk ⟨i.1, by omega⟩
  else earSwapFun k (earC0 k hk ⟨2 * k + 1 - i.1, by omega⟩)

private def earCycleMatch (k : ℕ) (hk : 2 ≤ k) (i : Fin (2 * k + 2)) :
    Matching (earGraph k) k :=
  if h : i.1 ≤ k then earBaseMatch k hk ⟨i.1, by omega⟩
  else Matching.congr (earSwap k) k (earBaseMatch k hk ⟨2 * k + 1 - i.1, by omega⟩)

private theorem mem_edgeSet_earCycleMatch_iff {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k + 2))
    (e : Sym2 (Fin 2 ⊕ Fin (2 * k - 1))) :
    e ∈ (earCycleMatch k hk i).1.edgeSet ↔
      ∃ r : Fin k, s(earC1 k hk r, earCyclePartner k hk i r) = e := by
  dsimp only [earCycleMatch, earCyclePartner]
  split_ifs with h
  · exact mem_edgeSet_earBaseMatch_iff hk ⟨i.1, by omega⟩ e
  · rw [Matching.edgeSet_congr]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      obtain ⟨r, rfl⟩ := (mem_edgeSet_earBaseMatch_iff hk ⟨2 * k + 1 - i.1, by omega⟩ e₀).mp he₀
      refine ⟨r, ?_⟩
      have hsw : (earSwap k : _ → _) = earSwapFun k := rfl
      rw [hsw, Sym2.map_mk, earSwapFun_earC1]
    · rintro ⟨r, rfl⟩
      refine ⟨s(earC1 k hk r, earPartner0 k hk ⟨2 * k + 1 - i.1, by omega⟩ r),
        (mem_edgeSet_earBaseMatch_iff hk _ _).mpr ⟨r, rfl⟩, ?_⟩
      have hsw : (earSwap k : _ → _) = earSwapFun k := rfl
      rw [hsw, Sym2.map_mk, earSwapFun_earC1]

private theorem notMem_verts_earCycleMatch {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k + 2)) :
    earCycleUnmatched k hk i ∉ (earCycleMatch k hk i).1.verts := by
  dsimp only [earCycleUnmatched, earCycleMatch]
  split_ifs with h
  · exact notMem_verts_earBaseMatch hk ⟨i.1, by omega⟩
  · intro hv
    obtain ⟨e, he, hve⟩ := Set.mem_iUnion₂.mp
      ((Matching.congr (earSwap k) k _).2.1.verts_eq_biUnion_edgeSet ▸ hv)
    rw [Matching.edgeSet_congr] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    have hve₀ : earC0 k hk ⟨2 * k + 1 - i.1, by omega⟩ ∈ e₀ := by
      have hm : (earSwap k) (earC0 k hk ⟨2 * k + 1 - i.1, by omega⟩) ∈
          e₀.map (earSwap k) := hve
      induction e₀ using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.mem_iff] at hm
        rcases hm with ha | hb
        · rw [(earSwap k).injective ha]; exact Sym2.mem_mk_left _ _
        · rw [(earSwap k).injective hb]; exact Sym2.mem_mk_right _ _
    exact notMem_verts_earBaseMatch hk ⟨2 * k + 1 - i.1, by omega⟩
      ((earBaseMatch k hk _).1.mem_verts_of_mem_edge he₀ hve₀)

private theorem earC1_mem_edgeSet_of_adj {k : ℕ} (hk : 2 ≤ k)
    {x y : Fin 2 ⊕ Fin (2 * k - 1)} (hadj : (earGraph k).Adj x y) :
    ∃ r : Fin k, earC1 k hk r = x ∨ earC1 k hk r = y := by
  match x, y with
  | .inl _, .inl _ => exact False.elim hadj
  | .inl _, .inr i =>
    rw [earGraph_adj_inl_inr] at hadj
    have hi := i.isLt
    rcases hadj with h0 | hmax
    · refine ⟨⟨0, by omega⟩, Or.inr ?_⟩
      simp only [earC1]; congr 1; apply Fin.ext; dsimp only; omega
    · refine ⟨⟨k - 1, by omega⟩, Or.inr ?_⟩
      simp only [earC1]; congr 1; apply Fin.ext; dsimp only; omega
  | .inr i, .inl _ =>
    rw [earGraph_adj_inr_inl] at hadj
    have hi := i.isLt
    rcases hadj with h0 | hmax
    · refine ⟨⟨0, by omega⟩, Or.inl ?_⟩
      simp only [earC1]; congr 1; apply Fin.ext; dsimp only; omega
    · refine ⟨⟨k - 1, by omega⟩, Or.inl ?_⟩
      simp only [earC1]; congr 1; apply Fin.ext; dsimp only; omega
  | .inr i, .inr j =>
    rw [earGraph_adj_inr_inr] at hadj
    have hi := i.isLt; have hj := j.isLt
    rcases eq_or_ne (i.1 % 2) 0 with hev | hodd
    · refine ⟨⟨i.1 / 2, by omega⟩, Or.inl ?_⟩
      simp only [earC1]; congr 1; apply Fin.ext; dsimp only; omega
    · refine ⟨⟨j.1 / 2, by omega⟩, Or.inr ?_⟩
      simp only [earC1]; congr 1; apply Fin.ext; dsimp only; omega

private theorem earC1_mem_verts_of_matching {k : ℕ} (hk : 2 ≤ k)
    (M : Matching (earGraph k) k) (r : Fin k) : earC1 k hk r ∈ M.1.verts := by
  classical
  let Efin := (Set.toFinite M.1.edgeSet).toFinset
  have hEcard : Efin.card = k := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact nearPerfectMatching_ncard_edgeSet (earGraph_card (by omega)) M
  have hex : ∀ e : Efin, ∃ s : Fin k, earC1 k hk s ∈ e.1 := fun e ↦ by
    have heM : e.1 ∈ M.1.edgeSet := (Set.toFinite M.1.edgeSet).mem_toFinset.mp e.2
    induction heq : e.1 using Sym2.ind with
    | _ x y =>
      have hadj : (earGraph k).Adj x y := M.1.adj_sub (Subgraph.mem_edgeSet.mp (heq ▸ heM))
      obtain ⟨s, hs | hs⟩ := earC1_mem_edgeSet_of_adj hk hadj
      · exact ⟨s, by rw [hs]; exact Sym2.mem_mk_left _ _⟩
      · exact ⟨s, by rw [hs]; exact Sym2.mem_mk_right _ _⟩
  let g : Efin → Fin k := fun e ↦ (hex e).choose
  have hginj : Function.Injective g := fun e₁ e₂ heq ↦ by
    have hs₁ : earC1 k hk (g e₁) ∈ e₁.1 := (hex e₁).choose_spec
    have hs₂ : earC1 k hk (g e₁) ∈ e₂.1 := heq ▸ (hex e₂).choose_spec
    have hm₁ : e₁.1 ∈ M.1.edgeSet := (Set.toFinite M.1.edgeSet).mem_toFinset.mp e₁.2
    have hm₂ : e₂.1 ∈ M.1.edgeSet := (Set.toFinite M.1.edgeSet).mem_toFinset.mp e₂.2
    induction he₁ : e₁.1 using Sym2.ind with
    | _ x₁ y₁ =>
      induction he₂ : e₂.1 using Sym2.ind with
      | _ x₂ y₂ =>
        rw [he₁] at hs₁ hm₁; rw [he₂] at hs₂ hm₂
        apply Subtype.ext; rw [he₁, he₂]
        rcases Sym2.mem_iff.mp hs₁ with h1 | h1 <;>
          rcases Sym2.mem_iff.mp hs₂ with h2 | h2
        · have hadj₁ : M.1.Adj (earC1 k hk (g e₁)) y₁ := h1 ▸ hm₁
          have hadj₂ : M.1.Adj (earC1 k hk (g e₁)) y₂ := h2 ▸ hm₂
          rw [← h1, ← h2, M.2.1.eq_of_adj_left hadj₁ hadj₂]
        · have hadj₁ : M.1.Adj (earC1 k hk (g e₁)) y₁ := h1 ▸ hm₁
          have hadj₂ : M.1.Adj (earC1 k hk (g e₁)) x₂ := (h2 ▸ hm₂).symm
          rw [← h1, ← h2, Sym2.eq_swap, M.2.1.eq_of_adj_left hadj₁ hadj₂]
        · have hadj₁ : M.1.Adj (earC1 k hk (g e₁)) x₁ := (h1 ▸ hm₁).symm
          have hadj₂ : M.1.Adj (earC1 k hk (g e₁)) y₂ := h2 ▸ hm₂
          rw [← h1, ← h2, Sym2.eq_swap, M.2.1.eq_of_adj_left hadj₁ hadj₂]
        · have hadj₁ : M.1.Adj x₁ (earC1 k hk (g e₁)) := h1 ▸ hm₁
          have hadj₂ : M.1.Adj x₂ (earC1 k hk (g e₁)) := h2 ▸ hm₂
          rw [← h1, ← h2, M.2.1.eq_of_adj_right hadj₁ hadj₂]
  have hgsurj : Function.Surjective g :=
    ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hginj, by rw [Fintype.card_coe, hEcard, Fintype.card_fin]⟩).surjective
  obtain ⟨e, he⟩ := hgsurj r
  have hm : e.1 ∈ M.1.edgeSet := (Set.toFinite M.1.edgeSet).mem_toFinset.mp e.2
  exact M.1.mem_verts_of_mem_edge hm (he ▸ (hex e).choose_spec)

private theorem earGraph_adj_earC1_cases {k : ℕ} (hk : 2 ≤ k) {r : Fin k}
    {y : Fin 2 ⊕ Fin (2 * k - 1)} (hadj : (earGraph k).Adj (earC1 k hk r) y) :
    (r.1 = 0 ∧ (y = .inl 0 ∨ y = .inl 1 ∨ y = earC0 k hk ⟨1, by omega⟩)) ∨
    (0 < r.1 ∧ r.1 < k - 1 ∧
      (y = earC0 k hk r.castSucc ∨ y = earC0 k hk r.succ)) ∨
    (r.1 = k - 1 ∧
      (y = earC0 k hk r.castSucc ∨ y = .inl 0 ∨ y = .inl 1)) := by
  have hr := r.isLt
  match y with
  | .inl a =>
    rw [earC1, earGraph_adj_inr_inl] at hadj
    dsimp only at hadj
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    rcases hadj with h0 | hmax
    · left; refine ⟨by omega, ?_⟩
      rcases ha with rfl | rfl <;> simp
    · right; right; refine ⟨by omega, ?_⟩
      rcases ha with rfl | rfl <;> simp
  | .inr j =>
    rw [earC1, earGraph_adj_inr_inr] at hadj
    dsimp only at hadj
    have hj := j.isLt
    rcases eq_or_lt_of_le (Nat.zero_le r.1) with hr0 | hrpos
    · left; refine ⟨hr0.symm, Or.inr (Or.inr ?_)⟩
      have hj1 : j.1 = 1 := by omega
      rw [earC0_of_pos_of_lt hk (by simp) (by dsimp only; omega)]
      congr 1; apply Fin.ext; dsimp only; omega
    · rcases eq_or_lt_of_le (show r.1 ≤ k - 1 by omega) with hrmax | hrlt
      · right; right; refine ⟨hrmax, Or.inl ?_⟩
        have hjval : j.1 = 2 * r.1 - 1 := by omega
        rw [earC0_of_pos_of_lt hk (by rw [Fin.val_castSucc]; omega)
          (by rw [Fin.val_castSucc]; omega)]
        congr 1; apply Fin.ext; simp only [Fin.val_castSucc]; omega
      · right; left; refine ⟨hrpos, hrlt, ?_⟩
        rcases hadj with hplus | hminus
        · right
          rw [earC0_of_pos_of_lt hk (by rw [Fin.val_succ]; omega)
            (by rw [Fin.val_succ]; omega)]
          congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
        · left
          rw [earC0_of_pos_of_lt hk (by rw [Fin.val_castSucc]; omega)
            (by rw [Fin.val_castSucc]; omega)]
          congr 1; apply Fin.ext; simp only [Fin.val_castSucc]; omega

private theorem partner_classification {k : ℕ} (hk : 2 ≤ k)
    (q : Fin k → Fin 2 ⊕ Fin (2 * k - 1)) (hqinj : Function.Injective q)
    (hqadj : ∀ r : Fin k, (earGraph k).Adj (earC1 k hk r) (q r))
    (hq0 : q ⟨0, by omega⟩ ≠ .inl 1) :
    (∃ s : Fin (k + 1), q = earPartner0 k hk s) ∨
      (q ⟨0, by omega⟩ = earC0 k hk ⟨1, by omega⟩ ∧
        q = fun r ↦ earSwapFun k (earPartner0 k hk 0 r)) := by
  classical
  have h0_cases : q ⟨0, by omega⟩ = .inl 0 ∨
      q ⟨0, by omega⟩ = earC0 k hk ⟨1, by omega⟩ := by
    rcases earGraph_adj_earC1_cases hk (hqadj ⟨0, by omega⟩) with
      ⟨_, h⟩ | ⟨hpos, _, _⟩ | ⟨hmax, _⟩
    · rcases h with h0 | h1 | h2
      · exact Or.inl h0
      · exact False.elim (hq0 h1)
      · exact Or.inr h2
    · dsimp only at hpos; omega
    · dsimp only at hmax; omega
  rcases h0_cases with hq_inl0 | hq_c01
  · left
    by_cases hall : ∀ r : Fin k, q r = earC0 k hk r.castSucc
    · refine ⟨⟨k, by omega⟩, funext fun r ↦ ?_⟩
      dsimp only [earPartner0]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by simp [r.isLt])))]
      exact hall r
    · have hex : ∃ m : ℕ, ∃ hm : m < k, q ⟨m, hm⟩ ≠ earC0 k hk ⟨m, by omega⟩ := by
        by_contra hnone
        apply hall; intro r
        by_contra hne
        exact hnone ⟨r.1, r.isLt, hne⟩
      let s₀ := Nat.find hex
      have hs₀_spec : ∃ hm : s₀ < k, q ⟨s₀, hm⟩ ≠ earC0 k hk ⟨s₀, by omega⟩ :=
        Nat.find_spec hex
      have hs₀_lt : s₀ < k := hs₀_spec.1
      have hs₀_ne : q ⟨s₀, hs₀_lt⟩ ≠ earC0 k hk ⟨s₀, by omega⟩ := hs₀_spec.2
      have hs₀_min : ∀ m < s₀, ∀ hm : m < k, q ⟨m, hm⟩ = earC0 k hk ⟨m, by omega⟩ := by
        intro m hm hmk
        by_contra hne
        exact Nat.find_min hex hm ⟨hmk, hne⟩
      have hs₀_pos : 0 < s₀ := by
        by_contra h0
        have hs0 : s₀ = 0 := by omega
        apply hs₀_ne
        have heq0 : (⟨s₀, hs₀_lt⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext hs0
        have heq0' : (⟨s₀, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext hs0
        rw [heq0, heq0', earC0_zero hk]; exact hq_inl0
      have hlast_ne : q ⟨k - 1, by omega⟩ ≠ .inl 0 := fun heq ↦ by
        have hfin : (⟨k - 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ :=
          hqinj (heq.trans hq_inl0.symm)
        have hv := congr_arg Fin.val hfin
        dsimp only at hv; omega
      have hge : ∀ m, s₀ ≤ m → ∀ hm : m < k, q ⟨m, hm⟩ = earC0 k hk ⟨m + 1, by omega⟩ := by
        intro m hle
        induction m, hle using Nat.le_induction with
        | base =>
          intro hm
          rcases earGraph_adj_earC1_cases hk (hqadj ⟨s₀, hm⟩) with
            ⟨h0, _⟩ | ⟨_, _, h2 | h2⟩ | ⟨hmax, h2 | h2 | h2⟩
          · dsimp only at h0; omega
          · exact False.elim (hs₀_ne (h2.trans (by congr 1)))
          · exact h2.trans (by congr 1)
          · exact False.elim (hs₀_ne (h2.trans (by congr 1)))
          · dsimp only at hmax
            have heq' : (⟨s₀, hm⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext hmax
            exact False.elim (hlast_ne (heq' ▸ h2))
          · dsimp only at hmax
            rw [h2, ← earC0_last hk]
            congr 1; apply Fin.ext; dsimp only; omega
        | succ m hle ih =>
          intro hm
          have hprev := ih (by omega)
          have hne_prev : q ⟨m + 1, hm⟩ ≠ earC0 k hk ⟨m + 1, by omega⟩ := fun heq ↦ by
            have hfin : (⟨m + 1, hm⟩ : Fin k) = ⟨m, by omega⟩ := hqinj (heq.trans hprev.symm)
            have hv := congr_arg Fin.val hfin
            dsimp only at hv; omega
          rcases earGraph_adj_earC1_cases hk (hqadj ⟨m + 1, hm⟩) with
            ⟨h0, _⟩ | ⟨_, _, h2 | h2⟩ | ⟨hmax, h2 | h2 | h2⟩
          · dsimp only at h0; omega
          · exact False.elim (hne_prev (h2.trans (by congr 1)))
          · exact h2.trans (by congr 1)
          · exact False.elim (hne_prev (h2.trans (by congr 1)))
          · dsimp only at hmax
            have heq' : (⟨m + 1, hm⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext hmax
            exact False.elim (hlast_ne (heq' ▸ h2))
          · dsimp only at hmax
            rw [h2, ← earC0_last hk]
            congr 1; apply Fin.ext; dsimp only; omega
      refine ⟨⟨s₀, by omega⟩, funext fun r ↦ ?_⟩
      dsimp only [earPartner0]
      split_ifs with hlt
      · exact (hs₀_min r.1 hlt r.isLt).trans (by congr 1)
      · exact (hge r.1 (by omega) r.isLt).trans (by congr 1)
  · have hlt_last : ∀ m (hm : m < k - 1), q ⟨m, by omega⟩ = earC0 k hk ⟨m + 1, by omega⟩ := by
      intro m hm
      induction m with
      | zero => exact hq_c01
      | succ m ih =>
        have hprev := ih (by omega)
        have hne_prev : q ⟨m + 1, by omega⟩ ≠ earC0 k hk ⟨m + 1, by omega⟩ := fun heq ↦ by
          have hfin : (⟨m + 1, by omega⟩ : Fin k) = ⟨m, by omega⟩ :=
            hqinj (heq.trans hprev.symm)
          have hv := congr_arg Fin.val hfin
          dsimp only at hv; omega
        rcases earGraph_adj_earC1_cases hk (hqadj ⟨m + 1, by omega⟩) with
          ⟨h0, _⟩ | ⟨_, _, h2 | h2⟩ | ⟨hmax, _⟩
        · dsimp only at h0; omega
        · exact False.elim (hne_prev (h2.trans (by congr 1)))
        · exact h2.trans (by congr 1)
        · dsimp only at hmax; omega
    have hprev := hlt_last (k - 2) (by omega)
    have hne_prev : q ⟨k - 1, by omega⟩ ≠ earC0 k hk ⟨k - 1, by omega⟩ := fun heq ↦ by
      have hfin : (⟨k - 1, by omega⟩ : Fin k) = ⟨k - 2, by omega⟩ := by
        apply hqinj; rw [heq, hprev]; congr 1; apply Fin.ext; dsimp only; omega
      have hv := congr_arg Fin.val hfin
      dsimp only at hv; omega
    rcases earGraph_adj_earC1_cases hk (hqadj ⟨k - 1, by omega⟩) with
      ⟨h0, _⟩ | ⟨_, hlt, _⟩ | ⟨_, h2 | h2 | h2⟩
    · dsimp only at h0; omega
    · dsimp only at hlt; omega
    · exact False.elim (hne_prev (h2.trans (by congr 1)))
    · right
      refine ⟨hq_c01, funext fun r ↦ ?_⟩
      rcases lt_or_eq_of_le (show r.1 ≤ k - 1 by have := r.isLt; omega) with hlt | heq
      · have hr := hlt_last r.1 hlt
        dsimp only [earPartner0]
        simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]
        have hs : r.succ.1 = r.1 + 1 := Fin.val_succ r
        rw [earC0_of_pos_of_lt hk (by omega) (by omega)]
        rw [earC0_of_pos_of_lt hk (by dsimp only; omega) (by dsimp only; omega)] at hr
        exact hr
      · have hr : r = ⟨k - 1, by omega⟩ := Fin.ext heq
        rw [hr, h2]
        dsimp only [earPartner0]
        simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]
        have hlast : earC0 k hk (⟨k - 1, by omega⟩ : Fin k).succ = .inl 1 := by
          rw [← earC0_last hk]; congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
        rw [hlast]; rfl
    · left
      refine ⟨0, funext fun r ↦ ?_⟩
      rcases lt_or_eq_of_le (show r.1 ≤ k - 1 by have := r.isLt; omega) with hlt | heq
      · have hr := hlt_last r.1 hlt
        dsimp only [earPartner0]
        simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]
        exact hr.trans (by congr 1)
      · have hr : r = ⟨k - 1, by omega⟩ := Fin.ext heq
        rw [hr, h2]
        dsimp only [earPartner0]
        simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]
        rw [← earC0_last hk]; congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega

private theorem earCycleMatch_surjective {k : ℕ} (hk : 2 ≤ k) :
    Function.Surjective (earCycleMatch k hk) := by
  classical
  intro M
  have hpartner : ∀ r : Fin k, ∃ y : Fin 2 ⊕ Fin (2 * k - 1), M.1.Adj (earC1 k hk r) y :=
    fun r ↦ let ⟨w, hw, _⟩ := M.2.1 (earC1_mem_verts_of_matching hk M r); ⟨w, hw⟩
  let p : Fin k → Fin 2 ⊕ Fin (2 * k - 1) := fun r ↦ (hpartner r).choose
  have hp_adjM : ∀ r : Fin k, M.1.Adj (earC1 k hk r) (p r) := fun r ↦ (hpartner r).choose_spec
  have hp_adj : ∀ r : Fin k, (earGraph k).Adj (earC1 k hk r) (p r) :=
    fun r ↦ M.1.adj_sub (hp_adjM r)
  have hpinj : Function.Injective p := fun r₁ r₂ h ↦
    earC1_inj hk (M.2.1.eq_of_adj_right (hp_adjM r₁) (h ▸ hp_adjM r₂))
  have hMatch_eq : ∀ {i : Fin (2 * k + 2)},
      p = earCyclePartner k hk i → earCycleMatch k hk i = M := by
    intro i hpi
    apply Matching.ext_edgeSet
    have hE_eq : (earCycleMatch k hk i).1.edgeSet = M.1.edgeSet := by
      let E₁ := (Set.toFinite (earCycleMatch k hk i).1.edgeSet).toFinset
      let E₂ := (Set.toFinite M.1.edgeSet).toFinset
      have hsub : E₁ ⊆ E₂ := fun e he ↦ by
        rw [Set.Finite.mem_toFinset, mem_edgeSet_earCycleMatch_iff] at he
        obtain ⟨r, rfl⟩ := he
        rw [Set.Finite.mem_toFinset, Subgraph.mem_edgeSet]
        rw [← hpi]; exact hp_adjM r
      have hcard₁ : E₁.card = k := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        exact nearPerfectMatching_ncard_edgeSet (earGraph_card (by omega)) (earCycleMatch k hk i)
      have hcard₂ : E₂.card = k := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        exact nearPerfectMatching_ncard_edgeSet (earGraph_card (by omega)) M
      have hfin := Finset.eq_of_subset_of_card_le hsub (by omega)
      ext e
      have : e ∈ E₁ ↔ e ∈ E₂ := by rw [hfin]
      simpa [E₁, E₂] using this
    exact hE_eq
  by_cases hp0 : p ⟨0, by omega⟩ = .inl 1
  · let q : Fin k → Fin 2 ⊕ Fin (2 * k - 1) := fun r ↦ earSwapFun k (p r)
    have hqinj : Function.Injective q := fun r₁ r₂ h ↦
      hpinj (by simpa [q, earSwapFun_invol] using congr_arg (earSwapFun k) h)
    have hqadj : ∀ r : Fin k, (earGraph k).Adj (earC1 k hk r) (q r) := fun r ↦ by
      have h' : (earGraph k).Adj (earSwap k (earC1 k hk r)) (earSwap k (p r)) :=
        (earSwap k).map_rel_iff.mpr (hp_adj r)
      simpa [earSwap, earSwapFun_earC1, q] using h'
    have hq0 : q ⟨0, by omega⟩ ≠ .inl 1 := by
      dsimp only [q]; rw [hp0]; simp [earSwapFun]
    rcases partner_classification hk q hqinj hqadj hq0 with ⟨s, hqs⟩ | ⟨hq_c01, _⟩
    · refine ⟨⟨2 * k + 1 - s.1, by omega⟩, hMatch_eq (funext fun r ↦ ?_)⟩
      dsimp only [earCyclePartner]
      rw [dite_eq_right (fun h ↦ by omega)]
      have hqs_r := congr_fun hqs r
      have hs_eq : (⟨2 * k + 1 - (2 * k + 1 - s.1), by omega⟩ : Fin (k + 1)) = s :=
        Fin.ext (by dsimp only; omega)
      rw [hs_eq, ← hqs_r]
      dsimp only [q]; rw [earSwapFun_invol]
    · have h0_eq : q ⟨0, by omega⟩ = .inl 0 := by
        dsimp only [q]; rw [hp0]; rfl
      have hc01 : earC0 k hk ⟨1, by omega⟩ = .inl 0 := hq_c01.symm.trans h0_eq
      rw [earC0_of_pos_of_lt hk (by simp) (by dsimp only; omega)] at hc01
      cases hc01
  · rcases partner_classification hk p hpinj hp_adj hp0 with ⟨s, hps⟩ | ⟨_, hps⟩
    · refine ⟨⟨s.1, by omega⟩, hMatch_eq (funext fun r ↦ ?_)⟩
      dsimp only [earCyclePartner]
      rw [dite_eq_left (by omega)]
      have hs_eq : (⟨s.1, by omega⟩ : Fin (k + 1)) = s := Fin.ext rfl
      rw [hs_eq, hps]
    · refine ⟨⟨2 * k + 1, by omega⟩, hMatch_eq (funext fun r ↦ ?_)⟩
      dsimp only [earCyclePartner]
      rw [dite_eq_right (fun h ↦ by omega)]
      have hs_eq : (⟨2 * k + 1 - (2 * k + 1), by omega⟩ : Fin (k + 1)) = 0 :=
        Fin.ext (by simp)
      rw [hs_eq]
      exact congr_fun hps r

private theorem earCyclePartner_inj {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k + 2)) :
    Function.Injective (earCyclePartner k hk i) := by
  by_cases hi : i.1 ≤ k
  · intro r₁ r₂ h
    simp only [earCyclePartner, hi, ↓reduceDIte] at h
    exact earPartner0_inj hk _ h
  · intro r₁ r₂ h
    simp only [earCyclePartner, hi, ↓reduceDIte] at h
    have h' := congr_arg (earSwapFun k) h
    rw [earSwapFun_invol, earSwapFun_invol] at h'
    exact earPartner0_inj hk _ h'

private theorem earC1_ne_earCyclePartner {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k + 2))
    (r₁ r₂ : Fin k) : earC1 k hk r₁ ≠ earCyclePartner k hk i r₂ := by
  dsimp only [earCyclePartner, earPartner0]
  split_ifs <;> first | exact earC1_ne_earC0 hk _ _ | exact earC1_ne_earSwap_earC0 hk _ _

private theorem earCyclePartner_ne_earCycleUnmatched {k : ℕ} (hk : 2 ≤ k)
    (i : Fin (2 * k + 2)) (r : Fin k) :
    earCyclePartner k hk i r ≠ earCycleUnmatched k hk i := by
  dsimp only [earCyclePartner, earCycleUnmatched]
  by_cases h1 : i.1 ≤ k <;> simp only [h1, ↓reduceDIte]
  · exact earPartner0_ne_earC0_self hk _ r
  · intro h
    have h' := congr_arg (earSwapFun k) h
    rw [earSwapFun_invol, earSwapFun_invol] at h'
    exact earPartner0_ne_earC0_self hk _ r h'

private theorem earC1_ne_earCycleUnmatched {k : ℕ} (hk : 2 ≤ k)
    (i : Fin (2 * k + 2)) (r : Fin k) :
    earC1 k hk r ≠ earCycleUnmatched k hk i := by
  dsimp only [earCycleUnmatched]
  split_ifs
  · exact earC1_ne_earC0 hk r _
  · exact earC1_ne_earSwap_earC0 hk r _

private theorem earPartner0_eq_swap_zero {k : ℕ} (hk : 2 ≤ k) (s t : Fin (k + 1)) :
    earPartner0 k hk s ⟨0, by omega⟩ = earSwapFun k (earPartner0 k hk t ⟨0, by omega⟩) ↔
      s.1 = 0 ∧ t.1 = 0 := by
  have hc01 : earC0 k hk (⟨0, by omega⟩ : Fin k).succ = .inr ⟨1, by omega⟩ := by
    rw [earC0_of_pos_of_lt hk (by simp) (by simp only [Fin.val_succ]; omega)]
    rfl
  have hc00 : earC0 k hk (⟨0, by omega⟩ : Fin k).castSucc = .inl 0 := by
    rw [← earC0_zero hk]; rfl
  dsimp only [earPartner0]
  by_cases hs : s.1 = 0 <;> by_cases ht : t.1 = 0
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_right_iff.mpr (fun h ↦ by omega), hc01]
    simp only [hs, ht, and_self, iff_true]; rfl
  · have htpos : (⟨0, by omega⟩ : Fin k).1 < t.1 := by dsimp only; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h htpos)), hc01, hc00]
    simp only [hs, ht, and_false, iff_false]
    simp [earSwapFun]
  · have hspos : (⟨0, by omega⟩ : Fin k).1 < s.1 := by dsimp only; omega
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hspos)),
      ite_eq_right_iff.mpr (fun h ↦ by omega), hc00, hc01]
    simp only [hs, ht, false_and, iff_false]
    simp [earSwapFun]
  · have hspos : (⟨0, by omega⟩ : Fin k).1 < s.1 := by dsimp only; omega
    have htpos : (⟨0, by omega⟩ : Fin k).1 < t.1 := by dsimp only; omega
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hspos)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h htpos)), hc00]
    simp only [hs, ht, false_and, iff_false]
    simp [earSwapFun]

private theorem earPartner0_eq_swap_last {k : ℕ} (hk : 2 ≤ k) (s t : Fin (k + 1)) :
    earPartner0 k hk s ⟨k - 1, by omega⟩ =
        earSwapFun k (earPartner0 k hk t ⟨k - 1, by omega⟩) ↔
      s.1 = k ∧ t.1 = k := by
  have hc_cs : earC0 k hk (⟨k - 1, by omega⟩ : Fin k).castSucc =
      .inr ⟨2 * (k - 1) - 1, by omega⟩ := by
    rw [earC0_of_pos_of_lt hk (by simp; omega) (by simp; omega)]
    simp
  have hc_succ : earC0 k hk (⟨k - 1, by omega⟩ : Fin k).succ = .inl 1 := by
    rw [← earC0_last hk]; congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
  dsimp only [earPartner0]
  have hs_iff : (⟨k - 1, by omega⟩ : Fin k).1 < s.1 ↔ s.1 = k := by
    have := s.isLt; dsimp only; omega
  have ht_iff : (⟨k - 1, by omega⟩ : Fin k).1 < t.1 ↔ t.1 = k := by
    have := t.isLt; dsimp only; omega
  by_cases hs : s.1 = k <;> by_cases ht : t.1 = k
  · have hs' : (⟨k - 1, by omega⟩ : Fin k).1 < s.1 := hs_iff.mpr hs
    have ht' : (⟨k - 1, by omega⟩ : Fin k).1 < t.1 := ht_iff.mpr ht
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs')),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht')), hc_cs]
    simp only [hs, ht, and_self, iff_true]; rfl
  · have hs' : (⟨k - 1, by omega⟩ : Fin k).1 < s.1 := hs_iff.mpr hs
    have ht' : ¬ (⟨k - 1, by omega⟩ : Fin k).1 < t.1 := fun h ↦ ht (ht_iff.mp h)
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs')),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (ht' h)), hc_cs, hc_succ]
    simp only [hs, ht, and_false, iff_false]
    simp [earSwapFun]
  · have hs' : ¬ (⟨k - 1, by omega⟩ : Fin k).1 < s.1 := fun h ↦ hs (hs_iff.mp h)
    have ht' : (⟨k - 1, by omega⟩ : Fin k).1 < t.1 := ht_iff.mpr ht
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hs' h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht')), hc_succ, hc_cs]
    simp only [hs, ht, false_and, iff_false]
    simp [earSwapFun]
  · have hs' : ¬ (⟨k - 1, by omega⟩ : Fin k).1 < s.1 := fun h ↦ hs (hs_iff.mp h)
    have ht' : ¬ (⟨k - 1, by omega⟩ : Fin k).1 < t.1 := fun h ↦ ht (ht_iff.mp h)
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hs' h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (ht' h)), hc_succ]
    simp only [hs, ht, false_and, iff_false]
    simp [earSwapFun]

private theorem earPartner0_inj_fn {k : ℕ} (hk : 2 ≤ k) {s t : Fin (k + 1)}
    (h : earPartner0 k hk s = earPartner0 k hk t) : s = t := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hr := congr_fun h ⟨s.1, by have := t.isLt; omega⟩
    dsimp only [earPartner0] at hr
    rw [ite_eq_right_iff.mpr (fun h' ↦ by omega),
      ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hlt))] at hr
    have hv := congr_arg Fin.val (earC0_inj hk hr)
    simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega
  · have hr := congr_fun h ⟨t.1, by have := s.isLt; omega⟩
    dsimp only [earPartner0] at hr
    rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hgt)),
      ite_eq_right_iff.mpr (fun h' ↦ by omega)] at hr
    have hv := congr_arg Fin.val (earC0_inj hk hr)
    simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega

private theorem earCycleMatch_inj {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (earCycleMatch k hk) := by
  intro i j hij
  have hp : earCyclePartner k hk i = earCyclePartner k hk j := by
    funext r
    have hm : s(earC1 k hk r, earCyclePartner k hk i r) ∈ (earCycleMatch k hk j).1.edgeSet := by
      rw [← hij]; exact (mem_edgeSet_earCycleMatch_iff hk i _).mpr ⟨r, rfl⟩
    obtain ⟨r', hr'⟩ := (mem_edgeSet_earCycleMatch_iff hk j _).mp hm
    have hmem : earC1 k hk r ∈ s(earC1 k hk r', earCyclePartner k hk j r') := by
      rw [hr']; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hmem with h1 | h2
    · obtain rfl := earC1_inj hk h1
      rcases Sym2.eq_iff.mp hr' with ⟨_, h⟩ | ⟨h, _⟩
      · exact h.symm
      · exact False.elim (earC1_ne_earCyclePartner hk i r r h)
    · exact False.elim (earC1_ne_earCyclePartner hk j r r' h2)
  have hp_fn : ∀ r, earCyclePartner k hk i r = earCyclePartner k hk j r := congr_fun hp
  by_cases hi : i.1 ≤ k <;> by_cases hj : j.1 ≤ k
  · simp only [earCyclePartner, hi, hj, ↓reduceDIte] at hp_fn
    have hst := congr_arg Fin.val (earPartner0_inj_fn hk (funext hp_fn))
    exact Fin.ext hst
  · simp only [earCyclePartner, hi, hj, ↓reduceDIte] at hp_fn
    have h0 := (earPartner0_eq_swap_zero hk _ _).mp (hp_fn ⟨0, by omega⟩)
    have hl := (earPartner0_eq_swap_last hk _ _).mp (hp_fn ⟨k - 1, by omega⟩)
    dsimp only at h0 hl; omega
  · simp only [earCyclePartner, hi, hj, ↓reduceDIte] at hp_fn
    have h0 := (earPartner0_eq_swap_zero hk _ _).mp (hp_fn ⟨0, by omega⟩).symm
    have hl := (earPartner0_eq_swap_last hk _ _).mp (hp_fn ⟨k - 1, by omega⟩).symm
    dsimp only at h0 hl; omega
  · simp only [earCyclePartner, hi, hj, ↓reduceDIte] at hp_fn
    have hp' : earPartner0 k hk ⟨2 * k + 1 - i.1, by omega⟩ =
        earPartner0 k hk ⟨2 * k + 1 - j.1, by omega⟩ := by
      funext r
      have h' := congr_arg (earSwapFun k) (hp_fn r)
      rwa [earSwapFun_invol, earSwapFun_invol] at h'
    have hst := congr_arg Fin.val (earPartner0_inj_fn hk hp')
    dsimp only at hst
    exact Fin.ext (by omega)

private theorem earCycleMatch_adj_iff_diff_one {k : ℕ} (hk : 2 ≤ k) (i j : Fin (2 * k + 2)) :
    (matchingGraph (earGraph k) k).Adj (earCycleMatch k hk i) (earCycleMatch k hk j) ↔
      i ≠ j ∧ ∃ r₀ : Fin k, ∀ r : Fin k, r ≠ r₀ →
        earCyclePartner k hk i r = earCyclePartner k hk j r := by
  have hn := earGraph_card (by omega : 1 ≤ k)
  rw [nearPerfectMatching_adj_iff_deleteThree hn (notMem_verts_earCycleMatch hk i)
    (notMem_verts_earCycleMatch hk j)]
  constructor
  · rintro ⟨w, hwi, hwj, hrest⟩
    have hne : i ≠ j := by
      rintro rfl
      exact notMem_verts_earCycleMatch hk i
        ((earCycleMatch k hk i).1.mem_verts_of_mem_edge hwi (Sym2.mem_mk_left _ _))
    obtain ⟨r₀, hr₀⟩ := (mem_edgeSet_earCycleMatch_iff hk i _).mp hwi
    have hmem_u : earCycleUnmatched k hk j ∈
        s(earC1 k hk r₀, earCyclePartner k hk i r₀) := by
      rw [hr₀]; exact Sym2.mem_mk_left _ _
    have hu_eq : earCyclePartner k hk i r₀ = earCycleUnmatched k hk j := by
      rcases Sym2.mem_iff.mp hmem_u with hu | hu
      · exact False.elim (earC1_ne_earCycleUnmatched hk j r₀ hu.symm)
      · exact hu.symm
    have hw_eq : w = earC1 k hk r₀ := by
      have h1 : w ∈ s(earC1 k hk r₀, earCyclePartner k hk i r₀) := by
        rw [hr₀]; exact Sym2.mem_mk_right _ _
      rcases Sym2.mem_iff.mp h1 with hw1 | hw2
      · exact hw1
      · exact False.elim ((Subgraph.mem_edgeSet.mp hwi).ne (hw2.trans hu_eq).symm)
    refine ⟨hne, r₀, fun r hne_r ↦ ?_⟩
    have hmem_ei : s(earC1 k hk r, earCyclePartner k hk i r) ∈
        {e ∈ (earCycleMatch k hk i).1.edgeSet |
          earCycleUnmatched k hk j ∉ e ∧ earCycleUnmatched k hk i ∉ e ∧ w ∉ e} := by
      refine ⟨(mem_edgeSet_earCycleMatch_iff hk i _).mpr ⟨r, rfl⟩, ?_, ?_, ?_⟩
      · intro hm; rcases Sym2.mem_iff.mp hm with hm1 | hm2
        · exact earC1_ne_earCycleUnmatched hk j r hm1.symm
        · exact hne_r (earCyclePartner_inj hk i (hu_eq.trans hm2)).symm
      · intro hm; rcases Sym2.mem_iff.mp hm with hm1 | hm2
        · exact earC1_ne_earCycleUnmatched hk i r hm1.symm
        · exact earCyclePartner_ne_earCycleUnmatched hk i r hm2.symm
      · intro hm; rw [hw_eq] at hm; rcases Sym2.mem_iff.mp hm with hm1 | hm2
        · exact hne_r (earC1_inj hk hm1.symm)
        · exact earC1_ne_earCyclePartner hk i r₀ r hm2
    rw [hrest] at hmem_ei
    obtain ⟨r', hr'⟩ := (mem_edgeSet_earCycleMatch_iff hk j _).mp hmem_ei.1
    have hmem' : earC1 k hk r ∈ s(earC1 k hk r', earCyclePartner k hk j r') := by
      rw [hr']; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hmem' with h1 | h2
    · obtain rfl := earC1_inj hk h1
      rcases Sym2.eq_iff.mp hr' with ⟨_, h⟩ | ⟨h, _⟩
      · exact h.symm
      · exact False.elim (earC1_ne_earCyclePartner hk i r r h)
    · exact False.elim (earC1_ne_earCyclePartner hk j r r' h2)
  · rintro ⟨hne, r₀, hdiff⟩
    have hp_ne : earCyclePartner k hk i r₀ ≠ earCyclePartner k hk j r₀ := fun heq ↦ by
      apply hne; apply earCycleMatch_inj hk; apply Matching.ext_edgeSet
      ext e; rw [mem_edgeSet_earCycleMatch_iff, mem_edgeSet_earCycleMatch_iff]
      refine exists_congr fun r ↦ ?_
      by_cases hr : r = r₀
      · subst hr; rw [heq]
      · rw [hdiff r hr]
    have hnot_verts : ∀ {a b : Fin (2 * k + 2)}, a ≠ b →
        (∀ r ≠ r₀, earCyclePartner k hk a r = earCyclePartner k hk b r) →
        earCyclePartner k hk a r₀ ∉ (earCycleMatch k hk b).1.verts →
        earCyclePartner k hk a r₀ = earCycleUnmatched k hk b := by
      intro a b _ _ hnv
      have hcompl := nearPerfectMatching_verts_eq_compl hn (notMem_verts_earCycleMatch hk b)
      by_contra hne_u
      apply hnv; rw [hcompl]; exact hne_u
    have hu_ij : earCyclePartner k hk i r₀ = earCycleUnmatched k hk j := by
      refine hnot_verts hne hdiff ?_
      intro hv
      obtain ⟨e, he, hve⟩ := Set.mem_iUnion₂.mp
        ((earCycleMatch k hk j).2.1.verts_eq_biUnion_edgeSet ▸ hv)
      obtain ⟨r, rfl⟩ := (mem_edgeSet_earCycleMatch_iff hk j e).mp he
      rcases Sym2.mem_iff.mp hve with h1 | h2
      · exact earC1_ne_earCyclePartner hk i r r₀ h1.symm
      · by_cases hr : r = r₀
        · subst hr; exact hp_ne h2
        · exact hp_ne (by
            have : earCyclePartner k hk i r₀ = earCyclePartner k hk i r :=
              h2.trans (hdiff r hr).symm
            rw [earCyclePartner_inj hk i this] at hr
            exact False.elim (hr rfl))
    have hu_ji : earCyclePartner k hk j r₀ = earCycleUnmatched k hk i := by
      refine hnot_verts hne.symm (fun r hr ↦ (hdiff r hr).symm) ?_
      intro hv
      obtain ⟨e, he, hve⟩ := Set.mem_iUnion₂.mp
        ((earCycleMatch k hk i).2.1.verts_eq_biUnion_edgeSet ▸ hv)
      obtain ⟨r, rfl⟩ := (mem_edgeSet_earCycleMatch_iff hk i e).mp he
      rcases Sym2.mem_iff.mp hve with h1 | h2
      · exact earC1_ne_earCyclePartner hk j r r₀ h1.symm
      · by_cases hr : r = r₀
        · subst hr; exact hp_ne h2.symm
        · exact hp_ne (by
            have : earCyclePartner k hk j r₀ = earCyclePartner k hk j r :=
              h2.trans (hdiff r hr)
            rw [earCyclePartner_inj hk j this] at hr
            exact False.elim (hr rfl))
    refine ⟨earC1 k hk r₀, ?_, ?_, ?_⟩
    · exact (mem_edgeSet_earCycleMatch_iff hk i _).mpr ⟨r₀, by rw [hu_ij, Sym2.eq_swap]⟩
    · exact (mem_edgeSet_earCycleMatch_iff hk j _).mpr ⟨r₀, by rw [hu_ji, Sym2.eq_swap]⟩
    · ext e
      simp only [Set.mem_ofPred_eq, mem_edgeSet_earCycleMatch_iff]
      constructor
      · rintro ⟨⟨r, rfl⟩, hnu, hnv, hnw⟩
        have hr : r ≠ r₀ := fun heq ↦ hnw (heq ▸ Sym2.mem_mk_left _ _)
        exact ⟨⟨r, by rw [← hdiff r hr]⟩, hnu, hnv, hnw⟩
      · rintro ⟨⟨r, rfl⟩, hnu, hnv, hnw⟩
        have hr : r ≠ r₀ := fun heq ↦ hnw (heq ▸ Sym2.mem_mk_left _ _)
        exact ⟨⟨r, by rw [hdiff r hr]⟩, hnu, hnv, hnw⟩

private theorem earPartner0_diff_one_iff {k : ℕ} (hk : 2 ≤ k) {s t : Fin (k + 1)} (hst : s ≠ t) :
    (∃ r₀ : Fin k, ∀ r : Fin k, r ≠ r₀ → earPartner0 k hk s r = earPartner0 k hk t r) ↔
      t.1 = s.1 + 1 ∨ s.1 = t.1 + 1 := by
  have hlt_aux : ∀ {a b : Fin (k + 1)}, a.1 < b.1 →
      (∃ r₀ : Fin k, ∀ r : Fin k, r ≠ r₀ → earPartner0 k hk a r = earPartner0 k hk b r) →
      b.1 = a.1 + 1 := by
    intro a b hab ⟨r₀, hr₀⟩
    have ha_lt : a.1 < k := by have := b.isLt; omega
    have hdiff1 : earPartner0 k hk a ⟨a.1, ha_lt⟩ ≠ earPartner0 k hk b ⟨a.1, ha_lt⟩ := by
      dsimp only [earPartner0]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hab))]
      intro h
      have hv := congr_arg Fin.val (earC0_inj hk h)
      simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega
    have hr₀_eq : r₀ = ⟨a.1, ha_lt⟩ := by_contra fun hne ↦ hdiff1 (hr₀ ⟨a.1, ha_lt⟩ (Ne.symm hne))
    by_contra hne_succ
    have ha1_lt : a.1 + 1 < k := by have := b.isLt; omega
    have hne_r₀ : (⟨a.1 + 1, ha1_lt⟩ : Fin k) ≠ r₀ := by
      rw [hr₀_eq]; intro h; have hv := congr_arg Fin.val h; dsimp only at hv; omega
    have heq := hr₀ ⟨a.1 + 1, ha1_lt⟩ hne_r₀
    dsimp only [earPartner0] at heq
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega)))] at heq
    have hv := congr_arg Fin.val (earC0_inj hk heq)
    simp only [Fin.val_succ, Fin.val_castSucc] at hv; omega
  constructor
  · intro h
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hst) with hlt | hgt
    · exact Or.inl (hlt_aux hlt h)
    · obtain ⟨r₀, hr₀⟩ := h
      exact Or.inr (hlt_aux hgt ⟨r₀, fun r hr ↦ (hr₀ r hr).symm⟩)
  · rintro (h | h)
    · refine ⟨⟨s.1, by have := t.isLt; omega⟩, fun r hr ↦ ?_⟩
      dsimp only [earPartner0]
      have hne : r.1 ≠ s.1 := fun h' ↦ hr (Fin.ext h')
      by_cases hlt : r.1 < s.1
      · rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hlt)),
          ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' (by omega)))]
      · rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (hlt h')),
          ite_eq_right_iff.mpr (fun h' ↦ by omega)]
    · refine ⟨⟨t.1, by have := s.isLt; omega⟩, fun r hr ↦ ?_⟩
      dsimp only [earPartner0]
      have hne : r.1 ≠ t.1 := fun h' ↦ hr (Fin.ext h')
      by_cases hlt : r.1 < t.1
      · rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' (by omega))),
          ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hlt))]
      · rw [ite_eq_right_iff.mpr (fun h' ↦ by omega),
          ite_eq_right_iff.mpr (fun h' ↦ False.elim (hlt h'))]

private theorem earPartner0_swap_diff_one_iff {k : ℕ} (hk : 2 ≤ k) (s t : Fin (k + 1)) :
    (∃ r₀ : Fin k, ∀ r : Fin k, r ≠ r₀ →
        earPartner0 k hk s r = earSwapFun k (earPartner0 k hk t r)) ↔
      (s.1 = 0 ∧ t.1 = 0) ∨ (s.1 = k ∧ t.1 = k) := by
  constructor
  · rintro ⟨r₀, hr₀⟩
    have h0_or : r₀ ≠ ⟨0, by omega⟩ ∨ r₀ ≠ ⟨k - 1, by omega⟩ := by
      by_cases h : r₀ = ⟨0, by omega⟩
      · right; rw [h]; intro heq; have hv := congr_arg Fin.val heq; dsimp only at hv; omega
      · exact Or.inl h
    rcases h0_or with hne0 | hnelast
    · exact Or.inl ((earPartner0_eq_swap_zero hk s t).mp (hr₀ ⟨0, by omega⟩ hne0.symm))
    · exact Or.inr ((earPartner0_eq_swap_last hk s t).mp (hr₀ ⟨k - 1, by omega⟩ hnelast.symm))
  · rintro (⟨hs, ht⟩ | ⟨hs, ht⟩)
    · refine ⟨⟨k - 1, by omega⟩, fun r hr ↦ ?_⟩
      have hrlt : r.1 < k - 1 := by
        have := r.isLt
        by_contra hge
        exact hr (Fin.ext (by dsimp only; omega))
      dsimp only [earPartner0]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
      rw [earC0_of_pos_of_lt hk (by rw [Fin.val_succ]; omega) (by rw [Fin.val_succ]; omega)]
      rfl
    · refine ⟨⟨0, by omega⟩, fun r hr ↦ ?_⟩
      have hrpos : 0 < r.1 := by
        by_contra h0
        exact hr (Fin.ext (by dsimp only; omega))
      dsimp only [earPartner0]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by have := r.isLt; omega))),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by have := r.isLt; omega)))]
      rw [earC0_of_pos_of_lt hk (by rw [Fin.val_castSucc]; omega) (by rw [Fin.val_castSucc]; omega)]
      rfl

private theorem fin_succ_eq_iff {m : ℕ} [NeZero m] (hm : 2 ≤ m) {i j : Fin m} :
    j = i + 1 ↔ (i.1 + 1 < m ∧ j.1 = i.1 + 1) ∨ (i.1 + 1 = m ∧ j.1 = 0) := by
  have h1 : (1 : Fin m).val = 1 := by
    change 1 % m = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.ext_iff, Fin.val_add, h1]
  rcases lt_or_eq_of_le (show i.1 + 1 ≤ m by have := i.isLt; omega) with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt]; constructor <;> intro h <;> omega
  · rw [heq, Nat.mod_self]; constructor <;> intro h <;> omega

private theorem earCycleMatch_adj_iff {k : ℕ} (hk : 2 ≤ k) (i j : Fin (2 * k + 2)) :
    (matchingGraph (earGraph k) k).Adj (earCycleMatch k hk i) (earCycleMatch k hk j) ↔
      (cycleGraph (2 * k + 2)).Adj i j := by
  rw [earCycleMatch_adj_iff_diff_one hk]
  by_cases hij : i = j
  · subst hij
    simp only [ne_eq, not_true_eq_false, false_and, (cycleGraph (2 * k + 2)).loopless.irrefl]
  · have hcyc : (cycleGraph (2 * k + 2)).Adj i j ↔ j = i + 1 ∨ i = j + 1 :=
      ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, fun h ↦ h.elim
        (fun h' ↦ h' ▸ TauCeti.cycleGraph_adj_add_one (by omega) i)
        (fun h' ↦ (h' ▸ TauCeti.cycleGraph_adj_add_one (by omega) j).symm)⟩
    rw [hcyc, fin_succ_eq_iff (by omega), fin_succ_eq_iff (by omega)]
    have hi_lt := i.isLt; have hj_lt := j.isLt
    by_cases hi : i.1 ≤ k <;> by_cases hj : j.1 ≤ k
    · have hst_ne : (⟨i.1, by omega⟩ : Fin (k + 1)) ≠ ⟨j.1, by omega⟩ := fun h ↦
        hij (Fin.ext (congr_arg (Fin.val (n := k + 1)) h))
      have hdiff : (∃ r₀ : Fin k, ∀ r : Fin k, r ≠ r₀ →
          earCyclePartner k hk i r = earCyclePartner k hk j r) ↔
          j.1 = i.1 + 1 ∨ i.1 = j.1 + 1 := by
        simp only [earCyclePartner, hi, hj, ↓reduceDIte]
        simpa using earPartner0_diff_one_iff hk hst_ne
      rw [and_iff_right hij, hdiff]; constructor <;> intro h <;> omega
    · have hdiff : (∃ r₀ : Fin k, ∀ r : Fin k, r ≠ r₀ →
          earCyclePartner k hk i r = earCyclePartner k hk j r) ↔
          (i.1 = 0 ∧ 2 * k + 1 - j.1 = 0) ∨ (i.1 = k ∧ 2 * k + 1 - j.1 = k) := by
        simp only [earCyclePartner, hi, hj, ↓reduceDIte]
        simpa using earPartner0_swap_diff_one_iff hk ⟨i.1, by omega⟩ ⟨2 * k + 1 - j.1, by omega⟩
      rw [and_iff_right hij, hdiff]; constructor <;> intro h <;> omega
    · have hdiff : (∃ r₀ : Fin k, ∀ r : Fin k, r ≠ r₀ →
          earCyclePartner k hk i r = earCyclePartner k hk j r) ↔
          (j.1 = 0 ∧ 2 * k + 1 - i.1 = 0) ∨ (j.1 = k ∧ 2 * k + 1 - i.1 = k) := by
        simp only [earCyclePartner, hi, hj, ↓reduceDIte]
        have hsymm : (∃ r₀ : Fin k, ∀ r : Fin k, r ≠ r₀ →
            earSwapFun k (earPartner0 k hk ⟨2 * k + 1 - i.1, by omega⟩ r) =
            earPartner0 k hk ⟨j.1, by omega⟩ r) ↔
            (∃ r₀ : Fin k, ∀ r : Fin k, r ≠ r₀ →
              earPartner0 k hk ⟨j.1, by omega⟩ r =
              earSwapFun k (earPartner0 k hk ⟨2 * k + 1 - i.1, by omega⟩ r)) :=
          exists_congr fun r₀ ↦ forall₂_congr fun r _ ↦ eq_comm
        rw [hsymm]
        simpa using earPartner0_swap_diff_one_iff hk ⟨j.1, by omega⟩ ⟨2 * k + 1 - i.1, by omega⟩
      rw [and_iff_right hij, hdiff]; constructor <;> intro h <;> omega
    · have hst_ne : (⟨2 * k + 1 - i.1, by omega⟩ : Fin (k + 1)) ≠
          ⟨2 * k + 1 - j.1, by omega⟩ := fun h ↦ by
        have hv := congr_arg Fin.val h; dsimp only at hv
        exact hij (Fin.ext (by omega))
      have hdiff : (∃ r₀ : Fin k, ∀ r : Fin k, r ≠ r₀ →
          earCyclePartner k hk i r = earCyclePartner k hk j r) ↔
          (2 * k + 1 - j.1) = (2 * k + 1 - i.1) + 1 ∨
          (2 * k + 1 - i.1) = (2 * k + 1 - j.1) + 1 := by
        simp only [earCyclePartner, hi, hj, ↓reduceDIte]
        have heq_sw : (∃ r₀ : Fin k, ∀ r : Fin k, r ≠ r₀ →
            earSwapFun k (earPartner0 k hk ⟨2 * k + 1 - i.1, by omega⟩ r) =
            earSwapFun k (earPartner0 k hk ⟨2 * k + 1 - j.1, by omega⟩ r)) ↔
            (∃ r₀ : Fin k, ∀ r : Fin k, r ≠ r₀ →
              earPartner0 k hk ⟨2 * k + 1 - i.1, by omega⟩ r =
              earPartner0 k hk ⟨2 * k + 1 - j.1, by omega⟩ r) :=
          exists_congr fun r₀ ↦ forall₂_congr fun r _ ↦ ⟨fun h ↦ by
            have h' := congr_arg (earSwapFun k) h
            rwa [earSwapFun_invol, earSwapFun_invol] at h', fun h ↦ congr_arg (earSwapFun k) h⟩
        rw [heq_sw]
        simpa using earPartner0_diff_one_iff hk hst_ne
      rw [and_iff_right hij, hdiff]; constructor <;> intro h <;> omega

/-- Part of Lemma `lem:even-cycles`: for every `k ≥ 2`, the near-perfect matching graph
`matchingGraph (earGraph k) k` is isomorphic to the even cycle `cycleGraph (2 * k + 2)`. -/
noncomputable def matchingGraphEarGraphIso (k : ℕ) (hk : 2 ≤ k) :
    matchingGraph (earGraph k) k ≃g cycleGraph (2 * k + 2) := by
  let e := Equiv.ofBijective (earCycleMatch k hk)
    ⟨earCycleMatch_inj hk, earCycleMatch_surjective hk⟩
  refine { toEquiv := e.symm, map_rel_iff' := fun {M₁ M₂} ↦ ?_ }
  obtain ⟨i, rfl⟩ := e.surjective M₁
  obtain ⟨j, rfl⟩ := e.surjective M₂
  rw [e.symm_apply_apply, e.symm_apply_apply]
  exact (earCycleMatch_adj_iff hk i j).symm

/-- Part of Lemma `lem:even-cycles`: for every `k ≥ 2`, `bellGraph (earGraph k)ᶜ (k + 1)` is
isomorphic to `cycleGraph (2 * k + 2)`. -/
noncomputable def bellGraphComplEarGraphIso (k : ℕ) (hk : 2 ≤ k) :
    bellGraph (earGraph k)ᶜ (k + 1) ≃g cycleGraph (2 * k + 2) :=
  let hcf : (earGraph k).CliqueFree 3 := cliqueFree_earGraph_three (by omega)
  let hk' : k ≤ Fintype.card (Fin 2 ⊕ Fin (2 * k - 1)) := by
    rw [earGraph_card (by omega)]; omega
  have heq : Fintype.card (Fin 2 ⊕ Fin (2 * k - 1)) - k = k + 1 := by
    rw [earGraph_card (by omega)]; omega
  let eMatch := (matchingGraphBellGraphIso (earGraph k) hcf k hk').symm
  let eCast : bellGraph (earGraph k)ᶜ (k + 1) ≃g
      bellGraph (earGraph k)ᶜ (Fintype.card (Fin 2 ⊕ Fin (2 * k - 1)) - k) := by
    rw [heq]
  (eCast.trans eMatch).trans (matchingGraphEarGraphIso k hk)

/-- Lemma `lem:even-cycles`: every even cycle `cycleGraph (2 * k)` (`k ≥ 2`) is realizable as a
finite-base Bell coloring graph. -/
theorem isBellRealizable_even_cycle (k : ℕ) (hk : 2 ≤ k) :
    IsBellRealizableFinite (cycleGraph (2 * k)) := by
  rw [isBellRealizableFinite_iff]
  rcases eq_or_lt_of_le hk with rfl | hgt
  · exact ⟨4, k2SumBot2, 2, ⟨bellGraphK2SumBot2TwoIsoCycleFour⟩⟩
  · let m := k - 1
    have hm : 2 ≤ m := by omega
    have h2k : 2 * m + 2 = 2 * k := by omega
    have hcard : 2 + (2 * m - 1) = 2 * m + 1 := by omega
    let eSum : (Fin 2 ⊕ Fin (2 * m - 1)) ≃ Fin (2 * m + 1) :=
      finSumFinEquiv.trans (finCongr hcard)
    let G : SimpleGraph (Fin (2 * m + 1)) := (earGraph m)ᶜ.map eSum.toEmbedding
    have hG : (earGraph m)ᶜ ≃g G :=
      { toEquiv := eSum
        map_rel_iff' := fun {a b} ↦ by
          change (SimpleGraph.map eSum.toEmbedding _).Adj _ _ ↔ _
          rw [SimpleGraph.map_adj]
          exact ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦
              (eSum.injective hx) ▸ (eSum.injective hy) ▸ hxy,
            fun h ↦ ⟨a, b, h, rfl, rfl⟩⟩ }
    rw [← h2k]
    exact ⟨2 * m + 1, G, m + 1,
      ⟨(bellGraphCongr hG.symm (m + 1)).trans (bellGraphComplEarGraphIso m hm)⟩⟩

/-- Combined cycle realization (`lem:odd-cycles` and `lem:even-cycles`): every cycle graph
`cycleGraph m` (`m ≥ 3`) is realizable as a finite-base Bell coloring graph. -/
theorem isBellRealizable_cycleGraph (m : ℕ) (hm : 3 ≤ m) :
    IsBellRealizableFinite (cycleGraph m) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exact isBellRealizable_even_cycle k (by omega)
  · exact isBellRealizable_odd_cycle k (by omega)

end Papers.arxiv_2512_10177
