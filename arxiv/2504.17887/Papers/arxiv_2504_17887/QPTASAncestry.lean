module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Searching in trees with
   $k$-up-modular cost functions", arXiv:2504.17887, https://arxiv.org/abs/2504.17887. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17887.QPTASDP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decision-Tree Ancestry, Slot Assignment, and Path-Split Lemmas

Provides the structural combinatorics of a fixed optimal decision tree `D` (`IsDecisionTree T S D`
with `D.natCost w ≤ W < K * Δ` and positive weights `1 ≤ w v`) used for Zero-Decomposition
Completeness of the QPTAS dynamic program:
1. `SearchTree.strictAncestors`, `dtStartTime`, `dtSlot`, `dtSmall`, `dtBig`.
2. Slot arithmetic (`dtBig_atMostOne`, `dtSmall_lt_two_mul`, `dtPrefix_sum_lt`).
3. Tree-path split (`exists_subtree_earliest`, `exists_path_split`, `mem_strictAncestors_of_avoid`).

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph

section AncestryAndSlots

universe u

variable {V : Type u}

mutual
/-- The set of strict ancestors of `v` in a search tree `D` (empty if `v` is the root or absent). -/
@[expose] def SearchTree.strictAncestors [DecidableEq V] : SearchTree V → V → Finset V
  | .node r cs, v =>
    if v = r then ∅
    else match SearchTree.strictAncestorsList cs v with
      | none => ∅
      | some s => insert r s

/-- Helper scanning child subtrees for `v` to compute its strict ancestors. -/
@[expose] def SearchTree.strictAncestorsList [DecidableEq V] :
    List (SearchTree V) → V → Option (Finset V)
  | [], _ => none
  | c :: cs, v =>
    if v ∈ c.verts then some (c.strictAncestors v)
    else SearchTree.strictAncestorsList cs v
end

theorem SearchTree.strictAncestors_node [DecidableEq V] (r : V) (cs : List (SearchTree V)) (v : V) :
    (SearchTree.node r cs).strictAncestors v =
      if v = r then ∅
      else match SearchTree.strictAncestorsList cs v with
        | none => ∅
        | some s => insert r s := rfl

theorem SearchTree.strictAncestorsList_nil [DecidableEq V] (v : V) :
    SearchTree.strictAncestorsList ([] : List (SearchTree V)) v = none := rfl

theorem SearchTree.strictAncestorsList_cons [DecidableEq V] (c : SearchTree V)
    (cs : List (SearchTree V)) (v : V) :
    SearchTree.strictAncestorsList (c :: cs) v =
      if v ∈ c.verts then some (c.strictAncestors v)
      else SearchTree.strictAncestorsList cs v := rfl

private theorem strictAncestorsList_eq_some_iff [DecidableEq V] {cs : List (SearchTree V)} {v : V}
    {s : Finset V} (h : SearchTree.strictAncestorsList cs v = some s) :
    ∃ c ∈ cs, v ∈ c.verts ∧ c.strictAncestors v = s := by
  induction cs with
  | nil => unfold SearchTree.strictAncestorsList at h; simp at h
  | cons a rest ih =>
    unfold SearchTree.strictAncestorsList at h
    split_ifs at h with hv
    · exact ⟨a, List.mem_cons_self, hv, Option.some.inj h⟩
    · obtain ⟨c, hc, hvc, hEq⟩ := ih h
      exact ⟨c, List.mem_cons_of_mem _ hc, hvc, hEq⟩

private theorem strictAncestorsList_eq_of_mem [DecidableEq V] {cs : List (SearchTree V)}
    (hpw : cs.Pairwise (fun c₁ c₂ ↦ Disjoint c₁.verts c₂.verts)) {c : SearchTree V} (hc : c ∈ cs)
    {v : V} (hv : v ∈ c.verts) :
    SearchTree.strictAncestorsList cs v = some (c.strictAncestors v) := by
  induction cs with
  | nil => simp at hc
  | cons a rest ih =>
    rw [List.pairwise_cons] at hpw
    unfold SearchTree.strictAncestorsList
    rcases List.mem_cons.mp hc with rfl | hmem
    · simp [hv]
    · have hva : v ∉ a.verts := fun h ↦ Finset.disjoint_left.mp (hpw.1 c hmem) h hv
      simp only [hva, ↓reduceIte]
      exact ih hpw.2 hmem

theorem SearchTree.strictAncestors_subset_verts [DecidableEq V] (D : SearchTree V) (v : V) :
    D.strictAncestors v ⊆ D.verts := by
  induction D using SearchTree.ind with
  | h r cs ih =>
    unfold SearchTree.strictAncestors
    split_ifs with hvr
    · exact Finset.empty_subset _
    · cases hf : SearchTree.strictAncestorsList cs v with
      | none => exact Finset.empty_subset _
      | some s =>
        obtain ⟨c, hc, _, rfl⟩ := strictAncestorsList_eq_some_iff hf
        intro x hx
        rw [SearchTree.mem_verts_node_iff]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr ⟨c, hc, ih c hc hx'⟩

theorem SearchTree.not_mem_strictAncestors_self [DecidableEq V] {D : SearchTree V}
    (hnd : D.NodupVerts) (v : V) : v ∉ D.strictAncestors v := by
  induction D using SearchTree.ind with
  | h r cs ih =>
    obtain ⟨_, hcsnd, _⟩ := SearchTree.nodupVerts_node_iff.mp hnd
    unfold SearchTree.strictAncestors
    split_ifs with hvr
    · simp
    · cases hf : SearchTree.strictAncestorsList cs v with
      | none => simp
      | some s =>
        obtain ⟨c, hc, _, rfl⟩ := strictAncestorsList_eq_some_iff hf
        intro hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hvr rfl
        · exact ih c hc (hcsnd c hc) hv'

theorem SearchTree.strictAncestors_node_root [DecidableEq V] (r : V) (cs : List (SearchTree V)) :
    (SearchTree.node r cs).strictAncestors r = ∅ := by
  unfold SearchTree.strictAncestors; simp

theorem SearchTree.strictAncestors_node_child [DecidableEq V] {r : V} {cs : List (SearchTree V)}
    (hnd : (SearchTree.node r cs).NodupVerts) {c : SearchTree V} (hc : c ∈ cs)
    {v : V} (hv : v ∈ c.verts) :
    (SearchTree.node r cs).strictAncestors v = insert r (c.strictAncestors v) := by
  obtain ⟨hrnot, _, hpw⟩ := SearchTree.nodupVerts_node_iff.mp hnd
  have hvr : v ≠ r := fun h ↦ by
    subst h; exact hrnot (SearchTree.mem_vertsList_iff.mpr ⟨c, hc, hv⟩)
  conv_lhs => unfold SearchTree.strictAncestors
  simp only [hvr, ↓reduceIte, strictAncestorsList_eq_of_mem hpw hc hv]

theorem SearchTree.strictAncestors_trans [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    {u v : V} (huv : u ∈ D.strictAncestors v) :
    insert u (D.strictAncestors u) ⊆ D.strictAncestors v := by
  induction D using SearchTree.ind with
  | h r cs ih =>
    obtain ⟨_, hcsnd, _⟩ := SearchTree.nodupVerts_node_iff.mp hnd
    have huv0 := huv
    unfold SearchTree.strictAncestors at huv0
    split_ifs at huv0 with hvr
    · simp at huv0
    · cases hf : SearchTree.strictAncestorsList cs v with
      | none => rw [hf] at huv0; simp at huv0
      | some s =>
        rw [hf] at huv0
        obtain ⟨c, hc, hv, rfl⟩ := strictAncestorsList_eq_some_iff hf
        have hDv : (SearchTree.node r cs).strictAncestors v = insert r (c.strictAncestors v) :=
          SearchTree.strictAncestors_node_child hnd hc hv
        rw [hDv]
        rcases Finset.mem_insert.mp huv0 with rfl | huv'
        · rw [SearchTree.strictAncestors_node_root]
          intro x hx
          simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
          subst hx; exact Finset.mem_insert_self _ _
        · have hu : u ∈ c.verts := SearchTree.strictAncestors_subset_verts c v huv'
          have hDu : (SearchTree.node r cs).strictAncestors u = insert r (c.strictAncestors u) :=
            SearchTree.strictAncestors_node_child hnd hc hu
          rw [hDu]
          have hsub := ih c hc (hcsnd c hc) huv'
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_insert_of_mem (hsub (Finset.mem_insert_self _ _))
          · rcases Finset.mem_insert.mp hx' with rfl | hx''
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hsub (Finset.mem_insert_of_mem hx''))

theorem SearchTree.strictAncestors_asymm [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    {u v : V} (huv : u ∈ D.strictAncestors v) : v ∉ D.strictAncestors u := fun hvu ↦
  SearchTree.not_mem_strictAncestors_self hnd v
    (SearchTree.strictAncestors_trans hnd huv (Finset.mem_insert_of_mem hvu))

theorem SearchTree.strictAncestors_trichotomy [DecidableEq V] {D : SearchTree V}
    (hnd : D.NodupVerts) {v u₁ u₂ : V}
    (h1 : u₁ ∈ D.strictAncestors v) (h2 : u₂ ∈ D.strictAncestors v) :
    u₁ = u₂ ∨ u₁ ∈ D.strictAncestors u₂ ∨ u₂ ∈ D.strictAncestors u₁ := by
  induction D using SearchTree.ind with
  | h r cs ih =>
    obtain ⟨_, hcsnd, _⟩ := SearchTree.nodupVerts_node_iff.mp hnd
    have h1' := h1
    unfold SearchTree.strictAncestors at h1'
    split_ifs at h1' with hvr
    · simp at h1'
    · cases hf : SearchTree.strictAncestorsList cs v with
      | none => rw [hf] at h1'; simp at h1'
      | some s =>
        obtain ⟨c, hc, hv, rfl⟩ := strictAncestorsList_eq_some_iff hf
        have hDv := SearchTree.strictAncestors_node_child hnd hc hv
        rw [hDv] at h1 h2
        rcases Finset.mem_insert.mp h1 with rfl | h1c
        · rcases Finset.mem_insert.mp h2 with rfl | h2c
          · exact Or.inl rfl
          · right; left
            have hu2 : u₂ ∈ c.verts := SearchTree.strictAncestors_subset_verts c v h2c
            rw [SearchTree.strictAncestors_node_child hnd hc hu2]
            exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp h2 with rfl | h2c
          · right; right
            have hu1 : u₁ ∈ c.verts := SearchTree.strictAncestors_subset_verts c v h1c
            rw [SearchTree.strictAncestors_node_child hnd hc hu1]
            exact Finset.mem_insert_self _ _
          · rcases ih c hc (hcsnd c hc) h1c h2c with rfl | h12 | h21
            · exact Or.inl rfl
            · right; left
              have hu2 : u₂ ∈ c.verts := SearchTree.strictAncestors_subset_verts c v h2c
              rw [SearchTree.strictAncestors_node_child hnd hc hu2]
              exact Finset.mem_insert_of_mem h12
            · right; right
              have hu1 : u₁ ∈ c.verts := SearchTree.strictAncestors_subset_verts c v h1c
              rw [SearchTree.strictAncestors_node_child hnd hc hu1]
              exact Finset.mem_insert_of_mem h21

/-- Start time of vertex `v` in `D`: total weight of strict ancestors of `v`. -/
@[expose] def dtStartTime [DecidableEq V] (D : SearchTree V) (w : V → ℕ) (v : V) : ℕ :=
  ∑ u ∈ D.strictAncestors v, w u

theorem dtStartTime_add_weight_le [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    (w : V → ℕ) {v : V} (hv : v ∈ D.verts) :
    dtStartTime D w v + w v ≤ D.natCost w := by
  induction D using SearchTree.ind with
  | h r cs ih =>
    obtain ⟨hrnot, hcsnd, _⟩ := SearchTree.nodupVerts_node_iff.mp hnd
    rw [SearchTree.mem_verts_node_iff] at hv
    rcases hv with rfl | ⟨c, hc, hvc⟩
    · simp [dtStartTime, SearchTree.strictAncestors_node_root, SearchTree.natCost_node]
    · have hrc : r ∉ c.strictAncestors v := fun hr ↦
        hrnot (SearchTree.mem_vertsList_iff.mpr
          ⟨c, hc, SearchTree.strictAncestors_subset_verts c v hr⟩)
      have hst : dtStartTime (.node r cs) w v = w r + dtStartTime c w v := by
        unfold dtStartTime
        rw [SearchTree.strictAncestors_node_child hnd hc hvc, Finset.sum_insert hrc]
      have hic := ih c hc (hcsnd c hc) hvc
      have hcle : c.natCost w ≤ listNatCost w cs := le_listNatCost_of_mem hc
      have hnc : (SearchTree.node r cs).natCost w = w r + listNatCost w cs := by
        rw [SearchTree.natCost_node, listNatCost_eq_foldr]
      omega

theorem dtStartTime_add_le_of_mem [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    (w : V → ℕ) {u v : V} (huv : u ∈ D.strictAncestors v) :
    dtStartTime D w u + w u ≤ dtStartTime D w v := by
  have hsub := SearchTree.strictAncestors_trans hnd huv
  have hnot := SearchTree.not_mem_strictAncestors_self hnd u
  unfold dtStartTime
  calc (∑ x ∈ D.strictAncestors u, w x) + w u
      = ∑ x ∈ insert u (D.strictAncestors u), w x := by rw [Finset.sum_insert hnot]; omega
    _ ≤ ∑ x ∈ D.strictAncestors v, w x := Finset.sum_le_sum_of_subset hsub

theorem mem_strictAncestors_of_dtStartTime_lt [DecidableEq V] {D : SearchTree V}
    (hnd : D.NodupVerts) {w : V → ℕ} (hw : ∀ v, 1 ≤ w v) {x u v : V}
    (hu : u ∈ D.strictAncestors x) (hv : v ∈ insert x (D.strictAncestors x))
    (hlt : dtStartTime D w u < dtStartTime D w v) : u ∈ D.strictAncestors v := by
  rcases Finset.mem_insert.mp hv with rfl | hv'
  · exact hu
  · rcases SearchTree.strictAncestors_trichotomy hnd hu hv' with rfl | huv | hvu
    · exact absurd hlt (lt_irrefl _)
    · exact huv
    · have hge := dtStartTime_add_le_of_mem hnd w hvu
      have := hw v; omega

/-- Slot index of `v` in `D` for slot width `Δ` and `K` slots (`min (startTime / Δ) (K - 1)`). -/
@[expose] def dtSlot [DecidableEq V] (D : SearchTree V) (w : V → ℕ) (K Δ : ℕ) (hK : 1 ≤ K)
    (v : V) : Fin K :=
  ⟨min (dtStartTime D w v / Δ) (K - 1), by omega⟩

theorem dtSlot_val [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts) {w : V → ℕ}
    {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ) (hcost : D.natCost w ≤ W)
    {v : V} (hv : v ∈ D.verts) :
    (dtSlot D w K Δ hK v).1 = dtStartTime D w v / Δ := by
  have hst : dtStartTime D w v ≤ W := le_trans (Nat.le_add_right _ _)
    (le_trans (dtStartTime_add_weight_le hnd w hv) hcost)
  have hdiv : dtStartTime D w v / Δ < K := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
    have : dtStartTime D w v < K * Δ := lt_of_le_of_lt hst hW
    simpa [Nat.mul_comm] using this)
  simp only [dtSlot]
  omega

theorem dtSlot_mul_le_startTime [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    {w : V → ℕ} {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ) (hcost : D.natCost w ≤ W)
    {v : V} (hv : v ∈ D.verts) :
    (dtSlot D w K Δ hK v).1 * Δ ≤ dtStartTime D w v := by
  rw [dtSlot_val hnd hK hΔ hW hcost hv, Nat.mul_comm]
  exact Nat.mul_div_le _ _

theorem dtStartTime_lt_succ_slot [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    {w : V → ℕ} {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ) (hcost : D.natCost w ≤ W)
    {v : V} (hv : v ∈ D.verts) :
    dtStartTime D w v < ((dtSlot D w K Δ hK v).1 + 1) * Δ := by
  rw [dtSlot_val hnd hK hΔ hW hcost hv]
  have hmod := Nat.div_add_mod (dtStartTime D w v) Δ
  have hlt := Nat.mod_lt (dtStartTime D w v) (show 0 < Δ by omega)
  have : (dtStartTime D w v / Δ + 1) * Δ = Δ * (dtStartTime D w v / Δ) + Δ := by ring
  omega

theorem dtSlot_mul_add_weight_le [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    {w : V → ℕ} {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ) (hcost : D.natCost w ≤ W)
    {v : V} (hv : v ∈ D.verts) :
    (dtSlot D w K Δ hK v).1 * Δ + w v ≤ W := by
  have h1 := dtSlot_mul_le_startTime hnd hK hΔ hW hcost hv
  have h2 := dtStartTime_add_weight_le hnd w hv
  omega

theorem dtSlot_le_of_mem [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    {w : V → ℕ} {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ) (hcost : D.natCost w ≤ W)
    {u v : V} (hv : v ∈ D.verts) (huv : u ∈ D.strictAncestors v) :
    (dtSlot D w K Δ hK u).1 ≤ (dtSlot D w K Δ hK v).1 := by
  have hu : u ∈ D.verts := SearchTree.strictAncestors_subset_verts D v huv
  rw [dtSlot_val hnd hK hΔ hW hcost hu, dtSlot_val hnd hK hΔ hW hcost hv]
  have := dtStartTime_add_le_of_mem hnd w huv
  exact Nat.div_le_div_right (by omega)

theorem dtSlot_lt_of_mem_big [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    {w : V → ℕ} {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ) (hcost : D.natCost w ≤ W)
    {u v : V} (hv : v ∈ D.verts) (huv : u ∈ D.strictAncestors v) (hbig : Δ ≤ w u) :
    (dtSlot D w K Δ hK u).1 < (dtSlot D w K Δ hK v).1 := by
  have hu : u ∈ D.verts := SearchTree.strictAncestors_subset_verts D v huv
  rw [dtSlot_val hnd hK hΔ hW hcost hu, dtSlot_val hnd hK hΔ hW hcost hv]
  have h1 := dtStartTime_add_le_of_mem hnd w huv
  have h2 : dtStartTime D w u + Δ ≤ dtStartTime D w v := by omega
  have h3 : (dtStartTime D w u + Δ) / Δ = dtStartTime D w u / Δ + 1 :=
    Nat.add_div_right _ (by omega)
  have h4 := Nat.div_le_div_right (c := Δ) h2
  omega

theorem mem_strictAncestors_of_slot_lt [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    {w : V → ℕ} (hw : ∀ v, 1 ≤ w v) {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ)
    (hcost : D.natCost w ≤ W) {x u v : V} (hx : x ∈ D.verts)
    (hu : u ∈ D.strictAncestors x) (hv : v ∈ insert x (D.strictAncestors x))
    (hlt : (dtSlot D w K Δ hK u).1 < (dtSlot D w K Δ hK v).1) : u ∈ D.strictAncestors v := by
  have huV : u ∈ D.verts := SearchTree.strictAncestors_subset_verts D x hu
  have hvV : v ∈ D.verts := by
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact hx
    · exact SearchTree.strictAncestors_subset_verts D x hv'
  have h1 := dtStartTime_lt_succ_slot hnd hK hΔ hW hcost huV
  have h2 := dtSlot_mul_le_startTime hnd hK hΔ hW hcost hvV
  have hmul : ((dtSlot D w K Δ hK u).1 + 1) * Δ ≤ (dtSlot D w K Δ hK v).1 * Δ :=
    Nat.mul_le_mul_right Δ hlt
  exact mem_strictAncestors_of_dtStartTime_lt hnd hw hu hv (by omega)

theorem mem_strictAncestors_of_slot_le_big [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    {w : V → ℕ} {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ) (hcost : D.natCost w ≤ W)
    {x u v : V} (hu : u ∈ D.strictAncestors x) (hv : v ∈ D.strictAncestors x)
    (huv : u ≠ v) (hbig : Δ ≤ w v)
    (hle : (dtSlot D w K Δ hK u).1 ≤ (dtSlot D w K Δ hK v).1) : u ∈ D.strictAncestors v := by
  rcases SearchTree.strictAncestors_trichotomy hnd hu hv with rfl | h1 | h2
  · exact absurd rfl huv
  · exact h1
  · have huV : u ∈ D.verts := SearchTree.strictAncestors_subset_verts D x hu
    have hlt := dtSlot_lt_of_mem_big hnd hK hΔ hW hcost huV h2 hbig
    omega

/-- Small-vertex weight sum of `A` in slot `r`. -/
@[expose] def dtSmall [DecidableEq V] (D : SearchTree V) (w : V → ℕ) (K Δ : ℕ) (hK : 1 ≤ K)
    (A : Finset V) (r : Fin K) : ℕ :=
  ∑ u ∈ A.filter (fun u ↦ w u < Δ ∧ dtSlot D w K Δ hK u = r), w u

theorem dtSmall_eq_sum [DecidableEq V] (D : SearchTree V) (w : V → ℕ) (K Δ : ℕ) (hK : 1 ≤ K)
    (A : Finset V) (r : Fin K) :
    dtSmall D w K Δ hK A r =
      ∑ u ∈ A.filter (fun u ↦ w u < Δ ∧ dtSlot D w K Δ hK u = r), w u := rfl

/-- Big-vertex weight sum of `A` in slot `r`. -/
@[expose] def dtBig [DecidableEq V] (D : SearchTree V) (w : V → ℕ) (K Δ : ℕ) (hK : 1 ≤ K)
    (A : Finset V) (r : Fin K) : ℕ :=
  ∑ u ∈ A.filter (fun u ↦ Δ ≤ w u ∧ dtSlot D w K Δ hK u = r), w u

theorem dtBig_eq_sum [DecidableEq V] (D : SearchTree V) (w : V → ℕ) (K Δ : ℕ) (hK : 1 ≤ K)
    (A : Finset V) (r : Fin K) :
    dtBig D w K Δ hK A r =
      ∑ u ∈ A.filter (fun u ↦ Δ ≤ w u ∧ dtSlot D w K Δ hK u = r), w u := rfl

theorem dtSmall_mono [DecidableEq V] (D : SearchTree V) (w : V → ℕ) (K Δ : ℕ) (hK : 1 ≤ K)
    {A B : Finset V} (hsub : A ⊆ B) (r : Fin K) :
    dtSmall D w K Δ hK A r ≤ dtSmall D w K Δ hK B r :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ hsub)

theorem dtBig_mono [DecidableEq V] (D : SearchTree V) (w : V → ℕ) (K Δ : ℕ) (hK : 1 ≤ K)
    {A B : Finset V} (hsub : A ⊆ B) (r : Fin K) :
    dtBig D w K Δ hK A r ≤ dtBig D w K Δ hK B r :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ hsub)

theorem dtSmall_union [DecidableEq V] (D : SearchTree V) (w : V → ℕ) (K Δ : ℕ) (hK : 1 ≤ K)
    {A B : Finset V} (hd : Disjoint A B) (r : Fin K) :
    dtSmall D w K Δ hK (A ∪ B) r = dtSmall D w K Δ hK A r + dtSmall D w K Δ hK B r := by
  unfold dtSmall
  rw [Finset.filter_union, Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hd)]

theorem dtBig_union [DecidableEq V] (D : SearchTree V) (w : V → ℕ) (K Δ : ℕ) (hK : 1 ≤ K)
    {A B : Finset V} (hd : Disjoint A B) (r : Fin K) :
    dtBig D w K Δ hK (A ∪ B) r = dtBig D w K Δ hK A r + dtBig D w K Δ hK B r := by
  unfold dtBig
  rw [Finset.filter_union, Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hd)]

theorem dtSmall_empty [DecidableEq V] (D : SearchTree V) (w : V → ℕ) (K Δ : ℕ) (hK : 1 ≤ K)
    (r : Fin K) : dtSmall D w K Δ hK ∅ r = 0 := by simp [dtSmall]

theorem dtBig_empty [DecidableEq V] (D : SearchTree V) (w : V → ℕ) (K Δ : ℕ) (hK : 1 ≤ K)
    (r : Fin K) : dtBig D w K Δ hK ∅ r = 0 := by simp [dtBig]

theorem dtSmall_singleton [DecidableEq V] (D : SearchTree V) (w : V → ℕ) (K Δ : ℕ) (hK : 1 ≤ K)
    (u : V) (r : Fin K) :
    dtSmall D w K Δ hK {u} r = if w u < Δ ∧ dtSlot D w K Δ hK u = r then w u else 0 := by
  unfold dtSmall
  rw [Finset.filter_singleton]
  split_ifs <;> simp

theorem dtBig_singleton [DecidableEq V] (D : SearchTree V) (w : V → ℕ) (K Δ : ℕ) (hK : 1 ≤ K)
    (u : V) (r : Fin K) :
    dtBig D w K Δ hK {u} r = if Δ ≤ w u ∧ dtSlot D w K Δ hK u = r then w u else 0 := by
  unfold dtBig
  rw [Finset.filter_singleton]
  split_ifs <;> simp

theorem dtSmall_add_dtBig [DecidableEq V] (D : SearchTree V) (w : V → ℕ) (K Δ : ℕ) (hK : 1 ≤ K)
    (A : Finset V) (r : Fin K) :
    dtSmall D w K Δ hK A r + dtBig D w K Δ hK A r =
      ∑ u ∈ A.filter (fun u ↦ dtSlot D w K Δ hK u = r), w u := by
  unfold dtSmall dtBig
  rw [← Finset.sum_union]
  · congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h1, _, h3⟩ | ⟨h1, _, h3⟩) <;> exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩
      by_cases hlt : w u < Δ
      · exact Or.inl ⟨h1, hlt, h2⟩
      · exact Or.inr ⟨h1, not_lt.mp hlt, h2⟩
  · rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega

/-- At most one big vertex in `D.strictAncestors x` can fall into any given slot `r`. -/
theorem dtBig_atMostOne [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    {w : V → ℕ} {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ) (hcost : D.natCost w ≤ W)
    {x u₁ u₂ : V} (h1 : u₁ ∈ D.strictAncestors x) (h2 : u₂ ∈ D.strictAncestors x)
    (hb1 : Δ ≤ w u₁) (hb2 : Δ ≤ w u₂)
    (hslot : dtSlot D w K Δ hK u₁ = dtSlot D w K Δ hK u₂) : u₁ = u₂ := by
  rcases SearchTree.strictAncestors_trichotomy hnd h1 h2 with rfl | h12 | h21
  · rfl
  · have hu2 : u₂ ∈ D.verts := SearchTree.strictAncestors_subset_verts D x h2
    have hlt := dtSlot_lt_of_mem_big hnd hK hΔ hW hcost hu2 h12 hb1
    rw [hslot] at hlt; exact absurd hlt (lt_irrefl _)
  · have hu1 : u₁ ∈ D.verts := SearchTree.strictAncestors_subset_verts D x h1
    have hlt := dtSlot_lt_of_mem_big hnd hK hΔ hW hcost hu1 h21 hb2
    rw [hslot] at hlt; exact absurd hlt (lt_irrefl _)

theorem dtBig_disjoint_zero [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    {w : V → ℕ} {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ) (hcost : D.natCost w ≤ W)
    {x : V} {A B : Finset V} (hA : A ⊆ D.strictAncestors x) (hB : B ⊆ D.strictAncestors x)
    (hdisj : Disjoint A B) (r : Fin K) :
    dtBig D w K Δ hK A r = 0 ∨ dtBig D w K Δ hK B r = 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hne1 : (A.filter (fun u ↦ Δ ≤ w u ∧ dtSlot D w K Δ hK u = r)).Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    exact h1 (by simp [dtBig, he])
  have hne2 : (B.filter (fun u ↦ Δ ≤ w u ∧ dtSlot D w K Δ hK u = r)).Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    exact h2 (by simp [dtBig, he])
  obtain ⟨u₁, hu₁⟩ := hne1
  obtain ⟨u₂, hu₂⟩ := hne2
  simp only [Finset.mem_filter] at hu₁ hu₂
  have heq := dtBig_atMostOne hnd hK hΔ hW hcost (hA hu₁.1) (hB hu₂.1) hu₁.2.1 hu₂.2.1
    (hu₁.2.2.trans hu₂.2.2.symm)
  subst heq
  exact Finset.disjoint_left.mp hdisj hu₁.1 hu₂.1

theorem dtBig_le_W [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    {w : V → ℕ} {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ) (hcost : D.natCost w ≤ W)
    {x : V} {A : Finset V} (hA : A ⊆ D.strictAncestors x) (r : Fin K) :
    dtBig D w K Δ hK A r ≤ W := by
  set F := A.filter (fun u ↦ Δ ≤ w u ∧ dtSlot D w K Δ hK u = r)
  by_cases hne : F.Nonempty
  · obtain ⟨u, hu⟩ := hne
    have hFeq : F = {u} := by
      ext v
      simp only [Finset.mem_singleton]
      constructor
      · intro hv
        have hu' := Finset.mem_filter.mp hu
        have hv' := Finset.mem_filter.mp hv
        exact dtBig_atMostOne hnd hK hΔ hW hcost (hA hv'.1) (hA hu'.1) hv'.2.1 hu'.2.1
          (hv'.2.2.trans hu'.2.2.symm)
      · rintro rfl; exact hu
    have huV : u ∈ D.verts :=
      SearchTree.strictAncestors_subset_verts D x (hA (Finset.mem_filter.mp hu).1)
    have hle := dtStartTime_add_weight_le hnd w huV
    have : dtBig D w K Δ hK A r = w u := by unfold dtBig; change ∑ v ∈ F, w v = w u; simp [hFeq]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : dtBig D w K Δ hK A r = 0 := by unfold dtBig; change ∑ v ∈ F, w v = 0; simp [hne]
    omega

/-- Small-vertex weight sum in any single slot `r` on `A ⊆ D.strictAncestors x` is `< 2 * Δ`. -/
theorem dtSmall_lt_two_mul [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    {w : V → ℕ} (hw : ∀ v, 1 ≤ w v) {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ)
    (hcost : D.natCost w ≤ W) {x : V} {A : Finset V} (hA : A ⊆ D.strictAncestors x) (r : Fin K) :
    dtSmall D w K Δ hK A r < 2 * Δ := by
  set F := A.filter (fun u ↦ w u < Δ ∧ dtSlot D w K Δ hK u = r)
  by_cases hne : F.Nonempty
  · obtain ⟨umax, humax, hmax⟩ := Finset.exists_max_image F (dtStartTime D w) hne
    obtain ⟨umin, humin, hmin⟩ := Finset.exists_min_image F (dtStartTime D w) hne
    have humaxF := Finset.mem_filter.mp humax
    have huminF := Finset.mem_filter.mp humin
    have hsub : F.erase umax ⊆ D.strictAncestors umax := by
      intro u hu
      obtain ⟨hne_u, huF⟩ := Finset.mem_erase.mp hu
      have huA := hA (Finset.mem_filter.mp huF).1
      rcases SearchTree.strictAncestors_trichotomy hnd huA (hA humaxF.1) with rfl | h1 | h2
      · exact absurd rfl hne_u
      · exact h1
      · have hle := dtStartTime_add_le_of_mem hnd w h2
        have hle2 := hmax u huF
        have := hw umax; omega
    have hdisj : Disjoint (D.strictAncestors umin) (F.erase umax) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have hle1 := dtStartTime_add_le_of_mem hnd w hu1
      have hle2 := hmin u (Finset.mem_of_mem_erase hu2)
      have := hw u; omega
    have hmin_sub : D.strictAncestors umin ⊆ D.strictAncestors umax := by
      by_cases heq : umin = umax
      · rw [heq]
      · have h1 := hsub (Finset.mem_erase.mpr ⟨heq, humin⟩)
        exact fun z hz ↦ SearchTree.strictAncestors_trans hnd h1 (Finset.mem_insert_of_mem hz)
    have hsum_le : dtStartTime D w umin + ∑ u ∈ F.erase umax, w u ≤ dtStartTime D w umax := by
      unfold dtStartTime
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset (Finset.union_subset hmin_sub hsub)
    have hminV : umin ∈ D.verts := SearchTree.strictAncestors_subset_verts D x (hA huminF.1)
    have hmaxV : umax ∈ D.verts := SearchTree.strictAncestors_subset_verts D x (hA humaxF.1)
    have hlo : r.1 * Δ ≤ dtStartTime D w umin := by
      have := dtSlot_mul_le_startTime hnd hK hΔ hW hcost hminV
      rwa [huminF.2.2] at this
    have hhi : dtStartTime D w umax < (r.1 + 1) * Δ := by
      have := dtStartTime_lt_succ_slot hnd hK hΔ hW hcost hmaxV
      rwa [humaxF.2.2] at this
    have htot : dtSmall D w K Δ hK A r = w umax + ∑ u ∈ F.erase umax, w u := by
      unfold dtSmall; change ∑ u ∈ F, w u = _; rw [← Finset.add_sum_erase F w humax]
    have hmul : (r.1 + 1) * Δ = r.1 * Δ + Δ := by ring
    have hwu := humaxF.2.1
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : dtSmall D w K Δ hK A r = 0 := by unfold dtSmall; change ∑ u ∈ F, w u = 0; simp [hne]
    omega

/-- **General Prefix-Sum Bound (`dtPrefix_sum_lt`)**:
For any `v ∈ D.verts` in slot `r` and any `B ⊆ D.strictAncestors v` whose elements all have
`r₀ ≤ (dtSlot u).1` (with `r₀ ≤ r.1`), we have `∑ u ∈ B, w u < (r.1 - r₀ + 1) * Δ`. -/
theorem dtPrefix_sum_lt [DecidableEq V] {D : SearchTree V} (hnd : D.NodupVerts)
    {w : V → ℕ} (hw : ∀ v, 1 ≤ w v) {K W Δ : ℕ} (hK : 1 ≤ K) (hΔ : 1 ≤ Δ) (hW : W < K * Δ)
    (hcost : D.natCost w ≤ W) {v : V} (hv : v ∈ D.verts) {r₀ : ℕ}
    (hr₀ : r₀ ≤ (dtSlot D w K Δ hK v).1) {B : Finset V} (hB : B ⊆ D.strictAncestors v)
    (hlo : ∀ u ∈ B, r₀ ≤ (dtSlot D w K Δ hK u).1) :
    ∑ u ∈ B, w u < ((dtSlot D w K Δ hK v).1 - r₀ + 1) * Δ := by
  by_cases hne : B.Nonempty
  · obtain ⟨umin, humin, hmin⟩ := Finset.exists_min_image B (dtStartTime D w) hne
    have hdisj : Disjoint (D.strictAncestors umin) B := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have hle1 := dtStartTime_add_le_of_mem hnd w hu1
      have hle2 := hmin u hu2
      have := hw u; omega
    have hmin_sub : D.strictAncestors umin ⊆ D.strictAncestors v :=
      fun z hz ↦ SearchTree.strictAncestors_trans hnd (hB humin) (Finset.mem_insert_of_mem hz)
    have hsum_le : dtStartTime D w umin + ∑ u ∈ B, w u ≤ dtStartTime D w v := by
      unfold dtStartTime
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset (Finset.union_subset hmin_sub hB)
    have hminV : umin ∈ D.verts := SearchTree.strictAncestors_subset_verts D v (hB humin)
    have h1 : r₀ * Δ ≤ dtStartTime D w umin := le_trans
      (Nat.mul_le_mul_right Δ (hlo umin humin)) (dtSlot_mul_le_startTime hnd hK hΔ hW hcost hminV)
    have h2 := dtStartTime_lt_succ_slot hnd hK hΔ hW hcost hv
    have hmul : r₀ * Δ + ((dtSlot D w K Δ hK v).1 - r₀ + 1) * Δ =
        ((dtSlot D w K Δ hK v).1 + 1) * Δ := by
      rw [← add_mul]; congr 1; omega
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty]
    exact Nat.mul_pos (by omega) (by omega)

/-- Sum of `dtSmall A j + dtBig A j` over `j ∈ [r₀, r)` equals the sum over filtered elements
of `A`. -/
theorem sum_dtSmall_add_dtBig [DecidableEq V] (D : SearchTree V) (w : V → ℕ) (K Δ : ℕ)
    (hK : 1 ≤ K) (A : Finset V) (r₀ r : ℕ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ r₀ ≤ j.1 ∧ j.1 < r),
      (dtSmall D w K Δ hK A j + dtBig D w K Δ hK A j)) =
      ∑ u ∈ A.filter (fun u ↦ r₀ ≤ (dtSlot D w K Δ hK u).1 ∧ (dtSlot D w K Δ hK u).1 < r),
        w u := by
  simp_rw [dtSmall_add_dtBig]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, ⟨hj1, hj2⟩, huA, rfl⟩; exact ⟨huA, hj1, hj2⟩
    · rintro ⟨huA, h1, h2⟩; exact ⟨dtSlot D w K Δ hK u, ⟨h1, h2⟩, huA, rfl⟩
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- Every unique tree path `treePathVerts T hT a b` induces a connected subtree set. -/
theorem isSubtreeSet_treePathVerts [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    (a b : V) : IsSubtreeSet T (treePathVerts T hT a b) := by
  set P := treePathVerts T hT a b
  have haP : a ∈ P := left_mem_treePathVerts hT a b
  have hreach : ∀ x (hx : x ∈ P), (T.induce (P : Set V)).Reachable ⟨a, haP⟩ ⟨x, hx⟩ := by
    intro x hx
    have hx_sup : x ∈ (hT.uniquePath a b).support := (mem_treePathVerts_iff hT).mp hx
    let w := (hT.uniquePath a b).takeUntil x hx_sup
    have hw_sub : ∀ z ∈ w.support, z ∈ P := fun z hz ↦
      (mem_treePathVerts_iff hT).mpr (Walk.support_takeUntil_subset_support _ hx_sup hz)
    have haux : ∀ {u v : V} (p : T.Walk u v) (hp : ∀ z ∈ p.support, z ∈ P),
        (T.induce (P : Set V)).Reachable ⟨u, hp u (Walk.start_mem_support p)⟩
          ⟨v, hp v (Walk.end_mem_support p)⟩ := by
      intro u v p
      induction p with
      | nil => intro _; exact Reachable.refl _
      | @cons u' v' w' hadj rest ih =>
        intro hp
        have hstep : (T.induce (P : Set V)).Adj ⟨u', hp u' (by simp)⟩ ⟨v', hp v' (by simp)⟩ := hadj
        exact (Adj.reachable hstep).trans (ih fun z hz ↦ hp z (by simp [hz]))
    exact haux w hw_sub
  have : Nonempty (P : Set V) := ⟨⟨a, haP⟩⟩
  refine isSubtreeSet_iff.mpr ⟨⟨a, haP⟩, Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦
    (hreach x hx).symm.trans (hreach y hy)⟩

/-- **Earliest Vertex on Any Connected Subtree Set (`exists_subtree_earliest`)**:
In any valid decision tree `D` for `T[S]`, any nonempty subtree set `U ⊆ S` has a unique vertex
`v ∈ U` that is a strict ancestor of every other vertex of `U` in `D`. -/
theorem exists_subtree_earliest [DecidableEq V] {T : SimpleGraph V} {S U : Finset V}
    {D : SearchTree V} (hD : IsDecisionTree T S D) (hU : IsSubtreeSet T U) (hUS : U ⊆ S) :
    ∃ v ∈ U, ∀ x ∈ U, x ≠ v → v ∈ D.strictAncestors x := by
  induction D using SearchTree.ind generalizing S with
  | h q cs ih =>
    have hnd := hD.nodupVerts
    obtain ⟨_, hcs, _, hcov⟩ := isDecisionTree_node_iff.mp hD
    obtain ⟨⟨u₀, hu₀⟩, hUconn⟩ := isSubtreeSet_iff.mp hU
    by_cases hqU : q ∈ U
    · refine ⟨q, hqU, fun x hx hxq ↦ ?_⟩
      have hxE : x ∈ S.erase q := Finset.mem_erase.mpr ⟨hxq, hUS hx⟩
      obtain ⟨c, hc, hcEq⟩ := hcov _ (mem_compSets_iff.mpr ⟨x, hxE, rfl⟩)
      have hxc : x ∈ c.verts := hcEq ▸ mem_compOf_self hxE
      rw [SearchTree.strictAncestors_node_child hnd hc hxc]
      exact Finset.mem_insert_self _ _
    · have hUE : U ⊆ S.erase q := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hqU (h ▸ hx), hUS hx⟩
      have hUcomp : U ⊆ compOf T (S.erase q) u₀ := by
        intro x hx
        rw [mem_compOf_iff]
        refine ⟨hUE hu₀, hUE hx, ?_⟩
        obtain ⟨w⟩ := hUconn.preconnected ⟨u₀, hu₀⟩ ⟨x, hx⟩
        exact ⟨w.map (⟨fun p ↦ ⟨p.1, hUE p.2⟩, fun h ↦ h⟩ :
          T.induce (U : Set V) →g T.induce ((S.erase q : Finset V) : Set V))⟩
      obtain ⟨c, hc, hcEq⟩ := hcov _ (mem_compSets_iff.mpr ⟨u₀, hUE hu₀, rfl⟩)
      have hUc : U ⊆ c.verts := hcEq ▸ hUcomp
      obtain ⟨v, hvU, hvall⟩ := ih c hc (hcs c hc).2 hUc
      refine ⟨v, hvU, fun x hx hxv ↦ ?_⟩
      rw [SearchTree.strictAncestors_node_child hnd hc (hUc hx)]
      exact Finset.mem_insert_of_mem (hvall x hx hxv)

/-- **Path-Split Existence (`exists_path_split`)**:
For any `a b ∈ S` in a tree `T`, the unique path `P = treePathVerts T hT a b` has a unique
earliest vertex `v ∈ P` in `D`, and `v` separates `a` and `b` in `D`: every `u ∈ S \ {v}` lies
in `D.strictAncestors a ∩ D.strictAncestors b` iff `u ∈ D.strictAncestors v`. -/
theorem exists_path_split [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree) {S : Finset V}
    (hS : IsSubtreeSet T S) {D : SearchTree V} (hD : IsDecisionTree T S D)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ v ∈ treePathVerts T hT a b,
      (∀ x ∈ treePathVerts T hT a b, x ≠ v → v ∈ D.strictAncestors x) ∧
      (∀ u, u ≠ v →
        (u ∈ D.strictAncestors a ∧ u ∈ D.strictAncestors b ↔ u ∈ D.strictAncestors v)) := by
  have hPsub : treePathVerts T hT a b ⊆ S := treePathVerts_subset_of_isSubtreeSet hT hS ha hb
  have hPtree : IsSubtreeSet T (treePathVerts T hT a b) := isSubtreeSet_treePathVerts hT a b
  obtain ⟨v, hvP, hvall⟩ := exists_subtree_earliest hD hPtree hPsub
  refine ⟨v, hvP, hvall, ?_⟩
  have hinter : ∀ (D' : SearchTree V) (S' : Finset V),
      IsDecisionTree T S' D' → IsSubtreeSet T S' → a ∈ S' → b ∈ S' →
      v ∈ treePathVerts T hT a b →
      (∀ x ∈ treePathVerts T hT a b, x ≠ v → v ∈ D'.strictAncestors x) →
      ∀ u, u ≠ v →
        (u ∈ D'.strictAncestors a ∧ u ∈ D'.strictAncestors b ↔ u ∈ D'.strictAncestors v) := by
    intro D'
    induction D' using SearchTree.ind with
    | h q cs ih =>
      intro S' hD' hS' ha' hb' hvP' hvall' u huv
      have hnd' := hD'.nodupVerts
      obtain ⟨_, hcs, _, hcov⟩ := isDecisionTree_node_iff.mp hD'
      have hPsub' := treePathVerts_subset_of_isSubtreeSet hT hS' ha' hb'
      by_cases hqP : q ∈ treePathVerts T hT a b
      · have hqv : q = v := by
          by_contra hne
          have := hvall' q hqP hne
          rw [SearchTree.strictAncestors_node_root] at this
          simp at this
        subst hqv
        rw [SearchTree.strictAncestors_node_root]
        simp only [Finset.notMem_empty, iff_false, not_and]
        intro hua hub
        by_cases hqa : q = a
        · subst hqa; rw [SearchTree.strictAncestors_node_root] at hua; simp at hua
        by_cases hqb : q = b
        · subst hqb; rw [SearchTree.strictAncestors_node_root] at hub; simp at hub
        have haE : a ∈ S'.erase q := Finset.mem_erase.mpr ⟨Ne.symm hqa, ha'⟩
        have hbE : b ∈ S'.erase q := Finset.mem_erase.mpr ⟨Ne.symm hqb, hb'⟩
        obtain ⟨ca, hca, hcaEq⟩ := hcov _ (mem_compSets_iff.mpr ⟨a, haE, rfl⟩)
        obtain ⟨cb, hcb, hcbEq⟩ := hcov _ (mem_compSets_iff.mpr ⟨b, hbE, rfl⟩)
        have haca : a ∈ ca.verts := hcaEq ▸ mem_compOf_self haE
        have hbcb : b ∈ cb.verts := hcbEq ▸ mem_compOf_self hbE
        rw [SearchTree.strictAncestors_node_child hnd' hca haca] at hua
        rw [SearchTree.strictAncestors_node_child hnd' hcb hbcb] at hub
        have hua' : u ∈ ca.strictAncestors a := (Finset.mem_insert.mp hua).resolve_left huv
        have hub' : u ∈ cb.strictAncestors b := (Finset.mem_insert.mp hub).resolve_left huv
        have hu_ca : u ∈ ca.verts := SearchTree.strictAncestors_subset_verts ca a hua'
        have hu_cb : u ∈ cb.verts := SearchTree.strictAncestors_subset_verts cb b hub'
        have hcomp_eq : compOf T (S'.erase q) a = compOf T (S'.erase q) b :=
          (compOf_eq_of_mem (hcaEq ▸ hu_ca)).symm.trans (compOf_eq_of_mem (hcbEq ▸ hu_cb))
        have hba_comp : b ∈ compOf T (S'.erase q) a := hcomp_eq ▸ mem_compOf_self hbE
        have hKtree : IsSubtreeSet T (compOf T (S'.erase q) a) :=
          isSubtreeSet_of_mem_compSets (mem_compSets_iff.mpr ⟨a, haE, rfl⟩)
        have hP_in := treePathVerts_subset_of_isSubtreeSet hT hKtree (mem_compOf_self haE) hba_comp
        have hq_in : q ∈ S'.erase q :=
          subset_of_mem_compSets (mem_compSets_iff.mpr ⟨a, haE, rfl⟩) (hP_in hqP)
        exact (Finset.mem_erase.mp hq_in).1 rfl
      · have hPE : treePathVerts T hT a b ⊆ S'.erase q := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hqP (h ▸ hx), hPsub' hx⟩
        have hPcomp : treePathVerts T hT a b ⊆ compOf T (S'.erase q) a := by
          intro x hx
          rw [mem_compOf_iff]
          refine ⟨hPE (left_mem_treePathVerts hT a b), hPE hx, ?_⟩
          obtain ⟨w⟩ := (isSubtreeSet_iff.mp hPtree).2.preconnected
            ⟨a, left_mem_treePathVerts hT a b⟩ ⟨x, hx⟩
          exact ⟨w.map (⟨fun p ↦ ⟨p.1, hPE p.2⟩, fun h ↦ h⟩ :
            T.induce ((treePathVerts T hT a b : Finset V) : Set V) →g
              T.induce ((S'.erase q : Finset V) : Set V))⟩
        obtain ⟨c, hc, hcEq⟩ := hcov _ (mem_compSets_iff.mpr
          ⟨a, hPE (left_mem_treePathVerts hT a b), rfl⟩)
        have hPc : treePathVerts T hT a b ⊆ c.verts := hcEq ▸ hPcomp
        have hac : a ∈ c.verts := hPc (left_mem_treePathVerts hT a b)
        have hbc : b ∈ c.verts := hPc (right_mem_treePathVerts hT a b)
        have hvc : v ∈ c.verts := hPc hvP'
        rw [SearchTree.strictAncestors_node_child hnd' hc hac,
            SearchTree.strictAncestors_node_child hnd' hc hbc,
            SearchTree.strictAncestors_node_child hnd' hc hvc]
        by_cases huq : u = q
        · subst huq; simp
        · simp only [Finset.mem_insert, huq, false_or]
          have hcv_all : ∀ x ∈ treePathVerts T hT a b, x ≠ v → v ∈ c.strictAncestors x := by
            intro x hx hxv
            have h1 := hvall' x hx hxv
            rw [SearchTree.strictAncestors_node_child hnd' hc (hPc hx)] at h1
            have hvq : v ≠ q := fun h ↦ hqP (h ▸ hvP')
            exact (Finset.mem_insert.mp h1).resolve_left hvq
          exact ih c hc c.verts (hcs c hc).2 (isSubtreeSet_of_mem_compSets (hcs c hc).1)
            hac hbc hvP' hcv_all u huv
  exact hinter D S hD hS ha hb hvP hvall

/-- **Separation Lemma (`mem_strictAncestors_of_avoid`)**:
If `v ∈ P(a, b)` is the earliest vertex of `P(a, b)` in `D`, and `u ∈ S` satisfies
`v ∉ treePathVerts T hT u b`, then `u ∈ D.strictAncestors a ↔ u ∈ D.strictAncestors v`! -/
theorem mem_strictAncestors_of_avoid [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {D : SearchTree V} (hD : IsDecisionTree T S D)
    {a b v u : V} (ha : a ∈ S) (hb : b ∈ S) (hu : u ∈ S)
    (hvP : v ∈ treePathVerts T hT a b)
    (hvall : ∀ x ∈ treePathVerts T hT a b, x ≠ v → v ∈ D.strictAncestors x)
    (havoid : v ∉ treePathVerts T hT u b) :
    u ∈ D.strictAncestors a ↔ u ∈ D.strictAncestors v := by
  have hnd := hD.nodupVerts
  constructor
  · intro hua
    have hmain : ∀ (D' : SearchTree V) (S' : Finset V),
        IsDecisionTree T S' D' → IsSubtreeSet T S' → a ∈ S' → b ∈ S' → u ∈ S' →
        (∀ x ∈ treePathVerts T hT a b, x ≠ v → v ∈ D'.strictAncestors x) →
        u ∈ D'.strictAncestors a → u ∈ D'.strictAncestors v := by
      intro D'
      induction D' using SearchTree.ind with
      | h q cs ih =>
        intro S' hD' hS' ha' hb' hu' hvall' hua'
        have hnd' := hD'.nodupVerts
        obtain ⟨_, hcs, _, hcov⟩ := isDecisionTree_node_iff.mp hD'
        have hPsub' := treePathVerts_subset_of_isSubtreeSet hT hS' ha' hb'
        have hPub_sub' := treePathVerts_subset_of_isSubtreeSet hT hS' hu' hb'
        have huv : u ≠ v := fun h ↦ havoid (h ▸ left_mem_treePathVerts hT u b)
        by_cases hqP : q ∈ treePathVerts T hT a b
        · have hqv : q = v := by
            by_contra hne
            have := hvall' q hqP hne
            rw [SearchTree.strictAncestors_node_root] at this
            simp at this
          subst hqv
          by_cases hqa : q = a
          · subst hqa; rw [SearchTree.strictAncestors_node_root] at hua'; simp at hua'
          have hqb : q ≠ b := fun h ↦ havoid (h ▸ right_mem_treePathVerts hT u b)
          have haE : a ∈ S'.erase q := Finset.mem_erase.mpr ⟨Ne.symm hqa, ha'⟩
          obtain ⟨ca, hca, hcaEq⟩ := hcov _ (mem_compSets_iff.mpr ⟨a, haE, rfl⟩)
          have haca : a ∈ ca.verts := hcaEq ▸ mem_compOf_self haE
          rw [SearchTree.strictAncestors_node_child hnd' hca haca] at hua'
          have hua'' : u ∈ ca.strictAncestors a := (Finset.mem_insert.mp hua').resolve_left huv
          have huca : u ∈ ca.verts := SearchTree.strictAncestors_subset_verts ca a hua''
          have hPubE : treePathVerts T hT u b ⊆ S'.erase q := fun x hx ↦
            Finset.mem_erase.mpr ⟨fun h ↦ havoid (h ▸ hx), hPub_sub' hx⟩
          have hPub_tree := isSubtreeSet_treePathVerts hT u b
          have hbu_comp : b ∈ compOf T (S'.erase q) u := by
            rw [mem_compOf_iff]
            refine ⟨hPubE (left_mem_treePathVerts hT u b),
              hPubE (right_mem_treePathVerts hT u b), ?_⟩
            obtain ⟨w⟩ := (isSubtreeSet_iff.mp hPub_tree).2.preconnected
              ⟨u, left_mem_treePathVerts hT u b⟩ ⟨b, right_mem_treePathVerts hT u b⟩
            exact ⟨w.map (⟨fun p ↦ ⟨p.1, hPubE p.2⟩, fun h ↦ h⟩ :
              T.induce ((treePathVerts T hT u b : Finset V) : Set V) →g
                T.induce ((S'.erase q : Finset V) : Set V))⟩
          have hcomp_eq : compOf T (S'.erase q) a = compOf T (S'.erase q) u :=
            (compOf_eq_of_mem (hcaEq ▸ huca)).symm
          have hb_ca : b ∈ ca.verts := hcaEq ▸ (hcomp_eq ▸ hbu_comp)
          have hca_tree := isSubtreeSet_of_mem_compSets (hcs ca hca).1
          have hq_ca : q ∈ ca.verts :=
            treePathVerts_subset_of_isSubtreeSet hT hca_tree haca hb_ca hqP
          exact absurd rfl (Finset.mem_erase.mp (subset_of_mem_compSets (hcs ca hca).1 hq_ca)).1
        · have hPE : treePathVerts T hT a b ⊆ S'.erase q := fun x hx ↦
            Finset.mem_erase.mpr ⟨fun h ↦ hqP (h ▸ hx), hPsub' hx⟩
          have hPtree := isSubtreeSet_treePathVerts hT a b
          have hPcomp : treePathVerts T hT a b ⊆ compOf T (S'.erase q) a := by
            intro x hx
            rw [mem_compOf_iff]
            refine ⟨hPE (left_mem_treePathVerts hT a b), hPE hx, ?_⟩
            obtain ⟨w⟩ := (isSubtreeSet_iff.mp hPtree).2.preconnected
              ⟨a, left_mem_treePathVerts hT a b⟩ ⟨x, hx⟩
            exact ⟨w.map (⟨fun p ↦ ⟨p.1, hPE p.2⟩, fun h ↦ h⟩ :
              T.induce ((treePathVerts T hT a b : Finset V) : Set V) →g
                T.induce ((S'.erase q : Finset V) : Set V))⟩
          obtain ⟨c, hc, hcEq⟩ := hcov _ (mem_compSets_iff.mpr
            ⟨a, hPE (left_mem_treePathVerts hT a b), rfl⟩)
          have hPc : treePathVerts T hT a b ⊆ c.verts := hcEq ▸ hPcomp
          have hac : a ∈ c.verts := hPc (left_mem_treePathVerts hT a b)
          have hbc : b ∈ c.verts := hPc (right_mem_treePathVerts hT a b)
          have hvc : v ∈ c.verts := hPc hvP
          rw [SearchTree.strictAncestors_node_child hnd' hc hvc]
          by_cases huq : u = q
          · subst huq; exact Finset.mem_insert_self _ _
          · rw [SearchTree.strictAncestors_node_child hnd' hc hac] at hua'
            have huac : u ∈ c.strictAncestors a := (Finset.mem_insert.mp hua').resolve_left huq
            have huc : u ∈ c.verts := SearchTree.strictAncestors_subset_verts c a huac
            have hcv_all : ∀ x ∈ treePathVerts T hT a b, x ≠ v → v ∈ c.strictAncestors x := by
              intro x hx hxv
              have h1 := hvall' x hx hxv
              rw [SearchTree.strictAncestors_node_child hnd' hc (hPc hx)] at h1
              exact (Finset.mem_insert.mp h1).resolve_left (fun h ↦ hqP (h ▸ hvP))
            exact Finset.mem_insert_of_mem (ih c hc c.verts (hcs c hc).2
              (isSubtreeSet_of_mem_compSets (hcs c hc).1) hac hbc huc hcv_all huac)
    exact hmain D S hD hS ha hb hu hvall hua
  · intro huv
    by_cases hva : v = a
    · rwa [← hva]
    · exact SearchTree.strictAncestors_trans hnd (hvall a (left_mem_treePathVerts hT a b)
        (Ne.symm hva)) (Finset.mem_insert_of_mem huv)

/-- In a tree `T`, if two adjacent vertices `T.Adj a u` both lie in `S`, one is a strict ancestor
of the other in any valid decision tree `D` for `T[S]`. -/
theorem adj_mem_strictAncestors_or [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset V} (hS : IsSubtreeSet T S) {D : SearchTree V} (hD : IsDecisionTree T S D)
    {a u : V} (ha : a ∈ S) (hu : u ∈ S) (hadj : T.Adj a u) :
    a ∈ D.strictAncestors u ∨ u ∈ D.strictAncestors a := by
  have hP : treePathVerts T hT a u = {a, u} := by
    have hp : (Walk.cons hadj Walk.nil : T.Walk a u).IsPath := by
      rw [Walk.isPath_def]; simp [hadj.ne]
    have heq := hT.uniquePath_eq_of_isPath hp
    ext x
    rw [mem_treePathVerts_iff hT, ← heq]
    simp
  obtain ⟨v, hvP, hvall, _⟩ := exists_path_split hT hS hD ha hu
  rw [hP, Finset.mem_insert, Finset.mem_singleton] at hvP
  rcases hvP with hva | hvu
  · subst v; left; exact hvall u (right_mem_treePathVerts hT a u) hadj.ne.symm
  · subst v; right; exact hvall a (left_mem_treePathVerts hT a u) hadj.ne

/-- If `U₁`, `U₂` are subtree sets of a tree `T` with `a ∈ U₁`, `m ∈ U₁ ∩ U₂`, `b ∈ U₂` and
`U₁ ∩ U₂ = {m}`, then `treePathVerts T hT a b = treePathVerts T hT a m ∪ treePathVerts T hT m b`. -/
theorem treePathVerts_union_of_inter_singleton [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {U₁ U₂ : Finset V} (hU₁ : IsSubtreeSet T U₁) (hU₂ : IsSubtreeSet T U₂)
    {a b m : V} (ha : a ∈ U₁) (hm1 : m ∈ U₁) (hm2 : m ∈ U₂) (hb : b ∈ U₂)
    (hinter : ∀ x, x ∈ U₁ → x ∈ U₂ → x = m) :
    treePathVerts T hT a b = treePathVerts T hT a m ∪ treePathVerts T hT m b := by
  let p1 := hT.uniquePath a m
  let p2 := hT.uniquePath m b
  have hp1_sub : treePathVerts T hT a m ⊆ U₁ := treePathVerts_subset_of_isSubtreeSet hT hU₁ ha hm1
  have hp2_sub : treePathVerts T hT m b ⊆ U₂ := treePathVerts_subset_of_isSubtreeSet hT hU₂ hm2 hb
  have hwalk : (p1.append p2).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    have hnd1 := (hT.uniquePath_isPath a m).support_nodup
    have hnd2 := (hT.uniquePath_isPath m b).support_nodup
    have hnd2_tail : p2.support.tail.Nodup := hnd2.sublist (List.tail_sublist _)
    rw [List.nodup_append]
    refine ⟨hnd1, hnd2_tail, fun x hx1 y hy2 heq ↦ ?_⟩
    subst y
    have hx_p2 : x ∈ p2.support := List.mem_of_mem_tail hy2
    have hx_u1 : x ∈ U₁ := hp1_sub ((mem_treePathVerts_iff hT).mpr hx1)
    have hx_u2 : x ∈ U₂ := hp2_sub ((mem_treePathVerts_iff hT).mpr hx_p2)
    have hxm : x = m := hinter x hx_u1 hx_u2
    subst x
    have hcons : p2.support = m :: p2.support.tail := by
      have hne : p2.support ≠ [] := Walk.support_ne_nil p2
      have hhd : p2.support.head hne = m := Walk.head_support p2
      conv_lhs => rw [← List.cons_head_tail hne, hhd]
    rw [hcons, List.nodup_cons] at hnd2
    exact hnd2.1 hy2
  have heq := hT.uniquePath_eq_of_isPath hwalk
  ext x
  simp only [Finset.mem_union, mem_treePathVerts_iff hT]
  rw [← heq, Walk.mem_support_append_iff]

end AncestryAndSlots

end Papers.arxiv_2504_17887
