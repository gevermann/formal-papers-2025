module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Pål Grønås Drange, Erlend
   Haugen, "Overlapping Biclustering", arXiv:2505.05213, https://arxiv.org/abs/2505.05213.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
public import Papers.arxiv_2505_05213.FPTCombinatorics
import CslibFrontier.Tactic.Realize
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CSR Bipartite Graph Encoding and Word-RAM Workspace Layout (`arXiv:2505.05213`)

This module defines the linear-size (`O(n + m)`) Compressed Sparse Row (CSR) Word-RAM input
encoding for finite bipartite graph instances `(G = (V₁ ⊎ V₂, E), k)`, the trivial no-instance
`(P₄, 0)`, the shared linear workspace layout for partition refinement and reduction rules, and
certified `fillRange` / `iotaRange` `Memory.Prog` primitives over `Cslib.WordRAM.Basis.exact`.
-/

public section

namespace Papers.arxiv_2505_05213

open SimpleGraph
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ### Canonical Vertex Indexing and CSR Encoding -/

section CSREncoding

/-- Decode a linear vertex index `v : Fin (n₁ + n₂)` into `Fin n₁ ⊕ Fin n₂`:
indices `0 .. n₁ - 1` map to `V₁`, and indices `n₁ .. n₁ + n₂ - 1` map to `V₂`. -/
@[expose] def toSum {n₁ n₂ : ℕ} (v : Fin (n₁ + n₂)) : Fin n₁ ⊕ Fin n₂ :=
  if h : v.1 < n₁ then .inl ⟨v.1, h⟩ else .inr ⟨v.1 - n₁, by omega⟩

/-- Encode `Fin n₁ ⊕ Fin n₂` into a linear vertex index `Fin (n₁ + n₂)`. -/
@[expose] def ofSum {n₁ n₂ : ℕ} : Fin n₁ ⊕ Fin n₂ → Fin (n₁ + n₂)
  | .inl u => ⟨u.1, by omega⟩
  | .inr v => ⟨n₁ + v.1, by omega⟩

/-- `toSum` is a left inverse to `ofSum`. -/
@[simp] theorem toSum_ofSum {n₁ n₂ : ℕ} (x : Fin n₁ ⊕ Fin n₂) : toSum (ofSum x) = x := by
  cases x with
  | inl u => simp [toSum, ofSum, u.2]
  | inr v =>
    dsimp only [toSum, ofSum]
    split_ifs with h
    · omega
    · congr 1; exact Fin.ext (Nat.add_sub_cancel_left n₁ v.1)

/-- `ofSum` is a left inverse to `toSum`. -/
@[simp] theorem ofSum_toSum {n₁ n₂ : ℕ} (v : Fin (n₁ + n₂)) : ofSum (toSum v) = v := by
  dsimp only [toSum]
  split_ifs with h
  · rfl
  · exact Fin.ext (by simp [ofSum]; omega)

/-- `toSum` on an index `< n₁` produces `.inl`. -/
theorem toSum_of_lt {n₁ n₂ : ℕ} (v : Fin (n₁ + n₂)) (h : v.1 < n₁) :
    toSum v = .inl ⟨v.1, h⟩ := dite_eq_left h

/-- `toSum` on an index `≥ n₁` produces `.inr`. -/
theorem toSum_of_ge {n₁ n₂ : ℕ} (v : Fin (n₁ + n₂)) (h : n₁ ≤ v.1) :
    toSum v = .inr ⟨v.1 - n₁, by omega⟩ := dite_eq_right (by omega)

/-- `toSum` on a left vertex index `⟨u.1, _⟩` returns `.inl u`. -/
theorem toSum_mk_inl {n₁ n₂ : ℕ} (u : Fin n₁) :
    toSum (⟨u.1, by omega⟩ : Fin (n₁ + n₂)) = .inl u := dite_eq_left u.2

/-- `toSum` on a shifted right vertex index `⟨n₁ + v.1, _⟩` returns `.inr v`. -/
theorem toSum_mk_inr {n₁ n₂ : ℕ} (v : Fin n₂) :
    toSum (⟨n₁ + v.1, by omega⟩ : Fin (n₁ + n₂)) = .inr v := by
  rw [toSum_of_ge _ (Nat.le_add_right n₁ v.1)]
  congr 1; exact Fin.ext (Nat.add_sub_cancel_left n₁ v.1)

/-- `toSum v` lies on the left side iff `v.1 < n₁`. -/
theorem toSum_isLeft_iff {n₁ n₂ : ℕ} (v : Fin (n₁ + n₂)) :
    (toSum v).isLeft = true ↔ v.1 < n₁ := by
  by_cases h : v.1 < n₁
  · rw [toSum_of_lt v h]; simp [h]
  · rw [toSum_of_ge v (by omega)]; simp [h]

/-- Index value of `ofSum (.inl u)`. -/
theorem ofSum_inl_val {n₁ n₂ : ℕ} (u : Fin n₁) : (ofSum (.inl u) : Fin (n₁ + n₂)).1 = u.1 := rfl

/-- Index value of `ofSum (.inr v)`. -/
theorem ofSum_inr_val {n₁ n₂ : ℕ} (v : Fin n₂) :
    (ofSum (.inr v) : Fin (n₁ + n₂)).1 = n₁ + v.1 := rfl

/-- `toSum` is bijective, yielding an equivalence `Fin (n₁ + n₂) ≃ Fin n₁ ⊕ Fin n₂`. -/
@[expose] def finSumEquiv (n₁ n₂ : ℕ) : Fin (n₁ + n₂) ≃ Fin n₁ ⊕ Fin n₂ where
  toFun := toSum
  invFun := ofSum
  left_inv := ofSum_toSum
  right_inv := toSum_ofSum

/-- Canonical sorted adjacency list of vertex `v` in `G : SimpleGraph (Fin n₁ ⊕ Fin n₂)`. -/
@[expose] def adjList {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (v : Fin (n₁ + n₂)) : List (Fin (n₁ + n₂)) :=
  (List.finRange (n₁ + n₂)).filter fun w => decide (G.Adj (toSum v) (toSum w))

/-- Membership in `adjList G v` is equivalent to adjacency in `G`. -/
@[simp] theorem mem_adjList_iff {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (v w : Fin (n₁ + n₂)) :
    w ∈ adjList G v ↔ G.Adj (toSum v) (toSum w) := by
  simp [adjList, List.mem_filter, List.mem_finRange]

/-- `adjList G v` has no duplicate neighbors. -/
theorem nodup_adjList {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (v : Fin (n₁ + n₂)) : (adjList G v).Nodup :=
  (List.nodup_finRange _).filter _

/-- Number of undirected edges between `Fin n₁` and `Fin n₂` in `G`. -/
@[expose] def edgeCount {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj] : ℕ :=
  ∑ u : Fin n₁, ∑ v : Fin n₂, if G.Adj (.inl u) (.inr v) then 1 else 0

/-- Sum of all degrees (twice the number of undirected edges for bipartite graphs). -/
@[expose] def twoM {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj] : ℕ :=
  ((List.finRange (n₁ + n₂)).map fun v => (adjList G v).length).sum

/-- Sum formula for `edgeCount`. -/
theorem edgeCount_eq_sum {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj] :
    edgeCount G = ∑ u : Fin n₁, ∑ v : Fin n₂, if G.Adj (.inl u) (.inr v) then 1 else 0 := rfl

/-- List-sum formula for `twoM`. -/
theorem twoM_eq_list_sum {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj] :
    twoM G = ((List.finRange (n₁ + n₂)).map fun v => (adjList G v).length).sum := rfl

private theorem list_sum_map_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ,
      ih (f ∘ Fin.succ)]
    rfl

/-- `twoM G` equals the `Finset` sum of adjacency-list lengths over all vertices. -/
theorem twoM_eq_sum_deg {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj] :
    twoM G = ∑ v : Fin (n₁ + n₂), (adjList G v).length :=
  list_sum_map_finRange _

/-- For a bipartite graph on `Fin n₁ ⊕ Fin n₂`, `twoM G = 2 * edgeCount G`. -/
theorem twoM_eq_two_mul_edgeCount {n₁ n₂ : ℕ} {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)}
    [DecidableRel G.Adj] (hbip : IsBipartitePartition G) :
    twoM G = 2 * edgeCount G := by
  have hlen : ∀ v : Fin (n₁ + n₂), (adjList G v).length =
      ∑ w : Fin (n₁ + n₂), if G.Adj (toSum v) (toSum w) then 1 else 0 := by
    intro v
    have h1 : (adjList G v).length =
        (Finset.univ.filter fun w : Fin (n₁ + n₂) => G.Adj (toSum v) (toSum w)).card := by
      rw [← List.toFinset_card_of_nodup (nodup_adjList G v)]
      congr 1; ext w; simp [mem_adjList_iff]
    rw [h1, Finset.card_filter]
  have hsum_list : twoM G = ∑ v : Fin (n₁ + n₂), (adjList G v).length :=
    list_sum_map_finRange _
  rw [hsum_list]
  simp_rw [hlen]
  rw [Fintype.sum_equiv (finSumEquiv n₁ n₂)
    (fun v => ∑ w : Fin (n₁ + n₂), if G.Adj (toSum v) (toSum w) then 1 else 0)
    (fun x => ∑ y : Fin n₁ ⊕ Fin n₂, if G.Adj x y then 1 else 0)
    (fun v => Fintype.sum_equiv (finSumEquiv n₁ n₂) _ _ (fun _ => rfl))]
  rw [Fintype.sum_sum_type]
  have hL : ∀ u : Fin n₁, (∑ y : Fin n₁ ⊕ Fin n₂, if G.Adj (.inl u) y then 1 else 0) =
      ∑ v : Fin n₂, if G.Adj (.inl u) (.inr v) then 1 else 0 := by
    intro u
    rw [Fintype.sum_sum_type]
    have hz : (∑ u' : Fin n₁, if G.Adj (.inl u) (.inl u') then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun u' _ => ite_eq_right (fun h =>
        (isBipartitePartition_iff_isLeft_ne.mp hbip) (.inl u) (.inl u') h rfl)
    rw [hz, zero_add]
  have hR : ∀ v : Fin n₂, (∑ y : Fin n₁ ⊕ Fin n₂, if G.Adj (.inr v) y then 1 else 0) =
      ∑ u : Fin n₁, if G.Adj (.inl u) (.inr v) then 1 else 0 := by
    intro v
    rw [Fintype.sum_sum_type]
    have hz : (∑ v' : Fin n₂, if G.Adj (.inr v) (.inr v') then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun v' _ => ite_eq_right (fun h =>
        (isBipartitePartition_iff_isLeft_ne.mp hbip) (.inr v) (.inr v') h rfl)
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : G.Adj (.inl u) (.inr v)
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h h'.symm), ite_eq_right h]
  simp_rw [hL, hR]
  have hcomm : (∑ v : Fin n₂, ∑ u : Fin n₁, if G.Adj (.inl u) (.inr v) then 1 else 0) =
      edgeCount G := Finset.sum_comm
  rw [hcomm]
  dsimp only [edgeCount]
  omega

/-- CSR prefix offset `csrOff G u`: total degree of vertices `0, …, u - 1`. -/
@[expose] def csrOff {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (u : ℕ) : ℕ :=
  (((List.finRange (n₁ + n₂)).take u).map fun w => (adjList G w).length).sum

/-- `csrOff G 0 = 0`. -/
@[simp] theorem csrOff_zero {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] : csrOff G 0 = 0 := rfl

/-- List-sum formula for `csrOff G u`. -/
theorem csrOff_eq_list_sum {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (u : ℕ) :
    csrOff G u = (((List.finRange (n₁ + n₂)).take u).map fun w => (adjList G w).length).sum := rfl

/-- Step recurrence for `csrOff`. -/
theorem csrOff_succ {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    {u : ℕ} (hu : u < n₁ + n₂) :
    csrOff G (u + 1) = csrOff G u + (adjList G ⟨u, hu⟩).length := by
  unfold csrOff
  have hlen : u < (List.finRange (n₁ + n₂)).length := by simpa using hu
  rw [List.take_add_one, List.getElem?_eq_getElem hlen]
  simp

/-- `csrOff G (n₁ + n₂) = twoM G`. -/
@[simp] theorem csrOff_end {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj] :
    csrOff G (n₁ + n₂) = twoM G := by
  unfold csrOff twoM
  rw [List.take_of_length_le (by simp)]

/-- Monotonicity of `csrOff`. -/
theorem csrOff_mono {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    {a b : ℕ} (hab : a ≤ b) : csrOff G a ≤ csrOff G b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    by_cases hlt : a + d < n₁ + n₂
    · rw [Nat.add_succ, csrOff_succ G hlt]; omega
    · have heq : csrOff G (a + (d + 1)) = csrOff G (a + d) := by
        unfold csrOff
        rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
      rw [heq]; exact ih

/-- Upper bound `csrOff G v.1 + (adjList G v).length ≤ twoM G`. -/
theorem csrOff_add_deg_le {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (v : Fin (n₁ + n₂)) : csrOff G v.1 + (adjList G v).length ≤ twoM G := by
  have h1 : csrOff G (v.1 + 1) ≤ csrOff G (n₁ + n₂) := csrOff_mono G v.2
  rw [csrOff_succ G v.2, csrOff_end] at h1
  exact h1

/-- Flattened CSR adjacency array of `G`. -/
@[expose] def csrEdges {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj] :
    List ℕ :=
  (List.finRange (n₁ + n₂)).flatMap fun v => (adjList G v).map Fin.val

/-- Length of `csrEdges G` equals `twoM G`. -/
@[simp] theorem length_csrEdges {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] : (csrEdges G).length = twoM G := by
  simp [csrEdges, twoM, List.length_flatMap]

/-- Element lookup in `csrEdges G` at vertex `v` and local offset `t < (adjList G v).length`. -/
theorem getElem_csrEdges {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (v : Fin (n₁ + n₂)) (t : ℕ) (ht : t < (adjList G v).length) :
    (csrEdges G)[csrOff G v.1 + t]'(by
      rw [length_csrEdges]
      have := csrOff_add_deg_le G v
      omega) = ((adjList G v)[t]).1 := by
  let f : Fin (n₁ + n₂) → List ℕ := fun w => (adjList G w).map Fin.val
  have hsplit : List.finRange (n₁ + n₂) =
      (List.finRange (n₁ + n₂)).take v.1 ++ [v] ++ (List.finRange (n₁ + n₂)).drop (v.1 + 1) := by
    have hlt : v.1 < (List.finRange (n₁ + n₂)).length := by simp
    have hget : (List.finRange (n₁ + n₂))[v.1] = v := by simp
    conv_lhs => rw [← List.take_append_drop v.1 (List.finRange (n₁ + n₂))]
    rw [List.drop_eq_getElem_cons hlt, hget]
    simp [List.append_assoc]
  have hflat : csrEdges G =
      ((List.finRange (n₁ + n₂)).take v.1).flatMap f ++
        f v ++ ((List.finRange (n₁ + n₂)).drop (v.1 + 1)).flatMap f := by
    unfold csrEdges
    conv_lhs => rw [hsplit]
    simp [f, List.flatMap_append]
  have hpre_len : (((List.finRange (n₁ + n₂)).take v.1).flatMap f).length = csrOff G v.1 := by
    simp [f, csrOff, List.length_flatMap]
  have hget_eq : (csrEdges G)[csrOff G v.1 + t]? = some ((adjList G v)[t]).1 := by
    rw [hflat, List.append_assoc, List.getElem?_append_right (by omega), hpre_len,
      Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [f, ht])]
    simp [f, List.getElem?_eq_getElem ht]
  have hsome : (csrEdges G)[csrOff G v.1 + t]? = some ((csrEdges G)[csrOff G v.1 + t]'(by
      rw [length_csrEdges]
      have := csrOff_add_deg_le G v
      omega)) := List.getElem?_eq_getElem _
  exact Option.some.inj (hsome.symm.trans hget_eq)

/-- Canonical `O(n + m)` Word-RAM CSR encoding of a bipartite graph instance `(G, k)`:
`[n₁, n₂, k, twoM G] ++ [csrOff G 0, …, csrOff G n] ++ csrEdges G`. -/
@[expose] def encodeInput {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (k : ℕ) : List ℕ :=
  [n₁, n₂, k, twoM G] ++ (List.range (n₁ + n₂ + 1)).map (csrOff G) ++ csrEdges G

/-- Length of `encodeInput G k` is `5 + (n₁ + n₂) + twoM G`. -/
@[simp] theorem length_encodeInput {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (k : ℕ) :
    (encodeInput G k).length = 5 + (n₁ + n₂) + twoM G := by
  simp only [encodeInput, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range, length_csrEdges]
  omega

/-- Header word `0` of `encodeInput G k` is `n₁`. -/
theorem getElem_encodeInput_zero {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (k : ℕ) (h : 0 < (encodeInput G k).length) :
    (encodeInput G k)[0]'h = n₁ := rfl

/-- Header word `1` of `encodeInput G k` is `n₂`. -/
theorem getElem_encodeInput_one {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (k : ℕ) (h : 1 < (encodeInput G k).length) :
    (encodeInput G k)[1]'h = n₂ := rfl

/-- Header word `2` of `encodeInput G k` is `k`. -/
theorem getElem_encodeInput_two {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (k : ℕ) (h : 2 < (encodeInput G k).length) :
    (encodeInput G k)[2]'h = k := rfl

/-- Header word `3` of `encodeInput G k` is `twoM G`. -/
theorem getElem_encodeInput_three {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (k : ℕ) (h : 3 < (encodeInput G k).length) :
    (encodeInput G k)[3]'h = twoM G := rfl

/-- Offset entry `4 + u` (`u ≤ n₁ + n₂`) of `encodeInput G k` is `csrOff G u`. -/
theorem getElem_encodeInput_off {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (k u : ℕ) (hu : u ≤ n₁ + n₂)
    (h : 4 + u < (encodeInput G k).length) :
    (encodeInput G k)[4 + u]'h = csrOff G u := by
  have hpart : (encodeInput G k)[4 + u]? = some (csrOff G u) := by
    dsimp only [encodeInput]
    rw [List.append_assoc, List.getElem?_append_right (by simp),
      show 4 + u - ([n₁, n₂, k, twoM G] : List ℕ).length = u by simp,
      List.getElem?_append_left (by simp; omega)]
    simp [List.getElem?_range (by omega : u < n₁ + n₂ + 1)]
  exact Option.some.inj ((List.getElem?_eq_getElem h).symm.trans hpart)

/-- Edge entry `5 + (n₁ + n₂) + e` (`e < twoM G`) of `encodeInput G k` is `(csrEdges G)[e]`. -/
theorem getElem_encodeInput_edge {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂))
    [DecidableRel G.Adj] (k e : ℕ) (he : e < twoM G)
    (h : 5 + (n₁ + n₂) + e < (encodeInput G k).length) :
    (encodeInput G k)[5 + (n₁ + n₂) + e]'h =
      (csrEdges G)[e]'(by rw [length_csrEdges]; exact he) := by
  have hpart : (encodeInput G k)[5 + (n₁ + n₂) + e]? =
      some ((csrEdges G)[e]'(by rw [length_csrEdges]; exact he)) := by
    dsimp only [encodeInput]
    rw [List.getElem?_append_right (by simp; omega)]
    have hsub : 5 + (n₁ + n₂) + e -
        ([n₁, n₂, k, twoM G] ++ (List.range (n₁ + n₂ + 1)).map (csrOff G)).length = e := by
      simp; omega
    rw [hsub, List.getElem?_eq_getElem (by rw [length_csrEdges]; exact he)]
  exact Option.some.inj ((List.getElem?_eq_getElem h).symm.trans hpart)

/-- Parameter `k` appears as an element of `encodeInput G k`. -/
theorem k_mem_encodeInput {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (k : ℕ) : k ∈ encodeInput G k := by
  simp [encodeInput]

/-- Packaged finite bipartite graph instance `(G = (Fin n₁ ⊎ Fin n₂, E), k)` for uniform Word-RAM
theorems (`Program.ComputesListInTime`, `UniformDecidableInTime`). -/
structure BipartiteInstance where
  /-- Cardinality of the left part `V₁`. -/
  n₁ : ℕ
  /-- Cardinality of the right part `V₂`. -/
  n₂ : ℕ
  /-- Edit budget `k`. -/
  k : ℕ
  /-- Bipartite graph on `Fin n₁ ⊕ Fin n₂`. -/
  G : SimpleGraph (Fin n₁ ⊕ Fin n₂)
  /-- Decidable adjacency on `G`. -/
  decAdj : DecidableRel G.Adj
  /-- Proof that `G` is bipartite with respect to `Fin n₁ ⊎ Fin n₂`. -/
  hbip : IsBipartitePartition G

/-- Total number of vertices `n₁ + n₂` of a `BipartiteInstance`. -/
@[expose] def BipartiteInstance.numVerts (I : BipartiteInstance) : ℕ := I.n₁ + I.n₂

/-- Number of undirected edges `|E(G)|` of a `BipartiteInstance`. -/
@[expose] def BipartiteInstance.numEdges (I : BipartiteInstance) : ℕ :=
  @edgeCount I.n₁ I.n₂ I.G I.decAdj

/-- Word-RAM CSR encoding of a `BipartiteInstance`. -/
@[expose] def BipartiteInstance.encode (I : BipartiteInstance) : List ℕ :=
  @encodeInput I.n₁ I.n₂ I.G I.decAdj I.k

/-- Word-count input size `5 + n + 2m` of a `BipartiteInstance`. -/
@[expose] def BipartiteInstance.size (I : BipartiteInstance) : ℕ :=
  5 + I.numVerts + 2 * I.numEdges

/-- `I.encode.length = I.size`. -/
theorem BipartiteInstance.length_encode (I : BipartiteInstance) :
    I.encode.length = I.size := by
  let _ := I.decAdj
  dsimp only [encode, size, numVerts, numEdges]
  rw [length_encodeInput, twoM_eq_two_mul_edgeCount I.hbip]

/-- Vertex count formula `I.numVerts = I.n₁ + I.n₂`. -/
theorem BipartiteInstance.numVerts_eq (I : BipartiteInstance) :
    I.numVerts = I.n₁ + I.n₂ := rfl

/-- Input size formula `I.size = 5 + I.numVerts + 2 * I.numEdges`. -/
theorem BipartiteInstance.size_eq (I : BipartiteInstance) :
    I.size = 5 + I.numVerts + 2 * I.numEdges := rfl

/-- CSR encoding formula for `BipartiteInstance`. -/
theorem BipartiteInstance.encode_eq (I : BipartiteInstance) :
    I.encode = @encodeInput I.n₁ I.n₂ I.G I.decAdj I.k := rfl

/-- Parameter `I.k` appears in `I.encode`. -/
theorem BipartiteInstance.k_mem_encode (I : BipartiteInstance) : I.k ∈ I.encode :=
  @k_mem_encodeInput I.n₁ I.n₂ I.G I.decAdj I.k

/-- Canonical trivial no-instance graph `P₄` on `Fin 2 ⊕ Fin 2`: edges `(0, 0)`, `(0, 1)`, `(1, 1)`
(forming the induced path `inr 0 — inl 0 — inr 1 — inl 1`). -/
@[expose] def trivialNoG : SimpleGraph (Fin 2 ⊕ Fin 2) where
  Adj x y :=
    (x = .inl 0 ∧ y = .inr 0) ∨ (x = .inr 0 ∧ y = .inl 0) ∨
    (x = .inl 0 ∧ y = .inr 1) ∨ (x = .inr 1 ∧ y = .inl 0) ∨
    (x = .inl 1 ∧ y = .inr 1) ∨ (x = .inr 1 ∧ y = .inl 1)
  symm := ⟨by
    intro x y h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      simp at h⟩

/-- Decidable adjacency instance for `trivialNoG`. -/
instance instDecidableRelTrivialNoG : DecidableRel trivialNoG.Adj := fun x y => by
  unfold trivialNoG; dsimp only; infer_instance

/-- `trivialNoG` is bipartite with respect to `Fin 2 ⊎ Fin 2`. -/
theorem trivialNoG_isBipartitePartition : IsBipartitePartition trivialNoG := by
  rw [isBipartitePartition_iff_isLeft_ne]
  intro x y h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

/-- `trivialNoG` contains an induced `P₄`, hence is not a bicluster graph. -/
theorem trivialNoG_not_isBiclusterGraph : ¬IsBiclusterGraph trivialNoG := by
  rw [isBiclusterGraph_iff_c3_p4_free]
  intro ⟨_, hp4⟩
  let f : Fin 4 → Fin 2 ⊕ Fin 2 := ![.inr 0, .inl 0, .inr 1, .inl 1]
  have hinj : Function.Injective f := by decide
  have hmap : ∀ {i j : Fin 4}, trivialNoG.Adj (f i) (f j) ↔ (pathGraph 4).Adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  exact hp4.false ⟨⟨f, hinj⟩, hmap⟩

/-- `(trivialNoG, 0)` is a no-instance of both BEVS and BEOVS. -/
theorem trivialNoG_not_yes (mode : SplitMode) : ¬IsYesInstance mode trivialNoG 0 := by
  rintro ⟨σ, hlen, _, hbic⟩
  have hnil : σ = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
  subst hnil
  exact trivialNoG_not_isBiclusterGraph
    ((isBiclusterGraph_iff_of_iso (GraphState.ofSimpleGraphIso trivialNoG)).mp hbic)

/-- Packaged trivial no-instance `(P₄, 0)` (4 vertices, 4 CISs, 3 edges). -/
@[expose] def trivialNoInstance : BipartiteInstance where
  n₁ := 2
  n₂ := 2
  k := 0
  G := trivialNoG
  decAdj := instDecidableRelTrivialNoG
  hbip := trivialNoG_isBipartitePartition

/-- Exact 15-word CSR encoding of `trivialNoInstance`. -/
theorem encode_trivialNoInstance :
    trivialNoInstance.encode = [2, 2, 0, 6, 0, 2, 3, 4, 6, 2, 3, 3, 0, 0, 1] := by
  decide

end CSREncoding

/-! ### Shared Word-RAM Workspace Layout -/

section WorkspaceLayout

/-- Initial memory frontier of `Memory.State.init (encodeInput G k)`: `6 + n + twoM`. -/
abbrev initFrontier (n twoM : ℕ) : ℕ := 6 + n + twoM

/-- Base address of CSR offset array (`5 .. 5 + n`). -/
abbrev offBase : ℕ := 5

/-- Base address of CSR edge array (`6 + n .. 5 + n + twoM`). -/
abbrev edgeBase (n : ℕ) : ℕ := 6 + n

/-- Base address of vertex permutation array `perm[0..n-1]`. -/
abbrev permBase (n twoM : ℕ) : ℕ := 6 + n + twoM

/-- Base address of inverse permutation array `pos[0..n-1]`. -/
abbrev posBase (n twoM : ℕ) : ℕ := 6 + 2 * n + twoM

/-- Base address of CIS class id array `cls[0..n-1]`. -/
abbrev clsBase (n twoM : ℕ) : ℕ := 6 + 3 * n + twoM

/-- Base address of CIS class start-index array `start[0..n-1]`. -/
abbrev startBase (n twoM : ℕ) : ℕ := 6 + 4 * n + twoM

/-- Base address of CIS class end-index array `end_[0..n-1]`. -/
abbrev endBase (n twoM : ℕ) : ℕ := 6 + 5 * n + twoM

/-- Base address of partition-refinement split cursor `splitPos[0..n-1]`. -/
abbrev splitBase (n twoM : ℕ) : ℕ := 6 + 6 * n + twoM

/-- Base address of touched-class stack `touched[0..n-1]`. -/
abbrev touchedBase (n twoM : ℕ) : ℕ := 6 + 7 * n + twoM

/-- Base address of timestamp array `seen[0..n-1]`. -/
abbrev seenBase (n twoM : ℕ) : ℕ := 6 + 8 * n + twoM

/-- Base address of quotient degree array `qDeg[0..n-1]`. -/
abbrev qDegBase (n twoM : ℕ) : ℕ := 6 + 9 * n + twoM

/-- Base address of first-quotient-neighbor array `firstNbr[0..n-1]`. -/
abbrev firstNbrBase (n twoM : ℕ) : ℕ := 6 + 10 * n + twoM

/-- Base address of Rule-1 surviving CIS indicator `keepCls[0..n-1]`. -/
abbrev keepClsBase (n twoM : ℕ) : ℕ := 6 + 11 * n + twoM

/-- Base address of Rule-1+2 surviving vertex indicator `keepVtx[0..n-1]`. -/
abbrev keepVtxBase (n twoM : ℕ) : ℕ := 6 + 12 * n + twoM

/-- Base address of reduced vertex id array `newId[0..n-1]` (kernel) or `cisMap[0..n-1]` (FPT). -/
abbrev newIdBase (n twoM : ℕ) : ℕ := 6 + 13 * n + twoM

/-- First address past the shared 13-array CIS/RR1/RR2 scratch block: `6 + 14 * n + twoM`. -/
abbrev cisTop (n twoM : ℕ) : ℕ := 6 + 14 * n + twoM

/-- Output CSR buffer base address for `kernelProg` (`= cisTop n twoM`). -/
abbrev outBase (n twoM : ℕ) : ℕ := cisTop n twoM

/-- Total scratch words allocated by `kernelProg`: `22 + 14 * n + twoM`. -/
abbrev kernelScratch (n twoM : ℕ) : ℕ := 22 + 14 * n + twoM

/-- Total memory frontier of `kernelProg`: `28 + 15 * n + 2 * twoM`. -/
@[expose] def kernelWorkspace (n twoM : ℕ) : ℕ := 28 + 15 * n + 2 * twoM

/-- `initFrontier n twoM + kernelScratch n twoM = kernelWorkspace n twoM`. -/
theorem initFrontier_add_kernelScratch (n twoM : ℕ) :
    initFrontier n twoM + kernelScratch n twoM = kernelWorkspace n twoM := by
  dsimp only [initFrontier, kernelScratch, kernelWorkspace]; omega

/-- Stage-1 scratch words allocated by `fptProg` (`13 * n`, up to `cisTop n twoM`). -/
abbrev fptStage1Scratch (n : ℕ) : ℕ := 13 * n

/-- `initFrontier n twoM + fptStage1Scratch n = cisTop n twoM`. -/
theorem initFrontier_add_fptStage1 (n twoM : ℕ) :
    initFrontier n twoM + fptStage1Scratch n = cisTop n twoM := by
  dsimp only [initFrontier, fptStage1Scratch, cisTop]; omega

/-- Stage-2 FPT table base addresses starting at `fb = cisTop n twoM` for `q` surviving CISs and
parameter `k`. -/
abbrev cisSideBase (fb : ℕ) : ℕ := fb
/-- Base address of surviving CIS weights (`size q`). -/
abbrev cisWeightBase (fb q : ℕ) : ℕ := fb + q
/-- Base address of outer coloring odometer `col[0..q-1]` (`size q`). -/
abbrev colBase (fb q : ℕ) : ℕ := fb + 2 * q
/-- Base address of color-`0` CIS list `splitNodes[0..q-1]` (`size q`). -/
abbrev splitNodesBase (fb q : ℕ) : ℕ := fb + 3 * q
/-- Base address of inner split-pair odometer `guess[0..2k-1]` (`size 2k`). -/
abbrev guessBase (fb q : ℕ) : ℕ := fb + 4 * q
/-- Base address of `q × q` quotient adjacency matrix `qAdj` (`size q * q`). -/
abbrev qAdjBase (fb q k : ℕ) : ℕ := fb + 4 * q + 2 * k
/-- Base address of `q × 2k` biclique membership matrix `inBiq` (`size q * 2k`). -/
abbrev inBiqBase (fb q k : ℕ) : ℕ := fb + 4 * q + 2 * k + q * q

/-- Stage-2 scratch size allocated by `fptProg` only when `0 < q ≤ 6k` and `2k < twoM`. -/
abbrev fptStage2Scratch (q k : ℕ) : ℕ := 4 * q + 2 * k + q * q + q * (2 * k)

/-- Upper bound on the total memory frontier of `fptProg` in terms of `(n, twoM)`:
`6 + 14 * n + 14 * twoM + 12 * twoM ^ 2`. -/
@[expose] def fptWorkspace (n twoM : ℕ) : ℕ := 6 + 14 * n + 14 * twoM + 12 * twoM ^ 2

/-- Whenever `q ≤ 6 * k` and `2 * k < twoM`,
`cisTop n twoM + fptStage2Scratch q k ≤ fptWorkspace n twoM`. -/
theorem cisTop_add_fptStage2_le {n twoM q k : ℕ} (hq : q ≤ 6 * k) (hk : 2 * k < twoM) :
    cisTop n twoM + fptStage2Scratch q k ≤ fptWorkspace n twoM := by
  dsimp only [cisTop, fptStage2Scratch, fptWorkspace]
  have h1 : q * q ≤ 36 * k * k := by nlinarith
  have h2 : q * (2 * k) ≤ 12 * k * k := by nlinarith
  have h3 : 4 * k * k ≤ twoM * twoM := by nlinarith
  nlinarith

/-- `kernelWorkspace n twoM < (5 + n + twoM + 1) ^ 2` for all `n, twoM`, so `kernelWorkspace`
fits in `logWidth 2 (5 + n + twoM)`. -/
theorem kernelWorkspace_lt_sq (n twoM : ℕ) :
    kernelWorkspace n twoM < (5 + n + twoM + 1) ^ 2 := by
  unfold kernelWorkspace
  have hexp : (5 + n + twoM + 1) ^ 2 =
      36 + 12 * n + 12 * twoM + n * n + 2 * n * twoM + twoM * twoM := by ring
  rw [hexp]
  by_cases hn : n ≤ 2
  · omega
  · have hnn : 3 * n ≤ n * n := by nlinarith
    omega

/-- `fptWorkspace n twoM < (5 + n + twoM + 1) ^ 3` for all `n, twoM`, so `fptWorkspace` fits in
`logWidth 3 (5 + n + twoM)`. -/
theorem fptWorkspace_lt_cube (n twoM : ℕ) :
    fptWorkspace n twoM < (5 + n + twoM + 1) ^ 3 := by
  unfold fptWorkspace
  have hexp : (5 + n + twoM + 1) ^ 3 =
      216 + 108 * n + 108 * twoM + 18 * n ^ 2 + 36 * n * twoM + 18 * twoM ^ 2 +
        n ^ 3 + 3 * n ^ 2 * twoM + 3 * n * twoM ^ 2 + twoM ^ 3 := by ring
  omega

/-- Offset equations for the CSR header and Stage-1 partition-refinement arrays relative to
`initFrontier n twoM`. -/
theorem cisLayout_offsets (n twoM : ℕ) :
    offBase = 5 ∧
    edgeBase n = 6 + n ∧
    initFrontier n twoM = 6 + n + twoM ∧
    permBase n twoM = initFrontier n twoM ∧
    posBase n twoM = initFrontier n twoM + n ∧
    clsBase n twoM = initFrontier n twoM + 2 * n ∧
    startBase n twoM = initFrontier n twoM + 3 * n ∧
    endBase n twoM = initFrontier n twoM + 4 * n ∧
    splitBase n twoM = initFrontier n twoM + 5 * n ∧
    touchedBase n twoM = initFrontier n twoM + 6 * n ∧
    cisTop n twoM = initFrontier n twoM + 13 * n := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [initFrontier, posBase, clsBase, startBase, endBase, splitBase, touchedBase,
      cisTop]; omega)

/-- Offset equations for the Reduction-rule and kernel output arrays relative to
`initFrontier n twoM`. -/
theorem reduceLayout_offsets (n twoM : ℕ) :
    seenBase n twoM = initFrontier n twoM + 7 * n ∧
    qDegBase n twoM = initFrontier n twoM + 8 * n ∧
    firstNbrBase n twoM = initFrontier n twoM + 9 * n ∧
    keepClsBase n twoM = initFrontier n twoM + 10 * n ∧
    keepVtxBase n twoM = initFrontier n twoM + 11 * n ∧
    newIdBase n twoM = initFrontier n twoM + 12 * n ∧
    cisTop n twoM = initFrontier n twoM + 13 * n ∧
    outBase n twoM = initFrontier n twoM + 13 * n ∧
    kernelScratch n twoM = 22 + 14 * n + twoM ∧
    kernelWorkspace n twoM = initFrontier n twoM + 14 * n + twoM + 22 ∧
    fptStage1Scratch n = 13 * n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl⟩ <;>
    (dsimp only [initFrontier, seenBase, qDegBase, firstNbrBase, keepClsBase, keepVtxBase,
      newIdBase, cisTop, outBase, kernelWorkspace]; omega)

/-- Offset equations for the Stage-2 FPT table layout starting at `fb`. -/
theorem stage2Layout_offsets (fb q k : ℕ) :
    cisSideBase fb = fb ∧
    cisWeightBase fb q = fb + q ∧
    colBase fb q = fb + 2 * q ∧
    splitNodesBase fb q = fb + 3 * q ∧
    guessBase fb q = fb + 4 * q ∧
    qAdjBase fb q k = fb + 4 * q + 2 * k ∧
    inBiqBase fb q k = fb + 4 * q + 2 * k + q * q ∧
    fptStage2Scratch q k = 4 * q + 2 * k + q * q + q * (2 * k) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Individual offset of `offBase` (`5`). -/
theorem offBase_offset : offBase = 5 := rfl
/-- Individual offset of `edgeBase n` (`6 + n`). -/
theorem edgeBase_offset (n : ℕ) : edgeBase n = 6 + n := rfl
/-- Individual offset of `initFrontier n twoM` (`6 + n + twoM`). -/
theorem initFrontier_offset (n twoM : ℕ) : initFrontier n twoM = 6 + n + twoM := rfl
/-- Individual offset of `permBase n twoM` relative to `initFrontier n twoM`. -/
theorem permBase_offset (n twoM : ℕ) : permBase n twoM = initFrontier n twoM := rfl
/-- Individual offset of `posBase n twoM` relative to `initFrontier n twoM`. -/
theorem posBase_offset (n twoM : ℕ) : posBase n twoM = initFrontier n twoM + n :=
  (cisLayout_offsets n twoM).2.2.2.2.1
/-- Individual offset of `clsBase n twoM` relative to `initFrontier n twoM`. -/
theorem clsBase_offset (n twoM : ℕ) : clsBase n twoM = initFrontier n twoM + 2 * n :=
  (cisLayout_offsets n twoM).2.2.2.2.2.1
/-- Individual offset of `startBase n twoM` relative to `initFrontier n twoM`. -/
theorem startBase_offset (n twoM : ℕ) : startBase n twoM = initFrontier n twoM + 3 * n :=
  (cisLayout_offsets n twoM).2.2.2.2.2.2.1
/-- Individual offset of `endBase n twoM` relative to `initFrontier n twoM`. -/
theorem endBase_offset (n twoM : ℕ) : endBase n twoM = initFrontier n twoM + 4 * n :=
  (cisLayout_offsets n twoM).2.2.2.2.2.2.2.1
/-- Individual offset of `splitBase n twoM` relative to `initFrontier n twoM`. -/
theorem splitBase_offset (n twoM : ℕ) : splitBase n twoM = initFrontier n twoM + 5 * n :=
  (cisLayout_offsets n twoM).2.2.2.2.2.2.2.2.1
/-- Individual offset of `touchedBase n twoM` relative to `initFrontier n twoM`. -/
theorem touchedBase_offset (n twoM : ℕ) : touchedBase n twoM = initFrontier n twoM + 6 * n :=
  (cisLayout_offsets n twoM).2.2.2.2.2.2.2.2.2.1
/-- Individual offset of `seenBase n twoM` relative to `initFrontier n twoM`. -/
theorem seenBase_offset (n twoM : ℕ) : seenBase n twoM = initFrontier n twoM + 7 * n :=
  (reduceLayout_offsets n twoM).1
/-- Individual offset of `qDegBase n twoM` relative to `initFrontier n twoM`. -/
theorem qDegBase_offset (n twoM : ℕ) : qDegBase n twoM = initFrontier n twoM + 8 * n :=
  (reduceLayout_offsets n twoM).2.1
/-- Individual offset of `firstNbrBase n twoM` relative to `initFrontier n twoM`. -/
theorem firstNbrBase_offset (n twoM : ℕ) : firstNbrBase n twoM = initFrontier n twoM + 9 * n :=
  (reduceLayout_offsets n twoM).2.2.1
/-- Individual offset of `keepClsBase n twoM` relative to `initFrontier n twoM`. -/
theorem keepClsBase_offset (n twoM : ℕ) : keepClsBase n twoM = initFrontier n twoM + 10 * n :=
  (reduceLayout_offsets n twoM).2.2.2.1
/-- Individual offset of `keepVtxBase n twoM` relative to `initFrontier n twoM`. -/
theorem keepVtxBase_offset (n twoM : ℕ) : keepVtxBase n twoM = initFrontier n twoM + 11 * n :=
  (reduceLayout_offsets n twoM).2.2.2.2.1
/-- Individual offset of `newIdBase n twoM` relative to `initFrontier n twoM`. -/
theorem newIdBase_offset (n twoM : ℕ) : newIdBase n twoM = initFrontier n twoM + 12 * n :=
  (reduceLayout_offsets n twoM).2.2.2.2.2.1
/-- Individual offset of `cisTop n twoM` relative to `initFrontier n twoM`. -/
theorem cisTop_offset (n twoM : ℕ) : cisTop n twoM = initFrontier n twoM + 13 * n :=
  (reduceLayout_offsets n twoM).2.2.2.2.2.2.1
/-- Individual offset of `outBase n twoM` relative to `initFrontier n twoM`. -/
theorem outBase_offset (n twoM : ℕ) : outBase n twoM = initFrontier n twoM + 13 * n :=
  (reduceLayout_offsets n twoM).2.2.2.2.2.2.2.1
/-- Individual size of `kernelScratch n twoM`. -/
theorem kernelScratch_offset (n twoM : ℕ) : kernelScratch n twoM = 22 + 14 * n + twoM := rfl
/-- Individual offset of `kernelWorkspace n twoM` relative to `initFrontier n twoM`. -/
theorem kernelWorkspace_offset (n twoM : ℕ) :
    kernelWorkspace n twoM = initFrontier n twoM + 14 * n + twoM + 22 :=
  (reduceLayout_offsets n twoM).2.2.2.2.2.2.2.2.2.1
/-- Individual size of `fptStage1Scratch n`. -/
theorem fptStage1Scratch_offset (n : ℕ) : fptStage1Scratch n = 13 * n := rfl
/-- Individual offset of `cisSideBase fb`. -/
theorem cisSideBase_offset (fb : ℕ) : cisSideBase fb = fb := rfl
/-- Individual offset of `cisWeightBase fb q`. -/
theorem cisWeightBase_offset (fb q : ℕ) : cisWeightBase fb q = fb + q := rfl
/-- Individual offset of `colBase fb q`. -/
theorem colBase_offset (fb q : ℕ) : colBase fb q = fb + 2 * q := rfl
/-- Individual offset of `splitNodesBase fb q`. -/
theorem splitNodesBase_offset (fb q : ℕ) : splitNodesBase fb q = fb + 3 * q := rfl
/-- Individual offset of `guessBase fb q`. -/
theorem guessBase_offset (fb q : ℕ) : guessBase fb q = fb + 4 * q := rfl
/-- Individual offset of `qAdjBase fb q k`. -/
theorem qAdjBase_offset (fb q k : ℕ) : qAdjBase fb q k = fb + 4 * q + 2 * k := rfl
/-- Individual offset of `inBiqBase fb q k`. -/
theorem inBiqBase_offset (fb q k : ℕ) : inBiqBase fb q k = fb + 4 * q + 2 * k + q * q := rfl
/-- Individual size of `fptStage2Scratch q k`. -/
theorem fptStage2Scratch_offset (q k : ℕ) :
    fptStage2Scratch q k = 4 * q + 2 * k + q * q + q * (2 * k) := rfl

/-- Initial memory frontier of `Memory.State.init I.encode`. -/
theorem BipartiteInstance.init_frontier_eq (I : BipartiteInstance) :
    (Memory.State.init I.encode).frontier =
      initFrontier I.numVerts (@twoM I.n₁ I.n₂ I.G I.decAdj) := by
  let _ := I.decAdj
  change I.encode.length + 1 = 6 + (I.n₁ + I.n₂) + twoM I.G
  rw [I.encode_eq, length_encodeInput]
  omega

/-- Polynomial formula for `fptWorkspace` relative to `cisTop`. -/
theorem fptWorkspace_eq_cisTop_add (n twoM : ℕ) :
    fptWorkspace n twoM = cisTop n twoM + 13 * twoM + 12 * twoM ^ 2 := by
  dsimp only [fptWorkspace, cisTop]; omega

/-- `cisTop n twoM ≤ fptWorkspace n twoM`. -/
theorem cisTop_le_fptWorkspace (n twoM : ℕ) : cisTop n twoM ≤ fptWorkspace n twoM := by
  rw [fptWorkspace_eq_cisTop_add]; omega

end WorkspaceLayout

/-! ### CSR Input Invariant and Basic Range Primitives -/

section RangePrimitives

/-- Invariant asserting that the CSR encoding of `(G, k)` resides in memory addresses
`1 .. 5 + (n₁ + n₂) + twoM G`. -/
@[expose] def CSRLoaded {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (k : ℕ) (s : Memory.State) : Prop :=
  s.mem 1 = n₁ ∧ s.mem 2 = n₂ ∧ s.mem 3 = k ∧ s.mem 4 = twoM G ∧
  (∀ u ≤ n₁ + n₂, s.mem (offBase + u) = csrOff G u) ∧
  (∀ (v : Fin (n₁ + n₂)) (t : ℕ) (ht : t < (adjList G v).length),
    s.mem (edgeBase (n₁ + n₂) + csrOff G v.1 + t) = ((adjList G v)[t]).1)

/-- `CSRLoaded` holds immediately on `Memory.State.init (encodeInput G k)`. -/
theorem csrLoaded_init {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    (k : ℕ) : CSRLoaded G k (Memory.State.init (encodeInput G k)) := by
  let inp := encodeInput G k
  have hmem : ∀ a : ℕ, (Memory.State.init inp).mem (a + 1) = inp.getD a 0 := fun a => by
    change (if a + 1 = 0 then inp.length else inp.getD (a + 1 - 1) 0) = _
    simp
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro u hu
    have hidx : offBase + u = (4 + u) + 1 := by dsimp [offBase]; omega
    rw [hidx, hmem (4 + u)]
    have hlen : 4 + u < inp.length := by
      simp only [inp, length_encodeInput]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    have hpart : inp[4 + u]? = some (csrOff G u) := by
      dsimp only [inp, encodeInput]
      rw [List.append_assoc, List.getElem?_append_right (by simp),
        show 4 + u - ([n₁, n₂, k, twoM G] : List ℕ).length = u by simp,
        List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_range (by omega : u < n₁ + n₂ + 1)]
    have hsome : inp[4 + u]? = some (inp[4 + u]'hlen) := List.getElem?_eq_getElem hlen
    exact Option.some.inj (hsome.symm.trans hpart)
  · intro v t ht
    have hidx : edgeBase (n₁ + n₂) + csrOff G v.1 + t =
        (4 + (n₁ + n₂ + 1) + (csrOff G v.1 + t)) + 1 := by dsimp [edgeBase]; omega
    rw [hidx, hmem]
    have hle := csrOff_add_deg_le G v
    have hoff_lt : csrOff G v.1 + t < twoM G := by omega
    have hlen : 4 + (n₁ + n₂ + 1) + (csrOff G v.1 + t) < inp.length := by
      simp only [inp, length_encodeInput]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    have hpart : inp[4 + (n₁ + n₂ + 1) + (csrOff G v.1 + t)]? =
        some ((csrEdges G)[csrOff G v.1 + t]'(by rw [length_csrEdges]; exact hoff_lt)) := by
      dsimp only [inp, encodeInput]
      rw [List.getElem?_append_right (by simp; omega)]
      have hsub : 4 + (n₁ + n₂ + 1) + (csrOff G v.1 + t) -
          ([n₁, n₂, k, twoM G] ++ (List.range (n₁ + n₂ + 1)).map (csrOff G)).length =
          csrOff G v.1 + t := by simp; omega
      rw [hsub, List.getElem?_eq_getElem (by rw [length_csrEdges]; exact hoff_lt)]
    have hsome : inp[4 + (n₁ + n₂ + 1) + (csrOff G v.1 + t)]? =
        some (inp[4 + (n₁ + n₂ + 1) + (csrOff G v.1 + t)]'hlen) := List.getElem?_eq_getElem hlen
    exact (Option.some.inj (hsome.symm.trans hpart)).trans (getElem_csrEdges G v t ht)

/-- `CSRLoaded` is preserved when all addresses `< initFrontier (n₁ + n₂) (twoM G)` are
unchanged. -/
theorem csrLoaded_of_agree {n₁ n₂ : ℕ} {G : SimpleGraph (Fin n₁ ⊕ Fin n₂)} [DecidableRel G.Adj]
    {k : ℕ} {s t : Memory.State} (hs : CSRLoaded G k s)
    (hag : ∀ a < initFrontier (n₁ + n₂) (twoM G), t.mem a = s.mem a) :
    CSRLoaded G k t := by
  refine ⟨(hag 1 (by dsimp [initFrontier]; omega)).trans hs.1,
    (hag 2 (by dsimp [initFrontier]; omega)).trans hs.2.1,
    (hag 3 (by dsimp [initFrontier]; omega)).trans hs.2.2.1,
    (hag 4 (by dsimp [initFrontier]; omega)).trans hs.2.2.2.1,
    fun u hu => (hag (offBase + u) (by dsimp [offBase, initFrontier]; omega)).trans
      (hs.2.2.2.2.1 u hu),
    fun v j hj => ?_⟩
  have hle := csrOff_add_deg_le G v
  exact (hag _ (by dsimp [edgeBase, initFrontier]; omega)).trans (hs.2.2.2.2.2 v j hj)

/-- `InputFits w (encodeInput G k)` holds whenever `Fits w (5 + n₁ + n₂ + twoM G)` and
`Fits w k`. -/
theorem inputFits_encodeInput {n₁ n₂ : ℕ} (G : SimpleGraph (Fin n₁ ⊕ Fin n₂)) [DecidableRel G.Adj]
    {k w : ℕ} (hlen : Fits w (5 + (n₁ + n₂) + twoM G)) (hk : Fits w k) :
    InputFits w (encodeInput G k) := by
  refine ⟨by rw [length_encodeInput]; exact hlen, fun x hx => ?_⟩
  simp only [encodeInput, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hx
  rcases hx with ((rfl | rfl | rfl | rfl) | ⟨u, hu, rfl⟩) | hx
  · exact hlen.of_le (by omega)
  · exact hlen.of_le (by omega)
  · exact hk
  · exact hlen.of_le (by omega)
  · exact hlen.of_le (by
      have := csrOff_mono G (show u ≤ n₁ + n₂ by omega)
      rw [csrOff_end] at this; omega)
  · unfold csrEdges at hx
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hx
    obtain ⟨_, z, _, rfl⟩ := hx
    exact hlen.of_le (by omega)

/-- Well-formed memory state with frontier at least `fr`. -/
abbrev MemReady (w fr : ℕ) (s : Memory.State) : Prop :=
  Memory.WellFormed w s ∧ fr ≤ s.frontier

/-- Updating a cell below frontier with a fitting value preserves `MemReady`. -/
theorem memReady_write {w fr : ℕ} {s : Memory.State} (hs : MemReady w fr s) (a v : ℕ)
    (hv : Fits w v) : MemReady w fr ⟨Function.update s.mem a v, s.frontier⟩ := by
  refine ⟨⟨hs.1.frontier_fits, fun b => ?_⟩, hs.2⟩
  dsimp only
  by_cases hb : b = a
  · subst hb; simpa using hv
  · rw [Function.update_of_ne hb]; exact hs.1.mem_fits b

/-- Step of `fillRange`: write `val` to `base + idx` and increment `idx`. -/
private def fillStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((base, val), idx) => do
    Memory.write (base + idx) val
    pure (idx + 1)

/-- Fill `len` contiguous cells starting at `base` with `val` for `d = ((base, val), len)`. -/
@[expose] def fillRange (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let _ ← iterate (fun ((base, val), idx) => do
    Memory.write (base + idx) val
    pure (idx + 1)) d.1 d.2 0
  pure ()

private theorem fillStep_realizes :
    Realizes .exact fillStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1.1 + d.2) ∧ Fits w (d.2 + 1)) (fun _ _ => 0) := by
  unfold fillStep
  realize
  · exact h.1
  · exact h.2

/-- Exact-basis realization certificate for `fillRange`. -/
theorem fillRange_realizes :
    Realizes .exact fillRange (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => let ((base, _), len) := d; Fits w (base + len)) (fun _ _ => 0) := by
  change Realizes .exact (fun d : (ℕ × ℕ) × ℕ => do let _ ← iterate fillStep d.1 d.2 0; pure ())
    _ _ _ _
  realize [fillStep_realizes]
  refine iterationSafe_of_stepInv _ _ w d
    (fun rem (idx : ℕ) _ => idx + rem = d.2 ∧ Fits w (d.1.1 + d.2)) ?_ ⟨Nat.zero_add _, h⟩
  intro rem idx t ⟨hsum, hfit⟩
  dsimp only [fillStep]
  simp only [client_simps]
  exact ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩, by omega, hfit⟩

/-- Functional and frame specification for `fillRange`. -/
theorem fillRange_spec (base val len : ℕ) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (fillRange ((base, val), len))
    (∀ i < len, s'.mem (base + i) = val) ∧
    (∀ a, (a < base ∨ base + len ≤ a) → s'.mem a = s.mem a) := by
  intro s'
  have hinv := iterate_invariant_of fillStep (base, val)
    (fun rem (idx : ℕ) t => idx + rem = len ∧
      (∀ i < idx, t.mem (base + i) = val) ∧
      (∀ a, (a < base ∨ base + len ≤ a) → t.mem a = s.mem a))
    (fun rem idx t ⟨hsum, hfill, hfr⟩ => by
      unfold fillStep
      rw [clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      dsimp only
      refine ⟨by omega, fun i hi => ?_, fun a ha => ?_⟩
      · by_cases h : i = idx
        · subst h; simp
        · rw [Function.update_of_ne (by omega)]; exact hfill i (by omega)
      · rw [Function.update_of_ne (by omega)]; exact hfr a ha)
    (n := len) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  dsimp only [s', fillRange]
  rw [StateTransitionSpec.clientState_bind, clientState_pure]
  exact ⟨fun i hi => hinv.2.1 i (by omega), hinv.2.2⟩

/-- `memoryCost` bound for `fillRange`. -/
theorem memoryCost_fillRange_le (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (fillRange d) s ≤ d.2 := by
  change memoryCost (do let _ ← iterate fillStep d.1 d.2 0; pure ()) s ≤ d.2
  have hit := memoryCost_iterate_le_of fillStep 1 d.1
    (fun _ _ => by unfold fillStep; exact le_rfl) d.2 0 s
  exact le_trans (memoryCost_bind_le hit fun _ t => show memoryCost (pure ()) t ≤ 0 from by simp)
    (by omega)

/-- `fillRange` preserves the memory frontier. -/
theorem frontier_fillRange (d : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (fillRange d)).frontier = s.frontier := by
  have hinv := iterate_invariant_of fillStep d.1
    (fun _ (_ : ℕ) t => t.frontier = s.frontier)
    (fun _ _ t ht => by
      unfold fillStep
      rw [clientState_bind_write, clientState_pure]
      exact ht)
    (n := d.2) (a := 0) (s := s) rfl
  dsimp only [fillRange]
  rw [StateTransitionSpec.clientState_bind, clientState_pure]
  exact hinv

/-- `ValidHistory` certificate for `fillRange`. -/
theorem validHistory_fillRange {w fr : ℕ} {d : (ℕ × ℕ) × ℕ} {s : Memory.State}
    (hs : MemReady w fr s) (hend : let ((base, _), len) := d; base + len ≤ fr)
    (hval : let ((_, val), _) := d; Fits w val) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (fillRange d)) := by
  rcases d with ⟨⟨base, val⟩, len⟩
  change (Memory.spec w).ValidHistory s
    ((Memory.spec w).clientHistory s (do let _ ← iterate fillStep (base, val) len 0; pure ()))
  refine validHistory_bind_step
    (validHistory_iterate_nat (Inv := MemReady w fr) len 0 (fun idx hidx t ht => ⟨?_, ?_⟩) hs)
    (validHistory_pure _ _ _)
  · unfold fillStep
    exact validHistory_write_bind (by have := ht.2; dsimp only at hend; omega) hval
      (validHistory_pure _ _ _)
  · unfold fillStep; simp only [client_simps]

/-- Step of `iotaRange`: write `idx` to `base + idx` and increment `idx`. -/
private def iotaStep : ℕ × ℕ → Memory.Prog ℕ
  | (base, idx) => do
    Memory.write (base + idx) idx
    pure (idx + 1)

/-- Write `0, 1, …, len - 1` into `base .. base + len - 1` for `d = (base, len)`. -/
@[expose] def iotaRange (d : ℕ × ℕ) : Memory.Prog Unit := do
  let _ ← iterate (fun (base, idx) => do
    Memory.write (base + idx) idx
    pure (idx + 1)) d.1 d.2 0
  pure ()

private theorem iotaStep_realizes :
    Realizes .exact iotaStep (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1 + d.2) ∧ Fits w (d.2 + 1)) (fun _ _ => 0) := by
  unfold iotaStep
  realize
  · exact h.1
  · exact h.2

/-- Exact-basis realization certificate for `iotaRange`. -/
theorem iotaRange_realizes :
    Realizes .exact iotaRange (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => Fits w (d.1 + d.2)) (fun _ _ => 0) := by
  change Realizes .exact (fun d : ℕ × ℕ => do let _ ← iterate iotaStep d.1 d.2 0; pure ())
    _ _ _ _
  realize [iotaStep_realizes]
  refine iterationSafe_of_stepInv _ _ w d
    (fun rem (idx : ℕ) _ => idx + rem = d.2 ∧ Fits w (d.1 + d.2)) ?_ ⟨Nat.zero_add _, h⟩
  intro rem idx t ⟨hsum, hfit⟩
  dsimp only [iotaStep]
  simp only [client_simps]
  exact ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩, by omega, hfit⟩

/-- Functional and frame specification for `iotaRange`. -/
theorem iotaRange_spec (base len : ℕ) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (iotaRange (base, len))
    (∀ i < len, s'.mem (base + i) = i) ∧
    (∀ a, (a < base ∨ base + len ≤ a) → s'.mem a = s.mem a) := by
  intro s'
  have hinv := iterate_invariant_of iotaStep base
    (fun rem (idx : ℕ) t => idx + rem = len ∧
      (∀ i < idx, t.mem (base + i) = i) ∧
      (∀ a, (a < base ∨ base + len ≤ a) → t.mem a = s.mem a))
    (fun rem idx t ⟨hsum, hfill, hfr⟩ => by
      unfold iotaStep
      rw [clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
      dsimp only
      refine ⟨by omega, fun i hi => ?_, fun a ha => ?_⟩
      · by_cases h : i = idx
        · subst h; simp
        · rw [Function.update_of_ne (by omega)]; exact hfill i (by omega)
      · rw [Function.update_of_ne (by omega)]; exact hfr a ha)
    (n := len) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  dsimp only [s', iotaRange]
  rw [StateTransitionSpec.clientState_bind, clientState_pure]
  exact ⟨fun i hi => hinv.2.1 i (by omega), hinv.2.2⟩

/-- `memoryCost` bound for `iotaRange`. -/
theorem memoryCost_iotaRange_le (d : ℕ × ℕ) (s : Memory.State) :
    memoryCost (iotaRange d) s ≤ d.2 := by
  change memoryCost (do let _ ← iterate iotaStep d.1 d.2 0; pure ()) s ≤ d.2
  have hit := memoryCost_iterate_le_of iotaStep 1 d.1
    (fun _ _ => by unfold iotaStep; exact le_rfl) d.2 0 s
  exact le_trans (memoryCost_bind_le hit fun _ t => show memoryCost (pure ()) t ≤ 0 from by simp)
    (by omega)

/-- `iotaRange` preserves the memory frontier. -/
theorem frontier_iotaRange (d : ℕ × ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientState s (iotaRange d)).frontier = s.frontier := by
  have hinv := iterate_invariant_of iotaStep d.1
    (fun _ (_ : ℕ) t => t.frontier = s.frontier)
    (fun _ _ t ht => by
      unfold iotaStep
      rw [clientState_bind_write, clientState_pure]
      exact ht)
    (n := d.2) (a := 0) (s := s) rfl
  dsimp only [iotaRange]
  rw [StateTransitionSpec.clientState_bind, clientState_pure]
  exact hinv

/-- `ValidHistory` certificate for `iotaRange`. -/
theorem validHistory_iotaRange {w fr : ℕ} {d : ℕ × ℕ} {s : Memory.State}
    (hs : MemReady w fr s) (hend : d.1 + d.2 ≤ fr) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (iotaRange d)) := by
  rcases d with ⟨base, len⟩
  change (Memory.spec w).ValidHistory s
    ((Memory.spec w).clientHistory s (do let _ ← iterate iotaStep base len 0; pure ()))
  refine validHistory_bind_step
    (validHistory_iterate_nat (Inv := MemReady w fr) len 0 (fun idx hidx t ht => ⟨?_, ?_⟩) hs)
    (validHistory_pure _ _ _)
  · unfold iotaStep
    exact validHistory_write_bind (by have := ht.2; dsimp only at hend; omega)
      (ht.1.frontier_fits.of_le (by have := ht.2; dsimp only at hend; omega))
      (validHistory_pure _ _ _)
  · unfold iotaStep; simp only [client_simps]

end RangePrimitives

end Papers.arxiv_2505_05213
