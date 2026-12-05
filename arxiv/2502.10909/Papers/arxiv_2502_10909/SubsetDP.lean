module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Fedor V. Fomin, Tanmay
   Inamdar, Saket Saurabh, "Exponential-Time Approximation (Schemes) for Vertex-Ordering
   Problems", arXiv:2502.10909, https://arxiv.org/abs/2502.10909. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10909.CostModel
public import Papers.arxiv_2502_10909.OrderingObjectives
import Mathlib.Tactic.Ring

/-!
# Exact Subset-Ordering Dynamic Programming (Held–Karp / BFK+12)

This module implements the unified layer-by-layer subset-ordering dynamic programming engine
used across Sections 2–4 of `arXiv:2502.10909` (citing Bodlaender–Fomin–Koster–Kratsch–Thilikos
[BFK+12] and Held–Karp [HK61]):

* `appendVertex` and `peelLast` (`lastVertex`, `initOrdering`) decompose any ordering of a
  nonempty subset `S : Finset V` into its prefix on `S.erase v` and its final vertex `v ∈ S`.
* `subsetOrderCost` and `subsetOrderDP` solve any monotone subset-ordering Bellman recurrence
  `dp(S) = min_{v ∈ S} op(dp(S \ {v}), stepCost(S, v))` simultaneously for all subsets `S` of
  size `≤ s`, in operational time `subsetDPStepCost n s wmax = O*(∑_{j ≤ s} C(n, j) · log w_max)`.
* Four exact instantiations:
  1. `wfasSubsetDP`: exact Weighted Feedback Arc Set on every induced subgraph `G[S]` (`|S| ≤ s`),
     and `wfasExactDP` on all of `G`.
  2. `wdcwExactDP`: exact Weighted Directed Cutwidth on `G` in `O*(2^n · log w_max)`.
  3. `wdolaExactDP` and `wolaExactDP`: exact Weighted Directed & Undirected OLA on `G` in
     `O*(2^n · log w_max)`.
  4. `prefDPWSubsetDP`: optimal prefix Directed Pathwidth ordering for every subset `S` (`|S| ≤ s`)
     and `dpwExactDP`: unconditional exact Directed Pathwidth on `G` in `O*(2^n)`.
-/

public section

namespace Papers.arxiv_2502_10909

open Finset

/-- Local decidability instance for adjacency in `inducedDigraph`. -/
local instance instDecRelInducedDP {V : Type*} (G : Digraph V) [DecidableRel G.Adj]
    (S : Finset V) : DecidableRel (inducedDigraph G S).Adj := decRelInduced G S

/-- Local decidability instance for adjacency in `bidirect`. -/
local instance instDecRelBidirectDP {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (bidirect G).Adj := decRelBidirect G

section GenericSubsetDP

variable {V : Type*} [DecidableEq V]

/-- Append a vertex `v ∈ S` at the last position (`|S| - 1`) after an ordering `π'` of
`S.erase v`. -/
def appendVertex (S : Finset V) (v : V) (hv : v ∈ S)
    (π' : VertexOrdering {x : V // x ∈ S.erase v}) : VertexOrdering {x : V // x ∈ S} where
  toFun x :=
    if hx : x.1 = v then
      ⟨S.card - 1, by
        rw [Fintype.card_coe]
        exact Nat.sub_lt (Finset.card_pos.mpr ⟨v, hv⟩) one_pos⟩
    else
      ⟨(π' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).val, by
        have hlt := (π' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).isLt
        have hcardE : Fintype.card {y : V // y ∈ S.erase v} = S.card - 1 := by
          rw [Fintype.card_coe, Finset.card_erase_of_mem hv]
        have hcardS : Fintype.card {y : V // y ∈ S} = S.card := Fintype.card_coe S
        have hpos := Finset.card_pos.mpr ⟨v, hv⟩
        omega⟩
  invFun i :=
    if hi : i.val < Fintype.card {x : V // x ∈ S.erase v} then
      let y := π'.symm ⟨i.val, hi⟩
      ⟨y.1, Finset.mem_of_mem_erase y.2⟩
    else
      ⟨v, hv⟩
  left_inv x := by
    have hcardE : Fintype.card {y : V // y ∈ S.erase v} = S.card - 1 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem hv]
    by_cases hx : x.1 = v
    · simp only [hx, ↓reduceDIte]
      have hnot : ¬(S.card - 1 < Fintype.card {y : V // y ∈ S.erase v}) := by omega
      simp only [hnot, ↓reduceDIte]
      exact Subtype.ext hx.symm
    · simp only [hx, ↓reduceDIte]
      have hlt : (π' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).val <
          Fintype.card {y : V // y ∈ S.erase v} :=
        (π' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).isLt
      simp only [hlt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  right_inv i := by
    have hcardS : Fintype.card {y : V // y ∈ S} = S.card := Fintype.card_coe S
    have hcardE : Fintype.card {y : V // y ∈ S.erase v} = S.card - 1 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem hv]
    by_cases hi : i.val < Fintype.card {y : V // y ∈ S.erase v}
    · simp only [hi, ↓reduceDIte]
      have hne : (π'.symm ⟨i.val, hi⟩).1 ≠ v := (Finset.mem_erase.mp (π'.symm ⟨i.val, hi⟩).2).1
      simp only [hne, ↓reduceDIte]
      ext
      simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp only [hi, ↓reduceDIte]
      ext
      dsimp only
      have hbd := i.isLt
      omega

theorem appendVertex_apply_last (S : Finset V) (v : V) (hv : v ∈ S)
    (π' : VertexOrdering {x : V // x ∈ S.erase v}) :
    (appendVertex S v hv π' ⟨v, hv⟩).val = S.card - 1 := by
  simp [appendVertex]

theorem appendVertex_apply_ne (S : Finset V) (v : V) (hv : v ∈ S)
    (π' : VertexOrdering {x : V // x ∈ S.erase v}) {x : {y : V // y ∈ S}} (hx : x.1 ≠ v) :
    (appendVertex S v hv π' x).val = (π' ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).val := by
  simp [appendVertex, hx]

omit [DecidableEq V] in
/-- The last vertex of a nonempty subset `S` under ordering `πS`. -/
def lastVertex (S : Finset V) (h : S.Nonempty) (πS : VertexOrdering {x : V // x ∈ S}) : V :=
  (πS.symm ⟨S.card - 1, by rw [Fintype.card_coe]; exact Nat.sub_lt h.card_pos one_pos⟩).1

omit [DecidableEq V] in
theorem lastVertex_mem (S : Finset V) (h : S.Nonempty) (πS : VertexOrdering {x : V // x ∈ S}) :
    lastVertex S h πS ∈ S :=
  (πS.symm ⟨S.card - 1, by rw [Fintype.card_coe]; exact Nat.sub_lt h.card_pos one_pos⟩).2

omit [DecidableEq V] in
theorem lastVertex_pos (S : Finset V) (h : S.Nonempty) (πS : VertexOrdering {x : V // x ∈ S}) :
    (πS ⟨lastVertex S h πS, lastVertex_mem S h πS⟩).val = S.card - 1 := by
  have heq : (⟨lastVertex S h πS, lastVertex_mem S h πS⟩ : {x : V // x ∈ S}) =
      πS.symm ⟨S.card - 1, by rw [Fintype.card_coe]; exact Nat.sub_lt h.card_pos one_pos⟩ := rfl
  rw [heq, Equiv.apply_symm_apply]

/-- The ordering on `S.erase (lastVertex S h πS)` obtained by dropping the last vertex of `πS`. -/
def initOrdering (S : Finset V) (h : S.Nonempty) (πS : VertexOrdering {x : V // x ∈ S}) :
    VertexOrdering {x : V // x ∈ S.erase (lastVertex S h πS)} where
  toFun x :=
    ⟨(πS ⟨x.1, Finset.mem_of_mem_erase x.2⟩).val, by
      have hcardE : Fintype.card {y : V // y ∈ S.erase (lastVertex S h πS)} = S.card - 1 := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (lastVertex_mem S h πS)]
      have hbd : (πS ⟨x.1, Finset.mem_of_mem_erase x.2⟩).val < S.card := by
        simpa [Fintype.card_coe] using (πS ⟨x.1, Finset.mem_of_mem_erase x.2⟩).isLt
      have hne : (πS ⟨x.1, Finset.mem_of_mem_erase x.2⟩).val ≠ S.card - 1 := by
        intro heq
        have h1 : πS ⟨x.1, Finset.mem_of_mem_erase x.2⟩ =
            πS ⟨lastVertex S h πS, lastVertex_mem S h πS⟩ := by
          ext; rw [heq, lastVertex_pos]
        have h2 := congrArg Subtype.val (πS.injective h1)
        exact (Finset.mem_erase.mp x.2).1 h2
      omega⟩
  invFun i :=
    let hiS : i.val < Fintype.card {y : V // y ∈ S} := by
      have hcardE : Fintype.card {y : V // y ∈ S.erase (lastVertex S h πS)} = S.card - 1 := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (lastVertex_mem S h πS)]
      have hcardS : Fintype.card {y : V // y ∈ S} = S.card := Fintype.card_coe S
      have := i.isLt; omega
    let y := πS.symm ⟨i.val, hiS⟩
    ⟨y.1, Finset.mem_erase.mpr ⟨by
      intro heq
      have hcardE : Fintype.card {z : V // z ∈ S.erase (lastVertex S h πS)} = S.card - 1 := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (lastVertex_mem S h πS)]
      have h1 : (πS y).val = S.card - 1 := by
        have hy : y = ⟨lastVertex S h πS, lastVertex_mem S h πS⟩ := Subtype.ext heq
        rw [hy, lastVertex_pos]
      have h2 : (πS y).val = i.val := by simp [y]
      have := i.isLt; omega, y.2⟩⟩
  left_inv x := by
    ext; dsimp only; simp only [Fin.eta, Equiv.symm_apply_apply]
  right_inv i := by
    ext; dsimp only; simp only [Subtype.coe_eta, Equiv.apply_symm_apply]

theorem appendVertex_initOrdering (S : Finset V) (h : S.Nonempty)
    (πS : VertexOrdering {x : V // x ∈ S}) :
    appendVertex S (lastVertex S h πS) (lastVertex_mem S h πS) (initOrdering S h πS) = πS := by
  ext x
  by_cases hx : x.1 = lastVertex S h πS
  · have hx' : x = ⟨lastVertex S h πS, lastVertex_mem S h πS⟩ := Subtype.ext hx
    rw [hx', appendVertex_apply_last, lastVertex_pos]
  · rw [appendVertex_apply_ne _ _ _ _ hx]
    rfl

theorem lastVertex_appendVertex (S : Finset V) (v : V) (hv : v ∈ S)
    (π' : VertexOrdering {x : V // x ∈ S.erase v}) :
    lastVertex S ⟨v, hv⟩ (appendVertex S v hv π') = v := by
  have h1 : (appendVertex S v hv π') ⟨v, hv⟩ =
      ⟨S.card - 1, by
        rw [Fintype.card_coe]
        exact Nat.sub_lt (Finset.card_pos.mpr ⟨v, hv⟩) one_pos⟩ :=
    Fin.ext (appendVertex_apply_last S v hv π')
  dsimp only [lastVertex]
  rw [← h1, Equiv.symm_apply_apply]

theorem initOrdering_appendVertex (S : Finset V) (v : V) (hv : v ∈ S)
    (π' : VertexOrdering {x : V // x ∈ S.erase v})
    (y : V) (hy1 : y ∈ S.erase (lastVertex S ⟨v, hv⟩ (appendVertex S v hv π')))
    (hy2 : y ∈ S.erase v) :
    (initOrdering S ⟨v, hv⟩ (appendVertex S v hv π') ⟨y, hy1⟩).val =
      (π' ⟨y, hy2⟩).val :=
  appendVertex_apply_ne S v hv π' (Finset.mem_erase.mp hy2).1

theorem map_prefixSet_appendVertex_lt (S : Finset V) (v : V) (hv : v ∈ S)
    (π' : VertexOrdering {x : V // x ∈ S.erase v}) {k : ℕ} (hk : k < S.card) :
    (prefixSet (appendVertex S v hv π') k).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (prefixSet π' k).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext y
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, mem_prefixSet]
  constructor
  · rintro ⟨w, hwS, hwlt, rfl⟩
    by_cases hweq : w = v
    · subst hweq
      rw [appendVertex_apply_last] at hwlt
      omega
    · refine ⟨w, Finset.mem_erase.mpr ⟨hweq, hwS⟩, ?_, rfl⟩
      rwa [appendVertex_apply_ne S v hv π' hweq] at hwlt
  · rintro ⟨w, hwE, hwlt, rfl⟩
    have hne : w ≠ v := (Finset.mem_erase.mp hwE).1
    have hwS : w ∈ S := Finset.mem_of_mem_erase hwE
    refine ⟨w, hwS, ?_, rfl⟩
    rwa [appendVertex_apply_ne S v hv π' hne]

theorem map_prefixSet_appendVertex_card (S : Finset V) (v : V) (hv : v ∈ S)
    (π' : VertexOrdering {x : V // x ∈ S.erase v}) :
    (prefixSet (appendVertex S v hv π') S.card).map ⟨Subtype.val, Subtype.val_injective⟩ = S := by
  ext y
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, mem_prefixSet]
  constructor
  · rintro ⟨w, hwS, _, rfl⟩; exact hwS
  · intro hyS
    refine ⟨y, hyS, ?_, rfl⟩
    simpa [Fintype.card_coe] using (appendVertex S v hv π' ⟨y, hyS⟩).isLt

/-- Generic subset-ordering objective evaluated by peeling off the last vertex recursively. -/
def subsetOrderCost (op : ℕ → ℕ → ℕ) (stepCost : Finset V → V → ℕ)
    (S : Finset V) (πS : VertexOrdering {x : V // x ∈ S}) : ℕ :=
  if h : S.Nonempty then
    op (subsetOrderCost op stepCost (S.erase (lastVertex S h πS)) (initOrdering S h πS))
      (stepCost S (lastVertex S h πS))
  else
    0
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem (lastVertex_mem S h πS)

theorem subsetOrderCost_empty (op : ℕ → ℕ → ℕ) (stepCost : Finset V → V → ℕ)
    (πS : VertexOrdering {x : V // x ∈ (∅ : Finset V)}) :
    subsetOrderCost op stepCost ∅ πS = 0 := by
  rw [subsetOrderCost]
  simp

private theorem subsetOrderCost_eq_of_val_eq (op : ℕ → ℕ → ℕ) (stepCost : Finset V → V → ℕ) :
    ∀ (k : ℕ) (S : Finset V), S.card = k →
      ∀ (π₁ π₂ : VertexOrdering {x : V // x ∈ S}),
        (∀ x, (π₁ x).val = (π₂ x).val) →
        subsetOrderCost op stepCost S π₁ = subsetOrderCost op stepCost S π₂ := by
  intro k
  induction k with
  | zero =>
    intro S hcard π₁ π₂ _
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    rw [subsetOrderCost_empty, subsetOrderCost_empty]
  | succ k ih =>
    intro S hcard π₁ π₂ heq
    have hπ : π₁ = π₂ := by ext x; exact heq x
    rw [hπ]

theorem subsetOrderCost_appendVertex (op : ℕ → ℕ → ℕ) (stepCost : Finset V → V → ℕ)
    (S : Finset V) (v : V) (hv : v ∈ S)
    (π' : VertexOrdering {x : V // x ∈ S.erase v}) :
    subsetOrderCost op stepCost S (appendVertex S v hv π') =
      op (subsetOrderCost op stepCost (S.erase v) π') (stepCost S v) := by
  rw [subsetOrderCost]
  have hne : S.Nonempty := ⟨v, hv⟩
  rw [dite_eq_left hne]
  have hlast : lastVertex S hne (appendVertex S v hv π') = v :=
    lastVertex_appendVertex S v hv π'
  congr 1
  · generalize_proofs hp
    have hsub : ∀ (S₁ S₂ : Finset V) (hS : S₁ = S₂)
        (π₁ : VertexOrdering {x : V // x ∈ S₁}) (π₂ : VertexOrdering {x : V // x ∈ S₂}),
        (∀ x : {y : V // y ∈ S₁}, (π₁ x).val = (π₂ ⟨x.1, hS ▸ x.2⟩).val) →
        subsetOrderCost op stepCost S₁ π₁ = subsetOrderCost op stepCost S₂ π₂ := by
      intro S₁ S₂ hS π₁ π₂ hval
      subst hS
      exact subsetOrderCost_eq_of_val_eq op stepCost S₁.card S₁ rfl π₁ π₂ hval
    exact hsub _ _ (by rw [hlast]) _ π' fun x ↦
      initOrdering_appendVertex S v hv π' x.1 x.2 (by simpa only [hlast] using x.2)
  · rw [hlast]

/-- Generic subset-ordering dynamic programming solver: for every subset `S`, recursively selects
the final vertex `v ∈ S` minimizing `op (dp(S \ {v})) (stepCost S v)`. -/
noncomputable def subsetOrderDP (op : ℕ → ℕ → ℕ) (stepCost : Finset V → V → ℕ)
    (S : Finset V) : VertexOrdering {x : V // x ∈ S} :=
  if h : S.Nonempty then
    let f : {v : V // v ∈ S} → ℕ := fun v ↦
      op (subsetOrderCost op stepCost (S.erase v.1) (subsetOrderDP op stepCost (S.erase v.1)))
        (stepCost S v.1)
    let hne_attach : S.attach.Nonempty := by
      obtain ⟨v, hv⟩ := h
      exact ⟨⟨v, hv⟩, Finset.mem_attach S ⟨v, hv⟩⟩
    let vstar : {v : V // v ∈ S} := (Finset.exists_min_image S.attach f hne_attach).choose
    appendVertex S vstar.1 vstar.2 (subsetOrderDP op stepCost (S.erase vstar.1))
  else
    { toFun := fun x ↦ False.elim (h ⟨x.1, x.2⟩)
      invFun := fun i ↦ by
        have h0 : Fintype.card {x : V // x ∈ S} = 0 := by
          rw [Fintype.card_coe, Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)]
        have hi := i.isLt
        omega
      left_inv := fun x ↦ False.elim (h ⟨x.1, x.2⟩)
      right_inv := fun i ↦ by
        have h0 : Fintype.card {x : V // x ∈ S} = 0 := by
          rw [Fintype.card_coe, Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)]
        have hi := i.isLt
        omega }
termination_by S.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem v.2
  · exact Finset.card_erase_lt_of_mem (Finset.exists_min_image S.attach f hne_attach).choose.2

/-- Exact optimality of `subsetOrderDP` whenever `op` is monotone in its first argument. -/
theorem subsetOrderDP_le (op : ℕ → ℕ → ℕ)
    (hop : ∀ a b c : ℕ, a ≤ b → op a c ≤ op b c)
    (stepCost : Finset V → V → ℕ) :
    ∀ (k : ℕ) (S : Finset V), S.card = k →
      ∀ (πS : VertexOrdering {x : V // x ∈ S}),
        subsetOrderCost op stepCost S (subsetOrderDP op stepCost S) ≤
          subsetOrderCost op stepCost S πS := by
  intro k
  induction k with
  | zero =>
    intro S hcard πS
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    rw [subsetOrderCost_empty, subsetOrderCost_empty]
  | succ k ih =>
    intro S hcard πS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let v := lastVertex S hne πS
    have hv : v ∈ S := lastVertex_mem S hne πS
    have hcardE : (S.erase v).card = k := by
      rw [Finset.card_erase_of_mem hv, hcard]; omega
    let f : {u : V // u ∈ S} → ℕ := fun u ↦
      op (subsetOrderCost op stepCost (S.erase u.1) (subsetOrderDP op stepCost (S.erase u.1)))
        (stepCost S u.1)
    have hne_attach : S.attach.Nonempty := ⟨⟨v, hv⟩, Finset.mem_attach S ⟨v, hv⟩⟩
    let hmin := (Finset.exists_min_image S.attach f hne_attach).choose_spec
    let vstar := (Finset.exists_min_image S.attach f hne_attach).choose
    have hdp_eq : subsetOrderDP op stepCost S =
        appendVertex S vstar.1 vstar.2 (subsetOrderDP op stepCost (S.erase vstar.1)) := by
      conv_lhs => rw [subsetOrderDP]
      rw [dite_eq_left hne]
    rw [hdp_eq, subsetOrderCost_appendVertex]
    have hmin_v : f vstar ≤ f ⟨v, hv⟩ := hmin.2 ⟨v, hv⟩ (Finset.mem_attach S ⟨v, hv⟩)
    have hih : subsetOrderCost op stepCost (S.erase v) (subsetOrderDP op stepCost (S.erase v)) ≤
        subsetOrderCost op stepCost (S.erase v) (initOrdering S hne πS) :=
      ih (S.erase v) hcardE (initOrdering S hne πS)
    have hrhs : subsetOrderCost op stepCost S πS =
        op (subsetOrderCost op stepCost (S.erase v) (initOrdering S hne πS)) (stepCost S v) := by
      conv_lhs => rw [subsetOrderCost]
      rw [dite_eq_left hne]
    rw [hrhs]
    exact hmin_v.trans (hop _ _ (stepCost S v) hih)

theorem subsetOrderDP_optimal (op : ℕ → ℕ → ℕ)
    (hop : ∀ a b c : ℕ, a ≤ b → op a c ≤ op b c)
    (stepCost : Finset V → V → ℕ) (S : Finset V) (πS : VertexOrdering {x : V // x ∈ S}) :
    subsetOrderCost op stepCost S (subsetOrderDP op stepCost S) ≤
      subsetOrderCost op stepCost S πS :=
  subsetOrderDP_le op hop stepCost S.card S rfl πS

end GenericSubsetDP

/-! ## Four Exact Instantiations: WFAS, WDCW, WDOLA/WOLA, and Prefix/Exact DPW -/

section Instantiations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical transport between `VertexOrdering {x : V // x ∈ Finset.univ}` and
`VertexOrdering V`. -/
def univOrderingToFull (π : VertexOrdering {x : V // x ∈ (Finset.univ : Finset V)}) :
    VertexOrdering V :=
  (Equiv.subtypeUnivEquiv Finset.mem_univ).symm.trans
    (π.trans (finCongr (by rw [Fintype.card_coe, Finset.card_univ])))

/-- Inverse transport from `VertexOrdering V` to
`VertexOrdering {x : V // x ∈ Finset.univ}`. -/
def fullOrderingToUniv (π : VertexOrdering V) :
    VertexOrdering {x : V // x ∈ (Finset.univ : Finset V)} :=
  (Equiv.subtypeUnivEquiv Finset.mem_univ).trans
    (π.trans (finCongr (by rw [Fintype.card_coe, Finset.card_univ])))

omit [DecidableEq V] in
theorem univOrderingToFull_val (π : VertexOrdering {x : V // x ∈ (Finset.univ : Finset V)})
    (v : V) : (univOrderingToFull π v).val = (π ⟨v, Finset.mem_univ v⟩).val := by
  simp [univOrderingToFull]

omit [DecidableEq V] in
theorem fullOrderingToUniv_val (π : VertexOrdering V)
    (x : {v : V // v ∈ (Finset.univ : Finset V)}) :
    (fullOrderingToUniv π x).val = (π x.1).val := by
  simp [fullOrderingToUniv]

/-! ### 1. Exact Subset-Ordering DP for Weighted Feedback Arc Set -/

/-- Incremental WFAS transition cost when placing `v` last in `S`: sum of weights of arcs
`(v, y)` with `y ∈ S.erase v`. -/
def wfasStepCost (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (S : Finset V) (v : V) : ℕ :=
  ∑ y ∈ S.erase v, if G.Adj v y then w v y else 0

omit [Fintype V] in
theorem wfasCost_appendVertex (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (S : Finset V) (v : V) (hv : v ∈ S)
    (π' : VertexOrdering {x : V // x ∈ S.erase v}) :
    wfasCost (inducedDigraph G S) (fun a b ↦ w a.1 b.1) (appendVertex S v hv π') =
      wfasCost (inducedDigraph G (S.erase v)) (fun a b ↦ w a.1 b.1) π' +
        wfasStepCost G w S v := by
  let π := appendVertex S v hv π'
  let A1 := (backwardArcs (inducedDigraph G S) π).filter fun e ↦ e.1.1 ≠ v
  let A2 := (backwardArcs (inducedDigraph G S) π).filter fun e ↦ e.1.1 = v
  have hpart : backwardArcs (inducedDigraph G S) π = A1 ∪ A2 := by
    ext e; simp only [A1, A2, Finset.mem_union, Finset.mem_filter]
    by_cases h : e.1.1 = v <;> simp [h]
  have hdisj : Disjoint A1 A2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  have hsum : wfasCost (inducedDigraph G S) (fun a b ↦ w a.1 b.1) π =
      (∑ e ∈ A1, w e.1.1 e.2.1) + (∑ e ∈ A2, w e.1.1 e.2.1) := by
    rw [wfasCost_eq_sum, hpart, Finset.sum_union hdisj]
  rw [hsum]
  congr 1
  · rw [wfasCost_eq_sum]
    refine (Finset.sum_bij
      (fun e _ ↦ (⟨e.1.1, Finset.mem_of_mem_erase e.1.2⟩, ⟨e.2.1, Finset.mem_of_mem_erase e.2.2⟩))
      (fun e he ↦ ?_)
      (fun a _ b _ h ↦ Prod.ext (Subtype.ext (congrArg (fun p ↦ p.1.1) h))
        (Subtype.ext (congrArg (fun p ↦ p.2.1) h)))
      (fun e he ↦ ?_) (fun _ _ ↦ rfl)).symm
    · simp only [mem_backwardArcs, Digraph.induce_adj] at he
      have h1ne : e.1.1 ≠ v := (Finset.mem_erase.mp e.1.2).1
      have h2ne : e.2.1 ≠ v := (Finset.mem_erase.mp e.2.2).1
      simp only [A1, Finset.mem_filter, mem_backwardArcs, Digraph.induce_adj]
      refine ⟨⟨he.1, Fin.lt_def.mpr ?_⟩, h1ne⟩
      dsimp only [π]
      rw [appendVertex_apply_ne S v hv π' h2ne, appendVertex_apply_ne S v hv π' h1ne]
      exact Fin.lt_def.mp he.2
    · simp only [A1, Finset.mem_filter, mem_backwardArcs, Digraph.induce_adj] at he
      rcases he with ⟨⟨hadj, hlt⟩, h1ne⟩
      have h2ne : e.2.1 ≠ v := by
        intro h2eq
        have hltv := Fin.lt_def.mp hlt
        dsimp only [π] at hltv
        have he2 : e.2 = ⟨v, hv⟩ := Subtype.ext h2eq
        rw [he2, appendVertex_apply_last, appendVertex_apply_ne S v hv π' h1ne] at hltv
        have hbd := (π' ⟨e.1.1, Finset.mem_erase.mpr ⟨h1ne, e.1.2⟩⟩).isLt
        have hcardE : Fintype.card {y : V // y ∈ S.erase v} = S.card - 1 := by
          rw [Fintype.card_coe, Finset.card_erase_of_mem hv]
        omega
      refine ⟨(⟨e.1.1, Finset.mem_erase.mpr ⟨h1ne, e.1.2⟩⟩,
        ⟨e.2.1, Finset.mem_erase.mpr ⟨h2ne, e.2.2⟩⟩), ?_,
        Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩
      simp only [mem_backwardArcs, Digraph.induce_adj]
      refine ⟨hadj, Fin.lt_def.mpr ?_⟩
      have hltv := Fin.lt_def.mp hlt
      dsimp only [π] at hltv
      rw [appendVertex_apply_ne S v hv π' h2ne, appendVertex_apply_ne S v hv π' h1ne] at hltv
      exact hltv
  · rw [wfasStepCost, ← Finset.sum_filter]
    refine Finset.sum_bij (fun e _ ↦ e.2.1) (fun e he ↦ ?_) (fun a ha b hb h ↦ ?_)
      (fun y hy ↦ ?_) (fun e he ↦ ?_)
    · simp only [A2, Finset.mem_filter, mem_backwardArcs, Digraph.induce_adj] at he
      rcases he with ⟨⟨hadj, hlt⟩, h1eq⟩
      have h2ne : e.2.1 ≠ v := by
        intro h2eq
        have heq : e.1 = e.2 := Subtype.ext (h1eq.trans h2eq.symm)
        rw [heq] at hlt
        exact lt_irrefl _ hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2ne, e.2.2⟩, h1eq ▸ hadj⟩
    · simp only [A2, Finset.mem_filter] at ha hb
      exact Prod.ext (Subtype.ext (ha.2.trans hb.2.symm)) (Subtype.ext h)
    · simp only [Finset.mem_filter, Finset.mem_erase] at hy
      rcases hy with ⟨⟨hyne, hyS⟩, hadj⟩
      refine ⟨(⟨v, hv⟩, ⟨y, hyS⟩), ?_, rfl⟩
      simp only [A2, Finset.mem_filter, mem_backwardArcs, Digraph.induce_adj, and_true]
      refine ⟨hadj, Fin.lt_def.mpr ?_⟩
      dsimp only [π]
      rw [appendVertex_apply_last, appendVertex_apply_ne S v hv π' hyne]
      have hbd := (π' ⟨y, Finset.mem_erase.mpr ⟨hyne, hyS⟩⟩).isLt
      have hcardE : Fintype.card {z : V // z ∈ S.erase v} = S.card - 1 := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem hv]
      omega
    · simp only [A2, Finset.mem_filter] at he
      rw [he.2]

omit [Fintype V] in
private theorem subsetOrderCost_eq_of_append (combine : ℕ → ℕ → ℕ) (step : Finset V → V → ℕ)
    (f : (S : Finset V) → VertexOrdering {x : V // x ∈ S} → ℕ)
    (hempty : ∀ πS : VertexOrdering {x : V // x ∈ (∅ : Finset V)}, f ∅ πS = 0)
    (happend : ∀ (S : Finset V) (v : V) (hv : v ∈ S)
      (π' : VertexOrdering {x : V // x ∈ S.erase v}),
      f S (appendVertex S v hv π') = combine (f (S.erase v) π') (step S v)) :
    ∀ (k : ℕ) (S : Finset V), S.card = k →
      ∀ (πS : VertexOrdering {x : V // x ∈ S}),
        subsetOrderCost combine step S πS = f S πS := by
  intro k
  induction k with
  | zero =>
    intro S hcard πS
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    rw [subsetOrderCost_empty, hempty]
  | succ k ih =>
    intro S hcard πS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let v := lastVertex S hne πS
    have hv : v ∈ S := lastVertex_mem S hne πS
    have hcardE : (S.erase v).card = k := by rw [Finset.card_erase_of_mem hv, hcard]; omega
    conv_lhs => rw [← appendVertex_initOrdering S hne πS]
    conv_rhs => rw [← appendVertex_initOrdering S hne πS]
    rw [subsetOrderCost_appendVertex, happend, ih (S.erase v) hcardE]

omit [Fintype V] in
theorem subsetOrderCost_eq_wfasCost (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    ∀ (k : ℕ) (S : Finset V), S.card = k →
      ∀ (πS : VertexOrdering {x : V // x ∈ S}),
        subsetOrderCost (· + ·) (wfasStepCost G w) S πS =
          wfasCost (inducedDigraph G S) (fun a b ↦ w a.1 b.1) πS :=
  subsetOrderCost_eq_of_append (· + ·) (wfasStepCost G w)
    (fun S πS ↦ wfasCost (inducedDigraph G S) (fun a b ↦ w a.1 b.1) πS)
    (fun πS ↦ by
      rw [wfasCost_eq_sum]
      have hempty : backwardArcs (inducedDigraph G ∅) πS = ∅ := by
        ext ⟨a, b⟩; exact False.elim (Finset.notMem_empty a.1 a.2)
      simp [hempty])
    (fun S v hv π' ↦ wfasCost_appendVertex G w S v hv π')

/-- Exact subset-ordering DP for Weighted Feedback Arc Set: returns an optimal ordering of
`G[S]` for every subset `S : Finset V`. Computing the table for all `|S| ≤ s` takes
`subsetDPStepCost (Fintype.card V) s (maxArcWeight G w)` steps. -/
noncomputable def wfasSubsetDP (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (S : Finset V) : VertexOrdering {x : V // x ∈ S} :=
  subsetOrderDP (· + ·) (wfasStepCost G w) S

omit [Fintype V] in
theorem wfasSubsetDP_optimal (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (S : Finset V) :
    wfasCost (inducedDigraph G S) (fun a b ↦ w a.1 b.1) (wfasSubsetDP G w S) =
      optWFAS (inducedDigraph G S) (fun a b ↦ w a.1 b.1) := by
  refine le_antisymm ?_ (optWFAS_le _ _ _)
  obtain ⟨πopt, hπopt⟩ := exists_optWFAS (inducedDigraph G S) (fun a b ↦ w a.1 b.1)
  rw [← hπopt, ← subsetOrderCost_eq_wfasCost G w S.card S rfl,
    ← subsetOrderCost_eq_wfasCost G w S.card S rfl]
  exact subsetOrderDP_optimal (· + ·) (fun _ _ _ h ↦ Nat.add_le_add_right h _)
    (wfasStepCost G w) S πopt

/-- Exact Weighted Feedback Arc Set DP on the full digraph `G` in
`subsetDPStepCost (Fintype.card V) (Fintype.card V) (maxArcWeight G w)` steps. -/
noncomputable def wfasExactDP (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    VertexOrdering V :=
  univOrderingToFull (wfasSubsetDP G w Finset.univ)

omit [DecidableEq V] in
theorem wfasCost_univOrderingToFull (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (π : VertexOrdering {x : V // x ∈ (Finset.univ : Finset V)}) :
    wfasCost G w (univOrderingToFull π) =
      wfasCost (inducedDigraph G Finset.univ) (fun a b ↦ w a.1 b.1) π := by
  rw [wfasCost_eq_sum, wfasCost_eq_sum]
  refine (Finset.sum_bij (fun e _ ↦ (e.1.1, e.2.1)) (fun e he ↦ ?_)
    (fun a _ b _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (congrArg Prod.snd h)))
    (fun e he ↦ ?_) (fun _ _ ↦ rfl)).symm
  · simp only [mem_backwardArcs, Digraph.induce_adj, Fin.lt_def] at he ⊢
    rw [univOrderingToFull_val, univOrderingToFull_val]
    exact he
  · simp only [mem_backwardArcs, Fin.lt_def] at he
    refine ⟨(⟨e.1, Finset.mem_univ _⟩, ⟨e.2, Finset.mem_univ _⟩), ?_, rfl⟩
    simp only [mem_backwardArcs, Digraph.induce_adj, Fin.lt_def]
    rw [univOrderingToFull_val, univOrderingToFull_val] at he
    exact he

theorem wfasExactDP_optimal (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    wfasCost G w (wfasExactDP G w) = optWFAS G w := by
  refine le_antisymm ?_ (optWFAS_le G w _)
  obtain ⟨πopt, hπopt⟩ := exists_optWFAS G w
  rw [wfasExactDP, wfasCost_univOrderingToFull, wfasSubsetDP_optimal, ← hπopt]
  refine (optWFAS_le _ _ (fullOrderingToUniv πopt)).trans (le_of_eq ?_)
  have hinv : univOrderingToFull (fullOrderingToUniv πopt) = πopt := by
    ext v; simp [univOrderingToFull_val, fullOrderingToUniv_val]
  rw [← wfasCost_univOrderingToFull, hinv]

/-! ### 2. Exact Subset-Ordering DP for Weighted Directed Cutwidth -/

/-- Prefix weighted directed cutwidth of an ordering `πS` of `S` inside the full graph `G`. -/
def prefWDCWCost (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) (S : Finset V)
    (πS : VertexOrdering {x : V // x ∈ S}) : ℕ :=
  (Finset.range S.card).sup fun j ↦
    weightedDirectedCut G w ((prefixSet πS (j + 1)).map ⟨Subtype.val, Subtype.val_injective⟩)

theorem prefWDCWCost_appendVertex (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (S : Finset V) (v : V) (hv : v ∈ S)
    (π' : VertexOrdering {x : V // x ∈ S.erase v}) :
    prefWDCWCost G w S (appendVertex S v hv π') =
      max (prefWDCWCost G w (S.erase v) π') (weightedDirectedCut G w S) := by
  have hcard : S.card = (S.erase v).card + 1 := (Finset.card_erase_add_one hv).symm
  unfold prefWDCWCost
  rw [hcard, Finset.range_add_one, Finset.sup_insert, max_comm]
  congr 1
  · refine Finset.sup_congr rfl fun j hj ↦ ?_
    have hjlt : j + 1 < S.card := by
      have := Finset.mem_range.mp hj; omega
    rw [map_prefixSet_appendVertex_lt S v hv π' hjlt]
  · rw [← hcard, map_prefixSet_appendVertex_card]

theorem subsetOrderCost_eq_prefWDCWCost (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    ∀ (k : ℕ) (S : Finset V), S.card = k →
      ∀ (πS : VertexOrdering {x : V // x ∈ S}),
        subsetOrderCost max (fun T _ ↦ weightedDirectedCut G w T) S πS =
          prefWDCWCost G w S πS :=
  subsetOrderCost_eq_of_append max (fun T _ ↦ weightedDirectedCut G w T) (prefWDCWCost G w)
    (fun _ ↦ by simp [prefWDCWCost])
    (fun S v hv π' ↦ prefWDCWCost_appendVertex G w S v hv π')

private theorem weightedDirectedCut_univ (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    weightedDirectedCut G w Finset.univ = 0 := by
  rw [weightedDirectedCut_eq_sum]
  have hempty : directedCutArcs G (Finset.univ : Finset V) = ∅ := by
    ext e; simp [mem_directedCutArcs]
  simp [hempty]

omit [DecidableEq V] in
private theorem map_prefixSet_univ (π : VertexOrdering {x : V // x ∈ (Finset.univ : Finset V)})
    (k : ℕ) :
    (prefixSet π k).map ⟨Subtype.val, Subtype.val_injective⟩ =
      prefixSet (univOrderingToFull π) k := by
  ext v
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, mem_prefixSet,
    univOrderingToFull_val]
  exact ⟨fun ⟨w, _, hlt, heq⟩ ↦ heq ▸ hlt, fun hlt ↦ ⟨v, Finset.mem_univ v, hlt, rfl⟩⟩

theorem prefWDCWCost_univ (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (π : VertexOrdering {x : V // x ∈ (Finset.univ : Finset V)}) :
    prefWDCWCost G w Finset.univ π = wdcwCost G w (univOrderingToFull π) := by
  rw [prefWDCWCost, wdcwCost_eq_sup]
  simp_rw [map_prefixSet_univ]
  by_cases hn : Fintype.card V = 0
  · simp [Finset.card_univ, hn]
  · have hcard : (Finset.univ : Finset V).card = (Fintype.card V - 1) + 1 := by
      rw [Finset.card_univ]; omega
    rw [hcard, Finset.range_add_one, Finset.sup_insert]
    have hlast : weightedDirectedCut G w (prefixSet (univOrderingToFull π)
        (Fintype.card V - 1 + 1)) = 0 := by
      rw [prefixSet_eq_univ _ (by omega), weightedDirectedCut_univ]
    rw [hlast, Nat.zero_max]
    refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
    · have hjlt : j < Fintype.card V - 1 := Finset.mem_range.mp hj
      exact Finset.le_sup (s := Finset.univ)
        (f := fun i : Fin (Fintype.card V - 1) ↦
          weightedDirectedCut G w (prefixSet (univOrderingToFull π) (i.val + 1)))
        (Finset.mem_univ ⟨j, hjlt⟩)
    · exact Finset.le_sup (f := fun j ↦
        weightedDirectedCut G w (prefixSet (univOrderingToFull π) (j + 1)))
        (Finset.mem_range.mpr i.isLt)

/-- Exact Weighted Directed Cutwidth DP on `G` in `O*(2^n · log w_max)` steps. -/
noncomputable def wdcwExactDP (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    VertexOrdering V :=
  univOrderingToFull (subsetOrderDP max (fun T _ ↦ weightedDirectedCut G w T) Finset.univ)

theorem wdcwExactDP_optimal (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    wdcwCost G w (wdcwExactDP G w) = optWDCW G w := by
  refine le_antisymm ?_ (optWDCW_le G w _)
  obtain ⟨πopt, hπopt⟩ := exists_optWDCW G w
  rw [wdcwExactDP, ← prefWDCWCost_univ, ← subsetOrderCost_eq_prefWDCWCost G w _ _ rfl, ← hπopt]
  refine (subsetOrderDP_optimal max (fun _ _ _ h ↦ max_le_max_right _ h)
    (fun T _ ↦ weightedDirectedCut G w T) Finset.univ (fullOrderingToUniv πopt)).trans ?_
  rw [subsetOrderCost_eq_prefWDCWCost G w _ _ rfl, prefWDCWCost_univ]
  have hinv : univOrderingToFull (fullOrderingToUniv πopt) = πopt := by
    ext v; simp [univOrderingToFull_val, fullOrderingToUniv_val]
  rw [hinv]

/-! ### 3. Exact Subset-Ordering DP for Weighted Directed and Undirected OLA -/

/-- Prefix weighted DOLA cost of an ordering `πS` of `S` inside the full graph `G`. -/
def prefWDOLACost (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) (S : Finset V)
    (πS : VertexOrdering {x : V // x ∈ S}) : ℕ :=
  ∑ j ∈ Finset.range S.card,
    weightedDirectedCut G w ((prefixSet πS (j + 1)).map ⟨Subtype.val, Subtype.val_injective⟩)

theorem prefWDOLACost_appendVertex (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (S : Finset V) (v : V) (hv : v ∈ S)
    (π' : VertexOrdering {x : V // x ∈ S.erase v}) :
    prefWDOLACost G w S (appendVertex S v hv π') =
      prefWDOLACost G w (S.erase v) π' + weightedDirectedCut G w S := by
  have hcard : S.card = (S.erase v).card + 1 := (Finset.card_erase_add_one hv).symm
  unfold prefWDOLACost
  rw [hcard, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j + 1 < S.card := by
      have := Finset.mem_range.mp hj; omega
    rw [map_prefixSet_appendVertex_lt S v hv π' hjlt]
  · rw [← hcard, map_prefixSet_appendVertex_card]

theorem subsetOrderCost_eq_prefWDOLACost (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    ∀ (k : ℕ) (S : Finset V), S.card = k →
      ∀ (πS : VertexOrdering {x : V // x ∈ S}),
        subsetOrderCost (· + ·) (fun T _ ↦ weightedDirectedCut G w T) S πS =
          prefWDOLACost G w S πS :=
  subsetOrderCost_eq_of_append (· + ·) (fun T _ ↦ weightedDirectedCut G w T) (prefWDOLACost G w)
    (fun _ ↦ by simp [prefWDOLACost])
    (fun S v hv π' ↦ prefWDOLACost_appendVertex G w S v hv π')

theorem prefWDOLACost_univ (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ)
    (π : VertexOrdering {x : V // x ∈ (Finset.univ : Finset V)}) :
    prefWDOLACost G w Finset.univ π = wdolaCost G w (univOrderingToFull π) := by
  rw [prefWDOLACost, wdolaCost_eq_sum]
  simp_rw [map_prefixSet_univ]
  by_cases hn : Fintype.card V = 0
  · simp [Finset.card_univ, hn]
  · have hcard : (Finset.univ : Finset V).card = (Fintype.card V - 1) + 1 := by
      rw [Finset.card_univ]; omega
    rw [hcard, Finset.sum_range_succ]
    have hlast : weightedDirectedCut G w (prefixSet (univOrderingToFull π)
        (Fintype.card V - 1 + 1)) = 0 := by
      rw [prefixSet_eq_univ _ (by omega), weightedDirectedCut_univ]
    rw [hlast, add_zero]
    exact (Fin.sum_univ_eq_sum_range
      (fun j ↦ weightedDirectedCut G w (prefixSet (univOrderingToFull π) (j + 1)))
      (Fintype.card V - 1)).symm

/-- Exact Weighted Directed OLA DP on `G` in `O*(2^n · log w_max)` steps. -/
noncomputable def wdolaExactDP (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    VertexOrdering V :=
  univOrderingToFull (subsetOrderDP (· + ·) (fun T _ ↦ weightedDirectedCut G w T) Finset.univ)

theorem wdolaExactDP_optimal (G : Digraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    wdolaCost G w (wdolaExactDP G w) = optWDOLA G w := by
  refine le_antisymm ?_ (optWDOLA_le G w _)
  obtain ⟨πopt, hπopt⟩ := exists_optWDOLA G w
  rw [wdolaExactDP, ← prefWDOLACost_univ, ← subsetOrderCost_eq_prefWDOLACost G w _ _ rfl, ← hπopt]
  refine (subsetOrderDP_optimal (· + ·) (fun _ _ _ h ↦ Nat.add_le_add_right h _)
    (fun T _ ↦ weightedDirectedCut G w T) Finset.univ (fullOrderingToUniv πopt)).trans ?_
  rw [subsetOrderCost_eq_prefWDOLACost G w _ _ rfl, prefWDOLACost_univ]
  have hinv : univOrderingToFull (fullOrderingToUniv πopt) = πopt := by
    ext v; simp [univOrderingToFull_val, fullOrderingToUniv_val]
  rw [hinv]

/-- Exact Weighted Undirected OLA DP on `G` via `bidirect G`, in `O*(2^n · log w_max)` steps. -/
noncomputable def wolaExactDP (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    VertexOrdering V :=
  wdolaExactDP (bidirect G) w

theorem wolaExactDP_optimal (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℕ) :
    wolaCost G w (wolaExactDP G w) = optWOLA G w := by
  rw [wolaExactDP, wolaCost_eq_wdolaCost, optWOLA_eq_optWDOLA]
  exact wdolaExactDP_optimal (bidirect G) w

/-! ### 4. Exact Subset-Ordering DP for Prefix Directed Pathwidth and Full Directed Pathwidth -/

theorem prefDPWCost_appendVertex (G : Digraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) (hv : v ∈ S)
    (π' : VertexOrdering {x : V // x ∈ S.erase v}) :
    prefDPWCost G S (appendVertex S v hv π') =
      max (prefDPWCost G (S.erase v) π') (dpwBoundary G S).card := by
  have hcard : S.card = (S.erase v).card + 1 := (Finset.card_erase_add_one hv).symm
  rw [prefDPWCost_eq_sup, prefDPWCost_eq_sup]
  rw [hcard, Finset.range_add_one, Finset.sup_insert, max_comm]
  congr 1
  · refine Finset.sup_congr rfl fun j hj ↦ ?_
    have hjlt : j + 1 < S.card := by
      have := Finset.mem_range.mp hj; omega
    rw [map_prefixSet_appendVertex_lt S v hv π' hjlt]
  · rw [← hcard, map_prefixSet_appendVertex_card]

theorem subsetOrderCost_eq_prefDPWCost (G : Digraph V) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (S : Finset V), S.card = k →
      ∀ (πS : VertexOrdering {x : V // x ∈ S}),
        subsetOrderCost max (fun T _ ↦ (dpwBoundary G T).card) S πS =
          prefDPWCost G S πS :=
  subsetOrderCost_eq_of_append max (fun T _ ↦ (dpwBoundary G T).card) (prefDPWCost G)
    (fun _ ↦ by rw [prefDPWCost_eq_sup]; simp)
    (fun S v hv π' ↦ prefDPWCost_appendVertex G S v hv π')

theorem prefDPWCost_univ (G : Digraph V) [DecidableRel G.Adj]
    (π : VertexOrdering {x : V // x ∈ (Finset.univ : Finset V)}) :
    prefDPWCost G Finset.univ π = dpwCost G (univOrderingToFull π) := by
  rw [prefDPWCost_eq_sup, dpwCost_eq_sup]
  simp_rw [map_prefixSet_univ]
  by_cases hn : Fintype.card V = 0
  · simp [Finset.card_univ, hn]
  · have hcard : (Finset.univ : Finset V).card = (Fintype.card V - 1) + 1 := by
      rw [Finset.card_univ]; omega
    rw [hcard, Finset.range_add_one, Finset.sup_insert]
    have hlast : (dpwBoundary G (prefixSet (univOrderingToFull π)
        (Fintype.card V - 1 + 1))).card = 0 := by
      rw [prefixSet_eq_univ _ (by omega)]
      have hempty : dpwBoundary G (Finset.univ : Finset V) = ∅ := by
        ext v; simp [mem_dpwBoundary]
      simp [hempty]
    rw [hlast, Nat.zero_max]
    refine le_antisymm (Finset.sup_le fun j hj ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
    · have hjlt : j < Fintype.card V - 1 := Finset.mem_range.mp hj
      exact Finset.le_sup (s := Finset.univ)
        (f := fun i : Fin (Fintype.card V - 1) ↦
          (dpwBoundary G (prefixSet (univOrderingToFull π) (i.val + 1))).card)
        (Finset.mem_univ ⟨j, hjlt⟩)
    · exact Finset.le_sup (f := fun j ↦
        (dpwBoundary G (prefixSet (univOrderingToFull π) (j + 1))).card)
        (Finset.mem_range.mpr i.isLt)

/-- Optimal prefix Directed Pathwidth DP for any subset `S : Finset V`. Computing the table for
all `|S| ≤ s` takes `subsetDPStepCost (Fintype.card V) s 1` steps. -/
noncomputable def prefDPWSubsetDP (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) :
    VertexOrdering {x : V // x ∈ S} :=
  subsetOrderDP max (fun T _ ↦ (dpwBoundary G T).card) S

theorem prefDPWSubsetDP_le (G : Digraph V) [DecidableRel G.Adj] (S : Finset V)
    (πS : VertexOrdering {x : V // x ∈ S}) :
    prefDPWCost G S (prefDPWSubsetDP G S) ≤ prefDPWCost G S πS := by
  rw [prefDPWSubsetDP, ← subsetOrderCost_eq_prefDPWCost G S.card S rfl,
    ← subsetOrderCost_eq_prefDPWCost G S.card S rfl]
  exact subsetOrderDP_optimal max (fun _ _ _ h ↦ max_le_max_right _ h)
    (fun T _ ↦ (dpwBoundary G T).card) S πS

/-- Given `s ≤ Fintype.card V`, selecting the minimum-cost subset `L` of size `s` from the
prefix-DP table yields a pair `(L, πL)` with `prefDPWCost G L πL ≤ optDPW G`. -/
noncomputable def bestPrefixDPW (G : Digraph V) [DecidableRel G.Adj] {s : ℕ}
    (hs : s ≤ Fintype.card V) :
    { p : Σ L : Finset V, VertexOrdering {x : V // x ∈ L} //
      p.1.card = s ∧ prefDPWCost G p.1 p.2 ≤ optDPW G } := by
  let dom := (Finset.univ : Finset V).powersetCard s
  have hne : dom.Nonempty := by
    obtain ⟨L, -, hL⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (by simpa)
    exact ⟨L, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hL⟩⟩
  let f : Finset V → ℕ := fun L ↦ prefDPWCost G L (prefDPWSubsetDP G L)
  let hmin := Finset.exists_min_image dom f hne
  let Lstar := hmin.choose
  have hLmem : Lstar ∈ dom := hmin.choose_spec.1
  have hLcard : Lstar.card = s := (Finset.mem_powersetCard.mp hLmem).2
  refine ⟨⟨Lstar, prefDPWSubsetDP G Lstar⟩, hLcard, ?_⟩
  obtain ⟨Lopt, πopt, hLopt_card, hLopt_le⟩ := exists_prefDPWCost_le_optDPW G hs
  have hLopt_mem : Lopt ∈ dom :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hLopt_card⟩
  exact (hmin.choose_spec.2 Lopt hLopt_mem).trans
    ((prefDPWSubsetDP_le G Lopt πopt).trans hLopt_le)

/-- Unconditional exact Directed Pathwidth DP on `G` in `O*(2^n)` steps. -/
noncomputable def dpwExactDP (G : Digraph V) [DecidableRel G.Adj] : VertexOrdering V :=
  univOrderingToFull (prefDPWSubsetDP G Finset.univ)

theorem dpwExactDP_optimal (G : Digraph V) [DecidableRel G.Adj] :
    dpwCost G (dpwExactDP G) = optDPW G := by
  refine le_antisymm ?_ (optDPW_le G _)
  obtain ⟨πopt, hπopt⟩ := exists_optDPW G
  rw [dpwExactDP, ← prefDPWCost_univ, ← hπopt]
  refine (prefDPWSubsetDP_le G Finset.univ (fullOrderingToUniv πopt)).trans ?_
  rw [prefDPWCost_univ]
  have hinv : univOrderingToFull (fullOrderingToUniv πopt) = πopt := by
    ext v; simp [univOrderingToFull_val, fullOrderingToUniv_val]
  rw [hinv]

end Instantiations

end Papers.arxiv_2502_10909
