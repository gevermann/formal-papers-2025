module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Amarilli, Benoît Groz, "Cutwidth
   Bounds via Vertex Partitions", arXiv:2504.01574, https://arxiv.org/abs/2504.01574. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2504_01574.Defs
public import Papers.arxiv_2504_01574.Subdivision

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Tight Lower Bound for Cutwidth via Vertex Partitions and SCC Condensation

This module formalizes Claim 4.2 (`clm:cwlow`, `main.tex:864-867, 990-1020`) and
Proposition 4.1 (`prp:lower-bound-condensation`, `main.tex:834-895`), together with the concrete
`x = 2, y = 3` Figure 2 example (`fig:counterex`, `main.tex:842-844`), of Antoine Amarilli and
Benoît Groz, *Cutwidth Bounds via Vertex Partitions* (`arXiv:2504.01574`).

## Main definitions

* `lowerMultigraph`, `reducedLowerMultigraph`, `lowerPartition`: the 5-vertex multigraph `G`
  (vertices `1..5` represented as `0..4 : Fin 5`), its 4-vertex reduction `K`, and the partition
  `P = {{1}, {5}, {2, 3, 4}}`.
* `lowerCondensationGraph`: the simple oriented directed graph `H(k, y)` obtained by subdividing
  every edge occurrence of `G(k, y)` and orienting so that the unique nontrivial SCC contains
  `{2, 3, 4}` and its internal subdivision vertices.

## Main results

* `cutwidth_lowerMultigraph` (`clm:cwlow`, `main.tex:864-867`):
  `cw(G) = min(1.5x + y, max(2y, x))` for `x = 2k`.
* `exists_digraph_lower_bound_condensation` (`prp:lower-bound-condensation`, `main.tex:834-840`):
  for every even `x ≥ 2` and `y ≥ 1.5x`, there exists a finite simple oriented directed graph `H`
  with condensation cutwidth `x`, maximum SCC cutwidth `y`, and overall cutwidth `1.5x + y`.
* `figure_two_example` (`main.tex:842-844`): for `x = 2, y = 3`, `H` has condensation cutwidth `2`,
  maximum SCC cutwidth `3`, and cutwidth `6 > 2 + 3`.
-/

public section

namespace Papers.arxiv_2504_01574

open UndirectedMultigraph

/-! ### Reusable helper: cutwidth of a symmetric 3-vertex path multigraph -/

section ThreeVertexPath

/-- Undirected multigraph on `Fin 3` with `a` parallel edges `{0, 1}` and `a` parallel edges
`{1, 2}`. -/
def threeVertexPath (a : ℕ) : UndirectedMultigraph (Fin 3) where
  edges := Multiset.replicate a s(0, 1) + Multiset.replicate a s(1, 2)
  loopless e he := by
    rcases Multiset.mem_add.mp he with h | h
    · rw [Multiset.eq_of_mem_replicate h, Sym2.mk_isDiag_iff]
      decide
    · rw [Multiset.eq_of_mem_replicate h, Sym2.mk_isDiag_iff]
      decide

theorem threeVertexPath_edges (a : ℕ) :
    (threeVertexPath a).edges = Multiset.replicate a s(0, 1) + Multiset.replicate a s(1, 2) := by
  rfl

private theorem map_sum_univ_val {α β γ : Type*} [Fintype α] [Fintype β] (g : α ⊕ β → γ) :
    Finset.univ.val.map g =
      (Finset.univ.val.map fun a ↦ g (Sum.inl a)) +
      (Finset.univ.val.map fun b ↦ g (Sum.inr b)) := by
  have hdisj : Disjoint (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (α ⊕ β))
      (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (α ⊕ β)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hx₁ hx₂
    rcases hx₁ with ⟨a, rfl⟩
    rcases hx₂ with ⟨b, h⟩
    exact Sum.inl_ne_inr h.symm
  have huniv : (Finset.univ : Finset (α ⊕ β)) =
      (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
        (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) hdisj := by
    ext x
    cases x <;> simp
  rw [huniv, Finset.disjUnion_val, Multiset.map_add]
  simp [Finset.map_val, Multiset.map_map]

private theorem card_filter_replicate' {α : Type*} (m : ℕ) (a : α) (p : α → Prop)
    [DecidablePred p] :
    ((Multiset.replicate m a).filter p).card = if p a then m else 0 := by
  by_cases h : p a
  · have heq : (Multiset.replicate m a).filter p = Multiset.replicate m a :=
      Multiset.filter_eq_self.mpr fun x hx ↦ (Multiset.eq_of_mem_replicate hx) ▸ h
    simp [heq, h]
  · have heq : (Multiset.replicate m a).filter p = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx ↦ (Multiset.eq_of_mem_replicate hx) ▸ h
    simp [heq, h]

private theorem cutSize_threeVertexPath (a : ℕ) (S : Set (Fin 3))
    [Decidable (edgeCrosses S s(0, 1))] [Decidable (edgeCrosses S s(1, 2))] :
    (threeVertexPath a).cutSize S =
      (if edgeCrosses S s(0, 1) then a else 0) +
      (if edgeCrosses S s(1, 2) then a else 0) := by
  classical
  rw [cutSize_eq_card_filter]
  simp only [threeVertexPath, Multiset.filter_add, Multiset.card_add, card_filter_replicate']
  congr 1 <;> congr 1

/-- The symmetric 3-vertex path multigraph with multiplicity `a` on both edges has cutwidth `a`. -/
theorem cutwidth_threeVertexPath (a : ℕ) : (threeVertexPath a).cutwidth = a := by
  classical
  apply le_antisymm
  · refine le_trans ((threeVertexPath a).cutwidth_le_orderCutwidth
      (LinearOrder.lift' (Equiv.refl (Fin 3)) (Equiv.refl (Fin 3)).injective)) ?_
    rw [orderCutwidth_lift_fin_le_iff]
    intro t ht
    rw [cutSize_threeVertexPath]
    interval_cases t <;> simp [edgeCrosses_mk_iff]
  · rw [le_cutwidth_iff]
    intro r
    have hmul : a ≤ (threeVertexPath a).edgeMultiplicity 0 1 := by
      rw [← replicate_le_edges_iff_le_edgeMultiplicity]
      exact Multiset.le_add_right _ _
    rcases @lt_trichotomy (Fin 3) r 0 1 with hlt | heq | hgt
    · have hS : IsCutRespecting r {v : Fin 3 | r.lt v 1} := isCutRespecting_Iio r 1
      have hcut : a ≤ (threeVertexPath a).cutSize {v : Fin 3 | r.lt v 1} :=
        le_trans hmul ((threeVertexPath a).edgeMultiplicity_le_cutSize_of_mem_of_notMem
          (u := 0) (v := 1) hlt (@lt_irrefl (Fin 3) r.toPreorder 1))
      exact le_trans hcut ((threeVertexPath a).cutSize_le_orderCutwidth hS)
    · exact False.elim ((by decide : (0 : Fin 3) ≠ 1) heq)
    · have hS : IsCutRespecting r {v : Fin 3 | r.lt v 0} := isCutRespecting_Iio r 0
      have hmul' : a ≤ (threeVertexPath a).edgeMultiplicity 1 0 := by
        rwa [edgeMultiplicity_comm]
      have hcut : a ≤ (threeVertexPath a).cutSize {v : Fin 3 | r.lt v 0} :=
        le_trans hmul' ((threeVertexPath a).edgeMultiplicity_le_cutSize_of_mem_of_notMem
          (u := 1) (v := 0) hgt (@lt_irrefl (Fin 3) r.toPreorder 0))
      exact le_trans hcut ((threeVertexPath a).cutSize_le_orderCutwidth hS)

end ThreeVertexPath

/-! ### Claim 4.2: The 5-vertex lower-bound multigraph `G` and its 4-vertex reduction `K` -/

section ClaimLowerBound

/-- The 5-vertex undirected multigraph `G` from Section 4 (`main.tex:850-858`) for even `x = 2k`
and integer `y`. Vertices `0, 1, 2, 3, 4 : Fin 5` represent `1, 2, 3, 4, 5` in `main.tex`. -/
def lowerMultigraph (k y : ℕ) : UndirectedMultigraph (Fin 5) where
  edges :=
    Multiset.replicate (2 * k) s(0, 2) +
    Multiset.replicate k s(1, 4) +
    Multiset.replicate k s(3, 4) +
    Multiset.replicate y s(1, 2) +
    Multiset.replicate y s(2, 3)
  loopless e he := by
    simp only [Multiset.mem_add] at he
    rcases he with ((((h | h) | h) | h) | h) <;>
      · rw [Multiset.eq_of_mem_replicate h, Sym2.mk_isDiag_iff]
        decide

/-- The 4-vertex reduced multigraph `K` obtained by replacing vertex `5` (`4 : Fin 5`) and its
incident edges by `k = x/2` edges between `2` and `4` (`1` and `3 : Fin 4`) (`main.tex:991-993`). -/
def reducedLowerMultigraph (k y : ℕ) : UndirectedMultigraph (Fin 4) where
  edges :=
    Multiset.replicate (2 * k) s(0, 2) +
    Multiset.replicate k s(1, 3) +
    Multiset.replicate y s(1, 2) +
    Multiset.replicate y s(2, 3)
  loopless e he := by
    simp only [Multiset.mem_add] at he
    rcases he with (((h | h) | h) | h) <;>
      · rw [Multiset.eq_of_mem_replicate h, Sym2.mk_isDiag_iff]
        decide

private theorem cutSize_reducedLowerMultigraph (k y : ℕ) (S : Set (Fin 4))
    [Decidable (edgeCrosses S s(0, 2))] [Decidable (edgeCrosses S s(1, 3))]
    [Decidable (edgeCrosses S s(1, 2))] [Decidable (edgeCrosses S s(2, 3))] :
    (reducedLowerMultigraph k y).cutSize S =
      (if edgeCrosses S s(0, 2) then 2 * k else 0) +
      (if edgeCrosses S s(1, 3) then k else 0) +
      (if edgeCrosses S s(1, 2) then y else 0) +
      (if edgeCrosses S s(2, 3) then y else 0) := by
  classical
  rw [cutSize_eq_card_filter]
  simp only [reducedLowerMultigraph, Multiset.filter_add, Multiset.card_add, card_filter_replicate']
  convert rfl

/-- `G` is obtained from `K` by a multiedge-subdivision of the `k` edges `{2, 4}` (`s(1, 3)`), so
`G` and `K` have the same cutwidth (`main.tex:991-993`). -/
theorem cutwidth_lowerMultigraph_eq_reduced (k y : ℕ) :
    (lowerMultigraph k y).cutwidth = (reducedLowerMultigraph k y).cutwidth := by
  have hm : k ≤ (reducedLowerMultigraph k y).edgeMultiplicity 1 3 := by
    rw [← replicate_le_edges_iff_le_edgeMultiplicity]
    have h1 : Multiset.replicate k s((1 : Fin 4), 3) ≤
        Multiset.replicate (2 * k) s(0, 2) + Multiset.replicate k s(1, 3) :=
      Multiset.le_add_left _ _
    have h2 : Multiset.replicate (2 * k) s((0 : Fin 4), 2) + Multiset.replicate k s(1, 3) ≤
        (reducedLowerMultigraph k y).edges := by
      simp only [reducedLowerMultigraph]
      exact le_trans (Multiset.le_add_right _ _) (Multiset.le_add_right _ _)
    exact le_trans h1 h2
  let eqv : Option (Fin 4) ≃ Fin 5 :=
    { toFun := fun o ↦ match o with | none => 4 | some i => i.castSucc
      invFun := fun j ↦ if h : j.val < 4 then some ⟨j.val, h⟩ else none
      left_inv := fun o ↦ by
        cases o with
        | none => decide
        | some i =>
          fin_cases i <;> decide
      right_inv := fun j ↦ by
        fin_cases j <;> decide }
  have hsub :
      ((reducedLowerMultigraph k y).subdivide 1 3 k hm).map eqv.toEmbedding =
        lowerMultigraph k y := by
    have hadd := (reducedLowerMultigraph k y).subdivide_edges_add 1 3 k hm
    have hmap := congrArg (Multiset.map (Sym2.map eqv)) hadd
    simp only [Multiset.map_add, Multiset.map_map, Multiset.map_replicate] at hmap
    have heqv_0 : eqv (some 0) = 0 := rfl
    have heqv_1 : eqv (some 1) = 1 := rfl
    have heqv_2 : eqv (some 2) = 2 := rfl
    have heqv_3 : eqv (some 3) = 3 := rfl
    have heqv_n : eqv none = 4 := rfl
    have hKmap :
        (reducedLowerMultigraph k y).edges.map (Sym2.map eqv ∘ Sym2.map some) =
          Multiset.replicate (2 * k) s((0 : Fin 5), 2) +
          Multiset.replicate k s(1, 3) +
          Multiset.replicate y s(1, 2) +
          Multiset.replicate y s(2, 3) := by
      simp only [reducedLowerMultigraph, Multiset.map_add, Multiset.map_replicate]
      rfl
    rw [hKmap] at hmap
    have hmap' :
        (((reducedLowerMultigraph k y).subdivide 1 3 k hm).map eqv.toEmbedding).edges +
          Multiset.replicate k s((1 : Fin 5), 3) =
        (lowerMultigraph k y).edges + Multiset.replicate k s((1 : Fin 5), 3) := by
      rw [map_edges]
      simp only [Equiv.coe_toEmbedding]
      have hlhs :
          ((reducedLowerMultigraph k y).subdivide 1 3 k hm).edges.map (Sym2.map eqv) +
            Multiset.replicate k s((1 : Fin 5), 3) =
          Multiset.replicate (2 * k) s((0 : Fin 5), 2) +
            Multiset.replicate k s(1, 3) +
            Multiset.replicate y s(1, 2) +
            Multiset.replicate y s(2, 3) +
            Multiset.replicate k s(1, 4) +
            Multiset.replicate k s(3, 4) := hmap
      rw [hlhs]
      simp only [lowerMultigraph, add_assoc, add_left_comm, add_comm]
    exact UndirectedMultigraph.ext (add_right_cancel hmap')
  rw [← hsub, cutwidth_map_eq, cutwidth_subdivide_eq]

/-- Cutwidth of `K` (and hence `G`) is at most `min (3k + y) (max (2y) (2k))`
(`main.tex:995-1001`). -/
private theorem cutwidth_reducedLowerMultigraph_le (k y : ℕ) :
    (reducedLowerMultigraph k y).cutwidth ≤ min (3 * k + y) (max (2 * y) (2 * k)) := by
  classical
  apply le_min
  · -- Ordering `2, 3, 1, 4` (`1 ↦ 0, 2 ↦ 1, 0 ↦ 2, 3 ↦ 3`).
    let e₁ : Fin 4 ≃ Fin 4 :=
      { toFun := fun i ↦ match i with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3
        invFun := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3
        left_inv := by intro i; fin_cases i <;> decide
        right_inv := by intro i; fin_cases i <;> decide }
    refine le_trans ((reducedLowerMultigraph k y).cutwidth_le_orderCutwidth
      (LinearOrder.lift' e₁ e₁.injective)) ?_
    rw [orderCutwidth_lift_fin_le_iff]
    intro t ht
    rw [cutSize_reducedLowerMultigraph]
    interval_cases t <;> simp [e₁, edgeCrosses_mk_iff] <;> omega
  · -- Ordering `2, 4, 3, 1` (`1 ↦ 0, 3 ↦ 1, 2 ↦ 2, 0 ↦ 3`).
    let e₂ : Fin 4 ≃ Fin 4 :=
      { toFun := fun i ↦ match i with | 0 => 3 | 1 => 0 | 2 => 2 | 3 => 1
        invFun := fun i ↦ match i with | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 0
        left_inv := by intro i; fin_cases i <;> decide
        right_inv := by intro i; fin_cases i <;> decide }
    refine le_trans ((reducedLowerMultigraph k y).cutwidth_le_orderCutwidth
      (LinearOrder.lift' e₂ e₂.injective)) ?_
    rw [orderCutwidth_lift_fin_le_iff]
    intro t ht
    rw [cutSize_reducedLowerMultigraph]
    interval_cases t <;> simp [e₂, edgeCrosses_mk_iff] <;> omega

/-- Cutwidth of `K` (and hence `G`) is at least `min (3k + y) (max (2y) (2k))`
(`main.tex:1005-1019`). -/
private theorem le_cutwidth_reducedLowerMultigraph (k y : ℕ) :
    min (3 * k + y) (max (2 * y) (2 * k)) ≤ (reducedLowerMultigraph k y).cutwidth := by
  classical
  rw [le_cutwidth_iff]
  intro r₀
  -- Helper: monotone order `1 < 2 < 3` gives cutwidth ≥ `3k + y`.
  have hmono : ∀ r : LinearOrder (Fin 4), r.lt 1 2 → r.lt 2 3 →
      3 * k + y ≤ (reducedLowerMultigraph k y).orderCutwidth r := by
    intro r h12 h23
    rcases @lt_trichotomy (Fin 4) r 0 2 with h02 | heq | h20
    · let S : Set (Fin 4) := {v | r.lt v 2}
      have hS : IsCutRespecting r S := isCutRespecting_Iio r 2
      have h0 : (0 : Fin 4) ∈ S := h02
      have h1 : (1 : Fin 4) ∈ S := h12
      have h2 : (2 : Fin 4) ∉ S := @lt_irrefl (Fin 4) r.toPreorder 2
      have h3 : (3 : Fin 4) ∉ S := fun h32 ↦
        @lt_irrefl (Fin 4) r.toPreorder 2 (@lt_trans (Fin 4) r.toPreorder 2 3 2 h23 h32)
      have hcut : (reducedLowerMultigraph k y).cutSize S = 3 * k + y := by
        rw [cutSize_reducedLowerMultigraph]
        simp [edgeCrosses_mk_iff, h0, h1, h2, h3]
        linarith
      exact hcut ▸ (reducedLowerMultigraph k y).cutSize_le_orderCutwidth hS
    · exact False.elim ((by decide : (0 : Fin 4) ≠ 2) heq)
    · let S : Set (Fin 4) := {v | r.le v 2}
      have hS : IsCutRespecting r S := isCutRespecting_Iic r 2
      have h0 : (0 : Fin 4) ∉ S := fun hle ↦
        @lt_irrefl (Fin 4) r.toPreorder 2 (@lt_of_lt_of_le (Fin 4) r.toPreorder 2 0 2 h20 hle)
      have h1 : (1 : Fin 4) ∈ S := @le_of_lt (Fin 4) r.toPreorder 1 2 h12
      have h2 : (2 : Fin 4) ∈ S := r.le_refl 2
      have h3 : (3 : Fin 4) ∉ S := fun hle ↦
        @lt_irrefl (Fin 4) r.toPreorder 2 (@lt_of_lt_of_le (Fin 4) r.toPreorder 2 3 2 h23 hle)
      have hcut : (reducedLowerMultigraph k y).cutSize S = 3 * k + y := by
        rw [cutSize_reducedLowerMultigraph]
        simp [edgeCrosses_mk_iff, h0, h1, h2, h3]
        linarith
      exact hcut ▸ (reducedLowerMultigraph k y).cutSize_le_orderCutwidth hS
  -- Helper: non-monotone order with `1 < 2` and `3 < 2` gives cutwidth ≥ `max (2y) (2k)`.
  have hnonmono : ∀ r : LinearOrder (Fin 4), r.lt 1 2 → r.lt 3 2 →
      max (2 * y) (2 * k) ≤ (reducedLowerMultigraph k y).orderCutwidth r := by
    intro r h12 h32
    apply max_le
    · let S : Set (Fin 4) := {v | r.lt v 2}
      have hS : IsCutRespecting r S := isCutRespecting_Iio r 2
      have h1 : (1 : Fin 4) ∈ S := h12
      have h3 : (3 : Fin 4) ∈ S := h32
      have h2 : (2 : Fin 4) ∉ S := @lt_irrefl (Fin 4) r.toPreorder 2
      have hcut : 2 * y ≤ (reducedLowerMultigraph k y).cutSize S := by
        rw [cutSize_reducedLowerMultigraph]
        simp only [edgeCrosses_mk_iff, h1, h2, h3, and_true, and_false, false_and,
          not_true_eq_false, not_false_eq_true, or_false, false_or, ↓reduceIte]
        split_ifs <;> linarith
      exact le_trans hcut ((reducedLowerMultigraph k y).cutSize_le_orderCutwidth hS)
    · rcases @lt_trichotomy (Fin 4) r 0 2 with h02 | heq | h20
      · let S : Set (Fin 4) := {v | r.lt v 2}
        have hS : IsCutRespecting r S := isCutRespecting_Iio r 2
        have h0 : (0 : Fin 4) ∈ S := h02
        have h2 : (2 : Fin 4) ∉ S := @lt_irrefl (Fin 4) r.toPreorder 2
        have hcut : 2 * k ≤ (reducedLowerMultigraph k y).cutSize S := by
          rw [cutSize_reducedLowerMultigraph]
          simp only [edgeCrosses_mk_iff, h0, h2, and_true, and_false, false_and,
            not_true_eq_false, not_false_eq_true, or_false, false_or, ↓reduceIte]
          split_ifs <;> linarith
        exact le_trans hcut ((reducedLowerMultigraph k y).cutSize_le_orderCutwidth hS)
      · exact False.elim ((by decide : (0 : Fin 4) ≠ 2) heq)
      · let S : Set (Fin 4) := {v | r.le v 2}
        have hS : IsCutRespecting r S := isCutRespecting_Iic r 2
        have h0 : (0 : Fin 4) ∉ S := fun hle ↦
          @lt_irrefl (Fin 4) r.toPreorder 2 (@lt_of_lt_of_le (Fin 4) r.toPreorder 2 0 2 h20 hle)
        have h2 : (2 : Fin 4) ∈ S := r.le_refl 2
        have hcut : 2 * k ≤ (reducedLowerMultigraph k y).cutSize S := by
          rw [cutSize_reducedLowerMultigraph]
          simp only [edgeCrosses_mk_iff, h0, h2, and_true, true_and, and_false,
            not_true_eq_false, not_false_eq_true, or_false, false_or, ↓reduceIte]
          split_ifs <;> linarith
        exact le_trans hcut ((reducedLowerMultigraph k y).cutSize_le_orderCutwidth hS)
  rcases @lt_trichotomy (Fin 4) r₀ 1 2 with h12 | h12eq | h21
  · rcases @lt_trichotomy (Fin 4) r₀ 2 3 with h23 | h23eq | h32
    · exact le_trans (min_le_left _ _) (hmono r₀ h12 h23)
    · exact False.elim ((by decide : (2 : Fin 4) ≠ 3) h23eq)
    · exact le_trans (min_le_right _ _) (hnonmono r₀ h12 h32)
  · exact False.elim ((by decide : (1 : Fin 4) ≠ 2) h12eq)
  · rcases @lt_trichotomy (Fin 4) r₀ 2 3 with h23 | h23eq | h32
    · have hrev := hnonmono (reverseOrder r₀) ((reverseOrder_lt r₀ 1 2).mpr h21)
        ((reverseOrder_lt r₀ 3 2).mpr h23)
      rw [orderCutwidth_reverseOrder] at hrev
      exact le_trans (min_le_right _ _) hrev
    · exact False.elim ((by decide : (2 : Fin 4) ≠ 3) h23eq)
    · have hrev := hmono (reverseOrder r₀) ((reverseOrder_lt r₀ 1 2).mpr h21)
        ((reverseOrder_lt r₀ 2 3).mpr h32)
      rw [orderCutwidth_reverseOrder] at hrev
      exact le_trans (min_le_left _ _) hrev

/-- **Claim 4.2 (`clm:cwlow`, `main.tex:864-867`)**: for even `x = 2k` and `y ∈ ℕ`, the 5-vertex
lower-bound multigraph `G(k, y)` has cutwidth `min (1.5x + y, max (2y, x))`. -/
theorem cutwidth_lowerMultigraph (k y : ℕ) :
    (lowerMultigraph k y).cutwidth = min (3 * k + y) (max (2 * y) (2 * k)) := by
  rw [cutwidth_lowerMultigraph_eq_reduced]
  exact le_antisymm (cutwidth_reducedLowerMultigraph_le k y)
    (le_cutwidth_reducedLowerMultigraph k y)

/-- The vertex partition `P = {{1}, {5}, {2, 3, 4}}` of `Fin 5` (`main.tex:856-857`). -/
def lowerPartition : Finpartition (Finset.univ : Finset (Fin 5)) where
  parts := {{0}, {4}, {1, 2, 3}}
  supIndep := by decide
  sup_parts := by decide
  bot_notMem := by decide

theorem mem_lowerPartition_parts_iff {C : Finset (Fin 5)} :
    C ∈ lowerPartition.parts ↔ C = {0} ∨ C = {4} ∨ C = {1, 2, 3} := by
  simp [lowerPartition]

/-- The quotient multigraph `G / P` has cutwidth `x = 2k` (`main.tex:859`). -/
theorem cutwidth_quotient_lowerMultigraph (k y : ℕ) :
    ((lowerMultigraph k y).quotient lowerPartition).cutwidth = 2 * k := by
  classical
  have h0 : ({0} : Finset (Fin 5)) ∈ lowerPartition.parts := by decide
  have hm : ({1, 2, 3} : Finset (Fin 5)) ∈ lowerPartition.parts := by decide
  have h4 : ({4} : Finset (Fin 5)) ∈ lowerPartition.parts := by decide
  have hne0m : ({1, 2, 3} : Finset (Fin 5)) ≠ {0} := by decide
  have hne40 : ({4} : Finset (Fin 5)) ≠ {0} := by decide
  have hne4m : ({4} : Finset (Fin 5)) ≠ {1, 2, 3} := by decide
  let eqv : Fin 3 ≃ lowerPartition.parts :=
    { toFun := fun i ↦ match i with
        | 0 => ⟨{0}, h0⟩
        | 1 => ⟨{1, 2, 3}, hm⟩
        | 2 => ⟨{4}, h4⟩
      invFun := fun c ↦ if c.1 = {0} then 0 else if c.1 = {1, 2, 3} then 1 else 2
      left_inv := fun i ↦ by fin_cases i <;> simp [hne0m, hne40, hne4m]
      right_inv := fun ⟨c, hc⟩ ↦ by
        have : c = {0} ∨ c = {4} ∨ c = {1, 2, 3} := by
          simpa [lowerPartition] using hc
        rcases this with rfl | rfl | rfl <;> simp [hne0m, hne40, hne4m] }
  have hp0 : partOf lowerPartition 0 = eqv 0 := by
    rw [partOf_eq_iff]; simp [eqv]
  have hp1 : partOf lowerPartition 1 = eqv 1 := by
    rw [partOf_eq_iff]; simp [eqv]
  have hp2 : partOf lowerPartition 2 = eqv 1 := by
    rw [partOf_eq_iff]; simp [eqv]
  have hp3 : partOf lowerPartition 3 = eqv 1 := by
    rw [partOf_eq_iff]; simp [eqv]
  have hp4 : partOf lowerPartition 4 = eqv 2 := by
    rw [partOf_eq_iff]; simp [eqv]
  have hmap : (threeVertexPath (2 * k)).map eqv.toEmbedding =
      (lowerMultigraph k y).quotient lowerPartition := by
    apply UndirectedMultigraph.ext
    rw [map_edges, quotient_edges]
    simp only [threeVertexPath, lowerMultigraph, Multiset.map_add, Multiset.filter_add,
      Multiset.map_replicate]
    have hfilt : ∀ (m : ℕ) (a b : Fin 5) (h : partOf lowerPartition a ≠ partOf lowerPartition b),
        (Multiset.replicate m s(a, b)).filter
          (fun e ↦ ¬ (e.map (partOf lowerPartition)).IsDiag) =
        Multiset.replicate m s(a, b) := by
      intro m a b h
      refine Multiset.filter_eq_self.mpr fun e he ↦ ?_
      rw [Multiset.eq_of_mem_replicate he]
      simpa [Sym2.mk_isDiag_iff] using h
    have hfilt0 : ∀ (m : ℕ) (a b : Fin 5) (h : partOf lowerPartition a = partOf lowerPartition b),
        (Multiset.replicate m s(a, b)).filter
          (fun e ↦ ¬ (e.map (partOf lowerPartition)).IsDiag) = 0 := by
      intro m a b h
      refine Multiset.filter_eq_nil.mpr fun e he ↦ ?_
      rw [Multiset.eq_of_mem_replicate he]
      simpa [Sym2.mk_isDiag_iff] using h
    rw [hfilt (2 * k) 0 2 (by rw [hp0, hp2]; exact eqv.injective.ne (by decide)),
      hfilt k 1 4 (by rw [hp1, hp4]; exact eqv.injective.ne (by decide)),
      hfilt k 3 4 (by rw [hp3, hp4]; exact eqv.injective.ne (by decide)),
      hfilt0 y 1 2 (by rw [hp1, hp2]),
      hfilt0 y 2 3 (by rw [hp2, hp3])]
    simp only [Multiset.map_zero, add_zero, Multiset.map_replicate]
    have hs02 : Sym2.map (partOf lowerPartition) s(0, 2) = s(eqv 0, eqv 1) := by
      change s(partOf lowerPartition 0, partOf lowerPartition 2) = s(eqv 0, eqv 1)
      rw [hp0, hp2]
    have hs14 : Sym2.map (partOf lowerPartition) s(1, 4) = s(eqv 1, eqv 2) := by
      change s(partOf lowerPartition 1, partOf lowerPartition 4) = s(eqv 1, eqv 2)
      rw [hp1, hp4]
    have hs34 : Sym2.map (partOf lowerPartition) s(3, 4) = s(eqv 1, eqv 2) := by
      change s(partOf lowerPartition 3, partOf lowerPartition 4) = s(eqv 1, eqv 2)
      rw [hp3, hp4]
    rw [hs02, hs14, hs34]
    simp only [Equiv.coe_toEmbedding]
    have hsplit_rep :
        Multiset.replicate (2 * k) s(eqv 1, eqv 2) =
          Multiset.replicate k s(eqv 1, eqv 2) + Multiset.replicate k s(eqv 1, eqv 2) := by
      rw [Nat.two_mul k, Multiset.replicate_add]
    change Multiset.replicate (2 * k) s(eqv 0, eqv 1) +
        Multiset.replicate (2 * k) s(eqv 1, eqv 2) = _
    rw [hsplit_rep, add_assoc]
  rw [← hmap, cutwidth_map_eq, cutwidth_threeVertexPath]

/-- The induced subgraph of `G` on class `{2, 3, 4}` (`{1, 2, 3} : Set (Fin 5)`) has cutwidth `y`
(`main.tex:860`). -/
theorem cutwidth_induce_mid_lowerMultigraph (k y : ℕ) :
    ((lowerMultigraph k y).induce ({1, 2, 3} : Set (Fin 5))).cutwidth = y := by
  classical
  let f : Fin 3 ↪ Fin 5 :=
    { toFun := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 3
      inj' := by intro a b h; fin_cases a <;> fin_cases b <;> simp_all }
  have hmap : (threeVertexPath y).map f =
      (lowerMultigraph k y).induce ({1, 2, 3} : Set (Fin 5)) := by
    apply UndirectedMultigraph.ext
    rw [map_edges, induce_edges]
    simp only [threeVertexPath, lowerMultigraph, Multiset.map_add, Multiset.filter_add,
      Multiset.map_replicate]
    have hkill : ∀ (m : ℕ) (a b : Fin 5),
        ¬ (a ∈ ({1, 2, 3} : Set (Fin 5)) ∧ b ∈ ({1, 2, 3} : Set (Fin 5))) →
        (Multiset.replicate m s(a, b)).filter
          (fun e ↦ ∀ v ∈ e, v ∈ ({1, 2, 3} : Set (Fin 5))) = 0 := by
      intro m a b h
      refine Multiset.filter_eq_nil.mpr fun e he ↦ ?_
      rw [Multiset.eq_of_mem_replicate he, Sym2.forall_mem_pair]
      exact h
    have hkeep : ∀ (m : ℕ) (a b : Fin 5),
        (a ∈ ({1, 2, 3} : Set (Fin 5)) ∧ b ∈ ({1, 2, 3} : Set (Fin 5))) →
        (Multiset.replicate m s(a, b)).filter
          (fun e ↦ ∀ v ∈ e, v ∈ ({1, 2, 3} : Set (Fin 5))) = Multiset.replicate m s(a, b) := by
      intro m a b h
      refine Multiset.filter_eq_self.mpr fun e he ↦ ?_
      rw [Multiset.eq_of_mem_replicate he, Sym2.forall_mem_pair]
      exact h
    rw [hkill (2 * k) 0 2 (by simp), hkill k 1 4 (by simp), hkill k 3 4 (by simp),
      hkeep y 1 2 (by simp), hkeep y 2 3 (by simp)]
    simp only [zero_add]
    rfl
  rw [← hmap, cutwidth_map_eq, cutwidth_threeVertexPath]

end ClaimLowerBound

/-! ### Proposition 4.1: Directed graph `H(k, y)` achieving `1.5x + y` -/

section PropositionLowerBound

/-- Edge index type for the `4k + 2y` edge occurrences of `lowerMultigraph k y`. -/
abbrev LowerEdgeIdx (k y : ℕ) : Type :=
  Fin (2 * k) ⊕ Fin k ⊕ Fin k ⊕ Fin y ⊕ Fin y

/-- Oriented endpoints of each edge occurrence in `lowerMultigraph k y`:
external edges are oriented topologically (`1 → 3`, `2 → 5`, `4 → 5`), while the `y` paths between
`2` and `3` (resp. `4` and `3`) use index `0` forward and indices `> 0` backward so that `{2, 3, 4}`
and its subdivision vertices form a single SCC when `y ≥ 2` (`main.tex:879-886`). -/
def lowerEdgeEndpoints (k y : ℕ) : LowerEdgeIdx k y → Fin 5 × Fin 5
  | Sum.inl _ => (0, 2)
  | Sum.inr (Sum.inl _) => (1, 4)
  | Sum.inr (Sum.inr (Sum.inl _)) => (3, 4)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => if i.val = 0 then (1, 2) else (2, 1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => if i.val = 0 then (3, 2) else (2, 3)

private theorem lowerEdgeEndpoints_ne (k y : ℕ) (idx : LowerEdgeIdx k y) :
    (lowerEdgeEndpoints k y idx).1 ≠ (lowerEdgeEndpoints k y idx).2 := by
  rcases idx with i | i | i | i | i <;> simp only [lowerEdgeEndpoints]
  · decide
  · decide
  · decide
  · split_ifs <;> decide
  · split_ifs <;> decide

/-- The vertex type of the directed graph `H(k, y)`: 5 base vertices plus one subdivision vertex
per edge occurrence of `G(k, y)`. -/
abbrev LowerDigraphVert (k y : ℕ) : Type :=
  Fin 5 ⊕ LowerEdgeIdx k y

/-- The directed graph `H(k, y)` constructed in the proof of Proposition 4.1
(`main.tex:874-889`). -/
def lowerCondensationGraph (k y : ℕ) : DirectedMultigraph (LowerDigraphVert k y) where
  edges :=
    (Finset.univ.val.map fun idx : LowerEdgeIdx k y ↦
      (Sum.inl (lowerEdgeEndpoints k y idx).1, Sum.inr idx)) +
    (Finset.univ.val.map fun idx : LowerEdgeIdx k y ↦
      (Sum.inr idx, Sum.inl (lowerEdgeEndpoints k y idx).2))
  loopless e he := by
    rcases Multiset.mem_add.mp he with h | h
    · rcases Multiset.mem_map.mp h with ⟨idx, _, rfl⟩
      exact Sum.inl_ne_inr
    · rcases Multiset.mem_map.mp h with ⟨idx, _, rfl⟩
      exact Sum.inr_ne_inl

private theorem indexedMultigraph_lowerEdgeEndpoints (k y : ℕ) :
    indexedMultigraph (lowerEdgeEndpoints k y) (lowerEdgeEndpoints_ne k y) =
      lowerMultigraph k y := by
  apply UndirectedMultigraph.ext
  rw [indexedMultigraph_edges]
  have hconst : ∀ (n : ℕ) (e : Sym2 (Fin 5)),
      (Finset.univ : Finset (Fin n)).val.map (fun _ ↦ e) = Multiset.replicate n e := by
    intro n e
    rw [Multiset.map_const', Finset.card_val, Finset.card_fin]
  have hpair23 : ∀ (i : Fin y),
      s((if i.val = 0 then ((1 : Fin 5), (2 : Fin 5)) else (2, 1)).1,
        (if i.val = 0 then ((1 : Fin 5), (2 : Fin 5)) else (2, 1)).2) = s(1, 2) := by
    intro i
    split_ifs <;> simp [Sym2.eq_swap]
  have hpair34 : ∀ (i : Fin y),
      s((if i.val = 0 then ((3 : Fin 5), (2 : Fin 5)) else (2, 3)).1,
        (if i.val = 0 then ((3 : Fin 5), (2 : Fin 5)) else (2, 3)).2) = s(2, 3) := by
    intro i
    split_ifs <;> simp [Sym2.eq_swap]
  rw [map_sum_univ_val, map_sum_univ_val, map_sum_univ_val, map_sum_univ_val]
  simp only [lowerEdgeEndpoints, hpair23, hpair34, hconst]
  simp only [lowerMultigraph, add_assoc]

/-- The underlying undirected multigraph of `lowerCondensationGraph k y` is precisely
`fullSubdivision (lowerEdgeEndpoints k y)`. -/
theorem underlying_lowerCondensationGraph (k y : ℕ) :
    (lowerCondensationGraph k y).underlying = fullSubdivision (lowerEdgeEndpoints k y) := by
  apply UndirectedMultigraph.ext
  rw [DirectedMultigraph.underlying_edges, fullSubdivision_edges]
  simp only [lowerCondensationGraph, Multiset.map_add, Multiset.map_map]
  rfl

/-- If the underlying undirected multigraph of `D` is simple, then `D` is oriented (and simple). -/
private theorem isOriented_of_underlying_isSimple {V : Type*} {D : DirectedMultigraph V}
    (h : D.underlying.IsSimple) : D.IsOriented := by
  rw [isSimple_iff_nodup, DirectedMultigraph.underlying_edges] at h
  rw [DirectedMultigraph.isOriented_iff]
  refine ⟨Multiset.Nodup.of_map _ h, fun u v huv hvu ↦ ?_⟩
  classical
  have hle : Multiset.replicate 2 s(u, v) ≤ D.edges.map fun e ↦ s(e.1, e.2) := by
    have hne : (u, v) ≠ (v, u) := fun heq ↦ D.loopless (u, v) huv (congrArg Prod.fst heq)
    have hsub : {(u, v), (v, u)} ≤ D.edges := by
      rw [Multiset.le_iff_count]
      intro p
      by_cases hp1 : p = (u, v)
      · subst hp1
        have hcount : Multiset.count (u, v) {(u, v), (v, u)} = 1 := by
          simp [hne]
        rw [hcount]
        exact Multiset.one_le_count_iff_mem.mpr huv
      · by_cases hp2 : p = (v, u)
        · subst hp2
          have hcount : Multiset.count (v, u) {(u, v), (v, u)} = 1 := by
            simp [Ne.symm hne]
          rw [hcount]
          exact Multiset.one_le_count_iff_mem.mpr hvu
        · have hnot : p ∉ ({(u, v), (v, u)} : Multiset (V × V)) := by simp [hp1, hp2]
          rw [Multiset.count_eq_zero.mpr hnot]
          exact Nat.zero_le _
    have hmap := Multiset.map_le_map (f := fun e : V × V ↦ s(e.1, e.2)) hsub
    simpa [Sym2.eq_swap, Multiset.replicate_succ] using hmap
  have hcount_le := (Multiset.nodup_iff_count_le_one.mp h) s(u, v)
  have h2_le := Multiset.le_count_iff_replicate_le.mpr hle
  omega

/-- `lowerCondensationGraph k y` is a simple oriented directed graph. -/
theorem lowerCondensationGraph_isOriented (k y : ℕ) :
    (lowerCondensationGraph k y).IsOriented := by
  apply isOriented_of_underlying_isSimple
  rw [underlying_lowerCondensationGraph]
  exact fullSubdivision_isSimple (lowerEdgeEndpoints k y) (lowerEdgeEndpoints_ne k y)

/-- `lowerCondensationGraph k y` is a simple directed graph. -/
theorem lowerCondensationGraph_isSimple (k y : ℕ) :
    (lowerCondensationGraph k y).IsSimple :=
  (lowerCondensationGraph_isOriented k y).isSimple

/-- Cutwidth of `lowerCondensationGraph k y` equals `min (3k + y) (max (2y) (2k))`. -/
theorem cutwidth_lowerCondensationGraph (k y : ℕ) :
    (lowerCondensationGraph k y).cutwidth = min (3 * k + y) (max (2 * y) (2 * k)) := by
  rw [DirectedMultigraph.cutwidth_eq_underlying, underlying_lowerCondensationGraph,
    cutwidth_fullSubdivision_eq _ (lowerEdgeEndpoints_ne k y),
    indexedMultigraph_lowerEdgeEndpoints, cutwidth_lowerMultigraph]

/-- Topological level of an edge-subdivision index in `LowerEdgeIdx k y`. -/
private def edgeIdxLevel {k y : ℕ} : LowerEdgeIdx k y → ℕ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 3
  | Sum.inr (Sum.inr (Sum.inl _)) => 3
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => 2

/-- Topological level function classifying the SCCs of `lowerCondensationGraph k y`:
level `0` is `{1}`, level `1` is the `2k` subdivision vertices of `{1, 3}`, level `2` is the
unique nontrivial SCC `C_mid`, level `3` is the `2k` subdivision vertices of `{2, 5}` and `{4, 5}`,
and level `4` is `{5}`. -/
private def hLevel {k y : ℕ} : LowerDigraphVert k y → ℕ
  | Sum.inl 0 => 0
  | Sum.inl 1 => 2
  | Sum.inl 2 => 2
  | Sum.inl 3 => 2
  | Sum.inl 4 => 4
  | Sum.inr idx => edgeIdxLevel idx

private theorem hLevel_arc {k y : ℕ} {a b : LowerDigraphVert k y}
    (h : (a, b) ∈ (lowerCondensationGraph k y).edges) :
    hLevel a ≤ hLevel b ∧ (hLevel a = hLevel b → hLevel a = 2) := by
  rcases Multiset.mem_add.mp h with h1 | h2
  · rcases Multiset.mem_map.mp h1 with ⟨idx, _, heq⟩
    have ha : a = Sum.inl (lowerEdgeEndpoints k y idx).1 := (congrArg Prod.fst heq).symm
    have hb : b = Sum.inr idx := (congrArg Prod.snd heq).symm
    subst ha; subst hb
    rcases idx with i | i | i | i | i <;>
      simp only [lowerEdgeEndpoints, hLevel, edgeIdxLevel]
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · split_ifs <;> simp
    · split_ifs <;> simp
  · rcases Multiset.mem_map.mp h2 with ⟨idx, _, heq⟩
    have ha : a = Sum.inr idx := (congrArg Prod.fst heq).symm
    have hb : b = Sum.inl (lowerEdgeEndpoints k y idx).2 := (congrArg Prod.snd heq).symm
    subst ha; subst hb
    rcases idx with i | i | i | i | i <;>
      simp only [lowerEdgeEndpoints, hLevel, edgeIdxLevel]
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
    · split_ifs <;> simp
    · split_ifs <;> simp

private theorem hLevel_le_of_reachable {k y : ℕ} {u v : LowerDigraphVert k y}
    (h : (lowerCondensationGraph k y).Reachable u v) : hLevel u ≤ hLevel v := by
  rw [DirectedMultigraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (hLevel_arc hstep).1

private theorem eq_of_reachable_of_hLevel_ne_two {k y : ℕ} {u v : LowerDigraphVert k y}
    (h : (lowerCondensationGraph k y).Reachable u v) (hl : hLevel u = hLevel v)
    (hne : hLevel u ≠ 2) : u = v := by
  rw [DirectedMultigraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | @tail b c hab hbc _ =>
    have h1 : hLevel u ≤ hLevel b :=
      hLevel_le_of_reachable ((DirectedMultigraph.reachable_iff_reflTransGen _ _ _).mpr hab)
    have h2 : hLevel b ≤ hLevel c := (hLevel_arc hbc).1
    have hbc_eq : hLevel b = hLevel c := by omega
    exact False.elim (hne (by have := (hLevel_arc hbc).2 hbc_eq; omega))

private theorem mem_edges_inl_sub {k y : ℕ} (idx : LowerEdgeIdx k y) :
    (Sum.inl (lowerEdgeEndpoints k y idx).1, Sum.inr idx) ∈
      (lowerCondensationGraph k y).edges :=
  Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨idx, Finset.mem_univ idx, rfl⟩))

private theorem mem_edges_sub_inl {k y : ℕ} (idx : LowerEdgeIdx k y) :
    (Sum.inr idx, Sum.inl (lowerEdgeEndpoints k y idx).2) ∈
      (lowerCondensationGraph k y).edges :=
  Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨idx, Finset.mem_univ idx, rfl⟩))

private theorem reachable_mid_center {k y : ℕ} (hy : 2 ≤ y) (u : LowerDigraphVert k y)
    (hu : hLevel u = 2) :
    (lowerCondensationGraph k y).Reachable u (Sum.inl 2) ∧
      (lowerCondensationGraph k y).Reachable (Sum.inl 2) u := by
  let i0 : Fin y := ⟨0, by omega⟩
  let i1 : Fin y := ⟨1, by omega⟩
  let s23_0 : LowerEdgeIdx k y := Sum.inr (Sum.inr (Sum.inr (Sum.inl i0)))
  let s23_1 : LowerEdgeIdx k y := Sum.inr (Sum.inr (Sum.inr (Sum.inl i1)))
  let s34_0 : LowerEdgeIdx k y := Sum.inr (Sum.inr (Sum.inr (Sum.inr i0)))
  let s34_1 : LowerEdgeIdx k y := Sum.inr (Sum.inr (Sum.inr (Sum.inr i1)))
  have h1_to_2 : (lowerCondensationGraph k y).Reachable (Sum.inl 1) (Sum.inl 2) := by
    have e1 : (Sum.inl 1, Sum.inr s23_0) ∈ (lowerCondensationGraph k y).edges := by
      simpa [s23_0, i0, lowerEdgeEndpoints] using mem_edges_inl_sub s23_0
    have e2 : (Sum.inr s23_0, Sum.inl 2) ∈ (lowerCondensationGraph k y).edges := by
      simpa [s23_0, i0, lowerEdgeEndpoints] using mem_edges_sub_inl s23_0
    exact (DirectedMultigraph.reachable_of_mem_edges e1).trans
      (DirectedMultigraph.reachable_of_mem_edges e2)
  have h2_to_1 : (lowerCondensationGraph k y).Reachable (Sum.inl 2) (Sum.inl 1) := by
    have e1 : (Sum.inl 2, Sum.inr s23_1) ∈ (lowerCondensationGraph k y).edges := by
      simpa [s23_1, i1, lowerEdgeEndpoints] using mem_edges_inl_sub s23_1
    have e2 : (Sum.inr s23_1, Sum.inl 1) ∈ (lowerCondensationGraph k y).edges := by
      simpa [s23_1, i1, lowerEdgeEndpoints] using mem_edges_sub_inl s23_1
    exact (DirectedMultigraph.reachable_of_mem_edges e1).trans
      (DirectedMultigraph.reachable_of_mem_edges e2)
  have h3_to_2 : (lowerCondensationGraph k y).Reachable (Sum.inl 3) (Sum.inl 2) := by
    have e1 : (Sum.inl 3, Sum.inr s34_0) ∈ (lowerCondensationGraph k y).edges := by
      simpa [s34_0, i0, lowerEdgeEndpoints] using mem_edges_inl_sub s34_0
    have e2 : (Sum.inr s34_0, Sum.inl 2) ∈ (lowerCondensationGraph k y).edges := by
      simpa [s34_0, i0, lowerEdgeEndpoints] using mem_edges_sub_inl s34_0
    exact (DirectedMultigraph.reachable_of_mem_edges e1).trans
      (DirectedMultigraph.reachable_of_mem_edges e2)
  have h2_to_3 : (lowerCondensationGraph k y).Reachable (Sum.inl 2) (Sum.inl 3) := by
    have e1 : (Sum.inl 2, Sum.inr s34_1) ∈ (lowerCondensationGraph k y).edges := by
      simpa [s34_1, i1, lowerEdgeEndpoints] using mem_edges_inl_sub s34_1
    have e2 : (Sum.inr s34_1, Sum.inl 3) ∈ (lowerCondensationGraph k y).edges := by
      simpa [s34_1, i1, lowerEdgeEndpoints] using mem_edges_sub_inl s34_1
    exact (DirectedMultigraph.reachable_of_mem_edges e1).trans
      (DirectedMultigraph.reachable_of_mem_edges e2)
  rcases u with v | idx
  · fin_cases v
    · simp [hLevel] at hu
    · exact ⟨h1_to_2, h2_to_1⟩
    · exact ⟨DirectedMultigraph.reachable_refl _ _, DirectedMultigraph.reachable_refl _ _⟩
    · exact ⟨h3_to_2, h2_to_3⟩
    · simp [hLevel] at hu
  · rcases idx with i | i | i | i | i
    · simp [hLevel, edgeIdxLevel] at hu
    · simp [hLevel, edgeIdxLevel] at hu
    · simp [hLevel, edgeIdxLevel] at hu
    · let idx' : LowerEdgeIdx k y := Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
      have e1 := mem_edges_inl_sub idx'
      have e2 := mem_edges_sub_inl idx'
      by_cases hi : i.val = 0
      · simp only [idx', lowerEdgeEndpoints, hi, ↓reduceIte] at e1 e2
        exact ⟨DirectedMultigraph.reachable_of_mem_edges e2,
          h2_to_1.trans (DirectedMultigraph.reachable_of_mem_edges e1)⟩
      · simp only [idx', lowerEdgeEndpoints, hi, ↓reduceIte] at e1 e2
        exact ⟨(DirectedMultigraph.reachable_of_mem_edges e2).trans h1_to_2,
          DirectedMultigraph.reachable_of_mem_edges e1⟩
    · let idx' : LowerEdgeIdx k y := Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))
      have e1 := mem_edges_inl_sub idx'
      have e2 := mem_edges_sub_inl idx'
      by_cases hi : i.val = 0
      · simp only [idx', lowerEdgeEndpoints, hi, ↓reduceIte] at e1 e2
        exact ⟨DirectedMultigraph.reachable_of_mem_edges e2,
          h2_to_3.trans (DirectedMultigraph.reachable_of_mem_edges e1)⟩
      · simp only [idx', lowerEdgeEndpoints, hi, ↓reduceIte] at e1 e2
        exact ⟨(DirectedMultigraph.reachable_of_mem_edges e2).trans h3_to_2,
          DirectedMultigraph.reachable_of_mem_edges e1⟩

/-- The unique nontrivial SCC `C_mid` of `lowerCondensationGraph k y` (`main.tex:880-886`). -/
private def midSccFinset (k y : ℕ) : Finset (LowerDigraphVert k y) :=
  Finset.univ.filter fun w ↦ hLevel w = 2

/-- Exact classification of every SCC of `lowerCondensationGraph k y` when `2 ≤ y`. -/
private theorem sccPart_lowerCondensationGraph {k y : ℕ} (hy : 2 ≤ y)
    (u : LowerDigraphVert k y) :
    (lowerCondensationGraph k y).sccPartition.part u =
      if hLevel u = 2 then midSccFinset k y else {u} := by
  by_cases hu : hLevel u = 2
  · simp only [hu, ↓reduceIte]
    ext w
    rw [DirectedMultigraph.mem_sccPartition_part_iff]
    simp only [midSccFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      have hl1 := hLevel_le_of_reachable h1
      have hl2 := hLevel_le_of_reachable h2
      omega
    · intro hw
      rcases reachable_mid_center hy u hu with ⟨hu2, h2u⟩
      rcases reachable_mid_center hy w hw with ⟨hw2, h2w⟩
      exact ⟨hu2.trans h2w, hw2.trans h2u⟩
  · simp only [hu, ↓reduceIte]
    ext w
    rw [DirectedMultigraph.mem_sccPartition_part_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have hl1 := hLevel_le_of_reachable h1
      have hl2 := hLevel_le_of_reachable h2
      exact (eq_of_reachable_of_hLevel_ne_two h1 (by omega) hu).symm
    · rintro rfl
      exact ⟨DirectedMultigraph.reachable_refl _ _, DirectedMultigraph.reachable_refl _ _⟩

/-- The induced subgraph of `lowerCondensationGraph k y` on the nontrivial SCC `C_mid` has
cutwidth `y` (`main.tex:892-893`). -/
private theorem cutwidth_midScc_lowerCondensationGraph {k y : ℕ} :
    ((lowerCondensationGraph k y).induce (midSccFinset k y : Set (LowerDigraphVert k y))).cutwidth =
      y := by
  let fMid : Fin y ⊕ Fin y → Fin 3 × Fin 3
    | Sum.inl i => if i.val = 0 then (0, 1) else (1, 0)
    | Sum.inr i => if i.val = 0 then (2, 1) else (1, 2)
  have hfMid : ∀ j : Fin y ⊕ Fin y, (fMid j).1 ≠ (fMid j).2 := by
    rintro (i | i) <;> simp only [fMid] <;> split_ifs <;> decide
  let embMid : Fin 3 ⊕ (Fin y ⊕ Fin y) ↪ LowerDigraphVert k y :=
    { toFun := fun x ↦ match x with
        | Sum.inl 0 => Sum.inl 1
        | Sum.inl 1 => Sum.inl 2
        | Sum.inl 2 => Sum.inl 3
        | Sum.inr (Sum.inl i) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
        | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
      inj' := by
        rintro (a | (i | i)) (b | (j | j)) h
        · fin_cases a <;> fin_cases b <;> simp_all
        · fin_cases a <;> simp at h
        · fin_cases a <;> simp at h
        · fin_cases b <;> simp at h
        · simp_all
        · simp at h
        · fin_cases b <;> simp at h
        · simp at h
        · simp_all }
  have hind : (fullSubdivision fMid).map embMid =
      ((lowerCondensationGraph k y).induce
        (midSccFinset k y : Set (LowerDigraphVert k y))).underlying := by
    classical
    apply UndirectedMultigraph.ext
    rw [map_edges, fullSubdivision_edges, DirectedMultigraph.underlying_induce,
      underlying_lowerCondensationGraph, induce_edges, fullSubdivision_edges]
    simp only [Multiset.map_add, Multiset.filter_add, Multiset.map_map]
    have hmem_mid : ∀ w : LowerDigraphVert k y,
        w ∈ (midSccFinset k y : Set (LowerDigraphVert k y)) ↔ hLevel w = 2 := by
      intro w
      simp [midSccFinset]
    have hkill_map : ∀ {α : Type} {instF : Fintype α}
        {instD : DecidablePred (fun e : Sym2 (LowerDigraphVert k y) ↦
          ∀ v ∈ e, v ∈ (midSccFinset k y : Set (LowerDigraphVert k y)))}
        (g : α → Sym2 (LowerDigraphVert k y)),
        (∀ a : α, ¬ ∀ v ∈ g a, hLevel v = 2) →
        @Multiset.filter _ _ instD ((@Finset.univ α instF).val.map g) = 0 := by
      intro α instF instD g hg
      refine Multiset.filter_eq_nil.mpr fun e he ↦ ?_
      rcases Multiset.mem_map.mp he with ⟨a, _, rfl⟩
      simpa [hmem_mid] using hg a
    have hkeep_map : ∀ {α : Type} {instF : Fintype α}
        {instD : DecidablePred (fun e : Sym2 (LowerDigraphVert k y) ↦
          ∀ v ∈ e, v ∈ (midSccFinset k y : Set (LowerDigraphVert k y)))}
        (g : α → Sym2 (LowerDigraphVert k y)),
        (∀ a : α, ∀ v ∈ g a, hLevel v = 2) →
        @Multiset.filter _ _ instD ((@Finset.univ α instF).val.map g) =
          (@Finset.univ α instF).val.map g := by
      intro α instF instD g hg
      refine Multiset.filter_eq_self.mpr fun e he ↦ ?_
      rcases Multiset.mem_map.mp he with ⟨a, _, rfl⟩
      simpa [hmem_mid] using hg a
    conv_rhs =>
      arg 1
      rw [map_sum_univ_val, map_sum_univ_val, map_sum_univ_val, map_sum_univ_val]
    conv_rhs =>
      arg 2
      rw [map_sum_univ_val, map_sum_univ_val, map_sum_univ_val, map_sum_univ_val]
    conv_lhs =>
      arg 1
      rw [map_sum_univ_val]
    conv_lhs =>
      arg 2
      rw [map_sum_univ_val]
    simp only [Multiset.filter_add]
    rw [hkill_map, hkill_map, hkill_map, hkeep_map, hkeep_map,
      hkill_map, hkill_map, hkill_map, hkeep_map, hkeep_map]
    · simp only [zero_add]
      have heq1 : ∀ i : Fin y,
          Sym2.map embMid s(Sum.inl (fMid (Sum.inl i)).1, Sum.inr (Sum.inl i)) =
            s(Sum.inl (lowerEdgeEndpoints k y (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))).1,
              Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) := by
        intro i; simp only [fMid, lowerEdgeEndpoints]; split_ifs <;> rfl
      have heq2 : ∀ i : Fin y,
          Sym2.map embMid s(Sum.inl (fMid (Sum.inr i)).1, Sum.inr (Sum.inr i)) =
            s(Sum.inl (lowerEdgeEndpoints k y (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))).1,
              Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) := by
        intro i; simp only [fMid, lowerEdgeEndpoints]; split_ifs <;> rfl
      have heq3 : ∀ i : Fin y,
          Sym2.map embMid s(Sum.inr (Sum.inl i), Sum.inl (fMid (Sum.inl i)).2) =
            s(Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))),
              Sum.inl (lowerEdgeEndpoints k y (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))).2) := by
        intro i; simp only [fMid, lowerEdgeEndpoints]; split_ifs <;> rfl
      have heq4 : ∀ i : Fin y,
          Sym2.map embMid s(Sum.inr (Sum.inr i), Sum.inl (fMid (Sum.inr i)).2) =
            s(Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))),
              Sum.inl (lowerEdgeEndpoints k y (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))).2) := by
        intro i; simp only [fMid, lowerEdgeEndpoints]; split_ifs <;> rfl
      have hm1 : (Finset.univ.val.map fun a ↦
            Sym2.map embMid s(Sum.inl (fMid (Sum.inl a)).1, Sum.inr (Sum.inl a))) =
          Finset.univ.val.map fun i : Fin y ↦
            s(Sum.inl (lowerEdgeEndpoints k y (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))).1,
              Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) :=
        congrArg (fun g ↦ Finset.univ.val.map g) (funext heq1)
      have hm2 : (Finset.univ.val.map fun a ↦
            Sym2.map embMid s(Sum.inl (fMid (Sum.inr a)).1, Sum.inr (Sum.inr a))) =
          Finset.univ.val.map fun i : Fin y ↦
            s(Sum.inl (lowerEdgeEndpoints k y (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))).1,
              Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) :=
        congrArg (fun g ↦ Finset.univ.val.map g) (funext heq2)
      have hm3 : (Finset.univ.val.map fun a ↦
            Sym2.map embMid s(Sum.inr (Sum.inl a), Sum.inl (fMid (Sum.inl a)).2)) =
          Finset.univ.val.map fun i : Fin y ↦
            s(Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))),
              Sum.inl (lowerEdgeEndpoints k y (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))).2) :=
        congrArg (fun g ↦ Finset.univ.val.map g) (funext heq3)
      have hm4 : (Finset.univ.val.map fun a ↦
            Sym2.map embMid s(Sum.inr (Sum.inr a), Sum.inl (fMid (Sum.inr a)).2)) =
          Finset.univ.val.map fun i : Fin y ↦
            s(Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))),
              Sum.inl (lowerEdgeEndpoints k y (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))).2) :=
        congrArg (fun g ↦ Finset.univ.val.map g) (funext heq4)
      change (Finset.univ.val.map fun a ↦
            Sym2.map embMid s(Sum.inl (fMid (Sum.inl a)).1, Sum.inr (Sum.inl a))) +
          (Finset.univ.val.map fun a ↦
            Sym2.map embMid s(Sum.inl (fMid (Sum.inr a)).1, Sum.inr (Sum.inr a))) +
          ((Finset.univ.val.map fun a ↦
            Sym2.map embMid s(Sum.inr (Sum.inl a), Sum.inl (fMid (Sum.inl a)).2)) +
          (Finset.univ.val.map fun a ↦
            Sym2.map embMid s(Sum.inr (Sum.inr a), Sum.inl (fMid (Sum.inr a)).2))) = _
      rw [hm1, hm2, hm3, hm4]
    all_goals
      intro i
      simp only [lowerEdgeEndpoints, Sym2.forall_mem_pair, hLevel, edgeIdxLevel]
      first
      | (simp; done)
      | (split_ifs <;> simp)
  have hidx_mid : indexedMultigraph fMid hfMid = threeVertexPath y := by
    apply UndirectedMultigraph.ext
    rw [indexedMultigraph_edges, map_sum_univ_val]
    have h1 : (fun i : Fin y ↦ s((fMid (Sum.inl i)).1, (fMid (Sum.inl i)).2)) =
        fun _ ↦ s((0 : Fin 3), 1) := by
      funext i; simp only [fMid]; split_ifs <;> simp [Sym2.eq_swap]
    have h2 : (fun i : Fin y ↦ s((fMid (Sum.inr i)).1, (fMid (Sum.inr i)).2)) =
        fun _ ↦ s((1 : Fin 3), 2) := by
      funext i; simp only [fMid]; split_ifs <;> simp [Sym2.eq_swap]
    rw [h1, h2, Multiset.map_const', Multiset.map_const', Finset.card_val, Finset.card_fin]
    rfl
  rw [DirectedMultigraph.cutwidth_eq_underlying, ← hind, cutwidth_map_eq,
    cutwidth_fullSubdivision_eq _ hfMid, hidx_mid, cutwidth_threeVertexPath]

/-- Maximum SCC cutwidth of `lowerCondensationGraph k y` is `y` when `2 ≤ y` (`main.tex:892`). -/
theorem maxSccCutwidth_lowerCondensationGraph {k y : ℕ} (hy : 2 ≤ y) :
    (lowerCondensationGraph k y).maxSccCutwidth = y := by
  rw [DirectedMultigraph.maxSccCutwidth_eq_iff]
  constructor
  · intro C hC
    rw [DirectedMultigraph.mem_sccPartition_parts_iff] at hC
    rcases hC with ⟨u, rfl⟩
    rw [sccPart_lowerCondensationGraph hy u]
    by_cases hu : hLevel u = 2
    · simp only [hu, ↓reduceIte, cutwidth_midScc_lowerCondensationGraph, le_refl]
    · simp only [hu, ↓reduceIte]
      have hempty : ((lowerCondensationGraph k y).induce
          (({u} : Finset (LowerDigraphVert k y)) : Set (LowerDigraphVert k y))).underlying =
          UndirectedMultigraph.empty (LowerDigraphVert k y) := by
        apply UndirectedMultigraph.ext
        rw [DirectedMultigraph.underlying_induce, empty_edges]
        apply Multiset.eq_zero_of_forall_notMem
        intro e he
        rw [mem_induce_edges_iff] at he
        rcases he with ⟨heG, hall⟩
        induction e using Sym2.ind with
        | _ a b =>
          have ha : a = u := by simpa using hall a (Sym2.mem_mk_left a b)
          have hb : b = u := by simpa using hall b (Sym2.mem_mk_right a b)
          rw [ha, hb] at heG
          exact (lowerCondensationGraph k y).underlying.loopless s(u, u) heG
            (Sym2.mk_isDiag_iff.mpr rfl)
      rw [DirectedMultigraph.cutwidth_eq_underlying, hempty, cutwidth_empty]
      exact Nat.zero_le y
  · refine ⟨midSccFinset k y, ?_, cutwidth_midScc_lowerCondensationGraph⟩
    have hmem : (lowerCondensationGraph k y).sccPartition.part (Sum.inl 2) ∈
        (lowerCondensationGraph k y).sccPartition.parts :=
      (lowerCondensationGraph k y).sccPartition.part_mem.mpr (Finset.mem_univ _)
    have heq : (lowerCondensationGraph k y).sccPartition.part (Sum.inl 2) = midSccFinset k y := by
      rw [sccPart_lowerCondensationGraph hy (Sum.inl 2)]
      simp [hLevel]
    rwa [heq] at hmem

/-- Cutwidth of the condensation multigraph of `lowerCondensationGraph k y` is `x = 2k` when
`2 ≤ y` (`main.tex:890-892`). -/
theorem cutwidth_condensation_lowerCondensationGraph {k y : ℕ} (hy : 2 ≤ y) :
    (lowerCondensationGraph k y).condensation.cutwidth = 2 * k := by
  classical
  let OuterIdx := Fin (2 * k) ⊕ Fin k ⊕ Fin k
  let fOuter : OuterIdx → Fin 3 × Fin 3
    | Sum.inl _ => (0, 1)
    | Sum.inr (Sum.inl _) => (1, 2)
    | Sum.inr (Sum.inr _) => (1, 2)
  have hfOuter : ∀ j : OuterIdx, (fOuter j).1 ≠ (fOuter j).2 := by
    rintro (i | i | i) <;> simp only [fOuter] <;> decide
  let liftOuter : Fin 3 ⊕ OuterIdx → LowerDigraphVert k y
    | Sum.inl 0 => Sum.inl 0
    | Sum.inl 1 => Sum.inl 2
    | Sum.inl 2 => Sum.inl 4
    | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inr (Sum.inl i)) => Sum.inr (Sum.inr (Sum.inl i))
    | Sum.inr (Sum.inr (Sum.inr i)) => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
  let P := (lowerCondensationGraph k y).sccPartition
  have hpart_mid : ∀ w : LowerDigraphVert k y, hLevel w = 2 →
      partOf P w = partOf P (Sum.inl 2) := by
    intro w hw
    apply Subtype.ext
    rw [partOf_val, partOf_val, sccPart_lowerCondensationGraph hy w,
      sccPart_lowerCondensationGraph hy (Sum.inl 2)]
    simp only [hw, ↓reduceIte]
    simp [hLevel]
  have hpart_sing : ∀ w : LowerDigraphVert k y, hLevel w ≠ 2 → P.part w = {w} := by
    intro w hw
    rw [sccPart_lowerCondensationGraph hy w]
    simp [hw]
  have hpart_ne_mid : ∀ w : LowerDigraphVert k y, hLevel w ≠ 2 →
      partOf P w ≠ partOf P (Sum.inl 2) := by
    intro w hw heq
    have hval : P.part w = P.part (Sum.inl 2) := by
      simpa [partOf_val] using congrArg Subtype.val heq
    rw [hpart_sing w hw, sccPart_lowerCondensationGraph hy (Sum.inl 2)] at hval
    simp only [hLevel, ↓reduceIte] at hval
    have hmem : Sum.inl 2 ∈ ({w} : Finset (LowerDigraphVert k y)) := by
      rw [hval]
      simp only [midSccFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [Finset.mem_singleton] at hmem
    exact hw (hmem ▸ rfl)
  let embOuter : Fin 3 ⊕ OuterIdx ↪ P.parts :=
    { toFun := fun x ↦ partOf P (liftOuter x)
      inj' := by
        intro a b hab
        have hval : P.part (liftOuter a) = P.part (liftOuter b) := by
          simpa [partOf_val] using congrArg Subtype.val hab
        have hne_of_ne : ∀ x : Fin 3 ⊕ OuterIdx, x ≠ Sum.inl 1 → hLevel (liftOuter x) ≠ 2 := by
          intro x hx
          rcases x with v | (i | i | i)
          · fin_cases v
            · simp [liftOuter, hLevel]
            · exact False.elim (hx rfl)
            · simp [liftOuter, hLevel]
          · simp [liftOuter, hLevel, edgeIdxLevel]
          · simp [liftOuter, hLevel, edgeIdxLevel]
          · simp [liftOuter, hLevel, edgeIdxLevel]
        by_cases ha : a = Sum.inl 1
        · subst ha
          by_cases hb : b = Sum.inl 1
          · exact hb.symm
          · exact False.elim (hpart_ne_mid (liftOuter b) (hne_of_ne b hb) hab.symm)
        · by_cases hb : b = Sum.inl 1
          · subst hb
            exact False.elim (hpart_ne_mid (liftOuter a) (hne_of_ne a ha) hab)
          · rw [hpart_sing _ (hne_of_ne a ha), hpart_sing _ (hne_of_ne b hb)] at hval
            have hlift : liftOuter a = liftOuter b := Finset.singleton_injective hval
            rcases a with va | (ia | ia | ia) <;> rcases b with vb | (ib | ib | ib)
            · fin_cases va <;> fin_cases vb <;> simp_all [liftOuter]
            · fin_cases va <;> simp [liftOuter] at hlift
            · fin_cases va <;> simp [liftOuter] at hlift
            · fin_cases va <;> simp [liftOuter] at hlift
            · fin_cases vb <;> simp [liftOuter] at hlift
            · simp_all [liftOuter]
            · simp [liftOuter] at hlift
            · simp [liftOuter] at hlift
            · fin_cases vb <;> simp [liftOuter] at hlift
            · simp [liftOuter] at hlift
            · simp_all [liftOuter]
            · simp [liftOuter] at hlift
            · fin_cases vb <;> simp [liftOuter] at hlift
            · simp [liftOuter] at hlift
            · simp [liftOuter] at hlift
            · simp_all [liftOuter] }
  have hcond : (fullSubdivision fOuter).map embOuter =
      (lowerCondensationGraph k y).condensation.underlying := by
    apply UndirectedMultigraph.ext
    rw [map_edges, fullSubdivision_edges, DirectedMultigraph.condensation_eq_quotient,
      DirectedMultigraph.underlying_quotient, quotient_edges, underlying_lowerCondensationGraph,
      fullSubdivision_edges]
    simp only [Multiset.map_add, Multiset.filter_add, Multiset.map_map]
    have hfilt_keep : ∀ {α : Type} {instF : Fintype α}
        {instD : DecidablePred (fun e : Sym2 (LowerDigraphVert k y) ↦
          ¬ (e.map (partOf (lowerCondensationGraph k y).sccPartition)).IsDiag)}
        (g : α → Sym2 (LowerDigraphVert k y)),
        (∀ a, ¬ ((g a).map (partOf (lowerCondensationGraph k y).sccPartition)).IsDiag) →
        @Multiset.filter _ _ instD ((@Finset.univ α instF).val.map g) =
          (@Finset.univ α instF).val.map g := by
      intro α instF instD g hg
      refine Multiset.filter_eq_self.mpr fun e he ↦ ?_
      rcases Multiset.mem_map.mp he with ⟨a, _, rfl⟩
      exact hg a
    have hfilt_kill : ∀ {α : Type} {instF : Fintype α}
        {instD : DecidablePred (fun e : Sym2 (LowerDigraphVert k y) ↦
          ¬ (e.map (partOf (lowerCondensationGraph k y).sccPartition)).IsDiag)}
        (g : α → Sym2 (LowerDigraphVert k y)),
        (∀ a, ((g a).map (partOf (lowerCondensationGraph k y).sccPartition)).IsDiag) →
        @Multiset.filter _ _ instD ((@Finset.univ α instF).val.map g) = 0 := by
      intro α instF instD g hg
      refine Multiset.filter_eq_nil.mpr fun e he ↦ ?_
      rcases Multiset.mem_map.mp he with ⟨a, _, rfl⟩
      exact not_not.mpr (hg a)
    have hne_pair : ∀ u v : LowerDigraphVert k y, hLevel u ≠ hLevel v →
        ¬ (Sym2.map (partOf P) s(u, v)).IsDiag := by
      intro u v hne hdiag
      have hpeq : partOf P u = partOf P v := Sym2.mk_isDiag_iff.mp hdiag
      have hv_mem : v ∈ P.part u := by
        rw [← partOf_val, hpeq]
        exact mem_partOf_self P v
      rcases (DirectedMultigraph.mem_sccPartition_part_iff _ u v).mp hv_mem with ⟨h1, h2⟩
      have hl1 := hLevel_le_of_reachable h1
      have hl2 := hLevel_le_of_reachable h2
      omega
    have heq_pair_mid : ∀ u v : LowerDigraphVert k y, hLevel u = 2 → hLevel v = 2 →
        (Sym2.map (partOf P) s(u, v)).IsDiag := by
      intro u v hu hv
      change (s(partOf P u, partOf P v)).IsDiag
      rw [Sym2.mk_isDiag_iff, hpart_mid u hu, hpart_mid v hv]
    conv_rhs =>
      arg 1; arg 2; arg 2
      rw [map_sum_univ_val, map_sum_univ_val, map_sum_univ_val, map_sum_univ_val]
    conv_rhs =>
      arg 2; arg 2; arg 2
      rw [map_sum_univ_val, map_sum_univ_val, map_sum_univ_val, map_sum_univ_val]
    conv_lhs =>
      arg 1
      rw [map_sum_univ_val, map_sum_univ_val]
    conv_lhs =>
      arg 2
      rw [map_sum_univ_val, map_sum_univ_val]
    simp only [Multiset.filter_add, Multiset.map_add]
    rw [hfilt_keep, hfilt_keep, hfilt_keep, hfilt_kill, hfilt_kill,
      hfilt_keep, hfilt_keep, hfilt_keep, hfilt_kill, hfilt_kill]
    · simp only [Multiset.map_zero, add_zero, Multiset.map_map]
      have h1l : (fun i : Fin (2 * k) ↦
            Sym2.map embOuter s(Sum.inl (fOuter (Sum.inl i)).1, Sum.inr (Sum.inl i))) =
          (Sym2.map (partOf P)) ∘
            fun i : Fin (2 * k) ↦ s(Sum.inl (lowerEdgeEndpoints k y (Sum.inl i)).1,
              Sum.inr (Sum.inl i)) := by
        funext i; rfl
      have h2l : (fun i : Fin k ↦
            Sym2.map embOuter s(Sum.inl (fOuter (Sum.inr (Sum.inl i))).1,
              Sum.inr (Sum.inr (Sum.inl i)))) =
          (Sym2.map (partOf P)) ∘
            fun i : Fin k ↦ s(Sum.inl (lowerEdgeEndpoints k y (Sum.inr (Sum.inl i))).1,
              Sum.inr (Sum.inr (Sum.inl i))) := by
        funext i
        change s(partOf P (Sum.inl 2), partOf P (Sum.inr (Sum.inr (Sum.inl i)))) =
          s(partOf P (Sum.inl 1), partOf P (Sum.inr (Sum.inr (Sum.inl i))))
        rw [hpart_mid (Sum.inl 1) rfl]
      have h3l : (fun i : Fin k ↦
            Sym2.map embOuter s(Sum.inl (fOuter (Sum.inr (Sum.inr i))).1,
              Sum.inr (Sum.inr (Sum.inr i)))) =
          (Sym2.map (partOf P)) ∘
            fun i : Fin k ↦ s(Sum.inl (lowerEdgeEndpoints k y (Sum.inr (Sum.inr (Sum.inl i)))).1,
              Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) := by
        funext i
        change s(partOf P (Sum.inl 2), partOf P (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) =
          s(partOf P (Sum.inl 3), partOf P (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
        rw [hpart_mid (Sum.inl 3) rfl]
      have h1r : (fun i : Fin (2 * k) ↦
            Sym2.map embOuter s(Sum.inr (Sum.inl i), Sum.inl (fOuter (Sum.inl i)).2)) =
          (Sym2.map (partOf P)) ∘
            fun i : Fin (2 * k) ↦ s(Sum.inr (Sum.inl i),
              Sum.inl (lowerEdgeEndpoints k y (Sum.inl i)).2) := by
        funext i; rfl
      have h2r : (fun i : Fin k ↦
            Sym2.map embOuter s(Sum.inr (Sum.inr (Sum.inl i)),
              Sum.inl (fOuter (Sum.inr (Sum.inl i))).2)) =
          (Sym2.map (partOf P)) ∘
            fun i : Fin k ↦ s(Sum.inr (Sum.inr (Sum.inl i)),
              Sum.inl (lowerEdgeEndpoints k y (Sum.inr (Sum.inl i))).2) := by
        funext i; rfl
      have h3r : (fun i : Fin k ↦
            Sym2.map embOuter s(Sum.inr (Sum.inr (Sum.inr i)),
              Sum.inl (fOuter (Sum.inr (Sum.inr i))).2)) =
          (Sym2.map (partOf P)) ∘
            fun i : Fin k ↦ s(Sum.inr (Sum.inr (Sum.inr (Sum.inl i))),
              Sum.inl (lowerEdgeEndpoints k y (Sum.inr (Sum.inr (Sum.inl i)))).2) := by
        funext i; rfl
      change (Finset.univ.val.map fun a ↦
            Sym2.map embOuter s(Sum.inl (fOuter (Sum.inl a)).1, Sum.inr (Sum.inl a))) +
          ((Finset.univ.val.map fun a ↦
            Sym2.map embOuter s(Sum.inl (fOuter (Sum.inr (Sum.inl a))).1,
              Sum.inr (Sum.inr (Sum.inl a)))) +
          (Finset.univ.val.map fun a ↦
            Sym2.map embOuter s(Sum.inl (fOuter (Sum.inr (Sum.inr a))).1,
              Sum.inr (Sum.inr (Sum.inr a))))) +
          ((Finset.univ.val.map fun a ↦
            Sym2.map embOuter s(Sum.inr (Sum.inl a), Sum.inl (fOuter (Sum.inl a)).2)) +
          ((Finset.univ.val.map fun a ↦
            Sym2.map embOuter s(Sum.inr (Sum.inr (Sum.inl a)),
              Sum.inl (fOuter (Sum.inr (Sum.inl a))).2)) +
          (Finset.univ.val.map fun a ↦
            Sym2.map embOuter s(Sum.inr (Sum.inr (Sum.inr a)),
              Sum.inl (fOuter (Sum.inr (Sum.inr a))).2)))) = _
      rw [h1l, h2l, h3l, h1r, h2r, h3r]
    all_goals
      first
      | (intro _; exact hne_pair _ _ (by simp [lowerEdgeEndpoints, hLevel, edgeIdxLevel]))
      | (intro i; simp only [lowerEdgeEndpoints]; split_ifs <;> exact heq_pair_mid _ _ rfl rfl)
  have hidx_outer : indexedMultigraph fOuter hfOuter = threeVertexPath (2 * k) := by
    apply UndirectedMultigraph.ext
    rw [indexedMultigraph_edges, map_sum_univ_val, map_sum_univ_val]
    simp only [fOuter, Multiset.map_const', Finset.card_val, Finset.card_fin]
    have h2k : 2 * k = k + k := Nat.two_mul k
    simp only [threeVertexPath, h2k, Multiset.replicate_add]
  rw [DirectedMultigraph.cutwidth_eq_underlying, ← hcond, cutwidth_map_eq,
    cutwidth_fullSubdivision_eq _ hfOuter, hidx_outer, cutwidth_threeVertexPath]

/-- **Proposition 4.1 (`prp:lower-bound-condensation`, `main.tex:834-840`)**: for every even
integer `x ≥ 2` and every integer `y ≥ 1.5x` (stated as `3 * x ≤ 2 * y`), there exists a finite
simple oriented directed graph `H` (also representable as a loopless Mathlib `Digraph`) whose
cutwidth is `1.5x + y`, whose condensation multigraph has cutwidth `x`, and whose maximum SCC
cutwidth is `y`. -/
theorem exists_digraph_lower_bound_condensation {x y : ℕ} (heven : Even x) (hx : 2 ≤ x)
    (hy : 3 * x ≤ 2 * y) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : DirectedMultigraph V),
      H.IsSimple ∧
      H.IsOriented ∧
      (H.cutwidth : ℚ) = (3 / 2 : ℚ) * x + y ∧
      H.cutwidth = 3 * (x / 2) + y ∧
      H.condensation.cutwidth = x ∧
      H.maxSccCutwidth = y ∧
      (∀ C ∈ H.sccPartition.parts, (H.induce (C : Set V)).cutwidth ≤ y) ∧
      (∃ C ∈ H.sccPartition.parts, (H.induce (C : Set V)).cutwidth = y) := by
  rcases heven with ⟨k, rfl⟩
  have hk2 : 2 * k = k + k := Nat.two_mul k
  have hy2 : 2 ≤ y := by omega
  have h3ky : 3 * k ≤ y := by omega
  refine ⟨LowerDigraphVert k y, inferInstance, inferInstance, lowerCondensationGraph k y,
    lowerCondensationGraph_isSimple k y, lowerCondensationGraph_isOriented k y, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · have hcw : (lowerCondensationGraph k y).cutwidth = 3 * k + y := by
      rw [cutwidth_lowerCondensationGraph]
      omega
    rw [hcw]
    push_cast
    linarith
  · rw [cutwidth_lowerCondensationGraph]
    omega
  · rw [cutwidth_condensation_lowerCondensationGraph hy2, hk2]
  · exact maxSccCutwidth_lowerCondensationGraph hy2
  · exact (DirectedMultigraph.maxSccCutwidth_le_iff _).mp
      (maxSccCutwidth_lowerCondensationGraph hy2).le
  · exact ((DirectedMultigraph.maxSccCutwidth_eq_iff _).mp
      (maxSccCutwidth_lowerCondensationGraph hy2)).2

/-- **Figure 2 example (`fig:counterex`, `main.tex:842-844`)**: for `x = 2` and `y = 3`,
`lowerCondensationGraph 1 3` is a simple oriented directed graph with condensation cutwidth `2`,
maximum SCC cutwidth `3`, and cutwidth `6` (exceeding `x + y = 5`). -/
theorem figure_two_example :
    (lowerCondensationGraph 1 3).IsSimple ∧
    (lowerCondensationGraph 1 3).IsOriented ∧
    (lowerCondensationGraph 1 3).condensation.cutwidth = 2 ∧
    (lowerCondensationGraph 1 3).maxSccCutwidth = 3 ∧
    (lowerCondensationGraph 1 3).cutwidth = 6 := by
  refine ⟨lowerCondensationGraph_isSimple 1 3, lowerCondensationGraph_isOriented 1 3,
    cutwidth_condensation_lowerCondensationGraph (by omega),
    maxSccCutwidth_lowerCondensationGraph (by omega), ?_⟩
  rw [cutwidth_lowerCondensationGraph]
  decide

end PropositionLowerBound

end Papers.arxiv_2504_01574
