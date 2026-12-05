module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Chandra
   Chekuri, Shubhang Kulkarni, "Hypergraph Splitting-Off via Element-Connectivity Preserving
   Reductions", arXiv:2508.18637, https://arxiv.org/abs/2508.18637. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Multigraph Cuts, Local Edge-Connectivity, Bridges, and Splitting-Off

This module provides cut-function, submodularity/posimodularity, local edge-connectivity,
cut-edge (bridge), and splitting-off primitives on `Combinatorics.Multigraph` used to prove
Mader's splitting-off theorem (Theorem 1.1 / `thm:mader` in `arXiv:2508.18637`).

## Main definitions

- `Papers.arxiv_2508_18637.mgCutEdges`, `Papers.arxiv_2508_18637.mgCutSize`,
  `Papers.arxiv_2508_18637.mgCrossEdges`: multigraph cut and cross edge sets and sizes.
- `Papers.arxiv_2508_18637.mgLocalEdgeConn`: local edge-connectivity `λ_G(x, y)`.
- `Papers.arxiv_2508_18637.IsMgCutEdge`: cut-edge (bridge) predicate in a multigraph.
- `Papers.arxiv_2508_18637.splitOffMultigraph`: replacing two distinct edges `su, sv` with `uv`.

## Main results

- `Papers.arxiv_2508_18637.mgCutSize_add_eq_inter_add_union_add`: exact cut submodularity.
- `Papers.arxiv_2508_18637.mgCutSize_add_eq_sdiff_add_sdiff_add`: exact cut posimodularity.
- `Papers.arxiv_2508_18637.isMgCutEdge_iff_exists_mgCutEdges_eq_singleton`: bridge
  characterization via singleton cuts.
- `Papers.arxiv_2508_18637.splitOffMultigraph_mgCutSize`: exact cut-size formula after
  splitting off two edges incident to `s`.

## References

- W. Mader, *A reduction method for edge-connectivity in graphs*, Ann. Discrete Math. 3 (1978),
  145–164.
- K. Chandrasekaran, C. Chekuri, S. Kulkarni, *Hypergraph Splitting-Off via
  Element-Connectivity Preserving Reductions*, arXiv:2508.18637 (2025), Theorem 1.1.
-/

public section

namespace Papers.arxiv_2508_18637

open Combinatorics Finset

section MultigraphCuts

variable {V E : Type*}

/-- The set of edges of a finite-edge multigraph `G` with one endpoint in `S` and one outside
`S`. -/
noncomputable def mgCutEdges [Finite E] (G : Multigraph V E) (S : Finset V) : Finset E := by
  have : Fintype E := Fintype.ofFinite E
  classical
  exact Finset.univ.filter fun e ↦ ∃ u ∈ S, ∃ v ∉ S, G.IsLink e u v

/-- The number of edges of `G` crossing `S`. -/
noncomputable def mgCutSize [Finite E] (G : Multigraph V E) (S : Finset V) : ℕ :=
  #(mgCutEdges G S)

/-- The set of edges of `G` having one endpoint in `A` and the other in `B`. -/
noncomputable def mgCrossEdges [Finite E] (G : Multigraph V E) (A B : Finset V) : Finset E := by
  have : Fintype E := Fintype.ofFinite E
  classical
  exact Finset.univ.filter fun e ↦ ∃ u ∈ A, ∃ v ∈ B, G.IsLink e u v

theorem mgCutSize_eq_card [Finite E] (G : Multigraph V E) (S : Finset V) :
    mgCutSize G S = #(mgCutEdges G S) := by
  rfl

theorem mem_mgCutEdges_iff [Finite E] {G : Multigraph V E} {S : Finset V} {e : E} :
    e ∈ mgCutEdges G S ↔ ∃ u ∈ S, ∃ v ∉ S, G.IsLink e u v := by
  classical
  simp [mgCutEdges]

theorem mem_mgCrossEdges_iff [Finite E] {G : Multigraph V E} {A B : Finset V} {e : E} :
    e ∈ mgCrossEdges G A B ↔ ∃ u ∈ A, ∃ v ∈ B, G.IsLink e u v := by
  classical
  simp [mgCrossEdges]

theorem mgCutEdges_compl [Fintype V] [Finite E] [DecidableEq V] (G : Multigraph V E)
    (S : Finset V) : mgCutEdges G Sᶜ = mgCutEdges G S := by
  ext e
  simp only [mem_mgCutEdges_iff, Finset.mem_compl, not_not]
  exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, h.symm⟩,
    fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, h.symm⟩⟩

theorem mgCutSize_compl [Fintype V] [Finite E] [DecidableEq V] (G : Multigraph V E)
    (S : Finset V) : mgCutSize G Sᶜ = mgCutSize G S := by
  simp [mgCutSize, mgCutEdges_compl]

private lemma card_finset_eq_sum_boole [Fintype E] (s : Finset E) [DecidablePred (· ∈ s)] :
    #s = ∑ e : E, if e ∈ s then (1 : ℕ) else 0 := by
  have hfilt : s = Finset.univ.filter (fun e ↦ e ∈ s) := by ext e; simp
  conv_lhs => rw [hfilt]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

theorem mgCutIndicator_isLink [Finite E] {G : Multigraph V E} {S : Finset V} {e : E} {a b : V}
    (h : G.IsLink e a b) :
    (e ∈ mgCutEdges G S) ↔ (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S) := by
  rw [mem_mgCutEdges_iff]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    have heq : s(a, b) = s(u, v) := h.ends_eq.symm.trans huv.ends_eq
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact ⟨a, ha, b, hb, h⟩
    · exact ⟨b, hb, a, ha, h.symm⟩

theorem mgCrossIndicator_isLink [Finite E] {G : Multigraph V E} {A B : Finset V} {e : E} {a b : V}
    (h : G.IsLink e a b) :
    (e ∈ mgCrossEdges G A B) ↔ (a ∈ A ∧ b ∈ B) ∨ (b ∈ A ∧ a ∈ B) := by
  rw [mem_mgCrossEdges_iff]
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    have heq : s(a, b) = s(u, v) := h.ends_eq.symm.trans huv.ends_eq
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact ⟨a, ha, b, hb, h⟩
    · exact ⟨b, hb, a, ha, h.symm⟩

/-- Exact submodular identity for multigraph cuts. -/
theorem mgCutSize_add_eq_inter_add_union_add [Finite E] [DecidableEq V] (G : Multigraph V E)
    (X Y : Finset V) :
    mgCutSize G X + mgCutSize G Y =
      mgCutSize G (X ∩ Y) + mgCutSize G (X ∪ Y) + 2 * #(mgCrossEdges G (X \ Y) (Y \ X)) := by
  have : Fintype E := Fintype.ofFinite E
  classical
  simp only [mgCutSize, card_finset_eq_sum_boole, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases G.exists_isLink e with ⟨a, b, hab⟩
  have hX := mgCutIndicator_isLink (S := X) hab
  have hY := mgCutIndicator_isLink (S := Y) hab
  have hI := mgCutIndicator_isLink (S := X ∩ Y) hab
  have hU := mgCutIndicator_isLink (S := X ∪ Y) hab
  have hC := mgCrossIndicator_isLink (A := X \ Y) (B := Y \ X) hab
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hI hU hC
  by_cases haX : a ∈ X <;> by_cases haY : a ∈ Y <;>
    by_cases hbX : b ∈ X <;> by_cases hbY : b ∈ Y <;>
    simp [hX, hY, hI, hU, hC, haX, haY, hbX, hbY]

/-- Exact posimodular identity for multigraph cuts. -/
theorem mgCutSize_add_eq_sdiff_add_sdiff_add [Fintype V] [Finite E] [DecidableEq V]
    (G : Multigraph V E) (X Y : Finset V) :
    mgCutSize G X + mgCutSize G Y =
      mgCutSize G (X \ Y) + mgCutSize G (Y \ X) +
        2 * #(mgCrossEdges G (X ∩ Y) (X ∪ Y)ᶜ) := by
  classical
  have h1 : X ∩ Yᶜ = X \ Y := by ext v; simp
  have h2 : X ∪ Yᶜ = (Y \ X)ᶜ := by ext v; simp; tauto
  have h3 : X \ Yᶜ = X ∩ Y := by ext v; simp
  have h4 : Yᶜ \ X = (X ∪ Y)ᶜ := by ext v; simp; tauto
  have hsub := mgCutSize_add_eq_inter_add_union_add G X Yᶜ
  rw [mgCutSize_compl, h1, h2, mgCutSize_compl, h3, h4] at hsub
  exact hsub

/-- Disjoint sets with no crossing edges have additive cut sizes. -/
theorem mgCutSize_union_of_disjoint_of_no_cross [Finite E] [DecidableEq V] (G : Multigraph V E)
    {A B : Finset V} (hAB : Disjoint A B) (hcross : mgCrossEdges G A B = ∅) :
    mgCutSize G (A ∪ B) = mgCutSize G A + mgCutSize G B := by
  have h1 := mgCutSize_add_eq_inter_add_union_add G A B
  have hI : A ∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.1 hAB
  have hA : A \ B = A := Finset.sdiff_eq_self_of_disjoint hAB
  have hB : B \ A = B := Finset.sdiff_eq_self_of_disjoint hAB.symm
  have hE : mgCutSize G (∅ : Finset V) = 0 := by
    simp [mgCutSize, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, mem_mgCutEdges_iff]
  rw [hI, hE, hA, hB, hcross, Finset.card_empty] at h1
  omega

/-- Local edge-connectivity `λ_G(x, y)` in a finite multigraph: the minimum cut size separating
`x` from `y`. -/
noncomputable def mgLocalEdgeConn [Finite E] (G : Multigraph V E) (x y : V) : ℕ :=
  sInf { k : ℕ | ∃ S : Finset V, x ∈ S ∧ y ∉ S ∧ mgCutSize G S = k }

theorem mgLocalEdgeConn_le_mgCutSize [Finite E] {G : Multigraph V E} {x y : V} {S : Finset V}
    (hx : x ∈ S) (hy : y ∉ S) : mgLocalEdgeConn G x y ≤ mgCutSize G S :=
  Nat.sInf_le ⟨S, hx, hy, rfl⟩

theorem exists_mgCutSize_eq_mgLocalEdgeConn [Finite E] (G : Multigraph V E) {x y : V}
    (hxy : x ≠ y) : ∃ S : Finset V, x ∈ S ∧ y ∉ S ∧ mgCutSize G S = mgLocalEdgeConn G x y := by
  have hne : { k : ℕ | ∃ S : Finset V, x ∈ S ∧ y ∉ S ∧ mgCutSize G S = k }.Nonempty :=
    ⟨mgCutSize G {x}, {x}, Finset.mem_singleton_self x, by simp [hxy.symm], rfl⟩
  exact Nat.sInf_mem hne

theorem mgLocalEdgeConn_comm [Finite V] [Finite E] (G : Multigraph V E) (x y : V) :
    mgLocalEdgeConn G x y = mgLocalEdgeConn G y x := by
  have : Fintype V := Fintype.ofFinite V
  classical
  have hset : { k : ℕ | ∃ S : Finset V, x ∈ S ∧ y ∉ S ∧ mgCutSize G S = k } =
      { k : ℕ | ∃ S : Finset V, y ∈ S ∧ x ∉ S ∧ mgCutSize G S = k } := by
    ext k
    constructor
    · rintro ⟨S, hx, hy, rfl⟩
      exact ⟨Sᶜ, by simp [hy], by simp [hx], mgCutSize_compl G S⟩
    · rintro ⟨S, hy, hx, rfl⟩
      exact ⟨Sᶜ, by simp [hx], by simp [hy], mgCutSize_compl G S⟩
  simp [mgLocalEdgeConn, hset]

/-- Two vertices `a, b` are reachable in `G` without using edge `e₀`. -/
@[expose] def MgReachableWithout (G : Multigraph V E) (e₀ : E) (a b : V) : Prop :=
  Relation.ReflTransGen (fun x y ↦ ∃ e : E, e ≠ e₀ ∧ G.IsLink e x y) a b

/-- An edge `e₀` of a multigraph `G` is a *cut edge* (bridge) if deleting `e₀` disconnects its
endpoints. -/
@[expose] def IsMgCutEdge (G : Multigraph V E) (e₀ : E) : Prop :=
  ∃ a b : V, G.IsLink e₀ a b ∧ ¬ MgReachableWithout G e₀ a b

/-- An edge `e₀` is a cut edge iff it is the unique edge crossing some vertex cut `S`. -/
theorem isMgCutEdge_iff_exists_mgCutEdges_eq_singleton [Finite V] [Finite E]
    (G : Multigraph V E) (e₀ : E) :
    IsMgCutEdge G e₀ ↔ ∃ S : Finset V, mgCutEdges G S = {e₀} := by
  have : Fintype V := Fintype.ofFinite V
  classical
  constructor
  · rintro ⟨a, b, hab, hnr⟩
    let S : Finset V := Finset.univ.filter fun v ↦ MgReachableWithout G e₀ a v
    refine ⟨S, ?_⟩
    ext e
    rw [mem_mgCutEdges_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨u, hu, v, hv, huv⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      by_contra hne
      exact hv (hu.tail ⟨e, hne, huv⟩)
    · rintro rfl
      refine ⟨a, ?_, b, ?_, hab⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact .refl
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hnr
  · rintro ⟨S, hS⟩
    have he₀ : e₀ ∈ mgCutEdges G S := hS ▸ Finset.mem_singleton_self e₀
    obtain ⟨a, ha, b, hb, hab⟩ := mem_mgCutEdges_iff.1 he₀
    refine ⟨a, b, hab, fun hreach ↦ ?_⟩
    have hstay : ∀ ⦃x y⦄, MgReachableWithout G e₀ x y → x ∈ S → y ∈ S := by
      intro x y hr
      induction hr with
      | refl => exact id
      | tail _ hstep ih =>
        intro hx
        have hmid := ih hx
        rcases hstep with ⟨e, hne, he⟩
        by_contra hout
        have hem : e ∈ mgCutEdges G S := mem_mgCutEdges_iff.2 ⟨_, hmid, _, hout, he⟩
        rw [hS, Finset.mem_singleton] at hem
        exact hne hem
    exact hb (hstay hreach ha)

/-- Replacing two distinct edges `e₁ = su` and `e₂ = sv` incident to `s` by an edge `uv`
(dropping both edges when `u = v` so looplessness is preserved). -/
noncomputable def splitOffMultigraph (G : Multigraph V E) (e₁ e₂ : E) (u v : V) :
    Multigraph V { e : E // e ≠ e₂ ∧ (u ≠ v ∨ e ≠ e₁) } where
  ends e := @ite (Sym2 V) (e.1 = e₁) (Classical.dec _) s(u, v) (G.ends e.1)

theorem splitOffMultigraph_ends (G : Multigraph V E) (e₁ e₂ : E) (u v : V)
    (e : { e : E // e ≠ e₂ ∧ (u ≠ v ∨ e ≠ e₁) }) :
    (splitOffMultigraph G e₁ e₂ u v).ends e =
      @ite (Sym2 V) (e.1 = e₁) (Classical.dec _) s(u, v) (G.ends e.1) := by
  rfl

theorem splitOffMultigraph_isLoopless {G : Multigraph V E} (hloop : G.IsLoopless)
    (e₁ e₂ : E) (u v : V) : (splitOffMultigraph G e₁ e₂ u v).IsLoopless := by
  classical
  rw [Multigraph.isLoopless_iff]
  intro e
  rw [splitOffMultigraph_ends, Subsingleton.elim (Classical.dec (e.1 = e₁)) inferInstance]
  split_ifs with h
  · have huv : u ≠ v := e.2.2.resolve_right (not_not.2 h)
    simpa [Sym2.mk_isDiag_iff] using huv
  · exact (Multigraph.isLoopless_iff G).1 hloop e.1

theorem splitOffMultigraph_mgCutSize [Finite E] [DecidableEq V] {G : Multigraph V E}
    {s u v : V} {e₁ e₂ : E} (hne : e₁ ≠ e₂) (h₁ : G.IsLink e₁ s u) (h₂ : G.IsLink e₂ s v)
    {S : Finset V} (hs : s ∉ S) :
    mgCutSize (splitOffMultigraph G e₁ e₂ u v) S =
      if u ∈ S ∧ v ∈ S then mgCutSize G S - 2 else mgCutSize G S := by
  have : Fintype E := Fintype.ofFinite E
  classical
  let P : E → Prop := fun e ↦ e ≠ e₂ ∧ (u ≠ v ∨ e ≠ e₁)
  let G' := splitOffMultigraph G e₁ e₂ u v
  have hsumG : mgCutSize G S =
      (if e₁ ∈ mgCutEdges G S then 1 else 0) + (if e₂ ∈ mgCutEdges G S then 1 else 0) +
        ∑ e ∈ (Finset.univ.erase e₁).erase e₂, if e ∈ mgCutEdges G S then 1 else 0 := by
    rw [mgCutSize, card_finset_eq_sum_boole]
    have he₂ : e₂ ∈ (Finset.univ : Finset E) := Finset.mem_univ _
    have he₁ : e₁ ∈ (Finset.univ : Finset E).erase e₂ :=
      Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ he₂, ← Finset.add_sum_erase _ _ he₁, Finset.erase_right_comm]
    omega
  have h1c : (e₁ ∈ mgCutEdges G S) ↔ u ∈ S := by
    rw [mgCutIndicator_isLink h₁]; simp [hs]
  have h2c : (e₂ ∈ mgCutEdges G S) ↔ v ∈ S := by
    rw [mgCutIndicator_isLink h₂]; simp [hs]
  have hother : ∀ e : { x : E // P x }, e.1 ≠ e₁ →
      (e ∈ mgCutEdges G' S ↔ e.1 ∈ mgCutEdges G S) := by
    intro e he₁
    rcases G.exists_isLink e.1 with ⟨a, b, hab⟩
    have hab' : G'.IsLink e a b := by
      rw [Multigraph.isLink_iff, splitOffMultigraph_ends,
        Subsingleton.elim (Classical.dec (e.1 = e₁)) inferInstance,
        ite_eq_right_iff.2 fun h ↦ False.elim (he₁ h)]
      exact hab.ends_eq
    rw [mgCutIndicator_isLink hab', mgCutIndicator_isLink hab]
  have hrest :
      (∑ e ∈ (Finset.univ : Finset { x : E // P x }).filter (fun x ↦ x.1 ≠ e₁),
        if e ∈ mgCutEdges G' S then 1 else 0) =
      ∑ e ∈ (Finset.univ.erase e₁).erase e₂, if e ∈ mgCutEdges G S then 1 else 0 := by
    refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_erase.2 ⟨x.2.1, Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩⟩
    · intro x _ y _ hxy; exact Subtype.ext hxy
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at he
      exact ⟨⟨e, he.1, Or.inr he.2⟩, by simp [he.2], rfl⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp [hother x hx]
  by_cases huv : u = v
  · subst huv
    have hnone : ∀ x : { x : E // P x }, x.1 ≠ e₁ := fun x ↦ x.2.2.resolve_left (not_not.2 rfl)
    have hfilt :
        (Finset.univ : Finset { x : E // P x }).filter (fun x ↦ x.1 ≠ e₁) = Finset.univ := by
      ext x; simp [hnone x]
    have hG' : mgCutSize G' S =
        ∑ e ∈ (Finset.univ.erase e₁).erase e₂, if e ∈ mgCutEdges G S then 1 else 0 := by
      rw [mgCutSize, card_finset_eq_sum_boole, ← hrest, hfilt]
    by_cases hu : u ∈ S
    · simp only [h1c, h2c, hu, ↓reduceIte] at hsumG
      change mgCutSize G' S = _
      simp only [hu, and_self, ↓reduceIte, hG', hsumG]
      omega
    · simp only [h1c, h2c, hu, ↓reduceIte] at hsumG
      change mgCutSize G' S = _
      simp only [hu, and_self, ↓reduceIte, hG', hsumG]
      omega
  · let e₁' : { x : E // P x } := ⟨e₁, hne, Or.inl huv⟩
    have hlink₁ : G'.IsLink e₁' u v := by
      rw [Multigraph.isLink_iff, splitOffMultigraph_ends,
        Subsingleton.elim (Classical.dec (e₁ = e₁)) inferInstance,
        ite_eq_left_iff.2 fun h ↦ False.elim (h rfl)]
    have h1'c : (e₁' ∈ mgCutEdges G' S) ↔ (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) :=
      mgCutIndicator_isLink hlink₁
    have herase : (Finset.univ : Finset { x : E // P x }).erase e₁' =
        (Finset.univ : Finset { x : E // P x }).filter (fun x ↦ x.1 ≠ e₁) := by
      ext x; simp [Subtype.ext_iff, e₁']
    have hG' : mgCutSize G' S =
        (if e₁' ∈ mgCutEdges G' S then 1 else 0) +
          ∑ e ∈ (Finset.univ.erase e₁).erase e₂, if e ∈ mgCutEdges G S then 1 else 0 := by
      rw [mgCutSize, card_finset_eq_sum_boole, ← Finset.add_sum_erase _ _ (Finset.mem_univ e₁'),
        herase, ← hrest]
    change mgCutSize G' S = _
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
      simp only [h1c, h2c, h1'c, hu, hv, not_true_eq_false, not_false_eq_true,
        and_self, and_false, false_and, or_self, or_false, false_or, ↓reduceIte] at hsumG hG' ⊢ <;>
      omega

end MultigraphCuts

end Papers.arxiv_2508_18637
