module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasia Halfpap, "A note on the rainbow
   Turán number of brooms with length 2 handles", arXiv:2512.15978,
   https://arxiv.org/abs/2512.15978. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2512_15978.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Plantholt Necessity and Explicit $k$-Edge-Coloring of Good Subgraphs

This module proves the necessity direction of Plantholt's theorem for even $k$ (any properly
$k$-edge-colorable graph on $k + 1$ vertices has at most $k^2 / 2$ edges) and constructs an
explicit proper $k$-edge-coloring of the canonical good subgraph
$K_{k+1} \setminus (C_{k/2} \cup E_{k/2+1})$ for every even $k \ge 6$. The odd-$k/2$ case uses
an explicit $\mathbb{Z}_m$-algebraic coloring, and the even-$k/2$ case combines the canonical
near-$1$-factorization of $K_{2r+1}$ with the round-robin $1$-factorization of $K_{2r}$ from
`PaperLib.Combinatorics.EdgeColoring.Factorization`. All proofs use standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_15978.card_edgeFinset_le_sq_div_two_of_isKEdgeColorable`: necessity
  direction of Plantholt's theorem (`#G.edgeFinset ≤ k ^ 2 / 2` when `Even k`,
  `Fintype.card V = k + 1`, and `IsKEdgeColorable G k`).
- `Papers.arxiv_2512_15978.goodCycleSubgraph`: the explicit complement of
  $C_{k/2} \cup E_{k/2+1}$ on `Fin (k + 1)`, with `goodCycleSubgraph_adj_def`,
  `goodCycleSubgraph_adj`, and `goodCycleSubgraphComplIso`.
- `Papers.arxiv_2512_15978.isGoodSubgraph_goodCycleSubgraph`: `goodCycleSubgraph k` satisfies
  `IsGoodSubgraph k` for every even $k \ge 6$.
- `Papers.arxiv_2512_15978.isKEdgeColorable_of_compl_iso_cycle_sum_bot`: any graph whose
  complement is isomorphic to `cycleGraph (k / 2) ⊕g (⊥ : SimpleGraph (Fin (k / 2 + 1)))` is
  properly $k$-edge-colorable for every even $k \ge 6$.
- `Papers.arxiv_2512_15978.isKEdgeColorable_goodCycleSubgraph`: `goodCycleSubgraph k` is
  properly $k$-edge-colorable for every even $k \ge 6$.
- `Papers.arxiv_2512_15978.exists_isGoodSubgraph_and_isKEdgeColorable`: existence of a good
  properly $k$-edge-colorable subgraph of $K_{k+1}$ for every even $k \ge 6$.

## Source correspondence

- `main.tex`, lines 320–322 (Plantholt's theorem necessity),
  line 340, and lines 354–364 (good subgraph construction $\overline{H} = C_{k/2} \cup E_{k/2+1}$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_15978

open Finset SimpleGraph

/-! ### 1. Plantholt's theorem necessity direction -/

section PlantholtNecessity

private lemma card_filter_color_le_half {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {α : Type*} [DecidableEq α]
    {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c) (a : α) :
    2 * #(G.edgeFinset.filter fun e ↦ ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = a) ≤ Fintype.card V := by
  classical
  let S : Finset (Sym2 V) :=
    G.edgeFinset.filter fun e ↦ ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = a
  have hS_no_diag : ∀ e ∈ S, ¬ e.IsDiag := fun e he ↦
    G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.1 (Finset.mem_filter.1 he).1)
  have hS_card2 : ∀ e ∈ S, #e.toFinset = 2 := fun e he ↦
    Sym2.card_toFinset_of_not_isDiag e (hS_no_diag e he)
  have hS_disj : (S : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Sym2.mem_toFinset] at hv₁ hv₂
    obtain ⟨_, h₁_set, h₁_col⟩ := Finset.mem_filter.1 he₁
    obtain ⟨_, h₂_set, h₂_col⟩ := Finset.mem_filter.1 he₂
    have hne' : (⟨e₁, h₁_set⟩ : G.edgeSet) ≠ ⟨e₂, h₂_set⟩ :=
      fun h ↦ hne (congrArg Subtype.val h)
    have hadj : G.lineGraph.Adj ⟨e₁, h₁_set⟩ ⟨e₂, h₂_set⟩ :=
      lineGraph_adj_iff_exists.2 ⟨hne', v, hv₁, hv₂⟩
    exact hc hadj (h₁_col.trans h₂_col.symm)
  have hsum : ∑ e ∈ S, #e.toFinset = 2 * #S := by
    calc ∑ e ∈ S, #e.toFinset = ∑ _e ∈ S, 2 := Finset.sum_congr rfl hS_card2
      _ = #S * 2 := by simp
      _ = 2 * #S := Nat.mul_comm _ _
  rw [← hsum, ← Finset.card_biUnion hS_disj]
  exact Finset.card_le_univ _

/-- Necessity direction of Plantholt's theorem (`main.tex`, lines 320–322): if $k$ is even and
$G$ is a properly $k$-edge-colorable graph on $k + 1$ vertices, then $|E(G)| \le k^2 / 2$. -/
theorem card_edgeFinset_le_sq_div_two_of_isKEdgeColorable {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (heven : Even k)
    (hcard : Fintype.card V = k + 1) (hcol : IsKEdgeColorable G k) :
    #G.edgeFinset ≤ k ^ 2 / 2 := by
  classical
  obtain ⟨c, hc⟩ := isKEdgeColorable_iff.1 hcol
  obtain ⟨m, rfl⟩ := heven
  let colorClass : Fin (m + m) → Finset (Sym2 V) :=
    fun a ↦ G.edgeFinset.filter fun e ↦ ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = a
  have hcover : G.edgeFinset ⊆ Finset.univ.biUnion colorClass := by
    intro e he
    have hset : e ∈ G.edgeSet := G.mem_edgeFinset.1 he
    exact Finset.mem_biUnion.2 ⟨c ⟨e, hset⟩, Finset.mem_univ _,
      Finset.mem_filter.2 ⟨he, hset, rfl⟩⟩
  have hclass_le : ∀ a : Fin (m + m), #(colorClass a) ≤ m := by
    intro a
    have h2 : 2 * #(colorClass a) ≤ Fintype.card V := card_filter_color_le_half hc a
    rw [hcard] at h2
    omega
  have hle : #G.edgeFinset ≤ ∑ a : Fin (m + m), #(colorClass a) :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hsum_le : ∑ a : Fin (m + m), #(colorClass a) ≤ (m + m) * m := by
    calc ∑ a : Fin (m + m), #(colorClass a)
        ≤ ∑ _a : Fin (m + m), m := Finset.sum_le_sum fun a _ ↦ hclass_le a
      _ = (m + m) * m := by simp
  have hsq : (m + m) * m = (m + m) ^ 2 / 2 := by
    have : (m + m) ^ 2 = 2 * ((m + m) * m) := by ring
    omega
  exact hle.trans (hsum_le.trans hsq.le)

end PlantholtNecessity

/-! ### 2. Transport and modular arithmetic helpers -/

section Helpers

private lemma isKEdgeColorable_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} (e : G ≃g H) (hG : IsKEdgeColorable G k) : IsKEdgeColorable H k := by
  rw [isKEdgeColorable_iff] at hG ⊢
  obtain ⟨c, hc⟩ := hG
  exact ⟨c.pullback e.symm.toHom, hc.pullback_of_injective e.symm.toHom e.symm.injective⟩

private lemma isKEdgeColorable_of_proper_equiv {V κ : Type*} [Fintype κ] {G : SimpleGraph V}
    {k : ℕ} (hk : Fintype.card κ = k) (c : G.EdgeLabeling κ) (hc : G.IsProperEdgeColoring c) :
    IsKEdgeColorable G k := by
  rw [isKEdgeColorable_iff]
  let e : κ ≃ Fin k := Fintype.equivFinOfCardEq hk
  exact ⟨c.compRight e, hc.compRight_of_injective e.injective⟩

private def complIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [compl_adj, RelIso.coe_fn_toEquiv, ne_eq, e.injective.eq_iff, e.map_adj_iff]

private def complComplIso {V : Type*} (G : SimpleGraph V) : Gᶜᶜ ≃g G where
  toEquiv := Equiv.refl V
  map_rel_iff' := by
    intro u v
    simp [compl_compl]

private lemma zmod_two_mul_add_one_mul_two (r : ℕ) :
    (((r + 1 : ℕ) : ZMod (2 * r + 1)) * 2) = 1 := by
  have hcast : (((r + 1 : ℕ) : ZMod (2 * r + 1)) * 2) =
      (((2 * r + 1 + 1 : ℕ) : ZMod (2 * r + 1))) := by
    push_cast
    ring
  rw [hcast, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private lemma zmod_two_mul_add_one_two_mul (r : ℕ) :
    (2 : ZMod (2 * r + 1)) * ((r + 1 : ℕ) : ZMod (2 * r + 1)) = 1 :=
  (mul_comm (2 : ZMod (2 * r + 1)) _).trans (zmod_two_mul_add_one_mul_two r)

private lemma zmod_one_ne_zero_of_pos {r : ℕ} (hr : 1 ≤ r) :
    (1 : ZMod (2 * r + 1)) ≠ 0 := by
  have : Fact (1 < 2 * r + 1) := ⟨by omega⟩
  exact one_ne_zero

private lemma zmod_cancel_two_odd {r : ℕ} {a b : ZMod (2 * r + 1)}
    (h : (2 : ZMod (2 * r + 1)) * a = 2 * b) : a = b := by
  have hinv := zmod_two_mul_add_one_mul_two r
  calc a = 1 * a := (one_mul a).symm
    _ = (((r + 1 : ℕ) : ZMod (2 * r + 1)) * 2) * a := by rw [hinv]
    _ = ((r + 1 : ℕ) : ZMod (2 * r + 1)) * (2 * a) := by rw [mul_assoc]
    _ = ((r + 1 : ℕ) : ZMod (2 * r + 1)) * (2 * b) := by rw [h]
    _ = (((r + 1 : ℕ) : ZMod (2 * r + 1)) * 2) * b := by rw [← mul_assoc]
    _ = 1 * b := by rw [hinv]
    _ = b := one_mul b

private lemma zmod_cancel_r_add_one {r : ℕ} {a b : ZMod (2 * r + 1)}
    (h : ((r + 1 : ℕ) : ZMod (2 * r + 1)) * a = ((r + 1 : ℕ) : ZMod (2 * r + 1)) * b) :
    a = b := by
  have hinv := zmod_two_mul_add_one_two_mul r
  calc a = 1 * a := (one_mul a).symm
    _ = (2 * ((r + 1 : ℕ) : ZMod (2 * r + 1))) * a := by rw [hinv]
    _ = 2 * (((r + 1 : ℕ) : ZMod (2 * r + 1)) * a) := by rw [mul_assoc]
    _ = 2 * (((r + 1 : ℕ) : ZMod (2 * r + 1)) * b) := by rw [h]
    _ = (2 * ((r + 1 : ℕ) : ZMod (2 * r + 1))) * b := by rw [← mul_assoc]
    _ = 1 * b := by rw [hinv]
    _ = b := one_mul b

end Helpers

/-! ### 3. Odd $m = k / 2 = 2 r + 1$ ($r \ge 1$): algebraic $\mathbb{Z}_m$-coloring -/

section OddHalfCase

private abbrev OddVert (r : ℕ) := ZMod (2 * r + 1) ⊕ (ZMod (2 * r + 1) ⊕ Unit)
private abbrev OddCol (r : ℕ) := ZMod (2 * r + 1) × Fin 2

/-- The $m$-cycle on `ZMod (2 * r + 1)` with edges `x ~ x ± 1` (for `1 ≤ r`). -/
private def zmodCycle (r : ℕ) (hr : 1 ≤ r) : SimpleGraph (ZMod (2 * r + 1)) where
  Adj x y := y - x = 1 ∨ x - y = 1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by
    have hne := zmod_one_ne_zero_of_pos hr
    rcases h with h | h <;> rw [sub_self] at h <;> exact hne h.symm⟩

private lemma zmodCycle_adj_iff (r : ℕ) (hr : 1 ≤ r) (x y : ZMod (2 * r + 1)) :
    (zmodCycle r hr).Adj x y ↔ y - x = 1 ∨ x - y = 1 :=
  Iff.rfl

private def zmodCycleIsoCycleGraph (r : ℕ) (hr : 1 ≤ r) :
    zmodCycle r hr ≃g cycleGraph (2 * r + 1) where
  toEquiv := (ZMod.finEquiv (2 * r + 1)).symm.toEquiv
  map_rel_iff' := by
    intro x y
    let e := ZMod.finEquiv (2 * r + 1)
    have hsub : ∀ u v : Fin (2 * r + 1),
        (cycleGraph (2 * r + 1)).Adj u v ↔ u - v = 1 ∨ v - u = 1 := by
      intro u v
      cases r with
      | zero => omega
      | succ r' => exact cycleGraph_adj
    rw [hsub, zmodCycle_adj_iff]
    constructor
    · rintro (h | h)
      · exact Or.inr (by simpa [e] using congrArg e h)
      · exact Or.inl (by simpa [e] using congrArg e h)
    · rintro (h | h)
      · exact Or.inr (by simpa [e] using congrArg e.symm h)
      · exact Or.inl (by simpa [e] using congrArg e.symm h)

private def oddGoodGraph (r : ℕ) (hr : 1 ≤ r) : SimpleGraph (OddVert r) :=
  ((zmodCycle r hr).sum (⊥ : SimpleGraph (ZMod (2 * r + 1) ⊕ Unit)))ᶜ

private lemma oddGoodGraph_adj_inl_inl {r : ℕ} {hr : 1 ≤ r} {x y : ZMod (2 * r + 1)} :
    (oddGoodGraph r hr).Adj (.inl x) (.inl y) ↔ x ≠ y ∧ y - x ≠ 1 ∧ x - y ≠ 1 := by
  simp only [oddGoodGraph, compl_adj, sum_adj_inl, zmodCycle_adj_iff, ne_eq, Sum.inl.injEq]
  tauto

private lemma oddGoodGraph_adj_inr_inl_inr_inl {r : ℕ} {hr : 1 ≤ r}
    {y₁ y₂ : ZMod (2 * r + 1)} :
    (oddGoodGraph r hr).Adj (.inr (.inl y₁)) (.inr (.inl y₂)) ↔ y₁ ≠ y₂ := by
  simp [oddGoodGraph]

private def oddColorFun (r : ℕ) : OddVert r → OddVert r → OddCol r
  | .inl x, .inl y => (((r + 1 : ℕ) : ZMod (2 * r + 1)) * (x + y), 0)
  | .inr (.inl y₁), .inr (.inl y₂) => (((r + 1 : ℕ) : ZMod (2 * r + 1)) * (y₁ + y₂), 0)
  | .inl x, .inr (.inl y) =>
      if y = x + ((r + 1 : ℕ) : ZMod (2 * r + 1)) then (y, 0)
      else (2 * y - x - ((r + 1 : ℕ) : ZMod (2 * r + 1)), 1)
  | .inr (.inl y), .inl x =>
      if y = x + ((r + 1 : ℕ) : ZMod (2 * r + 1)) then (y, 0)
      else (2 * y - x - ((r + 1 : ℕ) : ZMod (2 * r + 1)), 1)
  | .inl x, .inr (.inr ()) => (x, 0)
  | .inr (.inr ()), .inl x => (x, 0)
  | .inr (.inl y), .inr (.inr ()) => (y, 1)
  | .inr (.inr ()), .inr (.inl y) => (y, 1)
  | .inr (.inr ()), .inr (.inr ()) => (0, 0)

private lemma oddColorFun_symm (r : ℕ) (u v : OddVert r) :
    oddColorFun r v u = oddColorFun r u v := by
  rcases u with x | y | ⟨⟩ <;> rcases v with x' | y' | ⟨⟩ <;>
    simp [oddColorFun, add_comm]

private def oddColoring (r : ℕ) (hr : 1 ≤ r) :
    (oddGoodGraph r hr).EdgeLabeling (OddCol r) :=
  EdgeLabeling.mk (fun u v _ ↦ oddColorFun r u v) (fun u v _ ↦ oddColorFun_symm r u v)

private lemma oddColoring_isProper (r : ℕ) (hr : 1 ≤ r) :
    (oddGoodGraph r hr).IsProperEdgeColoring (oddColoring r hr) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  have hcol' : oddColorFun r v w₁ = oddColorFun r v w₂ := by
    simpa [oddColoring, ← EdgeLabeling.get_eq, EdgeLabeling.get_mk] using hcol
  have h2r1 := zmod_two_mul_add_one_two_mul r
  have h1ne0 := zmod_one_ne_zero_of_pos hr
  rcases v with x | y | ⟨⟩
  · rcases w₁ with x₁ | y₁ | ⟨⟩ <;> rcases w₂ with x₂ | y₂ | ⟨⟩ <;>
      simp only [oddColorFun] at hcol'
    · exact congrArg Sum.inl (add_left_cancel (zmod_cancel_r_add_one (Prod.mk.inj hcol').1))
    · split_ifs at hcol' with hy₂
      · exfalso
        have h2eq := congrArg (fun z ↦ (2 : ZMod (2 * r + 1)) * z) (Prod.mk.inj hcol').1
        rw [← mul_assoc, h2r1, one_mul, hy₂, mul_add, h2r1] at h2eq
        have hsub : x₁ - x = 1 := by
          calc x₁ - x = (x + x₁) - 2 * x := by ring
            _ = (2 * x + 1) - 2 * x := by rw [h2eq]
            _ = 1 := by ring
        exact (oddGoodGraph_adj_inl_inl.1 h₁).2.1 hsub
      · simp at hcol'
    · exfalso
      have h2eq := congrArg (fun z ↦ (2 : ZMod (2 * r + 1)) * z) (Prod.mk.inj hcol').1
      rw [← mul_assoc, h2r1, one_mul] at h2eq
      exact (oddGoodGraph_adj_inl_inl.1 h₁).1
        (add_left_cancel (show x + x₁ = x + x by rw [h2eq]; ring)).symm
    · split_ifs at hcol' with hy₁
      · exfalso
        have h2eq := congrArg (fun z ↦ (2 : ZMod (2 * r + 1)) * z) (Prod.mk.inj hcol').1.symm
        rw [← mul_assoc, h2r1, one_mul, hy₁, mul_add, h2r1] at h2eq
        have hsub : x₂ - x = 1 := by
          calc x₂ - x = (x + x₂) - 2 * x := by ring
            _ = (2 * x + 1) - 2 * x := by rw [h2eq]
            _ = 1 := by ring
        exact (oddGoodGraph_adj_inl_inl.1 h₂).2.1 hsub
      · simp at hcol'
    · split_ifs at hcol' with hy₁ hy₂
      · exact congrArg (fun t ↦ Sum.inr (Sum.inl t)) (hy₁.trans hy₂.symm)
      · simp at hcol'
      · simp at hcol'
      · have hfst := (Prod.mk.inj hcol').1
        have h2y : (2 : ZMod (2 * r + 1)) * y₁ = 2 * y₂ := by
          calc 2 * y₁ = (2 * y₁ - x - ((r + 1 : ℕ) : ZMod (2 * r + 1))) +
                x + ((r + 1 : ℕ) : ZMod (2 * r + 1)) := by ring
            _ = (2 * y₂ - x - ((r + 1 : ℕ) : ZMod (2 * r + 1))) +
                x + ((r + 1 : ℕ) : ZMod (2 * r + 1)) := by rw [hfst]
            _ = 2 * y₂ := by ring
        exact congrArg (fun t ↦ Sum.inr (Sum.inl t)) (zmod_cancel_two_odd h2y)
    · split_ifs at hcol' with hy₁
      · exfalso
        have hfst := (Prod.mk.inj hcol').1
        have hr0 : ((r + 1 : ℕ) : ZMod (2 * r + 1)) = 0 :=
          add_left_cancel (show x + ((r + 1 : ℕ) : ZMod (2 * r + 1)) = x + 0 by
            rw [← hy₁, hfst, add_zero])
        exact h1ne0 (by rw [← h2r1, hr0, mul_zero])
      · simp at hcol'
    · exfalso
      have h2eq := congrArg (fun z ↦ (2 : ZMod (2 * r + 1)) * z) (Prod.mk.inj hcol').1.symm
      rw [← mul_assoc, h2r1, one_mul] at h2eq
      exact (oddGoodGraph_adj_inl_inl.1 h₂).1
        (add_left_cancel (show x + x₂ = x + x by rw [h2eq]; ring)).symm
    · split_ifs at hcol' with hy₂
      · exfalso
        have hfst := (Prod.mk.inj hcol').1.symm
        have hr0 : ((r + 1 : ℕ) : ZMod (2 * r + 1)) = 0 :=
          add_left_cancel (show x + ((r + 1 : ℕ) : ZMod (2 * r + 1)) = x + 0 by
            rw [← hy₂, hfst, add_zero])
        exact h1ne0 (by rw [← h2r1, hr0, mul_zero])
      · simp at hcol'
    · rfl
  · rcases w₁ with x₁ | y₁ | ⟨⟩ <;> rcases w₂ with x₂ | y₂ | ⟨⟩ <;>
      simp only [oddColorFun] at hcol'
    · split_ifs at hcol' with hx₁ hx₂
      · exact congrArg Sum.inl (add_right_cancel (hx₁.symm.trans hx₂))
      · simp at hcol'
      · simp at hcol'
      · have hfst := (Prod.mk.inj hcol').1
        have hx : x₁ = x₂ := by
          calc x₁ = 2 * y - ((r + 1 : ℕ) : ZMod (2 * r + 1)) -
                (2 * y - x₁ - ((r + 1 : ℕ) : ZMod (2 * r + 1))) := by ring
            _ = 2 * y - ((r + 1 : ℕ) : ZMod (2 * r + 1)) -
                (2 * y - x₂ - ((r + 1 : ℕ) : ZMod (2 * r + 1))) := by rw [hfst]
            _ = x₂ := by ring
        exact congrArg Sum.inl hx
    · split_ifs at hcol' with hx₁
      · exfalso
        have h2eq := congrArg (fun z ↦ (2 : ZMod (2 * r + 1)) * z) (Prod.mk.inj hcol').1.symm
        rw [← mul_assoc, h2r1, one_mul] at h2eq
        exact (oddGoodGraph_adj_inr_inl_inr_inl.1 h₂)
          (add_left_cancel (show y + y₂ = y + y by rw [h2eq]; ring)).symm
      · simp at hcol'
    · split_ifs at hcol' with hx₁
      · simp at hcol'
      · exfalso
        have hfst := (Prod.mk.inj hcol').1
        apply hx₁
        calc y = (2 * y - x₁ - ((r + 1 : ℕ) : ZMod (2 * r + 1))) +
              x₁ + ((r + 1 : ℕ) : ZMod (2 * r + 1)) - y := by ring
          _ = y + x₁ + ((r + 1 : ℕ) : ZMod (2 * r + 1)) - y := by rw [hfst]
          _ = x₁ + ((r + 1 : ℕ) : ZMod (2 * r + 1)) := by ring
    · split_ifs at hcol' with hx₂
      · exfalso
        have h2eq := congrArg (fun z ↦ (2 : ZMod (2 * r + 1)) * z) (Prod.mk.inj hcol').1
        rw [← mul_assoc, h2r1, one_mul] at h2eq
        exact (oddGoodGraph_adj_inr_inl_inr_inl.1 h₁)
          (add_left_cancel (show y + y₁ = y + y by rw [h2eq]; ring)).symm
      · simp at hcol'
    · exact congrArg (fun t ↦ Sum.inr (Sum.inl t))
        (add_left_cancel (zmod_cancel_r_add_one (Prod.mk.inj hcol').1))
    · simp at hcol'
    · split_ifs at hcol' with hx₂
      · simp at hcol'
      · exfalso
        have hfst := (Prod.mk.inj hcol').1.symm
        apply hx₂
        calc y = (2 * y - x₂ - ((r + 1 : ℕ) : ZMod (2 * r + 1))) +
              x₂ + ((r + 1 : ℕ) : ZMod (2 * r + 1)) - y := by ring
          _ = y + x₂ + ((r + 1 : ℕ) : ZMod (2 * r + 1)) - y := by rw [hfst]
          _ = x₂ + ((r + 1 : ℕ) : ZMod (2 * r + 1)) := by ring
    · simp at hcol'
    · rfl
  · rcases w₁ with x₁ | y₁ | ⟨⟩ <;> rcases w₂ with x₂ | y₂ | ⟨⟩ <;>
      simp only [oddColorFun] at hcol'
    · exact congrArg Sum.inl (Prod.mk.inj hcol').1
    · simp at hcol'
    · exact False.elim (h₂.ne rfl)
    · simp at hcol'
    · exact congrArg (fun t ↦ Sum.inr (Sum.inl t)) (Prod.mk.inj hcol').1
    · exact False.elim (h₂.ne rfl)
    · exact False.elim (h₁.ne rfl)
    · exact False.elim (h₁.ne rfl)
    · rfl

private lemma isKEdgeColorable_odd_cycle_compl (r : ℕ) (hr : 1 ≤ r) :
    IsKEdgeColorable
      ((cycleGraph (2 * r + 1)).sum (⊥ : SimpleGraph (Fin (2 * r + 2))))ᶜ (4 * r + 2) := by
  have hcol : IsKEdgeColorable (oddGoodGraph r hr) (4 * r + 2) := by
    have hcard : Fintype.card (OddCol r) = 4 * r + 2 := by
      simp [OddCol]
      omega
    exact isKEdgeColorable_of_proper_equiv hcard (oddColoring r hr) (oddColoring_isProper r hr)
  have hcardB : Fintype.card (ZMod (2 * r + 1) ⊕ Unit) = 2 * r + 2 := by simp
  let eB : (⊥ : SimpleGraph (ZMod (2 * r + 1) ⊕ Unit)) ≃g
      (⊥ : SimpleGraph (Fin (2 * r + 2))) :=
    { toEquiv := Fintype.equivFinOfCardEq hcardB
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  exact isKEdgeColorable_of_iso (complIso (Iso.sumCongr (zmodCycleIsoCycleGraph r hr) eB)) hcol

end OddHalfCase

/-! ### 4. Even $m = k / 2 = 2 s + 2$ ($s \ge 1$): explicit round-robin coloring -/

section EvenHalfCase

private abbrev EvenX (s : ℕ) := ZMod (2 * s + 3)
private abbrev EvenY (s : ℕ) := Option (ZMod (2 * s + 1))
private abbrev EvenVert (s : ℕ) := EvenX s ⊕ EvenY s
private abbrev EvenCol (s : ℕ) := {p : EvenX s × Fin 2 // p.1 ≠ 0}

private lemma zmod_s2_val {s : ℕ} (hs : 1 ≤ s) :
    (((s + 2 : ℕ) : EvenX s)).val = s + 2 :=
  ZMod.val_natCast_of_lt (by omega)

private lemma zmod_s3_val {s : ℕ} (hs : 1 ≤ s) :
    (((s + 3 : ℕ) : EvenX s)).val = s + 3 :=
  ZMod.val_natCast_of_lt (by omega)

private lemma zmod_one_val_even {s : ℕ} :
    ((1 : EvenX s)).val = 1 := by
  have : Fact (1 < 2 * s + 3) := ⟨by omega⟩
  exact ZMod.val_one (2 * s + 3)

private lemma zmod_s2_ne_zero {s : ℕ} (hs : 1 ≤ s) :
    (((s + 2 : ℕ) : EvenX s)) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [zmod_s2_val hs, ZMod.val_zero] at hv
  omega

private lemma zmod_s3_ne_zero {s : ℕ} (hs : 1 ≤ s) :
    (((s + 3 : ℕ) : EvenX s)) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [zmod_s3_val hs, ZMod.val_zero] at hv
  omega

private lemma zmod_s3_ne_one {s : ℕ} (hs : 1 ≤ s) :
    (((s + 3 : ℕ) : EvenX s)) ≠ 1 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [zmod_s3_val hs, zmod_one_val_even] at hv
  omega

private lemma zmod_one_ne_zero_even (s : ℕ) :
    (1 : EvenX s) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [zmod_one_val_even, ZMod.val_zero] at hv
  omega

private lemma zmod_two_mul_s2 (s : ℕ) :
    (2 : EvenX s) * ((s + 2 : ℕ) : EvenX s) = 1 := by
  simpa [show 2 * (s + 1) + 1 = 2 * s + 3 by omega, show s + 1 + 1 = s + 2 by omega] using
    zmod_two_mul_add_one_two_mul (s + 1)

/-- The $(2s + 2)$-cycle on `ZMod (2 * s + 3) \ {0}` formed from the near-$1$-factors `N_0` and
`N_1` minus `{0, 1}` together with the closing edge `{1, s + 2}`. Vertex `0` is isolated. -/
private def evenCycle (s : ℕ) : SimpleGraph (EvenX s) where
  Adj x y :=
    x ≠ y ∧ x ≠ 0 ∧ y ≠ 0 ∧
      (x + y = 0 ∨ x + y = 1 ∨
        (x = 1 ∧ y = ((s + 2 : ℕ) : EvenX s)) ∨
        (x = ((s + 2 : ℕ) : EvenX s) ∧ y = 1))
  symm := ⟨fun _ _ ⟨hne, hx0, hy0, h⟩ ↦ ⟨hne.symm, hy0, hx0, by
    rcases h with h | h | h | h
    · exact Or.inl (by rw [add_comm]; exact h)
    · exact Or.inr (Or.inl (by rw [add_comm]; exact h))
    · exact Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma evenCycle_adj_iff (s : ℕ) (x y : EvenX s) :
    (evenCycle s).Adj x y ↔
      x ≠ y ∧ x ≠ 0 ∧ y ≠ 0 ∧
        (x + y = 0 ∨ x + y = 1 ∨
          (x = 1 ∧ y = ((s + 2 : ℕ) : EvenX s)) ∨
          (x = ((s + 2 : ℕ) : EvenX s) ∧ y = 1)) :=
  Iff.rfl

/-- Explicit ordering of the $(2s + 2)$ cycle vertices `ZMod (2 * s + 3) \ {0}`. -/
private def evenCycleVert (s : ℕ) (j : Fin (2 * s + 2)) : EvenX s :=
  if j.val % 2 = 0 then ((j.val / 2 + 1 : ℕ) : EvenX s)
  else -(((j.val / 2 + 1 : ℕ) : EvenX s))

private lemma evenCycleVert_val (s : ℕ) (j : Fin (2 * s + 2)) :
    (evenCycleVert s j).val =
      if j.val % 2 = 0 then j.val / 2 + 1 else 2 * s + 3 - (j.val / 2 + 1) := by
  dsimp [evenCycleVert]
  split_ifs with h
  · exact ZMod.val_natCast_of_lt (by omega)
  · have hlt : j.val / 2 + 1 < 2 * s + 3 := by omega
    have hpos : 0 < j.val / 2 + 1 := by omega
    have hneg : -(((j.val / 2 + 1 : ℕ) : EvenX s)) =
        (((2 * s + 3 - (j.val / 2 + 1) : ℕ) : EvenX s)) := by
      have hadd : (((j.val / 2 + 1 : ℕ) : EvenX s)) +
          (((2 * s + 3 - (j.val / 2 + 1) : ℕ) : EvenX s)) = 0 := by
        rw [← Nat.cast_add, show j.val / 2 + 1 + (2 * s + 3 - (j.val / 2 + 1)) =
          2 * s + 3 by omega, ZMod.natCast_self]
      exact (eq_neg_of_add_eq_zero_right hadd).symm
    rw [hneg]
    exact ZMod.val_natCast_of_lt (by omega)

private lemma evenCycleVert_ne_zero (s : ℕ) (j : Fin (2 * s + 2)) :
    evenCycleVert s j ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [evenCycleVert_val, ZMod.val_zero] at hv
  split_ifs at hv
  omega

private lemma evenCycleVert_injective (s : ℕ) : Function.Injective (evenCycleVert s) := by
  intro j₁ j₂ h
  have hv := congrArg ZMod.val h
  rw [evenCycleVert_val, evenCycleVert_val] at hv
  split_ifs at hv with h₁ h₂ <;> exact Fin.ext (by omega)

private def evenCycleSumMap (s : ℕ) : Fin (2 * s + 2) ⊕ Unit → EvenX s
  | .inl j => evenCycleVert s j
  | .inr () => 0

private lemma evenCycleSumMap_bijective (s : ℕ) : Function.Bijective (evenCycleSumMap s) := by
  have hcard : Fintype.card (Fin (2 * s + 2) ⊕ Unit) = Fintype.card (EvenX s) := by
    simp [EvenX]
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, hcard⟩
  rintro (j₁ | ⟨⟩) (j₂ | ⟨⟩) h
  · exact congrArg Sum.inl (evenCycleVert_injective s h)
  · exact False.elim (evenCycleVert_ne_zero s j₁ h)
  · exact False.elim (evenCycleVert_ne_zero s j₂ h.symm)
  · rfl

private lemma evenCycleVert_adj_succ (s : ℕ) (hs : 1 ≤ s) (j : Fin (2 * s + 2)) :
    (evenCycle s).Adj (evenCycleVert s j) (evenCycleVert s (j + 1)) := by
  have hjne : j ≠ j + 1 := by
    intro h
    have h01 : (0 : Fin (2 * s + 2)) = 1 :=
      add_left_cancel (a := j) (by rw [add_zero]; exact h)
    have hv := congrArg Fin.val h01
    simp at hv
  refine ⟨fun h ↦ hjne (evenCycleVert_injective s h),
    evenCycleVert_ne_zero s j, evenCycleVert_ne_zero s (j + 1), ?_⟩
  by_cases hlast : j.val = 2 * s + 1
  · have hsucc : j + 1 = ⟨0, by omega⟩ := by
      apply Fin.ext
      simp [Fin.val_add, hlast]
    rw [hsucc]
    have hj_val : evenCycleVert s j = ((s + 2 : ℕ) : EvenX s) := by
      apply ZMod.val_injective
      rw [evenCycleVert_val, zmod_s2_val hs]
      simp [hlast]
      omega
    have h0_val : evenCycleVert s ⟨0, by omega⟩ = 1 := by
      simp [evenCycleVert]
    rw [hj_val, h0_val]
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · have hval_succ : (j + 1).val = j.val + 1 := by
      simp only [Fin.val_add, Fin.val_one]
      rw [Nat.mod_eq_of_lt (by omega)]
    by_cases hev : j.val % 2 = 0
    · left
      have hodd : ¬ (j + 1).val % 2 = 0 := by omega
      have hdiv : (j + 1).val / 2 = j.val / 2 := by omega
      simp [evenCycleVert, hev, hodd, hdiv]
    · right; left
      have hev' : (j + 1).val % 2 = 0 := by omega
      have hdiv : (j + 1).val / 2 = j.val / 2 + 1 := by omega
      simp only [evenCycleVert, hev, hev', ↓reduceIte, hdiv]
      push_cast
      ring

private lemma evenCycle_adj_cases {s : ℕ} (hs : 1 ≤ s) {x y : EvenX s}
    (hy : (evenCycle s).Adj x y) :
    y = -x ∨ y = (if x = 1 then ((s + 2 : ℕ) : EvenX s)
      else if x = ((s + 2 : ℕ) : EvenX s) then 1 else 1 - x) := by
  rcases hy.2.2.2 with h0 | h1 | ⟨hx1, hys⟩ | ⟨hxs, hy1⟩
  · exact Or.inl (eq_neg_of_add_eq_zero_right h0)
  · right
    split_ifs with hx1 hxs
    · exfalso
      have hy0 : y = 0 := by
        rw [hx1] at h1
        exact add_left_cancel (a := (1 : EvenX s)) (by rw [add_zero]; exact h1)
      exact hy.2.2.1 hy0
    · exfalso
      have hxy : y = x := by
        have h2 := zmod_two_mul_s2 s
        rw [hxs] at h1 ⊢
        apply add_left_cancel (a := ((s + 2 : ℕ) : EvenX s))
        rw [h1]
        calc (1 : EvenX s) = 2 * ((s + 2 : ℕ) : EvenX s) := h2.symm
          _ = ((s + 2 : ℕ) : EvenX s) + ((s + 2 : ℕ) : EvenX s) := by ring
      exact hy.1 hxy.symm
    · exact eq_sub_of_add_eq' h1
  · right
    simp only [hx1, hys, ↓reduceIte]
  · right
    have hne1 : ((s + 2 : ℕ) : EvenX s) ≠ 1 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [zmod_s2_val hs, zmod_one_val_even] at hv
      omega
    rw [hxs, hy1]
    simp only [hne1, ↓reduceIte]

private lemma evenCycle_adj_le_two {s : ℕ} (hs : 1 ≤ s) {x y₁ y₂ y₃ : EvenX s}
    (h₁ : (evenCycle s).Adj x y₁) (h₂ : (evenCycle s).Adj x y₂)
    (h₃ : (evenCycle s).Adj x y₃) :
    y₁ = y₂ ∨ y₁ = y₃ ∨ y₂ = y₃ := by
  have c₁ := evenCycle_adj_cases hs h₁
  have c₂ := evenCycle_adj_cases hs h₂
  have c₃ := evenCycle_adj_cases hs h₃
  rcases c₁ with h1 | h1 <;> rcases c₂ with h2 | h2 <;> rcases c₃ with h3 | h3
  · exact Or.inl (h1.trans h2.symm)
  · exact Or.inl (h1.trans h2.symm)
  · exact Or.inr (Or.inl (h1.trans h3.symm))
  · exact Or.inr (Or.inr (h2.trans h3.symm))
  · exact Or.inr (Or.inr (h2.trans h3.symm))
  · exact Or.inr (Or.inl (h1.trans h3.symm))
  · exact Or.inl (h1.trans h2.symm)
  · exact Or.inl (h1.trans h2.symm)

private noncomputable def evenCycleIsoCycleSumBot (s : ℕ) (hs : 1 ≤ s) :
    (cycleGraph (2 * s + 2)).sum (⊥ : SimpleGraph Unit) ≃g evenCycle s where
  toEquiv := Equiv.ofBijective (evenCycleSumMap s) (evenCycleSumMap_bijective s)
  map_rel_iff' := by
    intro a b
    rcases a with i | ⟨⟩ <;> rcases b with j | ⟨⟩
    · simp only [Equiv.ofBijective_apply, evenCycleSumMap, sum_adj_inl]
      constructor
      · intro hadj
        have hsucc := evenCycleVert_adj_succ s hs i
        have hpred := (evenCycleVert_adj_succ s hs (i - 1)).symm
        rw [sub_add_cancel] at hpred
        have hne_sp : evenCycleVert s (i + 1) ≠ evenCycleVert s (i - 1) := by
          intro h
          have heq := evenCycleVert_injective s h
          have h2 : (1 : Fin (2 * s + 2)) + 1 = 0 := by
            have h' := congrArg (· + 1) heq
            rw [add_assoc, sub_add_cancel] at h'
            exact add_left_cancel (show i + (1 + 1) = i + 0 by simpa using h')
          have hv := congrArg Fin.val h2
          simp only [Fin.val_add, Fin.val_one, Fin.val_zero] at hv
          rw [Nat.mod_eq_of_lt (by omega)] at hv
          omega
        rcases evenCycle_adj_le_two hs hadj hsucc hpred with h1 | h2 | h3
        · have hj : j = i + 1 := evenCycleVert_injective s h1
          rw [hj]
          exact (cycleGraph_adj (n := 2 * s)).2 (Or.inr (add_sub_cancel_left i 1))
        · have hj : j = i - 1 := evenCycleVert_injective s h2
          rw [hj]
          exact (cycleGraph_adj (n := 2 * s)).2 (Or.inl (sub_sub_cancel i 1))
        · exact False.elim (hne_sp h3)
      · intro hadj
        have hstep : i - j = 1 ∨ j - i = 1 :=
          (cycleGraph_adj (n := 2 * s) (u := i) (v := j)).1 hadj
        rcases hstep with h | h
        · have hi : i = j + 1 := (sub_eq_iff_eq_add.1 h).trans (add_comm 1 j)
          rw [hi]
          exact (evenCycleVert_adj_succ s hs j).symm
        · have hj : j = i + 1 := (sub_eq_iff_eq_add.1 h).trans (add_comm 1 i)
          rw [hj]
          exact evenCycleVert_adj_succ s hs i
    · simp [evenCycleSumMap, evenCycle_adj_iff]
    · simp [evenCycleSumMap, evenCycle_adj_iff]
    · simp [evenCycleSumMap]

/-- The good graph on `EvenVert s = ZMod (2 * s + 3) ⊕ Option (ZMod (2 * s + 1))`. -/
private def evenGoodGraph (s : ℕ) : SimpleGraph (EvenVert s) :=
  ((evenCycle s).sum (⊥ : SimpleGraph (EvenY s)))ᶜ

/-- Explicit round-robin edge color on `Option (ZMod (2 * s + 1))`. -/
private def rrColor (s : ℕ) : EvenY s → EvenY s → ZMod (2 * s + 1)
  | none, none => 0
  | none, some y => y
  | some x, none => x
  | some x, some y => ((s + 1 : ℕ) : ZMod (2 * s + 1)) * (x + y)

private lemma rrColor_symm (s : ℕ) (u v : EvenY s) : rrColor s v u = rrColor s u v := by
  rcases u with _ | x <;> rcases v with _ | y <;> simp [rrColor, add_comm]

private lemma rrColor_eq_iff_roundRobinPartner {s : ℕ} {u v : EvenY s} (huv : u ≠ v)
    (t : ZMod (2 * s + 1)) :
    rrColor s u v = t ↔ roundRobinPartner s t u = v := by
  rcases u with _ | x <;> rcases v with _ | y
  · exact False.elim (huv rfl)
  · simp [rrColor, eq_comm]
  · rw [roundRobinPartner_def]
    dsimp [rrColor]
    constructor
    · rintro rfl; simp
    · intro h
      split_ifs at h with hxt
      exact hxt
  · have hxy : x ≠ y := fun h ↦ huv (congrArg some h)
    have h2s1 := zmod_two_mul_add_one_two_mul s
    constructor
    · intro ht
      have h2t : (2 : ZMod (2 * s + 1)) * t = x + y := by
        rw [← ht]; dsimp [rrColor]; rw [← mul_assoc, h2s1, one_mul]
      have hxt : x ≠ t := fun h ↦ hxy (add_left_cancel (show x + x = x + y by
        calc x + x = 2 * x := by ring
          _ = 2 * t := by rw [h]
          _ = x + y := h2t))
      rw [roundRobinPartner_some_of_ne s hxt, Option.some.injEq]
      calc 2 * t - x = (x + y) - x := by rw [h2t]
        _ = y := by ring
    · intro hp
      by_cases hxt : x = t
      · rw [hxt, roundRobinPartner_some_self] at hp; cases hp
      · rw [roundRobinPartner_some_of_ne s hxt, Option.some.injEq] at hp
        dsimp [rrColor]
        have hsum : x + y = 2 * t := by rw [← hp]; ring
        rw [hsum, ← mul_assoc, zmod_two_mul_add_one_mul_two s, one_mul]

private lemma rrColor_inj_right {s : ℕ} {u v₁ v₂ : EvenY s} (h₁ : u ≠ v₁) (h₂ : u ≠ v₂)
    (heq : rrColor s u v₁ = rrColor s u v₂) : v₁ = v₂ := by
  have hp₁ := (rrColor_eq_iff_roundRobinPartner h₁ (rrColor s u v₁)).1 rfl
  have hp₂ := (rrColor_eq_iff_roundRobinPartner h₂ (rrColor s u v₁)).1 heq.symm
  exact hp₁.symm.trans hp₂

/-- Injection `ψ : Option (ZMod (2 * s + 1)) → ZMod (2 * s + 3)` avoiding `0`, sending
`none ↦ 1` and `some 0 ↦ s + 2`. -/
private def evenPsi (s : ℕ) : EvenY s → EvenX s
  | none => 1
  | some z =>
      if z.val = 0 then ((s + 2 : ℕ) : EvenX s)
      else if z.val < s + 1 then ((z.val + 1 : ℕ) : EvenX s)
      else ((z.val + 2 : ℕ) : EvenX s)

private lemma evenPsi_val {s : ℕ} (hs : 1 ≤ s) (y : EvenY s) :
    (evenPsi s y).val =
      match y with
      | none => 1
      | some z =>
          if z.val = 0 then s + 2
          else if z.val < s + 1 then z.val + 1
          else z.val + 2 := by
  rcases y with _ | z
  · exact zmod_one_val_even
  · have hzlt : z.val < 2 * s + 1 := ZMod.val_lt z
    dsimp [evenPsi]
    split_ifs <;> exact ZMod.val_natCast_of_lt (by omega)

private lemma evenPsi_ne_zero {s : ℕ} (hs : 1 ≤ s) (y : EvenY s) : evenPsi s y ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [evenPsi_val hs, ZMod.val_zero] at hv
  rcases y with _ | z
  · dsimp at hv; omega
  · dsimp at hv; split_ifs at hv

private lemma evenPsi_injective {s : ℕ} (hs : 1 ≤ s) : Function.Injective (evenPsi s) := by
  intro y₁ y₂ h
  have hv := congrArg ZMod.val h
  rw [evenPsi_val hs, evenPsi_val hs] at hv
  rcases y₁ with _ | z₁ <;> rcases y₂ with _ | z₂
  · rfl
  · dsimp at hv; split_ifs at hv <;> omega
  · dsimp at hv; split_ifs at hv <;> omega
  · dsimp at hv
    have hz : z₁.val = z₂.val := by split_ifs at hv <;> omega
    exact congrArg some (ZMod.val_injective _ hz)

/-- Injection `σ : ZMod (2 * s + 1) → ZMod (2 * s + 3)` avoiding `0` and `1`, sending
`0 ↦ s + 3`. -/
private def evenSigma (s : ℕ) (z : ZMod (2 * s + 1)) : EvenX s :=
  if z.val = 0 then ((s + 3 : ℕ) : EvenX s)
  else if z.val ≤ s + 1 then ((z.val + 1 : ℕ) : EvenX s)
  else ((z.val + 2 : ℕ) : EvenX s)

private lemma evenSigma_val {s : ℕ} (hs : 1 ≤ s) (z : ZMod (2 * s + 1)) :
    (evenSigma s z).val =
      if z.val = 0 then s + 3
      else if z.val ≤ s + 1 then z.val + 1
      else z.val + 2 := by
  have hzlt : z.val < 2 * s + 1 := ZMod.val_lt z
  dsimp [evenSigma]
  split_ifs <;> exact ZMod.val_natCast_of_lt (by omega)

private lemma evenSigma_ne_zero {s : ℕ} (hs : 1 ≤ s) (z : ZMod (2 * s + 1)) :
    evenSigma s z ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [evenSigma_val hs, ZMod.val_zero] at hv
  split_ifs at hv

private lemma evenSigma_ne_one {s : ℕ} (hs : 1 ≤ s) (z : ZMod (2 * s + 1)) :
    evenSigma s z ≠ 1 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [evenSigma_val hs, zmod_one_val_even] at hv
  split_ifs at hv <;> omega

private lemma evenSigma_injective {s : ℕ} (hs : 1 ≤ s) : Function.Injective (evenSigma s) := by
  intro z₁ z₂ h
  have hv := congrArg ZMod.val h
  rw [evenSigma_val hs, evenSigma_val hs] at hv
  have hzv : z₁.val = z₂.val := by split_ifs at hv <;> omega
  exact ZMod.val_injective _ hzv

private lemma evenSigma_zero {s : ℕ} :
    evenSigma s 0 = ((s + 3 : ℕ) : EvenX s) := by
  simp [evenSigma]

/-- Explicit symmetric edge-coloring function for `evenGoodGraph s` into
`ZMod (2 * s + 3) × Fin 2` (whose first coordinate is nonzero on every edge of
`evenGoodGraph s`). -/
private def evenColorRaw (s : ℕ) : EvenVert s → EvenVert s → EvenX s × Fin 2
  | .inl x₁, .inl x₂ => (x₁ + x₂, 0)
  | .inr y₁, .inr y₂ =>
      if (y₁ = none ∧ y₂ = some 0) ∨ (y₁ = some 0 ∧ y₂ = none) then (1, 0)
      else (evenSigma s (rrColor s y₁ y₂), 0)
  | .inl x, .inr y =>
      if x = evenPsi s y then
        if y = none ∨ y = some 0 then (((s + 3 : ℕ) : EvenX s), 0) else (1, 0)
      else (x - evenPsi s y, 1)
  | .inr y, .inl x =>
      if x = evenPsi s y then
        if y = none ∨ y = some 0 then (((s + 3 : ℕ) : EvenX s), 0) else (1, 0)
      else (x - evenPsi s y, 1)

private lemma evenColorRaw_symm (s : ℕ) (u v : EvenVert s) :
    evenColorRaw s v u = evenColorRaw s u v := by
  rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
  · simp [evenColorRaw, add_comm]
  · rfl
  · rfl
  · dsimp [evenColorRaw]
    have hcond : ((y₂ = none ∧ y₁ = some 0) ∨ (y₂ = some 0 ∧ y₁ = none)) ↔
        ((y₁ = none ∧ y₂ = some 0) ∨ (y₁ = some 0 ∧ y₂ = none)) := by tauto
    rw [if_congr hcond rfl rfl, rrColor_symm]

private lemma evenColorRaw_fst_ne_zero {s : ℕ} (hs : 1 ≤ s) {u v : EvenVert s}
    (hadj : (evenGoodGraph s).Adj u v) : (evenColorRaw s u v).1 ≠ 0 := by
  rcases u with x₁ | y₁ <;> rcases v with x₂ | y₂
  · dsimp [evenColorRaw]
    intro h0
    simp only [evenGoodGraph, compl_adj, sum_adj_inl, evenCycle_adj_iff, ne_eq,
      Sum.inl.injEq] at hadj
    have hne : x₁ ≠ x₂ := hadj.1
    by_cases hx₁ : x₁ = 0
    · subst hx₁; rw [zero_add] at h0; exact hne h0.symm
    · have hx₂ : x₂ ≠ 0 := fun h ↦ by subst h; rw [add_zero] at h0; exact hx₁ h0
      exact hadj.2 ⟨hne, hx₁, hx₂, Or.inl h0⟩
  · dsimp [evenColorRaw]
    split_ifs with h1 h2
    · exact zmod_s3_ne_zero hs
    · exact zmod_one_ne_zero_even s
    · exact sub_ne_zero.2 h1
  · dsimp [evenColorRaw]
    split_ifs with h1 h2
    · exact zmod_s3_ne_zero hs
    · exact zmod_one_ne_zero_even s
    · exact sub_ne_zero.2 h1
  · dsimp [evenColorRaw]
    split_ifs
    · exact zmod_one_ne_zero_even s
    · exact evenSigma_ne_zero hs _

private def evenColoring (s : ℕ) (hs : 1 ≤ s) :
    (evenGoodGraph s).EdgeLabeling (EvenCol s) :=
  EdgeLabeling.mk
    (fun u v h ↦ ⟨evenColorRaw s u v, evenColorRaw_fst_ne_zero hs h⟩)
    (fun u v _ ↦ Subtype.ext (evenColorRaw_symm s u v))

private lemma evenGoodGraph_adj_inl_inl {s : ℕ} {x₁ x₂ : EvenX s} :
    (evenGoodGraph s).Adj (.inl x₁) (.inl x₂) ↔
      x₁ ≠ x₂ ∧ ¬ (evenCycle s).Adj x₁ x₂ := by
  simp [evenGoodGraph]

private lemma evenGoodGraph_adj_inr_inr {s : ℕ} {y₁ y₂ : EvenY s} :
    (evenGoodGraph s).Adj (.inr y₁) (.inr y₂) ↔ y₁ ≠ y₂ := by
  simp [evenGoodGraph]

private lemma evenColoring_isProper (s : ℕ) (hs : 1 ≤ s) :
    (evenGoodGraph s).IsProperEdgeColoring (evenColoring s hs) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  have hcol' : evenColorRaw s v w₁ = evenColorRaw s v w₂ := by
    have hsub := congrArg Subtype.val hcol
    simpa [evenColoring, ← EdgeLabeling.get_eq, EdgeLabeling.get_mk] using hsub
  have hs3_ne1 := zmod_s3_ne_one hs
  rcases v with x | y
  · rcases w₁ with x₁ | y₁ <;> rcases w₂ with x₂ | y₂ <;>
      simp only [evenColorRaw] at hcol'
    · exact congrArg Sum.inl (add_left_cancel (Prod.mk.inj hcol').1)
    · split_ifs at hcol' with hx hy₂
      · exfalso
        have hfst := (Prod.mk.inj hcol').1
        have hnotc := (evenGoodGraph_adj_inl_inl.1 h₁).2
        have hne := (evenGoodGraph_adj_inl_inl.1 h₁).1
        rcases hy₂ with rfl | rfl
        · have hx1 : x = 1 := by simpa [evenPsi] using hx
          have hx₁s2 : x₁ = ((s + 2 : ℕ) : EvenX s) := by
            rw [hx1] at hfst
            apply add_left_cancel (a := (1 : EvenX s))
            rw [hfst]; push_cast; ring
          exact hnotc ⟨hne, by rw [hx1]; exact zmod_one_ne_zero_even s,
            by rw [hx₁s2]; exact zmod_s2_ne_zero hs,
            Or.inr (Or.inr (Or.inl ⟨hx1, hx₁s2⟩))⟩
        · have hxs2 : x = ((s + 2 : ℕ) : EvenX s) := by simpa [evenPsi] using hx
          have hx₁1 : x₁ = 1 := by
            rw [hxs2] at hfst
            apply add_left_cancel (a := ((s + 2 : ℕ) : EvenX s))
            rw [hfst]; push_cast; ring
          exact hnotc ⟨hne, by rw [hxs2]; exact zmod_s2_ne_zero hs,
            by rw [hx₁1]; exact zmod_one_ne_zero_even s,
            Or.inr (Or.inr (Or.inr ⟨hxs2, hx₁1⟩))⟩
      · exfalso
        have hfst := (Prod.mk.inj hcol').1
        have hnotc := (evenGoodGraph_adj_inl_inl.1 h₁).2
        have hne := (evenGoodGraph_adj_inl_inl.1 h₁).1
        have hx0 : x ≠ 0 := hx ▸ evenPsi_ne_zero hs y₂
        by_cases hx₁0 : x₁ = 0
        · rw [hx₁0, add_zero] at hfst
          have hy2_none : y₂ = none :=
            evenPsi_injective hs (by simpa [evenPsi] using hx.symm.trans hfst)
          exact hy₂ (Or.inl hy2_none)
        · exact hnotc ⟨hne, hx0, hx₁0, Or.inr (Or.inl hfst)⟩
      · simp at hcol'
    · split_ifs at hcol' with hx hy₁
      · exfalso
        have hfst := (Prod.mk.inj hcol').1.symm
        have hnotc := (evenGoodGraph_adj_inl_inl.1 h₂).2
        have hne := (evenGoodGraph_adj_inl_inl.1 h₂).1
        rcases hy₁ with rfl | rfl
        · have hx1 : x = 1 := by simpa [evenPsi] using hx
          have hx₂s2 : x₂ = ((s + 2 : ℕ) : EvenX s) := by
            rw [hx1] at hfst
            apply add_left_cancel (a := (1 : EvenX s))
            rw [hfst]; push_cast; ring
          exact hnotc ⟨hne, by rw [hx1]; exact zmod_one_ne_zero_even s,
            by rw [hx₂s2]; exact zmod_s2_ne_zero hs,
            Or.inr (Or.inr (Or.inl ⟨hx1, hx₂s2⟩))⟩
        · have hxs2 : x = ((s + 2 : ℕ) : EvenX s) := by simpa [evenPsi] using hx
          have hx₂1 : x₂ = 1 := by
            rw [hxs2] at hfst
            apply add_left_cancel (a := ((s + 2 : ℕ) : EvenX s))
            rw [hfst]; push_cast; ring
          exact hnotc ⟨hne, by rw [hxs2]; exact zmod_s2_ne_zero hs,
            by rw [hx₂1]; exact zmod_one_ne_zero_even s,
            Or.inr (Or.inr (Or.inr ⟨hxs2, hx₂1⟩))⟩
      · exfalso
        have hfst := (Prod.mk.inj hcol').1.symm
        have hnotc := (evenGoodGraph_adj_inl_inl.1 h₂).2
        have hne := (evenGoodGraph_adj_inl_inl.1 h₂).1
        have hx0 : x ≠ 0 := hx ▸ evenPsi_ne_zero hs y₁
        by_cases hx₂0 : x₂ = 0
        · rw [hx₂0, add_zero] at hfst
          have hy1_none : y₁ = none :=
            evenPsi_injective hs (by simpa [evenPsi] using hx.symm.trans hfst)
          exact hy₁ (Or.inl hy1_none)
        · exact hnotc ⟨hne, hx0, hx₂0, Or.inr (Or.inl hfst)⟩
      · simp at hcol'
    · by_cases hψ₁ : x = evenPsi s y₁ <;> by_cases hψ₂ : x = evenPsi s y₂
      · exact congrArg Sum.inr (evenPsi_injective hs (hψ₁.symm.trans hψ₂))
      · rw [ite_eq_left_iff.2 (fun hc ↦ False.elim (hc hψ₁)),
          ite_eq_right_iff.2 (fun hc ↦ False.elim (hψ₂ hc))] at hcol'
        split_ifs at hcol' <;> simp at hcol'
      · rw [ite_eq_right_iff.2 (fun hc ↦ False.elim (hψ₁ hc)),
          ite_eq_left_iff.2 (fun hc ↦ False.elim (hc hψ₂))] at hcol'
        split_ifs at hcol' <;> simp at hcol'
      · rw [ite_eq_right_iff.2 (fun hc ↦ False.elim (hψ₁ hc)),
          ite_eq_right_iff.2 (fun hc ↦ False.elim (hψ₂ hc))] at hcol'
        have hfst := (Prod.mk.inj hcol').1
        have hψ : evenPsi s y₁ = evenPsi s y₂ := by
          calc evenPsi s y₁ = x - (x - evenPsi s y₁) := by ring
            _ = x - (x - evenPsi s y₂) := by rw [hfst]
            _ = evenPsi s y₂ := by ring
        exact congrArg Sum.inr (evenPsi_injective hs hψ)
  · rcases w₁ with x₁ | y₁ <;> rcases w₂ with x₂ | y₂ <;>
      simp only [evenColorRaw] at hcol'
    · by_cases hx₁ : x₁ = evenPsi s y <;> by_cases hx₂ : x₂ = evenPsi s y
      · exact congrArg Sum.inl (hx₁.trans hx₂.symm)
      · rw [ite_eq_left_iff.2 (fun hc ↦ False.elim (hc hx₁)),
          ite_eq_right_iff.2 (fun hc ↦ False.elim (hx₂ hc))] at hcol'
        split_ifs at hcol' <;> simp at hcol'
      · rw [ite_eq_right_iff.2 (fun hc ↦ False.elim (hx₁ hc)),
          ite_eq_left_iff.2 (fun hc ↦ False.elim (hc hx₂))] at hcol'
        split_ifs at hcol' <;> simp at hcol'
      · rw [ite_eq_right_iff.2 (fun hc ↦ False.elim (hx₁ hc)),
          ite_eq_right_iff.2 (fun hc ↦ False.elim (hx₂ hc))] at hcol'
        exact congrArg Sum.inl (sub_left_inj.1 (Prod.mk.inj hcol').1)
    · by_cases hx₁ : x₁ = evenPsi s y
      · rw [ite_eq_left_iff.2 (fun hc ↦ False.elim (hc hx₁))] at hcol'
        by_cases hy : y = none ∨ y = some 0 <;>
          by_cases hpair : (y = none ∧ y₂ = some 0) ∨ (y = some 0 ∧ y₂ = none)
        · rw [ite_eq_left_iff.2 (fun hc ↦ False.elim (hc hy)),
            ite_eq_left_iff.2 (fun hc ↦ False.elim (hc hpair))] at hcol'
          exact False.elim (hs3_ne1 (Prod.mk.inj hcol').1)
        · rw [ite_eq_left_iff.2 (fun hc ↦ False.elim (hc hy)),
            ite_eq_right_iff.2 (fun hc ↦ False.elim (hpair hc))] at hcol'
          exfalso
          have hrr0 : rrColor s y y₂ = 0 := evenSigma_injective hs
            ((Prod.mk.inj hcol').1.symm.trans evenSigma_zero.symm)
          have hp :=
            (rrColor_eq_iff_roundRobinPartner (evenGoodGraph_adj_inr_inr.1 h₂) 0).1 hrr0
          rcases hy with rfl | rfl
          · exact hpair (Or.inl ⟨rfl, by simpa using hp.symm⟩)
          · exact hpair (Or.inr ⟨rfl, by simpa using hp.symm⟩)
        · rw [ite_eq_right_iff.2 (fun hc ↦ False.elim (hy hc)),
            ite_eq_left_iff.2 (fun hc ↦ False.elim (hc hpair))] at hcol'
          exfalso
          rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hy (Or.inl rfl)
          · exact hy (Or.inr rfl)
        · rw [ite_eq_right_iff.2 (fun hc ↦ False.elim (hy hc)),
            ite_eq_right_iff.2 (fun hc ↦ False.elim (hpair hc))] at hcol'
          exact False.elim (evenSigma_ne_one hs _ (Prod.mk.inj hcol').1.symm)
      · rw [ite_eq_right_iff.2 (fun hc ↦ False.elim (hx₁ hc))] at hcol'
        split_ifs at hcol' <;> simp at hcol'
    · by_cases hx₂ : x₂ = evenPsi s y
      · rw [ite_eq_left_iff.2 (fun hc ↦ False.elim (hc hx₂))] at hcol'
        by_cases hpair : (y = none ∧ y₁ = some 0) ∨ (y = some 0 ∧ y₁ = none) <;>
          by_cases hy : y = none ∨ y = some 0
        · rw [ite_eq_left_iff.2 (fun hc ↦ False.elim (hc hpair)),
            ite_eq_left_iff.2 (fun hc ↦ False.elim (hc hy))] at hcol'
          exact False.elim (hs3_ne1 (Prod.mk.inj hcol').1.symm)
        · rw [ite_eq_left_iff.2 (fun hc ↦ False.elim (hc hpair)),
            ite_eq_right_iff.2 (fun hc ↦ False.elim (hy hc))] at hcol'
          exfalso
          rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hy (Or.inl rfl)
          · exact hy (Or.inr rfl)
        · rw [ite_eq_right_iff.2 (fun hc ↦ False.elim (hpair hc)),
            ite_eq_left_iff.2 (fun hc ↦ False.elim (hc hy))] at hcol'
          exfalso
          have hrr0 : rrColor s y y₁ = 0 := evenSigma_injective hs
            ((Prod.mk.inj hcol').1.trans evenSigma_zero.symm)
          have hp :=
            (rrColor_eq_iff_roundRobinPartner (evenGoodGraph_adj_inr_inr.1 h₁) 0).1 hrr0
          rcases hy with rfl | rfl
          · exact hpair (Or.inl ⟨rfl, by simpa using hp.symm⟩)
          · exact hpair (Or.inr ⟨rfl, by simpa using hp.symm⟩)
        · rw [ite_eq_right_iff.2 (fun hc ↦ False.elim (hpair hc)),
            ite_eq_right_iff.2 (fun hc ↦ False.elim (hy hc))] at hcol'
          exact False.elim (evenSigma_ne_one hs _ (Prod.mk.inj hcol').1)
      · rw [ite_eq_right_iff.2 (fun hc ↦ False.elim (hx₂ hc))] at hcol'
        split_ifs at hcol' <;> simp at hcol'
    · split_ifs at hcol' with h1 h2
      · have hy₁ := evenGoodGraph_adj_inr_inr.1 h₁
        have hy₂ := evenGoodGraph_adj_inr_inr.1 h₂
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩
        · rfl
        · cases h2a
        · cases h2a
        · rfl
      · exfalso; exact evenSigma_ne_one hs _ (Prod.mk.inj hcol').1.symm
      · exfalso; exact evenSigma_ne_one hs _ (Prod.mk.inj hcol').1
      · have hrr := evenSigma_injective hs (Prod.mk.inj hcol').1
        exact congrArg Sum.inr (rrColor_inj_right (evenGoodGraph_adj_inr_inr.1 h₁)
          (evenGoodGraph_adj_inr_inr.1 h₂) hrr)

private lemma isKEdgeColorable_even_cycle_compl (s : ℕ) (hs : 1 ≤ s) :
    IsKEdgeColorable
      ((cycleGraph (2 * s + 2)).sum (⊥ : SimpleGraph (Fin (2 * s + 3))))ᶜ (4 * s + 4) := by
  have hcol : IsKEdgeColorable (evenGoodGraph s) (4 * s + 4) := by
    have hcard : Fintype.card (EvenCol s) = 4 * s + 4 := by
      have heq : Fintype.card (EvenCol s) =
          Fintype.card ({x : EvenX s // x ≠ 0} × Fin 2) := by
        refine Fintype.card_congr
          { toFun := fun p ↦ (⟨p.1.1, p.2⟩, p.1.2)
            invFun := fun q ↦ ⟨(q.1.1, q.2), q.1.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [heq, Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Fintype.card_fin]
      simp only [EvenX, ZMod.card]
      omega
    exact isKEdgeColorable_of_proper_equiv hcard (evenColoring s hs) (evenColoring_isProper s hs)
  have hcardE : Fintype.card (Unit ⊕ EvenY s) = 2 * s + 3 := by
    simp [EvenY]
    omega
  let eE : (⊥ : SimpleGraph (Unit ⊕ EvenY s)) ≃g (⊥ : SimpleGraph (Fin (2 * s + 3))) :=
    { toEquiv := Fintype.equivFinOfCardEq hcardE
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  let e1 : (evenCycle s).sum (⊥ : SimpleGraph (EvenY s)) ≃g
      ((cycleGraph (2 * s + 2)).sum (⊥ : SimpleGraph Unit)).sum (⊥ : SimpleGraph (EvenY s)) :=
    Iso.sumCongr (evenCycleIsoCycleSumBot s hs).symm Iso.refl
  let e2 : ((cycleGraph (2 * s + 2)).sum (⊥ : SimpleGraph Unit)).sum (⊥ : SimpleGraph (EvenY s)) ≃g
      (cycleGraph (2 * s + 2)).sum ((⊥ : SimpleGraph Unit).sum (⊥ : SimpleGraph (EvenY s))) :=
    Iso.sumAssoc
  let eBot : (⊥ : SimpleGraph Unit).sum (⊥ : SimpleGraph (EvenY s)) ≃g
      (⊥ : SimpleGraph (Unit ⊕ EvenY s)) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by rintro (⟨⟩ | y₁) (⟨⟩ | y₂) <;> simp }
  let e3 : (cycleGraph (2 * s + 2)).sum ((⊥ : SimpleGraph Unit).sum (⊥ : SimpleGraph (EvenY s))) ≃g
      (cycleGraph (2 * s + 2)).sum (⊥ : SimpleGraph (Fin (2 * s + 3))) :=
    Iso.sumCongr Iso.refl (eBot.trans eE)
  exact isKEdgeColorable_of_iso (complIso ((e1.trans e2).trans e3)) hcol

end EvenHalfCase

/-! ### 5. Canonical good subgraph $K_{k+1} \setminus (C_{k/2} \cup E_{k/2+1})$ and main theorems -/

section GoodCycleSubgraph

private def goodCycleComplAdj (k : ℕ) (u v : Fin (k + 1)) : Prop :=
  ∃ (hu : u.val < k / 2) (hv : v.val < k / 2),
    (cycleGraph (k / 2)).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩

/-- The canonical good subgraph $K_{k+1} \setminus (C_{k/2} \cup E_{k/2+1})$ on `Fin (k + 1)`,
obtained by deleting the $(k / 2)$-cycle on vertices $\{0, \dots, k / 2 - 1\}$ from $K_{k+1}$. -/
def goodCycleSubgraph (k : ℕ) : SimpleGraph (Fin (k + 1)) where
  Adj u v := u ≠ v ∧ ¬ goodCycleComplAdj k u v
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun ⟨hv, hu, hadj⟩ ↦ h ⟨hu, hv, hadj.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Propositional unfolding of `goodCycleSubgraph` adjacency. -/
lemma goodCycleSubgraph_adj_def (k : ℕ) (u v : Fin (k + 1)) :
    (goodCycleSubgraph k).Adj u v ↔
      u ≠ v ∧ ¬ ∃ (hu : u.val < k / 2) (hv : v.val < k / 2),
        (cycleGraph (k / 2)).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ :=
  Iff.rfl

@[simp]
theorem goodCycleSubgraph_adj {k : ℕ} {u v : Fin (k + 1)} :
    (goodCycleSubgraph k).Adj u v ↔
      u ≠ v ∧ ¬ ∃ (hu : u.val < k / 2) (hv : v.val < k / 2),
        (cycleGraph (k / 2)).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ :=
  Iff.rfl

instance instDecidableRelGoodCycleSubgraphAdj (k : ℕ) :
    DecidableRel (goodCycleSubgraph k).Adj := by
  intro u v
  rw [goodCycleSubgraph_adj]
  by_cases huv : u = v
  · exact isFalse (fun h ↦ h.1 huv)
  · by_cases hu : u.val < k / 2
    · by_cases hv : v.val < k / 2
      · by_cases hc : (cycleGraph (k / 2)).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
        · exact isFalse (fun h ↦ h.2 ⟨hu, hv, hc⟩)
        · exact isTrue ⟨huv, fun ⟨_, _, h⟩ ↦ hc h⟩
      · exact isTrue ⟨huv, fun ⟨_, hv', _⟩ ↦ hv hv'⟩
    · exact isTrue ⟨huv, fun ⟨hu', _, _⟩ ↦ hu hu'⟩

private lemma sub_div_two_lt_of_even {k : ℕ} (heven : Even k) {v : Fin (k + 1)} :
    v.val - k / 2 < k / 2 + 1 := by
  rcases heven with ⟨m, rfl⟩
  omega

private lemma div_two_add_lt_of_even {k : ℕ} (heven : Even k) {j : Fin (k / 2 + 1)} :
    k / 2 + j.val < k + 1 := by
  rcases heven with ⟨m, rfl⟩
  omega

private def cycleGraphCongr {m n : ℕ} (h : m = n) : cycleGraph m ≃g cycleGraph n := by
  subst h
  exact Iso.refl

private def botFinCongr {m n : ℕ} (h : m = n) :
    (⊥ : SimpleGraph (Fin m)) ≃g (⊥ : SimpleGraph (Fin n)) := by
  subst h
  exact Iso.refl

private lemma degree_sum_inl {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableEq V] [DecidableEq W] (v : V) :
    (G.sum H).degree (Sum.inl v) = G.degree v := by
  have heq :
      (G.sum H).neighborFinset (Sum.inl v) =
        (G.neighborFinset v).map Function.Embedding.inl := by
    ext w
    rcases w with x | y <;> simp
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, heq, Finset.card_map]

private lemma degree_sum_inr {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableEq V] [DecidableEq W] (w : W) :
    (G.sum H).degree (Sum.inr w) = H.degree w := by
  have heq :
      (G.sum H).neighborFinset (Sum.inr w) =
        (H.neighborFinset w).map Function.Embedding.inr := by
    ext z
    rcases z with x | y <;> simp
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, heq, Finset.card_map]

/-- Explicit isomorphism between `(goodCycleSubgraph k)ᶜ` and
`cycleGraph (k / 2) ⊕g (⊥ : SimpleGraph (Fin (k / 2 + 1)))` for even `k`. -/
def goodCycleSubgraphComplIso {k : ℕ} (heven : Even k) :
    (goodCycleSubgraph k)ᶜ ≃g
      (cycleGraph (k / 2)).sum (⊥ : SimpleGraph (Fin (k / 2 + 1))) where
  toEquiv :=
    { toFun := fun v ↦
        if h : v.val < k / 2 then Sum.inl ⟨v.val, h⟩
        else Sum.inr ⟨v.val - k / 2, sub_div_two_lt_of_even heven⟩
      invFun := fun
        | Sum.inl i => ⟨i.val, by omega⟩
        | Sum.inr j => ⟨k / 2 + j.val, div_two_add_lt_of_even heven⟩
      left_inv := fun v ↦ by
        by_cases h : v.val < k / 2
        · simp [h]
        · simp only [h, ↓reduceDIte]
          apply Fin.ext
          change k / 2 + (v.val - k / 2) = v.val
          omega
      right_inv := fun
        | Sum.inl i => by simp [i.isLt]
        | Sum.inr j => by
            have hnot : ¬ (k / 2 + j.val < k / 2) := by omega
            simp [hnot] }
  map_rel_iff' := by
    intro u v
    dsimp only [Equiv.coe_fn_mk]
    simp only [compl_adj, goodCycleSubgraph_adj, not_and, not_not]
    split_ifs with hu hv hv
    · simp only [sum_adj_inl]
      constructor
      · intro hc
        refine ⟨fun h ↦ hc.ne (Fin.ext (by subst h; rfl)), fun _ ↦ ⟨hu, hv, hc⟩⟩
      · rintro ⟨hne, hex⟩
        obtain ⟨_, _, hc⟩ := hex hne
        exact hc
    · simp only [not_adj_sum_inl_inr, false_iff, not_and, not_forall]
      intro hne
      exact ⟨hne, fun ⟨_, hv', _⟩ ↦ hv hv'⟩
    · simp only [sum_adj, false_iff, not_and, not_forall]
      intro hne
      exact ⟨hne, fun ⟨hu', _, _⟩ ↦ hu hu'⟩
    · simp only [sum_adj_inr, bot_adj, false_iff, not_and, not_forall]
      intro hne
      exact ⟨hne, fun ⟨hu', _, _⟩ ↦ hu hu'⟩

/-- Any graph $H$ whose complement is isomorphic to
`cycleGraph (k / 2) ⊕g (⊥ : SimpleGraph (Fin (k / 2 + 1)))` is properly $k$-edge-colorable for
every even $k \ge 6$. -/
theorem isKEdgeColorable_of_compl_iso_cycle_sum_bot {V : Type*} {k : ℕ}
    (heven : Even k) (hk : 6 ≤ k) {H : SimpleGraph V}
    (hiso : Hᶜ ≃g (cycleGraph (k / 2)).sum (⊥ : SimpleGraph (Fin (k / 2 + 1)))) :
    IsKEdgeColorable H k := by
  have hm3 : 3 ≤ k / 2 := by omega
  rcases Nat.even_or_odd (k / 2) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hr2 : 2 ≤ r := by omega
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have hs1 : 1 ≤ s := by omega
    have hk_eq : k = 4 * s + 4 := by rcases heven with ⟨m, rfl⟩; omega
    have hm_eq : k / 2 = 2 * s + 2 := by omega
    have hm1_eq : k / 2 + 1 = 2 * s + 3 := by omega
    subst hk_eq
    have hbase := isKEdgeColorable_even_cycle_compl s hs1
    let eCongr :
        (cycleGraph ((4 * s + 4) / 2)).sum (⊥ : SimpleGraph (Fin ((4 * s + 4) / 2 + 1))) ≃g
        (cycleGraph (2 * s + 2)).sum (⊥ : SimpleGraph (Fin (2 * s + 3))) :=
      Iso.sumCongr (cycleGraphCongr hm_eq) (botFinCongr hm1_eq)
    exact isKEdgeColorable_of_iso ((complIso (hiso.trans eCongr)).symm.trans (complComplIso H))
      hbase
  · have hr1 : 1 ≤ r := by omega
    have hk_eq : k = 4 * r + 2 := by rcases heven with ⟨m, rfl⟩; omega
    have hm_eq : k / 2 = 2 * r + 1 := by omega
    have hm1_eq : k / 2 + 1 = 2 * r + 2 := by omega
    subst hk_eq
    have hbase := isKEdgeColorable_odd_cycle_compl r hr1
    let eCongr :
        (cycleGraph ((4 * r + 2) / 2)).sum (⊥ : SimpleGraph (Fin ((4 * r + 2) / 2 + 1))) ≃g
        (cycleGraph (2 * r + 1)).sum (⊥ : SimpleGraph (Fin (2 * r + 2))) :=
      Iso.sumCongr (cycleGraphCongr hm_eq) (botFinCongr hm1_eq)
    exact isKEdgeColorable_of_iso ((complIso (hiso.trans eCongr)).symm.trans (complComplIso H))
      hbase

/-- For every even $k \ge 6$, `goodCycleSubgraph k` is a good subgraph of $K_{k+1}$: it has
$k + 1$ vertices, $k^2 / 2$ edges, and every vertex has degree $k - 2$ or $k$ (hence no vertex
of degree $k - 1$). -/
theorem isGoodSubgraph_goodCycleSubgraph {k : ℕ} (heven : Even k) (hk : 6 ≤ k) :
    IsGoodSubgraph k (goodCycleSubgraph k) := by
  classical
  have hm3 : 3 ≤ k / 2 := by omega
  have hdeg_compl : ∀ v : Fin (k + 1),
      (goodCycleSubgraph k)ᶜ.degree v = if v.val < k / 2 then 2 else 0 := by
    intro v
    let G' := (cycleGraph (k / 2)).sum (⊥ : SimpleGraph (Fin (k / 2 + 1)))
    have hdeg_e : (goodCycleSubgraph k)ᶜ.degree v = G'.degree (goodCycleSubgraphComplIso heven v) :=
      ((goodCycleSubgraphComplIso heven).degree_eq v).symm
    have hsub : ∀ {u₁ u₂ : Fin (k / 2) ⊕ Fin (k / 2 + 1)}, u₁ = u₂ →
        G'.degree u₁ = G'.degree u₂ := by
      rintro u _ rfl
      rfl
    rw [hdeg_e]
    split_ifs with hv
    · have hev : goodCycleSubgraphComplIso heven v = Sum.inl ⟨v.val, hv⟩ := by
        change (if h : v.val < k / 2 then Sum.inl (⟨v.val, h⟩ : Fin (k / 2))
          else Sum.inr (⟨v.val - k / 2, sub_div_two_lt_of_even heven⟩ : Fin (k / 2 + 1))) =
            Sum.inl ⟨v.val, hv⟩
        split_ifs
        rfl
      rw [hsub hev, degree_sum_inl]
      obtain ⟨t, ht⟩ : ∃ t, k / 2 = t + 3 := ⟨k / 2 - 3, by omega⟩
      have hdeg2 : ∀ (n : ℕ) (hn : n = t + 3) (u : Fin n), (cycleGraph n).degree u = 2 := by
        rintro n rfl u
        exact cycleGraph_degree_three_le
      exact hdeg2 (k / 2) ht ⟨v.val, hv⟩
    · have hev : goodCycleSubgraphComplIso heven v =
          Sum.inr ⟨v.val - k / 2, sub_div_two_lt_of_even heven⟩ := by
        change (if h : v.val < k / 2 then Sum.inl (⟨v.val, h⟩ : Fin (k / 2))
          else Sum.inr (⟨v.val - k / 2, sub_div_two_lt_of_even heven⟩ : Fin (k / 2 + 1))) =
            Sum.inr ⟨v.val - k / 2, sub_div_two_lt_of_even heven⟩
        split_ifs
        rfl
      rw [hsub hev, degree_sum_inr, bot_degree]
  have hdeg : ∀ v : Fin (k + 1),
      (goodCycleSubgraph k).degree v = if v.val < k / 2 then k - 2 else k := by
    intro v
    have hcomp := (goodCycleSubgraph k).degree_compl (v := v)
    have hlt : (goodCycleSubgraph k).degree v < k + 1 := by
      simpa using (goodCycleSubgraph k).degree_lt_card_verts v
    rw [Fintype.card_fin] at hcomp
    have hc := hdeg_compl v
    split_ifs at hc ⊢ <;> omega
  rw [isGoodSubgraph_iff]
  refine ⟨Fintype.card_fin (k + 1), ?_, fun v ↦ ?_⟩
  · have hsum2 := (goodCycleSubgraph k).sum_degrees_eq_twice_card_edges
    have hsum_deg : ∑ v : Fin (k + 1), (goodCycleSubgraph k).degree v = k ^ 2 := by
      calc ∑ v : Fin (k + 1), (goodCycleSubgraph k).degree v
          = ∑ v : Fin (k + 1), (if v.val < k / 2 then k - 2 else k) :=
              Finset.sum_congr rfl fun v _ ↦ hdeg v
        _ = #(Finset.univ.filter fun v : Fin (k + 1) ↦ v.val < k / 2) * (k - 2) +
            #(Finset.univ.filter fun v : Fin (k + 1) ↦ ¬ v.val < k / 2) * k := by
              rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
        _ = (k / 2) * (k - 2) + (k + 1 - k / 2) * k := by
              have hlt_card :
                  #(Finset.univ.filter fun v : Fin (k + 1) ↦ v.val < k / 2) = k / 2 := by
                let f : Fin (k / 2) → Fin (k + 1) := fun i ↦ ⟨i.val, by omega⟩
                have hf : Function.Injective f := fun a b h ↦
                  Fin.ext (by simpa [f] using congrArg Fin.val h)
                have himg : (Finset.univ.filter fun v : Fin (k + 1) ↦ v.val < k / 2) =
                    Finset.univ.image f := by
                  ext v
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
                  exact ⟨fun hv ↦ ⟨⟨v.val, hv⟩, Fin.ext rfl⟩,
                    fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.isLt⟩
                rw [himg, Finset.card_image_of_injective Finset.univ hf,
                  Finset.card_univ, Fintype.card_fin]
              have hge_card :
                  #(Finset.univ.filter fun v : Fin (k + 1) ↦ ¬ v.val < k / 2) =
                    k + 1 - k / 2 := by
                have hcompl :
                    (Finset.univ.filter fun v : Fin (k + 1) ↦ ¬ v.val < k / 2) =
                      Finset.univ \ (Finset.univ.filter fun v : Fin (k + 1) ↦ v.val < k / 2) := by
                  ext v; simp
                rw [hcompl, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
                  Finset.card_univ, Fintype.card_fin, hlt_card]
              rw [hlt_card, hge_card]
        _ = k ^ 2 := by
              rcases heven with ⟨m, rfl⟩
              obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
              have h1 : (t + 1 + (t + 1)) / 2 = t + 1 := by omega
              have h2 : t + 1 + (t + 1) + 1 - (t + 1) = t + 2 := by omega
              have h3 : t + 1 + (t + 1) - 2 = 2 * t := by omega
              rw [h1, h2, h3]
              ring
    omega
  · rw [hdeg v]
    split_ifs <;> omega

/-- For every even $k \ge 6$, `goodCycleSubgraph k` is properly $k$-edge-colorable. -/
theorem isKEdgeColorable_goodCycleSubgraph {k : ℕ} (heven : Even k) (hk : 6 ≤ k) :
    IsKEdgeColorable (goodCycleSubgraph k) k :=
  isKEdgeColorable_of_compl_iso_cycle_sum_bot heven hk (goodCycleSubgraphComplIso heven)

/-- For every even $k \ge 6$, $K_{k+1}$ admits a good subgraph which is properly $k$-edge-colorable
(`main.tex`, lines 340 and 354–364). -/
theorem exists_isGoodSubgraph_and_isKEdgeColorable (k : ℕ) (heven : Even k) (hk : 6 ≤ k) :
    ∃ (H : SimpleGraph (Fin (k + 1))) (_ : DecidableRel H.Adj),
      IsGoodSubgraph k H ∧ IsKEdgeColorable H k :=
  ⟨goodCycleSubgraph k, inferInstance,
    isGoodSubgraph_goodCycleSubgraph heven hk,
    isKEdgeColorable_goodCycleSubgraph heven hk⟩

end GoodCycleSubgraph

end Papers.arxiv_2512_15978
