module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Goedgebeur, Jorik Jooken, Michiel
   Provoost, Carol T. Zamfirescu, "On a conjecture of Faudree and Schelp", arXiv:2506.09667,
   https://arxiv.org/abs/2506.09667v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09667.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Cubic Graph Families $H_k$ and $F_k$ (`arXiv:2506.09667`)

This module constructs the two infinite cubic graph families of Jan Goedgebeur, Jorik Jooken,
Michiel Provoost, and Carol T. Zamfirescu, *On a conjecture of Faudree and Schelp*
(`arXiv:2506.09667v1`), and establishes their order, cubic regularity, induced gadget structure,
and symmetries under standard Lean axioms:

1. **Cubic planar family $H_k$**: base graph `H0Graph`, recursive
   gadget expansion `HGraph k` on `16 + 6 * k` vertices,
   cubic regularity `isRegularOfDegree_hGraph`, and isomorphism `hGadgetIso` of the 7-vertex
   induced replacement gadgets across `k`.
2. **Porous-spectrum cubic family $F_k$**: 6-vertex gadget `gadgetGA`,
   cyclic family `FGraph k` on `6 * k` vertices, cubic regularity `isRegularOfDegree_fGraph`, and
   row-swap / cyclic-shift automorphisms `fRowSwapIso` and `fShiftIso`.

## Main declarations

* `Papers.arxiv_2506_09667.H0Graph`, `Papers.arxiv_2506_09667.HVert`,
  `Papers.arxiv_2506_09667.HGraph`, `Papers.arxiv_2506_09667.hGadgetIso`,
  `Papers.arxiv_2506_09667.isRegularOfDegree_hGraph`.
* `Papers.arxiv_2506_09667.gadgetGA`, `Papers.arxiv_2506_09667.FGraph`,
  `Papers.arxiv_2506_09667.fRowSwapIso`, `Papers.arxiv_2506_09667.fShiftIso`,
  `Papers.arxiv_2506_09667.isRegularOfDegree_fGraph`.

## Source correspondence

* Section 2.1, Figures 2–3 (`\label{fig:smallest-k}`,
  `revision.tex:198-350`): `H0Graph`, `HVert`, `HGraph`, `hGadgetIso`, `isRegularOfDegree_hGraph`.
* Section 3, Figure 4 (`\label{fig:gadget}`, `revision.tex:600-627`, `2147`): `gadgetGA`,
  `FGraph`, `fRowSwapIso`, `fShiftIso`, `isRegularOfDegree_fGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_09667

open Finset Function SimpleGraph

/-! ### 1. Cubic Planar Family $H_k$ (Figures 2 and 3) -/

/-- Directed edge list of the 16-vertex cubic planar base graph $H_0$ in Figure 2
(`\label{fig:smallest-k}`, `revision.tex:223-266`). -/
@[expose] def h0EdgePairs : List (Fin 16 × Fin 16) :=
  [(7, 5), (5, 4), (4, 7), (7, 8), (8, 6), (6, 5),
   (15, 14), (14, 13), (14, 12), (11, 12), (11, 13), (13, 10), (10, 11),
   (15, 9), (9, 10), (9, 2), (3, 12),
   (2, 3), (0, 2), (1, 3), (6, 0), (1, 4), (0, 1), (8, 15)]

/-- Boolean adjacency predicate of $H_0$. -/
@[expose] def h0Adj (u v : Fin 16) : Bool :=
  h0EdgePairs.any (fun p ↦ (u == p.1 && v == p.2) || (u == p.2 && v == p.1))

/-- The 16-vertex cubic planar base graph $H_0$ of Figure 2. -/
def H0Graph : SimpleGraph (Fin 16) where
  Adj u v := h0Adj u v = true
  symm := ⟨by intro u v; revert u v; decide⟩
  loopless := ⟨by intro u; revert u; decide⟩

@[simp]
theorem h0Graph_adj (u v : Fin 16) : H0Graph.Adj u v ↔ h0Adj u v = true := by rfl

/-- Decidability of adjacency in `H0Graph`. -/
instance instDecidableRelH0GraphAdj : DecidableRel H0Graph.Adj :=
  fun u v ↦ decidable_of_iff (h0Adj u v = true) (h0Graph_adj u v).symm

/-- The six fresh vertices `{a', a'', b', b'', c', c''}` adjoined in each gadget expansion step
$H_k \to H_{k+1}$ (`\label{fig:expansionMoreComplicated}`, `revision.tex:314-319`). -/
inductive HExtVert : Type
  | ap : HExtVert
  | app : HExtVert
  | bp : HExtVert
  | bpp : HExtVert
  | cp : HExtVert
  | cpp : HExtVert
  deriving DecidableEq, Repr

/-- Equivalence between `HExtVert` and `Fin 6`. -/
@[expose] def hExtVertEquivFin6 : HExtVert ≃ Fin 6 where
  toFun | .ap => 0 | .app => 1 | .bp => 2 | .bpp => 3 | .cp => 4 | .cpp => 5
  invFun | 0 => .ap | 1 => .app | 2 => .bp | 3 => .bpp | 4 => .cp | 5 => .cpp
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Canonical `Fintype` instance on `HExtVert`. -/
instance instFintypeHExtVert : Fintype HExtVert :=
  Fintype.ofEquiv (Fin 6) hExtVertEquivFin6.symm

@[simp]
theorem card_hExtVert : Fintype.card HExtVert = 6 := by
  rw [Fintype.card_congr hExtVertEquivFin6, Fintype.card_fin]

/-- Vertex type of $H_k$: `Fin 16` at `k = 0`, and `HVert k ⊕ HExtVert` at `k + 1`. -/
abbrev HVert : ℕ → Type
  | 0 => Fin 16
  | k + 1 => HVert k ⊕ HExtVert

/-- Decidable equality on `HVert k`. -/
instance instDecidableEqHVert : ∀ k : ℕ, DecidableEq (HVert k)
  | 0 => inferInstanceAs (DecidableEq (Fin 16))
  | k + 1 =>
    let _ := instDecidableEqHVert k
    inferInstanceAs (DecidableEq (HVert k ⊕ HExtVert))

/-- Canonical `Fintype` instance on `HVert k`. -/
instance instFintypeHVert : ∀ k : ℕ, Fintype (HVert k)
  | 0 => inferInstanceAs (Fintype (Fin 16))
  | k + 1 =>
    let _ := instFintypeHVert k
    inferInstanceAs (Fintype (HVert k ⊕ HExtVert))

/-- `HVert k` has `16 + 6 * k` vertices (`revision.tex:198`). -/
@[simp]
theorem card_hVert (k : ℕ) : Fintype.card (HVert k) = 16 + 6 * k := by
  induction k with
  | zero => exact Fintype.card_fin 16
  | succ k ih =>
    change Fintype.card (HVert k ⊕ HExtVert) = 16 + 6 * (k + 1)
    rw [Fintype.card_sum, ih, card_hExtVert]
    omega

/-- Active vertex $a$ in $H_k$ (`10` in $H_0$, `a''` in $H_{k+1}$). -/
@[expose] def hA : ∀ k : ℕ, HVert k | 0 => (10 : Fin 16) | _ + 1 => .inr .app
/-- Active vertex $b$ in $H_k$ (`11` in $H_0$, `b''` in $H_{k+1}$). -/
@[expose] def hB : ∀ k : ℕ, HVert k | 0 => (11 : Fin 16) | _ + 1 => .inr .bpp
/-- Active vertex $c$ in $H_k$ (`13` in $H_0$, `c''` in $H_{k+1}$). -/
@[expose] def hC : ∀ k : ℕ, HVert k | 0 => (13 : Fin 16) | _ + 1 => .inr .cpp
/-- Active vertex $d$ in $H_k$ (`14` in $H_0$, `c'` in $H_{k+1}$). -/
@[expose] def hD : ∀ k : ℕ, HVert k | 0 => (14 : Fin 16) | _ + 1 => .inr .cp
/-- Active vertex $e$ in $H_k$ (`12` in $H_0$, `b'` in $H_{k+1}$). -/
@[expose] def hE : ∀ k : ℕ, HVert k | 0 => (12 : Fin 16) | _ + 1 => .inr .bp
/-- Active vertex $f$ in $H_k$ (`9` in $H_0$, `a'` in $H_{k+1}$). -/
@[expose] def hF : ∀ k : ℕ, HVert k | 0 => (9 : Fin 16) | _ + 1 => .inr .ap
/-- Active vertex $g$ in $H_k$ (`15` in $H_0$, `inl (hC k)` in $H_{k+1}$). -/
@[expose] def hG : ∀ k : ℕ, HVert k | 0 => (15 : Fin 16) | k + 1 => .inl (hC k)

/-- Internal adjacency among the six newly added vertices `HExtVert` in Figure 3 right
(`revision.tex:336-342`). -/
@[expose] def hExtInternalAdj : HExtVert → HExtVert → Bool
  | .cp, .cpp | .cpp, .cp | .cpp, .bpp | .bpp, .cpp | .bpp, .bp | .bp, .bpp
  | .bp, .cp | .cp, .bp | .cpp, .app | .app, .cpp | .app, .bpp | .bpp, .app
  | .ap, .app | .app, .ap => true
  | _, _ => false

/-- Cross-adjacency between `x : HVert k` and `y : HExtVert` in $H_{k+1}$ (`revision.tex:333-335`,
`343`): `(a, a')`, `(c, a')`, `(c, c')`, and `(b, b')`. -/
@[expose] def hCrossProp (k : ℕ) (x : HVert k) (y : HExtVert) : Prop :=
  (x = hA k ∧ y = .ap) ∨ (x = hC k ∧ y = .ap) ∨ (x = hC k ∧ y = .cp) ∨ (x = hB k ∧ y = .bp)

@[simp]
theorem hCrossProp_iff (k : ℕ) (x : HVert k) (y : HExtVert) :
    hCrossProp k x y ↔
      (x = hA k ∧ y = .ap) ∨ (x = hC k ∧ y = .ap) ∨ (x = hC k ∧ y = .cp) ∨ (x = hB k ∧ y = .bp) :=
  by rfl

/-- Decidability of `hCrossProp k x y`. -/
instance instDecidableHCrossProp (k : ℕ) (x : HVert k) (y : HExtVert) :
    Decidable (hCrossProp k x y) :=
  decidable_of_iff _ (hCrossProp_iff k x y).symm

/-- Step adjacency relation on `HVert k ⊕ HExtVert` removing `s(a_k, c_k)` and `s(b_k, c_k)` from
`G` and adding the 11 gadget edges of Figure 3. -/
@[expose] def hStepAdj (k : ℕ) (G : SimpleGraph (HVert k)) :
    HVert k ⊕ HExtVert → HVert k ⊕ HExtVert → Prop
  | .inl x, .inl y => G.Adj x y ∧ s(x, y) ≠ s(hA k, hC k) ∧ s(x, y) ≠ s(hB k, hC k)
  | .inl x, .inr y => hCrossProp k x y
  | .inr y, .inl x => hCrossProp k x y
  | .inr x, .inr y => hExtInternalAdj x y = true

/-- Recursive graph family $H_k$ (`\label{fig:expansionMoreComplicated}`,
`revision.tex:198-350`). -/
def HGraph : ∀ k : ℕ, SimpleGraph (HVert k)
  | 0 => H0Graph
  | k + 1 =>
    { Adj := hStepAdj k (HGraph k)
      symm := ⟨fun u v h ↦ by
        cases u with
        | inl x =>
          cases v with
          | inl y =>
            refine ⟨h.1.symm, ?_, ?_⟩ <;> rw [Sym2.eq_swap]
            · exact h.2.1
            · exact h.2.2
          | inr y => exact h
        | inr x =>
          cases v with
          | inl y => exact h
          | inr y => cases x <;> cases y <;> exact h⟩
      loopless := ⟨fun u h ↦ by
        cases u with
        | inl x => exact (HGraph k).loopless.irrefl x h.1
        | inr x => cases x <;> cases h⟩ }

@[simp] theorem hGraph_zero : HGraph 0 = H0Graph := by rfl

@[simp]
theorem hGraph_succ_adj_inl_inl (k : ℕ) (x y : HVert k) :
    (HGraph (k + 1)).Adj (.inl x) (.inl y) ↔
      (HGraph k).Adj x y ∧ s(x, y) ≠ s(hA k, hC k) ∧ s(x, y) ≠ s(hB k, hC k) := by rfl

@[simp]
theorem hGraph_succ_adj_inl_inr (k : ℕ) (x : HVert k) (y : HExtVert) :
    (HGraph (k + 1)).Adj (.inl x) (.inr y) ↔ hCrossProp k x y := by rfl

@[simp]
theorem hGraph_succ_adj_inr_inl (k : ℕ) (y : HExtVert) (x : HVert k) :
    (HGraph (k + 1)).Adj (.inr y) (.inl x) ↔ hCrossProp k x y := by rfl

@[simp]
theorem hGraph_succ_adj_inr_inr (k : ℕ) (x y : HExtVert) :
    (HGraph (k + 1)).Adj (.inr x) (.inr y) ↔ hExtInternalAdj x y = true := by rfl

/-- Decidability of adjacency in `HGraph k`. -/
instance instDecidableRelHGraphAdj : ∀ k : ℕ, DecidableRel (HGraph k).Adj
  | 0 => fun (u v : Fin 16) ↦ decidable_of_iff (H0Graph.Adj u v) (by rw [hGraph_zero])
  | k + 1 => fun (u v : HVert k ⊕ HExtVert) ↦ by
    let _ := instDecidableRelHGraphAdj k
    cases u with
    | inl x =>
      cases v with
      | inl y => exact decidable_of_iff _ (hGraph_succ_adj_inl_inl k x y).symm
      | inr y => exact decidable_of_iff _ (hGraph_succ_adj_inl_inr k x y).symm
    | inr x =>
      cases v with
      | inl y => exact decidable_of_iff _ (hGraph_succ_adj_inr_inl k x y).symm
      | inr y => exact decidable_of_iff _ (hGraph_succ_adj_inr_inr k x y).symm

@[simp] theorem hA_zero : hA 0 = (10 : Fin 16) := by rfl
@[simp] theorem hB_zero : hB 0 = (11 : Fin 16) := by rfl
@[simp] theorem hC_zero : hC 0 = (13 : Fin 16) := by rfl
@[simp] theorem hD_zero : hD 0 = (14 : Fin 16) := by rfl
@[simp] theorem hE_zero : hE 0 = (12 : Fin 16) := by rfl
@[simp] theorem hF_zero : hF 0 = (9 : Fin 16) := by rfl
@[simp] theorem hG_zero : hG 0 = (15 : Fin 16) := by rfl

@[simp] theorem hA_succ (k : ℕ) : hA (k + 1) = .inr .app := by rfl
@[simp] theorem hB_succ (k : ℕ) : hB (k + 1) = .inr .bpp := by rfl
@[simp] theorem hC_succ (k : ℕ) : hC (k + 1) = .inr .cpp := by rfl
@[simp] theorem hD_succ (k : ℕ) : hD (k + 1) = .inr .cp := by rfl
@[simp] theorem hE_succ (k : ℕ) : hE (k + 1) = .inr .bp := by rfl
@[simp] theorem hF_succ (k : ℕ) : hF (k + 1) = .inr .ap := by rfl
@[simp] theorem hG_succ (k : ℕ) : hG (k + 1) = .inl (hC k) := by rfl

/-- The 7-vertex model gadget graph on `{a, b, c, d, e, f, g}` (`0..6`) shown on the left of
Figure 3 (`\label{fig:expansionMoreComplicated}`, `revision.tex:278-302`). -/
@[expose] def hGadgetPairs : List (Fin 7 × Fin 7) :=
  [(2, 0), (0, 1), (1, 2), (5, 0), (6, 5), (6, 3), (3, 2), (1, 4), (3, 4)]

/-- Boolean adjacency predicate of the 7-vertex replacement gadget. -/
@[expose] def hGadgetAdj (i j : Fin 7) : Bool :=
  hGadgetPairs.any (fun p ↦ (i == p.1 && j == p.2) || (i == p.2 && j == p.1))

/-- Canonical 7-vertex replacement gadget graph (`0..6` = `a, b, c, d, e, f, g`). -/
def hGadgetGraph : SimpleGraph (Fin 7) where
  Adj i j := hGadgetAdj i j = true
  symm := ⟨by intro i j; revert i j; decide⟩
  loopless := ⟨by intro i; revert i; decide⟩

@[simp]
theorem hGadgetGraph_adj (i j : Fin 7) : hGadgetGraph.Adj i j ↔ hGadgetAdj i j = true := by rfl

/-- Decidability of adjacency in `hGadgetGraph`. -/
instance instDecidableRelHGadgetGraphAdj : DecidableRel hGadgetGraph.Adj :=
  fun i j ↦ decidable_of_iff (hGadgetAdj i j = true) (hGadgetGraph_adj i j).symm

/-- Map indexing the active 7-tuple `(a, b, c, d, e, f, g)` in `HVert k`. -/
@[expose] def hTupleMap (k : ℕ) : Fin 7 → HVert k
  | 0 => hA k | 1 => hB k | 2 => hC k | 3 => hD k | 4 => hE k | 5 => hF k | 6 => hG k

@[simp] theorem hTupleMap_zero (k : ℕ) : hTupleMap k 0 = hA k := rfl
@[simp] theorem hTupleMap_one (k : ℕ) : hTupleMap k 1 = hB k := rfl
@[simp] theorem hTupleMap_two (k : ℕ) : hTupleMap k 2 = hC k := rfl
@[simp] theorem hTupleMap_three (k : ℕ) : hTupleMap k 3 = hD k := rfl
@[simp] theorem hTupleMap_four (k : ℕ) : hTupleMap k 4 = hE k := rfl
@[simp] theorem hTupleMap_five (k : ℕ) : hTupleMap k 5 = hF k := rfl
@[simp] theorem hTupleMap_six (k : ℕ) : hTupleMap k 6 = hG k := rfl

/-- For every `k`, `hTupleMap k` embeds `Fin 7` into `HVert k` with induced subgraph isomorphic to
`hGadgetGraph` (`revision.tex:198`). -/
theorem hTupleMap_injective_and_adj :
    ∀ (k : ℕ), Function.Injective (hTupleMap k) ∧
      ∀ i j : Fin 7, (HGraph k).Adj (hTupleMap k i) (hTupleMap k j) ↔ hGadgetGraph.Adj i j
  | 0 => ⟨by intro i j; revert i j; decide,
          by intro i j; rw [hGraph_zero]; revert i j; decide⟩
  | k + 1 => by
    have hCB : hC k ≠ hB k := fun h ↦
      absurd ((hTupleMap_injective_and_adj k).1 (a₁ := 2) (a₂ := 1) h) (by decide)
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [HVert, hTupleMap] at hij ⊢
    · intro i j
      fin_cases i <;> fin_cases j <;> dsimp only [hTupleMap] <;>
        simp [hCrossProp, hExtInternalAdj, hGadgetAdj, hGadgetPairs, hCB]

/-- Embedding of the active 7-tuple `(a, b, c, d, e, f, g)` into `HVert k`. -/
def hTuple (k : ℕ) : Fin 7 ↪ HVert k :=
  ⟨hTupleMap k, (hTupleMap_injective_and_adj k).1⟩

/-- Graph isomorphism between `hGadgetGraph` and the subgraph of `HGraph k` induced by
`{a, b, c, d, e, f, g}` (`revision.tex:198`). -/
noncomputable def hGadgetIso (k : ℕ) :
    hGadgetGraph ≃g (HGraph k).induce (Set.range (hTuple k)) where
  toEquiv := Equiv.ofInjective (hTuple k) (hTuple k).injective
  map_rel_iff' {i j} := by
    change (HGraph k).Adj (hTupleMap k i) (hTupleMap k j) ↔ hGadgetGraph.Adj i j
    exact (hTupleMap_injective_and_adj k).2 i j

/-- Active vertices `hA k` and `hC k` are adjacent in `HGraph k` for every `k ≥ 0`. -/
theorem hGraph_adj_hA_hC (k : ℕ) : (HGraph k).Adj (hA k) (hC k) :=
  ((hTupleMap_injective_and_adj k).2 0 2).mpr (by decide)

/-- Active vertices `hB k` and `hC k` are adjacent in `HGraph k` for every `k ≥ 0`. -/
theorem hGraph_adj_hB_hC (k : ℕ) : (HGraph k).Adj (hB k) (hC k) :=
  ((hTupleMap_injective_and_adj k).2 1 2).mpr (by decide)

/-- Active vertices `hA k` and `hB k` are distinct in `HVert k`. -/
theorem hA_ne_hB (k : ℕ) : hA k ≠ hB k := fun h ↦
  absurd ((hTupleMap_injective_and_adj k).1 (a₁ := 0) (a₂ := 1) h) (by decide)

/-- Base graph `H0Graph` is cubic (`IsRegularOfDegree 3`). -/
theorem isRegularOfDegree_h0Graph : H0Graph.IsRegularOfDegree 3 := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  revert v
  decide

private lemma card_triple_of_ne {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

/-- Every graph `HGraph k` (`k ≥ 0`) is cubic (`IsRegularOfDegree 3`, `revision.tex:198`). -/
theorem isRegularOfDegree_hGraph : ∀ k : ℕ, (HGraph k).IsRegularOfDegree 3
  | 0 => by
    intro (v : HVert 0)
    rw [← card_neighborFinset_eq_degree]
    have hset : (HGraph 0).neighborFinset v = H0Graph.neighborFinset v := by
      ext (w : Fin 16); simp [mem_neighborFinset]
    rw [hset, card_neighborFinset_eq_degree]
    exact isRegularOfDegree_h0Graph v
  | k + 1 => by
    have ih := isRegularOfDegree_hGraph k
    have hAC := hGraph_adj_hA_hC k
    have hBC := hGraph_adj_hB_hC k
    have hAB_ne := hA_ne_hB k
    have hAC_ne : hA k ≠ hC k := hAC.ne
    have hBC_ne : hB k ≠ hC k := hBC.ne
    intro (u : HVert (k + 1))
    rw [← card_neighborFinset_eq_degree]
    rcases (u : HVert k ⊕ HExtVert) with x | y
    · by_cases hxA : x = hA k
      · subst hxA
        have hN : (HGraph (k + 1)).neighborFinset (Sum.inl (hA k) : HVert (k + 1)) =
            insert (Sum.inr .ap : HVert (k + 1))
              (((HGraph k).neighborFinset (hA k)).erase (hC k) |>.map
                ⟨Sum.inl, Sum.inl_injective⟩) := by
          ext (z : HVert (k + 1)); rcases (z : HVert k ⊕ HExtVert) with y | y
          · simp only [mem_neighborFinset, hGraph_succ_adj_inl_inl, Finset.mem_insert,
              reduceCtorEq, false_or, Finset.mem_map, Finset.mem_erase, Function.Embedding.coeFn_mk,
              Sum.inl.injEq, exists_eq_right, ne_eq, Sym2.eq_iff]
            tauto
          · simp [mem_neighborFinset, hCrossProp, hAB_ne, hAC_ne]
        rw [hN, Finset.card_insert_of_notMem (by simp), Finset.card_map,
          Finset.card_erase_of_mem (by simpa using hAC),
          card_neighborFinset_eq_degree, ih (hA k)]
      · by_cases hxB : x = hB k
        · subst hxB
          have hN : (HGraph (k + 1)).neighborFinset (Sum.inl (hB k) : HVert (k + 1)) =
              insert (Sum.inr .bp : HVert (k + 1))
                (((HGraph k).neighborFinset (hB k)).erase (hC k) |>.map
                  ⟨Sum.inl, Sum.inl_injective⟩) := by
            ext (z : HVert (k + 1)); rcases (z : HVert k ⊕ HExtVert) with y | y
            · simp only [mem_neighborFinset, hGraph_succ_adj_inl_inl, Finset.mem_insert,
                reduceCtorEq, false_or, Finset.mem_map, Finset.mem_erase,
                Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, ne_eq, Sym2.eq_iff]
              tauto
            · simp [mem_neighborFinset, hCrossProp, Ne.symm hAB_ne, hBC_ne]
          rw [hN, Finset.card_insert_of_notMem (by simp), Finset.card_map,
            Finset.card_erase_of_mem (by simpa using hBC),
            card_neighborFinset_eq_degree, ih (hB k)]
        · by_cases hxC : x = hC k
          · subst hxC
            have hN : (HGraph (k + 1)).neighborFinset (Sum.inl (hC k) : HVert (k + 1)) =
                insert (Sum.inr .ap : HVert (k + 1)) (insert (Sum.inr .cp : HVert (k + 1))
                  ((((HGraph k).neighborFinset (hC k)).erase (hA k) |>.erase (hB k)).map
                    ⟨Sum.inl, Sum.inl_injective⟩)) := by
              ext (z : HVert (k + 1)); rcases (z : HVert k ⊕ HExtVert) with y | y
              · simp only [mem_neighborFinset, hGraph_succ_adj_inl_inl, Finset.mem_insert,
                  reduceCtorEq, false_or, Finset.mem_map, Finset.mem_erase,
                  Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, ne_eq, Sym2.eq_iff]
                tauto
              · simp only [mem_neighborFinset, hGraph_succ_adj_inl_inr, hCrossProp,
                  Ne.symm hAC_ne, Ne.symm hBC_ne, true_and, false_and, or_false, false_or,
                  Finset.mem_insert, Sum.inr.injEq, Finset.mem_map, Function.Embedding.coeFn_mk,
                  reduceCtorEq, and_false, exists_false]
            rw [hN, Finset.card_insert_of_notMem (by simp),
              Finset.card_insert_of_notMem (by simp), Finset.card_map,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hAB_ne,
                by simpa using hBC.symm⟩),
              Finset.card_erase_of_mem (by simpa using hAC.symm),
              card_neighborFinset_eq_degree, ih (hC k)]
          · have hN : (HGraph (k + 1)).neighborFinset (Sum.inl x : HVert (k + 1)) =
                ((HGraph k).neighborFinset x).map ⟨Sum.inl, Sum.inl_injective⟩ := by
              ext (z : HVert (k + 1)); rcases (z : HVert k ⊕ HExtVert) with y | y
              · simp only [mem_neighborFinset, hGraph_succ_adj_inl_inl, Finset.mem_map,
                  Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, ne_eq, Sym2.eq_iff]
                tauto
              · simp [mem_neighborFinset, hCrossProp, hxA, hxB, hxC]
            rw [hN, Finset.card_map, card_neighborFinset_eq_degree, ih x]
    · let nbr : HExtVert → Finset (HVert (k + 1))
        | .ap => {Sum.inl (hA k), Sum.inl (hC k), Sum.inr .app}
        | .app => {Sum.inr .ap, Sum.inr .bpp, Sum.inr .cpp}
        | .bp => {Sum.inl (hB k), Sum.inr .bpp, Sum.inr .cp}
        | .bpp => {Sum.inr .app, Sum.inr .bp, Sum.inr .cpp}
        | .cp => {Sum.inl (hC k), Sum.inr .bp, Sum.inr .cpp}
        | .cpp => {Sum.inr .app, Sum.inr .bpp, Sum.inr .cp}
      have hN : (HGraph (k + 1)).neighborFinset (Sum.inr y : HVert (k + 1)) = nbr y := by
        ext (z : HVert (k + 1))
        rw [mem_neighborFinset]
        rcases (z : HVert k ⊕ HExtVert) with x | w <;> cases y <;>
          [simp [nbr, hCrossProp]; simp [nbr, hCrossProp]; simp [nbr, hCrossProp];
           simp [nbr, hCrossProp]; simp [nbr, hCrossProp]; simp [nbr, hCrossProp];
           (cases w <;> simp [nbr, hExtInternalAdj]);
           (cases w <;> simp [nbr, hExtInternalAdj]);
           (cases w <;> simp [nbr, hExtInternalAdj]);
           (cases w <;> simp [nbr, hExtInternalAdj]);
           (cases w <;> simp [nbr, hExtInternalAdj]);
           (cases w <;> simp [nbr, hExtInternalAdj])]
      rw [hN]
      cases y
      · exact card_triple_of_ne (by simp [hAC_ne]) (by simp) (by simp)
      · exact card_triple_of_ne (by simp) (by simp) (by simp)
      · exact card_triple_of_ne (by simp) (by simp) (by simp)
      · exact card_triple_of_ne (by simp) (by simp) (by simp)
      · exact card_triple_of_ne (by simp) (by simp) (by simp)
      · exact card_triple_of_ne (by simp) (by simp) (by simp)

private lemma adj_iff_of_degree_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x u v w : V}
    (hdeg : G.degree x = 3) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : G.Adj x u) (hv : G.Adj x v) (hw : G.Adj x w) :
    ∀ y : V, G.Adj x y ↔ y = u ∨ y = v ∨ y = w := by
  classical
  have hsub : ({u, v, w} : Finset V) ⊆ G.neighborFinset x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [mem_neighborFinset]
    rcases hz with rfl | rfl | rfl <;> assumption
  have heq : G.neighborFinset x = {u, v, w} :=
    (Finset.eq_of_subset_of_card_le hsub
      (by rw [card_neighborFinset_eq_degree, hdeg, card_triple_of_ne huv huw hvw])).symm
  intro y
  rw [← mem_neighborFinset, heq]
  simp

/-- Active vertices `hA k` and `hB k` are adjacent in `HGraph k`. -/
theorem hGraph_adj_hA_hB (k : ℕ) : (HGraph k).Adj (hA k) (hB k) :=
  ((hTupleMap_injective_and_adj k).2 0 1).mpr (by decide)

/-- Active vertices `hA k` and `hF k` are adjacent in `HGraph k`. -/
theorem hGraph_adj_hA_hF (k : ℕ) : (HGraph k).Adj (hA k) (hF k) :=
  ((hTupleMap_injective_and_adj k).2 0 5).mpr (by decide)

/-- Active vertices `hB k` and `hE k` are adjacent in `HGraph k`. -/
theorem hGraph_adj_hB_hE (k : ℕ) : (HGraph k).Adj (hB k) (hE k) :=
  ((hTupleMap_injective_and_adj k).2 1 4).mpr (by decide)

/-- Active vertices `hC k` and `hD k` are adjacent in `HGraph k`. -/
theorem hGraph_adj_hC_hD (k : ℕ) : (HGraph k).Adj (hC k) (hD k) :=
  ((hTupleMap_injective_and_adj k).2 2 3).mpr (by decide)

/-- Active vertices `hD k` and `hE k` are adjacent in `HGraph k`. -/
theorem hGraph_adj_hD_hE (k : ℕ) : (HGraph k).Adj (hD k) (hE k) :=
  ((hTupleMap_injective_and_adj k).2 3 4).mpr (by decide)

/-- Active vertices `hD k` and `hG k` are adjacent in `HGraph k`. -/
theorem hGraph_adj_hD_hG (k : ℕ) : (HGraph k).Adj (hD k) (hG k) :=
  ((hTupleMap_injective_and_adj k).2 3 6).mpr (by decide)

/-- Active vertices `hF k` and `hG k` are adjacent in `HGraph k`. -/
theorem hGraph_adj_hF_hG (k : ℕ) : (HGraph k).Adj (hF k) (hG k) :=
  ((hTupleMap_injective_and_adj k).2 5 6).mpr (by decide)

/-- Active vertices `hD k` and `hF k` are non-adjacent in `HGraph k` for every `k ≥ 0`. -/
theorem not_hGraph_adj_hD_hF (k : ℕ) : ¬ (HGraph k).Adj (hD k) (hF k) :=
  fun h ↦ absurd (((hTupleMap_injective_and_adj k).2 3 5).mp h) (by decide)

/-- Active vertices `hG k` and `hA k` are non-adjacent in `HGraph k` for every `k ≥ 0`. -/
theorem not_hGraph_adj_hG_hA (k : ℕ) : ¬ (HGraph k).Adj (hG k) (hA k) :=
  fun h ↦ absurd (((hTupleMap_injective_and_adj k).2 6 0).mp h) (by decide)

/-- Exact neighborhood of `hA k` in `HGraph k`: `{hB k, hC k, hF k}`. -/
theorem hGraph_adj_hA_iff (k : ℕ) (y : HVert k) :
    (HGraph k).Adj (hA k) y ↔ y = hB k ∨ y = hC k ∨ y = hF k :=
  adj_iff_of_degree_three (isRegularOfDegree_hGraph k (hA k))
    ((hTuple k).injective.ne (a₁ := 1) (a₂ := 2) (by decide))
    ((hTuple k).injective.ne (a₁ := 1) (a₂ := 5) (by decide))
    ((hTuple k).injective.ne (a₁ := 2) (a₂ := 5) (by decide))
    (hGraph_adj_hA_hB k) (hGraph_adj_hA_hC k) (hGraph_adj_hA_hF k) y

/-- Exact neighborhood of `hB k` in `HGraph k`: `{hA k, hC k, hE k}`. -/
theorem hGraph_adj_hB_iff (k : ℕ) (y : HVert k) :
    (HGraph k).Adj (hB k) y ↔ y = hA k ∨ y = hC k ∨ y = hE k :=
  adj_iff_of_degree_three (isRegularOfDegree_hGraph k (hB k))
    ((hTuple k).injective.ne (a₁ := 0) (a₂ := 2) (by decide))
    ((hTuple k).injective.ne (a₁ := 0) (a₂ := 4) (by decide))
    ((hTuple k).injective.ne (a₁ := 2) (a₂ := 4) (by decide))
    (hGraph_adj_hA_hB k).symm (hGraph_adj_hB_hC k) (hGraph_adj_hB_hE k) y

/-- Exact neighborhood of `hC k` in `HGraph k`: `{hA k, hB k, hD k}`. -/
theorem hGraph_adj_hC_iff (k : ℕ) (y : HVert k) :
    (HGraph k).Adj (hC k) y ↔ y = hA k ∨ y = hB k ∨ y = hD k :=
  adj_iff_of_degree_three (isRegularOfDegree_hGraph k (hC k))
    ((hTuple k).injective.ne (a₁ := 0) (a₂ := 1) (by decide))
    ((hTuple k).injective.ne (a₁ := 0) (a₂ := 3) (by decide))
    ((hTuple k).injective.ne (a₁ := 1) (a₂ := 3) (by decide))
    (hGraph_adj_hA_hC k).symm (hGraph_adj_hB_hC k).symm (hGraph_adj_hC_hD k) y

/-- Exact neighborhood of `hD k` in `HGraph k`: `{hC k, hE k, hG k}`. -/
theorem hGraph_adj_hD_iff (k : ℕ) (y : HVert k) :
    (HGraph k).Adj (hD k) y ↔ y = hC k ∨ y = hE k ∨ y = hG k :=
  adj_iff_of_degree_three (isRegularOfDegree_hGraph k (hD k))
    ((hTuple k).injective.ne (a₁ := 2) (a₂ := 4) (by decide))
    ((hTuple k).injective.ne (a₁ := 2) (a₂ := 6) (by decide))
    ((hTuple k).injective.ne (a₁ := 4) (a₂ := 6) (by decide))
    (hGraph_adj_hC_hD k).symm (hGraph_adj_hD_hE k) (hGraph_adj_hD_hG k) y

/-! ### 2. Gadget $G_A$ and Porous-Spectrum Cubic Family $F_k$ -/

/-- Edge list of the 6-vertex gadget $G_A$ (`\label{fig:gadget}`, `revision.tex:606-621`), where
`0..5 : Fin 6` correspond to printed labels `1..6`. -/
@[expose] def gadgetGAPairs : List (Fin 6 × Fin 6) :=
  [(3, 4), (4, 5), (5, 2), (2, 1), (1, 0), (3, 1), (0, 4)]

/-- Boolean adjacency predicate of the 6-vertex gadget $G_A$. -/
@[expose] def gadgetGAAdj (p q : Fin 6) : Bool :=
  gadgetGAPairs.any (fun e ↦ (p == e.1 && q == e.2) || (p == e.2 && q == e.1))

/-- The 6-vertex gadget graph $G_A$ of Figure 4. -/
def gadgetGA : SimpleGraph (Fin 6) where
  Adj p q := gadgetGAAdj p q = true
  symm := ⟨by intro p q; revert p q; decide⟩
  loopless := ⟨by intro p; revert p; decide⟩

@[simp]
theorem gadgetGA_adj (p q : Fin 6) : gadgetGA.Adj p q ↔ gadgetGAAdj p q = true := by rfl

/-- Decidability of adjacency in `gadgetGA`. -/
instance instDecidableRelGadgetGAAdj : DecidableRel gadgetGA.Adj :=
  fun p q ↦ decidable_of_iff (gadgetGAAdj p q = true) (gadgetGA_adj p q).symm

/-- Cyclic successor `i ↦ (i + 1) mod k` on `Fin k` (`revision.tex:600`). -/
@[expose] def fNext (k : ℕ) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 i)⟩

/-- Cyclic predecessor `i ↦ (i + k - 1) mod k` on `Fin k`. -/
@[expose] def fPrev (k : ℕ) (i : Fin k) : Fin k :=
  ⟨(i.val + k - 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 i)⟩

@[simp]
theorem fNext_fPrev (k : ℕ) (i : Fin k) : fNext k (fPrev k i) = i := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 i
  ext
  simp only [fNext, fPrev]
  have h1 : i.val + k - 1 + 1 = i.val + k := by omega
  calc
    ((i.val + k - 1) % k + 1) % k = (i.val + k - 1 + 1) % k := Nat.mod_add_mod _ _ _
    _ = (i.val + k) % k := by rw [h1]
    _ = i.val % k := Nat.add_mod_right _ _
    _ = i.val := Nat.mod_eq_of_lt i.isLt

@[simp]
theorem fPrev_fNext (k : ℕ) (i : Fin k) : fPrev k (fNext k i) = i := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 i
  ext
  simp only [fNext, fPrev]
  by_cases hlast : i.val + 1 = k
  · simp [hlast, Nat.mod_self, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
    omega
  · have hlt : i.val + 1 < k := by have := i.isLt; omega
    rw [Nat.mod_eq_of_lt hlt]
    have h2 : i.val + 1 + k - 1 = i.val + k := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Equivalence `fNextEquiv k : Fin k ≃ Fin k` given by cyclic shift `+ 1 mod k`. -/
@[expose] def fNextEquiv (k : ℕ) : Fin k ≃ Fin k where
  toFun := fNext k
  invFun := fPrev k
  left_inv := fPrev_fNext k
  right_inv := fNext_fPrev k

@[simp]
theorem val_fNext (k : ℕ) (i : Fin k) : (fNext k i).val = (i.val + 1) % k := by rfl

@[simp]
theorem val_fPrev (k : ℕ) (i : Fin k) : (fPrev k i).val = (i.val + k - 1) % k := by rfl

/-- `fNext k` is injective on `Fin k`. -/
theorem fNext_injective (k : ℕ) : Function.Injective (fNext k) := (fNextEquiv k).injective

/-- `fPrev k` is injective on `Fin k`. -/
theorem fPrev_injective (k : ℕ) : Function.Injective (fPrev k) := (fNextEquiv k).symm.injective

/-- Rewriting `i = fNext k j` via `fPrev k`. -/
theorem eq_fNext_iff (k : ℕ) (i j : Fin k) : i = fNext k j ↔ j = fPrev k i :=
  ⟨fun h ↦ by simpa only [fPrev_fNext] using (congrArg (fPrev k) h).symm,
   fun h ↦ by subst h; exact (fNext_fPrev k i).symm⟩

/-- For `2 ≤ k`, `fNext k i` is distinct from `i`. -/
theorem fNext_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : fNext k i ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  simp only [val_fNext] at hval
  by_cases hlast : i.val + 1 = k
  · rw [hlast, Nat.mod_self] at hval
    omega
  · rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)] at hval
    omega

/-- Directed inter-gadget link predicate `(i, 2) → (fNext k i, 0)` and `(i, 5) → (fNext k i, 3)`
corresponding to $v_{i,3} v_{i+1,1}$ and $v_{i,6} v_{i+1,4}$ (`revision.tex:600`). -/
@[expose] def fInterDir (k : ℕ) (u v : Fin k × Fin 6) : Prop :=
  v.1 = fNext k u.1 ∧ ((u.2 = 2 ∧ v.2 = 0) ∨ (u.2 = 5 ∧ v.2 = 3))

@[simp]
theorem fInterDir_iff (k : ℕ) (u v : Fin k × Fin 6) :
    fInterDir k u v ↔ v.1 = fNext k u.1 ∧ ((u.2 = 2 ∧ v.2 = 0) ∨ (u.2 = 5 ∧ v.2 = 3)) := by rfl

/-- Decidability of `fInterDir k u v`. -/
instance instDecidableFInterDir (k : ℕ) (u v : Fin k × Fin 6) : Decidable (fInterDir k u v) := by
  unfold fInterDir; infer_instance

/-- Adjacency relation of `FGraph k`. -/
@[expose] def fAdjProp (k : ℕ) (u v : Fin k × Fin 6) : Prop :=
  (u.1 = v.1 ∧ gadgetGA.Adj u.2 v.2) ∨ fInterDir k u v ∨ fInterDir k v u

/-- The graph family $F_k$ on `Fin k × Fin 6` (`6 * k` vertices) constructed from `k` copies of
`gadgetGA` linked cyclically by `fInterDir` (`revision.tex:600-627`). -/
def FGraph (k : ℕ) : SimpleGraph (Fin k × Fin 6) where
  Adj := fAdjProp k
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨h1, h2⟩ | h | h
    · exact .inl ⟨h1.symm, h2.symm⟩
    · exact .inr (.inr h)
    · exact .inr (.inl h)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
    · exact gadgetGA.loopless.irrefl u.2 h2
    · rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> exact absurd (h3.symm.trans h4) (by decide)
    · rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> exact absurd (h3.symm.trans h4) (by decide)⟩

@[simp]
theorem fGraph_adj (k : ℕ) (u v : Fin k × Fin 6) :
    (FGraph k).Adj u v ↔
      (u.1 = v.1 ∧ gadgetGA.Adj u.2 v.2) ∨ fInterDir k u v ∨ fInterDir k v u := by rfl

/-- Decidability of adjacency in `FGraph k`. -/
instance instDecidableRelFGraphAdj (k : ℕ) : DecidableRel (FGraph k).Adj :=
  fun u v ↦ decidable_of_iff _ (fGraph_adj k u v).symm

/-- Involution on `Fin 6` swapping top and bottom rows `(0 ↔ 3, 1 ↔ 4, 2 ↔ 5)` in `gadgetGA`. -/
@[expose] def gaRowSwap : Fin 6 ≃ Fin 6 where
  toFun | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2
  invFun | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2
  left_inv j := by fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

@[simp] theorem gaRowSwap_zero : gaRowSwap 0 = 3 := by rfl
@[simp] theorem gaRowSwap_one : gaRowSwap 1 = 4 := by rfl
@[simp] theorem gaRowSwap_two : gaRowSwap 2 = 5 := by rfl
@[simp] theorem gaRowSwap_three : gaRowSwap 3 = 0 := by rfl
@[simp] theorem gaRowSwap_four : gaRowSwap 4 = 1 := by rfl
@[simp] theorem gaRowSwap_five : gaRowSwap 5 = 2 := by rfl
@[simp] theorem gaRowSwap_symm : gaRowSwap.symm = gaRowSwap := by rfl

@[simp]
theorem gaRowSwap_apply_gaRowSwap (j : Fin 6) : gaRowSwap (gaRowSwap j) = j :=
  gaRowSwap.left_inv j

/-- Row-swap automorphism of `FGraph k` exchanging `(i, 0..2)` with `(i, 3..5)`. -/
def fRowSwapIso (k : ℕ) : FGraph k ≃g FGraph k where
  toEquiv := Equiv.prodCongr (Equiv.refl (Fin k)) gaRowSwap
  map_rel_iff' {u v} := by
    rcases u with ⟨i₁, j₁⟩
    rcases v with ⟨i₂, j₂⟩
    fin_cases j₁ <;> fin_cases j₂ <;>
      dsimp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id, gaRowSwap,
        Equiv.coe_fn_mk] <;>
      simp [fGraph_adj, fInterDir, gadgetGAAdj, gadgetGAPairs]

@[simp]
theorem fRowSwapIso_apply (k : ℕ) (i : Fin k) (j : Fin 6) :
    fRowSwapIso k (i, j) = (i, gaRowSwap j) := by rfl

@[simp]
theorem fRowSwapIso_symm_apply (k : ℕ) (i : Fin k) (j : Fin 6) :
    (fRowSwapIso k).symm (i, j) = (i, gaRowSwap j) := by rfl

/-- Cyclic gadget-shift automorphism `(i, j) ↦ (fNext k i, j)` of `FGraph k`. -/
def fShiftIso (k : ℕ) : FGraph k ≃g FGraph k where
  toEquiv := Equiv.prodCongr (fNextEquiv k) (Equiv.refl (Fin 6))
  map_rel_iff' {u v} := by
    rcases u with ⟨i₁, j₁⟩
    rcases v with ⟨i₂, j₂⟩
    have hinj : ∀ a b : Fin k, fNext k a = fNext k b ↔ a = b := fun a b ↦
      (fNextEquiv k).injective.eq_iff
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id, fNextEquiv,
      Equiv.coe_fn_mk, fGraph_adj, fInterDir, hinj]

@[simp]
theorem fShiftIso_apply (k : ℕ) (i : Fin k) (j : Fin 6) :
    fShiftIso k (i, j) = (fNext k i, j) := by rfl

@[simp]
theorem fShiftIso_symm_apply (k : ℕ) (i : Fin k) (j : Fin 6) :
    (fShiftIso k).symm (i, j) = (fPrev k i, j) := by rfl

/-- Exact neighborhood table of `(i, j)` in `FGraph k` for `j : Fin 6`. -/
@[expose] def fVertNeighbors (k : ℕ) (i : Fin k) : Fin 6 → Finset (Fin k × Fin 6)
  | 0 => {(i, 1), (i, 4), (fPrev k i, 2)}
  | 1 => {(i, 0), (i, 2), (i, 3)}
  | 2 => {(i, 1), (i, 5), (fNext k i, 0)}
  | 3 => {(i, 1), (i, 4), (fPrev k i, 5)}
  | 4 => {(i, 0), (i, 3), (i, 5)}
  | 5 => {(i, 2), (i, 4), (fNext k i, 3)}

/-- The neighbor finset of `(i, j)` in `FGraph k` is `fVertNeighbors k i j`. -/
theorem neighborFinset_fGraph (k : ℕ) (i : Fin k) (j : Fin 6) :
    (FGraph k).neighborFinset (i, j) = fVertNeighbors k i j := by
  ext ⟨i', j'⟩
  fin_cases j <;> fin_cases j' <;> dsimp only [fVertNeighbors] <;>
    simp [mem_neighborFinset, gadgetGAAdj, gadgetGAPairs, eq_fNext_iff] <;> tauto

/-- For every `k : ℕ`, `FGraph k` is cubic (`IsRegularOfDegree 3`, `revision.tex:2147`). -/
theorem isRegularOfDegree_fGraph (k : ℕ) : (FGraph k).IsRegularOfDegree 3 := by
  rintro ⟨i, j⟩
  rw [← card_neighborFinset_eq_degree, neighborFinset_fGraph]
  fin_cases j <;> dsimp only [fVertNeighbors] <;>
    exact card_triple_of_ne (by simp) (by simp) (by simp)

end Papers.arxiv_2506_09667
