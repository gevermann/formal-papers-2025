module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Barré, Mikaël Pichot, "On the
   classification of CW complexes with prescribed links", arXiv:2502.16308,
   https://arxiv.org/abs/2502.16308v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2502_16308.LinkComplex

import Mathlib.Tactic.FinCases

/-!
# The Möbius–Kantor Graph, its $96$ Automorphisms, Pair Orbits, and Möbius–Kantor Complexes

This module constructs the Möbius–Kantor graph and its symmetry group in Lean with standard
axioms, supporting the classification of single-vertex Möbius–Kantor complexes in
`arXiv:2502.16308`:

1. **Models and graph invariants**:
   The generalized Petersen model `moebiusKantorGraph` ($\mathrm{GP}(8, 3)$) and the cyclic
   $0\ldots 15$ $\mathrm{LCF}\ [5, -5]^8$ model `moebiusKantorCyclicGraph` used in the paper's
   tables, connected by the explicit graph isomorphism `moebiusKantorCyclicIso`; connectedness,
   cubic regularity, $24$ edges, girth $6$, and diameter $4$.
2. **Automorphism group of order $96$, $2$-arc-transitivity, and $5$ pair orbits**:
   Explicit enumeration of all $96$ automorphisms (`mkAutOfIdx`, `mkAutEquiv`), $2$-arc rigidity
   (`eq_refl_of_fix_012_mk`) and simple $2$-arc-transitivity (`mkAutTwoArcEquiv`,
   `existsUnique_aut_of_twoArc_mk`), and the classification of distinct vertex pairs into $5$
   automorphism orbits (`mkPairOrbitId`, `mkPairOrbit_rep`, `mkPairOrbitId_map`).
3. **Möbius–Kantor complexes and single-vertex cardinalities**:
   The predicate `IsMoebiusKantorComplex` and its single-vertex cardinalities ($16$ darts, $8$
   geometric edges, $8$ triangular faces, Euler characteristic $1$).

## Main declarations

- `moebiusKantorGraph`, `moebiusKantorCyclicGraph`, `moebiusKantorCyclicIso`,
  `egirth_moebiusKantorCyclicGraph`, `diam_moebiusKantorCyclicGraph`, `MKTwoArc`, `mkAutOfIdx`,
  `mkAutEquiv`, `mkAutTwoArcEquiv`, `mkPairOrbitId`, `mkPairOrbit_rep`, `mkPairOrbitId_map`,
  `IsMoebiusKantorComplex`.

## Source correspondence

Corresponds to the introductory definition of Möbius–Kantor complexes (§0, p. 1) and the cyclic
$0\ldots 15$ numbering and link-automorphism symmetry action in §2 of
`arXiv:2502.16308v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_16308

universe u₁ v₁ w₁ u₂ v₂ w₂

section MoebiusKantorGraph

/-- The **Möbius–Kantor graph** modeled as the generalized Petersen graph $\mathrm{GP}(8, 3)$ on
`ZMod 8 ⊕ ZMod 8`. -/
def moebiusKantorGraph : SimpleGraph (ZMod 8 ⊕ ZMod 8) :=
  SimpleGraph.generalizedPetersenGraph 8 3

/-- Decidability of adjacency in `moebiusKantorGraph`. -/
instance instDecidableRelMoebiusKantorGraphAdj : DecidableRel moebiusKantorGraph.Adj :=
  SimpleGraph.instDecidableRelGeneralizedPetersenGraphAdj 8 3

/-- `moebiusKantorGraph` is connected. -/
theorem connected_moebiusKantorGraph : moebiusKantorGraph.Connected :=
  SimpleGraph.connected_generalizedPetersenGraph (by decide)

/-- `moebiusKantorGraph` is cubic ($3$-regular). -/
theorem isRegularOfDegree_moebiusKantorGraph : moebiusKantorGraph.IsRegularOfDegree 3 :=
  SimpleGraph.isRegularOfDegree_generalizedPetersenGraph (by decide) (by decide) (by decide)

/-- Cyclic $0\ldots 15$ $\mathrm{LCF}\ [5, -5]^8$ model of the Möbius–Kantor graph on `Fin 16`,
matching the vertex numbering used in the wired-complex tables. -/
def moebiusKantorCyclicGraph : SimpleGraph (Fin 16) where
  Adj u v :=
    (v.val + 16 - u.val) % 16 = 1 ∨ (u.val + 16 - v.val) % 16 = 1 ∨
      (u.val % 2 = 0 ∧ v.val = (u.val + 5) % 16) ∨
      (v.val % 2 = 0 ∧ u.val = (v.val + 5) % 16)
  symm := ⟨fun {u v} h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by omega⟩

/-- Explicit adjacency formula for `moebiusKantorCyclicGraph`. -/
theorem moebiusKantorCyclicGraph_adj_iff (u v : Fin 16) :
    moebiusKantorCyclicGraph.Adj u v ↔
      (v.val + 16 - u.val) % 16 = 1 ∨ (u.val + 16 - v.val) % 16 = 1 ∨
        (u.val % 2 = 0 ∧ v.val = (u.val + 5) % 16) ∨
        (v.val % 2 = 0 ∧ u.val = (v.val + 5) % 16) := Iff.rfl

/-- Decidability of adjacency in `moebiusKantorCyclicGraph`. -/
instance instDecidableRelMoebiusKantorCyclicGraphAdj :
    DecidableRel moebiusKantorCyclicGraph.Adj := fun u v ↦
  decidable_of_iff _ (moebiusKantorCyclicGraph_adj_iff u v).symm

/-- Explicit vertex map sending `k : Fin 16` (`q := k / 8`, `r := k % 8`) to `ZMod 8 ⊕ ZMod 8`
identifying `moebiusKantorCyclicGraph` with `moebiusKantorGraph`. -/
def moebiusKantorCyclicToGP (k : Fin 16) : ZMod 8 ⊕ ZMod 8 :=
  let q : ZMod 8 := ((k.val / 8 : ℕ) : ZMod 8)
  match k.val % 8 with
  | 0 => .inl (4 * q + 0)
  | 1 => .inl (4 * q + 1)
  | 2 => .inl (4 * q + 2)
  | 3 => .inr (4 * q + 2)
  | 4 => .inr (4 * q + 5)
  | 5 => .inr (4 * q + 0)
  | 6 => .inr (4 * q + 3)
  | _ => .inl (4 * q + 3)

/-- Explicit inverse of `moebiusKantorCyclicToGP`. -/
def moebiusKantorGPToCyclic : ZMod 8 ⊕ ZMod 8 → Fin 16
  | .inl i => ![0, 1, 2, 7, 8, 9, 10, 15] ⟨i.val, i.val_lt⟩
  | .inr i => ![5, 12, 3, 6, 13, 4, 11, 14] ⟨i.val, i.val_lt⟩

/-- Explicit graph isomorphism `moebiusKantorCyclicGraph ≃g moebiusKantorGraph`. -/
def moebiusKantorCyclicIso : moebiusKantorCyclicGraph ≃g moebiusKantorGraph where
  toFun := moebiusKantorCyclicToGP
  invFun := moebiusKantorGPToCyclic
  left_inv := by decide
  right_inv x := by rcases x with i | i <;> revert i <;> decide
  map_rel_iff' := by intro u v; fin_cases u <;> revert v <;> decide

/-- `moebiusKantorCyclicGraph` is connected. -/
theorem connected_moebiusKantorCyclicGraph : moebiusKantorCyclicGraph.Connected :=
  moebiusKantorCyclicIso.symm.connected_iff.mp connected_moebiusKantorGraph

/-- `moebiusKantorCyclicGraph` is cubic ($3$-regular). -/
theorem isRegularOfDegree_moebiusKantorCyclicGraph :
    moebiusKantorCyclicGraph.IsRegularOfDegree 3 := by
  intro v; fin_cases v <;> decide

/-- `moebiusKantorCyclicGraph` has exactly $24$ undirected edges. -/
theorem card_edgeSet_moebiusKantorCyclicGraph :
    Fintype.card moebiusKantorCyclicGraph.edgeSet = 24 := by
  have hsum := moebiusKantorCyclicGraph.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin 16, moebiusKantorCyclicGraph.degree v = 48 := by
    simp [isRegularOfDegree_moebiusKantorCyclicGraph.degree_eq]
  rw [hdeg, ← Fintype.card_coe] at hsum
  have hcard : Fintype.card moebiusKantorCyclicGraph.edgeFinset =
      Fintype.card moebiusKantorCyclicGraph.edgeSet :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ SimpleGraph.mem_edgeFinset)
  omega

/-- `moebiusKantorGraph` has exactly $24$ undirected edges. -/
theorem card_edgeSet_moebiusKantorGraph : Fintype.card moebiusKantorGraph.edgeSet = 24 := by
  rw [← card_edgeSet_moebiusKantorCyclicGraph]
  exact Fintype.card_congr moebiusKantorCyclicIso.symm.mapEdgeSet

private lemma adj_parity_moebiusKantorCyclicGraph {u v : Fin 16}
    (h : moebiusKantorCyclicGraph.Adj u v) : (u.val + v.val) % 2 = 1 := by
  revert h; fin_cases u <;> revert v <;> decide

private lemma walk_parity_moebiusKantorCyclicGraph {u v : Fin 16}
    (w : moebiusKantorCyclicGraph.Walk u v) : (u.val + v.val + w.length) % 2 = 0 := by
  induction w with
  | nil => simp; omega
  | @cons a b c h p ih =>
      have hp := adj_parity_moebiusKantorCyclicGraph h
      simp only [SimpleGraph.Walk.length_cons]
      omega

private lemma card_commonNeighbors_le_one_mk {u v : Fin 16} (huv : u ≠ v) :
    (Finset.univ.filter fun x : Fin 16 ↦
      moebiusKantorCyclicGraph.Adj u x ∧ moebiusKantorCyclicGraph.Adj v x).card ≤ 1 := by
  revert huv; fin_cases u <;> revert v <;> decide

private lemma eq_of_common_neighbor_mk {u v x y : Fin 16} (huv : u ≠ v)
    (hux : moebiusKantorCyclicGraph.Adj u x) (hvx : moebiusKantorCyclicGraph.Adj v x)
    (huy : moebiusKantorCyclicGraph.Adj u y) (hvy : moebiusKantorCyclicGraph.Adj v y) :
    x = y :=
  Finset.card_le_one.mp (card_commonNeighbors_le_one_mk huv) x
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux, hvx⟩) y
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy, hvy⟩)

/-- The extended girth of `moebiusKantorCyclicGraph` is $6$. -/
theorem egirth_moebiusKantorCyclicGraph : moebiusKantorCyclicGraph.egirth = 6 := by
  refine le_antisymm ?_ (SimpleGraph.le_egirth.mpr fun a w hw ↦ ?_)
  · let w₆ : moebiusKantorCyclicGraph.Walk 0 0 :=
      .cons (by decide : moebiusKantorCyclicGraph.Adj 0 1) <|
      .cons (by decide : moebiusKantorCyclicGraph.Adj 1 2) <|
      .cons (by decide : moebiusKantorCyclicGraph.Adj 2 3) <|
      .cons (by decide : moebiusKantorCyclicGraph.Adj 3 14) <|
      .cons (by decide : moebiusKantorCyclicGraph.Adj 14 15) <|
      .cons (by decide : moebiusKantorCyclicGraph.Adj 15 0) .nil
    have hcyc : w₆.IsCycle :=
      { ne_nil := by simp [w₆], support_nodup := by decide, edges_nodup := by decide }
    exact hcyc.egirth_le_length
  · have h3 : 3 ≤ w.length := hw.three_le_length
    have heven : w.length % 2 = 0 := by
      have hp := walk_parity_moebiusKantorCyclicGraph w; omega
    by_cases h6 : 6 ≤ w.length
    · exact_mod_cast h6
    · have h4 : w.length = 4 := by omega
      cases w with
      | nil => simp at h4
      | cons h₁ w₁ =>
          cases w₁ with
          | nil => simp at h4
          | cons h₂ w₂ =>
              cases w₂ with
              | nil => simp at h4
              | cons h₃ w₃ =>
                  cases w₃ with
                  | nil => simp at h4
                  | cons h₄ w₄ =>
                      cases w₄ with
                      | nil =>
                          rename_i b c d
                          have hnodup : [b, c, d, a].Nodup := hw.support_nodup
                          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
                            or_false] at hnodup
                          have hac : a ≠ c := fun h ↦ hnodup.2.1 (Or.inr h.symm)
                          have hbd : b ≠ d := fun h ↦ hnodup.1 (Or.inr (Or.inl h))
                          exact absurd (eq_of_common_neighbor_mk hac h₁ h₂.symm h₄.symm h₃) hbd
                      | cons _ _ => simp at h4

/-- The girth of `moebiusKantorCyclicGraph` is $6$. -/
theorem girth_moebiusKantorCyclicGraph : moebiusKantorCyclicGraph.girth = 6 := by
  rw [SimpleGraph.girth, egirth_moebiusKantorCyclicGraph]; rfl

/-- The extended girth of `moebiusKantorGraph` is $6$. -/
theorem egirth_moebiusKantorGraph : moebiusKantorGraph.egirth = 6 := by
  rw [← moebiusKantorCyclicIso.egirth_eq, egirth_moebiusKantorCyclicGraph]

/-- The girth of `moebiusKantorGraph` is $6$. -/
theorem girth_moebiusKantorGraph : moebiusKantorGraph.girth = 6 := by
  rw [← moebiusKantorCyclicIso.girth_eq, girth_moebiusKantorCyclicGraph]

/-! #### Explicit $96$-element automorphism group, $2$-arc-transitivity, and diameter -/

/-- Ordered $2$-arcs `(u, v, w)` in `moebiusKantorCyclicGraph` (`u ~ v ~ w` with `u ≠ w`). -/
def MKTwoArc : Type :=
  {t : Fin 16 × Fin 16 × Fin 16 //
    moebiusKantorCyclicGraph.Adj t.1 t.2.1 ∧
      moebiusKantorCyclicGraph.Adj t.2.1 t.2.2 ∧ t.1 ≠ t.2.2}

/-- Finite type instance on `MKTwoArc`. -/
instance instFintypeMKTwoArc : Fintype MKTwoArc :=
  inferInstanceAs (Fintype {t : Fin 16 × Fin 16 × Fin 16 //
    moebiusKantorCyclicGraph.Adj t.1 t.2.1 ∧
      moebiusKantorCyclicGraph.Adj t.2.1 t.2.2 ∧ t.1 ≠ t.2.2})

/-- `moebiusKantorCyclicGraph` has exactly $96$ ordered $2$-arcs ($16 \times 3 \times 2$). -/
theorem card_mkTwoArc : Fintype.card MKTwoArc = 96 := by
  let e : MKTwoArc ≃
      Σ v : Fin 16, (moebiusKantorCyclicGraph.neighborFinset v).offDiag :=
    { toFun := fun ⟨⟨u, v, w⟩, huv, hvw, huw⟩ ↦
        ⟨v, ⟨(u, w), Finset.mem_offDiag.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huv.symm,
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw, huw⟩⟩⟩
      invFun := fun ⟨v, ⟨⟨u, w⟩, hmem⟩⟩ ↦
        let ⟨hu, hw, huw⟩ := Finset.mem_offDiag.mp hmem
        ⟨(u, v, w), ((SimpleGraph.mem_neighborFinset _ _ _).mp hu).symm,
          (SimpleGraph.mem_neighborFinset _ _ _).mp hw, huw⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have h6 : ∀ v : Fin 16,
      Fintype.card (moebiusKantorCyclicGraph.neighborFinset v).offDiag = 6 := by
    intro v
    rw [Fintype.card_coe, Finset.offDiag_card]
    have hd : (moebiusKantorCyclicGraph.neighborFinset v).card = 3 :=
      isRegularOfDegree_moebiusKantorCyclicGraph v
    rw [hd]
  simp_rw [h6]
  norm_num

/-- Rotation by $+2 \pmod{16}$ automorphism of `moebiusKantorCyclicGraph`. -/
def mkRot2 : moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph where
  toFun x := ⟨(x.val + 2) % 16, Nat.mod_lt _ (by omega)⟩
  invFun x := ⟨(x.val + 14) % 16, Nat.mod_lt _ (by omega)⟩
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by intro u v; fin_cases u <;> revert v <;> decide

/-- Reflection `x ↦ (17 - x) mod 16` automorphism of `moebiusKantorCyclicGraph` swapping
`0 ↔ 1`. -/
def mkRefl : moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph where
  toFun x := ⟨(17 - x.val) % 16, Nat.mod_lt _ (by omega)⟩
  invFun x := ⟨(17 - x.val) % 16, Nat.mod_lt _ (by omega)⟩
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by intro u v; fin_cases u <;> revert v <;> decide

/-- Involutive automorphism fixing `0` and `1` and swapping `2 ↔ 12`. -/
def mkStab01 : moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph where
  toFun := ![0, 1, 12, 11, 10, 15, 14, 13, 8, 9, 4, 3, 2, 7, 6, 5]
  invFun := ![0, 1, 12, 11, 10, 15, 14, 13, 8, 9, 4, 3, 2, 7, 6, 5]
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by intro u v; fin_cases u <;> revert v <;> decide

/-- Involutive automorphism fixing `1` and `12` and swapping `0 ↔ 2`. -/
def mkStab1_02 : moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph where
  toFun := ![2, 1, 0, 5, 4, 3, 14, 15, 10, 9, 8, 13, 12, 11, 6, 7]
  invFun := ![2, 1, 0, 5, 4, 3, 14, 15, 10, 9, 8, 13, 12, 11, 6, 7]
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by intro u v; fin_cases u <;> revert v <;> decide

/-- Iterated $+2$-rotation `mkRot2 ^ n` of `moebiusKantorCyclicGraph`. -/
def mkRot2Pow : ℕ → (moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph)
  | 0 => SimpleGraph.Iso.refl
  | n + 1 => (mkRot2Pow n).trans mkRot2

/-- The $6$ elements of the stabilizer of vertex `1` in `Aut(moebiusKantorCyclicGraph)`. -/
def mkStab1 : Fin 6 → (moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph)
  | 0 => SimpleGraph.Iso.refl
  | 1 => mkStab01
  | 2 => mkStab1_02
  | 3 => mkStab01.trans mkStab1_02
  | 4 => mkStab1_02.trans mkStab01
  | 5 => (mkStab01.trans mkStab1_02).trans mkStab01

/-- Vertex-transitive family sending `1` to `v` for each `v : Fin 16`. -/
def mkToVertFrom1 (v : Fin 16) : moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph :=
  if v.val % 2 = 1 then mkRot2Pow (v.val / 2)
  else mkRefl.trans (mkRot2Pow (v.val / 2))

private lemma mkStab1_apply_one (r : Fin 6) : mkStab1 r 1 = 1 := by
  fin_cases r <;> rfl

private lemma mkToVertFrom1_apply_one (v : Fin 16) : mkToVertFrom1 v 1 = v := by
  fin_cases v <;> rfl

/-- Explicit enumeration `Fin 96 → (moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph)` of all
$96$ automorphisms of `moebiusKantorCyclicGraph`. -/
def mkAutOfIdx (i : Fin 96) : moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph :=
  (mkStab1 ⟨i.val % 6, Nat.mod_lt _ (by omega)⟩).trans
    (mkToVertFrom1 ⟨i.val / 6, by omega⟩)

private lemma mkAutOfIdx_apply_one (i : Fin 96) :
    mkAutOfIdx i 1 = ⟨i.val / 6, by omega⟩ := by
  simp [mkAutOfIdx, mkStab1_apply_one, mkToVertFrom1_apply_one]

private lemma mkStab1_injective : Function.Injective mkStab1 := by
  intro r s hrs
  have h02 : (mkStab1 r 0, mkStab1 r 2) = (mkStab1 s 0, mkStab1 s 2) := by rw [hrs]
  revert h02
  fin_cases r <;> fin_cases s <;> decide

private lemma mkAutOfIdx_injective_aux : Function.Injective mkAutOfIdx := by
  intro i j hij
  have h1 : (⟨i.val / 6, by omega⟩ : Fin 16) = ⟨j.val / 6, by omega⟩ := by
    rw [← mkAutOfIdx_apply_one i, ← mkAutOfIdx_apply_one j, hij]
  have hdiv : i.val / 6 = j.val / 6 := congrArg Fin.val h1
  let v : Fin 16 := ⟨i.val / 6, by omega⟩
  have hstab : mkStab1 ⟨i.val % 6, Nat.mod_lt _ (by omega)⟩ =
      mkStab1 ⟨j.val % 6, Nat.mod_lt _ (by omega)⟩ := by
    ext x
    refine congrArg Fin.val ((mkToVertFrom1 v).injective ?_)
    have hi : (mkToVertFrom1 v) (mkStab1 ⟨i.val % 6, Nat.mod_lt _ (by omega)⟩ x) =
        mkAutOfIdx i x := rfl
    have hj : (mkToVertFrom1 v) (mkStab1 ⟨j.val % 6, Nat.mod_lt _ (by omega)⟩ x) =
        mkAutOfIdx j x := by
      simp [mkAutOfIdx, v, hdiv]
    rw [hi, hj, hij]
  have hmod : i.val % 6 = j.val % 6 := congrArg Fin.val (mkStab1_injective hstab)
  exact Fin.ext (by omega)

/-- Vertex-transitivity of `moebiusKantorCyclicGraph`: every vertex can be mapped to `0` by an
automorphism. -/
theorem exists_aut_apply_eq_zero_mk (u : Fin 16) :
    ∃ φ : moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph, φ u = 0 :=
  ⟨(mkToVertFrom1 u).symm.trans mkRefl, by
    change mkRefl ((mkToVertFrom1 u).symm u) = 0
    have h1 : (mkToVertFrom1 u).symm u = 1 :=
      (mkToVertFrom1 u).symm_apply_eq.mpr (mkToVertFrom1_apply_one u).symm
    rw [h1]; rfl⟩

private lemma edist_zero_le_four_mk (w : Fin 16) :
    moebiusKantorCyclicGraph.edist 0 w ≤ 4 := by
  have hwalk : ∃ p : moebiusKantorCyclicGraph.Walk 0 w, p.length ≤ 4 := by
    fin_cases w
    · exact ⟨.nil, by simp⟩
    · exact ⟨.cons (by decide) .nil, by simp⟩
    · exact ⟨.cons (by decide : moebiusKantorCyclicGraph.Adj 0 1) (.cons (by decide) .nil),
        by simp⟩
    · exact ⟨.cons (by decide : moebiusKantorCyclicGraph.Adj 0 1)
        (.cons (by decide : moebiusKantorCyclicGraph.Adj 1 2) (.cons (by decide) .nil)), by simp⟩
    · exact ⟨.cons (by decide : moebiusKantorCyclicGraph.Adj 0 5) (.cons (by decide) .nil),
        by simp⟩
    · exact ⟨.cons (by decide) .nil, by simp⟩
    · exact ⟨.cons (by decide : moebiusKantorCyclicGraph.Adj 0 5) (.cons (by decide) .nil),
        by simp⟩
    · exact ⟨.cons (by decide : moebiusKantorCyclicGraph.Adj 0 1)
        (.cons (by decide : moebiusKantorCyclicGraph.Adj 1 2) (.cons (by decide) .nil)), by simp⟩
    · exact ⟨.cons (by decide : moebiusKantorCyclicGraph.Adj 0 1)
        (.cons (by decide : moebiusKantorCyclicGraph.Adj 1 2)
          (.cons (by decide : moebiusKantorCyclicGraph.Adj 2 7) (.cons (by decide) .nil))),
        by simp⟩
    · exact ⟨.cons (by decide : moebiusKantorCyclicGraph.Adj 0 5)
        (.cons (by decide : moebiusKantorCyclicGraph.Adj 5 4) (.cons (by decide) .nil)), by simp⟩
    · exact ⟨.cons (by decide : moebiusKantorCyclicGraph.Adj 0 15) (.cons (by decide) .nil),
        by simp⟩
    · exact ⟨.cons (by decide : moebiusKantorCyclicGraph.Adj 0 5)
        (.cons (by decide : moebiusKantorCyclicGraph.Adj 5 6) (.cons (by decide) .nil)), by simp⟩
    · exact ⟨.cons (by decide : moebiusKantorCyclicGraph.Adj 0 1) (.cons (by decide) .nil),
        by simp⟩
    · exact ⟨.cons (by decide : moebiusKantorCyclicGraph.Adj 0 1)
        (.cons (by decide : moebiusKantorCyclicGraph.Adj 1 12) (.cons (by decide) .nil)),
        by simp⟩
    · exact ⟨.cons (by decide : moebiusKantorCyclicGraph.Adj 0 15) (.cons (by decide) .nil),
        by simp⟩
    · exact ⟨.cons (by decide) .nil, by simp⟩
  obtain ⟨p, hp⟩ := hwalk
  exact p.edist_le.trans (by exact_mod_cast hp)

private lemma edist_zero_eight_eq_four_mk :
    moebiusKantorCyclicGraph.edist 0 8 = 4 := by
  refine le_antisymm (edist_zero_le_four_mk 8) ?_
  have hreach : moebiusKantorCyclicGraph.Reachable 0 8 :=
    connected_moebiusKantorCyclicGraph 0 8
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
  rw [← hp]
  have heven : p.length % 2 = 0 := by
    have hpar := walk_parity_moebiusKantorCyclicGraph p; omega
  have hne0 : p.length ≠ 0 := fun h0 ↦ by
    have heq := SimpleGraph.Walk.eq_of_length_eq_zero h0
    revert heq; decide
  have hne2 : p.length ≠ 2 := by
    rintro h2
    cases p with
    | cons ha p₁ =>
        cases p₁ with
        | nil => simp at h2
        | cons hb p₂ =>
            cases p₂ with
            | nil =>
                rename_i x
                have hno : ∀ z : Fin 16,
                    ¬ (moebiusKantorCyclicGraph.Adj 0 z ∧ moebiusKantorCyclicGraph.Adj z 8) :=
                  by decide
                exact hno x ⟨ha, hb⟩
            | cons _ _ => simp at h2
  exact_mod_cast (by omega : 4 ≤ p.length)

/-- The extended diameter of `moebiusKantorCyclicGraph` is $4$. -/
theorem ediam_moebiusKantorCyclicGraph : moebiusKantorCyclicGraph.ediam = 4 := by
  refine le_antisymm (SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_)
    (edist_zero_eight_eq_four_mk ▸ SimpleGraph.edist_le_ediam)
  obtain ⟨φ, hφ⟩ := exists_aut_apply_eq_zero_mk u
  rw [← φ.edist_eq, hφ]
  exact edist_zero_le_four_mk (φ v)

/-- The diameter of `moebiusKantorCyclicGraph` is $4$. -/
theorem diam_moebiusKantorCyclicGraph : moebiusKantorCyclicGraph.diam = 4 := by
  rw [SimpleGraph.diam, ediam_moebiusKantorCyclicGraph]; rfl

private lemma edist_iso_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (u v : V) : H.edist (φ u) (φ v) = G.edist u v :=
  φ.edist_eq u v

/-- The extended diameter of `moebiusKantorGraph` is $4$. -/
theorem ediam_moebiusKantorGraph : moebiusKantorGraph.ediam = 4 := by
  rw [← ediam_moebiusKantorCyclicGraph, SimpleGraph.ediam_def, SimpleGraph.ediam_def]
  refine le_antisymm (iSup_le fun p ↦ ?_) (iSup_le fun p ↦ ?_)
  · rw [← moebiusKantorCyclicIso.apply_symm_apply p.1,
      ← moebiusKantorCyclicIso.apply_symm_apply p.2, edist_iso_eq moebiusKantorCyclicIso]
    exact le_iSup (fun q : Fin 16 × Fin 16 ↦ moebiusKantorCyclicGraph.edist q.1 q.2)
      (moebiusKantorCyclicIso.symm p.1, moebiusKantorCyclicIso.symm p.2)
  · rw [← edist_iso_eq moebiusKantorCyclicIso p.1 p.2]
    exact le_iSup (fun q ↦ moebiusKantorGraph.edist q.1 q.2)
      (moebiusKantorCyclicIso p.1, moebiusKantorCyclicIso p.2)

/-- The diameter of `moebiusKantorGraph` is $4$. -/
theorem diam_moebiusKantorGraph : moebiusKantorGraph.diam = 4 := by
  rw [SimpleGraph.diam, ediam_moebiusKantorGraph]; rfl

/-! #### Rigidity of $2$-arcs and $96$-element `Aut(MK)` equivalence -/

private lemma fix_of_fix_two_neighbors_mk
    {φ : moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph} {v a b c : Fin 16}
    (hv : φ v = v) (ha : φ a = a) (hb : φ b = b) (hvc : moebiusKantorCyclicGraph.Adj v c)
    (hca : c ≠ a) (hcb : c ≠ b)
    (honly : ∀ y : Fin 16, moebiusKantorCyclicGraph.Adj v y → y = a ∨ y = b ∨ y = c) :
    φ c = c := by
  have hadj : moebiusKantorCyclicGraph.Adj v (φ c) := by
    rw [← hv]; exact φ.map_adj_iff.mpr hvc
  rcases honly (φ c) hadj with h | h | h
  · exact absurd (φ.injective (h.trans ha.symm)) hca
  · exact absurd (φ.injective (h.trans hb.symm)) hcb
  · exact h

private lemma fix_of_fix_common_neighbor_mk
    {φ : moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph} {a b c : Fin 16}
    (hab : a ≠ b) (ha : φ a = a) (hb : φ b = b)
    (hac : moebiusKantorCyclicGraph.Adj a c) (hbc : moebiusKantorCyclicGraph.Adj b c) :
    φ c = c := by
  have hac' : moebiusKantorCyclicGraph.Adj a (φ c) := by rw [← ha]; exact φ.map_adj_iff.mpr hac
  have hbc' : moebiusKantorCyclicGraph.Adj b (φ c) := by rw [← hb]; exact φ.map_adj_iff.mpr hbc
  exact eq_of_common_neighbor_mk hab hac' hbc' hac hbc

/-- $2$-arc rigidity of `moebiusKantorCyclicGraph`: any automorphism fixing `0`, `1`, and `2` is
the identity. -/
theorem eq_refl_of_fix_012_mk {φ : moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph}
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) (h2 : φ 2 = 2) :
    φ = SimpleGraph.Iso.refl := by
  have h12 : φ 12 = 12 := fix_of_fix_two_neighbors_mk h1 h0 h2 (by decide) (by decide) (by decide)
    (by decide)
  have h4_char : ∀ x : Fin 16,
      x ≠ 0 → x ≠ 2 →
      (∃ u : Fin 16, moebiusKantorCyclicGraph.Adj 0 u ∧ moebiusKantorCyclicGraph.Adj u x) →
      (∃ v : Fin 16, moebiusKantorCyclicGraph.Adj 2 v ∧ moebiusKantorCyclicGraph.Adj v x) →
      ¬ (∃ w : Fin 16, moebiusKantorCyclicGraph.Adj 12 w ∧ moebiusKantorCyclicGraph.Adj w x) →
      x = 4 := by decide
  have h4 : φ 4 = 4 := by
    refine h4_char (φ 4) (fun h ↦ (by decide : (4 : Fin 16) ≠ 0) (φ.injective (h.trans h0.symm)))
      (fun h ↦ (by decide : (4 : Fin 16) ≠ 2) (φ.injective (h.trans h2.symm)))
      ⟨φ 5, ?_, φ.map_adj_iff.mpr (by decide)⟩
      ⟨φ 3, ?_, φ.map_adj_iff.mpr (by decide)⟩
      fun ⟨w, hw1, hw2⟩ ↦ ?_
    · rw [← h0]; exact φ.map_adj_iff.mpr (by decide)
    · rw [← h2]; exact φ.map_adj_iff.mpr (by decide)
    · have hno : ¬ ∃ z : Fin 16,
          moebiusKantorCyclicGraph.Adj 12 z ∧ moebiusKantorCyclicGraph.Adj z 4 := by decide
      refine hno ⟨φ.symm w, ?_, ?_⟩
      · have h12' : φ.symm 12 = 12 := φ.symm_apply_eq.mpr h12.symm
        rw [← h12']
        exact φ.symm.map_adj_iff.mpr hw1
      · simpa using φ.symm.map_adj_iff.mpr hw2
  have h5 : φ 5 = 5 := fix_of_fix_common_neighbor_mk (by decide) h0 h4 (by decide) (by decide)
  have h3 : φ 3 = 3 := fix_of_fix_common_neighbor_mk (by decide) h2 h4 (by decide) (by decide)
  have h15 : φ 15 = 15 := fix_of_fix_two_neighbors_mk h0 h1 h5 (by decide) (by decide) (by decide)
    (by decide)
  have h7 : φ 7 = 7 := fix_of_fix_two_neighbors_mk h2 h1 h3 (by decide) (by decide) (by decide)
    (by decide)
  have h14 : φ 14 = 14 := fix_of_fix_common_neighbor_mk (by decide) h3 h15 (by decide) (by decide)
  have h9 : φ 9 = 9 := fix_of_fix_two_neighbors_mk h4 h3 h5 (by decide) (by decide) (by decide)
    (by decide)
  have h6 : φ 6 = 6 := fix_of_fix_common_neighbor_mk (by decide) h5 h7 (by decide) (by decide)
  have h11 : φ 11 = 11 := fix_of_fix_common_neighbor_mk (by decide) h6 h12 (by decide) (by decide)
  have h8 : φ 8 = 8 := fix_of_fix_common_neighbor_mk (by decide) h7 h9 (by decide) (by decide)
  have h10 : φ 10 = 10 := fix_of_fix_common_neighbor_mk (by decide) h9 h11 (by decide) (by decide)
  have h13 : φ 13 = 13 := fix_of_fix_common_neighbor_mk (by decide) h8 h14 (by decide) (by decide)
  ext x
  refine congrArg Fin.val ?_
  fin_cases x <;> assumption

/-- Extract the image of the base $2$-arc `(0, 1, 2)` under a graph automorphism. -/
def mkAutToTwoArc
    (φ : moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph) : MKTwoArc :=
  ⟨(φ 0, φ 1, φ 2), φ.map_adj_iff.mpr (by decide), φ.map_adj_iff.mpr (by decide),
    φ.injective.ne (by decide)⟩

private lemma mkAutToTwoArc_injective_aux : Function.Injective mkAutToTwoArc := by
  intro φ ψ h
  have h012 := Subtype.ext_iff.mp h
  have hfix : φ.trans ψ.symm = SimpleGraph.Iso.refl :=
    eq_refl_of_fix_012_mk
      (ψ.symm_apply_eq.mpr (congrArg Prod.fst h012))
      (ψ.symm_apply_eq.mpr (congrArg (Prod.fst ∘ Prod.snd) h012))
      (ψ.symm_apply_eq.mpr (congrArg (Prod.snd ∘ Prod.snd) h012))
  ext x
  have hx := congrArg (fun α : moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph ↦ α x) hfix
  exact congrArg Fin.val (ψ.symm.injective (hx.trans (ψ.symm_apply_apply x).symm))

private lemma bijective_mkAutToTwoArc_comp_mkAutOfIdx :
    Function.Bijective (mkAutToTwoArc ∘ mkAutOfIdx) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨mkAutToTwoArc_injective_aux.comp mkAutOfIdx_injective_aux,
    by rw [Fintype.card_fin, card_mkTwoArc]⟩

/-- Injectivity of the explicit enumeration `mkAutOfIdx : Fin 96 → Aut(moebiusKantorCyclicGraph)`.
-/
theorem mkAutOfIdx_injective : Function.Injective mkAutOfIdx := mkAutOfIdx_injective_aux

/-- Equivalence `Fin 96 ≃ (moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph)` enumerating the
full $96$-element automorphism group of the Möbius–Kantor graph. -/
noncomputable def mkAutEquiv : Fin 96 ≃ (moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph) :=
  Equiv.ofBijective mkAutOfIdx ⟨mkAutOfIdx_injective, fun φ ↦ by
    obtain ⟨i, hi⟩ := bijective_mkAutToTwoArc_comp_mkAutOfIdx.2 (mkAutToTwoArc φ)
    exact ⟨i, mkAutToTwoArc_injective_aux hi⟩⟩

/-- Applying `mkAutEquiv i` equals `mkAutOfIdx i`. -/
@[simp]
theorem mkAutEquiv_apply (i : Fin 96) : mkAutEquiv i = mkAutOfIdx i := rfl

/-- The automorphism group of `moebiusKantorCyclicGraph` has cardinality $96$. -/
theorem card_moebiusKantorCyclicAut :
    Nat.card (moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph) = 96 := by
  rw [← Nat.card_congr mkAutEquiv, Nat.card_fin]

/-- Simple $2$-arc-transitivity of `moebiusKantorCyclicGraph`: evaluation on `(0, 1, 2)` is a
bijection `(moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph) ≃ MKTwoArc`. -/
noncomputable def mkAutTwoArcEquiv :
    (moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph) ≃ MKTwoArc :=
  Equiv.ofBijective mkAutToTwoArc (by
    exact ⟨mkAutToTwoArc_injective_aux, fun t ↦ by
      obtain ⟨i, hi⟩ := bijective_mkAutToTwoArc_comp_mkAutOfIdx.2 t
      exact ⟨mkAutOfIdx i, hi⟩⟩)

/-- `mkAutTwoArcEquiv φ` records the triple `(φ 0, φ 1, φ 2)`. -/
@[simp]
theorem mkAutTwoArcEquiv_apply_val (φ : moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph) :
    (mkAutTwoArcEquiv φ).1 = (φ 0, φ 1, φ 2) := rfl

/-- Explicit unique $2$-arc-transitivity of `moebiusKantorCyclicGraph`. -/
theorem existsUnique_aut_of_twoArc_mk {u v w : Fin 16} (huv : moebiusKantorCyclicGraph.Adj u v)
    (hvw : moebiusKantorCyclicGraph.Adj v w) (huw : u ≠ w) :
    ∃! φ : moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph,
      φ 0 = u ∧ φ 1 = v ∧ φ 2 = w := by
  let t : MKTwoArc := ⟨(u, v, w), huv, hvw, huw⟩
  refine ⟨mkAutTwoArcEquiv.symm t, ?_, fun φ hφ ↦ ?_⟩
  · have ht : (mkAutTwoArcEquiv (mkAutTwoArcEquiv.symm t)).1 = (u, v, w) := by
      rw [mkAutTwoArcEquiv.apply_symm_apply]
    rw [mkAutTwoArcEquiv_apply_val] at ht
    exact ⟨congrArg Prod.fst ht, congrArg (Prod.fst ∘ Prod.snd) ht,
      congrArg (Prod.snd ∘ Prod.snd) ht⟩
  · apply mkAutTwoArcEquiv.injective
    rw [mkAutTwoArcEquiv.apply_symm_apply]
    exact Subtype.ext ((mkAutTwoArcEquiv_apply_val φ).trans
      (Prod.ext hφ.1 (Prod.ext hφ.2.1 hφ.2.2)))

/-! #### The $5$ distinct-pair orbits of `moebiusKantorCyclicGraph` -/

/-- Classifier `Fin 16 → Fin 16 → Fin 5` partitioning distinct pairs `(u, v)` (`u ≠ v`) into the
$5$ `Aut(moebiusKantorCyclicGraph)`-orbits represented by `{0, 1}`, `{0, 2}`, `{0, 3}`, `{0, 7}`,
and `{0, 8}`. -/
def mkPairOrbitId (u v : Fin 16) : Fin 5 :=
  if moebiusKantorCyclicGraph.Adj u v then 0
  else if u ≠ v ∧ ∃ x : Fin 16,
      moebiusKantorCyclicGraph.Adj u x ∧ moebiusKantorCyclicGraph.Adj x v then 1
  else if (u.val + 8) % 16 = v.val then 4
  else if moebiusKantorCyclicGraph.Adj ⟨(u.val + 8) % 16, Nat.mod_lt _ (by omega)⟩ v then 3
  else 2

/-- Canonical second vertex `1, 2, 3, 7, 8` representing each of the $5$ distinct-pair orbits
paired with `0`. -/
def mkPairOrbitTarget : Fin 5 → Fin 16 := ![1, 2, 3, 7, 8]

private lemma mkPairOrbitId_mkRot2 (u v : Fin 16) :
    mkPairOrbitId (mkRot2 u) (mkRot2 v) = mkPairOrbitId u v := by
  fin_cases u <;> revert v <;> decide

private lemma mkPairOrbitId_mkRefl (u v : Fin 16) :
    mkPairOrbitId (mkRefl u) (mkRefl v) = mkPairOrbitId u v := by
  fin_cases u <;> revert v <;> decide

private lemma mkPairOrbitId_mkStab01 (u v : Fin 16) :
    mkPairOrbitId (mkStab01 u) (mkStab01 v) = mkPairOrbitId u v := by
  fin_cases u <;> revert v <;> decide

private lemma mkPairOrbitId_mkStab1_02 (u v : Fin 16) :
    mkPairOrbitId (mkStab1_02 u) (mkStab1_02 v) = mkPairOrbitId u v := by
  fin_cases u <;> revert v <;> decide

private lemma mkPairOrbitId_mkRot2Pow : ∀ (n : ℕ) (u v : Fin 16),
    mkPairOrbitId (mkRot2Pow n u) (mkRot2Pow n v) = mkPairOrbitId u v
  | 0, _, _ => rfl
  | n + 1, u, v => (mkPairOrbitId_mkRot2 _ _).trans (mkPairOrbitId_mkRot2Pow n u v)

private lemma mkPairOrbitId_mkStab1 (r : Fin 6) (u v : Fin 16) :
    mkPairOrbitId (mkStab1 r u) (mkStab1 r v) = mkPairOrbitId u v := by
  fin_cases r <;> simp [mkStab1, mkPairOrbitId_mkStab01, mkPairOrbitId_mkStab1_02]

private lemma mkPairOrbitId_mkToVertFrom1 (w u v : Fin 16) :
    mkPairOrbitId (mkToVertFrom1 w u) (mkToVertFrom1 w v) = mkPairOrbitId u v := by
  unfold mkToVertFrom1
  split_ifs
  · exact mkPairOrbitId_mkRot2Pow _ u v
  · exact (mkPairOrbitId_mkRot2Pow _ _ _).trans (mkPairOrbitId_mkRefl u v)

/-- `mkPairOrbitId` is invariant under every automorphism of `moebiusKantorCyclicGraph`. -/
theorem mkPairOrbitId_map (φ : moebiusKantorCyclicGraph ≃g moebiusKantorCyclicGraph)
    (u v : Fin 16) :
    mkPairOrbitId (φ u) (φ v) = mkPairOrbitId u v := by
  obtain ⟨i, rfl⟩ := mkAutEquiv.surjective φ
  exact (mkPairOrbitId_mkToVertFrom1 _ _ _).trans (mkPairOrbitId_mkStab1 _ u v)

/-- `mkPairOrbitId` is symmetric in `u` and `v` for `u ≠ v`. -/
theorem mkPairOrbitId_comm {u v : Fin 16} (huv : u ≠ v) :
    mkPairOrbitId u v = mkPairOrbitId v u := by
  revert huv; fin_cases u <;> revert v <;> decide

/-- Ordered orbit representative theorem: for every distinct pair `u ≠ v` in `Fin 16`, there exists
`i : Fin 96` mapping `u ↦ 0` and `v ↦ ![1, 2, 3, 7, 8] (mkPairOrbitId u v)`. -/
theorem mkPairOrbit_ordered_rep {u v : Fin 16} (huv : u ≠ v) :
    ∃ i : Fin 96, mkAutOfIdx i u = 0 ∧
      mkAutOfIdx i v = mkPairOrbitTarget (mkPairOrbitId u v) := by
  obtain ⟨ψ, hψu⟩ := exists_aut_apply_eq_zero_mk u
  let w := ψ v
  have hw0 : w ≠ 0 := fun h ↦ huv (ψ.injective (hψu.trans h.symm))
  have horb : mkPairOrbitId 0 w = mkPairOrbitId u v := by
    rw [← hψu]; exact mkPairOrbitId_map ψ u v
  have hstab0 : ∀ z : Fin 16, z ≠ 0 →
      ∃ r : Fin 6, mkRefl (mkStab1 r (mkRefl z)) = mkPairOrbitTarget (mkPairOrbitId 0 z) := by
    intro z hz; revert hz; fin_cases z <;> decide
  obtain ⟨r, hr⟩ := hstab0 w hw0
  let φ := ψ.trans ((mkRefl.trans (mkStab1 r)).trans mkRefl)
  refine ⟨mkAutEquiv.symm φ, ?_, ?_⟩
  · have hφ : mkAutOfIdx (mkAutEquiv.symm φ) = φ := mkAutEquiv.apply_symm_apply φ
    rw [hφ]
    change mkRefl (mkStab1 r (mkRefl (ψ u))) = 0
    rw [hψu]
    change mkRefl (mkStab1 r 1) = 0
    rw [mkStab1_apply_one]; rfl
  · have hφ : mkAutOfIdx (mkAutEquiv.symm φ) = φ := mkAutEquiv.apply_symm_apply φ
    rw [hφ, ← horb]; exact hr

/-- Unordered-pair orbit representative theorem: for every `u ≠ v : Fin 16`, some `mkAutOfIdx i`
maps `{u, v}` to `{0, 1}`, `{0, 2}`, `{0, 3}`, `{0, 7}`, or `{0, 8}` according to
`mkPairOrbitId u v`. -/
theorem mkPairOrbit_rep {u v : Fin 16} (huv : u ≠ v) :
    ∃ i : Fin 96, ({mkAutOfIdx i u, mkAutOfIdx i v} : Set (Fin 16)) =
      {0, mkPairOrbitTarget (mkPairOrbitId u v)} := by
  obtain ⟨i, hu, hv⟩ := mkPairOrbit_ordered_rep huv
  exact ⟨i, by rw [hu, hv]⟩

/-! #### Möbius–Kantor Complexes and Single-Vertex Cardinalities -/

/-- A $2$-dimensional polygonal complex `C` is a **Möbius–Kantor complex** if every face is a
triangle, `C` has at least one vertex, and every vertex link is isomorphic to
`moebiusKantorGraph`. -/
def IsMoebiusKantorComplex (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) : Prop :=
  IsTriangleComplex C ∧ Nonempty C.graph.V ∧ ∀ v : C.graph.V, HasLinkGraph C v moebiusKantorGraph

/-- Definitional unfolding of `IsMoebiusKantorComplex C`. -/
theorem isMoebiusKantorComplex_iff (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) :
    IsMoebiusKantorComplex C ↔
      IsTriangleComplex C ∧ Nonempty C.graph.V ∧
        ∀ v : C.graph.V, HasLinkGraph C v moebiusKantorGraph := Iff.rfl

/-- Characterization of `IsMoebiusKantorComplex` using the cyclic $0\ldots 15$ link model
`moebiusKantorCyclicGraph`. -/
theorem isMoebiusKantorComplex_iff_cyclic (C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}) :
    IsMoebiusKantorComplex C ↔
      IsTriangleComplex C ∧ Nonempty C.graph.V ∧
        ∀ v : C.graph.V, HasLinkGraph C v moebiusKantorCyclicGraph :=
  ⟨fun ⟨ht, hne, hl⟩ ↦ ⟨ht, hne, fun v ↦ (hl v).congr_right moebiusKantorCyclicIso.symm⟩,
    fun ⟨ht, hne, hl⟩ ↦ ⟨ht, hne, fun v ↦ (hl v).congr_right moebiusKantorCyclicIso⟩⟩

/-- Combinatorial isomorphism of polygonal complexes preserves `IsMoebiusKantorComplex`. -/
theorem PolygonalComplexIso.isMoebiusKantorComplex_iff
    {C₁ : TauCeti.PolygonalComplex.{u₁, v₁, w₁}} {C₂ : TauCeti.PolygonalComplex.{u₂, v₂, w₂}}
    (iso : PolygonalComplexIso C₁ C₂) :
    IsMoebiusKantorComplex C₁ ↔ IsMoebiusKantorComplex C₂ := by
  refine ⟨fun ⟨ht, ⟨v₀⟩, hl⟩ ↦ ⟨iso.isTriangleComplex_iff.mp ht, ⟨iso.graphIso.equivV v₀⟩,
    fun v₂ ↦ ?_⟩, fun ⟨ht, ⟨v₀⟩, hl⟩ ↦ ⟨iso.isTriangleComplex_iff.mpr ht,
    ⟨iso.symm.graphIso.equivV v₀⟩, fun v₁ ↦ ?_⟩⟩
  · have hEq : iso.graphIso.equivV (iso.graphIso.equivV.symm v₂) = v₂ :=
      iso.graphIso.equivV.apply_symm_apply v₂
    exact hEq ▸ (iso.hasLinkGraph_iff _ moebiusKantorGraph).mp (hl _)
  · exact (iso.hasLinkGraph_iff v₁ moebiusKantorGraph).mpr (hl _)

/-- Every single-vertex Möbius–Kantor complex has exactly $16$ darts. -/
theorem IsMoebiusKantorComplex.card_dart_of_isSingleVertexComplex
    {C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}} (hMK : IsMoebiusKantorComplex C)
    (hV : IsSingleVertexComplex C) : Nat.card C.graph.E = 16 := by
  obtain ⟨hU⟩ := (isSingleVertexComplex_iff_nonempty_unique C).mp hV
  let v₀ : C.graph.V := hU.default
  obtain ⟨iso⟩ := ((isMoebiusKantorComplex_iff_cyclic C).mp hMK).2.2 v₀
  let e : C.graph.E ≃ (C.vertexLink v₀).V :=
    { toFun := fun d ↦ ⟨d, hU.uniq _⟩, invFun := Subtype.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr (e.trans iso.equivV)]
  exact Nat.card_fin 16

/-- Every single-vertex Möbius–Kantor complex has exactly $8$ geometric edges. -/
theorem IsMoebiusKantorComplex.card_geomEdge_of_isSingleVertexComplex
    {C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}} (hMK : IsMoebiusKantorComplex C)
    (hV : IsSingleVertexComplex C) : Nat.card C.graph.GeomEdge = 8 := by
  have hE := hMK.card_dart_of_isSingleVertexComplex hV
  rw [TauCeti.SerreGraph.natCard_dart_eq_two_mul_geomEdge] at hE
  omega

private lemma card_moebiusKantorCyclicDart : Nat.card moebiusKantorCyclicGraph.Dart = 48 := by
  let e : moebiusKantorCyclicGraph.Dart ≃
      Σ u : Fin 16, moebiusKantorCyclicGraph.neighborFinset u :=
    { toFun := fun d ↦ ⟨d.fst, ⟨d.snd, (SimpleGraph.mem_neighborFinset _ _ _).mpr d.adj⟩⟩
      invFun := fun ⟨u, ⟨v, hv⟩⟩ ↦ ⟨(u, v), (SimpleGraph.mem_neighborFinset _ _ _).mp hv⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma]
  have hd : ∀ u : Fin 16, Fintype.card (moebiusKantorCyclicGraph.neighborFinset u) = 3 := by
    intro u
    rw [Fintype.card_coe]
    exact isRegularOfDegree_moebiusKantorCyclicGraph u
  simp_rw [hd]
  norm_num

/-- Every single-vertex Möbius–Kantor complex has exactly $8$ triangular faces. -/
theorem IsMoebiusKantorComplex.card_face_of_isSingleVertexComplex
    {C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}} (hMK : IsMoebiusKantorComplex C)
    (hV : IsSingleVertexComplex C) : Nat.card C.Face = 8 := by
  obtain ⟨hU⟩ := (isSingleVertexComplex_iff_nonempty_unique C).mp hV
  let v₀ : C.graph.V := hU.default
  obtain ⟨iso⟩ := ((isMoebiusKantorComplex_iff_cyclic C).mp hMK).2.2 v₀
  let eC : C.Face × Fin 3 ≃ {c : C.Corner // C.cornerVertex c = v₀} :=
    { toFun := fun ⟨f, i⟩ ↦ ⟨⟨f, finCongr (hMK.1 f).symm i⟩, hU.uniq _⟩
      invFun := fun ⟨⟨f, j⟩, _⟩ ↦ ⟨f, finCongr (hMK.1 f) j⟩
      left_inv := fun ⟨f, i⟩ ↦ by simp
      right_inv := fun ⟨⟨f, j⟩, _⟩ ↦ by ext <;> simp }
  have hlink : Nat.card ((C.Face × Fin 3) × Bool) = 48 := by
    rw [Nat.card_congr (Equiv.prodCongr eC (Equiv.refl Bool))]
    change Nat.card (C.vertexLink v₀).E = 48
    rw [Nat.card_congr iso.equivE]
    exact card_moebiusKantorCyclicDart
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hlink
  omega

/-- Every single-vertex Möbius–Kantor complex has Euler characteristic $1$ ($1 - 8 + 8 = 1$). -/
theorem IsMoebiusKantorComplex.eulerChar_of_isSingleVertexComplex
    {C : TauCeti.PolygonalComplex.{u₁, v₁, w₁}} (hMK : IsMoebiusKantorComplex C)
    (hV : IsSingleVertexComplex C) : C.eulerChar = 1 := by
  rw [TauCeti.PolygonalComplex.eulerChar_def, hV, hMK.card_geomEdge_of_isSingleVertexComplex hV,
    hMK.card_face_of_isSingleVertexComplex hV]
  omega

end MoebiusKantorGraph

end Papers.arxiv_2502_16308
