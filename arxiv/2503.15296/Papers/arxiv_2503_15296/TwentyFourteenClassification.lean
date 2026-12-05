module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Tian Li, Po-Wen Yang, "Constructing the
   antimagic labelings for double stars union paths on three vertices", arXiv:2503.15296 (v1),
   https://arxiv.org/abs/2503.15296v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ArithmeticAntimagic
public import Papers.arxiv_2503_15296.Defs

import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Classification and Explicit Labelings of $(20, 14)$ $(1, 1)$-Antimagic Graphs

Complete classification under standard Lean axioms of all $(1, 1)$-antimagic simple graphs on
$20$ vertices and $14$ edges, pairwise non-isomorphism of the six realized isomorphism classes,
and explicit $(1, 1)$-antimagic edge labelings on each canonical model, formalizing Section 4
(`Figure 2` and the $(n, m) = (20, 14)$ classification argument) of Wei-Tian Li and Po-Wen Yang,
*Constructing the antimagic labelings for double stars union paths on three vertices*
(`arXiv:2503.15296v1`).

## Main declarations

- **Canonical $(20, 14)$ graphs**: `graphS12Plus5P3`, `graphP5Plus5P3`, `graphS4Plus5P3`,
  `graph2P4Plus4P3`, `graph2S3Plus4P3`, `graphP4PlusS3Plus4P3`, with `_def` unfolding lemmas,
  vertex counts `natCard_graphS12Plus5P3`, `natCard_graphP5Plus5P3`, `natCard_graphS4Plus5P3`,
  `natCard_graph2P4Plus4P3`, `natCard_graph2S3Plus4P3`, `natCard_graphP4PlusS3Plus4P3`, and edge
  counts `ncard_edgeSet_graph*`.
- **Explicit $(1, 1)$-antimagic labelings**: `labelingS12Plus5P3`, `labelingP5Plus5P3`,
  `labelingS4Plus5P3`, `labeling2P4Plus4P3`, `labeling2S3Plus4P3`, `labelingP4PlusS3Plus4P3`,
  paired with `isArithmeticAntimagicLabeling_labeling*` and `isArithmeticAntimagic_graph*`.
- **Pairwise non-isomorphism**: `pairwise_not_nonempty_iso_twentyFourteen`.
- **Complete classification**: `classification_twenty_fourteen` and
  `isArithmeticAntimagic_one_one_twenty_fourteen_iff`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (`lines 910–1417`):
- Component-counting classification (`lines 912–919`): `classification_twenty_fourteen` and
  `isArithmeticAntimagic_one_one_twenty_fourteen_iff`.
- Pairwise non-isomorphism of the six realized graphs:
  `pairwise_not_nonempty_iso_twentyFourteen`.
- Explicit $(1, 1)$-antimagic labelings from Figure 2 (`\label{n20m14}`, `lines 946–1417`):
  - $S_{1,2} + 5P_3$ (`lines 947–1018`): `labelingS12Plus5P3`,
    `isArithmeticAntimagic_graphS12Plus5P3`.
  - $P_5 + 5P_3$ (`lines 1021–1096`): `labelingP5Plus5P3`,
    `isArithmeticAntimagic_graphP5Plus5P3`.
  - $S_4 + 5P_3$ (`lines 1098–1174`): `labelingS4Plus5P3`,
    `isArithmeticAntimagic_graphS4Plus5P3`.
  - $2P_4 + 4P_3$ (`lines 1176–1252`): `labeling2P4Plus4P3`,
    `isArithmeticAntimagic_graph2P4Plus4P3`.
  - $2S_3 + 4P_3$ (`lines 1254–1332`): `labeling2S3Plus4P3`,
    `isArithmeticAntimagic_graph2S3Plus4P3`. Note that the picture environment at
    `main.tex:1290` misprints `\textcircled{3}` instead of `5` for the upper-left leaf of the
    first $S_3$, whereas the red edge labels (`5`, `14`, `1`) give vertex sum `5` (and `3`
    already appears on the second $P_3$).
  - $P_4 + S_3 + 4P_3$ (`lines 1334–1413`): `labelingP4PlusS3Plus4P3`,
    `isArithmeticAntimagic_graphP4PlusS3Plus4P3`. Note that the picture environment at
    `main.tex:1362` misprints `\textcircled{19}` instead of `10` at the top of the third $P_3$,
    whereas the red edge labels (`9`, `10`) give vertex sum `10` (and `19` already appears on
    the center of that $P_3$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_15296

/-! ### 1. Canonical Models of the Six $(20, 14)$ Graphs and Vertex/Edge Counts -/

/-- Canonical realization of $S_{1,2} + 5P_3$. -/
def graphS12Plus5P3 :
    SimpleGraph ((Option (Fin 1) ⊕ Option (Fin 2)) ⊕ (Σ _ : Fin 5, Fin 3)) :=
  unionThreePaths (SimpleGraph.doubleStar 1 2) 5

/-- Definitional unfolding of `graphS12Plus5P3`. -/
theorem graphS12Plus5P3_def :
    graphS12Plus5P3 = unionThreePaths (SimpleGraph.doubleStar 1 2) 5 := by rfl

/-- Canonical realization of $P_5 + 5P_3$. -/
def graphP5Plus5P3 : SimpleGraph (Fin 5 ⊕ (Σ _ : Fin 5, Fin 3)) :=
  unionThreePaths (SimpleGraph.pathGraph 5) 5

/-- Definitional unfolding of `graphP5Plus5P3`. -/
theorem graphP5Plus5P3_def :
    graphP5Plus5P3 = unionThreePaths (SimpleGraph.pathGraph 5) 5 := by rfl

/-- Canonical realization of $S_4 + 5P_3$. -/
def graphS4Plus5P3 : SimpleGraph (Option (Fin 4) ⊕ (Σ _ : Fin 5, Fin 3)) :=
  unionThreePaths (SimpleGraph.starGraph (none : Option (Fin 4))) 5

/-- Definitional unfolding of `graphS4Plus5P3`. -/
theorem graphS4Plus5P3_def :
    graphS4Plus5P3 = unionThreePaths (SimpleGraph.starGraph (none : Option (Fin 4))) 5 := by rfl

/-- Canonical realization of $2P_4 + 4P_3$. -/
def graph2P4Plus4P3 : SimpleGraph ((Σ _ : Fin 2, Fin 4) ⊕ (Σ _ : Fin 4, Fin 3)) :=
  unionThreePaths (disjointCopies 2 (SimpleGraph.pathGraph 4)) 4

/-- Definitional unfolding of `graph2P4Plus4P3`. -/
theorem graph2P4Plus4P3_def :
    graph2P4Plus4P3 = unionThreePaths (disjointCopies 2 (SimpleGraph.pathGraph 4)) 4 := by rfl

/-- Canonical realization of $2S_3 + 4P_3$. -/
def graph2S3Plus4P3 : SimpleGraph ((Σ _ : Fin 2, Option (Fin 3)) ⊕ (Σ _ : Fin 4, Fin 3)) :=
  unionThreePaths (disjointCopies 2 (SimpleGraph.starGraph (none : Option (Fin 3)))) 4

/-- Definitional unfolding of `graph2S3Plus4P3`. -/
theorem graph2S3Plus4P3_def : graph2S3Plus4P3 =
    unionThreePaths (disjointCopies 2 (SimpleGraph.starGraph (none : Option (Fin 3)))) 4 := by rfl

/-- Canonical realization of $P_4 + S_3 + 4P_3$. -/
def graphP4PlusS3Plus4P3 :
    SimpleGraph ((Fin 4 ⊕ Option (Fin 3)) ⊕ (Σ _ : Fin 4, Fin 3)) :=
  unionThreePaths (SimpleGraph.pathGraph 4 ⊕g SimpleGraph.starGraph (none : Option (Fin 3))) 4

/-- Definitional unfolding of `graphP4PlusS3Plus4P3`. -/
theorem graphP4PlusS3Plus4P3_def : graphP4PlusS3Plus4P3 =
    unionThreePaths
      (SimpleGraph.pathGraph 4 ⊕g SimpleGraph.starGraph (none : Option (Fin 3))) 4 := by rfl

private def disjointCopiesTwoIsoSum {W : Type*} (H : SimpleGraph W) :
    disjointCopies 2 H ≃g H ⊕g H where
  toEquiv :=
    { toFun := fun ⟨i, w⟩ ↦ if i.val = 0 then .inl w else .inr w
      invFun := fun | .inl w => ⟨0, w⟩ | .inr w => ⟨1, w⟩
      left_inv := fun ⟨i, _⟩ ↦ by fin_cases i <;> rfl
      right_inv := fun | .inl _ => rfl | .inr _ => rfl }
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
    fin_cases i <;> fin_cases j <;> simp [disjointCopies_adj]

private lemma ncard_edgeSet_disjointCopies_two {W : Type*} (H : SimpleGraph W)
    [Finite H.edgeSet] :
    (disjointCopies 2 H).edgeSet.ncard = H.edgeSet.ncard + H.edgeSet.ncard := by
  have : Finite (H ⊕g H).edgeSet := Finite.of_equiv _ SimpleGraph.edgeSetSumEquiv.symm
  have : Finite (disjointCopies 2 H).edgeSet :=
    Finite.of_equiv _ (disjointCopiesTwoIsoSum H).mapEdgeSet.symm
  rw [← Nat.card_coe_set_eq, Nat.card_congr (disjointCopiesTwoIsoSum H).mapEdgeSet,
    Nat.card_congr SimpleGraph.edgeSetSumEquiv, Nat.card_sum, Nat.card_coe_set_eq]

private lemma ncard_edgeSet_pathGraph_succ (n : ℕ) :
    (SimpleGraph.pathGraph (n + 1)).edgeSet.ncard = n := by
  have h := (SimpleGraph.isTree_pathGraph.mpr (Nat.succ_ne_zero n)).ncard_edgeSet_add_one
  rw [Nat.card_fin] at h; exact Nat.succ_injective h

private lemma ncard_edgeSet_starGraph_option (k : ℕ) :
    (SimpleGraph.starGraph (none : Option (Fin k))).edgeSet.ncard = k := by
  have h := (SimpleGraph.isTree_starGraph (none : Option (Fin k))).ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at h
  exact Nat.succ_injective h

private lemma ncard_edgeSet_doubleStar (a b : ℕ) :
    (SimpleGraph.doubleStar a b).edgeSet.ncard = a + b + 1 := by
  have h := (SimpleGraph.isTree_doubleStar a b).ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_option, Fintype.card_option,
    Fintype.card_fin, Fintype.card_fin] at h
  omega

/-- `graphS12Plus5P3` has `20` vertices. -/
theorem natCard_graphS12Plus5P3 :
    Nat.card ((Option (Fin 1) ⊕ Option (Fin 2)) ⊕ (Σ _ : Fin 5, Fin 3)) = 20 := by
  rw [natCard_unionThreePaths_verts, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_option, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]

/-- `graphS12Plus5P3` has `14` edges. -/
theorem ncard_edgeSet_graphS12Plus5P3 : graphS12Plus5P3.edgeSet.ncard = 14 := by
  rw [graphS12Plus5P3_def, ncard_edgeSet_unionThreePaths, ncard_edgeSet_doubleStar]

/-- `graphP5Plus5P3` has `20` vertices. -/
theorem natCard_graphP5Plus5P3 : Nat.card (Fin 5 ⊕ (Σ _ : Fin 5, Fin 3)) = 20 := by
  rw [natCard_unionThreePaths_verts, Nat.card_fin]

/-- `graphP5Plus5P3` has `14` edges. -/
theorem ncard_edgeSet_graphP5Plus5P3 : graphP5Plus5P3.edgeSet.ncard = 14 := by
  rw [graphP5Plus5P3_def, ncard_edgeSet_unionThreePaths, ncard_edgeSet_pathGraph_succ]

/-- `graphS4Plus5P3` has `20` vertices. -/
theorem natCard_graphS4Plus5P3 : Nat.card (Option (Fin 4) ⊕ (Σ _ : Fin 5, Fin 3)) = 20 := by
  rw [natCard_unionThreePaths_verts, Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_fin]

/-- `graphS4Plus5P3` has `14` edges. -/
theorem ncard_edgeSet_graphS4Plus5P3 : graphS4Plus5P3.edgeSet.ncard = 14 := by
  rw [graphS4Plus5P3_def, ncard_edgeSet_unionThreePaths, ncard_edgeSet_starGraph_option]

/-- `graph2P4Plus4P3` has `20` vertices. -/
theorem natCard_graph2P4Plus4P3 :
    Nat.card ((Σ _ : Fin 2, Fin 4) ⊕ (Σ _ : Fin 4, Fin 3)) = 20 := by
  rw [natCard_unionThreePaths_verts, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]

/-- `graph2P4Plus4P3` has `14` edges. -/
theorem ncard_edgeSet_graph2P4Plus4P3 : graph2P4Plus4P3.edgeSet.ncard = 14 := by
  rw [graph2P4Plus4P3_def, ncard_edgeSet_unionThreePaths, ncard_edgeSet_disjointCopies_two,
    ncard_edgeSet_pathGraph_succ]

/-- `graph2S3Plus4P3` has `20` vertices. -/
theorem natCard_graph2S3Plus4P3 :
    Nat.card ((Σ _ : Fin 2, Option (Fin 3)) ⊕ (Σ _ : Fin 4, Fin 3)) = 20 := by
  rw [natCard_unionThreePaths_verts, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_option, Fintype.card_fin,
    smul_eq_mul]

/-- `graph2S3Plus4P3` has `14` edges. -/
theorem ncard_edgeSet_graph2S3Plus4P3 : graph2S3Plus4P3.edgeSet.ncard = 14 := by
  rw [graph2S3Plus4P3_def, ncard_edgeSet_unionThreePaths, ncard_edgeSet_disjointCopies_two,
    ncard_edgeSet_starGraph_option]

/-- `graphP4PlusS3Plus4P3` has `20` vertices. -/
theorem natCard_graphP4PlusS3Plus4P3 :
    Nat.card ((Fin 4 ⊕ Option (Fin 3)) ⊕ (Σ _ : Fin 4, Fin 3)) = 20 := by
  rw [natCard_unionThreePaths_verts, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_option, Fintype.card_fin, Fintype.card_fin]

/-- `graphP4PlusS3Plus4P3` has `14` edges. -/
theorem ncard_edgeSet_graphP4PlusS3Plus4P3 : graphP4PlusS3Plus4P3.edgeSet.ncard = 14 := by
  rw [graphP4PlusS3Plus4P3_def, ncard_edgeSet_unionThreePaths, ← Nat.card_coe_set_eq,
    Nat.card_congr SimpleGraph.edgeSetSumEquiv, Nat.card_sum, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq, ncard_edgeSet_pathGraph_succ, ncard_edgeSet_starGraph_option]

/-! ### 2. Explicit Edge-Labeling Combinators and $(1, 1)$-Antimagic Witnesses -/

private noncomputable def finPtsLabeling {V : Type*} {G : SimpleGraph V} {m n : ℕ}
    (eV : V ≃ Fin n) (pts : Fin m → Fin n × Fin n) (vals : Fin m → ℕ) :
    G.EdgeLabeling ℕ :=
  SimpleGraph.EdgeLabeling.mk
    (fun x y _ ↦
      ∑ i : Fin m, if pts i = (eV x, eV y) ∨ pts i = (eV y, eV x) then vals i else 0)
    (fun _ _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [or_comm])

private noncomputable def edgeEquivOfPts {V : Type*} {G : SimpleGraph V} [Finite G.edgeSet]
    {m n : ℕ} (hcard : G.edgeSet.ncard = m) (eV : V ≃ Fin n) (pts : Fin m → Fin n × Fin n)
    (hadj : ∀ x y : V, G.Adj x y ↔ ∃ i : Fin m, pts i = (eV x, eV y) ∨ pts i = (eV y, eV x))
    (hpts_lt : ∀ i : Fin m, (pts i).1 < (pts i).2) (hpts_inj : Function.Injective pts) :
    Fin m ≃ G.edgeSet :=
  let toF : Fin m → G.edgeSet := fun k ↦
    ⟨s(eV.symm (pts k).1, eV.symm (pts k).2),
      G.mem_edgeSet.mpr ((hadj _ _).mpr ⟨k, Or.inl (by simp)⟩)⟩
  have htoInj : Function.Injective toF := fun i j hij ↦ by
    have hs : s(eV.symm (pts i).1, eV.symm (pts i).2) =
        s(eV.symm (pts j).1, eV.symm (pts j).2) := congrArg Subtype.val hij
    rw [Sym2.eq_iff] at hs; rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hpts_inj (Prod.ext (eV.symm.injective h1) (eV.symm.injective h2))
    · have h1' := congrArg Fin.val (eV.symm.injective h1)
      have h2' := congrArg Fin.val (eV.symm.injective h2)
      have hi := Fin.lt_def.mp (hpts_lt i); have hj := Fin.lt_def.mp (hpts_lt j); omega
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr
    ⟨htoInj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard]⟩)

private lemma finPtsLabeling_apply {V : Type*} {G : SimpleGraph V} [Finite G.edgeSet]
    {m n : ℕ} (hcard : G.edgeSet.ncard = m) (eV : V ≃ Fin n) (pts : Fin m → Fin n × Fin n)
    (hadj : ∀ x y : V, G.Adj x y ↔ ∃ i : Fin m, pts i = (eV x, eV y) ∨ pts i = (eV y, eV x))
    (hpts_lt : ∀ i : Fin m, (pts i).1 < (pts i).2) (hpts_inj : Function.Injective pts)
    (vals : Fin m → ℕ) (k : Fin m) :
    finPtsLabeling eV pts vals
      (edgeEquivOfPts hcard eV pts hadj hpts_lt hpts_inj k) = vals k := by
  change (∑ i : Fin m, if pts i = (eV (eV.symm (pts k).1), eV (eV.symm (pts k).2)) ∨
      pts i = (eV (eV.symm (pts k).2), eV (eV.symm (pts k).1)) then vals i else 0) = vals k
  simp only [Equiv.apply_symm_apply]
  refine (Finset.sum_eq_single k (fun i _ hik ↦ ?_)
    (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans (by simp)
  rw [ite_eq_right_iff]; rintro (h | h)
  · exact absurd (hpts_inj h) hik
  · have hi := Fin.lt_def.mp (hpts_lt i); have hk' := Fin.lt_def.mp (hpts_lt k)
    have h1 := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h
    have h2 := congrArg (fun p : Fin n × Fin n ↦ p.2.val) h; dsimp at h1 h2; omega

private lemma inducedWeight_finPtsLabeling {V : Type*} [Finite V] {G : SimpleGraph V}
    [Finite G.edgeSet] {m n : ℕ} (eV : V ≃ Fin n) (pts : Fin m → Fin n × Fin n)
    (hadj : ∀ x y : V, G.Adj x y ↔ ∃ i : Fin m, pts i = (eV x, eV y) ∨ pts i = (eV y, eV x))
    (hpts_lt : ∀ i : Fin m, (pts i).1 < (pts i).2) (vals : Fin m → ℕ) (v : V) :
    G.inducedWeight (finPtsLabeling eV pts vals) v =
      ∑ i : Fin m, if (pts i).1 = eV v ∨ (pts i).2 = eV v then vals i else 0 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have h1 : ∑ w ∈ (G.neighborFinset v).attach,
      finPtsLabeling eV pts vals ⟨s(v, w.1),
        G.mem_edgeSet.mpr ((G.mem_neighborFinset v w.1).mp w.2)⟩ =
      ∑ w ∈ G.neighborFinset v, ∑ i : Fin m,
        if pts i = (eV v, eV w) ∨ pts i = (eV w, eV v) then vals i else 0 :=
    Finset.sum_attach (G.neighborFinset v)
      (fun w ↦ ∑ i : Fin m, if pts i = (eV v, eV w) ∨ pts i = (eV w, eV v) then vals i else 0)
  rw [SimpleGraph.inducedWeight_eq_sum_neighborFinset, h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := Fin.lt_def.mp (hpts_lt i)
  have hstep : ∀ {w₀ : V}, (pts i = (eV v, eV w₀) ∨ pts i = (eV w₀, eV v)) →
      (∀ w : V, (pts i = (eV v, eV w) ∨ pts i = (eV w, eV v)) → w = w₀) →
      (∑ w ∈ G.neighborFinset v,
        if pts i = (eV v, eV w) ∨ pts i = (eV w, eV v) then vals i else 0) = vals i := by
    intro w₀ hw₀ huniq
    have hmem : w₀ ∈ G.neighborFinset v :=
      (G.mem_neighborFinset v w₀).mpr ((hadj v w₀).mpr ⟨i, hw₀⟩)
    refine (Finset.sum_eq_single w₀ (fun w _ hne ↦ ite_eq_right_iff.mpr fun h ↦
      absurd (huniq w h) hne) (fun h ↦ absurd hmem h)).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd hw₀ h)
  by_cases h1v : (pts i).1 = eV v
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h1v) h]
    refine hstep (Or.inl (Prod.ext h1v (eV.apply_symm_apply _).symm)) fun w h ↦ ?_
    rcases h with h | h
    · exact (eV.symm_apply_eq.mpr (congrArg Prod.snd h)).symm
    · have hw1 := congrArg (fun p : Fin n × Fin n ↦ p.2.val) h
      have hw2 := congrArg Fin.val h1v; dsimp at hw1 hw2; omega
  · by_cases h2v : (pts i).2 = eV v
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr h2v) h]
      refine hstep (Or.inr (Prod.ext (eV.apply_symm_apply _).symm h2v)) fun w h ↦ ?_
      rcases h with h | h
      · have hw1 := congrArg (fun p : Fin n × Fin n ↦ p.1.val) h
        have hw2 := congrArg Fin.val h2v; dsimp at hw1 hw2; omega
      · exact (eV.symm_apply_eq.mpr (congrArg Prod.fst h)).symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨h1v, h2v⟩)]
      exact Finset.sum_eq_zero fun w _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim
        (h.elim (fun h' ↦ h1v (congrArg Prod.fst h')) (fun h' ↦ h2v (congrArg Prod.snd h')))

private lemma isArithmeticAntimagicLabeling_of_twenty_fourteen_pts {V : Type*} [Finite V]
    {G : SimpleGraph V} (hV : Nat.card V = 20) (hE : G.edgeSet.ncard = 14)
    (eV : V ≃ Fin 20) (pts : Fin 14 → Fin 20 × Fin 20)
    (hadj : ∀ x y : V, G.Adj x y ↔ ∃ i : Fin 14, pts i = (eV x, eV y) ∨ pts i = (eV y, eV x))
    (hpts_lt : ∀ i : Fin 14, (pts i).1 < (pts i).2) (hpts_inj : Function.Injective pts)
    (hcov : ∀ a : Fin 20, ∃ i : Fin 14, (pts i).1 = a ∨ (pts i).2 = a)
    (vals : Fin 14 → ℕ) (wvals : Fin 20 → ℕ)
    (hw_sum : ∀ a : Fin 20,
      (∑ i : Fin 14, if (pts i).1 = a ∨ (pts i).2 = a then vals i else 0) = wvals a)
    (hvals_bds : ∀ i : Fin 14, 1 ≤ vals i ∧ vals i ≤ 14)
    (hvals_surj : ∀ k : Fin 14, ∃ i : Fin 14, vals i = k.val + 1)
    (hw_bds : ∀ i : Fin 20, 1 ≤ wvals i ∧ wvals i ≤ 20)
    (hw_surj : ∀ k : Fin 20, ∃ i : Fin 20, wvals i = k.val + 1) :
    G.IsArithmeticAntimagicLabeling 1 1 (finPtsLabeling eV pts vals) := by
  have hnoIso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
    obtain ⟨i, hi | hi⟩ := hcov (eV v)
    · exact ⟨eV.symm (pts i).2, (hadj _ _).mpr ⟨i, Or.inl (Prod.ext hi (by simp))⟩⟩
    · exact ⟨eV.symm (pts i).1, (hadj _ _).mpr ⟨i, Or.inr (Prod.ext (by simp) hi)⟩⟩
  have : Finite G.edgeSet := Finite.of_equiv _ (edgeEquivOfPts hE eV pts hadj hpts_lt hpts_inj)
  let eE : Fin 14 ≃ G.edgeSet := edgeEquivOfPts hE eV pts hadj hpts_lt hpts_inj
  let f := finPtsLabeling (G := G) eV pts vals
  have fin_inj : ∀ {k : ℕ} (u : Fin k → ℕ),
      (∀ i, 1 ≤ u i ∧ u i ≤ k) → (∀ j : Fin k, ∃ i, u i = j.val + 1) → Function.Injective u :=
    fun {k} u hb hs ↦ by
      let g : Fin k → Fin k := fun i ↦ ⟨u i - 1, by have ⟨h1, h2⟩ := hb i; omega⟩
      have hgi : Function.Injective g := Finite.injective_iff_surjective.mpr fun j ↦
        let ⟨i, hi⟩ := hs j; ⟨i, Fin.ext (by dsimp [g]; omega)⟩
      intro a b hab
      exact hgi (Fin.ext (by have := (hb a).1; have := (hb b).1; dsimp [g]; omega))
  have hbij_vals : Set.BijOn vals Set.univ (Set.Icc 1 14) :=
    ⟨fun i _ ↦ hvals_bds i, fun _ _ _ _ h ↦ fin_inj vals hvals_bds hvals_surj h, fun k ⟨_, _⟩ ↦
      let ⟨i, hi⟩ := hvals_surj ⟨k - 1, by omega⟩; ⟨i, Set.mem_univ i, by dsimp at hi; omega⟩⟩
  have hbij_f : G.IsBijectiveEdgeLabeling f := by
    rw [SimpleGraph.isBijectiveEdgeLabeling_iff, hE]
    have hcomp : (f : G.edgeSet → ℕ) = vals ∘ eE.symm := funext fun e ↦ by
      rw [Function.comp_apply, ← finPtsLabeling_apply hE eV pts hadj hpts_lt hpts_inj vals
        (eE.symm e), Equiv.apply_symm_apply]
    rw [hcomp]; exact hbij_vals.comp eE.symm.bijective.bijOn_univ
  have hinj_w : Function.Injective (G.inducedWeight f) := fun u v huv ↦ by
    rw [inducedWeight_finPtsLabeling eV pts hadj hpts_lt, hw_sum (eV u),
      inducedWeight_finPtsLabeling eV pts hadj hpts_lt, hw_sum (eV v)] at huv
    exact eV.injective (fin_inj wvals hw_bds hw_surj huv)
  exact SimpleGraph.IsAntimagicLabeling.isArithmeticAntimagicLabeling_one_one_of_card_eq
    ⟨hbij_f, hinj_w⟩ hnoIso (by rw [hV, hE])

private def finAddEquiv (a b : ℕ) : Fin (a + b) ≃ Fin a ⊕ Fin b where
  toFun k := if h : k.val < a then .inl ⟨k.val, h⟩ else .inr ⟨k.val - a, by omega⟩
  invFun | .inl i => ⟨i.val, by omega⟩ | .inr j => ⟨a + j.val, by omega⟩
  left_inv k := Fin.ext (by by_cases h : k.val < a <;> simp [h]; omega)
  right_inv
    | .inl _ => by simp
    | .inr j => by have := j.isLt; simp [show ¬ a + j.val < a by omega]

private def optionFinEquiv {k : ℕ} : Option (Fin k) ≃ Fin (k + 1) where
  toFun | none => 0 | some i => ⟨i.val + 1, by omega⟩
  invFun j := if h : j.val = 0 then none else some ⟨j.val - 1, by omega⟩
  left_inv | none => rfl | some _ => by simp
  right_inv j := Fin.ext (by by_cases h : j.val = 0 <;> simp [h]; omega)

private def ptsPath (n : ℕ) : Fin n → Fin (n + 1) × Fin (n + 1) :=
  fun i ↦ (⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)

private lemma hadj_ptsPath (n : ℕ) (x y : Fin (n + 1)) :
    (SimpleGraph.pathGraph (n + 1)).Adj x y ↔
      ∃ i : Fin n, ptsPath n i = (x, y) ∨ ptsPath n i = (y, x) := by
  rw [SimpleGraph.pathGraph_adj]
  refine ⟨fun h ↦ h.elim
    (fun hxy ↦ ⟨⟨x.val, by omega⟩, Or.inl (Prod.ext (Fin.ext rfl) (Fin.ext hxy))⟩)
    (fun hyx ↦ ⟨⟨y.val, by omega⟩, Or.inr (Prod.ext (Fin.ext rfl) (Fin.ext hyx))⟩), ?_⟩
  rintro ⟨i, hi | hi⟩ <;> · simp only [ptsPath, Prod.mk.injEq, Fin.ext_iff] at hi; omega

private def ptsStar (k : ℕ) : Fin k → Fin (k + 1) × Fin (k + 1) :=
  fun i ↦ (0, ⟨i.val + 1, by omega⟩)

private lemma hadj_ptsStar (k : ℕ) (x y : Option (Fin k)) :
    (SimpleGraph.starGraph (none : Option (Fin k))).Adj x y ↔
      ∃ i : Fin k, ptsStar k i = (optionFinEquiv x, optionFinEquiv y) ∨
        ptsStar k i = (optionFinEquiv y, optionFinEquiv x) := by
  rw [SimpleGraph.starGraph_adj]
  rcases x with _ | i <;> rcases y with _ | j
  · simp [optionFinEquiv, ptsStar]
  · refine ⟨fun _ ↦ ⟨j, Or.inl (Prod.ext rfl rfl)⟩, fun _ ↦ ⟨by simp, Or.inl rfl⟩⟩
  · refine ⟨fun _ ↦ ⟨i, Or.inr (Prod.ext rfl rfl)⟩, fun _ ↦ ⟨by simp, Or.inr rfl⟩⟩
  · simp only [ne_eq, Option.some.injEq, reduceCtorEq, or_self, and_false, false_iff, not_exists]
    intro a h; rcases h with h | h <;> exact absurd
      (congrArg (fun p : Fin (k + 1) × _ ↦ p.1.val) h) (by simp [ptsStar, optionFinEquiv])

private def threePathsVertEquiv (c : ℕ) : (Σ _ : Fin c, Fin 3) ≃ Fin (3 * c) where
  toFun p := ⟨3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  invFun k := ⟨⟨k.val / 3, by omega⟩, ⟨k.val % 3, Nat.mod_lt _ (by decide)⟩⟩
  left_inv := fun ⟨i, u⟩ ↦ by
    have := u.isLt
    exact Sigma.ext (Fin.ext (by dsimp; omega)) (heq_of_eq (Fin.ext (by dsimp; omega)))
  right_inv k := Fin.ext (by dsimp; omega)

private def ptsThreePaths (c : ℕ) : Fin (2 * c) → Fin (3 * c) × Fin (3 * c) :=
  fun k ↦ (⟨3 * (k.val / 2) + k.val % 2, by omega⟩, ⟨3 * (k.val / 2) + k.val % 2 + 1, by omega⟩)

private lemma hadj_ptsThreePaths (c : ℕ) (x y : Σ _ : Fin c, Fin 3) :
    (disjointCopies c (SimpleGraph.pathGraph 3)).Adj x y ↔
      ∃ k : Fin (2 * c),
        ptsThreePaths c k = (threePathsVertEquiv c x, threePathsVertEquiv c y) ∨
          ptsThreePaths c k = (threePathsVertEquiv c y, threePathsVertEquiv c x) := by
  rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
  rw [disjointCopies_adj, SimpleGraph.pathGraph_adj]; dsimp only
  have hi := i.isLt; have hj := j.isLt; have hu := u.isLt; have hv := v.isLt
  refine ⟨fun ⟨hij, huv⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · subst hij
    rcases huv with huv | huv
    · refine ⟨⟨2 * i.val + u.val, by omega⟩, Or.inl ?_⟩
      simp only [ptsThreePaths, threePathsVertEquiv, Prod.mk.injEq, Fin.ext_iff]; dsimp; omega
    · refine ⟨⟨2 * i.val + v.val, by omega⟩, Or.inr ?_⟩
      simp only [ptsThreePaths, threePathsVertEquiv, Prod.mk.injEq, Fin.ext_iff]; dsimp; omega
  · have hk' := k.isLt
    rcases hk with hk | hk <;>
      · simp only [ptsThreePaths, threePathsVertEquiv, Prod.mk.injEq, Fin.ext_iff] at hk
        dsimp at hk; exact ⟨Fin.ext (by omega), by omega⟩

private def sumVertEquiv {V₁ V₂ : Type*} {n₁ n₂ : ℕ} (e₁ : V₁ ≃ Fin n₁) (e₂ : V₂ ≃ Fin n₂) :
    (V₁ ⊕ V₂) ≃ Fin (n₁ + n₂) :=
  (Equiv.sumCongr e₁ e₂).trans (finAddEquiv n₁ n₂).symm

private def ptsSum {m₁ m₂ n₁ n₂ : ℕ} (p₁ : Fin m₁ → Fin n₁ × Fin n₁)
    (p₂ : Fin m₂ → Fin n₂ × Fin n₂) (k : Fin (m₁ + m₂)) : Fin (n₁ + n₂) × Fin (n₁ + n₂) :=
  if h : k.val < m₁ then
    (⟨(p₁ ⟨k.val, h⟩).1.val, by have := (p₁ ⟨k.val, h⟩).1.isLt; omega⟩,
     ⟨(p₁ ⟨k.val, h⟩).2.val, by have := (p₁ ⟨k.val, h⟩).2.isLt; omega⟩)
  else
    (⟨n₁ + (p₂ ⟨k.val - m₁, by omega⟩).1.val,
      by have := (p₂ ⟨k.val - m₁, by omega⟩).1.isLt; omega⟩,
     ⟨n₁ + (p₂ ⟨k.val - m₁, by omega⟩).2.val,
      by have := (p₂ ⟨k.val - m₁, by omega⟩).2.isLt; omega⟩)

private lemma ptsSum_lt {m₁ m₂ n₁ n₂ : ℕ} (p₁ : Fin m₁ → Fin n₁ × Fin n₁)
    (p₂ : Fin m₂ → Fin n₂ × Fin n₂) {k : Fin (m₁ + m₂)} (hk : k.val < m₁) :
    ptsSum p₁ p₂ k = (⟨(p₁ ⟨k.val, hk⟩).1.val, by have := (p₁ ⟨k.val, hk⟩).1.isLt; omega⟩,
      ⟨(p₁ ⟨k.val, hk⟩).2.val, by have := (p₁ ⟨k.val, hk⟩).2.isLt; omega⟩) := by
  simp [ptsSum, hk]

private lemma ptsSum_ge {m₁ m₂ n₁ n₂ : ℕ} (p₁ : Fin m₁ → Fin n₁ × Fin n₁)
    (p₂ : Fin m₂ → Fin n₂ × Fin n₂) {k : Fin (m₁ + m₂)} (hk : ¬ k.val < m₁) :
    ptsSum p₁ p₂ k =
      (⟨n₁ + (p₂ ⟨k.val - m₁, by omega⟩).1.val,
        by have := (p₂ ⟨k.val - m₁, by omega⟩).1.isLt; omega⟩,
       ⟨n₁ + (p₂ ⟨k.val - m₁, by omega⟩).2.val,
        by have := (p₂ ⟨k.val - m₁, by omega⟩).2.isLt; omega⟩) := by simp [ptsSum, hk]

private lemma ptsSum_ne_cross {m₁ m₂ n₁ n₂ : ℕ} (p₁ : Fin m₁ → Fin n₁ × Fin n₁)
    (p₂ : Fin m₂ → Fin n₂ × Fin n₂) (a : Fin n₁) (b : Fin n₂) (k : Fin (m₁ + m₂)) :
    ¬ (ptsSum p₁ p₂ k = (⟨a.val, by omega⟩, ⟨n₁ + b.val, by omega⟩) ∨
       ptsSum p₁ p₂ k = (⟨n₁ + b.val, by omega⟩, ⟨a.val, by omega⟩)) := by
  by_cases hk : k.val < m₁
  · rw [ptsSum_lt p₁ p₂ hk]; simp only [Prod.mk.injEq, Fin.ext_iff]
    have := (p₁ ⟨k.val, hk⟩).1.isLt; have := (p₁ ⟨k.val, hk⟩).2.isLt
    rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega
  · rw [ptsSum_ge p₁ p₂ hk]; simp only [Prod.mk.injEq, Fin.ext_iff]
    have := a.isLt; rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega

private lemma hadj_ptsSum {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {m₁ m₂ n₁ n₂ : ℕ} {e₁ : V₁ ≃ Fin n₁} {e₂ : V₂ ≃ Fin n₂}
    {p₁ : Fin m₁ → Fin n₁ × Fin n₁} {p₂ : Fin m₂ → Fin n₂ × Fin n₂}
    (h₁ : ∀ x y : V₁, G₁.Adj x y ↔ ∃ i : Fin m₁, p₁ i = (e₁ x, e₁ y) ∨ p₁ i = (e₁ y, e₁ x))
    (h₂ : ∀ x y : V₂, G₂.Adj x y ↔ ∃ j : Fin m₂, p₂ j = (e₂ x, e₂ y) ∨ p₂ j = (e₂ y, e₂ x))
    (x y : V₁ ⊕ V₂) :
    (G₁ ⊕g G₂).Adj x y ↔ ∃ k : Fin (m₁ + m₂),
      ptsSum p₁ p₂ k = (sumVertEquiv e₁ e₂ x, sumVertEquiv e₁ e₂ y) ∨
        ptsSum p₁ p₂ k = (sumVertEquiv e₁ e₂ y, sumVertEquiv e₁ e₂ x) := by
  have he1 : ∀ v : V₁, (sumVertEquiv e₁ e₂ (.inl v)).val = (e₁ v).val := fun _ ↦ rfl
  have he2 : ∀ w : V₂, (sumVertEquiv e₁ e₂ (.inr w)).val = n₁ + (e₂ w).val := fun _ ↦ rfl
  rcases x with x₁ | x₂ <;> rcases y with y₁ | y₂
  · rw [SimpleGraph.sum_adj_inl, h₁]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.val, by omega⟩, ?_⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    · rw [ptsSum_lt p₁ p₂ i.isLt]; simp only [Prod.mk.injEq, Fin.ext_iff, he1]
      rcases hi with hi | hi <;> [left; right] <;>
        exact ⟨congrArg (fun p ↦ p.1.val) hi, congrArg (fun p ↦ p.2.val) hi⟩
    · by_cases hkm : k.val < m₁
      · rw [ptsSum_lt p₁ p₂ hkm] at hk; simp only [Prod.mk.injEq, Fin.ext_iff, he1] at hk
        exact ⟨⟨k.val, hkm⟩, hk.elim (fun h ↦ Or.inl (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))
          (fun h ↦ Or.inr (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))⟩
      · exfalso; rw [ptsSum_ge p₁ p₂ hkm] at hk
        simp only [Prod.mk.injEq, Fin.ext_iff, he1] at hk
        have := (e₁ x₁).isLt; have := (e₁ y₁).isLt; rcases hk with h | h <;> omega
  · exact ⟨fun h ↦ absurd h (SimpleGraph.not_adj_sum_inl_inr x₁ y₂),
      fun ⟨k, hk⟩ ↦ False.elim (ptsSum_ne_cross p₁ p₂ (e₁ x₁) (e₂ y₂) k hk)⟩
  · exact ⟨fun h ↦ absurd h.symm (SimpleGraph.not_adj_sum_inl_inr y₁ x₂),
      fun ⟨k, hk⟩ ↦ False.elim (ptsSum_ne_cross p₁ p₂ (e₁ y₁) (e₂ x₂) k (hk.elim Or.inr Or.inl))⟩
  · rw [SimpleGraph.sum_adj_inr, h₂]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨⟨m₁ + j.val, by omega⟩, ?_⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    · rw [ptsSum_ge p₁ p₂ (show ¬ m₁ + j.val < m₁ by omega)]
      have hsub : (⟨m₁ + j.val - m₁, by omega⟩ : Fin m₂) = j := Fin.ext (by dsimp; omega)
      simp only [Prod.mk.injEq, Fin.ext_iff, he2, hsub]
      rcases hj with hj | hj <;> [left; right] <;> simp [hj]
    · by_cases hkm : k.val < m₁
      · rw [ptsSum_lt p₁ p₂ hkm] at hk; simp only [Prod.mk.injEq, Fin.ext_iff, he2] at hk
        have := (p₁ ⟨k.val, hkm⟩).1.isLt; rcases hk with h | h <;> omega
      · rw [ptsSum_ge p₁ p₂ hkm] at hk; simp only [Prod.mk.injEq, Fin.ext_iff, he2] at hk
        refine ⟨⟨k.val - m₁, by omega⟩, ?_⟩
        rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;>
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

private lemma hadj_ptsUnionThreePaths {W : Type*} {H : SimpleGraph W} {mL nL c : ℕ}
    {eL : W ≃ Fin nL} {ptsL : Fin mL → Fin nL × Fin nL}
    (hL : ∀ x y : W, H.Adj x y ↔ ∃ i : Fin mL, ptsL i = (eL x, eL y) ∨ ptsL i = (eL y, eL x))
    (x y : W ⊕ (Σ _ : Fin c, Fin 3)) :
    (unionThreePaths H c).Adj x y ↔ ∃ k : Fin (mL + 2 * c),
      ptsSum ptsL (ptsThreePaths c) k =
        (sumVertEquiv eL (threePathsVertEquiv c) x, sumVertEquiv eL (threePathsVertEquiv c) y) ∨
      ptsSum ptsL (ptsThreePaths c) k =
        (sumVertEquiv eL (threePathsVertEquiv c) y, sumVertEquiv eL (threePathsVertEquiv c) x)
    := by
  rw [unionThreePaths_def]; exact hadj_ptsSum hL (hadj_ptsThreePaths c) x y

private lemma hadj_disjointCopies_two {W : Type*} {H : SimpleGraph W} {m n : ℕ}
    (e : W ≃ Fin n) {p : Fin m → Fin n × Fin n}
    (hp : ∀ x y : W, H.Adj x y ↔ ∃ i : Fin m, p i = (e x, e y) ∨ p i = (e y, e x))
    {e2 : (Σ _ : Fin 2, W) ≃ Fin (n + n)}
    (he2 : e2 = (disjointCopiesTwoIsoSum H).toEquiv.trans (sumVertEquiv e e))
    (x y : Σ _ : Fin 2, W) :
    (disjointCopies 2 H).Adj x y ↔ ∃ k : Fin (m + m),
      ptsSum p p k = (e2 x, e2 y) ∨ ptsSum p p k = (e2 y, e2 x) := by
  subst he2; rw [← (disjointCopiesTwoIsoSum H).map_rel_iff']; exact hadj_ptsSum hp hp _ _

private def vertEquivS12 : (Option (Fin 1) ⊕ Option (Fin 2)) ≃ Fin 5 where
  toFun
    | .inl (some _) => 0 | .inl none => 1 | .inr none => 2
    | .inr (some j) => if j.val = 0 then 3 else 4
  invFun
    | 0 => .inl (some 0) | 1 => .inl none | 2 => .inr none
    | 3 => .inr (some 0) | 4 => .inr (some 1)
  left_inv
    | .inl (some i) => by fin_cases i; rfl
    | .inl none | .inr none => rfl
    | .inr (some j) => by fin_cases j <;> rfl
  right_inv k := by fin_cases k <;> rfl

private def ptsS12 : Fin 4 → Fin 5 × Fin 5 := ![(0, 1), (1, 2), (2, 3), (2, 4)]

private lemma hadj_ptsS12 (x y : Option (Fin 1) ⊕ Option (Fin 2)) :
    (SimpleGraph.doubleStar 1 2).Adj x y ↔ ∃ i : Fin 4,
      ptsS12 i = (vertEquivS12 x, vertEquivS12 y) ∨
        ptsS12 i = (vertEquivS12 y, vertEquivS12 x) := by
  rcases x with (_ | a) | (_ | b) <;> rcases y with (_ | a') | (_ | b')
  all_goals
    ((try fin_cases a); (try fin_cases a'); (try fin_cases b) <;> (try fin_cases b'))
  all_goals simp [vertEquivS12, ptsS12, Fin.exists_fin_succ]

private def edgesVecS12 : Fin 14 → ℕ := ![13, 3, 8, 9, 1, 2, 4, 11, 7, 10, 6, 12, 5, 14]
private def weightsVecS12 : Fin 20 → ℕ :=
  ![13, 16, 20, 8, 9, 1, 3, 2, 4, 15, 11, 7, 17, 10, 6, 18, 12, 5, 19, 14]

/-- Explicit $(1, 1)$-antimagic edge labeling of `graphS12Plus5P3`. -/
noncomputable def labelingS12Plus5P3 : graphS12Plus5P3.EdgeLabeling ℕ :=
  finPtsLabeling (sumVertEquiv vertEquivS12 (threePathsVertEquiv 5))
    (ptsSum ptsS12 (ptsThreePaths 5)) edgesVecS12

/-- `labelingS12Plus5P3` is a $(1, 1)$-antimagic edge labeling of `graphS12Plus5P3`. -/
theorem isArithmeticAntimagicLabeling_labelingS12Plus5P3 :
    graphS12Plus5P3.IsArithmeticAntimagicLabeling 1 1 labelingS12Plus5P3 := by
  dsimp only [graphS12Plus5P3, labelingS12Plus5P3]
  exact isArithmeticAntimagicLabeling_of_twenty_fourteen_pts natCard_graphS12Plus5P3
    ncard_edgeSet_graphS12Plus5P3 (sumVertEquiv vertEquivS12 (threePathsVertEquiv 5))
    (ptsSum ptsS12 (ptsThreePaths 5)) (hadj_ptsUnionThreePaths hadj_ptsS12)
    (by decide) (by decide) (by decide) edgesVecS12 weightsVecS12
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `graphS12Plus5P3` is $(1, 1)$-antimagic. -/
theorem isArithmeticAntimagic_graphS12Plus5P3 : graphS12Plus5P3.IsArithmeticAntimagic 1 1 :=
  SimpleGraph.isArithmeticAntimagic_iff.mpr
    ⟨labelingS12Plus5P3, isArithmeticAntimagicLabeling_labelingS12Plus5P3⟩

private def edgesVecP5 : Fin 14 → ℕ := ![14, 3, 12, 6, 1, 2, 4, 8, 5, 11, 9, 10, 7, 13]
private def weightsVecP5 : Fin 20 → ℕ :=
  ![14, 17, 15, 18, 6, 1, 3, 2, 4, 12, 8, 5, 16, 11, 9, 19, 10, 7, 20, 13]

/-- Explicit $(1, 1)$-antimagic edge labeling of `graphP5Plus5P3`. -/
noncomputable def labelingP5Plus5P3 : graphP5Plus5P3.EdgeLabeling ℕ :=
  finPtsLabeling (sumVertEquiv (Equiv.refl (Fin 5)) (threePathsVertEquiv 5))
    (ptsSum (ptsPath 4) (ptsThreePaths 5)) edgesVecP5

/-- `labelingP5Plus5P3` is a $(1, 1)$-antimagic edge labeling of `graphP5Plus5P3`. -/
theorem isArithmeticAntimagicLabeling_labelingP5Plus5P3 :
    graphP5Plus5P3.IsArithmeticAntimagicLabeling 1 1 labelingP5Plus5P3 := by
  dsimp only [graphP5Plus5P3, labelingP5Plus5P3]
  exact isArithmeticAntimagicLabeling_of_twenty_fourteen_pts natCard_graphP5Plus5P3
    ncard_edgeSet_graphP5Plus5P3 (sumVertEquiv (Equiv.refl (Fin 5)) (threePathsVertEquiv 5))
    (ptsSum (ptsPath 4) (ptsThreePaths 5)) (hadj_ptsUnionThreePaths (hadj_ptsPath 4))
    (by decide) (by decide) (by decide) edgesVecP5 weightsVecP5
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `graphP5Plus5P3` is $(1, 1)$-antimagic. -/
theorem isArithmeticAntimagic_graphP5Plus5P3 : graphP5Plus5P3.IsArithmeticAntimagic 1 1 :=
  SimpleGraph.isArithmeticAntimagic_iff.mpr
    ⟨labelingP5Plus5P3, isArithmeticAntimagicLabeling_labelingP5Plus5P3⟩

private def edgesVecS4 : Fin 14 → ℕ := ![1, 2, 8, 9, 4, 11, 3, 13, 7, 10, 6, 12, 5, 14]
private def weightsVecS4 : Fin 20 → ℕ :=
  ![20, 1, 2, 8, 9, 4, 15, 11, 3, 16, 13, 7, 17, 10, 6, 18, 12, 5, 19, 14]

/-- Explicit $(1, 1)$-antimagic edge labeling of `graphS4Plus5P3`. -/
noncomputable def labelingS4Plus5P3 : graphS4Plus5P3.EdgeLabeling ℕ :=
  finPtsLabeling (sumVertEquiv optionFinEquiv (threePathsVertEquiv 5))
    (ptsSum (ptsStar 4) (ptsThreePaths 5)) edgesVecS4

/-- `labelingS4Plus5P3` is a $(1, 1)$-antimagic edge labeling of `graphS4Plus5P3`. -/
theorem isArithmeticAntimagicLabeling_labelingS4Plus5P3 :
    graphS4Plus5P3.IsArithmeticAntimagicLabeling 1 1 labelingS4Plus5P3 := by
  dsimp only [graphS4Plus5P3, labelingS4Plus5P3]
  exact isArithmeticAntimagicLabeling_of_twenty_fourteen_pts natCard_graphS4Plus5P3
    ncard_edgeSet_graphS4Plus5P3 (sumVertEquiv optionFinEquiv (threePathsVertEquiv 5))
    (ptsSum (ptsStar 4) (ptsThreePaths 5)) (hadj_ptsUnionThreePaths (hadj_ptsStar 4))
    (by decide) (by decide) (by decide) edgesVecS4 weightsVecS4
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `graphS4Plus5P3` is $(1, 1)$-antimagic. -/
theorem isArithmeticAntimagic_graphS4Plus5P3 : graphS4Plus5P3.IsArithmeticAntimagic 1 1 :=
  SimpleGraph.isArithmeticAntimagic_iff.mpr
    ⟨labelingS4Plus5P3, isArithmeticAntimagicLabeling_labelingS4Plus5P3⟩

private def vertEquiv2P4 : (Σ _ : Fin 2, Fin 4) ≃ Fin 8 :=
  (disjointCopiesTwoIsoSum (SimpleGraph.pathGraph 4)).toEquiv.trans
    (sumVertEquiv (Equiv.refl (Fin 4)) (Equiv.refl (Fin 4)))

private def edgesVec2P4 : Fin 14 → ℕ := ![1, 13, 2, 3, 14, 5, 8, 12, 7, 11, 6, 10, 4, 9]
private def weightsVec2P4 : Fin 20 → ℕ :=
  ![1, 14, 15, 2, 3, 17, 19, 5, 8, 20, 12, 7, 18, 11, 6, 16, 10, 4, 13, 9]

/-- Explicit $(1, 1)$-antimagic edge labeling of `graph2P4Plus4P3`. -/
noncomputable def labeling2P4Plus4P3 : graph2P4Plus4P3.EdgeLabeling ℕ :=
  finPtsLabeling (sumVertEquiv vertEquiv2P4 (threePathsVertEquiv 4))
    (ptsSum (ptsSum (ptsPath 3) (ptsPath 3)) (ptsThreePaths 4)) edgesVec2P4

/-- `labeling2P4Plus4P3` is a $(1, 1)$-antimagic edge labeling of `graph2P4Plus4P3`. -/
theorem isArithmeticAntimagicLabeling_labeling2P4Plus4P3 :
    graph2P4Plus4P3.IsArithmeticAntimagicLabeling 1 1 labeling2P4Plus4P3 := by
  dsimp only [graph2P4Plus4P3, labeling2P4Plus4P3]
  exact isArithmeticAntimagicLabeling_of_twenty_fourteen_pts natCard_graph2P4Plus4P3
    ncard_edgeSet_graph2P4Plus4P3 (sumVertEquiv vertEquiv2P4 (threePathsVertEquiv 4))
    (ptsSum (ptsSum (ptsPath 3) (ptsPath 3)) (ptsThreePaths 4))
    (hadj_ptsUnionThreePaths
      (hadj_disjointCopies_two (Equiv.refl (Fin 4)) (hadj_ptsPath 3) rfl))
    (by decide) (by decide) (by decide) edgesVec2P4 weightsVec2P4
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `graph2P4Plus4P3` is $(1, 1)$-antimagic. -/
theorem isArithmeticAntimagic_graph2P4Plus4P3 : graph2P4Plus4P3.IsArithmeticAntimagic 1 1 :=
  SimpleGraph.isArithmeticAntimagic_iff.mpr
    ⟨labeling2P4Plus4P3, isArithmeticAntimagicLabeling_labeling2P4Plus4P3⟩

private def vertEquiv2S3 : (Σ _ : Fin 2, Option (Fin 3)) ≃ Fin 8 :=
  (disjointCopiesTwoIsoSum (SimpleGraph.starGraph (none : Option (Fin 3)))).toEquiv.trans
    (sumVertEquiv optionFinEquiv optionFinEquiv)

private def edgesVec2S3 : Fin 14 → ℕ := ![5, 14, 1, 2, 8, 9, 4, 11, 3, 13, 7, 10, 6, 12]
private def weightsVec2S3 : Fin 20 → ℕ :=
  ![20, 5, 14, 1, 19, 2, 8, 9, 4, 15, 11, 3, 16, 13, 7, 17, 10, 6, 18, 12]

/-- Explicit $(1, 1)$-antimagic edge labeling of `graph2S3Plus4P3`. -/
noncomputable def labeling2S3Plus4P3 : graph2S3Plus4P3.EdgeLabeling ℕ :=
  finPtsLabeling (sumVertEquiv vertEquiv2S3 (threePathsVertEquiv 4))
    (ptsSum (ptsSum (ptsStar 3) (ptsStar 3)) (ptsThreePaths 4)) edgesVec2S3

/-- `labeling2S3Plus4P3` is a $(1, 1)$-antimagic edge labeling of `graph2S3Plus4P3`. -/
theorem isArithmeticAntimagicLabeling_labeling2S3Plus4P3 :
    graph2S3Plus4P3.IsArithmeticAntimagicLabeling 1 1 labeling2S3Plus4P3 := by
  dsimp only [graph2S3Plus4P3, labeling2S3Plus4P3]
  exact isArithmeticAntimagicLabeling_of_twenty_fourteen_pts natCard_graph2S3Plus4P3
    ncard_edgeSet_graph2S3Plus4P3 (sumVertEquiv vertEquiv2S3 (threePathsVertEquiv 4))
    (ptsSum (ptsSum (ptsStar 3) (ptsStar 3)) (ptsThreePaths 4))
    (hadj_ptsUnionThreePaths (hadj_disjointCopies_two optionFinEquiv (hadj_ptsStar 3) rfl))
    (by decide) (by decide) (by decide) edgesVec2S3 weightsVec2S3
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `graph2S3Plus4P3` is $(1, 1)$-antimagic. -/
theorem isArithmeticAntimagic_graph2S3Plus4P3 : graph2S3Plus4P3.IsArithmeticAntimagic 1 1 :=
  SimpleGraph.isArithmeticAntimagic_iff.mpr
    ⟨labeling2S3Plus4P3, isArithmeticAntimagicLabeling_labeling2S3Plus4P3⟩

private def edgesVecP4S3 : Fin 14 → ℕ := ![1, 14, 2, 3, 7, 4, 6, 11, 5, 13, 9, 10, 8, 12]
private def weightsVecP4S3 : Fin 20 → ℕ :=
  ![1, 15, 16, 2, 14, 3, 7, 4, 6, 17, 11, 5, 18, 13, 9, 19, 10, 8, 20, 12]

/-- Explicit $(1, 1)$-antimagic edge labeling of `graphP4PlusS3Plus4P3`. -/
noncomputable def labelingP4PlusS3Plus4P3 : graphP4PlusS3Plus4P3.EdgeLabeling ℕ :=
  finPtsLabeling (sumVertEquiv (sumVertEquiv (Equiv.refl (Fin 4)) optionFinEquiv)
      (threePathsVertEquiv 4))
    (ptsSum (ptsSum (ptsPath 3) (ptsStar 3)) (ptsThreePaths 4)) edgesVecP4S3

/-- `labelingP4PlusS3Plus4P3` is a $(1, 1)$-antimagic edge labeling of `graphP4PlusS3Plus4P3`. -/
theorem isArithmeticAntimagicLabeling_labelingP4PlusS3Plus4P3 :
    graphP4PlusS3Plus4P3.IsArithmeticAntimagicLabeling 1 1 labelingP4PlusS3Plus4P3 := by
  dsimp only [graphP4PlusS3Plus4P3, labelingP4PlusS3Plus4P3]
  exact isArithmeticAntimagicLabeling_of_twenty_fourteen_pts natCard_graphP4PlusS3Plus4P3
    ncard_edgeSet_graphP4PlusS3Plus4P3
    (sumVertEquiv (sumVertEquiv (Equiv.refl (Fin 4)) optionFinEquiv) (threePathsVertEquiv 4))
    (ptsSum (ptsSum (ptsPath 3) (ptsStar 3)) (ptsThreePaths 4))
    (hadj_ptsUnionThreePaths (hadj_ptsSum (hadj_ptsPath 3) (hadj_ptsStar 3)))
    (by decide) (by decide) (by decide) edgesVecP4S3 weightsVecP4S3
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `graphP4PlusS3Plus4P3` is $(1, 1)$-antimagic. -/
theorem isArithmeticAntimagic_graphP4PlusS3Plus4P3 :
    graphP4PlusS3Plus4P3.IsArithmeticAntimagic 1 1 :=
  SimpleGraph.isArithmeticAntimagic_iff.mpr
    ⟨labelingP4PlusS3Plus4P3, isArithmeticAntimagicLabeling_labelingP4PlusS3Plus4P3⟩

/-! ### 3. Pairwise Non-Isomorphism of the Six Canonical $(20, 14)$ Graphs -/

private lemma ncard_neighborSet_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) : (G.neighborSet v).ncard = (H.neighborSet (φ v)).ncard := by
  have himg : φ '' G.neighborSet v = H.neighborSet (φ v) := by
    ext w; simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    exact ⟨fun ⟨u, hu, huw⟩ ↦ huw ▸ φ.map_adj_iff.mpr hu,
      fun hw ↦ ⟨φ.symm w, φ.map_adj_iff.mp (by simpa using hw), φ.apply_symm_apply w⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ φ.injective]

private lemma ncard_vert_ncard_neighborSet_eq_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (d : ℕ) :
    {v : V | (G.neighborSet v).ncard = d}.ncard =
      {w : W | (H.neighborSet w).ncard = d}.ncard := by
  have himg : φ '' {v : V | (G.neighborSet v).ncard = d} =
      {w : W | (H.neighborSet w).ncard = d} := by
    ext w; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (ncard_neighborSet_eq_of_iso φ v).symm.trans hv,
      fun hw ↦ ⟨φ.symm w, by rw [ncard_neighborSet_eq_of_iso φ, φ.apply_symm_apply]; exact hw,
        φ.apply_symm_apply w⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ φ.injective]

private lemma not_iso_of_exists_comp_five {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : ∃ K : G.ConnectedComponent, K.supp.ncard = 5)
    (hH : ∀ L : H.ConnectedComponent, L.supp.ncard ≤ 4) : ¬ Nonempty (G ≃g H) := by
  rintro ⟨φ⟩; obtain ⟨K, hK⟩ := hG
  have : K.supp.ncard = (φ.connectedComponentEquiv K).supp.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr (K.isoEquivSupp φ)
  have := hH (φ.connectedComponentEquiv K); omega

private lemma walk_sum_inl_reachable {α β : Type*} {A : SimpleGraph α} {B : SimpleGraph β}
    {x y : α ⊕ β} (p : (A ⊕g B).Walk x y) :
    ∀ a a', x = .inl a → y = .inl a' → A.Reachable a a' := by
  induction p with
  | nil => rintro a a' h1 h2; cases h1 ▸ h2; exact SimpleGraph.Reachable.refl a
  | @cons _ x₂ _ hx₁₂ _ ih =>
    rintro a a' rfl h3; rcases x₂ with a'' | b''
    · exact (SimpleGraph.Adj.reachable (SimpleGraph.sum_adj_inl.mp hx₁₂)).trans (ih a'' a' rfl h3)
    · exact absurd hx₁₂ (SimpleGraph.not_adj_sum_inl_inr a b'')

private lemma walk_disjointCopies_fst {c : ℕ} {W : Type*} {H : SimpleGraph W}
    {x y : Σ _ : Fin c, W} (p : (disjointCopies c H).Walk x y) : x.1 = y.1 := by
  induction p with
  | nil => rfl
  | @cons x₁ x₂ _ hx₁₂ _ ih => exact ((disjointCopies_adj x₁ x₂).mp hx₁₂).1.trans ih

private lemma exists_comp_five_unionThreePaths {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hcard : Nat.card V = 5) (c : ℕ) :
    ∃ K : (unionThreePaths G c).ConnectedComponent, K.supp.ncard = 5 := by
  obtain ⟨v₀⟩ := hG.nonempty; refine ⟨(unionThreePaths G c).connectedComponentMk (.inl v₀), ?_⟩
  have hsupp :
      ((unionThreePaths G c).connectedComponentMk (.inl v₀)).supp = Sum.inl '' Set.univ := by
    ext (v | p)
    · simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
        Set.mem_image, Set.mem_univ, Sum.inl.injEq, true_and]
      refine ⟨fun _ ↦ ⟨v, rfl⟩, fun _ ↦ ?_⟩; rw [unionThreePaths_def]
      simpa using (hG v v₀).map (SimpleGraph.Embedding.sumInl (G := G)
        (H := disjointCopies c (SimpleGraph.pathGraph 3))).toHom
    · simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
        Set.mem_image, Set.mem_univ, reduceCtorEq, and_false, exists_false, iff_false]
      rw [unionThreePaths_def]; exact fun h ↦ SimpleGraph.not_reachable_sum_inl_inr v₀ p h.symm
  rw [hsupp, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_univ, hcard]

private lemma comp_le_four_sum_inl {α β : Type*} [Finite α] {A : SimpleGraph α}
    (B : SimpleGraph β) (hA : ∀ L : A.ConnectedComponent, L.supp.ncard ≤ 4) (a : α) :
    ((A ⊕g B).connectedComponentMk (.inl a)).supp.ncard ≤ 4 := by
  have hsub : ((A ⊕g B).connectedComponentMk (.inl a)).supp ⊆
      Sum.inl '' (A.connectedComponentMk a).supp := by
    rintro (a' | b') ha' <;>
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at ha'
    · obtain ⟨q⟩ := ha'; refine ⟨a', ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
      exact walk_sum_inl_reachable q a' a rfl rfl
    · exact absurd ha'.symm (SimpleGraph.not_reachable_sum_inl_inr (G := A) (H := B) a b')
  exact (Set.ncard_le_ncard hsub).trans
    (by rw [Set.ncard_image_of_injective _ Sum.inl_injective]; exact hA _)

private lemma comp_le_four_sum_of_comp_le {α β : Type*} [Finite α] [Finite β]
    {A : SimpleGraph α} {B : SimpleGraph β}
    (hA : ∀ L : A.ConnectedComponent, L.supp.ncard ≤ 4)
    (hB : ∀ L : B.ConnectedComponent, L.supp.ncard ≤ 4) :
    ∀ K : (A ⊕g B).ConnectedComponent, K.supp.ncard ≤ 4 := fun K ↦ K.ind fun
  | .inl a => comp_le_four_sum_inl B hA a
  | .inr b => by
    have h := comp_le_four_sum_inl A hB b
    rw [← Nat.card_coe_set_eq,
      Nat.card_congr (((A ⊕g B).connectedComponentMk (.inr b)).isoEquivSupp
        (SimpleGraph.Iso.sumComm (G := A) (H := B))), Nat.card_coe_set_eq]
    exact h

private lemma comp_le_four_disjointCopies_threePaths (c : ℕ)
    (L : (disjointCopies c (SimpleGraph.pathGraph 3)).ConnectedComponent) : L.supp.ncard ≤ 4 := by
  refine L.ind fun ⟨i, u⟩ ↦ ?_
  have hsub : ((disjointCopies c (SimpleGraph.pathGraph 3)).connectedComponentMk ⟨i, u⟩).supp ⊆
      (fun q : Fin 3 ↦ (⟨i, q⟩ : Σ _ : Fin c, Fin 3)) '' Set.univ := by
    rintro ⟨j, q⟩ hj
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hj
    obtain ⟨p⟩ := hj; obtain rfl : j = i := walk_disjointCopies_fst p
    exact ⟨q, Set.mem_univ q, rfl⟩
  exact (Set.ncard_le_ncard hsub).trans (by
    rw [Set.ncard_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Set.ncard_univ, Nat.card_fin]; omega)

private lemma comp_le_four_of_card_le {W : Type*} [Finite W] {H : SimpleGraph W}
    (hW : Nat.card W ≤ 4) (L : H.ConnectedComponent) : L.supp.ncard ≤ 4 :=
  (Set.ncard_le_ncard (Set.subset_univ L.supp)).trans (by rw [Set.ncard_univ]; exact hW)

private lemma comp_le_four_disjointCopies_two {W : Type*} [Finite W] {H : SimpleGraph W}
    (hW : Nat.card W ≤ 4) (L : (disjointCopies 2 H).ConnectedComponent) : L.supp.ncard ≤ 4 := by
  have hL := comp_le_four_sum_of_comp_le (comp_le_four_of_card_le (H := H) hW)
    (comp_le_four_of_card_le (H := H) hW) ((disjointCopiesTwoIsoSum H).connectedComponentEquiv L)
  rw [← Nat.card_coe_set_eq, Nat.card_congr (L.isoEquivSupp (disjointCopiesTwoIsoSum H)),
    Nat.card_coe_set_eq]; exact hL

private lemma ncard_neighborSet_unionThreePaths_inr_le_two {V : Type*} (G : SimpleGraph V) (c : ℕ)
    (p : Σ _ : Fin c, Fin 3) : ((unionThreePaths G c).neighborSet (.inr p)).ncard ≤ 2 := by
  rcases p with ⟨i, u⟩
  have hsub : (unionThreePaths G c).neighborSet (.inr ⟨i, u⟩) ⊆
      (fun k : Fin 2 ↦ (Sum.inr ⟨i, if u.val = 1 then (if k.val = 0 then 0 else 2) else 1⟩ :
        V ⊕ (Σ _ : Fin c, Fin 3))) '' Set.univ := by
    rintro (v | ⟨j, w⟩) hw
    · rw [unionThreePaths_def, SimpleGraph.mem_neighborSet] at hw
      exact absurd hw.symm (SimpleGraph.not_adj_sum_inl_inr v (⟨i, u⟩ : Σ _ : Fin c, Fin 3))
    · rw [unionThreePaths_def, SimpleGraph.mem_neighborSet, SimpleGraph.sum_adj_inr,
        disjointCopies_adj, SimpleGraph.pathGraph_adj] at hw
      obtain ⟨hji, huv⟩ := hw; dsimp at hji; subst hji
      fin_cases u <;> fin_cases w <;> simp at huv <;>
        first | exact ⟨0, Set.mem_univ _, rfl⟩ | exact ⟨1, Set.mem_univ _, rfl⟩
  exact (Set.ncard_le_ncard hsub).trans
    ((Set.ncard_image_le (Set.toFinite Set.univ)).trans (by rw [Set.ncard_univ, Nat.card_fin]))

private lemma ncard_vert_deg_unionThreePaths {V : Type*} (G : SimpleGraph V) (c : ℕ) {d : ℕ}
    (hd : 3 ≤ d) :
    {x : V ⊕ (Σ _ : Fin c, Fin 3) | ((unionThreePaths G c).neighborSet x).ncard = d}.ncard =
      {v : V | (G.neighborSet v).ncard = d}.ncard := by
  have himg : Sum.inl '' {v : V | (G.neighborSet v).ncard = d} =
      {x : V ⊕ (Σ _ : Fin c, Fin 3) | ((unionThreePaths G c).neighborSet x).ncard = d} := by
    ext (v | p)
    · simp only [Set.mem_image, Set.mem_ofPred_eq, Sum.inl.injEq, exists_eq_right]
      rw [unionThreePaths_def, SimpleGraph.neighborSet_sum_inl,
        Set.ncard_image_of_injective _ Sum.inl_injective]
    · simp only [Set.mem_image, Set.mem_ofPred_eq, reduceCtorEq, and_false, exists_false,
        false_iff]
      have := ncard_neighborSet_unionThreePaths_inr_le_two G c p; omega
  rw [← himg, Set.ncard_image_of_injective _ Sum.inl_injective]

private lemma ncard_neighborSet_doubleStar12_eq {x : Option (Fin 1) ⊕ Option (Fin 2)} :
    ((SimpleGraph.doubleStar 1 2).neighborSet x).ncard =
      match x with
      | .inl none => 2 | .inl (some _) => 1 | .inr none => 3 | .inr (some _) => 1 := by
  classical
  rw [SimpleGraph.ncard_neighborSet]
  rcases x with (_ | i) | (_ | j)
  · exact SimpleGraph.degree_doubleStar_inl_none 1 2
  · exact SimpleGraph.degree_doubleStar_inl_some 1 2 i
  · exact SimpleGraph.degree_doubleStar_inr_none 1 2
  · exact SimpleGraph.degree_doubleStar_inr_some 1 2 j

private lemma ncard_neighborSet_pathGraph_le_two {n : ℕ} (v : Fin n) :
    ((SimpleGraph.pathGraph n).neighborSet v).ncard ≤ 2 := by
  have hsub : (SimpleGraph.pathGraph n).neighborSet v ⊆
      ({⟨v.val - 1, by omega⟩, ⟨min (v.val + 1) (n - 1), by omega⟩} : Set (Fin n)) := by
    intro w hw
    rcases SimpleGraph.pathGraph_adj.mp ((SimpleGraph.mem_neighborSet _ _ _).mp hw) with h | h
    · exact Or.inr (Fin.ext (by have := w.isLt; dsimp; omega))
    · exact Or.inl (Fin.ext (by dsimp; omega))
  exact (Set.ncard_le_ncard hsub).trans
    ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))

private lemma ncard_neighborSet_starGraph_option_eq {k : ℕ} (x : Option (Fin k)) :
    ((SimpleGraph.starGraph (none : Option (Fin k))).neighborSet x).ncard =
      match x with | none => k | some _ => 1 := by
  classical
  rw [SimpleGraph.ncard_neighborSet]
  rcases x with _ | _
  · rw [SimpleGraph.degree_starGraph_center, Fintype.card_option, Fintype.card_fin]; rfl
  · exact SimpleGraph.degree_starGraph_of_ne_center (by simp)

private lemma ncard_vert_deg_sum {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (d : ℕ) :
    {x : V ⊕ W | ((G ⊕g H).neighborSet x).ncard = d}.ncard =
      {v : V | (G.neighborSet v).ncard = d}.ncard +
        {w : W | (H.neighborSet w).ncard = d}.ncard := by
  have hunion : {x : V ⊕ W | ((G ⊕g H).neighborSet x).ncard = d} =
      (Sum.inl '' {v : V | (G.neighborSet v).ncard = d}) ∪
        (Sum.inr '' {w : W | (H.neighborSet w).ncard = d}) := by
    ext (v | w) <;> simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Sum.inl.injEq,
      Sum.inr.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, or_false, false_or]
    · rw [SimpleGraph.neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]
    · rw [SimpleGraph.neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective]
  have hdisj : Disjoint (Sum.inl '' {v : V | (G.neighborSet v).ncard = d})
      (Sum.inr '' {w : W | (H.neighborSet w).ncard = d}) := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; cases h
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

private lemma ncard_vert_deg_disjointCopies_two {W : Type*} [Finite W]
    (H : SimpleGraph W) (d : ℕ) :
    {x : Σ _ : Fin 2, W | ((disjointCopies 2 H).neighborSet x).ncard = d}.ncard =
      {w : W | (H.neighborSet w).ncard = d}.ncard +
        {w : W | (H.neighborSet w).ncard = d}.ncard := by
  rw [ncard_vert_ncard_neighborSet_eq_of_iso (disjointCopiesTwoIsoSum H) d, ncard_vert_deg_sum]

private lemma ncard_vert_deg_pathGraph_eq_zero (n : ℕ) {d : ℕ} (hd : 3 ≤ d) :
    {v : Fin n | ((SimpleGraph.pathGraph n).neighborSet v).ncard = d}.ncard = 0 := by
  have hempty : {v : Fin n | ((SimpleGraph.pathGraph n).neighborSet v).ncard = d} = ∅ := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have := ncard_neighborSet_pathGraph_le_two v; omega
  rw [hempty, Set.ncard_empty]

private lemma ncard_vert_deg_starGraph_option (k : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    {x : Option (Fin k) |
      ((SimpleGraph.starGraph (none : Option (Fin k))).neighborSet x).ncard = d}.ncard =
      if k = d then 1 else 0 := by
  by_cases hkd : k = d
  · subst hkd
    have hs : {x : Option (Fin k) |
        ((SimpleGraph.starGraph (none : Option (Fin k))).neighborSet x).ncard = k} = {none} := by
      ext (_ | i) <;> simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
        ncard_neighborSet_starGraph_option_eq, reduceCtorEq, iff_false]; omega
    rw [hs, Set.ncard_singleton, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · have he : {x : Option (Fin k) |
        ((SimpleGraph.starGraph (none : Option (Fin k))).neighborSet x).ncard = d} = ∅ := by
      ext (_ | i) <;> simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        ncard_neighborSet_starGraph_option_eq]
      · exact hkd
      · omega
    rw [he, Set.ncard_empty, ite_eq_right_iff.mpr fun h ↦ absurd h hkd]

private lemma ncard_vert_deg_doubleStar12 {d : ℕ} (hd : 3 ≤ d) :
    {x : Option (Fin 1) ⊕ Option (Fin 2) |
      ((SimpleGraph.doubleStar 1 2).neighborSet x).ncard = d}.ncard =
      if d = 3 then 1 else 0 := by
  by_cases hd3 : d = 3
  · subst hd3
    have hs : {x : Option (Fin 1) ⊕ Option (Fin 2) |
        ((SimpleGraph.doubleStar 1 2).neighborSet x).ncard = 3} = {.inr none} := by
      ext ((_ | _) | (_ | _)) <;> simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
        ncard_neighborSet_doubleStar12_eq] <;> simp
    rw [hs, Set.ncard_singleton]; rfl
  · have he : {x : Option (Fin 1) ⊕ Option (Fin 2) |
        ((SimpleGraph.doubleStar 1 2).neighborSet x).ncard = d} = ∅ := by
      ext ((_ | _) | (_ | _)) <;> simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, ncard_neighborSet_doubleStar12_eq] <;> omega
    rw [he, Set.ncard_empty, ite_eq_right_iff.mpr fun h ↦ absurd h hd3]

private lemma not_iso_of_deg_ne {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : {v | (G.neighborSet v).ncard = 3}.ncard ≠ {w | (H.neighborSet w).ncard = 3}.ncard ∨
      {v | (G.neighborSet v).ncard = 4}.ncard ≠ {w | (H.neighborSet w).ncard = 4}.ncard) :
    ¬ Nonempty (G ≃g H) := by
  rintro ⟨φ⟩; rcases h with h3 | h4
  · exact h3 (ncard_vert_ncard_neighborSet_eq_of_iso φ 3)
  · exact h4 (ncard_vert_ncard_neighborSet_eq_of_iso φ 4)

/-- The six canonical $(1, 1)$-antimagic graphs on $20$ vertices and $14$ edges are pairwise
non-isomorphic. -/
theorem pairwise_not_nonempty_iso_twentyFourteen :
    ¬ Nonempty (graphS12Plus5P3 ≃g graphP5Plus5P3) ∧
    ¬ Nonempty (graphS12Plus5P3 ≃g graphS4Plus5P3) ∧
    ¬ Nonempty (graphS12Plus5P3 ≃g graph2P4Plus4P3) ∧
    ¬ Nonempty (graphS12Plus5P3 ≃g graph2S3Plus4P3) ∧
    ¬ Nonempty (graphS12Plus5P3 ≃g graphP4PlusS3Plus4P3) ∧
    ¬ Nonempty (graphP5Plus5P3 ≃g graphS4Plus5P3) ∧
    ¬ Nonempty (graphP5Plus5P3 ≃g graph2P4Plus4P3) ∧
    ¬ Nonempty (graphP5Plus5P3 ≃g graph2S3Plus4P3) ∧
    ¬ Nonempty (graphP5Plus5P3 ≃g graphP4PlusS3Plus4P3) ∧
    ¬ Nonempty (graphS4Plus5P3 ≃g graph2P4Plus4P3) ∧
    ¬ Nonempty (graphS4Plus5P3 ≃g graph2S3Plus4P3) ∧
    ¬ Nonempty (graphS4Plus5P3 ≃g graphP4PlusS3Plus4P3) ∧
    ¬ Nonempty (graph2P4Plus4P3 ≃g graph2S3Plus4P3) ∧
    ¬ Nonempty (graph2P4Plus4P3 ≃g graphP4PlusS3Plus4P3) ∧
    ¬ Nonempty (graph2S3Plus4P3 ≃g graphP4PlusS3Plus4P3) := by
  have h5_S12 : ∃ K : graphS12Plus5P3.ConnectedComponent, K.supp.ncard = 5 := by
    rw [graphS12Plus5P3_def]
    exact exists_comp_five_unionThreePaths (SimpleGraph.isTree_doubleStar 1 2).connected
      (by rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_option,
        Fintype.card_option, Fintype.card_fin, Fintype.card_fin]) 5
  have h5_P5 : ∃ K : graphP5Plus5P3.ConnectedComponent, K.supp.ncard = 5 := by
    rw [graphP5Plus5P3_def]
    exact exists_comp_five_unionThreePaths (SimpleGraph.connected_pathGraph_add_one 4)
      (Nat.card_fin 5) 5
  have h5_S4 : ∃ K : graphS4Plus5P3.ConnectedComponent, K.supp.ncard = 5 := by
    rw [graphS4Plus5P3_def]
    exact exists_comp_five_unionThreePaths (SimpleGraph.connected_starGraph _)
      (by rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]) 5
  have h4_2P4 : ∀ L : graph2P4Plus4P3.ConnectedComponent, L.supp.ncard ≤ 4 := by
    rw [graph2P4Plus4P3_def, unionThreePaths_def]
    exact comp_le_four_sum_of_comp_le (comp_le_four_disjointCopies_two (by rw [Nat.card_fin]))
      (comp_le_four_disjointCopies_threePaths 4)
  have h4_2S3 : ∀ L : graph2S3Plus4P3.ConnectedComponent, L.supp.ncard ≤ 4 := by
    rw [graph2S3Plus4P3_def, unionThreePaths_def]
    exact comp_le_four_sum_of_comp_le (comp_le_four_disjointCopies_two
      (by rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]))
      (comp_le_four_disjointCopies_threePaths 4)
  have h4_P4S3 : ∀ L : graphP4PlusS3Plus4P3.ConnectedComponent, L.supp.ncard ≤ 4 := by
    rw [graphP4PlusS3Plus4P3_def, unionThreePaths_def]
    exact comp_le_four_sum_of_comp_le (comp_le_four_sum_of_comp_le
      (comp_le_four_of_card_le (by rw [Nat.card_fin])) (comp_le_four_of_card_le
        (by rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin])))
      (comp_le_four_disjointCopies_threePaths 4)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
      | exact not_iso_of_exists_comp_five h5_S12 h4_2P4
      | exact not_iso_of_exists_comp_five h5_S12 h4_2S3
      | exact not_iso_of_exists_comp_five h5_S12 h4_P4S3
      | exact not_iso_of_exists_comp_five h5_P5 h4_2P4
      | exact not_iso_of_exists_comp_five h5_P5 h4_2S3
      | exact not_iso_of_exists_comp_five h5_P5 h4_P4S3
      | exact not_iso_of_exists_comp_five h5_S4 h4_2P4
      | exact not_iso_of_exists_comp_five h5_S4 h4_2S3
      | exact not_iso_of_exists_comp_five h5_S4 h4_P4S3
      | (refine not_iso_of_deg_ne ?_
         simp only [graphS12Plus5P3_def, graphP5Plus5P3_def, graphS4Plus5P3_def,
           graph2P4Plus4P3_def, graph2S3Plus4P3_def, graphP4PlusS3Plus4P3_def,
           ncard_vert_deg_unionThreePaths _ _ (by decide : 3 ≤ 3),
           ncard_vert_deg_unionThreePaths _ _ (by decide : 3 ≤ 4),
           ncard_vert_deg_disjointCopies_two, ncard_vert_deg_sum,
           ncard_vert_deg_doubleStar12 (by decide : 3 ≤ 3),
           ncard_vert_deg_doubleStar12 (by decide : 3 ≤ 4),
           ncard_vert_deg_pathGraph_eq_zero _ (by decide : 3 ≤ 3),
           ncard_vert_deg_pathGraph_eq_zero _ (by decide : 3 ≤ 4),
           ncard_vert_deg_starGraph_option _ (by decide : 2 ≤ 3),
           ncard_vert_deg_starGraph_option _ (by decide : 2 ≤ 4)]
         decide)

/-! ### 4. Small-Tree Classification and Complete $(20, 14)$ Classification Theorem -/

private lemma tree_card_three_iso_pathGraph_three {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hV : Nat.card V = 3) : Nonempty (T ≃g SimpleGraph.pathGraph 3) := by
  classical
  cases nonempty_fintype V
  have hcard : Fintype.card V = 3 := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨φ⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two fun x ↦ by
    have := T.degree_lt_card_verts x; omega
  rw [hcard] at φ; exact ⟨φ⟩

private lemma degree_eq_one_of_sum_eq_card {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hpos : ∀ x : V, 1 ≤ T.degree x)
    {S : Finset V} (hS : ∑ x ∈ S, T.degree x = S.card) {x : V} (hx : x ∈ S) :
    T.degree x = 1 := by
  classical
  have hs := Finset.add_sum_erase S (fun y ↦ T.degree y) hx
  have hc := Finset.card_erase_add_one hx
  have hge : (S.erase x).card ≤ ∑ y ∈ S.erase x, T.degree y := by
    simpa using Finset.sum_le_sum (s := S.erase x) fun y _ ↦ hpos y
  have := hpos x; omega

private lemma tree_iso_star_of_deg_eq {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {n : ℕ} (hn : 3 ≤ n) (hV : Nat.card V = n)
    {r : V} (hr : (T.neighborSet r).ncard = n - 1) :
    Nonempty (T ≃g SimpleGraph.starGraph (none : Option (Fin (n - 1)))) := by
  classical
  cases nonempty_fintype V
  have hcard : Fintype.card V = n := by rwa [← Nat.card_eq_fintype_card]
  have hr' : T.degree r = n - 1 := by rwa [← SimpleGraph.ncard_neighborSet]
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : ∀ x : V, 1 ≤ T.degree x := fun x ↦
    hT.connected.preconnected.degree_pos_of_nontrivial x
  have hsum : ∑ x : V, T.degree x = 2 * (n - 1) := by
    have := hT.card_edgeFinset; have := T.sum_degrees_eq_twice_card_edges; omega
  have hrest : ∑ x ∈ Finset.univ.erase r, T.degree x = (Finset.univ.erase r).card := by
    have := Finset.add_sum_erase Finset.univ (fun x ↦ T.degree x) (Finset.mem_univ r)
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, hcard]; omega
  have hnl_eq : {u : V | T.IsNonLeaf u} = {r} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
      SimpleGraph.isNonLeaf_iff_two_le_degree]
    refine ⟨fun hu ↦ ?_, fun h ↦ by subst h; omega⟩
    by_contra h; have := degree_eq_one_of_sum_eq_card hpos hrest
      (Finset.mem_erase.mpr ⟨h, Finset.mem_univ u⟩); omega
  obtain ⟨c, _, _, hleaves, ⟨φ⟩⟩ :=
    hT.eq_starGraph_of_ncard_isNonLeaf_eq_one (by rw [hnl_eq, Set.ncard_singleton])
  have hleaf_set : T.leafSet = ({r} : Set V)ᶜ := by
    ext u; simp only [SimpleGraph.mem_leafSet_iff, Set.mem_compl_iff]
    rw [← not_not (a := T.IsLeaf u), ← SimpleGraph.isNonLeaf_iff_not_isLeaf hT.connected]
    change ¬ u ∈ {u : V | T.IsNonLeaf u} ↔ _; rw [hnl_eq]
  have hc_add := Set.ncard_add_ncard_compl ({r} : Set V)
  rw [Set.ncard_singleton, hV, ← hleaf_set, hleaves] at hc_add
  rw [show (T.leafNeighbors c).ncard = n - 1 by omega] at φ; exact ⟨φ⟩

private lemma tree_card_four_iso {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hV : Nat.card V = 4) :
    Nonempty (T ≃g SimpleGraph.pathGraph 4) ∨
      Nonempty (T ≃g SimpleGraph.starGraph (none : Option (Fin 3))) := by
  classical
  cases nonempty_fintype V
  have hcard : Fintype.card V = 4 := by rwa [← Nat.card_eq_fintype_card]
  by_cases hdeg : ∀ x : V, T.degree x ≤ 2
  · obtain ⟨φ⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg
    rw [hcard] at φ; exact Or.inl ⟨φ⟩
  · push Not at hdeg; obtain ⟨r, hr⟩ := hdeg
    exact Or.inr (tree_iso_star_of_deg_eq hT (by omega) hV (r := r) (by
      rw [SimpleGraph.ncard_neighborSet]; have := T.degree_lt_card_verts r; omega))

private lemma tree_card_five_iso {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hV : Nat.card V = 5) :
    Nonempty (T ≃g SimpleGraph.doubleStar 1 2) ∨
      Nonempty (T ≃g SimpleGraph.pathGraph 5) ∨
      Nonempty (T ≃g SimpleGraph.starGraph (none : Option (Fin 4))) := by
  classical
  cases nonempty_fintype V
  have hcard : Fintype.card V = 5 := by rwa [← Nat.card_eq_fintype_card]
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : ∀ x : V, 1 ≤ T.degree x := fun x ↦
    hT.connected.preconnected.degree_pos_of_nontrivial x
  have hle4 : ∀ x : V, T.degree x ≤ 4 := fun x ↦ by have := T.degree_lt_card_verts x; omega
  have hsum : ∑ x : V, T.degree x = 8 := by
    have := hT.card_edgeFinset; have := T.sum_degrees_eq_twice_card_edges; omega
  by_cases h2 : ∀ x : V, T.degree x ≤ 2
  · obtain ⟨φ⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two h2
    rw [hcard] at φ; exact Or.inr (Or.inl ⟨φ⟩)
  · by_cases h4 : ∃ r : V, T.degree r = 4
    · obtain ⟨r, hr⟩ := h4
      exact Or.inr (Or.inr (tree_iso_star_of_deg_eq hT (by omega) hV (r := r)
        (by rw [SimpleGraph.ncard_neighborSet]; exact hr)))
    · push Not at h2 h4; obtain ⟨u, hu_gt2⟩ := h2
      have hu3 : T.degree u = 3 := by have := hle4 u; have := h4 u; omega
      have hrest := Finset.add_sum_erase Finset.univ (fun x ↦ T.degree x) (Finset.mem_univ u)
      obtain ⟨v, hv_mem, hv2_ge⟩ : ∃ v ∈ Finset.univ.erase u, 2 ≤ T.degree v := by
        by_contra hall; push Not at hall
        have hle : ∑ x ∈ Finset.univ.erase u, T.degree x ≤ 4 :=
          (Finset.sum_le_sum fun x hx ↦ Nat.lt_succ_iff.mp (hall x hx)).trans (by
            simp [Finset.card_erase_of_mem, hcard])
        omega
      have hvu : v ≠ u := (Finset.mem_erase.mp hv_mem).1
      have hc3 : ((Finset.univ.erase u).erase v).card = 3 := by
        rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, hcard]
      have hs2 := Finset.add_sum_erase _ (fun x ↦ T.degree x) hv_mem
      have hge3 : 3 ≤ ∑ x ∈ (Finset.univ.erase u).erase v, T.degree x := by
        simpa [hc3] using Finset.sum_le_sum (s := (Finset.univ.erase u).erase v) fun x _ ↦ hpos x
      have hv2 : T.degree v = 2 := by omega
      have hnl_eq : {x : V | T.IsNonLeaf x} = {u, v} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
          SimpleGraph.isNonLeaf_iff_two_le_degree]
        refine ⟨fun hx ↦ ?_, fun hx ↦ by rcases hx with rfl | rfl <;> omega⟩
        by_contra h; push Not at h; have := degree_eq_one_of_sum_eq_card hpos (by omega)
          (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ x⟩⟩); omega
      have hnl_card : {x : V | T.IsNonLeaf x}.ncard = 2 := by
        rw [hnl_eq, Set.ncard_insert_of_notMem (by simp [hvu.symm]), Set.ncard_singleton]
      obtain ⟨u₁, u₂, hu₁₂, hu₁, hu₂, hleaf_sum, ⟨φ⟩⟩ :=
        SimpleGraph.IsTree.exists_iso_doubleStar_of_ncard_isNonLeaf_eq_two hT hnl_card
      have hleaf_card : T.leafSet.ncard = 3 := by
        have hls : T.leafSet = ({u, v} : Set V)ᶜ := by
          ext x; simp only [SimpleGraph.mem_leafSet_iff, Set.mem_compl_iff]
          rw [← not_not (a := T.IsLeaf x), ← SimpleGraph.isNonLeaf_iff_not_isLeaf hT.connected]
          change ¬ x ∈ {x : V | T.IsNonLeaf x} ↔ _; rw [hnl_eq]
        have hc := Set.ncard_add_ncard_compl ({u, v} : Set V)
        rw [Set.ncard_insert_of_notMem (by simp [hvu.symm]), Set.ncard_singleton, hV, ← hls] at hc
        omega
      have hnl_pair : {x : V | T.IsNonLeaf x} = {u₁, u₂} :=
        (Set.eq_of_subset_of_ncard_le (fun x hx ↦ by rcases hx with rfl | rfl <;> assumption)
          (by rw [hnl_card, Set.ncard_insert_of_notMem (by simp [hu₁₂]), Set.ncard_singleton])
          (Set.toFinite _)).symm
      have h_ge_one : ∀ a b : V, a ≠ b → T.IsNonLeaf a → {x : V | T.IsNonLeaf x} = {a, b} →
          1 ≤ (T.leafNeighbors a).ncard := fun a b _ ha hset ↦ by
        have hsub : T.neighborSet a ⊆ insert b (T.leafNeighbors a) := fun w hw ↦ by
          by_cases hlw : T.IsLeaf w; · exact Or.inr ⟨hw, hlw⟩
          have hnlw : w ∈ ({a, b} : Set V) :=
            hset ▸ (SimpleGraph.isNonLeaf_iff_not_isLeaf hT.connected).mpr hlw
          exact hnlw.elim (fun h ↦ absurd (h ▸ hw) (T.loopless.irrefl w)) Or.inl
        have h2d : 2 ≤ (T.neighborSet a).ncard := by
          rw [SimpleGraph.ncard_neighborSet, ← SimpleGraph.isNonLeaf_iff_two_le_degree]; exact ha
        have := (Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le b (T.leafNeighbors a)); omega
      have ha_pos := h_ge_one u₁ u₂ hu₁₂ hu₁ hnl_pair
      have hb_pos := h_ge_one u₂ u₁ hu₁₂.symm hu₂ (by rw [hnl_pair, Set.pair_comm])
      rw [hleaf_card] at hleaf_sum
      rcases (by omega : ((T.leafNeighbors u₁).ncard = 1 ∧ (T.leafNeighbors u₂).ncard = 2) ∨
          ((T.leafNeighbors u₁).ncard = 2 ∧ (T.leafNeighbors u₂).ncard = 1)) with
        ⟨ha1, hb2⟩ | ⟨ha2, hb1⟩
      · rw [ha1, hb2] at φ; exact Or.inl ⟨φ⟩
      · rw [ha2, hb1] at φ; exact Or.inl ⟨φ.trans (SimpleGraph.doubleStarCommIso 2 1)⟩

private lemma twenty_fourteen_components_structure {V : Type*} [Finite V] (G : SimpleGraph V)
    (hV : Nat.card V = 20) (hE : G.edgeSet.ncard = 14) (h : G.IsArithmeticAntimagic 1 1) :
    Nat.card G.ConnectedComponent = 6 ∧
    (∀ K : G.ConnectedComponent, K.toSimpleGraph.IsTree) ∧
    ((∃ K₀ : G.ConnectedComponent, K₀.supp.ncard = 5 ∧ ∀ K ≠ K₀, K.supp.ncard = 3) ∨
     (∃ K₁ K₂ : G.ConnectedComponent, K₁ ≠ K₂ ∧ K₁.supp.ncard = 4 ∧ K₂.supp.ncard = 4 ∧
        ∀ K, K ≠ K₁ → K ≠ K₂ → K.supp.ncard = 3)) := by
  classical
  cases nonempty_fintype V
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨f, hf⟩ := SimpleGraph.isArithmeticAntimagic_iff.mp h
  obtain ⟨⟨_, hf_inj⟩, hf_w⟩ := SimpleGraph.isArithmeticAntimagicLabeling_iff.mp hf
  have hnoIso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
    have hm : G.inducedWeight f v ∈ G.weightSet f := ⟨v, rfl⟩
    rw [hf_w] at hm; obtain ⟨i, hi⟩ := hm
    have hw_pos : 1 ≤ G.inducedWeight f v := by rw [← hi]; dsimp; omega
    by_contra hnot; push Not at hnot
    rw [SimpleGraph.inducedWeight_eq_zero_of_forall_not_adj f hnot] at hw_pos; omega
  have h3_le : ∀ K : G.ConnectedComponent, 3 ≤ K.supp.ncard := fun K ↦ by
    by_contra hlt
    have hne0 : 1 ≤ K.supp.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨K.out, K.out_eq⟩
    rcases (by omega : K.supp.ncard = 1 ∨ K.supp.ncard = 2) with h1 | h2
    · obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp h1; obtain ⟨w, hvw⟩ := hnoIso v
      have hw : w ∈ K.supp := K.mem_supp_of_adj_mem_supp (by rw [hv]; rfl) hvw
      rw [hv] at hw; exact G.ne_of_adj hvw hw.symm
    · obtain ⟨u, v, huv, huv_eq⟩ := Set.ncard_eq_two.mp h2
      have hsub : ∀ a b, a ≠ b → K.supp = {a, b} → ∀ x, G.Adj a x → x = b := fun a b _ hs x hx ↦
        (hs ▸ K.mem_supp_of_adj_mem_supp (by rw [hs]; exact Or.inl rfl) hx).elim
          (fun h ↦ absurd h.symm (G.ne_of_adj hx)) id
      have hsu := hsub u v huv huv_eq
      have hsv := hsub v u huv.symm (by rw [huv_eq, Set.pair_comm])
      obtain ⟨wu, hwu⟩ := hnoIso u; have hadj : G.Adj u v := (hsu wu hwu) ▸ hwu
      exact huv (hf_inj (by
        rw [SimpleGraph.inducedWeight_of_isLeaf f ⟨v, hadj, hsu⟩ hadj,
          SimpleGraph.inducedWeight_of_isLeaf f ⟨u, hadj.symm, hsv⟩ hadj.symm]
        exact congrArg f (Subtype.ext Sym2.eq_swap)))
  have hsum_v := G.sum_connectedComponent_ncard_supp; rw [hV] at hsum_v
  have hsum_e := G.sum_connectedComponent_ncard_edgeSet; rw [hE] at hsum_e
  let c := Fintype.card G.ConnectedComponent
  have h3c : 3 * c ≤ 20 := by
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm, hsum_v] using
      Finset.sum_le_sum (s := Finset.univ) fun K _ ↦ h3_le K
  have hle_plus : ∀ K : G.ConnectedComponent, K.supp.ncard ≤ K.toSimpleGraph.edgeSet.ncard + 1 :=
    fun K ↦ by
      have h := K.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
      change Nat.card (K.supp : Set V) ≤ _ at h; rwa [Nat.card_coe_set_eq] at h
  have hsum_plus : ∑ K : G.ConnectedComponent, (K.toSimpleGraph.edgeSet.ncard + 1) = 14 + c := by
    rw [Finset.sum_add_distrib, hsum_e, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have h20_le : 20 ≤ 14 + c :=
    hsum_v ▸ hsum_plus ▸ Finset.sum_le_sum (s := Finset.univ) fun K _ ↦ hle_plus K
  have hc6 : c = 6 := by omega
  have htree : ∀ K : G.ConnectedComponent, K.toSimpleGraph.IsTree := fun K ↦ by
    have heq : K.supp.ncard = K.toSimpleGraph.edgeSet.ncard + 1 := by
      by_contra hne
      have hstrict := Finset.sum_lt_sum (fun L _ ↦ hle_plus L)
        ⟨K, Finset.mem_univ K, lt_of_le_of_ne (hle_plus K) hne⟩
      rw [hsum_v, hsum_plus] at hstrict; omega
    rw [SimpleGraph.isTree_iff_connected_and_card]; refine ⟨K.connected_toSimpleGraph, ?_⟩
    change _ = Nat.card (K.supp : Set V); rw [Nat.card_coe_set_eq]; exact heq.symm
  refine ⟨by rw [Nat.card_eq_fintype_card]; exact hc6, htree, ?_⟩
  have hsum_excess : ∑ K : G.ConnectedComponent, (K.supp.ncard - 3) = 2 := by
    have h := Finset.sum_congr rfl fun K (_ : K ∈ Finset.univ) ↦
      (Nat.sub_add_cancel (h3_le K)).symm
    rw [hsum_v, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      show Fintype.card G.ConnectedComponent = 6 from hc6] at h; omega
  by_cases h5 : ∃ K₀ : G.ConnectedComponent, 5 ≤ K₀.supp.ncard
  · obtain ⟨K₀, hK₀⟩ := h5
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun K : G.ConnectedComponent ↦ K.supp.ncard - 3) (Finset.mem_univ K₀)
    rw [hsum_excess] at hsplit
    refine Or.inl ⟨K₀, by omega, fun K hKK₀ ↦ ?_⟩
    have hle0 := Finset.single_le_sum (f := fun L : G.ConnectedComponent ↦ L.supp.ncard - 3)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hKK₀, Finset.mem_univ K⟩)
    have := h3_le K; omega
  · push Not at h5
    let S := Finset.univ.filter fun K : G.ConnectedComponent ↦ K.supp.ncard = 4
    have hsum_S : S.card = 2 := by
      have hpt : ∀ K : G.ConnectedComponent,
          K.supp.ncard - 3 = if K.supp.ncard = 4 then 1 else 0 := fun K ↦ by
        have := h3_le K; have := h5 K; split_ifs <;> omega
      simp_rw [hpt, Finset.sum_boole, Nat.cast_id] at hsum_excess; exact hsum_excess
    obtain ⟨K₁, K₂, hK₁₂, hSeq⟩ := Finset.card_eq_two.mp hsum_S
    refine Or.inr ⟨K₁, K₂, hK₁₂, (Finset.mem_filter.mp (by rw [hSeq]; simp : K₁ ∈ S)).2,
      (Finset.mem_filter.mp (by rw [hSeq]; simp : K₂ ∈ S)).2, fun K h1 h2 ↦ ?_⟩
    have hnot : K ∉ S := by rw [hSeq]; simp [h1, h2]
    have : K.supp.ncard ≠ 4 := fun h4 ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ K, h4⟩)
    have := h3_le K; have := h5 K; omega

private lemma iso_unionThreePaths_of_partition {V ι : Type*} {G : SimpleGraph V}
    {W : ι → Type*} {F : ∀ a, SimpleGraph (W a)} {c : ℕ}
    (e : ι ⊕ Fin c ≃ G.ConnectedComponent)
    (φ : ∀ a : ι, (e (.inl a)).toSimpleGraph ≃g F a)
    (ψ : ∀ i : Fin c, (e (.inr i)).toSimpleGraph ≃g SimpleGraph.pathGraph 3) :
    Nonempty (G ≃g unionThreePaths (SimpleGraph.disjointUnion F) c) := by
  let invF : (Σ a, W a) ⊕ (Σ _ : Fin c, Fin 3) → V := fun
    | .inl ⟨a, w⟩ => ((φ a).symm w).1
    | .inr ⟨i, u⟩ => ((ψ i).symm u).1
  let idx : (Σ a, W a) ⊕ (Σ _ : Fin c, Fin 3) → ι ⊕ Fin c := fun
    | .inl ⟨a, _⟩ => .inl a | .inr ⟨i, _⟩ => .inr i
  have hmk : ∀ x, G.connectedComponentMk (invF x) = e (idx x) := by
    rintro (⟨a, w⟩ | ⟨i, u⟩); exacts [((φ a).symm w).2, ((ψ i).symm u).2]
  have hbij : Function.Bijective invF := by
    refine ⟨fun x y h ↦ ?_, fun v ↦ ?_⟩
    · have hidx : idx x = idx y :=
        e.injective ((hmk x).symm.trans ((congrArg G.connectedComponentMk h).trans (hmk y)))
      rcases x with ⟨a₁, w₁⟩ | ⟨i₁, u₁⟩ <;> rcases y with ⟨a₂, w₂⟩ | ⟨i₂, u₂⟩ <;>
        dsimp [idx] at hidx <;> cases hidx
      · exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq ((φ a₁).symm.injective (Subtype.ext h))))
      · exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq ((ψ i₁).symm.injective (Subtype.ext h))))
    · rcases h : e.symm (G.connectedComponentMk v) with a | i <;>
        have hv : G.connectedComponentMk v = e _ :=
          (e.apply_symm_apply _).symm.trans (congrArg e h)
      · exact ⟨.inl ⟨a, φ a ⟨v, hv⟩⟩, by dsimp [invF]; rw [(φ a).symm_apply_apply]⟩
      · exact ⟨.inr ⟨i, ψ i ⟨v, hv⟩⟩, by dsimp [invF]; rw [(ψ i).symm_apply_apply]⟩
  have hiso : unionThreePaths (SimpleGraph.disjointUnion F) c ≃g G :=
    { toEquiv := Equiv.ofBijective invF hbij
      map_rel_iff' := fun {x y} ↦ by
        rw [unionThreePaths_def]
        have hadj_idx : G.Adj (invF x) (invF y) → idx x = idx y := fun hadj ↦ e.injective
          ((hmk x).symm.trans ((SimpleGraph.ConnectedComponent.sound
            (SimpleGraph.Adj.reachable hadj)).trans (hmk y)))
        rcases x with ⟨a₁, w₁⟩ | ⟨i₁, u₁⟩ <;> rcases y with ⟨a₂, w₂⟩ | ⟨i₂, u₂⟩
        · refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
          · have ha : a₁ = a₂ := Sum.inl.inj (hadj_idx hadj); subst ha
            exact SimpleGraph.sum_adj_inl.mpr
              ((SimpleGraph.disjointUnion_adj_mk_mk F a₁ w₁ w₂).mpr ((φ a₁).symm.map_adj_iff.mp
                ((SimpleGraph.ConnectedComponent.toSimpleGraph_adj _ _ _).mpr hadj)))
          · have ha : a₁ = a₂ :=
              ((SimpleGraph.disjointUnion_adj _ _ _).mp (SimpleGraph.sum_adj_inl.mp hadj)).1
            subst ha; exact (SimpleGraph.ConnectedComponent.toSimpleGraph_adj _ _ _).mp
              ((φ a₁).symm.map_adj_iff.mpr ((SimpleGraph.disjointUnion_adj_mk_mk F a₁ w₁ w₂).mp
                (SimpleGraph.sum_adj_inl.mp hadj)))
        · exact ⟨fun h ↦ absurd (hadj_idx h) (by simp [idx]),
            fun h ↦ absurd h (SimpleGraph.not_adj_sum_inl_inr _ _)⟩
        · exact ⟨fun h ↦ absurd (hadj_idx h) (by simp [idx]),
            fun h ↦ absurd h.symm (SimpleGraph.not_adj_sum_inl_inr _ _)⟩
        · refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
          · have hi : i₁ = i₂ := Sum.inr.inj (hadj_idx hadj); subst hi
            exact SimpleGraph.sum_adj_inr.mpr ((disjointCopies_adj_mk_mk _ i₁ u₁ u₂).mpr
              ((ψ i₁).symm.map_adj_iff.mp
                ((SimpleGraph.ConnectedComponent.toSimpleGraph_adj _ _ _).mpr hadj)))
          · have hi : i₁ = i₂ :=
              ((disjointCopies_adj _ _).mp (SimpleGraph.sum_adj_inr.mp hadj)).1
            subst hi; exact (SimpleGraph.ConnectedComponent.toSimpleGraph_adj _ _ _).mp
              ((ψ i₁).symm.map_adj_iff.mpr ((disjointCopies_adj_mk_mk _ i₁ u₁ u₂).mp
                (SimpleGraph.sum_adj_inr.mp hadj))) }
  exact ⟨hiso.symm⟩

private def disjointUnionUnitIso {W : Type*} (H : SimpleGraph W) :
    SimpleGraph.disjointUnion (fun _ : Unit ↦ H) ≃g H where
  toFun p := p.2; invFun w := ⟨(), w⟩; left_inv _ := rfl; right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨⟨⟩, u⟩ ⟨⟨⟩, v⟩
    exact (SimpleGraph.disjointUnion_adj_mk_mk (fun _ : Unit ↦ H) () u v).symm

private def disjointUnionTwoIso.{u} {W₁ W₂ : Type u} (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    SimpleGraph.disjointUnion
        (W := fun b : Unit ⊕ Unit ↦ match b with | .inl () => W₁ | .inr () => W₂)
        (fun b ↦ match b with | .inl () => H₁ | .inr () => H₂) ≃g (H₁ ⊕g H₂) where
  toFun | ⟨.inl (), w⟩ => .inl w | ⟨.inr (), w⟩ => .inr w
  invFun | .inl w => ⟨.inl (), w⟩ | .inr w => ⟨.inr (), w⟩
  left_inv | ⟨.inl (), _⟩ | ⟨.inr (), _⟩ => rfl
  right_inv | .inl _ | .inr _ => rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨⟩ | ⟨⟩, u⟩ <;> rcases y with ⟨⟨⟩ | ⟨⟩, v⟩ <;>
      simp [SimpleGraph.disjointUnion_adj]

/-- **Complete classification of $(20, 14)$ $(1, 1)$-antimagic graphs**: every finite
$(1, 1)$-antimagic simple graph on $20$ vertices and $14$ edges is isomorphic to one of the six
canonical graphs. -/
theorem classification_twenty_fourteen {V : Type*} [Finite V] (G : SimpleGraph V)
    (hV : Nat.card V = 20) (hE : G.edgeSet.ncard = 14)
    (h : G.IsArithmeticAntimagic 1 1) :
    Nonempty (G ≃g graphS12Plus5P3) ∨
    Nonempty (G ≃g graphP5Plus5P3) ∨
    Nonempty (G ≃g graphS4Plus5P3) ∨
    Nonempty (G ≃g graph2P4Plus4P3) ∨
    Nonempty (G ≃g graph2S3Plus4P3) ∨
    Nonempty (G ≃g graphP4PlusS3Plus4P3) := by
  classical
  cases nonempty_fintype V
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨hc6, htree, hcase⟩ := twenty_fourteen_components_structure G hV hE h
  have hcard6 : Fintype.card G.ConnectedComponent = 6 := by rwa [← Nat.card_eq_fintype_card]
  rcases hcase with ⟨K₀, h5, h3⟩ | ⟨K₁, K₂, hK₁₂, h4₁, h4₂, h3⟩
  · let e5 : Fin 5 ≃ ↑(Finset.univ.erase K₀) := (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ K₀),
        Finset.card_univ, hcard6])).symm
    have he5_ne : ∀ i : Fin 5, (e5 i).1 ≠ K₀ := fun i ↦ (Finset.mem_erase.mp (e5 i).2).1
    let ψ : ∀ i : Fin 5, (e5 i).1.toSimpleGraph ≃g SimpleGraph.pathGraph 3 := fun i ↦
      Classical.choice (tree_card_three_iso_pathGraph_three (htree (e5 i).1)
        (Eq.trans (Nat.card_coe_set_eq (e5 i).1.supp) (h3 _ (he5_ne i))))
    let e : Unit ⊕ Fin 5 ≃ G.ConnectedComponent :=
      { toFun := fun | .inl () => K₀ | .inr i => (e5 i).1
        invFun := fun K ↦ if hK : K = K₀ then .inl () else
          .inr (e5.symm ⟨K, Finset.mem_erase.mpr ⟨hK, Finset.mem_univ K⟩⟩)
        left_inv := fun | .inl () => by simp | .inr i => by simp [he5_ne i]
        right_inv := fun K ↦ by by_cases hK : K = K₀ <;> simp [hK] }
    have hwrap : ∀ {W : Type} {H : SimpleGraph W} (φ₀ : K₀.toSimpleGraph ≃g H),
        Nonempty (G ≃g unionThreePaths H 5) := fun {W H} φ₀ ↦ by
      obtain ⟨g⟩ := iso_unionThreePaths_of_partition (F := fun _ : Unit ↦ H) e (fun _ ↦ φ₀) ψ
      exact ⟨g.trans (unionThreePathsCongr (disjointUnionUnitIso H) 5)⟩
    rcases tree_card_five_iso (htree K₀) (Eq.trans (Nat.card_coe_set_eq K₀.supp) h5) with
      hφ | hφ | hφ <;> obtain ⟨φ₀⟩ := hφ
    · exact Or.inl (by rw [graphS12Plus5P3_def]; exact hwrap φ₀)
    · exact Or.inr (Or.inl (by rw [graphP5Plus5P3_def]; exact hwrap φ₀))
    · exact Or.inr (Or.inr (Or.inl (by rw [graphS4Plus5P3_def]; exact hwrap φ₀)))
  · let S : Finset G.ConnectedComponent := {K₁, K₂}
    let e4 : Fin 4 ≃ ↑(Finset.univ \ S) := (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, hcard6, Finset.card_pair hK₁₂])).symm
    have he4_ne : ∀ i : Fin 4, (e4 i).1 ≠ K₁ ∧ (e4 i).1 ≠ K₂ := fun i ↦ by
      simpa [S, not_or] using (Finset.mem_sdiff.mp (e4 i).2).2
    let ψ : ∀ i : Fin 4, (e4 i).1.toSimpleGraph ≃g SimpleGraph.pathGraph 3 := fun i ↦
      Classical.choice (tree_card_three_iso_pathGraph_three (htree (e4 i).1)
        (Eq.trans (Nat.card_coe_set_eq (e4 i).1.supp) (h3 _ (he4_ne i).1 (he4_ne i).2)))
    let e : (Unit ⊕ Unit) ⊕ Fin 4 ≃ G.ConnectedComponent :=
      { toFun := fun | .inl (.inl ()) => K₁ | .inl (.inr ()) => K₂ | .inr i => (e4 i).1
        invFun := fun K ↦ if h1 : K = K₁ then .inl (.inl ()) else if h2 : K = K₂ then
          .inl (.inr ()) else .inr (e4.symm ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_univ K, by
            simp [S, h1, h2]⟩⟩)
        left_inv := fun
          | .inl (.inl ()) => by simp
          | .inl (.inr ()) => by simp [hK₁₂.symm]
          | .inr i => by simp [(he4_ne i).1, (he4_ne i).2]
        right_inv := fun K ↦ by
          by_cases h1 : K = K₁; · simp [h1]
          by_cases h2 : K = K₂; · subst h2; simp [hK₁₂.symm]
          simp [h1, h2] }
    have hwrap : ∀ {W₁ W₂ : Type} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
        (φ₁ : K₁.toSimpleGraph ≃g H₁) (φ₂ : K₂.toSimpleGraph ≃g H₂),
        Nonempty (G ≃g unionThreePaths (H₁ ⊕g H₂) 4) := fun {W₁ W₂ H₁ H₂} φ₁ φ₂ ↦ by
      obtain ⟨g⟩ := iso_unionThreePaths_of_partition
        (W := fun b : Unit ⊕ Unit ↦ match b with | .inl () => W₁ | .inr () => W₂)
        (F := fun b : Unit ⊕ Unit ↦ match b with | .inl () => H₁ | .inr () => H₂) e
        (fun | .inl () => φ₁ | .inr () => φ₂) ψ
      exact ⟨g.trans (unionThreePathsCongr (disjointUnionTwoIso H₁ H₂) 4)⟩
    rcases tree_card_four_iso (htree K₁) (Eq.trans (Nat.card_coe_set_eq K₁.supp) h4₁) with
      h₁ | h₁ <;>
    rcases tree_card_four_iso (htree K₂) (Eq.trans (Nat.card_coe_set_eq K₂.supp) h4₂) with
      h₂ | h₂ <;>
      obtain ⟨φ₁⟩ := h₁ <;> obtain ⟨φ₂⟩ := h₂
    · obtain ⟨g⟩ := hwrap φ₁ φ₂; exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by
        rw [graph2P4Plus4P3_def]
        exact g.trans (unionThreePathsCongr (disjointCopiesTwoIsoSum _).symm 4)⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr (by
        rw [graphP4PlusS3Plus4P3_def]; exact hwrap φ₁ φ₂)
    · obtain ⟨g⟩ := hwrap φ₁ φ₂; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨by
        rw [graphP4PlusS3Plus4P3_def]
        exact g.trans (unionThreePathsCongr SimpleGraph.Iso.sumComm 4)⟩
    · obtain ⟨g⟩ := hwrap φ₁ φ₂; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by
        rw [graph2S3Plus4P3_def]
        exact g.trans (unionThreePathsCongr (disjointCopiesTwoIsoSum _).symm 4)⟩

/-- **Exact characterization of $(20, 14)$ $(1, 1)$-antimagic graphs**: a finite graph on $20$
vertices and $14$ edges is $(1, 1)$-antimagic if and only if it is isomorphic to one of the six
canonical graphs. -/
theorem isArithmeticAntimagic_one_one_twenty_fourteen_iff {V : Type*} [Finite V]
    (G : SimpleGraph V) (hV : Nat.card V = 20) (hE : G.edgeSet.ncard = 14) :
    G.IsArithmeticAntimagic 1 1 ↔
      Nonempty (G ≃g graphS12Plus5P3) ∨
      Nonempty (G ≃g graphP5Plus5P3) ∨
      Nonempty (G ≃g graphS4Plus5P3) ∨
      Nonempty (G ≃g graph2P4Plus4P3) ∨
      Nonempty (G ≃g graph2S3Plus4P3) ∨
      Nonempty (G ≃g graphP4PlusS3Plus4P3) := by
  refine ⟨classification_twenty_fourteen G hV hE, ?_⟩
  rintro (h | h | h | h | h | h) <;> obtain ⟨φ⟩ := h
  · exact (φ.isArithmeticAntimagic_iff 1 1).mpr isArithmeticAntimagic_graphS12Plus5P3
  · exact (φ.isArithmeticAntimagic_iff 1 1).mpr isArithmeticAntimagic_graphP5Plus5P3
  · exact (φ.isArithmeticAntimagic_iff 1 1).mpr isArithmeticAntimagic_graphS4Plus5P3
  · exact (φ.isArithmeticAntimagic_iff 1 1).mpr isArithmeticAntimagic_graph2P4Plus4P3
  · exact (φ.isArithmeticAntimagic_iff 1 1).mpr isArithmeticAntimagic_graph2S3Plus4P3
  · exact (φ.isArithmeticAntimagic_iff 1 1).mpr isArithmeticAntimagic_graphP4PlusS3Plus4P3

end Papers.arxiv_2503_15296

end
