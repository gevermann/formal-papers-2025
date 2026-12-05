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

public import Papers.arxiv_2503_15296.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge Decomposition, Center-Weight Criterion, and Partition Bridges for $S_{a,b} + c P_3$

Structural vertex/edge decomposition and labeling constructors under standard Lean axioms for
double stars union three-vertex paths $S_{a,b} + c P_3$, formalizing Section 2 of Wei-Tian Li and
Po-Wen Yang, *Constructing the antimagic labelings for double stars union paths on three vertices*
(`arXiv:2503.15296v1`).

## Main declarations

- **Vertex and edge decomposition of $S_{a,b} + c P_3$**: `threePathCenter`, `leftCenter`,
  `rightCenter`, `doubleStarInternalEdge`, `doubleStarLeftLeafEdge`, `doubleStarRightLeafEdge`,
  `doubleStarThreePathEdge`, `doubleStarUnionEdgeEquiv`, `ncard_edgeSet_doubleStar`,
  `ncard_edgeSet_doubleStar_unionThreePaths`, `inducedWeight_threePathCenter`,
  `inducedWeight_leftCenter`, `inducedWeight_rightCenter`, `inducedWeight_leftLeaf`,
  `inducedWeight_rightLeaf`, `inducedWeight_threePathLeaf_zero`, `inducedWeight_threePathLeaf_two`.
- **Analytic floor identity and center-weight criterion**: `floor_quadratic_eq_tauZero`,
  `isAntimagicLabeling_of_center_weights_eq`.
- **Partition-to-labeling bridges**: `isAntimagic_of_partition_weights`,
  `isAntimagic_of_prop5_partition`, `isAntimagic_doubleStar_unionThreePaths_of_partition`.

## Source correspondence

Corresponds to `main.tex`, Section 2 (`lines 286–356`,
`480–499`):
- Figure 1: vertex and edge notation $u_1, \dots, u_{c+2}$ and
  $E_1, \dots, E_c, E_A, E_B, E_I$.
- Line 496: quadratic floor identity `floor_quadratic_eq_tauZero`.
- Proposition 5 (`\label{labeling}`, `lines 481–498`): `isAntimagicLabeling_of_center_weights_eq`,
  `isAntimagic_of_prop5_partition`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_15296

/-! ### 1. Edge/Vertex Decomposition of $S_{a,b} + c P_3$ -/

/-- The internal center vertex $u_i = \mathrm{inr}\,\langle i, 1 \rangle$ of the $i$-th copy of
$P_3$ in `unionThreePaths (SimpleGraph.doubleStar a b) c`. -/
abbrev threePathCenter (a b c : ℕ) (i : Fin c) :
    (Option (Fin a) ⊕ Option (Fin b)) ⊕ (Σ _ : Fin c, Fin 3) := .inr ⟨i, 1⟩

/-- The left internal center vertex $u_{c+1} = \mathrm{inl}\,(\mathrm{inl}\,\mathrm{none})$ of
`SimpleGraph.doubleStar a b` inside `unionThreePaths (SimpleGraph.doubleStar a b) c`. -/
abbrev leftCenter (a b c : ℕ) :
    (Option (Fin a) ⊕ Option (Fin b)) ⊕ (Σ _ : Fin c, Fin 3) := .inl (.inl none)

/-- The right internal center vertex $u_{c+2} = \mathrm{inl}\,(\mathrm{inr}\,\mathrm{none})$ of
`SimpleGraph.doubleStar a b` inside `unionThreePaths (SimpleGraph.doubleStar a b) c`. -/
abbrev rightCenter (a b c : ℕ) :
    (Option (Fin a) ⊕ Option (Fin b)) ⊕ (Σ _ : Fin c, Fin 3) := .inl (.inr none)

/-- The unique internal edge $u_{c+1} u_{c+2}$ of `SimpleGraph.doubleStar a b` inside
`unionThreePaths (SimpleGraph.doubleStar a b) c`. -/
def doubleStarInternalEdge (a b c : ℕ) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).edgeSet :=
  ⟨s(leftCenter a b c, rightCenter a b c),
    (SimpleGraph.mem_edgeSet _).mpr (by simp [unionThreePaths_def, leftCenter, rightCenter])⟩

/-- The $i$-th left pendant edge of `SimpleGraph.doubleStar a b` inside
`unionThreePaths (SimpleGraph.doubleStar a b) c`. -/
def doubleStarLeftLeafEdge (a b c : ℕ) (i : Fin a) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).edgeSet :=
  ⟨s(leftCenter a b c, .inl (.inl (some i))),
    (SimpleGraph.mem_edgeSet _).mpr (by simp [unionThreePaths_def, leftCenter])⟩

/-- The $j$-th right pendant edge of `SimpleGraph.doubleStar a b` inside
`unionThreePaths (SimpleGraph.doubleStar a b) c`. -/
def doubleStarRightLeafEdge (a b c : ℕ) (j : Fin b) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).edgeSet :=
  ⟨s(rightCenter a b c, .inl (.inr (some j))),
    (SimpleGraph.mem_edgeSet _).mpr (by simp [unionThreePaths_def, rightCenter])⟩

/-- The $k$-th edge (`k : Fin 2`) of the $i$-th copy of $P_3$ inside
`unionThreePaths (SimpleGraph.doubleStar a b) c`. -/
def doubleStarThreePathEdge (a b c : ℕ) (i : Fin c) (k : Fin 2) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).edgeSet :=
  unionThreePathsRightEdge (SimpleGraph.doubleStar a b) c i k

private def doubleStarEdgeTag {a b : ℕ} :
    Option (Fin a) ⊕ Option (Fin b) → Option (Fin a) ⊕ Option (Fin b) → Unit ⊕ Fin a ⊕ Fin b
  | .inl (some i), .inl none | .inl none, .inl (some i) => .inr (.inl i)
  | .inr (some j), .inr none | .inr none, .inr (some j) => .inr (.inr j)
  | _, _ => .inl ()

private lemma doubleStarEdgeTag_symm {a b : ℕ} (x y : Option (Fin a) ⊕ Option (Fin b)) :
    doubleStarEdgeTag x y = doubleStarEdgeTag y x := by
  rcases x with (_ | i) | (_ | j) <;> rcases y with (_ | i') | (_ | j') <;> rfl

private def doubleStarCoreEdgeEquiv (a b : ℕ) :
    (Unit ⊕ Fin a ⊕ Fin b) ≃ (SimpleGraph.doubleStar a b).edgeSet where
  toFun
    | .inl _ => ⟨s(.inl none, .inr none), (SimpleGraph.mem_edgeSet _).mpr (by simp)⟩
    | .inr (.inl i) => ⟨s(.inl none, .inl (some i)), (SimpleGraph.mem_edgeSet _).mpr (by simp)⟩
    | .inr (.inr j) => ⟨s(.inr none, .inr (some j)), (SimpleGraph.mem_edgeSet _).mpr (by simp)⟩
  invFun e := Sym2.lift ⟨doubleStarEdgeTag, doubleStarEdgeTag_symm⟩ e.1
  left_inv := by rintro (_ | i | j) <;> rfl
  right_inv := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (SimpleGraph.doubleStar a b).Adj x y := (SimpleGraph.mem_edgeSet _).mp he
      apply Subtype.ext
      rcases x with (_ | i) | (_ | j) <;> rcases y with (_ | i') | (_ | j') <;>
        simp_all [doubleStarEdgeTag, Sym2.eq_swap]

/-- The double star `SimpleGraph.doubleStar a b` has `a + b + 1` edges. -/
theorem ncard_edgeSet_doubleStar (a b : ℕ) :
    (SimpleGraph.doubleStar a b).edgeSet.ncard = a + b + 1 := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (doubleStarCoreEdgeEquiv a b).symm,
    Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_fin, Fintype.card_fin]
  omega

/-- The graph `unionThreePaths (SimpleGraph.doubleStar a b) c` has `a + b + 1 + 2 * c` edges. -/
theorem ncard_edgeSet_doubleStar_unionThreePaths (a b c : ℕ) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).edgeSet.ncard = a + b + 1 + 2 * c := by
  rw [ncard_edgeSet_unionThreePaths, ncard_edgeSet_doubleStar]

private def reassociateEdgeSum (a b c : ℕ) :
    (Unit ⊕ Fin a ⊕ Fin b ⊕ (Fin c × Fin 2)) ≃ ((Unit ⊕ Fin a ⊕ Fin b) ⊕ (Fin c × Fin 2)) where
  toFun
    | .inl u => .inl (.inl u) | .inr (.inl i) => .inl (.inr (.inl i))
    | .inr (.inr (.inl j)) => .inl (.inr (.inr j)) | .inr (.inr (.inr p)) => .inr p
  invFun
    | .inl (.inl u) => .inl u | .inl (.inr (.inl i)) => .inr (.inl i)
    | .inl (.inr (.inr j)) => .inr (.inr (.inl j)) | .inr p => .inr (.inr (.inr p))
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro ((_ | _ | _) | _) <;> rfl

/-- Explicit decomposition equivalence between `Unit ⊕ Fin a ⊕ Fin b ⊕ (Fin c × Fin 2)` and the
edge set of `unionThreePaths (SimpleGraph.doubleStar a b) c`. -/
def doubleStarUnionEdgeEquiv (a b c : ℕ) :
    (Unit ⊕ Fin a ⊕ Fin b ⊕ (Fin c × Fin 2)) ≃
      (unionThreePaths (SimpleGraph.doubleStar a b) c).edgeSet :=
  (reassociateEdgeSum a b c).trans <|
    (Equiv.sumCongr (doubleStarCoreEdgeEquiv a b) (disjointCopiesThreePathsEdgeEquiv c)).trans
      (unionThreePathsEdgeEquiv (SimpleGraph.doubleStar a b) c).symm

/-- `doubleStarUnionEdgeEquiv a b c` sends `.inl ()` to `doubleStarInternalEdge a b c`. -/
@[simp]
theorem doubleStarUnionEdgeEquiv_inl (a b c : ℕ) :
    doubleStarUnionEdgeEquiv a b c (.inl ()) = doubleStarInternalEdge a b c := by
  exact Subtype.ext (coe_unionThreePathsEdgeEquiv_symm_inl (SimpleGraph.doubleStar a b) c
    (doubleStarCoreEdgeEquiv a b (.inl ())))

/-- `doubleStarUnionEdgeEquiv a b c` sends `.inr (.inl i)` to `doubleStarLeftLeafEdge a b c i`. -/
@[simp]
theorem doubleStarUnionEdgeEquiv_leftLeaf (a b c : ℕ) (i : Fin a) :
    doubleStarUnionEdgeEquiv a b c (.inr (.inl i)) = doubleStarLeftLeafEdge a b c i := by
  exact Subtype.ext (coe_unionThreePathsEdgeEquiv_symm_inl (SimpleGraph.doubleStar a b) c
    (doubleStarCoreEdgeEquiv a b (.inr (.inl i))))

/-- `doubleStarUnionEdgeEquiv a b c` sends `.inr (.inr (.inl j))` to
`doubleStarRightLeafEdge a b c j`. -/
@[simp]
theorem doubleStarUnionEdgeEquiv_rightLeaf (a b c : ℕ) (j : Fin b) :
    doubleStarUnionEdgeEquiv a b c (.inr (.inr (.inl j))) = doubleStarRightLeafEdge a b c j := by
  exact Subtype.ext (coe_unionThreePathsEdgeEquiv_symm_inl (SimpleGraph.doubleStar a b) c
    (doubleStarCoreEdgeEquiv a b (.inr (.inr j))))

/-- `doubleStarUnionEdgeEquiv a b c` sends `.inr (.inr (.inr (i, k)))` to
`doubleStarThreePathEdge a b c i k`. -/
@[simp]
theorem doubleStarUnionEdgeEquiv_threePath (a b c : ℕ) (i : Fin c) (k : Fin 2) :
    doubleStarUnionEdgeEquiv a b c (.inr (.inr (.inr (i, k)))) =
      doubleStarThreePathEdge a b c i k := by
  change (unionThreePathsEdgeEquiv (SimpleGraph.doubleStar a b) c).symm
      (.inr (disjointCopiesThreePathsEdgeEquiv c (i, k))) =
    unionThreePathsRightEdge (SimpleGraph.doubleStar a b) c i k
  rw [disjointCopiesThreePathsEdgeEquiv_apply, unionThreePathsRightEdge_def]

/-- Exact induced weight formula for the $i$-th $P_3$ center `threePathCenter a b c i`. -/
theorem inducedWeight_threePathCenter (a b c : ℕ)
    (f : (unionThreePaths (SimpleGraph.doubleStar a b) c).EdgeLabeling ℕ) (i : Fin c) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f (threePathCenter a b c i) =
      f (doubleStarThreePathEdge a b c i 0) + f (doubleStarThreePathEdge a b c i 1) :=
  inducedWeight_unionThreePaths_inr_one (SimpleGraph.doubleStar a b) c f i

/-- Exact induced weight formula for the left double-star center `leftCenter a b c` ($u_{c+1}$). -/
theorem inducedWeight_leftCenter (a b c : ℕ)
    (f : (unionThreePaths (SimpleGraph.doubleStar a b) c).EdgeLabeling ℕ) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f (leftCenter a b c) =
      f (doubleStarInternalEdge a b c) + ∑ i : Fin a, f (doubleStarLeftLeafEdge a b c i) := by
  classical
  rw [SimpleGraph.inducedWeight_def]
  let H := unionThreePaths (SimpleGraph.doubleStar a b) c
  let I := (Set.toFinite {e : H.edgeSet | e.1 ∈ H.incidenceSet (leftCenter a b c)}).toFinset
  have hmem_int : doubleStarInternalEdge a b c ∈ I := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨(doubleStarInternalEdge a b c).2, Sym2.mem_mk_left _ _⟩
  rw [← Finset.add_sum_erase I f hmem_int]; congr 1
  refine (Finset.sum_bij (fun i _ ↦ doubleStarLeftLeafEdge a b c i)
    (fun i _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
      have h' := (doubleStarUnionEdgeEquiv a b c).injective
        ((doubleStarUnionEdgeEquiv_leftLeaf a b c i).trans
          (h.trans (doubleStarUnionEdgeEquiv_inl a b c).symm))
      simp at h', by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨(doubleStarLeftLeafEdge a b c i).2, Sym2.mem_mk_left _ _⟩⟩)
    (fun i₁ _ i₂ _ h ↦ by
      simpa using (doubleStarUnionEdgeEquiv a b c).injective
        ((doubleStarUnionEdgeEquiv_leftLeaf a b c i₁).trans
          (h.trans (doubleStarUnionEdgeEquiv_leftLeaf a b c i₂).symm)))
    (fun e he ↦ by
      obtain ⟨hne, heI⟩ := Finset.mem_erase.mp he
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at heI
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp heI.2
      have hadj : H.Adj (leftCenter a b c) w := H.mem_edgeSet.mp (hw ▸ e.2)
      rcases w with ((_ | i) | (_ | j)) | ⟨k, u⟩
      · simp [H, unionThreePaths_def, leftCenter] at hadj
      · exact ⟨i, Finset.mem_univ i, Subtype.ext hw.symm⟩
      · exact absurd (Subtype.ext hw) hne
      · simp [H, unionThreePaths_def, leftCenter] at hadj
      · simp [H, unionThreePaths_def, leftCenter] at hadj)
    (fun _ _ ↦ rfl)).symm

/-- Exact induced weight formula for the right double-star center `rightCenter a b c`. -/
theorem inducedWeight_rightCenter (a b c : ℕ)
    (f : (unionThreePaths (SimpleGraph.doubleStar a b) c).EdgeLabeling ℕ) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f (rightCenter a b c) =
      f (doubleStarInternalEdge a b c) + ∑ j : Fin b, f (doubleStarRightLeafEdge a b c j) := by
  classical
  rw [SimpleGraph.inducedWeight_def]
  let H := unionThreePaths (SimpleGraph.doubleStar a b) c
  let I := (Set.toFinite {e : H.edgeSet | e.1 ∈ H.incidenceSet (rightCenter a b c)}).toFinset
  have hmem_int : doubleStarInternalEdge a b c ∈ I := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨(doubleStarInternalEdge a b c).2, Sym2.mem_mk_right _ _⟩
  rw [← Finset.add_sum_erase I f hmem_int]; congr 1
  refine (Finset.sum_bij (fun j _ ↦ doubleStarRightLeafEdge a b c j)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
      have h' := (doubleStarUnionEdgeEquiv a b c).injective
        ((doubleStarUnionEdgeEquiv_rightLeaf a b c j).trans
          (h.trans (doubleStarUnionEdgeEquiv_inl a b c).symm))
      simp at h', by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨(doubleStarRightLeafEdge a b c j).2, Sym2.mem_mk_left _ _⟩⟩)
    (fun j₁ _ j₂ _ h ↦ by
      simpa using (doubleStarUnionEdgeEquiv a b c).injective
        ((doubleStarUnionEdgeEquiv_rightLeaf a b c j₁).trans
          (h.trans (doubleStarUnionEdgeEquiv_rightLeaf a b c j₂).symm)))
    (fun e he ↦ by
      obtain ⟨hne, heI⟩ := Finset.mem_erase.mp he
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at heI
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp heI.2
      have hadj : H.Adj (rightCenter a b c) w := H.mem_edgeSet.mp (hw ▸ e.2)
      rcases w with ((_ | i) | (_ | j)) | ⟨k, u⟩
      · exact absurd (Subtype.ext (hw.trans Sym2.eq_swap)) hne
      · simp [H, unionThreePaths_def, rightCenter] at hadj
      · simp [H, unionThreePaths_def, rightCenter] at hadj
      · exact ⟨j, Finset.mem_univ j, Subtype.ext hw.symm⟩
      · simp [H, unionThreePaths_def, rightCenter] at hadj)
    (fun _ _ ↦ rfl)).symm

private lemma isLeaf_doubleStar_union_left (a b c : ℕ) (i : Fin a) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsLeaf (.inl (.inl (some i))) := by
  refine ⟨leftCenter a b c, by simp [unionThreePaths_def, leftCenter], ?_⟩
  rintro (v | ⟨k, u⟩) hw
  · rw [unionThreePaths_def, SimpleGraph.sum_adj_inl] at hw
    exact congrArg Sum.inl ((SimpleGraph.isLeaf_doubleStar_inl_some a b i).eq_of_adj hw (by simp))
  · simp [unionThreePaths_def] at hw

private lemma isLeaf_doubleStar_union_right (a b c : ℕ) (j : Fin b) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsLeaf (.inl (.inr (some j))) := by
  refine ⟨rightCenter a b c, by simp [unionThreePaths_def, rightCenter], ?_⟩
  rintro (v | ⟨k, u⟩) hw
  · rw [unionThreePaths_def, SimpleGraph.sum_adj_inl] at hw
    exact congrArg Sum.inl ((SimpleGraph.isLeaf_doubleStar_inr_some a b j).eq_of_adj hw (by simp))
  · simp [unionThreePaths_def] at hw

/-- The induced weight of `.inl (.inl (some i))` equals `f (doubleStarLeftLeafEdge a b c i)`. -/
@[simp]
theorem inducedWeight_leftLeaf (a b c : ℕ)
    (f : (unionThreePaths (SimpleGraph.doubleStar a b) c).EdgeLabeling ℕ) (i : Fin a) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f (.inl (.inl (some i))) =
      f (doubleStarLeftLeafEdge a b c i) := by
  have hl := isLeaf_doubleStar_union_left a b c i
  have hadj : (unionThreePaths (SimpleGraph.doubleStar a b) c).Adj
      (.inl (.inl (some i))) (leftCenter a b c) := by simp [unionThreePaths_def, leftCenter]
  rw [SimpleGraph.inducedWeight_of_isLeaf f hl hadj]
  exact congrArg f (Subtype.ext Sym2.eq_swap)

/-- The induced weight of `.inl (.inr (some j))` equals `f (doubleStarRightLeafEdge a b c j)`. -/
@[simp]
theorem inducedWeight_rightLeaf (a b c : ℕ)
    (f : (unionThreePaths (SimpleGraph.doubleStar a b) c).EdgeLabeling ℕ) (j : Fin b) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f (.inl (.inr (some j))) =
      f (doubleStarRightLeafEdge a b c j) := by
  have hl := isLeaf_doubleStar_union_right a b c j
  have hadj : (unionThreePaths (SimpleGraph.doubleStar a b) c).Adj
      (.inl (.inr (some j))) (rightCenter a b c) := by simp [unionThreePaths_def, rightCenter]
  rw [SimpleGraph.inducedWeight_of_isLeaf f hl hadj]
  exact congrArg f (Subtype.ext Sym2.eq_swap)

/-- The induced weight of `.inr ⟨i, 0⟩` equals `f (doubleStarThreePathEdge a b c i 0)`. -/
@[simp]
theorem inducedWeight_threePathLeaf_zero (a b c : ℕ)
    (f : (unionThreePaths (SimpleGraph.doubleStar a b) c).EdgeLabeling ℕ) (i : Fin c) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f (.inr ⟨i, 0⟩) =
      f (doubleStarThreePathEdge a b c i 0) := by
  have hl := isLeaf_unionThreePaths_inr_zero (SimpleGraph.doubleStar a b) c i
  have hadj := adj_unionThreePaths_inr_zero_one (SimpleGraph.doubleStar a b) c i
  rw [SimpleGraph.inducedWeight_of_isLeaf f hl hadj]
  exact congrArg f (Subtype.ext
    (coe_unionThreePathsRightEdge_zero (SimpleGraph.doubleStar a b) c i).symm)

/-- The induced weight of `.inr ⟨i, 2⟩` equals `f (doubleStarThreePathEdge a b c i 1)`. -/
@[simp]
theorem inducedWeight_threePathLeaf_two (a b c : ℕ)
    (f : (unionThreePaths (SimpleGraph.doubleStar a b) c).EdgeLabeling ℕ) (i : Fin c) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f (.inr ⟨i, 2⟩) =
      f (doubleStarThreePathEdge a b c i 1) := by
  have hl := isLeaf_unionThreePaths_inr_two (SimpleGraph.doubleStar a b) c i
  have hadj := adj_unionThreePaths_inr_two_one (SimpleGraph.doubleStar a b) c i
  rw [SimpleGraph.inducedWeight_of_isLeaf f hl hadj]
  exact congrArg f (Subtype.ext (Sym2.eq_swap.trans
    (coe_unionThreePathsRightEdge_one (SimpleGraph.doubleStar a b) c i).symm))

/-! ### 2. Analytic Floor Identity and Center-Weight Criterion -/

/-- Analytic floor identity: for every integer `m ≥ 2`,
$\lfloor \tfrac{1}{2}(2m - 5 + \sqrt{8m^2 - 24m + 17}) \rfloor = \tau_0(m)$, since $2(2m - 3)^2$
is $\equiv 2 \pmod{4}$ and never a perfect square. -/
theorem floor_quadratic_eq_tauZero {m : ℕ} (hm : 2 ≤ m) :
    ⌊(2 * (m : ℝ) - 5 + Real.sqrt (8 * (m : ℝ) ^ 2 - 24 * (m : ℝ) + 17)) / 2⌋ = tauZero m := by
  rw [tauZero_def]
  let A : ℝ := 8 * (m : ℝ) ^ 2 - 24 * (m : ℝ) + 17
  let B : ℝ := 8 * (m : ℝ) ^ 2 - 24 * (m : ℝ) + 18
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h2m3_pos : (0 : ℝ) ≤ 2 * (m : ℝ) - 3 := by linarith
  have hA_pos : (0 : ℝ) < A := by
    have : A = 2 * (2 * (m : ℝ) - 3) ^ 2 - 1 := by dsimp [A]; ring
    nlinarith
  have hsqrtB : Real.sqrt B = Real.sqrt 2 * (2 * (m : ℝ) - 3) := by
    have hB_eq : B = 2 * (2 * (m : ℝ) - 3) ^ 2 := by dsimp [B]; ring
    rw [hB_eq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq h2m3_pos]
  have hrhs_eq : (1 + Real.sqrt 2) * ((m : ℝ) - 3 / 2) - 1 =
      (2 * (m : ℝ) - 5 + Real.sqrt B) / 2 := by rw [hsqrtB]; ring
  rw [← Int.floor_sub_intCast, Int.cast_one, hrhs_eq]
  refine le_antisymm (Int.floor_mono ?_) ?_
  · have hAB : A ≤ B := by dsimp [A, B]; linarith
    linarith [Real.sqrt_le_sqrt hAB]
  · rw [Int.le_floor]
    set k : ℤ := ⌊(2 * (m : ℝ) - 5 + Real.sqrt B) / 2⌋
    have hk_le : (k : ℝ) ≤ (2 * (m : ℝ) - 5 + Real.sqrt B) / 2 := Int.floor_le _
    by_contra hlt; push Not at hlt
    let t : ℤ := 2 * k - (2 * (m : ℤ) - 5)
    have ht_real : (t : ℝ) = 2 * (k : ℝ) - (2 * (m : ℝ) - 5) := by dsimp [t]; push_cast; ring
    have ht_gt : Real.sqrt A < (t : ℝ) := by linarith
    have ht_le : (t : ℝ) ≤ Real.sqrt B := by linarith
    have hsqrtA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
    have hsq_gt : A < (t : ℝ) ^ 2 := by nlinarith [Real.sq_sqrt hA_pos.le]
    have hsq_le : (t : ℝ) ^ 2 ≤ B := by
      have hB_nonneg : (0 : ℝ) ≤ B := by dsimp [B]; linarith
      nlinarith [Real.sq_sqrt hB_nonneg]
    have hsq_int_gt : 8 * (m : ℤ) ^ 2 - 24 * (m : ℤ) + 17 < t ^ 2 := by
      have h1 : ((8 * (m : ℤ) ^ 2 - 24 * (m : ℤ) + 17 : ℤ) : ℝ) < ((t ^ 2 : ℤ) : ℝ) := by
        push_cast; exact hsq_gt
      exact Int.cast_lt.mp h1
    have hsq_int_le : t ^ 2 ≤ 8 * (m : ℤ) ^ 2 - 24 * (m : ℤ) + 18 := by
      have h1 : ((t ^ 2 : ℤ) : ℝ) ≤ ((8 * (m : ℤ) ^ 2 - 24 * (m : ℤ) + 18 : ℤ) : ℝ) := by
        push_cast; exact hsq_le
      exact Int.cast_le.mp h1
    have ht_sq_eq : t ^ 2 = 2 * (2 * (m : ℤ) - 3) ^ 2 := by
      have : 8 * (m : ℤ) ^ 2 - 24 * (m : ℤ) + 18 = 2 * (2 * (m : ℤ) - 3) ^ 2 := by ring
      linarith
    obtain ⟨q, r, htr, hr0, hr4⟩ : ∃ q r : ℤ, t = 4 * q + r ∧ 0 ≤ r ∧ r < 4 :=
      ⟨t / 4, t % 4, (Int.mul_ediv_add_emod t 4).symm,
        Int.emod_nonneg t (by decide), Int.emod_lt_of_pos t (by decide)⟩
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    have hmod_lhs : t ^ 2 % 4 = 0 ∨ t ^ 2 % 4 = 1 := by
      have hsq : t ^ 2 = 4 * (4 * q ^ 2 + 2 * q * r) + r ^ 2 := by rw [htr]; ring
      rcases hr_cases with rfl | rfl | rfl | rfl <;> (rw [hsq]; omega)
    have hmod_rhs : 2 * (2 * (m : ℤ) - 3) ^ 2 % 4 = 2 := by
      have hexpand : 2 * (2 * (m : ℤ) - 3) ^ 2 = 4 * (2 * (m : ℤ) ^ 2 - 6 * (m : ℤ) + 4) + 2 :=
        by ring
      rw [hexpand]; omega
    rw [ht_sq_eq] at hmod_lhs; omega

private def doubleStarLeafVert (a b c : ℕ) :
    Fin a ⊕ Fin b ⊕ (Fin c × Fin 2) → (Option (Fin a) ⊕ Option (Fin b)) ⊕ (Σ _ : Fin c, Fin 3)
  | .inl i => .inl (.inl (some i))
  | .inr (.inl j) => .inl (.inr (some j))
  | .inr (.inr (i, k)) => if k.val = 0 then .inr ⟨i, 0⟩ else .inr ⟨i, 2⟩

private lemma inducedWeight_doubleStarLeafVert (a b c : ℕ)
    (f : (unionThreePaths (SimpleGraph.doubleStar a b) c).EdgeLabeling ℕ)
    (p : Fin a ⊕ Fin b ⊕ (Fin c × Fin 2)) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f (doubleStarLeafVert a b c p) =
      f (doubleStarUnionEdgeEquiv a b c (.inr p)) := by
  rcases p with i | j | ⟨i, k⟩
  · simp [doubleStarLeafVert]
  · simp [doubleStarLeafVert]
  · fin_cases k <;> simp [doubleStarLeafVert]

private lemma leafVert_weight_inj_and_bound {a b c : ℕ}
    {f : (unionThreePaths (SimpleGraph.doubleStar a b) c).EdgeLabeling ℕ}
    (hf : (unionThreePaths (SimpleGraph.doubleStar a b) c).IsBijectiveEdgeLabeling f) :
    Function.Injective (fun p ↦
      (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f
        (doubleStarLeafVert a b c p)) ∧
    ∀ p, (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f
        (doubleStarLeafVert a b c p) ≤ a + b + 1 + 2 * c ∧
      (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f
        (doubleStarLeafVert a b c p) ≠ f (doubleStarInternalEdge a b c) := by
  refine ⟨fun p₁ p₂ hp ↦ ?_, fun p ↦ ?_⟩
  · dsimp only at hp
    rw [inducedWeight_doubleStarLeafVert, inducedWeight_doubleStarLeafVert] at hp
    exact Sum.inr.inj ((doubleStarUnionEdgeEquiv a b c).injective (hf.injective hp))
  · rw [inducedWeight_doubleStarLeafVert]
    refine ⟨ncard_edgeSet_doubleStar_unionThreePaths a b c ▸ hf.le_ncard_edgeSet _, fun heq ↦ ?_⟩
    have hinj_eq := hf.injective heq
    rw [← doubleStarUnionEdgeEquiv_inl] at hinj_eq
    have hsum := (doubleStarUnionEdgeEquiv a b c).injective hinj_eq
    simp at hsum

private def doubleStarVertEquiv (a b c : ℕ) :
    ((Fin c ⊕ Bool) ⊕ (Fin a ⊕ Fin b ⊕ (Fin c × Fin 2))) ≃
      ((Option (Fin a) ⊕ Option (Fin b)) ⊕ (Σ _ : Fin c, Fin 3)) where
  toFun
    | .inl (.inl i) => threePathCenter a b c i
    | .inl (.inr false) => leftCenter a b c
    | .inl (.inr true) => rightCenter a b c
    | .inr p => doubleStarLeafVert a b c p
  invFun
    | .inl (.inl none) => .inl (.inr false)
    | .inl (.inl (some i)) => .inr (.inl i)
    | .inl (.inr none) => .inl (.inr true)
    | .inl (.inr (some j)) => .inr (.inr (.inl j))
    | .inr ⟨i, u⟩ =>
      if u.val = 0 then .inr (.inr (.inr (i, 0)))
      else if u.val = 1 then .inl (.inl i) else .inr (.inr (.inr (i, 1)))
  left_inv := by
    rintro ((i | (_ | _)) | (i | j | ⟨i, k⟩)) <;> try rfl
    fin_cases k <;> rfl
  right_inv := by
    rintro (((_ | i) | (_ | j)) | ⟨i, u⟩) <;> try rfl
    fin_cases u <;> rfl

private lemma injective_of_card_image_univ {α β : Type*} [Fintype α] [DecidableEq β]
    {g : α → β} (h : (Finset.univ.image g).card = Fintype.card α) : Function.Injective g := by
  have hinj := Finset.injOn_of_card_image_eq (s := (Finset.univ : Finset α))
    (by rwa [Finset.card_univ])
  exact fun x y hxy ↦ hinj (Finset.mem_coe.mpr (Finset.mem_univ x))
    (Finset.mem_coe.mpr (Finset.mem_univ y)) hxy

private lemma isAntimagicLabeling_of_ctr_inj_and_bound {a b c : ℕ}
    {f : (unionThreePaths (SimpleGraph.doubleStar a b) c).EdgeLabeling ℕ}
    (hf : (unionThreePaths (SimpleGraph.doubleStar a b) c).IsBijectiveEdgeLabeling f)
    (hctr_inj : Function.Injective (fun x : Fin c ⊕ Bool ↦
      (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f
        (doubleStarVertEquiv a b c (.inl x))))
    (hctr_bound : ∀ x : Fin c ⊕ Bool,
      (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f
        (doubleStarVertEquiv a b c (.inl x)) = f (doubleStarInternalEdge a b c) ∨
      a + b + 1 + 2 * c < (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f
        (doubleStarVertEquiv a b c (.inl x))) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagicLabeling f := by
  obtain ⟨hleaf_inj, hleaf_bd⟩ := leafVert_weight_inj_and_bound hf
  refine ⟨hf, ?_⟩
  suffices hinj_all : Function.Injective
      ((unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f ∘
        doubleStarVertEquiv a b c) by
    intro u v huv
    exact (doubleStarVertEquiv a b c).symm.injective (hinj_all (by
      change (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f
          (doubleStarVertEquiv a b c ((doubleStarVertEquiv a b c).symm u)) =
        (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f
          (doubleStarVertEquiv a b c ((doubleStarVertEquiv a b c).symm v))
      simpa using huv))
  rintro (x₁ | p₁) (x₂ | p₂) heq
  · exact congrArg Sum.inl (hctr_inj heq)
  · exfalso
    obtain ⟨hle, hne⟩ := hleaf_bd p₂
    have heq' : (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f
        (doubleStarVertEquiv a b c (.inl x₁)) =
      (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f
        (doubleStarLeafVert a b c p₂) := heq
    rcases hctr_bound x₁ with h1 | h1
    · exact hne (heq'.symm.trans h1)
    · omega
  · exfalso
    obtain ⟨hle, hne⟩ := hleaf_bd p₁
    have heq' : (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f
        (doubleStarLeafVert a b c p₁) =
      (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f
        (doubleStarVertEquiv a b c (.inl x₂)) := heq
    rcases hctr_bound x₂ with h1 | h1
    · exact hne (heq'.trans h1)
    · omega
  · exact congrArg Sum.inr (hleaf_inj heq)

/-- **Center-weight criterion for antimagicness of $S_{a,b} + c P_3$**: for positive integers
`a, b, c` with `c ≤ tauZero (a + b + 1)` and `m = a + b + 1`, if `f` is a bijective edge labeling
of `unionThreePaths (SimpleGraph.doubleStar a b) c` such that the `c + 1` center weights
`{φ(u_1), ..., φ(u_c), φ(u_{c+1})}` equal `{f(e_I)} ∪ [m + 2c + 1, m + 3c]`, then `f` is an
antimagic labeling. -/
theorem isAntimagicLabeling_of_center_weights_eq {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hc_le : (c : ℤ) ≤ tauZero (a + b + 1))
    {f : (unionThreePaths (SimpleGraph.doubleStar a b) c).EdgeLabeling ℕ}
    (hf : (unionThreePaths (SimpleGraph.doubleStar a b) c).IsBijectiveEdgeLabeling f)
    (hw : ((fun i : Fin c ↦ (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f
        (threePathCenter a b c i)) '' Set.univ) ∪
      {(unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f (leftCenter a b c)} =
      {f (doubleStarInternalEdge a b c)} ∪ Set.Icc (a + b + 1 + 2 * c + 1) (a + b + 1 + 3 * c)) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagicLabeling f := by
  classical
  let m := a + b + 1
  let K := m + 2 * c
  have hK : (unionThreePaths (SimpleGraph.doubleStar a b) c).edgeSet.ncard = K :=
    ncard_edgeSet_doubleStar_unionThreePaths a b c
  let eI := doubleStarInternalEdge a b c
  let wF : (Option (Fin a) ⊕ Option (Fin b)) ⊕ (Σ _ : Fin c, Fin 3) → ℕ :=
    (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f
  have heI_le : f eI ≤ K := hK ▸ hf.le_ncard_edgeSet eI
  let ctr : Option (Fin c) → (Option (Fin a) ⊕ Option (Fin b)) ⊕ (Σ _ : Fin c, Fin 3)
    | some i => threePathCenter a b c i | none => leftCenter a b c
  let T_fin : Finset ℕ := insert (f eI) (Finset.Icc (K + 1) (K + c))
  have heI_not_mem : f eI ∉ Finset.Icc (K + 1) (K + c) := by simp only [Finset.mem_Icc]; omega
  have hT_card : T_fin.card = c + 1 := by
    rw [Finset.card_insert_of_notMem heI_not_mem, Nat.card_Icc]; omega
  have himg_ctr : Finset.univ.image (fun x : Option (Fin c) ↦ wF (ctr x)) = T_fin := by
    ext y
    have hy_mem := Set.ext_iff.mp hw y
    simp only [Set.mem_union, Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff,
      Set.mem_Icc] at hy_mem
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Option.exists, ctr, wF,
      T_fin, Finset.mem_insert, Finset.mem_Icc, eI, K, m]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ hy_mem.mp (Or.inr h0.symm) |>.imp id fun ⟨h1, h2⟩ ↦
        ⟨by omega, by omega⟩)
      (fun h1 ↦ hy_mem.mp (Or.inl h1) |>.imp id fun ⟨h2, h3⟩ ↦ ⟨by omega, by omega⟩),
      fun h ↦ (hy_mem.mpr (h.imp id fun ⟨h1, h2⟩ ↦ ⟨by omega, by omega⟩)).elim Or.inr
        fun h0 ↦ Or.inl h0.symm⟩
  have hctr_w_inj : Function.Injective (fun x : Option (Fin c) ↦ wF (ctr x)) :=
    injective_of_card_image_univ (by rw [himg_ctr, hT_card, Fintype.card_option, Fintype.card_fin])
  have hsum_ctr : 2 * ∑ x : Option (Fin c), wF (ctr x) = 2 * f eI + c * (2 * m + 5 * c + 1) := by
    rw [show ∑ x : Option (Fin c), wF (ctr x) = ∑ y ∈ T_fin, y by
      rw [← himg_ctr, Finset.sum_image (fun _ _ _ _ h ↦ hctr_w_inj h)],
      Finset.sum_insert heI_not_mem, Nat.mul_add, sum_Icc_succ_add_eq K c]
    dsimp [K]; ring
  let fFn : (unionThreePaths (SimpleGraph.doubleStar a b) c).edgeSet → ℕ := f
  have hsum_edges : 2 * ∑ e, fFn e = K * (K + 1) := by
    have himg_edges : Finset.univ.image fFn = Finset.Icc 1 K := by
      ext y; rw [Finset.mem_image, Finset.mem_Icc]
      exact ⟨fun ⟨e, _, he⟩ ↦ ⟨he ▸ hf.one_le e, he ▸ hK ▸ hf.le_ncard_edgeSet e⟩,
        fun ⟨h1, h2⟩ ↦
          let ⟨e, he⟩ := hf.exists_edge_eq h1 (hK.symm ▸ h2)
          ⟨e, Finset.mem_univ e, he⟩⟩
    rw [show (∑ e, fFn e) = ∑ y ∈ Finset.Icc 1 K, y by
      rw [← himg_edges, Finset.sum_image (fun _ _ _ _ h ↦ hf.injective h)], sum_Icc_one_eq K]
    obtain ⟨q, hq⟩ := (Nat.even_mul_succ_self K).two_dvd; rw [hq]; omega
  have hsum_leaves : (∑ p : Fin a ⊕ Fin b ⊕ (Fin c × Fin 2), wF (doubleStarLeafVert a b c p)) +
      fFn eI = ∑ e, fFn e := by
    rw [(Equiv.sum_comp (doubleStarUnionEdgeEquiv a b c) fFn).symm,
      Fintype.sum_sum_type (α₁ := Unit)]
    have hunit : (∑ u : Unit, fFn (doubleStarUnionEdgeEquiv a b c (.inl u))) = fFn eI := by
      rw [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
        doubleStarUnionEdgeEquiv_inl]
    rw [hunit]
    have hleaf_eq : (∑ p : Fin a ⊕ Fin b ⊕ (Fin c × Fin 2), wF (doubleStarLeafVert a b c p)) =
        ∑ p : Fin a ⊕ Fin b ⊕ (Fin c × Fin 2), fFn (doubleStarUnionEdgeEquiv a b c (.inr p)) :=
      Finset.sum_congr rfl fun p _ ↦ inducedWeight_doubleStarLeafVert a b c f p
    rw [hleaf_eq, Nat.add_comm]
  have htot_split : (∑ x : Option (Fin c), wF (ctr x)) +
      (∑ p : Fin a ⊕ Fin b ⊕ (Fin c × Fin 2), wF (doubleStarLeafVert a b c p)) +
      wF (rightCenter a b c) = K * (K + 1) := by
    have hcomp := (Equiv.sum_comp (doubleStarVertEquiv a b c) wF).symm
    have hhand : (∑ v, wF v) = K * (K + 1) := (SimpleGraph.sum_inducedWeight f).trans hsum_edges
    rw [hhand, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool] at hcomp
    have hopt : ∑ x : Option (Fin c), wF (ctr x) =
        wF (leftCenter a b c) + ∑ i : Fin c, wF (threePathCenter a b c i) := Fintype.sum_option _
    dsimp [doubleStarVertEquiv] at hcomp; omega
  have hright_formula : 2 * (wF (rightCenter a b c) : ℤ) =
      (m : ℤ) ^ 2 + 2 * (m : ℤ) * (c : ℤ) - (c : ℤ) ^ 2 + (m : ℤ) + (c : ℤ) := by
    have h2leaves : 2 * (∑ p, wF (doubleStarLeafVert a b c p)) + 2 * f eI = K * (K + 1) := by
      have := congrArg (2 * ·) hsum_leaves; rw [Nat.mul_add, hsum_edges] at this; exact this
    set S_c : ℕ := ∑ x : Option (Fin c), wF (ctr x)
    set S_l : ℕ := ∑ p : Fin a ⊕ Fin b ⊕ (Fin c × Fin 2), wF (doubleStarLeafVert a b c p)
    set W_r : ℕ := wF (rightCenter a b c)
    have hz1 : 2 * (S_c : ℤ) = 2 * (f eI : ℤ) + (c : ℤ) * (2 * (m : ℤ) + 5 * (c : ℤ) + 1) := by
      exact_mod_cast hsum_ctr
    have hz2 : 2 * (S_l : ℤ) + 2 * (f eI : ℤ) = (K : ℤ) * ((K : ℤ) + 1) := by
      exact_mod_cast h2leaves
    have hz3 : (S_c : ℤ) + (S_l : ℤ) + (W_r : ℤ) = (K : ℤ) * ((K : ℤ) + 1) := by
      exact_mod_cast htot_split
    have hK_z : (K : ℤ) = (m : ℤ) + 2 * (c : ℤ) := by push_cast [K]; ring
    rw [hK_z] at hz2 hz3; linarith
  have hm_ge : 3 ≤ m := by dsimp [m]; omega
  have hc_quad : (c : ℝ) ≤
      (2 * (m : ℝ) - 5 + Real.sqrt (8 * (m : ℝ) ^ 2 - 24 * (m : ℝ) + 17)) / 2 := by
    rw [← floor_quadratic_eq_tauZero (m := m) (by omega)] at hc_le
    exact Int.le_floor.mp hc_le
  have hdisc_nonneg : (0 : ℝ) ≤ 8 * (m : ℝ) ^ 2 - 24 * (m : ℝ) + 17 := by
    have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    nlinarith
  have hquad_ineq : ((c : ℝ) - (2 * (m : ℝ) - 5) / 2) ^ 2 ≤
      (8 * (m : ℝ) ^ 2 - 24 * (m : ℝ) + 17) / 4 := by
    set δ : ℝ := (c : ℝ) - (2 * (m : ℝ) - 5) / 2
    set S : ℝ := Real.sqrt (8 * (m : ℝ) ^ 2 - 24 * (m : ℝ) + 17) / 2
    have hδ_le : δ ≤ S := by dsimp [δ, S]; linarith
    have hS_sq : S ^ 2 = (8 * (m : ℝ) ^ 2 - 24 * (m : ℝ) + 17) / 4 := by
      dsimp [S]; rw [div_pow, Real.sq_sqrt hdisc_nonneg]; norm_num
    by_cases hδ_nonneg : 0 ≤ δ
    · nlinarith
    · push Not at hδ_nonneg
      have hc_r : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      have hδ_lb : (7 - 2 * (m : ℝ)) / 2 ≤ δ := by dsimp [δ]; linarith
      nlinarith
  have hright_ge : K + c + 1 ≤ wF (rightCenter a b c) := by
    have hreal : 2 * ((m : ℝ) + 3 * (c : ℝ) + 1) ≤
        (m : ℝ) ^ 2 + 2 * (m : ℝ) * (c : ℝ) - (c : ℝ) ^ 2 + (m : ℝ) + (c : ℝ) := by nlinarith
    have hint : 2 * ((m : ℤ) + 3 * (c : ℤ) + 1) ≤
        (m : ℤ) ^ 2 + 2 * (m : ℤ) * (c : ℤ) - (c : ℤ) ^ 2 + (m : ℤ) + (c : ℤ) := by
      have h1 : ((2 * ((m : ℤ) + 3 * (c : ℤ) + 1) : ℤ) : ℝ) ≤
          (((m : ℤ) ^ 2 + 2 * (m : ℤ) * (c : ℤ) - (c : ℤ) ^ 2 + (m : ℤ) + (c : ℤ) : ℤ) : ℝ) := by
        push_cast; exact hreal
      exact Int.cast_le.mp h1
    have hK_z : (K : ℤ) = (m : ℤ) + 2 * (c : ℤ) := by push_cast [K]; ring
    omega
  have hctr_mem : ∀ x : Option (Fin c), wF (ctr x) = f eI ∨
      (K + 1 ≤ wF (ctr x) ∧ wF (ctr x) ≤ K + c) := fun x ↦ by
    have hx : wF (ctr x) ∈ T_fin := by
      rw [← himg_ctr]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    rcases Finset.mem_insert.mp hx with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Finset.mem_Icc.mp h2)
  refine isAntimagicLabeling_of_ctr_inj_and_bound hf ?_ ?_
  · rintro (i₁ | (_ | _)) (i₂ | (_ | _)) heq <;>
      change wF _ = wF _ at heq <;> dsimp [doubleStarVertEquiv] at heq
    · exact congrArg Sum.inl (Option.some.inj (hctr_w_inj (a₁ := some i₁) (a₂ := some i₂) heq))
    · have hopt := hctr_w_inj (a₁ := some i₁) (a₂ := none) heq; simp at hopt
    · exfalso; rcases hctr_mem (some i₁) with h1 | ⟨_, h2⟩ <;> dsimp [ctr] at * <;> omega
    · have hopt := hctr_w_inj (a₁ := none) (a₂ := some i₂) heq; simp at hopt
    · rfl
    · exfalso; rcases hctr_mem none with h1 | ⟨_, h2⟩ <;> dsimp [ctr] at * <;> omega
    · exfalso; rcases hctr_mem (some i₂) with h1 | ⟨_, h2⟩ <;> dsimp [ctr] at * <;> omega
    · exfalso; rcases hctr_mem none with h1 | ⟨_, h2⟩ <;> dsimp [ctr] at * <;> omega
    · rfl
  · rintro (i | (_ | _)) <;> change wF _ = f eI ∨ _ < wF _ <;> dsimp [doubleStarVertEquiv]
    · exact (hctr_mem (some i)).imp id fun ⟨h1, _⟩ ↦ by dsimp [ctr, K, m] at h1; omega
    · exact (hctr_mem none).imp id fun ⟨h1, _⟩ ↦ by dsimp [ctr, K, m] at h1; omega
    · exact Or.inr (by dsimp [K, m] at hright_ge; omega)

/-! ### 3. Partition-to-Labeling Bridges for $S_{a,b} + c P_3$ -/

private noncomputable def finEquivFinset {S : Finset ℕ} {n : ℕ} (hS : S.card = n) : Fin n ≃ S :=
  (S.orderIsoOfFin hS).toEquiv

private lemma sum_finEquivFinset {S : Finset ℕ} {n : ℕ} (hS : S.card = n) :
    ∑ i : Fin n, (finEquivFinset hS i : ℕ) = ∑ x ∈ S, x :=
  Finset.sum_bij (fun i _ ↦ (finEquivFinset hS i : ℕ)) (fun i _ ↦ (finEquivFinset hS i).2)
    (fun _ _ _ _ h ↦ (finEquivFinset hS).injective (Subtype.ext h))
    (fun x hx ↦ ⟨(finEquivFinset hS).symm ⟨x, hx⟩, Finset.mem_univ _,
      congrArg Subtype.val ((finEquivFinset hS).apply_symm_apply ⟨x, hx⟩)⟩)
    (fun _ _ ↦ rfl)

private lemma sum_pair_finEquivFinset {S : Finset ℕ} (hS : S.card = 2) :
    (finEquivFinset hS 0 : ℕ) + (finEquivFinset hS 1 : ℕ) = ∑ x ∈ S, x :=
  (Fin.sum_univ_two fun k : Fin 2 ↦ (finEquivFinset hS k : ℕ)).symm.trans (sum_finEquivFinset hS)

private lemma exists_bijective_labeling_of_partition {a b c : ℕ}
    (eI : ℕ) (EA EB : Finset ℕ) (Ep : Fin c → Finset ℕ)
    (hEA : EA.card = a) (hEB : EB.card = b) (hEp : ∀ i : Fin c, (Ep i).card = 2)
    (hunion : insert eI (EA ∪ EB ∪ Finset.univ.biUnion Ep) = Finset.Icc 1 (a + b + 1 + 2 * c)) :
    ∃ f : (unionThreePaths (SimpleGraph.doubleStar a b) c).EdgeLabeling ℕ,
      (unionThreePaths (SimpleGraph.doubleStar a b) c).IsBijectiveEdgeLabeling f ∧
      f (doubleStarInternalEdge a b c) = eI ∧
      (∀ i : Fin c, (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f
        (threePathCenter a b c i) = ∑ x ∈ Ep i, x) ∧
      (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f (leftCenter a b c) =
        eI + ∑ x ∈ EA, x ∧
      (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f (rightCenter a b c) =
        eI + ∑ x ∈ EB, x := by
  classical
  let K := a + b + 1 + 2 * c
  let H := unionThreePaths (SimpleGraph.doubleStar a b) c
  have hK : H.edgeSet.ncard = K := ncard_edgeSet_doubleStar_unionThreePaths a b c
  let g : Unit ⊕ Fin a ⊕ Fin b ⊕ (Fin c × Fin 2) → ℕ
    | .inl _ => eI
    | .inr (.inl i) => (finEquivFinset hEA i).1
    | .inr (.inr (.inl j)) => (finEquivFinset hEB j).1
    | .inr (.inr (.inr (i, k))) => (finEquivFinset (hEp i) k).1
  let f : H.EdgeLabeling ℕ := fun e ↦ g ((doubleStarUnionEdgeEquiv a b c).symm e)
  have hf_eq : ∀ q, f (doubleStarUnionEdgeEquiv a b c q) = g q := fun q ↦ by
    dsimp [f]; rw [Equiv.symm_apply_apply]
  have himg_g : Finset.univ.image g = Finset.Icc 1 K := by
    rw [← hunion]; ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_union, Finset.mem_biUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨_ | i | j | ⟨i, k⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Or.inl (finEquivFinset hEA i).2))
      · exact Or.inr (Or.inl (Or.inr (finEquivFinset hEB j).2))
      · exact Or.inr (Or.inr ⟨i, (finEquivFinset (hEp i) k).2⟩)
    · rintro (rfl | ((hxA | hxB) | ⟨i, hxP⟩))
      · exact ⟨.inl (), rfl⟩
      · exact ⟨.inr (.inl ((finEquivFinset hEA).symm ⟨x, hxA⟩)),
          congrArg Subtype.val ((finEquivFinset hEA).apply_symm_apply ⟨x, hxA⟩)⟩
      · exact ⟨.inr (.inr (.inl ((finEquivFinset hEB).symm ⟨x, hxB⟩))),
          congrArg Subtype.val ((finEquivFinset hEB).apply_symm_apply ⟨x, hxB⟩)⟩
      · exact ⟨.inr (.inr (.inr (i, (finEquivFinset (hEp i)).symm ⟨x, hxP⟩))),
          congrArg Subtype.val ((finEquivFinset (hEp i)).apply_symm_apply ⟨x, hxP⟩)⟩
  have hg_inj : Function.Injective g := injective_of_card_image_univ <| by
    rw [himg_g, Nat.card_Icc, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_unit, Fintype.card_fin, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    dsimp [K]; omega
  have hf_bij : H.IsBijectiveEdgeLabeling f := by
    rw [SimpleGraph.isBijectiveEdgeLabeling_iff, hK]
    refine ⟨fun e _ ↦ ?_, fun _ _ _ _ heq ↦ ?_, fun y hy ↦ ?_⟩
    · have hmem : f e ∈ Finset.Icc 1 K := by
        rw [← himg_g]; exact Finset.mem_image_of_mem g (Finset.mem_univ _)
      exact Finset.mem_Icc.mp hmem
    · exact (doubleStarUnionEdgeEquiv a b c).symm.injective (hg_inj heq)
    · have hmem : y ∈ Finset.univ.image g := by rw [himg_g]; exact Finset.mem_Icc.mpr hy
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨doubleStarUnionEdgeEquiv a b c q, Set.mem_univ _, hf_eq q⟩
  refine ⟨f, hf_bij, by simpa [hf_eq] using hf_eq (.inl ()), fun i ↦ ?_, ?_, ?_⟩
  · rw [inducedWeight_threePathCenter, ← doubleStarUnionEdgeEquiv_threePath,
      ← doubleStarUnionEdgeEquiv_threePath, hf_eq, hf_eq]
    exact sum_pair_finEquivFinset (hEp i)
  · rw [inducedWeight_leftCenter, ← doubleStarUnionEdgeEquiv_inl, hf_eq]
    simp_rw [← doubleStarUnionEdgeEquiv_leftLeaf, hf_eq]; dsimp [g]; rw [sum_finEquivFinset hEA]
  · rw [inducedWeight_rightCenter, ← doubleStarUnionEdgeEquiv_inl, hf_eq]
    simp_rw [← doubleStarUnionEdgeEquiv_rightLeaf, hf_eq]; dsimp [g]; rw [sum_finEquivFinset hEB]

/-- **General partition-to-antimagicness criterion for $S_{a,b} + c P_3$**: if `{1, ..., k}`
(`k = a + b + 1 + 2c`) partitions into `{eI}`, `EA` (size `a`), `EB` (size `b`), and `Ep i`
(size `2` for `i : Fin c`) such that the `c + 2` center sums `wp i = ∑ x ∈ Ep i, x`,
`wA = eI + ∑ x ∈ EA, x`, and `wB = eI + ∑ x ∈ EB, x` are pairwise distinct and each equals `eI`
or exceeds `k`, then `unionThreePaths (SimpleGraph.doubleStar a b) c` is antimagic. -/
theorem isAntimagic_of_partition_weights {a b c : ℕ}
    (eI : ℕ) (EA EB : Finset ℕ) (Ep : Fin c → Finset ℕ)
    (hEA : EA.card = a) (hEB : EB.card = b) (hEp : ∀ i : Fin c, (Ep i).card = 2)
    (hunion : insert eI (EA ∪ EB ∪ Finset.univ.biUnion Ep) = Finset.Icc 1 (a + b + 1 + 2 * c))
    (hwp_inj : Function.Injective (fun i : Fin c ↦ ∑ x ∈ Ep i, x))
    (hwAB_ne : eI + ∑ x ∈ EA, x ≠ eI + ∑ x ∈ EB, x)
    (hwp_ne : ∀ i : Fin c,
      (∑ x ∈ Ep i, x) ≠ eI + ∑ x ∈ EA, x ∧ (∑ x ∈ Ep i, x) ≠ eI + ∑ x ∈ EB, x)
    (hwp_bound : ∀ i : Fin c, (∑ x ∈ Ep i, x) = eI ∨ a + b + 1 + 2 * c < ∑ x ∈ Ep i, x)
    (hwA_bound : eI + ∑ x ∈ EA, x = eI ∨ a + b + 1 + 2 * c < eI + ∑ x ∈ EA, x)
    (hwB_bound : eI + ∑ x ∈ EB, x = eI ∨ a + b + 1 + 2 * c < eI + ∑ x ∈ EB, x) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic := by
  obtain ⟨f, hf_bij, hfeI, hwp, hwA, hwB⟩ :=
    exists_bijective_labeling_of_partition eI EA EB Ep hEA hEB hEp hunion
  refine ⟨f, isAntimagicLabeling_of_ctr_inj_and_bound hf_bij ?_ ?_⟩
  · rintro (i₁ | (_ | _)) (i₂ | (_ | _)) heq <;> dsimp [doubleStarVertEquiv] at heq
    · rw [hwp i₁, hwp i₂] at heq; exact congrArg Sum.inl (hwp_inj heq)
    · exfalso; rw [hwp i₁, hwA] at heq; exact (hwp_ne i₁).1 heq
    · exfalso; rw [hwp i₁, hwB] at heq; exact (hwp_ne i₁).2 heq
    · exfalso; rw [hwA, hwp i₂] at heq; exact (hwp_ne i₂).1 heq.symm
    · rfl
    · exfalso; rw [hwA, hwB] at heq; exact hwAB_ne heq
    · exfalso; rw [hwB, hwp i₂] at heq; exact (hwp_ne i₂).2 heq.symm
    · exfalso; rw [hwB, hwA] at heq; exact hwAB_ne heq.symm
    · rfl
  · rintro (i | (_ | _)) <;> dsimp [doubleStarVertEquiv]
    · rw [hwp i, hfeI]; exact hwp_bound i
    · rw [hwA, hfeI]; exact hwA_bound
    · rw [hwB, hfeI]; exact hwB_bound

/-- **Center-interval partition specialization**: for `1 ≤ a`, `1 ≤ b`, `1 ≤ c`, and
`(c : ℤ) ≤ tauZero (a + b + 1)` (`k = a + b + 1 + 2c`), if `{1, ..., k}` partitions into `{eI}`,
`EA` (size `a`), `EB` (size `b`), and `Ep i` (size `2` for `i : Fin c`) such that
`insert (eI + ∑ x ∈ EA, x) (Finset.univ.image fun i ↦ ∑ x ∈ Ep i, x) =
insert eI (Finset.Icc (k + 1) (k + c))`, then `unionThreePaths (SimpleGraph.doubleStar a b) c`
is antimagic. -/
theorem isAntimagic_of_prop5_partition {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hc_le : (c : ℤ) ≤ tauZero (a + b + 1))
    (eI : ℕ) (EA EB : Finset ℕ) (Ep : Fin c → Finset ℕ)
    (hEA : EA.card = a) (hEB : EB.card = b) (hEp : ∀ i : Fin c, (Ep i).card = 2)
    (hunion : insert eI (EA ∪ EB ∪ Finset.univ.biUnion Ep) = Finset.Icc 1 (a + b + 1 + 2 * c))
    (hw_finset : insert (eI + ∑ x ∈ EA, x) (Finset.univ.image fun i : Fin c ↦ ∑ x ∈ Ep i, x) =
      insert eI (Finset.Icc (a + b + 1 + 2 * c + 1) (a + b + 1 + 3 * c))) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic := by
  obtain ⟨f, hf_bij, hfeI, hwp, hwA, _⟩ :=
    exists_bijective_labeling_of_partition eI EA EB Ep hEA hEB hEp hunion
  refine ⟨f, isAntimagicLabeling_of_center_weights_eq ha hb hc hc_le hf_bij ?_⟩
  have hcoe := congrArg (fun S : Finset ℕ ↦ (S : Set ℕ)) hw_finset
  simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ, Finset.coe_Icc]
    at hcoe
  have h1 : ((fun i : Fin c ↦ (unionThreePaths (SimpleGraph.doubleStar a b) c).inducedWeight f
      (threePathCenter a b c i)) '' Set.univ) = Set.range fun i : Fin c ↦ ∑ x ∈ Ep i, x := by
    rw [Set.image_univ]; ext y; simp [hwp]
  rw [h1, hwA, hfeI, Set.union_comm, ← Set.insert_eq, hcoe, Set.insert_eq]

/-- Alias for `isAntimagic_of_prop5_partition`: constructs an antimagic labeling of
`unionThreePaths (SimpleGraph.doubleStar a b) c` directly from a partition of
`Finset.Icc 1 (a + b + 1 + 2 * c)` realizing the center-weight interval. -/
theorem isAntimagic_doubleStar_unionThreePaths_of_partition {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hc_le : (c : ℤ) ≤ tauZero (a + b + 1))
    (eI : ℕ) (EA EB : Finset ℕ) (Ep : Fin c → Finset ℕ)
    (hEA : EA.card = a) (hEB : EB.card = b) (hEp : ∀ i : Fin c, (Ep i).card = 2)
    (hunion : insert eI (EA ∪ EB ∪ Finset.univ.biUnion Ep) = Finset.Icc 1 (a + b + 1 + 2 * c))
    (hw_finset : insert (eI + ∑ x ∈ EA, x) (Finset.univ.image fun i : Fin c ↦ ∑ x ∈ Ep i, x) =
      insert eI (Finset.Icc (a + b + 1 + 2 * c + 1) (a + b + 1 + 3 * c))) :
    (unionThreePaths (SimpleGraph.doubleStar a b) c).IsAntimagic :=
  isAntimagic_of_prop5_partition ha hb hc hc_le eI EA EB Ep hEA hEB hEp hunion hw_finset

end Papers.arxiv_2503_15296

end
