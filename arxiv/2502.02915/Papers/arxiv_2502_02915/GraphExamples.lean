module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "On a trace formula for counting
   Eulerian cycles", arXiv:2502.02915, https://arxiv.org/abs/2502.02915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02915.FinSerreEval

import Mathlib.Tactic.FinCases

/-!
# Concrete Eulerian Graph Example (`G₂`)

Formalizes Section 5, Example 2 (`Figure 1(b)`, `Example E:eulerian`) of the source paper,
constructing the Eulerian Serre graph `exampleG2` (`4` vertices, `8` edges, genus `5`), its
reference Eulerian orientation `exampleG2Orientation` and spanning tree `exampleG2Tree`, verifying
the `v₃`-reduced out-Laplacian and determinant `6`, BEST-theorem and `t ≥ 3` directed trace
formulas (`6`), the full 16-row table of Eulerian orientations summing to `ec(G₂) = 88`, the
pointwise co-tree trace evaluation tables (`exampleG2CoTreeEdgeTrace_eq`,
`exampleG2CoTreeVertTrace_eq`), and both `32`-term undirected trace sums (`88`).

## Main declarations

* `exampleG2Src`, `exampleG2`, `exampleG2Orientation`, `hExampleG2Orientation`,
  `exampleG2OrientationEquivFin8`, `card_exampleG2_edge`, `genus_exampleG2`, `exampleG2Tree`,
  `exampleG2_connected`: graph `G₂` from Figure 1(b) and its spanning tree `T`.
* `exampleG2EulerianRow`, `exampleG2ArborescenceTable`, `exampleG2OrientFinset`,
  `outdeg_exampleG2Orientation`, `isEulerianOrientation_exampleG2Orientation`,
  `reducedOutLaplacian_exampleG2Orientation`, `det_reducedOutLaplacian_exampleG2Orientation`,
  `inArborescenceCount_exampleG2_table`, `ecDir_exampleG2_table`,
  `inArborescenceCount_exampleG2Orientation`, `ecDir_exampleG2Orientation`,
  `exampleG2_directed_trace_and_counts`, `exampleG2EulerianOrientationEquiv`,
  `card_eulerianOrientations_exampleG2`, `ec_exampleG2`, `nonempty_eulerianCircuit_exampleG2`.
* `exampleG2CoEquiv`, `exampleG2CoLookup`, `exampleG2BitEquiv`, `exampleG2CoTreeIntEdge`,
  `exampleG2CoTreeIntVert`, `exampleG2_coTree_trace_pointwise`, `exampleG2CoTreeEdgeTraceTable`,
  `exampleG2CoTreeVertTraceTable`, `exampleG2CoTreeEdgeTrace_eq`, `exampleG2CoTreeVertTrace_eq`,
  `exampleG2_undirected_trace_and_counts`.

## Source correspondence

Source file: `CountingEuerian.tex`, lines 541–631.

## Formalization Notes

None (in `E:eulerian`; Section 6.1 and 6.2 errata on `G₂` are handled in `CombinedReduction`).
-/

public section

open scoped BigOperators Nat Papers.arxiv_2502_02915

namespace Papers.arxiv_2502_02915

open Complex Finset Matrix TauCeti TauCeti.SerreGraph

/-! ### Section 5, Example 2 (`E:eulerian`): The Eulerian Graph `G₂` -/

/-- Source table for the 16 oriented darts of `exampleG2` (`0..7` positive, `8..15` reverse). -/
@[expose] def exampleG2Src : Fin 16 → Fin 4 :=
  ![1, 2, 0, 0, 1, 3, 3, 2, 0, 0, 2, 3, 2, 1, 1, 3]

/-- Concrete Eulerian Serre graph `G₂` on `4` vertices and `8` edges (Figure 1(b),
Example `E:eulerian`). -/
abbrev exampleG2 : SerreGraph := mkFinSerreGraph 4 8 16 rfl exampleG2Src

@[simp]
theorem exampleG2_src_apply (d : exampleG2.E) : exampleG2.src d = exampleG2Src d := (rfl)

@[simp]
theorem exampleG2_rev_apply (d : exampleG2.E) :
    exampleG2.rev d = (⟨(Fin.val d + 8) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) := (rfl)

/-- Reference Eulerian orientation `O = {0..7}` of `exampleG2` from Figure 1(b). -/
@[expose] def exampleG2Orientation : Set exampleG2.E := {d : Fin 16 | d.1 < 8}

/-- Unfolding characterization of `exampleG2Orientation`. -/
theorem exampleG2Orientation_def : exampleG2Orientation = {d : Fin 16 | d.1 < 8} := (rfl)

@[simp]
theorem mem_exampleG2Orientation_iff (d : exampleG2.E) :
    d ∈ exampleG2Orientation ↔ Fin.val d < 8 := Iff.rfl

/-- Scoped decidable membership in `exampleG2Orientation`. -/
scoped instance instDecidablePredExampleG2Orientation :
    DecidablePred (· ∈ exampleG2Orientation) :=
  fun d => decidable_of_iff' _ (mem_exampleG2Orientation_iff d)

/-- `exampleG2Orientation` is a valid Serre orientation of `exampleG2`. -/
theorem hExampleG2Orientation : exampleG2.IsOrientation exampleG2Orientation := by
  rw [exampleG2.isOrientation_iff]; intro (d : Fin 16); fin_cases d <;> decide

/-- Equivalence between `exampleG2Orientation` and `Fin 8`. -/
@[expose] def exampleG2OrientationEquivFin8 : exampleG2Orientation ≃ Fin 8 where
  toFun d := ⟨Fin.val d.1, (mem_exampleG2Orientation_iff d.1).mp d.2⟩
  invFun i := ⟨⟨i.1, by omega⟩, (mem_exampleG2Orientation_iff _).mpr i.2⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl

@[simp] theorem exampleG2OrientationEquivFin8_val (d : exampleG2Orientation) :
    (exampleG2OrientationEquivFin8 d).1 = d.1.1 := rfl

@[simp] theorem exampleG2OrientationEquivFin8_symm_val (i : Fin 8) :
    (exampleG2OrientationEquivFin8.symm i).1 = (⟨i.1, by omega⟩ : Fin 16) := rfl

@[simp]
theorem card_exampleG2_edge : Fintype.card exampleG2.Edge = 8 := by
  rw [← Fintype.card_congr (orientationEdgeEquiv exampleG2 hExampleG2Orientation),
    Fintype.card_congr exampleG2OrientationEquivFin8, Fintype.card_fin]

@[simp]
theorem genus_exampleG2 : genus exampleG2 = 5 := by rw [genus_def, card_exampleG2_edge]; rfl

/-- Spanning tree `T` of `exampleG2` with edges `{e₀, e₁, e₃}` and co-tree
`{e₂, e₄, e₅, e₆, e₇}`. -/
def exampleG2Tree : exampleG2.SpanningTree :=
  let P (d : Fin 16) : Prop := d.1 % 8 = 0 ∨ d.1 % 8 = 1 ∨ d.1 % 8 = 3
  let subTo : Fin 6 → Fin 16 := ![0, 1, 3, 8, 9, 11]
  mkFinSpanningTree exampleG2 {d : Fin 16 | P d}
    (fun (e : Fin 16) he => by have he' : P e := he; clear he; revert he'; fin_cases e <;> decide)
    (0 : Fin 4) ![0, 1, 1, 1] subTo (by decide)
    (fun ⟨(e : Fin 16), he⟩ => by
      dsimp; have he' : P e := he; clear he; revert he'; fin_cases e <;> decide)
    (by decide) (fun v hv => by
      have hp : ∀ w : Fin 4, w ≠ 0 → ∃ i : Fin 6, exampleG2.src (exampleG2.rev (subTo i)) = w ∧
          (![0, 1, 1, 1] : Fin 4 → ℕ) (exampleG2.src (subTo i)) + 1 =
            (![0, 1, 1, 1] : Fin 4 → ℕ) w := by decide
      exact hp v hv)
    (by decide) (by decide)

/-- Unfolding characterization of `exampleG2Tree.darts`. -/
theorem exampleG2Tree_darts :
    exampleG2Tree.darts = {d : Fin 16 | d.1 % 8 = 0 ∨ d.1 % 8 = 1 ∨ d.1 % 8 = 3} := by
  unfold exampleG2Tree; exact mkFinSpanningTree_darts ..

@[simp]
theorem mem_exampleG2Tree_darts_iff (d : exampleG2.E) :
    d ∈ exampleG2Tree.darts ↔ Fin.val d % 8 = 0 ∨ Fin.val d % 8 = 1 ∨ Fin.val d % 8 = 3 := by
  rw [exampleG2Tree_darts]; exact Iff.rfl

/-- Decidable membership in `exampleG2Tree.darts`. -/
scoped instance instDecidablePredExampleG2Tree :
    DecidablePred (· ∈ exampleG2Tree.darts) :=
  fun d => decidable_of_iff' _ (mem_exampleG2Tree_darts_iff d)

/-- `exampleG2` is connected. -/
theorem exampleG2_connected : exampleG2.Connected :=
  exampleG2.nonempty_spanningTree_iff.mp ⟨exampleG2Tree⟩

/-! #### Eulerian Orientations, Reduced Out-Laplacians, and BEST Theorem on `G₂` -/

/-- The 16 Eulerian orientations of `exampleG2` listed row-by-row from lines 606–621
(`true` = `eᵢ`, `false` = `eᵢ⁻¹`; row `0` is `exampleG2Orientation`). -/
@[expose] def exampleG2EulerianRow : Fin 16 → Fin 8 → Bool :=
  ![![true, true, true, true, true, true, true, true],
    ![true, true, true, true, false, true, false, false],
    ![true, true, true, true, false, false, true, false],
    ![true, false, true, false, false, true, false, true],
    ![true, false, true, false, false, false, true, true],
    ![true, false, false, true, true, true, true, true],
    ![true, false, false, true, false, true, false, false],
    ![true, false, false, true, false, false, true, false],
    ![false, true, true, false, true, true, false, true],
    ![false, true, true, false, true, false, true, true],
    ![false, true, true, false, false, false, false, false],
    ![false, true, false, true, true, true, false, false],
    ![false, true, false, true, true, false, true, false],
    ![false, false, false, false, true, true, false, true],
    ![false, false, false, false, true, false, true, true],
    ![false, false, false, false, false, false, false, false]]

/-- Arborescence and directed Eulerian cycle counts `In_w(G₂, o') = ec(G₂, o')` (lines 606–621). -/
@[expose] def exampleG2ArborescenceTable : Fin 16 → ℕ :=
  ![6, 5, 5, 6, 6, 6, 5, 5, 5, 5, 6, 6, 6, 5, 5, 6]

/-- Orientation `Finset` on `exampleG2.E` determined by sign choices `b : Fin 8 → Bool`. -/
@[expose] def exampleG2OrientFinset (b : Fin 8 → Bool) : Finset exampleG2.E :=
  (Finset.univ : Finset (Fin 8)).map
    ⟨fun i => (if b i then ⟨i.1, by omega⟩ else ⟨i.1 + 8, by omega⟩ : Fin 16), by
      intro i j h; have hv := congrArg Fin.val h
      by_cases hi : b i <;> by_cases hj : b j <;> simp [hi, hj] at hv <;> exact Fin.ext (by omega)⟩

private theorem mem_exampleG2OrientFinset_iff (b : Fin 8 → Bool) (d : exampleG2.E) :
    d ∈ exampleG2OrientFinset b ↔
      (if h : Fin.val d < 8 then b ⟨Fin.val d, h⟩ = true
       else b ⟨Fin.val d - 8, by omega⟩ = false) := by
  simp only [exampleG2OrientFinset, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨i, hi⟩ => hi ▸ by cases hb : b i <;> simp [hb, i.2, show ¬ (i.1 + 8 < 8) by omega],
    fun h => by
      by_cases hd : Fin.val d < 8
      · simp only [hd, ↓reduceDIte] at h; exact ⟨⟨Fin.val d, hd⟩, Fin.ext (by simp [h])⟩
      · simp only [hd, ↓reduceDIte] at h; have hf : b ⟨Fin.val d - 8, by omega⟩ = false := h
        exact ⟨⟨Fin.val d - 8, by omega⟩, Fin.ext (by simp [hf]; omega)⟩⟩

private theorem exampleG2OrientFinset_row0_coe :
    (exampleG2OrientFinset (exampleG2EulerianRow 0) : Set exampleG2.E) = exampleG2Orientation := by
  ext (d : Fin 16); rw [Finset.mem_coe, mem_exampleG2OrientFinset_iff, mem_exampleG2Orientation_iff]
  fin_cases d <;> decide

private def g2OrientEquivFin8 (b : Fin 8 → Bool) :
    Fin 8 ≃ (exampleG2OrientFinset b : Set exampleG2.E) where
  toFun i := ⟨if b i then (⟨i.1, by omega⟩ : Fin 16) else ⟨i.1 + 8, by omega⟩, by
    rw [Finset.mem_coe, mem_exampleG2OrientFinset_iff]; cases hb : b i <;> simp [hb, i.2]⟩
  invFun e := ⟨Fin.val e.1 % 8, Nat.mod_lt _ (by decide)⟩
  left_inv i := Fin.ext (by cases hb : b i <;> simp [hb, Nat.mod_eq_of_lt i.2])
  right_inv := fun ⟨(d : Fin 16), hd⟩ => Subtype.ext (Fin.ext (by
    rw [Finset.mem_coe, mem_exampleG2OrientFinset_iff] at hd
    by_cases h8 : d.1 < 8
    · simp only [h8, ↓reduceDIte] at hd; simp [Nat.mod_eq_of_lt h8, hd]
    · simp only [h8, ↓reduceDIte] at hd
      have hm : d.1 % 8 = d.1 - 8 := by
        conv_lhs => rw [show d.1 = (d.1 - 8) + 8 by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp [hm, hd]; omega))

private theorem outdeg_exampleG2OrientFinset (b : Fin 8 → Bool) (v : exampleG2.V) :
    (toDirectedMultigraph exampleG2 (exampleG2OrientFinset b : Set exampleG2.E)).outdeg v =
      (Finset.univ.filter fun i : Fin 8 =>
        (if b i then exampleG2Src ⟨i.1, by omega⟩ else exampleG2Src ⟨i.1 + 8, by omega⟩) =
          v).card := by
  rw [(toDirectedMultigraph exampleG2 _).outdeg_def,
    (toDirectedMultigraph exampleG2 _).outEdges_def]
  refine Finset.card_bij (fun e _ => (g2OrientEquivFin8 b).symm e)
    (fun e he => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      let i := (g2OrientEquivFin8 b).symm e
      have h := congrArg (fun x : (exampleG2OrientFinset b : Set exampleG2.E) =>
        exampleG2Src x.1) ((g2OrientEquivFin8 b).apply_symm_apply e)
      change exampleG2Src (if b i then ⟨i.1, by omega⟩ else ⟨i.1 + 8, by omega⟩) =
        exampleG2Src e.1 at h
      cases hb : b i
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h.trans he
      · simp only [hb, ↓reduceIte] at h ⊢; exact h.trans he)
    (fun _ _ _ _ h => (g2OrientEquivFin8 b).symm.injective h)
    (fun i hi => ⟨g2OrientEquivFin8 b i, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      dsimp [g2OrientEquivFin8]; cases hb : b i <;> simpa [hb] using hi,
      (g2OrientEquivFin8 b).symm_apply_apply i⟩)

/-- Decidable characterization of `IsEulerianOrientation exampleG2` on finite dart subsets. -/
theorem isEulerianOrientation_exampleG2_finset_iff (O : Finset exampleG2.E) :
    IsEulerianOrientation exampleG2 (O : Set exampleG2.E) ↔
      (∀ d : Fin 16, (d : exampleG2.E) ∈ O ↔ exampleG2.rev d ∉ O) ∧
      (∀ v : Fin 4, (O.filter fun d : Fin 16 => exampleG2Src d = v).card =
        (O.filter fun d : Fin 16 => exampleG2Src (exampleG2.rev d) = v).card) := by
  rw [isEulerianOrientation_iff_balanced]
  refine and_congr ((exampleG2.isOrientation_iff _).trans (by simp)) (forall_congr' fun v => ?_)
  have hcard : ∀ f : exampleG2.E → exampleG2.V, [DecidablePred fun d => f d = v] →
      (Finset.univ.filter fun e : (O : Set exampleG2.E) => f e.1 = v).card =
      (O.filter fun d => f d = v).card := fun f _ =>
    Finset.card_bij (fun e _ => e.1)
      (fun e he => Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun d hd => ⟨⟨d, (Finset.mem_filter.mp hd).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩, rfl⟩)
  simp_rw [exampleG2.tgt_def]
  rw [hcard exampleG2.src, hcard (fun d => exampleG2.src (exampleG2.rev d))]

/-- Scoped decidable Eulerian-orientation predicate on finite dart subsets of `exampleG2`. -/
scoped instance instDecidableIsEulerianOrientationExampleG2 (O : Finset exampleG2.E) :
    Decidable (IsEulerianOrientation exampleG2 (O : Set exampleG2.E)) :=
  decidable_of_iff' _ (isEulerianOrientation_exampleG2_finset_iff O)

private theorem isEulerianOrientation_exampleG2EulerianRow (k : Fin 16) :
    IsEulerianOrientation exampleG2
      (exampleG2OrientFinset (exampleG2EulerianRow k) : Set exampleG2.E) :=
  (show ∀ j : Fin 16, IsEulerianOrientation exampleG2
    (exampleG2OrientFinset (exampleG2EulerianRow j) : Set exampleG2.E) by decide) k

private theorem exampleG2_set_transport
    (F : ∀ (O : Set exampleG2.E) [Fintype O], Prop) {O₁ O₂ : Set exampleG2.E}
    [inst₁ : Fintype O₁] [inst₂ : Fintype O₂] (heq : O₁ = O₂) (h : F O₁) : F O₂ := by
  subst heq; rwa [Subsingleton.elim inst₂ inst₁]

/-- Under `exampleG2Orientation`, every vertex of `exampleG2` has out-degree `2` (line 588). -/
theorem outdeg_exampleG2Orientation (v : exampleG2.V) :
    (toDirectedMultigraph exampleG2 exampleG2Orientation).outdeg v = 2 := by
  refine exampleG2_set_transport (fun O _ => (toDirectedMultigraph exampleG2 O).outdeg v = 2)
    exampleG2OrientFinset_row0_coe ?_
  rw [outdeg_exampleG2OrientFinset]; revert v; decide

/-- `exampleG2Orientation` is an Eulerian orientation of `exampleG2`. -/
theorem isEulerianOrientation_exampleG2Orientation :
    IsEulerianOrientation exampleG2 exampleG2Orientation :=
  exampleG2OrientFinset_row0_coe ▸ isEulerianOrientation_exampleG2EulerianRow 0

/-- Order-preserving equivalence `Fin 3 ≃ {v : exampleG2.V // v ≠ 3}` for `L_o^{red(v₃)}`. -/
def exampleG2Fin3EquivNe3 : Fin 3 ≃ {v : exampleG2.V // v ≠ (3 : Fin 4)} where
  toFun i := ⟨(⟨i.1, by omega⟩ : Fin 4), by fin_cases i <;> decide⟩
  invFun x := ⟨Fin.val x.1, by rcases x with ⟨(v : Fin 4), hv⟩; revert hv; fin_cases v <;> decide⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)

private def g2LapMinor (r : Fin 16) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    (if i = j then
      ∑ m : Fin 8,
        if (if exampleG2EulerianRow r m then exampleG2Src ⟨m.1, by omega⟩
            else exampleG2Src ⟨m.1 + 8, by omega⟩).1 = i.1 then (1 : ℤ) else 0
     else 0) -
    ∑ m : Fin 8,
      if (if exampleG2EulerianRow r m then exampleG2Src ⟨m.1, by omega⟩
          else exampleG2Src ⟨m.1 + 8, by omega⟩).1 = i.1 ∧
         (if exampleG2EulerianRow r m then exampleG2Src ⟨m.1 + 8, by omega⟩
          else exampleG2Src ⟨m.1, by omega⟩).1 = j.1 then (1 : ℤ) else 0

private theorem submatrix_outLaplacian_row (k : Fin 16) :
    (((toDirectedMultigraph exampleG2
      (exampleG2OrientFinset (exampleG2EulerianRow k) : Set exampleG2.E)).outLaplacianMatrix
        (fun _ ↦ (1 : ℤ))).submatrix
          (fun x : {v : exampleG2.V // v ≠ (3 : Fin 4)} ↦ x.1)
          (fun x : {v : exampleG2.V // v ≠ (3 : Fin 4)} ↦ x.1)).submatrix
      exampleG2Fin3EquivNe3 exampleG2Fin3EquivNe3 = g2LapMinor k := by
  ext i j
  simp only [Matrix.submatrix_apply, DirectedMultigraph.outLaplacianMatrix_apply,
    DirectedMultigraph.outEdges_def, Finset.filter_filter, Finset.sum_filter]
  simp only [toDirectedMultigraph_src, toDirectedMultigraph_tgt, g2LapMinor, Matrix.of_apply]
  rw [← Equiv.sum_comp (g2OrientEquivFin8 (exampleG2EulerianRow k)),
    ← Equiv.sum_comp (g2OrientEquivFin8 (exampleG2EulerianRow k))]
  have hij : ((exampleG2Fin3EquivNe3 i).1 = (exampleG2Fin3EquivNe3 j).1) ↔ i = j :=
    ⟨fun h => exampleG2Fin3EquivNe3.injective (Subtype.ext h),
      fun h => congrArg (fun x => (exampleG2Fin3EquivNe3 x).1) h⟩
  have hsrc : ∀ m : Fin 8, (exampleG2.src (g2OrientEquivFin8 (exampleG2EulerianRow k) m).1 =
      (exampleG2Fin3EquivNe3 i).1) ↔ (if exampleG2EulerianRow k m then exampleG2Src ⟨m.1, by omega⟩
        else exampleG2Src ⟨m.1 + 8, by omega⟩).1 = i.1 := fun m => by
    dsimp [g2OrientEquivFin8, exampleG2Fin3EquivNe3]
    cases hb : exampleG2EulerianRow k m <;> simp [Fin.ext_iff]
  have htgt : ∀ m : Fin 8, (exampleG2.tgt (g2OrientEquivFin8 (exampleG2EulerianRow k) m).1 =
      (exampleG2Fin3EquivNe3 j).1) ↔ (if exampleG2EulerianRow k m then
        exampleG2Src ⟨m.1 + 8, by omega⟩ else exampleG2Src ⟨m.1, by omega⟩).1 = j.1 := fun m => by
    rw [exampleG2.tgt_def]; dsimp [g2OrientEquivFin8, exampleG2Fin3EquivNe3]
    cases hb : exampleG2EulerianRow k m
    · simp [Fin.ext_iff, show (m.1 + 8 + 8) % 16 = m.1 by omega]
    · simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : m.1 + 8 < 16)]
  simp_rw [hij, hsrc, htgt]

/-- Removing row and column `v₃` from the out-Laplacian of `(G₂, o)` yields
`[[2, 0, -1], [-1, 2, -1], [-1, 0, 2]]` (lines 590–594). -/
theorem reducedOutLaplacian_exampleG2Orientation :
    (((toDirectedMultigraph exampleG2 exampleG2Orientation).outLaplacianMatrix
      (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : exampleG2.V // v ≠ (3 : Fin 4)} ↦ x.1)
        (fun x : {v : exampleG2.V // v ≠ (3 : Fin 4)} ↦ x.1)).submatrix
      exampleG2Fin3EquivNe3 exampleG2Fin3EquivNe3 =
      Matrix.of ![![(2 : ℤ), 0, -1], ![-1, 2, -1], ![-1, 0, 2]] := by
  refine exampleG2_set_transport
    (fun O _ => (((toDirectedMultigraph exampleG2 O).outLaplacianMatrix
      (fun _ ↦ (1 : ℤ))).submatrix (fun x : {v : exampleG2.V // v ≠ (3 : Fin 4)} ↦ x.1)
        (fun x : {v : exampleG2.V // v ≠ (3 : Fin 4)} ↦ x.1)).submatrix
      exampleG2Fin3EquivNe3 exampleG2Fin3EquivNe3 =
      Matrix.of ![![(2 : ℤ), 0, -1], ![-1, 2, -1], ![-1, 0, 2]])
    exampleG2OrientFinset_row0_coe ?_
  rw [submatrix_outLaplacian_row 0]; ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Determinant of the `v₃`-reduced out-Laplacian of `(G₂, o)` equals `6` (lines 590–594). -/
theorem det_reducedOutLaplacian_exampleG2Orientation :
    (((toDirectedMultigraph exampleG2 exampleG2Orientation).outLaplacianMatrix
      (fun _ ↦ (1 : ℤ))).submatrix
        (fun x : {v : exampleG2.V // v ≠ (3 : Fin 4)} ↦ x.1)
        (fun x : {v : exampleG2.V // v ≠ (3 : Fin 4)} ↦ x.1)).det = 6 := by
  rw [← Matrix.det_submatrix_equiv_self exampleG2Fin3EquivNe3,
    reducedOutLaplacian_exampleG2Orientation, Matrix.det_fin_three]; norm_num

/-- For each row `k : Fin 16` and root `w`, `In_w(G₂, o'_k)` matches `exampleG2ArborescenceTable k`
(lines 605–622). -/
theorem inArborescenceCount_exampleG2_table (k : Fin 16) (w : exampleG2.V) :
    inArborescenceCount
      (toDirectedMultigraph exampleG2
        (exampleG2OrientFinset (exampleG2EulerianRow k) : Set exampleG2.E)) w =
      exampleG2ArborescenceTable k := by
  rw [inArborescenceCount_serre_eq exampleG2 exampleG2_connected
    (isEulerianOrientation_exampleG2EulerianRow k) w (3 : Fin 4)]
  have hdet_tab : ∀ r : Fin 16, (g2LapMinor r).det = (exampleG2ArborescenceTable r : ℤ) := by
    intro r; rw [Matrix.det_fin_three]; revert r; decide
  have h := (inArborescenceCount_eq_det_outLaplacianMatrix _ (3 : Fin 4)).trans
    ((Matrix.det_submatrix_equiv_self exampleG2Fin3EquivNe3 _).symm.trans
      ((congrArg Matrix.det (submatrix_outLaplacian_row k)).trans (hdet_tab k)))
  exact Int.ofNat.inj h

/-- For each row `k : Fin 16`, `ec(G₂, o'_k) = exampleG2ArborescenceTable k` (lines 605–622). -/
theorem ecDir_exampleG2_table (k : Fin 16) :
    ecDir exampleG2 (exampleG2OrientFinset (exampleG2EulerianRow k) : Set exampleG2.E) =
      exampleG2ArborescenceTable k := by
  rw [ecDir_eq_best exampleG2 exampleG2_connected (by simp)
    (isEulerianOrientation_exampleG2EulerianRow k) (3 : Fin 4),
    inArborescenceCount_exampleG2_table k (3 : Fin 4)]
  have hout2 : ∀ (r : Fin 16) (v : Fin 4),
      (Finset.univ.filter fun i : Fin 8 =>
        (if exampleG2EulerianRow r i then exampleG2Src ⟨i.1, by omega⟩
         else exampleG2Src ⟨i.1 + 8, by omega⟩) = v).card = 2 := by decide
  rw [Finset.prod_eq_one fun (v : Fin 4) _ => by
    rw [outdeg_exampleG2OrientFinset, hout2 k v]; decide, mul_one]

/-- Rooted in-arborescence count `In_w(G₂, o) = 6` at every root `w` (line 590). -/
theorem inArborescenceCount_exampleG2Orientation (w : exampleG2.V) :
    inArborescenceCount (toDirectedMultigraph exampleG2 exampleG2Orientation) w = 6 :=
  exampleG2_set_transport
    (fun O _ => inArborescenceCount (toDirectedMultigraph exampleG2 O) w = 6)
    exampleG2OrientFinset_row0_coe (inArborescenceCount_exampleG2_table 0 w)

/-- Directed Eulerian cycle count `ec(G₂, o) = 6` (line 590). -/
theorem ecDir_exampleG2Orientation : ecDir exampleG2 exampleG2Orientation = 6 := by
  rw [← exampleG2OrientFinset_row0_coe]; exact ecDir_exampleG2_table 0

/-- For every `t ≥ 3`, both directed trace formulas (`T:directed_eulerian`) and both normalized
co-tree counts `N_{t, F}(𝟙_{o,T}, 8) / 8` and `N~_{t, F}(𝟙_{o,T}, 8) / 8` equal `6`
(lines 596–597). -/
theorem exampleG2_directed_trace_and_counts {t : ℕ} (ht : 3 ≤ t) :
    let _ : NeZero t := ⟨by omega⟩
    let F := exampleG2Orientation \ exampleG2Tree.darts
    let αOT := allOnesOTChain exampleG2 hExampleG2Orientation exampleG2Tree (ZMod t)
    1 / ((8 : ℂ) * (t : ℂ) ^ 5) *
        (∑ γ : submodChain exampleG2 (ZMod t) F,
          rootPow t (-sigmaO exampleG2 hExampleG2Orientation t γ.1) *
            ((twistedEdgeAdjMatrix exampleG2 hExampleG2Orientation t γ.1) ^ 8).trace) = 6 ∧
    1 / ((8 : ℂ) * (t : ℂ) ^ 5) *
        (∑ γ : submodChain exampleG2 (ZMod t) F,
          rootPow t (-sigmaO exampleG2 hExampleG2Orientation t γ.1) *
            ((twistedVertexAdjMatrix exampleG2 hExampleG2Orientation t γ.1) ^ 8).trace) = 6 ∧
    (circuitCount exampleG2 t hExampleG2Orientation F αOT 8 : ℚ) / 8 = 6 ∧
    (closedWalkCount exampleG2 t hExampleG2Orientation F αOT 8 : ℚ) / 8 = 6 := by
  let _ : NeZero t := ⟨by omega⟩; intro _ F αOT
  have hm : 1 ≤ Fintype.card exampleG2.Edge := by simp
  have htrE := ecDir_eq_trace_twistedEdgeAdjMatrix exampleG2 hm exampleG2Tree
    isEulerianOrientation_exampleG2Orientation ht
  have htrV := ecDir_eq_trace_twistedVertexAdjMatrix exampleG2 hm exampleG2Tree
    isEulerianOrientation_exampleG2Orientation ht
  dsimp only at htrE htrV
  rw [ecDir_exampleG2Orientation, card_exampleG2_edge, genus_exampleG2] at htrE htrV
  have hall := allOnesO_mem_homology₁_of_balanced exampleG2 hExampleG2Orientation (ZMod t)
    ((isEulerianOrientation_iff_balanced exampleG2 exampleG2Orientation).mp
      isEulerianOrientation_exampleG2Orientation).2
  have hc_full := mul_ecDir_eq_circuitCountFull exampleG2 hExampleG2Orientation ht hm
  rw [card_exampleG2_edge, ecDir_exampleG2Orientation] at hc_full
  have hc_eq : circuitCount exampleG2 t hExampleG2Orientation F αOT 8 = 48 := by
    rw [show αOT = _ from allOnesOTChain_def _ _ _ _,
      circuitCount_coTree_eq exampleG2 t hExampleG2Orientation exampleG2Tree hall 8, ← hc_full]
  have hw_full := mul_ecDir_eq_closedWalkCountFull exampleG2 hExampleG2Orientation ht hm
  rw [card_exampleG2_edge, ecDir_exampleG2Orientation] at hw_full
  have hw_eq : closedWalkCount exampleG2 t hExampleG2Orientation F αOT 8 = 48 := by
    rw [show αOT = _ from allOnesOTChain_def _ _ _ _,
      closedWalkCount_coTree_eq exampleG2 t hExampleG2Orientation exampleG2Tree hall 8, ← hw_full]
  exact ⟨by simpa using htrE.symm, by simpa using htrV.symm,
    by rw [hc_eq]; norm_num, by rw [hw_eq]; norm_num⟩

private def g2FindRow (b : Fin 8 → Bool) : Fin 16 :=
  ((List.finRange 16).find? fun k => decide (exampleG2EulerianRow k = b)).getD 0

private abbrev g2Bal (b : Fin 8 → Bool) : Prop :=
  (b 0).toNat + (b 1).toNat = (b 2).toNat + (b 3).toNat ∧
  (b 0).toNat + (b 4).toNat = (b 5).toNat + (b 6).toNat ∧
  (b 1).toNat + (b 7).toNat = (b 2).toNat + (b 4).toNat ∧
  (b 3).toNat + (b 7).toNat = (b 5).toNat + (b 6).toNat

private theorem isEulerianOrientation_exampleG2OrientFinset_imp (b : Fin 8 → Bool)
    (h : IsEulerianOrientation exampleG2 (exampleG2OrientFinset b : Set exampleG2.E)) :
    g2Bal b := by
  have hv := ((isEulerianOrientation_exampleG2_finset_iff (exampleG2OrientFinset b)).mp h).2
  have hcard : ∀ (f : exampleG2.E → Fin 4) (v : Fin 4),
      ((exampleG2OrientFinset b).filter fun d => f d = v).card =
      ∑ i : Fin 8, if f (if b i then ⟨i.1, by omega⟩ else ⟨i.1 + 8, by omega⟩) = v then 1
        else 0 := fun f v => by
    rw [Finset.card_filter]
    refine Finset.sum_bij (fun d _ => ⟨Fin.val d % 8, Nat.mod_lt _ (by decide)⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun d₁ hd₁ d₂ hd₂ heq => congrArg Subtype.val
        (((g2OrientEquivFin8 b).right_inv ⟨d₁, hd₁⟩).symm.trans
          ((congrArg (g2OrientEquivFin8 b) heq).trans
            ((g2OrientEquivFin8 b).right_inv ⟨d₂, hd₂⟩))))
      (fun i _ => ⟨(g2OrientEquivFin8 b i).1, (g2OrientEquivFin8 b i).2,
        Fin.ext (congrArg Fin.val ((g2OrientEquivFin8 b).left_inv i))⟩)
      (fun d hd => by
        have h1 := congrArg (fun x : (exampleG2OrientFinset b : Set exampleG2.E) => f x.1)
          ((g2OrientEquivFin8 b).right_inv ⟨d, hd⟩)
        dsimp [g2OrientEquivFin8] at h1; rw [h1])
  have hswap : ∀ (p : Bool) (i : Fin 8),
      exampleG2.rev (if p then (⟨i.1, by omega⟩ : Fin 16) else ⟨i.1 + 8, by omega⟩) =
      if p then ⟨i.1 + 8, by omega⟩ else ⟨i.1, by omega⟩ := fun p i => by
    cases p <;> simp [Nat.mod_eq_of_lt (by omega : i.1 + 8 < 16),
      show (i.1 + 8 + 8) % 16 = i.1 by omega]
  let w (v : Fin 4) (i : Fin 8) (t : Bool) : ℕ :=
    if exampleG2Src (if t then ⟨i.1, by omega⟩ else ⟨i.1 + 8, by omega⟩) = v then 1 else 0
  have hv' : ∀ v : Fin 4, (∑ i : Fin 8, w v i (b i)) = ∑ i : Fin 8, w v i (!(b i)) := fun v => by
    have h0 := hv v; rw [hcard, hcard] at h0
    refine h0.trans (Finset.sum_congr rfl fun i _ => ?_); rw [hswap (b i) i]; cases b i <;> rfl
  have hw0 : ∀ (i : Fin 8) (t : Bool), w 0 i t = if t then (![0, 0, 1, 1, 0, 0, 0, 0] : Fin 8 → ℕ) i
      else (![1, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℕ) i := by decide
  have hw1 : ∀ (i : Fin 8) (t : Bool), w 1 i t = if t then (![1, 0, 0, 0, 1, 0, 0, 0] : Fin 8 → ℕ) i
      else (![0, 0, 0, 0, 0, 1, 1, 0] : Fin 8 → ℕ) i := by decide
  have hw2 : ∀ (i : Fin 8) (t : Bool), w 2 i t = if t then (![0, 1, 0, 0, 0, 0, 0, 1] : Fin 8 → ℕ) i
      else (![0, 0, 1, 0, 1, 0, 0, 0] : Fin 8 → ℕ) i := by decide
  have hw3 : ∀ (i : Fin 8) (t : Bool), w 3 i t = if t then (![0, 0, 0, 0, 0, 1, 1, 0] : Fin 8 → ℕ) i
      else (![0, 0, 0, 1, 0, 0, 0, 1] : Fin 8 → ℕ) i := by decide
  have hb1 : ∀ p : Bool, (if p then (1 : ℕ) else 0) = p.toNat := fun p => by cases p <;> rfl
  have hb0 : ∀ p : Bool, (if p then (0 : ℕ) else 1) = 1 - p.toNat := fun p => by cases p <;> rfl
  have hnot : ∀ p : Bool, (!p).toNat = 1 - p.toNat := fun p => by cases p <;> rfl
  have hbz : ∀ p : Bool, (if p then (0 : ℕ) else 0) = 0 := fun p => by cases p <;> rfl
  have hv0 := hv' 0; have hv1 := hv' 1; have hv2 := hv' 2; have hv3 := hv' 3
  simp only [Fin.sum_univ_eight, hw0, hw1, hw2, hw3, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hb1, hb0, hnot, hbz, add_zero, zero_add]
    at hv0 hv1 hv2 hv3
  have hb_le : ∀ i : Fin 8, (b i).toNat ≤ 1 := fun i => Bool.toNat_le (b i)
  have h0 := hb_le 0; have h1 := hb_le 1; have h2 := hb_le 2; have h3 := hb_le 3
  have h4 := hb_le 4; have h5 := hb_le 5; have h6 := hb_le 6; have h7 := hb_le 7
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem g2Bal_findRow_vec (b0 b1 b2 b3 : Bool) :
    ∀ b4 b5 b6 b7 : Bool,
      g2Bal ![b0, b1, b2, b3, b4, b5, b6, b7] →
      exampleG2EulerianRow (g2FindRow ![b0, b1, b2, b3, b4, b5, b6, b7]) =
        ![b0, b1, b2, b3, b4, b5, b6, b7] := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- Computable bijection between `Fin 16` (the 16 rows of the Section 5 table) and all Eulerian
orientations of `exampleG2`. -/
def exampleG2EulerianOrientationEquiv :
    Fin 16 ≃ {O : Finset exampleG2.E // IsEulerianOrientation exampleG2 (O : Set exampleG2.E)} where
  toFun k := ⟨exampleG2OrientFinset (exampleG2EulerianRow k),
    isEulerianOrientation_exampleG2EulerianRow k⟩
  invFun O := g2FindRow fun i => decide ((⟨i.1, by omega⟩ : Fin 16) ∈ O.1)
  left_inv k := by
    have hb : (fun i : Fin 8 => decide
        ((⟨i.1, by omega⟩ : Fin 16) ∈ exampleG2OrientFinset (exampleG2EulerianRow k))) =
        exampleG2EulerianRow k := funext fun i => by
      cases h : exampleG2EulerianRow k i
      · rw [decide_eq_false_iff_not, mem_exampleG2OrientFinset_iff]; simp [i.2, h]
      · rw [decide_eq_true_eq, mem_exampleG2OrientFinset_iff]; simp [i.2, h]
    dsimp only; rw [hb]
    exact (show ∀ j : Fin 16, g2FindRow (exampleG2EulerianRow j) = j by decide) k
  right_inv := fun ⟨O, hEO⟩ => Subtype.ext (by
    obtain ⟨hO_or, _⟩ := (isEulerianOrientation_exampleG2_finset_iff O).mp hEO
    let b : Fin 8 → Bool := fun i => decide ((⟨i.1, by omega⟩ : Fin 16) ∈ O)
    have hOb : O = exampleG2OrientFinset b := by
      ext (d : Fin 16); rw [mem_exampleG2OrientFinset_iff]
      by_cases hd : d.1 < 8
      · simp [hd, b]
      · simp only [hd, ↓reduceDIte, b, decide_eq_false_iff_not]
        have hrev_d : exampleG2.rev (⟨d.1 - 8, by omega⟩ : Fin 16) = d := Fin.ext (by
          change (d.1 - 8 + 8) % 16 = d.1
          rw [show d.1 - 8 + 8 = d.1 by omega, Nat.mod_eq_of_lt d.2])
        have hor := hO_or ⟨d.1 - 8, by omega⟩; rw [hrev_d] at hor
        exact ⟨fun h hc => (hor.mp hc) h, fun h => by by_contra hnot; exact h (hor.mpr hnot)⟩
    have hbal := isEulerianOrientation_exampleG2OrientFinset_imp b (hOb ▸ hEO)
    have hb_vec : b = ![b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7] := by
      ext i; fin_cases i <;> rfl
    have hrow_b : exampleG2EulerianRow (g2FindRow b) = b := by
      rw [hb_vec] at hbal ⊢; exact g2Bal_findRow_vec (b 0) (b 1) (b 2) (b 3) _ _ _ _ hbal
    change exampleG2OrientFinset (exampleG2EulerianRow (g2FindRow b)) = O; rw [hrow_b, ← hOb])

/-- `exampleG2` has exactly `16` Eulerian orientations (line 600). -/
theorem card_eulerianOrientations_exampleG2 :
    Fintype.card {O : Finset exampleG2.E // IsEulerianOrientation exampleG2 (O : Set exampleG2.E)} =
      16 := by
  rw [← Fintype.card_congr exampleG2EulerianOrientationEquiv, Fintype.card_fin]

/-- Summing `ec(G₂, o')` over all 16 Eulerian orientations gives `ec(G₂) = 88` (line 625). -/
theorem ec_exampleG2 : ec exampleG2 = 88 := by
  have hsum := ec_eq_sum_ecDir exampleG2 (by simp); dsimp only at hsum
  have heq_sum : @Finset.sum _ _ _ (@Finset.univ _ (@Subtype.fintype _ _ (Classical.decPred _) _))
      (fun O : {O : Finset exampleG2.E // IsEulerianOrientation exampleG2 (O : Set exampleG2.E)} =>
        ecDir exampleG2 (O.1 : Set exampleG2.E)) =
      ∑ O : {O : Finset exampleG2.E // IsEulerianOrientation exampleG2 (O : Set exampleG2.E)},
        ecDir exampleG2 (O.1 : Set exampleG2.E) :=
    congrArg (fun inst : Fintype {O : Finset exampleG2.E //
        IsEulerianOrientation exampleG2 (O : Set exampleG2.E)} =>
      @Finset.sum _ _ _ (@Finset.univ _ inst) fun O => ecDir exampleG2 (O.1 : Set exampleG2.E))
      (Subsingleton.elim _ _)
  rw [hsum, heq_sum, ← Equiv.sum_comp exampleG2EulerianOrientationEquiv]
  simp_rw [show ∀ k : Fin 16, ecDir exampleG2
    ((exampleG2EulerianOrientationEquiv k).1 : Set exampleG2.E) =
      exampleG2ArborescenceTable k from ecDir_exampleG2_table]
  decide

/-- `exampleG2` admits Eulerian circuits. -/
theorem nonempty_eulerianCircuit_exampleG2 : Nonempty (EulerianCircuit exampleG2) := by
  by_contra hne
  have hec0 := (nonEulerian_ec_and_trace_coTree exampleG2 hne (by simp)
    hExampleG2Orientation exampleG2Tree).1
  rw [ec_exampleG2] at hec0; exact absurd hec0 (by decide)

/-! #### Direct Integer-Squaring Verification of the `32`-Term Trace Sums on `G₂` -/

/-- Index equivalence between `Fin 5` and the five co-tree darts `{e₂, e₄, e₅, e₆, e₇}` of `G₂`. -/
@[expose] def exampleG2CoEquiv : Fin 5 ≃ ↥(exampleG2Orientation \ exampleG2Tree.darts) :=
  let idx : Fin 5 → Fin 16 := ![2, 4, 5, 6, 7]
  { toFun := fun j => ⟨idx j, by
      rw [Set.mem_sdiff, mem_exampleG2Orientation_iff, mem_exampleG2Tree_darts_iff]
      fin_cases j <;> decide⟩
    invFun := fun e =>
      let v := Fin.val e.1
      if v == 2 then 0 else if v == 4 then 1 else if v == 5 then 2 else if v == 6 then 3 else 4
    left_inv := fun j => by fin_cases j <;> decide
    right_inv := fun ⟨d, hd⟩ => Subtype.ext ((by
      decide : ∀ x : Fin 16, x.1 < 8 ∧ ¬(x.1 % 8 = 0 ∨ x.1 % 8 = 1 ∨ x.1 % 8 = 3) →
        (![(2 : Fin 16), 4, 5, 6, 7]
          (if x.1 == 2 then 0 else if x.1 == 4 then 1 else if x.1 == 5 then 2
            else if x.1 == 6 then 3 else 4)) = x) d (by
      rwa [Set.mem_sdiff, mem_exampleG2Orientation_iff, mem_exampleG2Tree_darts_iff] at hd)) }

@[simp]
theorem exampleG2CoEquiv_val (j : Fin 5) :
    (exampleG2CoEquiv j).1 = (![(2 : Fin 16), 4, 5, 6, 7] : Fin 5 → Fin 16) j := by
  fin_cases j <;> rfl

/-- Lookup mapping oriented edge index `i : Fin 8` of `G₂` to its co-tree index in `Fin 5`. -/
@[expose] def exampleG2CoLookup (i : Fin 8) : Option (Fin 5) :=
  match i.1 with
  | 2 => some 0 | 4 => some 1 | 5 => some 2 | 6 => some 3 | 7 => some 4 | _ => none

/-- Equivalence between `Fin 32` bitmasks and co-tree coordinate assignments `Fin 5 → ZMod 2`. -/
@[expose] def exampleG2BitEquiv : Fin 32 ≃ (Fin 5 → ZMod 2) where
  toFun x j := if maskBit 32 5 x j then 1 else 0
  invFun f := ⟨(f 0).val + 2 * (f 1).val + 4 * (f 2).val + 8 * (f 3).val + 16 * (f 4).val, by
    have := (f 0).val_lt; have := (f 1).val_lt; have := (f 2).val_lt
    have := (f 3).val_lt; have := (f 4).val_lt; omega⟩
  left_inv := by decide
  right_inv := by decide

/-- Integer twisted edge adjacency matrix of `exampleG2` for co-tree bitmask `x : Fin 32`. -/
abbrev exampleG2CoTreeIntEdge (x : Fin 32) : Matrix (Fin 16) (Fin 16) ℤ :=
  finSerreIntEdge 4 8 16 rfl (Nat.succ_pos 7) exampleG2Src exampleG2CoLookup x

/-- Integer twisted vertex adjacency matrix of `exampleG2` for co-tree bitmask `x : Fin 32`. -/
abbrev exampleG2CoTreeIntVert (x : Fin 32) : Matrix (Fin 4) (Fin 4) ℤ :=
  finSerreIntVert 4 8 16 rfl (Nat.succ_pos 7) exampleG2Src exampleG2CoLookup x

/-- Pointwise sign and trace identities on `exampleG2` for each co-tree bitmask `x : Fin 32`. -/
theorem exampleG2_coTree_trace_pointwise (l : ℕ) (x : Fin 32) :
    (-1 : ℂ) ^ (sigmaZModTwo exampleG2
        (coTreeBitChain hExampleG2Orientation exampleG2Tree exampleG2CoEquiv
          exampleG2BitEquiv x).1).val = (maskPopSign 32 5 x : ℂ) ∧
      ((twistedEdgeAdjZModTwo exampleG2
        (coTreeBitChain hExampleG2Orientation exampleG2Tree exampleG2CoEquiv
          exampleG2BitEquiv x).1) ^ l).trace = ((exampleG2CoTreeIntEdge x ^ l).trace : ℂ) ∧
      ((twistedVertexAdjZModTwo exampleG2
        (coTreeBitChain hExampleG2Orientation exampleG2Tree exampleG2CoEquiv
          exampleG2BitEquiv x).1) ^ l).trace = ((exampleG2CoTreeIntVert x ^ l).trace : ℂ) :=
  zmodTwo_coTree_trace_pointwise 4 8 16 rfl (Nat.succ_pos 7) exampleG2Src
    exampleG2Orientation hExampleG2Orientation mem_exampleG2Orientation_iff exampleG2Tree
    exampleG2CoEquiv exampleG2CoLookup (by intro i j; fin_cases i <;> fin_cases j <;> decide)
    exampleG2BitEquiv (fun _ _ => rfl) (by decide) l x

/-- Table of `Tr(W_{1,γ}^8)` for the 16 masks `0..15` in `S₁ = M_2({e₂,e₄,e₅,e₆})` (Section
6.1, `E:red_anti`). -/
@[expose] def exampleG2CoTreeEdgeTraceTable : Fin 16 → ℤ :=
  ![6800, -112, -624, 144, -112, 400, 144, -624, -112, 400, 144, -624, 144, -112, -624, 144]

/-- Table of `Tr(A_γ^8)` for the 16 masks `0..15` in `S₁ = M_2({e₂,e₄,e₅,e₆})` (Section 6.1,
`E:red_anti`). -/
@[expose] def exampleG2CoTreeVertTraceTable : Fin 16 → ℤ :=
  ![66048, 12288, 20032, 6208, 12288, 512, 6208, 64, 12288, 512, 6208, 64, 8704, 12288, 20032,
    6208]

private def g2TermE (x : Fin 32) : ℤ :=
  maskPopSign 32 5 x * matTracePow8List (toListMat (exampleG2CoTreeIntEdge x))

private def g2TermV (x : Fin 32) : ℤ :=
  maskPopSign 32 5 x * matTracePow8List (toListMat (exampleG2CoTreeIntVert x))

private theorem g2_edge_table_c0 : ∀ r : Fin 4,
    matTracePow8List (toListMat (exampleG2CoTreeIntEdge ⟨4 * 0 + r.1, by omega⟩)) =
      exampleG2CoTreeEdgeTraceTable ⟨4 * 0 + r.1, by omega⟩ := by decide

private theorem g2_edge_table_c1 : ∀ r : Fin 4,
    matTracePow8List (toListMat (exampleG2CoTreeIntEdge ⟨4 * 1 + r.1, by omega⟩)) =
      exampleG2CoTreeEdgeTraceTable ⟨4 * 1 + r.1, by omega⟩ := by decide

private theorem g2_edge_table_c2 : ∀ r : Fin 4,
    matTracePow8List (toListMat (exampleG2CoTreeIntEdge ⟨4 * 2 + r.1, by omega⟩)) =
      exampleG2CoTreeEdgeTraceTable ⟨4 * 2 + r.1, by omega⟩ := by decide

private theorem g2_edge_table_c3 : ∀ r : Fin 4,
    matTracePow8List (toListMat (exampleG2CoTreeIntEdge ⟨4 * 3 + r.1, by omega⟩)) =
      exampleG2CoTreeEdgeTraceTable ⟨4 * 3 + r.1, by omega⟩ := by decide

private theorem g2_edge_table_c (k : Fin 4) : ∀ r : Fin 4,
    matTracePow8List (toListMat (exampleG2CoTreeIntEdge ⟨4 * k.1 + r.1, by omega⟩)) =
      exampleG2CoTreeEdgeTraceTable ⟨4 * k.1 + r.1, by omega⟩ := by
  fin_cases k
  · exact g2_edge_table_c0
  · exact g2_edge_table_c1
  · exact g2_edge_table_c2
  · exact g2_edge_table_c3

/-- Exact integer traces `Tr(W_{1,γ}^8)` for the 16 bitmasks `x : Fin 16` in `S₁`. -/
theorem exampleG2CoTreeEdgeTrace_eq (x : Fin 16) :
    ((exampleG2CoTreeIntEdge ⟨x.1, by omega⟩) ^ 8).trace = exampleG2CoTreeEdgeTraceTable x := by
  rw [trace_pow8_eq_matTracePow8List]
  have h := g2_edge_table_c ⟨x.1 / 4, by omega⟩ ⟨x.1 % 4, Nat.mod_lt _ (by decide)⟩
  simpa [show 4 * (x.1 / 4) + x.1 % 4 = x.1 by omega] using h

/-- Exact integer traces `Tr(A_γ^8)` for the 16 bitmasks `x : Fin 16` in `S₁`. -/
theorem exampleG2CoTreeVertTrace_eq (x : Fin 16) :
    ((exampleG2CoTreeIntVert ⟨x.1, by omega⟩) ^ 8).trace = exampleG2CoTreeVertTraceTable x := by
  rw [trace_pow8_eq_matTracePow8List]; revert x; decide

private theorem g2_sumE_2a : (∑ r : Fin 4, g2TermE ⟨4 * 0 + r.1 + 16, by omega⟩) = 1024 := by
  rw [Fin.sum_univ_four]; decide

private theorem g2_sumE_2b : (∑ r : Fin 4, g2TermE ⟨4 * 1 + r.1 + 16, by omega⟩) = 1280 := by
  rw [Fin.sum_univ_four]; decide

private theorem g2_sumE_3a : (∑ r : Fin 4, g2TermE ⟨4 * 2 + r.1 + 16, by omega⟩) = 1280 := by
  rw [Fin.sum_univ_four]; decide

private theorem g2_sumE_3b : (∑ r : Fin 4, g2TermE ⟨4 * 3 + r.1 + 16, by omega⟩) = 7680 := by
  rw [Fin.sum_univ_four]; decide

private theorem g2_sumE_c (k : Fin 4) :
    (∑ r : Fin 4, g2TermE ⟨4 * k.1 + r.1 + 16, by omega⟩) =
      (![1024, 1280, 1280, 7680] : Fin 4 → ℤ) k := by
  fin_cases k
  · exact g2_sumE_2a
  · exact g2_sumE_2b
  · exact g2_sumE_3a
  · exact g2_sumE_3b

private theorem g2_sumV_0 : (∑ r : Fin 8, g2TermV ⟨8 * 0 + r.1, by omega⟩) = 34304 := by
  rw [Fin.sum_univ_eight]; decide

private theorem g2_sumV_1 : (∑ r : Fin 8, g2TermV ⟨8 * 1 + r.1, by omega⟩) = -23040 := by
  rw [Fin.sum_univ_eight]; decide

private theorem g2_sumV_2 : (∑ r : Fin 8, g2TermV ⟨8 * 2 + r.1, by omega⟩) = -23040 := by
  rw [Fin.sum_univ_eight]; decide

private theorem g2_sumV_3 : (∑ r : Fin 8, g2TermV ⟨8 * 3 + r.1, by omega⟩) = 34304 := by
  rw [Fin.sum_univ_eight]; decide

private theorem g2_sumV_c (k : Fin 4) :
    (∑ r : Fin 8, g2TermV ⟨8 * k.1 + r.1, by omega⟩) =
      (![34304, -23040, -23040, 34304] : Fin 4 → ℤ) k := by
  fin_cases k
  · exact g2_sumV_0
  · exact g2_sumV_1
  · exact g2_sumV_2
  · exact g2_sumV_3

private theorem sum_fin32_chunks (f : Fin 32 → ℤ) :
    (∑ x : Fin 32, f x) = ∑ k : Fin 4, ∑ r : Fin 8, f ⟨8 * k.1 + r.1, by omega⟩ := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; abel

private theorem sum_fin32_chunks4 (f : Fin 32 → ℤ) :
    (∑ x : Fin 32, f x) =
      (∑ k : Fin 4, ∑ r : Fin 4, f ⟨4 * k.1 + r.1, by omega⟩) +
      (∑ k : Fin 4, ∑ r : Fin 4, f ⟨4 * k.1 + r.1 + 16, by omega⟩) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; abel

/-- Direct evaluation via integer matrix squarings (`((M^2)^2)^2`) of both `32`-term co-tree trace
sums in Theorem `T:main` (`ec_trace_formula`) and of `N_{2, E^c(T)}(𝟙_T, 8) / 8 = 88` and
`N~_{2, E^c(T)}(𝟙_T, 8) / 8 = 88` on `exampleG2` (lines 627–628). -/
theorem exampleG2_undirected_trace_and_counts :
    let F := exampleG2Orientation \ exampleG2Tree.darts
    let αT := allOnesOTChain exampleG2 hExampleG2Orientation exampleG2Tree (ZMod 2)
    1 / ((8 : ℂ) * (2 : ℂ) ^ 5) *
        (∑ γ : edgeSubmodChain exampleG2 (coTreeEdges exampleG2 exampleG2Tree),
          (-1 : ℂ) ^ (sigmaZModTwo exampleG2 γ.1).val *
            ((twistedEdgeAdjZModTwo exampleG2 γ.1) ^ 8).trace) = 88 ∧
    1 / ((8 : ℂ) * (2 : ℂ) ^ 5) *
        (∑ γ : edgeSubmodChain exampleG2 (coTreeEdges exampleG2 exampleG2Tree),
          (-1 : ℂ) ^ (sigmaZModTwo exampleG2 γ.1).val *
            ((twistedVertexAdjZModTwo exampleG2 γ.1) ^ 8).trace) = 88 ∧
    (circuitCount exampleG2 2 hExampleG2Orientation F αT 8 : ℚ) / 8 = 88 ∧
    (closedWalkCount exampleG2 2 hExampleG2Orientation F αT 8 : ℚ) / 8 = 88 := by
  intro F αT
  let chainEq := coTreeBitChain hExampleG2Orientation exampleG2Tree exampleG2CoEquiv
    exampleG2BitEquiv
  have hpt := exampleG2_coTree_trace_pointwise 8
  have hsumE1 : (∑ k : Fin 4, ∑ r : Fin 4, g2TermE ⟨4 * k.1 + r.1, by omega⟩) = 11264 := by
    simp only [g2TermE, g2_edge_table_c]
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
      Fin.sum_univ_four]; decide
  have hsumE2 : (∑ k : Fin 4, ∑ r : Fin 4, g2TermE ⟨4 * k.1 + r.1 + 16, by omega⟩) = 11264 := by
    simp_rw [g2_sumE_c]; rw [Fin.sum_univ_four]; decide
  have hsumE : (∑ γ : edgeSubmodChain exampleG2 (coTreeEdges exampleG2 exampleG2Tree),
      (-1 : ℂ) ^ (sigmaZModTwo exampleG2 γ.1).val *
        ((twistedEdgeAdjZModTwo exampleG2 γ.1) ^ 8).trace) = (22528 : ℂ) := by
    rw [← Equiv.sum_comp chainEq]; dsimp only [chainEq]
    simp_rw [fun x => (hpt x).1, fun x => (hpt x).2.1, trace_pow8_eq_matTracePow8List,
      ← Int.cast_mul, ← Int.cast_sum]
    change ((∑ x : Fin 32, g2TermE x : ℤ) : ℂ) = _
    rw [sum_fin32_chunks4, hsumE1, hsumE2]; norm_num
  have hsumV : (∑ γ : edgeSubmodChain exampleG2 (coTreeEdges exampleG2 exampleG2Tree),
      (-1 : ℂ) ^ (sigmaZModTwo exampleG2 γ.1).val *
        ((twistedVertexAdjZModTwo exampleG2 γ.1) ^ 8).trace) = (22528 : ℂ) := by
    rw [← Equiv.sum_comp chainEq]; dsimp only [chainEq]
    simp_rw [fun x => (hpt x).1, fun x => (hpt x).2.2, trace_pow8_eq_matTracePow8List,
      ← Int.cast_mul, ← Int.cast_sum]
    change ((∑ x : Fin 32, g2TermV x : ℤ) : ℂ) = _
    rw [sum_fin32_chunks]; simp_rw [g2_sumV_c]; rw [Fin.sum_univ_four]; norm_num
  have h13 : Nonempty (EulerianCircuit exampleG2) ↔
      allOnes exampleG2 ∈ Homology₁ exampleG2 (ZMod 2) :=
    (tfae_eulerian exampleG2 exampleG2_connected hExampleG2Orientation).out 1 3
  have hall : allOnes exampleG2 ∈ Homology₁ exampleG2 (ZMod 2) :=
    h13.mp nonempty_eulerianCircuit_exampleG2
  have hαT_eq : αT =
      chainRestrict exampleG2 hExampleG2Orientation (ZMod 2) F (allOnes exampleG2) := by
    rw [show αT = _ from allOnesOTChain_def _ _ _ _, allOnesO_zmodTwo_eq_allOnes]
  have hm : 1 ≤ Fintype.card exampleG2.Edge := by simp
  have hc_full := mul_ec_eq_circuitCountFull exampleG2 hm
  rw [card_exampleG2_edge, ec_exampleG2] at hc_full
  have hc_eq : circuitCount exampleG2 2 hExampleG2Orientation F αT 8 = 704 := by
    rw [hαT_eq, circuitCount_coTree_eq exampleG2 2 hExampleG2Orientation exampleG2Tree hall 8,
      ← hc_full]
  have hw_full := mul_ec_eq_closedWalkCountFull exampleG2 hm
  rw [card_exampleG2_edge, ec_exampleG2] at hw_full
  have hw_eq : closedWalkCount exampleG2 2 hExampleG2Orientation F αT 8 = 704 := by
    rw [hαT_eq, closedWalkCount_coTree_eq exampleG2 2 hExampleG2Orientation exampleG2Tree hall 8,
      ← hw_full]
  exact ⟨by rw [hsumE]; norm_num, by rw [hsumV]; norm_num,
    by rw [hc_eq]; norm_num, by rw [hw_eq]; norm_num⟩

end Papers.arxiv_2502_02915
