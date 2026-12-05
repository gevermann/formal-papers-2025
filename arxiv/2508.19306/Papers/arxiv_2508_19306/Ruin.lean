module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeroen Gardeyn, Tony Wauters, "A
   goal-driven ruin and recreate heuristic for the 2D variable-sized bin packing problem with
   guillotine constraints", arXiv:2508.19306, https://arxiv.org/abs/2508.19306, DOI:
   https://doi.org/10.1016/j.ejor.2021.11.031. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2508_19306.Tree
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ruin Phase: Node Removal, Leftover Merging, and Algorithm 1

Formalization of Section 4.2 and Algorithm 1 (`alg:ruin`, `main.tex:248-312`) of
`arXiv:2508.19306`: the uniform removal count distribution on `{1, ..., 2μ - 1}`, recursive node
removal with adjacent-leftover coalescing on cutting-pattern trees, and the well-founded ruin
loop.

## Main definitions

* `ruinCountSupport`, `ruinCountPMF`: Uniform distribution on `{1, ..., 2μ - 1}` for `μ ≥ 1`
  using `Cslib.Probability.PMF.uniformOfFinset` (`main.tex:285, 306`).
* `NodePath`, `PatternNode.isRemovablePath`, `PatternNode.mergeAdjacentLeftovers`,
  `PatternNode.removeAt`: Path addressing of item/structure nodes (excluding leftover leaves),
  adjacent leftover expansion, and subtree removal (`main.tex:250-264, 288-296`).
* `ruinRemoveStep`, `RuinOracle`, `ruinLoop`: Single removal transition and full Algorithm 1 loop
  (`main.tex:283-300`).

## Main results

* `ruinCountPMF_expectation`: For every `μ ≥ 1`, the uniform distribution on `{1, ..., 2μ - 1}`
  has exact expectation `μ` (`main.tex:306`).
* `ruinCountSupport_zero`: When `μ = 0` (as invoked at `main.tex:535`), the interval
  `{1, ..., 2μ - 1}` is empty.
* `PatternNode.removeAt_valid`, `PatternNode.removeAt_items_perm`,
  `PatternNode.removeAt_removableCount_lt`, `PatternNode.removeAt_leftover_area`:
  Node removal preserves cutting-pattern validity and bin dimensions, conserves all items,
  strictly decreases the removable-node count, and expands leftover area by the removed item area.
* `ruinLoop_validFor`, `ruinLoop_totalBinArea_lt`, `ruinLoop_strict_drop_when_ge`:
  Algorithm 1 always terminates, preserves solution validity, and lowers total bin area strictly
  below any positive limit `A_lim`.
-/

public section

namespace Papers.arxiv_2508_19306

/-! ### Uniform removal count distribution (`main.tex:285, 306`) -/

/-- Support `{1, ..., 2μ - 1}` of the randomized node-removal count in Algorithm 1 line 3
(`main.tex:285`). -/
@[expose] public def ruinCountSupport (μ : ℕ) : Finset ℕ :=
  Finset.Icc 1 (2 * μ - 1)

public theorem ruinCountSupport_nonempty {μ : ℕ} (hμ : 1 ≤ μ) :
    (ruinCountSupport μ).Nonempty :=
  ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩

/-- When `μ = 0` (cf. Algorithm 3 line 17, `main.tex:535`), `{1, ..., 2μ - 1}` is empty. -/
public theorem ruinCountSupport_zero : ruinCountSupport 0 = ∅ := by
  simp [ruinCountSupport]

/-- Uniform probability mass function on `{1, ..., 2μ - 1}` for `μ ≥ 1` (`main.tex:285, 306`),
built on `Cslib.Probability.PMF.uniformOfFinset`. -/
@[expose] public noncomputable def ruinCountPMF (μ : ℕ) (hμ : 1 ≤ μ) : PMF ℕ :=
  Cslib.Probability.PMF.uniformOfFinset (ruinCountSupport μ) (ruinCountSupport_nonempty hμ)

private lemma sum_Icc_one_real (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    push_cast
    ring

/-- The uniform removal count on `{1, ..., 2μ - 1}` averages out to `μ` (`main.tex:306`). -/
public theorem ruinCountPMF_expectation (μ : ℕ) (hμ : 1 ≤ μ) :
    (∑' k : ℕ, ((ruinCountPMF μ hμ) k).toReal * (k : ℝ)) = (μ : ℝ) := by
  unfold ruinCountPMF
  rw [Cslib.Probability.PMF.tsum_uniformOfFinset_toReal_mul]
  rw [Finset.expect_eq_sum_div_card]
  have hcard : (ruinCountSupport μ).card = 2 * μ - 1 := by
    simp only [ruinCountSupport, Nat.card_Icc]
    omega
  rw [hcard, ruinCountSupport, sum_Icc_one_real]
  have hne : ((2 * μ - 1 : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < 2 * μ - 1 := by omega
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hcast : ((2 * μ - 1 : ℕ) : ℝ) + 1 = 2 * (μ : ℝ) := by
    have h1 : 1 ≤ 2 * μ := by omega
    rw [Nat.cast_sub h1]
    push_cast
    ring
  rw [hcast]
  field_simp [hne]

/-! ### Tree paths, adjacent leftover coalescing, and node removal (`main.tex:250-264`) -/

/-- Index path addressing a node inside a rooted cutting-pattern tree (`[]` is the root). -/
public abbrev NodePath := List ℕ

namespace PatternNode

/-- Whether `path` addresses a valid item or structure node in `n`.
Leftover leaves are explicitly ineligible (`main.tex:250`). -/
@[expose] public def isRemovablePath : NodePath → PatternNode → Bool
  | [], .item _ _ => true
  | [], .leftover _ => false
  | [], .cut _ _ _ => true
  | _ :: _, .item _ _ => false
  | _ :: _, .leftover _ => false
  | idx :: rest, .cut _ _ cs =>
      match cs[idx]? with
      | some c => isRemovablePath rest c
      | none => false

/-- Every non-empty cutting-pattern tree has at least one removable node (its root `[]`). -/
public theorem isRemovablePath_nil_of_items_ne_nil {n : PatternNode} (h : n.items ≠ []) :
    n.isRemovablePath [] = true := by
  cases n with
  | item _ _ => rfl
  | leftover _ => exact absurd rfl h
  | cut _ _ _ => rfl

/-- Every node with a removable path has strictly positive `removableCount`. -/
public theorem removableCount_pos_of_isRemovablePath {path : NodePath} {n : PatternNode}
    (h : n.isRemovablePath path = true) : 0 < n.removableCount := by
  cases n with
  | item _ _ => simp
  | leftover _ =>
    cases path <;> simp [isRemovablePath] at h
  | cut _ _ _ => simp

/-- Merge two adjacent leftover rectangles along `ori` (`main.tex:261`):
under a vertical cut they stand side-by-side (widths add, heights match);
under a horizontal cut they stack bottom-to-top (heights add, widths match). -/
@[expose] public def mergeLeftoverRect (ori : CutOrientation) (r₁ r₂ : Rect) : Rect :=
  match ori with
  | .vertical => ⟨r₁.width + r₂.width, r₁.height, add_pos r₁.width_pos r₂.width_pos, r₁.height_pos⟩
  | .horizontal =>
      ⟨r₁.width, r₁.height + r₂.height, r₁.width_pos, add_pos r₁.height_pos r₂.height_pos⟩

/-- Coalesce adjacent leftover siblings inside a structure node (`main.tex:261`). -/
@[expose] public def mergeAdjacentLeftovers (ori : CutOrientation) :
    List PatternNode → List PatternNode
  | [] => []
  | [a] => [a]
  | a :: b :: rest =>
      match a, mergeAdjacentLeftovers ori (b :: rest) with
      | .leftover r₁, .leftover r₂ :: tail => .leftover (mergeLeftoverRect ori r₁ r₂) :: tail
      | a, merged => a :: merged

/-- Normalize a cut node after modifying its children: coalesce adjacent leftovers and collapse
an all-leftover child list into a single leftover leaf filling `r` (`main.tex:261`). -/
@[expose] public def normalizeCut (ori : CutOrientation) (r : Rect)
    (cs : List PatternNode) : PatternNode :=
  match mergeAdjacentLeftovers ori cs with
  | [.leftover _] => .leftover r
  | merged => .cut ori r merged

private lemma mergeAdjacentLeftovers_ne_nil (ori : CutOrientation) :
    ∀ {cs : List PatternNode}, cs ≠ [] → mergeAdjacentLeftovers ori cs ≠ []
  | [], h => absurd rfl h
  | [_], _ => List.cons_ne_nil _ _
  | a :: b :: rest, _ => by
    simp only [mergeAdjacentLeftovers]
    cases a with
    | item _ _ => exact List.cons_ne_nil _ _
    | cut _ _ _ => exact List.cons_ne_nil _ _
    | leftover _ =>
      cases mergeAdjacentLeftovers ori (b :: rest) with
      | nil => exact List.cons_ne_nil _ _
      | cons head tail =>
        cases head <;> exact List.cons_ne_nil _ _

private lemma mergeAdjacentLeftovers_validList (rotMode : RotationMode)
    (eo : Option CutOrientation) (ori : CutOrientation) :
    ∀ {cs : List PatternNode},
      ValidList rotMode eo cs → ValidList rotMode eo (mergeAdjacentLeftovers ori cs)
  | [], _ => trivial
  | [a], h => h
  | a :: b :: rest, ⟨ha, hrest⟩ => by
    have ih := mergeAdjacentLeftovers_validList rotMode eo ori hrest
    simp only [mergeAdjacentLeftovers]
    cases a with
    | item r rot => exact ⟨ha, ih⟩
    | cut o r ls => exact ⟨ha, ih⟩
    | leftover r₁ =>
      cases hm : mergeAdjacentLeftovers ori (b :: rest) with
      | nil => exact ⟨ha, by simp [ValidList]⟩
      | cons head tail =>
        rw [hm] at ih
        cases head with
        | item r rot => exact ⟨ha, ih⟩
        | cut o r ls => exact ⟨ha, ih⟩
        | leftover r₂ => exact ⟨trivial, ih.2⟩

private lemma mergeAdjacentLeftovers_dimsMatch_vertical (H : ℝ) :
    ∀ {cs : List PatternNode},
      (∀ c ∈ cs, c.height = H) →
      ((mergeAdjacentLeftovers .vertical cs).map PatternNode.width).sum =
        (cs.map PatternNode.width).sum ∧
      (∀ c ∈ mergeAdjacentLeftovers .vertical cs, c.height = H)
  | [], _ => ⟨rfl, fun _ h ↦ by simp [mergeAdjacentLeftovers] at h⟩
  | [a], hh => ⟨rfl, hh⟩
  | a :: b :: rest, hh => by
    have haH : a.height = H := hh a (List.mem_cons_self ..)
    have ih := mergeAdjacentLeftovers_dimsMatch_vertical H
      (fun x hx ↦ hh x (List.mem_cons_of_mem _ hx))
    simp only [mergeAdjacentLeftovers]
    cases a with
    | item r rot =>
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, ih.1]
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact haH
        · exact ih.2 c hmem
    | cut o r ls =>
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, ih.1]
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact haH
        · exact ih.2 c hmem
    | leftover r₁ =>
      cases hm : mergeAdjacentLeftovers .vertical (b :: rest) with
      | nil =>
        exfalso
        exact mergeAdjacentLeftovers_ne_nil .vertical (List.cons_ne_nil _ _) hm
      | cons head tail =>
        rw [hm] at ih
        cases head with
        | item r rot =>
          refine ⟨?_, ?_⟩
          · simp only [List.map_cons, List.sum_cons] at ih ⊢
            linarith [ih.1]
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hmem
            · exact haH
            · exact ih.2 c hmem
        | cut o r ls =>
          refine ⟨?_, ?_⟩
          · simp only [List.map_cons, List.sum_cons] at ih ⊢
            linarith [ih.1]
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hmem
            · exact haH
            · exact ih.2 c hmem
        | leftover r₂ =>
          refine ⟨?_, ?_⟩
          · simp only [List.map_cons, List.sum_cons] at ih ⊢
            have hw : (PatternNode.leftover (mergeLeftoverRect .vertical r₁ r₂)).width =
                (PatternNode.leftover r₁).width + (PatternNode.leftover r₂).width := rfl
            rw [hw]
            linarith [ih.1]
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hmem
            · exact haH
            · exact ih.2 c (List.mem_cons_of_mem _ hmem)

private lemma mergeAdjacentLeftovers_dimsMatch_horizontal (W : ℝ) :
    ∀ {cs : List PatternNode},
      (∀ c ∈ cs, c.width = W) →
      ((mergeAdjacentLeftovers .horizontal cs).map PatternNode.height).sum =
        (cs.map PatternNode.height).sum ∧
      (∀ c ∈ mergeAdjacentLeftovers .horizontal cs, c.width = W)
  | [], _ => ⟨rfl, fun _ h ↦ by simp [mergeAdjacentLeftovers] at h⟩
  | [a], hw => ⟨rfl, hw⟩
  | a :: b :: rest, hw => by
    have haW : a.width = W := hw a (List.mem_cons_self ..)
    have ih := mergeAdjacentLeftovers_dimsMatch_horizontal W
      (fun x hx ↦ hw x (List.mem_cons_of_mem _ hx))
    simp only [mergeAdjacentLeftovers]
    cases a with
    | item r rot =>
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, ih.1]
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact haW
        · exact ih.2 c hmem
    | cut o r ls =>
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, ih.1]
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact haW
        · exact ih.2 c hmem
    | leftover r₁ =>
      cases hm : mergeAdjacentLeftovers .horizontal (b :: rest) with
      | nil =>
        exfalso
        exact mergeAdjacentLeftovers_ne_nil .horizontal (List.cons_ne_nil _ _) hm
      | cons head tail =>
        rw [hm] at ih
        cases head with
        | item r rot =>
          refine ⟨?_, ?_⟩
          · simp only [List.map_cons, List.sum_cons] at ih ⊢
            linarith [ih.1]
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hmem
            · exact haW
            · exact ih.2 c hmem
        | cut o r ls =>
          refine ⟨?_, ?_⟩
          · simp only [List.map_cons, List.sum_cons] at ih ⊢
            linarith [ih.1]
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hmem
            · exact haW
            · exact ih.2 c hmem
        | leftover r₂ =>
          refine ⟨?_, ?_⟩
          · simp only [List.map_cons, List.sum_cons] at ih ⊢
            have hh : (PatternNode.leftover (mergeLeftoverRect .horizontal r₁ r₂)).height =
                (PatternNode.leftover r₁).height + (PatternNode.leftover r₂).height := rfl
            rw [hh]
            linarith [ih.1]
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hmem
            · exact haW
            · exact ih.2 c (List.mem_cons_of_mem _ hmem)

private lemma mergeAdjacentLeftovers_items (ori : CutOrientation) :
    ∀ cs : List PatternNode,
      (mergeAdjacentLeftovers ori cs).flatMap PatternNode.items = cs.flatMap PatternNode.items
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := mergeAdjacentLeftovers_items ori (b :: rest)
    simp only [mergeAdjacentLeftovers]
    cases a with
    | item r rot => simp [List.flatMap_cons, ih]
    | cut o r ls => simp [List.flatMap_cons, ih]
    | leftover r₁ =>
      cases hm : mergeAdjacentLeftovers ori (b :: rest) with
      | nil =>
        exfalso
        exact mergeAdjacentLeftovers_ne_nil ori (List.cons_ne_nil _ _) hm
      | cons head tail =>
        rw [hm] at ih
        cases head with
        | item r rot => simp [List.flatMap_cons, ih]
        | cut o r ls => simp [List.flatMap_cons, ih]
        | leftover r₂ =>
          simp only [List.flatMap_cons, items_leftover, List.nil_append] at ih ⊢
          exact ih

private lemma mergeAdjacentLeftovers_removableCount (ori : CutOrientation) :
    ∀ cs : List PatternNode,
      ((mergeAdjacentLeftovers ori cs).map PatternNode.removableCount).sum =
        (cs.map PatternNode.removableCount).sum
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := mergeAdjacentLeftovers_removableCount ori (b :: rest)
    simp only [mergeAdjacentLeftovers]
    cases a with
    | item r rot => simp [List.map_cons, List.sum_cons, ih]
    | cut o r ls => simp [List.map_cons, List.sum_cons, ih]
    | leftover r₁ =>
      cases hm : mergeAdjacentLeftovers ori (b :: rest) with
      | nil =>
        exfalso
        exact mergeAdjacentLeftovers_ne_nil ori (List.cons_ne_nil _ _) hm
      | cons head tail =>
        rw [hm] at ih
        cases head with
        | item r rot =>
          simp only [List.map_cons, List.sum_cons, removableCount_leftover, zero_add] at ih ⊢
          exact ih
        | cut o r ls =>
          simp only [List.map_cons, List.sum_cons, removableCount_leftover, zero_add] at ih ⊢
          exact ih
        | leftover r₂ =>
          simp only [List.map_cons, List.sum_cons, removableCount_leftover, zero_add] at ih ⊢
          exact ih

private lemma normalizeCut_rect (ori : CutOrientation) (r : Rect) (cs : List PatternNode) :
    (normalizeCut ori r cs).rect = r := by
  unfold normalizeCut
  split <;> rfl

private lemma normalizeCut_items (ori : CutOrientation) (r : Rect) (cs : List PatternNode) :
    (normalizeCut ori r cs).items = cs.flatMap PatternNode.items := by
  unfold normalizeCut
  have hm := mergeAdjacentLeftovers_items ori cs
  split
  · rename_i r' h
    rw [h] at hm
    simpa using hm
  · simpa using hm

private lemma normalizeCut_removableCount_le (ori : CutOrientation) (r : Rect)
    (cs : List PatternNode) :
    (normalizeCut ori r cs).removableCount ≤ 1 + (cs.map PatternNode.removableCount).sum := by
  unfold normalizeCut
  have hm := mergeAdjacentLeftovers_removableCount ori cs
  split
  · simp
  · rw [removableCount_cut, hm]

private lemma normalizeCut_valid {rotMode : RotationMode} {eo : Option CutOrientation}
    {ori : CutOrientation} {r : Rect} {cs : List PatternNode}
    (hori : ∀ o, eo = some o → ori = o)
    (hne : cs ≠ [])
    (hch : ValidList rotMode (some ori.flip) cs)
    (hdims : DimsMatch ori r cs) :
    (normalizeCut ori r cs).Valid rotMode eo := by
  unfold normalizeCut
  have hne' := mergeAdjacentLeftovers_ne_nil ori hne
  have hch' := mergeAdjacentLeftovers_validList rotMode (some ori.flip) ori hch
  have hdims' : DimsMatch ori r (mergeAdjacentLeftovers ori cs) := by
    cases ori with
    | vertical =>
      have hv := mergeAdjacentLeftovers_dimsMatch_vertical r.height hdims.2
      exact ⟨hv.1.trans hdims.1, hv.2⟩
    | horizontal =>
      have hh := mergeAdjacentLeftovers_dimsMatch_horizontal r.width hdims.2
      exact ⟨hh.1.trans hdims.1, hh.2⟩
  split
  · trivial
  · exact ⟨hori, hne', hch', hdims'⟩

mutual
  /-- Remove the node addressed by `path` from cutting-pattern tree `n`, returning the updated
  tree (with adjacent leftovers merged) and the list of items removed (`main.tex:290, 295`). -/
  @[expose] public def removeAt : NodePath → PatternNode → PatternNode × List Rect
    | [], n => (.leftover n.rect, n.items)
    | _ :: _, .item r rot => (.item r rot, [])
    | _ :: _, .leftover r => (.leftover r, [])
    | idx :: rest, .cut ori r cs =>
        let (cs', removed) := removeAtList idx rest cs
        (normalizeCut ori r cs', removed)

  /-- Helper applying `removeAt rest` to child `idx` of a child list `cs`. -/
  @[expose] public def removeAtList :
      ℕ → NodePath → List PatternNode → List PatternNode × List Rect
    | _, _, [] => ([], [])
    | 0, rest, c :: cs =>
        let (c', removed) := removeAt rest c
        (c' :: cs, removed)
    | idx + 1, rest, c :: cs =>
        let (cs', removed) := removeAtList idx rest cs
        (c :: cs', removed)
end

/-- Removing the root node replaces the entire cutting pattern by a single leftover filling the
bin and extracts every item in the tree (`main.tex:261`, Figure 5 example 3). -/
@[simp] public theorem removeAt_nil (n : PatternNode) :
    n.removeAt [] = (.leftover n.rect, n.items) := by
  cases n <;> rfl

private lemma removeAt_rect_and_list :
    (∀ (n : PatternNode) (path : NodePath), (n.removeAt path).1.rect = n.rect) ∧
    (∀ (cs : List PatternNode) (idx : ℕ) (rest : NodePath),
      (removeAtList idx rest cs).1.map PatternNode.rect = cs.map PatternNode.rect) := by
  refine ⟨?_, ?_⟩
  · intro n path
    exact PatternNode.rec
      (motive_1 := fun t ↦ ∀ p, (t.removeAt p).1.rect = t.rect)
      (motive_2 := fun ls ↦ ∀ idx p,
        (removeAtList idx p ls).1.map PatternNode.rect = ls.map PatternNode.rect)
      (fun r rot p ↦ by cases p <;> rfl)
      (fun r p ↦ by cases p <;> rfl)
      (fun ori r cs _ p ↦ by
        cases p with
        | nil => rfl
        | cons idx rest => exact normalizeCut_rect ori r _)
      (fun idx p ↦ by cases idx <;> rfl)
      (fun c cs ihc ihcs idx p ↦ by
        cases idx with
        | zero => simp [removeAtList, ihc p]
        | succ k => simp [removeAtList, ihcs k p])
      n path
  · intro cs
    induction cs with
    | nil => intro idx p; cases idx <;> rfl
    | cons c rest ih =>
      intro idx p
      cases idx with
      | zero =>
        have hc : (c.removeAt p).1.rect = c.rect :=
          PatternNode.rec
            (motive_1 := fun t ↦ ∀ q, (t.removeAt q).1.rect = t.rect)
            (motive_2 := fun ls ↦ True)
            (fun _ _ q ↦ by cases q <;> rfl)
            (fun _ q ↦ by cases q <;> rfl)
            (fun ori r _ _ q ↦ by
              cases q with
              | nil => rfl
              | cons _ _ => exact normalizeCut_rect ori r _)
            trivial (fun _ _ _ _ ↦ trivial) c p
        simp [removeAtList, hc]
      | succ k => simp [removeAtList, ih k p]

/-- Node removal preserves the enclosing rectangle dimensions of any node. -/
public theorem removeAt_rect (path : NodePath) (n : PatternNode) :
    (n.removeAt path).1.rect = n.rect :=
  removeAt_rect_and_list.1 n path

/-- Node removal preserves structural validity, alternating cut orientations, and exact geometric
tiling (`main.tex:180, 261`). -/
public theorem removeAt_valid {rotMode : RotationMode} {eo : Option CutOrientation}
    {n : PatternNode} (path : NodePath) (h : n.Valid rotMode eo) :
    (n.removeAt path).1.Valid rotMode eo := by
  refine h.recOn (motive := fun e t ↦ ∀ p, (t.removeAt p).1.Valid rotMode e) ?_ ?_ ?_ path
  · intro e r rot hrot p
    cases p with
    | nil => trivial
    | cons _ _ => exact hrot
  · intro _ _ p
    cases p <;> trivial
  · intro e ori r cs hori hne hch hdims ih p
    cases p with
    | nil => trivial
    | cons idx rest =>
      have hlist_valid : ∀ (ls : List PatternNode) (k : ℕ),
          (∀ c ∈ ls, c.Valid rotMode (some ori.flip)) →
          (∀ c ∈ ls, (c.removeAt rest).1.Valid rotMode (some ori.flip)) →
          ValidList rotMode (some ori.flip) (removeAtList k rest ls).1 := by
        intro ls k hv hrem
        induction ls generalizing k with
        | nil => cases k <;> trivial
        | cons a as ihas =>
          cases k with
          | zero =>
            exact ⟨hrem a (List.mem_cons_self ..),
              (validList_iff ..).mpr fun x hx ↦ hv x (List.mem_cons_of_mem _ hx)⟩
          | succ m =>
            exact ⟨hv a (List.mem_cons_self ..),
              ihas m (fun x hx ↦ hv x (List.mem_cons_of_mem _ hx))
                (fun x hx ↦ hrem x (List.mem_cons_of_mem _ hx))⟩
      have hrects := removeAt_rect_and_list.2 cs idx rest
      have hne' : (removeAtList idx rest cs).1 ≠ [] := by
        intro hempty
        have hlen := congrArg List.length hrects
        rw [hempty] at hlen
        simp only [List.map_nil, List.length_nil, List.length_map] at hlen
        exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
      have hdims' : DimsMatch ori r (removeAtList idx rest cs).1 := by
        cases ori with
        | vertical =>
          refine ⟨?_, ?_⟩
          · have hw : ((removeAtList idx rest cs).1.map PatternNode.width) =
                (cs.map PatternNode.width) := by
              change ((removeAtList idx rest cs).1.map (Rect.width ∘ PatternNode.rect)) =
                cs.map (Rect.width ∘ PatternNode.rect)
              rw [← List.map_map, ← List.map_map, hrects]
            rw [hw, hdims.1]
          · intro c hc
            have hmem : c.rect ∈ cs.map PatternNode.rect := by
              rw [← hrects]
              exact List.mem_map.mpr ⟨c, hc, rfl⟩
            rcases List.mem_map.mp hmem with ⟨d, hd, hdr⟩
            change c.rect.height = r.height
            rw [← hdr]
            exact hdims.2 d hd
        | horizontal =>
          refine ⟨?_, ?_⟩
          · have hh : ((removeAtList idx rest cs).1.map PatternNode.height) =
                (cs.map PatternNode.height) := by
              change ((removeAtList idx rest cs).1.map (Rect.height ∘ PatternNode.rect)) =
                cs.map (Rect.height ∘ PatternNode.rect)
              rw [← List.map_map, ← List.map_map, hrects]
            rw [hh, hdims.1]
          · intro c hc
            have hmem : c.rect ∈ cs.map PatternNode.rect := by
              rw [← hrects]
              exact List.mem_map.mpr ⟨c, hc, rfl⟩
            rcases List.mem_map.mp hmem with ⟨d, hd, hdr⟩
            change c.rect.width = r.width
            rw [← hdr]
            exact hdims.2 d hd
      exact normalizeCut_valid hori hne'
        (hlist_valid cs idx hch fun c hc ↦ ih c hc rest) hdims'

/-- Node removal conserves every item between the updated tree and the removed item list
(`main.tex:290-296`). -/
public theorem removeAt_items_perm (path : NodePath) (n : PatternNode) :
    ((n.removeAt path).1.items ++ (n.removeAt path).2).Perm n.items := by
  exact PatternNode.rec
    (motive_1 := fun t ↦ ∀ p, ((t.removeAt p).1.items ++ (t.removeAt p).2).Perm t.items)
    (motive_2 := fun ls ↦ ∀ idx p,
      ((removeAtList idx p ls).1.flatMap PatternNode.items ++
        (removeAtList idx p ls).2).Perm (ls.flatMap PatternNode.items))
    (fun r rot p ↦ by cases p <;> simp [removeAt])
    (fun r p ↦ by cases p <;> simp [removeAt])
    (fun ori r cs ih p ↦ by
      cases p with
      | nil => simp [removeAt]
      | cons idx rest =>
        simp only [removeAt, normalizeCut_items, items_cut]
        exact ih idx rest)
    (fun idx p ↦ by cases idx <;> simp [removeAtList])
    (fun c cs ihc ihcs idx p ↦ by
      cases idx with
      | zero =>
        simp only [removeAtList, List.flatMap_cons]
        have hswap : (((c.removeAt p).1.items ++ cs.flatMap items) ++ (c.removeAt p).2).Perm
            (((c.removeAt p).1.items ++ (c.removeAt p).2) ++ cs.flatMap items) := by
          rw [List.append_assoc, List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm
        exact hswap.trans (List.Perm.append_right _ (ihc p))
      | succ k =>
        simp only [removeAtList, List.flatMap_cons, List.append_assoc]
        exact List.Perm.append_left _ (ihcs k p))
    n path

/-- Removing a valid removable path strictly decreases the number of item and structure nodes. -/
public theorem removeAt_removableCount_lt {path : NodePath} {n : PatternNode}
    (h : n.isRemovablePath path = true) :
    (n.removeAt path).1.removableCount < n.removableCount := by
  exact PatternNode.rec
    (motive_1 := fun t ↦ ∀ p, t.isRemovablePath p = true →
      (t.removeAt p).1.removableCount < t.removableCount)
    (motive_2 := fun ls ↦ ∀ idx p c, ls[idx]? = some c → c.isRemovablePath p = true →
      ((removeAtList idx p ls).1.map PatternNode.removableCount).sum <
        (ls.map PatternNode.removableCount).sum)
    (fun r rot p hp ↦ by cases p <;> simp [isRemovablePath, removeAt] at hp ⊢)
    (fun r p hp ↦ by cases p <;> simp [isRemovablePath] at hp)
    (fun ori r cs ih p hp ↦ by
      cases p with
      | nil => simp [removeAt]
      | cons idx rest =>
        simp only [isRemovablePath] at hp
        cases hget : cs[idx]? with
        | none => rw [hget] at hp; simp at hp
        | some c =>
          rw [hget] at hp
          have hlt := ih idx rest c hget hp
          have hle := normalizeCut_removableCount_le ori r (removeAtList idx rest cs).1
          simp only [removeAt, removableCount_cut]
          omega)
    (fun idx p c hget _ ↦ by simp at hget)
    (fun a as iha ihas idx p c hget hp ↦ by
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        have hlt := iha p hp
        simp only [removeAtList, List.map_cons, List.sum_cons]
        omega
      | succ k =>
        simp only [List.getElem?_cons_succ] at hget
        have hlt := ihas k p c hget hp
        simp only [removeAtList, List.map_cons, List.sum_cons]
        omega)
    n path h

/-- After removing a node from a valid tree, the total leftover area increases by exactly the
area of the removed items (`main.tex:261, 266`). -/
public theorem removeAt_leftover_area {rotMode : RotationMode} {eo : Option CutOrientation}
    {n : PatternNode} (path : NodePath) (h : n.Valid rotMode eo) :
    ((n.removeAt path).1.leftovers.map Rect.area).sum =
      (n.leftovers.map Rect.area).sum + ((n.removeAt path).2.map Rect.area).sum := by
  have h1 := (removeAt_valid path h).area_conservation
  have h2 := h.area_conservation
  have hrect := removeAt_rect path n
  have harea : (n.removeAt path).1.area = n.area := PatternNode.area_eq_of_rect_eq hrect
  have hperm := ((removeAt_items_perm path n).map Rect.area).sum_eq
  rw [List.map_append, List.sum_append] at hperm
  linarith

end PatternNode

/-! ### Algorithm 1 (`alg:ruin`, `main.tex:274-302`) -/

namespace Solution

/-- Invariant that every active cutting pattern in `C` contains at least one item
(enforced by Algorithm 1 line 10, `main.tex:292`). -/
@[expose] public def AllNonEmpty (s : Solution) : Prop :=
  ∀ c ∈ s.patterns, c.items ≠ []

/-- Total number of removable item and structure nodes across all patterns in `C`. -/
@[expose] public def totalRemovableCount (s : Solution) : ℕ :=
  (s.patterns.map fun c ↦ c.root.removableCount).sum

public theorem allNonEmpty_emptySolution (inst : Instance) :
    (emptySolution inst).AllNonEmpty :=
  fun _ h ↦ by simp [emptySolution_patterns] at h

/-- Update a list of cutting patterns at index `patIdx` by removing `path` from pattern `patIdx`,
dropping the resulting pattern if it becomes empty (`main.tex:290-296`). -/
@[expose] public def removeFromPatterns :
    ℕ → NodePath → List CuttingPattern → List CuttingPattern × List Rect
  | _, _, [] => ([], [])
  | 0, path, c :: rest =>
      let (root', removed) := c.root.removeAt path
      let c' : CuttingPattern := ⟨c.bin, root'⟩
      if c'.root.isEmpty then (rest, removed) else (c' :: rest, removed)
  | idx + 1, path, c :: rest =>
      let (rest', removed) := removeFromPatterns idx path rest
      (c :: rest', removed)

/-- Execute one iteration of the Algorithm 1 ruin loop (lines 5-13, `main.tex:287-297`). -/
@[expose] public def ruinRemoveStep (s : Solution) (patIdx : ℕ) (path : NodePath) : Solution :=
  let (patterns', removed) := removeFromPatterns patIdx path s.patterns
  ⟨patterns', s.excluded ++ removed⟩

/-- Removing the root node (`path = []`) of pattern 0 drops that pattern and appends its items
to `excluded`. -/
public theorem ruinRemoveStep_zero_root (c : CuttingPattern) (rest : List CuttingPattern)
    (ex : List Rect) :
    (⟨c :: rest, ex⟩ : Solution).ruinRemoveStep 0 [] = ⟨rest, ex ++ c.items⟩ := by
  simp only [ruinRemoveStep, removeFromPatterns, PatternNode.removeAt_nil,
    PatternNode.isEmpty_leftover, ↓reduceIte]
  rfl

/-- Removing from pattern `idx + 1` leaves pattern `0` untouched and recurses on the tail. -/
public theorem ruinRemoveStep_succ_patterns (c : CuttingPattern) (rest : List CuttingPattern)
    (ex : List Rect) (idx : ℕ) (path : NodePath) :
    (⟨c :: rest, ex⟩ : Solution).ruinRemoveStep (idx + 1) path =
      ⟨c :: (Solution.ruinRemoveStep ⟨rest, ex⟩ idx path).patterns,
        (Solution.ruinRemoveStep ⟨rest, ex⟩ idx path).excluded⟩ := rfl

private lemma removeFromPatterns_mem {patIdx : ℕ} {path : NodePath} :
    ∀ {cs : List CuttingPattern} {c : CuttingPattern},
      c ∈ (removeFromPatterns patIdx path cs).1 →
      c ∈ cs ∨ ∃ d ∈ cs, c = ⟨d.bin, (d.root.removeAt path).1⟩ ∧ ¬ c.root.isEmpty
  | [], _, hc => by
    cases patIdx <;> simp [removeFromPatterns] at hc
  | a :: rest, c, hc => by
    cases patIdx with
    | zero =>
      simp only [removeFromPatterns] at hc
      split at hc
      · exact Or.inl (List.mem_cons_of_mem _ hc)
      · rename_i hne
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact Or.inr ⟨a, List.mem_cons_self .., rfl, hne⟩
        · exact Or.inl (List.mem_cons_of_mem _ hmem)
    | succ k =>
      simp only [removeFromPatterns, List.mem_cons] at hc
      rcases hc with rfl | hmem
      · exact Or.inl (List.mem_cons_self ..)
      · rcases removeFromPatterns_mem hmem with h1 | ⟨d, hd, hEq, hne⟩
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd, hEq, hne⟩

private lemma removeFromPatterns_items_perm (patIdx : ℕ) (path : NodePath) :
    ∀ cs : List CuttingPattern,
      ((removeFromPatterns patIdx path cs).1.flatMap CuttingPattern.items ++
        (removeFromPatterns patIdx path cs).2).Perm (cs.flatMap CuttingPattern.items)
  | [] => by cases patIdx <;> simp [removeFromPatterns]
  | c :: rest => by
    cases patIdx with
    | zero =>
      simp only [removeFromPatterns, List.flatMap_cons]
      split
      · rename_i hemp
        have hnil : (c.root.removeAt path).1.items = [] :=
          (PatternNode.isEmpty_eq_true_iff _).mp hemp
        have hperm := PatternNode.removeAt_items_perm path c.root
        rw [hnil, List.nil_append] at hperm
        exact List.perm_append_comm.trans (List.Perm.append_right _ hperm)
      · simp only [List.flatMap_cons, CuttingPattern.items_mk]
        have hswap :
            (((c.root.removeAt path).1.items ++ rest.flatMap CuttingPattern.items) ++
              (c.root.removeAt path).2).Perm
            (((c.root.removeAt path).1.items ++ (c.root.removeAt path).2) ++
              rest.flatMap CuttingPattern.items) := by
          rw [List.append_assoc, List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm
        exact hswap.trans (List.Perm.append_right _ (PatternNode.removeAt_items_perm path c.root))
    | succ k =>
      simp only [removeFromPatterns, List.flatMap_cons, List.append_assoc]
      exact List.Perm.append_left _ (removeFromPatterns_items_perm k path rest)

private lemma removeFromPatterns_totalBinArea_le (patIdx : ℕ) (path : NodePath) :
    ∀ cs : List CuttingPattern,
      ((removeFromPatterns patIdx path cs).1.map fun c ↦ c.bin.area).sum ≤
        (cs.map fun c ↦ c.bin.area).sum
  | [] => by cases patIdx <;> simp [removeFromPatterns]
  | c :: rest => by
    cases patIdx with
    | zero =>
      simp only [removeFromPatterns, List.map_cons, List.sum_cons]
      split
      · linarith [c.bin.area_nonneg]
      · simp only [List.map_cons, List.sum_cons, le_refl]
    | succ k =>
      simp only [removeFromPatterns, List.map_cons, List.sum_cons]
      linarith [removeFromPatterns_totalBinArea_le k path rest]

private lemma removeFromPatterns_removableCount_lt :
    ∀ (patIdx : ℕ) (path : NodePath) (cs : List CuttingPattern) (c : CuttingPattern),
      cs[patIdx]? = some c →
      c.root.isRemovablePath path = true →
      ((removeFromPatterns patIdx path cs).1.map fun d ↦ d.root.removableCount).sum <
        (cs.map fun d ↦ d.root.removableCount).sum
  | _, _, [], _, hget, _ => by simp at hget
  | 0, path, c :: rest, d, hget, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    have hlt := PatternNode.removeAt_removableCount_lt hp
    have hpos := PatternNode.removableCount_pos_of_isRemovablePath hp
    simp only [removeFromPatterns]
    split
    · simp only [List.map_cons, List.sum_cons]
      omega
    · simp only [List.map_cons, List.sum_cons]
      omega
  | k + 1, path, c :: rest, d, hget, hp => by
    simp only [List.getElem?_cons_succ] at hget
    have ih := removeFromPatterns_removableCount_lt k path rest d hget hp
    simp only [removeFromPatterns, List.map_cons, List.sum_cons]
    omega

/-- A single Algorithm 1 ruin step preserves `Solution.ValidFor inst`. -/
public theorem ruinRemoveStep_validFor {inst : Instance} {s : Solution}
    (hv : s.ValidFor inst) (patIdx : ℕ) (path : NodePath) :
    (s.ruinRemoveStep patIdx path).ValidFor inst := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rcases removeFromPatterns_mem hc with h1 | ⟨d, hd, rfl, _⟩
    · exact hv.bins_allowed c h1
    · exact hv.bins_allowed d hd
  · intro c hc
    rcases removeFromPatterns_mem hc with h1 | ⟨d, hd, rfl, _⟩
    · exact hv.patterns_valid c h1
    · have hdv := hv.patterns_valid d hd
      exact ⟨by rw [PatternNode.removeAt_rect, hdv.1], PatternNode.removeAt_valid path hdv.2⟩
  · simp only [ruinRemoveStep]
    have hperm := removeFromPatterns_items_perm patIdx path s.patterns
    have hswap : ((removeFromPatterns patIdx path s.patterns).1.flatMap CuttingPattern.items ++
        (s.excluded ++ (removeFromPatterns patIdx path s.patterns).2)).Perm
        (((removeFromPatterns patIdx path s.patterns).1.flatMap CuttingPattern.items ++
          (removeFromPatterns patIdx path s.patterns).2) ++ s.excluded) := by
      rw [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    exact hswap.trans ((List.Perm.append_right _ hperm).trans hv.items_perm)

/-- A single Algorithm 1 ruin step preserves `AllNonEmpty` (Algorithm 1 line 10). -/
public theorem ruinRemoveStep_allNonEmpty {s : Solution} (hne : s.AllNonEmpty)
    (patIdx : ℕ) (path : NodePath) :
    (s.ruinRemoveStep patIdx path).AllNonEmpty := by
  intro c hc
  rcases removeFromPatterns_mem hc with h1 | ⟨_, _, _, hnotempty⟩
  · exact hne c h1
  · intro hemp
    exact hnotempty ((PatternNode.isEmpty_eq_true_iff _).mpr hemp)

/-- A single Algorithm 1 ruin step never increases total bin area. -/
public theorem ruinRemoveStep_totalBinArea_le (s : Solution) (patIdx : ℕ) (path : NodePath) :
    (s.ruinRemoveStep patIdx path).totalBinArea ≤ s.totalBinArea :=
  removeFromPatterns_totalBinArea_le patIdx path s.patterns

/-- A single Algorithm 1 ruin step strictly decreases `totalRemovableCount` whenever the chosen
pattern and path are valid. -/
public theorem ruinRemoveStep_removableCount_lt {s : Solution} {patIdx : ℕ} {path : NodePath}
    {c : CuttingPattern} (hget : s.patterns[patIdx]? = some c)
    (hp : c.root.isRemovablePath path = true) :
    (s.ruinRemoveStep patIdx path).totalRemovableCount < s.totalRemovableCount :=
  removeFromPatterns_removableCount_lt patIdx path s.patterns c hget hp

/-- A single Algorithm 1 ruin step only adds items to `excluded`. -/
public theorem ruinRemoveStep_excluded_subperm (s : Solution) (patIdx : ℕ) (path : NodePath) :
    s.excluded.Subperm (s.ruinRemoveStep patIdx path).excluded :=
  (List.sublist_append_left s.excluded _).subperm

/-- Abstract random-selection oracle for lines 5-7 of Algorithm 1 (`main.tex:287-289`):
given any solution with at least one non-empty cutting pattern, selects an active pattern index
and an eligible (item or structure) node path inside it. -/
public structure RuinOracle where
  /-- Chooses a cutting-pattern index and removable node path for a state `s`. -/
  choose : Solution → ℕ × NodePath
  /-- On any solution with non-empty patterns, `choose` selects a valid pattern and removable
  path. -/
  valid : ∀ s : Solution, s.patterns ≠ [] → s.AllNonEmpty →
    ∃ c : CuttingPattern,
      s.patterns[(choose s).1]? = some c ∧ c.root.isRemovablePath (choose s).2 = true

/-- Canonical inhabitant of `RuinOracle` selecting the root node of the first cutting pattern. -/
public def RuinOracle.rootFirst : RuinOracle where
  choose _ := (0, [])
  valid s hne hall := by
    cases hp : s.patterns with
    | nil => exact absurd hp hne
    | cons c rest =>
      refine ⟨c, by simp, ?_⟩
      exact PatternNode.isRemovablePath_nil_of_items_ne_nil
        (hall c (by rw [hp]; exact List.mem_cons_self ..))

/-- Full Algorithm 1 (`alg:ruin`, `main.tex:283-300`) parameterized by a selection oracle,
bin area limit `aLim : WithTop ℝ`, and initial removal budget `i : ℕ`.
Terminates unconditionally by well-founded induction on `s.totalRemovableCount`. -/
public noncomputable def ruinLoop (oracle : RuinOracle) (aLim : WithTop ℝ) :
    ℕ → (s : Solution) → s.AllNonEmpty → Solution :=
  fun i s hne ↦ by
    classical
    exact if hpat : s.patterns ≠ [] then
      if 0 < i ∨ aLim ≤ (s.totalBinArea : WithTop ℝ) then
        let ch := oracle.choose s
        let s' := s.ruinRemoveStep ch.1 ch.2
        have hdec : s'.totalRemovableCount < s.totalRemovableCount := by
          rcases oracle.valid s hpat hne with ⟨c, hget, hp⟩
          exact ruinRemoveStep_removableCount_lt hget hp
        ruinLoop oracle aLim (i - 1) s' (ruinRemoveStep_allNonEmpty hne ch.1 ch.2)
      else s
    else s
termination_by _ s _ => s.totalRemovableCount

private lemma ruinLoop_induction (oracle : RuinOracle) (aLim : WithTop ℝ)
    (P : ℕ → Solution → Solution → Prop)
    (hstop : ∀ i s,
      (s.patterns = [] ∨ ¬ (0 < i ∨ aLim ≤ (s.totalBinArea : WithTop ℝ))) → P i s s)
    (hstep : ∀ i s (hne : s.AllNonEmpty), s.patterns ≠ [] →
      (0 < i ∨ aLim ≤ (s.totalBinArea : WithTop ℝ)) →
      let ch := oracle.choose s
      let s' := s.ruinRemoveStep ch.1 ch.2
      P (i - 1) s' (ruinLoop oracle aLim (i - 1) s' (ruinRemoveStep_allNonEmpty hne ch.1 ch.2)) →
      P i s (ruinLoop oracle aLim (i - 1) s' (ruinRemoveStep_allNonEmpty hne ch.1 ch.2))) :
    ∀ (i : ℕ) (s : Solution) (hne : s.AllNonEmpty),
      P i s (ruinLoop oracle aLim i s hne) := by
  intro i s hne
  classical
  rw [ruinLoop]
  split_ifs with hpat hcond
  · have hdec : (s.ruinRemoveStep (oracle.choose s).1 (oracle.choose s).2).totalRemovableCount <
        s.totalRemovableCount := by
      rcases oracle.valid s hpat hne with ⟨c, hget, hp⟩
      exact ruinRemoveStep_removableCount_lt hget hp
    exact hstep i s hne hpat hcond
      (ruinLoop_induction oracle aLim P hstop hstep (i - 1) _ _)
  · exact hstop i s (Or.inr hcond)
  · push Not at hpat
    exact hstop i s (Or.inl hpat)
termination_by _ s _ => s.totalRemovableCount

/-- Algorithm 1 (`ruinLoop`) preserves `AllNonEmpty`. -/
public theorem ruinLoop_allNonEmpty (oracle : RuinOracle) (aLim : WithTop ℝ) :
    ∀ (i : ℕ) (s : Solution) (hne : s.AllNonEmpty),
      (ruinLoop oracle aLim i s hne).AllNonEmpty :=
  ruinLoop_induction oracle aLim (fun _ s out ↦ s.AllNonEmpty → out.AllNonEmpty)
    (fun _ _ _ hne ↦ hne)
    (fun _ _ hne _ _ ih _ ↦ ih (ruinRemoveStep_allNonEmpty hne _ _))
    |> fun h i s hne ↦ h i s hne hne

/-- Algorithm 1 (`ruinLoop`) preserves `Solution.ValidFor inst` for every random choice oracle
and every bin area limit `aLim`. -/
public theorem ruinLoop_validFor {inst : Instance} (oracle : RuinOracle) (aLim : WithTop ℝ) :
    ∀ (i : ℕ) (s : Solution) (hne : s.AllNonEmpty),
      s.ValidFor inst → (ruinLoop oracle aLim i s hne).ValidFor inst :=
  ruinLoop_induction oracle aLim (fun _ s out ↦ s.ValidFor inst → out.ValidFor inst)
    (fun _ _ _ hv ↦ hv)
    (fun _ _ _ _ _ ih hv ↦ ih (ruinRemoveStep_validFor hv _ _))

/-- Algorithm 1 (`ruinLoop`) never increases total bin area. -/
public theorem ruinLoop_totalBinArea_le (oracle : RuinOracle) (aLim : WithTop ℝ) :
    ∀ (i : ℕ) (s : Solution) (hne : s.AllNonEmpty),
      (ruinLoop oracle aLim i s hne).totalBinArea ≤ s.totalBinArea :=
  ruinLoop_induction oracle aLim (fun _ s out ↦ out.totalBinArea ≤ s.totalBinArea)
    (fun _ _ _ ↦ le_rfl)
    (fun _ s _ _ _ ih ↦ le_trans ih (ruinRemoveStep_totalBinArea_le s _ _))

/-- Algorithm 1 (`ruinLoop`) postcondition (`main.tex:286, 307`):
for every strictly positive bin area limit `aLim` (including `⊤ = ∞`), the returned solution
has total bin area strictly below `aLim`. -/
public theorem ruinLoop_totalBinArea_lt (oracle : RuinOracle) {aLim : WithTop ℝ}
    (haLim : (0 : WithTop ℝ) < aLim) :
    ∀ (i : ℕ) (s : Solution) (hne : s.AllNonEmpty),
      ((ruinLoop oracle aLim i s hne).totalBinArea : WithTop ℝ) < aLim :=
  ruinLoop_induction oracle aLim (fun _ _ out ↦ (out.totalBinArea : WithTop ℝ) < aLim)
    (fun _ s hstop ↦ by
      rcases hstop with hpat | hcond
      · rw [totalBinArea_eq_zero_of_patterns_nil hpat]
        exact haLim
      · push Not at hcond
        exact hcond.2)
    (fun _ _ _ _ _ ih ↦ ih)

/-- Algorithm 3 line 17 goal-tightening ruin (`ruin(S_best, A'_lim, 0)`, `main.tex:535`):
calling `ruinLoop` with `i = 0` and positive limit `aLim ≤ s.totalBinArea` strictly lowers
the total bin area below `aLim`. -/
public theorem ruinLoop_strict_drop_when_ge (oracle : RuinOracle) {aLim : WithTop ℝ}
    (haLim : (0 : WithTop ℝ) < aLim) {s : Solution} (hne : s.AllNonEmpty)
    (hge : aLim ≤ (s.totalBinArea : WithTop ℝ)) :
    ((ruinLoop oracle aLim 0 s hne).totalBinArea : WithTop ℝ) < aLim ∧
      (ruinLoop oracle aLim 0 s hne).totalBinArea < s.totalBinArea := by
  have hlt := ruinLoop_totalBinArea_lt oracle haLim 0 s hne
  refine ⟨hlt, ?_⟩
  have hlt2 : ((ruinLoop oracle aLim 0 s hne).totalBinArea : WithTop ℝ) <
      (s.totalBinArea : WithTop ℝ) := lt_of_lt_of_le hlt hge
  exact WithTop.coe_lt_coe.mp hlt2

/-- When `i = 0` and total bin area is already strictly below `aLim`, Algorithm 1 returns `s`
unchanged. -/
public theorem ruinLoop_zero_of_lt (oracle : RuinOracle) {aLim : WithTop ℝ} {s : Solution}
    (hne : s.AllNonEmpty) (hlt : (s.totalBinArea : WithTop ℝ) < aLim) :
    ruinLoop oracle aLim 0 s hne = s := by
  classical
  rw [ruinLoop]
  have hnot : ¬ (0 < 0 ∨ aLim ≤ (s.totalBinArea : WithTop ℝ)) := by
    push Not
    exact ⟨le_rfl, hlt⟩
  split_ifs <;> rfl

/-- Algorithm 1 (`ruinLoop`) never removes items from `excluded` (`s.excluded ⊆ s'.excluded`). -/
public theorem ruinLoop_excluded_subperm (oracle : RuinOracle) (aLim : WithTop ℝ) :
    ∀ (i : ℕ) (s : Solution) (hne : s.AllNonEmpty),
      s.excluded.Subperm (ruinLoop oracle aLim i s hne).excluded :=
  ruinLoop_induction oracle aLim (fun _ s out ↦ s.excluded.Subperm out.excluded)
    (fun _ _ _ ↦ List.Subperm.refl _)
    (fun _ s _ _ _ ih ↦ (ruinRemoveStep_excluded_subperm s _ _).trans ih)

end Solution

end Papers.arxiv_2508_19306
