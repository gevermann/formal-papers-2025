module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Peruzzo, Giacomo Baggio, Francesco
   Ticozzi, "Obtaining Structural Network Controllability with Higher-Order Local Dynamics",
   arXiv:2504.17417 (v1), https://arxiv.org/abs/2504.17417. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17417.Defs
public import Papers.arxiv_2504_17417.Accessibility

import Papers.arxiv_2504_17417.Hosoe

/-!
# Homogeneous Control of X-Networks, Unbounded Advantage, and General Two-Step Design

This module formalizes Section IV.C (`\label{sec:X-net}`: Theorem 2, Corollary 2, and
Corollary 3) and Section IV.E (`\label{sec:gen_net}`: two-step cover-splitting and partial
heterogeneity design for general input-accessible networks) of Marco Peruzzo, Giacomo Baggio, and
Francesco Ticozzi, *"Obtaining Structural Network Controllability with Higher-Order Local
Dynamics"* (`arXiv:2504.17417`):

1. **Shared cover-splitting construction (`splitExtension`, `splitLiftPath`)**:
   given a valid covering set `C` of stems and elementary cycles in `net.systemDigraph`,
   subdivides each state node `z` into `n̂_z = max 1 #(paths in C containing z)` homogeneous local
   coordinates (`isHetero := false`), lifting every path in `C` to the extended digraph so all
   lifted cycles are pairwise disjoint and two lifted stems intersect iff they share an input.
2. **Theorem 2 and Corollary 2 (`paper.tex:311–352`)**:
   every X-network admits a homogeneous extended network that is both structurally controllable
   and structurally output controllable.
3. **Corollary 3 (`paper.tex:376–382`, `Δ → ∞`)**:
   explicit X-network family `stemCycleXNetwork m` (`1 ≤ m`) of size `2 * m + 1`, with
   `maxDisjointCoverSize = m + 1`, `minFirstOrderHeteroCount = m`, homogeneous order-2 witness
   `stemCycleExtension m` (`higherOrderCount = 1`, `advantageDelta = (m : ℤ) - 1`), and
   `exists_xNetwork_advantageDelta_gt`.
4. **General two-step construction (`\label{sec:gen_net}`, `paper.tex:600–617`)**:
   Step 1 (`step1Extension` / `splitExtension`) and Step 2 (`selectedStemIndices`,
   `nonSelectedStemStates`, `generalNetworkExtension`) proving controllability and structural
   output controllability for any cover `C`, and deriving
   `FirstOrderNetwork.exists_general_isStructurallyControllable_and_outputControllable`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_17417.StemCycleCover.pathIndices`,
  `Papers.arxiv_2504_17417.splitExtension`, `Papers.arxiv_2504_17417.splitLiftPath`
- `Papers.arxiv_2504_17417.FirstOrderNetwork.IsXNetwork`
  (`exists_homogeneous_isStructurallyControllable`,
   `exists_homogeneous_isStructurallyOutputControllable`)
- `Papers.arxiv_2504_17417.stemCycleXNetwork`,
  `Papers.arxiv_2504_17417.stemCycleExtension`,
  `Papers.arxiv_2504_17417.exists_xNetwork_advantageDelta_gt`
- `Papers.arxiv_2504_17417.step1Extension`, `Papers.arxiv_2504_17417.selectedStemIndices`,
  `Papers.arxiv_2504_17417.nonSelectedStemStatesOf`,
  `Papers.arxiv_2504_17417.generalNetworkExtensionOfStems`,
  `Papers.arxiv_2504_17417.generalNetworkExtension`,
  `Papers.arxiv_2504_17417.FirstOrderNetwork`
  (`exists_general_isStructurallyControllable_and_outputControllable`)

## Source correspondence

- Section IV.C, Theorem 2 (`\label{thm:hoi}`, lines 311–347) and Corollary 2 (lines 350–352):
  `splitExtension`, `splitLiftPath`,
  `FirstOrderNetwork.IsXNetwork.exists_homogeneous_isStructurallyControllable`,
  `FirstOrderNetwork.IsXNetwork.exists_homogeneous_isStructurallyOutputControllable`.
- Section IV.C, Corollary 3 (lines 376–382):
  `stemCycleXNetwork`, `stemCycleExtension`, `exists_xNetwork_advantageDelta_gt`.
- Section IV.E (`\label{sec:gen_net}`, lines 600–617):
  `step1Extension`, `selectedStemIndices`, `nonSelectedStemStates`, `generalNetworkExtension`,
  `generalNetworkExtension_isStructurallyControllable`,
  `generalNetworkExtension_isStructurallyOutputControllable`,
  `FirstOrderNetwork.exists_general_isStructurallyControllable_and_outputControllable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_17417

/-! ### 1. Digraph Helpers and Shared Cover-Splitting Construction -/

section CoverSplitting

private lemma firstOrder_adj_inr_inl {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} (s : U) (i : V) :
    net.systemDigraph.Adj (.inr s) (.inl i) ↔ net.inputAdj s i = true := Iff.rfl

private lemma firstOrder_adj_inl_inl {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} (i j : V) :
    net.systemDigraph.Adj (.inl i) (.inl j) ↔ j ≠ i ∧ net.adj i j = true := by
  change (decide (j ≠ i) && net.adj i j) = true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_eq]

private lemma ext_adj_inr_inl {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} {ext : ExtendedNetwork V U}
    (s : U) (q : ExtState ext.subsysDim) :
    (ext.systemDigraph net).Adj (.inr s) (.inl q) ↔
      net.inputAdj s q.1 = true ∧ ext.inMask q.1 s q.2 = true := by
  change (net.inputAdj s q.1 && ext.inMask q.1 s q.2) = true ↔ _
  rw [Bool.and_eq_true]

private lemma ext_adj_inl_inl {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} {ext : ExtendedNetwork V U}
    (p q : ExtState ext.subsysDim) :
    (ext.systemDigraph net).Adj (.inl p) (.inl q) ↔
      (if h : q.1 = p.1 then
        ext.isHetero q.1 = true ∧ ext.intraMask q.1 q.2 (h ▸ p.2) = true
      else
        net.adj p.1 q.1 = true ∧ ext.interMask q.1 p.1 q.2 p.2 = true) := by
  change (if h : q.1 = p.1 then
      ext.isHetero q.1 && ext.intraMask q.1 q.2 (h ▸ p.2)
    else
      net.adj p.1 q.1 && ext.interMask q.1 p.1 q.2 p.2) = true ↔ _
  split_ifs with h <;> simp only [Bool.and_eq_true]

private lemma allPaths_eq_append {V U : Type*} (C : StemCycleCover V U) :
    C.allPaths = C.stems ++ C.cycles := rfl

private lemma allPaths_length_eq {V U : Type*} (C : StemCycleCover V U) :
    C.allPaths.length = C.stems.length + C.cycles.length :=
  List.length_append

private def stemIdx {V U : Type*} (C : StemCycleCover V U) (i : Fin C.stems.length) :
    Fin C.allPaths.length :=
  ⟨i.1, by rw [allPaths_length_eq]; omega⟩

private def cycleIdx {V U : Type*} (C : StemCycleCover V U) (j : Fin C.cycles.length) :
    Fin C.allPaths.length :=
  ⟨C.stems.length + j.1, by rw [allPaths_length_eq]; omega⟩

private lemma allPaths_stemIdx {V U : Type*} (C : StemCycleCover V U)
    (i : Fin C.stems.length) : C.allPaths[stemIdx C i] = C.stems[i] :=
  List.getElem_append_left i.isLt

private lemma allPaths_cycleIdx {V U : Type*} (C : StemCycleCover V U)
    (j : Fin C.cycles.length) : C.allPaths[cycleIdx C j] = C.cycles[j] :=
  (List.getElem_append_right (Nat.le_add_right C.stems.length j.1)).trans
    (by simp)

private def extLiftNode {V U : Type*} {subsysDim : V → ℕ}
    (f : V → ExtState subsysDim) :
    SystemNode V U → SystemNode (ExtState subsysDim) U
  | .inl z => .inl (f z)
  | .inr u => .inr u

private lemma extLiftNode_injective {V U : Type*} {subsysDim : V → ℕ}
    {f : V → ExtState subsysDim} (hf : ∀ v, (f v).1 = v) :
    Function.Injective (extLiftNode (U := U) f) := by
  intro w₁ w₂ h
  cases w₁ with
  | inl a => cases w₂ with
    | inl b => exact congrArg Sum.inl (by rw [← hf a, ← hf b, congrArg Sigma.fst (Sum.inl.inj h)])
    | inr _ => cases h
  | inr a => cases w₂ with
    | inl _ => cases h
    | inr b => exact congrArg Sum.inr (Sum.inr.inj h)

private lemma extLift_adj {V U : Type*} [DecidableEq V] {net : FirstOrderNetwork V U}
    {ext : ExtendedNetwork V U} {f : V → ExtState ext.subsysDim} (hf : ∀ v, (f v).1 = v)
    (hinter : ∀ i j r c, ext.interMask i j r c = true)
    (hin : ∀ i s r, ext.inMask i s r = true) {w₁ w₂ : SystemNode V U}
    (hadj : net.systemDigraph.Adj w₁ w₂) :
    (ext.systemDigraph net).Adj (extLiftNode f w₁) (extLiftNode f w₂) := by
  cases w₁ with
  | inr s => cases w₂ with
    | inr t => exact (net.toStructuredSystem.systemDigraph_not_adj_inr _ t hadj).elim
    | inl j =>
      rw [extLiftNode, extLiftNode, ext_adj_inr_inl]
      refine ⟨?_, hin _ _ _⟩
      rw [hf j]
      exact (firstOrder_adj_inr_inl s j).mp hadj
  | inl i => cases w₂ with
    | inr t => exact (net.toStructuredSystem.systemDigraph_not_adj_inr _ t hadj).elim
    | inl j =>
      have ha := (firstOrder_adj_inl_inl i j).mp hadj
      rw [extLiftNode, extLiftNode, ext_adj_inl_inl]
      split_ifs with heq
      · exact (ha.1 (by rw [← hf j, ← hf i, heq])).elim
      · refine ⟨?_, hinter _ _ _ _⟩
        rw [hf i, hf j]; exact ha.2

private lemma extLift_isStem {V U : Type*} [DecidableEq V] {net : FirstOrderNetwork V U}
    {ext : ExtendedNetwork V U} {f : V → ExtState ext.subsysDim} (hf : ∀ v, (f v).1 = v)
    (hinter : ∀ i j r c, ext.interMask i j r c = true)
    (hin : ∀ i s r, ext.inMask i s r = true) {S : List (SystemNode V U)}
    (hS : IsStem net.systemDigraph S) :
    IsStem (ext.systemDigraph net) (S.map (extLiftNode f)) := by
  obtain ⟨⟨hne, hnd, hch⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hS
  refine ⟨⟨mt List.map_eq_nil_iff.mp hne, hnd.map (extLiftNode_injective hf),
    (List.isChain_map _).mpr (hch.imp fun _ _ h ↦ extLift_adj hf hinter hin h)⟩,
    ⟨u, by rw [List.head?_map, hu]; rfl⟩, ⟨f v, by rw [List.getLast?_map, hv]; rfl⟩⟩

private lemma extLift_isElemCycle {V U : Type*} [DecidableEq V] {net : FirstOrderNetwork V U}
    {ext : ExtendedNetwork V U} {f : V → ExtState ext.subsysDim} (hf : ∀ v, (f v).1 = v)
    (hinter : ∀ i j r c, ext.interMask i j r c = true)
    (hin : ∀ i s r, ext.inMask i s r = true) {Q : List (SystemNode V U)}
    (hQ : IsElemCycle net.systemDigraph Q) :
    IsElemCycle (ext.systemDigraph net) (Q.map (extLiftNode f)) := by
  refine ⟨mt List.map_eq_nil_iff.mp hQ.ne_nil, hQ.nodup.map (extLiftNode_injective hf),
    (List.isChain_map _).mpr (hQ.isChain.imp fun _ _ h ↦ extLift_adj hf hinter hin h), ?_⟩
  rw [List.getLast_map, List.head_map]
  exact extLift_adj hf hinter hin hQ.adj_getLast_head

/-- List of indices in `C.allPaths` of the stems and elementary cycles containing state `z`. -/
def StemCycleCover.pathIndices {V U : Type*} [DecidableEq V]
    (C : StemCycleCover V U) (z : V) : List (Fin C.allPaths.length) :=
  (List.finRange C.allPaths.length).filter fun idx ↦
    C.allPaths[idx].any fun
      | .inl x => decide (x = z)
      | .inr _ => false

/-- `idx` appears in `C.pathIndices z` if and only if `Sum.inl z` appears in `C.allPaths[idx]`. -/
theorem StemCycleCover.mem_pathIndices_iff {V U : Type*} [DecidableEq V]
    (C : StemCycleCover V U) (z : V) (idx : Fin C.allPaths.length) :
    idx ∈ C.pathIndices z ↔ Sum.inl z ∈ C.allPaths[idx] := by
  simp only [StemCycleCover.pathIndices, List.mem_filter, List.mem_finRange, true_and,
    List.any_eq_true]
  constructor
  · rintro ⟨w, hw, hdec⟩
    cases w with
    | inl x => simp only [decide_eq_true_eq] at hdec; exact hdec ▸ hw
    | inr _ => cases hdec
  · intro hz; exact ⟨.inl z, hz, by simp⟩

/-- `C.pathIndices z` is duplicate-free. -/
theorem StemCycleCover.pathIndices_nodup {V U : Type*} [DecidableEq V]
    (C : StemCycleCover V U) (z : V) : (C.pathIndices z).Nodup :=
  (List.nodup_finRange C.allPaths.length).filter _

/-- If `C` covers all state nodes, every state node `z` belongs to at least one path in `C`. -/
theorem StemCycleCover.pathIndices_length_pos {V U : Type*} [DecidableEq V]
    {C : StemCycleCover V U} (hcov : C.CoversAllStates) (z : V) :
    0 < (C.pathIndices z).length := by
  obtain ⟨P, hP, hzP⟩ := hcov z
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
  exact List.length_pos_of_mem ((C.mem_pathIndices_iff z ⟨i, hi⟩).mpr hzP)

/-- Homogeneous higher-order extension splitting each state node `z` into `(C.pathIndices z).length`
local coordinates with trivial internal dynamics (`isHetero := false`) and unrestricted masks. -/
@[expose] def splitExtension {V U : Type*} [DecidableEq V] (C : StemCycleCover V U) :
    ExtendedNetwork V U where
  subsysDim z := (C.pathIndices z).length - 1
  isHetero _ := false
  intraMask _ _ _ := true
  interMask _ _ _ _ := true
  inMask _ _ _ := true

@[simp] theorem splitExtension_subsysDim {V U : Type*} [DecidableEq V]
    (C : StemCycleCover V U) (z : V) :
    (splitExtension C).subsysDim z = (C.pathIndices z).length - 1 := rfl

@[simp] theorem splitExtension_isHetero {V U : Type*} [DecidableEq V]
    (C : StemCycleCover V U) (z : V) : (splitExtension C).isHetero z = false := rfl

@[simp] theorem splitExtension_intraMask {V U : Type*} [DecidableEq V]
    (C : StemCycleCover V U) (z : V) (r c : Fin ((splitExtension C).subsysDim z + 1)) :
    (splitExtension C).intraMask z r c = true := rfl

@[simp] theorem splitExtension_interMask {V U : Type*} [DecidableEq V]
    (C : StemCycleCover V U) (i j : V) (r : Fin ((splitExtension C).subsysDim i + 1))
    (c : Fin ((splitExtension C).subsysDim j + 1)) :
    (splitExtension C).interMask i j r c = true := rfl

@[simp] theorem splitExtension_inMask {V U : Type*} [DecidableEq V]
    (C : StemCycleCover V U) (i : V) (s : U) (r : Fin ((splitExtension C).subsysDim i + 1)) :
    (splitExtension C).inMask i s r = true := rfl

/-- `splitExtension C` has homogeneous trivial internal dynamics at every subsystem. -/
theorem splitExtension_isHomogeneous {V U : Type*} [DecidableEq V] (C : StemCycleCover V U) :
    (splitExtension C).IsHomogeneous := fun _ ↦ rfl

/-- When `C` covers all states, the local order of `z` in `splitExtension C` equals the number of
paths in `C` passing through `z`. -/
theorem splitExtension_order_eq {V U : Type*} [DecidableEq V]
    {C : StemCycleCover V U} (hcov : C.CoversAllStates) (z : V) :
    (splitExtension C).order z = (C.pathIndices z).length := by
  have hpos := C.pathIndices_length_pos hcov z
  change (splitExtension C).subsysDim z + 1 = (C.pathIndices z).length
  rw [splitExtension_subsysDim]; omega

/-- Local state coordinate assigned to path `idx` inside subsystem `z`. -/
def splitCoord {V U : Type*} [DecidableEq V] (C : StemCycleCover V U) (z : V)
    (idx : Fin C.allPaths.length) : Fin ((splitExtension C).subsysDim z + 1) :=
  ⟨if h : (C.pathIndices z).idxOf idx < (splitExtension C).subsysDim z + 1 then
      (C.pathIndices z).idxOf idx
    else 0,
    by split_ifs with h <;> [exact h; exact Nat.succ_pos _]⟩

/-- Node lift associated to path `idx` in `splitExtension C`. -/
def splitLiftNode {V U : Type*} [DecidableEq V] (C : StemCycleCover V U)
    (idx : Fin C.allPaths.length) :
    SystemNode V U → SystemNode (ExtState (splitExtension C).subsysDim) U
  | .inl z => .inl ⟨z, splitCoord C z idx⟩
  | .inr u => .inr u

@[simp] theorem splitLiftNode_inl {V U : Type*} [DecidableEq V] (C : StemCycleCover V U)
    (idx : Fin C.allPaths.length) (z : V) :
    splitLiftNode C idx (.inl z) = .inl ⟨z, splitCoord C z idx⟩ := by rfl

@[simp] theorem splitLiftNode_inr {V U : Type*} [DecidableEq V] (C : StemCycleCover V U)
    (idx : Fin C.allPaths.length) (u : U) :
    splitLiftNode C idx (.inr u) = .inr u := by rfl

/-- Lifted vertex sequence `C.allPaths[idx].map (splitLiftNode C idx)` in the extended digraph. -/
def splitLiftPath {V U : Type*} [DecidableEq V] (C : StemCycleCover V U)
    (idx : Fin C.allPaths.length) :
    List (SystemNode (ExtState (splitExtension C).subsysDim) U) :=
  C.allPaths[idx].map (splitLiftNode C idx)

/-- Definitional unfolding of `splitLiftPath`. -/
theorem splitLiftPath_def {V U : Type*} [DecidableEq V] (C : StemCycleCover V U)
    (idx : Fin C.allPaths.length) :
    splitLiftPath C idx = C.allPaths[idx].map (splitLiftNode C idx) := by rfl

private lemma splitCoord_val_eq_idxOf {V U : Type*} [DecidableEq V]
    {C : StemCycleCover V U} {z : V} {idx : Fin C.allPaths.length}
    (hz : Sum.inl z ∈ C.allPaths[idx]) :
    (splitCoord C z idx).1 = (C.pathIndices z).idxOf idx := by
  have hmem : idx ∈ C.pathIndices z := (C.mem_pathIndices_iff z idx).mpr hz
  have hlt := List.idxOf_lt_length_of_mem hmem
  have hpos := List.length_pos_of_mem hmem
  have hsub : (C.pathIndices z).idxOf idx < (splitExtension C).subsysDim z + 1 := by
    rw [splitExtension_subsysDim]; omega
  dsimp [splitCoord]
  exact dite_eq_left hsub

private lemma pathIndices_getElem_splitCoord {V U : Type*} [DecidableEq V]
    {C : StemCycleCover V U} {z : V} {idx : Fin C.allPaths.length}
    (hz : Sum.inl z ∈ C.allPaths[idx]) :
    ∃ hlt : (splitCoord C z idx).1 < (C.pathIndices z).length,
      (C.pathIndices z)[(splitCoord C z idx).1]'hlt = idx := by
  have hval := splitCoord_val_eq_idxOf hz
  have hlt : (splitCoord C z idx).1 < (C.pathIndices z).length :=
    hval ▸ List.idxOf_lt_length_of_mem ((C.mem_pathIndices_iff z idx).mpr hz)
  exact ⟨hlt, by simp only [hval, List.getElem_idxOf]⟩

private lemma splitLiftNode_eq_extLiftNode {V U : Type*} [DecidableEq V]
    (C : StemCycleCover V U) (idx : Fin C.allPaths.length) :
    splitLiftNode C idx = extLiftNode (fun v ↦ ⟨v, splitCoord C v idx⟩) := by
  funext w; cases w <;> rfl

private lemma splitWith_liftPath_isStem {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} {C : StemCycleCover V U} (hval : C.IsValidIn net.systemDigraph)
    (isHet : V → Bool) (i : Fin C.stems.length) :
    IsStem (({ splitExtension C with isHetero := isHet } : ExtendedNetwork V U).systemDigraph net)
      (splitLiftPath C (stemIdx C i)) := by
  rw [splitLiftPath_def, allPaths_stemIdx, splitLiftNode_eq_extLiftNode C (stemIdx C i)]
  exact extLift_isStem (fun _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (hval.1 C.stems[i] (List.getElem_mem i.isLt))

private lemma splitWith_liftPath_isElemCycle {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} {C : StemCycleCover V U} (hval : C.IsValidIn net.systemDigraph)
    (isHet : V → Bool) (j : Fin C.cycles.length) :
    IsElemCycle
      (({ splitExtension C with isHetero := isHet } : ExtendedNetwork V U).systemDigraph net)
      (splitLiftPath C (cycleIdx C j)) := by
  rw [splitLiftPath_def, allPaths_cycleIdx, splitLiftNode_eq_extLiftNode C (cycleIdx C j)]
  exact extLift_isElemCycle (fun _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (hval.2 C.cycles[j] (List.getElem_mem j.isLt))

/-- Each lifted stem in `splitExtension C` is a stem in `(splitExtension C).systemDigraph net`
preserving the input head. -/
theorem splitLiftPath_isStem {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} {C : StemCycleCover V U} (hval : C.IsValidIn net.systemDigraph)
    (i : Fin C.stems.length) :
    let idx : Fin C.allPaths.length :=
      ⟨i.1, by rw [allPaths_eq_append, List.length_append]; omega⟩
    IsStem ((splitExtension C).systemDigraph net) (splitLiftPath C idx) ∧
      ∀ u : U, C.stems[i].head? = some (.inr u) →
        (splitLiftPath C idx).head? = some (.inr u) := by
  refine ⟨splitWith_liftPath_isStem hval (fun _ ↦ false) i, fun u hu ↦ ?_⟩
  change (splitLiftPath C (stemIdx C i)).head? = some (.inr u)
  rw [splitLiftPath_def, allPaths_stemIdx C i, List.head?_map, hu]; rfl

/-- Each lifted cycle in `splitExtension C` is an elementary cycle in
`(splitExtension C).systemDigraph net`. -/
theorem splitLiftPath_isElemCycle {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} {C : StemCycleCover V U} (hval : C.IsValidIn net.systemDigraph)
    (j : Fin C.cycles.length) :
    let idx : Fin C.allPaths.length :=
      ⟨C.stems.length + j.1, by rw [allPaths_eq_append, List.length_append]; omega⟩
    IsElemCycle ((splitExtension C).systemDigraph net) (splitLiftPath C idx) :=
  splitWith_liftPath_isElemCycle hval (fun _ ↦ false) j

/-- Uniqueness of the lifted path containing a state vertex `Sum.inl q`. -/
theorem splitLiftPath_unique_state {V U : Type*} [DecidableEq V]
    {C : StemCycleCover V U} {q : ExtState (splitExtension C).subsysDim}
    {idx₁ idx₂ : Fin C.allPaths.length}
    (hq₁ : Sum.inl q ∈ splitLiftPath C idx₁) (hq₂ : Sum.inl q ∈ splitLiftPath C idx₂) :
    idx₁ = idx₂ := by
  rcases q with ⟨z, r⟩
  rw [splitLiftPath_def] at hq₁ hq₂
  obtain ⟨w₁, hw₁, h1⟩ := List.mem_map.mp hq₁
  obtain ⟨w₂, hw₂, h2⟩ := List.mem_map.mp hq₂
  cases w₁ with
  | inr _ => simp at h1
  | inl z₁ => cases w₂ with
    | inr _ => simp at h2
    | inl z₂ =>
      simp only [splitLiftNode_inl, Sum.inl.injEq] at h1 h2
      obtain ⟨hz₁, hr₁⟩ := Sigma.ext_iff.mp h1
      obtain ⟨hz₂, hr₂⟩ := Sigma.ext_iff.mp h2
      rcases hz₁.symm with rfl; rcases hz₂.symm with rfl
      have hsr : splitCoord C z idx₁ = splitCoord C z idx₂ :=
        (eq_of_heq hr₁).trans (eq_of_heq hr₂).symm
      obtain ⟨hlt₁, heq₁⟩ := pathIndices_getElem_splitCoord hw₁
      obtain ⟨hlt₂, heq₂⟩ := pathIndices_getElem_splitCoord hw₂
      rw [← heq₁, ← heq₂]
      congr 1; exact congrArg Fin.val hsr

/-- When `C` covers all states, every extended state vertex `q` belongs to `splitLiftPath C idx`
for the path index `idx = (C.pathIndices q.1)[q.2.1]`. -/
theorem splitLiftPath_covers_state {V U : Type*} [DecidableEq V]
    {C : StemCycleCover V U} (hcov : C.CoversAllStates)
    (q : ExtState (splitExtension C).subsysDim) :
    ∃ idx : Fin C.allPaths.length, Sum.inl q ∈ splitLiftPath C idx := by
  rcases q with ⟨z, ⟨r, hr⟩⟩
  have hpos := C.pathIndices_length_pos hcov z
  have hlen : r < (C.pathIndices z).length := by rw [splitExtension_subsysDim] at hr; omega
  let idx := (C.pathIndices z)[r]'hlen
  have hz_mem : Sum.inl z ∈ C.allPaths[idx] :=
    (C.mem_pathIndices_iff z idx).mp (List.getElem_mem hlen)
  have hidxOf : (C.pathIndices z).idxOf idx = r := by
    have hlt := List.idxOf_lt_length_of_mem (List.getElem_mem hlen)
    exact Fin.mk.inj ((List.nodup_iff_injective_getElem.mp (C.pathIndices_nodup z))
      (a₁ := ⟨(C.pathIndices z).idxOf idx, hlt⟩) (a₂ := ⟨r, hlen⟩) (List.getElem_idxOf hlt))
  have hcoord : splitCoord C z idx = ⟨r, hr⟩ :=
    Fin.ext (by rw [splitCoord_val_eq_idxOf hz_mem, hidxOf])
  refine ⟨idx, ?_⟩
  rw [splitLiftPath_def]
  exact List.mem_map.mpr ⟨.inl z, hz_mem, by rw [splitLiftNode_inl, hcoord]⟩

/-- Two lifted paths of distinct indices `idx₁ ≠ idx₂` are vertex-disjoint whenever they do not
both arise from stems sharing the same input node. -/
theorem splitLiftPath_disjoint_of_ne {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} {C : StemCycleCover V U} (hval : C.IsValidIn net.systemDigraph)
    {idx₁ idx₂ : Fin C.allPaths.length} (hne : idx₁ ≠ idx₂)
    (hdiff_in : ∀ (i₁ i₂ : Fin C.stems.length) (u : U),
      idx₁.1 = i₁.1 → idx₂.1 = i₂.1 →
        C.stems[i₁].head? = some (.inr u) → C.stems[i₂].head? = some (.inr u) → False) :
    List.Disjoint (splitLiftPath C idx₁) (splitLiftPath C idx₂) := by
  intro w hw₁ hw₂
  cases w with
  | inl q => exact hne (splitLiftPath_unique_state hw₁ hw₂)
  | inr t =>
    have hstem : ∀ idx : Fin C.allPaths.length, Sum.inr t ∈ splitLiftPath C idx →
        ∃ i : Fin C.stems.length, idx.1 = i.1 ∧ C.stems[i].head? = some (.inr t) := by
      intro idx hmem
      rw [splitLiftPath_def] at hmem
      obtain ⟨w₀, hw₀, hweq⟩ := List.mem_map.mp hmem
      have ht0 : Sum.inr t ∈ C.allPaths[idx] := by
        cases w₀ with
        | inl _ => simp at hweq
        | inr _ => simp only [splitLiftNode_inr, Sum.inr.injEq] at hweq; exact hweq ▸ hw₀
      by_cases hlt : idx.1 < C.stems.length
      · let i : Fin C.stems.length := ⟨idx.1, hlt⟩
        have hs : Sum.inr t ∈ C.stems[i] := by rwa [← allPaths_stemIdx C i]
        obtain ⟨u, _, _, _, hS⟩ := IsStem.eq_inr_cons_map_inl (hval.1 C.stems[i]
          (List.getElem_mem i.isLt))
        rw [hS] at hs
        rcases List.mem_cons.mp hs with h | h
        · exact ⟨i, rfl, by rw [hS, (Sum.inr.inj h).symm]; rfl⟩
        · obtain ⟨_, _, ⟨⟩⟩ := List.mem_map.mp h
      · have hj : idx.1 - C.stems.length < C.cycles.length := by
          have hlt' := idx.isLt.trans_eq (allPaths_length_eq C); omega
        let j : Fin C.cycles.length := ⟨idx.1 - C.stems.length, hj⟩
        have hidx_eq : idx = cycleIdx C j := Fin.ext (by dsimp [cycleIdx, j]; omega)
        rw [hidx_eq, allPaths_cycleIdx] at ht0
        obtain ⟨_, _, _, hxs⟩ := IsElemCycle.eq_map_inl (hval.2 C.cycles[j]
          (List.getElem_mem j.isLt))
        rw [hxs] at ht0; obtain ⟨_, _, ⟨⟩⟩ := List.mem_map.mp ht0
    obtain ⟨i₁, hi₁, hu₁⟩ := hstem idx₁ hw₁
    obtain ⟨i₂, hi₂, hu₂⟩ := hstem idx₂ hw₂
    exact hdiff_in i₁ i₂ t hi₁ hi₂ hu₁ hu₂

end CoverSplitting

/-! ### 2. Theorem 2 and Corollary 2: Homogeneous Control of X-Networks -/

section XNetworkControllability

/-- **Theorem 2** (`\label{thm:hoi}`, `paper.tex:311–347`): every X-network admits a homogeneous
extended network (`isHetero i = false` for all `i`) that is structurally controllable. -/
theorem FirstOrderNetwork.IsXNetwork.exists_homogeneous_isStructurallyControllable
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} (hX : net.IsXNetwork) :
    ∃ ext : ExtendedNetwork V U, ext.IsHomogeneous ∧ ext.IsStructurallyControllable net := by
  obtain ⟨hacc, _, C, _, _, hval, hcov, _, hnosame⟩ := hX
  let ext := splitExtension C
  let liftedStems := (List.finRange C.stems.length).map (fun i ↦ splitLiftPath C (stemIdx C i))
  let liftedCycles := (List.finRange C.cycles.length).map (fun j ↦ splitLiftPath C (cycleIdx C j))
  let C' : StemCycleCover (ExtState ext.subsysDim) U := ⟨liftedStems, liftedCycles⟩
  have hC'_val : C'.IsValidIn (ext.systemDigraph net) := by
    refine ⟨fun S' hS' ↦ ?_, fun Q' hQ' ↦ ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hS'; exact (splitLiftPath_isStem hval i).1
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hQ'; exact splitLiftPath_isElemCycle hval j
  have hC'_disj : C'.IsVertexDisjoint := by
    let idxList := (List.finRange C.stems.length).map (stemIdx C) ++
      (List.finRange C.cycles.length).map (cycleIdx C)
    have hidx_nd : idxList.Nodup := by
      refine List.nodup_append.mpr ⟨(List.nodup_finRange _).map fun a b h ↦
        Fin.ext (Fin.mk.inj h), (List.nodup_finRange _).map fun a b h ↦
        Fin.ext (Nat.add_left_cancel (Fin.mk.inj h)), fun idx₁ h₁ idx₂ h₂ heq ↦ ?_⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h₂
      have := congrArg Fin.val heq; dsimp [stemIdx, cycleIdx] at this; omega
    have hall : C'.allPaths = idxList.map (splitLiftPath C) := by
      change liftedStems ++ liftedCycles = _
      simp only [idxList, List.map_append, List.map_map, Function.comp_def, liftedStems,
        liftedCycles]
    change C'.allPaths.Pairwise List.Disjoint
    rw [hall, List.pairwise_map]
    exact hidx_nd.imp fun {idx₁ idx₂} hne ↦
      splitLiftPath_disjoint_of_ne hval hne fun i₁ i₂ u hi₁ hi₂ hu₁ hu₂ ↦ hnosame
        ⟨i₁, i₂, u, fun h ↦ hne (Fin.ext (hi₁.trans ((congrArg Fin.val h).trans hi₂.symm))),
          hu₁, hu₂⟩
  have hC'_cov : C'.CoversAllStates := by
    intro q
    obtain ⟨idx, hq⟩ := splitLiftPath_covers_state hcov q
    by_cases hlt : idx.1 < C.stems.length
    · exact ⟨splitLiftPath C idx, List.mem_append_left _ (List.mem_map.mpr
        ⟨⟨idx.1, hlt⟩, List.mem_finRange _, rfl⟩), hq⟩
    · have hj : idx.1 - C.stems.length < C.cycles.length := by
        have hlt' := idx.isLt.trans_eq (allPaths_length_eq C); omega
      have hidx_eq : cycleIdx C ⟨idx.1 - C.stems.length, hj⟩ = idx :=
        Fin.ext (by dsimp [cycleIdx]; omega)
      exact ⟨splitLiftPath C idx, List.mem_append_right _ (List.mem_map.mpr
        ⟨⟨idx.1 - C.stems.length, hj⟩, List.mem_finRange _, by rw [hidx_eq]⟩), hq⟩
  have hacc_ext : (ext.toStructuredSystem net).IsInputAccessible :=
    ext.isInputAccessible_of_masks hacc (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  exact ⟨ext, splitExtension_isHomogeneous C,
    ((ext.toStructuredSystem net).isStructurallyControllable_iff_exists_cover hacc_ext).mpr
      ⟨C', hC'_val, hC'_disj, hC'_cov⟩⟩

/-- **Corollary 2** (`paper.tex:350–352`): every X-network admits a homogeneous extended network
that is both structurally controllable and structurally output controllable. -/
theorem FirstOrderNetwork.IsXNetwork.exists_homogeneous_isStructurallyOutputControllable
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} (hX : net.IsXNetwork) :
    ∃ ext : ExtendedNetwork V U,
      ext.IsHomogeneous ∧ ext.IsStructurallyControllable net ∧
        ext.IsStructurallyOutputControllable net := by
  obtain ⟨ext, hhom, hctrl⟩ := hX.exists_homogeneous_isStructurallyControllable
  exact ⟨ext, hhom, hctrl,
    ExtendedNetwork.isStructurallyOutputControllable_of_isStructurallyControllable hctrl⟩

end XNetworkControllability

/-! ### 3. Corollary 3: Unbounded Advantage `Δ → ∞` on Stem-Cycle X-Networks -/

section UnboundedAdvantage

/-- Explicit family of X-networks on `2 * m + 1` states (`Fin (2 * m + 1)`) and one input
(`Fin 1`): input `0` drives state `0`, a stem runs `0 → 1 → ⋯ → m`, and a cycle runs
`0 → m + 1 → ⋯ → 2 * m → 0`. -/
def stemCycleXNetwork (m : ℕ) : FirstOrderNetwork (Fin (2 * m + 1)) (Fin 1) where
  adj j i :=
    decide ((j.1 < m ∧ i.1 = j.1 + 1) ∨
      (j.1 = 0 ∧ i.1 = m + 1) ∨
      (m + 1 ≤ j.1 ∧ j.1 < 2 * m ∧ i.1 = j.1 + 1) ∨
      (j.1 = 2 * m ∧ i.1 = 0))
  inputAdj _ i := decide (i.1 = 0)

/-- Homogeneous extended network for `stemCycleXNetwork m`: only subsystem `0` is upgraded to
second-order (`subsysDim 0 = 1`), all other subsystems stay first-order (`subsysDim = 0`), and all
internal dynamics remain trivial (`isHetero := false`). -/
def stemCycleExtension (m : ℕ) : ExtendedNetwork (Fin (2 * m + 1)) (Fin 1) where
  subsysDim v := if v.1 = 0 then 1 else 0
  isHetero _ := false
  intraMask _ _ _ := true
  interMask _ _ _ _ := true
  inMask _ _ _ := true

@[simp] theorem stemCycleExtension_isHomogeneous (m : ℕ) :
    (stemCycleExtension m).IsHomogeneous := fun _ ↦ rfl

/-- `stemCycleExtension m` modifies exactly one subsystem (`v = 0`), so `Ŝ = 1`. -/
theorem stemCycleExtension_higherOrderCount (m : ℕ) :
    (stemCycleExtension m).higherOrderCount = 1 := by
  have hfilt : (Finset.univ.filter fun v : Fin (2 * m + 1) ↦
      0 < (stemCycleExtension m).subsysDim v) = {0} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    change (0 < if v.1 = 0 then 1 else 0) ↔ v = 0
    by_cases hv : v.1 = 0 <;> simp [Fin.ext_iff, hv]
  change (Finset.univ.filter fun v : Fin (2 * m + 1) ↦
    0 < (stemCycleExtension m).subsysDim v).card = 1
  rw [hfilt, Finset.card_singleton]

private lemma stemCycle_adj_iff {m : ℕ} (hm : 1 ≤ m) (j i : Fin (2 * m + 1)) :
    (stemCycleXNetwork m).systemDigraph.Adj (.inl j) (.inl i) ↔
      (j.1 < m ∧ i.1 = j.1 + 1) ∨
      (j.1 = 0 ∧ i.1 = m + 1) ∨
      (m + 1 ≤ j.1 ∧ j.1 < 2 * m ∧ i.1 = j.1 + 1) ∨
      (j.1 = 2 * m ∧ i.1 = 0) := by
  rw [firstOrder_adj_inl_inl]
  change _ ∧ decide _ = true ↔ _
  rw [decide_eq_true_eq]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  cases heq
  rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega

private lemma stemCycle_input_adj_iff (m : ℕ) (s : Fin 1) (i : Fin (2 * m + 1)) :
    (stemCycleXNetwork m).systemDigraph.Adj (.inr s) (.inl i) ↔ i.1 = 0 := by
  change decide (i.1 = 0) = true ↔ i.1 = 0
  rw [decide_eq_true_eq]

private lemma stemCycle_stemBranch_isStem {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (hk : k ≤ m) :
    let S : List (SystemNode (Fin (2 * m + 1)) (Fin 1)) :=
      .inr 0 :: (List.finRange (k + 1)).map fun t ↦ .inl ⟨t.1, by omega⟩
    IsStem (stemCycleXNetwork m).systemDigraph S ∧ S.getLast? = some (.inl ⟨k, by omega⟩) := by
  intro S
  have hnd : S.Nodup := List.nodup_cons.mpr ⟨by simp, (List.nodup_finRange _).map
    fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val (Sum.inl.inj h))⟩
  have hch : S.IsChain (stemCycleXNetwork m).systemDigraph.Adj := by
    rw [List.isChain_iff_getElem]
    intro t ht
    simp only [S, List.length_cons, List.length_map, List.length_finRange] at ht
    cases t with
    | zero =>
      simp only [S, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map,
        List.getElem_finRange, Fin.val_cast]
      exact (stemCycle_input_adj_iff m 0 _).mpr rfl
    | succ t' =>
      simp only [S, List.getElem_cons_succ, List.getElem_map, List.getElem_finRange,
        Fin.val_cast]
      exact (stemCycle_adj_iff hm _ _).mpr (.inl ⟨by dsimp; omega, by dsimp⟩)
  have hne : ((List.finRange (k + 1)).map fun t : Fin (k + 1) ↦
      (.inl ⟨t.1, by omega⟩ : SystemNode (Fin (2 * m + 1)) (Fin 1))) ≠ [] := by simp
  have hlast : S.getLast? = some (.inl ⟨k, by omega⟩) := by
    simp only [S, List.getLast?_cons_of_ne_nil hne, List.getLast?_eq_some_getLast hne,
      List.getLast_eq_getElem, List.length_map, List.length_finRange, Nat.add_sub_cancel,
      List.getElem_map, List.getElem_finRange, Fin.val_cast]
  exact ⟨⟨⟨List.cons_ne_nil _ _, hnd, hch⟩, ⟨0, rfl⟩, ⟨_, hlast⟩⟩, hlast⟩

private lemma stemCycle_cycleBranch_isStem {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (hk : k < m) :
    let S : List (SystemNode (Fin (2 * m + 1)) (Fin 1)) :=
      .inr 0 :: .inl 0 :: (List.finRange (k + 1)).map fun t ↦ .inl ⟨m + 1 + t.1, by omega⟩
    IsStem (stemCycleXNetwork m).systemDigraph S ∧
      S.getLast? = some (.inl ⟨m + 1 + k, by omega⟩) := by
  intro S
  have hnd : S.Nodup := List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr
    ⟨by rintro h; obtain ⟨a, _, ha⟩ := List.mem_map.mp h
        have := congrArg Fin.val (Sum.inl.inj ha); dsimp at this; omega,
     (List.nodup_finRange _).map fun a b h ↦
        Fin.ext (by have := congrArg Fin.val (Sum.inl.inj h); dsimp at this; omega)⟩⟩
  have hch : S.IsChain (stemCycleXNetwork m).systemDigraph.Adj := by
    rw [List.isChain_iff_getElem]
    intro t ht
    simp only [S, List.length_cons, List.length_map, List.length_finRange] at ht
    rcases t with _ | _ | t'
    · simp only [S, List.getElem_cons_zero, List.getElem_cons_succ]
      exact (stemCycle_input_adj_iff m 0 0).mpr rfl
    · simp only [S, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map,
        List.getElem_finRange, Fin.val_cast]
      exact (stemCycle_adj_iff hm _ _).mpr (.inr (.inl ⟨rfl, rfl⟩))
    · simp only [S, List.getElem_cons_succ, List.getElem_map, List.getElem_finRange,
        Fin.val_cast]
      exact (stemCycle_adj_iff hm _ _).mpr
        (.inr (.inr (.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)))
  have hne : (.inl 0 :: (List.finRange (k + 1)).map fun t : Fin (k + 1) ↦
      (.inl ⟨m + 1 + t.1, by omega⟩ : SystemNode (Fin (2 * m + 1)) (Fin 1))) ≠ [] := by simp
  have hlast : S.getLast? = some (.inl ⟨m + 1 + k, by omega⟩) := by
    simp only [S, List.getLast?_cons_of_ne_nil hne, List.getLast?_eq_some_getLast hne,
      List.getLast_eq_getElem, List.length_cons, List.length_map, List.length_finRange,
      Nat.add_sub_cancel, List.getElem_cons_succ, List.getElem_map, List.getElem_finRange,
      Fin.val_cast]
  exact ⟨⟨⟨List.cons_ne_nil _ _, hnd, hch⟩, ⟨0, rfl⟩, ⟨_, hlast⟩⟩, hlast⟩

/-- `stemCycleXNetwork m` is input-accessible for every `1 ≤ m`. -/
theorem stemCycleXNetwork_isInputAccessible {m : ℕ} (hm : 1 ≤ m) :
    (stemCycleXNetwork m).IsInputAccessible := by
  intro v
  by_cases hvm : v.1 ≤ m
  · obtain ⟨hS, hlast⟩ := stemCycle_stemBranch_isStem hm v.1 hvm
    exact ⟨_, hS, by simpa [Fin.ext_iff] using hlast⟩
  · obtain ⟨hS, hlast⟩ := stemCycle_cycleBranch_isStem hm (v.1 - (m + 1)) (by omega)
    exact ⟨_, hS, by simpa [Fin.ext_iff, show m + 1 + (v.1 - (m + 1)) = v.1 by omega] using hlast⟩

private lemma stemCycle_elemCycle_isElemCycle {m : ℕ} (hm : 1 ≤ m) :
    let Q : List (SystemNode (Fin (2 * m + 1)) (Fin 1)) :=
      .inl 0 :: (List.finRange m).map fun t ↦ .inl ⟨m + 1 + t.1, by omega⟩
    IsElemCycle (stemCycleXNetwork m).systemDigraph Q := by
  intro Q
  have hnd : Q.Nodup := List.nodup_cons.mpr
    ⟨by rintro h; obtain ⟨a, _, ha⟩ := List.mem_map.mp h
        have := congrArg Fin.val (Sum.inl.inj ha); dsimp at this; omega,
     (List.nodup_finRange _).map fun a b h ↦
        Fin.ext (by have := congrArg Fin.val (Sum.inl.inj h); dsimp at this; omega)⟩
  have hch : Q.IsChain (stemCycleXNetwork m).systemDigraph.Adj := by
    rw [List.isChain_iff_getElem]
    intro t ht
    simp only [Q, List.length_cons, List.length_map, List.length_finRange] at ht
    cases t with
    | zero =>
      simp only [Q, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map,
        List.getElem_finRange, Fin.val_cast]
      exact (stemCycle_adj_iff hm _ _).mpr (.inr (.inl ⟨rfl, rfl⟩))
    | succ t' =>
      simp only [Q, List.getElem_cons_succ, List.getElem_map, List.getElem_finRange,
        Fin.val_cast]
      exact (stemCycle_adj_iff hm _ _).mpr
        (.inr (.inr (.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)))
  refine ⟨List.cons_ne_nil _ _, hnd, hch, ?_⟩
  have hne : ((List.finRange m).map fun t : Fin m ↦
      (.inl ⟨m + 1 + t.1, by omega⟩ : SystemNode (Fin (2 * m + 1)) (Fin 1))) ≠ [] := by
    simp; omega
  rw [show Q.getLast (List.cons_ne_nil _ _) = ((List.finRange m).map fun t : Fin m ↦
      (.inl ⟨m + 1 + t.1, by omega⟩ : SystemNode (Fin (2 * m + 1)) (Fin 1))).getLast hne from
    List.getLast_cons hne, List.getLast_eq_getElem]
  simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange,
    Fin.val_cast]
  exact (stemCycle_adj_iff hm _ _).mpr (.inr (.inr (.inr ⟨by dsimp; omega, rfl⟩)))

private lemma stemCycle_stem_branch_chain {m : ℕ} (hm : 1 ≤ m) (ys : List (Fin (2 * m + 1)))
    (y₀ : Fin (2 * m + 1)) (hy₀ : 1 ≤ y₀.1 ∧ y₀.1 ≤ m)
    (hch : (y₀ :: ys).IsChain
      (fun a b ↦ (stemCycleXNetwork m).systemDigraph.Adj (.inl a) (.inl b))) :
    ∀ v ∈ y₀ :: ys, v.1 ≤ m := by
  induction ys generalizing y₀ with
  | nil => intro v hv; rw [List.mem_singleton] at hv; exact hv ▸ hy₀.2
  | cons b bs ih =>
    intro v hv; rw [List.isChain_cons_cons] at hch
    have hb : 1 ≤ b.1 ∧ b.1 ≤ m := by
      rcases (stemCycle_adj_iff hm y₀ b).mp hch.1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
        omega
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact hy₀.2
    · exact ih b hb hch.2 v hv'

private lemma stemCycle_cycle_branch_chain {m : ℕ} (hm : 1 ≤ m) (ys : List (Fin (2 * m + 1)))
    (y₀ : Fin (2 * m + 1)) (hy₀ : m + 1 ≤ y₀.1) (h0n : (0 : Fin (2 * m + 1)) ∉ y₀ :: ys)
    (hch : (y₀ :: ys).IsChain
      (fun a b ↦ (stemCycleXNetwork m).systemDigraph.Adj (.inl a) (.inl b))) :
    ∀ v ∈ y₀ :: ys, m + 1 ≤ v.1 := by
  induction ys generalizing y₀ with
  | nil => intro v hv; rw [List.mem_singleton] at hv; exact hv ▸ hy₀
  | cons b bs ih =>
    intro v hv; rw [List.isChain_cons_cons] at hch
    have hb0 : b.1 ≠ 0 := fun h ↦ h0n (Fin.val_eq_zero_iff.mp h ▸
      List.mem_cons_of_mem _ List.mem_cons_self)
    have hb : m + 1 ≤ b.1 := by
      rcases (stemCycle_adj_iff hm y₀ b).mp hch.1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ <;>
        omega
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact hy₀
    · exact ih b hb (fun h ↦ h0n (List.mem_cons_of_mem _ h)) hch.2 v hv'

private lemma stemCycle_stem_mem_zero_and_branch {m : ℕ} (hm : 1 ≤ m)
    {S : List (SystemNode (Fin (2 * m + 1)) (Fin 1))}
    (hS : IsStem (stemCycleXNetwork m).systemDigraph S) :
    Sum.inl (0 : Fin (2 * m + 1)) ∈ S ∧
      ((∀ v : Fin (2 * m + 1), Sum.inl v ∈ S → v.1 ≤ m) ∨
        (∀ v : Fin (2 * m + 1), Sum.inl v ∈ S → v.1 = 0 ∨ m + 1 ≤ v.1)) := by
  obtain ⟨u, xs, hxs_ne, hxs_nd, rfl⟩ := IsStem.eq_inr_cons_map_inl hS
  have hch := hS.1.isChain
  cases xs with
  | nil => exact (hxs_ne rfl).elim
  | cons x₀ rest =>
    rw [List.map_cons, List.isChain_cons_cons] at hch
    have hx₀ : x₀ = 0 := Fin.val_eq_zero_iff.mp ((stemCycle_input_adj_iff m u x₀).mp hch.1)
    subst hx₀; refine ⟨by simp, ?_⟩
    cases rest with
    | nil =>
      left; intro v hv
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h | h
      · cases h
      · rcases Sum.inl.inj h with rfl; simp
    | cons x₁ rest' =>
      have hch_x : ((0 : Fin (2 * m + 1)) :: x₁ :: rest').IsChain
          (fun a b ↦ (stemCycleXNetwork m).systemDigraph.Adj (.inl a) (.inl b)) :=
        (List.isChain_map Sum.inl).mp hch.2
      rcases (stemCycle_adj_iff hm 0 x₁).mp (List.isChain_cons_cons.mp hch_x).1 with
          ⟨_, hx₁⟩ | ⟨_, hx₁⟩ | ⟨_, _⟩ | ⟨_, _⟩
      · left
        have htail := stemCycle_stem_branch_chain hm rest' x₁ ⟨by simp at hx₁; omega,
          by simp at hx₁; omega⟩ (List.isChain_cons_cons.mp hch_x).2
        intro v hv
        rcases List.mem_cons.mp hv with h | h
        · cases h
        · obtain ⟨w, hw, hweq⟩ := List.mem_map.mp h
          rcases Sum.inl.inj hweq with rfl
          rcases List.mem_cons.mp hw with rfl | hw' <;> [simp; exact htail _ hw']
      · right
        have htail := stemCycle_cycle_branch_chain hm rest' x₁ (by omega)
          (List.nodup_cons.mp hxs_nd).1 (List.isChain_cons_cons.mp hch_x).2
        intro v hv
        rcases List.mem_cons.mp hv with h | h
        · cases h
        · obtain ⟨w, hw, hweq⟩ := List.mem_map.mp h
          rcases Sum.inl.inj hweq with rfl
          rcases List.mem_cons.mp hw with rfl | hw' <;> [exact .inl rfl; exact .inr (htail _ hw')]
      · exact (by simp at * : False).elim
      · exact (by simp at *; omega : False).elim

private lemma stemCycle_cycle_mem_zero_and_branch {m : ℕ} (hm : 1 ≤ m)
    {Q : List (SystemNode (Fin (2 * m + 1)) (Fin 1))}
    (hQ : IsElemCycle (stemCycleXNetwork m).systemDigraph Q) :
    Sum.inl (0 : Fin (2 * m + 1)) ∈ Q ∧
      ∀ v : Fin (2 * m + 1), Sum.inl v ∈ Q → v.1 = 0 ∨ m + 1 ≤ v.1 := by
  classical
  obtain ⟨xs, hxs_ne, _, rfl⟩ := IsElemCycle.eq_map_inl hQ
  have hxs_adj : ∀ x ∈ xs, ∃ y ∈ xs,
      (stemCycleXNetwork m).systemDigraph.Adj (.inl x) (.inl y) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    by_cases hlast : k + 1 < xs.length
    · exact ⟨xs[k + 1], List.getElem_mem hlast,
        List.isChain_iff_getElem.mp ((List.isChain_map Sum.inl).mp hQ.isChain) k hlast⟩
    · have hkl : k = xs.length - 1 := by omega
      have hadj := hQ.adj_getLast_head
      rw [List.getLast_map, List.head_map, List.getLast_eq_getElem,
        List.head_eq_getElem_zero] at hadj
      exact ⟨xs[0]'(List.length_pos_iff.mpr hxs_ne),
        List.getElem_mem (List.length_pos_iff.mpr hxs_ne), by simpa [hkl] using hadj⟩
  have hno_stem : ∀ v ∈ xs, ¬ (1 ≤ v.1 ∧ v.1 ≤ m) := by
    intro v hv ⟨h1, h2⟩
    let S₁ := xs.toFinset.filter fun x ↦ 1 ≤ x.1 ∧ x.1 ≤ m
    obtain ⟨x₀, hx₀, hx₀_max⟩ := Finset.exists_max_image S₁ (fun x ↦ x.1)
      ⟨v, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv, h1, h2⟩⟩
    obtain ⟨hx₀_xs, _, _⟩ := Finset.mem_filter.mp hx₀
    obtain ⟨y, hy, hadj⟩ := hxs_adj x₀ (List.mem_toFinset.mp hx₀_xs)
    rcases (stemCycle_adj_iff hm x₀ y).mp hadj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩
    · have hle := hx₀_max y (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hy, by omega, by omega⟩)
      omega
    · omega
    · omega
    · omega
  have h0_xs : (0 : Fin (2 * m + 1)) ∈ xs := by
    by_contra h0n
    have hge : ∀ x ∈ xs, m + 1 ≤ x.1 := fun x hx ↦ by
      have hns := hno_stem x hx
      have hne0 : x.1 ≠ 0 := fun h ↦ h0n ((Fin.val_eq_zero_iff.mp h) ▸ hx)
      omega
    have hne_fin : xs.toFinset.Nonempty := by
      cases xs with | nil => exact (hxs_ne rfl).elim | cons a _ => exact ⟨a, by simp⟩
    obtain ⟨x₀, hx₀, hx₀_max⟩ := Finset.exists_max_image xs.toFinset (fun x ↦ x.1) hne_fin
    obtain ⟨y, hy, hadj⟩ := hxs_adj x₀ (List.mem_toFinset.mp hx₀)
    have := hge x₀ (List.mem_toFinset.mp hx₀)
    rcases (stemCycle_adj_iff hm x₀ y).mp hadj with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, hy0⟩
    · omega
    · omega
    · have hle := hx₀_max y (List.mem_toFinset.mpr hy); omega
    · exact h0n ((Fin.val_eq_zero_iff.mp hy0) ▸ hy)
  refine ⟨List.mem_map.mpr ⟨0, h0_xs, rfl⟩, fun v hv ↦ ?_⟩
  obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hv
  rcases Sum.inl.inj hweq with rfl
  have hns := hno_stem _ hw; omega

/-- Exact maximum disjoint cover size `m + 1` of `stemCycleXNetwork m` (`1 ≤ m`). -/
theorem stemCycleXNetwork_maxDisjointCoverSize {m : ℕ} (hm : 1 ≤ m) :
    (stemCycleXNetwork m).toStructuredSystem.maxDisjointCoverSize = m + 1 := by
  classical
  have hcard₁ : (Finset.univ.filter fun v : Fin (2 * m + 1) ↦ v.1 ≤ m).card = m + 1 := by
    have heq : (Finset.univ.filter fun v : Fin (2 * m + 1) ↦ v.1 ≤ m) =
        Finset.univ.image (fun k : Fin (m + 1) ↦ (⟨k.1, by omega⟩ : Fin (2 * m + 1))) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hv ↦ ⟨⟨v.1, Nat.lt_succ_of_le hv⟩, Fin.ext rfl⟩,
        by rintro ⟨k, rfl⟩; exact Nat.lt_succ_iff.mp k.isLt⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (Fin.mk.inj h))]; simp
  apply le_antisymm
  · obtain ⟨Z, ⟨C, hval, hdisj, hcov⟩, hZcard⟩ :=
      (stemCycleXNetwork m).toStructuredSystem.exists_disjointCoverable_card_eq
    rw [← hZcard]
    have h0_mem : ∀ P ∈ C.allPaths, Sum.inl (0 : Fin (2 * m + 1)) ∈ P := fun P hP ↦
      (List.mem_append.mp hP).elim
        (fun h ↦ (stemCycle_stem_mem_zero_and_branch hm (hval.1 P h)).1)
        (fun h ↦ (stemCycle_cycle_mem_zero_and_branch hm (hval.2 P h)).1)
    have hlen_le : C.allPaths.length ≤ 1 := by
      by_contra hgt
      exact (List.pairwise_iff_getElem.mp hdisj) 0 1 (by omega) (by omega) (by omega)
        (h0_mem _ (List.getElem_mem (by omega))) (h0_mem _ (List.getElem_mem (by omega)))
    have hcard₂ : (Finset.univ.filter fun v : Fin (2 * m + 1) ↦ v.1 = 0 ∨ m + 1 ≤ v.1).card ≤
        m + 1 := by
      let g : Fin (m + 1) → Fin (2 * m + 1) :=
        fun k ↦ if k.1 = 0 then 0 else ⟨m + k.1, by omega⟩
      have hginj : Function.Injective g := fun a b h ↦ by
        dsimp only [g] at h; split_ifs at h with ha hb
        · exact Fin.ext (by omega)
        · have hv := congrArg Fin.val h; simp at hv; omega
        · have hv := congrArg Fin.val h; simp at hv; omega
        · have hv := Fin.mk.inj h; exact Fin.ext (by omega)
      have hsub : (Finset.univ.filter fun v : Fin (2 * m + 1) ↦ v.1 = 0 ∨ m + 1 ≤ v.1) ⊆
          Finset.univ.image g := fun v hv ↦ by
        rcases (Finset.mem_filter.mp hv).2 with h0 | hge
        · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [g, Fin.val_eq_zero_iff.mp h0]⟩
        · refine Finset.mem_image.mpr ⟨⟨v.1 - m, by omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
          exact Fin.ext (by dsimp; omega)
      exact (Finset.card_le_card hsub).trans (by
        rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin])
    cases hP : C.allPaths with
    | nil =>
      have hZ0 : Z = ∅ := Finset.eq_empty_of_forall_notMem fun v hv ↦ by
        obtain ⟨P, hPmem, _⟩ := hcov v hv; rw [hP] at hPmem; cases hPmem
      simp [hZ0]
    | cons P rest =>
      have hrest : rest = [] := by
        have hlen' : (P :: rest).length ≤ 1 := hP ▸ hlen_le
        cases rest with | nil => rfl | cons _ _ => simp at hlen'
      subst hrest
      have hZ_sub : ∀ v ∈ Z, Sum.inl v ∈ P := fun v hv ↦ by
        obtain ⟨P', hP', hvP'⟩ := hcov v hv; rw [hP, List.mem_singleton] at hP'; exact hP' ▸ hvP'
      rcases List.mem_append.mp (hP ▸ List.mem_cons_self : P ∈ C.allPaths) with hS | hQ
      · rcases (stemCycle_stem_mem_zero_and_branch hm (hval.1 P hS)).2 with hle | hge
        · exact (Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ v, hle v (hZ_sub v hv)⟩).trans hcard₁.le
        · exact (Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ v, hge v (hZ_sub v hv)⟩).trans hcard₂
      · exact (Finset.card_le_card fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v,
          (stemCycle_cycle_mem_zero_and_branch hm (hval.2 P hQ)).2 v (hZ_sub v hv)⟩).trans hcard₂
  · obtain ⟨hS, _⟩ := stemCycle_stemBranch_isStem hm m le_rfl
    let S : List (SystemNode (Fin (2 * m + 1)) (Fin 1)) :=
      .inr 0 :: (List.finRange (m + 1)).map fun t ↦ .inl ⟨t.1, by omega⟩
    let Z : Finset (Fin (2 * m + 1)) := Finset.univ.filter fun v ↦ v.1 ≤ m
    have hZcov : (stemCycleXNetwork m).toStructuredSystem.IsDisjointCoverable Z :=
      ⟨⟨[S], []⟩, ⟨fun P hP ↦ by rw [List.mem_singleton] at hP; exact hP ▸ hS,
        fun _ hQ ↦ by cases hQ⟩, List.pairwise_singleton _ _, fun v hv ↦
        ⟨S, List.mem_append_left [] (List.mem_singleton.mpr rfl),
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v.1, Nat.lt_succ_of_le
            (Finset.mem_filter.mp hv).2⟩, List.mem_finRange _, congrArg Sum.inl (Fin.ext rfl)⟩)⟩⟩
    exact hcard₁ ▸ (stemCycleXNetwork m).toStructuredSystem.card_le_maxDisjointCoverSize hZcov

/-- `stemCycleXNetwork m` is an X-network for every `1 ≤ m`. -/
theorem stemCycleXNetwork_isXNetwork {m : ℕ} (hm : 1 ≤ m) :
    (stemCycleXNetwork m).IsXNetwork := by
  have hacc := stemCycleXNetwork_isInputAccessible hm
  have hmax := stemCycleXNetwork_maxDisjointCoverSize hm
  have hnot_ctrl : ¬ (stemCycleXNetwork m).IsStructurallyControllable := by
    intro hctrl
    have hctrl' : (stemCycleXNetwork m).toStructuredSystem.IsStructurallyControllable := hctrl
    rw [StructuredSystem.isStructurallyControllable_iff_genericControllabilityDim_eq,
      (stemCycleXNetwork m).toStructuredSystem.genericControllabilityDim_eq_maxDisjointCoverSize
        hacc, hmax, Fintype.card_fin] at hctrl'
    omega
  let S : List (SystemNode (Fin (2 * m + 1)) (Fin 1)) :=
    .inr 0 :: (List.finRange (m + 1)).map fun t ↦ .inl ⟨t.1, by omega⟩
  let Q : List (SystemNode (Fin (2 * m + 1)) (Fin 1)) :=
    .inl 0 :: (List.finRange m).map fun t ↦ .inl ⟨m + 1 + t.1, by omega⟩
  let C : StemCycleCover (Fin (2 * m + 1)) (Fin 1) := ⟨[S], [Q]⟩
  refine ⟨hacc, hnot_ctrl, C, List.nodup_singleton S, List.nodup_singleton Q,
    ⟨fun P hP ↦ by
      rw [List.mem_singleton] at hP
      exact hP ▸ (stemCycle_stemBranch_isStem hm m le_rfl).1,
     fun R hR ↦ by
       rw [List.mem_singleton] at hR
       exact hR ▸ stemCycle_elemCycle_isElemCycle hm⟩,
    fun v ↦ ?_, ?_, ?_⟩
  · by_cases hvm : v.1 ≤ m
    · exact ⟨S, List.mem_append_left [Q] (List.mem_singleton.mpr rfl),
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v.1, Nat.lt_succ_of_le hvm⟩,
          List.mem_finRange _, congrArg Sum.inl (Fin.ext rfl)⟩)⟩
    · exact ⟨Q, List.mem_append_right [S] (List.mem_singleton.mpr rfl),
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v.1 - (m + 1), by omega⟩,
          List.mem_finRange _, congrArg Sum.inl (Fin.ext (by dsimp; omega))⟩)⟩
  · refine .inl ⟨S, List.mem_singleton.mpr rfl, Q, List.mem_singleton.mpr rfl, .inl 0, ?_,
      List.mem_cons_self⟩
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨0, Nat.succ_pos _⟩, List.mem_finRange _, rfl⟩)
  · rintro ⟨i, j, _, hij, _, _⟩
    have hi : i.1 < 1 := i.isLt
    have hj : j.1 < 1 := j.isLt
    exact hij (Fin.ext (by omega))

/-- Minimum first-order heterogeneous count for `stemCycleXNetwork m` (`1 ≤ m`) equals `m`. -/
theorem stemCycleXNetwork_minFirstOrderHeteroCount {m : ℕ} (hm : 1 ≤ m) :
    (stemCycleXNetwork m).minFirstOrderHeteroCount = m := by
  rw [(stemCycleXNetwork m).minFirstOrderHeteroCount_eq (stemCycleXNetwork_isInputAccessible hm),
    stemCycleXNetwork_maxDisjointCoverSize hm, Fintype.card_fin]
  omega

/-- `stemCycleExtension m` makes `stemCycleXNetwork m` structurally controllable and structurally
output controllable for every `1 ≤ m`. -/
theorem stemCycleExtension_isStructurallyControllable {m : ℕ} (hm : 1 ≤ m) :
    (stemCycleExtension m).IsStructurallyControllable (stemCycleXNetwork m) ∧
      (stemCycleExtension m).IsStructurallyOutputControllable (stemCycleXNetwork m) := by
  let ext := stemCycleExtension m
  let f₀ : Fin (2 * m + 1) → ExtState ext.subsysDim := fun v ↦ ⟨v, ⟨0, Nat.succ_pos _⟩⟩
  let f₁ : Fin (2 * m + 1) → ExtState ext.subsysDim := fun v ↦
    ⟨v, if h : v.1 = 0 then ⟨1, by simp [ext, stemCycleExtension, h]⟩ else ⟨0, Nat.succ_pos _⟩⟩
  let S : List (SystemNode (Fin (2 * m + 1)) (Fin 1)) :=
    .inr 0 :: (List.finRange (m + 1)).map fun t ↦ .inl ⟨t.1, by omega⟩
  let Q : List (SystemNode (Fin (2 * m + 1)) (Fin 1)) :=
    .inl 0 :: (List.finRange m).map fun t ↦ .inl ⟨m + 1 + t.1, by omega⟩
  let S_ext := S.map (extLiftNode f₀)
  let Q_ext := Q.map (extLiftNode f₁)
  let C_ext : StemCycleCover (ExtState ext.subsysDim) (Fin 1) := ⟨[S_ext], [Q_ext]⟩
  have hS_val : IsStem (ext.systemDigraph (stemCycleXNetwork m)) S_ext :=
    extLift_isStem (fun _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (stemCycle_stemBranch_isStem hm m le_rfl).1
  have hQ_val : IsElemCycle (ext.systemDigraph (stemCycleXNetwork m)) Q_ext :=
    extLift_isElemCycle (fun _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (stemCycle_elemCycle_isElemCycle hm)
  have hC_disj : C_ext.IsVertexDisjoint := by
    change ([S_ext, Q_ext] : List (List (SystemNode (ExtState ext.subsysDim) (Fin 1)))).Pairwise
      List.Disjoint
    refine List.pairwise_cons.mpr ⟨fun R hR w hwS hwR ↦ ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton] at hR; subst hR
    obtain ⟨a, ha, haw⟩ := List.mem_map.mp hwS
    obtain ⟨b, hb, hbw⟩ := List.mem_map.mp hwR
    have heq : extLiftNode f₀ a = extLiftNode f₁ b := haw.trans hbw.symm
    cases b with
    | inr _ =>
      simp only [Q, List.mem_cons, List.mem_map, reduceCtorEq, false_or] at hb
      obtain ⟨_, _, hfalse⟩ := hb
      exact hfalse.elim
    | inl vb =>
      cases a with
      | inr _ => simp [extLiftNode] at heq
      | inl va =>
        simp only [extLiftNode, Sum.inl.injEq] at heq
        have hv : va = vb := congrArg Sigma.fst heq
        subst hv
        have hb0 : va.1 = 0 := by
          rcases List.mem_cons.mp hb with h | h
          · exact congrArg Fin.val (Sum.inl.inj h)
          · obtain ⟨t, _, ht⟩ := List.mem_map.mp h
            have hvt : va.1 = m + 1 + t.1 := (congrArg Fin.val (Sum.inl.inj ht)).symm
            rcases List.mem_cons.mp ha with h' | h'
            · cases h'
            · obtain ⟨s, _, hs⟩ := List.mem_map.mp h'
              have hvs : va.1 = s.1 := (congrArg Fin.val (Sum.inl.inj hs)).symm
              omega
        have h2 : (f₀ va).2.1 = (f₁ va).2.1 :=
          congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp heq).2)
        dsimp only [f₀, f₁] at h2
        rw [dite_eq_left hb0] at h2
        simp at h2
  have hC_cov : C_ext.CoversAllStates := by
    intro ⟨v, ⟨r, hr⟩⟩
    by_cases hv0 : v.1 = 0
    · have hv_eq : v = 0 := Fin.val_eq_zero_iff.mp hv0
      subst hv_eq
      have hr2 : r < 2 := by simpa [ext, stemCycleExtension] using hr
      by_cases hr0 : r = 0
      · subst hr0; refine ⟨S_ext, List.mem_append_left [Q_ext] (List.mem_singleton.mpr rfl),
          List.mem_map.mpr ⟨.inl 0, List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨⟨0, Nat.succ_pos _⟩, List.mem_finRange _, rfl⟩), rfl⟩⟩
      · have hr1 : r = 1 := by omega
        subst hr1; refine ⟨Q_ext, List.mem_append_right [S_ext] (List.mem_singleton.mpr rfl),
          List.mem_map.mpr ⟨.inl 0, List.mem_cons_self, ?_⟩⟩
        simp [extLiftNode, f₁]
    · have hr0 : r = 0 := by
        have : r < 1 := by simpa [ext, stemCycleExtension, hv0] using hr
        omega
      subst hr0
      by_cases hvm : v.1 ≤ m
      · refine ⟨S_ext, List.mem_append_left [Q_ext] (List.mem_singleton.mpr rfl),
          List.mem_map.mpr ⟨.inl v, List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨⟨v.1, Nat.lt_succ_of_le hvm⟩, List.mem_finRange _, congrArg Sum.inl (Fin.ext rfl)⟩),
            rfl⟩⟩
      · refine ⟨Q_ext, List.mem_append_right [S_ext] (List.mem_singleton.mpr rfl),
          List.mem_map.mpr ⟨.inl v, List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨⟨v.1 - (m + 1), by omega⟩, List.mem_finRange _,
              congrArg Sum.inl (Fin.ext (by dsimp; omega))⟩), ?_⟩⟩
        exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (dite_eq_right hv0)))
  have hacc_ext : (ext.toStructuredSystem (stemCycleXNetwork m)).IsInputAccessible :=
    ext.isInputAccessible_of_masks (stemCycleXNetwork_isInputAccessible hm)
      (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hctrl : ext.IsStructurallyControllable (stemCycleXNetwork m) :=
    ((ext.toStructuredSystem (stemCycleXNetwork m)).isStructurallyControllable_iff_exists_cover
      hacc_ext).mpr ⟨C_ext, ⟨fun P hP ↦ by rw [List.mem_singleton] at hP; exact hP ▸ hS_val,
        fun R hR ↦ by rw [List.mem_singleton] at hR; exact hR ▸ hQ_val⟩, hC_disj, hC_cov⟩
  exact ⟨hctrl,
    ExtendedNetwork.isStructurallyOutputControllable_of_isStructurallyControllable hctrl⟩

/-- Advantage index `Δ = (m : ℤ) - 1` achieved by `stemCycleExtension m` on `stemCycleXNetwork m`
(`1 ≤ m`). -/
theorem stemCycleExtension_advantageDelta {m : ℕ} (hm : 1 ≤ m) :
    advantageDelta (stemCycleXNetwork m) (stemCycleExtension m) = (m : ℤ) - 1 := by
  rw [advantageDelta_def, stemCycleXNetwork_minFirstOrderHeteroCount hm,
    stemCycleExtension_higherOrderCount]
  norm_num

/-- **Corollary 3** (`paper.tex:376–382`): there exist X-networks `net` and homogeneous
structurally output controllable extended networks `ext` for which the advantage index
`advantageDelta net ext` exceeds any bound `M : ℤ`. -/
theorem exists_xNetwork_advantageDelta_gt :
    ∀ M : ℤ, ∃ (n : ℕ) (net : FirstOrderNetwork (Fin n) (Fin 1))
      (ext : ExtendedNetwork (Fin n) (Fin 1)),
      net.IsXNetwork ∧ ext.IsHomogeneous ∧
        ext.IsStructurallyOutputControllable net ∧ M < advantageDelta net ext := by
  intro M
  let m : ℕ := (M + 2).toNat + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 _
  refine ⟨2 * m + 1, stemCycleXNetwork m, stemCycleExtension m,
    stemCycleXNetwork_isXNetwork hm, stemCycleExtension_isHomogeneous m,
    (stemCycleExtension_isStructurallyControllable hm).2, ?_⟩
  rw [stemCycleExtension_advantageDelta hm]
  omega

end UnboundedAdvantage

/-! ### 4. Section IV.E: Two-Step Design for General Input-Accessible Networks -/

section GeneralNetwork

/-- Step 1 of the Section IV.E design (`paper.tex:608–611`): homogeneous cover-splitting
extension identical to `splitExtension`, assigning local order equal to path multiplicity in `C`. -/
abbrev step1Extension {V U : Type*} [DecidableEq V] (C : StemCycleCover V U) :
    ExtendedNetwork V U :=
  splitExtension C

/-- Step 2 stem selection (`paper.tex:613`): for each input node `u : U` serving as the head of at
least one stem in `C.stems`, canonically select the first maximum-length stem starting at `u`. -/
noncomputable def selectedStemIndices {V U : Type*}
    (C : StemCycleCover V U) : Finset (Fin C.stems.length) := by
  classical
  exact Finset.univ.filter fun i ↦
    (∃ u : U, C.stems[i].head? = some (.inr u)) ∧
      ∀ j : Fin C.stems.length, C.stems[j].head? = C.stems[i].head? →
        C.stems[j].length ≤ C.stems[i].length ∧
          (C.stems[i].length ≤ C.stems[j].length → i ≤ j)

/-- State vertices `v : V` belonging to stems of `C` outside a chosen stem-index subset `S_hat`
(the set receiving heterogeneous internal dynamics in Step 2, `paper.tex:613–615`). -/
noncomputable def nonSelectedStemStatesOf {V U : Type*} [Fintype V]
    (C : StemCycleCover V U) (S_hat : Finset (Fin C.stems.length)) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦
    ∃ i : Fin C.stems.length, i ∉ S_hat ∧ Sum.inl v ∈ C.stems[i]

/-- State vertices `v : V` belonging to stems of `C` not selected in `selectedStemIndices C`
(the set `Z_rem` receiving heterogeneous internal dynamics in Step 2, `paper.tex:613–615`). -/
noncomputable abbrev nonSelectedStemStates {V U : Type*} [Fintype V]
    (C : StemCycleCover V U) : Finset V :=
  nonSelectedStemStatesOf C (selectedStemIndices C)

/-- Step 2 extension of Section IV.E (`paper.tex:608–616`) for any chosen disjoint lifted-stem
subset `S_hat ⊆ Fin C.stems.length`. -/
@[expose] noncomputable def generalNetworkExtensionOfStems {V U : Type*}
    [Fintype V] [DecidableEq V] (C : StemCycleCover V U)
    (S_hat : Finset (Fin C.stems.length)) : ExtendedNetwork V U :=
  { step1Extension C with
    isHetero := fun v ↦ by classical exact decide (v ∈ nonSelectedStemStatesOf C S_hat) }

/-- Step 2 extension of Section IV.E (`paper.tex:608–616`) on a covering `C`: preserves the local
subsystem orders and full interconnection/input masks of `step1Extension C` and endows precisely
the subsystems in `nonSelectedStemStates C` with heterogeneous internal dynamics. -/
noncomputable abbrev generalNetworkExtension {V U : Type*}
    [Fintype V] [DecidableEq V] (C : StemCycleCover V U) : ExtendedNetwork V U :=
  generalNetworkExtensionOfStems C (selectedStemIndices C)

@[simp] theorem generalNetworkExtension_subsysDim {V U : Type*} [Fintype V] [DecidableEq V]
    (C : StemCycleCover V U) (z : V) :
    (generalNetworkExtension C).subsysDim z = (splitExtension C).subsysDim z := rfl

@[simp] theorem generalNetworkExtension_isHetero {V U : Type*} [Fintype V] [DecidableEq V]
    (C : StemCycleCover V U) (z : V) :
    (generalNetworkExtension C).isHetero z = by
      classical exact decide (z ∈ nonSelectedStemStates C) := rfl

@[simp] theorem generalNetworkExtension_intraMask {V U : Type*} [Fintype V] [DecidableEq V]
    (C : StemCycleCover V U) (z : V)
    (r c : Fin ((generalNetworkExtension C).subsysDim z + 1)) :
    (generalNetworkExtension C).intraMask z r c = true := rfl

@[simp] theorem generalNetworkExtension_interMask {V U : Type*} [Fintype V] [DecidableEq V]
    (C : StemCycleCover V U) (i j : V)
    (r : Fin ((generalNetworkExtension C).subsysDim i + 1))
    (c : Fin ((generalNetworkExtension C).subsysDim j + 1)) :
    (generalNetworkExtension C).interMask i j r c = true := rfl

@[simp] theorem generalNetworkExtension_inMask {V U : Type*} [Fintype V] [DecidableEq V]
    (C : StemCycleCover V U) (i : V) (s : U)
    (r : Fin ((generalNetworkExtension C).subsysDim i + 1)) :
    (generalNetworkExtension C).inMask i s r = true := rfl

/-- `generalNetworkExtension C` has full heterogeneous diagonal blocks (`HasFullHeteroBlocks`). -/
theorem generalNetworkExtension_hasFullHeteroBlocks {V U : Type*}
    [Fintype V] [DecidableEq V] (C : StemCycleCover V U) :
    (generalNetworkExtension C).HasFullHeteroBlocks := fun _ _ _ _ ↦ rfl

private lemma mem_nonSelectedStemStatesOf_iff {V U : Type*} [Fintype V]
    (C : StemCycleCover V U) (S_hat : Finset (Fin C.stems.length)) (v : V) :
    v ∈ nonSelectedStemStatesOf C S_hat ↔
      ∃ i : Fin C.stems.length, i ∉ S_hat ∧ Sum.inl v ∈ C.stems[i] := by
  classical
  simp only [nonSelectedStemStatesOf, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Characterization of `nonSelectedStemStatesOf C S_hat`: `v` lies in
`nonSelectedStemStatesOf C S_hat` iff some lifted stem outside `S_hat` contains an extended state
over `v`. -/
theorem mem_nonSelectedStemStatesOf_iff_lifted {V U : Type*} [Fintype V] [DecidableEq V]
    (C : StemCycleCover V U) (S_hat : Finset (Fin C.stems.length)) (v : V) :
    v ∈ nonSelectedStemStatesOf C S_hat ↔
      ∃ (i : Fin C.stems.length) (q : ExtState (splitExtension C).subsysDim),
        i ∉ S_hat ∧
          Sum.inl q ∈ splitLiftPath C ⟨i.1, by rw [allPaths_length_eq]; omega⟩ ∧
          q.1 = v := by
  rw [mem_nonSelectedStemStatesOf_iff]
  constructor
  · rintro ⟨i, hi, hv⟩
    have hv' : Sum.inl v ∈ C.allPaths[stemIdx C i] := by rwa [allPaths_stemIdx]
    exact ⟨i, ⟨v, splitCoord C v (stemIdx C i)⟩, hi,
      by rw [splitLiftPath_def]; exact List.mem_map.mpr ⟨.inl v, hv', rfl⟩, rfl⟩
  · rintro ⟨i, q, hi, hq, hqv⟩
    change Sum.inl q ∈ splitLiftPath C (stemIdx C i) at hq
    rw [splitLiftPath_def] at hq
    obtain ⟨w, hw, hwq⟩ := List.mem_map.mp hq
    cases w with
    | inr _ => simp at hwq
    | inl x =>
      simp only [splitLiftNode_inl, Sum.inl.injEq] at hwq
      have hv' : Sum.inl v ∈ C.allPaths[stemIdx C i] := (hqv ▸ congrArg Sigma.fst hwq) ▸ hw
      exact ⟨i, hi, by rwa [← allPaths_stemIdx C i]⟩

/-- Characterization of `nonSelectedStemStates C`: `v` lies in `nonSelectedStemStates C` if and
only if some non-selected lifted stem contains an extended state over `v`. -/
theorem mem_nonSelectedStemStates_iff_lifted {V U : Type*} [Fintype V] [DecidableEq V]
    (C : StemCycleCover V U) (v : V) :
    v ∈ nonSelectedStemStates C ↔
      ∃ (i : Fin C.stems.length) (q : ExtState (splitExtension C).subsysDim),
        i ∉ selectedStemIndices C ∧
          Sum.inl q ∈ splitLiftPath C ⟨i.1, by rw [allPaths_length_eq]; omega⟩ ∧
          q.1 = v :=
  mem_nonSelectedStemStatesOf_iff_lifted C (selectedStemIndices C) v

private lemma exists_selectedStem_of_head {V U : Type*}
    {C : StemCycleCover V U} {u : U} {j : Fin C.stems.length}
    (hj : C.stems[j].head? = some (.inr u)) :
    ∃ i ∈ selectedStemIndices C,
      C.stems[i].head? = some (.inr u) ∧ C.stems[j].length ≤ C.stems[i].length := by
  classical
  let S_u := Finset.univ.filter fun k : Fin C.stems.length ↦ C.stems[k].head? = some (.inr u)
  have hne : S_u.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨k₀, hk₀S, hk₀max⟩ := Finset.exists_max_image S_u (fun k ↦ C.stems[k].length) hne
  let M_u := S_u.filter fun k ↦ ∀ m ∈ S_u, C.stems[m].length ≤ C.stems[k].length
  have hMu : M_u.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨hk₀S, hk₀max⟩⟩
  let i := M_u.min' hMu
  obtain ⟨hiS, himax⟩ := Finset.mem_filter.mp (M_u.min'_mem hMu)
  have hiu : C.stems[i].head? = some (.inr u) := (Finset.mem_filter.mp hiS).2
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨u, hiu⟩, fun m hm ↦ ?_⟩, hiu,
    himax j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩
  have hmS : m ∈ S_u := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm.trans hiu⟩
  exact ⟨himax m hmS, fun hle ↦ M_u.min'_le m (Finset.mem_filter.mpr ⟨hmS, fun r hr ↦
    (himax r hr).trans hle⟩)⟩

private lemma selectedStemIndices_distinct_heads {V U : Type*}
    {C : StemCycleCover V U} {i₁ i₂ : Fin C.stems.length}
    (h₁ : i₁ ∈ selectedStemIndices C) (h₂ : i₂ ∈ selectedStemIndices C) (hne : i₁ ≠ i₂)
    {u : U} (hu₁ : C.stems[i₁].head? = some (.inr u)) (hu₂ : C.stems[i₂].head? = some (.inr u)) :
    False := by
  classical
  rw [selectedStemIndices, Finset.mem_filter] at h₁ h₂
  have h21 := h₁.2.2 i₂ (hu₂.trans hu₁.symm)
  have h12 := h₂.2.2 i₁ (hu₁.trans hu₂.symm)
  exact hne (le_antisymm (h21.2 h12.1) (h12.2 h21.1))

/-- Selected stems in Step 2 are pairwise vertex-disjoint after Step 1 lifting and maximize the
number of covered state nodes among any subset of `C`'s lifted stems that are vertex-disjoint. -/
theorem selectedStemIndices_disjoint_and_max {V U : Type*} [DecidableEq V]
    {net : FirstOrderNetwork V U} {C : StemCycleCover V U} (hval : C.IsValidIn net.systemDigraph) :
    (∀ i₁ ∈ selectedStemIndices C, ∀ i₂ ∈ selectedStemIndices C, i₁ ≠ i₂ →
      List.Disjoint
        (splitLiftPath C ⟨i₁.1, by rw [allPaths_length_eq]; omega⟩)
        (splitLiftPath C ⟨i₂.1, by rw [allPaths_length_eq]; omega⟩)) ∧
    (∀ T : Finset (Fin C.stems.length),
      (∀ i₁ ∈ T, ∀ i₂ ∈ T, i₁ ≠ i₂ →
        List.Disjoint
          (splitLiftPath C ⟨i₁.1, by rw [allPaths_length_eq]; omega⟩)
          (splitLiftPath C ⟨i₂.1, by rw [allPaths_length_eq]; omega⟩)) →
      ∑ i ∈ T, (C.stems[i].length - 1) ≤
        ∑ i ∈ selectedStemIndices C, (C.stems[i].length - 1)) := by
  classical
  refine ⟨fun i₁ h₁ i₂ h₂ hne ↦ ?_, fun T hTdisj ↦ ?_⟩
  · refine splitLiftPath_disjoint_of_ne hval (fun h ↦ hne (Fin.ext (Fin.mk.inj h)))
      fun j₁ j₂ u hj₁ hj₂ hu₁ hu₂ ↦ ?_
    exact selectedStemIndices_distinct_heads h₁ h₂ hne
      (Fin.ext hj₁.symm ▸ hu₁) (Fin.ext hj₂.symm ▸ hu₂)
  · have hhead : ∀ i : Fin C.stems.length, ∃ u : U, C.stems[i].head? = some (.inr u) := fun i ↦
      (hval.1 C.stems[i] (List.getElem_mem i.isLt)).2.1
    let φ : Fin C.stems.length → Fin C.stems.length := fun i ↦
      Classical.choose (exists_selectedStem_of_head (hhead i).choose_spec)
    have hφ_mem : ∀ i, φ i ∈ selectedStemIndices C := fun i ↦
      (Classical.choose_spec (exists_selectedStem_of_head (hhead i).choose_spec)).1
    have hφ_head : ∀ i, C.stems[φ i].head? = some (.inr (hhead i).choose) := fun i ↦
      (Classical.choose_spec (exists_selectedStem_of_head (hhead i).choose_spec)).2.1
    have hφ_len : ∀ i, C.stems[i].length ≤ C.stems[φ i].length := fun i ↦
      (Classical.choose_spec (exists_selectedStem_of_head (hhead i).choose_spec)).2.2
    have hφ_inj : Set.InjOn φ T := by
      intro i₁ hi₁ i₂ hi₂ heq
      by_contra hne
      have hu_eq : (hhead i₁).choose = (hhead i₂).choose := by
        have h12 : C.stems[φ i₁].head? = C.stems[φ i₂].head? :=
          congrArg (fun k ↦ C.stems[k].head?) heq
        exact Sum.inr.inj (Option.some.inj ((hφ_head i₁).symm.trans (h12.trans (hφ_head i₂))))
      have lift_mem : ∀ (i : Fin C.stems.length) {u : U}, C.stems[i].head? = some (.inr u) →
          Sum.inr u ∈ splitLiftPath C (stemIdx C i) := fun i _ hui ↦ by
        rw [splitLiftPath_def, allPaths_stemIdx]
        exact List.mem_map.mpr ⟨.inr _, List.mem_of_head? hui, rfl⟩
      exact hTdisj i₁ hi₁ i₂ hi₂ hne (lift_mem i₁ (hhead i₁).choose_spec)
        (lift_mem i₂ (hu_eq ▸ (hhead i₂).choose_spec))
    calc ∑ i ∈ T, (C.stems[i].length - 1)
        ≤ ∑ i ∈ T, (C.stems[φ i].length - 1) :=
          Finset.sum_le_sum fun i _ ↦ Nat.sub_le_sub_right (hφ_len i) 1
      _ = ∑ j ∈ T.image φ, (C.stems[j].length - 1) :=
          (Finset.sum_image (f := fun j : Fin C.stems.length ↦ C.stems[j].length - 1)
            (fun a ha b hb h ↦ hφ_inj ha hb h)).symm
      _ ≤ ∑ j ∈ selectedStemIndices C, (C.stems[j].length - 1) :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun i _ ↦ hφ_mem i)

/-- If `C` already avoids same-input stems (the X-network regime), Step 2 selects every stem of `C`
and `generalNetworkExtension C` remains completely homogeneous. -/
theorem generalNetworkExtension_isHomogeneous_of_not_hasSameInputStems
    {V U : Type*} [Fintype V] [DecidableEq V]
    {net : FirstOrderNetwork V U} {C : StemCycleCover V U}
    (hval : C.IsValidIn net.systemDigraph) (hno : ¬ C.HasSameInputStems) :
    (generalNetworkExtension C).IsHomogeneous := by
  classical
  intro v
  rw [generalNetworkExtension_isHetero, decide_eq_false_iff_not, mem_nonSelectedStemStatesOf_iff]
  rintro ⟨i, hi, _⟩
  obtain ⟨u, hu⟩ := (hval.1 C.stems[i] (List.getElem_mem i.isLt)).2.1
  obtain ⟨j, hj, hju, _⟩ := exists_selectedStem_of_head hu
  exact hno ⟨j, i, u, fun h ↦ hi (h ▸ hj), hju, hu⟩

/-- **Section IV.E general Step 2 theorem** (`paper.tex:605–617`): for any covering `C` of an
input-accessible first-order network `net` and any subset `S_hat ⊆ Fin C.stems.length` whose
lifted stems are pairwise vertex-disjoint (in particular any maximum-state-covering subset),
`generalNetworkExtensionOfStems C S_hat` is structurally controllable. -/
theorem generalNetworkExtensionOfStems_isStructurallyControllable
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} (hacc : net.IsInputAccessible)
    {C : StemCycleCover V U} (hval : C.IsValidIn net.systemDigraph) (hcov : C.CoversAllStates)
    {S_hat : Finset (Fin C.stems.length)}
    (hS_disj : ∀ i₁ ∈ S_hat, ∀ i₂ ∈ S_hat, i₁ ≠ i₂ →
      List.Disjoint
        (splitLiftPath C ⟨i₁.1, by rw [allPaths_length_eq]; omega⟩)
        (splitLiftPath C ⟨i₂.1, by rw [allPaths_length_eq]; omega⟩)) :
    (generalNetworkExtensionOfStems C S_hat).IsStructurallyControllable net := by
  classical
  let isHet : V → Bool := fun v ↦ decide (v ∈ nonSelectedStemStatesOf C S_hat)
  let ext₂ : ExtendedNetwork V U := { splitExtension C with isHetero := isHet }
  have hext_eq : generalNetworkExtensionOfStems C S_hat = ext₂ := rfl
  rw [hext_eq]
  let selList : List (Fin C.stems.length) := S_hat.toList
  let remStates : Finset (ExtState (splitExtension C).subsysDim) :=
    Finset.univ.filter fun q ↦ ∃ i : Fin C.stems.length,
      i ∉ S_hat ∧ Sum.inl q ∈ splitLiftPath C (stemIdx C i)
  let liftedStems := selList.map fun i ↦ splitLiftPath C (stemIdx C i)
  let liftedCycles := (List.finRange C.cycles.length).map fun j ↦ splitLiftPath C (cycleIdx C j)
  let selfLoops : List (List (SystemNode (ExtState ext₂.subsysDim) U)) :=
    remStates.toList.map fun q ↦ [.inl q]
  let C₂ : StemCycleCover (ExtState ext₂.subsysDim) U := ⟨liftedStems, liftedCycles ++ selfLoops⟩
  have hC₂_val : C₂.IsValidIn (ext₂.systemDigraph net) := by
    refine ⟨fun S' hS' ↦ ?_, fun Q' hQ' ↦ ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hS'; exact splitWith_liftPath_isStem hval isHet i
    · rcases List.mem_append.mp hQ' with hQ₁ | hQ₂
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hQ₁; exact splitWith_liftPath_isElemCycle hval isHet j
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hQ₂
        rw [Finset.mem_toList, Finset.mem_filter] at hq
        obtain ⟨i, hi, hqi⟩ := hq.2
        have hq_het : q.1 ∈ nonSelectedStemStatesOf C S_hat :=
          (mem_nonSelectedStemStatesOf_iff_lifted C S_hat q.1).mpr ⟨i, q, hi, hqi, rfl⟩
        refine ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _, ?_⟩
        rw [List.getLast_singleton, List.head_singleton, ext_adj_inl_inl]
        split_ifs with heq
        · exact ⟨by simp [ext₂, isHet, hq_het], rfl⟩
        · exact (heq rfl).elim
  have hC₂_disj : C₂.IsVertexDisjoint := by
    let idxList := selList.map (stemIdx C) ++ (List.finRange C.cycles.length).map (cycleIdx C)
    have hidx_nd : idxList.Nodup := by
      refine List.nodup_append.mpr ⟨(Finset.nodup_toList _).map fun a b h ↦
        Fin.ext (Fin.mk.inj h), (List.nodup_finRange _).map fun a b h ↦
        Fin.ext (Nat.add_left_cancel (Fin.mk.inj h)), fun idx₁ h₁ idx₂ h₂ heq ↦ ?_⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h₂
      have := congrArg Fin.val heq; dsimp [stemIdx, cycleIdx] at this; omega
    have hidx_mem_sel : ∀ (idx : Fin C.allPaths.length) (i : Fin C.stems.length),
        idx ∈ idxList → idx.1 = i.1 → i ∈ S_hat := by
      intro idx i hmem heq
      rcases List.mem_append.mp hmem with h₁ | h₂
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h₁
        exact (Fin.ext heq : k = i) ▸ Finset.mem_toList.mp hk
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h₂
        dsimp [cycleIdx] at heq; omega
    have hall : liftedStems ++ liftedCycles = idxList.map (splitLiftPath C) := by
      simp only [idxList, List.map_append, List.map_map, Function.comp_def, liftedStems,
        liftedCycles]
    have hpw_main : (liftedStems ++ liftedCycles).Pairwise List.Disjoint := by
      rw [hall, List.pairwise_map]
      refine hidx_nd.imp_of_mem fun {idx₁ idx₂} h₁ h₂ hne ↦
        splitLiftPath_disjoint_of_ne hval hne fun j₁ j₂ u hj₁ hj₂ hu₁ hu₂ ↦ ?_
      have hjne : j₁ ≠ j₂ := fun h ↦ hne (Fin.ext (hj₁.trans ((congrArg Fin.val h).trans hj₂.symm)))
      have hm : ∀ (j : Fin C.stems.length), C.stems[j].head? = some (.inr u) →
          Sum.inr u ∈ splitLiftPath C (stemIdx C j) := fun j huj ↦ by
        rw [splitLiftPath_def, allPaths_stemIdx]
        exact List.mem_map.mpr ⟨.inr u, List.mem_of_head? huj, rfl⟩
      exact hS_disj j₁ (hidx_mem_sel idx₁ j₁ h₁ hj₁) j₂ (hidx_mem_sel idx₂ j₂ h₂ hj₂) hjne
        (hm j₁ hu₁) (hm j₂ hu₂)
    have hpw_loops : selfLoops.Pairwise List.Disjoint :=
      List.pairwise_map.mpr ((Finset.nodup_toList remStates).imp fun hne w hw₁ hw₂ ↦ by
        rw [List.mem_singleton] at hw₁ hw₂; exact hne (Sum.inl.inj (hw₁.symm.trans hw₂)))
    change (liftedStems ++ (liftedCycles ++ selfLoops)).Pairwise List.Disjoint
    rw [← List.append_assoc, List.pairwise_append]
    refine ⟨hpw_main, hpw_loops, fun P hP L hL w hwP hwL ↦ ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hL
    rw [List.mem_singleton] at hwL; subst hwL
    rw [Finset.mem_toList, Finset.mem_filter] at hq
    obtain ⟨i_rem, hi_rem, hq_rem⟩ := hq.2
    obtain ⟨idx, hidx_mem, rfl⟩ := List.mem_map.mp (hall ▸ hP)
    exact hi_rem (hidx_mem_sel idx i_rem hidx_mem (congrArg Fin.val
      (splitLiftPath_unique_state hwP hq_rem)))
  have hC₂_cov : C₂.CoversAllStates := by
    intro q
    obtain ⟨idx, hq⟩ := splitLiftPath_covers_state hcov q
    by_cases hlt : idx.1 < C.stems.length
    · let i : Fin C.stems.length := ⟨idx.1, hlt⟩
      have hidx_eq : stemIdx C i = idx := Fin.ext rfl
      by_cases hi : i ∈ S_hat
      · exact ⟨splitLiftPath C idx, List.mem_append_left _ (List.mem_map.mpr
          ⟨i, Finset.mem_toList.mpr hi, by rw [hidx_eq]⟩), hq⟩
      · have hq_rem : q ∈ remStates :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, hidx_eq ▸ hq⟩
        exact ⟨[.inl q], List.mem_append_right _ (List.mem_append_right _
          (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq_rem, rfl⟩)), List.mem_singleton_self _⟩
    · have hj : idx.1 - C.stems.length < C.cycles.length := by
        have hlt' := idx.isLt.trans_eq (allPaths_length_eq C); omega
      have hidx_eq : cycleIdx C ⟨idx.1 - C.stems.length, hj⟩ = idx :=
        Fin.ext (by dsimp [cycleIdx]; omega)
      exact ⟨splitLiftPath C idx, List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨⟨idx.1 - C.stems.length, hj⟩, List.mem_finRange _, by rw [hidx_eq]⟩)),
        hq⟩
  have hacc_ext : (ext₂.toStructuredSystem net).IsInputAccessible :=
    ext₂.isInputAccessible_of_masks hacc (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  exact ((ext₂.toStructuredSystem net).isStructurallyControllable_iff_exists_cover hacc_ext).mpr
    ⟨C₂, hC₂_val, hC₂_disj, hC₂_cov⟩

/-- **Section IV.E cover theorem** (`paper.tex:605–617`): for any covering `C` of an
input-accessible first-order network `net`, the two-step extension `generalNetworkExtension C`
is structurally controllable. -/
theorem generalNetworkExtension_isStructurallyControllable
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} (hacc : net.IsInputAccessible)
    {C : StemCycleCover V U} (hval : C.IsValidIn net.systemDigraph) (hcov : C.CoversAllStates) :
    (generalNetworkExtension C).IsStructurallyControllable net :=
  generalNetworkExtensionOfStems_isStructurallyControllable hacc hval hcov
    (selectedStemIndices_disjoint_and_max hval).1

/-- **Section IV.E output controllability corollary** (`paper.tex:616`): for any covering `C` of an
input-accessible network `net`, `generalNetworkExtension C` is structurally output controllable. -/
theorem generalNetworkExtension_isStructurallyOutputControllable
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} (hacc : net.IsInputAccessible)
    {C : StemCycleCover V U} (hval : C.IsValidIn net.systemDigraph) (hcov : C.CoversAllStates) :
    (generalNetworkExtension C).IsStructurallyOutputControllable net :=
  ExtendedNetwork.isStructurallyOutputControllable_of_isStructurallyControllable
    (generalNetworkExtension_isStructurallyControllable hacc hval hcov)

/-- **Section IV.E main theorem** (`\label{sec:gen_net}`, `paper.tex:600–617`): every
input-accessible first-order network admits an extended network constructed via the two-step
cover-splitting and partial heterogeneity design (`generalNetworkExtension`) that is structurally
controllable and structurally output controllable. -/
theorem FirstOrderNetwork.exists_general_isStructurallyControllable_and_outputControllable
    {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]
    {net : FirstOrderNetwork V U} (hacc : net.IsInputAccessible) :
    ∃ ext : ExtendedNetwork V U,
      ext.HasFullHeteroBlocks ∧ ext.IsStructurallyControllable net ∧
        ext.IsStructurallyOutputControllable net := by
  classical
  let S : V → List (SystemNode V U) := fun v ↦ (hacc v).choose
  let C : StemCycleCover V U := ⟨(Finset.univ.toList.map S).dedup, []⟩
  have hval : C.IsValidIn net.systemDigraph := by
    refine ⟨fun P hP ↦ ?_, fun _ hQ ↦ by cases hQ⟩
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hP)
    exact (hacc v).choose_spec.1
  have hcov : C.CoversAllStates := fun v ↦
    ⟨S v, List.mem_append_left _ (List.mem_dedup.mpr (List.mem_map.mpr
      ⟨v, Finset.mem_toList.mpr (Finset.mem_univ v), rfl⟩)),
      List.mem_of_getLast? (hacc v).choose_spec.2⟩
  exact ⟨generalNetworkExtension C, generalNetworkExtension_hasFullHeteroBlocks C,
    generalNetworkExtension_isStructurallyControllable hacc hval hcov,
    generalNetworkExtension_isStructurallyOutputControllable hacc hval hcov⟩

end GeneralNetwork

end Papers.arxiv_2504_17417
