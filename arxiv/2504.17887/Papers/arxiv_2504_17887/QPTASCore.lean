module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, "Searching in trees with
   $k$-up-modular cost functions", arXiv:2504.17887, https://arxiv.org/abs/2504.17887. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17887.ClusterDecomp

import Mathlib.Tactic.Linarith

/-!
# Spine Steps and 1-Boundary Decision-Tree Interleaving for the QPTAS

Provides integer search-tree costs (`SearchTree.natCost`), spine steps (`SpineStep`, `applySteps`),
and the three atomic 1-boundary interleaving lemmas (`isDecisionTree_attachAtBoundary`,
`isDecisionTree_prependExtStep`, `isDecisionTree_replaceChildAtBoundary`) together with the master
order-preserving interleaving theorem (`validSpine1_of_interleaves`).

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_17887

open SimpleGraph

section SpineStepsAndInterleaving

universe u

variable {V : Type u}

/-- Integer cost of a `SearchTree V` under vertex weights `w : V → ℕ`. -/
@[expose] def SearchTree.natCost (w : V → ℕ) : SearchTree V → ℕ
  | .node q cs => w q + cs.foldr (fun d acc ↦ max (d.natCost w) acc) 0

theorem SearchTree.natCost_node (w : V → ℕ) (q : V) (cs : List (SearchTree V)) :
    (SearchTree.node q cs).natCost w =
      w q + cs.foldr (fun d acc ↦ max (d.natCost w) acc) 0 := by
  rw [SearchTree.natCost]

/-- List-maximum of `SearchTree.natCost w`. -/
@[expose] def listNatCost (w : V → ℕ) (l : List (SearchTree V)) : ℕ :=
  l.foldr (fun d acc ↦ max (d.natCost w) acc) 0

theorem listNatCost_nil (w : V → ℕ) : listNatCost w [] = 0 := by rfl

theorem listNatCost_eq_foldr (w : V → ℕ) (l : List (SearchTree V)) :
    listNatCost w l = l.foldr (fun d acc ↦ max (d.natCost w) acc) 0 := rfl

theorem listNatCost_cons (w : V → ℕ) (d : SearchTree V) (l : List (SearchTree V)) :
    listNatCost w (d :: l) = max (d.natCost w) (listNatCost w l) := by rfl

theorem listNatCost_append (w : V → ℕ) (l₁ l₂ : List (SearchTree V)) :
    listNatCost w (l₁ ++ l₂) = max (listNatCost w l₁) (listNatCost w l₂) := by
  induction l₁ with
  | nil => simp [listNatCost]
  | cons a l₁ ih =>
    simp only [List.cons_append, listNatCost_cons, ih, max_assoc]

theorem le_listNatCost_of_mem {w : V → ℕ} {d : SearchTree V} {l : List (SearchTree V)}
    (hd : d ∈ l) : d.natCost w ≤ listNatCost w l := by
  induction l with
  | nil => simp at hd
  | cons a l ih =>
    rcases List.mem_cons.mp hd with rfl | hd'
    · exact le_max_left _ _
    · exact le_trans (ih hd') (le_max_right _ _)

theorem listNatCost_le_iff {w : V → ℕ} {l : List (SearchTree V)} {m : ℕ} :
    listNatCost w l ≤ m ↔ ∀ d ∈ l, d.natCost w ≤ m := by
  induction l with
  | nil => simp [listNatCost]
  | cons a l ih =>
    simp only [listNatCost_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- Relation between real-valued `SearchTree.cost` and `SearchTree.natCost`. -/
theorem SearchTree.cost_nat_eq_natCost [DecidableEq V] (w : V → ℕ) {D : SearchTree V}
    (hnd : D.NodupVerts) : D.cost (fun v ↦ (w v : ℝ)) = (D.natCost w : ℝ) := by
  induction D using SearchTree.ind with
  | h q cs ih =>
    rw [SearchTree.cost_node hnd, SearchTree.natCost_node, Nat.cast_add]
    congr 1
    obtain ⟨_, hcs, _⟩ := SearchTree.nodupVerts_node_iff.mp hnd
    have hfold : ∀ l : List (SearchTree V),
        (∀ d ∈ l, d.cost (fun v ↦ (w v : ℝ)) = (d.natCost w : ℝ)) →
        l.foldr (fun d acc ↦ max (d.cost fun v ↦ (w v : ℝ)) acc) 0 =
          ((l.foldr (fun d acc ↦ max (d.natCost w) acc) 0 : ℕ) : ℝ) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ihL =>
        simp only [List.foldr_cons, Nat.cast_max]
        rw [hl a List.mem_cons_self, ihL fun d hd ↦ hl d (List.mem_cons_of_mem _ hd)]
    exact hfold cs fun d hd ↦ ih d hd (hcs d hd)

/-- A single spine query `q` together with its finished off-spine subtrees `offSpine`. -/
structure SpineStep (V : Type u) where
  /-- Queried vertex on the spine. -/
  q : V
  /-- Completed off-spine child decision trees attached to `q`. -/
  offSpine : List (SearchTree V)

/-- Total cost of the queries eliminated at a `SpineStep` (starting from the step itself):
`w step.q + listNatCost w step.offSpine`. -/
@[expose] def SpineStep.branchCost (w : V → ℕ) (st : SpineStep V) : ℕ :=
  w st.q + listNatCost w st.offSpine

theorem SpineStep.branchCost_eq (w : V → ℕ) (st : SpineStep V) :
    st.branchCost w = w st.q + listNatCost w st.offSpine := rfl

/-- Sum of vertex weights along a list of `SpineStep`s. -/
@[expose] def stepsWeight (w : V → ℕ) (steps : List (SpineStep V)) : ℕ :=
  steps.foldr (fun st acc ↦ w st.q + acc) 0

theorem stepsWeight_nil (w : V → ℕ) : stepsWeight w [] = 0 := by rfl

theorem stepsWeight_cons (w : V → ℕ) (st : SpineStep V) (rest : List (SpineStep V)) :
    stepsWeight w (st :: rest) = w st.q + stepsWeight w rest := by rfl

theorem stepsWeight_append (w : V → ℕ) (l₁ l₂ : List (SpineStep V)) :
    stepsWeight w (l₁ ++ l₂) = stepsWeight w l₁ + stepsWeight w l₂ := by
  induction l₁ with
  | nil => simp [stepsWeight]
  | cons a l₁ ih => simp only [List.cons_append, stepsWeight_cons, ih, add_assoc]

/-- Wrap a continuation search tree `cont` underneath a sequence of spine steps. -/
@[expose] def applySteps (steps : List (SpineStep V)) (cont : SearchTree V) : SearchTree V :=
  match steps with
  | [] => cont
  | st :: rest => .node st.q (st.offSpine ++ [applySteps rest cont])

theorem applySteps_nil (cont : SearchTree V) : applySteps [] cont = cont := by rfl

theorem applySteps_cons (st : SpineStep V) (rest : List (SpineStep V)) (cont : SearchTree V) :
    applySteps (st :: rest) cont = .node st.q (st.offSpine ++ [applySteps rest cont]) := by rfl

theorem applySteps_append (l₁ l₂ : List (SpineStep V)) (cont : SearchTree V) :
    applySteps (l₁ ++ l₂) cont = applySteps l₁ (applySteps l₂ cont) := by
  induction l₁ with
  | nil => rfl
  | cons st rest ih => simp only [List.cons_append, applySteps_cons, ih]

/-- Upper bound on the integer cost of `applySteps steps cont`. -/
theorem applySteps_natCost_le (w : V → ℕ) (steps : List (SpineStep V)) (cont : SearchTree V)
    {M : ℕ} (hsteps : ∀ st ∈ steps, stepsWeight w steps + st.branchCost w ≤ M + w st.q)
    (hcont : stepsWeight w steps + cont.natCost w ≤ M) :
    (applySteps steps cont).natCost w ≤ M := by
  suffices hgen : ∀ (steps : List (SpineStep V)) (pref : ℕ),
      (∀ st ∈ steps, pref + stepsWeight w steps + st.branchCost w ≤ M + w st.q) →
      pref + stepsWeight w steps + cont.natCost w ≤ M →
      pref + (applySteps steps cont).natCost w ≤ M by
    simpa using hgen steps 0 (by simpa using hsteps) (by simpa using hcont)
  intro steps
  induction steps with
  | nil =>
    intro pref _ hc
    simpa [applySteps, stepsWeight] using hc
  | cons st rest ih =>
    intro pref hst hc
    rw [applySteps_cons, SearchTree.natCost_node]
    have hfold : (st.offSpine ++ [applySteps rest cont]).foldr
        (fun d acc ↦ max (d.natCost w) acc) 0 =
        max (listNatCost w st.offSpine) ((applySteps rest cont).natCost w) := by
      change listNatCost w (st.offSpine ++ [applySteps rest cont]) = _
      rw [listNatCost_append]
      simp [listNatCost]
    rw [hfold]
    have h1 : pref + w st.q + listNatCost w st.offSpine ≤ M := by
      have h0 := hst st List.mem_cons_self
      simp only [stepsWeight_cons, SpineStep.branchCost] at h0
      omega
    have h2 : pref + w st.q + (applySteps rest cont).natCost w ≤ M := by
      apply ih (pref + w st.q)
      · intro st' hst'
        have h0 := hst st' (List.mem_cons_of_mem _ hst')
        simp only [stepsWeight_cons] at h0
        omega
      · simp only [stepsWeight_cons] at hc
        omega
    have : pref + (w st.q + max (listNatCost w st.offSpine) ((applySteps rest cont).natCost w)) =
        max (pref + w st.q + listNatCost w st.offSpine)
          (pref + w st.q + (applySteps rest cont).natCost w) := by
      omega
    rw [this]
    exact max_le h1 h2

/-- Valid 1-boundary spine specification: `applySteps steps (.node a after)` is a valid decision
tree for `insert a C`, and every spine step queries a vertex in `C`. -/
def ValidSpine1 [DecidableEq V] (T : SimpleGraph V) (C : Finset V) (a : V)
    (steps : List (SpineStep V)) (after : List (SearchTree V)) : Prop :=
  (∀ st ∈ steps, st.q ∈ C) ∧
  IsDecisionTree T (insert a C) (applySteps steps (.node a after))

theorem validSpine1_iff [DecidableEq V] {T : SimpleGraph V} {C : Finset V} {a : V}
    {steps : List (SpineStep V)} {after : List (SearchTree V)} :
    ValidSpine1 T C a steps after ↔
      (∀ st ∈ steps, st.q ∈ C) ∧
      IsDecisionTree T (insert a C) (applySteps steps (.node a after)) := by
  rfl

theorem validSpine1_nil_iff [DecidableEq V] {T : SimpleGraph V} {C : Finset V} {a : V}
    {after : List (SearchTree V)} :
    ValidSpine1 T C a [] after ↔ IsDecisionTree T (insert a C) (.node a after) := by
  simp [ValidSpine1, applySteps]

/-- Helper: erasing `b` from `C_main ∪ C_ext` when `b ∈ C_main`, `Disjoint C_main C_ext`, and
every edge between `C_ext` and `C_main` lands at `b`. -/
theorem compSets_union_erase_boundary [DecidableEq V] {T : SimpleGraph V}
    {C_main C_ext : Finset V} {b : V} (hb : b ∈ C_main) (hdisj : Disjoint C_main C_ext)
    (hadj_ext : ∀ u ∈ C_ext, ∀ v ∈ C_main, T.Adj u v → v = b) :
    compSets T ((C_main ∪ C_ext).erase b) =
      compSets T (C_main.erase b) ∪ compSets T C_ext ∧
    Disjoint (compSets T (C_main.erase b)) (compSets T C_ext) := by
  have hb_not_ext : b ∉ C_ext := fun h ↦ Finset.disjoint_left.mp hdisj hb h
  set U := C_main.erase b ∪ C_ext
  have herase : (C_main ∪ C_ext).erase b = U := by
    ext x
    simp only [U, Finset.mem_erase, Finset.mem_union]
    constructor
    · rintro ⟨hxb, hm | he⟩
      · exact Or.inl ⟨hxb, hm⟩
      · exact Or.inr he
    · rintro (⟨hxb, hm⟩ | he)
      · exact ⟨hxb, Or.inl hm⟩
      · exact ⟨fun h ↦ hb_not_ext (h ▸ he), Or.inr he⟩
  have hno_edge : ∀ u ∈ C_ext, ∀ v ∈ C_main.erase b, ¬ T.Adj u v := by
    intro u hu v hv hadj
    exact (Finset.mem_erase.mp hv).1 (hadj_ext u hu v (Finset.mem_of_mem_erase hv) hadj)
  have hcomp_main : ∀ x ∈ C_main.erase b, compOf T U x = compOf T (C_main.erase b) x := by
    intro x hx
    ext y
    rw [mem_compOf_iff, mem_compOf_iff]
    constructor
    · rintro ⟨_, hyU, ⟨w⟩⟩
      have hall : ∀ q ∈ w.support, q.1 ∈ C_main.erase b := by
        intro q hq
        have hstay : ∀ {p₁ p₂ : (U : Set V)} (ww : (T.induce (U : Set V)).Walk p₁ p₂),
            p₁.1 ∈ C_main.erase b → ∀ r ∈ ww.support, r.1 ∈ C_main.erase b := by
          intro p₁ p₂ ww
          induction ww with
          | nil =>
            intro hp r hr
            simp only [Walk.support_nil, List.mem_singleton] at hr
            exact hr ▸ hp
          | @cons p₁ p₂ p₃ hadj rest ih =>
            intro hp₁ r hr
            have hp₂ : p₂.1 ∈ C_main.erase b := by
              rcases Finset.mem_union.mp p₂.2 with h | h
              · exact h
              · exact absurd hadj.symm (hno_edge p₂.1 h p₁.1 hp₁)
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact hp₁
            · exact ih hp₂ r hr'
        exact hstay w hx q hq
      have hyM : y ∈ C_main.erase b := hall ⟨y, hyU⟩ w.end_mem_support
      refine ⟨hx, hyM, ?_⟩
      let wT : T.Walk x y := w.map (⟨Subtype.val, fun h ↦ h⟩ : T.induce (U : Set V) →g T)
      have hsup : ∀ q ∈ wT.support, q ∈ C_main.erase b := by
        intro q hq
        rw [Walk.support_map, List.mem_map] at hq
        obtain ⟨r, hr, rfl⟩ := hq
        exact hall r hr
      exact ⟨wT.induce _ hsup⟩
    · rintro ⟨_, hyM, ⟨w⟩⟩
      refine ⟨Finset.mem_union_left _ hx, Finset.mem_union_left _ hyM, ?_⟩
      let f : T.induce (C_main.erase b : Set V) →g T.induce (U : Set V) :=
        ⟨fun p ↦ ⟨p.1, Finset.mem_union_left _ p.2⟩, fun h ↦ h⟩
      exact ⟨w.map f⟩
  have hcomp_ext : ∀ x ∈ C_ext, compOf T U x = compOf T C_ext x := by
    intro x hx
    ext y
    rw [mem_compOf_iff, mem_compOf_iff]
    constructor
    · rintro ⟨_, hyU, ⟨w⟩⟩
      have hall : ∀ q ∈ w.support, q.1 ∈ C_ext := by
        intro q hq
        have hstay : ∀ {p₁ p₂ : (U : Set V)} (ww : (T.induce (U : Set V)).Walk p₁ p₂),
            p₁.1 ∈ C_ext → ∀ r ∈ ww.support, r.1 ∈ C_ext := by
          intro p₁ p₂ ww
          induction ww with
          | nil =>
            intro hp r hr
            simp only [Walk.support_nil, List.mem_singleton] at hr
            exact hr ▸ hp
          | @cons p₁ p₂ p₃ hadj rest ih =>
            intro hp₁ r hr
            have hp₂ : p₂.1 ∈ C_ext := by
              rcases Finset.mem_union.mp p₂.2 with h | h
              · exact absurd hadj (hno_edge p₁.1 hp₁ p₂.1 h)
              · exact h
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact hp₁
            · exact ih hp₂ r hr'
        exact hstay w hx q hq
      have hyE : y ∈ C_ext := hall ⟨y, hyU⟩ w.end_mem_support
      refine ⟨hx, hyE, ?_⟩
      let wT : T.Walk x y := w.map (⟨Subtype.val, fun h ↦ h⟩ : T.induce (U : Set V) →g T)
      have hsup : ∀ q ∈ wT.support, q ∈ C_ext := by
        intro q hq
        rw [Walk.support_map, List.mem_map] at hq
        obtain ⟨r, hr, rfl⟩ := hq
        exact hall r hr
      exact ⟨wT.induce _ hsup⟩
    · rintro ⟨_, hyE, ⟨w⟩⟩
      refine ⟨Finset.mem_union_right _ hx, Finset.mem_union_right _ hyE, ?_⟩
      let f : T.induce (C_ext : Set V) →g T.induce (U : Set V) :=
        ⟨fun p ↦ ⟨p.1, Finset.mem_union_right _ p.2⟩, fun h ↦ h⟩
      exact ⟨w.map f⟩
  constructor
  · rw [herase]
    ext K
    simp only [Finset.mem_union, mem_compSets_iff]
    constructor
    · rintro ⟨x, hxU, rfl⟩
      rcases Finset.mem_union.mp hxU with hxM | hxE
      · exact Or.inl ⟨x, hxM, (hcomp_main x hxM).symm⟩
      · exact Or.inr ⟨x, hxE, (hcomp_ext x hxE).symm⟩
    · rintro (⟨x, hxM, rfl⟩ | ⟨x, hxE, rfl⟩)
      · exact ⟨x, Finset.mem_union_left _ hxM, hcomp_main x hxM⟩
      · exact ⟨x, Finset.mem_union_right _ hxE, hcomp_ext x hxE⟩
  · rw [Finset.disjoint_left]
    intro K hKM hKE
    obtain ⟨x, hxK⟩ := (isSubtreeSet_of_mem_compSets hKM).nonempty
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_of_mem_erase (subset_of_mem_compSets hKM hxK))
      (subset_of_mem_compSets hKE hxK)

/-- Helper: erasing `q ∈ C_ext` from `C_main ∪ C_ext` keeps every non-`b` component of
`(insert b C_ext).erase q` unchanged and merges the `b`-component `K_b = insert b C_ext'`
with `C_main`. -/
theorem compSets_union_erase_in_ext [DecidableEq V] {T : SimpleGraph V}
    {C_main C_ext : Finset V} (hmain_tree : IsSubtreeSet T C_main)
    {b q : V} (hb : b ∈ C_main) (hdisj : Disjoint C_main C_ext)
    (hadj_ext : ∀ u ∈ C_ext, ∀ v ∈ C_main, T.Adj u v → v = b) (hq : q ∈ C_ext) :
    let K_b := compOf T ((insert b C_ext).erase q) b
    let C_ext' := K_b.erase b
    (∀ K ∈ compSets T ((insert b C_ext).erase q), K ≠ K_b →
      K ∈ compSets T ((C_main ∪ C_ext).erase q)) ∧
    (C_main ∪ C_ext') ∈ compSets T ((C_main ∪ C_ext).erase q) ∧
    (∀ L ∈ compSets T ((C_main ∪ C_ext).erase q),
      L = C_main ∪ C_ext' ∨ (L ∈ compSets T ((insert b C_ext).erase q) ∧ L ≠ K_b)) ∧
    C_ext' ⊆ C_ext ∧
    K_b = insert b C_ext' := by
  have hqb : q ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj hb (h ▸ hq)
  have hqnotM : q ∉ C_main := fun h ↦ Finset.disjoint_left.mp hdisj h hq
  set E1 := (insert b C_ext).erase q
  set E2 := (C_main ∪ C_ext).erase q
  have hbE1 : b ∈ E1 := Finset.mem_erase.mpr ⟨hqb.symm, Finset.mem_insert_self b C_ext⟩
  have hbE2 : b ∈ E2 := Finset.mem_erase.mpr ⟨hqb.symm, Finset.mem_union_left _ hb⟩
  set K_b := compOf T E1 b
  set C_ext' := K_b.erase b
  have hKb_ins : K_b = insert b C_ext' := (Finset.insert_erase (mem_compOf_self hbE1)).symm
  have hCext'_sub_ext : C_ext' ⊆ C_ext := by
    intro x hx
    have hxne : x ≠ b := (Finset.mem_erase.mp hx).1
    have hx1 := Finset.mem_of_mem_erase (compOf_subset b (Finset.mem_of_mem_erase hx))
    exact (Finset.mem_insert.mp hx1).resolve_left hxne
  have hmain_reach_b : ∀ x ∈ C_main, x ∈ compOf T E2 b := by
    intro x hx
    refine mem_compOf_iff.mpr ⟨hbE2, Finset.mem_erase.mpr
      ⟨fun h ↦ hqnotM (h ▸ hx), Finset.mem_union_left _ hx⟩, ?_⟩
    obtain ⟨w⟩ := hmain_tree.connected ⟨b, hb⟩ ⟨x, hx⟩
    let f : T.induce (C_main : Set V) →g T.induce (E2 : Set V) :=
      ⟨fun p ↦ ⟨p.1, Finset.mem_erase.mpr
        ⟨fun h ↦ hqnotM (h ▸ p.2), Finset.mem_union_left _ p.2⟩⟩, fun h ↦ h⟩
    exact ⟨w.map f⟩
  have hE1_to_E2 : ∀ p : (E1 : Set V), p.1 ∈ E2 := by
    intro p
    refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp p.2).1, ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase p.2) with hp | hp
    · exact hp ▸ Finset.mem_union_left _ hb
    · exact Finset.mem_union_right _ hp
  have hcomp_b_eq : compOf T E2 b = C_main ∪ C_ext' := by
    ext x
    constructor
    · intro hx
      have hxU := Finset.mem_of_mem_erase (compOf_subset b hx)
      rcases Finset.mem_union.mp hxU with hxM | hxE
      · exact Finset.mem_union_left _ hxM
      · refine Finset.mem_union_right _ ?_
        have hxb : x ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj hb (h ▸ hxE)
        refine Finset.mem_erase.mpr ⟨hxb, ?_⟩
        obtain ⟨_, _, ⟨w⟩⟩ := mem_compOf_iff.mp hx
        have hex : ∀ {q₁ q₂ : (E2 : Set V)} (w' : (T.induce (E2 : Set V)).Walk q₁ q₂),
            (∃ r ∈ w'.support, r.1 ∈ C_main) → q₂.1 ∈ C_ext → q₂.1 ∈ K_b := by
          intro q₁ q₂ w'
          induction w' with
          | nil =>
            rintro ⟨r, hr, hrM⟩ hqE
            simp only [Walk.support_nil, List.mem_singleton] at hr
            exact absurd hqE (Finset.disjoint_left.mp hdisj (hr ▸ hrM))
          | @cons q₁ q₂ q₃ hadj' rest' ih' =>
            rintro ⟨r, hr, hrM⟩ hq₃
            by_cases hre' : ∃ r' ∈ rest'.support, r'.1 ∈ C_main
            · exact ih' hre' hq₃
            · have hq₁M : q₁.1 ∈ C_main := by
                rcases List.mem_cons.mp hr with rfl | hr'
                · exact hrM
                · exact absurd ⟨r, hr', hrM⟩ hre'
              have hq₂notM : q₂.1 ∉ C_main := fun h ↦ hre' ⟨q₂, rest'.start_mem_support, h⟩
              have hq₂E : q₂.1 ∈ C_ext :=
                (Finset.mem_union.mp (Finset.mem_of_mem_erase q₂.2)).resolve_left hq₂notM
              have hq₁b : q₁.1 = b := hadj_ext q₂.1 hq₂E q₁.1 hq₁M hadj'.symm
              have hsup : ∀ z ∈ (Walk.cons hadj' rest').support, z.1 ∈ E1 := by
                intro z hz
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact hq₁b ▸ hbE1
                · have hznotM : z.1 ∉ C_main := fun h ↦ hre' ⟨z, hz', h⟩
                  have hzE : z.1 ∈ C_ext :=
                    (Finset.mem_union.mp (Finset.mem_of_mem_erase z.2)).resolve_left hznotM
                  exact Finset.mem_erase.mpr
                    ⟨(Finset.mem_erase.mp z.2).1, Finset.mem_insert_of_mem hzE⟩
              refine mem_compOf_iff.mpr ⟨hbE1, Finset.mem_erase.mpr
                ⟨(Finset.mem_erase.mp q₃.2).1, Finset.mem_insert_of_mem hq₃⟩, ?_⟩
              let wT : T.Walk q₁.1 q₃.1 :=
                (Walk.cons hadj' rest').map (⟨Subtype.val, fun h ↦ h⟩ : T.induce (E2 : Set V) →g T)
              have hsupT : ∀ z ∈ wT.support, z ∈ E1 := by
                intro z hz
                rw [Walk.support_map, List.mem_map] at hz
                obtain ⟨r, hr, rfl⟩ := hz
                exact hsup r hr
              exact ⟨hq₁b ▸ wT.induce _ hsupT⟩
        exact hex w ⟨⟨b, hbE2⟩, w.start_mem_support, hb⟩ hxE
    · intro hx
      rcases Finset.mem_union.mp hx with hxM | hxE'
      · exact hmain_reach_b x hxM
      · have hxKb : x ∈ K_b := Finset.mem_of_mem_erase hxE'
        obtain ⟨_, hx1, ⟨w⟩⟩ := mem_compOf_iff.mp hxKb
        refine mem_compOf_iff.mpr ⟨hbE2, hE1_to_E2 ⟨x, hx1⟩, ?_⟩
        let f : T.induce (E1 : Set V) →g T.induce (E2 : Set V) :=
          ⟨fun p ↦ ⟨p.1, hE1_to_E2 p⟩, fun h ↦ h⟩
        exact ⟨w.map f⟩
  have hother_eq : ∀ x ∈ E1, x ∉ K_b → compOf T E2 x = compOf T E1 x := by
    intro x hx1 hxnot
    have hxb : x ≠ b := fun h ↦ hxnot (h ▸ mem_compOf_self hbE1)
    have hxE : x ∈ C_ext := (Finset.mem_insert.mp (Finset.mem_of_mem_erase hx1)).resolve_left hxb
    have hxE2 : x ∈ E2 := hE1_to_E2 ⟨x, hx1⟩
    ext y
    constructor
    · intro hy
      have hnoM : ∀ z ∈ compOf T E2 x, z ∉ C_main := by
        intro z hz hzM
        have hzx : x ∈ compOf T E2 z := mem_compOf_symm hz
        rw [compOf_eq_of_mem (hmain_reach_b z hzM), hcomp_b_eq] at hzx
        rcases Finset.mem_union.mp hzx with h | h
        · exact Finset.disjoint_left.mp hdisj h hxE
        · exact hxnot (Finset.mem_of_mem_erase h)
      obtain ⟨_, hy2, ⟨w⟩⟩ := mem_compOf_iff.mp hy
      have hsup : ∀ r ∈ w.support, r.1 ∈ E1 := by
        intro r hr
        have hrnotM : r.1 ∉ C_main := by
          apply hnoM r.1
          exact mem_compOf_iff.mpr ⟨hxE2, r.2, ⟨w.takeUntil r hr⟩⟩
        have hrE : r.1 ∈ C_ext :=
          (Finset.mem_union.mp (Finset.mem_of_mem_erase r.2)).resolve_left hrnotM
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp r.2).1, Finset.mem_insert_of_mem hrE⟩
      refine mem_compOf_iff.mpr ⟨hx1, hsup ⟨y, hy2⟩ w.end_mem_support, ?_⟩
      let wT : T.Walk x y := w.map (⟨Subtype.val, fun h ↦ h⟩ : T.induce (E2 : Set V) →g T)
      have hsupT : ∀ z ∈ wT.support, z ∈ E1 := by
        intro z hz
        rw [Walk.support_map, List.mem_map] at hz
        obtain ⟨r, hr, rfl⟩ := hz
        exact hsup r hr
      exact ⟨wT.induce _ hsupT⟩
    · intro hy
      obtain ⟨_, hy1, ⟨w⟩⟩ := mem_compOf_iff.mp hy
      refine mem_compOf_iff.mpr ⟨hxE2, hE1_to_E2 ⟨y, hy1⟩, ?_⟩
      let f : T.induce (E1 : Set V) →g T.induce (E2 : Set V) :=
        ⟨fun p ↦ ⟨p.1, hE1_to_E2 p⟩, fun h ↦ h⟩
      exact ⟨w.map f⟩
  refine ⟨?_, ?_, ?_, hCext'_sub_ext, hKb_ins⟩
  · intro K hK hKne
    obtain ⟨x, hx1, rfl⟩ := mem_compSets_iff.mp hK
    have hxnot : x ∉ K_b := fun h ↦ hKne (compOf_eq_of_mem h)
    rw [← hother_eq x hx1 hxnot]
    exact mem_compSets_iff.mpr ⟨x, hE1_to_E2 ⟨x, hx1⟩, rfl⟩
  · rw [← hcomp_b_eq]
    exact mem_compSets_iff.mpr ⟨b, hbE2, rfl⟩
  · intro L hL
    obtain ⟨x, hx2, rfl⟩ := mem_compSets_iff.mp hL
    by_cases hxB : x ∈ compOf T E2 b
    · left
      rw [compOf_eq_of_mem hxB, hcomp_b_eq]
    · right
      have hxnotM : x ∉ C_main := fun h ↦ hxB (hmain_reach_b x h)
      have hxE : x ∈ C_ext :=
        (Finset.mem_union.mp (Finset.mem_of_mem_erase hx2)).resolve_left hxnotM
      have hx1 : x ∈ E1 :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx2).1, Finset.mem_insert_of_mem hxE⟩
      have hxnotKb : x ∉ K_b := fun h ↦ hxB (by
        rw [hcomp_b_eq]
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr
          ⟨fun heq ↦ hxnotM (heq ▸ hb), h⟩))
      rw [hother_eq x hx1 hxnotKb]
      exact ⟨mem_compSets_iff.mpr ⟨x, hx1, rfl⟩, fun h ↦ hxnotKb (h ▸ mem_compOf_self hx1)⟩

/-- Helper: erasing `q ∈ C_main` (`q ≠ b`) from `C_main ∪ C_ext` (when `insert b C_ext` is
connected) keeps every non-`b` component of `C_main.erase q` unchanged and merges the
`b`-component `K_b` of `C_main.erase q` with `C_ext`. -/
theorem compSets_union_erase_in_main [DecidableEq V] {T : SimpleGraph V}
    {C_main C_ext : Finset V} {b q : V} (hext_tree : IsSubtreeSet T (insert b C_ext))
    (hb : b ∈ C_main) (hq : q ∈ C_main) (hqb : q ≠ b)
    (hdisj : Disjoint C_main C_ext)
    (hadj_ext : ∀ u ∈ C_ext, ∀ v ∈ C_main, T.Adj u v → v = b) :
    let K_b := compOf T (C_main.erase q) b
    (∀ K ∈ compSets T (C_main.erase q), K ≠ K_b →
      K ∈ compSets T ((C_main ∪ C_ext).erase q)) ∧
    (K_b ∪ C_ext) ∈ compSets T ((C_main ∪ C_ext).erase q) ∧
    (∀ L ∈ compSets T ((C_main ∪ C_ext).erase q),
      L = K_b ∪ C_ext ∨ (L ∈ compSets T (C_main.erase q) ∧ L ≠ K_b)) := by
  have hdisj_sw : Disjoint (insert b C_ext) (C_main.erase b) := by
    rw [Finset.disjoint_left]
    intro x hx hxM
    rcases Finset.mem_insert.mp hx with rfl | hxE
    · exact (Finset.mem_erase.mp hxM).1 rfl
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hxM) hxE
  have hadj_sw : ∀ u ∈ C_main.erase b, ∀ v ∈ insert b C_ext, T.Adj u v → v = b := by
    intro u hu v hv hadj
    rcases Finset.mem_insert.mp hv with rfl | hvE
    · rfl
    · exact absurd (hadj_ext v hvE u (Finset.mem_of_mem_erase hu) hadj.symm)
        (Finset.mem_erase.mp hu).1
  have hqM : q ∈ C_main.erase b := Finset.mem_erase.mpr ⟨hqb, hq⟩
  have hU_eq : (insert b C_ext) ∪ (C_main.erase b) = C_main ∪ C_ext := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ((rfl | h) | ⟨_, h⟩)
      · exact Or.inl hb
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · by_cases hxb : x = b
        · exact Or.inl (Or.inl hxb)
        · exact Or.inr ⟨hxb, h⟩
      · exact Or.inl (Or.inr h)
  have hIns_eq : insert b (C_main.erase b) = C_main := Finset.insert_erase hb
  have hres := compSets_union_erase_in_ext hext_tree (Finset.mem_insert_self b C_ext)
    hdisj_sw hadj_sw hqM
  rw [hU_eq, hIns_eq] at hres
  obtain ⟨h1, h2, h3, _, _⟩ := hres
  have hKb_eq : (insert b C_ext) ∪ (compOf T (C_main.erase q) b).erase b =
      compOf T (C_main.erase q) b ∪ C_ext := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    have hb_in_Kb : b ∈ compOf T (C_main.erase q) b :=
      mem_compOf_self (Finset.mem_erase.mpr ⟨hqb.symm, hb⟩)
    constructor
    · rintro ((rfl | h) | ⟨_, h⟩)
      · exact Or.inl hb_in_Kb
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · by_cases hxb : x = b
        · exact Or.inl (Or.inl hxb)
        · exact Or.inr ⟨hxb, h⟩
      · exact Or.inl (Or.inr h)
  rw [hKb_eq] at h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Atomic Interleaving Lemma A (Attach at boundary `b`)**:
Appending `after` to `cs` at boundary `b` gives `IsDecisionTree T (C_main ∪ C_ext)`. -/
theorem isDecisionTree_attachAtBoundary [DecidableEq V] {T : SimpleGraph V}
    {C_main C_ext : Finset V} {b : V} (hb : b ∈ C_main) (hdisj : Disjoint C_main C_ext)
    (hadj_ext : ∀ u ∈ C_ext, ∀ v ∈ C_main, T.Adj u v → v = b)
    {cs after : List (SearchTree V)}
    (hmain : IsDecisionTree T C_main (.node b cs))
    (hext : ValidSpine1 T C_ext b [] after) :
    IsDecisionTree T (C_main ∪ C_ext) (.node b (cs ++ after)) := by
  obtain ⟨_, hcs, hcs_nd, hcs_cov⟩ := isDecisionTree_node_iff.mp hmain
  have hext_dt : IsDecisionTree T (insert b C_ext) (.node b after) :=
    validSpine1_nil_iff.mp hext
  obtain ⟨_, haft, haft_nd, haft_cov⟩ := isDecisionTree_node_iff.mp hext_dt
  have hbnotE : b ∉ C_ext := fun h ↦ Finset.disjoint_left.mp hdisj hb h
  have heraseE : (insert b C_ext).erase b = C_ext := Finset.erase_insert hbnotE
  rw [heraseE] at haft haft_cov
  obtain ⟨hU, hdisjC⟩ := compSets_union_erase_boundary hb hdisj hadj_ext
  rw [isDecisionTree_node_iff]
  refine ⟨Finset.mem_union_left _ hb, ?_, ?_, ?_⟩
  · intro d hd
    rw [hU, Finset.mem_union]
    rcases List.mem_append.mp hd with h | h
    · exact ⟨Or.inl (hcs d h).1, (hcs d h).2⟩
    · exact ⟨Or.inr (haft d h).1, (haft d h).2⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hcs_nd, haft_nd, ?_⟩
    intro K₁ hK₁ K₂ hK₂ heq
    subst heq
    obtain ⟨d₁, hd₁, rfl⟩ := List.mem_map.mp hK₁
    obtain ⟨d₂, hd₂, hEq⟩ := List.mem_map.mp hK₂
    exact Finset.disjoint_left.mp hdisjC (hcs d₁ hd₁).1 (hEq ▸ (haft d₂ hd₂).1)
  · intro K hK
    rw [hU, Finset.mem_union] at hK
    rcases hK with hKM | hKE
    · obtain ⟨d, hd, hdv⟩ := hcs_cov K hKM
      exact ⟨d, List.mem_append_left _ hd, hdv⟩
    · obtain ⟨d, hd, hdv⟩ := haft_cov K hKE
      exact ⟨d, List.mem_append_right _ hd, hdv⟩

/-- **Atomic Interleaving Lemma B (Prepend one step from `C_ext`)**. -/
theorem isDecisionTree_prependExtStep [DecidableEq V] {T : SimpleGraph V}
    {C_main C_ext : Finset V} (hmain_tree : IsSubtreeSet T C_main) {b : V} (hb : b ∈ C_main)
    (hdisj : Disjoint C_main C_ext)
    (hadj_ext : ∀ u ∈ C_ext, ∀ v ∈ C_main, T.Adj u v → v = b)
    {st : SpineStep V} {rest : List (SpineStep V)} {after : List (SearchTree V)}
    (hext : ValidSpine1 T C_ext b (st :: rest) after) :
    let K_b := compOf T ((insert b C_ext).erase st.q) b
    let C_ext' := K_b.erase b
    ValidSpine1 T C_ext' b rest after ∧
    IsSubtreeSet T (insert b C_ext') ∧
    C_ext' ⊆ C_ext ∧
    (∀ D_rest : SearchTree V, IsDecisionTree T (C_main ∪ C_ext') D_rest →
      IsDecisionTree T (C_main ∪ C_ext) (.node st.q (st.offSpine ++ [D_rest]))) := by
  have hqE : st.q ∈ C_ext := hext.1 st List.mem_cons_self
  have hqb : st.q ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj hb (h ▸ hqE)
  have hdt := hext.2
  rw [applySteps_cons, isDecisionTree_node_iff] at hdt
  obtain ⟨_, hch, hch_nd, hch_cov⟩ := hdt
  obtain ⟨hkeep, hKb_mem, hcovU, hCext'_sub, hKb_ins⟩ :=
    compSets_union_erase_in_ext hmain_tree hb hdisj hadj_ext hqE
  set K_b := compOf T ((insert b C_ext).erase st.q) b
  set C_ext' := K_b.erase b
  have hKb_tree : IsSubtreeSet T (insert b C_ext') := by
    rw [← hKb_ins]
    exact isSubtreeSet_compOf (Finset.mem_erase.mpr ⟨hqb.symm, Finset.mem_insert_self b C_ext⟩)
  have hcont_dt : IsDecisionTree T (applySteps rest (.node b after)).verts
      (applySteps rest (.node b after)) :=
    (hch _ (List.mem_append_right _ List.mem_cons_self)).2
  have hcont_comp : (applySteps rest (.node b after)).verts ∈
      compSets T ((insert b C_ext).erase st.q) :=
    (hch _ (List.mem_append_right _ List.mem_cons_self)).1
  have hb_in_cont : b ∈ (applySteps rest (.node b after)).verts := by
    have hgen : ∀ l : List (SpineStep V), b ∈ (applySteps l (.node b after)).verts := by
      intro l
      induction l with
      | nil => simp [applySteps]
      | cons s r ih =>
        rw [applySteps_cons, SearchTree.mem_verts_node_iff]
        exact Or.inr ⟨_, List.mem_append_right _ List.mem_cons_self, ih⟩
    exact hgen rest
  have hcont_eq_Kb : (applySteps rest (.node b after)).verts = K_b :=
    (compOf_eq_of_mem_compSets hcont_comp hb_in_cont).symm
  have hrest_valid : ValidSpine1 T C_ext' b rest after := by
    refine ⟨?_, ?_⟩
    · intro s hs
      have hs_in : s.q ∈ (applySteps rest (.node b after)).verts := by
        have hgen : ∀ l : List (SpineStep V), ∀ s' ∈ l,
            s'.q ∈ (applySteps l (.node b after)).verts := by
          intro l
          induction l with
          | nil => intro _ h; simp at h
          | cons a r ih =>
            intro s' hs'
            rw [applySteps_cons, SearchTree.mem_verts_node_iff]
            rcases List.mem_cons.mp hs' with rfl | hs''
            · exact Or.inl rfl
            · exact Or.inr ⟨_, List.mem_append_right _ List.mem_cons_self, ih s' hs''⟩
        exact hgen rest s hs
      rw [hcont_eq_Kb] at hs_in
      have hsq_ne_b : s.q ≠ b := fun h ↦
        Finset.disjoint_left.mp hdisj hb (h ▸ hext.1 s (List.mem_cons_of_mem _ hs))
      exact Finset.mem_erase.mpr ⟨hsq_ne_b, hs_in⟩
    · rwa [← hKb_ins, ← hcont_eq_Kb]
  have hoff_ne_Kb : ∀ d ∈ st.offSpine, d.verts ≠ K_b := by
    intro d hd hEq
    rw [List.map_append, List.map_singleton, List.nodup_append] at hch_nd
    exact hch_nd.2.2 d.verts (List.mem_map.mpr ⟨d, hd, rfl⟩)
      (applySteps rest (.node b after)).verts List.mem_cons_self (hEq.trans hcont_eq_Kb.symm)
  refine ⟨hrest_valid, hKb_tree, hCext'_sub, fun D_rest hDrest ↦ ?_⟩
  rw [isDecisionTree_node_iff]
  refine ⟨Finset.mem_union_right _ hqE, ?_, ?_, ?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd_off | hd_r
    · exact ⟨hkeep d.verts (hch d (List.mem_append_left _ hd_off)).1 (hoff_ne_Kb d hd_off),
        (hch d (List.mem_append_left _ hd_off)).2⟩
    · rw [List.mem_singleton] at hd_r; subst hd_r
      rw [hDrest.verts_eq]
      exact ⟨hKb_mem, hDrest⟩
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    rw [List.map_append, List.map_singleton, List.nodup_append] at hch_nd
    refine ⟨hch_nd.1, List.nodup_singleton _, ?_⟩
    intro K hK K' hK' heq
    rw [List.mem_singleton] at hK'; subst hK'; subst heq
    obtain ⟨d, hd, hdv⟩ := List.mem_map.mp hK
    have hKb_in : b ∈ D_rest.verts := hDrest.verts_eq ▸ Finset.mem_union_left _ hb
    rw [← hdv] at hKb_in
    have hcomp_d := (hch d (List.mem_append_left _ hd)).1
    exact hoff_ne_Kb d hd (compOf_eq_of_mem_compSets hcomp_d hKb_in).symm
  · intro L hL
    rcases hcovU L hL with rfl | ⟨hL1, hLne⟩
    · exact ⟨D_rest, List.mem_append_right _ List.mem_cons_self, hDrest.verts_eq⟩
    · obtain ⟨d, hd, hdv⟩ := hch_cov L hL1
      rcases List.mem_append.mp hd with hd_off | hd_r
      · exact ⟨d, List.mem_append_left _ hd_off, hdv⟩
      · rw [List.mem_singleton] at hd_r; subst hd_r
        exact absurd (hdv.symm.trans hcont_eq_Kb) hLne

/-- **Atomic Interleaving Lemma C (Step into `C_main` toward `b`)**. -/
theorem isDecisionTree_replaceChildAtBoundary [DecidableEq V] {T : SimpleGraph V}
    {C_main C_ext : Finset V} {b q : V} (hext_tree : IsSubtreeSet T (insert b C_ext))
    (hb : b ∈ C_main) (hqb : q ≠ b) (hdisj : Disjoint C_main C_ext)
    (hadj_ext : ∀ u ∈ C_ext, ∀ v ∈ C_main, T.Adj u v → v = b)
    {cs_other : List (SearchTree V)} {d_b D_b' : SearchTree V}
    (hmain : IsDecisionTree T C_main (.node q (cs_other ++ [d_b])))
    (hb_in_db : b ∈ d_b.verts)
    (hDb' : IsDecisionTree T (d_b.verts ∪ C_ext) D_b') :
    IsDecisionTree T (C_main ∪ C_ext) (.node q (cs_other ++ [D_b'])) := by
  obtain ⟨hqM, hch, hch_nd, hch_cov⟩ := isDecisionTree_node_iff.mp hmain
  obtain ⟨hkeep, hKb_mem, hcovU⟩ :=
    compSets_union_erase_in_main hext_tree hb hqM hqb hdisj hadj_ext
  set K_b := compOf T (C_main.erase q) b
  have hdb_comp : d_b.verts ∈ compSets T (C_main.erase q) :=
    (hch d_b (List.mem_append_right _ List.mem_cons_self)).1
  have hdb_eq : d_b.verts = K_b := (compOf_eq_of_mem_compSets hdb_comp hb_in_db).symm
  have hoth_ne : ∀ d ∈ cs_other, d.verts ≠ K_b := by
    intro d hd hEq
    rw [List.map_append, List.map_singleton, List.nodup_append] at hch_nd
    exact hch_nd.2.2 d.verts (List.mem_map.mpr ⟨d, hd, rfl⟩)
      d_b.verts List.mem_cons_self (hEq.trans hdb_eq.symm)
  rw [isDecisionTree_node_iff]
  refine ⟨Finset.mem_union_left _ hqM, ?_, ?_, ?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd_o | hd_b
    · exact ⟨hkeep d.verts (hch d (List.mem_append_left _ hd_o)).1 (hoth_ne d hd_o),
        (hch d (List.mem_append_left _ hd_o)).2⟩
    · rw [List.mem_singleton] at hd_b; subst hd_b
      rw [hDb'.verts_eq, hdb_eq]
      exact ⟨hKb_mem, hdb_eq ▸ hDb'⟩
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    rw [List.map_append, List.map_singleton, List.nodup_append] at hch_nd
    refine ⟨hch_nd.1, List.nodup_singleton _, ?_⟩
    intro K hK K' hK' heq
    rw [List.mem_singleton] at hK'; subst hK'; subst heq
    obtain ⟨d, hd, hdv⟩ := List.mem_map.mp hK
    have hbd : b ∈ d.verts := by
      rw [hdv, hDb'.verts_eq]
      exact Finset.mem_union_left _ hb_in_db
    exact hoth_ne d hd (compOf_eq_of_mem_compSets
      (hch d (List.mem_append_left _ hd)).1 hbd).symm
  · intro L hL
    rcases hcovU L hL with rfl | ⟨hL1, hLne⟩
    · exact ⟨D_b', List.mem_append_right _ List.mem_cons_self, hdb_eq ▸ hDb'.verts_eq⟩
    · obtain ⟨d, hd, hdv⟩ := hch_cov L hL1
      rcases List.mem_append.mp hd with hd_o | hd_b
      · exact ⟨d, List.mem_append_left _ hd_o, hdv⟩
      · rw [List.mem_singleton] at hd_b; subst hd_b
        exact absurd (hdv.symm.trans hdb_eq) hLne

/-- Convenience: an `IsCluster1 T S b C_ext` gives `IsSubtreeSet T (insert b C_ext)` whenever
`IsSubtreeSet T S`. -/
theorem IsCluster1.isSubtreeSet_insert [DecidableEq V] {T : SimpleGraph V}
    {S C_ext : Finset V} {b : V} (hS : IsSubtreeSet T S) (hC : IsCluster1 T S b C_ext) :
    IsSubtreeSet T (insert b C_ext) := by
  obtain ⟨hbS, _, hCsub, _⟩ := isCluster1_iff.mp hC
  set U := insert b C_ext
  have hbU : b ∈ U := Finset.mem_insert_self b C_ext
  have hne : U.Nonempty := ⟨b, hbU⟩
  have : Nonempty (U : Set V) := ⟨⟨b, hbU⟩⟩
  refine isSubtreeSet_iff.mpr ⟨hne, Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  have hreach_b : ∀ z (hz : z ∈ U),
      (T.induce (U : Set V)).Reachable ⟨z, hz⟩ ⟨b, hbU⟩ := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzE
    · exact Reachable.refl _
    · obtain ⟨w⟩ := hS.connected ⟨z, Finset.mem_of_mem_erase (hCsub hzE)⟩ ⟨b, hbS⟩
      have hgo : ∀ {p₁ p₂ : (S : Set V)} (ww : (T.induce (S : Set V)).Walk p₁ p₂),
          (hp₁ : p₁.1 ∈ C_ext) → p₂.1 = b →
          (T.induce (U : Set V)).Reachable ⟨p₁.1, Finset.mem_insert_of_mem hp₁⟩ ⟨b, hbU⟩ := by
        intro p₁ p₂ ww
        induction ww with
        | nil =>
          intro hp₁ hpb
          exact absurd (hpb ▸ hp₁) (fun h ↦ (Finset.mem_erase.mp (hCsub h)).1 rfl)
        | @cons p₁ p₂ p₃ hadj rest ih =>
          intro hp₁ hp₃
          by_cases hp₂b : p₂.1 = b
          · exact Adj.reachable (hp₂b ▸ hadj)
          · have hp₂E : p₂.1 ∈ C_ext :=
              (hC.adj_boundary hp₁ p₂.2 hadj).resolve_right hp₂b
            exact (Adj.reachable (show (T.induce (U : Set V)).Adj
              ⟨p₁.1, Finset.mem_insert_of_mem hp₁⟩ ⟨p₂.1, Finset.mem_insert_of_mem hp₂E⟩ from
              hadj)).trans (ih hp₂E hp₃)
      exact hgo w hzE rfl
  exact (hreach_b x hx).trans (hreach_b y hy).symm

/-- Order-preserving interleaving witness between two lists. -/
inductive Interleaves {α : Type*} : List α → List α → List α → Prop where
  | nil : Interleaves [] [] []
  | left (x : α) {l₁ l₂ l : List α} : Interleaves l₁ l₂ l → Interleaves (x :: l₁) l₂ (x :: l)
  | right (y : α) {l₁ l₂ l : List α} : Interleaves l₁ l₂ l → Interleaves l₁ (y :: l₂) (y :: l)

theorem Interleaves.append_right {α : Type*} :
    ∀ (l₁ l₂ : List α), Interleaves l₁ l₂ (l₁ ++ l₂)
  | [], [] => .nil
  | [], y :: l₂ => .right y (Interleaves.append_right [] l₂)
  | x :: l₁, l₂ => .left x (Interleaves.append_right l₁ l₂)

theorem Interleaves.append {α : Type*} {a₁ b₁ c₁ a₂ b₂ c₂ : List α}
    (h₁ : Interleaves a₁ b₁ c₁) (h₂ : Interleaves a₂ b₂ c₂) :
    Interleaves (a₁ ++ a₂) (b₁ ++ b₂) (c₁ ++ c₂) := by
  induction h₁ with
  | nil => exact h₂
  | left x _ ih => exact .left x ih
  | right y _ ih => exact .right y ih

theorem Interleaves.flatMap {α β : Type*} (f g h : α → List β)
    (hfg : ∀ x, Interleaves (f x) (g x) (h x)) :
    ∀ l : List α, Interleaves (l.flatMap f) (l.flatMap g) (l.flatMap h)
  | [] => .nil
  | x :: xs => by
    simp only [List.flatMap_cons]
    exact (hfg x).append (Interleaves.flatMap f g h hfg xs)

/-- **Master 1-Boundary Merge Validity Theorem**:
Any order-preserving interleaving of valid 1-boundary spines for disjoint clusters `(C₁, a)` and
`(C₂, a)` (with `insert a C₁` and `insert a C₂` connected and no direct edge between `C₁` and `C₂`)
yields a valid 1-boundary spine for `(C₁ ∪ C₂, a)`. -/
theorem validSpine1_of_interleaves [DecidableEq V] {T : SimpleGraph V} {a : V}
    {C₁ C₂ : Finset V} (hT₁ : IsSubtreeSet T (insert a C₁)) (hT₂ : IsSubtreeSet T (insert a C₂))
    (hdisj : Disjoint C₁ C₂) (ha₁ : a ∉ C₁) (ha₂ : a ∉ C₂)
    (hno_edge : ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ T.Adj u v)
    {s₁ s₂ s : List (SpineStep V)} {aft₁ aft₂ : List (SearchTree V)}
    (hint : Interleaves s₁ s₂ s)
    (h₁ : ValidSpine1 T C₁ a s₁ aft₁) (h₂ : ValidSpine1 T C₂ a s₂ aft₂) :
    ValidSpine1 T (C₁ ∪ C₂) a s (aft₁ ++ aft₂) := by
  induction hint generalizing C₁ C₂ with
  | nil =>
    rw [validSpine1_nil_iff]
    have hmain_eq : insert a C₁ ∪ C₂ = insert a (C₁ ∪ C₂) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [← hmain_eq]
    have hdisj' : Disjoint (insert a C₁) C₂ := Finset.disjoint_insert_left.mpr ⟨ha₂, hdisj⟩
    have hadj' : ∀ u ∈ C₂, ∀ v ∈ insert a C₁, T.Adj u v → v = a := by
      intro u hu v hv hadj
      rcases Finset.mem_insert.mp hv with rfl | hv₁
      · rfl
      · exact absurd hadj.symm (hno_edge v hv₁ u hu)
    exact isDecisionTree_attachAtBoundary (Finset.mem_insert_self a C₁) hdisj' hadj'
      (validSpine1_nil_iff.mp h₁) h₂
  | left st hint ih =>
    have hdisj' : Disjoint (insert a C₂) C₁ := Finset.disjoint_insert_left.mpr ⟨ha₁, hdisj.symm⟩
    have hadj' : ∀ u ∈ C₁, ∀ v ∈ insert a C₂, T.Adj u v → v = a := by
      intro u hu v hv hadj
      rcases Finset.mem_insert.mp hv with rfl | hv₂
      · rfl
      · exact absurd hadj (hno_edge u hu v hv₂)
    obtain ⟨hrest₁, hT₁', hC₁'_sub, hwrap⟩ :=
      isDecisionTree_prependExtStep hT₂ (Finset.mem_insert_self a C₂) hdisj' hadj' h₁
    set C₁' := (compOf T ((insert a C₁).erase st.q) a).erase a
    have hrec := ih hT₁' hT₂ (hdisj.mono_left hC₁'_sub) (fun h ↦ ha₁ (hC₁'_sub h)) ha₂
      (fun u hu v hv ↦ hno_edge u (hC₁'_sub hu) v hv) hrest₁ h₂
    have hU_eq : insert a C₂ ∪ C₁ = insert a (C₁ ∪ C₂) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hU'_eq : insert a C₂ ∪ C₁' = insert a (C₁' ∪ C₂) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Finset.mem_union_left _ (h₁.1 x List.mem_cons_self)
      · exact (Finset.union_subset_union_left hC₁'_sub) (hrec.1 x hx')
    · rw [applySteps_cons, ← hU_eq]
      exact hwrap _ (hU'_eq ▸ hrec.2)
  | right st hint ih =>
    have hdisj' : Disjoint (insert a C₁) C₂ := Finset.disjoint_insert_left.mpr ⟨ha₂, hdisj⟩
    have hadj' : ∀ u ∈ C₂, ∀ v ∈ insert a C₁, T.Adj u v → v = a := by
      intro u hu v hv hadj
      rcases Finset.mem_insert.mp hv with rfl | hv₁
      · rfl
      · exact absurd hadj.symm (hno_edge v hv₁ u hu)
    obtain ⟨hrest₂, hT₂', hC₂'_sub, hwrap⟩ :=
      isDecisionTree_prependExtStep hT₁ (Finset.mem_insert_self a C₁) hdisj' hadj' h₂
    set C₂' := (compOf T ((insert a C₂).erase st.q) a).erase a
    have hrec := ih hT₁ hT₂' (hdisj.mono_right hC₂'_sub) ha₁ (fun h ↦ ha₂ (hC₂'_sub h))
      (fun u hu v hv ↦ hno_edge u hu v (hC₂'_sub hv)) h₁ hrest₂
    have hU_eq : insert a C₁ ∪ C₂ = insert a (C₁ ∪ C₂) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hU'_eq : insert a C₁ ∪ C₂' = insert a (C₁ ∪ C₂') := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Finset.mem_union_right _ (h₂.1 x List.mem_cons_self)
      · exact (Finset.union_subset_union_right hC₂'_sub) (hrec.1 x hx')
    · rw [applySteps_cons, ← hU_eq]
      exact hwrap _ (hU'_eq ▸ hrec.2)

end SpineStepsAndInterleaving

end Papers.arxiv_2504_17887
