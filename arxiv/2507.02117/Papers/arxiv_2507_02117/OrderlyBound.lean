module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Vanderkam, "A Computational Proof of
   the Highest-Scoring Boggle Board", arXiv:2507.02117, https://arxiv.org/abs/2507.02117.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02117.BuildTree
public import Papers.arxiv_2507_02117.MergeBranch
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Branch and Bound, `orderly_bound`, Hybrid Global Search, and Worked Examples

This module formalizes the Branch and Bound algorithms and concrete worked examples from
Dan Vanderkam, *"A Computational Proof of the Highest-Scoring Boggle Board"* (`arXiv:2507.02117`):

- **Listing 2 (`abstractBranchAndBound`):** soundness and completeness of generic Branch and Bound
  over finite search spaces (`mem_abstractBranchAndBound_iff`).
- **Listing 7 (`orderlyBoundStep`, `orderlyBound`):**
  - Stack-invariant lemma (`orderlyBoundStep_step_invariant`):
    `points + ∑_{n ∈ stack} F(n, B) = F(root, B)` for all compatible boards `B`.
  - Exact soundness and completeness theorem (`mem_orderlyBound_iff`, `orderlyBound_complete`,
    `orderlyBound_sound`): `orderlyBound` finds all and only boards `B ∈ C` with
    `F(root, B) ≥ S_high`, instantiated to both `buildTree` (`M(B)`) and `buildTreeDedup` (`D(B)`).
- **Final Hybrid Branch and Bound Algorithm (`hybridSearchStep`, `hybridBranchAndBound`):**
  combines deep `branchOne` merging with switchover (`paperSwitchover` or arbitrary policy) to
  `orderlyBound` and exact `boggleScore` filtering, proving exact recovery of
  `{ B ∈ C | S(B) ≥ S_high }` (`mem_hybridBranchAndBound_iff`) and symmetry-reduced global
  optimality certification (`globalOptimum_of_symmetrySearch`).
- **Paper Worked Examples and Non-Vacuity Witnesses:**
  - The `2 × 3` board `E B E / E F E` with `{BEE, FEE, BEEF}`: exact verification that
    `S(B) = 3`, `D(B) = 6`, `M(B) = 12`, and strict bound tightening under `buildTreeDedup` on
    `{E, X} B {E, X} / {E, X} F {E, X}`.
  - The `2 × 2` board class `T E / {A, O} D` with `{DOTE, TOED, DATE, ATE, ETA, EAT, TEA, TOE}`:
    strict inconsistent-choice overcount and strict bound tightening under `branchOne`.
  - An end-to-end verified `2 × 2` symmetry-reduced global optimality certificate via
    `globalOptimum_of_symmetrySearch`.
-/

public section

namespace Papers.arxiv_2507_02117

/-! ### Listing 2: Abstract Branch and Bound -/

/-- **Listing 2 (Abstract Branch and Bound):** recursively prunes any finite subset `S` with
`bound S < S_high`, evaluates singleton sets directly, and branches otherwise. -/
@[expose] def abstractBranchAndBound {α : Type*} [DecidableEq α]
    (score : α → ℕ) (bound : Finset α → ℕ) (branchSet : Finset α → List (Finset α))
    (S_high : ℕ) (S : Finset α) : Finset α :=
  if S.card ≤ 1 then
    S.filter fun x => S_high ≤ score x
  else if bound S < S_high then
    ∅
  else
    (branchSet S).attach.foldr
      (fun ⟨T, _⟩ acc =>
        if _ : T.card < S.card then
          abstractBranchAndBound score bound branchSet S_high T ∪ acc
        else acc)
      ∅
termination_by S.card

/-- **Correctness of Listing 2 (Branch and Bound):** given a valid upper bound and a
covering, strictly shrinking branching rule, `abstractBranchAndBound` returns exactly the elements
`x ∈ S` with `score x ≥ S_high`. -/
theorem mem_abstractBranchAndBound_iff {α : Type*} [DecidableEq α]
    (score : α → ℕ) (bound : Finset α → ℕ) (branchSet : Finset α → List (Finset α))
    (hbound : ∀ T x, x ∈ T → score x ≤ bound T)
    (hbranch : ∀ T, 1 < T.card →
      (∀ x ∈ T, ∃ U ∈ branchSet T, x ∈ U) ∧
      (∀ U ∈ branchSet T, U ⊆ T ∧ U.card < T.card))
    (S_high : ℕ) (S : Finset α) (x : α) :
    x ∈ abstractBranchAndBound score bound branchSet S_high S ↔ x ∈ S ∧ S_high ≤ score x := by
  rw [abstractBranchAndBound]
  by_cases h1 : S.card ≤ 1
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases hlt : bound S < S_high
    · simp only [hlt, ↓reduceIte, Finset.notMem_empty, false_iff, not_and]
      intro hx hge
      have := hbound S x hx
      omega
    · simp only [hlt, ↓reduceIte]
      have hgt : 1 < S.card := by omega
      obtain ⟨hcover, hsub⟩ := hbranch S hgt
      have hfold : ∀ (l : List {U // U ∈ branchSet S}),
          x ∈ l.foldr (fun ⟨T, _⟩ acc =>
            if _ : T.card < S.card then
              abstractBranchAndBound score bound branchSet S_high T ∪ acc
            else acc) ∅ ↔
          ∃ u ∈ l, x ∈ u.1 ∧ S_high ≤ score x := by
        intro l
        induction l with
        | nil => simp
        | cons u us ih =>
          rcases u with ⟨T, hT⟩
          have hTlt : T.card < S.card := (hsub T hT).2
          simp only [List.foldr_cons, hTlt, ↓reduceDIte, Finset.mem_union, ih, List.mem_cons]
          rw [mem_abstractBranchAndBound_iff score bound branchSet hbound hbranch S_high T x]
          constructor
          · rintro (hxT | ⟨v, hv, hxv⟩)
            · exact ⟨⟨T, hT⟩, Or.inl rfl, hxT⟩
            · exact ⟨v, Or.inr hv, hxv⟩
          · rintro ⟨v, rfl | hv, hxv⟩
            · exact Or.inl hxv
            · exact Or.inr ⟨v, hv, hxv⟩
      rw [hfold]
      constructor
      · rintro ⟨⟨T, hT⟩, _, hxT, hsc⟩
        exact ⟨(hsub T hT).1 hxT, hsc⟩
      · rintro ⟨hxS, hsc⟩
        obtain ⟨T, hT, hxT⟩ := hcover x hxS
        exact ⟨⟨T, hT⟩, List.mem_attach _ ⟨T, hT⟩, hxT, hsc⟩
termination_by S.card

/-! ### Listing 7 (`orderly_bound`), Stack Invariant, and Soundness / Completeness -/

/-- Reconstruct a complete board from a full list `choices` of length `N` ordered by
`order : Fin N ≃ ι`. -/
@[expose] def boardOfFullChoices {ι α : Type*} {N : ℕ} (order : Fin N ≃ ι)
    (choices : List α) (hlen : choices.length = N) : Board ι α :=
  fun i => choices[(order.symm i).val]'(hlen ▸ (order.symm i).isLt)

/-- Board `B` is compatible with the prefix `choices` of length `idx ≤ N` under `order`. -/
@[expose] def compatPrefix {ι α : Type*} {N : ℕ} (order : Fin N ≃ ι)
    (choices : List α) (B : Board ι α) : Prop :=
  ∀ (j : ℕ) (hj : j < choices.length) (hN : j < N), B (order ⟨j, hN⟩) = choices[j]

/-- Compatibility with the empty prefix holds for every board. -/
@[simp]
theorem compatPrefix_nil {ι α : Type*} {N : ℕ} (order : Fin N ≃ ι) (B : Board ι α) :
    compatPrefix order [] B := by
  intro j hj _
  simp at hj

/-- Compatibility with `choices ++ [letter]` extends compatibility with `choices` by fixing
the next cell `order ⟨choices.length, hlt⟩` to `letter`. -/
theorem compatPrefix_append_singleton {ι α : Type*} {N : ℕ} (order : Fin N ≃ ι)
    {choices : List α} {hlt : choices.length < N} {letter : α} {B : Board ι α} :
    compatPrefix order (choices ++ [letter]) B ↔
      compatPrefix order choices B ∧ B (order ⟨choices.length, hlt⟩) = letter := by
  constructor
  · intro h
    refine ⟨fun j hj hN => ?_, ?_⟩
    · have := h j (by simp; omega) hN
      simpa [List.getElem_append_left hj] using this
    · have := h choices.length (by simp) hlt
      simpa [List.getElem_append_right le_rfl] using this
  · rintro ⟨hpref, hlast⟩ j hj hN
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt' : j < choices.length
    · rw [List.getElem_append_left hlt']
      exact hpref j hlt' hN
    · have hEq : j = choices.length := by omega
      subst hEq
      simpa [List.getElem_append_right le_rfl] using hlast

/-- Compatibility with a full-length prefix uniquely determines `B = boardOfFullChoices`. -/
theorem eq_boardOfFullChoices_iff {ι α : Type*} {N : ℕ} (order : Fin N ≃ ι)
    {choices : List α} (hlen : choices.length = N) {B : Board ι α} :
    compatPrefix order choices B ↔ B = boardOfFullChoices order choices hlen := by
  constructor
  · intro h
    funext i
    have hspec := h (order.symm i).val (hlen ▸ (order.symm i).isLt) (order.symm i).isLt
    simpa [boardOfFullChoices] using hspec
  · rintro rfl j hj hN
    simp [boardOfFullChoices]

/-- Every prefix choice lies in the corresponding cell's allowed letter list. -/
@[expose] def prefixInClass {ι α : Type*} {N : ℕ} (order : Fin N ≃ ι)
    (L : ι → List α) (choices : List α) : Prop :=
  ∀ (j : ℕ) (hj : j < choices.length) (hN : j < N), choices[j] ∈ L (order ⟨j, hN⟩)

/-- **Listing 7 (`orderly_bound` inner `step`):** refines the bound on an orderly Sum/Choice tree
by maintaining a stack of `ChoiceNode` pointers and pruning whenever `points + ∑ U(n) < S_high`. -/
@[expose] def orderlyBoundStep {ι α : Type*} [DecidableEq ι] [DecidableEq α] {N : ℕ}
    (order : Fin N ≃ ι) (L : ι → List α) (S_high : ℕ)
    (points : ℕ) (idx : ℕ) (hidx : idx ≤ N)
    (choices : List α) (hlen : choices.length = idx)
    (stack : List (ChoiceNode ι α)) : List (Board ι α × ℕ) :=
  let b := points + upperBoundChoiceList stack
  if b < S_high then
    []
  else if hlt : idx < N then
    let cell := order ⟨idx, hlt⟩
    let nextNodes := stack.filter fun n => decide (n.cell = cell)
    let baseStack := stack.filter fun n => decide (n.cell ≠ cell)
    (L cell).flatMap fun letter =>
      let nextPoints := points +
        (nextNodes.map fun n =>
          match lookupChild letter n.children with
          | some s => s.points
          | none => 0).sum
      let nextStack := baseStack ++
        nextNodes.flatMap fun n =>
          match lookupChild letter n.children with
          | some s => s.children
          | none => []
      orderlyBoundStep order L S_high nextPoints (idx + 1) (by omega)
        (choices ++ [letter]) (by simp [hlen]) nextStack
  else
    [(boardOfFullChoices order choices (by omega), b)]
termination_by N - idx

/-- **Listing 7 (`orderly_bound`):** traverses an orderly Sum/Choice tree `root` for board class
`L` and returns all candidate boards `(B, F(root, B))` with `F(root, B) ≥ S_high`. -/
@[expose] def orderlyBound {ι α : Type*} [DecidableEq ι] [DecidableEq α] {N : ℕ}
    (root : SumNode ι α) (L : ι → List α) (order : Fin N ≃ ι) (S_high : ℕ) :
    List (Board ι α × ℕ) :=
  orderlyBoundStep order L S_high root.points 0 (Nat.zero_le N) [] rfl root.children

/-- **Lemma (Stack Invariant of `orderly_bound`):** advancing `step` from rank `idx` to `idx + 1`
with letter `letter` on `cell = order ⟨idx, hlt⟩` preserves stack orderliness
`ChoiceListOrderlyFrom order (idx + 1)` and preserves the score sum
`points + ∑_{n ∈ stack} F(n, B)` for every board `B` with `B cell = letter`. -/
theorem orderlyBoundStep_step_invariant {ι α : Type*} [DecidableEq ι] [DecidableEq α] {N : ℕ}
    (order : Fin N ≃ ι) {idx : ℕ} (hlt : idx < N)
    (points : ℕ) (stack : List (ChoiceNode ι α)) (letter : α)
    (hstack : ChoiceListOrderlyFrom order idx stack) :
    let cell := order ⟨idx, hlt⟩
    let nextNodes := stack.filter fun n => decide (n.cell = cell)
    let baseStack := stack.filter fun n => decide (n.cell ≠ cell)
    let nextPoints := points +
      (nextNodes.map fun n =>
        match lookupChild letter n.children with
        | some s => s.points
        | none => 0).sum
    let nextStack := baseStack ++
      nextNodes.flatMap fun n =>
        match lookupChild letter n.children with
        | some s => s.children
        | none => []
    ChoiceListOrderlyFrom order (idx + 1) nextStack ∧
    ∀ B : Board ι α, B cell = letter →
      nextPoints + forceChoiceList nextStack B = points + forceChoiceList stack B := by
  intro curCell nextNodes baseStack nextPoints nextStack
  rw [choiceListOrderlyFrom_iff] at hstack
  constructor
  · rw [choiceListOrderlyFrom_iff]
    intro c hc
    rw [List.mem_append] at hc
    rcases hc with hbase | hpush
    · rw [List.mem_filter, decide_eq_true_eq] at hbase
      have hord := hstack c hbase.1
      cases c with
      | mk cell' lch =>
        simp only [ChoiceNode.cell_mk] at hbase
        have hne : (order.symm cell').val ≠ idx := fun hEq =>
          hbase.2 (by rw [← order.apply_symm_apply cell']; congr 1; exact Fin.ext hEq)
        exact ⟨by have := hord.1; omega, hord.2⟩
    · rw [List.mem_flatMap] at hpush
      rcases hpush with ⟨n, hn, hc_in⟩
      rw [List.mem_filter, decide_eq_true_eq] at hn
      have hord := hstack n hn.1
      cases n with
      | mk ncell lch =>
        simp only [ChoiceNode.cell_mk, ChoiceNode.children_mk] at hn hc_in
        rcases hn with ⟨hn1, hn2⟩
        subst hn2
        cases hlu : lookupChild letter lch with
        | none => simp [hlu] at hc_in
        | some s =>
          simp only [hlu] at hc_in
          have hs_ord : OrderlyFrom order (idx + 1) s := by
            have hmem := mem_of_lookupChild_eq_some hlu
            have ho := (letterListOrderlyFrom_iff _ _ _).1 hord.2 (letter, s) hmem
            simpa [curCell, Equiv.symm_apply_apply] using ho
          cases s with
          | mk spts sch =>
            exact (choiceListOrderlyFrom_iff _ _ _).1 hs_ord c hc_in
  · intro B hB
    have hsplit : forceChoiceList stack B =
        forceChoiceList nextNodes B + forceChoiceList baseStack B :=
      forceChoiceList_partition_cell stack curCell B
    have hnodes : ∀ l : List (ChoiceNode ι α),
        (∀ n ∈ l, n.cell = curCell) →
        (l.map fun n =>
          match lookupChild letter n.children with
          | some s => s.points
          | none => 0).sum +
        forceChoiceList (l.flatMap fun n =>
          match lookupChild letter n.children with
          | some s => s.children
          | none => []) B = forceChoiceList l B := by
      intro l
      induction l with
      | nil => intro _; simp [forceChoiceList]
      | cons n rest ih =>
        intro hl
        have hn : n.cell = curCell := hl n List.mem_cons_self
        have ih' := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, forceChoiceList_append,
          forceChoiceList]
        have hfc : forceChoice n B =
            match lookupChild letter n.children with
            | some s => forceSum s B
            | none => 0 := by
          cases n with
          | mk ncell lch =>
            simp only [ChoiceNode.cell_mk] at hn
            subst hn
            rw [forceChoice_eq_lookup, hB]; rfl
        rw [hfc]
        cases hlu : lookupChild letter n.children with
        | none => dsimp only; simp only [forceChoiceList]; omega
        | some s =>
          dsimp only
          have hs : forceSum s B = s.points + forceChoiceList s.children B := by cases s; rfl
          omega
    have hsum := hnodes nextNodes fun n hn => of_decide_eq_true (List.mem_filter.1 hn).2
    simp only [nextPoints, nextStack, forceChoiceList_append]
    omega

/-- Full soundness and completeness invariant for `orderlyBoundStep`. -/
theorem mem_orderlyBoundStep_iff {ι α : Type*} [DecidableEq ι] [DecidableEq α] {N : ℕ}
    (order : Fin N ≃ ι) (L : ι → List α) (S_high : ℕ) (target : Board ι α → ℕ)
    (points : ℕ) (idx : ℕ) (hidx : idx ≤ N)
    (choices : List α) (hlen : choices.length = idx)
    (hprefL : prefixInClass order L choices)
    (stack : List (ChoiceNode ι α))
    (hstack : ChoiceListOrderlyFrom order idx stack)
    (hinv : ∀ B : Board ι α, compatPrefix order choices B →
      points + forceChoiceList stack B = target B)
    (B : Board ι α) (b : ℕ) :
    (B, b) ∈ orderlyBoundStep order L S_high points idx hidx choices hlen stack ↔
      boardMemListClass B L ∧ compatPrefix order choices B ∧ b = target B ∧ S_high ≤ b := by
  rw [orderlyBoundStep]
  dsimp only
  set bound := points + upperBoundChoiceList stack
  by_cases hprune : bound < S_high
  · simp only [hprune, ↓reduceIte, List.not_mem_nil, false_iff, not_and]
    intro _ hcompat rfl hge
    have hle : forceChoiceList stack B ≤ upperBoundChoiceList stack :=
      forceChoiceList_le_upperBoundChoiceList stack B
    have heq : points + forceChoiceList stack B = target B := hinv B hcompat
    omega
  · simp only [hprune, ↓reduceIte]
    by_cases hlt : idx < N
    · simp only [hlt, ↓reduceDIte, List.mem_flatMap]
      set curCell := order ⟨idx, hlt⟩
      have hlen_lt : choices.length < N := hlen ▸ hlt
      constructor
      · rintro ⟨letter, hletter, hmem⟩
        have hstep := orderlyBoundStep_step_invariant order hlt points stack letter hstack
        have hprefL' : prefixInClass order L (choices ++ [letter]) := by
          intro j hj hN
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hjlt : j < choices.length
          · rw [List.getElem_append_left hjlt]
            exact hprefL j hjlt hN
          · have hEq : j = choices.length := by omega
            subst hEq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
            simpa [hlen] using hletter
        have hinv' : ∀ B', compatPrefix order (choices ++ [letter]) B' →
            (points + ((stack.filter fun n => decide (n.cell = curCell)).map fun n =>
              match lookupChild letter n.children with | some s => s.points | none => 0).sum) +
            forceChoiceList ((stack.filter fun n => decide (n.cell ≠ curCell)) ++
              (stack.filter fun n => decide (n.cell = curCell)).flatMap fun n =>
                match lookupChild letter n.children with | some s => s.children | none => []) B' =
            target B' := by
          intro B' hB'
          have hB'pair := (compatPrefix_append_singleton order (hlt := hlen_lt)).1 hB'
          have hB'cell : B' curCell = letter := by simpa [curCell, hlen] using hB'pair.2
          exact (hstep.2 B' hB'cell).trans (hinv B' hB'pair.1)
        rw [mem_orderlyBoundStep_iff order L S_high target _ (idx + 1) (by omega)
          (choices ++ [letter]) (by simp [hlen]) hprefL' _ hstep.1 hinv' B b] at hmem
        exact ⟨hmem.1, ((compatPrefix_append_singleton order (hlt := hlen_lt)).1 hmem.2.1).1,
          hmem.2.2⟩
      · rintro ⟨hBL, hcompat, rfl, hge⟩
        refine ⟨B curCell, hBL curCell, ?_⟩
        have hstep := orderlyBoundStep_step_invariant order hlt points stack (B curCell) hstack
        have hprefL' : prefixInClass order L (choices ++ [B curCell]) := by
          intro j hj hN
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hjlt : j < choices.length
          · rw [List.getElem_append_left hjlt]
            exact hprefL j hjlt hN
          · have hEq : j = choices.length := by omega
            subst hEq
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
            simpa [hlen] using hBL curCell
        have hinv' : ∀ B', compatPrefix order (choices ++ [B curCell]) B' →
            (points + ((stack.filter fun n => decide (n.cell = curCell)).map fun n =>
              match lookupChild (B curCell) n.children with
              | some s => s.points
              | none => 0).sum) +
            forceChoiceList ((stack.filter fun n => decide (n.cell ≠ curCell)) ++
              (stack.filter fun n => decide (n.cell = curCell)).flatMap fun n =>
                match lookupChild (B curCell) n.children with
                | some s => s.children
                | none => []) B' =
            target B' := by
          intro B' hB'
          have hB'pair := (compatPrefix_append_singleton order (hlt := hlen_lt)).1 hB'
          have hB'cell : B' curCell = B curCell := by simpa [curCell, hlen] using hB'pair.2
          exact (hstep.2 B' hB'cell).trans (hinv B' hB'pair.1)
        rw [mem_orderlyBoundStep_iff order L S_high target _ (idx + 1) (by omega)
          (choices ++ [B curCell]) (by simp [hlen]) hprefL' _ hstep.1 hinv' B (target B)]
        refine ⟨hBL, (compatPrefix_append_singleton order (hlt := hlen_lt)).2 ⟨hcompat, ?_⟩,
          rfl, hge⟩
        simp [curCell, hlen]
    · simp only [hlt, ↓reduceDIte, List.mem_singleton, Prod.mk.injEq]
      have hidxN : idx = N := by omega
      have hstack_nil : stack = [] := by
        cases stack with
        | nil => rfl
        | cons c cs =>
          cases c with
          | mk cell' lch =>
            have hlt' : (order.symm cell').val < N := (order.symm cell').isLt
            have hge' : idx ≤ (order.symm cell').val := hstack.1.1
            omega
      have hbound_eq : bound = points := by
        simp [bound, hstack_nil, upperBoundChoiceList]
      have hfull : choices.length = N := by omega
      constructor
      · rintro ⟨rfl, rfl⟩
        have hcompat : compatPrefix order choices (boardOfFullChoices order choices hfull) :=
          (eq_boardOfFullChoices_iff order hfull).2 rfl
        have hBL : boardMemListClass (boardOfFullChoices order choices hfull) L := by
          intro i
          have hmem := hprefL (order.symm i).val (hfull ▸ (order.symm i).isLt) (order.symm i).isLt
          simpa [boardOfFullChoices] using hmem
        have htarget : points = target (boardOfFullChoices order choices hfull) := by
          have := hinv _ hcompat
          simpa [hstack_nil, forceChoiceList] using this
        exact ⟨hBL, hcompat, by omega, by omega⟩
      · rintro ⟨_, hcompat, rfl, hge⟩
        have hBeq : B = boardOfFullChoices order choices hfull :=
          (eq_boardOfFullChoices_iff order hfull).1 hcompat
        have htarget : points = target B := by
          have := hinv B hcompat
          simpa [hstack_nil, forceChoiceList] using this
        exact ⟨hBeq, by omega⟩
termination_by N - idx

/-- **Theorem (`orderly_bound` exact soundness and completeness):** for any orderly tree
`root : SumNode ι α` (`OrderlyFrom order 0 root`), board class `L`, and threshold `S_high`,
`(B, b) ∈ orderlyBound root L order S_high` holds if and only if `B ∈ L`, `b = F(root, B)`,
and `b ≥ S_high`. -/
theorem mem_orderlyBound_iff {ι α : Type*} [DecidableEq ι] [DecidableEq α] {N : ℕ}
    (order : Fin N ≃ ι) {root : SumNode ι α} (hroot : OrderlyFrom order 0 root)
    (L : ι → List α) (S_high : ℕ) (B : Board ι α) (b : ℕ) :
    (B, b) ∈ orderlyBound root L order S_high ↔
      boardMemListClass B L ∧ b = forceSum root B ∧ S_high ≤ b := by
  unfold orderlyBound
  have hinv : ∀ B' : Board ι α, compatPrefix order [] B' →
      root.points + forceChoiceList root.children B' = forceSum root B' := by
    intro B' _
    cases root; rfl
  have hstack : ChoiceListOrderlyFrom order 0 root.children := by
    cases root; exact hroot
  have hpref : prefixInClass order L [] := by
    intro j hj _; simp at hj
  simpa using mem_orderlyBoundStep_iff order L S_high (forceSum root) root.points 0
    (Nat.zero_le N) [] rfl hpref root.children hstack hinv B b

/-- **Theorem (`orderly_bound` completeness on `buildTree`):** `orderlyBound` finds every board
`B ∈ L` whose Multiboggle score satisfies `M(B) ≥ S_high`. -/
theorem orderlyBound_buildTree_complete {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (G : SimpleGraph ι) [DecidableRel G.Adj]
    {cells : List ι} (hcells_nd : cells.Nodup) (hcells : ∀ i, i ∈ cells)
    {L : ι → List α} (hL_nd : ∀ i, (L i).Nodup)
    {dict : Finset (List α)} {trie : Trie α}
    (htrie : ∀ w, trie.contains w = true ↔ w ∈ dict)
    (wordScore : List α → ℕ) {N : ℕ} (order : Fin N ≃ ι) (S_high : ℕ)
    {B : Board ι α} (hB : boardMemListClass B L)
    (hscore : S_high ≤ multiboggleScore G dict wordScore B) :
    (B, multiboggleScore G dict wordScore B) ∈
      orderlyBound (buildTree G cells L trie wordScore order) L order S_high := by
  rw [mem_orderlyBound_iff order (orderlyFrom_buildTree G hcells L trie wordScore order)]
  exact ⟨hB, (forceSum_buildTree_eq_multiboggleScore G hcells_nd hcells hL_nd htrie wordScore
    order hB).symm, hscore⟩

/-- **Theorem (`orderly_bound` exact characterization on `buildTreeDedup`):**
`(B, b) ∈ orderlyBound (buildTreeDedup ...) L order S_high` iff `B ∈ L`, `b = D(B)`, and
`S_high ≤ D(B)`. -/
theorem mem_orderlyBound_buildTreeDedup_iff {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (G : SimpleGraph ι) [DecidableRel G.Adj]
    {cells : List ι} (hcells : ∀ i, i ∈ cells)
    (L : ι → List α)
    {dict : Finset (List α)} {trie : Trie α}
    (htrie : ∀ w, trie.contains w = true ↔ w ∈ dict)
    (wordScore : List α → ℕ) {N : ℕ} (order : Fin N ≃ ι) (S_high : ℕ)
    (B : Board ι α) (b : ℕ) :
    (B, b) ∈ orderlyBound (buildTreeDedup G cells L trie wordScore order) L order S_high ↔
      boardMemListClass B L ∧ b = dedupMultiboggleScore G dict wordScore B ∧ S_high ≤ b := by
  rw [mem_orderlyBound_iff order (orderlyFrom_buildTreeDedup G hcells L trie wordScore order)]
  constructor
  · rintro ⟨hB, rfl, hge⟩
    exact ⟨hB, forceSum_buildTreeDedup_eq_dedupMultiboggleScore G hcells L htrie wordScore
      order hB, hge⟩
  · rintro ⟨hB, rfl, hge⟩
    exact ⟨hB, (forceSum_buildTreeDedup_eq_dedupMultiboggleScore G hcells L htrie wordScore
      order hB).symm, hge⟩

/-! ### Final Hybrid Branch-and-Bound Algorithm and Global Optimality -/

/-- The paper's switchover policy (Section "Orderly Bound Operation" and "Final Branch and Bound
Algorithm"): switch from `branch` to `orderly_bound` when `U(node) ≤ 1.5 * S_high` (equivalently
`2 * U(node) ≤ 3 * S_high`) or at most `4` unmerged cells remain. -/
@[expose] def paperSwitchover {ι α : Type*} (N S_high : ℕ) (node : SumNode ι α) (k : ℕ) : Bool :=
  decide (2 * upperBoundSum node ≤ 3 * S_high ∨ N - k ≤ 4)

/-- Hybrid Branch-and-Bound tree traversal: prunes when `U(node) < S_high`, switches to
`orderlyBoundStep` when `shouldSwitch node idx` holds or `idx = N`, and otherwise branches via
`branchOne` on the next cell `order ⟨idx, hlt⟩`. -/
@[expose] def hybridSearchStep {ι α : Type*} [DecidableEq ι] [DecidableEq α] {N : ℕ}
    (order : Fin N ≃ ι) (L : ι → List α) (S_high : ℕ)
    (shouldSwitch : SumNode ι α → ℕ → Bool)
    (idx : ℕ) (hidx : idx ≤ N)
    (choices : List α) (hlen : choices.length = idx)
    (node : SumNode ι α) : List (Board ι α × ℕ) :=
  if upperBoundSum node < S_high then
    []
  else if shouldSwitch node idx then
    orderlyBoundStep order L S_high node.points idx hidx choices hlen node.children
  else if hlt : idx < N then
    let cell := order ⟨idx, hlt⟩
    (L cell).flatMap fun letter =>
      hybridSearchStep order L S_high shouldSwitch (idx + 1) (by omega)
        (choices ++ [letter]) (by simp [hlen]) (branchOne node cell letter)
  else
    orderlyBoundStep order L S_high node.points idx hidx choices hlen node.children
termination_by N - idx

/-- Exact soundness and completeness of `hybridSearchStep` for any switchover policy. -/
theorem mem_hybridSearchStep_iff {ι α : Type*} [DecidableEq ι] [DecidableEq α] {N : ℕ}
    (order : Fin N ≃ ι) (L : ι → List α) (S_high : ℕ)
    (shouldSwitch : SumNode ι α → ℕ → Bool) (target : Board ι α → ℕ)
    (idx : ℕ) (hidx : idx ≤ N)
    (choices : List α) (hlen : choices.length = idx)
    (hprefL : prefixInClass order L choices)
    (node : SumNode ι α) (hnode : OrderlyFrom order idx node)
    (hinv : ∀ B : Board ι α, compatPrefix order choices B → forceSum node B = target B)
    (B : Board ι α) (b : ℕ) :
    (B, b) ∈ hybridSearchStep order L S_high shouldSwitch idx hidx choices hlen node ↔
      boardMemListClass B L ∧ compatPrefix order choices B ∧ b = target B ∧ S_high ≤ b := by
  rw [hybridSearchStep]
  by_cases hprune : upperBoundSum node < S_high
  · simp only [hprune, ↓reduceIte, List.not_mem_nil, false_iff, not_and]
    intro _ hcompat rfl hge
    have hle := forceSum_le_upperBoundSum node B
    have heq := hinv B hcompat
    omega
  · simp only [hprune, ↓reduceIte]
    have hord_call :
        (B, b) ∈ orderlyBoundStep order L S_high node.points idx hidx choices hlen node.children ↔
          boardMemListClass B L ∧ compatPrefix order choices B ∧ b = target B ∧ S_high ≤ b := by
      have hst : ChoiceListOrderlyFrom order idx node.children := by cases node; exact hnode
      have hinv' : ∀ B', compatPrefix order choices B' →
          node.points + forceChoiceList node.children B' = target B' := by
        intro B' hB'
        have := hinv B' hB'
        cases node; exact this
      exact mem_orderlyBoundStep_iff order L S_high target node.points idx hidx choices hlen
        hprefL node.children hst hinv' B b
    by_cases hsw : shouldSwitch node idx = true
    · simp only [hsw, ↓reduceIte]
      exact hord_call
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : idx < N
      · simp only [hlt, ↓reduceDIte, List.mem_flatMap]
        set curCell := order ⟨idx, hlt⟩
        have hlen_lt : choices.length < N := hlen ▸ hlt
        constructor
        · rintro ⟨letter, hletter, hmem⟩
          have hprefL' : prefixInClass order L (choices ++ [letter]) := by
            intro j hj hN
            simp only [List.length_append, List.length_singleton] at hj
            by_cases hjlt : j < choices.length
            · rw [List.getElem_append_left hjlt]
              exact hprefL j hjlt hN
            · have hEq : j = choices.length := by omega
              subst hEq
              simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
              simpa [hlen] using hletter
          have hinv' : ∀ B', compatPrefix order (choices ++ [letter]) B' →
              forceSum (branchOne node curCell letter) B' = target B' := by
            intro B' hB'
            have hB'pair := (compatPrefix_append_singleton order (hlt := hlen_lt)).1 hB'
            have hB'cell : B' curCell = letter := by simpa [curCell, hlen] using hB'pair.2
            exact (forceSum_branchOne node curCell letter hB'cell).trans (hinv B' hB'pair.1)
          rw [mem_hybridSearchStep_iff order L S_high shouldSwitch target (idx + 1) (by omega)
            (choices ++ [letter]) (by simp [hlen]) hprefL' (branchOne node curCell letter)
            (orderlyFrom_branchOne order hlt hnode letter) hinv' B b] at hmem
          exact ⟨hmem.1, ((compatPrefix_append_singleton order (hlt := hlen_lt)).1 hmem.2.1).1,
            hmem.2.2⟩
        · rintro ⟨hBL, hcompat, rfl, hge⟩
          refine ⟨B curCell, hBL curCell, ?_⟩
          have hprefL' : prefixInClass order L (choices ++ [B curCell]) := by
            intro j hj hN
            simp only [List.length_append, List.length_singleton] at hj
            by_cases hjlt : j < choices.length
            · rw [List.getElem_append_left hjlt]
              exact hprefL j hjlt hN
            · have hEq : j = choices.length := by omega
              subst hEq
              simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
              simpa [hlen] using hBL curCell
          have hinv' : ∀ B', compatPrefix order (choices ++ [B curCell]) B' →
              forceSum (branchOne node curCell (B curCell)) B' = target B' := by
            intro B' hB'
            have hB'pair := (compatPrefix_append_singleton order (hlt := hlen_lt)).1 hB'
            have hB'cell : B' curCell = B curCell := by simpa [curCell, hlen] using hB'pair.2
            exact (forceSum_branchOne node curCell (B curCell) hB'cell).trans (hinv B' hB'pair.1)
          rw [mem_hybridSearchStep_iff order L S_high shouldSwitch target (idx + 1) (by omega)
            (choices ++ [B curCell]) (by simp [hlen]) hprefL' (branchOne node curCell (B curCell))
            (orderlyFrom_branchOne order hlt hnode (B curCell)) hinv' B (target B)]
          refine ⟨hBL, (compatPrefix_append_singleton order (hlt := hlen_lt)).2 ⟨hcompat, ?_⟩,
            rfl, hge⟩
          simp [curCell, hlen]
      · simp only [hlt, ↓reduceDIte]
        exact hord_call
termination_by N - idx

/-- **Final Hybrid Branch-and-Bound Algorithm (Section "Final Branch and Bound Algorithm"):**
1. Builds the de-duplicated orderly tree `buildTreeDedup` for board class `L`.
2. Runs hybrid `branch` + `orderly_bound` search with threshold `S_high` and switchover policy
   `shouldSwitch` to obtain all candidate boards with `D(B) ≥ S_high`.
3. Filters candidates by exact Boggle score `scoreDFS G cells trie wordScore B ≥ S_high`. -/
@[expose] def hybridBranchAndBound {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (G : SimpleGraph ι) [DecidableRel G.Adj]
    (wordScore : List α → ℕ)
    (cells : List ι) (L : ι → List α) (trie : Trie α)
    {N : ℕ} (order : Fin N ≃ ι) (S_high : ℕ)
    (shouldSwitch : SumNode ι α → ℕ → Bool) : List (Board ι α) :=
  let root := buildTreeDedup G cells L trie wordScore order
  let candidates := hybridSearchStep order L S_high shouldSwitch 0 (Nat.zero_le N) [] rfl root
  (candidates.map Prod.fst).filter fun B => decide (S_high ≤ scoreDFS G cells trie wordScore B)

/-- **Exact Soundness and Completeness of the Final Hybrid Branch-and-Bound Algorithm:**
for any switchover policy `shouldSwitch`, `B ∈ hybridBranchAndBound ...` holds if and only if
`B ∈ L` and `S(B) ≥ S_high`. -/
theorem mem_hybridBranchAndBound_iff {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (G : SimpleGraph ι) [DecidableRel G.Adj]
    (dict : Finset (List α)) (wordScore : List α → ℕ)
    {cells : List ι} (hcells : ∀ i, i ∈ cells)
    (L : ι → List α) {trie : Trie α}
    (htrie : ∀ w, trie.contains w = true ↔ w ∈ dict)
    {N : ℕ} (order : Fin N ≃ ι) (S_high : ℕ)
    (shouldSwitch : SumNode ι α → ℕ → Bool) (B : Board ι α) :
    B ∈ hybridBranchAndBound G wordScore cells L trie order S_high shouldSwitch ↔
      boardMemListClass B L ∧ S_high ≤ boggleScore G dict wordScore B := by
  unfold hybridBranchAndBound
  simp only [List.mem_filter, List.mem_map, decide_eq_true_eq,
    scoreDFS_eq_boggleScore G hcells htrie]
  have hord := orderlyFrom_buildTreeDedup G hcells L trie wordScore order
  have hpref : prefixInClass order L [] := by intro j hj _; simp at hj
  have hinv : ∀ B', compatPrefix order [] B' →
      forceSum (buildTreeDedup G cells L trie wordScore order) B' =
        forceSum (buildTreeDedup G cells L trie wordScore order) B' := fun _ _ => rfl
  constructor
  · rintro ⟨⟨⟨B', b⟩, hmem, rfl⟩, hS⟩
    rw [mem_hybridSearchStep_iff order L S_high shouldSwitch _ 0 (Nat.zero_le N) [] rfl hpref _
      hord hinv] at hmem
    exact ⟨hmem.1, hS⟩
  · rintro ⟨hBL, hS⟩
    refine ⟨⟨(B, dedupMultiboggleScore G dict wordScore B), ?_, rfl⟩, hS⟩
    rw [mem_hybridSearchStep_iff order L S_high shouldSwitch _ 0 (Nat.zero_le N) [] rfl hpref _
      hord hinv]
    have hD : forceSum (buildTreeDedup G cells L trie wordScore order) B =
        dedupMultiboggleScore G dict wordScore B :=
      forceSum_buildTreeDedup_eq_dedupMultiboggleScore G hcells L htrie wordScore order hBL
    have hSD := boggleScore_le_dedupMultiboggleScore G dict wordScore B
    exact ⟨hBL, compatPrefix_nil order B, hD.symm, hS.trans hSD⟩

/-- **Symmetry-Reduced Global Optimality Certificate:**
if `canonicalClasses` covers all boards up to graph symmetries `syms : List (G ≃g G)`, a witness
board `B_star` achieves `S_high ≤ S(B_star)`, and every board returned by `hybridBranchAndBound`
across `canonicalClasses` has score `≤ S(B_star)`, then `B_star` is a **global maximum** across
all boards `B : Board ι α`. -/
theorem globalOptimum_of_symmetrySearch {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (G : SimpleGraph ι) [DecidableRel G.Adj]
    (dict : Finset (List α)) (wordScore : List α → ℕ)
    {cells : List ι} (hcells : ∀ i, i ∈ cells)
    {trie : Trie α} (htrie : ∀ w, trie.contains w = true ↔ w ∈ dict)
    {N : ℕ} (order : Fin N ≃ ι) (S_high : ℕ)
    (shouldSwitch : SumNode ι α → ℕ → Bool)
    (syms : List (G ≃g G)) (canonicalClasses : List (ι → List α))
    (hcover : ∀ B : Board ι α,
      ∃ σ ∈ syms, ∃ L ∈ canonicalClasses, boardMemListClass (B ∘ σ) L)
    (B_star : Board ι α) (hstar : S_high ≤ boggleScore G dict wordScore B_star)
    (hsearch : ∀ L ∈ canonicalClasses,
      ∀ B ∈ hybridBranchAndBound G wordScore cells L trie order S_high shouldSwitch,
        boggleScore G dict wordScore B ≤ boggleScore G dict wordScore B_star)
    (B : Board ι α) :
    boggleScore G dict wordScore B ≤ boggleScore G dict wordScore B_star := by
  by_cases hlow : boggleScore G dict wordScore B < S_high
  · omega
  · obtain ⟨σ, _, L, hL, hmem⟩ := hcover B
    have hSσ : S_high ≤ boggleScore G dict wordScore (B ∘ σ) := by
      rw [boggleScore_comp_iso]; omega
    have hcand : B ∘ σ ∈
        hybridBranchAndBound G wordScore cells L trie order S_high shouldSwitch :=
      (mem_hybridBranchAndBound_iff G dict wordScore hcells L htrie order S_high
        shouldSwitch (B ∘ σ)).2 ⟨hmem, hSσ⟩
    have hle := hsearch L hL (B ∘ σ) hcand
    rwa [boggleScore_comp_iso] at hle

/-! ### Concrete Paper Worked Examples and Non-Vacuity Witnesses -/

section Examples

/-- Example 1 (Section "De-duplicated Multiboggle", lines 742–779): 4-letter alphabet
`0 = B, 1 = E, 2 = F, 3 = X` on the `2 × 3` board `E B E / E F E`. -/
@[expose] def ex2x3Board : Board (Fin 2 × Fin 3) (Fin 4)
  | (⟨0, _⟩, ⟨0, _⟩) => 1
  | (⟨0, _⟩, ⟨1, _⟩) => 0
  | (⟨0, _⟩, ⟨2, _⟩) => 1
  | (⟨1, _⟩, ⟨0, _⟩) => 1
  | (⟨1, _⟩, ⟨1, _⟩) => 2
  | (⟨1, _⟩, ⟨2, _⟩) => 1

/-- Dictionary `{BEE, FEE, BEEF}` for the `2 × 3` de-duplicated Multiboggle example. -/
@[expose] def ex2x3DictList : List (List (Fin 4)) :=
  [ [0, 1, 1], [2, 1, 1], [0, 1, 1, 2] ]

/-- `Finset` version of `{BEE, FEE, BEEF}`. -/
@[expose] def ex2x3Dict : Finset (List (Fin 4)) :=
  ex2x3DictList.toFinset

/-- Row-major cell list of `Fin 2 × Fin 3`. -/
@[expose] def cells2x3 : List (Fin 2 × Fin 3) :=
  (List.finRange 6).map (rowMajorEquiv 2 3).symm

/-- Exact verification of the paper's `2 × 3` example: `S(B) = 3`, `D(B) = 6`, `M(B) = 12`. -/
theorem example_2x3_scores :
    boggleScore (boggleGrid 2 3) ex2x3Dict (fun w => standardBoggleScore w.length) ex2x3Board = 3 ∧
    dedupMultiboggleScore (boggleGrid 2 3) ex2x3Dict
      (fun w => standardBoggleScore w.length) ex2x3Board = 6 ∧
    multiboggleScore (boggleGrid 2 3) ex2x3Dict
      (fun w => standardBoggleScore w.length) ex2x3Board = 12 := by
  have hcells : ∀ i : Fin 2 × Fin 3, i ∈ cells2x3 := by decide
  have hcells_nd : cells2x3.Nodup := by decide
  have htrie : ∀ w, (Trie.ofList ex2x3DictList).contains w = true ↔ w ∈ ex2x3Dict := by
    intro w; simp [ex2x3Dict, Trie.contains_ofList]
  have hsing : boardMemListClass ex2x3Board (fun i => [ex2x3Board i]) := fun _ => List.mem_cons_self
  have hsing_nd : ∀ i, ([ex2x3Board i]).Nodup := fun _ => List.nodup_singleton _
  rw [← scoreDFS_eq_boggleScore (boggleGrid 2 3) hcells htrie,
    ← forceSum_buildTreeDedup_eq_dedupMultiboggleScore (boggleGrid 2 3) hcells
      (fun i => [ex2x3Board i]) htrie _ (rowMajorEquiv 2 3).symm hsing,
    ← forceSum_buildTree_eq_multiboggleScore (boggleGrid 2 3) hcells_nd hcells hsing_nd
      htrie _ (rowMajorEquiv 2 3).symm hsing]
  decide

/-- Exact `2 × 3` board class `{E, X} B {E, X} / {E, X} F {E, X}` from Section "De-duplicated
Multiboggle". -/
@[expose] def ex2x3ClassFull : (Fin 2 × Fin 3) → List (Fin 4)
  | (⟨0, _⟩, ⟨1, _⟩) => [0]
  | (⟨1, _⟩, ⟨1, _⟩) => [2]
  | _ => [1, 3]

/-- On the `2 × 3` class `{E, X} B {E, X} / {E, X} F {E, X}`, de-duplicating strictly lowers the
upper bound from `12` to `6`, while `hybridBranchAndBound` recovers `ex2x3Board` at threshold `3`.
-/
theorem example_2x3_dedup_strictly_tighter :
    upperBoundSum (buildTreeDedup (boggleGrid 2 3) cells2x3 ex2x3ClassFull
      (Trie.ofList ex2x3DictList) (fun w => standardBoggleScore w.length)
      (rowMajorEquiv 2 3).symm) = 6 ∧
    upperBoundSum (buildTree (boggleGrid 2 3) cells2x3 ex2x3ClassFull
      (Trie.ofList ex2x3DictList) (fun w => standardBoggleScore w.length)
      (rowMajorEquiv 2 3).symm) = 12 ∧
    ex2x3Board ∈ hybridBranchAndBound (boggleGrid 2 3)
      (fun w => standardBoggleScore w.length) cells2x3 ex2x3ClassFull
      (Trie.ofList ex2x3DictList) (rowMajorEquiv 2 3).symm 3
      (paperSwitchover 6 3) := by
  refine ⟨by decide, by decide, ?_⟩
  have hcells : ∀ i : Fin 2 × Fin 3, i ∈ cells2x3 := by decide
  have htrie : ∀ w, (Trie.ofList ex2x3DictList).contains w = true ↔ w ∈ ex2x3Dict := by
    intro w; simp [ex2x3Dict, Trie.contains_ofList]
  rw [mem_hybridBranchAndBound_iff (boggleGrid 2 3) ex2x3Dict _ hcells ex2x3ClassFull htrie]
  exact ⟨show ∀ i : Fin 2 × Fin 3, ex2x3Board i ∈ ex2x3ClassFull i by decide,
    by rw [example_2x3_scores.1]⟩

/-- Example 2 (Section "Sum/Choice trees", lines 445–457): `2 × 2` board class `T E / {A, O} D`
over `Fin 5` (`0 = T, 1 = E, 2 = A, 3 = O, 4 = D`). -/
@[expose] def ex2x2OvercountClass : (Fin 2 × Fin 2) → List (Fin 5)
  | (⟨0, _⟩, ⟨0, _⟩) => [0]
  | (⟨0, _⟩, ⟨1, _⟩) => [1]
  | (⟨1, _⟩, ⟨0, _⟩) => [2, 3]
  | (⟨1, _⟩, ⟨1, _⟩) => [4]

/-- The 8 words `{DOTE, TOED, DATE, ATE, ETA, EAT, TEA, TOE}` from lines 453–454. -/
@[expose] def ex2x2OvercountDictList : List (List (Fin 5)) :=
  [ [4, 3, 0, 1], [0, 3, 1, 4], [4, 2, 0, 1],
    [2, 0, 1], [1, 0, 2], [1, 2, 0], [0, 1, 2], [0, 3, 1] ]

/-- Cell ordering placing `(1, 1)` (`D`) first, then `(0, 0)` (`T`), `(0, 1)` (`E`), and `(1, 0)`
(`{A, O}`) last, illustrating inconsistent choice overcounting between 4-cell and 3-cell words. -/
@[expose] def ex2x2OrderInv : Fin 2 × Fin 2 → Fin 4
  | (⟨1, _⟩, ⟨1, _⟩) => ⟨0, by decide⟩
  | (⟨0, _⟩, ⟨0, _⟩) => ⟨1, by decide⟩
  | (⟨0, _⟩, ⟨1, _⟩) => ⟨2, by decide⟩
  | (⟨1, _⟩, ⟨0, _⟩) => ⟨3, by decide⟩

/-- Explicit bijection for `ex2x2Order`. -/
@[expose] def ex2x2Order : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun
    | ⟨0, _⟩ => (1, 1)
    | ⟨1, _⟩ => (0, 0)
    | ⟨2, _⟩ => (0, 1)
    | ⟨3, _⟩ => (1, 0)
  invFun := ex2x2OrderInv
  left_inv := by decide
  right_inv := by decide

/-- Row-major cell list of `Fin 2 × Fin 2`. -/
@[expose] def cells2x2 : List (Fin 2 × Fin 2) :=
  (List.finRange 4).map (rowMajorEquiv 2 2).symm

/-- On `T E / {A, O} D`, the orderly bound is strictly larger (`6`) than the true score of both
boards (`5` for `A`, `3` for `O`) due to inconsistent choice on `{A, O}`. -/
theorem example_2x2_inconsistent_choice_overcount :
    let T := buildTree (boggleGrid 2 2) cells2x2 ex2x2OvercountClass
      (Trie.ofList ex2x2OvercountDictList) (fun w => standardBoggleScore w.length) ex2x2Order
    let boardA : Board (Fin 2 × Fin 2) (Fin 5) := fun p =>
      if p = (0, 0) then 0 else if p = (0, 1) then 1 else if p = (1, 0) then 2 else 4
    let boardO : Board (Fin 2 × Fin 2) (Fin 5) := fun p =>
      if p = (0, 0) then 0 else if p = (0, 1) then 1 else if p = (1, 0) then 3 else 4
    upperBoundSum T = 6 ∧
    boggleScore (boggleGrid 2 2) ex2x2OvercountDictList.toFinset
      (fun w => standardBoggleScore w.length) boardA = 5 ∧
    boggleScore (boggleGrid 2 2) ex2x2OvercountDictList.toFinset
      (fun w => standardBoggleScore w.length) boardO = 3 := by
  dsimp only
  have hcells : ∀ i : Fin 2 × Fin 2, i ∈ cells2x2 := by decide
  have htrie : ∀ w, (Trie.ofList ex2x2OvercountDictList).contains w = true ↔
      w ∈ ex2x2OvercountDictList.toFinset := fun w => by simp [Trie.contains_ofList]
  rw [← scoreDFS_eq_boggleScore (boggleGrid 2 2) hcells htrie,
    ← scoreDFS_eq_boggleScore (boggleGrid 2 2) hcells htrie]
  decide

/-- Example 3 (End-to-End Symmetry-Reduced Global Optimality Certificate on `2 × 2` Boggle):
for a concrete binary alphabet `Fin 2` and 4-word dictionary
`{[0, 1, 0], [0, 1, 1], [1, 0, 1], [0, 0, 0]}` (total possible dictionary value `4`) under
`standardBoggleScore`, the board `(0, 0) ↦ 0, (0, 1) ↦ 1, (1, 0) ↦ 0, (1, 1) ↦ 1` achieves score
`3` and is certified as a global optimum across all `2⁴ = 16` boards using
`globalOptimum_of_symmetrySearch` and a genuine `D_4` symmetry reduction (`9` boards searched). -/
@[expose] def exGlobalDictList : List (List (Fin 2)) :=
  [ [0, 1, 0], [0, 1, 1], [1, 0, 1], [0, 0, 0] ]

/-- Construct a `2 × 2` board from its four corner letters. -/
@[expose] def mkBoard2x2 (a b c d : Fin 2) : Board (Fin 2 × Fin 2) (Fin 2)
  | (⟨0, _⟩, ⟨0, _⟩) => a
  | (⟨0, _⟩, ⟨1, _⟩) => b
  | (⟨1, _⟩, ⟨0, _⟩) => c
  | (⟨1, _⟩, ⟨1, _⟩) => d

/-- Witness optimal `2 × 2` board over `Fin 2`. -/
@[expose] def exGlobalBestBoard : Board (Fin 2 × Fin 2) (Fin 2) :=
  mkBoard2x2 0 1 0 1

/-- Canonical symmetry-reduced class fixing `(0, 0) = 0` (`8` boards). -/
@[expose] def exGlobalClassCorner0 (p : Fin 2 × Fin 2) : List (Fin 2) :=
  if p = (0, 0) then [0] else [0, 1]

/-- Canonical class for the all-`1` board (`1` board). -/
@[expose] def exGlobalClassAll1 : (Fin 2 × Fin 2) → List (Fin 2) :=
  fun _ => [1]

/-- Certified global optimality of `exGlobalBestBoard` via `globalOptimum_of_symmetrySearch`
with genuine `D_4` symmetry reduction (`9 < 16` boards in canonical classes, optimal score `3`
strictly below dictionary sum `4`). -/
theorem example_2x2_global_optimum (B : Board (Fin 2 × Fin 2) (Fin 2)) :
    boggleScore (boggleGrid 2 2) exGlobalDictList.toFinset
      (fun w => standardBoggleScore w.length) B ≤
    boggleScore (boggleGrid 2 2) exGlobalDictList.toFinset
      (fun w => standardBoggleScore w.length) exGlobalBestBoard := by
  have hcells : ∀ i : Fin 2 × Fin 2, i ∈ cells2x2 := by decide
  have htrie : ∀ w, (Trie.ofList exGlobalDictList).contains w = true ↔
      w ∈ exGlobalDictList.toFinset := fun w => by simp [Trie.contains_ofList]
  have hbest_eq : boggleScore (boggleGrid 2 2) exGlobalDictList.toFinset
      (fun w => standardBoggleScore w.length) exGlobalBestBoard = 3 := by
    rw [← scoreDFS_eq_boggleScore (boggleGrid 2 2) hcells htrie]
    decide
  have hmem01 : ∀ x : Fin 2, x ∈ ([0, 1] : List (Fin 2)) := by decide
  have hcover : ∀ B' : Board (Fin 2 × Fin 2) (Fin 2),
      ∃ σ ∈ squareSymmetries 2, ∃ L ∈ [exGlobalClassCorner0, exGlobalClassAll1],
        boardMemListClass (B' ∘ σ) L := by
    intro B'
    have hrot : gridRot180 2 2 (0, 0) = (1, 1) := by decide
    have hflH : gridFlipH 2 2 (0, 0) = (0, 1) := by decide
    have hflV : gridFlipV 2 2 (0, 0) = (1, 0) := by decide
    by_cases h00 : B' (0, 0) = 0
    · refine ⟨SimpleGraph.Iso.refl, refl_mem_squareSymmetries 2, exGlobalClassCorner0, by simp, ?_⟩
      intro p
      by_cases hp : p = (0, 0)
      · subst hp; simpa [exGlobalClassCorner0] using h00
      · simp [exGlobalClassCorner0, hp, hmem01]
    · by_cases h01 : B' (0, 1) = 0
      · refine ⟨gridFlipH 2 2, gridFlipH_mem_squareSymmetries 2, exGlobalClassCorner0, by simp, ?_⟩
        intro p
        by_cases hp : p = (0, 0)
        · subst hp; simpa [exGlobalClassCorner0, hflH] using h01
        · simp [exGlobalClassCorner0, hp, hmem01]
      · by_cases h10 : B' (1, 0) = 0
        · refine ⟨gridFlipV 2 2, gridFlipV_mem_squareSymmetries 2, exGlobalClassCorner0,
            by simp, ?_⟩
          intro p
          by_cases hp : p = (0, 0)
          · subst hp; simpa [exGlobalClassCorner0, hflV] using h10
          · simp [exGlobalClassCorner0, hp, hmem01]
        · by_cases h11 : B' (1, 1) = 0
          · refine ⟨gridRot180 2 2, gridRot180_mem_squareSymmetries 2, exGlobalClassCorner0,
              by simp, ?_⟩
            intro p
            by_cases hp : p = (0, 0)
            · subst hp; simpa [exGlobalClassCorner0, hrot] using h11
            · simp [exGlobalClassCorner0, hp, hmem01]
          · refine ⟨SimpleGraph.Iso.refl, refl_mem_squareSymmetries 2, exGlobalClassAll1,
              by simp, ?_⟩
            rintro ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
            have hne0_eq1 : ∀ x : Fin 2, x ≠ 0 → x = 1 := by decide
            match r, hr, c, hc with
            | 0, _, 0, _ => simpa [exGlobalClassAll1] using hne0_eq1 _ h00
            | 0, _, 1, _ => simpa [exGlobalClassAll1] using hne0_eq1 _ h01
            | 1, _, 0, _ => simpa [exGlobalClassAll1] using hne0_eq1 _ h10
            | 1, _, 1, _ => simpa [exGlobalClassAll1] using hne0_eq1 _ h11
  refine globalOptimum_of_symmetrySearch (boggleGrid 2 2) exGlobalDictList.toFinset
    (fun w => standardBoggleScore w.length)
    (cells := cells2x2) (hcells := hcells)
    (trie := Trie.ofList exGlobalDictList) (htrie := htrie)
    (order := (rowMajorEquiv 2 2).symm) (S_high := 3)
    (shouldSwitch := paperSwitchover 4 3)
    (syms := squareSymmetries 2) (canonicalClasses := [exGlobalClassCorner0, exGlobalClassAll1])
    (hcover := hcover) exGlobalBestBoard (by omega) ?_ B
  intro L hL B' _
  have hall : ∀ a b c d : Fin 2,
      scoreDFS (boggleGrid 2 2) cells2x2 (Trie.ofList exGlobalDictList)
        (fun w => standardBoggleScore w.length) (mkBoard2x2 a b c d) ≤ 3 := by
    decide
  have hBeq : B' = mkBoard2x2 (B' (0, 0)) (B' (0, 1)) (B' (1, 0)) (B' (1, 1)) := by
    funext ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
    match r, hr, c, hc with
    | 0, _, 0, _ => rfl
    | 0, _, 1, _ => rfl
    | 1, _, 0, _ => rfl
    | 1, _, 1, _ => rfl
  rw [hbest_eq, ← scoreDFS_eq_boggleScore (boggleGrid 2 2) hcells htrie, hBeq]
  exact hall _ _ _ _

end Examples

end Papers.arxiv_2507_02117
