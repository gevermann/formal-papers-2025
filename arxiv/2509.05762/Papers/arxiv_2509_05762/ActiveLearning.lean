module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibashis Guha, Anirban Majumdar, Prince
   Mathew, A. V. Sreejith, "Scalable Learning of One-Counter Automata via State-Merging
   Algorithms", arXiv:2509.05762, https://arxiv.org/abs/2509.05762. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05762.OPNI

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# OCA-L*: OPNI-Guided Active Learning for One-Counter Automata

This module formalizes Section 4 of *Scalable Learning of One-Counter Automata via State-Merging
Algorithms* (`arXiv:2509.05762`):

- Observation tables `ObservationTable` with prefix-closed row sets `R`, suffix-closed column
  sets `C`, and row tuples `row(r)` (`main.tex:979-988`)
- `d`-closedness and `d`-consistency (Definition 5 in Mathew–Sreejith, `main.tex:989-995`)
- Exact characterization of `d`-inconsistency via distinguishing suffixes `a :: c`
  (Procedure 3, lines 8–9, `main.tex:1121-1125`)
- Bounded termination of the inner `d`-closure / `d`-consistency loop of Procedure 3 in at most
  `|Q| · (d + 1)` steps for any finite-state target DROCA (`innerLoop_terminates`)
- Minimal synchronous-equivalence query oracle (`MSQOracle`), OPNI hypothesis consistency,
  counterexample novelty (`ocaLStar_counterexample_not_mem`), and partial correctness of
  Procedure 3 (`alg:activeLearn`, `ocaLStar_sound`, `main.tex:1106-1139`)
- VOCA observation tables with don't-care (`none`) entries (`VocaObservationTable`,
  `main.tex:1142-1145`)

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2509_05762

/-! ## Prefix-Closed and Suffix-Closed Word Sets -/

/-- A finite set of words `R` is prefix-closed if every prefix of a word in `R` also lies in
`R` (`main.tex:981`). -/
def IsPrefixClosed {α : Type*} (R : Finset (List α)) : Prop :=
  ∀ u v : List α, v ∈ R → u <+: v → u ∈ R

/-- Characterization of `IsPrefixClosed`. -/
theorem isPrefixClosed_iff {α : Type*} (R : Finset (List α)) :
    IsPrefixClosed R ↔ ∀ u v : List α, v ∈ R → u <+: v → u ∈ R := by rfl

/-- A finite set of words `C` is suffix-closed if every suffix of a word in `C` also lies in
`C` (`main.tex:981`). -/
def IsSuffixClosed {α : Type*} (C : Finset (List α)) : Prop :=
  ∀ u v : List α, v ∈ C → u <:+ v → u ∈ C

/-- Characterization of `IsSuffixClosed`. -/
theorem isSuffixClosed_iff {α : Type*} (C : Finset (List α)) :
    IsSuffixClosed C ↔ ∀ u v : List α, v ∈ C → u <:+ v → u ∈ C := by rfl

/-- Every nonempty prefix-closed set contains the empty word `ε`. -/
theorem nil_mem_of_isPrefixClosed {α : Type*} {R : Finset (List α)}
    (hne : R.Nonempty) (hR : IsPrefixClosed R) : ([] : List α) ∈ R := by
  obtain ⟨w, hw⟩ := hne
  exact hR [] w hw List.nil_prefix

/-- Every nonempty suffix-closed set contains the empty word `ε`. -/
theorem nil_mem_of_isSuffixClosed {α : Type*} {C : Finset (List α)}
    (hne : C.Nonempty) (hC : IsSuffixClosed C) : ([] : List α) ∈ C := by
  obtain ⟨w, hw⟩ := hne
  exact hC [] w hw List.nil_suffix

/-- Adding `r ++ [a]` (with `r ∈ R`) to a prefix-closed set `R` preserves prefix-closedness. -/
theorem isPrefixClosed_insert_append_singleton {α : Type*} [DecidableEq α]
    {R : Finset (List α)} (hR : IsPrefixClosed R) {r : List α} (hr : r ∈ R) (a : α) :
    IsPrefixClosed (insert (r ++ [a]) R) := by
  intro u v hv huv
  rcases Finset.mem_insert.mp hv with rfl | hvR
  · obtain ⟨t, ht⟩ := huv
    cases t using List.reverseRecOn with
    | nil =>
        rw [List.append_nil] at ht
        rw [ht]
        exact Finset.mem_insert_self _ _
    | append_singleton ts b =>
        rw [← List.append_assoc] at ht
        have ⟨hpref, _⟩ := List.append_inj' ht rfl
        exact Finset.mem_insert_of_mem (hR u r hr ⟨ts, hpref⟩)
  · exact Finset.mem_insert_of_mem (hR u v hvR huv)

/-- Adding all prefixes of a word `z` to a prefix-closed set `R` preserves prefix-closedness. -/
theorem isPrefixClosed_union_wordPrefixes {α : Type*} [DecidableEq α]
    {R : Finset (List α)} (hR : IsPrefixClosed R) (z : List α) :
    IsPrefixClosed (R ∪ wordPrefixes z) := by
  intro u v hv huv
  rcases Finset.mem_union.mp hv with hvR | hvz
  · exact Finset.mem_union_left _ (hR u v hvR huv)
  · exact Finset.mem_union_right _ (mem_wordPrefixes.mpr (huv.trans (mem_wordPrefixes.mp hvz)))

/-- Adding `a :: c` (with `c ∈ C`) to a suffix-closed set `C` preserves suffix-closedness. -/
theorem isSuffixClosed_insert_cons {α : Type*} [DecidableEq α]
    {C : Finset (List α)} (hC : IsSuffixClosed C) {c : List α} (hc : c ∈ C) (a : α) :
    IsSuffixClosed (insert (a :: c) C) := by
  intro u v hv huv
  rcases Finset.mem_insert.mp hv with rfl | hvC
  · rcases List.suffix_cons_iff.mp huv with rfl | hsuf
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hC u c hc hsuf)
  · exact Finset.mem_insert_of_mem (hC u v hvC huv)

/-- The one-letter extension set `R · Σ = {r a | r ∈ R, a ∈ Σ}`. -/
def rowExtensions {α : Type*} [Fintype α] [DecidableEq α] (R : Finset (List α)) :
    Finset (List α) :=
  R.biUnion fun r ↦ Finset.univ.image fun a ↦ r ++ [a]

/-- Membership characterization of `rowExtensions R`. -/
theorem mem_rowExtensions {α : Type*} [Fintype α] [DecidableEq α]
    {R : Finset (List α)} {w : List α} :
    w ∈ rowExtensions R ↔ ∃ r ∈ R, ∃ a : α, r ++ [a] = w := by
  simp [rowExtensions]

/-- The observation table domain `(R ∪ R · Σ) · C` (`main.tex:981, 997`). -/
def tableDomain {α : Type*} [Fintype α] [DecidableEq α] (R C : Finset (List α)) :
    Finset (List α) :=
  (R ∪ rowExtensions R).biUnion fun u ↦ C.image fun c ↦ u ++ c

/-- Membership characterization of `tableDomain R C`. -/
theorem mem_tableDomain {α : Type*} [Fintype α] [DecidableEq α]
    {R C : Finset (List α)} {w : List α} :
    w ∈ tableDomain R C ↔ ∃ u ∈ R ∪ rowExtensions R, ∃ c ∈ C, u ++ c = w := by
  simp [tableDomain]

/-- When `[] ∈ C`, every row representative `r ∈ R` belongs to `tableDomain R C`. -/
theorem subset_tableDomain_of_nil_mem {α : Type*} [Fintype α] [DecidableEq α]
    {R C : Finset (List α)} (hnil : ([] : List α) ∈ C) :
    R ⊆ tableDomain R C := by
  intro r hr
  exact mem_tableDomain.mpr ⟨r, Finset.mem_union_left _ hr, [], hnil, List.append_nil r⟩

/-! ## Observation Tables, `d`-Closedness, and `d`-Consistency (Definition 5) -/

/-- An observation table `T = (R, C, Memb, ce, Act)` for active learning of a DROCA
(Section 4, `main.tex:980-988`). -/
@[ext]
structure ObservationTable (α : Type*) where
  /-- Nonempty prefix-closed set of row representatives `R`. -/
  rows : Finset (List α)
  /-- Nonempty suffix-closed set of column suffixes `C`. -/
  cols : Finset (List α)
  /-- Nonemptiness of `R`. -/
  rows_nonempty : rows.Nonempty
  /-- Nonemptiness of `C`. -/
  cols_nonempty : cols.Nonempty
  /-- Prefix-closedness of `R`. -/
  rows_prefix_closed : IsPrefixClosed rows
  /-- Suffix-closedness of `C`. -/
  cols_suffix_closed : IsSuffixClosed cols
  /-- Membership answers `Memb : Σ^* → Bool`. -/
  memb : List α → Bool
  /-- Counter-effect answers `ce : Σ^* → ℕ`. -/
  ce : List α → ℕ
  /-- Counter-action answers `Act : Σ^* → ActionTuple α`. -/
  act : List α → ActionTuple α

namespace ObservationTable

/-- The row entry `row(r) = (ce(r), (Memb(r c), Act(r c))_{c ∈ C})` of an observation table
(`main.tex:987`). -/
def row {α : Type*} (T : ObservationTable α) (r : List α) :
    ℕ × (T.cols → Bool × ActionTuple α) :=
  (T.ce r, fun c ↦ (T.memb (r ++ c.1), T.act (r ++ c.1)))

/-- Equality criterion for two rows in an observation table. -/
theorem row_eq_iff {α : Type*} (T : ObservationTable α) (r s : List α) :
    T.row r = T.row s ↔
      T.ce r = T.ce s ∧
      ∀ c ∈ T.cols, T.memb (r ++ c) = T.memb (s ++ c) ∧ T.act (r ++ c) = T.act (s ++ c) := by
  unfold row
  constructor
  · intro h
    have h1 := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    refine ⟨h1, fun c hc => ?_⟩
    have hc_eq := congrFun h2 ⟨c, hc⟩
    exact ⟨(Prod.mk.inj hc_eq).1, (Prod.mk.inj hc_eq).2⟩
  · rintro ⟨hce, hcol⟩
    refine Prod.ext hce (funext fun ⟨c, hc⟩ => ?_)
    exact Prod.ext (hcol c hc).1 (hcol c hc).2

/-- Definition 5(1) (`main.tex:992`): `T` is `d`-closed if for every `r' ∈ R · Σ` with
`ce(r') ≤ d` there exists `r ∈ R` with `row(r) = row(r')`. -/
def IsDClosed {α : Type*} (T : ObservationTable α) (d : ℕ) : Prop :=
  ∀ r ∈ T.rows, ∀ a : α, T.ce (r ++ [a]) ≤ d →
    ∃ r' ∈ T.rows, T.row r' = T.row (r ++ [a])

/-- Characterization of `IsDClosed`. -/
theorem isDClosed_iff {α : Type*} (T : ObservationTable α) (d : ℕ) :
    T.IsDClosed d ↔
      ∀ r ∈ T.rows, ∀ a : α, T.ce (r ++ [a]) ≤ d →
        ∃ r' ∈ T.rows, T.row r' = T.row (r ++ [a]) := by rfl

/-- Definition 5(2) (`main.tex:993`): `T` is `d`-consistent if for all `r, s ∈ R` with
`ce(r) = ce(s) ≤ d` and `row(r) = row(s)`, every `a ∈ Σ` satisfies `row(r a) = row(s a)`. -/
def IsDConsistent {α : Type*} (T : ObservationTable α) (d : ℕ) : Prop :=
  ∀ r ∈ T.rows, ∀ s ∈ T.rows, T.ce r = T.ce s → T.ce r ≤ d → T.row r = T.row s →
    ∀ a : α, T.row (r ++ [a]) = T.row (s ++ [a])

/-- Characterization of `IsDConsistent`. -/
theorem isDConsistent_iff {α : Type*} (T : ObservationTable α) (d : ℕ) :
    T.IsDConsistent d ↔
      ∀ r ∈ T.rows, ∀ s ∈ T.rows, T.ce r = T.ce s → T.ce r ≤ d → T.row r = T.row s →
        ∀ a : α, T.row (r ++ [a]) = T.row (s ++ [a]) := by rfl

/-- Extract the passive learning sample set `S_+ ∪ S_-` from the observation table domain
`(R ∪ R · Σ) · C` (Procedure 3, lines 11–12, `main.tex:1128-1129`). -/
def toSampleSet {α : Type*} [Fintype α] [DecidableEq α] (T : ObservationTable α) :
    SampleSet α where
  pos := (tableDomain T.rows T.cols).filter fun w ↦ T.memb w = true
  neg := (tableDomain T.rows T.cols).filter fun w ↦ T.memb w = false

/-- The sample set extracted from any observation table is consistent (`S_+ ∩ S_- = ∅`). -/
theorem toSampleSet_isConsistent {α : Type*} [Fintype α] [DecidableEq α]
    (T : ObservationTable α) : T.toSampleSet.IsConsistent := by
  rw [SampleSet.isConsistent_iff]
  intro w hpos hneg
  simp only [toSampleSet, Finset.mem_filter] at hpos hneg
  rw [hpos.2] at hneg
  exact Bool.noConfusion hneg.2

/-- The combined sample words of `T.toSampleSet` equal `tableDomain T.rows T.cols`. -/
theorem toSampleSet_all_eq {α : Type*} [Fintype α] [DecidableEq α]
    (T : ObservationTable α) :
    T.toSampleSet.all = tableDomain T.rows T.cols := by
  ext w
  rw [SampleSet.mem_all]
  simp only [toSampleSet, Finset.mem_filter]
  cases h : T.memb w <;> simp

end ObservationTable

/-! ## Target DROCA Oracle Semantics and Induced Observation Tables -/

/-- Exact counter-action tuple of a target DROCA `A` after reading `w` (`main.tex:981`). -/
def DROCA.actionTuple {Q α : Type*} (A : DROCA Q α) (w : List α) : ActionTuple α where
  sign := counterSign (A.ce w)
  effect a := some <|
    if A.ce w = 0 then (A.delta0 (A.evalState w) a).2.toCounterOp
    else (A.delta1 (A.evalState w) a).2

/-- Sign component of `DROCA.actionTuple`. -/
@[simp]
theorem DROCA.actionTuple_sign {Q α : Type*} (A : DROCA Q α) (w : List α) :
    (A.actionTuple w).sign = counterSign (A.ce w) := by rfl

/-- Effect component of `DROCA.actionTuple` at counter value `0`. -/
theorem DROCA.actionTuple_effect_zero {Q α : Type*} (A : DROCA Q α) {w : List α}
    (h : A.ce w = 0) (a : α) :
    (A.actionTuple w).effect a = some (A.delta0 (A.evalState w) a).2.toCounterOp := by
  simp [DROCA.actionTuple, h]

/-- Effect component of `DROCA.actionTuple` at a positive counter value. -/
theorem DROCA.actionTuple_effect_pos {Q α : Type*} (A : DROCA Q α) {w : List α}
    (h : 0 < A.ce w) (a : α) :
    (A.actionTuple w).effect a = some (A.delta1 (A.evalState w) a).2 := by
  simp [DROCA.actionTuple, Nat.ne_of_gt h]

/-- The counter-action tuple of `A` depends only on the configuration `(A(w), ce_A(w))`. -/
theorem DROCA.actionTuple_eq_of_run_eq {Q α : Type*} (A : DROCA Q α) {u v : List α}
    (h : A.run u = A.run v) : A.actionTuple u = A.actionTuple v := by
  have hst : A.evalState u = A.evalState v := by
    rw [DROCA.evalState_eq_fst, DROCA.evalState_eq_fst, h]
  have hce : A.ce u = A.ce v := by
    rw [DROCA.ce_eq_snd, DROCA.ce_eq_snd, h]
  ext a
  · simp [DROCA.actionTuple, hce]
  · simp [DROCA.actionTuple, hst, hce]

/-- If two words have the same counter value and the same `actionTuple` in `A`, then extending
both by any letter `a` yields the same counter value in `A`. -/
theorem DROCA.ce_append_eq_of_ce_and_actionTuple_eq {Q α : Type*} (A : DROCA Q α)
    {r s : List α} (hce : A.ce r = A.ce s) (hact : A.actionTuple r = A.actionTuple s) (a : α) :
    A.ce (r ++ [a]) = A.ce (s ++ [a]) := by
  have heff : (A.actionTuple r).effect a = (A.actionTuple s).effect a :=
    congrFun (congrArg ActionTuple.effect hact) a
  simp only [DROCA.actionTuple, hce, Option.some.injEq] at heff
  by_cases hs0 : A.ce s = 0
  · have hr0 : A.ce r = 0 := hce.trans hs0
    simp only [hs0, ↓reduceIte] at heff
    have hop : (A.delta0 (A.evalState r) a).2 = (A.delta0 (A.evalState s) a).2 :=
      ZeroCounterOp.toCounterOp_injective heff
    rw [DROCA.ce_eq_snd, DROCA.ce_eq_snd, A.run_append_singleton_zero hr0 a,
      A.run_append_singleton_zero hs0 a]
    simp [hop]
  · have hspos : 0 < A.ce s := Nat.pos_of_ne_zero hs0
    have hrpos : 0 < A.ce r := hce ▸ hspos
    simp only [hs0, ↓reduceIte] at heff
    rw [DROCA.ce_eq_snd, DROCA.ce_eq_snd, A.run_append_singleton_pos hrpos a,
      A.run_append_singleton_pos hspos a]
    simp [heff, hce]

/-- Observation table filled by membership (`MQ_A`) and counter-value (`CV_A`) queries to a
target DROCA `A` for given row and column sets `(R, C)`. -/
@[expose] noncomputable def DROCA.obsTable {Q α : Type*} (A : DROCA Q α)
    (R C : Finset (List α)) (hRne : R.Nonempty) (hCne : C.Nonempty)
    (hR : IsPrefixClosed R) (hC : IsSuffixClosed C) : ObservationTable α where
  rows := R
  cols := C
  rows_nonempty := hRne
  cols_nonempty := hCne
  rows_prefix_closed := hR
  cols_suffix_closed := hC
  memb w := by
    classical
    exact decide (A.Accepts w)
  ce := A.ce
  act := A.actionTuple

/-- Rows of `A.obsTable`. -/
@[simp] theorem DROCA.obsTable_rows {Q α : Type*} (A : DROCA Q α)
    (R C : Finset (List α)) (hRne : R.Nonempty) (hCne : C.Nonempty)
    (hR : IsPrefixClosed R) (hC : IsSuffixClosed C) :
    (A.obsTable R C hRne hCne hR hC).rows = R := by rfl

/-- Columns of `A.obsTable`. -/
@[simp] theorem DROCA.obsTable_cols {Q α : Type*} (A : DROCA Q α)
    (R C : Finset (List α)) (hRne : R.Nonempty) (hCne : C.Nonempty)
    (hR : IsPrefixClosed R) (hC : IsSuffixClosed C) :
    (A.obsTable R C hRne hCne hR hC).cols = C := by rfl

/-- Counter-value function of `A.obsTable`. -/
@[simp] theorem DROCA.obsTable_ce {Q α : Type*} (A : DROCA Q α)
    (R C : Finset (List α)) (hRne : R.Nonempty) (hCne : C.Nonempty)
    (hR : IsPrefixClosed R) (hC : IsSuffixClosed C) :
    (A.obsTable R C hRne hCne hR hC).ce = A.ce := by rfl

/-- Action-tuple function of `A.obsTable`. -/
@[simp] theorem DROCA.obsTable_act {Q α : Type*} (A : DROCA Q α)
    (R C : Finset (List α)) (hRne : R.Nonempty) (hCne : C.Nonempty)
    (hR : IsPrefixClosed R) (hC : IsSuffixClosed C) :
    (A.obsTable R C hRne hCne hR hC).act = A.actionTuple := by rfl

/-- Membership entry of `A.obsTable` agrees with acceptance by `A`. -/
theorem DROCA.obsTable_memb_eq_true_iff {Q α : Type*} (A : DROCA Q α)
    (R C : Finset (List α)) (hRne : R.Nonempty) (hCne : C.Nonempty)
    (hR : IsPrefixClosed R) (hC : IsSuffixClosed C) (w : List α) :
    (A.obsTable R C hRne hCne hR hC).memb w = true ↔ A.Accepts w := by
  classical
  change decide (A.Accepts w) = true ↔ A.Accepts w
  simp

/-- Two words reaching the same configuration in `A` have identical rows in `A.obsTable`. -/
theorem DROCA.obsTable_row_eq_of_run_eq {Q α : Type*} (A : DROCA Q α)
    (R C : Finset (List α)) (hRne : R.Nonempty) (hCne : C.Nonempty)
    (hR : IsPrefixClosed R) (hC : IsSuffixClosed C)
    {u v : List α} (hrun : A.run u = A.run v) :
    (A.obsTable R C hRne hCne hR hC).row u = (A.obsTable R C hRne hCne hR hC).row v := by
  rw [ObservationTable.row_eq_iff]
  have hce : A.ce u = A.ce v := by rw [DROCA.ce_eq_snd, DROCA.ce_eq_snd, hrun]
  refine ⟨hce, fun c _ => ?_⟩
  have hrun_c : A.run (u ++ c) = A.run (v ++ c) := by
    rw [A.run_append, A.run_append, hrun]
  have hacc_iff : A.Accepts (u ++ c) ↔ A.Accepts (v ++ c) := by
    rw [DROCA.accepts_iff, DROCA.accepts_iff, DROCA.evalState_eq_fst, DROCA.evalState_eq_fst,
      hrun_c]
  refine ⟨?_, A.actionTuple_eq_of_run_eq hrun_c⟩
  classical
  change decide (A.Accepts (u ++ c)) = decide (A.Accepts (v ++ c))
  simp [hacc_iff]

/-- Exact justification of Procedure 3, lines 8–9 (`main.tex:1121-1125`): for a table induced by
a target DROCA `A`, failure of `d`-consistency is equivalent to the existence of `r, s ∈ R`,
`a ∈ α`, `c ∈ C` with `ce(r) = ce(s) ≤ d`, `row(r) = row(s)`, and either
`Memb(r a c) ≠ Memb(s a c)` or `Act(r a c) ≠ Act(s a c)`. -/
theorem DROCA.not_isDConsistent_iff {Q α : Type*} (A : DROCA Q α)
    (R C : Finset (List α)) (hRne : R.Nonempty) (hCne : C.Nonempty)
    (hR : IsPrefixClosed R) (hC : IsSuffixClosed C) (d : ℕ) :
    ¬ (A.obsTable R C hRne hCne hR hC).IsDConsistent d ↔
      ∃ r ∈ R, ∃ s ∈ R, ∃ a : α, ∃ c ∈ C,
        A.ce r = A.ce s ∧ A.ce r ≤ d ∧
        (A.obsTable R C hRne hCne hR hC).row r = (A.obsTable R C hRne hCne hR hC).row s ∧
        ((A.obsTable R C hRne hCne hR hC).memb (r ++ [a] ++ c) ≠
            (A.obsTable R C hRne hCne hR hC).memb (s ++ [a] ++ c) ∨
          (A.obsTable R C hRne hCne hR hC).act (r ++ [a] ++ c) ≠
            (A.obsTable R C hRne hCne hR hC).act (s ++ [a] ++ c)) := by
  let T := A.obsTable R C hRne hCne hR hC
  have hnil : ([] : List α) ∈ C := nil_mem_of_isSuffixClosed hCne hC
  constructor
  · intro hnot
    rw [ObservationTable.isDConsistent_iff] at hnot
    push Not at hnot
    obtain ⟨r, hr, s, hs, hce_rs, hced, hrow_rs, a, hrow_ne⟩ := hnot
    have hact_rs : A.actionTuple r = A.actionTuple s := by
      have hcol := ((T.row_eq_iff r s).mp hrow_rs).2 [] hnil
      simpa [T, DROCA.obsTable] using hcol.2
    have hce_ext : T.ce (r ++ [a]) = T.ce (s ++ [a]) :=
      A.ce_append_eq_of_ce_and_actionTuple_eq hce_rs hact_rs a
    have hex_c : ∃ c ∈ C,
        T.memb (r ++ [a] ++ c) ≠ T.memb (s ++ [a] ++ c) ∨
        T.act (r ++ [a] ++ c) ≠ T.act (s ++ [a] ++ c) := by
      by_contra hall
      push Not at hall
      apply hrow_ne
      rw [T.row_eq_iff]
      exact ⟨hce_ext, hall⟩
    obtain ⟨c, hc, hdiff⟩ := hex_c
    exact ⟨r, hr, s, hs, a, c, hc, hce_rs, hced, hrow_rs, hdiff⟩
  · rintro ⟨r, hr, s, hs, a, c, hc, hce_rs, hced, hrow_rs, hdiff⟩ hcons
    have hrow_ext := (T.isDConsistent_iff d).mp hcons r hr s hs hce_rs hced hrow_rs a
    have hc_eq := ((T.row_eq_iff _ _).mp hrow_ext).2 c hc
    rcases hdiff with hm | ha
    · exact hm hc_eq.1
    · exact ha hc_eq.2

/-! ## Bounded Termination of the Inner Loop of Procedure 3 (`alg:activeLearn`) -/

/-- The finite set of distinct row tuples occurring in `T` among rows `r ∈ R` with `ce(r) ≤ d`. -/
noncomputable def distinctBoundedRows {Q α : Type*} (A : DROCA Q α)
    (R C : Finset (List α)) (_hRne : R.Nonempty) (_hCne : C.Nonempty)
    (_hR : IsPrefixClosed R) (_hC : IsSuffixClosed C) (d : ℕ) :
    Finset (ℕ × (C → Bool × ActionTuple α)) := by
  classical
  let rowFn : List α → ℕ × (C → Bool × ActionTuple α) :=
    fun r => (A.ce r, fun c => (decide (A.Accepts (r ++ c.1)), A.actionTuple (r ++ c.1)))
  exact (R.filter fun r ↦ A.ce r ≤ d).image rowFn

/-- Membership characterization of `distinctBoundedRows`. -/
theorem mem_distinctBoundedRows {Q α : Type*} (A : DROCA Q α)
    (R C : Finset (List α)) (hRne : R.Nonempty) (hCne : C.Nonempty)
    (hR : IsPrefixClosed R) (hC : IsSuffixClosed C) (d : ℕ)
    {x : ℕ × (C → Bool × ActionTuple α)} :
    x ∈ distinctBoundedRows A R C hRne hCne hR hC d ↔
      ∃ r ∈ R, A.ce r ≤ d ∧ (A.obsTable R C hRne hCne hR hC).row r = x := by
  classical
  unfold distinctBoundedRows
  dsimp only
  rw [Finset.mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [Finset.mem_filter] at hr
    exact ⟨r, hr.1, hr.2, rfl⟩
  · rintro ⟨r, hr, hced, rfl⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, hced⟩, rfl⟩

/-- On any finite-state target DROCA `A`, the number of distinct rows among `{r ∈ R | ce(r) ≤ d}`
is at most `|Q| · (d + 1)`. -/
theorem distinctBoundedRows_card_le {Q α : Type*} [Fintype Q] (A : DROCA Q α)
    (R C : Finset (List α)) (hRne : R.Nonempty) (hCne : C.Nonempty)
    (hR : IsPrefixClosed R) (hC : IsSuffixClosed C) (d : ℕ) :
    (distinctBoundedRows A R C hRne hCne hR hC d).card ≤ Fintype.card Q * (d + 1) := by
  classical
  let T := A.obsTable R C hRne hCne hR hC
  let f : Q × Fin (d + 1) → Option (ℕ × (C → Bool × ActionTuple α)) := fun cfg =>
    if h : ∃ r ∈ R, A.evalState r = cfg.1 ∧ A.ce r = cfg.2.val then
      some (T.row h.choose)
    else
      none
  have hsub : (distinctBoundedRows A R C hRne hCne hR hC d).image some ⊆
      Finset.univ.image f := by
    intro y hy
    obtain ⟨rowVal, hrow, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hr, hced, rfl⟩ := (mem_distinctBoundedRows A R C hRne hCne hR hC d).mp hrow
    refine Finset.mem_image.mpr ⟨(A.evalState r, ⟨A.ce r, Nat.lt_succ_of_le hced⟩),
      Finset.mem_univ _, ?_⟩
    have hex : ∃ r' ∈ R, A.evalState r' = A.evalState r ∧ A.ce r' = A.ce r := ⟨r, hr, rfl, rfl⟩
    simp only [f, hex, ↓reduceDIte]
    have hrun : A.run hex.choose = A.run r := by
      rw [DROCA.run_eq_pair, DROCA.run_eq_pair, hex.choose_spec.2.1, hex.choose_spec.2.2]
    exact congrArg some (A.obsTable_row_eq_of_run_eq R C hRne hCne hR hC hrun)
  calc
    (distinctBoundedRows A R C hRne hCne hR hC d).card
        = ((distinctBoundedRows A R C hRne hCne hR hC d).image some).card :=
          (Finset.card_image_of_injective _ (Option.some_injective _)).symm
    _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Q × Fin (d + 1))).card := Finset.card_image_le
    _ = Fintype.card Q * (d + 1) := by simp

/-- Adding a `d`-closure witness `r ++ [a]` (with `ce(r a) ≤ d` and new row) strictly increases
the number of distinct bounded rows. -/
theorem distinctBoundedRows_card_lt_of_close_step {Q α : Type*} [DecidableEq α] (A : DROCA Q α)
    (R C : Finset (List α)) (hRne : R.Nonempty) (hCne : C.Nonempty)
    (hR : IsPrefixClosed R) (hC : IsSuffixClosed C) (d : ℕ)
    {r : List α} (hr : r ∈ R) (a : α)
    (hced : A.ce (r ++ [a]) ≤ d)
    (hnew : ∀ r' ∈ R, (A.obsTable R C hRne hCne hR hC).row r' ≠
      (A.obsTable R C hRne hCne hR hC).row (r ++ [a])) :
    (distinctBoundedRows A R C hRne hCne hR hC d).card <
      (distinctBoundedRows A (insert (r ++ [a]) R) C
        (Finset.insert_nonempty _ R) hCne
        (isPrefixClosed_insert_append_singleton hR hr a) hC d).card := by
  let R' := insert (r ++ [a]) R
  have hR'ne : R'.Nonempty := Finset.insert_nonempty _ R
  have hR' : IsPrefixClosed R' := isPrefixClosed_insert_append_singleton hR hr a
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(A.obsTable R' C hR'ne hCne hR' hC).row (r ++ [a]), ?_, ?_⟩
    · exact (mem_distinctBoundedRows A R' C hR'ne hCne hR' hC d).mpr
        ⟨r ++ [a], Finset.mem_insert_self _ _, hced, rfl⟩
    · intro hmem
      obtain ⟨r', hr', _, heq⟩ := (mem_distinctBoundedRows A R C hRne hCne hR hC d).mp hmem
      exact hnew r' hr' heq
  · intro x hx
    obtain ⟨r', hr', hced', rfl⟩ := (mem_distinctBoundedRows A R C hRne hCne hR hC d).mp hx
    exact (mem_distinctBoundedRows A R' C hR'ne hCne hR' hC d).mpr
      ⟨r', Finset.mem_insert_of_mem hr', hced', rfl⟩

/-- Adding a `d`-consistency distinguishing suffix `a :: c` to `C` strictly increases the number
of distinct bounded rows. -/
theorem distinctBoundedRows_card_lt_of_consistent_step {Q α : Type*} [DecidableEq α]
    (A : DROCA Q α) (R C : Finset (List α)) (hRne : R.Nonempty) (hCne : C.Nonempty)
    (hR : IsPrefixClosed R) (hC : IsSuffixClosed C) (d : ℕ)
    {r s : List α} (hr : r ∈ R) (hs : s ∈ R) (a : α) {c : List α} (hc : c ∈ C)
    (hce_rs : A.ce r = A.ce s) (hced : A.ce r ≤ d)
    (hrow_rs : (A.obsTable R C hRne hCne hR hC).row r =
      (A.obsTable R C hRne hCne hR hC).row s)
    (hdiff : (A.obsTable R C hRne hCne hR hC).memb (r ++ [a] ++ c) ≠
        (A.obsTable R C hRne hCne hR hC).memb (s ++ [a] ++ c) ∨
      (A.obsTable R C hRne hCne hR hC).act (r ++ [a] ++ c) ≠
        (A.obsTable R C hRne hCne hR hC).act (s ++ [a] ++ c)) :
    (distinctBoundedRows A R C hRne hCne hR hC d).card <
      (distinctBoundedRows A R (insert (a :: c) C) hRne (Finset.insert_nonempty _ C)
        hR (isSuffixClosed_insert_cons hC hc a) d).card := by
  classical
  let C' := insert (a :: c) C
  have hC'ne : C'.Nonempty := Finset.insert_nonempty _ C
  have hC' : IsSuffixClosed C' := isSuffixClosed_insert_cons hC hc a
  let T := A.obsTable R C hRne hCne hR hC
  let T' := A.obsTable R C' hRne hC'ne hR hC'
  let proj : (ℕ × (C' → Bool × ActionTuple α)) → (ℕ × (C → Bool × ActionTuple α)) :=
    fun v => (v.1, fun x => v.2 ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
  have hproj_row : ∀ u : List α, proj (T'.row u) = T.row u := fun _ => rfl
  let S₁ := distinctBoundedRows A R C hRne hCne hR hC d
  let S₂ := distinctBoundedRows A R C' hRne hC'ne hR hC' d
  have himg : S₂.image proj = S₁ := by
    ext x
    rw [Finset.mem_image, mem_distinctBoundedRows]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨u, hu, hced_u, rfl⟩ := (mem_distinctBoundedRows A R C' hRne hC'ne hR hC' d).mp hy
      exact ⟨u, hu, hced_u, hproj_row u⟩
    · rintro ⟨u, hu, hced_u, rfl⟩
      exact ⟨T'.row u,
        (mem_distinctBoundedRows A R C' hRne hC'ne hR hC' d).mpr ⟨u, hu, hced_u, rfl⟩,
        hproj_row u⟩
  have hr_mem : T'.row r ∈ S₂ :=
    (mem_distinctBoundedRows A R C' hRne hC'ne hR hC' d).mpr ⟨r, hr, hced, rfl⟩
  have hs_mem : T'.row s ∈ S₂ :=
    (mem_distinctBoundedRows A R C' hRne hC'ne hR hC' d).mpr ⟨s, hs, hce_rs ▸ hced, rfl⟩
  have hne_row : T'.row r ≠ T'.row s := by
    intro heq
    have hcol := ((T'.row_eq_iff r s).mp heq).2 (a :: c) (Finset.mem_insert_self _ _)
    have hrc : r ++ [a] ++ c = r ++ (a :: c) := by simp
    have hsc : s ++ [a] ++ c = s ++ (a :: c) := by simp
    rw [hrc, hsc] at hdiff
    rcases hdiff with hm | ha
    · exact hm hcol.1
    · exact ha hcol.2
  have heq_proj : proj (T'.row r) = proj (T'.row s) := by
    rw [hproj_row, hproj_row, hrow_rs]
  have hnot_inj : ¬ Set.InjOn proj (S₂ : Set _) := fun hinj =>
    hne_row (hinj hr_mem hs_mem heq_proj)
  change S₁.card < S₂.card
  rw [← himg]
  have hle : (S₂.image proj).card ≤ S₂.card := Finset.card_image_le
  refine lt_of_le_of_ne hle fun heq => hnot_inj ?_
  exact Finset.injOn_of_card_image_eq heq

/-- Inner-loop termination of Procedure 3 (`alg:activeLearn`, lines 4–10, `main.tex:1116-1127`):
starting from any nonempty prefix-closed `R` and nonempty suffix-closed `C` on a finite-state
target DROCA `A`, iterating `d`-closure and `d`-consistency updates terminates in at most
`|Q| · (d + 1)` steps and produces an extended observation table `(R', C')` (with `R ⊆ R'` and
`C ⊆ C'`) that is both `d`-closed and `d`-consistent. -/
theorem ocaLStar_innerLoop_terminates {Q α : Type*} [Finite Q]
    (A : DROCA Q α) (d : ℕ) :
    ∀ (R C : Finset (List α)), R.Nonempty → C.Nonempty →
      IsPrefixClosed R → IsSuffixClosed C →
      ∃ (R' C' : Finset (List α)) (hR'ne : R'.Nonempty) (hC'ne : C'.Nonempty)
        (hR' : IsPrefixClosed R') (hC' : IsSuffixClosed C'),
        R ⊆ R' ∧ C ⊆ C' ∧
        (A.obsTable R' C' hR'ne hC'ne hR' hC').IsDClosed d ∧
        (A.obsTable R' C' hR'ne hC'ne hR' hC').IsDConsistent d := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  intro R C hRne hCne hR hC
  let bound := Fintype.card Q * (d + 1)
  have haux : ∀ k : ℕ, ∀ (R C : Finset (List α)) (hRne : R.Nonempty) (hCne : C.Nonempty)
      (hR : IsPrefixClosed R) (hC : IsSuffixClosed C),
      bound - (distinctBoundedRows A R C hRne hCne hR hC d).card ≤ k →
      ∃ (R' C' : Finset (List α)) (hR'ne : R'.Nonempty) (hC'ne : C'.Nonempty)
        (hR' : IsPrefixClosed R') (hC' : IsSuffixClosed C'),
        R ⊆ R' ∧ C ⊆ C' ∧
        (A.obsTable R' C' hR'ne hC'ne hR' hC').IsDClosed d ∧
        (A.obsTable R' C' hR'ne hC'ne hR' hC').IsDConsistent d := by
    intro k
    induction k with
    | zero =>
        intro R C hRne hCne hR hC hk
        have hle := distinctBoundedRows_card_le A R C hRne hCne hR hC d
        have hfull : (distinctBoundedRows A R C hRne hCne hR hC d).card = bound := by omega
        refine ⟨R, C, hRne, hCne, hR, hC, Finset.Subset.refl _, Finset.Subset.refl _, ?_, ?_⟩
        · by_contra hnot
          rw [ObservationTable.isDClosed_iff] at hnot
          push Not at hnot
          obtain ⟨r, hr, a, hced, hnew⟩ := hnot
          have hlt := distinctBoundedRows_card_lt_of_close_step A R C hRne hCne hR hC d
            hr a hced hnew
          have hle' := distinctBoundedRows_card_le A (insert (r ++ [a]) R) C
            (Finset.insert_nonempty _ R) hCne
            (isPrefixClosed_insert_append_singleton hR hr a) hC d
          omega
        · by_contra hnot
          obtain ⟨r, hr, s, hs, a, c, hc, hce_rs, hced, hrow_rs, hdiff⟩ :=
            (A.not_isDConsistent_iff R C hRne hCne hR hC d).mp hnot
          have hlt := distinctBoundedRows_card_lt_of_consistent_step A R C hRne hCne hR hC d
            hr hs a hc hce_rs hced hrow_rs hdiff
          have hle' := distinctBoundedRows_card_le A R (insert (a :: c) C) hRne
            (Finset.insert_nonempty _ C) hR (isSuffixClosed_insert_cons hC hc a) d
          omega
    | succ k ih =>
        intro R C hRne hCne hR hC hk
        by_cases hclosed : (A.obsTable R C hRne hCne hR hC).IsDClosed d
        · by_cases hcons : (A.obsTable R C hRne hCne hR hC).IsDConsistent d
          · exact ⟨R, C, hRne, hCne, hR, hC, Finset.Subset.refl _, Finset.Subset.refl _,
              hclosed, hcons⟩
          · obtain ⟨r, hr, s, hs, a, c, hc, hce_rs, hced, hrow_rs, hdiff⟩ :=
              (A.not_isDConsistent_iff R C hRne hCne hR hC d).mp hcons
            have hlt := distinctBoundedRows_card_lt_of_consistent_step A R C hRne hCne hR hC d
              hr hs a hc hce_rs hced hrow_rs hdiff
            have hle := distinctBoundedRows_card_le A R C hRne hCne hR hC d
            obtain ⟨R', C', hR'ne, hC'ne, hR', hC', hsubR, hsubC, hcl', hco'⟩ :=
              ih R (insert (a :: c) C) hRne (Finset.insert_nonempty _ C)
                hR (isSuffixClosed_insert_cons hC hc a) (by omega)
            exact ⟨R', C', hR'ne, hC'ne, hR', hC', hsubR,
              (Finset.subset_insert _ _).trans hsubC, hcl', hco'⟩
        · rw [ObservationTable.isDClosed_iff] at hclosed
          push Not at hclosed
          obtain ⟨r, hr, a, hced, hnew⟩ := hclosed
          have hlt := distinctBoundedRows_card_lt_of_close_step A R C hRne hCne hR hC d
            hr a hced hnew
          have hle := distinctBoundedRows_card_le A R C hRne hCne hR hC d
          obtain ⟨R', C', hR'ne, hC'ne, hR', hC', hsubR, hsubC, hcl', hco'⟩ :=
            ih (insert (r ++ [a]) R) C (Finset.insert_nonempty _ R) hCne
              (isPrefixClosed_insert_append_singleton hR hr a) hC (by omega)
          exact ⟨R', C', hR'ne, hC'ne, hR', hC',
            (Finset.subset_insert _ _).trans hsubR, hsubC, hcl', hco'⟩
  exact haux (bound - (distinctBoundedRows A R C hRne hCne hR hC d).card)
    R C hRne hCne hR hC le_rfl

/-! ## Minimal Synchronous-Equivalence Oracle and Procedure 3 (`OCA-L*`) -/

universe u

/-- A minimal synchronous-equivalence oracle `MSQ_A` for a target DROCA `A`
(Section 4, `main.tex:969`): returns `none` ("yes") iff the hypothesis DROCA `B` is both
language-equivalent and counter-synchronous to `A`, and otherwise returns a counterexample `z`
witnessing a discrepancy in either acceptance or counter-effect. -/
structure MSQOracle {Q : Type*} {α : Type u} (A : DROCA Q α) where
  /-- Equivalence query on any finite-state hypothesis DROCA `B`. -/
  query : ∀ {Q' : Type u}, [Fintype Q'] → DROCA Q' α → Option (List α)
  /-- Returning `none` certifies language equivalence and counter-synchrony. -/
  spec_none : ∀ {Q' : Type u} [Fintype Q'] (B : DROCA Q' α),
    query B = none → A.LanguageEquiv B ∧ A.CounterSynchronous B
  /-- Returning `some z` certifies that `z` separates `A` and `B` in language or counter-effect. -/
  spec_some : ∀ {Q' : Type u} [Fintype Q'] (B : DROCA Q' α) (z : List α),
    query B = some z → (A.Accepts z ↔ ¬ B.Accepts z) ∨ A.ce z ≠ B.ce z

/-- Single-round OPNI hypothesis consistency (Procedure 3, lines 11–13, `main.tex:1128-1130`):
running `opni` on the sample set extracted from `A.obsTable` yields a DROCA agreeing with `A` on
acceptance for every word in `(R ∪ R · Σ) · C` and on counter-effects for every prefix of
`(R ∪ R · Σ) · C`. -/
theorem ocaLStar_hypothesis_consistent {Q α : Type*} [Fintype α] [LinearOrder α]
    (A : DROCA Q α) (R C : Finset (List α)) (hRne : R.Nonempty) (hCne : C.Nonempty)
    (hR : IsPrefixClosed R) (hC : IsSuffixClosed C) :
    let T := A.obsTable R C hRne hCne hR hC
    let B := opni T.toSampleSet A.ce
    (∀ w ∈ tableDomain R C, B.Accepts w ↔ A.Accepts w) ∧
    (∀ w ∈ prefixes (tableDomain R C), B.ce w = A.ce w) := by
  intro T B
  have hcons := (DROCA.consistentWith_iff B T.toSampleSet A.ce).mp
    (theorem_opni_correct T.toSampleSet_isConsistent (A.validCounterEffect T.toSampleSet))
  refine ⟨fun w hw => ?_, fun w hw => hcons.2.2 w (by rwa [T.toSampleSet_all_eq])⟩
  classical
  by_cases hacc : A.Accepts w
  · have hpos : w ∈ T.toSampleSet.pos := by
      simp only [ObservationTable.toSampleSet, Finset.mem_filter]
      refine ⟨hw, ?_⟩
      change decide (A.Accepts w) = true
      simp [hacc]
    exact ⟨fun _ => hacc, fun _ => hcons.1 w hpos⟩
  · have hneg : w ∈ T.toSampleSet.neg := by
      simp only [ObservationTable.toSampleSet, Finset.mem_filter]
      refine ⟨hw, ?_⟩
      change decide (A.Accepts w) = false
      simp [hacc]
    exact ⟨fun hB => (hcons.2.1 w hneg hB).elim, fun hA => (hacc hA).elim⟩

/-- Counterexample novelty (Procedure 3, lines 14–17, `main.tex:1131-1136`): any counterexample
`z` returned by `MSQ_A` on the OPNI hypothesis `B` lies outside `(R ∪ R · Σ) · C` (and hence
outside `R`), so adding all prefixes of `z` strictly enlarges `R`. -/
theorem ocaLStar_counterexample_not_mem {Q : Type*} {α : Type u} [Fintype α] [LinearOrder α]
    (A : DROCA Q α) (oracle : MSQOracle A)
    (R C : Finset (List α)) (hRne : R.Nonempty) (hCne : C.Nonempty)
    (hR : IsPrefixClosed R) (hC : IsSuffixClosed C)
    {z : List α}
    (hce : oracle.query (opni (A.obsTable R C hRne hCne hR hC).toSampleSet A.ce) = some z) :
    z ∉ tableDomain R C ∧ z ∉ R ∧ R.card < (R ∪ wordPrefixes z).card := by
  have hspec := oracle.spec_some _ z hce
  have hhyp := ocaLStar_hypothesis_consistent A R C hRne hCne hR hC
  have hz_not_dom : z ∉ tableDomain R C := by
    intro hmem
    rcases hspec with hacc_diff | hce_diff
    · have heq := hhyp.1 z hmem
      tauto
    · exact hce_diff (hhyp.2 z (subset_prefixes _ hmem)).symm
  have hz_not_R : z ∉ R := fun hzR =>
    hz_not_dom (subset_tableDomain_of_nil_mem (nil_mem_of_isSuffixClosed hCne hC) hzR)
  refine ⟨hz_not_dom, hz_not_R, ?_⟩
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset Finset.subset_union_left]
  exact ⟨z, Finset.mem_union_right _ (mem_wordPrefixes.mpr List.prefix_rfl), hz_not_R⟩

/-- Updated counter bound `d' = max d (max_{z' ≤ z} ce_A(z'))` from Procedure 3, line 17
(`main.tex:1135`). -/
def updateCounterBound {Q α : Type*} [DecidableEq α] (A : DROCA Q α) (d : ℕ) (z : List α) : ℕ :=
  (wordPrefixes z).fold max d A.ce

/-- The updated counter bound dominates both `d` and `A.ce z'` for every prefix `z'` of `z`. -/
theorem le_updateCounterBound {Q α : Type*} [DecidableEq α] (A : DROCA Q α) (d : ℕ)
    (z : List α) :
    d ≤ updateCounterBound A d z ∧
      ∀ z' : List α, z' <+: z → A.ce z' ≤ updateCounterBound A d z := by
  unfold updateCounterBound
  have hfold : ∀ S : Finset (List α),
      d ≤ S.fold max d A.ce ∧ ∀ z' ∈ S, A.ce z' ≤ S.fold max d A.ce := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
        rw [Finset.fold_insert hx]
        refine ⟨le_trans ih.1 (le_max_right _ _), fun z' hz' => ?_⟩
        rcases Finset.mem_insert.mp hz' with rfl | hz's
        · exact le_max_left _ _
        · exact le_trans (ih.2 z' hz's) (le_max_right _ _)
  exact ⟨(hfold (wordPrefixes z)).1, fun z' hz' =>
    (hfold (wordPrefixes z)).2 z' (mem_wordPrefixes.mpr hz')⟩

/-- State of the outer loop of Procedure 3 (`OCA-L*`, `main.tex:1112-1138`), holding the
current row set `R`, column set `C`, and counter bound `d`. -/
structure ActiveLearnerState (α : Type*) where
  /-- Current prefix-closed row set `R`. -/
  rows : Finset (List α)
  /-- Current suffix-closed column set `C`. -/
  cols : Finset (List α)
  /-- Nonemptiness of `R`. -/
  rows_nonempty : rows.Nonempty
  /-- Nonemptiness of `C`. -/
  cols_nonempty : cols.Nonempty
  /-- Prefix-closedness of `R`. -/
  rows_prefix_closed : IsPrefixClosed rows
  /-- Suffix-closedness of `C`. -/
  cols_suffix_closed : IsSuffixClosed cols
  /-- Current counter bound `d`. -/
  bound : ℕ

/-- Initial state of Procedure 3 (`main.tex:1112`): `R = {ε}`, `C = {ε}`, `d = 0`. -/
def ActiveLearnerState.init (α : Type*) : ActiveLearnerState α where
  rows := {[]}
  cols := {[]}
  rows_nonempty := Finset.singleton_nonempty []
  cols_nonempty := Finset.singleton_nonempty []
  rows_prefix_closed := fun u v hv huv => by
    simp only [Finset.mem_singleton] at hv ⊢
    subst hv
    exact List.prefix_nil.mp huv
  cols_suffix_closed := fun u v hv huv => by
    simp only [Finset.mem_singleton] at hv ⊢
    subst hv
    exact List.suffix_nil.mp huv
  bound := 0

/-- Output of one outer round of Procedure 3 (`OCA-L*`): either termination with a learned
finite-state DROCA `(Q', B)` or continuation with an expanded `ActiveLearnerState`. -/
inductive ActiveRoundResult (α : Type u)
  /-- The teacher replied `yes` to `MSQ_A(B)`, returning the learned finite-state DROCA. -/
  | learned (Q' : Type u) (_ : Fintype Q') (B : DROCA Q' α)
  /-- The teacher returned a counterexample `z`, updating `(R, C, d)`. -/
  | continueWith (st : ActiveLearnerState α)

/-- Execute one outer round of Procedure 3 (`alg:activeLearn`, lines 4–17, `main.tex:1116-1136`):
close and make `d`-consistent via `ocaLStar_innerLoop_terminates`, synthesize `B` via `opni`,
and query `MSQ_A(B)`. -/
noncomputable def ocaLStarRound {Q : Type*} {α : Type u} [Finite Q] [Fintype α] [LinearOrder α]
    (A : DROCA Q α) (oracle : MSQOracle A) (st : ActiveLearnerState α) : ActiveRoundResult α := by
  have hex := ocaLStar_innerLoop_terminates A st.bound st.rows st.cols
    st.rows_nonempty st.cols_nonempty st.rows_prefix_closed st.cols_suffix_closed
  let R' := hex.choose
  let C' := hex.choose_spec.choose
  let hR'ne := hex.choose_spec.choose_spec.choose
  let hC'ne := hex.choose_spec.choose_spec.choose_spec.choose
  let hR' := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hC' := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let T := A.obsTable R' C' hR'ne hC'ne hR' hC'
  let B := opni T.toSampleSet A.ce
  exact match oracle.query B with
    | none => .learned (OPNIState T.toSampleSet A.ce) inferInstance B
    | some z =>
        .continueWith
          { rows := R' ∪ wordPrefixes z
            cols := C'
            rows_nonempty := hR'ne.mono Finset.subset_union_left
            cols_nonempty := hC'ne
            rows_prefix_closed := isPrefixClosed_union_wordPrefixes hR' z
            cols_suffix_closed := hC'
            bound := updateCounterBound A st.bound z }

/-- Run up to `fuel` outer rounds of Procedure 3 (`OCA-L*`) from the initial state
`R = {ε}, C = {ε}, d = 0` (`main.tex:1112-1138`). -/
noncomputable def ocaLStarRun {Q : Type*} {α : Type u} [Finite Q] [Fintype α] [LinearOrder α]
    (A : DROCA Q α) (oracle : MSQOracle A) :
    ℕ → ActiveLearnerState α → Option (Σ Q' : Type u, DROCA Q' α)
  | 0, _ => none
  | fuel + 1, st =>
      match ocaLStarRound A oracle st with
      | .learned Q' _ B => some ⟨Q', B⟩
      | .continueWith st' => ocaLStarRun A oracle fuel st'

/-- Partial correctness (soundness) of Procedure 3 (`alg:activeLearn`, `main.tex:1106-1139`):
whenever `OCA-L*` terminates and returns a DROCA `B`, `B` is both language-equivalent and
counter-synchronous to the teacher's target DROCA `A`. -/
theorem ocaLStar_sound {Q : Type*} {α : Type u} [Finite Q] [Fintype α] [LinearOrder α]
    (A : DROCA Q α) (oracle : MSQOracle A) (fuel : ℕ) (st : ActiveLearnerState α)
    {Q' : Type u} {B : DROCA Q' α}
    (hres : ocaLStarRun A oracle fuel st = some ⟨Q', B⟩) :
    A.LanguageEquiv B ∧ A.CounterSynchronous B := by
  induction fuel generalizing st with
  | zero => cases hres
  | succ n ih =>
      unfold ocaLStarRun at hres
      cases hround : ocaLStarRound A oracle st with
      | continueWith st' =>
          rw [hround] at hres
          exact ih st' hres
      | learned Q'' instF B'' =>
          rw [hround] at hres
          injection hres with hpair
          have hround' : ocaLStarRound A oracle st = .learned Q'' instF B'' := hround
          unfold ocaLStarRound at hround'
          dsimp only at hround'
          split at hround'
          · rename_i hquery
            cases hround'
            cases hpair
            exact oracle.spec_none _ hquery
          · cases hround'

/-! ## VOCA Observation Tables (`main.tex:1142-1145`, `obtableVoca`) -/

/-- An observation table for active learning of a VOCA (`main.tex:1142-1145`), omitting `Act`
(since counter actions are fixed by `kind`) and using `Option Bool` (`none` for invalid words
marked `x` in `obtableVoca`). -/
@[ext]
structure VocaObservationTable (α : Type*) where
  /-- Visibly alphabet partition. -/
  kind : α → VisiblyKind
  /-- Nonempty prefix-closed set of row representatives `R`. -/
  rows : Finset (List α)
  /-- Nonempty suffix-closed set of column suffixes `C`. -/
  cols : Finset (List α)
  /-- Nonemptiness of `R`. -/
  rows_nonempty : rows.Nonempty
  /-- Nonemptiness of `C`. -/
  cols_nonempty : cols.Nonempty
  /-- Prefix-closedness of `R`. -/
  rows_prefix_closed : IsPrefixClosed rows
  /-- Suffix-closedness of `C`. -/
  cols_suffix_closed : IsSuffixClosed cols
  /-- Membership answers, returning `none` (`x`) for words without a valid run. -/
  memb : List α → Option Bool

namespace VocaObservationTable

/-- Compatibility of two rows in a VOCA observation table (`main.tex:1144`): same visibly
counter value, and in every column `c ∈ C` either at least one cell is invalid (`none`/`x`) or
both membership entries agree. -/
def RowCompatible {α : Type*} (T : VocaObservationTable α) (r s : List α) : Prop :=
  visiblyCounter T.kind r = visiblyCounter T.kind s ∧
  ∀ c ∈ T.cols,
    T.memb (r ++ c) = none ∨ T.memb (s ++ c) = none ∨ T.memb (r ++ c) = T.memb (s ++ c)

/-- `d`-closedness of a VOCA observation table (`main.tex:1144`): every valid extension
`r a ∈ R · Σ` with counter value `m ≤ d` is row-compatible with some `r' ∈ R`. -/
def IsDClosed {α : Type*} (T : VocaObservationTable α) (d : ℕ) : Prop :=
  ∀ r ∈ T.rows, ∀ a : α, ∀ m : ℕ,
    visiblyCounter T.kind (r ++ [a]) = some m → m ≤ d →
      ∃ r' ∈ T.rows, T.RowCompatible r' (r ++ [a])

/-- `d`-consistency of a VOCA observation table (`main.tex:1144`): for all row-compatible
`r, s ∈ R` with valid counter value `m ≤ d`, every `a ∈ α` yields row-compatible extensions
`r a` and `s a`. -/
def IsDConsistent {α : Type*} (T : VocaObservationTable α) (d : ℕ) : Prop :=
  ∀ r ∈ T.rows, ∀ s ∈ T.rows, ∀ m : ℕ,
    visiblyCounter T.kind r = some m → m ≤ d → T.RowCompatible r s →
      ∀ a : α, T.RowCompatible (r ++ [a]) (s ++ [a])

/-- Characterization of `VocaObservationTable.RowCompatible`. -/
theorem rowCompatible_iff {α : Type*} (T : VocaObservationTable α) (r s : List α) :
    T.RowCompatible r s ↔
      visiblyCounter T.kind r = visiblyCounter T.kind s ∧
      ∀ c ∈ T.cols,
        T.memb (r ++ c) = none ∨ T.memb (s ++ c) = none ∨ T.memb (r ++ c) = T.memb (s ++ c) := by
  rfl

/-- Characterization of `VocaObservationTable.IsDClosed`. -/
theorem isDClosed_iff {α : Type*} (T : VocaObservationTable α) (d : ℕ) :
    T.IsDClosed d ↔
      ∀ r ∈ T.rows, ∀ a : α, ∀ m : ℕ,
        visiblyCounter T.kind (r ++ [a]) = some m → m ≤ d →
          ∃ r' ∈ T.rows, T.RowCompatible r' (r ++ [a]) := by rfl

/-- Characterization of `VocaObservationTable.IsDConsistent`. -/
theorem isDConsistent_iff {α : Type*} (T : VocaObservationTable α) (d : ℕ) :
    T.IsDConsistent d ↔
      ∀ r ∈ T.rows, ∀ s ∈ T.rows, ∀ m : ℕ,
        visiblyCounter T.kind r = some m → m ≤ d → T.RowCompatible r s →
          ∀ a : α, T.RowCompatible (r ++ [a]) (s ++ [a]) := by rfl

end VocaObservationTable

end Papers.arxiv_2509_05762
