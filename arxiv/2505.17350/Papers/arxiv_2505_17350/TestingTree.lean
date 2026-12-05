module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximiliano Cristiá, Alfredo Capozucca,
   Gianfranco Rossi, "{log}: From a Constraint Logic Programming Language to a Formal
   Verification Tool", arXiv:2505.17350, https://arxiv.org/abs/2505.17350. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17350.BirthdayBook

/-!
# Test Template Framework (TTF), Standard Partition, and Birthday Book Testing

This module formalizes the model-based Test Template Framework (TTF) from Section 6 and Appendix B
of Cristiá, Capozucca, and Rossi (`arXiv:2505.17350`, `main.tex:887-1030`, `1073-1120`).

## Main definitions

* `Papers.arxiv_2505_17350.TestingTactic`, `TestingTree`, `TestingTree.IsPartitionTree`,
  `refineLeaf`, `pruneLeaves`, `IsTestSuite`: general testing tactics, testing trees, pruning
  (`prunett`), and test case generation (`gentc`) (`main.tex:892-950`).
* `Papers.arxiv_2505_17350.SPCase`, `spPred`, `standardPartitionTactic`: the 8-case Standard
  Partition (SP) for `S ∪ T`, `S ∩ T`, and `S \ T` from Figure 2 (`main.tex:914-926`).
* `Papers.arxiv_2505_17350.AddBirthdayInput`, `addBirthdayDnf1`, `addBirthdayDnf2`,
  `addBirthdaySp1`, `addBirthdaySp1Ext`: Birthday Book DNF and SP test specifications
  (`main.tex:952-1025`, `1073-1120`).

## Main results

* `isPartitionTree_refineLeaf`, `pruneLeaves_sat`, `pruneLeaves_coverage_iff`,
  `pruneLeaves_partition`, `exists_testSuite_of_pruneLeaves`, `not_exists_testSuite_of_unsat_leaf`:
  soundness and coverage preservation of testing-tree refinement, pruning, and test generation.
* `standardPartition_isPartition`, `standardPartition_all_inhabited`,
  `exists_three_distinct_of_sp8`: exact 8-cell partition theorem for Figure 2, full non-vacuity on
  any type with 3 distinct elements, and necessity of 3 elements for the 8th cell.
* `addBirthdaySp1_unsat_cases`, `addBirthdaySp1_pruned_partition`,
  `addBirthday_section6_test_cases_valid`: exact 6-unsat / 2-sat pruning classification for
  `addBirthday` under SP on `un(Known, {Name}, Known')` and verification of `tc_12`, `tc_14`,
  `tc_2` (`main.tex:981-1023`).
* `addBirthdaySp1Ext_unsat_cases`, `addBirthdaySp1Ext_surviving_sat`,
  `addBirthdaySp1Ext_pruned_nine_partition`, `appendixB_nine_test_cases_valid`: exact 9-leaf
  pruned partition and verification of all 9 concrete test cases from Appendix B
  (`main.tex:1073-1120`).
-/

public section

namespace Papers.arxiv_2505_17350

universe u

section AbstractTTF

variable {Input : Type u}

/-- A testing tactic (`main.tex:894-895`) partitioning an input space `Input` into `k`
pairwise-disjoint, jointly-exhaustive classes. -/
@[ext]
structure TestingTactic (Input : Type u) (k : ℕ) where
  /-- Characteristic predicates of the `k` partition blocks. -/
  block : Fin k → Input → Prop
  /-- Every input belongs to a unique block. -/
  isPartition : ∀ x : Input, ∃! i : Fin k, block i x

/-- A testing tree (`main.tex:931-938`) whose nodes carry characteristic predicates over the
operation's input space. -/
inductive TestingTree (Input : Type u) where
  /-- A leaf test specification with characteristic predicate `pred`. -/
  | leaf (pred : Input → Prop)
  /-- An internal node with characteristic predicate `pred` and child subtrees `children`. -/
  | node (pred : Input → Prop) (children : List (TestingTree Input))

/-- Characteristic predicate at the root of a testing tree (`main.tex:934-935`). -/
def TestingTree.rootPred : TestingTree Input → (Input → Prop)
  | .leaf p => p
  | .node p _ => p

/-- Collect all leaf characteristic predicates of a testing tree (`main.tex:949`). -/
def TestingTree.leaves : TestingTree Input → List (Input → Prop)
  | .leaf p => [p]
  | .node _ cs => cs.attach.flatMap fun ⟨c, _⟩ ↦ c.leaves

/-- A list of predicates `ls` partitions a domain predicate `P` iff every predicate in `ls`
implies `P` and every `x` satisfying `P` satisfies a unique indexed entry of `ls`. -/
def IsPredicatePartition (P : Input → Prop) (ls : List (Input → Prop)) : Prop :=
  (∀ q ∈ ls, ∀ x, q x → P x) ∧
  ∀ x, P x → ∃! i : Fin ls.length, ls[i] x

/-- Well-formed partition testing tree (`main.tex:931-938`): every child's predicate refines its
parent's predicate, and the children of each internal node partition their parent node. -/
inductive TestingTree.IsPartitionTree : TestingTree Input → Prop where
  /-- Any single leaf is a valid partition tree for its own predicate. -/
  | leaf (p : Input → Prop) : IsPartitionTree (.leaf p)
  /-- An internal node whose children are partition trees partitioning the parent predicate. -/
  | node (p : Input → Prop) (cs : List (TestingTree Input))
      (hchild : ∀ c ∈ cs, IsPartitionTree c)
      (hpart : IsPredicatePartition p (cs.map TestingTree.rootPred)) :
      IsPartitionTree (.node p cs)

/-- Refining a leaf specification `p` by a testing tactic `T` (`main.tex:936-938`):
each child has characteristic predicate `p ∧ T.block i`. -/
def refineLeaf {k : ℕ} (p : Input → Prop) (T : TestingTactic Input k) : TestingTree Input :=
  .node p ((List.finRange k).map fun i ↦ .leaf (fun x ↦ p x ∧ T.block i x))

/-- Applying a partitioning testing tactic to a leaf produces a valid `IsPartitionTree` whose
root predicate is `p`. -/
theorem isPartitionTree_refineLeaf {k : ℕ} (p : Input → Prop) (T : TestingTactic Input k) :
    (refineLeaf p T).IsPartitionTree := by
  refine .node p _ ?_ ?_
  · intro c hc
    simp only [List.mem_map, List.mem_finRange, true_and] at hc
    obtain ⟨i, rfl⟩ := hc
    exact .leaf _
  · refine ⟨?_, ?_⟩
    · intro q hq x hqx
      simp only [List.mem_map, List.mem_finRange, true_and] at hq
      obtain ⟨c, ⟨i, rfl⟩, rfl⟩ := hq
      exact hqx.1
    · intro x hpx
      obtain ⟨i, hi, huniq⟩ := T.isPartition x
      refine ⟨⟨i.1, by simp [i.2]⟩, ?_, ?_⟩
      · simpa [TestingTree.rootPred] using And.intro hpx hi
      · intro j hj
        have hj' : p x ∧ T.block ⟨j.1, by simpa using j.2⟩ x := by
          simpa [TestingTree.rootPred] using hj
        have hjeq : (⟨j.1, by simpa using j.2⟩ : Fin k) = i := huniq _ hj'.2
        have hval : j.1 = i.1 := congrArg Fin.val hjeq
        exact Fin.ext hval

/-- Satisfiability of a test specification (`main.tex:943-944`). -/
def IsSatSpec (p : Input → Prop) : Prop :=
  ∃ x : Input, p x

/-- Pruning (`prunett`, `main.tex:944`): filter a list of leaf test specifications to retain
precisely the satisfiable ones. -/
noncomputable def pruneLeaves (ls : List (Input → Prop)) : List (Input → Prop) := by
  classical
  exact ls.filter fun p ↦ decide (IsSatSpec p)

/-- Characterization of membership in `pruneLeaves ls`. -/
theorem mem_pruneLeaves_iff {ls : List (Input → Prop)} {p : Input → Prop} :
    p ∈ pruneLeaves ls ↔ p ∈ ls ∧ IsSatSpec p := by
  classical
  unfold pruneLeaves
  simp

/-- Every surviving leaf after `prunett` is satisfiable (`main.tex:944`). -/
theorem pruneLeaves_sat {ls : List (Input → Prop)} {p : Input → Prop}
    (hp : p ∈ pruneLeaves ls) : IsSatSpec p :=
  (mem_pruneLeaves_iff.mp hp).2

/-- Pruning preserves exact input-space coverage (`main.tex:943-944`): an input satisfies some
surviving leaf iff it satisfied some original leaf. -/
theorem pruneLeaves_coverage_iff (ls : List (Input → Prop)) (x : Input) :
    (∃ p ∈ pruneLeaves ls, p x) ↔ ∃ p ∈ ls, p x := by
  constructor
  · rintro ⟨p, hp, hpx⟩
    exact ⟨p, (mem_pruneLeaves_iff.mp hp).1, hpx⟩
  · rintro ⟨p, hp, hpx⟩
    exact ⟨p, mem_pruneLeaves_iff.mpr ⟨hp, ⟨x, hpx⟩⟩, hpx⟩

private theorem list_filter_unique_index {α : Type*} (ls : List α) (f : α → Bool)
    (P : α → Prop) (hf : ∀ a, P a → f a = true)
    (huniq : ∃! i : Fin ls.length, P ls[i]) :
    ∃! j : Fin (ls.filter f).length, P (ls.filter f)[j] := by
  induction ls with
  | nil =>
    obtain ⟨i, _⟩ := huniq
    exact Fin.elim0 i
  | cons a rest ih =>
    obtain ⟨⟨iv, hiv⟩, hi, honly⟩ := huniq
    suffices ∀ L : List α, L = (a :: rest).filter f → ∃! j : Fin L.length, P L[j] from
      this _ rfl
    intro L hL
    cases hfa : f a
    · have hLeq : L = rest.filter f := by
        simpa [List.filter_cons, hfa] using hL
      subst hLeq
      cases iv with
      | zero =>
        have htrue := hf a hi
        rw [hfa] at htrue
        cases htrue
      | succ m =>
        have hm : m < rest.length := Nat.lt_of_succ_lt_succ hiv
        have hrest : ∃! k : Fin rest.length, P rest[k] := by
          refine ⟨⟨m, hm⟩, hi, fun ⟨kv, hkv⟩ hk ↦ ?_⟩
          have hsucc := honly ⟨kv + 1, Nat.succ_lt_succ hkv⟩ hk
          exact Fin.ext (Nat.succ.inj (congrArg Fin.val hsucc))
        exact ih hrest
    · have hLeq : L = a :: rest.filter f := by
        simpa [List.filter_cons, hfa] using hL
      subst hLeq
      cases iv with
      | zero =>
        refine ⟨⟨0, Nat.succ_pos _⟩, hi, fun ⟨jv, hjv⟩ hj ↦ ?_⟩
        cases jv with
        | zero => rfl
        | succ m =>
          have hm : m < (rest.filter f).length := Nat.lt_of_succ_lt_succ hjv
          have hmem : (rest.filter f)[m] ∈ rest :=
            (List.mem_filter.mp (List.getElem_mem hm)).1
          obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hmem
          have hPk : P (a :: rest)[(⟨k + 1, Nat.succ_lt_succ hk⟩ : Fin (a :: rest).length)] := by
            change P rest[k]
            rw [hkeq]
            exact hj
          have hcontr := honly ⟨k + 1, Nat.succ_lt_succ hk⟩ hPk
          exact False.elim (Nat.succ_ne_zero k (congrArg Fin.val hcontr))
      | succ m =>
        have hm : m < rest.length := Nat.lt_of_succ_lt_succ hiv
        have hPa : ¬ P a := by
          intro hpa
          have h0 := honly ⟨0, Nat.succ_pos _⟩ hpa
          exact Nat.succ_ne_zero m (congrArg Fin.val h0).symm
        have hrest : ∃! k : Fin rest.length, P rest[k] := by
          refine ⟨⟨m, hm⟩, hi, fun ⟨kv, hkv⟩ hk ↦ ?_⟩
          have hsucc := honly ⟨kv + 1, Nat.succ_lt_succ hkv⟩ hk
          exact Fin.ext (Nat.succ.inj (congrArg Fin.val hsucc))
        obtain ⟨⟨jv, hjv⟩, hj, hjonly⟩ := ih hrest
        refine ⟨⟨jv + 1, Nat.succ_lt_succ hjv⟩, hj, fun ⟨j'v, hj'v⟩ hj' ↦ ?_⟩
        cases j'v with
        | zero => exact False.elim (hPa hj')
        | succ n =>
          have hn : n < (rest.filter f).length := Nat.lt_of_succ_lt_succ hj'v
          have hneq := hjonly ⟨n, hn⟩ hj'
          exact Fin.ext (congrArg Nat.succ (congrArg Fin.val hneq))

/-- Pruning a partition of `P` preserves exact partitioning of `P` (no coverage is lost and
disjointness is preserved). -/
theorem pruneLeaves_partition {P : Input → Prop} {ls : List (Input → Prop)}
    (hpart : IsPredicatePartition P ls) :
    IsPredicatePartition P (pruneLeaves ls) := by
  classical
  refine ⟨fun q hq x hqx ↦ hpart.1 q (mem_pruneLeaves_iff.mp hq).1 x hqx, fun x hPx ↦ ?_⟩
  unfold pruneLeaves
  exact list_filter_unique_index ls (fun p ↦ decide (IsSatSpec p)) (fun p ↦ p x)
    (fun p hpx ↦ decide_eq_true ⟨x, hpx⟩) (hpart.2 x hPx)

/-- A test suite covers a list of leaf test specifications iff every leaf has at least one ground
witness in the suite (`gentc`, `main.tex:946-949`). -/
def IsTestSuite (ls : List (Input → Prop)) (suite : List Input) : Prop :=
  ∀ p ∈ ls, ∃ tc ∈ suite, p tc

/-- Completeness of `gentc` after `prunett` (`main.tex:946-949`): every pruned leaf list admits a
finite covering test suite with at most one test case per surviving leaf. -/
theorem exists_testSuite_of_pruneLeaves (ls : List (Input → Prop)) :
    ∃ suite : List Input,
      IsTestSuite (pruneLeaves ls) suite ∧ suite.length ≤ (pruneLeaves ls).length := by
  classical
  have haux : ∀ ms : List (Input → Prop), (∀ p ∈ ms, IsSatSpec p) →
      ∃ suite : List Input, IsTestSuite ms suite ∧ suite.length ≤ ms.length := by
    intro ms
    induction ms with
    | nil =>
      intro _
      exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), le_rfl⟩
    | cons p rest ih =>
      intro hsat
      obtain ⟨tc, htc⟩ := hsat p List.mem_cons_self
      obtain ⟨suite, hsuite, hlen⟩ := ih (fun q hq ↦ hsat q (List.mem_cons_of_mem p hq))
      refine ⟨tc :: suite, ?_, Nat.succ_le_succ hlen⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨tc, List.mem_cons_self, htc⟩
      · obtain ⟨t, ht, hqt⟩ := hsuite q hq'
        exact ⟨t, List.mem_cons_of_mem tc ht, hqt⟩
  exact haux (pruneLeaves ls) (fun _ hp ↦ pruneLeaves_sat hp)

/-- Necessity of `prunett` (`main.tex:943-944`): if any leaf specification is unsatisfiable, no
test suite can cover all leaves. -/
theorem not_exists_testSuite_of_unsat_leaf {ls : List (Input → Prop)} {p : Input → Prop}
    (hp : p ∈ ls) (hunsat : ¬ IsSatSpec p) :
    ¬ ∃ suite : List Input, IsTestSuite ls suite := by
  rintro ⟨suite, hsuite⟩
  obtain ⟨tc, _, hptc⟩ := hsuite p hp
  exact hunsat ⟨tc, hptc⟩

private theorem isPredicatePartition_append {P : Input → Prop}
    {l₁ l₂ : List (Input → Prop)}
    (h₁ : ∀ q ∈ l₁, ∀ x, q x → P x)
    (h₂ : ∀ q ∈ l₂, ∀ x, q x → P x)
    (huniq : ∀ x, P x →
      (∃! i : Fin l₁.length, l₁[i] x) ∧ (∀ q ∈ l₂, ¬ q x) ∨
      (∀ q ∈ l₁, ¬ q x) ∧ (∃! j : Fin l₂.length, l₂[j] x)) :
    IsPredicatePartition P (l₁ ++ l₂) := by
  refine ⟨fun q hq x hqx ↦ ?_, fun x hPx ↦ ?_⟩
  · rcases List.mem_append.mp hq with hq₁ | hq₂
    · exact h₁ q hq₁ x hqx
    · exact h₂ q hq₂ x hqx
  · rcases huniq x hPx with ⟨⟨i, hi, honly⟩, hnone₂⟩ | ⟨hnone₁, ⟨j, hj, honly⟩⟩
    · refine ⟨⟨i.1, by simp [Nat.lt_add_right _ i.2]⟩, ?_, ?_⟩
      · simpa [List.getElem_append_left i.2] using hi
      · intro k hk
        by_cases hkl : k.1 < l₁.length
        · have hk' : l₁[k.1] x := by
            simpa [List.getElem_append_left hkl] using hk
          have heq := honly ⟨k.1, hkl⟩ hk'
          have hval : k.1 = i.1 := congrArg Fin.val heq
          exact Fin.ext hval
        · have hkge : l₁.length ≤ k.1 := Nat.le_of_not_lt hkl
          have hk₂ : k.1 - l₁.length < l₂.length := by
            have := k.2
            simp only [List.length_append] at this
            omega
          have hq : l₂[k.1 - l₁.length] x := by
            simpa [List.getElem_append_right hkge] using hk
          exact False.elim (hnone₂ _ (List.getElem_mem hk₂) hq)
    · refine ⟨⟨l₁.length + j.1, by simp [j.2]⟩, ?_, ?_⟩
      · have hge : l₁.length ≤ l₁.length + j.1 := Nat.le_add_right _ _
        change (l₁ ++ l₂)[l₁.length + j.1] x
        rw [List.getElem_append_right hge]
        have hstep : ∀ (m : ℕ) (hm : m < l₂.length), m = j.1 → l₂[m] x := by
          rintro _ _ rfl
          exact hj
        exact hstep _ _ (Nat.add_sub_cancel_left l₁.length j.1)
      · intro k hk
        by_cases hkl : k.1 < l₁.length
        · have hq : l₁[k.1] x := by
            simpa [List.getElem_append_left hkl] using hk
          exact False.elim (hnone₁ _ (List.getElem_mem hkl) hq)
        · have hkge : l₁.length ≤ k.1 := Nat.le_of_not_lt hkl
          have hk₂ : k.1 - l₁.length < l₂.length := by
            have := k.2
            simp only [List.length_append] at this
            omega
          have hk' : l₂[k.1 - l₁.length] x := by
            simpa [List.getElem_append_right hkge] using hk
          have heq := honly ⟨k.1 - l₁.length, hk₂⟩ hk'
          have hval : k.1 - l₁.length = j.1 := congrArg Fin.val heq
          exact Fin.ext (show k.1 = l₁.length + j.1 by omega)

private theorem leaves_node_eq (p : Input → Prop) (cs : List (TestingTree Input)) :
    (TestingTree.node p cs).leaves = cs.flatMap TestingTree.leaves := by
  unfold TestingTree.leaves
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    exact congrArg (c.leaves ++ ·) ih

private theorem isPredicatePartition_flatMap_leaves {P : Input → Prop}
    (cs : List (TestingTree Input))
    (hchild : ∀ c ∈ cs, IsPredicatePartition c.rootPred c.leaves)
    (hpart : IsPredicatePartition P (cs.map TestingTree.rootPred)) :
    IsPredicatePartition P (cs.flatMap TestingTree.leaves) := by
  induction cs generalizing P with
  | nil =>
    refine ⟨fun _ h ↦ False.elim (List.not_mem_nil h), fun x hPx ↦ ?_⟩
    obtain ⟨i, _⟩ := hpart.2 x hPx
    exact Fin.elim0 i
  | cons c rest ih =>
    simp only [List.flatMap_cons]
    have hc_part := hchild c List.mem_cons_self
    have hrest_child : ∀ d ∈ rest, IsPredicatePartition d.rootPred d.leaves :=
      fun d hd ↦ hchild d (List.mem_cons_of_mem c hd)
    let Q : Input → Prop := fun x ↦ P x ∧ ¬ c.rootPred x
    have hrest_root_part : IsPredicatePartition Q (rest.map TestingTree.rootPred) := by
      refine ⟨fun q hq x hqx ↦ ?_, fun x ⟨hPx, hnc⟩ ↦ ?_⟩
      · have hq_all : q ∈ (c :: rest).map TestingTree.rootPred :=
          List.mem_cons_of_mem c.rootPred hq
        refine ⟨hpart.1 q hq_all x hqx, fun hcx ↦ ?_⟩
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hq
        obtain ⟨i, _, honly⟩ := hpart.2 x (hpart.1 q hq_all x hqx)
        have h0 : (⟨0, Nat.succ_pos _⟩ : Fin ((c :: rest).map TestingTree.rootPred).length) = i :=
          honly ⟨0, Nat.succ_pos _⟩ hcx
        have hk1 : (⟨k + 1, Nat.succ_lt_succ hk⟩ :
            Fin ((c :: rest).map TestingTree.rootPred).length) = i := by
          apply honly ⟨k + 1, Nat.succ_lt_succ hk⟩
          change (rest.map TestingTree.rootPred)[k] x
          rw [hkeq]
          exact hqx
        exact Nat.succ_ne_zero k (congrArg Fin.val (hk1.trans h0.symm))
      · obtain ⟨⟨iv, hiv⟩, hi, honly⟩ := hpart.2 x hPx
        cases iv with
        | zero => exact False.elim (hnc hi)
        | succ m =>
          have hm : m < (rest.map TestingTree.rootPred).length := Nat.lt_of_succ_lt_succ hiv
          refine ⟨⟨m, hm⟩, hi, fun ⟨jv, hjv⟩ hj ↦ ?_⟩
          have hsucc := honly ⟨jv + 1, Nat.succ_lt_succ hjv⟩ hj
          exact Fin.ext (Nat.succ.inj (congrArg Fin.val hsucc))
    have hrest_leaves := ih hrest_child hrest_root_part
    refine isPredicatePartition_append
      (fun q hq x hqx ↦ hpart.1 c.rootPred List.mem_cons_self x (hc_part.1 q hq x hqx))
      (fun q hq x hqx ↦ (hrest_leaves.1 q hq x hqx).1)
      (fun x hPx ↦ ?_)
    by_cases hcx : c.rootPred x
    · refine Or.inl ⟨hc_part.2 x hcx, fun q hq hqx ↦ (hrest_leaves.1 q hq x hqx).2 hcx⟩
    · refine Or.inr ⟨fun q hq hqx ↦ hcx (hc_part.1 q hq x hqx), hrest_leaves.2 x ⟨hPx, hcx⟩⟩

/-- End-to-end partition soundness for arbitrary-depth testing trees (`main.tex:931-949`):
the leaves of any `IsPartitionTree` form an exact partition of its root characteristic predicate. -/
theorem TestingTree.IsPartitionTree.leaves_partition {t : TestingTree Input}
    (ht : t.IsPartitionTree) : IsPredicatePartition t.rootPred t.leaves := by
  induction ht with
  | leaf p =>
    have hlf : (TestingTree.leaf p).leaves = [p] := by
      unfold TestingTree.leaves
      rfl
    rw [hlf]
    refine ⟨fun q hq x hqx ↦ ?_, fun x hpx ↦ ?_⟩
    · simp only [List.mem_singleton] at hq
      exact hq ▸ hqx
    · refine ⟨⟨0, Nat.succ_pos 0⟩, hpx, fun ⟨j, hj⟩ _ ↦ ?_⟩
      exact Fin.ext (Nat.lt_one_iff.mp hj)
  | node p cs _ hpart ih =>
    rw [leaves_node_eq]
    exact isPredicatePartition_flatMap_leaves cs ih hpart

/-- Complete Section 6.1 TTF soundness (`main.tex:931-950`): for any partition testing tree `t`,
its pruned leaves still partition `t.rootPred` and admit a finite covering test suite. -/
theorem TestingTree.IsPartitionTree.pruned_and_testSuite {t : TestingTree Input}
    (ht : t.IsPartitionTree) :
    IsPredicatePartition t.rootPred (pruneLeaves t.leaves) ∧
    ∃ suite : List Input,
      IsTestSuite (pruneLeaves t.leaves) suite ∧ suite.length ≤ (pruneLeaves t.leaves).length :=
  ⟨pruneLeaves_partition ht.leaves_partition, exists_testSuite_of_pruneLeaves t.leaves⟩

end AbstractTTF

section StandardPartition

/-! ### Standard Partition (SP) for `S ∪ T`, `S ∩ T`, and `S \ T` (Figure 2, `main.tex:914-926`) -/

/-- The eight cells of the Standard Partition (Figure 2, `main.tex:914-926`), ordered
left-column top-to-bottom (`sp1`–`sp4`) then right-column top-to-bottom (`sp5`–`sp8`), matching
the paper's `sp_11`–`sp_18` numbering (`main.tex:987-1009`). -/
inductive SPCase where
  /-- Cell 1: `S = ∅ ∧ T = ∅`. -/
  | sp1
  /-- Cell 2: `S = ∅ ∧ T ≠ ∅`. -/
  | sp2
  /-- Cell 3: `S ≠ ∅ ∧ T = ∅`. -/
  | sp3
  /-- Cell 4: `S ≠ ∅ ∧ T ≠ ∅ ∧ S ∩ T = ∅`. -/
  | sp4
  /-- Cell 5: `S ≠ ∅ ∧ T ≠ ∅ ∧ S ⊂ T`. -/
  | sp5
  /-- Cell 6: `S ≠ ∅ ∧ T ≠ ∅ ∧ T ⊂ S`. -/
  | sp6
  /-- Cell 7: `S ≠ ∅ ∧ T ≠ ∅ ∧ T = S`. -/
  | sp7
  /-- Cell 8: `S ≠ ∅ ∧ T ≠ ∅ ∧ S ∩ T ≠ ∅ ∧ ¬ S ⊆ T ∧ ¬ T ⊆ S ∧ S ≠ T`. -/
  | sp8
  deriving DecidableEq

/-- Exact characteristic predicate of each Figure 2 Standard Partition cell (`main.tex:914-926`). -/
def spPred {α : Type u} : SPCase → Set α → Set α → Prop
  | .sp1, S, T => S = ∅ ∧ T = ∅
  | .sp2, S, T => S = ∅ ∧ T ≠ ∅
  | .sp3, S, T => S ≠ ∅ ∧ T = ∅
  | .sp4, S, T => S ≠ ∅ ∧ T ≠ ∅ ∧ S ∩ T = ∅
  | .sp5, S, T => S ≠ ∅ ∧ T ≠ ∅ ∧ S ⊂ T
  | .sp6, S, T => S ≠ ∅ ∧ T ≠ ∅ ∧ T ⊂ S
  | .sp7, S, T => S ≠ ∅ ∧ T ≠ ∅ ∧ T = S
  | .sp8, S, T => S ≠ ∅ ∧ T ≠ ∅ ∧ S ∩ T ≠ ∅ ∧ ¬ S ⊆ T ∧ ¬ T ⊆ S ∧ S ≠ T

/-- Encoding `Fin 8` as `SPCase` (matching `sp_11`..`sp_18`). -/
def spCaseOfFin : Fin 8 → SPCase
  | ⟨0, _⟩ => .sp1
  | ⟨1, _⟩ => .sp2
  | ⟨2, _⟩ => .sp3
  | ⟨3, _⟩ => .sp4
  | ⟨4, _⟩ => .sp5
  | ⟨5, _⟩ => .sp6
  | ⟨6, _⟩ => .sp7
  | ⟨7, _⟩ => .sp8

/-- Encoding `SPCase` as `Fin 8`. -/
def spCaseToFin : SPCase → Fin 8
  | .sp1 => ⟨0, by omega⟩
  | .sp2 => ⟨1, by omega⟩
  | .sp3 => ⟨2, by omega⟩
  | .sp4 => ⟨3, by omega⟩
  | .sp5 => ⟨4, by omega⟩
  | .sp6 => ⟨5, by omega⟩
  | .sp7 => ⟨6, by omega⟩
  | .sp8 => ⟨7, by omega⟩

/-- `spCaseOfFin` and `spCaseToFin` are inverses. -/
theorem spCaseOfFin_spCaseToFin (c : SPCase) : spCaseOfFin (spCaseToFin c) = c := by
  cases c <;> rfl

/-- `spCaseToFin` and `spCaseOfFin` are inverses. -/
theorem spCaseToFin_spCaseOfFin (i : Fin 8) : spCaseToFin (spCaseOfFin i) = i := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

/-- Main Standard Partition Theorem (Figure 2, `main.tex:914-926`): for every type `α` and every
pair of sets `S, T : Set α`, the eight Standard Partition conditions form an exact partition
(pairwise disjoint and jointly exhaustive). -/
theorem standardPartition_isPartition {α : Type u} (S T : Set α) :
    ∃! c : SPCase, spPred c S T := by
  by_cases hS : S = ∅
  · by_cases hT : T = ∅
    · refine ⟨.sp1, ⟨hS, hT⟩, fun c hc ↦ ?_⟩
      cases c <;> simp only [spPred] at hc
      · rfl
      · exact False.elim (hc.2 hT)
      · exact False.elim (hc.1 hS)
      · exact False.elim (hc.1 hS)
      · exact False.elim (hc.1 hS)
      · exact False.elim (hc.1 hS)
      · exact False.elim (hc.1 hS)
      · exact False.elim (hc.1 hS)
    · refine ⟨.sp2, ⟨hS, hT⟩, fun c hc ↦ ?_⟩
      cases c <;> simp only [spPred] at hc
      · exact False.elim (hT hc.2)
      · rfl
      · exact False.elim (hc.1 hS)
      · exact False.elim (hc.1 hS)
      · exact False.elim (hc.1 hS)
      · exact False.elim (hc.1 hS)
      · exact False.elim (hc.1 hS)
      · exact False.elim (hc.1 hS)
  · by_cases hT : T = ∅
    · refine ⟨.sp3, ⟨hS, hT⟩, fun c hc ↦ ?_⟩
      cases c <;> simp only [spPred] at hc
      · exact False.elim (hS hc.1)
      · exact False.elim (hS hc.1)
      · rfl
      · exact False.elim (hc.2.1 hT)
      · exact False.elim (hc.2.1 hT)
      · exact False.elim (hc.2.1 hT)
      · exact False.elim (hc.2.1 hT)
      · exact False.elim (hc.2.1 hT)
    · by_cases hST : S ⊆ T
      · by_cases hTS : T ⊆ S
        · have heq : T = S := Set.Subset.antisymm hTS hST
          refine ⟨.sp7, ⟨hS, hT, heq⟩, fun c hc ↦ ?_⟩
          cases c <;> simp only [spPred] at hc
          · exact False.elim (hS hc.1)
          · exact False.elim (hS hc.1)
          · exact False.elim (hT hc.2)
          · rw [heq, Set.inter_self] at hc
            exact False.elim (hS hc.2.2)
          · exact False.elim (hc.2.2.2 hTS)
          · exact False.elim (hc.2.2.2 hST)
          · rfl
          · exact False.elim (hc.2.2.2.1 hST)
        · have hss : S ⊂ T := ⟨hST, hTS⟩
          refine ⟨.sp5, ⟨hS, hT, hss⟩, fun c hc ↦ ?_⟩
          cases c <;> simp only [spPred] at hc
          · exact False.elim (hS hc.1)
          · exact False.elim (hS hc.1)
          · exact False.elim (hT hc.2)
          · rw [Set.inter_eq_left.mpr hST] at hc
            exact False.elim (hS hc.2.2)
          · rfl
          · exact False.elim (hTS hc.2.2.1)
          · exact False.elim (hTS (le_of_eq hc.2.2))
          · exact False.elim (hc.2.2.2.1 hST)
      · by_cases hTS : T ⊆ S
        · have hss : T ⊂ S := ⟨hTS, hST⟩
          refine ⟨.sp6, ⟨hS, hT, hss⟩, fun c hc ↦ ?_⟩
          cases c <;> simp only [spPred] at hc
          · exact False.elim (hS hc.1)
          · exact False.elim (hS hc.1)
          · exact False.elim (hT hc.2)
          · rw [Set.inter_eq_right.mpr hTS] at hc
            exact False.elim (hT hc.2.2)
          · exact False.elim (hST hc.2.2.1)
          · rfl
          · exact False.elim (hST (le_of_eq hc.2.2.symm))
          · exact False.elim (hc.2.2.2.2.1 hTS)
        · by_cases hinter : S ∩ T = ∅
          · refine ⟨.sp4, ⟨hS, hT, hinter⟩, fun c hc ↦ ?_⟩
            cases c <;> simp only [spPred] at hc
            · exact False.elim (hS hc.1)
            · exact False.elim (hS hc.1)
            · exact False.elim (hT hc.2)
            · rfl
            · exact False.elim (hST hc.2.2.1)
            · exact False.elim (hTS hc.2.2.1)
            · exact False.elim (hST (le_of_eq hc.2.2.symm))
            · exact False.elim (hc.2.2.1 hinter)
          · have hne : S ≠ T := fun h ↦ hST (le_of_eq h)
            refine ⟨.sp8, ⟨hS, hT, hinter, hST, hTS, hne⟩, fun c hc ↦ ?_⟩
            cases c <;> simp only [spPred] at hc
            · exact False.elim (hS hc.1)
            · exact False.elim (hS hc.1)
            · exact False.elim (hT hc.2)
            · exact False.elim (hinter hc.2.2)
            · exact False.elim (hST hc.2.2.1)
            · exact False.elim (hTS hc.2.2.1)
            · exact False.elim (hST (le_of_eq hc.2.2.symm))
            · rfl

/-- The Figure 2 Standard Partition packaged as an 8-block `TestingTactic` on `Set α × Set α`. -/
def standardPartitionTactic (α : Type u) : TestingTactic (Set α × Set α) 8 where
  block i p := spPred (spCaseOfFin i) p.1 p.2
  isPartition p := by
    obtain ⟨c, hc, huniq⟩ := standardPartition_isPartition p.1 p.2
    refine ⟨spCaseToFin c, ?_, ?_⟩
    · dsimp only
      rw [spCaseOfFin_spCaseToFin]
      exact hc
    · intro j hj
      have heq : spCaseOfFin j = c := huniq (spCaseOfFin j) hj
      rw [← spCaseToFin_spCaseOfFin j, heq]

/-- Non-vacuity and sharpness of Figure 2: on any type `α` with three pairwise distinct elements
`a, b, c`, every one of the eight Standard Partition cells is inhabited. -/
theorem standardPartition_all_inhabited {α : Type u} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (k : SPCase) :
    ∃ S T : Set α, spPred k S T := by
  cases k with
  | sp1 => exact ⟨∅, ∅, rfl, rfl⟩
  | sp2 => exact ⟨∅, {a}, rfl, Set.singleton_ne_empty a⟩
  | sp3 => exact ⟨{a}, ∅, Set.singleton_ne_empty a, rfl⟩
  | sp4 =>
    refine ⟨{a}, {b}, Set.singleton_ne_empty a, Set.singleton_ne_empty b, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, h⟩
    exact hab h
  | sp5 =>
    refine ⟨{a}, {a, b}, Set.singleton_ne_empty a, (Set.insert_nonempty a {b}).ne_empty, ?_, ?_⟩
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact Set.mem_insert a {b}
    · intro hsub
      have hb : b ∈ ({a} : Set α) := hsub (Set.mem_insert_of_mem a (Set.mem_singleton b))
      exact hab (Set.mem_singleton_iff.mp hb).symm
  | sp6 =>
    refine ⟨{a, b}, {a}, (Set.insert_nonempty a {b}).ne_empty, Set.singleton_ne_empty a, ?_, ?_⟩
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact Set.mem_insert a {b}
    · intro hsub
      have hb : b ∈ ({a} : Set α) := hsub (Set.mem_insert_of_mem a (Set.mem_singleton b))
      exact hab (Set.mem_singleton_iff.mp hb).symm
  | sp7 => exact ⟨{a}, {a}, Set.singleton_ne_empty a, Set.singleton_ne_empty a, rfl⟩
  | sp8 =>
    refine ⟨{a, c}, {b, c}, (Set.insert_nonempty a {c}).ne_empty,
      (Set.insert_nonempty b {c}).ne_empty, ?_, ?_, ?_, ?_⟩
    · intro h
      have hc : c ∈ (∅ : Set α) := by
        rw [← h]
        exact ⟨Set.mem_insert_of_mem a (Set.mem_singleton c),
          Set.mem_insert_of_mem b (Set.mem_singleton c)⟩
      exact hc
    · intro hsub
      have ha : a ∈ ({b, c} : Set α) := hsub (Set.mem_insert a {c})
      rcases ha with rfl | h
      · exact hab rfl
      · exact hac (Set.mem_singleton_iff.mp h)
    · intro hsub
      have hb : b ∈ ({a, c} : Set α) := hsub (Set.mem_insert b {c})
      rcases hb with rfl | h
      · exact hab rfl
      · exact hbc (Set.mem_singleton_iff.mp h)
    · intro heq
      have ha : a ∈ ({b, c} : Set α) := heq ▸ Set.mem_insert a {c}
      rcases ha with rfl | h
      · exact hab rfl
      · exact hac (Set.mem_singleton_iff.mp h)

/-- Sharpness of the 3-element condition for cell `sp8`: whenever `spPred .sp8 S T` holds, the
ambient type `α` contains at least three pairwise distinct elements (one in `S \ T`, one in
`T \ S`, and one in `S ∩ T`). -/
theorem exists_three_distinct_of_sp8 {α : Type u} {S T : Set α} (h : spPred .sp8 S T) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨_, _, hinter, hST, hTS, _⟩ := h
  obtain ⟨a, haS, haT⟩ := Set.not_subset.mp hST
  obtain ⟨b, hbT, hbS⟩ := Set.not_subset.mp hTS
  obtain ⟨c, hcS, hcT⟩ := Set.nonempty_iff_ne_empty.mpr hinter
  refine ⟨a, b, c, ?_, ?_, ?_⟩
  · rintro rfl; exact haT hbT
  · rintro rfl; exact haT hcT
  · rintro rfl; exact hbS hcS

end StandardPartition

section BirthdayBookTTF

/-! ### Applying the TTF to `addBirthday` (§6.2 & Appendix B, `main.tex:952-1025`, `1073-1120`) -/

variable {Name Date : Type u}

/-- Input space of `addBirthday` (`main.tex:896`, `960-975`): input parameters `(Name, Date)` and
before-state variables `(Known, Birthday)`. -/
@[ext]
structure AddBirthdayInput (Name Date : Type u) where
  /-- Input person's name (`Name`). -/
  name : Name
  /-- Input birth date (`Date`). -/
  date : Date
  /-- Before-state `Known` set. -/
  known : Set Name
  /-- Before-state `Birthday` relation. -/
  birthday : SetRel Name Date

/-- First DNF test specification `addBirthday_dnf_1`: `Name ∉ Known` (`main.tex:973`). -/
def addBirthdayDnf1 (inp : AddBirthdayInput Name Date) : Prop :=
  inp.name ∉ inp.known

/-- Second DNF test specification `addBirthday_dnf_2`: `Name ∈ Known` (`main.tex:974`). -/
def addBirthdayDnf2 (inp : AddBirthdayInput Name Date) : Prop :=
  inp.name ∈ inp.known

/-- The DNF testing tactic for `addBirthday` (`applydnf(addBirthday(Name, Date))`,
`main.tex:960-975`). -/
def addBirthdayDnfTactic (Name Date : Type u) :
    TestingTactic (AddBirthdayInput Name Date) 2 where
  block
    | ⟨0, _⟩ => addBirthdayDnf1
    | ⟨1, _⟩ => addBirthdayDnf2
  isPartition inp := by
    by_cases h : inp.name ∈ inp.known
    · refine ⟨⟨1, by omega⟩, h, fun j hj ↦ ?_⟩
      match j with
      | ⟨0, _⟩ => exact False.elim (hj h)
      | ⟨1, _⟩ => rfl
    · refine ⟨⟨0, by omega⟩, h, fun j hj ↦ ?_⟩
      match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => exact False.elim (h hj)

/-- DNF specifications match the exact preconditions of `addBirthdayOk` and `nameAlreadyExists`
(`main.tex:904`, `973-975`). -/
theorem addBirthday_dnf_iff_branches (inp : AddBirthdayInput Name Date) :
    (addBirthdayDnf1 inp ↔
      ∃ s', addBirthdayOk ⟨inp.known, inp.birthday⟩ inp.name inp.date s') ∧
    (addBirthdayDnf2 inp ↔
      ∃ s', nameAlreadyExists ⟨inp.known, inp.birthday⟩ inp.name s') := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro hnot
      exact ⟨⟨inp.known ∪ {inp.name}, inp.birthday ∪ {(inp.name, inp.date)}⟩,
        (addBirthdayOk_iff ..).mpr ⟨hnot, rfl, rfl⟩⟩
    · rintro ⟨s', hs'⟩
      exact ((addBirthdayOk_iff ..).mp hs').1
  · constructor
    · intro hmem
      exact ⟨⟨inp.known, inp.birthday⟩, (nameAlreadyExists_iff ..).mpr ⟨hmem, rfl, rfl⟩⟩
    · rintro ⟨s', hs'⟩
      exact ((nameAlreadyExists_iff ..).mp hs').1

/-- Test specifications `addBirthday_sp_11`..`addBirthday_sp_18` obtained by applying SP on
`un(Known, {Name}, Known')` to `addBirthday_dnf_1` (`main.tex:981-1002`). -/
def addBirthdaySp1 (c : SPCase) (inp : AddBirthdayInput Name Date) : Prop :=
  addBirthdayDnf1 inp ∧ spPred c inp.known {inp.name}

/-- Exact pruning of `addBirthday_sp_11`..`addBirthday_sp_18` (`prunett`, `main.tex:1004-1011`):
the six cells `sp1, sp3, sp5, sp6, sp7, sp8` are unsatisfiable for every `Name` and `Date`. -/
theorem addBirthdaySp1_unsat_cases (c : SPCase)
    (hc : c = .sp1 ∨ c = .sp3 ∨ c = .sp5 ∨ c = .sp6 ∨ c = .sp7 ∨ c = .sp8) :
    ¬ IsSatSpec (addBirthdaySp1 (Name := Name) (Date := Date) c) := by
  rintro ⟨inp, hnot, hsp⟩
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Set.singleton_ne_empty inp.name hsp.2
  · exact Set.singleton_ne_empty inp.name hsp.2
  · obtain ⟨hKne, _, hsub, hnsub⟩ := hsp
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hKne
    have hxeq : x = inp.name := Set.mem_singleton_iff.mp (hsub hx)
    exact hnot (hxeq ▸ hx)
  · exact hnot (hsp.2.2.1 (Set.mem_singleton inp.name))
  · exact hnot (hsp.2.2 ▸ Set.mem_singleton inp.name)
  · obtain ⟨x, hxK, hxN⟩ := Set.nonempty_iff_ne_empty.mpr hsp.2.2.1
    exact hnot (Set.mem_singleton_iff.mp hxN ▸ hxK)

/-- Simplified characterization of the two surviving leaves `addBirthday_sp_12` and
`addBirthday_sp_14` (`main.tex:1006-1010`). -/
theorem addBirthdaySp1_surviving_iff (inp : AddBirthdayInput Name Date) :
    (addBirthdaySp1 .sp2 inp ↔ inp.known = ∅) ∧
    (addBirthdaySp1 .sp4 inp ↔ inp.name ∉ inp.known ∧ inp.known.Nonempty) := by
  refine ⟨?_, ?_⟩
  · constructor
    · exact fun h ↦ h.2.1
    · intro hk
      refine ⟨?_, hk, Set.singleton_ne_empty inp.name⟩
      change inp.name ∉ inp.known
      rw [hk]
      exact Set.notMem_empty inp.name
  · constructor
    · rintro ⟨hnot, hne, _, _⟩
      exact ⟨hnot, Set.nonempty_iff_ne_empty.mpr hne⟩
    · rintro ⟨hnot, hne⟩
      refine ⟨hnot, Set.nonempty_iff_ne_empty.mp hne, Set.singleton_ne_empty inp.name, ?_⟩
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxK, rfl⟩
      exact hnot hxK

/-- The pruned Section 6.2 testing tree `{addBirthday_sp_12, addBirthday_sp_14, addBirthday_dnf_2}`
is an exact 3-way partition of the `addBirthday` input space (`main.tex:1004-1011`). -/
theorem addBirthdaySp1_pruned_partition (inp : AddBirthdayInput Name Date) :
    (addBirthdaySp1 .sp2 inp ∨ addBirthdaySp1 .sp4 inp ∨ addBirthdayDnf2 inp) ∧
    ¬ (addBirthdaySp1 .sp2 inp ∧ addBirthdaySp1 .sp4 inp) ∧
    ¬ (addBirthdaySp1 .sp2 inp ∧ addBirthdayDnf2 inp) ∧
    ¬ (addBirthdaySp1 .sp4 inp ∧ addBirthdayDnf2 inp) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hmem : inp.name ∈ inp.known
    · exact Or.inr (Or.inr hmem)
    · by_cases hk : inp.known = ∅
      · exact Or.inl ((addBirthdaySp1_surviving_iff inp).1.mpr hk)
      · exact Or.inr (Or.inl ((addBirthdaySp1_surviving_iff inp).2.mpr
          ⟨hmem, Set.nonempty_iff_ne_empty.mpr hk⟩))
  · rintro ⟨h2, h4⟩
    exact h4.2.1 h2.2.1
  · rintro ⟨h2, hd2⟩
    exact h2.1 hd2
  · rintro ⟨h4, hd2⟩
    exact h4.1 hd2

/-- Verification of the three generated Section 6.2 test cases (`addBirthday_tc_12`,
`addBirthday_tc_14`, `addBirthday_tc_2`, `main.tex:1017-1023`): for any distinct `n0 ≠ n1`,
arbitrary `d : Date`, and arbitrary `B : SetRel Name Date` (since `Birthday` is unconstrained at
this stage, `main.tex:1024`), each test case satisfies its corresponding surviving leaf. -/
theorem addBirthday_section6_test_cases_valid {n0 n1 : Name} (hne : n0 ≠ n1)
    (d : Date) (B : SetRel Name Date) :
    addBirthdaySp1 .sp2 ⟨n0, d, ∅, B⟩ ∧
    addBirthdaySp1 .sp4 ⟨n0, d, {n1}, B⟩ ∧
    addBirthdayDnf2 ⟨n0, d, {n0}, B⟩ := by
  refine ⟨(addBirthdaySp1_surviving_iff _).1.mpr rfl,
    (addBirthdaySp1_surviving_iff _).2.mpr ⟨?_, Set.singleton_nonempty n1⟩,
    Set.mem_singleton n0⟩
  intro h
  exact hne (Set.mem_singleton_iff.mp h)

/-- Extended test specifications from Appendix B (`main.tex:1076-1081`): applying SP on
`un(Birthday, {(Name, Date)}, Birthday')` to `addBirthdaySp1 c₁`. -/
def addBirthdaySp1Ext (c₁ c₂ : SPCase) (inp : AddBirthdayInput Name Date) : Prop :=
  addBirthdaySp1 c₁ inp ∧ spPred c₂ inp.birthday {(inp.name, inp.date)}

/-- Exact pruning of Appendix B (`main.tex:1076-1081`): for every `c₁`, the four second-level
cells `sp1, sp3, sp5, sp8` are unsatisfiable because `{(Name, Date)}` is a singleton set. -/
theorem addBirthdaySp1Ext_unsat_cases (c₁ c₂ : SPCase)
    (hc₂ : c₂ = .sp1 ∨ c₂ = .sp3 ∨ c₂ = .sp5 ∨ c₂ = .sp8) :
    ¬ IsSatSpec (addBirthdaySp1Ext (Name := Name) (Date := Date) c₁ c₂) := by
  rintro ⟨inp, _, hsp⟩
  rcases hc₂ with rfl | rfl | rfl | rfl
  · exact Set.singleton_ne_empty (inp.name, inp.date) hsp.2
  · exact Set.singleton_ne_empty (inp.name, inp.date) hsp.2
  · obtain ⟨hBne, _, hsub, hnsub⟩ := hsp
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hBne
    have hpeq : p = (inp.name, inp.date) := Set.mem_singleton_iff.mp (hsub hp)
    exact hnsub (fun q hq ↦ Set.mem_singleton_iff.mp hq ▸ hpeq ▸ hp)
  · obtain ⟨_, _, hinter, _, hnsub, _⟩ := hsp
    obtain ⟨p, hpB, hpS⟩ := Set.nonempty_iff_ne_empty.mpr hinter
    have hpeq : p = (inp.name, inp.date) := Set.mem_singleton_iff.mp hpS
    exact hnsub (fun q hq ↦ Set.mem_singleton_iff.mp hq ▸ hpeq ▸ hpB)

/-- Exact surviving-leaf satisfiability in Appendix B (`main.tex:1084-1120`): under
`[Nontrivial Name] [Nonempty Date]`, all eight pairs `(c₁, c₂)` with `c₁ ∈ {sp2, sp4}` and
`c₂ ∈ {sp2, sp4, sp6, sp7}` are satisfiable. -/
theorem addBirthdaySp1Ext_surviving_sat [Nontrivial Name] [Nonempty Date]
    (c₁ c₂ : SPCase)
    (hc₁ : c₁ = .sp2 ∨ c₁ = .sp4)
    (hc₂ : c₂ = .sp2 ∨ c₂ = .sp4 ∨ c₂ = .sp6 ∨ c₂ = .sp7) :
    IsSatSpec (addBirthdaySp1Ext (Name := Name) (Date := Date) c₁ c₂) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Name
  obtain ⟨d⟩ := ‹Nonempty Date›
  have hK : ∃ K : Set Name, addBirthdaySp1 c₁ ⟨a, d, K, ∅⟩ := by
    rcases hc₁ with rfl | rfl
    · exact ⟨∅, (addBirthdaySp1_surviving_iff _).1.mpr rfl⟩
    · exact ⟨{b}, (addBirthdaySp1_surviving_iff _).2.mpr
        ⟨fun h ↦ hab (Set.mem_singleton_iff.mp h), Set.singleton_nonempty b⟩⟩
  obtain ⟨K, hKc₁⟩ := hK
  have hpab : (a, d) ≠ (b, d) := fun h ↦ hab (Prod.mk.inj h).1
  rcases hc₂ with rfl | rfl | rfl | rfl
  · exact ⟨⟨a, d, K, ∅⟩, hKc₁, rfl, Set.singleton_ne_empty (a, d)⟩
  · refine ⟨⟨a, d, K, {(b, d)}⟩, hKc₁, Set.singleton_ne_empty (b, d),
      Set.singleton_ne_empty (a, d), ?_⟩
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, h⟩
    exact hpab h.symm
  · refine ⟨⟨a, d, K, {(a, d), (b, d)}⟩, hKc₁, (Set.insert_nonempty (a, d) {(b, d)}).ne_empty,
      Set.singleton_ne_empty (a, d), ?_, ?_⟩
    · intro p hp
      rw [Set.mem_singleton_iff.mp hp]
      exact Set.mem_insert (a, d) {(b, d)}
    · intro hsub
      have hb := hsub (Set.mem_insert_of_mem (a, d) (Set.mem_singleton (b, d)))
      exact hpab (Set.mem_singleton_iff.mp hb).symm
  · exact ⟨⟨a, d, K, {(a, d)}⟩, hKc₁, Set.singleton_ne_empty (a, d),
      Set.singleton_ne_empty (a, d), rfl⟩

/-- The nine Appendix B leaves (`(c₁, c₂) ∈ {sp2, sp4} × {sp2, sp4, sp6, sp7}` together with
`addBirthday_dnf_2`) form a complete partition of `AddBirthdayInput Name Date`. -/
theorem addBirthdaySp1Ext_pruned_nine_partition (inp : AddBirthdayInput Name Date) :
    addBirthdayDnf2 inp ∨
    ∃ c₁ c₂ : SPCase,
      (c₁ = .sp2 ∨ c₁ = .sp4) ∧
      (c₂ = .sp2 ∨ c₂ = .sp4 ∨ c₂ = .sp6 ∨ c₂ = .sp7) ∧
      addBirthdaySp1Ext c₁ c₂ inp := by
  rcases (addBirthdaySp1_pruned_partition inp).1 with h2 | h4 | hd2
  · obtain ⟨c₂, hc₂, _⟩ := standardPartition_isPartition inp.birthday {(inp.name, inp.date)}
    have hc₂_valid : c₂ = .sp2 ∨ c₂ = .sp4 ∨ c₂ = .sp6 ∨ c₂ = .sp7 := by
      cases c₂
      · exact False.elim (addBirthdaySp1Ext_unsat_cases .sp2 .sp1 (Or.inl rfl) ⟨inp, h2, hc₂⟩)
      · exact Or.inl rfl
      · exact False.elim
          (addBirthdaySp1Ext_unsat_cases .sp2 .sp3 (Or.inr (Or.inl rfl)) ⟨inp, h2, hc₂⟩)
      · exact Or.inr (Or.inl rfl)
      · exact False.elim
          (addBirthdaySp1Ext_unsat_cases .sp2 .sp5 (Or.inr (Or.inr (Or.inl rfl))) ⟨inp, h2, hc₂⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact False.elim
          (addBirthdaySp1Ext_unsat_cases .sp2 .sp8 (Or.inr (Or.inr (Or.inr rfl))) ⟨inp, h2, hc₂⟩)
    exact Or.inr ⟨.sp2, c₂, Or.inl rfl, hc₂_valid, h2, hc₂⟩
  · obtain ⟨c₂, hc₂, _⟩ := standardPartition_isPartition inp.birthday {(inp.name, inp.date)}
    have hc₂_valid : c₂ = .sp2 ∨ c₂ = .sp4 ∨ c₂ = .sp6 ∨ c₂ = .sp7 := by
      cases c₂
      · exact False.elim (addBirthdaySp1Ext_unsat_cases .sp4 .sp1 (Or.inl rfl) ⟨inp, h4, hc₂⟩)
      · exact Or.inl rfl
      · exact False.elim
          (addBirthdaySp1Ext_unsat_cases .sp4 .sp3 (Or.inr (Or.inl rfl)) ⟨inp, h4, hc₂⟩)
      · exact Or.inr (Or.inl rfl)
      · exact False.elim
          (addBirthdaySp1Ext_unsat_cases .sp4 .sp5 (Or.inr (Or.inr (Or.inl rfl))) ⟨inp, h4, hc₂⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact False.elim
          (addBirthdaySp1Ext_unsat_cases .sp4 .sp8 (Or.inr (Or.inr (Or.inr rfl))) ⟨inp, h4, hc₂⟩)
    exact Or.inr ⟨.sp4, c₂, Or.inr rfl, hc₂_valid, h4, hc₂⟩
  · exact Or.inl hd2

/-- Verification of ALL NINE concrete test cases generated in Appendix B (`main.tex:1086-1120`):
`tc_122`, `tc_124`, `tc_126`, `tc_127`, `tc_142`, `tc_144`, `tc_146`, `tc_147`, and `tc_2`
satisfy their exact nine surviving leaf test specifications. -/
theorem appendixB_nine_test_cases_valid {n0 n1 n2 : Name} {d0 d2 d3 : Date}
    (hn01 : n0 ≠ n1) (hn02 : n0 ≠ n2) (B₂ : SetRel Name Date) :
    addBirthdaySp1Ext .sp2 .sp2 ⟨n1, d0, ∅, ∅⟩ ∧
    addBirthdaySp1Ext .sp2 .sp4 ⟨n1, d2, ∅, {(n0, d0)}⟩ ∧
    addBirthdaySp1Ext .sp2 .sp6 ⟨n1, d2, ∅, {(n1, d2), (n0, d0)}⟩ ∧
    addBirthdaySp1Ext .sp2 .sp7 ⟨n1, d0, ∅, {(n1, d0)}⟩ ∧
    addBirthdaySp1Ext .sp4 .sp2 ⟨n0, d2, {n1}, ∅⟩ ∧
    addBirthdaySp1Ext .sp4 .sp4 ⟨n0, d3, {n1}, {(n2, d2)}⟩ ∧
    addBirthdaySp1Ext .sp4 .sp6 ⟨n0, d3, {n1}, {(n0, d3), (n2, d2)}⟩ ∧
    addBirthdaySp1Ext .sp4 .sp7 ⟨n0, d2, {n1}, {(n0, d2)}⟩ ∧
    addBirthdayDnf2 ⟨n0, d0, {n0}, B₂⟩ := by
  have h12 : ∀ (n : Name) (d : Date) (B : SetRel Name Date),
      addBirthdaySp1 .sp2 ⟨n, d, ∅, B⟩ :=
    fun n d B ↦ (addBirthdaySp1_surviving_iff ⟨n, d, ∅, B⟩).1.mpr rfl
  have h14 : ∀ (d : Date) (B : SetRel Name Date),
      addBirthdaySp1 .sp4 ⟨n0, d, {n1}, B⟩ :=
    fun d B ↦ (addBirthdaySp1_surviving_iff ⟨n0, d, {n1}, B⟩).2.mpr
      ⟨fun h ↦ hn01 (Set.mem_singleton_iff.mp h), Set.singleton_nonempty n1⟩
  have hne_pair₁ : (n1, d2) ≠ (n0, d0) := fun h ↦ hn01 (Prod.mk.inj h).1.symm
  have hne_pair₂ : (n0, d3) ≠ (n2, d2) := fun h ↦ hn02 (Prod.mk.inj h).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Set.mem_singleton n0⟩
  · exact ⟨h12 n1 d0 ∅, rfl, Set.singleton_ne_empty (n1, d0)⟩
  · refine ⟨h12 n1 d2 {(n0, d0)}, Set.singleton_ne_empty (n0, d0),
      Set.singleton_ne_empty (n1, d2), ?_⟩
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, h⟩
    exact hne_pair₁ h.symm
  · refine ⟨h12 n1 d2 {(n1, d2), (n0, d0)},
      (Set.insert_nonempty (n1, d2) {(n0, d0)}).ne_empty,
      Set.singleton_ne_empty (n1, d2), ?_, ?_⟩
    · intro p hp
      rw [Set.mem_singleton_iff.mp hp]
      exact Set.mem_insert (n1, d2) {(n0, d0)}
    · intro hsub
      have hmem := hsub (Set.mem_insert_of_mem (n1, d2) (Set.mem_singleton (n0, d0)))
      exact hne_pair₁ (Set.mem_singleton_iff.mp hmem).symm
  · exact ⟨h12 n1 d0 {(n1, d0)}, Set.singleton_ne_empty (n1, d0),
      Set.singleton_ne_empty (n1, d0), rfl⟩
  · exact ⟨h14 d2 ∅, rfl, Set.singleton_ne_empty (n0, d2)⟩
  · refine ⟨h14 d3 {(n2, d2)}, Set.singleton_ne_empty (n2, d2),
      Set.singleton_ne_empty (n0, d3), ?_⟩
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, h⟩
    exact hne_pair₂ h.symm
  · refine ⟨h14 d3 {(n0, d3), (n2, d2)},
      (Set.insert_nonempty (n0, d3) {(n2, d2)}).ne_empty,
      Set.singleton_ne_empty (n0, d3), ?_, ?_⟩
    · intro p hp
      rw [Set.mem_singleton_iff.mp hp]
      exact Set.mem_insert (n0, d3) {(n2, d2)}
    · intro hsub
      have hmem := hsub (Set.mem_insert_of_mem (n0, d3) (Set.mem_singleton (n2, d2)))
      exact hne_pair₂ (Set.mem_singleton_iff.mp hmem).symm
  · exact ⟨h14 d2 {(n0, d2)}, Set.singleton_ne_empty (n0, d2),
      Set.singleton_ne_empty (n0, d2), rfl⟩

end BirthdayBookTTF

end Papers.arxiv_2505_17350
