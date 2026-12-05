module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Ceragioli, Giuseppe Primiero, "A
   Proof System with Causal Labels (Part I): checking Individual Fairness and
   Intersectionality", arXiv:2507.14650, https://arxiv.org/abs/2507.14650. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14650.CausalCalculus

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Paper Examples and Formalization-Note Counterexamples

Concrete worked examples from Section 3 of Leonardo Ceragioli and Giuseppe Primiero,
*"A Proof System with Causal Labels (Part I): checking Individual Fairness and
Intersectionality"* (`arXiv:2507.14650`), together with compiling standard-Lean-axioms
counterexamples for the formalization notes on Table 2 (`tab:Correl`, `main.tex:523-540`) and
Equation (4) (`rule:Weak2`, `main.tex:546-560`).

## Main definitions

* `copyChainModel`: binary causal Bayesian network on the 3-node chain `i → j → k` witnessing
  semantic failure of literal Table 2 Weakening*.
* `IncompleteNode` and `incompleteGraph`: 6-node DAG witnessing incompleteness of Table 2's
  `Transitivity*` rule.
* `Fig2Node` and `fig2Graph`: exact 11-node DAG of Figure 2 (`fig:path`, `main.tex:478-515`).
* `LoanNode`, `loanGraph`, and `loanModel`: exact 4-node DAG of Figure 3 (`fig:loan`,
  `main.tex:569-604`) and a strictly positive binary causal model with
  `P(Loan = yes | Age, GAI) = 3/5 = 0.60`.

## Main results

* `literal_table2_unsound_reverse_chain` and `copyChainModel_not_condIndep`: soundness
  counterexample for literal Table 2 (missing Reverse Chain).
* `literal_table2_missing_fig2_step`: unprovability of `3 ◇^{4} t` (`main.tex:469`) in literal
  Table 2.
* `table2_transitivity_incomplete`: completeness counterexample for Table 2's `Transitivity*`
  rule (resolved by `ExactWeakeningCond`).
* `condition12_trivial_when_eq`: distinctness `a ≠ t` sharpness witness.
* `fig2_mediate_causes`, `fig2_maximal_paths`, `fig2_not_dSeparated_colliders_open`: full
  formalization of Figure 2 (`main.tex:465-515`).
* `loan_weakening_admissible`, `loan_not_dSeparated_empty`, `loanModel_weakening_witness`: full
  formalization of Figure 3 (`main.tex:569-604`) and unconditional non-degenerate joint
  non-vacuity witness.
-/

public section

namespace Papers.arxiv_2507_14650

open scoped ENNReal NNReal

section FormalizationNoteCounterexamples

private def triadRank (u : TriadNode) : ℕ :=
  match u with
  | .i => 0
  | .j => 1
  | .k => 2

/-- Discrepancy 1a (`main.tex:523-540,556-559`): on the 3-node reverse chain `t → x → a`
(realized as `chainGraph` with `a = .k`, `x = .j`, `t = .i`) and empty context `Z = ∅`,
the literal Table 2 Weakening* conditions (`LiteralWeakeningCond`) hold even though `a` and `t`
are NOT d-separated. -/
theorem literal_table2_unsound_reverse_chain :
    LiteralWeakeningCond chainGraph ∅ .k .i ∧ ¬ chainGraph.DSeparated ∅ .k .i := by
  refine ⟨(literalWeakeningCond_iff chainGraph).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [condition1_iff, chainGraph_immediateCause_iff, chainGraph_immediateCause_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h
    · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> cases h
  · intro M N hderiv
    have hinv : ∀ u M' N' v, LiteralPathDeriv chainGraph u M' N' v →
        N' = ∅ → triadRank u ≤ triadRank v ∧ ∀ w ∈ M', triadRank w < triadRank v := by
      intro u M' N' v hd
      induction hd with
      | chain h1 h2 =>
        intro _
        rw [chainGraph_immediateCause_iff] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h, _⟩ | ⟨h, rfl⟩
        · cases h
        · refine ⟨by decide, fun w hw ↦ ?_⟩
          rw [Set.mem_singleton_iff] at hw; subst hw; decide
        · cases h
        · cases h
      | fork h1 h2 =>
        intro _
        rw [chainGraph_immediateCause_iff] at h1 h2
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨h, rfl⟩ | ⟨h, rfl⟩
        · refine ⟨le_rfl, fun w hw ↦ ?_⟩
          rw [Set.mem_singleton_iff] at hw; subst hw; decide
        · cases h
        · cases h
        · refine ⟨le_rfl, fun w hw ↦ ?_⟩
          rw [Set.mem_singleton_iff] at hw; subst hw; decide
      | collider _ _ _ =>
        intro hne
        exact absurd (Set.mem_singleton _) (by rw [hne]; simp)
      | @trans x u v y M₁ O N₁ P _ _ hi _ ih1 ih2 =>
        intro hunion
        have hN1 : N₁ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
          rw [← Set.mem_empty_iff_false w, ← hunion]; exact Or.inl hw
        have hP : P = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
          rw [← Set.mem_empty_iff_false w, ← hunion]; exact Or.inr hw
        subst hN1 hP
        obtain ⟨hxle, hMlt⟩ := ih1 rfl
        obtain ⟨_, hOlt⟩ := ih2 rfl
        have hiO : u ∈ O := by
          rcases hi with h | ⟨_, hp, _⟩
          · exact h
          · exact hp.elim
        have hilt : triadRank u < triadRank y := hOlt u hiO
        refine ⟨le_trans hxle (le_of_lt hilt), ?_⟩
        rintro w (hwM | hwO)
        · exact lt_trans (hMlt w hwM) hilt
        · exact hOlt w hwO
    by_cases hN : N = ∅
    · have hle := (hinv .k M N .i hderiv hN).1
      exact absurd hle (by decide)
    · obtain ⟨p, hpN⟩ := Set.nonempty_iff_ne_empty.mpr hN
      exact (pathBlockedBy_iff).mpr
        (Or.inr ⟨p, hpN, literalPathDeriv_desc_nonempty hderiv p hpN, Set.disjoint_empty _⟩)
  · intro hd
    exact (chainGraph_dSeparated_iff ∅).mp (chainGraph.dSeparated_symm.mp hd)

private lemma nnreal_div_le_one {a b : ℝ≥0} (h : a ≤ b) : a / b ≤ 1 := by
  by_cases hb : b = 0
  · subst hb; simp
  · exact (div_le_one (pos_iff_ne_zero.mpr hb)).mpr h

private lemma nnreal_div_lt_one {a b : ℝ≥0} (h : a < b) : a / b < 1 :=
  (div_lt_one (lt_of_le_of_lt bot_le h)).mpr h

private noncomputable def boolPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one])

private lemma boolPMF_true (p : ℝ≥0) (hp : p ≤ 1) : boolPMF p hp true = (p : ℝ≥0∞) := by
  simp [boolPMF, PMF.ofFintype_apply]

private lemma boolPMF_false (p : ℝ≥0) (hp : p ≤ 1) :
    boolPMF p hp false = ((1 - p : ℝ≥0) : ℝ≥0∞) := by
  simp [boolPMF, PMF.ofFintype_apply]

private lemma boolPMF_ne_zero {p : ℝ≥0} (hp : p ≤ 1) (hp0 : p ≠ 0) (hp1 : p < 1) (b : Bool) :
    boolPMF p hp b ≠ 0 := by
  cases b with
  | true => simpa [boolPMF_true] using hp0
  | false =>
    rw [boolPMF_false]
    exact ENNReal.coe_ne_zero.mpr (ne_of_gt (tsub_pos_of_lt hp1))

/-- Concrete binary `CausalModel` on `chainGraph` (`i → j → k`, where `i` is uniform binary and
`j = i`, `k = j` deterministically): witnesses that Conditional Independence genuinely fails on
`chainGraph` with `Z = ∅` (`P(i = true | k = true) = 1 ≠ 1/2 = P(i = true)`), even though
`LiteralWeakeningCond chainGraph ∅ .k .i` holds. -/
noncomputable def copyChainModel : CausalModel TriadNode (fun _ ↦ Bool) where
  dag := chainGraph
  cpt v x :=
    match v with
    | .i => boolPMF (1 / 2) (nnreal_div_le_one (by norm_num))
    | .j => PMF.pure (x .i)
    | .k => PMF.pure (x .j)
  cpt_depends_on_parents v x y h := by
    cases v with
    | i => rfl
    | j =>
      have hi : x .i = y .i := h .i (chainGraph_immediateCause_iff.mpr (Or.inl ⟨rfl, rfl⟩))
      simp [hi]
    | k =>
      have hj : x .j = y .j := h .j (chainGraph_immediateCause_iff.mpr (Or.inr ⟨rfl, rfl⟩))
      simp [hj]

/-- Semantic refutation paired with `literal_table2_unsound_reverse_chain`: in `copyChainModel`,
`LiteralWeakeningCond` holds for `(a = .k, t = .i, Z = ∅)` yet Conditional Independence
(Definition 3.1) fails (`P(i = true | k = true) = 1 ≠ 1/2 = P(i = true)`). -/
theorem copyChainModel_not_condIndep :
    ¬ copyChainModel.CondIndepGiven ∅ .k .i (fun _ ↦ false) := by
  classical
  intro hCI
  have hCI' := (copyChainModel.condIndepGiven_iff ∅ .k .i (fun _ ↦ false)).mp hCI
  have hval_eval : ∀ x : TriadNode → Bool,
      copyChainModel.jointPMF x =
        if x .j = x .i ∧ x .k = x .j then (1 / 2 : ℝ≥0∞) else 0 := by
    intro x
    rw [copyChainModel.jointPMF_apply]
    have hprod : (∏ v : TriadNode, (copyChainModel.cpt v x) (x v)) =
        (copyChainModel.cpt .i x) (x .i) *
        (copyChainModel.cpt .j x) (x .j) *
        (copyChainModel.cpt .k x) (x .k) := by
      change (∏ v ∈ ({TriadNode.i, .j, .k} : Finset TriadNode),
        (copyChainModel.cpt v x) (x v)) = _
      simp [mul_assoc]
    rw [hprod]
    have hi : (copyChainModel.cpt .i x) (x .i) = 1 / 2 := by
      cases hxi : x .i
      · simp only [copyChainModel, boolPMF_false]
        have h1 : (1 : ℝ≥0) - 1 / 2 = 1 / 2 := by ext; norm_num
        rw [h1]; simp
      · simp [copyChainModel, boolPMF_true]
    rw [hi]
    simp only [copyChainModel, PMF.pure_apply]
    by_cases h1 : x .j = x .i <;> by_cases h2 : x .k = x .j <;> simp [h1, h2]
  let e : (Bool × Bool × Bool) ≃ (TriadNode → Bool) :=
    { toFun := fun ⟨bi, bj, bk⟩ v ↦ match v with | .i => bi | .j => bj | .k => bk
      invFun := fun x ↦ (x .i, x .j, x .k)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun x ↦ by funext v; cases v <;> rfl }
  have hsum_fn : ∀ (P : (TriadNode → Bool) → Prop) [DecidablePred P],
      (∑ x : TriadNode → Bool with P x, copyChainModel.jointPMF x) =
        ∑ bi : Bool, ∑ bj : Bool, ∑ bk : Bool,
          if P (e (bi, bj, bk)) then
            (if bj = bi ∧ bk = bj then (1 / 2 : ℝ≥0∞) else 0)
          else 0 := by
    intro P _
    rw [Finset.sum_filter, ← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type, hval_eval, e, Equiv.coe_fn_mk]
  have hpos : (∑ x : TriadNode → Bool with (∀ u ∈ (∅ : Finset TriadNode), x u = false) ∧
      x .k = true, copyChainModel.jointPMF x) ≠ 0 := by
    rw [hsum_fn]
    simp only [Fintype.sum_bool, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
      e, Equiv.coe_fn_mk, Bool.false_eq_true, and_true, ↓reduceIte, add_zero]
    norm_num
  have heq := hCI' true true hpos
  simp only [CausalModel.condProb_eq_div] at heq
  rw [hsum_fn, hsum_fn, hsum_fn, hsum_fn] at heq
  simp only [Fintype.sum_bool, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
    e, Equiv.coe_fn_mk, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, and_true,
    ↓reduceIte, add_zero, zero_add] at heq
  have h12_0 : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h12_t : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [ENNReal.div_self h12_0 h12_t] at heq
  have hsum1 : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
    rw [← ENNReal.add_div]
    have : (1 : ℝ≥0∞) + 1 = 2 := by norm_num
    rw [this]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  rw [hsum1, div_one] at heq
  have hreal := congrArg ENNReal.toReal heq
  simp only [ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_ofNat] at hreal
  norm_num at hreal

/-- Six-node vertex type witnessing incompleteness of Table 2's `Transitivity*` rule
(`main.tex:525,538`). -/
inductive IncompleteNode
  /-- Source attribute `a`. -/
  | a
  /-- Collider `j` with `a → j ← i` and `j → u`. -/
  | j
  /-- Collider `i` with `v → i ← t` and `i → j`. -/
  | i
  /-- Collider `u` with `j → u ← v`. -/
  | u
  /-- Fork vertex `v` with `v → u` and `v → i`. -/
  | v
  /-- Target variable `t`. -/
  | t
  deriving DecidableEq

/-- The 6-node DAG (`a → j`, `i → j`, `j → u`, `v → u`, `v → i`, `t → i`) refuting completeness
of Table 2's `Transitivity*` rule (`main.tex:525,538`). -/
def incompleteGraph : CausalGraph IncompleteNode :=
  CausalGraph.ofRank
    (fun x y ↦
      (x = .a ∧ y = .j) ∨ (x = .i ∧ y = .j) ∨ (x = .j ∧ y = .u) ∨
      (x = .v ∧ y = .u) ∨ (x = .v ∧ y = .i) ∨ (x = .t ∧ y = .i))
    (fun x ↦ match x with | .a => 0 | .t => 0 | .v => 0 | .i => 1 | .j => 2 | .u => 3)
    (by
      rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        decide)

private lemma incompleteGraph_adj_iff {x y : IncompleteNode} :
    incompleteGraph.ImmediateCause x y ↔
      (x = .a ∧ y = .j) ∨ (x = .i ∧ y = .j) ∨ (x = .j ∧ y = .u) ∨
      (x = .v ∧ y = .u) ∨ (x = .v ∧ y = .i) ∨ (x = .t ∧ y = .i) :=
  CausalGraph.ofRank_immediateCause_iff

/-- Discrepancy 2 (`main.tex:525,538`): even with Reverse Chain added (`SymWeakeningCond`),
Table 2's `Transitivity*` rule is incomplete for d-separation. In `incompleteGraph` with
`Z = {j, u, i}`, `a` and `t` ARE d-separated (`incompleteGraph.DSeparated Z .a .t`), and
`ExactWeakeningCond` holds, yet `LiteralPathDeriv` (hence `SymPathDeriv`) derives the spurious
unblocked judgment `a ◇^{v}_{j:{j}, u:{u}, i:{i}} t`, causing both `LiteralWeakeningCond` and
`SymWeakeningCond` to fail. -/
theorem table2_transitivity_incomplete :
    let Z : Set IncompleteNode := {.j, .u, .i}
    incompleteGraph.DSeparated Z .a .t ∧
    ExactWeakeningCond incompleteGraph Z .a .t ∧
    ¬ LiteralWeakeningCond incompleteGraph Z .a .t ∧
    ¬ SymWeakeningCond incompleteGraph Z .a .t := by
  intro Z
  have hd : incompleteGraph.DSeparated Z .a .t := by
    rw [incompleteGraph.dSeparated_iff]
    refine ⟨by decide, fun p hp ↦ ?_⟩
    cases p with
    | cons h1 rest =>
      rename_i b
      have hb : b = .j := by
        rw [incompleteGraph.underlying_adj_iff, incompleteGraph_adj_iff,
          incompleteGraph_adj_iff] at h1
        rcases h1 with (⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) |
          (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
        · rfl
        all_goals cases h
      subst hb
      cases rest with
      | cons h2 rest' =>
        rename_i c
        have hc : c = .a ∨ c = .i ∨ c = .u := by
          rw [incompleteGraph.underlying_adj_iff, incompleteGraph_adj_iff,
            incompleteGraph_adj_iff] at h2
          rcases h2 with (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) |
            (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
          · cases h
          · cases h
          · exact Or.inr (Or.inr rfl)
          · cases h
          · cases h
          · cases h
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · cases h
          · cases h
          · cases h
          · cases h
        rcases hc with rfl | rfl | rfl
        · exfalso
          exact (List.nodup_cons.mp hp.support_nodup).1 (by simp)
        · cases rest' with
          | cons h3 rest'' =>
            rename_i d
            have hd' : d = .j ∨ d = .v ∨ d = .t := by
              rw [incompleteGraph.underlying_adj_iff, incompleteGraph_adj_iff,
                incompleteGraph_adj_iff] at h3
              rcases h3 with (⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) |
                (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩)
              · cases h
              · exact Or.inl rfl
              · cases h
              · cases h
              · cases h
              · cases h
              · cases h
              · cases h
              · cases h
              · cases h
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            rcases hd' with rfl | rfl | rfl
            · exfalso
              have hnod := hp.support_nodup
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons,
                not_or] at hnod
              exact hnod.2.1.2 (SimpleGraph.Walk.start_mem_support rest'')
            · rw [CausalGraph.walkBlocked_cons_cons, CausalGraph.walkBlocked_cons_cons]
              right; left
              have hnc : incompleteGraph.IsNonCollider .j .i .v :=
                incompleteGraph.isNonCollider_iff.mpr (Or.inr (Or.inl
                  (incompleteGraph.isRevChain_iff.mpr
                    ⟨incompleteGraph_adj_iff.mpr
                        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))),
                     incompleteGraph_adj_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)))
              exact (incompleteGraph.tripleBlocked_of_nonCollider_iff hnc).mpr (by simp [Z])
            · rw [CausalGraph.walkBlocked_cons_cons, CausalGraph.walkBlocked_cons_cons]
              right; left
              have hnc : incompleteGraph.IsNonCollider .j .i .t :=
                incompleteGraph.isNonCollider_iff.mpr (Or.inr (Or.inl
                  (incompleteGraph.isRevChain_iff.mpr
                    ⟨incompleteGraph_adj_iff.mpr
                        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))),
                     incompleteGraph_adj_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)))
              exact (incompleteGraph.tripleBlocked_of_nonCollider_iff hnc).mpr (by simp [Z])
        · rw [CausalGraph.walkBlocked_cons_cons]
          left
          have hnc : incompleteGraph.IsNonCollider .a .j .u :=
            incompleteGraph.isNonCollider_iff.mpr (Or.inl
              (incompleteGraph.isChain_iff.mpr
                ⟨incompleteGraph_adj_iff.mpr (Or.inl ⟨rfl, rfl⟩),
                 incompleteGraph_adj_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩))
          exact (incompleteGraph.tripleBlocked_of_nonCollider_iff hnc).mpr (by simp [Z])
  have haj : incompleteGraph.ImmediateCause .a .j :=
    incompleteGraph_adj_iff.mpr (Or.inl ⟨rfl, rfl⟩)
  have hij : incompleteGraph.ImmediateCause .i .j :=
    incompleteGraph_adj_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hju : incompleteGraph.ImmediateCause .j .u :=
    incompleteGraph_adj_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hvu : incompleteGraph.ImmediateCause .v .u :=
    incompleteGraph_adj_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hvi : incompleteGraph.ImmediateCause .v .i :=
    incompleteGraph_adj_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  have hti : incompleteGraph.ImmediateCause .t .i :=
    incompleteGraph_adj_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
  have d1 : LiteralPathDeriv incompleteGraph .a ∅ {(.j, {.j})} .i :=
    .collider haj hij (.refl IncompleteNode.j)
  have d2 : LiteralPathDeriv incompleteGraph .j ∅ {(.u, {.u})} .v :=
    .collider hju hvu (.refl IncompleteNode.u)
  have d3 : LiteralPathDeriv incompleteGraph .u {.v} ∅ .i :=
    .fork hvu hvi
  have d4 : LiteralPathDeriv incompleteGraph .v ∅ {(.i, {.i})} .t :=
    .collider hvi hti (.refl IncompleteNode.i)
  have d5 : LiteralPathDeriv incompleteGraph .j (∅ ∪ {.v}) ({(.u, {.u})} ∪ ∅) .i :=
    .trans d2 d3 (Or.inl rfl) (Or.inr ⟨(IncompleteNode.u, {IncompleteNode.u}), rfl, rfl⟩)
  have d6 : LiteralPathDeriv incompleteGraph .j ((∅ ∪ {.v}) ∪ ∅)
      (({(.u, {.u})} ∪ ∅) ∪ {(.i, {.i})}) .t :=
    .trans d5 d4 (Or.inr ⟨(IncompleteNode.i, {IncompleteNode.i}), rfl, rfl⟩) (Or.inl (Or.inr rfl))
  have d7 : LiteralPathDeriv incompleteGraph .a (∅ ∪ ((∅ ∪ {.v}) ∪ ∅))
      ({(.j, {.j})} ∪ (({(.u, {.u})} ∪ ∅) ∪ {(.i, {.i})})) .t :=
    .trans d1 d6 (Or.inr ⟨(IncompleteNode.i, {IncompleteNode.i}), Or.inr rfl, rfl⟩)
      (Or.inr ⟨(IncompleteNode.j, {IncompleteNode.j}), rfl, rfl⟩)
  have hnotblock : ¬ PathBlockedBy Z (∅ ∪ ((∅ ∪ {.v}) ∪ ∅))
      ({(.j, {.j})} ∪ (({(.u, {.u})} ∪ ∅) ∪ {(.i, {.i})})) := by
    rw [pathBlockedBy_iff]
    rintro (⟨x, hxM, hxZ⟩ | ⟨p, hpN, _, hdisj⟩)
    · simp only [Set.empty_union, Set.union_empty, Set.mem_singleton_iff] at hxM
      subst hxM
      simp [Z] at hxZ
    · simp only [Set.union_empty, Set.mem_union, Set.mem_singleton_iff] at hpN
      rcases hpN with rfl | rfl | rfl
      · exact Set.disjoint_left.mp hdisj rfl (by simp [Z])
      · exact Set.disjoint_left.mp hdisj rfl (by simp [Z])
      · exact Set.disjoint_left.mp hdisj rfl (by simp [Z])
  refine ⟨hd, (exactWeakeningCond_iff_dSeparated incompleteGraph (by decide)).mpr hd, ?_, ?_⟩
  · intro hL
    exact hnotblock (((literalWeakeningCond_iff incompleteGraph).mp hL).2 _ _ d7)
  · intro hS
    exact hnotblock (((symWeakeningCond_iff incompleteGraph).mp hS).2.2 _ _
      (SymPathDeriv.of_literal incompleteGraph d7))

/-- Discrepancy 3 (`main.tex:191,556-559`): when `a = t` is not excluded, Condition 1 and
Condition 2 hold trivially on any edgeless causal graph even though a variable is not independent
of itself. -/
theorem condition12_trivial_when_eq :
    let G : CausalGraph Unit :=
      CausalGraph.ofRank (fun _ _ ↦ False) (fun _ ↦ 0) (fun _ _ h ↦ h.elim)
    LiteralWeakeningCond G ∅ () () := by
  intro G
  have hno : ∀ u v, ¬ G.ImmediateCause u v := fun u v h ↦
    CausalGraph.ofRank_immediateCause_iff.mp h
  refine (literalWeakeningCond_iff G).mpr ⟨(condition1_iff G).mpr ⟨hno () (), hno () ()⟩,
    fun M N hd ↦ ?_⟩
  exfalso
  suffices ∀ u v M' N', LiteralPathDeriv G u M' N' v → False from this () () M N hd
  intro u v M' N' h
  induction h with
  | chain h _ => exact hno _ _ h
  | fork h _ => exact hno _ _ h
  | collider h _ _ => exact hno _ _ h
  | trans _ _ _ _ ih1 _ => exact ih1

end FormalizationNoteCounterexamples

section PaperWorkedExamples

/-- Vertex set of Figure 2 (`fig:path`, `main.tex:478-515`). -/
inductive Fig2Node
  /-- Protected variable `a`. -/
  | a
  /-- Collider `1`. -/
  | v1
  /-- Fork `2`. -/
  | v2
  /-- Collider `3`. -/
  | v3
  /-- Chain node `4`. -/
  | v4
  /-- Target variable `t`. -/
  | t
  /-- Child `1b` of collider `1`. -/
  | v1b
  /-- Descendant `1c` of collider `1`. -/
  | v1c
  /-- Child `3b` of collider `3`. -/
  | v3b
  /-- Descendant `3c` of collider `3`. -/
  | v3c
  /-- Descendant `3d` of collider `3`. -/
  | v3d
  deriving DecidableEq

/-- Exact causal graph of Figure 2 (`fig:path`, `main.tex:478-515`). -/
def fig2Graph : CausalGraph Fig2Node :=
  CausalGraph.ofRank
    (fun x y ↦
      (x = .a ∧ y = .v1) ∨ (x = .v2 ∧ y = .v1) ∨ (x = .v2 ∧ y = .v3) ∨
      (x = .v4 ∧ y = .v3) ∨ (x = .t ∧ y = .v4) ∨
      (x = .v1 ∧ y = .v1b) ∨ (x = .v1b ∧ y = .v1c) ∨
      (x = .v3 ∧ y = .v3b) ∨ (x = .v3b ∧ y = .v3c) ∨ (x = .v3b ∧ y = .v3d))
    (fun x ↦ match x with
      | .t => 0 | .a => 1 | .v2 => 1 | .v4 => 1
      | .v1 => 2 | .v3 => 2 | .v1b => 3 | .v3b => 3
      | .v1c => 4 | .v3c => 4 | .v3d => 4)
    (by
      rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

private lemma fig2Graph_adj_iff {x y : Fig2Node} :
    fig2Graph.ImmediateCause x y ↔
      (x = .a ∧ y = .v1) ∨ (x = .v2 ∧ y = .v1) ∨ (x = .v2 ∧ y = .v3) ∨
      (x = .v4 ∧ y = .v3) ∨ (x = .t ∧ y = .v4) ∨
      (x = .v1 ∧ y = .v1b) ∨ (x = .v1b ∧ y = .v1c) ∨
      (x = .v3 ∧ y = .v3b) ∨ (x = .v3b ∧ y = .v3c) ∨ (x = .v3b ∧ y = .v3d) :=
  CausalGraph.ofRank_immediateCause_iff

/-- Discrepancy 1b (`main.tex:469,532`): in Figure 2, the step `3 ◇^{4} t` asserted in the text
(`main.tex:469`) is NOT derivable in literal Table 2 because `t` has in-degree `0` and Table 2
omits Reverse Chain. -/
theorem literal_table2_missing_fig2_step :
    ¬ LiteralPathDeriv fig2Graph .v3 {.v4} ∅ .t := by
  intro h
  obtain ⟨p, hp⟩ := literalPathDeriv_empty_colliders_has_parent h
  rw [fig2Graph_adj_iff] at hp
  rcases hp with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ |
    ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'

/-- Figure 2 (`main.tex:467`): derivation of the three maximal mediate causal chains
`1 ▶^{1, 1b, 1c} 1c`, `3 ▶^{3, 3b, 3c} 3c`, and `3 ▶^{3, 3b, 3d} 3d`. -/
theorem fig2_mediate_causes :
    MediateCause fig2Graph .v1 ({.v1} ∪ {.v1b} ∪ {.v1c}) .v1c ∧
    MediateCause fig2Graph .v3 ({.v3} ∪ {.v3b} ∪ {.v3c}) .v3c ∧
    MediateCause fig2Graph .v3 ({.v3} ∪ {.v3b} ∪ {.v3d}) .v3d := by
  have h11b : fig2Graph.ImmediateCause .v1 .v1b :=
    fig2Graph_adj_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  have h1b1c : fig2Graph.ImmediateCause .v1b .v1c :=
    fig2Graph_adj_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
  have h33b : fig2Graph.ImmediateCause .v3 .v3b :=
    fig2Graph_adj_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
  have h3b3c : fig2Graph.ImmediateCause .v3b .v3c :=
    fig2Graph_adj_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))
  have h3b3d : fig2Graph.ImmediateCause .v3b .v3d :=
    fig2Graph_adj_iff.mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))))
  exact ⟨.trans (.trans (.refl Fig2Node.v1) h11b) h1b1c,
    .trans (.trans (.refl Fig2Node.v3) h33b) h3b3c,
    .trans (.trans (.refl Fig2Node.v3) h33b) h3b3d⟩

/-- Figure 2 (`main.tex:469-474`): derivation of BOTH maximal-descendant paths between `a` and `t`,
`a ◇^{2, 4}_{1:{1, 1b, 1c}, 3:{3, 3b, 3c}} t` and
`a ◇^{2, 4}_{1:{1, 1b, 1c}, 3:{3, 3b, 3d}} t`, in both `ExactPathDeriv` and `SymPathDeriv`. -/
theorem fig2_maximal_paths :
    let D1 : Set Fig2Node := {.v1} ∪ {.v1b} ∪ {.v1c}
    let D3c : Set Fig2Node := {.v3} ∪ {.v3b} ∪ {.v3c}
    let D3d : Set Fig2Node := {.v3} ∪ {.v3b} ∪ {.v3d}
    ExactPathDeriv fig2Graph .a .v1 {.v2, .v4} {(.v1, D1), (.v3, D3c)} .v4 .t ∧
    ExactPathDeriv fig2Graph .a .v1 {.v2, .v4} {(.v1, D1), (.v3, D3d)} .v4 .t ∧
    SymPathDeriv fig2Graph .a {.v2, .v4} {(.v1, D1), (.v3, D3c)} .t ∧
    SymPathDeriv fig2Graph .a {.v2, .v4} {(.v1, D1), (.v3, D3d)} .t := by
  intro D1 D3c D3d
  obtain ⟨hm1, hm3c, hm3d⟩ := fig2_mediate_causes
  have ha1 : fig2Graph.ImmediateCause .a .v1 := fig2Graph_adj_iff.mpr (Or.inl ⟨rfl, rfl⟩)
  have h21 : fig2Graph.ImmediateCause .v2 .v1 := fig2Graph_adj_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h23 : fig2Graph.ImmediateCause .v2 .v3 :=
    fig2Graph_adj_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h43 : fig2Graph.ImmediateCause .v4 .v3 :=
    fig2Graph_adj_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have ht4 : fig2Graph.ImmediateCause .t .v4 :=
    fig2Graph_adj_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  have t1 : ExactPathDeriv fig2Graph .a .v1 ∅ {(.v1, D1)} .v1 .v2 := .collider ha1 h21 hm1
  have t2 : ExactPathDeriv fig2Graph .v1 .v2 {.v2} ∅ .v2 .v3 := .fork h21 h23
  have t3c : ExactPathDeriv fig2Graph .v2 .v3 ∅ {(.v3, D3c)} .v3 .v4 := .collider h23 h43 hm3c
  have t3d : ExactPathDeriv fig2Graph .v2 .v3 ∅ {(.v3, D3d)} .v3 .v4 := .collider h23 h43 hm3d
  have t4 : ExactPathDeriv fig2Graph .v3 .v4 {.v4} ∅ .v4 .t := .revChain ht4 h43
  have pc_raw := ExactPathDeriv.trans (ExactPathDeriv.trans (ExactPathDeriv.trans t1 t2) t3c) t4
  have pd_raw := ExactPathDeriv.trans (ExactPathDeriv.trans (ExactPathDeriv.trans t1 t2) t3d) t4
  have hM : (((∅ : Set Fig2Node) ∪ {.v2}) ∪ ∅) ∪ {.v4} = {.v2, .v4} := by
    ext x; simp [or_comm]
  have hNc : ((({(.v1, D1)} : Set (Fig2Node × Set Fig2Node)) ∪ ∅) ∪ {(.v3, D3c)}) ∪ ∅ =
      {(.v1, D1), (.v3, D3c)} := by
    ext x; simp [or_comm]
  have hNd : ((({(.v1, D1)} : Set (Fig2Node × Set Fig2Node)) ∪ ∅) ∪ {(.v3, D3d)}) ∪ ∅ =
      {(.v1, D1), (.v3, D3d)} := by
    ext x; simp [or_comm]
  rw [hM, hNc] at pc_raw
  rw [hM, hNd] at pd_raw
  exact ⟨pc_raw, pd_raw, pc_raw.toSymPathDeriv.1, pd_raw.toSymPathDeriv.1⟩

/-- Figure 2 d-connection check: conditioning on `{1c, 3c}` opens both colliders `1` and `3`
while leaving non-colliders `2, 4` unconditioned, so `a` and `t` are NOT d-separated. -/
theorem fig2_not_dSeparated_colliders_open :
    ¬ fig2Graph.DSeparated {.v1c, .v3c} .a .t := by
  intro hd
  have hE := (exactWeakeningCond_iff fig2Graph).mp
    ((exactWeakeningCond_iff_dSeparated fig2Graph (by decide)).mpr hd)
  have hblock := pathBlockedBy_iff.mp (hE.2.2 _ _ _ _ fig2_maximal_paths.1)
  rcases hblock with ⟨x, hxM, hxZ⟩ | ⟨p, hpN, _, hdisj⟩
  · rcases hxM with rfl | rfl <;> simp at hxZ
  · rcases hpN with rfl | rfl
    · exact Set.disjoint_left.mp hdisj (Or.inr rfl) (Or.inl rfl)
    · exact Set.disjoint_left.mp hdisj (Or.inr rfl) (Or.inr rfl)

/-- Vertex set of Figure 3 (`fig:loan`, `main.tex:569-604`): the loan-approval classifier. -/
inductive LoanNode
  /-- Age (`Age`). -/
  | Age
  /-- Gross Annual Income (`GAI`). -/
  | GAI
  /-- Marital Status (`MS`), the protected attribute in Figure 3. -/
  | MS
  /-- Loan approval (`Loan`), the target variable. -/
  | Loan
  deriving DecidableEq

instance instFintypeLoanNode : Fintype LoanNode where
  elems := {.Age, .GAI, .MS, .Loan}
  complete u := by cases u <;> simp

/-- Exact causal graph of Figure 3(a) (`fig:loan`, `main.tex:570-589`):
`Age → Loan`, `GAI → Loan`, `Age → GAI`, `Age → MS`. -/
def loanGraph : CausalGraph LoanNode :=
  CausalGraph.ofRank
    (fun x y ↦
      (x = .Age ∧ y = .Loan) ∨ (x = .GAI ∧ y = .Loan) ∨
      (x = .Age ∧ y = .GAI) ∨ (x = .Age ∧ y = .MS))
    (fun x ↦ match x with | .Age => 0 | .GAI => 1 | .MS => 1 | .Loan => 2)
    (by rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)

private lemma loanGraph_adj_iff {x y : LoanNode} :
    loanGraph.ImmediateCause x y ↔
      (x = .Age ∧ y = .Loan) ∨ (x = .GAI ∧ y = .Loan) ∨
      (x = .Age ∧ y = .GAI) ∨ (x = .Age ∧ y = .MS) :=
  CausalGraph.ofRank_immediateCause_iff

/-- Every `SymPathDeriv` starting at `MS` in `loanGraph` contains `Age` as a non-collider. -/
private lemma loanGraph_symPath_from_MS_has_Age {x y : LoanNode} {M : Set LoanNode}
    {N : Set (LoanNode × Set LoanNode)} (h : SymPathDeriv loanGraph x M N y) (hx : x = .MS) :
    .Age ∈ M := by
  induction h with
  | chain h1 _ =>
    subst hx
    rw [loanGraph_adj_iff] at h1
    rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  | revChain h1 h2 =>
    subst hx
    rw [loanGraph_adj_iff] at h1 h2
    rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
    · cases h
    · cases h
    · cases h
    · rcases h1 with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
  | fork h1 _ =>
    subst hx
    rw [loanGraph_adj_iff] at h1
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _⟩
    · cases h
    · cases h
    · cases h
    · exact Set.mem_singleton LoanNode.Age
  | collider h1 _ _ =>
    subst hx
    rw [loanGraph_adj_iff] at h1
    rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  | trans _ _ _ _ ih1 _ =>
    exact Or.inl (ih1 hx)

/-- Figure 3(b) (`fig:loan`, `main.tex:590-603`): in `loanGraph` conditioned on `{Age, GAI}`,
Weakening* for `MS` and `Loan` satisfies Conditions 1 & 2 in all three calculi
(`LiteralWeakeningCond`, `SymWeakeningCond`, and `ExactWeakeningCond`), and `MS` and `Loan` are
d-separated given `{Age, GAI}`. -/
theorem loan_weakening_admissible :
    let Z : Set LoanNode := {.Age, .GAI}
    LiteralWeakeningCond loanGraph Z .MS .Loan ∧
    SymWeakeningCond loanGraph Z .MS .Loan ∧
    ExactWeakeningCond loanGraph Z .MS .Loan ∧
    loanGraph.DSeparated Z .MS .Loan := by
  intro Z
  have hC1 : Condition1 loanGraph .MS .Loan := by
    rw [condition1_iff, loanGraph_adj_iff, loanGraph_adj_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> cases h
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> cases h
  have hSym : SymWeakeningCond loanGraph Z .MS .Loan := by
    refine (symWeakeningCond_iff loanGraph).mpr ⟨by decide, hC1, fun M N hd ↦ ?_⟩
    exact pathBlockedBy_iff.mpr
      (Or.inl ⟨.Age, loanGraph_symPath_from_MS_has_Age hd rfl, Or.inl rfl⟩)
  have hLit : LiteralWeakeningCond loanGraph Z .MS .Loan :=
    (literalWeakeningCond_iff loanGraph).mpr ⟨hC1, fun M N hd ↦
      ((symWeakeningCond_iff loanGraph).mp hSym).2.2 M N (SymPathDeriv.of_literal loanGraph hd)⟩
  have hExact := symWeakeningCond_implies_exactWeakeningCond loanGraph hSym
  have hDSep := symWeakeningCond_implies_dSeparated loanGraph hSym
  exact ⟨hLit, hSym, hExact, hDSep⟩

/-- Sharpness for Figure 3: without conditioning on `Age` (`Z = ∅`), `MS` and `Loan` are NOT
d-separated (the fork `MS ← Age → Loan` is open). -/
theorem loan_not_dSeparated_empty :
    ¬ loanGraph.DSeparated ∅ .MS .Loan := by
  intro hd
  have hE := (exactWeakeningCond_iff loanGraph).mp
    ((exactWeakeningCond_iff_dSeparated loanGraph (by decide)).mpr hd)
  have hfork : ExactPathDeriv loanGraph .MS .Age {.Age} ∅ .Age .Loan :=
    .fork (loanGraph_adj_iff.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      (loanGraph_adj_iff.mpr (Or.inl ⟨rfl, rfl⟩))
  rcases pathBlockedBy_iff.mp (hE.2.2 _ _ _ _ hfork) with ⟨_, _, hx⟩ | ⟨_, hp, _, _⟩
  · exact hx
  · exact hp

/-- Concrete strictly positive binary causal Bayesian network on `loanGraph` (`fig:loan`,
`main.tex:569-604`) with `P(Loan = true | Age = true, GAI = true) = 3 / 5 = 0.60`, serving both
as an exact semantic witness for Figure 3(b) (`main.tex:594-596`) and as an unconditional
non-degenerate joint-hypothesis non-vacuity witness for `CausalModel`, `SymWeakeningCond`,
`ExactWeakeningCond`, and `CausalTNDPQDeriv`. -/
noncomputable def loanModel : CausalModel LoanNode (fun _ ↦ Bool) where
  dag := loanGraph
  cpt v x :=
    match v with
    | .Age => boolPMF (1 / 2) (nnreal_div_le_one (by norm_num))
    | .GAI => if x .Age then boolPMF (1 / 2) (nnreal_div_le_one (by norm_num))
        else boolPMF (1 / 4) (nnreal_div_le_one (by norm_num))
    | .MS => if x .Age then boolPMF (2 / 5) (nnreal_div_le_one (by norm_num))
        else boolPMF (1 / 5) (nnreal_div_le_one (by norm_num))
    | .Loan => if x .Age && x .GAI then boolPMF (3 / 5) (nnreal_div_le_one (by norm_num))
        else boolPMF (1 / 5) (nnreal_div_le_one (by norm_num))
  cpt_depends_on_parents v x y h := by
    cases v with
    | Age => rfl
    | GAI =>
      have hA : x .Age = y .Age :=
        h .Age (loanGraph_adj_iff.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      simp [hA]
    | MS =>
      have hA : x .Age = y .Age :=
        h .Age (loanGraph_adj_iff.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      simp [hA]
    | Loan =>
      have hA : x .Age = y .Age := h .Age (loanGraph_adj_iff.mpr (Or.inl ⟨rfl, rfl⟩))
      have hG : x .GAI = y .GAI := h .GAI (loanGraph_adj_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      simp [hA, hG]

private lemma loanModel_joint_pos (x : LoanNode → Bool) : loanModel.jointPMF x ≠ 0 := by
  rw [loanModel.jointPMF_apply]
  refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
  cases v with
  | Age =>
    dsimp only [loanModel]
    exact boolPMF_ne_zero (nnreal_div_le_one (by norm_num)) (by norm_num)
      (nnreal_div_lt_one (by norm_num)) _
  | GAI =>
    dsimp only [loanModel]
    split_ifs
    · exact boolPMF_ne_zero (nnreal_div_le_one (by norm_num)) (by norm_num)
        (nnreal_div_lt_one (by norm_num)) _
    · exact boolPMF_ne_zero (nnreal_div_le_one (by norm_num)) (by norm_num)
        (nnreal_div_lt_one (by norm_num)) _
  | MS =>
    dsimp only [loanModel]
    split_ifs
    · exact boolPMF_ne_zero (nnreal_div_le_one (by norm_num)) (by norm_num)
        (nnreal_div_lt_one (by norm_num)) _
    · exact boolPMF_ne_zero (nnreal_div_le_one (by norm_num)) (by norm_num)
        (nnreal_div_lt_one (by norm_num)) _
  | Loan =>
    dsimp only [loanModel]
    split_ifs
    · exact boolPMF_ne_zero (nnreal_div_le_one (by norm_num)) (by norm_num)
        (nnreal_div_lt_one (by norm_num)) _
    · exact boolPMF_ne_zero (nnreal_div_le_one (by norm_num)) (by norm_num)
        (nnreal_div_lt_one (by norm_num)) _

/-- Figure 3(b) (`main.tex:594-596`) & joint non-vacuity witness: in `loanModel`, the base
context `σ = {Age : true, GAI : true}` has strictly positive probability, evaluates to
`P(Loan = true | Age = true, GAI = true) = 3 / 5`, and `CausalTNDPQDeriv` derives the weakened
sequent `(loanGraph, Age : true, GAI : true, MS : true) |~ Loan : true_{3/5}` which by
`causalTNDPQ_sound` evaluates to `3 / 5`. -/
theorem loanModel_weakening_witness :
    let σ₀ : PartialContext LoanNode (fun _ ↦ Bool) := fun v ↦
      match v with | .Age => some true | .GAI => some true | .MS => none | .Loan => none
    let σ₁ : PartialContext LoanNode (fun _ ↦ Bool) := Function.update σ₀ .MS (some true)
    CausalTNDPQDeriv loanModel .Loan σ₁ true (3 / 5) ∧
    (by classical exact loanModel.condProb σ₀.SatisfiedBy .Loan true = 3 / 5) ∧
    (by classical exact loanModel.condProb σ₁.SatisfiedBy .Loan true = 3 / 5) := by
  classical
  intro σ₀ σ₁
  have hvar : σ₀.varSet = {.Age, .GAI} := by
    ext v; rw [PartialContext.mem_varSet_iff]; cases v <;> simp [σ₀]
  have hpos0 : (∑ x : LoanNode → Bool with σ₀.SatisfiedBy x, loanModel.jointPMF x) ≠ 0 := by
    let x₀ : LoanNode → Bool := fun _ ↦ true
    have hx₀ : x₀ ∈ Finset.univ.filter (fun x ↦ σ₀.SatisfiedBy x) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PartialContext.satisfiedBy_iff]
      intro v val hv
      cases v with
      | Age => cases hv; rfl
      | GAI => cases hv; rfl
      | MS => cases hv
      | Loan => cases hv
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (loanModel_joint_pos x₀))
      (Finset.single_le_sum (fun _ _ ↦ bot_le) hx₀))
  have hpos1 : (∑ x : LoanNode → Bool with σ₁.SatisfiedBy x, loanModel.jointPMF x) ≠ 0 := by
    let x₀ : LoanNode → Bool := fun _ ↦ true
    have hx₀ : x₀ ∈ Finset.univ.filter (fun x ↦ σ₁.SatisfiedBy x) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PartialContext.satisfiedBy_iff]
      intro v val hv
      cases v with
      | Age =>
        simp only [σ₁, Function.update_of_ne (by decide : LoanNode.Age ≠ .MS), σ₀] at hv
        cases hv; rfl
      | GAI =>
        simp only [σ₁, Function.update_of_ne (by decide : LoanNode.GAI ≠ .MS), σ₀] at hv
        cases hv; rfl
      | MS =>
        simp only [σ₁, Function.update_self] at hv
        cases hv; rfl
      | Loan =>
        simp only [σ₁, Function.update_of_ne (by decide : LoanNode.Loan ≠ .MS), σ₀] at hv
        cases hv
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (loanModel_joint_pos x₀))
      (Finset.single_le_sum (fun _ _ ↦ bot_le) hx₀))
  have hval0 : loanModel.condProb σ₀.SatisfiedBy .Loan true = 3 / 5 := by
    have hnum : (∑ x : LoanNode → Bool with σ₀.SatisfiedBy x ∧ x .Loan = true,
        loanModel.jointPMF x) =
        (3 / 5 : ℝ≥0∞) * (∑ x : LoanNode → Bool with σ₀.SatisfiedBy x, loanModel.jointPMF x) := by
      have hfactor_x : ∀ x : LoanNode → Bool, σ₀.SatisfiedBy x →
          loanModel.jointPMF x =
            (loanModel.cpt .Age x (x .Age) * loanModel.cpt .GAI x (x .GAI) *
              loanModel.cpt .MS x (x .MS)) *
              (boolPMF (3 / 5) (nnreal_div_le_one (by norm_num)) (x .Loan)) := by
        intro x hx
        rw [PartialContext.satisfiedBy_iff] at hx
        have hAge : x .Age = true := hx .Age true rfl
        have hGAI : x .GAI = true := hx .GAI true rfl
        rw [loanModel.jointPMF_apply]
        change (∏ v ∈ ({LoanNode.Age, .GAI, .MS, .Loan} : Finset LoanNode),
          (loanModel.cpt v x) (x v)) = _
        simp only [Finset.prod_insert (by decide : LoanNode.Age ∉ ({.GAI, .MS, .Loan} : Finset _)),
          Finset.prod_insert (by decide : LoanNode.GAI ∉ ({.MS, .Loan} : Finset _)),
          Finset.prod_insert (by decide : LoanNode.MS ∉ ({.Loan} : Finset _)),
          Finset.prod_singleton, mul_assoc]
        have hL : loanModel.cpt .Loan x = boolPMF (3 / 5) (nnreal_div_le_one (by norm_num)) := by
          simp [loanModel, hAge, hGAI]
        rw [hL]
      have hsplit : (∑ x : LoanNode → Bool with σ₀.SatisfiedBy x, loanModel.jointPMF x) =
          (∑ x : LoanNode → Bool with σ₀.SatisfiedBy x ∧ x .Loan = true, loanModel.jointPMF x) +
          (∑ x : LoanNode → Bool with σ₀.SatisfiedBy x ∧ x .Loan = false,
            loanModel.jointPMF x) := by
        rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun x : LoanNode → Bool ↦ σ₀.SatisfiedBy x))
          (fun x ↦ x .Loan = true)]
        congr 1
        · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext x; simp
        · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
      have hupd_σ₀ : ∀ (x : LoanNode → Bool) (b : Bool),
          σ₀.SatisfiedBy x → σ₀.SatisfiedBy (Function.update x .Loan b) := by
        intro x b hx
        rw [PartialContext.satisfiedBy_iff] at hx ⊢
        intro v val hv
        cases v with
        | Age => rw [Function.update_of_ne (by decide)]; exact hx .Age val hv
        | GAI => rw [Function.update_of_ne (by decide)]; exact hx .GAI val hv
        | MS => cases hv
        | Loan => cases hv
      have hfalse_eq : (∑ x : LoanNode → Bool with σ₀.SatisfiedBy x ∧ x .Loan = false,
          loanModel.jointPMF x) =
          (2 / 5 : ℝ≥0∞) * (3 / 5 : ℝ≥0∞)⁻¹ *
            (∑ x : LoanNode → Bool with σ₀.SatisfiedBy x ∧ x .Loan = true,
              loanModel.jointPMF x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun x _ ↦ Function.update x .Loan true) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨hupd_σ₀ x true hx.1, by simp⟩
        · intro x₁ h1 x₂ h2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          funext v
          cases v with
          | Loan => exact h1.2.trans h2.2.symm
          | Age =>
            simpa [Function.update_of_ne (by decide : LoanNode.Age ≠ .Loan)] using congrFun heq .Age
          | GAI =>
            simpa [Function.update_of_ne (by decide : LoanNode.GAI ≠ .Loan)] using congrFun heq .GAI
          | MS =>
            simpa [Function.update_of_ne (by decide : LoanNode.MS ≠ .Loan)] using congrFun heq .MS
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨Function.update y .Loan false, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hupd_σ₀ y false hy.1, by simp⟩
          · funext v
            cases v with
            | Loan => simp [hy.2]
            | Age => simp
            | GAI => simp
            | MS => simp
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hupd_sat : σ₀.SatisfiedBy (Function.update x .Loan true) :=
            hupd_σ₀ x true hx.1
          rw [hfactor_x x hx.1, hfactor_x _ hupd_sat, hx.2, Function.update_self]
          have hpre_eq : loanModel.cpt .Age (Function.update x .Loan true)
                (Function.update x .Loan true .Age) *
              loanModel.cpt .GAI (Function.update x .Loan true)
                (Function.update x .Loan true .GAI) *
              loanModel.cpt .MS (Function.update x .Loan true)
                (Function.update x .Loan true .MS) =
              loanModel.cpt .Age x (x .Age) * loanModel.cpt .GAI x (x .GAI) *
                loanModel.cpt .MS x (x .MS) := by
            simp [loanModel]
          rw [hpre_eq]
          have hb_t : boolPMF (3 / 5) (nnreal_div_le_one (by norm_num)) true =
              (3 / 5 : ℝ≥0∞) := by
            simp [boolPMF_true]
          have hb_f : boolPMF (3 / 5) (nnreal_div_le_one (by norm_num)) false =
              (2 / 5 : ℝ≥0∞) := by
            simp only [boolPMF_false]
            have h25 : (1 : ℝ≥0) - 3 / 5 = 2 / 5 := by
              apply NNReal.coe_injective
              rw [NNReal.coe_sub (nnreal_div_le_one (by norm_num))]
              push_cast; norm_num
            rw [h25, ENNReal.coe_div (by norm_num)]
            simp
          rw [hb_t, hb_f]
          have h35_0 : (3 / 5 : ℝ≥0∞) ≠ 0 := by norm_num
          have h35_t : (3 / 5 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
          set P := loanModel.cpt .Age x (x .Age) * loanModel.cpt .GAI x (x .GAI) *
            loanModel.cpt .MS x (x .MS)
          calc P * (2 / 5 : ℝ≥0∞)
              = (2 / 5 : ℝ≥0∞) * (1 * P) := by ring
            _ = (2 / 5 : ℝ≥0∞) * (((3 / 5 : ℝ≥0∞)⁻¹ * (3 / 5 : ℝ≥0∞)) * P) := by
                rw [ENNReal.inv_mul_cancel h35_0 h35_t]
            _ = (2 / 5 : ℝ≥0∞) * (3 / 5 : ℝ≥0∞)⁻¹ * (P * (3 / 5 : ℝ≥0∞)) := by ring
      rw [hsplit, hfalse_eq]
      let S := ∑ x : LoanNode → Bool with σ₀.SatisfiedBy x ∧ x .Loan = true, loanModel.jointPMF x
      change S = (3 / 5 : ℝ≥0∞) * (S + (2 / 5 : ℝ≥0∞) * (3 / 5 : ℝ≥0∞)⁻¹ * S)
      have h35_0 : (3 / 5 : ℝ≥0∞) ≠ 0 := by norm_num
      have h35_t : (3 / 5 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
      have hcoeff : (3 / 5 : ℝ≥0∞) * (1 + (2 / 5 : ℝ≥0∞) * (3 / 5 : ℝ≥0∞)⁻¹) = 1 := by
        rw [mul_add, mul_one, ← mul_assoc, mul_comm (3 / 5 : ℝ≥0∞) (2 / 5 : ℝ≥0∞), mul_assoc,
          ENNReal.mul_inv_cancel h35_0 h35_t, mul_one, ← ENNReal.add_div]
        have h5 : (3 : ℝ≥0∞) + 2 = 5 := by norm_num
        rw [h5]
        exact ENNReal.div_self (by norm_num) (by norm_num)
      calc S = 1 * S := (one_mul S).symm
        _ = (3 / 5 : ℝ≥0∞) * (1 + (2 / 5 : ℝ≥0∞) * (3 / 5 : ℝ≥0∞)⁻¹) * S := by rw [hcoeff]
        _ = (3 / 5 : ℝ≥0∞) * (S + (2 / 5 : ℝ≥0∞) * (3 / 5 : ℝ≥0∞)⁻¹ * S) := by ring
    rw [CausalModel.condProb_eq_div]
    have hden_ne_top : (∑ x : LoanNode → Bool with σ₀.SatisfiedBy x, loanModel.jointPMF x) ≠ ∞ := by
      apply ne_of_lt
      calc (∑ x with σ₀.SatisfiedBy x, loanModel.jointPMF x)
          ≤ ∑ _ : LoanNode → Bool, (1 : ℝ≥0∞) :=
            le_trans (Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ bot_le))
              (Finset.sum_le_sum (fun _ _ ↦ PMF.coe_le_one _ _))
        _ = (Fintype.card (LoanNode → Bool) : ℝ≥0∞) := by simp
        _ < ∞ := ENNReal.natCast_lt_top _
    rw [hnum, ENNReal.mul_div_cancel_right hpos0 hden_ne_top]
  have hcond_dec : ∀ (P : (LoanNode → Bool) → Prop) {dP1 dP2 : DecidablePred P}
      {dB1 dB2 : DecidableEq Bool},
      @CausalModel.condProb _ _ _ _ _ _ loanModel P dP1 .Loan true dB1 =
        @CausalModel.condProb _ _ _ _ _ _ loanModel P dP2 .Loan true dB2 := by
    intro P dP1 dP2 dB1 dB2
    simp only [CausalModel.condProb_eq_div]
    congr 1 <;> refine Finset.sum_congr ?_ (fun _ _ ↦ rfl) <;> (ext x; simp)
  have hdag : loanModel.dag = loanGraph := rfl
  have hderiv : CausalTNDPQDeriv loanModel .Loan σ₁ true (3 / 5) := by
    have hbase : CausalTNDPQDeriv loanModel .Loan σ₀ true (3 / 5) :=
      .ground (by rw [PartialContext.mem_varSet_iff]; simp [σ₀]) hpos0
        ((hcond_dec σ₀.SatisfiedBy).trans hval0)
    exact .weakening hbase (by rw [PartialContext.mem_varSet_iff]; simp [σ₀])
      (by rw [PartialContext.mem_varSet_iff]; simp [σ₀])
      (by rw [hdag, hvar]; exact loan_weakening_admissible.2.1) hpos1
  exact ⟨hderiv, hval0, (hcond_dec σ₁.SatisfiedBy).trans (causalTNDPQ_sound loanModel hderiv)⟩

end PaperWorkedExamples

end Papers.arxiv_2507_14650
