/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kord Eickmeyer, Georg Schindling, "Deciding
   Sparseness of Regular Languages of Finite Trees and Infinite Words", arXiv:2507.03465,
   https://arxiv.org/abs/2507.03465. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03465.TreeDefs
public import Papers.arxiv_2507_03465.TreeMonkey
public import Papers.arxiv_2507_03465.TreeSparseness
public import Papers.arxiv_2507_03465.TreeDecidable
public import Papers.arxiv_2507_03465.TreeApplications
public import Papers.arxiv_2507_03465.OmegaPrelims
public import Papers.arxiv_2507_03465.InfixComplete
public import Papers.arxiv_2507_03465.InfiniteWords

/-!
# Concrete Non-Degenerate Witnesses

This module provides non-degenerate intended-domain witnesses (over two-letter alphabets `Fin 2`
and nontrivial state spaces `Bool`, `Fin 3`) demonstrating joint non-vacuity of the main theorems
and structures in `Papers.arxiv_2507_03465`:

* `witness_tree_sparse_and_dense`: reduced complete deterministic tree automata over `Fin 2`
  inhabiting `thm_tree_condition`, `thm_koga_trees`, `remark_tree_density_one`, and
  `cor_trees_decidable_sparse`/`cor_trees_decidable_dense`.
* `witness_unranked_tree_sparse`: a nontrivial regular sparse language of unranked trees over
  `Fin 2` inhabiting `thm_unranked_trees`.
* `witness_dfa_infix_complete`: reachable 2-state DFAs over `Fin 2` inhabiting
  `lem_infixautomaton` and `cor_infix_complete_decidable` (both positive and negative cases).
* `witness_buchi_infwords`: nontrivial 2-state Büchi automata over `Fin 2` inhabiting
  `thm_infwords`, `thm_infwords_counterexample_cylinder`, and `cor_infwords_decidable_buchi`
  (both positive-measure and measure-zero cases).
* `witness_markov_recurrence`: a 2-state Markov chain over `Bool` inhabiting `thm_recurrent` and
  `cor_markovrecurr`.
-/

public section

namespace Papers.arxiv_2507_03465

open Cslib Cslib.Automata Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Computability ENNReal

/-! ### Witness 1: Tree Automata (`thm_tree_condition`, `remark_tree_density_one`) -/

/-- A 2-state deterministic tree automaton over `Fin 2` accepting nonempty binary trees in which
every node has label `0`. -/
def detTreeNoOne : DetTreeAutomaton (Fin 2) Bool where
  delta l r a := decide (a = 0 ∧ l ≠ some false ∧ r ≠ some false)
  accept := {true}

theorem witness_tree_sparse_and_dense :
    detTreeNoOne.IsReduced ∧
    BinaryTree.node 0 .nil .nil ∈ detTreeNoOne.language ∧
    BinaryTree.node 1 .nil .nil ∉ detTreeNoOne.language ∧
    IsSparseTreeLang detTreeNoOne.language ∧
    (∃ S : BinaryTree (Fin 2), { T : BinaryTree (Fin 2) | IsSubtree S T } ⊆
      detTreeNoOne.languageᶜ) ∧
    detTreeNoOne.compl.IsReduced ∧
    HasAsymptoticDensity detTreeNoOne.compl.language 1 := by
  have hred : detTreeNoOne.IsReduced := by
    rw [DetTreeAutomaton.isReduced_iff]
    intro q
    cases q with
    | false => exact ⟨.node 1 .nil .nil, by simp [detTreeNoOne]⟩
    | true => exact ⟨.node 0 .nil .nil, by simp [detTreeNoOne]⟩
  have h0 : BinaryTree.node 0 .nil .nil ∈ detTreeNoOne.language := by
    rw [DetTreeAutomaton.mem_language_iff]
    exact ⟨true, rfl, by simp [detTreeNoOne]⟩
  have h1 : BinaryTree.node 1 .nil .nil ∉ detTreeNoOne.language := by
    rw [DetTreeAutomaton.mem_language_iff]
    rintro ⟨q, hq, hev⟩
    have hqt : q = true := hq
    subst hqt
    simp [detTreeNoOne] at hev
  have hsink : detTreeNoOne.IsSink ({false} : Set Bool) := by
    rw [DetTreeAutomaton.isSink_iff]
    intro q hq q' a
    have hqf : q = false := hq
    subst hqf
    simp [detTreeNoOne]
  have hdisj : Disjoint ({false} : Set Bool) detTreeNoOne.accept := by
    rw [Set.disjoint_left]
    intro q hq hacc
    have hqf : q = false := hq
    have hqt : q = true := hacc
    exact Bool.false_ne_true (hqf.symm.trans hqt)
  have hsparse : IsSparseTreeLang detTreeNoOne.language :=
    ((thm_tree_condition detTreeNoOne hred).out 1 3 rfl rfl).mpr
      ⟨{false}, ⟨false, rfl⟩, hsink, hdisj⟩
  have hforb : ∃ S : BinaryTree (Fin 2),
      { T : BinaryTree (Fin 2) | IsSubtree S T } ⊆ detTreeNoOne.languageᶜ :=
    ((thm_tree_condition detTreeNoOne hred).out 1 2 rfl rfl).mp hsparse
  have hred_c : detTreeNoOne.compl.IsReduced :=
    (DetTreeAutomaton.isReduced_compl_iff detTreeNoOne).mpr hred
  have hsink_c : detTreeNoOne.compl.IsSink ({false} : Set Bool) := by
    rw [DetTreeAutomaton.isSink_iff]
    intro q hq q' a
    have hqf : q = false := hq
    subst hqf
    simp [detTreeNoOne]
  have hsub_c : ({false} : Set Bool) ⊆ detTreeNoOne.compl.accept := by
    intro q hq
    have hqf : q = false := hq
    subst hqf
    simp [detTreeNoOne]
  have hdense : HasAsymptoticDensity detTreeNoOne.compl.language 1 :=
    ((remark_tree_density_one detTreeNoOne.compl hred_c).out 1 3 rfl rfl).mpr
      ⟨{false}, ⟨false, rfl⟩, hsink_c, hsub_c⟩
  exact ⟨hred, h0, h1, hsparse, hforb, hred_c, hdense⟩

/-! ### Witness 2: Unranked Trees (`thm_unranked_trees`) -/

/-- A 3-state deterministic tree automaton over `Fin 2` recognizing Knuth encodings `T^♭` of
unranked trees whose nodes are all labelled `0`. -/
private def detUnrankedNoOne : DetTreeAutomaton (Fin 2) (Fin 3) where
  delta l r a :=
    if a = 1 ∨ l = some 2 ∨ r = some 2 then 2
    else if r = none then 0
    else 1
  accept := {0}

/-- Unranked trees over `Fin 2` whose Knuth encoding has all labels equal to `0`. -/
def unrankedNoOne : Set (UnrankedTree (Fin 2)) :=
  { t | t.toBinary ∈ detUnrankedNoOne.language }

theorem witness_unranked_tree_sparse :
    IsRegularUnrankedTreeLang unrankedNoOne ∧
    UnrankedTree.node 0 [] ∈ unrankedNoOne ∧
    UnrankedTree.node 1 [] ∉ unrankedNoOne ∧
    IsSparseUnrankedTreeLang unrankedNoOne := by
  have himg : UnrankedTree.toBinary '' unrankedNoOne = detUnrankedNoOne.language := by
    ext b
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hb
      cases b with
      | nil =>
        rw [DetTreeAutomaton.mem_language_iff] at hb
        obtain ⟨_, _, hev⟩ := hb
        simp at hev
      | node a l r =>
        have hr_nil : r = .nil := by
          by_contra hr_ne
          rw [DetTreeAutomaton.mem_language_iff] at hb
          obtain ⟨q₀, hq₀, hev⟩ := hb
          have hq0 : q₀ = 0 := hq₀
          subst hq0
          cases hr_ev : detUnrankedNoOne.eval r with
          | none => exact hr_ne (detUnrankedNoOne.eval_eq_none_iff.mp hr_ev)
          | some q =>
            rw [DetTreeAutomaton.eval_node, hr_ev] at hev
            simp only [detUnrankedNoOne, Option.some.injEq] at hev
            split_ifs at hev <;> simp at *
        subst hr_nil
        refine ⟨UnrankedTree.node a (UnrankedTree.binaryToForest l), ?_, ?_⟩
        · change (UnrankedTree.node a (UnrankedTree.binaryToForest l)).toBinary ∈
            detUnrankedNoOne.language
          simpa [UnrankedTree.forestToBinary_binaryToForest] using hb
        · simp [UnrankedTree.forestToBinary_binaryToForest]
  have hreg : IsRegularUnrankedTreeLang unrankedNoOne := by
    rw [isRegularUnrankedTreeLang_iff, himg]
    exact DetTreeAutomaton.isRegularTreeLang_of_det detUnrankedNoOne
  have h0 : UnrankedTree.node 0 [] ∈ unrankedNoOne := by
    change (UnrankedTree.node (0 : Fin 2) []).toBinary ∈ detUnrankedNoOne.language
    rw [DetTreeAutomaton.mem_language_iff]
    exact ⟨0, rfl, by simp [detUnrankedNoOne]⟩
  have h1 : UnrankedTree.node 1 [] ∉ unrankedNoOne := by
    change (UnrankedTree.node (1 : Fin 2) []).toBinary ∉ detUnrankedNoOne.language
    rw [DetTreeAutomaton.mem_language_iff]
    rintro ⟨q, hq, hev⟩
    have hq0 : q = 0 := hq
    subst hq0
    simp [detUnrankedNoOne] at hev
  have heval_two_of_sub : ∀ {S T : BinaryTree (Fin 2)},
      detUnrankedNoOne.eval S = some 2 → IsSubtree S T → detUnrankedNoOne.eval T = some 2 := by
    intro S T hS hsub
    induction hsub with
    | refl => exact hS
    | left _ ih =>
      rw [DetTreeAutomaton.eval_node, ih]
      simp [detUnrankedNoOne]
    | right _ ih =>
      rw [DetTreeAutomaton.eval_node, ih]
      simp [detUnrankedNoOne]
  have hforb : ∀ T ∈ unrankedNoOne, ¬ UnrankedTree.IsSubtree (UnrankedTree.node 1 []) T := by
    intro T hT hsub
    obtain ⟨r, hr⟩ := (UnrankedTree.isSubtree_iff_exists_right_subtree (1 : Fin 2) [] T).mp hsub
    have hS2 : detUnrankedNoOne.eval (.node (1 : Fin 2) (UnrankedTree.forestToBinary []) r) =
        some 2 := by
      rw [DetTreeAutomaton.eval_node]
      simp [detUnrankedNoOne]
    have hT2 : detUnrankedNoOne.eval T.toBinary = some 2 := heval_two_of_sub hS2 hr
    obtain ⟨q, hq, hT0⟩ := (DetTreeAutomaton.mem_language_iff _).mp hT
    have hq0 : q = 0 := hq
    subst hq0
    rw [hT2] at hT0
    simp at hT0
  have hsparse : IsSparseUnrankedTreeLang unrankedNoOne :=
    (thm_unranked_trees hreg).mpr ⟨UnrankedTree.node 1 [], hforb⟩
  exact ⟨hreg, h0, h1, hsparse⟩

/-! ### Witness 3: DFA Infix Completeness (`lem_infixautomaton`, `cor_infix_complete_decidable`) -/

/-- A 2-state reachable DFA over `Fin 2` accepting words that end with `1`. -/
def dfaEndsWithOne : DA.FinAcc Bool (Fin 2) where
  tr _ a := decide (a = 1)
  start := false
  accept := {true}

/-- A 2-state reachable DFA over `Fin 2` accepting words containing no `1`. -/
def dfaNoOne : DA.FinAcc Bool (Fin 2) where
  tr q a := q && decide (a = 0)
  start := true
  accept := {true}

theorem witness_dfa_infix_complete :
    DfaAllReachable dfaEndsWithOne.toDA ∧
    [(1 : Fin 2)] ∈ Acceptor.language dfaEndsWithOne ∧
    [(0 : Fin 2)] ∉ Acceptor.language dfaEndsWithOne ∧
    IsInfixComplete (Acceptor.language dfaEndsWithOne) ∧
    DfaAllReachable dfaNoOne.toDA ∧
    [(0 : Fin 2)] ∈ Acceptor.language dfaNoOne ∧
    [(1 : Fin 2)] ∉ Acceptor.language dfaNoOne ∧
    ¬ IsInfixComplete (Acceptor.language dfaNoOne) := by
  have hreach1 : DfaAllReachable dfaEndsWithOne.toDA := by
    rw [dfaAllReachable_iff]
    intro q
    cases q with
    | false => exact dfaReach_refl _ _
    | true => exact dfaReach_iff.mpr ⟨[1], by simp [dfaEndsWithOne, FLTS.mtr]⟩
  have hmem1 : [(1 : Fin 2)] ∈ Acceptor.language dfaEndsWithOne := by
    rw [Acceptor.mem_language]
    change dfaEndsWithOne.mtr dfaEndsWithOne.start [1] ∈ dfaEndsWithOne.accept
    simp [dfaEndsWithOne, FLTS.mtr]
  have hnot1 : [(0 : Fin 2)] ∉ Acceptor.language dfaEndsWithOne := by
    rw [Acceptor.mem_language]
    change dfaEndsWithOne.mtr dfaEndsWithOne.start [0] ∉ dfaEndsWithOne.accept
    simp [dfaEndsWithOne, FLTS.mtr]
  have hclass1 : dfaClass dfaEndsWithOne.toDA true = Set.univ := by
    ext q
    simp only [mem_dfaClass_iff, dfaCommunicates_iff, Set.mem_univ, iff_true]
    cases q with
    | false =>
      exact ⟨dfaReach_iff.mpr ⟨[0], by simp [dfaEndsWithOne, FLTS.mtr]⟩,
        dfaReach_iff.mpr ⟨[1], by simp [dfaEndsWithOne, FLTS.mtr]⟩⟩
    | true => exact ⟨dfaReach_refl _ _, dfaReach_refl _ _⟩
  have hinc1 : IsInfixComplete (Acceptor.language dfaEndsWithOne) := by
    rw [(lem_infixautomaton dfaEndsWithOne hreach1).1]
    refine ⟨Set.univ, isClosedDfaClass_iff.mpr ⟨⟨true, hclass1.symm⟩, fun _ _ _ => trivial⟩,
      true, trivial, rfl⟩
  have hreach2 : DfaAllReachable dfaNoOne.toDA := by
    rw [dfaAllReachable_iff]
    intro q
    cases q with
    | true => exact dfaReach_refl _ _
    | false => exact dfaReach_iff.mpr ⟨[1], by simp [dfaNoOne, FLTS.mtr]⟩
  have hmem2 : [(0 : Fin 2)] ∈ Acceptor.language dfaNoOne := by
    rw [Acceptor.mem_language]
    change dfaNoOne.mtr dfaNoOne.start [0] ∈ dfaNoOne.accept
    simp [dfaNoOne, FLTS.mtr]
  have hnot2 : [(1 : Fin 2)] ∉ Acceptor.language dfaNoOne := by
    rw [Acceptor.mem_language]
    change dfaNoOne.mtr dfaNoOne.start [1] ∉ dfaNoOne.accept
    simp [dfaNoOne, FLTS.mtr]
  have hnotinc2 : ¬ IsInfixComplete (Acceptor.language dfaNoOne) := by
    rw [(lem_infixautomaton dfaNoOne hreach2).1]
    rintro ⟨C, hC, q, hqC, hqAcc⟩
    have hqt : q = true := hqAcc
    subst hqt
    have hfalseC : false ∈ C := by
      have h := (isClosedDfaClass_iff.mp hC).2 true hqC (1 : Fin 2)
      simpa [dfaNoOne] using h
    obtain ⟨w, hw⟩ := dfaReach_iff.mp (dfaReach_symm_of_isClosedDfaClass hC hfalseC hqC)
    have htrap : ∀ u : List (Fin 2), dfaNoOne.mtr false u = false := by
      intro u
      induction u with
      | nil => rfl
      | cons a rest ih => simpa [dfaNoOne, FLTS.mtr] using ih
    rw [htrap w] at hw
    exact Bool.false_ne_true hw
  exact ⟨hreach1, hmem1, hnot1, hinc1, hreach2, hmem2, hnot2, hnotinc2⟩

/-! ### Witness 4: Büchi Automata and Theorem 4.4 (`thm_infwords`) -/

/-- A 2-state Büchi automaton over `Fin 2` accepting ω-words with infinitely many `1`s. -/
def buchiInfManyOnes : NA.Buchi Bool (Fin 2) where
  Tr _ a q' := q' = decide (a = 1)
  start := {false}
  accept := {true}

/-- A 2-state Büchi automaton over `Fin 2` accepting only the all-`0` ω-word. -/
def buchiAllZeros : NA.Buchi Bool (Fin 2) where
  Tr q a q' := q = true ∧ a = 0 ∧ q' = true
  start := {true}
  accept := {true}

theorem witness_buchi_infwords :
    ωSequence.const (1 : Fin 2) ∈ ωAcceptor.language buchiInfManyOnes ∧
    ωSequence.const (0 : Fin 2) ∉ ωAcceptor.language buchiInfManyOnes ∧
    0 < bernoulliWordMeasure (Fin 2) (omegaLangEvent (ωAcceptor.language buchiInfManyOnes)) ∧
    (∃ x : List (Fin 2), bernoulliWordMeasure (Fin 2)
      (cylinderOfPrefix x \ omegaLangEvent (ωAcceptor.language buchiInfManyOnes)) = 0) ∧
    ωSequence.const (0 : Fin 2) ∈ ωAcceptor.language buchiAllZeros ∧
    ωSequence.const (1 : Fin 2) ∉ ωAcceptor.language buchiAllZeros ∧
    bernoulliWordMeasure (Fin 2) (omegaLangEvent (ωAcceptor.language buchiAllZeros)) = 0 := by
  have h1_in : ωSequence.const (1 : Fin 2) ∈ ωAcceptor.language buchiInfManyOnes := by
    rw [ωAcceptor.mem_language]
    refine ⟨⟨fun n => decide (0 < n)⟩, ⟨rfl, fun n => ?_⟩, ?_⟩
    · change decide (0 < n + 1) = decide ((1 : Fin 2) = 1)
      simp
    · rw [Filter.frequently_atTop]
      intro N
      exact ⟨N + 1, by omega, by simp [buchiInfManyOnes]⟩
  have h0_out : ωSequence.const (0 : Fin 2) ∉ ωAcceptor.language buchiInfManyOnes := by
    rw [ωAcceptor.mem_language]
    rintro ⟨ss, ⟨_, htr⟩, hinf⟩
    rw [Filter.frequently_atTop] at hinf
    obtain ⟨n, hn1, hnAcc⟩ := hinf 1
    cases n with
    | zero => omega
    | succ m =>
      have hstep : ss (m + 1) = decide ((0 : Fin 2) = 1) := htr m
      have htrue : ss (m + 1) = true := hnAcc
      rw [htrue] at hstep
      simp at hstep
  have hreg1 : (ωAcceptor.language buchiInfManyOnes).IsRegular :=
    ωLanguage.isRegular_iff.mpr ⟨Bool, inferInstance, buchiInfManyOnes, rfl⟩
  have hpos1 : 0 < bernoulliWordMeasure (Fin 2)
      (omegaLangEvent (ωAcceptor.language buchiInfManyOnes)) := by
    rw [thm_infwords hreg1]
    have hrich_exists : ∃ ξ : ωSequence (Fin 2), IsRich ξ := by
      by_contra hno
      push Not at hno
      have h1 : bernoulliWordMeasure (Fin 2) Set.univ = 1 := measure_univ
      have h0 : bernoulliWordMeasure (Fin 2) Set.univ = 0 :=
        measure_mono_null (fun ξ _ => hno (ξ : ωSequence (Fin 2))) bernoulliWordMeasure_not_isRich
      rw [h1] at h0
      exact one_ne_zero h0
    obtain ⟨ξ, hξrich⟩ := hrich_exists
    refine ⟨ξ, ?_, hξrich⟩
    rw [ωAcceptor.mem_language]
    let ss : ωSequence Bool := ⟨fun n => match n with | 0 => false | m + 1 => decide (ξ m = 1)⟩
    refine ⟨ss, ⟨rfl, fun n => rfl⟩, ?_⟩
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk⟩ := hasFactor_iff.mp ((isRich_iff.mp hξrich) (List.replicate N 0 ++ [1]))
    have h1eq : ξ (k + N) = 1 := by
      have h := hk ⟨N, by simp⟩
      simpa using h
    refine ⟨k + N + 1, by omega, ?_⟩
    change decide (ξ (k + N) = 1) = true
    simp [h1eq]
  have hcyl1 : ∃ x : List (Fin 2), bernoulliWordMeasure (Fin 2)
      (cylinderOfPrefix x \ omegaLangEvent (ωAcceptor.language buchiInfManyOnes)) = 0 :=
    (thm_infwords_counterexample_cylinder hreg1).mp hpos1
  have h0_in : ωSequence.const (0 : Fin 2) ∈ ωAcceptor.language buchiAllZeros := by
    rw [ωAcceptor.mem_language]
    refine ⟨ωSequence.const true, ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩, ?_⟩
    rw [Filter.frequently_atTop]
    intro N
    exact ⟨N, le_rfl, rfl⟩
  have h1_out : ωSequence.const (1 : Fin 2) ∉ ωAcceptor.language buchiAllZeros := by
    rw [ωAcceptor.mem_language]
    rintro ⟨ss, ⟨_, htr⟩, _⟩
    have h0 := (htr 0).2.1
    change (1 : Fin 2) = 0 at h0
    simp at h0
  have hreg2 : (ωAcceptor.language buchiAllZeros).IsRegular :=
    ωLanguage.isRegular_iff.mpr ⟨Bool, inferInstance, buchiAllZeros, rfl⟩
  have hzero2 : bernoulliWordMeasure (Fin 2)
      (omegaLangEvent (ωAcceptor.language buchiAllZeros)) = 0 := by
    by_contra hne
    have hpos : 0 < bernoulliWordMeasure (Fin 2)
        (omegaLangEvent (ωAcceptor.language buchiAllZeros)) := pos_iff_ne_zero.mpr hne
    obtain ⟨ξ, hξL, hξrich⟩ := (thm_infwords hreg2).mp hpos
    rw [ωAcceptor.mem_language] at hξL
    obtain ⟨ss, ⟨_, htr⟩, _⟩ := hξL
    obtain ⟨k, hk⟩ := hasFactor_iff.mp ((isRich_iff.mp hξrich) [1])
    have hk1 : ξ k = 1 := by simpa using hk ⟨0, by simp⟩
    have hk0 : ξ k = 0 := (htr k).2.1
    rw [hk1] at hk0
    simp at hk0
  exact ⟨h1_in, h0_out, hpos1, hcyl1, h0_in, h1_out, hzero2⟩

/-! ### Witness 5: Markov Chain Recurrence (`thm_recurrent`, `cor_markovrecurr`) -/

theorem witness_markov_recurrence :
    let κ := dfaMarkovKernel dfaEndsWithOne.toDA
    κ.IsClosedSet (κ.communicatingClass true) ∧
    κ.IsRecurrent true ∧
    κ.IsRecurrent false ∧
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac false) κ),
      (∃ t : ℕ, ω t ∈ κ.communicatingClass true) → { t : ℕ | ω t = true }.Infinite := by
  intro κ
  have hcomm_univ : κ.communicatingClass true = Set.univ := by
    ext q
    rw [κ.mem_communicatingClass_iff, κ.communicates_def,
      dfaMarkovKernel_reaches_iff, dfaMarkovKernel_reaches_iff]
    simp only [Set.mem_univ, iff_true]
    cases q with
    | false =>
      exact ⟨dfaReach_iff.mpr ⟨[0], by simp [dfaEndsWithOne, FLTS.mtr]⟩,
        dfaReach_iff.mpr ⟨[1], by simp [dfaEndsWithOne, FLTS.mtr]⟩⟩
    | true => exact ⟨dfaReach_refl _ _, dfaReach_refl _ _⟩
  have hclosed : κ.IsClosedSet (κ.communicatingClass true) := by
    rw [κ.isClosedSet_iff_forall_reaches_mem, hcomm_univ]
    intro _ _ _ _
    trivial
  have hrec_t : κ.IsRecurrent true :=
    thm_recurrent κ hclosed (by rw [hcomm_univ]; trivial)
  have hrec_f : κ.IsRecurrent false :=
    thm_recurrent κ hclosed (by rw [hcomm_univ]; trivial)
  have hae := cor_markovrecurr_ae κ (Measure.dirac false) (i := true) hclosed
    (by rw [hcomm_univ]; trivial)
  exact ⟨hclosed, hrec_t, hrec_f, hae⟩

end Papers.arxiv_2507_03465
