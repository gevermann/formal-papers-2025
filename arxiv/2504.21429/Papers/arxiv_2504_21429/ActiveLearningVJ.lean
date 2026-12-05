module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Aristote, "Active Learning of
   Upward-Closed Sets of Words", arXiv:2504.21429, https://arxiv.org/abs/2504.21429, DOI:
   https://doi.org/10.4230/LIPIcs.CALCO.2025.16. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21429.ActiveLearning
public import Papers.arxiv_2504_21429.RewritingVJ

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# Section 4: Generalized Valk–Jantzen for Words via Active Learning

This file formalizes Section 4 (`main.tex` lines 713–815) of Aristote (2025):

1. `minStrictlyIncPathsToAccept`: computable enumeration of all minimal strictly increasing paths
   from the initial state to an accepting state of a `FinQOAutomaton α`, together with proofs that
   they form a finite basis of the recognized language (`minStrictlyIncPathsToAccept_isBasis`,
   formalizing both Step 1 of `thm:generalized-vg-words-automaton` and the basis-extraction remark
   at `main.tex` lines 803–805).
2. `boundaryStarProducts`: computable enumeration of the `*`-products
   $\Sigma_0^* \sigma_1^? \Sigma_1^* \cdots \sigma_n^? \Sigma_n^*$ along strictly increasing paths
   to non-accepting states one transition away from acceptance, proved to cover $(L(A))^c$ exactly
   when $L(A) \neq \emptyset$ (`boundaryStarProducts_sound`, `boundaryStarProducts_complete`).
3. `qomatOfStarProductOracle`: computable implementation of a `QOMAT α U` from a `*`-product
   intersection oracle (including the $L(A) = \emptyset$ edge case).
4. **Theorem `thm:generalized-vg-words-automaton`** (`learnMinimalQOAutomatonFromStarOracle`,
   `learnMinimalQOAutomatonFromStarOracle_spec`): computing the minimal quasi-ordered automaton
   recognizing $U$ from a `*`-product intersection oracle.
5. **Active-learning proof of `corollary:generalized-vg-words`**
   (`minimalBasisWordsViaActiveLearning`, `minimalBasisWordsViaActiveLearning_isMinimalBasis`):
   extracting a minimal finite basis of $U$ from the learned minimal quasi-ordered automaton.

## References

* Q. Aristote, *Active Learning of Upward-Closed Sets of Words*, CALCO 2025 / arXiv:2504.21429.
-/

public section

namespace Papers.arxiv_2504_21429

universe u

variable {α : Type u}

/-! ### Auxiliary order & path lemmas for minimal `FinQOAutomaton`s -/

/-- Antisymmetry of `A.order.leBool` on a minimal `FinQOAutomaton`. -/
private lemma finQO_antisymm [Preorder α] (A : FinQOAutomaton α)
    (hMin : DFAIsMinimal A.toFinDFA.toDFA) {q₁ q₂ : Fin A.toFinDFA.numStates}
    (h12 : A.order.leBool q₁ q₂ = true) (h21 : A.order.leBool q₂ q₁ = true) : q₁ = q₂ := by
  have hMinQO : DFAIsMinimal A.toQOAutomaton.toDFA :=
    (FinQOAutomaton.toQOAutomaton_isMinimal_iff A).mpr hMin
  have hAnti := (minimal_qo_automata_structure A.toQOAutomaton hMinQO).1
  have hEq : (⟨q₁⟩ : A.State) = ⟨q₂⟩ := hAnti h12 h21
  exact congrArg FinQOAutomaton.State.idx hEq

/-- Every state reached along a word from `q` is `≥ q` in `A.order.leBool`. -/
private lemma finQO_le_evalFrom [Preorder α] (A : FinQOAutomaton α)
    (q : Fin A.toFinDFA.numStates) (w : List α) :
    A.order.leBool q (A.toFinDFA.toDFA.evalFrom q w) = true := by
  have h := A.toQOAutomaton.le_evalFrom ⟨q⟩ w
  have hidx := FinQOAutomaton.toQOAutomaton_evalFrom_idx A ⟨q⟩ w
  change A.order.leBool q (A.toQOAutomaton.toDFA.evalFrom ⟨q⟩ w).idx = true at h
  rwa [hidx] at h

/-- Monotonicity of `evalFrom` in `A.order.leBool` on a `FinQOAutomaton`. -/
private lemma finQO_evalFrom_mono [Preorder α] (A : FinQOAutomaton α)
    {u v : List α} {q₁ q₂ : Fin A.toFinDFA.numStates}
    (huv : List.SublistForall₂ (· ≤ ·) u v) (hq : A.order.leBool q₁ q₂ = true) :
    A.order.leBool (A.toFinDFA.toDFA.evalFrom q₁ u) (A.toFinDFA.toDFA.evalFrom q₂ v) = true := by
  have h := A.toQOAutomaton.evalFrom_mono (q₁ := ⟨q₁⟩) (q₂ := ⟨q₂⟩) huv hq
  have h1 := FinQOAutomaton.toQOAutomaton_evalFrom_idx A ⟨q₁⟩ u
  have h2 := FinQOAutomaton.toQOAutomaton_evalFrom_idx A ⟨q₂⟩ v
  change A.order.leBool (A.toQOAutomaton.toDFA.evalFrom ⟨q₁⟩ u).idx
    (A.toQOAutomaton.toDFA.evalFrom ⟨q₂⟩ v).idx = true at h
  rwa [h1, h2] at h

/-- Number of non-loop transitions along the run of `w` starting at `q`. -/
private def countNonLoop [Preorder α] (A : FinQOAutomaton α) :
    Fin A.toFinDFA.numStates → List α → ℕ
  | _, [] => 0
  | q, a :: w =>
    (if A.toFinDFA.step q a = q then 0 else 1) + countNonLoop A (A.toFinDFA.step q a) w

/-- Along any run in a minimal `FinQOAutomaton`, the number of non-loop transitions is strictly
less than `A.toFinDFA.numStates`. -/
private lemma countNonLoop_lt_numStates [Preorder α] (A : FinQOAutomaton α)
    (hMin : DFAIsMinimal A.toFinDFA.toDFA) (q : Fin A.toFinDFA.numStates) (w : List α) :
    countNonLoop A q w < A.toFinDFA.numStates := by
  suffices h : ∀ (q : Fin A.toFinDFA.numStates) (w : List α),
      ∃ L : List (Fin A.toFinDFA.numStates),
        L.length = countNonLoop A q w + 1 ∧
        (∀ x ∈ L, A.order.leBool q x = true) ∧
        L.Nodup by
    obtain ⟨L, hLen, _, hNodup⟩ := h q w
    have hSub : ∀ x ∈ L, x ∈ List.finRange A.toFinDFA.numStates := fun x _ => List.mem_finRange x
    have hLe := List.Nodup.length_le_of_subset hNodup hSub
    rw [List.length_finRange, hLen] at hLe
    omega
  intro q w
  induction w generalizing q with
  | nil =>
    refine ⟨[q], rfl, ?_, List.nodup_singleton q⟩
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact A.order.leBool_refl x
  | cons a w ih =>
    simp only [countNonLoop]
    split_ifs with hloop
    · rw [hloop, Nat.zero_add]
      exact ih q
    · obtain ⟨L, hLen, hGe, hNodup⟩ := ih (A.toFinDFA.step q a)
      have hStepLe : A.order.leBool q (A.toFinDFA.step q a) = true := A.order.le_step_bool a q
      refine ⟨q :: L, by simp [hLen]; omega, ?_, List.nodup_cons.mpr ⟨?_, hNodup⟩⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact A.order.leBool_refl x
        · exact A.order.leBool_trans q _ x hStepLe (hGe x hx')
      · intro hqL
        have hBack : A.order.leBool (A.toFinDFA.step q a) q = true := hGe q hqL
        exact hloop (finQO_antisymm A hMin hBack hStepLe)

/-- Existence of a minimal letter `b ≤ a` inducing the same transition from `q` in a finite
quasi-ordered alphabet. -/
private lemma exists_min_letter_le [FinEnum α] [Preorder α]
    (A : FinQOAutomaton α) (q : Fin A.toFinDFA.numStates) (a : α) :
    ∃ b : α, b ≤ a ∧ A.toFinDFA.step q b = A.toFinDFA.step q a ∧
      ∀ c : α, A.toFinDFA.step q c = A.toFinDFA.step q a → c ≤ b → b ≤ c := by
  classical
  let S : Finset α :=
    Finset.univ.filter (fun b => b ≤ a ∧ A.toFinDFA.step q b = A.toFinDFA.step q a)
  have hS : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_rfl, rfl⟩⟩
  let downCard : α → ℕ := fun b => (Finset.univ.filter (fun c => c ≤ b)).card
  obtain ⟨b, hbS, hbMin⟩ := Finset.exists_min_image S downCard hS
  obtain ⟨_, hba, hstepb⟩ := Finset.mem_filter.mp hbS
  refine ⟨b, hba, hstepb, ?_⟩
  intro c hstepc hcb
  have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcb.trans hba, hstepc⟩
  have hSub : Finset.univ.filter (fun d => d ≤ c) ⊆ Finset.univ.filter (fun d => d ≤ b) := by
    intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ d, (Finset.mem_filter.mp hd).2.trans hcb⟩
  have hCardLe : downCard b ≤ downCard c := hbMin c hcS
  have hEqFinset : Finset.univ.filter (fun d => d ≤ c) = Finset.univ.filter (fun d => d ≤ b) :=
    Finset.eq_of_subset_of_card_le hSub hCardLe
  have hbIn : b ∈ Finset.univ.filter (fun d => d ≤ b) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ b, le_rfl⟩
  rw [← hEqFinset] at hbIn
  exact (Finset.mem_filter.mp hbIn).2

/-! ### Minimal strictly increasing paths to accepting states (`main.tex` lines 743–758, 803–805) -/

/-- Boolean predicate checking whether `a` is a minimal non-looping transition from state `q`
(`main.tex` lines 746–750). -/
def isMinTransition [FinEnum α] [Preorder α] [DecidableLE α]
    (A : FinQOAutomaton α) (q : Fin A.toFinDFA.numStates) (a : α) : Bool :=
  decide (A.toFinDFA.step q a ≠ q ∧
    ∀ b ∈ FinEnum.toList α, A.toFinDFA.step q b = A.toFinDFA.step q a → b ≤ a → a ≤ b)

/-- Depth-bounded enumeration of minimal strictly increasing paths from `q` to acceptance. -/
private def minIncPathsAux [FinEnum α] [Preorder α] [DecidableLE α]
    (A : FinQOAutomaton α) : ℕ → Fin A.toFinDFA.numStates → List (List α)
  | 0, q => if A.toFinDFA.acceptBool q then [[]] else []
  | d + 1, q =>
    (if A.toFinDFA.acceptBool q then [[]] else []) ++
    (FinEnum.toList α).flatMap fun a =>
      if isMinTransition A q a then
        (minIncPathsAux A d (A.toFinDFA.step q a)).map (a :: ·)
      else []

/-- Computable list of words labelling all minimal strictly increasing paths from `A.start` to an
accepting state (`main.tex` lines 743–758, 803–805). -/
def minStrictlyIncPathsToAccept [FinEnum α] [Preorder α] [DecidableLE α]
    (A : FinQOAutomaton α) : List (List α) :=
  minIncPathsAux A A.toFinDFA.numStates A.toFinDFA.start

private lemma minIncPathsAux_sound [FinEnum α] [Preorder α] [DecidableLE α]
    (A : FinQOAutomaton α) :
    ∀ (d : ℕ) (q : Fin A.toFinDFA.numStates) (w : List α),
      w ∈ minIncPathsAux A d q → w ∈ A.toFinDFA.toDFA.acceptsFrom q := by
  intro d
  induction d with
  | zero =>
    intro q w hw
    simp only [minIncPathsAux] at hw
    split_ifs at hw with hacc
    · simp only [List.mem_singleton] at hw
      subst hw
      rw [DFA.mem_acceptsFrom, DFA.evalFrom_nil, FinDFA.mem_toDFA_accept]
      exact hacc
    · cases hw
  | succ d ih =>
    intro q w hw
    simp only [minIncPathsAux, List.mem_append, List.mem_flatMap] at hw
    rcases hw with h0 | ⟨a, _, h1⟩
    · split_ifs at h0 with hacc
      · simp only [List.mem_singleton] at h0
        subst h0
        rw [DFA.mem_acceptsFrom, DFA.evalFrom_nil, FinDFA.mem_toDFA_accept]
        exact hacc
      · cases h0
    · split_ifs at h1 with hmin
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h1
        have hrec := ih (A.toFinDFA.step q a) u hu
        rw [DFA.mem_acceptsFrom, DFA.evalFrom_cons, FinDFA.toDFA_step]
        exact hrec
      · cases h1

/-- Every word in `minStrictlyIncPathsToAccept A` is accepted by `A`. -/
theorem minStrictlyIncPathsToAccept_subset_accepts [FinEnum α] [Preorder α] [DecidableLE α]
    (A : FinQOAutomaton α) {w : List α} (hw : w ∈ minStrictlyIncPathsToAccept A) :
    w ∈ A.toFinDFA.toDFA.accepts := by
  have h := minIncPathsAux_sound A A.toFinDFA.numStates A.toFinDFA.start w hw
  rwa [DFA.mem_accepts, DFA.eval, FinDFA.toDFA_start]

/-- Proposition characterizing words labelling minimal strictly increasing paths from `q` to an
accepting state. -/
private def IsMinIncPathToAccept [FinEnum α] [Preorder α] [DecidableLE α]
    (A : FinQOAutomaton α) : Fin A.toFinDFA.numStates → List α → Prop
  | q, [] => A.toFinDFA.acceptBool q = true
  | q, a :: w => isMinTransition A q a = true ∧ IsMinIncPathToAccept A (A.toFinDFA.step q a) w

private lemma mem_minIncPathsAux_of_isMinIncPath [FinEnum α] [Preorder α] [DecidableLE α]
    (A : FinQOAutomaton α) :
    ∀ (d : ℕ) (q : Fin A.toFinDFA.numStates) (u : List α),
      IsMinIncPathToAccept A q u → u.length ≤ d → u ∈ minIncPathsAux A d q := by
  intro d
  induction d with
  | zero =>
    intro q u hu hlen
    cases u with
    | nil =>
      change A.toFinDFA.acceptBool q = true at hu
      simp [minIncPathsAux, hu]
    | cons a u => simp at hlen
  | succ d ih =>
    intro q u hu hlen
    cases u with
    | nil =>
      change A.toFinDFA.acceptBool q = true at hu
      simp [minIncPathsAux, hu]
    | cons a u =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hlen
      obtain ⟨hmin, hrest⟩ := hu
      simp only [minIncPathsAux, List.mem_append, List.mem_flatMap]
      right
      refine ⟨a, FinEnum.mem_toList a, ?_⟩
      simp only [hmin, ↓reduceIte, List.mem_map]
      exact ⟨u, ih (A.toFinDFA.step q a) u hrest hlen, rfl⟩

private lemma countNonLoop_of_isMinIncPath [FinEnum α] [Preorder α] [DecidableLE α]
    (A : FinQOAutomaton α) :
    ∀ (q : Fin A.toFinDFA.numStates) (u : List α),
      IsMinIncPathToAccept A q u → countNonLoop A q u = u.length := by
  intro q u
  induction u generalizing q with
  | nil => intro _; rfl
  | cons a u ih =>
    rintro ⟨hmin, hrest⟩
    have hne : A.toFinDFA.step q a ≠ q := by
      simp only [isMinTransition, decide_eq_true_eq] at hmin
      exact hmin.1
    simp only [countNonLoop, hne, ↓reduceIte, List.length_cons]
    have h := ih (A.toFinDFA.step q a) hrest
    omega

private lemma exists_minIncPath_subword [FinEnum α] [Preorder α] [DecidableLE α]
    (A : FinQOAutomaton α) :
    ∀ (q : Fin A.toFinDFA.numStates) (w : List α),
      w ∈ A.toFinDFA.toDFA.acceptsFrom q →
        ∃ u : List α, List.SublistForall₂ (· ≤ ·) u w ∧ IsMinIncPathToAccept A q u := by
  intro q w
  induction w generalizing q with
  | nil =>
    intro hw
    rw [DFA.mem_acceptsFrom, DFA.evalFrom_nil, FinDFA.mem_toDFA_accept] at hw
    exact ⟨[], List.SublistForall₂.nil, hw⟩
  | cons a w ih =>
    intro hw
    have hw' : w ∈ A.toFinDFA.toDFA.acceptsFrom (A.toFinDFA.step q a) := by
      rw [DFA.mem_acceptsFrom, DFA.evalFrom_cons, FinDFA.toDFA_step] at hw
      exact hw
    by_cases hloop : A.toFinDFA.step q a = q
    · rw [hloop] at hw'
      obtain ⟨u, huv, hpath⟩ := ih q hw'
      exact ⟨u, List.SublistForall₂.cons_right huv, hpath⟩
    · obtain ⟨b, hba, hstep, hminb⟩ := exists_min_letter_le A q a
      obtain ⟨u, huv, hpath⟩ := ih (A.toFinDFA.step q a) hw'
      refine ⟨b :: u, List.SublistForall₂.cons hba huv, ?_, ?_⟩
      · simp only [isMinTransition, decide_eq_true_eq]
        refine ⟨hstep ▸ hloop, fun c _ hc hcb => hminb c (hc.trans hstep) hcb⟩
      · rwa [hstep]

/-- For every accepted word `w` of a minimal `FinQOAutomaton A`, there exists a word
`u ∈ minStrictlyIncPathsToAccept A` with `u ⪯* w` (`main.tex` lines 755–758). -/
theorem exists_minStrictlyIncPath_le [FinEnum α] [Preorder α] [DecidableLE α]
    (A : FinQOAutomaton α) (hMin : DFAIsMinimal A.toFinDFA.toDFA)
    {w : List α} (hw : w ∈ A.toFinDFA.toDFA.accepts) :
    ∃ u ∈ minStrictlyIncPathsToAccept A, List.SublistForall₂ (· ≤ ·) u w := by
  have hw' : w ∈ A.toFinDFA.toDFA.acceptsFrom A.toFinDFA.start := by
    rwa [DFA.mem_accepts, DFA.eval, FinDFA.toDFA_start] at hw
  obtain ⟨u, huw, hpath⟩ := exists_minIncPath_subword A A.toFinDFA.start w hw'
  have hlen : u.length < A.toFinDFA.numStates := by
    rw [← countNonLoop_of_isMinIncPath A A.toFinDFA.start u hpath]
    exact countNonLoop_lt_numStates A hMin A.toFinDFA.start u
  exact ⟨u, mem_minIncPathsAux_of_isMinIncPath A A.toFinDFA.numStates A.toFinDFA.start u hpath
    (Nat.le_of_lt hlen), huw⟩

/-- **Basis extraction from a minimal quasi-ordered automaton** (`main.tex` lines 803–805):
`minStrictlyIncPathsToAccept A` is a finite basis of the upwards-closed language `L(A)`. -/
theorem minStrictlyIncPathsToAccept_isBasis [FinEnum α] [Preorder α] [DecidableLE α]
    (A : FinQOAutomaton α) (hMin : DFAIsMinimal A.toFinDFA.toDFA) :
    IsBasis (Subword.ofList '' (A.toFinDFA.toDFA.accepts : Set (List α)))
      (Subword.ofList '' {w | w ∈ minStrictlyIncPathsToAccept A}) := by
  rw [isBasis_iff]
  ext ⟨w⟩
  simp only [SetLike.mem_coe, mem_upperClosure, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, huw⟩
    have hUp := FinQOAutomaton.accepts_isUpperSet A
    have huA := minStrictlyIncPathsToAccept_subset_accepts A hu
    exact hUp huw ⟨u, huA, rfl⟩
  · rintro ⟨w', hw', heq⟩
    have hww' : w' = w := congrArg Subword.toList heq
    rw [hww'] at hw'
    obtain ⟨u, hu, huw⟩ := exists_minStrictlyIncPath_le A hMin hw'
    exact ⟨Subword.ofList u, ⟨u, hu, rfl⟩, huw⟩

/-! ### Boundary `*`-products covering `(L(A))ᶜ` (`main.tex` lines 759–777) -/

/-- The set `Σ_q = {σ ∈ α | δ(q, σ) = q}` of self-loop letters at state `q`
(`main.tex` lines 766–768). -/
def loopLetters [FinEnum α] [Preorder α] (A : FinQOAutomaton α) (q : Fin A.toFinDFA.numStates) :
    Finset α :=
  Finset.univ.filter (fun a => A.toFinDFA.step q a = q)

/-- On a minimal quasi-ordered automaton, `loopLetters A q` is downwards-closed in `(α, ≤)`. -/
theorem loopLetters_isLowerSet [FinEnum α] [Preorder α] (A : FinQOAutomaton α)
    (hMin : DFAIsMinimal A.toFinDFA.toDFA) (q : Fin A.toFinDFA.numStates) :
    IsLowerSet (loopLetters A q : Set α) := by
  intro a b hba ha
  simp only [Finset.mem_coe, loopLetters, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  have h1 : A.order.leBool q (A.toFinDFA.step q b) = true := A.order.le_step_bool b q
  have h2 : A.order.leBool (A.toFinDFA.step q b) (A.toFinDFA.step q a) = true :=
    A.order.step_mono_bool hba (A.order.leBool_refl q)
  rw [ha] at h2
  exact finQO_antisymm A hMin h2 h1

/-- The `*`-product atoms for `Σ_q*` (`[]` if `Σ_q = ∅`, `[star Σ_q]` otherwise). -/
def loopStarAtoms [FinEnum α] [Preorder α] (A : FinQOAutomaton α)
    (hMin : DFAIsMinimal A.toFinDFA.toDFA) (q : Fin A.toFinDFA.numStates) : StarProduct α :=
  StarProduct.starAtoms (loopLetters A q) (loopLetters_isLowerSet A hMin q)

private lemma mem_lang_loopStarAtoms [FinEnum α] [Preorder α] (A : FinQOAutomaton α)
    (hMin : DFAIsMinimal A.toFinDFA.toDFA) (q : Fin A.toFinDFA.numStates) (w : List α) :
    w ∈ StarProduct.lang (loopStarAtoms A hMin q) ↔ ∀ a ∈ w, A.toFinDFA.step q a = q := by
  rw [loopStarAtoms, StarProduct.lang_starAtoms]
  simp only [loopLetters, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private lemma evalFrom_eq_of_mem_loopStarAtoms [FinEnum α] [Preorder α] (A : FinQOAutomaton α)
    (hMin : DFAIsMinimal A.toFinDFA.toDFA) (q : Fin A.toFinDFA.numStates) {w : List α}
    (hw : w ∈ StarProduct.lang (loopStarAtoms A hMin q)) :
    A.toFinDFA.toDFA.evalFrom q w = q := by
  have hall := (mem_lang_loopStarAtoms A hMin q w).mp hw
  clear hw
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [DFA.evalFrom_cons, FinDFA.toDFA_step, hall a List.mem_cons_self]
    exact ih (fun b hb => hall b (List.mem_cons_of_mem a hb))

/-- Boolean test whether `q` is a non-accepting state one transition away from an accepting state
(`main.tex` lines 763–764). -/
def isBoundaryState [FinEnum α] [Preorder α] (A : FinQOAutomaton α)
    (q : Fin A.toFinDFA.numStates) : Bool :=
  !A.toFinDFA.acceptBool q &&
    (FinEnum.toList α).any (fun a => A.toFinDFA.acceptBool (A.toFinDFA.step q a))

/-- Depth-bounded enumeration of `*`-products `Σ₀* σ₁? Σ₁* ⋯ σₖ? Σₖ*` along strictly increasing
non-accepting paths from `q` to a boundary state. -/
private def boundaryStarProductsAux [FinEnum α] [Preorder α]
    (A : FinQOAutomaton α) (hMin : DFAIsMinimal A.toFinDFA.toDFA) :
    ℕ → Fin A.toFinDFA.numStates → List (StarProduct α)
  | 0, q =>
    if isBoundaryState A q then [loopStarAtoms A hMin q] else []
  | d + 1, q =>
    (if isBoundaryState A q then [loopStarAtoms A hMin q] else []) ++
    (FinEnum.toList α).flatMap fun a =>
      if A.toFinDFA.step q a ≠ q ∧ A.toFinDFA.acceptBool (A.toFinDFA.step q a) = false then
        (boundaryStarProductsAux A hMin d (A.toFinDFA.step q a)).map fun P =>
          loopStarAtoms A hMin q ++ (AtomicExpr.opt a :: P)
      else []

/-- Computable list of `*`-products covering `(L(A))ᶜ` for a minimal `FinQOAutomaton A` with
`L(A) ≠ ∅` (`main.tex` lines 759–777). -/
def boundaryStarProducts [FinEnum α] [Preorder α]
    (A : FinQOAutomaton α) (hMin : DFAIsMinimal A.toFinDFA.toDFA) : List (StarProduct α) :=
  boundaryStarProductsAux A hMin A.toFinDFA.numStates A.toFinDFA.start

private lemma boundaryStarProductsAux_sound [FinEnum α] [Preorder α]
    (A : FinQOAutomaton α) (hMin : DFAIsMinimal A.toFinDFA.toDFA) :
    ∀ (d : ℕ) (q : Fin A.toFinDFA.numStates) (P : StarProduct α),
      P ∈ boundaryStarProductsAux A hMin d q →
        ∃ qEnd : Fin A.toFinDFA.numStates, A.toFinDFA.acceptBool qEnd = false ∧
          ∀ w ∈ StarProduct.lang P, A.order.leBool (A.toFinDFA.toDFA.evalFrom q w) qEnd = true := by
  intro d
  induction d with
  | zero =>
    intro q P hP
    simp only [boundaryStarProductsAux] at hP
    split_ifs at hP with hb
    · simp only [List.mem_singleton] at hP
      subst hP
      have hna : A.toFinDFA.acceptBool q = false := by
        simp only [isBoundaryState, Bool.and_eq_true, Bool.not_eq_true'] at hb
        exact hb.1
      refine ⟨q, hna, fun w hw => ?_⟩
      rw [evalFrom_eq_of_mem_loopStarAtoms A hMin q hw]
      exact A.order.leBool_refl q
    · cases hP
  | succ d ih =>
    intro q P hP
    simp only [boundaryStarProductsAux, List.mem_append, List.mem_flatMap] at hP
    rcases hP with h0 | ⟨a, _, h1⟩
    · split_ifs at h0 with hb
      · simp only [List.mem_singleton] at h0
        subst h0
        have hna : A.toFinDFA.acceptBool q = false := by
          simp only [isBoundaryState, Bool.and_eq_true, Bool.not_eq_true'] at hb
          exact hb.1
        refine ⟨q, hna, fun w hw => ?_⟩
        rw [evalFrom_eq_of_mem_loopStarAtoms A hMin q hw]
        exact A.order.leBool_refl q
      · cases h0
    · split_ifs at h1 with hcond
      · obtain ⟨P', hP', rfl⟩ := List.mem_map.mp h1
        obtain ⟨qEnd, hna, hle⟩ := ih (A.toFinDFA.step q a) P' hP'
        refine ⟨qEnd, hna, fun w hw => ?_⟩
        rw [StarProduct.lang_append, StarProduct.lang_cons] at hw
        obtain ⟨x, hx, yz, hyz, rfl⟩ := Language.mem_mul.mp hw
        obtain ⟨y, hy, z, hz, rfl⟩ := Language.mem_mul.mp hyz
        have hxEval : A.toFinDFA.toDFA.evalFrom q x = q :=
          evalFrom_eq_of_mem_loopStarAtoms A hMin q hx
        have hxyLe : A.order.leBool (A.toFinDFA.toDFA.evalFrom q (x ++ y))
            (A.toFinDFA.step q a) = true := by
          rw [DFA.evalFrom_of_append, hxEval]
          rw [AtomicExpr.mem_lang_opt] at hy
          rcases hy with rfl | ⟨b, hba, rfl⟩
          · exact A.order.le_step_bool a q
          · rw [DFA.evalFrom_singleton, FinDFA.toDFA_step]
            exact A.order.step_mono_bool hba (A.order.leBool_refl q)
        have hxyzLe : A.order.leBool (A.toFinDFA.toDFA.evalFrom q (x ++ (y ++ z)))
            (A.toFinDFA.toDFA.evalFrom (A.toFinDFA.step q a) z) = true := by
          rw [← List.append_assoc, DFA.evalFrom_of_append]
          exact finQO_evalFrom_mono A (List.SublistForall₂.is_refl.refl z) hxyLe
        exact A.order.leBool_trans _ _ qEnd hxyzLe (hle z hz)
      · cases h1

/-- Soundness of `boundaryStarProducts`: every word in any `P ∈ boundaryStarProducts A hMin` is
rejected by `A`. -/
theorem boundaryStarProducts_sound [FinEnum α] [Preorder α]
    (A : FinQOAutomaton α) (hMin : DFAIsMinimal A.toFinDFA.toDFA)
    {P : StarProduct α} (hP : P ∈ boundaryStarProducts A hMin)
    {w : List α} (hw : w ∈ StarProduct.lang P) :
    w ∉ A.toFinDFA.toDFA.accepts := by
  obtain ⟨qEnd, hna, hle⟩ :=
    boundaryStarProductsAux_sound A hMin A.toFinDFA.numStates A.toFinDFA.start P hP
  intro hacc
  rw [DFA.mem_accepts, DFA.eval, FinDFA.toDFA_start, FinDFA.mem_toDFA_accept] at hacc
  have h2 : A.toFinDFA.acceptBool qEnd = true := A.order.accept_upper_bool (hle w hw) hacc
  rw [hna] at h2
  cases h2

private lemma boundaryStarProductsAux_starts_with_loop [FinEnum α] [Preorder α]
    (A : FinQOAutomaton α) (hMin : DFAIsMinimal A.toFinDFA.toDFA) :
    ∀ (d : ℕ) (q : Fin A.toFinDFA.numStates) (P : StarProduct α),
      P ∈ boundaryStarProductsAux A hMin d q →
        ∀ a : α, A.toFinDFA.step q a = q →
          ∀ u : List α, u ∈ StarProduct.lang P → (a :: u) ∈ StarProduct.lang P := by
  intro d q P hP a hloop u hu
  have hPre : ∃ R : StarProduct α, P = loopStarAtoms A hMin q ++ R := by
    cases d with
    | zero =>
      simp only [boundaryStarProductsAux] at hP
      split_ifs at hP with hb
      · simp only [List.mem_singleton] at hP; exact ⟨[], by simp [hP]⟩
      · cases hP
    | succ d =>
      simp only [boundaryStarProductsAux, List.mem_append, List.mem_flatMap] at hP
      rcases hP with h0 | ⟨b, _, h1⟩
      · split_ifs at h0 with hb
        · simp only [List.mem_singleton] at h0; exact ⟨[], by simp [h0]⟩
        · cases h0
      · split_ifs at h1 with hc
        · obtain ⟨P', _, rfl⟩ := List.mem_map.mp h1
          exact ⟨AtomicExpr.opt b :: P', rfl⟩
        · cases h1
  obtain ⟨R, rfl⟩ := hPre
  rw [StarProduct.lang_append] at hu ⊢
  obtain ⟨x, hx, y, hy, rfl⟩ := Language.mem_mul.mp hu
  refine Language.mem_mul.mpr ⟨a :: x, ?_, y, hy, rfl⟩
  rw [mem_lang_loopStarAtoms] at hx ⊢
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · exact hloop
  · exact hx c hc'

private lemma boundaryStarProductsAux_mono_depth [FinEnum α] [Preorder α]
    (A : FinQOAutomaton α) (hMin : DFAIsMinimal A.toFinDFA.toDFA) :
    ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → ∀ (q : Fin A.toFinDFA.numStates) (P : StarProduct α),
      P ∈ boundaryStarProductsAux A hMin d₁ q → P ∈ boundaryStarProductsAux A hMin d₂ q := by
  intro d₁ d₂ hle
  induction d₁ generalizing d₂ with
  | zero =>
    intro q P hP
    cases d₂ with
    | zero => exact hP
    | succ d₂ =>
      simp only [boundaryStarProductsAux, List.mem_append] at hP ⊢
      exact Or.inl hP
  | succ d₁ ih =>
    intro q P hP
    cases d₂ with
    | zero => omega
    | succ d₂ =>
      have hle' : d₁ ≤ d₂ := by omega
      simp only [boundaryStarProductsAux, List.mem_append, List.mem_flatMap] at hP ⊢
      rcases hP with h0 | ⟨a, ha, h1⟩
      · exact Or.inl h0
      · right
        refine ⟨a, ha, ?_⟩
        split_ifs at h1 ⊢ with hcond
        · obtain ⟨P', hP', rfl⟩ := List.mem_map.mp h1
          exact List.mem_map.mpr ⟨P', ih hle' (A.toFinDFA.step q a) P' hP', rfl⟩
        · cases h1

private lemma boundaryStarProductsAux_of_run_to_boundary [FinEnum α] [Preorder α]
    (A : FinQOAutomaton α) (hMin : DFAIsMinimal A.toFinDFA.toDFA) :
    ∀ (q : Fin A.toFinDFA.numStates) (u : List α),
      isBoundaryState A (A.toFinDFA.toDFA.evalFrom q u) = true →
        ∃ P ∈ boundaryStarProductsAux A hMin (countNonLoop A q u) q, u ∈ StarProduct.lang P := by
  intro q u
  induction u generalizing q with
  | nil =>
    intro hb
    simp only [DFA.evalFrom_nil] at hb
    simp only [countNonLoop, boundaryStarProductsAux, hb, ↓reduceIte, List.mem_singleton]
    refine ⟨loopStarAtoms A hMin q, rfl, ?_⟩
    rw [mem_lang_loopStarAtoms]
    intro a ha; cases ha
  | cons a u ih =>
    intro hb
    rw [DFA.evalFrom_cons, FinDFA.toDFA_step] at hb
    by_cases hloop : A.toFinDFA.step q a = q
    · rw [hloop] at hb
      obtain ⟨P, hP, huP⟩ := ih q hb
      have hcnt : countNonLoop A q (a :: u) = countNonLoop A q u := by
        simp [countNonLoop, hloop]
      rw [hcnt]
      exact ⟨P, hP, boundaryStarProductsAux_starts_with_loop A hMin _ q P hP a hloop u huP⟩
    · obtain ⟨P', hP', huP'⟩ := ih (A.toFinDFA.step q a) hb
      have hnaEnd : A.toFinDFA.acceptBool (A.toFinDFA.toDFA.evalFrom (A.toFinDFA.step q a) u) =
          false := by
        simp only [isBoundaryState, Bool.and_eq_true, Bool.not_eq_true'] at hb
        exact hb.1
      have hnaNext : A.toFinDFA.acceptBool (A.toFinDFA.step q a) = false := by
        cases hacc : A.toFinDFA.acceptBool (A.toFinDFA.step q a) with
        | false => rfl
        | true =>
          have hUp := A.order.accept_upper_bool (finQO_le_evalFrom A (A.toFinDFA.step q a) u) hacc
          rw [hnaEnd] at hUp; cases hUp
      have hcnt : countNonLoop A q (a :: u) = countNonLoop A (A.toFinDFA.step q a) u + 1 := by
        simp only [countNonLoop, hloop, ↓reduceIte]; omega
      rw [hcnt]
      refine ⟨loopStarAtoms A hMin q ++ (AtomicExpr.opt a :: P'), ?_, ?_⟩
      · simp only [boundaryStarProductsAux, List.mem_append, List.mem_flatMap]
        right
        refine ⟨a, FinEnum.mem_toList a, ?_⟩
        split_ifs with hcond
        · exact List.mem_map.mpr ⟨P', hP', rfl⟩
        · exact absurd ⟨hloop, hnaNext⟩ hcond
      · rw [StarProduct.lang_append, StarProduct.lang_cons]
        refine Language.mem_mul.mpr ⟨[], ?_, a :: u, ?_, rfl⟩
        · rw [mem_lang_loopStarAtoms]; intro c hc; cases hc
        · exact Language.mem_mul.mpr ⟨[a], (AtomicExpr.mem_lang_opt (a := a) (w := [a])).mpr
            (Or.inr ⟨a, le_rfl, rfl⟩), u, huP', rfl⟩

/-- Every non-accepting state of a minimal `FinQOAutomaton` with nonempty language can reach a
boundary state. -/
private lemma exists_path_to_boundary [FinEnum α] [Preorder α]
    (A : FinQOAutomaton α) (hMin : DFAIsMinimal A.toFinDFA.toDFA)
    (hNe : ∃ w : List α, w ∈ A.toFinDFA.toDFA.accepts)
    (q : Fin A.toFinDFA.numStates) (hna : A.toFinDFA.acceptBool q = false) :
    ∃ v : List α, isBoundaryState A (A.toFinDFA.toDFA.evalFrom q v) = true := by
  have hMinQO : DFAIsMinimal A.toQOAutomaton.toDFA :=
    (FinQOAutomaton.toQOAutomaton_isMinimal_iff A).mpr hMin
  have hNeQO : ∃ w : List α, w ∈ A.toQOAutomaton.toDFA.accepts := by
    rw [FinQOAutomaton.toQOAutomaton_accepts]; exact hNe
  obtain ⟨v₀, hv₀⟩ := (minimal_qo_automata_structure A.toQOAutomaton hMinQO).2.2.2.1 hNeQO ⟨q⟩
  have hv₀' : A.toFinDFA.acceptBool (A.toFinDFA.toDFA.evalFrom q v₀) = true := by
    have hidx := FinQOAutomaton.toQOAutomaton_evalFrom_idx A ⟨q⟩ v₀
    have hv1 := (FinQOAutomaton.toQOAutomaton_mem_accept A _).mp hv₀
    rwa [hidx] at hv1
  clear hMinQO hNeQO hNe hv₀
  induction v₀ generalizing q with
  | nil =>
    rw [DFA.evalFrom_nil] at hv₀'
    rw [hna] at hv₀'; cases hv₀'
  | cons a v ih =>
    rw [DFA.evalFrom_cons, FinDFA.toDFA_step] at hv₀'
    cases hNext : A.toFinDFA.acceptBool (A.toFinDFA.step q a) with
    | true =>
      refine ⟨[], ?_⟩
      simp only [DFA.evalFrom_nil, isBoundaryState, hna, Bool.not_false, Bool.true_and,
        List.any_eq_true]
      exact ⟨a, FinEnum.mem_toList a, hNext⟩
    | false =>
      obtain ⟨v', hv'⟩ := ih (A.toFinDFA.step q a) hNext hv₀'
      exact ⟨a :: v', by simpa [DFA.evalFrom_cons] using hv'⟩

/-- Completeness of `boundaryStarProducts` (`main.tex` lines 768–777): when `L(A) ≠ ∅`, every word
rejected by `A` belongs to `StarProduct.lang P` for some `P ∈ boundaryStarProducts A hMin`. -/
theorem boundaryStarProducts_complete [FinEnum α] [Preorder α]
    (A : FinQOAutomaton α) (hMin : DFAIsMinimal A.toFinDFA.toDFA)
    (hNe : ∃ w : List α, w ∈ A.toFinDFA.toDFA.accepts)
    {w : List α} (hw : w ∉ A.toFinDFA.toDFA.accepts) :
    ∃ P ∈ boundaryStarProducts A hMin, w ∈ StarProduct.lang P := by
  have hna : A.toFinDFA.acceptBool (A.toFinDFA.toDFA.eval w) = false := by
    cases h : A.toFinDFA.acceptBool (A.toFinDFA.toDFA.eval w) with
    | false => rfl
    | true =>
      exact absurd (by rw [DFA.mem_accepts, FinDFA.mem_toDFA_accept]; exact h) hw
  obtain ⟨v, hv⟩ := exists_path_to_boundary A hMin hNe (A.toFinDFA.toDFA.eval w) hna
  have hEnd : isBoundaryState A (A.toFinDFA.toDFA.evalFrom A.toFinDFA.start (w ++ v)) = true := by
    rw [DFA.evalFrom_of_append]
    simpa [DFA.eval, FinDFA.toDFA_start] using hv
  obtain ⟨P, hP, hwvP⟩ :=
    boundaryStarProductsAux_of_run_to_boundary A hMin A.toFinDFA.start (w ++ v) hEnd
  have hcnt : countNonLoop A A.toFinDFA.start (w ++ v) ≤ A.toFinDFA.numStates :=
    Nat.le_of_lt (countNonLoop_lt_numStates A hMin A.toFinDFA.start (w ++ v))
  refine ⟨P, boundaryStarProductsAux_mono_depth A hMin hcnt _ P hP, ?_⟩
  exact StarProduct.mem_lang_of_sublistForall₂ (Subword.sublistForall₂_append_left w v) hwvP

/-! ### Implementing `QOMAT` from a `*`-product intersection oracle (`main.tex` lines 728–779) -/

/-- Check whether a `FinQOAutomaton A` has any accepting state. -/
private def hasAcceptState [Preorder α] (A : FinQOAutomaton α) : Bool :=
  (List.finRange A.toFinDFA.numStates).any A.toFinDFA.acceptBool

private lemma hasAcceptState_eq_true_iff [Preorder α] (A : FinQOAutomaton α)
    (hReach : DFAIsReachable A.toFinDFA.toDFA) :
    hasAcceptState A = true ↔ ∃ w : List α, w ∈ A.toFinDFA.toDFA.accepts := by
  simp only [hasAcceptState, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨w, hw⟩ := hReach q
    refine ⟨w, ?_⟩
    rw [DFA.mem_accepts, FinDFA.mem_toDFA_accept, hw]
    exact hq
  · rintro ⟨w, hw⟩
    rw [DFA.mem_accepts, FinDFA.mem_toDFA_accept] at hw
    exact ⟨A.toFinDFA.toDFA.eval w, hw⟩

/-- When `A` has no accepting states (`L(A) = ∅`), `boundaryStarProducts A hMin` is empty. -/
theorem boundaryStarProducts_eq_nil_of_no_accept [FinEnum α] [Preorder α]
    (A : FinQOAutomaton α) (hMin : DFAIsMinimal A.toFinDFA.toDFA)
    (hNone : ∀ q : Fin A.toFinDFA.numStates, A.toFinDFA.acceptBool q = false) :
    boundaryStarProducts A hMin = [] := by
  have hAux : ∀ (d : ℕ) (q : Fin A.toFinDFA.numStates),
      boundaryStarProductsAux A hMin d q = [] := by
    intro d
    induction d with
    | zero =>
      intro q
      have hnb : isBoundaryState A q = false := by
        simp [isBoundaryState, hNone]
      simp [boundaryStarProductsAux, hnb]
    | succ d ih =>
      intro q
      have hnb : isBoundaryState A q = false := by
        simp [isBoundaryState, hNone]
      simp only [boundaryStarProductsAux, hnb, Bool.false_eq_true, ↓reduceIte, List.nil_append,
        List.flatMap_eq_nil_iff]
      intro a _
      split_ifs
      · simp [ih]
      · rfl
  exact hAux A.toFinDFA.numStates A.toFinDFA.start

/-- Answer a membership query `w ∈? U` via the `*`-product oracle on `↓w` (`main.tex:734–736`). -/
def memOfStarOracle [Preorder α] (O : StarProduct α → Bool) (w : List α) : Bool :=
  O (StarProduct.downWord w)

/-- Evaluation of `memOfStarOracle` on a word `w`. -/
theorem memOfStarOracle_apply [Preorder α] (O : StarProduct α → Bool) (w : List α) :
    memOfStarOracle O w = O (StarProduct.downWord w) := by rfl

/-- Soundness and completeness of `memOfStarOracle`. -/
theorem memOfStarOracle_spec [Preorder α] {U : Language α}
    (hU : IsUpperSet (Subword.ofList '' (U : Set (List α))))
    (O : StarProduct α → Bool)
    (hO : ∀ P : StarProduct α, O P = true ↔ ∃ w : List α, w ∈ U ∧ w ∈ StarProduct.lang P)
    (w : List α) :
    memOfStarOracle O w = true ↔ w ∈ U := by
  rw [memOfStarOracle, hO, StarProduct.lang_downWord]
  constructor
  · rintro ⟨u, huU, huw⟩
    have hmem := hU huw ⟨u, huU, rfl⟩
    rcases hmem with ⟨z, hzU, heq⟩
    have hz : z = w := congrArg Subword.toList heq
    exact hz ▸ hzU
  · intro hwU
    exact ⟨w, hwU, List.SublistForall₂.is_refl.refl w⟩

/-- Enumerate words via `enumWords` until finding one in `U ∩ P.lang`, given `O P = true`. -/
private def findWordInInter [FinEnum α] [DecidableEq α] [Preorder α] [DecidableLE α]
    {U : Language α} (hU : IsUpperSet (Subword.ofList '' (U : Set (List α))))
    (O : StarProduct α → Bool)
    (hO : ∀ P : StarProduct α, O P = true ↔ ∃ w : List α, w ∈ U ∧ w ∈ StarProduct.lang P)
    (P : StarProduct α) (hP : O P = true) : List α :=
  have hex : ∃ n : ℕ, memOfStarOracle O (enumWords n) = true ∧
      StarProduct.memDecide P (enumWords n) = true := by
    obtain ⟨w, hwU, hwP⟩ := (hO P).mp hP
    obtain ⟨n, rfl⟩ := enumWords_surjective (α := α) w
    exact ⟨n, (memOfStarOracle_spec hU O hO _).mpr hwU,
      (StarProduct.memDecide_eq_true_iff P _).mpr hwP⟩
  enumWords (Nat.find hex)

private lemma findWordInInter_spec [FinEnum α] [DecidableEq α] [Preorder α] [DecidableLE α]
    {U : Language α} (hU : IsUpperSet (Subword.ofList '' (U : Set (List α))))
    (O : StarProduct α → Bool)
    (hO : ∀ P : StarProduct α, O P = true ↔ ∃ w : List α, w ∈ U ∧ w ∈ StarProduct.lang P)
    (P : StarProduct α) (hP : O P = true) :
    findWordInInter hU O hO P hP ∈ U ∧
      findWordInInter hU O hO P hP ∈ StarProduct.lang P := by
  have hspec := Nat.find_spec (p := fun n : ℕ =>
    memOfStarOracle O (enumWords n) = true ∧ StarProduct.memDecide P (enumWords n) = true) (by
      obtain ⟨w, hwU, hwP⟩ := (hO P).mp hP
      obtain ⟨n, rfl⟩ := enumWords_surjective (α := α) w
      exact ⟨n, (memOfStarOracle_spec hU O hO _).mpr hwU,
        (StarProduct.memDecide_eq_true_iff P _).mpr hwP⟩)
  exact ⟨(memOfStarOracle_spec hU O hO _).mp hspec.1,
    (StarProduct.memDecide_eq_true_iff P _).mp hspec.2⟩

/-- Scan `boundaryStarProducts A hMin` for a `*`-product intersecting `U`, returning a concrete
counterexample word if one exists. -/
private def findBoundaryCounterexample [FinEnum α] [DecidableEq α] [Preorder α] [DecidableLE α]
    {U : Language α} (hU : IsUpperSet (Subword.ofList '' (U : Set (List α))))
    (O : StarProduct α → Bool)
    (hO : ∀ P : StarProduct α, O P = true ↔ ∃ w : List α, w ∈ U ∧ w ∈ StarProduct.lang P)
    (A : FinQOAutomaton α) (hMin : DFAIsMinimal A.toFinDFA.toDFA) : Option (List α) :=
  match hFind : (boundaryStarProducts A hMin).find? O with
  | some P => some (findWordInInter hU O hO P (List.find?_some hFind))
  | none => none

private lemma findBoundaryCounterexample_none [FinEnum α] [DecidableEq α] [Preorder α]
    [DecidableLE α] {U : Language α} (hU : IsUpperSet (Subword.ofList '' (U : Set (List α))))
    (O : StarProduct α → Bool)
    (hO : ∀ P : StarProduct α, O P = true ↔ ∃ w : List α, w ∈ U ∧ w ∈ StarProduct.lang P)
    (A : FinQOAutomaton α) (hMin : DFAIsMinimal A.toFinDFA.toDFA)
    (hNone : findBoundaryCounterexample hU O hO A hMin = none) :
    ∀ P ∈ boundaryStarProducts A hMin, O P = false := by
  unfold findBoundaryCounterexample at hNone
  split at hNone
  · cases hNone
  · rename_i hFind
    intro P hP
    exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hFind P hP)

private lemma findBoundaryCounterexample_some [FinEnum α] [DecidableEq α] [Preorder α]
    [DecidableLE α] {U : Language α} (hU : IsUpperSet (Subword.ofList '' (U : Set (List α))))
    (O : StarProduct α → Bool)
    (hO : ∀ P : StarProduct α, O P = true ↔ ∃ w : List α, w ∈ U ∧ w ∈ StarProduct.lang P)
    (A : FinQOAutomaton α) (hMin : DFAIsMinimal A.toFinDFA.toDFA) {t : List α}
    (hSome : findBoundaryCounterexample hU O hO A hMin = some t) :
    t ∈ U ∧ t ∉ A.toFinDFA.toDFA.accepts := by
  unfold findBoundaryCounterexample at hSome
  split at hSome
  · rename_i P hFind
    have htEq : findWordInInter hU O hO P (List.find?_some hFind) = t := Option.some.inj hSome
    subst htEq
    obtain ⟨hwU, hwP⟩ := findWordInInter_spec hU O hO P (List.find?_some hFind)
    exact ⟨hwU, boundaryStarProducts_sound A hMin (List.mem_of_find?_eq_some hFind) hwP⟩
  · cases hSome

/-- Computable `QOMAT α U` constructed from a `*`-product intersection oracle
(`thm:generalized-vg-words-automaton`, `main.tex` lines 728–779). -/
def qomatOfStarProductOracle [FinEnum α] [DecidableEq α] [Preorder α] [DecidableLE α]
    {U : Language α} (hU : IsUpperSet (Subword.ofList '' (U : Set (List α))))
    (O : StarProduct α → Bool)
    (hO : ∀ P : StarProduct α, O P = true ↔ ∃ w : List α, w ∈ U ∧ w ∈ StarProduct.lang P) :
    QOMAT α U where
  memQuery := memOfStarOracle O
  memQuery_spec := memOfStarOracle_spec hU O hO
  equivQuery A hMin :=
    if hasAcceptState A then
      match (minStrictlyIncPathsToAccept A).find? (fun w => !memOfStarOracle O w) with
      | some w => some w
      | none => findBoundaryCounterexample hU O hO A hMin
    else
      if hUniv : O StarProduct.univ = true then
        some (findWordInInter hU O hO StarProduct.univ hUniv)
      else
        none
  equivQuery_none A hMin hEq := by
    split_ifs at hEq with hAcc hUniv
    · cases h1 : (minStrictlyIncPathsToAccept A).find? (fun w => !memOfStarOracle O w) with
      | some w => rw [h1] at hEq; cases hEq
      | none =>
        rw [h1] at hEq
        have hStep2 := findBoundaryCounterexample_none hU O hO A hMin hEq
        have hStep1 : ∀ u ∈ minStrictlyIncPathsToAccept A, u ∈ U := by
          intro u hu
          have hnot := List.find?_eq_none.mp h1 u hu
          have hm : memOfStarOracle O u = true := by
            cases h : memOfStarOracle O u <;> simp_all
          exact (memOfStarOracle_spec hU O hO u).mp hm
        have hNe : ∃ w : List α, w ∈ A.toFinDFA.toDFA.accepts :=
          (hasAcceptState_eq_true_iff A hMin.1).mp hAcc
        ext w
        constructor
        · intro hwA
          obtain ⟨u, huPath, huw⟩ := exists_minStrictlyIncPath_le A hMin hwA
          have huU := hStep1 u huPath
          have hmem := hU huw ⟨u, huU, rfl⟩
          rcases hmem with ⟨z, hzU, heq⟩
          have hz : z = w := congrArg Subword.toList heq
          exact hz ▸ hzU
        · intro hwU
          by_contra hwA
          obtain ⟨P, hP, hwP⟩ := boundaryStarProducts_complete A hMin hNe hwA
          have hOP : O P = true := (hO P).mpr ⟨w, hwU, hwP⟩
          have hF := hStep2 P hP
          rw [hOP] at hF; cases hF
    · have hEmptyA : ∀ w : List α, w ∉ A.toFinDFA.toDFA.accepts := by
        intro w hw
        exact hAcc ((hasAcceptState_eq_true_iff A hMin.1).mpr ⟨w, hw⟩)
      have hEmptyU : ∀ w : List α, w ∉ U := by
        intro w hwU
        have hmemUniv : w ∈ StarProduct.lang (StarProduct.univ (α := α)) := by
          rw [StarProduct.lang_univ]; trivial
        exact hUniv ((hO StarProduct.univ).mpr ⟨w, hwU, hmemUniv⟩)
      ext w
      exact ⟨fun h => absurd h (hEmptyA w), fun h => absurd h (hEmptyU w)⟩
  equivQuery_some A hMin t hEq := by
    split_ifs at hEq with hAcc hUniv
    · cases h1 : (minStrictlyIncPathsToAccept A).find? (fun w => !memOfStarOracle O w) with
      | some w =>
        rw [h1] at hEq
        have hwt : w = t := Option.some.inj hEq
        subst hwt
        have hwPath : w ∈ minStrictlyIncPathsToAccept A := List.mem_of_find?_eq_some h1
        have hwA : w ∈ A.toFinDFA.toDFA.accepts :=
          minStrictlyIncPathsToAccept_subset_accepts A hwPath
        have hwNotU : w ∉ U := by
          have hp := List.find?_some h1
          intro hwU
          have hm := (memOfStarOracle_spec hU O hO w).mpr hwU
          simp [hm] at hp
        exact ⟨fun h => absurd h hwNotU, fun h => absurd hwA h⟩
      | none =>
        rw [h1] at hEq
        obtain ⟨htU, htNotA⟩ := findBoundaryCounterexample_some hU O hO A hMin hEq
        exact ⟨fun _ => htNotA, fun _ => htU⟩
    · have htEq : findWordInInter hU O hO StarProduct.univ hUniv = t := Option.some.inj hEq
      subst htEq
      have hwU := (findWordInInter_spec hU O hO StarProduct.univ hUniv).1
      have hwNotA : findWordInInter hU O hO StarProduct.univ hUniv ∉ A.toFinDFA.toDFA.accepts := by
        intro hwA
        exact hAcc ((hasAcceptState_eq_true_iff A hMin.1).mpr ⟨_, hwA⟩)
      exact ⟨fun _ => hwNotA, fun _ => hwU⟩

/-! ### Main theorems of Section 4 (`thm:generalized-vg-words-automaton` &
`corollary:generalized-vg-words` via active learning) -/

/-- **Theorem `thm:generalized-vg-words-automaton`** (`main.tex` lines 719–725): given a finite
quasi-ordered alphabet `(α, ≤)`, an upwards-closed language `U ⊆ (α*, ⪯*)`, and a `*`-product
intersection oracle `O`, computes the minimal quasi-ordered automaton recognizing `U` by active
learning (`qoActiveLearn`). -/
def learnMinimalQOAutomatonFromStarOracle [FinEnum α] [DecidableEq α] [Preorder α] [DecidableLE α]
    {U : Language α} (hU : IsUpperSet (Subword.ofList '' (U : Set (List α))))
    (O : StarProduct α → Bool)
    (hO : ∀ P : StarProduct α, O P = true ↔ ∃ w : List α, w ∈ U ∧ w ∈ StarProduct.lang P) :
    FinQOAutomaton α :=
  (qoActiveLearn U hU (qomatOfStarProductOracle hU O hO)).automaton

/-- Correctness, minimality, and syntactic quasi-order characterization of
`learnMinimalQOAutomatonFromStarOracle` (`thm:generalized-vg-words-automaton`). -/
theorem learnMinimalQOAutomatonFromStarOracle_spec [FinEnum α] [DecidableEq α] [Preorder α]
    [DecidableLE α] {U : Language α}
    (hU : IsUpperSet (Subword.ofList '' (U : Set (List α))))
    (O : StarProduct α → Bool)
    (hO : ∀ P : StarProduct α, O P = true ↔ ∃ w : List α, w ∈ U ∧ w ∈ StarProduct.lang P) :
    let A := learnMinimalQOAutomatonFromStarOracle hU O hO
    A.toFinDFA.toDFA.accepts = U ∧
    DFAIsMinimal A.toFinDFA.toDFA ∧
    A.toFinDFA.numStates = Nat.card (Set.range U.leftQuotient) ∧
    (∀ q₁ q₂ : Fin A.toFinDFA.numStates,
      A.order.leBool q₁ q₂ = true ↔
        ∀ w : List α,
          w ∈ A.toFinDFA.toDFA.acceptsFrom q₁ →
          w ∈ A.toFinDFA.toDFA.acceptsFrom q₂) :=
  qoActiveLearn_spec U hU (qomatOfStarProductOracle hU O hO)

/-- **Section 4 active-learning proof of `corollary:generalized-vg-words`** (`main.tex` lines
716–718, 803–805): computes an inclusion-minimal finite basis of an upwards-closed language
`U ⊆ (α*, ⪯*)` by learning its minimal quasi-ordered automaton, enumerating minimal strictly
increasing paths to acceptance, and pruning redundant words. -/
def minimalBasisWordsViaActiveLearning [FinEnum α] [DecidableEq α] [Preorder α] [DecidableLE α]
    {U : Language α} (hU : IsUpperSet (Subword.ofList '' (U : Set (List α))))
    (O : StarProduct α → Bool)
    (hO : ∀ P : StarProduct α, O P = true ↔ ∃ w : List α, w ∈ U ∧ w ∈ StarProduct.lang P) :
    List (List α) :=
  let A := learnMinimalQOAutomatonFromStarOracle hU O hO
  let raw := (minStrictlyIncPathsToAccept A).map Subword.ofList
  (pruneBasis raw).map Subword.toList

/-- Correctness of `minimalBasisWordsViaActiveLearning` (Section 4 active-learning proof of
`corollary:generalized-vg-words`): returns a duplicate-free inclusion-minimal finite basis of
`U`. -/
theorem minimalBasisWordsViaActiveLearning_isMinimalBasis [FinEnum α] [DecidableEq α] [Preorder α]
    [DecidableLE α] {U : Language α}
    (hU : IsUpperSet (Subword.ofList '' (U : Set (List α))))
    (O : StarProduct α → Bool)
    (hO : ∀ P : StarProduct α, O P = true ↔ ∃ w : List α, w ∈ U ∧ w ∈ StarProduct.lang P) :
    IsMinimalBasis (Subword.ofList '' (U : Set (List α)))
        (Subword.ofList '' {w | w ∈ minimalBasisWordsViaActiveLearning hU O hO}) ∧
      (minimalBasisWordsViaActiveLearning hU O hO).Nodup := by
  set A := learnMinimalQOAutomatonFromStarOracle hU O hO
  obtain ⟨hAcc, hMin, _, _⟩ := learnMinimalQOAutomatonFromStarOracle_spec hU O hO
  have hRawBasis : IsBasis (Subword.ofList '' (U : Set (List α)))
      {x : Subword α | x ∈ (minStrictlyIncPathsToAccept A).map Subword.ofList} := by
    have hB := minStrictlyIncPathsToAccept_isBasis A hMin
    rw [hAcc] at hB
    have hSet : Subword.ofList '' {w | w ∈ minStrictlyIncPathsToAccept A} =
        {x : Subword α | x ∈ (minStrictlyIncPathsToAccept A).map Subword.ofList} := by
      ext ⟨w⟩
      simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
    rwa [← hSet]
  have hPruned := pruneBasis_isMinimalBasis hRawBasis
  have hNodup := pruneBasis_nodup ((minStrictlyIncPathsToAccept A).map Subword.ofList)
  have hImg : Subword.ofList '' {w | w ∈ minimalBasisWordsViaActiveLearning hU O hO} =
      {x : Subword α | x ∈ pruneBasis ((minStrictlyIncPathsToAccept A).map Subword.ofList)} := by
    ext ⟨w⟩
    simp only [minimalBasisWordsViaActiveLearning, Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨⟨u⟩, hu, rfl⟩, heq⟩
      have : u = w := congrArg Subword.toList heq
      rwa [← this]
    · intro hw
      exact ⟨w, ⟨⟨w⟩, hw, rfl⟩, rfl⟩
  refine ⟨hImg ▸ hPruned, ?_⟩
  exact hNodup.map (fun _ _ h => Subword.ext h)

end Papers.arxiv_2504_21429

end
