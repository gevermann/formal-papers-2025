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

public import Cslib.Algorithms.Lean.TimeM
public import Cslib.Computability.Languages.MyhillNerode
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Data.FinEnum
public import Papers.arxiv_2504_21429.SubwordOrder

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Common

/-!
# Quasi-Ordered Automata, Minimal Structure, and Polynomial-Time Upward-Closure Check

Formalization of Section 3 (first half) of Quentin Aristote's *Active Learning of Upward-Closed
Sets of Words* (`arXiv:2504.21429`, `main.tex` lines 472–662):

* `def:qo-automaton`: quasi-ordered automata (`QOAutomaton`, `FinQOAutomaton`).
* `lemma:qo-automata-recognize-upwards-closed-languages`: every quasi-ordered automaton
  recognizes an upwards-closed language in `(Σ*, ⪯*)`.
* `prop:minimal-DFA-quasi-ordered-iff-language-upwards-closed`: polynomial-time algorithm
  (`TimeM ℕ`) deciding whether a reachable finite DFA recognizes an upwards-closed language,
  returning either the syntactic QO making it a quasi-ordered automaton or a counterexample pair
  `w ⪯* w'` with `w ∈ L(A)` and `w' ∉ L(A)`.
* `lemma:minimal-qo-automata-structure`: partial-order / acyclicity, minimum initial state,
  accepting reachability, and unique maximum accepting state of minimal quasi-ordered automata,
  bridged to `Cslib.Automata.DA.FinAcc.IsMinimalAutomaton`.

## Main definitions

* `Papers.arxiv_2504_21429.QOAutomaton`: quasi-ordered automaton extending Mathlib's `DFA`.
* `Papers.arxiv_2504_21429.DFAIsMinimal` and `Papers.arxiv_2504_21429.dfaToCslibDA`:
  reachable + reduced minimality and its bridge to `Cslib.Automata.DA.FinAcc`.
* `Papers.arxiv_2504_21429.FinDFA`, `Papers.arxiv_2504_21429.QOOrderOn`, and
  `Papers.arxiv_2504_21429.FinQOAutomaton`: computable finite DFA and finite QO-automaton
  representations on `Fin n`.
* `Papers.arxiv_2504_21429.decideUpwardClosedM`: `TimeM ℕ`-instrumented polynomial-time
  decision procedure for `prop:minimal-DFA-quasi-ordered-iff-language-upwards-closed`.

## Main results

* `Papers.arxiv_2504_21429.QOAutomaton.accepts_isUpperSet`
  (`lemma:qo-automata-recognize-upwards-closed-languages`).
* `Papers.arxiv_2504_21429.isMinimal_iff_cslib_isMinimalAutomaton`: equivalence between
  reachable+reduced minimality and `Cslib.Automata.DA.FinAcc.IsMinimalAutomaton`.
* `Papers.arxiv_2504_21429.decideUpwardClosedM_spec` and
  `Papers.arxiv_2504_21429.decideUpwardClosedM_time_le`
  (`prop:minimal-DFA-quasi-ordered-iff-language-upwards-closed`).
* `Papers.arxiv_2504_21429.minimal_qo_automata_structure`
  (`lemma:minimal-qo-automata-structure`).
-/

public section

namespace Papers.arxiv_2504_21429

open Cslib.Algorithms.Lean (TimeM)

universe u v

/-! ### Quasi-ordered automata (`def:qo-automaton`) -/

/-- A quasi-ordered automaton on a quasi-ordered alphabet `(α, ≤)` (`def:qo-automaton`,
`main.tex` lines 480–495): a DFA whose state space is a quasi-order `(Q, ≤)` with monotone
inflationary transitions (`q ≤ step q a`) and upwards-closed accepting states. -/
structure QOAutomaton (α : Type u) (Q : Type v) [Preorder α] [Preorder Q] extends DFA α Q where
  /-- Transitions are monotone jointly in the alphabet and state preorders. -/
  step_mono : ∀ ⦃a₁ a₂ : α⦄ ⦃q₁ q₂ : Q⦄, a₁ ≤ a₂ → q₁ ≤ q₂ → step q₁ a₁ ≤ step q₂ a₂
  /-- Every letter transition is inflationary (`q ⊑ δ(σ, q)`). -/
  le_step : ∀ (a : α) (q : Q), q ≤ step q a
  /-- The set of accepting states is upwards-closed. -/
  accept_upper : IsUpperSet accept

namespace QOAutomaton

variable {α : Type u} {Q : Type v} [Preorder α] [Preorder Q]

/-- Every word run is inflationary: `q ≤ δ*(w, q)`. -/
theorem le_evalFrom (A : QOAutomaton α Q) (q : Q) (w : List α) :
    q ≤ A.toDFA.evalFrom q w := by
  induction w generalizing q with
  | nil => exact le_rfl
  | cons a w ih =>
    simp only [DFA.evalFrom_cons]
    exact (A.le_step a q).trans (ih (A.step q a))

/-- The extended transition function `δ* : (α*, ⪯*) × (Q, ⊑) → (Q, ⊑)` is jointly monotone
(`main.tex` lines 501–504). -/
theorem evalFrom_mono (A : QOAutomaton α Q) {u v : List α} {q₁ q₂ : Q}
    (huv : List.SublistForall₂ (· ≤ ·) u v) (hq : q₁ ≤ q₂) :
    A.toDFA.evalFrom q₁ u ≤ A.toDFA.evalFrom q₂ v := by
  induction huv generalizing q₁ q₂ with
  | nil =>
    rename_i l
    exact hq.trans (A.le_evalFrom q₂ l)
  | cons hab _ ih =>
    simp only [DFA.evalFrom_cons]
    exact ih (A.step_mono hab hq)
  | cons_right _ ih =>
    simp only [DFA.evalFrom_cons]
    exact ih (hq.trans (A.le_step _ q₂))

/-- **Lemma `lemma:qo-automata-recognize-upwards-closed-languages`** (`main.tex` lines 545–559):
the language recognized by a quasi-ordered automaton on `(α, ≤)` is upwards-closed in
`(Subword α, ≤)`. -/
theorem accepts_isUpperSet (A : QOAutomaton α Q) :
    IsUpperSet (Subword.ofList '' (A.toDFA.accepts : Set (List α))) := by
  rintro ⟨u⟩ ⟨v⟩ huv ⟨u', hu', heq⟩
  have huu' : u' = u := congrArg Subword.toList heq
  rw [huu'] at hu'
  refine ⟨v, ?_, rfl⟩
  have hu'' : A.toDFA.evalFrom A.start u ∈ A.accept := hu'
  exact A.accept_upper (A.evalFrom_mono huv le_rfl) hu''

end QOAutomaton

/-! ### Reachable, reduced, and minimal DFAs & Cslib Myhill–Nerode bridge -/

section Minimality

variable {α : Type u} {Q : Type v}

/-- A DFA is reachable if every state is reached from `start` by some word. -/
@[expose] def DFAIsReachable (A : DFA α Q) : Prop :=
  ∀ q : Q, ∃ w : List α, A.eval w = q

/-- A DFA is reduced (observable) if distinct states accept distinct residual languages. -/
@[expose] def DFAIsReduced (A : DFA α Q) : Prop :=
  ∀ q₁ q₂ : Q, A.acceptsFrom q₁ = A.acceptsFrom q₂ → q₁ = q₂

/-- A DFA is minimal if it is both reachable and reduced. -/
@[expose] def DFAIsMinimal (A : DFA α Q) : Prop :=
  DFAIsReachable A ∧ DFAIsReduced A

/-- The syntactic preorder on states of a DFA (`main.tex` line 574):
`q₁ ⊑ q₂ ↔ ∀ w, δ*_w(q₁) ∈ F → δ*_w(q₂) ∈ F`. -/
@[instance_reducible]
def syntacticPreorder (A : DFA α Q) : Preorder Q where
  le q₁ q₂ := ∀ w : List α, w ∈ A.acceptsFrom q₁ → w ∈ A.acceptsFrom q₂
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ w hw := h₂ w (h₁ w hw)

/-- Bridge from Mathlib's `DFA α Q` to `Cslib.Automata.DA.FinAcc Q α`. -/
def dfaToCslibDA (A : DFA α Q) : Cslib.Automata.DA.FinAcc Q α where
  tr := A.step
  start := A.start
  accept := A.accept

/-- Multi-step transition of `dfaToCslibDA A` agrees with `DFA.evalFrom`. -/
theorem dfaToCslibDA_mtr (A : DFA α Q) (q : Q) (w : List α) :
    (dfaToCslibDA A).mtr q w = A.evalFrom q w := by rfl

/-- The accepted language of `dfaToCslibDA A` equals `A.accepts`. -/
theorem dfaToCslibDA_language (A : DFA α Q) :
    Cslib.Automata.Acceptor.language (dfaToCslibDA A) = A.accepts := by rfl

/-- Any minimal DFA has at most as many states as any other finite DFA recognizing the same
language. -/
theorem card_le_of_isMinimal {Q' : Type*} [Fintype Q] [Fintype Q']
    {A : DFA α Q} {B : DFA α Q'} (hMin : DFAIsMinimal A) (hEq : B.accepts = A.accepts) :
    Fintype.card Q ≤ Fintype.card Q' := by
  classical
  let reach : Q → List α := fun q => Classical.choose (hMin.1 q)
  have hreach : ∀ q, A.eval (reach q) = q := fun q => Classical.choose_spec (hMin.1 q)
  refine Fintype.card_le_of_injective (fun q => B.eval (reach q)) ?_
  intro q₁ q₂ hq
  apply hMin.2
  ext w
  have h1 : w ∈ A.acceptsFrom q₁ ↔ reach q₁ ++ w ∈ A.accepts := by
    change A.evalFrom q₁ w ∈ A.accept ↔ A.evalFrom A.start (reach q₁ ++ w) ∈ A.accept
    rw [DFA.evalFrom_of_append]
    change A.evalFrom q₁ w ∈ A.accept ↔ A.evalFrom (A.eval (reach q₁)) w ∈ A.accept
    rw [hreach q₁]
  have h2 : w ∈ A.acceptsFrom q₂ ↔ reach q₂ ++ w ∈ A.accepts := by
    change A.evalFrom q₂ w ∈ A.accept ↔ A.evalFrom A.start (reach q₂ ++ w) ∈ A.accept
    rw [DFA.evalFrom_of_append]
    change A.evalFrom q₂ w ∈ A.accept ↔ A.evalFrom (A.eval (reach q₂)) w ∈ A.accept
    rw [hreach q₂]
  rw [h1, h2, ← hEq]
  change B.evalFrom B.start (reach q₁ ++ w) ∈ B.accept ↔
    B.evalFrom B.start (reach q₂ ++ w) ∈ B.accept
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append]
  change B.evalFrom (B.eval (reach q₁)) w ∈ B.accept ↔ B.evalFrom (B.eval (reach q₂)) w ∈ B.accept
  dsimp only at hq
  rw [hq]

/-- Equivalence between `DFAIsMinimal A` and Cslib's `IsMinimalAutomaton` from
`Cslib.Computability.Languages.MyhillNerode`. -/
theorem isMinimal_iff_cslib_isMinimalAutomaton {α Q : Type} [Finite Q] (A : DFA α Q) :
    DFAIsMinimal A ↔ (dfaToCslibDA A).IsMinimalAutomaton A.accepts := by
  have hReg : A.accepts.IsRegular := by
    have : Fintype Q := Fintype.ofFinite Q
    exact ⟨Q, inferInstance, A, rfl⟩
  have hFinQ : Finite A.accepts.NerodeQuotient := Language.IsRegular.finite_nerodeQuotient hReg
  constructor
  · rintro ⟨hReach, hRed⟩
    refine ⟨dfaToCslibDA_language A, ?_⟩
    classical
    let reach : Q → List α := fun q => Classical.choose (hReach q)
    have hreach : ∀ q, A.eval (reach q) = q := fun q => Classical.choose_spec (hReach q)
    let φ : Q → A.accepts.NerodeQuotient := fun q => ⟦reach q⟧
    have hφ_inj : Function.Injective φ := by
      intro q₁ q₂ hq
      have hrel : (A.accepts.NerodeCongruence).r (reach q₁) (reach q₂) := Quotient.exact hq
      apply hRed
      ext w
      have hw : reach q₁ ++ w ∈ A.accepts ↔ reach q₂ ++ w ∈ A.accepts := hrel w
      change A.evalFrom q₁ w ∈ A.accept ↔ A.evalFrom q₂ w ∈ A.accept
      rw [← hreach q₁, ← hreach q₂]
      simpa [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] using hw
    have hφ_surj : Function.Surjective φ := by
      intro c
      induction c using Quotient.inductionOn with
      | h u =>
        refine ⟨A.eval u, Quotient.sound ?_⟩
        intro w
        have heq : A.eval (reach (A.eval u)) = A.eval u := hreach (A.eval u)
        change A.evalFrom A.start (reach (A.eval u) ++ w) ∈ A.accept ↔
          A.evalFrom A.start (u ++ w) ∈ A.accept
        rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append]
        change A.evalFrom (A.eval (reach (A.eval u))) w ∈ A.accept ↔
          A.evalFrom (A.eval u) w ∈ A.accept
        rw [heq]
    exact Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
  · intro hCslib
    obtain ⟨φ, hφ, _⟩ := Cslib.Automata.DA.FinAcc.unique_minimal A.accepts hReg hCslib
    have hφ' : ∀ x : List α, φ (A.eval x) = ⟦x⟧ := fun x => by
      have hx := hφ x
      rwa [dfaToCslibDA_mtr] at hx
    refine ⟨?_, ?_⟩
    · intro q
      induction h : φ q using Quotient.inductionOn with
      | h w =>
        refine ⟨w, ?_⟩
        apply φ.injective
        rw [hφ' w, h]
    · intro q₁ q₂ hacc
      have h1 : ∃ w₁, A.eval w₁ = q₁ := by
        induction h : φ q₁ using Quotient.inductionOn with
        | h w => exact ⟨w, φ.injective (by rw [hφ' w, h])⟩
      have h2 : ∃ w₂, A.eval w₂ = q₂ := by
        induction h : φ q₂ using Quotient.inductionOn with
        | h w => exact ⟨w, φ.injective (by rw [hφ' w, h])⟩
      obtain ⟨w₁, rfl⟩ := h1
      obtain ⟨w₂, rfl⟩ := h2
      apply φ.injective
      rw [hφ' w₁, hφ' w₂]
      apply Quotient.sound
      intro z
      have hz : z ∈ A.acceptsFrom (A.eval w₁) ↔ z ∈ A.acceptsFrom (A.eval w₂) := by rw [hacc]
      simpa [DFA.mem_acceptsFrom, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] using hz

end Minimality

/-! ### Structure of minimal quasi-ordered automata (`lemma:minimal-qo-automata-structure`) -/

section MinimalStructure

variable {α : Type u} {Q : Type v} [Preorder α] [Preorder Q]

/-- Any two comparable states in a `QOAutomaton` have nested residual languages. -/
theorem QOAutomaton.acceptsFrom_le_of_le (A : QOAutomaton α Q) {q₁ q₂ : Q} (h : q₁ ≤ q₂) :
    ∀ w : List α, w ∈ A.toDFA.acceptsFrom q₁ → w ∈ A.toDFA.acceptsFrom q₂ := by
  intro w hw
  rw [DFA.mem_acceptsFrom] at hw ⊢
  exact A.accept_upper (A.evalFrom_mono (List.SublistForall₂.is_refl.refl w) h) hw

/-- A path in `A` is non-looping if every transition along it strictly changes the state. -/
def IsNonLoopingPath (A : DFA α Q) (q : Q) : List α → Prop
  | [] => True
  | a :: w => A.step q a ≠ q ∧ IsNonLoopingPath A (A.step q a) w

/-- **Lemma `lemma:minimal-qo-automata-structure`** (`main.tex` lines 627–661):
for any minimal quasi-ordered automaton `A`:
1. `(Q, ⊑)` is antisymmetric (a partial order), so non-loop transitions are acyclic;
2. the initial state `A.start` is the minimum of `(Q, ⊑)`;
3. unless `L(A)` is empty, an accepting state is reachable from every state;
4. there is at most one accepting state, and any accepting state is the maximum of `(Q, ⊑)`. -/
theorem minimal_qo_automata_structure (A : QOAutomaton α Q) (hMin : DFAIsMinimal A.toDFA) :
    (∀ ⦃q₁ q₂ : Q⦄, q₁ ≤ q₂ → q₂ ≤ q₁ → q₁ = q₂) ∧
      (∀ q : Q, ∀ w : List α, w ≠ [] → IsNonLoopingPath A.toDFA q w → A.toDFA.evalFrom q w ≠ q) ∧
      (∀ q : Q, A.start ≤ q) ∧
      ((∃ w : List α, w ∈ A.toDFA.accepts) →
        ∀ q : Q, ∃ w : List α, A.toDFA.evalFrom q w ∈ A.accept) ∧
      A.accept.Subsingleton ∧
      (∀ qF ∈ A.accept, ∀ q : Q, q ≤ qF) := by
  have hanti : ∀ ⦃q₁ q₂ : Q⦄, q₁ ≤ q₂ → q₂ ≤ q₁ → q₁ = q₂ := fun q₁ q₂ h₁₂ h₂₁ =>
    hMin.2 q₁ q₂ (Language.ext fun w =>
      ⟨A.acceptsFrom_le_of_le h₁₂ w, A.acceptsFrom_le_of_le h₂₁ w⟩)
  have hacyc : ∀ q : Q, ∀ w : List α, w ≠ [] → IsNonLoopingPath A.toDFA q w →
      A.toDFA.evalFrom q w ≠ q := by
    intro q w hne hnl heq
    cases w with
    | nil => exact hne rfl
    | cons a w' =>
      have h1 : q ≤ A.step q a := A.le_step a q
      have h2 : A.step q a ≤ A.toDFA.evalFrom (A.step q a) w' := A.le_evalFrom (A.step q a) w'
      rw [DFA.evalFrom_cons] at heq
      rw [heq] at h2
      exact hnl.1 (hanti h2 h1)
  have hbot : ∀ q : Q, A.start ≤ q := by
    intro q
    obtain ⟨u, rfl⟩ := hMin.1 q
    exact A.le_evalFrom A.start u
  have haccReach : (∃ w : List α, w ∈ A.toDFA.accepts) →
      ∀ q : Q, ∃ w : List α, A.toDFA.evalFrom q w ∈ A.accept := by
    rintro ⟨v, hv⟩ q
    refine ⟨v, ?_⟩
    exact A.accept_upper (A.evalFrom_mono (List.SublistForall₂.is_refl.refl v) (hbot q)) hv
  have haccAll : ∀ qF ∈ A.accept, A.toDFA.acceptsFrom qF = ⊤ := by
    intro qF hqF
    ext w
    change A.toDFA.evalFrom qF w ∈ A.accept ↔ True
    exact iff_true_intro (A.accept_upper (A.le_evalFrom qF w) hqF)
  have hsub : A.accept.Subsingleton := by
    intro q₁ hq₁ q₂ hq₂
    exact hMin.2 q₁ q₂ ((haccAll q₁ hq₁).trans (haccAll q₂ hq₂).symm)
  have htop : ∀ qF ∈ A.accept, ∀ q : Q, q ≤ qF := by
    intro qF hqF q
    obtain ⟨u, hu⟩ := hMin.1 qF
    have hne : ∃ w : List α, w ∈ A.toDFA.accepts := ⟨u, by
      change A.toDFA.eval u ∈ A.accept; rw [hu]; exact hqF⟩
    obtain ⟨v, hv⟩ := haccReach hne q
    have heq : A.toDFA.evalFrom q v = qF := hsub hv hqF
    exact heq ▸ A.le_evalFrom q v
  exact ⟨hanti, hacyc, hbot, haccReach, hsub, htop⟩

end MinimalStructure

/-- The canonical minimal quasi-ordered automaton for an upwards-closed language `U`
(`main.tex` lines 619–625), built on Mathlib's `Language.toDFA` (whose default subtype inclusion
order on `Set.range U.leftQuotient` is precisely the syntactic preorder). -/
def canonicalMinimalQOAutomaton {α : Type u} [Preorder α] {U : Language α}
    (hU : IsUpperSet (Subword.ofList '' (U : Set (List α)))) :
    QOAutomaton α (Set.range U.leftQuotient) where
  toDFA := U.toDFA
  step_mono := by
    rintro a₁ a₂ ⟨_, ⟨u₁, rfl⟩⟩ ⟨_, ⟨u₂, rfl⟩⟩ ha hq w hw
    have hw' : w ∈ (U.leftQuotient u₁).leftQuotient [a₁] := hw
    have hw₁ : [a₁] ++ w ∈ U.leftQuotient u₁ := by
      simpa [Language.mem_leftQuotient, List.append_assoc] using hw'
    have hw₂ : [a₁] ++ w ∈ U.leftQuotient u₂ := hq hw₁
    have hu₂ : u₂ ++ ([a₁] ++ w) ∈ U := (Language.mem_leftQuotient u₂ _).mp hw₂
    have hsub : List.SublistForall₂ (· ≤ ·) (u₂ ++ [a₁] ++ w) (u₂ ++ [a₂] ++ w) :=
      Subword.sublistForall₂_append
        (Subword.sublistForall₂_append (List.SublistForall₂.is_refl.refl u₂)
          (List.SublistForall₂.cons ha List.SublistForall₂.nil))
        (List.SublistForall₂.is_refl.refl w)
    have hu₂_set : u₂ ++ [a₁] ++ w ∈ (U : Set (List α)) := by
      simpa [List.append_assoc] using hu₂
    have hu₂' : Subword.ofList (u₂ ++ [a₂] ++ w) ∈ Subword.ofList '' (U : Set (List α)) :=
      hU hsub ⟨u₂ ++ [a₁] ++ w, hu₂_set, rfl⟩
    rcases hu₂' with ⟨v, hvU, heq⟩
    have hv : v = u₂ ++ [a₂] ++ w := congrArg Subword.toList heq
    rw [hv] at hvU
    have hvU_lang : u₂ ++ ([a₂] ++ w) ∈ U := by
      change u₂ ++ [a₂] ++ w ∈ U at hvU
      simpa [List.append_assoc] using hvU
    change w ∈ (U.leftQuotient u₂).leftQuotient [a₂]
    rwa [Language.mem_leftQuotient, Language.mem_leftQuotient]
  le_step := by
    rintro a ⟨_, ⟨u, rfl⟩⟩ w hw
    have hu : u ++ w ∈ U := (Language.mem_leftQuotient u w).mp hw
    have hsub : List.SublistForall₂ (· ≤ ·) (u ++ w) (u ++ [a] ++ w) :=
      Subword.sublistForall₂_append
        (Subword.sublistForall₂_append_left u [a])
        (List.SublistForall₂.is_refl.refl w)
    have hu' : Subword.ofList (u ++ [a] ++ w) ∈ Subword.ofList '' (U : Set (List α)) :=
      hU hsub ⟨u ++ w, hu, rfl⟩
    rcases hu' with ⟨v, hvU, heq⟩
    have hv : v = u ++ [a] ++ w := congrArg Subword.toList heq
    rw [hv] at hvU
    have hvU_lang : u ++ ([a] ++ w) ∈ U := by
      change u ++ [a] ++ w ∈ U at hvU
      simpa [List.append_assoc] using hvU
    change w ∈ (U.leftQuotient u).leftQuotient [a]
    rwa [Language.mem_leftQuotient, Language.mem_leftQuotient]
  accept_upper := by
    rintro ⟨_, ⟨u₁, rfl⟩⟩ ⟨_, ⟨u₂, rfl⟩⟩ hq hacc
    rw [Language.mem_accept_toDFA] at hacc ⊢
    exact hq hacc

private lemma toDFA_eval_val {α : Type u} (U : Language α) (u : List α) :
    (U.toDFA.eval u).val = U.leftQuotient u := by
  induction u using List.reverseRecOn with
  | nil => simp [Language.leftQuotient_nil, Language.start_toDFA]
  | append_singleton u a ih =>
    rw [DFA.eval_append_singleton, Language.step_toDFA, ih, Language.leftQuotient_append]

/-- Mathlib's Myhill–Nerode automaton `L.toDFA` is minimal for every language `L`. -/
theorem toDFA_isMinimal {α : Type u} (L : Language α) : DFAIsMinimal L.toDFA := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, u, rfl⟩
    exact ⟨u, Subtype.ext (toDFA_eval_val L u)⟩
  · rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩ hacc
    apply Subtype.ext
    ext w
    have hu : w ∈ L.toDFA.acceptsFrom ⟨L.leftQuotient u, ⟨u, rfl⟩⟩ ↔ w ∈ L.leftQuotient u := by
      have h1 : L.toDFA.eval u = ⟨L.leftQuotient u, ⟨u, rfl⟩⟩ := Subtype.ext (toDFA_eval_val L u)
      rw [← h1, ← Language.leftQuotient_accepts_apply, Language.accepts_toDFA]
    have hv : w ∈ L.toDFA.acceptsFrom ⟨L.leftQuotient v, ⟨v, rfl⟩⟩ ↔ w ∈ L.leftQuotient v := by
      have h1 : L.toDFA.eval v = ⟨L.leftQuotient v, ⟨v, rfl⟩⟩ := Subtype.ext (toDFA_eval_val L v)
      rw [← h1, ← Language.leftQuotient_accepts_apply, Language.accepts_toDFA]
    rw [← hu, ← hv, hacc]

/-- `canonicalMinimalQOAutomaton hU` recognizes `U` and its underlying DFA is minimal. -/
theorem canonicalMinimalQOAutomaton_spec {α : Type u} [Preorder α] {U : Language α}
    (hU : IsUpperSet (Subword.ofList '' (U : Set (List α)))) :
    (canonicalMinimalQOAutomaton hU).toDFA.accepts = U ∧
      DFAIsMinimal (canonicalMinimalQOAutomaton hU).toDFA := by
  refine ⟨U.accepts_toDFA, ?_, ?_⟩
  · rintro ⟨L, ⟨u, rfl⟩⟩
    exact ⟨u, Subtype.ext (toDFA_eval_val U u)⟩
  · intro q₁ q₂ hacc
    apply Subtype.ext
    ext w
    have hq : ∀ q : Set.range U.leftQuotient, w ∈ U.toDFA.acceptsFrom q ↔ w ∈ q.val := by
      rintro ⟨_, ⟨u, rfl⟩⟩
      have heval : U.toDFA.eval u = ⟨U.leftQuotient u, ⟨u, rfl⟩⟩ :=
        Subtype.ext (toDFA_eval_val U u)
      have h1 := Language.leftQuotient_accepts_apply U.toDFA u
      rw [U.accepts_toDFA, heval] at h1
      rw [← h1]
    change U.toDFA.acceptsFrom q₁ = U.toDFA.acceptsFrom q₂ at hacc
    rw [← hq q₁, ← hq q₂, hacc]

/-! ### Computable finite DFAs and polynomial-time upward-closure decision
(`prop:minimal-DFA-quasi-ordered-iff-language-upwards-closed`) -/

/-- A computable finite deterministic automaton with state set `Fin numStates`. -/
structure FinDFA (α : Type u) where
  /-- Number of states. -/
  numStates : ℕ
  /-- Initial state. -/
  start : Fin numStates
  /-- Transition function. -/
  step : Fin numStates → α → Fin numStates
  /-- Boolean acceptance predicate. -/
  acceptBool : Fin numStates → Bool

namespace FinDFA

/-- View a `FinDFA α` as a Mathlib `DFA α (Fin numStates)`. -/
def toDFA {α : Type u} (A : FinDFA α) : DFA α (Fin A.numStates) where
  step := A.step
  start := A.start
  accept := {q | A.acceptBool q = true}

@[simp] theorem toDFA_step {α : Type u} (A : FinDFA α) (q : Fin A.numStates) (a : α) :
    A.toDFA.step q a = A.step q a := by rfl

@[simp] theorem toDFA_start {α : Type u} (A : FinDFA α) : A.toDFA.start = A.start := by rfl

@[simp] theorem mem_toDFA_accept {α : Type u} (A : FinDFA α) (q : Fin A.numStates) :
    q ∈ A.toDFA.accept ↔ A.acceptBool q = true := by rfl

/-- Computable word evaluation on a `FinDFA`. -/
def evalFrom {α : Type u} (A : FinDFA α) (q : Fin A.numStates) (w : List α) : Fin A.numStates :=
  List.foldl A.step q w

/-- `FinDFA.evalFrom` agrees with `DFA.evalFrom` on `A.toDFA`. -/
theorem evalFrom_eq_toDFA {α : Type u} (A : FinDFA α) (q : Fin A.numStates) (w : List α) :
    A.evalFrom q w = A.toDFA.evalFrom q w := by rfl

/-- Computable Boolean acceptance test on a `FinDFA`. -/
def acceptsBool {α : Type u} (A : FinDFA α) (w : List α) : Bool :=
  A.acceptBool (A.evalFrom A.start w)

/-- `A.acceptsBool w = true` iff `w ∈ A.toDFA.accepts`. -/
theorem acceptsBool_eq_true_iff {α : Type u} (A : FinDFA α) (w : List α) :
    A.acceptsBool w = true ↔ w ∈ A.toDFA.accepts := by rfl

end FinDFA

/-- A computable quasi-order structure making a given `FinDFA α` into a quasi-ordered automaton. -/
structure QOOrderOn {α : Type u} [Preorder α] (A : FinDFA α) where
  /-- Computable Boolean quasi-order on `Fin A.numStates`. -/
  leBool : Fin A.numStates → Fin A.numStates → Bool
  /-- Reflexivity of `leBool`. -/
  leBool_refl : ∀ q : Fin A.numStates, leBool q q = true
  /-- Transitivity of `leBool`. -/
  leBool_trans : ∀ q₁ q₂ q₃ : Fin A.numStates,
    leBool q₁ q₂ = true → leBool q₂ q₃ = true → leBool q₁ q₃ = true
  /-- Joint monotonicity of transitions. -/
  step_mono_bool : ∀ ⦃a₁ a₂ : α⦄ ⦃q₁ q₂ : Fin A.numStates⦄,
    a₁ ≤ a₂ → leBool q₁ q₂ = true → leBool (A.step q₁ a₁) (A.step q₂ a₂) = true
  /-- Inflationarity of transitions (`q ⊑ δ(a, q)`). -/
  le_step_bool : ∀ (a : α) (q : Fin A.numStates), leBool q (A.step q a) = true
  /-- Accepting states are upwards-closed under `leBool`. -/
  accept_upper_bool : ∀ ⦃q₁ q₂ : Fin A.numStates⦄,
    leBool q₁ q₂ = true → A.acceptBool q₁ = true → A.acceptBool q₂ = true

/-- A computable finite quasi-ordered automaton on `Fin numStates`. -/
structure FinQOAutomaton (α : Type u) [Preorder α] where
  /-- Underlying finite DFA. -/
  toFinDFA : FinDFA α
  /-- Quasi-order structure on `Fin toFinDFA.numStates`. -/
  order : QOOrderOn toFinDFA

namespace FinQOAutomaton

variable {α : Type u} [Preorder α]

/-- Number of states of a `FinQOAutomaton`. -/
@[expose] def numStates (A : FinQOAutomaton α) : ℕ := A.toFinDFA.numStates

/-- State carrier of a `FinQOAutomaton`, wrapped to carry the automaton's quasi-order without
clashing with `Fin`'s linear order. -/
@[ext]
structure State (A : FinQOAutomaton α) where
  /-- Underlying `Fin` state index. -/
  idx : Fin A.toFinDFA.numStates

instance (A : FinQOAutomaton α) : DecidableEq (State A) :=
  fun q₁ q₂ => decidable_of_iff (q₁.idx = q₂.idx) (by cases q₁; cases q₂; simp)

instance (A : FinQOAutomaton α) : Preorder (State A) where
  le q₁ q₂ := A.order.leBool q₁.idx q₂.idx = true
  le_refl q := A.order.leBool_refl q.idx
  le_trans _ _ _ := A.order.leBool_trans _ _ _

/-- View a `FinQOAutomaton α` as a `QOAutomaton α A.State`. -/
def toQOAutomaton (A : FinQOAutomaton α) : QOAutomaton α A.State where
  step q a := ⟨A.toFinDFA.step q.idx a⟩
  start := ⟨A.toFinDFA.start⟩
  accept := {q | A.toFinDFA.acceptBool q.idx = true}
  step_mono := fun _ _ _ _ ha hq => A.order.step_mono_bool ha hq
  le_step := fun a q => A.order.le_step_bool a q.idx
  accept_upper := fun _ _ hle hacc => A.order.accept_upper_bool hle hacc

/-- State evaluation on `A.toQOAutomaton` tracks `A.toFinDFA.toDFA`. -/
theorem toQOAutomaton_evalFrom_idx (A : FinQOAutomaton α) (q : A.State) (w : List α) :
    (A.toQOAutomaton.toDFA.evalFrom q w).idx = A.toFinDFA.toDFA.evalFrom q.idx w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih ⟨A.toFinDFA.step q.idx a⟩

/-- Acceptance predicate of `A.toQOAutomaton` agrees with `A.toFinDFA.acceptBool`. -/
theorem toQOAutomaton_mem_accept (A : FinQOAutomaton α) (q : A.State) :
    q ∈ A.toQOAutomaton.accept ↔ A.toFinDFA.acceptBool q.idx = true := by rfl

/-- `A.toQOAutomaton` recognizes the exact same language as `A.toFinDFA`. -/
theorem toQOAutomaton_accepts (A : FinQOAutomaton α) :
    A.toQOAutomaton.toDFA.accepts = A.toFinDFA.toDFA.accepts := by
  ext w
  change A.toFinDFA.acceptBool (A.toQOAutomaton.toDFA.evalFrom ⟨A.toFinDFA.start⟩ w).idx = true ↔
    A.toFinDFA.acceptBool (A.toFinDFA.toDFA.evalFrom A.toFinDFA.start w) = true
  rw [toQOAutomaton_evalFrom_idx]

/-- `A.toQOAutomaton` is minimal iff `A.toFinDFA` is minimal. -/
theorem toQOAutomaton_isMinimal_iff (A : FinQOAutomaton α) :
    DFAIsMinimal A.toQOAutomaton.toDFA ↔ DFAIsMinimal A.toFinDFA.toDFA := by
  constructor
  · rintro ⟨hR, hRed⟩
    refine ⟨fun q => ?_, fun q₁ q₂ hacc => ?_⟩
    · obtain ⟨w, hw⟩ := hR ⟨q⟩
      refine ⟨w, ?_⟩
      have hidx := toQOAutomaton_evalFrom_idx A ⟨A.toFinDFA.start⟩ w
      change (A.toQOAutomaton.toDFA.eval w).idx = A.toFinDFA.toDFA.eval w at hidx
      rw [← hidx, hw]
    · have hEq : A.toQOAutomaton.toDFA.acceptsFrom ⟨q₁⟩ =
          A.toQOAutomaton.toDFA.acceptsFrom ⟨q₂⟩ := by
        ext w
        change A.toFinDFA.acceptBool (A.toQOAutomaton.toDFA.evalFrom ⟨q₁⟩ w).idx = true ↔
          A.toFinDFA.acceptBool (A.toQOAutomaton.toDFA.evalFrom ⟨q₂⟩ w).idx = true
        rw [toQOAutomaton_evalFrom_idx, toQOAutomaton_evalFrom_idx]
        have hw : w ∈ A.toFinDFA.toDFA.acceptsFrom q₁ ↔ w ∈ A.toFinDFA.toDFA.acceptsFrom q₂ := by
          rw [hacc]
        exact hw
      exact congrArg State.idx (hRed ⟨q₁⟩ ⟨q₂⟩ hEq)
  · rintro ⟨hR, hRed⟩
    refine ⟨fun ⟨q⟩ => ?_, fun ⟨q₁⟩ ⟨q₂⟩ hacc => ?_⟩
    · obtain ⟨w, hw⟩ := hR q
      refine ⟨w, State.ext ?_⟩
      have hidx := toQOAutomaton_evalFrom_idx A ⟨A.toFinDFA.start⟩ w
      exact hidx.trans hw
    · apply State.ext
      apply hRed
      ext w
      have hw : w ∈ A.toQOAutomaton.toDFA.acceptsFrom ⟨q₁⟩ ↔
          w ∈ A.toQOAutomaton.toDFA.acceptsFrom ⟨q₂⟩ := by rw [hacc]
      change A.toFinDFA.acceptBool (A.toFinDFA.toDFA.evalFrom q₁ w) = true ↔
        A.toFinDFA.acceptBool (A.toFinDFA.toDFA.evalFrom q₂ w) = true
      rw [← toQOAutomaton_evalFrom_idx A ⟨q₁⟩ w, ← toQOAutomaton_evalFrom_idx A ⟨q₂⟩ w]
      exact hw

/-- Every `FinQOAutomaton` recognizes an upwards-closed language. -/
theorem accepts_isUpperSet (A : FinQOAutomaton α) :
    IsUpperSet (Subword.ofList '' (A.toFinDFA.toDFA.accepts : Set (List α))) := by
  rw [← A.toQOAutomaton_accepts]
  exact A.toQOAutomaton.accepts_isUpperSet

end FinQOAutomaton

/-! #### Polynomial-time reachability witnesses and separating words (`TimeM ℕ`) -/

section PolyTimeDecision

variable {α : Type u}

/-- Search a list with explicit unit tick per inspected element in `TimeM ℕ`. -/
private def listFindM {β γ : Type*} (f : β → Option γ) : List β → TimeM ℕ (Option γ)
  | [] => TimeM.tick 1 *> pure none
  | b :: bs => do
    TimeM.tick 1
    match f b with
    | some y => pure (some y)
    | none => listFindM f bs

private theorem listFindM_time_le {β γ : Type*} (f : β → Option γ) (l : List β) :
    (listFindM f l).time ≤ l.length + 1 := by
  induction l with
  | nil => simp [listFindM, TimeM.time_seqRight, TimeM.time_tick, TimeM.time_pure]
  | cons b bs ih =>
    simp only [listFindM, TimeM.time_bind, TimeM.time_tick]
    cases f b with
    | some y => simp [TimeM.time_pure]
    | none =>
      simp only [List.length_cons]
      omega

private theorem listFindM_ret_some {β γ : Type*} {f : β → Option γ} {l : List β} {y : γ}
    (h : (listFindM f l).ret = some y) :
    ∃ b ∈ l, f b = some y := by
  induction l with
  | nil =>
    simp [listFindM, TimeM.ret_seqRight, TimeM.ret_pure] at h
  | cons b bs ih =>
    simp only [listFindM, TimeM.ret_bind] at h
    cases hf : f b with
    | some y' =>
      rw [hf] at h
      simp only [TimeM.ret_pure, Option.some.injEq] at h
      exact ⟨b, List.mem_cons_self, by rw [hf, h]⟩
    | none =>
      rw [hf] at h
      obtain ⟨b', hb', hfb'⟩ := ih h
      exact ⟨b', List.mem_cons_of_mem b hb', hfb'⟩

private theorem listFindM_ret_none {β γ : Type*} {f : β → Option γ} {l : List β}
    (h : (listFindM f l).ret = none) :
    ∀ b ∈ l, f b = none := by
  induction l with
  | nil => intro _ hb; cases hb
  | cons b bs ih =>
    simp only [listFindM, TimeM.ret_bind] at h
    cases hf : f b with
    | some y =>
      rw [hf] at h
      simp [TimeM.ret_pure] at h
    | none =>
      rw [hf] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hf
      · exact ih h x hx'

private lemma list_sum_map_le {β : Type*} (l : List β) (f : β → ℕ) (c : ℕ)
    (h : ∀ x ∈ l, f x ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private lemma length_flatMap_const {β γ : Type*} (l : List β) (f : β → List γ) (c : ℕ)
    (h : ∀ x ∈ l, (f x).length = c) :
    (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
    omega

/-- One Bellman-Ford reachability round updating witnesses for all `n` states. -/
private def reachRoundM [FinEnum α] (A : FinDFA α) (cur : Fin A.numStates → Option (List α)) :
    TimeM ℕ (Fin A.numStates → Option (List α)) := do
  let states := List.finRange A.numStates
  let letters := FinEnum.toList α
  let pairs := states.flatMap fun p => letters.map fun a => (p, a)
  let stepQ (q : Fin A.numStates) : TimeM ℕ (Option (List α)) :=
    match cur q with
    | some w => TimeM.tick 1 *> pure (some w)
    | none =>
      listFindM (fun pa : Fin A.numStates × α =>
        match cur pa.1 with
        | some w => if A.step pa.1 pa.2 = q then some (w ++ [pa.2]) else none
        | none => none) pairs
  let totalTime := (states.map fun q => (stepQ q).time).sum
  TimeM.tick totalTime
  pure (fun q => (stepQ q).ret)

/-- `k` rounds of reachability witness computation in `TimeM ℕ`. -/
private def reachIterM [FinEnum α] (A : FinDFA α) :
    ℕ → TimeM ℕ (Fin A.numStates → Option (List α))
  | 0 => do
    TimeM.tick A.numStates
    pure (fun q => if q = A.start then some [] else none)
  | k + 1 => do
    let cur ← reachIterM A k
    reachRoundM A cur

private theorem reachIterM_sound [FinEnum α] (A : FinDFA α) (k : ℕ) (q : Fin A.numStates)
    (w : List α) (h : (reachIterM A k).ret q = some w) :
    A.toDFA.eval w = q ∧ w.length ≤ k := by
  induction k generalizing q w with
  | zero =>
    simp only [reachIterM, TimeM.ret_bind, TimeM.ret_pure] at h
    split_ifs at h with hq
    cases h; exact ⟨hq.symm, le_rfl⟩
  | succ k ih =>
    simp only [reachIterM, TimeM.ret_bind, reachRoundM, TimeM.ret_pure] at h
    cases hcur : (reachIterM A k).ret q with
    | some w' =>
      rw [hcur] at h
      simp only [TimeM.ret_seqRight, TimeM.ret_pure, Option.some.injEq] at h
      subst h
      have ⟨he, hl⟩ := ih q w' hcur
      exact ⟨he, Nat.le_succ_of_le hl⟩
    | none =>
      rw [hcur] at h
      obtain ⟨⟨p, a⟩, _, hpa⟩ := listFindM_ret_some h
      cases hcp : (reachIterM A k).ret p with
      | none => rw [hcp] at hpa; cases hpa
      | some u =>
        rw [hcp] at hpa
        split_ifs at hpa with hstep
        cases hpa
        have ⟨he, hl⟩ := ih p u hcp
        refine ⟨?_, by simp; omega⟩
        rw [DFA.eval_append_singleton, he, FinDFA.toDFA_step, hstep]

private theorem reachIterM_complete [FinEnum α] (A : FinDFA α) (k : ℕ) (w : List α)
    (hlen : w.length ≤ k) :
    ((reachIterM A k).ret (A.toDFA.eval w)).isSome = true := by
  induction k generalizing w with
  | zero =>
    have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hw
    simp [reachIterM]
  | succ k ih =>
    cases hrev : w.reverse with
    | nil =>
      have hw : w = [] := List.reverse_eq_nil_iff.mp hrev
      subst hw
      have h0 : ((reachIterM A k).ret A.start).isSome = true := by
        simpa using ih [] (Nat.zero_le k)
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h0
      simp only [DFA.eval_nil, FinDFA.toDFA_start, reachIterM, TimeM.ret_bind, reachRoundM,
        TimeM.ret_pure, hu, TimeM.ret_seqRight, Option.isSome_some]
    | cons a urev =>
      have hw : w = urev.reverse ++ [a] := by
        have h1 := congrArg List.reverse hrev
        simpa using h1
      subst hw
      have hulen : urev.reverse.length ≤ k := by
        rw [List.length_append, List.length_singleton] at hlen; omega
      have huSome := ih urev.reverse hulen
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp huSome
      simp only [reachIterM, TimeM.ret_bind, reachRoundM, TimeM.ret_pure]
      cases hcur : (reachIterM A k).ret (A.toDFA.eval (urev.reverse ++ [a])) with
      | some _ => simp [TimeM.ret_seqRight]
      | none =>
        by_contra hnone
        have hnone' : (listFindM (fun pa : Fin A.numStates × α =>
            match (reachIterM A k).ret pa.1 with
            | some w =>
              if A.step pa.1 pa.2 = A.step (A.toDFA.eval urev.reverse) a then
                some (w ++ [pa.2])
              else none
            | none => none)
            ((List.finRange A.numStates).flatMap fun p =>
              (FinEnum.toList α).map fun a => (p, a))).ret = none := by
          simpa [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
            DFA.eval_append_singleton, FinDFA.toDFA_step] using hnone
        have hall := listFindM_ret_none hnone' (A.toDFA.eval urev.reverse, a) (by
          simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
          exact ⟨A.toDFA.eval urev.reverse, a, FinEnum.mem_toList a, rfl⟩)
        simp only [hu', ↓reduceIte] at hall
        cases hall

private lemma exists_short_reach_word {α : Type u} {Q : Type v} [Fintype Q]
    (A : DFA α Q) {q : Q} (h : ∃ w : List α, A.eval w = q) :
    ∃ w : List α, A.eval w = q ∧ w.length < Fintype.card Q := by
  classical
  have hex : ∃ n : ℕ, ∃ w : List α, A.eval w = q ∧ w.length = n := by
    obtain ⟨w, hw⟩ := h; exact ⟨w.length, w, hw, rfl⟩
  let m := Nat.find hex
  obtain ⟨w, hw, hlen⟩ := Nat.find_spec hex
  refine ⟨w, hw, ?_⟩
  by_contra hge
  have hcard : Fintype.card Q ≤ w.length := by omega
  obtain ⟨_, a, b, c, rfl, _, hbne, ha, hb, hc⟩ := A.evalFrom_split hcard hw
  have hshort : A.eval (a ++ c) = q := by
    rw [DFA.eval, DFA.evalFrom_of_append, ha, hc]
  have hlt : (a ++ c).length < m := by
    have hbpos : 0 < b.length := List.length_pos_iff.mpr hbne
    have hlen' : (a ++ b ++ c).length = m := hlen
    simp only [List.length_append] at hlen' ⊢
    omega
  exact Nat.find_min hex hlt ⟨a ++ c, hshort, rfl⟩

private theorem reachIterM_time_le [FinEnum α] (A : FinDFA α) (k : ℕ) :
    (reachIterM A k).time ≤ A.numStates + k * A.numStates * (A.numStates * FinEnum.card α + 1) := by
  induction k with
  | zero =>
    simp [reachIterM]
  | succ k ih =>
    simp only [reachIterM, TimeM.time_bind, reachRoundM, TimeM.time_tick,
      TimeM.time_pure, add_zero]
    have hlen_pairs :
        ((List.finRange A.numStates).flatMap fun p =>
          (FinEnum.toList α).map fun a => (p, a)).length =
        A.numStates * FinEnum.card α := by
      have h1 := length_flatMap_const (List.finRange A.numStates)
        (fun p => (FinEnum.toList α).map fun a => (p, a)) (FinEnum.card α)
        (fun _ _ => by simp [FinEnum.toList])
      simpa [List.length_finRange] using h1
    have hround :
        ((List.finRange A.numStates).map fun q =>
          (match (reachIterM A k).ret q with
          | some w => TimeM.tick 1 *> pure (some w)
          | none =>
            listFindM (fun pa : Fin A.numStates × α =>
              match (reachIterM A k).ret pa.1 with
              | some w => if A.step pa.1 pa.2 = q then some (w ++ [pa.2]) else none
              | none => none)
              ((List.finRange A.numStates).flatMap fun p =>
                (FinEnum.toList α).map fun a => (p, a))).time).sum ≤
        A.numStates * (A.numStates * FinEnum.card α + 1) := by
      have hsum := list_sum_map_le (List.finRange A.numStates)
        (fun q => (match (reachIterM A k).ret q with
          | some w => TimeM.tick 1 *> pure (some w)
          | none =>
            listFindM (fun pa : Fin A.numStates × α =>
              match (reachIterM A k).ret pa.1 with
              | some w => if A.step pa.1 pa.2 = q then some (w ++ [pa.2]) else none
              | none => none)
              ((List.finRange A.numStates).flatMap fun p =>
                (FinEnum.toList α).map fun a => (p, a))).time)
        (A.numStates * FinEnum.card α + 1)
        (fun q _ => by
          cases (reachIterM A k).ret q with
          | some w =>
            simp only [TimeM.time_seqRight, TimeM.time_tick, TimeM.time_pure, add_zero]
            omega
          | none =>
            exact (listFindM_time_le _ _).trans (by rw [hlen_pairs]))
      simpa [List.length_finRange] using hsum
    calc
      (reachIterM A k).time + _ ≤
          (A.numStates + k * A.numStates * (A.numStates * FinEnum.card α + 1)) +
            A.numStates * (A.numStates * FinEnum.card α + 1) := Nat.add_le_add ih hround
      _ = A.numStates + (k + 1) * A.numStates * (A.numStates * FinEnum.card α + 1) := by ring

/-- One reverse-BFS round updating separating words for all pairs `(q₁, q₂) : Fin n × Fin n`. -/
private def sepRoundM [FinEnum α] (A : FinDFA α)
    (cur : Fin A.numStates × Fin A.numStates → Option (List α)) :
    TimeM ℕ (Fin A.numStates × Fin A.numStates → Option (List α)) := do
  let states := List.finRange A.numStates
  let letters := FinEnum.toList α
  let pairs := states.flatMap fun q₁ => states.map fun q₂ => (q₁, q₂)
  let stepP (p : Fin A.numStates × Fin A.numStates) : TimeM ℕ (Option (List α)) :=
    match cur p with
    | some v => TimeM.tick 1 *> pure (some v)
    | none =>
      listFindM (fun a : α =>
        match cur (A.step p.1 a, A.step p.2 a) with
        | some v => some (a :: v)
        | none => none) letters
  let totalTime := (pairs.map fun p => (stepP p).time).sum
  TimeM.tick totalTime
  pure (fun p => (stepP p).ret)

/-- `k` rounds of separating-word dynamic programming in `TimeM ℕ`. -/
private def sepIterM [FinEnum α] (A : FinDFA α) :
    ℕ → TimeM ℕ (Fin A.numStates × Fin A.numStates → Option (List α))
  | 0 => do
    TimeM.tick (A.numStates * A.numStates)
    pure (fun p => if A.acceptBool p.1 && !A.acceptBool p.2 then some [] else none)
  | k + 1 => do
    let cur ← sepIterM A k
    sepRoundM A cur

private theorem sepIterM_sound [FinEnum α] (A : FinDFA α) (k : ℕ)
    (p : Fin A.numStates × Fin A.numStates) (v : List α)
    (h : (sepIterM A k).ret p = some v) :
    v ∈ A.toDFA.acceptsFrom p.1 ∧ v ∉ A.toDFA.acceptsFrom p.2 ∧ v.length ≤ k := by
  induction k generalizing p v with
  | zero =>
    simp only [sepIterM, TimeM.ret_bind, TimeM.ret_pure] at h
    split_ifs at h with hp
    cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact ⟨hp.1, by simp [DFA.mem_acceptsFrom, FinDFA.mem_toDFA_accept, hp.2], le_rfl⟩
  | succ k ih =>
    simp only [sepIterM, TimeM.ret_bind, sepRoundM, TimeM.ret_pure] at h
    cases hcur : (sepIterM A k).ret p with
    | some v' =>
      rw [hcur] at h
      simp only [TimeM.ret_seqRight, TimeM.ret_pure, Option.some.injEq] at h
      subst h
      obtain ⟨h1, h2, h3⟩ := ih p v' hcur
      exact ⟨h1, h2, Nat.le_succ_of_le h3⟩
    | none =>
      rw [hcur] at h
      obtain ⟨a, _, ha⟩ := listFindM_ret_some h
      cases hnext : (sepIterM A k).ret (A.step p.1 a, A.step p.2 a) with
      | none => rw [hnext] at ha; cases ha
      | some v' =>
        rw [hnext] at ha
        cases ha
        obtain ⟨h1, h2, h3⟩ := ih (A.step p.1 a, A.step p.2 a) v' hnext
        refine ⟨h1, h2, by simp; omega⟩

private theorem sepIterM_complete [FinEnum α] (A : FinDFA α) (k : ℕ)
    (p : Fin A.numStates × Fin A.numStates) (v : List α)
    (hv1 : v ∈ A.toDFA.acceptsFrom p.1) (hv2 : v ∉ A.toDFA.acceptsFrom p.2)
    (hlen : v.length ≤ k) :
    ((sepIterM A k).ret p).isSome = true := by
  induction k generalizing p v with
  | zero =>
    have hv : v = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hv
    simp only [DFA.mem_acceptsFrom, DFA.evalFrom_nil, FinDFA.mem_toDFA_accept] at hv1 hv2
    have hv2' : A.acceptBool p.2 = false := Bool.eq_false_iff.mpr hv2
    simp [sepIterM, hv1, hv2']
  | succ k ih =>
    cases v with
    | nil =>
      have h0 := ih p [] hv1 hv2 (Nat.zero_le k)
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h0
      simp [sepIterM, TimeM.ret_bind, sepRoundM, TimeM.ret_pure, hu, TimeM.ret_seqRight]
    | cons a v' =>
      have hnext := ih (A.step p.1 a, A.step p.2 a) v' hv1 hv2 (by simp at hlen; omega)
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hnext
      simp only [sepIterM, TimeM.ret_bind, sepRoundM, TimeM.ret_pure]
      cases hcur : (sepIterM A k).ret p with
      | some _ => simp [TimeM.ret_seqRight]
      | none =>
        by_contra hnone
        have hnone' : (listFindM (fun a : α =>
            match (sepIterM A k).ret (A.step p.1 a, A.step p.2 a) with
            | some v => some (a :: v)
            | none => none) (FinEnum.toList α)).ret = none := by
          cases hres : (listFindM (fun a : α =>
              match (sepIterM A k).ret (A.step p.1 a, A.step p.2 a) with
              | some v => some (a :: v)
              | none => none) (FinEnum.toList α)).ret with
          | none => rfl
          | some _ => simp [hres] at hnone
        have hall := listFindM_ret_none hnone' a (FinEnum.mem_toList a)
        simp [hu] at hall

private lemma exists_short_sep_word {α : Type u} (A : FinDFA α)
    {q₁ q₂ : Fin A.numStates}
    (h : ∃ v : List α, v ∈ A.toDFA.acceptsFrom q₁ ∧ v ∉ A.toDFA.acceptsFrom q₂) :
    ∃ v : List α, v ∈ A.toDFA.acceptsFrom q₁ ∧ v ∉ A.toDFA.acceptsFrom q₂ ∧
      v.length < A.numStates * A.numStates := by
  classical
  let P : DFA α (Fin A.numStates × Fin A.numStates) := A.toDFA.inter A.toDFAᶜ
  have hex : ∃ n : ℕ, ∃ v : List α,
      v ∈ A.toDFA.acceptsFrom q₁ ∧ v ∉ A.toDFA.acceptsFrom q₂ ∧ v.length = n := by
    obtain ⟨v, h1, h2⟩ := h; exact ⟨v.length, v, h1, h2, rfl⟩
  let m := Nat.find hex
  obtain ⟨v, hv1, hv2, hlen⟩ := Nat.find_spec hex
  refine ⟨v, hv1, hv2, ?_⟩
  by_contra hge
  have hcard : Fintype.card (Fin A.numStates × Fin A.numStates) ≤ v.length := by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega
  obtain ⟨r, a, b, c, rfl, _, hbne, ha, hb, hc⟩ :=
    P.evalFrom_split (s := (q₁, q₂)) hcard rfl
  have hshort : P.evalFrom (q₁, q₂) (a ++ c) = P.evalFrom (q₁, q₂) (a ++ b ++ c) := by
    rw [DFA.evalFrom_of_append, ha, hc]
  have hacc : ∀ w : List α, P.evalFrom (q₁, q₂) w =
      (A.toDFA.evalFrom q₁ w, A.toDFA.evalFrom q₂ w) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w x ih =>
      rw [DFA.evalFrom_append_singleton, ih, DFA.evalFrom_append_singleton,
        DFA.evalFrom_append_singleton]
      rfl
  rw [hacc, hacc] at hshort
  have h1 : A.toDFA.evalFrom q₁ (a ++ c) = A.toDFA.evalFrom q₁ (a ++ b ++ c) :=
    congrArg Prod.fst hshort
  have h2 : A.toDFA.evalFrom q₂ (a ++ c) = A.toDFA.evalFrom q₂ (a ++ b ++ c) :=
    congrArg Prod.snd hshort
  have hlt : (a ++ c).length < m := by
    have hbpos : 0 < b.length := List.length_pos_iff.mpr hbne
    have hlen' : (a ++ b ++ c).length = m := hlen
    simp only [List.length_append] at hlen' ⊢
    omega
  exact Nat.find_min hex hlt ⟨a ++ c, by simpa [DFA.mem_acceptsFrom, h1] using hv1,
    by simpa [DFA.mem_acceptsFrom, h2] using hv2, rfl⟩

private theorem sepIterM_time_le [FinEnum α] (A : FinDFA α) (k : ℕ) :
    (sepIterM A k).time ≤
      A.numStates * A.numStates + k * (A.numStates * A.numStates) * (FinEnum.card α + 1) := by
  induction k with
  | zero =>
    simp [sepIterM]
  | succ k ih =>
    simp only [sepIterM, TimeM.time_bind, sepRoundM, TimeM.time_tick, TimeM.time_pure, add_zero]
    have hlen_pairs :
        ((List.finRange A.numStates).flatMap fun q₁ =>
          (List.finRange A.numStates).map fun q₂ => (q₁, q₂)).length =
        A.numStates * A.numStates := by
      have h1 := length_flatMap_const (List.finRange A.numStates)
        (fun q₁ => (List.finRange A.numStates).map fun q₂ => (q₁, q₂)) A.numStates
        (fun _ _ => by simp [List.length_finRange])
      rwa [List.length_finRange] at h1
    have hlen_letters : (FinEnum.toList α).length = FinEnum.card α := by
      simp [FinEnum.toList]
    have hround :
        (((List.finRange A.numStates).flatMap fun q₁ =>
            (List.finRange A.numStates).map fun q₂ => (q₁, q₂)).map fun p =>
          (match (sepIterM A k).ret p with
          | some v => TimeM.tick 1 *> pure (some v)
          | none =>
            listFindM (fun a : α =>
              match (sepIterM A k).ret (A.step p.1 a, A.step p.2 a) with
              | some v => some (a :: v)
              | none => none) (FinEnum.toList α)).time).sum ≤
        A.numStates * A.numStates * (FinEnum.card α + 1) := by
      have hsum := list_sum_map_le
        ((List.finRange A.numStates).flatMap fun q₁ =>
          (List.finRange A.numStates).map fun q₂ => (q₁, q₂))
        (fun p => (match (sepIterM A k).ret p with
          | some v => TimeM.tick 1 *> pure (some v)
          | none =>
            listFindM (fun a : α =>
              match (sepIterM A k).ret (A.step p.1 a, A.step p.2 a) with
              | some v => some (a :: v)
              | none => none) (FinEnum.toList α)).time)
        (FinEnum.card α + 1)
        (fun p _ => by
          cases (sepIterM A k).ret p with
          | some v =>
            simp only [TimeM.time_seqRight, TimeM.time_tick, TimeM.time_pure, add_zero]
            omega
          | none =>
            exact (listFindM_time_le _ _).trans (by rw [hlen_letters]))
      simpa [hlen_pairs] using hsum
    calc
      (sepIterM A k).time + _ ≤
          (A.numStates * A.numStates +
            k * (A.numStates * A.numStates) * (FinEnum.card α + 1)) +
          A.numStates * A.numStates * (FinEnum.card α + 1) := Nat.add_le_add ih hround
      _ = A.numStates * A.numStates +
          (k + 1) * (A.numStates * A.numStates) * (FinEnum.card α + 1) := by ring

private lemma sep_isNone_iff_acceptsFrom_le [FinEnum α] (A : FinDFA α)
    (q₁ q₂ : Fin A.numStates) :
    ((sepIterM A (A.numStates * A.numStates)).ret (q₁, q₂)).isNone = true ↔
      ∀ w : List α, w ∈ A.toDFA.acceptsFrom q₁ → w ∈ A.toDFA.acceptsFrom q₂ := by
  constructor
  · intro hnone w hw₁
    by_contra hw₂
    obtain ⟨v, hv1, hv2, hvlen⟩ := exists_short_sep_word A ⟨w, hw₁, hw₂⟩
    have hsome := sepIterM_complete A (A.numStates * A.numStates) (q₁, q₂) v hv1 hv2
      (Nat.le_of_lt hvlen)
    cases hsep : (sepIterM A (A.numStates * A.numStates)).ret (q₁, q₂) with
    | none => simp [hsep] at hsome
    | some _ => simp [hsep] at hnone
  · intro hsub
    cases hsep : (sepIterM A (A.numStates * A.numStates)).ret (q₁, q₂) with
    | none => rfl
    | some v =>
      obtain ⟨hv1, hv2, _⟩ := sepIterM_sound A (A.numStates * A.numStates) (q₁, q₂) v hsep
      exact absurd (hsub v hv1) hv2

/-- Scan all `(q, a, b)` with `a ≤ b` for a violation of letter monotonicity. -/
private def checkMonoM [FinEnum α] [Preorder α] [DecidableLE α] (A : FinDFA α)
    (reach : Fin A.numStates → Option (List α))
    (sep : Fin A.numStates × Fin A.numStates → Option (List α)) :
    TimeM ℕ (Option (List α × List α)) :=
  let triples := (List.finRange A.numStates).flatMap fun q =>
    (FinEnum.toList α).flatMap fun a => (FinEnum.toList α).map fun b => (q, a, b)
  listFindM (fun qab : Fin A.numStates × α × α =>
    let (q, a, b) := qab
    if decide (a ≤ b) then
      match sep (A.step q a, A.step q b) with
      | some v =>
        let u := (reach q).getD []
        some (u ++ [a] ++ v, u ++ [b] ++ v)
      | none => none
    else none) triples

/-- Scan all `(q, a)` for a violation of inflationarity `q ⊑ δ(q, a)`. -/
private def checkInflM [FinEnum α] (A : FinDFA α)
    (reach : Fin A.numStates → Option (List α))
    (sep : Fin A.numStates × Fin A.numStates → Option (List α)) :
    TimeM ℕ (Option (List α × List α)) :=
  let pairs := (List.finRange A.numStates).flatMap fun q =>
    (FinEnum.toList α).map fun a => (q, a)
  listFindM (fun qa : Fin A.numStates × α =>
    let (q, a) := qa
    match sep (q, A.step q a) with
    | some v =>
      let u := (reach q).getD []
      some (u ++ v, u ++ [a] ++ v)
    | none => none) pairs

private def buildSyntacticQO [FinEnum α] [Preorder α] [DecidableLE α] (A : FinDFA α)
    (reach : Fin A.numStates → Option (List α))
    (hMono : (checkMonoM A reach (sepIterM A (A.numStates * A.numStates)).ret).ret = none)
    (hInfl : (checkInflM A reach (sepIterM A (A.numStates * A.numStates)).ret).ret = none) :
    QOOrderOn A where
  leBool q₁ q₂ := ((sepIterM A (A.numStates * A.numStates)).ret (q₁, q₂)).isNone
  leBool_refl q := (sep_isNone_iff_acceptsFrom_le A q q).mpr (fun _ h => h)
  leBool_trans q₁ q₂ q₃ h₁₂ h₂₃ :=
    (sep_isNone_iff_acceptsFrom_le A q₁ q₃).mpr fun w hw =>
      (sep_isNone_iff_acceptsFrom_le A q₂ q₃).mp h₂₃ w
        ((sep_isNone_iff_acceptsFrom_le A q₁ q₂).mp h₁₂ w hw)
  step_mono_bool a₁ a₂ q₁ q₂ ha hq := by
    rw [sep_isNone_iff_acceptsFrom_le]
    intro w hw
    have hqsub := (sep_isNone_iff_acceptsFrom_le A q₁ q₂).mp hq
    have hw2 : w ∈ A.toDFA.acceptsFrom (A.step q₂ a₁) := hqsub (a₁ :: w) hw
    have hmem : (q₂, a₁, a₂) ∈
        ((List.finRange A.numStates).flatMap fun q =>
          (FinEnum.toList α).flatMap fun a => (FinEnum.toList α).map fun b => (q, a, b)) := by
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact ⟨q₂, a₁, FinEnum.mem_toList a₁, a₂, FinEnum.mem_toList a₂, rfl⟩
    have hres := listFindM_ret_none hMono (q₂, a₁, a₂) hmem
    simp only [decide_eq_true ha, ↓reduceIte] at hres
    have hsep_none :
        ((sepIterM A (A.numStates * A.numStates)).ret (A.step q₂ a₁, A.step q₂ a₂)).isNone =
        true := by
      cases hsp : (sepIterM A (A.numStates * A.numStates)).ret (A.step q₂ a₁, A.step q₂ a₂) with
      | none => rfl
      | some v => rw [hsp] at hres; cases hres
    exact (sep_isNone_iff_acceptsFrom_le A _ _).mp hsep_none w hw2
  le_step_bool a q := by
    have hmem : (q, a) ∈
        ((List.finRange A.numStates).flatMap fun q => (FinEnum.toList α).map fun a => (q, a)) := by
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact ⟨q, a, FinEnum.mem_toList a, rfl⟩
    have hres := listFindM_ret_none hInfl (q, a) hmem
    dsimp only at hres
    cases hsp : (sepIterM A (A.numStates * A.numStates)).ret (q, A.step q a) with
    | none => rfl
    | some v => rw [hsp] at hres; cases hres
  accept_upper_bool q₁ q₂ hle hacc :=
    (sep_isNone_iff_acceptsFrom_le A q₁ q₂).mp hle [] hacc

/-- **Proposition `prop:minimal-DFA-quasi-ordered-iff-language-upwards-closed`**
(`main.tex` lines 561–617): polynomial-time `TimeM ℕ` algorithm deciding whether a reachable
finite DFA `A` recognizes an upwards-closed language in `(α*, ⪯*)`, returning either a
`QOOrderOn A` (the syntactic QO making `A` a quasi-ordered automaton) or a witness pair `(w, w')`
with `w ⪯* w'`, `w ∈ L(A)`, and `w' ∉ L(A)`. -/
def decideUpwardClosedM [FinEnum α] [Preorder α] [DecidableLE α] (A : FinDFA α) :
    TimeM ℕ (QOOrderOn A ⊕ (List α × List α)) :=
  let reachM := reachIterM A A.numStates
  let sepM := sepIterM A (A.numStates * A.numStates)
  let monoM := checkMonoM A reachM.ret sepM.ret
  match hMono : monoM.ret with
  | some ww => ⟨Sum.inr ww, reachM.time + sepM.time + monoM.time⟩
  | none =>
    let inflM := checkInflM A reachM.ret sepM.ret
    match hInfl : inflM.ret with
    | some ww => ⟨Sum.inr ww, reachM.time + sepM.time + monoM.time + inflM.time⟩
    | none =>
      ⟨Sum.inl (buildSyntacticQO A reachM.ret hMono hInfl),
        reachM.time + sepM.time + monoM.time + inflM.time⟩

private lemma decideUpwardClosedM_ret_of_mono_some [FinEnum α] [Preorder α] [DecidableLE α]
    (A : FinDFA α) {ww : List α × List α}
    (h : (checkMonoM A (reachIterM A A.numStates).ret
      (sepIterM A (A.numStates * A.numStates)).ret).ret = some ww) :
    (decideUpwardClosedM A).ret = Sum.inr ww := by
  unfold decideUpwardClosedM
  dsimp only
  split
  · rename_i ww' h'; rw [h] at h'; cases h'; rfl
  · rename_i h'; rw [h] at h'; cases h'

private lemma decideUpwardClosedM_ret_of_infl_some [FinEnum α] [Preorder α] [DecidableLE α]
    (A : FinDFA α) {ww : List α × List α}
    (h1 : (checkMonoM A (reachIterM A A.numStates).ret
      (sepIterM A (A.numStates * A.numStates)).ret).ret = none)
    (h2 : (checkInflM A (reachIterM A A.numStates).ret
      (sepIterM A (A.numStates * A.numStates)).ret).ret = some ww) :
    (decideUpwardClosedM A).ret = Sum.inr ww := by
  unfold decideUpwardClosedM
  dsimp only
  split
  · rename_i _ h'; rw [h1] at h'; cases h'
  · split
    · rename_i _ ww' h'; rw [h2] at h'; cases h'; rfl
    · rename_i _ h'; rw [h2] at h'; cases h'

private lemma decideUpwardClosedM_ret_of_none [FinEnum α] [Preorder α] [DecidableLE α]
    (A : FinDFA α)
    (h1 : (checkMonoM A (reachIterM A A.numStates).ret
      (sepIterM A (A.numStates * A.numStates)).ret).ret = none)
    (h2 : (checkInflM A (reachIterM A A.numStates).ret
      (sepIterM A (A.numStates * A.numStates)).ret).ret = none) :
    (decideUpwardClosedM A).ret =
      Sum.inl (buildSyntacticQO A (reachIterM A A.numStates).ret h1 h2) := by
  unfold decideUpwardClosedM
  dsimp only
  split
  · rename_i _ h'; rw [h1] at h'; cases h'
  · split
    · rename_i _ _ h'; rw [h2] at h'; cases h'
    · rfl

/-- Soundness and completeness of `decideUpwardClosedM`
(`prop:minimal-DFA-quasi-ordered-iff-language-upwards-closed`, `main.tex` lines 561–617). -/
theorem decideUpwardClosedM_spec [FinEnum α] [Preorder α] [DecidableLE α]
    (A : FinDFA α) (hReach : DFAIsReachable A.toDFA) :
    match (decideUpwardClosedM A).ret with
    | Sum.inl qo =>
      (∀ q₁ q₂ : Fin A.numStates,
          qo.leBool q₁ q₂ = true ↔
            ∀ w : List α, w ∈ A.toDFA.acceptsFrom q₁ → w ∈ A.toDFA.acceptsFrom q₂) ∧
        IsUpperSet (Subword.ofList '' {w : List α | w ∈ A.toDFA.accepts})
    | Sum.inr (w, w') =>
      List.SublistForall₂ (· ≤ ·) w w' ∧
        w ∈ A.toDFA.accepts ∧
        w' ∉ A.toDFA.accepts ∧
        ¬ IsUpperSet (Subword.ofList '' {w : List α | w ∈ A.toDFA.accepts}) ∧
        w.length ≤ A.numStates * A.numStates + A.numStates + 1 ∧
        w'.length ≤ A.numStates * A.numStates + A.numStates + 1 := by
  have hreach_some : ∀ q : Fin A.numStates, ∃ u : List α,
      (reachIterM A A.numStates).ret q = some u ∧ A.toDFA.eval u = q ∧ u.length ≤ A.numStates := by
    intro q
    obtain ⟨w, hw, hlen⟩ := exists_short_reach_word A.toDFA (hReach q)
    simp only [Fintype.card_fin] at hlen
    have hsome := reachIterM_complete A A.numStates w (Nat.le_of_lt hlen)
    rw [hw] at hsome
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨he, hl⟩ := reachIterM_sound A A.numStates q u hu
    exact ⟨u, hu, he, hl⟩
  cases hmono : (checkMonoM A (reachIterM A A.numStates).ret
      (sepIterM A (A.numStates * A.numStates)).ret).ret with
  | some ww =>
    rw [decideUpwardClosedM_ret_of_mono_some A hmono]
    obtain ⟨⟨q, a, b⟩, _, hqab⟩ := listFindM_ret_some hmono
    dsimp only at hqab
    split_ifs at hqab with hab
    · have hab' : a ≤ b := of_decide_eq_true hab
      cases hsep : (sepIterM A (A.numStates * A.numStates)).ret (A.step q a, A.step q b) with
      | none => rw [hsep] at hqab; cases hqab
      | some v =>
        rw [hsep] at hqab
        cases hqab
        obtain ⟨u, hu_eq, hu_eval, hu_len⟩ := hreach_some q
        obtain ⟨hv1, hv2, hv_len⟩ := sepIterM_sound A (A.numStates * A.numStates) _ v hsep
        have hget : ((reachIterM A A.numStates).ret q).getD [] = u := by simp [hu_eq]
        rw [hget]
        have hsub : List.SublistForall₂ (· ≤ ·) (u ++ [a] ++ v) (u ++ [b] ++ v) :=
          Subword.sublistForall₂_append
            (Subword.sublistForall₂_append (List.SublistForall₂.is_refl.refl u)
              (List.SublistForall₂.cons hab' List.SublistForall₂.nil))
            (List.SublistForall₂.is_refl.refl v)
        have hacc1 : u ++ [a] ++ v ∈ A.toDFA.accepts := by
          rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, DFA.evalFrom_of_append]
          change A.toDFA.evalFrom (A.step (A.toDFA.eval u) a) v ∈ A.toDFA.accept
          rw [hu_eval]; exact hv1
        have hacc2 : u ++ [b] ++ v ∉ A.toDFA.accepts := by
          rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, DFA.evalFrom_of_append]
          change A.toDFA.evalFrom (A.step (A.toDFA.eval u) b) v ∉ A.toDFA.accept
          rw [hu_eval]; exact hv2
        refine ⟨hsub, hacc1, hacc2, ?_, by simp; omega, by simp; omega⟩
        intro hUp
        have hmem := hUp hsub ⟨u ++ [a] ++ v, hacc1, rfl⟩
        rcases hmem with ⟨z, hz, heq⟩
        have hz' : z = u ++ [b] ++ v := congrArg Subword.toList heq
        exact hacc2 (hz' ▸ hz)
  | none =>
    cases hinfl : (checkInflM A (reachIterM A A.numStates).ret
        (sepIterM A (A.numStates * A.numStates)).ret).ret with
    | some ww =>
      rw [decideUpwardClosedM_ret_of_infl_some A hmono hinfl]
      obtain ⟨⟨q, a⟩, _, hqa⟩ := listFindM_ret_some hinfl
      dsimp only at hqa
      cases hsep : (sepIterM A (A.numStates * A.numStates)).ret (q, A.step q a) with
      | none => rw [hsep] at hqa; cases hqa
      | some v =>
        rw [hsep] at hqa
        cases hqa
        obtain ⟨u, hu_eq, hu_eval, hu_len⟩ := hreach_some q
        obtain ⟨hv1, hv2, hv_len⟩ := sepIterM_sound A (A.numStates * A.numStates) _ v hsep
        have hget : ((reachIterM A A.numStates).ret q).getD [] = u := by simp [hu_eq]
        rw [hget]
        have hsub : List.SublistForall₂ (· ≤ ·) (u ++ v) (u ++ [a] ++ v) :=
          Subword.sublistForall₂_append (Subword.sublistForall₂_append_left u [a])
            (List.SublistForall₂.is_refl.refl v)
        have hacc1 : u ++ v ∈ A.toDFA.accepts := by
          rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
          change A.toDFA.evalFrom (A.toDFA.eval u) v ∈ A.toDFA.accept
          rw [hu_eval]; exact hv1
        have hacc2 : u ++ [a] ++ v ∉ A.toDFA.accepts := by
          rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, DFA.evalFrom_of_append]
          change A.toDFA.evalFrom (A.step (A.toDFA.eval u) a) v ∉ A.toDFA.accept
          rw [hu_eval]; exact hv2
        refine ⟨hsub, hacc1, hacc2, ?_, by simp; omega, by simp; omega⟩
        intro hUp
        have hmem := hUp hsub ⟨u ++ v, hacc1, rfl⟩
        rcases hmem with ⟨z, hz, heq⟩
        have hz' : z = u ++ [a] ++ v := congrArg Subword.toList heq
        exact hacc2 (hz' ▸ hz)
    | none =>
      rw [decideUpwardClosedM_ret_of_none A hmono hinfl]
      refine ⟨fun q₁ q₂ => sep_isNone_iff_acceptsFrom_le A q₁ q₂, ?_⟩
      exact FinQOAutomaton.accepts_isUpperSet ⟨A, buildSyntacticQO A _ hmono hinfl⟩

/-- Explicit polynomial-time complexity bound for `decideUpwardClosedM`
(`prop:minimal-DFA-quasi-ordered-iff-language-upwards-closed`, `main.tex` lines 568–569):
polynomial in `A.numStates` (and `FinEnum.card α`). -/
theorem decideUpwardClosedM_time_le [FinEnum α] [Preorder α] [DecidableLE α] (A : FinDFA α) :
    (decideUpwardClosedM A).time ≤
      A.numStates + A.numStates ^ 2 * (A.numStates * FinEnum.card α + 1) +
      (A.numStates ^ 2 + A.numStates ^ 4 * (FinEnum.card α + 1)) +
      (A.numStates * (FinEnum.card α) ^ 2 + 1) +
      (A.numStates * FinEnum.card α + 1) := by
  have h1 : (reachIterM A A.numStates).time ≤
      A.numStates + A.numStates ^ 2 * (A.numStates * FinEnum.card α + 1) := by
    simpa [sq] using reachIterM_time_le A A.numStates
  have h2 : (sepIterM A (A.numStates * A.numStates)).time ≤
      A.numStates ^ 2 + A.numStates ^ 4 * (FinEnum.card α + 1) := by
    have hpow : A.numStates * A.numStates * (A.numStates * A.numStates) = A.numStates ^ 4 := by ring
    simpa [sq, hpow] using sepIterM_time_le A (A.numStates * A.numStates)
  have hlen_mono :
      ((List.finRange A.numStates).flatMap fun q =>
        (FinEnum.toList α).flatMap fun a =>
          (FinEnum.toList α).map fun b => (q, a, b)).length =
      A.numStates * (FinEnum.card α) ^ 2 := by
    have hinner : ∀ q ∈ List.finRange A.numStates,
        ((FinEnum.toList α).flatMap fun a =>
          (FinEnum.toList α).map fun b => (q, a, b)).length = (FinEnum.card α) ^ 2 := by
      intro q _
      have h := length_flatMap_const (FinEnum.toList α)
        (fun a => (FinEnum.toList α).map fun b => (q, a, b)) (FinEnum.card α)
        (fun _ _ => by simp [FinEnum.toList])
      simpa [FinEnum.toList, sq] using h
    have h := length_flatMap_const (List.finRange A.numStates) _ ((FinEnum.card α) ^ 2) hinner
    simpa [List.length_finRange] using h
  have hlen_infl :
      ((List.finRange A.numStates).flatMap fun q =>
        (FinEnum.toList α).map fun a => (q, a)).length =
      A.numStates * FinEnum.card α := by
    have h := length_flatMap_const (List.finRange A.numStates)
      (fun q => (FinEnum.toList α).map fun a => (q, a)) (FinEnum.card α)
      (fun _ _ => by simp [FinEnum.toList])
    simpa [List.length_finRange] using h
  have h3 : (checkMonoM A (reachIterM A A.numStates).ret
      (sepIterM A (A.numStates * A.numStates)).ret).time ≤
      A.numStates * (FinEnum.card α) ^ 2 + 1 :=
    (listFindM_time_le _ _).trans (by rw [hlen_mono])
  have h4 : (checkInflM A (reachIterM A A.numStates).ret
      (sepIterM A (A.numStates * A.numStates)).ret).time ≤
      A.numStates * FinEnum.card α + 1 :=
    (listFindM_time_le _ _).trans (by rw [hlen_infl])
  unfold decideUpwardClosedM
  dsimp only
  split
  · dsimp only; omega
  · split <;> (dsimp only; omega)

end PolyTimeDecision

end Papers.arxiv_2504_21429
