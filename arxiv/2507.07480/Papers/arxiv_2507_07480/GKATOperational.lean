module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Kappé, "On Propositional Program
   Equivalence (extended abstract)", arXiv:2507.07480, https://arxiv.org/abs/2507.07480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2507_07480.KATSemantics

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# GKAT Operational Semantics, Expressivity, and Bisimilarity

This module formalizes the small-step operational semantics of GKAT (Figure 6, `main.tex:511-564`),
its adequacy with respect to guarded-string language semantics, the linear state bound for
reachable GKAT derivatives (`main.tex:389`), the inexpressibility of the deterministic automaton of
Figure 5 (`main.tex:469-486`), and GKAT bisimilarity via `Cslib.LTS.HomBisimilarity`
(`main.tex:570-577`), including the analysis of Footnote 4 (`main.tex:571-573`).

## Main definitions

- `GKATAccept`, `GKATStep`, `gkatAutomaton`: Operational semantics of GKAT terms (`Figure 6`).
- `gkatReach`: Finite set of reachable GKAT derivatives of a term `e`.
- `gkatLTS`, `GKATBisimilar`, `IsGKATBisim`: Labelled transition system (`Cslib.LTS`) and
  bisimilarity (`Cslib.LTS.HomBisimilarity`) on GKAT terms.
- `IsOneSidedGKATBisim`, `IsThreeWayForwardGKATBisim`: Literal 2-clause forward relation of
  `main.tex:571` and its 3-outcome deterministic repair.

## Main results

- `gkatAutomaton_isDeterministic`: Determinism of the Figure 6 transition system.
- `gkatAutomaton_lang_eq`: Operational adequacy (`gkatAutomaton.lang e = gkatGuardLang e`).
- `gkatReach_card_le`: Linear state-space bound `(gkatReach e).card ≤ 2 * e.size` (`main.tex:389`).
- `badAutomaton_not_gkat_expressible`: No GKAT expression has the guarded language of Figure 5
  (`main.tex:481, 484-486`).
- `gkatBisimilar_implies_guardLang_eq`, `not_gkatBisimilar_act_zero_zero`: Bisimilarity implies
  language equivalence and strictly separates `p · 0` from `0` (`main.tex:576`).
- `oneSided_gkatBisim_relates_zero_one`, `isThreeWayForward_iff_isGKATBisim`: Witness and repair
  for Footnote 4 (`main.tex:571-573`).
-/

public section

namespace Papers.arxiv_2507_07480

universe u v

/-! ## Figure 6 operational semantics of GKAT (`main.tex:511-564`) -/

/-- Immediate acceptance `e ⇓ α` of a GKAT expression at atom `α` (`main.tex:514-518`):
`α ≦ E(e)`, i.e. `(skipTest e).evalAtom α`. -/
def GKATAccept {T : Type u} {A : Type v} (e : GExp T A) (α : Atom T) : Prop :=
  (skipTest e).evalAtom α

/-- Characterization of `GKATAccept`. -/
theorem gkatAccept_iff {T : Type u} {A : Type v} (e : GExp T A) (α : Atom T) :
    GKATAccept e α ↔ (skipTest e).evalAtom α := Iff.rfl

@[simp] theorem gkatAccept_test {T : Type u} {A : Type v} (b : BExp T) (α : Atom T) :
    GKATAccept (.test b : GExp T A) α ↔ b.evalAtom α := by
  simp [GKATAccept]

@[simp] theorem gkatAccept_act {T : Type u} {A : Type v} (p : A) (α : Atom T) :
    GKATAccept (.act p : GExp T A) α ↔ False := by
  simp [GKATAccept]

@[simp] theorem gkatAccept_ite {T : Type u} {A : Type v}
    (b : BExp T) (e f : GExp T A) (α : Atom T) :
    GKATAccept (.ite b e f) α ↔
      (b.evalAtom α ∧ GKATAccept e α) ∨ (¬ b.evalAtom α ∧ GKATAccept f α) := by
  simp [GKATAccept]

@[simp] theorem gkatAccept_seq {T : Type u} {A : Type v} (e f : GExp T A) (α : Atom T) :
    GKATAccept (.seq e f) α ↔ GKATAccept e α ∧ GKATAccept f α := by
  simp [GKATAccept]

@[simp] theorem gkatAccept_loop {T : Type u} {A : Type v}
    (b : BExp T) (e : GExp T A) (α : Atom T) :
    GKATAccept (.loop b e) α ↔ ¬ b.evalAtom α := by
  simp [GKATAccept]

/-- Small-step operational transition relation `e —(α|p)→ e'` for GKAT terms
(Figure 6, `main.tex:520-560`). -/
inductive GKATStep {T : Type u} {A : Type v} :
    GExp T A → Atom T → A → GExp T A → Prop where
  /-- `p —(α|p)→ 1`. -/
  | act (p : A) (α : Atom T) :
      GKATStep (.act p) α p (.test .one)
  /-- `e —(α|p)→ e'`, `α ≦ b` ⊢ `e +_b f —(α|p)→ e'`. -/
  | ite_left {b : BExp T} {e f e' : GExp T A} {α : Atom T} {p : A} :
      GKATStep e α p e' → b.evalAtom α → GKATStep (.ite b e f) α p e'
  /-- `f —(α|p)→ f'`, `α ≦ b̄` ⊢ `e +_b f —(α|p)→ f'`. -/
  | ite_right {b : BExp T} {e f f' : GExp T A} {α : Atom T} {p : A} :
      GKATStep f α p f' → ¬ b.evalAtom α → GKATStep (.ite b e f) α p f'
  /-- `e —(α|p)→ e'` ⊢ `e · f —(α|p)→ e' · f`. -/
  | seq_left {e f e' : GExp T A} {α : Atom T} {p : A} :
      GKATStep e α p e' → GKATStep (.seq e f) α p (.seq e' f)
  /-- `e ⇓ α`, `f —(α|p)→ f'` ⊢ `e · f —(α|p)→ f'`. -/
  | seq_right {e f f' : GExp T A} {α : Atom T} {p : A} :
      GKATAccept e α → GKATStep f α p f' → GKATStep (.seq e f) α p f'
  /-- `e —(α|p)→ e'`, `α ≦ b` ⊢ `e^(b) —(α|p)→ e' · e^(b)`. -/
  | loop {b : BExp T} {e e' : GExp T A} {α : Atom T} {p : A} :
      GKATStep e α p e' → b.evalAtom α → GKATStep (.loop b e) α p (.seq e' (.loop b e))

/-- Acceptance and transitions are mutually exclusive in Figure 6. -/
theorem gkatAccept_not_step {T : Type u} {A : Type v} {e e' : GExp T A} {α : Atom T} {p : A}
    (hacc : GKATAccept e α) : ¬ GKATStep e α p e' := by
  intro hstep
  induction hstep with
  | act _ _ =>
    exact (gkatAccept_act _ _).mp hacc
  | ite_left _ hb ih =>
    simp only [gkatAccept_ite] at hacc
    rcases hacc with ⟨_, he⟩ | ⟨hnb, _⟩
    · exact ih he
    · exact hnb hb
  | ite_right _ hnb ih =>
    simp only [gkatAccept_ite] at hacc
    rcases hacc with ⟨hb, _⟩ | ⟨_, hf⟩
    · exact hnb hb
    · exact ih hf
  | seq_left _ ih =>
    simp only [gkatAccept_seq] at hacc
    exact ih hacc.1
  | seq_right _ _ ih =>
    simp only [gkatAccept_seq] at hacc
    exact ih hacc.2
  | loop _ hb _ =>
    simp only [gkatAccept_loop] at hacc
    exact hacc hb

/-- Determinism of `GKATStep`: at any term `e` and atom `α`, there is at most one `(p, e')`. -/
theorem gkatStep_deterministic {T : Type u} {A : Type v}
    {e e₁ e₂ : GExp T A} {α : Atom T} {p₁ p₂ : A}
    (h₁ : GKATStep e α p₁ e₁) (h₂ : GKATStep e α p₂ e₂) :
    p₁ = p₂ ∧ e₁ = e₂ := by
  induction h₁ generalizing p₂ e₂ with
  | act p α =>
    cases h₂
    exact ⟨rfl, rfl⟩
  | ite_left _ hb ih =>
    cases h₂ with
    | ite_left h₂' _ => exact ih h₂'
    | ite_right _ hnb => exact (hnb hb).elim
  | ite_right _ hnb ih =>
    cases h₂ with
    | ite_left _ hb => exact (hnb hb).elim
    | ite_right h₂' _ => exact ih h₂'
  | seq_left h₁' ih =>
    cases h₂ with
    | seq_left h₂' =>
      obtain ⟨rfl, rfl⟩ := ih h₂'
      exact ⟨rfl, rfl⟩
    | seq_right hacc _ =>
      exact (gkatAccept_not_step hacc h₁').elim
  | seq_right hacc _ ih =>
    cases h₂ with
    | seq_left h₂' =>
      exact (gkatAccept_not_step hacc h₂').elim
    | seq_right _ h₂' =>
      exact ih h₂'
  | loop _ _ ih =>
    cases h₂ with
    | loop h₂' _ =>
      obtain ⟨rfl, rfl⟩ := ih h₂'
      exact ⟨rfl, rfl⟩

/-- The guarded-string automaton generated by Figure 6 on GKAT expressions. -/
def gkatAutomaton {T : Type u} {A : Type v} : GSAutomaton T A (GExp T A) where
  step := GKATStep
  accept := GKATAccept

/-- The Figure 6 automaton `gkatAutomaton` is GKAT-deterministic. -/
theorem gkatAutomaton_isDeterministic {T : Type u} {A : Type v} :
    (gkatAutomaton (T := T) (A := A)).IsDeterministic := by
  rw [GSAutomaton.isDeterministic_iff]
  exact ⟨fun _ _ _ _ hacc ↦ gkatAccept_not_step hacc,
    fun _ _ _ _ _ _ h₁ h₂ ↦ gkatStep_deterministic h₁ h₂⟩

/-! ## Operational adequacy: `gkatAutomaton.lang e = gkatGuardLang e` -/

/-- `skipTest e` (`E(e)`) characterizes single-atom guarded strings in `gkatGuardLang e`
(`main.tex:439-450`). -/
theorem mem_gkatGuardLang_single {T : Type u} {A : Type v} (e : GExp T A) (α : Atom T) :
    GuardedString.single α ∈ gkatGuardLang e ↔ GKATAccept e α := by
  induction e with
  | test b =>
    rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_test, guardLang_test,
      single_mem_guardLangBExp, gkatAccept_test]
  | act p =>
    rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_act, guardLang_act, gkatAccept_act]
    simp only [Set.mem_ofPred_eq, iff_false, not_exists]
    intro γ β h
    have htl := congrArg GuardedString.tail h
    simp at htl
  | ite b e f ihe ihf =>
    rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_ite, iteKAT_eq, guardLang_add,
      guardLang_mul, guardLang_mul, guardLang_test, guardLang_test, Set.mem_union,
      mem_fusion_test_left, mem_fusion_test_left, GuardedString.head_single,
      BExp.evalAtom_not, gkatAccept_ite, ← gkatGuardLang_eq_guardLang_toKAT,
      ← gkatGuardLang_eq_guardLang_toKAT]
    exact or_congr (and_congr_right fun _ ↦ ihe) (and_congr_right fun _ ↦ ihf)
  | seq e f ihe ihf =>
    rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_seq, guardLang_mul, mem_fusion,
      gkatAccept_seq, ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT]
    constructor
    · rintro ⟨w₁, hw₁, w₂, hw₂, hlast, hcat⟩
      have hlen := congrArg GuardedString.length hcat
      rw [GuardedString.length_single, GuardedString.length_concat] at hlen
      have hlen1 : w₁.tail = [] := List.eq_nil_of_length_eq_zero (by
        rw [← GuardedString.length_eq_tail_length]; omega)
      have hlen2 : w₂.tail = [] := List.eq_nil_of_length_eq_zero (by
        rw [← GuardedString.length_eq_tail_length]; omega)
      have hhd : α = w₁.head := by
        have h := congrArg GuardedString.head hcat
        simpa using h
      have hw₁_eq : w₁ = GuardedString.single α :=
        GuardedString.ext (by simp [hhd]) (by simpa using hlen1)
      subst hw₁_eq
      simp only [GuardedString.last_single] at hlast
      have hw₂_eq : w₂ = GuardedString.single α :=
        GuardedString.ext (by simp [hlast]) (by simpa using hlen2)
      subst hw₂_eq
      exact ⟨ihe.mp hw₁, ihf.mp hw₂⟩
    · rintro ⟨he, hf⟩
      exact ⟨GuardedString.single α, ihe.mpr he, GuardedString.single α, ihf.mpr hf,
        by simp, by simp⟩
  | loop b e _ =>
    rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_loop, whileKAT_eq, guardLang_mul,
      guardLang_test, mem_fusion_test_right, GuardedString.last_single, BExp.evalAtom_not,
      gkatAccept_loop]
    constructor
    · exact fun h ↦ h.2
    · intro hnb
      refine ⟨?_, hnb⟩
      rw [guardLang_star, mem_fusionStar]
      exact ⟨0, by simp⟩

/-- Single-step characterization of `cons` strings in `gkatGuardLang e`. -/
theorem mem_gkatGuardLang_cons {T : Type u} {A : Type v}
    (e : GExp T A) (α : Atom T) (p : A) (w : GuardedString T A) :
    GuardedString.cons α p w ∈ gkatGuardLang e ↔
      ∃ e', GKATStep e α p e' ∧ w ∈ gkatGuardLang e' := by
  induction e generalizing α p w with
  | test b =>
    rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_test, guardLang_test, mem_guardLangBExp]
    constructor
    · rintro ⟨β, _, h⟩
      exact (GuardedString.single_ne_cons β α p w h.symm).elim
    · rintro ⟨_, hstep, _⟩
      cases hstep
  | act q =>
    rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_act, guardLang_act]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨γ, β, h⟩
      have hhd : α = γ := by
        have hh := congrArg GuardedString.head h
        simpa using hh
      have htl := congrArg GuardedString.tail h
      simp only [GuardedString.tail_cons, GuardedString.tail_step, List.cons.injEq,
        Prod.mk.injEq] at htl
      rcases htl with ⟨⟨rfl, rfl⟩, hwtl⟩
      refine ⟨.test .one, .act p α, ?_⟩
      rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_test, guardLang_test, guardLangBExp_one,
        mem_guardLangOne]
      exact ⟨w.head, GuardedString.ext (by simp) (by simpa using hwtl)⟩
    · rintro ⟨e', hstep, hw⟩
      cases hstep
      rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_test, guardLang_test, guardLangBExp_one,
        mem_guardLangOne] at hw
      rcases hw with ⟨β, rfl⟩
      refine ⟨α, β, ?_⟩
      ext <;> simp
  | ite b e f ihe ihf =>
    rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_ite, iteKAT_eq, guardLang_add,
      guardLang_mul, guardLang_mul, guardLang_test, guardLang_test, Set.mem_union,
      mem_fusion_test_left, mem_fusion_test_left, GuardedString.head_cons, BExp.evalAtom_not,
      ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT]
    constructor
    · rintro (⟨hb, he⟩ | ⟨hnb, hf⟩)
      · rcases (ihe α p w).mp he with ⟨e', hst, hw⟩
        exact ⟨e', .ite_left hst hb, hw⟩
      · rcases (ihf α p w).mp hf with ⟨f', hst, hw⟩
        exact ⟨f', .ite_right hst hnb, hw⟩
    · rintro ⟨e', hstep, hw⟩
      cases hstep with
      | ite_left hst hb =>
        exact Or.inl ⟨hb, (ihe α p w).mpr ⟨e', hst, hw⟩⟩
      | ite_right hst hnb =>
        exact Or.inr ⟨hnb, (ihf α p w).mpr ⟨e', hst, hw⟩⟩
  | seq e f ihe ihf =>
    rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_seq, guardLang_mul, mem_fusion,
      ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT]
    constructor
    · rintro ⟨w₁, hw₁, w₂, hw₂, hlast, hcat⟩
      rcases GuardedString.eq_single_or_cons w₁ with h1 | ⟨q, w₁', h1⟩
      · rw [h1] at hw₁ hlast hcat
        simp only [GuardedString.last_single] at hlast
        rw [GuardedString.single_concat hlast] at hcat
        have hhd : w₁.head = α := by
          have hh := congrArg GuardedString.head hcat
          simpa [hlast] using hh.symm
        rw [hhd] at hw₁
        have hacc : GKATAccept e α := (mem_gkatGuardLang_single e α).mp hw₁
        rw [← hcat] at hw₂
        rcases (ihf α p w).mp hw₂ with ⟨f', hst, hw'⟩
        exact ⟨f', .seq_right hacc hst, hw'⟩
      · rw [h1] at hw₁ hlast hcat
        rw [GuardedString.cons_concat] at hcat
        rcases GuardedString.cons_inj hcat with ⟨hhd, rfl, hw_eq⟩
        rw [← hhd] at hw₁
        rcases (ihe α p w₁').mp hw₁ with ⟨e', hst, hw₁'⟩
        refine ⟨.seq e' f, .seq_left hst, ?_⟩
        rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_seq, guardLang_mul, mem_fusion,
          ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT]
        rw [GuardedString.last_cons] at hlast
        exact ⟨w₁', hw₁', w₂, hw₂, hlast, hw_eq⟩
    · rintro ⟨e', hstep, hw⟩
      cases hstep with
      | seq_left hst =>
        rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_seq, guardLang_mul, mem_fusion,
          ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT] at hw
        rcases hw with ⟨w₁', hw₁', w₂, hw₂, hlast, rfl⟩
        refine ⟨GuardedString.cons α p w₁', (ihe α p w₁').mpr ⟨_, hst, hw₁'⟩, w₂, hw₂, ?_, ?_⟩
        · rw [GuardedString.last_cons]; exact hlast
        · rw [GuardedString.cons_concat]
      | seq_right hacc hst =>
        refine ⟨GuardedString.single α, (mem_gkatGuardLang_single e α).mpr hacc,
          GuardedString.cons α p w, (ihf α p w).mpr ⟨e', hst, hw⟩, by simp, ?_⟩
        rw [GuardedString.single_concat (by simp)]
  | loop b e ihe =>
    let L : GuardedLang T A := fusion (guardLangBExp b) (gkatGuardLang e)
    have hloop_eq : gkatGuardLang (.loop b e) = fusion (fusionStar L) (guardLangBExp b.not) := by
      rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_loop, whileKAT_eq, guardLang_mul,
        guardLang_star, guardLang_mul, guardLang_test, guardLang_test,
        ← gkatGuardLang_eq_guardLang_toKAT]
    constructor
    · intro hmem
      rw [hloop_eq, mem_fusion_test_right, mem_fusionStar] at hmem
      rcases hmem with ⟨⟨n, hn⟩, hlast_nb⟩
      induction n generalizing α p w with
      | zero =>
        rw [fusionPow_zero, mem_guardLangOne] at hn
        rcases hn with ⟨γ, h⟩
        exact (GuardedString.single_ne_cons γ α p w h.symm).elim
      | succ n ihn =>
        rw [← fusionPow_comm, mem_fusion] at hn
        rcases hn with ⟨w₁, hw₁, w₂, hw₂, hlast, hcat⟩
        rw [mem_fusion_test_left] at hw₁
        rcases hw₁ with ⟨hb₁, hw₁_e⟩
        rcases GuardedString.eq_single_or_cons w₁ with h1 | ⟨q, w₁', h1⟩
        · rw [h1] at hlast hcat
          simp only [GuardedString.last_single] at hlast
          rw [GuardedString.single_concat hlast] at hcat
          rw [← hcat] at hw₂
          exact ihn α p w hlast_nb hw₂
        · rw [h1] at hw₁_e hlast hcat
          rw [GuardedString.cons_concat] at hcat
          rcases GuardedString.cons_inj hcat with ⟨hhd, rfl, hw_eq⟩
          rw [← hhd] at hb₁ hw₁_e
          rcases (ihe α p w₁').mp hw₁_e with ⟨e', hst, hw₁'⟩
          refine ⟨.seq e' (.loop b e), .loop hst hb₁, ?_⟩
          rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_seq, guardLang_mul, mem_fusion,
            ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT]
          rw [GuardedString.last_cons] at hlast
          have hw₂_loop : w₂ ∈ gkatGuardLang (.loop b e) := by
            rw [hloop_eq, mem_fusion_test_right, mem_fusionStar]
            refine ⟨⟨n, hw₂⟩, ?_⟩
            rw [hw_eq, GuardedString.last_cons, GuardedString.last_concat hlast] at hlast_nb
            exact hlast_nb
          exact ⟨w₁', hw₁', w₂, hw₂_loop, hlast, hw_eq⟩
    · rintro ⟨e', hstep, hw⟩
      cases hstep with
      | loop hst hb =>
        rw [gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_seq, guardLang_mul, mem_fusion,
          ← gkatGuardLang_eq_guardLang_toKAT, ← gkatGuardLang_eq_guardLang_toKAT] at hw
        rcases hw with ⟨w₁', hw₁', w₂, hw₂, hlast, rfl⟩
        rw [hloop_eq, mem_fusion_test_right, mem_fusionStar] at hw₂ ⊢
        rcases hw₂ with ⟨⟨n, hn⟩, hlast_nb⟩
        refine ⟨⟨n + 1, ?_⟩, ?_⟩
        · rw [← fusionPow_comm, mem_fusion]
          refine ⟨GuardedString.cons α p w₁', ?_, w₂, hn, ?_, by rw [GuardedString.cons_concat]⟩
          · rw [mem_fusion_test_left, GuardedString.head_cons]
            exact ⟨hb, (ihe α p w₁').mpr ⟨_, hst, hw₁'⟩⟩
          · rw [GuardedString.last_cons]; exact hlast
        · rw [GuardedString.last_cons, GuardedString.last_concat hlast]
          exact hlast_nb

/-- Operational adequacy: the guarded language accepted by `gkatAutomaton` from `e` equals
`gkatGuardLang e`. -/
theorem gkatAutomaton_lang_eq {T : Type u} {A : Type v} (e : GExp T A) :
    (gkatAutomaton (T := T) (A := A)).lang e = gkatGuardLang e := by
  ext w
  induction w using GuardedString.ind generalizing e with
  | hsingle α =>
    rw [GSAutomaton.mem_lang_single, mem_gkatGuardLang_single]
    rfl
  | hcons α p w ih =>
    rw [GSAutomaton.mem_lang_cons, mem_gkatGuardLang_cons]
    exact exists_congr fun e' ↦ and_congr_right fun _ ↦ ih e'

/-! ## Finite reachable derivatives and linear state-space bound (`main.tex:389`) -/

/-- Finite set of reachable GKAT derivatives of an expression `e`. -/
noncomputable def gkatReach {T : Type u} {A : Type v} : GExp T A → Finset (GExp T A)
  | .test b => {.test b}
  | .act p => by classical exact {.act p, .test .one}
  | .ite b e f => by classical exact insert (.ite b e f) (gkatReach e ∪ gkatReach f)
  | .seq e f => by classical exact (gkatReach e).image (fun u ↦ .seq u f) ∪ gkatReach f
  | .loop b e => by
      classical
      exact insert (.loop b e) ((gkatReach e).image (fun u ↦ .seq u (.loop b e)))

/-- Every GKAT expression belongs to its own reachable derivative set `gkatReach e`. -/
theorem self_mem_gkatReach {T : Type u} {A : Type v} (e : GExp T A) : e ∈ gkatReach e := by
  classical
  cases e with
  | test b => simp [gkatReach]
  | act p => simp [gkatReach]
  | ite b e f =>
    unfold gkatReach
    exact Finset.mem_insert_self _ _
  | seq e f =>
    unfold gkatReach
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (self_mem_gkatReach e))
  | loop b e =>
    unfold gkatReach
    exact Finset.mem_insert_self _ _

/-- `gkatReach e` is closed under `GKATStep`. -/
theorem gkatReach_step_closed {T : Type u} {A : Type v}
    {e u v : GExp T A} {α : Atom T} {p : A}
    (hu : u ∈ gkatReach e) (hstep : GKATStep u α p v) : v ∈ gkatReach e := by
  classical
  induction e generalizing u v with
  | test b =>
    simp only [gkatReach, Finset.mem_singleton] at hu
    subst hu
    cases hstep
  | act q =>
    have hu' : u = .act q ∨ u = .test .one := by
      simpa [gkatReach] using hu
    rcases hu' with rfl | rfl
    · cases hstep
      unfold gkatReach
      simp
    · cases hstep
  | ite b e f ihe ihf =>
    have hu' : u = .ite b e f ∨ u ∈ gkatReach e ∨ u ∈ gkatReach f := by
      simpa [gkatReach] using hu
    unfold gkatReach
    rcases hu' with rfl | hue | huf
    · cases hstep with
      | ite_left hst _ =>
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (ihe (self_mem_gkatReach e) hst))
      | ite_right hst _ =>
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (ihf (self_mem_gkatReach f) hst))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ihe hue hstep))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ihf huf hstep))
  | seq e f ihe ihf =>
    have hu' : (∃ u₀ ∈ gkatReach e, .seq u₀ f = u) ∨ u ∈ gkatReach f := by
      simpa [gkatReach] using hu
    unfold gkatReach
    rcases hu' with ⟨u₀, hu₀, rfl⟩ | huf
    · cases hstep with
      | seq_left hst =>
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (ihe hu₀ hst))
      | seq_right _ hst =>
        exact Finset.mem_union_right _ (ihf (self_mem_gkatReach f) hst)
    · exact Finset.mem_union_right _ (ihf huf hstep)
  | loop b e ihe =>
    have hu' : u = .loop b e ∨ ∃ u₀ ∈ gkatReach e, .seq u₀ (.loop b e) = u := by
      simpa [gkatReach] using hu
    unfold gkatReach
    rcases hu' with rfl | ⟨u₀, hu₀, rfl⟩
    · cases hstep with
      | loop hst _ =>
        exact Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (ihe (self_mem_gkatReach e) hst))
    · cases hstep with
      | seq_left hst =>
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (ihe hu₀ hst))
      | seq_right _ hst =>
        cases hst with
        | loop hst' _ =>
          exact Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (ihe (self_mem_gkatReach e) hst'))

/-- Linear state-space bound (`main.tex:389`): the number of reachable GKAT derivatives of `e`
is at most `2 * e.size`. -/
theorem gkatReach_card_le {T : Type u} {A : Type v} (e : GExp T A) :
    (gkatReach e).card ≤ 2 * e.size := by
  classical
  induction e with
  | test b =>
    simp [gkatReach]
  | act p =>
    unfold gkatReach
    rw [GExp.size_act]
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  | ite b e f ihe ihf =>
    unfold gkatReach
    rw [GExp.size_ite]
    have h1 := Finset.card_insert_le (.ite b e f) (gkatReach e ∪ gkatReach f)
    have h2 := Finset.card_union_le (gkatReach e) (gkatReach f)
    omega
  | seq e f ihe ihf =>
    unfold gkatReach
    rw [GExp.size_seq]
    have h1 := Finset.card_union_le ((gkatReach e).image (fun u ↦ .seq u f)) (gkatReach f)
    have h2 := Finset.card_image_le (s := gkatReach e) (f := fun u ↦ GExp.seq u f)
    omega
  | loop b e ihe =>
    unfold gkatReach
    rw [GExp.size_loop]
    have h1 := Finset.card_insert_le (GExp.loop b e)
      ((gkatReach e).image (fun u ↦ GExp.seq u (GExp.loop b e)))
    have h2 := Finset.card_image_le (s := gkatReach e) (f := fun u ↦ GExp.seq u (GExp.loop b e))
    omega

/-! ## Inexpressibility of the Figure 5 deterministic automaton (`main.tex:469-486`) -/

/-- The Figure 5 automaton `badAutomaton α β p` is GKAT-deterministic whenever `α ≠ β`
(`main.tex:481`). -/
theorem badAutomaton_isDeterministic {T : Type u} {A : Type v}
    {α β : Atom T} (hαβ : α ≠ β) (p : A) :
    (badAutomaton α β p).IsDeterministic := by
  rw [GSAutomaton.isDeterministic_iff]
  refine ⟨?_, ?_⟩
  · intro q γ a q' hacc hstep
    rw [badAutomaton_accept_iff] at hacc
    rw [badAutomaton_step_iff] at hstep
    rcases hacc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hstep with ⟨hq, hγ, _, _⟩ | ⟨hq, hγ, _, _⟩
    · exact hαβ hγ.symm
    · exact Fin.zero_ne_one hq
    · exact Fin.zero_ne_one hq.symm
    · exact hαβ hγ
  · intro q γ p₁ q₁ p₂ q₂ h₁ h₂
    rw [badAutomaton_step_iff] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases h₂ with ⟨hq, _, hp, hq'⟩ | ⟨hq, _, hp, hq'⟩
    · exact ⟨hp.symm, hq'.symm⟩
    · exact (Fin.zero_ne_one hq).elim
    · exact (Fin.zero_ne_one hq.symm).elim
    · exact ⟨hp.symm, hq'.symm⟩

/-- Witness predicate for an infinite Figure-6 run eventually using only atoms `α, β` while
accepting both `α` and `β` infinitely often. -/
private def HasBadRun {T : Type u} {A : Type v} (α β : Atom T) (e : GExp T A) : Prop :=
  ∃ (t : ℕ → GExp T A) (γ : ℕ → Atom T) (a : ℕ → A) (N : ℕ),
    t 0 = e ∧
    (∀ k, GKATStep (t k) (γ k) (a k) (t (k + 1))) ∧
    (∀ k ≥ N, γ k = α ∨ γ k = β) ∧
    (∀ M, ∃ m ≥ M, GKATAccept (t m) α) ∧
    (∀ M, ∃ m ≥ M, GKATAccept (t m) β)

private theorem gkatStep_act_inv {T : Type u} {A : Type v}
    {p a : A} {α : Atom T} {v : GExp T A} (h : GKATStep (.act p) α a v) :
    a = p ∧ v = .test .one := by
  cases h; exact ⟨rfl, rfl⟩

private theorem gkatStep_seq_inv {T : Type u} {A : Type v}
    {e₁ e₂ v : GExp T A} {α : Atom T} {a : A} (h : GKATStep (.seq e₁ e₂) α a v) :
    (∃ e₁', GKATStep e₁ α a e₁' ∧ v = .seq e₁' e₂) ∨
    (GKATAccept e₁ α ∧ GKATStep e₂ α a v) := by
  cases h with
  | seq_left hst => exact Or.inl ⟨_, hst, rfl⟩
  | seq_right hacc hst => exact Or.inr ⟨hacc, hst⟩

private theorem gkatStep_loop_inv {T : Type u} {A : Type v}
    {b : BExp T} {e v : GExp T A} {α : Atom T} {a : A} (h : GKATStep (.loop b e) α a v) :
    ∃ e', GKATStep e α a e' ∧ b.evalAtom α ∧ v = .seq e' (.loop b e) := by
  cases h with
  | loop hst hb => exact ⟨_, hst, hb, rfl⟩

private theorem not_hasBadRun {T : Type u} {A : Type v} (α β : Atom T) (e : GExp T A) :
    ¬ HasBadRun α β e := by
  classical
  induction e with
  | test b =>
    rintro ⟨t, γ, a, _, ht0, hstep, _, _, _⟩
    have h0 := hstep 0
    rw [ht0] at h0
    cases h0
  | act p =>
    rintro ⟨t, γ, a, _, ht0, hstep, _, _, _⟩
    have h0 := hstep 0
    rw [ht0] at h0
    obtain ⟨_, ht1⟩ := gkatStep_act_inv h0
    have h1 := hstep 1
    rw [ht1] at h1
    cases h1
  | ite b e₁ e₂ ih₁ ih₂ =>
    rintro ⟨t, γ, a, N, ht0, hstep, hγ, hα, hβ⟩
    have h0 := hstep 0
    rw [ht0] at h0
    cases h0 with
    | ite_left h0' _ =>
      refine ih₁ ⟨fun k ↦ match k with | 0 => e₁ | k + 1 => t (k + 1), γ, a, max N 1, rfl, ?_,
        ?_, ?_, ?_⟩
      · intro k
        cases k with
        | zero => exact h0'
        | succ k => exact hstep (k + 1)
      · intro k hk
        exact hγ k (le_trans (le_max_left N 1) hk)
      · intro M
        rcases hα (max M 1) with ⟨m, hm, hacc⟩
        cases m with
        | zero =>
          have : 1 ≤ 0 := le_trans (le_max_right M 1) hm
          omega
        | succ m =>
          exact ⟨m + 1, le_trans (le_max_left M 1) hm, hacc⟩
      · intro M
        rcases hβ (max M 1) with ⟨m, hm, hacc⟩
        cases m with
        | zero =>
          have : 1 ≤ 0 := le_trans (le_max_right M 1) hm
          omega
        | succ m =>
          exact ⟨m + 1, le_trans (le_max_left M 1) hm, hacc⟩
    | ite_right h0' _ =>
      refine ih₂ ⟨fun k ↦ match k with | 0 => e₂ | k + 1 => t (k + 1), γ, a, max N 1, rfl, ?_,
        ?_, ?_, ?_⟩
      · intro k
        cases k with
        | zero => exact h0'
        | succ k => exact hstep (k + 1)
      · intro k hk
        exact hγ k (le_trans (le_max_left N 1) hk)
      · intro M
        rcases hα (max M 1) with ⟨m, hm, hacc⟩
        cases m with
        | zero =>
          have : 1 ≤ 0 := le_trans (le_max_right M 1) hm
          omega
        | succ m =>
          exact ⟨m + 1, le_trans (le_max_left M 1) hm, hacc⟩
      · intro M
        rcases hβ (max M 1) with ⟨m, hm, hacc⟩
        cases m with
        | zero =>
          have : 1 ≤ 0 := le_trans (le_max_right M 1) hm
          omega
        | succ m =>
          exact ⟨m + 1, le_trans (le_max_left M 1) hm, hacc⟩
  | seq e₁ e₂ ih₁ ih₂ =>
    rintro ⟨t, γ, a, N, ht0, hstep, hγ, hα, hβ⟩
    by_cases hright : ∃ k u, t k = .seq u e₂ ∧ GKATAccept u (γ k) ∧
        GKATStep e₂ (γ k) (a k) (t (k + 1))
    · rcases hright with ⟨k, u, _, _, h2⟩
      refine ih₂ ⟨fun j ↦ match j with | 0 => e₂ | j + 1 => t (k + j + 1),
        fun j ↦ γ (k + j), fun j ↦ a (k + j), N, rfl, ?_, ?_, ?_, ?_⟩
      · intro j
        cases j with
        | zero => simpa using h2
        | succ j => simpa [Nat.add_assoc] using hstep (k + j + 1)
      · intro j hj
        exact hγ (k + j) (by omega)
      · intro M
        rcases hα (k + M + 1) with ⟨m, hm, hacc⟩
        refine ⟨m - k, by omega, ?_⟩
        have hm' : m - k = (m - k - 1) + 1 := by omega
        have heq : k + (m - k - 1) + 1 = m := by omega
        rw [hm']
        simpa [heq] using hacc
      · intro M
        rcases hβ (k + M + 1) with ⟨m, hm, hacc⟩
        refine ⟨m - k, by omega, ?_⟩
        have hm' : m - k = (m - k - 1) + 1 := by omega
        have heq : k + (m - k - 1) + 1 = m := by omega
        rw [hm']
        simpa [heq] using hacc
    · have hex : ∀ k, ∃ u, t k = .seq u e₂ := by
        intro k
        induction k with
        | zero => exact ⟨e₁, ht0⟩
        | succ k ihk =>
          rcases ihk with ⟨u, htk⟩
          have hs := hstep k
          rw [htk] at hs
          rcases gkatStep_seq_inv hs with ⟨u', _, htk1⟩ | ⟨hacc, h2⟩
          · exact ⟨u', htk1⟩
          · exact (hright ⟨k, u, htk, hacc, h2⟩).elim
      let u : ℕ → GExp T A := fun k ↦ Classical.choose (hex k)
      have hu : ∀ k, t k = .seq (u k) e₂ := fun k ↦ Classical.choose_spec (hex k)
      have hu0 : u 0 = e₁ := by
        have h := (hu 0).symm.trans ht0
        cases h; rfl
      have hustep : ∀ k, GKATStep (u k) (γ k) (a k) (u (k + 1)) := by
        intro k
        have hs := hstep k
        rw [hu k, hu (k + 1)] at hs
        rcases gkatStep_seq_inv hs with ⟨u', hst, heq⟩ | ⟨hacc, h2⟩
        · cases heq; exact hst
        · rw [← hu (k + 1)] at h2
          exact (hright ⟨k, u k, hu k, hacc, h2⟩).elim
      refine ih₁ ⟨u, γ, a, N, hu0, hustep, hγ, ?_, ?_⟩
      · intro M
        rcases hα M with ⟨m, hm, hacc⟩
        rw [hu m, gkatAccept_seq] at hacc
        exact ⟨m, hm, hacc.1⟩
      · intro M
        rcases hβ M with ⟨m, hm, hacc⟩
        rw [hu m, gkatAccept_seq] at hacc
        exact ⟨m, hm, hacc.1⟩
  | loop b e₁ ih₁ =>
    rintro ⟨t, γ, a, N, ht0, hstep, hγ, hα, hβ⟩
    let L : GExp T A := .loop b e₁
    have hex : ∀ k, 1 ≤ k → ∃ u, t k = .seq u L := by
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
        induction k with
        | zero =>
          have h0 := hstep 0
          rw [ht0] at h0
          rcases gkatStep_loop_inv h0 with ⟨u', _, _, ht1⟩
          exact ⟨u', ht1⟩
        | succ k ihk =>
          rcases ihk (by omega) with ⟨u, htk⟩
          have hs := hstep (k + 1)
          rw [htk] at hs
          rcases gkatStep_seq_inv hs with ⟨u', _, htk1⟩ | ⟨_, hL⟩
          · exact ⟨u', htk1⟩
          · rcases gkatStep_loop_inv hL with ⟨u', _, _, htk1⟩
            exact ⟨u', htk1⟩
    let u : ℕ → GExp T A := fun k ↦
      if h : 1 ≤ k then Classical.choose (hex k h) else e₁
    have hu : ∀ k, 1 ≤ k → t k = .seq (u k) L := by
      intro k hk
      simp only [u, hk, ↓reduceDIte]
      exact Classical.choose_spec (hex k hk)
    have hnbα : ¬ b.evalAtom α := by
      rcases hα 1 with ⟨m, hm, hacc⟩
      rw [hu m hm, gkatAccept_seq, gkatAccept_loop] at hacc
      exact hacc.2
    have hnbβ : ¬ b.evalAtom β := by
      rcases hβ 1 with ⟨m, hm, hacc⟩
      rw [hu m hm, gkatAccept_seq, gkatAccept_loop] at hacc
      exact hacc.2
    let K := max N 1
    have hK_pos : 0 < K := by omega
    have hgeK_left : ∀ k ≥ K, GKATStep (u k) (γ k) (a k) (u (k + 1)) := by
      intro k hk
      have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
      have hs := hstep k
      rw [hu k hk1, hu (k + 1) (by omega)] at hs
      rcases gkatStep_seq_inv hs with ⟨u', hst, heq⟩ | ⟨_, hL⟩
      · cases heq; exact hst
      · rcases gkatStep_loop_inv hL with ⟨_, _, hb, _⟩
        rcases hγ k (le_trans (le_max_left N 1) hk) with h | h
        · exact (hnbα (h ▸ hb)).elim
        · exact (hnbβ (h ▸ hb)).elim
    let B : Finset ℕ := (Finset.range K).filter fun r ↦
      r = 0 ∨ (1 ≤ r ∧ ¬ GKATStep (u r) (γ r) (a r) (u (r + 1)))
    have h0B : 0 ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK_pos, Or.inl rfl⟩
    let r := B.max' ⟨0, h0B⟩
    have hrB : r ∈ B := Finset.max'_mem B ⟨0, h0B⟩
    have hr_lt : r < K := Finset.mem_range.mp (Finset.mem_filter.mp hrB).1
    have hr_prop := (Finset.mem_filter.mp hrB).2
    have hr_enter : GKATStep e₁ (γ r) (a r) (u (r + 1)) := by
      rcases hr_prop with hr0 | ⟨hr1, hnotleft⟩
      · rw [hr0]
        have h0 := hstep 0
        rw [ht0, hu 1 (le_refl 1)] at h0
        rcases gkatStep_loop_inv h0 with ⟨e', hst, _, heq⟩
        cases heq; exact hst
      · have hs := hstep r
        rw [hu r hr1, hu (r + 1) (by omega)] at hs
        rcases gkatStep_seq_inv hs with ⟨u', hst, heq⟩ | ⟨_, hL⟩
        · cases heq; exact (hnotleft hst).elim
        · rcases gkatStep_loop_inv hL with ⟨e', hst, _, heq⟩
          cases heq; exact hst
    have hgt_left : ∀ j, r < j → GKATStep (u j) (γ j) (a j) (u (j + 1)) := by
      intro j hj
      by_cases hjK : j < K
      · by_contra hnot
        have hjB : j ∈ B := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hjK, Or.inr ⟨by omega, hnot⟩⟩
        have hle : j ≤ r := Finset.le_max' B j hjB
        omega
      · exact hgeK_left j (by omega)
    refine ih₁ ⟨fun j ↦ match j with | 0 => e₁ | j + 1 => u (r + j + 1),
      fun j ↦ γ (r + j), fun j ↦ a (r + j), N, rfl, ?_, ?_, ?_, ?_⟩
    · intro j
      cases j with
      | zero => simpa using hr_enter
      | succ j =>
        simpa [Nat.add_assoc] using hgt_left (r + j + 1) (by omega)
    · intro j hj
      exact hγ (r + j) (by omega)
    · intro M
      rcases hα (r + M + 1) with ⟨m, hm, hacc⟩
      rw [hu m (by omega), gkatAccept_seq] at hacc
      refine ⟨m - r, by omega, ?_⟩
      have hm' : m - r = (m - r - 1) + 1 := by omega
      have heq : r + (m - r - 1) + 1 = m := by omega
      rw [hm']
      simpa [heq] using hacc.1
    · intro M
      rcases hβ (r + M + 1) with ⟨m, hm, hacc⟩
      rw [hu m (by omega), gkatAccept_seq] at hacc
      refine ⟨m - r, by omega, ?_⟩
      have hm' : m - r = (m - r - 1) + 1 := by omega
      have heq : r + (m - r - 1) + 1 = m := by omega
      rw [hm']
      simpa [heq] using hacc.1

/-- **Figure 5 Inexpressibility Theorem (`main.tex:481, 484-486`)**: for any atoms `α, β` and
action `p`, no GKAT expression has the guarded language of state `0` of `badAutomaton α β p`.
Combined with `badAutomaton_isDeterministic` (for `α ≠ β`), this exhibits a deterministic
automaton on guarded strings with no GKAT expression solution. -/
theorem badAutomaton_not_gkat_expressible {T : Type u} {A : Type v}
    (α β : Atom T) (p : A) (e : GExp T A) :
    gkatGuardLang e ≠ (badAutomaton α β p).lang 0 := by
  intro heq
  have hstep0 : ∀ u : GExp T A, gkatGuardLang u = (badAutomaton α β p).lang 0 →
      GKATAccept u β ∧
        ∃ u', GKATStep u α p u' ∧ gkatGuardLang u' = (badAutomaton α β p).lang 1 := by
    intro u hu
    have haccβ : GKATAccept u β := by
      rw [← mem_gkatGuardLang_single, hu, GSAutomaton.mem_lang_single, badAutomaton_accept_iff]
      exact Or.inl ⟨rfl, rfl⟩
    have hcons : GuardedString.cons α p (GuardedString.single α) ∈ gkatGuardLang u := by
      rw [hu, GSAutomaton.mem_lang_cons]
      refine ⟨1, ?_, ?_⟩
      · rw [badAutomaton_step_iff]; exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      · rw [GSAutomaton.mem_lang_single, badAutomaton_accept_iff]
        exact Or.inr ⟨rfl, rfl⟩
    rcases (mem_gkatGuardLang_cons u α p (GuardedString.single α)).mp hcons with ⟨u', hst, _⟩
    refine ⟨haccβ, u', hst, ?_⟩
    ext w
    constructor
    · intro hw
      have hcw : GuardedString.cons α p w ∈ (badAutomaton α β p).lang 0 := by
        rw [← hu, mem_gkatGuardLang_cons]
        exact ⟨u', hst, hw⟩
      rw [GSAutomaton.mem_lang_cons] at hcw
      rcases hcw with ⟨q', hq', hw'⟩
      rw [badAutomaton_step_iff] at hq'
      rcases hq' with ⟨_, _, _, rfl⟩ | ⟨h01, _, _, _⟩
      · exact hw'
      · exact (Fin.zero_ne_one h01).elim
    · intro hw
      have hcw : GuardedString.cons α p w ∈ gkatGuardLang u := by
        rw [hu, GSAutomaton.mem_lang_cons]
        exact ⟨1, (badAutomaton_step_iff α β p 0 α p 1).mpr (Or.inl ⟨rfl, rfl, rfl, rfl⟩), hw⟩
      rcases (mem_gkatGuardLang_cons u α p w).mp hcw with ⟨u'', hst'', hw''⟩
      obtain ⟨_, rfl⟩ := gkatStep_deterministic hst hst''
      exact hw''
  have hstep1 : ∀ u : GExp T A, gkatGuardLang u = (badAutomaton α β p).lang 1 →
      GKATAccept u α ∧
        ∃ u', GKATStep u β p u' ∧ gkatGuardLang u' = (badAutomaton α β p).lang 0 := by
    intro u hu
    have haccα : GKATAccept u α := by
      rw [← mem_gkatGuardLang_single, hu, GSAutomaton.mem_lang_single, badAutomaton_accept_iff]
      exact Or.inr ⟨rfl, rfl⟩
    have hcons : GuardedString.cons β p (GuardedString.single β) ∈ gkatGuardLang u := by
      rw [hu, GSAutomaton.mem_lang_cons]
      refine ⟨0, ?_, ?_⟩
      · rw [badAutomaton_step_iff]; exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
      · rw [GSAutomaton.mem_lang_single, badAutomaton_accept_iff]
        exact Or.inl ⟨rfl, rfl⟩
    rcases (mem_gkatGuardLang_cons u β p (GuardedString.single β)).mp hcons with ⟨u', hst, _⟩
    refine ⟨haccα, u', hst, ?_⟩
    ext w
    constructor
    · intro hw
      have hcw : GuardedString.cons β p w ∈ (badAutomaton α β p).lang 1 := by
        rw [← hu, mem_gkatGuardLang_cons]
        exact ⟨u', hst, hw⟩
      rw [GSAutomaton.mem_lang_cons] at hcw
      rcases hcw with ⟨q', hq', hw'⟩
      rw [badAutomaton_step_iff] at hq'
      rcases hq' with ⟨h10, _, _, _⟩ | ⟨_, _, _, rfl⟩
      · exact (Fin.zero_ne_one h10.symm).elim
      · exact hw'
    · intro hw
      have hcw : GuardedString.cons β p w ∈ gkatGuardLang u := by
        rw [hu, GSAutomaton.mem_lang_cons]
        exact ⟨0, (badAutomaton_step_iff α β p 1 β p 0).mpr (Or.inr ⟨rfl, rfl, rfl, rfl⟩), hw⟩
      rcases (mem_gkatGuardLang_cons u β p w).mp hcw with ⟨u'', hst'', hw''⟩
      obtain ⟨_, rfl⟩ := gkatStep_deterministic hst hst''
      exact hw''
  let hrec : ∀ k : ℕ, { u : GExp T A //
      (k % 2 = 0 → gkatGuardLang u = (badAutomaton α β p).lang 0) ∧
      (k % 2 = 1 → gkatGuardLang u = (badAutomaton α β p).lang 1) } :=
    Nat.rec
      ⟨e, fun _ ↦ heq, fun h ↦ by simp at h⟩
      fun k ih ↦
        if hk : k % 2 = 0 then
          ⟨Classical.choose (hstep0 ih.1 (ih.2.1 hk)).2,
            fun h ↦ by omega,
            fun _ ↦ (Classical.choose_spec (hstep0 ih.1 (ih.2.1 hk)).2).2⟩
        else
          ⟨Classical.choose (hstep1 ih.1 (ih.2.2 (by omega))).2,
            fun _ ↦ (Classical.choose_spec (hstep1 ih.1 (ih.2.2 (by omega))).2).2,
            fun h ↦ by omega⟩
  have hbad : HasBadRun α β e := by
    refine ⟨fun k ↦ (hrec k).1, fun k ↦ if k % 2 = 0 then α else β, fun _ ↦ p, 0, rfl, ?_, ?_,
      ?_, ?_⟩
    · intro k
      by_cases hk : k % 2 = 0
      · simp only [hk, ↓reduceIte]
        have hspec := Classical.choose_spec (hstep0 (hrec k).1 ((hrec k).2.1 hk)).2
        have hval : (hrec (k + 1)).1 =
            Classical.choose (hstep0 (hrec k).1 ((hrec k).2.1 hk)).2 := by
          simp only [hrec, hk, ↓reduceDIte]
        rw [hval]
        exact hspec.1
      · have hk1 : k % 2 = 1 := by omega
        simp only [hk, ↓reduceIte]
        have hspec := Classical.choose_spec (hstep1 (hrec k).1 ((hrec k).2.2 hk1)).2
        have hval : (hrec (k + 1)).1 =
            Classical.choose (hstep1 (hrec k).1 ((hrec k).2.2 hk1)).2 := by
          simp only [hrec, hk, ↓reduceDIte]
        rw [hval]
        exact hspec.1
    · intro k _
      by_cases hk : k % 2 = 0 <;> simp [hk]
    · intro M
      refine ⟨2 * M + 1, by omega, ?_⟩
      exact (hstep1 (hrec (2 * M + 1)).1 ((hrec (2 * M + 1)).2.2 (by omega))).1
    · intro M
      refine ⟨2 * M, by omega, ?_⟩
      exact (hstep0 (hrec (2 * M)).1 ((hrec (2 * M)).2.1 (by omega))).1
  exact not_hasBadRun α β e hbad

/-! ## GKAT bisimilarity via `Cslib.LTS.HomBisimilarity` (`main.tex:570-577`) -/

/-- Transition labels for the GKAT operational LTS: immediate acceptance on an atom `α`
(`Sum.inl α`) or a guarded action step `(α, p)` (`Sum.inr (α, p)`). -/
abbrev GKATLabel (T : Type u) (A : Type v) : Type (max u v) :=
  Atom T ⊕ Atom T × A

/-- Labelled transition system (`Cslib.LTS`) generated by Figure 6 (`main.tex:511-564`), with
`none` as the accepting sink state. -/
def gkatLTS {T : Type u} {A : Type v} : Cslib.LTS (Option (GExp T A)) (GKATLabel T A) where
  Tr s μ s' :=
    match s, μ, s' with
    | some e, .inl α, none => GKATAccept e α
    | some e, .inr (α, p), some e' => GKATStep e α p e'
    | _, _, _ => False

/-- Transition characterization for `gkatLTS` acceptance transitions. -/
@[simp] theorem gkatLTS_tr_accept {T : Type u} {A : Type v} (e : GExp T A) (α : Atom T) :
    (gkatLTS (T := T) (A := A)).Tr (some e) (.inl α) none ↔ GKATAccept e α := Iff.rfl

/-- Transition characterization for `gkatLTS` action transitions. -/
@[simp] theorem gkatLTS_tr_step {T : Type u} {A : Type v}
    (e e' : GExp T A) (α : Atom T) (p : A) :
    (gkatLTS (T := T) (A := A)).Tr (some e) (.inr (α, p)) (some e') ↔ GKATStep e α p e' := Iff.rfl

/-- Two-way bisimulation on GKAT expressions (`main.tex:570-573`). -/
def IsGKATBisim {T : Type u} {A : Type v} (R : GExp T A → GExp T A → Prop) : Prop :=
  ∀ e f, R e f →
    (∀ α, GKATAccept e α ↔ GKATAccept f α) ∧
    (∀ α p e', GKATStep e α p e' → ∃ f', GKATStep f α p f' ∧ R e' f') ∧
    (∀ α p f', GKATStep f α p f' → ∃ e', GKATStep e α p e' ∧ R e' f')

/-- Characterization of `IsGKATBisim`. -/
theorem isGKATBisim_iff {T : Type u} {A : Type v} {R : GExp T A → GExp T A → Prop} :
    IsGKATBisim R ↔
      ∀ e f, R e f →
        (∀ α, GKATAccept e α ↔ GKATAccept f α) ∧
        (∀ α p e', GKATStep e α p e' → ∃ f', GKATStep f α p f' ∧ R e' f') ∧
        (∀ α p f', GKATStep f α p f' → ∃ e', GKATStep e α p e' ∧ R e' f') := Iff.rfl

/-- Bisimilarity on GKAT expressions defined via `Cslib.LTS.HomBisimilarity gkatLTS`. -/
def GKATBisimilar {T : Type u} {A : Type v} (e f : GExp T A) : Prop :=
  Cslib.LTS.HomBisimilarity (gkatLTS (T := T) (A := A)) (some e) (some f)

/-- Reflexivity of `GKATBisimilar`. -/
theorem gkatBisimilar_refl {T : Type u} {A : Type v} (e : GExp T A) :
    GKATBisimilar e e :=
  Cslib.LTS.HomBisimilarity.refl (some e)

/-- Symmetry of `GKATBisimilar`. -/
theorem gkatBisimilar_symm {T : Type u} {A : Type v} {e f : GExp T A}
    (h : GKATBisimilar e f) : GKATBisimilar f e :=
  Cslib.LTS.Bisimilarity.symm h

/-- Transitivity of `GKATBisimilar`. -/
theorem gkatBisimilar_trans {T : Type u} {A : Type v} {e f g : GExp T A}
    (h₁ : GKATBisimilar e f) (h₂ : GKATBisimilar f g) : GKATBisimilar e g :=
  Cslib.LTS.Bisimilarity.trans h₁ h₂

/-- `GKATBisimilar` coincides with the existence of a direct GKAT bisimulation `IsGKATBisim`. -/
theorem gkatBisimilar_iff_exists_isGKATBisim {T : Type u} {A : Type v} (e f : GExp T A) :
    GKATBisimilar e f ↔ ∃ R, R e f ∧ IsGKATBisim R := by
  constructor
  · intro h
    refine ⟨GKATBisimilar, h, fun u v huv ↦ ?_⟩
    refine ⟨fun α ↦ ⟨fun hacc ↦ ?_, fun hacc ↦ ?_⟩, ?_, ?_⟩
    · rcases Cslib.LTS.Bisimilarity.follow_fst huv
        (μ := Sum.inl α) (s₁' := none) ((gkatLTS_tr_accept u α).mpr hacc) with ⟨s₂', htr, _⟩
      cases s₂' with
      | none => exact (gkatLTS_tr_accept v α).mp htr
      | some _ => exact htr.elim
    · rcases Cslib.LTS.Bisimilarity.follow_snd huv
        (μ := Sum.inl α) (s₂' := none) ((gkatLTS_tr_accept v α).mpr hacc) with ⟨s₁', htr, _⟩
      cases s₁' with
      | none => exact (gkatLTS_tr_accept u α).mp htr
      | some _ => exact htr.elim
    · intro α p u' hst
      rcases Cslib.LTS.Bisimilarity.follow_fst huv
        (μ := Sum.inr (α, p)) (s₁' := some u') ((gkatLTS_tr_step u u' α p).mpr hst) with
        ⟨s₂', htr, hbis⟩
      cases s₂' with
      | none => exact htr.elim
      | some v' => exact ⟨v', (gkatLTS_tr_step v v' α p).mp htr, hbis⟩
    · intro α p v' hst
      rcases Cslib.LTS.Bisimilarity.follow_snd huv
        (μ := Sum.inr (α, p)) (s₂' := some v') ((gkatLTS_tr_step v v' α p).mpr hst) with
        ⟨s₁', htr, hbis⟩
      cases s₁' with
      | none => exact htr.elim
      | some u' => exact ⟨u', (gkatLTS_tr_step u u' α p).mp htr, hbis⟩
  · rintro ⟨R, href, hR⟩
    let R' : Option (GExp T A) → Option (GExp T A) → Prop := fun s₁ s₂ ↦
      match s₁, s₂ with
      | none, none => True
      | some u, some v => R u v
      | _, _ => False
    have hbis : Cslib.LTS.IsHomBisimulation (gkatLTS (T := T) (A := A)) R' := by
      intro s₁ s₂ hr μ
      cases s₁ with
      | none =>
        cases s₂ with
        | none =>
          constructor <;> intro s' htr <;> cases htr
        | some _ => exact hr.elim
      | some u =>
        cases s₂ with
        | none => exact hr.elim
        | some v =>
          obtain ⟨hacc, hfwd, hbwd⟩ := hR u v hr
          constructor
          · intro s₁' htr
            cases μ with
            | inl α =>
              cases s₁' with
              | none =>
                exact ⟨none, (gkatLTS_tr_accept v α).mpr ((hacc α).mp
                  ((gkatLTS_tr_accept u α).mp htr)), trivial⟩
              | some _ => exact htr.elim
            | inr ap =>
              rcases ap with ⟨α, p⟩
              cases s₁' with
              | none => exact htr.elim
              | some u' =>
                rcases hfwd α p u' ((gkatLTS_tr_step u u' α p).mp htr) with ⟨v', hst', hr'⟩
                exact ⟨some v', (gkatLTS_tr_step v v' α p).mpr hst', hr'⟩
          · intro s₂' htr
            cases μ with
            | inl α =>
              cases s₂' with
              | none =>
                exact ⟨none, (gkatLTS_tr_accept u α).mpr ((hacc α).mpr
                  ((gkatLTS_tr_accept v α).mp htr)), trivial⟩
              | some _ => exact htr.elim
            | inr ap =>
              rcases ap with ⟨α, p⟩
              cases s₂' with
              | none => exact htr.elim
              | some v' =>
                rcases hbwd α p v' ((gkatLTS_tr_step v v' α p).mp htr) with ⟨u', hst', hr'⟩
                exact ⟨some u', (gkatLTS_tr_step u u' α p).mpr hst', hr'⟩
    exact Cslib.LTS.IsBisimulation.le_bisimilarity hbis (some e) (some f) href

/-- Bisimilar GKAT expressions accept the same guarded language (`main.tex:570, 577`). -/
theorem gkatBisimilar_implies_guardLang_eq {T : Type u} {A : Type v} {e f : GExp T A}
    (h : GKATBisimilar e f) : gkatGuardLang e = gkatGuardLang f := by
  rcases (gkatBisimilar_iff_exists_isGKATBisim e f).mp h with ⟨R, href, hR⟩
  have hmem : ∀ w u v, R u v → (w ∈ gkatGuardLang u ↔ w ∈ gkatGuardLang v) := by
    intro w
    induction w using GuardedString.ind with
    | hsingle α =>
      intro u v huv
      rw [mem_gkatGuardLang_single, mem_gkatGuardLang_single]
      exact (hR u v huv).1 α
    | hcons α p w ih =>
      intro u v huv
      rw [mem_gkatGuardLang_cons, mem_gkatGuardLang_cons]
      constructor
      · rintro ⟨u', hst, hw⟩
        rcases (hR u v huv).2.1 α p u' hst with ⟨v', hst', hr'⟩
        exact ⟨v', hst', (ih u' v' hr').mp hw⟩
      · rintro ⟨v', hst, hw⟩
        rcases (hR u v huv).2.2 α p v' hst with ⟨u', hst', hr'⟩
        exact ⟨u', hst', (ih u' v' hr').mpr hw⟩
  ext w
  exact hmem w e f href

/-- Strictness of GKAT bisimilarity over language equivalence (`main.tex:576`):
`p · 0` is not bisimilar to `0`, even though both denote the empty guarded language. -/
theorem not_gkatBisimilar_act_zero_zero {T : Type u} {A : Type v} (p : A) :
    ¬ GKATBisimilar (.seq (.act p) (.test .zero) : GExp T A) (.test .zero) := by
  intro h
  rcases (gkatBisimilar_iff_exists_isGKATBisim _ _).mp h with ⟨R, href, hR⟩
  have hst : GKATStep (.seq (.act p) (.test .zero) : GExp T A) ∅ p
      (.seq (.test .one) (.test .zero)) := .seq_left (.act p ∅)
  rcases (hR _ _ href).2.1 ∅ p _ hst with ⟨f', hf', _⟩
  cases hf'

/-- Both `p · 0` and `0` have the same (empty) guarded language (`main.tex:566, 576`). -/
theorem gkatGuardLang_act_zero_eq_zero {T : Type u} {A : Type v} (p : A) :
    gkatGuardLang (.seq (.act p) (.test .zero) : GExp T A) = gkatGuardLang (.test .zero) := by
  rw [gkatGuardLang_eq_guardLang_toKAT, gkatGuardLang_eq_guardLang_toKAT, GExp.toKAT_seq,
    GExp.toKAT_test, guardLang_mul, guardLang_test, guardLangBExp_zero, fusion_empty_right]

/-! ## Formalization Note: Footnote 4 (`main.tex:571-573`) -/

/-- Literal 2-clause one-sided relation stated in `main.tex:571` (preserving acceptance and steps
forward without preserving rejection or including a back condition). -/
def IsOneSidedGKATBisim {T : Type u} {A : Type v} (R : GExp T A → GExp T A → Prop) : Prop :=
  ∀ e f, R e f →
    (∀ α, GKATAccept e α → GKATAccept f α) ∧
    (∀ α p e', GKATStep e α p e' → ∃ f', GKATStep f α p f' ∧ R e' f')

/-- Witness for `main.tex:571-573`: the literal 2-clause one-sided relation relates `0` to `1`
(which are neither bisimilar nor language-equivalent), because `0` has no accepting atoms and no
outgoing transitions. -/
theorem oneSided_gkatBisim_relates_zero_one {T : Type u} {A : Type v} :
    (∃ R : GExp T A → GExp T A → Prop,
      R (.test .zero) (.test .one) ∧ IsOneSidedGKATBisim R) ∧
    gkatGuardLang (.test .zero : GExp T A) ≠ gkatGuardLang (.test .one) := by
  refine ⟨⟨fun u v ↦ u = .test .zero ∧ v = .test .one, ⟨rfl, rfl⟩, ?_⟩, ?_⟩
  · rintro _ _ ⟨rfl, rfl⟩
    refine ⟨fun _ h ↦ ((BExp.evalAtom_zero _).mp ((gkatAccept_test .zero _).mp h)).elim,
      fun _ _ _ h ↦ ?_⟩
    cases h
  · intro h
    have hmem : GuardedString.single (A := A) (∅ : Atom T) ∈
        gkatGuardLang (.test .one : GExp T A) := by
      rw [mem_gkatGuardLang_single, gkatAccept_test, BExp.evalAtom_one]
      trivial
    rw [← h, mem_gkatGuardLang_single, gkatAccept_test, BExp.evalAtom_zero] at hmem
    exact hmem

/-- Rejection (abort / deadness) of a GKAT expression at an atom `α`: neither accepting nor able to
step on `α`. -/
def GKATReject {T : Type u} {A : Type v} (e : GExp T A) (α : Atom T) : Prop :=
  ¬ GKATAccept e α ∧ ∀ p e', ¬ GKATStep e α p e'

/-- Three-outcome forward coalgebraic bisimulation on GKAT expressions: preserves acceptance,
rejection, and steps forward (capturing determinism in `main.tex:571-573`). -/
def IsThreeWayForwardGKATBisim {T : Type u} {A : Type v}
    (R : GExp T A → GExp T A → Prop) : Prop :=
  ∀ e f, R e f →
    (∀ α, GKATAccept e α → GKATAccept f α) ∧
    (∀ α, GKATReject e α → GKATReject f α) ∧
    (∀ α p e', GKATStep e α p e' → ∃ f', GKATStep f α p f' ∧ R e' f')

/-- Repair of Footnote 4 (`main.tex:571-573`): because Figure 6 is deterministic (each `(e, α)` has
a unique outcome among accept, reject, or a unique step `(p, e')`), forward preservation of all
three outcomes is equivalent to two-way GKAT bisimulation `IsGKATBisim`. -/
theorem isThreeWayForward_iff_isGKATBisim {T : Type u} {A : Type v}
    (R : GExp T A → GExp T A → Prop) :
    IsThreeWayForwardGKATBisim R ↔ IsGKATBisim R := by
  constructor
  · intro h e f href
    obtain ⟨hacc, hrej, hstep⟩ := h e f href
    refine ⟨fun α ↦ ⟨hacc α, fun hf ↦ ?_⟩, hstep, fun α p f' hf' ↦ ?_⟩
    · by_contra hna
      by_cases hst : ∃ p e', GKATStep e α p e'
      · rcases hst with ⟨p, e', he'⟩
        rcases hstep α p e' he' with ⟨f', hf', _⟩
        exact gkatAccept_not_step hf hf'
      · push Not at hst
        exact (hrej α ⟨hna, hst⟩).1 hf
    · by_cases ha : GKATAccept e α
      · exact (gkatAccept_not_step (hacc α ha) hf').elim
      · by_cases hst : ∃ q e', GKATStep e α q e'
        · rcases hst with ⟨q, e', he'⟩
          rcases hstep α q e' he' with ⟨f'', hf'', hr'⟩
          obtain ⟨rfl, rfl⟩ := gkatStep_deterministic hf' hf''
          exact ⟨e', he', hr'⟩
        · push Not at hst
          exact ((hrej α ⟨ha, hst⟩).2 p f' hf').elim
  · intro h e f href
    obtain ⟨hacc, hfwd, hbwd⟩ := h e f href
    refine ⟨fun α ↦ (hacc α).mp, fun α ⟨hna, hnst⟩ ↦ ⟨fun hf ↦ hna ((hacc α).mpr hf), ?_⟩, hfwd⟩
    intro p f' hf'
    rcases hbwd α p f' hf' with ⟨e', he', _⟩
    exact hnst p e' he'

end Papers.arxiv_2507_07480

end
