module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, Walaa Yasin, "On some Classes
   of Reversible 2-head Automata", arXiv:2507.15317, https://arxiv.org/abs/2507.15317, DOI:
   https://doi.org/10.4204/EPTCS.422.7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Papers.arxiv_2507_15317.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Basic

/-!
# Section 2: Characterizations, Reversal, and First Hierarchy Separation

This module formalizes Section 2 of Benedek Nagy and Walaa Yasin, "On some Classes of Reversible
2-head Automata" (`arXiv:2507.15317`):

* **Theorem 1** (`main.tex:130–139`): Necessary and sufficient conditions for determinism (D-2H),
  with a compiling counterexample (`theorem1_literal_counterexample`) showing that Conditions 3–4
  require comparing distinct transitions `(c, d) ≠ (a, λ)` / `(c, d) ≠ (λ, a)`.
* **Theorem 2** (`main.tex:153–171`): Head-tagged characterization of backward determinism for
  `λ`-free 2-head automata, with compiling counterexamples (`theorem2_literal_counterexample`,
  `theorem2_lambda_counterexample`) showing why the untagged `(q, w) ⇒ (q', w')` wording fails
  at `w' = λ` even for the 1-state complete reversible automaton accepting `V*` and why `λ`-freeness
  is needed.
* **Lemma 1** (`main.tex:177–183`): Reversal of the accepted language by
  head-swapping `swapHeads`, plus preservation of determinism, backward determinism, reversibility,
  1-limitedness, and completeness.
* **Theorem 3** (`main.tex:191–202`): Sharp `↔` characterization of
  reversibility for D-2H automata, together with a compiling counterexample
  (`theorem3_literal_counterexample`) refuting the literal sufficient condition of `main.tex:193`.
* **Regular languages ⊆ `2detLIN`** (`main.tex:230`): Direct embedding of Mathlib's `DFA`.
* **Lemma 2** (`main.tex:204–228`): `L_{ab} = {a^n b^m | n, m ≥ 0} ∉ 2revLIN`.
* **Theorem 4** (`main.tex:232–239`): Proper inclusion `2revLIN ⊂ 2detLIN`.
-/

public section

namespace Papers.arxiv_2507_15317

open TwoHeadAutomaton

section Characterizations

variable {V Q : Type*}

/-- Two transition label pairs `(a, b)` and `(c, d)` are incompatible (cannot both match the
same pair of boundary letters) iff either their left symbols are distinct letters in `V`, or
their right symbols are distinct letters in `V`. -/
def LabelsDisjoint (a b c d : Option V) : Prop :=
  (∃ x y : V, a = some x ∧ c = some y ∧ x ≠ y) ∨
  (∃ x y : V, b = some x ∧ d = some y ∧ x ≠ y)

/-- Characterization of `LabelsDisjoint`. -/
lemma labelsDisjoint_iff {a b c d : Option V} :
    LabelsDisjoint a b c d ↔
      (∃ x y : V, a = some x ∧ c = some y ∧ x ≠ y) ∨
      (∃ x y : V, b = some x ∧ d = some y ∧ x ≠ y) :=
  Iff.rfl

/-- Symmetry of `LabelsDisjoint`. -/
lemma LabelsDisjoint.symm {a b c d : Option V} (h : LabelsDisjoint a b c d) :
    LabelsDisjoint c d a b := by
  rcases h with ⟨x, y, rfl, rfl, hne⟩ | ⟨x, y, rfl, rfl, hne⟩
  · exact Or.inl ⟨y, x, rfl, rfl, hne.symm⟩
  · exact Or.inr ⟨y, x, rfl, rfl, hne.symm⟩

/-- `LabelsDisjoint` is irreflexive. -/
lemma not_labelsDisjoint_self (a b : Option V) : ¬ LabelsDisjoint a b a b := by
  rintro (⟨x, y, hx, hy, hne⟩ | ⟨x, y, hx, hy, hne⟩)
  · rw [hx] at hy
    exact hne (Option.some.inj hy)
  · rw [hx] at hy
    exact hne (Option.some.inj hy)

private lemma exists_common_prefix_word {a c : Option V}
    (h : ∀ x y : V, a = some x → c = some y → x = y) :
    ∃ (u ra rc : List V), u = a.toList ++ ra ∧ u = c.toList ++ rc := by
  cases a with
  | none =>
    cases c with
    | none => exact ⟨[], [], [], rfl, rfl⟩
    | some y => exact ⟨[y], [y], [], rfl, rfl⟩
  | some x =>
    cases c with
    | none => exact ⟨[x], [], [x], rfl, rfl⟩
    | some y =>
      have hxy : x = y := h x y rfl rfl
      subst hxy
      exact ⟨[x], [], [], rfl, rfl⟩

private lemma exists_common_suffix_word {b d : Option V}
    (h : ∀ x y : V, b = some x → d = some y → x = y) :
    ∃ (v rb rd : List V), v = rb ++ b.toList ∧ v = rd ++ d.toList := by
  cases b with
  | none =>
    cases d with
    | none => exact ⟨[], [], [], rfl, rfl⟩
    | some y => exact ⟨[y], [y], [], by simp, by simp⟩
  | some x =>
    cases d with
    | none => exact ⟨[x], [], [x], by simp, by simp⟩
    | some y =>
      have hxy : x = y := h x y rfl rfl
      subst hxy
      exact ⟨[x], [], [], by simp, by simp⟩

/-- Structural characterization of determinism: `A` is deterministic iff it is `λ`-free and any
two distinct outgoing transitions from the same state have incompatible label pairs. -/
theorem isDeterministic_iff_labelsDisjoint (A : TwoHeadAutomaton V Q) :
    A.IsDeterministic ↔
      A.IsLambdaFree ∧
      ∀ (q q₁ q₂ : Q) (a b c d : Option V),
        q₁ ∈ A.step q a b → q₂ ∈ A.step q c d →
        (a, b, q₁) ≠ (c, d, q₂) → LabelsDisjoint a b c d := by
  constructor
  · intro hdet
    refine ⟨hdet.isLambdaFree, fun q q₁ q₂ a b c d h₁ h₂ hne ↦ ?_⟩
    by_contra hnd
    rw [labelsDisjoint_iff] at hnd
    push Not at hnd
    rcases exists_common_prefix_word hnd.1 with ⟨u, ra, rc, hua, huc⟩
    rcases exists_common_suffix_word hnd.2 with ⟨v, rb, rd, hvb, hvd⟩
    have hs₁ : A.ConfigStep ⟨[], q, u ++ v, []⟩ ⟨a.toList, q₁, ra ++ rb, b.toList⟩ := by
      refine configStep_iff.mpr ⟨a, b, h₁, ?_, by simp, by simp⟩
      rw [hua, hvb]
      simp [List.append_assoc]
    have hs₂ : A.ConfigStep ⟨[], q, u ++ v, []⟩ ⟨c.toList, q₂, rc ++ rd, d.toList⟩ := by
      refine configStep_iff.mpr ⟨c, d, h₂, ?_, by simp, by simp⟩
      rw [huc, hvd]
      simp [List.append_assoc]
    have heq := hdet.configStep_unique hs₁ hs₂
    have ha : a = c := option_toList_injective (congrArg Config.leftRead heq)
    have hb : b = d := option_toList_injective (congrArg Config.rightRead heq)
    have hq : q₁ = q₂ := congrArg Config.state heq
    exact hne (by rw [ha, hb, hq])
  · rintro ⟨hfree, hdisj⟩
    rw [isDeterministic_iff_configStep]
    refine ⟨fun c₁ c₂ hs heq ↦ ?_, fun c c₁ c₂ hs₁ hs₂ ↦ ?_⟩
    · have hlt := hs.unread_length_lt hfree
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt
    · rcases (configStep_iff.mp hs₁) with ⟨a, b, h₁, hu₁, hl₁, hr₁⟩
      rcases (configStep_iff.mp hs₂) with ⟨cd₁, cd₂, h₂, hu₂, hl₂, hr₂⟩
      by_cases hsame : (a, b, c₁.state) = (cd₁, cd₂, c₂.state)
      · rcases Prod.mk.inj hsame with ⟨rfl, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, hq⟩
        have hun : c₁.unread = c₂.unread := by
          have h := hu₁.symm.trans hu₂
          rw [List.append_assoc, List.append_assoc] at h
          exact List.append_cancel_right (List.append_cancel_left h)
        exact Config.ext (hl₁.trans hl₂.symm) hq hun (hr₁.trans hr₂.symm)
      · exfalso
        rcases hdisj c.state c₁.state c₂.state a b cd₁ cd₂ h₁ h₂ hsame with
          ⟨x, y, rfl, rfl, hxy⟩ | ⟨x, y, rfl, rfl, hxy⟩
        · have h := hu₁.symm.trans hu₂
          simp only [Option.toList_some, List.cons_append, List.nil_append, List.cons.injEq] at h
          exact hxy h.1
        · have h := congrArg List.reverse (hu₁.symm.trans hu₂)
          simp only [Option.toList_some, List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.cons_append, List.cons.injEq] at h
          exact hxy h.1

/-- **Theorem 1** (`main.tex:130–139`, repaired with distinctness guards in Conditions 3–4):
A 2-head automaton `(Q, q₀, V, δ, F)` is deterministic if and only if:
1. `δ(q, (λ, λ)) = ∅` for all `q ∈ Q`;
2. `|δ(q, (a, b))| ≤ 1` for all `q ∈ Q` and `(a, b) ≠ (λ, λ)`;
3. If `δ(q, (a, λ)) ≠ ∅` and `δ(q, (c, d)) ≠ ∅` for another label `(c, d) ≠ (a, λ)`, then
   `c ≠ a` and `c ≠ λ`;
4. If `δ(q, (λ, a)) ≠ ∅` and `δ(q, (c, d)) ≠ ∅` for another label `(c, d) ≠ (λ, a)`, then
   `d ≠ a` and `d ≠ λ`. -/
theorem isDeterministic_iff (A : TwoHeadAutomaton V Q) :
    A.IsDeterministic ↔
      (∀ q, A.step q none none = ∅) ∧
      (∀ q a b, (a ≠ none ∨ b ≠ none) → (A.step q a b).Subsingleton) ∧
      (∀ q (a : V) (c d : Option V),
        (A.step q (some a) none).Nonempty → (A.step q c d).Nonempty →
        (c ≠ some a ∨ d ≠ none) → c ≠ some a ∧ c ≠ none) ∧
      (∀ q (a : V) (c d : Option V),
        (A.step q none (some a)).Nonempty → (A.step q c d).Nonempty →
        (c ≠ none ∨ d ≠ some a) → d ≠ some a ∧ d ≠ none) := by
  rw [isDeterministic_iff_labelsDisjoint, isLambdaFree_iff]
  constructor
  · rintro ⟨hfree, hdisj⟩
    refine ⟨hfree, ?_, ?_, ?_⟩
    · intro q a b _ q₁ h₁ q₂ h₂
      by_contra hne
      exact not_labelsDisjoint_self a b (hdisj q q₁ q₂ a b a b h₁ h₂ (by simp [hne]))
    · intro q a c d ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ hne
      have hne' : (some a, (none : Option V), q₁) ≠ (c, d, q₂) := by
        intro heq
        rcases Prod.mk.inj heq with ⟨hc, hrest⟩
        rcases Prod.mk.inj hrest with ⟨hd, _⟩
        rcases hne with hne | hne
        · exact hne hc.symm
        · exact hne hd.symm
      rcases hdisj q q₁ q₂ (some a) none c d h₁ h₂ hne' with
        ⟨x, y, hx, rfl, hxy⟩ | ⟨_, _, hx, _, _⟩
      · cases hx
        exact ⟨fun h ↦ hxy (Option.some.inj h).symm, Option.some_ne_none _⟩
      · cases hx
    · intro q a c d ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ hne
      have hne' : ((none : Option V), some a, q₁) ≠ (c, d, q₂) := by
        intro heq
        rcases Prod.mk.inj heq with ⟨hc, hrest⟩
        rcases Prod.mk.inj hrest with ⟨hd, _⟩
        rcases hne with hne | hne
        · exact hne hc.symm
        · exact hne hd.symm
      rcases hdisj q q₁ q₂ none (some a) c d h₁ h₂ hne' with
        ⟨_, _, hx, _, _⟩ | ⟨x, y, hx, rfl, hxy⟩
      · cases hx
      · cases hx
        exact ⟨fun h ↦ hxy (Option.some.inj h).symm, Option.some_ne_none _⟩
  · rintro ⟨hfree, hsub, hleft, hright⟩
    refine ⟨hfree, fun q q₁ q₂ a b c d h₁ h₂ hne ↦ ?_⟩
    by_cases hab : a = c ∧ b = d
    · rcases hab with ⟨rfl, rfl⟩
      have hnon : a ≠ none ∨ b ≠ none := by
        cases a <;> cases b
        · rw [hfree] at h₁
          exact False.elim h₁
        · exact Or.inr (Option.some_ne_none _)
        · exact Or.inl (Option.some_ne_none _)
        · exact Or.inl (Option.some_ne_none _)
      have hq : q₁ = q₂ := hsub q a b hnon h₁ h₂
      exact False.elim (hne (by rw [hq]))
    · cases a with
      | none =>
        cases b with
        | none =>
          rw [hfree] at h₁
          exact False.elim h₁
        | some x =>
          have hcd : c ≠ none ∨ d ≠ some x := by
            by_contra h
            push Not at h
            exact hab ⟨h.1.symm, h.2.symm⟩
          rcases hright q x c d ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ hcd with ⟨hdne, hdnone⟩
          cases d with
          | none => exact False.elim (hdnone rfl)
          | some y => exact Or.inr ⟨x, y, rfl, rfl, fun h ↦ hdne (by rw [h])⟩
      | some x =>
        cases b with
        | none =>
          have hcd : c ≠ some x ∨ d ≠ none := by
            by_contra h
            push Not at h
            exact hab ⟨h.1.symm, h.2.symm⟩
          rcases hleft q x c d ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ hcd with ⟨hcne, hcnone⟩
          cases c with
          | none => exact False.elim (hcnone rfl)
          | some y => exact Or.inl ⟨x, y, rfl, rfl, fun h ↦ hcne (by rw [h])⟩
        | some y =>
          cases c with
          | none =>
            cases d with
            | none =>
              rw [hfree] at h₂
              exact False.elim h₂
            | some z =>
              have hne' : some x ≠ none ∨ some y ≠ some z := Or.inl (Option.some_ne_none _)
              rcases hright q z (some x) (some y) ⟨q₂, h₂⟩ ⟨q₁, h₁⟩ hne' with ⟨hyne, _⟩
              exact Or.inr ⟨y, z, rfl, rfl, fun h ↦ hyne (by rw [h])⟩
          | some z =>
            cases d with
            | none =>
              have hne' : some x ≠ some z ∨ some y ≠ none := Or.inr (Option.some_ne_none _)
              rcases hleft q z (some x) (some y) ⟨q₂, h₂⟩ ⟨q₁, h₁⟩ hne' with ⟨hxne, _⟩
              exact Or.inl ⟨x, z, rfl, rfl, fun h ↦ hxne (by rw [h])⟩
            | some w =>
              by_cases hxz : x = z
              · subst hxz
                have hyw : y ≠ w := fun h ↦ hab ⟨rfl, by rw [h]⟩
                exact Or.inr ⟨y, w, rfl, rfl, hyw⟩
              · exact Or.inl ⟨x, z, rfl, rfl, hxz⟩

/-- Counterexample showing that the literal wording of Condition 3 in Theorem 1 (`main.tex:136`),
without the distinctness condition `(c, d) ≠ (a, λ)`, fails on a trim 1-state deterministic
2-head automaton over a finite nonempty alphabet. -/
theorem theorem1_literal_counterexample :
    ∃ A : TwoHeadAutomaton Bool Unit,
      A.IsTrim ∧ A.IsDeterministic ∧
      ¬ (∀ q (a : Bool) (c d : Option Bool),
        (A.step q (some a) none).Nonempty → (A.step q c d).Nonempty →
        c ≠ some a ∧ c ≠ none) := by
  let A : TwoHeadAutomaton Bool Unit :=
    { start := ()
      step := fun _ a b ↦ if a = some false ∧ b = none then {()} else ∅
      accept := {()} }
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [isTrim_iff, allStatesReachable_iff]
    refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
    · cases q
      exact reachable_iff.mpr ⟨[], [], .refl⟩
    · cases q
      exact useful_iff.mpr ⟨[], (), rfl, .refl⟩
  · rw [isDeterministic_iff_labelsDisjoint, isLambdaFree_iff]
    refine ⟨fun _ ↦ by simp [A], fun q q₁ q₂ a b c d h₁ h₂ hne ↦ ?_⟩
    exfalso
    simp only [A] at h₁ h₂
    split_ifs at h₁ with h1
    · split_ifs at h₂ with h2
      · rcases h1 with ⟨rfl, rfl⟩
        rcases h2 with ⟨rfl, rfl⟩
        cases q₁
        cases q₂
        exact hne rfl
      · exact h₂
    · exact h₁
  · intro h
    have hnon : (A.step () (some false) none).Nonempty := ⟨(), by simp [A]⟩
    exact (h () false (some false) none hnon hnon).1 rfl

/-- Structural characterization of backward determinism for 2-head automata:
`A` is backward deterministic iff any two distinct incoming transitions into the same state
have incompatible label pairs. -/
theorem isBackwardDeterministic_iff_labelsDisjoint (A : TwoHeadAutomaton V Q) :
    A.IsBackwardDeterministic ↔
      ∀ (q₁ q₁' q₂ : Q) (a b c d : Option V),
        q₂ ∈ A.step q₁ a b → q₂ ∈ A.step q₁' c d →
        (q₁, a, b) ≠ (q₁', c, d) → LabelsDisjoint a b c d := by
  constructor
  · intro hbwd q₁ q₁' q₂ a b c d h₁ h₂ hne
    by_contra hnd
    rw [labelsDisjoint_iff] at hnd
    push Not at hnd
    rcases exists_common_suffix_word hnd.1 with ⟨u, la, lc, hua, huc⟩
    rcases exists_common_prefix_word hnd.2 with ⟨v, rb, rd, hvb, hvd⟩
    have hs₁ : A.ConfigStep ⟨la, q₁, a.toList ++ b.toList, rb⟩ ⟨u, q₂, [], v⟩ := by
      refine configStep_iff.mpr ⟨a, b, h₁, ?_, hua, hvb⟩
      simp
    have hs₂ : A.ConfigStep ⟨lc, q₁', c.toList ++ d.toList, rd⟩ ⟨u, q₂, [], v⟩ := by
      refine configStep_iff.mpr ⟨c, d, h₂, ?_, huc, hvd⟩
      simp
    have heq := hbwd.configStep_unique hs₁ hs₂
    have hq : q₁ = q₁' := congrArg Config.state heq
    have hla : la = lc := congrArg Config.leftRead heq
    have hrb : rb = rd := congrArg Config.rightRead heq
    have ha : a = c := by
      have h : la ++ a.toList = la ++ c.toList := by
        rw [← hua, huc, hla]
      exact option_toList_injective (List.append_cancel_left h)
    have hb : b = d := by
      have h : b.toList ++ rb = d.toList ++ rb := by
        rw [← hvb, hvd, hrb]
      exact option_toList_injective (List.append_cancel_right h)
    exact hne (by rw [hq, ha, hb])
  · intro hdisj
    rw [isBackwardDeterministic_iff_configStep]
    intro c c₁ c₂ hs₁ hs₂
    rcases (configStep_iff.mp hs₁) with ⟨a, b, h₁, hu₁, hl₁, hr₁⟩
    rcases (configStep_iff.mp hs₂) with ⟨cd₁, cd₂, h₂, hu₂, hl₂, hr₂⟩
    by_cases hsame : (c₁.state, a, b) = (c₂.state, cd₁, cd₂)
    · rcases Prod.mk.inj hsame with ⟨hq, hrest⟩
      rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
      have hl : c₁.leftRead = c₂.leftRead := List.append_cancel_right (hl₁.symm.trans hl₂)
      have hr : c₁.rightRead = c₂.rightRead := List.append_cancel_left (hr₁.symm.trans hr₂)
      exact Config.ext hl hq (hu₁.trans hu₂.symm) hr
    · exfalso
      rcases hdisj c₁.state c₂.state c.state a b cd₁ cd₂ h₁ h₂ hsame with
        ⟨x, y, rfl, rfl, hxy⟩ | ⟨x, y, rfl, rfl, hxy⟩
      · have h := congrArg List.reverse (hl₁.symm.trans hl₂)
        simp only [Option.toList_some, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.cons.injEq] at h
        exact hxy h.1
      · have h := hr₁.symm.trans hr₂
        simp only [Option.toList_some, List.cons_append, List.nil_append, List.cons.injEq] at h
        exact hxy h.1

/-- Head-tagged predecessor set at `(q', w')` when the adjacent already-read letters are `a` on
the left and `b` on the right (`main.tex:154–160`): all tuples `(q, h₁, h₂, w)` where `(h₁, h₂)`
is `(a, λ)`, `(λ, b)`, or `(a, b)`, `w = h₁ ++ w' ++ h₂`, and `q' ∈ δ(q, (h₁, h₂))`. -/
def HeadTaggedPredecessors (A : TwoHeadAutomaton V Q) (w' : List V) (q' : Q) (a b : V) :
    Set (Q × Option V × Option V × List V) :=
  { t | q' ∈ A.step t.1 t.2.1 t.2.2.1 ∧
      t.2.2.2 = t.2.1.toList ++ w' ++ t.2.2.1.toList ∧
      ((t.2.1 = some a ∧ t.2.2.1 = none) ∨
       (t.2.1 = none ∧ t.2.2.1 = some b) ∨
       (t.2.1 = some a ∧ t.2.2.1 = some b)) }

/-- Characterization of membership in `HeadTaggedPredecessors`. -/
lemma mem_headTaggedPredecessors_iff {A : TwoHeadAutomaton V Q} {w' : List V} {q' : Q}
    {a b : V} {t : Q × Option V × Option V × List V} :
    t ∈ HeadTaggedPredecessors A w' q' a b ↔
      q' ∈ A.step t.1 t.2.1 t.2.2.1 ∧
      t.2.2.2 = t.2.1.toList ++ w' ++ t.2.2.1.toList ∧
      ((t.2.1 = some a ∧ t.2.2.1 = none) ∨
       (t.2.1 = none ∧ t.2.2.1 = some b) ∨
       (t.2.1 = some a ∧ t.2.2.1 = some b)) := by
  rfl

/-- **Theorem 2** (`main.tex:153–171`, head-tagged repair):
A `λ`-free 2-head finite automaton `A` is backward deterministic if and only if for every
`w' ∈ V*`, `q' ∈ Q`, and `a, b ∈ V`, there is at most one head-tagged predecessor transition
`(q, h₁, h₂, w)` with `(h₁, h₂) ∈ {(a, λ), (λ, b), (a, b)}` (so `w ∈ {a w', w' b, a w' b}`)
reaching `(q', w')`. -/
theorem isBackwardDeterministic_iff_headTagged {A : TwoHeadAutomaton V Q}
    (hfree : A.IsLambdaFree) :
    A.IsBackwardDeterministic ↔
      ∀ (w' : List V) (q' : Q) (a b : V),
        (HeadTaggedPredecessors A w' q' a b).Subsingleton := by
  rw [isBackwardDeterministic_iff_labelsDisjoint]
  have hfree' := isLambdaFree_iff.mp hfree
  constructor
  · intro hdisj w' q' a b t₁ ht₁ t₂ ht₂
    by_contra hne
    rcases ht₁ with ⟨hm₁, hw₁, hc₁⟩
    rcases ht₂ with ⟨hm₂, hw₂, hc₂⟩
    have htriple_ne : (t₁.1, t₁.2.1, t₁.2.2.1) ≠ (t₂.1, t₂.2.1, t₂.2.2.1) := by
      intro heq
      apply hne
      rcases Prod.mk.inj heq with ⟨h1, hrest⟩
      rcases Prod.mk.inj hrest with ⟨h2, h3⟩
      have hw : t₁.2.2.2 = t₂.2.2.2 := by rw [hw₁, hw₂, h2, h3]
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 hw))
    have hdis := hdisj t₁.1 t₂.1 q' t₁.2.1 t₁.2.2.1 t₂.2.1 t₂.2.2.1 hm₁ hm₂ htriple_ne
    rcases hdis with ⟨x, y, hx, hy, hxy⟩ | ⟨x, y, hx, hy, hxy⟩
    · rcases hc₁ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases hc₂ with ⟨h2, _⟩ | ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        simp_all
    · rcases hc₁ with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;>
        rcases hc₂ with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
        simp_all
  · intro hsub q₁ q₁' q₂ a b c d hm₁ hm₂ hne
    by_contra hnd
    rw [labelsDisjoint_iff] at hnd
    push Not at hnd
    have hv : Nonempty V := by
      cases a with
      | some x => exact ⟨x⟩
      | none =>
        cases b with
        | some y => exact ⟨y⟩
        | none =>
          rw [hfree'] at hm₁
          exact False.elim hm₁
    rcases hv with ⟨v₀⟩
    let a₀ : V := match a, c with
      | some x, _ => x
      | none, some y => y
      | none, none => v₀
    let b₀ : V := match b, d with
      | some x, _ => x
      | none, some y => y
      | none, none => v₀
    have ha_compat : a = none ∨ a = some a₀ := by
      cases a <;> simp [a₀]
    have hc_compat : c = none ∨ c = some a₀ := by
      cases a with
      | none => cases c <;> simp [a₀]
      | some x =>
        cases c with
        | none => exact Or.inl rfl
        | some y =>
          right
          have hxy : x = y := hnd.1 x y rfl rfl
          simp [a₀, hxy]
    have hb_compat : b = none ∨ b = some b₀ := by
      cases b <;> simp [b₀]
    have hd_compat : d = none ∨ d = some b₀ := by
      cases b with
      | none => cases d <;> simp [b₀]
      | some x =>
        cases d with
        | none => exact Or.inl rfl
        | some y =>
          right
          have hxy : x = y := hnd.2 x y rfl rfl
          simp [b₀, hxy]
    have ht₁ : (q₁, a, b, a.toList ++ [] ++ b.toList) ∈ HeadTaggedPredecessors A [] q₂ a₀ b₀ := by
      refine ⟨hm₁, rfl, ?_⟩
      rcases ha_compat with ha | ha <;> rcases hb_compat with hb | hb
      · rw [ha, hb, hfree'] at hm₁; exact False.elim hm₁
      · exact Or.inr (Or.inl ⟨ha, hb⟩)
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr (Or.inr ⟨ha, hb⟩)
    have ht₂ : (q₁', c, d, c.toList ++ [] ++ d.toList) ∈ HeadTaggedPredecessors A [] q₂ a₀ b₀ := by
      refine ⟨hm₂, rfl, ?_⟩
      rcases hc_compat with hc | hc <;> rcases hd_compat with hd | hd
      · rw [hc, hd, hfree'] at hm₂; exact False.elim hm₂
      · exact Or.inr (Or.inl ⟨hc, hd⟩)
      · exact Or.inl ⟨hc, hd⟩
      · exact Or.inr (Or.inr ⟨hc, hd⟩)
    have heq := hsub [] q₂ a₀ b₀ ht₁ ht₂
    rcases Prod.mk.inj heq with ⟨hq, hrest⟩
    rcases Prod.mk.inj hrest with ⟨ha, hrest2⟩
    rcases Prod.mk.inj hrest2 with ⟨hb, _⟩
    exact hne (by rw [hq, ha, hb])

/-- Counterexample showing that the literal untagged `(q, w) ⇒ (q', w')` condition of Theorem 2
(`main.tex:154–156`) fails at `w' = []` even on the trim 1-state complete reversible (RC-2H)
automaton accepting `Bool*`. -/
theorem theorem2_literal_counterexample :
    ∃ A : TwoHeadAutomaton Bool Unit,
      A.IsTrim ∧ A.IsReversibleComplete ∧
      ¬ (∀ (w' : List Bool) (q' : Unit) (a b : Bool) (q₁ q₂ : Unit) (w₁ w₂ : List Bool),
        (w₁ = a :: w' ∨ w₁ = w' ++ [b] ∨ w₁ = a :: (w' ++ [b])) →
        (w₂ = a :: w' ∨ w₂ = w' ++ [b] ∨ w₂ = a :: (w' ++ [b])) →
        A.Step (q₁, w₁) (q', w') → A.Step (q₂, w₂) (q', w') →
        q₁ = q₂ ∧ w₁ = w₂) := by
  let A : TwoHeadAutomaton Bool Unit :=
    { start := ()
      step := fun _ a b ↦ if a.isSome ∧ b = none then {()} else ∅
      accept := {()} }
  have hdet : A.IsDeterministic := by
    rw [isDeterministic_iff_labelsDisjoint, isLambdaFree_iff]
    refine ⟨fun _ ↦ by simp [A], fun _ q₁ q₂ a b c d h₁ h₂ hne ↦ ?_⟩
    cases a <;> cases b <;> cases c <;> cases d <;> simp [A] at h₁ h₂
    rename_i x y
    by_cases hxy : x = y
    · subst hxy
      cases q₁
      cases q₂
      exact False.elim (hne rfl)
    · exact Or.inl ⟨x, y, rfl, rfl, hxy⟩
  have hbwd : A.IsBackwardDeterministic := by
    rw [isBackwardDeterministic_iff_labelsDisjoint]
    intro q₁ q₁' _ a b c d h₁ h₂ hne
    cases a <;> cases b <;> cases c <;> cases d <;> simp [A] at h₁ h₂
    rename_i x y
    by_cases hxy : x = y
    · subst hxy
      cases q₁
      cases q₁'
      exact False.elim (hne rfl)
    · exact Or.inl ⟨x, y, rfl, rfl, hxy⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [isTrim_iff, allStatesReachable_iff]
    refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
    · cases q; exact reachable_iff.mpr ⟨[], [], .refl⟩
    · cases q; exact useful_iff.mpr ⟨[], (), rfl, .refl⟩
  · rw [isReversibleComplete_iff, isReversible_iff, isComplete_iff]
    refine ⟨⟨hdet, hbwd⟩, hdet, fun c hw ↦ ?_⟩
    cases h : c.unread with
    | nil => exact False.elim (hw h)
    | cons x xs =>
      refine ⟨⟨c.leftRead ++ [x], (), xs, c.rightRead⟩, ?_⟩
      refine configStep_iff.mpr ⟨some x, none, by simp [A], by simp [h], rfl, rfl⟩
  · intro h
    have hs₁ : A.Step ((), [false]) ((), []) :=
      step_iff.mpr ⟨some false, none, by simp [A], rfl⟩
    have hs₂ : A.Step ((), [true]) ((), []) :=
      step_iff.mpr ⟨some true, none, by simp [A], rfl⟩
    have hcontra := h [] () false true () () [false] [true]
      (Or.inl rfl) (Or.inr (Or.inl rfl)) hs₁ hs₂
    exact Bool.false_ne_true (List.cons.inj hcontra.2).1

/-- Counterexample showing that without `λ`-freeness, a 2-head automaton with `(λ, λ)`-transitions
can satisfy the head-tagged condition of Theorem 2 while failing backward determinism. -/
theorem theorem2_lambda_counterexample :
    ∃ A : TwoHeadAutomaton Bool Bool,
      A.AllStatesReachable ∧
      (∀ (w' : List Bool) (q' : Bool) (a b : Bool),
        (HeadTaggedPredecessors A w' q' a b).Subsingleton) ∧
      ¬ A.IsBackwardDeterministic := by
  let A : TwoHeadAutomaton Bool Bool :=
    { start := false
      step := fun _ a b ↦ if a = none ∧ b = none then {true} else ∅
      accept := {true} }
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [allStatesReachable_iff]
    intro q
    cases q
    · exact reachable_iff.mpr ⟨[], [], .refl⟩
    · exact reachable_iff.mpr ⟨[], [],
        Relation.ReflTransGen.single (step_iff.mpr ⟨none, none, by simp [A], rfl⟩)⟩
  · intro _ q' a b t₁ ht₁
    exfalso
    rcases ht₁ with ⟨hm₁, _, hc₁⟩
    rcases hc₁ with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · simp [A, h1] at hm₁
    · simp [A, h2] at hm₁
    · simp [A, h1] at hm₁
  · intro hbwd
    have hs₁ : A.ConfigStep ⟨[], false, [], []⟩ ⟨[], true, [], []⟩ :=
      configStep_iff.mpr ⟨none, none, by simp [A], rfl, rfl, rfl⟩
    have hs₂ : A.ConfigStep ⟨[], true, [], []⟩ ⟨[], true, [], []⟩ :=
      configStep_iff.mpr ⟨none, none, by simp [A], rfl, rfl, rfl⟩
    have heq := hbwd.configStep_unique hs₁ hs₂
    exact Bool.false_ne_true (congrArg Config.state heq)

/-! ### Lemma 1 and Preservation under `swapHeads` -/

private lemma reaches_swapHeads_mp {A : TwoHeadAutomaton V Q} {q₁ q₂ : Q} {w₁ w₂ : List V}
    (h : A.swapHeads.Reaches (q₁, w₁) (q₂, w₂)) :
    A.Reaches (q₁, w₁.reverse) (q₂, w₂.reverse) := by
  generalize hc₂ : (q₂, w₂) = c₂ at h
  induction h generalizing q₂ w₂ with
  | refl =>
    cases hc₂
    exact .refl
  | @tail d₂ d₃ _ hstep ih =>
    cases hc₂
    exact (ih (q₂ := d₂.1) (w₂ := d₂.2) rfl).tail (step_swapHeads_iff.mp hstep)

/-- `Reaches` in `A.swapHeads` corresponds to reversing the unread words in `A.Reaches`. -/
lemma reaches_swapHeads_iff {A : TwoHeadAutomaton V Q} {q₁ q₂ : Q} {w₁ w₂ : List V} :
    A.swapHeads.Reaches (q₁, w₁) (q₂, w₂) ↔ A.Reaches (q₁, w₁.reverse) (q₂, w₂.reverse) := by
  refine ⟨reaches_swapHeads_mp, fun h ↦ ?_⟩
  have h' := reaches_swapHeads_mp (A := A.swapHeads) (by simpa using h)
  simpa using h'

/-- **Lemma 1** (`main.tex:177–183`):
Interchanging the roles of the two heads (`swapHeads`) yields a 2-head automaton accepting the
reversed language `L(A)^R`. -/
theorem accepts_swapHeads (A : TwoHeadAutomaton V Q) :
    A.swapHeads.accepts = A.accepts.reverse := by
  ext w
  simp only [mem_accepts_iff, swapHeads_start, swapHeads_accept, Language.mem_reverse]
  constructor
  · rintro ⟨q, hq, hreach⟩
    exact ⟨q, hq, by simpa using reaches_swapHeads_iff.mp hreach⟩
  · rintro ⟨q, hq, hreach⟩
    refine ⟨q, hq, reaches_swapHeads_iff.mpr ?_⟩
    simpa using hreach

/-- Existential statement of **Lemma 1** (`main.tex:177–179`). -/
theorem exists_swapHeads_accepts_reverse (A : TwoHeadAutomaton V Q) :
    ∃ A' : TwoHeadAutomaton V Q,
      A'.start = A.start ∧ A'.accept = A.accept ∧
      (∀ q a b, A'.step q a b = A.step q b a) ∧
      A'.accepts = A.accepts.reverse :=
  ⟨A.swapHeads, rfl, rfl, fun _ _ _ ↦ rfl, accepts_swapHeads A⟩

namespace TwoHeadAutomaton

/-- `swapHeads` preserves determinism. -/
lemma IsDeterministic.swapHeads {A : TwoHeadAutomaton V Q} (h : A.IsDeterministic) :
    A.swapHeads.IsDeterministic := by
  rw [isDeterministic_iff_configStep]
  refine ⟨fun c₁ c₂ hs heq ↦ ?_, fun c c₁ c₂ hs₁ hs₂ ↦ ?_⟩
  · have hs' := configStep_swapHeads_iff.mp hs
    exact h.unread_ne hs' (by simp [heq])
  · have hs₁' := configStep_swapHeads_iff.mp hs₁
    have hs₂' := configStep_swapHeads_iff.mp hs₂
    exact reverseConfig_injective (h.configStep_unique hs₁' hs₂')

/-- `swapHeads` preserves backward determinism. -/
lemma IsBackwardDeterministic.swapHeads {A : TwoHeadAutomaton V Q}
    (h : A.IsBackwardDeterministic) : A.swapHeads.IsBackwardDeterministic := by
  rw [isBackwardDeterministic_iff_configStep]
  intro c c₁ c₂ hs₁ hs₂
  exact reverseConfig_injective
    (h.configStep_unique (configStep_swapHeads_iff.mp hs₁) (configStep_swapHeads_iff.mp hs₂))

/-- `swapHeads` preserves reversibility. -/
lemma IsReversible.swapHeads {A : TwoHeadAutomaton V Q} (h : A.IsReversible) :
    A.swapHeads.IsReversible :=
  isReversible_iff.mpr ⟨h.isDeterministic.swapHeads, h.isBackwardDeterministic.swapHeads⟩

/-- `swapHeads` preserves 1-limitedness. -/
lemma IsOneLimited.swapHeads {A : TwoHeadAutomaton V Q} (h : A.IsOneLimited) :
    A.swapHeads.IsOneLimited := by
  rw [isOneLimited_iff]
  intro q a b hne
  exact (isOneLimited_iff.mp h q b a hne).symm

/-- `swapHeads` preserves 1-limited reversibility. -/
lemma IsReversibleOneLimited.swapHeads {A : TwoHeadAutomaton V Q}
    (h : A.IsReversibleOneLimited) : A.swapHeads.IsReversibleOneLimited :=
  isReversibleOneLimited_iff.mpr ⟨h.isReversible.swapHeads, h.isOneLimited.swapHeads⟩

/-- `swapHeads` preserves completeness. -/
lemma IsComplete.swapHeads {A : TwoHeadAutomaton V Q} (h : A.IsComplete) :
    A.swapHeads.IsComplete := by
  rw [isComplete_iff]
  refine ⟨h.isDeterministic.swapHeads, fun c hw ↦ ?_⟩
  have hrev : (reverseConfig c).unread ≠ [] := by
    simp [hw]
  rcases h.exists_configStep (reverseConfig c) hrev with ⟨c', hc'⟩
  refine ⟨reverseConfig c', configStep_swapHeads_iff.mpr ?_⟩
  simpa using hc'

/-- `swapHeads` preserves complete reversibility. -/
lemma IsReversibleComplete.swapHeads {A : TwoHeadAutomaton V Q}
    (h : A.IsReversibleComplete) : A.swapHeads.IsReversibleComplete :=
  isReversibleComplete_iff.mpr ⟨h.isReversible.swapHeads, h.isComplete.swapHeads⟩

end TwoHeadAutomaton

/-! ### Theorem 3: Sharp Reversibility Characterization & Counterexample -/

/-- **Theorem 3** (`main.tex:191–202`, sharp `↔` repair):
A deterministic 2-head automaton `A` is reversible if and only if for any two distinct incoming
transitions `q₂ ∈ δ(q₁, (a, b))` and `q₂ ∈ δ(q₁', (c, d))`, either both left symbols are
distinct letters (`a = some x, c = some y, x ≠ y`) or both right symbols are distinct letters
(`b = some x, d = some y, x ≠ y`). -/
theorem isReversible_iff_of_isDeterministic {A : TwoHeadAutomaton V Q}
    (hdet : A.IsDeterministic) :
    A.IsReversible ↔
      ∀ (q₁ q₁' q₂ : Q) (a b c d : Option V),
        q₂ ∈ A.step q₁ a b → q₂ ∈ A.step q₁' c d →
        (q₁, a, b) ≠ (q₁', c, d) → LabelsDisjoint a b c d := by
  rw [isReversible_iff, and_iff_right hdet, isBackwardDeterministic_iff_labelsDisjoint]

/-- Counterexample refuting the literal sufficient condition of Theorem 3 (`main.tex:191–194`):
the trim 2-state D-2H automaton over `Bool` with
`δ(q₀, (a, λ)) = {q₁}` and `δ(q₁, (a, b)) = {q₁}` satisfies `(a ≠ c ∨ b ≠ d) ∧ |ad| ≥ 1 ∧ |bc| ≥ 1`
for every pair of distinct transitions entering the same state, yet is NOT reversible (both
`(q₀, [a])` and `(q₁, [a, b])` are valid predecessors of `([a], q₁, [], [b])`). -/
theorem theorem3_literal_counterexample :
    ∃ A : TwoHeadAutomaton Bool Bool,
      A.IsTrim ∧ A.IsDeterministic ∧
      (∀ (q₁ q₁' q₂ : Bool) (a b c d : Option Bool),
        q₂ ∈ A.step q₁ a b → q₂ ∈ A.step q₁' c d →
        (q₁, a, b) ≠ (q₁', c, d) →
        (a ≠ c ∨ b ≠ d) ∧ (a.isSome ∨ d.isSome) ∧ (b.isSome ∨ c.isSome)) ∧
      ¬ A.IsReversible := by
  let A : TwoHeadAutomaton Bool Bool :=
    { start := false
      step := fun q a b ↦
        if q = false ∧ a = some false ∧ b = none then {true}
        else if q = true ∧ a = some false ∧ b = some true then {true}
        else ∅
      accept := {true} }
  have hmem_iff : ∀ q a b q₂, q₂ ∈ A.step q a b →
      (q = false ∧ a = some false ∧ b = none ∧ q₂ = true) ∨
      (q = true ∧ a = some false ∧ b = some true ∧ q₂ = true) := by
    intro q a b q₂ h
    simp only [A] at h
    split_ifs at h with h1 h2
    · exact Or.inl ⟨h1.1, h1.2.1, h1.2.2, h⟩
    · exact Or.inr ⟨h2.1, h2.2.1, h2.2.2, h⟩
    · exact False.elim h
  have htrim : A.IsTrim := by
    rw [isTrim_iff, allStatesReachable_iff]
    refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
    · cases q
      · exact reachable_iff.mpr ⟨[], [], .refl⟩
      · exact reachable_iff.mpr ⟨[false], [], Relation.ReflTransGen.single
          (step_iff.mpr ⟨some false, none, by simp [A], rfl⟩)⟩
    · cases q
      · exact useful_iff.mpr ⟨[false], true, rfl, Relation.ReflTransGen.single
          (step_iff.mpr ⟨some false, none, by simp [A], rfl⟩)⟩
      · exact useful_iff.mpr ⟨[], true, rfl, .refl⟩
  have hdet : A.IsDeterministic := by
    rw [isDeterministic_iff_labelsDisjoint, isLambdaFree_iff]
    refine ⟨fun q ↦ by cases q <;> simp [A], fun q q₁ q₂ a b c d h₁ h₂ hne ↦ ?_⟩
    exfalso
    rcases hmem_iff q a b q₁ h₁ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases hmem_iff _ c d q₂ h₂ with ⟨h0, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl⟩
    · exact hne rfl
    · cases h0
    · cases h0
    · exact hne rfl
  refine ⟨A, htrim, hdet, ?_, ?_⟩
  · intro q₁ q₁' q₂ a b c d h₁ h₂ hne
    rcases hmem_iff q₁ a b q₂ h₁ with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩ <;>
      rcases hmem_iff q₁' c d q₂ h₂ with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩
    · exact False.elim (hne rfl)
    · simp
    · simp
    · exact False.elim (hne rfl)
  · intro hrev
    have hdisj := (isReversible_iff_of_isDeterministic hdet).mp hrev
    have h₁ : true ∈ A.step false (some false) none := by simp [A]
    have h₂ : true ∈ A.step true (some false) (some true) := by simp [A]
    have hne : (false, some false, (none : Option Bool)) ≠ (true, some false, some true) := by
      simp
    rcases hdisj false true true (some false) none (some false) (some true) h₁ h₂ hne with
      ⟨x, y, hx, hy, hxy⟩ | ⟨_, _, hx, _, _⟩
    · cases hx; cases hy; exact hxy rfl
    · cases hx

/-! ### Path Extraction Helper for Computation Traces -/

/-- Convert a multi-step `ConfigReaches` computation into an explicit indexed sequence of
configurations. -/
lemma configReaches_exists_path {A : TwoHeadAutomaton V Q} {c₀ cₙ : Config V Q}
    (h : A.ConfigReaches c₀ cₙ) :
    ∃ (r : ℕ) (f : Fin (r + 1) → Config V Q),
      f 0 = c₀ ∧ f ⟨r, Nat.lt_succ_self r⟩ = cₙ ∧
      ∀ i : Fin r, A.ConfigStep (f i.castSucc) (f i.succ) := by
  induction h with
  | refl =>
    exact ⟨0, fun _ ↦ c₀, rfl, rfl, fun i ↦ Fin.elim0 i⟩
  | @tail d₁ d₂ _ hstep ih =>
    rcases ih with ⟨r, f, hf0, hfr, hsteps⟩
    refine ⟨r + 1, Fin.snoc f d₂, ?_, ?_, ?_⟩
    · simpa [Fin.snoc] using hf0
    · simp [Fin.snoc]
    · intro i
      by_cases hi : i.val < r
      · have hcast : (i.castSucc : Fin (r + 2)) =
            (⟨i.val, Nat.lt_succ_of_lt hi⟩ : Fin (r + 1)).castSucc := by
          ext; rfl
        have hsucc : (i.succ : Fin (r + 2)) =
            (⟨i.val + 1, Nat.succ_lt_succ hi⟩ : Fin (r + 1)).castSucc := by
          ext; rfl
        rw [hcast, hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hsteps ⟨i.val, hi⟩
      · have hir : i.val = r := by omega
        have hcast : (i.castSucc : Fin (r + 2)) =
            (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)).castSucc := by
          ext; simp [hir]
        have hsucc : (i.succ : Fin (r + 2)) = Fin.last (r + 1) := by
          ext; simp [hir]
        rw [hcast, hsucc, Fin.snoc_castSucc, Fin.snoc_last, hfr]
        exact hstep

/-- Every sub-interval of a configuration path gives a `ConfigReaches` relation. -/
lemma configReaches_of_path {A : TwoHeadAutomaton V Q} {r : ℕ} {f : Fin (r + 1) → Config V Q}
    (hsteps : ∀ i : Fin r, A.ConfigStep (f i.castSucc) (f i.succ))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) :
    A.ConfigReaches (f ⟨i, Nat.lt_succ_of_le (hij.trans hj)⟩)
      (f ⟨j, Nat.lt_succ_of_le hj⟩) := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi
    exact .refl
  | succ k ih =>
    by_cases hik : i ≤ k
    · exact (ih hik (Nat.le_of_succ_le hj)).tail (hsteps ⟨k, hj⟩)
    · have hi : i = k + 1 := by omega
      subst hi
      exact .refl

/-! ### Regular Languages Are in `2detLIN` (`main.tex:230`) -/

/-- Embed a Mathlib `DFA` as a complete 1-limited deterministic 2-head automaton reading strictly
with the first (left-to-right) head. -/
@[expose, simps]
def ofDFA (M : DFA V Q) : TwoHeadAutomaton V Q where
  start := M.start
  step q a b :=
    match a, b with
    | some x, none => {M.step q x}
    | _, _ => ∅
  accept := M.accept

/-- `ofDFA M` is 1-limited. -/
lemma ofDFA_isOneLimited (M : DFA V Q) : (ofDFA M).IsOneLimited := by
  rw [isOneLimited_iff]
  intro q a b ⟨q', hmem⟩
  cases a <;> cases b <;> simp [ofDFA] at hmem ⊢

/-- `ofDFA M` is deterministic. -/
lemma ofDFA_isDeterministic (M : DFA V Q) : (ofDFA M).IsDeterministic := by
  rw [isDeterministic_iff_labelsDisjoint, isLambdaFree_iff]
  refine ⟨fun _ ↦ rfl, fun q q₁ q₂ a b c d h₁ h₂ hne ↦ ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [ofDFA_step, Set.mem_empty_iff_false, Set.mem_singleton_iff] at h₁ h₂
  · rename_i x y
    by_cases hxy : x = y
    · subst hxy
      exact False.elim (hne (by rw [h₁, h₂]))
    · exact Or.inl ⟨x, y, rfl, rfl, hxy⟩

/-- `ofDFA M` is complete. -/
lemma ofDFA_isComplete (M : DFA V Q) : (ofDFA M).IsComplete := by
  rw [isComplete_iff]
  refine ⟨ofDFA_isDeterministic M, fun c hw ↦ ?_⟩
  cases h : c.unread with
  | nil => exact False.elim (hw h)
  | cons x xs =>
    exact ⟨⟨c.leftRead ++ [x], M.step c.state x, xs, c.rightRead⟩,
      configStep_iff.mpr ⟨some x, none, by simp [ofDFA], by simp [h], rfl, rfl⟩⟩

private lemma ofDFA_reaches_evalFrom (M : DFA V Q) (q : Q) (w : List V) :
    (ofDFA M).Reaches (q, w) (M.evalFrom q w, []) := by
  induction w generalizing q with
  | nil => exact .refl
  | cons x xs ih =>
    have hstep : (ofDFA M).Step (q, x :: xs) (M.step q x, xs) :=
      step_iff.mpr ⟨some x, none, by simp [ofDFA], by simp⟩
    exact Relation.ReflTransGen.head hstep (ih (M.step q x))

/-- `ofDFA M` accepts the exact same language as `M`. -/
theorem accepts_ofDFA (M : DFA V Q) : (ofDFA M).accepts = M.accepts := by
  ext w
  rw [mem_accepts_iff, DFA.mem_accepts]
  constructor
  · rintro ⟨q, hq, hreach⟩
    have hrun := ofDFA_reaches_evalFrom M M.start w
    have heq := (ofDFA_isDeterministic M).reaches_empty_unique hreach hrun
    simpa [DFA.eval, heq] using hq
  · intro hacc
    exact ⟨M.eval w, hacc, ofDFA_reaches_evalFrom M M.start w⟩

/-- Every regular language belongs to `2detLIN` (`main.tex:230`). -/
theorem isRegular_subset_twoDetLIN :
    { L : Language V | L.IsRegular } ⊆ twoDetLIN V := by
  intro L hreg
  rcases Language.isRegular_iff.mp hreg with ⟨σ, _, M, rfl⟩
  exact mem_twoDetLIN_iff.mpr ⟨σ, inferInstance, ofDFA M, ofDFA_isDeterministic M, accepts_ofDFA M⟩

end Characterizations

/-! ### Lemma 2 and Theorem 4 (`2revLIN ⊂ 2detLIN`) -/

section LemmaRegNotRev

variable {V : Type*}

private lemma replicate_ne_of_b_before_a {a b : V} (hab : a ≠ b) (u v : List V)
    (hu : u ≠ []) (hub : ∀ x ∈ u, x = b) :
    u ++ [a] ++ v ∉ langAB a b := by
  rw [mem_langAB_iff]
  rintro ⟨n, m, heq⟩
  cases u with
  | nil => exact hu rfl
  | cons x xs =>
    have hxb : x = b := hub x (by simp)
    subst x
    cases n with
    | zero =>
      have ha_mem : a ∈ List.replicate m b := by
        have : a ∈ (b :: xs) ++ [a] ++ v := by simp
        rw [heq] at this
        simpa using this
      exact hab (List.eq_of_mem_replicate ha_mem)
    | succ k =>
      rw [List.replicate_succ] at heq
      simp only [List.cons_append, List.cons.injEq] at heq
      exact hab heq.1.symm

private lemma reverse_langAB (a b : V) : (langAB a b).reverse = langAB b a := by
  ext w
  simp only [Language.mem_reverse, mem_langAB_iff]
  constructor
  · rintro ⟨n, m, h⟩
    refine ⟨m, n, ?_⟩
    have h' := congrArg List.reverse h
    simpa [List.reverse_append, List.reverse_replicate] using h'
  · rintro ⟨m, n, h⟩
    refine ⟨n, m, ?_⟩
    rw [h, List.reverse_append, List.reverse_replicate, List.reverse_replicate]

private lemma not_accepts_langAB_of_left {Q : Type*} [Finite Q]
    (A : TwoHeadAutomaton V Q) (hrev : A.IsReversible) {a b : V} (hab : a ≠ b)
    (hacc : A.accepts = langAB a b)
    (hleftb : (A.step A.start (some b) none).Nonempty) : False := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let k := Fintype.card Q
  let m := 2 * k + 2
  have hbm_mem : List.replicate m b ∈ A.accepts := by
    rw [hacc, mem_langAB_iff]
    exact ⟨0, m, by simp⟩
  rcases (mem_accepts_iff.mp hbm_mem) with ⟨qf, _, hreach⟩
  rcases hreach.lift_config [] [] with ⟨u_end, v_end, hcreach⟩
  rcases configReaches_exists_path hcreach with ⟨r, f, hf0, hfr, hsteps⟩
  -- Every letter in every part of `f i` is `b`.
  have hinput : ∀ i : Fin (r + 1),
      (f i).leftRead ++ (f i).unread ++ (f i).rightRead = List.replicate m b := by
    intro i
    have hcr := configReaches_of_path hsteps (Nat.zero_le i.val) (Nat.le_of_lt_succ i.isLt)
    have heq := hcr.input_eq
    simpa [hf0] using heq
  -- Each step consumes at most 2 letters, so `r ≥ k + 1`.
  have hf0_fin : f ⟨0, Nat.zero_lt_succ r⟩ = ⟨[], A.start, List.replicate m b, []⟩ := hf0
  have hlen_bound : ∀ i : ℕ, (hi : i ≤ r) →
      m ≤ (f ⟨i, Nat.lt_succ_of_le hi⟩).unread.length + 2 * i := by
    intro i
    induction i with
    | zero =>
      intro _
      have hun0 : (f ⟨0, Nat.zero_lt_succ r⟩).unread = List.replicate m b :=
        congrArg Config.unread hf0_fin
      change m ≤ (f ⟨0, Nat.zero_lt_succ r⟩).unread.length + 2 * 0
      rw [hun0]
      simp
    | succ j ih =>
      intro hj
      have hj' := ih (Nat.le_of_succ_le hj)
      have hcs : A.ConfigStep (f ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩)
          (f ⟨j + 1, Nat.lt_succ_of_le hj⟩) := by
        simpa using hsteps ⟨j, hj⟩
      rcases (configStep_iff.mp hcs) with ⟨x, y, _, hu, _, _⟩
      have hxl : x.toList.length ≤ 1 := by cases x <;> simp
      have hyl : y.toList.length ≤ 1 := by cases y <;> simp
      have hstep_len : (f ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩).unread.length ≤
          (f ⟨j + 1, Nat.lt_succ_of_le hj⟩).unread.length + 2 := by
        have := congrArg List.length hu
        simp only [List.length_append] at this
        omega
      omega
  have hr_ge : k + 1 ≤ r := by
    have hb := hlen_bound r le_rfl
    have hnil : (f ⟨r, Nat.lt_succ_self r⟩).unread = [] := by
      rw [hfr]
    rw [hnil] at hb
    simp only [List.length_nil, zero_add] at hb
    omega
  -- Step 0 → 1 must read `(some b, none)`, so `(f i).leftRead ≠ []` for all `1 ≤ i ≤ r`.
  rcases hleftb with ⟨q₁, hq₁⟩
  have hstep0 : f ⟨1, by omega⟩ = ⟨[b], q₁, List.replicate (m - 1) b, []⟩ := by
    have h0_eq : f 0 = ⟨[], A.start, List.replicate m b, []⟩ := hf0
    have hcand : A.ConfigStep (f 0) ⟨[b], q₁, List.replicate (m - 1) b, []⟩ := by
      rw [h0_eq]
      refine configStep_iff.mpr ⟨some b, none, hq₁, ?_, rfl, rfl⟩
      have hm_pos : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_pos]
      simp [List.replicate_succ]
    have hreal : A.ConfigStep (f 0) (f ⟨1, by omega⟩) := hsteps ⟨0, by omega⟩
    exact hrev.isDeterministic.configStep_unique hreal hcand
  have hleft_ne_nil : ∀ i : ℕ, (hi1 : 1 ≤ i) → (hir : i ≤ r) →
      (f ⟨i, Nat.lt_succ_of_le hir⟩).leftRead ≠ [] := by
    intro i hi1 hir
    have hcr := configReaches_of_path hsteps hi1 hir
    rcases hcr.exists_read_parts with ⟨p, _, hl, _, _, _⟩
    rw [hl, hstep0]
    simp
  -- For every `1 ≤ i ≤ r`, `(f i).state ≠ A.start`.
  have hne_start : ∀ i : ℕ, (hi1 : 1 ≤ i) → (hir : i ≤ r) →
      (f ⟨i, Nat.lt_succ_of_le hir⟩).state ≠ A.start := by
    intro i hi1 hir hst
    have hcr := configReaches_of_path hsteps (Nat.zero_le i) hir
    rcases hcr.exists_read_parts with ⟨p, s, hl, hr, _, hframe⟩
    rw [hf0_fin] at hl hr hframe
    dsimp only at hl hr hframe
    have hp_ne : p ≠ [] := by
      have := hleft_ne_nil i hi1 hir
      simpa [hl] using this
    have hp_all_b : ∀ x ∈ p, x = b := by
      intro x hx
      have hmem : x ∈ List.replicate m b := by
        rw [← hinput ⟨i, Nat.lt_succ_of_le hir⟩]
        simp [hl, hx]
      exact List.eq_of_mem_replicate hmem
    have ha_acc : [a] ∈ A.accepts := by
      rw [hacc, mem_langAB_iff]
      exact ⟨1, 0, by simp⟩
    rcases (mem_accepts_iff.mp ha_acc) with ⟨qa, hqa, hreach_a⟩
    have h1 : A.Reaches (A.start, p ++ [a] ++ s) (A.start, [a]) := by
      simpa [hst] using hframe [a]
    have hmem_acc : p ++ [a] ++ s ∈ A.accepts :=
      mem_accepts_iff.mpr ⟨qa, hqa, h1.trans hreach_a⟩
    rw [hacc] at hmem_acc
    exact replicate_ne_of_b_before_a hab p s hp_ne hp_all_b hmem_acc
  -- By Pigeonhole Principle on `1, ..., k + 1`, some state repeats.
  have hex_rep : ∃ (i j : ℕ) (_ : 1 ≤ i) (_ : i < j) (hjr : j ≤ r),
      (f ⟨i, by omega⟩).state = (f ⟨j, Nat.lt_succ_of_le hjr⟩).state := by
    let g : Fin (k + 1) → Q := fun x ↦ (f ⟨x.val + 1, by omega⟩).state
    have hcard : Fintype.card Q < Fintype.card (Fin (k + 1)) := by
      simp [k]
    rcases Fintype.exists_ne_map_eq_of_card_lt g hcard with ⟨x, y, hxy, hgx⟩
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
    · exact ⟨x.val + 1, y.val + 1, Nat.succ_le_succ (Nat.zero_le _), by omega, by omega, hgx⟩
    · exact ⟨y.val + 1, x.val + 1, Nat.succ_le_succ (Nat.zero_le _), by omega, by omega,
        hgx.symm⟩
  -- Pick the smallest `i ≥ 1` that repeats.
  let P : ℕ → Prop := fun i ↦ 1 ≤ i ∧ ∃ (j : ℕ) (_ : i < j) (hjr : j ≤ r),
    ∃ (hi : i ≤ r), (f ⟨i, Nat.lt_succ_of_le hi⟩).state =
      (f ⟨j, Nat.lt_succ_of_le hjr⟩).state
  have hexP : ∃ i, P i := by
    rcases hex_rep with ⟨i, j, hi1, hij, hjr, hst⟩
    exact ⟨i, hi1, j, hij, hjr, by omega, hst⟩
  let i₀ := Nat.find hexP
  have hi₀_spec : P i₀ := Nat.find_spec hexP
  rcases hi₀_spec with ⟨hi₀_1, j₀, hij₀, hj₀_r, hi₀_r, hst_eq⟩
  -- Show `(f (i₀ - 1)).state ≠ (f (j₀ - 1)).state`.
  have hprev_ne : (f ⟨i₀ - 1, by omega⟩).state ≠ (f ⟨j₀ - 1, by omega⟩).state := by
    intro hpeq
    by_cases hi1 : i₀ = 1
    · have h0 : (f ⟨i₀ - 1, by omega⟩).state = A.start := by
        have : (⟨i₀ - 1, by omega⟩ : Fin (r + 1)) = 0 := by ext; simp [hi1]
        rw [this, hf0]
      rw [h0] at hpeq
      exact hne_start (j₀ - 1) (by omega) (by omega) hpeq.symm
    · have hmin := Nat.find_min hexP (show i₀ - 1 < i₀ by omega)
      exact hmin ⟨by omega, j₀ - 1, by omega, by omega, by omega, hpeq⟩
  -- Extract the two incoming transitions into `(f i₀).state = (f j₀).state`.
  have hs₁ : A.ConfigStep (f ⟨i₀ - 1, by omega⟩) (f ⟨i₀, Nat.lt_succ_of_le hi₀_r⟩) := by
    have h := hsteps ⟨i₀ - 1, by omega⟩
    have heq₁ : (⟨i₀ - 1, by omega⟩ : Fin r).castSucc = ⟨i₀ - 1, by omega⟩ := by ext; rfl
    have heq₂ : (⟨i₀ - 1, by omega⟩ : Fin r).succ = ⟨i₀, Nat.lt_succ_of_le hi₀_r⟩ := by
      ext; dsimp; omega
    rwa [heq₁, heq₂] at h
  have hs₂ : A.ConfigStep (f ⟨j₀ - 1, by omega⟩) (f ⟨j₀, Nat.lt_succ_of_le hj₀_r⟩) := by
    have h := hsteps ⟨j₀ - 1, by omega⟩
    have heq₁ : (⟨j₀ - 1, by omega⟩ : Fin r).castSucc = ⟨j₀ - 1, by omega⟩ := by ext; rfl
    have heq₂ : (⟨j₀ - 1, by omega⟩ : Fin r).succ = ⟨j₀, Nat.lt_succ_of_le hj₀_r⟩ := by
      ext; dsimp; omega
    rwa [heq₁, heq₂] at h
  rcases (configStep_iff.mp hs₁) with ⟨a₁, b₁, hm₁, hu₁, _, _⟩
  rcases (configStep_iff.mp hs₂) with ⟨a₂, b₂, hm₂, hu₂, _, _⟩
  rw [← hst_eq] at hm₂
  -- Every letter read in `a₁, b₁, a₂, b₂` must equal `b`.
  have hopt_eq_b : ∀ (idx : Fin (r + 1)) (o : Option V) (w₁ w₂ : List V),
      (f idx).unread = w₁ ++ o.toList ++ w₂ → ∀ x : V, o = some x → x = b := by
    intro idx o w₁ w₂ heq x hx
    subst hx
    have hmem : x ∈ List.replicate m b := by
      rw [← hinput idx, heq]
      simp
    exact List.eq_of_mem_replicate hmem
  have ha₁_b : ∀ x, a₁ = some x → x = b := fun x hx ↦
    hopt_eq_b ⟨i₀ - 1, by omega⟩ a₁ [] ((f ⟨i₀, _⟩).unread ++ b₁.toList)
      (by simpa [List.append_assoc] using hu₁) x hx
  have hb₁_b : ∀ x, b₁ = some x → x = b := fun x hx ↦
    hopt_eq_b ⟨i₀ - 1, by omega⟩ b₁ (a₁.toList ++ (f ⟨i₀, _⟩).unread) []
      (by simpa [List.append_assoc] using hu₁) x hx
  have ha₂_b : ∀ x, a₂ = some x → x = b := fun x hx ↦
    hopt_eq_b ⟨j₀ - 1, by omega⟩ a₂ [] ((f ⟨j₀, _⟩).unread ++ b₂.toList)
      (by simpa [List.append_assoc] using hu₂) x hx
  have hb₂_b : ∀ x, b₂ = some x → x = b := fun x hx ↦
    hopt_eq_b ⟨j₀ - 1, by omega⟩ b₂ (a₂.toList ++ (f ⟨j₀, _⟩).unread) []
      (by simpa [List.append_assoc] using hu₂) x hx
  have hdisj := (isReversible_iff_of_isDeterministic hrev.isDeterministic).mp hrev
    (f ⟨i₀ - 1, by omega⟩).state (f ⟨j₀ - 1, by omega⟩).state (f ⟨i₀, _⟩).state
    a₁ b₁ a₂ b₂ hm₁ hm₂ (fun h ↦ hprev_ne (Prod.mk.inj h).1)
  rcases hdisj with ⟨x, y, hx, hy, hxy⟩ | ⟨x, y, hx, hy, hxy⟩
  · exact hxy ((ha₁_b x hx).trans (ha₂_b y hy).symm)
  · exact hxy ((hb₁_b x hx).trans (hb₂_b y hy).symm)

/-- **Lemma 2** (`main.tex:204–228`):
The regular language `L_{ab} = {a^n b^m | n, m ≥ 0}` cannot be accepted by any reversible
2-head finite automaton (`R-2H`). -/
theorem langAB_not_mem_twoRevLIN {a b : V} (hab : a ≠ b) :
    langAB a b ∉ twoRevLIN V := by
  rw [mem_twoRevLIN_iff]
  rintro ⟨Q, _, A, hrev, hacc⟩
  -- `[a]` and `[b]` are in `L_{ab}` and have length 1.
  have ha_acc : [a] ∈ A.accepts := by
    rw [hacc, mem_langAB_iff]; exact ⟨1, 0, by simp⟩
  have hb_acc : [b] ∈ A.accepts := by
    rw [hacc, mem_langAB_iff]; exact ⟨0, 1, by simp⟩
  have hone : ∀ x : V, [x] ∈ A.accepts →
      (A.step A.start (some x) none).Nonempty ∨ (A.step A.start none (some x)).Nonempty := by
    intro x hx
    rcases (mem_accepts_iff.mp hx) with ⟨qf, _, hreach⟩
    rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨c, hstep, _⟩
    · simp at heq
    · rcases (step_iff.mp hstep) with ⟨o₁, o₂, hmem, hw⟩
      dsimp only at hmem hw
      cases o₁ with
      | none =>
        cases o₂ with
        | none =>
          rw [isLambdaFree_iff.mp hrev.isDeterministic.isLambdaFree] at hmem
          exact False.elim hmem
        | some y =>
          have hlen := congrArg List.length hw
          simp only [List.length_cons, List.length_nil, Option.toList_none, Option.toList_some,
            List.length_append, zero_add] at hlen
          have hc2 : c.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hc2] at hw
          simp only [Option.toList_none, Option.toList_some, List.nil_append,
            List.cons.injEq, and_true] at hw
          subst hw
          exact Or.inr ⟨c.1, hmem⟩
      | some y =>
        cases o₂ with
        | none =>
          have hlen := congrArg List.length hw
          simp only [List.length_cons, List.length_nil, Option.toList_none, Option.toList_some,
            List.length_append, add_zero] at hlen
          have hc2 : c.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hc2] at hw
          simp only [Option.toList_none, Option.toList_some, List.append_nil,
            List.cons.injEq, and_true] at hw
          subst hw
          exact Or.inl ⟨c.1, hmem⟩
        | some z =>
          have hlen := congrArg List.length hw
          simp at hlen
  rcases hone b hb_acc with hlb | hrb
  · exact not_accepts_langAB_of_left A hrev hab hacc hlb
  · rcases hone a ha_acc with hla | hra
    · -- Determinism forbids both `(some a, none)` and `(none, some b)` from `A.start`.
      have hcond := ((isDeterministic_iff A).mp hrev.isDeterministic).2.2.1
      exact (hcond A.start a none (some b) hla hrb (Or.inl (Option.some_ne_none _).symm)).2 rfl
    · -- Reduce to the left-head case via `swapHeads` and swapping `a ↔ b`.
      have hacc' : A.swapHeads.accepts = langAB b a := by
        rw [accepts_swapHeads, hacc, reverse_langAB]
      exact not_accepts_langAB_of_left A.swapHeads hrev.swapHeads hab.symm hacc' hra

/-- Every language in `2revLIN` is in `2detLIN`. -/
theorem twoRevLIN_subset_twoDetLIN : twoRevLIN V ⊆ twoDetLIN V := by
  intro L hL
  rcases mem_twoRevLIN_iff.mp hL with ⟨Q, hfin, A, hrev, rfl⟩
  exact mem_twoDetLIN_iff.mpr ⟨Q, hfin, A, hrev.isDeterministic, rfl⟩

/-- `L_{ab}` is accepted by a 2-state deterministic 2-head automaton, so `L_{ab} ∈ 2detLIN`. -/
theorem langAB_mem_twoDetLIN {a b : V} (hab : a ≠ b) : langAB a b ∈ twoDetLIN V := by
  classical
  let A : TwoHeadAutomaton V Bool :=
    { start := false
      step := fun q o₁ o₂ ↦
        if q = false ∧ o₁ = some a ∧ o₂ = none then {false}
        else if o₁ = some b ∧ o₂ = none then {true}
        else ∅
      accept := Set.univ }
  rw [mem_twoDetLIN_iff]
  refine ⟨Bool, inferInstance, A, ?_, ?_⟩
  · rw [isDeterministic_iff_labelsDisjoint, isLambdaFree_iff]
    refine ⟨fun q ↦ by simp [A], fun q q₁ q₂ x₁ y₁ x₂ y₂ h₁ h₂ hne ↦ ?_⟩
    simp only [A] at h₁ h₂
    split_ifs at h₁ with h1a h1b <;> split_ifs at h₂ with h2a h2b
    · rcases h1a with ⟨_, rfl, rfl⟩
      rcases h2a with ⟨_, rfl, rfl⟩
      simp only [Set.mem_singleton_iff] at h₁ h₂
      exact False.elim (hne (by rw [h₁, h₂]))
    · rcases h1a with ⟨_, rfl, rfl⟩
      rcases h2b with ⟨rfl, rfl⟩
      exact Or.inl ⟨a, b, rfl, rfl, hab⟩
    · exact False.elim h₂
    · rcases h1b with ⟨rfl, rfl⟩
      rcases h2a with ⟨_, rfl, rfl⟩
      exact Or.inl ⟨b, a, rfl, rfl, hab.symm⟩
    · rcases h1b with ⟨rfl, rfl⟩
      rcases h2b with ⟨rfl, rfl⟩
      simp only [Set.mem_singleton_iff] at h₁ h₂
      exact False.elim (hne (by rw [h₁, h₂]))
    · exact False.elim h₂
    · exact False.elim h₁
    · exact False.elim h₁
    · exact False.elim h₁
  · ext w
    rw [mem_accepts_iff, mem_langAB_iff]
    constructor
    · rintro ⟨qf, _, hreach⟩
      have haux : ∀ q w, A.Reaches (q, w) (qf, []) →
          (q = false → ∃ n m, w = List.replicate n a ++ List.replicate m b) ∧
          (q = true → ∃ m, w = List.replicate m b) := by
        intro q w hr
        generalize hc₁ : (q, w) = c₁ at hr
        induction hr using Relation.ReflTransGen.head_induction_on generalizing q w with
        | refl =>
          rcases Prod.mk.inj hc₁ with ⟨_, rfl⟩
          exact ⟨fun _ ↦ ⟨0, 0, rfl⟩, fun _ ↦ ⟨0, rfl⟩⟩
        | @head x y hstep _ ih =>
          cases hc₁
          rcases ih (q := y.1) (w := y.2) rfl with ⟨ihf, iht⟩
          rcases (step_iff.mp hstep) with ⟨o₁, o₂, hm, hw⟩
          dsimp only at hm hw
          simp only [A] at hm
          split_ifs at hm with h1 h2
          · rcases h1 with ⟨rfl, rfl, rfl⟩
            simp only [Set.mem_singleton_iff] at hm
            rw [hm] at ihf
            refine ⟨fun _ ↦ ?_, fun h ↦ Bool.false_ne_true h |>.elim⟩
            rcases ihf rfl with ⟨n, m, hy⟩
            exact ⟨n + 1, m, by simp [hw, hy, List.replicate_succ]⟩
          · rcases h2 with ⟨rfl, rfl⟩
            simp only [Set.mem_singleton_iff] at hm
            rw [hm] at iht
            rcases iht rfl with ⟨m, hy⟩
            refine ⟨fun _ ↦ ⟨0, m + 1, by simp [hw, hy, List.replicate_succ]⟩,
              fun _ ↦ ⟨m + 1, by simp [hw, hy, List.replicate_succ]⟩⟩
          · exact False.elim hm
      exact (haux false w hreach).1 rfl
    · rintro ⟨n, m, rfl⟩
      have htrue : ∀ m, A.Reaches (true, List.replicate m b) (true, []) := by
        intro m
        induction m with
        | zero => exact .refl
        | succ k ih =>
          have hs : A.Step (true, b :: List.replicate k b) (true, List.replicate k b) :=
            step_iff.mpr ⟨some b, none, by simp [A], by simp⟩
          exact Relation.ReflTransGen.head (by simpa [List.replicate_succ] using hs) ih
      have hfalse : ∀ n m,
          ∃ q, A.Reaches (false, List.replicate n a ++ List.replicate m b) (q, []) := by
        intro n
        induction n with
        | zero =>
          intro m
          cases m with
          | zero => exact ⟨false, .refl⟩
          | succ k =>
            have hs : A.Step (false, b :: List.replicate k b) (true, List.replicate k b) :=
              step_iff.mpr ⟨some b, none, by simp [A, hab.symm], by simp⟩
            exact ⟨true, Relation.ReflTransGen.head
              (by simpa [List.replicate_succ] using hs) (htrue k)⟩
        | succ k ih =>
          intro m
          rcases ih m with ⟨q, hq⟩
          have hs : A.Step (false, a :: (List.replicate k a ++ List.replicate m b))
              (false, List.replicate k a ++ List.replicate m b) :=
            step_iff.mpr ⟨some a, none, by simp [A], by simp⟩
          exact ⟨q, Relation.ReflTransGen.head (by simpa [List.replicate_succ] using hs) hq⟩
      rcases hfalse n m with ⟨q, hq⟩
      exact ⟨q, trivial, hq⟩

/-- **Theorem 4** (`main.tex:232–239`):
The class `2revLIN` is a proper subset of `2detLIN` over any alphabet with at least two letters. -/
theorem twoRevLIN_ssubset_twoDetLIN [Nontrivial V] :
    twoRevLIN V ⊂ twoDetLIN V := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨twoRevLIN_subset_twoDetLIN, fun heq ↦ ?_⟩
  rcases exists_pair_ne V with ⟨a, b, hab⟩
  have hmem : langAB a b ∈ twoRevLIN V := heq ▸ langAB_mem_twoDetLIN hab
  exact langAB_not_mem_twoRevLIN hab hmem

end LemmaRegNotRev

end Papers.arxiv_2507_15317
