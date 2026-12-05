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

public import Papers.arxiv_2507_15317.OneLimited

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic

/-!
# Section 4: Completely Defined Reversible 2-Head Automata

This module formalizes Section 4 of Benedek Nagy and Walaa Yasin, "On some Classes of Reversible
2-head Automata" (`arXiv:2507.15317`):

* **Proposition 1** (`\label{RC&R1}`, `main.tex:369–401`): No complete deterministic (hence no
  complete reversible) 2-head finite automaton has a simultaneous two-head transition
  `δ(q, (a, b)) ≠ ∅` (`a, b ∈ V`); every RC-2H automaton is 1-limited.
* **Theorem 8** (`main.tex:408–413`): Every connected component of a finite complete 1-limited
  reversible 2-head automaton over a finite alphabet is strongly connected
  (`complete_reversible_graphReaches_symm`), and under the standing reachability assumption its
  state graph is strongly connected (`complete_reversible_stronglyConnected`).
* **Lemma 4** (`\label{lem:CCC}`, `main.tex:416–423`): The language
  `L_{ba} = { b^n a^n, b^{n+1} a^n | n ≥ 0 }` is not accepted by any RC-2H automaton.
* **Theorem 9** (`main.tex:425–432`): Proper inclusions `2CrevLIN ⊂ 2rev1LIN` and
  `2CrevLIN ⊂ 2revLIN`.
* **Theorem 10** (`main.tex:435–440`): `2CrevLIN` is closed under complementation.
* **Theorem 11** (`main.tex:444–449`): `2detLIN`, `2revLIN`, `2rev1LIN`, and `2CrevLIN` are each
  closed under reversal.
* **Figure 1** (`main.tex:496`): `V* ∈ 2CrevLIN`.
-/

public section

namespace Papers.arxiv_2507_15317

open TwoHeadAutomaton

section CompleteAutomata

variable {V Q : Type*}

/-! ### Proposition 1 -/

private lemma exists_one_letter_step_of_isComplete {A : TwoHeadAutomaton V Q}
    (hcomp : A.IsComplete) (q : Q) (a : V) :
    (A.step q (some a) none).Nonempty ∨ (A.step q none (some a)).Nonempty := by
  rcases hcomp.exists_step q (List.cons_ne_nil a []) with ⟨q', w', hstep⟩
  rcases step_iff.mp hstep with ⟨o₁, o₂, hm, hw⟩
  dsimp only at hm hw
  cases o₁ with
  | none =>
    cases o₂ with
    | none =>
      rw [isLambdaFree_iff.mp hcomp.isDeterministic.isLambdaFree] at hm
      exact False.elim hm
    | some y =>
      have hlen := congrArg List.length hw
      simp only [List.length_cons, List.length_nil, Option.toList_none, Option.toList_some,
        List.length_append, zero_add] at hlen
      have hw' : w' = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hw'] at hw
      simp only [Option.toList_none, Option.toList_some, List.nil_append, List.cons.injEq,
        and_true] at hw
      subst hw
      exact Or.inr ⟨q', hm⟩
  | some x =>
    cases o₂ with
    | none =>
      have hlen := congrArg List.length hw
      simp only [List.length_cons, List.length_nil, Option.toList_none, Option.toList_some,
        List.length_append, add_zero] at hlen
      have hw' : w' = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hw'] at hw
      simp only [Option.toList_none, Option.toList_some, List.append_nil, List.cons.injEq,
        and_true] at hw
      subst hw
      exact Or.inl ⟨q', hm⟩
    | some y =>
      have hlen := congrArg List.length hw
      simp at hlen

/-- **Proposition 1** (`\label{RC&R1}`, `main.tex:369–401`):
Every complete deterministic 2-head automaton is 1-limited (no transition moves both heads
simultaneously). -/
theorem isOneLimited_of_isComplete {A : TwoHeadAutomaton V Q} (hcomp : A.IsComplete) :
    A.IsOneLimited := by
  rw [isOneLimited_iff_of_isLambdaFree hcomp.isDeterministic.isLambdaFree]
  intro q a b
  ext q'
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hmem
  have hcond := (isDeterministic_iff A).mp hcomp.isDeterministic
  -- On input `[a]`, completeness requires `(a, λ)` or `(λ, a)`; `(a, λ)` conflicts with `(a, b)`.
  have hright_a : (A.step q none (some a)).Nonempty := by
    rcases exists_one_letter_step_of_isComplete hcomp q a with hleft_a | hright_a
    · exfalso
      have hne : (some a : Option V) ≠ some a ∨ (some b : Option V) ≠ none :=
        Or.inr (Option.some_ne_none b)
      exact (hcond.2.2.1 q a (some a) (some b) hleft_a ⟨q', hmem⟩ hne).1 rfl
    · exact hright_a
  -- On input `[b]`, completeness requires `(b, λ)` or `(λ, b)`; both conflict with `(λ, a)` or
  -- `(a, b)`.
  rcases exists_one_letter_step_of_isComplete hcomp q b with hleft_b | hright_b
  · have hne : (none : Option V) ≠ some b ∨ (some a : Option V) ≠ none :=
      Or.inr (Option.some_ne_none a)
    exact (hcond.2.2.1 q b none (some a) hleft_b hright_a hne).2 rfl
  · have hne : (some a : Option V) ≠ none ∨ (some b : Option V) ≠ some b :=
      Or.inl (Option.some_ne_none a)
    exact (hcond.2.2.2 q b (some a) (some b) hright_b ⟨q', hmem⟩ hne).1 rfl

/-- Corollary of **Proposition 1**: no complete reversible 2-head automaton has a transition of
the form `δ(q, (a, b)) ≠ ∅` for `a, b ∈ V`. -/
theorem step_some_some_eq_empty_of_isReversibleComplete {A : TwoHeadAutomaton V Q}
    (hrc : A.IsReversibleComplete) (q : Q) (a b : V) :
    A.step q (some a) (some b) = ∅ :=
  (isOneLimited_of_isComplete hrc.isComplete).step_some_some_eq_empty q a b

/-- Corollary of **Proposition 1**: every RC-2H automaton is R1-2H. -/
theorem isReversibleOneLimited_of_isReversibleComplete {A : TwoHeadAutomaton V Q}
    (hrc : A.IsReversibleComplete) : A.IsReversibleOneLimited :=
  isReversibleOneLimited_iff.mpr ⟨hrc.isReversible, isOneLimited_of_isComplete hrc.isComplete⟩

/-! ### Theorem 8: Strong Connectivity of Complete Reversible 2-Head Automata -/

/-- Component-wise strong connectivity for **Theorem 8** (`main.tex:408–413`):
in any finite complete 1-limited reversible 2-head automaton over a finite alphabet, graph
reachability is symmetric (`p →* q` implies `q →* p`). -/
theorem complete_reversible_graphReaches_symm [Finite Q] [Finite V]
    {A : TwoHeadAutomaton V Q} (hrev : A.IsReversible) (hcomp : A.IsComplete) :
    ∀ p q : Q, A.GraphReaches p q → A.GraphReaches q p := by
  classical
  have h1 : A.IsOneLimited := isOneLimited_of_isComplete hcomp
  by_cases hV : IsEmpty V
  · intro p q hreach
    cases hreach with
    | refl => exact .refl
    | tail _ hedge =>
      rcases graphEdge_iff.mp hedge with ⟨a, b, hm⟩
      rcases h1.left_or_right hm with ⟨x, _, _⟩ | ⟨y, _, _⟩
      · exact False.elim (hV.false x)
      · exact False.elim (hV.false y)
  · rw [not_isEmpty_iff] at hV
    have : Fintype Q := Fintype.ofFinite Q
    have : Fintype V := Fintype.ofFinite V
    -- Define the finite set of labeled 1-limited transitions `E ⊆ Q × HeadDir × V × Q`.
    let IsEdge (t : Q × HeadDir × V × Q) : Prop :=
      match t.2.1 with
      | .left => t.2.2.2 ∈ A.step t.1 (some t.2.2.1) none
      | .right => t.2.2.2 ∈ A.step t.1 none (some t.2.2.1)
    let E : Finset (Q × HeadDir × V × Q) := Finset.univ.filter (fun t ↦ IsEdge t)
    let outE (q : Q) : Finset (Q × HeadDir × V × Q) := E.filter (fun t ↦ t.1 = q)
    let inE (q : Q) : Finset (Q × HeadDir × V × Q) := E.filter (fun t ↦ t.2.2.2 = q)
    -- Every state `q` has out-degree equal to `Fintype.card V`.
    have hout_card : ∀ q : Q, (outE q).card = Fintype.card V := by
      intro q
      have hex_unique : ∀ a : V, ∃! p : HeadDir × Q,
          IsEdge (q, p.1, a, p.2) := by
        intro a
        rcases exists_one_letter_step_of_isComplete hcomp q a with ⟨r, hr⟩ | ⟨r, hr⟩
        · refine ⟨(.left, r), hr, fun ⟨d, r'⟩ hr' ↦ ?_⟩
          cases d with
          | left =>
            have hrr := ((isDeterministic_iff A).mp hrev.isDeterministic).2.1
              q (some a) none (Or.inl (Option.some_ne_none _)) hr' hr
            dsimp only at hrr
            rw [hrr]
          | right =>
            have hcond := ((isDeterministic_iff A).mp hrev.isDeterministic).2.2.1
            exact False.elim ((hcond q a none (some a) ⟨r, hr⟩ ⟨r', hr'⟩
              (Or.inr (Option.some_ne_none _))).2 rfl)
        · refine ⟨(.right, r), hr, fun ⟨d, r'⟩ hr' ↦ ?_⟩
          cases d with
          | left =>
            have hcond := ((isDeterministic_iff A).mp hrev.isDeterministic).2.2.1
            exact False.elim ((hcond q a none (some a) ⟨r', hr'⟩ ⟨r, hr⟩
              (Or.inr (Option.some_ne_none _))).2 rfl)
          | right =>
            have hrr := ((isDeterministic_iff A).mp hrev.isDeterministic).2.1
              q none (some a) (Or.inr (Option.some_ne_none _)) hr' hr
            dsimp only at hrr
            rw [hrr]
      have hbij : (outE q).card = (Finset.univ : Finset V).card := by
        refine Finset.card_bij (fun t _ ↦ t.2.2.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro t₁ ht₁ t₂ ht₂ ha
          rcases Finset.mem_filter.mp ht₁ with ⟨ht₁E, hq₁⟩
          rcases Finset.mem_filter.mp ht₂ with ⟨ht₂E, hq₂⟩
          have he₁ : IsEdge t₁ := (Finset.mem_filter.mp ht₁E).2
          have he₂ : IsEdge t₂ := (Finset.mem_filter.mp ht₂E).2
          rcases t₁ with ⟨s₁, d₁, a₁, r₁⟩
          rcases t₂ with ⟨s₂, d₂, a₂, r₂⟩
          dsimp only at hq₁ hq₂ ha
          subst hq₁ hq₂ ha
          rcases hex_unique a₁ with ⟨⟨d₀, r₀⟩, _, huniq⟩
          have h1' := huniq (d₁, r₁) he₁
          have h2' := huniq (d₂, r₂) he₂
          have hpair := h1'.trans h2'.symm
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          rfl
        · intro a _
          rcases hex_unique a with ⟨⟨d, r⟩, hdr, _⟩
          refine ⟨(q, d, a, r), ?_, rfl⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdr⟩, rfl⟩
      simpa using hbij
    -- Every state `q` has in-degree at most `Fintype.card V`.
    have hin_card_le : ∀ q : Q, (inE q).card ≤ Fintype.card V := by
      intro q
      have hinj : Set.InjOn (fun t : Q × HeadDir × V × Q ↦ t.2.2.1) (inE q : Set _) := by
        intro t₁ ht₁ t₂ ht₂ ha
        rcases Finset.mem_filter.mp ht₁ with ⟨ht₁E, hq₁⟩
        rcases Finset.mem_filter.mp ht₂ with ⟨ht₂E, hq₂⟩
        have he₁ : IsEdge t₁ := (Finset.mem_filter.mp ht₁E).2
        have he₂ : IsEdge t₂ := (Finset.mem_filter.mp ht₂E).2
        rcases t₁ with ⟨s₁, d₁, a₁, r₁⟩
        rcases t₂ with ⟨s₂, d₂, a₂, r₂⟩
        dsimp only at hq₁ hq₂ ha
        subst r₁ r₂ a₂
        cases d₁ <;> cases d₂
        · by_contra hne
          have hs : s₁ ≠ s₂ := fun h ↦ hne (by rw [h])
          have hdisj := (isBackwardDeterministic_iff_labelsDisjoint A).mp
            hrev.isBackwardDeterministic s₁ s₂ q (some a₁) none (some a₁) none he₁ he₂
            (fun h ↦ hs (Prod.mk.inj h).1)
          exact not_labelsDisjoint_self (some a₁) none hdisj
        · have hdisj := (isBackwardDeterministic_iff_labelsDisjoint A).mp
            hrev.isBackwardDeterministic s₁ s₂ q (some a₁) none none (some a₁) he₁ he₂ (by simp)
          rcases labelsDisjoint_iff.mp hdisj with ⟨_, _, _, hy, _⟩ | ⟨_, _, hx, _, _⟩
          · cases hy
          · cases hx
        · have hdisj := (isBackwardDeterministic_iff_labelsDisjoint A).mp
            hrev.isBackwardDeterministic s₂ s₁ q (some a₁) none none (some a₁) he₂ he₁ (by simp)
          rcases labelsDisjoint_iff.mp hdisj with ⟨_, _, _, hy, _⟩ | ⟨_, _, hx, _, _⟩
          · cases hy
          · cases hx
        · by_contra hne
          have hs : s₁ ≠ s₂ := fun h ↦ hne (by rw [h])
          have hdisj := (isBackwardDeterministic_iff_labelsDisjoint A).mp
            hrev.isBackwardDeterministic s₁ s₂ q none (some a₁) none (some a₁) he₁ he₂
            (fun h ↦ hs (Prod.mk.inj h).1)
          exact not_labelsDisjoint_self none (some a₁) hdisj
      have hle := Finset.card_le_card_of_injOn (fun t : Q × HeadDir × V × Q ↦ t.2.2.1)
        (fun _ _ ↦ Finset.mem_univ _) hinj
      simpa using hle
    -- Total out-degree equals total in-degree, forcing `in-degree = Fintype.card V` everywhere!
    have hsum_out : ∑ q : Q, (outE q).card = E.card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := fun t : Q × HeadDir × V × Q ↦ t.1)
        (s := E) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      exact h.symm
    have hsum_in : ∑ q : Q, (inE q).card = E.card := by
      have h := Finset.card_eq_sum_card_fiberwise (f := fun t : Q × HeadDir × V × Q ↦ t.2.2.2)
        (s := E) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      exact h.symm
    have hin_card : ∀ q : Q, (inE q).card = Fintype.card V := by
      have hsum_eq : ∑ q ∈ (Finset.univ : Finset Q), (inE q).card =
          ∑ q ∈ (Finset.univ : Finset Q), Fintype.card V := by
        rw [hsum_in, ← hsum_out]
        exact Finset.sum_congr rfl (fun q _ ↦ hout_card q)
      have hall := (Finset.sum_eq_sum_iff_of_le (fun q _ ↦ hin_card_le q)).mp hsum_eq
      exact fun q ↦ hall q (Finset.mem_univ q)
    -- Now prove symmetry: for any `q`, `R = { r | q →* r }` is closed under outgoing edges,
    -- hence by degree balance also closed under incoming edges!
    intro p q hpq
    let R : Finset Q := Finset.univ.filter (fun r ↦ A.GraphReaches q r)
    let EoutR := E.filter (fun t ↦ t.1 ∈ R)
    let EinR := E.filter (fun t ↦ t.2.2.2 ∈ R)
    have hsub : EoutR ⊆ EinR := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htE, ht1R⟩
      have hqr : A.GraphReaches q t.1 := (Finset.mem_filter.mp ht1R).2
      have hte : IsEdge t := (Finset.mem_filter.mp htE).2
      have hedge : A.GraphEdge t.1 t.2.2.2 := by
        rcases t with ⟨s, d, a, r⟩
        cases d with
        | left => exact graphEdge_iff.mpr ⟨some a, none, hte⟩
        | right => exact graphEdge_iff.mpr ⟨none, some a, hte⟩
      exact Finset.mem_filter.mpr
        ⟨htE, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqr.tail hedge⟩⟩
    have hcard_outR : EoutR.card = R.card * Fintype.card V := by
      have h := Finset.card_eq_sum_card_fiberwise (f := fun t : Q × HeadDir × V × Q ↦ t.1)
        (s := EoutR) (t := R) (fun t ht ↦ (Finset.mem_filter.mp ht).2)
      rw [h]
      have hcong : ∑ r ∈ R, (EoutR.filter (fun t ↦ t.1 = r)).card =
          ∑ r ∈ R, Fintype.card V := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have heq : EoutR.filter (fun t ↦ t.1 = r) = outE r := by
          ext t
          simp only [EoutR, outE, Finset.mem_filter]
          exact ⟨fun ⟨⟨hE, _⟩, he⟩ ↦ ⟨hE, he⟩, fun ⟨hE, he⟩ ↦ ⟨⟨hE, he ▸ hr⟩, he⟩⟩
        rw [heq, hout_card r]
      rw [hcong, Finset.sum_const, Nat.nsmul_eq_mul]
    have hcard_inR : EinR.card = R.card * Fintype.card V := by
      have h := Finset.card_eq_sum_card_fiberwise (f := fun t : Q × HeadDir × V × Q ↦ t.2.2.2)
        (s := EinR) (t := R) (fun t ht ↦ (Finset.mem_filter.mp ht).2)
      rw [h]
      have hcong : ∑ r ∈ R, (EinR.filter (fun t ↦ t.2.2.2 = r)).card =
          ∑ r ∈ R, Fintype.card V := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have heq : EinR.filter (fun t ↦ t.2.2.2 = r) = inE r := by
          ext t
          simp only [EinR, inE, Finset.mem_filter]
          exact ⟨fun ⟨⟨hE, _⟩, he⟩ ↦ ⟨hE, he⟩, fun ⟨hE, he⟩ ↦ ⟨⟨hE, he ▸ hr⟩, he⟩⟩
        rw [heq, hin_card r]
      rw [hcong, Finset.sum_const, Nat.nsmul_eq_mul]
    have hEq : EoutR = EinR :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_outR, hcard_inR])
    have hback_closed : ∀ x y : Q, A.GraphEdge x y → y ∈ R → x ∈ R := by
      intro x y hxy hyR
      rcases graphEdge_iff.mp hxy with ⟨a, b, hm⟩
      rcases h1.left_or_right hm with ⟨u, rfl, rfl⟩ | ⟨v, rfl, rfl⟩
      · have ht : (x, HeadDir.left, u, y) ∈ EinR :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, hyR⟩
        rw [← hEq] at ht
        exact (Finset.mem_filter.mp ht).2
      · have ht : (x, HeadDir.right, v, y) ∈ EinR :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, hyR⟩
        rw [← hEq] at ht
        exact (Finset.mem_filter.mp ht).2
    have hqR : q ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩
    have hpR : p ∈ R := by
      induction hpq using Relation.ReflTransGen.head_induction_on with
      | refl => exact hqR
      | head hedge _ ih => exact hback_closed _ _ hedge ih
    exact (Finset.mem_filter.mp hpR).2

/-- **Theorem 8** (`main.tex:408–413`):
Let `A` be a finite complete 1-limited reversible 2-head automaton over a finite alphabet
satisfying the standing reachability assumption (`AllStatesReachable`). Then the transition graph
of `A` is strongly connected: for every pair of states `p, q ∈ Q`, there is an input word `w`
such that `(p, w) ⇒* (q, λ)`. -/
theorem complete_reversible_stronglyConnected [Finite Q] [Finite V]
    {A : TwoHeadAutomaton V Q} (hrev : A.IsReversible) (hcomp : A.IsComplete)
    (hreach : A.AllStatesReachable) (p q : Q) :
    ∃ w : List V, A.Reaches (p, w) (q, []) := by
  have hp : A.GraphReaches A.start p :=
    reachable_iff_graphReaches.mp (allStatesReachable_iff.mp hreach p)
  have hq : A.GraphReaches A.start q :=
    reachable_iff_graphReaches.mp (allStatesReachable_iff.mp hreach q)
  have hp0 : A.GraphReaches p A.start :=
    complete_reversible_graphReaches_symm hrev hcomp A.start p hp
  exact GraphReaches.exists_word_reaches (hp0.trans hq)

/-! ### Lemma 4 and Theorem 9 (`2CrevLIN ⊂ 2rev1LIN ⊂ 2revLIN`) -/

private lemma not_mem_langBA_of_head_a {a b : V} (hab : a ≠ b) (w : List V) :
    a :: w ∉ langBA a b := by
  rw [mem_langBA_iff]
  rintro ⟨n, h | h⟩
  · cases n with
    | zero => simp at h
    | succ k =>
      rw [List.replicate_succ] at h
      simp only [List.cons_append, List.cons.injEq] at h
      exact hab h.1
  · rw [List.replicate_succ] at h
    simp only [List.cons_append, List.cons.injEq] at h
    exact hab h.1

private lemma not_mem_langBA_of_append_b_nonempty {a b : V} (hab : a ≠ b) {w : List V}
    (hw : w ≠ []) : w ++ [b] ∉ langBA a b := by
  rw [mem_langBA_iff]
  rintro ⟨n, h | h⟩
  · cases n with
    | zero => simp at h
    | succ k =>
      have hrev := congrArg List.reverse h
      rw [List.reverse_append, List.reverse_append, List.reverse_replicate,
        List.reverse_replicate, List.replicate_succ] at hrev
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.cons.injEq] at hrev
      exact hab hrev.1.symm
  · cases n with
    | zero =>
      simp only [Nat.zero_add, List.replicate_one, List.replicate_zero, List.append_nil] at h
      have hlen := congrArg List.length h
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      exact hw (List.eq_nil_of_length_eq_zero (by omega))
    | succ k =>
      have hrev := congrArg List.reverse h
      rw [List.reverse_append, List.reverse_append, List.reverse_replicate,
        List.reverse_replicate, List.replicate_succ] at hrev
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.cons.injEq] at hrev
      exact hab hrev.1.symm

/-- **Lemma 4** (`\label{lem:CCC}`, `main.tex:416–423`):
The language `L_{ba} = { b^n a^n, b^{n+1} a^n | n ≥ 0 }` cannot be accepted by any complete
reversible 2-head finite automaton (`RC-2H`) over a finite alphabet. -/
theorem langBA_not_mem_twoCrevLIN [Finite V] {a b : V} (hab : a ≠ b) :
    langBA a b ∉ twoCrevLIN V := by
  rw [mem_twoCrevLIN_iff]
  rintro ⟨Q, _, A, hrc, hacc⟩
  have hrev := hrc.isReversible
  have hcomp := hrc.isComplete
  -- Since `[] = b^0 a^0 ∈ L_{ba}`, `A.start ∈ A.accept`.
  have hstart_acc : A.start ∈ A.accept := by
    have hnil : [] ∈ A.accepts := by
      rw [hacc, mem_langBA_iff]
      exact ⟨0, Or.inl rfl⟩
    rcases mem_accepts_iff.mp hnil with ⟨q, hq, hreach⟩
    rcases hrev.isDeterministic.isLambdaFree.reaches_nil_iff.mp hreach with ⟨rfl, _⟩
    exact hq
  -- At `A.start`, completeness on `[a]` forces either head 1 or head 2 to read at `A.start`.
  rcases exists_one_letter_step_of_isComplete hcomp A.start a with ⟨p, hp⟩ | ⟨p_a, hp_a⟩
  · -- Case 1: Head 1 reads `a` from `A.start` to `p`. By strong connectivity, `p →* A.start`,
    -- yielding an accepted word starting with `a`, contradicting `L_{ba}`.
    have hgr : A.GraphReaches A.start p :=
      Relation.ReflTransGen.single (graphEdge_iff.mpr ⟨some a, none, hp⟩)
    have hback : A.GraphReaches p A.start :=
      complete_reversible_graphReaches_symm hrev hcomp A.start p hgr
    rcases hback.exists_word_reaches with ⟨w, hw⟩
    have hstep : A.Step (A.start, a :: w) (p, w) :=
      step_iff.mpr ⟨some a, none, hp, by simp⟩
    have hmem : a :: w ∈ langBA a b := by
      rw [← hacc]
      exact mem_accepts_iff.mpr ⟨A.start, hstart_acc, Relation.ReflTransGen.head hstep hw⟩
    exact not_mem_langBA_of_head_a hab w hmem
  · -- Case 2: Head 2 reads at `A.start`, so it must also read `b` to some `p`.
    rcases exists_one_letter_step_of_isComplete hcomp A.start b with ⟨q_b, hq_b⟩ | ⟨p, hp⟩
    · have hcond := ((isDeterministic_iff A).mp hrev.isDeterministic).2.2.1
      exact (hcond A.start b none (some a) ⟨q_b, hq_b⟩ ⟨p_a, hp_a⟩
        (Or.inr (Option.some_ne_none _))).2 rfl
    · -- From `p`, take one transition to some `r` (completeness on `[a]`),
      -- then return `r →* A.start` to get a nonempty word `w` with `(p, w) ⇒* (A.start, [])`,
      -- giving `w ++ [b] ∈ L_{ba}`!
      have hstep_p : ∃ (x : V) (r : Q), A.Step (p, [x]) (r, []) ∧ A.GraphEdge p r := by
        rcases exists_one_letter_step_of_isComplete hcomp p a with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨a, r, step_iff.mpr ⟨some a, none, hr, by simp⟩,
            graphEdge_iff.mpr ⟨some a, none, hr⟩⟩
        · exact ⟨a, r, step_iff.mpr ⟨none, some a, hr, by simp⟩,
            graphEdge_iff.mpr ⟨none, some a, hr⟩⟩
      rcases hstep_p with ⟨x, r, hpr_step, hpr_edge⟩
      have h0p : A.GraphReaches A.start p :=
        Relation.ReflTransGen.single (graphEdge_iff.mpr ⟨none, some b, hp⟩)
      have h0r : A.GraphReaches A.start r := h0p.tail hpr_edge
      have hr0 : A.GraphReaches r A.start :=
        complete_reversible_graphReaches_symm hrev hcomp A.start r h0r
      rcases hr0.exists_word_reaches with ⟨w₀, hw₀⟩
      rcases hpr_step.frame_middle (m := w₀) with ⟨u, v, hu_eq, hstep_frame⟩
      have huv_ne : u ++ w₀ ++ v ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hu_eq
        have hlen2 := congrArg List.length hnil
        simp only [List.length_cons, List.length_nil, List.length_append, add_zero] at hlen hlen2
        omega
      have hp0_reach : A.Reaches (p, u ++ w₀ ++ v) (A.start, []) :=
        Relation.ReflTransGen.head hstep_frame hw₀
      have hstart_step : A.Step (A.start, (u ++ w₀ ++ v) ++ [b]) (p, u ++ w₀ ++ v) :=
        step_iff.mpr ⟨none, some b, hp, by simp⟩
      have hmem : (u ++ w₀ ++ v) ++ [b] ∈ langBA a b := by
        rw [← hacc]
        exact mem_accepts_iff.mpr
          ⟨A.start, hstart_acc, Relation.ReflTransGen.head hstart_step hp0_reach⟩
      exact not_mem_langBA_of_append_b_nonempty hab huv_ne hmem

/-- Every language in `2CrevLIN` is in `2rev1LIN` (by Proposition 1). -/
theorem twoCrevLIN_subset_twoRev1LIN : twoCrevLIN V ⊆ twoRev1LIN V := by
  intro L hL
  rcases mem_twoCrevLIN_iff.mp hL with ⟨Q, hfin, A, hrc, rfl⟩
  exact mem_twoRev1LIN_iff.mpr
    ⟨Q, hfin, A, isReversibleOneLimited_of_isReversibleComplete hrc, rfl⟩

/-- Every language in `2CrevLIN` is in `2revLIN`. -/
theorem twoCrevLIN_subset_twoRevLIN : twoCrevLIN V ⊆ twoRevLIN V := by
  intro L hL
  rcases mem_twoCrevLIN_iff.mp hL with ⟨Q, hfin, A, hrc, rfl⟩
  exact mem_twoRevLIN_iff.mpr ⟨Q, hfin, A, hrc.isReversible, rfl⟩

/-- `L_{ba}` is accepted by the 2-state R1-2H automaton from `main.tex:431`:
`δ(q₀, (b, λ)) = {q₁}`, `δ(q₁, (λ, a)) = {q₀}`, `F = {q₀, q₁}`. -/
theorem langBA_mem_twoRev1LIN {a b : V} : langBA a b ∈ twoRev1LIN V := by
  classical
  let A : TwoHeadAutomaton V Bool :=
    { start := false
      step := fun q o₁ o₂ ↦
        if q = false ∧ o₁ = some b ∧ o₂ = none then {true}
        else if q = true ∧ o₁ = none ∧ o₂ = some a then {false}
        else ∅
      accept := Set.univ }
  have hmem_step : ∀ q o₁ o₂ q', q' ∈ A.step q o₁ o₂ →
      (q = false ∧ o₁ = some b ∧ o₂ = none ∧ q' = true) ∨
      (q = true ∧ o₁ = none ∧ o₂ = some a ∧ q' = false) := by
    intro q o₁ o₂ q' h
    simp only [A] at h
    split_ifs at h with h1 h2
    · exact Or.inl ⟨h1.1, h1.2.1, h1.2.2, h⟩
    · exact Or.inr ⟨h2.1, h2.2.1, h2.2.2, h⟩
    · exact False.elim h
  have h1 : A.IsOneLimited := by
    rw [isOneLimited_iff]
    intro q o₁ o₂ ⟨q', hm⟩
    rcases hmem_step q o₁ o₂ q' hm with ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ <;> simp
  have hrev : A.IsReversible := by
    rw [isReversible_of_isOneLimited_iff h1]
    refine ⟨fun q ↦ if q = false then (some .right, some .left) else (some .left, some .right),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q q' x hm
      rcases hmem_step q (some x) none q' hm with ⟨rfl, _, _, rfl⟩ | ⟨_, h0, _, _⟩
      · simp
      · cases h0
    · intro q q' y hm
      rcases hmem_step q none (some y) q' hm with ⟨_, h0, _, _⟩ | ⟨rfl, _, _, rfl⟩
      · cases h0
      · simp
    · intro q _ x q₁ h₁ q₂ h₂
      rcases hmem_step q (some x) none q₁ h₁ with ⟨_, _, _, rfl⟩ | ⟨_, h0, _, _⟩
      · rcases hmem_step q (some x) none q₂ h₂ with ⟨_, _, _, rfl⟩ | ⟨_, h0, _, _⟩
        · rfl
        · cases h0
      · cases h0
    · intro q _ y q₁ h₁ q₂ h₂
      rcases hmem_step q none (some y) q₁ h₁ with ⟨_, h0, _, _⟩ | ⟨_, _, _, rfl⟩
      · cases h0
      · rcases hmem_step q none (some y) q₂ h₂ with ⟨_, h0, _, _⟩ | ⟨_, _, _, rfl⟩
        · cases h0
        · rfl
    · intro q _ x p₁ h₁ p₂ h₂
      rcases hmem_step p₁ (some x) none q h₁ with ⟨rfl, _, _, _⟩ | ⟨_, h0, _, _⟩
      · rcases hmem_step p₂ (some x) none q h₂ with ⟨rfl, _, _, _⟩ | ⟨_, h0, _, _⟩
        · rfl
        · cases h0
      · cases h0
    · intro q _ y p₁ h₁ p₂ h₂
      rcases hmem_step p₁ none (some y) q h₁ with ⟨_, h0, _, _⟩ | ⟨rfl, _, _, _⟩
      · cases h0
      · rcases hmem_step p₂ none (some y) q h₂ with ⟨_, h0, _, _⟩ | ⟨rfl, _, _, _⟩
        · cases h0
        · rfl
  rw [mem_twoRev1LIN_iff]
  refine ⟨Bool, inferInstance, A, isReversibleOneLimited_iff.mpr ⟨hrev, h1⟩, ?_⟩
  ext w
  rw [mem_accepts_iff, mem_langBA_iff]
  constructor
  · rintro ⟨qf, _, hreach⟩
    have haux : ∀ q w, A.Reaches (q, w) (qf, []) →
        (q = false → ∃ n, w = List.replicate n b ++ List.replicate n a ∨
          w = List.replicate (n + 1) b ++ List.replicate n a) ∧
        (q = true → ∃ n, w = List.replicate n b ++ List.replicate n a ∨
          w = List.replicate n b ++ List.replicate (n + 1) a) := by
      intro q w hr
      generalize hc₁ : (q, w) = c₁ at hr
      induction hr using Relation.ReflTransGen.head_induction_on generalizing q w with
      | refl =>
        rcases Prod.mk.inj hc₁ with ⟨_, rfl⟩
        exact ⟨fun _ ↦ ⟨0, Or.inl rfl⟩, fun _ ↦ ⟨0, Or.inl rfl⟩⟩
      | @head u v hstep _ ih =>
        cases hc₁
        rcases ih (q := v.1) (w := v.2) rfl with ⟨ihf, iht⟩
        rcases step_iff.mp hstep with ⟨o₁, o₂, hm, hw⟩
        dsimp only at hm hw
        rcases hmem_step q o₁ o₂ v.1 hm with ⟨rfl, rfl, rfl, hv⟩ | ⟨rfl, rfl, rfl, hv⟩
        · refine ⟨fun _ ↦ ?_, fun h ↦ Bool.false_ne_true h |>.elim⟩
          rcases iht hv with ⟨n, hy | hy⟩
          · exact ⟨n, Or.inr (by simp [hw, hy, List.replicate_succ])⟩
          · exact ⟨n + 1, Or.inl (by simp [hw, hy, List.replicate_succ])⟩
        · refine ⟨fun h ↦ Bool.false_ne_true h.symm |>.elim, fun _ ↦ ?_⟩
          rcases ihf hv with ⟨n, hy | hy⟩
          · exact ⟨n, Or.inr (by simp [hw, hy, List.replicate_succ', List.append_assoc])⟩
          · exact ⟨n + 1, Or.inl (by simp [hw, hy, List.replicate_succ', List.append_assoc])⟩
    exact (haux false w hreach).1 rfl
  · rintro ⟨n, rfl | rfl⟩
    · suffices h : A.Reaches (false, List.replicate n b ++ List.replicate n a) (false, []) from
        ⟨false, trivial, h⟩
      induction n with
      | zero => exact .refl
      | succ k ih =>
        have hs1 : A.Step (false, b :: (List.replicate k b ++ List.replicate (k + 1) a))
            (true, List.replicate k b ++ List.replicate (k + 1) a) :=
          step_iff.mpr ⟨some b, none, by simp [A], by simp⟩
        have hs2 : A.Step (true, (List.replicate k b ++ List.replicate k a) ++ [a])
            (false, List.replicate k b ++ List.replicate k a) :=
          step_iff.mpr ⟨none, some a, by simp [A], by simp⟩
        have hstep1 : A.Step (false, List.replicate (k + 1) b ++ List.replicate (k + 1) a)
            (true, List.replicate k b ++ List.replicate (k + 1) a) := by
          simpa [List.replicate_succ] using hs1
        have hstep2 : A.Step (true, List.replicate k b ++ List.replicate (k + 1) a)
            (false, List.replicate k b ++ List.replicate k a) := by
          simpa [List.replicate_succ', List.append_assoc] using hs2
        exact Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.head hstep2 ih)
    · suffices h : A.Reaches (false, List.replicate (n + 1) b ++ List.replicate n a) (true, []) from
        ⟨true, trivial, h⟩
      induction n with
      | zero =>
        exact Relation.ReflTransGen.single
          (step_iff.mpr ⟨some b, none, by simp [A], by simp⟩)
      | succ k ih =>
        have hs1 : A.Step (false, List.replicate (k + 2) b ++ List.replicate (k + 1) a)
            (true, List.replicate (k + 1) b ++ List.replicate (k + 1) a) := by
          refine step_iff.mpr ⟨some b, none, by simp [A], ?_⟩
          simp [List.replicate_succ]
        have hs2 : A.Step (true, List.replicate (k + 1) b ++ List.replicate (k + 1) a)
            (false, List.replicate (k + 1) b ++ List.replicate k a) := by
          refine step_iff.mpr ⟨none, some a, by simp [A], ?_⟩
          simp [List.replicate_succ', List.append_assoc]
        exact Relation.ReflTransGen.head hs1 (Relation.ReflTransGen.head hs2 ih)

/-- **Theorem 9 (Part 1)** (`main.tex:425–432`):
`2CrevLIN` is a proper subclass of `2rev1LIN` over any finite alphabet with at least two
letters. -/
theorem twoCrevLIN_ssubset_twoRev1LIN [Finite V] [Nontrivial V] :
    twoCrevLIN V ⊂ twoRev1LIN V := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨twoCrevLIN_subset_twoRev1LIN, fun heq ↦ ?_⟩
  rcases exists_pair_ne V with ⟨a, b, hab⟩
  have hmem : langBA a b ∈ twoCrevLIN V := heq ▸ langBA_mem_twoRev1LIN
  exact langBA_not_mem_twoCrevLIN hab hmem

/-- **Theorem 9 (Part 2)** (`main.tex:425–432`):
`2CrevLIN` is a proper subset of `2revLIN` over any finite alphabet with at least two letters. -/
theorem twoCrevLIN_ssubset_twoRevLIN [Finite V] [Nontrivial V] :
    twoCrevLIN V ⊂ twoRevLIN V :=
  by
    refine Set.ssubset_iff_subset_ne.mpr ⟨twoCrevLIN_subset_twoRevLIN, fun heq ↦ ?_⟩
    rcases exists_pair_ne V with ⟨a, b, hab⟩
    have hmem : langBA a b ∈ twoCrevLIN V :=
      heq ▸ (by
        rcases mem_twoRev1LIN_iff.mp (langBA_mem_twoRev1LIN (a := a) (b := b)) with
          ⟨Q, hfin, A, h1rev, hacc⟩
        exact mem_twoRevLIN_iff.mpr ⟨Q, hfin, A, h1rev.isReversible, hacc⟩)
    exact langBA_not_mem_twoCrevLIN hab hmem

/-! ### Theorem 10: Closure of `2CrevLIN` under Complementation -/

private lemma exists_reaches_empty_of_isComplete {A : TwoHeadAutomaton V Q}
    (hcomp : A.IsComplete) (q : Q) (w : List V) :
    ∃ qf : Q, A.Reaches (q, w) (qf, []) := by
  suffices h : ∀ n : ℕ, ∀ (q : Q) (w : List V), w.length ≤ n →
      ∃ qf : Q, A.Reaches (q, w) (qf, []) from h w.length q w le_rfl
  intro n
  induction n with
  | zero =>
    intro q w hlen
    have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hw
    exact ⟨q, .refl⟩
  | succ m ih =>
    intro q w hlen
    by_cases hw : w = []
    · subst hw; exact ⟨q, .refl⟩
    · rcases hcomp.exists_step q hw with ⟨q', w', hstep⟩
      have hlt := hcomp.isDeterministic.step_length_lt hstep
      rcases ih q' w' (by omega) with ⟨qf, hqf⟩
      exact ⟨qf, Relation.ReflTransGen.head hstep hqf⟩

/-- For any complete deterministic 2-head automaton `A`, `A.compl` accepts the exact complement
`(A.accepts)ᶜ`. -/
theorem accepts_compl_of_isComplete {A : TwoHeadAutomaton V Q} (hcomp : A.IsComplete) :
    A.compl.accepts = (A.accepts)ᶜ := by
  have hstep_eq : A.compl.Step = A.Step := by
    funext c₁ c₂
    exact propext (by simp [step_iff])
  have hreach_eq : A.compl.Reaches = A.Reaches :=
    congrArg Relation.ReflTransGen hstep_eq
  ext w
  change w ∈ A.compl.accepts ↔ ¬ w ∈ A.accepts
  rw [mem_accepts_iff, mem_accepts_iff, compl_start, compl_accept, hreach_eq]
  rcases exists_reaches_empty_of_isComplete hcomp A.start w with ⟨qf, hqf⟩
  constructor
  · rintro ⟨q, hq, hr⟩ ⟨q', hq', hr'⟩
    have heq := hcomp.isDeterministic.reaches_empty_unique hr hr'
    exact hq (heq ▸ hq')
  · intro hnot
    exact ⟨qf, fun hacc ↦ hnot ⟨qf, hacc, hqf⟩, hqf⟩

/-- **Theorem 10** (`main.tex:435–440`):
The class `2CrevLIN` is closed under complementation. -/
theorem twoCrevLIN_closed_compl {L : Language V} (hL : L ∈ twoCrevLIN V) :
    Lᶜ ∈ twoCrevLIN V := by
  rcases mem_twoCrevLIN_iff.mp hL with ⟨Q, hfin, A, hrc, rfl⟩
  have hcs_eq : A.compl.ConfigStep = A.ConfigStep := by
    funext c₁ c₂
    exact propext (by simp [configStep_iff])
  have hdet' : A.compl.IsDeterministic := by
    rw [isDeterministic_iff_configStep, hcs_eq]
    exact isDeterministic_iff_configStep.mp hrc.isReversible.isDeterministic
  have hbwd' : A.compl.IsBackwardDeterministic := by
    rw [isBackwardDeterministic_iff_configStep, hcs_eq]
    exact isBackwardDeterministic_iff_configStep.mp hrc.isReversible.isBackwardDeterministic
  have hcomp' : A.compl.IsComplete := by
    rw [isComplete_iff, hcs_eq]
    exact ⟨hdet', fun c hw ↦ hrc.isComplete.exists_configStep c hw⟩
  exact mem_twoCrevLIN_iff.mpr
    ⟨Q, hfin, A.compl, isReversibleComplete_iff.mpr ⟨isReversible_iff.mpr ⟨hdet', hbwd'⟩, hcomp'⟩,
      accepts_compl_of_isComplete hrc.isComplete⟩

/-! ### Theorem 11: Closure of `2detLIN`, `2revLIN`, `2rev1LIN`, `2CrevLIN` under Reversal -/

/-- **Theorem 11 (Part 1)** (`main.tex:444–449`): `2detLIN` is closed under reversal. -/
theorem twoDetLIN_closed_reverse {L : Language V} (hL : L ∈ twoDetLIN V) :
    L.reverse ∈ twoDetLIN V := by
  rcases mem_twoDetLIN_iff.mp hL with ⟨Q, hfin, A, hdet, rfl⟩
  exact mem_twoDetLIN_iff.mpr ⟨Q, hfin, A.swapHeads, hdet.swapHeads, accepts_swapHeads A⟩

/-- **Theorem 11 (Part 2)** (`main.tex:444–449`): `2revLIN` is closed under reversal. -/
theorem twoRevLIN_closed_reverse {L : Language V} (hL : L ∈ twoRevLIN V) :
    L.reverse ∈ twoRevLIN V := by
  rcases mem_twoRevLIN_iff.mp hL with ⟨Q, hfin, A, hrev, rfl⟩
  exact mem_twoRevLIN_iff.mpr ⟨Q, hfin, A.swapHeads, hrev.swapHeads, accepts_swapHeads A⟩

/-- **Theorem 11 (Part 3)** (`main.tex:444–449`): `2rev1LIN` is closed under reversal. -/
theorem twoRev1LIN_closed_reverse {L : Language V} (hL : L ∈ twoRev1LIN V) :
    L.reverse ∈ twoRev1LIN V := by
  rcases mem_twoRev1LIN_iff.mp hL with ⟨Q, hfin, A, h1rev, rfl⟩
  exact mem_twoRev1LIN_iff.mpr ⟨Q, hfin, A.swapHeads, h1rev.swapHeads, accepts_swapHeads A⟩

/-- **Theorem 11 (Part 4)** (`main.tex:444–449`): `2CrevLIN` is closed under reversal. -/
theorem twoCrevLIN_closed_reverse {L : Language V} (hL : L ∈ twoCrevLIN V) :
    L.reverse ∈ twoCrevLIN V := by
  rcases mem_twoCrevLIN_iff.mp hL with ⟨Q, hfin, A, hrc, rfl⟩
  exact mem_twoCrevLIN_iff.mpr ⟨Q, hfin, A.swapHeads, hrc.swapHeads, accepts_swapHeads A⟩

/-! ### Example from Figure 1 (`main.tex:496`): `V* ∈ 2CrevLIN` -/

/-- The universal language `V* = ⊤` belongs to `2CrevLIN` (Figure 1, `main.tex:496`). -/
theorem univ_mem_twoCrevLIN : (⊤ : Language V) ∈ twoCrevLIN V := by
  let A : TwoHeadAutomaton V Unit :=
    { start := ()
      step := fun _ a b ↦
        match a, b with
        | some _, none => {()}
        | _, _ => ∅
      accept := {()} }
  have hdet : A.IsDeterministic := by
    rw [isDeterministic_iff_labelsDisjoint, isLambdaFree_iff]
    refine ⟨fun _ ↦ rfl, fun _ q₁ q₂ a b c d h₁ h₂ hne ↦ ?_⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp only [A, Set.mem_empty_iff_false, Set.mem_singleton_iff] at h₁ h₂
    rename_i x y
    by_cases hxy : x = y
    · subst hxy
      cases q₁; cases q₂
      exact False.elim (hne rfl)
    · exact labelsDisjoint_iff.mpr (Or.inl ⟨x, y, rfl, rfl, hxy⟩)
  have hbwd : A.IsBackwardDeterministic := by
    rw [isBackwardDeterministic_iff_labelsDisjoint]
    intro q₁ q₁' _ a b c d h₁ h₂ hne
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp only [A, Set.mem_empty_iff_false, Set.mem_singleton_iff] at h₁ h₂
    rename_i x y
    by_cases hxy : x = y
    · subst hxy
      cases q₁; cases q₁'
      exact False.elim (hne rfl)
    · exact labelsDisjoint_iff.mpr (Or.inl ⟨x, y, rfl, rfl, hxy⟩)
  have hcomp : A.IsComplete := by
    rw [isComplete_iff]
    refine ⟨hdet, fun c hw ↦ ?_⟩
    cases h : c.unread with
    | nil => exact False.elim (hw h)
    | cons x xs =>
      exact ⟨⟨c.leftRead ++ [x], (), xs, c.rightRead⟩,
        configStep_iff.mpr ⟨some x, none, by simp [A], by simp [h], rfl, rfl⟩⟩
  rw [mem_twoCrevLIN_iff]
  refine ⟨Unit, inferInstance, A,
    isReversibleComplete_iff.mpr ⟨isReversible_iff.mpr ⟨hdet, hbwd⟩, hcomp⟩, ?_⟩
  ext w
  rw [mem_accepts_iff]
  rcases exists_reaches_empty_of_isComplete hcomp () w with ⟨qf, hqf⟩
  cases qf
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(), rfl, hqf⟩⟩

end CompleteAutomata

end Papers.arxiv_2507_15317
