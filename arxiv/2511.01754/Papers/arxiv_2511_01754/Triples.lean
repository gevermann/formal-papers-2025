module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold Beckmann, Anton Setzer, "Access
   Hoare Logic", arXiv:2511.01754, https://arxiv.org/abs/2511.01754. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Relation

/-!
# Access Hoare Triples, Weakest Preconditions, and Strongest Preconditions

Formalization of Sections 3 and 5 of Arnold Beckmann and Anton Setzer,
*Access Hoare Logic* (`arXiv:2511.01754`), over arbitrary labelled transition systems
`Cslib.LTS State Prog` (capturing the general abstract setting of Remark 5.7(a)).

## Main definitions

- `Papers.arxiv_2511_01754.Entails`: pointwise implication between state predicates.
- `Papers.arxiv_2511_01754.HoareTriple`: standard Hoare triple `{P} C {Q}` (eq. (1)).
- `Papers.arxiv_2511_01754.AccessHoareTriple`: access Hoare triple `⟨P⟩ C ⟨Q⟩` (eq. (2)).
- `Papers.arxiv_2511_01754.IsWeakestPrecondition`: weakest precondition for Hoare triples
  (Definition 5.1).
- `Papers.arxiv_2511_01754.IsStrongestPrecondition`: strongest precondition for access Hoare
  triples (Definition 5.2).
- `Papers.arxiv_2511_01754.weakestPre`: explicit weakest precondition `P^w` (Lemma 5.3).
- `Papers.arxiv_2511_01754.strongestPre`: explicit strongest precondition `P^s_C(Q)`
  (Lemma 5.4 and Section 6).
- `Papers.arxiv_2511_01754.Terminates`: states on which a program terminates, defined via
  `Relation.dom (Cslib.LTS.Tr.toRelation lts C)`.

## Main results

- `accessHoareTriple_iff_hoareTriple_not`: Theorem 3.1, classical equivalence between `⟨P⟩ C
  ⟨Q⟩` and
  `{¬P} C {¬Q}`.
- `Papers.arxiv_2511_01754.accessHoareTriple_imp_hoareTriple_not` and
  `hoareTriple_not_imp_accessHoareTriple_not_not`: Remark 3.2, constructive directions.
- `Papers.arxiv_2511_01754.isWeakestPrecondition_weakestPre` and
  `Papers.arxiv_2511_01754.isStrongestPrecondition_strongestPre`: Lemmas 5.3 and 5.4.
- `Papers.arxiv_2511_01754.strongestPre_iff_terminates_and_weakestPre` and
  `Papers.arxiv_2511_01754.strongestPre_eq_inter_terminates_weakestPre`: Corollary 5.5.
- `Papers.arxiv_2511_01754.weakestPre_iff_strongestPre_of_terminating` and
  `Papers.arxiv_2511_01754.weakestPre_eq_strongestPre_of_terminating`: Corollary 5.6.
- `Papers.arxiv_2511_01754.weakestPre_iff_terminates_imp_strongestPre`: Remark 5.7(b).
- `Papers.arxiv_2511_01754.nondeterministic_counterexample_strongestPre_ne_inter`: sharpness
  witness demonstrating that determinism is necessary for Corollaries 5.5 and 5.6.
-/

public section

namespace Papers.arxiv_2511_01754

universe u v

/-! ## Section 3: Hoare Triples and Access Hoare Triples -/

section Triples

variable {State : Type u} {Prog : Type v}

/-- Pointwise entailment `P → Q` between state predicates. -/
def Entails (P Q : State → Prop) : Prop :=
  ∀ s, P s → Q s

/-- Unfolding characterization of `Entails`. -/
theorem entails_iff {P Q : State → Prop} : Entails P Q ↔ ∀ s, P s → Q s :=
  Iff.rfl

/-- Reflexivity of predicate entailment. -/
theorem entails_refl (P : State → Prop) : Entails P P :=
  fun _ h ↦ h

/-- Transitivity of predicate entailment. -/
theorem entails_trans {P Q R : State → Prop} (h₁ : Entails P Q) (h₂ : Entails Q R) :
    Entails P R :=
  fun s hp ↦ h₂ s (h₁ s hp)

/-- Antisymmetry of predicate entailment up to pointwise equivalence. -/
theorem entails_antisymm_iff {P Q : State → Prop} (h₁ : Entails P Q) (h₂ : Entails Q P)
    (s : State) : P s ↔ Q s :=
  ⟨h₁ s, h₂ s⟩

/-- Antisymmetry of predicate entailment as predicate equality. -/
theorem entails_antisymm {P Q : State → Prop} (h₁ : Entails P Q) (h₂ : Entails Q P) :
    P = Q :=
  funext fun s ↦ propext ⟨h₁ s, h₂ s⟩

/-- Standard Hoare triple `{P} C {Q}` (Section 3, eq. (1)):
if execution of `C` takes state `s` to `s'` and `P s` holds, then `Q s'` holds. -/
def HoareTriple (lts : Cslib.LTS State Prog) (P : State → Prop) (C : Prog)
    (Q : State → Prop) : Prop :=
  ∀ s s', lts.Tr s C s' ∧ P s → Q s'

/-- Characterization of `HoareTriple`. -/
theorem hoareTriple_iff {lts : Cslib.LTS State Prog} {P Q : State → Prop} {C : Prog} :
    HoareTriple lts P C Q ↔ ∀ s s', lts.Tr s C s' ∧ P s → Q s' :=
  Iff.rfl

/-- Access Hoare triple `⟨P⟩ C ⟨Q⟩` (Section 3, eq. (2)):
if execution of `C` takes state `s` to `s'` and `Q s'` holds, then `P s` must have held
before execution. -/
def AccessHoareTriple (lts : Cslib.LTS State Prog) (P : State → Prop) (C : Prog)
    (Q : State → Prop) : Prop :=
  ∀ s s', lts.Tr s C s' ∧ Q s' → P s

/-- Characterization of `AccessHoareTriple`. -/
theorem accessHoareTriple_iff {lts : Cslib.LTS State Prog} {P Q : State → Prop} {C : Prog} :
    AccessHoareTriple lts P C Q ↔ ∀ s s', lts.Tr s C s' ∧ Q s' → P s :=
  Iff.rfl

/-- Remark 3.2 (first half):
the forward direction `⟨P⟩ C ⟨Q⟩ → {¬P} C {¬Q}` holds constructively. -/
theorem accessHoareTriple_imp_hoareTriple_not (lts : Cslib.LTS State Prog)
    (P : State → Prop) (C : Prog) (Q : State → Prop) :
    AccessHoareTriple lts P C Q →
      HoareTriple lts (fun s ↦ ¬ P s) C (fun s' ↦ ¬ Q s') :=
  fun h s s' ⟨htr, hnp⟩ hq ↦ hnp (h s s' ⟨htr, hq⟩)

/-- Remark 3.2 (second half):
constructively, `{¬P} C {¬Q}` implies `⟨¬¬P⟩ C ⟨¬¬Q⟩`. -/
theorem hoareTriple_not_imp_accessHoareTriple_not_not (lts : Cslib.LTS State Prog)
    (P : State → Prop) (C : Prog) (Q : State → Prop) :
    HoareTriple lts (fun s ↦ ¬ P s) C (fun s' ↦ ¬ Q s') →
      AccessHoareTriple lts (fun s ↦ ¬¬ P s) C (fun s' ↦ ¬¬ Q s') :=
  fun h s s' ⟨htr, hnnq⟩ hnp ↦ hnnq (h s s' ⟨htr, hnp⟩)

/-- Theorem 3.1:
classically, the access Hoare triple `⟨P⟩ C ⟨Q⟩` is equivalent to the standard Hoare triple
`{¬P} C {¬Q}`. -/
theorem accessHoareTriple_iff_hoareTriple_not (lts : Cslib.LTS State Prog)
    (P : State → Prop) (C : Prog) (Q : State → Prop) :
    AccessHoareTriple lts P C Q ↔
      HoareTriple lts (fun s ↦ ¬ P s) C (fun s' ↦ ¬ Q s') := by
  constructor
  · exact accessHoareTriple_imp_hoareTriple_not lts P C Q
  · intro h s s' ⟨htr, hq⟩
    exact Classical.byContradiction fun hnp ↦ h s s' ⟨htr, hnp⟩ hq

/-- Semantic consequence for access Hoare triples: weaken precondition, strengthen
postcondition. -/
theorem accessHoareTriple_conseq {lts : Cslib.LTS State Prog} {C : Prog}
    {P₁ P₂ Q₁ Q₂ : State → Prop}
    (hp : Entails P₂ P₁) (h : AccessHoareTriple lts P₂ C Q₂) (hq : Entails Q₁ Q₂) :
    AccessHoareTriple lts P₁ C Q₁ :=
  fun s s' ⟨htr, hq₁⟩ ↦ hp s (h s s' ⟨htr, hq s' hq₁⟩)

/-- Semantic soundness of the conjunction rule for access Hoare triples (Section 6). -/
theorem accessHoareTriple_and {lts : Cslib.LTS State Prog} {C : Prog}
    {P₁ P₂ Q₁ Q₂ : State → Prop}
    (h₁ : AccessHoareTriple lts P₁ C Q₁) (h₂ : AccessHoareTriple lts P₂ C Q₂) :
    AccessHoareTriple lts (fun s ↦ P₁ s ∧ P₂ s) C (fun s' ↦ Q₁ s' ∧ Q₂ s') :=
  fun s s' ⟨htr, hq₁, hq₂⟩ ↦ ⟨h₁ s s' ⟨htr, hq₁⟩, h₂ s s' ⟨htr, hq₂⟩⟩

/-- Semantic soundness of the disjunction rule for access Hoare triples (Section 6). -/
theorem accessHoareTriple_or {lts : Cslib.LTS State Prog} {C : Prog}
    {P₁ P₂ Q₁ Q₂ : State → Prop}
    (h₁ : AccessHoareTriple lts P₁ C Q₁) (h₂ : AccessHoareTriple lts P₂ C Q₂) :
    AccessHoareTriple lts (fun s ↦ P₁ s ∨ P₂ s) C (fun s' ↦ Q₁ s' ∨ Q₂ s') :=
  fun s s' ⟨htr, hq⟩ ↦ hq.elim (fun hq₁ ↦ Or.inl (h₁ s s' ⟨htr, hq₁⟩))
    (fun hq₂ ↦ Or.inr (h₂ s s' ⟨htr, hq₂⟩))

end Triples

/-! ## Section 5: Weakest and Strongest Preconditions -/

section Preconditions

variable {State : Type u} {Prog : Type v}

/-- Definition 5.1 (Weakest precondition for Hoare triples):
`P'` is a weakest precondition for `C` and `Q` iff `∀ P, {P} C {Q} ↔ (P → P')`. -/
def IsWeakestPrecondition (lts : Cslib.LTS State Prog) (C : Prog)
    (Q P' : State → Prop) : Prop :=
  ∀ P, HoareTriple lts P C Q ↔ Entails P P'

/-- Characterization of `IsWeakestPrecondition`. -/
theorem isWeakestPrecondition_iff {lts : Cslib.LTS State Prog} {C : Prog}
    {Q P' : State → Prop} :
    IsWeakestPrecondition lts C Q P' ↔ ∀ P, HoareTriple lts P C Q ↔ Entails P P' :=
  Iff.rfl

/-- Definition 5.2 (Strongest precondition for access Hoare triples):
`P'` is a strongest precondition for `C` and `Q` iff `∀ P, ⟨P⟩ C ⟨Q⟩ ↔ (P' → P)`. -/
def IsStrongestPrecondition (lts : Cslib.LTS State Prog) (C : Prog)
    (Q P' : State → Prop) : Prop :=
  ∀ P, AccessHoareTriple lts P C Q ↔ Entails P' P

/-- Characterization of `IsStrongestPrecondition`. -/
theorem isStrongestPrecondition_iff {lts : Cslib.LTS State Prog} {C : Prog}
    {Q P' : State → Prop} :
    IsStrongestPrecondition lts C Q P' ↔ ∀ P, AccessHoareTriple lts P C Q ↔ Entails P' P :=
  Iff.rfl

/-- Section 5 (immediate consequence of Definition 5.1): every weakest precondition is itself
a valid precondition for the Hoare triple. -/
theorem isWeakestPrecondition_hoareTriple {lts : Cslib.LTS State Prog} {C : Prog}
    {Q P' : State → Prop} (h : IsWeakestPrecondition lts C Q P') :
    HoareTriple lts P' C Q :=
  (h P').mpr (entails_refl P')

/-- Section 5 (immediate consequence of Definition 5.1): weakest preconditions are pointwise
unique. -/
theorem isWeakestPrecondition_unique_iff {lts : Cslib.LTS State Prog} {C : Prog}
    {Q P₁ P₂ : State → Prop}
    (h₁ : IsWeakestPrecondition lts C Q P₁) (h₂ : IsWeakestPrecondition lts C Q P₂)
    (s : State) : P₁ s ↔ P₂ s :=
  entails_antisymm_iff
    ((h₂ P₁).mp (isWeakestPrecondition_hoareTriple h₁))
    ((h₁ P₂).mp (isWeakestPrecondition_hoareTriple h₂)) s

/-- Section 5 (immediate consequence of Definition 5.1): weakest preconditions are unique. -/
theorem isWeakestPrecondition_unique {lts : Cslib.LTS State Prog} {C : Prog}
    {Q P₁ P₂ : State → Prop}
    (h₁ : IsWeakestPrecondition lts C Q P₁) (h₂ : IsWeakestPrecondition lts C Q P₂) :
    P₁ = P₂ :=
  funext fun s ↦ propext (isWeakestPrecondition_unique_iff h₁ h₂ s)

/-- Section 5 (immediate consequence of Definition 5.2): every strongest precondition is itself
a valid precondition for the access Hoare triple. -/
theorem isStrongestPrecondition_accessHoareTriple {lts : Cslib.LTS State Prog} {C : Prog}
    {Q P' : State → Prop} (h : IsStrongestPrecondition lts C Q P') :
    AccessHoareTriple lts P' C Q :=
  (h P').mpr (entails_refl P')

/-- Section 5 (immediate consequence of Definition 5.2): strongest preconditions are pointwise
unique. -/
theorem isStrongestPrecondition_unique_iff {lts : Cslib.LTS State Prog} {C : Prog}
    {Q P₁ P₂ : State → Prop}
    (h₁ : IsStrongestPrecondition lts C Q P₁) (h₂ : IsStrongestPrecondition lts C Q P₂)
    (s : State) : P₁ s ↔ P₂ s :=
  entails_antisymm_iff
    ((h₁ P₂).mp (isStrongestPrecondition_accessHoareTriple h₂))
    ((h₂ P₁).mp (isStrongestPrecondition_accessHoareTriple h₁)) s

/-- Section 5 (immediate consequence of Definition 5.2): strongest preconditions are unique. -/
theorem isStrongestPrecondition_unique {lts : Cslib.LTS State Prog} {C : Prog}
    {Q P₁ P₂ : State → Prop}
    (h₁ : IsStrongestPrecondition lts C Q P₁) (h₂ : IsStrongestPrecondition lts C Q P₂) :
    P₁ = P₂ :=
  funext fun s ↦ propext (isStrongestPrecondition_unique_iff h₁ h₂ s)

/-- Explicit weakest precondition `P^w` for Hoare triples
(Lemma 5.3). -/
def weakestPre (lts : Cslib.LTS State Prog) (C : Prog) (Q : State → Prop) : State → Prop :=
  fun s ↦ ∀ s', lts.Tr s C s' → Q s'

/-- Pointwise characterization of `weakestPre`. -/
theorem weakestPre_iff {lts : Cslib.LTS State Prog} {C : Prog} {Q : State → Prop} {s : State} :
    weakestPre lts C Q s ↔ ∀ s', lts.Tr s C s' → Q s' :=
  Iff.rfl

/-- Explicit strongest precondition `P^s_C(Q)` for access Hoare triples
(Lemma 5.4, and Section 6). -/
def strongestPre (lts : Cslib.LTS State Prog) (C : Prog) (Q : State → Prop) : State → Prop :=
  fun s ↦ ∃ s', lts.Tr s C s' ∧ Q s'

/-- Pointwise characterization of `strongestPre`. -/
theorem strongestPre_iff {lts : Cslib.LTS State Prog} {C : Prog} {Q : State → Prop}
    {s : State} :
    strongestPre lts C Q s ↔ ∃ s', lts.Tr s C s' ∧ Q s' :=
  Iff.rfl

/-- Lemma 5.3:
`weakestPre lts C Q` is the weakest precondition for `C` and `Q` w.r.t. Hoare triples. -/
theorem isWeakestPrecondition_weakestPre (lts : Cslib.LTS State Prog) (C : Prog)
    (Q : State → Prop) :
    IsWeakestPrecondition lts C Q (weakestPre lts C Q) := by
  intro P
  constructor
  · intro h s hp s' htr
    exact h s s' ⟨htr, hp⟩
  · intro h s s' ⟨htr, hp⟩
    exact h s hp s' htr

/-- Lemma 5.4:
`strongestPre lts C Q` is the strongest precondition for `C` and `Q` w.r.t. access Hoare triples. -/
theorem isStrongestPrecondition_strongestPre (lts : Cslib.LTS State Prog) (C : Prog)
    (Q : State → Prop) :
    IsStrongestPrecondition lts C Q (strongestPre lts C Q) := by
  intro P
  constructor
  · intro h s ⟨s', htr, hq⟩
    exact h s s' ⟨htr, hq⟩
  · intro h s s' ⟨htr, hq⟩
    exact h s ⟨s', htr, hq⟩

/-- Termination predicate `T(s)` for program `C` at state `s`, expressed using the upstream
`Cslib` domain `Relation.dom (Cslib.LTS.Tr.toRelation lts C)`. -/
def Terminates (lts : Cslib.LTS State Prog) (C : Prog) (s : State) : Prop :=
  s ∈ Relation.dom (Cslib.LTS.Tr.toRelation lts C)

/-- Pointwise characterization of `Terminates`. -/
theorem terminates_iff {lts : Cslib.LTS State Prog} {C : Prog} {s : State} :
    Terminates lts C s ↔ ∃ s', lts.Tr s C s' :=
  Iff.rfl

/-- Corollary 5.5 (`\label{corollaryPwEqualPsU}`, pointwise, constructive) and
Remark 5.7(a):
for any deterministic execution relation, the strongest precondition `P^s` is equivalent to
the conjunction of termination `T` and the weakest precondition `P^w`. -/
theorem strongestPre_iff_terminates_and_weakestPre {lts : Cslib.LTS State Prog} {C : Prog}
    {Q Pw Ps : State → Prop}
    (hdet : ∀ s, lts.DeterministicStateLabel s C)
    (hw : IsWeakestPrecondition lts C Q Pw)
    (hs : IsStrongestPrecondition lts C Q Ps) (s : State) :
    Ps s ↔ Terminates lts C s ∧ Pw s := by
  have hps : Ps s ↔ strongestPre lts C Q s :=
    isStrongestPrecondition_unique_iff hs (isStrongestPrecondition_strongestPre lts C Q) s
  have hpw : Pw s ↔ weakestPre lts C Q s :=
    isWeakestPrecondition_unique_iff hw (isWeakestPrecondition_weakestPre lts C Q) s
  rw [hps, hpw]
  constructor
  · rintro ⟨s', htr, hq⟩
    refine ⟨⟨s', htr⟩, fun s'' htr'' ↦ ?_⟩
    exact (hdet s s' s'' htr htr'') ▸ hq
  · rintro ⟨⟨s', htr⟩, hpw'⟩
    exact ⟨s', htr, hpw' s' htr⟩

/-- Corollary 5.5 (`\label{corollaryPwEqualPsU}`, set equality form):
the strongest precondition `P^s` equals the intersection of the weakest precondition `P^w`
with the set of states in which `C` terminates. -/
theorem strongestPre_eq_inter_terminates_weakestPre {lts : Cslib.LTS State Prog} {C : Prog}
    {Q Pw Ps : State → Prop}
    (hdet : ∀ s, lts.DeterministicStateLabel s C)
    (hw : IsWeakestPrecondition lts C Q Pw)
    (hs : IsStrongestPrecondition lts C Q Ps) :
    {s | Ps s} = {s | Pw s} ∩ Relation.dom (Cslib.LTS.Tr.toRelation lts C) := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [strongestPre_iff_terminates_and_weakestPre hdet hw hs s, and_comm]
  rfl

/-- Corollary 5.6 (`\label{corollaryPwEqualPsIfTerminating}`, pointwise, constructive) and
Remark 5.7(a):
for deterministic programs terminating on all inputs, weakest preconditions for Hoare logic
and strongest preconditions for access Hoare logic coincide. -/
theorem weakestPre_iff_strongestPre_of_terminating {lts : Cslib.LTS State Prog} {C : Prog}
    {Q Pw Ps : State → Prop}
    (hdet : ∀ s, lts.DeterministicStateLabel s C)
    (hterm : ∀ s, Terminates lts C s)
    (hw : IsWeakestPrecondition lts C Q Pw)
    (hs : IsStrongestPrecondition lts C Q Ps) (s : State) :
    Pw s ↔ Ps s := by
  rw [strongestPre_iff_terminates_and_weakestPre hdet hw hs s]
  exact ⟨fun hpw ↦ ⟨hterm s, hpw⟩, fun h ↦ h.2⟩

/-- Corollary 5.6 (`\label{corollaryPwEqualPsIfTerminating}`, predicate equality form):
for deterministic programs terminating on all inputs, `P^w = P^s`. -/
theorem weakestPre_eq_strongestPre_of_terminating {lts : Cslib.LTS State Prog} {C : Prog}
    {Q Pw Ps : State → Prop}
    (hdet : ∀ s, lts.DeterministicStateLabel s C)
    (hterm : ∀ s, Terminates lts C s)
    (hw : IsWeakestPrecondition lts C Q Pw)
    (hs : IsStrongestPrecondition lts C Q Ps) :
    Pw = Ps :=
  funext fun s ↦ propext (weakestPre_iff_strongestPre_of_terminating hdet hterm hw hs s)

/-- Remark 5.7(b):
for deterministic programs, `P^w` consists of all states `s` which satisfy `P^s` whenever
`C` terminates on `s`. -/
theorem weakestPre_iff_terminates_imp_strongestPre {lts : Cslib.LTS State Prog} {C : Prog}
    {Q Pw Ps : State → Prop}
    (hdet : ∀ s, lts.DeterministicStateLabel s C)
    (hw : IsWeakestPrecondition lts C Q Pw)
    (hs : IsStrongestPrecondition lts C Q Ps) (s : State) :
    Pw s ↔ (Terminates lts C s → Ps s) := by
  rw [strongestPre_iff_terminates_and_weakestPre hdet hw hs s]
  constructor
  · intro hpw ht
    exact ⟨ht, hpw⟩
  · intro h
    have hpw : Pw s ↔ weakestPre lts C Q s :=
      isWeakestPrecondition_unique_iff hw (isWeakestPrecondition_weakestPre lts C Q) s
    rw [hpw]
    intro s' htr
    exact (hpw.mp (h ⟨s', htr⟩).2) s' htr

/-- Remark 5.7(b) (set equality form):
`{s | Pw s} = {s | Terminates lts C s → Ps s}`. -/
theorem weakestPre_eq_terminates_imp_strongestPre {lts : Cslib.LTS State Prog} {C : Prog}
    {Q Pw Ps : State → Prop}
    (hdet : ∀ s, lts.DeterministicStateLabel s C)
    (hw : IsWeakestPrecondition lts C Q Pw)
    (hs : IsStrongestPrecondition lts C Q Ps) :
    {s | Pw s} = {s | Terminates lts C s → Ps s} := by
  ext s
  exact weakestPre_iff_terminates_imp_strongestPre hdet hw hs s

end Preconditions

/-! ## Abstract Relation-Level Specialization (Remark 5.7(a)) -/

section AbstractRelation

variable {State : Type u}

/-- Package a single binary execution relation `r : State → State → Prop` as a `Cslib.LTS`
with a single program label `Unit` (Remark 5.7(a)). -/
def relLTS (r : State → State → Prop) : Cslib.LTS State Unit where
  Tr s _ s' := r s s'

/-- Transition characterization for `relLTS`. -/
@[simp]
theorem relLTS_tr_iff (r : State → State → Prop) (s s' : State) :
    (relLTS r).Tr s () s' ↔ r s s' :=
  Iff.rfl

/-- Remark 5.7(a): Corollary 5.5 for an arbitrary deterministic
binary relation `r : State → State → Prop` on a state type `State`. -/
theorem rel_strongestPre_iff_terminates_and_weakestPre {r : State → State → Prop}
    {Q Pw Ps : State → Prop}
    (hdet : ∀ s s' s'', r s s' ∧ r s s'' → s' = s'')
    (hw : IsWeakestPrecondition (relLTS r) () Q Pw)
    (hs : IsStrongestPrecondition (relLTS r) () Q Ps) (s : State) :
    Ps s ↔ (∃ s', r s s') ∧ Pw s :=
  strongestPre_iff_terminates_and_weakestPre
    (fun t s₁ s₂ h₁ h₂ ↦ hdet t s₁ s₂ ⟨h₁, h₂⟩) hw hs s

/-- Remark 5.7(a): Corollary 5.6 for an arbitrary deterministic
and total binary relation `r : State → State → Prop` on a state type `State`. -/
theorem rel_weakestPre_eq_strongestPre_of_total {r : State → State → Prop}
    {Q Pw Ps : State → Prop}
    (hdet : ∀ s s' s'', r s s' ∧ r s s'' → s' = s'')
    (htot : ∀ s, ∃ s', r s s')
    (hw : IsWeakestPrecondition (relLTS r) () Q Pw)
    (hs : IsStrongestPrecondition (relLTS r) () Q Ps) :
    Pw = Ps :=
  weakestPre_eq_strongestPre_of_terminating (lts := relLTS r) (C := ())
    (fun t s₁ s₂ h₁ h₂ ↦ hdet t s₁ s₂ ⟨h₁, h₂⟩) (fun s ↦ terminates_iff.mpr (htot s)) hw hs

/-- Sharpness witness for Corollaries 5.5 and 5.6: determinism cannot be omitted.
On the total nondeterministic relation `fun _ _ ↦ True` on `Bool` with postcondition
`fun b ↦ b = true`, every state terminates, `strongestPre` holds at `false`, while
`weakestPre` fails at `false`, so `strongestPre ≠ weakestPre ∩ Terminates`. -/
theorem nondeterministic_counterexample_strongestPre_ne_inter :
    ∃ (lts : Cslib.LTS Bool Unit) (Q : Bool → Prop),
      (∀ s, Terminates lts () s) ∧
      {s | strongestPre lts () Q s} ≠
        {s | weakestPre lts () Q s} ∩ Relation.dom (Cslib.LTS.Tr.toRelation lts ()) := by
  refine ⟨relLTS (fun _ _ ↦ True), fun b ↦ b = true, fun _ ↦ ⟨true, trivial⟩, ?_⟩
  intro heq
  have hmem : false ∈ {s | strongestPre (relLTS (fun _ _ ↦ True)) () (fun b ↦ b = true) s} :=
    ⟨true, trivial, rfl⟩
  rw [heq] at hmem
  have hfalse : false = true := hmem.1 false trivial
  exact Bool.false_ne_true hfalse

end AbstractRelation

end Papers.arxiv_2511_01754
