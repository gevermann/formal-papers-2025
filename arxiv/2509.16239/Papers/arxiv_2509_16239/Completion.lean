module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhet Chan, "Gödel Mirror: A Formal System
   For Contradiction-Driven Recursion", arXiv:2509.16239, https://arxiv.org/abs/2509.16239.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16239.Defs
public import Papers.arxiv_2509_16239.MetaTheory
import Cslib.Foundations.Relation.Termination

/-!
# Gödel Mirror: Mirror-Completion, Stratification, Case Study, and Witnesses

This module formalizes Sections 6 and 7 of Jhet Chan, *Gödel Mirror: A Formal System for
Contradiction-Driven Recursion* (`arXiv:2509.16239`, `main.tex:219-285`), together with
unconditional non-degenerate witnesses for all main predicates and rules:

1. **Subterm and Stratification Properties (`main.tex:226-240`)**:
   - `forall_isStratified` and `subterm_isParadox_unique`: every `MirrorSystem` term is unary,
     so it contains at most one paradoxical subterm and zero nested paradoxes.
   - `complete_eq_self_of_not_hasParadoxSubterm`: `complete` fixes every paradox-free term
     (`main.tex:228`).
   - `hasParadoxSubterm_complete_of_hasParadoxSubterm`: replacing `p` by `node p` leaves `p`
     present as a subterm (`main.tex:231, 243`).
2. **Proposition 1 (Weak Normalization for Stratified Terms, `main.tex:239-241`)**:
   - Irreparable formal refutations under both `Step` and `StepRepaired`
     (`not_weak_normalization_stratified`, `not_weak_normalization_stratified_repaired`,
     `not_normalizable_complete_of_hasParadoxSubterm`, etc.): every paradox-containing term
     maps to a reducible, non-normalizable term under `complete`, and paradox-free terms such
     as `node base` also fail to be normal or normalizable.
   - Exact characterization of when `complete t` is irreducible (`normal_step_complete_iff`,
     `normal_stepRepaired_complete_iff`).
3. **Section 7 Case Study (`main.tex:252-284`)**:
   - `paradoxicalTerm := named "Liar" selfRef` (`main.tex:257`), its 2-step literal trace
     (stuck at `enter paradoxicalTerm`), and its complete 3-step `StepRepaired` execution trace.
4. **Joint Non-Vacuity Witnesses**:
   - Unconditional non-degenerate witnesses for `IsParadox`, `IsStratified`, the repaired Label
     Preservation hypotheses, `IsIrreducible`, and all five reduction rules of `Step`.
-/

public section

namespace Papers.arxiv_2509_16239

/-! ## Subterm Structure and Stratification -/

private lemma subterm_cases_right {p t : MirrorSystem} (h : Subterm p t) :
    p = t ∨ ∃ u : MirrorSystem, DirectSubterm u t ∧ Subterm p u := by
  cases Relation.ReflTransGen.cases_tail h with
  | inl heq => exact Or.inl heq.symm
  | inr htail =>
    rcases htail with ⟨u, hpu, hut⟩
    exact Or.inr ⟨u, hut, hpu⟩

/-- `base` has no direct subterms. -/
theorem not_directSubterm_base (s : MirrorSystem) : ¬ DirectSubterm s .base := by
  intro h
  cases h

/-- `selfRef` has no direct subterms. -/
theorem not_directSubterm_selfRef (s : MirrorSystem) : ¬ DirectSubterm s .selfRef := by
  intro h
  cases h

/-- The only subterm of `base` is `base` itself. -/
theorem subterm_base_iff {s : MirrorSystem} : Subterm s .base ↔ s = .base := by
  constructor
  · intro h
    rcases subterm_cases_right h with rfl | ⟨u, hu, _⟩
    · rfl
    · exact (not_directSubterm_base u hu).elim
  · rintro rfl
    exact .refl

/-- The only subterm of `selfRef` is `selfRef` itself. -/
theorem subterm_selfRef_iff {s : MirrorSystem} : Subterm s .selfRef ↔ s = .selfRef := by
  constructor
  · intro h
    rcases subterm_cases_right h with rfl | ⟨u, hu, _⟩
    · rfl
    · exact (not_directSubterm_selfRef u hu).elim
  · rintro rfl
    exact .refl

/-- The only proper subterm of a paradoxical term `named s selfRef` is `selfRef`. -/
theorem properSubterm_of_isParadox_eq_selfRef {p q : MirrorSystem}
    (hp : IsParadox p) (hq : ProperSubterm q p) : q = .selfRef := by
  rcases isParadox_iff.mp hp with ⟨s, rfl⟩
  rcases Relation.TransGen.tail'_iff.mp hq with ⟨u, hqu, hup⟩
  cases hup
  exact subterm_selfRef_iff.mp hqu

/-- Every `MirrorSystem` term is stratified (contains no nested paradoxes; `main.tex:240`). -/
theorem forall_isStratified (t : MirrorSystem) : IsStratified t := by
  rw [isStratified_iff]
  intro p q _ hqp hp
  rw [properSubterm_of_isParadox_eq_selfRef hp hqp]
  exact not_isParadox_selfRef

/-- Because every constructor of `MirrorSystem` has arity at most 1, every term contains at most
one paradoxical subterm. -/
theorem subterm_isParadox_unique {t p q : MirrorSystem}
    (hp : Subterm p t) (hq : Subterm q t) (hpx : IsParadox p) (hqx : IsParadox q) :
    p = q := by
  induction t with
  | base =>
    rw [subterm_base_iff.mp hp] at hpx
    exact (not_isParadox_base hpx).elim
  | selfRef =>
    rw [subterm_selfRef_iff.mp hp] at hpx
    exact (not_isParadox_selfRef hpx).elim
  | node u ih =>
    rcases subterm_cases_right hp with rfl | ⟨v, hv, hpv⟩
    · exact (not_isParadox_node u hpx).elim
    · cases hv
      rcases subterm_cases_right hq with rfl | ⟨w, hw, hqw⟩
      · exact (not_isParadox_node u hqx).elim
      · cases hw
        exact ih hpv hqw
  | cap u ih =>
    rcases subterm_cases_right hp with rfl | ⟨v, hv, hpv⟩
    · exact (not_isParadox_cap u hpx).elim
    · cases hv
      rcases subterm_cases_right hq with rfl | ⟨w, hw, hqw⟩
      · exact (not_isParadox_cap u hqx).elim
      · cases hw
        exact ih hpv hqw
  | enter u ih =>
    rcases subterm_cases_right hp with rfl | ⟨v, hv, hpv⟩
    · exact (not_isParadox_enter u hpx).elim
    · cases hv
      rcases subterm_cases_right hq with rfl | ⟨w, hw, hqw⟩
      · exact (not_isParadox_enter u hqx).elim
      · cases hw
        exact ih hpv hqw
  | named s u ih =>
    by_cases hu : u = .selfRef
    · subst hu
      rcases subterm_cases_right hp with rfl | ⟨v, hv, hpv⟩
      · rcases subterm_cases_right hq with rfl | ⟨w, hw, hqw⟩
        · rfl
        · cases hw
          rw [subterm_selfRef_iff.mp hqw] at hqx
          exact (not_isParadox_selfRef hqx).elim
      · cases hv
        rw [subterm_selfRef_iff.mp hpv] at hpx
        exact (not_isParadox_selfRef hpx).elim
    · have hnp : ¬ IsParadox (.named s u) := by
        rw [isParadox_named_iff]
        exact hu
      rcases subterm_cases_right hp with rfl | ⟨v, hv, hpv⟩
      · exact (hnp hpx).elim
      · cases hv
        rcases subterm_cases_right hq with rfl | ⟨w, hw, hqw⟩
        · exact (hnp hqx).elim
        · cases hw
          exact ih hpv hqw

/-! ## Section 6.1: Properties of Mirror-Completion -/

/-- `complete` leaves every term without a paradoxical subterm unchanged (`main.tex:228`). -/
theorem complete_eq_self_of_not_hasParadoxSubterm {t : MirrorSystem}
    (ht : ¬ HasParadoxSubterm t) : complete t = t := by
  induction t with
  | base => rfl
  | selfRef => rfl
  | node u ih =>
    rw [complete_node, ih]
    intro hu
    rcases hasParadoxSubterm_iff.mp hu with ⟨p, hpu, hp⟩
    exact ht (hasParadoxSubterm_iff.mpr ⟨p, hpu.tail (.node u), hp⟩)
  | cap u ih =>
    rw [complete_cap, ih]
    intro hu
    rcases hasParadoxSubterm_iff.mp hu with ⟨p, hpu, hp⟩
    exact ht (hasParadoxSubterm_iff.mpr ⟨p, hpu.tail (.cap u), hp⟩)
  | enter u ih =>
    rw [complete_enter, ih]
    intro hu
    rcases hasParadoxSubterm_iff.mp hu with ⟨p, hpu, hp⟩
    exact ht (hasParadoxSubterm_iff.mpr ⟨p, hpu.tail (.enter u), hp⟩)
  | named s u ih =>
    by_cases hu : u = .selfRef
    · subst hu
      exact (ht (hasParadoxSubterm_iff.mpr
        ⟨.named s .selfRef, .refl, isParadox_named_selfRef s⟩)).elim
    · rw [complete_named_of_ne_selfRef hu, ih]
      intro hu'
      rcases hasParadoxSubterm_iff.mp hu' with ⟨p, hpu, hp⟩
      exact ht (hasParadoxSubterm_iff.mpr ⟨p, hpu.tail (.named s u), hp⟩)

/-- `base` contains no paradoxical subterm. -/
theorem not_hasParadoxSubterm_base : ¬ HasParadoxSubterm .base := by
  intro ht
  rcases hasParadoxSubterm_iff.mp ht with ⟨p, hp, hpx⟩
  rw [subterm_base_iff.mp hp] at hpx
  exact not_isParadox_base hpx

/-- `selfRef` contains no paradoxical subterm. -/
theorem not_hasParadoxSubterm_selfRef : ¬ HasParadoxSubterm .selfRef := by
  intro ht
  rcases hasParadoxSubterm_iff.mp ht with ⟨p, hp, hpx⟩
  rw [subterm_selfRef_iff.mp hp] at hpx
  exact not_isParadox_selfRef hpx

private lemma hasParadoxSubterm_of_node {u : MirrorSystem} (ht : HasParadoxSubterm (.node u)) :
    HasParadoxSubterm u := by
  rcases hasParadoxSubterm_iff.mp ht with ⟨p, hp, hpx⟩
  rcases subterm_cases_right hp with rfl | ⟨v, hv, hpv⟩
  · exact (not_isParadox_node u hpx).elim
  · cases hv
    exact hasParadoxSubterm_iff.mpr ⟨p, hpv, hpx⟩

private lemma hasParadoxSubterm_of_cap {u : MirrorSystem} (ht : HasParadoxSubterm (.cap u)) :
    HasParadoxSubterm u := by
  rcases hasParadoxSubterm_iff.mp ht with ⟨p, hp, hpx⟩
  rcases subterm_cases_right hp with rfl | ⟨v, hv, hpv⟩
  · exact (not_isParadox_cap u hpx).elim
  · cases hv
    exact hasParadoxSubterm_iff.mpr ⟨p, hpv, hpx⟩

private lemma hasParadoxSubterm_of_enter {u : MirrorSystem} (ht : HasParadoxSubterm (.enter u)) :
    HasParadoxSubterm u := by
  rcases hasParadoxSubterm_iff.mp ht with ⟨p, hp, hpx⟩
  rcases subterm_cases_right hp with rfl | ⟨v, hv, hpv⟩
  · exact (not_isParadox_enter u hpx).elim
  · cases hv
    exact hasParadoxSubterm_iff.mpr ⟨p, hpv, hpx⟩

private lemma hasParadoxSubterm_of_named_of_ne_selfRef {s : String} {u : MirrorSystem}
    (hu : u ≠ .selfRef) (ht : HasParadoxSubterm (.named s u)) :
    HasParadoxSubterm u := by
  rcases hasParadoxSubterm_iff.mp ht with ⟨p, hp, hpx⟩
  rcases subterm_cases_right hp with rfl | ⟨v, hv, hpv⟩
  · exact (hu (isParadox_named_iff.mp hpx)).elim
  · cases hv
    exact hasParadoxSubterm_iff.mpr ⟨p, hpv, hpx⟩

/-- Replacing a paradoxical subterm `p` with `node p` retains `p` as a proper subterm, so
`complete t` still has a paradoxical subterm whenever `t` does (contrary to the informal proof
sketch at `main.tex:243`). -/
theorem hasParadoxSubterm_complete_of_hasParadoxSubterm {t : MirrorSystem}
    (ht : HasParadoxSubterm t) : HasParadoxSubterm (complete t) := by
  induction t with
  | base => exact (not_hasParadoxSubterm_base ht).elim
  | selfRef => exact (not_hasParadoxSubterm_selfRef ht).elim
  | node u ih =>
    rcases hasParadoxSubterm_iff.mp (ih (hasParadoxSubterm_of_node ht)) with ⟨p, hp, hpx⟩
    exact hasParadoxSubterm_iff.mpr ⟨p, hp.tail (.node (complete u)), hpx⟩
  | cap u ih =>
    rcases hasParadoxSubterm_iff.mp (ih (hasParadoxSubterm_of_cap ht)) with ⟨p, hp, hpx⟩
    exact hasParadoxSubterm_iff.mpr ⟨p, hp.tail (.cap (complete u)), hpx⟩
  | enter u ih =>
    rcases hasParadoxSubterm_iff.mp (ih (hasParadoxSubterm_of_enter ht)) with ⟨p, hp, hpx⟩
    exact hasParadoxSubterm_iff.mpr ⟨p, hp.tail (.enter (complete u)), hpx⟩
  | named s u ih =>
    by_cases hu : u = .selfRef
    · subst hu
      rw [complete_named_selfRef]
      exact hasParadoxSubterm_iff.mpr
        ⟨.named s .selfRef, Relation.ReflTransGen.single (.node _), isParadox_named_selfRef s⟩
    · rw [complete_named_of_ne_selfRef hu]
      rcases hasParadoxSubterm_iff.mp
        (ih (hasParadoxSubterm_of_named_of_ne_selfRef hu ht)) with ⟨p, hp, hpx⟩
      exact hasParadoxSubterm_iff.mpr ⟨p, hp.tail (.named s (complete u)), hpx⟩

/-! ## Section 6.2: Refutation of Proposition 1 (Weak Normalization for Stratified Terms) -/

private lemma not_normalizable_of_reflTransGen_step {a b : MirrorSystem}
    (hab : Relation.ReflTransGen Step a b) (hb : ¬ Relation.Normalizable Step b) :
    ¬ Relation.Normalizable Step a := by
  rintro ⟨v, hav, hv⟩
  rcases step_confluent hav hab with ⟨w, hvw, hbw⟩
  have hveq : v = w := hv.reflTransGen_eq hvw
  subst hveq
  exact hb ⟨v, hbw, hv⟩

private lemma not_normalizable_of_reflTransGen_stepRepaired {a b : MirrorSystem}
    (hab : Relation.ReflTransGen StepRepaired a b)
    (hb : ¬ Relation.Normalizable StepRepaired b) :
    ¬ Relation.Normalizable StepRepaired a := by
  rintro ⟨v, hav, hv⟩
  rcases stepRepaired_confluent hav hab with ⟨w, hvw, hbw⟩
  have hveq : v = w := hv.reflTransGen_eq hvw
  subst hveq
  exact hb ⟨v, hbw, hv⟩

/-- For every term `t` containing a paradoxical subterm, `complete t` is NOT weakly normalizable
under literal `Step`. -/
theorem not_normalizable_complete_of_hasParadoxSubterm {t : MirrorSystem}
    (ht : HasParadoxSubterm t) : ¬ Relation.Normalizable Step (complete t) := by
  induction t with
  | base => exact (not_hasParadoxSubterm_base ht).elim
  | selfRef => exact (not_hasParadoxSubterm_selfRef ht).elim
  | node u _ =>
    rw [complete_node]
    exact not_normalizable_node (complete u)
  | cap u _ =>
    rw [complete_cap]
    have hreach : Relation.ReflTransGen Step (.cap (complete u)) (.node (complete u)) :=
      Relation.ReflTransGen.head (.integrate (complete u))
        (Relation.ReflTransGen.single (.reentry (not_isParadox_complete u)))
    exact not_normalizable_of_reflTransGen_step hreach (not_normalizable_node (complete u))
  | enter u _ =>
    rw [complete_enter]
    have hreach : Relation.ReflTransGen Step (.enter (complete u)) (.node (complete u)) :=
      Relation.ReflTransGen.single (.reentry (not_isParadox_complete u))
    exact not_normalizable_of_reflTransGen_step hreach (not_normalizable_node (complete u))
  | named s u ih =>
    by_cases hu : u = .selfRef
    · subst hu
      rw [complete_named_selfRef]
      exact not_normalizable_node (.named s .selfRef)
    · rw [complete_named_of_ne_selfRef hu]
      rintro ⟨v, hrt, hnorm⟩
      have hnp : ¬ IsParadox (.named s (complete u)) := by
        rw [isParadox_named_iff, complete_eq_selfRef_iff]
        exact hu
      rcases label_preservation_reflTransGen_of_not_isParadox hnp hrt with ⟨u', rfl, hrt'⟩
      have hnorm' : Relation.Normal Step u' := fun ⟨u'', hs⟩ ↦ hnorm ⟨.named s u'', .named hs⟩
      exact ih (hasParadoxSubterm_of_named_of_ne_selfRef hu ht) ⟨u', hrt', hnorm'⟩

/-- For every term `t` containing a paradoxical subterm, `complete t` is NOT normal under
literal `Step`. -/
theorem not_normal_complete_of_hasParadoxSubterm {t : MirrorSystem}
    (ht : HasParadoxSubterm t) : ¬ Relation.Normal Step (complete t) :=
  fun hnorm ↦ not_normalizable_complete_of_hasParadoxSubterm ht ⟨complete t, .refl, hnorm⟩

/-- For every term `t` containing a paradoxical subterm, `complete t` is NOT weakly normalizable
under `StepRepaired`. -/
theorem not_normalizable_repaired_complete_of_hasParadoxSubterm {t : MirrorSystem}
    (ht : HasParadoxSubterm t) : ¬ Relation.Normalizable StepRepaired (complete t) := by
  induction t with
  | base => exact (not_hasParadoxSubterm_base ht).elim
  | selfRef => exact (not_hasParadoxSubterm_selfRef ht).elim
  | node u _ =>
    rw [complete_node]
    exact not_normalizable_node_repaired (complete u)
  | cap u _ =>
    rw [complete_cap]
    have hreach : Relation.ReflTransGen StepRepaired (.cap (complete u)) (.node (complete u)) :=
      Relation.ReflTransGen.head (.integrate (complete u))
        (Relation.ReflTransGen.single (.reentry (complete u)))
    exact not_normalizable_of_reflTransGen_stepRepaired hreach
      (not_normalizable_node_repaired (complete u))
  | enter u _ =>
    rw [complete_enter]
    have hreach : Relation.ReflTransGen StepRepaired (.enter (complete u)) (.node (complete u)) :=
      Relation.ReflTransGen.single (.reentry (complete u))
    exact not_normalizable_of_reflTransGen_stepRepaired hreach
      (not_normalizable_node_repaired (complete u))
  | named s u ih =>
    by_cases hu : u = .selfRef
    · subst hu
      rw [complete_named_selfRef]
      exact not_normalizable_node_repaired (.named s .selfRef)
    · rw [complete_named_of_ne_selfRef hu]
      rintro ⟨v, hrt, hnorm⟩
      have hnp : ¬ IsParadox (.named s (complete u)) := by
        rw [isParadox_named_iff, complete_eq_selfRef_iff]
        exact hu
      rcases label_preservation_reflTransGen_repaired_of_not_isParadox hnp hrt with ⟨u', rfl, hrt'⟩
      have hnorm' : Relation.Normal StepRepaired u' :=
        fun ⟨u'', hs⟩ ↦ hnorm ⟨.named s u'', .named hs⟩
      exact ih (hasParadoxSubterm_of_named_of_ne_selfRef hu ht) ⟨u', hrt', hnorm'⟩

/-- For every term `t` containing a paradoxical subterm, `complete t` is NOT normal under
`StepRepaired`. -/
theorem not_normal_repaired_complete_of_hasParadoxSubterm {t : MirrorSystem}
    (ht : HasParadoxSubterm t) : ¬ Relation.Normal StepRepaired (complete t) :=
  fun hnorm ↦ not_normalizable_repaired_complete_of_hasParadoxSubterm ht ⟨complete t, .refl, hnorm⟩

/-- Concrete paradox-free counterexample to Proposition 1 (`main.tex:239-241`):
`node base` is stratified and paradox-free, yet `complete (node base) = node base` is reducible
and non-normalizable. -/
theorem not_normal_complete_node_base : ¬ Relation.Normal Step (complete (.node .base)) :=
  not_normal_node .base

/-- Disproof of Proposition 1 (Weak Normalization for Stratified Terms, `main.tex:239-241`)
under literal `Step`: `complete t` is not in general irreducible for stratified `t`. -/
theorem not_weak_normalization_stratified :
    ¬ ∀ t : MirrorSystem, IsStratified t → Relation.Normal Step (complete t) := by
  intro h
  exact not_normal_complete_node_base (h (.node .base) (forall_isStratified _))

/-- Stronger disproof of Proposition 1 under literal `Step`: `complete t` is not even weakly
normalizable for all stratified `t`. -/
theorem not_weak_normalization_stratified_normalizable :
    ¬ ∀ t : MirrorSystem, IsStratified t → Relation.Normalizable Step (complete t) := by
  intro h
  exact not_normalizable_node .base (h (.node .base) (forall_isStratified _))

/-- Disproof of Proposition 1 under `StepRepaired`: repairing `[Reduction-Reentry]` does not
rescue Proposition 1. -/
theorem not_weak_normalization_stratified_repaired :
    ¬ ∀ t : MirrorSystem, IsStratified t → Relation.Normal StepRepaired (complete t) := by
  intro h
  exact not_normal_node_repaired .base (h (.node .base) (forall_isStratified _))

/-- Stronger disproof of Proposition 1 under `StepRepaired`: `complete t` is not even weakly
normalizable for all stratified `t`. -/
theorem not_weak_normalization_stratified_normalizable_repaired :
    ¬ ∀ t : MirrorSystem, IsStratified t → Relation.Normalizable StepRepaired (complete t) := by
  intro h
  exact not_normalizable_node_repaired .base (h (.node .base) (forall_isStratified _))

/-- Proposition 1 also fails when restricted strictly to paradoxical terms (`IsParadox t`). -/
theorem not_weak_normalization_paradox :
    ¬ ∀ t : MirrorSystem, IsParadox t → Relation.Normal Step (complete t) := by
  intro h
  have hp : IsParadox (.named "Liar" .selfRef) := isParadox_named_selfRef "Liar"
  exact not_normal_complete_of_hasParadoxSubterm
    (hasParadoxSubterm_iff.mpr ⟨_, .refl, hp⟩) (h _ hp)

/-- Exact characterization of when `complete t` is irreducible under literal `Step`:
iff `t` lies in the pure value fragment `IsIrreducibleRepaired` (`base`, `selfRef`, or
`named` layers above `base`). -/
theorem normal_step_complete_iff {t : MirrorSystem} :
    Relation.Normal Step (complete t) ↔ IsIrreducibleRepaired t := by
  induction t with
  | base =>
    exact ⟨fun _ ↦ .base, fun _ ↦ normal_base⟩
  | selfRef =>
    exact ⟨fun _ ↦ .selfRef, fun _ ↦ normal_selfRef⟩
  | node u _ =>
    constructor
    · intro h
      exact (not_normal_node (complete u) h).elim
    · intro h
      cases h
  | cap u _ =>
    constructor
    · intro h
      exact (h ⟨.enter (complete u), .integrate (complete u)⟩).elim
    · intro h
      cases h
  | enter u _ =>
    constructor
    · intro h
      exact (h ⟨.node (complete u), .reentry (not_isParadox_complete u)⟩).elim
    · intro h
      cases h
  | named s u ih =>
    by_cases hu : u = .selfRef
    · subst hu
      constructor
      · intro h
        exact (not_normal_node (.named s .selfRef) h).elim
      · intro h
        cases h with
        | named hne _ => exact (hne rfl).elim
    · rw [complete_named_of_ne_selfRef hu]
      constructor
      · intro h
        refine .named hu (ih.mp ?_)
        rintro ⟨u', hs⟩
        exact h ⟨.named s u', .named hs⟩
      · intro h
        cases h with
        | named _ hu' =>
          rintro ⟨v, hs⟩
          cases hs with
          | paradox hp =>
            exact hu (complete_eq_selfRef_iff.mp (isParadox_named_iff.mp hp))
          | named hu'' =>
            exact ih.mpr hu' ⟨_, hu''⟩

/-- Exact characterization of when `complete t` is irreducible under `StepRepaired`:
identical to the literal `Step` characterization because `complete` never outputs a paradox. -/
theorem normal_stepRepaired_complete_iff {t : MirrorSystem} :
    Relation.Normal StepRepaired (complete t) ↔ IsIrreducibleRepaired t := by
  induction t with
  | base =>
    exact ⟨fun _ ↦ .base, fun _ ↦ normal_base_repaired⟩
  | selfRef =>
    exact ⟨fun _ ↦ .selfRef, fun _ ↦ normal_selfRef_repaired⟩
  | node u _ =>
    constructor
    · intro h
      exact (not_normal_node_repaired (complete u) h).elim
    · intro h
      cases h
  | cap u _ =>
    constructor
    · intro h
      exact (h ⟨.enter (complete u), .integrate (complete u)⟩).elim
    · intro h
      cases h
  | enter u _ =>
    constructor
    · intro h
      exact (h ⟨.node (complete u), .reentry (complete u)⟩).elim
    · intro h
      cases h
  | named s u ih =>
    by_cases hu : u = .selfRef
    · subst hu
      constructor
      · intro h
        exact (not_normal_node_repaired (.named s .selfRef) h).elim
      · intro h
        cases h with
        | named hne _ => exact (hne rfl).elim
    · rw [complete_named_of_ne_selfRef hu]
      constructor
      · intro h
        refine .named hu (ih.mp ?_)
        rintro ⟨u', hs⟩
        exact h ⟨.named s u', .named hs⟩
      · intro h
        cases h with
        | named _ hu' =>
          rintro ⟨v, hs⟩
          cases hs with
          | paradox hp =>
            exact hu (complete_eq_selfRef_iff.mp (isParadox_named_iff.mp hp))
          | named hu'' =>
            exact ih.mpr hu' ⟨_, hu''⟩

/-! ## Section 7: Case Study (`named "Liar" selfRef`) -/

/-- The canonical self-referential paradox from Section 7.1 (`main.tex:257`):
`def paradoxical_term := named "Liar" self_ref`. -/
@[expose] def paradoxicalTerm : MirrorSystem :=
  .named "Liar" .selfRef

/-- `paradoxicalTerm` satisfies `IsParadox` (`main.tex:253-260`). -/
theorem isParadox_paradoxicalTerm : IsParadox paradoxicalTerm :=
  isParadox_named_selfRef "Liar"

/-- `paradoxicalTerm` is classified as `MirrorState.paradox` (`main.tex:260`). -/
theorem classify_paradoxicalTerm : classify paradoxicalTerm = .paradox :=
  rfl

/-- Under literal `Step`, the Section 7.2 execution trace (`main.tex:266-271`) executes steps
0 → 1 → 2 (`paradoxicalTerm → cap paradoxicalTerm → enter paradoxicalTerm`) and then gets
stuck at step 2 because literal `[Reduction-Reentry]` (`main.tex:142`) rejects paradoxical inner
terms. -/
theorem paradoxicalTerm_literal_trace_stuck :
    Step paradoxicalTerm (.cap paradoxicalTerm) ∧
      Step (.cap paradoxicalTerm) (.enter paradoxicalTerm) ∧
      Relation.Normal Step (.enter paradoxicalTerm) ∧
      ¬ Step (.enter paradoxicalTerm) (.node paradoxicalTerm) :=
  ⟨.paradox isParadox_paradoxicalTerm,
    .integrate paradoxicalTerm,
    normal_enter_of_isParadox isParadox_paradoxicalTerm,
    not_step_enter_node_of_isParadox isParadox_paradoxicalTerm⟩

/-- Under `StepRepaired`, the Section 7.2 execution trace (`main.tex:266-284`) completes all
three steps deterministically with state classifications `paradox → integrate → reentry →
  normal`. -/
theorem paradoxicalTerm_repaired_trace :
    StepRepaired paradoxicalTerm (.cap paradoxicalTerm) ∧
      StepRepaired (.cap paradoxicalTerm) (.enter paradoxicalTerm) ∧
      StepRepaired (.enter paradoxicalTerm) (.node paradoxicalTerm) ∧
      Relation.RelatesInSteps StepRepaired paradoxicalTerm (.node paradoxicalTerm) 3 ∧
      classify paradoxicalTerm = .paradox ∧
      classify (.cap paradoxicalTerm) = .integrate ∧
      classify (.enter paradoxicalTerm) = .reentry ∧
      classify (.node paradoxicalTerm) = .normal :=
  ⟨.paradox isParadox_paradoxicalTerm,
    .integrate paradoxicalTerm,
    .reentry paradoxicalTerm,
    relatesInSteps_three_of_isParadox_repaired isParadox_paradoxicalTerm,
    rfl, rfl, rfl, rfl⟩

/-! ## Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Joint positive and negative witness for `IsParadox` and `IsStratified` on non-degenerate
terms. -/
theorem witness_paradox_and_stratified :
    IsParadox paradoxicalTerm ∧
      ¬ IsParadox (.node paradoxicalTerm) ∧
      ¬ IsParadox (.named "Label" .base) ∧
      IsStratified paradoxicalTerm ∧
      IsStratified (.node .base) :=
  ⟨isParadox_paradoxicalTerm,
    not_isParadox_node paradoxicalTerm,
    by simp,
    forall_isStratified paradoxicalTerm,
    forall_isStratified (.node .base)⟩

/-- Unconditional joint-hypothesis witness for repaired Label Preservation
(`label_preservation_of_not_isParadox`): `named "Label" (node base)` is non-paradoxical and
reduces by one `Step`. -/
theorem witness_label_preservation_hypotheses :
    ∃ (s : String) (t t' : MirrorSystem),
      ¬ IsParadox (.named s t) ∧ Step (.named s t) t' :=
  ⟨"Label", .node .base, .named "Label" (.node (.node .base)),
    by simp, .named (.node .base)⟩

/-- Unconditional witness demonstrating that all five reduction rules of literal `Step` fire on
concrete non-degenerate terms. -/
theorem witness_all_five_step_rules :
    Step paradoxicalTerm (.cap paradoxicalTerm) ∧
      Step (.cap .base) (.enter .base) ∧
      Step (.enter .base) (.node .base) ∧
      Step (.node .base) (.node (.node .base)) ∧
      Step (.named "Label" (.node .base)) (.named "Label" (.node (.node .base))) :=
  ⟨.paradox isParadox_paradoxicalTerm,
    .integrate .base,
    .reentry not_isParadox_base,
    .node .base,
    .named (.node .base)⟩

end Papers.arxiv_2509_16239
