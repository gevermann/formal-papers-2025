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
import Cslib.Foundations.Relation.Termination

/-!
# Gödel Mirror: Meta-Theory (Progress, Label Preservation, and Non-Explosion)

This module formalizes Section 5 of Jhet Chan, *Gödel Mirror: A Formal System for
Contradiction-Driven Recursion* (`arXiv:2509.16239`, `main.tex:178-218`), covering:

1. **Theorem 1 (Progress, `main.tex:185-187`)**: formal disproofs of the literal statement
   (which omits `selfRef`, `named s base`, and `enter p` for paradoxical `p`), together with
   exact normal-form characterizations and sharp progress dichotomies for both `Step` and
   `StepRepaired`.
2. **Theorem 2 (Label Preservation, `main.tex:197-199`)**: formal disproof of the literal
   statement on paradoxical `named s selfRef` terms, together with sharp repairs under
   `¬ IsParadox (.named s t)` for both single-step and multi-step reductions.
3. **Theorem 3 (Controlled Reaction to Paradox, `main.tex:207-212`)**: formal disproof under the
   literal `[Reduction-Reentry]` side condition (`main.tex:142`), which blocks step 2 to step 3
   because `enter t` leaves `t` paradoxical, together with the verified 2-step literal prefix
   and the full deterministic 3-step theorem under `StepRepaired` (`main.tex:214, 281`).
4. **Non-termination (`main.tex:77, 221`)**: proofs that `node t` is never normalizable and that
   neither `Step` nor `StepRepaired` is terminating.
-/

public section

namespace Papers.arxiv_2509_16239

/-! ## Section 5.1: Progress -/

/-- `Relation.Normal Step t` holds iff `IsIrreducible t`. -/
theorem normal_step_iff_isIrreducible {t : MirrorSystem} :
    Relation.Normal Step t ↔ IsIrreducible t := by
  induction t with
  | base =>
    exact ⟨fun _ ↦ .base, fun _ ↦ normal_base⟩
  | selfRef =>
    exact ⟨fun _ ↦ .selfRef, fun _ ↦ normal_selfRef⟩
  | node u _ =>
    constructor
    · intro h
      exact (h ⟨.node (.node u), .node u⟩).elim
    · intro h
      cases h
  | cap u _ =>
    constructor
    · intro h
      exact (h ⟨.enter u, .integrate u⟩).elim
    · intro h
      cases h
  | enter u _ =>
    constructor
    · intro h
      by_cases hp : IsParadox u
      · exact .enterParadox hp
      · exact (h ⟨.node u, .reentry hp⟩).elim
    · intro h
      cases h with
      | enterParadox hp =>
        rintro ⟨t', hs⟩
        cases hs with
        | paradox hp' => exact not_isParadox_enter u hp'
        | reentry hnp => exact hnp hp
  | named s u ih =>
    constructor
    · intro h
      by_cases hu : u = .selfRef
      · subst hu
        exact (h ⟨.cap (.named s .selfRef), .paradox (isParadox_named_selfRef s)⟩).elim
      · refine .named hu (ih.mp ?_)
        rintro ⟨u', hs⟩
        exact h ⟨.named s u', .named hs⟩
    · intro h
      cases h with
      | named hne hu =>
        rintro ⟨t', hs⟩
        cases hs with
        | paradox hp => exact hne (isParadox_named_iff.mp hp)
        | named hu' => exact ih.mpr hu ⟨_, hu'⟩

/-- `Relation.Normal StepRepaired t` holds iff `IsIrreducibleRepaired t`. -/
theorem normal_stepRepaired_iff {t : MirrorSystem} :
    Relation.Normal StepRepaired t ↔ IsIrreducibleRepaired t := by
  induction t with
  | base =>
    exact ⟨fun _ ↦ .base, fun _ ↦ normal_base_repaired⟩
  | selfRef =>
    exact ⟨fun _ ↦ .selfRef, fun _ ↦ normal_selfRef_repaired⟩
  | node u _ =>
    constructor
    · intro h
      exact (h ⟨.node (.node u), .node u⟩).elim
    · intro h
      cases h
  | cap u _ =>
    constructor
    · intro h
      exact (h ⟨.enter u, .integrate u⟩).elim
    · intro h
      cases h
  | enter u _ =>
    constructor
    · intro h
      exact (h ⟨.node u, .reentry u⟩).elim
    · intro h
      cases h
  | named s u ih =>
    constructor
    · intro h
      by_cases hu : u = .selfRef
      · subst hu
        exact (h ⟨.cap (.named s .selfRef), .paradox (isParadox_named_selfRef s)⟩).elim
      · refine .named hu (ih.mp ?_)
        rintro ⟨u', hs⟩
        exact h ⟨.named s u', .named hs⟩
    · intro h
      cases h with
      | named hne hu =>
        rintro ⟨t', hs⟩
        cases hs with
        | paradox hp => exact hne (isParadox_named_iff.mp hp)
        | named hu' => exact ih.mpr hu ⟨_, hu'⟩

/-- Sharp Progress theorem for literal `Step`: every term is either syntactically irreducible
(`IsIrreducible`) or admits a single-step reduction. -/
theorem progress_exact (t : MirrorSystem) :
    IsIrreducible t ∨ ∃ t' : MirrorSystem, Step t t' := by
  by_cases h : ∃ t', Step t t'
  · exact Or.inr h
  · exact Or.inl (normal_step_iff_isIrreducible.mp h)

/-- Sharp Progress theorem for `StepRepaired`: every term is either in `IsIrreducibleRepaired`
or admits a single-step `StepRepaired` reduction. -/
theorem progress_repaired_exact (t : MirrorSystem) :
    IsIrreducibleRepaired t ∨ ∃ t' : MirrorSystem, StepRepaired t t' := by
  by_cases h : ∃ t', StepRepaired t t'
  · exact Or.inr h
  · exact Or.inl (normal_stepRepaired_iff.mp h)

/-- Disproof of the literal Theorem 1 (Progress, `main.tex:185-187`) for single-step `Step`:
`selfRef` is neither `base` nor reducible. -/
theorem not_progress_literal :
    ¬ ∀ t : MirrorSystem, t = .base ∨ ∃ t' : MirrorSystem, Step t t' := by
  intro h
  rcases h .selfRef with hbase | hred
  · cases hbase
  · exact normal_selfRef hred

/-- Disproof of the literal Theorem 1 (Progress, `main.tex:185-187`) for `MultiStep`:
`selfRef` has no multi-step reduct. -/
theorem not_progress_literal_multiStep :
    ¬ ∀ t : MirrorSystem, t = .base ∨ ∃ t' : MirrorSystem, MultiStep t t' := by
  intro h
  rcases h .selfRef with hbase | ⟨t', hm⟩
  · cases hbase
  · rcases Relation.TransGen.head'_iff.mp hm with ⟨u, hs, _⟩
    exact normal_selfRef ⟨u, hs⟩

/-- Disproof of Theorem 1 even when both `base` and `selfRef` are counted as values
(`main.tex:156`): `named "a" base` is neither `base` nor `selfRef` and is irreducible. -/
theorem not_progress_base_or_selfRef :
    ¬ ∀ t : MirrorSystem, (t = .base ∨ t = .selfRef) ∨ ∃ t' : MirrorSystem, Step t t' := by
  intro h
  rcases h (.named "a" .base) with (hbase | hsr) | hred
  · cases hbase
  · cases hsr
  · have hnorm : Relation.Normal Step (.named "a" .base) :=
      normal_step_iff_isIrreducible.mpr (.named (by intro h; cases h) .base)
    exact hnorm hred

/-- Disproof of Theorem 1 (with values `base` and `selfRef`) even under `StepRepaired`:
`named "a" base` remains stuck. -/
theorem not_progress_repaired :
    ¬ ∀ t : MirrorSystem, (t = .base ∨ t = .selfRef) ∨ ∃ t' : MirrorSystem, StepRepaired t t' := by
  intro h
  rcases h (.named "a" .base) with (hbase | hsr) | hred
  · cases hbase
  · cases hsr
  · have hnorm : Relation.Normal StepRepaired (.named "a" .base) :=
      normal_stepRepaired_iff.mpr (.named (by intro h; cases h) .base)
    exact hnorm hred

/-! ## Section 5.2: Label Preservation -/

/-- Disproof of the literal Theorem 2 (Label Preservation, `main.tex:197-199`) for single-step
`Step`: `named "Liar" selfRef` reduces via `[Reduction-Paradox]` to `cap (named "Liar" selfRef)`,
which is not of the form `named "Liar" t''`. -/
theorem not_label_preservation_literal :
    ¬ ∀ (s : String) (t t' : MirrorSystem),
      Step (.named s t) t' → ∃ t'' : MirrorSystem, t' = .named s t'' ∧ Step t t'' := by
  intro h
  have hstep : Step (.named "Liar" .selfRef) (.cap (.named "Liar" .selfRef)) :=
    .paradox (isParadox_named_selfRef "Liar")
  rcases h "Liar" .selfRef (.cap (.named "Liar" .selfRef)) hstep with ⟨t'', heq, _⟩
  cases heq

/-- Disproof of the literal Theorem 2 (Label Preservation, `main.tex:197-199`) for `MultiStep`. -/
theorem not_label_preservation_multiStep :
    ¬ ∀ (s : String) (t t' : MirrorSystem),
      MultiStep (.named s t) t' → ∃ t'' : MirrorSystem, t' = .named s t'' ∧ MultiStep t t'' := by
  intro h
  have hm : MultiStep (.named "Liar" .selfRef) (.cap (.named "Liar" .selfRef)) :=
    .single (.paradox (isParadox_named_selfRef "Liar"))
  rcases h "Liar" .selfRef (.cap (.named "Liar" .selfRef)) hm with ⟨t'', heq, _⟩
  cases heq

/-- Disproof of the literal Theorem 2 (Label Preservation) under `StepRepaired`. -/
theorem not_label_preservation_repaired :
    ¬ ∀ (s : String) (t t' : MirrorSystem),
      StepRepaired (.named s t) t' →
        ∃ t'' : MirrorSystem, t' = .named s t'' ∧ StepRepaired t t'' := by
  intro h
  have hstep : StepRepaired (.named "Liar" .selfRef) (.cap (.named "Liar" .selfRef)) :=
    .paradox (isParadox_named_selfRef "Liar")
  rcases h "Liar" .selfRef (.cap (.named "Liar" .selfRef)) hstep with ⟨t'', heq, _⟩
  cases heq

/-- Sharp repair of Theorem 2 (Label Preservation, `main.tex:197-199`) for single-step `Step`:
when `named s t` is not a paradox (`t ≠ .selfRef`), any step preserves the outer label `s`. -/
theorem label_preservation_of_not_isParadox {s : String} {t t' : MirrorSystem}
    (hnp : ¬ IsParadox (.named s t)) (h : Step (.named s t) t') :
    ∃ t'' : MirrorSystem, t' = .named s t'' ∧ Step t t'' := by
  cases h with
  | paradox hp => exact (hnp hp).elim
  | named ht => exact ⟨_, rfl, ht⟩

/-- Sharp repair of Theorem 2 for reflexive-transitive `Step` closure: since `Step` never produces
`selfRef`, a non-paradoxical labelled term preserves its outer label across arbitrary steps. -/
theorem label_preservation_reflTransGen_of_not_isParadox {s : String} {t t' : MirrorSystem}
    (hnp : ¬ IsParadox (.named s t)) (h : Relation.ReflTransGen Step (.named s t) t') :
    ∃ t'' : MirrorSystem, t' = .named s t'' ∧ Relation.ReflTransGen Step t t'' := by
  generalize hu : MirrorSystem.named s t = u at h
  induction h generalizing t with
  | refl =>
    subst hu
    exact ⟨t, rfl, .refl⟩
  | tail _ hstep ih =>
    rcases ih hnp hu with ⟨u', rfl, hrt⟩
    have hnp' : ¬ IsParadox (.named s u') := by
      rw [isParadox_named_iff]
      intro hsr
      subst hsr
      cases hrt with
      | refl => exact hnp (isParadox_named_selfRef s)
      | tail _ hlast => exact not_step_selfRef _ hlast
    rcases label_preservation_of_not_isParadox hnp' hstep with ⟨u'', rfl, hu''⟩
    exact ⟨u'', rfl, .tail hrt hu''⟩

/-- Sharp repair of Theorem 2 for multi-step `MultiStep` (`Relation.TransGen Step`). -/
theorem label_preservation_multiStep_of_not_isParadox {s : String} {t t' : MirrorSystem}
    (hnp : ¬ IsParadox (.named s t)) (h : MultiStep (.named s t) t') :
    ∃ t'' : MirrorSystem, t' = .named s t'' ∧ MultiStep t t'' := by
  rcases Relation.TransGen.head'_iff.mp h with ⟨u, hstep, hrt⟩
  rcases label_preservation_of_not_isParadox hnp hstep with ⟨u', rfl, hu'⟩
  have hnp' : ¬ IsParadox (.named s u') := by
    rw [isParadox_named_iff]
    intro hsr
    subst hsr
    exact not_step_selfRef t hu'
  rcases label_preservation_reflTransGen_of_not_isParadox hnp' hrt with ⟨t'', rfl, hrt'⟩
  exact ⟨t'', rfl, Relation.TransGen.head' hu' hrt'⟩

/-- Sharp repair of Theorem 2 for single-step `StepRepaired`. -/
theorem label_preservation_repaired_of_not_isParadox {s : String} {t t' : MirrorSystem}
    (hnp : ¬ IsParadox (.named s t)) (h : StepRepaired (.named s t) t') :
    ∃ t'' : MirrorSystem, t' = .named s t'' ∧ StepRepaired t t'' := by
  cases h with
  | paradox hp => exact (hnp hp).elim
  | named ht => exact ⟨_, rfl, ht⟩

/-- Sharp repair of Theorem 2 for `Relation.ReflTransGen StepRepaired`. -/
theorem label_preservation_reflTransGen_repaired_of_not_isParadox {s : String} {t t' : MirrorSystem}
    (hnp : ¬ IsParadox (.named s t)) (h : Relation.ReflTransGen StepRepaired (.named s t) t') :
    ∃ t'' : MirrorSystem, t' = .named s t'' ∧ Relation.ReflTransGen StepRepaired t t'' := by
  generalize hu : MirrorSystem.named s t = u at h
  induction h generalizing t with
  | refl =>
    subst hu
    exact ⟨t, rfl, .refl⟩
  | tail _ hstep ih =>
    rcases ih hnp hu with ⟨u', rfl, hrt⟩
    have hnp' : ¬ IsParadox (.named s u') := by
      rw [isParadox_named_iff]
      intro hsr
      subst hsr
      cases hrt with
      | refl => exact hnp (isParadox_named_selfRef s)
      | tail _ hlast => exact not_stepRepaired_selfRef _ hlast
    rcases label_preservation_repaired_of_not_isParadox hnp' hstep with ⟨u'', rfl, hu''⟩
    exact ⟨u'', rfl, .tail hrt hu''⟩

/-- Sharp repair of Theorem 2 for `MultiStepRepaired`. -/
theorem label_preservation_multiStepRepaired_of_not_isParadox {s : String} {t t' : MirrorSystem}
    (hnp : ¬ IsParadox (.named s t)) (h : MultiStepRepaired (.named s t) t') :
    ∃ t'' : MirrorSystem, t' = .named s t'' ∧ MultiStepRepaired t t'' := by
  rcases Relation.TransGen.head'_iff.mp h with ⟨u, hstep, hrt⟩
  rcases label_preservation_repaired_of_not_isParadox hnp hstep with ⟨u', rfl, hu'⟩
  have hnp' : ¬ IsParadox (.named s u') := by
    rw [isParadox_named_iff]
    intro hsr
    subst hsr
    exact not_stepRepaired_selfRef t hu'
  rcases label_preservation_reflTransGen_repaired_of_not_isParadox hnp' hrt with ⟨t'', rfl, hrt'⟩
  exact ⟨t'', rfl, Relation.TransGen.head' hu' hrt'⟩

/-! ## Section 5.3: Controlled Reaction to Paradox (Non-Explosion) -/

/-- Under literal `Step`, the first two transitions of Theorem 3 (`t → cap t → enter t`)
hold deterministically for every paradoxical term `t`. -/
theorem paradox_first_two_steps_literal {t : MirrorSystem} (ht : IsParadox t) :
    Step t (.cap t) ∧ Step (.cap t) (.enter t) ∧
      (∀ u : MirrorSystem, Step t u → u = .cap t) ∧
      (∀ u : MirrorSystem, Step (.cap t) u → u = .enter t) := by
  refine ⟨.paradox ht, .integrate t, ?_, ?_⟩
  · intro u hu
    exact step_rightUnique hu (.paradox ht)
  · intro u hu
    exact step_rightUnique hu (.integrate t)

/-- Under literal `[Reduction-Reentry]` (`main.tex:142`), `enter t` is stuck (normal) whenever
`IsParadox t`. -/
theorem normal_enter_of_isParadox {t : MirrorSystem} (ht : IsParadox t) :
    Relation.Normal Step (.enter t) :=
  normal_step_iff_isIrreducible.mpr (.enterParadox ht)

/-- Under literal `Step`, step 3 of Theorem 3 (`enter t → node t`) fails for every paradoxical
term `t`. -/
theorem not_step_enter_node_of_isParadox {t : MirrorSystem} (ht : IsParadox t) :
    ¬ Step (.enter t) (.node t) :=
  fun h ↦ normal_enter_of_isParadox ht ⟨.node t, h⟩

/-- Under literal `Step`, a paradoxical term `t` never reaches `node t` in 3 steps. -/
theorem not_relatesInSteps_three_of_isParadox {t : MirrorSystem} (ht : IsParadox t) :
    ¬ Relation.RelatesInSteps Step t (.node t) 3 := by
  intro h
  rcases h.succ' with ⟨u₁, hs₁, h₂⟩
  have hu₁ : u₁ = .cap t := step_rightUnique hs₁ (.paradox ht)
  subst hu₁
  rcases h₂.succ' with ⟨u₂, hs₂, h₃⟩
  have hu₂ : u₂ = .enter t := step_rightUnique hs₂ (.integrate t)
  subst hu₂
  rcases h₃.succ' with ⟨u₃, hs₃, _⟩
  exact normal_enter_of_isParadox ht ⟨u₃, hs₃⟩

/-- Under literal `Step`, a paradoxical term `t` never reaches `node t` in any positive number
of steps. -/
theorem not_multiStep_node_of_isParadox {t : MirrorSystem} (ht : IsParadox t) :
    ¬ MultiStep t (.node t) := by
  intro hm
  rcases Relation.TransGen.head'_iff.mp hm with ⟨u₁, hs₁, hrt₁⟩
  have hu₁ : u₁ = .cap t := step_rightUnique hs₁ (.paradox ht)
  subst hu₁
  rcases Relation.ReflTransGen.cases_head hrt₁ with hEq₁ | ⟨u₂, hs₂, hrt₂⟩
  · cases hEq₁
  · have hu₂ : u₂ = .enter t := step_rightUnique hs₂ (.integrate t)
    subst hu₂
    have heq := (normal_enter_of_isParadox ht).reflTransGen_eq hrt₂
    cases heq

/-- Disproof of the literal Theorem 3 (Controlled Reaction to Paradox, `main.tex:207-212`)
under the literal operational semantics of Section 3.3 (`main.tex:140-143`). -/
theorem not_controlled_reaction_literal :
    ¬ ∀ t : MirrorSystem, IsParadox t →
      Step t (.cap t) ∧ Step (.cap t) (.enter t) ∧ Step (.enter t) (.node t) := by
  intro h
  have hchain := h (.named "Liar" .selfRef) (isParadox_named_selfRef "Liar")
  exact not_step_enter_node_of_isParadox (isParadox_named_selfRef "Liar") hchain.2.2

/-- Under literal `Step`, every paradoxical term actually normalizes in two steps to the stuck
term `enter t`. -/
theorem normalizable_of_isParadox_literal {t : MirrorSystem} (ht : IsParadox t) :
    Relation.Normalizable Step t := by
  refine ⟨.enter t, ?_, normal_enter_of_isParadox ht⟩
  exact Relation.ReflTransGen.head (.paradox ht)
    (Relation.ReflTransGen.single (.integrate t))

/-- Repaired Theorem 3 (Controlled Reaction to Paradox, `main.tex:207-215`):
under `StepRepaired` (where `[Reduction-Reentry]` checks `¬ IsParadox (.enter t)` as stated in
`main.tex:214, 281`), every paradoxical term `t` deterministically reduces in three steps
`t → cap t → enter t → node t` to a non-paradoxical `Normal` state. -/
theorem controlled_reaction_repaired {t : MirrorSystem} (ht : IsParadox t) :
    StepRepaired t (.cap t) ∧ StepRepaired (.cap t) (.enter t) ∧
      StepRepaired (.enter t) (.node t) ∧
      ¬ IsParadox (.node t) ∧ classify (.node t) = .normal :=
  ⟨.paradox ht, .integrate t, .reentry t, not_isParadox_node t, classify_node t⟩

/-- Under `StepRepaired`, every paradoxical term `t` reduces to `node t` in exactly three steps. -/
theorem relatesInSteps_three_of_isParadox_repaired {t : MirrorSystem} (ht : IsParadox t) :
    Relation.RelatesInSteps StepRepaired t (.node t) 3 :=
  Relation.RelatesInSteps.head t (MirrorSystem.cap t) (MirrorSystem.node t) 2 (.paradox ht)
    (Relation.RelatesInSteps.head (MirrorSystem.cap t) (MirrorSystem.enter t)
      (MirrorSystem.node t) 1 (StepRepaired.integrate t)
      (Relation.RelatesInSteps.single (StepRepaired.reentry t)))

/-- Determinism of the 3-step paradox reaction under `StepRepaired`: `node t` is the unique
term reachable from a paradoxical `t` in 3 steps. -/
theorem unique_relatesInSteps_three_of_isParadox_repaired {t u : MirrorSystem}
    (ht : IsParadox t) (h : Relation.RelatesInSteps StepRepaired t u 3) :
    u = .node t := by
  rcases h.succ' with ⟨u₁, hs₁, h₂⟩
  have hu₁ : u₁ = .cap t := stepRepaired_rightUnique hs₁ (.paradox ht)
  subst hu₁
  rcases h₂.succ' with ⟨u₂, hs₂, h₃⟩
  have hu₂ : u₂ = .enter t := stepRepaired_rightUnique hs₂ (.integrate t)
  subst hu₂
  rcases h₃.succ' with ⟨u₃, hs₃, h₄⟩
  have hu₃ : u₃ = .node t := stepRepaired_rightUnique hs₃ (.reentry t)
  subst hu₃
  exact h₄.zero.symm

/-! ## Non-Termination of `node` Growth and Repaired Paradoxes -/

/-- No `node t` term is normal under `Step`. -/
theorem not_normal_node (t : MirrorSystem) : ¬ Relation.Normal Step (.node t) :=
  fun h ↦ h ⟨.node (.node t), .node t⟩

/-- No `node t` term is normal under `StepRepaired`. -/
theorem not_normal_node_repaired (t : MirrorSystem) :
    ¬ Relation.Normal StepRepaired (.node t) :=
  fun h ↦ h ⟨.node (.node t), .node t⟩

/-- Every `ReflTransGen Step`-reduct of `node t` is again of the form `node u`. -/
theorem exists_node_of_reflTransGen_step_node {t v : MirrorSystem}
    (h : Relation.ReflTransGen Step (.node t) v) :
    ∃ u : MirrorSystem, v = .node u := by
  generalize hx : MirrorSystem.node t = x at h
  induction h generalizing t with
  | refl => exact ⟨t, hx.symm⟩
  | tail _ hstep ih =>
    rcases ih hx with ⟨u, rfl⟩
    cases hstep with
    | paradox hp => exact (not_isParadox_node u hp).elim
    | node => exact ⟨.node u, rfl⟩

/-- Every `ReflTransGen StepRepaired`-reduct of `node t` is again of the form `node u`. -/
theorem exists_node_of_reflTransGen_stepRepaired_node {t v : MirrorSystem}
    (h : Relation.ReflTransGen StepRepaired (.node t) v) :
    ∃ u : MirrorSystem, v = .node u := by
  generalize hx : MirrorSystem.node t = x at h
  induction h generalizing t with
  | refl => exact ⟨t, hx.symm⟩
  | tail _ hstep ih =>
    rcases ih hx with ⟨u, rfl⟩
    cases hstep with
    | paradox hp => exact (not_isParadox_node u hp).elim
    | node => exact ⟨.node u, rfl⟩

/-- No `node t` term is weakly normalizable under `Step`. -/
theorem not_normalizable_node (t : MirrorSystem) : ¬ Relation.Normalizable Step (.node t) := by
  rintro ⟨v, hrt, hnorm⟩
  rcases exists_node_of_reflTransGen_step_node hrt with ⟨u, rfl⟩
  exact not_normal_node u hnorm

/-- No `node t` term is weakly normalizable under `StepRepaired`. -/
theorem not_normalizable_node_repaired (t : MirrorSystem) :
    ¬ Relation.Normalizable StepRepaired (.node t) := by
  rintro ⟨v, hrt, hnorm⟩
  rcases exists_node_of_reflTransGen_stepRepaired_node hrt with ⟨u, rfl⟩
  exact not_normal_node_repaired u hnorm

/-- Under `StepRepaired`, no paradoxical term is weakly normalizable (after 3 steps it enters
the unbounded `node` growth chain; `main.tex:77, 221`). -/
theorem not_normalizable_of_isParadox_repaired {t : MirrorSystem} (ht : IsParadox t) :
    ¬ Relation.Normalizable StepRepaired t := by
  rintro ⟨v, hrt, hnorm⟩
  have h3 : Relation.ReflTransGen StepRepaired t (.node t) :=
    (relatesInSteps_three_of_isParadox_repaired ht).reflTransGen
  rcases stepRepaired_confluent hrt h3 with ⟨w, hvw, hnw⟩
  have hveq : v = w := hnorm.reflTransGen_eq hvw
  subst hveq
  rcases exists_node_of_reflTransGen_stepRepaired_node hnw with ⟨u, rfl⟩
  exact not_normal_node_repaired u hnorm

/-- Literal `Step` is not terminating (`main.tex:77`). -/
theorem not_terminating_step : ¬ Relation.Terminating Step := by
  intro ht
  exact not_normalizable_node .base (ht.to_normalizing (.node .base))

/-- `StepRepaired` is not terminating (`main.tex:77`). -/
theorem not_terminating_stepRepaired : ¬ Relation.Terminating StepRepaired := by
  intro ht
  exact not_normalizable_node_repaired .base (ht.to_normalizing (.node .base))

end Papers.arxiv_2509_16239
